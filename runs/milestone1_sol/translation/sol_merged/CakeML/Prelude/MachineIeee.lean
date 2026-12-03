import CakeML.Prelude.Hol

namespace binary_ieee

/- HOL4: binary_ieee$rounding = roundTiesToEven | roundTowardPositive |
   roundTowardNegative | roundTowardZero -/
inductive rounding where
  | roundTiesToEven | roundTowardPositive | roundTowardNegative | roundTowardZero
  deriving DecidableEq, Inhabited

end binary_ieee

namespace machine_ieee

open binary_ieee (rounding)

abbrev Word64 := BitVec 64
private def fracBase : Nat := 2 ^ 52
private def infCode : Nat := 2047 * fracBase
private def magnitude (x : Word64) : Nat := x.toNat % (2 ^ 63)
private def negative (x : Word64) : Bool := x.msb
private def encode (neg : Bool) (mag : Nat) : Word64 :=
  BitVec.ofNat 64 (if neg then 2 ^ 63 + mag else mag)
private def infinity (neg : Bool) : Word64 := encode neg infCode

/- HOL4: machine_ieee$fp64_isNan tests for an all-ones exponent and nonzero significand. -/
def fp64_isNan (x : Word64) : Prop := infCode < magnitude x

instance (x : Word64) : Decidable (fp64_isNan x) := inferInstanceAs (Decidable (infCode < magnitude x))

/- HOL4: machine_ieee$fp64_abs clears the sign field. -/
def fp64_abs (x : Word64) : Word64 := encode false (magnitude x)

/- HOL4: machine_ieee$fp64_negate complements the sign field. -/
def fp64_negate (x : Word64) : Word64 := encode (!negative x) (magnitude x)

private def isInf (x : Word64) : Bool := magnitude x == infCode
private def isZero (x : Word64) : Bool := magnitude x == 0

private def orderedCompare (x y : Word64) : Option Ordering :=
  if fp64_isNan x ∨ fp64_isNan y then none
  else if isZero x && isZero y then some .eq
  else if negative x != negative y then some (if negative x then .lt else .gt)
  else
    let o := Ord.compare (magnitude x) (magnitude y)
    some (if negative x then o.swap else o)

/- HOL4: machine_ieee$fp64_lessThan is the ordered IEEE strict comparison. -/
def fp64_lessThan (x y : Word64) : Prop := orderedCompare x y = some .lt

/- HOL4: machine_ieee$fp64_lessEqual is the ordered IEEE weak comparison. -/
def fp64_lessEqual (x y : Word64) : Prop := orderedCompare x y = some .lt ∨ orderedCompare x y = some .eq

/- HOL4: machine_ieee$fp64_greaterThan is the ordered IEEE strict comparison. -/
def fp64_greaterThan (x y : Word64) : Prop := orderedCompare x y = some .gt

/- HOL4: machine_ieee$fp64_greaterEqual is the ordered IEEE weak comparison. -/
def fp64_greaterEqual (x y : Word64) : Prop := orderedCompare x y = some .gt ∨ orderedCompare x y = some .eq

/- HOL4: machine_ieee$fp64_equal is the ordered IEEE equality. -/
def fp64_equal (x y : Word64) : Prop := orderedCompare x y = some .eq

private def positiveValue (code : Nat) : Rat :=
  let e := code / fracBase
  let frac := code % fracBase
  let sig := if e = 0 then frac else fracBase + frac
  ((sig * 2 ^ (max 1 e) : Nat) : Rat) / ((2 ^ 1075 : Nat) : Rat)

private def finiteValue (x : Word64) : Rat :=
  let r := positiveValue (magnitude x)
  if negative x then -r else r

private def lowerCode (le : Nat → Bool) (lo hi : Nat) : Nat → Nat
  | 0 => lo
  | n + 1 =>
    let mid := (lo + hi) / 2
    if le mid then lowerCode le mid hi n else lowerCode le lo mid n

private def roundedCode (mode : rounding) (neg : Bool) (atMost : Rat → Bool)
    (below : Rat → Bool) : Nat :=
  let lo := lowerCode (fun c => atMost (positiveValue c)) 0 infCode 63
  let hi := lo + 1
  let loVal := positiveValue lo
  if !below loVal then lo
  else match mode with
  | .roundTowardZero => lo
  | .roundTowardPositive => if neg then lo else hi
  | .roundTowardNegative => if neg then hi else lo
  | .roundTiesToEven =>
    let mid := (loVal + positiveValue hi) / 2
    if below mid || (atMost mid && lo % 2 == 1) then hi else lo

private def roundExact (mode : rounding) (zeroSign : Bool) (r : Rat) : Word64 :=
  let neg := decide (r < 0)
  let a := if neg then -r else r
  let code := roundedCode mode neg (fun x => decide (x ≤ a)) (fun x => decide (x < a))
  encode (if code = 0 then zeroSign else neg) code

private inductive NanOp where
  | sqrt : rounding → Word64 → NanOp
  | add : rounding → Word64 → Word64 → NanOp
  | sub : rounding → Word64 → Word64 → NanOp
  | mul : rounding → Word64 → Word64 → NanOp
  | div : rounding → Word64 → Word64 → NanOp
  | mulAdd : rounding → Word64 → Word64 → Word64 → NanOp
  | mulSub : rounding → Word64 → Word64 → Word64 → NanOp

/- HOL4: binary_ieee$float_some_qnan chooses a function that returns a quiet NaN at the supplied operation. -/
private noncomputable def quietNaN (op : NanOp) : Word64 :=
  (bool.SELECT (fun f : NanOp → Word64 =>
    fp64_isNan (f op) ∧ magnitude (f op) % fracBase ≥ 2 ^ 51)) op

/- HOL4: machine_ieee$fp64_sqrt is the binary64 square root with the supplied rounding mode. -/
noncomputable def fp64_sqrt (mode : rounding) (x : Word64) : Word64 :=
  if isZero x then x
  else if fp64_isNan x ∨ negative x then quietNaN (.sqrt mode x)
  else if isInf x then x
  else
    let r := finiteValue x
    encode false (roundedCode mode false (fun y => decide (y * y ≤ r)) (fun y => decide (y * y < r)))

/- HOL4: machine_ieee$fp64_add is the binary64 sum with the supplied rounding mode. -/
noncomputable def fp64_add (mode : rounding) (x y : Word64) : Word64 :=
  if fp64_isNan x ∨ fp64_isNan y ∨ (isInf x && isInf y && (negative x != negative y)) then
    quietNaN (.add mode x y)
  else if isInf x then x
  else if isInf y then y
  else
    let zeroSign := if isZero x && isZero y && (negative x == negative y)
                    then negative x else mode == .roundTowardNegative
    roundExact mode zeroSign (finiteValue x + finiteValue y)

/- HOL4: machine_ieee$fp64_sub is the binary64 difference with the supplied rounding mode. -/
noncomputable def fp64_sub (mode : rounding) (x y : Word64) : Word64 :=
  if fp64_isNan x ∨ fp64_isNan y ∨ (isInf x && isInf y && (negative x == negative y)) then
    quietNaN (.sub mode x y)
  else if isInf x then x
  else if isInf y then fp64_negate y
  else
    let zeroSign := if isZero x && isZero y && (negative x != negative y)
                    then negative x else mode == .roundTowardNegative
    roundExact mode zeroSign (finiteValue x - finiteValue y)

/- HOL4: machine_ieee$fp64_mul is the binary64 product with the supplied rounding mode. -/
noncomputable def fp64_mul (mode : rounding) (x y : Word64) : Word64 :=
  let neg := negative x != negative y
  if fp64_isNan x ∨ fp64_isNan y ∨ (isInf x && isZero y) ∨ (isZero x && isInf y) then
    quietNaN (.mul mode x y)
  else if isInf x || isInf y then infinity neg
  else roundExact mode neg (finiteValue x * finiteValue y)

/- HOL4: machine_ieee$fp64_div is the binary64 quotient with the supplied rounding mode. -/
noncomputable def fp64_div (mode : rounding) (x y : Word64) : Word64 :=
  let neg := negative x != negative y
  if fp64_isNan x ∨ fp64_isNan y ∨ (isInf x && isInf y) ∨ (isZero x && isZero y) then
    quietNaN (.div mode x y)
  else if isInf x || isZero y then infinity neg
  else if isInf y then encode neg 0
  else roundExact mode neg (finiteValue x / finiteValue y)

/- HOL4: machine_ieee$fp64_mul_add is a binary64 fused multiply-add. -/
noncomputable def fp64_mul_add (mode : rounding) (x y z : Word64) : Word64 :=
  let neg := negative x != negative y
  let infP := isInf x || isInf y
  if fp64_isNan x ∨ fp64_isNan y ∨ fp64_isNan z ∨
      (isInf x && isZero y) ∨ (isZero x && isInf y) ∨ (isInf z && infP && (neg != negative z)) then
    quietNaN (.mulAdd mode x y z)
  else if isInf z then z
  else if infP then infinity neg
  else
    let p := finiteValue x * finiteValue y
    let q := finiteValue z
    let r := p + q
    let signZero := if p = 0 ∧ q = 0 ∧ neg = negative z then neg else mode == .roundTowardNegative
    roundExact mode (decide (r < 0) || (decide (r = 0) && signZero)) r

end machine_ieee
