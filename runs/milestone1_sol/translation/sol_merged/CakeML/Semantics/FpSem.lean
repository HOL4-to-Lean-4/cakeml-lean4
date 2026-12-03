import CakeML.Semantics.Ast
import CakeML.Prelude.MachineIeee

namespace fpSem

open machine_ieee

/- HOL4: Datatype:
  fp_cmp = FP_Less | FP_LessEqual | FP_Greater | FP_GreaterEqual | FP_Equal -/
inductive fp_cmp where
  | FP_Less | FP_LessEqual | FP_Greater | FP_GreaterEqual | FP_Equal
  deriving DecidableEq, Inhabited

/- HOL4: fp_cmp2num maps constructors to their indices in declaration order. -/
def fp_cmp2num : fp_cmp → Nat
  | .FP_Less => 0
  | .FP_LessEqual => 1
  | .FP_Greater => 2
  | .FP_GreaterEqual => 3
  | .FP_Equal => 4

/- HOL4: num2fp_cmp is the abstraction function for the encoded enumeration. -/
noncomputable opaque fp_cmpOutside : Nat → fp_cmp := fun _ => bool.ARB

/- HOL4: num2fp_cmp maps in-range constructor indices to their constructors. -/
noncomputable def num2fp_cmp : Nat → fp_cmp
  | 0 => .FP_Less
  | 1 => .FP_LessEqual
  | 2 => .FP_Greater
  | 3 => .FP_GreaterEqual
  | 4 => .FP_Equal
  | n => fp_cmpOutside n

/- HOL4: fp_cmp_size x = 0 -/
def fp_cmp_size (_ : fp_cmp) : Nat := 0

/- HOL4: fp_cmp_CASE selects the branch for its constructor. -/
def fp_cmp_CASE (x : fp_cmp) (a0 a1 a2 a3 a4 : α) : α :=
  match x with | .FP_Less => a0 | .FP_LessEqual => a1 | .FP_Greater => a2 | .FP_GreaterEqual => a3 | .FP_Equal => a4

/- HOL4: Datatype:
  fp_uop = FP_Abs | FP_Neg | FP_Sqrt -/
inductive fp_uop where
  | FP_Abs | FP_Neg | FP_Sqrt
  deriving DecidableEq, Inhabited

/- HOL4: fp_uop2num maps constructors to their indices in declaration order. -/
def fp_uop2num : fp_uop → Nat
  | .FP_Abs => 0
  | .FP_Neg => 1
  | .FP_Sqrt => 2

/- HOL4: num2fp_uop is the abstraction function for the encoded enumeration. -/
noncomputable opaque fp_uopOutside : Nat → fp_uop := fun _ => bool.ARB

/- HOL4: num2fp_uop maps in-range constructor indices to their constructors. -/
noncomputable def num2fp_uop : Nat → fp_uop
  | 0 => .FP_Abs
  | 1 => .FP_Neg
  | 2 => .FP_Sqrt
  | n => fp_uopOutside n

/- HOL4: fp_uop_size x = 0 -/
def fp_uop_size (_ : fp_uop) : Nat := 0

/- HOL4: fp_uop_CASE selects the branch for its constructor. -/
def fp_uop_CASE (x : fp_uop) (a0 a1 a2 : α) : α :=
  match x with | .FP_Abs => a0 | .FP_Neg => a1 | .FP_Sqrt => a2

/- HOL4: Datatype:
  fp_bop = FP_Add | FP_Sub | FP_Mul | FP_Div -/
inductive fp_bop where
  | FP_Add | FP_Sub | FP_Mul | FP_Div
  deriving DecidableEq, Inhabited

/- HOL4: fp_bop2num maps constructors to their indices in declaration order. -/
def fp_bop2num : fp_bop → Nat
  | .FP_Add => 0
  | .FP_Sub => 1
  | .FP_Mul => 2
  | .FP_Div => 3

/- HOL4: num2fp_bop is the abstraction function for the encoded enumeration. -/
noncomputable opaque fp_bopOutside : Nat → fp_bop := fun _ => bool.ARB

/- HOL4: num2fp_bop maps in-range constructor indices to their constructors. -/
noncomputable def num2fp_bop : Nat → fp_bop
  | 0 => .FP_Add
  | 1 => .FP_Sub
  | 2 => .FP_Mul
  | 3 => .FP_Div
  | n => fp_bopOutside n

/- HOL4: fp_bop_size x = 0 -/
def fp_bop_size (_ : fp_bop) : Nat := 0

/- HOL4: fp_bop_CASE selects the branch for its constructor. -/
def fp_bop_CASE (x : fp_bop) (a0 a1 a2 a3 : α) : α :=
  match x with | .FP_Add => a0 | .FP_Sub => a1 | .FP_Mul => a2 | .FP_Div => a3

/- HOL4: Datatype:
  fp_top = FP_Fma -/
inductive fp_top where
  | FP_Fma
  deriving DecidableEq, Inhabited

/- HOL4: fp_top2num maps constructors to their indices in declaration order. -/
def fp_top2num : fp_top → Nat
  | .FP_Fma => 0

/- HOL4: num2fp_top is the abstraction function for the encoded enumeration. -/
def num2fp_top (_ : Nat) : fp_top := .FP_Fma

/- HOL4: fp_top_size x = 0 -/
def fp_top_size (_ : fp_top) : Nat := 0

/- HOL4: fp_top_CASE selects the branch for its constructor. -/
def fp_top_CASE (x : fp_top) (a0 : α) : α :=
  match x with | .FP_Fma => a0

/- HOL4: Definition fix_NaN_def:
  fix_NaN (w:word64) = if fp64_isNan w then -1w else w -/
def fix_NaN (w : BitVec 64) : BitVec 64 := if fp64_isNan w then -1 else w

/- HOL4: Definition fp_cmp_def:
  fp_cmp cmp =
  case cmp of
  | Lt  => fp64_lessThan
  | Leq => fp64_lessEqual
  | Gt  => fp64_greaterThan
  | Geq => fp64_greaterEqual -/
def fp_cmp_op : ast.opb → BitVec 64 → BitVec 64 → Prop
  | .Lt => fp64_lessThan
  | .Leq => fp64_lessEqual
  | .Gt => fp64_greaterThan
  | .Geq => fp64_greaterEqual

/- HOL4: Definition fp_cmp_comp_def:
  fp_cmp_comp fop =
  case fop of
    FP_Less => fp64_lessThan
  | FP_LessEqual => fp64_lessEqual
  | FP_Greater => fp64_greaterThan
  | FP_GreaterEqual => fp64_greaterEqual
  | FP_Equal => fp64_equal -/
def fp_cmp_comp : fp_cmp → BitVec 64 → BitVec 64 → Prop
  | .FP_Less => fp64_lessThan
  | .FP_LessEqual => fp64_lessEqual
  | .FP_Greater => fp64_greaterThan
  | .FP_GreaterEqual => fp64_greaterEqual
  | .FP_Equal => fp64_equal

/- HOL4: Definition fp_uop_comp_def:
  fp_uop_comp fop =
  case fop of
    FP_Abs => fp64_abs
  | FP_Neg => fp64_negate
  | FP_Sqrt => λx. fix_NaN (fp64_sqrt roundTiesToEven x) -/
noncomputable def fp_uop_comp : fp_uop → BitVec 64 → BitVec 64
  | .FP_Abs => fp64_abs
  | .FP_Neg => fp64_negate
  | .FP_Sqrt => fun x => fix_NaN (fp64_sqrt .roundTiesToEven x)

/- HOL4: Definition fp_bop_comp_def:
  fp_bop_comp fop =
  case fop of
  | FP_Add => λx y. fix_NaN (fp64_add roundTiesToEven x y)
  | FP_Sub => λx y. fix_NaN (fp64_sub roundTiesToEven x y)
  | FP_Mul => λx y. fix_NaN (fp64_mul roundTiesToEven x y)
  | FP_Div => λx y. fix_NaN (fp64_div roundTiesToEven x y) -/
noncomputable def fp_bop_comp : fp_bop → BitVec 64 → BitVec 64 → BitVec 64
  | .FP_Add => fun x y => fix_NaN (fp64_add .roundTiesToEven x y)
  | .FP_Sub => fun x y => fix_NaN (fp64_sub .roundTiesToEven x y)
  | .FP_Mul => fun x y => fix_NaN (fp64_mul .roundTiesToEven x y)
  | .FP_Div => fun x y => fix_NaN (fp64_div .roundTiesToEven x y)

/- HOL4: Definition fpfma_def:
  fpfma v1 v2 v3 = fix_NaN (fp64_mul_add roundTiesToEven v2 v3 v1) -/
noncomputable def fpfma (v₁ v₂ v₃ : BitVec 64) : BitVec 64 :=
  fix_NaN (fp64_mul_add .roundTiesToEven v₂ v₃ v₁)

/- HOL4: Definition fp_top_comp_def:
  fp_top_comp fop = fpfma -/
noncomputable def fp_top_comp (_ : fp_top) : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 :=
  fpfma

end fpSem
