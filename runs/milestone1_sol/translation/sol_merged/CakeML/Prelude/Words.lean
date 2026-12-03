import CakeML.Prelude.Hol

namespace bit

/- HOL4: bit$LOG2 has no specifying equation at zero. -/
noncomputable opaque log2Zero : Nat := bool.ARB

/- HOL4: bit$LOG2 = LOG 2. -/
noncomputable def LOG2 : Nat → Nat
  | 0 => log2Zero
  | n + 1 => Nat.log2 (n + 1)

/- HOL4: bit$MOD_2EXP x n = n MOD 2 ** x. -/
def MOD_2EXP (x n : Nat) : Nat := n % (2 ^ x)

/- HOL4: bit$BIT b n ⇔ BITS b b n = 1. -/
def BIT (b n : Nat) : Prop := n.testBit b = true

end bit

namespace fcp

/- HOL4: fcp$dimindex (:'a) = if FINITE (UNIV:'a set) then CARD UNIV else 1. -/
noncomputable def dimindex (α : Type u) : Nat :=
  @ite _ (pred_set.FINITE (pred_set.UNIV : pred_set.Set α)) (Classical.propDecidable _)
    (pred_set.CARD (pred_set.UNIV : pred_set.Set α)) 1

end fcp

namespace words

/- HOL4: words$dimword (:'a) = 2 ** dimindex (:'a). -/
def dimword (w : Nat) : Nat := 2 ^ w

/- HOL4: words$word_lo is unsigned strict word order. -/
def word_lo (x y : BitVec w) : Prop := x.toNat < y.toNat

/- HOL4: words$word_ls is unsigned weak word order. -/
def word_ls (x y : BitVec w) : Prop := x.toNat ≤ y.toNat

end words

namespace bitstring

/- HOL4: bitstring$v2w v : 'a word = FCP i. testbit i v. -/
def v2w (v : List Bool) : BitVec w :=
  BitVec.ofNat w (v.foldl (fun n b => 2 * n + b.toNat) 0)

end bitstring

namespace alignment

/- HOL4: alignment$align p w = (dimindex (:'a) - 1 '' p) w. -/
def align (p : Nat) (w : BitVec n) : BitVec n := (w >>> p) <<< p

/- HOL4: alignment$byte_align w = align (LOG2 (dimindex (:'a) DIV 8)) w. -/
noncomputable def byte_align (w : BitVec n) : BitVec n := align (bit.LOG2 (n / 8)) w

/- HOL4: alignment$byte_aligned w ⇔ byte_align w = w. -/
def byte_aligned (w : BitVec n) : Prop := byte_align w = w

end alignment

namespace byte

/- HOL4: byte$byte_index a be selects a byte by address and endianness. -/
def byte_index (a : BitVec n) (be : Bool) : Nat :=
  let bytes := n / 8
  let offset := a.toNat % bytes
  if be then 8 * (bytes - 1 - offset) else 8 * offset

/- HOL4: byte$get_byte a w be = w2w (w >>> byte_index a be). -/
def get_byte (a w : BitVec n) (be : Bool) : BitVec 8 :=
  BitVec.ofNat 8 (w >>> byte_index a be).toNat

/- HOL4: byte$set_byte replaces the selected eight-bit slice in a word. -/
def set_byte (a : BitVec n) (b : BitVec 8) (w : BitVec n) (be : Bool) : BitVec n :=
  let i := byte_index a be
  let mask := BitVec.ofNat n 255 <<< i
  (w &&& ~~~mask) ||| (BitVec.ofNat n b.toNat <<< i)

end byte
