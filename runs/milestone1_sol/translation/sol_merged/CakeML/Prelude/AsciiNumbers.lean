import CakeML.Prelude.Hol

namespace string

/- HOL4: string$isLower recognizes ASCII lowercase letters. -/
def isLower (c : char) : Prop := 97 ≤ c.toNat ∧ c.toNat ≤ 122
instance (c : char) : Decidable (isLower c) := inferInstanceAs (Decidable (_ ∧ _))

/- HOL4: string$isUpper recognizes ASCII uppercase letters. -/
def isUpper (c : char) : Prop := 65 ≤ c.toNat ∧ c.toNat ≤ 90
instance (c : char) : Decidable (isUpper c) := inferInstanceAs (Decidable (_ ∧ _))

/- HOL4: string$isDigit recognizes ASCII decimal digits. -/
def isDigit (c : char) : Prop := 48 ≤ c.toNat ∧ c.toNat ≤ 57
instance (c : char) : Decidable (isDigit c) := inferInstanceAs (Decidable (_ ∧ _))

/- HOL4: string$isAlpha c ⇔ isLower c ∨ isUpper c -/
def isAlpha (c : char) : Prop := isLower c ∨ isUpper c
instance (c : char) : Decidable (isAlpha c) := inferInstanceAs (Decidable (_ ∨ _))

/- HOL4: string$isAlphaNum c ⇔ isAlpha c ∨ isDigit c -/
def isAlphaNum (c : char) : Prop := isAlpha c ∨ isDigit c
instance (c : char) : Decidable (isAlphaNum c) := inferInstanceAs (Decidable (_ ∨ _))

/- HOL4: string$isHexDigit recognizes ASCII hexadecimal digits in either case. -/
def isHexDigit (c : char) : Prop :=
  isDigit c ∨ (97 ≤ c.toNat ∧ c.toNat ≤ 102) ∨ (65 ≤ c.toNat ∧ c.toNat ≤ 70)
instance (c : char) : Decidable (isHexDigit c) := inferInstanceAs (Decidable (_ ∨ _))

/- HOL4: string$isSpace c ⇔ (ORD c = 32) ∨ 9 ≤ ORD c ∧ ORD c ≤ 13 -/
def isSpace (c : char) : Prop := c.toNat = 32 ∨ (9 ≤ c.toNat ∧ c.toNat ≤ 13)
instance (c : char) : Decidable (isSpace c) := inferInstanceAs (Decidable (_ ∨ _))

end string

namespace ASCIInumbers

open string

/- HOL4: ASCIInumbers$UNHEX returns the value of a hexadecimal digit or zero. -/
def UNHEX (c : char) : Nat :=
  let n := c.toNat
  if isDigit c then n - 48
  else if 97 ≤ n ∧ n ≤ 102 then 10 + n - 97
  else if 65 ≤ n ∧ n ≤ 70 then 10 + n - 65
  else 0

/- HOL4: ASCIInumbers$s2n b f s = l2n b (MAP f (REVERSE s)) -/
def s2n (b : Nat) (f : char → Nat) (s : string) : Nat :=
  s.foldl (fun n c => b * n + f c % b) 0

/- HOL4: ASCIInumbers$num_from_dec_string = s2n 10 UNHEX -/
def num_from_dec_string : string → Nat := s2n 10 UNHEX

/- HOL4: ASCIInumbers$num_from_hex_string = s2n 16 UNHEX -/
def num_from_hex_string : string → Nat := s2n 16 UNHEX

/- HOL4: ASCIInumbers$HEX uses the ASCII digits and uppercase A through F. -/
def HEX (n : Nat) : char :=
  if n < 10 then UInt8.ofNat (48 + n)
  else if n < 16 then UInt8.ofNat (65 + n - 10) else 0

/- HOL4: ASCIInumbers$num_to_hex_string = n2s 16 HEX. -/
def num_to_hex_string (n : Nat) : string :=
  if n < 16 then [HEX n] else num_to_hex_string (n / 16) ++ [HEX (n % 16)]
termination_by n
decreasing_by omega

end ASCIInumbers
