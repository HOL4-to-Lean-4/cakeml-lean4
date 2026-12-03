import CakeML.Prelude.Hol

namespace integer

/- HOL4: integer$int_div, int_mod, int_quot and int_rem have no specifying equation at zero divisors. -/
noncomputable opaque divZero : Int → Int := fun _ => bool.ARB
noncomputable opaque modZero : Int → Int := fun _ => bool.ARB
noncomputable opaque quotZero : Int → Int := fun _ => bool.ARB
noncomputable opaque remZero : Int → Int := fun _ => bool.ARB

/- HOL4: integer$int_div rounds toward negative infinity on nonzero divisors. -/
noncomputable def int_div (x y : Int) : Int := if y = 0 then divZero x else x.fdiv y

/- HOL4: integer$int_mod is x - (x / y) * y when y ≠ 0. -/
noncomputable def int_mod (x y : Int) : Int := if y = 0 then modZero x else x.fmod y

/- HOL4: integer$int_quot rounds toward zero on nonzero divisors. -/
noncomputable def int_quot (x y : Int) : Int := if y = 0 then quotZero x else x.tdiv y

/- HOL4: integer$int_rem is x - (x quot y) * y when y ≠ 0. -/
noncomputable def int_rem (x y : Int) : Int := if y = 0 then remZero x else x.tmod y

/- HOL4: integer$ABS n = if n < 0 then ~n else n. -/
def ABS (n : Int) : Int := if n < 0 then -n else n

end integer
