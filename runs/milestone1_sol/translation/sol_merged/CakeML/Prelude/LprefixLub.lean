import CakeML.Prelude.Hol

namespace lprefix_lub

/- HOL4: lprefix_lub$lprefix_lub ls lub ⇔
  (!ll. ll ∈ ls ⇒ LPREFIX ll lub) ∧
  (∀ub. (!ll. ll ∈ ls ⇒ LPREFIX ll ub) ⇒ LPREFIX lub ub) -/
def lprefix_lub (ls : pred_set.Set (llist.llist α)) (lub : llist.llist α) : Prop :=
  (∀ ll, ll ∈ ls → llist.LPREFIX ll lub) ∧
  (∀ ub, (∀ ll, ll ∈ ls → llist.LPREFIX ll ub) → llist.LPREFIX lub ub)

end lprefix_lub
