import CakeML.Prelude.Maps
import CakeML.Prelude.Location

namespace relation

/- HOL4: relation$RTC is reflexive transitive closure. -/
inductive RTC (r : α → α → Prop) : α → α → Prop where
  | refl (x) : RTC r x x
  | step : r x y → RTC r y z → RTC r x z

/- HOL4: relation$TC is transitive closure by nonempty paths. -/
inductive TC (r : α → α → Prop) : α → α → Prop where
  | single : r x y → TC r x y
  | tail : TC r x y → r y z → TC r x z

/- HOL4: relation$inv_image R f = λx y. R (f x) (f y). -/
def inv_image (r : β → β → Prop) (f : α → β) (x y : α) : Prop := r (f x) (f y)

/- HOL4: relation$RESTRICT f R x = λy. if R y x then f y else ARB. -/
noncomputable def RESTRICT [Nonempty β] (f : α → β) (r : α → α → Prop) (x y : α) : β :=
  @ite _ (r y x) (Classical.propDecidable _) (f y) bool.ARB

/- HOL4: relation$approx R M x f ⇔ f = RESTRICT (λy. M (RESTRICT f R y) y) R x. -/
def approx [Nonempty β] (r : α → α → Prop) (m : (α → β) → α → β)
    (x : α) (f : α → β) : Prop :=
  f = RESTRICT (fun y => m (RESTRICT f r y) y) r x

/- HOL4: relation$the_fun R M x = @f. approx R M x f. -/
noncomputable def the_fun {α : Type u} {β : Type v} [Nonempty β] (r : α → α → Prop)
    (m : (α → β) → α → β) (x : α) : α → β :=
  bool.SELECT (approx r m x)

/- HOL4: relation$WFREC R M x = M (RESTRICT (the_fun (TC R)
  (λf v. M (RESTRICT f R v) v) x) R x) x. -/
noncomputable def WFREC {α : Type u} {β : Type v} [Nonempty β] (r : α → α → Prop)
    (m : (α → β) → α → β) (x : α) : β :=
  m (RESTRICT (the_fun (TC r) (fun f y => m (RESTRICT f r y) y) x) r x) x

end relation

namespace grammar

open pred_set
open finite_map

/- HOL4: inf = :'a + num -/
abbrev inf (β : Type v) := Sum β Nat

/- HOL4: symbol = TOK 'a | NT ('b inf) -/
inductive symbol (α : Type u) (β : Type v) where
  | TOK : α → symbol α β
  | NT : inf β → symbol α β
  deriving DecidableEq

/- HOL4: isTOK (TOK tok) = T ∧ isTOK (NT n) = F -/
def isTOK : symbol α β → Prop
  | .TOK _ => True
  | .NT _ => False

/- HOL4: destTOK (TOK tk, _) = SOME tk ∧ destTOK _ = NONE -/
def destTOK : symbol α β × γ → Option α
  | (.TOK t, _) => some t
  | _ => none

/- HOL4: grammar = <| start : 'b inf; rules : 'b inf |-> ('a,'b)symbol list set |> -/
structure grammar (α : Type u) (β : Type v) where
  start : inf β
  rules : fmap (inf β) (Set (List (symbol α β)))

/- HOL4: parsetree = Lf (('a,'b) symbol # 'locs) | Nd ('b inf # 'locs) (parsetree list) -/
inductive parsetree (α : Type u) (β : Type v) (γ : Type w) where
  | Lf : symbol α β × γ → parsetree α β γ
  | Nd : inf β × γ → List (parsetree α β γ) → parsetree α β γ

/- HOL4: ptree_loc (Lf(_,l)) = l ∧ ptree_loc (Nd(_,l) _) = l -/
def ptree_loc : parsetree α β γ → γ
  | .Lf (_, l) | .Nd (_, l) _ => l

/- HOL4: ptree_list_loc l = merge_list_locs (MAP ptree_loc l) -/
def ptree_list_loc (l : List (parsetree α β location.locs)) : location.locs :=
  location.merge_list_locs (l.map ptree_loc)

/- HOL4: ptree_head (Lf (tok,l)) = tok ∧ ptree_head (Nd (nt,l) children) = NT nt -/
def ptree_head : parsetree α β γ → symbol α β
  | .Lf (t, _) => t
  | .Nd (n, _) _ => .NT n

/- HOL4: valid_ptree G (Lf _) ⇔ T ∧
    valid_ptree G (Nd (nt,l) children) ⇔
      nt ∈ FDOM G.rules ∧ MAP ptree_head children ∈ G.rules ' nt ∧
      ∀pt. pt ∈ set children ⇒ valid_ptree G pt -/
def valid_ptree (g : grammar α β) (t : parsetree α β γ) : Prop :=
  match t with
  | .Lf _ => True
  | .Nd (n, _) cs =>
    (∃ rhs, FLOOKUP g.rules n = some rhs ∧ rhs (cs.map ptree_head)) ∧
    ∀ c : {c // c ∈ cs}, valid_ptree g c.val
termination_by sizeOf t
decreasing_by
  have h := List.sizeOf_lt_of_mem c.property
  simp_wf
  omega

/- HOL4: ptree_fringe (Lf (t,_)) = [t] ∧
    ptree_fringe (Nd _ children) = FLAT (MAP ptree_fringe children) -/
def ptree_fringe (t : parsetree α β γ) : List (symbol α β) :=
  match t with
  | .Lf (s, _) => [s]
  | .Nd _ cs => cs.attach.flatMap fun c => ptree_fringe c.val
termination_by sizeOf t
decreasing_by
  have h := List.sizeOf_lt_of_mem c.property
  simp_wf
  omega

/- HOL4: complete_ptree G pt ⇔ valid_ptree G pt ∧ ptree_head pt = NT G.start ∧
    ∀t. t ∈ set (ptree_fringe pt) ⇒ isTOK t -/
def complete_ptree (g : grammar α β) (t : parsetree α β γ) : Prop :=
  valid_ptree g t ∧ ptree_head t = .NT g.start ∧ ∀ s ∈ ptree_fringe t, isTOK s

/- HOL4: lfptree = :(α,β,one) parsetree -/
abbrev lfptree (α : Type u) (β : Type v) := parsetree α β Unit

/- HOL4: real_fringe (Lf t) = [t] ∧ real_fringe (Nd n ptl) = FLAT (MAP real_fringe ptl) -/
def real_fringe (t : parsetree α β γ) : List (symbol α β × γ) :=
  match t with
  | .Lf s => [s]
  | .Nd _ cs => cs.attach.flatMap fun c => real_fringe c.val
termination_by sizeOf t
decreasing_by
  have h := List.sizeOf_lt_of_mem c.property
  simp_wf
  omega

/- HOL4: valid_locs (Lf _) ⇔ T ∧ valid_locs (Nd (_,l) children) ⇔
   l = merge_list_locs (MAP ptree_loc children) ∧ ∀pt. MEM pt children ⇒ valid_locs pt -/
def valid_locs (t : parsetree α β location.locs) : Prop :=
  match t with
  | .Lf _ => True
  | .Nd (_, l) cs => l = ptree_list_loc cs ∧ ∀ c : {c // c ∈ cs}, valid_locs c.val
termination_by sizeOf t
decreasing_by
  have h := List.sizeOf_lt_of_mem c.property
  simp_wf
  omega

/- HOL4: valid_lptree G pt ⇔ valid_locs pt ∧ valid_ptree G pt -/
def valid_lptree (g : grammar α β) (t : parsetree α β location.locs) : Prop :=
  valid_locs t ∧ valid_ptree g t

/- HOL4: language G = {ts | ∃pt:(α,β)lfptree. complete_ptree G pt ∧ ptree_fringe pt = MAP TOK ts} -/
def language (g : grammar α β) : Set (List α) := fun ts =>
  ∃ pt : lfptree α β, complete_ptree g pt ∧ ptree_fringe pt = ts.map symbol.TOK

/- HOL4: derive G sf1 sf2 ⇔ ∃p sym rhs s. sf1 = p ++ [NT sym] ++ s ∧ sf2 = p ++ rhs ++ s ∧
    sym ∈ FDOM G.rules ∧ rhs ∈ G.rules ' sym -/
def derive (g : grammar α β) (sf₁ sf₂ : List (symbol α β)) : Prop :=
  ∃ pre n rhs post rhss, sf₁ = pre ++ [.NT n] ++ post ∧ sf₂ = pre ++ rhs ++ post ∧
    FLOOKUP g.rules n = some rhss ∧ rhss rhs

/- HOL4: Overload derives = λG. RTC (derive G) -/
abbrev derives (g : grammar α β) := relation.RTC (derive g)

end grammar
