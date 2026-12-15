# Review of audit findings

An auditor compared the Lean 4 module `PreludeNew` with its HOL4 source and reported the findings at the end of this message. Decide for each whether it is a true violation of the contract.
Judge only these findings. They can be right or wrong; check each against the files yourself.

- **V-P (preservation):** the Lean declaration does not have the meaning of the HOL4 one under the type mapping visible in the Lean library modules: a definition that differs on some input,
  or a statement that is weaker, stronger, a special case, false, vacuous or trivially true when the HOL4 one is not.
- **V-C (conservativity):** Lean proves a specific equation, about a constant in the mapped vocabulary, that the theorems HOL4 saves about that constant leave open.
- Not a violation: a different but equivalent formulation, a faithful choice of representation, auxiliary lemmas, missing proofs, style.

Files (working directory, read-only, stay inside it): `lean/` (the translation, comments removed), `hol4/cakeml/` (the HOL4 scripts), `hol4/export/` (the statements HOL4 saves, as HOL4 prints them). HOL4 library sources are not included. You can only read files.

The reference for V-C is the theorems HOL4 saves (`hol4/export/`), not unsaved kernel definitions.

Your final message is one JSON object and nothing else:

{"verdicts": [{"id": "F1", "verdict": "accept" or "reject", "class": "V-P" or "V-C" or "none", "reason": "<at most 80 words>"}]}

The HOL4 source of balanced_map is in hol4/HOL4-examples/balanced_bst/balanced_mapScript.sml (no saved statements for it are in hol4/export/).

Findings:

[
 {
  "id": "S1-BMAP-F1",
  "declaration": "balanced_map.invariant",
  "lean": "lean/CakeML/Prelude/BalancedMap.lean:45",
  "hol4": "hol4/HOL4-examples/balanced_bst/balanced_mapScript.sml:869",
  "class": "V-P",
  "explanation": "HOL requires key_ordered cmp k l Greater, i.e. cmp k k' = Greater for every key k' of the left subtree (key_ordered_def, line 847). Lean requires c k' x = LESS instead: the arguments are swapped, and the result is flipped. For a cmp that is not antisymmetric (invariant has no good_cmp assumption) the two differ. Example: c = fun _ _ => GREATER, t = Bin 2 0 v (Bin 1 1 v Tip Tip) Tip. HOL invariant holds (cmp 0 1 = Greater). Lean needs c 1 0 = LESS, which is false. The right-subtree conjunct (c x k = LESS) is correct. (The HOL4 source of balanced_map is hol4/HOL4-examples/balanced_bst/balanced_mapScript.sml; compare every balanced_map declaration you change with it.)",
  "repair": "every (fun k _ => c x k = GREATER) l ∧ every (fun k _ => c x k = LESS) r ∧ invariant c l ∧ invariant c r"
 },
 {
  "id": "S1-BMAP-F2",
  "declaration": "balanced_map.key_set",
  "lean": "lean/CakeML/Prelude/BalancedMap.lean:30",
  "hol4": "hol4/HOL4-examples/balanced_bst/balanced_mapScript.sml:188",
  "class": "V-P",
  "explanation": "HOL key_set cmp k = {k' | cmp k k' = Equal} has no type constraint, so its type is ('a -> 'b -> ordering) -> 'a -> 'b set. Lean fixes cmp to C α = α → α → ordering, so the polymorphism is lost. to_fmap (line 31, HOL line 825) inherits the same restriction: HOL to_fmap has type ('k -> 'b -> ordering) -> ('k,'v) balanced_map -> ('b set,'v) fmap. (The HOL4 source of balanced_map is hol4/HOL4-examples/balanced_bst/balanced_mapScript.sml; compare every balanced_map declaration you change with it.)",
  "repair": "def key_set (c : α → κ → ordering) (k : α) : set κ := fun x => c k x = EQUAL\ndef to_fmap (c : α → κ → ordering) : Tree α β → fmap (set κ) β"
 },
 {
  "id": "S1-BMAP-F3",
  "declaration": "balanced_map.compare",
  "lean": "lean/CakeML/Prelude/BalancedMap.lean:217",
  "hol4": "hol4/HOL4-examples/balanced_bst/balanced_mapScript.sml:761",
  "class": "V-P",
  "explanation": "HOL compare cmp1 cmp2 t1 t2 = list_cmp (pair_cmp cmp1 cmp2) (toAscList t1) (toAscList t2). list_compare has type ('a -> 'b -> ordering) -> 'a list -> 'b list -> ordering, and pair_compare compares 'a#'b with 'c#'d. So HOL compare has type ('a->'b->ordering) -> ('c->'d->ordering) -> ('a,'c) balanced_map -> ('b,'d) balanced_map -> ordering. Lean restricts both comparators to C α and C β, and both trees to the same type Tree α β, so the polymorphism is lost. (The HOL4 source of balanced_map is hol4/HOL4-examples/balanced_bst/balanced_mapScript.sml; compare every balanced_map declaration you change with it.)",
  "repair": "def compare (c : α → κ → ordering) (f : β → γ → ordering) (s : Tree α β) (t : Tree κ γ) := list_compare (fun p q => match c p.1 q.1 with | .EQUAL => f p.2 q.2 | r => r) (toAscList s) (toAscList t)"
 }
]

Use only the file viewing, listing and text search tools. Shell commands are not available in this run; do not request them.
