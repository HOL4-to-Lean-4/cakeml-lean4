import CakeML.Compiler.Backend.Semantics.FlatSem
open flatSem

/-- An integer literal produces a non-unit singleton. The saved singleton
pattern accepts it, whereas the declaration evaluator returns a type error. -/
theorem Refuted.evaluate_def : ¬ (type_of% @flatSem.evaluate_def) := by
  intro h
  let s : state Unit Unit := ⟨0, [], ⟨fun _ f _ _ => .Oracle_return f [], (), []⟩,
    [], ⟨fun _ _ => none, fun _ => ((), [])⟩, fun _ _ => False⟩
  have hd := (@h Unit Unit).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s (.Lit .None (.IntLit 0))
  simp [evaluate_dec, evaluate, Unitv] at hd
