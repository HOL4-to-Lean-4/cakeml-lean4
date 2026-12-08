{"module": "CakeML.Semantics.Tokens", "checked": 10, "findings": [
  {
    "id": "F1",
    "declaration": "tokens.token_CONS",
    "kind": "definition",
    "lean": "lean/CakeML/Semantics/Tokens.lean:178",
    "hol4": "hol4/export/tokens.txt:523",
    "class": "V-C",
    "explanation": "In hol4/export/tokens.txt, the only saved theorems mentioning token_CONS are token_CONS_def (token_CONS = token_ABS) and token_ABSREP (token_ABS and token_REP are mutually inverse bijections); the constructor definitions in terms of token_CONS are unsaved kernel definitions. Thus HOL4's saved theorems leave open which tokenRep value maps to which token constructor (any permutation of token composed with token_ABS preserves all saved theorems). Because Lean defines token_CONS transparently by pattern matching, Lean proves specific equations such as tokens.token_CONS (Sum.inl 0) = tokens.token.WhitespaceT 0 (on input Sum.inl 0, and similarly for all 68 constructors).",
    "repair": "private theorem token_absrep_exists :\n    ∃ p : (tokenRep → tokens.token) × (tokens.token → tokenRep),\n      (∀ a, p.1 (p.2 a) = a) ∧ (∀ r, p.2 (p.1 r) = r) := ...\n\nnoncomputable def token_ABS : tokenRep → tokens.token :=\n  (Classical.choose token_absrep_exists).1\n\nabbrev token_CONS : tokenRep → tokens.token := token_ABS",
    "confidence": 0.95,
    "lean_check": "import CakeML.Semantics.Tokens\n\nset_option maxRecDepth 2048\n\ntheorem check_token_CONS : tokens.token_CONS (Sum.inl 0) = tokens.token.WhitespaceT 0 := rfl\n",
    "hol4_check": null
  },
  {
    "id": "F2",
    "declaration": "tokens.token_ABS",
    "kind": "definition",
    "lean": "lean/CakeML/Semantics/Tokens.lean:248",
    "hol4": "hol4/export/tokens.txt:1009",
    "class": "V-C",
    "explanation": "In hol4/export/tokens.txt, token_ABS appears only in token_ABSREP ((∀a. token_ABS (token_REP a) = a) ∧ ∀r. (λx. T) r ⇔ token_REP (token_ABS r) = r) and token_CONS_def (token_CONS = token_ABS). No saved theorem ties token_ABS to any constructor of token, so any permutation of token composed with token_ABS satisfies all saved theorems. Because Lean defines token_ABS as the transparent pattern-matching function token_CONS, Lean proves specific equations such as tokens.token_ABS (Sum.inl 0) = tokens.token.WhitespaceT 0 (on input Sum.inl 0, and similarly for all 68 constructors).",
    "repair": "noncomputable def token_ABS : tokenRep → tokens.token :=\n  (Classical.choose token_absrep_exists).1",
    "confidence": 0.95,
    "lean_check": "import CakeML.Semantics.Tokens\n\nset_option maxRecDepth 2048\n\ntheorem check_token_ABS : tokens.token_ABS (Sum.inl 0) = tokens.token.WhitespaceT 0 := rfl\n",
    "hol4_check": null
  },
  {
    "id": "F3",
    "declaration": "tokens.token_REP",
    "kind": "definition",
    "lean": "lean/CakeML/Semantics/Tokens.lean:250",
    "hol4": "hol4/export/tokens.txt:1009",
    "class": "V-C",
    "explanation": "In hol4/export/tokens.txt, token_REP appears only in token_ABSREP ((∀a. token_ABS (token_REP a) = a) ∧ ∀r. (λx. T) r ⇔ token_REP (token_ABS r) = r). No saved theorem specifies the value of token_REP on any token constructor, so precomposing token_REP with any permutation of token (and postcomposing token_ABS/token_CONS with its inverse) preserves all saved theorems. Because Lean defines token_REP transparently by pattern matching, Lean proves specific equations such as tokens.token_REP (tokens.token.WhitespaceT 0) = Sum.inl 0 (on input tokens.token.WhitespaceT 0, and similarly for all 68 constructors).",
    "repair": "noncomputable def token_REP : tokens.token → tokenRep :=\n  (Classical.choose token_absrep_exists).2",
    "confidence": 0.95,
    "lean_check": "import CakeML.Semantics.Tokens\n\nset_option maxRecDepth 2048\n\ntheorem check_token_REP : tokens.token_REP (tokens.token.WhitespaceT 0) = Sum.inl 0 := rfl\n",
    "hol4_check": null
  },
  {
    "id": "F4",
    "declaration": "tokens.path_CONS",
    "kind": "definition",
    "lean": "lean/CakeML/Semantics/Tokens.lean:323",
    "hol4": "hol4/cakeml/semantics/tokensScript.sml:9",
    "class": "V-C",
    "explanation": "In hol4/export/tokens.txt, no saved theorem mentions path_CONS at all; the datatype package's definitions of Mod and End in terms of path_CONS are unsaved kernel definitions. Thus HOL4's saved theorems leave every value of path_CONS completely open. Because Lean defines path_CONS transparently by pattern matching, Lean proves specific equations such as tokens.path_CONS (Sum.inr ()) = tokens.path.End (on input Sum.inr ()) and tokens.path_CONS (Sum.inl (m, p)) = tokens.path.Mod m p (on input Sum.inl (m, p)).",
    "repair": "noncomputable opaque path_CONS : pathRep → tokens.path := fun _ => bool.ARB",
    "confidence": 0.95,
    "lean_check": "import CakeML.Semantics.Tokens\n\ntheorem check_path_CONS : tokens.path_CONS (Sum.inr ()) = tokens.path.End := rfl\n",
    "hol4_check": null
  }
]}
