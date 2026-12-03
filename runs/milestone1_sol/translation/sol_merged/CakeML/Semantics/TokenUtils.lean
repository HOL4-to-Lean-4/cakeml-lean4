import CakeML.Semantics.Tokens
import CakeML.Prelude.Grammar

namespace tokenUtils

/- HOL4: Definition isInt_def[simp]:
  isInt (IntT i) = T ∧
  isInt _ = F -/
def isInt : tokens.token → Prop
  | .IntT _ => True
  | _ => False

/- HOL4: Definition isString_def[simp]:
  isString (StringT _) = T ∧
  isString _ = F -/
def isString : tokens.token → Prop
  | .StringT _ => True
  | _ => False

/- HOL4: Definition isAlphaT_def[simp]:
  isAlphaT (AlphaT s) = T ∧
  isAlphaT _ = F -/
def isAlphaT : tokens.token → Prop
  | .AlphaT _ => True
  | _ => False

/- HOL4: Definition isSymbolT_def[simp]:
  isSymbolT (SymbolT s) = T ∧
  isSymbolT _ = F -/
def isSymbolT : tokens.token → Prop
  | .SymbolT _ => True
  | _ => False

/- HOL4: Definition isAlphaSym_def[simp]:
  isAlphaSym (AlphaT _) = T ∧
  isAlphaSym (SymbolT _) = T ∧
  isAlphaSym _ = F -/
def isAlphaSym : tokens.token → Prop
  | .AlphaT _ => True
  | .SymbolT _ => True
  | _ => False

/- HOL4: Definition isTyvarT_def[simp]:
  isTyvarT (TyvarT _) = T ∧
  isTyvarT _ = F -/
def isTyvarT : tokens.token → Prop
  | .TyvarT _ => True
  | _ => False

/- HOL4: Definition isWhitespaceT_def[simp]:
  (isWhitespaceT (WhitespaceT _) ⇔ T) ∧
  (isWhitespaceT _ ⇔ F) -/
def isWhitespaceT : tokens.token → Prop
  | .WhitespaceT _ => True
  | _ => False

/- HOL4: Definition isCharT_def[simp]:
  (isCharT (CharT _) ⇔ T) ∧
  (isCharT _ ⇔ F) -/
def isCharT : tokens.token → Prop
  | .CharT _ => True
  | _ => False

/- HOL4: Definition isWordT_def[simp]:
  (isWordT (WordT _) ⇔ T) ∧
  (isWordT _ ⇔ F) -/
def isWordT : tokens.token → Prop
  | .WordT _ => True
  | _ => False

/- HOL4: Definition isLongidT_def[simp]:
  (isLongidT (LongidT _ _) ⇔ T) ∧
  (isLongidT _ ⇔ F) -/
def isLongidT : tokens.token → Prop
  | .LongidT _ _ => True
  | _ => False

/- HOL4: Definition destLongidT_def[simp]:
  (destLongidT (LongidT str s) = SOME (str,s)) ∧
  (destLongidT _ = NONE) -/
def destLongidT : tokens.token → Option (tokens.path × mlstring.mlstring)
  | .LongidT p s => some (p, s)
  | _ => none

/- HOL4: Definition destTyvarPT_def[simp]:
  (destTyvarPT (Lf (TOK (TyvarT s),_)) = SOME s) ∧
  (destTyvarPT _ = NONE) -/
def destTyvarPT : grammar.parsetree tokens.token β γ → Option mlstring.mlstring
  | .Lf (.TOK (.TyvarT s), _) => some s
  | _ => none

/- HOL4: Definition destLf_def[simp]:
  (destLf (Lf (x,_)) = SOME x) ∧ (destLf _ = NONE) -/
def destLf : grammar.parsetree α β γ → Option (grammar.symbol α β)
  | .Lf (x, _) => some x
  | _ => none

/- HOL4: Definition destTOK_def[simp]:
  (destTOK (TOK t) = SOME t) ∧ (destTOK _ = NONE) -/
def destTOK : grammar.symbol α β → Option α
  | .TOK x => some x
  | _ => none

/- HOL4: Definition destAlphaT_def[simp]:
  (destAlphaT (AlphaT s) = SOME s) ∧ (destAlphaT _ = NONE) -/
def destAlphaT : tokens.token → Option mlstring.mlstring
  | .AlphaT x => some x
  | _ => none

/- HOL4: Definition destSymbolT_def[simp]:
  (destSymbolT (SymbolT s) = SOME s) ∧
  (destSymbolT _ = NONE) -/
def destSymbolT : tokens.token → Option mlstring.mlstring
  | .SymbolT x => some x
  | _ => none

/- HOL4: Definition destIntT_def[simp]:
  (destIntT (IntT i) = SOME i) ∧
  (destIntT _ = NONE) -/
def destIntT : tokens.token → Option Int
  | .IntT x => some x
  | _ => none

/- HOL4: Definition destCharT_def[simp]:
  (destCharT (CharT c) = SOME c) ∧
  (destCharT _ = NONE) -/
def destCharT : tokens.token → Option string.char
  | .CharT x => some x
  | _ => none

/- HOL4: Definition destStringT_def[simp]:
  (destStringT (StringT s) = SOME s) ∧
  (destStringT _ = NONE) -/
def destStringT : tokens.token → Option mlstring.mlstring
  | .StringT x => some x
  | _ => none

/- HOL4: Definition destWordT_def[simp]:
  (destWordT (WordT w) = SOME w) ∧
  (destWordT _ = NONE) -/
def destWordT : tokens.token → Option Nat
  | .WordT x => some x
  | _ => none

/- HOL4: Definition destFFIT_def[simp]:
  (destFFIT (FFIT s) = SOME s) ∧
  (destFFIT _ = NONE) -/
def destFFIT : tokens.token → Option mlstring.mlstring
  | .FFIT x => some x
  | _ => none

/- HOL4: Definition destREPLIDT_def[simp]:
  (destREPLIDT (REPLIDT s) = SOME s) ∧
  (destREPLIDT _ = NONE) -/
def destREPLIDT : tokens.token → Option mlstring.mlstring
  | .REPLIDT x => some x
  | _ => none

/- HOL4: destLongidT t = SOME strs ⇔ ∃str s. t = LongidT str s ∧ strs = (str, s) -/
theorem destLongidT_EQ_SOME (t : tokens.token) (strs : tokens.path × mlstring.mlstring) :
    destLongidT t = some strs ↔ ∃ str s, t = .LongidT str s ∧ strs = (str, s) := by sorry

/- HOL4: destAlphaT t = SOME s ⇔ t = AlphaT s -/
theorem destAlphaT_EQ_SOME (t : tokens.token) (s : mlstring.mlstring) :
    destAlphaT t = some s ↔ t = .AlphaT s := by sorry

/- HOL4: destSymbolT t = SOME s ⇔ t = SymbolT s -/
theorem destSymbolT_EQ_SOME (t : tokens.token) (s : mlstring.mlstring) :
    destSymbolT t = some s ↔ t = .SymbolT s := by sorry

end tokenUtils
