# Conventions of the Lean translation (CakeML milestone 1, stage 1)

This file tells the stage-2 statement writer and later milestones how HOL4 names, types and notation are
written in Lean. `NAMES.tsv` is the machine-readable list of every name. The module docstrings and the
`/- HOL4: ... -/` comment above each declaration give the details.

## 1. Modules, namespaces, opens

* One module per HOL4 theory (see `../MODULES.tsv`). Everything of theory `thy` is in `namespace thy`, so
  HOL4 `thy$name` is Lean `thy.name` unless section 5 says otherwise.
* `namespace` is a Lean keyword. The theory `namespace` is the Lean namespace `«namespace»`.
  `namespace.nsLookup` still parses as a qualified name; to open it, write `open «namespace»`.
* Datatype constructors are `export`ed into the theory namespace (`ast.Lit`, `semanticPrimitives.Conv`,
  `«namespace».Bind`, ...). Exceptions are listed in section 6.
* HOL4 library constants and the HOL4 example theories are in `CakeML/Prelude/*.lean`, all imported by
  `CakeML.lean`:

| Module | Lean namespace | HOL4 theories |
|---|---|---|
| `CakeML.Prelude.Core` | `HOL` | bool, combin, marker, num, arithmetic, prim_rec, While, bit, logroot, option, pair, basicSize, sum, relation |
| `CakeML.Prelude.List` | `HOL` | list, rich_list, indexedLists, sorting, mergesort, list part of ternaryComparisons |
| `CakeML.Prelude.PredSet` | `HOL` | pred_set, bag (what CakeML uses) |
| `CakeML.Prelude.FiniteMap` | `HOL` | finite_map, alist |
| `CakeML.Prelude.Toto` | `HOL` | ternaryComparisons (`ordering`), toto, comparison |
| `CakeML.Prelude.String` | `HOL` | string, numposrep, ASCIInumbers |
| `CakeML.Prelude.Int` | `HOL` | integer |
| `CakeML.Prelude.Words` | `HOL` | fcp, words, integer_word, bitstring, alignment, byte |
| `CakeML.Prelude.Sptree` | type `HOL.spt`, functions in `sptree` | sptree |
| `CakeML.Prelude.Llist` | `HOL` (plus `HOL.llist.fromList`, `HOL.llist.toList`) | llist, lprefix_lub |
| `CakeML.Prelude.SetSep` | `set_sep` | set_sep (hoare-triple example) |
| `CakeML.Prelude.Real` | `HOL` | realax, real (only what binary_ieee needs) |
| `CakeML.Prelude.Ieee` | `HOL` | binary_ieee, machine_ieee (64-bit part) |
| `CakeML.Prelude.Location` | `location` | location (context-free example) |
| `CakeML.Prelude.Grammar` | `grammar` | grammar (context-free example) |

* Each theory module starts with `open Classical` and opens `HOL` and the namespaces of its ancestors:

| Module (namespace) | `open` inside the namespace |
|---|---|
| Misc (`misc`) | `HOL` |
| Mllist (`mllist`), Mlstring (`mlstring`) | `HOL` |
| Namespace (`«namespace»`) | `HOL` |
| Tokens (`tokens`) | `HOL mlstring` |
| Ast (`ast`) | `HOL mlstring «namespace»` |
| Ffi (`ffi`) | `HOL mlstring` |
| FpSem (`fpSem`) | `HOL ast` |
| LexerFun (`lexer_fun`) | `HOL location tokens mlstring` |
| TokenUtils (`tokenUtils`) | `HOL tokens mlstring` |
| NamespaceProps (`namespaceProps`) | `HOL «namespace»` |
| Gram (`gram`) | `HOL tokens mlstring location` |
| SemanticPrimitives (`semanticPrimitives`) | `HOL misc ast «namespace» ffi fpSem mlstring` |
| Evaluate (`evaluate`) | `HOL misc ast «namespace» ffi fpSem mlstring semanticPrimitives` |
| TypeSystem (`typeSystem`) | `HOL ast «namespace» semanticPrimitives mlstring` |
| PrimTypes (`primTypes`) | `HOL ast «namespace» ffi mlstring semanticPrimitives evaluate typeSystem` |
| TypeSoundInvariants (`typeSoundInvariants`) | `HOL ast «namespace» semanticPrimitives typeSystem namespaceProps mlstring` |
| CmlPtreeConversion (`cmlPtreeConversion`) | `HOL tokens mlstring gram tokenUtils ast «namespace»` |
| Semantics (`semantics`) | `HOL tokens mlstring ast ffi gram grammar cmlPtreeConversion evaluate typeSystem primTypes`, then `open semanticPrimitives hiding state` |
| SemanticPrimitivesProps (`semanticPrimitivesProps`) | `HOL mlstring ast «namespace» ffi semanticPrimitives namespaceProps` |
| TypeSysProps (`typeSysProps`) | `HOL mlstring ast «namespace» semanticPrimitives typeSystem typeSoundInvariants` |
| Weakening (`weakening`) | `HOL mlstring ast «namespace» typeSystem typeSysProps` |
| PrimSemEnv (`primSemEnv`) | no definitions (the theory has none) |
| EvaluateProps (`evaluateProps`) | `HOL mlstring ast «namespace» ffi semanticPrimitives evaluate semanticPrimitivesProps` |
| TypeSound (`typeSound`) | `HOL` |

  Stage 2 can open more namespaces as needed. Inside `namespace thy`, a name declared in `thy` always wins
  over an opened name with the same last component. Where two opened namespaces declare the same short
  name (section 7), qualify it.
* `namespace Aux` holds only helper lemmas and fuelled helpers used to define something (termination
  measures, `Aux.Lnext_fuel`, `Aux.spts_to_alist_fuel`, `Aux.mkReal`, `Aux.IsCut`). They are not HOL4 constants
  and statements must not use them.
* The tactic macros `hol_decr` (Prelude/List), `eval_decr` (Evaluate) and `next_sym_leaf` (LexerFun) are
  only used in `decreasing_by` blocks.

## 2. Type mapping (the same everywhere)

| HOL4 | Lean |
|---|---|
| `bool` | `Prop` (also in datatype fields and record fields, e.g. the first argument of `Loc`) |
| `T`, `F`, `~`, `/\`, `\/`, `==>`, `<=>`, `!`, `?`, `?!` | `True`, `False`, `¬`, `∧`, `∨`, `→`, `↔` (or `=` on `Prop`), `∀`, `∃`, `∃!` |
| `num` | `Nat` (`SUC n` = `n + 1`, `0`; `-` is truncated subtraction in both; `DIV`/`MOD` are `/`/`%`, and `n DIV 0 = 0`, `n MOD 0 = n` hold in both systems) |
| `int` | `Int`; `&n` is the coercion `(n : Int)` (or `HOL.int_of_num n`); `+ - * < <=` and unary `-` are Lean's |
| int `/`, `%`, `quot`, `rem` | `HOL.int_div`, `HOL.int_mod` (floor), `HOL.int_quot`, `HOL.int_rem` (truncating); by `0` they are unspecified (opaque, section 9) |
| `'a # 'b`, `(x, y)`, `FST`, `SND` | `α × β`, `(x, y)`, `Prod.fst` / `.1`, `Prod.snd` / `.2` |
| `'a list`, `[]`, `h::t`, `++` | `List α`, `[]`, `h :: t`, `++` |
| `'a option`, `SOME`, `NONE` | `Option α`, `some`, `none` |
| `'a + 'b`, `INL`, `INR` | `Sum α β`, `Sum.inl`, `Sum.inr` |
| `one` / `()` | `Unit` / `()` |
| `'a set` | `HOL.set α := α → Prop`; `x ∈ s` (instance) and `HOL.IN x s` both mean `s x` |
| `'a |-> 'b` (finite map) | `HOL.fmap α β`: a structure `look : α → Option β` plus a proof that the support is finite; equality is extensional, as in HOL4 |
| `char` | `HOL.char`: a structure with one field `val : Fin 256`; `ORD c = c.val.val`; `CHR n` for `n < 256` |
| `string` | `HOL.string := List char` |
| `mlstring` | `mlstring.mlstring`, single constructor `mlstring.implode : string → mlstring` (HOL4 `strlit`, `mlstring.strlit` is an abbrev) |
| `'a word` | `HOL.word α := BitVec (dimindex α)` |
| numeric types `:8`, `:32`, `:64` | `Fin 8`, `Fin 32`, `Fin 64` (`dimindex (Fin n) = n` for `n ≥ 1`); `word8 = word (Fin 8)`, `word64 = word (Fin 64)` |
| `('t,'w) float` | `HOL.float τ ω` (structure `Sign Exponent Significand`) |
| `real` | `HOL.real`, Dedekind cuts of `Rat` (section 10) |
| `'a llist` | `HOL.llist α` (`rep : Nat → Option α` with "once none, always none") |
| `'a spt`, `num_map`, `num_set` | `HOL.spt α`, `HOL.num_map α = spt α`, `HOL.num_set = spt Unit` (misc has its own copies, section 7) |
| `ordering` (`cpn`) | `HOL.ordering` with constructors `LESS EQUAL GREATER` (also `HOL.Less`, `HOL.Equal`, `HOL.Greater`) |
| type variables `'a 'ffi ...` | implicit Lean type variables `{α : Type}`, `{ffi : Type}` / `{φ : Type}` ... |

* `if` on a `Prop` condition uses classical decidability: keep `open Classical` in every file.
* All modules are `noncomputable section`.

## 3. Literals and notation

* Number literals of type `num`/`int` are Lean numerals. Word literals `5w` are `(5 : word α)` (BitVec numerals,
  same as `n2w 5`); `n2w n`, `w2n w`, `w2w w` are `HOL.n2w n`, `HOL.w2n w`, `HOL.w2w w`.
* HOL4 string literal `"abc"` (a `string`): `HOL.lit "abc"`. Character `#"a"`: `HOL.chr 'a'`.
  mlstring literal `strlit "abc"` / `«abc»`: `mlstring.mlit "abc"`. These three helpers (ASCII only) are not HOL4
  constants (no NAMES.tsv rows).
* Word bits: `w ' i` is `HOL.fcp_index w i`; `(i :+ b) w` is `HOL.FCP_UPDATE i b w`; word operators are
  `word_add` (`+`), `word_sub`, `word_mul`, `word_2comp` (unary `-`), `word_1comp` (`~`), `word_and` (`&&`),
  `word_or` (`||`), `word_xor` (`??`), `word_lsl` (`<<`), `word_lsr` (`>>>`), `word_asr` (`>>`), `word_ror` (`#>>`),
  `word_rol` (`#<<`); the arithmetic and logic ones are abbrevs of the BitVec operators, so `a + b` also works.
* Sets: `{}` = `HOL.EMPTY`, `UNIV` / `𝕌(:α)` = `HOL.UNIV`, `x INSERT s` / `{x; y}` = `INSERT x (INSERT y EMPTY)`,
  `s ∪ t` = `UNION s t`, `s ∩ t` = `INTER s t`, `s DIFF t` = `DIFF s t`, `s DELETE x`, `COMPL`, `s ⊆ t` = `SUBSET s t`,
  `{f x | P x}` / `{x | P x}` = `fun y => ∃ x, f x = y ∧ P x` / `fun x => P x` (or `GSPEC`), `set l` = `LIST_TO_SET l`,
  `IMAGE`, `BIGUNION`, `DISJOINT`, `FINITE`, `CARD`, `SUM_IMAGE` (`SIGMA`).
* Finite maps: `FEMPTY`, `f ' x` = `FAPPLY f x`, `f |+ (k, v)` = `FUPDATE f (k, v)`, `f |++ l` = `FUPDATE_LIST f l`,
  `FLOOKUP f x` (= `f.look x`), `FDOM f` (a set; `x ∈ FDOM f`), `FRANGE`, `f ⊑ g` = `SUBMAP f g`, `f ⊌ g` = `FUNION f g`,
  `f \\ k` = `fdomsub f k`, `DRESTRICT`, `FDIFF`, `f o_f g` = `o_f f g`, `FEVERY`, `fmap_rel`, `alist_to_fmap`, `ALOOKUP`.
* `(a =+ b) f` = `HOL.UPDATE a b f`; `f o g` = `f ∘ g`; `I`, `K`, `S`, `C`/`flip`, `W` are `HOL.I` etc.
* `@x. P x` = `HOL.SELECT P`; `ARB` = `HOL.ARB` (= `SELECT (fun _ => False)`, as in HOL4); `some x. P x` = `HOL.option_some P`;
  `LEAST n. P n` = `HOL.LEAST P`; `THE`, `IS_SOME`, `IS_NONE`, `OPTION_MAP`, `OPTION_BIND`, ... are in `HOL`.
* `f ## g` = `HOL.PAIR_MAP f g`; `UNCURRY`, `CURRY`, `LEX`, `pair_size`.
* `R^*` = `HOL.RTC R`, `R^+` = `HOL.TC R`.
* `semanticPrimitives`: `env1 +++ env2` = `extend_dec_env env1 env2` is a scoped infix (`open semanticPrimitives`).
* `case x of ...` and `PMATCH`/`PMATCH_ROW` are Lean `match`. Theory `_CASE` constants (e.g. `exp_CASE`) are not
  translated: write `match` (section 11).
* Record field access `s.clock` is the Lean projection `s.clock`; `s with clock := c` is `{ s with clock := c }`;
  `s with clock updated_by f` is `{ s with clock := f s.clock }`. The `_fupd` constants are not translated.
  HOL4 record types are Lean `structure`s with the HOL4 field names; the record constructor `recordtype.R` is
  `thy.R.mk`, the field `recordtype.R.seldef.f` is `thy.R.f`. The location record of the example theory is
  special: `l.row` = `location.locnrow l`, `l.col` = `location.locncol l` (see Prelude/Location).

## 4. Overloads

Overloads that HOL4 exports are Lean `abbrev`s (or instances) under the overload name:
`mlstring.strlit` (= `implode`), `mlstring.flip_ord`, `<` / `<=` on `mlstring` (instances for `mlstring_lt` /
`mlstring_le`), `misc.LLOOKUP`, `ast.Var` (= `Ident`), `gram.mkNT`, `gram.NN`, `gram.TK`, `grammar.derives`,
`semanticPrimitivesProps.SFV`, `typeSysProps.tmenv_dom`, `semanticPrimitives.+++`, string overloads
`HOL.STRING`, `HOL.CONCAT`, `HOL.STRCAT`, `HOL.STRLEN`, `HOL.char_cmp`, `HOL.string_cmp`, comparison overloads
`HOL.Less/Equal/Greater`, `HOL.PERMUTES`, word overloads `HOL.UINT_MAXw` etc.
Local overloads (`[local]`) are not HOL4 constants and are written out: in cmlPtreeConversion `lift` =
`OPTION_MAP`, `f ' x` = `OPTION_BIND x f`; in mlstring `size_limit` = `2048`; in semanticPrimitives
`w64lit`, `f64lit` are not translated (write their expansion).

## 5. Renamed constants and types (Lean name differs from the default `thy.name`)

| HOL4 | Lean | Module | Why |
|---|---|---|---|
| `fpSem$fp_cmp` (type) | `fpSem.fp_cmp_t` | Semantics/FpSem | the constant `fpSem.fp_cmp` has the same name |
| `semantics$semantics` (type) | `semantics.semantics_t` | Semantics/Semantics | the constant `semantics.semantics` has the same name |
| `misc$Nil`, `misc$List`, `misc$Append` (ctors of `app_list`) | `misc.app_list.Nil`, `misc.app_list.List`, `misc.app_list.Append` | Misc/Misc | not exported (`List` clashes with Lean's `List`) |
| `bool$@` | `HOL.SELECT` | Prelude/Core | binder syntax |
| `option$some` | `HOL.option_some` | Prelude/Core | `some` is the Option constructor |
| `pair$##` | `HOL.PAIR_MAP` | Prelude/Core | infix symbol |
| `realax$real_lte` | `HOL.real_le` | Prelude/Real | |
| `binary_ieee$float_value` (constant) | `HOL.float_value_of` | Prelude/Ieee | the type `HOL.float_value` has the same name |
| `binary_ieee$float_compare` (type) | `HOL.float_compare_t` | Prelude/Ieee | the constant `HOL.float_compare` has the same name |
| HOL4 core constants (`T`, `/\`, `+`, `DIV`, `SUC`, `CONS`, `SOME`, `INL`, `int_add`, ...) | Lean core (`True`, `And`, `HAdd.hAdd`, `HDiv.hDiv`, `Nat.succ`, `List.cons`, `Option.some`, `Sum.inl`, ...) | | `lib` rows at the end of NAMES.tsv |

* `cmlPtreeConversion`: the definition `mpop_anonscope_def` defines the constant `mpopscope`, which is
  `cmlPtreeConversion.mpopscope` (the HOL4 constant name).
* HOL4 `Inductive` rules have no names in the scripts; the Lean constructor names are in section 8.
* Theorem rows of NAMES.tsv keep the default `thy.name`; no theorem name collides with a definition.

## 6. Constructors that need a dot or a qualified name

Some constructors clash with Lean names once their namespace is opened. Write them with dot notation
where the expected type is known (`.Add`, `.Char c`), or qualified:
* `ast`: `Add Sub Mul Div Mod Neg And Or Xor Not Char Equal` (e.g. `ast.Char c`, `.Equal`), and in practice
  also `.Float64 w` in `lit`.
* `semanticPrimitives.store_v.Thunk` (`.Thunk`; Lean has `Thunk`).
* `typeSystem.tenv_val_exp.Empty` (`.Empty`; Lean has `Empty`).
* `tokens.path` constructors `End` and `Mod` (write `.End`, `.Mod m p` or `tokens.path.Mod`; `Mod` is also an
  `ast.arith` constructor and a Lean class).
* Not exported at all: `misc.app_list.{List, Append, Nil}`, `HOL.float_value.{Float, Infinity, NaN}`,
  `HOL.float_compare_t.{LT, EQ, GT, UN}`, constructors of `Aux` types.
* Parse trees: `grammar.Lf`, `grammar.Nd`; grammar symbols `grammar.TOK`, `grammar.NT` (see section 7).

## 7. Same short name in two namespaces

| Short name | Meanings |
|---|---|
| `state` | `semanticPrimitives.state` (record, evaluation state) and `semantics.state` (record of the semantics theory) |
| `thunk_op` | `ast.thunk_op` (type) and `semanticPrimitives.thunk_op` (function) |
| `num_set`, `num_map` | `misc.num_set` / `misc.num_map` and `HOL.num_set` / `HOL.num_map` (same definitions) |
| `symbol` | `lexer_fun.symbol` (lexer symbols) and `grammar.symbol` (TOK/NT) |
| `locs` | `location.locs` (constructor `location.Locs`) and `ast.locs` |
| `collate` | `mllist.collate` and `mlstring.collate` |
| `lit` | `HOL.lit` (string-literal helper) and `ast.lit` (type) |
| `destTOK` | `grammar.destTOK` (on pairs) and `tokenUtils.destTOK` |
| `mapi` | `mllist.mapi` and `sptree.mapi` |
| `num_cmp` (also `int_cmp`, `str_cmp`) | `HOL.num_cmp` (toto) and `semanticPrimitives.num_cmp` |

## 8. Inductive relations

* HOL4 rules `A ∧ B ∧ ... ⇒ concl` are curried: `A → B → ... → concl`; `T ⇒ concl` is just `concl`.
  The rule's universally quantified variables are implicit arguments of the constructor.
* A recursive occurrence under a HOL4 function is unfolded into an equivalent pointwise form (Lean
  rejects nested occurrences under `LIST_REL`/`EVERY`/`nsAll2`):
  * `LIST_REL (R ...) xs ys` ↦ `LENGTH xs = LENGTH ys` and `∀ i, i < LENGTH xs → R ... (EL i xs) (EL i ys)`;
  * `EVERY (λv. R ... v t) vs` ↦ `∀ x, MEM x vs → R ... x t`;
  * `nsAll2 (λi v (tvs,t). type_v tvs ... v t) env.v E` ↦ `nsAll2 (fun _ _ _ => True) env.v E` and
    `∀ i x y, nsLookup env.v i = some x → nsLookup E i = some y → type_v y.1 ... x y.2`.
* `typeSystem.type_e` rules `handle` and `mat`: HOL4's `∀((p,e) :: set pes). ∃bindings. A ∧ B ∧ type_e ...` is
  written with an explicit argument `bs : pat × exp → List (varN × t)` choosing `bindings` for each pair and two
  hypotheses `∀ pe, IN pe (LIST_TO_SET pes) → ...` (equivalent by choice).
* Constructor names, in HOL4 rule order:
  * `typeSystem.type_p`: `pany pvar plit_int plit_char plit_str plit_word8 plit_word64 pcon_some pcon_none pref pas ptannot`;
    `typeSystem.type_ps`: `nil cons` (mutual with `type_p`).
  * `typeSystem.type_e`: `lit_int lit_char lit_str lit_word8 lit_word64 lit_float64 raise handle con_some con_none var fn
    app log «if» mat «let» letrec tannot lannot «open» assert`; `type_es`: `nil cons`; `type_funs`: `nil cons`
    (one mutual block).
  * `typeSystem.type_d`: `dlet_poly dlet_mono dletrec dtype dtabbrev dexn dopen dmod dlocal`; `type_ds`: `nil cons`.
    `type_d`'s first argument (HOL4 `extra_checks : bool`) is a `Prop`.
  * `typeSoundInvariants.type_v`: `lit_int lit_char lit_str lit_word8 lit_word64 lit_float64 conv_some conv_none closure
    recclosure loc_ref loc_w8array loc_varray vectorv`.
  * Prelude: `HOL.RTC` (`refl`, `step`), `HOL.TC` (`base`, `step`), `HOL.FINITE` (`empty`, `insert`), `HOL.LFINITE`
    (`nil`, `cons`), `HOL.llength_rel` (`nil`, `cons`), `HOL.eventually` (`now`, `later`).
* Induction and case-analysis theorems of HOL4 (`type_e_ind`, `type_e_cases`, ...) correspond to Lean's
  `.rec` / `cases`; stage 2 states them as theorems.

## 9. Opaque constants (ALLOW_OPAQUE.txt)

HOL4 leaves some values unspecified (a `new_specification`, a missing pattern of a function that HOL4 does
not complete with a fixed value, or the abstraction function outside the representing set). These are
modelled by an `opaque` constant that the Lean definition uses in exactly that case, so nothing about the
value can be proved, as in HOL4. They are in namespace `HOL`, except the four theory-level ones listed after
the table:

| Opaque | Used for |
|---|---|
| `HD_nil`, `LAST_nil` | `HD []`, `LAST []` (Prelude/List) |
| `SEG_unspec` | `SEG (SUC m) k []` (Prelude/List) |
| `THE_NONE` | `THE NONE` (Prelude/Core) |
| `OUTL_unspec`, `OUTR_unspec` | `OUTL (INR y)`, `OUTR (INL x)` (Prelude/Core) |
| `LEAST_unspec` | `LEAST P` when no number satisfies `P` (Prelude/Core) |
| `LOG_unspec` | `LOG a n` outside `1 < a ∧ 0 < n` (Prelude/Core) |
| `int_div_unspec`, `int_mod_unspec`, `int_quot_unspec`, `int_rem_unspec` | `i / 0`, `i % 0`, `i quot 0`, `i rem 0` (Prelude/Int) |
| `FAPPLY_unspec` | `f ' x` for `x ∉ FDOM f`; one value per type, the same for every map and key, as `FEMPTY ' x` in HOL4 (Prelude/FiniteMap) |
| `FUN_FMAP_unspec` | `FUN_FMAP f P` for infinite `P` (Prelude/FiniteMap) |
| `MAP_KEYS_unspec` | values of `MAP_KEYS f fm` when `f` is not injective on `FDOM fm` (the domain is still `IMAGE f (FDOM fm)`) |
| `CARD_unspec` | `CARD s` for infinite `s` (Prelude/PredSet) |
| `CHR_unspec` | `CHR n` for `n ≥ 256` (Prelude/String) |
| `llist_abs_unspec` | `llist_abs f` for `f` outside the representing set (Prelude/Llist) |
| `fcp_index_unspec` | `w ' i` for `i ≥ dimindex(:α)` (Prelude/Words) |

Theory-level opaques (missing patterns of a HOL4 function; each takes the actual arguments, so no equation
between two unspecified inputs can be proved): `semanticPrimitivesProps.dest_Refv_unspec` (`dest_Refv` on
non-`Refv`), `semanticPrimitivesProps.FV_Open_unspec` (`FV (Open p e)`), `semanticPrimitivesProps.FV_dec_unspec`
(`FV_dec` on `Dmod`, `Dlocal`, `Denv`, `Dopen`), `typeSysProps.type_def_to_ctMap_unspec` (`type_def_to_ctMap` on
lists of different lengths).

Constants that need an unspecified value carry an instance argument `[Nonempty α]` (`HD`, `LAST`, `EL`-based
functions such as `mllist.nth` and `misc.lookup_vars`, `THE`, `OUTL`, `OUTR`, `FAPPLY` and everything built on it:
`SUBMAP`, `FRANGE`, `FEVERY`, `fmap_rel`, `fmap_size`, `MAP_KEYS`, `LINV`; `ARB`, `SELECT`). In the theory modules:
`semanticPrimitivesProps.dest_Refv [Nonempty α]`, `weakening.weakS [Nonempty β]`, `weakening.weakCT [Nonempty β]`,
`cmlPtreeConversion.ptree_Eliteral [Inhabited γ]`. All CakeML types have instances; `semantics.semantics_init`
builds the instance for `THE` from its `ffi` argument. As `Nonempty` is a `Prop`, the value does not depend on
the instance.

## 10. Other modelling choices

* **ARB for missing patterns.** Where a HOL4 function has no clause for some constructor, the Lean definition
  returns `HOL.ARB` there (HOL4 completes the definition with `ARB`): e.g. `location.locnrow`/`locncol` on
  `UNKNOWNpt`/`EOFpt`. The value is the same `ARB` term as in HOL4. Where HOL4's saved theorems leave such a
  value open and one `ARB` would equate different inputs, an opaque of the arguments is used instead (section 9):
  `semanticPrimitivesProps.FV` on `Open`, `semanticPrimitivesProps.FV_dec` on the declarations without a clause,
  `semanticPrimitivesProps.dest_Refv` on non-`Refv`, `typeSysProps.type_def_to_ctMap` on lists of different lengths.
* **Boolean patterns.** A pattern on a `bool` field such as `Loc F n` becomes a test (`if ¬ b then ...`), and
  `Loc T n` is `Loc True n`.
* **String-literal patterns** (e.g. in `cmlPtreeConversion.maybe_handleRef`) become an equality test against
  `mlit "..."`.
* **Option-monad syntax** (cmlPtreeConversion and others) is written with the constants it stands for:
  `do x <- m; r od` = `OPTION_BIND m (fun x => r)`, `assert b` = `OPTION_IGNORE_BIND (OPTION_GUARD b) r`,
  `return` = `some`, `fail` = `none`, `m1 ++ m2` = `OPTION_CHOICE m1 m2` (left associative),
  `lift` = `OPTION_MAP`, `lift2` = `OPTION_MAP2`.
* **Polymorphism kept.** Parse-tree functions are polymorphic in the location type `γ` where HOL4 is; the
  reference functions (`tokcheck`, `singleSymP`, ...) keep all their HOL4 type variables.
* **Termination.** All recursive definitions are structural or well-founded with proved termination:
  * `evaluate`, `evaluate_match`, `evaluate_decs` (one mutual definition, written with `fix_clock` as in the
    source): lexicographic on `(st.clock, sizeOf list argument)`, using that `fix_clock s x` never has a
    larger clock than `s` (`Aux.fix_clock_le`).
  * EVERY-style recursion through lists (`evaluateProps.no_ptr_eq`, `«namespace».namespaceSET1/2/3`):
    `sizeOf` measure; the recursive call is written under a membership guard `∃ p, ∃ _ : p ∈ l, ...` or
    `∀ x, MEM x l → ...`, which is the same proposition.
  * `namespaceProps.nsSub_compute`: the recursive relation passed to `alistSub` is guarded by `(k, v1) ∈ e1M`.
    `alistSub` only applies it to pairs found by `ALOOKUP` in `e1M`, so the guard is always true there and the
    HOL4 equation holds.
  * `TOKENS`, `FIELDS`, `n2l`, the lexer (`lexer_fun`), `split_top_level_semi`: length measures.
  * Lean's own equation lemmas (`f.eq_1`, `unfold f`) exist for all of them.
* **Functions whose HOL4 recursion is justified by a property of the arguments** are defined by choice over the
  number of unfoldings, which gives the same value whenever the HOL4 recursion stops:
  `misc.Lnext` (defined only under `eventually P ll`, `ARB` otherwise, as in HOL4) and `sptree.spts_to_alist`.
* **CARD / SUM_IMAGE** of a finite set are the length / sum over any duplicate-free list enumerating the set
  (same value as HOL4's `CARD` / `ITSET`-based `SUM_IMAGE`; `SUM_IMAGE` of an infinite set is `ARB`).
* **LEAST**, `LOG`, `Num`, `LLENGTH`, `LINV_OPT`, `option_some`, `sqrt`, IEEE rounding (`round`, `float_round`, ...)
  use `Classical.epsilon` on a predicate with a unique witness, or exactly where HOL4 uses `@`.
* **Words.** `dimindex α = if FINITE UNIV then max 1 (CARD UNIV) else 1` (HOL4 types are nonempty, so `max 1`
  only matters for empty Lean types, which HOL4 does not have). Word operations are the BitVec ones; their
  meaning matches the HOL4 FCP definitions quoted in Prelude/Words.
* **Reals.** `HOL.real` is the type of Dedekind cuts of `Rat` (no reals in core/Batteries). `0 < x`, `+`, `*`,
  `-`, `/`, `inv` (with `inv 0 = 0`, as in HOL4), `abs`, `pow`, `max`, `min`, `sqrt` follow the HOL4 definitions;
  `HOL.real_of_rat` is a helper (not a HOL4 constant). Numerals `(2 : real)` are `real_of_num 2`.
* **Characters.** `char` has exactly 256 values; `ORD (CHR n) = n` for `n < 256`, `CHR (ORD c) = c`.
* **Finite maps** are extensional: `f = g ↔ ∀ x, FLOOKUP f x = FLOOKUP g x` holds, as in HOL4.
* **`semantics.semantics_determ`**: the local variable called `outcome` in HOL4 is `oc` (the type `ffi.outcome`
  has that name).

## 11. Not translated (`-` in NAMES.tsv)

* Constants HOL4 generates for datatypes: `_size`, `_CASE`, `_REP`, `_ABS`, `_CONS`, `num2*`/`*2num`, `*MAP`,
  `*REL`, `*SET*` (except `«namespace».namespaceSET1/2/3`, which statements use and which are translated), and record
  `_fupd` functions. Write `match`, `sizeOf`, or `{ r with f := ... }` instead. If a stage-2 statement really needs a
  HOL4 `_size` value, the constant has to be added (Lean's `sizeOf` has different values).
* Definitions inside comment blocks of the HOL4 sources (not HOL4 constants): `opn_lookup`, `opb_lookup`,
  `opw8_lookup`, `opw64_lookup` (semanticPrimitives); `weak_decls_only_mods`, `consistent_decls`, `decls_ok`
  (typeSoundInvariants); `do_word_op`, `do_word_to_int`, `do_word_from_int` (semanticPrimitivesProps);
  `weakCT_only_other_mods`, `weak_decls_other_mods` (weakening).
* Local overloads `w64lit`, `f64lit` (semanticPrimitives).
* Library constants that no translated definition or statement uses (for example `float_mul_sub`,
  `integral_round`, `float_to_int` of binary_ieee) are not in the Prelude.

## 12. Hints for statement writers

* Use the type of the HOL4 statement (`hol4/export/<thy>.txt` shows the type variables); polymorphic HOL4 type
  variables become implicit Lean type variables. For statements about `FAPPLY`/`HD`/`THE` on a type variable, add
  `[Nonempty α]`.
* A HOL4 statement `b = T` / `b ⇔ c` on booleans becomes `b` / `b ↔ c` (or `b = c` on `Prop`, equivalent by `propext`).
* `MEM x l` is `HOL.MEM x l` (Lean's `x ∈ l` is the same proposition); list functions identical to Lean core
  (`LENGTH`, `REVERSE`, `APPEND`, `MAP`, ...) are abbrevs of the core functions.
* HOL4 `x IN s` can be written `x ∈ s`, `IN x s` or `s x`; `s = t` on sets is equality of functions.
* `ffi.ffi_state`, `semanticPrimitives.state` and `semantics.state` are structures that take the ffi type as an
  explicit parameter (`semanticPrimitives.state φ`); their fields are the HOL4 field names (`st.clock`, `st.refs`,
  `st.ffi`, ...).
* `EL n l` needs `[Nonempty α]` (out of range it is `HD []`, unspecified); `EVERY`, `EXISTS`, `LIST_REL`/`EVERY2`,
  `LIST_TO_SET` are `HOL` definitions with the HOL4 equations.

# Milestone 2 (Candle: setSpec, holSyntaxLib, holSyntax, holSyntaxExtra, holSemantics, holSemanticsExtra, holSoundness), stage 1

Everything of sections 1-12 still applies. This section only adds what is new.

## M2.1 Modules, namespaces, opens

| HOL4 theory | Lean module | Namespace | Opens inside the module |
|---|---|---|---|
| `setSpec` | `CakeML.Candle.SetTheory.SetSpec` | `setSpec` | `HOL` |
| `holSyntaxLib` | `CakeML.Candle.SyntaxLib.HolSyntaxLib` | `holSyntaxLib` | `HOL mlstring` |
| `holSyntax` | `CakeML.Candle.Standard.Syntax.HolSyntax` | `holSyntax` | `HOL mlstring holSyntaxLib` |
| `holSyntaxExtra` | `CakeML.Candle.Standard.Syntax.HolSyntaxExtra` | `holSyntaxExtra` | `HOL mlstring holSyntaxLib holSyntax` |
| `holSemantics` | `CakeML.Candle.Standard.Semantics.HolSemantics` | `holSemantics` | `HOL mlstring holSyntaxLib holSyntax setSpec` |
| `holSemanticsExtra` | `CakeML.Candle.Standard.Semantics.HolSemanticsExtra` | `holSemanticsExtra` | `HOL mlstring holSyntaxLib holSyntax holSemantics` |
| `holSoundness` | `CakeML.Candle.Standard.Semantics.HolSoundness` | `holSoundness` | all of the above and `holSyntaxExtra holSemanticsExtra setSpec` |

* New Prelude file `CakeML/Prelude/PredSetExtra.lean` (namespace `HOL`): `bool$?!` = `HOL.EXISTS_UNIQUE`,
  `pred_set$CHOICE` = `HOL.CHOICE`, `pred_set$REST` = `HOL.REST`, `list$SET_TO_LIST` = `HOL.SET_TO_LIST`.
* Exported constructors: `holSyntaxLib.result` (`Clash`, `Result`), `holSyntax.type` (`Tyvar`, `Tyapp`),
  `holSyntax.term` (`Var`, `Const`, `Comb`, `Abs`), `holSyntax.update` (`ConstSpec`, `TypeDefn`, `NewType`,
  `NewConst`, `NewAxiom`), `holSyntaxExtra.dbterm_t` (`dbVar`, `dbBound`, `dbConst`, `dbComb`, `dbAbs`).
* holSoundness defines nothing (only theorems), so its module has no declarations yet.
* Names to write qualified (or with guillemets) when several namespaces are open:
  * `holSyntax.Bool` (the HOL4 overload `Bool`; Lean's `Bool` is also visible). Inside `namespace holSyntax` plain
    `Bool` is the overload.
  * `holSyntaxExtra.insert`, `holSyntaxExtra.union` (Lean core has `insert`; `setSpec.union` is the set-theory union).
  * Keyword names: `setSpec.true`, `setSpec.false`, `holSyntax.extends`, `holSemantics.instance` are declared as
    `«true»`, `«false»`, `«extends»`, `«instance»`; write them qualified (`setSpec.true mem`) or with guillemets.
    NAMES.tsv lists them without guillemets.
  * `holSyntax.RACONV` (relation) and `holSyntaxExtra.RACONV` (HOL4 theorem name) are different declarations.

## M2.2 The membership relation `mem`

setSpec and holSemantics are parameterised in HOL4 by a free variable `mem : 'U -> 'U -> bool` (`^mem`), hidden by
overloads. In Lean every such constant takes `mem : U → U → Prop` as its first explicit argument, and each overload
is the constant applied to `mem`:

| HOL4 (overload) | Lean |
|---|---|
| `x <: s` | `mem x s` |
| `s suchthat P`, `Pow x`, `x + y` (sets), `∅`, `Unit x`, `One`, `Two` / `boolset` | `sub mem s P`, `power mem x`, `upair mem x y`, `empty mem`, `unit mem x`, `one mem`, `two mem` |
| `(x,y)` (set pair), `x ∪ y`, `x × y`, `Relspace`, `Funspace`, `f ' x` | `pair mem x y`, `binary_union mem x y`, `product mem x y`, `relspace mem`, `funspace mem`, `apply mem f x` |
| `True`, `False`, `Boolean b`, `Holds`, `Abstract`, `tuple`, `bigcross` | `setSpec.true mem`, `setSpec.false mem`, `boolean mem b`, `holds mem`, `abstract mem`, `tuple0 mem`, `bigcross0 mem` |
| `inhabited s` | `holSemantics.inhabited mem s` (abbrev, `∃ x, mem x s`) |
| `is_type_assignment`, `is_type_valuation`, `is_term_assignment`, `is_term_valuation`, `is_valuation` | `is_type_assignment0 mem`, `is_type_valuation0 mem`, `is_term_assignment0 mem`, `is_term_valuation0 mem`, `is_valuation0 mem` |
| `termsem`, `satisfies`, `is_interpretation`, `is_std_type_assignment`, `interprets`, `is_std_interpretation`, `models`, `|=`, `is_structure` | `termsem0 mem`, `satisfies0 mem`, `is_interpretation0 mem`, `is_std_type_assignment0 mem`, `interprets0 mem`, `is_std_interpretation0 mem`, `models0 mem`, `entails0 mem`, `is_structure0 mem` |

* `boolean mem b` takes `b : Prop` (HOL4 `bool`).
* `setSpec.is_model` takes the triple `M = (mem, indset, ch)` (HOL4 `^s`) and uses `M.1`, `M.2.1`, `M.2.2`.
* Constants defined with Hilbert choice need `[Nonempty U]` (HOL4 types are non-empty): setSpec `sub`, `power`,
  `union`, `upair`, `apply` and everything built on them (`empty`, `unit`, `one`, `two`, `pair`, `binary_union`,
  `product`, `relspace`, `funspace`, `true`, `false`, `boolean`, `holds`, `abstract`, `tuple0`, `bigcross0`), and
  holSemantics `instance`, `termsem0`, `satisfies0`, `is_std_type_assignment0`, `is_std_interpretation0`, `models0`,
  `entails0`, `is_structure0`. The others (`extensional`, `is_separation`, `is_power`, `is_union`, `is_upair`,
  `is_set_theory`, `is_choice`, `is_infinite`, `is_model`, `typesem`, `is_type_assignment0`, `is_type_valuation0`,
  `is_term_assignment0`, `is_term_valuation0`, `is_valuation0`, `is_interpretation0`, `interprets0`,
  `holSemanticsExtra.equal_on`) have no instance argument.
* Type variables are kept: `interprets0 {U α β}` (`γ : α → List U → β`, HOL4 `'U 'a 'b`),
  `holSemanticsExtra.equal_on {α}`.

## M2.3 Other overloads, type abbreviations and notation (all `abbrev`)

* holSyntax: `Fun s t` = `Tyapp (mlit "fun") [s, t]`, `Bool` = `Tyapp (mlit "bool") []`, `Equal ty`,
  `is_instance ty0 ty`; types `tysig`, `tmsig`, `sig`, `thy`; `tysof`/`tmsof` (on a `sig`), `sigof`/`axsof` (on a
  `thy`). HOL4 overloads one name on several types; the other readings get their own Lean names:

  | HOL4 | on | Lean |
  |---|---|---|
  | `tysof`, `tmsof` | `thy` | `thy_tysof`, `thy_tmsof` |
  | `tysof`, `tmsof`, `sigof`, `axsof` | `update list` | `ctxt_tysof`, `ctxt_tmsof`, `ctxt_sigof`, `ctxt_axsof` |
  | `type_list`, `const_list`, `axexts`, `conexts`, `axioms_of_upd`, `axiom_list`, `thyof` | | same names |

* holSyntaxExtra: `subtype` = `RTC subtype1`, `subterm` = `RTC subterm1`, `ConstDef x t`.
* holSemantics: types `tyass U`, `tyval U`, `tmass U`, `tmval U`, `interpretation U`, `valuation U`; `tyaof`,
  `tmaof` (on an interpretation), `tyvof`, `tmvof` (on a valuation).
* Infixes: `s === t` is `holSyntax.equation s t` (scoped notation `infixr:55 " === "` in `holSyntax`). All other HOL4
  infixes are written prefix: `has_type tm ty`, `proves (thy, h) c` (`(thy,h) |- c`), `updates upd ctxt`,
  `«extends» ctxt2 ctxt1`, `subtype ty1 ty2`, `subterm t1 t2`, `satisfies0 mem i (sig, h, c)`, `models0 mem i thy`,
  `entails0 mem (thy, h) c`, `interprets0 mem γ name vs f` (`γ interprets name on vs as f`).
* `satisfies0` takes the triple `(sig, h, c)` and `entails0` the pair `(thy, h)` as one argument (as in HOL4) and use
  projections.
* Literals: `«fun»` = `mlit "fun"`, `#"'"` = `chr '\''`, `s ^ t` (mlstring) = `strcat s t`, `(k =+ v) f` =
  `UPDATE k v f`.

## M2.4 Renamed (Lean name differs from the default `thy.name`)

| HOL4 | Lean | Why |
|---|---|---|
| `holSyntax$===` | `holSyntax.equation` | symbol (notation `===` is kept) |
| `holSyntax$|-` | `holSyntax.proves` | symbol |
| `holSyntaxExtra$dbterm` (type) | `holSyntaxExtra.dbterm_t` | the constant `holSyntaxExtra.dbterm` has the same name |
| `holSyntaxLib$REV_ASSOCD` (theorem) | `holSyntaxLib.REV_ASSOCD_thm` | the constant `holSyntaxLib.REV_ASSOCD` has the same name |
| `bool$?!` | `HOL.EXISTS_UNIQUE` | binder syntax |

## M2.5 Inductive relations (constructor names, in HOL4 rule order)

* `holSyntax.has_type`: `var const comb abs`; `holSyntax.RACONV`: `var const comb abs`.
* `holSyntax.type_lt`: `tyvar tyvar_tyapp tyapp_name tyapp_args`. The HOL4 third rule has the premise
  `(mlstring_lt LEX LLEX type_lt) (x1,args1) (x2,args2)`, i.e. `mlstring_lt x1 x2 ∨ (x1 = x2 ∧ LLEX type_lt args1 args2)`.
  Lean rejects `type_lt` as an argument of `LLEX` in its own definition, so the rule is split into `tyapp_name`
  (`mlstring_lt x1 x2`) and `tyapp_args` (equal names), and `LLEX type_lt` is the helper relation
  `holSyntax.type_lt_LLEX` (constructors `nil head tail`, the three equations of `LLEX`), defined in one mutual block
  with `type_lt`. `type_lt_LLEX l1 l2 ↔ LLEX type_lt l1 l2` holds; it is not a HOL4 constant.
* `holSyntax.term_lt`: `var_var var_const var_comb var_abs const_const const_comb const_abs comb_fst comb_snd comb_abs
  abs_fst abs_snd`. The rules with `term_lt LEX term_lt` are split into `_fst` (`term_lt s1 t1`) and `_snd`
  (`s1 = t1 ∧ term_lt s2 t2`); the `Var`/`Const` rules keep `LEX mlstring_lt type_lt` (no recursive occurrence).
* `holSyntax.proves`: `ABS ASSUME BETA DEDUCT_ANTISYM EQ_MP INST INST_TYPE MK_COMB REFL axioms` (the HOL4 rule names).
* `holSyntax.updates`: `new_axiom new_constant new_specification new_type new_type_definition` (the comments in the
  HOL4 source).
* `holSyntaxExtra.subtype1`: `rule`; `holSyntaxExtra.subterm1`: `comb1 comb2 abs_body abs_var`.

## M2.6 Opaque constants (appended to ALLOW_OPAQUE.txt)

Each takes all the arguments of the unspecified value, so no equation between two unspecified values can be
proved (as in HOL4).

| Opaque | Used for |
|---|---|
| `HOL.CHOICE_pick s` | `CHOICE s` (a `new_specification`: only `s ≠ {} ⇒ CHOICE s ∈ s` is known). It returns a subtype `{x // s ≠ EMPTY → x ∈ s}`; `CHOICE s` is its value. |
| `holSyntaxLib.RESULT_unspec t` | `RESULT (Clash t)` (no HOL4 clause) |
| `holSyntaxLib.CLASH_unspec t` | `CLASH (Result t)` (no HOL4 clause) |
| `holSyntax.dest_var_unspec tm` | `dest_var tm` for a term that is not a variable (no HOL4 clause) |
| `holSyntaxExtra.fresh_pick s` | `fresh s` (`new_specification`: `FINITE s ⇒ fresh s ∉ s`) |
| `holSyntaxExtra.fresh_term_pick s tm` | `fresh_term s tm` (`new_specification`, see `fresh_term_def`) |
| `holSemantics.instance_unspec tmsig i name ty` | `instance tmsig i name ty` when `ty` is not an instance of the type of `name` in `tmsig` |
| `holSemantics.termsem_unspec mem tmsig i v tm` | `termsem0 mem tmsig i v (Abs t b)` when `t` is not a variable (no HOL4 clause) |

`fresh_pick` and `fresh_term_pick` return a subtype `{x // (∃ y, Spec y) → Spec x}` where `Spec` is the HOL4
specification at that argument; the HOL4 specification theorems (`fresh_def`, `fresh_term_def`) then follow from the
existence of a witness. The specifications do not fix the value, so the value stays unknown.

## M2.7 Other modelling choices

* **`VARIANT_PRIMES`** (a `new_specification`): its specification says the value is the least `n` such that the
  primed name is not free, so it is defined with `HOL.LEAST` (same value).
* **`instance`** (a `new_specification`): when some `ty0`, `tyin` satisfy `FLOOKUP tmsig name = SOME ty0 ∧
  ty = TYPE_SUBST tyin ty0`, the value is the HOL4 right-hand side for chosen `ty0` and `tyin` (`ty0` is determined
  by `FLOOKUP`; the right-hand side is the same for every such `tyin`, since it only uses `tyin` on the type
  variables of `ty0`);
  otherwise `instance_unspec` (section M2.6).
* **`SET_TO_LIST s`**: for a finite set, the HOL4 recursion (`CHOICE s :: SET_TO_LIST (REST s)`) unfolded `CARD s`
  times (`Aux.SET_TO_LIST_fuel`), which is where the HOL4 recursion stops; `ARB` for an infinite set, as in HOL4.
* **Wildcard patterns expanded** where Lean needs all cases: `vfree_in` (`_ => tm = v` for `Var` and `Const`),
  `variant` (`_ => v`), `dest_var`, `RESULT`, `CLASH`, `termsem0` (opaques above). `frees (Var x ty) = [Var x ty]`
  is HOL4's `[tm]`.
* **Pair patterns**: `λ(s',s). ...` is `fun p => ... p.1 ... p.2`; `let (x,ty) = dest_var v` (VSUBST, INST_CORE)
  and `let (s,ids) = sids` (tymatch) use projections; `rename_bvars` keeps Lean `let (a, b) := ...`.
* **`variant`** is written `if h : EXISTS (vfree_in v) avoid then match hv : v with ...` (the names `h`, `hv` are
  only used by the termination proof; the value is the HOL4 `if`/`case`).
* **Termination** (all real proofs; helpers in `namespace Aux`, not HOL4 constants):
  * `holSyntax.term_union`: `LENGTH l1 + LENGTH l2`.
  * `holSyntax.INST_CORE`: `holSyntax.sizeof tm`, using `Aux.sizeof_VSUBST` (substituting variables for variables
    keeps `sizeof`) with `Aux.REV_ASSOCD_cases`, `Aux.mem_FILTER_of`.
  * `holSyntaxExtra.variant`: `Aux.var_len_list avoid + 1 - Aux.var_name_len v` (`Aux.var_len` is the longest
    variable name in a term; lemmas `Aux.vfree_in_var_len`, `Aux.EXISTS_vfree_in_var_len`, `Aux.strlen_mlit_prime`).
  * `holSyntaxExtra.tymatch`, `holSyntaxExtra.arities_match`: `Aux.types_sz` of the first list (`Aux.type_sz`,
    `Aux.types_sz_append`, `Aux.types_sz_lt_cons`).
  * `TYPE_SUBST`, `type_ok`, `typesem`: nested recursion through `MAP`/`EVERY`, `decreasing_by hol_decr`.
  * All others are structural.

## M2.8 Not translated (`-` in NAMES.tsv)

* Datatype-generated constants of `result`, `type`, `term`, `update`, `dbterm` (`_size`, `_CASE`, `_CONS`, `_REP`,
  `_ABS`, `resultMAP`, `resultREL`, `resultSET`), as in section 11.
* Parser and simpset settings of the scripts (`Parse.add_infix`, `temp_delsimps`, `Parse.hide`, ...) declare
  nothing; the ML function `type_rec_tac` of holSemantics is proof tooling.

## M2.9 Hints for statement writers

* Statements of setSpec, holSemantics, holSemanticsExtra and holSoundness quantify over `mem`: take
  `{U : Type} [Nonempty U] (mem : U → U → Prop)` (explicit `mem`, as HOL4's `∀mem`), e.g. `is_set_theory mem → ...`.
* `FST (dest_var v)` is `(dest_var v).1`; `set l` is `LIST_TO_SET l`; `{ty}` is `INSERT ty EMPTY`;
  `{x | P x}` is `fun x => P x`.
* `ty1 subtype ty2` is `subtype ty1 ty2` (= `RTC subtype1 ty1 ty2`); `t1 subterm t2` likewise.
* HOL4 statements about `type_lt` that mention `LEX`/`LLEX` (e.g. `type_lt_thm`, `type_cmp_thm`) are stated with
  `LEX`/`LLEX`; `type_lt_LLEX` is only the constructor argument.

## Milestone 3 definitions (partial)

The source and target paths are in `../MODULES.tsv`. The available theory namespaces are `mlvector`, `mlint`, `infer_t`, `ml_monadBase` and part of `unify`. Sections 1–4 supply the base type and operator conventions. The other 22 theory files are still stubs. The package build is blocked on the pinned Batteries checkout. The status and the outstanding declarations are recorded in `PROGRESS.tsv`.

| Theory module | Opens after `open Classical` | Additional type and notation conventions |
|---|---|---|
| `CakeML.Basis.Pure.Mlvector` | `HOL regexp_compiler` | `regexp_compiler.vector α` has the single constructor `regexp_compiler.Vector : List α → regexp_compiler.vector α`. HOL4 vector literals and `fromList` use this constructor. Write `mlvector.exists` or `«exists»`. |
| `CakeML.Basis.Pure.Mlint` | `HOL mlstring` | Write `mlint.toString i` for integers and `mlint.num_to_str n` for the natural-number overload returning an `mlstring`. HOL4's decimal `string` printer on naturals is `HOL.num_to_dec_string`. The vector and string witnesses to small arithmetic operations are explicit final arguments. |
| `CakeML.Compiler.Inference.InferT` | `HOL mlstring typeSystem` | `infer_t.infer_t` has exported constructors `Infer_Tvar_db`, `Infer_Tapp`, `Infer_Tuvar`. The type-name namespace in `get_tyname` and the printers has value type `α × typeSystem.t`. The metadata type `α` is polymorphic. |
| `CakeML.Translator.Monadic.MonadBase.MlMonadBase` | `HOL` | `M σ α ε` abbreviates `σ → exc α ε × σ`. Constructors `M_success`, `M_failure`, `StoreRef` are exported. HOL4 monadic syntax uses `st_ex_bind`, `st_ex_ignore_bind`, `st_ex_return` and `otherwise` in prefix form. |
| `CakeML.Compiler.Inference.Unify` | `HOL` | `unify.atom` exports `TC_tag DB_tag Tapp_tag Null_tag`. `unify.kclkont` exports `DBk APPk UVk CONSk`. `kcockont` is a list of lists and `kcunifkont` is a list of pairs of lists. `t_vR` and `t_rangevars` accept finite maps with an arbitrary key type. |

### Shared library names

| Module under `CakeML.Prelude` | HOL4 names | Lean names |
|---|---|---|
| `RegexpCompiler` | `regexp_compiler$vector, Vector, fromList, length, sub` | Same names in `regexp_compiler`. |
| `Gcd` | `gcd$gcd` | `HOL.gcd` |
| `BagOrder` | `bag$BAG_INSERT, FINITE_BAG, mlt1, mlt` and the `tcallUnif` overload `BAG_OF_LIST` | `HOL.BAG_INSERT`, `HOL.FINITE_BAG`, `HOL.mlt1`, `HOL.mlt`, `HOL.BAG_OF_LIST` |
| `FirstOrder` | `term$term, Var, Pair, Const, pair_count, vars, varb` | Same names in `term`. The HOL term type is `term.term α`. |
| `FirstOrder` | `subst$subst, rangevars, substvars, vR, wfs, subst_APPLY` and `walkstar$walkstarR` | Same names in `subst` and `walkstar`. Use `subst.subst α` for `HOL.fmap Nat (term.term α)`. The general forms of `rangevars` and `vR` also accept other key types. |
| `Fmsp` | `fmsp$FMSP, sp2fm, fm2sp` | Same names in `fmsp`. |
| `Rmfmap` | `rmfmap$TERMREL, svR, swfs` | Same names in `rmfmap`. |

`NAMES.tsv` includes named script theorems from `TARGETS.tsv` as reservations for stage 2. The theorem `smallStepProps$small_eval_match` is reserved as `smallStepProps.small_eval_match_thm` because that theory also defines the relation `small_eval_match`. A dash on a constant or type row denotes outstanding work.

### Equations and totality

* Vector subscripting calls the base `HOL.EL`, including on out-of-bounds indices. Its `[Nonempty α]` parameter is inherited by functions that call `sub`. `toList_aux` takes the list suffix at index `n`, as in the source's `toList_aux_thm`. Index-based folds, searches and collation recurse on the supplied count, including when it extends beyond the end of the vector.
* Natural subtraction, division and modulus use Lean's natural operations. Integer division and modulus use the frozen floor-division functions, including their unspecified zero-divisor cases. `num_to_chars` uses the unconditional saved equation `num_to_chars_thm` for all four arguments. The decoders keep HOL4's eight-digit chunking and zero-length cases. `fromChar` checks the ASCII digit interval. `num_gcd` uses `Nat.gcd` through `HOL.gcd` by `num_gcd_eq_gcd`. Integer magnitude uses `Int.natAbs` where HOL4 takes `Num (ABS i)`.
* The type printer computes the recursive results of each argument list before applying the source's arity and precedence cases. The paired term/list recursions are structural. `get_tyname` uses `sizeOf` of the namespace as its decreasing measure. The generated HOL4 size `infer_t_size` has its own mutually recursive list-size helper, which counts a cons cell as one in addition to the element and tail sizes.
* Monadic failure carries the post-computation state. `otherwise` invokes its fallback with that state. Reference addressing uses two truncated natural subtractions. `Mdref_aux` shares `Msub` and `Mref_assign_aux` shares `Mupdate` by their identical clauses. `exc_ABS` maps `Sum.inl` to success and `Sum.inr` to failure, as determined by `exc_inh1`, `exc_inh2` and the two set equations. `exc_REP` is its inverse.
* First-order object-language variables carry natural numbers. Substitution is simultaneous and `subst_APPLY` performs a single lookup at a variable. Bags use the base multiplicity functions, and the finite-bag predicate quantifies over predicates closed under inserting one occurrence. `fm2sp` selects the unique well-formed tree with the specified lookup function (`lookup_fm2sp`, `fm2sp_sp2fm`). This choice applies only to an extensional, unique result.
* The unification encoding and decoding follow the mutually recursive term/list clauses. The malformed-term default is `Infer_Tuvar 5` and the malformed-list default is the empty list. `PFLAT` accumulates a bag over both sides of each equation, counting every occurrence. `cvwalk_code` uses the expanded definition printed in the export in place of the ML antiquotation. The partial module has no placeholder for the missing recursive unifiers.

### Milestone 3 continuation through Unify

The first five theory modules now have mappings for all their template types, constructors and constants. The first outstanding theory in MODULES.tsv is `infer`. Its normal import chain and those of the preceding theories need the pinned Batteries package. The four Prelude modules below passed Lean 4.28.0 using the workspace's compiled Prelude. The complete declaration bodies in Unify also passed an isolated check with the source declarations of `type_ident`, `infer_t`, and its size function.

| Module under CakeML.Prelude | HOL4 names and Lean mappings |
|---|---|
| Recursion | `relation$RESTRICT, approx, the_fun, WFREC` and `While$TAILCALL, TAILREC` use the same unqualified names in `HOL`. The two continuation operators are `cps.cwc` and `cps.contify`. |
| Unification | The names in `term`, `walk`, `walkstar`, `collapse`, `unifDef` and `rmfmap` retain their HOL4 spelling. `walkstar.oc` takes a substitution, a term, and a natural-number variable. Its constructors `free` and `via` implement the two HOL relation rules. |
| TypeDefinition | `bool$TYPE_DEFINITION` is `HOL.TYPE_DEFINITION`. The inverse laws of the three nonrecursive datatype representations are fields `abs_rep` and `rep_abs` of their bijections. |
| Transfer | `quotient$===>` (infix `|==>`) is `HOL.FUN_REL`. Use `HOL.RES_FORALL`, `HOL.DATATYPE`, `HOL.sum_CASE`, and `transfer.surj`. In the unification statements, `flip` denotes `HOL.C` and option `monad_bind` denotes `HOL.OPTION_BIND`. |

**Walking and unification.** `WFREC` uses the HOL definitions of restriction, approximation and selection at the transitive predecessor relation. Both `walk.vwalk` and `walkstar.walkstar` select a relation satisfying the well-foundedness and recursive-call conditions of the HOL4 definition package. This preserves the choice expression even for cyclic substitutions. `unifDef.unify` uses `WFREC` over the source relation `unifDef.uR`. The second recursive call uses the substitution returned by the first. The source specification constrains the result under `wfs s`. The result outside that condition comes from `unifDef.unify_unspec s t1 t2`. `collapse` is defined over `FDOM s`. The concrete wrappers preserve the sparse-tree and finite-map conversions.

**Tail recursion.** The projection of `HOL.TAILREC_pick f` satisfies the recursion equation for every input, including every step of a cycle. Its existence proof uses finite runs. The opaque choice leaves the value on a nonterminating component unspecified. Use `(HOL.TAILREC_pick f).property x` for one unfolding. The code functions in Unify use the saved expansions of the ML antiquotations. Their states and results use the source sum and product order. The two work-list overloads are `unify.kcocwl0` and `unify.kcuR`.

**Datatype representations.** The HOL4 datatype package drops the temporary equations tying the public constructors to injections into its sum of products. For `ml_monadBase.store_ref`, `unify.atom` and `unify.kclkont`, the export saves both inverse laws and `*_CONS = *_ABS`. The opaques `store_ref_bij`, `atom_bij` and `kclkont_bij` carry the inverse laws. Their domains are respectively `Nat`, `Nat ⊕ Nat ⊕ Unit ⊕ Unit` and `Nat ⊕ (List infer_t × Nat) ⊕ Nat ⊕ (List infer_t × Nat)`. The template lists `infer_t.infer_t_CONS` and the export saves no equation mentioning it. Its domain is `Nat ⊕ (List infer_t × Nat) ⊕ Nat`. Its implementation is opaque.

### CakeML.Compiler.Inference.Infer

`infer.err_var` abbreviates `typeSystem.tenv_abbrev`, the type of the field `primTypes.prim_tenv.t`. Locations use `ast.locs`. For each record `R` in `loc_err_info`, `infer_st`, and `inf_env`, the HOL4 constructor `infer$recordtype.R` is `infer.R.mk`. Its selectors and functional updates `recordtype.R.seldef.f` and `recordtype.R.seldef.f_fupd` are `infer.R.f` and `infer.R.f_fupd`. The three opaque bijections `infer.loc_err_info_bij`, `infer.infer_st_bij`, and `infer.inf_env_bij` implement the respective saved ABSREP specifications on right-associated products in declaration order. The saved CONS equation identifies CONS with ABS. Field access, case analysis and record construction use Lean structures. In `CakeML.Prelude.InferenceSizes`, use `HOL.option_size`, `mlstring.mlstring_size`, `«namespace».namespace_size`, `ast.locs_size` and `typeSystem.t_size` for the exported HOL4 sizes.

The inferencer's state computations reduce to `ml_monadBase.M σ α ε`. A local Monad instance uses `st_ex_return` and `st_ex_bind`. All diagnostic strings use the base byte-string encoding. The tagged type-name checker computes both versions through the saved equation `to_type_name_check_sub`, formatting only the unbound-variable error branch. `infer.Tem` is the script-local overload for the nullary type application. `infer.start_type_id` uses the exported value 15. In incremental inference the state reset overwrites both omitted fields before the first declaration runs. `check_t` expresses EVERY as bounded universal quantification. `alist_nub` recurses on strictly decreasing list length and `ns_to_alist` on namespace size. Other walks over nested syntax use Lean total recursion. The HOL4 subset `count next_uvar` contains precisely the numbers strictly less than that bound.

The modules InferProps, Proofs.EnvRel, Proofs.InferEComplete, Proofs.InferESound, Proofs.TypeEDeterm and Proofs.InferSound use their HOL4 theory namespaces. Their mapped constants keep their HOL4 spelling. `inferProps.unconvert_t (Tvar v)` returns `Infer_Tuvar HOL.ARB` for all names, as in the source. The two saved `envRel.convert_t` equations omit unification variables. On `Infer_Tuvar n`, the result is the opaque function `envRel.convert_t_unspec n`. `inferSound.set_ids n1 n2` denotes the half-open interval on naturals, including an empty interval for reversed bounds.

### Parsing and the two grammar libraries

`CakeML.Prelude.Peg` defines the expression, grammar and result types in namespace `peg`. Constructor aliases have the HOL4 spelling. Input tokens carry `location.locs`; `grammar.inf β` is the existing sum of a grammar label and a natural. In the three mutually inductive progress/failure predicates, each alternative of an HOL4 rule is a separate constructor. Grammar membership followed by finite-map application is expressed as `HOL.FLOOKUP rules n = some e`. The evaluator keeps the second subexpression's error option on sequence success. On choice failure and on success of the fallback it combines errors by the original location order, preferring the second on ties. `CakeML.Prelude.PegExec` puts the machine in `pegexec`. `HOL.OWHILE` uses the base optional least natural and iterates to the first state that fails the guard. It yields `none` on divergence. The one-step function printed in the OWHILE theorem is `pegexec.coreloop.step`.

`CakeML.Compiler.Parsing.CmlPEG` retains all 70 grammar entries in finite-map update order. Type parameters on constructors and combinators retain the independent token, nonterminal, result, location and error variables wherever HOL4 allows them. The monadic token guards are existential tests of successful option lookup and the original predicate. Use `cmlPEG.«try»`, `HOL.OPTION_BIND` and `HOL.OPTION_GUARD`. Explicit delimiters in error messages use HOL4 byte strings.

`CakeML.Prelude.NTproperties` supplies nullable sentential forms and first sets. The ML first-set computation limits nested rule expansions to the cardinality of the finite grammar domain. Each expansion enters a previously unseen nonterminal; scanning a nullable suffix keeps the same bound. The parsing proof modules retain the HOL theory names. `pegSound.choicel` is the overload of `cmlPEG.choicel`; `pegComplete.RANK` is the rank of a concrete nonterminal. `pegComplete.fFAIL_pick` is one opaque pair of witnesses for each input to the source specification. Its property applies under the three first-set premises and the existence conclusion of `peg_respects_firstSets`. The public projections are `fFAIL1` and `fFAIL2`. Off those premises the witnesses are unspecified.

### Alternative semantics

| Module in `CakeML.Semantics.AltSemantics` | HOL4 names and Lean representation |
|---|---|
| `SmallStep` | Each constructor is `smallStep.<datatype>.<constructor>` and has a shorter exported alias in `smallStep`. The datatypes are `ctxt_frame`, `exp_val_exn`, `e_step_result`, `decl_ctxt_frame`, `decl_eval` and `decl_step_result`. Use `smallStep.Exp`, `smallStep.Val` and `smallStep.Env` to disambiguate the constructors from those in `semanticPrimitives`. The HOL constants `continue` and `return` can be written `smallStep.«continue»` and `smallStep.«return»`. |
| `SmallStep` | `ctxt`, `small_store φ`, `small_state φ`, `decl_ctxt` and `small_decl_state φ` retain their HOL4 names. Tuples associate to the right. A small store contains references, FFI state and the pointer equality oracle. The full declaration state carries a `semanticPrimitives.state φ`. Multi-step execution uses `HOL.RTC`. |
| `BigStep` | The seven predicates keep their HOL4 names. The clock switch has type `Prop`. The three mutual inductive groups distinguish expressions, declarations and divergence. Unclocked termination uses `False`. The divergence rules are the least relations generated by the saved divergence clauses, including their quantified premises. |
| `Proofs.BigSmallInvariants` | `evaluate_ctxt` indexes the clock switch so the timeout rules can conclude at `True`. A context stack is a list of frame/environment pairs. `evaluate_state` accepts an environment, a **full** state, an expression/value/exception and a context stack. Its rules quantify the starting clock. `lift_dec_result` permits independent types for environment payloads and exception payloads. |
| `Proofs.Interp` | `interp.M α φ` is the state-first result computation. Use `interp.result_bind`, `interp.result_return` and `interp.result_raise` for the source monadic notation and local `raise` overload. The last two also accept arbitrary state and error types as in their saved definitions. `state_transformer.UNIT` in `CakeML.Prelude.StateTransformer` returns the pair in value/state order. |
| `Proofs.SmallStepProps` | The induction rules for `small_eval_list` use `smallStep.small_eval` for the head expression's three possible outcomes. The two error rules split at the expression or the remaining list and quantify over the shared error type. Case analysis on the error recovers the original raise/abort alternatives. `alt_small_eval` starts from any `exp_val_exn`. |
| `Proofs.BigSmallEquiv` | `to_small_st` projects the three small-store components. `to_small_res` preserves an arbitrary second component. |
| `Proofs.Determ`, `Proofs.BigClock`, `Proofs.BigStepProps`, `Proofs.FunBigStepEquiv` | `determ.Rerr_to_decl_step_result` translates the error constructors. The other three modules supply the ancestor imports for stage 2. Qualify `bigStep.evaluate_decs` and `evaluate.evaluate_decs` when both are in scope. |

The six new small-step opaque values are `ctxt_frame_bij`, `exp_val_exn_bij`, `e_step_result_bij`, `decl_ctxt_frame_bij`, `decl_eval_bij` and `decl_step_result_bij` in `smallStep`. Each packages the two inverse laws of its saved ABSREP specification on the sum of constructor payloads in source order. The export equates CONS with ABS and omits the temporary identifications of injections with individual constructors. Opacity preserves that freedom. The public `*_CASE` functions take the scrutinee first. The `*_size` functions follow the saved HOL4 equations, including zero contributions from function fields. Their dependencies are in `CakeML.Prelude.SemanticsSizes`. The new map functions there preserve field and binding order.

`interp.run_eval`, `run_eval_list` and `run_eval_match` select a result separately at each input from the corresponding clocked big-step relation. The saved specification gives existence for every input and the saved determinism results give uniqueness. The input state supplies the nonemptiness witness for choice. `run_eval_dec` and `run_eval_decs` use the source declaration clauses with a decreasing syntax size. The comparison to the frozen functional evaluator in `funBigStepEquiv` retains the source precondition on `eval_state`.

### Additional statement-library mappings

| HOL4 | Lean | Module |
|---|---|---|
| `sum$SUM_MAP`, `sum$setL`, `sum$setR`, `bnfPrelims$BIMG`, `cardinalityCore$cardleq`, `pred_set$equiv_class` | Corresponding names in `HOL` | `CakeML.Prelude.DatatypeSets` |
| `patternMatches$PMATCH_ROW_COND`, `PMATCH_ROW`, `PMATCH_INCOMPLETE`, `PMATCH` | Corresponding names in `HOL`. Row selection uses optional Hilbert choice. Exhausted rows return `HOL.ARB`. | `CakeML.Prelude.PatternMatches` |
| `rich_list$IS_SUFFIX` | `HOL.IS_SUFFIX whole suffix` | `CakeML.Prelude.RichList` |
| `NTproperties$nullableML` | `NTproperties.nullableML G seen sf` | `CakeML.Prelude.NTproperties` |
| `ASCIInumbers$toNum`, integer `numeric_negate`, `combin$flip` | `HOL.num_from_dec_string`, `Int.neg`, `HOL.C` | `CakeML.Prelude.String`, Lean core, `CakeML.Prelude.Core` |
| `basicSize$one_size`, `basicSize$bool_size`, `namespace$namespaceMAP`, `semanticPrimitives$sem_envMAP` | `HOL.one_size`, `HOL.bool_size`, `«namespace».namespaceMAP`, `semanticPrimitives.sem_envMAP` | `CakeML.Prelude.SemanticsSizes` |

`nullableML` counts remaining nested rule expansions with the finite grammar-domain cardinality. Each expansion adds a fresh domain element to the seen set. Processing the suffix keeps the current seen set and bound. The table of names also maps the six PEG record selectors to `peg.peg.<field>` and its constructor to `peg.peg.mk`. The local overload `peg.EOF` abbreviates `Locs EOFpt EOFpt`. A milestone 3 `lib` row supplies the current mapping when a frozen base row for the same constant contains a dash.

### Stage 1 coverage

The 27 modules in `MODULES.tsv` now contain the definitions and ancestor imports for this milestone. The earlier partial-progress sections describe intermediate states. `infer.check_s` accepts any finite-map key type. The right summand of `gramProps.NT_rank` is polymorphic and every right injection has rank zero. The source notation `x ≼ y` means `HOL.isPREFIX x y`, whereas `HOL.IS_PREFIX y x` takes the whole list first. Use `subst.subst_APPLY` for `s ◁ t`, `HOL.RTC` for `R꙳`, `HOL.TC` for `R⁺` and `HOL.SUBMAP` for `s ⊑ s'`.

The saved `interp.run_eval_def` equation contains extra type variables on its quantified, unused state witnesses. The evaluator itself has one type parameter for the FFI payload, as in its defining specification. In `bigSmallEquiv.small_big_decs_equiv`, retain the HOL4 binding distinction between the quantified `d` and the free `ds` at statement translation time.

The final theorem-name reservations distinguish the `smallStepProps.small_eval_match` relation from both HOL theorems. The theorem about the `Mat` expression at line 375 is `smallStepProps.small_eval_Mat_iff`. The theorem about `alt_small_eval` at line 612 keeps `smallStepProps.small_eval_match_thm`. This supersedes the earlier reservation in the partial-progress section.

Three names occur twice with theorem kind in `TARGETS.tsv`. For stage 2 use the following source locations to distinguish all 1,141 occurrences.

| HOL4 script and theorem | Earlier occurrence | Later occurrence |
|---|---|---|
| `unifyScript.sml`, `decode_right_inverse` | Line 98, `unify.decode_right_inverse` | Line 2028, `unify.decode_right_inverse_2028`. Both local statements are identical. |
| `inferPropsScript.sml`, `t_walkstar_no_vars` | Line 1426, `inferProps.t_walkstar_no_vars_local` | Line 1442, `inferProps.t_walkstar_no_vars`, the saved theorem. |
| `smallStepPropsScript.sml`, `small_eval_err_add_ctxt` | Line 226, `smallStepProps.small_eval_err_add_ctxt_226` | Line 254, `smallStepProps.small_eval_err_add_ctxt`, the saved rebinding. |

### Stage 2 notation correction

The following mappings supersede the substitution notation in the Stage 1 coverage paragraph.

| HOL4 notation | Lean application | Module |
|---|---|---|
| `s ◁ t` or `walk* s t` | `walkstar.walkstar s t` | `CakeML.Prelude.Unification` |
| `s ❜ t` | `subst.subst_APPLY s t` | `CakeML.Prelude.FirstOrder` |

A substitution binding variable 0 to variable 1 and variable 1 to a constant illustrates the distinction. One application to variable 0 yields variable 1. Recursive walking reaches the constant. The saved equations for `unify.t_walkstar` and `unify.cwalkstar` use `◁`. The equation for `unify.apply_subst_t` uses `❜`.

In `CakeML.Prelude.PegExec`, the local HOL4 spelling `OME` is `pegexec.OME`. It specializes `peg.optmax` to `peg.MAXerr`. Both PEG theories use `peg.EOF` for `Locs EOFpt EOFpt`. Grammar record projections are `grammar.grammar.start` and `grammar.grammar.rules` in `CakeML.Prelude.Grammar`. The qualified `grammar$` and `location$` ledger entries identify the parsing dependencies in `CakeML.Prelude.Grammar` and `CakeML.Prelude.Location`. For CakeML's specialized grammar names use `gram.NT`, `gram.mkNT`, `gram.NN`, `gram.TK` and `gram.mlptree` from `CakeML.Semantics.Gram`.

The pinned `inferSoundScript.sml` exports `infertype_prog_inc_sound` for the incremental program interface. The name `infer_prog_sound` in the milestone description occurs inside the block comment at lines 1005–1388 of that script. The 16 active theorem targets in `TARGETS.tsv` for this theory include `infertype_prog_inc_sound`.

### Polymorphism and overloaded names in stage 2

In `CakeML.Prelude.FirstOrder`, `walkstar.walkstarR (s : subst.subst α)` compares two values of `term.term β`. The substitution orders variable numbers, and the two terms supply bags of variable numbers and pair counts. Keep both type variables in `unify.walkstarR_trans` and `unify.subterm_walkstarR`. In `CakeML.Prelude.Unification`, `unifDef.allvars` likewise takes a substitution over `α` and two terms over `β`, and returns a set of natural numbers.

In the local `mlint` statements that apply `HD` or `STRLEN` to `toString (i : num)`, use `HOL.num_to_dec_string : Nat → HOL.string` from `CakeML.Prelude.String`. In `fromNatString_toString`, the argument to `mlint.fromNatString` uses `mlint.num_to_str : Nat → mlstring.mlstring`. The source spells list prefix as `pfx <<= master` in `pegCompleteScript.sml`. Both the `list` and the `rich_list` overloads map to `HOL.isPREFIX pfx master` in `CakeML.Prelude.List`.

## Milestone 5, stage 1

The theory namespace is the exact HOL4 name. Use qualified references for ambiguous names, especially `ffi`, `ffi_result`, `state`, `List`, `Eq`, `And`, `Var` and `If`. Write `cfHeaps.local` or unqualified `«local»`. Statement files can use `noncomputable section` and `open Classical`. The following are the other opens in each target file. Counts give source blocks from TARGETS.tsv and mapped non-theorem rows from the export template, including the companion modules.

| Namespace | Module | Blocks | Mapped | Opens |
|---|---|---:|---:|---|
| `cfFFIType` | `CakeML.Characteristic.CfFFIType` | 11 | 31 | `open HOL mlstring` |
| `cfHeapsBase` | `CakeML.Characteristic.CfHeapsBase` | 36 | 68 | `open HOL mlstring semanticPrimitives set_sep`<br>`open cfFFIType (ffi Num Cons)`<br>`open ffi (io_event io_event_size)` |
| `cfHeaps` | `CakeML.Characteristic.CfHeaps` | 2 | 2 | `open HOL mlstring cfHeapsBase set_sep` |
| `evaluate_dec` | `CakeML.Translator.EvaluateDec` | 7 | 8 | `open HOL mlstring ast «namespace» ffi semanticPrimitives evaluate semanticPrimitivesProps evaluateProps` |
| `semanticsProps` | `CakeML.Semantics.Proofs.SemanticsProps` | 6 | 6 | `open HOL mlstring semantics typeSoundInvariants ffi` |
| `ml_prog` | `CakeML.Translator.MlProg` | 24 | 24 | `open HOL mlstring ast «namespace» ffi semanticPrimitives evaluate semanticPrimitivesProps evaluateProps evaluate_dec` |
| `ml_translator` | `CakeML.Translator.MlTranslator` | 80 | 83 | `open HOL mlstring ast «namespace» ffi semanticPrimitives evaluate semanticPrimitivesProps evaluateProps ml_prog fpSem` |
| `cfStore` | `CakeML.Characteristic.CfStore` | 6 | 6 | `open HOL mlstring ast «namespace» ffi semanticPrimitives evaluate semanticPrimitivesProps evaluateProps set_sep cfHeapsBase cfHeaps` |
| `cfNormalise` | `CakeML.Characteristic.CfNormalise` | 3 | 3 | `open HOL mlstring ast «namespace» ffi semanticPrimitives evaluate semanticPrimitivesProps evaluateProps set_sep cfHeapsBase cfHeaps` |
| `cfApp` | `CakeML.Characteristic.CfApp` | 7 | 7 | `open HOL mlstring ast «namespace» ffi semanticPrimitives evaluate semanticPrimitivesProps evaluateProps set_sep cfHeapsBase cfHeaps cfStore` |
| `cf` | `CakeML.Characteristic.Cf` | 93 | 95 | `open HOL mlstring ast «namespace» ffi semanticPrimitives evaluate semanticPrimitivesProps evaluateProps set_sep cfHeapsBase cfHeaps cfApp cfStore cfNormalise`<br>`open ml_translator (types_match no_closures)` |
| `cfTactics` | `CakeML.Characteristic.CfTactics` | 0 | 0 | `open HOL mlstring ast «namespace» ffi semanticPrimitives evaluate semanticPrimitivesProps evaluateProps set_sep cfHeapsBase cfHeaps cf cfStore cfNormalise cfApp` |
| `ml_module_demo` | `CakeML.Translator.MlModuleDemo` | 4 | 31 | `open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog`<br>`open ml_translator hiding Eq And` |
| `ml_pmatch` | `CakeML.Translator.MlPmatch` | 5 | 5 | `open HOL mlstring ast «namespace» ffi semanticPrimitives evaluate semanticPrimitivesProps evaluateProps ml_prog`<br>`open ml_translator hiding Eq And` |
| `ml_monad_translatorBase` | `CakeML.Translator.Monadic.MlMonadTranslatorBase` | 9 | 9 | `open HOL mlstring ast «namespace» ffi semanticPrimitives evaluate semanticPrimitivesProps evaluateProps set_sep cfHeapsBase cfHeaps cfStore` |
| `ml_monadStore` | `CakeML.Translator.Monadic.MlMonadStore` | 0 | 0 | `open HOL mlstring ast «namespace» ffi semanticPrimitives evaluate semanticPrimitivesProps evaluateProps set_sep cfHeapsBase cfHeaps cf cfApp cfStore ml_monad_translatorBase` |
| `ml_optimise` | `CakeML.Translator.MlOptimise` | 6 | 8 | `open HOL mlstring ast «namespace» ffi semanticPrimitives evaluate semanticPrimitivesProps evaluateProps` |
| `ml_pmatch_demo` | `CakeML.Translator.MlPmatchDemo` | 16 | 100 | `open HOL mlstring`<br>`open ast hiding If Let Raise Handle Var`<br>`open «namespace» ffi semanticPrimitives ml_prog`<br>`open ml_translator hiding Eq And` |
| `ml_translator_demo` | `CakeML.Translator.MlTranslatorDemo` | 0 | 10 | `open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog`<br>`open ml_translator hiding Eq And` |
| `ml_translator_test` | `CakeML.Translator.MlTranslatorTest` | 111 | 886 | `open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog`<br>`open ml_translator hiding Eq And`<br>`open mlint` |
| `xcf` | `CakeML.Characteristic.Xcf` | 1 | 1 | `open HOL mlstring ast «namespace» ffi semanticPrimitives evaluate semanticPrimitivesProps evaluateProps set_sep cfHeapsBase cfHeaps cf cfApp cfStore cfNormalise` |

The target files already contained definitions. To preserve their contents, the following additional modules extend the same namespaces. Import the companion module when using the listed generated names. All are available through `import CakeML`. For statements using word-count shifts, import `CakeML.Prelude.WordShifts` directly when working inside a theory.

| Companion module | Additional names within the theory |
|---|---|
| `CakeML.Characteristic.CfFFITypeExtras` | `ffi_inner_CONS` |
| `CakeML.Translator.MlPmatchDemoExtras` | `type_CONS`, `tree_CONS`, `term_CONS`, `exp_CONS` |
| `CakeML.Translator.MlTranslatorTestExtras` | `tyAST_CONS`, `tt_CONS`, `t_CONS`, `rose_tree_CONS`, `pexp_CONS`, `patAST_CONS`, `list_data_CONS`, `foo_REP`, `foo_CONS`, `foo_ABS`, `a_type_CONS`, `a_c_type_CONS`, `a_b_type_CONS` |
| `CakeML.Translator.MlTranslatorTestRaw` | `induction_tree_raw_CONS`, `induction_tree_rawSET`, `induction_tree_rawREL`, `induction_tree_rawMAP`, `induction_tree_REP`, `induction_tree_CONS`, `induction_tree_ABS`, `induction_aux_raw_CONS`, `induction_aux_rawSET`, `induction_aux_rawREL`, `induction_aux_rawMAP`, `induction_aux_REP`, `induction_aux_CONS`, `induction_aux_ABS`, `expdostmtAST_raw_REP`, `expdostmtAST_raw_CONS`, `expdostmtAST_raw_ABS`, `expdostmtAST_rawSET2`, `expdostmtAST_rawSET1`, `expdostmtAST_rawREL`, `expdostmtAST_rawMAP`, `expdostmtAST_REP`, `expdostmtAST_CONS`, `expdostmtAST_ABS`, `expdecAST_raw_REP`, `expdecAST_raw_CONS`, `expdecAST_raw_ABS`, `expdecAST_rawSET`, `expdecAST_rawREL`, `expdecAST_rawMAP`, `expdecAST_REP`, `expdecAST_CONS`, `expdecAST_ABS`, `expAST_raw_CONS`, `expAST_REP`, `expAST_CONS`, `expAST_ABS`, `b_ty_raw_REP`, `b_ty_raw_CONS`, `b_ty_raw_ABS`, `b_ty_rawSET`, `b_ty_rawREL`, `b_ty_rawMAP`, `b_ty_REP`, `b_ty_CONS`, `b_ty_ABS`, `a_ty_raw_CONS`, `a_ty_REP`, `a_ty_CONS`, `a_ty_ABS`, `induction_tree_raw`, `induction_aux_raw`, `expdostmtAST_raw`, `expdecAST_raw`, `expAST_raw`, `b_ty_raw`, `a_ty_raw` |
| `CakeML.Translator.MlTranslatorTestCarriers` | `induction_tree_raw_fcarrier_REP`, `induction_tree_raw_fcarrier_ABS`, `induction_tree_raw_carrier_REP`, `induction_tree_raw_carrier_ABS`, `induction_tree_raw_REP`, `induction_tree_raw_ABS`, `induction_aux_raw_fcarrier_REP`, `induction_aux_raw_fcarrier_ABS`, `induction_aux_raw_carrier_REP`, `induction_aux_raw_carrier_ABS`, `induction_aux_raw_REP`, `induction_aux_raw_ABS`, `expAST_raw_fcarrier_REP`, `expAST_raw_fcarrier_ABS`, `expAST_raw_carrier_REP`, `expAST_raw_carrier_ABS`, `expAST_raw_REP`, `expAST_raw_ABS`, `a_ty_raw_fcarrier_REP`, `a_ty_raw_fcarrier_ABS`, `a_ty_raw_carrier_REP`, `a_ty_raw_carrier_ABS`, `a_ty_raw_REP`, `a_ty_raw_ABS`, `induction_tree_raw_fcarrier`, `induction_tree_raw_carrier`, `induction_aux_raw_fcarrier`, `induction_aux_raw_carrier`, `expAST_raw_fcarrier`, `expAST_raw_carrier`, `a_ty_raw_fcarrier`, `a_ty_raw_carrier` |

### Stage 2 names

Use `thy.name` for every template row except the differences below and the 93 retired temporary bindings listed in PROGRESS.tsv. The record type `foo` and the numerical function `foo` have separate rows. Record selectors use structure projections. Constructor rows give the full kernel name, even where Lean exports a shorter alias. Unqualified HOL4 notation in the table is scoped to the theory before the dollar sign. Use the indicated Lean constant as a function.

| HOL4 | Lean | Module |
|---|---|---|
| `cfFFIType$iStream` | `cfFFIType.ffi_inner.iStream` | `CakeML.Characteristic.CfFFIType` |
| `cfFFIType$iStr` | `cfFFIType.ffi_inner.iStr` | `CakeML.Characteristic.CfFFIType` |
| `cfFFIType$iNum` | `cfFFIType.ffi_inner.iNum` | `CakeML.Characteristic.CfFFIType` |
| `cfFFIType$iList` | `cfFFIType.ffi_inner.iList` | `CakeML.Characteristic.CfFFIType` |
| `cfFFIType$iCons` | `cfFFIType.ffi_inner.iCons` | `CakeML.Characteristic.CfFFIType` |
| `cfFFIType$FFI_TYPE` | `cfFFIType.ffi.FFI_TYPE` | `CakeML.Characteristic.CfFFIType` |
| `cfHeapsBase$Val` | `cfHeapsBase.res.Val` | `CakeML.Characteristic.CfHeapsBase` |
| `cfHeapsBase$Mem` | `cfHeapsBase.heap_part.Mem` | `CakeML.Characteristic.CfHeapsBase` |
| `cfHeapsBase$FFIreturn` | `cfHeapsBase.ffi_result.FFIreturn` | `CakeML.Characteristic.CfHeapsBase` |
| `cfHeapsBase$FFIdiverge` | `cfHeapsBase.ffi_result.FFIdiverge` | `CakeML.Characteristic.CfHeapsBase` |
| `cfHeapsBase$FFI_split` | `cfHeapsBase.heap_part.FFI_split` | `CakeML.Characteristic.CfHeapsBase` |
| `cfHeapsBase$FFI_part` | `cfHeapsBase.heap_part.FFI_part` | `CakeML.Characteristic.CfHeapsBase` |
| `cfHeapsBase$FFI_full` | `cfHeapsBase.heap_part.FFI_full` | `CakeML.Characteristic.CfHeapsBase` |
| `cfHeapsBase$FFIDiv` | `cfHeapsBase.res.FFIDiv` | `CakeML.Characteristic.CfHeapsBase` |
| `cfHeapsBase$Exn` | `cfHeapsBase.res.Exn` | `CakeML.Characteristic.CfHeapsBase` |
| `cfHeapsBase$Div` | `cfHeapsBase.res.Div` | `CakeML.Characteristic.CfHeapsBase` |
| `ml_module_demo$Even` | `ml_module_demo.even.Even` | `CakeML.Translator.MlModuleDemo` |
| `ml_pmatch_demo$Vart` | `ml_pmatch_demo.term.Vart` | `CakeML.Translator.MlPmatchDemo` |
| `ml_pmatch_demo$Var` | `ml_pmatch_demo.exp.Var` | `CakeML.Translator.MlPmatchDemo` |
| `ml_pmatch_demo$Tyvar` | `ml_pmatch_demo.type.Tyvar` | `CakeML.Translator.MlPmatchDemo` |
| `ml_pmatch_demo$Tyapp` | `ml_pmatch_demo.type.Tyapp` | `CakeML.Translator.MlPmatchDemo` |
| `ml_pmatch_demo$Tick` | `ml_pmatch_demo.exp.Tick` | `CakeML.Translator.MlPmatchDemo` |
| `ml_pmatch_demo$Red` | `ml_pmatch_demo.tree.Red` | `CakeML.Translator.MlPmatchDemo` |
| `ml_pmatch_demo$Raise` | `ml_pmatch_demo.exp.Raise` | `CakeML.Translator.MlPmatchDemo` |
| `ml_pmatch_demo$Op` | `ml_pmatch_demo.exp.Op` | `CakeML.Translator.MlPmatchDemo` |
| `ml_pmatch_demo$Let` | `ml_pmatch_demo.exp.Let` | `CakeML.Translator.MlPmatchDemo` |
| `ml_pmatch_demo$If` | `ml_pmatch_demo.exp.If` | `CakeML.Translator.MlPmatchDemo` |
| `ml_pmatch_demo$Handle` | `ml_pmatch_demo.exp.Handle` | `CakeML.Translator.MlPmatchDemo` |
| `ml_pmatch_demo$Empty` | `ml_pmatch_demo.tree.Empty` | `CakeML.Translator.MlPmatchDemo` |
| `ml_pmatch_demo$Const` | `ml_pmatch_demo.term.Const` | `CakeML.Translator.MlPmatchDemo` |
| `ml_pmatch_demo$Comb` | `ml_pmatch_demo.term.Comb` | `CakeML.Translator.MlPmatchDemo` |
| `ml_pmatch_demo$Call` | `ml_pmatch_demo.exp.Call` | `CakeML.Translator.MlPmatchDemo` |
| `ml_pmatch_demo$Black` | `ml_pmatch_demo.tree.Black` | `CakeML.Translator.MlPmatchDemo` |
| `ml_pmatch_demo$Abs` | `ml_pmatch_demo.term.Abs` | `CakeML.Translator.MlPmatchDemo` |
| `ml_translator_test$tyVar` | `ml_translator_test.tyAST.tyVar` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$tyTup` | `ml_translator_test.tyAST.tyTup` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$tyOp` | `ml_translator_test.tyAST.tyOp` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$ti` | `ml_translator_test.bar1.ti` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$ta` | `ml_translator_test.bar1.ta` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$recordtype.idrec.seldef.v_fupd` | `ml_translator_test.idrec.v_fupd` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$recordtype.idrec.seldef.v` | `ml_translator_test.idrec.v` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$recordtype.idrec.seldef.f_fupd` | `ml_translator_test.idrec.f_fupd` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$recordtype.idrec.seldef.f` | `ml_translator_test.idrec.f` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$recordtype.idrec` | `ml_translator_test.idrec.mk` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$recordtype.foo.seldef.start_fupd` | `ml_translator_test.fooRec.start_fupd` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$recordtype.foo.seldef.start` | `ml_translator_test.fooRec.start` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$recordtype.foo.seldef.next_loc_fupd` | `ml_translator_test.fooRec.next_loc_fupd` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$recordtype.foo.seldef.next_loc` | `ml_translator_test.fooRec.next_loc` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$recordtype.foo.seldef.do_mti_fupd` | `ml_translator_test.fooRec.do_mti_fupd` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$recordtype.foo.seldef.do_mti` | `ml_translator_test.fooRec.do_mti` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$recordtype.foo.seldef.do_known_fupd` | `ml_translator_test.fooRec.do_known_fupd` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$recordtype.foo.seldef.do_known` | `ml_translator_test.fooRec.do_known` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$recordtype.foo.seldef.do_call_fupd` | `ml_translator_test.fooRec.do_call_fupd` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$recordtype.foo.seldef.do_call` | `ml_translator_test.fooRec.do_call` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$recordtype.foo` | `ml_translator_test.fooRec.mk` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$patVar` | `ml_translator_test.patAST.patVar` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$patUScore` | `ml_translator_test.patAST.patUScore` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$patTup` | `ml_translator_test.patAST.patTup` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$patLit` | `ml_translator_test.patAST.patLit` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$patApp` | `ml_translator_test.patAST.patApp` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$my_case3` | `ml_translator_test.my_type.my_case3` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$my_case2` | `ml_translator_test.my_type.my_case2` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$my_case1` | `ml_translator_test.my_type.my_case1` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$litString` | `ml_translator_test.litAST.litString` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$litInt` | `ml_translator_test.litAST.litInt` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$expdostmtLet` | `ml_translator_test.expdostmtAST.expdostmtLet` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$expdostmtExp` | `ml_translator_test.expdostmtAST.expdostmtExp` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$expdostmtBind` | `ml_translator_test.expdostmtAST.expdostmtBind` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$expdecTysig` | `ml_translator_test.expdecAST.expdecTysig` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$expdecPatbind` | `ml_translator_test.expdecAST.expdecPatbind` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$expdecFunbind` | `ml_translator_test.expdecAST.expdecFunbind` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$expVar` | `ml_translator_test.expAST.expVar` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$expTup` | `ml_translator_test.expAST.expTup` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$expOp` | `ml_translator_test.expAST.expOp` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$expLit` | `ml_translator_test.expAST.expLit` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$expLet` | `ml_translator_test.expAST.expLet` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$expIf` | `ml_translator_test.expAST.expIf` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$expDo` | `ml_translator_test.expAST.expDo` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$expCon` | `ml_translator_test.expAST.expCon` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$expCase` | `ml_translator_test.expAST.expCase` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$expApp` | `ml_translator_test.expAST.expApp` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$expAbs` | `ml_translator_test.expAST.expAbs` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$clash` | `ml_translator_test.clash_ty.clash` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$Word8` | `ml_translator_test.oldlit.Word8` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$Word64` | `ml_translator_test.oldlit.Word64` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$V` | `ml_translator_test.t.V` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$Ta` | `ml_translator_test.bar2.Ta` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$TI` | `ml_translator_test.bar2.TI` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$Subscript` | `ml_translator_test.exn_type.Subscript` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$StrLit` | `ml_translator_test.oldlit.StrLit` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$SomE` | `ml_translator_test.my_type3.SomE` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$ShapeTestB` | `ml_translator_test.shape_test.ShapeTestB` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$ShapeTestA` | `ml_translator_test.shape_test.ShapeTestA` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$STZ` | `ml_translator_test.simple_type.STZ` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$STY` | `ml_translator_test.simple_type.STY` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$STX` | `ml_translator_test.simple_type.STX` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$STC` | `ml_translator_test.simple_type.STC` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$STB` | `ml_translator_test.simple_type.STB` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$STA` | `ml_translator_test.simple_type.STA` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$ST2Z` | `ml_translator_test.simple_type2.ST2Z` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$ST2Y` | `ml_translator_test.simple_type2.ST2Y` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$ST2X` | `ml_translator_test.simple_type2.ST2X` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$ST2C` | `ml_translator_test.simple_type2.ST2C` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$ST2B` | `ml_translator_test.simple_type2.ST2B` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$ST2A` | `ml_translator_test.simple_type2.ST2A` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$RoseNode` | `ml_translator_test.rose_tree.RoseNode` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$RoseLeaf` | `ml_translator_test.rose_tree.RoseLeaf` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$PMat` | `ml_translator_test.pexp.PMat` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$PLit` | `ml_translator_test.pexp.PLit` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$PCon` | `ml_translator_test.pexp.PCon` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$Non_Eq_Type` | `ml_translator_test.non_eq_type.Non_Eq_Type` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$NonE` | `ml_translator_test.my_type3.NonE` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$ListData` | `ml_translator_test.list_data.ListData` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$LeafData` | `ml_translator_test.list_data.LeafData` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$IntLit` | `ml_translator_test.oldlit.IntLit` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$IndTip` | `ml_translator_test.induction_tree.IndTip` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$IndLink` | `ml_translator_test.induction_tree.IndLink` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$IndBranch` | `ml_translator_test.induction_tree.IndBranch` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$IndAuxTip` | `ml_translator_test.induction_aux.IndAuxTip` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$IndAuxBranch` | `ml_translator_test.induction_aux.IndAuxBranch` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$IndAux` | `ml_translator_test.induction_aux.IndAux` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$Float64` | `ml_translator_test.oldlit.Float64` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$Fail` | `ml_translator_test.exn_type.Fail` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$F` | `ml_translator_test.t.F` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$EE1` | `ml_translator_test.tt.EE1` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$DD1` | `ml_translator_test.tt.DD1` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$D` | `ml_translator_test.t.D` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$Clash` | `ml_translator_test.clash_ty.Clash` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$Char` | `ml_translator_test.oldlit.Char` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$CC1` | `ml_translator_test.tt.CC1` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$BB1` | `ml_translator_test.tt.BB1` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$B2` | `ml_translator_test.b_ty.B2` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$B1` | `ml_translator_test.a_ty.B1` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$AT_Rec` | `ml_translator_test.a_type.AT_Rec` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$AT_Nil` | `ml_translator_test.a_type.AT_Nil` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$ACT_Two` | `ml_translator_test.a_c_type.ACT_Two` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$ACT_Rec` | `ml_translator_test.a_c_type.ACT_Rec` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$ACT_One` | `ml_translator_test.a_c_type.ACT_One` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$ACT_Nil` | `ml_translator_test.a_c_type.ACT_Nil` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$ABT_Rec` | `ml_translator_test.a_b_type.ABT_Rec` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$ABT_Nil` | `ml_translator_test.a_b_type.ABT_Nil` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$AA1` | `ml_translator_test.tt.AA1` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$A2` | `ml_translator_test.b_ty.A2` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$A1` | `ml_translator_test.a_ty.A1` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$foo (type)` | `ml_translator_test.fooRec` | `CakeML.Translator.MlTranslatorTest` |
| `bool$LET` | `HOL.LET` | `CakeML.Prelude.Translator` |
| `num$num_CASE` | `HOL.num_CASE` | `CakeML.Prelude.Translator` |
| `pair$pair_CASE` | `HOL.pair_CASE` | `CakeML.Prelude.Translator` |
| `alist_tree$option_choice_f` | `HOL.option_choice_f` | `CakeML.Prelude.Translator` |
| `sorting$QSORT` | `HOL.QSORT` | `CakeML.Prelude.Translator` |
| `words$word_lsl_bv` | `HOL.word_lsl_bv` | `CakeML.Prelude.WordShifts` |
| `words$word_lsr_bv` | `HOL.word_lsr_bv` | `CakeML.Prelude.WordShifts` |
| `words$word_asr_bv` | `HOL.word_asr_bv` | `CakeML.Prelude.WordShifts` |
| `words$word_ror_bv` | `HOL.word_ror_bv` | `CakeML.Prelude.WordShifts` |
| `bnfPrelims$optSET` | `HOL.optSET` | `CakeML.Prelude.InitialAlgebra` |
| `bnfInitial$bnfFIN` | `HOL.bnfFIN` | `CakeML.Prelude.InitialAlgebra` |
| `bnfInitial$bnfALG` | `HOL.bnfALG` | `CakeML.Prelude.InitialAlgebra` |
| `bnfInitial$bnfMINSET` | `HOL.bnfMINSET` | `CakeML.Prelude.InitialAlgebra` |
| `bnfInitial$bnfMKALG` | `HOL.bnfMKALG` | `CakeML.Prelude.InitialAlgebra` |
| `bnfInitial$bnfBIGPROD` | `HOL.bnfBIGPROD` | `CakeML.Prelude.InitialAlgebra` |
| `bnfInitial$bnfICONS` | `HOL.bnfICONS` | `CakeML.Prelude.InitialAlgebra` |
| `bnfInitial$bnfIALG` | `HOL.bnfIALG` | `CakeML.Prelude.InitialAlgebra` |
| `bnfInitial$bnfNCONS` | `HOL.bnfNCONS` | `CakeML.Prelude.InitialAlgebra` |
| `wellorder$inf` | `HOL.inf` | `CakeML.Prelude.InitialAlgebra` |
| `wellorder$wellorder` | `HOL.wellorder` | `CakeML.Prelude.InitialAlgebra` |
| `wellorder$orderiso` | `HOL.orderiso` | `CakeML.Prelude.InitialAlgebra` |
| `ordinalBasic$ordinal` | `HOL.ordinal` | `CakeML.Prelude.InitialAlgebra` |
| `words$<<~` | `HOL.word_lsl_bv` | `CakeML.Prelude.WordShifts` |
| `words$>>~` | `HOL.word_asr_bv` | `CakeML.Prelude.WordShifts` |
| `words$>>>~` | `HOL.word_lsr_bv` | `CakeML.Prelude.WordShifts` |
| `words$#>>~` | `HOL.word_ror_bv` | `CakeML.Prelude.WordShifts` |
| `cfHeapsBase$loc` | `cfHeapsBase.loc` | `CakeML.Characteristic.CfHeapsBase` |
| `cfHeapsBase$ffi_next` | `cfHeapsBase.ffi_next` | `CakeML.Characteristic.CfHeapsBase` |
| `cfHeapsBase$heap` | `cfHeapsBase.heap` | `CakeML.Characteristic.CfHeapsBase` |
| `cfHeapsBase$hprop` | `cfHeapsBase.hprop` | `CakeML.Characteristic.CfHeapsBase` |
| `cfHeapsBase$ffi_proj` | `cfHeapsBase.ffi_proj` | `CakeML.Characteristic.CfHeapsBase` |
| `cfFFIType$ffi_app` | `cfFFIType.ffi_app` | `CakeML.Characteristic.CfFFIType` |
| `ml_translator$True_ast` | `ml_translator.True_ast` | `CakeML.Translator.MlTranslator` |
| `ml_translator$False_ast` | `ml_translator.False_ast` | `CakeML.Translator.MlTranslator` |
| `ml_translator$ShiftExp` | `ml_translator.ShiftExp` | `CakeML.Translator.MlTranslator` |
| `ml_translator_test$boolTy` | `ml_translator_test.boolTy` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$intTy` | `ml_translator_test.intTy` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$listTy` | `ml_translator_test.listTy` | `CakeML.Translator.MlTranslatorTest` |
| `ml_translator_test$funTy` | `ml_translator_test.funTy` | `CakeML.Translator.MlTranslatorTest` |
| `cfHeapsBase$*+` | `cfHeapsBase.STARPOST` | `CakeML.Characteristic.CfHeapsBase` |
| `cfHeapsBase$==>>` | `set_sep.SEP_IMP` | `CakeML.Prelude.SetSep` |
| `cfHeapsBase$==+>` | `cfHeapsBase.SEP_IMPPOST` | `CakeML.Characteristic.CfHeapsBase` |
| `cfHeapsBase$==v>` | `cfHeapsBase.SEP_IMPPOSTv` | `CakeML.Characteristic.CfHeapsBase` |
| `cfHeapsBase$==e>` | `cfHeapsBase.SEP_IMPPOSTe` | `CakeML.Characteristic.CfHeapsBase` |
| `cfHeapsBase$==f>` | `cfHeapsBase.SEP_IMPPOSTf` | `CakeML.Characteristic.CfHeapsBase` |
| `cfHeapsBase$==d>` | `cfHeapsBase.SEP_IMPPOSTd` | `CakeML.Characteristic.CfHeapsBase` |
| `cfHeapsBase$=~v>` | `cfHeapsBase.SEP_IMPPOSTv_inv` | `CakeML.Characteristic.CfHeapsBase` |
| `cfHeapsBase$=~e>` | `cfHeapsBase.SEP_IMPPOSTe_inv` | `CakeML.Characteristic.CfHeapsBase` |
| `cfHeapsBase$&` | `set_sep.cond` | `CakeML.Prelude.SetSep` |
| `cfHeapsBase$~~>>` | `cfHeapsBase.cell` | `CakeML.Characteristic.CfHeapsBase` |
| `cfHeapsBase$~~>` | `cfHeapsBase.REF` | `CakeML.Characteristic.CfHeapsBase` |
| `ml_translator$-->` | `ml_translator.Arrow` | `CakeML.Translator.MlTranslator` |
| `ml_translator$state` | `semanticPrimitives.state` | `CakeML.Semantics.SemanticPrimitives` |
| `cfApp$state` | `semanticPrimitives.state` | `CakeML.Semantics.SemanticPrimitives` |
| `ml_monad_translatorBase$state` | `semanticPrimitives.state` | `CakeML.Semantics.SemanticPrimitives` |

Keep the 822 template theorem rows for stage 2. The 137 additional target entries absent from those rows use the script spelling within the theory namespace. The two old-style `Eval_` entries at ml_translator script lines 2469 and 3515 are name-generating sites. Inspect the generated export names when expanding them. The distinct fallback names `Eval_generated_2469` and `Eval_generated_3515` were included in the collision check. This stage adds no theorem statements.

### Types and operations

* Use `Prop` for HOL booleans, including data fields. Use `Nat` for num with truncated subtraction and Lean natural division and remainder. Divide by zero gives zero on naturals and remainder returns the dividend. Use `Int` with `HOL.int_div`, `HOL.int_mod`, `HOL.int_quot`, `HOL.int_rem` for floor and truncating operations respectively. The frozen library preserves unspecified integer cases at zero.
* Use `HOL.char` with its `Fin 256` field, `HOL.string` for lists of such characters and `mlstring.mlstring` for CakeML strings. Use `HOL.lit` for HOL strings and `mlstring.mlit` for ML strings. Use `List`, `Option`, right-associated products and sums, and `Unit`. Use `HOL.HD`, `HOL.EL`, `HOL.THE` and other frozen selectors at partial inputs. Lists preserve order and multiplicity. The translator quicksort calls the existing accumulator-based partition, then concatenates the recursive results around the pivot. Its termination measure is list length.
* Use `HOL.set α` for unrestricted predicates and `HOL.fmap α β` for maps with finite support. In particular `cfHeapsBase.heap` is a predicate on heap parts. A heap proposition is a predicate on heaps. A postcondition maps `cfHeapsBase.res` to a heap proposition. Use `set_sep` for the underlying separating conjunction and split predicates. Keep the external FFI state parameter distinct from `cfFFIType.ffi`.
* Use the frozen `HOL.word α`, `HOL.word8`, `HOL.word64`, `HOL.dimindex`, and `HOL.float (Fin 52) (Fin 11)`. The four variable shifts use the unsigned value of a same-width count, with the frozen shift or rotation semantics. Use `HOL.PMATCH` and `HOL.PMATCH_ROW` from the pattern-matching prelude as in the earlier milestones, or equivalent ordered matches with the same incomplete cases.
* Use `HOL.SELECT` and `HOL.ARB` for HOL choice and arbitrary values. Keep nonempty type assumptions when required by the frozen library. Unspecified cases use classical choice of a whole function where the input may affect the result. The FFI destructors recognize the seven constructor images. They are unconstrained outside their union. Keep the function representation of FFI and avoid assuming that these images exhaust it. The internal `ffi_app` is retained for definitions even though the script retires its name.
* The translator tests retain individual pointer-oracle choices. Enumeration inverses outside the constructor range and missing pattern cases use arbitrary functions where the saved equations supply no value. Recursive definitions use structural recursion, size measures, lengths or decreasing numeric differences. The evaluator's clock remains an explicit semantic parameter.

### Datatype package

The generated single-layer domains are right-associated sums of products, with unit for nullary alternatives. Where HOL4 saves only a bijection, choice supplies a pair of inverses. Where no equation about a layer constructor survives, choice supplies an unspecified function. For `tree_CONS`, `t_CONS` and `a_c_type_CONS`, choice ranges over polymorphic functions satisfying the map and support equations. It leaves the correspondence with the public constructors open.

The mutual types in the translator tests use direct Lean inductives. Auxiliary raw functors carry their own map, set and relation operations. The induction pair uses a chosen presentation preserving maps, support and the saved link equation. The expression and list-recursive presentations use chosen inverse pairs. The recursive raw representations are folds evaluated at every algebra index. The second component of `bnfMKALG` always equals that index's operation. Abstraction chooses a preimage when present and an arbitrary input-dependent result otherwise. The auxiliary carrier type uses predicates on ordinals over the one-layer functor at ordinals on a countably infinite type. This represents the infinite bound by `Nat` up to equipotence. The two carrier conversion functions have no saved inverse equations, while the functor-carrier conversions are a chosen bijection. The ordinal model uses order-isomorphism classes of well-orders on subsets. Equivalence of these internal representations to the HOL4 cardinal construction has not been mechanically proved in this definitions stage.

Names beginning with `@temp____` occur only in the template. No type or defining equation for them occurs in the supplied scripts or saved statements. They remain unmapped. The public translated values, environments, states and refinement predicates use their own rows.

### Temporary expression bindings recovered from the generator

This correction supersedes the preceding paragraph on `@temp____` names and the four corresponding problem entries from 06:10 UTC. Use the appended named rows in `NAMES.tsv` for these 93 keys. The earlier `-` placeholders remain in the append-only file. Each key has one concrete Lean mapping.

The generator `abbrev_code` in `translator/ml_translatorLib.sml` takes the expression argument of `Eval` and gives the new constant that argument's type. Thus all these names denote `ast.exp`, including those for functions. HOL4 omits temporary bindings from the saved definitions. No exported equation relates these constants to the public closures, values or one another. Each companion module uses classical choice of a private record with one unrestricted expression field per binding. This allows any combination of values and imposes no equalities or disequalities. In particular, the fields do not all reduce to `HOL.ARB`. Use the public constants for the exported value and environment equations.

| HOL4 | Lean | Module |
| --- | --- | --- |
| `ml_module_demo$@temp____zero_code____` | `ml_module_demo.temp_zero_code` | `CakeML.Translator.MlModuleDemoCode` |
| `ml_module_demo$@temp____two_code____` | `ml_module_demo.temp_two_code` | `CakeML.Translator.MlModuleDemoCode` |
| `ml_module_demo$@temp____add_code____` | `ml_module_demo.temp_add_code` | `CakeML.Translator.MlModuleDemoCode` |
| `ml_pmatch_demo$@temp____variant_code____` | `ml_pmatch_demo.temp_variant_code` | `CakeML.Translator.MlPmatchDemoCode` |
| `ml_pmatch_demo$@temp____trans_code____` | `ml_pmatch_demo.temp_trans_code` | `CakeML.Translator.MlPmatchDemoCode` |
| `ml_pmatch_demo$@temp____is_var_code____` | `ml_pmatch_demo.temp_is_var_code` | `CakeML.Translator.MlPmatchDemoCode` |
| `ml_pmatch_demo$@temp____foo_code____` | `ml_pmatch_demo.temp_foo_code` | `CakeML.Translator.MlPmatchDemoCode` |
| `ml_pmatch_demo$@temp____foo1_code____` | `ml_pmatch_demo.temp_foo1_code` | `CakeML.Translator.MlPmatchDemoCode` |
| `ml_pmatch_demo$@temp____dest_seq_code____` | `ml_pmatch_demo.temp_dest_seq_code` | `CakeML.Translator.MlPmatchDemoCode` |
| `ml_pmatch_demo$@temp____codomain_code____` | `ml_pmatch_demo.temp_codomain_code` | `CakeML.Translator.MlPmatchDemoCode` |
| `ml_pmatch_demo$@temp____balance_black_code____` | `ml_pmatch_demo.temp_balance_black_code` | `CakeML.Translator.MlPmatchDemoCode` |
| `ml_translator_demo$@temp____partition_code____` | `ml_translator_demo.temp_partition_code` | `CakeML.Translator.MlTranslatorDemoCode` |
| `ml_translator_test$@temp____zip4_code____` | `ml_translator_test.temp_zip4_code` | `CakeML.Translator.MlTranslatorTestCode` |
| `ml_translator_test$@temp____word_msb_code____` | `ml_translator_test.temp_word_msb_code` | `CakeML.Translator.MlTranslatorTestCode` |
| `ml_translator_test$@temp____uses_hidden2_code____` | `ml_translator_test.temp_uses_hidden2_code` | `CakeML.Translator.MlTranslatorTestCode` |
| `ml_translator_test$@temp____uses_hidden1_code____` | `ml_translator_test.temp_uses_hidden1_code` | `CakeML.Translator.MlTranslatorTestCode` |
| `ml_translator_test$@temp____the_code____` | `ml_translator_test.temp_the_code` | `CakeML.Translator.MlTranslatorTestCode` |
| `ml_translator_test$@temp____test_code____` | `ml_translator_test.temp_test_code` | `CakeML.Translator.MlTranslatorTestCode` |
| `ml_translator_test$@temp____test2_code____` | `ml_translator_test.temp_test2_code` | `CakeML.Translator.MlTranslatorTestCode` |
| `ml_translator_test$@temp____test1_code____` | `ml_translator_test.temp_test1_code` | `CakeML.Translator.MlTranslatorTestCode` |
| `ml_translator_test$@temp____strcat_code____` | `ml_translator_test.temp_strcat_code` | `CakeML.Translator.MlTranslatorTestCode` |
| `ml_translator_test$@temp____str_ex6_code____` | `ml_translator_test.temp_str_ex6_code` | `CakeML.Translator.MlTranslatorTestCode` |
| `ml_translator_test$@temp____str_ex5_code____` | `ml_translator_test.temp_str_ex5_code` | `CakeML.Translator.MlTranslatorTestCode` |
| `ml_translator_test$@temp____str_ex4_code____` | `ml_translator_test.temp_str_ex4_code` | `CakeML.Translator.MlTranslatorTestCode` |
| `ml_translator_test$@temp____str_ex3_code____` | `ml_translator_test.temp_str_ex3_code` | `CakeML.Translator.MlTranslatorTestCode` |
| `ml_translator_test$@temp____str_ex2_code____` | `ml_translator_test.temp_str_ex2_code` | `CakeML.Translator.MlTranslatorTestCode` |
| `ml_translator_test$@temp____str_ex1_code____` | `ml_translator_test.temp_str_ex1_code` | `CakeML.Translator.MlTranslatorTestCode` |
| `ml_translator_test$@temp____smallnum_sub_str_pre_test_code____` | `ml_translator_test.temp_smallnum_sub_str_pre_test_code` | `CakeML.Translator.MlTranslatorTestCode` |
| `ml_translator_test$@temp____smallnum_sub_pre_test_code____` | `ml_translator_test.temp_smallnum_sub_pre_test_code` | `CakeML.Translator.MlTranslatorTestCode` |
| `ml_translator_test$@temp____smallnum_mod_str_pre_test_code____` | `ml_translator_test.temp_smallnum_mod_str_pre_test_code` | `CakeML.Translator.MlTranslatorTestCode` |
| `ml_translator_test$@temp____smallnum_mod_pre_test_code____` | `ml_translator_test.temp_smallnum_mod_pre_test_code` | `CakeML.Translator.MlTranslatorTestCode` |
| `ml_translator_test$@temp____smallnum_div_test_code____` | `ml_translator_test.temp_smallnum_div_test_code` | `CakeML.Translator.MlTranslatorTestCode` |
| `ml_translator_test$@temp____smallnum_div_str_pre_test_code____` | `ml_translator_test.temp_smallnum_div_str_pre_test_code` | `CakeML.Translator.MlTranslatorTestCode` |
| `ml_translator_test$@temp____smallnum_div_pre_test_code____` | `ml_translator_test.temp_smallnum_div_pre_test_code` | `CakeML.Translator.MlTranslatorTestCode` |
| `ml_translator_test$@temp____smallnum_add_vec_test_code____` | `ml_translator_test.temp_smallnum_add_vec_test_code` | `CakeML.Translator.MlTranslatorTestCode` |
| `ml_translator_test$@temp____smallint_mod_str_pre_test_code____` | `ml_translator_test.temp_smallint_mod_str_pre_test_code` | `CakeML.Translator.MlTranslatorTestCode` |
| `ml_translator_test$@temp____smallint_mod_pre_test_code____` | `ml_translator_test.temp_smallint_mod_pre_test_code` | `CakeML.Translator.MlTranslatorTestCode` |
| `ml_translator_test$@temp____smallint_lt_vec_test_code____` | `ml_translator_test.temp_smallint_lt_vec_test_code` | `CakeML.Translator.MlTranslatorTestCode` |
| `ml_translator_test$@temp____smallint_lt_str_pre_test_code____` | `ml_translator_test.temp_smallint_lt_str_pre_test_code` | `CakeML.Translator.MlTranslatorTestCode` |
| `ml_translator_test$@temp____smallint_div_test_code____` | `ml_translator_test.temp_smallint_div_test_code` | `CakeML.Translator.MlTranslatorTestCode` |
| `ml_translator_test$@temp____smallint_div_str_pre_test_code____` | `ml_translator_test.temp_smallint_div_str_pre_test_code` | `CakeML.Translator.MlTranslatorTestCode` |
| `ml_translator_test$@temp____smallint_div_pre_test_code____` | `ml_translator_test.temp_smallint_div_pre_test_code` | `CakeML.Translator.MlTranslatorTestCode` |
| `ml_translator_test$@temp____shift_test_code____` | `ml_translator_test.temp_shift_test_code` | `CakeML.Translator.MlTranslatorTestCode` |
| `ml_translator_test$@temp____recordtypeidrecseldefv_fupd_code____` | `ml_translator_test.temp_recordtypeidrecseldefv_fupd_code` | `CakeML.Translator.MlTranslatorTestCode` |
| `ml_translator_test$@temp____recordtypeidrecseldefv_code____` | `ml_translator_test.temp_recordtypeidrecseldefv_code` | `CakeML.Translator.MlTranslatorTestCode` |
| `ml_translator_test$@temp____recordtypeidrecseldeff_fupd_code____` | `ml_translator_test.temp_recordtypeidrecseldeff_fupd_code` | `CakeML.Translator.MlTranslatorTestCode` |
| `ml_translator_test$@temp____recordtypeidrecseldeff_code____` | `ml_translator_test.temp_recordtypeidrecseldeff_code` | `CakeML.Translator.MlTranslatorTestCode` |
| `ml_translator_test$@temp____recordtypefooseldefstart_fupd_code____` | `ml_translator_test.temp_recordtypefooseldefstart_fupd_code` | `CakeML.Translator.MlTranslatorTestCode` |
| `ml_translator_test$@temp____recordtypefooseldefstart_code____` | `ml_translator_test.temp_recordtypefooseldefstart_code` | `CakeML.Translator.MlTranslatorTestCode` |
| `ml_translator_test$@temp____recordtypefooseldefnext_loc_fupd_code____` | `ml_translator_test.temp_recordtypefooseldefnext_loc_fupd_code` | `CakeML.Translator.MlTranslatorTestCode` |
| `ml_translator_test$@temp____recordtypefooseldefnext_loc_code____` | `ml_translator_test.temp_recordtypefooseldefnext_loc_code` | `CakeML.Translator.MlTranslatorTestCode` |
| `ml_translator_test$@temp____recordtypefooseldefdo_mti_fupd_code____` | `ml_translator_test.temp_recordtypefooseldefdo_mti_fupd_code` | `CakeML.Translator.MlTranslatorTestCode` |
| `ml_translator_test$@temp____recordtypefooseldefdo_mti_code____` | `ml_translator_test.temp_recordtypefooseldefdo_mti_code` | `CakeML.Translator.MlTranslatorTestCode` |
| `ml_translator_test$@temp____recordtypefooseldefdo_known_fupd_code____` | `ml_translator_test.temp_recordtypefooseldefdo_known_fupd_code` | `CakeML.Translator.MlTranslatorTestCode` |
| `ml_translator_test$@temp____recordtypefooseldefdo_known_code____` | `ml_translator_test.temp_recordtypefooseldefdo_known_code` | `CakeML.Translator.MlTranslatorTestCode` |
| `ml_translator_test$@temp____recordtypefooseldefdo_call_fupd_code____` | `ml_translator_test.temp_recordtypefooseldefdo_call_fupd_code` | `CakeML.Translator.MlTranslatorTestCode` |
| `ml_translator_test$@temp____recordtypefooseldefdo_call_code____` | `ml_translator_test.temp_recordtypefooseldefdo_call_code` | `CakeML.Translator.MlTranslatorTestCode` |
| `ml_translator_test$@temp____ptr_eq_pre_test_code____` | `ml_translator_test.temp_ptr_eq_pre_test_code` | `CakeML.Translator.MlTranslatorTestCode` |
| `ml_translator_test$@temp____ptr_eq_pair_fast_code____` | `ml_translator_test.temp_ptr_eq_pair_fast_code` | `CakeML.Translator.MlTranslatorTestCode` |
| `ml_translator_test$@temp____ptr_eq_many_guard_fast_code____` | `ml_translator_test.temp_ptr_eq_many_guard_fast_code` | `CakeML.Translator.MlTranslatorTestCode` |
| `ml_translator_test$@temp____ptr_eq_guard_fast_code____` | `ml_translator_test.temp_ptr_eq_guard_fast_code` | `CakeML.Translator.MlTranslatorTestCode` |
| `ml_translator_test$@temp____ptr_eq_grouped_guard_fast_code____` | `ml_translator_test.temp_ptr_eq_grouped_guard_fast_code` | `CakeML.Translator.MlTranslatorTestCode` |
| `ml_translator_test$@temp____ptr_eq_fast_eq_code____` | `ml_translator_test.temp_ptr_eq_fast_eq_code` | `CakeML.Translator.MlTranslatorTestCode` |
| `ml_translator_test$@temp____ptr_eq_conj_pre_test_code____` | `ml_translator_test.temp_ptr_eq_conj_pre_test_code` | `CakeML.Translator.MlTranslatorTestCode` |
| `ml_translator_test$@temp____or_pre_code____` | `ml_translator_test.temp_or_pre_code` | `CakeML.Translator.MlTranslatorTestCode` |
| `ml_translator_test$@temp____my_fun_code____` | `ml_translator_test.temp_my_fun_code` | `CakeML.Translator.MlTranslatorTestCode` |
| `ml_translator_test$@temp____module_f5_code____` | `ml_translator_test.temp_module_f5_code` | `CakeML.Translator.MlTranslatorTestCode` |
| `ml_translator_test$@temp____module_f4_code____` | `ml_translator_test.temp_module_f4_code` | `CakeML.Translator.MlTranslatorTestCode` |
| `ml_translator_test$@temp____m4_m5_f_code____` | `ml_translator_test.temp_m4_m5_f_code` | `CakeML.Translator.MlTranslatorTestCode` |
| `ml_translator_test$@temp____m4_f_code____` | `ml_translator_test.temp_m4_f_code` | `CakeML.Translator.MlTranslatorTestCode` |
| `ml_translator_test$@temp____m1_m3_f_code____` | `ml_translator_test.temp_m1_m3_f_code` | `CakeML.Translator.MlTranslatorTestCode` |
| `ml_translator_test$@temp____m1_m2_f_code____` | `ml_translator_test.temp_m1_m2_f_code` | `CakeML.Translator.MlTranslatorTestCode` |
| `ml_translator_test$@temp____m1_f_code____` | `ml_translator_test.temp_m1_f_code` | `CakeML.Translator.MlTranslatorTestCode` |
| `ml_translator_test$@temp____inc_list_code____` | `ml_translator_test.temp_inc_list_code` | `CakeML.Translator.MlTranslatorTestCode` |
| `ml_translator_test$@temp____hidden_f3_code____` | `ml_translator_test.temp_hidden_f3_code` | `CakeML.Translator.MlTranslatorTestCode` |
| `ml_translator_test$@temp____hidden_f1_code____` | `ml_translator_test.temp_hidden_f1_code` | `CakeML.Translator.MlTranslatorTestCode` |
| `ml_translator_test$@temp____hidden_code____` | `ml_translator_test.temp_hidden_code` | `CakeML.Translator.MlTranslatorTestCode` |
| `ml_translator_test$@temp____global_f6_code____` | `ml_translator_test.temp_global_f6_code` | `CakeML.Translator.MlTranslatorTestCode` |
| `ml_translator_test$@temp____global_f2_code____` | `ml_translator_test.temp_global_f2_code` | `CakeML.Translator.MlTranslatorTestCode` |
| `ml_translator_test$@temp____foo_sub_code____` | `ml_translator_test.temp_foo_sub_code` | `CakeML.Translator.MlTranslatorTestCode` |
| `ml_translator_test$@temp____foo_sub_1_code____` | `ml_translator_test.temp_foo_sub_1_code` | `CakeML.Translator.MlTranslatorTestCode` |
| `ml_translator_test$@temp____foo2_code____` | `ml_translator_test.temp_foo2_code` | `CakeML.Translator.MlTranslatorTestCode` |
| `ml_translator_test$@temp____foo1_code____` | `ml_translator_test.temp_foo1_code` | `CakeML.Translator.MlTranslatorTestCode` |
| `ml_translator_test$@temp____dest_var_code____` | `ml_translator_test.temp_dest_var_code` | `CakeML.Translator.MlTranslatorTestCode` |
| `ml_translator_test$@temp____dest_a2_code____` | `ml_translator_test.temp_dest_a2_code` | `CakeML.Translator.MlTranslatorTestCode` |
| `ml_translator_test$@temp____char_to_byte_code____` | `ml_translator_test.temp_char_to_byte_code` | `CakeML.Translator.MlTranslatorTestCode` |
| `ml_translator_test$@temp____char_at_unsafe_code____` | `ml_translator_test.temp_char_at_unsafe_code` | `CakeML.Translator.MlTranslatorTestCode` |
| `ml_translator_test$@temp____char_at_code____` | `ml_translator_test.temp_char_at_code` | `CakeML.Translator.MlTranslatorTestCode` |
| `ml_translator_test$@temp____bar_code____` | `ml_translator_test.temp_bar_code` | `CakeML.Translator.MlTranslatorTestCode` |
| `ml_translator_test$@temp____assert_shape_test_code____` | `ml_translator_test.temp_assert_shape_test_code` | `CakeML.Translator.MlTranslatorTestCode` |
| `ml_translator_test$@temp____assert_cons_test_code____` | `ml_translator_test.temp_assert_cons_test_code` | `CakeML.Translator.MlTranslatorTestCode` |
| `ml_translator_test$@temp____assert_cons_list_test_code____` | `ml_translator_test.temp_assert_cons_list_test_code` | `CakeML.Translator.MlTranslatorTestCode` |
| `ml_translator_test$@temp____and_pre_code____` | `ml_translator_test.temp_and_pre_code` | `CakeML.Translator.MlTranslatorTestCode` |

### Stage 2 name corrections

The 905 theorem targets include 137 local declarations and two name generators. Two local theorems share their spelling with constants. Keep the constants unchanged and use these theorem names in `CakeML.Translator.MlTranslatorTest`.

| HOL4 local theorem | Lean theorem |
| --- | --- |
| `ml_translator_test$induction_fold_ind` (line 163) | `ml_translator_test.induction_fold_ind_local` |
| `ml_translator_test$arith_shift_right_ind` (line 526) | `ml_translator_test.arith_shift_right_ind_local` |

Use the other 135 local names in their theory namespaces. For the two `Eval_` generators in `CakeML.Translator.MlTranslator`, use the following saved names in `ml_translator` in place of the provisional fallback names above.

* Line 2469 generates `Eval_FLOAT_LESS`, `Eval_FLOAT_LESS_EQ`, `Eval_FLOAT_GREATER` and `Eval_FLOAT_GREATER_EQ`.
* Line 3515 generates 60 names. Combine `Eval_smallnum_` or `Eval_smallint_` with one of `add`, `sub`, `mul`, `div`, `mod`, `lt`, `le`, `gt`, `ge`, `eq`. Append the empty suffix, `_vec` or `_str`.

All 822 template theorem names, 137 local names and 64 generated names were checked for collisions against the built project. No statements are introduced here.

### Additional library overloads used by the scripts and exports

| HOL4 | Lean | Module |
| --- | --- | --- |
| `integer$/` | `HOL.int_div` | `CakeML.Prelude.Int` |
| `integer$%` | `HOL.int_mod` | `CakeML.Prelude.Int` |
| `integer$quot` | `HOL.int_quot` | `CakeML.Prelude.Int` |
| `integer$rem` | `HOL.int_rem` | `CakeML.Prelude.Int` |
| `words$&&` | `HOL.word_and` | `CakeML.Prelude.Words` |
| `words$\|\|` | `HOL.word_or` | `CakeML.Prelude.Words` |
| `words$??` | `HOL.word_xor` | `CakeML.Prelude.Words` |
| `words$~` | `HOL.word_1comp` | `CakeML.Prelude.Words` |
| `words$<<` | `HOL.word_lsl` | `CakeML.Prelude.Words` |
| `words$>>` | `HOL.word_asr` | `CakeML.Prelude.Words` |
| `words$>>>` | `HOL.word_lsr` | `CakeML.Prelude.Words` |
| `words$#>>` | `HOL.word_ror` | `CakeML.Prelude.Words` |
| `words$<+` | `HOL.word_lo` | `CakeML.Prelude.Words` |
| `words$<=+` | `HOL.word_ls` | `CakeML.Prelude.Words` |
| `words$>+` | `HOL.word_hi` | `CakeML.Prelude.Words` |
| `words$>=+` | `HOL.word_hs` | `CakeML.Prelude.Words` |
| `words$⊕` | `HOL.word_xor` | `CakeML.Prelude.Words` |
| `words$‖` | `HOL.word_or` | `CakeML.Prelude.Words` |
| `fcp$:+` | `HOL.FCP_UPDATE` | `CakeML.Prelude.Words` |
| `finite_map$\|+` | `HOL.FUPDATE` | `CakeML.Prelude.FiniteMap` |
| `finite_map$\|++` | `HOL.FUPDATE_LIST` | `CakeML.Prelude.FiniteMap` |
| `list$++` | `HOL.APPEND` | `CakeML.Prelude.List` |
| `semanticPrimitives$+++` | `semanticPrimitives.extend_dec_env` | `CakeML.Semantics.SemanticPrimitives` |

### Collection brackets and printed operators

Import `CakeML.Prelude.CollectionOverloads` to use the named list and finite-map overloads. In the saved statements, `xs❲i❳` means `HOL.fEL xs i`, and `xs❲i ↦ v❳` means `HOL.fLUPDATE i v xs`. These abbreviate `HOL.EL i xs` and `HOL.LUPDATE v i xs`. An out-of-range read retains the frozen selector semantics and an out-of-range update preserves the list. For maps, `m⟨k⟩` means `HOL.FAPPLY m k` and `m⟨k ↦ v⟩` means `HOL.fmupdate k v m`, which is `HOL.FUPDATE m (k, v)`. In particular a missing key has the frozen unspecified result.

In word expressions, `≫` is arithmetic right shift and `⋙` is logical right shift. These take natural counts. Use the separate `_bv` operations for counts that are words. The subscript-plus comparisons are unsigned. Resolve `*` between heap predicates as separating conjunction and `**` in natural arithmetic as exponentiation (`HPow.hPow`, Lean `^`).

| HOL4 | Lean | Module |
| --- | --- | --- |
| `list$fEL` | `HOL.fEL` | `CakeML.Prelude.CollectionOverloads` |
| `list$fLUPDATE` | `HOL.fLUPDATE` | `CakeML.Prelude.CollectionOverloads` |
| `finite_map$fmupdate` | `HOL.fmupdate` | `CakeML.Prelude.CollectionOverloads` |
| `finite_map$'` | `HOL.FAPPLY` | `CakeML.Prelude.FiniteMap` |
| `list$≼` | `HOL.isPREFIX` | `CakeML.Prelude.List` |
| `list$⧺` | `HOL.APPEND` | `CakeML.Prelude.List` |
| `relation$꙳` | `HOL.RTC` | `CakeML.Prelude.Core` |
| `set_sep$*` | `set_sep.STAR` | `CakeML.Prelude.SetSep` |
| `integer$&` | `HOL.int_of_num` | `CakeML.Prelude.Int` |
| `fcp$'` | `HOL.fcp_index` | `CakeML.Prelude.Words` |
| `words$≪` | `HOL.word_lsl` | `CakeML.Prelude.Words` |
| `words$≫` | `HOL.word_asr` | `CakeML.Prelude.Words` |
| `words$⋙` | `HOL.word_lsr` | `CakeML.Prelude.Words` |
| `words$⇄` | `HOL.word_ror` | `CakeML.Prelude.Words` |
| `words$<₊` | `HOL.word_lo` | `CakeML.Prelude.Words` |
| `words$≤₊` | `HOL.word_ls` | `CakeML.Prelude.Words` |
| `words$>₊` | `HOL.word_hi` | `CakeML.Prelude.Words` |
| `words$≥₊` | `HOL.word_hs` | `CakeML.Prelude.Words` |
| `words$+` | `HOL.word_add` | `CakeML.Prelude.Words` |
| `words$-` | `HOL.word_sub` | `CakeML.Prelude.Words` |
| `words$−` | `HOL.word_sub` | `CakeML.Prelude.Words` |

### Updated stage 1 counts

Including the recovered temporary expression bindings, the mapped counts in the opening milestone 5 table increase to 34 for `ml_module_demo`, 108 for `ml_pmatch_demo`, 11 for `ml_translator_demo` and 967 for `ml_translator_test`. Source block counts stay unchanged. The 21 theories together account for 1,476 non-theorem mappings and 822 theorem reservations from the template. The 99 additional library rows include aliases for existing declarations.

### Logical operators and type witnesses

Import `CakeML.Prelude.LogicalOverloads` when a statement uses quantification as a function, as in `ml_translator.FORALL_SPLIT`. Write `HOL.FORALL P` for `$! P`. This unfolds to `∀ x, P x`, equivalent by function and proposition extensionality to equality of P with the constantly true predicate. Use `Exists` for the existential quantifier. `HOL.EXISTS` is a list operation. HOL4 equivalence is equality on propositions, interchangeable with Lean's `↔` by proposition extensionality. Keep `$= x` in its original argument order as `Eq x`. The HOL4 kernel calls Hilbert choice `min$@`. Both this name and the earlier `bool$@` entry refer to the same selector.

The type `HOL.itself α` has one inhabitant, `HOL.itself.the_value`. Its parameter identifies the HOL4 type even when the witness occurs as an argument. Write `HOL.univ (HOL.itself.the_value : HOL.itself α)` or simply `(HOL.UNIV : HOL.set α)` for `𝕌(:α)`. Existing operations that take a Lean type directly, such as `HOL.dimindex α`, retain that convention. The 27 additional library rows bring the milestone total to 126.

| HOL4 | Lean | Module |
| --- | --- | --- |
| `min$==>`, `min$⇒` | `HOL.IMP` | `CakeML.Prelude.LogicalOverloads` |
| `min$@` | `HOL.SELECT` | `CakeML.Prelude.Core` |
| `bool$!`, `bool$∀` | `HOL.FORALL` | `CakeML.Prelude.LogicalOverloads` |
| `bool$?`, `bool$∃` | `Exists` | `Init` |
| `bool$<=>`, `bool$⇔` | `Eq` at `Prop` | `Init` |
| `bool$<>`, `bool$≠` | `Ne` | `Init` |
| `bool$¬`, `bool$∧`, `bool$∨` | `Not`, `And`, `Or` | `Init` |
| `bool$itself`, `bool$the_value` | `HOL.itself`, `HOL.itself.the_value` | `CakeML.Prelude.LogicalOverloads` |
| `bool$itself_case` | `HOL.itself_case` | `CakeML.Prelude.LogicalOverloads` |
| `bool$∈` | `HOL.IN` | `CakeML.Prelude.PredSet` |
| `bool$NOTIN`, `bool$∉` | `HOL.NOTIN` | `CakeML.Prelude.LogicalOverloads` |
| `pred_set$univ`, `pred_set$𝕌` | `HOL.univ` | `CakeML.Prelude.LogicalOverloads` |
| `pred_set$∅`, `pred_set$∪`, `pred_set$⊆` | `HOL.EMPTY`, `HOL.UNION`, `HOL.SUBSET` | `CakeML.Prelude.PredSet` |
| `arithmetic$**` | `HPow.hPow` at `Nat` | `Init` |
| `combin$∘` | `Function.comp` | `Init` |

### Numerals, association lists and comparisons

Use ordinary Lean natural literals for printed HOL4 numerals. For an unexpanded numeral term, import `CakeML.Prelude.Numerals`. The tag `HOL.NUMERAL` is the identity. The two digits in HOL4's bijective base-two notation send n to 2n + 1 and 2n + 2. For example, `HOL.NUMERAL (HOL.BIT2 (HOL.BIT1 HOL.ZERO))` represents 4. Apply `HOL.int_of_num` or `HOL.n2w` for an integer or word injection.

The association lists used by `cf.build_rec_env_aux` have the existing type `«namespace».alist α β`. Its expansion is `List (α × β)`. Keep list order and duplicate keys. For ML string comparisons, the named predicates below match the printed argument order, including for greater-than and greater-than-or-equal. For `Eval_char_*` use the separate `HOL.char_lt`, `HOL.char_le`, `HOL.char_gt` and `HOL.char_ge` from `CakeML.Prelude.String`.

| HOL4 | Lean | Module |
|---|---|---|
| `arithmetic$NUMERAL`, `arithmetic$ZERO` | `HOL.NUMERAL`, `HOL.ZERO` | `CakeML.Prelude.Numerals` |
| `arithmetic$BIT1`, `arithmetic$BIT2` | `HOL.BIT1`, `HOL.BIT2` | `CakeML.Prelude.Numerals` |
| `alist$alist` | `namespace.alist` | `CakeML.Semantics.Namespace` |
| `list$::`, `list$[]` | `List.cons`, `List.nil` | `Init` |
| `arithmetic$−`, `arithmetic$≤`, `arithmetic$≥` | `HSub.hSub`, `LE.le`, `GE.ge` at `Nat` | `Init` |
| `integer$+`, `integer$-` or `integer$−`, `integer$*` | `HAdd.hAdd`, `HSub.hSub`, `HMul.hMul` at `Int` | `Init` |
| `integer$<`, `integer$<=` or `integer$≤` | `LT.lt`, `LE.le` at `Int` | `Init` |
| `integer$>`, `integer$>=` or `integer$≥` | `GT.gt`, `GE.ge` at `Int` | `Init` |
| `mlstring$<`, `mlstring$<=` or `mlstring$≤` | `mlstring.mlstring_lt`, `mlstring.mlstring_le` | `CakeML.Basis.Pure.Mlstring` |
| `mlstring$>`, `mlstring$>=` or `mlstring$≥` | `mlstring.mlstring_gt`, `mlstring.mlstring_ge` | `CakeML.Basis.Pure.Mlstring` |

These 26 additional mappings bring the milestone total to 152 library rows.

### Replaced test binding

The two occurrences of `state_fold_trans_ind` in `ml_translator_testScript.sml` are distinct theorem targets. Use `ml_translator_test.state_fold_trans_ind_stale` for the original list induction binding at line 116 in `CakeML.Translator.MlTranslatorTest`. Line 130 replaces it with induction over lists with a universally quantified state. Keep `ml_translator_test.state_fold_trans_ind` for that saved version, the only one in the export template. Counting the retired binding separately brings the stage 2 name count to 1,024.

## Milestone 6 — Basis containers and monadic translation

The module table below follows MODULES.tsv. Counts include generated constants, record operations, type names and constructors. NAMES.tsv also reserves stage 2 theorem names. The earlier local bindings of cfDiv.gify and cfDiv.lprefix_mono_lprefix use the suffix _stale. The theorem clFFI.ffi_get_arg_length_thm shares a HOL spelling with the function clFFI.ffi_get_arg_length.

### Type and expression guide

Use the base conventions. HOL booleans are Prop, num is Nat, int is Int, char is HOL.char, string is HOL.string (List HOL.char), and mlstring is mlstring.mlstring. Use HOL.lit for byte strings and mlstring.mlit for ML literals. Pairs associate to the right, lists and options use List and Option, and sums use Sum. Use HOL.set for predicates and HOL.fmap for finite maps. Use the existing HOL.word index types, HOL.word8 and HOL.word64. WORD8 in translator predicates abbreviates ml_translator.WORD at HOL.word8. Word concatenation puts the head in the least significant bits. The local float64 type is HOL.float (Fin 52) (Fin 11). FLT_MAX is HOL.float_top (Fin 52) (Fin 11). DoubleProg's f2r, nl, precision and abs expand to HOL.float_to_real, HOL.next_lo, HOL.dimindex and HOL.abs respectively.

Use truncated Nat subtraction and the base Nat division and remainder conventions. Use HOL.int_div, HOL.int_mod, HOL.int_quot and HOL.int_rem for signed operations including the frozen treatment of division by zero. The mlrat.rational datatype is an unrestricted Int and Nat pair. Its denominator may be zero. HOL.rat uses Lean Rat with a separate HOL.rat_div and HOL.rat_minv. The inverse of zero is left as a private choice, corresponding to abstraction outside the valid fraction domain. HOL.frac uses a positive denominator and HOL.abs_rat interprets the quotient. HOL.real retains the Dedekind cut representation. Use mlrat.real_of_rat for the script function and qualify HOL.real_of_rat for the base embedding. The conversion from reals uses Hilbert choice on reduced pairs, including when there is no witness.

Use ml_monadBase.M σ α ε for σ → ml_monadBase.exc α ε × σ. The state abbreviation is semanticPrimitives.state and ml_monad_translator.H α σ denotes a relation on an input, an initial abstract state and the final abstract state paired with an evaluation result. CONTAINER refers to ml_translator.CONTAINER. Use set_sep.STAR, cond, emp and SEP_EXISTS for separation logic and ml_translator.Arrow for -->. The programs use the base initial state with the exported changes to stamps, store and oracle. The exception overload failwith means raise_Fail in the array, shape and test examples and raise_Fail1 in the exception examples. handle_fail means handle_Fail1. The record accessor ptr_state_oracle is ptr_state.oracle.

### Equations and choices

The code and environment declarations follow dependencies of the saved equations. MapProg uses the mlmap datatype and imports its module ahead of its position in the manifest. Its map type and value action have different Lean names. The local record types of different examples are separate. Datatype CASE functions take the scrutinee first. ABS and REP use jointly chosen inverse functions on the product or sum carrier, with CONS sharing ABS. For recursive tree and data types no exported CONS equation was found. They use an independently chosen function as in the base recursive datatype examples. A single-constructor enumeration has only one inhabitant. Record updates apply the supplied function to the old field.

HOL.ARB follows the base empty-predicate choice. HD, TL and EL use the base functions. Retain Nonempty constraints where required. Unmatched inputs to ZIP3, write_list, dest_iNum and list_union use choices of functions, so distinct unspecified inputs need not agree. PMATCH failure in qsort returns the base ARB. The FFI decoders use choice of a left inverse on the encoding range. The temporary code names have no exported equations and use separate fields of a private chosen tuple per theory. Generated oracle functions with no exported equations are private choices. Closed values with saved translator representations use the corresponding value constructors.

Recursion follows the expression, list or tree structure when possible. The application rewrites recognize the one-argument Opapp spine directly. In the recursive binding lists the transformed tail must succeed but the result contains the original tail. The two search examples use the remaining index interval or the distance to the state array length. A successful scan_upper from a positive bound returns a smaller index, made explicit in the partition guard. The quicksort recursion uses interval width. The string escape recursion checks the bounds guaranteed by str_findi before the recursive call. Generated side predicates may use equivalent bounds or True where total, including the unconditionally successful vector and string wrappers. Deterministic value relations on closed datatypes may be expressed by equality with their value encoders.

The balanced_map script is absent from the supplied library sources. The tree operations were reconstructed from the program closures and wrapper equations, including cached sizes, comparison direction, split and hedge operations. The invariant and behavior on malformed trees remain an audit risk. The generated size measure for this library tree uses one plus the cached size, both field sizes and both subtree sizes.

### Theory modules and opens

Each module opens Classical and HOL. The table lists additional opens in declaration order. Qualify names where short spellings clash. The two translator logical names Eq and And are normally hidden. The theorem-only modules can open their ancestors as needed.

| Theory | Lean module | Mapped declarations | Additional opens |
|---|---|---:|---|
| `std_prelude` | `CakeML.Translator.StdPrelude` | 83 | mlstring ast «namespace» ffi semanticPrimitives ml_prog, ml_translator hiding Eq And |
| `cfDiv` | `CakeML.Characteristic.CfDiv` | 32 | mlstring ast «namespace» semanticPrimitives evaluate ml_prog std_prelude |
| `mloption` | `CakeML.Basis.Pure.Mloption` | 6 |  |
| `RuntimeProg` | `CakeML.Basis.RuntimeProg` | 23 | mlstring ast «namespace» ffi semanticPrimitives ml_prog, ml_translator hiding Eq And, cfDiv std_prelude |
| `OptionProg` | `CakeML.Basis.OptionProg` | 38 | mlstring ast «namespace» ffi semanticPrimitives ml_prog, ml_translator hiding Eq And, RuntimeProg cfDiv std_prelude |
| `ListProg` | `CakeML.Basis.ListProg` | 192 | mlstring ast «namespace» ffi semanticPrimitives ml_prog, ml_translator hiding Eq And, OptionProg RuntimeProg std_prelude cfDiv |
| `VectorProg` | `CakeML.Basis.VectorProg` | 112 | mlstring ast «namespace» ffi semanticPrimitives ml_prog, ml_translator hiding Eq And, ListProg regexp_compiler |
| `StringProg` | `CakeML.Basis.StringProg` | 169 | mlstring ast «namespace» ffi semanticPrimitives ml_prog, ml_translator hiding Eq And, VectorProg |
| `mlbasicsProg` | `CakeML.Basis.MlbasicsProg` | 104 | mlstring ast «namespace» ffi semanticPrimitives ml_prog, ml_translator hiding Eq And, StringProg |
| `IntProg` | `CakeML.Basis.IntProg` | 127 | mlstring ast «namespace» ffi semanticPrimitives ml_prog, ml_translator hiding Eq And, mlbasicsProg |
| `mlprettyprinter` | `CakeML.Basis.Pure.Mlprettyprinter` | 46 | mlstring misc |
| `PrettyPrinterProg` | `CakeML.Basis.PrettyPrinterProg` | 134 | mlstring ast «namespace» ffi semanticPrimitives ml_prog, ml_translator hiding Eq And, IntProg std_prelude mlprettyprinter |
| `mlrat` | `CakeML.Basis.Pure.Mlrat` | 13 | mlstring |
| `RatProg` | `CakeML.Basis.RatProg` | 93 | mlstring ast «namespace» ffi semanticPrimitives ml_prog, ml_translator hiding Eq And, PrettyPrinterProg mlrat |
| `CharProg` | `CakeML.Basis.CharProg` | 68 | mlstring ast «namespace» ffi semanticPrimitives ml_prog, ml_translator hiding Eq And, RatProg std_prelude |
| `Word64Prog` | `CakeML.Basis.Word64Prog` | 76 | mlstring ast «namespace» ffi semanticPrimitives ml_prog, ml_translator hiding Eq And, CharProg |
| `Word8Prog` | `CakeML.Basis.Word8Prog` | 76 | mlstring ast «namespace» ffi semanticPrimitives ml_prog, ml_translator hiding Eq And, Word64Prog |
| `Word8ArrayProg` | `CakeML.Basis.Word8ArrayProg` | 28 | mlstring ast «namespace» ffi semanticPrimitives ml_prog, ml_translator hiding Eq And, Word8Prog |
| `ArrayProg` | `CakeML.Basis.ArrayProg` | 94 | mlstring ast «namespace» ffi semanticPrimitives ml_prog, ml_translator hiding Eq And, Word8ArrayProg |
| `Word8ArrayProof` | `CakeML.Basis.Word8ArrayProof` | 1 |  |
| `ArrayProof` | `CakeML.Basis.ArrayProof` | 0 |  |
| `MapProg` | `CakeML.Basis.MapProg` | 205 | mlstring ast «namespace» ffi semanticPrimitives ml_prog, ml_translator hiding Eq And, ArrayProg balanced_map std_prelude CharProg |
| `mlset` | `CakeML.Basis.Pure.Mlset` | 25 | balanced_map |
| `SetProg` | `CakeML.Basis.SetProg` | 172 | mlstring ast «namespace» ffi semanticPrimitives ml_prog, ml_translator hiding Eq And, MapProg balanced_map std_prelude CharProg |
| `HashtableProg` | `CakeML.Basis.HashtableProg` | 30 | mlstring ast «namespace» ffi semanticPrimitives ml_prog, ml_translator hiding Eq And, SetProg  CharProg |
| `CommandLineProg` | `CakeML.Basis.CommandLineProg` | 14 | mlstring ast «namespace» ffi semanticPrimitives ml_prog, ml_translator hiding Eq And, HashtableProg  CharProg |
| `cfLetAuto` | `CakeML.Characteristic.CfLetAuto` | 4 | cfHeapsBase set_sep semanticPrimitives mlstring |
| `cfMain` | `CakeML.Characteristic.CfMain` | 1 | cfHeapsBase set_sep semanticPrimitives mlstring |
| `ml_monad_translator` | `CakeML.Translator.Monadic.MlMonadTranslator` | 19 | cfHeapsBase set_sep semanticPrimitives mlstring ast «namespace» evaluate ml_monadBase ml_monad_translatorBase |
| `cfMonad` | `CakeML.Translator.Monadic.CfMonad` | 0 |  |
| `clFFI` | `CakeML.Basis.ClFFI` | 7 | cfHeapsBase set_sep semanticPrimitives mlstring |
| `CommandLineProof` | `CakeML.Basis.CommandLineProof` | 4 | cfHeapsBase set_sep semanticPrimitives mlstring clFFI ml_monadBase |
| `DoubleProg` | `CakeML.Basis.DoubleProg` | 204 | mlstring ast «namespace» ffi semanticPrimitives ml_prog, ml_translator hiding Eq And, CommandLineProg MapProg SetProg CharProg |
| `DoubleFFI` | `CakeML.Basis.DoubleFFI` | 37 | mlstring cfHeapsBase |
| `mlmap` | `CakeML.Basis.Pure.Mlmap` | 38 | balanced_map |
| `HashtableProof` | `CakeML.Basis.HashtableProof` | 10 | cfHeapsBase mlstring semanticPrimitives set_sep MapProg std_prelude, ml_translator hiding Eq And |
| `ListProof` | `CakeML.Basis.ListProof` | 0 |  |
| `runtimeFFI` | `CakeML.Basis.RuntimeFFI` | 4 | cfHeapsBase mlstring |
| `RuntimeProof` | `CakeML.Basis.RuntimeProof` | 1 | cfHeapsBase mlstring |
| `array_global_stateProg` | `CakeML.Translator.Monadic.Examples.ArrayGlobalStateProg` | 228 | mlstring ast «namespace» ffi semanticPrimitives ml_prog, ml_translator hiding Eq And, cfHeapsBase set_sep ml_monadBase, ml_monad_translator (handle_all), ml_monad_translatorBase |
| `array_local_stateProg` | `CakeML.Translator.Monadic.Examples.ArrayLocalStateProg` | 352 | mlstring ast «namespace» ffi semanticPrimitives ml_prog, ml_translator hiding Eq And, cfHeapsBase set_sep ml_monadBase, ml_monad_translator (handle_all), ml_monad_translatorBase |
| `assert_shapeProg` | `CakeML.Translator.Monadic.Examples.AssertShapeProg` | 39 | mlstring ast «namespace» ffi semanticPrimitives ml_prog, ml_translator hiding Eq And, cfHeapsBase set_sep ml_monadBase, ml_monad_translator (handle_all), ml_monad_translatorBase |
| `exceptionProg` | `CakeML.Translator.Monadic.Examples.ExceptionProg` | 37 | mlstring ast «namespace» ffi semanticPrimitives ml_prog, ml_translator hiding Eq And, cfHeapsBase set_sep ml_monadBase, ml_monad_translator (handle_all), ml_monad_translatorBase |
| `exception_arity_testProg` | `CakeML.Translator.Monadic.Examples.ExceptionArityTestProg` | 65 | mlstring ast «namespace» ffi semanticPrimitives ml_prog, ml_translator hiding Eq And, cfHeapsBase set_sep ml_monadBase, ml_monad_translator (handle_all), ml_monad_translatorBase |
| `floyd_warshallProg` | `CakeML.Translator.Monadic.Examples.FloydWarshallProg` | 99 | mlstring ast «namespace» ffi semanticPrimitives ml_prog, ml_translator hiding Eq And, cfHeapsBase set_sep ml_monadBase, ml_monad_translator (handle_all), ml_monad_translatorBase |
| `ml_monad_oracle` | `CakeML.Translator.Monadic.MlMonadOracle` | 5 | ml_monadBase ml_monad_translatorBase semanticPrimitives cfHeapsBase ast |
| `monadic_array_searchProg` | `CakeML.Translator.Monadic.Examples.MonadicArraySearchProg` | 50 | mlstring ast «namespace» ffi semanticPrimitives ml_prog, ml_translator hiding Eq And, cfHeapsBase set_sep ml_monadBase, ml_monad_translator (handle_all), ml_monad_translatorBase |
| `monadic_doubleArgProg` | `CakeML.Translator.Monadic.Examples.MonadicDoubleArgProg` | 39 | mlstring ast «namespace» ffi semanticPrimitives ml_prog, ml_translator hiding Eq And, cfHeapsBase set_sep ml_monadBase, ml_monad_translator (handle_all), ml_monad_translatorBase |
| `monadic_ptr_eq` | `CakeML.Translator.Monadic.Examples.MonadicPtrEq` | 24 | mlstring ast «namespace» ffi semanticPrimitives ml_prog, ml_translator hiding Eq And, cfHeapsBase set_sep ml_monadBase, ml_monad_translator (handle_all), ml_monad_translatorBase |
| `poly_array_sortProg` | `CakeML.Translator.Monadic.Examples.PolyArraySortProg` | 103 | mlstring ast «namespace» ffi semanticPrimitives ml_prog, ml_translator hiding Eq And, cfHeapsBase set_sep ml_monadBase, ml_monad_translator (handle_all), ml_monad_translatorBase |
| `ref_stateProg` | `CakeML.Translator.Monadic.Examples.RefStateProg` | 45 | mlstring ast «namespace» ffi semanticPrimitives ml_prog, ml_translator hiding Eq And, cfHeapsBase set_sep ml_monadBase, ml_monad_translator (handle_all), ml_monad_translatorBase |
| `runProg` | `CakeML.Translator.Monadic.Examples.RunProg` | 77 | mlstring ast «namespace» ffi semanticPrimitives ml_prog, ml_translator hiding Eq And, cfHeapsBase set_sep ml_monadBase, ml_monad_translator (handle_all), ml_monad_translatorBase |
| `test_assumProg` | `CakeML.Translator.Monadic.Examples.TestAssumProg` | 98 | mlstring ast «namespace» ffi semanticPrimitives ml_prog, ml_translator hiding Eq And, cfHeapsBase set_sep ml_monadBase, ml_monad_translator (handle_all), ml_monad_translatorBase |
| `test_precondProg` | `CakeML.Translator.Monadic.Examples.TestPrecondProg` | 161 | mlstring ast «namespace» ffi semanticPrimitives ml_prog, ml_translator hiding Eq And, cfHeapsBase set_sep ml_monadBase, ml_monad_translator (handle_all), ml_monad_translatorBase |
| `test_run` | `CakeML.Translator.Monadic.Examples.TestRun` | 148 | mlstring ast «namespace» ffi semanticPrimitives ml_prog, ml_translator hiding Eq And, cfHeapsBase set_sep ml_monadBase, ml_monad_translator (handle_all), ml_monad_translatorBase |

### Name exceptions and shared library mappings

The table includes all library rows and all changes beyond replacing the theory separator with a dot. Constructor rows use canonical names. Use backtick-free qualified names in Lean, escaping reserved components with guillemets as needed.

| HOL4 | Lean | Module |
|---|---|---|
| `std_prelude$@temp____update_code____` | `std_prelude.temp_update_code` | `CakeML.Translator.StdPrelude` |
| `std_prelude$@temp____uncurry_code____` | `std_prelude.temp_uncurry_code` | `CakeML.Translator.StdPrelude` |
| `std_prelude$@temp____snd_code____` | `std_prelude.temp_snd_code` | `CakeML.Translator.StdPrelude` |
| `std_prelude$@temp____pre_code____` | `std_prelude.temp_pre_code` | `CakeML.Translator.StdPrelude` |
| `std_prelude$@temp____odd_code____` | `std_prelude.temp_odd_code` | `CakeML.Translator.StdPrelude` |
| `std_prelude$@temp____o_1_code____` | `std_prelude.temp_o_1_code` | `CakeML.Translator.StdPrelude` |
| `std_prelude$@temp____min_code____` | `std_prelude.temp_min_code` | `CakeML.Translator.StdPrelude` |
| `std_prelude$@temp____max_code____` | `std_prelude.temp_max_code` | `CakeML.Translator.StdPrelude` |
| `std_prelude$@temp____least_code____` | `std_prelude.temp_least_code` | `CakeML.Translator.StdPrelude` |
| `std_prelude$@temp____k_code____` | `std_prelude.temp_k_code` | `CakeML.Translator.StdPrelude` |
| `std_prelude$@temp____i_code____` | `std_prelude.temp_i_code` | `CakeML.Translator.StdPrelude` |
| `std_prelude$@temp____fst_code____` | `std_prelude.temp_fst_code` | `CakeML.Translator.StdPrelude` |
| `std_prelude$@temp____exp_1_code____` | `std_prelude.temp_exp_1_code` | `CakeML.Translator.StdPrelude` |
| `std_prelude$@temp____even_code____` | `std_prelude.temp_even_code` | `CakeML.Translator.StdPrelude` |
| `std_prelude$@temp____curry_code____` | `std_prelude.temp_curry_code` | `CakeML.Translator.StdPrelude` |
| `std_prelude$@temp____c_code____` | `std_prelude.temp_c_code` | `CakeML.Translator.StdPrelude` |
| `std_prelude$@temp____append_code____` | `std_prelude.temp_append_code` | `CakeML.Translator.StdPrelude` |
| `std_prelude$@temp____abs_diff_code____` | `std_prelude.temp_abs_diff_code` | `CakeML.Translator.StdPrelude` |
| `RuntimeProg$@temp____fullgc_code____` | `RuntimeProg.temp_fullgc_code` | `CakeML.Basis.RuntimeProg` |
| `RuntimeProg$@temp____fail_code____` | `RuntimeProg.temp_fail_code` | `CakeML.Basis.RuntimeProg` |
| `RuntimeProg$@temp____debugmsg_code____` | `RuntimeProg.temp_debugmsg_code` | `CakeML.Basis.RuntimeProg` |
| `OptionProg$@temp____the_code____` | `OptionProg.temp_the_code` | `CakeML.Basis.OptionProg` |
| `OptionProg$@temp____option_map_code____` | `OptionProg.temp_option_map_code` | `CakeML.Basis.OptionProg` |
| `OptionProg$@temp____option_map2_code____` | `OptionProg.temp_option_map2_code` | `CakeML.Basis.OptionProg` |
| `OptionProg$@temp____option_join_code____` | `OptionProg.temp_option_join_code` | `CakeML.Basis.OptionProg` |
| `OptionProg$@temp____mappartial_code____` | `OptionProg.temp_mappartial_code` | `CakeML.Basis.OptionProg` |
| `OptionProg$@temp____is_some_code____` | `OptionProg.temp_is_some_code` | `CakeML.Basis.OptionProg` |
| `OptionProg$@temp____is_none_code____` | `OptionProg.temp_is_none_code` | `CakeML.Basis.OptionProg` |
| `OptionProg$@temp____getopt_code____` | `OptionProg.temp_getopt_code` | `CakeML.Basis.OptionProg` |
| `OptionProg$@temp____filter_code____` | `OptionProg.temp_filter_code` | `CakeML.Basis.OptionProg` |
| `OptionProg$@temp____composepartial_code____` | `OptionProg.temp_composepartial_code` | `CakeML.Basis.OptionProg` |
| `OptionProg$@temp____compose_code____` | `OptionProg.temp_compose_code` | `CakeML.Basis.OptionProg` |
| `OptionProg$@temp____compare_code____` | `OptionProg.temp_compare_code` | `CakeML.Basis.OptionProg` |
| `ListProg$@temp____tl_code____` | `ListProg.temp_tl_code` | `CakeML.Basis.ListProg` |
| `ListProg$@temp____tabulate_1_code____` | `ListProg.temp_tabulate_1_code` | `CakeML.Basis.ListProg` |
| `ListProg$@temp____sort_code____` | `ListProg.temp_sort_code` | `CakeML.Basis.ListProg` |
| `ListProg$@temp____sort3_tail_code____` | `ListProg.temp_sort3_tail_code` | `CakeML.Basis.ListProg` |
| `ListProg$@temp____sort2_tail_code____` | `ListProg.temp_sort2_tail_code` | `CakeML.Basis.ListProg` |
| `ListProg$@temp____reverse_code____` | `ListProg.temp_reverse_code` | `CakeML.Basis.ListProg` |
| `ListProg$@temp____partition_code____` | `ListProg.temp_partition_code` | `CakeML.Basis.ListProg` |
| `ListProg$@temp____pad_right_code____` | `ListProg.temp_pad_right_code` | `CakeML.Basis.ListProg` |
| `ListProg$@temp____pad_left_code____` | `ListProg.temp_pad_left_code` | `CakeML.Basis.ListProg` |
| `ListProg$@temp____null_code____` | `ListProg.temp_null_code` | `CakeML.Basis.ListProg` |
| `ListProg$@temp____mergesort_tail_code____` | `ListProg.temp_mergesort_tail_code` | `CakeML.Basis.ListProg` |
| `ListProg$@temp____mapi_1_code____` | `ListProg.temp_mapi_1_code` | `CakeML.Basis.ListProg` |
| `ListProg$@temp____map_rev_code____` | `ListProg.temp_map_rev_code` | `CakeML.Basis.ListProg` |
| `ListProg$@temp____list_append_code____` | `ListProg.temp_list_append_code` | `CakeML.Basis.ListProg` |
| `ListProg$@temp____length_code____` | `ListProg.temp_length_code` | `CakeML.Basis.ListProg` |
| `ListProg$@temp____hd_code____` | `ListProg.temp_hd_code` | `CakeML.Basis.ListProg` |
| `ListProg$@temp____getitem_code____` | `ListProg.temp_getitem_code` | `CakeML.Basis.ListProg` |
| `ListProg$@temp____genlist_code____` | `ListProg.temp_genlist_code` | `CakeML.Basis.ListProg` |
| `ListProg$@temp____foldli_code____` | `ListProg.temp_foldli_code` | `CakeML.Basis.ListProg` |
| `ListProg$@temp____flat_rev_code____` | `ListProg.temp_flat_rev_code` | `CakeML.Basis.ListProg` |
| `ListProg$@temp____filter_rev_code____` | `ListProg.temp_filter_rev_code` | `CakeML.Basis.ListProg` |
| `ListProg$@temp____div2_code____` | `ListProg.temp_div2_code` | `CakeML.Basis.ListProg` |
| `ListProg$@temp____aupdate_code____` | `ListProg.temp_aupdate_code` | `CakeML.Basis.ListProg` |
| `ListProg$@temp____aevery_code____` | `ListProg.temp_aevery_code` | `CakeML.Basis.ListProg` |
| `VectorProg$@temp____vector_subvector_code____` | `VectorProg.temp_vector_subvector_code` | `CakeML.Basis.VectorProg` |
| `VectorProg$@temp____vector_sub_code____` | `VectorProg.temp_vector_sub_code` | `CakeML.Basis.VectorProg` |
| `VectorProg$@temp____vector_length_code____` | `VectorProg.temp_vector_length_code` | `CakeML.Basis.VectorProg` |
| `VectorProg$@temp____vector_fromlist_code____` | `VectorProg.temp_vector_fromlist_code` | `CakeML.Basis.VectorProg` |
| `VectorProg$@temp____update_1_code____` | `VectorProg.temp_update_1_code` | `CakeML.Basis.VectorProg` |
| `VectorProg$@temp____tolist_code____` | `VectorProg.temp_tolist_code` | `CakeML.Basis.VectorProg` |
| `VectorProg$@temp____tabulate_1_code____` | `VectorProg.temp_tabulate_1_code` | `CakeML.Basis.VectorProg` |
| `VectorProg$@temp____mapi_1_code____` | `VectorProg.temp_mapi_1_code` | `CakeML.Basis.VectorProg` |
| `VectorProg$@temp____map_1_code____` | `VectorProg.temp_map_1_code` | `CakeML.Basis.VectorProg` |
| `VectorProg$@temp____foldri_1_code____` | `VectorProg.temp_foldri_1_code` | `CakeML.Basis.VectorProg` |
| `VectorProg$@temp____foldr_1_code____` | `VectorProg.temp_foldr_1_code` | `CakeML.Basis.VectorProg` |
| `VectorProg$@temp____foldli_1_code____` | `VectorProg.temp_foldli_1_code` | `CakeML.Basis.VectorProg` |
| `VectorProg$@temp____foldl_1_code____` | `VectorProg.temp_foldl_1_code` | `CakeML.Basis.VectorProg` |
| `VectorProg$@temp____findi_code____` | `VectorProg.temp_findi_code` | `CakeML.Basis.VectorProg` |
| `VectorProg$@temp____find_1_code____` | `VectorProg.temp_find_1_code` | `CakeML.Basis.VectorProg` |
| `VectorProg$@temp____exists_1_code____` | `VectorProg.temp_exists_1_code` | `CakeML.Basis.VectorProg` |
| `VectorProg$@temp____concat_1_code____` | `VectorProg.temp_concat_1_code` | `CakeML.Basis.VectorProg` |
| `VectorProg$@temp____collate_1_code____` | `VectorProg.temp_collate_1_code` | `CakeML.Basis.VectorProg` |
| `VectorProg$@temp____all_1_code____` | `VectorProg.temp_all_1_code` | `CakeML.Basis.VectorProg` |
| `StringProg$@temp____translate_code____` | `StringProg.temp_translate_code` | `CakeML.Basis.StringProg` |
| `StringProg$@temp____tokens_code____` | `StringProg.temp_tokens_code` | `CakeML.Basis.StringProg` |
| `StringProg$@temp____string_substring_code____` | `StringProg.temp_string_substring_code` | `CakeML.Basis.StringProg` |
| `StringProg$@temp____string_sub_code____` | `StringProg.temp_string_sub_code` | `CakeML.Basis.StringProg` |
| `StringProg$@temp____string_strcat_code____` | `StringProg.temp_string_strcat_code` | `CakeML.Basis.StringProg` |
| `StringProg$@temp____string_size_code____` | `StringProg.temp_string_size_code` | `CakeML.Basis.StringProg` |
| `StringProg$@temp____string_scanneq_code____` | `StringProg.temp_string_scanneq_code` | `CakeML.Basis.StringProg` |
| `StringProg$@temp____string_scaneq_code____` | `StringProg.temp_string_scaneq_code` | `CakeML.Basis.StringProg` |
| `StringProg$@temp____string_lt_code____` | `StringProg.temp_string_lt_code` | `CakeML.Basis.StringProg` |
| `StringProg$@temp____string_le_code____` | `StringProg.temp_string_le_code` | `CakeML.Basis.StringProg` |
| `StringProg$@temp____string_implode_code____` | `StringProg.temp_string_implode_code` | `CakeML.Basis.StringProg` |
| `StringProg$@temp____string_gt_code____` | `StringProg.temp_string_gt_code` | `CakeML.Basis.StringProg` |
| `StringProg$@temp____string_ge_code____` | `StringProg.temp_string_ge_code` | `CakeML.Basis.StringProg` |
| `StringProg$@temp____string_fast_lt_code____` | `StringProg.temp_string_fast_lt_code` | `CakeML.Basis.StringProg` |
| `StringProg$@temp____string_fast_le_code____` | `StringProg.temp_string_fast_le_code` | `CakeML.Basis.StringProg` |
| `StringProg$@temp____string_fast_gt_code____` | `StringProg.temp_string_fast_gt_code` | `CakeML.Basis.StringProg` |
| `StringProg$@temp____string_fast_ge_code____` | `StringProg.temp_string_fast_ge_code` | `CakeML.Basis.StringProg` |
| `StringProg$@temp____string_explode_code____` | `StringProg.temp_string_explode_code` | `CakeML.Basis.StringProg` |
| `StringProg$@temp____string_eq_code____` | `StringProg.temp_string_eq_code` | `CakeML.Basis.StringProg` |
| `StringProg$@temp____string_concat_code____` | `StringProg.temp_string_concat_code` | `CakeML.Basis.StringProg` |
| `StringProg$@temp____strcat_code____` | `StringProg.temp_strcat_code` | `CakeML.Basis.StringProg` |
| `StringProg$@temp____splitl_code____` | `StringProg.temp_splitl_code` | `CakeML.Basis.StringProg` |
| `StringProg$@temp____issuffix_code____` | `StringProg.temp_issuffix_code` | `CakeML.Basis.StringProg` |
| `StringProg$@temp____issubstring_code____` | `StringProg.temp_issubstring_code` | `CakeML.Basis.StringProg` |
| `StringProg$@temp____isprefix_code____` | `StringProg.temp_isprefix_code` | `CakeML.Basis.StringProg` |
| `StringProg$@temp____fields_code____` | `StringProg.temp_fields_code` | `CakeML.Basis.StringProg` |
| `StringProg$@temp____fast_compare_code____` | `StringProg.temp_fast_compare_code` | `CakeML.Basis.StringProg` |
| `StringProg$@temp____extract_code____` | `StringProg.temp_extract_code` | `CakeML.Basis.StringProg` |
| `StringProg$@temp____escape_str_code____` | `StringProg.temp_escape_str_code` | `CakeML.Basis.StringProg` |
| `StringProg$@temp____escape_char_code____` | `StringProg.temp_escape_char_code` | `CakeML.Basis.StringProg` |
| `StringProg$@temp____concatwith_code____` | `StringProg.temp_concatwith_code` | `CakeML.Basis.StringProg` |
| `StringProg$@temp____compare_1_code____` | `StringProg.temp_compare_1_code` | `CakeML.Basis.StringProg` |
| `StringProg$@temp____collate_1_code____` | `StringProg.temp_collate_1_code` | `CakeML.Basis.StringProg` |
| `StringProg$@temp____chr_to_str_code____` | `StringProg.temp_chr_to_str_code` | `CakeML.Basis.StringProg` |
| `StringProg$@temp____char_escaped_code____` | `StringProg.temp_char_escaped_code` | `CakeML.Basis.StringProg` |
| `StringProg$@temp____char_escape_seq_code____` | `StringProg.temp_char_escape_seq_code` | `CakeML.Basis.StringProg` |
| `mlbasicsProg$@temp____uminus_code____` | `mlbasicsProg.temp_uminus_code` | `CakeML.Basis.MlbasicsProg` |
| `mlbasicsProg$@temp____times_code____` | `mlbasicsProg.temp_times_code` | `CakeML.Basis.MlbasicsProg` |
| `mlbasicsProg$@temp____strcat_1_code____` | `mlbasicsProg.temp_strcat_1_code` | `CakeML.Basis.MlbasicsProg` |
| `mlbasicsProg$@temp____plus_code____` | `mlbasicsProg.temp_plus_code` | `CakeML.Basis.MlbasicsProg` |
| `mlbasicsProg$@temp____pair_tostring_code____` | `mlbasicsProg.temp_pair_tostring_code` | `CakeML.Basis.MlbasicsProg` |
| `mlbasicsProg$@temp____pair_compare_code____` | `mlbasicsProg.temp_pair_compare_code` | `CakeML.Basis.MlbasicsProg` |
| `mlbasicsProg$@temp____not_code____` | `mlbasicsProg.temp_not_code` | `CakeML.Basis.MlbasicsProg` |
| `mlbasicsProg$@temp____neq_code____` | `mlbasicsProg.temp_neq_code` | `CakeML.Basis.MlbasicsProg` |
| `mlbasicsProg$@temp____mod_1_code____` | `mlbasicsProg.temp_mod_1_code` | `CakeML.Basis.MlbasicsProg` |
| `mlbasicsProg$@temp____minus_code____` | `mlbasicsProg.temp_minus_code` | `CakeML.Basis.MlbasicsProg` |
| `mlbasicsProg$@temp____lt_code____` | `mlbasicsProg.temp_lt_code` | `CakeML.Basis.MlbasicsProg` |
| `mlbasicsProg$@temp____le_code____` | `mlbasicsProg.temp_le_code` | `CakeML.Basis.MlbasicsProg` |
| `mlbasicsProg$@temp____gt_code____` | `mlbasicsProg.temp_gt_code` | `CakeML.Basis.MlbasicsProg` |
| `mlbasicsProg$@temp____ge_code____` | `mlbasicsProg.temp_ge_code` | `CakeML.Basis.MlbasicsProg` |
| `mlbasicsProg$@temp____f_code____` | `mlbasicsProg.temp_f_code` | `CakeML.Basis.MlbasicsProg` |
| `mlbasicsProg$@temp____eq_code____` | `mlbasicsProg.temp_eq_code` | `CakeML.Basis.MlbasicsProg` |
| `mlbasicsProg$@temp____div_1_code____` | `mlbasicsProg.temp_div_1_code` | `CakeML.Basis.MlbasicsProg` |
| `mlbasicsProg$@temp____bool_tostring_code____` | `mlbasicsProg.temp_bool_tostring_code` | `CakeML.Basis.MlbasicsProg` |
| `mlbasicsProg$@temp____bool_not_code____` | `mlbasicsProg.temp_bool_not_code` | `CakeML.Basis.MlbasicsProg` |
| `mlbasicsProg$@temp____bool_fromstring_code____` | `mlbasicsProg.temp_bool_fromstring_code` | `CakeML.Basis.MlbasicsProg` |
| `mlbasicsProg$@temp____bool_eq_code____` | `mlbasicsProg.temp_bool_eq_code` | `CakeML.Basis.MlbasicsProg` |
| `mlbasicsProg$@temp____bool_compare_code____` | `mlbasicsProg.temp_bool_compare_code` | `CakeML.Basis.MlbasicsProg` |
| `mlbasicsProg$@temp____append_1_code____` | `mlbasicsProg.temp_append_1_code` | `CakeML.Basis.MlbasicsProg` |
| `IntProg$@temp____tostring_code____` | `IntProg.temp_tostring_code` | `CakeML.Basis.IntProg` |
| `IntProg$@temp____tochar_code____` | `IntProg.temp_tochar_code` | `CakeML.Basis.IntProg` |
| `IntProg$@temp____padlen_dec_code____` | `IntProg.temp_padlen_dec_code` | `CakeML.Basis.IntProg` |
| `IntProg$@temp____maxsmall_dec_code____` | `IntProg.temp_maxsmall_dec_code` | `CakeML.Basis.IntProg` |
| `IntProg$@temp____int_uminus_code____` | `IntProg.temp_int_uminus_code` | `CakeML.Basis.IntProg` |
| `IntProg$@temp____int_to_string_code____` | `IntProg.temp_int_to_string_code` | `CakeML.Basis.IntProg` |
| `IntProg$@temp____int_times_code____` | `IntProg.temp_int_times_code` | `CakeML.Basis.IntProg` |
| `IntProg$@temp____int_rem_code____` | `IntProg.temp_int_rem_code` | `CakeML.Basis.IntProg` |
| `IntProg$@temp____int_quot_code____` | `IntProg.temp_int_quot_code` | `CakeML.Basis.IntProg` |
| `IntProg$@temp____int_plus_code____` | `IntProg.temp_int_plus_code` | `CakeML.Basis.IntProg` |
| `IntProg$@temp____int_mod_code____` | `IntProg.temp_int_mod_code` | `CakeML.Basis.IntProg` |
| `IntProg$@temp____int_minus_code____` | `IntProg.temp_int_minus_code` | `CakeML.Basis.IntProg` |
| `IntProg$@temp____int_lt_code____` | `IntProg.temp_int_lt_code` | `CakeML.Basis.IntProg` |
| `IntProg$@temp____int_le_code____` | `IntProg.temp_int_le_code` | `CakeML.Basis.IntProg` |
| `IntProg$@temp____int_gt_code____` | `IntProg.temp_int_gt_code` | `CakeML.Basis.IntProg` |
| `IntProg$@temp____int_ge_code____` | `IntProg.temp_int_ge_code` | `CakeML.Basis.IntProg` |
| `IntProg$@temp____int_gcd_code____` | `IntProg.temp_int_gcd_code` | `CakeML.Basis.IntProg` |
| `IntProg$@temp____int_div_code____` | `IntProg.temp_int_div_code` | `CakeML.Basis.IntProg` |
| `IntProg$@temp____int_cmp_code____` | `IntProg.temp_int_cmp_code` | `CakeML.Basis.IntProg` |
| `IntProg$@temp____fromstring_unsafe_code____` | `IntProg.temp_fromstring_unsafe_code` | `CakeML.Basis.IntProg` |
| `IntProg$@temp____fromstring_code____` | `IntProg.temp_fromstring_code` | `CakeML.Basis.IntProg` |
| `IntProg$@temp____fromnatstring_code____` | `IntProg.temp_fromnatstring_code` | `CakeML.Basis.IntProg` |
| `IntProg$@temp____fromchar_unsafe_code____` | `IntProg.temp_fromchar_unsafe_code` | `CakeML.Basis.IntProg` |
| `IntProg$@temp____fromchar_code____` | `IntProg.temp_fromchar_code` | `CakeML.Basis.IntProg` |
| `IntProg$@temp____exp_for_dec_enc_code____` | `IntProg.temp_exp_for_dec_enc_code` | `CakeML.Basis.IntProg` |
| `IntProg$@temp____abs_code____` | `IntProg.temp_abs_code` | `CakeML.Basis.IntProg` |
| `mlprettyprinter$PP_Data` | `mlprettyprinter.pp_data.PP_Data` | `CakeML.Basis.Pure.Mlprettyprinter` |
| `mlprettyprinter$Default_Type` | `mlprettyprinter.default_type.Default_Type` | `CakeML.Basis.Pure.Mlprettyprinter` |
| `PrettyPrinterProg$@temp____rename_pp_string_code____` | `PrettyPrinterProg.temp_rename_pp_string_code` | `CakeML.Basis.PrettyPrinterProg` |
| `PrettyPrinterProg$@temp____rename_pp_list_code____` | `PrettyPrinterProg.temp_rename_pp_list_code` | `CakeML.Basis.PrettyPrinterProg` |
| `PrettyPrinterProg$@temp____rename_pp_char_code____` | `PrettyPrinterProg.temp_rename_pp_char_code` | `CakeML.Basis.PrettyPrinterProg` |
| `PrettyPrinterProg$@temp____rename_pp_bool_code____` | `PrettyPrinterProg.temp_rename_pp_bool_code` | `CakeML.Basis.PrettyPrinterProg` |
| `PrettyPrinterProg$@temp____rename_pp_app_list_code____` | `PrettyPrinterProg.temp_rename_pp_app_list_code` | `CakeML.Basis.PrettyPrinterProg` |
| `PrettyPrinterProg$@temp____pp_word8array_code____` | `PrettyPrinterProg.temp_pp_word8array_code` | `CakeML.Basis.PrettyPrinterProg` |
| `PrettyPrinterProg$@temp____pp_word8_code____` | `PrettyPrinterProg.temp_pp_word8_code` | `CakeML.Basis.PrettyPrinterProg` |
| `PrettyPrinterProg$@temp____pp_word64_code____` | `PrettyPrinterProg.temp_pp_word64_code` | `CakeML.Basis.PrettyPrinterProg` |
| `PrettyPrinterProg$@temp____pp_vector_code____` | `PrettyPrinterProg.temp_pp_vector_code` | `CakeML.Basis.PrettyPrinterProg` |
| `PrettyPrinterProg$@temp____pp_val_hidden_type_code____` | `PrettyPrinterProg.temp_pp_val_hidden_type_code` | `CakeML.Basis.PrettyPrinterProg` |
| `PrettyPrinterProg$@temp____pp_val_eq_code____` | `PrettyPrinterProg.temp_pp_val_eq_code` | `CakeML.Basis.PrettyPrinterProg` |
| `PrettyPrinterProg$@temp____pp_unprintable_code____` | `PrettyPrinterProg.temp_pp_unprintable_code` | `CakeML.Basis.PrettyPrinterProg` |
| `PrettyPrinterProg$@temp____pp_unit_code____` | `PrettyPrinterProg.temp_pp_unit_code` | `CakeML.Basis.PrettyPrinterProg` |
| `PrettyPrinterProg$@temp____pp_token_code____` | `PrettyPrinterProg.temp_pp_token_code` | `CakeML.Basis.PrettyPrinterProg` |
| `PrettyPrinterProg$@temp____pp_string_code____` | `PrettyPrinterProg.temp_pp_string_code` | `CakeML.Basis.PrettyPrinterProg` |
| `PrettyPrinterProg$@temp____pp_spaced_block_code____` | `PrettyPrinterProg.temp_pp_spaced_block_code` | `CakeML.Basis.PrettyPrinterProg` |
| `PrettyPrinterProg$@temp____pp_ref_code____` | `PrettyPrinterProg.temp_pp_ref_code` | `CakeML.Basis.PrettyPrinterProg` |
| `PrettyPrinterProg$@temp____pp_pp_data_code____` | `PrettyPrinterProg.temp_pp_pp_data_code` | `CakeML.Basis.PrettyPrinterProg` |
| `PrettyPrinterProg$@temp____pp_paren_tuple_code____` | `PrettyPrinterProg.temp_pp_paren_tuple_code` | `CakeML.Basis.PrettyPrinterProg` |
| `PrettyPrinterProg$@temp____pp_paren_contents_code____` | `PrettyPrinterProg.temp_pp_paren_contents_code` | `CakeML.Basis.PrettyPrinterProg` |
| `PrettyPrinterProg$@temp____pp_no_parens_code____` | `PrettyPrinterProg.temp_pp_no_parens_code` | `CakeML.Basis.PrettyPrinterProg` |
| `PrettyPrinterProg$@temp____pp_list_code____` | `PrettyPrinterProg.temp_pp_list_code` | `CakeML.Basis.PrettyPrinterProg` |
| `PrettyPrinterProg$@temp____pp_int_code____` | `PrettyPrinterProg.temp_pp_int_code` | `CakeML.Basis.PrettyPrinterProg` |
| `PrettyPrinterProg$@temp____pp_fun_code____` | `PrettyPrinterProg.temp_pp_fun_code` | `CakeML.Basis.PrettyPrinterProg` |
| `PrettyPrinterProg$@temp____pp_failure_message_code____` | `PrettyPrinterProg.temp_pp_failure_message_code` | `CakeML.Basis.PrettyPrinterProg` |
| `PrettyPrinterProg$@temp____pp_exn_code____` | `PrettyPrinterProg.temp_pp_exn_code` | `CakeML.Basis.PrettyPrinterProg` |
| `PrettyPrinterProg$@temp____pp_default_type_code____` | `PrettyPrinterProg.temp_pp_default_type_code` | `CakeML.Basis.PrettyPrinterProg` |
| `PrettyPrinterProg$@temp____pp_contents_code____` | `PrettyPrinterProg.temp_pp_contents_code` | `CakeML.Basis.PrettyPrinterProg` |
| `PrettyPrinterProg$@temp____pp_char_code____` | `PrettyPrinterProg.temp_pp_char_code` | `CakeML.Basis.PrettyPrinterProg` |
| `PrettyPrinterProg$@temp____pp_bool_code____` | `PrettyPrinterProg.temp_pp_bool_code` | `CakeML.Basis.PrettyPrinterProg` |
| `PrettyPrinterProg$@temp____pp_array_code____` | `PrettyPrinterProg.temp_pp_array_code` | `CakeML.Basis.PrettyPrinterProg` |
| `PrettyPrinterProg$@temp____pp_app_block_code____` | `PrettyPrinterProg.temp_pp_app_block_code` | `CakeML.Basis.PrettyPrinterProg` |
| `PrettyPrinterProg$@temp____app_list_wrap_code____` | `PrettyPrinterProg.temp_app_list_wrap_code` | `CakeML.Basis.PrettyPrinterProg` |
| `mlrat$RatPair` | `mlrat.rational.RatPair` | `CakeML.Basis.Pure.Mlrat` |
| `RatProg$@temp____tostring_code____` | `RatProg.temp_tostring_code` | `CakeML.Basis.RatProg` |
| `RatProg$@temp____rational_of_int_code____` | `RatProg.temp_rational_of_int_code` | `CakeML.Basis.RatProg` |
| `RatProg$@temp____rat_min_code____` | `RatProg.temp_rat_min_code` | `CakeML.Basis.RatProg` |
| `RatProg$@temp____rat_max_code____` | `RatProg.temp_rat_max_code` | `CakeML.Basis.RatProg` |
| `RatProg$@temp____rat_int_ceiling_code____` | `RatProg.temp_rat_int_ceiling_code` | `CakeML.Basis.RatProg` |
| `RatProg$@temp____rat_gre_code____` | `RatProg.temp_rat_gre_code` | `CakeML.Basis.RatProg` |
| `RatProg$@temp____rat_geq_code____` | `RatProg.temp_rat_geq_code` | `CakeML.Basis.RatProg` |
| `RatProg$@temp____rat_div_code____` | `RatProg.temp_rat_div_code` | `CakeML.Basis.RatProg` |
| `RatProg$@temp____rat_ainv_code____` | `RatProg.temp_rat_ainv_code` | `CakeML.Basis.RatProg` |
| `RatProg$@temp____pp_rat_code____` | `RatProg.temp_pp_rat_code` | `CakeML.Basis.RatProg` |
| `RatProg$@temp____pair_sub_code____` | `RatProg.temp_pair_sub_code` | `CakeML.Basis.RatProg` |
| `RatProg$@temp____pair_num_code____` | `RatProg.temp_pair_num_code` | `CakeML.Basis.RatProg` |
| `RatProg$@temp____pair_mul_code____` | `RatProg.temp_pair_mul_code` | `CakeML.Basis.RatProg` |
| `RatProg$@temp____pair_lt_code____` | `RatProg.temp_pair_lt_code` | `CakeML.Basis.RatProg` |
| `RatProg$@temp____pair_le_code____` | `RatProg.temp_pair_le_code` | `CakeML.Basis.RatProg` |
| `RatProg$@temp____pair_is_int_code____` | `RatProg.temp_pair_is_int_code` | `CakeML.Basis.RatProg` |
| `RatProg$@temp____pair_inv_code____` | `RatProg.temp_pair_inv_code` | `CakeML.Basis.RatProg` |
| `RatProg$@temp____pair_floor_code____` | `RatProg.temp_pair_floor_code` | `CakeML.Basis.RatProg` |
| `RatProg$@temp____pair_denom_code____` | `RatProg.temp_pair_denom_code` | `CakeML.Basis.RatProg` |
| `RatProg$@temp____pair_compare_code____` | `RatProg.temp_pair_compare_code` | `CakeML.Basis.RatProg` |
| `RatProg$@temp____pair_add_code____` | `RatProg.temp_pair_add_code` | `CakeML.Basis.RatProg` |
| `RatProg$@temp____div_gcd_code____` | `RatProg.temp_div_gcd_code` | `CakeML.Basis.RatProg` |
| `CharProg$@temp____some_chars_vector_code____` | `CharProg.temp_some_chars_vector_code` | `CakeML.Basis.CharProg` |
| `CharProg$@temp____some_char_code____` | `CharProg.temp_some_char_code` | `CakeML.Basis.CharProg` |
| `CharProg$@temp____isupper_code____` | `CharProg.temp_isupper_code` | `CakeML.Basis.CharProg` |
| `CharProg$@temp____isspace_code____` | `CharProg.temp_isspace_code` | `CakeML.Basis.CharProg` |
| `CharProg$@temp____islower_code____` | `CharProg.temp_islower_code` | `CakeML.Basis.CharProg` |
| `CharProg$@temp____isdigit_code____` | `CharProg.temp_isdigit_code` | `CakeML.Basis.CharProg` |
| `CharProg$@temp____isalphanum_code____` | `CharProg.temp_isalphanum_code` | `CakeML.Basis.CharProg` |
| `CharProg$@temp____isalpha_code____` | `CharProg.temp_isalpha_code` | `CakeML.Basis.CharProg` |
| `CharProg$@temp____contains_code____` | `CharProg.temp_contains_code` | `CakeML.Basis.CharProg` |
| `CharProg$@temp____char_ord_code____` | `CharProg.temp_char_ord_code` | `CakeML.Basis.CharProg` |
| `CharProg$@temp____char_lt_code____` | `CharProg.temp_char_lt_code` | `CakeML.Basis.CharProg` |
| `CharProg$@temp____char_le_code____` | `CharProg.temp_char_le_code` | `CakeML.Basis.CharProg` |
| `CharProg$@temp____char_gt_code____` | `CharProg.temp_char_gt_code` | `CakeML.Basis.CharProg` |
| `CharProg$@temp____char_ge_code____` | `CharProg.temp_char_ge_code` | `CakeML.Basis.CharProg` |
| `CharProg$@temp____char_frombyte_code____` | `CharProg.temp_char_frombyte_code` | `CakeML.Basis.CharProg` |
| `CharProg$@temp____char_eq_code____` | `CharProg.temp_char_eq_code` | `CakeML.Basis.CharProg` |
| `CharProg$@temp____char_chr_code____` | `CharProg.temp_char_chr_code` | `CakeML.Basis.CharProg` |
| `Word64Prog$@temp____word_1comp_code____` | `Word64Prog.temp_word_1comp_code` | `CakeML.Basis.Word64Prog` |
| `Word64Prog$@temp____word64_xorb_code____` | `Word64Prog.temp_word64_xorb_code` | `CakeML.Basis.Word64Prog` |
| `Word64Prog$@temp____word64_tointsigned_code____` | `Word64Prog.temp_word64_tointsigned_code` | `CakeML.Basis.Word64Prog` |
| `Word64Prog$@temp____word64_toint_code____` | `Word64Prog.temp_word64_toint_code` | `CakeML.Basis.Word64Prog` |
| `Word64Prog$@temp____word64_ror_code____` | `Word64Prog.temp_word64_ror_code` | `CakeML.Basis.Word64Prog` |
| `Word64Prog$@temp____word64_plus_code____` | `Word64Prog.temp_word64_plus_code` | `CakeML.Basis.Word64Prog` |
| `Word64Prog$@temp____word64_orb_code____` | `Word64Prog.temp_word64_orb_code` | `CakeML.Basis.Word64Prog` |
| `Word64Prog$@temp____word64_minus_code____` | `Word64Prog.temp_word64_minus_code` | `CakeML.Basis.Word64Prog` |
| `Word64Prog$@temp____word64_lt_code____` | `Word64Prog.temp_word64_lt_code` | `CakeML.Basis.Word64Prog` |
| `Word64Prog$@temp____word64_lsr_code____` | `Word64Prog.temp_word64_lsr_code` | `CakeML.Basis.Word64Prog` |
| `Word64Prog$@temp____word64_lsl_code____` | `Word64Prog.temp_word64_lsl_code` | `CakeML.Basis.Word64Prog` |
| `Word64Prog$@temp____word64_le_code____` | `Word64Prog.temp_word64_le_code` | `CakeML.Basis.Word64Prog` |
| `Word64Prog$@temp____word64_gt_code____` | `Word64Prog.temp_word64_gt_code` | `CakeML.Basis.Word64Prog` |
| `Word64Prog$@temp____word64_ge_code____` | `Word64Prog.temp_word64_ge_code` | `CakeML.Basis.Word64Prog` |
| `Word64Prog$@temp____word64_fromint_code____` | `Word64Prog.temp_word64_fromint_code` | `CakeML.Basis.Word64Prog` |
| `Word64Prog$@temp____word64_eq_code____` | `Word64Prog.temp_word64_eq_code` | `CakeML.Basis.Word64Prog` |
| `Word64Prog$@temp____word64_asr_code____` | `Word64Prog.temp_word64_asr_code` | `CakeML.Basis.Word64Prog` |
| `Word64Prog$@temp____word64_andb_code____` | `Word64Prog.temp_word64_andb_code` | `CakeML.Basis.Word64Prog` |
| `Word64Prog$@temp____concat_all_code____` | `Word64Prog.temp_concat_all_code` | `CakeML.Basis.Word64Prog` |
| `Word8Prog$@temp____word_1comp_code____` | `Word8Prog.temp_word_1comp_code` | `CakeML.Basis.Word8Prog` |
| `Word8Prog$@temp____word8_xorb_code____` | `Word8Prog.temp_word8_xorb_code` | `CakeML.Basis.Word8Prog` |
| `Word8Prog$@temp____word8_tointsigned_code____` | `Word8Prog.temp_word8_tointsigned_code` | `CakeML.Basis.Word8Prog` |
| `Word8Prog$@temp____word8_toint_code____` | `Word8Prog.temp_word8_toint_code` | `CakeML.Basis.Word8Prog` |
| `Word8Prog$@temp____word8_ror_code____` | `Word8Prog.temp_word8_ror_code` | `CakeML.Basis.Word8Prog` |
| `Word8Prog$@temp____word8_plus_code____` | `Word8Prog.temp_word8_plus_code` | `CakeML.Basis.Word8Prog` |
| `Word8Prog$@temp____word8_orb_code____` | `Word8Prog.temp_word8_orb_code` | `CakeML.Basis.Word8Prog` |
| `Word8Prog$@temp____word8_minus_code____` | `Word8Prog.temp_word8_minus_code` | `CakeML.Basis.Word8Prog` |
| `Word8Prog$@temp____word8_lt_code____` | `Word8Prog.temp_word8_lt_code` | `CakeML.Basis.Word8Prog` |
| `Word8Prog$@temp____word8_lsr_code____` | `Word8Prog.temp_word8_lsr_code` | `CakeML.Basis.Word8Prog` |
| `Word8Prog$@temp____word8_lsl_code____` | `Word8Prog.temp_word8_lsl_code` | `CakeML.Basis.Word8Prog` |
| `Word8Prog$@temp____word8_le_code____` | `Word8Prog.temp_word8_le_code` | `CakeML.Basis.Word8Prog` |
| `Word8Prog$@temp____word8_gt_code____` | `Word8Prog.temp_word8_gt_code` | `CakeML.Basis.Word8Prog` |
| `Word8Prog$@temp____word8_ge_code____` | `Word8Prog.temp_word8_ge_code` | `CakeML.Basis.Word8Prog` |
| `Word8Prog$@temp____word8_fromint_code____` | `Word8Prog.temp_word8_fromint_code` | `CakeML.Basis.Word8Prog` |
| `Word8Prog$@temp____word8_fromchar_code____` | `Word8Prog.temp_word8_fromchar_code` | `CakeML.Basis.Word8Prog` |
| `Word8Prog$@temp____word8_eq_code____` | `Word8Prog.temp_word8_eq_code` | `CakeML.Basis.Word8Prog` |
| `Word8Prog$@temp____word8_asr_code____` | `Word8Prog.temp_word8_asr_code` | `CakeML.Basis.Word8Prog` |
| `Word8Prog$@temp____word8_andb_code____` | `Word8Prog.temp_word8_andb_code` | `CakeML.Basis.Word8Prog` |
| `MapProg$@temp____unionwithkey_code____` | `MapProg.temp_unionwithkey_code` | `CakeML.Basis.MapProg` |
| `MapProg$@temp____unionwith_code____` | `MapProg.temp_unionwith_code` | `CakeML.Basis.MapProg` |
| `MapProg$@temp____union_code____` | `MapProg.temp_union_code` | `CakeML.Basis.MapProg` |
| `MapProg$@temp____union_1_code____` | `MapProg.temp_union_1_code` | `CakeML.Basis.MapProg` |
| `MapProg$@temp____trim_code____` | `MapProg.temp_trim_code` | `CakeML.Basis.MapProg` |
| `MapProg$@temp____toasclist_code____` | `MapProg.temp_toasclist_code` | `CakeML.Basis.MapProg` |
| `MapProg$@temp____size_1_code____` | `MapProg.temp_size_1_code` | `CakeML.Basis.MapProg` |
| `MapProg$@temp____singleton_code____` | `MapProg.temp_singleton_code` | `CakeML.Basis.MapProg` |
| `MapProg$@temp____singleton_1_code____` | `MapProg.temp_singleton_1_code` | `CakeML.Basis.MapProg` |
| `MapProg$@temp____ratio_code____` | `MapProg.temp_ratio_code` | `CakeML.Basis.MapProg` |
| `MapProg$@temp____null_1_code____` | `MapProg.temp_null_1_code` | `CakeML.Basis.MapProg` |
| `MapProg$@temp____member_1_code____` | `MapProg.temp_member_1_code` | `CakeML.Basis.MapProg` |
| `MapProg$@temp____mapwithkey_code____` | `MapProg.temp_mapwithkey_code` | `CakeML.Basis.MapProg` |
| `MapProg$@temp____map_1_code____` | `MapProg.temp_map_1_code` | `CakeML.Basis.MapProg` |
| `MapProg$@temp____lookup_1_code____` | `MapProg.temp_lookup_1_code` | `CakeML.Basis.MapProg` |
| `MapProg$@temp____issubmapofby_code____` | `MapProg.temp_issubmapofby_code` | `CakeML.Basis.MapProg` |
| `MapProg$@temp____issubmapof_code____` | `MapProg.temp_issubmapof_code` | `CakeML.Basis.MapProg` |
| `MapProg$@temp____issubmapby_code____` | `MapProg.temp_issubmapby_code` | `CakeML.Basis.MapProg` |
| `MapProg$@temp____issubmap_code____` | `MapProg.temp_issubmap_code` | `CakeML.Basis.MapProg` |
| `MapProg$@temp____insert_1_code____` | `MapProg.temp_insert_1_code` | `CakeML.Basis.MapProg` |
| `MapProg$@temp____glue_code____` | `MapProg.temp_glue_code` | `CakeML.Basis.MapProg` |
| `MapProg$@temp____fromlist_code____` | `MapProg.temp_fromlist_code` | `CakeML.Basis.MapProg` |
| `MapProg$@temp____foldrwithkey_code____` | `MapProg.temp_foldrwithkey_code` | `CakeML.Basis.MapProg` |
| `MapProg$@temp____filterwithkey_code____` | `MapProg.temp_filterwithkey_code` | `CakeML.Basis.MapProg` |
| `MapProg$@temp____filterlt_code____` | `MapProg.temp_filterlt_code` | `CakeML.Basis.MapProg` |
| `MapProg$@temp____filtergt_code____` | `MapProg.temp_filtergt_code` | `CakeML.Basis.MapProg` |
| `MapProg$@temp____filter_1_code____` | `MapProg.temp_filter_1_code` | `CakeML.Basis.MapProg` |
| `MapProg$@temp____exists_1_code____` | `MapProg.temp_exists_1_code` | `CakeML.Basis.MapProg` |
| `MapProg$@temp____empty_code____` | `MapProg.temp_empty_code` | `CakeML.Basis.MapProg` |
| `MapProg$@temp____empty_1_code____` | `MapProg.temp_empty_1_code` | `CakeML.Basis.MapProg` |
| `MapProg$@temp____diff_code____` | `MapProg.temp_diff_code` | `CakeML.Basis.MapProg` |
| `MapProg$@temp____delta_code____` | `MapProg.temp_delta_code` | `CakeML.Basis.MapProg` |
| `MapProg$@temp____delete_1_code____` | `MapProg.temp_delete_1_code` | `CakeML.Basis.MapProg` |
| `MapProg$@temp____compare_1_code____` | `MapProg.temp_compare_1_code` | `CakeML.Basis.MapProg` |
| `MapProg$@temp____bin_code____` | `MapProg.temp_bin_code` | `CakeML.Basis.MapProg` |
| `MapProg$@temp____balancer_code____` | `MapProg.temp_balancer_code` | `CakeML.Basis.MapProg` |
| `MapProg$@temp____balancel_code____` | `MapProg.temp_balancel_code` | `CakeML.Basis.MapProg` |
| `MapProg$@temp____all_1_code____` | `MapProg.temp_all_1_code` | `CakeML.Basis.MapProg` |
| `mlset$Set` | `mlset.mlset.Set` | `CakeML.Basis.Pure.Mlset` |
| `SetProg$@temp____union_1_code____` | `SetProg.temp_union_1_code` | `CakeML.Basis.SetProg` |
| `SetProg$@temp____trim_code____` | `SetProg.temp_trim_code` | `CakeML.Basis.SetProg` |
| `SetProg$@temp____translate_1_code____` | `SetProg.temp_translate_1_code` | `CakeML.Basis.SetProg` |
| `SetProg$@temp____tolist_code____` | `SetProg.temp_tolist_code` | `CakeML.Basis.SetProg` |
| `SetProg$@temp____toasclist_code____` | `SetProg.temp_toasclist_code` | `CakeML.Basis.SetProg` |
| `SetProg$@temp____size_1_code____` | `SetProg.temp_size_1_code` | `CakeML.Basis.SetProg` |
| `SetProg$@temp____singleton_1_code____` | `SetProg.temp_singleton_1_code` | `CakeML.Basis.SetProg` |
| `SetProg$@temp____ratio_code____` | `SetProg.temp_ratio_code` | `CakeML.Basis.SetProg` |
| `SetProg$@temp____null_1_code____` | `SetProg.temp_null_1_code` | `CakeML.Basis.SetProg` |
| `SetProg$@temp____member_1_code____` | `SetProg.temp_member_1_code` | `CakeML.Basis.SetProg` |
| `SetProg$@temp____map_1_code____` | `SetProg.temp_map_1_code` | `CakeML.Basis.SetProg` |
| `SetProg$@temp____issubset_code____` | `SetProg.temp_issubset_code` | `CakeML.Basis.SetProg` |
| `SetProg$@temp____issubmapofby_code____` | `SetProg.temp_issubmapofby_code` | `CakeML.Basis.SetProg` |
| `SetProg$@temp____issubmapof_code____` | `SetProg.temp_issubmapof_code` | `CakeML.Basis.SetProg` |
| `SetProg$@temp____insert_1_code____` | `SetProg.temp_insert_1_code` | `CakeML.Basis.SetProg` |
| `SetProg$@temp____glue_code____` | `SetProg.temp_glue_code` | `CakeML.Basis.SetProg` |
| `SetProg$@temp____fromlist_code____` | `SetProg.temp_fromlist_code` | `CakeML.Basis.SetProg` |
| `SetProg$@temp____fold_code____` | `SetProg.temp_fold_code` | `CakeML.Basis.SetProg` |
| `SetProg$@temp____filterlt_code____` | `SetProg.temp_filterlt_code` | `CakeML.Basis.SetProg` |
| `SetProg$@temp____filtergt_code____` | `SetProg.temp_filtergt_code` | `CakeML.Basis.SetProg` |
| `SetProg$@temp____filter_1_code____` | `SetProg.temp_filter_1_code` | `CakeML.Basis.SetProg` |
| `SetProg$@temp____exists_1_code____` | `SetProg.temp_exists_1_code` | `CakeML.Basis.SetProg` |
| `SetProg$@temp____empty_1_code____` | `SetProg.temp_empty_1_code` | `CakeML.Basis.SetProg` |
| `SetProg$@temp____delta_code____` | `SetProg.temp_delta_code` | `CakeML.Basis.SetProg` |
| `SetProg$@temp____delete_1_code____` | `SetProg.temp_delete_1_code` | `CakeML.Basis.SetProg` |
| `SetProg$@temp____compare_1_code____` | `SetProg.temp_compare_1_code` | `CakeML.Basis.SetProg` |
| `SetProg$@temp____bin_code____` | `SetProg.temp_bin_code` | `CakeML.Basis.SetProg` |
| `SetProg$@temp____balancer_code____` | `SetProg.temp_balancer_code` | `CakeML.Basis.SetProg` |
| `SetProg$@temp____balancel_code____` | `SetProg.temp_balancel_code` | `CakeML.Basis.SetProg` |
| `SetProg$@temp____all_1_code____` | `SetProg.temp_all_1_code` | `CakeML.Basis.SetProg` |
| `clFFI$ffi_get_arg_length` | `clFFI.ffi_get_arg_length_thm` | `CakeML.Basis.ClFFI` |
| `DoubleProg$@temp____twicemaxulp_code____` | `DoubleProg.temp_twicemaxulp_code` | `CakeML.Basis.DoubleProg` |
| `DoubleProg$@temp____significand_code____` | `DoubleProg.temp_significand_code` | `CakeML.Basis.DoubleProg` |
| `DoubleProg$@temp____sign_code____` | `DoubleProg.temp_sign_code` | `CakeML.Basis.DoubleProg` |
| `DoubleProg$@temp____preparestring_code____` | `DoubleProg.temp_preparestring_code` | `CakeML.Basis.DoubleProg` |
| `DoubleProg$@temp____poszero64_code____` | `DoubleProg.temp_poszero64_code` | `CakeML.Basis.DoubleProg` |
| `DoubleProg$@temp____posmin64_code____` | `DoubleProg.temp_posmin64_code` | `CakeML.Basis.DoubleProg` |
| `DoubleProg$@temp____posinf64_code____` | `DoubleProg.temp_posinf64_code` | `CakeML.Basis.DoubleProg` |
| `DoubleProg$@temp____neginf64_code____` | `DoubleProg.temp_neginf64_code` | `CakeML.Basis.DoubleProg` |
| `DoubleProg$@temp____maxulp_code____` | `DoubleProg.temp_maxulp_code` | `CakeML.Basis.DoubleProg` |
| `DoubleProg$@temp____is_0_byte_code____` | `DoubleProg.temp_is_0_byte_code` | `CakeML.Basis.DoubleProg` |
| `DoubleProg$@temp____fnext_lo_code____` | `DoubleProg.temp_fnext_lo_code` | `CakeML.Basis.DoubleProg` |
| `DoubleProg$@temp____fnext_hi_code____` | `DoubleProg.temp_fnext_hi_code` | `CakeML.Basis.DoubleProg` |
| `DoubleProg$@temp____flt_max_code____` | `DoubleProg.temp_flt_max_code` | `CakeML.Basis.DoubleProg` |
| `DoubleProg$@temp____float_is_zero_code____` | `DoubleProg.temp_float_is_zero_code` | `CakeML.Basis.DoubleProg` |
| `DoubleProg$@temp____float_is_finite_code____` | `DoubleProg.temp_float_is_finite_code` | `CakeML.Basis.DoubleProg` |
| `DoubleProg$@temp____ffloat_ulp_code____` | `DoubleProg.temp_ffloat_ulp_code` | `CakeML.Basis.DoubleProg` |
| `DoubleProg$@temp____exponent_code____` | `DoubleProg.temp_exponent_code` | `CakeML.Basis.DoubleProg` |
| `DoubleProg$@temp____double_uminus_code____` | `DoubleProg.temp_double_uminus_code` | `CakeML.Basis.DoubleProg` |
| `DoubleProg$@temp____double_times_code____` | `DoubleProg.temp_double_times_code` | `CakeML.Basis.DoubleProg` |
| `DoubleProg$@temp____double_sqrt_code____` | `DoubleProg.temp_double_sqrt_code` | `CakeML.Basis.DoubleProg` |
| `DoubleProg$@temp____double_plus_code____` | `DoubleProg.temp_double_plus_code` | `CakeML.Basis.DoubleProg` |
| `DoubleProg$@temp____double_minus_code____` | `DoubleProg.temp_double_minus_code` | `CakeML.Basis.DoubleProg` |
| `DoubleProg$@temp____double_lt_code____` | `DoubleProg.temp_double_lt_code` | `CakeML.Basis.DoubleProg` |
| `DoubleProg$@temp____double_le_code____` | `DoubleProg.temp_double_le_code` | `CakeML.Basis.DoubleProg` |
| `DoubleProg$@temp____double_gt_code____` | `DoubleProg.temp_double_gt_code` | `CakeML.Basis.DoubleProg` |
| `DoubleProg$@temp____double_ge_code____` | `DoubleProg.temp_double_ge_code` | `CakeML.Basis.DoubleProg` |
| `DoubleProg$@temp____double_eq_code____` | `DoubleProg.temp_double_eq_code` | `CakeML.Basis.DoubleProg` |
| `DoubleProg$@temp____double_div_code____` | `DoubleProg.temp_double_div_code` | `CakeML.Basis.DoubleProg` |
| `DoubleProg$@temp____double_abs_code____` | `DoubleProg.temp_double_abs_code` | `CakeML.Basis.DoubleProg` |
| `DoubleProg$@temp____construct_code____` | `DoubleProg.temp_construct_code` | `CakeML.Basis.DoubleProg` |
| `DoubleProg$@temp____byte_7_code____` | `DoubleProg.temp_byte_7_code` | `CakeML.Basis.DoubleProg` |
| `DoubleProg$@temp____byte_6_code____` | `DoubleProg.temp_byte_6_code` | `CakeML.Basis.DoubleProg` |
| `DoubleProg$@temp____byte_5_code____` | `DoubleProg.temp_byte_5_code` | `CakeML.Basis.DoubleProg` |
| `DoubleProg$@temp____byte_4_code____` | `DoubleProg.temp_byte_4_code` | `CakeML.Basis.DoubleProg` |
| `DoubleProg$@temp____byte_3_code____` | `DoubleProg.temp_byte_3_code` | `CakeML.Basis.DoubleProg` |
| `DoubleProg$@temp____byte_2_code____` | `DoubleProg.temp_byte_2_code` | `CakeML.Basis.DoubleProg` |
| `DoubleProg$@temp____byte_1_code____` | `DoubleProg.temp_byte_1_code` | `CakeML.Basis.DoubleProg` |
| `DoubleProg$@temp____byte_0_code____` | `DoubleProg.temp_byte_0_code` | `CakeML.Basis.DoubleProg` |
| `DoubleFFI$recordtype.doubleFuns.seldef.toString_fupd` | `DoubleFFI.doubleFuns.toString_fupd` | `CakeML.Basis.DoubleFFI` |
| `DoubleFFI$recordtype.doubleFuns.seldef.toString` | `DoubleFFI.doubleFuns.toString` | `CakeML.Basis.DoubleFFI` |
| `DoubleFFI$recordtype.doubleFuns.seldef.toInt_fupd` | `DoubleFFI.doubleFuns.toInt_fupd` | `CakeML.Basis.DoubleFFI` |
| `DoubleFFI$recordtype.doubleFuns.seldef.toInt` | `DoubleFFI.doubleFuns.toInt` | `CakeML.Basis.DoubleFFI` |
| `DoubleFFI$recordtype.doubleFuns.seldef.power_fupd` | `DoubleFFI.doubleFuns.power_fupd` | `CakeML.Basis.DoubleFFI` |
| `DoubleFFI$recordtype.doubleFuns.seldef.power` | `DoubleFFI.doubleFuns.power` | `CakeML.Basis.DoubleFFI` |
| `DoubleFFI$recordtype.doubleFuns.seldef.ln_fupd` | `DoubleFFI.doubleFuns.ln_fupd` | `CakeML.Basis.DoubleFFI` |
| `DoubleFFI$recordtype.doubleFuns.seldef.ln` | `DoubleFFI.doubleFuns.ln` | `CakeML.Basis.DoubleFFI` |
| `DoubleFFI$recordtype.doubleFuns.seldef.fromString_fupd` | `DoubleFFI.doubleFuns.fromString_fupd` | `CakeML.Basis.DoubleFFI` |
| `DoubleFFI$recordtype.doubleFuns.seldef.fromString` | `DoubleFFI.doubleFuns.fromString` | `CakeML.Basis.DoubleFFI` |
| `DoubleFFI$recordtype.doubleFuns.seldef.fromInt_fupd` | `DoubleFFI.doubleFuns.fromInt_fupd` | `CakeML.Basis.DoubleFFI` |
| `DoubleFFI$recordtype.doubleFuns.seldef.fromInt` | `DoubleFFI.doubleFuns.fromInt` | `CakeML.Basis.DoubleFFI` |
| `DoubleFFI$recordtype.doubleFuns.seldef.floor_fupd` | `DoubleFFI.doubleFuns.floor_fupd` | `CakeML.Basis.DoubleFFI` |
| `DoubleFFI$recordtype.doubleFuns.seldef.floor` | `DoubleFFI.doubleFuns.floor` | `CakeML.Basis.DoubleFFI` |
| `DoubleFFI$recordtype.doubleFuns.seldef.exp_fupd` | `DoubleFFI.doubleFuns.exp_fupd` | `CakeML.Basis.DoubleFFI` |
| `DoubleFFI$recordtype.doubleFuns.seldef.exp` | `DoubleFFI.doubleFuns.exp` | `CakeML.Basis.DoubleFFI` |
| `DoubleFFI$recordtype.doubleFuns` | `DoubleFFI.doubleFuns.mk` | `CakeML.Basis.DoubleFFI` |
| `mlmap$map` | `mlmap.mapValues` | `CakeML.Basis.Pure.Mlmap` |
| `mlmap$Map` | `mlmap.map.Map` | `CakeML.Basis.Pure.Mlmap` |
| `array_global_stateProg$recordtype.state_references.seldef.ref2_fupd` | `array_global_stateProg.state_references.ref2_fupd` | `CakeML.Translator.Monadic.Examples.ArrayGlobalStateProg` |
| `array_global_stateProg$recordtype.state_references.seldef.ref2` | `array_global_stateProg.state_references.ref2` | `CakeML.Translator.Monadic.Examples.ArrayGlobalStateProg` |
| `array_global_stateProg$recordtype.state_references.seldef.ref1_fupd` | `array_global_stateProg.state_references.ref1_fupd` | `CakeML.Translator.Monadic.Examples.ArrayGlobalStateProg` |
| `array_global_stateProg$recordtype.state_references.seldef.ref1` | `array_global_stateProg.state_references.ref1` | `CakeML.Translator.Monadic.Examples.ArrayGlobalStateProg` |
| `array_global_stateProg$recordtype.state_references.seldef.rbits_fupd` | `array_global_stateProg.state_references.rbits_fupd` | `CakeML.Translator.Monadic.Examples.ArrayGlobalStateProg` |
| `array_global_stateProg$recordtype.state_references.seldef.rbits` | `array_global_stateProg.state_references.rbits` | `CakeML.Translator.Monadic.Examples.ArrayGlobalStateProg` |
| `array_global_stateProg$recordtype.state_references.seldef.rbarray_fupd` | `array_global_stateProg.state_references.rbarray_fupd` | `CakeML.Translator.Monadic.Examples.ArrayGlobalStateProg` |
| `array_global_stateProg$recordtype.state_references.seldef.rbarray` | `array_global_stateProg.state_references.rbarray` | `CakeML.Translator.Monadic.Examples.ArrayGlobalStateProg` |
| `array_global_stateProg$recordtype.state_references.seldef.rarray2_fupd` | `array_global_stateProg.state_references.rarray2_fupd` | `CakeML.Translator.Monadic.Examples.ArrayGlobalStateProg` |
| `array_global_stateProg$recordtype.state_references.seldef.rarray2` | `array_global_stateProg.state_references.rarray2` | `CakeML.Translator.Monadic.Examples.ArrayGlobalStateProg` |
| `array_global_stateProg$recordtype.state_references.seldef.rarray1_fupd` | `array_global_stateProg.state_references.rarray1_fupd` | `CakeML.Translator.Monadic.Examples.ArrayGlobalStateProg` |
| `array_global_stateProg$recordtype.state_references.seldef.rarray1` | `array_global_stateProg.state_references.rarray1` | `CakeML.Translator.Monadic.Examples.ArrayGlobalStateProg` |
| `array_global_stateProg$recordtype.state_references.seldef.fbits_fupd` | `array_global_stateProg.state_references.fbits_fupd` | `CakeML.Translator.Monadic.Examples.ArrayGlobalStateProg` |
| `array_global_stateProg$recordtype.state_references.seldef.fbits` | `array_global_stateProg.state_references.fbits` | `CakeML.Translator.Monadic.Examples.ArrayGlobalStateProg` |
| `array_global_stateProg$recordtype.state_references.seldef.fbarray_fupd` | `array_global_stateProg.state_references.fbarray_fupd` | `CakeML.Translator.Monadic.Examples.ArrayGlobalStateProg` |
| `array_global_stateProg$recordtype.state_references.seldef.fbarray` | `array_global_stateProg.state_references.fbarray` | `CakeML.Translator.Monadic.Examples.ArrayGlobalStateProg` |
| `array_global_stateProg$recordtype.state_references.seldef.farray2_fupd` | `array_global_stateProg.state_references.farray2_fupd` | `CakeML.Translator.Monadic.Examples.ArrayGlobalStateProg` |
| `array_global_stateProg$recordtype.state_references.seldef.farray2` | `array_global_stateProg.state_references.farray2` | `CakeML.Translator.Monadic.Examples.ArrayGlobalStateProg` |
| `array_global_stateProg$recordtype.state_references.seldef.farray1_fupd` | `array_global_stateProg.state_references.farray1_fupd` | `CakeML.Translator.Monadic.Examples.ArrayGlobalStateProg` |
| `array_global_stateProg$recordtype.state_references.seldef.farray1` | `array_global_stateProg.state_references.farray1` | `CakeML.Translator.Monadic.Examples.ArrayGlobalStateProg` |
| `array_global_stateProg$recordtype.state_references` | `array_global_stateProg.state_references.mk` | `CakeML.Translator.Monadic.Examples.ArrayGlobalStateProg` |
| `array_global_stateProg$Subscript` | `array_global_stateProg.state_exn.Subscript` | `CakeML.Translator.Monadic.Examples.ArrayGlobalStateProg` |
| `array_global_stateProg$Fail` | `array_global_stateProg.state_exn.Fail` | `CakeML.Translator.Monadic.Examples.ArrayGlobalStateProg` |
| `array_global_stateProg$@temp____test9_code____` | `array_global_stateProg.temp_test9_code` | `CakeML.Translator.Monadic.Examples.ArrayGlobalStateProg` |
| `array_global_stateProg$@temp____test8_code____` | `array_global_stateProg.temp_test8_code` | `CakeML.Translator.Monadic.Examples.ArrayGlobalStateProg` |
| `array_global_stateProg$@temp____test7_code____` | `array_global_stateProg.temp_test7_code` | `CakeML.Translator.Monadic.Examples.ArrayGlobalStateProg` |
| `array_global_stateProg$@temp____test6_code____` | `array_global_stateProg.temp_test6_code` | `CakeML.Translator.Monadic.Examples.ArrayGlobalStateProg` |
| `array_global_stateProg$@temp____test5_code____` | `array_global_stateProg.temp_test5_code` | `CakeML.Translator.Monadic.Examples.ArrayGlobalStateProg` |
| `array_global_stateProg$@temp____test4_code____` | `array_global_stateProg.temp_test4_code` | `CakeML.Translator.Monadic.Examples.ArrayGlobalStateProg` |
| `array_global_stateProg$@temp____test3_code____` | `array_global_stateProg.temp_test3_code` | `CakeML.Translator.Monadic.Examples.ArrayGlobalStateProg` |
| `array_global_stateProg$@temp____test2_code____` | `array_global_stateProg.temp_test2_code` | `CakeML.Translator.Monadic.Examples.ArrayGlobalStateProg` |
| `array_global_stateProg$@temp____test1_code____` | `array_global_stateProg.temp_test1_code` | `CakeML.Translator.Monadic.Examples.ArrayGlobalStateProg` |
| `array_global_stateProg$@temp____test10_code____` | `array_global_stateProg.temp_test10_code` | `CakeML.Translator.Monadic.Examples.ArrayGlobalStateProg` |
| `array_global_stateProg$@temp____ref_init_ref2_code____` | `array_global_stateProg.temp_ref_init_ref2_code` | `CakeML.Translator.Monadic.Examples.ArrayGlobalStateProg` |
| `array_global_stateProg$@temp____ref_init_ref1_code____` | `array_global_stateProg.temp_ref_init_ref1_code` | `CakeML.Translator.Monadic.Examples.ArrayGlobalStateProg` |
| `array_global_stateProg$@temp____farray_init_fbits_code____` | `array_global_stateProg.temp_farray_init_fbits_code` | `CakeML.Translator.Monadic.Examples.ArrayGlobalStateProg` |
| `array_global_stateProg$@temp____farray_init_fbarray_code____` | `array_global_stateProg.temp_farray_init_fbarray_code` | `CakeML.Translator.Monadic.Examples.ArrayGlobalStateProg` |
| `array_global_stateProg$@temp____farray_init_farray2_code____` | `array_global_stateProg.temp_farray_init_farray2_code` | `CakeML.Translator.Monadic.Examples.ArrayGlobalStateProg` |
| `array_global_stateProg$@temp____farray_init_farray1_code____` | `array_global_stateProg.temp_farray_init_farray1_code` | `CakeML.Translator.Monadic.Examples.ArrayGlobalStateProg` |
| `array_local_stateProg$recordtype.state_refs.seldef.ref2_fupd` | `array_local_stateProg.state_refs.ref2_fupd` | `CakeML.Translator.Monadic.Examples.ArrayLocalStateProg` |
| `array_local_stateProg$recordtype.state_refs.seldef.ref2` | `array_local_stateProg.state_refs.ref2` | `CakeML.Translator.Monadic.Examples.ArrayLocalStateProg` |
| `array_local_stateProg$recordtype.state_refs.seldef.ref1_fupd` | `array_local_stateProg.state_refs.ref1_fupd` | `CakeML.Translator.Monadic.Examples.ArrayLocalStateProg` |
| `array_local_stateProg$recordtype.state_refs.seldef.ref1` | `array_local_stateProg.state_refs.ref1` | `CakeML.Translator.Monadic.Examples.ArrayLocalStateProg` |
| `array_local_stateProg$recordtype.state_refs.seldef.rbits_fupd` | `array_local_stateProg.state_refs.rbits_fupd` | `CakeML.Translator.Monadic.Examples.ArrayLocalStateProg` |
| `array_local_stateProg$recordtype.state_refs.seldef.rbits` | `array_local_stateProg.state_refs.rbits` | `CakeML.Translator.Monadic.Examples.ArrayLocalStateProg` |
| `array_local_stateProg$recordtype.state_refs.seldef.rbarray_fupd` | `array_local_stateProg.state_refs.rbarray_fupd` | `CakeML.Translator.Monadic.Examples.ArrayLocalStateProg` |
| `array_local_stateProg$recordtype.state_refs.seldef.rbarray` | `array_local_stateProg.state_refs.rbarray` | `CakeML.Translator.Monadic.Examples.ArrayLocalStateProg` |
| `array_local_stateProg$recordtype.state_refs.seldef.rarray2_fupd` | `array_local_stateProg.state_refs.rarray2_fupd` | `CakeML.Translator.Monadic.Examples.ArrayLocalStateProg` |
| `array_local_stateProg$recordtype.state_refs.seldef.rarray2` | `array_local_stateProg.state_refs.rarray2` | `CakeML.Translator.Monadic.Examples.ArrayLocalStateProg` |
| `array_local_stateProg$recordtype.state_refs.seldef.rarray1_fupd` | `array_local_stateProg.state_refs.rarray1_fupd` | `CakeML.Translator.Monadic.Examples.ArrayLocalStateProg` |
| `array_local_stateProg$recordtype.state_refs.seldef.rarray1` | `array_local_stateProg.state_refs.rarray1` | `CakeML.Translator.Monadic.Examples.ArrayLocalStateProg` |
| `array_local_stateProg$recordtype.state_refs.seldef.fbits_fupd` | `array_local_stateProg.state_refs.fbits_fupd` | `CakeML.Translator.Monadic.Examples.ArrayLocalStateProg` |
| `array_local_stateProg$recordtype.state_refs.seldef.fbits` | `array_local_stateProg.state_refs.fbits` | `CakeML.Translator.Monadic.Examples.ArrayLocalStateProg` |
| `array_local_stateProg$recordtype.state_refs.seldef.fbarray_fupd` | `array_local_stateProg.state_refs.fbarray_fupd` | `CakeML.Translator.Monadic.Examples.ArrayLocalStateProg` |
| `array_local_stateProg$recordtype.state_refs.seldef.fbarray` | `array_local_stateProg.state_refs.fbarray` | `CakeML.Translator.Monadic.Examples.ArrayLocalStateProg` |
| `array_local_stateProg$recordtype.state_refs.seldef.farray2_fupd` | `array_local_stateProg.state_refs.farray2_fupd` | `CakeML.Translator.Monadic.Examples.ArrayLocalStateProg` |
| `array_local_stateProg$recordtype.state_refs.seldef.farray2` | `array_local_stateProg.state_refs.farray2` | `CakeML.Translator.Monadic.Examples.ArrayLocalStateProg` |
| `array_local_stateProg$recordtype.state_refs.seldef.farray1_fupd` | `array_local_stateProg.state_refs.farray1_fupd` | `CakeML.Translator.Monadic.Examples.ArrayLocalStateProg` |
| `array_local_stateProg$recordtype.state_refs.seldef.farray1` | `array_local_stateProg.state_refs.farray1` | `CakeML.Translator.Monadic.Examples.ArrayLocalStateProg` |
| `array_local_stateProg$recordtype.state_refs` | `array_local_stateProg.state_refs.mk` | `CakeML.Translator.Monadic.Examples.ArrayLocalStateProg` |
| `array_local_stateProg$recordtype.init_state.seldef.ref2_fupd` | `array_local_stateProg.init_state.ref2_fupd` | `CakeML.Translator.Monadic.Examples.ArrayLocalStateProg` |
| `array_local_stateProg$recordtype.init_state.seldef.ref2` | `array_local_stateProg.init_state.ref2` | `CakeML.Translator.Monadic.Examples.ArrayLocalStateProg` |
| `array_local_stateProg$recordtype.init_state.seldef.ref1_fupd` | `array_local_stateProg.init_state.ref1_fupd` | `CakeML.Translator.Monadic.Examples.ArrayLocalStateProg` |
| `array_local_stateProg$recordtype.init_state.seldef.ref1` | `array_local_stateProg.init_state.ref1` | `CakeML.Translator.Monadic.Examples.ArrayLocalStateProg` |
| `array_local_stateProg$recordtype.init_state.seldef.rbits_fupd` | `array_local_stateProg.init_state.rbits_fupd` | `CakeML.Translator.Monadic.Examples.ArrayLocalStateProg` |
| `array_local_stateProg$recordtype.init_state.seldef.rbits` | `array_local_stateProg.init_state.rbits` | `CakeML.Translator.Monadic.Examples.ArrayLocalStateProg` |
| `array_local_stateProg$recordtype.init_state.seldef.rbarray_fupd` | `array_local_stateProg.init_state.rbarray_fupd` | `CakeML.Translator.Monadic.Examples.ArrayLocalStateProg` |
| `array_local_stateProg$recordtype.init_state.seldef.rbarray` | `array_local_stateProg.init_state.rbarray` | `CakeML.Translator.Monadic.Examples.ArrayLocalStateProg` |
| `array_local_stateProg$recordtype.init_state.seldef.rarray2_fupd` | `array_local_stateProg.init_state.rarray2_fupd` | `CakeML.Translator.Monadic.Examples.ArrayLocalStateProg` |
| `array_local_stateProg$recordtype.init_state.seldef.rarray2` | `array_local_stateProg.init_state.rarray2` | `CakeML.Translator.Monadic.Examples.ArrayLocalStateProg` |
| `array_local_stateProg$recordtype.init_state.seldef.rarray1_fupd` | `array_local_stateProg.init_state.rarray1_fupd` | `CakeML.Translator.Monadic.Examples.ArrayLocalStateProg` |
| `array_local_stateProg$recordtype.init_state.seldef.rarray1` | `array_local_stateProg.init_state.rarray1` | `CakeML.Translator.Monadic.Examples.ArrayLocalStateProg` |
| `array_local_stateProg$recordtype.init_state.seldef.fbits_fupd` | `array_local_stateProg.init_state.fbits_fupd` | `CakeML.Translator.Monadic.Examples.ArrayLocalStateProg` |
| `array_local_stateProg$recordtype.init_state.seldef.fbits` | `array_local_stateProg.init_state.fbits` | `CakeML.Translator.Monadic.Examples.ArrayLocalStateProg` |
| `array_local_stateProg$recordtype.init_state.seldef.fbarray_fupd` | `array_local_stateProg.init_state.fbarray_fupd` | `CakeML.Translator.Monadic.Examples.ArrayLocalStateProg` |
| `array_local_stateProg$recordtype.init_state.seldef.fbarray` | `array_local_stateProg.init_state.fbarray` | `CakeML.Translator.Monadic.Examples.ArrayLocalStateProg` |
| `array_local_stateProg$recordtype.init_state.seldef.farray2_fupd` | `array_local_stateProg.init_state.farray2_fupd` | `CakeML.Translator.Monadic.Examples.ArrayLocalStateProg` |
| `array_local_stateProg$recordtype.init_state.seldef.farray2` | `array_local_stateProg.init_state.farray2` | `CakeML.Translator.Monadic.Examples.ArrayLocalStateProg` |
| `array_local_stateProg$recordtype.init_state.seldef.farray1_fupd` | `array_local_stateProg.init_state.farray1_fupd` | `CakeML.Translator.Monadic.Examples.ArrayLocalStateProg` |
| `array_local_stateProg$recordtype.init_state.seldef.farray1` | `array_local_stateProg.init_state.farray1` | `CakeML.Translator.Monadic.Examples.ArrayLocalStateProg` |
| `array_local_stateProg$recordtype.init_state` | `array_local_stateProg.init_state.mk` | `CakeML.Translator.Monadic.Examples.ArrayLocalStateProg` |
| `array_local_stateProg$Subscript` | `array_local_stateProg.state_exn.Subscript` | `CakeML.Translator.Monadic.Examples.ArrayLocalStateProg` |
| `array_local_stateProg$Fail` | `array_local_stateProg.state_exn.Fail` | `CakeML.Translator.Monadic.Examples.ArrayLocalStateProg` |
| `array_local_stateProg$@temp____snd_code____` | `array_local_stateProg.temp_snd_code` | `CakeML.Translator.Monadic.Examples.ArrayLocalStateProg` |
| `array_local_stateProg$@temp____recordtypestate_refsseldefref2_fupd_code____` | `array_local_stateProg.temp_recordtypestate_refsseldefref2_fupd_code` | `CakeML.Translator.Monadic.Examples.ArrayLocalStateProg` |
| `array_local_stateProg$@temp____recordtypestate_refsseldefref2_code____` | `array_local_stateProg.temp_recordtypestate_refsseldefref2_code` | `CakeML.Translator.Monadic.Examples.ArrayLocalStateProg` |
| `array_local_stateProg$@temp____recordtypestate_refsseldefref1_fupd_code____` | `array_local_stateProg.temp_recordtypestate_refsseldefref1_fupd_code` | `CakeML.Translator.Monadic.Examples.ArrayLocalStateProg` |
| `array_local_stateProg$@temp____recordtypestate_refsseldefref1_code____` | `array_local_stateProg.temp_recordtypestate_refsseldefref1_code` | `CakeML.Translator.Monadic.Examples.ArrayLocalStateProg` |
| `array_local_stateProg$@temp____recordtypestate_refsseldefrbits_fupd_code____` | `array_local_stateProg.temp_recordtypestate_refsseldefrbits_fupd_code` | `CakeML.Translator.Monadic.Examples.ArrayLocalStateProg` |
| `array_local_stateProg$@temp____recordtypestate_refsseldefrbits_code____` | `array_local_stateProg.temp_recordtypestate_refsseldefrbits_code` | `CakeML.Translator.Monadic.Examples.ArrayLocalStateProg` |
| `array_local_stateProg$@temp____recordtypestate_refsseldefrbarray_fupd_code____` | `array_local_stateProg.temp_recordtypestate_refsseldefrbarray_fupd_code` | `CakeML.Translator.Monadic.Examples.ArrayLocalStateProg` |
| `array_local_stateProg$@temp____recordtypestate_refsseldefrbarray_code____` | `array_local_stateProg.temp_recordtypestate_refsseldefrbarray_code` | `CakeML.Translator.Monadic.Examples.ArrayLocalStateProg` |
| `array_local_stateProg$@temp____recordtypestate_refsseldefrarray2_fupd_code____` | `array_local_stateProg.temp_recordtypestate_refsseldefrarray2_fupd_code` | `CakeML.Translator.Monadic.Examples.ArrayLocalStateProg` |
| `array_local_stateProg$@temp____recordtypestate_refsseldefrarray2_code____` | `array_local_stateProg.temp_recordtypestate_refsseldefrarray2_code` | `CakeML.Translator.Monadic.Examples.ArrayLocalStateProg` |
| `array_local_stateProg$@temp____recordtypestate_refsseldefrarray1_fupd_code____` | `array_local_stateProg.temp_recordtypestate_refsseldefrarray1_fupd_code` | `CakeML.Translator.Monadic.Examples.ArrayLocalStateProg` |
| `array_local_stateProg$@temp____recordtypestate_refsseldefrarray1_code____` | `array_local_stateProg.temp_recordtypestate_refsseldefrarray1_code` | `CakeML.Translator.Monadic.Examples.ArrayLocalStateProg` |
| `array_local_stateProg$@temp____recordtypestate_refsseldeffbits_fupd_code____` | `array_local_stateProg.temp_recordtypestate_refsseldeffbits_fupd_code` | `CakeML.Translator.Monadic.Examples.ArrayLocalStateProg` |
| `array_local_stateProg$@temp____recordtypestate_refsseldeffbits_code____` | `array_local_stateProg.temp_recordtypestate_refsseldeffbits_code` | `CakeML.Translator.Monadic.Examples.ArrayLocalStateProg` |
| `array_local_stateProg$@temp____recordtypestate_refsseldeffbarray_fupd_code____` | `array_local_stateProg.temp_recordtypestate_refsseldeffbarray_fupd_code` | `CakeML.Translator.Monadic.Examples.ArrayLocalStateProg` |
| `array_local_stateProg$@temp____recordtypestate_refsseldeffbarray_code____` | `array_local_stateProg.temp_recordtypestate_refsseldeffbarray_code` | `CakeML.Translator.Monadic.Examples.ArrayLocalStateProg` |
| `array_local_stateProg$@temp____recordtypestate_refsseldeffarray2_fupd_code____` | `array_local_stateProg.temp_recordtypestate_refsseldeffarray2_fupd_code` | `CakeML.Translator.Monadic.Examples.ArrayLocalStateProg` |
| `array_local_stateProg$@temp____recordtypestate_refsseldeffarray2_code____` | `array_local_stateProg.temp_recordtypestate_refsseldeffarray2_code` | `CakeML.Translator.Monadic.Examples.ArrayLocalStateProg` |
| `array_local_stateProg$@temp____recordtypestate_refsseldeffarray1_fupd_code____` | `array_local_stateProg.temp_recordtypestate_refsseldeffarray1_fupd_code` | `CakeML.Translator.Monadic.Examples.ArrayLocalStateProg` |
| `array_local_stateProg$@temp____recordtypestate_refsseldeffarray1_code____` | `array_local_stateProg.temp_recordtypestate_refsseldeffarray1_code` | `CakeML.Translator.Monadic.Examples.ArrayLocalStateProg` |
| `array_local_stateProg$@temp____recordtypeinit_stateseldefref2_fupd_code____` | `array_local_stateProg.temp_recordtypeinit_stateseldefref2_fupd_code` | `CakeML.Translator.Monadic.Examples.ArrayLocalStateProg` |
| `array_local_stateProg$@temp____recordtypeinit_stateseldefref2_code____` | `array_local_stateProg.temp_recordtypeinit_stateseldefref2_code` | `CakeML.Translator.Monadic.Examples.ArrayLocalStateProg` |
| `array_local_stateProg$@temp____recordtypeinit_stateseldefref1_fupd_code____` | `array_local_stateProg.temp_recordtypeinit_stateseldefref1_fupd_code` | `CakeML.Translator.Monadic.Examples.ArrayLocalStateProg` |
| `array_local_stateProg$@temp____recordtypeinit_stateseldefref1_code____` | `array_local_stateProg.temp_recordtypeinit_stateseldefref1_code` | `CakeML.Translator.Monadic.Examples.ArrayLocalStateProg` |
| `array_local_stateProg$@temp____recordtypeinit_stateseldefrbits_fupd_code____` | `array_local_stateProg.temp_recordtypeinit_stateseldefrbits_fupd_code` | `CakeML.Translator.Monadic.Examples.ArrayLocalStateProg` |
| `array_local_stateProg$@temp____recordtypeinit_stateseldefrbits_code____` | `array_local_stateProg.temp_recordtypeinit_stateseldefrbits_code` | `CakeML.Translator.Monadic.Examples.ArrayLocalStateProg` |
| `array_local_stateProg$@temp____recordtypeinit_stateseldefrbarray_fupd_code____` | `array_local_stateProg.temp_recordtypeinit_stateseldefrbarray_fupd_code` | `CakeML.Translator.Monadic.Examples.ArrayLocalStateProg` |
| `array_local_stateProg$@temp____recordtypeinit_stateseldefrbarray_code____` | `array_local_stateProg.temp_recordtypeinit_stateseldefrbarray_code` | `CakeML.Translator.Monadic.Examples.ArrayLocalStateProg` |
| `array_local_stateProg$@temp____recordtypeinit_stateseldefrarray2_fupd_code____` | `array_local_stateProg.temp_recordtypeinit_stateseldefrarray2_fupd_code` | `CakeML.Translator.Monadic.Examples.ArrayLocalStateProg` |
| `array_local_stateProg$@temp____recordtypeinit_stateseldefrarray2_code____` | `array_local_stateProg.temp_recordtypeinit_stateseldefrarray2_code` | `CakeML.Translator.Monadic.Examples.ArrayLocalStateProg` |
| `array_local_stateProg$@temp____recordtypeinit_stateseldefrarray1_fupd_code____` | `array_local_stateProg.temp_recordtypeinit_stateseldefrarray1_fupd_code` | `CakeML.Translator.Monadic.Examples.ArrayLocalStateProg` |
| `array_local_stateProg$@temp____recordtypeinit_stateseldefrarray1_code____` | `array_local_stateProg.temp_recordtypeinit_stateseldefrarray1_code` | `CakeML.Translator.Monadic.Examples.ArrayLocalStateProg` |
| `array_local_stateProg$@temp____recordtypeinit_stateseldeffbits_fupd_code____` | `array_local_stateProg.temp_recordtypeinit_stateseldeffbits_fupd_code` | `CakeML.Translator.Monadic.Examples.ArrayLocalStateProg` |
| `array_local_stateProg$@temp____recordtypeinit_stateseldeffbits_code____` | `array_local_stateProg.temp_recordtypeinit_stateseldeffbits_code` | `CakeML.Translator.Monadic.Examples.ArrayLocalStateProg` |
| `array_local_stateProg$@temp____recordtypeinit_stateseldeffbarray_fupd_code____` | `array_local_stateProg.temp_recordtypeinit_stateseldeffbarray_fupd_code` | `CakeML.Translator.Monadic.Examples.ArrayLocalStateProg` |
| `array_local_stateProg$@temp____recordtypeinit_stateseldeffbarray_code____` | `array_local_stateProg.temp_recordtypeinit_stateseldeffbarray_code` | `CakeML.Translator.Monadic.Examples.ArrayLocalStateProg` |
| `array_local_stateProg$@temp____recordtypeinit_stateseldeffarray2_fupd_code____` | `array_local_stateProg.temp_recordtypeinit_stateseldeffarray2_fupd_code` | `CakeML.Translator.Monadic.Examples.ArrayLocalStateProg` |
| `array_local_stateProg$@temp____recordtypeinit_stateseldeffarray2_code____` | `array_local_stateProg.temp_recordtypeinit_stateseldeffarray2_code` | `CakeML.Translator.Monadic.Examples.ArrayLocalStateProg` |
| `array_local_stateProg$@temp____recordtypeinit_stateseldeffarray1_fupd_code____` | `array_local_stateProg.temp_recordtypeinit_stateseldeffarray1_fupd_code` | `CakeML.Translator.Monadic.Examples.ArrayLocalStateProg` |
| `array_local_stateProg$@temp____recordtypeinit_stateseldeffarray1_code____` | `array_local_stateProg.temp_recordtypeinit_stateseldeffarray1_code` | `CakeML.Translator.Monadic.Examples.ArrayLocalStateProg` |
| `array_local_stateProg$@temp____fst_code____` | `array_local_stateProg.temp_fst_code` | `CakeML.Translator.Monadic.Examples.ArrayLocalStateProg` |
| `assert_shapeProg$Fail` | `assert_shapeProg.state_exn.Fail` | `CakeML.Translator.Monadic.Examples.AssertShapeProg` |
| `assert_shapeProg$@temp____check_args_code____` | `assert_shapeProg.temp_check_args_code` | `CakeML.Translator.Monadic.Examples.AssertShapeProg` |
| `exceptionProg$Fail2` | `exceptionProg.state_exn.Fail2` | `CakeML.Translator.Monadic.Examples.ExceptionProg` |
| `exceptionProg$Fail1` | `exceptionProg.state_exn.Fail1` | `CakeML.Translator.Monadic.Examples.ExceptionProg` |
| `exceptionProg$@temp____handle_decrease_code____` | `exceptionProg.temp_handle_decrease_code` | `CakeML.Translator.Monadic.Examples.ExceptionProg` |
| `exceptionProg$@temp____decrease_code____` | `exceptionProg.temp_decrease_code` | `CakeML.Translator.Monadic.Examples.ExceptionProg` |
| `exceptionProg$@temp____assert_code____` | `exceptionProg.temp_assert_code` | `CakeML.Translator.Monadic.Examples.ExceptionProg` |
| `exception_arity_testProg$Fail4` | `exception_arity_testProg.state_exn.Fail4` | `CakeML.Translator.Monadic.Examples.ExceptionArityTestProg` |
| `exception_arity_testProg$Fail3` | `exception_arity_testProg.state_exn.Fail3` | `CakeML.Translator.Monadic.Examples.ExceptionArityTestProg` |
| `exception_arity_testProg$Fail2` | `exception_arity_testProg.state_exn.Fail2` | `CakeML.Translator.Monadic.Examples.ExceptionArityTestProg` |
| `exception_arity_testProg$Fail1` | `exception_arity_testProg.state_exn.Fail1` | `CakeML.Translator.Monadic.Examples.ExceptionArityTestProg` |
| `exception_arity_testProg$@temp____raise4_code____` | `exception_arity_testProg.temp_raise4_code` | `CakeML.Translator.Monadic.Examples.ExceptionArityTestProg` |
| `exception_arity_testProg$@temp____raise3_code____` | `exception_arity_testProg.temp_raise3_code` | `CakeML.Translator.Monadic.Examples.ExceptionArityTestProg` |
| `exception_arity_testProg$@temp____raise2_code____` | `exception_arity_testProg.temp_raise2_code` | `CakeML.Translator.Monadic.Examples.ExceptionArityTestProg` |
| `exception_arity_testProg$@temp____raise1_code____` | `exception_arity_testProg.temp_raise1_code` | `CakeML.Translator.Monadic.Examples.ExceptionArityTestProg` |
| `exception_arity_testProg$@temp____handle4_code____` | `exception_arity_testProg.temp_handle4_code` | `CakeML.Translator.Monadic.Examples.ExceptionArityTestProg` |
| `exception_arity_testProg$@temp____handle3_code____` | `exception_arity_testProg.temp_handle3_code` | `CakeML.Translator.Monadic.Examples.ExceptionArityTestProg` |
| `exception_arity_testProg$@temp____handle2_code____` | `exception_arity_testProg.temp_handle2_code` | `CakeML.Translator.Monadic.Examples.ExceptionArityTestProg` |
| `exception_arity_testProg$@temp____handle1_code____` | `exception_arity_testProg.temp_handle1_code` | `CakeML.Translator.Monadic.Examples.ExceptionArityTestProg` |
| `floyd_warshallProg$recordtype.graph.seldef.dim_fupd` | `floyd_warshallProg.graph.dim_fupd` | `CakeML.Translator.Monadic.Examples.FloydWarshallProg` |
| `floyd_warshallProg$recordtype.graph.seldef.dim` | `floyd_warshallProg.graph.dim` | `CakeML.Translator.Monadic.Examples.FloydWarshallProg` |
| `floyd_warshallProg$recordtype.graph.seldef.adj_mat_fupd` | `floyd_warshallProg.graph.adj_mat_fupd` | `CakeML.Translator.Monadic.Examples.FloydWarshallProg` |
| `floyd_warshallProg$recordtype.graph.seldef.adj_mat` | `floyd_warshallProg.graph.adj_mat` | `CakeML.Translator.Monadic.Examples.FloydWarshallProg` |
| `floyd_warshallProg$recordtype.graph` | `floyd_warshallProg.graph.mk` | `CakeML.Translator.Monadic.Examples.FloydWarshallProg` |
| `floyd_warshallProg$Subscript` | `floyd_warshallProg.state_exn.Subscript` | `CakeML.Translator.Monadic.Examples.FloydWarshallProg` |
| `floyd_warshallProg$Fail` | `floyd_warshallProg.state_exn.Fail` | `CakeML.Translator.Monadic.Examples.FloydWarshallProg` |
| `floyd_warshallProg$@temp____set_weight_code____` | `floyd_warshallProg.temp_set_weight_code` | `CakeML.Translator.Monadic.Examples.FloydWarshallProg` |
| `floyd_warshallProg$@temp____relax_code____` | `floyd_warshallProg.temp_relax_code` | `CakeML.Translator.Monadic.Examples.FloydWarshallProg` |
| `floyd_warshallProg$@temp____reind_code____` | `floyd_warshallProg.temp_reind_code` | `CakeML.Translator.Monadic.Examples.FloydWarshallProg` |
| `floyd_warshallProg$@temp____ref_init_dim_code____` | `floyd_warshallProg.temp_ref_init_dim_code` | `CakeML.Translator.Monadic.Examples.FloydWarshallProg` |
| `floyd_warshallProg$@temp____mk_graph_code____` | `floyd_warshallProg.temp_mk_graph_code` | `CakeML.Translator.Monadic.Examples.FloydWarshallProg` |
| `floyd_warshallProg$@temp____init_from_ls_code____` | `floyd_warshallProg.temp_init_from_ls_code` | `CakeML.Translator.Monadic.Examples.FloydWarshallProg` |
| `floyd_warshallProg$@temp____init_diag_code____` | `floyd_warshallProg.temp_init_diag_code` | `CakeML.Translator.Monadic.Examples.FloydWarshallProg` |
| `floyd_warshallProg$@temp____get_weight_code____` | `floyd_warshallProg.temp_get_weight_code` | `CakeML.Translator.Monadic.Examples.FloydWarshallProg` |
| `floyd_warshallProg$@temp____floyd_warshall_code____` | `floyd_warshallProg.temp_floyd_warshall_code` | `CakeML.Translator.Monadic.Examples.FloydWarshallProg` |
| `floyd_warshallProg$@temp____do_floyd_code____` | `floyd_warshallProg.temp_do_floyd_code` | `CakeML.Translator.Monadic.Examples.FloydWarshallProg` |
| `monadic_array_searchProg$recordtype.state_array.seldef.arr_fupd` | `monadic_array_searchProg.state_array.arr_fupd` | `CakeML.Translator.Monadic.Examples.MonadicArraySearchProg` |
| `monadic_array_searchProg$recordtype.state_array.seldef.arr` | `monadic_array_searchProg.state_array.arr` | `CakeML.Translator.Monadic.Examples.MonadicArraySearchProg` |
| `monadic_array_searchProg$recordtype.state_array` | `monadic_array_searchProg.state_array.mk` | `CakeML.Translator.Monadic.Examples.MonadicArraySearchProg` |
| `monadic_array_searchProg$Subscript` | `monadic_array_searchProg.state_exn.Subscript` | `CakeML.Translator.Monadic.Examples.MonadicArraySearchProg` |
| `monadic_array_searchProg$@temp____linear_search_code____` | `monadic_array_searchProg.temp_linear_search_code` | `CakeML.Translator.Monadic.Examples.MonadicArraySearchProg` |
| `monadic_array_searchProg$@temp____binary_search_code____` | `monadic_array_searchProg.temp_binary_search_code` | `CakeML.Translator.Monadic.Examples.MonadicArraySearchProg` |
| `monadic_doubleArgProg$recordtype.state_num_refs.seldef.the_num_ref_fupd` | `monadic_doubleArgProg.state_num_refs.the_num_ref_fupd` | `CakeML.Translator.Monadic.Examples.MonadicDoubleArgProg` |
| `monadic_doubleArgProg$recordtype.state_num_refs.seldef.the_num_ref` | `monadic_doubleArgProg.state_num_refs.the_num_ref` | `CakeML.Translator.Monadic.Examples.MonadicDoubleArgProg` |
| `monadic_doubleArgProg$recordtype.state_num_refs` | `monadic_doubleArgProg.state_num_refs.mk` | `CakeML.Translator.Monadic.Examples.MonadicDoubleArgProg` |
| `monadic_doubleArgProg$@temp____ref_init_the_num_ref_code____` | `monadic_doubleArgProg.temp_ref_init_the_num_ref_code` | `CakeML.Translator.Monadic.Examples.MonadicDoubleArgProg` |
| `monadic_doubleArgProg$@temp____double_tail_rec_code____` | `monadic_doubleArgProg.temp_double_tail_rec_code` | `CakeML.Translator.Monadic.Examples.MonadicDoubleArgProg` |
| `monadic_ptr_eq$recordtype.ptr_state.seldef.oracle_fupd` | `monadic_ptr_eq.ptr_state.oracle_fupd` | `CakeML.Translator.Monadic.Examples.MonadicPtrEq` |
| `monadic_ptr_eq$recordtype.ptr_state.seldef.oracle` | `monadic_ptr_eq.ptr_state.oracle` | `CakeML.Translator.Monadic.Examples.MonadicPtrEq` |
| `monadic_ptr_eq$recordtype.ptr_state.seldef.count_fupd` | `monadic_ptr_eq.ptr_state.count_fupd` | `CakeML.Translator.Monadic.Examples.MonadicPtrEq` |
| `monadic_ptr_eq$recordtype.ptr_state.seldef.count` | `monadic_ptr_eq.ptr_state.count` | `CakeML.Translator.Monadic.Examples.MonadicPtrEq` |
| `monadic_ptr_eq$recordtype.ptr_state` | `monadic_ptr_eq.ptr_state.mk` | `CakeML.Translator.Monadic.Examples.MonadicPtrEq` |
| `poly_array_sortProg$recordtype.state_refs.seldef.arr_fupd` | `poly_array_sortProg.state_refs.arr_fupd` | `CakeML.Translator.Monadic.Examples.PolyArraySortProg` |
| `poly_array_sortProg$recordtype.state_refs.seldef.arr` | `poly_array_sortProg.state_refs.arr` | `CakeML.Translator.Monadic.Examples.PolyArraySortProg` |
| `poly_array_sortProg$recordtype.state_refs` | `poly_array_sortProg.state_refs.mk` | `CakeML.Translator.Monadic.Examples.PolyArraySortProg` |
| `poly_array_sortProg$recordtype.init_state.seldef.arr_fupd` | `poly_array_sortProg.init_state.arr_fupd` | `CakeML.Translator.Monadic.Examples.PolyArraySortProg` |
| `poly_array_sortProg$recordtype.init_state.seldef.arr` | `poly_array_sortProg.init_state.arr` | `CakeML.Translator.Monadic.Examples.PolyArraySortProg` |
| `poly_array_sortProg$recordtype.init_state` | `poly_array_sortProg.init_state.mk` | `CakeML.Translator.Monadic.Examples.PolyArraySortProg` |
| `poly_array_sortProg$Subscript` | `poly_array_sortProg.state_exn.Subscript` | `CakeML.Translator.Monadic.Examples.PolyArraySortProg` |
| `poly_array_sortProg$Fail` | `poly_array_sortProg.state_exn.Fail` | `CakeML.Translator.Monadic.Examples.PolyArraySortProg` |
| `poly_array_sortProg$@temp____snd_code____` | `poly_array_sortProg.temp_snd_code` | `CakeML.Translator.Monadic.Examples.PolyArraySortProg` |
| `poly_array_sortProg$@temp____recordtypestate_refsseldefarr_fupd_code____` | `poly_array_sortProg.temp_recordtypestate_refsseldefarr_fupd_code` | `CakeML.Translator.Monadic.Examples.PolyArraySortProg` |
| `poly_array_sortProg$@temp____recordtypestate_refsseldefarr_code____` | `poly_array_sortProg.temp_recordtypestate_refsseldefarr_code` | `CakeML.Translator.Monadic.Examples.PolyArraySortProg` |
| `poly_array_sortProg$@temp____recordtypeinit_stateseldefarr_fupd_code____` | `poly_array_sortProg.temp_recordtypeinit_stateseldefarr_fupd_code` | `CakeML.Translator.Monadic.Examples.PolyArraySortProg` |
| `poly_array_sortProg$@temp____recordtypeinit_stateseldefarr_code____` | `poly_array_sortProg.temp_recordtypeinit_stateseldefarr_code` | `CakeML.Translator.Monadic.Examples.PolyArraySortProg` |
| `poly_array_sortProg$@temp____qsort_code____` | `poly_array_sortProg.temp_qsort_code` | `CakeML.Translator.Monadic.Examples.PolyArraySortProg` |
| `poly_array_sortProg$@temp____fst_code____` | `poly_array_sortProg.temp_fst_code` | `CakeML.Translator.Monadic.Examples.PolyArraySortProg` |
| `ref_stateProg$recordtype.state_refs.seldef.the_num_ref_fupd` | `ref_stateProg.state_refs.the_num_ref_fupd` | `CakeML.Translator.Monadic.Examples.RefStateProg` |
| `ref_stateProg$recordtype.state_refs.seldef.the_num_ref` | `ref_stateProg.state_refs.the_num_ref` | `CakeML.Translator.Monadic.Examples.RefStateProg` |
| `ref_stateProg$recordtype.state_refs` | `ref_stateProg.state_refs.mk` | `CakeML.Translator.Monadic.Examples.RefStateProg` |
| `ref_stateProg$@temp____store_fun_code____` | `ref_stateProg.temp_store_fun_code` | `CakeML.Translator.Monadic.Examples.RefStateProg` |
| `ref_stateProg$@temp____simple_fun_code____` | `ref_stateProg.temp_simple_fun_code` | `CakeML.Translator.Monadic.Examples.RefStateProg` |
| `ref_stateProg$@temp____ref_init_the_num_ref_code____` | `ref_stateProg.temp_ref_init_the_num_ref_code` | `CakeML.Translator.Monadic.Examples.RefStateProg` |
| `ref_stateProg$@temp____if_fun_code____` | `ref_stateProg.temp_if_fun_code` | `CakeML.Translator.Monadic.Examples.RefStateProg` |
| `ref_stateProg$@temp____calling_fun_code____` | `ref_stateProg.temp_calling_fun_code` | `CakeML.Translator.Monadic.Examples.RefStateProg` |
| `runProg$recordtype.state_references.seldef.the_num_fupd` | `runProg.state_references.the_num_fupd` | `CakeML.Translator.Monadic.Examples.RunProg` |
| `runProg$recordtype.state_references.seldef.the_num` | `runProg.state_references.the_num` | `CakeML.Translator.Monadic.Examples.RunProg` |
| `runProg$recordtype.state_references` | `runProg.state_references.mk` | `CakeML.Translator.Monadic.Examples.RunProg` |
| `runProg$C2` | `runProg.data.C2` | `CakeML.Translator.Monadic.Examples.RunProg` |
| `runProg$C1` | `runProg.data.C1` | `CakeML.Translator.Monadic.Examples.RunProg` |
| `runProg$@temp____test3'_code____` | `runProg.temp_test3'_code` | `CakeML.Translator.Monadic.Examples.RunProg` |
| `runProg$@temp____snd_code____` | `runProg.temp_snd_code` | `CakeML.Translator.Monadic.Examples.RunProg` |
| `runProg$@temp____recordtypestate_referencesseldefthe_num_fupd_code____` | `runProg.temp_recordtypestate_referencesseldefthe_num_fupd_code` | `CakeML.Translator.Monadic.Examples.RunProg` |
| `runProg$@temp____recordtypestate_referencesseldefthe_num_code____` | `runProg.temp_recordtypestate_referencesseldefthe_num_code` | `CakeML.Translator.Monadic.Examples.RunProg` |
| `runProg$@temp____fst_code____` | `runProg.temp_fst_code` | `CakeML.Translator.Monadic.Examples.RunProg` |
| `test_assumProg$recordtype.state_refs.seldef.the_string_fupd` | `test_assumProg.state_refs.the_string_fupd` | `CakeML.Translator.Monadic.Examples.TestAssumProg` |
| `test_assumProg$recordtype.state_refs.seldef.the_string` | `test_assumProg.state_refs.the_string` | `CakeML.Translator.Monadic.Examples.TestAssumProg` |
| `test_assumProg$recordtype.state_refs.seldef.the_num_fupd` | `test_assumProg.state_refs.the_num_fupd` | `CakeML.Translator.Monadic.Examples.TestAssumProg` |
| `test_assumProg$recordtype.state_refs.seldef.the_num` | `test_assumProg.state_refs.the_num` | `CakeML.Translator.Monadic.Examples.TestAssumProg` |
| `test_assumProg$recordtype.state_refs` | `test_assumProg.state_refs.mk` | `CakeML.Translator.Monadic.Examples.TestAssumProg` |
| `test_assumProg$Subscript` | `test_assumProg.state_exn.Subscript` | `CakeML.Translator.Monadic.Examples.TestAssumProg` |
| `test_assumProg$Fail` | `test_assumProg.state_exn.Fail` | `CakeML.Translator.Monadic.Examples.TestAssumProg` |
| `test_assumProg$@temp____ref_init_the_string_code____` | `test_assumProg.temp_ref_init_the_string_code` | `CakeML.Translator.Monadic.Examples.TestAssumProg` |
| `test_assumProg$@temp____ref_init_the_num_code____` | `test_assumProg.temp_ref_init_the_num_code` | `CakeML.Translator.Monadic.Examples.TestAssumProg` |
| `test_assumProg$@temp____pf_code____` | `test_assumProg.temp_pf_code` | `CakeML.Translator.Monadic.Examples.TestAssumProg` |
| `test_assumProg$@temp____mf_code____` | `test_assumProg.temp_mf_code` | `CakeML.Translator.Monadic.Examples.TestAssumProg` |
| `test_assumProg$@temp____mf7_code____` | `test_assumProg.temp_mf7_code` | `CakeML.Translator.Monadic.Examples.TestAssumProg` |
| `test_assumProg$@temp____mf6_code____` | `test_assumProg.temp_mf6_code` | `CakeML.Translator.Monadic.Examples.TestAssumProg` |
| `test_assumProg$@temp____mf5_code____` | `test_assumProg.temp_mf5_code` | `CakeML.Translator.Monadic.Examples.TestAssumProg` |
| `test_assumProg$@temp____mf4_code____` | `test_assumProg.temp_mf4_code` | `CakeML.Translator.Monadic.Examples.TestAssumProg` |
| `test_assumProg$@temp____mf3_code____` | `test_assumProg.temp_mf3_code` | `CakeML.Translator.Monadic.Examples.TestAssumProg` |
| `test_assumProg$@temp____mf2_code____` | `test_assumProg.temp_mf2_code` | `CakeML.Translator.Monadic.Examples.TestAssumProg` |
| `test_precondProg$recordtype.state_refs.seldef.the_num_fupd` | `test_precondProg.state_refs.the_num_fupd` | `CakeML.Translator.Monadic.Examples.TestPrecondProg` |
| `test_precondProg$recordtype.state_refs.seldef.the_num_array_fupd` | `test_precondProg.state_refs.the_num_array_fupd` | `CakeML.Translator.Monadic.Examples.TestPrecondProg` |
| `test_precondProg$recordtype.state_refs.seldef.the_num_array` | `test_precondProg.state_refs.the_num_array` | `CakeML.Translator.Monadic.Examples.TestPrecondProg` |
| `test_precondProg$recordtype.state_refs.seldef.the_num` | `test_precondProg.state_refs.the_num` | `CakeML.Translator.Monadic.Examples.TestPrecondProg` |
| `test_precondProg$recordtype.state_refs.seldef.the_int_array_fupd` | `test_precondProg.state_refs.the_int_array_fupd` | `CakeML.Translator.Monadic.Examples.TestPrecondProg` |
| `test_precondProg$recordtype.state_refs.seldef.the_int_array` | `test_precondProg.state_refs.the_int_array` | `CakeML.Translator.Monadic.Examples.TestPrecondProg` |
| `test_precondProg$recordtype.state_refs` | `test_precondProg.state_refs.mk` | `CakeML.Translator.Monadic.Examples.TestPrecondProg` |
| `test_precondProg$T2` | `test_precondProg.tree.T2` | `CakeML.Translator.Monadic.Examples.TestPrecondProg` |
| `test_precondProg$T1` | `test_precondProg.tree.T1` | `CakeML.Translator.Monadic.Examples.TestPrecondProg` |
| `test_precondProg$Subscript` | `test_precondProg.state_exn.Subscript` | `CakeML.Translator.Monadic.Examples.TestPrecondProg` |
| `test_precondProg$Fail` | `test_precondProg.state_exn.Fail` | `CakeML.Translator.Monadic.Examples.TestPrecondProg` |
| `test_precondProg$@temp____tl_code____` | `test_precondProg.temp_tl_code` | `CakeML.Translator.Monadic.Examples.TestPrecondProg` |
| `test_precondProg$@temp____ref_init_the_num_code____` | `test_precondProg.temp_ref_init_the_num_code` | `CakeML.Translator.Monadic.Examples.TestPrecondProg` |
| `test_precondProg$@temp____hd_code____` | `test_precondProg.temp_hd_code` | `CakeML.Translator.Monadic.Examples.TestPrecondProg` |
| `test_precondProg$@temp____f7_code____` | `test_precondProg.temp_f7_code` | `CakeML.Translator.Monadic.Examples.TestPrecondProg` |
| `test_precondProg$@temp____f6_code____` | `test_precondProg.temp_f6_code` | `CakeML.Translator.Monadic.Examples.TestPrecondProg` |
| `test_precondProg$@temp____f5_code____` | `test_precondProg.temp_f5_code` | `CakeML.Translator.Monadic.Examples.TestPrecondProg` |
| `test_precondProg$@temp____f4_code____` | `test_precondProg.temp_f4_code` | `CakeML.Translator.Monadic.Examples.TestPrecondProg` |
| `test_precondProg$@temp____f3_code____` | `test_precondProg.temp_f3_code` | `CakeML.Translator.Monadic.Examples.TestPrecondProg` |
| `test_precondProg$@temp____f2_code____` | `test_precondProg.temp_f2_code` | `CakeML.Translator.Monadic.Examples.TestPrecondProg` |
| `test_precondProg$@temp____f1_code____` | `test_precondProg.temp_f1_code` | `CakeML.Translator.Monadic.Examples.TestPrecondProg` |
| `test_precondProg$@temp____f12_code____` | `test_precondProg.temp_f12_code` | `CakeML.Translator.Monadic.Examples.TestPrecondProg` |
| `test_precondProg$@temp____f10_code____` | `test_precondProg.temp_f10_code` | `CakeML.Translator.Monadic.Examples.TestPrecondProg` |
| `test_run$recordtype.state_refs.seldef.the_num_fupd` | `test_run.state_refs.the_num_fupd` | `CakeML.Translator.Monadic.Examples.TestRun` |
| `test_run$recordtype.state_refs.seldef.the_num` | `test_run.state_refs.the_num` | `CakeML.Translator.Monadic.Examples.TestRun` |
| `test_run$recordtype.state_refs` | `test_run.state_refs.mk` | `CakeML.Translator.Monadic.Examples.TestRun` |
| `test_run$T2` | `test_run.tree.T2` | `CakeML.Translator.Monadic.Examples.TestRun` |
| `test_run$T1` | `test_run.tree.T1` | `CakeML.Translator.Monadic.Examples.TestRun` |
| `test_run$Fail` | `test_run.state_exn.Fail` | `CakeML.Translator.Monadic.Examples.TestRun` |
| `test_run$@temp____tl_code____` | `test_run.temp_tl_code` | `CakeML.Translator.Monadic.Examples.TestRun` |
| `test_run$@temp____snd_code____` | `test_run.temp_snd_code` | `CakeML.Translator.Monadic.Examples.TestRun` |
| `test_run$@temp____recordtypestate_refsseldefthe_num_fupd_code____` | `test_run.temp_recordtypestate_refsseldefthe_num_fupd_code` | `CakeML.Translator.Monadic.Examples.TestRun` |
| `test_run$@temp____recordtypestate_refsseldefthe_num_code____` | `test_run.temp_recordtypestate_refsseldefthe_num_code` | `CakeML.Translator.Monadic.Examples.TestRun` |
| `test_run$@temp____hd_code____` | `test_run.temp_hd_code` | `CakeML.Translator.Monadic.Examples.TestRun` |
| `test_run$@temp____fst_code____` | `test_run.temp_fst_code` | `CakeML.Translator.Monadic.Examples.TestRun` |
| `llist$LAPPEND` | `HOL.LAPPEND` | `CakeML.Prelude.LazyAppend` |
| `rat$rat` | `HOL.rat` | `CakeML.Prelude.RatBasis` |
| `rat$RATN` | `HOL.RATN` | `CakeML.Prelude.RatBasis` |
| `rat$RATD` | `HOL.RATD` | `CakeML.Prelude.RatBasis` |
| `rat$rat_of_int` | `HOL.rat_of_int` | `CakeML.Prelude.RatBasis` |
| `rat$rat_of_num` | `HOL.rat_of_num` | `CakeML.Prelude.RatBasis` |
| `rat$rat_minv` | `HOL.rat_minv` | `CakeML.Prelude.RatBasis` |
| `rat$rat_div` | `HOL.rat_div` | `CakeML.Prelude.RatBasis` |
| `integer$real_of_int` | `HOL.real_of_int` | `CakeML.Prelude.RatBasis` |
| `integer$INT_FLOOR` | `HOL.INT_FLOOR` | `CakeML.Prelude.RatBasis` |
| `integer$INT_CEILING` | `HOL.INT_CEILING` | `CakeML.Prelude.RatBasis` |
| `frac$frac` | `HOL.frac` | `CakeML.Prelude.RatBasis` |
| `rat$abs_rat` | `HOL.abs_rat` | `CakeML.Prelude.RatBasis` |
| `integer$SGN` | `HOL.SGN` | `CakeML.Prelude.RatBasis` |
| `integer$int_divides` | `HOL.int_divides` | `CakeML.Prelude.RatBasis` |
| `gcd$coprime` | `HOL.coprime` | `CakeML.Prelude.RatBasis` |
| `rat$rat_sgn` | `HOL.rat_sgn` | `CakeML.Prelude.RatBasis` |
| `words$concat_word_list` | `HOL.concat_word_list` | `CakeML.Prelude.ConcatWords` |
| `balanced_map$balanced_map` | `balanced_map.balanced_map` | `CakeML.Prelude.BalancedMap` |
| `balanced_map$size` | `balanced_map.size` | `CakeML.Prelude.BalancedMap` |
| `balanced_map$empty` | `balanced_map.empty` | `CakeML.Prelude.BalancedMap` |
| `balanced_map$null` | `balanced_map.null` | `CakeML.Prelude.BalancedMap` |
| `balanced_map$singleton` | `balanced_map.singleton` | `CakeML.Prelude.BalancedMap` |
| `balanced_map$bin` | `balanced_map.bin` | `CakeML.Prelude.BalancedMap` |
| `balanced_map$ratio` | `balanced_map.ratio` | `CakeML.Prelude.BalancedMap` |
| `balanced_map$delta` | `balanced_map.delta` | `CakeML.Prelude.BalancedMap` |
| `balanced_map$lookup` | `balanced_map.lookup` | `CakeML.Prelude.BalancedMap` |
| `balanced_map$member` | `balanced_map.member` | `CakeML.Prelude.BalancedMap` |
| `balanced_map$foldrWithKey` | `balanced_map.foldrWithKey` | `CakeML.Prelude.BalancedMap` |
| `balanced_map$toAscList` | `balanced_map.toAscList` | `CakeML.Prelude.BalancedMap` |
| `balanced_map$every` | `balanced_map.every` | `CakeML.Prelude.BalancedMap` |
| `balanced_map$invariant` | `balanced_map.invariant` | `CakeML.Prelude.BalancedMap` |
| `balanced_map$mapWithKey` | `balanced_map.mapWithKey` | `CakeML.Prelude.BalancedMap` |
| `balanced_map$map` | `balanced_map.map` | `CakeML.Prelude.BalancedMap` |
| `balanced_map$balanceL` | `balanced_map.balanceL` | `CakeML.Prelude.BalancedMap` |
| `balanced_map$insertMin` | `balanced_map.insertMin` | `CakeML.Prelude.BalancedMap` |
| `balanced_map$balanceR` | `balanced_map.balanceR` | `CakeML.Prelude.BalancedMap` |
| `balanced_map$deleteFindMin` | `balanced_map.deleteFindMin` | `CakeML.Prelude.BalancedMap` |
| `balanced_map$insertMax` | `balanced_map.insertMax` | `CakeML.Prelude.BalancedMap` |
| `balanced_map$deleteFindMax` | `balanced_map.deleteFindMax` | `CakeML.Prelude.BalancedMap` |
| `balanced_map$glue` | `balanced_map.glue` | `CakeML.Prelude.BalancedMap` |
| `balanced_map$insert` | `balanced_map.insert` | `CakeML.Prelude.BalancedMap` |
| `balanced_map$insertR` | `balanced_map.insertR` | `CakeML.Prelude.BalancedMap` |
| `balanced_map$delete` | `balanced_map.delete` | `CakeML.Prelude.BalancedMap` |
| `balanced_map$fromList` | `balanced_map.fromList` | `CakeML.Prelude.BalancedMap` |
| `balanced_map$link` | `balanced_map.link` | `CakeML.Prelude.BalancedMap` |
| `balanced_map$link2` | `balanced_map.link2` | `CakeML.Prelude.BalancedMap` |
| `balanced_map$filterWithKey` | `balanced_map.filterWithKey` | `CakeML.Prelude.BalancedMap` |
| `balanced_map$filter` | `balanced_map.filter` | `CakeML.Prelude.BalancedMap` |
| `balanced_map$trim` | `balanced_map.trim` | `CakeML.Prelude.BalancedMap` |
| `balanced_map$filterLt` | `balanced_map.filterLt` | `CakeML.Prelude.BalancedMap` |
| `balanced_map$filterGt` | `balanced_map.filterGt` | `CakeML.Prelude.BalancedMap` |
| `balanced_map$union` | `balanced_map.union` | `CakeML.Prelude.BalancedMap` |
| `balanced_map$unionWithKey` | `balanced_map.unionWithKey` | `CakeML.Prelude.BalancedMap` |
| `balanced_map$unionWith` | `balanced_map.unionWith` | `CakeML.Prelude.BalancedMap` |
| `balanced_map$splitLookup` | `balanced_map.splitLookup` | `CakeML.Prelude.BalancedMap` |
| `balanced_map$submap'` | `balanced_map.submap'` | `CakeML.Prelude.BalancedMap` |
| `balanced_map$isSubmapOfBy` | `balanced_map.isSubmapOfBy` | `CakeML.Prelude.BalancedMap` |
| `balanced_map$isSubmapOf` | `balanced_map.isSubmapOf` | `CakeML.Prelude.BalancedMap` |
| `balanced_map$compare` | `balanced_map.compare` | `CakeML.Prelude.BalancedMap` |
| `balanced_map$balanced_map_size` | `balanced_map.balanced_map_size` | `CakeML.Prelude.BalancedMap` |
| `misc$app_list_size` | `misc.app_list_size` | `CakeML.Prelude.BasisSizes` |
| `While$WHILE` | `HOL.WHILE` | `CakeML.Prelude.BasisOperations` |
| `llist$LGENLIST` | `HOL.LGENLIST` | `CakeML.Prelude.BasisOperations` |
| `llist$LREPEAT` | `HOL.LREPEAT` | `CakeML.Prelude.BasisOperations` |
| `llist$every` | `HOL.llist.every` | `CakeML.Prelude.BasisOperations` |
| `llist$LFLATTEN` | `HOL.LFLATTEN` | `CakeML.Prelude.BasisOperations` |
| `finite_map$FMERGE_WITH_KEY` | `HOL.FMERGE_WITH_KEY` | `CakeML.Prelude.BasisOperations` |
| `binary_ieee$next_hi` | `HOL.next_hi` | `CakeML.Prelude.BasisOperations` |
| `binary_ieee$next_lo` | `HOL.next_lo` | `CakeML.Prelude.BasisOperations` |
| `binary_ieee$ULP` | `HOL.ULP` | `CakeML.Prelude.BasisOperations` |
| `binary_ieee$float_ulp` | `HOL.float_ulp` | `CakeML.Prelude.BasisOperations` |
| `balanced_map$Tip` | `balanced_map.balanced_map.Tip` | `CakeML.Prelude.BalancedMap` |
| `balanced_map$Bin` | `balanced_map.balanced_map.Bin` | `CakeML.Prelude.BalancedMap` |
| `balanced_map$exists` | `balanced_map.exists` | `CakeML.Prelude.BalancedMap` |
| `balanced_map$key_set` | `balanced_map.key_set` | `CakeML.Prelude.BalancedMap` |
| `balanced_map$to_fmap` | `balanced_map.to_fmap` | `CakeML.Prelude.BalancedMap` |
| `balanced_map$balanced_mapMAP` | `balanced_map.balanced_mapMAP` | `CakeML.Prelude.BalancedMap` |
| `balanced_map$balanced_mapSET1` | `balanced_map.balanced_mapSET1` | `CakeML.Prelude.BalancedMap` |
| `balanced_map$balanced_mapSET2` | `balanced_map.balanced_mapSET2` | `CakeML.Prelude.BalancedMap` |
| `balanced_map$trim_help_greater` | `balanced_map.trim_help_greater` | `CakeML.Prelude.BalancedMap` |
| `balanced_map$trim_help_lesser` | `balanced_map.trim_help_lesser` | `CakeML.Prelude.BalancedMap` |
| `balanced_map$trim_help_middle` | `balanced_map.trim_help_middle` | `CakeML.Prelude.BalancedMap` |
| `balanced_map$filterLt_help` | `balanced_map.filterLt_help` | `CakeML.Prelude.BalancedMap` |
| `balanced_map$filterGt_help` | `balanced_map.filterGt_help` | `CakeML.Prelude.BalancedMap` |
| `balanced_map$hedgeUnion` | `balanced_map.hedgeUnion` | `CakeML.Prelude.BalancedMap` |
| `balanced_map$hedgeUnionWithKey` | `balanced_map.hedgeUnionWithKey` | `CakeML.Prelude.BalancedMap` |

### Milestone 6 follow-up on map and array operations

In `mlmap.to_fmap_thm`, write `balanced_map.to_fmap cmp t` on the left and `mlmap.to_fmap (mlmap.Map cmp t)` inside `HOL.MAP_KEYS` on the right. The former maps sets of keys to values. The latter maps individual keys to values. Both combine the subtrees with left-biased union before the root update. The key set uses `cmp k x = HOL.EQUAL` for membership of x in the class of k. The supplied statements constrain this direction only for a total order. The two comparators in `mlmap.diff` need not coincide. Lookup in the second tree uses the first comparator.

In the MapProg closures, `filterGt` compares the lower bound to the key. Both `filterLt` and `trim` compare the key to the bound. Keep the types distinct when writing the heterogeneous forms. The three trim helpers specialize the optional bounds. The two hedge unions share recursion and differ in the handling of collisions and singleton trees. In the generated tree operations, MAP preserves cached sizes and tree shape. SET1 collects keys and SET2 collects values from every node.

In `CakeML.Basis.Pure.Mlmap`, the representation bijections are chosen together over value types for each key type. The `natural` and `support` fields of `mlmap.Aux.mapFamily α` express compatibility with mapping and element sets on public constructors. In `CakeML.Translator.Monadic.Examples.PolyArraySortProg`, use the corresponding fields on `poly_array_sortProg.Aux.stateRefsFamily` and `poly_array_sortProg.Aux.initStateFamily`. The two records have separate choices. The witnesses for nonemptiness use the ordinary record constructor and projection. Choice leaves the actual bijections unspecified.

The balanced-map library source is still unavailable. The stored MapProg and SetProg code checks the rotation branches, including the Tip results for missing nodes in the overweight case. The reconstruction assumes ratio 2 and delta 3. The exports give their translator relations without numeral equations. The invariant requires correct cached sizes, the weight inequalities except for at most one child node in total, recursively valid children and strict ordering of all keys on each side of the root. These assumptions, the key-set orientation outside total orders and full behavior on malformed trees remain unverified.

For the monadic translator's spliced subscript terms use `semanticPrimitives.sub_exn_v` and `semanticPrimitives.subscript_stamp` from `CakeML.Semantics.SemanticPrimitives`. The float notation `ulpᶠ` means `HOL.float_ulp` from `CakeML.Prelude.BasisOperations`.

### Milestone 6 follow-up on WHILE and polymorphic signatures

In `CakeML.Prelude.BasisOperations`, use `(HOL.Aux.whileModel α).step` for the unfolding equation of `HOL.WHILE`. At type Nat, `(HOL.Aux.whileModel Nat).noExit rfl` identifies the all-true successor loop starting at zero with the frozen value of `HOL.LEAST (fun _ => False)`. This covers the case in which the search has no witness. The model chooses a whole function satisfying both requirements. Its existence witness uses a finite stopping index and does not specify a common result for divergent computations in the chosen model.

The following signatures matter when instantiating the generated statements.

* In `CakeML.Basis.StringProg`, `StringProg.translate_aux_side` takes a function from `HOL.char` to an arbitrary type. The outer `translate_side` specializes the output to `HOL.char`.
* In `CakeML.Basis.ClFFI`, `clFFI.ffi_get_arg_count` preserves an arbitrary list of arguments. The FFI part uses ML strings. In `CakeML.Basis.DoubleFFI`, `DoubleFFI.into_bytes` accepts `HOL.word α` and emits low bytes first. The caller in `ffi_fromString` supplies a 64-bit word.
* In `CakeML.Translator.Monadic.Examples.PolyArraySortProg`, both `state_refs.arr_fupd` and `init_state.arr_fupd` accept `List α → List β`. The setters `set_arr` and `alloc_arr` can take a state with elements of type α and return one with elements of type β. The usual monadic specialization has α = β.
* In `CakeML.Translator.Monadic.Examples.RunProg`, `runProg.test3'` returns `ml_monadBase.exc Nat Unit`. The uncurried wrapper fixes the exception type of `run_test3`.
* In `CakeML.Translator.Monadic.Examples.TestPrecondProg` and `CakeML.Translator.Monadic.Examples.TestRun`, use each module's own `state_refs` for the generated monadic side conditions, even when the underlying computation is polymorphic in the state. The state argument comes first for the f and tree functions and last for the r wrappers.

### Rational arithmetic and source theory names

In `CakeML.Prelude.RatBasis`, use the following source theory names in place of the four earlier integer-qualified entries for conversion, floor, ceiling and sign. The earlier rows remain in the append-only index. The operator rows use Lean core instances at `HOL.rat`. Division still uses `HOL.rat_div`, including at zero.

| HOL4 | Lean | Module |
|---|---|---|
| `intreal$real_of_int` | `HOL.real_of_int` | CakeML.Prelude.RatBasis |
| `intreal$INT_FLOOR` | `HOL.INT_FLOOR` | CakeML.Prelude.RatBasis |
| `intreal$INT_CEILING` | `HOL.INT_CEILING` | CakeML.Prelude.RatBasis |
| `intExtension$SGN` | `HOL.SGN` | CakeML.Prelude.RatBasis |
| `intreal$is_int` | `HOL.is_int` | CakeML.Prelude.RatBasis |
| `rat$rat_0` | `HOL.rat_0` | CakeML.Prelude.RatBasis |
| `rat$rat_1` | `HOL.rat_1` | CakeML.Prelude.RatBasis |
| `rat$rat_min` | `HOL.rat_min` | CakeML.Prelude.RatBasis |
| `rat$rat_max` | `HOL.rat_max` | CakeML.Prelude.RatBasis |
| `rat$rat_add` | `HAdd.hAdd` | Init |
| `rat$rat_sub` | `HSub.hSub` | Init |
| `rat$rat_mul` | `HMul.hMul` | Init |
| `rat$rat_ainv`, `rat$numeric_negate` | `Neg.neg` | Init |
| `rat$rat_les` | `LT.lt` | Init |
| `rat$rat_leq` | `LE.le` | Init |
| `rat$rat_gre` | `GT.gt` | Init |
| `rat$rat_geq` | `GE.ge` | Init |

### Milestone 6 overloads and local theorem names

The 20 abbreviations below supplement the module counts above. The four final rows reserve local theorem names for stage 2. Each shares its HOL4 spelling with an existing constant, so use the kind column to distinguish them. The index contains 3,880 theory declarations and 809 theorem reservations.

| HOL4 | Lean | Module |
|---|---|---|
| `Word8Prog$WORD8` | `Word8Prog.WORD8` | `CakeML.Basis.Word8Prog` |
| `ml_monad_translator$monad_bind` | `ml_monad_translator.monad_bind` | `CakeML.Translator.Monadic.MlMonadTranslator` |
| `ml_monad_translator$monad_ignore_bind` | `ml_monad_translator.monad_ignore_bind` | `CakeML.Translator.Monadic.MlMonadTranslator` |
| `ml_monad_translator$monad_unitbind` | `ml_monad_translator.monad_unitbind` | `CakeML.Translator.Monadic.MlMonadTranslator` |
| `ml_monad_translator$return` | `ml_monad_translator.«return»` | `CakeML.Translator.Monadic.MlMonadTranslator` |
| `DoubleProg$float64` | `DoubleProg.float64` | `CakeML.Basis.DoubleProg` |
| `DoubleProg$f2r` | `DoubleProg.f2r` | `CakeML.Basis.DoubleProg` |
| `DoubleProg$nl` | `DoubleProg.nl` | `CakeML.Basis.DoubleProg` |
| `DoubleProg$precision` | `DoubleProg.precision` | `CakeML.Basis.DoubleProg` |
| `array_global_stateProg$failwith` | `array_global_stateProg.failwith` | `CakeML.Translator.Monadic.Examples.ArrayGlobalStateProg` |
| `array_local_stateProg$failwith` | `array_local_stateProg.failwith` | `CakeML.Translator.Monadic.Examples.ArrayLocalStateProg` |
| `assert_shapeProg$failwith` | `assert_shapeProg.failwith` | `CakeML.Translator.Monadic.Examples.AssertShapeProg` |
| `exceptionProg$failwith` | `exceptionProg.failwith` | `CakeML.Translator.Monadic.Examples.ExceptionProg` |
| `exceptionProg$handle_fail` | `exceptionProg.handle_fail` | `CakeML.Translator.Monadic.Examples.ExceptionProg` |
| `exception_arity_testProg$failwith` | `exception_arity_testProg.failwith` | `CakeML.Translator.Monadic.Examples.ExceptionArityTestProg` |
| `exception_arity_testProg$handle_fail` | `exception_arity_testProg.handle_fail` | `CakeML.Translator.Monadic.Examples.ExceptionArityTestProg` |
| `monadic_ptr_eq$same_ptr` | `monadic_ptr_eq.same_ptr` | `CakeML.Translator.Monadic.Examples.MonadicPtrEq` |
| `test_assumProg$failwith` | `test_assumProg.failwith` | `CakeML.Translator.Monadic.Examples.TestAssumProg` |
| `test_precondProg$failwith` | `test_precondProg.failwith` | `CakeML.Translator.Monadic.Examples.TestPrecondProg` |
| `test_run$failwith` | `test_run.failwith` | `CakeML.Translator.Monadic.Examples.TestRun` |
| `ListProg$mergesortn_tail_ind` | `ListProg.mergesortn_tail_ind_thm` | `CakeML.Basis.ListProg` |
| `ListProg$mergesortn_tail_side` | `ListProg.mergesortn_tail_side_thm` | `CakeML.Basis.ListProg` |
| `IntProg$num_to_chars_side` | `IntProg.num_to_chars_side_thm` | `CakeML.Basis.IntProg` |
| `PrettyPrinterProg$escape_str_app_list_side` | `PrettyPrinterProg.escape_str_app_list_side_thm` | `CakeML.Basis.PrettyPrinterProg` |

The monadic overloads expand to `ml_monadBase.st_ex_bind`, `st_ex_ignore_bind` for both sequencing forms, and `st_ex_return`. The oracle overload supplies the getter and setter of `ptr_state.oracle` to `Mptr_eq`. The exception examples differ in arity. In `exceptionProg` the exception carries a string and the handler takes that string. In `exception_arity_testProg` both the raising computation and recovery computation take no payload. The existing names `HOL.abs`, `ml_translator.CONTAINER`, `semanticPrimitives.state` and `ml_monadBase.M` remain directly usable.

The following details supersede the earlier simplifications of generated side conditions. The list mergesort predicate follows both recursive calls with decreasing length parameter. Decimal conversion uses lexicographic order on the unprocessed high digits, current block and a final counter. When the high digits are zero, the final counter distinguishes a block reload from processing a digit. Escaping recurses on the remaining string length, with the index bounds in the predicate. Vector collation requires nonempty element types for both vectors. The vector and string wrappers, integer parsers, map and set glue, and test_run.f11_side retain their branch conditions or recursive calls.

In `CakeML.Prelude.BalancedMap`, `balanced_map.compare` applies `HOL.list_compare` with `HOL.pair_compare` to the two ascending traversals, as in the saved MapProg closure. The ordering ignores cached sizes. The earlier source gap for the invariant, constants and behavior outside the invariant remains open.

### Milestone 6 type instances and final counts

The root import supplies `Nonempty` for each of the 35 mapped types, including the `float64` abbreviation. Keep `[Nonempty α]` for arbitrary HOL4 type variables where required by a term. For example, `HOL.EL i buckets` can now use the instance from `CakeML.Basis.Pure.Mlmap` directly. The instance is a proof of existence. It leaves the value of `HOL.ARB` and the behavior of out-of-range indexing unchanged.

The table includes the additional overloads above. The first count covers definition, datatype and inductive blocks in TARGETS.tsv. The second covers constants, constructors and types in NAMES.tsv, including generated declarations. A module with zero in the second column of counts has only theorem targets. Lean instances do not add HOL4 names.

| Module | Source blocks | Mapped declarations |
|---|---:|---:|
| `CakeML.Translator.StdPrelude` | 1 | 83 |
| `CakeML.Characteristic.CfDiv` | 24 | 32 |
| `CakeML.Basis.Pure.Mloption` | 6 | 6 |
| `CakeML.Basis.RuntimeProg` | 3 | 23 |
| `CakeML.Basis.OptionProg` | 0 | 38 |
| `CakeML.Basis.ListProg` | 5 | 192 |
| `CakeML.Basis.VectorProg` | 0 | 112 |
| `CakeML.Basis.StringProg` | 0 | 169 |
| `CakeML.Basis.MlbasicsProg` | 6 | 104 |
| `CakeML.Basis.IntProg` | 0 | 127 |
| `CakeML.Basis.Pure.Mlprettyprinter` | 35 | 46 |
| `CakeML.Basis.PrettyPrinterProg` | 5 | 134 |
| `CakeML.Basis.Pure.Mlrat` | 7 | 13 |
| `CakeML.Basis.RatProg` | 19 | 93 |
| `CakeML.Basis.CharProg` | 2 | 68 |
| `CakeML.Basis.Word64Prog` | 1 | 76 |
| `CakeML.Basis.Word8Prog` | 0 | 77 |
| `CakeML.Basis.Word8ArrayProg` | 0 | 28 |
| `CakeML.Basis.ArrayProg` | 0 | 94 |
| `CakeML.Basis.Word8ArrayProof` | 1 | 1 |
| `CakeML.Basis.ArrayProof` | 0 | 0 |
| `CakeML.Basis.MapProg` | 1 | 205 |
| `CakeML.Basis.Pure.Mlset` | 19 | 25 |
| `CakeML.Basis.SetProg` | 0 | 172 |
| `CakeML.Basis.HashtableProg` | 1 | 30 |
| `CakeML.Basis.CommandLineProg` | 0 | 14 |
| `CakeML.Characteristic.CfLetAuto` | 4 | 4 |
| `CakeML.Characteristic.CfMain` | 1 | 1 |
| `CakeML.Translator.Monadic.MlMonadTranslator` | 19 | 23 |
| `CakeML.Translator.Monadic.CfMonad` | 0 | 0 |
| `CakeML.Basis.ClFFI` | 6 | 7 |
| `CakeML.Basis.CommandLineProof` | 4 | 4 |
| `CakeML.Basis.DoubleProg` | 24 | 208 |
| `CakeML.Basis.DoubleFFI` | 14 | 37 |
| `CakeML.Basis.Pure.Mlmap` | 29 | 38 |
| `CakeML.Basis.HashtableProof` | 10 | 10 |
| `CakeML.Basis.ListProof` | 0 | 0 |
| `CakeML.Basis.RuntimeFFI` | 4 | 4 |
| `CakeML.Basis.RuntimeProof` | 1 | 1 |
| `CakeML.Translator.Monadic.Examples.ArrayGlobalStateProg` | 12 | 229 |
| `CakeML.Translator.Monadic.Examples.ArrayLocalStateProg` | 32 | 353 |
| `CakeML.Translator.Monadic.Examples.AssertShapeProg` | 2 | 40 |
| `CakeML.Translator.Monadic.Examples.ExceptionProg` | 4 | 39 |
| `CakeML.Translator.Monadic.Examples.ExceptionArityTestProg` | 9 | 67 |
| `CakeML.Translator.Monadic.Examples.FloydWarshallProg` | 14 | 99 |
| `CakeML.Translator.Monadic.MlMonadOracle` | 5 | 5 |
| `CakeML.Translator.Monadic.Examples.MonadicArraySearchProg` | 5 | 50 |
| `CakeML.Translator.Monadic.Examples.MonadicDoubleArgProg` | 5 | 39 |
| `CakeML.Translator.Monadic.Examples.MonadicPtrEq` | 4 | 25 |
| `CakeML.Translator.Monadic.Examples.PolyArraySortProg` | 11 | 103 |
| `CakeML.Translator.Monadic.Examples.RefStateProg` | 6 | 45 |
| `CakeML.Translator.Monadic.Examples.RunProg` | 15 | 77 |
| `CakeML.Translator.Monadic.Examples.TestAssumProg` | 11 | 99 |
| `CakeML.Translator.Monadic.Examples.TestPrecondProg` | 18 | 162 |
| `CakeML.Translator.Monadic.Examples.TestRun` | 32 | 149 |
| **Total** | **437** | **3880** |

The 105 library rows are counted separately. They cover `LazyAppend` (1), `RatBasis` and its arithmetic mappings (34), `ConcatWords` (1), `BalancedMap` (58), `BasisSizes` (1) and `BasisOperations` (10).

The saved `MapProg` closures test the heavier cached size with strict greater-than against `delta` times the other size. Within the rotation, the test for a single rotation uses strict less-than against `ratio` times the outer size. In the two-nonempty-child branch a missing grandchild on the overweight side returns `Tip`. For `trim_help_middle`, the lower-bound test precedes the upper-bound test, including for overlapping exclusions. In `fromList` the right fold makes the first occurrence of a duplicate key win. These branch checks leave the earlier library source gap open.
