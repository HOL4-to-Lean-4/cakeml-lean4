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
