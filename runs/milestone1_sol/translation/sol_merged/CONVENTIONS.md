# CakeML Lean conventions

## Names and modules

Import the relevant theory modules from `MODULES.tsv`, or import `CakeML` for the whole milestone. Each theory uses the HOL4 namespace. The namespace theory is opened as `open «namespace»` or qualified with `«namespace».` in Lean syntax. The corresponding names in TSV use the kernel spelling `namespace.`.

Open only the namespaces needed by the statement. Qualify duplicate constructor names by datatype, for example `ast.lit.Char`, `tokens.token.CharT`, `ast.locs.Locs` and `location.locs.Locs`. HOL4 record literals use Lean structure literals and updates, or the mapped constructor and field functions. The generated `*_CASE` functions accept the scrutinee before their branches. Constructor order follows HOL4. The generated sizes measure the HOL4 constructor sizes, including its field sizes. Lean `sizeOf` is a separate termination measure. The `*_CONS` arguments use right-associated sums of constructor payloads, with right-associated products and `Unit` for nullary payloads. Nonrecursive datatype representations use the same sums and products for `*_ABS` and `*_REP`.

`NAMES.tsv` contains the exported identifiers, their Lean declaration kinds and the library mappings. A dash in a theorem row denotes a statement reserved for stage 2. Resolve shared HOL4 spellings using the declaration kind. In particular, `fpSem$fp_cmp` denotes both a datatype and the expression comparison function, and `semantics$semantics` denotes both the result type and the top-level function.

## HOL4 types

| HOL4 | Lean | Module |
| --- | --- | --- |
| `num`, `int`, `unit` | `Nat`, `Int`, `Unit` | Lean core |
| `bool` | `Prop` for predicates, `Bool` for stored data such as `Loc` flags and oracles | Lean core |
| `'a list`, `'a option`, `'a # 'b`, `'a + 'b` | `List α`, `Option α`, `α × β`, `Sum α β` | Lean core |
| `char`, `string` | `string.char = UInt8`, `string.string = List UInt8` | `CakeML.Prelude.Hol` |
| `mlstring` | `mlstring.mlstring`, a byte list wrapped by `mlstring.mlstring.implode` | `CakeML.Basis.Pure.Mlstring` |
| `modN`, `varN`, `conN`, `typeN`, `tvarN` | Aliases of `mlstring.mlstring` in `ast` | `CakeML.Semantics.Ast` |
| `word8`, `word64`, `:'a word` | `BitVec 8`, `BitVec 64`, `BitVec w` with `w` the HOL4 width | Lean core |
| `ordering` | `Ordering` | Lean core |
| `'a set` | `pred_set.Set α = α → Prop` | `CakeML.Prelude.Hol` |
| `('a,'b) fmap` | `finite_map.fmap α β`, a function into `Option β` with a finite-support proof | `CakeML.Prelude.Maps` |
| `'a spt` | `sptree.spt α` | `CakeML.Prelude.Maps` |
| `num_set`, `'a num_map` | `misc.num_set`, `misc.num_map α` | `CakeML.Misc.Misc` |
| `'a llist` | `llist.llist α`, an indexed option-valued sequence whose missing entries remain missing thereafter | `CakeML.Prelude.Hol` |
| `(α,β) id`, `(α,β,γ) namespace` | `«namespace».id α β`, `«namespace».«namespace» α β γ` | `CakeML.Semantics.Namespace` |
| `(α,β) alist` | `«namespace».alist α β` | `CakeML.Semantics.Namespace` |
| `('a,'b,'c) parsetree`, `'a inf` | `grammar.parsetree α β γ`, `grammar.inf α = Sum α Nat` | `CakeML.Prelude.Grammar` |
| `NT`, `mlptree`, local `ptree` in parse-tree conversion | `gram.NT` for nonterminals and `gram.mlptree` for both tree aliases | `CakeML.Semantics.Gram` |
| `type_def` | `ast.type_def` | `CakeML.Semantics.Ast` |
| `M` in parse-tree conversion | `cmlPtreeConversion.M` | `CakeML.Semantics.CmlPtreeConversion` |
| `type_ident`, `tenv_abbrev`, `tenv_ctor`, `tenv_val` | The corresponding aliases in `typeSystem` | `CakeML.Semantics.TypeSystem` |
| `tenv_store`, `ctMap` | The corresponding aliases in `typeSoundInvariants` | `CakeML.Semantics.Proofs.TypeSoundInvariants` |
| `oracle_function`, `oracle` | The corresponding aliases in `ffi` | `CakeML.Semantics.Ffi.Ffi` |
| `env_ctor`, `env_val`, `store`, `store_ffi` | The corresponding aliases in `semanticPrimitives` | `CakeML.Semantics.SemanticPrimitives` |

HOL4 type variables range over inhabited types. Functions that need an element of a type, including the image of `ARB` and unguarded destructors, request `Nonempty α`. Use the corresponding hypothesis in explicit type-polymorphic statements. For a general HOL4 word type, quantify over a positive width `w` and translate its type index `dimindex (:'a)` as `w` and `dimword (:'a)` as `words.dimword w`. When a statement uses `dimindex` on a Lean type directly, use `fcp.dimindex α`. Use the existing fixed-width types for concrete words. Set and map equality is extensional. Association lists and namespace binding lists retain order and duplicates. `alist_to_fmap` keeps the first occurrence of a key and `FUPDATE_LIST` applies updates from left to right.

## Terms and overloads

- Use Lean equality and propositional connectives. Interpret Boolean-valued runtime fields through equality with `true` when they appear as propositions. A predicate passed to a Boolean filter can use `decide`, or use `list.FILTER` for a predicate directly.
- Use `mlstring.ofString "text"` for ASCII `«text»` literals and `mlstring.mlstring.implode` for exact byte lists. HOL4 plain string literals denote lists of byte codes. Lean `String` is used by the literal conversion helper. The concatenation and string-order overloads in the HOL4 script use `mlstring.strcat`, `mlstring.mlstring_lt`, `mlstring.mlstring_le`, `mlstring.mlstring_gt` and `mlstring.mlstring_ge`. Lean `<` and `≤` on `mlstring` use those instances. HOL4 `strlit`, `toString` on a byte and `flip_ord` map to `mlstring.strlit`, `mlstring.toString` and `mlstring.flip_ord`.
- Use `ast.Var` for HOL4’s overload of `Ident`, `gram.mkNT`, `gram.NN`, and `gram.TK` for the grammar overloads, and `semanticPrimitives.extend_dec_env` for `+++`. `misc.LLOOKUP` and `misc.UPDATE_LIST` implement the corresponding list lookup and `=++` update overloads. `semanticPrimitivesProps.SFV` implements the short free-variable set in that theory.
- Parse-tree conversion uses `Option.bind`, `option.OPTION_MAP`, `option.OPTION_GUARD` and `option.OPTION_CHOICE`. The local `lift` overload maps to `option.OPTION_MAP`, and `f ' a` maps to `a.bind f`. HOL4 `some x. P x` maps to `option.someSuch` and `@x. P x` maps to `bool.SELECT`. Translate `mlstring`’s local `size_limit` as `2048 : Nat`.
- Predicate sets use Lean `∈` and `∅`. Use the named `pred_set` operations for union, intersection, set difference, subset, images and disjointness. Use `List.IsPrefix` for the list-prefix predicate, `list.LLEX` for HOL4’s list lexicographic relation and `Prod.map` for `##`. `sorting.PARTITION` accumulates lists in reverse input order, while `mllist.partition` restores input order. Preserve order and multiplicity when translating a list to a list operation.
- `cardinalityCore.cardleq` means there is an injection between the two predicate sets. `pair.pair_CASE`, `list.list_CASE` and `option.option_CASE` take the scrutinee before the branches. `comparison.good_cmp` allows comparators that identify distinct elements, and `toto.TO_of_LinearOrder` tests equality before consulting the order relation.
- `sptree.fromAList` selects the first occurrence of a key. The traversal in `sptree.toAList` uses the HOL4 index strides and accumulator order. `sptree.toSortedAList` sorts those entries by key, using the saved membership and strict ordering properties of the HOL4 function.
- `sptree.subspt` means inclusion of the key-value lookups. `sptree.delete` follows the HOL4 tree-shape equations, including deletion of a value at the root of a `BS` node.
- Natural-number subtraction truncates at zero. Natural `DIV` and `MOD` use `Nat.div` and `Nat.mod`, with `a DIV 0 = 0` and `a MOD 0 = a`. HOL4 integer `Num` is magnitude and maps to `Int.natAbs`. Use `integer.int_div` and `integer.int_mod` for floor division and its residual, and `integer.int_quot` and `integer.int_rem` for truncation toward zero and its residual. Use the named integer operations when the divisor can be zero.
- `ASCIInumbers.s2n` takes each decoded digit modulo the supplied base, following `numposrep$l2n`. For base zero, a nonempty input therefore gives the decoded value of its last digit. `bitstring.v2w` takes bits in most-significant-first order. Use `words.word_lo` and `words.word_ls` for HOL4’s unsigned word comparisons.
- Floating-point values are binary64 words. `CakeML.Prelude.MachineIeee` implements exact rational intermediates for the arithmetic operations and derives square-root rounding by comparing squared candidates. Quiet NaNs use Hilbert choice with a predicate on the result for the supplied operation. `fpSem.fix_NaN` is the source-level normalization.
- Write HOL4 `type_v tvs ctMap tenvS v t` as `typeSoundInvariants.type_v ctMap tenvS tvs v t`. The relation uses a length condition plus pointwise typing of zipped lists for recursive list premises. Its closure rules use `nsAll2` at the always-true value relation to cover the two domains, with a separate recursive typing premise wherever both lookups succeed. Its rules form a strictly positive inductive relation.
- Recursive definitions use Lean structural recursion or proved decreasing measures. The evaluator uses a lexicographic measure on the HOL4 clock and source size. Parse-tree conversion decreases with the size of the subtree. The public functions retain the HOL4 argument lists.

## Unspecified values

`ALLOW_OPAQUE.txt` gives the exact Lean names used for values that lack specifying equations in HOL4. `bool.ARB` retains the polymorphic arbitrary value. The list and option destructors hide the results for empty inputs. `EL` above the end of a list uses the same result as `HD []`. Finite-map application outside its domain uses the result of `OUTL (INR ())`. `FUN_FMAP` and `CARD` reserve unspecified values for infinite sets. `SUM_IMAGE` and `SUM_SET` use `ARB` for infinite sets, following `ITSET`. `MAP_KEYS` always maps the domain by the supplied function. If the function fails to be injective on that domain, HOL4 specifies only the new domain, and `finite_map.mapKeysCollision` supplies unspecified values there. `SEG` at positive length on an empty list is unspecified. The fallback for `LEAST` with an empty predicate is unspecified.

`CHR` above 255, `LOG2 0`, positional field operations on `UNKNOWNpt` or `EOFpt`, integer operations with zero divisors, and numeric enumeration decoders outside their ranges use the listed opaque values. The `fp_top` enum has one element, so its decoder is fully determined. Runtime literal extractors and `dest_Refv` have opaque results on other constructor shapes. The saved equations for `FV` omit `Open`, and those for `FV_dec` omit `Dmod`, `Dlocal`, `Denv` and `Dopen`. `type_def_to_ctMap` has no equation for its unmatched empty-list cases.

## Names that differ

| HOL4 | Lean | Module |
| --- | --- | --- |
| `misc$Nil` | `misc.app_list.Nil` | `CakeML.Misc.Misc` |
| `misc$List` | `misc.app_list.List` | `CakeML.Misc.Misc` |
| `misc$Append` | `misc.app_list.Append` | `CakeML.Misc.Misc` |
| `namespace$Short` | `namespace.id.Short` | `CakeML.Semantics.Namespace` |
| `namespace$Long` | `namespace.id.Long` | `CakeML.Semantics.Namespace` |
| `namespace$Bind` | `namespace.namespace.Bind` | `CakeML.Semantics.Namespace` |
| `mlstring$implode` | `mlstring.mlstring.implode` | `CakeML.Basis.Pure.Mlstring` |
| `mlstring$Small` | `mlstring.app_list_ann.Small` | `CakeML.Basis.Pure.Mlstring` |
| `mlstring$BigList` | `mlstring.app_list_ann.BigList` | `CakeML.Basis.Pure.Mlstring` |
| `mlstring$BigAppend` | `mlstring.app_list_ann.BigAppend` | `CakeML.Basis.Pure.Mlstring` |
| `tokens$WordT` | `tokens.token.WordT` | `CakeML.Semantics.Tokens` |
| `tokens$WithtypeT` | `tokens.token.WithtypeT` | `CakeML.Semantics.Tokens` |
| `tokens$WithT` | `tokens.token.WithT` | `CakeML.Semantics.Tokens` |
| `tokens$WhitespaceT` | `tokens.token.WhitespaceT` | `CakeML.Semantics.Tokens` |
| `tokens$WhileT` | `tokens.token.WhileT` | `CakeML.Semantics.Tokens` |
| `tokens$WhereT` | `tokens.token.WhereT` | `CakeML.Semantics.Tokens` |
| `tokens$ValT` | `tokens.token.ValT` | `CakeML.Semantics.Tokens` |
| `tokens$UnderbarT` | `tokens.token.UnderbarT` | `CakeML.Semantics.Tokens` |
| `tokens$TyvarT` | `tokens.token.TyvarT` | `CakeML.Semantics.Tokens` |
| `tokens$TypeT` | `tokens.token.TypeT` | `CakeML.Semantics.Tokens` |
| `tokens$ThenT` | `tokens.token.ThenT` | `CakeML.Semantics.Tokens` |
| `tokens$SymbolT` | `tokens.token.SymbolT` | `CakeML.Semantics.Tokens` |
| `tokens$StructureT` | `tokens.token.StructureT` | `CakeML.Semantics.Tokens` |
| `tokens$StructT` | `tokens.token.StructT` | `CakeML.Semantics.Tokens` |
| `tokens$StringT` | `tokens.token.StringT` | `CakeML.Semantics.Tokens` |
| `tokens$StarT` | `tokens.token.StarT` | `CakeML.Semantics.Tokens` |
| `tokens$SignatureT` | `tokens.token.SignatureT` | `CakeML.Semantics.Tokens` |
| `tokens$SigT` | `tokens.token.SigT` | `CakeML.Semantics.Tokens` |
| `tokens$SharingT` | `tokens.token.SharingT` | `CakeML.Semantics.Tokens` |
| `tokens$SemicolonT` | `tokens.token.SemicolonT` | `CakeML.Semantics.Tokens` |
| `tokens$SealT` | `tokens.token.SealT` | `CakeML.Semantics.Tokens` |
| `tokens$RparT` | `tokens.token.RparT` | `CakeML.Semantics.Tokens` |
| `tokens$RecT` | `tokens.token.RecT` | `CakeML.Semantics.Tokens` |
| `tokens$RealT` | `tokens.token.RealT` | `CakeML.Semantics.Tokens` |
| `tokens$RbrackT` | `tokens.token.RbrackT` | `CakeML.Semantics.Tokens` |
| `tokens$RbraceT` | `tokens.token.RbraceT` | `CakeML.Semantics.Tokens` |
| `tokens$RaiseT` | `tokens.token.RaiseT` | `CakeML.Semantics.Tokens` |
| `tokens$REPLIDT` | `tokens.token.REPLIDT` | `CakeML.Semantics.Tokens` |
| `tokens$OrelseT` | `tokens.token.OrelseT` | `CakeML.Semantics.Tokens` |
| `tokens$OpenT` | `tokens.token.OpenT` | `CakeML.Semantics.Tokens` |
| `tokens$OpT` | `tokens.token.OpT` | `CakeML.Semantics.Tokens` |
| `tokens$OfT` | `tokens.token.OfT` | `CakeML.Semantics.Tokens` |
| `tokens$NewlineT` | `tokens.token.NewlineT` | `CakeML.Semantics.Tokens` |
| `tokens$Mod` | `tokens.path.Mod` | `CakeML.Semantics.Tokens` |
| `tokens$LparT` | `tokens.token.LparT` | `CakeML.Semantics.Tokens` |
| `tokens$LongidT` | `tokens.token.LongidT` | `CakeML.Semantics.Tokens` |
| `tokens$LocalT` | `tokens.token.LocalT` | `CakeML.Semantics.Tokens` |
| `tokens$LexErrorT` | `tokens.token.LexErrorT` | `CakeML.Semantics.Tokens` |
| `tokens$LetT` | `tokens.token.LetT` | `CakeML.Semantics.Tokens` |
| `tokens$LbrackT` | `tokens.token.LbrackT` | `CakeML.Semantics.Tokens` |
| `tokens$LbraceT` | `tokens.token.LbraceT` | `CakeML.Semantics.Tokens` |
| `tokens$IntT` | `tokens.token.IntT` | `CakeML.Semantics.Tokens` |
| `tokens$IncludeT` | `tokens.token.IncludeT` | `CakeML.Semantics.Tokens` |
| `tokens$InT` | `tokens.token.InT` | `CakeML.Semantics.Tokens` |
| `tokens$IfT` | `tokens.token.IfT` | `CakeML.Semantics.Tokens` |
| `tokens$HexintT` | `tokens.token.HexintT` | `CakeML.Semantics.Tokens` |
| `tokens$HashT` | `tokens.token.HashT` | `CakeML.Semantics.Tokens` |
| `tokens$HandleT` | `tokens.token.HandleT` | `CakeML.Semantics.Tokens` |
| `tokens$FunT` | `tokens.token.FunT` | `CakeML.Semantics.Tokens` |
| `tokens$FnT` | `tokens.token.FnT` | `CakeML.Semantics.Tokens` |
| `tokens$FFIT` | `tokens.token.FFIT` | `CakeML.Semantics.Tokens` |
| `tokens$ExceptionT` | `tokens.token.ExceptionT` | `CakeML.Semantics.Tokens` |
| `tokens$EqualsT` | `tokens.token.EqualsT` | `CakeML.Semantics.Tokens` |
| `tokens$EqtypeT` | `tokens.token.EqtypeT` | `CakeML.Semantics.Tokens` |
| `tokens$EndT` | `tokens.token.EndT` | `CakeML.Semantics.Tokens` |
| `tokens$End` | `tokens.path.End` | `CakeML.Semantics.Tokens` |
| `tokens$ElseT` | `tokens.token.ElseT` | `CakeML.Semantics.Tokens` |
| `tokens$DotsT` | `tokens.token.DotsT` | `CakeML.Semantics.Tokens` |
| `tokens$DatatypeT` | `tokens.token.DatatypeT` | `CakeML.Semantics.Tokens` |
| `tokens$DarrowT` | `tokens.token.DarrowT` | `CakeML.Semantics.Tokens` |
| `tokens$CommaT` | `tokens.token.CommaT` | `CakeML.Semantics.Tokens` |
| `tokens$ColonT` | `tokens.token.ColonT` | `CakeML.Semantics.Tokens` |
| `tokens$CharT` | `tokens.token.CharT` | `CakeML.Semantics.Tokens` |
| `tokens$CaseT` | `tokens.token.CaseT` | `CakeML.Semantics.Tokens` |
| `tokens$BarT` | `tokens.token.BarT` | `CakeML.Semantics.Tokens` |
| `tokens$AsT` | `tokens.token.AsT` | `CakeML.Semantics.Tokens` |
| `tokens$ArrowT` | `tokens.token.ArrowT` | `CakeML.Semantics.Tokens` |
| `tokens$AndalsoT` | `tokens.token.AndalsoT` | `CakeML.Semantics.Tokens` |
| `tokens$AndT` | `tokens.token.AndT` | `CakeML.Semantics.Tokens` |
| `tokens$AlphaT` | `tokens.token.AlphaT` | `CakeML.Semantics.Tokens` |
| `ast$XorAw8Str_unsafe` | `ast.op.XorAw8Str_unsafe` | `CakeML.Semantics.Ast` |
| `ast$Xor` | `ast.arith.Xor` | `CakeML.Semantics.Ast` |
| `ast$WordT` | `ast.prim_type.WordT` | `CakeML.Semantics.Ast` |
| `ast$Word8` | `ast.lit.Word8` | `CakeML.Semantics.Ast` |
| `ast$Word64` | `ast.lit.Word64` | `CakeML.Semantics.Ast` |
| `ast$W8` | `ast.word_size.W8` | `CakeML.Semantics.Ast` |
| `ast$W64` | `ast.word_size.W64` | `CakeML.Semantics.Ast` |
| `ast$Vsub_unsafe` | `ast.op.Vsub_unsafe` | `CakeML.Semantics.Ast` |
| `ast$Vsub` | `ast.op.Vsub` | `CakeML.Semantics.Ast` |
| `ast$Vlength` | `ast.op.Vlength` | `CakeML.Semantics.Ast` |
| `ast$VfromList` | `ast.op.VfromList` | `CakeML.Semantics.Ast` |
| `ast$UpdateThunk` | `ast.thunk_op.UpdateThunk` | `CakeML.Semantics.Ast` |
| `ast$UnsafeIndexTest` | `ast.op.UnsafeIndexTest` | `CakeML.Semantics.Ast` |
| `ast$UnsafeIndexArith` | `ast.op.UnsafeIndexArith` | `CakeML.Semantics.Ast` |
| `ast$TupleA` | `ast.shape_assert.TupleA` | `CakeML.Semantics.Ast` |
| `ast$TowardsZero` | `ast.div_round.TowardsZero` | `CakeML.Semantics.Ast` |
| `ast$ThunkOp` | `ast.op.ThunkOp` | `CakeML.Semantics.Ast` |
| `ast$Test` | `ast.op.Test` | `CakeML.Semantics.Ast` |
| `ast$Tannot` | `ast.exp.Tannot` | `CakeML.Semantics.Ast` |
| `ast$Sub` | `ast.arith.Sub` | `CakeML.Semantics.Ast` |
| `ast$Strsub_unsafe` | `ast.op.Strsub_unsafe` | `CakeML.Semantics.Ast` |
| `ast$Strsub` | `ast.op.Strsub` | `CakeML.Semantics.Ast` |
| `ast$Strlen` | `ast.op.Strlen` | `CakeML.Semantics.Ast` |
| `ast$Strcat` | `ast.op.Strcat` | `CakeML.Semantics.Ast` |
| `ast$StrT` | `ast.prim_type.StrT` | `CakeML.Semantics.Ast` |
| `ast$StrScanNeq` | `ast.op.StrScanNeq` | `CakeML.Semantics.Ast` |
| `ast$StrScanEq` | `ast.op.StrScanEq` | `CakeML.Semantics.Ast` |
| `ast$StrLit` | `ast.lit.StrLit` | `CakeML.Semantics.Ast` |
| `ast$Sqrt` | `ast.arith.Sqrt` | `CakeML.Semantics.Ast` |
| `ast$Shift` | `ast.arith.Shift` | `CakeML.Semantics.Ast` |
| `ast$RoundDown` | `ast.div_round.RoundDown` | `CakeML.Semantics.Ast` |
| `ast$Ror` | `ast.shift.Ror` | `CakeML.Semantics.Ast` |
| `ast$Raise` | `ast.exp.Raise` | `CakeML.Semantics.Ast` |
| `ast$Pvar` | `ast.pat.Pvar` | `CakeML.Semantics.Ast` |
| `ast$PtrEq` | `ast.op.PtrEq` | `CakeML.Semantics.Ast` |
| `ast$Ptannot` | `ast.pat.Ptannot` | `CakeML.Semantics.Ast` |
| `ast$PrimA` | `ast.shape_assert.PrimA` | `CakeML.Semantics.Ast` |
| `ast$Pref` | `ast.pat.Pref` | `CakeML.Semantics.Ast` |
| `ast$PolyCompare` | `ast.op.PolyCompare` | `CakeML.Semantics.Ast` |
| `ast$Plit` | `ast.pat.Plit` | `CakeML.Semantics.Ast` |
| `ast$Pcon` | `ast.pat.Pcon` | `CakeML.Semantics.Ast` |
| `ast$Pas` | `ast.pat.Pas` | `CakeML.Semantics.Ast` |
| `ast$Pany` | `ast.pat.Pany` | `CakeML.Semantics.Ast` |
| `ast$Orelse` | `ast.lop.Orelse` | `CakeML.Semantics.Ast` |
| `ast$Or` | `ast.arith.Or` | `CakeML.Semantics.Ast` |
| `ast$Opref` | `ast.op.Opref` | `CakeML.Semantics.Ast` |
| `ast$Open` | `ast.exp.Open` | `CakeML.Semantics.Ast` |
| `ast$Opderef` | `ast.op.Opderef` | `CakeML.Semantics.Ast` |
| `ast$Opassign` | `ast.op.Opassign` | `CakeML.Semantics.Ast` |
| `ast$Opapp` | `ast.op.Opapp` | `CakeML.Semantics.Ast` |
| `ast$NotEvaluated` | `ast.thunk_mode.NotEvaluated` | `CakeML.Semantics.Ast` |
| `ast$Not` | `ast.arith.Not` | `CakeML.Semantics.Ast` |
| `ast$NoLocs` | `ast.locs.NoLocs` | `CakeML.Semantics.Ast` |
| `ast$Neg` | `ast.arith.Neg` | `CakeML.Semantics.Ast` |
| `ast$Mul` | `ast.arith.Mul` | `CakeML.Semantics.Ast` |
| `ast$Mod` | `ast.arith.Mod` | `CakeML.Semantics.Ast` |
| `ast$Mat` | `ast.exp.Mat` | `CakeML.Semantics.Ast` |
| `ast$Lt` | `ast.opb.Lt` | `CakeML.Semantics.Ast` |
| `ast$Lsr` | `ast.shift.Lsr` | `CakeML.Semantics.Ast` |
| `ast$Lsl` | `ast.shift.Lsl` | `CakeML.Semantics.Ast` |
| `ast$Log` | `ast.exp.Log` | `CakeML.Semantics.Ast` |
| `ast$Locs` | `ast.locs.Locs` | `CakeML.Semantics.Ast` |
| `ast$Lit` | `ast.exp.Lit` | `CakeML.Semantics.Ast` |
| `ast$ListAppend` | `ast.op.ListAppend` | `CakeML.Semantics.Ast` |
| `ast$ListA` | `ast.shape_assert.ListA` | `CakeML.Semantics.Ast` |
| `ast$Letrec` | `ast.exp.Letrec` | `CakeML.Semantics.Ast` |
| `ast$Let` | `ast.exp.Let` | `CakeML.Semantics.Ast` |
| `ast$Leq` | `ast.opb.Leq` | `CakeML.Semantics.Ast` |
| `ast$Lannot` | `ast.exp.Lannot` | `CakeML.Semantics.Ast` |
| `ast$IntT` | `ast.prim_type.IntT` | `CakeML.Semantics.Ast` |
| `ast$IntLit` | `ast.lit.IntLit` | `CakeML.Semantics.Ast` |
| `ast$Implode` | `ast.op.Implode` | `CakeML.Semantics.Ast` |
| `ast$If` | `ast.exp.If` | `CakeML.Semantics.Ast` |
| `ast$Ident` | `ast.exp.Ident` | `CakeML.Semantics.Ast` |
| `ast$Handle` | `ast.exp.Handle` | `CakeML.Semantics.Ast` |
| `ast$Gt` | `ast.opb.Gt` | `CakeML.Semantics.Ast` |
| `ast$Geq` | `ast.opb.Geq` | `CakeML.Semantics.Ast` |
| `ast$Fun` | `ast.exp.Fun` | `CakeML.Semantics.Ast` |
| `ast$FromTo` | `ast.op.FromTo` | `CakeML.Semantics.Ast` |
| `ast$ForceThunk` | `ast.thunk_op.ForceThunk` | `CakeML.Semantics.Ast` |
| `ast$Float64T` | `ast.prim_type.Float64T` | `CakeML.Semantics.Ast` |
| `ast$Float64` | `ast.lit.Float64` | `CakeML.Semantics.Ast` |
| `ast$FMA` | `ast.arith.FMA` | `CakeML.Semantics.Ast` |
| `ast$FFI` | `ast.op.FFI` | `CakeML.Semantics.Ast` |
| `ast$Explode` | `ast.op.Explode` | `CakeML.Semantics.Ast` |
| `ast$Evaluated` | `ast.thunk_mode.Evaluated` | `CakeML.Semantics.Ast` |
| `ast$Eval` | `ast.op.Eval` | `CakeML.Semantics.Ast` |
| `ast$Equality` | `ast.op.Equality` | `CakeML.Semantics.Ast` |
| `ast$Equal` | `ast.test.Equal` | `CakeML.Semantics.Ast` |
| `ast$Env_id` | `ast.op.Env_id` | `CakeML.Semantics.Ast` |
| `ast$Dtype` | `ast.dec.Dtype` | `CakeML.Semantics.Ast` |
| `ast$Dtabbrev` | `ast.dec.Dtabbrev` | `CakeML.Semantics.Ast` |
| `ast$Dopen` | `ast.dec.Dopen` | `CakeML.Semantics.Ast` |
| `ast$Dmod` | `ast.dec.Dmod` | `CakeML.Semantics.Ast` |
| `ast$Dlocal` | `ast.dec.Dlocal` | `CakeML.Semantics.Ast` |
| `ast$Dletrec` | `ast.dec.Dletrec` | `CakeML.Semantics.Ast` |
| `ast$Dlet` | `ast.dec.Dlet` | `CakeML.Semantics.Ast` |
| `ast$Div` | `ast.arith.Div` | `CakeML.Semantics.Ast` |
| `ast$Dexn` | `ast.dec.Dexn` | `CakeML.Semantics.Ast` |
| `ast$Denv` | `ast.dec.Denv` | `CakeML.Semantics.Ast` |
| `ast$CopyVecVec` | `ast.op.CopyVecVec` | `CakeML.Semantics.Ast` |
| `ast$CopyVecArr` | `ast.op.CopyVecArr` | `CakeML.Semantics.Ast` |
| `ast$CopyStrStr` | `ast.op.CopyStrStr` | `CakeML.Semantics.Ast` |
| `ast$CopyStrAw8` | `ast.op.CopyStrAw8` | `CakeML.Semantics.Ast` |
| `ast$CopyAw8Str` | `ast.op.CopyAw8Str` | `CakeML.Semantics.Ast` |
| `ast$CopyAw8Aw8` | `ast.op.CopyAw8Aw8` | `CakeML.Semantics.Ast` |
| `ast$CopyArrVec` | `ast.op.CopyArrVec` | `CakeML.Semantics.Ast` |
| `ast$CopyArrArr` | `ast.op.CopyArrArr` | `CakeML.Semantics.Ast` |
| `ast$ConsA` | `ast.shape_assert.ConsA` | `CakeML.Semantics.Ast` |
| `ast$ConfigGC` | `ast.op.ConfigGC` | `CakeML.Semantics.Ast` |
| `ast$Con` | `ast.exp.Con` | `CakeML.Semantics.Ast` |
| `ast$Compare` | `ast.test.Compare` | `CakeML.Semantics.Ast` |
| `ast$CharT` | `ast.prim_type.CharT` | `CakeML.Semantics.Ast` |
| `ast$Char` | `ast.lit.Char` | `CakeML.Semantics.Ast` |
| `ast$BoolT` | `ast.prim_type.BoolT` | `CakeML.Semantics.Ast` |
| `ast$Aw8update_unsafe` | `ast.op.Aw8update_unsafe` | `CakeML.Semantics.Ast` |
| `ast$Aw8updateBit_unsafe` | `ast.op.Aw8updateBit_unsafe` | `CakeML.Semantics.Ast` |
| `ast$Aw8updateBit` | `ast.op.Aw8updateBit` | `CakeML.Semantics.Ast` |
| `ast$Aw8update` | `ast.op.Aw8update` | `CakeML.Semantics.Ast` |
| `ast$Aw8sub_unsafe` | `ast.op.Aw8sub_unsafe` | `CakeML.Semantics.Ast` |
| `ast$Aw8subBit_unsafe` | `ast.op.Aw8subBit_unsafe` | `CakeML.Semantics.Ast` |
| `ast$Aw8subBit` | `ast.op.Aw8subBit` | `CakeML.Semantics.Ast` |
| `ast$Aw8sub` | `ast.op.Aw8sub` | `CakeML.Semantics.Ast` |
| `ast$Aw8length` | `ast.op.Aw8length` | `CakeML.Semantics.Ast` |
| `ast$Aw8alloc` | `ast.op.Aw8alloc` | `CakeML.Semantics.Ast` |
| `ast$Aw8ScanNeq` | `ast.op.Aw8ScanNeq` | `CakeML.Semantics.Ast` |
| `ast$Aw8ScanEq` | `ast.op.Aw8ScanEq` | `CakeML.Semantics.Ast` |
| `ast$Aupdate_unsafe` | `ast.op.Aupdate_unsafe` | `CakeML.Semantics.Ast` |
| `ast$Aupdate` | `ast.op.Aupdate` | `CakeML.Semantics.Ast` |
| `ast$Atvar` | `ast.ast_t.Atvar` | `CakeML.Semantics.Ast` |
| `ast$Attup` | `ast.ast_t.Attup` | `CakeML.Semantics.Ast` |
| `ast$Atfun` | `ast.ast_t.Atfun` | `CakeML.Semantics.Ast` |
| `ast$Atapp` | `ast.ast_t.Atapp` | `CakeML.Semantics.Ast` |
| `ast$Asub_unsafe` | `ast.op.Asub_unsafe` | `CakeML.Semantics.Ast` |
| `ast$Asub` | `ast.op.Asub` | `CakeML.Semantics.Ast` |
| `ast$Assert` | `ast.exp.Assert` | `CakeML.Semantics.Ast` |
| `ast$Asr` | `ast.shift.Asr` | `CakeML.Semantics.Ast` |
| `ast$Arith` | `ast.op.Arith` | `CakeML.Semantics.Ast` |
| `ast$App` | `ast.exp.App` | `CakeML.Semantics.Ast` |
| `ast$AnyA` | `ast.shape_assert.AnyA` | `CakeML.Semantics.Ast` |
| `ast$Andalso` | `ast.lop.Andalso` | `CakeML.Semantics.Ast` |
| `ast$And` | `ast.arith.And` | `CakeML.Semantics.Ast` |
| `ast$AltCompare` | `ast.test.AltCompare` | `CakeML.Semantics.Ast` |
| `ast$AllocThunk` | `ast.thunk_op.AllocThunk` | `CakeML.Semantics.Ast` |
| `ast$Alength` | `ast.op.Alength` | `CakeML.Semantics.Ast` |
| `ast$Add` | `ast.arith.Add` | `CakeML.Semantics.Ast` |
| `ast$Absolute` | `ast.arith.Absolute` | `CakeML.Semantics.Ast` |
| `ast$AallocFixed` | `ast.op.AallocFixed` | `CakeML.Semantics.Ast` |
| `ast$AallocEmpty` | `ast.op.AallocEmpty` | `CakeML.Semantics.Ast` |
| `ast$Aalloc` | `ast.op.Aalloc` | `CakeML.Semantics.Ast` |
| `ffi$recordtype.ffi_state.seldef.oracle_fupd` | `ffi.ffi_state.oracle_fupd` | `CakeML.Semantics.Ffi.Ffi` |
| `ffi$recordtype.ffi_state.seldef.oracle` | `ffi.ffi_state.oracle` | `CakeML.Semantics.Ffi.Ffi` |
| `ffi$recordtype.ffi_state.seldef.io_events_fupd` | `ffi.ffi_state.io_events_fupd` | `CakeML.Semantics.Ffi.Ffi` |
| `ffi$recordtype.ffi_state.seldef.io_events` | `ffi.ffi_state.io_events` | `CakeML.Semantics.Ffi.Ffi` |
| `ffi$recordtype.ffi_state.seldef.ffi_state_fupd` | `ffi.ffi_state.ffi_state_fupd` | `CakeML.Semantics.Ffi.Ffi` |
| `ffi$recordtype.ffi_state.seldef.ffi_state` | `ffi.ffi_state.ffi_state` | `CakeML.Semantics.Ffi.Ffi` |
| `ffi$recordtype.ffi_state` | `ffi.ffi_state.mk` | `CakeML.Semantics.Ffi.Ffi` |
| `ffi$Terminate` | `ffi.behaviour.Terminate` | `CakeML.Semantics.Ffi.Ffi` |
| `ffi$Success` | `ffi.outcome.Success` | `CakeML.Semantics.Ffi.Ffi` |
| `ffi$SharedMem` | `ffi.ffiname.SharedMem` | `CakeML.Semantics.Ffi.Ffi` |
| `ffi$Resource_limit_hit` | `ffi.outcome.Resource_limit_hit` | `CakeML.Semantics.Ffi.Ffi` |
| `ffi$Oracle_return` | `ffi.oracle_result.Oracle_return` | `CakeML.Semantics.Ffi.Ffi` |
| `ffi$Oracle_final` | `ffi.oracle_result.Oracle_final` | `CakeML.Semantics.Ffi.Ffi` |
| `ffi$MappedWrite` | `ffi.shmem_op.MappedWrite` | `CakeML.Semantics.Ffi.Ffi` |
| `ffi$MappedRead` | `ffi.shmem_op.MappedRead` | `CakeML.Semantics.Ffi.Ffi` |
| `ffi$IO_event` | `ffi.io_event.IO_event` | `CakeML.Semantics.Ffi.Ffi` |
| `ffi$Final_event` | `ffi.final_event.Final_event` | `CakeML.Semantics.Ffi.Ffi` |
| `ffi$Fail` | `ffi.behaviour.Fail` | `CakeML.Semantics.Ffi.Ffi` |
| `ffi$FFI_return` | `ffi.ffi_result.FFI_return` | `CakeML.Semantics.Ffi.Ffi` |
| `ffi$FFI_outcome` | `ffi.outcome.FFI_outcome` | `CakeML.Semantics.Ffi.Ffi` |
| `ffi$FFI_final` | `ffi.ffi_result.FFI_final` | `CakeML.Semantics.Ffi.Ffi` |
| `ffi$FFI_failed` | `ffi.ffi_outcome.FFI_failed` | `CakeML.Semantics.Ffi.Ffi` |
| `ffi$FFI_diverged` | `ffi.ffi_outcome.FFI_diverged` | `CakeML.Semantics.Ffi.Ffi` |
| `ffi$ExtCall` | `ffi.ffiname.ExtCall` | `CakeML.Semantics.Ffi.Ffi` |
| `ffi$Diverge` | `ffi.behaviour.Diverge` | `CakeML.Semantics.Ffi.Ffi` |
| `fpSem$fp_cmp` | `fpSem.fp_cmp_op` | `CakeML.Semantics.FpSem` |
| `fpSem$FP_Sub` | `fpSem.fp_bop.FP_Sub` | `CakeML.Semantics.FpSem` |
| `fpSem$FP_Sqrt` | `fpSem.fp_uop.FP_Sqrt` | `CakeML.Semantics.FpSem` |
| `fpSem$FP_Neg` | `fpSem.fp_uop.FP_Neg` | `CakeML.Semantics.FpSem` |
| `fpSem$FP_Mul` | `fpSem.fp_bop.FP_Mul` | `CakeML.Semantics.FpSem` |
| `fpSem$FP_LessEqual` | `fpSem.fp_cmp.FP_LessEqual` | `CakeML.Semantics.FpSem` |
| `fpSem$FP_Less` | `fpSem.fp_cmp.FP_Less` | `CakeML.Semantics.FpSem` |
| `fpSem$FP_GreaterEqual` | `fpSem.fp_cmp.FP_GreaterEqual` | `CakeML.Semantics.FpSem` |
| `fpSem$FP_Greater` | `fpSem.fp_cmp.FP_Greater` | `CakeML.Semantics.FpSem` |
| `fpSem$FP_Fma` | `fpSem.fp_top.FP_Fma` | `CakeML.Semantics.FpSem` |
| `fpSem$FP_Equal` | `fpSem.fp_cmp.FP_Equal` | `CakeML.Semantics.FpSem` |
| `fpSem$FP_Div` | `fpSem.fp_bop.FP_Div` | `CakeML.Semantics.FpSem` |
| `fpSem$FP_Add` | `fpSem.fp_bop.FP_Add` | `CakeML.Semantics.FpSem` |
| `fpSem$FP_Abs` | `fpSem.fp_uop.FP_Abs` | `CakeML.Semantics.FpSem` |
| `lexer_fun$WordS` | `lexer_fun.symbol.WordS` | `CakeML.Semantics.LexerFun` |
| `lexer_fun$StringS` | `lexer_fun.symbol.StringS` | `CakeML.Semantics.LexerFun` |
| `lexer_fun$OtherS` | `lexer_fun.symbol.OtherS` | `CakeML.Semantics.LexerFun` |
| `lexer_fun$NumberS` | `lexer_fun.symbol.NumberS` | `CakeML.Semantics.LexerFun` |
| `lexer_fun$LongS` | `lexer_fun.symbol.LongS` | `CakeML.Semantics.LexerFun` |
| `lexer_fun$FFIS` | `lexer_fun.symbol.FFIS` | `CakeML.Semantics.LexerFun` |
| `lexer_fun$ErrorS` | `lexer_fun.symbol.ErrorS` | `CakeML.Semantics.LexerFun` |
| `lexer_fun$CharS` | `lexer_fun.symbol.CharS` | `CakeML.Semantics.LexerFun` |
| `gram$nV` | `gram.MMLnonT.nV` | `CakeML.Semantics.Gram` |
| `gram$nUQTyOp` | `gram.MMLnonT.nUQTyOp` | `CakeML.Semantics.Gram` |
| `gram$nUQConstructorName` | `gram.MMLnonT.nUQConstructorName` | `CakeML.Semantics.Gram` |
| `gram$nTyvarN` | `gram.MMLnonT.nTyvarN` | `CakeML.Semantics.Gram` |
| `gram$nTypeName` | `gram.MMLnonT.nTypeName` | `CakeML.Semantics.Gram` |
| `gram$nTypeList2` | `gram.MMLnonT.nTypeList2` | `CakeML.Semantics.Gram` |
| `gram$nTypeList1` | `gram.MMLnonT.nTypeList1` | `CakeML.Semantics.Gram` |
| `gram$nTypeDec` | `gram.MMLnonT.nTypeDec` | `CakeML.Semantics.Gram` |
| `gram$nTypeAbbrevDec` | `gram.MMLnonT.nTypeAbbrevDec` | `CakeML.Semantics.Gram` |
| `gram$nType` | `gram.MMLnonT.nType` | `CakeML.Semantics.Gram` |
| `gram$nTyVarList` | `gram.MMLnonT.nTyVarList` | `CakeML.Semantics.Gram` |
| `gram$nTyOp` | `gram.MMLnonT.nTyOp` | `CakeML.Semantics.Gram` |
| `gram$nTopLevelDecs` | `gram.MMLnonT.nTopLevelDecs` | `CakeML.Semantics.Gram` |
| `gram$nTbaseList` | `gram.MMLnonT.nTbaseList` | `CakeML.Semantics.Gram` |
| `gram$nTbase` | `gram.MMLnonT.nTbase` | `CakeML.Semantics.Gram` |
| `gram$nStructure` | `gram.MMLnonT.nStructure` | `CakeML.Semantics.Gram` |
| `gram$nStructName` | `gram.MMLnonT.nStructName` | `CakeML.Semantics.Gram` |
| `gram$nSpecLineList` | `gram.MMLnonT.nSpecLineList` | `CakeML.Semantics.Gram` |
| `gram$nSpecLine` | `gram.MMLnonT.nSpecLine` | `CakeML.Semantics.Gram` |
| `gram$nSignatureValue` | `gram.MMLnonT.nSignatureValue` | `CakeML.Semantics.Gram` |
| `gram$nRelOps` | `gram.MMLnonT.nRelOps` | `CakeML.Semantics.Gram` |
| `gram$nPtuple` | `gram.MMLnonT.nPtuple` | `CakeML.Semantics.Gram` |
| `gram$nPcons` | `gram.MMLnonT.nPcons` | `CakeML.Semantics.Gram` |
| `gram$nPbaseList1` | `gram.MMLnonT.nPbaseList1` | `CakeML.Semantics.Gram` |
| `gram$nPbase` | `gram.MMLnonT.nPbase` | `CakeML.Semantics.Gram` |
| `gram$nPatternList` | `gram.MMLnonT.nPatternList` | `CakeML.Semantics.Gram` |
| `gram$nPattern` | `gram.MMLnonT.nPattern` | `CakeML.Semantics.Gram` |
| `gram$nPas` | `gram.MMLnonT.nPas` | `CakeML.Semantics.Gram` |
| `gram$nPapp` | `gram.MMLnonT.nPapp` | `CakeML.Semantics.Gram` |
| `gram$nPType` | `gram.MMLnonT.nPType` | `CakeML.Semantics.Gram` |
| `gram$nPTbase` | `gram.MMLnonT.nPTbase` | `CakeML.Semantics.Gram` |
| `gram$nPEsfx` | `gram.MMLnonT.nPEsfx` | `CakeML.Semantics.Gram` |
| `gram$nPEs` | `gram.MMLnonT.nPEs` | `CakeML.Semantics.Gram` |
| `gram$nPE` | `gram.MMLnonT.nPE` | `CakeML.Semantics.Gram` |
| `gram$nPConApp` | `gram.MMLnonT.nPConApp` | `CakeML.Semantics.Gram` |
| `gram$nOptionalSignatureAscription` | `gram.MMLnonT.nOptionalSignatureAscription` | `CakeML.Semantics.Gram` |
| `gram$nOptTypEqn` | `gram.MMLnonT.nOptTypEqn` | `CakeML.Semantics.Gram` |
| `gram$nOpID` | `gram.MMLnonT.nOpID` | `CakeML.Semantics.Gram` |
| `gram$nNonETopLevelDecs` | `gram.MMLnonT.nNonETopLevelDecs` | `CakeML.Semantics.Gram` |
| `gram$nMultOps` | `gram.MMLnonT.nMultOps` | `CakeML.Semantics.Gram` |
| `gram$nModPath` | `gram.MMLnonT.nModPath` | `CakeML.Semantics.Gram` |
| `gram$nListOps` | `gram.MMLnonT.nListOps` | `CakeML.Semantics.Gram` |
| `gram$nLetDecs` | `gram.MMLnonT.nLetDecs` | `CakeML.Semantics.Gram` |
| `gram$nLetDec` | `gram.MMLnonT.nLetDec` | `CakeML.Semantics.Gram` |
| `gram$nFQV` | `gram.MMLnonT.nFQV` | `CakeML.Semantics.Gram` |
| `gram$nFDecl` | `gram.MMLnonT.nFDecl` | `CakeML.Semantics.Gram` |
| `gram$nEtyped` | `gram.MMLnonT.nEtyped` | `CakeML.Semantics.Gram` |
| `gram$nEtuple` | `gram.MMLnonT.nEtuple` | `CakeML.Semantics.Gram` |
| `gram$nEseq` | `gram.MMLnonT.nEseq` | `CakeML.Semantics.Gram` |
| `gram$nErel` | `gram.MMLnonT.nErel` | `CakeML.Semantics.Gram` |
| `gram$nEmult` | `gram.MMLnonT.nEmult` | `CakeML.Semantics.Gram` |
| `gram$nElogicOR` | `gram.MMLnonT.nElogicOR` | `CakeML.Semantics.Gram` |
| `gram$nElogicAND` | `gram.MMLnonT.nElogicAND` | `CakeML.Semantics.Gram` |
| `gram$nEliteral` | `gram.MMLnonT.nEliteral` | `CakeML.Semantics.Gram` |
| `gram$nElistop` | `gram.MMLnonT.nElistop` | `CakeML.Semantics.Gram` |
| `gram$nElist2` | `gram.MMLnonT.nElist2` | `CakeML.Semantics.Gram` |
| `gram$nElist1` | `gram.MMLnonT.nElist1` | `CakeML.Semantics.Gram` |
| `gram$nEhandle` | `gram.MMLnonT.nEhandle` | `CakeML.Semantics.Gram` |
| `gram$nEcomp` | `gram.MMLnonT.nEcomp` | `CakeML.Semantics.Gram` |
| `gram$nEbefore` | `gram.MMLnonT.nEbefore` | `CakeML.Semantics.Gram` |
| `gram$nEbase` | `gram.MMLnonT.nEbase` | `CakeML.Semantics.Gram` |
| `gram$nEapp` | `gram.MMLnonT.nEapp` | `CakeML.Semantics.Gram` |
| `gram$nEadd` | `gram.MMLnonT.nEadd` | `CakeML.Semantics.Gram` |
| `gram$nE` | `gram.MMLnonT.nE` | `CakeML.Semantics.Gram` |
| `gram$nDtypeDecls` | `gram.MMLnonT.nDtypeDecls` | `CakeML.Semantics.Gram` |
| `gram$nDtypeDecl` | `gram.MMLnonT.nDtypeDecl` | `CakeML.Semantics.Gram` |
| `gram$nDtypeCons` | `gram.MMLnonT.nDtypeCons` | `CakeML.Semantics.Gram` |
| `gram$nDecls` | `gram.MMLnonT.nDecls` | `CakeML.Semantics.Gram` |
| `gram$nDecl` | `gram.MMLnonT.nDecl` | `CakeML.Semantics.Gram` |
| `gram$nDconstructor` | `gram.MMLnonT.nDconstructor` | `CakeML.Semantics.Gram` |
| `gram$nDType` | `gram.MMLnonT.nDType` | `CakeML.Semantics.Gram` |
| `gram$nConstructorName` | `gram.MMLnonT.nConstructorName` | `CakeML.Semantics.Gram` |
| `gram$nCompOps` | `gram.MMLnonT.nCompOps` | `CakeML.Semantics.Gram` |
| `gram$nAndFDecls` | `gram.MMLnonT.nAndFDecls` | `CakeML.Semantics.Gram` |
| `gram$nAddOps` | `gram.MMLnonT.nAddOps` | `CakeML.Semantics.Gram` |
| `semanticPrimitives$recordtype.state.seldef.refs_fupd` | `semanticPrimitives.state.refs_fupd` | `CakeML.Semantics.SemanticPrimitives` |
| `semanticPrimitives$recordtype.state.seldef.refs` | `semanticPrimitives.state.refs` | `CakeML.Semantics.SemanticPrimitives` |
| `semanticPrimitives$recordtype.state.seldef.ptr_eq_oracle_fupd` | `semanticPrimitives.state.ptr_eq_oracle_fupd` | `CakeML.Semantics.SemanticPrimitives` |
| `semanticPrimitives$recordtype.state.seldef.ptr_eq_oracle` | `semanticPrimitives.state.ptr_eq_oracle` | `CakeML.Semantics.SemanticPrimitives` |
| `semanticPrimitives$recordtype.state.seldef.next_type_stamp_fupd` | `semanticPrimitives.state.next_type_stamp_fupd` | `CakeML.Semantics.SemanticPrimitives` |
| `semanticPrimitives$recordtype.state.seldef.next_type_stamp` | `semanticPrimitives.state.next_type_stamp` | `CakeML.Semantics.SemanticPrimitives` |
| `semanticPrimitives$recordtype.state.seldef.next_exn_stamp_fupd` | `semanticPrimitives.state.next_exn_stamp_fupd` | `CakeML.Semantics.SemanticPrimitives` |
| `semanticPrimitives$recordtype.state.seldef.next_exn_stamp` | `semanticPrimitives.state.next_exn_stamp` | `CakeML.Semantics.SemanticPrimitives` |
| `semanticPrimitives$recordtype.state.seldef.ffi_fupd` | `semanticPrimitives.state.ffi_fupd` | `CakeML.Semantics.SemanticPrimitives` |
| `semanticPrimitives$recordtype.state.seldef.ffi` | `semanticPrimitives.state.ffi` | `CakeML.Semantics.SemanticPrimitives` |
| `semanticPrimitives$recordtype.state.seldef.eval_state_fupd` | `semanticPrimitives.state.eval_state_fupd` | `CakeML.Semantics.SemanticPrimitives` |
| `semanticPrimitives$recordtype.state.seldef.eval_state` | `semanticPrimitives.state.eval_state` | `CakeML.Semantics.SemanticPrimitives` |
| `semanticPrimitives$recordtype.state.seldef.eval_oracle_fupd` | `semanticPrimitives.state.eval_oracle_fupd` | `CakeML.Semantics.SemanticPrimitives` |
| `semanticPrimitives$recordtype.state.seldef.eval_oracle` | `semanticPrimitives.state.eval_oracle` | `CakeML.Semantics.SemanticPrimitives` |
| `semanticPrimitives$recordtype.state.seldef.clock_fupd` | `semanticPrimitives.state.clock_fupd` | `CakeML.Semantics.SemanticPrimitives` |
| `semanticPrimitives$recordtype.state.seldef.clock` | `semanticPrimitives.state.clock` | `CakeML.Semantics.SemanticPrimitives` |
| `semanticPrimitives$recordtype.state` | `semanticPrimitives.state.mk` | `CakeML.Semantics.SemanticPrimitives` |
| `semanticPrimitives$recordtype.source_eval_state.seldef.initialised_fupd` | `semanticPrimitives.source_eval_state.initialised_fupd` | `CakeML.Semantics.SemanticPrimitives` |
| `semanticPrimitives$recordtype.source_eval_state.seldef.initialised` | `semanticPrimitives.source_eval_state.initialised` | `CakeML.Semantics.SemanticPrimitives` |
| `semanticPrimitives$recordtype.source_eval_state.seldef.init_ok_fupd` | `semanticPrimitives.source_eval_state.init_ok_fupd` | `CakeML.Semantics.SemanticPrimitives` |
| `semanticPrimitives$recordtype.source_eval_state.seldef.init_ok` | `semanticPrimitives.source_eval_state.init_ok` | `CakeML.Semantics.SemanticPrimitives` |
| `semanticPrimitives$recordtype.source_eval_state.seldef.history_fupd` | `semanticPrimitives.source_eval_state.history_fupd` | `CakeML.Semantics.SemanticPrimitives` |
| `semanticPrimitives$recordtype.source_eval_state.seldef.history` | `semanticPrimitives.source_eval_state.history` | `CakeML.Semantics.SemanticPrimitives` |
| `semanticPrimitives$recordtype.source_eval_state.seldef.env_id_counter_fupd` | `semanticPrimitives.source_eval_state.env_id_counter_fupd` | `CakeML.Semantics.SemanticPrimitives` |
| `semanticPrimitives$recordtype.source_eval_state.seldef.env_id_counter` | `semanticPrimitives.source_eval_state.env_id_counter` | `CakeML.Semantics.SemanticPrimitives` |
| `semanticPrimitives$recordtype.source_eval_state.seldef.decode_decs_fupd` | `semanticPrimitives.source_eval_state.decode_decs_fupd` | `CakeML.Semantics.SemanticPrimitives` |
| `semanticPrimitives$recordtype.source_eval_state.seldef.decode_decs` | `semanticPrimitives.source_eval_state.decode_decs` | `CakeML.Semantics.SemanticPrimitives` |
| `semanticPrimitives$recordtype.source_eval_state.seldef.closure_fupd` | `semanticPrimitives.source_eval_state.closure_fupd` | `CakeML.Semantics.SemanticPrimitives` |
| `semanticPrimitives$recordtype.source_eval_state.seldef.closure` | `semanticPrimitives.source_eval_state.closure` | `CakeML.Semantics.SemanticPrimitives` |
| `semanticPrimitives$recordtype.source_eval_state` | `semanticPrimitives.source_eval_state.mk` | `CakeML.Semantics.SemanticPrimitives` |
| `semanticPrimitives$recordtype.sem_env.seldef.v_fupd` | `semanticPrimitives.sem_env.v_fupd` | `CakeML.Semantics.SemanticPrimitives` |
| `semanticPrimitives$recordtype.sem_env.seldef.v` | `semanticPrimitives.sem_env.v` | `CakeML.Semantics.SemanticPrimitives` |
| `semanticPrimitives$recordtype.sem_env.seldef.c_fupd` | `semanticPrimitives.sem_env.c_fupd` | `CakeML.Semantics.SemanticPrimitives` |
| `semanticPrimitives$recordtype.sem_env.seldef.c` | `semanticPrimitives.sem_env.c` | `CakeML.Semantics.SemanticPrimitives` |
| `semanticPrimitives$recordtype.sem_env` | `semanticPrimitives.sem_env.mk` | `CakeML.Semantics.SemanticPrimitives` |
| `semanticPrimitives$W8array` | `semanticPrimitives.store_v.W8array` | `CakeML.Semantics.SemanticPrimitives` |
| `semanticPrimitives$Vectorv` | `semanticPrimitives.v.Vectorv` | `CakeML.Semantics.SemanticPrimitives` |
| `semanticPrimitives$Varray` | `semanticPrimitives.store_v.Varray` | `CakeML.Semantics.SemanticPrimitives` |
| `semanticPrimitives$Val` | `semanticPrimitives.exp_or_val.Val` | `CakeML.Semantics.SemanticPrimitives` |
| `semanticPrimitives$TypeStamp` | `semanticPrimitives.stamp.TypeStamp` | `CakeML.Semantics.SemanticPrimitives` |
| `semanticPrimitives$Thunk` | `semanticPrimitives.store_v.Thunk` | `CakeML.Semantics.SemanticPrimitives` |
| `semanticPrimitives$Rval` | `semanticPrimitives.result.Rval` | `CakeML.Semantics.SemanticPrimitives` |
| `semanticPrimitives$Rtype_error` | `semanticPrimitives.abort.Rtype_error` | `CakeML.Semantics.SemanticPrimitives` |
| `semanticPrimitives$Rtimeout_error` | `semanticPrimitives.abort.Rtimeout_error` | `CakeML.Semantics.SemanticPrimitives` |
| `semanticPrimitives$Rraise` | `semanticPrimitives.error_result.Rraise` | `CakeML.Semantics.SemanticPrimitives` |
| `semanticPrimitives$Rffi_error` | `semanticPrimitives.abort.Rffi_error` | `CakeML.Semantics.SemanticPrimitives` |
| `semanticPrimitives$Rerr` | `semanticPrimitives.result.Rerr` | `CakeML.Semantics.SemanticPrimitives` |
| `semanticPrimitives$Refv` | `semanticPrimitives.store_v.Refv` | `CakeML.Semantics.SemanticPrimitives` |
| `semanticPrimitives$Recclosure` | `semanticPrimitives.v.Recclosure` | `CakeML.Semantics.SemanticPrimitives` |
| `semanticPrimitives$Rabort` | `semanticPrimitives.error_result.Rabort` | `CakeML.Semantics.SemanticPrimitives` |
| `semanticPrimitives$NotThunk` | `semanticPrimitives.dest_thunk_ret.NotThunk` | `CakeML.Semantics.SemanticPrimitives` |
| `semanticPrimitives$No_match` | `semanticPrimitives.match_result.No_match` | `CakeML.Semantics.SemanticPrimitives` |
| `semanticPrimitives$Match_type_error` | `semanticPrimitives.match_result.Match_type_error` | `CakeML.Semantics.SemanticPrimitives` |
| `semanticPrimitives$Match` | `semanticPrimitives.match_result.Match` | `CakeML.Semantics.SemanticPrimitives` |
| `semanticPrimitives$Loc` | `semanticPrimitives.v.Loc` | `CakeML.Semantics.SemanticPrimitives` |
| `semanticPrimitives$Litv` | `semanticPrimitives.v.Litv` | `CakeML.Semantics.SemanticPrimitives` |
| `semanticPrimitives$IsThunk` | `semanticPrimitives.dest_thunk_ret.IsThunk` | `CakeML.Semantics.SemanticPrimitives` |
| `semanticPrimitives$Exp` | `semanticPrimitives.exp_or_val.Exp` | `CakeML.Semantics.SemanticPrimitives` |
| `semanticPrimitives$ExnStamp` | `semanticPrimitives.stamp.ExnStamp` | `CakeML.Semantics.SemanticPrimitives` |
| `semanticPrimitives$Eq_val` | `semanticPrimitives.eq_result.Eq_val` | `CakeML.Semantics.SemanticPrimitives` |
| `semanticPrimitives$Eq_type_error` | `semanticPrimitives.eq_result.Eq_type_error` | `CakeML.Semantics.SemanticPrimitives` |
| `semanticPrimitives$Env` | `semanticPrimitives.v.Env` | `CakeML.Semantics.SemanticPrimitives` |
| `semanticPrimitives$Conv` | `semanticPrimitives.v.Conv` | `CakeML.Semantics.SemanticPrimitives` |
| `semanticPrimitives$Cmp_val` | `semanticPrimitives.cmp_result.Cmp_val` | `CakeML.Semantics.SemanticPrimitives` |
| `semanticPrimitives$Cmp_type_error` | `semanticPrimitives.cmp_result.Cmp_type_error` | `CakeML.Semantics.SemanticPrimitives` |
| `semanticPrimitives$Closure` | `semanticPrimitives.v.Closure` | `CakeML.Semantics.SemanticPrimitives` |
| `semanticPrimitives$BadRef` | `semanticPrimitives.dest_thunk_ret.BadRef` | `CakeML.Semantics.SemanticPrimitives` |
| `typeSystem$recordtype.type_env.seldef.v_fupd` | `typeSystem.type_env.v_fupd` | `CakeML.Semantics.TypeSystem` |
| `typeSystem$recordtype.type_env.seldef.v` | `typeSystem.type_env.v` | `CakeML.Semantics.TypeSystem` |
| `typeSystem$recordtype.type_env.seldef.t_fupd` | `typeSystem.type_env.t_fupd` | `CakeML.Semantics.TypeSystem` |
| `typeSystem$recordtype.type_env.seldef.t` | `typeSystem.type_env.t` | `CakeML.Semantics.TypeSystem` |
| `typeSystem$recordtype.type_env.seldef.c_fupd` | `typeSystem.type_env.c_fupd` | `CakeML.Semantics.TypeSystem` |
| `typeSystem$recordtype.type_env.seldef.c` | `typeSystem.type_env.c` | `CakeML.Semantics.TypeSystem` |
| `typeSystem$recordtype.type_env` | `typeSystem.type_env.mk` | `CakeML.Semantics.TypeSystem` |
| `typeSystem$Tvar_db` | `typeSystem.t.Tvar_db` | `CakeML.Semantics.TypeSystem` |
| `typeSystem$Tvar` | `typeSystem.t.Tvar` | `CakeML.Semantics.TypeSystem` |
| `typeSystem$Tapp` | `typeSystem.t.Tapp` | `CakeML.Semantics.TypeSystem` |
| `typeSystem$Empty` | `typeSystem.tenv_val_exp.Empty` | `CakeML.Semantics.TypeSystem` |
| `typeSystem$Bind_tvar` | `typeSystem.tenv_val_exp.Bind_tvar` | `CakeML.Semantics.TypeSystem` |
| `typeSystem$Bind_name` | `typeSystem.tenv_val_exp.Bind_name` | `CakeML.Semantics.TypeSystem` |
| `typeSoundInvariants$W8array_t` | `typeSoundInvariants.store_t.W8array_t` | `CakeML.Semantics.Proofs.TypeSoundInvariants` |
| `typeSoundInvariants$Varray_t` | `typeSoundInvariants.store_t.Varray_t` | `CakeML.Semantics.Proofs.TypeSoundInvariants` |
| `typeSoundInvariants$Ref_t` | `typeSoundInvariants.store_t.Ref_t` | `CakeML.Semantics.Proofs.TypeSoundInvariants` |
| `cmlPtreeConversion$recordtype.PCstate0.seldef.fixities_fupd` | `cmlPtreeConversion.PCstate0.fixities_fupd` | `CakeML.Semantics.CmlPtreeConversion` |
| `cmlPtreeConversion$recordtype.PCstate0.seldef.fixities` | `cmlPtreeConversion.PCstate0.fixities` | `CakeML.Semantics.CmlPtreeConversion` |
| `cmlPtreeConversion$recordtype.PCstate0.seldef.ctr_arities_fupd` | `cmlPtreeConversion.PCstate0.ctr_arities_fupd` | `CakeML.Semantics.CmlPtreeConversion` |
| `cmlPtreeConversion$recordtype.PCstate0.seldef.ctr_arities` | `cmlPtreeConversion.PCstate0.ctr_arities` | `CakeML.Semantics.CmlPtreeConversion` |
| `cmlPtreeConversion$recordtype.PCstate0` | `cmlPtreeConversion.PCstate0.mk` | `CakeML.Semantics.CmlPtreeConversion` |
| `cmlPtreeConversion$LetVal` | `cmlPtreeConversion.let_dec.LetVal` | `CakeML.Semantics.CmlPtreeConversion` |
| `cmlPtreeConversion$LetOpen` | `cmlPtreeConversion.let_dec.LetOpen` | `CakeML.Semantics.CmlPtreeConversion` |
| `cmlPtreeConversion$LetFun` | `cmlPtreeConversion.let_dec.LetFun` | `CakeML.Semantics.CmlPtreeConversion` |
| `semantics$semantics` | `semantics.semantics_def` | `CakeML.Semantics.Semantics` |
| `semantics$recordtype.state.seldef.type_ids_fupd` | `semantics.state.type_ids_fupd` | `CakeML.Semantics.Semantics` |
| `semantics$recordtype.state.seldef.type_ids` | `semantics.state.type_ids` | `CakeML.Semantics.Semantics` |
| `semantics$recordtype.state.seldef.tenv_fupd` | `semantics.state.tenv_fupd` | `CakeML.Semantics.Semantics` |
| `semantics$recordtype.state.seldef.tenv` | `semantics.state.tenv` | `CakeML.Semantics.Semantics` |
| `semantics$recordtype.state.seldef.sem_st_fupd` | `semantics.state.sem_st_fupd` | `CakeML.Semantics.Semantics` |
| `semantics$recordtype.state.seldef.sem_st` | `semantics.state.sem_st` | `CakeML.Semantics.Semantics` |
| `semantics$recordtype.state.seldef.sem_env_fupd` | `semantics.state.sem_env_fupd` | `CakeML.Semantics.Semantics` |
| `semantics$recordtype.state.seldef.sem_env` | `semantics.state.sem_env` | `CakeML.Semantics.Semantics` |
| `semantics$recordtype.state` | `semantics.state.mk` | `CakeML.Semantics.Semantics` |
| `semantics$IllTyped` | `semantics.semantics.IllTyped` | `CakeML.Semantics.Semantics` |
| `semantics$Execute` | `semantics.semantics.Execute` | `CakeML.Semantics.Semantics` |
| `semantics$CannotParse` | `semantics.semantics.CannotParse` | `CakeML.Semantics.Semantics` |
| `bool$T` | `True` | `Lean core` |
| `bool$F` | `False` | `Lean core` |
| `bool$COND` | `ite` | `Lean core` |
| `bool$bool` | `Bool` | `Lean core` |
| `num$num` | `Nat` | `Lean core` |
| `num$SUC` | `Nat.succ` | `Lean core` |
| `arithmetic$MAX` | `Nat.max` | `Lean core` |
| `arithmetic$MIN` | `Nat.min` | `Lean core` |
| `arithmetic$DIV` | `Nat.div` | `Lean core` |
| `arithmetic$MOD` | `Nat.mod` | `Lean core` |
| `integer$int` | `Int` | `Lean core` |
| `integer$Num` | `Int.natAbs` | `Lean core` |
| `integer$int_of_num` | `Int.ofNat` | `Lean core` |
| `one$one` | `Unit.unit` | `Lean core` |
| `one$unit` | `Unit` | `Lean core` |
| `pair$PAIR` | `Prod.mk` | `Lean core` |
| `pair$prod` | `Prod` | `Lean core` |
| `pair$FST` | `Prod.fst` | `Lean core` |
| `pair$SND` | `Prod.snd` | `Lean core` |
| `pair$UNCURRY` | `Function.uncurry` | `Lean core` |
| `pair$CURRY` | `Function.curry` | `Lean core` |
| `list$list` | `List` | `Lean core` |
| `list$NIL` | `List.nil` | `Lean core` |
| `list$CONS` | `List.cons` | `Lean core` |
| `list$MEM` | `List.Mem` | `Lean core` |
| `list$LENGTH` | `List.length` | `Lean core` |
| `list$MAP` | `List.map` | `Lean core` |
| `list$DROP` | `List.drop` | `Lean core` |
| `list$TAKE` | `List.take` | `Lean core` |
| `list$REVERSE` | `List.reverse` | `Lean core` |
| `list$FOLDR` | `List.foldr` | `Lean core` |
| `list$FOLDL` | `List.foldl` | `Lean core` |
| `list$APPEND` | `List.append` | `Lean core` |
| `list$TL` | `List.tail` | `Lean core` |
| `list$REPLICATE` | `List.replicate` | `Lean core` |
| `list$FLAT` | `List.flatten` | `Lean core` |
| `list$ALL_DISTINCT` | `List.Nodup` | `Lean core` |
| `list$NULL` | `List.isEmpty` | `Lean core` |
| `list$SUM` | `List.sum` | `Lean core` |
| `list$isPREFIX` | `List.IsPrefix` | `Lean core` |
| `list$oHD` | `List.head?` | `Lean core` |
| `list$mapPartial` | `List.filterMap` | `Lean core` |
| `sorting$PERM` | `List.Perm` | `Lean core` |
| `option$option` | `Option` | `Lean core` |
| `option$SOME` | `Option.some` | `Lean core` |
| `option$NONE` | `Option.none` | `Lean core` |
| `option$IS_SOME` | `Option.isSome` | `Lean core` |
| `option$IS_NONE` | `Option.isNone` | `Lean core` |
| `option$OPTION_BIND` | `Option.bind` | `Lean core` |
| `option$some` | `option.someSuch` | `CakeML.Prelude.Hol` |
| `option$OPTION_JOIN` | `Option.join` | `Lean core` |
| `sum$sum` | `Sum` | `Lean core` |
| `sum$INL` | `Sum.inl` | `Lean core` |
| `sum$INR` | `Sum.inr` | `Lean core` |
| `sum$SUM_MAP` | `Sum.map` | `Lean core` |
| `pred_set$EMPTY` | `EmptyCollection.emptyCollection` | `Lean core` |
| `bool$IN` | `pred_set.IN` | `CakeML.Prelude.Hol` |
| `combin$I` | `id` | `Lean core` |
| `combin$K` | `Function.const` | `Lean core` |
| `combin$o` | `Function.comp` | `Lean core` |
| `combin$C` | `flip` | `Lean core` |
| `string$STRING` | `List.cons` | `Lean core` |
| `string$STRLEN` | `List.length` | `Lean core` |
| `string$EMPTYSTRING` | `List.nil` | `Lean core` |
| `string$STRCAT` | `List.append` | `Lean core` |
| `string$CONCAT` | `List.flatten` | `Lean core` |
| `string$isPREFIX` | `List.IsPrefix` | `Lean core` |
| `ASCIInumbers$toNum` | `ASCIInumbers.num_from_dec_string` | `CakeML.Prelude.AsciiNumbers` |
| `words$word` | `BitVec` | `Lean core` |
| `words$word_msb` | `BitVec.msb` | `Lean core` |
| `words$word_lsr` | `BitVec.ushiftRight` | `Lean core` |
| `words$word_lsl` | `BitVec.shiftLeft` | `Lean core` |
| `words$word_asr` | `BitVec.sshiftRight` | `Lean core` |
| `words$word_ror` | `BitVec.rotateRight` | `Lean core` |
| `words$word_rol` | `BitVec.rotateLeft` | `Lean core` |
| `words$w2n` | `BitVec.toNat` | `Lean core` |
| `words$n2w` | `BitVec.ofNat` | `Lean core` |
| `words$i2w` | `BitVec.ofInt` | `Lean core` |
| `words$word_1comp` | `BitVec.not` | `Lean core` |
| `words$word_add` | `BitVec.add` | `Lean core` |
| `words$word_sub` | `BitVec.sub` | `Lean core` |
| `words$word_mul` | `BitVec.mul` | `Lean core` |
| `words$word_and` | `BitVec.and` | `Lean core` |
| `words$word_or` | `BitVec.or` | `Lean core` |
| `words$word_xor` | `BitVec.xor` | `Lean core` |
| `ternaryComparisons$list_compare` | `comparison.list_cmp` | `CakeML.Prelude.Ordering` |
| `ternaryComparisons$invert_comparison` | `Ordering.swap` | `Lean core` |
| `toto$cpn` | `Ordering` | `Lean core` |
| `ternaryComparisons$ordering` | `Ordering` | `Lean core` |
| `ternaryComparisons$LESS` | `Ordering.lt` | `Lean core` |
| `ternaryComparisons$EQUAL` | `Ordering.eq` | `Lean core` |
| `ternaryComparisons$GREATER` | `Ordering.gt` | `Lean core` |
| `bnfPrelims$BIMG` | `pred_set.BIMG` | `CakeML.Prelude.Hol` |
| `grammar$TOK` | `grammar.symbol.TOK` | `CakeML.Prelude.Grammar` |
| `grammar$NT` | `grammar.symbol.NT` | `CakeML.Prelude.Grammar` |
| `grammar$Lf` | `grammar.parsetree.Lf` | `CakeML.Prelude.Grammar` |
| `grammar$Nd` | `grammar.parsetree.Nd` | `CakeML.Prelude.Grammar` |
| `grammar$recordtype.grammar` | `grammar.grammar.mk` | `CakeML.Prelude.Grammar` |
| `grammar$recordtype.grammar.seldef.rules` | `grammar.grammar.rules` | `CakeML.Prelude.Grammar` |
| `grammar$recordtype.grammar.seldef.start` | `grammar.grammar.start` | `CakeML.Prelude.Grammar` |
| `location$UNKNOWNpt` | `location.locn.UNKNOWNpt` | `CakeML.Prelude.Location` |
| `location$EOFpt` | `location.locn.EOFpt` | `CakeML.Prelude.Location` |
| `location$POSN` | `location.locn.POSN` | `CakeML.Prelude.Location` |
| `location$Locs` | `location.locs.Locs` | `CakeML.Prelude.Location` |
| `sptree$LN` | `sptree.spt.LN` | `CakeML.Prelude.Maps` |
| `sptree$LS` | `sptree.spt.LS` | `CakeML.Prelude.Maps` |
| `sptree$BN` | `sptree.spt.BN` | `CakeML.Prelude.Maps` |
| `sptree$BS` | `sptree.spt.BS` | `CakeML.Prelude.Maps` |
| `binary_ieee$roundTiesToEven` | `binary_ieee.rounding.roundTiesToEven` | `CakeML.Prelude.MachineIeee` |
| `binary_ieee$roundTowardZero` | `binary_ieee.rounding.roundTowardZero` | `CakeML.Prelude.MachineIeee` |
| `binary_ieee$roundTowardPositive` | `binary_ieee.rounding.roundTowardPositive` | `CakeML.Prelude.MachineIeee` |
| `binary_ieee$roundTowardNegative` | `binary_ieee.rounding.roundTowardNegative` | `CakeML.Prelude.MachineIeee` |
| `list$LIST_TO_SET` | `list.set` | `CakeML.Prelude.Hol` |
| `list$REV` | `List.reverseAux` | `Lean core` |
| `marker$Abbrev` | `id` | `Lean core` |
| `pair$##` | `Prod.map` | `Lean core` |
| `prim_rec$PRE` | `Nat.pred` | `Lean core` |
| `string$IMPLODE` | `id` | `Lean core` |
| `string$EXPLODE` | `id` | `Lean core` |
| `comparison$Less` | `Ordering.lt` | `Lean core` |
| `comparison$Equal` | `Ordering.eq` | `Lean core` |
| `comparison$Greater` | `Ordering.gt` | `Lean core` |
| `ternaryComparisons$num_compare` | `comparison.num_cmp` | `CakeML.Prelude.Ordering` |
| `ternaryComparisons$pair_compare` | `comparison.pair_cmp` | `CakeML.Prelude.Ordering` |
| `relation$antisymmetric` | `relation.antisymmetric` | `CakeML.Prelude.Hol` |
| `set_sep$fun2set` | `set_sep.fun2set` | `CakeML.Prelude.Hol` |
| `sptree$delete` | `sptree.delete` | `CakeML.Prelude.Maps` |
| `sptree$subspt` | `sptree.subspt` | `CakeML.Prelude.Maps` |
| `cmlPtreeConversion$lift` | `option.OPTION_MAP` | `CakeML.Prelude.Hol` |
| `misc$=++` | `misc.UPDATE_LIST` | `CakeML.Misc.Misc` |
| `mlstring$^` | `mlstring.strcat` | `CakeML.Basis.Pure.Mlstring` |
| `mlstring$<` | `mlstring.mlstring_lt` | `CakeML.Basis.Pure.Mlstring` |
| `mlstring$<=` | `mlstring.mlstring_le` | `CakeML.Basis.Pure.Mlstring` |
| `mlstring$>` | `mlstring.mlstring_gt` | `CakeML.Basis.Pure.Mlstring` |
| `mlstring$>=` | `mlstring.mlstring_ge` | `CakeML.Basis.Pure.Mlstring` |
| `mlstring$flip_ord` | `mlstring.flip_ord` | `CakeML.Basis.Pure.Mlstring` |
| `mlstring$strlit` | `mlstring.strlit` | `CakeML.Basis.Pure.Mlstring` |
| `mlstring$toString` | `mlstring.toString` | `CakeML.Basis.Pure.Mlstring` |
| `semanticPrimitives$+++` | `semanticPrimitives.extend_dec_env` | `CakeML.Semantics.SemanticPrimitives` |
| `semanticPrimitives$f64lit` | `semanticPrimitives.f64lit` | `CakeML.Semantics.SemanticPrimitives` |
| `semanticPrimitives$w64lit` | `semanticPrimitives.w64lit` | `CakeML.Semantics.SemanticPrimitives` |
| `semanticPrimitivesProps$SFV` | `semanticPrimitivesProps.SFV` | `CakeML.Semantics.Proofs.SemanticPrimitivesProps` |
