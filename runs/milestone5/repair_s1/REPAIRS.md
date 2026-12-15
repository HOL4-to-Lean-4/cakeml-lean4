# CakeML translation repairs, round 1

All 12 findings in `FINDINGS.json` were confirmed and fixed.

## Characteristic formulas

Both changes are in `lean/CakeML/Characteristic/Cf.lean`.

| Finding | Declaration | Change | HOL4 export |
|---|---|---|---|
| S1-CF-F1 | `cf.letrec_pull_params` | Preserved an arbitrary function-name type `α` in both the input and output triples. | `cf.txt:294–298` |
| S1-CF-F2 | `cf.fun_rec_aux` | Generalized the continuation and its last two arguments to independent types `α` and `β`. The function bodies still use `Formula` as required by `app`. | `cf.txt:349–359` |

## Translator tests

All three changes are in `lean/CakeML/Translator/MlTranslatorTest.lean`, in namespace `ml_translator_test`.

| Finding | Declaration | Change | HOL4 export |
|---|---|---|---|
| S1-TT-F1 | `ML_TRANSLATOR_TEST_BAR2_v` | Assigned `Ta_1 18 0` to `Ta` and `Ti_1 18 1` to `TI`. | `ml_translator_test.txt:4823–4825` |
| S1-TT-F2 | `AST_WORD_SIZE_v` | Assigned `W8 31 0` to `W8` and `W64 31 1` to `W64`. | `ml_translator_test.txt:7263–7265` |
| SCAN-1 | `idrec.f_fupd` | Accepted `g : α → β` and returned `idrec β` with the original numeric field and `g x.f`. | `ml_translator_test.txt:1199–1201, 1332–1333` |

## FFI encoders

`hol4/cakeml/characteristic/cfFFITypeScript.sml:324–327` deletes the concrete equations.
`hol4/export/cfFFIType.txt:3–19, 81–86, 156–157` retains injectivity and pairwise distinctness.

In `lean/CakeML/Characteristic/CfFFIType.lean`, `Aux.enc` chooses one injection from the seven cases of
`Aux.Input` into `ffi`. Injectivity within each case gives the corresponding `_11` law. Injectivity across
cases gives `ffi_distinct`. The original concrete encodings in `Aux.Witness` prove existence only.
The choice leaves the representation open and does not require the images to exhaust `ffi`.

| Finding | Declaration | New argument to the shared injection |
|---|---|---|
| S1-FFI-F1 | `cfFFIType.Num` | `.num i` |
| S1-FFI-F2 | `cfFFIType.Str` | `.str s` |
| S1-FFI-F3 | `cfFFIType.Cons` | `.cons x y` |
| S1-FFI-F4 | `cfFFIType.List` | `.list xs` |
| S1-FFI-F5 | `cfFFIType.Stream` | `.stream s` |
| S1-FFI-F6 | `cfFFIType.Fun` | `.fn f` |
| S1-FFI-F7 | `cfFFIType.Inner` | `.inner i` |

## Verification

Lean checked the three polymorphic signatures, the four stamp equations and the type-changing record update.
It also checked an instance of injectivity and distinctness and confirmed that none of the seven public
encoders equals its concrete witness by `rfl`. The full `lake build` in `lean/` passed all 189 jobs.

All public names and kinds still match `lean/NAMES.tsv`. The new helpers are internal to the translation.
No mapped theorem or opaque declaration changed.
