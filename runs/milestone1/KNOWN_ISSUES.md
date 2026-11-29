# Known issues, milestone 1 (DECISIONS 12)

Released: the repaired Opus 5.5 translation in `lean/`. Claim: no known violations in the audited scope.

## Not blocking (reported by the scans, `scans/scan_proved.tsv`)
- 146 MISSING-THM: HOL4 definition equations (`_def`, `_ind`, `_cases`, `_rules`), stated in Lean as definitions.
- 723 MISSING-CONST and 246 STMT-CONSTS: HOL4 constants with no Lean name in `NAMES.tsv` (library constants, record
  projections, constructors written differently) and constant-set differences between a HOL4 statement and its Lean
  form. They are reported, not checked one by one.
- 31 TYVARS (info): Lean has more type binders than HOL4 (more general, not a loss).
- 1 UNMAPPED-CONST.

## Findings dismissed by the author's tie-break (29 Nov)
- `typeSound.type_env_conv_thm`, `typeSound.type_ctor_nsAll2_before_open` (Opus; V-P, lost polymorphism of the
  constructor map). See `ties_milestone1.md`.

## Not released
The Sonnet translation is measured only (121 lost-polymorphism blockers and 106 accepted findings); it is not repaired.
