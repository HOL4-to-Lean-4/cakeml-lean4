# Known issues, milestone 2 (released Opus translation in `lean/`)

No known violations in the audited scope: Astra reported no finding on the Opus translation (stage-1 definitions and
the merged translation), and every theorem is proved.

Not blocking (DECISIONS 12):
- Scan false alarm TYVARS-LOST on `holSyntaxLib.REV_ASSOCD` (a HOL4 constant and theorem share the name; the theorem is
  `holSyntaxLib.REV_ASSOCD_thm` in Lean). Fixed in `scans/scan.py` on 1 December; the released `lean/` now scans with
  0 blocking findings, and the scan still reports Sonnet's real lost polymorphism (`interprets0`).
- Opaque constants for values HOL4 leaves unspecified (`lean/ALLOW_OPAQUE.txt`, milestone-2 section): `HOL.CHOICE_pick`,
  `holSyntaxExtra.fresh_pick`, `holSyntaxExtra.fresh_term_pick`, `holSyntaxLib.RESULT_unspec`, `holSyntaxLib.CLASH_unspec`,
  `holSyntax.dest_var_unspec`, `holSemantics.termsem_unspec`, `holSemantics.instance_unspec`.
- Helper lemmas of the milestone-2 provers are in `Aux.PartA` to `Aux.PartD`, the same namespaces as milestone 1's
  helpers (no clash in this build). From milestone 3 the prover briefs ask for `Aux.M<N>Part<X>` (done 1 December).

The Sonnet translation (not released) keeps the 5 accepted findings in `audit/dispositions.json`.
