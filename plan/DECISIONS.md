# Decisions for the whole migration

Decisions of the author for the CakeML migration in this repository. Phase 1 decisions are in
`candle-hol4-lean4-study/plan/v3`.

## 27 November 2026

The author's words: "whole migration: translate once with Sonnet and once with Opus; drop Aristotle; Astra moves to the cloud gateway".

1. **Two translations.** Claude Sonnet 5.5 and Claude Opus 5.5 each translate the whole migration once
   (definitions, then statements). Each translation is one run, with no repeat.
2. **Aristotle dropped.** Harmonic's Aristotle is not used (it has dropped Lean support). The ledger no longer has Aristotle columns.
3. **Astra in the cloud.** GPT-6.2 Astra runs through the SSS cloud gateway, not on the local machine.
   Its settings are in the cloud environment "Default" only (see `candle-hol4-lean4-study/CLOUD.md`);
   the smoke test is still to do. Credentials stay out of this repository.

## 27 November 2026, second set

4. **Proving: the Opus translation only.** The Sonnet translation is not proved. A proof shows that a
   statement can be proved, not that it is faithful, so a second proof adds little.
5. **Audit: Astra audits both translations.** This gives the Opus against Sonnet comparison.
6. **Review: Neon reviews a small sample of Astra's findings only**, not all of them. In the audit on real
   errors of the first study it accepted 173 of 174 findings. The sample size is still to be fixed.
7. **Astra is not a prover.** The "second prover" role, already dropped in the first study, is removed.

8. **Timing: Astra and Neon come in after each milestone**, not once at the end of the migration
   (author: "we do it").

Order per milestone batch: Astra audits a translation once that translation's batch is done (Opus and
Sonnet each, independently, so neither waits for the other). Neon then reviews the sample of Astra's
findings, accepted findings are repaired, and the repaired Opus translation is proved, without HOL4 proofs.
Cost (core, 21,860 theorems, `token_estimate_2026-11-27.md`): both translations and Opus proving about
7.7 B tokens and $4,100 at API prices; Astra about 310 M tokens.

## 27 November 2026, third set (after Astra's readiness review of the migration)

Astra's review: `candle-hol4-lean4-study/plan/v3/readiness_astra_migration_2026-11-27.md`.

9. **Pin.** The migration pins the current upstream CakeML `master` on freeze day (author).
10. **Who settles findings.** Findings that are disputed, or that Neon does not sample, are settled by a
    HOL4 check script (the grounding step); the author decides ties (author).
11. **What blocks reuse of a module** by later milestones (author). Until resolved, these block:
    (a) any open finding on a definition or datatype; (b) a preservation error (V-P) on a theorem that a
    later milestone imports; (c) structural scan failures (`sorry` outside the targets, new `axiom`,
    `native_decide`, `decreasing_by sorry`, `partial` or `opaque` without a HOL4 counterpart).
    Recorded as known issues, not blocking: V-C errors on statements no later module uses, tier-2 choice
    cases and `unsure` items on such statements, naming and style. An item moves to the blocking list
    once a later milestone imports it.

## 27 November 2026, fourth set (after Astra's and Neon's review of item 11)

Reviews: `candle-hol4-lean4-study/plan/v3/reuse_rule_astra_2026-11-27.md` and `reuse_rule_neon_2026-11-27.md`.

12. **Item 11 is replaced by a tighter rule** (author). Until resolved, these block reuse and release of a
    module: (a) any confirmed V-P or V-C error on any theorem or definition in the manifest; (b) any open
    finding on a definition, datatype or inductive; (c) failures of the scripts: statement and type mismatches
    against the HOL4 export, vacuous statements, definitions without bodies, `sorry` outside the targets (and
    any `sorry` after proving), new or unapproved transitive axioms, `native_decide`, `decreasing_by sorry`,
    `partial` or `opaque` without a HOL4 counterpart. Known issues, not blocking: tier-2 choice cases and
    `unsure` items on statements no later module imports, and naming and style. A known issue blocks once a
    later module imports it. At most three repair rounds; blockers left at the cap stop the release and are
    never demoted. Every repair or dismissal needs a checked Lean or HOL4 witness or the author's tie-break.
    Every audit finding is logged before repair under the full Phase 1 contract, per translation; the
    findings left after repair go in a second table. The README claims "no known violations in the audited
    scope" and links a public known-issues register.
13. **Milestone 1 scope: full scripts** (author). All 25 scripts of the `typeSound` closure are translated
    as upstream has them (1,208 theorems, 617 definitions; `manifest/milestone1/`), with no reduction.
14. **Neon's sample** (author, "continue" to the proposal of 27 November): Neon reviews every finding on a
    definition, datatype or inductive, plus 20% of the other findings, drawn evenly from the Sonnet and Opus
    translations and across error classes (fixed seed). Settles open decision 6 above and plan v3.4, "Open", item 6.
15. **Pilot before milestone 1** (author): `namespace` and `namespaceProps` (manifest/pilot) go through every
    step once with both translators, to test the launch scripts, the ledger and the isolation.
16. **Milestone 1 tie-breaks** (author, 29 November): of the 14 findings the check script could not settle,
    the 2 on the Opus translation and 7 on Sonnet are rejected; 5 on Sonnet (`ptree_Plist_thm`,
    `ptree_ModPath_StructName`, `ptree_ModPath_LongidT`, `lexer_fun.toplevel_semi_dex_non0`,
    `mlstring.translate_aux_thm`) are accepted. No third repair round is needed on the Opus translation.
17. **Astra writes witness checks** (author, 29 November, changes plan v3.4): for findings that Neon did not
    sample and the fixed check script cannot settle, Astra writes a HOL4 or Lean check; the script runs it,
    and only findings still unsettled go to the author. From milestone 2.
18. **Astra audits the definitions after stage 1** (author, 29 November, changes plan v3.4): before the
    translators write the theorem statements (stage 2), Astra audits the stage-1 definitions and
    datatypes, and accepted findings are repaired first. From milestone 2; milestone 1 is not retranslated.
19. **Repairs stay with Opus** (author, 29 November): Astra audits and does not draft repairs.

## 30 November 2026

20. **Prover from milestone 2** (author, "go with astra as prover"): GPT-6.2 Astra is the main prover of the repaired
    Opus translation; Opus 5.5 proves only the unrepaired Opus translation, as the Claude-only baseline. No prover brief
    has proving hints. Provers never see HOL4 proofs. Changes item 7.
21. **Gateway** (author): Astra uses GPT_HH; while GPT_HH refuses (rate limit), SSS, switching back when GPT_HH answers
    (`codex_astra.sh` tries GPT_HH first on every call and records the gateway used).
22. **Base of later milestones** (orchestrating session, milestone 2): both translators start from the released
    translation of earlier milestones, which stays frozen (`workflow/check_frozen.py`), so the two translations differ only
    in the new modules.

## 3 December 2026 (addendum: extra experiment, main protocol unchanged)

23. **Sol translation arm, milestone 1 only** (author): every milestone keeps the main setup (Sonnet and Opus translate,
    Astra audits both, Neon samples, Astra proves the repaired Opus translation). As an extra comparison, GPT-6.2 Sol
    translates milestone 1 once more, from the same inputs, briefs and rules as the two Claude translators (full HOL4
    scripts with proofs, no proving hints). The workspace is built with the milestone-1 tooling (commit `e175820`). The
    only brief change: the tools paragraph names the Codex tools (shell, `apply_patch`) in place of Claude Code's
    (`workflow/sol/codex_brief.py`). All GPT calls go through GPT_HH (author, 3 December), no SSS fallback. The Sol
    arm is not repaired or proved unless the author asks.
    *Why:* a third translator from another model family shows whether the error profile measured on the Claude
    translators (lost polymorphism first) is specific to them. One milestone is enough for that comparison and keeps the
    cost bounded; the main protocol stays unchanged so the released translation is not affected. GPT_HH only, at the
    author's request, so that every GPT call of the experiment goes through one gateway. Effort `high` and the
    milestone-1 briefs and tooling match the Claude runs exactly; the tools paragraph must change because Codex has
    different tools, and nothing else does.
24. **Two audits of the Sol arm** (author, 3 December): Astra audits it with the milestone-1 protocol (same units and
    prompt), for comparability with the Opus and Sonnet arms; Claude Opus 5.5 audits the same units with the same
    prompt, for a check from a different model family (Sol and Astra are both GPT models). The two audits are reported
    separately with their disagreements. Claude audits only the Sol arm, because it is not independent of the Claude
    translations. Records: `runs/milestone1_sol/`.
    *Why:* Astra alone keeps the numbers comparable with the other arms but is a same-family check of a GPT
    translation; Claude alone would be comparable to nothing. Both together give comparability and a cross-family check,
    and their disagreements measure how much an audit result depends on the auditor's family.
25. **Number of stage-2 parts** (rule written down 3 December; author agreed to keep 4 for milestone 1): stage 2 splits a
    milestone's modules into 4 parts, balanced by theorem count (largest module first), and every translator of the
    milestone gets the identical split. The number 4 was set by the orchestrating session when it wrote the stage-2 tooling
    (27 November); no reason was written down then. The reasons that hold: the cloud machine has 4 cores and each part runs
    one Lean process, so 4 parts use the machine fully without Lean processes competing; 4 runs keep a part of milestone 1
    near 280 statements, fewer than a single 1,131-statement run, which would pass through several context compactions;
    every extra part adds a merge point where parts can clash (milestone 1: Sonnet's parts A and B both added
    `sorting.PERM`). Because the split is by whole module, a large module can unbalance the parts (milestone 2: 237 of 381
    theorems in part A); the split is reported per milestone with per-part results (theorems, added definitions, merge
    clashes). The model comparison within a milestone does not depend on the split, since all arms share it.
26. **Sensitivity check of the part count** (author, 3 December): on one later milestone, the smallest by stage-2
    theorem count, Opus 5.5 runs stage 2 a second time with 8 parts, starting from the same stage-1 workspace, and the
    result is audited by Astra with the same protocol. Compared with the 4-part run: audit findings by class, added
    definitions, merge clashes, build result, tokens and cost. *Why:* the part count is the one stage-2 parameter that can
    change a translation without changing the model; starting from the same stage-1 output isolates it; Opus because its
    translation is the one carried forward; 8 because it doubles the count and stays a single run per part. The 8-part
    translation is measured only and is not repaired, proved or released.
27. **Operational choices of the Sol run** (orchestrating session, 3 December, reported here so each has its reason):
    (a) a Sol run that ends without a final answer (gateway error) continues in a new Codex session with the fixed
    "continue" prompt; a run that ends with a final answer is finished. This mirrors the Claude runs, which were resumed
    only after usage limits and never after they had stopped on their own. (b) Sol runs in a private mount namespace that
    shows only its workspace and the Lean toolchain, the equivalent of the Claude permission settings, and Codex's
    `workspace-write` sandbox blocks the network as the Claude settings did. (c) The Batteries copy in the Sol workspace
    keeps its `.git` folder: without network, Lake otherwise tries to clone Batteries again; the Batteries commit is the
    same. (d) Audit units run 5 at a time (author: "parallelize to speed up"); the units are independent calls with the
    same inputs, so order and concurrency do not change what each auditor sees. Stage 1 stays a single run, as for the
    Claude arms.
28. **Continuation rounds for the Codex translators** (author, 3 December, "claude models do get the continue
    implicitly"): Sol's stage 1 ended on its own after one 52-minute session with 7 of 25 modules empty. The Claude
    translators of milestone 1 were cut by usage limits into 5 (Opus) and 3 (Sonnet) sessions, each resumed with "continue
    the task", so they received continuation prompts that Sol had not. Sol (and Astra, when it translates) therefore gets
    continuation rounds: a new Codex session with "Continue the task of BRIEF.md from where you stopped; check the current
    state of lean/ first. Same rules as before." (the Claude resume text without its usage-limit clause, which would be
    false here), until a round changes no file or after 4 rounds (`workflow/sol/continue_sol.sh`).
    *Why:* it gives the Codex runs the same number of nudges the Claude runs received at most (Opus: 4 resumes); a round
    with no file change shows the model regards the task as done, so further rounds would only cost tokens. The state at
    the first stop is kept (`translate_sol/ws1_firststop/`) and reported, because stopping early with a green build and
    missing modules is itself a result: it is the failure mode the scans and the audit exist to catch. The stage 2
    started on the first-stop output was stopped and discarded.
29. **Datatype-internal constants are outside the fidelity count** (orchestrating session, 3 December; the author
    delegated the choice): findings on the constants that HOL4's `Datatype` package generates for its own construction
    (`*_REP`, `*_ABS`, `*_CONS`, `*_TY_DEF`, `*_repfns`) are not counted as V-P or V-C. They are listed separately in each
    results file, so nothing is hidden. The audit and translation briefs stay unchanged, so audits remain comparable
    with milestones 1 and 2; the rule applies when findings are counted (`workflow/sol/compare_audits.py --internal`).
    *Why:* these constants exist only inside HOL4's encoding of a datatype into its logic. No CakeML theorem mentions
    them, and a Lean `inductive` has no counterpart, so any Lean value for them is an artefact of how a translator chose
    to model HOL4 internals. Counting them would rank translators by that modelling choice (the GPT translators defined
    over 120 of them, Opus 2) and not by fidelity on the CakeML vocabulary. They matter only if a later milestone states
    a theorem about them; the scan would then report the constant as used, and the rule is revisited.

## 4 December 2026: plan v3.5 (proposal; items marked "author" are decided)

Full text: `plan/v3.5_proposal/plan_v3.5_proposal.tex`. GPT-6.2 Astra was consulted three times through GPT_HH on the
author's delegation (prompts and answers in `plan/v3.5_proposal/consult/`, about US$0.72). Astra holds roles in the study
and the orchestrating Claude session is not independent of the Claude models; both are disclosed. No run has started.

P1. **Astra is the main translator and the direct baseline** (author, 4 December: "add astra as a translator";
    "astra alone shall also do the raw baseline"). Astra translates; the Astra translation is repaired, released and
    proved. "Astra direct": Astra proves its own unrepaired translation, forked before any audit-driven edit (raw stage 2
    rerun on the raw branch if stage-1 definitions are repaired). If raw and released statements are identical (as Opus's
    were in M2), one proof run serves both and the result is reported as "no repair needed".
    *Why:* this mirrors the Claude design exactly (Opus main, Opus proves raw Opus), so the two families are compared
    as like deployments: each family's strongest model as main translator and baseline. Astra's M1 stage 1 had 15
    TYVARS-LOST cases against Sol's 69 (Opus 29), so fewer repairs are expected. Astra's own advice (round 3) was more
    cautious: keep Sol as release translator and trial Astra on M2 first, because Astra's stage 1 has no semantic audit
    yet, its stage 2 never ran, and it costs about 3 times Sol per stage 1. The M2 backfill (P3) gives that trial anyway.
    Astra proving its own translation is a self-dependence of the prover; it is acceptable because Lean checks the proofs,
    `check_proved.py` guards the statements, and fidelity is checked by a different family (Opus audit, Neon, grounding).
P2. **Roles from milestone 3.** Astra translates (main); Sol translates (second arm, measured only, like Sonnet); Claude
    Opus 5.5 audits both (stage-1 definitions, merged translation, repair deltas); Neon samples Opus's findings
    (DECISIONS 14); scripts, Astra witness checks and the author settle the rest; Astra repairs its own translation
    (accepted findings only, at most 3 rounds), as Opus did for its own; Astra proves the repaired Astra translation.
    *Why:* each role mirrors its Claude counterpart, so M1-M2 (Claude-led) and M3+ (GPT-led) are the same design with the
    families swapped, except the auditor, which moves to the other family so that no family audits itself.
P3. **Sol: second arm, not proved.** Sol's translation is audited by Opus and measured only; Sol does not prove it.
    *Why:* this mirrors Sonnet, which was never proved (DECISIONS 4: a proof shows provability, not fidelity, so a second
    proof adds little). The Sol arm keeps the cheap-model comparison within the GPT family (Sol against Astra, like Sonnet
    against Opus) under one auditor, at about US$0.06 per theorem. A Sol direct baseline would add a third proving run
    that no Claude counterpart matches.
P4. **Milestone 2 backfill before milestone 3.** Astra and Sol each translate M2 on the frozen M1 base (same briefs,
    4-part split, DECISIONS 28 continuation rule). Opus audits both (stage 1 and merged). Astra also audits the Sol
    translation with the historical prompt, sealed from repair decisions, for comparability with the Claude arms it
    audited; it does not audit its own translation. Neon sample, settle, Astra repairs. Astra proves the released Astra
    translation and, if different, the raw one. The M2 Claude runs are reused.
    *Why:* M2 is the cleanest matched milestone (both Claude arms done, stage-1 audit in place, Astra main prover), so it
    gives a like-for-like Claude-led against GPT-led comparison, and it is the trial of Astra as translator that Astra
    asked for before M3.
P5. **One compiler-side overlap.** Before compiler milestones, register the eligible targets; on the complete closure
    with the fewest new theorems (cap 381), run both protocols from one frozen base: Claude-led (Opus and Sonnet translate,
    Astra audits, Astra proves released Opus, Opus proves raw Opus) and GPT-led (P2).
    *Why:* the model switch coincides with the move to compiler code; one paired closure separates the two there.
P6. **What may be compared.** Translator finding counts only under one auditor, scope, snapshot and counting rule (Opus on
    Astra and Sol; Astra on Sol and on the Claude arms). Across auditors, auditor-free measures (stage-1 completeness,
    build, scans incl. TYVARS-LOST, proof completion, checked refutations, cost) and settled outcomes. The M1 Sol double
    audit (Astra 78 counted, Opus 54, 42 shared) calibrates the two auditors on one input.
    *Why:* a raw count mixes translator quality with auditor yield.
P7. **Continuation rule for Codex provers** (orchestrating session): an Astra prover that stops on its own with open
    targets gets the fixed "continue" prompt in a new session, at most 4 rounds, logged.
    *Why:* Claude provers were resumed after usage limits; without the rule a GPT run would be scored on a stopping habit.
P8. **Reporting.** Phase 2 results go in a separate migration paper; the ITP paper keeps its Phase 1 scope. Claim: a
    paired test of whether the workflow finds and resolves fidelity errors with either family leading. Not claimed:
    family superiority, causal family effects, certified fidelity. Disclose that GPT-led milestones build on the
    Claude-made M1-M2 base, and that Astra helped design the study and gained roles.
    *Why:* one run per cell supports a paired, within-closure claim only.
P9. **Cost (logic-side rates, US$ per theorem).** Astra translation 0.075 (stage 2 is a proxy), Sol translation 0.020,
    Opus audits of both 0.079, Astra repairs and re-audit 0.015, Astra main proof 0.098, Astra direct proof 0.098 (0 when
    raw = released): 0.29-0.39, about US$5.9-7.9k for the 20,348 remaining core theorems; Claude (the audits) about
    US$1.6k. Without the Sol arm: 0.23-0.33 (US$4.7-6.7k). Sol-led (round-2 proposal): 0.19 (US$3.9k). Claude-led
    measured: 0.38. Compiler proofs can cost more (Astra on the M1 `do_app` group: about 0.94). One-off: M2 backfill about
    US$120-160; compiler overlap about US$160-250. The 8-part sensitivity check (DECISIONS 26) moves to the Astra
    translation. DECISIONS 1, 4 and 5 apply to M1-M2 and the overlap only.
    *Why the GPT-led total is close to Claude-led:* Astra's list price is twice Opus's per token, and the mirrored design proves
    twice when repairs change statements. The saving comes mainly from the cheaper second arm and from skipping the
    duplicate proof when raw = released. The M2 backfill ledger replaces the proxies before M3.
