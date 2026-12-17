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

## 4 December 2026: plan v3.5, FROZEN (author, 07:58 UTC: "ok let's freeze it with the shrink")

The author froze P1-P11 as written below, including the rule of P11 that the Neon sample is cut by stratum, not dropped,
if Google's limit is hit, and the cut is reported. P12 (parallel schedule) was added after the freeze, at the author's
question, and is the orchestrating session's proposal. No run has started; runs start when the author says go.

Full text: `plan/v3.5/plan_v3.5.tex` (frozen). GPT-6.2 Astra was consulted three times through GPT_HH on the
author's delegation (prompts and answers in `plan/v3.5/consult/`, about US$0.72). Astra holds roles in the study
and the orchestrating Claude session is not independent of the Claude models; both are disclosed. 
P1. **Astra is the main translator and the direct baseline** (author, 4 December: "add astra as a translator";
    "astra alone shall also do the raw baseline"). Astra translates; its translation is audited, repaired by Astra,
    released and proved by Astra. "Astra direct": Astra proves its own unrepaired translation, forked before any
    audit-driven edit. If raw and released statements are identical (as Opus's were in M2), one proof serves both and is
    reported as "no repair needed".
    *Why:* it mirrors the Claude design (Opus main, Opus proves raw Opus), so each family is represented by its strongest
    model in the same roles. Astra's M1 stage 1 had 15 TYVARS-LOST cases against Sol's 69 (Opus 29). Astra itself advised
    more caution (round 3: Sol as release translator, Astra trial first), because its stage 1 has no semantic audit yet,
    its stage 2 never ran, and it costs about 3 times Sol per stage 1; P3 runs that trial on M1-M2 before M3. Astra proving
    its own translation is acceptable because Lean checks the proofs, `check_proved.py` guards the statements, and fidelity
    is checked by the other family (Opus audit, Neon, grounding).
P2. **Second translation arm only on milestones 1 and 2** (author, 4 December). On M1 and M2 Sol is the second GPT arm
    (measured only, audited, not proved, like Sonnet). From M3 Astra is the only translator, except on the 4-way milestone
    (P4).
    *Why:* M1-M2 then hold all four translators (Opus, Sonnet, Astra, Sol) on the same logic-side closures, which is the
    full cross-family and within-family comparison; repeating a second arm on every later milestone mostly adds cost
    (about US$0.06 per theorem, mainly Claude audit) and repeats the same comparison. What is lost: the second-arm
    comparison on compiler code at scale; P4 restores it on one closure.
P3. **GPT arms on milestones 1 and 2, before M3.**
    M1: Astra's existing stage-1 workspace (`milestone1-sol/translate_astra/` in the raw repository) goes on to stage 2
    (same 4-part split, DECISIONS 28 continuation rule). M1 protocol (no stage-1 audit, as for the M1 Claude arms): Opus
    audits the merged Astra translation (Sol already has Opus and Astra audits); Neon sample; settle; Astra repairs; Astra
    proves the repaired and, if different, the raw Astra translation.
    M2: Astra and Sol each translate M2 on the frozen M1 base (same briefs, split and continuation rule). M2 protocol: Opus
    audits stage 1 and the merged output of both; Astra also audits the Sol translation, sealed from repair decisions, for
    comparability with the Claude arms it audited (never its own translation). Neon sample, settle, Astra repairs, Astra
    proves the repaired and, if different, the raw Astra translation.
    The released `lean/` of M1-M2 stays the Claude-made translation; the GPT arms are measured and archived.
    *Why:* this gives two like-for-like comparisons of the Claude-led and GPT-led loops, each under the protocol of its
    milestone. Keeping the released base unchanged avoids re-releasing two proved milestones; later milestones import it,
    which is disclosed.
P4. **One 4-way milestone on compiler code: `flat_ticksProof`, as M4** (author, 4 December: "one more 4 way comparison"
    in a suitable later milestone; host first proposed by the orchestrating session as `flat_elimProof`, which does not
    exist at the CakeML pin 080a3bd (added upstream later); `flat_ticksProof` is the host in Astra's milestone split, P10).
    Opus, Sonnet, Astra and Sol each translate it from one frozen base. Both auditors audit all four translations (Opus
    and Astra, same prompt), so every arm has a common auditor; same-family audits are reported separately. Neon samples,
    settle; Opus repairs the Opus translation and Astra the Astra translation; Astra proves both repaired translations;
    Opus proves raw Opus and Astra proves raw Astra. Sonnet and Sol are measured only. The repaired Astra translation is
    released (P1).
    *Why this target:* 206 new theorems in 8 scripts (`flatLang`, `flatSem`, `flatProps`, `backendProps`, the tick pass
    and its correctness proof), under the 381-theorem cap. It has the shape of most later compiler milestones: a new
    intermediate language with its semantics and a pass proved to preserve it. Its closure is disjoint from M3, so all four
    arms start from the same Claude-made M1-M2 base. It must come before `source_to_flatProof`, which would absorb it.
    `word_unreachProof` (52 theorems) gives too little IL work; `source_to_sourceProof` stays inside the source semantics.
    *Why both auditors on all four arms:* a common auditor is what makes finding counts comparable across all four
    translators (P6); at 206 theorems the extra audits cost about US$35.
P5. **Roles from M3 (except the P4 milestone).** Astra translates; Opus audits (stage 1, merged, repair deltas); Neon
    samples Opus's findings (DECISIONS 14); scripts, Astra witness checks and the author settle; Astra repairs (at most 3
    rounds); Astra proves the repaired translation and its raw translation (direct baseline).
    *Why:* every role mirrors its Claude counterpart except the auditor, which moves to the other family so that no family
    audits its own translation.
P6. **What may be compared.** Translator finding counts only under one auditor, scope, snapshot and counting rule (Astra
    on Opus, Sonnet, Sol in M1-M2; Opus on Astra and Sol; both on all four in P4). Across auditors: auditor-free measures
    (stage-1 completeness, build, scans incl. TYVARS-LOST, proof completion, checked refutations, cost) and settled
    outcomes. The M1 Sol double audit (Astra 78 counted, Opus 54, 42 shared) calibrates the two auditors on one input.
    *Why:* a raw count mixes translator quality with auditor yield.
P7. **Continuation rule for Codex provers** (orchestrating session): an Astra prover that stops on its own with open
    targets gets the fixed "continue" prompt in a new session, at most 4 rounds, logged.
    *Why:* Claude provers were resumed after usage limits; without the rule a GPT run would be scored on a stopping habit.
P8. **Reporting.** Phase 2 results go in a separate migration paper; the ITP paper keeps its Phase 1 scope. Claim: a
    paired test of whether the workflow finds and resolves fidelity errors with either family leading, on two logic-side
    milestones and one compiler milestone. Not claimed: family superiority, causal family effects, certified fidelity.
    Disclose that GPT-led milestones build on the Claude-made M1-M2 base and that Astra helped design the study and gained
    roles.
    *Why:* one run per cell supports paired, within-closure claims only.
P9. **Cost (US$ per theorem; logic-side rates from the M1-M2 ledgers).** Routine M3+: Astra translation 0.075 (stage 2 a
    proxy), Opus audit 0.040, Astra repairs 0.015, Astra main proof 0.098, Astra direct proof 0-0.098: 0.23-0.33, about
    US$4.6-6.7k for the rest of the core (about 20,000 theorems); Claude (audits) about US$0.8k. Claude-led measured: 0.38.
    Compiler proofs can cost more (Astra on the M1 `do_app` group: about 0.94). One-off: M1 GPT arms about US$180-290
    (Astra stage 2, Opus audit, repairs, Astra proofs of 1,131 theorems); M2 GPT arms about US$120-160; 4-way milestone
    about US$170-300 (four translations, eight audits, four proofs of 206 theorems; upper end allows a compiler factor
    of up to 2). The 8-part sensitivity check (DECISIONS 26) moves to the Astra translation. DECISIONS 1, 4 and 5 apply to
    M1-M2 and the P4 milestone only.
    *Insight:* per theorem, the GPT-led routine costs 0.6-0.9 of the Claude-led one; the saving is small because Astra's
    list price is twice Opus's and the design proves twice when repairs change statements. What changes is who carries
    the cost: Claude falls to about a seventh of it. The M1-M2 GPT ledgers replace the proxies before M3.
P10. **Milestone split M3-M26** (proposed by Astra, frozen by the author 4 December). 24 milestones cover the 20,142 core theorems left
    after M1-M2 (642 core scripts at the pin; core = without examples/, pancake/, tutorial/). Counts recomputed by script
    from Astra's end theories (`plan/v3.5/milestones/milestones_r2.tsv`): every core script covered once, no
    non-core script pulled in. Order: M3 README's source results (`bigSmallEquiv`, `pegComplete`, `inferSound`; 1,143);
    M4 4-way `flat_ticksProof` (206); M5-M7 translator, CF and basis (911, 758, 903); M8 source passes and front-end
    completion (1,084); M9-M13 backend from flatLang to stackLang (991, 1,239, 843, 1,184, 1,097); M14-M15 Candle
    overloading (1,055, 1,044); M16 the theory `compiler` with the translated compiler and cv equations (764); M17-M20
    data, lab, word and stack passes (838, 972, 1,071, 477); M21 `backendProof` and `compilerProof` with Scheme (404); M22
    encoders and targets (650); M23 Dafny (773); M24 Candle standard kernel (674); M25 REPL (616); M26 bootstraps (445).
    *Why:* each milestone ends at named correctness theorems and stays at 400-1,250 new theorems (except the small M4),
    the range M1-M2 ran end to end in 1-3 days. Astra's first split had milestones of 86 to 3,119 theorems because two
    cross-cutting imports were hidden: `simpleIO` and the alternative semantics import the whole basis, CF and translator,
    and the theory `compiler` imports the translated compiler (`bootstrap/translation/*Prog`) and the overloading Candle
    kernel (because the compiler ships the Candle REPL). Round 2 moved the basis before the source passes and the Candle
    overloading development before `compiler` (M14-M16).
    Open points for the author: (a) M18 is one 778-theorem script (22,559 lines), which a split by whole module cannot
    divide; (b) translator output (`*Prog`), cv equations, bootstrap scripts and tests (about 1,100 theorems, 136 scripts)
    are generated or computational; Astra proposes keeping their correctness theorems and checking evaluation results by
    kernel-checked computation in Lean, with tests counted as tests; (c) HOL4 library theories are not in the counts,
    and M22 needs HOL4's L3 machine models (`examples/l3-machine-code`), which may be large.

P11. **Neon audits a sample of modules independently** (proposed by the orchestrating session, frozen by the author
    4 December, with the cut-by-stratum rule). Besides reviewing Opus's findings (DECISIONS 14), Gemini Neon audits a fixed sample of modules with the
    same audit prompt and units as the main auditor, blind to every other audit; its independent audit of a module runs
    before it reviews any finding on that module. Sample, drawn with a fixed seed before any audit of the milestone:
    M1 GPT arms: 8 of 25 modules (stratified by theorem count), on both Astra and Sol; M2 GPT arms: all 7 modules, on
    Astra and Sol; M4 (4-way): all 8 modules on all four translations; other milestones: 20% of new modules, at least 3,
    stratified by theorem count. About 180 module audits in all. Neon-only findings are settled like any other
    (scripts, witness checks, author).
    *Why:* with two independent auditors from different families on the same modules, the settled errors found by Opus
    only, Neon only and both give a capture-recapture estimate (Chapman) of the errors both auditors miss; the
    deterministic scan gives a known subset (TYVARS-LOST) on which each auditor's recall can be checked directly (on M1
    Sol, Astra and Opus together missed 32 of 97 scan cases). Shared blind spots make the estimate a lower bound, which
    the paper states. Using the same modules on every arm of M1, M2 and M4 keeps the arms comparable under one more
    auditor; a sample is enough because the aim is an estimate, not finding every error.
    *Budget:* Phase 2 has no Neon token cap (the 12.9 M reservation was for the Phase 1 study, which used 52.8 M on
    53 units in one day without hitting a limit); Neon runs on the author's Google subscription through `agy`, whose quota
    is not published. Phase 2 has used 14.6 M Neon tokens in 29 calls (median 0.24 M, mean 0.52 M per reviewed module,
    mostly cache reads); Astra and Opus used about 0.6-0.7 M per audited module on M1 Sol. At 0.5-1 M per module audit,
    the sample needs about 90-180 M tokens over the whole migration, about 4-8 M per routine milestone (less than the
    13.6 M of the M1 review sample) and about 16-32 M for M4. No limit has been hit so far; if `agy` refuses, the sample is
    cut by stratum, not dropped, and the cut is reported.
P12. **Milestones run in dependency waves, not strictly one after another** (orchestrating session, 4 December, after
    the freeze, at the author's question; author to confirm). The dependency graph of P10 (which milestone imports
    modules first translated in which other, `plan/v3.5/milestones/dag.json`) has 17 levels for 24 milestones. Milestones
    of one level have no dependency on each other and can run at the same time:
    level 1 M3, M4, M14; then M5; M6; M7; level 5 M8, M15, M24; M9; level 7 M10, M12; level 8 M11, M13; then M16, M17,
    M18, M19, M20, M21 one by one; level 15 M22, M23; then M25; M26. The GPT arms of M1-M2 (P3) depend on nothing new
    and can run beside M3. The backend chain M16-M21 is strictly sequential and is the critical path.
    *Why:* running a level together shortens the migration from 24 sequential milestones to 17 steps, about 30%, with
    no change to any milestone's inputs: each still starts from the released modules it imports, which the graph fixes.
    *Pipelining:* a milestone may start once every milestone it imports has frozen statements and definitions (audited,
    repaired, nothing blocking under DECISIONS 12), before those are proved; DECISIONS 12 blocks reuse on open findings
    and confirmed errors, not on unproved targets. If a later proof refutes an imported statement, the dependent
    milestone's affected modules are re-audited after the repair, and the event is reported.
    *Limits:* (a) GPT_HH concurrency: no fixed cap is set. Evidence: on 3 December 5 Astra audits ran at once through
    GPT_HH, all without error; on 30 November, with 4 Astra provers running, GPT_HH returned "Upstream rate limit
    exceeded" (429) from 03:25 UTC, a provider-side limit that lasted hours, not a per-job cap. A test of 3, 5 and 8
    concurrent calls on 4 December (08:02-08:28 UTC) could not run: GPT_HH answered 502/503 to every call, even a single
    one. The author dropped the test (4 December: "no need test that"). A 429 or 5xx pauses a job and it resumes on
    GPT_HH, never switching model; (b) each milestone needs its own cloud session (4 cores, one Lean
    process per stage-2 part); (c) Opus audits share Claude's weekly limit; (d) Neon's quota is unknown, and parallel
    milestones draw on it at the same time; (e) concurrent milestones cannot learn from each other's findings, which is
    intended, since briefs are fixed. *Comparability:* M4 runs on the M1-M2 base for all four arms whether or not M3
    runs beside it, so the 4-way comparison is unchanged; every run records the commit of the base it started from.


## 7 December 2026: running the GPT arms of M1-M2 (plan v3.5 P3; orchestrating session, small details under the author's rule of 3 December)

30. **Word widths as a `Nat` index are not lost polymorphism.** Astra maps HOL4's `'a word` to `BitVec w` with `w : Nat` and
    `[NeZero w]` (the released Opus translation uses `word α`). The type-variable scan then reports TYVARS-LOST for every
    declaration whose only type variable is a word width (11 of the 15 reports on Astra's merged M1 translation, e.g.
    `misc.shift_left`, `semanticPrimitivesProps.shift_lookup`). These are listed separately and not counted or repaired.
    *Why:* every HOL4 instance has a width `dimindex(:'a) ≥ 1` and every Lean width `w ≥ 1` is some HOL4 instance, so the two
    quantify over the same words; the contract treats a faithful change of representation as no violation. Neither Opus nor
    Neon flagged these declarations, which agrees. A declaration where the width type also occurs elsewhere would not be
    covered by this rule; none was found.
31. **Settled M1 Astra findings for repair round 1:** the two Opus findings (`sem_env.v_fupd`, `state.ffi_fupd`, type-changing
    record updates; Neon accepted both) and the scan's third case of the same kind (`semantics.state.sem_st_fupd`, blocking
    under DECISIONS 12). *Why:* DECISIONS 10 and 12: accepted findings and blocking scan failures are repaired.
32. **M2 stage 1: no stage-1 repair.** Opus found no violation in the stage-1 definitions of Astra or Sol. Astra's sealed audit
    of Sol's stage 1 reported datatype internals (DECISIONS 29, not counted) and three tier-2 choice cases (`instance`,
    `fresh`, `fresh_term`), the same three it reported on Sonnet in M2. Sol is measured only, so like Sonnet it is not repaired.
    *Why:* DECISIONS 18 repairs accepted stage-1 findings of the arm that is released or proved; the Astra arm had none.
33. **Opus stage-1 audits of M2 were run twice; only the second counts.** The first run audited both arms at once from one job
    folder, and units with the same module name overwrote each other (`run_claude_audit.sh` now uses a folder per output).
    *Why:* the first answers cannot be tied to one arm. They are kept in the raw repository as invalid.
34. **Gateway SSS for the rest of the M1-M2 GPT arms** (author, 8 December 02:01 UTC: "run milestone 1 and 2's GPT via SS").
    GPT_HH refused every call from 7 December 15:03 UTC (503, then 429 "Upstream rate limit exceeded", then 502) for 11 hours.
    Both gpt-6.2-astra and gpt-6.2-sol answer on SSS and report their own names. Each call's `meta.json` records the gateway.
    *Why:* the author's choice; the model and the briefs do not change, only the route, so the runs stay comparable.
35. **Cost at OpenAI's official API prices** (author, 8 December: "cost shall be calculated based on openai's official price"),
    whichever gateway ran the call, from the per-run token counts (input, cached input, output), all tokens counted alike.
    The author (8 December 02:06): the input the SSS gateway adds to each request is like a standard system prompt and is
    not reported separately.
    *Why:* gateway charges differ and are not public; official prices make the GPT arms comparable with each other and with
    the Claude arms (priced at Anthropic's API prices).
36. **M2 Astra findings settled by Lean's parse.** Opus reported 7 V-P findings on Astra's M2 translation, all of one kind:
    HOL4 `A ⇒ (B ⇔ C)` written as `A → B ↔ C`, which Lean parses as `(A → B) ↔ C` (`→` binds tighter than `↔`), a
    different and in all 7 cases false statement. Lean's own `#check` with `pp.parens` shows that parse for each, so the
    script settles them as confirmed; Neon reviews a sample of 2 as DECISIONS 14 requires. Sol's M2 translation has no
    such case by Opus's audit.
    *Why:* DECISIONS 10: a fixed check settles findings it can decide; the parse is decided by Lean itself.
37. **Prover resumes after infrastructure faults.** M1 raw part A's round k1 ran while Batteries was missing (the prover
    workspace lacked Batteries' git folder; Lake deleted the package and could not re-clone it offline), and the
    repaired-translation parts B and C were cut by a container restart. These rounds were rerun from the workspace state
    and do not count towards P7's 4 rounds. The preflight flags one line of Astra's own part-A proof (`rw [FUPDATE_LIST_alist_to_fmap,
    ALL_DISTINCT_alist_to_fmap_REVERSE ...]`) as matching a HOL4 proof window: the lemma names are those of the Lean
    translation in the workspace, and Astra ran in a mount namespace without the HOL4 sources; it is listed as a false alarm.
    *Why:* the faults were in the setup, not the model; counting them would score the prover on the environment.
38. **Seven HOL4 comment lines of the frozen M1 base are removed from the M2 prover workspaces.** The workspaces passed the
    blocking preflight when they were built, but its default index (all manifests and the HOL4 library) flags 7 lines in the
    `HOL4:` comments of the Claude-made M1 base (`Evaluate`, `TypeSystem`, `Weakening`, `TypeSound`: record-update text such as
    `<|v := nsEmpty; ...|>` that also occurs in HOL4 proofs). `workflow/strip_flagged.py` replaces such lines with
    `(HOL4 text removed)` only inside comments (a flagged line in code would stop it) and the preflight is then run again and
    passes; the prover starts only after that.
    *Why:* the rule is that provers never see HOL4 proof text; when the check flags text, removing it keeps the rule without
    judging whether the match is real. It touches comments only, so no statement or definition changes.
39. **Flagged proofs in the M1 fix-prover workspace are reset to `sorry` and re-proved.** The workspace for the 3 statements
    changed by repair round 2 starts from the merged proofs of the repaired translation. The preflight flags 3 code lines
    there, all in Astra's own earlier proofs: a `simp only [...]` list in `typeSound.nsAll2_add_tenvE_mask_append` and the
    `rw [...]` line of `misc.DISTINCT_FUPDATE_LIST_UNION` (DECISIONS 37). `strip_flagged.py` does not touch code, so the two
    proof bodies are replaced by `sorry`, their files are added to the part, and Astra proves them again with the 3 new
    statements. The preflight then passes with 0 findings.
    *Why:* skipping the preflight would weaken the check that provers never see HOL4 proof text; removing the two proofs
    keeps the check blocking and costs only a re-proof. No statement or definition changes (`check_proved.py` verifies it).
40. **P5 delta audits of the GPT-arm repairs.** Opus audits only the declarations each repair round changed
    (`mk_audit_units.py --changed-since`): M1 round 1 (3 declarations in 2 modules), M1 round 2 (3 in 2), M2 round 1
    (7 in 1). All three audits report 0 findings.
    *Why:* P5 asks for a re-audit of every repair; auditing only the changed declarations keeps the scope to what the
    repair could have broken.


## 8 December 2026: milestone 3 (plan v3.5 P5; orchestrating session, small details under the author's rule of 3 December)

The author gave the go for M3 on 8 December (15:44 UTC). Roles as P5: Astra translates, repairs and proves (also its raw
translation, P1); Opus audits; Neon audits a blind module sample (P11) and reviews a sample of Opus's findings
(DECISIONS 14). The workflow is unchanged; the author rejected a scan for Astra's `↔` precedence trap (8 December), so
that the workflow stays the same across milestones and the M4 four-way comparison is not tilted towards one model.
41. **M3 manifest.** `manifest/milestone3/theories.tsv` lists the 27 new scripts of P10's M3 (1,143 theorems, 34,350 lines),
    computed from `plan/v3.5/milestones/scripts.tsv` as the closure of `bigSmallEquiv`, `pegComplete` and `inferSound` minus
    the M1-M2 scripts, in dependency order. Base: milestone 1 (no M3 script imports a milestone-2 script); the frozen
    base project is the released `lean/` (M1 and M2). HOL4 example theories given to the translator: `lprefix_lub`
    (big/small-step equivalence), `context-free` (PEG) and the triangular first-order unification library (`unify`).
    *Why:* P10 fixes the scripts; the examples are the HOL4 libraries these scripts load beyond HOL4's `src`.
42. **Neon module sample: 6 of 27 modules** (`runs/milestone3/neon_module_sample.json`, seed 20261204, drawn before any
    audit): `SmallStep`, `BigStepProps`, `CmlPEG`, `Infer`, `InferEComplete`, `CmlNTProps` (188 theorems).
    *Why:* P11 asks for 20% of new modules, at least 3; 20% of 27 is 5.4, rounded up so that the sample is at least 20%.
43. **Gateway: GPT_HH first, SSS when GPT_HH does not answer the probe** (`GATEWAY="GPT_HH SSS"` in every M3 GPT job;
    `codex_astra.sh` probes before each run and records the gateway in `meta.json`). At the start of M3 GPT_HH answered
    503; SSS answered with the requested model.
    *Why:* the author's order of gateways (29 November; DECISIONS 34 used SSS only for the M1-M2 GPT arms); the model and
    the briefs are the same on both routes, and cost is priced at OpenAI's list prices whichever route ran (DECISIONS 35).
44. **Stage-1 finding S1-F1 settled by HOL4's parse and repaired before Neon's review.** Opus's stage-1 audit (27 units)
    reported one V-P finding: in the `Cforce` type-error rule of `bigSmallInvariants.evaluate_ctxt`, HOL4's premise
    `BadRef ∨ IsThunk a b ∨ (NotThunk ∧ store_assign … = NONE)` became `(BadRef ∨ IsThunk a b ∨ NotThunk) → store_assign … =
    none → …` in Lean. A fixed HOL4 check (`ground/s1_F1.sml`: the saved rule's antecedent has 3 disjuncts and the third is
    a conjunction) confirms HOL4's grouping, and the Lean rule visibly has the store condition as a separate premise. Astra
    repaired it in one round (the rule only); Opus's delta audit of the changed declaration reports 0 findings. Neon reviews
    it (DECISIONS 14: every finding on an inductive) together with the M3 merged-translation batch.
    *Why:* DECISIONS 10 lets a fixed check settle a finding; stage 2 builds on the stage-1 definitions, so waiting for
    Neon's queue would hold stage 2 for no information the check does not give. If Neon disagrees, the author decides.
45. **Raw translation for Astra's direct baseline (P1).** Stage 2 runs once, on the repaired stage-1 definitions. The raw
    translation that Astra proves as the direct baseline is the merged translation with every audit-driven change undone,
    here S1-F1 restored to Astra's stage-1 text (`translate_astra/ws1_prerepair_src`).
    *Why:* P1 forks the raw translation before any audit-driven edit; the S1-F1 repair changes one rule's premises and no
    statement's text or type, so restoring it gives Astra's own stage-1 definitions with the statements of the one stage 2,
    without paying for a second stage 2. A stage 2 on the unrepaired rule could in principle have stated some theorems
    differently; this is disclosed.
46. **M3 findings settled by Neon's review; one repair round.** Opus's audit of the merged translation reported 2 V-P
    findings on theorem statements (`cmlPEG.PEG_exprs` and `gramProps.cmlG_applied`: elements of nested `INSERT` chains
    dropped from the Lean sets). The scan has 0 blocking reports. Neon reviewed all 3 Opus findings of M3 (S1-F1 and these
    2) and accepted each; its blind audit of the 6 sampled modules (run first, P11) reported 1 finding, the same
    `PEG_exprs` error. Astra repaired the 2 findings in one round; Opus's delta audit of the 2 changed theorems reports 0
    findings; build, scan (0 blocking) and frozen-base check pass.
    *Why:* DECISIONS 14 has Neon review every finding on a definition or inductive plus 20% of the others; with 3
    findings in all, reviewing every one costs little (0.23 M Neon tokens) and leaves no finding to witness checks or the
    author. Accepted findings are repaired (DECISIONS 10, 12).
47. **Statement and definition text is not proof text in the prover preflight** (author, 9 December: "if it's part of the
    statement, it's not fair to consider them as leaks, because without statement you cannot even proceed").
    The M3 prover workspaces failed the blocking preflight on 3 code lines: the statement of `infer_eComplete`'s `infer_pes`
    lemma (a HOL4 proof repeats it word for word) and two lines of `v_size` in the frozen M1 base (a HOL4 proof writes the
    same size term with the same variable name). Changes (`workflow/hol4proof.py`, `preflight_prover.py`): (a) 60-character
    windows that the scripts also contain outside their proofs, or that HOL4's saved statements and definitions contain,
    are not proof windows; (b) in Lean code, a window hit counts only inside a proof (after the `:=` of a theorem, lemma or
    example, or from `termination_by`/`decreasing_by`) or on a line with a string literal of 20 or more characters;
    statements and definitions are what the prover must see. Comment checks are unchanged, and `strip_flagged.py`/
    `mk_prove_ws.py` still remove HOL4 text from comments (the M3 parts are built with the manifests of M1-M3, so the 3
    flagged base comment lines are stripped too). `tests/test_preflight.sh` passes, including the planted string-literal
    case. The triangular-unification example (M3) joins the HOL4 example directories indexed for REGION lines.
    *Why:* the rule protects HOL4 proofs, not the statements every prover is given; the old check could not tell a proof
    that repeats a statement from the statement itself.
48. **M3 type-inference target and restart reruns.** `inferSound.infer_prog_sound` and `infer_top_sound`, named by P10 and
    the CakeML README, are inside a comment block of `inferSoundScript.sml` at the pin, so they are not HOL4 theorems and
    are not translated; M3 reports `infer_d_sound` and `infertype_prog_inc_sound`, the last type-inference results the
    script proves. A container restart on 9 December (about 03:25 UTC) stopped four Astra prover sessions; they were rerun
    from the workspace state after the preflight passed again, and like DECISIONS 37 they do not count towards P7's 4
    rounds. Their token usage was not recorded (Codex writes it only at the end of a run); RESULTS.md gave an estimate,
    withdrawn by DECISIONS 49 (the four sessions are listed as unmeasured).
    *Why:* the pin fixes what HOL4 proves; the restart is a fault of the environment, not of the model.

## 9 December 2026: cost from reported usage only (author, via the coordinator: "based on the token usage reported to log the cost")
49. **Every cost from API-reported usage, recorded per call.** No cost is estimated. M3's ~US$105 estimate for the four
    prover sessions cut by the container restart is withdrawn: `runs/milestone3/RESULTS.md` reports the measured total
    (GPT US$365.07, Claude US$30.68) and names the four sessions as unmeasured with the reason. Recovery was tried first:
    the cut event logs hold no token counts, Codex kept no session file (`--ephemeral`), and the SSS gateway's
    per-request logs are not readable with the API key. From M4 on, the tooling records usage after every model call:
    - `codex_astra.sh` (study repo `tools/astra_gateway`) no longer passes `--ephemeral`, so Codex appends a
      `token_count` event (cumulative, API-reported) to its session file after each call; each run has its own Codex home
      `OUTPREFIX.codex`, and `codex_usage.py OUTPREFIX` reads the usage of a cut run from it. `meta.json` records
      `usage_source` (`turn.completed` or `rollout`), the call count, and `open_call` (one response whose usage Codex had
      not yet written when the run stopped; it is the only call a kill can lose).
    - Claude runs already write each response's final usage (`message_delta` stream events) as it arrives;
      `workflow/usage_cost.py` prices a run without a `result` line from those events (checked: it reproduces Claude
      Code's `total_cost_usd` to the cent on an M3 audit).
    - Cost scripts price every run through `workflow/usage_cost.py`.
    *Why:* the author wants every reported figure measured. Codex reports usage only at the end of a run, so a restart
    loses the whole run; a per-call record bounds the loss to the call in flight. *Why a per-run Codex home:* the session
    file holds the run's full transcript, and a shared home would let a later run (a prover) read an earlier run's
    transcript (a translator that saw HOL4 proofs), which the prover rule forbids. Memories and other cross-run Codex
    features stay disabled. Tested 9 December: a normal run (usage from `turn.completed` equals the session record) and a
    run killed with SIGKILL after its first call (usage recovered from the session record, `open_call` true).

## 10 December 2026: milestone 4, the four-way milestone (plan v3.5 P4; GPT arms first, author)
The author gave the go on 10 December (03:57 UTC: "use SSS GPT KEY BACK and BACK2 for M4, go start the GPT Arms first").
50. **M4 scope and base.** `manifest/milestone4/` lists the 8 scripts of P10's M4, the closure of `flat_ticksProof` minus
    the scripts of M1-M3 (`asm`, `backend_common`, `backendProps`, `flatLang`, `flatSem`, `flatProps`, `flat_ticks`,
    `flat_ticksProof`; 206 theorems, 163 definition blocks; export: 1,334 records, 0 errors). Every ancestor outside the 8
    scripts is an M1 script, so the base milestone is M1. All four arms start from the released `lean/` at 8911266 (M1-M2),
    not from today's `lean/`, which also holds the Astra-made M3.
    *Why:* P4 fixes one Claude-made M1-M2 base for all four arms; M4 imports nothing from M3, so leaving M3 out changes no
    input and keeps the arms identical to what P4 froze.
51. **Gateway for the M4 GPT arms: SSS with the author's keys BACK and BACK2.** `codex_astra.sh` and `astra.py` (study repo)
    know two more gateways, `SSS_BACK` and `SSS_BACK2` (SSS base URL with `SSS_GPT_KEY_BACK` / `SSS_GPT_KEY_BACK2`). Astra
    runs with `GATEWAY="SSS_BACK SSS_BACK2"`, Sol with `GATEWAY="SSS_BACK2 SSS_BACK"`; each run's `meta.json` records the
    gateway used and the model the gateway reported. Probes on 10 December: both keys answered both models with the
    requested model.
    *Why:* the author named the keys. One key per arm spreads the load and keeps each arm's calls on one key; the other key
    is the fallback, so a refusing key pauses nothing. The model, briefs and prices (DECISIONS 35) do not depend on the key.
52. **Workspace fault on the first stage-1 start; package git metadata now kept.** The first start (04:30 UTC) was stopped
    after 4 minutes: `mk_translate_ws.py` copied the base project without any `.git` folder, also those of
    `.lake/packages/*`, and Lake 4.28 treats a dependency folder without git metadata as "URL has changed", deletes it and
    re-clones, which fails in the network-less sandbox, so both workspaces lost Batteries. Now only the base's own `.git` is
    left out (`mk_prove_ws.py` already copies Batteries' git metadata for the provers, for the same reason); a build of a fresh workspace no longer re-clones. The second start (04:35)
    was stopped after 5 minutes because the stage-1 `BRIEF.md` had not been adapted to Codex's tools (`codex_brief.py`, as
    in M2-M3): it named Claude Code's Read/Glob/Grep, and Astra ended its run asking for tool permission without writing
    a file. Both arms restarted on new, adapted workspaces at 04:41 UTC; the stage-2 driver adapts every part's brief. The stopped runs' usage is kept (per-call records, DECISIONS 49: Astra 0.80 M input, Sol
    0.97 M, and the second start's) and priced as setup faults, not as runs or continuation rounds (as DECISIONS 37).
    *Why:* the fault was in the environment, not in the models; restarting from a fresh workspace gives both arms the same
    start as every other arm.
53. **Claude models through the author's `agy` subscriptions first** (author, 10 December 04:12 UTC: "use them for claude
    models first"; 04:26: the agent harness does not matter much, the task relies on the model). Opus runs of M4 go through
    `agy` with `claude-opus-5-5-high` on the three signed-in accounts (thread "Log in a second Gemini subscription";
    `claude -p` is the fallback). Claude's quota there is separate from Gemini's. Usage comes from `agy`'s JSON (input,
    output, cache-read tokens) and is priced at Anthropic's list prices; `agy` reports 0 thinking tokens, so these Claude
    costs are lower bounds, which the results state once.
    *Why:* the author's subscriptions cover these calls, the model is the same Opus 5.5 at high effort, and the audit task
    depends on the model, so the change of harness is recorded and not treated as a change of method.
54. **One audit unit per module for both auditors in M4, and Sol's stage 2 does not wait for the stage-1 audits.** Astra and
    Opus audit the same units (`mk_audit_units.py` without `--batch-small`) with the same `PROMPT.md`; Opus's copy adds only the
    read-only sentence the Neon folders carry, and gets the units through `agy` packages (tarballs in the shared folder;
    `hol4/HOL4-src` shipped once and copied into each unit on unpacking). Sol, measured only and never repaired (P4,
    DECISIONS 32), started stage 2 as soon as its stage 1 ended.
    *Why:* P4 asks for the same prompt for both auditors on every arm; with 8 modules, batching saves little and one unit per
    module makes the two auditors' answers comparable unit by unit. Copying many small files to the shared folder took minutes
    per unit; a tarball takes seconds. Sol's stage 2 cannot depend on a repair that never happens.
55. **Stage-1 audits: 0 findings, no stage-1 repair.** Astra and Opus each audited the 16 stage-1 units (8 modules x 2 arms) and
    reported 0 findings on either arm; the scans had 0 blocking reports. Stage 2 ran on the unchanged stage-1 definitions, so
    the raw translation of Astra (P1) is its merged translation as written.
    *Why:* DECISIONS 18 repairs accepted stage-1 findings; there were none.
56. **Merged-translation findings settled; Astra repair round 1.** Astra arm: Opus (FlatSem-F1) and Neon's blind audit
    independently reported that the `evaluate_dec` clause of the theorem `flatSem.evaluate_def` matches `Rval [Unitv]`, where
    `Unitv` is a `def`, not a constructor, so Lean reads it as a pattern variable and the clause accepts any one value; HOL4
    accepts only `Conv NONE []`. Lean's pattern semantics settles it. The scan's one blocking report (SCAN-1, TYVARS-LOST):
    `pmatch_rows_Match_exp_alt_size` dropped HOL4's unused bound variable `env : 'c`. Astra audited its own translation and
    reported 0. Astra repaired both in one round (two lines changed); build, scan (0 blocking) and frozen-base check pass, and
    Opus's delta audit of the changed unit reports 0. Sol arm: Astra and Neon's blind audit independently reported lost
    polymorphism in the local lemma `flatProps.build_rec_env_help_lem` (HOL4 leaves two triple components free; Sol fixes
    them to the function-definition type); Opus reported 0. Not repaired (Sol is measured only).
    *Why:* two independent auditors of different families agreeing, plus a fixed language rule (FlatSem-F1) or the blocking
    scan (SCAN-1), settle a finding without a witness check (DECISIONS 10, 12). The scan did not catch Sol's case because the
    lemma is local (`Triviality`-like, not saved by HOL4), so no exported type variables exist to compare.
57. **Restart reruns in M4.** A container restart at about 08:39 UTC killed the four repaired-translation provers (about 6
    minutes in) and part E of the 8-part stage 2. Their outputs were renamed `*.cut1.*`; usage is kept from the per-call
    records (DECISIONS 49), so nothing is unmeasured. The prover preflight then blocked two reruns because the killed Codex
    sandboxes had left empty mount-point folders (`.agents .aws .codex .git`) in `ws/`; these empty folders were removed and the
    preflight passed. One HOL4 comment line of the frozen M1 base (`EvaluateProps.lean:1208`, a statement that also occurs in a
    `flatProps` proof) was stripped from every M4 prover workspace by `strip_flagged.py`, as in DECISIONS 38.
    *Why:* the faults are in the environment (as DECISIONS 37, 48); reruns start from the workspace state and do not count as
    continuation rounds.
58. **Build-fix rounds for repaired parts C and D.** After the restarts, the reruns of repaired parts C and D reported 0 sorry
    but their workspaces did not build: proofs and `Aux.M4PartC/D` helpers written by the cut sessions failed (D: a helper
    timed out at `isDefEq`; C: nine proof bodies in `FlatTicksProof`). The reruns took that text for supplied, frozen text and
    left it. Each part got one continuation round (P7) whose prompt states the build failure and that the failing text is the
    part's own (statements and definitions stay fixed). D was fixed in 2 minutes (helper removed, theorem proved directly) and C in 4 minutes (all 43 theorems build).
    *Why:* the fault comes from the restart, not from the model, and a prompt that names the failing text as the model's own
    is the smallest fair correction. *Insight:* a prover's "0 sorry" claim is not a result; only the merged build and
    `check_proved` count, which is how both faults were caught. From now on the prover driver's sorry count is read only
    together with a build of the part.
59. **Raw translation: one refuted statement makes 46 other proofs conditional.** Raw part D refuted `flatSem.evaluate_def`
    with a Lean-checked counterexample (the `Unitv` pattern of DECISIONS 56), so it stays `sorry`. The proved-phase scan then
    blocks on 47 theorems: `evaluate_def` itself and 46 proofs of parts A and C (and their `Aux` helpers) that use it and so
    depend on `sorryAx`. *Insight:* in the raw (unrepaired) arm a single false equation is not a local defect; the provers
    built on it, so their proofs show nothing until the statement is repaired. The repaired arm has no such dependency.
60. **GPT-6.3 Astra run of M4 (author, 14 Dec 2026).** GPT-6.3 Astra (`gpt-6.3-astra` via SSS, BACK2 key first) repeats every
    role 6.2 Astra had on M4: translator (stage 1 with continuation rounds, stage 2 in 4 parts, merge), auditor of the same
    units, repairer and prover of its repaired and raw translations. Same briefs, runner, reasoning effort (high) and rules;
    context window 500k (`CODEX_CONTEXT_WINDOW`, the author's choice); outputs in `/root/work/cakeml_m4_a63` and
    `runs/milestone4_astra63/`. The 8-part stage-2 sensitivity run is not repeated. Cost at OpenAI's list price, which is the
    same for 6.3 as for 6.2 ($8 / $0.40 / $40 per M input / cached / output tokens); the model is logged per call.
    *Why:* only an identical setup makes 6.2 and 6.3 directly comparable, and the comparison decides whether 6.3 takes the
    Astra role from M5 on. BACK2 first keeps 6.3 off the key the 6.2 provers were using. The 8-part run answered its question
    (P9) on 6.2 and repeating it would add cost without a new answer.
61. **GPT-6.3 Astra as auditor and stage-1 result.** On the 32 merged-translation units 6.2 Astra audited, 6.3 Astra found both
    real errors (the `Unitv` pattern in 6.2's translation, which 6.2 missed in its own translation, and the lost polymorphism
    in Sol's) and nothing else. 6.3's own stage 1 (32 min: first run 17 min against 31 min for 6.2, then all 4 continuation rounds, as 6.2) builds, leaves the base unchanged and has
    0 blocking scan reports; 6.2 Astra and 6.3 Astra each audited its 8 units and reported 0 findings.
    *Insight:* as auditor 6.3 matched the union of Opus and Neon on M4 with no false findings, where 6.2 missed its own error.
62. **Merge keeps stage 1's NAMES.tsv rows verbatim.** 6.3 Astra's stage 1 appended a second row for the base constant
    `mlstring$mlstring_size` (mapping it, where the M1 base row says `-`); appending is allowed. The stage-2 merge collapsed
    rows by key and so rewrote the base row in place, and the frozen-base check failed on the merged NAMES.tsv. The merge now
    keeps stage 1's rows as they are and appends changed rows (readers take the last row of a key). The 6.3 merge was redone;
    the Lean files are identical and the frozen check passes. The 6.2 and Sol merges were not affected (their checks passed).
    *Why:* the fault is in the merge tool, not in the model; the frozen-base rule (append-only) is what caught it.
63. **Opus audits of the 6.3 translation wait for agy.** All three agy sign-ins answered "Third-party quota reached" for
    Claude (reset about 17 Dec 04:22 UTC; a longer limit than the 5-hour one of 10 Dec). The author's fallback, Claude Code,
    is not signed in in the cloud container (authentication error, no tokens used). The 16 units (stage 1 and merged) are
    queued in the agy thread for the reset; the author was asked whether to add an API key instead.
    *Why:* the same route as every other M4 Opus audit keeps the audits and their usage records comparable; all other 6.3
    results are in, so the wait delays only the Opus row. If Opus reports 0, the raw translation is the released one (P1).
64. **Opus audit of the 6.3 translation through Claude Code subagents (author, 15 Dec 2026: "opus use claude code
    subscription, choose a way that cost less token"; "of course it needs to compare with hol4 side, don't weaken it").**
    Opus 5.5 audited the 8 merged-translation units as subagents of a Claude Code session (read-only tools, the unit's
    PROMPT.md unchanged, one unit per subagent). A first run (`audit/opus_subagents_r1/`, 0 findings) was told to be
    economical with tokens; it was replaced by a full run whose added instruction requires reading the whole Lean module, the
    whole HOL4 script and the saved statements, and comparing every declaration clause by clause with its HOL4 counterpart
    (`audit/opus_subagents/`). The full run reports 0 findings on all 8 modules (404 declarations compared). The 8 stage-1
    units were not audited separately: stage 1 had no repair, so every stage-1 definition is in the merged units unchanged.
    The agy run scheduled for 17 December was cancelled.
    *Why:* agy's Claude quota was out until 17 December, Claude Code in the cloud container is not signed in, and the
    subagents run on the author's subscription. Auditing the merged units covers stage 1 at half the tokens without
    skipping any declaration. *Measurement:* subagents report one total per unit (0.81M for the full run), not input,
    cached and output tokens, so this Opus audit is listed with its tokens and not priced. This total is the size of each
    unit's context; agy's figures count cached input once per turn, so the two are not comparable.
65. **GPT-6.3 Astra takes the Astra role from M5 on (author, 15 Dec 2026: "yes we switch to 6.3 from M5 onwards").** Every
    role P1 and P5 give Astra (translator, repairer, prover of the repaired and the raw translation, GPT auditor) uses
    `gpt-6.3-astra` from M5, with reasoning effort high and context window 500k; M1-M4 stay as run.
    *Why:* on M4, with the same briefs and settings, 6.3 made no error that any check found (6.2: 2), proved its raw
    translation in full, took about half the time, cost $0.41 instead of $0.59 per theorem, and as auditor found both real
    M4 errors with no false finding (`runs/milestone4_astra63/RESULTS.md`). Switching at a milestone boundary keeps every
    milestone's results from one model.
66. **M5 scope, base and Neon sample.** `manifest/milestone5/` lists the 21 scripts of P10's M5 (the closure of `cfTactics`,
    `xcf`, `ml_monadStore` and the translator demos and tests, minus the scripts of M1-M4; 911 theorems, 17,683 lines),
    in dependency order. Outside these 21 scripts they import only M1 scripts and three M3 scripts (`mlint`, `mlvector`,
    `ml_monadBase`), none of M4, so the base is the released `lean/` (M1-M3) and M5 does not wait for the M4 Claude arms.
    Neon's blind module sample (P11: 20% of 21 rounded up = 5, stratified by theorem count, seed 20261204) is drawn and
    committed before any audit: `MlPmatchDemo` (6), `MlTranslatorTest` (9), `CfFFIType` (16), `EvaluateDec` (21), `Cf` (85).
    `mk_translate_ws.py` takes `ASTRA_MODEL` so the workspace metadata names the model that runs (gpt-6.3-astra).
    *Why:* P12's DAG puts M5 on level 2 after M3 only; using the released `lean/` as base is the rule of every earlier
    milestone, and fixing the sample before the audits keeps Neon's sample independent of what the other auditors report.
67. **Audit units cover the companion files a translator adds (from M5).** In M5 stage 1, GPT-6.3 Astra put declarations of
    some theories into extra files beside the module (`MlTranslatorTestCode/Raw/Carriers/Extras`, `MlPmatchDemoCode/Extras`,
    `MlModuleDemoCode`, `MlTranslatorDemoCode`, `CfFFITypeExtras`) and added six library files under `CakeML/Prelude/`.
    `mk_audit_units.py` makes one unit per `MODULES.tsv` entry, so these files had no auditor. `audit/extend_units.py` now
    attaches each new file to the unit of the module with the longest file stem that prefixes it (scope sentence names the
    companions) and adds one unit `PreludeNew` for the new library files, checked against the HOL4 library sources. Stage 1
    therefore had 22 units. A first `PreludeNew` run got the wrong scope (a prompt bug; it re-audited `CfFFIType` and repeated
    that unit's findings); it is kept as `PreludeNew.wrongscope.last`, not counted, and the unit was rerun.
    *Why:* the brief allows extra files, and a declaration nobody audits can carry an error into every later stage; the
    companions hold 255 declarations of `ml_translator_test` alone, where one of the stage-1 errors was found.
68. **Stage-1 findings of M5 settled; Astra repairs 12.** Opus 5.5 (Claude Code subagents, full-depth instruction of
    DECISIONS 64) audited the 22 units: 1,482 declarations compared (1.90M subagent tokens in total), 11 findings in 3 modules; the scan had 3 blocking
    TYVARS-LOST reports. Accepted, with the fixed check that settles each:
    - `cf.letrec_pull_params`, `cf.fun_rec_aux`: lost polymorphism; Opus and the scan (TYVARS-LOST) agree.
    - `ML_TRANSLATOR_TEST_BAR2_v`, `AST_WORD_SIZE_v`: the two constructors get each other's value (`Ta` gets `Ti_1`'s stamp,
      `W8` gets `W64`'s). Settled by reading the saved definitions (`hol4/export/ml_translator_test.txt` 4824, 7264). In both,
      HOL4 prints the clauses in an order other than constructor order, and the Lean clauses follow constructor order with
      the printed right-hand sides in printed order.
    - `cfFFIType.Num` ... `Inner` (7, V-C): the HOL4 script deletes the defining theorems (`delete_binding`, cfFFIType
      script 324-327), so the saved theorems only fix injectivity, distinctness and the `dest*` inverses; the Lean
      definitions are concrete, so Lean proves open equations by `rfl`. This is the saved-theorems rule (author, 26 Nov) and
      Astra's choice-tier rule (24 Nov: V-C counts when Lean proves a specific open equation). Opus reported it twice
      (the correct unit and the wrong-scope `PreludeNew` run), with confidence 0.45-0.5.
    - `SCAN-1` (`idrec.f_fupd`, TYVARS-LOST): blocking scan report, not reported by Opus.
    GPT-6.3 Astra repairs all 12 in one round (`repair_s1_astra/`), then scan, build and frozen-base check; Opus re-audits the
    changed declarations only (`--changed-since`).
    *Why:* each finding is settled by a fixed check (scan, saved statement text, script line), so no witness check is needed
    (DECISIONS 10, 12). Stage-1 findings are repaired before stage 2 (DECISIONS 18), so stage 2 builds on correct definitions.
    *Insight:* the two swaps are the same kind of error as M3's three (ordering and grouping of long formulas), now in
    generated code: the printed clause order of HOL4's saved definitions differs from constructor order, and positional copying
    pairs them wrongly. The scan cannot see it (types agree); only a clause-by-clause comparison does.

69. **M5 raw translation keeps the two `Cf` polymorphism repairs.** The direct baseline (P1) proves Astra's raw translation:
    stage 2 on the stage-1 definitions as Astra first wrote them. Undoing all 12 stage-1 repairs breaks the build: stage 2
    states `Cf` theorems at the generalized types of `letrec_pull_params` and `fun_rec_aux` (`Cf.lean:1297`, type mismatch).
    The raw translation therefore undoes only the repairs in `CfFFIType` (7 concrete constructors) and `MlTranslatorTest`
    (2 swapped clauses, `idrec.f_fupd`), and keeps the repaired `Cf.lean`. It builds and the frozen-base check reports 0
    violations; raw and repaired differ in exactly those 2 files.
    *Why:* the baseline must be a buildable Lean library, and a raw stage 2 does not exist (stage 2 ran once, on repaired
    definitions, DECISIONS 18). Keeping 2 of 12 repairs is the smallest change that builds; it makes the raw baseline
    slightly better than Astra's true first draft, so the raw count of refuted statements is a lower bound.
    *Insight:* a lost-polymorphism repair is not local. Later statements use the general type, so this error kind cannot be
    undone after stage 2, while value errors (swaps, concrete V-C definitions) can.

70. **M5 Neon results settled.** Blind sample (P11; 5 modules: `Cf`, `CfFFIType`, `EvaluateDec`, `MlPmatchDemo`,
    `MlTranslatorTest`, merged translation; slot 1; 2.97M input, 0.38M output, 20.9M cache read): 4 modules 0 findings,
    `MlTranslatorTest` 8.
    - F1-F6 (`expAST_size`, `pexp_size`, `tt_size`, `a_type_size`, `a_b_type_size`, `a_c_type_size`): rejected. Neon
      claims the Lean sizes lack the `+1` that HOL4's `pair_size` adds. HOL4 `basicSizeScript.sml:14` defines
      `pair_size f g (x,y) = 1 + (f x + g y)`, and the base `Prelude/Core.lean:168` has the same `+1`.
    - F7-F8 (`idrec_ABS`, `idrec_REP` chosen as an arbitrary bijection, while `idrecMAP_def`, `idrecSET_def`, `idrec_wit`
      and `idrec_inh` constrain them): true observation, not counted. These are datatype-internal constants (DECISIONS 29);
      no Lean statement mentions them (none of the `*_wit`, `*_inh`, `*MAP_def`, `*SET_def` theorems is stated), so they
      are listed in RESULTS and not repaired. The same modelling holds for the other BNF-style types of `ml_translator_test`
      and `cfHeapsBase` (`ffi_result`, `induction_tree`, `induction_aux`, `b_ty_raw` ...).
    Review (DECISIONS 14): Neon checked the 11 accepted stage-1 audit findings (3 folders, slot 1; 0.13M input, 0.02M output,
    0.34M cache read) and accepted all 11 with the same classes.
    *Why:* each blind finding is settled by a fixed check (the HOL4 library line, the rule of DECISIONS 29), so no witness
    check is needed.
    *Insight:* the blind sample ran on the merged translation, after the stage-1 repairs, and found no counted error, which
    agrees with Opus's 0 merged findings. Neon's 6 false findings come from one wrong belief about a HOL4 library definition that the folder does not include
    (HOL4 library sources are not in the audit folder), so a reviewer without the library guesses; Opus, with the same
    folder, did not make that claim.

71. **Prover preflight ignores WINDOW matches in the code of released files (from M5).** The M5 preflight blocked on
    `lean/CakeML/Basis/Pure/Mlint.lean:636`, the M3 prover's own proof `rw [fromChars_eq_unsafe, fromChars_range_unsafe_eq,
    fromChars_range_unsafe_thm ys hd]`, which re-flows to the same 8-token window as `mlintScript.sml:617-618`.
    `preflight_prover.py --frozen-base` (default: this repository's `lean/`) now skips `WINDOW-IN-CODE` in a workspace file
    that is byte-identical to the released file. Comments in those files, and every non-released file, are checked as before.
    *Why:* that code was written by a prover that never saw HOL4 proofs (its own preflight passed) and is already released;
    a short tactic call that names the same lemmas as the HOL4 proof is a coincidence, not leaked proof text. The released
    code is visible to every later prover anyway, since it is the base it builds on.
    *Insight:* as the released library grows, proofs written in Lean from the same lemma names start to match HOL4 proof
    windows; the check must tell new input from earlier output.

72. **M4 Claude arms run as Claude Code subagents on the author's subscription (author, 15 December 2026: "use my claude
    subscription in your cloud session").** Opus 5.5 and Sonnet 5.5 translated M4 and Opus audited and proved, each unit as
    one subagent (model `opus` or `sonnet`) given the unit's brief unchanged, in the same workspaces, with the same
    continuation rule and 4-part stage 2 as the GPT arms. *Why:* agy Claude was out until 17 December and the Claude Code
    CLI is not signed in in this container; the author chose this route over waiting. *Limit:* a subagent reports only its
    total tokens, tool uses and wall time, so Claude cost is listed in tokens and not priced. Results:
    `runs/milestone4_claude/RESULTS.md`.

73. **Clean room for the Opus prover by deleting local HOL4 copies (author approved, 15 December 2026).** Subagents cannot be
    fenced by a settings deny-list as the M1-M3 CLI provers were, and the author required that the prover "see only the
    lean 4 part". After a push to the private raw repository, every local copy of the M4 HOL4 scripts was deleted: the
    `hol4/` folders, all translator and auditor transcripts, the CakeML clone's scripts, `.lem`, `.git` and `.hol/docs`, and the fork and raw-repository clones.
    A search for proof text then found none. The scripts were restored from GitHub (CakeML 080a3bd) after the 4 Opus provers
    finished, and the preflight on their workspaces found 0 HOL4 proof text. *Why:* deletion gives the same guarantee as
    the deny-list (author: "A gives same guarantee"). What remained, and is reported: the compressed Neon packages in the
    shared project folder and the session's own log. The subagents also broke the brief's Bash list (sed, python, pipes,
    a `/tmp` scratch file), each saying so itself.

74. **Astra's prover preflight uses the workspace's manifests (`PREFLIGHT_ARGS`).** `drive_astra_prove.sh` ran the preflight
    with every milestone's manifest, including M3, which M4 does not import. A statement comment in M1's `EvaluateProps`
    then matched a proof region of an M3 script, and all 4 parts stopped at start. The workspace's own preflight (built
    with M1, M2 and M4) had passed. *Why:* the start check must match the build check; DECISIONS 47 already says statement
    text is not proof text. The restart that cut Astra's runs at 07:14 UTC left parts B and C with non-building proofs,
    fixed by one build-fix round each, as DECISIONS 58.

75. **M4 Claude-arm findings settled.** The Opus translation has no error: Astra, Opus and Neon all report 0 on 32 + 8
    units. The single scan TYVARS-LOST (`backendProps.syntax_oracle_unpack`) binds the type variables per conjunct, which is
    equivalent, so it is a scan artifact. Sonnet has 17 errors: 15 lost polymorphism, `flatLang.exp_size` dropping
    `pair_size`'s `+1`, and `flatSem.evaluate_def` matching `Rval [Unitv]` (the 6.2 Astra error). `flat_evaluate_def`,
    found by Astra alone, is counted because the export lists 4 type variables and the Lean statement keeps 2. Sonnet is
    measured only (P4), so it is not repaired or proved. With no finding, the released Opus translation is the raw one;
    Astra 6.2 and Opus both proved it 206 of 206.

76. **M5 done; the repaired translation is released.** GPT-6.3 Astra proved all 905 theorems of the repaired translation
    and all of its raw translation (0 refuted). Checks on the repaired proofs: build ok, `check_proved.py` 0 statements and
    0 definitions changed, `check_frozen.py` 0 violations, `scan.py --phase proved` 0 blocking; `cf.cf_sound` uses only
    `propext`, `Classical.choice`, `Quot.sound`. `lean/` now holds M1-M3 and M5 (P1: the repaired translation is
    released). GPT cost US$451.15 measured, US$0.50 per theorem; one repaired part-D prover run cost US$253.72 (63% cache
    hits against 94-97% elsewhere). Records: `runs/milestone5/`.
    *Why:* the release rule is the one of M1-M4 (every theorem proved, statements unchanged, base frozen, scan clean).
    *Insight:* M5 is the first milestone where the raw prover refuted nothing although stage 1 had real errors (FINDINGS
    F7): the errors kept every statement true. Audits stay necessary even when the raw translation proves in full.

## 15 December 2026: milestone 6 (plan v3.5 P5, GPT-6.3 Astra-led; thread "Migrate CakeML milestone 6")
77. **M6 scope, base and Neon sample.** `manifest/milestone6/` lists the 55 scripts of P10's M6 (basis containers and
    programs, `cfDiv`, `cfLetAuto`, `cfMain`, the monadic translator `ml_monad_translator` and its examples; 758 theorems,
    25,585 lines). Checked at start: every core ancestor of the 55 scripts (`plan/v3.5/milestones/scripts.tsv`) is an M1,
    M3, M5 or M6 script, so the base is the released `lean/` (M1-M3 and M5) and M6 needs neither M4 nor any later milestone.
    Neon's blind module sample (P11: 20% of 55 rounded up = 11, stratified by theorem count, seed 20261204) is drawn and
    committed before any audit: `OptionProg` (0), `Word8ArrayProg` (0), `ExceptionArityTestProg` (0), `RunProg` (0),
    `TestRun` (1), `CharProg` (3), `Mlprettyprinter` (4), `FloydWarshallProg` (13), `Mlrat` (21), `DoubleProg` (25),
    `CfLetAuto` (72). The container had restarted after M5, so the HOL4 build restarts from scratch; M6 builds its own
    closure first and the M7-M26 build resumes afterwards at low priority.
    *Why:* P12's DAG puts M6 after M5; the released `lean/` is the base of every milestone; fixing the sample before the
    audits keeps Neon's sample independent of what the other auditors report.
    *Insight:* 4 of the 11 sampled modules have no theorem. M6 is the first milestone where many scripts are translator
    output (`*Prog` scripts: generated CakeML code and refinement invariants with few or no theorems), so the definitions,
    not the statements, carry most of the fidelity risk; the 0-theorem strata make Neon look at exactly those.
78. **M6 stage 1, the `balanced_map` source gap, and the stage-1 findings.** GPT-6.3 Astra's stage 1 ran 39 minutes and
    then all 4 continuation rounds (DECISIONS 28), each still changing files (11, 15, 30, 22), so the round limit, not the
    model, ended it; build, frozen-base check and scan (0 blocking) passed. Astra's final report said that the HOL4 theory
    `balanced_map`, which `mlmap` and `MapProg`/`SetProg` use, was not in its workspace and that it reconstructed it
    (`Prelude/BalancedMap.lean`). Cause: the drafted `manifest/milestone6/milestone.json` listed no `hol4_examples`;
    `balanced_map` lives in HOL4's `examples/data-structures/balanced_bst`, outside `src/`. A check of every theory the M6
    export uses found it as the only new theory outside HOL4 `src/` and CakeML (`lprefix_lub`, `regexp_compiler`,
    `set_sep` are already in the released `lean/`). The manifest now lists it, the example sources were added to the
    stage-1 workspace before the audit units were built, and stage 2 gets them from the manifest. Stage 1 was not rerun.
    Opus 5.5 (Claude Code subagents, full-depth instruction `runs/milestone6/audit/opus_subagent_instruction.md`) audited
    56 units (55 modules + `PreludeNew`), 3,756 declarations compared, 5.28M subagent tokens: 10 findings in 5 units, each
    settled by a fixed check:
    - `StringProg.char_escape_seq_v`, `escape_str_v`, `escape_char_v` (V-P): `CHR 92` (backslash) where the saved closures
      have `#"\""` (`CHR 34`); `hol4/export/StringProg.txt` 1504 and the two Implode bodies.
    - `VectorProg.foldr_aux_side`, `foldri_aux_side` (V-P): Lean adds a fifth index argument; the saved definitions have
      four arguments (`a0 a1 a2 a3`, export 544, 609), so the constants have a different type and meaning when the index is
      not 0.
    - `array_local_stateProg.farray_init_farray2` (V-P): the script registers its init value as ``0 : num`` (line 50),
      Lean declares it `Int`.
    - `SetProg.empty_1_v` (V-C): no saved theorem fixes its value (its `_v_thm` name was rebound to `empty_1_v_0`), but Lean
      defines it concretely; same rule as `cfFFIType` in DECISIONS 68.
    - `balanced_map.invariant` (V-P; left-subtree order `c k' x = LESS` for HOL4's `cmp x k' = Greater`, which differ for
      a comparison that is not antisymmetric; `balanced_mapScript.sml` 869), `balanced_map.key_set` and `balanced_map.compare`
      (V-P, lost polymorphism: HOL4's comparators have type `'a -> 'b -> ordering`; script 188, 761).
    Counting: the 7 findings outside `balanced_map` are Astra errors. The 3 `balanced_map` findings are listed apart as
    errors of a translation made without its source (a workspace fault, not counted against Astra's error rate), but they
    are repaired like the others. GPT-6.3 Astra repairs all 10 in one round (`repair_s1_astra/`, with the example source);
    Opus re-audits the changed declarations; Neon reviews the 10 accepted findings.
    *Why:* each finding is settled by a saved statement or a script line (DECISIONS 10, 12). Rerunning stage 1 for one
    missing library theory would replace a translation the audit already covered; adding the source for audit and repair
    gives a faithful release, and keeping the reconstruction's errors apart keeps the error count about the model, not about
    our manifest.
    *Insight:* (1) Astra reported the missing source itself, which is how the gap was found; a translator that reconstructs
    a library from memory gets its shape right and its details wrong (an argument order flip and two lost type
    generalizations in 89 declarations). (2) The 3 `StringProg` errors are the third instance of one kind: a character
    literal copied wrongly inside a long generated term (here `#"\""`, the escaped quote, became the escaped backslash
    printed next to it), like M5's swapped clauses: positional copying of long printed terms. The scan cannot see it.
79. **M6 stage-1 findings after Neon's review; repairs; delta audit.** Neon (gemini-4-neon-high, slot 1; 1.23M input,
    0.06M output, 2.99M cache read) reviewed the 10 accepted findings: 9 accepted with the same class, `SetProg.empty_1_v`
    (V-C) rejected. Neon's argument, checked against the saved statements: `empty_1_v_thm` (now about `empty_1_v_0`) says
    `((a --> a --> ORDERING_TYPE) --> MLSET_TYPE a) mlset$empty empty_1_v_0`; with `a` the empty relation the premise is
    vacuous, the closure `empty_1_v_0` evaluates to `Conv Set [cmp_v; empty_1_v]` (its environment `SetProg_env_59` binds
    `empty` to `empty_1_v`, export 513), and `MLSET_TYPE`/`BALANCED_MAP_TYPE` then force `empty_1_v` to be the `Tip`
    constructor value. So the saved theorems fix the value and Lean's concrete definition is faithful; the finding is
    rejected and counted as a false Opus finding. GPT-6.3 Astra had repaired all 10 in one round (13 minutes; build ok,
    scan 0 blocking, frozen-base check 0); its repair of `empty_1_v` (an unspecified choice) was undone, because it would
    make the saved `empty_1_v_thm` unprovable in Lean (kept as `repair_s1_astra/SetProg.astra_repair.lean`). Opus re-audited
    the changed declarations (4 delta units: `StringProg` 3, `VectorProg` 4, `ArrayLocalStateProg` 1, `BalancedMap` 4):
    0 findings. Stage 2 started at 18:42 UTC on the repaired definitions.
    Result: Astra stage 1 has 6 counted errors (3 wrong character literals, 2 side conditions with an extra argument,
    1 `Int` for `num`) plus 3 errors in the reconstructed `balanced_map` (listed apart, DECISIONS 78).
    *Why:* the reviewer's rejection is settled by evaluating saved definitions and theorems only, the saved-theorems rule
    of 26 November; a repair that makes a saved theorem unprovable cannot be kept. The `StringProg` delta subagent's result
    file was overwritten (two subagents wrote the same file name); its one-line answer (3 checked, 0 findings) is recorded.
    *Insight:* V-C needs the closure of all saved theorems, not only the theorems that name the constant. Here the
    constant's value is fixed indirectly, through a closure that looks it up by name; Opus checked the direct theorems only.
    The review step caught it, which is the reason DECISIONS 14 asks a second model to review every accepted finding.
80. **M6 merged audit, blind sample, proving, and `decide +kernel`.** Opus's merged audit (56 units, 4,488 declarations)
    found no new error; its one finding repeated the stage-1 `SetProg.empty_1_v` V-C claim that Neon's review rejected
    (DECISIONS 79), so it is rejected for the same reason. Neon's blind audit of the 11 sampled modules (915 declarations)
    found nothing. So the merged translation is the repaired translation, and proving started without a second repair
    round: raw first (19:17 UTC), repaired beside the last raw part (21:33 UTC). Both were proved in full (753 of 753, 0
    refuted). The proved-phase scan then blocked `decide +kernel` (raw 68 uses, repaired 6), which `scan.py` counts with
    `native_decide`; the prover brief names only `native_decide`. `#print axioms` on two of the theorems and
    `Lean.collectAxioms` on every theorem of the M6 modules show only `propext`, `Classical.choice` and `Quot.sound`.
    The scan rule was kept: one extra GPT-6.3 Astra round per affected part (raw B, raw C, repaired C; prompt
    `runs/milestone6/prove/*/kernel_fix_prompt.md`) replaced every use, statements and definitions unchanged
    (`check_proved.py`), and both libraries were re-merged, rebuilt and rescanned with 0 blocking.
    *Why:* the scan rule is part of the frozen checks, and changing a check after the results are in would weaken it; a
    kernel-checked proof with no extra axiom is sound, but replacing 74 tactic calls costs under US$3, so keeping the rule
    is cheap. From M7 the prover brief names `decide +kernel` next to `native_decide`, so the prover knows the rule.
    *Insight:* (1) the brief and the scan disagreed on a forbidden tactic, and the prover used the gap only where a
    computation was large (balanced-tree `MapProg` lemmas, float constants in `DoubleProg`). (2) The raw translation was
    again proved in full while keeping 4 counted errors and the 3 `balanced_map` errors: like M5 (F7), errors in generated
    code constants (escape characters, an init value's type) keep every saved statement true.
81. **Milestone separation corrected before M7 (17 Dec).** `workflow/export/check_milestones.py` compared the plan with the
    built CakeML tree: for every theory, the constants its saved statements use must come from its own milestone or a base
    milestone. M14, M15, M16, M21, M22 and M24-M26 failed. Changes, none in a finished milestone (M1-M6):
    (a) M2 is now a base of M14 and M24 (`setSpec`, `holSyntaxLib`, the standard `holSyntax`), and through them of M15, M16,
    M21, M25 and M26. (b) **M24 (Candle standard kernel) is done before M15** and is a base of M15 and M16, because `compute*`
    (M15) and the translated compiler (M16) state theorems about the standard `holKernel`. M24 itself needs only M1-M7.
    (c) Ten theories move: from M25 to M16 `perms`, `compute_pmatch`, `print_thm`, `candle_prover_inv`, `candle_kernel_vals`,
    `repl_decs_allowed` and Candle prover's `candle_kernelProg`; from M25 to M21 `repl_check_and_tweak` and `repl_init_types`;
    from M16 to M15 the overloading `candle_kernelProg`. New sizes (theories/theorems): M15 20/1,049, M16 92/979,
    M21 21/411, M25 15/389; M24 is unchanged (15/674). The check now reports 0 violations. Work order:
    M7-M14, M24, M15-M23, M25, M26; the milestone numbers stay.
    *Approved:* the author kept this corrected split over the frozen plan v3.5 P10 split (17 Dec, 09:23 UTC).
    *Why:* a translator cannot state a theorem about a constant that is not in `lean/` yet. Reordering M24 was chosen over
    moving its theories, because it repairs most cases without changing any milestone's size.
    *Insight:* the plan's dependency list missed these links because most enter through HOL4 libraries, which the script
    headers do not name; only the built files show them. Nine further links remain and are harmless: only HOL4's proof tools
    need them, and no saved statement uses their constants.
82. **Export: two Candle versions, and statements too large for nested JSON (17 Dec).** (a) Candle has 18 theories twice, under
    the same names, in `candle/standard` (or `candle/prover`) and `candle/overloading`. HOL4 loads one theory per name, so the
    export runs separate sessions (`workflow/export/sessions.py`), and the overloading version is labelled
    `overloading_<theory>` in `statements.jsonl` (`modules.theory_label`), also inside terms. Before this, the M14 and M15
    exports failed. (b) Statements above 100,000 term nodes or 900 levels are stored as a flat list of distinct subterms
    (`nodes`); `workflow/terms.py` reads both forms.
    *Why:* without labels `holSyntax$Var` would mean two different constants from M14 on. JSON readers refuse deep nesting
    (Python near 1,000 levels), and a shared list keeps these statements complete.
    *Insight:* the two deep statements found first (`backend_x64_eval.code_def` and `conf_def`, M16) hold the machine code that
    the compiler produced for an empty program. Their depth comes from a long list literal, one level per element, and says
    nothing about the dependencies between theories. M1-M6 exports are unaffected (M6 byte-identical).
    *Open for M14:* Lean declarations need the same prefix (`overloading_holSyntax.…`), and `workflow/ground/ground.py` still
    loads theories by bare name.
83. **Compiler-output constants are defined by the computation (author, 17 Dec).** A few definitions store the result of
    running the verified compiler inside HOL4 (`eval_cake_compile_*`: `backend_x64_eval` in M16, the ag32/ARM8/x64
    bootstrap constants in M25-M26), as one literal list of machine code (up to about 190 million term nodes). In Lean each
    such constant is defined as the translated compiler applied to the same input (configuration and program), not as the
    literal. The HOL4 equation `c = <literal>` is reported as its own class ("computed"), with counts in RESULTS, and is not
    part of the proved-theorem count; theorems that only use the constant are translated and proved as usual.
    *Why:* the literal adds no specification content (it is whatever the compiler produces) and at several GB it cannot be
    given to a translator or elaborated by Lean; defining it by the computation keeps its meaning exactly, given the HOL4
    theorem that the compiler returns it.
    *Insight:* these constants are generated test and bootstrap data; the fidelity question for them is whether Lean's
    compiler computes the same output, which is a computation check, not a translation check.
84. **M4 in `lean/`: the GPT-6.3 Astra translation (author, 17 Dec).** M4 was run as a comparison arm and is not in the
    released `lean/` (M1-M3, M5, M6). M9-M13 list M4 as a base, so before M9 the translation of
    `runs/milestone4_astra63/` (206 theorems, all proved without repairs, 0 audit errors) is merged into `lean/` as the M4
    release, with `check_frozen.py`, `check_proved.py` and the scans; M7 and M8 do not need it.
    *Why:* Astra GPT-6.3 holds every role from M5 (DECISIONS 65), so `lean/` keeps one translator line from M5 on; its M4
    arm needed no repair.
