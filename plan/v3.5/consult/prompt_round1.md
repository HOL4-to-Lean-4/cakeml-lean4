You are gpt-6.2-astra. The author of a research study asks you to decide how the study should change. Answer from the material below only; you have no tools. You are also one of the systems being measured (you audit the translations, you are the main prover from milestone 2, and you ran stage 1 of a translation once), and some options below would give you more roles. Where that affects a judgement, say so and choose the reading less favourable to you.

## The study
Phase 2 migrates all of CakeML's HOL4 development to Lean 4 (repository `cakeml-lean4`), milestone by milestone (dependency closure of a milestone theorem, translated bottom-up, reusing earlier modules, towards compiler correctness). It has two intended contributions: (a) the migration itself, and (b) evidence that the workflow is valid, measured against baselines. The paper target is a research paper (ITP-style); the author wants every decision justified and every result to give insight.

Current protocol (frozen plan v3.4 plus later decisions, full text below): per milestone, Claude Sonnet 5.5 and Claude Opus 5.5 each translate the closure once (stage 1 definitions, stage 2 statements in 4 parts; translators see full HOL4 scripts incl. proofs). Structural scans (incl. a deterministic type-variable scan, TYVARS-LOST) and a build check run on both. You (Astra) audit the stage-1 definitions and then both merged translations, module by module. Gemini Neon (another family) reviews a stratified sample of your findings. A HOL4/Lean check script, witness checks written by you, and the author settle the rest. Opus repairs accepted findings in the Opus translation (at most 3 rounds, re-audit of changed declarations). You prove the repaired Opus translation (main prover from milestone 2); Opus proves the UNREPAIRED Opus translation as the "Claude-only baseline" (one raw model that translates directly and proves its own unrepaired translation, no hints). Provers never see HOL4 proofs. Sonnet's translation is measured only (not repaired, not proved).

Done: milestone 1 (type soundness, 25 scripts, 1,131 theorems) and milestone 2 (Candle proves_sound, 7 scripts, 381 theorems). An extra GPT-6.2 Sol translation arm ran on milestone 1 only, audited by you and by Claude Opus. Milestone 3 (candidates: small_big_decs_equiv, parser completeness, infer_prog_sound) is on hold. Later milestones move into the compiler, which is code-heavy rather than logic-side, with longer proofs (about 34 script lines per theorem against 25 for Candle). Core CakeML is about 21,860 theorems; done so far 1,512.

## The author's request (verbatim)
"for claude, we have the baseline version, where opus does one direct migration. how will a similar baseline be in gpt version? shall we use astra or sol to do it?
essentially, the previous frozen plan is claude do the heavy lifting, but we switch to gpt do the heavy lifting.
you shall consult astra on how to switch so we can mitigate weakening of the study or even improve the contribution"

Background on why: cost. Claude spent about US$575 on milestones 1-2 (about $0.38 per theorem); the remaining core at that rate is about $7.7-10k. All GPT calls go through one gateway (GPT_HH). Prices per million tokens: gpt-6.2-sol 2.00 input / 0.10 cached / 10.00 output; gpt-6.2-astra 8.00 / 0.40 / 40.00 (requests above 272K input cost more). The author has delegated open design choices to you before, and the study discloses that you set them.

## Questions. Decide each, give the reason, and name what evidence would change your decision.
Q1. What is the GPT analogue of the Claude-only baseline? Astra or Sol, and why? Consider independence: if you become main translator AND main prover, the separation between the main path and the baseline changes; consider also who could prove the baseline.
Q2. Role assignment for milestone 3 onwards: main translator; whether a second translation arm is kept (which model) or dropped; auditor(s) of each translation; Neon's sample; who repairs; main prover; baseline prover. Aim: least self-checking (a model checking its own output, or its own family's), comparability with milestones 1-2, and bounded cost. State for each role why.
Q3. Can the switch be framed as an added contribution (for example: the workflow works across model families; or a family-swap design that separates workflow effects from model effects)? What exact evidence and comparisons does that claim need, and what claim must NOT be made?
Q4. What should run on milestone 2 (and/or milestone 1) before the switch, so that milestones 1-2 give like-for-like comparisons between the Claude-led and GPT-led setups? Be specific: which runs, by which model, audited by whom, proved by whom.
Q5. Measures: which comparisons between arms are valid when the auditor differs between arms, and which only on auditor-free measures (build, scans incl. lost polymorphism, provability, prover refutations, completeness of stage 1, cost)? How should the double audit of the Sol arm on milestone 1 (both you and Claude audited it) be used?
Q6. Cost estimate per theorem and for the rest of the core under your recommended setup, from the cost figures below, with the assumptions stated. Flag where the data are too thin.
Q7. Risks of the switch to the study's validity, each with a mitigation. Include: Sol's early stop on stage 1; your own higher price; gateway rate limits (GPT_HH gave 429s on 30 Nov); the logic-side to compiler-side shift coinciding with the model switch (confound).

Format: for each Q, a **Decision** (one or two sentences), **Why** (short), **Evidence that would change it**. Then a table of the recommended roles per milestone (M2 extra runs, M3 onwards). Then a short list of what the paper's method section must disclose. Be concise; at most about 1,800 words.

=== FILE cakeml-lean4/plan/DECISIONS.md ===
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

=== FILE plan v3.4, sections Goal, Roles, Baselines, Research questions, Phase 2 (LaTeX excerpt) ===
\section{Goal and framing}\label{sec:goal}
The question is: \emph{in AI-made HOL4-to-Lean translations of two developments (eight translations), which fidelity errors do current model audits find, which do they miss, how often are their stated reasons right, and what is left after a check that needs no model?} The contribution is a measured audit of real translation errors, with a fidelity contract and a key of known errors. The word ``certification'' is not used: finding known errors does not show that none remain.

\paragraph{Main claims.}
\begin{enumerate}
\item Which of the known errors each arm finds, and which kinds it misses, with each arm's setting in full and the scripts (S0) beside the models, with and without the errors that were provisional.
\item Errors found in the audit that were not in the key, and which of these a script would also have found.
\item What a reviewer adds or removes.
\item How often the stated reason is right, by a human check of a selected set of findings (Section~\ref{sec:check}).
\end{enumerate}

The FormaliSE 2027 experience report (study~1) migrated CakeML's type-soundness closure with a Claude translator, a Gemini validator and a human expert who adjudicated every finding; proof attempts later exposed defects that this review missed. Study~1 counts 269 theorems and this study 267 for the same closure (Section~\ref{sec:counts}). What this study adds over study~1:
\begin{enumerate}
\item a measured audit on real errors of eight translations, scored against a fidelity contract;
\item arms from two model families and reviewers from two, with the same brief, plus a script baseline;
\item typed HOL4 statements exported from the kernel and a full ledger of tokens, money and time;
\item a second development (Candle's \code{proves\_sound}), and a proving run whose proofs Lean checks.
\end{enumerate}
Transferable output: a taxonomy of HOL4-to-Lean semantic gaps with, for each, which setup found it, and a benchmark of known errors (key, units, checks).

Translation (``frontier models translate these closures with few errors of the kinds we checked, at \$7--31'') is stated only as an observation. Target: ITP 2027 regular paper (16 pages plus references, LIPIcs, lightweight double-blind, abstract 8 February, paper 15 February 2027 AoE). CICM 2027 (about 1 April) is the fallback. The ITP call requires AI use to be disclosed in the main text and does not allow substantial AI-generated text in the paper.

\section{Roles and models}
{\small\noindent
\begin{tabularx}{\textwidth}{@{}ll>{\raggedright\arraybackslash}X>{\raggedright\arraybackslash}X@{}}
\toprule
Role & Family & Model & Task\\
\midrule
Translator & Anthropic & Claude Opus 5.5 (\code{claude-opus-5-5}); Sonnet 5.5 (\code{claude-sonnet-5-5}) for the type-soundness closure & Definitions and statements in two stages; repairs.\\
Auditor A & OpenAI & GPT-6.2 Astra (\code{gpt-6.2-astra}) through Codex CLI (\code{codex-cli} 0.169.0) & Compares Lean declarations with HOL4 (arm S1).\\
Reviewer & Google & Gemini Neon (\code{gemini-4-neon-high}) through \code{agy} & Accepts or rejects findings with a reason (arm S4).\\
Auditor O & Anthropic & Claude Opus 5.5 & Same-family auditor (arms S3a, S3b).\\
Reviewer O & Anthropic & Claude Opus 5.5, separate session & Same-family reviewer (arm S6).\\
Prover & Anthropic & Claude Opus 5.5, high effort & Fills \code{sorry}; never sees HOL4 proofs.\\
Checkers & -- & the author and volunteer readers & Score the 51 statement rows and check the reasons of findings, blinded (Section~\ref{sec:check}).\\
Oracle & (none) & HOL4 (typed export, queries) and the Lean kernel & Settles what it can (Section~\ref{sec:hol4}).\\
\bottomrule
\end{tabularx}}

Translator choice and isolation are as decided on 22 November: Opus 5.5 two-stage for Candle. Phase~1 ran on the author's PC. From 27 November all work runs in cloud sessions: Opus and Sonnet through headless Claude Code, Astra through a gateway, Neon through \code{agy} in a separate session; no credentials are stored in the repositories. The Codex and \code{agy} versions, the exact model strings and settings are recorded in the repository.
\section{Baselines and reference translations}\label{sec:ablation}
\begin{enumerate}
\item \textbf{Candle.} Four translations (Section~2): Fable 5.2, Opus 5.5 with and without lessons, Sonnet 5.5.
\item \textbf{Type soundness (study-1 closure).} Opus 5.5 and Sonnet 5.5 each translated it once with the two-stage procedure, and Opus once more with the no-lessons briefs (24 November). The real defects of study~1 (\code{CARD}, Euclidean vs floored integer division) are kept as historical cases.
\end{enumerate}
All are scored against the contract of Section~\ref{sec:contract}, with the V-C test for each constant. They are the material of the audit.
\paragraph{Dropped.} Sonnet workflow arm, literalness as a headline measure, Astra prover, Phase~2 extrapolation from Candle's cost, the experiment with planted defects.

\section{Research questions}
\begin{enumerate}[label=RQ\arabic*.]
\item Which known errors do the audit arms find, by kind and translation, and how much of it would the scripts find?
\item How often is the stated reason right, for the findings checked by hand, and what does the check change in the key?
\item What do a second run of the same model, and a reviewer of the same or another family, add or remove?
\item Which errors do all arms miss, and what does proving expose that audits miss?
\item What does each arm cost, per module and per known error found?
\end{enumerate}

\section{Phase 2: the whole of CakeML (after this paper)}\label{sec:phase2}
Phase~2 is not part of the ITP paper and contributes no evidence to it. Its goal is a Lean~4 migration of all of CakeML, in the repository \code{cakeml-lean4} (decided 22 November). Candle and type soundness were the case studies that tested the workflow; Phase~2 applies it at scale. The fidelity contract of Section~\ref{sec:contract} applies unchanged, with the saved theorems as reference.

\paragraph{Order.} By milestone theorems. For each milestone, its closure is translated bottom-up and reuses the modules of earlier milestones, towards compiler correctness.

\paragraph{Each milestone} (author, 27 November):
\begin{enumerate}
\item \textbf{Translate twice.} Sonnet 5.5 and Opus 5.5 each translate the closure once. Translators see the full HOL4 scripts, proofs included.
\item \textbf{Scripts.} The structural scans of Section~\ref{sec:workflow} and the build check run on both translations.
\item \textbf{Audit and review.} Astra audits both translations, module by module. Neon reviews a sample of Astra's findings; the sample size is set once the first milestone's findings exist.
\item \textbf{Fixes} to the Opus translation for accepted findings.
\item \textbf{Prove} the Opus translation only. Provers never see HOL4 proofs; every prover brief states this rule and a script checks the workspace for it before the run.
\item \textbf{Record and push.} Commit and push after the milestone, with its cost and token usage from the ledger.
\end{enumerate}
Astra and Neon start on a milestone once its translations are done. Aristotle is dropped (it no longer supports Lean), and Astra is not a second prover.

\paragraph{Size.} Estimate for core CakeML (21{,}860 theorems; \code{plan/token\_estimate\_2026-11-27.md} in \code{cakeml-lean4}): about 7.7 billion tokens and US\$4{,}100 for the two translations and proving the Opus translation; Astra's audit of both translations about 310 million tokens. Opus and Sonnet have no spending limit; each milestone reports its cost, and later milestones are sized from the ledger of the earlier ones.


=== FILE cakeml-lean4/runs/milestone1/RESULTS.md ===
# Milestone 1: semantics and type soundness (27-29 November 2026)

Scope: the 25 scripts of the `typeSound` closure, translated whole (DECISIONS 13; `manifest/milestone1/`, pins in
`PINS.md`): 1,131 theorems and 604 definition blocks. Workflow: plan v3.4, section "Phase 2", with DECISIONS 9-19.
Result: the repaired Opus 5.5 translation in `lean/`, every theorem proved, no `sorry`, no statement or definition
changed by the provers, scans clean.

## Steps and results

| Step | Sonnet 5.5 | Opus 5.5 |
|---|---|---|
| Stage 1 (definitions) and stage 2 (statements, parts A-D, merge) | builds; parts A and B both added `sorting.PERM`, fixed by a merge-repair run | builds |
| Scan before repair (`scans/`) | 121 blocking (TYVARS-LOST: lost polymorphism) | 29 blocking (TYVARS-LOST) |
| Astra audit before repair (`audit/sonnet`, `audit/opus`) | 113 findings | 40 findings |
| Settled (`audit/dispositions.json`) | 106 accepted (78 Neon, 21 type-variable scan, 2 check script, 5 author), 7 rejected (author) | 38 accepted (28 Neon, 6 type-variable scan, 3 check script, 1 Lean check), 2 rejected (author) |
| Accepted findings by class | V-P on definitions 61, V-P on theorems 37, V-C on definitions 8 | V-P on definitions 20, V-P on theorems 14, V-C on definitions 4 |
| Repairs (Opus only, DECISIONS 12) | not repaired (measured only) | round 1: 31 findings; re-audit of the 11 changed modules: 4 findings (incomplete or new lost polymorphism in `list_compare_def`, `toplevel_semi_dex_non0`, `type_ctor_long`, `nsMap_build_ctor_tenv`) and 5 scan blockers. Round 2 repaired them, with one `NAMES.tsv` mapping error fixed by hand; re-audit of the 4 changed modules: 0 findings; scan 0 blocking |
| Proving (Opus translation after repair) | | all theorems proved; see below |

Neon (Gemini Neon, separate session) reviewed the stratified sample of DECISIONS 14 (24 units) and accepted
every sampled finding, and the one re-audit unit sent to it after round 1. It rejected none, so the sample measured no
disagreement between the two reviewers.
The fixed HOL4/Lean check script (`workflow/ground/ground.py`) settled 5 findings and could not settle 14; the author
broke those ties (`ties_milestone1.md`).

The type-variable scan found 121 cases of lost polymorphism in the Sonnet translation. Astra reported 113 findings on that translation;
21 of them were confirmed by the scan. Lost polymorphism is the largest error class in both translations.

## Proving

| Run | Translation | Parts | Result |
|---|---|---|---|
| Opus 5.5, 4 provers | repaired | A (Misc), D (6 modules) | all proved |
| Opus 5.5 | repaired | B (6 modules), C (5 modules) | stopped by the author at 23 (B) and 29 (C) unproved theorems to save weekly usage |
| GPT-6.2 Astra (test, author's decision 29 Nov) | repaired, from the Opus state of B and C | B, C | the 52 remaining theorems all proved (B 75 min, C 60 min) |
| Opus 5.5, 4 provers (Claude-only baseline) | unrepaired (before audit) | A-D | all proved except 18: 17 in part B (the prover stopped on its own after 824 turns and 126 minutes, saying it had run out of budget; no turn, time or cost limit was set and no usage limit was hit: `do_app` cases, `op_type_sound`, `exp_type_sound` and the theorems that depend on it), 1 refuted |

Opus 5.5 ran at effort `high` in every run. In both translations it stalled at the same place: the case
analysis of `do_app` (a match over all primitive operations). Its notes say `simp` and `split` cannot unfold `do_app`
("matcher blow-up"). In the baseline, part B made 191 edits to `SemanticPrimitivesProps.lean`
in 824 turns and three context compactions (context up to 383K tokens). It then stopped on its own with the `do_app`
theorems and everything that depends on them unproved. The Opus prover of the repaired part B was stuck on the same
group when it was paused (23 theorems left in the same two files). Astra proved them by first writing per-operation case lemmas
(`CakeML/Aux/PartB/PrimitiveCases.lean`).

The baseline prover refuted `evaluateProps.pmatch_not_type_error_EQ` of the unrepaired translation: for an empty type
`α` its hypothesis is vacuous (HOL4 types are never empty). Astra had reported this, and repair round 1 added
`[Nonempty α]`; the repaired statement was proved.

Checks on the merged proofs (`workflow/check_proved.py` against the repaired translation, `scan.py --phase proved`):
1,168 theorem declarations compared, 0 statements changed, 0 definitions changed, 0 `sorry`, no forbidden tokens;
scan 0 blocking. The 146 MISSING-THM reports are HOL4 definition equations (`_def`, `_ind`, `_cases`, ...), which
the translation states as definitions. A scan of every prover's tool calls finds no path outside its workspace
(other than its own scratch files), no HOL4 source, and no network or git command. Astra ran in a private mount namespace that hid
the HOL4 sources, the other workspaces, the transcripts and the shared folder (`workflow/run_astra_prover.sh`).
Merging the four parts needed one fix: 12 helper lemmas of part B had the same names as helpers of part A
(`Aux.SNOC_eq` and others); they were renamed `Aux.PartB_*`.

## Cost (`ledger/costs.csv`, phase `m1`; Claude at API prices as Claude Code reports them)

| Step | Claude US$ | Tokens |
|---|---|---|
| Sonnet translation (stage 1, stage 2, merge repair) | 57.98 | 169.3 M |
| Opus translation (stage 1, stage 2) | 116.50 | 189.5 M |
| Opus repairs (2 rounds) | 5.60 | 10.4 M |
| Opus proving of the repaired translation | 126.32 | 213.8 M |
| Opus proving, Claude-only baseline | 153.41 | 265.8 M |
| **Claude total** | **459.81** | 848.8 M |
| Astra audits (65 calls) | 46.11 | 26.1 M (89% cached) |
| Astra proving test (2 runs) | 48.97 | 86.4 M (99% cached; 0.9 M uncached input, 0.19 M output) |
| **Astra total** | **95.06** | 112.5 M |

Over 90% of the Claude tokens are cache reads. Astra is priced at OpenAI's standard API rates for gpt-6.2-astra
(US$8 input, US$0.40 cached input, US$40 output per million tokens; model page read 30 November 2026), including
each run's probe call. Requests above 272K input tokens cost more (input and cache twice, output 1.5 times); the logs
give totals per run, not per request, so this is a lower bound. Astra ran through a gateway, which bills differently. Not in the table: the orchestrating session (about US$50 at list
prices, estimated from its own usage log), the Sonnet helper that ported the scripts, the minutes of the Opus provers B
and C after their last resume (stopped before a result was written), and Neon's tokens (recorded in its own session).
The pilot (phase `pilot`, US$21.41) is separate.

## Problems found and fixed during the milestone
- Pushes went to a stale local `main`; fixed by pushing `HEAD:main`.
- Scan false alarms (relation arguments counted as type binders, guillemet names, out-of-scope constants, a type and a
  constant sharing a `NAMES.tsv` key); a TYVARS-LOST check was added and made blocking (DECISIONS 12c).
- `ledger.py` summed the cumulative cost of resumed sessions; it now takes the largest value per session (`--merge`).
- Usage limits interrupted most runs; `drive_translate.sh` resumes at the reset time. Container restarts killed the
  drivers several times; they were restarted by hand.
- The preflight strips comment lines that match HOL4 proof text; the merge restores the original comments.
- Lake re-cloned Batteries in prover workspaces (a `.git` the preflight flags); it holds no HOL4 text.

## Records
`audit/` (Astra answers and meta per unit, dispositions, Neon samples, check-script results, repair lists),
`scans/`, `ties_milestone1.md` (with the author's decisions), `final_messages/` (last message of every run),
`prove/` (strip reports, Astra meta). Transcripts: private raw repository, `cakeml-lean4/milestone1-2026-11-29/`.
Known issues: `KNOWN_ISSUES.md`.

## Disclosures
Astra audits the translations and was also used as a prover in this milestone (a test on 52 theorems). Its audit of
a module came before any proving. The orchestrating Claude session chose some of the settings (part split,
sample seed) and is not independent of the models measured.

=== FILE cakeml-lean4/runs/milestone2/RESULTS.md ===
# Milestone 2: Candle `proves_sound` (30 November 2026)

Scope: the 7 Candle scripts that milestone 1 did not translate (`manifest/milestone2/`): `setSpec`, `holSyntaxLib`,
`holSyntax`, `holSyntaxExtra`, `holSemantics`, `holSemanticsExtra`, `holSoundness`, taken whole from upstream at the
milestone 1 pins (CakeML 080a3bd, HOL4 5da890e). 381 theorems (29 `[local]`) and 128 definition blocks.
Both translators started from the released milestone 1 translation in `lean/` (25 modules), which stayed frozen:
`workflow/check_frozen.py` found no change to it in any translation or proof.
Result: the Opus 5.5 translation in `lean/`, every theorem proved by GPT-6.2 Astra, no `sorry`, no statement or
definition changed by the prover, scans clean except one known false alarm. `holSoundness.proves_sound` depends only on
`propext`, `Classical.choice` and `Quot.sound`.

## Steps and results

| Step | Sonnet 5.5 | Opus 5.5 |
|---|---|---|
| Stage 1 (definitions) | builds; 4 opaque constants | builds; 8 opaque constants (`CHOICE`, `fresh`, `fresh_term`, unspecified cases) |
| Astra audit of the stage-1 definitions (DECISIONS 18, new) | 4 findings | 0 findings |
| Stage 2 (statements, 4 parts, merge) | all 381 stated; one definition added (`interprets0_poly`) | all 381 stated; no definition added |
| Scan before audit | 2 blocking TYVARS-LOST (`interprets0`, and the `REV_ASSOCD` false alarm) | 1 (the `REV_ASSOCD` false alarm) |
| Astra audit of the merged translation | 5 findings | 0 findings |
| Neon (all 5 sampled under DECISIONS 14) | accepted 5 of 5 | none to review |
| Witness checks (DECISIONS 17, new) | not needed: every finding was sampled | not needed |
| Repairs | not repaired (measured only) | none needed |

Accepted findings on the Sonnet translation (`audit/dispositions.json`):

| Declaration | Kind | Class | What |
|---|---|---|---|
| `holSemantics.interprets0` | definition | V-P | lost polymorphism: name and result types fixed (also found by the type-variable scan) |
| `holSemantics.«instance»` | definition | V-C, tier 2 | the transparent choice term fixes a value that HOL4's specification leaves open |
| `holSyntaxExtra.fresh` | definition | V-C, tier 2 | same, at `fresh UNIV` |
| `holSyntaxExtra.fresh_term` | definition | V-C, tier 2 | same, at `fresh_term UNIV tm` |
| `holSemanticsExtra.interprets_nil` | theorem | V-P | no `[Nonempty U]`: false for an empty carrier, which HOL4 types cannot be |

The four definition findings were already reported by the stage-1 audit. Under the stage order of DECISIONS 18 they
would have been repaired before stage 2 on the Opus side; the Sonnet translation is measured only and was not repaired.
Opus avoided all four by making `fresh`, `fresh_term` and the unspecified cases of `instance` opaque, keeping
`interprets0` polymorphic, and stating `[Nonempty U]` throughout.

The `REV_ASSOCD` TYVARS-LOST report is a false alarm of the scan: HOL4 has a constant and a theorem both named
`REV_ASSOCD`, the scan compares the theorem's four type variables with the constant's Lean binders. The constant
has the HOL4 type (`'b -> ('a # 'b) list -> 'a -> 'a`). To fix in `scans/scan.py` before milestone 3.

## Proving (Opus translation; it needed no repair, so both provers had the same statements)

| Run | Parts | Result | Time | Cost |
|---|---|---|---|---|
| GPT-6.2 Astra (main prover, DECISIONS of 30 Nov) | A-D, in parallel | all 381 proved | A 78 min, B 28, C 8, D 15 | US$37.14 |
| Opus 5.5 (Claude-only baseline) | A-D, in parallel | all 381 proved | A about 101 min, B about 36, C 9, D 14 (A and B paused 9 h at the weekly usage limit) | US$59.96 |

Parts: A `holSyntaxExtra` (237 theorems), B `holSemanticsExtra` (45), C `setSpec` and `holSyntax` (51), D `holSyntaxLib`
and `holSoundness` (48). No prover brief had proving hints; every brief stated that HOL4 proofs are not available,
and the preflight found no HOL4 proof text in any prover workspace (one comment line per workspace removed).
Neither prover refuted a statement or reported one as suspect.

Checks on both merged results (`workflow/check_proved.py` against the translation, `check_frozen.py`, `lake build`):
2,535 theorem declarations compared, 0 statements changed, 0 definitions changed, 0 `sorry`. Scan of the Astra result
(`scan.py --phase proved`): only the `REV_ASSOCD` false alarm. Astra ran in a private mount namespace that hid the HOL4
sources, the other workspaces and the shared folder; its command logs mention no path outside its workspace. The Opus
provers' tool calls touched no path outside their workspaces except the harness's own output files.
All four Astra runs reported that `lake build` could not run in their workspace (Lake re-cloned Batteries and the
sandbox had no network); they checked their files with `lake env lean`. The merged result builds.

## Cost (`ledger/costs.csv`, phase `m2`; Claude at API prices as Claude Code reports them)

| Step | US$ | Tokens (input + output + cache) |
|---|---|---|
| Sonnet translation (stage 1, stage 2) | 17.95 | 47.4 M |
| Opus translation (stage 1, stage 2) | 28.42 | 44.9 M |
| Aborted first start of both translators (`lake` was not on the PATH) | 8.63 | 21.3 M |
| Opus proving, Claude-only baseline | 59.96 | 97.1 M |
| **Claude total** | **114.96** | 210.7 M |
| Astra audits (stage 1 both, merged both; 13 calls) | 9.87 | 5.0 M |
| Astra proving (4 runs) | 37.14 | 37.5 M (95% cached) |
| **Astra total** | **47.01** | 42.5 M |

Astra is priced at OpenAI's standard rates for gpt-6.2-astra (US$8 input, US$0.40 cached input, US$40 output per million
tokens), without the probe calls; requests above 272K input tokens cost more, so this is a lower bound. The Astra calls
went through the SSS gateway except the last audit unit and proving part D, which went through GPT_HH (from 03:25 UTC
GPT_HH returned "rate limit exceeded"; each call tries GPT_HH first, `meta.json` records which served it). Not in the
table: Neon's 3 calls (250 K input tokens, Neon thread ledger), the orchestrating session, and the helper that adapted the
scripts.

## Problems found and fixed
- The first translator start had no `lake` on the PATH; both runs stopped without writing a translation (US$8.63).
  `run_translate.sh`, `resume_translate.sh` and `run_prover.sh` now put `~/.elan/bin` on the PATH.
- `ALLOW_OPAQUE.txt` was not on the append-only list of the frozen base; added.
- `mk_translate_ws.py merge` lost one base row of `NAMES.tsv` (a type and a constant share the HOL4 name
  `semantics$semantics`); merge now keys rows by name and kind.
- Stage-2 translators could write `PROGRESS.tsv` this time (per-part settings and a pre-made file).
- Rule breaches reported by the models: Opus stage 1 and part A used a pipe or redirection in a `lake build` command
  (the permission prefix rule let it through); Lake re-cloned Batteries over the network in the Opus stage-1 workspace.
  No source file was affected.
- Prover settings built without `WORK_ROOT` set did not deny the milestone-2 translation folders; they were added by hand
  before any prover started (`mk_prove_ws.py` should take the work root from `--out`).

## Records
`audit/` (Astra answers and meta per unit for both audits, `neon_sample.json`, `dispositions.json`), `neon/` (Neon's
prompts and answers), `scans/`, `final_messages/`, `prove/` (Astra meta, strip reports, progress tables), `stage/`.
Transcripts and work folders: private raw repository, `cakeml-lean4/milestone2-work/` (branch `claude/project-thread-481n48`).

## Disclosures
Astra audits the translations and is also the main prover. The Opus translation had no audit finding, so the
"repaired" translation that Astra proved is the same as the unrepaired one that the Claude-only baseline proved.
The orchestrating Claude session chose the part split and adapted the scripts, and is not independent of the models measured.

=== FILE cakeml-lean4/runs/milestone1_sol/RESULTS.md ===
# Milestone 1, Sol arm (extra experiment, 3 December 2026)

GPT-6.2 Sol translated milestone 1 (the 25 scripts of the `typeSound` closure: 1,131 theorems, 604 definition blocks)
from the same inputs, briefs and rules as Opus 5.5 and Sonnet 5.5 (DECISIONS 23). Astra and Claude Opus 5.5 each audited
the result with the milestone-1 audit protocol (DECISIONS 24). At the author's request, GPT-6.2 Astra also ran stage 1 of
the same task. The main protocol and the released translation are unchanged. All GPT calls went through the GPT_HH
gateway, and each run's log records the model the gateway reported (always the requested one).

## Main results

1. **Sol stopped stage 1 early on its own, with a green build and a third of the work missing.** The first run ended
   after 52 minutes and about 190 actions. It had no context compaction and hit no limit. 7 of the 25 modules were empty
   (among them the parse-tree conversion and the type-soundness invariants), the top-level semantics was a placeholder,
   and `NAMES.tsv` had 35 rows. The transcript shows why: after five failed builds of `Semantics.lean` ("unknown
   tactic"), Sol replaced the definition with a placeholder, got the build green, wrote the bookkeeping files and ended
   with an honest list of the gaps. It treated a passing build as the finish line. In Codex a run ends with the model's
   first final answer, so nothing sent it back to the open items. Study 1 saw the same behaviour in Opus 4.7. This is
   the failure that the workflow's later checks exist for: a build check alone accepts an incomplete translation, while
   the name scan and the audit report the missing pieces.
2. **Continuation rounds closed the gap.** The Claude translators of milestone 1 were cut by usage limits into 5 (Opus)
   and 3 (Sonnet) sessions, each resumed with "continue the task", so they had received continuation prompts that Sol had
   not. Sol therefore got the same prompt in new sessions (DECISIONS 28): 4 rounds, with 70, 10, 8 and 5 changed files.
   After them every module had its definitions (604 blocks), `NAMES.tsv` had 2,974 rows and the build passed. The
   falling counts show the rounds converging, though the fourth round still changed files. So the cap of 4, not
   completion, ended them. The state at the first stop is kept in the raw repository (`translate_sol/ws1_firststop/`).
3. **Stage 2 needed no help.** Each of the four parts stated all its assigned theorems in one run (303, 281, 277, 276 of
   303, 276, 277, 275; the extra ones are added helper statements), and the merged project built without a merge repair.
   Stating theorems is more mechanical than designing definitions, which explains why the early stop did not repeat:
   the task has a clear end (every row of `ASSIGNMENT.tsv`).
4. **Lost polymorphism: Sol sits between Opus and Sonnet.** The type-variable scan reports 97 blocking cases on the
   merged Sol translation, against 29 (Opus) and 121 (Sonnet) before repair. On stage 1 alone, Sol has 69 and Astra 15.
   The same error class leads in all three Claude and GPT translations, so it is a property of the task (HOL4's implicit
   type variables, which a translator must make explicit) more than of one model family. Astra's low count shows a
   model can avoid most of it.
5. **Audit by Astra (same protocol as the Opus and Sonnet arms): 78 counted findings, plus 77 on datatype internals.**
   The 78 are V-P findings (55 on definitions, 23 on theorems); Astra reported 40 on Opus and 113 on Sonnet, so Sol again
   sits between them. The other 77 are V-C findings on constants that HOL4's `Datatype` package generates for its own
   encoding (`*_REP`, `*_ABS`, `*_CONS`). Sol gave Lean definitions to 127 of them (Astra as translator to 124), while Opus
   mapped 2 of 135 and wrote `-` for the rest. HOL4 saves only the bijection laws of these constants, so a concrete Lean
   value fixes what HOL4 leaves open: a V-C by the letter of the contract, but about an encoding detail that no CakeML
   theorem mentions and that a Lean `inductive` does not have. DECISIONS 29 therefore lists such findings separately and
   does not count them (they are marked `"internal": true` in `compare.json`). Without that rule the GPT arm would be
   ranked by a modelling habit, not by fidelity.
6. **The Claude audit agrees on most counted findings and adds a module Astra skipped.** Claude reported 54 counted
   findings (plus 7 on internals). 42 are shared with Astra, 36 are Astra-only and 12 Claude-only. All 12 Claude-only
   findings are lost polymorphism confirmed by the scan, 8 of them in `TypeSoundInvariants`, where Astra reported
   nothing. Of Astra's 36 lone findings the scan confirms 16; the other 20 are meaning differences (for example a premise
   whose scope changed in `nsAll2_nsLookup_none`). So the two auditors rarely contradict each other: the disagreement
   is mostly coverage, each one skipping places the other checks, and on internals it was scope (Claude reported only
   7 of the 77, as if it judged them out of scope too). This is why a second auditor from another family adds findings
   rather than noise.
7. **Neither audit finds every scan-confirmed case.** Of the 97 lost-polymorphism cases, Astra flags 53, Claude 49 and
   the two together 65; 32 are missed by both. This supports keeping the deterministic scan as a separate step: the
   audit models report what they notice, and a fixed check finds the systematic class completely.

## Cost (`costs.tsv`, ledger phase `m1-sol`; OpenAI standard prices, short-context tier, read 3 December 2026)

| Step | Runs | Tokens in (cached) | Tokens out | US$ |
|---|---|---|---|---|
| Sol translation (stage 1, 4 continuation rounds, stage 2 parts A-D) | 9 | 130.8 M (97.9%) | 0.48 M | 23.17 |
| Astra stage 1 (one resume, 4 rounds) | 5 | 59.2 M (97.0%) | 0.13 M | 42.31 |
| Astra audit of the Sol translation | 25 | 16.7 M (87.8%) | 0.16 M | 28.48 |
| Claude Opus audit of the Sol translation | 25 | 15.5 M (88.3%) | 0.25 M | 22.35 |

Prices per million tokens: gpt-6.2-sol 2.00 input, 0.10 cached, 10.00 output; gpt-6.2-astra 8.00, 0.40, 40.00; Claude
as Claude Code reports it. Requests in the long-context tier cost twice as much and the logs give totals per run, so the
GPT figures are lower bounds. Not counted: the first Astra stage-1 run and one Sol round, both cut by a container
restart before Codex wrote their usage, and the orchestrating session. Sol's whole translation cost about a fifth of
Opus's (US$116.50) and less than half of Sonnet's (US$57.98), because Sol's tokens are cheap and almost all cached;
it is also the reason its total tokens (131 M) are comparable to Claude's while the price is not.

## Rule breaches the models reported
Sol (round k2) ran `git` and listed the workspace's parent folder before reading the brief; the mount namespace showed
nothing outside the workspace, and git found no repository. Sol part B wrote a temporary file under `/tmp`. Astra ran
`git status` and `which lake`. No run had network access, and none wrote HOL4 proof text by its own report.

## Files
`audit_astra/`, `audit_claude/` (one answer per unit), `compare.json` (every finding with its auditor),
`scans/` (merged Sol, stage 1 of Sol and of Astra), `final_messages/`, `translation/sol_merged/` (the Sol translation,
no build files), `costs.tsv`. Transcripts and workspaces: raw repository `cakeml-lean4/milestone1-sol/`.
Tooling: `workflow/sol/`.

## Disclosure
The orchestrating session (Claude) chose the runner settings, the continuation rule's details, the matching of
findings by declaration name and the classification of internal constants, and it is not independent of the Claude
models measured. The findings were not settled (no Neon sample, no witness checks): the counts above are raw audit
reports and scan results.

=== FILE cakeml-lean4/plan/token_estimate_2026-11-27.md ===
# Token estimate for the whole CakeML migration

Made on 27 November 2026 from `ledger/costs.csv` of `candle-hol4-lean4-study` (commit a4b5812) and a count of CakeML `master` at 080a3bd (25 November 2026).

## Basis

Tokens are input + output + cache read + cache write, as the CLIs report them. More than 90% are cache reads. USD is the API-equivalent price in the ledger; Astra and Neon ran on subscriptions and have no price.

Scaling is per HOL4 theorem (`Theorem` or `Triviality`). One migration pass per theorem is: Opus translates, Opus proves (without HOL4 proofs), Astra audits, Neon reviews. Baselines and ablations are not repeated.

| Milestone | Theorems | Opus translate | Opus prove | Sonnet translate |
|---|---|---|---|---|
| Candle | 278 | 36.6 M ($18.7) | 10.6 M ($10.9) | 22.2 M ($7.2) |
| Type soundness | 267 | 22.4 M ($25.4) | 34.0 M ($22.0) | 64.1 M ($17.5) |
| Per theorem (mean of the two) | | 108 k ($0.08) | 83 k ($0.06) | 160 k ($0.05) |

Astra audit on real errors: 13.8 M tokens for 63 modules sampled from 8 translations, so about 219 k per audited module. (Corrected 27 November after Astra's review: the first version said 7 translations and divided by 1,913 theorems of whole translations, although only the 63 sampled modules were audited; the per-theorem audit rate below is therefore too low and is to be replaced by the per-module rate measured in milestone 1.) Neon: 52.8 M for 53 of the 63 units, so about 33 k per theorem.

Everything in the ledger so far (all arms, baselines, audits): 602 M tokens; Claude rows $418.

## CakeML size

| Part | Script lines | Theorems |
|---|---|---|
| compiler | 451,330 | 13,401 |
| examples | 191,485 | 5,836 |
| candle | 95,206 | 3,775 |
| pancake | 62,178 | 1,435 |
| semantics | 34,181 | 1,154 |
| basis | 31,035 | 1,258 |
| translator | 26,577 | 1,121 |
| characteristic | 13,766 | 507 |
| cv_translator, misc, tutorial | 12,180 | 720 |
| **All** | **917,938** | **29,207** |
| Without examples, pancake, tutorial | 662,168 | 21,860 |

## Estimate

| Model | Per theorem | Core (21,860) | All (29,207) |
|---|---|---|---|
| Opus 5.5 (translate + prove) | 191 k | 4.2 B tokens, about $3,100 | 5.6 B tokens, about $4,100 |
| Sonnet 5.5 instead of Opus for translation | 160 k | 3.5 B, about $1,000 (translation part) | 4.7 B, about $1,300 |
| GPT-6.2 Astra (audit) | 7 k | 160 M | 210 M |
| Gemini Neon (review) | 33 k | 720 M | 960 M |

A line-based scaling gives the same size: Opus used about 5 k tokens per package line (Candle 47 M for 8,766 lines, type soundness 56 M for 11,258 lines), so 3.4 B (core) to 4.8 B (all).

On the subscription: the type-soundness proving run ($22 API-equivalent, 34 M tokens) hit the usage limit once and was resumed. So one run of about $22 filled one to two usage windows; at that rate the core migration needs roughly 140 to 280 windows for Opus alone. The weekly limits of the plan are not published in tokens, so this count is rough.

## Limits of the estimate

- Two milestones only, both in the logic part of CakeML. Compiler proofs are longer (34 script lines per theorem against 25 for candle) and may cost more per theorem.
- One run per cell; no variance.
- Repair rounds, re-audits after fixes and failed proving attempts are not in the per-theorem rate, so the real total is likely higher.
- Astra and Neon counts include each CLI's fixed overhead per unit (suspected to be about 95 k input tokens per Codex call); fewer, larger units would lower them.

## With two translations (decision of 27 November)

Sonnet and Opus each translate the whole development once (`DECISIONS.md`). Translation alone:

| | Per theorem | Core (21,860) | All (29,207) |
|---|---|---|---|
| Opus 5.5 translation | 108 k ($0.08) | 2.4 B, about $1,800 | 3.2 B, about $2,400 |
| Sonnet 5.5 translation | 160 k ($0.05) | 3.5 B, about $1,000 | 4.7 B, about $1,300 |
| Both translations | 268 k ($0.13) | 5.9 B, about $2,800 | 7.8 B, about $3,700 |
| Opus proving, per translation proved | 83 k ($0.06) | 1.8 B, about $1,300 | 2.4 B, about $1,800 |
| Astra audit of both translations | 14 k | 310 M | 410 M |
| Neon review of both translations | 66 k | 1.4 B | 1.9 B |

So the core migration with both translations and one of them proved is about 7.7 B tokens and $4,100
of Claude use at API prices; with both proved, about 9.5 B and $5,400. Astra and Neon run on
subscriptions. Aristotle is dropped and adds nothing. The limits above still apply.