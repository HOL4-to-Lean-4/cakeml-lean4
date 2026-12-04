### Q1. GPT-only baseline

**Decision.** Use **Sol to translate and Sol to prove its own unrepaired translation**, in fresh, isolated prover sessions. Fork the workspace before the first audit-driven edit, including any stage-1 repair. If definitions change on the main branch, run stage 2 separately on the raw branch.

**Why.** This reproduces the defining feature of the Claude-only baseline: one model takes the same milestone from HOL4 to Lean proofs without reviewer feedback. An Astra proof of raw Sol measures a two-model pipeline. Sol has completed a full translation for $23.17. My Astra stage-1 run alone cost $42.31. My 15 stage-1 TYVARS-LOST flags against Sol’s 69 warrant testing repair burden, but give me no demonstrated end-to-end advantage. Assigning me both translation and proving would also concentrate roles in a system that helped choose the design.

**Evidence that would change it.** A matched full-milestone trial showing lower total cost per released theorem or materially fewer release blockers with Astra would justify switching. Its corresponding direct baseline would then be Astra translating and Astra proving.

### Q2. Roles from M3

**Decision.** Make Sol the release translator and repairer, Opus its auditor and main prover, and Sol the raw baseline prover. Drop the routine second translation, with one prespecified compiler-side comparison under the old protocol.

**Why.** Sol does the translation, repairs and direct baseline at the lower GPT price. Opus supplies cross-family scrutiny at both semantic audit and proof time. Using Opus twice introduces auditor–prover dependence, so isolate its prover from source proofs, findings, witnesses and audit transcripts. Sol may implement only accepted repairs. Opus re-audits changed declarations, with the three-round cap and release blockers. Neon reviews every definition, datatype and inductive finding plus a fixed-seed 20% of other findings stratified by arm and class. Keep script grounding, checked witnesses and author tie-breaks. A second translation every milestone purchases less evidence about the switch than running both protocols on the *same* compiler modules.

**Evidence that would change it.** If the bridge shows Opus proving dominates cost or repeatedly stalls, compare Astra and Opus on identical repaired inputs before accepting same-family proving. Reinstate a regular comparator if the compiler overlap shows materially different failure modes by translator.

### Q3. Contribution and claim

**Decision.** Frame the contribution as a paired test of whether the workflow detects and resolves fidelity errors with either family leading translation. Report a workflow benefit only where the paired evidence shows one.

**Why.** On each shared closure compare direct with audited-and-repaired output within each translator. Record independently confirmed defects caught and missed, repair regressions, remaining blockers, checked refutations, proof completion and cost. Compare these within-translator changes across families. For a claim about repair’s effect on proof completion, give the **same prover** both snapshots under equal budgets. M2’s identical raw and released Opus statements already provide a prover comparison and zero opportunity to measure a repair gain. One run per cell, coupled auditor/prover assignments and changing milestones cannot establish independent causal family effects, general model superiority or certification of fidelity.

**Evidence that would change it.** Replicated, crossed translator, auditor and prover assignments on shared logic and compiler closures could support stronger attribution. A release with unresolved blockers counts against portability.

### Q4. Bridge before switching

**Decision.** Backfill M2 end to end on the frozen M1 release, then retain the existing M1 Sol arm as a translation and audit comparison. Designate M2 as the primary matched milestone.

**Why.** Give Sol the original seven scripts, briefs and four-part split. Have Opus audit stage 1 and the merged output. Have Astra independently audit the same snapshots with the historical prompt, with its reports sealed from the operating branch. Apply the Q2 review and repair rules. Sol proves raw Sol, Opus proves released Sol, and Opus also proves raw Sol if it differs. That last cell holds prover fixed across repair and gives a common raw prover across translators. Reuse the existing M2 Claude runs. M1 lacks the early definition audit, its repaired proof used an Opus-to-Astra handoff, and my extra translation stopped at stage 1. Treating M1 as a second complete workflow replication would overstate the evidence.

**Evidence that would change it.** If M2 produces identical snapshots for Sol too, use the archived M1 Sol translation for a matched raw/repaired proof experiment under the M1 protocol. Preserve the original raw findings and add dispositions before repair.

### Q5. Measures

**Decision.** Compare finding counts and error profiles as translator outcomes only under a common auditor, scope, snapshot and counting rule. Across different auditors, compare pipeline yield and independently checked outcomes.

**Why.** On raw translations, use the same manifest for stage-1 coverage, build and scans, including TYVARS-LOST. Report scan false alarms. Kernel-checked proofs and witnessed refutations are auditor-free observations, but their discovery depends on prover and budget. An unfinished proof is distinct from a refutation, and a proved weakening can still violate fidelity. Compare total pipeline costs under common accounting.

The M1 Sol double audit calibrates ascertainment on identical input. Astra reported 78 counted findings, Opus 54, with 42 shared. All 12 Opus-only reports were scan-confirmed, eight in a module I missed. Together the auditors found 65 of 97 scan flags. Report overlap, unique yield, checked status and internals separately, with counts including internals as a sensitivity check. These raw reports lack Neon review and adjudication. Their union supplies candidates for checking, not an exhaustive error key.

**Evidence that would change it.** A blinded common audit or independently established error key on sampled declarations, including unflagged ones, would permit direct detection-rate comparisons there.

### Q6. Cost

**Decision.** Budget provisionally around **$0.23–0.25 per theorem, or $4.7–5.1k for 20,348 remaining theorems**, plus the comparison runs and unpriced work. This is a planning scenario.

**Why.** The per-theorem assumptions are:

| Routine step | US$/theorem | Basis |
|---|---:|---|
| Sol translation | 0.020 | $23.17 / 1,131 |
| Opus audits | 0.040 | Twice the M1 merged-audit rate of $22.35 / 1,131 as an allowance for both stages |
| Opus main proof | 0.136–0.157 | $153.41 / 1,131 and $59.96 / 381 on raw Opus. M1 stopped incomplete |
| Sol raw proof | 0.024 | M2 Astra $37.14 / 381, divided by four at equal token mix and volume |
| Repairs and re-audit | 0.010 | Illustrative allowance. M1 Opus repairs alone cost $5.60 / 1,131 |

Sol proving is unmeasured. Compiler difficulty, extra raw stage 2 after definition repairs, cache loss, interrupted calls and Astra long-context premiums can raise costs. Price the M2 bridge, compiler overlap, Neon, orchestration and human effort separately. The historical $575 / 1,512 ≈ $0.38 covers Claude charges alone. It cannot establish an all-in savings percentage.

**Evidence that would change it.** Replace proxies with M2 role ledgers and reforecast after the first compiler overlap using per-module audit costs, actual gateway billing and failed attempts.

### Q7. Validity risks

**Decision.** Freeze the amendment before M3, including continuation rules, gateway handling, compiler overlap selection and release gates.

**Why.**

- **Early stopping.** Sol built with seven empty modules. Preserve first-stop and final coverage. Use the fixed continuation prompt until no file changes or four rounds, record every nudge, and check the manifest and placeholders before release. Claude usage-limit resumes and voluntary-stop nudges remain different interventions.
- **Price and availability.** Limit Astra to comparison audits and checked witnesses as needed. Log per-request cache tier, model, cost and interrupted usage. On GPT_HH 429s, queue and resume on GPT_HH with checkpointed state. Record downtime separately from active work.
- **Domain shift.** Run the old and new paths on the first prespecified compiler closure from the same frozen base. Compare within closure and report logic and compiler results separately. Longer compiler proofs make historical per-theorem scaling fragile.
- **Adaptive choices and shared dependencies.** Record who selected M3 and why, blind comparison auditors to other reports, and check the frozen base. Every later direct baseline inherits the previously released modules.

**Evidence that would change it.** Repeated cap failures, unacceptable gateway delays or compiler-side reversals warrant a dated prospective amendment and fresh paired evidence.

### Recommended roles

| Role | M2 extra runs | M3 onwards |
|---|---|---|
| Translation and repair | Sol, alongside archived Claude arms | Sol. On compiler overlap also run historical Opus release and Sonnet measured arms |
| Audit | Opus operates, Astra independently audits Sol | Opus audits Sol. Astra audits Claude arms on overlap |
| Review and disposition | Neon sample, scripts, checked Astra witnesses as needed, author ties | Same |
| Released / raw prover | Opus / Sol on Sol output, plus Opus on distinct raw Sol | Opus / Sol. On overlap also Astra / Opus on Opus output |
| Release | Historical M2 release remains the shared base | Sol branch subject to all release gates |

### Method disclosures

- Date the cost-driven departure from v3.4, including the dropped routine arm and the disposition of the planned Opus four/eight-part sensitivity run. The frozen text places Phase 2 outside the ITP paper. Using these results requires an explicit scope amendment or a separate paper.
- Disclose Astra’s and the orchestrating Claude session’s design choices, family relationships, prior audits and proof roles. Label backfills, one-run cells and unadjudicated results.
- Publish pins, manifests, prompts, splits, fork hashes, proof isolation, continuation history, scan versions including the `REV_ASSOCD` correction, counting exclusions, reviewer sampling, dispositions and cost omissions.