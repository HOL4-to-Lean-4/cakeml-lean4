**Decision. Add Astra as a measured translator on M2 and keep option A for routine migration.** Run both Sol and Astra on Candle from the same frozen M1 base. Give Opus the fidelity audit of both. Use Sol for the release translation, repairs and direct baseline, and Astra for the release proof.

**Why.** Astra’s M1 result merits a full translation trial. It had 15 stage-1 TYVARS-LOST flags to Sol’s 69. But that measures one error class on definitions. Astra’s stage 1 has had no semantic audit, its stage 2 has never run, and the 124 datatype-internal constants it defined are outside the fidelity count. Its recorded stage 1 alone cost $42.31 against Sol’s $23.17 for both stages. I helped design the study and would gain a translation role. The narrower reading of my result is the defensible one.

**Opus auditing makes Astra translation followed by Astra proving acceptable.** A fresh prover session, hidden HOL4 proofs, kernel checking and `check_proved.py` protect the proof result. Semantic fidelity still depends on the cross-family audit and grounding: Astra could faithfully prove a statement it had weakened during translation. If Astra becomes the release translator, its direct baseline should be **Astra proving raw Astra**. Option C changes translator and prover together, so a difference from Sol direct has no clear interpretation as a workflow effect.

Option B most closely matches the historical Opus/Sonnet design and gives both GPT translators a common auditor. At the supplied rates it costs about **$0.38 per theorem**, including two Astra proof runs and a repair allowance. That already approaches the historical **Claude charges alone** of $0.38 per theorem. D costs about **$0.32**, against **$0.19** for A. A still puts translation, repair and both proof runs on GPT. If a careful translator produces identical raw and released statements, as Opus did on M2, report zero observed repair benefit on that milestone. Choosing a weaker translator to manufacture a larger effect would compromise the comparison.

**Evidence that would change it.** On M2, compare stage-1 coverage at first stop and after continuations, merged scan results, Opus’s adjudicated semantic findings by severity, and actual translation cost. Compare raw snapshots before feedback, including a separate raw stage 2 if Sol’s definitions change. If Astra avoids consequential errors that cost Sol repair rounds or block release, run **D** on the prespecified compiler overlap alongside A. Adopt D if the paired results show that Astra meets the release gates at lower total cost per released theorem, or that it reliably clears blockers Sol leaves at the cap. M2 alone can justify that compiler trial.

### Final roles

| Role | M2 backfill | M3 onward |
|---|---|---|
| Translate | Sol and Astra, same seven scripts, briefs, continuation rule and four-part split. Archive raw outputs. | Sol routinely. Run the historical Claude protocol on the prespecified compiler overlap. |
| Audit and repair | Opus audits both at stage 1 and after merge. Sol repairs accepted findings on the release branch. Opus re-audits changes. Astra’s historical-prompt comparison audit covers Sol only and is sealed from repair decisions. | Opus audits Sol and re-audits changed declarations, with the three-round cap. |
| Review and settle | Neon reviews every definition, datatype and inductive finding plus a seeded, stratified 20% of others. Use fixed checks, checked witnesses and author tie-breaks. | Same. |
| Prove | Sol proves raw Sol. Astra proves released Sol and, if different, raw Sol for a fixed-prover comparison. Astra’s translation is measured only. Reuse the archived Claude runs. | Astra proves released Sol. Sol proves raw Sol. On the Claude overlap, Astra proves released Opus and Opus proves raw Opus. |

### Per-theorem cost

| Routine step | US$/theorem | Basis |
|---|---:|---|
| Sol translation | 0.0205 | M1 whole translation |
| Opus audits | 0.0395 | Twice the M1 merged-audit rate to allow for stage 1 |
| Astra release proof | 0.0975 | M2 proof of 381 theorems |
| Sol direct proof | 0.0244 | Unmeasured. Assumes M2 Astra proof token volume and mix at Sol prices |
| Repairs and re-audit | 0.0100 | Planning allowance |
| **Routine subtotal** | **0.192** | **About $3,900 for 20,348 remaining theorems** |
| **One-time Astra translation comparison on M2** | **0.115–0.120 extra** | **About $44–46** for Astra translation and Opus audit beyond the Sol backfill |

These are logic-side projections. The Astra translation proxy includes an estimated stage 2 and incomplete stage-1 usage records. Budget separately for the rest of the backfill, compiler overlap, duplicated raw stage 2, Neon, witnesses and orchestration. Hard proof groups, cache rates and long-context charges can materially change the total.