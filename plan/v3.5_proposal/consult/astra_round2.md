### O1. Main prover

**Decision.** Keep Astra as main prover of the repaired Sol translation. Give Opus the operational fidelity audit. On M2, have Astra also prove raw Sol if repairs change its input.

**Why.** This puts proof work on GPT and holds the main prover fixed when comparing the Opus and Sol release candidates on the same 381 theorems. Both M2 provers finished identical Opus statements, at $37.14 for Astra and $59.96 for Opus. That paired result carries more weight than M1, where Astra inherited Opus’s partial proofs. Lean checks each proof, and `check_proved.py` checks that the prover preserved the statements and definitions. A weakened statement can still pass both checks, which makes the cross-family fidelity audit essential.

I benefit from retaining the prover role and helped choose the design. The Claude orchestrator also has a family interest. Keep my M2 comparison audit sealed from repair decisions, isolate all prover sessions from HOL4 proofs and audit records, and have the author verify outcomes. Same-family proof completion carries limited weight as independent evidence of fidelity.

**Evidence that would change it.** A matched compiler trial showing that Opus completes substantially more of the same statements within budget, or that GPT_HH delays make Astra proving impractical.

### O2. Baseline asymmetry

**Decision.** Define the direct baseline as “the release translator proves its own unrepaired translation.” Use Sol for both roles. Fork before any audit-driven edit and run raw stage 2 separately if stage-1 definitions diverge.

**Why.** This gives each workflow a direct comparison on its chosen translator’s output. Label the arms **Opus direct** and **Sol direct**. State that the Claude workflow used its strongest model and the GPT workflow selected Sol for cost. Their scores describe those two deployments. A strongest-model or family ranking exceeds the evidence. The Sol-direct versus Sol-release proof comparison changes both repair status and prover. The additional M2 Astra proof on distinct raw Sol holds the prover fixed for that comparison.

**Evidence that would change it.** If a prospective trial justifies adopting Astra as release translator, Astra-direct becomes the corresponding baseline. A strongest-model research question would require a separate full Astra-direct arm.

### O3. Compiler overlap

**Decision.** Before compiler runs, register the eligible compiler milestone targets. Run both protocols on the complete closure with the fewest new theorems against a common frozen base, breaking ties by target name. Use 381 new theorems, the size of M2, as the planning cap.

**Why.** One paired closure gives a within-compiler comparison at bounded scope. It supports a claim about that closure. Compiler-wide generalization requires broader coverage, particularly of longer proofs. If every eligible closure exceeds the cap, cost the smallest complete closure and seek a budget amendment before making a compiler comparison.

**Evidence that would change it.** A reversal of the M2 result or compiler-specific release blockers would justify a second prespecified closure with a different proof profile.

### O4. Publication venue

**Decision.** Report the switch, backfill and compiler overlap in the Phase 2 repository and a separate migration paper. Keep the v3.4 ITP submission within its stated Phase 1 scope.

**Why.** V3.4 explicitly excludes Phase 2 evidence. The migration paper can identify the cost-driven amendment, retrospective M2 comparison and prospective compiler test by date.

**Evidence that would change it.** An explicit, dated author amendment to the ITP paper’s scope, with the chronology and model participation disclosed.

### Final roles

| Role | M2 backfill | M3 onward |
|---|---|---|
| Translate and repair | Sol on frozen M1 base. Reuse archived Claude runs. | Sol. On compiler overlap also run Opus with repairs and Sonnet measured only. |
| Audit | Opus audits Sol definitions and merged output. Astra independently audits the same snapshots for comparison. | Opus audits Sol and re-audits repairs. Astra audits Claude arms on overlap. |
| Review and settle | Neon reviews all definition, datatype and inductive findings plus a seeded, stratified 20% of others. Scripts, checked Astra witnesses and author tie-breaks settle remaining findings. | Same operating rules and three-round repair cap. |
| Prove | Sol proves raw Sol. Astra proves released Sol and distinct raw Sol. Reuse both M2 Opus-translation proof runs. | Astra proves released Sol. Sol proves raw Sol. On overlap, Astra also proves released Opus and Opus proves raw Opus. |

### Final routine cost estimate

| Step | US$/theorem | Basis |
|---|---:|---|
| Sol translation | 0.0205 | M1 Sol, $23.17 / 1,131 |
| Opus audits | 0.0395 | Twice M1’s merged-audit rate to allow for stage 1 |
| Astra main proof | 0.0975 | M2, $37.14 / 381 |
| Sol direct proof | 0.0244 | Unmeasured. Assumes Astra’s M2 token volume and mix at Sol’s quarter-price rates. |
| Repairs and re-audit | 0.0100 | Illustrative allowance |
| **Routine subtotal** | **0.192** | **About $3,900 for 20,348 remaining theorems** at logic-side rates. Budget separately for the bridge, overlap, duplicated raw stage 2, Neon, witnesses and orchestration. Compiler proof difficulty, cache rates and long-context charges remain unmeasured for this setup. |