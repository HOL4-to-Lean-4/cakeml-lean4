# Milestone 4: the Claude arms of the 4-way comparison (15 December 2026)

Scope and protocol are the same as `runs/milestone4/`: 8 scripts, 206 theorems, a frozen M1 base, and the same briefs, stage-1 continuation
rule (DECISIONS 28) and fixed 4-part stage 2 as the GPT arms. Plan v3.5 P4 sets the roles. Opus 5.5 and Sonnet 5.5
translate. GPT-6.2 Astra, Opus and Neon audit both translations. Astra proves the released Opus translation, and Opus proves
its raw translation as the Claude-only baseline. Sonnet is measured and not proved. DECISIONS 72-75.

**Route (DECISIONS 72).** Claude via agy was out until 17 December. On the author's instruction (15 December, "use my
claude subscription in your cloud session"), every Claude run here is a subagent of a Claude Code session on the
author's subscription: model `opus` or `sonnet`, one subagent per unit, with the unit's brief unchanged. Subagents report
only a total token count, tool uses and wall time per run, so Claude cost is listed in tokens and not priced.

## Main results

1. **Opus 5.5 translated M4 with no error that any check found.** Stage 1 needed no continuation edit. Stage 2 gave 206
   of 206 statements, and every part built. The merged build passes, and check_frozen finds no violation. The scan reports
   one TYVARS-LOST at `backendProps.syntax_oracle_unpack`. The Lean statement there binds its type variables inside each
   conjunct (`∀ {α β γ}` per conjunct), which is equivalent to HOL4's 7 outer type variables, so this is a scan artifact
   and not an error. Astra reported 0 findings at stage 1 and 0 after the merge (16 units). Opus did the same (16 units),
   and so did Neon's blind audit of all 8 modules.
   *Insight:* Opus 5.5 and GPT-6.3 Astra are the two M4 translators with no real error. Opus also wrote the `Unitv`
   clause as `if x = [Unitv]`, the reading HOL4 means.
2. **Sonnet 5.5 made 17 errors, and 15 of them are lost polymorphism.**
   - **Lost polymorphism (15):** `add_metadata`, `state_cc`, `state_co`, `syntax_to_full_oracle`, `store_v_vs`,
     `result_vs`, `ctor_same_type`, `pmatch_stamps_ok`, `index_witness_length`, `pmatch_rows`, `ctor_same_type_OPTREL`,
     `pmatch_rows_ignore_clock`, `pmatch_rows_IMP_pmatch`, `build_rec_env_help_lem` and `flat_evaluate_def`.
   - **Dropped `+1`:** `flatLang.exp_size` drops the `+1` of `pair_size`.
   - **`Unitv` pattern:** `flatSem.evaluate_def` matches `Rval [Unitv]`, so `Unitv` becomes a pattern variable and the
     statement is false. This is the same error 6.2 Astra made.

   The scan flagged 10 of the lost-polymorphism cases at stage 1 and 15 after the merge. Stage 2 added
   `state_co_general` and `syntax_to_full_oracle_general` with the HOL4 types, but it kept the narrower constants under
   HOL4's names.

   | Auditor | Errors found (of 17) | What it missed |
   |---|---|---|
   | Astra, merged | all 17 | nothing |
   | Neon, blind | 16 | `flat_evaluate_def`, which only Astra reports |
   | Opus, merged | 10 | `exp_size` (it found this at stage 1), `pmatch_rows`, and the four FlatProps theorem cases |

   *Insight:* the two weaker translators of M4 failed in different ways. Sonnet loses type generality (as in M1, where it
   lost the most polymorphism), and 6.2 Astra misread a HOL4 term as a pattern. The `Unitv` error now appears in two
   families, so it reflects the HOL4 source (a constant used in a case pattern) and is not a quirk of one model.
3. **Both provers proved the Opus translation in full, 206 of 206.** For each proof, `check_proved.py` reports 0 statements
   and 0 definitions changed, 0 forbidden tokens and 0 `sorry`. `check_frozen.py` reports 0 violations. The scan in proved
   phase finds 0 `sorry` and only the artifact above. The released translation is the raw one (no audit finding, so no
   repair), so Astra and Opus proved the same statements.

   | Prover | Wall minutes per part (A / B / C / D) | Usage |
   |---|---|---|
   | Opus 5.5 (subagents) | 106 / 10 / 43 / 27 | 1.25M subagent tokens |
   | GPT-6.2 Astra | 141 / 8 / 17 / 21 | US$105.34 |

   - Opus part A hit the author's 5-hour usage limit and finished in a second run after the reset.
   - Astra's runs were cut by a container restart at 07:14 UTC. Parts B and C then needed one build-fix round each
     (DECISIONS 58).
   - Part A (flatProps, 84 theorems) was the hardest for both provers, and `simple_do_app_thm` was the last theorem for
     each. Opus built a copy of `do_app` with one lemma per operator. Astra's Lean checks for it reached the 15 GB memory
     limit several times.

   *Insight:* a faithful translation proved in full by two provers of different families is the strongest evidence this
   study has that the Opus statements are right. Neither prover found a false statement, which agrees with all three audits.
4. **The Claude translators did not stop early.** Opus and Sonnet each finished stage 1 in their first run, and the
   continuation round changed no file. Every GPT translator so far (Astra 6.2 and 6.3, Sol, M1-M4) stopped early and used
   all 4 rounds.

## Clean room for the Opus prover (DECISIONS 73)

Subagents of the session cannot be fenced by a deny-list the way the Claude Code CLI provers of M1-M3 were. So, with the
author's approval (15 December), every local copy of the HOL4 scripts was deleted before the Opus provers started:
- the 291 `hol4/` folders under the work root;
- every translator and auditor transcript (`*.codex`, `*.raw`, `*.jsonl`);
- the CakeML clone's `*Script.sml`, `*.lem` and `.git`, and its generated `.hol/docs` pages;
- the fork and raw-repository clones.

Everything deleted had first been pushed to the private raw repository, and a search for proof text found no copy left.
After the provers finished, the scripts were restored from GitHub at the pinned commit 080a3bd. The preflight then ran on
all 4 Opus workspaces against the restored scripts and found no HOL4 proof text (0 findings).
- **What remained:** the compressed Neon packages in the shared project folder and this session's own log.
- **Subagent rule breaks:** the subagents ran shell commands outside the brief's Bash list (sed, python, grep, pipes), and
  two wrote a scratch file to `/tmp`. Each reported this itself.

## Cost and usage

| Item | Measure |
|---|---|
| Astra audits of the Claude arms (32 units: stage 1 and merged, Opus and Sonnet) | US$26.10 |
| Astra proof of the Opus translation (4 parts, including cut runs and build-fix rounds) | US$105.34 |
| **GPT total (OpenAI list price, `costs_gpt.tsv`)** | **US$131.44** |
| Opus translation (stage 1 + continuation + stage 2), subagent tokens | 1.34M |
| Sonnet translation, subagent tokens | 0.95M |
| Opus audits (32 units of both arms), subagent tokens | 3.02M |
| Opus proof of its raw translation, subagent tokens | 1.25M |
| Neon blind audits (16 units, subscription), input + output / cache reads | 4.28M / 17.8M |

Subagent token counts are the totals that Claude Code reports per subagent. They have no split into cache reads, cache
writes and output, so they cannot be priced or compared with the M1-M3 Claude Code process records. For example, the M2
Opus prover used 97.1M tokens, mostly cache reads, for $59.96. The per-run figures are in `translate/`, `audit/opus/` and
`prove/`.

## Records

- `audit/astra_s1/`, `audit/astra_m/`: Astra's outputs for each unit.
- `audit/opus/`: Opus subagent outputs and usage (`s1_*`, `m_*`).
- `audit/neon/`: Neon's blind responses and ledger.
- `scans/`: stage-1, merged and proved scans.
- `prove/`: PROGRESS files of each part, check logs, Astra driver logs, and Opus subagent usage.
- `costs_gpt.tsv`: per-call GPT usage.

The proved Lean trees (`proved_opusraw`, `proved_opusrep`) and the work folders are in the private raw repository under
`cakeml-lean4/milestone4-work/`.

## Limits

- No Claude cost is priced for these arms: subagents expose no per-call usage.
- Neon and Opus audited the merged Sonnet translation with no repair, as P4 sets for a measured-only arm. Sonnet's `Unitv`
  error is shown by the audits; it was not refuted by a prover.
