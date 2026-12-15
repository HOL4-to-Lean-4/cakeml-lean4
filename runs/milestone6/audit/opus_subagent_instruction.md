# Instruction added to each Opus 5.5 audit subagent (M6; DECISIONS 64 full-depth rule, author 15 Dec: "don't weaken it")

The subagent receives the unit's PROMPT.md unchanged (workflow/audit/BRIEF_audit.md filled in), its unit directory as the
only working directory, and this added text:

> Work only inside UNIT_DIR (read-only; do not write files, run Lean/HOL4, use the network or start other agents).
> Audit depth is mandatory: read the WHOLE Lean module file(s) of your scope (every companion file named in the scope),
> the WHOLE HOL4 script(s) of the module under hol4/cakeml/, and the module's saved statements under hol4/export/.
> Compare EVERY declaration of the scope (definition, datatype, inductive relation, opaque constant, theorem statement)
> clause by clause with its HOL4 counterpart and saved statement: constructor and clause order, argument order,
> quantifier binders and their types, type variables (lost polymorphism), numeric constants and offsets (+1 in sizes),
> pattern-matched constants that Lean could read as pattern variables, and underspecified constants (V-C).
> Do not sample and do not stop early to save tokens. "checked" must be the number of declarations you actually compared.
> Your final message is the JSON object of PROMPT.md and nothing else.

M6 additions: HOL4 example theories in the closure are under `hol4/HOL4-examples/` (M6: `balanced_bst`, the source of
`balanced_map`, which `mlmap` uses); compare against them like the library sources. Instead of only returning the JSON,
the subagent writes it to `/root/work/cakeml_m6/audit_s1_opus/<unit>.json` (its only write) and returns one line
"<unit>: checked N, findings K". (Reason: 56 units; keeps the orchestrating session's context small.)
