# HOL4-to-Lean repair round 1

In `lean/CakeML/Candle/Standard/Syntax/HolSyntaxExtra.lean`, each repair adds parentheses so the premise governs both directions of the equivalence. The last column gives the line of the corresponding saved statement in `hol4/export/holSyntaxExtra.txt`.

| Finding | Lean theorem | Equivalence placed under the premise | HOL4 line |
| --- | --- | --- | --- |
| F1 | `VFREE_IN_ACONV` | Under `ACONV s t`, a variable occurs free in `s` iff it occurs free in `t`. | 93 |
| F2 | `hypset_ok_eq` | Under `hypset_ok h1 ∧ hypset_ok h2`, the lists are equal iff their sets are equal. | 795 |
| F3 | `VFREE_IN_VSUBST` | Under `welltyped tm`, the variable occurs free after substitution iff some free variable of `tm` has a substitution lookup result containing it free. | 54 |
| F4 | `term_ok_equation` | Under `is_std_sig sig`, the equation satisfies `term_ok` iff both operands satisfy `term_ok` and their types agree. | 353 |
| F5 | `dbVFREE_IN_VFREE_IN` | Under `welltyped tm`, `dbVFREE_IN (db x) (db tm)` iff `VFREE_IN x tm`. | 942 |
| F6 | `dbterm_ACONV` | When both terms are well typed, they are alpha-equivalent iff their `dbterm []` representations are equal. | 1024 |
| F7 | `ACONV_db` | When both terms are well typed, they are alpha-equivalent iff their `db` representations are equal. | 1177 |
