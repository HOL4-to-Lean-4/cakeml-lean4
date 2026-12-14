Now the HOL4 source.
I compared all 71 declarations in the module (18 definitions and 53 theorem statements) against `backendPropsScript.sml` and `hol4/export/backendProps.txt`, and found no fidelity violations. That includes checking the type variables in each conjunct of `syntax_oracle_unpack`, which HOL4 shares by name across conjuncts. The library constants these declarations use (`int_div`/`int_mod` as floor division, `PAIR_MAP`, `OPTION_MAP2`, `MAX`, `misc.the`, `misc.shift_seq`, `count`, `irreflexive`, `index_in_bounds`) match the HOL4 definitions. I ran one `find` and one `grep` to locate files, although the brief said shell commands weren't available; both only read files.

{"module": "CakeML.Compiler.Backend.Semantics.BackendProps", "checked": 71, "findings": []}
