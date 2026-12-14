Now the HOL4 source.
I found no fidelity violations in `CakeML.Compiler.Backend.BackendCommon`. I compared all 70 declarations against `backend_commonScript.sml` and the saved statements in `hol4/export/backend_common.txt`.

- **Definitions and datatypes:** they match HOL4, including the constructor order behind the `*2num` maps and the full case analysis in `mk_cons` and `mk_union`. In `is_smallnum`, the Lean expression groups as `(2 ^ bits) / 4` on naturals, the same as HOL4's `2 ** bits DIV 4`.
- **Supporting library definitions:** `sptree.lookup` and `sptree.delete` take the key first, as in HOL4. `CHR`, `n2w`/`w2n`, `list_size`, `EVEN`, `MEM` and `mlit` (which unfolds to `strlit`) also match.
- **Possible V-C cases:** none. `num2smallnum_op`, `num2annotation` and `num2opw` return an opaque value for numbers outside the constructor range, so Lean can't prove anything HOL4 leaves open. `CHR` is only applied to `w2n` of an 8-bit word, which is always below 256.
- **Theorems:** all 11 statements match the saved HOL4 versions.

{"module": "CakeML.Compiler.Backend.BackendCommon", "checked": 70, "findings": []}
