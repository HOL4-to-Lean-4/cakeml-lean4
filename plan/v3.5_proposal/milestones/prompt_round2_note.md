=== ROUND 2: exact recomputation by the orchestrating session ===
The session recomputed your ENDS in order (closure of each row's ends minus everything covered before, starting from the 32 M1+M2 scripts; `[no_sig_docs]` stripped from names, a scan fix that does not change counts). Coverage is complete: 0 core scripts left, no non-core script pulled in, total 20,142 new theorems. But the per-milestone sizes differ a lot from your estimates:

M3 1,143 | M4 206 | M5 3,119 | M6 991 | M7 1,239 | M8 843 | M9 86 | M10 183 | M11 268 | M12 1,184 | M13 1,097 | M14 2,163 | M15 838 | M16 972 | M17 1,071 | M18 477 | M19 331 | M20 650 | M21 900 | M22 414 | M23 232 | M24 674 | M25 616 | M26 445

Why: M5's `simpleIO`/alt-semantics ends pull in the whole basis, CF and translator (TextIOProof 368, ml_translator 337, ml_monad_translator 184, fsFFIProps 157 ...), so M9-M11 become tiny. M14's cv ends reach the theory `compiler`, which imports the translated compiler (bootstrap/translation/*Prog) and the candle/overloading kernel and syntax (holSyntaxExtra 612, holSyntaxCyclicity 391, holKernelProof 195), so those enter in M14, long before the Candle milestones. Per-milestone new scripts (path(theorems)) are listed below.

Revise the split with these facts. Keep what is sound, fix the order and the ends so each milestone is about 300-1,500 new theorems where possible and ends at meaningful theorems; say explicitly where the theory `compiler` (and with it the translated compiler and the overloading Candle kernel) should enter and why; keep or change the 4-way host and M3. The session will recompute again. Output: the same table (id | name | end theories | est. new theorems | est. cost | reason), a short list of what changed and why, and the `ENDS` block. At most about 1,500 words outside the table.

=== Per-milestone new scripts of round 1 (exact) ===
