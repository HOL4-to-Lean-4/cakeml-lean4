You are gpt-6.2-astra. The author of the study asks you to design the milestone split for the rest of the CakeML HOL4-to-Lean 4 migration. Answer from the material below; you have no tools. You hold roles in the study (main translator and prover from milestone 3, auditor of Claude arms); where that affects a judgement, say so and choose the reading less favourable to you.

## Setup (agreed with the author on 4 December 2026, plan v3.5)
- Milestone = the dependency closure of one or more end theorems, translated bottom-up; modules of earlier milestones are reused and frozen. Per milestone: stage 1 (definitions), audit of stage 1, stage 2 (statements, 4 parts split by whole module), scans, audit, Neon sample, settle, repair (at most 3 rounds), prove (provers never see HOL4 proofs), release, push.
- Done: M1 = type soundness (`typeSound`, 25 scripts, 1,131 theorems at the pin of M1), M2 = Candle `proves_sound` (7 scripts of candle/standard, 381 theorems). Together 32 scripts, 1,526 theorems by the count below. They are the frozen base.
- Current README text for M3: "`small_big_decs_equiv`, parser `completeness`, `infer_prog_sound`", then "larger milestones towards the compiler's top-level correctness theorem".
- From M3: you (Astra) translate, Claude Opus audits, you repair and prove; you also prove your own unrepaired translation (direct baseline). One compiler-side milestone hosts a 4-way comparison (Opus, Sonnet, Astra, Sol translate; Opus and Astra audit all four). The plan had proposed `flat_elimProof` for it, but that script does NOT exist at the pin (it was added upstream later), so a new host is needed; the author's planning cap for it was about 381 new theorems (the size of M2).
- Scope "core" = CakeML without examples/, pancake/, tutorial/ (decided earlier). 
- Cost per theorem (logic-side rates from M1-M2 ledgers): routine GPT-led about US$0.23-0.33 (Astra translation 0.075, Opus audit 0.040, repairs 0.015, Astra proof 0.098, Astra direct proof 0-0.098). Proof cost has a heavy tail: Astra spent about US$0.94 per theorem on the hard `do_app` case-analysis group in M1. Compiler proofs are longer (about 34 HOL4 script lines per theorem against 25 for Candle). 4-way milestone extra: about US$1.0-1.8 per theorem for that milestone.
- Practical limits seen: one stage-1 run over 25 scripts needed 3-5 sessions; stage 2 of 1,131 theorems was split into 4 parts of about 280; M1 (1,131 theorems) took about 2 days end to end, M2 (381) about 1 day. Weekly usage limits and gateway rate limits interrupt long runs.

## Data (computed by the orchestrating session from CakeML at the pin 080a3bdd, 25 Nov 2026)
Counts are per script: `Theorem`/`Triviality` declarations and `store_thm`/`save_thm` calls (a few counted twice or missed by regex), source lines. Dependencies are the `Ancestors` lines of each script, resolved to CakeML scripts only; HOL4 library theories (words, sptree, finite maps, etc.) are NOT counted and need Lean counterparts too. Candle has two variants (candle/standard and candle/overloading) with the same theory names; resolution prefers the nearest directory. Total core: 642 scripts, 21,668 theorems; not yet done: 20,142.

Table 1 (targets.tsv): candidate end theories (every core script under a proofs directory or named *Proof/*Sound/*Correct, plus every sink = script no core script imports). Columns: closure size in scripts and theorems, and the NEW scripts, theorems and lines relative to M1+M2 only (not relative to each other: when you chain milestones, a later one's new count shrinks by what earlier ones covered).
Table 2 (scripts.tsv): every core script with theorem, definition and line counts, whether done, and its direct core ancestors.

Key closures (new vs M1+M2): compilerProof 12,144 thms (272 scripts); backendProof 11,507; x64BootstrapProof 14,651 (334 scripts); source_to_flatProof 811; flat_to_closProof 550; clos_to_bvlProof 775; data_to_wordProof 6,934 (211 scripts, it pulls in the basis and translator through some ancestor); word_to_stackProof 928; lab_to_targetProof 707; inferSound 674; bigSmallEquiv 228; pegComplete 241; basisProg 2,117; holConsistency (overloading) 995. Possible small compiler-side 4-way hosts: flat_ticksProof 206 (flatLang, flatSem, flatProps, backendProps, flat_ticks pass), word_unreachProof 52 (wordLang, wordSem, a wordLang pass), stack_namesProof 195, lab_filterProof 208, source_dceProof 174, clos_ticksProof 328.

## Task
Design milestones M3, M4, ... that together cover all of core CakeML (the 20,142 remaining theorems, or say explicitly which parts you leave out of "core" and why). Requirements:
1. Each milestone ends at one or more meaningful theorems (name the end theories from Table 1) and is the closure of those ends minus everything earlier. Order bottom-up so later milestones reuse earlier modules, towards the compiler's top-level correctness (compilerProof / backendProof, then target-specific and bootstrap results), and also cover basis, translator, characteristic (CF), candle (remaining), cv_translator, inference, parsing, alternative semantics, repl, dafny/scheme front ends, encoders.
2. Size: aim at milestones the workflow can run end to end in about 1-3 days (roughly 300-1,500 new theorems); split large closures (e.g. the backend) by intermediate language or pass, each piece ending at a pass-correctness theorem. Say where a milestone cannot be made smaller and why.
3. Name the 4-way host (small, compiler-side, has the shape of later compiler milestones: an IL with its semantics plus a pass proved correct; within about 381 new theorems) and say where in the order it should come, and why.
4. Say whether the README's M3 (small_big_decs_equiv, parser completeness, infer_prog_sound) should stay M3, and why.
5. For each milestone give: id, short name, end theories, new scripts and new theorems (your estimate from the tables; the session will recompute exact counts from your end theories), cost estimate at the routine rate with the heavy-tail note where relevant, and a one-line reason.
6. Risks and weak points of your split (e.g. regex counts, HOL4 library theories not counted, huge single scripts, cross-cutting dependencies such as data_to_wordProof pulling the basis, cv_translator/bootstrap being proofs-by-evaluation that may not translate meaningfully). Say which parts of core may not be worth migrating (e.g. tests, proofs by computation, generated bootstrap) and propose how to treat them, with reasons.

Output: first a table, one row per milestone, with columns: id | name | end theories (exact names as in Table 1, separated by spaces) | est. new scripts | est. new theorems | est. cost US$ | reason. Then sections for items 3, 4 and 6. Then a fenced block named `ENDS` with one line per milestone: `M<n> <end theory> <end theory> ...` using exact names from the tables, for recomputation. At most about 2,500 words outside the tables.

=== Table 1: targets.tsv ===
theory	path	closure_scripts	closure_thms	new_scripts_vs_M1M2	new_thms_vs_M1M2	new_lines	sink
ArrayProof	basis/ArrayProofScript.sml	59	2233	34	1088	26037	
BankersQueue	translator/okasaki-examples/BankersQueueScript.sml	45	2086	20	941	21233	yes
BatchedQueue	translator/okasaki-examples/BatchedQueueScript.sml	45	2086	20	941	21225	yes
BinaryRandomAccessLists	translator/okasaki-examples/BinaryRandomAccessListsScript.sml	46	2094	21	949	21385	yes
BinomialHeap	translator/okasaki-examples/BinomialHeapScript.sml	46	2118	21	973	21842	yes
BottomUpMergeSort	translator/okasaki-examples/BottomUpMergeSortScript.sml	46	2110	21	965	21586	yes
CommandLineProof	basis/CommandLineProofScript.sml	72	2611	47	1466	34502	
DoubleFFI	basis/DoubleFFIScript.sml	64	2210	39	1065	26112	yes
HashtableProof	basis/HashtableProofScript.sml	65	2321	40	1176	28933	yes
HoodMelvilleQueue	translator/okasaki-examples/HoodMelvilleQueueScript.sml	45	2081	20	936	21274	yes
ImplicitQueue	translator/okasaki-examples/ImplicitQueueScript.sml	45	2094	20	949	21403	yes
LazyPairingHeap	translator/okasaki-examples/LazyPairingHeapScript.sml	46	2107	21	962	21566	yes
LeftistHeap	translator/okasaki-examples/LeftistHeapScript.sml	46	2102	21	957	21472	yes
ListProof	basis/ListProofScript.sml	45	2082	20	937	21176	yes
PairingHeap	translator/okasaki-examples/PairingHeapScript.sml	46	2104	21	959	21471	yes
PhysicistsQueue	translator/okasaki-examples/PhysicistsQueueScript.sml	45	2088	20	943	21262	yes
RealTimeQueue	translator/okasaki-examples/RealTimeQueueScript.sml	45	2088	20	943	21261	yes
RedBlackSet	translator/okasaki-examples/RedBlackSetScript.sml	46	2113	21	968	21724	yes
RuntimeProof	basis/RuntimeProofScript.sml	46	2159	21	1014	21601	
San	compiler/backend/San/SanScript.sml	25	934	13	76	5146	yes
SplayHeap	translator/okasaki-examples/SplayHeapScript.sml	46	2107	21	962	21627	yes
TextIOProof	basis/TextIOProofScript.sml	76	3145	51	2000	46191	
UnbalancedSet	translator/okasaki-examples/UnbalancedSetScript.sml	46	2097	21	952	21370	yes
UnsafeProof	basis/UnsafeProofScript.sml	90	3286	65	2141	51169	yes
Word8ArrayProof	basis/Word8ArrayProofScript.sml	57	2191	32	1046	24438	
ag32BootstrapProof	compiler/bootstrap/compilation/ag32/proofs/ag32BootstrapProofScript.sml	350	15700	322	14272	451058	yes
ag32Prog[no_sig_docs]	compiler/bootstrap/translation/ag32ProgScript.sml	110	4820	84	3638	89234	yes
ag32_basis_ffiProof	compiler/backend/ag32/proofs/ag32_basis_ffiProofScript.sml	294	12967	269	11822	383876	
ag32_configProof	compiler/backend/ag32/proofs/ag32_configProofScript.sml	286	12681	261	11536	364838	
ag32_ffi_codeProof	compiler/backend/ag32/proofs/ag32_ffi_codeProofScript.sml	22	676	15	212	12570	
ag32_ffi_returnSpec	compiler/backend/ag32/proofs/ag32_ffi_returnSpecScript.sml	21	625	14	161	8479	
ag32_machine_config	compiler/backend/ag32/proofs/ag32_machine_configScript.sml	288	12746	263	11601	368711	
ag32_memoryProof	compiler/backend/ag32/proofs/ag32_memoryProofScript.sml	289	12770	264	11625	370033	
ag32_prog	compiler/backend/ag32/proofs/ag32_progScript.sml	19	604	12	140	7662	
ag32_targetProof	compiler/encoders/ag32/proofs/ag32_targetProofScript.sml	12	519	6	55	3257	
alt_semantics	semantics/alt_semantics/proofs/alt_semanticsScript.sml	37	1363	14	320	11857	
arm7Prog[no_sig_docs]	compiler/bootstrap/translation/arm7ProgScript.sml	36	1730	11	585	10431	yes
arm7_configProof	compiler/backend/arm7/proofs/arm7_configProofScript.sml	287	12721	262	11576	365838	yes
arm7_eval_encode[no_sig_docs]	compiler/encoders/arm7/arm7_eval_encodeScript.sml	11	500	5	36	1627	yes
arm7_targetProof	compiler/encoders/arm7/proofs/arm7_targetProofScript.sml	12	564	6	100	3334	
arm8BootstrapProof	compiler/bootstrap/compilation/arm8/proofs/arm8BootstrapProofScript.sml	369	16222	337	14696	455721	yes
arm8Prog[no_sig_docs]	compiler/bootstrap/translation/arm8ProgScript.sml	36	1736	11	591	10569	yes
arm8ReplProof	compiler/bootstrap/compilation/arm8/proofs/arm8ReplProofScript.sml	343	15463	315	14035	433651	
arm8_asl_configProof	compiler/backend/arm8_asl/arm8_asl_configProofScript.sml	290	12747	265	11602	370883	
arm8_asl_targetProof	compiler/encoders/arm8_asl/proofs/arm8_asl_targetProofScript.sml	14	590	8	126	8461	
arm8_configProof	compiler/backend/arm8/proofs/arm8_configProofScript.sml	287	12703	262	11558	365575	
arm8_targetProof	compiler/encoders/arm8/proofs/arm8_targetProofScript.sml	12	549	6	85	3204	
arm8_targetProofLemmas	compiler/encoders/arm8/proofs/arm8_targetProofLemmasScript.sml	11	521	5	57	1847	yes
array_global_stateProg	translator/monadic/examples/array_global_stateProgScript.sml	43	2252	18	1107	22356	yes
array_local_stateProg	translator/monadic/examples/array_local_stateProgScript.sml	43	2252	18	1107	22480	yes
asmSignedTests	compiler/encoders/tests/asmSignedTestsScript.sml	17	513	11	49	4517	yes
assert_shapeProg	translator/monadic/examples/assert_shapeProgScript.sml	43	2252	18	1107	22239	yes
backendProof	compiler/backend/proofs/backendProofScript.sml	284	12652	259	11507	363912	
backend_ag32_cv[no_sig_docs]	cv_translator/backend_ag32_cvScript.sml	99	1199	88	713	38105	yes
backend_arm7	compiler/backend/cv_compute/backend_arm7Script.sml	11	499	5	35	1519	yes
backend_arm8_cv[no_sig_docs]	cv_translator/backend_arm8_cvScript.sml	98	1213	87	727	37652	yes
backend_cv[no_sig_docs]	cv_translator/backend_cvScript.sml	95	1465	84	979	40480	yes
backend_itreeProof	compiler/backend/proofs/backend_itreeProofScript.sml	302	13043	277	11898	378185	yes
backend_mips	compiler/backend/cv_compute/backend_mipsScript.sml	11	500	5	36	1558	yes
backend_riscv_cv[no_sig_docs]	cv_translator/backend_riscv_cvScript.sml	98	1202	87	716	37376	yes
backend_word_cv[no_sig_docs]	cv_translator/backend_word_cvScript.sml	91	1174	80	688	36132	yes
backend_x64_cv[no_sig_docs]	cv_translator/backend_x64_cvScript.sml	98	1205	87	719	37494	yes
backend_x64_eval	cv_translator/backend_x64_evalScript.sml	1	0	1	0	13	yes
basisProg_cv[no_sig_docs]	basis/basisProg_cvScript.sml	89	3262	64	2117	50649	yes
basisTypeCheck[no_sig_docs]	compiler/inference/tests/basisTypeCheckScript.sml	1	0	1	0	40	yes
basis_cv[no_sig_docs]	basis/pure/basis_cvScript.sml	5	505	2	41	898	yes
basis_defProg[no_sig_docs]	compiler/bootstrap/translation/basis_defProgScript.sml	32	1686	7	541	8388	yes
benchmark	translator/okasaki-examples/benchmarkScript.sml	45	2082	20	937	21345	yes
bigClock	semantics/alt_semantics/proofs/bigClockScript.sml	15	812	4	58	2534	
bigSmallEquiv	semantics/alt_semantics/proofs/bigSmallEquivScript.sml	22	1086	10	228	8103	
bigSmallInvariants	semantics/alt_semantics/proofs/bigSmallInvariantsScript.sml	11	470	3	0	1376	
bigStepProps	semantics/alt_semantics/proofs/bigStepPropsScript.sml	15	863	3	5	1195	
bvi_inlineProof	compiler/backend/proofs/bvi_inlineProofScript.sml	35	1109	25	367	11603	
bvi_letProof	compiler/backend/proofs/bvi_letProofScript.sml	35	1055	25	313	9960	
bvi_tailrecProof	compiler/backend/proofs/bvi_tailrecProofScript.sml	35	1147	25	405	12989	
bvi_tailrec_test[no_sig_docs]	compiler/backend/tests/bvi_tailrec_testScript.sml	12	509	6	45	1888	yes
bvi_tmcProof	compiler/backend/proofs/bvi_tmcProofScript.sml	35	1262	25	520	17191	
bvi_to_dataProof	compiler/backend/proofs/bvi_to_dataProofScript.sml	204	4596	179	3451	111361	
bvl_constProof	compiler/backend/proofs/bvl_constProofScript.sml	33	1046	23	304	9467	
bvl_handleProof	compiler/backend/proofs/bvl_handleProofScript.sml	35	1111	25	369	10720	
bvl_inlineProof	compiler/backend/proofs/bvl_inlineProofScript.sml	37	1165	27	423	13402	
bvl_jumpProof	compiler/backend/proofs/bvl_jumpProofScript.sml	32	1012	22	270	8666	yes
bvl_to_bviProof	compiler/backend/proofs/bvl_to_bviProofScript.sml	50	1843	40	1101	35831	
cfTactics	characteristic/cfTacticsScript.sml	39	1987	14	842	15454	yes
cf_examples	characteristic/examples/cf_examplesScript.sml	89	3282	64	2137	51108	yes
cf_tutorial	characteristic/examples/cf_tutorialScript.sml	89	3264	64	2119	50918	yes
clos_annotateProof	compiler/backend/proofs/clos_annotateProofScript.sml	20	1120	10	378	8996	yes
clos_callProof	compiler/backend/proofs/clos_callProofScript.sml	20	1197	10	455	12233	yes
clos_constantProof	compiler/backend/proofs/clos_constantProofScript.sml	30	949	20	207	7204	yes
clos_fvsProof	compiler/backend/proofs/clos_fvsProofScript.sml	19	1061	9	319	7596	
clos_interpProof	compiler/backend/proofs/clos_interpProofScript.sml	19	1060	9	318	8513	
clos_knownProof	compiler/backend/proofs/clos_knownProofScript.sml	29	1463	19	721	18681	yes
clos_knownProps	compiler/backend/proofs/clos_knownPropsScript.sml	16	538	10	74	2895	
clos_letopProof	compiler/backend/proofs/clos_letopProofScript.sml	19	1063	9	321	7712	
clos_mtiProof	compiler/backend/proofs/clos_mtiProofScript.sml	19	1101	9	359	8636	yes
clos_numberProof	compiler/backend/proofs/clos_numberProofScript.sml	19	1070	9	328	8143	yes
clos_opProof	compiler/backend/proofs/clos_opProofScript.sml	19	1102	9	360	8393	
clos_op_test[no_sig_docs]	compiler/backend/tests/clos_op_testScript.sml	11	486	5	22	1313	yes
clos_ticksProof	compiler/backend/proofs/clos_ticksProofScript.sml	19	1070	9	328	7893	
clos_to_bvlProof	compiler/backend/proofs/clos_to_bvlProofScript.sml	33	1517	23	775	22057	
cmlNTProps	compiler/parsing/proofs/cmlNTPropsScript.sml	8	580	2	99	1199	
cmlPtreeConversionProps	semantics/proofs/cmlPtreeConversionPropsScript.sml	12	556	2	61	1199	yes
cmlTests	compiler/parsing/tests/cmlTestsScript.sml	14	529	4	34	2350	yes
compilerProof	compiler/proofs/compilerProofScript.sml	297	13289	272	12144	387020	yes
compiler_ag32Prog[no_sig_docs]	compiler/bootstrap/translation/compiler_ag32ProgScript.sml	83	3231	58	2086	48705	yes
compiler_arm8Prog[no_sig_docs]	compiler/bootstrap/translation/compiler_arm8ProgScript.sml	83	3234	58	2089	48663	yes
compiler_commonProg[no_sig_docs]	compiler/bootstrap/translation/compiler_commonProgScript.sml	195	4202	170	3057	98205	yes
compiler_mainProg[no_sig_docs]	compiler/bootstrap/translation/compiler_mainProgScript.sml	195	4210	170	3065	98520	yes
compiler_replProof	compiler/bootstrap/translation/proofs/compiler_replProofScript.sml	251	7087	223	5659	169666	
compiler_x64Prog[no_sig_docs]	compiler/bootstrap/translation/compiler_x64ProgScript.sml	83	3234	58	2089	48665	yes
computeProof	candle/prover/compute/computeProofScript.sml	26	2184	17	1677	40859	
compute_evalProof	candle/prover/compute/compute_evalProofScript.sml	21	2120	12	1613	39032	
compute_execProof	candle/prover/compute/compute_execProofScript.sml	24	2169	15	1662	40104	
compute_syntaxProof	candle/prover/compute/compute_syntaxProofScript.sml	19	2070	10	1563	36755	
dafny_compilerCompile	compiler/dafny/compilation/dafny_compilerCompileScript.sml	103	3267	78	2122	52543	yes
dafny_compilerProof	compiler/dafny/proofs/dafny_compilerProofScript.sml	38	1743	24	881	23566	yes
dafny_freshenProof	compiler/dafny/proofs/dafny_freshenProofScript.sml	13	696	10	232	5551	
dafny_remove_assertProof	compiler/dafny/proofs/dafny_remove_assertProofScript.sml	9	521	6	57	1610	
dafny_to_cakemlProof	compiler/dafny/proofs/dafny_to_cakemlProofScript.sml	25	1282	13	424	11124	
dafny_vcgProof	compiler/dafny/vcg/dafny_vcgProofScript.sml	16	961	13	497	12112	
dafny_vcg_example	compiler/dafny/vcg/examples/dafny_vcg_exampleScript.sml	32	1695	7	550	9284	yes
data_liveProof	compiler/backend/proofs/data_liveProofScript.sml	199	4432	174	3287	105778	
data_monad	compiler/backend/semantics/data_monadScript.sml	198	4267	173	3122	101536	yes
data_simpProof	compiler/backend/proofs/data_simpProofScript.sml	199	4423	174	3278	104792	
data_spaceProof	compiler/backend/proofs/data_spaceProofScript.sml	199	4426	174	3281	105325	
data_to_wordProof	compiler/backend/proofs/data_to_wordProofScript.sml	236	8079	211	6934	227839	
data_to_word_assign_blockProof	compiler/backend/proofs/data_to_word_assign_blockProofScript.sml	215	6582	190	5437	167111	
data_to_word_assign_commonProof	compiler/backend/proofs/data_to_word_assign_commonProofScript.sml	214	6492	189	5347	160924	
data_to_word_assign_globProof	compiler/backend/proofs/data_to_word_assign_globProofScript.sml	215	6500	190	5355	161200	
data_to_word_assign_intProof	compiler/backend/proofs/data_to_word_assign_intProofScript.sml	217	6591	192	5446	167416	
data_to_word_assign_memProof	compiler/backend/proofs/data_to_word_assign_memProofScript.sml	215	6657	190	5512	171602	
data_to_word_assign_miscProof	compiler/backend/proofs/data_to_word_assign_miscProofScript.sml	215	6510	190	5365	162021	
data_to_word_assign_thunkProof	compiler/backend/proofs/data_to_word_assign_thunkProofScript.sml	215	6499	190	5354	161197	
data_to_word_assign_wordProof	compiler/backend/proofs/data_to_word_assign_wordProofScript.sml	215	6552	190	5407	164559	
data_to_word_bignumProof	compiler/backend/proofs/data_to_word_bignumProofScript.sml	216	6542	191	5397	164279	
data_to_word_gcProof	compiler/backend/proofs/data_to_word_gcProofScript.sml	213	6350	188	5205	158879	
data_to_word_memoryProof	compiler/backend/proofs/data_to_word_memoryProofScript.sml	211	5864	186	4719	147507	
data_to_word_syntaxProof	compiler/backend/proofs/data_to_word_syntaxProofScript.sml	215	5976	190	4831	153333	
decodeProg[no_sig_docs]	compiler/bootstrap/translation/decodeProgScript.sml	112	2368	87	1223	44709	yes
determ	semantics/alt_semantics/proofs/determScript.sml	11	482	3	12	1307	
envRel	compiler/inference/proofs/envRelScript.sml	23	1479	8	573	12490	
evaluateProps	semantics/proofs/evaluatePropsScript.sml	12	858	0	0	0	
example_91	translator/other-examples/example_91Script.sml	3	43	3	43	1102	yes
example_balanced_bst	translator/other-examples/example_balanced_bstScript.sml	1	0	1	0	42	yes
example_copying_gc	translator/other-examples/example_copying_gcScript.sml	2	1	2	1	126	yes
example_fmapProg	translator/other-examples/example_fmapProgScript.sml	59	2192	34	1047	24915	yes
example_parser_gen	translator/other-examples/example_parser_genScript.sml	46	2081	21	936	21382	yes
example_primality_test	translator/other-examples/example_primality_testScript.sml	45	2089	20	944	21266	yes
example_qsort	translator/other-examples/example_qsortScript.sml	3	43	3	43	1105	yes
example_regexp_matcher	translator/other-examples/example_regexp_matcherScript.sml	33	1723	8	578	9305	yes
exceptionProg	translator/monadic/examples/exceptionProgScript.sml	43	2252	18	1107	22268	yes
exception_arity_testProg	translator/monadic/examples/exception_arity_testProgScript.sml	43	2252	18	1107	22272	yes
explorerProg[no_sig_docs]	compiler/bootstrap/translation/explorerProgScript.sml	62	1866	37	721	17292	yes
fibProg	translator/monadic/examples/fibProgScript.sml	89	3262	64	2117	50728	yes
flat_patternProof	compiler/backend/proofs/flat_patternProofScript.sml	24	1222	12	364	8693	
flat_ticksProof	compiler/backend/proofs/flat_ticksProofScript.sml	20	1064	8	206	5311	
flat_to_closProof	compiler/backend/proofs/flat_to_closProofScript.sml	25	1408	13	550	15366	
floyd_warshallProg	translator/monadic/examples/floyd_warshallProgScript.sml	43	2265	18	1120	22650	yes
fmap_cv	cv_translator/fmap_cvScript.sml	2	56	1	13	223	yes
from_bviProg[no_sig_docs]	compiler/bootstrap/translation/from_bviProgScript.sml	109	2281	84	1136	42748	yes
from_bvlProg[no_sig_docs]	compiler/bootstrap/translation/from_bvlProgScript.sml	32	1695	7	550	8757	yes
from_cakeProg[no_sig_docs]	compiler/bootstrap/translation/from_cakeProgScript.sml	109	2290	84	1145	42981	yes
from_closProg[no_sig_docs]	compiler/bootstrap/translation/from_closProgScript.sml	109	2283	84	1138	43034	yes
from_dataProg[no_sig_docs]	compiler/bootstrap/translation/from_dataProgScript.sml	110	2289	85	1144	42981	yes
from_flatProg[no_sig_docs]	compiler/bootstrap/translation/from_flatProgScript.sml	48	1803	23	658	13512	yes
from_labProg[no_sig_docs]	compiler/bootstrap/translation/from_labProgScript.sml	112	2300	87	1155	43412	yes
from_stackProg[no_sig_docs]	compiler/bootstrap/translation/from_stackProgScript.sml	70	1960	45	815	27830	yes
from_wordProg[no_sig_docs]	compiler/bootstrap/translation/from_wordProgScript.sml	135	2388	110	1243	50513	yes
funBigStepEquiv	semantics/alt_semantics/proofs/funBigStepEquivScript.sml	18	934	6	76	3208	
gramProps	semantics/proofs/gramPropsScript.sml	7	495	1	14	351	
holConsistency	candle/overloading/semantics/holConsistencyScript.sml	16	1538	11	995	32011	yes
holKernelProof	candle/overloading/monadic/holKernelProofScript.sml	17	1930	8	1423	34298	
holKernelProof@candle/standard/monadic/holKernelProofScript.sml	candle/standard/monadic/holKernelProofScript.sml	14	964	3	211	5413	
holSoundness	candle/overloading/semantics/holSoundnessScript.sml	10	1287	5	744	19072	
holSoundness@candle/standard/semantics/holSoundnessScript.sml	candle/standard/semantics/holSoundnessScript.sml	10	845	0	0	0	
inferComplete	compiler/inference/proofs/inferCompleteScript.sml	28	1643	13	737	21763	
inferProg[no_sig_docs]	compiler/bootstrap/translation/inferProgScript.sml	37	2170	12	1025	19055	yes
inferSound	compiler/inference/proofs/inferSoundScript.sml	27	1580	12	674	19151	
infer_cv[no_sig_docs]	compiler/inference/infer_cvScript.sml	24	1469	9	563	11905	yes
infer_eComplete	compiler/inference/proofs/infer_eCompleteScript.sml	24	1532	9	626	15779	
infer_eSound	compiler/inference/proofs/infer_eSoundScript.sml	24	1501	9	595	13836	
interp	semantics/alt_semantics/proofs/interpScript.sml	16	823	5	69	3075	
itree_semanticsEquiv	semantics/alt_semantics/proofs/itree_semanticsEquivScript.sml	30	1234	7	191	6727	
itree_semanticsProps	semantics/alt_semantics/proofs/itree_semanticsPropsScript.sml	18	1001	6	143	4838	
jrhSet	candle/set-theory/jrhSetScript.sml	1	60	1	60	769	yes
lab_filterProof	compiler/backend/proofs/lab_filterProofScript.sml	40	1353	15	208	7948	
lab_to_targetProof	compiler/backend/proofs/lab_to_targetProofScript.sml	43	1852	18	707	21221	
lexerProg[no_sig_docs]	compiler/bootstrap/translation/lexerProgScript.sml	33	1702	8	557	9083	yes
lexerTests	compiler/parsing/tests/lexerTestsScript.sml	7	493	2	15	694	yes
linear_scanProof	compiler/backend/reg_alloc/proofs/linear_scanProofScript.sml	13	816	5	346	13100	
littleTheoriesSyntaxNewSystem	candle/standard/syntax/little_theories/littleTheoriesSyntaxNewSystemScript.sml	10	1183	4	436	8475	yes
mipsProg[no_sig_docs]	compiler/bootstrap/translation/mipsProgScript.sml	36	1725	11	580	10371	yes
mips_configProof	compiler/backend/mips/proofs/mips_configProofScript.sml	287	12690	262	11545	365282	yes
mips_targetProof	compiler/encoders/mips/proofs/mips_targetProofScript.sml	12	534	6	70	2832	
ml_cyclicityCheckerProg	candle/overloading/ml_checker/ml_cyclicityCheckerProgScript.sml	102	4758	76	3576	86258	yes
ml_hol_init	candle/overloading/ml_kernel/ml_hol_initScript.sml	102	4758	76	3576	86010	yes
ml_hol_init@candle/standard/ml_kernel/ml_hol_initScript.sml	candle/standard/ml_kernel/ml_hol_initScript.sml	101	3794	73	2366	57120	yes
ml_module_demo	translator/ml_module_demoScript.sml	1	0	1	0	32	yes
ml_monadStore	translator/monadic/ml_monadStoreScript.sml	42	2098	17	953	17241	yes
ml_pmatch_demo	translator/ml_pmatch_demoScript.sml	34	1717	9	572	9439	yes
ml_translator_demo	translator/ml_translator_demoScript.sml	32	1691	7	546	8438	yes
ml_translator_test	translator/ml_translator_testScript.sml	32	1695	7	550	9623	yes
monadic_array_searchProg	translator/monadic/examples/monadic_array_searchProgScript.sml	43	2252	18	1107	22297	yes
monadic_doubleArgProg	translator/monadic/examples/monadic_doubleArgProgScript.sml	43	2253	18	1108	22257	yes
monadic_enc32	compiler/encoders/monadic_enc/monadic_enc32Script.sml	16	521	8	51	2237	yes
monadic_helloProg	translator/monadic/examples/monadic_helloProgScript.sml	89	3263	64	2118	50726	yes
monadic_ptr_eq	translator/monadic/examples/monadic_ptr_eqScript.sml	44	2265	19	1120	22512	yes
namespaceProps	semantics/proofs/namespacePropsScript.sml	6	584	0	0	0	
parserProg[no_sig_docs]	compiler/bootstrap/translation/parserProgScript.sml	34	1718	9	573	9581	yes
parserProof	compiler/parsing/proofs/parserProofScript.sml	24	760	7	243	7262	yes
pattern_exh_tests	compiler/backend/pattern_matching/pattern_exh_testsScript.sml	12	577	4	107	1727	yes
pegComplete	compiler/parsing/proofs/pegCompleteScript.sml	12	725	5	241	7096	
pegSound	compiler/parsing/proofs/pegSoundScript.sml	10	559	3	75	2625	
pegexec_cml_fo	compiler/parsing/pegexec_cml_foScript.sml	9	510	2	26	2481	yes
poly_array_sortProg	translator/monadic/examples/poly_array_sortProgScript.sml	43	2286	18	1141	23542	yes
ppKernel	candle/overloading/ml_kernel/ppKernelScript.sml	102	4757	76	3575	86084	yes
ppKernel@candle/standard/ml_kernel/ppKernelScript.sml	candle/standard/ml_kernel/ppKernelScript.sml	100	3615	72	2187	53638	yes
primSemEnv	semantics/proofs/primSemEnvScript.sml	22	939	0	0	0	
printingProg[no_sig_docs]	compiler/bootstrap/translation/printingProgScript.sml	41	1987	16	842	14901	yes
printingTest	compiler/printing/test/printingTestScript.sml	25	975	13	369	7848	yes
profiler_test	profiler/profiler_testScript.sml	1	0	1	0	24	yes
ref_stateProg	translator/monadic/examples/ref_stateProgScript.sml	43	2252	18	1107	22278	yes
reg_allocProg[no_sig_docs]	compiler/bootstrap/translation/reg_allocProgScript.sml	36	1847	11	702	15641	yes
reg_allocProof	compiler/backend/reg_alloc/proofs/reg_allocProofScript.sml	11	622	3	152	5547	
replProof	compiler/bootstrap/compilation/x64/proofs/replProofScript.sml	343	15458	315	14030	433840	
repl_init_types[no_sig_docs]	compiler/repl/repl_init_typesScript.sml	110	5250	84	4068	97361	yes
riscvProg[no_sig_docs]	compiler/bootstrap/translation/riscvProgScript.sml	36	1727	11	582	10338	yes
riscv_configProof	compiler/backend/riscv/proofs/riscv_configProofScript.sml	287	12688	262	11543	365271	yes
riscv_targetProof	compiler/encoders/riscv/proofs/riscv_targetProofScript.sml	12	531	6	67	2783	
runProg	translator/monadic/examples/runProgScript.sml	43	2252	18	1107	22319	yes
runtime_check_test	candle/standard/ml_kernel/runtime_check_testScript.sml	38	2003	10	575	10265	yes
scheme_compileCorrect	compiler/scheme/proofs/scheme_compileCorrectScript.sml	37	1468	12	323	8786	
scheme_compilerCompile	compiler/scheme/compilation/scheme_compilerCompileScript.sml	95	3273	70	2128	51901	yes
scheme_semanticsProps	compiler/scheme/proofs/scheme_semanticsPropsScript.sml	6	504	3	40	1520	
scheme_to_cakeProof	compiler/scheme/proofs/scheme_to_cakeProofScript.sml	36	1455	11	310	8236	
scheme_to_cake_env	compiler/scheme/proofs/scheme_to_cake_envScript.sml	35	1396	10	251	5753	
scheme_to_machine_code_correct	compiler/scheme/proofs/scheme_to_machine_code_correctScript.sml	292	12779	267	11634	369216	yes
semanticPrimitivesProps	semantics/proofs/semanticPrimitivesPropsScript.sml	10	742	0	0	0	
semanticsProps	semantics/proofs/semanticsPropsScript.sml	26	1169	1	24	356	
shift_lit_test[no_sig_docs]	compiler/backend/tests/shift_lit_testScript.sml	91	1151	80	665	35644	yes
simpleIO	semantics/ffi/simpleIOScript.sml	5	464	1	0	49	yes
smallStepProps	semantics/alt_semantics/proofs/smallStepPropsScript.sml	16	960	4	102	3177	
source_adjust_decsProof	compiler/backend/proofs/source_adjust_decsProofScript.sml	15	929	3	71	2429	
source_cv[no_sig_docs]	semantics/proofs/source_cvScript.sml	6	464	1	0	17	yes
source_dceProof	compiler/backend/proofs/source_dceProofScript.sml	16	1032	4	174	4898	
source_dce_test[no_sig_docs]	compiler/backend/tests/source_dce_testScript.sml	7	490	2	26	750	yes
source_eval_initProof	compiler/backend/proofs/source_eval_initProofScript.sml	26	1144	6	251	6262	
source_eval_oracleProof	compiler/backend/proofs/source_eval_oracleProofScript.sml	15	1033	3	175	4991	
source_eval_semProof	compiler/backend/proofs/source_eval_semProofScript.sml	23	970	3	77	2326	
source_letProof	compiler/backend/proofs/source_letProofScript.sml	17	942	5	84	2738	
source_lift_constsProof	compiler/backend/proofs/source_lift_constsProofScript.sml	18	1256	6	398	11206	
source_lift_consts_test[no_sig_docs]	compiler/backend/tests/source_lift_consts_testScript.sml	12	536	3	54	2247	yes
source_to_flatProof	compiler/backend/proofs/source_to_flatProofScript.sml	31	1669	19	811	22237	
source_to_sourceProof	compiler/backend/proofs/source_to_sourceProofScript.sml	23	1393	11	535	14547	
stack_allocProof	compiler/backend/proofs/stack_allocProofScript.sml	40	1311	32	841	36740	
stack_namesProof	compiler/backend/proofs/stack_namesProofScript.sml	18	665	10	195	6368	
stack_rawcallProof	compiler/backend/proofs/stack_rawcallProofScript.sml	35	762	27	292	19208	
stack_removeProof	compiler/backend/proofs/stack_removeProofScript.sml	37	1451	12	306	10907	
stack_to_labProof	compiler/backend/proofs/stack_to_labProofScript.sml	222	7370	197	6225	193284	
test_assumProg	translator/monadic/examples/test_assumProgScript.sml	43	2254	18	1109	22310	yes
test_precondProg	translator/monadic/examples/test_precondProgScript.sml	43	2252	18	1107	22360	yes
test_run	translator/monadic/examples/test_runScript.sml	43	2253	18	1108	22422	yes
to_data_cv[no_sig_docs]	cv_translator/to_data_cvScript.sml	113	2211	88	1066	44124	yes
typeSound	semantics/proofs/typeSoundScript.sml	25	1145	0	0	0	
typeSoundInvariants	semantics/proofs/typeSoundInvariantsScript.sml	11	610	0	0	0	
typeSysProps	semantics/proofs/typeSysPropsScript.sml	13	894	0	0	0	
type_dCanon	compiler/inference/proofs/type_dCanonScript.sml	23	1493	8	587	13382	
type_eDeterm	compiler/inference/proofs/type_eDetermScript.sml	26	1564	11	658	17763	
weakening	semantics/proofs/weakeningScript.sml	14	934	0	0	0	
wordConvsProof	compiler/backend/proofs/wordConvsProofScript.sml	25	769	17	299	12580	
wordShiftProps	semantics/proofs/wordShiftPropsScript.sml	11	493	1	7	96	yes
wordShiftTypeCheck[no_sig_docs]	compiler/inference/tests/wordShiftTypeCheckScript.sml	1	0	1	0	63	yes
word_allocProof	compiler/backend/proofs/word_allocProofScript.sml	23	1411	15	941	38052	
word_bignumProof	compiler/backend/proofs/word_bignumProofScript.sml	20	944	12	474	16466	
word_copyProof	compiler/backend/proofs/word_copyProofScript.sml	20	940	12	470	15346	
word_cseProof	compiler/backend/proofs/word_cseProofScript.sml	20	1002	12	532	18253	
word_cse_test[no_sig_docs]	compiler/backend/tests/word_cse_testScript.sml	11	489	6	25	1995	yes
word_depthProof	compiler/backend/proofs/word_depthProofScript.sml	20	877	12	407	14539	
word_elimProof	compiler/backend/proofs/word_elimProofScript.sml	20	919	12	449	15272	
word_gcFunctions	compiler/backend/proofs/word_gcFunctionsScript.sml	35	1120	27	650	27050	
word_instProof	compiler/backend/proofs/word_instProofScript.sml	22	1005	14	535	17510	
word_removeProof	compiler/backend/proofs/word_removeProofScript.sml	20	898	12	428	14038	
word_simpProof	compiler/backend/proofs/word_simpProofScript.sml	20	966	12	496	15659	
word_to_stackProof	compiler/backend/proofs/word_to_stackProofScript.sml	42	2073	17	928	31149	
word_to_wordProof	compiler/backend/proofs/word_to_wordProofScript.sml	40	2099	32	1629	56939	
word_unreachProof	compiler/backend/proofs/word_unreachProofScript.sml	14	516	7	52	3037	
word_unreach_test[no_sig_docs]	compiler/backend/tests/word_unreach_testScript.sml	11	480	6	16	1158	yes
x64BootstrapProof	compiler/bootstrap/compilation/x64/proofs/x64BootstrapProofScript.sml	366	16177	334	14651	450669	yes
x64Prog[no_sig_docs]	compiler/bootstrap/translation/x64ProgScript.sml	36	1740	11	595	10426	yes
x64_configProof	compiler/backend/x64/proofs/x64_configProofScript.sml	287	12705	262	11560	365863	
x64_eval_encode[no_sig_docs]	compiler/encoders/x64/x64_eval_encodeScript.sml	11	503	5	39	1699	yes
x64_targetProof	compiler/encoders/x64/proofs/x64_targetProofScript.sml	12	547	6	83	3310	
xcf	characteristic/xcfScript.sml	39	1972	14	827	15327	yes

=== Table 2: scripts.tsv ===
theory	path	thms	defs	lines	done	core_ancestors
ArrayProg	basis/ArrayProgScript.sml	0	0	356		Word8ArrayProg
ArrayProof	basis/ArrayProofScript.sml	42	0	1243		ArrayProg Word8ArrayProof cfStore evaluate ml_translator mlbasicsProg semanticPrimitives
AstProg	basis/AstProgScript.sml	3	4	81		SocketIOProg ast ml_translator
AstSexpProg	basis/AstSexpProgScript.sml	1	0	94		AstProg ast_sexp ml_translator
CharProg	basis/CharProgScript.sml	3	2	98		RatProg mlstring
CommandLineProg	basis/CommandLineProgScript.sml	0	0	71		HashtableProg ml_translator
CommandLineProof	basis/CommandLineProofScript.sml	17	4	360		CommandLineProg Word8ArrayProof cfLetAuto cfMain cfMonad clFFI ml_translator
DoubleFFI	basis/DoubleFFIScript.sml	2	13	143		DoubleProg cfFFIType cfHeapsBase
DoubleProg	basis/DoubleProgScript.sml	25	24	768		CommandLineProg
HashtableProg	basis/HashtableProgScript.sml	0	1	186		SetProg
HashtableProof	basis/HashtableProofScript.sml	42	10	1460		ArrayProg ArrayProof HashtableProg ListProg MapProg ml_translator mlbasicsProg mlmap
IntProg	basis/IntProgScript.sml	9	0	211		mlbasicsProg mlint
ListProg	basis/ListProgScript.sml	15	5	637		OptionProg ml_translator mllist std_prelude
ListProof	basis/ListProofScript.sml	1	0	43		ListProg ml_translator
MapProg	basis/MapProgScript.sml	11	1	313		ArrayProg ml_translator
MarshallingProg	basis/MarshallingProgScript.sml	6	0	120		DoubleProg Marshalling Word8ArrayProof ml_translator
Marshalling	basis/MarshallingScript.sml	6	4	103		
OptionProg	basis/OptionProgScript.sml	0	0	57		RuntimeProg mloption
PrettyPrinterProg	basis/PrettyPrinterProgScript.sml	1	5	127		IntProg mlprettyprinter
RatProg	basis/RatProgScript.sml	27	19	1023		IntProg PrettyPrinterProg ml_translator mlrat mlvector
RuntimeProg	basis/RuntimeProgScript.sml	0	3	72		cfDiv mloption
RuntimeProof	basis/RuntimeProofScript.sml	4	1	98		RuntimeProg cfLetAuto cfMain ml_translator mlstring runtimeFFI
SetProg	basis/SetProgScript.sml	3	0	167		MapProg ml_translator mlset
SexpProg	basis/SexpProgScript.sml	9	2	634		TextIOProg TextIOProof fsFFIProps ml_translator mlbasicsProg mlsexp std_prelude
SocketIOProg	basis/SocketIOProgScript.sml	0	2	341		SexpProg ml_translator
StringProg	basis/StringProgScript.sml	6	0	215		VectorProg ml_translator mlstring
TextIOProg	basis/TextIOProgScript.sml	0	10	678		CommandLineProg MarshallingProg ml_translator
TextIOProof	basis/TextIOProofScript.sml	368	42	8726		Marshalling MarshallingProg TextIOProg Word8ArrayProof Word8Prog cfLetAuto cfMain fsFFI fsFFIProps ml_monadBase ml_monad_translator ml_translator mlstring
UnsafeProg	basis/UnsafeProgScript.sml	0	2	120		basisProg
UnsafeProof	basis/UnsafeProofScript.sml	24	1	410		UnsafeProg ml_translator mlbasicsProg
VectorProg	basis/VectorProgScript.sml	9	0	222		ListProg ast ml_translator mlvector
Word64Prog	basis/Word64ProgScript.sml	1	1	69		CharProg
Word8ArrayProg	basis/Word8ArrayProgScript.sml	0	0	66		Word8Prog
Word8ArrayProof	basis/Word8ArrayProofScript.sml	22	1	422		Word8ArrayProg cfStore evaluate ml_translator semanticPrimitives
Word8Prog	basis/Word8ProgScript.sml	5	0	92		Word64Prog ml_translator
basisProg	basis/basisProgScript.sml	5	1	137		AstSexpProg CommandLineProof PrettyPrinterProg RuntimeProof TextIOProof std_prelude
basisProg_cv[no_sig_docs]	basis/basisProg_cvScript.sml	0	0	10		basisProg
basis_ffi	basis/basis_ffiScript.sml	39	12	1249		CommandLineProof RuntimeProof TextIOProg TextIOProof clFFI fsFFI fsFFIProps ml_translator runtimeFFI
clFFI	basis/clFFIScript.sml	5	6	102		cfHeapsBase mlstring
fsFFIProps	basis/fsFFIPropsScript.sml	157	19	1768		Marshalling cfHeapsBase fsFFI mlstring
fsFFI	basis/fsFFIScript.sml	9	28	483		Marshalling cfHeapsBase mlstring
mlbasicsProg	basis/mlbasicsProgScript.sml	2	6	147		StringProg ml_translator semanticPrimitives
ast_sexp	basis/pure/ast_sexpScript.sml	30	53	1348		ast mlint mllist mlsexp mlstring
basis_cv[no_sig_docs]	basis/pure/basis_cvScript.sml	16	2	186		mlsexp
mlint	basis/pure/mlintScript.sml	42	80	889		mlstring mlvector
mllist	basis/pure/mllistScript.sml	43	25	665	M1/M2	
mlmap	basis/pure/mlmapScript.sml	32	28	678		
mloption	basis/pure/mloptionScript.sml	0	6	40		
mlprettyprinter	basis/pure/mlprettyprinterScript.sml	4	33	253		mlint mlstring mlvector
mlrat	basis/pure/mlratScript.sml	21	6	360		mlint mlstring
mlset	basis/pure/mlsetScript.sml	0	18	92		
mlsexp	basis/pure/mlsexpScript.sml	25	25	712		mlstring
mlstring	basis/pure/mlstringScript.sml	118	54	1646	M1/M2	misc mllist
mlvector	basis/pure/mlvectorScript.sml	29	27	398		misc mllist
runtimeFFI	basis/runtimeFFIScript.sml	3	4	46		cfHeapsBase
ml_cyclicityCheckerProg	candle/overloading/ml_checker/ml_cyclicityCheckerProgScript.sml	1	2	283		ast basisProg cf cfHeapsBase cfStore evaluate holAxiomsSyntax holKernel holKernelProof ml_hol_kernelProg ml_hol_kernel_funsProg ml_monadBase ml_monad_translator ml_pmatch ml_prog ml_translator semanticPrimitives
candle_kernelProg	candle/overloading/ml_kernel/candle_kernelProgScript.sml	5	1	67		ml_hol_kernel_funsProg
ml_hol_init	candle/overloading/ml_kernel/ml_hol_initScript.sml	1	0	35		cfStore evaluate holKernelProof ml_hol_kernelProg ml_hol_kernel_funsProg ml_monad_translatorBase
ml_hol_kernelProg	candle/overloading/ml_kernel/ml_hol_kernelProgScript.sml	5	0	62		holKernel holKernelPmatch ml_hol_kernel_funsProg ml_pmatch
ml_hol_kernel_funsProg	candle/overloading/ml_kernel/ml_hol_kernel_funsProgScript.sml	17	19	730		ast basisProg cf cfHeapsBase cfStore evaluate holAxiomsSyntax holKernel holKernelPmatch holKernelProof ml_monadBase ml_monad_translator ml_pmatch ml_prog ml_translator semanticPrimitives
ppKernel	candle/overloading/ml_kernel/ppKernelScript.sml	0	0	109		ml_hol_kernelProg ml_monad_translator
holKernelPmatch	candle/overloading/monadic/holKernelPmatchScript.sml	26	0	353		holKernel ml_monadBase
holKernelProof	candle/overloading/monadic/holKernelProofScript.sml	195	9	4394		holKernel holSyntax holSyntaxExtra holSyntaxLib ml_monadBase mllist mlstring
holKernel	candle/overloading/monadic/holKernelScript.sml	6	84	1370		holSyntaxCyclicity holSyntaxExtra ml_monadBase mllist mlstring
holBool	candle/overloading/semantics/holBoolScript.sml	21	11	1312		holBoolSyntax holSemantics holSemanticsExtra holSyntax holSyntaxExtra holSyntaxLib setSpec
holConsistency	candle/overloading/semantics/holConsistencyScript.sml	9	2	225		holAxiomsSyntax holBool holBoolSyntax holExtension holModelConservativity holSemantics holSemanticsExtra holSoundness holSyntax holSyntaxExtra holSyntaxLib setSpec
holExtension	candle/overloading/semantics/holExtensionScript.sml	70	10	1226		holAxiomsSyntax holBool holSemantics holSemanticsExtra holSoundness holSyntax holSyntaxExtra holSyntaxLib mlstring setSpec
holModelConservativity	candle/overloading/semantics/holModelConservativityScript.sml	137	7	9711		holAxiomsSyntax holBool holExtension holSemantics holSemanticsExtra holSoundness holSyntax holSyntaxExtra holSyntaxLib mlstring setSpec
holSemanticsExtra	candle/overloading/semantics/holSemanticsExtraScript.sml	50	1	907		holSemantics holSyntax holSyntaxExtra holSyntaxLib setSpec
holSemantics	candle/overloading/semantics/holSemanticsScript.sml	56	31	1252		holSyntax holSyntaxExtra setSpec
holSoundness	candle/overloading/semantics/holSoundnessScript.sml	11	0	725		holSemantics holSemanticsExtra holSyntax holSyntaxExtra holSyntaxLib setSpec
holAxiomsSyntax	candle/overloading/syntax/holAxiomsSyntaxScript.sml	4	3	151		holBoolSyntax holSyntax holSyntaxExtra holSyntaxLib
holBoolSyntax	candle/overloading/syntax/holBoolSyntaxScript.sml	10	19	314		holSyntax holSyntaxExtra holSyntaxLib
holSyntaxCyclicity	candle/overloading/syntax/holSyntaxCyclicityScript.sml	391	41	8795		holSyntax holSyntaxExtra holSyntaxLib holSyntaxRenamingTyvar mlstring
holSyntaxExtra	candle/overloading/syntax/holSyntaxExtraScript.sml	612	53	15150		holSyntax holSyntaxLib mlstring
holSyntaxRenaming	candle/overloading/syntax/holSyntaxRenamingScript.sml	32	2	383		holSyntaxLib mlstring
holSyntaxRenamingTyvar	candle/overloading/syntax/holSyntaxRenamingTyvarScript.sml	145	7	2596		holSyntax holSyntaxExtra holSyntaxLib holSyntaxRenaming mlstring
holSyntax	candle/overloading/syntax/holSyntaxScript.sml	15	62	1038		holSyntaxLib mlstring
ast_extras	candle/prover/ast_extrasScript.sml	4	5	157		ast semanticPrimitivesProps
candle_basis_evaluate	candle/prover/candle_basis_evaluateScript.sml	9	4	407		ast_extras candle_kernelProg@candle/prover/candle_kernelProgScript.sml candle_prover_evaluate candle_prover_inv evaluate evaluateProps misc namespaceProps perms semanticPrimitives semanticPrimitivesProps
candle_kernelProg@candle/prover/candle_kernelProgScript.sml	candle/prover/candle_kernelProgScript.sml	7	0	165		compute compute_eval compute_pmatch compute_syntax ml_hol_kernel_funsProg print_thm runtime_check
candle_kernel_funs	candle/prover/candle_kernel_funsScript.sml	21	0	2200		ast_extras candle_kernelProg@candle/prover/candle_kernelProgScript.sml candle_kernel_perms candle_kernel_vals candle_prover_inv computeProof evaluate evaluateProps holKernelProof misc ml_hol_kernel_funsProg namespaceProps perms semanticPrimitives semanticPrimitivesProps
candle_kernel_perms	candle/prover/candle_kernel_permsScript.sml	217	0	1673		ast_extras candle_kernelProg@candle/prover/candle_kernelProgScript.sml candle_kernel_vals candle_prover_inv evaluate evaluateProps misc ml_hol_kernel_funsProg namespaceProps perms semanticPrimitives semanticPrimitivesProps
candle_kernel_vals	candle/prover/candle_kernel_valsScript.sml	103	16	1322		ast_extras candle_kernelProg@candle/prover/candle_kernelProgScript.sml evaluate evaluateProps holKernelProof ml_hol_kernel_funsProg ml_translator namespaceProps perms semanticPrimitives semanticPrimitivesProps
candle_prover_evaluate	candle/prover/candle_prover_evaluateScript.sml	9	0	1304		ast_extras candle_kernelProg@candle/prover/candle_kernelProgScript.sml candle_kernel_funs candle_kernel_vals candle_prover_inv evaluate evaluateProps misc ml_hol_kernel_funsProg namespaceProps perms semanticPrimitives semanticPrimitivesProps
candle_prover_inv	candle/prover/candle_prover_invScript.sml	70	6	870		ast_extras candle_kernelProg@candle/prover/candle_kernelProgScript.sml candle_kernel_vals evaluate evaluateProps holKernelProof misc ml_hol_kernel_funsProg namespaceProps perms semanticPrimitives semanticPrimitivesProps
candle_prover_semantics	candle/prover/candle_prover_semanticsScript.sml	18	2	580		ast ast_extras basisProg candle_basis_evaluate candle_kernelProg@candle/prover/candle_kernelProgScript.sml candle_kernel_funs candle_kernel_vals candle_prover_evaluate candle_prover_inv evaluate evaluateProps holKernelProof misc ml_hol_kernel_funsProg ml_prog namespaceProps perms semanticPrimitives semanticPrimitivesProps semantics
computeProof	candle/prover/compute/computeProofScript.sml	14	0	474		compute compute_eval compute_evalProof compute_execProof compute_syntax compute_syntaxProof holKernel holKernelProof holSyntax holSyntaxExtra ml_monadBase
compute	candle/prover/compute/computeScript.sml	1	11	281		compute_eval compute_exec compute_syntax holKernel holKernelProof holSyntax holSyntaxExtra ml_monadBase
compute_evalProof	candle/prover/compute/compute_evalProofScript.sml	40	1	1772		compute_eval compute_syntax compute_syntaxProof holKernel holKernelProof holSyntax holSyntaxExtra holSyntaxLib ml_monadBase
compute_eval	candle/prover/compute/compute_evalScript.sml	10	23	505		compute_syntax holKernel holKernelProof holSyntax holSyntaxExtra holSyntaxLib ml_monadBase
compute_execProof	candle/prover/compute/compute_execProofScript.sml	20	3	449		compute_eval compute_evalProof compute_exec compute_syntax holKernel holKernelProof holSyntax holSyntaxExtra holSyntaxLib ml_monadBase mlvector
compute_exec	candle/prover/compute/compute_execScript.sml	0	22	225		compute_eval compute_syntax holKernel holKernelProof holSyntax holSyntaxExtra holSyntaxLib ml_monadBase mlvector
compute_pmatch	candle/prover/compute/compute_pmatchScript.sml	6	0	113		compute compute_eval compute_syntax
compute_syntaxProof	candle/prover/compute/compute_syntaxProofScript.sml	139	5	2235		compute_syntax holKernel holKernelProof holSyntax holSyntaxExtra holSyntaxLib
compute_syntax	candle/prover/compute/compute_syntaxScript.sml	1	10	222		holKernel holKernelProof holSyntax holSyntaxExtra holSyntaxLib
perms	candle/prover/permsScript.sml	25	5	1103		ast_extras evaluate evaluateProps ml_prog namespaceProps semanticPrimitives semanticPrimitivesProps
jrhSet	candle/set-theory/jrhSetScript.sml	60	22	769		
setModel	candle/set-theory/setModelScript.sml	4	2	250		setSpec
setSpec	candle/set-theory/setSpecScript.sml	42	30	558	M1/M2	
ml_hol_init@candle/standard/ml_kernel/ml_hol_initScript.sml	candle/standard/ml_kernel/ml_hol_initScript.sml	1	0	34		cfStore evaluate holKernelProof@candle/standard/monadic/holKernelProofScript.sml ml_hol_kernelProg@candle/standard/ml_kernel/ml_hol_kernelProgScript.sml ml_hol_kernel_funsProg@candle/standard/ml_kernel/ml_hol_kernel_funsProgScript.sml ml_monad_translatorBase
ml_hol_kernelProg@candle/standard/ml_kernel/ml_hol_kernelProgScript.sml	candle/standard/ml_kernel/ml_hol_kernelProgScript.sml	5	0	61		holKernel@candle/standard/monadic/holKernelScript.sml holKernelPmatch@candle/standard/monadic/holKernelPmatchScript.sml ml_hol_kernel_funsProg@candle/standard/ml_kernel/ml_hol_kernel_funsProgScript.sml ml_pmatch
ml_hol_kernel_funsProg@candle/standard/ml_kernel/ml_hol_kernel_funsProgScript.sml	candle/standard/ml_kernel/ml_hol_kernel_funsProgScript.sml	11	16	552		ast basisProg cf cfHeapsBase cfStore evaluate holAxiomsSyntax@candle/standard/syntax/holAxiomsSyntaxScript.sml holKernel@candle/standard/monadic/holKernelScript.sml holKernelPmatch@candle/standard/monadic/holKernelPmatchScript.sml ml_monadBase ml_monad_oracle ml_monad_translator ml_pmatch ml_prog ml_translator runtime_check semanticPrimitives
ppKernel@candle/standard/ml_kernel/ppKernelScript.sml	candle/standard/ml_kernel/ppKernelScript.sml	0	0	109		ml_hol_kernelProg@candle/standard/ml_kernel/ml_hol_kernelProgScript.sml ml_monad_translator
print_thm	candle/standard/ml_kernel/print_thmScript.sml	7	12	223		holKernel@candle/standard/monadic/holKernelScript.sml mlint mlsexp mlstring
runtime_check	candle/standard/ml_kernel/runtime_checkScript.sml	1	0	15		holKernel@candle/standard/monadic/holKernelScript.sml ml_translator mlstring
runtime_check_test	candle/standard/ml_kernel/runtime_check_testScript.sml	0	1	24		holKernel@candle/standard/monadic/holKernelScript.sml ml_translator runtime_check
holKernelPmatch@candle/standard/monadic/holKernelPmatchScript.sml	candle/standard/monadic/holKernelPmatchScript.sml	26	0	364		holKernel@candle/standard/monadic/holKernelScript.sml ml_monadBase
holKernelProof@candle/standard/monadic/holKernelProofScript.sml	candle/standard/monadic/holKernelProofScript.sml	178	8	3557		holKernel@candle/standard/monadic/holKernelScript.sml holSyntax@candle/standard/syntax/holSyntaxScript.sml holSyntaxExtra@candle/standard/syntax/holSyntaxExtraScript.sml holSyntaxLib ml_monadBase mllist mlstring
holKernel@candle/standard/monadic/holKernelScript.sml	candle/standard/monadic/holKernelScript.sml	6	82	1284		holSyntaxExtra@candle/standard/syntax/holSyntaxExtraScript.sml ml_monadBase mllist mlstring
holAxioms	candle/standard/semantics/holAxiomsScript.sml	6	2	713		holAxiomsSyntax@candle/standard/syntax/holAxiomsSyntaxScript.sml holBool@candle/standard/semantics/holBoolScript.sml holBoolSyntax@candle/standard/syntax/holBoolSyntaxScript.sml holExtension@candle/standard/semantics/holExtensionScript.sml holSemantics@candle/standard/semantics/holSemanticsScript.sml holSemanticsExtra@candle/standard/semantics/holSemanticsExtraScript.sml holSyntax@candle/standard/syntax/holSyntaxScript.sml holSyntaxExtra@candle/standard/syntax/holSyntaxExtraScript.sml holSyntaxLib setSpec
holBool@candle/standard/semantics/holBoolScript.sml	candle/standard/semantics/holBoolScript.sml	10	10	778		holBoolSyntax@candle/standard/syntax/holBoolSyntaxScript.sml holSemantics@candle/standard/semantics/holSemanticsScript.sml holSemanticsExtra@candle/standard/semantics/holSemanticsExtraScript.sml holSyntax@candle/standard/syntax/holSyntaxScript.sml holSyntaxExtra@candle/standard/syntax/holSyntaxExtraScript.sml holSyntaxLib setSpec
holConsistency@candle/standard/semantics/holConsistencyScript.sml	candle/standard/semantics/holConsistencyScript.sml	10	3	254		holAxioms holAxiomsSyntax@candle/standard/syntax/holAxiomsSyntaxScript.sml holBool@candle/standard/semantics/holBoolScript.sml holBoolSyntax@candle/standard/syntax/holBoolSyntaxScript.sml holExtension@candle/standard/semantics/holExtensionScript.sml holSemantics@candle/standard/semantics/holSemanticsScript.sml holSemanticsExtra@candle/standard/semantics/holSemanticsExtraScript.sml holSoundness@candle/standard/semantics/holSoundnessScript.sml holSyntax@candle/standard/syntax/holSyntaxScript.sml holSyntaxExtra@candle/standard/syntax/holSyntaxExtraScript.sml holSyntaxLib setSpec
holExtension@candle/standard/semantics/holExtensionScript.sml	candle/standard/semantics/holExtensionScript.sml	7	1	883		holSemantics@candle/standard/semantics/holSemanticsScript.sml holSemanticsExtra@candle/standard/semantics/holSemanticsExtraScript.sml holSoundness@candle/standard/semantics/holSoundnessScript.sml holSyntax@candle/standard/syntax/holSyntaxScript.sml holSyntaxExtra@candle/standard/syntax/holSyntaxExtraScript.sml holSyntaxLib mlstring setSpec
holLightConsistency	candle/standard/semantics/holLightConsistencyScript.sml	58	6	1978		holAxioms holAxiomsSyntax@candle/standard/syntax/holAxiomsSyntaxScript.sml holBool@candle/standard/semantics/holBoolScript.sml holBoolSyntax@candle/standard/syntax/holBoolSyntaxScript.sml holConsistency@candle/standard/semantics/holConsistencyScript.sml holExtension@candle/standard/semantics/holExtensionScript.sml holSemantics@candle/standard/semantics/holSemanticsScript.sml holSemanticsExtra@candle/standard/semantics/holSemanticsExtraScript.sml holSoundness@candle/standard/semantics/holSoundnessScript.sml holSyntax@candle/standard/syntax/holSyntaxScript.sml holSyntaxExtra@candle/standard/syntax/holSyntaxExtraScript.sml holSyntaxLib setModel setSpec
holSemanticsExtra@candle/standard/semantics/holSemanticsExtraScript.sml	candle/standard/semantics/holSemanticsExtraScript.sml	45	1	902	M1/M2	holSemantics@candle/standard/semantics/holSemanticsScript.sml holSyntax@candle/standard/syntax/holSyntaxScript.sml holSyntaxExtra@candle/standard/syntax/holSyntaxExtraScript.sml holSyntaxLib setSpec
holSemantics@candle/standard/semantics/holSemanticsScript.sml	candle/standard/semantics/holSemanticsScript.sml	0	15	247	M1/M2	holSyntax@candle/standard/syntax/holSyntaxScript.sml holSyntaxExtra@candle/standard/syntax/holSyntaxExtraScript.sml setSpec
holSoundness@candle/standard/semantics/holSoundnessScript.sml	candle/standard/semantics/holSoundnessScript.sml	11	0	328	M1/M2	holSemantics@candle/standard/semantics/holSemanticsScript.sml holSemanticsExtra@candle/standard/semantics/holSemanticsExtraScript.sml holSyntax@candle/standard/syntax/holSyntaxScript.sml holSyntaxExtra@candle/standard/syntax/holSyntaxExtraScript.sml holSyntaxLib setSpec
holAxiomsSyntax@candle/standard/syntax/holAxiomsSyntaxScript.sml	candle/standard/syntax/holAxiomsSyntaxScript.sml	4	3	151		holBoolSyntax@candle/standard/syntax/holBoolSyntaxScript.sml holSyntax@candle/standard/syntax/holSyntaxScript.sml holSyntaxExtra@candle/standard/syntax/holSyntaxExtraScript.sml holSyntaxLib
holBoolSyntax@candle/standard/syntax/holBoolSyntaxScript.sml	candle/standard/syntax/holBoolSyntaxScript.sml	6	18	250		holSyntax@candle/standard/syntax/holSyntaxScript.sml holSyntaxExtra@candle/standard/syntax/holSyntaxExtraScript.sml holSyntaxLib
holConservative	candle/standard/syntax/holConservativeScript.sml	23	3	623		holSyntax@candle/standard/syntax/holSyntaxScript.sml holSyntaxExtra@candle/standard/syntax/holSyntaxExtraScript.sml holSyntaxLib
holSyntaxExtra@candle/standard/syntax/holSyntaxExtraScript.sml	candle/standard/syntax/holSyntaxExtraScript.sml	237	22	4148	M1/M2	holSyntax@candle/standard/syntax/holSyntaxScript.sml holSyntaxLib mlstring
holSyntax@candle/standard/syntax/holSyntaxScript.sml	candle/standard/syntax/holSyntaxScript.sml	9	36	689	M1/M2	holSyntaxLib mlstring
littleTheoriesSyntaxNewSystem	candle/standard/syntax/little_theories/littleTheoriesSyntaxNewSystemScript.sml	85	3	1357		holSyntax@candle/standard/syntax/holSyntaxScript.sml holSyntaxExtra@candle/standard/syntax/holSyntaxExtraScript.sml holSyntaxLib littleTheoriesSyntax littleTheoriesSyntaxOldSystem mlstring
littleTheoriesSyntaxOldSystem	candle/standard/syntax/little_theories/littleTheoriesSyntaxOldSystemScript.sml	312	20	5709		holConservative holSyntax@candle/standard/syntax/holSyntaxScript.sml holSyntaxExtra@candle/standard/syntax/holSyntaxExtraScript.sml holSyntaxLib littleTheoriesSyntax mlstring
littleTheoriesSyntax	candle/standard/syntax/little_theories/littleTheoriesSyntaxScript.sml	16	39	786		holSyntax@candle/standard/syntax/holSyntaxScript.sml holSyntaxExtra@candle/standard/syntax/holSyntaxExtraScript.sml holSyntaxLib mlstring
holSyntaxLib	candle/syntax-lib/holSyntaxLibScript.sml	37	11	365	M1/M2	mlstring
cfApp	characteristic/cfAppScript.sml	38	7	735		cfHeaps cfHeapsBase cfNormalise cfStore evaluate evaluateProps semanticPrimitives
cfDiv	characteristic/cfDivScript.sml	91	23	4884		cf cfApp cfHeaps cfHeapsBase cfNormalise cfStore evaluate ml_translator semanticPrimitives std_prelude
cfFFIType	characteristic/cfFFITypeScript.sml	16	9	327		mlstring
cfHeapsBase	characteristic/cfHeapsBaseScript.sml	103	33	1065		cfFFIType semanticPrimitives
cfHeaps	characteristic/cfHeapsScript.sml	15	2	231		cfHeapsBase
cfLetAuto	characteristic/cfLetAutoScript.sml	72	4	700		cfHeapsBase cfStore ml_translator
cfMain	characteristic/cfMainScript.sml	14	1	318		cf cfHeaps evaluate evaluateProps evaluate_dec ml_prog ml_translator semanticPrimitives
cfNormalise	characteristic/cfNormaliseScript.sml	11	19	522		cfHeaps cfStore evaluate ml_translator semanticPrimitives
cf	characteristic/cfScript.sml	85	93	3826		cfApp cfHeaps cfHeapsBase cfNormalise cfStore evaluate ffi fpSem ml_translator semanticPrimitives
cfStore	characteristic/cfStoreScript.sml	15	6	219		cfHeaps ml_translator semanticPrimitives
cfTactics	characteristic/cfTacticsScript.sml	18	0	159		cf cfApp cfHeaps cfHeapsBase cfNormalise cfStore ml_translator
cf_examples	characteristic/examples/cf_examplesScript.sml	20	2	469		basisProg ml_translator
cf_tutorial	characteristic/examples/cf_tutorialScript.sml	2	0	279		basisProg ml_translator
xcf	characteristic/xcfScript.sml	3	1	32		cf
San	compiler/backend/San/SanScript.sml	6	20	343		asmProps ffi riscv_target targetSem
ag32_config	compiler/backend/ag32/ag32_configScript.sml	1	2	43		ag32_target backend
ag32_memory	compiler/backend/ag32/ag32_memoryScript.sml	63	100	3722		Marshalling ag32 ag32_target asmProps asmSem lab_to_target mlstring
export_ag32	compiler/backend/ag32/export_ag32Script.sml	0	1	17		export
ag32_basis_ffiProof	compiler/backend/ag32/proofs/ag32_basis_ffiProofScript.sml	83	10	7955		ag32_ffi_codeProof ag32_machine_config ag32_memory ag32_memoryProof basis_ffi
ag32_configProof	compiler/backend/ag32/proofs/ag32_configProofScript.sml	9	1	146		ag32_config ag32_targetProof backendProof lab_to_targetProof
ag32_ffi_codeProof	compiler/backend/ag32/proofs/ag32_ffi_codeProofScript.sml	51	6	4091		ag32_ffi_returnSpec ag32_memory ag32_prog ag32_targetProof
ag32_ffi_returnSpec	compiler/backend/ag32/proofs/ag32_ffi_returnSpecScript.sml	1	0	37		ag32 ag32_memory ag32_prog ag32_targetProof
ag32_machine_config	compiler/backend/ag32/proofs/ag32_machine_configScript.sml	2	8	151		ag32_configProof ag32_memory
ag32_memoryProof	compiler/backend/ag32/proofs/ag32_memoryProofScript.sml	24	1	1322		ag32_machine_config ag32_memory backendProof data_to_word_memoryProof
ag32_prog	compiler/backend/ag32/proofs/ag32_progScript.sml	23	13	511		ag32 ag32_memory
arm7_config	compiler/backend/arm7/arm7_configScript.sml	1	2	61		arm7_target backend
export_arm7	compiler/backend/arm7/export_arm7Script.sml	0	5	185		export
arm7_configProof	compiler/backend/arm7/proofs/arm7_configProofScript.sml	4	1	99		arm7_config arm7_targetProof backendProof lab_to_targetProof
arm8_config	compiler/backend/arm8/arm8_configScript.sml	1	2	62		arm8_target backend
export_arm8	compiler/backend/arm8/export_arm8Script.sml	0	6	256		export
arm8_configProof	compiler/backend/arm8/proofs/arm8_configProofScript.sml	4	1	94		arm8_config arm8_targetProof backendProof lab_to_targetProof
arm8_asl_configProof	compiler/backend/arm8_asl/arm8_asl_configProofScript.sml	3	1	51		arm8_asl_targetProof arm8_configProof backendProof
backend	compiler/backend/backendScript.sml	15	34	686		bvi_to_data bvl_to_bvi clos_to_bvl data_to_word flat_to_clos lab_to_target presLang primTypes source_eval_init source_to_flat source_to_source stack_to_lab word_to_stack word_to_word
backend_common	compiler/backend/backend_commonScript.sml	10	35	280		asm mlstring
backend_passes	compiler/backend/backend_passesScript.sml	20	18	532		backend
bvi	compiler/backend/bviScript.sml	0	0	64		closLang
bvi_inline	compiler/backend/bvi_inlineScript.sml	5	8	185		bvi
bvi_let	compiler/backend/bvi_letScript.sml	4	6	197		bvi
bvi_tailrec	compiler/backend/bvi_tailrecScript.sml	28	39	845		bvi
bvi_tmc	compiler/backend/bvi_tmcScript.sml	33	31	886		backend_common bvi
bvi_to_data	compiler/backend/bvi_to_dataScript.sml	10	7	342		bvi dataLang data_live data_simp data_space
bvl	compiler/backend/bvlScript.sml	0	2	51		closLang
bvl_const	compiler/backend/bvl_constScript.sml	12	12	399		bvl
bvl_handle	compiler/backend/bvl_handleScript.sml	8	17	355		bvl_const db_vars
bvl_inline	compiler/backend/bvl_inlineScript.sml	14	20	442		bvl_handle
bvl_jump	compiler/backend/bvl_jumpScript.sml	0	2	35		bvl
bvl_to_bvi	compiler/backend/bvl_to_bviScript.sml	16	30	562		backend_common bvi_inline bvi_let bvi_tailrec bvi_tmc bvl bvl_inline
closLang	compiler/backend/closLangScript.sml	0	4	231		ast backend_common fpSem
clos_annotate	compiler/backend/clos_annotateScript.sml	15	13	453		closLang db_vars
clos_call	compiler/backend/clos_callScript.sml	15	12	465		closLang db_vars
clos_fvs	compiler/backend/clos_fvsScript.sml	3	4	125		closLang
clos_interp	compiler/backend/clos_interpScript.sml	3	17	285		closLang
clos_known	compiler/backend/clos_knownScript.sml	12	29	922		clos_fvs clos_letop clos_op clos_ticks db_vars
clos_letop	compiler/backend/clos_letopScript.sml	2	5	122		closLang
clos_mti	compiler/backend/clos_mtiScript.sml	11	6	281		closLang
clos_number	compiler/backend/clos_numberScript.sml	1	3	90		closLang
clos_op	compiler/backend/clos_opScript.sml	10	29	400		closLang
clos_ticks	compiler/backend/clos_ticksScript.sml	2	3	101		closLang
clos_to_bvl	compiler/backend/clos_to_bvlScript.sml	23	45	926		bvl_jump closLang clos_annotate clos_call clos_known clos_mti clos_number
backend_ag32	compiler/backend/cv_compute/backend_ag32Script.sml	0	0	12		ag32_target
backend_arm7	compiler/backend/cv_compute/backend_arm7Script.sml	0	0	12		arm7_target
backend_arm8	compiler/backend/cv_compute/backend_arm8Script.sml	0	0	12		arm8_target
backend_asm	compiler/backend/cv_compute/backend_asmScript.sml	13	20	421		backend backend_enc_dec backend_passes lab_to_target ml_prog
backend_mips	compiler/backend/cv_compute/backend_mipsScript.sml	0	0	12		mips_target
backend_riscv	compiler/backend/cv_compute/backend_riscvScript.sml	0	0	12		riscv_target
backend_x64	compiler/backend/cv_compute/backend_x64Script.sml	0	0	12		x64_target
dataLang	compiler/backend/dataLangScript.sml	0	3	91		closLang misc
data_live	compiler/backend/data_liveScript.sml	1	2	157		dataLang
data_simp	compiler/backend/data_simpScript.sml	0	2	40		dataLang
data_space	compiler/backend/data_spaceScript.sml	1	6	141		dataLang
data_to_word	compiler/backend/data_to_wordScript.sml	47	175	3664		asm dataLang wordLang word_bignum word_depth word_to_word
db_vars	compiler/backend/db_varsScript.sml	14	8	154		
displayLang	compiler/backend/displayLangScript.sml	0	3	74		backend_common jsonLang mlsexp
export	compiler/backend/exportScript.sml	2	17	206		mlint mlstring mlvector
flatLang	compiler/backend/flatLangScript.sml	4	5	154		ast backend_common
flat_pattern	compiler/backend/flat_patternScript.sml	4	20	318		flatLang pattern_comp
flat_ticks	compiler/backend/flat_ticksScript.sml	1	2	50		flatLang
flat_to_clos	compiler/backend/flat_to_closScript.sml	9	28	534		clos_interp flatLang
copying_gc	compiler/backend/gc/copying_gcScript.sml	23	5	695		gc_shared
gc_combined	compiler/backend/gc/gc_combinedScript.sml	0	2	40		copying_gc data_to_word gen_gc_partial
gc_shared	compiler/backend/gc/gc_sharedScript.sml	53	29	801		
gen_gc	compiler/backend/gc/gen_gcScript.sml	61	8	2047		gc_shared
gen_gc_partial	compiler/backend/gc/gen_gc_partialScript.sml	110	26	3300		gc_shared gen_gc
jsonLang	compiler/backend/jsonLangScript.sml	0	6	74		mlint mlstring
labLang	compiler/backend/labLangScript.sml	0	3	64		asm backend_common
lab_filter	compiler/backend/lab_filterScript.sml	1	2	26		labLang
lab_to_target	compiler/backend/lab_to_targetScript.sml	2	39	479		ffi lab_filter
export_mips	compiler/backend/mips/export_mipsScript.sml	0	5	209		export
mips_config	compiler/backend/mips/mips_configScript.sml	1	2	64		backend mips_target
mips_configProof	compiler/backend/mips/proofs/mips_configProofScript.sml	4	1	84		backendProof lab_to_targetProof mips_config mips_targetProof
pattern_common	compiler/backend/pattern_matching/pattern_commonScript.sml	0	0	38		
pattern_comp	compiler/backend/pattern_matching/pattern_compScript.sml	21	16	457		pattern_exh pattern_semantics semanticPrimitives
pattern_exh	compiler/backend/pattern_matching/pattern_exhScript.sml	52	31	963		pattern_semantics
pattern_exh_tests	compiler/backend/pattern_matching/pattern_exh_testsScript.sml	55	0	562		pattern_exh
pattern_semantics	compiler/backend/pattern_matching/pattern_semanticsScript.sml	0	7	164		ast pattern_common semanticPrimitives
presLang	compiler/backend/presLangScript.sml	7	92	1597		ast bvi bvl closLang clos_to_bvl dataLang displayLang flatLang labLang mlint mloption stackLang wordLang
backendProof	compiler/backend/proofs/backendProofScript.sml	181	21	5312		backend backendProps backend_common backend_passes bvi_inlineProof bvi_to_dataProof bvl_to_bviProof clos_to_bvlProof dataProps data_to_wordProof data_to_word_syntaxProof flat_to_closProof lab_to_targetProof primSemEnv semanticsProps source_eval_initProof source_eval_semProof source_to_flatProof source_to_sourceProof stack_to_labProof wordSem word_to_stack word_to_stackProof
backend_itreeProof	compiler/backend/proofs/backend_itreeProofScript.sml	14	4	647		alt_semantics backendProof itree_semantics itree_semanticsEquiv itree_semanticsProps lab_to_targetProof primSemEnv semanticsProps targetProps target_itreeEquiv target_itreeProps
bvi_inlineProof	compiler/backend/proofs/bvi_inlineProofScript.sml	71	9	2087		backendProps bviProps bviSem bvi_inline
bvi_letProof	compiler/backend/proofs/bvi_letProofScript.sml	18	2	432		bviProps bviSem bvi_let
bvi_tailrecProof	compiler/backend/proofs/bvi_tailrecProofScript.sml	86	9	2813		bviProps bviSem bvi_tailrec
bvi_tmcProof	compiler/backend/proofs/bvi_tmcProofScript.sml	196	23	6974		backend_common bviProps bviSem bvi_tmc bvlSem
bvi_to_dataProof	compiler/backend/proofs/bvi_to_dataProofScript.sml	60	5	3362		bviProps bviSem bvi_to_data dataProps dataSem data_liveProof data_simpProof data_spaceProof
bvl_constProof	compiler/backend/proofs/bvl_constProofScript.sml	25	2	463		bvlProps bvlSem bvl_const
bvl_handleProof	compiler/backend/proofs/bvl_handleProofScript.sml	57	3	898		bvlProps bvlSem bvl_constProof bvl_handle
bvl_inlineProof	compiler/backend/proofs/bvl_inlineProofScript.sml	40	13	2240		backendProps bvlProps bvlSem bvl_handleProof bvl_inline
bvl_jumpProof	compiler/backend/proofs/bvl_jumpProofScript.sml	3	0	61		bvlProps bvlSem bvl_jump
bvl_to_bviProof	compiler/backend/proofs/bvl_to_bviProofScript.sml	132	9	5826		backendProps bviProps bviSem bvi_inlineProof bvi_letProof bvi_tailrecProof bvi_tmcProof bvlProps bvlSem bvl_handleProof bvl_inlineProof bvl_to_bvi
clos_annotateProof	compiler/backend/proofs/clos_annotateProofScript.sml	69	3	1714		backendProps closProps closSem clos_annotate db_vars
clos_callProof	compiler/backend/proofs/clos_callProofScript.sml	146	22	4939		backendProps closProps closSem clos_call db_vars
clos_constantProof	compiler/backend/proofs/clos_constantProofScript.sml	15	13	380		closSem clos_to_bvl
clos_fvsProof	compiler/backend/proofs/clos_fvsProofScript.sml	36	3	796		backendProps closLang closProps closSem clos_fvs
clos_interpProof	compiler/backend/proofs/clos_interpProofScript.sml	35	6	1553		backendProps closLang closProps closSem clos_interp
clos_knownProof	compiler/backend/proofs/clos_knownProofScript.sml	187	38	5858		backendProps closLang closProps closSem clos_fvsProof clos_known clos_knownProps clos_letopProof clos_opProof clos_ticksProof db_vars semanticPrimitivesProps
clos_knownProps	compiler/backend/proofs/clos_knownPropsScript.sml	20	2	178		clos_known
clos_letopProof	compiler/backend/proofs/clos_letopProofScript.sml	39	4	915		closProps closSem clos_letop
clos_mtiProof	compiler/backend/proofs/clos_mtiProofScript.sml	68	8	1680		backendProps closProps closSem clos_mti
clos_numberProof	compiler/backend/proofs/clos_numberProofScript.sml	47	1	1378		backendProps closProps closSem clos_number
clos_opProof	compiler/backend/proofs/clos_opProofScript.sml	70	0	1318		closLang closProps closSem clos_op
clos_ticksProof	compiler/backend/proofs/clos_ticksProofScript.sml	46	5	1117		backendProps closProps closSem clos_ticks
clos_to_bvlProof	compiler/backend/proofs/clos_to_bvlProofScript.sml	312	28	9476		backendProps bvlProps bvlSem closProps closSem clos_to_bvl
data_liveProof	compiler/backend/proofs/data_liveProofScript.sml	15	1	1051		dataProps dataSem data_live
data_simpProof	compiler/backend/proofs/data_simpProofScript.sml	6	0	65		dataProps dataSem data_simp
data_spaceProof	compiler/backend/proofs/data_spaceProofScript.sml	9	0	598		dataProps dataSem data_space
data_to_wordProof	compiler/backend/proofs/data_to_wordProofScript.sml	27	2	2119		backend dataProps dataSem data_to_word data_to_word_assign_blockProof data_to_word_assign_commonProof data_to_word_assign_globProof data_to_word_assign_intProof data_to_word_assign_memProof data_to_word_assign_miscProof data_to_word_assign_thunkProof data_to_word_assign_wordProof data_to_word_bignumProof data_to_word_gcProof data_to_word_memoryProof semanticsProps wordConvs wordConvsProof wordLang wordProps wordSem word_bignum word_bignumProof word_to_wordProof
data_to_word_assign_blockProof	compiler/backend/proofs/data_to_word_assign_blockProofScript.sml	90	2	6187		backendProps backend_common dataProps dataSem data_to_word data_to_word_assign_commonProof data_to_word_gcProof data_to_word_memoryProof gc_shared semanticsProps wordConvs wordLang wordProps wordSem word_bignum word_bignumProof word_gcFunctions word_simpProof
data_to_word_assign_commonProof	compiler/backend/proofs/data_to_word_assign_commonProofScript.sml	142	2	2045		backendProps backend_common dataProps dataSem data_to_word data_to_word_gcProof data_to_word_memoryProof gc_shared semanticsProps wordConvs wordLang wordProps wordSem word_bignum word_bignumProof word_gcFunctions word_simpProof
data_to_word_assign_globProof	compiler/backend/proofs/data_to_word_assign_globProofScript.sml	8	0	276		backendProps backend_common dataProps dataSem data_to_word data_to_word_assign_commonProof data_to_word_gcProof data_to_word_memoryProof gc_shared semanticsProps wordConvs wordLang wordProps wordSem word_bignum word_bignumProof word_gcFunctions word_simpProof
data_to_word_assign_intProof	compiler/backend/proofs/data_to_word_assign_intProofScript.sml	49	0	3137		backendProps backend_common dataProps dataSem data_to_word data_to_word_assign_commonProof data_to_word_bignumProof data_to_word_gcProof data_to_word_memoryProof gc_shared semanticsProps wordConvs wordLang wordProps wordSem word_bignum word_bignumProof word_gcFunctions word_simpProof
data_to_word_assign_memProof	compiler/backend/proofs/data_to_word_assign_memProofScript.sml	165	7	10678		backendProps backend_common dataProps dataSem data_to_word data_to_word_assign_commonProof data_to_word_gcProof data_to_word_memoryProof gc_shared semanticsProps wordConvs wordLang wordProps wordSem word_bignum word_bignumProof word_gcFunctions word_simpProof
data_to_word_assign_miscProof	compiler/backend/proofs/data_to_word_assign_miscProofScript.sml	18	1	1097		backendProps backend_common dataProps dataSem data_to_word data_to_word_assign_commonProof data_to_word_gcProof data_to_word_memoryProof gc_shared semanticsProps wordConvs wordLang wordProps wordSem word_bignum word_bignumProof word_gcFunctions word_simpProof
data_to_word_assign_thunkProof	compiler/backend/proofs/data_to_word_assign_thunkProofScript.sml	7	0	273		backendProps backend_common dataProps dataSem data_to_word data_to_word_assign_commonProof data_to_word_gcProof data_to_word_memoryProof gc_shared semanticsProps wordConvs wordLang wordProps wordSem word_bignum word_bignumProof word_gcFunctions word_simpProof
data_to_word_assign_wordProof	compiler/backend/proofs/data_to_word_assign_wordProofScript.sml	60	0	3635		backendProps backend_common dataProps dataSem data_to_word data_to_word_assign_commonProof data_to_word_gcProof data_to_word_memoryProof gc_shared semanticsProps wordConvs wordLang wordProps wordSem word_bignum word_bignumProof word_gcFunctions word_simpProof
data_to_word_bignumProof	compiler/backend/proofs/data_to_word_bignumProofScript.sml	38	4	2466		backend_common dataProps dataSem data_to_word data_to_word_assign_commonProof data_to_word_gcProof data_to_word_memoryProof gc_shared mllist semanticsProps wordLang wordProps wordSem word_bignum word_bignumProof word_depthProof word_gcFunctions
data_to_word_gcProof	compiler/backend/proofs/data_to_word_gcProofScript.sml	409	27	9027		backendProps copying_gc dataProps dataSem data_to_word data_to_word_memoryProof gc_shared gen_gc gen_gc_partial mllist semanticsProps wordLang wordProps wordSem word_bignumProof word_gcFunctions
data_to_word_memoryProof	compiler/backend/proofs/data_to_word_memoryProofScript.sml	778	133	22559		copying_gc dataProps dataSem data_to_word gc_combined gc_shared labSem wordSem word_gcFunctions
data_to_word_syntaxProof	compiler/backend/proofs/data_to_word_syntaxProofScript.sml	58	1	1077		backend dataProps data_to_word wordConvs wordConvsProof word_bignum word_to_wordProof
flat_patternProof	compiler/backend/proofs/flat_patternProofScript.sml	125	7	2454		backendProps backend_common flatLang flatProps flatSem flat_pattern misc mlstring pattern_semantics semanticPrimitives semanticPrimitivesProps
flat_ticksProof	compiler/backend/proofs/flat_ticksProofScript.sml	43	4	962		backendProps flatLang flatProps flatSem flat_ticks misc semanticPrimitivesProps
flat_to_closProof	compiler/backend/proofs/flat_to_closProofScript.sml	129	6	3420		ast backendProps backend_common closProps closSem clos_interpProof flatLang flatProps flatSem flat_to_clos misc semanticPrimitives semanticPrimitivesProps
lab_filterProof	compiler/backend/proofs/lab_filterProofScript.sml	22	3	1159		labProps labSem lab_filter
lab_to_targetProof	compiler/backend/proofs/lab_to_targetProofScript.sml	402	63	11351		asm asmProps asmSem backendProps ffi labProps labSem lab_filterProof lab_to_target targetProps targetSem wordSem
source_adjust_decsProof	compiler/backend/proofs/source_adjust_decsProofScript.sml	14	5	792		evalSem evalSemProps evaluateProps semanticPrimitives
source_dceProof	compiler/backend/proofs/source_dceProofScript.sml	116	8	2879		ast evalSem evalSemProps evaluateProps namespace semanticPrimitives semanticPrimitivesProps source_dce
source_eval_initProof	compiler/backend/proofs/source_eval_initProofScript.sml	160	13	2974		ast evalSem evalSemProps mlstring namespace namespaceProps semanticPrimitives semanticPrimitivesProps source_adjust_decsProof source_eval_init source_eval_semProof
source_eval_oracleProof	compiler/backend/proofs/source_eval_oracleProofScript.sml	118	28	3354		evalSem evalSemProps evaluateProps namespaceProps semanticPrimitives semanticPrimitivesProps
source_eval_semProof	compiler/backend/proofs/source_eval_semProofScript.sml	20	10	689		evalSem evalSemProps evaluate semanticPrimitives semantics
source_letProof	compiler/backend/proofs/source_letProofScript.sml	9	0	200		ast evalSem evalSemProps semanticPrimitives semanticPrimitivesProps source_adjust_decsProof source_let
source_lift_constsProof	compiler/backend/proofs/source_lift_constsProofScript.sml	320	29	7833		ast evalSem evalSemProps evaluateProps mlstring namespaceProps semanticPrimitives semanticPrimitivesProps source_adjust_decsProof source_lift_consts
source_to_flatProof	compiler/backend/proofs/source_to_flatProofScript.sml	221	47	6941		backendProps backend_common evalSem evalSemProps flatLang flatProps flatSem flat_patternProof flat_ticksProof misc namespaceProps semanticPrimitives semanticPrimitivesProps source_eval_oracleProof source_to_flat
source_to_sourceProof	compiler/backend/proofs/source_to_sourceProofScript.sml	8	0	129		evalSem evalSemProps source_adjust_decsProof source_dceProof source_letProof source_lift_constsProof source_to_source
stack_allocProof	compiler/backend/proofs/stack_allocProofScript.sml	119	11	6451		stackLang stackProps stackSem stack_alloc wordSem word_gcFunctions
stack_namesProof	compiler/backend/proofs/stack_namesProofScript.sml	39	2	681		stackProps stackSem stack_names wordSem
stack_rawcallProof	compiler/backend/proofs/stack_rawcallProofScript.sml	23	2	982		stackLang stackProps stackSem stack_rawcall wordSem
stack_removeProof	compiler/backend/proofs/stack_removeProofScript.sml	125	23	4510		semanticsProps stackLang stackProps stackSem stack_remove wordSem
stack_to_labProof	compiler/backend/proofs/stack_to_labProofScript.sml	171	17	5288		data_to_word_gcProof labProps labSem semanticsProps stackProps stackSem stack_alloc stack_allocProof stack_namesProof stack_rawcallProof stack_removeProof stack_to_lab wordProps wordSem word_to_stackProof
wordConvsProof	compiler/backend/proofs/wordConvsProofScript.sml	201	0	3112		wordConvs wordLang word_alloc word_copy word_cse word_inst word_remove word_simp word_to_word word_unreach
word_allocProof	compiler/backend/proofs/word_allocProofScript.sml	229	11	11587		backend_common linear_scan linear_scanProof mllist reg_alloc reg_allocProof wordConvs wordLang wordProps wordSem word_alloc
word_bignumProof	compiler/backend/proofs/word_bignumProofScript.sml	77	24	2345		ast backend_common mllist wordLang wordProps wordSem word_bignum
word_copyProof	compiler/backend/proofs/word_copyProofScript.sml	75	3	1405		wordProps wordSem word_copy
word_cseProof	compiler/backend/proofs/word_cseProofScript.sml	137	4	4055		wordConvs wordLang wordProps wordSem word_cse
word_depthProof	compiler/backend/proofs/word_depthProofScript.sml	12	0	889		backendProps wordProps wordSem word_depth
word_elimProof	compiler/backend/proofs/word_elimProofScript.sml	54	12	1667		mllist wordConvs wordLang wordProps wordSem word_elim
word_gcFunctions	compiler/backend/proofs/word_gcFunctionsScript.sml	32	31	799		data_to_word gc_shared wordSem word_simpProof
word_instProof	compiler/backend/proofs/word_instProofScript.sml	32	2	1263		wordConvs wordLang wordProps wordSem word_inst word_simpProof
word_removeProof	compiler/backend/proofs/word_removeProofScript.sml	32	1	437		wordProps wordSem word_remove
word_simpProof	compiler/backend/proofs/word_simpProofScript.sml	94	4	1544		mllist wordProps wordSem word_simp
word_to_stackProof	compiler/backend/proofs/word_to_stackProofScript.sml	382	23	12760		backend_common mllist semanticsProps stackLang stackProps stackSem wordProps wordSem word_to_stack
word_to_wordProof	compiler/backend/proofs/word_to_wordProofScript.sml	27	2	2487		wordConvs wordConvsProof wordProps wordSem word_allocProof word_copyProof word_cseProof word_elimProof word_instProof word_removeProof word_simpProof word_to_word word_unreachProof
word_unreachProof	compiler/backend/proofs/word_unreachProofScript.sml	19	1	377		wordSem word_unreach
linear_scan	compiler/backend/reg_alloc/linear_scanScript.sml	6	68	1328		reg_alloc
parmove	compiler/backend/reg_alloc/parmoveScript.sml	57	14	1332		misc
linear_scanProof	compiler/backend/reg_alloc/proofs/linear_scanProofScript.sml	188	15	6225		linear_scan ml_monadBase reg_alloc reg_allocProof
reg_allocProof	compiler/backend/reg_alloc/proofs/reg_allocProofScript.sml	119	12	3482		ml_monadBase mllist reg_alloc
reg_alloc	compiler/backend/reg_alloc/reg_allocScript.sml	6	88	1493		ml_monadBase mllist
export_riscv	compiler/backend/riscv/export_riscvScript.sml	0	5	216		export
riscv_configProof	compiler/backend/riscv/proofs/riscv_configProofScript.sml	4	1	84		backendProof lab_to_targetProof riscv_config riscv_targetProof
riscv_config	compiler/backend/riscv/riscv_configScript.sml	1	2	74		backend riscv_target
backendProps	compiler/backend/semantics/backendPropsScript.sml	53	18	584		backend_common misc semanticPrimitives
bviProps	compiler/backend/semantics/bviPropsScript.sml	82	6	1106		backendProps bviSem
bviSem	compiler/backend/semantics/bviSemScript.sml	7	12	452		bvi bvlSem
bvlProps	compiler/backend/semantics/bvlPropsScript.sml	65	7	896		backend_common bvl bvlSem
bvlSem	compiler/backend/semantics/bvlSemScript.sml	10	24	885		bvl closSem clos_to_bvl
closProps	compiler/backend/semantics/closPropsScript.sml	196	35	3976		backendProps closLang closSem
closSem	compiler/backend/semantics/closSemScript.sml	16	31	1068		backendProps closLang flatLang semanticPrimitivesProps
dataProps	compiler/backend/semantics/dataPropsScript.sml	160	9	3523		backendProps dataLang dataSem semanticsProps
dataSem	compiler/backend/semantics/dataSemScript.sml	16	74	1821		bvlSem compiler dataLang data_live data_simp data_space data_to_word semantics
data_monad	compiler/backend/semantics/data_monadScript.sml	10	16	332		dataSem
evalSemProps	compiler/backend/semantics/evalSemPropsScript.sml	45	0	839		evalSem evaluateProps semanticPrimitives
evalSem	compiler/backend/semantics/evalSemScript.sml	12	22	798		ast evaluate ffi namespace semanticPrimitives
flatProps	compiler/backend/semantics/flatPropsScript.sml	84	16	1708		evaluateProps flatLang flatSem semanticPrimitivesProps
flatSem	compiler/backend/semantics/flatSemScript.sml	10	40	1191		backendProps evaluate flatLang fpSem semanticPrimitivesProps
labProps	compiler/backend/semantics/labPropsScript.sml	92	18	1336		ffi labSem lab_to_target semanticsProps wordSem
labSem	compiler/backend/semantics/labSemScript.sml	2	37	647		labLang targetSem wordSem
stackProps	compiler/backend/semantics/stackPropsScript.sml	56	24	1232		backendProps stackSem stack_names
stackSem	compiler/backend/semantics/stackSemScript.sml	13	51	1165		stackLang wordSem
targetProps	compiler/backend/semantics/targetPropsScript.sml	44	13	1338		asmProps asmSem ffi targetSem
targetSem	compiler/backend/semantics/targetSemScript.sml	0	19	521		asmProps evaluateProps lab_to_target wordSem
target_itreeEquiv	compiler/backend/semantics/target_itreeEquivScript.sml	37	2	1148		evaluateProps ffi itree_semanticsProps targetSem target_itreeProps target_itreeSem
target_itreeProps	compiler/backend/semantics/target_itreePropsScript.sml	20	1	497		itree_semantics itree_semanticsProps targetSem target_itreeSem
target_itreeSem	compiler/backend/semantics/target_itreeSemScript.sml	0	3	124		targetSem
wordConvs	compiler/backend/semantics/wordConvsScript.sml	23	23	642		reg_alloc wordLang
wordProps	compiler/backend/semantics/wordPropsScript.sml	253	21	7666		asm backendProps mllist wordConvs wordLang wordSem
wordSem	compiler/backend/semantics/wordSemScript.sml	18	82	1519		asm backend_common ffi fpSem misc mllist wordLang
backend_enc_dec	compiler/backend/serialiser/backend_enc_decScript.sml	12	16	526		backend num_list_enc_dec num_tree_enc_dec
num_list_enc_dec	compiler/backend/serialiser/num_list_enc_decScript.sml	40	53	878		mlstring namespace
num_tree_enc_dec	compiler/backend/serialiser/num_tree_enc_decScript.sml	29	25	393		num_list_enc_dec
source_dce	compiler/backend/source_dceScript.sml	1	29	382		ast
source_eval_init	compiler/backend/source_eval_initScript.sml	0	11	170		ast mlstring
source_let	compiler/backend/source_letScript.sml	4	5	109		ast
source_lift_consts	compiler/backend/source_lift_constsScript.sml	6	29	562		ast misc mlstring source_dce
source_to_flat	compiler/backend/source_to_flatScript.sml	7	39	600		ast flat_pattern flat_ticks
source_to_source	compiler/backend/source_to_sourceScript.sml	0	2	24		source_dce source_let source_lift_consts
stackLang	compiler/backend/stackLangScript.sml	2	3	100		asm backend_common
stack_alloc	compiler/backend/stack_allocScript.sml	2	30	723		data_to_word
stack_names	compiler/backend/stack_namesScript.sml	1	6	119		stackLang
stack_rawcall	compiler/backend/stack_rawcallScript.sml	4	6	112		data_to_word stackLang
stack_remove	compiler/backend/stack_removeScript.sml	1	27	354		stackLang
stack_to_lab	compiler/backend/stack_to_labScript.sml	1	8	165		bvl_to_bvi labLang stack_alloc stack_names stack_rawcall stack_remove
bvi_tailrec_test[no_sig_docs]	compiler/backend/tests/bvi_tailrec_testScript.sml	6	0	86		bvi_tailrec
clos_op_test[no_sig_docs]	compiler/backend/tests/clos_op_testScript.sml	1	0	20		clos_op
shift_lit_test[no_sig_docs]	compiler/backend/tests/shift_lit_testScript.sml	2	1	114		backend
source_dce_test[no_sig_docs]	compiler/backend/tests/source_dce_testScript.sml	25	0	368		source_dce
source_lift_consts_test[no_sig_docs]	compiler/backend/tests/source_lift_consts_testScript.sml	47	0	1303		evaluate source_lift_consts
word_cse_test[no_sig_docs]	compiler/backend/tests/word_cse_testScript.sml	10	1	273		word_cse
word_unreach_test[no_sig_docs]	compiler/backend/tests/word_unreach_testScript.sml	1	0	17		word_unreach
wordLang	compiler/backend/wordLangScript.sml	2	13	306		stackLang
word_alloc	compiler/backend/word_allocScript.sml	4	68	1886		asm linear_scan mllist reg_alloc wordLang
word_bignum	compiler/backend/word_bignumScript.sml	2	18	577		wordLang
word_copy	compiler/backend/word_copyScript.sml	0	14	397		reg_alloc wordLang
word_cse	compiler/backend/word_cseScript.sml	0	43	654		wordLang
word_depth	compiler/backend/word_depthScript.sml	0	5	106		wordLang
word_elim	compiler/backend/word_elimScript.sml	0	5	61		wordLang
word_inst	compiler/backend/word_instScript.sml	7	14	588		wordLang word_simp
word_remove	compiler/backend/word_removeScript.sml	1	1	57		wordLang
word_simp	compiler/backend/word_simpScript.sml	7	32	571		asm wordLang
word_to_stack	compiler/backend/word_to_stackScript.sml	0	45	641		parmove wordLang
word_to_word	compiler/backend/word_to_wordScript.sml	2	5	139		word_alloc word_copy word_cse word_inst word_remove word_simp word_unreach
word_unreach	compiler/backend/word_unreachScript.sml	0	5	73		wordLang
export_x64	compiler/backend/x64/export_x64Script.sml	0	6	292		export
x64_configProof	compiler/backend/x64/proofs/x64_configProofScript.sml	5	1	90		backendProof lab_to_targetProof x64_config x64_targetProof
x64_config	compiler/backend/x64/x64_configScript.sml	1	2	70		backend x64_target
ag32Bootstrap	compiler/bootstrap/compilation/ag32/ag32BootstrapScript.sml	1	0	12		
ag32BootstrapProof	compiler/bootstrap/compilation/ag32/proofs/ag32BootstrapProofScript.sml	21	1	590		ag32Bootstrap ag32_basis_ffiProof ag32_configProof ag32_ffi_codeProof ag32_machine_config ag32_memoryProof backendProof compiler_replProof repl_decs_allowed semanticsProps
arm8Bootstrap	compiler/bootstrap/compilation/arm8/arm8BootstrapScript.sml	1	1	37		
arm8BootstrapProof	compiler/bootstrap/compilation/arm8/proofs/arm8BootstrapProofScript.sml	24	2	374		arm8Bootstrap arm8ReplProof arm8_asl_configProof arm8_configProof backendProof candle_prover_semantics compiler_replProof holLightConsistency mlstring semanticsProps
arm8ReplProof	compiler/bootstrap/compilation/arm8/proofs/arm8ReplProofScript.sml	10	3	247		arm8_configProof backendProof candle_prover_inv compiler_replProof evaluate ml_translator repl_check_and_tweak repl_init repl_types semanticPrimitives semanticsProps
replProof	compiler/bootstrap/compilation/x64/proofs/replProofScript.sml	3	0	148		backendProof compiler_replProof evaluate ml_translator repl_check_and_tweak repl_init repl_types semanticPrimitives semanticsProps x64_configProof
x64BootstrapProof	compiler/bootstrap/compilation/x64/proofs/x64BootstrapProofScript.sml	28	4	437		backendProof candle_prover_semantics compiler_replProof holLightConsistency mlstring replProof semanticsProps x64Bootstrap x64_configProof
x64Bootstrap	compiler/bootstrap/compilation/x64/x64BootstrapScript.sml	1	1	41		
ag32Prog[no_sig_docs]	compiler/bootstrap/translation/ag32ProgScript.sml	7	0	167		ag32 ag32_target evaluate hol_baseProg ml_translator
arm7Prog[no_sig_docs]	compiler/bootstrap/translation/arm7ProgScript.sml	9	0	554		arm7_target evaluate ml_translator
arm8Prog[no_sig_docs]	compiler/bootstrap/translation/arm8ProgScript.sml	12	1	564		arm8_target evaluate ml_translator
basis_defProg[no_sig_docs]	compiler/bootstrap/translation/basis_defProgScript.sml	0	0	18		ml_translator
compiler_ag32Prog[no_sig_docs]	compiler/bootstrap/translation/compiler_ag32ProgScript.sml	3	0	164		basis_ffi
compiler_arm8Prog[no_sig_docs]	compiler/bootstrap/translation/compiler_arm8ProgScript.sml	6	0	122		basis_ffi
compiler_commonProg[no_sig_docs]	compiler/bootstrap/translation/compiler_commonProgScript.sml	1	1	110		basis_ffi compiler compiler_common export ml_translator
compiler_mainProg[no_sig_docs]	compiler/bootstrap/translation/compiler_mainProgScript.sml	9	10	425		basis_ffi compiler compiler_common export ml_translator
compiler_x64Prog[no_sig_docs]	compiler/bootstrap/translation/compiler_x64ProgScript.sml	6	0	124		basis_ffi
decProg	compiler/bootstrap/translation/decProgScript.sml	4	0	43		ast ast_extras ml_pmatch ml_translator semanticPrimitives
decodeProg[no_sig_docs]	compiler/bootstrap/translation/decodeProgScript.sml	9	0	299		backend_enc_dec ml_translator num_list_enc_dec num_tree_enc_dec
explorerProg[no_sig_docs]	compiler/bootstrap/translation/explorerProgScript.sml	3	0	116		decProg displayLang jsonLang presLang
from_bviProg[no_sig_docs]	compiler/bootstrap/translation/from_bviProgScript.sml	3	0	135		backend ml_translator
from_bvlProg[no_sig_docs]	compiler/bootstrap/translation/from_bvlProgScript.sml	9	0	387		ml_translator
from_cakeProg[no_sig_docs]	compiler/bootstrap/translation/from_cakeProgScript.sml	12	1	368		backend ml_translator source_eval_init source_lift_consts source_to_flat source_to_source
from_closProg[no_sig_docs]	compiler/bootstrap/translation/from_closProgScript.sml	5	0	421		backend ml_translator
from_dataProg[no_sig_docs]	compiler/bootstrap/translation/from_dataProgScript.sml	5	0	220		backend data_to_word ml_translator std_prelude
from_flatProg[no_sig_docs]	compiler/bootstrap/translation/from_flatProgScript.sml	5	0	163		clos_annotate clos_call clos_known clos_mti clos_number flat_to_clos ml_translator
from_labProg[no_sig_docs]	compiler/bootstrap/translation/from_labProgScript.sml	6	1	217		asm backend evaluate lab_filter lab_to_target ml_translator monadic_enc monadic_enc64 std_prelude
from_stackProg[no_sig_docs]	compiler/bootstrap/translation/from_stackProgScript.sml	1	0	140		evaluate ml_translator stack_alloc stack_names stack_remove stack_to_lab std_prelude
from_wordProg[no_sig_docs]	compiler/bootstrap/translation/from_wordProgScript.sml	13	0	513		backend backend_passes compiler_common export ml_translator std_prelude word_alloc word_inst word_simp word_to_stack
hol_baseProg	compiler/bootstrap/translation/hol_baseProgScript.sml	8	0	290		misc ml_translator repl_init_envProg
inferProg[no_sig_docs]	compiler/bootstrap/translation/inferProgScript.sml	36	2	748		infer inferProps ml_monadBase ml_translator semanticPrimitives
lexerProg[no_sig_docs]	compiler/bootstrap/translation/lexerProgScript.sml	1	0	78		lexer_fun lexer_impl ml_translator
mipsProg[no_sig_docs]	compiler/bootstrap/translation/mipsProgScript.sml	3	0	455		evaluate mips_target ml_translator
parserProg[no_sig_docs]	compiler/bootstrap/translation/parserProgScript.sml	13	1	274		cmlPEG cmlParse ml_translator semanticPrimitives
printingProg[no_sig_docs]	compiler/bootstrap/translation/printingProgScript.sml	3	0	132		infer misc ml_translator printTweaks std_prelude
compiler_replProof	compiler/bootstrap/translation/proofs/compiler_replProofScript.sml	35	2	1603		evalSem evalSemProps evaluate ml_translator repl_check_and_tweak repl_init repl_inputRepresentation repl_types semanticPrimitives semanticsProps source_eval_oracleProof
reg_allocProg[no_sig_docs]	compiler/bootstrap/translation/reg_allocProgScript.sml	3	1	396		linear_scan ml_translator reg_alloc reg_allocProof
riscvProg[no_sig_docs]	compiler/bootstrap/translation/riscvProgScript.sml	6	0	460		evaluate ml_translator riscv_target
x64Prog[no_sig_docs]	compiler/bootstrap/translation/x64ProgScript.sml	19	0	607		evaluate ml_translator x64_target
compiler	compiler/compilerScript.sml	0	11	314		ast_sexp backend_passes basisProg cmlParse compiler_common infer mlint mlsexp
compiler_common	compiler/compiler_commonScript.sml	0	30	352		ag32_config arm7_config arm8_config backend export_ag32 export_arm7 export_arm8 export_mips export_riscv export_x64 lexer_impl mips_config mlstring riscv_config x64_config
dafny_compilerCompile	compiler/dafny/compilation/dafny_compilerCompileScript.sml	1	0	13		dafny_compilerProg
dafny_ast	compiler/dafny/dafny_astScript.sml	0	2	131		mlstring
dafny_compiler	compiler/dafny/dafny_compilerScript.sml	0	5	49		ast_sexp dafny_freshen dafny_remove_assert dafny_to_cakeml mlsexp result_monad sexp_to_dafny
dafny_freshen	compiler/dafny/dafny_freshenScript.sml	0	11	208		dafny_ast mlint mlstring
dafny_misc	compiler/dafny/dafny_miscScript.sml	2	0	21		
dafny_remove_assert	compiler/dafny/dafny_remove_assertScript.sml	0	3	32		dafny_ast
dafny_to_cakeml	compiler/dafny/dafny_to_cakemlScript.sml	0	44	535		ast dafny_ast mlint result_monad
dafny_compilerProof	compiler/dafny/proofs/dafny_compilerProofScript.sml	34	9	578		dafny_compiler dafny_evaluateProps dafny_freshen dafny_freshenProof dafny_remove_assert dafny_remove_assertProof dafny_semanticPrimitives dafny_to_cakeml dafny_to_cakemlProof dafny_vcg dafny_vcgProof evaluate mlstring namespace primTypes semanticPrimitives
dafny_freshenProof	compiler/dafny/proofs/dafny_freshenProofScript.sml	92	12	2143		dafnyProps dafny_ast dafny_evaluate dafny_evaluateProps dafny_freshen dafny_misc dafny_semanticPrimitives mlint mlstring
dafny_remove_assertProof	compiler/dafny/proofs/dafny_remove_assertProofScript.sml	15	1	322		dafny_evaluate dafny_remove_assert dafny_semanticPrimitives
dafny_to_cakemlProof	compiler/dafny/proofs/dafny_to_cakemlProofScript.sml	188	32	4933		ast dafnyProps dafny_ast dafny_evaluate dafny_evaluateProps dafny_freshenProof dafny_misc dafny_semanticPrimitives dafny_to_cakeml evaluate evaluateProps ffi mlint mlstring namespace namespaceProps result_monad semanticPrimitives
result_monad	compiler/dafny/result_monadScript.sml	4	5	105		mlstring
dafnyProps	compiler/dafny/semantics/dafnyPropsScript.sml	29	0	222		dafny_semanticPrimitives
dafny_eval_rel	compiler/dafny/semantics/dafny_eval_relScript.sml	29	10	489		dafnyProps dafny_ast dafny_evaluate dafny_evaluateProps dafny_semanticPrimitives
dafny_evaluateProps	compiler/dafny/semantics/dafny_evaluatePropsScript.sml	25	0	636		dafnyProps dafny_evaluate dafny_misc dafny_semanticPrimitives
dafny_evaluate	compiler/dafny/semantics/dafny_evaluateScript.sml	13	10	452		dafnyProps dafny_semanticPrimitives
dafny_semanticPrimitives	compiler/dafny/semantics/dafny_semanticPrimitivesScript.sml	0	45	451		dafny_ast mlstring
sexp_to_dafny	compiler/dafny/sexp_to_dafnyScript.sml	0	32	594		dafny_ast mlint mlsexp result_monad
dafny_astProg	compiler/dafny/translation/dafny_astProgScript.sml	0	0	13		basisProg dafny_ast
dafny_compilerProg	compiler/dafny/translation/dafny_compilerProgScript.sml	0	1	43		dafny_compiler dafny_remove_assertProg
dafny_freshenProg	compiler/dafny/translation/dafny_freshenProgScript.sml	0	0	24		dafny_freshen dafny_to_cakemlProg
dafny_remove_assertProg	compiler/dafny/translation/dafny_remove_assertProgScript.sml	0	0	15		dafny_freshenProg dafny_remove_assert
dafny_to_cakemlProg	compiler/dafny/translation/dafny_to_cakemlProgScript.sml	0	0	70		dafny_to_cakeml namespace sexp_to_dafnyProg
result_monadProg	compiler/dafny/translation/result_monadProgScript.sml	0	0	18		dafny_astProg result_monad
sexp_to_dafnyProg	compiler/dafny/translation/sexp_to_dafnyProgScript.sml	0	0	54		result_monadProg sexp_to_dafny
dafny_vcgProof	compiler/dafny/vcg/dafny_vcgProofScript.sml	18	0	247		dafny_vcg dafny_wp_calc mlint result_monad
dafny_vcg	compiler/dafny/vcg/dafny_vcgScript.sml	0	28	543		dafny_ast dafny_wp_calc mlint result_monad
dafny_wp_calc	compiler/dafny/vcg/dafny_wp_calcScript.sml	306	44	7528		dafnyProps dafny_ast dafny_eval_rel dafny_evaluate dafny_evaluateProps dafny_misc dafny_semanticPrimitives result_monad
dafny_vcg_example	compiler/dafny/vcg/examples/dafny_vcg_exampleScript.sml	9	7	914		ml_prog ml_translator
ag32	compiler/encoders/ag32/ag32Script.sml	0	0	1033		
ag32_target	compiler/encoders/ag32/ag32_targetScript.sml	2	13	289		ag32 asmProps
ag32_targetProof	compiler/encoders/ag32/proofs/ag32_targetProofScript.sml	20	0	780		ag32_target
arm7_eval_encode[no_sig_docs]	compiler/encoders/arm7/arm7_eval_encodeScript.sml	1	0	120		arm7_target
arm7_target	compiler/encoders/arm7/arm7_targetScript.sml	2	16	352		asmProps
arm7_targetProof	compiler/encoders/arm7/proofs/arm7_targetProofScript.sml	54	0	1669		arm7_target asmSigned
arm8_target	compiler/encoders/arm8/arm8_targetScript.sml	5	20	480		asmProps
arm8_targetProofLemmas	compiler/encoders/arm8/proofs/arm8_targetProofLemmasScript.sml	19	0	212		arm8_target
arm8_targetProof	compiler/encoders/arm8/proofs/arm8_targetProofScript.sml	36	0	1411		arm8_target asmSigned
arm8_asl_target	compiler/encoders/arm8_asl/arm8_asl_targetScript.sml	0	6	129		arm8_target
arm8_asl_targetProof	compiler/encoders/arm8_asl/proofs/arm8_asl_targetProofScript.sml	41	1	5128		arm8_asl_target arm8_target arm8_targetProof asmProps
asmProps	compiler/encoders/asm/asmPropsScript.sml	32	9	503		asmSem
asm	compiler/encoders/asm/asmScript.sml	1	16	382		ast
asmSem	compiler/encoders/asm/asmSemScript.sml	0	24	270		asm fpSem misc
asmSigned	compiler/encoders/asm/asmSignedScript.sml	11	0	158		asmProps
mips_target	compiler/encoders/mips/mips_targetScript.sml	3	18	391		asmProps
mips_targetProof	compiler/encoders/mips/proofs/mips_targetProofScript.sml	23	0	1128		asmSigned mips_target
monadic_enc32	compiler/encoders/monadic_enc/monadic_enc32Script.sml	10	8	278		asm lab_to_target ml_monadBase monadic_enc
monadic_enc64	compiler/encoders/monadic_enc/monadic_enc64Script.sml	10	8	278		asm lab_to_target ml_monadBase monadic_enc
monadic_enc	compiler/encoders/monadic_enc/monadic_encScript.sml	0	10	156		asm lab_to_target
riscv_targetProof	compiler/encoders/riscv/proofs/riscv_targetProofScript.sml	21	0	1117		asmSigned riscv_target
riscv_target	compiler/encoders/riscv/riscv_targetScript.sml	2	15	353		asmProps
asmSignedTests	compiler/encoders/tests/asmSignedTestsScript.sml	0	0	170		ag32_target arm7_target arm8_target mips_target riscv_target x64_target
x64_targetProof	compiler/encoders/x64/proofs/x64_targetProofScript.sml	37	0	1703		asmSigned x64_target
x64_eval_encode[no_sig_docs]	compiler/encoders/x64/x64_eval_encodeScript.sml	4	0	250		x64_target
x64_target	compiler/encoders/x64/x64_targetScript.sml	2	14	294		asmProps
inferProps	compiler/inference/inferPropsScript.sml	171	13	4567		ast infer infer_t ml_monadBase namespaceProps semanticPrimitives typeSysProps typeSystem unify
infer	compiler/inference/inferScript.sml	26	56	1455		ast infer_t misc ml_monadBase namespace namespaceProps primTypes typeSystem unify
infer_cv[no_sig_docs]	compiler/inference/infer_cvScript.sml	29	6	495		ast infer inferProps misc ml_monadBase namespace typeSystem unify_cv
infer_t	compiler/inference/infer_tScript.sml	0	8	128		ast mlint mlstring semanticPrimitives typeSystem
envRel	compiler/inference/proofs/envRelScript.sml	54	9	1266		ast infer inferProps infer_t namespaceProps semanticPrimitives typeSysProps typeSystem unify
inferComplete	compiler/inference/proofs/inferCompleteScript.sml	11	0	1842		ast envRel infer inferProps infer_eComplete infer_eSound infer_t namespaceProps semanticPrimitives typeSysProps typeSystem type_dCanon type_eDeterm unify
inferSound	compiler/inference/proofs/inferSoundScript.sml	16	1	1388		ast envRel infer inferProps infer_eComplete infer_eSound infer_t namespaceProps semanticPrimitives typeSysProps typeSystem type_eDeterm unify
infer_eComplete	compiler/inference/proofs/infer_eCompleteScript.sml	53	1	3289		ast envRel infer inferProps infer_t namespace namespaceProps semanticPrimitives typeSysProps typeSystem unify
infer_eSound	compiler/inference/proofs/infer_eSoundScript.sml	22	0	1346		ast envRel infer inferProps infer_t ml_monadBase namespaceProps semanticPrimitives typeSoundInvariants typeSysProps typeSystem unify
type_dCanon	compiler/inference/proofs/type_dCanonScript.sml	68	8	2158		ast inferProps namespace namespaceProps typeSoundInvariants typeSysProps typeSystem
type_eDeterm	compiler/inference/proofs/type_eDetermScript.sml	10	0	638		ast envRel evaluate infer inferProps infer_eComplete infer_eSound namespace namespaceProps semanticPrimitives typeSysProps typeSystem unify
basisTypeCheck[no_sig_docs]	compiler/inference/tests/basisTypeCheckScript.sml	0	0	40		
wordShiftTypeCheck[no_sig_docs]	compiler/inference/tests/wordShiftTypeCheckScript.sml	0	0	63		
unify	compiler/inference/unifyScript.sml	224	65	3215		infer_t
unify_cv	compiler/inference/unify_cvScript.sml	15	0	186		unify
cmlPEG	compiler/parsing/cmlPEGScript.sml	19	25	850		gram tokenUtils
cmlParse	compiler/parsing/cmlParseScript.sml	0	9	87		cmlPEG cmlPtreeConversion
lexer_impl	compiler/parsing/lexer_implScript.sml	15	13	635		lexer_fun misc tokens
pegexec_cml_fo	compiler/parsing/pegexec_cml_foScript.sml	11	32	1846		gram lexer_impl tokenUtils
cmlNTProps	compiler/parsing/proofs/cmlNTPropsScript.sml	85	0	848		gram gramProps
parserProof	compiler/parsing/proofs/parserProofScript.sml	2	0	79		cmlParse pegComplete pegSound semantics
pegComplete	compiler/parsing/proofs/pegCompleteScript.sml	81	9	3623		cmlNTProps cmlPEG gram gramProps pegSound
pegSound	compiler/parsing/proofs/pegSoundScript.sml	42	1	1424		cmlPEG gram gramProps
cmlTests	compiler/parsing/tests/cmlTestsScript.sml	0	0	778		cmlPEG cmlParse cmlPtreeConversion gram lexer_fun lexer_impl
lexerTests	compiler/parsing/tests/lexerTestsScript.sml	0	0	59		lexer_fun lexer_impl
addPrintVals	compiler/printing/addPrintValsScript.sml	0	21	236		ast infer mlprettyprinter mlstring namespace typeDecToPP
addPrintVals_cv	compiler/printing/addPrintVals_cvScript.sml	4	0	65		addPrintVals typeDecToPP_cv
printTweaks	compiler/printing/printTweaksScript.sml	11	7	287		addPrintVals infer ml_monadBase typeDecToPP
printingTest	compiler/printing/test/printingTestScript.sml	1	9	213		addPrintVals addPrintVals_cv infer printTweaks typeDecToPP
typeDecToPP	compiler/printing/typeDecToPPScript.sml	0	13	105		ast mlint mlstring
typeDecToPP_cv	compiler/printing/typeDecToPP_cvScript.sml	1	0	32		typeDecToPP
compilerProof	compiler/proofs/compilerProofScript.sml	10	4	368		backendProof compiler envRel evaluateProps infer inferComplete inferProps inferSound lab_to_targetProof pegComplete pegSound semantics targetSem typeSound typeSoundInvariants
astCanonical	compiler/repl/astCanonicalScript.sml	45	8	1180		AstProg evaluate_skip ml_translator semanticPrimitives std_prelude typeRepCanonical typeRepPreludeCanonical typeSystem
evaluate_init	compiler/repl/evaluate_initScript.sml	35	5	1327		evaluate evaluateProps evaluate_skip ml_prog namespaceProps semanticPrimitives
evaluate_skip	compiler/repl/evaluate_skipScript.sml	59	6	3073		evaluate evaluateProps ml_prog ml_translator namespaceProps semanticPrimitives
repl_check_and_tweak	compiler/repl/repl_check_and_tweakScript.sml	1	2	44		compiler evaluate infer printTweaks repl_decs_allowed semanticPrimitives semanticsProps
repl_decs_allowed	compiler/repl/repl_decs_allowedScript.sml	2	1	44		candle_prover_inv evaluate semanticPrimitives semanticsProps
repl_init	compiler/repl/repl_initScript.sml	14	2	393		basis_ffi ml_prog repl_init_envProg repl_inputRepresentation repl_moduleProg repl_types
repl_init_envProg	compiler/repl/repl_init_envProgScript.sml	1	0	31		ml_translator repl_moduleProg
repl_init_types[no_sig_docs]	compiler/repl/repl_init_typesScript.sml	6	6	120		addPrintVals envRel repl_moduleProg
repl_inputInit	compiler/repl/repl_inputInitScript.sml	67	31	1156		AstProg envRel inferProps inferSound ml_prog ml_progProps primSemEnv repl_inputInvariant repl_inputMetadata typeSound
repl_inputInvariant	compiler/repl/repl_inputInvariantScript.sml	24	8	366		evaluate_skip primTypes semanticPrimitives typeSound typeSoundInvariants typeSystem
repl_inputMetadata	compiler/repl/repl_inputMetadataScript.sml	14	12	306		AstProg envRel inferSound ml_prog primTypes semanticPrimitives typeSystem
repl_inputRepresentation	compiler/repl/repl_inputRepresentationScript.sml	29	5	457		astCanonical envRel evaluate_skip inferSound ml_prog ml_translator repl_inputInit repl_inputInvariant repl_inputMetadata repl_types semanticPrimitives std_prelude typeRepCanonical typeRepPreludeCanonical typeSoundInvariants typeSystem
repl_moduleProg	compiler/repl/repl_moduleProgScript.sml	12	3	289		AstProg candle_kernelProg ml_translator
repl_types	compiler/repl/repl_typesScript.sml	31	7	953		envRel evaluate evaluate_init evaluate_skip infer inferProps inferSound ml_prog namespaceProps primSemEnv primTypes repl_inputInvariant semanticPrimitives semantics semanticsProps typeSound typeSoundInvariants typeSystem
scheme_compilerCompile	compiler/scheme/compilation/scheme_compilerCompileScript.sml	1	0	14		scheme_compilerProg
scheme_compileCorrect	compiler/scheme/proofs/scheme_compileCorrectScript.sml	13	2	550		ast evaluate evaluateProps evaluate_dec ffi ml_prog namespace primSemEnv primTypes scheme_ast scheme_semantics scheme_semanticsProps scheme_to_cake scheme_to_cakeProof scheme_to_cake_env semanticPrimitives semantics
scheme_semanticsProps	compiler/scheme/proofs/scheme_semanticsPropsScript.sml	37	1	992		mlstring scheme_ast scheme_semantics
scheme_to_cakeProof	compiler/scheme/proofs/scheme_to_cakeProofScript.sml	59	13	2483		ast evaluate evaluateProps ml_prog mlint mlstring namespace namespaceProps primTypes scheme_ast scheme_semantics scheme_semanticsProps scheme_to_cake scheme_to_cake_env semanticPrimitives
scheme_to_cake_env	compiler/scheme/proofs/scheme_to_cake_envScript.sml	7	2	80		ast evaluate evaluateProps ml_prog namespace namespaceProps primTypes scheme_ast scheme_semantics scheme_semanticsProps scheme_to_cake semanticPrimitives
scheme_to_machine_code_correct	compiler/scheme/proofs/scheme_to_machine_code_correctScript.sml	8	0	156		backendProof evaluate ffi lab_to_targetProof primSemEnv primTypes scheme_ast scheme_compileCorrect scheme_semantics scheme_to_cake scheme_to_cakeProof semantics
scheme_ast	compiler/scheme/scheme_astScript.sml	3	2	138		mlstring
scheme_compiler	compiler/scheme/scheme_compilerScript.sml	0	4	41		ast_sexp mlsexp scheme_ast scheme_parsing scheme_to_cake
scheme_parsing	compiler/scheme/scheme_parsingScript.sml	5	13	320		mlstring scheme_ast scheme_values
scheme_semantics	compiler/scheme/scheme_semanticsScript.sml	0	17	390		mlstring scheme_ast
scheme_to_cake	compiler/scheme/scheme_to_cakeScript.sml	0	15	515		ast mlint namespace scheme_ast semanticPrimitives
scheme_values	compiler/scheme/scheme_valuesScript.sml	1	10	138		
scheme_compilerProg	compiler/scheme/translation/scheme_compilerProgScript.sml	1	1	96		basisProg scheme_ast scheme_compiler scheme_parsing scheme_to_cake
backend_ag32_cv[no_sig_docs]	cv_translator/backend_ag32_cvScript.sml	13	0	202		ag32 ag32_config ag32_target backend_ag32 export_ag32
backend_arm8_cv[no_sig_docs]	cv_translator/backend_arm8_cvScript.sml	24	3	333		arm8_config arm8_target backend_arm8 export_arm8
backend_cv[no_sig_docs]	cv_translator/backend_cvScript.sml	75	40	1215		backend export mllist unify_cv
backend_riscv_cv[no_sig_docs]	cv_translator/backend_riscv_cvScript.sml	16	1	212		backend_riscv export_riscv riscv_config riscv_target
backend_word_cv[no_sig_docs]	cv_translator/backend_word_cvScript.sml	25	3	602		backend
backend_x64_cv[no_sig_docs]	cv_translator/backend_x64_cvScript.sml	19	2	317		backend_x64 export_x64 x64_config x64_target
backend_x64_eval	cv_translator/backend_x64_evalScript.sml	0	1	13		
fmap_cv	cv_translator/fmap_cvScript.sml	13	4	223		mllist
to_data_cv[no_sig_docs]	cv_translator/to_data_cvScript.sml	156	47	3493		backend backend_asm
misc	misc/miscScript.sml	303	49	3429	M1/M2	
profiler_test	profiler/profiler_testScript.sml	0	0	24		
bigStep	semantics/alt_semantics/bigStepScript.sml	0	0	586		ast ffi namespace semanticPrimitives smallStep
itree_semantics	semantics/alt_semantics/itree_semanticsScript.sml	0	20	882		ast ffi fpSem namespace semanticPrimitives smallStep
alt_semantics	semantics/alt_semantics/proofs/alt_semanticsScript.sml	3	0	204		bigClock bigSmallEquiv bigStep funBigStepEquiv itree_semanticsEquiv itree_semanticsProps semanticPrimitivesProps semantics smallStep smallStepProps
bigClock	semantics/alt_semantics/proofs/bigClockScript.sml	46	0	1227		ast bigStep determ evaluate semanticPrimitives semanticPrimitivesProps
bigSmallEquiv	semantics/alt_semantics/proofs/bigSmallEquivScript.sml	57	2	2628		ast bigClock bigSmallInvariants bigStep bigStepProps determ evaluateProps funBigStepEquiv interp semanticPrimitives semanticPrimitivesProps smallStep smallStepProps
bigSmallInvariants	semantics/alt_semantics/proofs/bigSmallInvariantsScript.sml	0	1	289		ast bigStep namespace semanticPrimitives smallStep
bigStepProps	semantics/alt_semantics/proofs/bigStepPropsScript.sml	5	0	108		bigStep evaluateProps semanticPrimitives semanticPrimitivesProps
determ	semantics/alt_semantics/proofs/determScript.sml	12	1	220		bigStep semanticPrimitives smallStep
funBigStepEquiv	semantics/alt_semantics/proofs/funBigStepEquivScript.sml	7	0	133		evaluate evaluateProps interp semanticPrimitives
interp	semantics/alt_semantics/proofs/interpScript.sml	11	7	541		ast bigClock bigStep determ semanticPrimitives
itree_semanticsEquiv	semantics/alt_semantics/proofs/itree_semanticsEquivScript.sml	48	2	1889		ast evaluateProps ffi itree_semantics itree_semanticsProps namespace primSemEnv semanticPrimitives semantics smallStep smallStepProps
itree_semanticsProps	semantics/alt_semantics/proofs/itree_semanticsPropsScript.sml	41	13	779		ast evaluateProps ffi itree_semantics namespace semanticPrimitives smallStep smallStepProps
smallStepProps	semantics/alt_semantics/proofs/smallStepPropsScript.sml	90	1	1870		ast determ evaluateProps ffi semanticPrimitives semanticPrimitivesProps smallStep
smallStep	semantics/alt_semantics/smallStepScript.sml	0	16	501		ast ffi namespace semanticPrimitives
ast	semantics/astScript.sml	0	6	363	M1/M2	mlstring namespace
cmlPtreeConversion	semantics/cmlPtreeConversionScript.sml	11	64	1572	M1/M2	ast gram namespace tokenUtils
evaluate	semantics/evaluateScript.sml	12	7	414	M1/M2	ast ffi fpSem namespace semanticPrimitives
ffi	semantics/ffi/ffiScript.sml	0	3	115	M1/M2	misc mlstring
simpleIO	semantics/ffi/simpleIOScript.sml	0	5	49		ffi misc
fpSem	semantics/fpSemScript.sml	0	7	71	M1/M2	ast
gram	semantics/gramScript.sml	3	10	306	M1/M2	lexer_fun tokens
lexer_fun	semantics/lexer_funScript.sml	14	25	578	M1/M2	tokens
namespace	semantics/namespaceScript.sml	0	20	123	M1/M2	
primTypes	semantics/primTypesScript.sml	0	5	75	M1/M2	evaluate semanticPrimitives typeSystem
cmlPtreeConversionProps	semantics/proofs/cmlPtreeConversionPropsScript.sml	47	5	848		cmlPtreeConversion gramProps
evaluateProps	semantics/proofs/evaluatePropsScript.sml	104	6	1699	M1/M2	ast evaluate namespace namespaceProps semanticPrimitives semanticPrimitivesProps
gramProps	semantics/proofs/gramPropsScript.sml	14	2	351		gram
namespaceProps	semantics/proofs/namespacePropsScript.sml	120	3	1584	M1/M2	ast namespace
primSemEnv	semantics/proofs/primSemEnvScript.sml	2	0	77	M1/M2	ast evaluate namespace namespaceProps primTypes semanticPrimitives semanticPrimitivesProps semantics typeSoundInvariants typeSysProps typeSystem
semanticPrimitivesProps	semantics/proofs/semanticPrimitivesPropsScript.sml	152	23	2149	M1/M2	ast ffi namespace namespaceProps semanticPrimitives
semanticsProps	semantics/proofs/semanticsPropsScript.sml	24	6	356		evaluate evaluateProps semantics typeSound
source_cv[no_sig_docs]	semantics/proofs/source_cvScript.sml	0	0	17		ast namespace
typeSoundInvariants	semantics/proofs/typeSoundInvariantsScript.sml	16	21	429	M1/M2	ast namespace namespaceProps semanticPrimitives typeSystem
typeSound	semantics/proofs/typeSoundScript.sml	62	1	3222	M1/M2	ast evaluate evaluateProps fpSem namespaceProps primSemEnv semanticPrimitives semanticPrimitivesProps semantics typeSoundInvariants typeSysProps typeSystem weakening
typeSysProps	semantics/proofs/typeSysPropsScript.sml	132	5	3521	M1/M2	ast namespace namespaceProps semanticPrimitivesProps typeSoundInvariants typeSystem
weakening	semantics/proofs/weakeningScript.sml	40	5	1086	M1/M2	ast namespaceProps semanticPrimitives typeSoundInvariants typeSysProps typeSystem
wordShiftProps	semantics/proofs/wordShiftPropsScript.sml	7	0	96		ast evaluate semanticPrimitives typeSystem
semanticPrimitives	semantics/semanticPrimitivesScript.sml	6	110	1755	M1/M2	ast ffi fpSem misc mlstring namespace
semantics	semantics/semanticsScript.sml	0	7	103	M1/M2	cmlPtreeConversion lexer_fun primTypes
tokenUtils	semantics/tokenUtilsScript.sml	3	22	137	M1/M2	tokens
tokens	semantics/tokensScript.sml	0	0	35	M1/M2	mlstring
typeSystem	semantics/typeSystemScript.sml	4	63	1193	M1/M2	ast namespace semanticPrimitives
evaluate_dec	translator/evaluate_decScript.sml	21	7	638		ast evaluate evaluateProps mlstring namespace semanticPrimitives semanticPrimitivesProps
ml_module_demo	translator/ml_module_demoScript.sml	0	3	32		
ml_optimise	translator/ml_optimiseScript.sml	15	6	473		ast evaluate evaluateProps ml_prog ml_translator semanticPrimitives semanticPrimitivesProps
ml_pmatch	translator/ml_pmatchScript.sml	10	5	312		ast evaluate evaluateProps ml_prog ml_translator semanticPrimitives semanticPrimitivesProps
ml_pmatch_demo	translator/ml_pmatch_demoScript.sml	6	13	284		ml_optimise ml_pmatch
ml_progProps	translator/ml_progPropsScript.sml	3	0	83		evaluateProps ml_prog
ml_prog	translator/ml_progScript.sml	88	24	1357		ast evaluate evaluateProps evaluate_dec mlstring namespace primSemEnv semanticPrimitives semanticPrimitivesProps semanticsProps
ml_translator	translator/ml_translatorScript.sml	337	80	4732		ast evaluate evaluateProps fpSem ml_prog mlint mlstring mlvector semanticPrimitives semanticPrimitivesProps
ml_translator_demo	translator/ml_translator_demoScript.sml	5	0	68		ml_translator semanticPrimitives
ml_translator_test	translator/ml_translator_testScript.sml	9	84	1253		ml_translator
cfMonad	translator/monadic/cfMonadScript.sml	15	0	495		cfHeapsBase cfStore evaluate ml_monad_translator ml_monad_translatorBase ml_translator semanticPrimitives
array_global_stateProg	translator/monadic/examples/array_global_stateProgScript.sml	0	10	157		ml_monad_translator
array_local_stateProg	translator/monadic/examples/array_local_stateProgScript.sml	0	30	281		ml_monad_translator
assert_shapeProg	translator/monadic/examples/assert_shapeProgScript.sml	0	1	40		ml_monad_translator
exceptionProg	translator/monadic/examples/exceptionProgScript.sml	0	3	69		ml_monad_translator
exception_arity_testProg	translator/monadic/examples/exception_arity_testProgScript.sml	0	8	73		ml_monad_translator
fibProg	translator/monadic/examples/fibProgScript.sml	0	5	89		basisProg ml_monad_translator
floyd_warshallProg	translator/monadic/examples/floyd_warshallProgScript.sml	13	12	451		ml_monadBase ml_monad_translator
monadic_array_searchProg	translator/monadic/examples/monadic_array_searchProgScript.sml	0	3	98		ml_monad_translator
monadic_doubleArgProg	translator/monadic/examples/monadic_doubleArgProgScript.sml	1	4	58		ml_monad_translator
monadic_helloProg	translator/monadic/examples/monadic_helloProgScript.sml	1	7	87		basisProg ml_monad_translator
monadic_ptr_eq	translator/monadic/examples/monadic_ptr_eqScript.sml	2	3	100		ml_monadBase ml_monad_oracle
poly_array_sortProg	translator/monadic/examples/poly_array_sortProgScript.sml	34	9	1343		ml_monad_translator
ref_stateProg	translator/monadic/examples/ref_stateProgScript.sml	0	5	79		ml_monad_translator
runProg	translator/monadic/examples/runProgScript.sml	0	13	120		ml_monad_translator
test_assumProg	translator/monadic/examples/test_assumProgScript.sml	2	9	111		ml_monad_translator
test_precondProg	translator/monadic/examples/test_precondProgScript.sml	0	15	161		ml_monad_translator
test_run	translator/monadic/examples/test_runScript.sml	1	29	223		ml_monad_translator
ml_monadStore	translator/monadic/ml_monadStoreScript.sml	30	0	268		cf cfApp cfHeapsBase cfStore evaluate ml_monad_translatorBase semanticPrimitives
ml_monad_oracle	translator/monadic/ml_monad_oracleScript.sml	11	5	213		evaluate evaluateProps ml_monadBase ml_monad_translator ml_monad_translatorBase semanticPrimitives
ml_monad_translatorBase	translator/monadic/ml_monad_translatorBaseScript.sml	62	9	794		ast cf cfHeapsBase cfStore evaluate ml_monadBase ml_pmatch ml_prog ml_translator semanticPrimitives
ml_monad_translator	translator/monadic/ml_monad_translatorScript.sml	184	19	5226		ast cf cfHeapsBase cfStore evaluate evaluateProps ml_monadBase ml_monad_translatorBase ml_pmatch ml_prog ml_translator semanticPrimitives
ml_monadBase	translator/monadic/monad_base/ml_monadBaseScript.sml	27	27	572		semanticPrimitives
BankersQueue	translator/okasaki-examples/BankersQueueScript.sml	5	7	100		ListProg
BatchedQueue	translator/okasaki-examples/BatchedQueueScript.sml	5	7	92		ListProg
BinaryRandomAccessLists	translator/okasaki-examples/BinaryRandomAccessListsScript.sml	0	13	118		ListProg okasaki_misc
BinomialHeap	translator/okasaki-examples/BinomialHeapScript.sml	24	16	575		ListProg okasaki_misc
BottomUpMergeSort	translator/okasaki-examples/BottomUpMergeSortScript.sml	16	8	319		ListProg okasaki_misc
HoodMelvilleQueue	translator/okasaki-examples/HoodMelvilleQueueScript.sml	0	9	141		ListProg
ImplicitQueue	translator/okasaki-examples/ImplicitQueueScript.sml	13	14	270		ListProg
LazyPairingHeap	translator/okasaki-examples/LazyPairingHeapScript.sml	13	8	299		ListProg okasaki_misc
LeftistHeap	translator/okasaki-examples/LeftistHeapScript.sml	8	10	205		ListProg okasaki_misc
PairingHeap	translator/okasaki-examples/PairingHeapScript.sml	10	9	204		ListProg okasaki_misc
PhysicistsQueue	translator/okasaki-examples/PhysicistsQueueScript.sml	7	8	129		ListProg
RealTimeQueue	translator/okasaki-examples/RealTimeQueueScript.sml	7	9	128		ListProg
RedBlackSet	translator/okasaki-examples/RedBlackSetScript.sml	19	16	457		ListProg okasaki_misc
SplayHeap	translator/okasaki-examples/SplayHeapScript.sml	13	9	360		ListProg okasaki_misc
UnbalancedSet	translator/okasaki-examples/UnbalancedSetScript.sml	3	5	103		ListProg okasaki_misc
benchmark	translator/okasaki-examples/benchmarkScript.sml	1	18	212		ListProg misc
okasaki_misc	translator/okasaki-examples/okasaki_miscScript.sml	13	1	134		
copying_gc_model	translator/other-examples/auxiliary/copying_gc_modelScript.sml	0	8	92		
ninetyOne	translator/other-examples/auxiliary/ninetyOneScript.sml	6	0	170		
regexpMatch	translator/other-examples/auxiliary/regexpMatchScript.sml	37	11	918		
slr_parser_gen	translator/other-examples/auxiliary/slr_parser_genScript.sml	0	21	214		
example_91	translator/other-examples/example_91Script.sml	0	0	14		ninetyOne regexpMatch
example_balanced_bst	translator/other-examples/example_balanced_bstScript.sml	0	0	42		
example_copying_gc	translator/other-examples/example_copying_gcScript.sml	1	0	34		copying_gc_model
example_fmapProg	translator/other-examples/example_fmapProgScript.sml	12	11	230		MapProg misc ml_translator mlstring
example_parser_gen	translator/other-examples/example_parser_genScript.sml	0	0	35		ListProg ml_translator slr_parser_gen
example_primality_test	translator/other-examples/example_primality_testScript.sml	8	0	133		ListProg
example_qsort	translator/other-examples/example_qsortScript.sml	0	0	17		ninetyOne regexpMatch
example_regexp_matcher	translator/other-examples/example_regexp_matcherScript.sml	0	0	17		ml_translator regexpMatch
std_prelude	translator/std_preludeScript.sml	6	1	148		ast evaluate ml_translator semanticPrimitives
typeRepCanonical	translator/typeRepCanonicalScript.sml	15	3	221		ml_translator semanticPrimitives typeSound typeSoundInvariants typeSysProps typeSystem
typeRepPreludeCanonical	translator/typeRepPreludeCanonicalScript.sml	5	2	106		semanticPrimitives std_prelude typeRepCanonical typeSoundInvariants typeSystem
