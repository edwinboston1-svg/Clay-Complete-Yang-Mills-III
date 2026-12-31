# III — THE CLAY-STANDARD OUTLINE OF THE FOUR-DIMENSIONAL YANG–MILLS MASS GAP PROOF: EVERY STEP OF THE PAPER IN ITS ORDER, THE EVIDENCE EACH STEP TAKES, WHERE IN III IT IS SOURCED, AND WHEN IT WAS BUILT

Written 2026-12-12 11:07 EST (read from `date`); HEAD `2f683a6a59`. The page is a specification. It holds the order of the paper's prose from its first line to the link of the Lean repository, and for every step the evidence that step takes, in its exact form, before anything is put there.

## 0. How this page binds

**0.1 What a step holds.** *Says*: the sentence the paper prints there. *Answers*: the clause of the Clay text, of the axioms, or the field of the Lean target that the step discharges. *Takes*: the evidence, item by item, each item a blank with its form. *Source*: where in III the item is read (modules with their root lines, pages, build folders). *When*: the dates on which that part of III was built or used.

**0.2 The five kinds of evidence, and when a blank counts as filled.**

- **[K] kernel.** A declaration of `LEAN/aperanton/Aperanton/<Module>.lean`, on a root line of `LEAN/aperanton/Aperanton.lean` or reached through the imports of one. Filled when six fields are written from the declaration and its records: the name; the module; the root line (from the entry's record, `ROOT LINE N`); the commit; the hypotheses, verbatim, equal to the list the item allows; the probe (`LEAN/aperanton/Probes/<Module>/Axioms_<Module>.lean` and its `.out`: every `#print axioms` inside `[propext, Classical.choice, Quot.sound]`, with the counts asked and standard).
- **[C] control.** A declaration or a planted instance that shows the statement beside it can fail: a refusal (`…_refused_by_…`, `…_not_grounded`), a group for which the statement is false, a degenerate instance. Filled with the same six fields, or with the instrument and its record for a planted run.
- **[D] data.** An instrument and its record under `STDLIB/build/aperanton/<folder>/`: the stake page written before the run, the known answers, the plants, the record's file name. Data corroborates; no [K] item takes a [D] item as a premise. A record the paper cites is also held in the library as tables, with the identifier `git hash-object` gives its bytes, and with its readings as statements of arithmetic.
- **[P] page.** A numbered section of a page under `DOCS/`.
- **[L] literature.** A classical statement quoted with its source and the place it is used. Only statements the proof uses are quoted.

**0.3 The rule of filling.** One step at a time, in the order of this page. A blank is filled from the declaration read at its statement, never from a module header, a commit message, a memory line or the Claim Map's account (which counts propositions only: a premise bundled in a structure argument is not shown there). A statement that carries a hypothesis is entered with the hypothesis in the same sentence. The *Source* lines name places to read; a name there fills nothing until its statement is read against the item's form.

**0.4 Where the evidence is.** The library `LEAN/aperanton/Aperanton/` (1,262 root lines) and its probes `LEAN/aperanton/Probes/`; the other Lean folders `LEAN/ExothenYM`, `LEAN/CertKernel`; the pages `DOCS/III-*.md`; the campaign's build folder `STDLIB/build/aperanton/` (303 folders; Appendix E); the Claim Map (`app/`, `STDLIB/build/aperanton/claim_map/`); the statement index of every Lean file (`hand_20261210b/tools/allsearch/sg.mjs`, 151,357 declarations) and the by-object reader `doors.cjs`; the two repositories beside the working directory (`Desktop/III-Yang_Mills`, `Desktop/III-Yang_Mills-the-proof`); the memory register `STDLIB/data/paraggelma/`.

**0.5 The dates.** A root line's date is the date it entered the root file (Appendix D holds the whole table): roots 1–66 on 2026-10-27/28; 67–70 on 11-03; 71–119 from 11-12 to 11-14; 120–327 on 11-16/17; 328–401 on 11-18; 402–446 on 11-19; 447–673 from 11-20 to 11-30; 674–743 on 12-01; 744–874 from 12-02 to 12-07; 875–965 on 12-08; 966–1023 on 12-09; 1024–1176 on 12-10; 1177–1258 on 12-11; 1259–1262 on 12-12.

---

## PART A. THE STATEMENT AND THE STANDARD

### Step 1. Title, abstract, the main theorem

- **Says.** For every compact simple Lie group G there is a quantum Yang–Mills theory on ℝ⁴, the limit of Wilson's lattice theory, that satisfies the Osterwalder–Schrader and the Wightman axioms, is not trivial, has a mass gap Δ > 0 and a finite mass, carries local fields for the gauge-invariant polynomials in the curvature, agrees with asymptotic freedom at short distance, and has a stress tensor and an operator product expansion; every statement is checked by the Lean kernel.
- **Answers.** The whole Clay statement.
- **Takes.**
  - [ ] **K1.a** a declaration `theorem … : ClayYangMillsStatement4D`, hypotheses: none.
  - [ ] **K1.b** a declaration `theorem … : ClayFaithfulYangMillsStatement4D`, hypotheses: none.
  - [ ] **K1.c** if it holds, `theorem … : ClayYangMillsUniformCarrierStatement4D` (every carrier of every group), hypotheses: none; else the sentence says "for a carrier of each group".
  - [ ] **P1.d** the title, fixed: "The mass gap of four-dimensional Yang–Mills theory from the Wilson lattice".
- **Source.** The three statements are definitions of `ClayCompleteJaffeWittenTarget4D` (root 391; lines 1563, 1573, 2740). The library's theorems whose conclusion is the statements themselves, each from one premise that it prints: `clayYangMillsUniformCarrier_and_statement_of_minimalCore` (root 600, 11-24), `subExpMGF_allSimple_clayStatements4D` (root 625, 11-26), `allSimple_spanningCutSet_clayStatements4D_of_centralCover_clusterFree` (root 687, 12-01); the two implications between the statements, `clayYangMillsUniformCarrier_implies_statement4D` and `clayFaithfulStatement_implies_statement4D` (the target). The theorems that conclude the grounded structure and the gap of one group from named statements: roots 961, 967, 972, 1154, 1158, 1166, 1173, 1224, 1226, 1235, 1237, 1260 (the finish-line family). `groundedYangMills4DCore_nonempty` (`ClaySpecTrivialCore4D`) is a term of the core alone and fills no item of this step (Step 4, C4.c). `ClayCrownTheorem` (root 118) and `EXPORT/ym4d_mass_gap.iii.cert` belong to ΕΠΙΣΤΕΓΑΣΜΑ, whose four-dimensional slot was read in the kernel on 11-17 as filled by a stand-in: the items above take the final theorem only. THE THEORY FROM ONE COLD SCHEDULE (root 1260, 12-12): `groundedGap_of_one_cold_twoLoop_schedule_and_reduced_forms` (`ERF22`: the gap `log (20/17)/ℓ` FROM one faithful two-loop schedule whose boxes are cold and the four reduced forms at that schedule, on that base side, on the tori above a chosen exponent `K_min`; simple connectivity is not asked) and `clayComplete4D_of_one_cold_twoLoop_schedule_and_reduced_forms` (`ERF27`: the grounded theory, the complete theory and its faithful form FROM the same and the thirteen clauses of the tower at that schedule; simply connected groups). The statements they rest on: `groundedGap_of_subExpMGF_fourLayer_at` (root 1150) and `clayComplete4D_of_subExpMGF_fourLayer_at` (root 1260, `ERF25`), the welds of roots 1150 and 625 read after their schedule is drawn. The forms that ask the four statements along every cold schedule (`ERF5`, `ERF6`) give the hypotheses of these (`ERF23`, `ERF24`). THE TWO STATEMENTS OF THE TARGET FROM ONE COLD SCHEDULE PER GROUP: `clayStatements4D_of_one_cold_schedule_per_group` (root 1260, `ERF28`, 12-12 18:07, commit `160f2979e3`) concludes `ClayYangMillsUniformCarrierStatement4D` and `ClayYangMillsStatement4D` from one hypothesis: every group has a simply connected cover with a faithful carrier, one cold faithful two-loop schedule of the cover matched to a schedule of the group, and the Layer 2A bundle, the Layer 3A transfer and the Layer 3B statement at that schedule on the tori above an exponent.
- **When.** The target 2026-11-18; the welds 12-08 to 12-12.

### Step 2. The Clay text, requirement by requirement

- **Says.** The problem as its official description states it, then its requirements one by one: R1 every compact simple gauge group; R2 a quantum Yang–Mills theory on ℝ⁴ (the continuum, in infinite volume); R3 axiomatic properties at least as strong as those of Osterwalder–Schrader and Streater–Wightman; R4 non-trivial; R5 a mass gap Δ > 0 (no spectrum of H in (0, Δ)) with a finite mass m; R6 local quantum field operators in correspondence with the gauge-invariant local polynomials in the curvature and its covariant derivatives; R7 agreement at short distance with asymptotic freedom and perturbative renormalisation; R8 a stress tensor and an operator product expansion with the singularities asymptotic freedom predicts; R9 (a consequence it names) exponential clustering.
- **Answers.** Sets R1–R9, which every later step cites.
- **Takes.**
  - [ ] **L2.a** the statement and the paragraphs that define each of R1–R9, quoted verbatim with page numbers.
  - [ ] **P2.b** III's reading of the text clause by clause.
- **Source.** `DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md` (its sections 58 to 104); the pointer note `STDLIB/data/paraggelma/reference_where_each_requirement_of_the_clay_text_is_held_2026_12_12.md`; the reading of the text's page 59 at commit `b96a872118`.
- **When.** 11-15 to 11-18; read again 12-12.

### Step 3. The axioms as the paper prints them

- **Says.** The Euclidean axioms (temperedness with a growth bound, Euclidean covariance, reflection positivity, symmetry, clustering) and the relativistic ones (a separable Hilbert space with a unitary representation of the Poincaré group and a unique invariant vacuum; the spectral condition; fields as operator-valued tempered distributions on a common invariant domain; covariance; locality; cyclicity of the vacuum), and how the two are joined in this proof.
- **Answers.** R3.
- **Takes.**
  - [ ] **L3.a** the Osterwalder–Schrader axioms and the Streater–Wightman axioms, each printed.
  - [ ] **K3.b** the statement that the relativistic data are constructed in the kernel together with the Euclidean ones and joined by one holomorphic function on the forward tube (the fields `tubeFn`, `hTube_holo`, `hTube_schwinger_bridge`, `hTube_wightman_boundary` of the target), so that no reconstruction theorem is quoted.
- **Source.** `ClayMillenniumSpec4D` (the structure `GroundedYangMills4DCore`, line 1412; reached through imports); `OSReconstructionAndJost4D` (root 408); `OSWightmanBoundaryAndLocality4D` (440).
- **When.** 11-13 to 11-19.

### Step 4. The formal target, clause by clause, and what it refuses

- **Says.** The Lean statement the kernel checks, each of its fields beside the requirement it expresses (Appendix A), and the degenerate theories it refuses.
- **Answers.** R1–R9 as a formal object; the faithfulness of the formal statement to the text.
- **Takes.**
  - [ ] **K4.a** the four structures printed in full: `GroundedYangMills4DCore`, `GroundedYangMills4D` (`ClayMillenniumSpec4D`, lines 1412, 1582), `ClayCompleteYangMills4D`, `ClayCompleteFaithfulYangMills4D` (`ClayCompleteJaffeWittenTarget4D`, lines 1522, 2712), with the five clause structures (lines 917, 1284, 1333, 1412, 1490).
  - [ ] **K4.b** the closure of the statement: every definition the three statements of Step 1 depend on, down to Mathlib, listed (the trusted base a reader checks by eye).
  - [ ] **C4.c** the refusals, each with its six fields: the trivial core (`ClaySpecTrivialCore4D`: `groundedYangMills4DCore_nonempty` is a term of the core; `trivialCore_not_grounded`, with `trivS_ursell_eq_zero`, `trivS_no_variance` and `triv_no_excited`, shows it is no term of the grounded structure); a torus of fixed physical size (`fixedPhysicalTorus_not_grounded`); `spinWitness_not_grounded`; the unrescaled cell field (`plaqCellField_not_grounded`); `zeroPseudoscalar_refused_by_jw1`, `oneScalarCopy_refused_by_jw1_parity`, `zeroWightmanMixed_refused_by_jw1`, `deadPolyTower_refused_by_jw1`, `finiteRankChannelTower_refused_by_jw1`; `freePowerLaw_r_neg8_refused_by_jw2`; `nonConservedStress_and_quantumTraceAnomaly_jw3`; `gaussianWick_and_zeroIdentityOPE_refused`, `zeroOPECorrelator_refused_by_jw4`; `discontinuousDegenerateTube_refused_by_cp10`; `u2_refused_by_cp9_faithful`.
  - [ ] **D4.d** the record of the target's forgery probe (its count of forgeries refused).
- **Source.** The two modules above; `ClaySpecLatticeVariance4D`; `LEAN/aperanton/Probes/ClayCompleteJaffeWittenTarget4D/`; the spec page; `STDLIB/build/aperanton/clay_jw_complete/`.
- **When.** 11-15 to 11-19.

### Step 5. The method in its own words

- **Says.** The picture of the construction with no probability words: four click-knobs (the four directions of a periodic lattice of side N); a step and its coupler turning a painted ball (a link and its group element); a four-click square loop and its mismatch (a plaquette and its holonomy); the Damping Dial (the coupling); the Total Wave-Intensity Meter (the partition sum); the Seam Switch (the centre twist); a Calm box (a cold box); summing out sub-clicks two for one (a rung of the ladder); the notch per doubling (`c₁ log 2`); 16/16 = 1 (the tie of four dimensions).
- **Answers.** The reader's guide to Parts C to E; no requirement.
- **Takes.**
  - [ ] **P5.a** the text of the 4-Knob Painted-Ball Wave Box on a page under `DOCS/` (it stands in a record file outside `DOCS/` only).
  - [ ] **P5.b** the dictionary, row by row: the box's word, the standard term, the kernel object (Appendix C).
  - [ ] **K5.c** for each row of P5.b, the name of the kernel definition it denotes.
- **Source.** The note `STDLIB/data/paraggelma/reference_the_wave_box_text_and_its_dictionary_2026_12_09.md` (where the text is: the record file `5a0c516a-…jsonl`, line 7702, of 2026-12-07; its dictionary).
- **When.** 12-07 to 12-09.

### Step 6. What is quoted and what is proved

- **Says.** The list of classical statements the proof uses, each with its source and the module that uses it; everything else is proved in the library.
- **Answers.** The standard of a refereed proof: no unstated input.
- **Takes.**
  - [ ] **L6.a** the list, one row per quoted statement: the statement, the source, the module and line where it enters, whether Mathlib supplies it.
  - [ ] **K6.b** the check that no module of the closure of Step 1's theorems introduces an axiom (Step 65).
- **Source.** The attribution lines of the module headers ("carry W = 0"); `DOCS/III-THE-BREAKTHROUGHS.md`; the reading log `DOCS/III-THE-READING-LOG-OF-2026-11-22-EVERY-SOURCE-ON-THE-CROSSOVER-READ-IN-FULL-WITH-ITS-VERDICT.md` (every outside source with its verdict).
- **When.** 11-22 to 12-12.

---

## PART B. THE GROUPS AND THE LATTICE THEORY

### Step 7. The compact simple groups and their carriers

- **Says.** What "compact simple gauge group" means here, which groups that is (the four classical series and the five exceptional groups, in their simply connected forms and their quotients by central subgroups), and the datum each carries: a unitary matrix representation and its plaquette function.
- **Answers.** R1.
- **Takes.**
  - [ ] **K7.a** the predicate `IsCompactConnectedSimpleLieGroup` printed field by field (`ClayYangMillsDefs`, root 117).
  - [ ] **K7.b** for each family of the classification a term of the predicate: A_r, B_r, C_r, D_r, E₆, E₇, E₈, F₄, G₂ and every central quotient (`every_compactSimpleGaugeFamily_realized`, root 555, names twenty families).
  - [ ] **K7.c** the faithful carrier of each group: `FaithfulGaugeCarrier` (root 403), `clayComplete_to_faithful`; for the groups with no faithful irreducible carrier, the reducible one (`g2_classical_tier_and_spin4k_cp9_witnesses`).
  - [ ] **K7.d** simple connectivity where a step uses it (`SimplyConnectedSpace` of each simply connected form, or the universal cover construction).
  - [ ] **L7.e** the classification theorem, only if a step uses "these are all of them"; if every step is uniform in the pair (G, L), the paper says so and quotes nothing.
- **Source.** Roots 102, 117 (11-14); 384 (`SUNCompactSimpleLieGroup4D`), 403, 444 (`ExceptionalAndSpinMatrixGroups4D`); 555 (`AllTwentySimpleFamiliesComplete4D`); `SimpleLieMatrixReduction4D`. Pages: `III-CLAY-LAYER0-PETER-WEYL-EXCEPTIONAL-AND-UNIVERSAL-COVER-4D-…`, `III-CLAY-PHASE0-GATE0-AND-CLASSICAL-SP-SPIN-GROUPS-4D-…`, `III-COMPACT-SIMPLE-GAUGE-DATA-4D-…`, `III-COMPACT-EXCEPTIONAL-AND-SPIN-MATRIX-GROUPS-4D-…`. Build: `classical_sp_spin_work/`, `exceptional_work/`, `univcover_4d_work/`, `psun_work/`, `bp_groups_cp9/`, `w3_step8_groups/`, `w4_step12a_e8jacobi/`, `w4_step12b_e8group/`, `exothen2/unify/all20/`, `exothen2/unify/repair_AdjointCompactSimpleGroup4D/`, `…/repair_ExceptionalCompactLieGroups4D/`, `…/repair_PathHomotopyUniversalCover4D/`.
- **When.** 11-14 to 11-23.

### Step 8. Haar measure, characters, Peter–Weyl, the heat kernel

- **Says.** The integration on the group that every later step uses.
- **Answers.** R1, R2 (the definition of the measure).
- **Takes.**
  - [ ] **K8.a** the Haar probability measure of the group and the measure of one link (`linkHaar4D`): invariance, normalisation.
  - [ ] **K8.b** each identity of characters the proof uses (orthogonality, the Peter–Weyl expansion, the Weingarten integrals), stated where it is used.
  - [ ] **K8.c** the heat kernel of the group, if a step uses it, with the property used.
- **Source.** Roots 22 (`Schur`), 73 (`CompactHaarPeterWeyl`), 91, 92, 107 (`CompactLieWeingarten`), 402 (`WeingartenHaarBridge4D`), 474 (`SimplyConnectedHeatKernelBridge4D`). Build: `pw_core_work/`, `uvc_heatkernel_poisson_work/`, `exothen2/unify/repair_PeterWeylFiniteCenterCore/`.
- **When.** 10-27; 11-13 to 11-21.

### Step 9. The lattice, Wilson's measure, gauge invariance, the symmetries

- **Says.** The periodic lattice of side N, its links and plaquettes, the action, the measure, the expectation, the partition function; the invariance under gauge transformations, translations and the 384 signed permutations of the axes; the convention of the coupling.
- **Answers.** R2 (the regularisation), R6 (gauge invariance).
- **Takes.**
  - [ ] **K9.a** the definitions printed: `Site4D`, `Link4D`, the plaquette, `wilsonBoltzmann4D`, `ymExpect4D`, the partition function.
  - [ ] **K9.b** gauge invariance of the expectation.
  - [ ] **K9.c** invariance under translations and under the signed permutations of the axes.
  - [ ] **K9.d** the convention: for SU(2) the kernel's coupling is `2/g²`, Wilson's is `4/g²`; every number of the paper says which.
  - [ ] **K9.e** the measure of a product of two gauge groups factorises (used in Step 18).
- **Source.** Root 89 (`LatticeGaugeModel4D`); `WilsonLatticeGroup4D`; roots 8, 20, 23; root 1248. Page `DOCS/III-PLEKTIKON-…` (canon T-842).
- **When.** 10-27; 11-12 to 11-14; 12-11.

### Step 10. Reflection positivity on the lattice

- **Says.** Wilson's expectation is reflection positive for reflections through a plane of sites and through a plane of links, for every group and every plaquette function of the class.
- **Answers.** R3 (the source of the Hilbert space and of the transfer operator).
- **Takes.**
  - [ ] **K10.a** site-reflection positivity (`ymExpect4D_site_reflection_positive`, `…_axis`).
  - [ ] **K10.b** link-reflection positivity, in the form the transfer operator uses.
  - [ ] **K10.c** each chessboard bound the proof uses, where it is used.
- **Source.** Root 116 (`ContinuumRungBridge4D`); `WilsonLatticeGroup4D`; root 404 (`ymExpect4D_rp_sq_le`); `MultiFunctionSlabChessboardJointBound4D`, `RingIndexedChessboardAndOddSliceJointBound4D`. Build: `rp_gram/`, `siterefl/`, `uvc_heatkernel_linkrp_work/`, `uvc_multiplaq_chess_work/`.
- **When.** 11-14 to 11-19; 12-01 to 12-08.

### Step 11. The transfer operator and the Hilbert space of a slice

- **Says.** The space of square-integrable gauge-invariant functions of the links of a time slice; the transfer operator, self-adjoint and positive; its top eigenvector, the vacuum of the slice, unique; the partition function of a box as the trace of a power; the levels above the vacuum.
- **Answers.** R3, R5 (where the gap is defined on the lattice).
- **Takes.**
  - [ ] **K11.a** the definition of the transfer operator of a slice of spatial side S, its self-adjointness and positivity.
  - [ ] **K11.b** uniqueness of the top eigenvector.
  - [ ] **K11.c** `Z(β; t, S, S, S) = Tr T^t`.
  - [ ] **K11.d** the gap of the slice as a number, and the datum (`OSHasMassGap`) that carries it.
- **Source.** Roots 3, 4, 5, 15, 16 (`transfer_posSemidef`, `transfer_pos`), 17, 28 (`transfer_gap_ratio`); 72 (`OSWightmanHilbert`); 114 (`W4RetypedWeld`: `OSHasMassGap`); 222, 232; `mpTransferOp` (root 404); `SliceFieldState4D` (`sliceScheme`), `SliceBoxDatum4D`, `SliceVolumeDatum4D`.
- **When.** 10-27; 11-13 to 11-19.

### Step 12. The entrance: small couplings, every group

- **Says.** For every compact connected simple group, at every coupling from 0 to `1/(24 d)` (d the dimension of the carrier) every box of side at least 13728 is cold, with room.
- **Answers.** The base of the ladder; R1.
- **Takes.**
  - [ ] **K12.a** `simple_entry_box_of_oneLink`: `swapDefect4D G L.carrier.wilsonPlaq β M + 31/2800 ≤ 1/80` for `0 ≤ β ≤ dobrushinColdCeiling L.repDim`, `M ≥ 13728`; hypotheses: none beyond these.
  - [ ] **K12.b** `simple_dobrushin_cold_window` (the side 429).
  - [ ] **K12.c** the derivation of each constant (1/(24 d), 429, 13728, 31/2800).
- **Source.** Roots 12, 25, 74; 474 (11-21); 1260 (12-12). Build: `kpcontact_gate/`, `mut_kp/`, `mut_kpcert/`, `exothen2/decim/`.
- **When.** 10-27; 11-13; 11-21; 12-12.

### Step 13. Known answers

- **Says.** The cases where the answer is known in closed form and the kernel reproduces it: two dimensions; finite gauge groups on small tori; the exact spectra of the hinge.
- **Answers.** The standard that an instrument is anchored on an answer it does not own.
- **Takes.**
  - [ ] **K13.a** the two-dimensional theory in closed form (`transfer_char` and what follows it).
  - [ ] **K13.b** the certificates of the small tori.
  - [ ] **D13.c** the exact spectra of finite groups on `2 × 2 × L` (Q₈, ℤ₂, S₃, ℤ₄, ℤ₆) with their records.
- **Source.** Roots 35 (`YM2`), 36 (`YM2Q8`), 37–66 (the torus modules), 75 (`AnchorNumbers`); the organs ΤΟΜΕΥΣ and ΣΤΡΟΦΙΓΞ with their gates; `STDLIB/build/aperanton/Torus4Cert.reemit.lean` and its siblings.
- **When.** 10-27/28.

---

## PART C. THE COLD BOX AND THE GAP ON THE LATTICE

### Step 14. The swap defect and the cold box

- **Says.** `A(β; N) = 2 log Z(β; N, 2N, 2N, 2N) − log Z(β; 2N, 2N, 2N, 2N)`; in the levels of the slice, `A = 2 log(1 + r(N)) − log(1 + r(2N))` with `r(t)` the sum of the t-th powers of the level ratios; a box is cold when `A ≤ 1/80`; what the number measures (sixteen times the pressure over the fourth power of the temperature of the box).
- **Answers.** The one quantity the lattice half is written in.
- **Takes.**
  - [ ] **K14.a** the definition `swapDefect4D` printed.
  - [ ] **K14.b** the identity in the levels of the slice.
  - [ ] **K14.c** why the bar is 1/80: the chain of constants from the bar to the gap of Step 16.
  - [ ] **P14.d** the reading as a pressure.
- **Source.** Root 89; roots 71 (`SwapDefectSpine`), 76 (`SwapDefectChain`); the reading log's section 17.4.
- **When.** 11-12 to 11-14.

### Step 15. The elementary laws of the defect

- **Says.** The defect vanishes at zero coupling; its derivative in the coupling is twice the mean action of the half box minus that of the full box; it is bounded by the volume; it is at most a quantity of cubes alone; the defect of a pair of groups is the sum of the two.
- **Answers.** The tools of Parts C and D.
- **Takes.**
  - [ ] **K15.a** the value at `β = 0`.
  - [ ] **K15.b** `hasDerivAt_swapDefect4D`.
  - [ ] **K15.c** `carrier_abs_defectSlope_le` (`96 d N⁴`), `su2_abs_slope_le`.
  - [ ] **K15.d** the cubic criterion (`swapDefect4D ≤ 16 log Z(L⁴) − log Z((2L)⁴)`).
  - [ ] **K15.e** `swapDefect4D_prod` (the sum law of a pair).
- **Source.** `SwapDefectSlope4D` (reached through imports); roots 466, 467; 551 (`CubicColdBoxCriterion4D`); 1248. Pages: `DOCS/III-KLITYS-THE-SLOPE-OF-THE-SWAP-DEFECT.md`; the slope page, sections 146 to 148.
- **When.** 11-16 to 11-23; 12-11.

### Step 16. A cold box gives a gap of the slice

- **Says.** How the gap emerges from the elementary things: a cold box of side N forces the levels of the slice above its vacuum to lie at least `(13/80)/N` up, in lattice units; in the unit of the ladder the gap is `(13/80)/(M a_UV)`.
- **Answers.** R5 on the lattice.
- **Takes.**
  - [ ] **K16.a** from `A(β; N) ≤ 1/80` to the gap of the transfer operator of the slice, with the constant.
  - [ ] **K16.b** the datum of the time-slice fields has the gap: `OSHasMassGap (sliceScheme …).datum.toOSData ((13/80)/(M a_UV))`.
  - [ ] **K16.c** the same from the matching of the two sides of a box, from a cold orbit, and from the coarse step (the three routes of root 1260).
- **Source.** Root 82 (`MassGapChain`), 114; `SliceGapAlongLastCold`; `SimpleLieMatrixReduction4D`; root 1260 (`simple_groundedGap_of_oneSided_matching_and_reduced_forms`, `simple_groundedGap_of_cold_orbit_and_reduced_forms`, `simple_groundedGap_of_coarse_step_uvSandwich_and_reduced_forms`).
- **When.** 11-13/14; 11-17 to 11-21; 12-12.

### Step 17. The doubling of the side at one coupling

- **Says.** At one coupling, a cold box stays cold when its side doubles, and its defect falls at least quadratically: `A(β; 2N) ≤ 40 A(β; N)²` once `A(β; N) ≤ 1/60`.
- **Answers.** The first of the two moves of a step of the ladder.
- **Takes.**
  - [ ] **K17.a** `swapDefect4D_double_le_sq_of_le_one_sixtieth`.
  - [ ] **K17.b** `swapDefect4D_double_le_sq_of_le_one_fortyfifth` (`171/4`).
  - [ ] **K17.c** `swapDefect4D_double_of_le_seventy_five`.
  - [ ] **K17.d** the same for the factor thirteen, where the ladder uses it.
  - [ ] **K17.e** the class of plaquette functions for which each holds.
- **Source.** Root 680 (`OptimalFourDimSymBoxContraction4D`, 12-01); `SwapDefectSlope4D`; roots 79, 81, 113 (11-13/14).
- **When.** 11-13/14; 12-01.

### Step 18. The last cold couplings

- **Says.** For each side the last coupling up to which the box is cold; at it the box is exactly at the bar; it rises strictly when the side doubles; the sequence tends to infinity or to a finite critical coupling.
- **Answers.** The object the crossing (Part D) is a statement about.
- **Takes.**
  - [ ] **K18.a** the definition (`lastColdOf`, `lastColdAt`, `lastColdScheduleOf`) and its finite certificate.
  - [ ] **K18.b** `lastColdOf_bar`.
  - [ ] **K18.c** `lastColdOf_lt_double`.
  - [ ] **K18.d** the dichotomy of the limit (`critical_dichotomy`, `lastColdOf_tendsto_dichotomy`).
  - [ ] **K18.e** the four together for every compact connected simple group (`simple_lastCold_at_the_bar_increasing_and_limit`), and the pair statements (`unboundedCold_fst_and_snd_of_pair`, `pair_entry_box_of_oneLink`).
- **Source.** `SimpleLieMatrixReduction4D`, `LastColdCoupling`, `UnboundedColdDichotomy4D` (reached through imports); root 701 (12-01); root 1260 (12-12).
- **When.** 11-17 to 11-21; 12-01; 12-12.

### Step 19. The gap along the last cold couplings, in every volume

- **Says.** For every compact connected simple group the theory along its last cold couplings has the gap `(13/80)/(M a_UV)` in every volume, with no hypothesis; the same sentence is true of the schedule that is identically zero, so the gap alone is not the claim: the content is that the couplings diverge (Part D).
- **Answers.** R5 uniformly in the volume.
- **Takes.**
  - [ ] **K19.a** `general_slice_gap_along_lastCold`, hypotheses: none.
  - [ ] **K19.b** `su2_slice_gap_every_volume`, `su2_boxVolDatum_capstone`, `su2_spaceTime`.
  - [ ] **C19.c** the gap along the zero schedule (the control that separates the gap from the limit).
- **Source.** `SimpleLieMatrixReduction4D`; `SliceGapEveryVolume`, `SliceBoxFields4D`, `SliceSpaceTimeGroup4D`; root 1260 (`simple_gap_along_lastCold_floor_and_dichotomy`).
- **When.** 11-17 to 11-21; 12-12.

---

## PART D. THE CROSSING: COLD BOXES AT EVERY COUPLING

### Step 20. The statement

- **Says.** For every compact simple group there are cold boxes at couplings as large as one likes: the last cold couplings tend to infinity.
- **Answers.** R2 (the continuum limit is reached with the couplings the theory itself selects), R5.
- **Takes.**
  - [ ] **K20.a** `UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq)` for every compact connected simple G and carrier L, hypotheses: none.
  - [ ] **K20.b** the form the ladder of Part E consumes (cold boxes along a two-loop schedule, or a term of `ColdWithARate`), derived from K20.a.
  - [ ] **K20.c** the equivalences used to pass between forms, each named.
  - [ ] **C20.d** the same statement for the circle group is false (Step 24).
- **Source.** `UnboundedColdCouplings4D`; root 701 (`unboundedCold_iff_compact_ceiling_divergent_slopes`); root 626 (`SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D`); root 942 (`UVColdTiltTwoLoopSandwichAboveHyp`) and the binder of root 961 (`β_uv ≤ dyadicLastColdSchedule G L M₀ m_anchor`), the two premises through which root 961's weld takes this step; roots 800 (`ColdGain`), 1154, 1173, 1235. Pages: the three `III-UNB-…` pages; `DOCS/III-THE-CROSSING-CAMPAIGN-OF-THE-YANG-MILLS-GAP.md`; `III-DIABASIS-THE-CROSSING`; `III-THE-FAR-SHORE-OF-THE-YANG-MILLS-CROSSING`. Build: `unb_builder_work/`, `unb_crossover_direct/`, `unb_crossover_lf1_work/`, `unb_crossover_work/`, `unb_manual/`, `unb_s1/`, `unb_s2_weld/`, `unb_schur_step_work/`, `unb_verifier_work/`, `unb_verifier_stage45/`, `crossing_invention/`, `swarm_unb_20261208/`, `exothen2/unify/unb_hoffb_2026-11-25/`.
- **When.** 11-13 (the spine) to 12-12.

### Step 21. The slope in the coupling

- **Says.** The second move of a step: how far the coupling must rise at the doubled side to return to the bar. The defect's slope in the coupling on the cold stretch is bounded so that the gains per doubling have a divergent sum.
- **Answers.** The content of Step 20.
- **Takes.** One of the following, in its exact form.
  - [ ] **K21.a** numbers `K_k` that bound the slope of the defect on the cold stretch of the sides `2^k M` below every finite ceiling, with a divergent sum of reciprocals (the right side of `unboundedCold_iff_compact_ceiling_divergent_slopes`).
  - [ ] **K21.b** the hypothesis `hslope` of `general_coldWithARate_of_log_slope`: `defectSlope ≤ c · A · log(1/A)` on the windows between two bars `a < a′ ≤ 1/80` with `68 a′² ≤ a`, for one finite `c`.
  - [ ] **K21.c** the coarse step `hstep` of `simple_gap_along_lastCold_and_tendsto_of_coarse_step`: the defect of the box `b·N` at a coupling is at most the defect of the box `N` at a coupling lower by between one half and one whole entrance width, plus `7/720`.
  - [ ] **K21.d** the window form `ColdGainOn`.
  - [ ] **K21.e** the sentence that names where the proof uses a property the circle group lacks.
- **Source.** `SwapDefectSlope4D`, `LastColdRateControl`; roots 129, 130; 701; 796 to 806; 820, 821; 1260. Pages: ΚΛΙΤΥΣ; the slope page (sections 13 to 15, 149); the crossing campaign's 69.25, 69.26, 69.67; the reading log's 62.63, 62.64, 64. The plan page's entry of 2026-12-12 10:43 lists every holding.
- **When.** 11-16 to 12-12.

### Step 22. The one-loop law of the box's reading

- **Says.** The one-loop coefficient of Wilson's fluctuation determinant in a background on the antiperiodic box: its exact value at side 4, its form as a lattice momentum sum, the law of its logarithm, `−(11/(3π²)) log N` with a remainder, and the line of constant one-loop reading, which rises by twice the one-loop step per doubling and diverges.
- **Answers.** R7 at one loop, on the lattice, with a remainder.
- **Takes.**
  - [ ] **K22.a** `oneLoopBackgroundShift_four` (`−30353/25088`).
  - [ ] **K22.b** `oneLoopBackgroundShift_eq_momentumShift`; `oneLoopNeutralPart_even` (`−1/4`).
  - [ ] **K22.c** `abs_oneLoopChargedPart_doubling_le` (`608522355/√M`); `exists_abs_oneLoopChargedPart_base_add_log_sub_le`.
  - [ ] **K22.d** `eleven_div_three_pi_sq_mul_log_two_eq`, `eleven_div_three_pi_sq_eq_eight_mul_beta0Coeff`, `abs_oneLoopLine_gain_sub_le`, `tendsto_oneLoopLine_atTop`.
  - [ ] **K22.e** the Casimir factor of the determinant difference; the Gaussian telescope of one block step (`logDetJet2_telescope`, `logDetJet2_tower`).
  - [ ] **D22.f** the instrument's reading at side 4, `−1.209861`, and its readings at the other sides, as tables of the library with their distance to the kernel's value and to the law's step (`abs_oneLoopReading_four_sub_kernel_le`, `abs_olRichardson_four_sub_kernel_le`, `abs_oneLoopReading_double_64_add_step_le` and its ten siblings).
- **Source.** Roots 1246, 1247, 1261, 1262. The instrument's sixteen records as tables: root 1263 (`MeasuredRowsOfTheInstrumentsBesideTheKernelConstants4D`). Build: `unb_oneloop/oneloop_bg.c`; `STDLIB/scripts/aperanton_oneloop_bg.awk`; `exothen2/unify/hand_20261210b/lawlog/`, `…/telescope/`.
- **When.** 12-10 to 12-12.

### Step 23. The two-loop step and the schedule of couplings

- **Says.** The step `T(y) − y = c₁ log 2 + (51/121) c₁² log 2 / y`, `c₁ = 11/(6π²)`; its orbit; the schedule of couplings the ladder reads; the two constants are the first two coefficients of the beta function.
- **Answers.** R7 (the couplings of the ladder follow the law asymptotic freedom predicts).
- **Takes.**
  - [ ] **K23.a** `carrierTwoLoopStep` and the divergence of its orbit.
  - [ ] **K23.b** `c₁ = 4 b₀`, `(51/121) c₁² = 8 b₁` (`jw2_c_beta_log_pos_and_twoLoop_eq_51_121`, `tree_step_eq_two_mul`).
  - [ ] **K23.c** the definition of the read schedules (`ColdReadSchedule`) and of the dyadic schedule of last cold couplings.
  - [ ] **K23.d** the step law of the last cold coupling, in the form the finish line takes it (`UVColdTiltTwoLoopSandwichAboveHyp`, or the summable form of root 1235).
  - [ ] **D23.e** the published two-loop column reproduced from the two constants (source S5, arm SIGMA; in the library `sigScan_near_twoLoop`, `sigMeasured_near_twoLoop`).
- **Source.** Roots 93, 121, 942, 961 (line 180), 1173, 1235, 1237; the target's lines 840 to 866 and 1610 to 1643. Build: `unb_twoloop/`, `logslope/`.
- **When.** 11-14; 12-08 to 12-12.

### Step 24. The groups for which the crossing must fail

- **Says.** The circle group in four dimensions has no cold boxes above a finite coupling; the proof's step that fails for it is named. The same reading for ℤ₂, for Q₈, for a centreless group, for five dimensions, and for a carrier that is not faithful on a simply connected group.
- **Answers.** The standard that a proof of a statement false for a neighbour must show where the neighbour drops out.
- **Takes.**
  - [ ] **C24.a** the circle group: the statement of Step 20 fails, and the first item of Steps 20 to 23 that is false for it.
  - [ ] **C24.b** ℤ₂ and Q₈ (the exact spectra of Step 13).
  - [ ] **C24.c** centreless groups (`CentrelessAdjointFrustration`, `CentrelessCrossoverWeld`).
  - [ ] **C24.d** five dimensions.
  - [ ] **C24.e** a carrier that is blind to the centre (the reading at `b96a872118`).
  - [ ] **D24.f** the largest slopes of the defect: SU(2) flat in the side, the circle group growing (in the library `pkLargest_suTwo_flat`, `pkLargest_circle_grows`; the sampler's rows for the circle group and for five dimensions, `uOne_flat_0`, `uOne_flat_2`, `five_grows`).
- **Source.** Roots 83, 85, 94 (`NonAbelian4DRefuter`), 442 (`OrbitSpaceCurvatureAndFoilSieve4D`); `.agents/skills/iii-crossfield-excavation/SKILL.md`; `readlog_2026-11-22/sieve/99_MOVES_LEFT.md`; `a1_diag/peaks.tab.txt`; the sampler record `brain_2026-11-25/7f0905c5-3870/scratch/test_pass77a.out.txt`.
- **When.** 11-13/14; 11-19; 11-22 to 12-06.

### Step 25. The measured rows

- **Says.** What Monte Carlo and the published tables show of the same law, set beside the kernel's constants; none of it is a premise.
- **Answers.** Corroboration.
- **Takes.**
  - [ ] **D25.a** the defect against the coupling at the sides 2, 3, 4 (levels and largest slopes).
  - [ ] **D25.b** the cold edge by side.
  - [ ] **D25.c** the scan of the logarithmic slope, sources S0 to S5, with the stake page of each.
  - [ ] **D25.d** the sampler of the boundary-field coupling against the published table.
  - [ ] **D25.e** the published deconfinement couplings by time extent.
- **Source.** In the library, digit for digit, with the identifier of each record's bytes: root 1263 (`MeasuredRowsOfTheInstrumentsBesideTheKernelConstants4D`) (its `sourceRecords`; the tables `ol…`, `s5…`, `sig…`, `pair…`, `own…`, `uOne…`, `five…`, `s4…`, `pk…`, `lv…`; the generator `exothen2/unify/hand_20261210b/rows/gen_rows.cjs`). The records themselves: `a1_diag/`, `a2_diag/`; `logslope/` (`s4_table.txt`, `s5_table.txt`, `STAKE_S5.md`, the records); `exothen2/…/s2front/`; the slope page's sections 13 and 149; the reading log's section 64.
- **When.** 11-16 to 12-12.

---

## PART E. THE LADDER AND THE LIMIT

### Step 26. The ladder

- **Says.** The sequence of lattices on which the limit is taken: sides `N_m`, spacings `a_m → 0`, physical sides `N_m a_m → ∞`, couplings `β_m → ∞`, each rung's box cold.
- **Answers.** R2: the continuum and the infinite volume, taken together.
- **Takes.**
  - [ ] **K26.a** the three sequences written out (`N_lat`, `a_lat`, `β_lat` of the target) for the ladder the proof uses.
  - [ ] **K26.b** `a_lat m → 0` (`ha_tendsto_zero`).
  - [ ] **K26.c** `N_lat m · a_lat m → ∞` (`hIR_tendsto_atTop`).
  - [ ] **K26.d** `β_lat m → ∞` (`hβ_tendsto_atTop`), from Step 20.
  - [ ] **K26.e** the box of every rung is cold at its coupling.
  - [ ] **C26.f** a torus of fixed physical size is refused (`fixedPhysicalTorus_not_grounded`).
- **Source.** `ClayMillenniumSpec4D` (lines 1418 to 1430); root 961 (`ColdReadSchedule`, line 180); root 626 (`dyadicLastColdSchedule`); `SimpleLieMatrixReduction4D` (`lastColdScheduleOf`); `SliceFieldState4D` (`sliceScheme`); root 82 (`rungN M m = 13^m M`).
- **When.** 11-13 to 11-26; 12-08.

### Step 27. The unit of length and the gap in it

- **Says.** The lattice spacing of rung m in the unit fixed by the base box; the gap of every rung in that unit is the same number; the theory has one free parameter, the unit.
- **Answers.** R5 (the gap is a physical number, not a lattice artefact); R7 (the scale `Λ`).
- **Takes.**
  - [ ] **K27.a** `a_lat m` as a function of the base spacing and the rung.
  - [ ] **K27.b** the gap of rung m in the unit: `(13/80)/(M a_UV)` at every m.
  - [ ] **K27.c** the scale of asymptotic freedom is determined by the ladder, uniquely (`lambdaYM_unique_and_twoLoop_ratio`).
- **Source.** `SliceGapAlongLastCold`; the target's line 1643; root 121.
- **When.** 11-16 to 11-21.

### Step 28. The lattice fields

- **Says.** The gauge-invariant field of the lattice whose correlations converge: a function of the links near a site, covariant under translations, local in a radius that shrinks to a point in the physical unit, continuous; rescaled so that its limit is not flat.
- **Answers.** R6 on the lattice.
- **Takes.**
  - [ ] **K28.a** the definition of `φ_lat` for the ladder (the cell field of the plaquettes of a cube, mean-subtracted and rescaled).
  - [ ] **K28.b** `hφ_gauge_inv`. **K28.c** `hφ_shift_cov`. **K28.d** `r_loc` with `r_loc m · a_lat m → 0` and `hφ_local`. **K28.e** `hφ_cont`.
  - [ ] **C28.f** the unrescaled cell field is refused (`plaqCellField_not_grounded`), and its limit is flat when the couplings diverge (`plaqCell_limit_is_flat`).
- **Source.** `ClaySpecCellReflection4D` (`plaqCellField`), `ClaySpecFieldChecks4D`, `ClaySpecFrozenFields4D`, `ClaySpecLatticeVariance4D`, `ClaySpecFlatLimit4D`; root 937 (`plaqCubeCellField`, the mean-subtracted tuned tower).
- **When.** 11-15 to 11-19; 12-08.

### Step 29. The lattice Schwinger functions and the test space

- **Says.** The n-point functions of the lattice field smeared with test functions that vanish near coinciding points, in the physical unit.
- **Answers.** R3 (the objects the Euclidean axioms speak of).
- **Takes.**
  - [ ] **K29.a** `latticeSchwinger` printed.
  - [ ] **K29.b** the test space `OffDiagSchwartzSubmodule n`.
  - [ ] **K29.c** the normalisation of the zero-point function.
- **Source.** `LatticeSchwingerO4` (namespace `Aperanton.Peristrophe`); `ClaySpecSmearedField4D`, `ClaySpecEuclideanModel4D`; `ClayMillenniumSpec4D` (line 1459 on).
- **When.** 11-14 to 11-18.

### Step 30. Uniform bounds along the ladder

- **Says.** The moments of the field are bounded uniformly in the rung; the mean of a cell's energy, given the field outside a ball of radius R, is pinned within `C/R⁴` with an exponential moment; separated observables stay bounded.
- **Answers.** The compactness the limit needs; the growth bound of R3.
- **Takes.**
  - [ ] **K30.a** the uniform moment bound of `φ_lat`.
  - [ ] **K30.b** the sub-exponential bound of its generating function along cold two-loop schedules (`coverSubExpMGFLayer2A_along_cold_twoLoop_of_reduced_forms`).
  - [ ] **K30.c** the conditional mean of a cell's energy: the premise `hmgf` of root 961 (line 248), at every `ColdReadSchedule`, with no hypothesis left in it.
  - [ ] **K30.d** the bound of separated rim observables (the statement the pages call `hoffB`).
- **Source.** Roots 405, 406, 433 (`ColdCubeVarianceFloor4D`), 439; 626; 961; 1260; `ConditionalMeanLocalSlopeOnBox4D`. Pages: `III-UNB-HOFFB-GRANULAR-WINDOW-STEP-AND-FLUX-EQUIVALENCE-4D-…`; the plan page's Phase A. Build: `exothen2/unify/unb_hoffb_2026-11-25/`, `uvc_unified_layer2_work/`, `uvc_subexp_orbit_work/`, `bp_rg_fibre/`.
- **When.** 11-19; 11-25 to 12-10.

### Step 31. The limit exists

- **Says.** For every n and every test function the lattice Schwinger functions of the ladder converge; the limits are the Schwinger functions of the theory.
- **Answers.** R2.
- **Takes.**
  - [ ] **K31.a** `hLattice_origin`: convergence of the whole sequence, for every order n and every test function.
  - [ ] **K31.b** the compactness statement it rests on (`plaqCell_exists_euclidean_limit`) and the step from a subsequence to the sequence.
- **Source.** `ClaySpecCompactness4D`; root 407 (`UniqueCauchyLimitAndFlow4D`); root 278 (`SchwingerCauchyAndComputedMask4D`); `ClaySpecTimeAxisLimit4D`. Build: `bp_os_cauchy/`.
- **When.** 11-17 to 11-19.

### Step 32. The limit does not depend on the choices

- **Says.** The same theory is reached from every base side, with the factor two or thirteen, from every plaquette function of the class, and from every faithful carrier of the group.
- **Answers.** R2 ("a" theory is one theory); a referee's first question.
- **Takes.**
  - [ ] **K32.a** independence of the base side. **K32.b** of the factor of the ladder. **K32.c** of the plaquette function within the class (Wilson's, the heat kernel's). **K32.d** of the carrier.
- **Source.** Root 91 (`UniversalHeatKernelTwist`); root 407; root 1260 (the reduced forms); `exothen2/unify/` folders of the reduced forms.
- **When.** 11-14; 11-19; 12-12.

### Step 33. The limit is not flat

- **Says.** The two-point function of the limit at positive time separation has a strictly positive connected part.
- **Answers.** R4, R5 (`m < ∞` needs a state above the vacuum).
- **Takes.**
  - [ ] **K33.a** `hPos_variance`.
  - [ ] **K33.b** the floor of the variance of a cold cube and the cancellation of the logarithm in the rescaling.
- **Source.** `ClaySpecLatticeVariance4D`; roots 433, 439.
- **When.** 11-18/19.

---

## PART F. THE EUCLIDEAN AXIOMS FOR THE LIMIT

### Step 34. Temperedness and growth

- **Says.** Each Schwinger function is bounded by a Schwartz seminorm of the test function with constants `C_OS`, `q_OS` that grow at most factorially in the order.
- **Answers.** R3 (E0′).
- **Takes.** - [ ] **K34.a** `hSchwinger_tempered` with its constants. - [ ] **K34.b** the bound it comes from (Step 30).
- **Source.** Root 382 (`TemperedDistributionConeBridge4D`); `ClaySpecSmearedField4D`. Build: `dekastylon_ym_cone/`.
- **When.** 11-18.

### Step 35. Translations and rotations

- **Says.** The Schwinger functions are invariant under translations and under the full orthogonal group of ℝ⁴: the lattice's hypercubic symmetry becomes rotation invariance in the limit.
- **Answers.** R3 (E1).
- **Takes.**
  - [ ] **K35.a** `hSchwinger_shift`.
  - [ ] **K35.b** `hSchwinger_o4`: for every orthogonal matrix.
  - [ ] **K35.c** the statement through which root 961's weld takes rotation invariance, `SpanningCutSetFiniteModeO4MidpointHyp` (the correlators at the grid midpoints are rotation-invariant kernels up to a remainder that tends to zero), with no hypothesis left in it.
- **Source.** Root 99 (`O4EuclideanRestoration`), 263; 934 (`UVMidpointO4KernelAndSymanzikRestoration4D`); `Hurwitz24CellSphericalDesign`; the page `DOCS/III-ISOTROPIA-THE-CONTINUUM-ISOTROPY.md` (canon T-835). Build: `uvc_weyl_o4_work/`, `mc_tube_o3_weyl/`, `uvc_hrot_maxwell_work/`.
- **When.** 11-12 to 11-17; 12-08.

### Step 36. Symmetry

- **Says.** The Schwinger functions are symmetric under permutations of their arguments.
- **Answers.** R3 (E3).
- **Takes.** - [ ] **K36.a** `hSchwinger_perm`.
- **Source.** `ClayMillenniumSpec4D` (line 1487); `LatticeSchwingerO4`.
- **When.** 11-14 to 11-18.

### Step 37. Reflection positivity

- **Says.** Reflection positivity passes from the lattice to the limit.
- **Answers.** R3 (E2).
- **Takes.**
  - [ ] **K37.a** `hSchwinger_rp2` and the positivity of the inner products of the reconstructed states (`hState_inner`).
  - [ ] **K37.b** `schwinger_limit_preserves_reflection_positivity`.
- **Source.** Root 278; root 451 (`OSBorchersPositivityAndWightmanTarget4D`); Step 10's modules.
- **When.** 11-17 to 11-20.

### Step 38. Clustering and the unique vacuum

- **Says.** Correlations of separated regions factorise at large distance; the vacuum is the only invariant vector.
- **Answers.** R3 (E4); R9.
- **Takes.** - [ ] **K38.a** the cluster property of the Schwinger functions. - [ ] **K38.b** uniqueness of the vacuum. - [ ] **K38.c** `vacuum_and_mean_cluster_full_of_jw1`.
- **Source.** Roots 393 (`ClaySpecVacuumUnique4D`), 397 (`ClaySpecMeanCluster4D`); the target's line 1249.
- **When.** 11-18.

---

## PART G. THE RELATIVISTIC THEORY

### Step 39. The Hilbert space and the vacuum

- **Says.** A separable complex Hilbert space `H` with a unit vector `Ω`.
- **Answers.** R3.
- **Takes.** - [ ] **K39.a** `H`, separability, completeness. - [ ] **K39.b** `Ω` and its norm.
- **Source.** Roots 72, 127 (`OSGroundProjection`), 145 (`OSSeparable4D`).
- **When.** 11-13 to 11-17.

### Step 40. The representation of the Poincaré group

- **Says.** A unitary representation of the proper Poincaré group on `H`, continuous in the translations, that fixes `Ω`.
- **Answers.** R3 (relativistic covariance).
- **Takes.**
  - [ ] **K40.a** `U_poincare` with `hU_one`, `hU_mul`, `hU_unitary`, `hU_vacuum`, `hU_trans_cont`.
  - [ ] **K40.b** strong continuity on the whole group (`clayComplete_U_poincare_strong_continuous`).
  - [ ] **K40.c** the construction of the boosts from the Euclidean rotations.
- **Source.** Roots 243 (`OSBoostForwardCone4D`), 437, 441 (`OSGlobalPoincareGroupLaw4D`), 512; the `OSRealTime…` modules; the target's line 2823. Build: `w2_poincare_root/`, `w3_step4_poincare/`.
- **When.** 11-17 to 11-21.

### Step 41. The Wightman distributions

- **Says.** Tempered distributions `W_n` on all of `(ℝ⁴)ⁿ`, covariant under translations and Lorentz transformations, local.
- **Answers.** R3.
- **Takes.** - [ ] **K41.a** `wightman n` as a tempered distribution; `hWightman_zero`. - [ ] **K41.b** `hWightman_shift`, `hWightman_lorentz`. - [ ] **K41.c** `hWightman_locality`.
- **Source.** Roots 101, 224, 408, 440. Build: `w4_step10_tubeloc/`.
- **When.** 11-14 to 11-19.

### Step 42. The fields as operators; cyclicity

- **Says.** The smeared fields act on a common invariant dense domain; the vectors obtained from the vacuum are dense.
- **Answers.** R3 (fields as operator-valued distributions; cyclicity).
- **Takes.** - [ ] **K42.a** `wightmanState` with `hState_zero`, `hState_poincare`, `hState_vacuum_inner`, `hState_inner`. - [ ] **K42.b** `hState_dense`. - [ ] **K42.c** the field operators and their covariant domain (`clayComplete_wightmanFieldOp_covariant_domain`).
- **Source.** `ClaySpecFieldAlgebra4D`; root 451; the target's line 2837. Build: `w4_step11_borchers/`.
- **When.** 11-18 to 11-20.

### Step 43. The forward tube

- **Says.** One holomorphic function on the forward tube has the Schwinger functions as its values at Euclidean points and the Wightman distributions as its boundary values.
- **Answers.** R3 (the join of the two sets of axioms).
- **Takes.** - [ ] **K43.a** `tubeFn`, `hTube_holo`. - [ ] **K43.b** `hTube_schwinger_bridge`. - [ ] **K43.c** `hTube_wightman_boundary`. - [ ] **K43.d** `hCoreTube_cont`, `hCoreTube_holo`, `hFullTube_cont`, `hFullTube_holo` (the clause cp10).
- **Source.** Roots 398 (`ClaySpecTubeFieldsFree4D`), 408; `ClaySpecRealTime4D`; the target's line 1490.
- **When.** 11-18/19.

### Step 44. The spectral condition

- **Says.** The joint spectrum of the generators of translations lies in the closed forward cone.
- **Answers.** R3; R5 (positivity of the energy).
- **Takes.** - [ ] **K44.a** `hFourier_spec_all`.
- **Source.** Roots 144 (`OSEnergyMeasure4D`), 151 (`OSEnergyRealTime4D`).
- **When.** 11-16/17.

---

## PART H. THE MASS GAP OF THE CONTINUUM THEORY

### Step 45. Δ > 0

- **Says.** On the orthogonal complement of the vacuum the spectrum of the Hamiltonian lies in `[Δ, ∞)` with `Δ > 0`.
- **Answers.** R5.
- **Takes.**
  - [ ] **K45.a** `hFourier_spec_perp` with the number `Δ`.
  - [ ] **K45.b** the contraction of the tube semigroup (`U_tube`, `hTube_semigroup`, `hTube_massGap`).
  - [ ] **K45.c** the passage of the gap of Step 19 to the limit: the gap of every rung is the same number in the unit, and the limit keeps it.
  - [ ] **K45.d** the value of `Δ` in the unit of Step 27.
- **Source.** `ClayMillenniumSpec4D` (line 1555 on); root 114; `SimpleLieMatrixReduction4D`; the target's fields `hΔ_full_pos`, `hΔ_full_le_core`.
- **When.** 11-14 to 11-21.

### Step 46. m < ∞

- **Says.** There is a state orthogonal to the vacuum: the mass is finite.
- **Answers.** R5 (the second half, which the text requires).
- **Takes.** - [ ] **K46.a** `hExcited_nonempty`. - [ ] **K46.b** an excited state in each channel (`hExcited_scalar0pp`, `hExcited_pseudoscalar0mp`, `hExcited_stress01`, `hExcited_curvQuad_weyl`).
- **Source.** `ClaySpecExcitedCriterion4D`; Step 33.
- **When.** 11-18/19.

### Step 47. Exponential clustering

- **Says.** For every local operator with zero vacuum mean, `|⟨Ω, O(x) O(y) Ω⟩| ≤ exp(−C |x − y|)` for every `C < Δ` at large separation.
- **Answers.** R9.
- **Takes.** - [ ] **K47.a** `clayComplete_equalTime_exponential_cluster`.
- **Source.** The target's line 2876.
- **When.** 11-18.

### Step 48. The gap as a number

- **Says.** The lower bound of `Δ` in the unit; if the paper compares it with the measured mass of the lightest glueball, the comparison and its source.
- **Answers.** Beyond the text; a reader's question.
- **Takes.** - [ ] **K48.a** the lower bound printed with every constant. - [ ] **D48.b** (optional) published values of the lightest mass over the root of the string tension, with their source.
- **Source.** Step 45; root 88 (`EnarmogeWeingartenCumulantGap`); `ThetaVacuumAndPredictiveGlueballs`; the canon's T-857.
- **When.** 11-13 to 11-18.

---

## PART I. NON-TRIVIALITY AND THE YANG–MILLS IDENTIFICATION

### Step 49. The theory is not Gaussian

- **Says.** The connected four-point function of the limit is not zero: the theory is not a free field, nor a generalised free field.
- **Answers.** R4.
- **Takes.**
  - [ ] **K49.a** `hUrsell4_ne_zero`.
  - [ ] **K49.b** the statement through which root 961's weld takes it, `SpanningCutSetCondPlanarSquareBoxHyp` (the four-point cumulant is the free value times the fourth power of the effective coupling within one eighth), with no hypothesis left in it.
  - [ ] **K49.c** `clayComplete_refutes_gff_by_ursell4_and_af_log`.
  - [ ] **C49.d** the Gaussian theory is refused (`gaussianWick_and_zeroIdentityOPE_refused`).
- **Source.** Roots 100, 443 (`PlanarSquareUrsellAndX3Exclusion4D`), 933 (`UVPlanarSquareGoodEventUrsellFloor4D`), 1224; `UVCurvedPyramidAndBoxCumulant4D`; the target's line 2910. Build: `uv_cumulant_weld_work/`, `w3_step7_ursell/`.
- **When.** 11-14; 11-19; 12-08; 12-11.

### Step 50. The local fields of the curvature

- **Says.** For every gauge-invariant local polynomial in the curvature and its covariant derivatives there is a field of the theory: the scalar `Tr F²`, the pseudoscalar `Tr F F̃`, the symmetric traceless tensor, the full quadratic `Tr F_ij F_kl`, the tower of higher polynomials, the closed loops; each is the limit of a named lattice expression, transforms as its tensor type, and has a state above the vacuum.
- **Answers.** R6.
- **Takes.** The fields of `MultiChannelCurvatureFieldSystem4D`, in eight groups.
  - [ ] **K50.a** the full Hilbert space and its Poincaré data (`H_full` … `hTube_full_iota`).
  - [ ] **K50.b** the channels and their embeddings, pairwise disjoint (`ChannelIdx`, `embedTag`, `embedPoly`, `embedLoopPoly`, `chanDim`).
  - [ ] **K50.c** the lattice expression of each channel (`hPin_scalar0pp`, `hPin_pseudoscalar0mp`, `hPin_stress2pp`, `hPin_curvQuad`, `hPin_poly`, `hPin_loopPoly`) with gauge invariance, covariance, locality, continuity.
  - [ ] **K50.d** the mixed Schwinger and Wightman functions and their tube (`schwinger_mixed` … `hTube_mixed_wightman_boundary`).
  - [ ] **K50.e** covariance by tensor type (`hWightman_pseudoscalar_lorentz`, `hWightman_stress1_lorentz`, `hWightman_curvQuad1_lorentz`).
  - [ ] **K50.f** the states of the channels, dense (`channelState`, `mixedState`, `hMixedState_dense`).
  - [ ] **K50.g** the algebraic symmetries of the quadratic (`hCurvQuad_antisymm_left`, `…_right`, `hCurvQuad_pair_symm`) and the orthogonality of the parities (`hParity_orthog`).
  - [ ] **K50.h** the tower is unbounded in dimension (`hDim_filtration_unbounded`) and the loops are normed above and below.
  - [ ] **C50.i** a tower of finite rank is refused (`finiteRankChannelTower_refused_by_jw1`).
- **Source.** The target, lines 917 to 1249; roots 383 (`GaugeCurvatureDualAndStress4D`), 473 (`MultiChannelWightmanAndEMT4D`); `ClaySpecFieldAlgebra4D`. Build: `mc_jw_discharger_work/`, `mc_lat_uv_work/`, `mc_curved_uv_work/`, `mc_good_synth/`, `clay_jw_complete/`, `dekastylon_ym_curv/`, `dekastylon_ym_spin2/`, `exothen2/unify/repair_MultiChannelContinuumDischarges4D/`.
- **When.** 11-18 to 11-21.

### Step 51. The renormalisation of the composite fields

- **Says.** Each composite field is the lattice expression times a positive constant, mixed with lower fields and with a subtraction; the constants are given along the ladder; the thirteen dynamical clauses of the bundle of the cluster-free tower hold at the lattice limit.
- **Answers.** R6, R7 (perturbative renormalisation).
- **Takes.**
  - [ ] **K51.a** the constants and mixings (`Z_0mp`, `Z_2pp_diag`, `Z_2pp_off`, `Z_trace_mix`, `c_trace_sub`, `Z_curvQuad`, `curvQuadMix`, `Z_poly`, `polyMix`, `c_poly`, `Z_loopPoly`, `loopPolyMix`, `c_loopPoly`) with their positivity.
  - [ ] **K51.b** the statement `FreeBaseTowerClassLayer3BAtLatticeLimitHyp`, clause by clause, with no hypothesis left in it.
  - [ ] **K51.c** `all20_wall3A_and_freeTowerLayer3B_master_weld` with its premises printed.
- **Source.** Roots 937, 938 (12-08); root 846 (the free-base-tower reduction), 883; the plan page's Phase D. Build: `swarm_layer3_20261208/`, `gate2_agy_20261206/`.
- **When.** 12-06 to 12-08.

### Step 52. Asymptotic freedom at short distance

- **Says.** The connected two-point function of the scalar field at separation r behaves as the perturbative formula with its logarithm; the scale `Λ` is positive; the coefficients are the first two of the beta function.
- **Answers.** R7.
- **Takes.**
  - [ ] **K52.a** the fields of `ShortDistanceAsymptoticFreedomClause4D`: `hΛ_YM_pos`, `c_AF`, `hBeta_log_scaling`, `hBeta_twoLoop_asymptotic`, `twoPointRadial`, `hTwoPoint_conn_schwinger_rep`, `hShortDistance_af_limit`.
  - [ ] **K52.b** the statement through which root 961's weld takes it, `SpanningCutSetLogSubgridTwoLoopCoarseHyp` (the two-point function is the two-loop radial model at the amplitude `cAFCube`), with no hypothesis left in it; the matching `WilsonTwoLoopTwoPointMatch`.
  - [ ] **C52.c** the free power law is refused (`freePowerLaw_r_neg8_refused_by_jw2`).
- **Source.** The target, lines 840 to 866, 1284, 1610, 1643; roots 120 (`TraceTwoPointAmplitude4D`), 935 (`UVLogSubgridTwoLoopTwoPointMatch4D`), 1226; `UVSymanzikConeFlow4D`, `SymanzikImprovedPropagator4D`. Build: `uvc_curved_af_work/`, `uvc_saddle_af_work/`, `uvc_symanzik_prop_work/`, `swarm_uv3_20261208/`.
- **When.** 11-16 to 11-18; 12-08; 12-11.

### Step 53. The stress tensor

- **Says.** A symmetric, conserved tensor field whose integrals over space generate the translations; its trace has the anomaly asymptotic freedom predicts, with a non-zero coefficient.
- **Answers.** R8.
- **Takes.**
  - [ ] **K53.a** the fields of `ConservedContinuumStressTensorClause4D`: `stressMatrixElem`, `hStress_symm_state`, `hStress_conserved_state`, `c_trace_anom`, `hc_trace_anom_ne_zero`, `hQuantum_trace_anomaly`, `hStress00_nonzero`, `hPoincare_momentum_gen`.
  - [ ] **K53.b** the lattice Ward identity it descends from.
  - [ ] **C53.c** `nonConservedStress_and_quantumTraceAnomaly_jw3`.
- **Source.** The target, line 1333; roots 409 (`SuzukiEMTAndNonTrivial4D`), 438 (`LatticeStressSliceAndWard4D`), 473. Pages: `III-SUZUKI-EMT-NONTRIVIAL-AND-CLAY-SYNTHESIS-4D-…`, `III-LATTICE-STRESS-SLICE-AND-WARD-IDENTITY-4D-…`. Build: `bp_emt_synth/`, `w2_seed_stress/`, `mc_local_noether_ope/`.
- **When.** 11-18/19.

### Step 54. The operator product expansion

- **Says.** The product of two local fields at short separation is a sum of local fields with coefficients bounded by a power of the separation times a power of its logarithm, with a remainder that vanishes; the coefficient of the identity has the limit asymptotic freedom predicts.
- **Answers.** R8.
- **Takes.**
  - [ ] **K54.a** the fields of `ShortDistanceWilsonOPEClause4D`: `opeBasis`, `wilsonC`, `hWilsonC_power_log_bound`, `hOPE_asymptotic_remainder`, `hIdentity_scalar_ne_zero`, `hIdentity_scalar_af_limit`.
  - [ ] **K54.b** `clayComplete_admits_wilsonCutoffOPE`; `jw4_scalar_identity_af_implies_t7_div`.
  - [ ] **C54.c** `zeroOPECorrelator_refused_by_jw4`.
- **Source.** The target, lines 1412, 1787, 2956, 2983. Build: `mc_ope_build/`, `mc_glaser_ope_work/`, `mc_ward_ope_cp10/`.
- **When.** 11-18 to 11-21.

### Step 55. The faithful companion

- **Says.** For a faithful carrier, the traces of closed lattice loops are fields of the theory, pinned to their lattice expressions.
- **Answers.** R6 (polynomials that a non-faithful carrier cannot see).
- **Takes.** - [ ] **K55.a** the fields of `ClayCompleteFaithfulYangMills4D` (`faithfulLoopChan`, `Z_faithfulLoop`, `hPin_faithfulLoop`, `hLieDim_eq`). - [ ] **K55.b** `su3_closedLoop_imTrace_nontrivial`. - [ ] **C55.c** `u2_refused_by_cp9_faithful`.
- **Source.** The target, lines 459 to 605, 2712 to 2814; root 403.
- **When.** 11-18/19.

---

## PART J. EVERY GROUP

### Step 56. From one group to every simply connected simple group

- **Says.** Which steps are proved for every pair (G, L) as written and which are first proved for SU(2) or SU(N) and then carried; the carrying.
- **Answers.** R1.
- **Takes.** - [ ] **K56.a** for each of Steps 12 to 55, the quantifier of its items: "every compact connected simple G" or the group named. - [ ] **K56.b** for each item stated for a named group, the item that carries it to every group.
- **Source.** `SimpleLieMatrixReduction4D` (`carrierRange`); root 1260 (the statements `simple_…` against `sun_…`); root 938.
- **When.** 11-17 to 12-12.

### Step 57. Quotients by central subgroups

- **Says.** For a group that is not simply connected, the theory, its lattice (the carrier that is faithful on the quotient), and the statement about its cold boxes.
- **Answers.** R1 (every compact simple group, not only the simply connected ones).
- **Takes.** - [ ] **K57.a** the theory of the quotient from the theory of the cover, or built directly. - [ ] **K57.b** the collar statement of root 938 for the groups that are not simply connected, with no hypothesis left in it. - [ ] **K57.c** the absence of monopole sectors where the step uses it.
- **Source.** Roots 404 (`MonopoleFreeOpenCylinder4D`), 442, 938; the plan page's Phase E. Build: `exothen2/unify/repair_CentralQuotientLocalEquiv4D/`, `…/repair_QuotientMonopoleAndTwistDecoupling4D/`, `bp_monopole_cyl/`, `univcover_4d_work/`.
- **When.** 11-19 to 12-08.

### Step 58. The table of families

- **Says.** One row per family (A_r, B_r, C_r, D_r, E₆, E₇, E₈, F₄, G₂ and each quotient): the carrier, its dimension, the entrance `1/(24 d)`, and the name of the final theorem at that family.
- **Answers.** R1, readable at a glance.
- **Takes.** - [ ] **K58.a** the twenty rows, each with the instance of Step 60's theorem.
- **Source.** Root 555; root 938.
- **When.** 11-23; 12-08.

---

## PART K. THE ASSEMBLY

### Step 59. The weld

- **Says.** The theorem that builds the target from the statements of the earlier steps, with its premises printed and, beside each premise, the step that supplies it.
- **Answers.** The logical spine of the paper.
- **Takes.**
  - [ ] **K59.a** the weld with its premise list verbatim (`groundedGap_of_uvSandwich_and_named_statements_along_read_schedules`, or the form in use at that date).
  - [ ] **K59.b** for each premise the item of this page that supplies it: `UVColdTiltTwoLoopSandwichAboveHyp` and the binder (Steps 20, 23); `hmgf` (Step 30); `SpanningCutSetCondPlanarSquareBoxHyp` (Step 49); `SpanningCutSetFiniteModeO4MidpointHyp` (Step 35); `SpanningCutSetLogSubgridTwoLoopCoarseHyp` (Step 52); `FreeBaseTowerClassLayer3BAtLatticeLimitHyp` (Step 51).
  - [ ] **K59.c** the welds from the grounded gap to the correlator target and to the complete target (`clayCompleteCorrelator_of_defectStep_uvWindowCutSet_and_freeBaseTower3B`).
- **Source.** Roots 937, 961, 967, 972, 1154, 1158, 1166, 1173, 1224, 1226, 1235, 1237, 1260; the plan page's section 2.
- **When.** 12-08 to 12-12.

### Step 60. The final theorem

- **Says.** The statement of Step 1, as a theorem with an empty list of hypotheses.
- **Answers.** The Clay statement.
- **Takes.** - [ ] **K60.a** K1.a. - [ ] **K60.b** K1.b. - [ ] **K60.c** the probe of the final module: the count asked, the count on the standard axioms, equal. - [ ] **K60.d** the root line of the final module.
- **Source.** The module that closes Step 59's premises.
- **When.** To be read from its entry's record.

### Step 61. What follows at once

- **Says.** The corollaries the paper prints: exponential clustering; uniqueness of the vacuum; the theory is not a generalised free field; the scale is the one free parameter; the Wilsonian form of the product expansion.
- **Answers.** R9 and the remarks of the text.
- **Takes.** - [ ] **K61.a** each corollary as a theorem from Step 60's term (the `clayComplete_…` theorems of the target).
- **Source.** The target, lines 2823 to 3027.
- **When.** 11-18/19.

---

## PART L. VERIFICATION, DATA AND PROVENANCE

### Step 62. Controls and forgeries, gathered

- **Says.** Every control of Steps 4, 19, 24, 26, 28, 49 to 55 in one table: what was planted, what the kernel answered.
- **Takes.** - [ ] **C62.a** the table. - [ ] **C62.b** for each module of the closure, its forged probes (the files `…Forged…` under `LEAN/aperanton/Probes/`) and their refusals.
- **Source.** `LEAN/aperanton/Probes/`; root 97 (`YMObjectionCert`), 119 (`ExodosClayAudit`); `LEAN/ExothenYM`.
- **When.** 11-14 to 12-12.

### Step 63. The data appendix

- **Says.** Every instrument the paper cites: what it measures, its stake page, its known answers, its plants, its record.
- **Takes.** - [ ] **D63.a** one row per instrument of Steps 13, 22, 24, 25, 48. - [ ] **K63.b** every record the paper cites held in the library as tables, digit for digit, with the identifier of its bytes (`sourceRecords` of root 1263 (`MeasuredRowsOfTheInstrumentsBesideTheKernelConstants4D`) holds nine).
- **Source.** `STDLIB/build/aperanton/a1_diag/`, `a2_diag/`, `logslope/`, `unb_oneloop/`, `brain_2026-11-25/`, `readlog_2026-11-22/`, `exothen2/unify/hand_20261210b/s2front/`; the scripts `STDLIB/scripts/aperanton_*`. For K63.b, the tab of records of the Claim Map (`app/lib/material.mjs`; `node app/material.mjs --held`): every table and measurement with the files that copy it by its digits, by its place or by the name of its bytes, and whether a root is among them.
- **When.** 10-28 to 12-12.

### Step 64. The formal development

- **Says.** The toolchain (Lean `v4.35.0`; the Mathlib revision pinned in `LEAN/aperanton/lake-manifest.json`), the root file and its count of lines, the counts of modules and of statements, the build command, the result of a build from a clean clone.
- **Takes.** - [ ] **K64.a** the toolchain and the pinned revision, read from `lean-toolchain` and the manifest. - [ ] **K64.b** the counts, by the paper's counting rules. - [ ] **K64.c** the record of a full build with no error and no warning.
- **Source.** `LEAN/aperanton/lean-toolchain`, `lakefile.toml`, `lake-manifest.json`, `Aperanton.lean`; the counting tools `exothen2/unify/hand_20261209/preprint_v9/tools/`.
- **When.** At the paper's date.

### Step 65. The axioms and the absence of escapes

- **Says.** Every statement of the closure of the final theorem depends on `propext`, `Classical.choice` and `Quot.sound` only; no `sorry`, no added axiom, no `native_decide`, no unsafe definition.
- **Takes.** - [ ] **K65.a** `#print axioms` of the final theorems. - [ ] **K65.b** the search of the closure for the four escapes, with its record.
- **Source.** `LEAN/aperanton/Probes/`; `hand_20261210b/tools/mkprobe.cjs`.
- **When.** At the paper's date.

### Step 66. Independent checking

- **Says.** The compiled library replayed by a checker other than the compiler that built it, and by a reader outside III.
- **Takes.** - [ ] **K66.a** the record of a replay of the final module's closure by an independent checker. - [ ] **P66.b** the instructions a stranger follows, and the record of one stranger's run.
- **Source.** `LEAN/CertKernel/`; `EXPORT/`; the organ ΑΝΕΞΑΛΕΙΠΤΟΝ (`STDLIB/scripts/anexaleipton_gate.sh`).
- **When.** At the paper's date.

### Step 67. The concordance

- **Says.** A table: each numbered statement of the paper, the declaration that is it, the module, the root line, the commit.
- **Takes.** - [ ] **K67.a** the table, generated; every Lean name printed in the paper checked against the index of declarations.
- **Source.** `preprint_v9/tools/declindex.awk`, `cited_by_root.awk`.
- **When.** At the paper's date.

### Step 68. The Claim Map

- **Says.** The map of every statement and the ways to it, as a reader's instrument.
- **Takes.** - [ ] **P68.a** the frames of the final theorems, with no premise open in any way that is used.
- **Source.** `app/` (its `README.md`, `RELATIONS.md`); `STDLIB/build/aperanton/claim_map/`; `hand_20261210b/tools/cmq.mjs`, `cmx.mjs`, `allsearch/doors.cjs`. The page's three tabs (`app/README.md`, The two tabs beside the roots): the roots; the Yang–Mills material that is no root; the records; with the import tensor and the copy tensor (`app/lib/tensor.mjs`).
- **When.** 12-10 to 12-12.

### Step 69. Priority and the dated record

- **Says.** The dated chain of the work: the commits of the statements of Parts C to K.
- **Takes.** - [ ] **P69.a** the table of Appendix D with the commit of each cited root. - [ ] **P69.b** the record anchored outside any one authority.
- **Source.** `git log`; the organ ΑΝΕΞΑΛΕΙΠΤΟΝ and its page `DOCS/III-ANEXALEIPTON-THE-INEFFACEABLE-PREREGISTRATION.md`; the canon `DOCS/III-EVERY-THEOREM-AND-THE-MODEL-THAT-UNIFIES-THEM.md` (T-839 to T-858).
- **When.** 10-27 to the paper's date.

### Step 70. The link to the repository

- **Says.** Where the library is, the commit the paper describes, how to build it.
- **Takes.** - [ ] **P70.a** the address, the commit, the command, the expected output.
- **Source.** `README` of the published repository.
- **When.** At the paper's date.

---

## Appendix A. The fields of the target and the step that fills each

| Fields | Requirement | Step |
|---|---|---|
| `N_lat`, `a_lat`, `ha_tendsto_zero`, `hIR_tendsto_atTop`, `β_lat`, `hβ_tendsto_atTop` | R2 | 26 (with 20) |
| `φ_lat`, `hφ_gauge_inv`, `hφ_shift_cov`, `r_loc`, `hφ_local`, `hφ_cont` | R6 | 28 |
| `schwinger`, `hLattice_origin`, `hSchwinger_zero` | R2 | 29, 31 |
| `C_OS`, `q_OS`, `hSchwinger_tempered` | R3 | 34 |
| `hSchwinger_shift`, `hSchwinger_o4` | R3 | 35 |
| `hSchwinger_perm` | R3 | 36 |
| `hSchwinger_rp2` | R3 | 37 |
| `H`, `Ω` | R3 | 39 |
| `U_poincare`, `hU_one`, `hU_mul`, `hU_vacuum`, `hU_unitary`, `hU_trans_cont` | R3 | 40 |
| `wightman`, `hWightman_zero`, `hWightman_shift`, `hWightman_lorentz`, `hWightman_locality` | R3 | 41 |
| `wightmanState`, `hState_zero`, `hState_dense`, `hState_poincare`, `hState_vacuum_inner`, `hState_inner` | R3 | 42 |
| `tubeFn`, `hTube_holo`, `hTube_schwinger_bridge`, `hTube_wightman_boundary` | R3 | 43 |
| `hFourier_spec_all` | R3, R5 | 44 |
| `hFourier_spec_perp`, `U_tube`, `hTube_real`, `hTube_semigroup`, `hTube_lorentz`, `hTube_massGap` | R5 | 45 |
| `hPos_variance` | R4 | 33 |
| `hExcited_nonempty` | R5 | 46 |
| `hUrsell4_ne_zero` | R4 | 49 |
| `jw1_local_poly` | R6 | 50, 51 |
| `jw2_asymptotic_freedom` | R7 | 52 |
| `jw3_stress_tensor` | R8 | 53 |
| `jw4_wilson_ope` | R8 | 54 |
| `cp10_tube_holo` | R3 | 43 |
| the fields of `ClayCompleteFaithfulYangMills4D` | R6 | 55 |
| the quantifier over G | R1 | 7, 56, 57, 58 |

## Appendix B. The constants, each with the blank for where it is derived

`1/80` (the bar) · `1/75` · `1/60` and `40` · `1/45` and `171/4` · `68` · `13/80` (the gap's constant) · `13` (the factor of a rung) · `429`, `13728` (the sides of the entrance) · `1/(24 d)` (the entrance) · `31/2800`, `27/2800` (the room) · `7/720` (the loss of the coarse step) · `241/2000` (the soft window) · `κ = 6π²/11` · `su2OneLoopStep = 11 log 2/(6π²)` · `11/(3π²) = 8 b₀` · `51/121` · `608522355`, `2434089420 (3/4)^J` (the remainders of the law of the logarithm) · `−30353/25088` (the reading at side 4) · `−1/4` (the neutral part) · `384` (the signed permutations) · `96 d N⁴` (the volume bound of the slope) · `C/R⁴` (the pin of the conditional mean). For each: [ ] the declaration that derives it, its module, its root line.

## Appendix C. The dictionary (to be completed row by row at Step 5)

| The box's word | The standard term | The kernel object |
|---|---|---|
| four click-knobs with N stops | the periodic lattice of side N in four directions | `Site4D (cube4 N)` |
| a step's coupler turning a painted ball | a link and its group element | `Link4D`, a function to G |
| a four-click square loop and its mismatch | a plaquette and its holonomy | the plaquette of `wilsonBoltzmann4D` |
| the Damping Dial and its notches | the coupling β | the argument `β` |
| the Total Wave-Intensity Meter | the partition function | the normaliser of `ymExpect4D` |
| a Calm box | a cold box | `swapDefect4D … ≤ 1/80` |
| the Seam Switch | the centre twist | [ ] |
| two-for-one sub-clicks in 2×2×2×2 blocks | a rung of the ladder | `rungN`, the read schedules |
| the notch per doubling | the one-loop step | `su2OneLoopStep`, `oneLoopLine` |
| upside-down pockets and their cushion | large-field regions and their collar | [ ] |
| the steep self-centering bowl | the midpoint convexity of the chart density | [ ] (root 852) |
| outer rim pickups | observables at fixed physical marks | [ ] |
| 16/16 = 1 | the tie of four dimensions | [ ] |

## Appendix D. The dates of the root lines

10-27: 1–47 · 10-28: 48–66 · 11-03: 67–70 · 11-12: 71 · 11-13: 72–88 · 11-14: 89–119 · 11-16: 120–183 · 11-17: 184–327 · 11-18: 328–401 · 11-19: 402–446 · 11-20: 447–470 · 11-21: 471–536 · 11-22: 537–550 · 11-23: 551–585 · 11-24: 586–603 · 11-25: 604–624 · 11-26: 625–648 · 11-27: 649–656 · 11-28: 657–658 · 11-29: 659–672 · 11-30: 673 · 12-01: 674–743 · 12-02: 744–751 · 12-03: 752–784 · 12-04: 785–791 · 12-05: 792–805 · 12-06: 806–826 · 12-07: 827–874 · 12-08: 875–965 · 12-09: 966–1023 · 12-10: 1024–1176 · 12-11: 1177–1258 · 12-12: 1259–1262. (Read by `git blame` of `LEAN/aperanton/Aperanton.lean` at this page's HEAD; a module's file can be older than its root line.) Before the root file: the two repositories beside the working directory (`III-Yang_Mills`; `III-Yang_Mills-the-proof`, its `THE-PROOF/` steps and `OPEN/the-standing.md` of 2026-11-01 to 11-03).

## Appendix E. Where the Yang–Mills work is, by folder

- **`LEAN/aperanton/Aperanton/`**: the library. By family: the foundations (roots 1–66: transfer, Perron, strong coupling, two dimensions, the tori); the four-dimensional model and the first welds (71–119); the slice and Osterwalder–Schrader modules (`Slice…`, `OS…`, 120–327 and through imports); the specification (`ClaySpec…`, `ClayMillenniumSpec4D`, `ClayCompleteJaffeWittenTarget4D`, 381–401); the campaign of 11-19 (402–446); the groups (474, 555); the crossing (626, 680, 701, 796–826); the ultraviolet statements (875–965); the finish-line family (961–1260); the one-loop reading (1246–1262).
- **`LEAN/aperanton/Probes/`**: one folder per module, the axioms probe and the forged probes.
- **`LEAN/ExothenYM/`, `LEAN/CertKernel/`**: the cross-examination of an outside claim; the kernel of certificates.
- **`DOCS/`**: the specification page; the two plan pages; the crossing campaign; the three `UNB` pages; the reading log; the slope page; ΚΛΙΤΥΣ and its addendum; the record of 2026-11-18; the standing, the coalescence, the far shore, the register from memory; the four ΑΠΕΡΑΝΤΟΝ pages; the pages of the campaign of 11-18/19 named in Steps 7, 53; the pages of the organs of the canon's T-839 to T-858.
- **`STDLIB/build/aperanton/`**: instruments and records. By prefix: `unb_*` (the crossing); `uvc_*`, `uv_*`, `swarm_uv3_*` (the ultraviolet statements); `mc_*`, `clay_jw_complete/` (the four clauses); `bp_*`, `w2_*`, `w3_*`, `w4_*` (the campaign of 11-18/19); `lie_*`, `classical_sp_spin_work/`, `exceptional_work/`, `univcover_4d_work/` (the groups); `q*_work/` (the quotient and twist statements); `mut_*` (mutation controls); `a1_diag/`, `a2_diag/`, `logslope/` (measured rows); `readlog_2026-11-22/` (the reading log's instruments and sieve); `brain_2026-11-25/` (a ledger of passes and its samplers); `claim_map/`; `census_2026-11-18/`, `census_2026-11-25/`, `scour2026-11-18/`; `exothen2/` (the unification: `unify/hand_20261209/`, `unify/hand_20261210b/`, `unify/land_*`, `unify/repair_*`, `unify/w2a_…` to `w4b1_…`, `msg/`).
- **`STDLIB/scripts/`**: `aperanton_*` instruments and gates; `anexaleipton_gate.sh`.
- **`app/`**: the Claim Map's application.
- **`EXPORT/`**: `ym4d_mass_gap.iii.cert`.
- **`STDLIB/data/paraggelma/`**: the memory register; the pointer note of 2026-12-12 on where each requirement is held.
- **Beside the working directory**: `Desktop/III-Yang_Mills`, `Desktop/III-Yang_Mills-the-proof`.

## Changes of this page

- **2026-12-12 12:21 EST (HEAD `30965e19a2`).** Step 1, *Source*: the three theorems of the library whose conclusion is the Clay statements themselves, each from one premise (roots 600, 625, 687), and the two implications between the statements, are named; the finish-line family is described as what it concludes (the grounded structure and the gap of one group); `groundedYangMills4DCore_nonempty` is named as a term of the core alone. Step 4, C4.c: the theorems that refuse the trivial core are named. Steps 22, 23, 24, 25 and 63: the records they cite are tables of the library since root 1263 (`30965e19a2`), and the items name its statements; section 0.2 says what holding a record in the library means.
- **2026-12-12 13:52 EST (HEAD `9154bbb62d`).** The page says "the working directory", "III" or "folder" where it said "tree" (seven places). Steps 63 and 68, *Source*: the Claim Map's tab of records and its two tensors are named (`app/lib/material.mjs`, `app/lib/tensor.mjs`): for each table and measurement, the files that copy it and whether a root holds it.
- **2026-12-12 17:40 EST (HEAD `989c37ac14`).** Step 1, *Source*: the theory with its gap, and the complete theory, FROM ONE cold faithful two-loop schedule are named (`ERF22`, `ERF27` of root 1260, entered 16:37 and 17:34 EST at commits `3f038d591d` and `989c37ac14`), with the welds they rest on (`groundedGap_of_subExpMGF_fourLayer_at`, `clayComplete4D_of_subExpMGF_fourLayer_at`); the gap statements of roots 1150 and 1260 ask simple connectivity no longer. Step 23, D23.e: the statement of root 1263 is named `sigScan_near_twoLoop` (it was `sigTree_near_twoLoop`; the module was made again by its generator, eight lines, no number). No item of the page is ticked by these entries: K1.a to K1.c take a theorem with no hypothesis.
- **2026-12-12 18:10 EST (HEAD `160f2979e3`).** Step 1, *Source*: `clayStatements4D_of_one_cold_schedule_per_group` (`ERF28`) is named, the two statements of the target from one cold schedule for each group; root 625's weld asks the same three statements along every cold schedule. No item of the page is ticked by it.
