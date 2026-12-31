# Archived public research responses

Status: historical session record. Statements, proposed proofs, numerical prices and claims of successful checks are preserved as the session reported them. Inclusion does not certify them. Later corrections and the current PROGRESS.md take precedence. Only public assistant text was extracted; tool traffic, private reasoning, credentials and unrelated replies are excluded. Local source links are normalized where possible. Original message digests are recorded before link normalization.

Provider: claude  
Session: `agent-a90cb941ff5f8a552`  
Public research responses: 3  
First retained response: 2026-11-22T11:06:59.656Z  
Last retained response: 2026-11-22T12:16:17.874Z

---

## Response 1 · 2026-11-22T11:06:59.656Z

Original response SHA-256: `763984774fe4c4d766839aaf86e037295990d65a87948420db57cec6e0f9fce5`

The module `LEAN/aperanton/Aperanton/IntraBlockHessianDecay4D.lean` builds clean under Lake with 27 of the 35 declarations; 8 are out. Five are out because `cellInfDist`'s body does not elaborate. Three are proved but out because the linter warns on their statements as written.

**Kernel computations (counted before compiling):**
- There is no `decide +kernel` and no `native_decide`.
- `card_nnBoxOffsets4D`: `decide` on `nnStepSet.card = 3`, a 3-element `Finset ℤ`, a few dozen steps.
- `exists_toron_zero_mode_at_a_zero`: `decide` on `hk_nat`, a filter over `Finset.univ : Finset CellNonTreeIdx`. That set has 49 elements, picked from 64 candidates in `(Fin 4 → Bool) × Fin 4` by `isCellTreeLink`; the filter keeps 8. About 10^4 steps.
- `norm_num` on small numbers only: the `min` with 1/46208, 3472, 3969·3472 = 13780368, 3^4 = 81, and the signs of 1/12, 5/2 and 1/2.
- The largest Lean memory I saw during my compiles was about 9 GB, never past 16 GB. I started a compile only when no `lean.exe` was running; other Lean jobs were seen between my runs, and the slot lock queued my runs behind them. After your message, every scratch compile went through `runlean_exo2_cap.sh`.

**1. Final Lake line.** `✔ [9449/9449] Built Aperanton.IntraBlockHessianDecay4D (23s)`, `BUILD CB_RC=0`, and 0 warning or error lines name the module (END 06:05:47). The capped scratch compile of the same text (`Part7.lean`, byte-identical) gave `LEAN_RC=0 errors=0 warnings=0` with the Mathlib lint set.

**2. The 35 declarations.**

In the module (27), each statement identical to its draft up to whitespace and line breaks, checked by an extractor:
- `condStepSite_blockSite4D_false`, `cyclicCoordDist_self`, `cyclicCoordDist_symm`, `cyclicCoordDist_triangle`, `cyclicCoordDist_add_nnStep_le_one`, `card_nnBoxOffsets4D` (all private)
- definitions `cyclicCoordDist`, `nonTreeOffDiagCap`, `nonTreeCTRate`, `SmallCube`
- `nonTreeCTRate_pos`, `nonTreeHessMat_offDiag_row_col_le`, `exists_toron_zero_mode_at_a_zero`, `brascampLieb_centered_interval_le`, `brascampLieb_interval_var_le`
- `concrete_nonTree_smallField_and_peierls_swapDefect_le`, `stapledStepBound_of_concrete_nonTreeHess_decomp`, `su2_and_e8_nonTreeHess_landmarks`
- `quadFormMat_eq_dotProduct_mulVec`, `quadFormMat_symm_complete_square`, `gaussian_one_dim_odd_eq_zero`, `integrable_mul_exp_neg_sq`, `gaussian_one_dim_second_moment` (all private)
- `gaussian_multidim_mgf_eq`, `gaussian_multidim_two_point_eq_inv`, `holley_stroock_var_le`, `anharmonic_interval_brascampLieb_var_le`

Private and public match the drafts.

Out (8): `cellInfDist`, `cellInfDist_pseudometric`, `nonTreeHessMat_range_one`, `nonTreeHessMat_inv_exp_decay`, `concrete_nonTree_bochner_two_point_exp_decay`, `abs_symm_entry_le_of_quad_bounds`, `measurableSet_smallCube`, `gaussian_multidim_smallCube_ratio_ge`.

Qualified-name replacements: none. `lieDimOf` resolves through `open Aperanton.PerturbativeUVDriftCone4D (lieDimOf)`; it has exactly one definition, at `PerturbativeUVDriftCone4D.lean:151`.

Every library name the statements use was checked for its defining site. All have one, except `SU2Group`, which is also defined in `PeterWeylCompletenessSU2.lean`; the build reported no ambiguity. The definitions the drafts declared themselves and the library already holds (`CellNonTreeIdx`, `nnBoxOffsets4D`, `nonTreeHessMat`, `nonTreeUpperConst`, `nonTreeContractionFactor`, `nonTreeCellTerm`, `isCellTreeLink`, `multidimGaussZ`) have the same text in `IntraBlockFibreWeld4D`.

Nothing from `IntraBlockFibreWeld4D` is redeclared. One name also exists elsewhere: `condStepSite_blockSite4D_false` is also a private lemma in `DressedBlockedTheory4D.lean`, which this module does not import.

**3. Private helpers added.**
- Thirteen copies of private lemmas of `IntraBlockFibreWeld4D`, statements identical to the originals apart from the suffix `_hd` (checked by comparison):
  - `shiftSite4D_blockSite4D_cell`, `cellVal_linear`, `cellPlaqCurl_eq_sum_coeff`, `cellVal_single_eq_zero_of_site_ne`, `shiftCellSite_mem_pair`
  - `cellPlaqCoeff_eq_zero_unless`, `cellFwdTrans_single_eq_zero_of_ne`, `cellStapledCoeff_eq_zero_unless`, `site_offset_zero_one_of_three`
  - `exists_nnOffset_of_nonTreeCellTerm_ne_zero`, `nonTreeHessMat_eq_zero_unless_nnOffset`, `dotProduct_orthogonal_mulVec`, `quadFormMat_mulVec_spectral`
- New helpers, which copy nothing:
  - `bilin_single_hd [Fintype I] [DecidableEq I] (H) (i j) (s t) : ∑ p, ∑ r, (Pi.single i s : I → ℝ) p * H p r * (Pi.single j t : I → ℝ) r = s * t * H i j`
  - `quadFormMat_single_hd : quadFormMat H (Pi.single i s) = s ^ 2 * H i i`
  - `quadFormMat_single_add_hd : quadFormMat H (Pi.single i s + Pi.single j t) = s ^ 2 * H i i + s * t * H i j + t * s * H j i + t ^ 2 * H j j`
  - `sum_sq_single_hd : ∑ k, ((Pi.single i s : I → ℝ) k) ^ 2 = s ^ 2`
  - `sum_sq_single_add_hd (hij : i ≠ j) (s t) : ∑ k, ((Pi.single i s + Pi.single j t : I → ℝ) k) ^ 2 = s ^ 2 + t ^ 2`
  - `abs_entry_le_of_quad_bounds_hd`: this is **not a copy**. It is the removed `abs_symm_entry_le_of_quad_bounds` without `[DecidableEq I]`, with `classical` in the proof.
  - `nonTreeOffDiagCap_pos_hd {a} (ha : 0 < a) : 0 < nonTreeOffDiagCap a`
  - `integrable_gauss_moments_hd {c} (hc : 0 < c)`: `exp(-(1/2)·c·t²)`, `t·exp(…)` and `t·t·exp(…)` are each integrable.

**4. Declarations taken out.**
- `def cellInfDist (Nc : Fin 4 → ℕ) (i j : Site4D Nc × CellNonTreeIdx) : ℝ := ((Finset.univ.sup fun μ : Fin 4 ↦ cyclicCoordDist (Nc μ) (i.1 μ).val (j.1 μ).val) : ℝ)`
  - Error, verbatim: `error(lean.synthInstanceFailed): failed to synthesize instance of type class OrderBot ℝ` (Part1 283:4).
  - The type ascription forces `Finset.sup` over ℝ, which has no bottom, so no lawful instance exists. There is no remaining goal: the definition does not elaborate.
- Its four dependents are **not proved**. Their statements name `cellInfDist`, so they were never compiled against it:
  - `cellInfDist_pseudometric {Nc} [∀ μ, NeZero (Nc μ)] : (∀ i, cellInfDist Nc i i = 0) ∧ (∀ i j, cellInfDist Nc i j = cellInfDist Nc j i) ∧ (∀ i j k, cellInfDist Nc i k ≤ cellInfDist Nc i j + cellInfDist Nc j k)`
  - `nonTreeHessMat_range_one {Nc} [∀ μ, NeZero (Nc μ)] (a : ℝ) (i j) (hgt : 1 < cellInfDist Nc i j) : nonTreeHessMat Nc a i j = 0`
  - `nonTreeHessMat_inv_exp_decay {Nc} [∀ μ, NeZero (Nc μ)] {a β : ℝ} (ha : 0 < a) (hβ : 0 < β) : IsUnit (β • nonTreeHessMat Nc a).det ∧ ∀ x y, |(β • nonTreeHessMat Nc a)⁻¹ x y| ≤ (2 / (β * nonTreeCoercivityConst a)) * Real.exp (-nonTreeCTRate a * cellInfDist Nc x y)`
  - `concrete_nonTree_bochner_two_point_exp_decay {Nc} [∀ μ, NeZero (Nc μ)] {a β : ℝ} (ha : 0 < a) (hβ : 0 < β) (x y) : let Q := β • nonTreeHessMat Nc a; 0 < multidimGaussZ Q ∧ (∫ v, v x * v y * Real.exp (-(1/2:ℝ) * quadFormMat Q v)) / multidimGaussZ Q = Q⁻¹ x y ∧ |(…) / multidimGaussZ Q| ≤ (2 / (β * nonTreeCoercivityConst a)) * Real.exp (-nonTreeCTRate a * cellInfDist Nc x y)`
- `abs_symm_entry_le_of_quad_bounds {I} [Fintype I] [DecidableEq I] {H} (hH : H.IsHermitian) {M} (hM : 0 ≤ M) (hlo : ∀ v, 0 ≤ quadFormMat H v) (hhi : ∀ v, quadFormMat H v ≤ M * ∑ k, (v k)^2) (i j : I) : |H i j| ≤ M`
  - Proved: it compiled in Part1 with no error. No remaining goal.
  - Reason it is out: `does not use the following hypothesis in its type: [DecidableEq I] (#3)` (`unusedDecidableInType`). Zero warnings and no extra `set_option` cannot both hold with this statement.
- `measurableSet_smallCube (I : Type*) [Fintype I] (r : ℝ) : MeasurableSet (SmallCube I r)`
  - Proved, no remaining goal. Reason out: `unusedFintypeInType` on `[Fintype I] (#2)`.
- `gaussian_multidim_smallCube_ratio_ge`, the full draft statement (lines 604–610 of the Gaussian draft), with `[DecidableEq I]`:
  - Proved, no remaining goal. Reason out: `unusedDecidableInType` on `[DecidableEq I] (#3)`.
  - Its compiled proof uses a helper `gaussian_tilt_integrable_hd`, which exists only in the witness.
  - Evidence for both: `Witness3.lean` gave `LEAN_RC=0 errors=0 warnings=2`, and the two warnings are exactly these.
  - The compiled text is in `repair_IntraBlockHessianDecay4D/scratch/w_measurable2.txt`, `w_tilt2.txt`, `w_smallcube2.txt` and `Witness3.lean`, if you want to restore them and accept the warnings.

**5. Imports and opens.**
- Imports: `Aperanton.IntraBlockFibreWeld4D`, `SmallFieldBrascampLiebFibre4D`, `ToronRigidityAndGraphCombesThomas4D`, `UVMultiscalePolymerDescent4D`, `OneLoopBackgroundDetShift4D`, `CovariantStapledBlockGauge4D`, `GradedBridgeReduction4D`.
  - All seven are in `Aperanton.lean`; this module is not.
  - The build has no Built or Replayed line for `DressedBlockedTheory4D` or `UVEntranceTwoLoopMatch4D`.
- Opens:
  - `Filter Set Topology MeasureTheory Matrix Finset`
  - `Aperanton`, `Aperanton.LatticeGaugeModel4D`, `Aperanton.ClayYangMillsDefs`
  - `CompactSimpleGaugeData4D`, `SimpleLieMatrixReduction4D`, `SimpleLieKillingCasimir4D`, `SimpleLieSharpRateAndE8Group4D`
  - `CovariantSoftBlockStep4D`, `CovariantStapledBlockGauge4D`, `PolymerSoftBlockAndCovariantWalsh4D`, `OneLoopBackgroundDetShift4D`, `SmallFieldBrascampLiebFibre4D`, `ToronRigidityAndGraphCombesThomas4D`, `UVMultiscalePolymerDescent4D`, `BalabanMultiscaleDescent4D`
  - `DressedBlockedTheory4D`: a namespace open (it is the namespace of `IntraBlockFibreWeld4D`), not an import of that module.
  - `PerturbativeUVDriftCone4D (lieDimOf)`
- The opens are a superset of the first draft's. Of the second draft's opens, `Real` and four namespaces are not opened here; none of the in-module statements uses a bare `exp`, `log`, `sqrt` or `pi`.
- Then `noncomputable section`. The only option is `set_option autoImplicit false`.

**6. Hypotheses of the two welds, in order.**
- `concrete_nonTree_smallField_and_peierls_swapDefect_le`:
  - `G` with its eight instances, `L : IsCompactConnectedSimpleLieGroup G`, `hδ : 0 < δ`.
  - Then `∃ C_peierls, 0 < C_peierls ∧ ∀`, with, in order:
    1. `3 ≤ L_c`, `0 < a`, `1 ≤ β`, `0 ≤ m`
    2. `8·L_c⁴·C_peierls·exp(-(δ/2)β) ≤ 1/2`
    3. `2·short_h = short_f`
    4. `|long_h| ≤ 8·L_c⁴·C_rem·exp(-κL_c)` and `|long_f| ≤ 16·L_c⁴·C_rem·exp(-κL_c)`
    5. the half-box equation: log of the small-field integral `= -(lieDimOf G L)·(1/2)·log det(β•nonTreeHessMat + m•1) + short_h + long_h`
    6. the same equation for the full box
  - Conclusion: a bound on `swapDefect4D` by three terms: `784·dim·L_c³·q^L_c/(1-q)` (with `q = nonTreeContractionFactor a`), the remainder `32·L_c⁴·C_rem·exp(-κ·L_c)`, and the Peierls term `32·L_c⁴·C_peierls·exp(-(δ/2)·β)`.
- `stapledStepBound_of_concrete_nonTreeHess_decomp`:
  - `G` with its instances, `hLc : 3 ≤ L_c`, `d_G`, `hs`, `ha₀`, `hβ`, `hm`
  - `r_h`, `r_f`, `R_wind_h`, `R_wind_f`, then `hrh_cont`, `hrf_cont`, `hwh_cont`, `hwf_cont`
  - `hRh_decomp`, `hRf_decomp`, `hrh_cov`, `hrf_cov`, `hloc_diff`, `hwind_h`, `hwind_f`
  - Conclusion: `StapledStepBound G s (a₀*β) b β (16·L_c⁴·ε_loc + 3·(ε_wind + 784·d_G·L_c³·q^L_c/(1-q))) L_c`.

**7. Other files and git state.**
- No other file changed, and I ran no git command that writes.
- The two drafts are last modified 2026-11-21 at 14:08 and 14:45, before this session.
- `git status --porcelain` shows no change to `Aperanton.lean` or to any tracked module; the new module is untracked.
- No existing module, probe, page or script was edited.
- What I created:
  - the module;
  - the scratch files under `STDLIB/build/aperanton/exothen2/unify/repair_IntraBlockHessianDecay4D/` (Part1–7, Witness, Witness2, Witness3, their `.out` and `.log.txt` files, `build.out`, and `scratch/`);
  - `repair_IntraBlockHessianDecay4D.log.txt`;
  - Lake's build artifacts for the new module;
  - three temporary files in the session scratchpad: `dpriv.txt`, `mpriv.txt`, `stmts27.txt`.
- The only edit not needed for the build was a section header: "…and the decay of the inverse" became "The entry bound and the off-diagonal cap", because that theorem is out. The capped compile and the Lake build above were rerun on that final text.

---

## Response 2 · 2026-11-22T11:43:45.904Z

Original response SHA-256: `7c7278e138bd55a7f4731982053fbbd065ce185dcab26248b6037a4431c2e015`

All 35 declarations are now in `LEAN/aperanton/Aperanton/IntraBlockHessianDecay4D.lean`, and the module builds under Lake with no warning and no error. One instruction could not be followed as written: `measurableSet_smallCube` carries `[Countable I]` instead of no binder, because the lemma without one is false.

**Lake line and END.**
- `✔ [9449/9449] Built Aperanton.IntraBlockHessianDecay4D (23s)`, with 0 warning or error lines naming the module.
- `BUILD CB_RC=0`, lock taken 06:42:17, `END 06:42:59`.
- This is the one Lake build of this round. Its output is appended to `repair_IntraBlockHessianDecay4D.log.txt` after a marker line `=== round 2026-11-22 (eight declarations restored, text Part8) 06:42:17`.
- Before it, the capped scratch compile of the same text gave `Part8.lean LEAN_RC=0 errors=0 warnings=0 cap_mb=20000` at 06:37:21, on the first attempt.

**The text.** `git hash-object` gives `b8ae11eb1e64f01cf078818c017328051e3dd46d`; it has 1850 lines.

**The 35 declarations of 14.4.** All are present, each defined exactly once. The file holds 57 declarations: the 35 plus 22 private helpers.

**The eight as compiled.**
1. `cellInfDist`, exactly as in 21.2:
   `def cellInfDist (Nc : Fin 4 → ℕ) (i j : Site4D Nc × CellNonTreeIdx) : ℝ := ((Finset.univ.sup fun μ : Fin 4 ↦ cyclicCoordDist (Nc μ) (i.1 μ).val (j.1 μ).val : ℕ) : ℝ)`
2. `cellInfDist_pseudometric`, `nonTreeHessMat_range_one` and `nonTreeHessMat_inv_exp_decay`: statements identical to the first draft up to whitespace. None of the four statements that name `cellInfDist` turned out false.
3. `concrete_nonTree_bochner_two_point_exp_decay`: identical to the second draft up to whitespace.
4. In `nonTreeHessMat_inv_exp_decay` and the two-point theorem, only the line break before `Real.exp (-nonTreeCTRate a * cellInfDist Nc x y)` moved, to keep lines within 100 characters.
5. `gaussian_multidim_smallCube_ratio_ge`: the second draft's statement minus `[DecidableEq I]`, with nothing else changed (checked). The proof opens `classical`.
6. `private lemma abs_symm_entry_le_of_quad_bounds {I : Type*} [Fintype I] {H : Matrix I I ℝ} (hH : H.IsHermitian) {M : ℝ} (hM : 0 ≤ M) (hlo : ∀ v : I → ℝ, 0 ≤ quadFormMat H v) (hhi : ∀ v : I → ℝ, quadFormMat H v ≤ M * (∑ k : I, (v k) ^ 2)) (i j : I) : |H i j| ≤ M`. This is the earlier helper renamed to the draft's name, without `[DecidableEq I]`.
7. `private lemma measurableSet_smallCube (I : Type*) [Countable I] (r : ℝ) : MeasurableSet (SmallCube I r)`.
   - With no binder the statement is false. The σ-algebra on `I → ℝ` is the product one, and its measurable sets depend on only countably many coordinates.
   - For uncountable `I` and `r ≥ 0` the cube depends on every coordinate. For example, `I = ℝ`, `r = 0` gives the singleton `{0}`, which is not measurable.
   - The proof also needs countability, both for `MeasurableSet.iInter` and for `Pi.opensMeasurableSpace`.
   - `Countable` is a Prop-valued class, so the linter does not flag it. The only caller, which has `[Fintype I]`, supplies it through `Finite`.
8. The section header is restored: "The entry bound, the off-diagonal cap and the decay of the inverse".

**Diff of the 27 earlier statements against `fbcd774140`: empty.** `Part7.lean` has that hash and 1525 lines. I compared the raw lines of all 27 statements, 245 lines in all, with no normalisation; there are 0 differences.

**`decide` count.** The new part has no `decide` at all; `nonTreeHessMat_inv_exp_decay` and the two-point theorem contain none. The module still has two, both unchanged:
- `nnStepSet.card = 3`, over 3 integers;
- `hk_nat`, a filter over the 49 elements of `CellNonTreeIdx`, picked from 64 candidates; the filter keeps 8.

**Private helpers added this round.**
- `quadFormMat_smul_hd (A : Matrix I I ℝ) (c : ℝ) (v : I → ℝ) : quadFormMat (c • A) v = c * quadFormMat A v`. It is new, and replaces the landed private `quadFormMat_smul_add_one` in two proofs.
- `gaussian_tilt_integrable_hd`, the compiled witness text unchanged.
- `abs_entry_le_of_quad_bounds_hd` no longer exists under that name; it became item 6.

**Repairs to the proofs.**
- `positivity` on the opaque constants was replaced by `nonTreeOffDiagCap_pos_hd` and `add_pos`/`div_pos`.
- The draft's `field_simp; ring` was replaced by a `ring` identity followed by `div_self`.
- The ℕ-to-ℝ casts go through `Nat.cast_le`, `Finset.sup_le`, `Finset.le_sup`, `Finset.sup_congr` and `exact_mod_cast`.

**Memory.** None of my processes went above 12 GB; the highest reading was 8,979 MB, during the Lake build. The only reading above 12 GB was 13,786 MB at 05:40:58, from someone else's scratch compile of `ExceptionalCompactLieGroups4D` (pid 21276), during the earlier round.

**Other changes.**
- I also updated the module docstring paragraph to name the restored contents; it is prose only.
- Besides this module, I wrote only scratch files under `repair_IntraBlockHessianDecay4D/`: `Part8.lean`, its `.out` and log, `build.out` (rewritten by the build), and `scratch/rawstmt.awk` with its `old_*`/`new_*` extracts.
- I appended to the log file, and Lake wrote its artifacts for this module.
- `git status` shows only the untracked module and `Pending/`. I made no change to git state and stopped no process.

---

## Response 3 · 2026-11-22T12:16:17.874Z

Original response SHA-256: `1239a7ea7d2f89af765f3ef4eb104f9436ff9f3481d87a44bdf7dbfab8de2057`

The probe ends `LEAN_RC=0` with no warning, and each of the four controls ends `LEAN_RC=1` with exactly one error, a type mismatch at the bent term. That is in the last run, `land_ibhd1.log.txt`, on the module text `bdf2b094a4` (1878 lines, the one with your new header). The text was unchanged before the build, after it and at the end.

**Lines of `land_ibhd1.log.txt`**
- `TEXT IntraBlockHessianDecay4D bdf2b094a4 lines=1878 HEAD=2e9757386d 2026-11-22 07:08:48`
- `LAKE LINE FOR IntraBlockHessianDecay4D: ✔ [9449/9449] Built Aperanton.IntraBlockHessianDecay4D (28s)`, with 0 warning or error lines naming the module, `BUILD CB_RC=0`, and the build's `END 07:11:00`.
- `Probe: LEAN_RC=0 errors=0 warnings=0`
- `Forged1: LEAN_RC=1 errors=1 warnings=0 first: 67:72 error: Application type mismatch: The argument`
- `Forged2: LEAN_RC=1 errors=1 warnings=0 first: 34:31 error: Application type mismatch: The argument`
- `Forged3: LEAN_RC=1 errors=1 warnings=0 first: 38:73 error: Application type mismatch: The argument`
- `Forged4: LEAN_RC=1 errors=1 warnings=0 first: 24:2 error: Type mismatch`
- `AXIOM FILE: 22 names`; then `AXIOMS: 'depends on axioms'=21 'does not depend on any axioms'=1 errors=0 sorryAx=0 LEAN_RC=0`.
  - 21 declarations depend on `[propext, Classical.choice, Quot.sound]`.
  - The one that depends on no axiom is `cyclicCoordDist`.
- `TEXT AT THE END bdf2b094a4`, `END 07:15:42`.

**The controls' errors, in full, from their `.out` files**
- **Forged1** (`67:72`), the half-box identity on the integral against `linkHaar4D`, with `1/3` where the theorem asks `1/2`:
  `Application type mismatch: The argument hZ_h_bad has type Real.log (∫ (V : Link4D (boxHalf4D L_c) → G), coarseBoltzmannSmallField G L.carrier.wilsonPlaq L.repDim δ (a * β) β V ∂linkHaar4D G (boxHalf4D L_c)) = -↑(lieDimOf G L) * (1 / 3) * Real.log (β • nonTreeHessMat (boxHalf4D L_c) a + m • 1).det + short_h + long_h but is expected to have type Real.log (…same integral…) = -↑(lieDimOf G L) * (1 / 2) * Real.log (β • nonTreeHessMat (boxHalf4D L_c) a + m • 1).det + short_h + long_h in the application hb hLc ha hβ hm hhalf hlift hlong_h hlong_f hZ_h_bad`
- **Forged2** (`34:31`): `Application type mismatch: The argument ha has type 0 ≤ a but is expected to have type 0 < a in the application nonTreeHessMat_inv_exp_decay ha`
- **Forged3** (`38:73`): `Application type mismatch: The argument hconv_bad has type ∀ (x : ℝ), 0 ≤ u'' x but is expected to have type ∀ (x : ℝ), c_bl ≤ u'' x in the application brascampLieb_interval_var_le hab hc_bl hu hu' hu'' hf hf' hdu hdu' hdf hconv_bad`
- **Forged4** (`24:2`): `Type mismatch (su2_and_e8_nonTreeHess_landmarks le_rfl one_pos).right.right.left has type nonTreeOffDiagCap 1 = 13780368 but is expected to have type nonTreeOffDiagCap 1 = 13780369`

**`K1` to `K7` as compiled** (namespace `Aperanton.IntraBlockHessianDecay4DProbe`, each with a docstring)
- **K1** `k1_cyclic_distance_values_and_cell_pseudometric (Nc) [∀ μ, NeZero (Nc μ)]`:
  - `cyclicCoordDist 5 0 4 = 1 ∧ cyclicCoordDist 6 1 4 = 3 ∧ cyclicCoordDist 7 2 2 = 0`;
  - and, for all cells, `cellInfDist Nc i i = 0`, `cellInfDist Nc i j = cellInfDist Nc j i`, and `cellInfDist Nc i k ≤ cellInfDist Nc i j + cellInfDist Nc j k`;
  - proved by three `decide`s and `cellInfDist_pseudometric`.
- **K2** `k2_constants_at_unit_sharpness`: `nonTreeCoercivityConst 1 = 1 / 46208 ∧ nonTreeUpperConst 1 = 3472 ∧ nonTreeOffDiagCap 1 = 13780368 ∧ 0 < nonTreeCTRate 1`, from the landmarks theorem at `L_c = 3`, `β = 1`, and `nonTreeCTRate_pos`.
- **K3** `k3_degenerate_at_zero_and_decay_at_one_two (Nc) [∀ μ, NeZero (Nc μ)]`:
  - `(nonTreeHessMat Nc 0).det = 0`;
  - `IsUnit ((2 : ℝ) • nonTreeHessMat Nc 1).det`;
  - `∀ x y, |((2 : ℝ) • nonTreeHessMat Nc 1)⁻¹ x y| ≤ 46208 * Real.exp (-nonTreeCTRate 1 * cellInfDist Nc x y)`.
- **K4** `k4_two_point_of_the_identity_on_fin_two`: `∫ v : Fin 2 → ℝ, v 0 * v 1 * Real.exp (-(1 / 2 : ℝ) * quadFormMat (1 : Matrix (Fin 2) (Fin 2) ℝ) v) = 0`.
- **K5** has two theorems:
  - `k5_variance_of_x_on_the_unit_interval`: with `Z := ∫ x in 0..1, exp (-(x^2/2))` and `μ := (∫ x in 0..1, x * exp (-(x^2/2))) / Z`, `0 < Z ∧ (∫ x in 0..1, (x - μ)^2 * exp (-(x^2/2))) / Z ≤ 1`.
  - `k5_anharmonic_variance_on_the_unit_interval`:
    - with `μ_int := volume.restrict (Ioc 0 1)`, `w₂ x := exp (-(x^2/2) - sin x)`, `Z₂ := ∫ x, w₂ x ∂μ_int` and `m₂ := (∫ x, x * w₂ x ∂μ_int) / Z₂`;
    - `0 < Z₂ ∧ (∫ x, (x - m₂)^2 * w₂ x ∂μ_int) / Z₂ ≤ Real.exp 2`.
- **K6** `k6_swap_defect_bound_at_its_hypotheses`:
  - takes every hypothesis of `concrete_nonTree_smallField_and_peierls_swapDefect_le` as a binder;
  - concludes `∃ C_peierls, 0 < C_peierls ∧ (8 L_c⁴ C_peierls exp (-(δ/2)β) ≤ 1/2 → swapDefect4D … ≤ …)`, with the theorem's three-term bound.
- **K7** `k7_stapled_step_bound_at_its_hypotheses`: every hypothesis of `stapledStepBound_of_concrete_nonTreeHess_decomp` as a binder, with its `StapledStepBound` conclusion.

**Known answers restated.** None was false and none needed rule 3. Three are worded more concretely than in 14.6, and none is weaker:
- K3 states the decay bound with its constant worked out: `2 / (2 · (1/46208)) = 46208`.
- K5's "at most the mean of 1" is stated as `≤ 1`, with that mean computed in the proof.
- The anharmonic case is stated as `≤ Real.exp 2`, which is `exp (2·1) · 1` with the mean of 1 computed.

**Counts.** The probe enumerates no sites or cells. Its only `decide`s are the three small `cyclicCoordDist` values and `(0 : Fin 2) ≠ 1`.

**Memory.** None of my Lean processes went above 12 GB. The highest reading was 8,848 MB, during the landing build at 07:10:48.

**What changed.** The five files are in `LEAN/aperanton/Probes/UNB/IntraBlockHessianDecay4D/`, with their `.out` files beside them. Outside that directory I wrote only the run outputs:
- `land_ibhd1.log.txt`
- the probe's scratch log `probe_IntraBlockHessianDecay4D.log.txt`
- the output directory `land_IntraBlockHessianDecay4D/`, which holds `land.out`, `build.out` and the axiom files
- Lake's build artifacts

I did not edit the module, make any change to git state, or stop any process.

