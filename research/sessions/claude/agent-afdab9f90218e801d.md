# Archived public research responses

Status: historical session record. Statements, proposed proofs, numerical prices and claims of successful checks are preserved as the session reported them. Inclusion does not certify them. Later corrections and the current PROGRESS.md take precedence. Only public assistant text was extracted; tool traffic, private reasoning, credentials and unrelated replies are excluded. Local source links are normalized where possible. Original message digests are recorded before link normalization.

Provider: claude  
Session: `agent-afdab9f90218e801d`  
Public research responses: 1  
First retained response: 2026-11-22T06:50:53.704Z  
Last retained response: 2026-11-22T06:50:53.704Z

---

## Response 1 · 2026-11-22T06:50:53.704Z

Original response SHA-256: `be4033e52ce78c38ecdcdc46e2b45d3cfb97b5049e3c2b6773b38b72bab23c1f`

I fixed every proof except two that sit inside `def` bodies. Both of those fixes change only proof fields, and I put the original text of both back as your rule requires. So the module does **not** build as the file now stands. With the two patches below it builds clean.

## 1. Final Lake line and counts
- **File as it stands (originals restored), run ending 01:49:17:** `LAKE LINE FOR IntraBlockFibreWeld4D:` is empty (not built), `CB_RC=2`, `warning or error lines naming IntraBlockFibreWeld4D: 5`. Two are errors, at 145:10 (`nonTreeCellEquiv`) and 1006:32 (`sliceCellEquiv`). Three are `declaration uses sorry` warnings at 1161, 1188 and 1432. Each of those three lines is a `simp only [..., sliceCellEquiv, ...]` that unfolds the error-recovered `sliceCellEquiv`.
- **With the two patches in point 4, run ending 01:47:01:** `✔ [9448/9448] Built Aperanton.IntraBlockFibreWeld4D (49s)`, `warning or error lines naming IntraBlockFibreWeld4D: 0`. That exact file is saved at `C:\Users\EDWINB~1\AppData\Local\Temp\claude\b1290948f4f507ed\83db4330-2da1-416d-8e3f-027fb3b4da8e\scratchpad\IntraBlockFibreWeld4D.patched.lean`, with its log `patched.log.txt` in the same folder.

## 2. Proofs changed
Three causes account for most of the breakage:
- `simp` and `rw` lemmas about `Fin.cons` cannot fire on `Site4D (coarseSliceBox …)`. A test confirmed it: `by simp` fails on `Fin.cons t y 0 = t` there, while `rfl` works. I replaced those steps with `change`/`rfl` steps and `Function.update` lemmas.
- Some `unfold` calls ran in an order that left one side folded.
- Deprecated `dif_pos`/`dif_neg`/`if_pos`/`if_neg` → `dite_eq_left`/`dite_eq_right`/`ite_eq_left`/`ite_eq_right`.

By declaration:
- `shiftSite4D_blockSite4D_cell`: `Pi.add_apply` was missing, so `(x ρ + 1).val` never appeared; one unused simp argument.
- `extendTreeZero_blockSite4D_eq_cellVal`, `cellVal_single_eq_zero_of_site_ne`: deprecated names only.
- `cellPlaqCurl_eq_sum_coeff`, `cellStapledAvg_eq_sum_coeff`: unfold order; the sum-swap shapes did not match.
- `quadFormMat_nonTreeHessMat_eq`: the `simp_rw`/`conv` sum-swap script made no progress; rewritten through product-index sums and a helper.
- `quadFormMat_nonTreeHessMat_eq_fine`: `Fintype.sum_equiv` with a pattern lambda got stuck on a typeclass problem; now uses `Equiv.sum_comp`.
- `cellEnergySq_sum_and_shift`: a higher-order `rw [← sum_prod_type]` failed, and `simp` could not rewrite a dependent `update`.
- `nonTreeHessMat_plaq_sum_ub`: the bound as written was not enough. The proof bounded each of the two shifted energies by the full Σν separately (factor 8 where 4 is needed); I added the pair bound with `Finset.sum_pair`.
- `site_offset_zero_one_of_three`: dependent `update`; `split_ifs` on an unreduced lambda.
- `cellVal_single_shift_vec`: argument direction of `Pi.single_eq_of_ne`.
- `nonTreeSliceHessMat_time_shift`, `nonTreeSliceHessMat_zero_outside_nnStep`, `shiftSite4D_cons_eq`, `cellVal_cons_nnStep_indep`, `cellPlaqCoeff_cons_indep_M`, `cellStapledCoeff_cons_indep_M`, `nonTreeSliceHessMat_sum_two_slices`, `nonTreeSliceHessMat_nnStep_eq_M4`: the `Fin.cons`/`coarseSliceBox` problem above.
- `zmod_intCast_inj_on_nnStepSet`: `omega` does not handle `|·|`, and `.abs_right` does not exist; now uses the divisor witness.
- `nonTreeSliceHessMat_entry_of_nnStep`: `decide` on a goal with free variables, and a `field_simp; ring` script; rewritten case by case.
- `nonTreeSliceHessMat_eq_cyclicLocalMat`: the final `simp`.
- `eigenvalues_cyclicLocalMat_le_of_quad_bounds`: `mul_diagonal` instead of `diagonal_mul`; the order of the `abs_le` rewrites.
- `quadFormMat_eq_dotProduct_mulVec_weld`: unfolding `mulVec` produced an ill-typed term.
- `quadFormMat_smul_add_one`: unknown constant `Matrix.smul_mulVec_assoc`, now `Matrix.smul_mulVec`; `congr` depth.
- `nonTreeCyclicLocalMat_hermitian_and_eigenvalues_le`: Hermitian part now via `Matrix.IsHermitian.ext`.
- `doubled_cover_nonTreeHess_log_det_diff_le`: a `let` in `hbase` blocked rewriting, and `subst` was applied to an equation between two non-variables.
- `nonTreeHess_log_det_error_tendsto_zero`: `nlinarith` failure; a `mul_comm` reversed `exp_mul`; the last calc step did not match the `16·L⁴·C` form of `quartic_mul_exp_neg_tendsto_zero`.
- `simpleLie_curved_nonTreeHess_log_det_diff_le`, `exists_L_wrap_min_aux`: `lieDimOf` not in scope (see point 6).
- `integral_comp_orthogonal_mulVec`, `dotProduct_orthogonal_mulVec` (parse error `↓` inside `simp_rw`), `gaussian_multidim_integral_eq_det`, `concrete_nonTreeHess_bochner_swap_le`: lemma arguments, and Fubini now through `integral_fintype_prod_volume_eq_prod` / `…_volume_eq_pow` (the `volume` forms).
- `single_box_additive_peierls_partition_eq`: `∫ B_base` and `Z_base` are equal by definition but not syntactically; closed with `rfl` and `linear_combination`.

## 3. Helper lemmas added (both `private`)
- `quad_sum_sq_aux {I K} [Fintype I] [Fintype K] (φ : I → ℝ) (c : K → I → ℝ) : (∑ i, ∑ j, φ i * (∑ k, c k i * c k j) * φ j) = ∑ k, (∑ i, φ i * c k i) ^ 2`
- `det_nonTreeHess_add_mass_congr {N₁ N₂} [∀ μ, NeZero (N₁ μ)] [∀ μ, NeZero (N₂ μ)] (h : N₁ = N₂) (a β m : ℝ) : (β • nonTreeHessMat N₁ a + m • 1).det = (β • nonTreeHessMat N₂ a + m • 1).det`

## 4. Declarations not proved as written
No theorem statement is false; every theorem in the file is proved. The two failures are proof terms inside `def` bodies. The data fields (`toFun` and the data part of `invFun`) are untouched in both. Whether to accept the patches is your call.

- **`nonTreeCellEquiv`**
  - **Error 145:10:** `rw [← hb]` finds no `(↑w).1` in the goal `↑w ∈ treeLinkFinset`, where `hb : blockSite4D q.1 q.2 = (↑w).1`.
  - **Patch:** replace the two lines `rw [← hb]` / `exact (blockSite4D_mem_treeLinkFinset_iff hNf q.1 q.2 w.1.2).mpr ht)⟩)` with `have hmem := (blockSite4D_mem_treeLinkFinset_iff hNf q.1 q.2 w.1.2).mpr ht` / `rw [hb] at hmem` / `exact hmem)⟩)`.
  - **`left_inv` also needs patching.** Once `invFun` elaborates, `ext` splits the site component pointwise and both `change` patterns fail. Replacement body:
    ```
    have h := (blockSiteEquiv hNf).symm_apply_apply (x, k.1.1)
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    apply Prod.ext
    · exact h1
    · apply Subtype.ext
      apply Prod.ext
      · exact h2
      · rfl
    ```
- **`sliceCellEquiv`**
  - **Error 1006:32:** `ext` makes a fourth goal that the three `rfl` do not reach: `case snd.snd.snd ⊢ ↑(↑((fun q ↦ …) ((fun p ↦ …) (…))).2.2).2 = ↑(↑(…).2.2).2`.
  - **Patch:** `ext <;> rfl`.

**While these two stand, the closing theorems are not sorry-free.** Their proofs reach the error-recovered `sliceCellEquiv` through `nonTreeSliceHessMat`. With the patches they are.

## 5. No statement changed
I ran a `gawk` extraction of every theorem/lemma header up to `:=` and every def/abbrev/instance/structure block, on both the snapshot and the final file, and diffed them. The only differences are:
- the two private helpers in point 3;
- the two local instances in point 6;
- the `lieDimOf` renames in point 6, with line breaks added where the qualified name made lines too long.

The context lines (`open`, `import`, `set_option`, `namespace`, `end`, `section`) are identical to the snapshot. The file contains no `sorry`, `admit`, `axiom` or `native_decide` (only in the header comment), and no new `set_option`. No line exceeds 100 characters and none has trailing spaces.

## 6. Renames in statements and changed context lines
- **Rename:** `lieDimOf` → `PerturbativeUVDriftCone4D.lieDimOf`. It is the same object, an ℕ-valued `def` at `LEAN/aperanton/Aperanton/PerturbativeUVDriftCone4D.lean:151`, namespace `Aperanton.PerturbativeUVDriftCone4D`, which this file never opened. It changes in the statements of `simpleLie_curved_nonTreeHess_log_det_diff_le`, `exists_L_wrap_min_aux` and `L_wrap_min_ge_512_and_gauss_wrap_le`.
- **Added `local instance instNeZeroCoarseSliceBoxZero (M L_c) [NeZero M] : NeZero (coarseSliceBox M L_c 0) := ⟨NeZero.ne M⟩`.** With it, the original body `Fin.cases inferInstance …` of `instNeZeroCoarseSliceBox` elaborates unchanged.
- **Added `local instance instDecidableEqSliceIdx (M L_c) : DecidableEq (ZMod M × SpatialCellNonTree L_c) := instDecidableEqProd`.**
  - `#synth` found `DecidableEq` for `ZMod 4`, `CellNonTreeIdx`, `Fin 3 → ZMod 6`, `SpatialCellNonTree 3`, `ZMod 4 × CellNonTreeIdx` and `ZMod 4 × (Fin 3 → ZMod 6)`. It **failed** on `ZMod 4 × SpatialCellNonTree 3`. I did not establish why.
  - The body of `nonTreeCyclicStepBlock` is unchanged, but it only elaborates because of this instance. So do the statements that use `(1 : Matrix (ZMod M × SpatialCellNonTree L_c) …)` or `.det`.
  - Being local, it is not visible to `DressedBlockedTheory4D`, which imports this module, so that file cannot synthesize the instance on its own. No other file in `Aperanton/` uses either new name.

## 7. Closing theorems: what they take and conclude
- **`doubled_cover_nonTreeHess_log_det_diff_le`**
  - Takes: `{L_c : ℕ} [NeZero L_c] (hLc : 3 ≤ L_c) (d_G : ℕ) {a β m : ℝ} (ha : 0 < a) (hβ : 0 < β) (hm : 0 ≤ m)`.
  - No open statement among the hypotheses.
  - Concludes: both `(β • nonTreeHessMat (boxHalf4D/boxFull4D L_c) a + m • 1).det` are positive, and `|d_G·(2(−½ log det_half) − (−½ log det_full))| ≤ 784·d_G·L_c³·q^{L_c}/(1−q)` with `q = nonTreeContractionFactor a`.
- **`concrete_nonTreeHess_bochner_swap_le`**
  - Takes the same hypotheses as above. No open statement.
  - Concludes: both `nonTreeBochnerGaussZ` integrals are positive, and `|2 log Z_half − log Z_full|` is at most the same bound.
  - These Z are explicit Gaussian integrals, not the Yang–Mills measure.
- **`gaussian_multidim_integral_eq_det`**
  - Takes: `{I} [Fintype I] [DecidableEq I] (Q : Matrix I I ℝ) (hQ : Q.IsHermitian) {c_min : ℝ} (hc : 0 < c_min) (hcoerc : ∀ v, c_min * ∑ i, (v i)^2 ≤ quadFormMat Q v)`.
  - No open statement.
  - Concludes: `0 < Q.det`, the Gaussian weight is integrable, and `multidimGaussZ Q = √(2π)^{card I} / √(Q.det)`.
- **`peierls_additive_dressedSwapDefect4D_bridge`**
  - Takes:
    - group structure: `G` with `[Group][TopologicalSpace][IsTopologicalGroup][CompactSpace][T2Space][SecondCountableTopology][MeasurableSpace][BorelSpace]`;
    - weights: `hs : Continuous s`, `β c_rect`, `[NeZero L_cur]`, `hPh_cont`, `hPf_cont`, continuity of `K_base_h`, `R_wrap_h`, `K_base_f`, `R_wrap_f`, and `hz_half : 0 < z_half`;
    - decomposition: `hPh_eq : ∀ U, P_half U = z_half * dressedBoltzmann4D s β c_rect (K_base_h + R_wrap_h) U + E_lf_h U`, and `hPf_eq` the same with `z_half ^ 2`;
    - wrap bounds: `hRw_h_bd : ∀ U, |R_wrap_h U| ≤ 1/2560`, `hRw_f_bd : ∀ V, |R_wrap_f V| ≤ 1/1280`;
    - remainder bounds: `hElf_h_bd : |∫ E_lf_h| ≤ (1/5120)·(z_half · dressedPartition4D … half)`, `hElf_f_bd : |∫ E_lf_f| ≤ (1/2560)·(z_half² · dressedPartition4D … full)`.
  - **Open statements taken as hypotheses:** the small/large-field decomposition (`hPh_eq`, `hPf_eq`), the wrap remainder bounds (`hRw_h_bd`, `hRw_f_bd`) and the large-field remainder bounds (`hElf_h_bd`, `hElf_f_bd`). Nothing in this file supplies them for any concrete weight.
  - Concludes: there are constants `c_h`, `c_f` with `|c_h| ≤ 1/2560` and `|c_f| ≤ 1/1280`, the shifted wraps are continuous with `|R_wrap_h + c_h| ≤ 1/640` and `|R_wrap_f + c_f| ≤ 2/640`, and `pairDefect ⟨P_half, P_full, …⟩` equals `dressedSwapDefect4D` with the shifted kernels. It is an exact identity, not a bound on the defect.

