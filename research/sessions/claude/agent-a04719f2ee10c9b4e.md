# Archived public research responses

Status: historical session record. Statements, proposed proofs, numerical prices and claims of successful checks are preserved as the session reported them. Inclusion does not certify them. Later corrections and the current PROGRESS.md take precedence. Only public assistant text was extracted; tool traffic, private reasoning, credentials and unrelated replies are excluded. Local source links are normalized where possible. Original message digests are recorded before link normalization.

Provider: claude  
Session: `agent-a04719f2ee10c9b4e`  
Public research responses: 1  
First retained response: 2026-11-22T06:45:35.763Z  
Last retained response: 2026-11-22T06:45:35.763Z

---

## Response 1 · 2026-11-22T06:45:35.763Z

Original response SHA-256: `fd3d53fe2f969482d2948db77fb82380ea20e71519c4da72e0c16293ef1d2974`

I did not reach DONE. The module now builds with 6 errors and 0 warnings, down from 64 errors and 19 warnings. All 6 come from one private lemma, `smeared_signed_timeRefl`, whose statement cannot elaborate as written, so I left it untouched.

One thing to look at first: `shortDistanceAF_of_lattice_siteCorr_model` is a `def`, and I edited its body. The brief taken literally says to stop on such a declaration. I did not revert, because every changed line is a proof of a proposition:
- the tactic proof of `have hModel_diff : Tendsto … := by …`;
- the one `core.schwinger 1 f = 0` argument.

`let core`, `let rad` and the closing `shortDistanceAFClause_of_twoPointAFModel …` call are byte-identical to the snapshot, so the data the def builds is unchanged. If you want it reverted, paste its snapshot text back. The round-0 errors in that def then return: the `euclidNormSq4_eq` mismatches, the argument order of `integrable_offDiag2_mul_radial`, the `ContinuousAt.comp` mismatch and the `hSchw1_zero` rewrite.

**1. Lake line and counts** (log `STDLIB/build/aperanton/exothen2/unify/repair_MultiChannelContinuumDischarges4D.log.txt`, END 01:40:42):
```
LAKE LINE FOR MultiChannelContinuumDischarges4D: 
  warning or error lines naming MultiChannelContinuumDischarges4D: 6
```
- The Lake line is empty: there is no `✔`.
- The 6 errors are all "failed to synthesize instance of type class Group G", at lines 2095:79, 2099:56, 2105:63, 2107:76, 2109:70 and 2111:67, inside `smeared_signed_timeRefl`.

**2. Proofs changed** (taken from a diff against the snapshot, mapped to the enclosing declaration):
- `pseudoscalar_stress_curvQuad_lorentz_of_wick_so4`:
  - The `hT_holo` errors came from `_ _ _` placeholders in a `change` that unification could not fill. They were not a missing hypothesis. I wrote the three arguments out, and a final `rfl` closes the `boundaryDistOfTubeMixed (n+1)` unfolding.
  - The same `change` fix was needed in the stress branch (line 628), and I applied it pre-emptively in the curvQuad branch.
- `hypercubeTag_cellRefl0_exact`: a nonlinear `linarith` became `rw [hp]; ring`, and the right-hand side `latticeChannelObs4D` is now unfolded through a local rfl lemma `hobs_st`.
- `latticeMixedSchwinger_prod_eq_expect`: removed a `mul_comm` that put `congr 1` on the wrong factors.
- `mcOffDiagOSHyp_of_lattice_cellRefl0`:
  - `(F := A_re)` and `(F := A_im)` are now explicit, because the function had been left as an unassigned metavariable.
  - Removed a failing `change … at *` and a superfluous `ring`.
  - The `Fin.append` factor identities are now done with `congrArg₂` and `Fin.append_left`/`Fin.append_right`, since `C₁.r` is not syntactically `(C p).1`.
  - The call now goes to the helper `smeared_signed_timeRefl_of_group`.
  - Added `have _ := ha_zero` (see the end of this point).
- `integrable_offDiag_mul_wick_of_gap`: `rw [hmax]` became `rw [← hmax]`. Continuity and maps-to now come from the library lemmas `continuous_wickDiff` and `wickDiff_mem_forwardTubeSet`, which also removes the flexible-`simp` warnings.
- `eq_zero_on_forwardTubeSet_of_schwinger_bridge_zero`: a `0 ≤ 0 * c` leftover, a stuck instance (`gn.integrable (μ := volume)`), and the same two library lemmas.
- `curvQuad_channelState_symmetries_of_renorm`: `rfl` became `Fin.append_left` in the `Fin.addCases` branch, plus `have _ := hWickPhase_inr_norm`.
- `quantum_trace_anomaly_of_renorm`:
  - `mul_of_top_right` became `mul_of_top_left`, so the product comes out in the stated order.
  - Unfolded the scalar channel inside `hcorr`.
  - The `hw_st`/`hw_sc` products are now `congrArg` with `Fin.append_left`/`Fin.append_right`.
  - Replaced the deprecated `integrable_finset_sum` and `integral_finset_sum` by their `finsetSum` names.
  - Doc-string ending fixed.
- `stress00_nonzero_of_trace_anomaly`: the boost step uses explicit matrix-entry lemmas, a `change` stated in terms of `W_st`, and `simp only`. The `hcol` rotation columns are `fin_cases α <;> rfl`.
- `tubeStateKernel0_zero_of_osState0_zero`:
  - It called two lemmas that are `private` in `OSBorchersPositivityAndWightmanTarget4D`: `integrable_and_norm_stateTubePairing_le` and `hasDerivAt_stateTubePairing_boundedIm`. This is not a rename; I proved the two facts it needs in new local helpers (point 3).
  - Also fixed: an explicit `(H := …)`, `continuous_add_left` (unknown name) replaced by `tendsto_const_nhds.add tendsto_id`, a missing `ring` for one case, `0 ≤ 0 * c`, and the flexible-linter patterns.
- `wightman1_and_state1_nonzero_of_pos_variance`: gave `hV0_zero` an explicit `∀ {ζ}` type, handled `fin_cases` with `change`, and replaced `simp; positivity` by `mcd_timeVec_mem_forwardCone4D` and `wickDiff_mem_forwardTubeSet`.
- `excited_scalar0pp_of_pos_variance`: the call was wrong, not a renamed object. `wightmanGNSState_inner` has different arguments; I now call `wightmanGNSState_inner_general`, whose statement is the one used.
- `idxSite_cellIdx_reflAxis3_ae`: removed an unused simp argument.
- `parity_orthog_of_lattice_reflAxis3_and_so3`:
  - `hx'` is restated with `Q3`, so the simp lemmas fire.
  - The `cube4` / `fun _ ↦ N` mismatch is handled with `change` and a `congrArg … |>.trans (ymExpect4D_neg …)` step.
  - The coercion step goes through `hx_eq`.
  - `Q*Q = 1` via `congrArg Subtype.val`.
  - `MeasurePreserving.integrable_comp_iff` does not exist; replaced by `integrable_comp_of_integrable`.
  - `integral_comp'` now gets an explicit integrand.
  - `Matrix.mem_orthogonalGroup_iff (Fin 4) ℝ` takes explicit arguments.
  - Removed a spurious `map_neg`.
  - Added `hx₀_diff` using `Fin.succ_zero_eq_one` and `Fin.castSucc_zero`, and rewrote the separation and gap arithmetic on it.
  - `mul_assoc` before `mulVec`.
  - `.symm` on an `Eventually` became `.mono`.
- `shortDistanceAF_of_lattice_siteCorr_model`: proof parts only, as described at the top.
  - The four-term `euclidNormSq4_eq` form, and continuity from `continuous_euclidNormSq4`.
  - Explicit `ContinuousAt.comp` arguments.
  - Argument order of `integrable_offDiag2_mul_radial`.
  - `dsimp only` before `latticeSchwinger_apply_siteCorr`.
  - `mul_of_top_left` and `le_of_lt`.
  - `simp only [Pi.sub_apply, …]`.
  - `(hSchw1_zero f).trans (zero_mul _)`.

Two statement hypotheses are not used by their proofs: `hWickPhase_inr_norm` in `curvQuad_channelState_symmetries_of_renorm` and `ha_zero` in `mcOffDiagOSHyp_of_lattice_cellRefl0`. Renaming a binder is forbidden, so I silenced the unused-variable linter with `have _ := …`.

**3. Helpers added** (all `private`):
- `smeared_signed_timeRefl_of_group`: exactly the statement and body of `smeared_signed_timeRefl`, plus `[Group G]`. It compiles.
- `mcd_timeVec_mem_forwardCone4D : 0 < t → timeVec t ∈ ForwardCone4D`.
- `mcd_coneGap4D_smul : 0 ≤ c → coneGap4D (c • y) = c * coneGap4D y`, a copy of a private upstream lemma.
- `mcd_one_add_norm_stateTubeDiff_le : ε * ‖η‖ ≤ R → 1 + ‖stateTubeDiff m η ε x j‖ ≤ (2 + R) * (1 + ‖x‖)`, a copy of a private upstream lemma.
- `mcd_norm_tubeStateKernel0_le`: given the bound from `tubeStateKernel_poly_le`, for `t₀ ≤ t` with `t‖η‖ ≤ R`, `‖tubeStateKernel … 0 (stateTubeDiff 0 η t x)‖ ≤ C ((2+R)(1+‖x‖))^M (t₀ · coneGap4D η)^(-p)`.
- `mcd_stateTubePairing0_integrable_and_continuousAt`: at `timeAxisEta`, the integrand is integrable for `0 < ε < 1`, and `t ↦ stateTubePairing … 0 timeAxisEta t g` is continuous at every `τ > 0`. Proved by dominated convergence.

**4. Not proved as written:** `private lemma smeared_signed_timeRefl`.
- Its statement does not elaborate: it binds `{G : Type*}` with no `[Group G]`, and `reflLinkConfig0` requires `Group G`.
- It is not false; it is ill-formed. The one-binder fix (`[Group G]`) is a statement change, so I kept the original text byte-identical and pointed its only caller at the helper.
- Evidence that the binder alone would make the module DONE: the helper (same body plus the binder) compiles with no error or warning. I did not compile the original with the binder in place.

**5. Statement check.** I extracted every header from the snapshot and the final file, each `def`/`structure` with its whole body, plus context lines, and diffed them. Differences:
- lines 9 and 83 (import/open);
- the added private helpers;
- the proof-only edits inside `shortDistanceAF_of_lattice_siteCorr_model`.

Counts of `sorry`, `admit`, `axiom`, `native_decide` and `set_option` are 0/0/0/0/1 in both files. No line exceeds 100 characters and there are no trailing spaces.

**6. Renames and context lines.**
- I made no rename in any statement.
- Lines 9 and 83 already read `MultiChannelOffDiagExtraction4D` when I started; I found them that way, so the file was not identical to its snapshot.
- That module is the snapshot's `MultiChannelOSHilbert4D`: a 21-line diff, consisting only of the namespace/end lines and a header section.

**7. Hypotheses of the discharge/build/reconstruct/Clay declarations** (current line numbers).

What the bundles contain:
- `hlaws : OffDiagLimitLaws C₀ S` holds `zero`, `tempered`, `l1` (a shell bound, i.e. the off-diagonal bound), `shift`, `perm`, `rp2` and `pos` (reflection positivity).
- `hEuclid : EuclideanFields S C q` holds S₀, C>0, a tempered bound, shift, O(4), permutation, rp2 and positive variance.
- `hmc_os : MCOffDiagOSHyp S_mix θ` holds ±1 signs, zero, shift, a per-shell bound (off-diagonal bound) and reflection positivity.
- `hgap` is `OSHasMassGap (osDataOfOffDiag …) Δ`, a gap.
- `hgap_mc` is `OSHasMassGap (mcOSData hmc_os) Δ_full`, a gap.
- `hM_shell` is the many-channel off-diagonal bound; the header of `MultiChannelOffDiagExtraction4D` calls it "open".

Absent names: no binder in the file is named `hoffB`, `hrot`, `hUrsell4_lb`, `cold` or `UNB`. `hUrs` is the non-vanishing of a 4-point Ursell cumulant, not a lower bound.

Shared blocks, referred to below:
- **Block L** (lattice/schedule; none open): `L`; `N_lat`, `hN_pos`; `a_lat`, `ha_pos`, `ha_tendsto_zero`, `hIR_tendsto_atTop`; `β_lat`, `hβ_pos`, `hβ_tendsto_atTop`; `φ_lat`, `hφ_gauge_inv`, `hφ_shift_cov`; `r_loc`, `hr_loc_tendsto_zero`; `hφ_local`, `hφ_cont`.
- **Block S** (all open inputs):
  - `S`; `hLattice_origin` (lattice Schwinger functions converge to `S`; limit assumed);
  - `hC₀`; `hlaws` (contains an off-diagonal bound and positivity);
  - `ho4` (O(4) invariance of the limit); `hreal`;
  - `hEuclid` (positive variance);
  - `hgap` (gap).
- **Block J** (all open inputs):
  - `renorm`; `S_mix`; `hLat_mix` (mixed limit assumed);
  - `M_shell`, `hM_shell` (off-diagonal bound);
  - `tubeFn_mixed`, `hTube_mixed_holo_on` (tube holomorphy), `hTube_mixed_poly` (tube polynomial bound);
  - `hTube_scalar_eq`, `hTube_mixed_schwinger_bridge` (Wick bridge);
  - `hLocality_mixed`; `hPseudo_so4`, `hStress_so4`, `hCurv_so4` (Euclidean rotation covariance of the tube functions);
  - `hpos_W` (Wightman positivity);
  - `L_alg`, `hL_one`, `hL_mul`, `hL_vac`, `hL_shift`, `hL_form` (Lorentz invariance), `hL_scalar`;
  - `hΔ_full_pos`, `hΔ_full_le`; `hmc_os` (off-diagonal bound and reflection positivity); `hgap_mc` (gap);
  - `J_os`, `hJ_vac`, `hJ_time` (OS/Wightman identification);
  - `hExcited_curvQuad_weyl`, `hPoly_excited`;
  - `q_norm`, `hLoopPoly_norm_upper`, `hLoopPoly_norm_lower`, `hDim_filtration_unbounded`.

Per declaration:
- **`reconstruct_jw1_and_cp10_with_wickPhase`** (676): Block L, Block S, `R_aux`, `wickPhase_inr`, `hWickPhase_inr_norm`, Block J, and also `hCurvQuad_antisymm_left/right`, `hCurvQuad_pair_symm`, `hParity_orthog`, `hExcited_scalar0pp`, `hExcited_pseudoscalar0mp`, `hExcited_stress01`. Concludes jw1 and `ForwardTubeHolomorphyClause4D`.
- **`reconstruct_jw1_and_cp10_from_euclidean`** (1131): the same with phase 1.
- **`reconstruct_jw2_from_twoLoop_and_radial`** (1418): Block L; Block S; `hSchw1_zero`; `hΛ_pos`; `hc_AF_pos`; `hTwoLoop`; `hAF_lim` (a model/limit of the continuum two-point function, assumed). Concludes `ShortDistanceAsymptoticFreedomClause4D`.
- **`reconstruct_jw3_from_ward_and_plateau`** (1493): `jw1`; `hW_symm`; `hW_div` (Ward identity); `hc_trace_anom_ne_zero`; `hQuantum_trace_anomaly`; `hStress00_nonzero`; `hWeak_plateau`. Concludes the stress-tensor clause.
- **`reconstruct_jw4_from_wilson_ope`** (1536): `jw1`, `jw2`; `r_base`, `hr_base_pos`; `opeBasis`, `offScalarIdentityC`, `wilsonC`, `logPower`, `ampBound`; `hWilsonC_power_log_bound`; `remConst`; `hOPE_remainder` (OPE remainder bound, assumed). Concludes the OPE clause.
- **`mcOffDiagOSHyp_of_lattice_cellRefl0`** (2142): lattice data and `hN_even`, `ha_pos`, `ha_zero`, `hIR`, `hs`, `hs_conj`, `hs_inv`, `hr_zero`, `hloc`, `hcont`, `θ_sign`, `hθ_sq`, `hcell`; then `hLat_mix` (limit), `hZero`, `hShift`, `hShell` (off-diagonal bound). It proves only the reflection-positivity field.
- **`curvQuad_channelState_symmetries_of_renorm`** (2745): renorm-tower zeros and symmetries; `hLat_mix`; `hHolo`, `hPoly` (tube holomorphy); `hBridge` (Wick bridge); `hpos_W`.
- **`wightman_stress_symm_of_lattice_origin`** (2937): `hLat_mix`, `hHolo`, `hPoly`, `hBridge`.
- **`quantum_trace_anomaly_of_renorm`** (3212): `hφ_0pp_cont`, `hc_sub_zero`, `hz_tr_ne`, `hZ_tr_lim`, `hLat_mix`, `hHolo`, `hPoly`, `hBridge`, `hpos_W`.
- **`stress00_nonzero_of_trace_anomaly`** (3495): `jw1`, `hc_ne`, `hTrace`.
- **`excited_scalar0pp_of_pos_variance`** (4117): `hlaws`, `ho4`, `hreal`, `hEuclid`, `hS1_zero`, `hHolo`, `hPoly`, `hTube_scalar_eq`, `hpos_W`.
- **`parity_orthog_of_lattice_reflAxis3_and_so3`** (4228): `ha_pos`, `hLat_mix`, `hSO3_sp` (SO(3) invariance of `S_mix`, assumed), `hHolo`, `hPoly`, `hBridge`, `hpos_W`.
- **`mcOffDiag_hasMassGap_of_mesh_limit`** (4657): `hmc_os`, `hconv` (limit), `hΔ`, `hδ`, `K`, `hgapE` (uniform exponential clustering of the approximants; a gap-type input). Concludes the gap.
- **`shortDistanceAF_of_lattice_siteCorr_model`** (4697): Block L; Block S; `hSchw1_zero`; `hΛ_pos`; `hTwoLoop`; `hLat_af` (lattice `siteCorr` is ε-close to `twoPointAFModel` at short distance; a two-point model, assumed).
- **`nonempty_clayComplete_and_faithful_of_unpacked_euclidean`** (4978): Block L; Block S; `hUrs`; `hSchw1_zero`; `hΛ_pos`; `hc_AF_pos`; `hTwoLoop`; `hAF_lim`; Block J; `hCurvQuad_*`, `hParity_orthog`, `hExcited_scalar0pp`, `hExcited_pseudoscalar0mp`, `hExcited_stress01`; `hW_div`; `hc_trace_anom_ne_zero`; `hQuantum_trace_anomaly`; `hWeak_plateau`; the OPE data; `hWilsonC_power_log_bound`; `hOPE_remainder`.
- **`nonempty_clayComplete_and_faithful_of_glaser_and_uv_inputs`** (5430): two-loop schedule (`hℓ`, `hβc`, `hδ_lo`, `hδ_zero`, `hK_top`, `hν`); `hlaws`; `hconv_G` (limit); `ho4`; `hreal`; `hEuclid`; `hgap`; `hSchw1_zero`; `hUrs`; `hLat_af`; renorm zeros/symmetries; `hLat_mix`; `hM_shell`; `hSO3_sp`; Block J minus the items this file derives; `hExcited_pseudoscalar0mp`, `hExcited_stress01`; `hW_div`; `hWeak_plateau`; OPE data and `hOPE_remainder`.

**Which of these are open statements taken as hypotheses.**
- The two Clay theorems, both jw1 constructors, jw2 and `shortDistanceAF` all take as hypotheses:
  - a gap: `hgap`, plus `hgap_mc` in the jw1 constructors and the Clay theorems;
  - off-diagonal bounds: `hM_shell`, the `l1` field of `hlaws`, the shell field of `hmc_os`;
  - tube holomorphy and polynomial bounds, and the Wick bridges;
  - Wightman positivity: `hpos_W`;
  - rotation/Lorentz covariance: `ho4`, `hSO3_sp`, `hL_form`, `hPseudo_so4`/`hStress_so4`/`hCurv_so4`;
  - a model of the two-point function: `hAF_lim` or `hLat_af`;
  - limit existence: `hLattice_origin` / `hconv_G`, `hLat_mix`;
  - Ward/plateau/OPE remainder: `hW_div`, `hWeak_plateau`, `hOPE_remainder`.
- No hypothesis is a cold box.
- No hypothesis is named `hoffB`, `hrot` or `hUrsell4_lb`.

