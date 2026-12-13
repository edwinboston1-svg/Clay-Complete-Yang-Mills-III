/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVSourceCarryingCumulantAndCoarseBox4D
import Aperanton.UVContractibleAxialGaugeAndPyramidCollar4D
import Aperanton.UVSourceCarryingRGAndWeylO4Weld4D
import Aperanton.LayerReflInstances4D

/-!
# Free-Gaussian Linear-Field Cumulant Vanishing (`κ₄ = 0`), Unconditional 4D O'Neill Orbit-Space
Curvature Lower Bound (`K_M ≥ (3 / 64) ‖[X, Y]‖_F²`), Contractible Axial-Comb Curvature Bridge,
and Rate-Free / Logarithmic-Rate Master Continuum Weld
(`Aperanton.UVNonAbelianCumulantSeparationAndLogWeld4D`)

Serves `DOCS/III-COVARIANT-STAPLED-HESSIAN-AND-CONTINUUM-WALLS-4D-PREREGISTRATION.md`,
Section 42, rows `UNCS1`–`UNCS5` (staked strictly prior to placing this file in `LEAN/`,
commit `ddd228aea0`).

`W = 0` on classical polarization of Gaussian moments (Isserlis / Wick 1918), O'Neill Riemannian
submersion curvature / Babelon–Viallet orbit-space curvature (1966 / 1979), axial comb gauge
fixing, and elementary logarithmic asymptotics; the 4D Lean 4 formalization, the universal
`β`-free `K_M ≥ (3 / 64) ‖[X, Y]‖_F²` lower bound from `‖D_U^* D_U‖ ≤ 16`, and the unified
rate-free / logarithmic-rate master continuum weld are proved here with zero `sorry`, zero custom
`axiom`, and zero `native_decide`.

## What this file holds

* **`UNCS1` (`multidim_gauss_linear_pair_and_four_eq`,
  `multidim_gauss_linear_cumulant4_eq_zero`, `nonGaussian_separation_of_abs_cumulant4_pos`,
  `flat_gaussian_endpoint_obstructed_by_cumulant4_and_b0_pos`):**
  Proves via 2-term and 8-term signed polarization applied to `UPSW2`
  (`multidim_gauss_even_linear_moment_eq`) that for every finite index type `I`, every symmetric
  coercive `Q : Matrix I I ℝ`, and all linear forms `ℓ : Fin 4 → I → ℝ`:
  1. `gaussFullExpect Q (fun v ↦ dotProduct (ℓ i) v * dotProduct (ℓ j) v) =
      dotProduct (ℓ i) (Q⁻¹.mulVec (ℓ j))`;
  2. `gaussFullExpect Q (fun v ↦ ∏ r : Fin 4, dotProduct (ℓ r) v) =
      C 0 1 * C 2 3 + C 0 2 * C 1 3 + C 0 3 * C 1 2`;
  3. `gaussFullCumulant4 Q (fun r v ↦ dotProduct (ℓ r) v) = 0` identically;
  4. Any 4-point observable law whose connected fourth cumulant satisfies `|κ₄| ≥ δ > 0`
     (such as `UCPB2a`'s `16 * N_g * Tr > 0` quadratic field-strength cumulant or `USCC5`'s
     semicircle Haar `-1`) cannot match the 2- and 4-point expectations of any centered
     multidimensional Gaussian linear field.
* **`UNCS2` (`matCommC`, `oneillAd`, `oneillCovDiff4D`, `oneillCovLap4D`, `oneillVertBracket4D`,
  `oneillCurvForm4D`, `oneillCovLap4D_quadForm_eq_and_le_sixteen`,
  `oneillCurvForm4D_ge_three_div_64_of_lap_eq`, `oneillCurvForm4D_eq_zero_of_comm`,
  `plaq_bch_commutator_vs_abelian_zero`):**
  Constructs the intrinsic 4D lattice covariant difference `oneillCovDiff4D` (`D_U`) and adjoint
  Laplacian `oneillCovLap4D` (`M_FP(U) = D_U^* D_U`) for any `ContUnitaryRep G d` on any 4D torus
  `Site4D N`, and proves **unconditionally for every link configuration `U` and every `β`** (with
  **zero `β`-uniform lower gap assumption on `M_FP(U)`**, respecting `Reading Log §60.6(a),(d)`):
  1. Exact self-adjointness and universal operator upper bound
     `0 ≤ ∑ x, frobInner (ξ x) (oneillCovLap4D R U ξ x) ≤ 16 * ∑ x, frobNorm (ξ x) ^ 2`;
  2. **Unconditional O'Neill Orbit-Space Curvature Lower Bound:** for every vertical field `v`
     (in particular `v := oneillVertBracket4D X Y`) and every solution `oneillCovLap4D R U ζ = v`,
     `oneillCurvForm4D v ζ := (3 / 4) * ∑ x, frobInner (v x) (ζ x) ≥ (3 / 64) * ∑ x, ‖v x‖_F²`;
  3. Exact abelian vanishing (`∀ x μ, matCommC (X (x, μ)) (Y (x, μ)) = 0 → oneillCurvForm4D = 0`)
     contrasted with an explicit `SU2Group` alternating-wave non-Abelian solution `(U = 1, X, Y,
     ζ)` on `cube4 2` satisfying `oneillCovLap4D su2FundRep 1 ζ = oneillVertBracket4D X Y` with
     `oneillCurvForm4D = 24 ≥ 6 > 0`;
  4. Exact algebraic second-order plaquette commutator identity contrasting commuting `U(1)`
     generators (`0`) against `SU(2)` `(i σ₁, i σ₂)` (`-2 a² i σ₃ ≠ 0`).
* **`UNCS3` (`plaqCubeCellField_boxAxialGauge4D_eq_and_frob_le`,
  `boxAxialGauge4D_smallField_frob_ball_of_plaq_bound`):**
  Welds `UCPC1` (`boxAxialGauge4D_plaqLadder_deficit_and_frob_le`) with `plaqCubeCellField`
  gauge invariance (`plaqCubeCellField_gauge_inv_of_conj`) on any contractible box `R_b + 1 < M`
  with **zero `[SimplyConnectedSpace G]` hypothesis**: proves exact invariance of
  `plaqCubeCellField`, `centred`, `faithfulRescaledCubeField`, `wilsonAction4D`, and
  `wilsonBoltzmann4D` under `boxAxialGauge4D U z₀`, proves the sharp plaque count bound
  `(boxPlaqs4D M R_b z₀).card ≤ 6 * (R_b + 1) ^ 4`, and derives the explicit Frobenius small-field
  ball `frobNorm (R.ρ (boxAxialGauge4D U z₀ (x, μ)) - 1) ^ 2 ≤ 36 * R_b * (R_b + 1) ^ 4 * ε_p`
  whenever every plaquette in `boxPlaqs4D M R_b z₀` has deficit at most `ε_p`.
* **`UNCS4` (`tendsto_one_add_abs_log_twoLoopSpacing_neg_rpow`,
  `faithful_hrot_of_tendsto_o4HaarIso`, `faithful_hrot_of_log_rate`,
  `faithful_hoffB_all_orders_of_single_pyr_subexp_moment`,
  `faithful_master_continuum_and_quotient_weld_of_pyr_logRate_and_source`):**
  Eliminates the `O(a_m^2)` Symanzik bottleneck from `USCC4b` / `UPSW4d` completely:
  1. Discharges `hrot` (`rot01Orthogonal (3 / 5) (4 / 5)`) directly from pure convergence
     `Tendsto ‖latticeSchwinger ... - o4HaarIsoSchwinger ...‖ atTop (𝓝 0)` and from any
     logarithmic decay `O((1 + |Real.log a_m|)^(-α))` (`0 < α`, matching `USCW2`'s `α = 7 / 11`);
  2. Upgrades `UCPC3`'s `k ≥ 2` single-site pyramid `L^k` sub-exponential moment discharge to
     all correlation orders `k : ℕ` (`k = 0, 1` via `ROB2b`, `k ≥ 2` via `UCPC3`);
  3. Welds `hcold_faithful` + `UCPC3` `hpyr_mom` + logarithmic-rate `hiso_log` + `huv_prop` /
     `hLat_af` + `USCC4a` `h2B_source_mc` + `hsite_diff_ge2` directly into
     `CentralQuotientLocalEquiv4D.quotient_unpacked_continuum_tuple_of_general_cover_schedule`,
     delivering `GroundedYangMills4D G L`, `OSHasMassGap`, `ursellCumulant4 S T_u ≠ 0`, and AF on
     ANY compact connected simple Lie group `(G, L)`.
* **`UNCS5` (`su2PauliI1`, `su2PauliI2`, `su2PauliI3`,
  `nonAbelian_vs_abelian_and_gaussian_cumulant_separation_foils`,
  `stage5_nonAbelian_cumulant_separation_home_exports`):**
  Packages the hypothesis-free two-sided controls (free-Gaussian `0` vs semicircle `-1` and
  `UCPB2a`, `4D U(1)` `K_M = 0` vs explicit `SU2Group` `K_M = 24 ≥ 6 > 0`, commuting vs `SU(2)`
  plaquette BCH commutator) and `rfl` home-export pin.

## What this file does not prove

* `UNCS1` proves `gaussFullCumulant4 = 0` for linear fields under any coercive Gaussian measure
  and the resulting separation criterion; it does not evaluate non-Gaussian lattice cumulants
  unconditionally without the hypotheses of `USCC4a` / `UCPB4b`.
* `UNCS2` proves the universal `β`-free operator upper bound `‖M_FP(U)‖ ≤ 16` and the resulting
  unconditional O'Neill lower bound `K_M ≥ (3 / 64) ‖[X, Y]‖_F²` whenever `M_FP(U) ζ = v`; it does
  NOT claim a `β`-uniform lower spectral gap on `M_FP(U)` (`Reading Log §60.6(a),(d)`).
* `UNCS3` proves exact gauge invariance of `plaqCubeCellField` and the Frobenius small-field ball
  bound for `boxAxialGauge4D` given a uniform plaquette deficit bound `ε_p` on `boxPlaqs4D`; it
  does not unconditionally prove `p_bad → 0` for multiscale small-field events.
* `UNCS4` welds explicit hypotheses (`hcold_faithful`, `hpyr_mom`, `hiso_log`, `huv_prop`,
  `hLat_af`, `h2B_source_mc`, `hsite_diff_ge2`) into `GroundedYangMills4D G L`; none of those
  curved multiscale hypotheses is discharged unconditionally here.
* `(UNB)` is not proved. The four-dimensional continuum Yang–Mills mass gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.UVNonAbelianCumulantSeparationAndLogWeld4D

open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.RescaledOffDiagShellBound4D
open Aperanton.RescaledPythagoreanRotLimit4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecLatticeVariance4D Aperanton.OffDiagOSDatum
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.ContinuumUrsell4NonVanishing4D
open Aperanton.ClaySpecEuclideanModel4D (EuclideanFields)
open Aperanton.CentralQuotientLocalEquiv4D Aperanton.LayerReflInstances4D
open Aperanton.CarrierSmallBallRate4D Aperanton.BalabanMultiscaleDescent4D
open Aperanton.DressedBlockedTheory4D Aperanton.RescaledUrsell4LowerBound4D
open Aperanton.LatticePlanarSquareCumulant4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVOctaveScales4D Aperanton.UVPlanarSquareCumulantDischarge4D
open Aperanton.UVPlanarSquareCumulantWeld4D Aperanton.UVPropagatorAndAnisotropySymanzik4D
open Aperanton.UVShortDistanceAFAndAnnulus4D Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.UVCurvedPyramidAndBoxCumulant4D
open Aperanton.UVContractibleAxialGaugeAndPyramidCollar4D
open Aperanton.UVSourceCarryingRGAndWeylO4Weld4D
open Aperanton.UVSourceCarryingCumulantAndCoarseBox4D

noncomputable section

/-! ## Part 1 (`UNCS1`): Exact Free-Gaussian Linear-Field `κ₄ = 0` & Non-Gaussian Separation -/

section FreeGaussianLinearCumulant

private lemma quadFormMat_eq_dotProduct_mulVec_s5 {I : Type*} [Fintype I]
    (A : Matrix I I ℝ) (v : I → ℝ) :
    quadFormMat A v = dotProduct v (A.mulVec v) := by
  simp only [quadFormMat, dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma continuous_quadFormMat_s5 {I : Type*} [Fintype I] (Q : Matrix I I ℝ) :
    Continuous (fun v : I → ℝ ↦ quadFormMat Q v) :=
  continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
    ((continuous_apply i).mul continuous_const).mul (continuous_apply j)

private lemma inv_transpose_eq_self_of_isHermitian {I : Type*} [Fintype I] [DecidableEq I]
    {Q : Matrix I I ℝ} (hQ : Q.IsHermitian) :
    (Q⁻¹)ᵀ = Q⁻¹ := by
  have hQt : Qᵀ = Q := by
    ext i j
    have h := congrFun (congrFun hQ i) j
    simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using h
  rw [Matrix.transpose_nonsing_inv, hQt]

private lemma dotProduct_inv_mulVec_symm {I : Type*} [Fintype I] [DecidableEq I]
    {Q : Matrix I I ℝ} (hQ : Q.IsHermitian) (a b : I → ℝ) :
    dotProduct a (Q⁻¹.mulVec b) = dotProduct b (Q⁻¹.mulVec a) := by
  have hsym := inv_transpose_eq_self_of_isHermitian hQ
  calc dotProduct a (Q⁻¹.mulVec b)
      = dotProduct (Matrix.vecMul a Q⁻¹) b := Matrix.dotProduct_mulVec a Q⁻¹ b
    _ = dotProduct ((Q⁻¹)ᵀ.mulVec a) b := by rw [Matrix.mulVec_transpose]
    _ = dotProduct (Q⁻¹.mulVec a) b := by rw [hsym]
    _ = dotProduct b (Q⁻¹.mulVec a) := dotProduct_comm _ _

private lemma integrable_dotProduct_pow_even_gauss {I : Type*} [Fintype I]
    (Q : Matrix I I ℝ) (hQ : Q.IsHermitian) {c_min : ℝ} (hc : 0 < c_min)
    (hcoerc : ∀ v : I → ℝ, c_min * (∑ i : I, (v i) ^ 2) ≤ quadFormMat Q v)
    (w : I → ℝ) (k : ℕ) :
    Integrable
      (fun v : I → ℝ ↦ (dotProduct w v) ^ (2 * k) * Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v))
      volume := by
  classical
  have hQ_half : ((1 / 2 : ℝ) • Q).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, star_trivial, smul_eq_mul]
    have h := congrFun (congrFun hQ i) j
    simp only [Matrix.conjTranspose_apply, star_trivial] at h
    rw [h]
  have hsm : ∀ v : I → ℝ, quadFormMat ((1 / 2 : ℝ) • Q) v = (1 / 2 : ℝ) * quadFormMat Q v := by
    intro v
    unfold quadFormMat
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [smul_eq_mul]; ring
  have hcoerc_half : ∀ v : I → ℝ,
      (c_min / 2) * (∑ i : I, (v i) ^ 2) ≤ quadFormMat ((1 / 2 : ℝ) • Q) v := fun v ↦ by
    rw [hsm v]; linarith [hcoerc v]
  obtain ⟨-, hint_half, -⟩ :=
    gaussian_multidim_integral_eq_det ((1 / 2 : ℝ) • Q) hQ_half (half_pos hc) hcoerc_half
  have hint_dom : Integrable
      (fun v : I → ℝ ↦ Real.exp (-(1 / 4 : ℝ) * quadFormMat Q v)) volume := by
    refine hint_half.congr (Eventually.of_forall fun v ↦ ?_)
    change Real.exp (-(1 / 2 : ℝ) * quadFormMat ((1 / 2 : ℝ) • Q) v) = _
    rw [hsm v]; congr 1; ring
  let W : ℝ := ∑ i : I, (w i) ^ 2
  let K : ℝ := 4 * (W / c_min)
  have hK_nn : 0 ≤ K := by
    dsimp only [K, W]
    exact mul_nonneg (by norm_num) (div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hc.le)
  let C_dom : ℝ := K ^ k * (Nat.factorial k : ℝ)
  have hcont : Continuous (fun v : I → ℝ ↦
      (dotProduct w v) ^ (2 * k) * Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) := by
    have hc_dp : Continuous (fun v : I → ℝ ↦ dotProduct w v) :=
      continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_apply i)
    exact (hc_dp.pow (2 * k)).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_quadFormMat_s5 Q)))
  refine (hint_dom.const_mul C_dom).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun v ↦ ?_)
  have hq_nn : 0 ≤ quadFormMat Q v :=
    le_trans (mul_nonneg hc.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (hcoerc v)
  have hcs : (dotProduct w v) ^ 2 ≤ W * ∑ i : I, (v i) ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w v
  have hdp_sq : (dotProduct w v) ^ 2 ≤ K * (quadFormMat Q v / 4) := by
    have hv_le : ∑ i : I, (v i) ^ 2 ≤ quadFormMat Q v / c_min :=
      (le_div_iff₀ hc).mpr (by linarith [hcoerc v])
    have hW_nn : 0 ≤ W := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    calc (dotProduct w v) ^ 2 ≤ W * (quadFormMat Q v / c_min) :=
          hcs.trans (mul_le_mul_of_nonneg_left hv_le hW_nn)
      _ = K * (quadFormMat Q v / 4) := by dsimp only [K]; ring
  have hpow_le : (dotProduct w v) ^ (2 * k) ≤ C_dom * Real.exp (quadFormMat Q v / 4) := by
    rw [pow_mul]
    have h1 : ((dotProduct w v) ^ 2) ^ k ≤ K ^ k * (quadFormMat Q v / 4) ^ k := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (sq_nonneg _) hdp_sq k
    have hexp := Real.pow_div_factorial_le_exp (quadFormMat Q v / 4) (by positivity) k
    have hfac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have h2 : (quadFormMat Q v / 4) ^ k ≤
        (Nat.factorial k : ℝ) * Real.exp (quadFormMat Q v / 4) := by
      linarith [(div_le_iff₀ hfac_pos).mp hexp]
    calc ((dotProduct w v) ^ 2) ^ k
        ≤ K ^ k * ((Nat.factorial k : ℝ) * Real.exp (quadFormMat Q v / 4)) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (pow_nonneg hK_nn k))
      _ = C_dom * Real.exp (quadFormMat Q v / 4) := by dsimp only [C_dom]; ring
  have hnn : 0 ≤ (dotProduct w v) ^ (2 * k) := by
    rw [pow_mul]; exact pow_nonneg (sq_nonneg _) k
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn, abs_of_pos (Real.exp_pos _)]
  calc (dotProduct w v) ^ (2 * k) * Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)
      ≤ (C_dom * Real.exp (quadFormMat Q v / 4)) *
          Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v) :=
        mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le
    _ = C_dom * (Real.exp (quadFormMat Q v / 4) *
          Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) := by ring
    _ = C_dom * Real.exp (-(1 / 4 : ℝ) * quadFormMat Q v) := by
        rw [← Real.exp_add]; congr 2; ring

private lemma multidimGaussZ_pos_s5 {I : Type*} [Fintype I]
    (Q : Matrix I I ℝ) (hQ : Q.IsHermitian) {c_min : ℝ} (hc : 0 < c_min)
    (hcoerc : ∀ v : I → ℝ, c_min * (∑ i : I, (v i) ^ 2) ≤ quadFormMat Q v) :
    0 < multidimGaussZ Q := by
  classical
  obtain ⟨hdet_pos, -, hZ_eq⟩ := gaussian_multidim_integral_eq_det Q hQ hc hcoerc
  rw [hZ_eq]
  positivity

private lemma gaussFullExpect_dotProduct_pow_even {I : Type*} [Fintype I] [DecidableEq I]
    (Q : Matrix I I ℝ) (hQ : Q.IsHermitian) {c_min : ℝ} (hc : 0 < c_min)
    (hcoerc : ∀ v : I → ℝ, c_min * (∑ i : I, (v i) ^ 2) ≤ quadFormMat Q v)
    (w : I → ℝ) (k : ℕ) :
    gaussFullExpect Q (fun v ↦ (dotProduct w v) ^ (2 * k)) =
      oddDoubleFact k * (quadFormMat Q⁻¹ w) ^ k := by
  have hZ_pos := multidimGaussZ_pos_s5 Q hQ hc hcoerc
  unfold gaussFullExpect
  rw [multidim_gauss_even_linear_moment_eq Q hQ hc hcoerc w k,
    mul_div_cancel_right₀ _ hZ_pos.ne']

/-- **UNCS1a (`multidim_gauss_linear_pair_and_four_eq`):**
    Exact 2-point covariance and 4-point Wick pairing for arbitrary linear forms
    `ℓ : Fin 4 → I → ℝ` under any finite-dimensional symmetric coercive Gaussian measure
    `exp(-(1/2) vᵀ Q v) / Z_Q`, proved by 2-term and 8-term signed polarization from `UPSW2`:
    1. `∀ i j : Fin 4, gaussFullExpect Q (fun v ↦ dotProduct (ℓ i) v * dotProduct (ℓ j) v) =
        dotProduct (ℓ i) (Q⁻¹.mulVec (ℓ j))`;
    2. `gaussFullExpect Q (fun v ↦ ∏ r : Fin 4, dotProduct (ℓ r) v) =
        C 0 1 * C 2 3 + C 0 2 * C 1 3 + C 0 3 * C 1 2`
       where `C i j := dotProduct (ℓ i) (Q⁻¹.mulVec (ℓ j))`. -/
theorem multidim_gauss_linear_pair_and_four_eq {I : Type*} [Fintype I] [DecidableEq I]
    (Q : Matrix I I ℝ) (hQ : Q.IsHermitian) {c_min : ℝ} (hc : 0 < c_min)
    (hcoerc : ∀ v : I → ℝ, c_min * (∑ i : I, (v i) ^ 2) ≤ quadFormMat Q v)
    (ℓ : Fin 4 → I → ℝ) :
    let C : Fin 4 → Fin 4 → ℝ := fun i j ↦ dotProduct (ℓ i) (Q⁻¹.mulVec (ℓ j))
    (∀ i j : Fin 4,
      gaussFullExpect Q (fun v ↦ dotProduct (ℓ i) v * dotProduct (ℓ j) v) = C i j) ∧
    gaussFullExpect Q (fun v ↦ ∏ r : Fin 4, dotProduct (ℓ r) v) =
      C 0 1 * C 2 3 + C 0 2 * C 1 3 + C 0 3 * C 1 2 := by
  intro C
  have hsym := dotProduct_inv_mulVec_symm hQ
  have hZ_pos := multidimGaussZ_pos_s5 Q hQ hc hcoerc
  have hint := fun w k ↦ integrable_dotProduct_pow_even_gauss Q hQ hc hcoerc w k
  have hmom := fun w k ↦ gaussFullExpect_dotProduct_pow_even Q hQ hc hcoerc w k
  refine ⟨fun i j ↦ ?_, ?_⟩
  · have hpt : (fun v : I → ℝ ↦
        dotProduct (ℓ i) v * dotProduct (ℓ j) v * Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) =
        fun v ↦ (1 / 4 : ℝ) *
          ((dotProduct (ℓ i + ℓ j) v) ^ (2 * 1) * Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v) -
            (dotProduct (ℓ i - ℓ j) v) ^ (2 * 1) * Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) := by
      funext v
      simp only [Nat.mul_one, add_dotProduct, sub_dotProduct]
      ring
    unfold gaussFullExpect
    rw [hpt, integral_const_mul, integral_sub (hint (ℓ i + ℓ j) 1) (hint (ℓ i - ℓ j) 1),
      mul_div_assoc, sub_div]
    change (1 / 4 : ℝ) *
        (gaussFullExpect Q (fun v ↦ (dotProduct (ℓ i + ℓ j) v) ^ (2 * 1)) -
          gaussFullExpect Q (fun v ↦ (dotProduct (ℓ i - ℓ j) v) ^ (2 * 1))) = C i j
    rw [hmom (ℓ i + ℓ j) 1, hmom (ℓ i - ℓ j) 1]
    simp only [oddDoubleFact, pow_one, quadFormMat_eq_dotProduct_mulVec_s5,
      Matrix.mulVec_add, Matrix.mulVec_sub, add_dotProduct, sub_dotProduct,
      dotProduct_add, dotProduct_sub]
    have hji : dotProduct (ℓ j) (Q⁻¹.mulVec (ℓ i)) = dotProduct (ℓ i) (Q⁻¹.mulVec (ℓ j)) :=
      hsym (ℓ j) (ℓ i)
    dsimp only [C]
    linarith
  · let s : ℝ → ℝ → ℝ → I → ℝ := fun ε₁ ε₂ ε₃ ↦ ℓ 0 + ε₁ • ℓ 1 + ε₂ • ℓ 2 + ε₃ • ℓ 3
    let term : ℝ → ℝ → ℝ → (I → ℝ) → ℝ := fun ε₁ ε₂ ε₃ v ↦
      (dotProduct (s ε₁ ε₂ ε₃) v) ^ (2 * 2) * Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)
    have hterm_int : ∀ ε₁ ε₂ ε₃ : ℝ, Integrable (term ε₁ ε₂ ε₃) volume :=
      fun ε₁ ε₂ ε₃ ↦ hint (s ε₁ ε₂ ε₃) 2
    have hpt4 : (fun v : I → ℝ ↦
        (∏ r : Fin 4, dotProduct (ℓ r) v) * Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) =
        fun v ↦ (1 / 192 : ℝ) *
          (((((((term 1 1 1 v - term 1 1 (-1) v) - term 1 (-1) 1 v) +
            term 1 (-1) (-1) v) - term (-1) 1 1 v) + term (-1) 1 (-1) v) +
            term (-1) (-1) 1 v) - term (-1) (-1) (-1) v) := by
      funext v
      have hs_dp : ∀ ε₁ ε₂ ε₃ : ℝ,
          dotProduct (s ε₁ ε₂ ε₃) v =
            dotProduct (ℓ 0) v + ε₁ * dotProduct (ℓ 1) v +
              ε₂ * dotProduct (ℓ 2) v + ε₃ * dotProduct (ℓ 3) v := by
        intro ε₁ ε₂ ε₃
        dsimp only [s]
        simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]
      dsimp only [term]
      rw [Fin.prod_univ_four]
      simp only [hs_dp]
      ring
    unfold gaussFullExpect
    rw [hpt4, integral_const_mul]
    have hi1 : Integrable (fun v ↦ term 1 1 1 v - term 1 1 (-1) v) volume :=
      (hterm_int 1 1 1).sub (hterm_int 1 1 (-1))
    have hi2 : Integrable
        (fun v ↦ (term 1 1 1 v - term 1 1 (-1) v) - term 1 (-1) 1 v) volume :=
      hi1.sub (hterm_int 1 (-1) 1)
    have hi3 : Integrable
        (fun v ↦ ((term 1 1 1 v - term 1 1 (-1) v) - term 1 (-1) 1 v) +
          term 1 (-1) (-1) v) volume :=
      hi2.add (hterm_int 1 (-1) (-1))
    have hi4 : Integrable
        (fun v ↦ (((term 1 1 1 v - term 1 1 (-1) v) - term 1 (-1) 1 v) +
          term 1 (-1) (-1) v) - term (-1) 1 1 v) volume :=
      hi3.sub (hterm_int (-1) 1 1)
    have hi5 : Integrable
        (fun v ↦ ((((term 1 1 1 v - term 1 1 (-1) v) - term 1 (-1) 1 v) +
          term 1 (-1) (-1) v) - term (-1) 1 1 v) + term (-1) 1 (-1) v) volume :=
      hi4.add (hterm_int (-1) 1 (-1))
    have hi6 : Integrable
        (fun v ↦ (((((term 1 1 1 v - term 1 1 (-1) v) - term 1 (-1) 1 v) +
          term 1 (-1) (-1) v) - term (-1) 1 1 v) + term (-1) 1 (-1) v) +
          term (-1) (-1) 1 v) volume :=
      hi5.add (hterm_int (-1) (-1) 1)
    rw [integral_sub hi6 (hterm_int (-1) (-1) (-1)),
      integral_add hi5 (hterm_int (-1) (-1) 1),
      integral_add hi4 (hterm_int (-1) 1 (-1)),
      integral_sub hi3 (hterm_int (-1) 1 1),
      integral_add hi2 (hterm_int 1 (-1) (-1)),
      integral_sub hi1 (hterm_int 1 (-1) 1),
      integral_sub (hterm_int 1 1 1) (hterm_int 1 1 (-1))]
    rw [mul_div_assoc, sub_div, add_div, add_div, sub_div, add_div, sub_div, sub_div]
    have hev : ∀ ε₁ ε₂ ε₃ : ℝ,
        (∫ v : I → ℝ, term ε₁ ε₂ ε₃ v) / multidimGaussZ Q =
          3 * (quadFormMat Q⁻¹ (s ε₁ ε₂ ε₃)) ^ 2 := by
      intro ε₁ ε₂ ε₃
      have h2 := hmom (s ε₁ ε₂ ε₃) 2
      have hodd : oddDoubleFact 2 = (3 : ℝ) := by norm_num [oddDoubleFact]
      rw [hodd] at h2
      exact h2
    simp_rw [hev]
    have hq_exp : ∀ ε₁ ε₂ ε₃ : ℝ,
        quadFormMat Q⁻¹ (s ε₁ ε₂ ε₃) =
          C 0 0 + ε₁ ^ 2 * C 1 1 + ε₂ ^ 2 * C 2 2 + ε₃ ^ 2 * C 3 3 +
            2 * ε₁ * C 0 1 + 2 * ε₂ * C 0 2 + 2 * ε₃ * C 0 3 +
            2 * ε₁ * ε₂ * C 1 2 + 2 * ε₁ * ε₃ * C 1 3 + 2 * ε₂ * ε₃ * C 2 3 := by
      intro ε₁ ε₂ ε₃
      rw [quadFormMat_eq_dotProduct_mulVec_s5]
      dsimp only [s, C]
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, smul_dotProduct,
        dotProduct_add, dotProduct_smul, smul_eq_mul]
      have h10 := hsym (ℓ 1) (ℓ 0)
      have h20 := hsym (ℓ 2) (ℓ 0)
      have h30 := hsym (ℓ 3) (ℓ 0)
      have h21 := hsym (ℓ 2) (ℓ 1)
      have h31 := hsym (ℓ 3) (ℓ 1)
      have h32 := hsym (ℓ 3) (ℓ 2)
      rw [h10, h20, h30, h21, h31, h32]
      ring
    simp_rw [hq_exp]
    ring

/-- **UNCS1b (`multidim_gauss_linear_cumulant4_eq_zero`):**
    Under ANY finite-dimensional symmetric coercive Gaussian measure `exp(-(1/2) vᵀ Q v) / Z_Q`,
    every quadruple of linear fields `fun r v ↦ dotProduct (ℓ r) v` has connected 4-point cumulant
    **identically zero**: `gaussFullCumulant4 Q (fun r v ↦ dotProduct (ℓ r) v) = 0`. -/
theorem multidim_gauss_linear_cumulant4_eq_zero {I : Type*} [Fintype I]
    (Q : Matrix I I ℝ) (hQ : Q.IsHermitian) {c_min : ℝ} (hc : 0 < c_min)
    (hcoerc : ∀ v : I → ℝ, c_min * (∑ i : I, (v i) ^ 2) ≤ quadFormMat Q v)
    (ℓ : Fin 4 → I → ℝ) :
    gaussFullCumulant4 Q (fun r v ↦ dotProduct (ℓ r) v) = 0 := by
  classical
  obtain ⟨hp, h4⟩ := multidim_gauss_linear_pair_and_four_eq Q hQ hc hcoerc ℓ
  unfold gaussFullCumulant4
  rw [h4, hp 0 1, hp 2 3, hp 0 2, hp 1 3, hp 0 3, hp 1 2]
  ring

/-- **UNCS1c (`nonGaussian_separation_of_abs_cumulant4_pos`):**
    Non-Gaussian separation criterion: if any 4-point expectation table `(m₄, m₂)` has connected
    fourth cumulant `|m₄ - m₂ 0 1 * m₂ 2 3 - m₂ 0 2 * m₂ 1 3 - m₂ 0 3 * m₂ 1 2| ≥ δ > 0`, then
    `(m₄, m₂)` cannot agree with the 4-point and 2-point moments of ANY linear field tuple
    `fun r v ↦ dotProduct (ℓ r) v` under ANY symmetric coercive Gaussian measure `Q`. -/
theorem nonGaussian_separation_of_abs_cumulant4_pos
    {m₄ : ℝ} {m₂ : Fin 4 → Fin 4 → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hcum : δ ≤ |m₄ - m₂ 0 1 * m₂ 2 3 - m₂ 0 2 * m₂ 1 3 - m₂ 0 3 * m₂ 1 2|)
    {I : Type*} [Fintype I]
    (Q : Matrix I I ℝ) (hQ : Q.IsHermitian) {c_min : ℝ} (hc : 0 < c_min)
    (hcoerc : ∀ v : I → ℝ, c_min * (∑ i : I, (v i) ^ 2) ≤ quadFormMat Q v)
    (ℓ : Fin 4 → I → ℝ) :
    ¬ (m₄ = gaussFullExpect Q (fun v ↦ ∏ r : Fin 4, dotProduct (ℓ r) v) ∧
        ∀ i j : Fin 4,
          m₂ i j = gaussFullExpect Q (fun v ↦ dotProduct (ℓ i) v * dotProduct (ℓ j) v)) := by
  classical
  rintro ⟨hm4, hm2⟩
  have hz := multidim_gauss_linear_cumulant4_eq_zero Q hQ hc hcoerc ℓ
  unfold gaussFullCumulant4 at hz
  rw [hm4, hm2 0 1, hm2 2 3, hm2 0 2, hm2 1 3, hm2 0 3, hm2 1 2, hz, abs_zero] at hcum
  linarith

/-- **UNCS1d (`flat_gaussian_endpoint_obstructed_by_cumulant4_and_b0_pos`):**
    "Flat Case" exclusion export (`#214` item 6) combining non-Gaussian cumulant persistence with
    strict 1-loop asymptotic freedom (`c₁ > 0`):
    1. If a sequence of off-diagonal Schwinger families `S_m` converges pointwise to `S` on
       `n ∈ {1, 2, 3, 4}` and satisfies `∀ᶠ m in atTop, δ4 ≤ ‖ursellCumulant4 (S_m m) T₀‖`
       (`0 < δ4`), then `δ4 ≤ ‖ursellCumulant4 S T₀‖` and `ursellCumulant4 S T₀ ≠ 0` (so `S`
       cannot be a free-Gaussian fixed point with vanishing fourth Ursell cumulant);
    2. For every compact connected simple Lie group `(G, L)` and two-loop schedule
       `β_lat := twoLoopBetaSchedule G L β_cross δβ` (`2 * c₁ ≤ β_cross`, `-c₁ ≤ δβ m`), the
       one-loop slope `c₁ = oneLoopBetaSlope4D G L` is strictly positive and `β_lat` diverges to
       `+∞`, obstructing any finite constant-coupling fixed point `Tendsto β_lat atTop (𝓝 β_*)`. -/
theorem flat_gaussian_endpoint_obstructed_by_cumulant4_and_b0_pos
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {β_cross : ℝ} (hβc : 2 * oneLoopBetaSlope4D G L ≤ β_cross)
    {δβ : ℕ → ℝ} (hδ_lo : ∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m)
    (S_m : ℕ → ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hconv : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦ S_m m n F_s) atTop (𝓝 (S n F_s)))
    (T₀ : SeparatedTestQuadruple4D) {δ4 : ℝ} (hδ4 : 0 < δ4)
    (hfloor : ∀ᶠ m : ℕ in atTop, δ4 ≤ ‖ursellCumulant4 (S_m m) T₀‖) :
    δ4 ≤ ‖ursellCumulant4 S T₀‖ ∧
    ursellCumulant4 S T₀ ≠ 0 ∧
    0 < oneLoopBetaSlope4D G L ∧
    ¬ ∃ β_star : ℝ, Tendsto (twoLoopBetaSchedule G L β_cross δβ) atTop (𝓝 β_star) := by
  have hlim_u : Tendsto (fun m : ℕ ↦ ursellCumulant4 (S_m m) T₀)
      atTop (𝓝 (ursellCumulant4 S T₀)) := by
    unfold ursellCumulant4 ursellPoly4
    have c1 : ∀ a : Fin 1 ↪ Fin 4,
        Tendsto (fun m : ℕ ↦ S_m m 1 (T₀.subProd a)) atTop (𝓝 (S 1 (T₀.subProd a))) :=
      fun a ↦ hconv 1 (T₀.subProd a)
    have c2 : ∀ a : Fin 2 ↪ Fin 4,
        Tendsto (fun m : ℕ ↦ S_m m 2 (T₀.subProd a)) atTop (𝓝 (S 2 (T₀.subProd a))) :=
      fun a ↦ hconv 2 (T₀.subProd a)
    have c3 : ∀ a : Fin 3 ↪ Fin 4,
        Tendsto (fun m : ℕ ↦ S_m m 3 (T₀.subProd a)) atTop (𝓝 (S 3 (T₀.subProd a))) :=
      fun a ↦ hconv 3 (T₀.subProd a)
    have c4 : Tendsto (fun m : ℕ ↦ S_m m 4 (T₀.subProd (Function.Embedding.refl (Fin 4))))
        atTop (𝓝 (S 4 (T₀.subProd (Function.Embedding.refl (Fin 4))))) :=
      hconv 4 (T₀.subProd (Function.Embedding.refl (Fin 4)))
    refine (((c4.sub (((c2 _).mul (c2 _)).add ((c2 _).mul (c2 _)) |>.add ((c2 _).mul (c2 _)))).sub
      ((((c1 _).mul (c3 _)).add ((c1 _).mul (c3 _))).add ((c1 _).mul (c3 _)) |>.add
        ((c1 _).mul (c3 _)))).add
      (tendsto_const_nhds.mul
        ((((((c1 _).mul (c1 _)).mul (c2 _)).add (((c1 _).mul (c1 _)).mul (c2 _))).add
          (((c1 _).mul (c1 _)).mul (c2 _)) |>.add (((c1 _).mul (c1 _)).mul (c2 _)) |>.add
          (((c1 _).mul (c1 _)).mul (c2 _))).add (((c1 _).mul (c1 _)).mul (c2 _))))).sub
      (tendsto_const_nhds.mul ((((c1 _).mul (c1 _)).mul (c1 _)).mul (c1 _)))
  have hge : δ4 ≤ ‖ursellCumulant4 S T₀‖ := ge_of_tendsto hlim_u.norm hfloor
  have hne : ursellCumulant4 S T₀ ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hge; linarith
  have hβp := twoLoopBetaSchedule_pos_and_tendsto_atTop G L hβc hδ_lo
  have hnobd : ¬ ∃ β_star : ℝ,
      Tendsto (twoLoopBetaSchedule G L β_cross δβ) atTop (𝓝 β_star) := by
    rintro ⟨β_star, hlim⟩
    have hgt : ∀ᶠ m : ℕ in atTop, β_star + 1 ≤ twoLoopBetaSchedule G L β_cross δβ m :=
      hβp.2.2.eventually (eventually_ge_atTop (β_star + 1))
    have hle := ge_of_tendsto hlim hgt
    linarith
  exact ⟨hge, hne, (oneLoopSlope_and_dyadicStep_pos G L).1, hnobd⟩

end FreeGaussianLinearCumulant

/-! ## Part 2 (`UNCS2`): Unconditional 4D O'Neill Orbit-Space Curvature Lower Bound
(`K_M ≥ (3 / 64) ‖[X, Y]‖_F²`) vs `4D U(1)` `K_M = 0` and Plaquette BCH Commutator -/

section ONeillOrbitCurvature4D

/-- Backward unit lattice shift `x - e_μ` on `Site4D N`. -/
def shiftSiteBack4D {N : Fin 4 → ℕ} (x : Site4D N) (μ : Fin 4) : Site4D N :=
  Function.update x μ (x μ - 1)

private def shiftSiteEquiv4D (N : Fin 4 → ℕ) (μ : Fin 4) : Site4D N ≃ Site4D N where
  toFun x := shiftSite4D x μ
  invFun x := shiftSiteBack4D x μ
  left_inv x := by
    ext ν
    by_cases hν : ν = μ
    · subst hν; simp [shiftSite4D, shiftSiteBack4D]
    · simp [shiftSite4D, shiftSiteBack4D, hν]
  right_inv x := by
    ext ν
    by_cases hν : ν = μ
    · subst hν; simp [shiftSite4D, shiftSiteBack4D]
    · simp [shiftSite4D, shiftSiteBack4D, hν]

/-- Complex `d × d` matrix commutator `[A, B] = A * B - B * A`. -/
def matCommC {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  A * B - B * A

/-- Adjoint unitary conjugation `Ad(R.ρ(g)) X = R.ρ(g) * X * R.ρ(g)ᴴ`. -/
def oneillAd {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (g : G) (X : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  R.ρ g * X * (R.ρ g)ᴴ

/-- Covariant 4D lattice exterior difference
    `(D_U ξ)(x, μ) = Ad(R.ρ(U(x, μ))) ξ(x + e_μ) - ξ(x)` on `Link4D N`. -/
def oneillCovDiff4D {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    {N : Fin 4 → ℕ} (R : ContUnitaryRep G d) (U : Link4D N → G)
    (ξ : Site4D N → Matrix (Fin d) (Fin d) ℂ) (e : Link4D N) :
    Matrix (Fin d) (Fin d) ℂ :=
  oneillAd R (U e) (ξ (shiftSite4D e.1 e.2)) - ξ e.1

/-- Intrinsic 4D lattice Faddeev–Popov / covariant adjoint Laplacian `M_FP(U) = D_U^* D_U`:
    `(M_FP(U) ξ)(x) = ∑_{μ : Fin 4} (2 ξ(x) - Ad(U(x, μ)) ξ(x + e_μ)
      - Ad(U(x - e_μ, μ)⁻¹) ξ(x - e_μ))`. -/
def oneillCovLap4D {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    {N : Fin 4 → ℕ} (R : ContUnitaryRep G d) (U : Link4D N → G)
    (ξ : Site4D N → Matrix (Fin d) (Fin d) ℂ) (x : Site4D N) :
    Matrix (Fin d) (Fin d) ℂ :=
  ∑ μ : Fin 4,
    (((2 : ℝ) • ξ x - oneillAd R (U (x, μ)) (ξ (shiftSite4D x μ))) -
      oneillAd R (U (shiftSiteBack4D x μ, μ))⁻¹ (ξ (shiftSiteBack4D x μ)))

/-- 4D lattice vertical O'Neill bracket `v(x) = ∑_{μ : Fin 4} [X(x, μ), Y(x, μ)]`. -/
def oneillVertBracket4D {d : ℕ} {N : Fin 4 → ℕ}
    (X Y : Link4D N → Matrix (Fin d) (Fin d) ℂ) (x : Site4D N) :
    Matrix (Fin d) (Fin d) ℂ :=
  ∑ μ : Fin 4, matCommC (X (x, μ)) (Y (x, μ))

/-- O'Neill Riemannian submersion curvature form `(3 / 4) * ∑_x ⟨v(x), ζ(x)⟩_F` where
    `M_FP(U) ζ = v` (with `v = oneillVertBracket4D X Y`). -/
def oneillCurvForm4D {d : ℕ} {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (v ζ : Site4D N → Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  (3 / 4 : ℝ) * ∑ x : Site4D N, frobInner (v x) (ζ x)

private lemma rep_rho_mul_conjTranspose_self {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (g : G) :
    R.ρ g * (R.ρ g)ᴴ = 1 :=
  R.ρ_unitary g

private lemma rep_rho_inv_eq_conjTranspose {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (g : G) :
    R.ρ g⁻¹ = (R.ρ g)ᴴ := by
  have hmul : R.ρ g⁻¹ * R.ρ g = 1 := by rw [← R.ρ_mul, inv_mul_cancel, R.ρ_one]
  calc R.ρ g⁻¹ = R.ρ g⁻¹ * (R.ρ g * (R.ρ g)ᴴ) := by
        rw [R.ρ_unitary g, Matrix.mul_one]
    _ = (R.ρ g⁻¹ * R.ρ g) * (R.ρ g)ᴴ := (Matrix.mul_assoc _ _ _).symm
    _ = (R.ρ g)ᴴ := by rw [hmul, Matrix.one_mul]

private lemma rep_rho_conjTranspose_mul_self {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (g : G) :
    (R.ρ g)ᴴ * R.ρ g = 1 := by
  rw [← rep_rho_inv_eq_conjTranspose R g, ← R.ρ_mul, inv_mul_cancel, R.ρ_one]

private lemma frobInner_oneillAd_adj {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (g : G) (A B : Matrix (Fin d) (Fin d) ℂ) :
    frobInner (oneillAd R g A) B = frobInner A (oneillAd R g⁻¹ B) := by
  unfold frobInner oneillAd
  rw [rep_rho_inv_eq_conjTranspose R g, Matrix.conjTranspose_conjTranspose]
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have htr : Matrix.trace (R.ρ g * (Aᴴ * (R.ρ g)ᴴ * B)) =
      Matrix.trace (Aᴴ * ((R.ρ g)ᴴ * B * R.ρ g)) := by
    calc Matrix.trace (R.ρ g * (Aᴴ * (R.ρ g)ᴴ * B))
        = Matrix.trace ((Aᴴ * (R.ρ g)ᴴ * B) * R.ρ g) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (Aᴴ * ((R.ρ g)ᴴ * B * R.ρ g)) := by simp only [Matrix.mul_assoc]
  rw [Matrix.mul_assoc, htr]

private lemma frobInner_oneillAd_both {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (g : G) (A B : Matrix (Fin d) (Fin d) ℂ) :
    frobInner (oneillAd R g A) (oneillAd R g B) = frobInner A B := by
  rw [frobInner_oneillAd_adj R g A (oneillAd R g B)]
  unfold oneillAd
  rw [rep_rho_inv_eq_conjTranspose R g, Matrix.conjTranspose_conjTranspose]
  have hcan : (R.ρ g)ᴴ * (R.ρ g * B * (R.ρ g)ᴴ) * R.ρ g = B := by
    calc (R.ρ g)ᴴ * (R.ρ g * B * (R.ρ g)ᴴ) * R.ρ g
        = ((R.ρ g)ᴴ * R.ρ g) * B * ((R.ρ g)ᴴ * R.ρ g) := by simp only [Matrix.mul_assoc]
      _ = B := by rw [rep_rho_conjTranspose_mul_self R g, Matrix.one_mul, Matrix.mul_one]
  rw [hcan]

private lemma frobInner_finset_sum_right {d : ℕ} {ι : Type*} (s : Finset ι)
    (A : Matrix (Fin d) (Fin d) ℂ) (B : ι → Matrix (Fin d) (Fin d) ℂ) :
    frobInner A (∑ i ∈ s, B i) = ∑ i ∈ s, frobInner A (B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [frobInner_zero_right]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, frobInner_add_right, ih]

private lemma frobInner_oneillCovLap4D_eq_dirichlet {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (R : ContUnitaryRep G d) (U : Link4D N → G)
    (η ξ : Site4D N → Matrix (Fin d) (Fin d) ℂ) :
    (∑ x : Site4D N, frobInner (η x) (oneillCovLap4D R U ξ x)) =
      ∑ e : Link4D N, frobInner (oneillCovDiff4D R U η e) (oneillCovDiff4D R U ξ e) := by
  have hrhs : (∑ e : Link4D N, frobInner (oneillCovDiff4D R U η e) (oneillCovDiff4D R U ξ e)) =
      ∑ μ : Fin 4, ∑ x : Site4D N,
        frobInner (oneillCovDiff4D R U η (x, μ)) (oneillCovDiff4D R U ξ (x, μ)) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  have hlhs : (∑ x : Site4D N, frobInner (η x) (oneillCovLap4D R U ξ x)) =
      ∑ μ : Fin 4, ∑ x : Site4D N,
        (2 * frobInner (η x) (ξ x) -
          frobInner (η x) (oneillAd R (U (x, μ)) (ξ (shiftSite4D x μ))) -
          frobInner (η x)
            (oneillAd R (U (shiftSiteBack4D x μ, μ))⁻¹ (ξ (shiftSiteBack4D x μ)))) := by
    have hinner : ∀ x : Site4D N, frobInner (η x) (oneillCovLap4D R U ξ x) =
        ∑ μ : Fin 4,
          (2 * frobInner (η x) (ξ x) -
            frobInner (η x) (oneillAd R (U (x, μ)) (ξ (shiftSite4D x μ))) -
            frobInner (η x)
              (oneillAd R (U (shiftSiteBack4D x μ, μ))⁻¹ (ξ (shiftSiteBack4D x μ)))) := by
      intro x
      unfold oneillCovLap4D
      rw [frobInner_finset_sum_right]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [frobInner_sub_right, frobInner_sub_right, frobInner_smul_right]
    simp_rw [hinner]
    exact Finset.sum_comm
  rw [hlhs, hrhs]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  have hexp : ∀ x : Site4D N,
      frobInner (oneillCovDiff4D R U η (x, μ)) (oneillCovDiff4D R U ξ (x, μ)) =
        frobInner (η (shiftSite4D x μ)) (ξ (shiftSite4D x μ)) -
          frobInner (η (shiftSite4D x μ)) (oneillAd R (U (x, μ))⁻¹ (ξ x)) -
          frobInner (η x) (oneillAd R (U (x, μ)) (ξ (shiftSite4D x μ))) +
          frobInner (η x) (ξ x) := by
    intro x
    unfold oneillCovDiff4D
    rw [frobInner_sub_left, frobInner_sub_right, frobInner_sub_right,
      frobInner_oneillAd_both R (U (x, μ)),
      frobInner_oneillAd_adj R (U (x, μ))]
    ring
  simp_rw [hexp]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  have hs1 : (∑ x : Site4D N, frobInner (η (shiftSite4D x μ)) (ξ (shiftSite4D x μ))) =
      ∑ x : Site4D N, frobInner (η x) (ξ x) :=
    Equiv.sum_comp (shiftSiteEquiv4D N μ) (fun y ↦ frobInner (η y) (ξ y))
  have hs2 : (∑ x : Site4D N,
        frobInner (η (shiftSite4D x μ)) (oneillAd R (U (x, μ))⁻¹ (ξ x))) =
      ∑ y : Site4D N,
        frobInner (η y)
          (oneillAd R (U (shiftSiteBack4D y μ, μ))⁻¹ (ξ (shiftSiteBack4D y μ))) := by
    have hcomp := Equiv.sum_comp (shiftSiteEquiv4D N μ)
      (fun y ↦ frobInner (η y)
        (oneillAd R (U (shiftSiteBack4D y μ, μ))⁻¹ (ξ (shiftSiteBack4D y μ))))
    rw [← hcomp]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    change frobInner (η (shiftSite4D x μ)) (oneillAd R (U (x, μ))⁻¹ (ξ x)) =
      frobInner (η (shiftSite4D x μ))
        (oneillAd R (U (shiftSiteBack4D (shiftSite4D x μ) μ, μ))⁻¹
          (ξ (shiftSiteBack4D (shiftSite4D x μ) μ)))
    have hinv : shiftSiteBack4D (shiftSite4D x μ) μ = x := (shiftSiteEquiv4D N μ).left_inv x
    rw [hinv]
  rw [hs1, hs2, ← Finset.mul_sum]
  ring

private lemma frobInner_sub_self_le_two_sum {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    frobInner (A - B) (A - B) ≤ 2 * frobInner A A + 2 * frobInner B B := by
  have hnn : 0 ≤ frobInner (A + B) (A + B) := by
    rw [frobInner_self_eq_frobNorm_sq]; positivity
  rw [frobInner_add_left, frobInner_add_right, frobInner_add_right, frobInner_symm B A] at hnn
  rw [frobInner_sub_left, frobInner_sub_right, frobInner_sub_right, frobInner_symm B A]
  linarith

/-- **UNCS2a (`oneillCovLap4D_quadForm_eq_and_le_sixteen`):**
    Universal (`∀ U, ∀ β`, zero `β`-uniform lower gap claim!) self-adjointness, positive
    semidefiniteness, and operator-norm upper bound `‖M_FP(U)‖ ≤ 16` for the 4D lattice
    covariant adjoint Laplacian `oneillCovLap4D R U`:
    1. Exact symmetry `∑ x, ⟨η x, M_FP ξ x⟩_F = ∑ x, ⟨ξ x, M_FP η x⟩_F`;
    2. Exact Dirichlet quadratic form `∑ x, ⟨ξ x, M_FP ξ x⟩_F = ∑ e, ‖D_U ξ e‖_F² ≥ 0`;
    3. Universal spectral upper bound `∑ x, ⟨ξ x, M_FP ξ x⟩_F ≤ 16 * ∑ x, ‖ξ x‖_F²`. -/
theorem oneillCovLap4D_quadForm_eq_and_le_sixteen {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (R : ContUnitaryRep G d) (U : Link4D N → G)
    (η ξ : Site4D N → Matrix (Fin d) (Fin d) ℂ) :
    (∑ x : Site4D N, frobInner (η x) (oneillCovLap4D R U ξ x)) =
      (∑ x : Site4D N, frobInner (ξ x) (oneillCovLap4D R U η x)) ∧
    (∑ x : Site4D N, frobInner (ξ x) (oneillCovLap4D R U ξ x)) =
      (∑ e : Link4D N, frobNorm (oneillCovDiff4D R U ξ e) ^ 2) ∧
    0 ≤ (∑ x : Site4D N, frobInner (ξ x) (oneillCovLap4D R U ξ x)) ∧
    (∑ x : Site4D N, frobInner (ξ x) (oneillCovLap4D R U ξ x)) ≤
      16 * ∑ x : Site4D N, frobNorm (ξ x) ^ 2 := by
  have hsym : (∑ x : Site4D N, frobInner (η x) (oneillCovLap4D R U ξ x)) =
      ∑ x : Site4D N, frobInner (ξ x) (oneillCovLap4D R U η x) := by
    rw [frobInner_oneillCovLap4D_eq_dirichlet R U η ξ,
      frobInner_oneillCovLap4D_eq_dirichlet R U ξ η]
    exact Finset.sum_congr rfl fun e _ ↦ frobInner_symm _ _
  have hquad : (∑ x : Site4D N, frobInner (ξ x) (oneillCovLap4D R U ξ x)) =
      ∑ e : Link4D N, frobNorm (oneillCovDiff4D R U ξ e) ^ 2 := by
    rw [frobInner_oneillCovLap4D_eq_dirichlet R U ξ ξ]
    exact Finset.sum_congr rfl fun e _ ↦ frobInner_self_eq_frobNorm_sq _
  have hnn : 0 ≤ ∑ x : Site4D N, frobInner (ξ x) (oneillCovLap4D R U ξ x) := by
    rw [hquad]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hle16 : (∑ x : Site4D N, frobInner (ξ x) (oneillCovLap4D R U ξ x)) ≤
      16 * ∑ x : Site4D N, frobNorm (ξ x) ^ 2 := by
    rw [frobInner_oneillCovLap4D_eq_dirichlet R U ξ ξ, Fintype.sum_prod_type, Finset.sum_comm]
    have hμ_le : ∀ μ : Fin 4,
        (∑ x : Site4D N,
          frobInner (oneillCovDiff4D R U ξ (x, μ)) (oneillCovDiff4D R U ξ (x, μ))) ≤
        4 * ∑ x : Site4D N, frobNorm (ξ x) ^ 2 := by
      intro μ
      calc (∑ x : Site4D N,
              frobInner (oneillCovDiff4D R U ξ (x, μ)) (oneillCovDiff4D R U ξ (x, μ)))
          ≤ ∑ x : Site4D N,
              (2 * frobInner (oneillAd R (U (x, μ)) (ξ (shiftSite4D x μ)))
                  (oneillAd R (U (x, μ)) (ξ (shiftSite4D x μ))) +
                2 * frobInner (ξ x) (ξ x)) :=
            Finset.sum_le_sum fun x _ ↦ frobInner_sub_self_le_two_sum _ _
        _ = 2 * (∑ x : Site4D N, frobInner (ξ (shiftSite4D x μ)) (ξ (shiftSite4D x μ))) +
            2 * (∑ x : Site4D N, frobInner (ξ x) (ξ x)) := by
            simp_rw [frobInner_oneillAd_both R]
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ = 4 * ∑ x : Site4D N, frobNorm (ξ x) ^ 2 := by
            have hsh : (∑ x : Site4D N, frobInner (ξ (shiftSite4D x μ)) (ξ (shiftSite4D x μ))) =
                ∑ x : Site4D N, frobInner (ξ x) (ξ x) :=
              Equiv.sum_comp (shiftSiteEquiv4D N μ) (fun y ↦ frobInner (ξ y) (ξ y))
            rw [hsh]
            simp_rw [frobInner_self_eq_frobNorm_sq]
            ring
    calc (∑ μ : Fin 4, ∑ x : Site4D N,
            frobInner (oneillCovDiff4D R U ξ (x, μ)) (oneillCovDiff4D R U ξ (x, μ)))
        ≤ ∑ _μ : Fin 4, (4 * ∑ x : Site4D N, frobNorm (ξ x) ^ 2) :=
          Finset.sum_le_sum fun μ _ ↦ hμ_le μ
      _ = 16 * ∑ x : Site4D N, frobNorm (ξ x) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  exact ⟨hsym, hquad, hnn, hle16⟩

/-- **UNCS2b (`oneillCurvForm4D_ge_three_div_64_of_lap_eq`):**
    **Unconditional 4D O'Neill Orbit-Space Curvature Lower Bound** (zero `β`-uniform lower gap
    assumption on `M_FP(U)`!): for ANY `ContUnitaryRep G d`, ANY link configuration `U` on any
    4D torus `N`, ANY vertical bracket field `v : Site4D N → Matrix (Fin d) (Fin d) ℂ`, and ANY
    solution `ζ` of `oneillCovLap4D R U ζ = v`,
    `(3 / 64 : ℝ) * ∑ x, frobNorm (v x) ^ 2 ≤ oneillCurvForm4D v ζ`. -/
theorem oneillCurvForm4D_ge_three_div_64_of_lap_eq {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (R : ContUnitaryRep G d) (U : Link4D N → G)
    (v ζ : Site4D N → Matrix (Fin d) (Fin d) ℂ)
    (hlap : oneillCovLap4D R U ζ = v) :
    (3 / 64 : ℝ) * (∑ x : Site4D N, frobNorm (v x) ^ 2) ≤ oneillCurvForm4D v ζ := by
  let B : (Site4D N → Matrix (Fin d) (Fin d) ℂ) →
      (Site4D N → Matrix (Fin d) (Fin d) ℂ) → ℝ :=
    fun α β ↦ ∑ e : Link4D N, frobInner (oneillCovDiff4D R U α e) (oneillCovDiff4D R U β e)
  have hB_eq : ∀ α β, B α β = ∑ x : Site4D N, frobInner (α x) (oneillCovLap4D R U β x) :=
    fun α β ↦ (frobInner_oneillCovLap4D_eq_dirichlet R U α β).symm
  have hBvζ : B v ζ = ∑ x : Site4D N, frobNorm (v x) ^ 2 := by
    rw [hB_eq, hlap]
    exact Finset.sum_congr rfl fun x _ ↦ frobInner_self_eq_frobNorm_sq _
  have hBζζ : B ζ ζ = ∑ x : Site4D N, frobInner (v x) (ζ x) := by
    rw [hB_eq, hlap]
    exact Finset.sum_congr rfl fun x _ ↦ frobInner_symm _ _
  have hBζζ_nn : 0 ≤ B ζ ζ := by
    rw [hB_eq]; exact (oneillCovLap4D_quadForm_eq_and_le_sixteen R U ζ ζ).2.2.1
  have hBvv_le : B v v ≤ 16 * ∑ x : Site4D N, frobNorm (v x) ^ 2 := by
    rw [hB_eq]; exact (oneillCovLap4D_quadForm_eq_and_le_sixteen R U v v).2.2.2
  have hcs : (B v ζ) ^ 2 ≤ B v v * B ζ ζ := by
    have hquad_nn : ∀ t : ℝ, 0 ≤ B v v - 2 * t * B v ζ + t ^ 2 * B ζ ζ := by
      intro t
      have hdiff : ∀ e : Link4D N,
          oneillCovDiff4D R U (fun x ↦ v x - t • ζ x) e =
            oneillCovDiff4D R U v e - t • oneillCovDiff4D R U ζ e := by
        intro e
        unfold oneillCovDiff4D oneillAd
        simp only [Matrix.mul_sub, Matrix.sub_mul, Algebra.mul_smul_comm,
          Algebra.smul_mul_assoc, smul_sub]
        abel
      have h0 : 0 ≤ B (fun x ↦ v x - t • ζ x) (fun x ↦ v x - t • ζ x) := by
        dsimp only [B]
        exact Finset.sum_nonneg fun e _ ↦ by rw [frobInner_self_eq_frobNorm_sq]; positivity
      have hexp : B (fun x ↦ v x - t • ζ x) (fun x ↦ v x - t • ζ x) =
          B v v - 2 * t * B v ζ + t ^ 2 * B ζ ζ := by
        dsimp only [B]
        have hterm : ∀ e : Link4D N,
            frobInner (oneillCovDiff4D R U (fun x ↦ v x - t • ζ x) e)
              (oneillCovDiff4D R U (fun x ↦ v x - t • ζ x) e) =
            frobInner (oneillCovDiff4D R U v e) (oneillCovDiff4D R U v e) -
              2 * t * frobInner (oneillCovDiff4D R U v e) (oneillCovDiff4D R U ζ e) +
              t ^ 2 * frobInner (oneillCovDiff4D R U ζ e) (oneillCovDiff4D R U ζ e) := by
          intro e
          rw [hdiff e, frobInner_sub_left, frobInner_sub_right, frobInner_sub_right,
            frobInner_smul_left, frobInner_smul_right, frobInner_smul_right, frobInner_smul_left,
            frobInner_symm (oneillCovDiff4D R U ζ e) (oneillCovDiff4D R U v e)]
          ring
        simp_rw [hterm]
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      linarith
    by_cases hζ0 : B ζ ζ = 0
    · by_contra hgt
      push Not at hgt
      rw [hζ0, mul_zero] at hgt
      have hne : B v ζ ≠ 0 := by intro h0; rw [h0] at hgt; norm_num at hgt
      have hq := hquad_nn ((B v v + 1) / (2 * B v ζ))
      rw [hζ0, mul_zero, add_zero] at hq
      have hcan : 2 * ((B v v + 1) / (2 * B v ζ)) * B v ζ = B v v + 1 := by
        field_simp [hne]
      linarith
    · have hζ_pos : 0 < B ζ ζ := lt_of_le_of_ne hBζζ_nn (Ne.symm hζ0)
      have hq := hquad_nn (B v ζ / B ζ ζ)
      have hmul := mul_nonneg hq hζ_pos.le
      have halg : (B v v - 2 * (B v ζ / B ζ ζ) * B v ζ + (B v ζ / B ζ ζ) ^ 2 * B ζ ζ) * B ζ ζ =
          B v v * B ζ ζ - (B v ζ) ^ 2 := by
        field_simp [hζ_pos.ne']
        ring
      linarith
  set S : ℝ := ∑ x : Site4D N, frobNorm (v x) ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [hBvζ, hBζζ] at hcs
  have hsum_nn : 0 ≤ ∑ x : Site4D N, frobInner (v x) (ζ x) := by rwa [← hBζζ]
  have hstep : S ^ 2 ≤ 16 * S * (∑ x : Site4D N, frobInner (v x) (ζ x)) :=
    hcs.trans (mul_le_mul_of_nonneg_right hBvv_le hsum_nn)
  have h16_le : (1 / 16 : ℝ) * S ≤ ∑ x : Site4D N, frobInner (v x) (ζ x) := by
    by_cases hS0 : S = 0
    · rw [hS0, mul_zero]; rwa [← hBζζ]
    · have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
      have hfac : S * S ≤ S * (16 * ∑ x : Site4D N, frobInner (v x) (ζ x)) := by linarith
      have hle := le_of_mul_le_mul_left hfac hS_pos
      linarith
  unfold oneillCurvForm4D
  linarith

/-- **UNCS2c (`oneillCurvForm4D_eq_zero_of_comm`):**
    On every commuting (`4D U(1)` / Cartan) tangent pair `(X, Y)` (`∀ e, matCommC (X e) (Y e) =
    0`), the O'Neill vertical bracket and curvature form vanish identically (`= 0`) for every
    `ζ`. -/
theorem oneillCurvForm4D_eq_zero_of_comm {d : ℕ} {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (X Y : Link4D N → Matrix (Fin d) (Fin d) ℂ)
    (hcomm : ∀ e : Link4D N, matCommC (X e) (Y e) = 0)
    (ζ : Site4D N → Matrix (Fin d) (Fin d) ℂ) :
    oneillCurvForm4D (oneillVertBracket4D X Y) ζ = 0 := by
  have hv0 : ∀ x : Site4D N, oneillVertBracket4D X Y x = 0 := fun x ↦ by
    unfold oneillVertBracket4D
    simp [hcomm]
  unfold oneillCurvForm4D
  simp [hv0]

/-- Second-order Taylor plaquette product
    `(1 + a A₁ + (a²/2) A₁²) (1 + a A₂ + (a²/2) A₂²) (1 - a A₁ + (a²/2) A₁²)
      (1 - a A₂ + (a²/2) A₂²) - 1`. -/
def plaqTaylor2 {d : ℕ} (a : ℝ) (A₁ A₂ : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  let e1p := (1 : Matrix (Fin d) (Fin d) ℂ) + a • A₁ + ((a ^ 2 / 2 : ℝ) • (A₁ * A₁))
  let e2p := (1 : Matrix (Fin d) (Fin d) ℂ) + a • A₂ + ((a ^ 2 / 2 : ℝ) • (A₂ * A₂))
  let e1m := (1 : Matrix (Fin d) (Fin d) ℂ) - a • A₁ + ((a ^ 2 / 2 : ℝ) • (A₁ * A₁))
  let e2m := (1 : Matrix (Fin d) (Fin d) ℂ) - a • A₂ + ((a ^ 2 / 2 : ℝ) • (A₂ * A₂))
  e1p * e2p * e1m * e2m - 1

/-- **UNCS2d (`plaq_bch_commutator_vs_abelian_zero`):**
    Exact algebraic second-order BCH plaquette identity (`flux2.txt` `F4`/`F7`):
    for all `A₁ A₂ : Matrix (Fin d) (Fin d) ℂ` and `a : ℝ`,
    `plaqTaylor2 a A₁ A₂ = (a ^ 2) • matCommC A₁ A₂ + (a ^ 3) • R(a, A₁, A₂)`
    where `R` is an explicit polynomial in `a, A₁, A₂`; hence the `O(a²)` plaquette commutator
    vanishes identically whenever `A₁ * A₂ = A₂ * A₁` (`4D U(1)`). -/
theorem plaq_bch_commutator_vs_abelian_zero {d : ℕ} (a : ℝ) (A₁ A₂ : Matrix (Fin d) (Fin d) ℂ) :
    ∃ R : Matrix (Fin d) (Fin d) ℂ,
      plaqTaylor2 a A₁ A₂ = (a ^ 2) • matCommC A₁ A₂ + (a ^ 3) • R ∧
      (A₁ * A₂ = A₂ * A₁ → matCommC A₁ A₂ = 0) := by
  let B₁ := A₁ * A₁
  let B₂ := A₂ * A₂
  -- Direct expansion via `P = e1p * e2p` and `Q = e1m * e2m`:
  let P1 : Matrix (Fin d) (Fin d) ℂ := A₁ + A₂
  let P2 : Matrix (Fin d) (Fin d) ℂ := (1 / 2 : ℝ) • B₁ + A₁ * A₂ + (1 / 2 : ℝ) • B₂
  let P3 : Matrix (Fin d) (Fin d) ℂ := (1 / 2 : ℝ) • (A₁ * B₂ + B₁ * A₂)
  let P4 : Matrix (Fin d) (Fin d) ℂ := (1 / 4 : ℝ) • (B₁ * B₂)
  let Q1 : Matrix (Fin d) (Fin d) ℂ := -(A₁ + A₂)
  let Q2 : Matrix (Fin d) (Fin d) ℂ := (1 / 2 : ℝ) • B₁ + A₁ * A₂ + (1 / 2 : ℝ) • B₂
  let Q3 : Matrix (Fin d) (Fin d) ℂ := -((1 / 2 : ℝ) • (A₁ * B₂ + B₁ * A₂))
  let Q4 : Matrix (Fin d) (Fin d) ℂ := (1 / 4 : ℝ) • (B₁ * B₂)
  let R_full : Matrix (Fin d) (Fin d) ℂ :=
    (P3 + P2 * Q1 + P1 * Q2 + Q3) +
      a • (P4 + P3 * Q1 + P2 * Q2 + P1 * Q3 + Q4) +
      (a ^ 2) • (P4 * Q1 + P3 * Q2 + P2 * Q3 + P1 * Q4) +
      (a ^ 3) • (P4 * Q2 + P3 * Q3 + P2 * Q4) +
      (a ^ 4) • (P4 * Q3 + P3 * Q4) +
      (a ^ 5) • (P4 * Q4)
  refine ⟨R_full, ?_, fun hcomm ↦ by unfold matCommC; rw [hcomm, sub_self]⟩
  have he12p :
      ((1 : Matrix (Fin d) (Fin d) ℂ) + a • A₁ + ((a ^ 2 / 2 : ℝ) • B₁)) *
        ((1 : Matrix (Fin d) (Fin d) ℂ) + a • A₂ + ((a ^ 2 / 2 : ℝ) • B₂)) =
      1 + a • P1 + (a ^ 2) • P2 + (a ^ 3) • P3 + (a ^ 4) • P4 := by
    dsimp only [P1, P2, P3, P4]
    simp only [add_mul, mul_add, one_mul, mul_one, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      smul_add, smul_smul]
    module
  have he12m :
      ((1 : Matrix (Fin d) (Fin d) ℂ) - a • A₁ + ((a ^ 2 / 2 : ℝ) • B₁)) *
        ((1 : Matrix (Fin d) (Fin d) ℂ) - a • A₂ + ((a ^ 2 / 2 : ℝ) • B₂)) =
      1 + a • Q1 + (a ^ 2) • Q2 + (a ^ 3) • Q3 + (a ^ 4) • Q4 := by
    dsimp only [Q1, Q2, Q3, Q4]
    simp only [add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_add, smul_sub, smul_neg, smul_smul]
    module
  have hcoeff1 : P1 + Q1 = 0 := by dsimp only [P1, Q1]; abel
  have hcoeff2 : P2 + P1 * Q1 + Q2 = matCommC A₁ A₂ := by
    dsimp only [P1, P2, Q1, Q2, B₁, B₂, matCommC]
    simp only [add_mul, mul_add, mul_neg]
    module
  dsimp only [plaqTaylor2]
  rw [Matrix.mul_assoc _ _
      ((1 : Matrix (Fin d) (Fin d) ℂ) - a • A₂ + ((a ^ 2 / 2 : ℝ) • (A₂ * A₂))),
    he12p, he12m]
  have hexp_pq :
      (1 + a • P1 + (a ^ 2) • P2 + (a ^ 3) • P3 + (a ^ 4) • P4) *
        (1 + a • Q1 + (a ^ 2) • Q2 + (a ^ 3) • Q3 + (a ^ 4) • Q4) - 1 =
      a • (P1 + Q1) + (a ^ 2) • (P2 + P1 * Q1 + Q2) + (a ^ 3) • R_full := by
    dsimp only [R_full]
    simp only [add_mul, mul_add, one_mul, mul_one, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      smul_add, smul_smul]
    module
  rw [hexp_pq, hcoeff1, smul_zero, zero_add, hcoeff2]

end ONeillOrbitCurvature4D

/-! ## Part 3 (`UNCS3`): Contractible Axial-Comb Gauge Invariance & Coarse-Ball Curvature Bridge -/

section ContractibleAxialGaugeBridge

private lemma card_boxPlaqs4D_le (M R : ℕ) [NeZero M] (z₀ : Site4D (cube4 M)) :
    (boxPlaqs4D M R z₀).card ≤ 6 * (R + 1) ^ 4 := by
  let f : Plaquette4D (cube4 M) →
      (Fin 4 → Fin (R + 1)) × {pq : Fin 4 × Fin 4 // pq.1 < pq.2} :=
    fun p ↦ (fun α ↦ ⟨min (relBoxCoord4D z₀ p.1 α) R, by omega⟩, p.2)
  have hinj : Set.InjOn f (boxPlaqs4D M R z₀ : Set (Plaquette4D (cube4 M))) := by
    intro p hp q hq hfg
    simp only [Finset.mem_coe, boxPlaqs4D, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    have h2 : p.2 = q.2 := congrArg (fun t ↦ t.2) hfg
    have h1 : p.1 = q.1 := by
      ext α
      have hα := congrArg (fun t ↦ (t.1 α).val) hfg
      dsimp only [f] at hα
      rw [Nat.min_eq_left (hp α), Nat.min_eq_left (hq α)] at hα
      have hsub : p.1 α - z₀ α = q.1 α - z₀ α := ZMod.val_injective M hα
      exact sub_left_inj.mp hsub
    exact Prod.ext h1 h2
  have hle := Finset.card_le_card_of_injOn f (fun _ _ ↦ Finset.mem_univ _) hinj
  have hcard : (Finset.univ :
      Finset ((Fin 4 → Fin (R + 1)) × {pq : Fin 4 × Fin 4 // pq.1 < pq.2})).card =
      6 * (R + 1) ^ 4 := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_pi, Fintype.card_fin]
    have h6 : Fintype.card {pq : Fin 4 × Fin 4 // pq.1 < pq.2} = 6 := by decide
    rw [h6]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  omega

/-- **UNCS3a (`plaqCubeCellField_boxAxialGauge4D_eq_and_frob_le`):**
    Combines `UCPC1` (`boxAxialGauge4D_plaqLadder_deficit_and_frob_le`) with exact local gauge
    invariance of `plaqCubeCellField` (`plaqCubeCellField_gauge_inv_of_conj`) on ANY compact group
    `G` (zero `[SimplyConnectedSpace G]` hypothesis!) and contractible box `R_b + 1 < M`:
    1. `plaqCubeCellField s x (boxAxialGauge4D U z₀) = plaqCubeCellField s x U` for all `x`;
    2. `wilsonAction4D s β (boxAxialGauge4D U z₀) = wilsonAction4D s β U` and
       `wilsonBoltzmann4D s β (boxAxialGauge4D U z₀) = wilsonBoltzmann4D s β U`;
    3. Every interior link `V_ax (x, μ) := boxAxialGauge4D U z₀ (x, μ)` (`∀ α, relBoxCoord4D z₀ x α
       ≤ R_b`) satisfies
       `frobNorm (R.ρ (V_ax (x, μ)) - 1) ^ 2 ≤
          6 * (R_b : ℝ) * ∑ p ∈ boxPlaqs4D M R_b z₀,
            ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D U p))`. -/
theorem plaqCubeCellField_boxAxialGauge4D_eq_and_frob_le
    {G : Type*} [Group G] [TopologicalSpace G] {d M R_b : ℕ} [NeZero M]
    (hRM : R_b + 1 < M)
    (R : ContUnitaryRep G d) {s : G → ℝ} (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (β : ℝ) (U : Link4D (cube4 M) → G) (z₀ : Site4D (cube4 M)) :
    (∀ x : Site4D (cube4 M),
      plaqCubeCellField s x (boxAxialGauge4D U z₀) = plaqCubeCellField s x U) ∧
    wilsonAction4D s β (boxAxialGauge4D U z₀) = wilsonAction4D s β U ∧
    wilsonBoltzmann4D s β (boxAxialGauge4D U z₀) = wilsonBoltzmann4D s β U ∧
    (∀ (x : Site4D (cube4 M)) (μ : Fin 4),
      (∀ α : Fin 4, relBoxCoord4D z₀ x α ≤ R_b) →
      frobNorm (R.ρ (boxAxialGauge4D U z₀ (x, μ)) - 1) ^ 2 ≤
        6 * (R_b : ℝ) *
          ∑ p ∈ boxPlaqs4D M R_b z₀, ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D U p))) := by
  refine ⟨fun x ↦ plaqCubeCellField_gauge_inv_of_conj hs_conj x _ U,
    wilsonAction4D_gauge_invariant s hs_conj β _ U,
    wilsonBoltzmann4D_gauge_invariant s hs_conj β _ U,
    fun x μ hx ↦ ?_⟩
  have hucpc := (boxAxialGauge4D_plaqLadder_deficit_and_frob_le hRM R U z₀ x hx μ).2.2
  have hfn : frobNorm (R.ρ (boxAxialGauge4D U z₀ (x, μ)) - 1) ^ 2 =
      ∑ i : Fin d, ∑ j : Fin d,
        Complex.normSq
          (R.ρ (boxAxialGauge4D U z₀ (x, μ)) i j - (1 : Matrix (Fin d) (Fin d) ℂ) i j) := by
    rw [← frobInner_self_eq_frobNorm_sq, frobInner_apply_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Complex.normSq_apply]
    simp only [Matrix.sub_apply, Complex.sub_re, Complex.sub_im]
  rw [hfn]
  exact hucpc

/-- **UNCS3b (`boxAxialGauge4D_smallField_frob_ball_of_plaq_bound`):**
    Uniform contractible-box small-field Frobenius ball bound (`R_b + 1 < M`, zero
    `[SimplyConnectedSpace G]`): if every plaquette in `boxPlaqs4D M R_b z₀` satisfies
    `((d : ℝ) - charPlaq G R (plaquetteHolonomy4D U p)) ≤ ε_p` (`0 ≤ ε_p`), then every interior
    link of `boxAxialGauge4D U z₀` lies in the explicit Frobenius ball
    `frobNorm (R.ρ (boxAxialGauge4D U z₀ (x, μ)) - 1) ^ 2 ≤ 36 * R_b * (R_b + 1) ^ 4 * ε_p`. -/
theorem boxAxialGauge4D_smallField_frob_ball_of_plaq_bound
    {G : Type*} [Group G] [TopologicalSpace G] {d M R_b : ℕ} [NeZero M]
    (hRM : R_b + 1 < M)
    (R : ContUnitaryRep G d) (U : Link4D (cube4 M) → G) (z₀ : Site4D (cube4 M))
    {ε_p : ℝ} (hε : 0 ≤ ε_p)
    (hplaq : ∀ p ∈ boxPlaqs4D M R_b z₀,
      ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D U p)) ≤ ε_p)
    (x : Site4D (cube4 M)) (μ : Fin 4)
    (hx : ∀ α : Fin 4, relBoxCoord4D z₀ x α ≤ R_b) :
    frobNorm (R.ρ (boxAxialGauge4D U z₀ (x, μ)) - 1) ^ 2 ≤
      36 * (R_b : ℝ) * ((R_b : ℝ) + 1) ^ 4 * ε_p := by
  have hstep := (plaqCubeCellField_boxAxialGauge4D_eq_and_frob_le hRM R
    (s := fun _ ↦ 0) (fun _ _ ↦ rfl) 0 U z₀).2.2.2 x μ hx
  have hsum_le :
      (∑ p ∈ boxPlaqs4D M R_b z₀, ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D U p))) ≤
        ((boxPlaqs4D M R_b z₀).card : ℝ) * ε_p := by
    calc (∑ p ∈ boxPlaqs4D M R_b z₀, ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D U p)))
        ≤ ∑ _p ∈ boxPlaqs4D M R_b z₀, ε_p := Finset.sum_le_sum hplaq
      _ = ((boxPlaqs4D M R_b z₀).card : ℝ) * ε_p := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcard_le : ((boxPlaqs4D M R_b z₀).card : ℝ) ≤ 6 * ((R_b : ℝ) + 1) ^ 4 := by
    exact_mod_cast card_boxPlaqs4D_le M R_b z₀
  have h1 : 6 * (R_b : ℝ) *
      (∑ p ∈ boxPlaqs4D M R_b z₀, ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D U p))) ≤
      6 * (R_b : ℝ) * (6 * ((R_b : ℝ) + 1) ^ 4 * ε_p) :=
    mul_le_mul_of_nonneg_left
      (hsum_le.trans (mul_le_mul_of_nonneg_right hcard_le hε)) (by positivity)
  have h2 : 6 * (R_b : ℝ) * (6 * ((R_b : ℝ) + 1) ^ 4 * ε_p) =
      36 * (R_b : ℝ) * ((R_b : ℝ) + 1) ^ 4 * ε_p := by ring
  linarith

end ContractibleAxialGaugeBridge

/-! ## Part 4 (`UNCS4`): Rate-Free / Logarithmic-Rate `hrot`, All-Order `UCPC3` `hoffB`, &
Master Continuum + Quotient Weld (`#199` item 6, `#202` §2.2, `#204` item 6) -/

section LogRateMasterContinuumWeld

/-- **UNCS4a (`tendsto_one_add_abs_log_twoLoopSpacing_neg_rpow`):**
    Along `twoLoopSpacing ℓ_conf M₀ m = (ℓ_conf / M₀) * 2⁻ᵐ`, `(1 + |Real.log a_m|)^(-α) → 0`
    for every `0 < α` (in particular at `USCW2`'s 1-loop Weyl exponent `α = 7 / 11`). -/
theorem tendsto_one_add_abs_log_twoLoopSpacing_neg_rpow
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {α : ℝ} (hα : 0 < α) :
    Tendsto
      (fun m : ℕ ↦ (1 + |Real.log (twoLoopSpacing ℓ_conf M₀ m)|) ^ (-α))
      atTop (𝓝 0) := by
  have hM₀ : 0 < M₀ := Nat.pos_of_ne_zero (NeZero.ne M₀)
  obtain ⟨ha_pos, -, -, ha_zero⟩ := twoLoopSpacing_properties hℓ hM₀
  have ha_nhds : Tendsto (twoLoopSpacing ℓ_conf M₀) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ha_zero
      (Eventually.of_forall ha_pos)
  have hlog_bot : Tendsto (fun m : ℕ ↦ Real.log (twoLoopSpacing ℓ_conf M₀ m)) atTop atBot :=
    Real.tendsto_log_nhdsGT_zero.comp ha_nhds
  have habs_top : Tendsto (fun m : ℕ ↦ |Real.log (twoLoopSpacing ℓ_conf M₀ m)|) atTop atTop :=
    tendsto_abs_atBot_atTop.comp hlog_bot
  have hone_top :
      Tendsto (fun m : ℕ ↦ 1 + |Real.log (twoLoopSpacing ℓ_conf M₀ m)|) atTop atTop :=
    tendsto_atTop_add_const_left atTop 1 habs_top
  exact (tendsto_rpow_neg_atTop hα).comp hone_top

/-- **UNCS4b (`faithful_hrot_of_tendsto_o4HaarIso`):**
    Rate-free `hrot` discharge on any `FaithfulGaugeCarrier G d` and arbitrary schedule `β_sc`:
    pure convergence `Tendsto ‖latticeSchwinger ... - o4HaarIsoSchwinger ...‖ atTop (𝓝 0)` for
    `2 ≤ k` implies `hrot` at `rot01Orthogonal (3 / 5) (4 / 5)` for ALL `k : ℕ`, with **zero
    `O(a_m^2)` power-law assumption**. -/
theorem faithful_hrot_of_tendsto_o4HaarIso
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (ℓ_conf : ℝ) {M₀ : ℕ} [NeZero M₀]
    (β_sc : ℕ → ℝ) (K : ℕ → ℕ)
    (hiso_zero : ∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ (F_s : OffDiagSchwartzSubmodule k),
      Tendsto (fun m : ℕ ↦
        let a_m := twoLoopSpacing ℓ_conf M₀ m
        let φ_m := faithfulRescaledCubeField F
          (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₀) m)
          (β_sc m) (cube4 (twoLoopTorusSide M₀ K m))
        ‖latticeSchwinger F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m k F_s.1 -
          o4HaarIsoSchwinger F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m k
            F_s.1‖)
        atTop (𝓝 0)) :
    ∀ (k : ℕ) (F_s : OffDiagSchwartzSubmodule k),
      Tendsto (fun m : ℕ ↦
        latticeSchwinger F.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
            (faithfulRescaledCubeField F
              (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₀) m)
              (β_sc m) (cube4 (twoLoopTorusSide M₀ K m))) k
            (schwartzO4N k (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F_s.1) -
          latticeSchwinger F.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
            (faithfulRescaledCubeField F
              (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₀) m)
              (β_sc m) (cube4 (twoLoopTorusSide M₀ K m))) k F_s.1)
        atTop (𝓝 0) := by
  set R₃₅ := rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)
  intro k F_s
  rcases k with _ | k₁
  · refine tendsto_const_nhds.congr fun m ↦ ?_
    exact (faithfulRescaledCubeField_zero_and_one_pythagorean_rot_eq_zero F
      (twoLoopTorusSide M₀ K) (twoLoopSpacing ℓ_conf M₀) β_sc
      (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₀)) m R₃₅ F_s 0).2.2.2.1.symm
  · rcases k₁ with _ | k₂
    · refine tendsto_const_nhds.congr fun m ↦ ?_
      exact (faithfulRescaledCubeField_zero_and_one_pythagorean_rot_eq_zero F
        (twoLoopTorusSide M₀ K) (twoLoopSpacing ℓ_conf M₀) β_sc
        (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₀)) m R₃₅ 0 F_s).2.2.2.2.2.2.2.symm
    · have hk2 : 2 ≤ k₂ + 2 := Nat.le_add_left 2 k₂
      have h₁ := hiso_zero hk2 (offDiagO4N (k₂ + 2) R₃₅ F_s)
      have h₂ := hiso_zero hk2 F_s
      have hsum_zero : Tendsto (fun m : ℕ ↦
          let a_m := twoLoopSpacing ℓ_conf M₀ m
          let φ_m := faithfulRescaledCubeField F
            (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₀) m)
            (β_sc m) (cube4 (twoLoopTorusSide M₀ K m))
          ‖latticeSchwinger F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m
              (k₂ + 2) (offDiagO4N (k₂ + 2) R₃₅ F_s).1 -
            o4HaarIsoSchwinger F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m
              (k₂ + 2) (offDiagO4N (k₂ + 2) R₃₅ F_s).1‖ +
          ‖latticeSchwinger F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m
              (k₂ + 2) F_s.1 -
            o4HaarIsoSchwinger F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m
              (k₂ + 2) F_s.1‖) atTop (𝓝 0) := by
        simpa only [add_zero] using h₁.add h₂
      refine tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hsum_zero)
      exact (o4HaarIsoSchwinger_invariant_and_defect_le F.wilsonPlaq (β_sc m)
        (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
        (faithfulRescaledCubeField F
          (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₀) m)
          (β_sc m) (cube4 (twoLoopTorusSide M₀ K m))) (k₂ + 2) R₃₅ F_s.1).2

/-- **UNCS4c (`faithful_hrot_of_log_rate`):**
    Logarithmic-rate `hrot` discharge (`O((1 + |Real.log a_m|)^(-α))`, `0 < α`, including
    `USCW2`'s `α = 7 / 11`), with zero `O(a_m^2)` power-law requirement. -/
theorem faithful_hrot_of_log_rate
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    (β_sc : ℕ → ℝ) (K : ℕ → ℕ)
    (hiso_log : ∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ (F_s : OffDiagSchwartzSubmodule k),
      ∃ (C_F α : ℝ), 0 < α ∧ ∀ᶠ m : ℕ in atTop,
        let a_m := twoLoopSpacing ℓ_conf M₀ m
        let φ_m := faithfulRescaledCubeField F
          (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₀) m)
          (β_sc m) (cube4 (twoLoopTorusSide M₀ K m))
        ‖latticeSchwinger F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m k F_s.1 -
          o4HaarIsoSchwinger F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m k
            F_s.1‖ ≤
          C_F * (1 + |Real.log a_m|) ^ (-α)) :
    ∀ (k : ℕ) (F_s : OffDiagSchwartzSubmodule k),
      Tendsto (fun m : ℕ ↦
        latticeSchwinger F.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
            (faithfulRescaledCubeField F
              (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₀) m)
              (β_sc m) (cube4 (twoLoopTorusSide M₀ K m))) k
            (schwartzO4N k (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F_s.1) -
          latticeSchwinger F.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
            (faithfulRescaledCubeField F
              (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₀) m)
              (β_sc m) (cube4 (twoLoopTorusSide M₀ K m))) k F_s.1)
        atTop (𝓝 0) := by
  refine faithful_hrot_of_tendsto_o4HaarIso F ℓ_conf β_sc K fun {k} hk F_s ↦ ?_
  obtain ⟨C_F, α, hα, hev⟩ := hiso_log hk F_s
  have hlog0 := tendsto_one_add_abs_log_twoLoopSpacing_neg_rpow hℓ (M₀ := M₀) hα
  have hmul0 :
      Tendsto (fun m : ℕ ↦ C_F * (1 + |Real.log (twoLoopSpacing ℓ_conf M₀ m)|) ^ (-α))
        atTop (𝓝 0) := by
    simpa only [mul_zero] using hlog0.const_mul C_F
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hev hmul0

/-- **UNCS4d (`faithful_hoffB_all_orders_of_single_pyr_subexp_moment`):**
    Upgrades `UCPC3` (`faithful_hoffB_of_single_pyr_subexp_moment`) from `2 ≤ k` to ALL
    correlation orders `k : ℕ` (`k = 0, 1` via `ROB2b`, `k ≥ 2` via `UCPC3`) with `1 ≤ C₀_sc`. -/
theorem faithful_hoffB_all_orders_of_single_pyr_subexp_moment
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    (β_sc : ℕ → ℝ) (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop)
    {R₀ : ℕ} (hR₀ : 1 ≤ R₀) {C_pyr : ℝ} (hC_pyr : 0 < C_pyr)
    (aSeq : ℕ → ℕ → ℝ)
    (hpyr_mom : ∀ (s k : ℕ), 2 ≤ k → ∀ᶠ m : ℕ in atTop,
      let M_c := uvCoarseSide M₁ K s m
      let Nc := cube4 M_c
      let r := m - s
      let Z_m := canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m
      let φ_f := faithfulRescaledCubeField F_sc Z_m (β_sc m) (scaleBox4D r Nc)
      ∀ y : Site4D (scaleBox4D r Nc),
        (∫ V : Link4D Nc → G_sc,
            iterStapledBoltzmann4D G_sc F_sc.wilsonPlaq (aSeq m) (β_sc m) Nc r V *
              iterTrajExpect G_sc F_sc.wilsonPlaq (aSeq m) (β_sc m) Nc r V
                (fun ω ↦ |pyrCondExpect G_sc F_sc.wilsonPlaq (aSeq m) (β_sc m) M_c r R₀
                  (coarseProjSite r y) (fun U ↦ φ_f y U) V ω| ^ k)
            ∂(linkHaar4D G_sc Nc)) /
          wilsonPartition4D G_sc F_sc.wilsonPlaq (β_sc m) (scaleBox4D r Nc) ≤
        (C_pyr * ((twoLoopSpacing ℓ_conf M₁ s)⁻¹) ^ 4) ^ k * (k.factorial : ℝ)) :
    ∃ C₀_sc : ℝ, 1 ≤ C₀_sc ∧
      ∀ (k : ℕ) {δ : ℝ}, 0 < δ → ∀ᶠ m : ℕ in atTop,
        ∀ y ∈ offDiagShell4D k δ,
          y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
          |siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (twoLoopSpacing ℓ_conf M₁ m)
              (faithfulRescaledCubeField F_sc
                (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) (β_sc m)
                (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤
            C₀_sc ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3))) := by
  obtain ⟨C₀, hC₀_pos, hge2⟩ := faithful_hoffB_of_single_pyr_subexp_moment F_sc hℓ β_sc K hK_top
    hR₀ hC_pyr aSeq hpyr_mom
  have hM₁_pos : 0 < M₁ := Nat.pos_of_ne_zero (NeZero.ne M₁)
  refine ⟨max 1 C₀, le_max_left 1 C₀, fun k {δ} hδ ↦ ?_⟩
  rcases k with _ | k₁
  · refine Eventually.of_forall fun m y _ _ ↦ ?_
    have : NeZero (twoLoopTorusSide M₁ K m) := ⟨(twoLoopTorusSide_pos hM₁_pos K m).ne'⟩
    have h0 := (siteCorr_faithfulRescaledCubeField_zero_and_one F_sc
      (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) (β_sc m)
      (twoLoopSpacing ℓ_conf M₁ m) (cube4 (twoLoopTorusSide M₁ K m)) y (fun _ ↦ 0)).1
    rw [h0, abs_one]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, one_pow, one_mul, Nat.cast_zero,
      mul_zero, zero_add]
    have hz_nn : (0 : ℝ) ≤ δ ^ (-(3 : ℤ)) := zpow_nonneg hδ.le _
    linarith
  · rcases k₁ with _ | k₂
    · refine Eventually.of_forall fun m y _ _ ↦ ?_
      have : NeZero (twoLoopTorusSide M₁ K m) := ⟨(twoLoopTorusSide_pos hM₁_pos K m).ne'⟩
      have h1 := (siteCorr_faithfulRescaledCubeField_zero_and_one F_sc
        (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) (β_sc m)
        (twoLoopSpacing ℓ_conf M₁ m) (cube4 (twoLoopTorusSide M₁ K m)) (fun i ↦ Fin.elim0 i) y).2
      rw [h1, abs_zero]
      have hC_nn : 0 ≤ max 1 C₀ := le_trans zero_le_one (le_max_left 1 C₀)
      have hz_nn : (0 : ℝ) ≤ δ ^ (-(4 * ((1 : ℕ) : ℤ) + 3)) := zpow_nonneg hδ.le _
      positivity
    · have hk2 : 2 ≤ k₂ + 2 := Nat.le_add_left 2 k₂
      filter_upwards [hge2 hk2 hδ] with m hm y hy_sh hy_bl
      have h2 := (hm y hy_sh hy_bl).2
      have hpow_le : C₀ ^ (k₂ + 2) ≤ (max 1 C₀) ^ (k₂ + 2) :=
        pow_le_pow_left₀ hC₀_pos.le (le_max_right 1 C₀) (k₂ + 2)
      have hz_nn : (0 : ℝ) ≤ δ ^ (-(4 * ((k₂ + 2 : ℕ) : ℤ) + 3)) := zpow_nonneg hδ.le _
      have hfac_nn : (0 : ℝ) ≤ ((Nat.factorial (k₂ + 2) : ℝ)) ^ 2 *
          (1 + δ ^ (-(4 * ((k₂ + 2 : ℕ) : ℤ) + 3))) := by positivity
      calc |siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (twoLoopSpacing ℓ_conf M₁ m)
              (faithfulRescaledCubeField F_sc
                (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) (β_sc m)
                (cube4 (twoLoopTorusSide M₁ K m))) (k₂ + 2) y|
          ≤ C₀ ^ (k₂ + 2) * (Nat.factorial (k₂ + 2) : ℝ) ^ 2 *
              (1 + δ ^ (-(4 * ((k₂ + 2 : ℕ) : ℤ) + 3))) := h2
        _ ≤ (max 1 C₀) ^ (k₂ + 2) * (Nat.factorial (k₂ + 2) : ℝ) ^ 2 *
              (1 + δ ^ (-(4 * ((k₂ + 2 : ℕ) : ℤ) + 3))) := by
            rw [mul_assoc, mul_assoc]
            exact mul_le_mul_of_nonneg_right hpow_le hfac_nn

/-- **UNCS4e (`faithful_master_continuum_and_quotient_weld_of_pyr_logRate_and_source`):**
    Unified Rate-Free / Logarithmic-Rate Master Continuum + Quotient Weld (`#199` item 6,
    `#202` §2.2, `#204` item 6), removing BOTH the multi-point annulus sum AND the `O(a_m^2)`
    Symanzik premise of `USCC4b` / `UPSW4d`:
    welds directly into
    `CentralQuotientLocalEquiv4D.quotient_unpacked_continuum_tuple_of_general_cover_schedule`:
    - `hcold_faithful` (Layer 1 `(UNB)` cold-box input on `(G_sc, F_sc)`),
    - `hpyr_mom` (single-site radius-`R₀` pyramid `L^k` sub-exponential moment → `UCPC3` `hoffB`),
    - `hiso_log` (logarithmic-rate `O((1 + |Real.log a_m|)^(-α))`, `0 < α`, `o4HaarIsoSchwinger`
      decay → `UNCS4c` `hrot`, zero `a_m^2` assumption!),
    - `huv_prop` + `hLat_af` (2-point UV propagator floor + short-distance AF on `(G_sc, F_sc)`),
    - `h2B_source_mc` (`USCC4a` source-carrying 2-loop CDJ + Mandatory-Cover `hUrsell4_lb`), and
    - `hsite_diff_ge2` (cover-to-quotient site-correlator difference `→ 0`),
    delivering `0 < Λ_YM`, Hasenfratz shift, `Nonempty (GroundedYangMills4D G L)`,
    `EuclideanFields`, `OSHasMassGap`, `ursellCumulant4 S T_u ≠ 0`, and AF on **ANY** compact
    connected simple Lie group `(G, L)`! -/
theorem faithful_master_continuum_and_quotient_weld_of_pyr_logRate_and_source
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [SimplyConnectedSpace G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {ρ : ℝ} (hρ : 0 < ρ)
    (Δβ_1loop : ℝ) (f_af_sc : ℝ → ℝ)
    {β_sc : ℝ} {δβ_sc : ℕ → ℝ}
    (hβ_sc : 2 * faithfulOneLoopSlope F_sc ≤ β_sc)
    (hβ_shift : 2 * faithfulOneLoopSlope F_sc ≤ β_sc - Δβ_1loop)
    (hδ_sc_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc m)
    (hδ_sc_zero : Tendsto δβ_sc atTop (𝓝 0))
    (hcold_faithful : ∀ m : ℕ,
      swapDefect4D G_sc F_sc.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F_sc β_sc δβ_sc m) (dyadicConfBase M₀ m) ≤ 1 / 80)
    (s₀ : ℕ)
    (hpyr_and_logRot : ∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
      let β_sc_seq := faithfulTwoLoopBetaSchedule F_sc β_sc δβ_sc
      ∃ (R₀ : ℕ) (_ : 1 ≤ R₀) (C_pyr : ℝ) (_ : 0 < C_pyr) (aSeq : ℕ → ℕ → ℝ)
        (c_uv : ℝ) (_ : 0 < c_uv),
        (∀ (s k : ℕ), 2 ≤ k → ∀ᶠ m : ℕ in atTop,
          let M_c := uvCoarseSide M₀ K s m
          let Nc := cube4 M_c
          let r := m - s
          let Z_m := canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m
          let φ_f := faithfulRescaledCubeField F_sc Z_m (β_sc_seq m) (scaleBox4D r Nc)
          ∀ y : Site4D (scaleBox4D r Nc),
            (∫ V : Link4D Nc → G_sc,
                iterStapledBoltzmann4D G_sc F_sc.wilsonPlaq (aSeq m) (β_sc_seq m) Nc r V *
                  iterTrajExpect G_sc F_sc.wilsonPlaq (aSeq m) (β_sc_seq m) Nc r V
                    (fun ω ↦ |pyrCondExpect G_sc F_sc.wilsonPlaq (aSeq m) (β_sc_seq m) M_c r R₀
                      (coarseProjSite r y) (fun U ↦ φ_f y U) V ω| ^ k)
                ∂(linkHaar4D G_sc Nc)) /
              wilsonPartition4D G_sc F_sc.wilsonPlaq (β_sc_seq m) (scaleBox4D r Nc) ≤
            (C_pyr * ((twoLoopSpacing ℓ_conf M₀ s)⁻¹) ^ 4) ^ k * (k.factorial : ℝ)) ∧
        (∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ (F_s : OffDiagSchwartzSubmodule k),
          ∃ (C_F α : ℝ), 0 < α ∧ ∀ᶠ m : ℕ in atTop,
            let a_m := twoLoopSpacing ℓ_conf M₀ m
            let φ_m := faithfulRescaledCubeField F_sc
              (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m)
              (β_sc_seq m) (cube4 (twoLoopTorusSide M₀ K m))
            ‖latticeSchwinger F_sc.wilsonPlaq (β_sc_seq m)
                (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m k F_s.1 -
              o4HaarIsoSchwinger F_sc.wilsonPlaq (β_sc_seq m)
                (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m k F_s.1‖ ≤
              C_F * (1 + |Real.log a_m|) ^ (-α)) ∧
        (∀ᶠ m : ℕ in atTop,
          let B := deepUVRefBump4D ℓ_conf hℓ s₀
          let β_m := β_sc_seq m
          ∀ x : SpacetimeN 2,
            (reflPairOffDiag B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos).1 x ≠ 0 →
            c_uv ≤ (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m) ^ 2 *
              siteCorr F_sc.wilsonPlaq β_m
                (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
                (centred F_sc.wilsonPlaq β_m
                  (cube4 (twoLoopTorusSide M₀ K m))
                  (plaqCubeCellField F_sc.wilsonPlaq)) 2 x) ∧
        (∀ ε : ℝ, 0 < ε → ∃ r₀_af : ℝ, 0 < r₀_af ∧
          ∀ (r : ℝ), 0 < r → r ≤ r₀_af → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
          ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
            euclidNormSq4 (x 0) ≤ δ ^ 2 →
            euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
            r ^ 8 * (Real.log (1 / r)) ^ 2 *
              |siteCorr F_sc.wilsonPlaq (β_sc_seq m)
                  (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
                  (faithfulRescaledCubeField F_sc
                    (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m)
                    (β_sc_seq m) (cube4 (twoLoopTorusSide M₀ K m))) 2 x -
                f_af_sc (euclidNorm4 (x 0 - x 1))| ≤ ε))
    (h2B_source_mc : ∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
      ∃ δ4_F : ℝ, 0 < δ4_F ∧
        ∀ᶠ m : ℕ in atTop,
          δ4_F ≤ ‖ursellCumulant4
            (faithfulRescaledCubeFam F_sc (twoLoopTorusSide M₀ K) (twoLoopSpacing ℓ_conf M₀)
              (faithfulTwoLoopBetaSchedule F_sc β_sc δβ_sc)
              (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀)) m)
            (uvPlanarSquareQuadruple4D ℓ_conf hℓ s₀)‖)
    (hsite_diff_ge2 : ∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
      let β_cross := (β_sc - Δβ_1loop) / killingCouplingRatio F_sc L
      let δβ := fun m : ℕ ↦ δβ_sc m / killingCouplingRatio F_sc L
      let β_sc_seq := faithfulTwoLoopBetaSchedule F_sc β_sc δβ_sc
      ∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ {δ : ℝ}, 0 < δ →
        ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
          ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
            (∀ i : Fin n,
              euclidNormSq4 (y i) ≤
                ((twoLoopTorusSide M₀ K m : ℝ) * twoLoopSpacing ℓ_conf M₀ m / 4) ^ 2) →
            |siteCorr L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
                (rescaledCubeField L.carrier
                  (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
                  (twoLoopBetaSchedule G L β_cross δβ m)
                  (cube4 (twoLoopTorusSide M₀ K m))) n y -
              siteCorr F_sc.wilsonPlaq (β_sc_seq m)
                (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
                (faithfulRescaledCubeField F_sc
                  (ρ * canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m)
                  (β_sc_seq m)
                  (cube4 (twoLoopTorusSide M₀ K m))) n y| ≤ ε_seq m) :
    let r_K := killingCouplingRatio F_sc L
    let β_cross := (β_sc - Δβ_1loop) / r_K
    let δβ := fun m : ℕ ↦ δβ_sc m / r_K
    let Λ_YM := transmutedLambdaYM G L ℓ_conf M₀ β_cross
    0 < Λ_YM ∧
    faithfulTransmutedLambdaYM F_sc ℓ_conf M₀ β_sc =
      Real.exp (-(Δβ_1loop / faithfulOneLoopSlope F_sc)) * Λ_YM ∧
    Tendsto
      (fun m : ℕ ↦
        faithfulTwoLoopBetaSchedule F_sc β_sc δβ_sc m -
          (r_K * twoLoopBetaSchedule G L β_cross δβ m + Δβ_1loop))
      atTop (𝓝 0) ∧
    Nonempty (GroundedYangMills4D G L) ∧
    ∃ (K : ℕ → ℕ), Tendsto K atTop atTop ∧
      ∃ (ν₀ : ℕ → ℕ), StrictMono ν₀ ∧
        ∃ (C₀_G : ℝ) (hC₀_G : 1 ≤ C₀_G)
          (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
          (hlaws : OffDiagLimitLaws C₀_G S),
          (∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
            Tendsto (fun k : ℕ ↦
              latticeSchwinger L.carrier.wilsonPlaq
                (twoLoopBetaSchedule G L β_cross δβ (ν₀ k))
                (cube4 (twoLoopTorusSide M₀ K (ν₀ k)))
                (twoLoopSpacing ℓ_conf M₀ (ν₀ k))
                (rescaledCubeField L.carrier
                  (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) (ν₀ k))
                  (twoLoopBetaSchedule G L β_cross δβ (ν₀ k))
                  (cube4 (twoLoopTorusSide M₀ K (ν₀ k)))) n F_s.1)
              atTop (𝓝 (S n F_s))) ∧
          (∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F_s : OffDiagSchwartzSubmodule n),
            S n (offDiagO4N n Q F_s) = S n F_s) ∧
          (∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
            (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0) ∧
          EuclideanFields S (C₀_G * (2 ^ 16 * Real.pi ^ 4)) 8 ∧
          Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag (hlaws.osHyp hC₀_G))
            (Real.log (20 / 17) / ℓ_conf) ∧
          (∀ f₁ : OffDiagSchwartzSubmodule 1, S 1 f₁ = 0 * (∫ x : SpacetimeN 1, f₁.1 x)) ∧
          (∃ T_u : SeparatedTestQuadruple4D, ursellCumulant4 S T_u ≠ 0) ∧
          (∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
            ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
            ∀ᶠ k : ℕ in atTop, ∀ x : SpacetimeN 2,
              euclidNormSq4 (x 0) ≤ δ ^ 2 →
              euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
              r ^ 8 * (Real.log (1 / r)) ^ 2 *
                |siteCorr L.carrier.wilsonPlaq
                    (twoLoopBetaSchedule G L β_cross δβ (ν₀ k))
                    (cube4 (twoLoopTorusSide M₀ K (ν₀ k))) (twoLoopSpacing ℓ_conf M₀ (ν₀ k))
                    (rescaledCubeField L.carrier
                      (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) (ν₀ k))
                      (twoLoopBetaSchedule G L β_cross δβ (ν₀ k))
                      (cube4 (twoLoopTorusSide M₀ K (ν₀ k)))) 2 x -
                  ρ ^ 2 * f_af_sc (euclidNorm4 (x 0 - x 1))| ≤ ε) := by
  intro r_K β_cross δβ Λ_YM
  obtain ⟨hr_pos, hβ0, hδ_lo, hδ_zero, _hΛ0_eq, _hΛ0_pos, hsched0, _hcold0,
    K, _hK_ge, hK_top, hdec1, _hdec_abs_sc, _hdec_G⟩ :=
    faithfulFormB_quotientSchedule_and_doublings F_sc L hℓ hβ_sc hδ_sc_lo hδ_sc_zero
      hcold_faithful id
  have hM₀_pos : 0 < M₀ := Nat.pos_of_ne_zero (NeZero.ne M₀)
  have hsl_eq : faithfulOneLoopSlope F_sc = r_K * oneLoopBetaSlope4D G L :=
    (killingCouplingRatio_pos_and_schedule_eq F_sc L (fun _ ↦ 1) β_cross δβ 0).2.1
  have hβc : 2 * oneLoopBetaSlope4D G L ≤ β_cross := by
    dsimp only [β_cross]; rw [le_div_iff₀ hr_pos]; linarith [hβ_shift, hsl_eq]
  have hΛ_pos : 0 < Λ_YM := transmutedLambdaYM_pos G L hℓ hM₀_pos β_cross
  have hhas := hasenfratz_shifted_lambdaYM_and_schedule F_sc L ℓ_conf M₀ β_cross Δβ_1loop δβ
  have hrβ_shift : r_K * β_cross + Δβ_1loop = β_sc := by
    dsimp only [β_cross]; rw [mul_div_cancel₀ _ hr_pos.ne']; ring
  have hrδ_eq : (fun k : ℕ ↦ r_K * δβ k) = δβ_sc := by
    funext k; dsimp only [δβ]; exact mul_div_cancel₀ _ hr_pos.ne'
  have hΛ_shift : faithfulTransmutedLambdaYM F_sc ℓ_conf M₀ β_sc =
      Real.exp (-(Δβ_1loop / faithfulOneLoopSlope F_sc)) * Λ_YM := by
    have h1 := hhas.1; rwa [hrβ_shift] at h1
  have hsched_shift : Tendsto
      (fun m : ℕ ↦
        faithfulTwoLoopBetaSchedule F_sc β_sc δβ_sc m -
          (r_K * twoLoopBetaSchedule G L β_cross δβ m + Δβ_1loop))
      atTop (𝓝 0) := by
    have h2 := hhas.2; rwa [hrβ_shift, hrδ_eq] at h2
  let β_sc_seq : ℕ → ℝ := faithfulTwoLoopBetaSchedule F_sc β_sc δβ_sc
  let Z_F : ℕ → ℝ := canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀)
  let Z_match : ℕ → ℝ := fun m ↦ ρ * Z_F m
  have hβ_sc_pos : ∀ m : ℕ, 0 < β_sc_seq m := fun m ↦ by
    dsimp only [β_sc_seq]
    rw [← hsched0 m]
    exact mul_pos hr_pos ((twoLoopBetaSchedule_pos_and_tendsto_atTop G L hβ0 hδ_lo).2.1 m)
  have hdecay_match : ∀ p : ℕ, Tendsto
      (fun m : ℕ ↦ (17 / 20 : ℝ) ^ (2 ^ K m) * (1 + |Z_match m|) ^ p)
      atTop (𝓝 0) := fun p ↦ by
    have h0 : Tendsto
        (fun m : ℕ ↦ (1 + ρ) ^ p * ((17 / 20 : ℝ) ^ (2 ^ K m) * (1 + |Z_F m|) ^ p))
        atTop (𝓝 0) := by
      simpa using (hdec1 p).const_mul ((1 + ρ) ^ p)
    refine squeeze_zero (fun _ ↦ by positivity) (fun m ↦ ?_) h0
    have h1 : 1 + |Z_match m| ≤ (1 + ρ) * (1 + |Z_F m|) := by
      dsimp only [Z_match]
      rw [abs_mul, abs_of_pos hρ]
      nlinarith [abs_nonneg (Z_F m)]
    have h2 : (1 + |Z_match m|) ^ p ≤ ((1 + ρ) * (1 + |Z_F m|)) ^ p :=
      pow_le_pow_left₀ (by positivity) h1 p
    calc (17 / 20 : ℝ) ^ (2 ^ K m) * (1 + |Z_match m|) ^ p
        ≤ (17 / 20 : ℝ) ^ (2 ^ K m) * ((1 + ρ) * (1 + |Z_F m|)) ^ p :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (1 + ρ) ^ p * ((17 / 20 : ℝ) ^ (2 ^ K m) * (1 + |Z_F m|) ^ p) := by
          rw [mul_pow]; ring
  obtain ⟨R₀, hR₀, C_pyr, hC_pyr, aSeq, c_uv, hc_uv,
    hpyr_mom, hiso_log, huv_prop_sc, hLat_af_sc⟩ := hpyr_and_logRot K hK_top
  obtain ⟨C₀_sc, hC₀_sc, hoffB_sc⟩ :=
    faithful_hoffB_all_orders_of_single_pyr_subexp_moment F_sc hℓ β_sc_seq K hK_top
      hR₀ hC_pyr aSeq hpyr_mom
  have hrot_F := faithful_hrot_of_log_rate F_sc hℓ β_sc_seq K hiso_log
  have hrot_match : ∀ (k : ℕ) (F_s : OffDiagSchwartzSubmodule k),
      Tendsto (fun m : ℕ ↦
        latticeSchwinger F_sc.wilsonPlaq (β_sc_seq m)
            (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
            (faithfulRescaledCubeField F_sc (Z_match m) (β_sc_seq m)
              (cube4 (twoLoopTorusSide M₀ K m))) k
            (schwartzO4N k (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F_s.1) -
          latticeSchwinger F_sc.wilsonPlaq (β_sc_seq m)
            (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
            (faithfulRescaledCubeField F_sc (Z_match m) (β_sc_seq m)
              (cube4 (twoLoopTorusSide M₀ K m))) k F_s.1)
        atTop (𝓝 0) := by
    intro k F_s
    have h := (hrot_F k F_s).const_mul ((ρ : ℂ) ^ k)
    rw [mul_zero] at h
    refine h.congr fun m ↦ ?_
    have : NeZero (twoLoopTorusSide M₀ K m) := ⟨(twoLoopTorusSide_pos hM₀_pos K m).ne'⟩
    have hmul_f : faithfulRescaledCubeField F_sc (ρ * Z_F m) (β_sc_seq m)
          (cube4 (twoLoopTorusSide M₀ K m)) =
        fun x U ↦ ρ * faithfulRescaledCubeField F_sc (Z_F m) (β_sc_seq m)
          (cube4 (twoLoopTorusSide M₀ K m)) x U := by
      funext x U; unfold faithfulRescaledCubeField aff; ring
    dsimp only [β_sc_seq, Z_match, Z_F]
    rw [hmul_f, latticeSchwinger_smul, latticeSchwinger_smul, mul_sub]
  have huv_prop_0 : ∀ᶠ m : ℕ in atTop,
      let B := deepUVRefBump4D ℓ_conf hℓ s₀
      let β_m := r_K * twoLoopBetaSchedule G L (β_sc / r_K) δβ m
      ∀ x : SpacetimeN 2,
        (reflPairOffDiag B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos).1 x ≠ 0 →
        c_uv ≤ (Z_F m) ^ 2 *
          siteCorr F_sc.wilsonPlaq β_m
            (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
            (centred F_sc.wilsonPlaq β_m
              (cube4 (twoLoopTorusSide M₀ K m))
              (plaqCubeCellField F_sc.wilsonPlaq)) 2 x := by
    filter_upwards [huv_prop_sc] with m hm
    intro _ β_m x hx
    dsimp only [Z_F, β_m]
    rw [hsched0 m]
    exact hm x hx
  obtain ⟨v₀, hv₀, hv_floor_F⟩ :=
    faithful_rescaled_hv_floor_of_simple (M₀ := M₀) F_sc L hℓ (β_sc / r_K) δβ K s₀ hc_uv huv_prop_0
  let B_uv := deepUVRefBump4D ℓ_conf hℓ s₀
  have hv_match_pos : 0 < ρ ^ 2 * v₀ := mul_pos (sq_pos_of_pos hρ) hv₀
  have hv_floor_match : ∀ᶠ m : ℕ in atTop,
      ρ ^ 2 * v₀ ≤ (Z_match m) ^ 2 *
        latVar F_sc.wilsonPlaq (β_sc_seq m)
          (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
          (plaqCubeCellField F_sc.wilsonPlaq) B_uv.R B_uv.hR B_uv.t₀ B_uv.ht₀
          B_uv.f B_uv.hf_bdd B_uv.hf_pos := by
    filter_upwards [hv_floor_F] with m hm
    dsimp only [Z_match, Z_F, β_sc_seq]
    rw [← hsched0 m, mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left hm (sq_pos_of_pos hρ).le
  obtain ⟨δ4, hδ4, hUrsell4_lb_sc⟩ := h2B_source_mc K hK_top
  let T₀ := uvPlanarSquareQuadruple4D ℓ_conf hℓ s₀
  have hδ4_match : 0 < ρ ^ 4 * δ4 := mul_pos (pow_pos hρ 4) hδ4
  have hUrs_match : ∀ᶠ m : ℕ in atTop,
      ρ ^ 4 * δ4 ≤ ‖ursellCumulant4
        (faithfulRescaledCubeFam F_sc (twoLoopTorusSide M₀ K) (twoLoopSpacing ℓ_conf M₀)
          β_sc_seq Z_match m) T₀‖ := by
    have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₀ K m) :=
      fun m ↦ ⟨(twoLoopTorusSide_pos hM₀_pos K m).ne'⟩
    filter_upwards [hUrsell4_lb_sc] with m hm
    have h1 := (ursellCumulant4_faithfulRescaledCubeFam_eq_four_sub_pairs_and_integral F_sc
      (twoLoopTorusSide M₀ K) (twoLoopSpacing ℓ_conf M₀) β_sc_seq Z_match m T₀).2.2.2.2.2.1
    have h2 := (ursellCumulant4_faithfulRescaledCubeFam_eq_four_sub_pairs_and_integral F_sc
      (twoLoopTorusSide M₀ K) (twoLoopSpacing ℓ_conf M₀) β_sc_seq Z_F m T₀).2.2.2.2.2.1
    have hmul : ursellCumulant4
          (faithfulRescaledCubeFam F_sc (twoLoopTorusSide M₀ K) (twoLoopSpacing ℓ_conf M₀)
            β_sc_seq Z_match m) T₀ =
        ((ρ : ℝ) : ℂ) ^ 4 * ursellCumulant4
          (faithfulRescaledCubeFam F_sc (twoLoopTorusSide M₀ K) (twoLoopSpacing ℓ_conf M₀)
            β_sc_seq Z_F m) T₀ := by
      rw [h1, h2]; dsimp only [Z_match]; push_cast; ring
    rw [hmul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
    exact mul_le_mul_of_nonneg_left hm (pow_pos hρ 4).le
  obtain ⟨hC₀_G, hoffB_G, hschw_diff, hLat_af_sub⟩ :=
    quotient_hoffB_hschw_and_hLat_af_of_cover_diff_ge2 (M₀ := M₀) F_sc L hℓ β_cross δβ β_sc_seq
      K hK_top hρ f_af_sc hC₀_sc hoffB_sc hLat_af_sc (hsite_diff_ge2 K hK_top)
  obtain ⟨_hΛ_pos', ν₀, hν₀, ⟨_hN'_pos, _ha_pos, _ha_zero, _hIR, _hβ_pos, _hβ_top,
    _hgauge, _hshift, _hloc_a, _hloc, _hcont_φ, _h2loop, _h1loop,
    S, hlaws, hconv_G, _hconv_sc, ho4, hreal, hEuclid, hgap, hS1_zero, hUrs, hgrounded⟩⟩ :=
    quotient_unpacked_continuum_tuple_of_general_cover_schedule (M₀ := M₀) F_sc L hℓ hβc hδ_lo
      hδ_zero K hK_top β_sc_seq hβ_sc_pos Z_match hcold_faithful hdecay_match
      B_uv.R B_uv.hR B_uv.t₀ B_uv.ht₀ B_uv.f B_uv.hf_bdd B_uv.hf_pos
      hv_match_pos hv_floor_match (max 1 ρ * C₀_sc + 1) hC₀_G hoffB_G hrot_match
      T₀ hδ4_match hUrs_match hschw_diff
  exact ⟨hΛ_pos, hΛ_shift, hsched_shift, hgrounded,
    K, hK_top, ν₀, hν₀, max 1 ρ * C₀_sc + 1, hC₀_G, S, hlaws,
    hconv_G, ho4, hreal, hEuclid, hgap, hS1_zero, hUrs, hLat_af_sub hν₀⟩

end LogRateMasterContinuumWeld

/-! ## Part 5 (`UNCS5`): Concrete `SU(2)` vs `U(1)` & Free-Gaussian Foils + Home Exports -/

section ConcreteControlsAndHomeExports

/-- Skew-Hermitian traceless `su(2)` generator `i σ₁ = !![0, i; i, 0]`. -/
def su2PauliI1 : Matrix (Fin 2) (Fin 2) ℂ := !![(0 : ℂ), Complex.I; Complex.I, 0]

/-- Skew-Hermitian traceless `su(2)` generator `i σ₂ = !![0, 1; -1, 0]`. -/
def su2PauliI2 : Matrix (Fin 2) (Fin 2) ℂ := !![(0 : ℂ), 1; -1, 0]

/-- Skew-Hermitian traceless `su(2)` generator `i σ₃ = !![i, 0; 0, -i]`. -/
def su2PauliI3 : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 0; 0, -Complex.I]

/-- Alternating wave sign `±1` along axis `0` on `Site4D (cube4 2)`. -/
def altWaveSign2 (x : Site4D (cube4 2)) : ℝ :=
  if x 0 = 0 then 1 else -1

private lemma altWaveSign2_shift (x : Site4D (cube4 2)) (μ : Fin 4) :
    altWaveSign2 (shiftSite4D x μ) = (if μ = 0 then -altWaveSign2 x else altWaveSign2 x) ∧
    altWaveSign2 (shiftSiteBack4D x μ) = (if μ = 0 then -altWaveSign2 x else altWaveSign2 x) := by
  by_cases hμ : μ = 0
  · subst hμ
    simp only [↓reduceIte, altWaveSign2, shiftSite4D, shiftSiteBack4D, Function.update_self]
    have hgoal : ∀ z : ZMod 2,
        ((if z + 1 = 0 then (1 : ℝ) else -1) = -(if z = 0 then (1 : ℝ) else -1)) ∧
        ((if z - 1 = 0 then (1 : ℝ) else -1) = -(if z = 0 then (1 : ℝ) else -1)) := by
      intro z
      have hz : z = 0 ∨ z = 1 := by revert z; decide
      rcases hz with rfl | rfl
      · have h1 : (0 : ZMod 2) + 1 ≠ 0 := by decide
        have h2 : (0 : ZMod 2) - 1 ≠ 0 := by decide
        simp only [h1, h2, ↓reduceIte]; norm_num
      · have h1 : (1 : ZMod 2) + 1 = 0 := by decide
        have h2 : (1 : ZMod 2) - 1 = 0 := by decide
        have h3 : (1 : ZMod 2) ≠ 0 := by decide
        simp only [h1, h2, h3, ↓reduceIte]; norm_num
    exact hgoal (x 0)
  · have hne : (0 : Fin 4) ≠ μ := Ne.symm hμ
    simp only [hμ, ↓reduceIte, altWaveSign2, shiftSite4D, shiftSiteBack4D,
      Function.update_of_ne hne, and_self]

private lemma su2Pauli_comm_and_normSq :
    matCommC su2PauliI1 su2PauliI2 = (-2 : ℝ) • su2PauliI3 ∧
    frobNorm (matCommC su2PauliI1 su2PauliI2) ^ 2 = 8 := by
  have hcomm : matCommC su2PauliI1 su2PauliI2 = (-2 : ℝ) • su2PauliI3 := by
    unfold matCommC su2PauliI1 su2PauliI2 su2PauliI3
    rw [matrix_mul_fin2, matrix_mul_fin2]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Complex.real_smul] <;> ring
  refine ⟨hcomm, ?_⟩
  rw [hcomm, ← frobInner_self_eq_frobNorm_sq, frobInner_apply_sum]
  simp only [Fin.sum_univ_two, Matrix.smul_apply, su2PauliI3, Complex.real_smul,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  simp [Complex.I_re, Complex.I_im]
  norm_num

/-- **UNCS5a (`nonAbelian_vs_abelian_and_gaussian_cumulant_separation_foils`):**
    Hypothesis-free two-sided controls separating non-Abelian 4D Yang–Mills from both free
    Gaussian theories and `4D U(1)` Abelian gauge theory:
    1. **Free Gaussian vs Non-Gaussian Cumulant Separation:**
       `gaussFullCumulant4 (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ v ↦ dotProduct (fun _ ↦ 1) v) = 0`
       while `su2_semicircle_haar_fourth_cumulant_eq_neg_one = -1 ≠ 0`;
    2. **Abelian `U(1)` (`K_M = 0`) vs Non-Abelian `SU(2)` (`K_M = 24 ≥ 6 > 0`) O'Neill Orbit
       Curvature:** on `cube4 2` with `su2FundRep`:
       - commuting Cartan fields `(su2PauliI3, su2PauliI3)` give `oneillCurvForm4D = 0`;
       - the explicit alternating-wave `SU(2)` pair `(X_na, Y_na)` with `U = 1` solves
         `oneillCovLap4D su2FundRep (fun _ ↦ 1) ζ_na = oneillVertBracket4D X_na Y_na` exactly,
         satisfies `∑ x, frobNorm (oneillVertBracket4D X_na Y_na x) ^ 2 = 128`, attains
         `oneillCurvForm4D = 24`, and obeys the universal lower bound `6 ≤ 24`;
    3. **Single-Plaquette `O(a²)` BCH Commutator:** `matCommC su2PauliI3 su2PauliI3 = 0`
       (`4D U(1)` Cartan) vs `matCommC su2PauliI1 su2PauliI2 = (-2 : ℝ) • su2PauliI3 ≠ 0`
       (`SU(2)`). -/
theorem nonAbelian_vs_abelian_and_gaussian_cumulant_separation_foils :
    gaussFullCumulant4 (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ v ↦ dotProduct (fun _ ↦ 1) v) = 0 ∧
    (∃ (X_ab Y_ab : Link4D (cube4 2) → Matrix (Fin 2) (Fin 2) ℂ),
      (∀ e, matCommC (X_ab e) (Y_ab e) = 0) ∧
      ∀ ζ, oneillCurvForm4D (oneillVertBracket4D X_ab Y_ab) ζ = 0) ∧
    (∃ (X_na Y_na : Link4D (cube4 2) → Matrix (Fin 2) (Fin 2) ℂ)
      (ζ_na : Site4D (cube4 2) → Matrix (Fin 2) (Fin 2) ℂ),
      oneillCovLap4D su2FundRep (fun _ ↦ (1 : SU2Group)) ζ_na =
        oneillVertBracket4D X_na Y_na ∧
      (∑ x : Site4D (cube4 2), frobNorm (oneillVertBracket4D X_na Y_na x) ^ 2) = 128 ∧
      oneillCurvForm4D (oneillVertBracket4D X_na Y_na) ζ_na = 24 ∧
      (3 / 64 : ℝ) * (∑ x : Site4D (cube4 2),
        frobNorm (oneillVertBracket4D X_na Y_na x) ^ 2) = 6) ∧
    matCommC su2PauliI3 su2PauliI3 = 0 ∧
    matCommC su2PauliI1 su2PauliI2 = (-2 : ℝ) • su2PauliI3 ∧
    matCommC su2PauliI1 su2PauliI2 ≠ 0 := by
  have hQ1 : (1 : Matrix (Fin 1) (Fin 1) ℝ).IsHermitian := by
    ext i j; fin_cases i; fin_cases j; simp
  have hcoerc1 : ∀ v : Fin 1 → ℝ, (1 : ℝ) * (∑ i : Fin 1, (v i) ^ 2) ≤
      quadFormMat (1 : Matrix (Fin 1) (Fin 1) ℝ) v := fun v ↦ by
    unfold quadFormMat; simp [sq]
  have hgauss0 := multidim_gauss_linear_cumulant4_eq_zero
    (1 : Matrix (Fin 1) (Fin 1) ℝ) hQ1 zero_lt_one hcoerc1 (fun _ _ ↦ (1 : ℝ))
  let X_na : Link4D (cube4 2) → Matrix (Fin 2) (Fin 2) ℂ :=
    fun e ↦ if e.2 = 0 then altWaveSign2 e.1 • su2PauliI1 else 0
  let Y_na : Link4D (cube4 2) → Matrix (Fin 2) (Fin 2) ℂ :=
    fun e ↦ if e.2 = 0 then su2PauliI2 else 0
  let v_na : Site4D (cube4 2) → Matrix (Fin 2) (Fin 2) ℂ := oneillVertBracket4D X_na Y_na
  let ζ_na : Site4D (cube4 2) → Matrix (Fin 2) (Fin 2) ℂ := fun x ↦ (1 / 4 : ℝ) • v_na x
  have hv_eq : ∀ x : Site4D (cube4 2),
      v_na x = altWaveSign2 x • matCommC su2PauliI1 su2PauliI2 := by
    intro x
    unfold v_na oneillVertBracket4D X_na Y_na matCommC
    rw [Fin.sum_univ_four]
    have h10 : (1 : Fin 4) ≠ 0 := by decide
    have h20 : (2 : Fin 4) ≠ 0 := by decide
    have h30 : (3 : Fin 4) ≠ 0 := by decide
    simp only [↓reduceIte, h10, h20, h30, mul_zero, sub_self, add_zero,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_sub]
  have had1 : ∀ A : Matrix (Fin 2) (Fin 2) ℂ, oneillAd su2FundRep (1 : SU2Group) A = A := by
    intro A
    unfold oneillAd
    rw [su2FundRep.ρ_one, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  have hlap_na : oneillCovLap4D su2FundRep (fun _ ↦ (1 : SU2Group)) ζ_na = v_na := by
    funext x
    unfold oneillCovLap4D
    rw [Fin.sum_univ_four]
    simp only [inv_one, had1]
    have hs0 := altWaveSign2_shift x 0
    have hs1 := altWaveSign2_shift x 1
    have hs2 := altWaveSign2_shift x 2
    have hs3 := altWaveSign2_shift x 3
    simp only [↓reduceIte, Fin.reduceEq] at hs0 hs1 hs2 hs3
    dsimp only [ζ_na]
    simp only [hv_eq, hs0.1, hs0.2, hs1.1, hs1.2, hs2.1, hs2.2, hs3.1, hs3.2,
      smul_smul, neg_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
      Complex.real_smul]
    push_cast
    ring
  have hsq_sign : ∀ x : Site4D (cube4 2), (altWaveSign2 x) ^ 2 = 1 := fun x ↦ by
    unfold altWaveSign2; split_ifs <;> norm_num
  have hcard16 : Fintype.card (Site4D (cube4 2)) = 16 := by
    have hci : ∀ i : Fin 4, Fintype.card (ZMod (cube4 2 i)) = 2 := fun i ↦ by
      fin_cases i <;> exact ZMod.card 2
    rw [Fintype.card_pi]
    simp_rw [hci]
    norm_num
  have hnorm_sum : (∑ x : Site4D (cube4 2), frobNorm (v_na x) ^ 2) = 128 := by
    have ht : ∀ x : Site4D (cube4 2), frobNorm (v_na x) ^ 2 = 8 := fun x ↦ by
      rw [hv_eq x, frobNorm_smul, mul_pow, sq_abs, hsq_sign x, one_mul, su2Pauli_comm_and_normSq.2]
    simp_rw [ht]
    rw [Finset.sum_const, Finset.card_univ, hcard16, nsmul_eq_mul]
    norm_num
  have hcurv24 : oneillCurvForm4D v_na ζ_na = 24 := by
    unfold oneillCurvForm4D
    have ht : ∀ x : Site4D (cube4 2), frobInner (v_na x) (ζ_na x) = 2 := fun x ↦ by
      dsimp only [ζ_na]
      rw [frobInner_smul_right, frobInner_self_eq_frobNorm_sq, hv_eq x, frobNorm_smul, mul_pow,
        sq_abs, hsq_sign x, one_mul, su2Pauli_comm_and_normSq.2]
      norm_num
    simp_rw [ht]
    rw [Finset.sum_const, Finset.card_univ, hcard16, nsmul_eq_mul]
    norm_num
  have hcomm_ne : matCommC su2PauliI1 su2PauliI2 ≠ 0 := by
    intro h0
    have h8 := su2Pauli_comm_and_normSq.2
    rw [h0, frobNorm_zero] at h8
    norm_num at h8
  refine ⟨hgauss0,
    ⟨fun _ ↦ su2PauliI3, fun _ ↦ su2PauliI3,
      fun _ ↦ by unfold matCommC; exact sub_self _,
      fun ζ ↦ oneillCurvForm4D_eq_zero_of_comm _ _
        (fun _ ↦ by unfold matCommC; exact sub_self _) ζ⟩,
    ⟨X_na, Y_na, ζ_na, hlap_na, hnorm_sum, hcurv24, by rw [hnorm_sum]; norm_num⟩,
    by unfold matCommC; exact sub_self _,
    su2Pauli_comm_and_normSq.1, hcomm_ne⟩

/-- **UNCS5b (`stage5_nonAbelian_cumulant_separation_home_exports`):**
    `rfl` home-export pin for Stage-5 core definitions. -/
theorem stage5_nonAbelian_cumulant_separation_home_exports :
    (∀ {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ), matCommC A B = A * B - B * A) ∧
    (∀ {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ} {N : Fin 4 → ℕ}
      (R : ContUnitaryRep G d) (U : Link4D N → G)
      (ξ : Site4D N → Matrix (Fin d) (Fin d) ℂ) (e : Link4D N),
      oneillCovDiff4D R U ξ e = oneillAd R (U e) (ξ (shiftSite4D e.1 e.2)) - ξ e.1) ∧
    (∀ {d : ℕ} {N : Fin 4 → ℕ} (X Y : Link4D N → Matrix (Fin d) (Fin d) ℂ) (x : Site4D N),
      oneillVertBracket4D X Y x = ∑ μ : Fin 4, matCommC (X (x, μ)) (Y (x, μ))) ∧
    (∀ {d : ℕ} {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
      (v ζ : Site4D N → Matrix (Fin d) (Fin d) ℂ),
      oneillCurvForm4D v ζ = (3 / 4 : ℝ) * ∑ x : Site4D N, frobInner (v x) (ζ x)) :=
  ⟨fun _ _ ↦ rfl, fun _ _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩

end ConcreteControlsAndHomeExports

end

end Aperanton.UVNonAbelianCumulantSeparationAndLogWeld4D
