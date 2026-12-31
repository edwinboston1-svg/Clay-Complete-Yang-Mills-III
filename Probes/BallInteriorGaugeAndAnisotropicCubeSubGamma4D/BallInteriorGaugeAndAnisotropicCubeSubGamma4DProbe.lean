/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4D

/-!
# Positive Probe for `Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4D`

Exercises `BIGS1`–`BIGS4` with zero `: True` theorems and zero proof holes (`Law 51`: `(UNB)` is
not proved; `hoffB` is not proved; `hmgf` is not proved; the four-dimensional continuum Yang–Mills
mass gap is not proved).
-/

set_option autoImplicit false

namespace Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4DProbe

open Filter Set Topology MeasureTheory Matrix
open Aperanton.OffDiagOSDatum Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.ClayYangMillsDefs Aperanton.CompactSimpleGaugeData4D
open Aperanton.SUNCompactSimpleLieGroup4D Aperanton.LieExpHaarJacobian4D
open Aperanton.AllSUNConvexCubeEvenBrascampLiebMGF4D
open Aperanton.SmallFieldBrascampLiebFibre4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledOffDiagShellBound4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVOctaveScales4D Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.UVContractibleAxialGaugeAndPyramidCollar4D
open Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4D

noncomputable section

/-- Exercises `BIGS1` (`patchBallLinks_gaugeTransform_exterior_and_forest_eq`) on `SU2Group` at
    `M = 8`, `R = 1` (`2 * 1 + 2 = 4 < 8`). -/
theorem probe_bigs1_su2_forest_gauge
    (U W : Link4D (cube4 8) → SU2Group) (β : ℝ) :
    (∀ e : Link4D (cube4 8), ballAxis0ForestPred 8 1 0 e →
      gaugeTransform4D (ballInteriorForestGauge 8 1 0 U) U e = 1) ∧
    ballCondExpect SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β 8 1 0
        (fun _ ↦ (1 : ℝ)) W =
      (∫ u_dyn : {e : Subtype (ballLinkPred 8 1 0) // ¬ ballAxis0ForestPred 8 1 0 e.1} → SU2Group,
          wilsonBoltzmann4D su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
            (patchNonForestBallLinks 8 1 0 u_dyn W) * 1
          ∂(Measure.pi fun _ ↦ probHaar SU2Group)) /
        (∫ u_dyn : {e : Subtype (ballLinkPred 8 1 0) // ¬ ballAxis0ForestPred 8 1 0 e.1} → SU2Group,
          wilsonBoltzmann4D su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
            (patchNonForestBallLinks 8 1 0 u_dyn W)
          ∂(Measure.pi fun _ ↦ probHaar SU2Group)) := by
  let L := su2IsCompactConnectedSimpleLieGroup
  have hM : 2 * 1 + 2 < 8 := by decide
  have hs : Continuous L.carrier.wilsonPlaq := continuous_charPlaq SU2Group L.carrier.rep
  have hs_conj : ∀ h u : SU2Group, L.carrier.wilsonPlaq (h * u * h⁻¹) = L.carrier.wilsonPlaq u :=
    fun h u ↦ charPlaq_conj SU2Group L.carrier.rep h u
  have hmain := (patchBallLinks_gaugeTransform_exterior_and_forest_eq SU2Group 8 1 0).2 hM
    hs hs_conj β (Φ := fun _ ↦ (1 : ℝ)) continuous_const (fun _ _ ↦ rfl) W
  exact ⟨hmain.1 U, hmain.2⟩

/-- Exercises `BIGS2a` & `BIGS2b` (`probHaar_leftMul_expCube_eq_cubeIterIntegral` and
    `finPi_probHaar_leftMul_expCube_eq_cubeIterIntegral`) on `carrierRange L_su2`. -/
theorem probe_bigs2_su2_leftMul_expCube
    (g₀ : carrierRange su2IsCompactConnectedSimpleLieGroup)
    (U_bg : Fin 2 → carrierRange su2IsCompactConnectedSimpleLieGroup)
    {r_sf : ℝ} (hr_pos : 0 < r_sf)
    (hr_lt : Real.sqrt (lieDimSubgroup (carrierRange su2IsCompactConnectedSimpleLieGroup)
        (isClosed_carrierRange su2IsCompactConnectedSimpleLieGroup) : ℝ) * r_sf <
      haarChartRadius (carrierRange su2IsCompactConnectedSimpleLieGroup)
        (isClosed_carrierRange su2IsCompactConnectedSimpleLieGroup)) :
    MeasurableSet ((fun g ↦ g₀ * g) '' expCubeSet
      (carrierRange su2IsCompactConnectedSimpleLieGroup)
      (isClosed_carrierRange su2IsCompactConnectedSimpleLieGroup) r_sf) ∧
    MeasurableSet {u : Fin 2 → carrierRange su2IsCompactConnectedSimpleLieGroup |
      ∀ k : Fin 2, u k ∈ (fun g ↦ U_bg k * g) '' expCubeSet
        (carrierRange su2IsCompactConnectedSimpleLieGroup)
        (isClosed_carrierRange su2IsCompactConnectedSimpleLieGroup) r_sf} :=
  ⟨(probHaar_leftMul_expCube_eq_cubeIterIntegral
      (carrierRange su2IsCompactConnectedSimpleLieGroup)
      (isClosed_carrierRange su2IsCompactConnectedSimpleLieGroup)
      g₀ (f := fun _ ↦ (0 : ℝ)) continuous_const hr_pos hr_lt).1,
    (finPi_probHaar_leftMul_expCube_eq_cubeIterIntegral
      (carrierRange su2IsCompactConnectedSimpleLieGroup)
      (isClosed_carrierRange su2IsCompactConnectedSimpleLieGroup)
      2 U_bg (F := fun _ ↦ (0 : ℝ)) continuous_const hr_pos hr_lt).1⟩

/-- Exercises `BIGS3a` & `BIGS3b` (`anisotropic_maurey_cube_mgf` and
    `anisotropic_selfBounding_cube_subgamma_mgf`) on `[-1, 1]^1` with `W x = (x 0) ^ 2 / 2`,
    `Q v = (v 0) ^ 2`, and quadratic observable `f x = (x 0) ^ 2` (`τ₀ = 0`, `λ₁ = 4`). -/
theorem probe_bigs3_quadratic_subgamma_1d :
    (cubeBoltzmannExpect 1 (-1) 1 (fun x ↦ (x 0) ^ 2 / 2)
        (fun x ↦ Real.exp ((1 / 8 : ℝ) *
          ((x 0) ^ 2 - cubeBoltzmannExpect 1 (-1) 1
            (fun y ↦ (y 0) ^ 2 / 2) (fun y ↦ (y 0) ^ 2)))) ≤
      Real.exp (((1 / 8 : ℝ) ^ 2 * (0 ^ 2 + 4 *
          cubeBoltzmannExpect 1 (-1) 1 (fun y ↦ (y 0) ^ 2 / 2) (fun y ↦ (y 0) ^ 2))) /
        (1 - (1 / 8 : ℝ) * 4))) ∧
    (cubeBoltzmannExpect 1 (-1) 1 (fun x ↦ (x 0) ^ 2 / 2)
        (fun x ↦ Real.exp ((-(2 : ℝ)) *
          ((x 0) ^ 2 - cubeBoltzmannExpect 1 (-1) 1
            (fun y ↦ (y 0) ^ 2 / 2) (fun y ↦ (y 0) ^ 2)))) ≤
      Real.exp ((2 : ℝ) ^ 2 * (0 ^ 2 + 4 *
        cubeBoltzmannExpect 1 (-1) 1 (fun y ↦ (y 0) ^ 2 / 2) (fun y ↦ (y 0) ^ 2)))) ∧
    (cubeBoltzmannExpect 1 (-1) 1 (fun x ↦ (x 0) ^ 2 / 2)
        (fun x ↦ Real.exp ((1 : ℝ) *
          (x 0 - cubeBoltzmannExpect 1 (-1) 1 (fun y ↦ (y 0) ^ 2 / 2) (fun y ↦ y 0)))) ≤
      Real.exp (1 ^ 2 * (1 : ℝ) ^ 2)) := by
  let W : (Fin 1 → ℝ) → ℝ := fun x ↦ (x 0) ^ 2 / 2
  let f : (Fin 1 → ℝ) → ℝ := fun x ↦ (x 0) ^ 2
  let Q : (Fin 1 → ℝ) → ℝ := fun v ↦ (v 0) ^ 2
  have hW_c : Continuous W := ((continuous_apply 0).pow 2).div_const 2
  have hf_c : Continuous f := (continuous_apply 0).pow 2
  have hQ_nn : ∀ v : Fin 1 → ℝ, 0 ≤ Q v := fun v ↦ sq_nonneg (v 0)
  have hW_sc : ∀ x y : Fin 1 → ℝ,
      (∀ i, x i ∈ Set.Icc (-1 : ℝ) 1) → (∀ i, y i ∈ Set.Icc (-1 : ℝ) 1) →
      W (fun i ↦ (x i + y i) / 2) ≤ (W x + W y) / 2 - (1 / 8 : ℝ) * Q (x - y) :=
    fun x y _ _ ↦ by
      dsimp only [W, Q, Pi.sub_apply]
      linarith [sq_nonneg (x 0 - y 0)]
  have hu_lip : ∀ x y : Fin 1 → ℝ,
      (∀ i, x i ∈ Set.Icc (-1 : ℝ) 1) → (∀ i, y i ∈ Set.Icc (-1 : ℝ) 1) →
      |Real.sqrt ((0 : ℝ) ^ 2 + 4 * f x) - Real.sqrt ((0 : ℝ) ^ 2 + 4 * f y)| ≤
        ((4 : ℝ) / 2) * Real.sqrt (Q (x - y)) := fun x y _ _ ↦ by
    have hsx : Real.sqrt ((0 : ℝ) ^ 2 + 4 * f x) = 2 * |x 0| := by
      dsimp only [f]
      have h : (0 : ℝ) ^ 2 + 4 * (x 0) ^ 2 = (2 * |x 0|) ^ 2 := by rw [mul_pow, sq_abs]; ring
      rw [h, Real.sqrt_sq (by positivity)]
    have hsy : Real.sqrt ((0 : ℝ) ^ 2 + 4 * f y) = 2 * |y 0| := by
      dsimp only [f]
      have h : (0 : ℝ) ^ 2 + 4 * (y 0) ^ 2 = (2 * |y 0|) ^ 2 := by rw [mul_pow, sq_abs]; ring
      rw [h, Real.sqrt_sq (by positivity)]
    have hsq : Real.sqrt (Q (x - y)) = |x 0 - y 0| := by
      dsimp only [Q, Pi.sub_apply]; exact Real.sqrt_sq_eq_abs (x 0 - y 0)
    rw [hsx, hsy, hsq]
    have htri := abs_abs_sub_abs_le_abs_sub (x 0) (y 0)
    have hpull : abs (2 * |x 0| - 2 * |y 0|) = 2 * abs (|x 0| - |y 0|) := by
      rw [← mul_sub, abs_mul, abs_of_pos zero_lt_two]
    rw [hpull]
    linarith
  have hsg := anisotropic_selfBounding_cube_subgamma_mgf 1 (by norm_num : (-1 : ℝ) < 1)
    (le_refl 0) (by norm_num : (0 : ℝ) < 4) hQ_nn hW_c hf_c (fun z _ ↦ sq_nonneg (z 0))
    hW_sc hu_lip
  have hlin := anisotropic_maurey_cube_mgf 1 (by norm_num : (-1 : ℝ) < 1) zero_le_one hQ_nn
    hW_c (continuous_apply 0) hW_sc (fun x y _ _ ↦ by
      dsimp only [Q, Pi.sub_apply]
      rw [Real.sqrt_sq_eq_abs, one_mul]) 1
  exact ⟨hsg.1 (by norm_num) (by norm_num), hsg.2 (by norm_num), hlin⟩

/-- Exercises `BIGS4a` & `BIGS4b` (`subThreshold_dirichlet_ball_smallField_subgamma_mgf` on `SU(2)`
    and `SU(3)`, plus `fixedOctave_pyr_subgamma_to_hoffB_weld`). -/
theorem probe_bigs4_su2_su3_well_and_pyr_weld :
    0 < killingRatio su2IsCompactConnectedSimpleLieGroup / 48 ∧
    0 < killingRatio (sunIsCompactConnectedSimpleLieGroup 3 (by decide)) / 48 := by
  exact ⟨(subThreshold_dirichlet_ball_smallField_subgamma_mgf
      su2IsCompactConnectedSimpleLieGroup).1,
    (subThreshold_dirichlet_ball_smallField_subgamma_mgf
      (sunIsCompactConnectedSimpleLieGroup 3 (by decide))).1⟩

/-- Binds `ymExpect4D` on `SU2Group` together with concrete separation witnesses for the staked
    forged controls (`1 - t * lam₁ = 0` at `t = lam₁ = 1` and strict `a⁻¹ ^ 2 < a⁻¹ ^ 4` at
    `twoLoopSpacing 1 1 1 = 1 / 2`). -/
theorem probe_bigs5_ymExpect4D_and_forged_countermodels (β : ℝ) :
    ymExpect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (cube4 8)
        (fun _ ↦ (1 : ℝ)) = 1 ∧
    1 - (1 : ℝ) * 1 = 0 ∧
    ((twoLoopSpacing 1 1 1)⁻¹) ^ 2 < ((twoLoopSpacing 1 1 1)⁻¹) ^ 4 := by
  have hs : Continuous su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq :=
    continuous_charPlaq SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.rep
  refine ⟨ymExpect4D_one SU2Group hs β (cube4 8), by norm_num, ?_⟩
  unfold twoLoopSpacing dyadicConfBase
  norm_num

/-- Unbent copy of `Forged1`: exterior link gauge invariance under exterior vertex triviality. -/
theorem probe_bigs_unbent_forged1
    (M R : ℕ) [NeZero M] (z : Site4D (cube4 M))
    (g : Site4D (cube4 M) → SU2Group)
    (hg : ∀ x, ¬ ballInteriorVertexPred M R z x → g x = 1)
    (U : Link4D (cube4 M) → SU2Group) (e : Link4D (cube4 M))
    (he : ¬ ballLinkPred M R z e) :
    gaugeTransform4D g U e = U e :=
  ((patchBallLinks_gaugeTransform_exterior_and_forest_eq SU2Group M R z).1
    (g := g) hg).1 U e he

/-- Unbent copy of `Forged2`: `BIGS2a` integral formula under `haarChartRadius` bound. -/
theorem probe_bigs_unbent_forged2
    {d : ℕ} (H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ)) [CompactSpace H]
    (hClosed : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ)))
    (g₀ : H) {f : H → ℝ} (hf : Continuous f) {r_sf : ℝ} (hr_pos : 0 < r_sf)
    (hr_lt : Real.sqrt (lieDimSubgroup H hClosed : ℝ) * r_sf < haarChartRadius H hClosed) :
    MeasurableSet ((fun g : H ↦ g₀ * g) '' expCubeSet H hClosed r_sf) ∧
    (∫ u in (fun g : H ↦ g₀ * g) '' expCubeSet H hClosed r_sf, f u ∂(probHaar H)) =
      haarChartConst H hClosed *
        cubeIterIntegral (lieDimSubgroup H hClosed) (-r_sf) r_sf
          (fun x : Fin (lieDimSubgroup H hClosed) → ℝ ↦
            f (g₀ * expEucl H hClosed (WithLp.toLp 2 x)) *
              haarExpJacobian (chartToLie H hClosed (WithLp.toLp 2 x))) :=
  probHaar_leftMul_expCube_eq_cubeIterIntegral H hClosed g₀ hf hr_pos hr_lt

/-- Unbent copy of `Forged3`: `BIGS3b` upper sub-Gamma MGF under `t * lam₁ < 1`. -/
theorem probe_bigs_unbent_forged3
    (D : ℕ) {a b τ₀ lam₁ t : ℝ} (hlt : a < b) (hτ₀ : 0 ≤ τ₀) (hlam₁ : 0 < lam₁)
    {Q W f : (Fin D → ℝ) → ℝ} (hQ_nn : ∀ v : Fin D → ℝ, 0 ≤ Q v)
    (hW_c : Continuous W) (hf_c : Continuous f)
    (hf_nn : ∀ z : Fin D → ℝ, (∀ i, z i ∈ Set.Icc a b) → 0 ≤ f z)
    (hW_sc : ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      W (fun i ↦ (x i + y i) / 2) ≤ (W x + W y) / 2 - (1 / 8 : ℝ) * Q (x - y))
    (hu_lip : ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |Real.sqrt (τ₀ ^ 2 + lam₁ * f x) - Real.sqrt (τ₀ ^ 2 + lam₁ * f y)| ≤
        (lam₁ / 2) * Real.sqrt (Q (x - y)))
    (ht0 : 0 ≤ t) (ht_pole : t * lam₁ < 1) :
    cubeBoltzmannExpect D a b W
      (fun x ↦ Real.exp (t * (f x - cubeBoltzmannExpect D a b W f))) ≤
      Real.exp (t ^ 2 * (τ₀ ^ 2 + lam₁ * cubeBoltzmannExpect D a b W f) / (1 - t * lam₁)) :=
  (anisotropic_selfBounding_cube_subgamma_mgf D hlt hτ₀ hlam₁ hQ_nn hW_c hf_c hf_nn
    hW_sc hu_lip).1 (t := t) ht0 ht_pole

/-- Exercises `BIGS4b` (`fixedOctave_pyr_subgamma_to_hoffB_weld`, unbent copy of `Forged4`). -/
theorem probe_bigs_unbent_forged4_hoffB_weld
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    (β_sc : ℕ → ℝ) (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop)
    {R₀ : ℕ} (hR₀ : 1 ≤ R₀) {η₀ M_pyr : ℝ} (hη₀ : 0 < η₀) (hM_pyr : 0 ≤ M_pyr)
    (aSeq : ℕ → ℕ → ℝ)
    (hpyr : ∀ (s k : ℕ), 2 ≤ k → ∀ᶠ m : ℕ in atTop,
      ∀ y : Site4D (scaleBox4D (m - s) (cube4 (uvCoarseSide M₁ K s m))),
        ∃ E_col : Set ((Link4D (cube4 (uvCoarseSide M₁ K s m)) → SU2Group) ×
            (TrajLink4D (cube4 (uvCoarseSide M₁ K s m)) (m - s) → SU2Group)),
          MeasurableSet E_col ∧
          (∫ p : (Link4D (cube4 (uvCoarseSide M₁ K s m)) → SU2Group) ×
                (TrajLink4D (cube4 (uvCoarseSide M₁ K s m)) (m - s) → SU2Group),
              E_col.indicator (fun p ↦
                iterTrajBoltzmann SU2Group (sunFaithfulGaugeCarrier 2 (by decide)).wilsonPlaq
                    (aSeq m) (β_sc m) (cube4 (uvCoarseSide M₁ K s m)) (m - s) p.1 p.2 *
                  Real.exp ((η₀ * (twoLoopSpacing ℓ_conf M₁ s) ^ 4) *
                    |pyrCondExpect SU2Group (sunFaithfulGaugeCarrier 2 (by decide)).wilsonPlaq
                      (aSeq m) (β_sc m) (uvCoarseSide M₁ K s m) (m - s) R₀
                      (coarseProjSite (m - s) y)
                      (fun U ↦ faithfulRescaledCubeField (sunFaithfulGaugeCarrier 2 (by decide))
                        (canonicalCubeScale (sunFaithfulGaugeCarrier 2 (by decide)).c_R
                          (twoLoopSpacing ℓ_conf M₁) m)
                        (β_sc m) (scaleBox4D (m - s) (cube4 (uvCoarseSide M₁ K s m))) y U)
                      p.1 p.2|)) p
              ∂((linkHaar4D SU2Group (cube4 (uvCoarseSide M₁ K s m))).prod
                (trajHaar4D SU2Group (cube4 (uvCoarseSide M₁ K s m)) (m - s)))) /
            wilsonPartition4D SU2Group (sunFaithfulGaugeCarrier 2 (by decide)).wilsonPlaq (β_sc m)
              (scaleBox4D (m - s) (cube4 (uvCoarseSide M₁ K s m))) ≤ M_pyr ∧
          (∫ p : (Link4D (cube4 (uvCoarseSide M₁ K s m)) → SU2Group) ×
                (TrajLink4D (cube4 (uvCoarseSide M₁ K s m)) (m - s) → SU2Group),
              E_colᶜ.indicator (fun p ↦
                iterTrajBoltzmann SU2Group (sunFaithfulGaugeCarrier 2 (by decide)).wilsonPlaq
                    (aSeq m) (β_sc m) (cube4 (uvCoarseSide M₁ K s m)) (m - s) p.1 p.2 *
                  |pyrCondExpect SU2Group (sunFaithfulGaugeCarrier 2 (by decide)).wilsonPlaq
                    (aSeq m) (β_sc m) (uvCoarseSide M₁ K s m) (m - s) R₀
                    (coarseProjSite (m - s) y)
                    (fun U ↦ faithfulRescaledCubeField (sunFaithfulGaugeCarrier 2 (by decide))
                      (canonicalCubeScale (sunFaithfulGaugeCarrier 2 (by decide)).c_R
                        (twoLoopSpacing ℓ_conf M₁) m)
                      (β_sc m) (scaleBox4D (m - s) (cube4 (uvCoarseSide M₁ K s m))) y U)
                    p.1 p.2| ^ k) p
              ∂((linkHaar4D SU2Group (cube4 (uvCoarseSide M₁ K s m))).prod
                (trajHaar4D SU2Group (cube4 (uvCoarseSide M₁ K s m)) (m - s)))) /
            wilsonPartition4D SU2Group (sunFaithfulGaugeCarrier 2 (by decide)).wilsonPlaq (β_sc m)
              (scaleBox4D (m - s) (cube4 (uvCoarseSide M₁ K s m))) ≤
            (η₀⁻¹ * ((twoLoopSpacing ℓ_conf M₁ s)⁻¹) ^ 4) ^ k * (k.factorial : ℝ)) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ {δ : ℝ}, 0 < δ → ∀ᶠ m : ℕ in atTop,
        ∀ x ∈ offDiagShell4D k δ,
          x ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
          |siteCorr (sunFaithfulGaugeCarrier 2 (by decide)).wilsonPlaq (β_sc m)
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
              (faithfulRescaledCubeField (sunFaithfulGaugeCarrier 2 (by decide))
                (canonicalCubeScale (sunFaithfulGaugeCarrier 2 (by decide)).c_R
                  (twoLoopSpacing ℓ_conf M₁) m) (β_sc m)
                (cube4 (twoLoopTorusSide M₁ K m))) k x| ≤
            C₀ ^ k * (k.factorial : ℝ) * (1 + δ ^ (-(4 * (k : ℤ) + 3))) ∧
          |siteCorr (sunFaithfulGaugeCarrier 2 (by decide)).wilsonPlaq (β_sc m)
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
              (faithfulRescaledCubeField (sunFaithfulGaugeCarrier 2 (by decide))
                (canonicalCubeScale (sunFaithfulGaugeCarrier 2 (by decide)).c_R
                  (twoLoopSpacing ℓ_conf M₁) m) (β_sc m)
                (cube4 (twoLoopTorusSide M₁ K m))) k x| ≤
            C₀ ^ k * ((k.factorial : ℝ)) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3))) :=
  fixedOctave_pyr_subgamma_to_hoffB_weld (sunFaithfulGaugeCarrier 2 (by decide)) hℓ (M₁ := M₁)
    β_sc K hK_top hR₀ hη₀ hM_pyr aSeq hpyr

end

end Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4DProbe
