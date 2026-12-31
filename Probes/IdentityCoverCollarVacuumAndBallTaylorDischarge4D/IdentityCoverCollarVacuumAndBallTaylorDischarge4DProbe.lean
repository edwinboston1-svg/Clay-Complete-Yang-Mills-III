/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IdentityCoverCollarVacuumAndBallTaylorDischarge4D

/-!
# `IdentityCoverCollarVacuumAndBallTaylorDischarge4DProbe` (`1` Positive Probe + `4` Countermodels)

Exercises every exported theorem family (`CVBT1`–`CVBT4`) of
`Aperanton.IdentityCoverCollarVacuumAndBallTaylorDischarge4D` with zero `: True` theorems and zero
`let`/`letI`/`have`/`haveI` in `Prop` signatures, and compiles constructive countermodels
(`K5a`–`K5d`) refuting all four forged controls (`Forged1`–`Forged4`).

## What this file does not prove

- `(UNB)` is not proved; `hoffB` is not proved; the 4D Yang–Mills mass gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.IdentityCoverCollarVacuumAndBallTaylorDischarge4DProbe

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.LatticeGroup4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.UVCurvedCollarAndLatticeAF4D
open Aperanton.UVCurvedDuhamelCollarAndContinuumAF4D
open Aperanton.UVSignedPerm384AndLayer2ASynthesis4D
open Aperanton.MultiChannelOffDiagExtraction4D
open Aperanton.MultiChannelGoodEventAndContinuumSynthesis4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.MixCenteredCurvatureRenormTower4D
open Aperanton.IdentityCoverLayer3ATransferAndSimplyConnectedClayJoin4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.MultiChannelBallCondTaylorOPESynthesis4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.IdentityCoverWardOPEAndCenteringDischarge4D
open Aperanton.IdentityCoverBallCondOPETaylorAndWardAnomaly4D
open Aperanton.IdentityCoverPolyTowerWitnessAndCollarVacuumSD4D
open Aperanton.IdentityCoverCollarVacuumAndBallTaylorDischarge4D

noncomputable section

/-- **K1 (`CVBT1a`–`CVBT1c`):** Exercises DLR cold-vacuum shift elimination,
    `intrinsicCollarWeibullVar_laws`, `coldVacuum_shift_of_collarDiff_mgf_and_tail`, and
    `collarWeibullMGF_of_singlePlaq_shellCov` on `SU3Group`. -/
theorem k1_collar_vacuum_and_intrinsic_weibull_probe
    {M R : ℕ} [NeZero M] (hR1 : 1 ≤ R) (β c_shell : ℝ) (p_uv L_w : ℕ)
    (E_good : Set (Link4D (cube4 M) → SU3Group))
    (hloc : ∀ U₁ U₂ : Link4D (cube4 M) → SU3Group,
      (∀ e : Link4D (cube4 M), ballLinkPred M R 0 e → U₁ e = U₂ e) →
      plaqCubeCellField su3GaugeCarrier.wilsonPlaq 0 U₁ =
        plaqCubeCellField su3GaugeCarrier.wilsonPlaq 0 U₂)
    (hcov : ∀ U ∈ E_good, ∀ (j : Fin R),
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p ∈ collarBoundaryPlaqs M (R + j.1) 0,
        |duhamelSinglePlaqCollarCov SU3Group su3GaugeCarrier.wilsonPlaq β M (R + j.1) 0
          (plaqCubeCellField su3GaugeCarrier.wilsonPlaq 0) 1 U p t| ≤
          max 0 c_shell / (((R + j.1 + 2 : ℕ) : ℝ) ^ (p_uv + 3)))
    (W : Link4D (cube4 M) → SU3Group) :
    ymExpect4D SU3Group su3GaugeCarrier.wilsonPlaq β (cube4 M)
        (annulusCondCentred SU3Group su3GaugeCarrier.wilsonPlaq β M R
          (plaqCubeCellField su3GaugeCarrier.wilsonPlaq) 0) = 0 ∧
    annulusCondCentred SU3Group su3GaugeCarrier.wilsonPlaq β M R
        (plaqCubeCellField su3GaugeCarrier.wilsonPlaq) 0 1 =
      -ymExpect4D SU3Group su3GaugeCarrier.wilsonPlaq β (cube4 M)
        (annulusCollarDiff SU3Group su3GaugeCarrier.wilsonPlaq β M R
          (plaqCubeCellField su3GaugeCarrier.wilsonPlaq) 0) ∧
    0 ≤ intrinsicCollarWeibullVar SU3Group su3GaugeCarrier.wilsonPlaq β M R
        (plaqCubeCellField su3GaugeCarrier.wilsonPlaq) (768 * max 1 c_shell) p_uv L_w W ∧
    ballCondExpect SU3Group su3GaugeCarrier.wilsonPlaq β M (2 * R + 1) 0
        (E_good.indicator fun U ↦
          Real.exp (intrinsicCollarWeibullVar SU3Group su3GaugeCarrier.wilsonPlaq β M R
            (plaqCubeCellField su3GaugeCarrier.wilsonPlaq) (768 * max 1 c_shell) p_uv L_w U))
        W ≤ Real.exp 1 := by
  have hψ := continuous_plaqCubeCellField su3GaugeCarrier.continuous_wilsonPlaq (N := cube4 M) 0
  have h1 := ymExpect4D_annulusCondCentred_eq_zero_and_coldVacuum_eq_neg_collarDiff
    SU3Group su3GaugeCarrier.continuous_wilsonPlaq β M R
    (plaqCubeCellField su3GaugeCarrier.wilsonPlaq) hψ
  have h2 := intrinsicCollarWeibullVar_laws SU3Group su3GaugeCarrier.continuous_wilsonPlaq β M R
    (plaqCubeCellField su3GaugeCarrier.wilsonPlaq) hψ (768 * max 1 c_shell) p_uv L_w
  have h3 := collarWeibullMGF_of_singlePlaq_shellCov SU3Group su3GaugeCarrier.continuous_wilsonPlaq
    β hR1 (plaqCubeCellField su3GaugeCarrier.wilsonPlaq) hψ hloc c_shell p_uv L_w E_good hcov
  exact ⟨h1.1, h1.2.1, h2.1 W, h3.2 W⟩

/-- **K2 (`CVBT2a`–`CVBT2d`):** Exercises `symCentralDiff_even_quadratic_cancel_and_cubic_bound`,
    `clampedWilsonC_laws`, `gball_taylor_match_iff_single_ope_defect`, and
    `rho_mul_inv_pow9_le_rpow_opeRem`. -/
theorem k2_sym_taylor_clamped_wilson_and_ope_defect_probe
    {M r_pair K_ord : ℕ} [NeZero M] (β : ℝ)
    (σ₀ σ_L σ_R σ_C : Site4D (cube4 M))
    (φ_a φ_b : Site4D (cube4 M) → (Link4D (cube4 M) → SU3Group) → ℝ)
    (c_id : ℂ) (c_ope : Fin K_ord → ℂ)
    (φ_ope : Fin K_ord → Site4D (cube4 M) → (Link4D (cube4 M) → SU3Group) → ℝ)
    (W : Link4D (cube4 M) → SU3Group)
    (opeBasis : CurvatureChannelTag4D → CurvatureChannelTag4D → (K : ℕ) →
      Fin K → FullChannelIdx4D)
    (logPower : CurvatureChannelTag4D → CurvatureChannelTag4D → (K : ℕ) → Fin K → ℕ)
    (ampBound : CurvatureChannelTag4D → CurvatureChannelTag4D → (K : ℕ) → Fin K → ℝ)
    (wilsonC : CurvatureChannelTag4D → CurvatureChannelTag4D → (K : ℕ) →
      Fin K → Spacetime4 → ℂ)
    (ch_a ch_b : CurvatureChannelTag4D) (k : Fin K_ord)
    {z : Spacetime4} {ρ a : ℝ} (ha : 0 < a)
    (hz_pos : 0 < euclidNorm4 z) (hz_le1 : euclidNorm4 z ≤ 1)
    (hρ_cap : ρ ≤ (euclidNorm4 z) ^
      (Nat.ceil (max 0 (linearOPERemainderExponent4D.M K_ord)) + 9)) :
    (((1 + 2 * (a : ℂ) + 3 * (a : ℂ) ^ 2) -
        (1 + 2 * (-(a : ℂ)) + 3 * (-(a : ℂ)) ^ 2)) / (2 * (a : ℂ)) = 2) ∧
    ‖clampedWilsonC opeBasis logPower ampBound wilsonC ch_a ch_b K_ord k z‖ ≤
      wilsonCoeffBound opeBasis logPower ampBound ch_a ch_b K_ord k z ∧
    (‖mcboBallCondOPEDefect SU3Group su3GaugeCarrier.wilsonPlaq β M r_pair σ₀ φ_a σ_L φ_b σ_R
        c_id K_ord c_ope φ_ope σ_C W‖ ≤ 1 ↔
      ∃ (B₁ B₂ : ℝ) (S_jet : Finset (Fin 4 → ℕ)) (c_jet : (Fin 4 → ℕ) → ℂ),
        B₁ + B₂ ≤ 1 ∧
        ‖((ballCondExpect SU3Group su3GaugeCarrier.wilsonPlaq β M r_pair σ₀
              (fun U ↦ φ_a σ_L U * φ_b σ_R U) W : ℝ) : ℂ) -
            ∑ α ∈ S_jet, c_jet α * (monom4D α z : ℂ)‖ ≤ B₁ ∧
        ‖(∑ α ∈ S_jet, c_jet α * (monom4D α z : ℂ)) -
            (c_id + ∑ j : Fin K_ord,
              c_ope j * ((ballCondExpect SU3Group su3GaugeCarrier.wilsonPlaq β M r_pair σ₀
                (φ_ope j σ_C) W : ℝ) : ℂ))‖ ≤ B₂) ∧
    ρ / (euclidNorm4 z) ^ 9 ≤ (euclidNorm4 z) ^ (linearOPERemainderExponent4D.M K_ord) :=
  ⟨((symCentralDiff_even_quadratic_cancel_and_cubic_bound 1 2 3 0 0 z).1 ha.ne').1,
    (clampedWilsonC_laws opeBasis logPower ampBound wilsonC ch_a ch_b K_ord k z).1,
    gball_taylor_match_iff_single_ope_defect SU3Group su3GaugeCarrier.wilsonPlaq β
      σ₀ σ_L σ_R σ_C φ_a φ_b c_id c_ope φ_ope z W 1 zero_le_one,
    rho_mul_inv_pow9_le_rpow_opeRem linearOPERemainderExponent4D K_ord hz_pos hz_le1 hρ_cap⟩

/-- **K3 (`CVBT3c` & `CVBT3e`):** Exercises both the lossless `37 ↔ 36` equivalence
    `polyTowerReduced_iff_minimalWardKernel` and the 36-conjunct crown theorem
    `spanningCutSet_clayComplete4D_of_simplyConnected_minimalWardKernel`. -/
theorem k3_minimal_ward_kernel_crown_route_probe
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_sc : FaithfulGaugeCarrier G L.repDim)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq) (hcR : F_sc.c_R = killingRatio L)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_sc₀ : ℝ} (hβ_sc₀ : 2 * faithfulOneLoopSlope F_sc ≤ β_sc₀)
    {δβ_sc : ℕ → ℝ} (hδ_sc_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc m)
    (hδ_sc_zero : Tendsto δβ_sc atTop (𝓝 0))
    (hcold_sc : ∀ m : ℕ,
      swapDefect4D G F_sc.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m) (dyadicConfBase M₀ m) ≤ 1 / 80)
    (hlayer2A_span : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ), Tendsto K atTop atTop →
      ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
        2 * faithfulOneLoopSlope F_sc ≤ β_sc₁ →
        (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc₁ m) →
        Tendsto δβ_sc₁ atTop (𝓝 0) →
        (∀ m : ℕ,
          swapDefect4D G F_sc.wilsonPlaq
            (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m) (dyadicConfBase M₁ m) ≤ 1 / 80) →
        CoverSpanningCutSetLayer2AHyp L F_sc ℓ_conf M₁ K
          (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁))
    (hlayer3B_mwk : Layer3BIdentityCoverMinimalWardKernelAtLatticeLimitHyp L F_sc ℓ_conf) :
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    ∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier G d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D G F_faith) :=
  spanningCutSet_clayComplete4D_of_simplyConnected_minimalWardKernel L F_sc hplaq hcR hℓ hβ_sc₀
    hδ_sc_lo hδ_sc_zero hcold_sc hlayer2A_span hlayer3B_mwk

/-- **K4 (`CVBT4`):** Concrete unconditional check on `SUNGroup 2` and `SU3Group`. -/
theorem k4_su2_and_su3_concrete_probe
    {M R : ℕ} [NeZero M] (β : ℝ)
    (opeBasis : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
      Fin K_ord → FullChannelIdx4D)
    (logPower : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) → Fin K_ord → ℕ)
    (ampBound : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) → Fin K_ord → ℝ)
    (wilsonC : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
      Fin K_ord → Spacetime4 → ℂ)
    (z : Spacetime4) :
    ymExpect4D (SUNGroup 2) (sunGaugeCarrier 2 (by decide)).wilsonPlaq β (cube4 M)
        (annulusCondCentred (SUNGroup 2) (sunGaugeCarrier 2 (by decide)).wilsonPlaq β M R
          (plaqCubeCellField (sunGaugeCarrier 2 (by decide)).wilsonPlaq) 0) = 0 ∧
    intrinsicCollarWeibullVar SU3Group su3GaugeCarrier.wilsonPlaq β M R
        (plaqCubeCellField su3GaugeCarrier.wilsonPlaq) 1 1 1 1 = 0 ∧
    ‖clampedWilsonC opeBasis logPower ampBound wilsonC .scalar0pp .scalar0pp 1 0 z‖ ≤
      wilsonCoeffBound opeBasis logPower ampBound .scalar0pp .scalar0pp 1 0 z := by
  have hc := su2_and_su3_collarVacuum_and_symTaylor_concrete (M := M) (R := R) β
    (a := 1) one_ne_zero 0 1 0 opeBasis logPower ampBound wilsonC .scalar0pp .scalar0pp 1 0 z
  exact ⟨hc.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.2⟩

/-! ## Constructive Countermodels Refuting `Forged1`–`Forged4` -/

/-- Non-translation-covariant field vanishing at site `0` and equal to `1` away from `0`. -/
def nonOriginIndicatorField (M : ℕ) :
    Site4D (cube4 M) → (Link4D (cube4 M) → SU3Group) → ℝ :=
  fun z _ ↦ if z = 0 then 0 else 1

/-- Unit coordinate step `(1, 0, 0, 0)` on `cube4 M`. -/
def shift0OneSite (M : ℕ) : Site4D (cube4 M) :=
  Function.update 0 0 1

/-- **K5a (Refutes `Forged1`):** Bending site `0` to arbitrary `z : Site4D (cube4 M)` in
    `ymExpect4D ... (annulusCondCentred ... z) = 0` without translation covariance is false:
    for every `M ≥ 2`, `nonOriginIndicatorField M` has `Continuous (ψ z)` and `Continuous (ψ 0)`,
    yet `ymExpect4D SU3Group ... (annulusCondCentred ... 1 (nonOriginIndicatorField M)
    (shift0OneSite M)) = 1 ≠ 0`. -/
theorem k5a_forged1_countermodel {M : ℕ} [NeZero M] (hM : 2 ≤ M) :
    Continuous (nonOriginIndicatorField M 0) ∧
    Continuous (nonOriginIndicatorField M (shift0OneSite M)) ∧
    ymExpect4D SU3Group su3GaugeCarrier.wilsonPlaq 0 (cube4 M)
      (annulusCondCentred SU3Group su3GaugeCarrier.wilsonPlaq 0 M 1
        (nonOriginIndicatorField M) (shift0OneSite M)) ≠ 0 := by
  have hne : shift0OneSite M ≠ 0 := by
    intro h0
    have hc := congr_fun h0 0
    unfold shift0OneSite at hc
    simp only [Function.update_self, Pi.zero_apply] at hc
    change (1 : ZMod M) = 0 at hc
    rw [← Nat.cast_one] at hc
    have hdvd : M ∣ 1 := (ZMod.natCast_eq_zero_iff 1 M).mp hc
    have hle1 : M ≤ 1 := Nat.le_of_dvd zero_lt_one hdvd
    omega
  have hc0 : Continuous (nonOriginIndicatorField M 0) := by
    unfold nonOriginIndicatorField
    split_ifs <;> exact continuous_const
  have hcz : Continuous (nonOriginIndicatorField M (shift0OneSite M)) := by
    unfold nonOriginIndicatorField
    split_ifs <;> exact continuous_const
  refine ⟨hc0, hcz, ?_⟩
  have hfm : fieldMean su3GaugeCarrier.wilsonPlaq 0 (cube4 M) (nonOriginIndicatorField M) = 0 := by
    have h0_fn : nonOriginIndicatorField M 0 = fun _ ↦ (0 : ℝ) := by
      funext _; unfold nonOriginIndicatorField; simp
    unfold fieldMean
    rw [h0_fn]
    exact WilsonTimeSymmetries4D.ymExpect4D_const SU3Group su3GaugeCarrier.continuous_wilsonPlaq
      0 (cube4 M) 0
  have hbce : ∀ (j : Fin 1) (W : Link4D (cube4 M) → SU3Group),
      ballCondExpect SU3Group su3GaugeCarrier.wilsonPlaq 0 M (1 + j.1) (shift0OneSite M)
        (nonOriginIndicatorField M (shift0OneSite M)) W = 1 := fun j W ↦ by
    have hfn : nonOriginIndicatorField M (shift0OneSite M) = fun _ ↦ (1 : ℝ) := by
      funext _; unfold nonOriginIndicatorField; simp [hne]
    rw [hfn]
    unfold ballCondExpect
    simp only [mul_one]
    exact div_self (ballCondPartition_pos SU3Group su3GaugeCarrier.continuous_wilsonPlaq 0 M
      (1 + j.1) (shift0OneSite M) W).ne'
  have hann_eq : annulusCondCentred SU3Group su3GaugeCarrier.wilsonPlaq 0 M 1
      (nonOriginIndicatorField M) (shift0OneSite M) = fun _ ↦ (1 : ℝ) := by
    funext W
    unfold annulusCondCentred
    simp only [Nat.cast_one, div_one, one_mul, Fin.sum_univ_one]
    rw [hbce 0 W, hfm, sub_zero]
  rw [hann_eq, WilsonTimeSymmetries4D.ymExpect4D_const SU3Group
    su3GaugeCarrier.continuous_wilsonPlaq 0 (cube4 M) 1]
  exact one_ne_zero

/-- Half-rectified quadratic test function refuting `Forged2` when the negative-step Taylor bound
    at `-a` is dropped. -/
def halfQuadraticTest (t : ℝ) : ℂ :=
  if 0 ≤ t then (t : ℂ) ^ 2 else 0

/-- **K5b (Refutes `Forged2`):** Dropping the negative-step cubic remainder bound at `-a` in
    `symCentralDiff_even_quadratic_cancel_and_cubic_bound` is false: `halfQuadraticTest` matches
    `0 + 0 * t + 1 * t^2` with `0` error at `a = 1 > 0` (`B₃ = 0`), yet its central difference is
    `1 / 2 > 0`. -/
theorem k5b_forged2_countermodel :
    (0 : ℝ) < 1 ∧
    ‖halfQuadraticTest 1 - (0 + 0 * ((1 : ℝ) : ℂ) + 1 * ((1 : ℝ) : ℂ) ^ 2)‖ ≤ 0 * (1 : ℝ) ^ 3 ∧
    (0 : ℝ) ≤ 0 * (1 : ℝ) ^ 3 ∧
    ¬ (‖(halfQuadraticTest 1 - halfQuadraticTest (-1)) / (2 * ((1 : ℝ) : ℂ)) - 0‖ ≤
        0 * (1 : ℝ) ^ 2) := by
  have hp1 : halfQuadraticTest 1 = 1 := by
    unfold halfQuadraticTest; norm_num
  have hn1 : halfQuadraticTest (-1) = 0 := by
    unfold halfQuadraticTest; norm_num
  refine ⟨zero_lt_one, ?_, by norm_num, ?_⟩
  · rw [hp1]; norm_num
  · rw [hp1, hn1]
    have hval : ((1 : ℂ) - 0) / (2 * ((1 : ℝ) : ℂ)) - 0 = ((1 / 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hval, Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num

/-- **K5c (Refutes `Forged3`):** Relaxing `euclidNorm4 z ≤ 1` to `0 ≤ euclidNorm4 z` in
    `rho_mul_inv_pow9_le_rpow_opeRem` is false: at `z = ![2, 0, 0, 0]` (`euclidNorm4 z = 2 > 1`),
    `K_ord = 0`, `E_ope = linearOPERemainderExponent4D` (`M 0 = -5`), and `ρ = 512 = 2 ^ 9`,
    `ρ ≤ |z| ^ (⌈max 0 (-5)⌉ + 9)` holds, while `ρ / |z| ^ 9 = 1 > 1 / 32 = |z| ^ (-5)`. -/
theorem k5c_forged3_countermodel :
    0 < euclidNorm4 ![(2 : ℝ), 0, 0, 0] ∧
    0 ≤ euclidNorm4 ![(2 : ℝ), 0, 0, 0] ∧
    (512 : ℝ) ≤ (euclidNorm4 ![(2 : ℝ), 0, 0, 0]) ^
      (Nat.ceil (max 0 (linearOPERemainderExponent4D.M 0)) + 9) ∧
    ¬ ((512 : ℝ) / (euclidNorm4 ![(2 : ℝ), 0, 0, 0]) ^ 9 ≤
      (euclidNorm4 ![(2 : ℝ), 0, 0, 0]) ^ (linearOPERemainderExponent4D.M 0)) := by
  have hsq : euclidNormSq4 ![(2 : ℝ), 0, 0, 0] = 4 := by
    rw [euclidNormSq4_eq]; norm_num
  have hnorm : euclidNorm4 ![(2 : ℝ), 0, 0, 0] = 2 := by
    unfold euclidNorm4
    rw [hsq, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hM0 : linearOPERemainderExponent4D.M 0 = -5 := by
    change ((0 : ℕ) : ℝ) - 5 = -5; norm_num
  have hceil : Nat.ceil (max 0 (linearOPERemainderExponent4D.M 0)) = 0 := by
    rw [hM0, max_eq_left (by norm_num : (-5 : ℝ) ≤ 0), Nat.ceil_zero]
  rw [hnorm]
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · rw [hceil]; norm_num
  · rw [hM0]
    have hrp : (2 : ℝ) ^ (-5 : ℝ) = 1 / 32 := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
      norm_num
    rw [hrp]
    norm_num

/-- **K5d (Refutes `Forged4`):** At `γ_lf = 0` (relaxing `0 < γ_lf` to `0 ≤ γ_lf`), the empty
    event `G_loc = ∅` satisfies both `MeasurableSet ∅`, `ballCondExpect (∅.indicator ...) = 0`, and
    `ymExpect4D (∅ᶜ.indicator 1) = 1 = 1 * exp(-(0 * R))` unconditionally on `SUNGroup 2`, whereas
    `B_vac * ((uvAnnulusRadius 1 (twoLoopSpacing 1 2 m))⁻¹) ^ 1 → 0` cannot bound `1` eventually. -/
theorem k5d_forged4_countermodel (β : ℝ) (M R : ℕ) [NeZero M] (B_vac : ℝ) :
    MeasurableSet (∅ : Set (Link4D (cube4 M) → SUNGroup 2)) ∧
    (∀ (f : (Link4D (cube4 M) → SUNGroup 2) → ℝ) (W : Link4D (cube4 M) → SUNGroup 2),
      ballCondExpect (SUNGroup 2) (sunGaugeCarrier 2 (by decide)).wilsonPlaq β M (2 * R + 1) 0
        ((∅ : Set (Link4D (cube4 M) → SUNGroup 2)).indicator f) W = 0) ∧
    ymExpect4D (SUNGroup 2) (sunGaugeCarrier 2 (by decide)).wilsonPlaq β (cube4 M)
      ((∅ : Set (Link4D (cube4 M) → SUNGroup 2))ᶜ.indicator fun _ ↦ (1 : ℝ)) =
      1 * Real.exp (-(0 * (R : ℝ))) ∧
    ¬ (∀ᶠ m : ℕ in atTop,
        (1 : ℝ) ≤ B_vac * (((uvAnnulusRadius 1 (twoLoopSpacing 1 2 m) : ℝ))⁻¹) ^ 1) := by
  refine ⟨MeasurableSet.empty, fun f W ↦ ?_, ?_, ?_⟩
  · simp only [Set.indicator_empty]
    unfold ballCondExpect
    simp only [mul_zero, integral_zero, zero_div]
  · simp only [Set.compl_empty, Set.indicator_univ, zero_mul, neg_zero, Real.exp_zero, mul_one]
    exact WilsonTimeSymmetries4D.ymExpect4D_const (SUNGroup 2)
      (sunGaugeCarrier 2 (by decide)).continuous_wilsonPlaq β (cube4 M) 1
  · intro hev
    have hsp := twoLoopSpacing_properties (ℓ_conf := 1) (M₀ := 2) zero_lt_one (by decide)
    have hsep : ∀ᶠ m : ℕ in atTop,
        16 * ((0 : ℕ) + 3 : ℝ) * twoLoopSpacing 1 2 m ≤ 1 := by
      have hlim0 : Tendsto (fun m : ℕ ↦ 16 * ((0 : ℕ) + 3 : ℝ) * twoLoopSpacing 1 2 m)
          atTop (𝓝 0) := by
        simpa only [mul_zero] using hsp.2.2.2.const_mul (16 * ((0 : ℕ) + 3 : ℝ))
      exact hlim0.eventually (Iic_mem_nhds zero_lt_one)
    have hlim_inv : Tendsto (fun m : ℕ ↦
        |B_vac| * (((uvAnnulusRadius 1 (twoLoopSpacing 1 2 m) : ℝ))⁻¹) ^ 1) atTop (𝓝 0) := by
      have hdom : ∀ᶠ m : ℕ in atTop,
          |B_vac| * (((uvAnnulusRadius 1 (twoLoopSpacing 1 2 m) : ℝ))⁻¹) ^ 1 ≤
            (24 * |B_vac|) * twoLoopSpacing 1 2 m := by
        filter_upwards [hsep] with m hm
        have hb := uvAnnulusRadius_bounds (r_loc := 0) (hsp.1 m) zero_lt_one hm
        have hpos_lo : 0 < (1 : ℝ) / (24 * twoLoopSpacing 1 2 m) :=
          div_pos zero_lt_one (mul_pos (by norm_num) (hsp.1 m))
        have hinv_le : ((uvAnnulusRadius 1 (twoLoopSpacing 1 2 m) : ℝ))⁻¹ ≤
            24 * twoLoopSpacing 1 2 m := by
          have h1 := (inv_le_inv₀ (Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hb.1))
            hpos_lo).mpr hb.2.2.2.1
          rw [one_div, inv_inv] at h1
          exact h1
        simp only [pow_one]
        calc |B_vac| * ((uvAnnulusRadius 1 (twoLoopSpacing 1 2 m) : ℝ))⁻¹
            ≤ |B_vac| * (24 * twoLoopSpacing 1 2 m) :=
              mul_le_mul_of_nonneg_left hinv_le (abs_nonneg _)
          _ = (24 * |B_vac|) * twoLoopSpacing 1 2 m := by ring
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) hdom ?_
      simpa only [mul_zero] using hsp.2.2.2.const_mul (24 * |B_vac|)
    have hlt : ∀ᶠ m : ℕ in atTop,
        |B_vac| * (((uvAnnulusRadius 1 (twoLoopSpacing 1 2 m) : ℝ))⁻¹) ^ 1 < (1 / 2 : ℝ) :=
      hlim_inv.eventually (Iio_mem_nhds (by norm_num))
    obtain ⟨m, hm1, hm2⟩ := (hev.and hlt).exists
    have hle_abs : B_vac * (((uvAnnulusRadius 1 (twoLoopSpacing 1 2 m) : ℝ))⁻¹) ^ 1 ≤
        |B_vac| * (((uvAnnulusRadius 1 (twoLoopSpacing 1 2 m) : ℝ))⁻¹) ^ 1 :=
      mul_le_mul_of_nonneg_right (le_abs_self B_vac) (by positivity)
    linarith

end

end Aperanton.IdentityCoverCollarVacuumAndBallTaylorDischarge4DProbe
