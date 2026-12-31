/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVSubExpCompositeAndOrbitLaplacian4D

set_option autoImplicit false

namespace Aperanton.UVSubExpCompositeAndOrbitLaplacian4DProbe

open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.FaithfulRescaledCubeField4D
open Aperanton.RescaledScheduleGroundedBridge4D Aperanton.RescaledPythagoreanRotLimit4D
open Aperanton.UVPropagatorAndAnisotropySymanzik4D
open Aperanton.UVShortDistanceAFAndAnnulus4D Aperanton.UVOctaveScales4D
open Aperanton.UVMultiscalePolymerDescent4D Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.UVCurvedPyramidAndBoxCumulant4D
open Aperanton.UVContractibleAxialGaugeAndPyramidCollar4D
open Aperanton.UVSourceCarryingRGAndWeylO4Weld4D
open Aperanton.CentreFluxSU2Sectors4D
open Aperanton.UVSubExpCompositeAndOrbitLaplacian4D

noncomputable section

/-- `k1`: Concrete `(7 / 11)` Weyl log-spacing domination on `(ℓ_conf = 1, M₀ = 2)` and `SU2Group`
    log-rate `hrot` bridge. -/
theorem k1_weyl_log_spacing_and_su2_hrot
    (F_sc : FaithfulGaugeCarrier SU2Group 2)
    (β_sc : ℕ → ℝ) (K : ℕ → ℕ)
    (hiso : ∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ (F_s : OffDiagSchwartzSubmodule k),
      ∃ (C_F α : ℝ), 0 < α ∧ ∀ᶠ m : ℕ in atTop,
        let a_m := twoLoopSpacing 1 2 m
        let φ_m := faithfulRescaledCubeField F_sc
          (canonicalCubeScale F_sc.c_R (twoLoopSpacing 1 2) m)
          (β_sc m) (cube4 (twoLoopTorusSide 2 K m))
        ‖latticeSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide 2 K m)) a_m φ_m k F_s.1
          - o4HaarIsoSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide 2 K m)) a_m φ_m k
              F_s.1‖ ≤ C_F * (1 + |Real.log a_m|) ^ (-α)) :
    (∀ᶠ m : ℕ in atTop,
      (∏ s ∈ Finset.range m, weylStepFactor (7 / 11 : ℝ) 1 s) ≤
        (2 / Real.log 2) ^ (7 / 11 : ℝ) *
          (1 + |Real.log (twoLoopSpacing 1 2 m)|) ^ (-(7 / 11 : ℝ))) ∧
    ∀ (k : ℕ) (F_s : OffDiagSchwartzSubmodule k),
      Tendsto (fun m : ℕ ↦
        latticeSchwinger F_sc.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide 2 K m)) (twoLoopSpacing 1 2 m)
            (faithfulRescaledCubeField F_sc
              (canonicalCubeScale F_sc.c_R (twoLoopSpacing 1 2) m)
              (β_sc m) (cube4 (twoLoopTorusSide 2 K m))) k
            (schwartzO4N k (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F_s.1) -
          latticeSchwinger F_sc.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide 2 K m)) (twoLoopSpacing 1 2 m)
            (faithfulRescaledCubeField F_sc
              (canonicalCubeScale F_sc.c_R (twoLoopSpacing 1 2) m)
              (β_sc m) (cube4 (twoLoopTorusSide 2 K m))) k F_s.1)
        atTop (𝓝 0) := by
  have hw := weyl_seven_elevenths_log_spacing_bound_and_hrot_weld (M₀ := 2) one_pos
  exact ⟨hw.1, hw.2 F_sc β_sc K hiso⟩

/-- `k2`: Concrete `probHaar SU2Group` instantiation of `subgauss_quad_centered_subexp_moment_le`
    at `k = 2` (`Q ≡ 0`, `α = 1`, `M = 1`). -/
theorem k2_su2_haar_centered_subexp_moment :
    (∫ _g : SU2Group, ((0 : ℝ) - ∫ _g' : SU2Group, (0 : ℝ) ∂(probHaar SU2Group))
        ∂(probHaar SU2Group)) = 0 ∧
    (∫ _g : SU2Group, |(0 : ℝ) - ∫ _g' : SU2Group, (0 : ℝ) ∂(probHaar SU2Group)| ^ 2
        ∂(probHaar SU2Group)) ≤ 2 * 1 * (2 / (1 : ℝ)) ^ 2 * (Nat.factorial 2 : ℝ) := by
  have hm := subgauss_quad_centered_subexp_moment_le (probHaar SU2Group)
    (Q := fun _ ↦ 0) measurable_const (fun _ ↦ le_rfl) (α := 1) (M := 1) one_pos le_rfl
    (by simp)
    (by simp [probReal_univ])
  exact ⟨hm.1, (hm.2.2 (by decide : 1 ≤ 2)).2⟩

/-- `k3`: Concrete `SU2Group` orbit-space covariant Laplacian non-negativity and horizontal
    `Contact - Variance` Pythagoras on `cube4 2`. -/
theorem k3_su2_orbitCovLap_nonneg_and_pythagoras
    (U : Link4D (cube4 2) → SU2Group)
    (ξ : Site4D (cube4 2) → Matrix (Fin 2) (Fin 2) ℂ) :
    0 ≤ (∑ x : Site4D (cube4 2), frobInner (ξ x) (orbitCovLap4D su2FundRep U ξ x)) ∧
    let δA := adjCovDiff4D su2FundRep U ξ
    let δA_horiz := fun e ↦ δA e - adjCovDiff4D su2FundRep U ξ e
    (∑ e : Link4D (cube4 2), (frobNorm (δA_horiz e)) ^ 2) =
      (∑ e : Link4D (cube4 2), (frobNorm (δA e)) ^ 2) -
        ∑ x : Site4D (cube4 2), frobInner (adjCovDiv4D su2FundRep U δA x) (ξ x) := by
  have _ : ∀ μ : Fin 4, NeZero (cube4 2 μ) := fun _ ↦ inferInstance
  refine ⟨((orbitCovLap4D_selfAdjoint_and_nonneg su2FundRep U).2.2 ξ).2, ?_⟩
  exact (orbitHorizontalProj_contact_minus_variance su2FundRep U (adjCovDiff4D su2FundRep U ξ) ξ
    rfl).2.2

/-- `k4`: Concrete two-sided `SU2Group` abelian `su2DiagI` zero mode vs `su2TwistEaterCfg 2`
    trivial `𝔰𝔲(2)` kernel on `cube4 2`. -/
theorem k4_su2_abelian_zero_mode_vs_twistEater_trivial_kernel :
    0 < frobNorm su2Gen3 ∧
    orbitCovLap4D su2FundRep (fun _ : Link4D (cube4 2) ↦ LatticeGaugeModel4D.su2DiagI)
      (fun _ ↦ su2Gen3) = 0 ∧
    (∀ ξ : Site4D (cube4 2) → Matrix (Fin 2) (Fin 2) ℂ,
      Matrix.trace (ξ 0) = 0 →
      orbitCovLap4D su2FundRep (su2TwistEaterCfg 2) ξ = 0 →
      ξ = 0) := by
  have hf := su2_abelian_zero_mode_vs_twistEater_trivial_kernel_foils 2
  refine ⟨hf.1.2.2.2.2.2.2, hf.2.1 _ fun _ ↦ ?_, hf.2.2.2⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [su2FundRep, LatticeGaugeModel4D.su2DiagI, su2Gen3, Matrix.mul_apply, Fin.sum_univ_two]

end

end Aperanton.UVSubExpCompositeAndOrbitLaplacian4DProbe
