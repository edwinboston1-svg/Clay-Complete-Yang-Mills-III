/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CurvedWilsonMidpointConvexityAndPyrTailDischarge4D

/-!
# Forged Control 4 for `Aperanton.CurvedWilsonMidpointConvexityAndPyrTailDischarge4D`

Staked in `STAKE_WAVE9_CWMP.md`: relaxes strict Laplace scale positivity `0 < η₀` to
`0 ≤ η₀` in `CWMP3a` (`pyr_collar_freeSeam_and_stopping_hoffB_master_weld`). Must fail
with `errors=1, warnings=0, mvars=0`.
-/

set_option autoImplicit false

namespace Aperanton.CurvedWilsonMidpointConvexityAndPyrTailDischarge4DForged4

open Filter Set Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.SimpleLieMatrixReduction4D Aperanton.AllCompactSimpleLieGroups
open Aperanton.CompactSimpleGaugeData4D Aperanton.ClayYangMillsDefs Aperanton.OffDiagOSDatum
open Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledOffDiagShellBound4D
open Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVOctaveScales4D Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.UVContractibleAxialGaugeAndPyramidCollar4D
open Aperanton.CurvedWilsonMidpointConvexityAndPyrTailDischarge4D

theorem forged4_pyr_master_weld_with_nonneg_eta
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf c_0 : ℝ} (hℓ : 0 < ℓ_conf) (hc_0 : 0 < c_0)
    {M₁ : ℕ} [NeZero M₁] {β_sc : ℕ → ℝ} (hβ_top : Tendsto β_sc atTop atTop)
    {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop)
    {R₀ : ℕ} (hR₀ : 1 ≤ R₀)
    {η₀ M_pyr : ℝ} (aSeq : ℕ → ℕ → ℝ) (hη₀ : 0 ≤ η₀) (hM_pyr : 0 ≤ M_pyr)
    (hpyr : ∀ (s k : ℕ), 2 ≤ k → ∀ᶠ m : ℕ in atTop,
      ∀ y : Site4D (scaleBox4D (m - s) (cube4 (uvCoarseSide M₁ K s m))),
        ∃ E_col : Set ((Link4D (cube4 (uvCoarseSide M₁ K s m)) → G_sc) ×
            (TrajLink4D (cube4 (uvCoarseSide M₁ K s m)) (m - s) → G_sc)),
          MeasurableSet E_col ∧
          (∫ p : (Link4D (cube4 (uvCoarseSide M₁ K s m)) → G_sc) ×
                (TrajLink4D (cube4 (uvCoarseSide M₁ K s m)) (m - s) → G_sc),
              E_col.indicator (fun p ↦
                iterTrajBoltzmann G_sc F_sc.wilsonPlaq (aSeq m) (β_sc m)
                    (cube4 (uvCoarseSide M₁ K s m)) (m - s) p.1 p.2 *
                  Real.exp ((η₀ * (twoLoopSpacing ℓ_conf M₁ s) ^ 4) *
                    |pyrCondExpect G_sc F_sc.wilsonPlaq (aSeq m) (β_sc m)
                      (uvCoarseSide M₁ K s m) (m - s) R₀ (coarseProjSite (m - s) y)
                      (fun U ↦ faithfulRescaledCubeField F_sc
                        (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
                        (β_sc m)
                        (scaleBox4D (m - s) (cube4 (uvCoarseSide M₁ K s m))) y U)
                      p.1 p.2|)) p
              ∂((linkHaar4D G_sc (cube4 (uvCoarseSide M₁ K s m))).prod
                (trajHaar4D G_sc (cube4 (uvCoarseSide M₁ K s m)) (m - s)))) /
            wilsonPartition4D G_sc F_sc.wilsonPlaq (β_sc m)
              (scaleBox4D (m - s) (cube4 (uvCoarseSide M₁ K s m))) ≤ M_pyr ∧
          (∫ p : (Link4D (cube4 (uvCoarseSide M₁ K s m)) → G_sc) ×
                (TrajLink4D (cube4 (uvCoarseSide M₁ K s m)) (m - s) → G_sc),
              E_colᶜ.indicator (fun p ↦
                iterTrajBoltzmann G_sc F_sc.wilsonPlaq (aSeq m) (β_sc m)
                    (cube4 (uvCoarseSide M₁ K s m)) (m - s) p.1 p.2 *
                  |pyrCondExpect G_sc F_sc.wilsonPlaq (aSeq m) (β_sc m)
                    (uvCoarseSide M₁ K s m) (m - s) R₀ (coarseProjSite (m - s) y)
                    (fun U ↦ faithfulRescaledCubeField F_sc
                      (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
                      (β_sc m)
                      (scaleBox4D (m - s) (cube4 (uvCoarseSide M₁ K s m))) y U)
                    p.1 p.2| ^ k) p
              ∂((linkHaar4D G_sc (cube4 (uvCoarseSide M₁ K s m))).prod
                (trajHaar4D G_sc (cube4 (uvCoarseSide M₁ K s m)) (m - s)))) /
            wilsonPartition4D G_sc F_sc.wilsonPlaq (β_sc m)
              (scaleBox4D (m - s) (cube4 (uvCoarseSide M₁ K s m))) ≤
            (η₀⁻¹ * ((twoLoopSpacing ℓ_conf M₁ s)⁻¹) ^ 4) ^ k * (k.factorial : ℝ)) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ {δ : ℝ}, 0 < δ → ∀ᶠ m : ℕ in atTop,
        ∀ x ∈ offDiagShell4D k δ,
          x ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) *
              twoLoopSpacing ℓ_conf M₁ m / 4) →
          |siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (twoLoopSpacing ℓ_conf M₁ m)
              (faithfulRescaledCubeField F_sc
                (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) (β_sc m)
                (cube4 (twoLoopTorusSide M₁ K m))) k x| ≤
            C₀ ^ k * (k.factorial : ℝ) * (1 + δ ^ (-(4 * (k : ℤ) + 3))) ∧
          |siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (twoLoopSpacing ℓ_conf M₁ m)
              (faithfulRescaledCubeField F_sc
                (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) (β_sc m)
                (cube4 (twoLoopTorusSide M₁ K m))) k x| ≤
            C₀ ^ k * ((k.factorial : ℝ)) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3))) := by
  obtain ⟨_, _, hweld⟩ :=
    pyr_collar_freeSeam_and_stopping_hoffB_master_weld
      L_sc F_sc hℓ hc_0 (M₁ := M₁) hβ_top hK_top hR₀
  exact hweld (η₀ := η₀) (M_pyr := M_pyr) aSeq hη₀ hM_pyr hpyr

end Aperanton.CurvedWilsonMidpointConvexityAndPyrTailDischarge4DForged4
