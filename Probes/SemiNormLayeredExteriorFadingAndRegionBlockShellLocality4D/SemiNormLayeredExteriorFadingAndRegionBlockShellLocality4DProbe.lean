/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SemiNormLayeredExteriorFadingAndRegionBlockShellLocality4D

/-!
# Positive KAT and Axiom Probe for `SemiNormLayeredExteriorFadingAndRegionBlockShellLocality4D`
-/

set_option autoImplicit false

namespace Aperanton.SemiNormLayeredExteriorFadingProbe

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.Peristrophe Aperanton.RescaledOffDiagShellBound4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D
open Aperanton.LayerSchurModulusAndExteriorFadingRate4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.SemiNormLayeredExteriorFadingAndRegionBlockShellLocality4D

/-- `K1`: Degenerate `q = 0` check on `SNLF1` (`L = 0`, constant observable `f = 7`) and Euclidean
    semi-norm equivalence check. -/
theorem kat1_zero_semiNorm_and_eucl_recovery :
    IsQuadSemiNormOn 3 (fun _ : Fin 3 → ℝ ↦ (0 : ℝ)) ∧
    IsQuadSemiNormOn 3 (fun v : Fin 3 → ℝ ↦ ∑ i : Fin 3, (v i) ^ 2) ∧
    boxProbExpect 2 (-1) 1 (fun _ ↦ (0 : ℝ)) (fun _ ↦ (7 : ℝ) ^ 2) -
      (boxProbExpect 2 (-1) 1 (fun _ ↦ (0 : ℝ)) (fun _ ↦ (7 : ℝ))) ^ 2 ≤ 0 := by
  refine ⟨⟨fun _ ↦ le_rfl, fun _ _ ↦ by ring⟩, isQuadSemiNormOn_eucl 3, ?_⟩
  have hvar := boxProbExpect_variance_le_of_semiNorm (D := 2) (a := -1) (b := 1) (κ := 1) (L := 0)
    (by norm_num) (by norm_num) le_rfl (q := fun _ ↦ (0 : ℝ)) (fun _ ↦ le_rfl)
    (W := fun _ ↦ (0 : ℝ)) (f := fun _ ↦ (7 : ℝ)) continuous_const continuous_const
    (fun _ _ _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp)
  simpa using hvar

/-- `K2`: Concrete `ε = 1 / 10` check of
    `twoCoordLayer_isotropic_neg_and_semiNorm_contraction` and flat-box response decay across all
    `n : ℕ` two-coordinate layers (`flatDim (fun _ ↦ 2) n`). -/
theorem kat2_twoCoord_isotropic_neg_and_three_layer_fading :
    (∀ μ : ℝ, 0 ≤ μ → μ ≤ (1 / 10 : ℝ) →
      (1 / 10 : ℝ) - (1 : ℝ) ^ 2 / ((1 + 1 / 10 : ℝ) + μ) < 0) ∧
    0 < twoCoordSchurRoot (1 / 10) ∧
    (1 : ℝ) / ((1 + 1 / 10 : ℝ) + twoCoordSchurRoot (1 / 10)) < 1 ∧
    ∀ n : ℕ,
      |boxProbExpect (flatDim (fun _ ↦ 2) n) (-1) 1
          (fun z ↦ twoCoordCoupling (1 / 10) 0 (flatHead (fun _ ↦ 2) n z) +
            flatLayeredDensity (fun _ ↦ 2) (fun _ ↦ twoCoordCoupling (1 / 10))
              (fun t x ↦ (twoCoordSchurRoot (1 / 10) / 2) * (x 0) ^ 2 + t * x 0) n 1 z)
          (fun z ↦ flatHead (fun _ ↦ 2) n z 0) -
        boxProbExpect (flatDim (fun _ ↦ 2) n) (-1) 1
          (fun z ↦ twoCoordCoupling (1 / 10) 0 (flatHead (fun _ ↦ 2) n z) +
            flatLayeredDensity (fun _ ↦ 2) (fun _ ↦ twoCoordCoupling (1 / 10))
              (fun t x ↦ (twoCoordSchurRoot (1 / 10) / 2) * (x 0) ^ 2 + t * x 0) n 0 z)
          (fun z ↦ flatHead (fun _ ↦ 2) n z 0)| ≤
        (1 : ℝ) * ((1 : ℝ) *
            ((1 : ℝ) / ((1 + 1 / 10 : ℝ) + twoCoordSchurRoot (1 / 10))) ^ n) /
          ((1 + 1 / 10 : ℝ) + twoCoordSchurRoot (1 / 10)) := by
  have hmain := twoCoordLayer_isotropic_neg_and_semiNorm_contraction
    (ε := 1 / 10) (a := -1) (b := 1) (by norm_num) (by norm_num) (by norm_num)
  rcases hmain with ⟨hiso, hquad, _, hμ_pos, hμ_eq, hrate, hAx, hAy, hAcross⟩
  refine ⟨fun μ hμ0 hμ1 ↦
      hiso (1 / 10) (1 + 1 / 10) μ le_rfl le_rfl hμ0 hμ1 (by linarith),
    hμ_pos, hrate, fun n ↦ ?_⟩
  set μ := twoCoordSchurRoot (1 / 10)
  have hκ_pos : 0 < (1 + 1 / 10 : ℝ) + μ := by linarith
  have hBc : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Continuous (fun x : Fin 2 → ℝ ↦ (μ / 2) * (x 0) ^ 2 + t * x 0) :=
    fun _ _ ↦ (continuous_const.mul ((continuous_apply 0).pow 2)).add
      (continuous_const.mul (continuous_apply 0))
  have hBx : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      MidConvexSemiNormOn 2 (-1) 1 firstCoordSemiNorm
        (fun x : Fin 2 → ℝ ↦ (μ / 2) * (x 0) ^ 2 + t * x 0) μ := by
    intro t _ x y _ _
    unfold firstCoordSemiNorm
    linarith [show ((μ / 2) * (x 0) ^ 2 + t * x 0 + ((μ / 2) * (y 0) ^ 2 + t * y 0)) / 2 -
      ((μ / 2) * ((x 0 + y 0) / 2) ^ 2 + t * ((x 0 + y 0) / 2)) =
      (μ / 8) * (x 0 - y 0) ^ 2 by ring]
  have hBlip : PathCrossSemiNormLipOn 2 (-1) 1 firstCoordSemiNorm
      (fun t (x : Fin 2 → ℝ) ↦ (μ / 2) * (x 0) ^ 2 + t * x 0) 1 := by
    intro t _ t' _ x y _ _
    unfold firstCoordSemiNorm
    have hid : ((μ / 2) * (x 0) ^ 2 + t' * x 0 - ((μ / 2) * (x 0) ^ 2 + t * x 0)) -
        ((μ / 2) * (y 0) ^ 2 + t' * y 0 - ((μ / 2) * (y 0) ^ 2 + t * y 0)) =
        (t' - t) * (x 0 - y 0) := by ring
    rw [hid, abs_mul, Real.sqrt_sq_eq_abs, one_mul]
  have hAc_one : Continuous fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
      twoCoordCoupling (1 / 10) p.1 p.2 := by
    unfold twoCoordCoupling
    exact (continuous_const.mul ((((continuous_apply 0).comp continuous_snd).pow 2).add
      (((continuous_apply 1).comp continuous_snd).pow 2))).add
      (continuous_const.mul ((((continuous_apply 0).comp continuous_fst).sub
        ((continuous_apply 0).comp continuous_snd)).pow 2))
  have hA0c : Continuous (twoCoordCoupling (1 / 10) 0) :=
    hAc_one.comp (continuous_const.prodMk continuous_id)
  exact boxProbExpect_flatLayered_response_with_semiNorm_rate (D := fun _ ↦ 2)
    (a := -1) (b := 1) (m_x := 1 + 1 / 10) (m_y := 1) (m₀ := 1 + 1 / 10)
    (ℓ := 1) (μ := μ) (lam := 1) (L_g := 1) (n := n)
    (by norm_num) zero_le_one zero_le_one zero_le_one hκ_pos hκ_pos hμ_eq.le
    (q := fun _ ↦ firstCoordSemiNorm) (fun _ _ ↦ hquad)
    (fun _ _ ↦ hAc_one) (fun _ _ y _ ↦ hAx y)
    (fun _ _ y y' _ _ x _ ↦ hAy y y' x)
    (fun _ _ y y' _ _ x x' _ _ ↦ hAcross y y' x x')
    hBc hBx hBlip hA0c (hAx 0) (continuous_apply 0)
    (fun x y _ _ ↦ by unfold firstCoordSemiNorm; rw [Real.sqrt_sq_eq_abs, one_mul])

/-- `K3`: Concrete `Nc = cube4 4, Nf = cube4 8` check of `SNLF4` plaquette and stapled-path
    block-shell nearest-neighbor locality. -/
theorem kat3_cube4_four_eight_shell_locality
    (p : Plaquette4D (cube4 8)) (ℓ : Link4D (cube4 4))
    {η : Fin 4 → Bool} (hη : η ∈ faceOffsets4D ℓ.2) (σ : Equiv.Perm (Fin 4)) :
    (∀ e₁ ∈ plaquetteLinks4D p, ∀ e₂ ∈ plaquetteLinks4D p,
      siteInfDist (fineBlock4D (Nc := cube4 4) (Nf := cube4 8) (fun _ ↦ rfl) e₁.1)
        (fineBlock4D (Nc := cube4 4) (Nf := cube4 8) (fun _ ↦ rfl) e₂.1) ≤ 1) ∧
    (∀ e₁ ∈ stapledBlockPathLinks4D (Nf := cube4 8) ℓ η σ,
      ∀ e₂ ∈ stapledBlockPathLinks4D (Nf := cube4 8) ℓ η σ,
      siteInfDist (fineBlock4D (Nc := cube4 4) (Nf := cube4 8) (fun _ ↦ rfl) e₁.1)
        (fineBlock4D (Nc := cube4 4) (Nf := cube4 8) (fun _ ↦ rfl) e₂.1) ≤ 1) :=
  ⟨(plaquette4D_links_fineBlock_siteInfDist_le_one.{0} (Nc := cube4 4) (Nf := cube4 8)
      (fun _ ↦ rfl) p).2,
   (stapledBlockPath_links_fineBlock_mem_pair_and_dist_le_one.{0} (Nc := cube4 4) (Nf := cube4 8)
      (fun _ ↦ rfl) ℓ hη σ).2.2⟩

#print axioms kat1_zero_semiNorm_and_eucl_recovery
#print axioms kat2_twoCoord_isotropic_neg_and_three_layer_fading
#print axioms kat3_cube4_four_eight_shell_locality

end Aperanton.SemiNormLayeredExteriorFadingProbe
