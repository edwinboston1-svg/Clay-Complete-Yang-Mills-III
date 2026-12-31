/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.InhomogeneousPlaquetteDialBlockSchurAndSixteenthTiltShare4D

/-
Positive KATs and Axiom Probe for
InhomogeneousPlaquetteDialBlockSchurAndSixteenthTiltShare4D
-/

set_option autoImplicit false

namespace Aperanton.InhomogeneousPlaquetteDialBlockSchurProbe

open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.MarginalFreeEnergySandwichAndMixedDifferenceBound4D
open Aperanton.GaugeFormSchurComplementAndTrilinearCochainBlockStep4D
open Aperanton.InhomogeneousPlaquetteDialBlockSchurAndSixteenthTiltShare4D

private instance neZero_scale2_probe {Nc : Fin 4 → ℕ} [h : ∀ μ, NeZero (Nc μ)]
    (μ : Fin 4) : NeZero (scaleBox4D 2 Nc μ) :=
  ⟨Nat.mul_ne_zero (by decide) (Nat.mul_ne_zero (by decide) (h μ).out)⟩

/-- `K1`: Across `J = 2` dyadic doublings, constant preservation (`c = 3`), exact `1 / 256`
    total-mass scaling, and non-spreading `{0, 1} ^ 4` support invariance for an origin-supported
    plaquette indicator. -/
theorem kat1_descend_const_mass_and_fineOffset_support
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] :
    (∀ P : Plaquette4D Nc,
      descendCoarsePlaqWeight4D Nc 2 (fun _ ↦ (3 : ℝ)) P = 3) ∧
    (∀ w : Plaquette4D (scaleBox4D 2 Nc) → ℝ,
      (∑ P : Plaquette4D Nc, descendCoarsePlaqWeight4D Nc 2 w P) =
        (1 / 256 : ℝ) * ∑ p : Plaquette4D (scaleBox4D 2 Nc), w p) ∧
    (∀ (Z : Site4D Nc) (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }),
      Z ∉ Set.range (fineOffset (Nf := Nc)) →
      descendCoarsePlaqWeight4D Nc 2
        (fun p ↦ if p.1 = (0 : Site4D (scaleBox4D 2 Nc)) then (1 : ℝ) else 0) (Z, pq) = 0) := by
  obtain ⟨_, _, _, hconst, hsum, hsupp⟩ := descendCoarsePlaqWeight4D_laws Nc 2
  refine ⟨hconst 3, fun w ↦ ?_, fun Z pq hZ ↦ hsupp (fun y pq' hy ↦ ?_) Z pq hZ⟩
  · rw [hsum w]; norm_num
  · have hne : y ≠ (0 : Site4D (scaleBox4D 2 Nc)) := by
      intro h0
      subst h0
      refine hy ⟨fun _ ↦ false, ?_⟩
      funext ρ
      dsimp [fineOffset, boolStep]
      exact Nat.cast_zero
    exact ite_eq_right_iff.mpr fun h0 ↦ False.elim (hne h0)

/-- `K2`: Coarse gauge-gradient vanishing, half-stiffness floor under negative local tilts
    (`1 / 2 ≤ w p`), and `1 / 256` local tilt share decoupled from the uniform `513` coupler factor
    across `J = 2` rungs (`aSeq = fun _ ↦ 1`). -/
theorem kat2_inhom_schur_gauge_inv_floor_and_sixteenth_tilt
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] :
    (∀ (w : Plaquette4D (scaleBox4D 2 Nc) → ℝ), (∀ p, 0 ≤ w p) →
      ∀ g : Site4D Nc → ℝ,
        inhomBlockSchurForm4D ℝ (fun _ ↦ 1) Nc 2 w (latticeGrad4D g) = 0) ∧
    (∀ {w : Plaquette4D (scaleBox4D 2 Nc) → ℝ}, (∀ p, (1 / 2 : ℝ) ≤ w p) →
      ∀ Y : Link4D Nc → ℝ,
        (1 / 2 : ℝ) * inhomBlockSchurForm4D ℝ (fun _ ↦ 1) Nc 2 (fun _ ↦ 1) Y ≤
          inhomBlockSchurForm4D ℝ (fun _ ↦ 1) Nc 2 w Y) ∧
    (∀ {δw : Plaquette4D (scaleBox4D 2 Nc) → ℝ}, (∀ p, 0 ≤ δw p) →
      ∀ (Y : Link4D Nc → ℝ) {M_curl : ℝ},
        (∀ P : Plaquette4D Nc, ‖linPlaqCurl Y P‖ ^ 2 ≤ M_curl) →
        inhomBlockSchurForm4D ℝ (fun _ ↦ 1) Nc 2 (fun p ↦ 1 + δw p) Y ≤
          513 * (∑ P : Plaquette4D Nc, ‖linPlaqCurl Y P‖ ^ 2) +
            (1 / 256 : ℝ) * (∑ p : Plaquette4D (scaleBox4D 2 Nc), δw p) * M_curl) := by
  have ha : ∀ k : ℕ, (0 : ℝ) ≤ (fun _ ↦ (1 : ℝ)) k := fun _ ↦ zero_le_one
  obtain ⟨hfl, _, hdec⟩ := inhomBlockSchurForm4D_floor_and_decoupled_tilt_le (E := ℝ) ha Nc
  refine ⟨fun w hw g ↦ (inhomBlockSchurForm4D_nonneg_homog_and_gauge_inv ha Nc 2 hw).2.2.2 g,
    fun {w} hw Y ↦ ?_, fun {δw} hδw Y {M_curl} hM ↦ ?_⟩
  · have h1 := hfl 2 (w_min := (1 / 2 : ℝ)) (by norm_num) hw Y
    have hm : min (1 : ℝ) (1 / 2) = 1 / 2 := by norm_num
    rwa [hm] at h1
  · have h2 := (hdec 2 (c₀ := 1) zero_le_one hδw Y).2 hM
    dsimp only [descendCouplerSum] at h2
    linarith

/-- `K3`: Degenerate constant-pickup check (`ψ = 5`) on `[-1, 1] ^ 2` at `t = 1 / 2`: the straddling
    free-energy tilt difference-quotient sandwich collapses to exact equality `5`. -/
theorem kat3_freeEnergy_const_pickup_sandwich_collapse :
    (boxFreeEnergy 2 (-1) 1 (fun _ ↦ (0 : ℝ) + (1 / 2 : ℝ) * 5) -
        boxFreeEnergy 2 (-1) 1 (fun _ ↦ (0 : ℝ))) / (1 / 2 : ℝ) = 5 := by
  have hlt : (-1 : ℝ) < 1 := by norm_num
  have ht : (0 : ℝ) < 1 / 2 := by norm_num
  have hs := (boxFreeEnergy_tilt_diffQuot_sandwich (D := 2) hlt ht
    (W := fun _ ↦ (0 : ℝ)) (ψ := fun _ ↦ (5 : ℝ)) continuous_const continuous_const).1
  have hc0 : boxProbExpect 2 (-1) 1 (fun _ ↦ (0 : ℝ)) (fun _ ↦ (5 : ℝ)) = 5 :=
    boxProbExpect_const hlt continuous_const 5
  have hcp : boxProbExpect 2 (-1) 1 (fun _ ↦ (0 : ℝ) + (1 / 2 : ℝ) * 5) (fun _ ↦ (5 : ℝ)) = 5 :=
    boxProbExpect_const hlt (continuous_const.add (continuous_const.mul continuous_const)) 5
  linarith [hs.1, hs.2, hc0, hcp]

#print axioms kat1_descend_const_mass_and_fineOffset_support
#print axioms kat2_inhom_schur_gauge_inv_floor_and_sixteenth_tilt
#print axioms kat3_freeEnergy_const_pickup_sandwich_collapse

end Aperanton.InhomogeneousPlaquetteDialBlockSchurProbe
