/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVSignedPerm384AndLayer2ASynthesis4D

set_option autoImplicit false

namespace Aperanton.UVSignedPerm384AndLayer2ASynthesis4DProbe

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecFieldChecks4D Aperanton.ClaySpecCellReflection4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.AnisotropyDim6Suppression4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.FaithfulRescaledCubeField4D
open Aperanton.LatticeGroup4D
open SignedPerm4
open Aperanton.UVCurvedCollarAndLatticeAF4D
open Aperanton.UVSignedPerm384AndLayer2ASynthesis4D

noncomputable section

/-- `k1`: Concrete off-wall floor reflection `⌊-(1 / 2) / 1⌋ = -1`, `card SignedPerm4 = 384`, and
    exact `384`-element `SignedPerm4` invariance of `latticeSchwinger` on `SU2Group` (`cube4 4`). -/
theorem k1_floor_neg_and_su2_signedPerm384_schwinger
    (F_sc : FaithfulGaugeCarrier SU2Group 2) (g : SignedPerm4)
    (F : SchwartzMap (SpacetimeN 2) ℂ) :
    ⌊-(1 / 2 : ℝ) / 1⌋ = -1 ∧
    Fintype.card SignedPerm4 = 384 ∧
    latticeSchwinger F_sc.wilsonPlaq 1 (cube4 4) 1
        (faithfulRescaledCubeField F_sc 1 1 (cube4 4)) 2 (schwartzO4N 2 (toOrthogonal g) F) =
      latticeSchwinger F_sc.wilsonPlaq 1 (cube4 4) 1
        (faithfulRescaledCubeField F_sc 1 1 (cube4 4)) 2 F := by
  have hnot_wall : (1 / 2 : ℝ) ∉ latticeWall1D 1 := by
    rintro ⟨m, hm⟩
    have h2 : ((2 * m : ℤ) : ℝ) = 1 := by push_cast; linarith
    have h3 : 2 * m = 1 := by exact_mod_cast h2
    omega
  have hfl := (floor_neg_div_and_offCoordGridN_ae (a := 1) one_pos 1).1 (1 / 2) hnot_wall
  have hfl0 : ⌊(1 / 2 : ℝ) / 1⌋ = 0 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  rw [hfl0] at hfl
  obtain ⟨hc_conj, hc_inv⟩ := charPlaq_conj_and_inv F_sc.rep
  have h384 := siteCorr_offGrid_and_latticeSchwinger_signedPerm4_eq (L := 4)
    hc_conj hc_inv 1 one_pos
    (plaqCubeCellField F_sc.wilsonPlaq)
    (fun y U ↦ plaqCubeCellField_cellRefl0 F_sc.wilsonPlaq hc_conj hc_inv y U)
    (fun σ y U ↦ plaqCubeCellField_ofPerm σ F_sc.wilsonPlaq hc_inv y U)
  exact ⟨by linarith [hfl.2], h384.1, h384.2.2.2 F_sc 1 g 2 F⟩

/-- `k2`: Concrete `SignedPerm4` equivariance of `gridMidpointN` with zero `O(a)` shift and
    `SU2Group` discrete midpoint `siteCorrSites` invariance on `cube4 4`. -/
theorem k2_gridMidpointN_signedPerm4_equivariant_and_su2_siteCorr
    (F_sc : FaithfulGaugeCarrier SU2Group 2) (g : SignedPerm4) :
    o4EquivN 2 (toOrthogonal g) (gridMidpointN 1 2 (fun _ _ ↦ 0)) =
      gridMidpointN 1 2 (fun _ ↦ actCellInt g (fun _ ↦ 0)) ∧
    siteCorrSites F_sc.wilsonPlaq 1 (cube4 4) (faithfulRescaledCubeField F_sc 1 1 (cube4 4)) 2
        (fun _ ↦ idxSite (cube4 4) (actCellInt g (fun _ ↦ 0))) =
      siteCorrSites F_sc.wilsonPlaq 1 (cube4 4) (faithfulRescaledCubeField F_sc 1 1 (cube4 4)) 2
        (fun _ ↦ idxSite (cube4 4) (fun _ ↦ 0)) := by
  have hm := gridMidpointN_signedPerm4_equivariant_and_siteCorr_eq (L := 4) F_sc 1 1 one_pos 2 g
    (fun _ _ ↦ 0)
  exact ⟨hm.2.1, hm.2.2⟩

/-- `k3`: Concrete degree-`≤ 3` isotropy and degree-`4` `(euclidNormSq4)²` vs `hypercubicQuartic4`
    `O(4)` restoration criterion (`4 = 4 * 1` vs `2 ≠ 4 * 1`). -/
theorem k3_polynomial_selection_rules_deg2_and_deg4 :
    (∀ (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (v : Spacetime4),
      (∑ μ : Fin 4, ∑ ν : Fin 4, (if μ = ν then (1 : ℝ) else 0) *
        (o4Equiv4 Q v μ * o4Equiv4 Q v ν)) =
      (∑ μ : Fin 4, ∑ ν : Fin 4, (if μ = ν then (1 : ℝ) else 0) * (v μ * v ν))) ∧
    ¬ (∀ (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (v : Spacetime4),
      hypercubicQuartic4 (o4Equiv4 Q v) = hypercubicQuartic4 v) := by
  obtain ⟨hdeg3, hdeg4⟩ := signedPerm4_polynomial_selection_rules_deg3_and_deg4
  have h1 := hdeg3 0 (fun _ ↦ 0) (fun μ ν ↦ if μ = ν then 1 else 0) (fun _ _ _ ↦ 0) (fun g v ↦ by
    simp only [zero_mul, Finset.sum_const_zero, zero_add, add_zero]
    have hdiag : ∀ w : Spacetime4,
        (∑ μ : Fin 4, ∑ ν : Fin 4, (if μ = ν then (1 : ℝ) else 0) * (w μ * w ν)) =
          euclidNormSq4 w := fun w ↦ by
      rw [euclidNormSq4_eq]
      simp [Fin.sum_univ_four, sq]
    rw [hdiag (g • v), hdiag v, ← toOrthogonal_mulVec]
    exact euclidNormSq4_o4Equiv4 (toOrthogonal g) v)
  have hq_poly : ∀ v : Spacetime4,
      (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        (if ν = μ ∧ ρ = μ ∧ σ = μ then (1 : ℝ) else 0) * (v μ * v ν * v ρ * v σ)) =
      hypercubicQuartic4 v := by
    intro v
    unfold hypercubicQuartic4
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    fin_cases μ <;> simp [Fin.sum_univ_four, pow_succ, mul_assoc]
  have h2 := hdeg4 (fun μ ν ρ σ ↦ if ν = μ ∧ ρ = μ ∧ σ = μ then 1 else 0) (fun g v ↦ by
    dsimp only
    rw [hq_poly (g • v), hq_poly v]
    exact (corner_cellRefl0_breaks_vs_cubeCell_signedPerm384_and_quartic_anisotropy_foils.2.1 g v))
  refine ⟨fun Q v ↦ ?_, fun hall ↦ ?_⟩
  · have hQ := h1.2 Q v
    simpa only [zero_mul, Finset.sum_const_zero, zero_add, add_zero] using hQ
  · have hiff := h2.2.mp fun Q v ↦ by
      dsimp only
      rw [hq_poly (o4Equiv4 Q v), hq_poly v]
      exact hall Q v
    dsimp only at hiff
    rw [hq_poly ![1, 1, 0, 0], hq_poly ![1, 0, 0, 0]] at hiff
    unfold hypercubicQuartic4 at hiff
    rw [Fin.sum_univ_four, Fin.sum_univ_four] at hiff
    norm_num at hiff

/-- `k4`: Concrete `SU2Group` corner-field `cellRefl0` failure on `cube4 2` and
    `hypercubicQuartic4` Pythagorean rotation evaluation `= 337 / 625 ≠ 1`. -/
theorem k4_su2_corner_breaks_cellRefl0_and_quartic_337_625 :
    (∃ U : Link4D (cube4 2) → SU2Group,
      plaqSiteField su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq (cellRefl0 0) U ≠
        plaqSiteField su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq 0
          (reflLinkConfig0 U)) ∧
    hypercubicQuartic4
        (o4Equiv4 (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) (![1, 0, 0, 0] : Spacetime4)) =
      337 / 625 := by
  have hf := corner_cellRefl0_breaks_vs_cubeCell_signedPerm384_and_quartic_anisotropy_foils
  exact ⟨hf.1 (le_refl 2) 0, hf.2.2.2.1⟩

end

end Aperanton.UVSignedPerm384AndLayer2ASynthesis4DProbe
