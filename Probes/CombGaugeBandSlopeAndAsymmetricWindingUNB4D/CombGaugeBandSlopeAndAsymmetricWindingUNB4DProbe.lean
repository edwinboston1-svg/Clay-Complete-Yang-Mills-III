/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CombGaugeBandSlopeAndAsymmetricWindingUNB4D

/-!
# Probe for `Aperanton.CombGaugeBandSlopeAndAsymmetricWindingUNB4D`

Exercises `CGBA1`–`CGBA4` on `SU2Group` and `SUNGroup 3` (`SU3Group`), holds exact unbent copies of
all four `Forged1..4` controls (`§9BY.3`), and compiles explicit countermodels for `Forged2`–
`Forged4` (zero trivial-goal theorems).
-/

set_option autoImplicit false

namespace Aperanton.CombGaugeBandSlopeAndAsymmetricWindingUNB4D.Probe

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.ClayMillenniumSpec4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.UnboundedCold
open Aperanton.Klitys
open Aperanton.DefectSlopeLocalShift4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.KnabeHeatBathBlockAndInnerZoneCrossover4D
open Aperanton.GaugeInvariantKnabeAndLemmExitWeld4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.DefectCurvatureSeamCovariance4D
open Aperanton.PatchCombAxialGaugeAndLogSlopeWindowUNB4D
open Aperanton.CombGaugeBandSlopeAndAsymmetricWindingUNB4D

/-- Probe 1: exercises `CGBA1a`, `CGBA1c`, `CGBA3c`, `CGBA4a`, and `CGBA4b` on `SU2Group` and
    `SUNGroup 3` (`SU3Group`). -/
theorem probe_cgba1_cgba3c_cgba4_su2_and_su3
    {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₁₂ : β₁ < β₂)
    {L : ℕ} [NeZero L] (hL4 : 4 ≤ L) :
    (∃ β_star ∈ Set.Ioo β₁ β₂,
      (swapDefect4D (SUNGroup 3) (charPlaq (SUNGroup 3) su3FundRep) β₂ L -
          swapDefect4D (SUNGroup 3) (charPlaq (SUNGroup 3) su3FundRep) β₁ L) /
          (β₂ - β₁) =
        16 * (L : ℝ) ^ 4 * localShift (charPlaq (SUNGroup 3) su3FundRep) β_star L) ∧
    (Measure.gibbs (probHaar (SUNGroup 3))
        (cutOpenedBoltzmann4D (N := boxHalf4D L) L (charPlaq (SUNGroup 3) su3FundRep) β₁ 0)
        (sitePlaqSum (charPlaq (SUNGroup 3) su3FundRep) (midSiteHalf L)) =
      Measure.gibbs (probHaar (SUNGroup 3))
        (cutOpenedBoltzmann4D (N := boxFull4D L) L (charPlaq (SUNGroup 3) su3FundRep) β₁ 0)
        (sitePlaqSum (charPlaq (SUNGroup 3) su3FundRep) (midSiteFull L))) ∧
    ((LatticeGaugeModel4D.su2DiagI ^ 2 : SU2Group) ≠ 1 ∧
      torusPolyakovLoop4D
        (splitConfigEquiv SU2Group L
          (flatPolyakovCfg (N := boxHalf4D L) ![LatticeGaugeModel4D.su2DiagI ^ 2, 1, 1, 1],
           flatPolyakovCfg (N := boxHalf4D L) ![LatticeGaugeModel4D.su2DiagI ^ 2, 1, 1, 1]))
        (embedSite0 L 0) 0 = 1) := by
  have hs3 := continuous_charPlaq (SUNGroup 3) su3FundRep
  have hb3 : ∀ u : SUNGroup 3, |charPlaq (SUNGroup 3) su3FundRep u| ≤ ((3 : ℕ) : ℝ) :=
    fun u ↦ abs_charPlaq_le_dim (SUNGroup 3) su3FundRep u
  obtain ⟨β_star, hmem, hmvt, _, hsl⟩ :=
    (swapDefect4D_feynmanHellmann_mvt_and_bulkCancel hs3 hβ₁ hβ₁₂ L).1
  have hduh := localShift_and_defectSlope_eq_midSite_cutSeam_duhamel hL4 hs3 hb3 β₁
  have hw := (su2_su3_band_wrapSlope_and_asymmetric_winding_checks L).1
  exact ⟨⟨β_star, hmem, hmvt.trans hsl⟩, hduh.1, hw.1, hw.2.2.2.2⟩

/-- Probe 2 (Unbent copy of `Forged1` + `CGBA3c` `GroundedYangMills4D` weld on `SUNGroup 3`):
    exact unbent call to `unboundedCold_of_weakCoupling_band_wrapShift` at `≤ 1 / 80`. -/
theorem probe_unbent_forged1_and_grounded_weld
    {β₀ : ℝ} {M₀ : ℕ} (hM₀ : 0 < M₀)
    (hseed : swapDefect4D (SUNGroup 3)
      su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β₀ M₀ ≤ 1 / 80)
    {C_wrap : ℝ → ℝ}
    (hC_bdd : ∀ B : ℝ, β₀ ≤ B → ∃ c_B : ℝ, 0 < c_B ∧ ∀ β ∈ Set.Icc β₀ B, C_wrap β ≤ c_B)
    {ψ : ℕ → ℝ} (hψ_pos : ∀ k : ℕ, 0 < ψ k)
    (hψ_div : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, 1 / ψ k) atTop atTop)
    (hwrap_band : ∀ (k : ℕ) [NeZero (2 ^ k * M₀)] (β : ℝ),
      β₀ ≤ β →
      lastColdOf (SUNGroup 3) su3IsCompactConnectedSimpleLieGroup (2 ^ k * M₀) ≤ β →
      swapDefect4D (SUNGroup 3)
        su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (2 ^ k * M₀) ≤ 1 / 75 →
      ∃ c_bulk : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } → ℝ,
        (∀ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
          |ymExpect4D (SUNGroup 3) su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
              (boxHalf4D (2 ^ k * M₀))
              (fun U ↦ su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
                (plaquetteHolonomy4D U ((0 : Site4D (boxHalf4D (2 ^ k * M₀))), pq))) -
            c_bulk pq| ≤
            (C_wrap β * ψ k) / (β * ((2 ^ k * M₀ : ℕ) : ℝ) ^ 4)) ∧
        (∀ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
          |ymExpect4D (SUNGroup 3) su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
              (boxFull4D (2 ^ k * M₀))
              (fun U ↦ su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
                (plaquetteHolonomy4D U ((0 : Site4D (boxFull4D (2 ^ k * M₀))), pq))) -
            c_bulk pq| ≤
            (C_wrap β * ψ k) / (β * ((2 ^ k * M₀ : ℕ) : ℝ) ^ 4))) :
    (∀ k : ℕ, β₀ ≤ lastColdOf (SUNGroup 3) su3IsCompactConnectedSimpleLieGroup (2 ^ k * M₀)) ∧
    (∀ (N : ℕ), 0 < N → ∀ β : ℝ,
      swapDefect4D (SUNGroup 3) su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β N ≤
        1 / 75 →
      β ≤ lastColdOf (SUNGroup 3) su3IsCompactConnectedSimpleLieGroup (2 * N)) ∧
    UnboundedCold
      (swapDefect4D (SUNGroup 3) su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq) :=
  unboundedCold_of_weakCoupling_band_wrapShift
    (SUNGroup 3) su3IsCompactConnectedSimpleLieGroup hM₀ hseed hC_bdd hψ_pos hψ_div hwrap_band

/-- Probe 3 (Unbent copy of `Forged2` + geometric summability countermodel `ψ k = 2^k`):
    exact unbent call to `unconditional_dobrushin_and_cutSeam_duhamel_band_unboundedCold`, plus
    proof that `ψ k = 2^k` satisfies `Forged2`'s bent hypothesis `0 ≤ ∑` while bounded by `2`. -/
theorem probe_unbent_forged2_and_geom_countermodel
    {C_seam : ℝ → ℝ}
    (hC_bdd : ∀ B : ℝ, 1 / (700 * (su3IsCompactConnectedSimpleLieGroup.repDim : ℝ)) ≤ B →
      ∃ c_B : ℝ, 0 < c_B ∧
        ∀ β ∈ Set.Icc (1 / (700 * (su3IsCompactConnectedSimpleLieGroup.repDim : ℝ))) B,
          C_seam β ≤ c_B)
    {ψ : ℕ → ℝ} (hψ_pos : ∀ k : ℕ, 0 < ψ k) (hψ_mono : Monotone ψ)
    (hψ_div : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, 1 / ψ k) atTop atTop)
    (hseam_band : ∀ (N : ℕ) [NeZero N], 4 ≤ N → ∀ β : ℝ,
      1 / (700 * (su3IsCompactConnectedSimpleLieGroup.repDim : ℝ)) ≤ β →
      lastColdOf (SUNGroup 3) su3IsCompactConnectedSimpleLieGroup N ≤ β →
      swapDefect4D (SUNGroup 3)
        su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β N ≤ 1 / 75 →
      |∫ τ in (0 : ℝ)..1,
        (gibbsCov (probHaar (SUNGroup 3))
            (cutOpenedBoltzmann4D (N := boxHalf4D N) N
              su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β τ)
            (sitePlaqSum su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq (midSiteHalf N))
            (cutSeamAction N su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β) -
          gibbsCov (probHaar (SUNGroup 3))
            (cutOpenedBoltzmann4D (N := boxFull4D N) N
              su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β τ)
            (sitePlaqSum su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq (midSiteFull N))
            (cutSeamAction N su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β))| ≤
        (C_seam β * ψ (Nat.log 2 N)) / (β * (N : ℝ) ^ 4)) :
    UnboundedCold
      (swapDefect4D (SUNGroup 3) su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq) ∧
    (∀ n : ℕ, 0 ≤ ∑ k ∈ Finset.range n, (1 / ((2 : ℝ) ^ k)) ∧
      (∑ k ∈ Finset.range n, (1 / ((2 : ℝ) ^ k))) ≤ 2) := by
  refine ⟨unconditional_dobrushin_and_cutSeam_duhamel_band_unboundedCold
    (SUNGroup 3) su3IsCompactConnectedSimpleLieGroup hC_bdd hψ_pos hψ_mono hψ_div hseam_band,
    fun n ↦ ⟨Finset.sum_nonneg fun k _ ↦ by positivity, ?_⟩⟩
  have htel : ∀ m : ℕ,
      (∑ k ∈ Finset.range m, (1 / ((2 : ℝ) ^ k))) = 2 - 1 / ((2 : ℝ) ^ (m - 1)) ∨ m = 0 := by
    intro m
    induction m with
    | zero => right; rfl
    | succ j ih =>
      left
      rcases ih with hsum | rfl
      · rcases j with _ | j'
        · norm_num
        · rw [Finset.sum_range_succ, hsum]
          simp only [Nat.add_sub_cancel]
          have hp : (2 : ℝ) ^ (j' + 1) = 2 * (2 : ℝ) ^ j' := by rw [pow_succ]; ring
          rw [hp]
          field_simp
          ring
      · norm_num
  rcases htel n with hsum | rfl
  · rw [hsum]
    have hnn : 0 ≤ 1 / ((2 : ℝ) ^ (n - 1)) := by positivity
    linarith
  · norm_num

/-- Probe 4 (Unbent copy of `Forged3` + `1 / (β * L^3)` linear-blowup countermodel on
    `SUNGroup 3`). -/
theorem probe_unbent_forged3_and_cubic_countermodel
    {β C_wrap : ℝ} (hβ : 0 < β) (L : ℕ) [NeZero L]
    (c_bulk : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } → ℝ)
    (hh : ∀ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
      |ymExpect4D (SUNGroup 3) (charPlaq (SUNGroup 3) su3FundRep) β (boxHalf4D L)
          (fun U ↦ charPlaq (SUNGroup 3) su3FundRep
            (plaquetteHolonomy4D U ((0 : Site4D (boxHalf4D L)), pq))) - c_bulk pq| ≤
        C_wrap / (β * (L : ℝ) ^ 4))
    (hf : ∀ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
      |ymExpect4D (SUNGroup 3) (charPlaq (SUNGroup 3) su3FundRep) β (boxFull4D L)
          (fun U ↦ charPlaq (SUNGroup 3) su3FundRep
            (plaquetteHolonomy4D U ((0 : Site4D (boxFull4D L)), pq))) - c_bulk pq| ≤
        C_wrap / (β * (L : ℝ) ^ 4)) :
    (|localShift (charPlaq (SUNGroup 3) su3FundRep) β L| ≤ 12 * C_wrap / (β * (L : ℝ) ^ 4) ∧
      |defectSlope (charPlaq (SUNGroup 3) su3FundRep) β L| ≤ 192 * C_wrap / β) ∧
    (0 < C_wrap →
      192 * C_wrap / β < 16 * ((2 : ℕ) : ℝ) ^ 4 * (12 * C_wrap / (β * ((2 : ℕ) : ℝ) ^ 3))) := by
  have hs3 := continuous_charPlaq (SUNGroup 3) su3FundRep
  have hb3 : ∀ u : SUNGroup 3, |charPlaq (SUNGroup 3) su3FundRep u| ≤ ((3 : ℕ) : ℝ) :=
    fun u ↦ abs_charPlaq_le_dim (SUNGroup 3) su3FundRep u
  refine ⟨(defectSlope_le_inv_beta_of_wrapShift_and_cutSeam_integral hs3 hb3 hβ L).1
    c_bulk hh hf, fun hCw ↦ ?_⟩
  have hrew : 16 * ((2 : ℕ) : ℝ) ^ 4 * (12 * C_wrap / (β * ((2 : ℕ) : ℝ) ^ 3)) =
      384 * C_wrap / β := by
    field_simp [hβ.ne']
    norm_num
  rw [hrew]
  exact div_lt_div_of_pos_right (by linarith) hβ

/-- Probe 5 (Unbent copy of `Forged4` + `midPatchEquiv` matching + `L = 2, m = 2` wrap-collision
    refutation of `Forged4` on `SU2Group`). -/
theorem probe_unbent_forged4_and_cut_collision
    {L m : ℕ} [NeZero L] (hm : 2 ≤ m) (hm_sub : L / 2 + m ≤ L) (β : ℝ)
    {g_h : (dressedCubePatch4D m (midSiteHalf L) → SU2Group) → ℝ} {Kg : ℝ}
    (hg : Measure.Obs g_h Kg) :
    ((∀ ρ : Fin 4, m < boxHalf4D L ρ ∧ m < boxFull4D L ρ) ∧
      (IsInteriorPatchGaugeInvariant m (midSiteHalf L) g_h →
        ∀ ω : Link4D (boxHalf4D L) → SU2Group,
          Measure.gibbs (probHaar SU2Group)
              (fun τ : dressedCubePatch4D m (midSiteHalf L) → SU2Group ↦
                cutOpenedBoltzmann4D (N := boxHalf4D L) L
                  (charPlaq SU2Group su2FundRep) β 0 (patchUpdate ω τ)) g_h =
            Measure.gibbs (probHaar SU2Group)
              (fun σ : PatchNonTreeLinks m (midSiteHalf L) → SU2Group ↦
                cutOpenedBoltzmann4D (N := boxHalf4D L) L
                  (charPlaq SU2Group su2FundRep) β 0
                  (patchUpdate ω (extendPatchNonTree m (midSiteHalf L) σ)))
              (fun σ ↦ g_h (extendPatchNonTree m (midSiteHalf L) σ)))) ∧
    (Measure.gibbs (probHaar SU2Group)
        (cutOpenedBoltzmann4D (N := boxHalf4D L) L (charPlaq SU2Group su2FundRep) β 0)
        (fun U ↦ g_h (fun q ↦ U q.1)) =
      Measure.gibbs (probHaar SU2Group)
        (cutOpenedBoltzmann4D (N := boxFull4D L) L (charPlaq SU2Group su2FundRep) β 0)
        (fun V ↦ g_h (fun q ↦ V (midPatchEquiv hm_sub q).1))) ∧
    (2 / 2 ≤ 2 ∧ ¬ (2 / 2 + 2 ≤ 2) ∧
      ¬ (∀ ρ : Fin 4, 2 < boxHalf4D 2 ρ ∧ 2 < boxFull4D 2 ρ)) := by
  have hs2 := continuous_charPlaq SU2Group su2FundRep
  have hs2_conj := charPlaq_conj SU2Group su2FundRep
  have hb2 : ∀ u : SU2Group, |charPlaq SU2Group su2FundRep u| ≤ ((2 : ℕ) : ℝ) :=
    fun u ↦ abs_charPlaq_le_dim SU2Group su2FundRep u
  have h := cutOpened_midPatch_and_combNonTree_expect_eq hm hm_sub hs2 hs2_conj hb2 β hg
  refine ⟨⟨h.1, h.2.2⟩, h.2.1, by omega, by omega, fun hall ↦ ?_⟩
  have hlt : 2 < 2 := (hall 0).1
  omega

end Aperanton.CombGaugeBandSlopeAndAsymmetricWindingUNB4D.Probe
