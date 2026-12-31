/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.PatchCombAxialGaugeAndLogSlopeWindowUNB4D

/-!
# Probe for `Aperanton.PatchCombAxialGaugeAndLogSlopeWindowUNB4D`

Exercises `PCAG1`–`PCAG4` on `SU2Group` and `SUNGroup 3` (`SU3Group`), comb spanning-forest axial
gauge fixing, Haar Jacobian `1`, `N, L`-independent patch Holley–Stroock bounds, two-regime
`[0, β₀]` + `[β₀, ∞)` log-slope `(UNB)`, and flat Polyakov winding obstructions (zero
trivial-truth theorems).
-/

set_option autoImplicit false

namespace Aperanton.PatchCombAxialGaugeAndLogSlopeWindowUNB4D.Probe

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.ClayMillenniumSpec4D
open Aperanton.UnboundedCold
open Aperanton.Klitys
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.KnabeHeatBathBlockAndInnerZoneCrossover4D
open Aperanton.GaugeInvariantKnabeAndLemmExitWeld4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.PatchCombAxialGaugeAndLogSlopeWindowUNB4D

/-- Probe 1: exercises `PCAG1a`–`PCAG1c` (`patchCombTree_card_and_interior_gauge_fixing`,
    `patchCombGauge_haar_jacobian_one_gibbsVar`, and
    `cutMidSlab_patch_holleyStroock_gap_pos_unconditional`) on `SUNGroup 3`. -/
theorem probe_pcag1_su3_comb_gauge_jacobian_and_holley_stroock
    {N : Fin 4 → ℕ} [∀ ρ, NeZero (N ρ)]
    {m : ℕ} (hm : 2 ≤ m) (hm_lt : ∀ ρ : Fin 4, m < N ρ)
    (L : ℕ) (β : ℝ) (x₀ : Site4D N) (ω : Link4D N → SUNGroup 3)
    {g : (dressedCubePatch4D m x₀ → SUNGroup 3) → ℝ} {Kg : ℝ}
    (hg : Measure.Obs g Kg) (hg_gi : IsInteriorPatchGaugeInvariant m x₀ g) :
    ((patchCombTree4D m x₀).card = (m - 1) ^ 4) ∧
    (Fintype.card (PatchNonTreeLinks m x₀) = 4 * m ^ 4 - (m - 1) ^ 4) ∧
    (gibbsVar (probHaar (SUNGroup 3))
        (fun τ : dressedCubePatch4D m x₀ → SUNGroup 3 ↦
          cutMidSlabBoltzmann4D (N := N) L
            (charPlaq (SUNGroup 3) su3FundRep) β 1 1 (patchUpdate ω τ)) g =
      gibbsVar (probHaar (SUNGroup 3))
        (fun σ : PatchNonTreeLinks m x₀ → SUNGroup 3 ↦
          cutMidSlabBoltzmann4D (N := N) L
            (charPlaq (SUNGroup 3) su3FundRep) β 1 1
            (patchUpdate ω (extendPatchNonTree m x₀ σ)))
        (fun σ ↦ g (extendPatchNonTree m x₀ σ))) ∧
    (patchHolleyStroockGap ((3 : ℕ) : ℝ) β m *
        gibbsVar (probHaar (SUNGroup 3))
          (fun τ : dressedCubePatch4D m x₀ → SUNGroup 3 ↦
            cutMidSlabBoltzmann4D (N := N) L
              (charPlaq (SUNGroup 3) su3FundRep) β 1 1 (patchUpdate ω τ)) g ≤
      heatBathDirichlet (probHaar (SUNGroup 3))
        (fun τ : dressedCubePatch4D m x₀ → SUNGroup 3 ↦
          cutMidSlabBoltzmann4D (N := N) L
            (charPlaq (SUNGroup 3) su3FundRep) β 1 1 (patchUpdate ω τ)) g) := by
  have htree := patchCombTree_card_and_interior_gauge_fixing (G := SUNGroup 3) hm hm_lt x₀
  have hjac := patchCombGauge_haar_jacobian_one_gibbsVar hm hm_lt L
    (continuous_charPlaq (SUNGroup 3) su3FundRep)
    (charPlaq_conj (SUNGroup 3) su3FundRep)
    (fun u ↦ abs_charPlaq_le_dim (SUNGroup 3) su3FundRep u)
    β 1 1 x₀ ω hg hg_gi
  have hN2 : ∀ μ : Fin 4, 2 ≤ N μ := fun μ ↦ hm.trans (hm_lt μ).le
  have hm1 : 1 ≤ m := Nat.le_trans (Nat.le_refl 1) (by omega : 1 ≤ m)
  have hhs := cutMidSlab_patch_holleyStroock_gap_pos_unconditional hN2 L
    (continuous_charPlaq (SUNGroup 3) su3FundRep)
    (fun u ↦ abs_charPlaq_le_dim (SUNGroup 3) su3FundRep u)
    β (by norm_num : |(1 : ℝ)| ≤ 1) (by norm_num : |(1 : ℝ)| ≤ 1) hm1 x₀ ω hg
  exact ⟨htree.2.2.1, htree.2.2.2.1, hjac.2, hhs.2⟩

/-- Probe 2: exercises `PCAG2c` and `PCAG2d`
    (`twoRegime_bar45_seed_and_logSlope_groundedYangMills4D` and
    `unconditional_dobrushin37_and_weakCoupling_logSlope_unboundedCold`) on `SUNGroup 3`. -/
theorem probe_pcag2_su3_dobrushin37_and_bar45_twoRegime
    {C : ℝ → ℝ}
    (hC_bdd : ∀ B : ℝ, 1 / (700 * (su3IsCompactConnectedSimpleLieGroup.repDim : ℝ)) ≤ B →
      ∃ c_B : ℝ, 0 < c_B ∧
        ∀ β ∈ Set.Icc (1 / (700 * (su3IsCompactConnectedSimpleLieGroup.repDim : ℝ))) B,
          C β ≤ c_B)
    (hslope_even : ∀ (N : ℕ), 6 ≤ N → ∀ β : ℝ,
      1 / (700 * (su3IsCompactConnectedSimpleLieGroup.repDim : ℝ)) ≤ β →
      lastColdAt (SUNGroup 3) su3IsCompactConnectedSimpleLieGroup (17 / 1600) (2 * N) ≤ β →
      0 < swapDefect4D (SUNGroup 3) su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
        β (2 * N) →
      swapDefect4D (SUNGroup 3) su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
        β (2 * N) ≤ 1 / 80 →
      defectSlope su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (2 * N) ≤
        C β * swapDefect4D (SUNGroup 3) su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
            β (2 * N) *
          Real.log (1 / swapDefect4D (SUNGroup 3)
            su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (2 * N))) :
    ((36 : ℝ) / 37 <
      1 - 18 * (su3IsCompactConnectedSimpleLieGroup.repDim : ℝ) *
        (1 / (700 * (su3IsCompactConnectedSimpleLieGroup.repDim : ℝ)))) ∧
    UnboundedCold
      (swapDefect4D (SUNGroup 3) su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq) :=
  unconditional_dobrushin37_and_weakCoupling_logSlope_unboundedCold
    (SUNGroup 3) su3IsCompactConnectedSimpleLieGroup hC_bdd hslope_even

/-- Probe 3: exercises `PCAG4a` and `PCAG4b` (`torusPolyakovLoop_conj_and_flat_winding_obstruction`
    and `su2_su3_combGauge_crossover37_and_polyakov_checks`) on `SU2Group` and periodic tori. -/
theorem probe_pcag4_su2_polyakov_winding_and_torus_wrap
    {N : Fin 4 → ℕ} [∀ ρ, NeZero (N ρ)] (μ : Fin 4) (γ : Site4D N → SU2Group)
    {c : ℕ} [NeZero c] (x₀ : Site4D (fun _ ↦ c)) :
    (∀ p : Plaquette4D N,
      plaquetteHolonomy4D
        (flatPolyakovCfg (N := N) (fun _ ↦ LatticeGaugeModel4D.su2DiagI)) p = 1) ∧
    (∃ e : Link4D N, e.2 = μ ∧
      gaugeTransform4D γ
        (flatPolyakovCfg (N := N) (fun _ ↦ LatticeGaugeModel4D.su2DiagI)) e ≠ 1) ∧
    (dressedCubePatch4D c x₀ = Finset.univ ∧
      (Finset.univ.filter fun z : Site4D (fun _ ↦ c) ↦
        IsInteriorPatchSite4D c x₀ z).card = c ^ 4) := by
  have hc := (su2_su3_combGauge_crossover37_and_polyakov_checks (N := N)).2.2.2 μ γ
  have hw := (torusPolyakovLoop_conj_and_flat_winding_obstruction
    (N := N) (G := SU2Group)).2.2 x₀
  exact ⟨hc.1, hc.2, hw⟩

end Aperanton.PatchCombAxialGaugeAndLogSlopeWindowUNB4D.Probe
