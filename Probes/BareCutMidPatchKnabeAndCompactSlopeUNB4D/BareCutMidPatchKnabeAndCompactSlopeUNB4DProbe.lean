/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.BareCutMidPatchKnabeAndCompactSlopeUNB4D

/-!
# Probe for `Aperanton.BareCutMidPatchKnabeAndCompactSlopeUNB4D`

Exercises `BCKP1`–`BCKP4` on `SU2Group` and `SU3Group`, bare `36 / m` plaquette patch overlap,
single-coupling exit sides, and `β = 0` `m = 37` non-vacuity (zero trivial-truth theorems).
-/

set_option autoImplicit false

namespace Aperanton.BareCutMidPatchKnabeAndCompactSlopeUNB4D.Probe

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.UnboundedCold
open Aperanton.OneLinkDobrushinColdWindow4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.KnabeHeatBathBlockAndInnerZoneCrossover4D
open Aperanton.GaugeInvariantKnabeAndLemmExitWeld4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.BareCutMidPatchKnabeAndCompactSlopeUNB4D

/-- Probe 1: exercises `BCKP1a` (`unboundedCold_of_plain_cutMidSlab_heatBath_gap`) and `BCKP1b`
    (`unboundedCold_of_bareDressedCutMid_patch_knabe_gap`) on `SU3Group`. -/
theorem probe_bckp1_su3_plain_and_bareDressed_unb
    (hplain : ∀ B : ℝ, ∃ β : ℝ, B ≤ β ∧ 0 ≤ β ∧ ∃ γ : ℝ, 0 < γ ∧
      ∀ L_min : ℕ, ∃ (L : ℕ) (_ : NeZero L), 6 ≤ L ∧ L_min ≤ L ∧
        (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
          ∀ {f : (Link4D (boxHalf4D L) → SU3Group) → ℝ} {Kf : ℝ},
            Measure.Obs f Kf → IsGaugeInvariantObs f →
            γ * gibbsVar (probHaar SU3Group)
                (cutMidSlabBoltzmann4D (N := boxHalf4D L) L
                  (charPlaq SU3Group su3FundRep) β τ u) f ≤
              heatBathDirichlet (probHaar SU3Group)
                (cutMidSlabBoltzmann4D (N := boxHalf4D L) L
                  (charPlaq SU3Group su3FundRep) β τ u) f) ∧
        (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
          ∀ {f : (Link4D (boxFull4D L) → SU3Group) → ℝ} {Kf : ℝ},
            Measure.Obs f Kf → IsGaugeInvariantObs f →
            γ * gibbsVar (probHaar SU3Group)
                (cutMidSlabBoltzmann4D (N := boxFull4D L) L
                  (charPlaq SU3Group su3FundRep) β τ u) f ≤
              heatBathDirichlet (probHaar SU3Group)
                (cutMidSlabBoltzmann4D (N := boxFull4D L) L
                  (charPlaq SU3Group su3FundRep) β τ u) f))
    (hdressed : ∀ B : ℝ, ∃ β : ℝ, B ≤ β ∧ 0 ≤ β ∧
      ∃ (m : ℕ), 2 < m ∧ ∃ Γ_m : ℝ,
        4 * (2 : ℝ) * (4 * ((2 + 1 : ℕ) : ℝ) ^ 8) / (m : ℝ) < Γ_m ∧
        ∀ L_min : ℕ, ∃ (L : ℕ) (_ : NeZero L), m ≤ L ∧ L_min ≤ L ∧
          (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
            ∀ (x₀ : Site4D (boxHalf4D L)) (ω : Link4D (boxHalf4D L) → SU3Group)
              {g : (dressedCubePatch4D m x₀ → SU3Group) → ℝ} {Kg : ℝ},
              Measure.Obs g Kg → IsInteriorPatchGaugeInvariant m x₀ g →
              Γ_m * gibbsVar (probHaar SU3Group)
                  (fun σ : dressedCubePatch4D m x₀ → SU3Group ↦
                    dressedCutMidBoltzmann4D (N := boxHalf4D L) (r₀ := 2) L
                      (charPlaq SU3Group su3FundRep) β 0 0 τ u (patchUpdate ω σ)) g ≤
                heatBathDirichlet (probHaar SU3Group)
                  (fun σ : dressedCubePatch4D m x₀ → SU3Group ↦
                    dressedCutMidBoltzmann4D (N := boxHalf4D L) (r₀ := 2) L
                      (charPlaq SU3Group su3FundRep) β 0 0 τ u (patchUpdate ω σ)) g) ∧
          (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
            ∀ (x₀ : Site4D (boxFull4D L)) (ω : Link4D (boxFull4D L) → SU3Group)
              {g : (dressedCubePatch4D m x₀ → SU3Group) → ℝ} {Kg : ℝ},
              Measure.Obs g Kg → IsInteriorPatchGaugeInvariant m x₀ g →
              Γ_m * gibbsVar (probHaar SU3Group)
                  (fun σ : dressedCubePatch4D m x₀ → SU3Group ↦
                    dressedCutMidBoltzmann4D (N := boxFull4D L) (r₀ := 2) L
                      (charPlaq SU3Group su3FundRep) β 0 0 τ u (patchUpdate ω σ)) g ≤
                heatBathDirichlet (probHaar SU3Group)
                  (fun σ : dressedCubePatch4D m x₀ → SU3Group ↦
                    dressedCutMidBoltzmann4D (N := boxFull4D L) (r₀ := 2) L
                      (charPlaq SU3Group su3FundRep) β 0 0 τ u (patchUpdate ω σ)) g)) :
    UnboundedCold (swapDefect4D SU3Group (charPlaq SU3Group su3FundRep)) ∧
    UnboundedCold (swapDefect4D SU3Group (charPlaq SU3Group su3FundRep)) :=
  ⟨unboundedCold_of_plain_cutMidSlab_heatBath_gap
      (continuous_charPlaq SU3Group su3FundRep)
      (charPlaq_conj SU3Group su3FundRep)
      (fun g ↦ abs_charPlaq_le_dim SU3Group su3FundRep g) hplain,
    unboundedCold_of_bareDressedCutMid_patch_knabe_gap
      (continuous_charPlaq SU3Group su3FundRep)
      (charPlaq_conj SU3Group su3FundRep)
      (fun g ↦ abs_charPlaq_le_dim SU3Group su3FundRep g) hdressed⟩

/-- Probe 2: exercises `BCKP2b` (`barePlaq_patch_overlap_card_ge`) and `BCKP3a`
    (`swapDefect4D_cold_of_bareCutMidSlab_patch_thirtySix_div_m`) on `SU3Group`. -/
theorem probe_bckp2_bckp3_su3_overlap_and_single_coupling_exit
    {N : Fin 4 → ℕ} [∀ ρ, NeZero (N ρ)] (hN37 : ∀ ρ : Fin 4, 37 ≤ N ρ)
    {e₁ e₂ : Link4D N} (hcp : 0 < commonPlaq e₁ e₂)
    {β : ℝ} (hβ0 : 0 ≤ β) :
    (36 ^ 2 * 37 ^ 2 ≤
      (Finset.univ.filter fun x₀ : Site4D N ↦
        e₁ ∈ dressedCubePatch4D 37 x₀ ∧ e₂ ∈ dressedCubePatch4D 37 x₀).card) ∧
    ∃ L_exit : ℕ, 6 ≤ L_exit ∧ 37 ≤ L_exit ∧
      ∀ (L : ℕ) [NeZero L], L_exit ≤ L →
        (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
          ∀ (x₀ : Site4D (boxHalf4D L)) (ω : Link4D (boxHalf4D L) → SU3Group)
            {g : (dressedCubePatch4D 37 x₀ → SU3Group) → ℝ} {Kg : ℝ},
            Measure.Obs g Kg → IsInteriorPatchGaugeInvariant 37 x₀ g →
            (1 : ℝ) * gibbsVar (probHaar SU3Group)
                (fun σ : dressedCubePatch4D 37 x₀ → SU3Group ↦
                  cutMidSlabBoltzmann4D (N := boxHalf4D L) L
                    (charPlaq SU3Group su3FundRep) β τ u (patchUpdate ω σ)) g ≤
              heatBathDirichlet (probHaar SU3Group)
                (fun σ : dressedCubePatch4D 37 x₀ → SU3Group ↦
                  cutMidSlabBoltzmann4D (N := boxHalf4D L) L
                    (charPlaq SU3Group su3FundRep) β τ u (patchUpdate ω σ)) g) →
        (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
          ∀ (x₀ : Site4D (boxFull4D L)) (ω : Link4D (boxFull4D L) → SU3Group)
            {g : (dressedCubePatch4D 37 x₀ → SU3Group) → ℝ} {Kg : ℝ},
            Measure.Obs g Kg → IsInteriorPatchGaugeInvariant 37 x₀ g →
            (1 : ℝ) * gibbsVar (probHaar SU3Group)
                (fun σ : dressedCubePatch4D 37 x₀ → SU3Group ↦
                  cutMidSlabBoltzmann4D (N := boxFull4D L) L
                    (charPlaq SU3Group su3FundRep) β τ u (patchUpdate ω σ)) g ≤
              heatBathDirichlet (probHaar SU3Group)
                (fun σ : dressedCubePatch4D 37 x₀ → SU3Group ↦
                  cutMidSlabBoltzmann4D (N := boxFull4D L) L
                    (charPlaq SU3Group su3FundRep) β τ u (patchUpdate ω σ)) g) →
        swapDefect4D SU3Group (charPlaq SU3Group su3FundRep) β L ≤ 1 / 80 := by
  have hov := (barePlaq_patch_overlap_card_ge (m := 37) (Nat.le_add_left 2 35) hN37 hcp).1
  refine ⟨hov, ?_⟩
  exact swapDefect4D_cold_of_bareCutMidSlab_patch_thirtySix_div_m
    (continuous_charPlaq SU3Group su3FundRep)
    (charPlaq_conj SU3Group su3FundRep)
    (fun g ↦ abs_charPlaq_le_dim SU3Group su3FundRep g)
    hβ0 (m := 37) (Nat.le_add_left 2 35) (Γ_m := 1) (by norm_num)

/-- Probe 3: exercises `BCKP4a` (`β = 0`, `m = 37` non-vacuity) and `BCKP4b` (`5832×` ratio and
    `SU2Group` pure-gauge interior single-link exclusion). -/
theorem probe_bckp4_patch37_nonvacuity_and_su2_su3_checks
    {N : Fin 4 → ℕ} [∀ ρ, NeZero (N ρ)] (hN37 : ∀ ρ : Fin 4, 37 ≤ N ρ)
    (L : ℕ) (τ u : ℝ) (x₀ : Site4D N) :
    ((4 * (2 : ℝ) * (4 * ((2 + 1 : ℕ) : ℝ) ^ 8)) / 36 = 5832) ∧
    ¬ ((36 : ℝ) / (36 : ℝ) < 1) ∧
    (∀ {f : (Link4D N → SU2Group) → ℝ} {Kf : ℝ},
      Measure.Obs f Kf → IsGaugeInvariantObs f →
      (1 / 37 : ℝ) * gibbsVar (probHaar SU2Group)
          (cutMidSlabBoltzmann4D (N := N) L (charPlaq SU2Group su2FundRep) 0 τ u) f ≤
        heatBathDirichlet (probHaar SU2Group)
          (cutMidSlabBoltzmann4D (N := N) L (charPlaq SU2Group su2FundRep) 0 τ u) f) ∧
    (∀ {m : ℕ} (hm : 2 ≤ m), (∀ ρ : Fin 4, m ≤ N ρ) →
      ¬ IsInteriorPatchGaugeInvariant m x₀
        (fun σ : dressedCubePatch4D m x₀ → SU2Group ↦
          charPlaq SU2Group su2FundRep
            (σ ⟨(interiorWitnessSite4D x₀, 0),
              (isInteriorPatchSite4D_witness hm x₀ 0).1⟩))) := by
  have h0 := beta_zero_bareCutMidSlab_poincare_and_patch37_nonvacuity hN37 L
    (continuous_charPlaq SU2Group su2FundRep)
    (charPlaq_conj SU2Group su2FundRep)
    (fun g ↦ abs_charPlaq_le_dim SU2Group su2FundRep g) τ u
  have hc := su2_su3_barePatch_knabe_and_pureGauge_contrast_checks
  exact ⟨hc.1, h0.2.2.2, h0.2.2.1, fun hm hmN ↦ hc.2.1 hm hmN x₀⟩

/-- Probe 4: unbent copies of `Forged1` (`BCKP3b`) and `Forged2` / `Forged4` (`BCKP2b`). -/
theorem probe_bckp5_unbent_bckp3b_and_knabe
    {N : Fin 4 → ℕ} [∀ ρ, NeZero (N ρ)] (hmN : ∀ ρ : Fin 4, 37 ≤ N ρ)
    (L : ℕ) (β τ u : ℝ) {Γ_m : ℝ}
    (hpatch_gi : ∀ (x₀ : Site4D N) (ω : Link4D N → SU2Group)
      {g : (dressedCubePatch4D 37 x₀ → SU2Group) → ℝ} {Kg : ℝ},
      Measure.Obs g Kg → IsInteriorPatchGaugeInvariant 37 x₀ g →
      Γ_m * gibbsVar (probHaar SU2Group)
          (fun σ : dressedCubePatch4D 37 x₀ → SU2Group ↦
            cutMidSlabBoltzmann4D (N := N) L
              (charPlaq SU2Group su2FundRep) β τ u (patchUpdate ω σ)) g ≤
        heatBathDirichlet (probHaar SU2Group)
          (fun σ : dressedCubePatch4D 37 x₀ → SU2Group ↦
            cutMidSlabBoltzmann4D (N := N) L
              (charPlaq SU2Group su2FundRep) β τ u (patchUpdate ω σ)) g)
    (hΓ_ge : 36 / ((37 : ℕ) : ℝ) ≤ Γ_m)
    {f : (Link4D N → SU2Group) → ℝ} {Kf : ℝ}
    (hf : Measure.Obs f Kf) (hf_gi : IsGaugeInvariantObs f)
    (hpatch_unb : ∀ B : ℝ, ∃ β' : ℝ, B ≤ β' ∧ 0 ≤ β' ∧
      ∃ (m : ℕ), 2 ≤ m ∧ ∃ Γ' : ℝ, 36 / (m : ℝ) < Γ' ∧
        ∀ L_min : ℕ, ∃ (L' : ℕ) (_ : NeZero L'), m ≤ L' ∧ L_min ≤ L' ∧
          (∀ τ' ∈ Set.Icc (0 : ℝ) 1, ∀ u' ∈ Set.Icc (0 : ℝ) 1,
            ∀ (x₀ : Site4D (boxHalf4D L')) (ω : Link4D (boxHalf4D L') → SU3Group)
              {g : (dressedCubePatch4D m x₀ → SU3Group) → ℝ} {Kg : ℝ},
              Measure.Obs g Kg → IsInteriorPatchGaugeInvariant m x₀ g →
              Γ' * gibbsVar (probHaar SU3Group)
                  (fun σ : dressedCubePatch4D m x₀ → SU3Group ↦
                    cutMidSlabBoltzmann4D (N := boxHalf4D L') L'
                      (charPlaq SU3Group su3FundRep) β' τ' u' (patchUpdate ω σ)) g ≤
                heatBathDirichlet (probHaar SU3Group)
                  (fun σ : dressedCubePatch4D m x₀ → SU3Group ↦
                    cutMidSlabBoltzmann4D (N := boxHalf4D L') L'
                      (charPlaq SU3Group su3FundRep) β' τ' u' (patchUpdate ω σ)) g) ∧
          (∀ τ' ∈ Set.Icc (0 : ℝ) 1, ∀ u' ∈ Set.Icc (0 : ℝ) 1,
            ∀ (x₀ : Site4D (boxFull4D L')) (ω : Link4D (boxFull4D L') → SU3Group)
              {g : (dressedCubePatch4D m x₀ → SU3Group) → ℝ} {Kg : ℝ},
              Measure.Obs g Kg → IsInteriorPatchGaugeInvariant m x₀ g →
              Γ' * gibbsVar (probHaar SU3Group)
                  (fun σ : dressedCubePatch4D m x₀ → SU3Group ↦
                    cutMidSlabBoltzmann4D (N := boxFull4D L') L'
                      (charPlaq SU3Group su3FundRep) β' τ' u' (patchUpdate ω σ)) g ≤
                heatBathDirichlet (probHaar SU3Group)
                  (fun σ : dressedCubePatch4D m x₀ → SU3Group ↦
                    cutMidSlabBoltzmann4D (N := boxFull4D L') L'
                      (charPlaq SU3Group su3FundRep) β' τ' u' (patchUpdate ω σ)) g)) :
    ((Γ_m - 36 / ((37 : ℕ) : ℝ)) *
      gibbsVar (probHaar SU2Group)
        (cutMidSlabBoltzmann4D (N := N) L (charPlaq SU2Group su2FundRep) β τ u) f ≤
      heatBathDirichlet (probHaar SU2Group)
        (cutMidSlabBoltzmann4D (N := N) L (charPlaq SU2Group su2FundRep) β τ u) f) ∧
    UnboundedCold (swapDefect4D SU3Group (charPlaq SU3Group su3FundRep)) :=
  ⟨(knabe_gaugeInv_bareCutMidSlab_poincare_thirtySix_div_m
      (Nat.le_add_left 2 35) hmN
      (continuous_charPlaq SU2Group su2FundRep)
      (charPlaq_conj SU2Group su2FundRep)
      (fun g ↦ abs_charPlaq_le_dim SU2Group su2FundRep g)
      β τ u hpatch_gi hΓ_ge hf hf_gi).2,
    unboundedCold_of_bareCutMidSlab_patch_thirtySix_div_m
      (continuous_charPlaq SU3Group su3FundRep)
      (charPlaq_conj SU3Group su3FundRep)
      (fun g ↦ abs_charPlaq_le_dim SU3Group su3FundRep g)
      hpatch_unb⟩

end Aperanton.BareCutMidPatchKnabeAndCompactSlopeUNB4D.Probe
