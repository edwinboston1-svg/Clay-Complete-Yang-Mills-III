/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.OptimalFourDimSymBoxContraction4D
import Aperanton.NonlinearL3KLineLinkHaarBlockStep4D
import Aperanton.ReflectionPlaneGaussianDominationAndBianchi4D
import Aperanton.NeutralColdFluxEquivUnboundedColdAndWindowForwardStep4D
import Aperanton.CentreFluxSlab4D

/-!
# The bar `1/45` in the sector form at `SU(2)`, and the large-field bound of the block step
  with no hypothesis on the measure
  (`Aperanton.SectorBarOneFortyFifthAndBlockStepLargeFieldTail4D`, `S1`–`S5`)

Two consumers of modules landed on 2026-12-01, staked on the page
`DOCS/III-UNB-AND-SPANNING-CUT-SET-LAYER2A-JOIN-GROUNDED-WELD-4D-PREREGISTRATION.md`, section 23
(`c7b9afcc2f`), before their first compile. Every row is a composition of theorems of the
library; no new mechanism is in this file.

## What this file proves

* **`S1` (`su2_swapDefect4D_le_neutral_add_two_log_fluxHalf`):** for `β ≥ 0` and every side `L`,
  the swap defect of `SU(2)` is at most the neutral defect plus `2 log (1 + flux sum of the half
  box)` (the library's split `Asu2_eq_neutral_add_flux`, with the non-negative flux sum of the
  full box dropped).
* **`S2` (`su2_cold_sixteen_of_neutralFlux_le_one_fortyfifth`):** for `β ≥ 0`, if
  `su2NeutralDefect β L + 2 log (1 + su2FluxHalf β L) ≤ 1/45` then the side `16 L` is cold at `β`
  (`OptimalFourDimSymBoxContraction4D.swapDefect4D_sixteen_le_cold_of_le_one_fortyfifth`).
* **`S3` (`su2_unboundedCold_of_neutralFlux_le_one_fortyfifth`):** if above every bound there
  are `β ≥ B`, `β ≥ 0` and a side `L` with that sum at most `1/45`, then
  `UnboundedCold (swapDefect4D SU2Group (charPlaq SU2Group su2FundRep))` and
  `NeutralColdFluxPointHyp SU2Group su2FundRep su2SignTwists` hold. The library's one-side form
  asks `1/160` and `1/325` (together `0.0124…`); this asks `1/45 = 0.0222…`.
* **`S4` (`su2_klineLargeField_coarseAverage_le_exp50`):** on a lattice `N` with every side even
  and at least `4`, for every coarse lattice `M`, every `β > 0`, `0 ≤ θ ≤ β`, every `a` and `ε`:
  the coarse average of the large-field part of the blocked weight is at most
  `|Plaquette4D N| · exp 50 · exp (−θ ε)` times the partition function. The hypothesis `hmom` of
  `NonlinearL3KLineLinkHaarBlockStep4D` is met by
  `ReflectionPlaneGaussianDominationAndBianchi4D.su2_exp_plaquette_deficit_le_exp50_4D`.
* **`S5` (`su2_wilsonProb4D_someLargePlaquette_le_exp50`):** under the same conditions, the
  probability under Wilson's measure that some plaquette has `2 − Re Tr U_p > ε` is at most
  `|Plaquette4D N| · exp 50 · exp (−θ ε)`.

## What this file does not prove

* No cold box at any coupling. `S2` and `S3` take a bound on the neutral defect and on the flux
  sum as their hypothesis; no statement of this file bounds either at any coupling.
* `UnboundedCold` (`(UNB)`) is not proved: `S3` widens the bar of its one-side sector form.
  `hoffB` is not touched.
* `S4` and `S5` carry the number of plaquettes as a factor (a union bound over plaquettes): they
  say nothing at `ε` of the order `log (volume) / β` or below. They are bounds on single
  plaquettes; the same bounds hold for the circle group.
* The four-dimensional continuum Yang–Mills mass gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.SectorBarOneFortyFifthAndBlockStepLargeFieldTail4D

open MeasureTheory
open Aperanton Aperanton.ClayYangMillsDefs
open Aperanton.LatticeGaugeModel4D
open Aperanton.CentreFluxSwapSplit4D Aperanton.CentreFluxSectorTrace4D
open Aperanton.CentreFluxSlab4D Aperanton.CentreFluxSU2Sectors4D
open Aperanton.ColdBoxCompanionSpecs4D
open Aperanton.UnboundedCold (UnboundedCold)
open Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D
open Aperanton.NeutralColdFluxEquivUnboundedColdAndWindowForwardStep4D
open Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.OptimalFourDimSymBoxContraction4D
open Aperanton.NonlinearL3KLineLinkHaarBlockStep4D
open Aperanton.ReflectionPlaneGaussianDominationAndBianchi4D

noncomputable section

/-! ## Section 1 (`S1`–`S3`): the bar `1/45` in the sector form at `SU(2)` -/

/-- The flux sum of the full box of `SU(2)` is not negative. -/
private lemma su2FluxFull_nonneg_sbt {β : ℝ} (hβ : 0 ≤ β) (L : ℕ) [NeZero L] :
    0 ≤ su2FluxFull β L := by
  unfold su2FluxFull
  have : NeZero (2 * L) := ⟨mul_ne_zero two_ne_zero (NeZero.ne L)⟩
  have : ∀ a : Fin 3, NeZero ((fun _ : Fin 3 ↦ 2 * L) a) :=
    fun _ ↦ ⟨mul_ne_zero two_ne_zero (NeZero.ne L)⟩
  have heq : fluxSum SU2Group (charPlaq SU2Group su2FundRep) β (boxFull4D L) su2Twist =
      fluxSum SU2Group (charPlaq SU2Group su2FundRep) β
        (cons4 (2 * L) (fun _ ↦ 2 * L)) su2Twist := by
    unfold fluxSum
    refine Finset.sum_congr rfl fun ψ _ ↦ ?_
    rw [sector_congr_sides SU2Group (boxFull4D_eq_cons4 L) (charPlaq SU2Group su2FundRep) β
          su2Twist ψ,
        sector_congr_sides SU2Group (boxFull4D_eq_cons4 L) (charPlaq SU2Group su2FundRep) β
          su2Twist 0]
  rw [heq]
  exact fluxSum_nonneg_of_sign SU2Group su2FundRep hβ (2 * L) (fun _ ↦ 2 * L)
    (fun a b ↦ su2Twist_mem_center a _) su2Twist_ρ su2Eta_pm su2Eta_add

/-- **`S1` (`su2_swapDefect4D_le_neutral_add_two_log_fluxHalf`).** For `β ≥ 0` and every side
    `L`, the swap defect of `SU(2)` is at most the neutral defect plus
    `2 log (1 + su2FluxHalf β L)`. -/
theorem su2_swapDefect4D_le_neutral_add_two_log_fluxHalf {β : ℝ} (hβ : 0 ≤ β)
    (L : ℕ) [NeZero L] :
    swapDefect4D SU2Group (charPlaq SU2Group su2FundRep) β L ≤
      su2NeutralDefect β L + 2 * Real.log (1 + su2FluxHalf β L) := by
  have hfull := su2FluxFull_nonneg_sbt hβ L
  have hbr_le : su2FluxBracket β L ≤ 2 * Real.log (1 + su2FluxHalf β L) := by
    unfold su2FluxBracket
    linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 1 + su2FluxFull β L)]
  have hsplit := Asu2_eq_neutral_add_flux hβ L
  rw [wilsonPlaq_eq_charPlaq] at hsplit
  linarith

/-- **`S2` (`su2_cold_sixteen_of_neutralFlux_le_one_fortyfifth`).** For `β ≥ 0`: where the
    neutral defect plus `2 log (1 + flux sum of the half box)` is at most `1/45` at the side
    `L`, the side `16 L` is cold at `β`. The bound on the sum stays a hypothesis. -/
theorem su2_cold_sixteen_of_neutralFlux_le_one_fortyfifth {β : ℝ} (hβ : 0 ≤ β)
    (L : ℕ) [NeZero L]
    (h : su2NeutralDefect β L + 2 * Real.log (1 + su2FluxHalf β L) ≤ 1 / 45) :
    swapDefect4D SU2Group (charPlaq SU2Group su2FundRep) β (16 * L) ≤ 1 / 80 :=
  swapDefect4D_sixteen_le_cold_of_le_one_fortyfifth SU2Group su2FundRep β L
    ((su2_swapDefect4D_le_neutral_add_two_log_fluxHalf hβ L).trans h)

/-- **`S3` (`su2_unboundedCold_of_neutralFlux_le_one_fortyfifth`), THE SECTOR FORM AT THE BAR
    `1/45`.** If above every bound there are a coupling `β ≥ B`, `β ≥ 0`, and a side `L` at which
    the neutral defect plus `2 log (1 + flux sum of the half box)` is at most `1/45`, then
    `(UNB)` and the library's one-side flux hypothesis hold at `SU(2)`. The hypothesis is not
    proved here. -/
theorem su2_unboundedCold_of_neutralFlux_le_one_fortyfifth
    (hhot : ∀ B : ℝ, ∃ (β : ℝ) (L : ℕ) (hL : NeZero L),
      B ≤ β ∧ 0 ≤ β ∧
      (letI := hL
       su2NeutralDefect β L + 2 * Real.log (1 + su2FluxHalf β L) ≤ 1 / 45)) :
    NeutralColdFluxPointHyp SU2Group su2FundRep su2SignTwists ∧
    UnboundedCold (swapDefect4D SU2Group (charPlaq SU2Group su2FundRep)) := by
  have hU : UnboundedCold (swapDefect4D SU2Group (charPlaq SU2Group su2FundRep)) := by
    intro B
    obtain ⟨β, L, hL, hBβ, hβ0, hbar⟩ := hhot B
    let _ : NeZero L := hL
    exact ⟨β, hBβ, 16 * L, Nat.mul_pos (by norm_num) (NeZero.pos L),
      su2_cold_sixteen_of_neutralFlux_le_one_fortyfifth hβ0 L hbar⟩
  have hseq := neutralColdFluxSeqHyp_of_unboundedCold SU2Group
    su2IsCompactConnectedSimpleLieGroup.carrier su2SignTwists
    (by rwa [wilsonPlaq_eq_charPlaq])
  exact ⟨neutralColdFluxPointHyp_of_seqHyp SU2Group su2FundRep su2SignTwists hseq, hU⟩

/-! ## Section 2 (`S4`, `S5`): the large-field bound of the block step at `SU(2)` -/

/-- The one-plaquette exponential moment bound of `SU(2)` in the form the block step asks: on a
    lattice with every side even and at least `4`, for every `β > 0` and `0 ≤ θ ≤ β`. -/
private lemma su2_plaquette_expMoment_le_exp50_sbt
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (hN : ∀ μ : Fin 4, ∃ m : ℕ, N μ = 2 * m ∧ 2 ≤ m)
    {β θ : ℝ} (hβ : 0 < β) (hθ0 : 0 ≤ θ) (hθβ : θ ≤ β) (p : Plaquette4D N) :
    ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N
        (fun U ↦ Real.exp (θ * (((2 : ℕ) : ℝ) -
          charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p)))) ≤ Real.exp 50 := by
  have h3 : ∀ a b : Fin 4, ∃ ρ : Fin 4, ρ ≠ a ∧ ρ ≠ b := by decide
  obtain ⟨m₁, hN1, hm1⟩ := hN p.2.1.1
  obtain ⟨m₂, hN2, hm2⟩ := hN p.2.1.2
  obtain ⟨ρ, hρ1, hρ2⟩ := h3 p.2.1.1 p.2.1.2
  obtain ⟨m₃, hN3, hm3⟩ := hN ρ
  have hNρ : 2 ≤ N ρ := by omega
  simp only [Nat.cast_ofNat]
  exact su2_exp_plaquette_deficit_le_exp50_4D p hN1 hm1 hN2 hm2 ρ hρ1 hρ2 hNρ hβ hθ0 hθβ

/-- **`S4` (`su2_klineLargeField_coarseAverage_le_exp50`).** At `SU(2)`, on a lattice `N` with
    every side even and at least `4`, for every coarse lattice `M`, every `β > 0`, `0 ≤ θ ≤ β`,
    every sharpness `a` and every `ε`: the coarse average of the large-field part of the blocked
    weight, divided by the partition function, is at most
    `|Plaquette4D N| · exp 50 · exp (−θ ε)`. No hypothesis on the measure. -/
theorem su2_klineLargeField_coarseAverage_le_exp50
    {N M : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] [∀ μ, NeZero (M μ)]
    (hN : ∀ μ : Fin 4, ∃ m : ℕ, N μ = 2 * m ∧ 2 ≤ m)
    {β θ : ℝ} (hβ : 0 < β) (hθ0 : 0 ≤ θ) (hθβ : θ ≤ β) (a ε : ℝ) :
    (∫ V' : Link4D M → SU2Group,
        klineLargeFieldEffBoltzmann4D SU2Group su2FundRep (N := N) β a ε V'
          ∂(linkHaar4D SU2Group M)) /
        wilsonPartition4D SU2Group (charPlaq SU2Group su2FundRep) β N ≤
      (Fintype.card (Plaquette4D N) : ℝ) * Real.exp 50 * Real.exp (-(θ * ε)) :=
  (klineSmallLargeSplit_and_couplingFree_tailBound_linkHaar4D SU2Group su2FundRep
    (N := N) (M := M) β a ε hθ0
    (fun p ↦ su2_plaquette_expMoment_le_exp50_sbt hN hβ hθ0 hθβ p)
    (fun _ ↦ 1)).2.2.2.2.2.2

/-- **`S5` (`su2_wilsonProb4D_someLargePlaquette_le_exp50`).** Under the conditions of `S4`:
    the probability under Wilson's measure of `SU(2)` that some plaquette has
    `2 − Re Tr U_p > ε` (the complement of the small-field event) is at most
    `|Plaquette4D N| · exp 50 · exp (−θ ε)`. -/
theorem su2_wilsonProb4D_someLargePlaquette_le_exp50
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (hN : ∀ μ : Fin 4, ∃ m : ℕ, N μ = 2 * m ∧ 2 ≤ m)
    {β θ : ℝ} (hβ : 0 < β) (hθ0 : 0 ≤ θ) (hθβ : θ ≤ β) (ε : ℝ) :
    wilsonProb4D SU2Group (charPlaq SU2Group su2FundRep) β N
        (klineSmallFieldEvent4D SU2Group su2FundRep (N := N) ε)ᶜ ≤
      (Fintype.card (Plaquette4D N) : ℝ) * Real.exp 50 * Real.exp (-(θ * ε)) := by
  have h := klineSmallLargeSplit_and_couplingFree_tailBound_linkHaar4D SU2Group su2FundRep
    (N := N) (M := N) β 0 ε hθ0
    (fun p ↦ su2_plaquette_expMoment_le_exp50_sbt hN hβ hθ0 hθβ p)
    (fun _ ↦ 1)
  have hmeas := h.2.1
  have havg := h.2.2.2.2.2.1
  have htail := h.2.2.2.2.2.2
  rw [havg] at htail
  unfold wilsonProb4D
  rw [MeasureTheory.integral_indicator hmeas.compl]
  exact htail

end

end Aperanton.SectorBarOneFortyFifthAndBlockStepLargeFieldTail4D
