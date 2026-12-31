/-
Probe of the module StaticFarOutsideMixingAndPropBColdBox4D (the dressed-blocked page,
section 66). Written 2026-11-30.
Its rows are exercised on SU(2) and on SU(3); no row proves a mixing bound.
-/
import Aperanton.StaticFarOutsideMixingAndPropBColdBox4D

/-!
# Positive probe for `Aperanton.StaticFarOutsideMixingAndPropBColdBox4D` (`SFMB1`–`SFMB4`)

Exercises the four staked rows (`UNB §66`) on `SU2Group` and on `SUNGroup 3`. The known answers
that can fail: the two values `1 / 3` and `2 / 3` of the two-point example, and the bar
`1 / (3840 * β * L ^ 3)` that gives exactly `1 / 80`.
-/

set_option autoImplicit false

namespace Aperanton.StaticFarOutsideMixingAndPropBColdBox4DProbe

open MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.KnabeHeatBathBlockAndInnerZoneCrossover4D
open Aperanton.StaticFarOutsideMixingAndPropBColdBox4D
open Aperanton.UnboundedCold (UnboundedCold)

/-- `SFMB1`: the count of cut plaquettes of the half box. -/
theorem probe_sfmb1_card (L : ℕ) [NeZero L] :
    (cutPlaquettes4D (boxHalf4D L) L).card ≤ 24 * L ^ 3 :=
  card_cutPlaquettes4D_half_le_24_L3 L

/-- `SFMB1` on `SU(2)`: the bar `1 / (3840 * β * L ^ 3)` on the differences of means gives the
    cold box. -/
theorem probe_sfmb1_su2_coldBox
    {L : ℕ} (hL : 2 ≤ L) {s : SU2Group → ℝ} (hs : Continuous s) (hb : ∀ g, |s g| ≤ 1)
    {β : ℝ} (hβ : 0 < β)
    (hdiff : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      letI : NeZero L := ⟨by omega⟩
      ∀ p ∈ cutPlaquettes4D (boxHalf4D L) L,
        cutPlaqMeanDiff4D SU2Group L s β τ p ≤ 1 / (3840 * β * (L : ℝ) ^ 3)) :
    swapDefect4D SU2Group s β L ≤ 1 / 80 :=
  swapDefect4D_coldBox_of_cutDiff_bar hL hs hb hβ hdiff

/-- `SFMB1` on `SU(3)`: the bound `48 * β * L ^ 3 * η`. -/
theorem probe_sfmb1_su3_bound
    {L : ℕ} (hL : 2 ≤ L) {s : SUNGroup 3 → ℝ} (hs : Continuous s) {b : ℝ}
    (hb : ∀ g, |s g| ≤ b) {β η : ℝ} (hβ : 0 ≤ β) (hη : 0 ≤ η)
    (hdiff : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      letI : NeZero L := ⟨by omega⟩
      ∀ p ∈ cutPlaquettes4D (boxHalf4D L) L,
        cutPlaqMeanDiff4D (SUNGroup 3) L s β τ p ≤ η) :
    swapDefect4D (SUNGroup 3) s β L ≤ 48 * β * (L : ℝ) ^ 3 * η :=
  swapDefect4D_le_48_beta_L3_of_cutDiff hL hs hb hβ hη hdiff

/-- `SFMB2` on `SU(2)`: the tower identity of the conditional expectation over a link region. -/
theorem probe_sfmb2_tower_su2 {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (L : ℕ) {s : SU2Group → ℝ} (hs : Continuous s) {b : ℝ} (hb : ∀ g, |s g| ≤ b)
    (β τ : ℝ) (R : Finset (Link4D N))
    {f : (Link4D N → SU2Group) → ℝ} {Kf : ℝ} (hf : Measure.Obs f Kf) :
    Measure.gibbs (probHaar SU2Group) (cutOpenedBoltzmann4D (N := N) L s β τ)
        (condExpSub (probHaar SU2Group) (cutOpenedBoltzmann4D (N := N) L s β τ) R f) =
      Measure.gibbs (probHaar SU2Group) (cutOpenedBoltzmann4D (N := N) L s β τ) f :=
  (cutOpenedBoltzmann4D_markov_collar_and_tower L hs hb β τ R).2.2 hf

/-- `SFMB3`, the general inequality with a good set in each of two probability spaces, at
    `b = 1` and the interval `[0, 1 / 2]`. -/
theorem probe_sfmb3_typical_abstract
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ₁ : Measure Ω₁) [IsProbabilityMeasure μ₁] (μ₂ : Measure Ω₂) [IsProbabilityMeasure μ₂]
    {G₁ : Set Ω₁} {G₂ : Set Ω₂} (hG₁ : MeasurableSet G₁) (hG₂ : MeasurableSet G₂)
    {e₁ : Ω₁ → ℝ} {e₂ : Ω₂ → ℝ} (he₁_m : Measurable e₁) (he₂_m : Measurable e₂)
    (he₁_all : ∀ x, |e₁ x| ≤ 1) (he₂_all : ∀ y, |e₂ y| ≤ 1)
    (he₁_good : ∀ x ∈ G₁, 0 ≤ e₁ x ∧ e₁ x ≤ 1 / 2)
    (he₂_good : ∀ y ∈ G₂, 0 ≤ e₂ y ∧ e₂ y ≤ 1 / 2) :
    |(∫ x, e₁ x ∂μ₁) - (∫ y, e₂ y ∂μ₂)| ≤
      (1 / 2 - 0) + 2 * 1 * (μ₁.real G₁ᶜ + μ₂.real G₂ᶜ) :=
  typicalOutside_static_osc_expect_diff_le μ₁ μ₂ hG₁ hG₂ zero_le_one (by norm_num) (by norm_num)
    (by norm_num) he₁_m he₂_m he₁_all he₂_all he₁_good he₂_good

/-- `SFMB3` on `SU(2)`: the oscillation of the two conditional expectations bounds the defect,
    and the bar gives the cold box. -/
theorem probe_sfmb3_propB_su2
    {L : ℕ} (hL : 2 ≤ L) {s : SU2Group → ℝ} (hs : Continuous s) (hb : ∀ g, |s g| ≤ 1)
    {β Ω : ℝ} (hβ : 0 < β) (hΩ_nn : 0 ≤ Ω)
    (hΩ_bar : Ω ≤ 1 / (3840 * β * (L : ℝ) ^ 3))
    (hosc : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      letI : NeZero L := ⟨by omega⟩
      ∀ p ∈ cutPlaquettes4D (boxHalf4D L) L,
        ∃ (R_half : Finset (Link4D (boxHalf4D L))) (R_full : Finset (Link4D (boxFull4D L)))
          (m_lo m_hi : ℝ), m_hi - m_lo ≤ Ω ∧
          (∀ U : Link4D (boxHalf4D L) → SU2Group,
            m_lo ≤ condExpSub (probHaar SU2Group)
              (cutOpenedBoltzmann4D (N := boxHalf4D L) L s β τ)
              R_half (fun U' ↦ s (plaquetteHolonomy4D U' p)) U ∧
            condExpSub (probHaar SU2Group)
              (cutOpenedBoltzmann4D (N := boxHalf4D L) L s β τ)
              R_half (fun U' ↦ s (plaquetteHolonomy4D U' p)) U ≤ m_hi) ∧
          (∀ V : Link4D (boxFull4D L) → SU2Group,
            m_lo ≤ condExpSub (probHaar SU2Group)
              (cutOpenedBoltzmann4D (N := boxFull4D L) L s β τ)
              R_full (fun V' ↦ s (plaquetteHolonomy4D V' (embedSite0 L p.1, p.2))) V ∧
            condExpSub (probHaar SU2Group)
              (cutOpenedBoltzmann4D (N := boxFull4D L) L s β τ)
              R_full (fun V' ↦ s (plaquetteHolonomy4D V' (embedSite0 L p.1, p.2))) V ≤ m_hi)) :
    swapDefect4D SU2Group s β L ≤ 48 * β * (L : ℝ) ^ 3 * Ω ∧
    swapDefect4D SU2Group s β L ≤ 1 / 80 := by
  have h := propB_swapDefect4D_le_of_farOutside_osc hL hs hb hβ hΩ_nn hosc
  exact ⟨h.1, h.2 hΩ_bar⟩

/-- `SFMB4` on `SU(3)`: an exponential bound on the defect at every large coupling gives
    `UnboundedCold`. -/
theorem probe_sfmb4_massive_unboundedCold_su3 (s : SUNGroup 3 → ℝ) {β₀ : ℝ} (hβ₀ : 0 < β₀)
    (hexp : ∀ β ≥ β₀, ∃ C m : ℝ, 0 < C ∧ 0 < m ∧
      ∀ L : ℕ, 2 ≤ L →
        swapDefect4D (SUNGroup 3) s β L ≤ 48 * β * (L : ℝ) ^ 3 * (C * Real.exp (-m * L))) :
    UnboundedCold (swapDefect4D (SUNGroup 3) s) :=
  (marginal_bar_maxwell_obstruction_vs_massive_unboundedCold s).2 hβ₀ hexp

/-- `SFMB4`, the known answers of the two-point example: `1 / 3` and `2 / 3`. -/
theorem probe_sfmb4_foil_values :
    (∑ x : Bool, (1 : ℝ) * (if x then 1 else 2) * (if x then 1 else 0)) /
        (∑ x : Bool, (1 : ℝ) * (if x then 1 else 2)) = 1 / 3 ∧
    (∑ x : Bool, (1 : ℝ) * (if x then 2 else 1) * (if x then 1 else 0)) /
        (∑ x : Bool, (1 : ℝ) * (if x then 2 else 1)) = 2 / 3 :=
  ⟨nonlocalDet_breaks_dlr_localCollar_foil.2.1, nonlocalDet_breaks_dlr_localCollar_foil.2.2.1⟩

/-- `SFMB4` on `SU(2)`: exponentially small oscillation on the good sets and exponentially
    small probability of the bad sets give the cold box for all large `L` at one coupling. -/
theorem probe_sfmb4_peierls_weld_su2
    {s : SU2Group → ℝ} (hs : Continuous s) (hb : ∀ g, |s g| ≤ 1)
    {β C_g C_p m κ : ℝ} (hβ : 0 < β) (hCg : 0 < C_g) (hCp : 0 < C_p) (hm : 0 < m) (hκ : 0 < κ)
    (htyp_L : ∀ (L : ℕ) (hL2 : 2 ≤ L), ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      letI : NeZero L := ⟨by omega⟩
      ∀ p ∈ cutPlaquettes4D (boxHalf4D L) L,
        ∃ (R_half : Finset (Link4D (boxHalf4D L))) (R_full : Finset (Link4D (boxFull4D L)))
          (G_half : Set (Link4D (boxHalf4D L) → SU2Group))
          (G_full : Set (Link4D (boxFull4D L) → SU2Group))
          (a_lo a_hi : ℝ),
          MeasurableSet G_half ∧ MeasurableSet G_full ∧
          -1 ≤ a_lo ∧ a_hi ≤ 1 ∧ a_lo ≤ a_hi ∧ a_hi - a_lo ≤ C_g * Real.exp (-m * (L : ℝ)) ∧
          (∀ U ∈ G_half,
            a_lo ≤ condExpSub (probHaar SU2Group)
              (cutOpenedBoltzmann4D (N := boxHalf4D L) L s β τ)
              R_half (fun U' ↦ s (plaquetteHolonomy4D U' p)) U ∧
            condExpSub (probHaar SU2Group)
              (cutOpenedBoltzmann4D (N := boxHalf4D L) L s β τ)
              R_half (fun U' ↦ s (plaquetteHolonomy4D U' p)) U ≤ a_hi) ∧
          (∀ V ∈ G_full,
            a_lo ≤ condExpSub (probHaar SU2Group)
              (cutOpenedBoltzmann4D (N := boxFull4D L) L s β τ)
              R_full (fun V' ↦ s (plaquetteHolonomy4D V' (embedSite0 L p.1, p.2))) V ∧
            condExpSub (probHaar SU2Group)
              (cutOpenedBoltzmann4D (N := boxFull4D L) L s β τ)
              R_full (fun V' ↦ s (plaquetteHolonomy4D V' (embedSite0 L p.1, p.2))) V ≤ a_hi) ∧
          Measure.gibbs (probHaar SU2Group) (cutOpenedBoltzmann4D (N := boxHalf4D L) L s β τ)
            (Set.indicator G_halfᶜ (fun _ ↦ (1 : ℝ))) ≤ C_p * Real.exp (-κ * (L : ℝ)) ∧
          Measure.gibbs (probHaar SU2Group) (cutOpenedBoltzmann4D (N := boxFull4D L) L s β τ)
            (Set.indicator G_fullᶜ (fun _ ↦ (1 : ℝ))) ≤ C_p * Real.exp (-κ * (L : ℝ))) :
    ∃ L₀ : ℕ, 2 ≤ L₀ ∧ ∀ L ≥ L₀, swapDefect4D SU2Group s β L ≤ 1 / 80 :=
  propBPrime_peierls_badOutside_weld hs hb hβ hCg hCp hm hκ htyp_L

end Aperanton.StaticFarOutsideMixingAndPropBColdBox4DProbe
