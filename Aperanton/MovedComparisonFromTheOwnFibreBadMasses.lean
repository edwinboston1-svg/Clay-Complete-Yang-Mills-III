/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MovedMinorizationOfGibbsMeansUnderMeasurePreservingMoves

/-!
# The moved comparison from the bad masses read on each fibre
(`Aperanton.MovedComparisonFromTheOwnFibreBadMasses`, `OFM1` to `OFM4`)

Root 1126 compares two Gibbs means in moved variables on a good event and asks the masses of the
complement of that event under the two MOVED weights. Part (c) of the rung tool (root 1006,
`oneRung_connectedBadPocket_le`) gives a mass of another kind: the mass, under the fibre of ONE
coarse field, of the event that is bad for THAT coarse field, as a conditional mean of an
indicator. Here the two are joined: if the move carries the bad event of the first weight onto
the bad event of the second (`e₁ ω ∈ B₁ ↔ e₂ ω ∈ B₂`), the good event is the preimage of the
complement of `B₁`, and both masses of root 1126 are the masses read on each fibre.

## What it proves

1. **`OFM1` (`setIntegral_comp_preimage`).** The mass of a set under a weight read through a
   measure-preserving equivalence.
2. **`OFM2` (`setIntegral_le_of_gibbs_indicator_le`).** A Gibbs mean of an indicator at most `η`
   is the mass form `∫ over B of W ≤ η ∫ W`.
3. **`OFM3` (`moved_bad_masses_of_own_fibre_masses`).** The two bad masses of the moved
   comparison from the masses read on each fibre, under the carry.
4. **`OFM4` (`abs_gibbs_sub_gibbs_moved_le_of_own_fibre_masses`).** The moved comparison
   `|E₁ g - E₂ (g ∘ e₁ ∘ e₂⁻¹)| ≤ (1 - (1 - η₁) exp (- 2 Ω) (1 - η₂)) (b - a)` with `η₁`, `η₂` the
   Gibbs means of the indicators of `B₁`, `B₂` on their own fibres.

## Its strength

No hypothesis beyond the ones named. THE CARRY IS A HYPOTHESIS. For a move that is a gauge change
of the pair (coarse field, fine field) it holds by covariance of the bad event. For the move of
one coarse link it is not exact at the cells next to that link: there part (c) is asked with room
in its two thresholds, which its statement on file does not expose. The oscillation `Ω` of the two
exponents on the good event is the other hypothesis; it is not derived here. The count read from
root 961 stays seven.
-/

set_option autoImplicit false

namespace Aperanton.Measure

open MeasureTheory Finset
open scoped BigOperators

noncomputable section

variable {S : Type*} [Fintype S] {G : Type*} [MeasurableSpace G]
  {μ : MeasureTheory.Measure G} [IsProbabilityMeasure μ] [Nonempty G]

omit [IsProbabilityMeasure μ] [Nonempty G] in
/-- **`OFM1` (`setIntegral_comp_preimage`).** The mass of a set under a weight, read through a
    measure-preserving equivalence of the configuration space. -/
theorem setIntegral_comp_preimage (e : (S → G) ≃ᵐ (S → G))
    (he : MeasurePreserving e (conf μ) (conf μ)) (W : (S → G) → ℝ) (B : Set (S → G)) :
    ∫ ω in e ⁻¹' B, W (e ω) ∂(conf μ) = ∫ ω in B, W ω ∂(conf μ) :=
  he.setIntegral_preimage_emb e.measurableEmbedding W B

/-- **`OFM2` (`setIntegral_le_of_gibbs_indicator_le`).** From a Gibbs mean of an indicator to the
    mass form. -/
theorem setIntegral_le_of_gibbs_indicator_le {W : (S → G) → ℝ} {m M : ℝ} (hW : Weight W m M)
    {B : Set (S → G)} (hB : MeasurableSet B) {η : ℝ}
    (h : gibbs μ W (B.indicator fun _ ↦ (1 : ℝ)) ≤ η) :
    ∫ ω in B, W ω ∂(conf μ) ≤ η * ∫ ω, W ω ∂(conf μ) := by
  classical
  have hpos : 0 < ∫ ω, W ω ∂(conf μ) := integral_W_pos hW
  have e : ∫ ω, W ω * B.indicator (fun _ ↦ (1 : ℝ)) ω ∂(conf μ) =
      ∫ ω in B, W ω ∂(conf μ) := by
    rw [← integral_indicator hB]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    by_cases hω : ω ∈ B
    · simp [Set.indicator, hω]
    · simp [Set.indicator, hω]
  unfold gibbs at h
  rw [e, div_le_iff₀ hpos] at h
  exact h

omit [IsProbabilityMeasure μ] [Nonempty G] in
/-- **`OFM3` (`moved_bad_masses_of_own_fibre_masses`).** The two bad masses of the moved
    comparison from the masses read on each fibre, when the move carries the bad event of the
    first weight onto the bad event of the second. -/
theorem moved_bad_masses_of_own_fibre_masses {W₁ W₂ : (S → G) → ℝ}
    (e₁ e₂ : (S → G) ≃ᵐ (S → G))
    (he₁ : MeasurePreserving e₁ (conf μ) (conf μ))
    (he₂ : MeasurePreserving e₂ (conf μ) (conf μ))
    {B₁ B₂ : Set (S → G)} {η₁ η₂ : ℝ}
    (hcarry : ∀ ω, e₁ ω ∈ B₁ ↔ e₂ ω ∈ B₂)
    (hown₁ : ∫ ω in B₁, W₁ ω ∂(conf μ) ≤ η₁ * ∫ ω, W₁ ω ∂(conf μ))
    (hown₂ : ∫ ω in B₂, W₂ ω ∂(conf μ) ≤ η₂ * ∫ ω, W₂ ω ∂(conf μ)) :
    (∫ ω in (e₁ ⁻¹' B₁ᶜ)ᶜ, W₁ (e₁ ω) ∂(conf μ) ≤ η₁ * ∫ ω, W₁ (e₁ ω) ∂(conf μ)) ∧
      (∫ ω in (e₁ ⁻¹' B₁ᶜ)ᶜ, W₂ (e₂ ω) ∂(conf μ) ≤ η₂ * ∫ ω, W₂ (e₂ ω) ∂(conf μ)) := by
  have hset₁ : (e₁ ⁻¹' B₁ᶜ)ᶜ = e₁ ⁻¹' B₁ := by
    rw [Set.preimage_compl, compl_compl]
  have hset₂ : (e₁ ⁻¹' B₁ᶜ)ᶜ = e₂ ⁻¹' B₂ := by
    rw [hset₁]
    ext ω
    exact hcarry ω
  constructor
  · rw [hset₁, setIntegral_comp_preimage e₁ he₁ W₁ B₁, he₁.integral_comp' W₁]
    exact hown₁
  · rw [hset₂, setIntegral_comp_preimage e₂ he₂ W₂ B₂, he₂.integral_comp' W₂]
    exact hown₂

/-- **`OFM4` (`abs_gibbs_sub_gibbs_moved_le_of_own_fibre_masses`).** The moved comparison of two
    Gibbs means with the bad masses read on each fibre. -/
theorem abs_gibbs_sub_gibbs_moved_le_of_own_fibre_masses {W₁ W₂ : (S → G) → ℝ}
    {m₁ M₁ m₂ M₂ : ℝ} (hW₁ : Weight W₁ m₁ M₁) (hW₂ : Weight W₂ m₂ M₂)
    (e₁ e₂ : (S → G) ≃ᵐ (S → G))
    (he₁ : MeasurePreserving e₁ (conf μ) (conf μ))
    (he₂ : MeasurePreserving e₂ (conf μ) (conf μ))
    {B₁ B₂ : Set (S → G)} (hB₁ : MeasurableSet B₁) (hB₂ : MeasurableSet B₂)
    (hcarry : ∀ ω, e₁ ω ∈ B₁ ↔ e₂ ω ∈ B₂)
    {c Ω η₁ η₂ : ℝ} (hc : 0 < c) (hΩ : 0 ≤ Ω)
    (hη₁0 : 0 ≤ η₁) (hη₁ : η₁ ≤ 1) (hη₂0 : 0 ≤ η₂)
    (hlo : ∀ ω, e₁ ω ∉ B₁ → c * Real.exp (-Ω) * W₂ (e₂ ω) ≤ W₁ (e₁ ω))
    (hhi : ∀ ω, e₁ ω ∉ B₁ → W₁ (e₁ ω) ≤ c * Real.exp Ω * W₂ (e₂ ω))
    (hown₁ : gibbs μ W₁ (B₁.indicator fun _ ↦ (1 : ℝ)) ≤ η₁)
    (hown₂ : gibbs μ W₂ (B₂.indicator fun _ ↦ (1 : ℝ)) ≤ η₂)
    {g : (S → G) → ℝ} {K : ℝ} (hg : Obs g K) {a b : ℝ} (hga : ∀ ω, a ≤ g ω)
    (hgb : ∀ ω, g ω ≤ b) :
    |gibbs μ W₁ g - gibbs μ W₂ (fun ω ↦ g (e₁ (e₂.symm ω)))| ≤
      (1 - (1 - η₁) * Real.exp (-(2 * Ω)) * (1 - η₂)) * (b - a) := by
  obtain ⟨h1, h2⟩ := moved_bad_masses_of_own_fibre_masses e₁ e₂ he₁ he₂ hcarry
    (setIntegral_le_of_gibbs_indicator_le hW₁ hB₁ hown₁)
    (setIntegral_le_of_gibbs_indicator_le hW₂ hB₂ hown₂)
  exact abs_gibbs_sub_gibbs_moved_le_on hW₁ hW₂ e₁ e₂ he₁ he₂ (e₁.measurable hB₁.compl) hc hΩ
    hη₁0 hη₁ hη₂0 (fun ω hω ↦ hlo ω hω) (fun ω hω ↦ hhi ω hω) h1 h2 hg hga hgb

end

end Aperanton.Measure
