import Aperanton.IteratedLadderMixedSecondDiffAndDobrushin4D

set_option autoImplicit false

open Aperanton
open Aperanton.IteratedLadderMixedSecondDiffAndDobrushin4D

/- FORGED CONTROL. A false claim that must be rejected: the interdependence matrix claimed to be
   `1 - ρ s t` in the place of `1 - 1 / ρ s t`. ARGUED: the constant weight `W = 1` obeys the
   mixed-ratio hypothesis with `ρ s t = 2` (`1 * 1 ≤ 2 * (1 * 1)`), its one-site conditionals do
   not move under a change of another site, so the total variation is `0`, and `0` is not at
   most `1 - 2 = -1`. The statement that holds is taken from the module's law first
   (`interdep_of_mixedRatio`: the matrix `1 - 1 / ρ s t`); the false claim is then compared
   with it. -/
example {S : Type*} [Finite S] [DecidableEq S] {G : Type*} [MeasurableSpace G]
    (μ : MeasureTheory.Measure G) [MeasureTheory.IsProbabilityMeasure μ] [Nonempty G]
    {W : (S → G) → ℝ} {m M : ℝ} (hW : Aperanton.Measure.Weight W m M) (ρ : S → S → ℝ)
    (hρ : ∀ s t, 1 ≤ ρ s t)
    (hmix : ∀ s t, s ≠ t → ∀ (ω : S → G) (g h : G),
      W (Function.update (Function.update ω s g) t h) * W ω ≤
        ρ s t * (W (Function.update ω s g) * W (Function.update ω t h))) :
    Aperanton.Measure.Interdep μ W (fun s t ↦ 1 - ρ s t) := by
  have htrue := interdep_of_mixedRatio μ hW ρ hρ hmix
  exact htrue
