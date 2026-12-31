import Aperanton.CoarseMarginalChainRuleAndTotalMixedDependence4D

set_option autoImplicit false

open Aperanton
open Aperanton.CoarseMarginalChainRuleAndTotalMixedDependence4D

/- FORGED CONTROL. A false claim that must be rejected: the chain rule claimed with no
   correction, the weight at the reference configuration at most the product of its one-site
   conditional densities there times the integral of the weight, for every weight. ARGUED: on two
   sites with two equally likely values, the weight `1/4` where the two values agree and `1`
   where they differ has, at an agreeing configuration, the density `(1/4) / (5/8) = 2/5` and
   each one-site conditional density `(1/4) / (5/8) = 2/5`, so the product of the two
   conditionals is `4/25`, below the density. The statement that holds is taken from the
   module's law first (`weight_point_bounds`: each conditional times the product of the
   factors `ρ s t`); the false claim is then compared with it. -/
example {S : Type*} [Fintype S] [DecidableEq S] {G : Type*} [MeasurableSpace G]
    (μ : MeasureTheory.Measure G) [MeasureTheory.IsProbabilityMeasure μ] [Nonempty G]
    {W : (S → G) → ℝ} {m M : ℝ} (hW : Aperanton.Measure.Weight W m M) (ρ : S → S → ℝ)
    (hρ : ∀ s t, 1 ≤ ρ s t)
    (hstab : ∀ s t, s ≠ t → ∀ (ω : S → G) (h g : G),
      Aperanton.Measure.cond μ W s ω g ≤
        ρ s t * Aperanton.Measure.cond μ W s (Function.update ω t h) g)
    (ω₀ : S → G) :
    W ω₀ ≤ (∏ s : S, Aperanton.Measure.cond μ W s ω₀ (ω₀ s)) *
      ∫ ω, W ω ∂(Aperanton.Measure.conf μ) := by
  have htrue := (weight_point_bounds μ hW ρ hρ hstab ω₀).2
  exact htrue
