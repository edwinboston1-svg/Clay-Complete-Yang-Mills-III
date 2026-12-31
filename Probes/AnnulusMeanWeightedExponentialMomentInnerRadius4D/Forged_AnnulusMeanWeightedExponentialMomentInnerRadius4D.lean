import Aperanton.AnnulusMeanWeightedExponentialMomentInnerRadius4D

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClayYangMillsDefs
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.AnnulusMeanWeightedExponentialMomentInnerRadius4D

/- FORGED CONTROL. A false claim that must be rejected: on an event of good exteriors the
   exponential moment of the annulus mean is claimed to be at most `exp (a B t)` times the
   `χ`-weighted exponential moment at the inner radius, WITHOUT the term `+ 1`. (The claim is
   false: at `χ = 0`, `t = 1` and the event of all configurations, the right side is `0` and
   the left side is the expectation of a positive function.) -/
example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M R : ℕ} [NeZero M] (hR : 1 ≤ R)
    {ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ} (z : Site4D (cube4 M))
    (hψ : Continuous (ψ z)) {a B t : ℝ} (ha : 0 ≤ a)
    (hB : ∀ U, |ballCondExpect G s β M R z (ψ z) U - fieldMean s β (cube4 M) ψ| ≤ B)
    {χ : (Link4D (cube4 M) → G) → ℝ} (hχ : Continuous χ) (hχ0 : ∀ U, 0 ≤ χ U)
    (hχ1 : ∀ U, χ U ≤ 1)
    {E : Set (Link4D (cube4 M) → G)} (hE : MeasurableSet E)
    (hEsub : ∀ U ∈ E, ∀ j : Fin R,
      ballCondExpect G s β M (R + j.1) z (fun U' ↦ 1 - χ U') U ≤ t) :
    ymExpect4D G s β (cube4 M)
        (E.indicator (fun U ↦ Real.exp (a * |annulusCondCentred G s β M R ψ z U|))) ≤
      Real.exp (a * B * t) *
        ymExpect4D G s β (cube4 M)
          (fun U ↦ χ U * Real.exp (a * |ballCondExpect G s β M R z (ψ z) U -
            fieldMean s β (cube4 M) ψ|)) :=
  ymExpect4D_indicator_exp_abs_annulusCondCentred_le_of_softCompl G hs β hR z hψ ha hB
    hχ hχ0 hχ1 hE hEsub
