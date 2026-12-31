import Aperanton.SwapDefectFromTheConditionedFibreAtTheReferenceField4D

set_option autoImplicit false

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CovariantStapledBlockGauge4D Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.IteratedLadderMixedSecondDiffAndDobrushin4D
open Aperanton.SwapDefectFromTheConditionedFibreAtTheReferenceField4D

/- FORGED CONTROL. A false claim that must be rejected: the one-link conditional density of the
   coarse weight at the field itself claimed to be the fibre mean of `1 / κ_ℓ`, the inverse left
   out. ARGUED: for the group of two elements with `s` its faithful character and `a > 0` the
   link kernel at the value `v` is `exp (c x v) / cosh (c x)`, `x` the mean of the path values,
   so `1 / κ_ℓ(U, V ℓ) = (1 + exp (-2 c x V ℓ)) / 2`; the fibre law weighs the fine fields with
   `κ_ℓ(U, V ℓ)`, which is increasing in `x V ℓ`, and `x V ℓ = 1` at the fine field whose paths
   all read `V ℓ`, so the fibre mean `m` of `1 / κ_ℓ` is below `1` and `1 / m` is not `m`. The
   statement that holds is taken from the module's law first
   (`cond_stepStapledWeight_self_eq`); the false claim is then compared with it. -/
example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] {s : G → ℝ}
    (hs : Continuous s) (a : ℝ) {ω : (Link4D Nf → G) → ℝ} (hω : Continuous ω)
    (hωpos : ∀ U, 0 < ω U) (V : Link4D Nc → G) (ℓ : Link4D Nc) :
    Aperanton.Measure.cond (probHaar G) (stepStapledWeight G (Nf := Nf) (Nc := Nc) s a ω) ℓ V
        (V ℓ) =
      stepFibreMean G s a ω V (fun U ↦ (stapledLinkKer G s a U ℓ (V ℓ))⁻¹) := by
  have htrue := cond_stepStapledWeight_self_eq G hs a hω hωpos V ℓ
  exact htrue
