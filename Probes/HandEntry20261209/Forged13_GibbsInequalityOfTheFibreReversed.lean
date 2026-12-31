import Aperanton.FibreMeanOfWilsonDeficitAtMostTheFreeEnergyOfTheFibre4D

set_option autoImplicit false

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.FineFibreGaussianShift4D
open Aperanton.FibreMeanOfWilsonDeficitAtMostTheFreeEnergyOfTheFibre4D

/- FORGED CONTROL. A false claim that must be rejected: Gibbs' inequality of the fibre claimed
   in the other direction, the fibre mean of minus the logarithm of the kernel claimed to be at
   LEAST minus the logarithm of the Wilson mean of the kernel. ARGUED on the kernels
   `κ = exp (t f)`, `f` a continuous function of the field that is not constant under Wilson's
   measure: with the module's law the claim would give equality,
   `t E_κ[f] = log E[exp (t f)]` at every `t`, where `E_κ` is the fibre mean; the right side is
   `t E[f] + t² Var(f) / 2 + O(t³)` and the left side is `t E[f] + t² Var(f) + O(t³)`, so the
   two part at the order `t²` when the variance of `f` is positive. The gap of the true
   inequality is the relative entropy of the fibre law against Wilson's measure. The statement
   that holds is taken from the module's law first; the false claim is then compared with
   it. -/
example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {κ : (Link4D N → G) → ℝ} (hκ : Continuous κ) (hκpos : ∀ U, 0 < κ U) :
    -Real.log (ymExpect4D G s β N κ) ≤
      softFibreMean G s β κ (fun U ↦ -Real.log (κ U)) := by
  have htrue := softFibreMean_neg_log_le G hs β hκ hκpos
  exact htrue
