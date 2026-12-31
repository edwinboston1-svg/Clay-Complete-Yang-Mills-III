import Aperanton.LadderDisjointSetsMarginalWeightRule4D

open MeasureTheory
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.LadderLinkSetConditionalMeanAndTowerRule4D
open Aperanton.LadderDisjointSetsMarginalWeightRule4D

/- FORGED CONTROL. A false claim that must be rejected: the conditional mean over the union is
   claimed to be the conditional mean over the second set under the ladder's weight itself,
   with the first set NOT integrated. (The claim is false whenever the links of the two sets
   meet in one factor of the weight: integrating the first set changes the weight of the
   second.) -/
example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (P_a P_b : TrajLink4D Nc r → Prop) [DecidablePred P_a] [DecidablePred P_b]
    (hdisj : ∀ q : TrajLink4D Nc r, P_a q → ¬ P_b q)
    (V : Link4D Nc → G) {Ψ : (TrajLink4D Nc r → G) → ℝ} (hΨ : Continuous Ψ)
    (hΨ_off : ∀ ω₁ ω₂ : TrajLink4D Nc r → G,
      (∀ q : TrajLink4D Nc r, ¬ P_a q → ω₁ q = ω₂ q) → Ψ ω₁ = Ψ ω₂)
    (ω : TrajLink4D Nc r → G) :
    trajCondExpect G s aSeq β₀ Nc r (fun q ↦ P_a q ∨ P_b q) Ψ V ω =
      trajCondExpectW G Nc r (iterTrajBoltzmann G s aSeq β₀ Nc r V) P_b Ψ ω :=
  trajCondExpect_union_eq_trajCondExpectW G hs aSeq β₀ Nc r P_a P_b hdisj V hΨ hΨ_off ω
