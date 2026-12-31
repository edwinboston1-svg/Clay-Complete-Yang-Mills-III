import Aperanton.LadderLinkSetConditionalMeanAndTowerRule4D

open MeasureTheory
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.LadderLinkSetConditionalMeanAndTowerRule4D

/- FORGED CONTROL. A false claim that must be rejected: the tower rule with the two sets in the
   wrong order (for `P₁ ⊆ P₂`, the conditional mean over the SMALLER set of the conditional mean
   over the larger one is claimed to be the conditional mean over the smaller set). The claim
   is false: at `P₁` the empty set the conditional mean over `P₁` is the identity (the probe),
   and the claim would read `trajCondExpect P₂ Ψ V ω = Ψ ω`. -/
example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (P₁ P₂ : TrajLink4D Nc r → Prop) [DecidablePred P₁] [DecidablePred P₂]
    (hsub : ∀ q : TrajLink4D Nc r, P₁ q → P₂ q)
    (V : Link4D Nc → G) {Ψ : (TrajLink4D Nc r → G) → ℝ} (hΨ : Continuous Ψ)
    (ω : TrajLink4D Nc r → G) :
    trajCondExpect G s aSeq β₀ Nc r P₁ (trajCondExpect G s aSeq β₀ Nc r P₂ Ψ V) V ω =
      trajCondExpect G s aSeq β₀ Nc r P₁ Ψ V ω :=
  trajCondExpect_tower G hs aSeq β₀ Nc r P₁ P₂ hsub V hΨ ω
