import Aperanton.LadderDisjointSetsMarginalWeightRule4D

open MeasureTheory
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.LadderLinkSetConditionalMeanAndTowerRule4D
open Aperanton.LadderDisjointSetsMarginalWeightRule4D

/- PROBE (the known answer of the marginal-weight rule at an empty second set). The conditional
   mean over a set `P_a` of a function that does not read the links of `P_a` is the function. -/
example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (P_a : TrajLink4D Nc r → Prop) [DecidablePred P_a]
    (V : Link4D Nc → G) {Ψ : (TrajLink4D Nc r → G) → ℝ} (hΨ : Continuous Ψ)
    (hΨ_off : ∀ ω₁ ω₂ : TrajLink4D Nc r → G,
      (∀ q : TrajLink4D Nc r, ¬ P_a q → ω₁ q = ω₂ q) → Ψ ω₁ = Ψ ω₂)
    (ω : TrajLink4D Nc r → G) :
    trajCondExpect G s aSeq β₀ Nc r (fun q ↦ P_a q ∨ False) Ψ V ω = Ψ ω := by
  refine (trajCondExpect_union_eq_trajCondExpectW G hs aSeq β₀ Nc r P_a (fun _ ↦ False)
    (fun _ _ h ↦ h) V hΨ hΨ_off ω).trans ?_
  have hp : ∀ u : Subtype (fun _ : TrajLink4D Nc r ↦ False) → G,
      patchTraj (fun _ ↦ False) u ω = ω := fun u ↦ by
    funext p
    exact patchTraj_of_neg _ u ω not_false
  have : IsProbabilityMeasure (trajSetHaar G Nc r (fun _ ↦ False)) := by
    unfold trajSetHaar; infer_instance
  have hZ := trajCondPartition_pos G hs aSeq β₀ Nc r P_a V ω
  unfold trajCondExpectW
  simp_rw [hp]
  rw [integral_const, integral_const, probReal_univ, one_smul, one_smul]
  exact mul_div_cancel_left₀ _ hZ.ne'

#print axioms integral_patchTraj_union_eq
#print axioms trajCondExpect_union_eq_trajCondExpectW
