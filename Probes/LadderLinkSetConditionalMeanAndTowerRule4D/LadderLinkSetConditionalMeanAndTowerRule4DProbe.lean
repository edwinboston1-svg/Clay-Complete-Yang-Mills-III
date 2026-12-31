import Aperanton.LadderLinkSetConditionalMeanAndTowerRule4D

open MeasureTheory
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.LadderLinkSetConditionalMeanAndTowerRule4D

/- PROBE 1 (the known answer). The conditional mean over NO links is the function itself. -/
example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (V : Link4D Nc → G) (ω : TrajLink4D Nc r → G) (Ψ : (TrajLink4D Nc r → G) → ℝ) :
    trajCondExpect G s aSeq β₀ Nc r (fun _ ↦ False) Ψ V ω = Ψ ω := by
  have hp : ∀ u_in : Subtype (fun _ : TrajLink4D Nc r ↦ False) → G,
      patchTraj (fun _ ↦ False) u_in ω = ω := fun u_in ↦ by
    funext p
    exact patchTraj_of_neg _ u_in ω not_false
  have : IsProbabilityMeasure (trajSetHaar G Nc r (fun _ ↦ False)) := by
    unfold trajSetHaar; infer_instance
  have hpos := iterTrajBoltzmann_pos G hs aSeq β₀ Nc r V ω
  unfold trajCondExpect trajCondPartition
  simp_rw [hp]
  rw [integral_const, integral_const, probReal_univ, one_smul, one_smul]
  exact mul_div_cancel_left₀ _ hpos.ne'

/- PROBE 2 (the tower rule at `P₁ = P₂`): the conditional mean over a set, taken twice, is the
   conditional mean over the set. -/
example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (P : TrajLink4D Nc r → Prop) [DecidablePred P]
    (V : Link4D Nc → G) {Ψ : (TrajLink4D Nc r → G) → ℝ} (hΨ : Continuous Ψ)
    (ω : TrajLink4D Nc r → G) :
    trajCondExpect G s aSeq β₀ Nc r P (trajCondExpect G s aSeq β₀ Nc r P Ψ V) V ω =
      trajCondExpect G s aSeq β₀ Nc r P Ψ V ω :=
  trajCondExpect_tower G hs aSeq β₀ Nc r P P (fun _ h ↦ h) V hΨ ω

#print axioms iterTrajExpect_mul_trajCondExpect_eq
#print axioms trajCondExpect_tower
#print axioms pyrCondExpect_eq_trajCondExpect_slice
