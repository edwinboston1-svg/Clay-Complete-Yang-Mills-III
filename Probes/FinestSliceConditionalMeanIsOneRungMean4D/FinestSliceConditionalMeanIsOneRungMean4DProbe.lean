import Aperanton.FinestSliceConditionalMeanIsOneRungMean4D

open MeasureTheory
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.LadderLinkSetConditionalMeanAndTowerRule4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D

/- PROBE 1 (the known answer). The one-rung conditional mean over NO links is the function at
   the configuration. -/
example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (F : (Link4D Nf → G) → ℝ) (Vc : Link4D Nc → G) (U : Link4D Nf → G) :
    stepSetCondExpect G s a β (fun _ : Link4D Nf ↦ False) F Vc U = F U := by
  have hp : ∀ u : Subtype (fun _ : Link4D Nf ↦ False) → G,
      patchLinks (fun _ ↦ False) u U = U := fun u ↦ by
    funext e
    exact patchLinks_of_neg _ u U not_false
  have hk := stapledBlockKer_pos G hs a U Vc
  have hw := wilsonBoltzmann4D_pos s β U
  unfold stepSetCondExpect
  simp_rw [hp]
  rw [integral_const, integral_const, probReal_univ, one_smul, one_smul]
  exact mul_div_cancel_left₀ _ (mul_pos hk hw).ne'

/- PROBE 2 (the pyramid's finest slice is one rung). -/
example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (M r R : ℕ) [NeZero M] (z : Site4D (cube4 M))
    (F : (Link4D (scaleBox4D (r + 1) (cube4 M)) → G) → ℝ)
    (V : Link4D (cube4 M) → G) (ω : TrajLink4D (cube4 M) (r + 1) → G) :
    trajCondExpect G s aSeq β₀ (cube4 M) (r + 1) (pyrSlicePred M (r + 1) R z)
        (fun ω' ↦ F (trajTopConfig V ω')) V ω =
      stepSetCondExpect G (Nf := scaleBox4D (r + 1) (cube4 M)) (Nc := scaleBox4D r (cube4 M))
        s (aSeq r) β₀ (finestLinkSet (pyrSlicePred M (r + 1) R z)) F
        (trajLevelConfig V ω r (Nat.le_succ r)) (trajTopConfig V ω) :=
  trajCondExpect_finestLevel_eq_stepSetCondExpect G hs aSeq β₀ (cube4 M) r
    (pyrSlicePred M (r + 1) R z) (fun p hp ↦ by have h := hp.2; omega) F V ω

#print axioms trajCondExpect_finestLevel_eq_stepSetCondExpect
#print axioms iterTrajBoltzmann_succ_eq
