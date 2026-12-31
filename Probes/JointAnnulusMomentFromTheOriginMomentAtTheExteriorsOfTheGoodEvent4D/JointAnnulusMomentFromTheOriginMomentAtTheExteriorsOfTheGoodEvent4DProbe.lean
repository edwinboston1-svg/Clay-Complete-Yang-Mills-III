/-
  Known answers of root 1634,
  JointAnnulusMomentFromTheOriginMomentAtTheExteriorsOfTheGoodEvent4D.
  KA1: with `T` the whole space: a bound of the conditional mean at every exterior of the
       smaller ball gives the bound at every exterior of the larger ball.
  KA2: the conditional mean of a function supported in the empty event is at most `0`.
  KA3: the conditional mean of the constant `1` is nonnegative.
-/
import Aperanton.JointAnnulusMomentFromTheOriginMomentAtTheExteriorsOfTheGoodEvent4D

set_option linter.style.header false

set_option autoImplicit false

open MeasureTheory Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs Aperanton.Peristrophe
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.JointAnnulusMomentFromTheOriginMomentAtTheExteriorsOfTheGoodEvent4D

namespace Aperanton.JointAnnulusMomentAtGoodExteriorsProbe

noncomputable section

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {M : ℕ} [NeZero M] {s : G → ℝ}

local notation "Ω" => (Link4D (cube4 M) → G)

theorem ka1 (hs : Continuous s) (β : ℝ) {r R : ℕ} (hr : r ≤ R) {A : Set Ω}
    (hA : MeasurableSet A) {E : Ω → ℝ} (hE : Continuous E) (hE0 : ∀ U, 0 ≤ E U)
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ U, ballCondExpect G s β M r 0 (A.indicator E) U ≤ C) (W : Ω) :
    ballCondExpect G s β M R 0 (A.indicator E) W ≤ C :=
  ball_le_of_bound_at_the_exteriors_of_the_event hs β hr hA (Set.subset_univ A)
    (fun _ _ ↦ iff_of_true (Set.mem_univ _) (Set.mem_univ _)) hE hE0 hC (fun U _ ↦ h U) W

theorem ka2 (hs : Continuous s) (β : ℝ) {r R : ℕ} (hr : r ≤ R)
    {E : Ω → ℝ} (hE : Continuous E) (hE0 : ∀ U, 0 ≤ E U) (W : Ω) :
    ballCondExpect G s β M R 0 ((∅ : Set Ω).indicator E) W ≤ 0 :=
  ball_le_of_bound_at_the_exteriors_of_the_event hs β hr MeasurableSet.empty
    (Set.empty_subset (∅ : Set Ω))
    (fun _ _ ↦ iff_of_false (Set.notMem_empty _) (Set.notMem_empty _)) hE hE0 le_rfl
    (fun U hU ↦ absurd hU (Set.notMem_empty U)) W

theorem ka3 (hs : Continuous s) (β : ℝ) (r : ℕ) (z : Site4D (cube4 M)) (U : Ω) :
    0 ≤ ballCondExpect G s β M r z (fun _ ↦ (1 : ℝ)) U :=
  ball_nonneg hs β r z (fun _ ↦ zero_le_one) U

end
end Aperanton.JointAnnulusMomentAtGoodExteriorsProbe

#print axioms Aperanton.JointAnnulusMomentAtGoodExteriorsProbe.ka1
#print axioms Aperanton.JointAnnulusMomentAtGoodExteriorsProbe.ka2
#print axioms Aperanton.JointAnnulusMomentAtGoodExteriorsProbe.ka3
