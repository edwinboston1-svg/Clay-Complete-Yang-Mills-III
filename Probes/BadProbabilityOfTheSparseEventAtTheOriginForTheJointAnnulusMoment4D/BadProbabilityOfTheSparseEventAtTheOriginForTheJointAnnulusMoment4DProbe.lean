/-
  Known answers of root 1667,
  BadProbabilityOfTheSparseEventAtTheOriginForTheJointAnnulusMoment4D.
  KA1: a configuration of the event at every site is in the event at each site.
  KA2: the complement of the event at a site is measurable.
  KA3: the bad probability bound with the weight `τ R = γ R`.
-/
import Aperanton.BadProbabilityOfTheSparseEventAtTheOriginForTheJointAnnulusMoment4D

set_option linter.style.header false

set_option autoImplicit false

open MeasureTheory Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.SparseWilson hiding slope
open Aperanton.SparseWilsonCubeCorrelators4D
open Aperanton.BadProbabilityOfTheSparseEventAtTheOriginForTheJointAnnulusMoment4D

namespace Aperanton.BadProbabilityOfTheSparseEventProbe

noncomputable section

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ}
variable (F : FaithfulGaugeCarrier G d)

local instance probeTorusSide_neZero (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (m : ℕ) :
    NeZero (twoLoopTorusSide M₁ K m) :=
  ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩

theorem ka1 {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (ε : ℝ) (r k : ℕ) (z : Site4D N)
    {U : Link4D N → G} (hU : U ∈ sparse F ε r k N) : U ∈ sparseAt F ε r k z :=
  sparse_subset_sparseAt F ε r k z hU

omit [CompactSpace G] [T2Space G] in
theorem ka2 {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (ε : ℝ) (r k : ℕ) (z : Site4D N) :
    MeasurableSet (sparseAt F ε r k z)ᶜ :=
  (measurableSet_sparseAt F ε r k z).compl

theorem ka3 (M₁ : ℕ) [NeZero M₁] {ε : ℝ} (hε : 0 < ε) (γ : ℝ) :
    ∀ᶠ m : ℕ in atTop, ∀ β : ℝ, SparseWilsonCubeCorrelators4D.slope F * m ≤ β →
      ∀ R : ℕ,
        ymExpect4D G F.wilsonPlaq β (cube4 (twoLoopTorusSide M₁ (fun n ↦ n) m))
          ((sparseGood F ε (fun R : ℕ ↦ γ * (R : ℝ)) M₁ m R)ᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
          (2 * (M₁ : ℝ)) ^ 4 * Real.exp (-(γ * (R : ℝ))) :=
  sparseGood_bad_probability F M₁ hε (fun R : ℕ ↦ γ * (R : ℝ)) (fun _ ↦ le_rfl)

end
end Aperanton.BadProbabilityOfTheSparseEventProbe

#print axioms Aperanton.BadProbabilityOfTheSparseEventProbe.ka1
#print axioms Aperanton.BadProbabilityOfTheSparseEventProbe.ka2
#print axioms Aperanton.BadProbabilityOfTheSparseEventProbe.ka3
