/-
  A forged claim against root 1667,
  BadProbabilityOfTheSparseEventAtTheOriginForTheJointAnnulusMoment4D. STAKED 2026-12-20
  BEFORE THE RUN: the claim below says that the complement of the good event weighs at most
  `M₁ ^ 4 * exp (-γ R)`. The module holds the constant `(2 M₁) ^ 4`. The compile is to end
  with LEAN_RC=1 and one error, a type mismatch at the proof term.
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

noncomputable section

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ}
variable (F : FaithfulGaugeCarrier G d)

local instance probeTorusSide_neZero (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (m : ℕ) :
    NeZero (twoLoopTorusSide M₁ K m) :=
  ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩

example (M₁ : ℕ) [NeZero M₁] {ε : ℝ} (hε : 0 < ε) {γ : ℝ} (τ : ℕ → ℝ)
    (hτ : ∀ R : ℕ, γ * R ≤ τ R) :
    ∀ᶠ m : ℕ in atTop, ∀ β : ℝ, SparseWilsonCubeCorrelators4D.slope F * m ≤ β →
      ∀ R : ℕ,
        ymExpect4D G F.wilsonPlaq β (cube4 (twoLoopTorusSide M₁ (fun n ↦ n) m))
          ((sparseGood F ε τ M₁ m R)ᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
          (M₁ : ℝ) ^ 4 * Real.exp (-(γ * (R : ℝ))) :=
  sparseGood_bad_probability F M₁ hε τ hτ

end
