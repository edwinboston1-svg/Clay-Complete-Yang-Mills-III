import Aperanton.StepAlongABrokenPathOfWeightsOnTheFineBoxesWithTheRatesOfItsLegsAdded4D

/-!
# Known answers of `StepAlongABrokenPathOfWeightsOnTheFineBoxesWithTheRatesOfItsLegsAdded4D`

K1: the path of no leg has the rate `0`, and the law along it returns its own premise at the
power `exp (-0)`.
K2: at the settings `(0, 0)` the weight of the two settings is the constant `1`.
K3: the two legs of the corner path, from the settings `(b, 0)` by `(-b, 0)` and then by
`(0, β)`, end at Wilson's weight of the fine box at `β`.
K4: where the shift of the mean along the read tilt is at most `0` on `[0, 1)`, the statement
`ReadPathStep` holds at every depth (the straight tilt is the path of one leg, at the rate `0`).
-/

set_option autoImplicit false

open MeasureTheory

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.StepAlongTheTiltFromTheCoarseWeightReadOnTheFineBoxToTheFineWeight4D
open Aperanton.StepAlongTheReadTiltAtTheOneBoxOfEachStageOfASchedule4D
open Aperanton.StepAlongABrokenPathOfWeightsOnTheFineBoxesWithTheRatesOfItsLegsAdded4D

example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nh Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nh μ)]
    [∀ μ, NeZero (Nf μ)] (Ph : (Link4D Nh → G) → ℝ) (Pf : (Link4D Nf → G) → ℝ) {w : ℝ}
    (hw0 : 0 < w) (hw1 : w < 1) (h0 : 1 - Real.exp (-pairDefect G Ph Pf) ≤ w)
    (hbud : w ^ Real.exp (-(0 : ℝ)) ≤ 1 / 46) :
    1 - Real.exp (-pairDefect G Ph Pf) ≤ w ^ Real.exp (-(0 : ℝ)) :=
  one_sub_exp_neg_pairDefect_le_rpow_of_weightPath G WeightPath.refl hw0 hw1 h0 hbud

example {G : Type*} [Group G] (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] {Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nf μ)] (s : G → ℝ) (U : Link4D Nf → G) : mixWeight G Nc s 0 0 U = 1 := by
  rw [mixWeight_zero_left]
  unfold wilsonBoltzmann4D wilsonAction4D
  rw [zero_mul, Real.exp_zero]

example {G : Type*} [Group G] (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] {Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nf μ)] (s : G → ℝ) (b β : ℝ) (U : Link4D Nf → G) :
    Real.exp (mixEnergy G Nc s 0 β U) *
        (Real.exp (mixEnergy G Nc s (-b) 0 U) * mixWeight G Nc s b 0 U) =
      wilsonBoltzmann4D s β U := by
  rw [exp_mixEnergy_mul_mixWeight, exp_mixEnergy_mul_mixWeight]
  simp only [add_neg_cancel, add_zero, zero_add]
  exact mixWeight_zero_left G Nc s β U

example {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (b β : ℝ) (j N : ℕ)
    [NeZero N] (h : ∀ t ∈ Set.Ico (0 : ℝ) 1, readShift G s b β N t ≤ 0) :
    ReadPathStep G s b β j N := by
  refine readPathStep_of_readShiftStep G hs b β j N ⟨0, le_rfl, ?_, fun t ht _ _ ↦ ?_⟩
  · rw [Real.exp_zero]
    have : (0 : ℝ) < 2 ^ j := by positivity
    linarith
  · rw [zero_mul]
    exact h t ht
