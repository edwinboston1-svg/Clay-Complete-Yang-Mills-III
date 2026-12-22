import Aperanton.LadderCompositeTransportedMoveAndRungSumOfFirstDifferences4D

set_option autoImplicit false

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.StapledKernelUnderTheTransportedCoMovingMove4D
open Aperanton.LadderTrajectoryFirstDifferenceVarianceAndPatchFluctuation4D
open Aperanton.LadderCompositeTransportedMoveAndRungSumOfFirstDifferences4D

/- KNOWN ANSWERS. -/

/-- The turn field of the level `0` is the coarse field. -/
theorem probe_ladderTurn_zero {G : Type*} [Group G] (σ₀ : Equiv.Perm (Fin 4))
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {r : ℕ} (W₀ : Link4D Nc → G)
    (ω : TrajLink4D Nc r → G) : ladderTurn σ₀ W₀ ω 0 (Nat.zero_le r) = W₀ := rfl

/-- The coarsest field after the composite move, read at `V * W₀`, is `V * W₀`. -/
theorem probe_level_zero_after_move {G : Type*} [Group G] (σ₀ : Equiv.Perm (Fin 4))
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {r : ℕ} (W₀ V : Link4D Nc → G)
    (ω : TrajLink4D Nc r → G) :
    trajLevelConfig (V * W₀) (ladderMove σ₀ W₀ ω) 0 (Nat.zero_le r) = V * W₀ :=
  trajLevelConfig_ladderMove σ₀ W₀ V ω 0 (Nat.zero_le r)

/-- At depth `0` the first difference under the composite move is Wilson's alone. -/
theorem probe_depth_zero_firstDiff {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (σ₀ : Equiv.Perm (Fin 4)) (W₀ V : Link4D Nc → G)
    (ω : TrajLink4D Nc 0 → G) :
    trajFirstDiff G s aSeq β Nc 0 (ladderMove σ₀ W₀) V (V * W₀) ω =
      Real.log (wilsonBoltzmann4D s β V) - Real.log (wilsonBoltzmann4D s β (V * W₀)) := by
  rw [trajFirstDiff_ladderMove_eq_sum G hs aSeq β Nc 0 σ₀ W₀ V ω, Finset.univ_eq_empty,
    Finset.sum_empty, add_zero]
  rfl

/-- The composite move preserves the Haar measure of the trajectory at `SU(2)`. -/
theorem probe_su2_ladderMove_measurePreserving (σ₀ : Equiv.Perm (Fin 4)) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (r : ℕ) (W₀ : Link4D Nc → SU2Group) :
    MeasurePreserving (ladderMove (r := r) σ₀ W₀) (trajHaar4D SU2Group Nc r)
      (trajHaar4D SU2Group Nc r) :=
  measurePreserving_ladderMove_trajHaar4D SU2Group σ₀ Nc r W₀

/- AXIOMS: each set must be inside `propext`, `Classical.choice`, `Quot.sound`. -/

#print axioms measurePreserving_skewRightMul_pi
#print axioms continuous_transField_joint
#print axioms ladderTurn
#print axioms ladderMove
#print axioms trajLevelConfig_ladderMove
#print axioms trajLevelConfig_mul_ladderTurn_succ
#print axioms ladderTurn_intra
#print axioms ladderTurn_congr_intra
#print axioms continuous_ladderTurn
#print axioms measurePreserving_ladderMove_trajHaar4D
#print axioms trajFirstDiff_ladderMove_eq_sum
#print axioms neg_log_iterStapledBoltzmann4D_secondDifference_le_mean_sub_var_of_ladderMove
#print axioms neg_log_iterStapledBoltzmann4D_secondDifference_le_patch_fluctuation_of_ladderMove
#print axioms probe_ladderTurn_zero
#print axioms probe_level_zero_after_move
#print axioms probe_depth_zero_firstDiff
#print axioms probe_su2_ladderMove_measurePreserving
