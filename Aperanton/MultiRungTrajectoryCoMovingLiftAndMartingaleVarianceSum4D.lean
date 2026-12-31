/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.WalshRungTermsAndThePyramidMeanAtEveryExterior4D
import Aperanton.SharpVarianceConstantForTheSecondDifferenceAlongAnyMove4D

/-!
# The variance of the ladder as a sum over its levels, and the second difference along two moves

## What it binds

The ladder's mean `iterTrajExpect`, its variance `trajVar` (root 1026), the conditional mean
`trajCondExpect` over a set of the ladder's links, the level sets `levelAbovePred`, the first
difference `trajFirstDiff` of the ladder's whole exponent along a move of the trajectory (root
1026), the effective weight `iterStapledBoltzmann4D` of the coarsest field, and the product Haar
measure `trajSetHaar` of the links of a set.

## What it proves

* `MRV1` (`trajCondVar`, `martingaleLevelProj`, `levelCondVarMean`; `trajVar_eq_sq_sub_sq`,
  `trajCondVar_eq_centred`, `trajCondVar_nonneg`, `iterTrajExpect_trajCondExpect_eq`,
  `iterTrajExpect_mul_sub_trajCondExpect_eq_zero`, `iterTrajExpect_trajCondVar_eq`). The
  conditional variance over a link set, its centred form, and the law that the difference of a
  function and its conditional mean has mean zero against every factor read off the set.
* `MRV2` (`trajVar_eq_add_trajCondVar`, `iterTrajExpect_trajCondVar_nested_eq`). THE VARIANCE
  SPLITS OVER A LINK SET, and for nested sets `P₁ ⊆ P₂` the mean conditional variance over
  `P₂` is the one over `P₁` plus the mean conditional variance over `P₂` of the conditional
  mean over `P₁`.
* `MRV3` (`martingaleLevelProj_zero_eq`, `martingaleLevelProj_top_eq`,
  `trajVar_eq_sum_levelAbove_trajCondVar`). THE VARIANCE OF THE LADDER IS A SUM OVER ITS
  LEVELS: for every continuous function of the trajectory,
  `trajVar Ψ = Σ_{m < r} levelCondVarMean Ψ m`, the level term being the mean of the
  conditional variance, over the links of the levels from `m` up, of the conditional mean of
  `Ψ` over the links of the levels from `m + 1` up. An identity, at every depth.
* `MRV4` (`continuous_trajFirstDiff`,
  `neg_log_iterStapledBoltzmann4D_secondDifference_le_mean_sub_martingaleVarSum`,
  `neg_log_iterStapledBoltzmann4D_secondDifference_le_mean_sub_sharp_martingaleVarSum`). THE
  SECOND DIFFERENCE OF THE EFFECTIVE ACTION ALONG ANY TWO CONTINUOUS HAAR-PRESERVING MOVES OF
  THE TRAJECTORY is at most the two means of the first differences minus a fifth (first
  differences at most `1`), or minus `1/2 - δ` times (first differences at most `δ ≤ 1/2`), the
  sum over the levels of the two level terms.
* `MRV5` (`sum_levelCondVarMean_le_sq`, `..._le_mean_sub_activeLevels`,
  `sum_activeLevels_floors_le_two`,
  `multiOctave_additive_stiffness_descent_across_ceiling`,
  `card_activeOctaves_mul_drop_le_two_fifths`, `doubling_recursion_linear_growth`). THE
  CAPACITY OF THE LEVEL SUM: the level terms of a function bounded by `B` sum to at most
  `B ^ 2`. FROM floors of the level terms on a set of levels the second difference drops by a
  fifth of their sum; that sum is at most `2`, so a ceiling crossed this way has height at most
  `2/5` in the units of the second difference. A bed on sequences: the recursion
  `κ ↦ 2 κ - δ` started above `δ` grows at least linearly.

## How it meets the other roots

The text is the concurrent session's staged module of 2026-12-10 01:50, which did not compile
(26 errors). It is rebuilt here on the library's own objects: its variance is root 1026's
`trajVar`, its first difference is root 1026's `trajFirstDiff`, its private linearity helpers
are the library's laws and root 1034's (`trajCondExpect_add`, `trajCondExpect_const_mul`). Its
statements of Sections 1 and 3 are kept; the constant `1/2 - δ` of root 1028 is added beside
its fifth; its identity `B - Σ 0 = B` is left out (it holds no lattice); the capacity of the
level sum is added beside its weld across a ceiling. Its skew flow of one link of the
trajectory and the floor of a conditional variance along it (its Section 2, second half) are
not carried: they are tools of the line of S2, whose Lean waits for the desk gate (the
operator's relay of 2026-12-10); root 1029 holds the same floor on one rung. Roots 1026 to
1028 hold the second difference with the WHOLE variance of the first difference; `MRV3` reads
that variance level by level, the form in which a bound proved at one level enters, and the
form the operator's route of 2026-12-10 names for the exterior of the pyramid in S3.

## Its strength

`MRV1` to `MRV3` are identities and take no named hypothesis. `MRV4` takes the bounds of the
two first differences as hypotheses of the statement. `MRV5`'s welds hold FROM floors of the
level terms; no floor is proved here. The count read from root 961 stays seven.

## The domain of the theorems

Every compact second-countable Hausdorff group, every continuous plaquette function, every
box, every depth, every sharpness sequence and coupling.
-/

set_option autoImplicit false

namespace Aperanton.MultiRungTrajectoryCoMovingLiftAndMartingaleVarianceSum4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.LadderLinkSetConditionalMeanAndTowerRule4D
open Aperanton.PinnedBlockOscillationAlongTheRungs4D
open Aperanton.LadderTrajectoryFirstDifferenceVarianceAndPatchFluctuation4D
open Aperanton.LadderCompositeTransportedMoveAndRungSumOfFirstDifferences4D
open Aperanton.SharpVarianceConstantForTheSecondDifferenceAlongAnyMove4D
open Aperanton.WalshRungTermsAndThePyramidMeanAtEveryExterior4D

noncomputable section

/-! ## Section 1 (`MRV1`). The conditional variance over a link set -/

/-- **`MRV1` (`trajCondVar`).** The conditional variance of `Ψ` over the links of `P`, the
    coarsest field and the other links fixed. -/
def trajCondVar (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (P : TrajLink4D Nc r → Prop) [DecidablePred P]
    (Ψ : (TrajLink4D Nc r → G) → ℝ) (V : Link4D Nc → G) (ω : TrajLink4D Nc r → G) : ℝ :=
  trajCondExpect G s aSeq β₀ Nc r P (fun ω' ↦ Ψ ω' ^ 2) V ω -
    trajCondExpect G s aSeq β₀ Nc r P Ψ V ω ^ 2

/-- **`MRV1` (`martingaleLevelProj`).** The conditional mean of `Ψ` over the ladder's links of
    the levels from `m` up, the lower levels and the coarsest field fixed. -/
def martingaleLevelProj (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (Ψ : (TrajLink4D Nc r → G) → ℝ) (V : Link4D Nc → G) (m : ℕ) :
    (TrajLink4D Nc r → G) → ℝ :=
  trajCondExpect G s aSeq β₀ Nc r (levelAbovePred Nc r m) Ψ V

/-- **`MRV1` (`levelCondVarMean`).** THE LEVEL TERM of `Ψ` at the level `m`: the ladder's mean
    of the conditional variance, over the links of the levels from `m` up, of the conditional
    mean of `Ψ` over the links of the levels from `m + 1` up. -/
def levelCondVarMean (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (V : Link4D Nc → G) (Ψ : (TrajLink4D Nc r → G) → ℝ) (m : ℕ) : ℝ :=
  iterTrajExpect G s aSeq β₀ Nc r V
    (trajCondVar G s aSeq β₀ Nc r (levelAbovePred Nc r m)
      (martingaleLevelProj G s aSeq β₀ Nc r Ψ V (m + 1)) V)

section GeneralGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **`MRV1` (`continuous_trajCondVar`).** The conditional variance of a continuous function is
    continuous in the trajectory. -/
theorem continuous_trajCondVar {s : G → ℝ} (hs : Continuous s)
    (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (P : TrajLink4D Nc r → Prop) [DecidablePred P]
    (V : Link4D Nc → G) {Ψ : (TrajLink4D Nc r → G) → ℝ} (hΨ : Continuous Ψ) :
    Continuous (trajCondVar G s aSeq β₀ Nc r P Ψ V) :=
  (continuous_trajCondExpect G hs aSeq β₀ Nc r P V (hΨ.pow 2)).2.sub
    ((continuous_trajCondExpect G hs aSeq β₀ Nc r P V hΨ).2.pow 2)

/-- **`MRV1` (`iterTrajExpect_add_cont`).** The ladder's mean of the sum of two continuous
    functions is the sum of their means. -/
theorem iterTrajExpect_add_cont {s : G → ℝ} (hs : Continuous s)
    (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (V : Link4D Nc → G) {F₁ F₂ : (TrajLink4D Nc r → G) → ℝ}
    (h₁ : Continuous F₁) (h₂ : Continuous F₂) :
    iterTrajExpect G s aSeq β₀ Nc r V (fun ω ↦ F₁ ω + F₂ ω) =
      iterTrajExpect G s aSeq β₀ Nc r V F₁ + iterTrajExpect G s aSeq β₀ Nc r V F₂ := by
  have hfun : (fun ω : TrajLink4D Nc r → G ↦ F₁ ω + F₂ ω) =
      fun ω ↦ F₁ ω - (-1 : ℝ) * F₂ ω := funext fun _ ↦ by ring
  have hc : Continuous fun ω : TrajLink4D Nc r → G ↦ (-1 : ℝ) * F₂ ω :=
    continuous_const.mul h₂
  rw [hfun, iterTrajExpect_sub_cont G hs aSeq β₀ Nc r V h₁ hc,
    iterTrajExpect_const_mul G s aSeq β₀ Nc r V (-1) F₂]
  ring

/-- **`MRV1` (`iterTrajExpect_nonneg_of_nonneg`).** The ladder's mean of a nonnegative function
    is nonnegative. -/
theorem iterTrajExpect_nonneg_of_nonneg {s : G → ℝ} (hs : Continuous s)
    (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (V : Link4D Nc → G) {F : (TrajLink4D Nc r → G) → ℝ} (hF : ∀ ω, 0 ≤ F ω) :
    0 ≤ iterTrajExpect G s aSeq β₀ Nc r V F := by
  unfold iterTrajExpect
  exact div_nonneg
    (integral_nonneg fun ω ↦
      mul_nonneg (iterTrajBoltzmann_pos G hs aSeq β₀ Nc r V ω).le (hF ω))
    (iterTrajExpect_pos_den G hs aSeq β₀ Nc r V).le

/-- **`MRV1` (`trajVar_eq_sq_sub_sq`).** The ladder's variance of a continuous function is the
    mean of its square minus the square of its mean. -/
theorem trajVar_eq_sq_sub_sq {s : G → ℝ} (hs : Continuous s)
    (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (V : Link4D Nc → G) {Ψ : (TrajLink4D Nc r → G) → ℝ} (hΨ : Continuous Ψ) :
    trajVar G s aSeq β₀ Nc r V Ψ =
      iterTrajExpect G s aSeq β₀ Nc r V (fun ω ↦ Ψ ω ^ 2) -
        iterTrajExpect G s aSeq β₀ Nc r V Ψ ^ 2 := by
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = iterTrajExpect G s aSeq β₀ Nc r V Ψ := ⟨_, rfl⟩
  have hc1 : Continuous fun ω : TrajLink4D Nc r → G ↦ (2 * m) * Ψ ω :=
    continuous_const.mul hΨ
  have hc2 : Continuous fun ω : TrajLink4D Nc r → G ↦ (2 * m) * Ψ ω - m ^ 2 :=
    hc1.sub continuous_const
  have hc3 : Continuous fun ω : TrajLink4D Nc r → G ↦ Ψ ω ^ 2 := hΨ.pow 2
  have hfun : (fun ω : TrajLink4D Nc r → G ↦ (Ψ ω - m) ^ 2) =
      fun ω ↦ Ψ ω ^ 2 - ((2 * m) * Ψ ω - m ^ 2) := funext fun _ ↦ by ring
  have h1 : iterTrajExpect G s aSeq β₀ Nc r V (fun ω ↦ (2 * m) * Ψ ω - m ^ 2) =
      (2 * m) * m - m ^ 2 := by
    rw [iterTrajExpect_sub_cont G hs aSeq β₀ Nc r V hc1
        (continuous_const : Continuous fun _ : TrajLink4D Nc r → G ↦ m ^ 2),
      iterTrajExpect_const_mul G s aSeq β₀ Nc r V (2 * m) Ψ,
      iterTrajExpect_const G hs aSeq β₀ Nc r V (m ^ 2), ← hm]
  unfold trajVar
  rw [← hm, hfun, iterTrajExpect_sub_cont G hs aSeq β₀ Nc r V hc3 hc2, h1]
  ring

/-- **`MRV1` (`trajCondVar_eq_centred`).** The conditional variance is the conditional mean of
    the squared distance from the conditional mean. -/
theorem trajCondVar_eq_centred {s : G → ℝ} (hs : Continuous s)
    (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (P : TrajLink4D Nc r → Prop) [DecidablePred P]
    (V : Link4D Nc → G) {Ψ : (TrajLink4D Nc r → G) → ℝ} (hΨ : Continuous Ψ)
    (ω : TrajLink4D Nc r → G) :
    trajCondVar G s aSeq β₀ Nc r P Ψ V ω =
      trajCondExpect G s aSeq β₀ Nc r P
        (fun ω' ↦ (Ψ ω' - trajCondExpect G s aSeq β₀ Nc r P Ψ V ω) ^ 2) V ω := by
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = trajCondExpect G s aSeq β₀ Nc r P Ψ V ω := ⟨_, rfl⟩
  have hc1 : Continuous fun ω' : TrajLink4D Nc r → G ↦ (-2 * m) * Ψ ω' :=
    continuous_const.mul hΨ
  have hc0 : Continuous fun ω' : TrajLink4D Nc r → G ↦ Ψ ω' ^ 2 := hΨ.pow 2
  have hc2 : Continuous fun ω' : TrajLink4D Nc r → G ↦ Ψ ω' ^ 2 + (-2 * m) * Ψ ω' :=
    hc0.add hc1
  have hfun : (fun ω' : TrajLink4D Nc r → G ↦ (Ψ ω' - m) ^ 2) =
      fun ω' ↦ (Ψ ω' ^ 2 + (-2 * m) * Ψ ω') + m ^ 2 := funext fun _ ↦ by ring
  unfold trajCondVar
  rw [← hm, hfun,
    trajCondExpect_add G hs aSeq β₀ Nc r P V hc2
      (continuous_const : Continuous fun _ : TrajLink4D Nc r → G ↦ m ^ 2) ω,
    trajCondExpect_add G hs aSeq β₀ Nc r P V hc0 hc1 ω,
    trajCondExpect_const_mul G s aSeq β₀ Nc r P Ψ V ω (-2 * m),
    trajCondExpect_const G hs aSeq β₀ Nc r P V ω (m ^ 2), ← hm]
  ring

/-- **`MRV1` (`trajCondVar_nonneg`).** The conditional variance is nonnegative. -/
theorem trajCondVar_nonneg {s : G → ℝ} (hs : Continuous s)
    (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (P : TrajLink4D Nc r → Prop) [DecidablePred P]
    (V : Link4D Nc → G) {Ψ : (TrajLink4D Nc r → G) → ℝ} (hΨ : Continuous Ψ)
    (ω : TrajLink4D Nc r → G) :
    0 ≤ trajCondVar G s aSeq β₀ Nc r P Ψ V ω := by
  rw [trajCondVar_eq_centred hs aSeq β₀ Nc r P V hΨ ω]
  exact le_trajCondExpect_of_le hs aSeq β₀ Nc r P V
    ((hΨ.sub continuous_const).pow 2) (fun _ ↦ sq_nonneg _) ω

/-- **`MRV1` (`iterTrajExpect_trajCondExpect_eq`).** The ladder's mean of the conditional mean
    over a link set is the ladder's mean. -/
theorem iterTrajExpect_trajCondExpect_eq {s : G → ℝ} (hs : Continuous s)
    (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (P : TrajLink4D Nc r → Prop) [DecidablePred P] (V : Link4D Nc → G)
    {Ψ : (TrajLink4D Nc r → G) → ℝ} (hΨ : Continuous Ψ) :
    iterTrajExpect G s aSeq β₀ Nc r V (trajCondExpect G s aSeq β₀ Nc r P Ψ V) =
      iterTrajExpect G s aSeq β₀ Nc r V Ψ := by
  have hlaw := iterTrajExpect_mul_trajCondExpect_eq G hs aSeq β₀ Nc r P V
    (G_ext := fun _ ↦ (1 : ℝ)) continuous_const hΨ (fun _ _ _ ↦ rfl)
  simpa only [one_mul] using hlaw.symm

/-- **`MRV1` (`iterTrajExpect_mul_sub_trajCondExpect_eq_zero`).** The difference of a function
    and its conditional mean over `P` has mean zero against every continuous factor that reads
    the trajectory off `P` only. -/
theorem iterTrajExpect_mul_sub_trajCondExpect_eq_zero {s : G → ℝ} (hs : Continuous s)
    (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (P : TrajLink4D Nc r → Prop) [DecidablePred P] (V : Link4D Nc → G)
    {G_ext Ψ : (TrajLink4D Nc r → G) → ℝ} (hG : Continuous G_ext) (hΨ : Continuous Ψ)
    (hG_off : ∀ ω₁ ω₂ : TrajLink4D Nc r → G,
      (∀ q : TrajLink4D Nc r, ¬ P q → ω₁ q = ω₂ q) → G_ext ω₁ = G_ext ω₂) :
    iterTrajExpect G s aSeq β₀ Nc r V
      (fun ω ↦ G_ext ω * (Ψ ω - trajCondExpect G s aSeq β₀ Nc r P Ψ V ω)) = 0 := by
  have hcond_c := (continuous_trajCondExpect G hs aSeq β₀ Nc r P V hΨ).2
  have hc1 : Continuous fun ω : TrajLink4D Nc r → G ↦ G_ext ω * Ψ ω := hG.mul hΨ
  have hc2 : Continuous fun ω : TrajLink4D Nc r → G ↦
      G_ext ω * trajCondExpect G s aSeq β₀ Nc r P Ψ V ω := hG.mul hcond_c
  have hfun : (fun ω : TrajLink4D Nc r → G ↦
        G_ext ω * (Ψ ω - trajCondExpect G s aSeq β₀ Nc r P Ψ V ω)) =
      fun ω ↦ G_ext ω * Ψ ω - G_ext ω * trajCondExpect G s aSeq β₀ Nc r P Ψ V ω :=
    funext fun _ ↦ mul_sub _ _ _
  rw [hfun, iterTrajExpect_sub_cont G hs aSeq β₀ Nc r V hc1 hc2,
    iterTrajExpect_mul_trajCondExpect_eq G hs aSeq β₀ Nc r P V hG hΨ hG_off, sub_self]

/-- **`MRV1` (`iterTrajExpect_trajCondVar_eq`).** The ladder's mean of the conditional variance
    over `P` is the mean of the square minus the mean of the square of the conditional mean. -/
theorem iterTrajExpect_trajCondVar_eq {s : G → ℝ} (hs : Continuous s)
    (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (P : TrajLink4D Nc r → Prop) [DecidablePred P] (V : Link4D Nc → G)
    {Ψ : (TrajLink4D Nc r → G) → ℝ} (hΨ : Continuous Ψ) :
    iterTrajExpect G s aSeq β₀ Nc r V (trajCondVar G s aSeq β₀ Nc r P Ψ V) =
      iterTrajExpect G s aSeq β₀ Nc r V (fun ω ↦ Ψ ω ^ 2) -
        iterTrajExpect G s aSeq β₀ Nc r V
          (fun ω ↦ trajCondExpect G s aSeq β₀ Nc r P Ψ V ω ^ 2) := by
  have hc0 : Continuous fun ω : TrajLink4D Nc r → G ↦ Ψ ω ^ 2 := hΨ.pow 2
  have hQ_c := (continuous_trajCondExpect G hs aSeq β₀ Nc r P V hc0).2
  have hM_c := (continuous_trajCondExpect G hs aSeq β₀ Nc r P V hΨ).2
  have hc2 : Continuous fun ω : TrajLink4D Nc r → G ↦
      trajCondExpect G s aSeq β₀ Nc r P Ψ V ω ^ 2 := hM_c.pow 2
  have hfun : trajCondVar G s aSeq β₀ Nc r P Ψ V =
      fun ω ↦ trajCondExpect G s aSeq β₀ Nc r P (fun ω' ↦ Ψ ω' ^ 2) V ω -
        trajCondExpect G s aSeq β₀ Nc r P Ψ V ω ^ 2 := funext fun _ ↦ rfl
  rw [hfun, iterTrajExpect_sub_cont G hs aSeq β₀ Nc r V hQ_c hc2,
    iterTrajExpect_trajCondExpect_eq hs aSeq β₀ Nc r P V hc0]

/-! ## Section 2 (`MRV2`). The variance splits over a link set, and over nested sets -/

/-- **`MRV2` (`trajVar_eq_add_trajCondVar`).** THE VARIANCE SPLITS OVER A LINK SET: the
    ladder's variance of `Ψ` is the mean of its conditional variance over `P` plus the variance
    of its conditional mean over `P`. -/
theorem trajVar_eq_add_trajCondVar {s : G → ℝ} (hs : Continuous s)
    (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (P : TrajLink4D Nc r → Prop) [DecidablePred P] (V : Link4D Nc → G)
    {Ψ : (TrajLink4D Nc r → G) → ℝ} (hΨ : Continuous Ψ) :
    trajVar G s aSeq β₀ Nc r V Ψ =
      iterTrajExpect G s aSeq β₀ Nc r V (trajCondVar G s aSeq β₀ Nc r P Ψ V) +
        trajVar G s aSeq β₀ Nc r V (trajCondExpect G s aSeq β₀ Nc r P Ψ V) := by
  have hM_c := (continuous_trajCondExpect G hs aSeq β₀ Nc r P V hΨ).2
  rw [trajVar_eq_sq_sub_sq hs aSeq β₀ Nc r V hΨ, trajVar_eq_sq_sub_sq hs aSeq β₀ Nc r V hM_c,
    iterTrajExpect_trajCondVar_eq hs aSeq β₀ Nc r P V hΨ,
    iterTrajExpect_trajCondExpect_eq hs aSeq β₀ Nc r P V hΨ]
  ring

/-- **`MRV2` (`iterTrajExpect_trajCondVar_nested_eq`).** NESTED SETS: for `P₁ ⊆ P₂` the mean
    conditional variance over `P₂` is the mean conditional variance over `P₁` plus the mean
    conditional variance over `P₂` of the conditional mean over `P₁`. -/
theorem iterTrajExpect_trajCondVar_nested_eq {s : G → ℝ} (hs : Continuous s)
    (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (P₁ P₂ : TrajLink4D Nc r → Prop) [DecidablePred P₁] [DecidablePred P₂]
    (hsub : ∀ q : TrajLink4D Nc r, P₁ q → P₂ q) (V : Link4D Nc → G)
    {Ψ : (TrajLink4D Nc r → G) → ℝ} (hΨ : Continuous Ψ) :
    iterTrajExpect G s aSeq β₀ Nc r V (trajCondVar G s aSeq β₀ Nc r P₂ Ψ V) =
      iterTrajExpect G s aSeq β₀ Nc r V (trajCondVar G s aSeq β₀ Nc r P₁ Ψ V) +
        iterTrajExpect G s aSeq β₀ Nc r V
          (trajCondVar G s aSeq β₀ Nc r P₂ (trajCondExpect G s aSeq β₀ Nc r P₁ Ψ V) V) := by
  have hM₁_c := (continuous_trajCondExpect G hs aSeq β₀ Nc r P₁ V hΨ).2
  have htow : trajCondExpect G s aSeq β₀ Nc r P₂ (trajCondExpect G s aSeq β₀ Nc r P₁ Ψ V) V =
      trajCondExpect G s aSeq β₀ Nc r P₂ Ψ V :=
    funext fun ω ↦ trajCondExpect_tower G hs aSeq β₀ Nc r P₁ P₂ hsub V hΨ ω
  rw [iterTrajExpect_trajCondVar_eq hs aSeq β₀ Nc r P₂ V hΨ,
    iterTrajExpect_trajCondVar_eq hs aSeq β₀ Nc r P₁ V hΨ,
    iterTrajExpect_trajCondVar_eq hs aSeq β₀ Nc r P₂ V hM₁_c, htow]
  ring

/-! ## Section 3 (`MRV3`). The variance of the ladder is a sum over its levels -/

/-- **`MRV3` (`martingaleLevelProj_zero_eq`).** At the level `0` (every link of the ladder is
    integrated) the level projection is the ladder's mean, at every trajectory. -/
theorem martingaleLevelProj_zero_eq {s : G → ℝ} (hs : Continuous s)
    (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (V : Link4D Nc → G) {Ψ : (TrajLink4D Nc r → G) → ℝ} (hΨ : Continuous Ψ)
    (ω : TrajLink4D Nc r → G) :
    martingaleLevelProj G s aSeq β₀ Nc r Ψ V 0 ω = iterTrajExpect G s aSeq β₀ Nc r V Ψ := by
  have hconst : trajCondExpect G s aSeq β₀ Nc r (levelAbovePred Nc r 0) Ψ V =
      fun _ ↦ trajCondExpect G s aSeq β₀ Nc r (levelAbovePred Nc r 0) Ψ V ω :=
    funext fun ω' ↦ trajCondExpect_congr_off G s aSeq β₀ Nc r (levelAbovePred Nc r 0) Ψ V
      (fun q hq ↦ absurd (Nat.zero_le q.1.1) hq)
  have hE := iterTrajExpect_trajCondExpect_eq hs aSeq β₀ Nc r (levelAbovePred Nc r 0) V hΨ
  rw [hconst, iterTrajExpect_const G hs aSeq β₀ Nc r V] at hE
  exact hE

/-- **`MRV3` (`martingaleLevelProj_top_eq`).** At the level `r` (no link of the ladder is
    integrated) the level projection is the function. -/
theorem martingaleLevelProj_top_eq {s : G → ℝ} (hs : Continuous s)
    (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (V : Link4D Nc → G) (Ψ : (TrajLink4D Nc r → G) → ℝ) (ω : TrajLink4D Nc r → G) :
    martingaleLevelProj G s aSeq β₀ Nc r Ψ V r ω = Ψ ω := by
  have hpatch : ∀ u_in : Subtype (levelAbovePred Nc r r) → G,
      patchTraj (levelAbovePred Nc r r) u_in ω = ω := fun u_in ↦
    funext fun q ↦
      patchTraj_of_neg (levelAbovePred Nc r r) u_in ω (Nat.not_le_of_lt q.1.isLt)
  have h1 : trajCondExpect G s aSeq β₀ Nc r (levelAbovePred Nc r r) Ψ V ω =
      trajCondExpect G s aSeq β₀ Nc r (levelAbovePred Nc r r) (fun _ ↦ Ψ ω) V ω := by
    unfold trajCondExpect
    simp only [hpatch]
  change trajCondExpect G s aSeq β₀ Nc r (levelAbovePred Nc r r) Ψ V ω = Ψ ω
  rw [h1]
  exact trajCondExpect_const G hs aSeq β₀ Nc r (levelAbovePred Nc r r) V ω (Ψ ω)

/-- **`MRV3` (`trajVar_eq_sum_levelAbove_trajCondVar`).** THE VARIANCE OF THE LADDER IS A SUM
    OVER ITS LEVELS: for every continuous function of the trajectory, its variance under the
    ladder's law is the sum over the levels `m < r` of the level terms. -/
theorem trajVar_eq_sum_levelAbove_trajCondVar {s : G → ℝ} (hs : Continuous s)
    (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (V : Link4D Nc → G) {Ψ : (TrajLink4D Nc r → G) → ℝ} (hΨ : Continuous Ψ) :
    trajVar G s aSeq β₀ Nc r V Ψ =
      ∑ m ∈ Finset.range r, levelCondVarMean G s aSeq β₀ Nc r V Ψ m := by
  have htel : ∀ k : ℕ,
      iterTrajExpect G s aSeq β₀ Nc r V
          (trajCondVar G s aSeq β₀ Nc r (levelAbovePred Nc r 0) Ψ V) =
        iterTrajExpect G s aSeq β₀ Nc r V
          (trajCondVar G s aSeq β₀ Nc r (levelAbovePred Nc r k) Ψ V) +
        ∑ m ∈ Finset.range k, levelCondVarMean G s aSeq β₀ Nc r V Ψ m := by
    intro k
    induction k with
    | zero => rw [Finset.sum_range_zero, add_zero]
    | succ k ih =>
      have hstep : iterTrajExpect G s aSeq β₀ Nc r V
            (trajCondVar G s aSeq β₀ Nc r (levelAbovePred Nc r k) Ψ V) =
          iterTrajExpect G s aSeq β₀ Nc r V
            (trajCondVar G s aSeq β₀ Nc r (levelAbovePred Nc r (k + 1)) Ψ V) +
          levelCondVarMean G s aSeq β₀ Nc r V Ψ k :=
        iterTrajExpect_trajCondVar_nested_eq hs aSeq β₀ Nc r
          (levelAbovePred Nc r (k + 1)) (levelAbovePred Nc r k)
          (fun q hq ↦ Nat.le_of_succ_le hq) V hΨ
      rw [Finset.sum_range_succ, ih, hstep]
      ring
  have h0 := trajVar_eq_add_trajCondVar hs aSeq β₀ Nc r (levelAbovePred Nc r 0) V hΨ
  have hM0 : trajCondExpect G s aSeq β₀ Nc r (levelAbovePred Nc r 0) Ψ V =
      fun _ ↦ iterTrajExpect G s aSeq β₀ Nc r V Ψ :=
    funext fun ω ↦ martingaleLevelProj_zero_eq hs aSeq β₀ Nc r V hΨ ω
  have hVarM0 : trajVar G s aSeq β₀ Nc r V
      (trajCondExpect G s aSeq β₀ Nc r (levelAbovePred Nc r 0) Ψ V) = 0 := by
    rw [hM0, trajVar_eq_sq_sub_sq hs aSeq β₀ Nc r V
        (continuous_const : Continuous fun _ : TrajLink4D Nc r → G ↦
          iterTrajExpect G s aSeq β₀ Nc r V Ψ),
      iterTrajExpect_const G hs aSeq β₀ Nc r V, iterTrajExpect_const G hs aSeq β₀ Nc r V,
      sub_self]
  have hVarr : iterTrajExpect G s aSeq β₀ Nc r V
      (trajCondVar G s aSeq β₀ Nc r (levelAbovePred Nc r r) Ψ V) = 0 := by
    have hfun : trajCondVar G s aSeq β₀ Nc r (levelAbovePred Nc r r) Ψ V =
        fun _ ↦ (0 : ℝ) := by
      funext ω
      have h1 : trajCondExpect G s aSeq β₀ Nc r (levelAbovePred Nc r r)
          (fun ω' ↦ Ψ ω' ^ 2) V ω = Ψ ω ^ 2 :=
        martingaleLevelProj_top_eq hs aSeq β₀ Nc r V (fun ω' ↦ Ψ ω' ^ 2) ω
      have h2 : trajCondExpect G s aSeq β₀ Nc r (levelAbovePred Nc r r) Ψ V ω = Ψ ω :=
        martingaleLevelProj_top_eq hs aSeq β₀ Nc r V Ψ ω
      change trajCondExpect G s aSeq β₀ Nc r (levelAbovePred Nc r r)
          (fun ω' ↦ Ψ ω' ^ 2) V ω -
        trajCondExpect G s aSeq β₀ Nc r (levelAbovePred Nc r r) Ψ V ω ^ 2 = 0
      rw [h1, h2, sub_self]
    rw [hfun, iterTrajExpect_const G hs aSeq β₀ Nc r V 0]
  rw [h0, hVarM0, add_zero, htel r, hVarr, zero_add]

/-- **`MRV3` (`levelCondVarMean_nonneg`).** Every level term is nonnegative. -/
theorem levelCondVarMean_nonneg {s : G → ℝ} (hs : Continuous s)
    (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (V : Link4D Nc → G) {Ψ : (TrajLink4D Nc r → G) → ℝ} (hΨ : Continuous Ψ) (m : ℕ) :
    0 ≤ levelCondVarMean G s aSeq β₀ Nc r V Ψ m := by
  have hM_c : Continuous (martingaleLevelProj G s aSeq β₀ Nc r Ψ V (m + 1)) :=
    (continuous_trajCondExpect G hs aSeq β₀ Nc r (levelAbovePred Nc r (m + 1)) V hΨ).2
  exact iterTrajExpect_nonneg_of_nonneg hs aSeq β₀ Nc r V fun ω ↦
    trajCondVar_nonneg hs aSeq β₀ Nc r (levelAbovePred Nc r m) V hM_c ω

/-! ## Section 4 (`MRV4`). The second difference along two moves, level by level -/

/-- **`MRV4` (`continuous_trajFirstDiff`).** The first difference of the ladder's exponent
    along a continuous move of the trajectory is continuous. -/
theorem continuous_trajFirstDiff {s : G → ℝ} (hs : Continuous s)
    (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    {T : (TrajLink4D Nc r → G) → (TrajLink4D Nc r → G)} (hT : Continuous T)
    (V V' : Link4D Nc → G) :
    Continuous (trajFirstDiff G s aSeq β₀ Nc r T V V') :=
  ((continuous_iterTrajBoltzmann G hs aSeq β₀ Nc r V).log fun ω ↦
      (iterTrajBoltzmann_pos G hs aSeq β₀ Nc r V ω).ne').sub
    (((continuous_iterTrajBoltzmann G hs aSeq β₀ Nc r V').comp hT).log fun ω ↦
      (iterTrajBoltzmann_pos G hs aSeq β₀ Nc r V' (T ω)).ne')

/-- **`MRV4`
    (`neg_log_iterStapledBoltzmann4D_secondDifference_le_mean_sub_martingaleVarSum`).** THE
    SECOND DIFFERENCE OF THE EFFECTIVE ACTION ALONG TWO MOVES, LEVEL BY LEVEL: for two
    continuous Haar-preserving moves of the trajectory whose first differences are at most `1`
    in absolute value, the second difference is at most the two means minus a fifth of the sum
    over the levels of the two level terms. -/
theorem neg_log_iterStapledBoltzmann4D_secondDifference_le_mean_sub_martingaleVarSum
    {s : G → ℝ} (hs : Continuous s)
    (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    {Tp Tm : (TrajLink4D Nc r → G) → (TrajLink4D Nc r → G)}
    (hTpc : Continuous Tp) (hTmc : Continuous Tm)
    (hTp : MeasurePreserving Tp (trajHaar4D G Nc r) (trajHaar4D G Nc r))
    (hTm : MeasurePreserving Tm (trajHaar4D G Nc r) (trajHaar4D G Nc r))
    (V Vp Vm : Link4D Nc → G)
    (hp1 : ∀ ω, |trajFirstDiff G s aSeq β₀ Nc r Tp V Vp ω| ≤ 1)
    (hm1 : ∀ ω, |trajFirstDiff G s aSeq β₀ Nc r Tm V Vm ω| ≤ 1) :
    -Real.log (iterStapledBoltzmann4D G s aSeq β₀ Nc r Vp) +
          -Real.log (iterStapledBoltzmann4D G s aSeq β₀ Nc r Vm) -
        2 * -Real.log (iterStapledBoltzmann4D G s aSeq β₀ Nc r V) ≤
      iterTrajExpect G s aSeq β₀ Nc r V (trajFirstDiff G s aSeq β₀ Nc r Tp V Vp) +
          iterTrajExpect G s aSeq β₀ Nc r V (trajFirstDiff G s aSeq β₀ Nc r Tm V Vm) -
        (∑ m ∈ Finset.range r,
          (levelCondVarMean G s aSeq β₀ Nc r V (trajFirstDiff G s aSeq β₀ Nc r Tp V Vp) m +
            levelCondVarMean G s aSeq β₀ Nc r V
              (trajFirstDiff G s aSeq β₀ Nc r Tm V Vm) m)) / 5 := by
  have hDpc := continuous_trajFirstDiff hs aSeq β₀ Nc r hTpc V Vp
  have hDmc := continuous_trajFirstDiff hs aSeq β₀ Nc r hTmc V Vm
  have hmain := neg_log_iterStapledBoltzmann4D_secondDifference_le_mean_sub_var G hs aSeq β₀
    Nc r V Vp Vm hTp hTm hp1 hm1
  rw [trajVar_eq_sum_levelAbove_trajCondVar hs aSeq β₀ Nc r V hDpc,
    trajVar_eq_sum_levelAbove_trajCondVar hs aSeq β₀ Nc r V hDmc,
    ← Finset.sum_add_distrib] at hmain
  exact hmain

/-- **`MRV4`
    (`neg_log_iterStapledBoltzmann4D_secondDifference_le_mean_sub_sharp_martingaleVarSum`).**
    THE SAME WITH THE CONSTANT `1/2 - δ` (root 1028): for first differences at most `δ ≤ 1/2`
    in absolute value. -/
theorem neg_log_iterStapledBoltzmann4D_secondDifference_le_mean_sub_sharp_martingaleVarSum
    {s : G → ℝ} (hs : Continuous s)
    (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    {Tp Tm : (TrajLink4D Nc r → G) → (TrajLink4D Nc r → G)}
    (hTpc : Continuous Tp) (hTmc : Continuous Tm)
    (hTp : MeasurePreserving Tp (trajHaar4D G Nc r) (trajHaar4D G Nc r))
    (hTm : MeasurePreserving Tm (trajHaar4D G Nc r) (trajHaar4D G Nc r))
    (V Vp Vm : Link4D Nc → G) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2)
    (hp : ∀ ω, |trajFirstDiff G s aSeq β₀ Nc r Tp V Vp ω| ≤ δ)
    (hm : ∀ ω, |trajFirstDiff G s aSeq β₀ Nc r Tm V Vm ω| ≤ δ) :
    -Real.log (iterStapledBoltzmann4D G s aSeq β₀ Nc r Vp) +
          -Real.log (iterStapledBoltzmann4D G s aSeq β₀ Nc r Vm) -
        2 * -Real.log (iterStapledBoltzmann4D G s aSeq β₀ Nc r V) ≤
      iterTrajExpect G s aSeq β₀ Nc r V (trajFirstDiff G s aSeq β₀ Nc r Tp V Vp) +
          iterTrajExpect G s aSeq β₀ Nc r V (trajFirstDiff G s aSeq β₀ Nc r Tm V Vm) -
        (1 / 2 - δ) * ∑ m ∈ Finset.range r,
          (levelCondVarMean G s aSeq β₀ Nc r V (trajFirstDiff G s aSeq β₀ Nc r Tp V Vp) m +
            levelCondVarMean G s aSeq β₀ Nc r V
              (trajFirstDiff G s aSeq β₀ Nc r Tm V Vm) m) := by
  have hDpc := continuous_trajFirstDiff hs aSeq β₀ Nc r hTpc V Vp
  have hDmc := continuous_trajFirstDiff hs aSeq β₀ Nc r hTmc V Vm
  have hmain := neg_log_iterTrajPartition_secondDifference_le_mean_sub_sharp_var G hs aSeq β₀
    Nc r V Vp Vm hTp hTm hδ0 hδ hp hm
  rw [iterTrajPartition_eq_iterStapledBoltzmann4D G hs aSeq β₀ Nc r Vp,
    iterTrajPartition_eq_iterStapledBoltzmann4D G hs aSeq β₀ Nc r Vm,
    iterTrajPartition_eq_iterStapledBoltzmann4D G hs aSeq β₀ Nc r V,
    trajVar_eq_sum_levelAbove_trajCondVar hs aSeq β₀ Nc r V hDpc,
    trajVar_eq_sum_levelAbove_trajCondVar hs aSeq β₀ Nc r V hDmc,
    ← Finset.sum_add_distrib] at hmain
  exact hmain

/-! ## Section 5 (`MRV5`). The capacity of the level sum, and the weld on active levels -/

/-- **`MRV5` (`sum_levelCondVarMean_le_sq`).** THE CAPACITY OF THE LEVEL SUM: the level terms
    of a continuous function bounded by `B` in absolute value sum to at most `B ^ 2`. -/
theorem sum_levelCondVarMean_le_sq {s : G → ℝ} (hs : Continuous s)
    (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (V : Link4D Nc → G) {Ψ : (TrajLink4D Nc r → G) → ℝ} (hΨ : Continuous Ψ) {B : ℝ}
    (hB : ∀ ω, |Ψ ω| ≤ B) :
    ∑ m ∈ Finset.range r, levelCondVarMean G s aSeq β₀ Nc r V Ψ m ≤ B ^ 2 := by
  rw [← trajVar_eq_sum_levelAbove_trajCondVar hs aSeq β₀ Nc r V hΨ,
    trajVar_eq_sq_sub_sq hs aSeq β₀ Nc r V hΨ]
  have hc0 : Continuous fun ω : TrajLink4D Nc r → G ↦ Ψ ω ^ 2 := hΨ.pow 2
  have hsq : ∀ ω : TrajLink4D Nc r → G, |Ψ ω ^ 2| ≤ B ^ 2 := fun ω ↦ by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hB ω) 2
  have h1 := abs_iterTrajExpect_le G hs aSeq β₀ Nc r V hc0 hsq
  have h2 := (le_abs_self _).trans h1
  nlinarith [sq_nonneg (iterTrajExpect G s aSeq β₀ Nc r V Ψ)]

/-- **`MRV5`
    (`neg_log_iterStapledBoltzmann4D_secondDifference_le_mean_sub_activeLevels`).** THE WELD ON
    ACTIVE LEVELS: on any set of levels below `r`, the second difference along two moves is at
    most the two means minus a fifth of the sum of the two level terms over the set. -/
theorem neg_log_iterStapledBoltzmann4D_secondDifference_le_mean_sub_activeLevels
    {s : G → ℝ} (hs : Continuous s)
    (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    {Tp Tm : (TrajLink4D Nc r → G) → (TrajLink4D Nc r → G)}
    (hTpc : Continuous Tp) (hTmc : Continuous Tm)
    (hTp : MeasurePreserving Tp (trajHaar4D G Nc r) (trajHaar4D G Nc r))
    (hTm : MeasurePreserving Tm (trajHaar4D G Nc r) (trajHaar4D G Nc r))
    (V Vp Vm : Link4D Nc → G)
    (hp1 : ∀ ω, |trajFirstDiff G s aSeq β₀ Nc r Tp V Vp ω| ≤ 1)
    (hm1 : ∀ ω, |trajFirstDiff G s aSeq β₀ Nc r Tm V Vm ω| ≤ 1)
    (S_act : Finset ℕ) (hS_sub : S_act ⊆ Finset.range r) :
    -Real.log (iterStapledBoltzmann4D G s aSeq β₀ Nc r Vp) +
          -Real.log (iterStapledBoltzmann4D G s aSeq β₀ Nc r Vm) -
        2 * -Real.log (iterStapledBoltzmann4D G s aSeq β₀ Nc r V) ≤
      iterTrajExpect G s aSeq β₀ Nc r V (trajFirstDiff G s aSeq β₀ Nc r Tp V Vp) +
          iterTrajExpect G s aSeq β₀ Nc r V (trajFirstDiff G s aSeq β₀ Nc r Tm V Vm) -
        (∑ m ∈ S_act,
          (levelCondVarMean G s aSeq β₀ Nc r V (trajFirstDiff G s aSeq β₀ Nc r Tp V Vp) m +
            levelCondVarMean G s aSeq β₀ Nc r V
              (trajFirstDiff G s aSeq β₀ Nc r Tm V Vm) m)) / 5 := by
  have hDpc := continuous_trajFirstDiff hs aSeq β₀ Nc r hTpc V Vp
  have hDmc := continuous_trajFirstDiff hs aSeq β₀ Nc r hTmc V Vm
  have hmain := neg_log_iterStapledBoltzmann4D_secondDifference_le_mean_sub_martingaleVarSum
    hs aSeq β₀ Nc r hTpc hTmc hTp hTm V Vp Vm hp1 hm1
  have hsub := Finset.sum_le_sum_of_subset_of_nonneg hS_sub
    (f := fun m ↦
      levelCondVarMean G s aSeq β₀ Nc r V (trajFirstDiff G s aSeq β₀ Nc r Tp V Vp) m +
        levelCondVarMean G s aSeq β₀ Nc r V (trajFirstDiff G s aSeq β₀ Nc r Tm V Vm) m)
    (fun m _ _ ↦ add_nonneg (levelCondVarMean_nonneg hs aSeq β₀ Nc r V hDpc m)
      (levelCondVarMean_nonneg hs aSeq β₀ Nc r V hDmc m))
  linarith

/-- **`MRV5` (`sum_activeLevels_floors_le_two`).** THE CAPACITY OF THE WELD: for first
    differences at most `1` in absolute value, the two level terms summed over any set of
    levels below `r` are at most `2`. -/
theorem sum_activeLevels_floors_le_two {s : G → ℝ} (hs : Continuous s)
    (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    {Tp Tm : (TrajLink4D Nc r → G) → (TrajLink4D Nc r → G)}
    (hTpc : Continuous Tp) (hTmc : Continuous Tm)
    (V Vp Vm : Link4D Nc → G)
    (hp1 : ∀ ω, |trajFirstDiff G s aSeq β₀ Nc r Tp V Vp ω| ≤ 1)
    (hm1 : ∀ ω, |trajFirstDiff G s aSeq β₀ Nc r Tm V Vm ω| ≤ 1)
    (S_act : Finset ℕ) (hS_sub : S_act ⊆ Finset.range r) :
    ∑ m ∈ S_act,
        (levelCondVarMean G s aSeq β₀ Nc r V (trajFirstDiff G s aSeq β₀ Nc r Tp V Vp) m +
          levelCondVarMean G s aSeq β₀ Nc r V (trajFirstDiff G s aSeq β₀ Nc r Tm V Vm) m) ≤
      2 := by
  have hDpc := continuous_trajFirstDiff hs aSeq β₀ Nc r hTpc V Vp
  have hDmc := continuous_trajFirstDiff hs aSeq β₀ Nc r hTmc V Vm
  have hsub := Finset.sum_le_sum_of_subset_of_nonneg hS_sub
    (f := fun m ↦
      levelCondVarMean G s aSeq β₀ Nc r V (trajFirstDiff G s aSeq β₀ Nc r Tp V Vp) m +
        levelCondVarMean G s aSeq β₀ Nc r V (trajFirstDiff G s aSeq β₀ Nc r Tm V Vm) m)
    (fun m _ _ ↦ add_nonneg (levelCondVarMean_nonneg hs aSeq β₀ Nc r V hDpc m)
      (levelCondVarMean_nonneg hs aSeq β₀ Nc r V hDmc m))
  have hp := sum_levelCondVarMean_le_sq hs aSeq β₀ Nc r V hDpc hp1
  have hm := sum_levelCondVarMean_le_sq hs aSeq β₀ Nc r V hDmc hm1
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsub
  rw [one_pow] at hp hm
  rw [Finset.sum_add_distrib]
  linarith

/-- **`MRV5` (`multiOctave_additive_stiffness_descent_across_ceiling`).** THE WELD ACROSS A
    CEILING, FROM FLOORS OF THE LEVEL TERMS: if the two means of the first differences sum to
    at most `κ_top ≤ B`, and on a set of levels of size at least `⌈(B - κ_lo) / δ_oct⌉` the two
    level terms sum to at least `5 δ_oct`, the second difference is at most `κ_lo`. -/
theorem multiOctave_additive_stiffness_descent_across_ceiling
    {s : G → ℝ} (hs : Continuous s)
    (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    {Tp Tm : (TrajLink4D Nc r → G) → (TrajLink4D Nc r → G)}
    (hTpc : Continuous Tp) (hTmc : Continuous Tm)
    (hTp : MeasurePreserving Tp (trajHaar4D G Nc r) (trajHaar4D G Nc r))
    (hTm : MeasurePreserving Tm (trajHaar4D G Nc r) (trajHaar4D G Nc r))
    (V Vp Vm : Link4D Nc → G)
    (hp1 : ∀ ω, |trajFirstDiff G s aSeq β₀ Nc r Tp V Vp ω| ≤ 1)
    (hm1 : ∀ ω, |trajFirstDiff G s aSeq β₀ Nc r Tm V Vm ω| ≤ 1)
    {B κ_lo κ_top δ_oct : ℝ} (hδ_pos : 0 < δ_oct) (hκB : κ_top ≤ B)
    (hmean_top :
      iterTrajExpect G s aSeq β₀ Nc r V (trajFirstDiff G s aSeq β₀ Nc r Tp V Vp) +
        iterTrajExpect G s aSeq β₀ Nc r V (trajFirstDiff G s aSeq β₀ Nc r Tm V Vm) ≤ κ_top)
    (S_act : Finset ℕ) (hS_sub : S_act ⊆ Finset.range r)
    (hJ_band : Nat.ceil ((B - κ_lo) / δ_oct) ≤ S_act.card)
    (hoct : ∀ m ∈ S_act,
      5 * δ_oct ≤
        levelCondVarMean G s aSeq β₀ Nc r V (trajFirstDiff G s aSeq β₀ Nc r Tp V Vp) m +
          levelCondVarMean G s aSeq β₀ Nc r V (trajFirstDiff G s aSeq β₀ Nc r Tm V Vm) m) :
    -Real.log (iterStapledBoltzmann4D G s aSeq β₀ Nc r Vp) +
          -Real.log (iterStapledBoltzmann4D G s aSeq β₀ Nc r Vm) -
        2 * -Real.log (iterStapledBoltzmann4D G s aSeq β₀ Nc r V) ≤ κ_lo := by
  have hact := neg_log_iterStapledBoltzmann4D_secondDifference_le_mean_sub_activeLevels
    hs aSeq β₀ Nc r hTpc hTmc hTp hTm V Vp Vm hp1 hm1 S_act hS_sub
  have hfloor : (S_act.card : ℝ) * (5 * δ_oct) ≤
      ∑ m ∈ S_act,
        (levelCondVarMean G s aSeq β₀ Nc r V (trajFirstDiff G s aSeq β₀ Nc r Tp V Vp) m +
          levelCondVarMean G s aSeq β₀ Nc r V
            (trajFirstDiff G s aSeq β₀ Nc r Tm V Vm) m) := by
    have h := Finset.card_nsmul_le_sum S_act
      (fun m ↦
        levelCondVarMean G s aSeq β₀ Nc r V (trajFirstDiff G s aSeq β₀ Nc r Tp V Vp) m +
          levelCondVarMean G s aSeq β₀ Nc r V (trajFirstDiff G s aSeq β₀ Nc r Tm V Vm) m)
      (5 * δ_oct) hoct
    rwa [nsmul_eq_mul] at h
  have hceil : (B - κ_lo) / δ_oct ≤ (S_act.card : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hJ_band)
  have hmul : B - κ_lo ≤ (S_act.card : ℝ) * δ_oct := (div_le_iff₀ hδ_pos).mp hceil
  linarith

/-- **`MRV5` (`card_activeOctaves_mul_drop_le_two_fifths`).** THE HEIGHT A CEILING CAN HAVE:
    under the floors of the weld across a ceiling, the number of active levels times the drop
    `δ_oct` is at most `2/5`. -/
theorem card_activeOctaves_mul_drop_le_two_fifths
    {s : G → ℝ} (hs : Continuous s)
    (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    {Tp Tm : (TrajLink4D Nc r → G) → (TrajLink4D Nc r → G)}
    (hTpc : Continuous Tp) (hTmc : Continuous Tm)
    (V Vp Vm : Link4D Nc → G)
    (hp1 : ∀ ω, |trajFirstDiff G s aSeq β₀ Nc r Tp V Vp ω| ≤ 1)
    (hm1 : ∀ ω, |trajFirstDiff G s aSeq β₀ Nc r Tm V Vm ω| ≤ 1)
    {δ_oct : ℝ} (S_act : Finset ℕ) (hS_sub : S_act ⊆ Finset.range r)
    (hoct : ∀ m ∈ S_act,
      5 * δ_oct ≤
        levelCondVarMean G s aSeq β₀ Nc r V (trajFirstDiff G s aSeq β₀ Nc r Tp V Vp) m +
          levelCondVarMean G s aSeq β₀ Nc r V (trajFirstDiff G s aSeq β₀ Nc r Tm V Vm) m) :
    (S_act.card : ℝ) * δ_oct ≤ 2 / 5 := by
  have hcap := sum_activeLevels_floors_le_two hs aSeq β₀ Nc r hTpc hTmc V Vp Vm hp1 hm1
    S_act hS_sub
  have h := Finset.card_nsmul_le_sum S_act
    (fun m ↦
      levelCondVarMean G s aSeq β₀ Nc r V (trajFirstDiff G s aSeq β₀ Nc r Tp V Vp) m +
        levelCondVarMean G s aSeq β₀ Nc r V (trajFirstDiff G s aSeq β₀ Nc r Tm V Vm) m)
    (5 * δ_oct) hoct
  rw [nsmul_eq_mul] at h
  linarith

end GeneralGroup

/-- **`MRV5` (`doubling_recursion_linear_growth`).** A BED ON SEQUENCES: the recursion
    `κ ↦ 2 κ - δ` started at `B > δ` grows at least linearly, `B + r (B - δ)` after `r` steps. -/
theorem doubling_recursion_linear_growth {B δ : ℝ} (hB : δ < B) :
    ∀ r : ℕ, B + (r : ℝ) * (B - δ) ≤ ((fun κ : ℝ ↦ 2 * κ - δ)^[r]) B
  | 0 => by simp
  | r + 1 => by
    rw [Function.iterate_succ_apply']
    have ih := doubling_recursion_linear_growth hB r
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg r : (0 : ℝ) ≤ (r : ℝ)) (sub_pos.mpr hB).le]

end

end Aperanton.MultiRungTrajectoryCoMovingLiftAndMartingaleVarianceSum4D
