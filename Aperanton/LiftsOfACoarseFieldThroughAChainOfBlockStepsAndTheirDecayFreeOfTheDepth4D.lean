/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.EnergyIdentityOfAChainClosesInWeightedNormsAtASlopeFreeOfTheDepth4D
import Aperanton.CrossingLiftIsAnExactRightInverseOfTheStapledAverageWithFourTimesTheCurlForm4D
import Aperanton.LandauGaugeOfALinkFieldAndItsGradientsFromItsCurlsAndItsMaxwellCurrent4D
/-!
# The lifts of a coarse field through a chain of block steps and their decay, free of the depth

Namespace `Aperanton.LiftsOfACoarseFieldThroughAChainOfBlockStepsAndTheirDecayFreeOfTheDepth4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`LevelChain`, `chain_weighted_bounds`, `slopeCap`, `chainConst` (root 2773): a chain of
currents and potentials through `J` levels, its bounds in weighted norms at every depth, the
largest slope and the constant at sharpnesses in `[amin, amax]`; `distWeight`,
`slopedWeights_distWeight` (root 2771): the exponentials of the distance to the corner above a
coarse site; `iterBlockSchurForm4D` (root 872): the form of `J` block steps; `polarOf` (root
2516): the polar of a form; `singleLink`: the field with one value at one link; `PotChain`,
`IsPotential`, `exists_adjoint_field`, `exists_normal_solution` (root 2499); `crossLift` (root
2590): an exact right inverse of the stapled average that keeps the closed fields closed;
`maxwellCur_le_current_real` (root 2764): a current of the form from below by the Maxwell
current of its potential; `gaugedPot` (root 2668).

## What it proves

1. `exists_linear_minimiser`: the point of minimum of `a |v - S u|² + |L u|²` over `u` as a linear
   function of `v`, for linear maps `S`, `L` of real fields and `a > 0`.
2. `exists_linear_levelChain`: ABOVE EVERY COARSE FIELD `X` STANDS A CHAIN, LINEAR IN `X`:
   linear maps `H i`, `U i` with `U 0 X = X` and `LevelChain Nc J aSeq (H · X) (U · X)`, for
   positive sharpnesses at every depth `J`.
3. `exists_isPotential_of_levelChain`: the potential of a level is the potential of its current
   under the form of the steps below the level.
4. `lift_three_sizes`: THE THREE SIZES OF THE LIFT THROUGH `m` STEPS, at every depth `J ≥ m`
   of the chain: with `u` the potential of the level `m` in the gauge of the lifts and
   `C = chainConst amin amax`, the curl form of `u` is at most `C |X|²`,
   `|u|² ≤ 4 ^ m C |X|²`, and `4 ^ m` times the squared norm of the Maxwell current of `u` at
   most `C |X|² / curlTowerConst²`.
5. `link_chain_decay`: THE CURRENTS AND THE LIFTS OF ONE COARSE LINK DECAY: at the level `i`
   and at the distance `δ` in the unit of the coarsest box the current is at most
   `2 ^ (-i) √C exp (- γ δ / 2)` and the potential at most `2 ^ i √C exp (- γ δ / 2)`,
   `γ = slopeCap amin amax`.
6. `abs_polarOf_iterBlockSchurForm4D_singleLink_le`: THE KERNEL OF THE FORM OF `J` BLOCK STEPS
   DECAYS AT A RATE FREE OF `J`: the polar of the form at two single links at the distance `d`
   is at most `√C exp (- γ d / 2)`, for every box, every depth `J ≥ 1` and every sequence of
   sharpnesses in `[amin, amax]`.

## The row

Root 2499 has a chain of potentials for every current that annihilates the closed fields; root 2588
the size of a pull through a chain; root 2764 a current from below by the Maxwell current of its
potential; root 2773 the weighted bounds of a chain. Here the chain is built above every coarse
field, linear in it, and the bounds are read at one link: the decay in the distance.

## The constants at the values the hypotheses force

At `amin = 1 / 2`, `amax = 2`: `γ = 1 / (9 · 10 ^ 10)` and `√C = 2.3 · 10 ^ 8`. IT IS COMPARED
WITH the sum over the links of the coarsest box: the kernel has row sums at most a fixed
number, free of the box and of the depth. In the third order of the next level the factor
`2 ^ (- m)` of the lifts through `m` steps stands against powers of `m` and of these numbers,
and `m` is chosen after them.

## The controls

`J = 1`: the form of one block step above the curl form. `m = 0`: the lift is the field itself up to
the gauge. A gradient `X`: the current is zero and the lifts are gradients.

## The field it works towards

The member of the order three and the form of the class of a level at the next level (the plan
page of the wall, sections 24.82 and 24.83): the third derivative of the weight of a level
along the lifts of three coarse links, by root 2766 near and by the decay far; for the chart
modulus of the weight of every level (the ingredient (iii-a) of root 845) through
`su2_chartModulusOfLevelWeights` (root 2727), for the first clause of
`CoverAnnulusOrdersLayer2AHyp` (root 2371), the second premise of
`complete_of_cold_schedule_and_annulus_orders` (root 2374). The statement 6 is the member of
the decay of the classical clause of a level.

## The names it supplies

`inner_eq_mul`; `linkPair_eq_sum`; `curlPair_eq_sum`; `eq_of_sum_mul_eq`;
`exists_linear_adjoint`; `exists_linear_minimiser`; `exists_linear_chain`; `curlPair_of_closed`;
`closedNull_levels`; `exists_linear_levelChain`; `exists_potChain_of_levelChain`;
`exists_isPotential_of_levelChain`; `lift_three_sizes`; `wNormSq_single`;
`distWeight_zero_self`; `weight_mul_sq_le_wNormSq`; `abs_le_of_exp_mul_sq_le`;
`link_chain_decay`; `singleLink_one_eq_single`; `linkPair_single_one`;
`abs_polarOf_iterBlockSchurForm4D_singleLink_le`.

## The domain of the statements

Every four-dimensional coarsest box with sides at least one; real link fields; sharpnesses in
`[amin, amax]` with `amin > 0`; the depth `J ≥ 1` in 4 to 6; in 4 a number `t > 10533 amax`.
-/

set_option autoImplicit false

namespace Aperanton.LiftsOfACoarseFieldThroughAChainOfBlockStepsAndTheirDecayFreeOfTheDepth4D

open Filter Set Topology MeasureTheory Finset
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D
open Aperanton.LadderStepMidpointCoerciveEffectiveWeight4D
open Aperanton.LadderStepKeepsTheSplitFormOfTheEffectiveWeightAndAddsTheCompliances4D
open Aperanton.SecondDifferenceOfTheRegionalFreeEnergyFromBelowByTheSplitValueAtAnyLift4D
open Aperanton.SecondDifferenceOfTheRegionalFreeEnergyFromBelowByTheFormOfTheBlockStep4D
open Aperanton.SplitFormThroughTheStapledAverageFromBelowByTheCoarseParallelForm4D
open Aperanton.SixteenOffsetAverageContractsTheLinkNormModuloACoarseGradient4D
open Aperanton.TwoHypothesesOfTheLadderStepForTheSixteenOffsetReadingsAtEveryLevel4D
open Aperanton.CurlBoundOfTheIteratedStapledAverageFromItsContractionModuloGradients4D

noncomputable section

open Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.UVMultiscalePolymerDescent4D (scaleBox4D)
open Aperanton.UVCurvedFibreAndCoarseCumulant4D (siteInfDist siteInfDist_self)
open Aperanton.GaugeFormSchurComplementAndTrilinearCochainBlockStep4D (latticeGrad4D)
open Aperanton.MultiscaleSchurFormRecursionAndCurvedTrilinearStageStep4D
  (iterBlockSchurForm4D iterBlockSchurForm4D_nonneg_gauge_inv_and_upper_le)
open Aperanton.SecondDifferenceOfTheRegionalFreeEnergyFromBelowByTheSplitValueAtAnyLift4D
  (linkNormSq)
open Aperanton.SplitFormThroughTheStapledAverageFromBelowByTheCoarseParallelForm4D
  (coarseCurlForm)
open Aperanton.CurlBoundOfTheIteratedStapledAverageFromItsContractionModuloGradients4D
  (stapAvg)
open Aperanton.PotentialOfACurrentUnderTheFormOfJBlockStepsWithTheSumOfTheCompliances4D
  (linkPair curlPair IsPull ClosedNull IsPotential PotChain l2Map curlMapLin stapMapLin
    exists_adjoint_field exists_normal_solution isPotential_of_potChain closedNull_of_isPull)
open Aperanton.CrossingLiftIsAnExactRightInverseOfTheStapledAverageWithFourTimesTheCurlForm4D
  (crossLift stapAvg_crossLift coarseCurlForm_crossLift)
open Aperanton.ExactLawOfThePullInWeightedNorms4D (wNormSq wNormSq_one)
open Aperanton.LocalEnergyIdentityOfAChainOfPotentials4D (wCurlSq_one)
open Aperanton.PairingOfACurrentWithThePotentialOfAnotherAndItsLocalTermsAtASeparation4D
  (singleLink)
open Aperanton.FormOfJBlockStepsSatisfiesTheParallelogramLawAndTheEquationOfAPotential4D
  (polarOf polarOf_eq_linkPair_of_isPotential paraLaw_iterBlockSchurForm4D)
open Aperanton.PotentialsOfAChainInTheGaugeOfTheLifts4D (gaugeSeq gaugedPot wCurlSq_gaugedPot)
open Aperanton.SquaredNormOfTheMaxwellCurrentIsTheSumOfTheSquaredDifferencesOfItsCurls4D
  (maxwellCur)
open Aperanton.LandauGaugeOfALinkFieldAndItsGradientsFromItsCurlsAndItsMaxwellCurrent4D
  (maxwellCur_sub_latticeGrad curlTowerConst curlTowerConst_pos maxwellCur_le_current_real)
open Aperanton.CurlsAndNormsOfThePotentialsOfAChainAtEveryLevelInWeightedNorms4D
open Aperanton.EnergyIdentityOfAChainClosesInWeightedNormsAtASlopeFreeOfTheDepth4D

open scoped BigOperators
open scoped InnerProductSpace

/-! ## Section 1. Linear choices of the solutions of the normal equations -/

theorem inner_eq_mul (x y : ℝ) : ⟪x, y⟫_ℝ = x * y := by
  simp only [RCLike.inner_apply, conj_trivial]
  ring

theorem linkPair_eq_sum {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (h Y : Link4D N → ℝ) :
    linkPair h Y = ∑ ℓ, h ℓ * Y ℓ := by
  unfold linkPair
  exact Finset.sum_congr rfl fun ℓ _ ↦ inner_eq_mul _ _

theorem curlPair_eq_sum {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (u Y : Link4D N → ℝ) :
    curlPair u Y = ∑ P, linPlaqCurl u P * linPlaqCurl Y P := by
  unfold curlPair
  exact Finset.sum_congr rfl fun P _ ↦ inner_eq_mul _ _

theorem eq_of_sum_mul_eq {ι : Type*} [Fintype ι] {h h' : ι → ℝ}
    (H : ∀ Y : ι → ℝ, ∑ i, h i * Y i = ∑ i, h' i * Y i) : h = h' := by
  classical
  funext i
  have h1 := H (Pi.single i 1)
  simpa [Pi.single_apply] using h1

/-- The adjoint of a linear map of real fields, as a linear map. -/
theorem exists_linear_adjoint {ι κ : Type*} [Fintype ι] [Fintype κ]
    (L : (ι → ℝ) →ₗ[ℝ] (κ → ℝ)) :
    ∃ A : (κ → ℝ) →ₗ[ℝ] (ι → ℝ), ∀ (z : κ → ℝ) (Y : ι → ℝ),
      ∑ i, A z i * Y i = ∑ k, z k * L Y k := by
  refine ⟨(WithLp.linearEquiv 2 ℝ (ι → ℝ)).toLinearMap ∘ₗ LinearMap.adjoint (l2Map L) ∘ₗ
    (WithLp.linearEquiv 2 ℝ (κ → ℝ)).symm.toLinearMap, fun z Y ↦ ?_⟩
  have h1 := LinearMap.adjoint_inner_left (l2Map L) (WithLp.toLp 2 Y) (WithLp.toLp 2 z)
  rw [PiLp.inner_apply, PiLp.inner_apply] at h1
  simp only [inner_eq_mul] at h1
  exact h1

/-- **A LINEAR CHOICE OF THE POINT OF MINIMUM** of `a |v - S u|² + |L u|²` over `u`: a linear map
    `T` with the equation of the minimum at every `v`. -/
theorem exists_linear_minimiser {ι κ lam : Type*} [Finite ι] [Fintype κ] [Fintype lam]
    (S : (ι → ℝ) →ₗ[ℝ] (lam → ℝ)) (L : (ι → ℝ) →ₗ[ℝ] (κ → ℝ)) {a : ℝ} (ha : 0 < a) :
    ∃ T : (lam → ℝ) →ₗ[ℝ] (ι → ℝ), ∀ (v : lam → ℝ) (Y : ι → ℝ),
      ∑ l, a * ((v l - S (T v) l) * S Y l) = ∑ k, L (T v) k * L Y k := by
  classical
  cases nonempty_fintype ι
  let Φ : (ι → ℝ) → (ι → ℝ) →ₗ[ℝ] ℝ := fun Y ↦
    { toFun := fun u ↦ ∑ l, a * (S u l * S Y l) + ∑ k, L u k * L Y k
      map_add' := fun u w ↦ by
        simp only [map_add, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
        ring
      map_smul' := fun c u ↦ by
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add,
          Finset.mul_sum]
        congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring }
  have hΦ : ∀ Y u, Φ Y u = ∑ l, a * (S u l * S Y l) + ∑ k, L u k * L Y k := fun _ _ ↦ rfl
  have hpt : ∀ v : lam → ℝ, ∃ u : ι → ℝ, ∀ Y : ι → ℝ, ∑ l, a * (v l * S Y l) = Φ Y u := by
    intro v
    obtain ⟨h, hh⟩ := exists_adjoint_field S (fun l ↦ a * v l)
    let M : (ι → ℝ) →ₗ[ℝ] (lam ⊕ κ → ℝ) :=
      { toFun := fun Y ↦ Sum.elim (fun l ↦ √a * S Y l) (fun k ↦ L Y k)
        map_add' := fun Y Z ↦ by
          funext s
          cases s with
          | inl l => simp [mul_add]
          | inr k => simp
        map_smul' := fun c Y ↦ by
          funext s
          cases s with
          | inl l => simp [mul_left_comm]
          | inr k => simp }
    have hMl : ∀ Y l, M Y (Sum.inl l) = √a * S Y l := fun _ _ ↦ rfl
    have hMr : ∀ Y k, M Y (Sum.inr k) = L Y k := fun _ _ ↦ rfl
    obtain ⟨u, hu⟩ := exists_normal_solution M h (fun Y hY ↦ by
      have hS : ∀ l, S Y l = 0 := fun l ↦ by
        have h1 : M Y (Sum.inl l) = 0 := congrFun hY (Sum.inl l)
        rw [hMl] at h1
        exact (mul_eq_zero.mp h1).resolve_left (Real.sqrt_pos.mpr ha).ne'
      rw [hh Y]
      exact Finset.sum_eq_zero fun l _ ↦ by rw [hS l, inner_zero_right])
    refine ⟨u, fun Y ↦ ?_⟩
    have h1 := (hh Y).symm.trans (hu Y)
    rw [Fintype.sum_sum_type] at h1
    simp only [inner_eq_mul, hMl, hMr] at h1
    rw [hΦ]
    calc ∑ l, a * (v l * S Y l) = ∑ l, a * v l * S Y l :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ l, √a * S u l * (√a * S Y l) + ∑ k, L u k * L Y k := h1
      _ = ∑ l, a * (S u l * S Y l) + ∑ k, L u k * L Y k := by
          congr 1
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          have e := Real.mul_self_sqrt ha.le
          calc √a * S u l * (√a * S Y l) = √a * √a * (S u l * S Y l) := by ring
            _ = a * (S u l * S Y l) := by rw [e]
  choose U hU using hpt
  refine ⟨∑ l, (LinearMap.proj l : (lam → ℝ) →ₗ[ℝ] ℝ).smulRight (U (Pi.single l 1)),
    fun v Y ↦ ?_⟩
  set T : (lam → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    ∑ l, (LinearMap.proj l : (lam → ℝ) →ₗ[ℝ] ℝ).smulRight (U (Pi.single l 1)) with hT
  have hTv : T v = ∑ l, v l • U (Pi.single l 1) := by
    rw [hT, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun l _ ↦ rfl
  have h1 : Φ Y (T v) = ∑ l, a * (v l * S Y l) := by
    rw [hTv, map_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_smul, ← hU (Pi.single l 1) Y, smul_eq_mul]
    have h2 : ∑ l', a * ((Pi.single l 1 : lam → ℝ) l' * S Y l') = a * S Y l := by
      simp [Pi.single_apply]
    rw [h2]
    ring
  rw [hΦ] at h1
  have h3 : ∑ l, a * ((v l - S (T v) l) * S Y l) =
      ∑ l, a * (v l * S Y l) - ∑ l, a * (S (T v) l * S Y l) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h3, ← h1]
  ring

/-! ## Section 2. A chain above every coarse field, linear in the field -/

/-- **EVERY COARSE FIELD IS THE COARSEST POTENTIAL OF A CHAIN, AND THE CHAIN IS LINEAR IN IT.** For
    positive sharpnesses, every depth `J` and every form `|L u|²` of the finest level, `L` a linear
    map: linear maps `H i`, `U i` from the coarse fields to the fields of the levels with
    `U 0 X = X`, the pulls, the relation of the potentials, and the current of the form at the
    finest level. -/
theorem exists_linear_chain (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] {aSeq : ℕ → ℝ}
    (ha : ∀ i, 0 < aSeq i) (J : ℕ) : ∀ (κ : Type) [Fintype κ]
      (L : (Link4D (scaleBox4D J Nc) → ℝ) →ₗ[ℝ] (κ → ℝ)),
      ∃ H U : ∀ i : ℕ, (Link4D Nc → ℝ) →ₗ[ℝ] (Link4D (scaleBox4D i Nc) → ℝ),
        (∀ X : Link4D Nc → ℝ, U 0 X = X) ∧
        (∀ (X : Link4D Nc → ℝ) (i : ℕ), i < J → IsPull (H i X) (H (i + 1) X)) ∧
        (∀ (X : Link4D Nc → ℝ) (i : ℕ), i < J → U i X =
          stapAvg (Nc := scaleBox4D i Nc) (U (i + 1) X) + (aSeq i)⁻¹ • H i X) ∧
        ∀ (X : Link4D Nc → ℝ) (Y : Link4D (scaleBox4D J Nc) → ℝ),
          ∑ ℓ, H J X ℓ * Y ℓ = ∑ k, L (U J X) k * L Y k := by
  induction J with
  | zero =>
    intro κ _ L
    obtain ⟨A, hA⟩ := exists_linear_adjoint L
    let I₀ : (Link4D Nc → ℝ) →ₗ[ℝ] (Link4D (scaleBox4D 0 Nc) → ℝ) := LinearMap.id
    refine ⟨Function.update (fun _ ↦ 0) 0 (A ∘ₗ L ∘ₗ I₀), Function.update (fun _ ↦ 0) 0 I₀,
      fun X ↦ ?_, fun X i hi ↦ absurd hi (Nat.not_lt_zero i),
      fun X i hi ↦ absurd hi (Nat.not_lt_zero i), fun X Y ↦ ?_⟩
    · rw [Function.update_self]
      rfl
    · rw [Function.update_self, Function.update_self]
      exact hA (L (I₀ X)) Y
  | succ J ih =>
    intro κ _ L
    obtain ⟨T, hT⟩ := exists_linear_minimiser
      (stapMapLin ℝ (scaleBox4D J Nc) (scaleBox4D (J + 1) Nc)) L (ha J)
    obtain ⟨A, hA⟩ := exists_linear_adjoint
      (stapMapLin ℝ (scaleBox4D J Nc) (scaleBox4D (J + 1) Nc))
    set S := stapMapLin ℝ (scaleBox4D J Nc) (scaleBox4D (J + 1) Nc) with hS
    have hSA : ∀ B, S B = stapAvg (Nc := scaleBox4D J Nc) B := fun _ ↦ rfl
    let L' : (Link4D (scaleBox4D J Nc) → ℝ) →ₗ[ℝ] (Link4D (scaleBox4D J Nc) ⊕ κ → ℝ) :=
      { toFun := fun v ↦ Sum.elim (fun ℓ ↦ √(aSeq J) * (v ℓ - S (T v) ℓ)) (fun k ↦ L (T v) k)
        map_add' := fun v w ↦ by
          funext s
          cases s with
          | inl ℓ =>
            simp only [map_add, Pi.add_apply, Sum.elim_inl]
            ring
          | inr k =>
            change L (T (v + w)) k = L (T v) k + L (T w) k
            rw [T.map_add, L.map_add]
            rfl
        map_smul' := fun c v ↦ by
          funext s
          cases s with
          | inl ℓ =>
            simp only [map_smul, Pi.smul_apply, Sum.elim_inl, smul_eq_mul, RingHom.id_apply]
            ring
          | inr k =>
            change L (T (c • v)) k = c * L (T v) k
            rw [T.map_smul, L.map_smul]
            rfl }
    have hLl : ∀ v ℓ, L' v (Sum.inl ℓ) = √(aSeq J) * (v ℓ - S (T v) ℓ) := fun _ _ ↦ rfl
    have hLr : ∀ v k, L' v (Sum.inr k) = L (T v) k := fun _ _ ↦ rfl
    obtain ⟨H, U, hU0, hpull, hrel, htop⟩ := ih _ L'
    have hcur : ∀ X : Link4D Nc → ℝ, H J X = aSeq J • (U J X - S (T (U J X))) := by
      intro X
      refine eq_of_sum_mul_eq fun Y ↦ ?_
      rw [htop X Y, Fintype.sum_sum_type]
      simp only [hLl, hLr, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      rw [← hT (U J X) (T Y), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      have e := Real.mul_self_sqrt (ha J).le
      calc √(aSeq J) * (U J X ℓ - S (T (U J X)) ℓ) * (√(aSeq J) * (Y ℓ - S (T Y) ℓ)) +
            aSeq J * ((U J X ℓ - S (T (U J X)) ℓ) * S (T Y) ℓ)
          = √(aSeq J) * √(aSeq J) * ((U J X ℓ - S (T (U J X)) ℓ) * (Y ℓ - S (T Y) ℓ)) +
            aSeq J * ((U J X ℓ - S (T (U J X)) ℓ) * S (T Y) ℓ) := by ring
        _ = aSeq J * (U J X ℓ - S (T (U J X)) ℓ) * Y ℓ := by rw [e]; ring
    have hne : ∀ i, i ≤ J → i ≠ J + 1 := fun i hi ↦ by omega
    refine ⟨Function.update H (J + 1) (A ∘ₗ H J), Function.update U (J + 1) (T ∘ₗ U J),
      fun X ↦ ?_, fun X i hi ↦ ?_, fun X i hi ↦ ?_, fun X Y ↦ ?_⟩
    · rw [Function.update_of_ne (hne 0 (Nat.zero_le J))]
      exact hU0 X
    · rw [Function.update_of_ne (hne i (Nat.lt_succ_iff.mp hi))]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h1 | h1
      · rw [Function.update_of_ne (hne (i + 1) h1)]
        exact hpull X i h1
      · subst h1
        rw [Function.update_self]
        intro B
        rw [linkPair_eq_sum, linkPair_eq_sum]
        exact hA (H i X) B
    · rw [Function.update_of_ne (hne i (Nat.lt_succ_iff.mp hi)),
        Function.update_of_ne (hne i (Nat.lt_succ_iff.mp hi))]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h1 | h1
      · rw [Function.update_of_ne (hne (i + 1) h1)]
        exact hrel X i h1
      · subst h1
        rw [Function.update_self, hcur X, smul_smul, inv_mul_cancel₀ (ha i).ne', one_smul]
        change U i X = S (T (U i X)) + (U i X - S (T (U i X)))
        abel
    · rw [Function.update_self, Function.update_self]
      have h1 : ∑ ℓ, A (H J X) ℓ * Y ℓ = ∑ ℓ, H J X ℓ * S Y ℓ := hA (H J X) Y
      have h2 : ∑ ℓ, H J X ℓ * S Y ℓ =
          ∑ ℓ, aSeq J * ((U J X ℓ - S (T (U J X)) ℓ) * S Y ℓ) := by
        rw [hcur X]
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        rw [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        ring
      exact h1.trans (h2.trans (hT (U J X) Y))

/-- The curl pairing with a closed field is zero. -/
theorem curlPair_of_closed {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (u : Link4D N → ℝ)
    {Y : Link4D N → ℝ} (hY : coarseCurlForm Y = 0) : curlPair u Y = 0 := by
  have h1 : ∀ P : Plaquette4D N, linPlaqCurl Y P = 0 := by
    intro P
    unfold coarseCurlForm at hY
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hY P
      (Finset.mem_univ P)
    exact norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h2)
  rw [curlPair_eq_sum]
  exact Finset.sum_eq_zero fun P _ ↦ by rw [h1 P, mul_zero]

/-- The currents of a chain annihilate the closed fields at every level: at the finest one by the
    curl form, and one level up by the crossing lift, an exact right inverse of the stapled average
    that keeps the closed fields closed. -/
theorem closedNull_levels (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] {J : ℕ}
    {h u : ∀ i : ℕ, Link4D (scaleBox4D i Nc) → ℝ}
    (hpull : ∀ i, i < J → IsPull (h i) (h (i + 1)))
    (htop : ∀ Y : Link4D (scaleBox4D J Nc) → ℝ, linkPair (h J) Y = curlPair (u J) Y) :
    ∀ k i, i + k = J → ClosedNull (h i) := by
  intro k
  induction k with
  | zero =>
    intro i hi Y hY
    obtain rfl : i = J := by simpa using hi
    rw [htop Y]
    exact curlPair_of_closed _ hY
  | succ k ih =>
    intro i hi Y hY
    have e1 : coarseCurlForm (crossLift (Nc := scaleBox4D i Nc) (Nf := scaleBox4D (i + 1) Nc)
        (fun _ ↦ rfl) Y) = 0 :=
      (coarseCurlForm_crossLift (Nc := scaleBox4D i Nc) (Nf := scaleBox4D (i + 1) Nc)
        (fun _ ↦ rfl) Y).trans (by rw [hY, mul_zero])
    have e2 : stapAvg (Nc := scaleBox4D i Nc) (crossLift (Nc := scaleBox4D i Nc)
        (Nf := scaleBox4D (i + 1) Nc) (fun _ ↦ rfl) Y) = Y :=
      stapAvg_crossLift (Nc := scaleBox4D i Nc) (Nf := scaleBox4D (i + 1) Nc) (fun _ ↦ rfl) Y
    have h1 := (hpull i (by omega) _).symm.trans (ih (i + 1) (by omega) _ e1)
    exact (congrArg (linkPair (h i)) e2).symm.trans h1

/-- **A LINEAR CHAIN ABOVE EVERY COARSE FIELD**, with the curl form at the finest level. -/
theorem exists_linear_levelChain (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] {aSeq : ℕ → ℝ}
    (ha : ∀ i, 0 < aSeq i) (J : ℕ) :
    ∃ H U : ∀ i : ℕ, (Link4D Nc → ℝ) →ₗ[ℝ] (Link4D (scaleBox4D i Nc) → ℝ),
      ∀ X : Link4D Nc → ℝ, U 0 X = X ∧
        LevelChain Nc J aSeq (fun i ↦ H i X) (fun i ↦ U i X) := by
  obtain ⟨H, U, hU0, hpull, hrel, htop⟩ := exists_linear_chain Nc ha J _
    (curlMapLin ℝ (scaleBox4D J Nc))
  refine ⟨H, U, fun X ↦ ⟨hU0 X, ?_⟩⟩
  have ht : ∀ Y : Link4D (scaleBox4D J Nc) → ℝ, linkPair (H J X) Y = curlPair (U J X) Y := by
    intro Y
    rw [linkPair_eq_sum, curlPair_eq_sum]
    exact htop X Y
  exact ⟨closedNull_levels Nc (h := fun i ↦ H i X) (u := fun i ↦ U i X) (hpull X) ht J 0
    (Nat.zero_add J), hpull X, hrel X, ht⟩

/-! ## Section 3. The levels of a chain are potentials of the form of the steps below them -/

/-- **THE CHAIN READ FROM ONE OF ITS LEVELS DOWN** is the chain of the potentials of root 2499 for
    the form of the `r` steps below the level, with the sharpnesses counted from the finest one:
    `bSeq (J - 1 - i) = aSeq i`. -/
theorem exists_potChain_of_levelChain {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {J : ℕ}
    {aSeq bSeq : ℕ → ℝ} {h u : ∀ i : ℕ, Link4D (scaleBox4D i Nc) → ℝ}
    (hc : LevelChain Nc J aSeq h u) (hb : ∀ i, i < J → bSeq (J - 1 - i) = aSeq i) :
    ∀ r m, m + r = J → ∃ d : ℝ, PotChain ℝ bSeq r (scaleBox4D m Nc) (h m) (u m) d := by
  intro r
  induction r with
  | zero =>
    intro m hm
    obtain rfl : m = J := by simpa using hm
    exact ⟨coarseCurlForm (u m), hc.top, rfl⟩
  | succ r ih =>
    intro m hm
    obtain ⟨d', hd'⟩ := ih (m + 1) (by omega)
    have e : bSeq r = aSeq m := by
      rw [← hb m (by omega)]
      congr 1
      omega
    refine ⟨d' + linkNormSq (h m) / bSeq r, h (m + 1), u (m + 1), d', hc.pull m (by omega), hd',
      ?_, rfl⟩
    change u m = stapAvg (Nc := scaleBox4D m Nc) (u (m + 1)) + (bSeq r)⁻¹ • h m
    rw [e]
    exact hc.rel m (by omega)

/-- **THE POTENTIAL OF A LEVEL IS THE POTENTIAL OF ITS CURRENT UNDER THE FORM OF THE STEPS BELOW
    THE LEVEL.** -/
theorem exists_isPotential_of_levelChain {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {J : ℕ}
    {aSeq bSeq : ℕ → ℝ} {h u : ∀ i : ℕ, Link4D (scaleBox4D i Nc) → ℝ}
    (hc : LevelChain Nc J aSeq h u) (hb : ∀ i, i < J → bSeq (J - 1 - i) = aSeq i)
    (hb0 : ∀ k, 0 < bSeq k) {r m : ℕ} (hm : m + r = J) :
    ∃ d : ℝ, IsPotential (iterBlockSchurForm4D ℝ bSeq r (scaleBox4D m Nc)) (h m) (u m) d := by
  obtain ⟨d, hd⟩ := exists_potChain_of_levelChain hc hb r m hm
  exact ⟨d, isPotential_of_potChain hb0 r _ _ _ d hd⟩

/-! ## Section 4. The three sizes of the lifts of a coarse field -/

/-- **THE THREE SIZES OF THE LIFT OF A COARSE FIELD THROUGH `m` BLOCK STEPS, AT EVERY DEPTH BELOW.**
    For sharpnesses in `[amin, amax]` and a number `t > 10533 amax`: with `u` the potential of the
    level `m` in the gauge of the lifts, `X` the coarsest potential and
    `C = chainConst amin amax`,
    `curl u ≤ C |X|²`, `|u|² ≤ 4 ^ m C |X|²`, and
    `4 ^ m curlTowerConst² |maxwellCur u|² ≤ C |X|²`. -/
theorem lift_three_sizes (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] {J : ℕ} (hJ : 1 ≤ J)
    {aSeq : ℕ → ℝ} {h u : ∀ i : ℕ, Link4D (scaleBox4D i Nc) → ℝ}
    (hc : LevelChain Nc J aSeq h u) {amin amax t : ℝ} (ha0 : 0 < amin)
    (ha : ∀ i, i < J → amin ≤ aSeq i ∧ aSeq i ≤ amax) (ht : 0 < t)
    (htc : 10533 * amax / t < 1) {m : ℕ} (hm : m ≤ J) :
    coarseCurlForm (gaugedPot Nc u m) ≤ chainConst amin amax * linkNormSq (u 0) ∧
      linkNormSq (gaugedPot Nc u m) ≤ 4 ^ m * (chainConst amin amax * linkNormSq (u 0)) ∧
      4 ^ m * (curlTowerConst amin amax t ^ 2 * linkNormSq (maxwellCur (gaugedPot Nc u m))) ≤
        chainConst amin amax * linkNormSq (u 0) := by
  have ha01 : amin ≤ amax := (ha 0 hJ).1.trans (ha 0 hJ).2
  obtain ⟨k1, k2, k3⟩ := chain_weighted_bounds Nc hJ hc ha0 ha le_rfl
    (slopeCap_pos ha0 ha01).le (slopedWeights_one Nc) m hm
  rw [← wCurlSq_gaugedPot, wCurlSq_one, wNormSq_one] at k1
  rw [wNormSq_one, wNormSq_one] at k2 k3
  refine ⟨k1, k2, le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) k3⟩
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨d, hd⟩ := exists_isPotential_of_levelChain (bSeq := fun k ↦ aSeq (J - 1 - k)) hc
    (fun i hi ↦ congrArg aSeq (by omega))
    (fun k ↦ ha0.trans_le (ha (J - 1 - k) (by omega)).1) hr.symm
  have hcl := closedNull_levels Nc hc.pull hc.top r m hr.symm
  have h1 := maxwellCur_le_current_real ha0 (fun k ↦ (ha (J - 1 - k) (by omega)).1)
    (fun k ↦ (ha (J - 1 - k) (by omega)).2) ht htc r (scaleBox4D m Nc) hd hcl
  have e : maxwellCur (gaugedPot Nc u m) = maxwellCur (u m) := by
    have e1 : gaugedPot Nc u m - latticeGrad4D (gaugeSeq Nc u m) = u m := by
      unfold gaugedPot
      abel
    rw [← maxwellCur_sub_latticeGrad (gaugedPot Nc u m) (gaugeSeq Nc u m), e1]
  rw [e]
  exact h1

/-! ## Section 5. The decay in the distance, at a rate free of the depth -/

/-- The weighted norm of the field equal to one at one link and zero at the others. -/
theorem wNormSq_single {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (ω : Site4D N → ℝ) (e₀ : Link4D N) :
    wNormSq ω (Pi.single e₀ (1 : ℝ)) = ω e₀.1 := by
  unfold wNormSq
  have h1 : ∀ (x : Site4D N) (μ : Fin 4),
      (Pi.single e₀ (1 : ℝ) : Link4D N → ℝ) (x, μ) ^ 2 = if (x, μ) = e₀ then 1 else 0 := by
    intro x μ
    rw [Pi.single_apply]
    split_ifs <;> norm_num
  have h2 : ∑ x : Site4D N, ω x * ∑ μ : Fin 4,
      (Pi.single e₀ (1 : ℝ) : Link4D N → ℝ) (x, μ) ^ 2 =
      ∑ e : Link4D N, if e = e₀ then ω e.1 else 0 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [h1 x μ, mul_ite, mul_one, mul_zero]
  rw [h2, Finset.sum_ite_eq' Finset.univ e₀ (fun e ↦ ω e.1)]
  simp

/-- The weight of the coarsest level is one at the corner itself. -/
theorem distWeight_zero_self (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (γ : ℝ) (p : Site4D Nc) :
    distWeight Nc γ p 0 p = 1 := by
  have h1 : siteInfDist (N := Nc) p p = 0 := siteInfDist_self p
  change Real.exp (γ * (1 / 2) ^ 0 * ((siteInfDist (N := Nc) p p : ℕ) : ℝ)) = 1
  rw [h1]
  simp

/-- One value of a field from its weighted norm. -/
theorem weight_mul_sq_le_wNormSq {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (ω : Site4D N → ℝ)
    (hω : ∀ x, 0 ≤ ω x) (g : Link4D N → ℝ) (e : Link4D N) : ω e.1 * g e ^ 2 ≤ wNormSq ω g := by
  unfold wNormSq
  have h1 : ω e.1 * g e ^ 2 ≤ ω e.1 * ∑ μ : Fin 4, g (e.1, μ) ^ 2 :=
    mul_le_mul_of_nonneg_left (Finset.single_le_sum
      (f := fun μ : Fin 4 ↦ g (e.1, μ) ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ e.2))
      (hω e.1)
  exact h1.trans (Finset.single_le_sum
    (f := fun x : Site4D N ↦ ω x * ∑ μ : Fin 4, g (x, μ) ^ 2)
    (fun x _ ↦ mul_nonneg (hω x) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    (Finset.mem_univ e.1))

/-- A square times an exponential below a number reads the exponential of the half. -/
theorem abs_le_of_exp_mul_sq_le {C s g : ℝ} (h : Real.exp s * g ^ 2 ≤ C) :
    |g| ≤ √C * Real.exp (-(s / 2)) := by
  have h1 : (Real.exp (s / 2) * |g|) ^ 2 ≤ C := by
    have e : (Real.exp (s / 2) * |g|) ^ 2 = Real.exp s * g ^ 2 := by
      rw [mul_pow, sq_abs, ← Real.exp_nat_mul]
      congr 2
      push_cast
      ring
    rwa [e]
  have h2 : Real.exp (s / 2) * |g| ≤ √C :=
    Real.le_sqrt_of_sq_le h1
  have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-(s / 2))).le
  have e : Real.exp (s / 2) * |g| * Real.exp (-(s / 2)) = |g| := by
    rw [mul_right_comm, ← Real.exp_add]
    simp
  rwa [e] at h3

/-- **THE CURRENTS AND THE LIFTS OF ONE COARSE LINK DECAY IN THE DISTANCE AT A RATE FREE OF THE
    DEPTH.** For the chain above the field equal to one at the link `e₀` and zero at the others,
    sharpnesses in `[amin, amax]`, every depth `J ≥ 1`, every level `i ≤ J` and every link `e`
    of the level, with `δ` the distance of `e` to the corner above `e₀` in the unit of the
    coarsest box: the current is at most `2 ^ (-i) √C exp (- γ δ / 2)` and the potential in the
    gauge of the lifts at most `2 ^ i √C exp (- γ δ / 2)`, with `γ = slopeCap amin amax` and
    `C = chainConst amin amax`. -/
theorem link_chain_decay (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] {J : ℕ} (hJ : 1 ≤ J)
    {aSeq : ℕ → ℝ} {h u : ∀ i : ℕ, Link4D (scaleBox4D i Nc) → ℝ}
    (hc : LevelChain Nc J aSeq h u) {amin amax : ℝ} (ha0 : 0 < amin)
    (ha : ∀ i, i < J → amin ≤ aSeq i ∧ aSeq i ≤ amax) (e₀ : Link4D Nc)
    (hu0 : u 0 = Pi.single e₀ (1 : ℝ)) {i : ℕ} (hi : i ≤ J) (e : Link4D (scaleBox4D i Nc)) :
    |h i e| ≤ (1 / 2) ^ i * (√(chainConst amin amax) * Real.exp (-(slopeCap amin amax *
        (1 / 2) ^ i * (siteInfDist e.1 (cornerSeq Nc e₀.1 i) : ℝ) / 2))) ∧
      |gaugedPot Nc u i e| ≤ 2 ^ i * (√(chainConst amin amax) * Real.exp (-(slopeCap amin amax *
        (1 / 2) ^ i * (siteInfDist e.1 (cornerSeq Nc e₀.1 i) : ℝ) / 2))) := by
  have ha01 : amin ≤ amax := (ha 0 hJ).1.trans (ha 0 hJ).2
  have hγ := (slopeCap_pos ha0 ha01).le
  have hω := slopedWeights_distWeight Nc hγ e₀.1
  obtain ⟨-, k2, k3⟩ := chain_weighted_bounds Nc hJ hc ha0 ha hγ le_rfl hω i hi
  have hX : wNormSq (distWeight Nc (slopeCap amin amax) e₀.1 0) (u 0) = 1 := by
    rw [hu0]
    exact (wNormSq_single (N := Nc) (distWeight Nc (slopeCap amin amax) e₀.1 0) e₀).trans
      (distWeight_zero_self Nc (slopeCap amin amax) e₀.1)
  rw [hX, mul_one] at k2 k3
  have hpos : ∀ x, 0 ≤ distWeight Nc (slopeCap amin amax) e₀.1 i x := fun x ↦ (hω.pos i x).le
  have j2 := (weight_mul_sq_le_wNormSq _ hpos (gaugedPot Nc u i) e).trans k2
  have j3 := (mul_le_mul_of_nonneg_left (weight_mul_sq_le_wNormSq _ hpos (h i) e)
    (show (0 : ℝ) ≤ 4 ^ i by positivity)).trans k3
  have e4 : (4 : ℝ) ^ i = 2 ^ i * 2 ^ i := by rw [← mul_pow]; norm_num
  have e2 : (2 : ℝ) ^ i * (1 / 2) ^ i = 1 := by rw [← mul_pow]; norm_num
  have h2p : (0 : ℝ) < 2 ^ i := by positivity
  have hhp : (0 : ℝ) < (1 / 2) ^ i := by positivity
  constructor
  · have m1 : Real.exp (slopeCap amin amax * (1 / 2) ^ i *
        (siteInfDist e.1 (cornerSeq Nc e₀.1 i) : ℝ)) * (2 ^ i * h i e) ^ 2 ≤
        chainConst amin amax := by
      refine le_trans (le_of_eq ?_) j3
      unfold distWeight
      rw [e4]
      ring
    have m2 := mul_le_mul_of_nonneg_left (abs_le_of_exp_mul_sq_le m1) hhp.le
    rw [abs_mul, abs_of_pos h2p, ← mul_assoc, mul_comm ((1 / 2 : ℝ) ^ i), e2, one_mul] at m2
    exact m2
  · have m1 : Real.exp (slopeCap amin amax * (1 / 2) ^ i *
        (siteInfDist e.1 (cornerSeq Nc e₀.1 i) : ℝ)) * ((1 / 2) ^ i * gaugedPot Nc u i e) ^ 2 ≤
        chainConst amin amax := by
      have m3 := mul_le_mul_of_nonneg_left j2 (show (0 : ℝ) ≤ (1 / 2) ^ i * (1 / 2) ^ i by
        positivity)
      have m4 : (1 / 2 : ℝ) ^ i * (1 / 2) ^ i * (4 ^ i * chainConst amin amax) =
          chainConst amin amax := by
        rw [e4]
        calc (1 / 2 : ℝ) ^ i * (1 / 2) ^ i * (2 ^ i * 2 ^ i * chainConst amin amax)
            = (2 ^ i * (1 / 2) ^ i) * (2 ^ i * (1 / 2) ^ i) * chainConst amin amax := by ring
          _ = chainConst amin amax := by rw [e2]; ring
      rw [m4] at m3
      refine le_trans (le_of_eq ?_) m3
      unfold distWeight
      ring
    have m2 := mul_le_mul_of_nonneg_left (abs_le_of_exp_mul_sq_le m1) h2p.le
    rw [abs_mul, abs_of_pos hhp, ← mul_assoc, e2, one_mul] at m2
    exact m2

/-! ## Section 6. The kernel of the form of `J` block steps -/

theorem singleLink_one_eq_single {N : Fin 4 → ℕ} (e : Link4D N) :
    singleLink e (1 : ℝ) = Pi.single e (1 : ℝ) := by
  funext e'
  rw [Pi.single_apply]
  rfl

theorem linkPair_single_one {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (h : Link4D N → ℝ)
    (e : Link4D N) : linkPair h (Pi.single e (1 : ℝ)) = h e := by
  rw [linkPair_eq_sum]
  simp [Pi.single_apply]

/-- **THE KERNEL OF THE FORM OF `J` BLOCK STEPS DECAYS IN THE DISTANCE AT A RATE FREE OF `J`.** For
    sharpnesses in `[amin, amax]`, every box and every depth `J ≥ 1`: the polar of the form at two
    single links is at most `√C exp (- γ d / 2)`, `d` the distance of the two links,
    `γ = slopeCap amin amax`, `C = chainConst amin amax`. -/
theorem abs_polarOf_iterBlockSchurForm4D_singleLink_le (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    {J : ℕ} (hJ : 1 ≤ J) {aSeq : ℕ → ℝ} {amin amax : ℝ} (ha0 : 0 < amin)
    (ha : ∀ k, amin ≤ aSeq k ∧ aSeq k ≤ amax) (e₀ e : Link4D Nc) :
    |polarOf (iterBlockSchurForm4D ℝ aSeq J Nc) (singleLink e₀ (1 : ℝ)) (singleLink e (1 : ℝ))| ≤
      √(chainConst amin amax) *
        Real.exp (-(slopeCap amin amax * (siteInfDist e.1 e₀.1 : ℝ) / 2)) := by
  have hpos : ∀ k, 0 < aSeq k := fun k ↦ ha0.trans_le (ha k).1
  obtain ⟨H, U, hHU⟩ := exists_linear_levelChain Nc (aSeq := fun i ↦ aSeq (J - 1 - i))
    (fun i ↦ hpos _) J
  obtain ⟨hU0, hc⟩ := hHU (Pi.single e₀ (1 : ℝ))
  obtain ⟨d, hd⟩ := exists_isPotential_of_levelChain (bSeq := aSeq) hc (fun i _ ↦ rfl) hpos
    (r := J) (m := 0) (Nat.zero_add J)
  have hprops := iterBlockSchurForm4D_nonneg_gauge_inv_and_upper_le (E := ℝ)
    (fun k ↦ (hpos k).le) J Nc
  have h1 : polarOf (iterBlockSchurForm4D ℝ aSeq J Nc) (Pi.single e₀ (1 : ℝ))
      (Pi.single e (1 : ℝ)) = H 0 (Pi.single e₀ (1 : ℝ)) e := by
    have hd' : IsPotential (iterBlockSchurForm4D ℝ aSeq J Nc)
        (H 0 (Pi.single e₀ (1 : ℝ)) : Link4D Nc → ℝ) (Pi.single e₀ (1 : ℝ)) d := by
      have h2 := hd
      rw [hU0] at h2
      exact h2
    exact (polarOf_eq_linkPair_of_isPotential
      (paraLaw_iterBlockSchurForm4D (fun k ↦ (hpos k).le) J Nc) hprops.2.2.1 hd'
      (Pi.single e (1 : ℝ))).trans (linkPair_single_one _ e)
  rw [singleLink_one_eq_single, singleLink_one_eq_single, h1]
  have h3 := (link_chain_decay Nc hJ hc ha0 (fun i _ ↦ ha _) e₀ hU0 (Nat.zero_le J) e).1
  rw [pow_zero, one_mul, mul_one] at h3
  exact h3

end

end Aperanton.LiftsOfACoarseFieldThroughAChainOfBlockStepsAndTheirDecayFreeOfTheDepth4D
