/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheAverageOverAllOffsetsOfABlockHasTheLawsOfABlockAverage4D
/-!
# Lifts through a tower of framed block steps whose inner steps carry no noise

Namespace `Aperanton.LiftsThroughATowerOfFramedBlockStepsWhoseInnerStepsCarryNoNoise4D`.

## What it binds

`AvgChain N S J a h u` is a chain of currents `h` and potentials `u` through `J` block averages `S`
with the sharpnesses `a`: the current of a level is the pull of the one before, the potential of a
level is the average of the next one plus the compliance `(a j)⁻¹` times the current, and at the
finest level the current is the one of the curl form (root 2828). `TailedLift` says that the lift of
one coarse link has its sizes and its tail at a level. `offsetLin` is the average over all sixteen
offsets of a block of side two.

## What it proves

1. `exists_linear_constrained_minimiser`: the point of minimum of a form under a linear constraint
   that is onto can be chosen linearly in the constraint.
2. `offsetLin_surjective`: EVERY COARSE FIELD IS THE AVERAGE OF A FINE ONE.
3. `exists_linear_avgChain_free`: A LINEAR CHAIN ABOVE EVERY COARSE FIELD WITH STEPS THAT CARRY NO
   NOISE: a step has a positive sharpness, or its compliance vanishes and its average is onto.
4. `free_curl_le_energy`, `free_maxwellCur_le`, `free_weighted_bounds`, `free_three_sizes`,
   `free_link_decay`, `free_tailedLift`: the curl form, the Maxwell current, the weighted energy,
   the three sizes and the tail of a chain whose compliances lie in `[0, amin⁻¹]` and whose coarsest
   sharpness is positive and at most `amax`.
5. `exists_tailedLifts_offset`: THE LIFTS OF ONE COARSE LINK THROUGH A TOWER OF FRAMED BLOCK STEPS
   have their sizes and their tail at every level with numbers of `amin` and `amax` alone, free of
   the number of the steps and of their sides. `curl_le_form_offset`: the form of the tower is at
   least the curl form of the coarse field over `curlCost amin`.

## The proof

The estimates of root 2828 use the sharpnesses through the compliances, which may be zero, and the
upper bound of a sharpness at the coarsest step alone; the proofs are those with these hypotheses.
In the existence a step without noise takes the point of minimum of the finer form on the fields
with a given average. The average over the offsets is onto because a current whose pull vanishes
pairs to zero with every gradient, and then the pull reads its values.

## The row

In second order at the unit field a framed block step of side `2 ^ J` is `J` averages over the
sixteen offsets of which the first alone carries noise. Its lifts are asked by the estimates along
lifts (roots 2780, 2782) and its form by the second derivative of the weight of a level.

## The constants at the values the hypotheses force

`curlCost amin = 2900000 + 1700 / amin`; `avgConst amin amax = 5 (1 + amax)² endConst amin` with
`endConst amin ≥ 2 · 10^19`, `avgRate amin amax = (80000 · endConst amin · (1 + amax))⁻¹`. The
numbers of a tower are those of the sharpnesses over the coupling and do not grow with the sides.

## The controls

With no step of vanishing compliance the statements are those of root 2828. The forged claim leaves
out that the averages of the steps without noise are onto: through the average zero no field but
zero has a chain.

## The field it works towards

The second derivative at the unit field of the weight of every level of a tower of framed block
steps and the estimates along its lifts, for the exchange of outsides at every level (roots 2982,
3002) in the second hypothesis of the end theorem of SU(2) (root 2935).

## The names it supplies

`exists_linear_constrained_minimiser`; `eq_zero_of_pullOf_offsetLin`; `offsetLin_surjective`;
`chain_prolong`; `exists_linear_chain_free`; `exists_linear_avgChain_free`; `free_curl_le_energy`;
`free_maxwellCur_le`; `free_levels_le`; `free_energy_close`; `free_weighted_bounds`;
`free_three_sizes`; `free_link_decay`; `free_tailedLift`; `exists_tailedLifts_offset`;
`curl_le_form_offset`.

## The domain of the statements

Every torus with four sides and its doubled ones; real link fields; every number of steps; averages
with the laws of root 2827, and for statement 5 the average over the sixteen offsets.
-/

set_option autoImplicit false

namespace Aperanton.LiftsThroughATowerOfFramedBlockStepsWhoseInnerStepsCarryNoNoise4D



noncomputable section

open Finset
open Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantSoftBlockStep4D (dblSite4D)
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.UVMultiscalePolymerDescent4D (scaleBox4D)
open Aperanton.UVCurvedFibreAndCoarseCumulant4D (siteInfDist)
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
  (fineBlock4D fineBlock4D_blockSite4D)
open Aperanton.CoarseDefectOfTheRegionalChartPotentialFromTheFormOfTheWireNearTheUnit4D
  (fineBlock4D_dblSite4D fineBlock4D_shiftSite4D_dblSite4D)
open Aperanton.GaugeFormSchurComplementAndTrilinearCochainBlockStep4D (latticeGrad4D)
open Aperanton.CentredStapledReadingAtTheIdentityItsRowsAndTheFloorOfItsRung4D (stepEquiv)
open Aperanton.FourByFourSymbolOfTheHessianFormOnPlaneWaveLinkFieldsAndItsTransversality4D
  (unitSite)
open Aperanton.SecondDifferenceOfTheRegionalFreeEnergyFromBelowByTheSplitValueAtAnyLift4D
  (linkNormSq)
open Aperanton.SplitFormThroughTheStapledAverageFromBelowByTheCoarseParallelForm4D
  (coarseCurlForm)
open Aperanton.CurlBoundOfTheIteratedStapledAverageFromItsContractionModuloGradients4D
  (stapAvg)
open Aperanton.ExactLawOfThePullInWeightedNorms4D (wNormSq wLongSq wNormSq_one)
open Aperanton.LocalEnergyIdentityOfAChainOfPotentials4D
  (wPair wCurlSq wCurlSq_one curlFaceTerm wPair_eq_wCurlSq_add)
open Aperanton.FinestLevelOfTheLocalEnergyIdentityAtASecondWeight4D (abs_curlFaceTerm_le)
open Aperanton.PotentialsOfAChainInTheGaugeOfTheLifts4D
  (gaugeSeq gaugedPot gaugedPot_zero wCurlSq_gaugedPot)
open Aperanton.PotentialOfACurrentUnderTheFormOfJBlockStepsWithTheSumOfTheCompliances4D
  (linkPair curlPair ClosedNull linkPair_sub_right curlMapLin)
open Aperanton.PairingOfACurrentWithThePotentialOfAnotherAndItsLocalTermsAtASeparation4D
  (linkPair_comm)
open Aperanton.FormOfJBlockStepsFromBelowByTheCurlFormWithTheCoefficientOneAtEveryDepth4D
  (two_linkPair_le linkPair_latticeGrad_of_closedNull)
open Aperanton.SquaredNormOfTheMaxwellCurrentIsTheSumOfTheSquaredDifferencesOfItsCurls4D
  (maxwellCur)
open Aperanton.LandauGaugeOfALinkFieldAndItsGradientsFromItsCurlsAndItsMaxwellCurrent4D
  (linkLap linkLap_eq diffField linkPair_linkLap sum_coarseCurlForm_diffField
    maxwellCur_sub_latticeGrad)
open Aperanton.CurlsAndNormsOfThePotentialsOfAChainAtEveryLevelInWeightedNorms4D
  (SlopedWeights slopedWeights_one cornerSeq distWeight slopedWeights_distWeight half_pow_le_one
    exp_slope_le wNormSq_smul_eq wNormSq_gaugedPot_level_le)
open Aperanton.EnergyIdentityOfAChainClosesInWeightedNormsAtASlopeFreeOfTheDepth4D
  (exp_le_double_step sloped_step_abs wPair_le_young)
open Aperanton.LiftsOfACoarseFieldThroughAChainOfBlockStepsAndTheirDecayFreeOfTheDepth4D
  (linkPair_eq_sum curlPair_eq_sum eq_of_sum_mul_eq exists_linear_adjoint
    exists_linear_minimiser wNormSq_single distWeight_zero_self weight_mul_sq_le_wNormSq
    abs_le_of_exp_mul_sq_le)
open Aperanton.ThirdDerivativeAlongTheLiftsOfThreeCoarseLinksInTheWeightsOfTheirDistances4D
  (TailedLift linkNormSq_single_one)
open Aperanton.OneStepLawsOfTheReflectedAndMixedBlockAveragesInWeightedNorms4D
open Aperanton.LiftsThroughAChainOfBlockAveragesWithTheLawsAndTheirSizesFreeOfTheDepth4D
open Aperanton.TheAverageOverAllOffsetsOfABlockHasTheLawsOfABlockAverage4D (offsetLin offsetLin_eq
  linkPair_avgDecimation stepLaws_offsetLin)

open scoped BigOperators

/-! ## Section 1. The least value of a form under a linear constraint, linear in the constraint -/

/-- **A LINEAR CHOICE OF THE POINT OF MINIMUM** of `|L u|²` over the `u` with `S u = v`, for a map
    `S` onto its space: a linear right inverse `T` of `S` with the equation of the minimum. -/
theorem exists_linear_constrained_minimiser {ι κ lam : Type*} [Finite ι] [Fintype κ]
    (S : (ι → ℝ) →ₗ[ℝ] (lam → ℝ)) (hS : Function.Surjective S) (L : (ι → ℝ) →ₗ[ℝ] (κ → ℝ)) :
    ∃ T : (lam → ℝ) →ₗ[ℝ] (ι → ℝ), (∀ v, S (T v) = v) ∧
      ∀ (v : lam → ℝ) (Y : ι → ℝ), S Y = 0 → ∑ k, L (T v) k * L Y k = 0 := by
  obtain ⟨R, hR⟩ := S.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hS)
  have hR' : ∀ v, S (R v) = v := fun v ↦ LinearMap.congr_fun hR v
  let P : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) := LinearMap.id - R ∘ₗ S
  have hP : ∀ Y, P Y = Y - R (S Y) := fun _ ↦ rfl
  have hSP : ∀ Y, S (P Y) = 0 := fun Y ↦ by rw [hP, map_sub, hR', sub_self]
  obtain ⟨T', hT'⟩ := exists_linear_minimiser (L ∘ₗ P) (0 : (ι → ℝ) →ₗ[ℝ] (κ → ℝ)) one_pos
  refine ⟨R - P ∘ₗ T' ∘ₗ L ∘ₗ R, fun v ↦ ?_, fun v Y hY ↦ ?_⟩
  · change S (R v - P (T' (L (R v)))) = v
    rw [map_sub, hR', hSP, sub_zero]
  · have h1 := hT' (L (R v)) Y
    have h2 : P Y = Y := by rw [hP, hY, map_zero, sub_zero]
    have h3 : ∀ k, L ((R - P ∘ₗ T' ∘ₗ L ∘ₗ R) v) k * L Y k =
        1 * ((L (R v) k - (L ∘ₗ P) (T' (L (R v))) k) * (L ∘ₗ P) Y k) := by
      intro k
      change L (R v - P (T' (L (R v)))) k * L Y k =
        1 * ((L (R v) k - L (P (T' (L (R v)))) k) * L (P Y) k)
      rw [h2, map_sub, Pi.sub_apply, one_mul]
    rw [Finset.sum_congr rfl fun k _ ↦ h3 k, h1]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    change (0 : ℝ) * 0 = 0
    exact mul_zero 0

/-! ## Section 2. The average over the sixteen offsets is onto -/

section Onto

variable {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]

/-- A coarse current whose pull through the average vanishes is zero. -/
theorem eq_zero_of_pullOf_offsetLin (hNf : ∀ μ, Nf μ = 2 * Nc μ) {k : Link4D Nc → ℝ}
    (hk : pullOf (offsetLin Nc Nf) k = 0) : k = 0 := by
  have h0 : ∀ A, linkPair k (offsetLin Nc Nf A) = 0 := by
    intro A
    rw [← linkPair_pullOf, hk, linkPair_eq_sum]
    exact Finset.sum_eq_zero fun e _ ↦ zero_mul _
  have h1 : ∀ φ : Site4D Nc → ℝ, linkPair k (latticeGrad4D φ) = 0 := by
    intro φ
    have h2 := h0 (latticeGrad4D fun y ↦ φ (fineBlock4D hNf y))
    rw [(stepLaws_offsetLin hNf).grad] at h2
    simpa only [fineBlock4D_dblSite4D hNf] using h2
  have h3 : (fun e : Link4D Nf ↦ 1 / 16 * (k (fineBlock4D hNf e.1, e.2) +
      k (fineBlock4D hNf ((stepEquiv e.2).symm e.1), e.2))) = fun _ ↦ 0 := by
    refine eq_of_sum_mul_eq fun A ↦ ?_
    have h4 := h0 A
    rw [offsetLin_eq, linkPair_sub_right, h1, sub_zero, linkPair_avgDecimation hNf] at h4
    rw [h4]
    exact (Finset.sum_eq_zero fun e _ ↦ zero_mul _).symm
  funext ℓ
  obtain ⟨x, μ⟩ := ℓ
  have hup : fineBlock4D hNf (shiftSite4D (dblSite4D (Nf := Nf) x) μ) = x :=
    fineBlock4D_shiftSite4D_dblSite4D hNf x μ
  have h5 := congrFun h3 (shiftSite4D (dblSite4D (Nf := Nf) x) μ, μ)
  have h6 : (stepEquiv μ).symm (shiftSite4D (dblSite4D (Nf := Nf) x) μ) = dblSite4D x :=
    (stepEquiv μ).symm_apply_apply (dblSite4D (Nf := Nf) x)
  change 1 / 16 * (k (fineBlock4D hNf (shiftSite4D (dblSite4D (Nf := Nf) x) μ), μ) +
    k (fineBlock4D hNf ((stepEquiv μ).symm (shiftSite4D (dblSite4D (Nf := Nf) x) μ)), μ)) = 0
    at h5
  rw [h6, hup, fineBlock4D_dblSite4D hNf] at h5
  change k (x, μ) = 0
  linarith

/-- **EVERY COARSE FIELD IS THE AVERAGE OF A FINE ONE.** -/
theorem offsetLin_surjective (hNf : ∀ μ, Nf μ = 2 * Nc μ) :
    Function.Surjective (offsetLin Nc Nf) := by
  obtain ⟨A, hA⟩ := exists_linear_adjoint (offsetLin Nc Nf)
  have hAp : ∀ z, A z = pullOf (offsetLin Nc Nf) z := fun z ↦ eq_of_sum_mul_eq fun Y ↦ by
    rw [hA z Y, ← linkPair_eq_sum, ← linkPair_eq_sum, linkPair_pullOf]
  have hinj : Function.Injective (offsetLin Nc Nf ∘ₗ A) := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    have h2 : ∀ k, offsetLin Nc Nf (A z) k = 0 := fun k ↦ congrFun hz k
    have h3 : ∑ e, A z e * A z e = 0 := by
      rw [hA z (A z)]
      exact Finset.sum_eq_zero fun k _ ↦ by rw [h2 k, mul_zero]
    have h4 : A z = 0 := by
      funext e
      exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
        fun k _ ↦ mul_self_nonneg (A z k)).mp h3 e (Finset.mem_univ e))
    rw [hAp] at h4
    exact eq_zero_of_pullOf_offsetLin hNf h4
  intro v
  obtain ⟨z, hz⟩ := LinearMap.injective_iff_surjective.mp hinj v
  exact ⟨A z, hz⟩

end Onto

/-! ## Section 3. A linear chain above every coarse field, with steps that carry no noise -/

section Form

variable (N : ℕ → Fin 4 → ℕ) [∀ j μ, NeZero (N j μ)]
  (S : ∀ j, (Link4D (N (j + 1)) → ℝ) →ₗ[ℝ] (Link4D (N j) → ℝ))

/-- The linear maps of a chain of `J` steps prolonged by one step below the finest level. -/
theorem chain_prolong {a : ℕ → ℝ} {J : ℕ}
    {H U : ∀ i : ℕ, (Link4D (N 0) → ℝ) →ₗ[ℝ] (Link4D (N i) → ℝ)}
    (hU0 : ∀ X : Link4D (N 0) → ℝ, U 0 X = X)
    (hpull : ∀ (X : Link4D (N 0) → ℝ) (i : ℕ), i < J → H (i + 1) X = pullOf (S i) (H i X))
    (hrel : ∀ (X : Link4D (N 0) → ℝ) (i : ℕ), i < J →
      U i X = S i (U (i + 1) X) + (a i)⁻¹ • H i X)
    (T : (Link4D (N J) → ℝ) →ₗ[ℝ] (Link4D (N (J + 1)) → ℝ))
    (hT : ∀ X : Link4D (N 0) → ℝ, U J X = S J (T (U J X)) + (a J)⁻¹ • H J X)
    {κ : Type} [Fintype κ] (L : (Link4D (N (J + 1)) → ℝ) →ₗ[ℝ] (κ → ℝ))
    (htop : ∀ (X : Link4D (N 0) → ℝ) (Y : Link4D (N (J + 1)) → ℝ),
      ∑ ℓ, H J X ℓ * S J Y ℓ = ∑ k, L (T (U J X)) k * L Y k) :
    ∃ H' U' : ∀ i : ℕ, (Link4D (N 0) → ℝ) →ₗ[ℝ] (Link4D (N i) → ℝ),
      (∀ X : Link4D (N 0) → ℝ, U' 0 X = X) ∧
      (∀ (X : Link4D (N 0) → ℝ) (i : ℕ), i < J + 1 →
        H' (i + 1) X = pullOf (S i) (H' i X)) ∧
      (∀ (X : Link4D (N 0) → ℝ) (i : ℕ), i < J + 1 →
        U' i X = S i (U' (i + 1) X) + (a i)⁻¹ • H' i X) ∧
      ∀ (X : Link4D (N 0) → ℝ) (Y : Link4D (N (J + 1)) → ℝ),
        ∑ ℓ, H' (J + 1) X ℓ * Y ℓ = ∑ k, L (U' (J + 1) X) k * L Y k := by
  obtain ⟨A, hA⟩ := exists_linear_adjoint (S J)
  have hAp : ∀ z, A z = pullOf (S J) z := fun z ↦ eq_of_sum_mul_eq fun Y ↦ by
    rw [hA z Y, ← linkPair_eq_sum, ← linkPair_eq_sum, linkPair_pullOf]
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
      exact hAp (H i X)
  · rw [Function.update_of_ne (hne i (Nat.lt_succ_iff.mp hi)),
      Function.update_of_ne (hne i (Nat.lt_succ_iff.mp hi))]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h1 | h1
    · rw [Function.update_of_ne (hne (i + 1) h1)]
      exact hrel X i h1
    · subst h1
      rw [Function.update_self]
      exact hT X
  · rw [Function.update_self, Function.update_self]
    exact (hA (H J X) Y).trans (htop X Y)

/-- **EVERY COARSE FIELD IS THE COARSEST POTENTIAL OF A CHAIN THAT IS LINEAR IN IT, WITH STEPS THAT
    MAY CARRY NO NOISE**: a step has a positive sharpness, or its compliance vanishes and its
    average is onto. The form of the finest level is any `|L u|²`. -/
theorem exists_linear_chain_free {a : ℕ → ℝ}
    (ha : ∀ i, 0 < a i ∨ a i = 0 ∧ Function.Surjective (S i)) (J : ℕ) :
    ∀ (κ : Type) [Fintype κ] (L : (Link4D (N J) → ℝ) →ₗ[ℝ] (κ → ℝ)),
      ∃ H U : ∀ i : ℕ, (Link4D (N 0) → ℝ) →ₗ[ℝ] (Link4D (N i) → ℝ),
        (∀ X : Link4D (N 0) → ℝ, U 0 X = X) ∧
        (∀ (X : Link4D (N 0) → ℝ) (i : ℕ), i < J → H (i + 1) X = pullOf (S i) (H i X)) ∧
        (∀ (X : Link4D (N 0) → ℝ) (i : ℕ), i < J →
          U i X = S i (U (i + 1) X) + (a i)⁻¹ • H i X) ∧
        ∀ (X : Link4D (N 0) → ℝ) (Y : Link4D (N J) → ℝ),
          ∑ ℓ, H J X ℓ * Y ℓ = ∑ k, L (U J X) k * L Y k := by
  induction J with
  | zero =>
    intro κ _ L
    obtain ⟨H, U, h0, -, -, ht⟩ := exists_linear_chain_of N S (a := fun _ ↦ 1)
      (fun _ ↦ one_pos) 0 κ L
    exact ⟨H, U, h0, fun X i hi ↦ absurd hi (Nat.not_lt_zero i),
      fun X i hi ↦ absurd hi (Nat.not_lt_zero i), ht⟩
  | succ J ih =>
    intro κ _ L
    rcases ha J with hpos | ⟨h0, hsur⟩
    · -- a step with noise
      obtain ⟨T, hT⟩ := exists_linear_minimiser (S J) L hpos
      let L' : (Link4D (N J) → ℝ) →ₗ[ℝ] (Link4D (N J) ⊕ κ → ℝ) :=
        { toFun := fun v ↦ Sum.elim (fun ℓ ↦ √(a J) * (v ℓ - S J (T v) ℓ)) (fun k ↦ L (T v) k)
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
      have hLl : ∀ v ℓ, L' v (Sum.inl ℓ) = √(a J) * (v ℓ - S J (T v) ℓ) := fun _ _ ↦ rfl
      have hLr : ∀ v k, L' v (Sum.inr k) = L (T v) k := fun _ _ ↦ rfl
      obtain ⟨H, U, hU0, hpull, hrel, htop⟩ := ih _ L'
      have hcur : ∀ X : Link4D (N 0) → ℝ, H J X = a J • (U J X - S J (T (U J X))) := by
        intro X
        refine eq_of_sum_mul_eq fun Y ↦ ?_
        rw [htop X Y, Fintype.sum_sum_type]
        simp only [hLl, hLr, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        rw [← hT (U J X) (T Y), ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        have e := Real.mul_self_sqrt hpos.le
        calc √(a J) * (U J X ℓ - S J (T (U J X)) ℓ) * (√(a J) * (Y ℓ - S J (T Y) ℓ)) +
              a J * ((U J X ℓ - S J (T (U J X)) ℓ) * S J (T Y) ℓ)
            = √(a J) * √(a J) * ((U J X ℓ - S J (T (U J X)) ℓ) * (Y ℓ - S J (T Y) ℓ)) +
              a J * ((U J X ℓ - S J (T (U J X)) ℓ) * S J (T Y) ℓ) := by ring
          _ = a J * (U J X ℓ - S J (T (U J X)) ℓ) * Y ℓ := by rw [e]; ring
      refine chain_prolong N S hU0 hpull hrel T (fun X ↦ ?_) L fun X Y ↦ ?_
      · rw [hcur X, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
        abel
      · rw [hcur X]
        refine Eq.trans (Finset.sum_congr rfl fun ℓ _ ↦ ?_) (hT (U J X) Y)
        rw [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        ring
    · -- a step without noise
      obtain ⟨T, hT1, hT2⟩ := exists_linear_constrained_minimiser (S J) hsur L
      obtain ⟨H, U, hU0, hpull, hrel, htop⟩ := ih κ (L ∘ₗ T)
      refine chain_prolong N S hU0 hpull hrel T (fun X ↦ ?_) L fun X Y ↦ ?_
      · rw [hT1, h0, inv_zero, zero_smul, add_zero]
      · rw [htop X (S J Y)]
        have h1 := hT2 (U J X) (Y - T (S J Y)) (by rw [map_sub, hT1, sub_self])
        have h2 : ∀ k, L (T (U J X)) k * L (Y - T (S J Y)) k =
            L (T (U J X)) k * L Y k - L (T (U J X)) k * L (T (S J Y)) k := fun k ↦ by
          rw [map_sub, Pi.sub_apply, mul_sub]
        rw [Finset.sum_congr rfl fun k _ ↦ h2 k, Finset.sum_sub_distrib] at h1
        exact (sub_eq_zero.mp h1).symm

/-- **A LINEAR CHAIN ABOVE EVERY COARSE FIELD**, with the curl form at the finest level and steps
    that may carry no noise. -/
theorem exists_linear_avgChain_free {a : ℕ → ℝ}
    (ha : ∀ i, 0 < a i ∨ a i = 0 ∧ Function.Surjective (S i)) (J : ℕ) :
    ∃ H U : ∀ i : ℕ, (Link4D (N 0) → ℝ) →ₗ[ℝ] (Link4D (N i) → ℝ),
      ∀ X : Link4D (N 0) → ℝ,
        U 0 X = X ∧ AvgChain N S J a (fun i ↦ H i X) fun i ↦ U i X := by
  obtain ⟨H, U, hU0, hpull, hrel, htop⟩ := exists_linear_chain_free N S ha J _
    (curlMapLin ℝ (N J))
  refine ⟨H, U, fun X ↦ ⟨hU0 X, hpull X, hrel X, fun Y ↦ ?_⟩⟩
  rw [linkPair_eq_sum, curlPair_eq_sum]
  exact htop X Y

end Form

/-! ## Section 4. The curl form and the Maxwell current of the coarsest potential -/

section Chain

variable {N : ℕ → Fin 4 → ℕ} [∀ j μ, NeZero (N j μ)]
  {S : ∀ j, (Link4D (N (j + 1)) → ℝ) →ₗ[ℝ] (Link4D (N j) → ℝ)} {J : ℕ} {a : ℕ → ℝ}
  {h u : ∀ j, Link4D (N j) → ℝ} {p : ℕ}

/-- **THE CURL FORM OF THE COARSEST POTENTIAL IS AT MOST A NUMBER TIMES THE PAIRING WITH ITS
    CURRENT**, at every depth and for any averages with the laws. -/
theorem free_curl_le_energy (hc : AvgChain N S J a h u)
    (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) (hp : 1 ≤ p) (hS : ∀ j, StepLaws (S j) p) {amin : ℝ}
    (ha0 : 0 < amin) (ha : ∀ j, j < J → 0 ≤ (a j)⁻¹ ∧ (a j)⁻¹ ≤ amin⁻¹) :
    coarseCurlForm (u 0) ≤ curlCost amin * linkPair (h 0) (u 0) := by
  have hE := hc.energy_one hS
  have hn : ∀ j, 0 ≤ linkNormSq (h j) := fun j ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hcurl : 0 ≤ coarseCurlForm (u J) := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hterm : ∀ i ∈ Finset.range J, 0 ≤ (a i)⁻¹ * linkNormSq (h i) := fun i hi ↦
    mul_nonneg (ha i (Finset.mem_range.mp hi)).1 (hn i)
  have hsum := Finset.sum_nonneg hterm
  have hE0 : 0 ≤ linkPair (h 0) (u 0) := by linarith
  have hW : ∀ j, j < J → (a j)⁻¹ ^ 2 * wNormSq (fun _ : Site4D (N j) ↦ (1 : ℝ)) (h j) ≤
      amin⁻¹ * linkPair (h 0) (u 0) := by
    intro j hj
    rw [wNormSq_one]
    have h1 := Finset.single_le_sum hterm (Finset.mem_range.mpr hj)
    have h2 : (a j)⁻¹ ≤ amin⁻¹ := (ha j hj).2
    have h3 := hterm j (Finset.mem_range.mpr hj)
    calc (a j)⁻¹ ^ 2 * linkNormSq (h j) = (a j)⁻¹ * ((a j)⁻¹ * linkNormSq (h j)) := by ring
      _ ≤ amin⁻¹ * ((a j)⁻¹ * linkNormSq (h j)) := mul_le_mul_of_nonneg_right h2 h3
      _ ≤ amin⁻¹ * linkPair (h 0) (u 0) :=
          mul_le_mul_of_nonneg_left (by linarith) (inv_pos.mpr ha0).le
  have h1 := hc.wCurlSq_level_le (ω := fun j (_ : Site4D (N j)) ↦ (1 : ℝ)) (Λ := fun _ ↦ 1) hN hp
    hS (fun _ _ ↦ one_pos) (fun _ _ _ ↦ by norm_num) (fun j _ ↦ nearWeights_one)
    (fun _ _ ↦ by rw [one_pow]; norm_num) (fun _ _ ↦ by rw [Finset.prod_const_one]; norm_num)
    (mul_nonneg (inv_pos.mpr ha0).le hE0) hW 0 (Nat.zero_le J)
  rw [wCurlSq_one, wCurlSq_one] at h1
  unfold curlCost
  linarith

/-- **THE MAXWELL CURRENT OF THE COARSEST POTENTIAL IS AT MOST A NUMBER TIMES THE CURRENT**, at
    every depth and for any averages with the laws. -/
theorem free_maxwellCur_le (hc : AvgChain N S J a h u)
    (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) (hp : 1 ≤ p) (hS : ∀ j, StepLaws (S j) p) {amin : ℝ}
    (ha0 : 0 < amin) (ha : ∀ j, j < J → 0 ≤ (a j)⁻¹ ∧ (a j)⁻¹ ≤ amin⁻¹) :
    linkNormSq (maxwellCur (u 0)) ≤ curlCost amin ^ 2 * linkNormSq (h 0) := by
  have hK := curlCost_pos ha0
  have hnull := hc.null hN hS J 0 (Nat.zero_add J)
  have h1 : ∀ k : Fin 4, coarseCurlForm (diffField k (u 0)) ≤
      curlCost amin * linkPair (diffField k (h 0)) (diffField k (u 0)) := fun k ↦
    free_curl_le_energy (hc.shift_sub hN hS (unitSite k)) hN hp hS ha0 ha
  have h2 : ∑ k : Fin 4, linkPair (diffField k (h 0)) (diffField k (u 0)) =
      linkPair (h 0) (maxwellCur (u 0)) := by
    have h3 := linkPair_linkLap (u 0) (h 0)
    rw [linkLap_eq, linkPair_comm, linkPair_sub_right,
      linkPair_latticeGrad_of_closedNull hnull, sub_zero] at h3
    rw [h3]
    exact Finset.sum_congr rfl fun k _ ↦ linkPair_comm _ _
  have h4 : linkNormSq (maxwellCur (u 0)) ≤
      curlCost amin * linkPair (h 0) (maxwellCur (u 0)) := by
    rw [← sum_coarseCurlForm_diffField, ← h2, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ ↦ h1 k
  have h5 := two_linkPair_le hK (h 0) (maxwellCur (u 0))
  have h6 := mul_le_mul_of_nonneg_left h5 hK.le
  have h7 : curlCost amin * (linkNormSq (maxwellCur (u 0)) / curlCost amin) =
      linkNormSq (maxwellCur (u 0)) :=
    (mul_comm _ _).trans (div_mul_cancel₀ _ hK.ne')
  rw [mul_add, h7] at h6
  linarith

end Chain

/-! ## Section 5. The levels of a chain from its two ends, and the close of the energy -/

section Close

variable {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
  {S : ∀ i, (Link4D (scaleBox4D (i + 1) Nc) → ℝ) →ₗ[ℝ] (Link4D (scaleBox4D i Nc) → ℝ)} {J : ℕ}
  {a : ℕ → ℝ} {h u : ∀ i, Link4D (scaleBox4D i Nc) → ℝ}
  {γ : ℝ} {ω : ∀ i, Site4D (scaleBox4D i Nc) → ℝ}

/-- **THE CURL FORM AND THE NORM OF THE POTENTIAL OF EVERY LEVEL** from the two ends of the chain:
    the weighted norms of the coarsest potential and current, and the weighted curl form of the
    finest potential. -/
theorem free_levels_le (hc : AvgChain (fun i ↦ scaleBox4D i Nc) S J a h u)
    (hS : ∀ i, StepLaws (S i) 7) {amin : ℝ} (ha0 : 0 < amin)
    (ha : ∀ i, i < J → 0 ≤ (a i)⁻¹ ∧ (a i)⁻¹ ≤ amin⁻¹)
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1 / 1000) (hω : SlopedWeights Nc γ ω)
    (hw : ∀ i, NearWeights (Nc := scaleBox4D i Nc) (Nf := scaleBox4D (i + 1) Nc) (ω i)
      (ω (i + 1)) (stepFactor γ i)) :
    ∀ i, i ≤ J →
      wCurlSq (ω i) (u i) ≤ endConst amin * (wNormSq (ω 0) (u 0) + wCurlSq (ω J) (u J) +
          wNormSq (ω 0) (h 0)) ∧
        wNormSq (ω i) (gaugedPot Nc u i) ≤ 4 ^ i * (endConst amin * (wNormSq (ω 0) (u 0) +
          wCurlSq (ω J) (u J) + wNormSq (ω 0) (h 0))) := by
  have hp : ∀ i x, 0 ≤ ω i x := fun i x ↦ (hω.pos i x).le
  have hγ8 : γ ≤ 1 / 8 := hγ1.trans (by norm_num)
  have hN0 := wNormSq_nn (hp 0) (u 0)
  have hB0 := wCurlSq_nn (hp J) (u J)
  have hW0 := wNormSq_nn (hp 0) (h 0)
  have hx : 0 ≤ amin⁻¹ ^ 2 := by positivity
  have hW : ∀ i, i < J → (a i)⁻¹ ^ 2 * wNormSq (ω i) (h i) ≤
      amin⁻¹ ^ 2 * (24 * wNormSq (ω 0) (h 0)) := by
    intro i hi
    have h1 := hc.current_le hS hγ hγ1 hω hw i hi.le
    have h2 := wNormSq_nn (hp i) (h i)
    have h3 : wNormSq (ω i) (h i) ≤ 24 * wNormSq (ω 0) (h 0) := by
      refine le_trans ?_ h1
      have h4 : (1 : ℝ) ≤ 4 ^ i := one_le_pow₀ (by norm_num)
      exact le_mul_of_one_le_left h2 h4
    have h5 : (a i)⁻¹ ^ 2 ≤ amin⁻¹ ^ 2 :=
      pow_le_pow_left₀ (ha i hi).1 (ha i hi).2 2
    exact mul_le_mul h5 h3 h2 hx
  have hWnn : 0 ≤ amin⁻¹ ^ 2 * (24 * wNormSq (ω 0) (h 0)) :=
    mul_nonneg hx (mul_nonneg (by norm_num) hW0)
  have hlam : ∀ i x μ, ω i x ≤ 8 / 7 * ω i (shiftSite4D x μ) := fun i x μ ↦
    (hω.back i x μ).trans (mul_le_mul_of_nonneg_right (exp_slope_le hγ hγ8 i).2 (hp i _))
  have hD := hc.wCurlSq_level_le (ω := ω) (Λ := stepFactor γ) (fun _ _ ↦ rfl) (by norm_num) hS
    hω.pos hlam (fun i _ ↦ hw i) (fun i _ ↦ stepFactor_pow_le hγ hγ1 i)
    (fun i _ ↦ prod_stepFactor_le hγ hγ1 i J) hWnn hW
  set W := amin⁻¹ ^ 2 * (24 * wNormSq (ω 0) (h 0)) with hWd
  set D := 2900000 * wCurlSq (ω J) (u J) + 1700 * W with hDd
  have hD0 : 0 ≤ D := by
    rw [hDd]
    exact add_nonneg (mul_nonneg (by norm_num) hB0) (mul_nonneg (by norm_num) hWnn)
  -- the potentials against the stapled averages of the next level
  have hr : ∀ i, i < J → ((1 : ℝ)⁻¹) ^ 2 * wNormSq (ω i)
      (u i - stapAvg (Nc := scaleBox4D i Nc) (u (i + 1))) ≤ 2200 * D + 2 * W := by
    intro i hi
    have e : u i - stapAvg (Nc := scaleBox4D i Nc) (u (i + 1)) =
        (S i (u (i + 1)) - stapAvg (Nc := scaleBox4D i Nc) (u (i + 1))) + (a i)⁻¹ • h i := by
      have h1 := hc.rel i hi
      generalize S i (u (i + 1)) = X at h1 ⊢
      rw [h1]
      abel
    have h1 := sub_stapAvg_le (Nc := scaleBox4D i Nc) (Nf := scaleBox4D (i + 1) Nc)
      (fun _ ↦ rfl) (hS i) (by norm_num) (hw i) (u (i + 1))
    have h2 : 1024 * stepFactor γ i ^ 7 * wCurlSq (ω (i + 1)) (u (i + 1)) ≤
        1024 * (18 / 17) * D :=
      mul_le_mul (mul_le_mul_of_nonneg_left (stepFactor_pow_le hγ hγ1 i) (by norm_num))
        (hD (i + 1) hi) (wCurlSq_nn (hp (i + 1)) _) (by norm_num)
    have h3 := wNormSq_add_le_two (hp i)
      (S i (u (i + 1)) - stapAvg (Nc := scaleBox4D i Nc) (u (i + 1))) ((a i)⁻¹ • h i)
    rw [wNormSq_smul_eq] at h3
    have h4 := hW i hi
    rw [inv_one, one_pow, one_mul, e]
    linarith
  have hn := wNormSq_gaugedPot_level_le Nc (aSeq := fun _ ↦ (1 : ℝ))
    (h := fun i ↦ u i - stapAvg (Nc := scaleBox4D i Nc) (u (i + 1))) hγ hγ8 hω
    (fun i _ ↦ by
      rw [inv_one, one_smul]
      abel) (W := 2200 * D + 2 * W) (by linarith) hr hD
  intro i hi
  have k1 := hD i hi
  have k2 := hn i hi
  have hKe : endConst amin * (wNormSq (ω 0) (u 0) + wCurlSq (ω J) (u J) + wNormSq (ω 0) (h 0)) =
      20000000000000000000 * (wNormSq (ω 0) (u 0) + wCurlSq (ω J) (u J) + wNormSq (ω 0) (h 0)) +
        20000000000000000000 * (amin⁻¹ ^ 2 * wNormSq (ω 0) (u 0) +
          amin⁻¹ ^ 2 * wCurlSq (ω J) (u J) + amin⁻¹ ^ 2 * wNormSq (ω 0) (h 0)) := by
    unfold endConst
    ring
  have hxN : 0 ≤ amin⁻¹ ^ 2 * wNormSq (ω 0) (u 0) := mul_nonneg hx hN0
  have hxB : 0 ≤ amin⁻¹ ^ 2 * wCurlSq (ω J) (u J) := mul_nonneg hx hB0
  have hxW : 0 ≤ amin⁻¹ ^ 2 * wNormSq (ω 0) (h 0) := mul_nonneg hx hW0
  have hWe : W = 24 * (amin⁻¹ ^ 2 * wNormSq (ω 0) (h 0)) := by
    rw [hWd]
    ring
  constructor
  · refine k1.trans ?_
    rw [hKe, hDd, hWe]
    linarith
  · refine k2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [hKe, hDd, hWe]
    linarith

/-- **THE WEIGHTED ENERGY OF A CHAIN IS AT MOST THE WEIGHTED NORM OF ITS COARSEST POTENTIAL**, at
    every depth and for any averages with the laws. -/
theorem free_energy_close (hc : AvgChain (fun i ↦ scaleBox4D i Nc) S J a h u) (hJ : 1 ≤ J)
    (hS : ∀ i, StepLaws (S i) 7) {amin amax : ℝ} (ha0 : 0 < amin)
    (ha : ∀ i, i < J → 0 ≤ (a i)⁻¹ ∧ (a i)⁻¹ ≤ amin⁻¹)
    (hf : 0 < a 0 ∧ a 0 ≤ amax) (hγ : 0 ≤ γ) (hγ1 : γ ≤ avgSlope amin amax)
    (hω : SlopedWeights Nc γ ω)
    (hw : ∀ i, NearWeights (Nc := scaleBox4D i Nc) (Nf := scaleBox4D (i + 1) Nc) (ω i)
      (ω (i + 1)) (stepFactor γ i)) :
    wNormSq (ω 0) (h 0) ≤ amax * ((4 * amax + 2) * wNormSq (ω 0) (u 0)) ∧
      wCurlSq (ω J) (u J) ≤ (4 * amax + 2) * wNormSq (ω 0) (u 0) := by
  have hA : 0 < amax := hf.1.trans_le hf.2
  have hγ3 : γ ≤ 1 / 1000 := hγ1.trans (avgSlope_le hA)
  have hγ8 : γ ≤ 1 / 8 := hγ3.trans (by norm_num)
  have hp : ∀ i x, 0 ≤ ω i x := fun i x ↦ (hω.pos i x).le
  have hN0 := wNormSq_nn (hp 0) (u 0)
  have hB0 := wCurlSq_nn (hp J) (u J)
  have hW0 := wNormSq_nn (hp 0) (h 0)
  have hends := free_levels_le hc hS ha0 ha hγ hγ3 hω hw
  have hK1 : 1 ≤ endConst amin := le_trans (by norm_num) (endConst_ge amin)
  set n := endConst amin * (wNormSq (ω 0) (u 0) + wCurlSq (ω J) (u J) + wNormSq (ω 0) (h 0))
    with hnd
  have hn0 : 0 ≤ n := by
    rw [hnd]
    exact mul_nonneg (by linarith) (by linarith)
  have hterm : ∀ i ∈ Finset.range J, 0 ≤ (a i)⁻¹ * wNormSq (ω i) (h i) := fun i hi ↦
    mul_nonneg (ha i (Finset.mem_range.mp hi)).1 (wNormSq_nn (hp i) _)
  set E := ∑ i ∈ Finset.range J, (a i)⁻¹ * wNormSq (ω i) (h i) with hEd
  have hE0 : 0 ≤ E := Finset.sum_nonneg hterm
  have hHE : wNormSq (ω 0) (h 0) ≤ amax * E := by
    have h1 : (a 0)⁻¹ * wNormSq (ω 0) (h 0) ≤ E :=
      Finset.single_le_sum hterm (Finset.mem_range.mpr hJ)
    have h2 := mul_le_mul_of_nonneg_left h1 hf.1.le
    rw [← mul_assoc, mul_inv_cancel₀ hf.1.ne', one_mul] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right hf.2 hE0)
  -- the energy with the steps of the weights
  have hg := hc.gauged hS
  have h1 := hg.energy_le (ω := ω) (Λ := stepFactor γ) hS (fun i _ ↦ hw i)
    (η := fun i ↦ (4 : ℝ) ^ i) (fun i ↦ by positivity) J le_rfl
  rw [gaugedPot_zero, ← hEd] at h1
  have h2 : ∑ i ∈ Finset.range J, (stepFactor γ i - 1) * (5 * 4 ^ i * wNormSq (ω i) (h i) +
      40 * ((4 : ℝ) ^ i)⁻¹ * wNormSq (ω (i + 1)) (gaugedPot Nc u (i + 1))) ≤
      960 * γ * wNormSq (ω 0) (h 0) + 1280 * γ * n := by
    have h3 : ∀ i ∈ Finset.range J, (stepFactor γ i - 1) * (5 * 4 ^ i * wNormSq (ω i) (h i) +
        40 * ((4 : ℝ) ^ i)⁻¹ * wNormSq (ω (i + 1)) (gaugedPot Nc u (i + 1))) ≤
        4 * γ * (1 / 2) ^ i * (120 * wNormSq (ω 0) (h 0) + 160 * n) := by
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have k1 := hc.current_le hS hγ hγ3 hω hw i hi'.le
      have k2 := (hends (i + 1) hi').2
      have h4p : (0 : ℝ) < 4 ^ i := by positivity
      have k3 : 40 * ((4 : ℝ) ^ i)⁻¹ * wNormSq (ω (i + 1)) (gaugedPot Nc u (i + 1)) ≤ 160 * n := by
        have k4 := mul_le_mul_of_nonneg_left k2 (show 0 ≤ 40 * ((4 : ℝ) ^ i)⁻¹ by positivity)
        have e : 40 * ((4 : ℝ) ^ i)⁻¹ * (4 ^ (i + 1) * n) = 160 * n := by
          rw [pow_succ]
          field_simp
          ring
        rwa [e] at k4
      have k5 : stepFactor γ i - 1 ≤ 4 * γ * (1 / 2) ^ i := by
        have k6 := mul_le_mul_of_nonneg_left (half_pow_le_one i) hγ
        have k7 := exp_le_double_step (x := 2 * (γ * (1 / 2) ^ i)) (by positivity) (by linarith)
        unfold stepFactor
        linarith
      refine mul_le_mul k5 (by linarith) ?_ (by positivity)
      exact add_nonneg (mul_nonneg (by positivity) (wNormSq_nn (hp i) _))
        (mul_nonneg (by positivity) (wNormSq_nn (hp (i + 1)) _))
    refine (Finset.sum_le_sum h3).trans ?_
    have e : ∑ i ∈ Finset.range J, 4 * γ * (1 / 2) ^ i *
        (120 * wNormSq (ω 0) (h 0) + 160 * n) =
        4 * γ * (120 * wNormSq (ω 0) (h 0) + 160 * n) *
          ∑ i ∈ Finset.range J, (1 / 2 : ℝ) ^ i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [e]
    have h4 := mul_le_mul_of_nonneg_left (sum_geometric_two_le J)
      (show 0 ≤ 4 * γ * (120 * wNormSq (ω 0) (h 0) + 160 * n) from
        mul_nonneg (by linarith) (by linarith))
    linarith
  -- the pairing at the coarsest level
  have hη : 0 < (8 * amax)⁻¹ := by positivity
  have hP := wPair_le_young (ω 0) (hp 0) (h 0) (u 0) hη
  have eP : (4 * (8 * amax)⁻¹)⁻¹ = 2 * amax := by
    rw [mul_inv, inv_inv]
    ring
  rw [eP] at hP
  -- the finest level
  have h4J : ((1 / 2 : ℝ) ^ J) ^ 2 * 4 ^ J = 1 := by
    rw [← pow_mul, mul_comm J 2, pow_mul, ← mul_pow]
    norm_num
  have hC := abs_curlFaceTerm_le (ω J) (κ := 2 * γ * (1 / 2) ^ J) (by positivity) (hp J)
    (fun x μ ↦ (sloped_step_abs hγ hγ8 hω J x μ).1)
    (fun x μ ↦ (sloped_step_abs hγ hγ8 hω J x μ).2) (gaugedPot Nc u J) (t := 1 / 4)
    (by norm_num)
  rw [wCurlSq_gaugedPot] at hC
  have hC' : |curlFaceTerm (ω J) (gaugedPot Nc u J)| ≤
      1 / 4 * wCurlSq (ω J) (u J) + 96 * γ ^ 2 * n := by
    refine hC.trans (add_le_add le_rfl ?_)
    have h5 := mul_le_mul_of_nonneg_left (hends J le_rfl).2
      (show 0 ≤ 6 * (2 * γ * (1 / 2) ^ J) ^ 2 * (1 / 4 : ℝ)⁻¹ by positivity)
    refine h5.trans (le_of_eq ?_)
    calc 6 * (2 * γ * (1 / 2) ^ J) ^ 2 * (1 / 4 : ℝ)⁻¹ * (4 ^ J * n)
        = 96 * γ ^ 2 * n * (((1 / 2 : ℝ) ^ J) ^ 2 * 4 ^ J) := by ring
      _ = 96 * γ ^ 2 * n := by rw [h4J, mul_one]
  have hT : wPair (ω J) (h J) (gaugedPot Nc u J) =
      wCurlSq (ω J) (u J) + curlFaceTerm (ω J) (gaugedPot Nc u J) := by
    rw [wPair_eq_wCurlSq_add hg.top, wCurlSq_gaugedPot]
  have hC2 := (abs_le.mp hC').1
  have hclose := close_energy (g := γ) (K := endConst amin) hE0 hB0 hN0 hA hK1 hγ
    (hγ3.trans (by norm_num)) hHE hn0 (by linarith) (le_of_eq hnd) (by
      have h5 := mul_le_mul_of_nonneg_right hγ1
        (show 0 ≤ 10000 * endConst amin * (1 + amax) by positivity)
      rwa [avgSlope_mul hA] at h5)
  constructor
  · refine hHE.trans (mul_le_mul_of_nonneg_left ?_ hA.le)
    linarith
  · linarith

/-- **A CHAIN OF BLOCK AVERAGES IN WEIGHTED NORMS, AT EVERY DEPTH.** For any averages with the laws,
    a coarsest sharpness of at most `amax`, compliances of at most `amin⁻¹` that may vanish,
    every depth `J ≥ 1` and weights with a slope up to `avgSlope amin amax`: at every level the
    weighted curl form of the potential, `4 ^ (-i)` times the weighted squared norm of the
    potential in the gauge of the lifts and `4 ^ i` times the weighted squared norm of the current
    are at most `avgConst amin amax` times the weighted squared norm of the coarsest potential. -/
theorem free_weighted_bounds (hc : AvgChain (fun i ↦ scaleBox4D i Nc) S J a h u)
    (hJ : 1 ≤ J) (hS : ∀ i, StepLaws (S i) 7) {amin amax : ℝ} (ha0 : 0 < amin)
    (ha : ∀ i, i < J → 0 ≤ (a i)⁻¹ ∧ (a i)⁻¹ ≤ amin⁻¹)
    (hf : 0 < a 0 ∧ a 0 ≤ amax) (hγ : 0 ≤ γ) (hγ1 : γ ≤ avgSlope amin amax)
    (hω : SlopedWeights Nc γ ω)
    (hw : ∀ i, NearWeights (Nc := scaleBox4D i Nc) (Nf := scaleBox4D (i + 1) Nc) (ω i)
      (ω (i + 1)) (stepFactor γ i)) :
    ∀ i, i ≤ J →
      wCurlSq (ω i) (u i) ≤ avgConst amin amax * wNormSq (ω 0) (u 0) ∧
      wNormSq (ω i) (gaugedPot Nc u i) ≤ 4 ^ i * (avgConst amin amax * wNormSq (ω 0) (u 0)) ∧
      4 ^ i * wNormSq (ω i) (h i) ≤ avgConst amin amax * wNormSq (ω 0) (u 0) := by
  have hA : 0 < amax := hf.1.trans_le hf.2
  have hγ3 : γ ≤ 1 / 1000 := hγ1.trans (avgSlope_le hA)
  have hp : ∀ i x, 0 ≤ ω i x := fun i x ↦ (hω.pos i x).le
  have hN0 := wNormSq_nn (hp 0) (u 0)
  obtain ⟨hW, hB⟩ := free_energy_close hc hJ hS ha0 ha hf hγ hγ1 hω hw
  have hends := free_levels_le hc hS ha0 ha hγ hγ3 hω hw
  have hK := endConst_ge amin
  have hsum : wNormSq (ω 0) (u 0) + wCurlSq (ω J) (u J) + wNormSq (ω 0) (h 0) ≤
      5 * (1 + amax) ^ 2 * wNormSq (ω 0) (u 0) := by
    nlinarith [mul_nonneg hA.le hN0, mul_nonneg (mul_nonneg hA.le hA.le) hN0]
  have hC : endConst amin * (wNormSq (ω 0) (u 0) + wCurlSq (ω J) (u J) + wNormSq (ω 0) (h 0)) ≤
      avgConst amin amax * wNormSq (ω 0) (u 0) := by
    refine (mul_le_mul_of_nonneg_left hsum (by linarith)).trans (le_of_eq ?_)
    unfold avgConst
    ring
  intro i hi
  obtain ⟨k1, k2⟩ := hends i hi
  refine ⟨k1.trans hC, k2.trans (mul_le_mul_of_nonneg_left hC (by positivity)), ?_⟩
  refine (hc.current_le hS hγ hγ3 hω hw i hi).trans (le_trans ?_ hC)
  have hB0 := wCurlSq_nn (hp J) (u J)
  have hW0 := wNormSq_nn (hp 0) (h 0)
  have h1 : 24 * wNormSq (ω 0) (h 0) ≤ endConst amin * wNormSq (ω 0) (h 0) :=
    mul_le_mul_of_nonneg_right (by linarith) hW0
  have h2 : 0 ≤ endConst amin * (wNormSq (ω 0) (u 0) + wCurlSq (ω J) (u J)) :=
    mul_nonneg (by linarith) (add_nonneg hN0 hB0)
  linarith

end Close

/-! ## Section 6. The lifts of one coarse link: their sizes and their tail -/

section Lifts

variable {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
  {S : ∀ i, (Link4D (scaleBox4D (i + 1) Nc) → ℝ) →ₗ[ℝ] (Link4D (scaleBox4D i Nc) → ℝ)} {J : ℕ}
  {a : ℕ → ℝ} {h u : ∀ i, Link4D (scaleBox4D i Nc) → ℝ} {amin amax : ℝ}

/-- **THE THREE SIZES OF THE LIFT OF A COARSE FIELD THROUGH `m` BLOCK AVERAGES**, at every depth of
    the chain below and for any averages with the laws: the curl form, the squared norm and the
    squared norm of the Maxwell current of the potential of the level `m` in the gauge of the
    lifts. -/
theorem free_three_sizes (hc : AvgChain (fun i ↦ scaleBox4D i Nc) S J a h u) (hJ : 1 ≤ J)
    (hS : ∀ i, StepLaws (S i) 7) (ha0 : 0 < amin)
    (ha : ∀ i, i < J → 0 ≤ (a i)⁻¹ ∧ (a i)⁻¹ ≤ amin⁻¹)
    (hf : 0 < a 0 ∧ a 0 ≤ amax) {m : ℕ} (hm : m ≤ J) :
    coarseCurlForm (gaugedPot Nc u m) ≤ avgConst amin amax * linkNormSq (u 0) ∧
      linkNormSq (gaugedPot Nc u m) ≤ 4 ^ m * (avgConst amin amax * linkNormSq (u 0)) ∧
      4 ^ m * linkNormSq (maxwellCur (gaugedPot Nc u m)) ≤
        curlCost amin ^ 2 * (avgConst amin amax * linkNormSq (u 0)) := by
  have hA : 0 < amax := hf.1.trans_le hf.2
  have hw1 : ∀ i, NearWeights (Nc := scaleBox4D i Nc) (Nf := scaleBox4D (i + 1) Nc)
      (fun _ ↦ (1 : ℝ)) (fun _ ↦ 1) (stepFactor 0 i) := fun i ↦ by
    have h1 : stepFactor 0 i = 1 := by
      unfold stepFactor
      rw [zero_mul, mul_zero, Real.exp_zero]
    rw [h1]
    exact nearWeights_one
  obtain ⟨k1, k2, k3⟩ := free_weighted_bounds hc hJ hS ha0 ha hf le_rfl (avgSlope_pos hA).le
    (slopedWeights_one Nc) hw1 m hm
  rw [← wCurlSq_gaugedPot Nc u m, wCurlSq_one, wNormSq_one] at k1
  rw [wNormSq_one, wNormSq_one] at k2 k3
  refine ⟨k1, k2, ?_⟩
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
  have h1 : linkNormSq (maxwellCur (u m)) ≤ curlCost amin ^ 2 * linkNormSq (h m) :=
    free_maxwellCur_le hc.drop (fun _ _ ↦ rfl) (by norm_num) (fun k ↦ hS (m + k)) ha0
      fun k hk ↦ ha (m + k) (by omega)
  have e : maxwellCur (gaugedPot Nc u m) = maxwellCur (u m) := by
    have e1 : gaugedPot Nc u m - latticeGrad4D (gaugeSeq Nc u m) = u m := by
      unfold gaugedPot
      abel
    rw [← maxwellCur_sub_latticeGrad (gaugedPot Nc u m) (gaugeSeq Nc u m), e1]
  rw [e]
  calc (4 : ℝ) ^ m * linkNormSq (maxwellCur (u m))
      ≤ 4 ^ m * (curlCost amin ^ 2 * linkNormSq (h m)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = curlCost amin ^ 2 * (4 ^ m * linkNormSq (h m)) := by ring
    _ ≤ curlCost amin ^ 2 * (avgConst amin amax * linkNormSq (u 0)) :=
        mul_le_mul_of_nonneg_left k3 (sq_nonneg _)

/-- **THE CURRENTS AND THE LIFTS OF ONE COARSE LINK FALL IN THE DISTANCE AT A RATE FREE OF THE DEPTH
    AND OF THE AVERAGES.** For the chain above the field equal to one at the link `e₀` and zero at
    the others. -/
theorem free_link_decay (hc : AvgChain (fun i ↦ scaleBox4D i Nc) S J a h u) (hJ : 1 ≤ J)
    (hS : ∀ i, StepLaws (S i) 7) (ha0 : 0 < amin)
    (ha : ∀ i, i < J → 0 ≤ (a i)⁻¹ ∧ (a i)⁻¹ ≤ amin⁻¹)
    (hf : 0 < a 0 ∧ a 0 ≤ amax) (e₀ : Link4D Nc)
    (hu0 : u 0 = Pi.single e₀ (1 : ℝ)) {i : ℕ} (hi : i ≤ J) (e : Link4D (scaleBox4D i Nc)) :
    |h i e| ≤ (1 / 2) ^ i * (√(avgConst amin amax) * Real.exp (-(avgSlope amin amax *
        (1 / 2) ^ i * (siteInfDist e.1 (cornerSeq Nc e₀.1 i) : ℝ) / 2))) ∧
      |gaugedPot Nc u i e| ≤ 2 ^ i * (√(avgConst amin amax) * Real.exp (-(avgSlope amin amax *
        (1 / 2) ^ i * (siteInfDist e.1 (cornerSeq Nc e₀.1 i) : ℝ) / 2))) := by
  have hA : 0 < amax := hf.1.trans_le hf.2
  have hγ := (avgSlope_pos (amin := amin) hA).le
  have hω := slopedWeights_distWeight Nc hγ e₀.1
  obtain ⟨-, k2, k3⟩ := free_weighted_bounds hc hJ hS ha0 ha hf hγ le_rfl hω
    (fun i ↦ nearWeights_distWeight hγ e₀.1 i) i hi
  have hX : wNormSq (distWeight Nc (avgSlope amin amax) e₀.1 0) (u 0) = 1 := by
    rw [hu0]
    exact (wNormSq_single (N := Nc) (distWeight Nc (avgSlope amin amax) e₀.1 0) e₀).trans
      (distWeight_zero_self Nc (avgSlope amin amax) e₀.1)
  rw [hX, mul_one] at k2 k3
  have hpos : ∀ x, 0 ≤ distWeight Nc (avgSlope amin amax) e₀.1 i x := fun x ↦ (hω.pos i x).le
  have j2 := (weight_mul_sq_le_wNormSq _ hpos (gaugedPot Nc u i) e).trans k2
  have j3 := (mul_le_mul_of_nonneg_left (weight_mul_sq_le_wNormSq _ hpos (h i) e)
    (show (0 : ℝ) ≤ 4 ^ i by positivity)).trans k3
  have e4 : (4 : ℝ) ^ i = 2 ^ i * 2 ^ i := by rw [← mul_pow]; norm_num
  have e2 : (2 : ℝ) ^ i * (1 / 2) ^ i = 1 := by rw [← mul_pow]; norm_num
  have h2p : (0 : ℝ) < 2 ^ i := by positivity
  have hhp : (0 : ℝ) < (1 / 2) ^ i := by positivity
  constructor
  · have m1 : Real.exp (avgSlope amin amax * (1 / 2) ^ i *
        (siteInfDist e.1 (cornerSeq Nc e₀.1 i) : ℝ)) * (2 ^ i * h i e) ^ 2 ≤
        avgConst amin amax := by
      refine le_trans (le_of_eq ?_) j3
      unfold distWeight
      rw [e4]
      ring
    have m2 := mul_le_mul_of_nonneg_left (abs_le_of_exp_mul_sq_le m1) hhp.le
    rw [abs_mul, abs_of_pos h2p, ← mul_assoc, mul_comm ((1 / 2 : ℝ) ^ i), e2, one_mul] at m2
    exact m2
  · have m1 : Real.exp (avgSlope amin amax * (1 / 2) ^ i *
        (siteInfDist e.1 (cornerSeq Nc e₀.1 i) : ℝ)) * ((1 / 2) ^ i * gaugedPot Nc u i e) ^ 2 ≤
        avgConst amin amax := by
      have m3 := mul_le_mul_of_nonneg_left j2 (show (0 : ℝ) ≤ (1 / 2) ^ i * (1 / 2) ^ i by
        positivity)
      have m4 : (1 / 2 : ℝ) ^ i * (1 / 2) ^ i * (4 ^ i * avgConst amin amax) =
          avgConst amin amax := by
        rw [e4]
        calc (1 / 2 : ℝ) ^ i * (1 / 2) ^ i * (2 ^ i * 2 ^ i * avgConst amin amax)
            = (2 ^ i * (1 / 2) ^ i) * (2 ^ i * (1 / 2) ^ i) * avgConst amin amax := by ring
          _ = avgConst amin amax := by rw [e2]; ring
      rw [m4] at m3
      refine le_trans (le_of_eq ?_) m3
      unfold distWeight
      ring
    have m2 := mul_le_mul_of_nonneg_left (abs_le_of_exp_mul_sq_le m1) h2p.le
    rw [abs_mul, abs_of_pos hhp, ← mul_assoc, e2, one_mul] at m2
    exact m2

/-- **THE LIFT OF ONE COARSE LINK THROUGH `m` BLOCK AVERAGES HAS ITS SIZES AND ITS TAIL**, with
    numbers of the sharpnesses alone: free of the depth of the chain and of the averages. -/
theorem free_tailedLift (hc : AvgChain (fun i ↦ scaleBox4D i Nc) S J a h u) (hJ : 1 ≤ J)
    (hS : ∀ i, StepLaws (S i) 7) (ha0 : 0 < amin)
    (ha : ∀ i, i < J → 0 ≤ (a i)⁻¹ ∧ (a i)⁻¹ ≤ amin⁻¹)
    (hf : 0 < a 0 ∧ a 0 ≤ amax) {m : ℕ} (hm : m ≤ J) {e₀ : Link4D Nc}
    (hu0 : u 0 = Pi.single e₀ (1 : ℝ)) :
    TailedLift Nc m (avgAmp amin amax) √(avgConst amin amax) (avgRate amin amax) e₀
      (gaugedPot Nc u m) := by
  have hAm : 0 < amax := hf.1.trans_le hf.2
  obtain ⟨k1, k2, k3⟩ := free_three_sizes hc hJ hS ha0 ha hf hm
  have hX : linkNormSq (u 0) = 1 := by
    rw [hu0]
    exact linkNormSq_single_one (N := Nc) e₀
  rw [hX, mul_one] at k1 k2 k3
  have hC := avgConst_pos (amin := amin) hAm
  have hκ := curlCost_pos ha0
  have hA := avgAmp_pos ha0 hAm
  have hsq : √(avgConst amin amax) ^ 2 = avgConst amin amax := Real.sq_sqrt hC.le
  have hs0 : 0 ≤ √(avgConst amin amax) := Real.sqrt_nonneg _
  have hq : (0 : ℝ) < (1 / 2) ^ m := by positivity
  have hqL : (1 / 2 : ℝ) ^ m * 2 ^ m = 1 := by
    rw [← mul_pow]
    norm_num
  have h4L : (4 : ℝ) ^ m = 2 ^ m * 2 ^ m := by
    rw [← mul_pow]
    norm_num
  have hAC : √(avgConst amin amax) ≤ avgAmp amin amax :=
    le_mul_of_one_le_right hs0 (by linarith)
  have hAK : √(avgConst amin amax) * curlCost amin ≤ avgAmp amin amax :=
    mul_le_mul_of_nonneg_left (by linarith) hs0
  have hAinv : avgAmp amin amax / (1 / 2) ^ m = avgAmp amin amax * 2 ^ m := by
    rw [div_eq_iff hq.ne', mul_assoc, mul_comm ((2 : ℝ) ^ m), hqL, mul_one]
  refine ⟨⟨hA.le, mul_nonneg hA.le hq.le, div_nonneg hA.le hq.le, ?_, ?_, ?_⟩, fun ℓ ↦ ?_⟩
  · calc coarseCurlForm (gaugedPot Nc u m) ≤ avgConst amin amax := k1
      _ = √(avgConst amin amax) ^ 2 := hsq.symm
      _ ≤ avgAmp amin amax ^ 2 := pow_le_pow_left₀ hs0 hAC 2
  · have e1 : linkNormSq (maxwellCur (gaugedPot Nc u m)) =
        ((1 / 2 : ℝ) ^ m) ^ 2 * (4 ^ m * linkNormSq (maxwellCur (gaugedPot Nc u m))) := by
      rw [h4L]
      calc linkNormSq (maxwellCur (gaugedPot Nc u m))
          = ((1 / 2 : ℝ) ^ m * 2 ^ m) ^ 2 * linkNormSq (maxwellCur (gaugedPot Nc u m)) := by
            rw [hqL]
            ring
        _ = ((1 / 2 : ℝ) ^ m) ^ 2 *
            (2 ^ m * 2 ^ m * linkNormSq (maxwellCur (gaugedPot Nc u m))) := by ring
    rw [e1]
    calc ((1 / 2 : ℝ) ^ m) ^ 2 * (4 ^ m * linkNormSq (maxwellCur (gaugedPot Nc u m)))
        ≤ ((1 / 2 : ℝ) ^ m) ^ 2 * (curlCost amin ^ 2 * avgConst amin amax) :=
          mul_le_mul_of_nonneg_left k3 (sq_nonneg _)
      _ = ((1 / 2 : ℝ) ^ m) ^ 2 * (curlCost amin ^ 2 * √(avgConst amin amax) ^ 2) := by rw [hsq]
      _ = (√(avgConst amin amax) * curlCost amin * (1 / 2) ^ m) ^ 2 := by ring
      _ ≤ (avgAmp amin amax * (1 / 2) ^ m) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg (mul_nonneg hs0 hκ.le) hq.le)
            (mul_le_mul_of_nonneg_right hAK hq.le) 2
  · rw [hAinv]
    calc linkNormSq (gaugedPot Nc u m) ≤ 4 ^ m * avgConst amin amax := k2
      _ = (√(avgConst amin amax) * 2 ^ m) ^ 2 := by
          rw [h4L, mul_pow, hsq]
          ring
      _ ≤ (avgAmp amin amax * 2 ^ m) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hAC (by positivity)) 2
  · have h1 := (free_link_decay hc hJ hS ha0 ha hf e₀ hu0 hm ℓ).2
    have e : avgSlope amin amax * (1 / 2) ^ m *
        (siteInfDist ℓ.1 (cornerSeq Nc e₀.1 m) : ℝ) / 2 =
        4 * avgRate amin amax * ((siteInfDist ℓ.1 (cornerSeq Nc e₀.1 m) : ℝ) / 2 ^ m) := by
      unfold avgRate
      rw [one_div, inv_pow]
      ring
    rwa [e, ← mul_assoc] at h1

end Lifts

/-! ## Section 7. The lifts through a tower of framed block steps -/

section Tower

variable (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]

/-- **THE LIFTS OF ONE COARSE LINK THROUGH A TOWER OF FRAMED BLOCK STEPS.** The averages of all
    steps of side two are those over the sixteen offsets; the sharpness `a i` is `0` at the steps
    inside a framed block step, which carry no noise, and at least `amin` at the first of each
    framed step. There is a chain above the field equal to one at the link `e₀` and zero at the
    others, and its potentials in the gauge of the lifts have their sizes and their tail at every
    level, with numbers of `amin` and `amax` alone: free of the number of the steps and of their
    sides. -/
theorem exists_tailedLifts_offset {a : ℕ → ℝ} {amin amax : ℝ} (ha0 : 0 < amin)
    (ha : ∀ i, a i = 0 ∨ amin ≤ a i) (hf : 0 < a 0 ∧ a 0 ≤ amax) {J : ℕ} (hJ : 1 ≤ J)
    (e₀ : Link4D Nc) :
    ∃ h u : ∀ i, Link4D (scaleBox4D i Nc) → ℝ, AvgChain (fun i ↦ scaleBox4D i Nc)
        (fun i ↦ offsetLin (scaleBox4D i Nc) (scaleBox4D (i + 1) Nc)) J a h u ∧
      u 0 = Pi.single e₀ (1 : ℝ) ∧ ∀ m, m ≤ J →
        TailedLift Nc m (avgAmp amin amax) √(avgConst amin amax) (avgRate amin amax) e₀
          (gaugedPot Nc u m) := by
  have hS : ∀ i, StepLaws (offsetLin (scaleBox4D i Nc) (scaleBox4D (i + 1) Nc)) 7 :=
    fun i ↦ (stepLaws_offsetLin fun _ ↦ rfl).mono (by norm_num)
  obtain ⟨H, U, hHU⟩ := exists_linear_avgChain_free (fun i ↦ scaleBox4D i Nc)
    (fun i ↦ offsetLin (scaleBox4D i Nc) (scaleBox4D (i + 1) Nc)) (a := a) (fun i ↦ by
      rcases ha i with h | h
      · exact Or.inr ⟨h, offsetLin_surjective fun _ ↦ rfl⟩
      · exact Or.inl (ha0.trans_le h)) J
  obtain ⟨hU0, hc⟩ := hHU (Pi.single e₀ (1 : ℝ))
  refine ⟨_, _, hc, hU0, fun m hm ↦ free_tailedLift hc hJ hS ha0 (fun i _ ↦ ?_) hf hm hU0⟩
  rcases ha i with h | h
  · rw [h, inv_zero]
    exact ⟨le_rfl, (inv_pos.mpr ha0).le⟩
  · exact ⟨inv_nonneg.mpr (ha0.le.trans h), inv_anti₀ ha0 h⟩

/-- **THE FORM OF A TOWER OF FRAMED BLOCK STEPS FROM BELOW BY THE CURL FORM**: the pairing of the
    current of a chain with its coarse field, which is the least energy of the finer fields above
    it, is at least the curl form of the coarse field over `curlCost amin`, at every depth. -/
theorem curl_le_form_offset {a : ℕ → ℝ} {amin : ℝ} (ha0 : 0 < amin)
    (ha : ∀ i, a i = 0 ∨ amin ≤ a i) {J : ℕ} {h u : ∀ i, Link4D (scaleBox4D i Nc) → ℝ}
    (hc : AvgChain (fun i ↦ scaleBox4D i Nc)
      (fun i ↦ offsetLin (scaleBox4D i Nc) (scaleBox4D (i + 1) Nc)) J a h u) :
    coarseCurlForm (u 0) ≤ curlCost amin * linkPair (h 0) (u 0) := by
  refine free_curl_le_energy hc (fun _ _ ↦ rfl) le_rfl
    (fun i ↦ stepLaws_offsetLin fun _ ↦ rfl) ha0 fun i _ ↦ ?_
  rcases ha i with h | h
  · rw [h, inv_zero]
    exact ⟨le_rfl, (inv_pos.mpr ha0).le⟩
  · exact ⟨inv_nonneg.mpr (ha0.le.trans h), inv_anti₀ ha0 h⟩

end Tower

end

end Aperanton.LiftsThroughATowerOfFramedBlockStepsWhoseInnerStepsCarryNoNoise4D
