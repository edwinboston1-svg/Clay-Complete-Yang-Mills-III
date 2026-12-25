/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CutLayerOfSU2LessTheTermsOfTheFourLinkWalksIsASumOverTheOtherChoicesOfSpins4D
import Aperanton.ClassesOfThePairsOfSquaresOfTheSliceOfSideFourAndTheSharperSumOverThePairs4D
import Aperanton.CentredFormOfAnExpansionFromItsNearPairsAndTheVariancesOfTheConditionalMeans4D

/-!
# The second rung of SU(2) from the sum over the pairs of the other choices of spins of the layer

WHAT IT BINDS. `cenForm μ ρ ℓ ℓ`, the centred form of a kernel under a weight (root 2015), with
the root of the centred form of a sum and of a small kernel (root 2257); `wcov μ ρ f g`, the
covariance under the weight in the units of the square of its total (root 2430);
`restKernel β (walkCoef β) walkFam`, the layer of Wilson's weight of SU(2) less its level times
the terms of the 240 closed walks of four links of the slice of side four (roots 2340, 2356);
the split of the cut layer into those terms and the sum over the other choices of spins with the
coefficients `restCoef` (root 2473); the distance of the cut layer from the layer (root 2259);
the second rung of SU(2) from the rest of the layer (root 2405).

WHAT IT PROVES.
* `cenForm_le_sq_of_approx`: A CEILING OF THE CENTRED FORM CARRIED TO A UNIFORM LIMIT. On a
  compact space, for continuous symmetric kernels `k N` that converge uniformly to a continuous
  symmetric kernel `ℓ`: if the centred form of every `k N` is at most `B²`, `B ≥ 0`, the centred
  form of `ℓ` is at most `B²`.
* `cenForm_le_of_rankOne_approx`: the same for kernels `v * ∑ i, a N i * (F N i x * F N i y)`
  over finite families of continuous functions: if for every `N` the sum over the pairs of
  `a N i * a N j * wcov (F N i) (F N j) ^ 2` is at most `C q⁴`, `q` the total of the weight, the
  centred form of the limit is at most `C (v q²)²`.
* `restKernel_sub_eq`: on the slice of side four the rest of the layer less its level times the
  sum over the indices with the coefficients of the rest is the level times the difference of
  the layer over its level and the cut layer.
* `cenForm_restKernel_le_of_other_choices`: THE CENTRED FORM OF THE REST OF THE LAYER FROM THE
  OTHER CHOICES. If for every `N` the sum over the pairs of indices of
  `restCoef β N i * restCoef β N j * wcov (ft i) (ft j) ^ 2` under the weight of the slice is at
  most `C q⁴`, the centred form of the rest of the layer is at most `C (vac q²)²`.
* `su2_second_rung_from_tenth_of_other_choices`: THE SECOND RUNG OF SU(2) FROM THE START `1/10`
  FROM THE OTHER CHOICES. If on the window `0.48890 ≤ β ≤ 0.48892` those sums are at most
  `61/10000 q⁴` for every `N`, the second point of the orbit of `1/10` is a cold coupling.

THE PROOF. The root of the centred form is subadditive and at most `q²` times the size of a
kernel, so a ceiling passes to a uniform limit; the centred form of a sum of products is the sum
over the pairs of the squares of the covariances (roots 2015, 2430); the cut layers converge to
the layer over its level uniformly, and by the split of root 2473 the cut layer less the terms
of the 240 walks is the sum over the indices with the coefficients of the rest.

THE CONSTANT AT THE VALUES ITS HYPOTHESES FORCE: `61/10000` is the ceiling that root 2405 leaves
for the rest (`(√(61/10000) + √(61/10000))² < 49/2000`); the diagonal of the sum over the simple
walks of six links alone is `2560 t¹²` times the squares of their variances, about `7.4 · 10⁻⁵`
at `t = 0.2353`.

THE CONTROLS: the hypothesis is asked for every `N` and the cut spins enter the indices only;
with `C = 0` the statement says that a layer whose other choices all have covariance zero is the
level times the terms of the walks and a kernel of centred form zero.

THE FIELD IT WORKS TOWARDS. The second rung of the first premise `ColdSchedule F M b e` of the
end theorem (root 1594) for SU(2): the hypothesis `hrest` of root 2405 in the form of a sum over
the pairs of the squares of the covariances of functions of one slice, with coefficients that
are not negative, on which the step of roots 2430 and 2436 acts (the pairs with no common link
are paid by the conditional means).

Entered on the fast path (the order of 2026-12-22): the probe and its forged claim are owed.
-/

set_option autoImplicit false

open Filter MeasureTheory Topology

namespace Aperanton.SecondRungFromTheOtherChoices4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ColdGainOneTargetWeakCoupling4D
open Aperanton.FinishLineOnOneColdSequenceWithSummableTwoLoopSteps4D
open Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D
open Aperanton.FinishLineOnEveryReducedFormAtOnceWithTheEntryBoxFromDecimation4D
open Aperanton.FirstRungsOfTheColdOrbitAreColdCouplingsAndTheFirstRungOfSU2OnTheSideTwo4D
open Aperanton.FirstRungOfSU2FromTheNormalisedTraceOfTheSliceAtTheTimeTwo4D
open Aperanton.ThreeTotalsOfTheWilsonSliceAtTheTimeTwoCarriedToEveryLargeTruncation4D
open Aperanton.ExactLayerBoundOfTheWilsonSliceCarriedToEveryLargeTruncation4D
open Aperanton.VacuumOfTheWilsonLayerAndTheFirstRungInTheUnitsOfTheLawOfTheSlice4D
open Aperanton.FirstRungOfSU2FromTheStartOneTenthOnAnIntervalOfCouplings4D
open Aperanton.TrialWaveProjectedOutOfTheWilsonSliceAtTheTimeTwo4D
open Aperanton.SwapDefectEnlargement Aperanton.OptimalFourDimSymBoxContraction4D
open Aperanton.TraceRung
open Aperanton.BondMoveDecimation4D (Plane4 spatW continuous_spatW)
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.CentredTotalsOfASliceAreASumOfSquaresOverAnExpansionOfTheLayer4D
open Aperanton.CentredFormsOfTwoExpansionsOverTheSameFunctions4D (sqrt_cenForm_add_le
  sqrt_cenForm_le_of_abs_le)
open Aperanton.CentredFormFromNearPairsAndConditionalMeans4D (wcov cenForm_rankOne_sum_eq_wcov)
open Aperanton.CharactersOfClosedWalksAreOrthonormalAndTheLayerLessTheirTermsIsOfPositiveType4D
  (layerOf_wilsonP_comm)
open Aperanton.SquareMeanOfSU2OnTheSlice4D (continuous_wilsonP)
open Aperanton.SecondRungFromFourLinkWalksAndTheRest4D (restKernel)
open Aperanton.PairsOfFourLinkWalksAtTheSecondWindow4D (WalkIdx walkFam walkCoef
  continuous_walkFam)
open Aperanton.ClassesOfPairsOfSquares4D (su2_second_rung_from_tenth_of_rest_classes_at)
open Aperanton.LayerOfSU2WithItsWeightCutAtASpin4D (cutL cutErr abs_layer_sub_cutL_le
  tendsto_layerErr eventually_cut)
open Aperanton.SpinExpansionOfTheCutLayerOfSU2 (Idx ft continuous_ft)
open Aperanton.CutLayerLessTheFourLinkWalks4D (restCoef cutL_eq_walks_add_rest)

noncomputable section

/-! ## Section 1. A ceiling of the centred form carried to a uniform limit -/

section General

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]

/-- **A ceiling of the centred form carried to a uniform limit.** -/
theorem cenForm_le_sq_of_approx {ρ : X → ℝ} (hρ : Continuous ρ) (hρ0 : ∀ x, 0 ≤ ρ x) {B : ℝ}
    (hB : 0 ≤ B) (ℓ : X → X → ℝ) (hℓ : Continuous fun p : X × X ↦ ℓ p.1 p.2)
    (hℓs : ∀ x y, ℓ x y = ℓ y x) (k : ℕ → X → X → ℝ)
    (hk : ∀ N, Continuous fun p : X × X ↦ k N p.1 p.2) (hks : ∀ N x y, k N x y = k N y x)
    (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0))
    (hd : ∀ᶠ N in atTop, ∀ x y, |ℓ x y - k N x y| ≤ δ N)
    (hcmp : ∀ N, cenForm μ ρ (k N) (k N) ≤ B ^ 2) :
    cenForm μ ρ ℓ ℓ ≤ B ^ 2 := by
  have hev : ∀ᶠ N in atTop,
      Real.sqrt (cenForm μ ρ ℓ ℓ) ≤ B + (∫ x, ρ x ∂μ) ^ 2 * |δ N| := by
    filter_upwards [hd] with N hN
    have e1 : (fun x y ↦ k N x y + (ℓ x y - k N x y)) = ℓ := by
      funext x y
      ring
    have a1 := sqrt_cenForm_add_le μ hρ hρ0 (k N) (fun x y ↦ ℓ x y - k N x y) (hk N)
      (hℓ.sub (hk N)) (hks N) (fun x y ↦ by rw [hℓs x y, hks N x y])
    rw [e1] at a1
    have a2 := sqrt_cenForm_le_of_abs_le μ hρ hρ0 (fun x y ↦ ℓ x y - k N x y)
      (hℓ.sub (hk N)) hN
    have a3 : Real.sqrt (cenForm μ ρ (k N) (k N)) ≤ B := by
      have h := Real.sqrt_le_sqrt (hcmp N)
      rwa [Real.sqrt_sq hB] at h
    linarith
  have h1 : Tendsto (fun N ↦ |δ N|) atTop (𝓝 0) := by
    have h := hδ.abs
    rwa [abs_zero] at h
  have hlim : Tendsto (fun N ↦ B + (∫ x, ρ x ∂μ) ^ 2 * |δ N|) atTop
      (𝓝 (B + (∫ x, ρ x ∂μ) ^ 2 * 0)) := (h1.const_mul _).const_add _
  have e : B + (∫ x, ρ x ∂μ) ^ 2 * 0 = B := by ring
  rw [e] at hlim
  have hfin : Real.sqrt (cenForm μ ρ ℓ ℓ) ≤ B := ge_of_tendsto hlim hev
  have n0 : 0 ≤ cenForm μ ρ ℓ ℓ := cenForm_self_nonneg μ hρ hρ0 ℓ hℓ hℓs
  calc cenForm μ ρ ℓ ℓ = Real.sqrt (cenForm μ ρ ℓ ℓ) ^ 2 := (Real.sq_sqrt n0).symm
    _ ≤ B ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hfin 2

/-- **The centred form of a uniform limit of sums of products, from the sums over the pairs of
the squares of the covariances.** -/
theorem cenForm_le_of_rankOne_approx {ρ : X → ℝ} (hρ : Continuous ρ) (hρ0 : ∀ x, 0 ≤ ρ x)
    {C v : ℝ} (hC : 0 ≤ C) (hv : 0 ≤ v) (ℓ : X → X → ℝ)
    (hℓ : Continuous fun p : X × X ↦ ℓ p.1 p.2) (hℓs : ∀ x y, ℓ x y = ℓ y x)
    {ι : ℕ → Type*} [∀ N, Fintype (ι N)] (a : ∀ N, ι N → ℝ) (F : ∀ N, ι N → X → ℝ)
    (hF : ∀ N i, Continuous (F N i)) (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0))
    (hd : ∀ᶠ N in atTop, ∀ x y,
      |ℓ x y - v * ∑ i, a N i * (F N i x * F N i y)| ≤ δ N)
    (hoth : ∀ N, ∑ i, ∑ j, a N i * a N j * wcov μ ρ (F N i) (F N j) ^ 2 ≤
      C * (∫ x, ρ x ∂μ) ^ 4) :
    cenForm μ ρ ℓ ℓ ≤ C * (v * (∫ x, ρ x ∂μ) ^ 2) ^ 2 := by
  have hB : 0 ≤ Real.sqrt C * (v * (∫ x, ρ x ∂μ) ^ 2) :=
    mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hv (sq_nonneg _))
  have hk : ∀ N, Continuous fun p : X × X ↦ v * ∑ i, a N i * (F N i p.1 * F N i p.2) :=
    fun N ↦ continuous_const.mul (continuous_finsetSum _ fun i _ ↦
      continuous_const.mul (((hF N i).comp continuous_fst).mul ((hF N i).comp continuous_snd)))
  have hks : ∀ (N : ℕ) (x y : X), v * ∑ i, a N i * (F N i x * F N i y) =
      v * ∑ i, a N i * (F N i y * F N i x) := fun N x y ↦ by
    have h : ∀ i : ι N, a N i * (F N i x * F N i y) = a N i * (F N i y * F N i x) :=
      fun i ↦ by ring
    rw [Finset.sum_congr rfl fun i _ ↦ h i]
  have hcmp : ∀ N, cenForm μ ρ (fun x y ↦ v * ∑ i, a N i * (F N i x * F N i y))
      (fun x y ↦ v * ∑ i, a N i * (F N i x * F N i y)) ≤
      (Real.sqrt C * (v * (∫ x, ρ x ∂μ) ^ 2)) ^ 2 := fun N ↦ by
    rw [cenForm_const_mul_self, cenForm_rankOne_sum_eq_wcov μ hρ (a N) (F N) (hF N)]
    calc v ^ 2 * ∑ i, ∑ j, a N i * a N j * wcov μ ρ (F N i) (F N j) ^ 2
        ≤ v ^ 2 * (C * (∫ x, ρ x ∂μ) ^ 4) :=
          mul_le_mul_of_nonneg_left (hoth N) (sq_nonneg _)
      _ = (Real.sqrt C * (v * (∫ x, ρ x ∂μ) ^ 2)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hC]
          ring
  have hmain := cenForm_le_sq_of_approx μ hρ hρ0 hB ℓ hℓ hℓs
    (fun N x y ↦ v * ∑ i, a N i * (F N i x * F N i y)) hk hks δ hδ hd hcmp
  calc cenForm μ ρ ℓ ℓ ≤ (Real.sqrt C * (v * (∫ x, ρ x ∂μ) ^ 2)) ^ 2 := hmain
    _ = C * (v * (∫ x, ρ x ∂μ) ^ 2) ^ 2 := by rw [mul_pow, Real.sq_sqrt hC]

end General

/-! ## Section 2. The rest of the layer of SU(2) on the slice of side four -/

local notation "χ" => charPlaq SU2Group su2FundRep

local notation "su2Car" =>
  (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
    su2_carrier_faithful)

local notation "M4" => (fun _ : Fin 3 ↦ 2 * 2)

/-- The rest of the layer less its level times the sum over the indices with the coefficients of
the rest: the level times the difference of the layer over its level and the cut layer. -/
theorem restKernel_sub_eq (β : ℝ) (N : ℕ) (V W : Link3D M4 → SU2Group) :
    restKernel β (walkCoef β) walkFam V W -
        vacLevel SU2Group M4 (wilsonP χ β) *
          ∑ i : Idx M4 (N + 1), restCoef β N i * (ft i V * ft i W) =
      vacLevel SU2Group M4 (wilsonP χ β) *
        (layerOf SU2Group M4 (wilsonP χ β) V W / vacLevel SU2Group M4 (wilsonP χ β) -
          cutL (N + 1) β V W) := by
  have hw : ∀ p, Continuous (wilsonP χ β p) := fun p ↦ continuous_wilsonP β p
  have hpos : ∀ p g, 0 < wilsonP χ β p g := fun _ _ ↦ Real.exp_pos _
  have hvac : vacLevel SU2Group M4 (wilsonP χ β) ≠ 0 := (vacLevel_pos SU2Group hw hpos).ne'
  have e1 : layerOf SU2Group M4 (wilsonP χ β) V W / vacLevel SU2Group M4 (wilsonP χ β) *
      vacLevel SU2Group M4 (wilsonP χ β) = layerOf SU2Group M4 (wilsonP χ β) V W :=
    div_mul_cancel₀ _ hvac
  unfold restKernel
  rw [cutL_eq_walks_add_rest]
  linear_combination (-1 : ℝ) * e1

/-- **The centred form of the rest of the layer from the sums over the pairs of the other
choices of spins.** -/
theorem cenForm_restKernel_le_of_other_choices {β C : ℝ} (hC : 0 ≤ C)
    (hoth : ∀ N : ℕ, ∑ i : Idx M4 (N + 1), ∑ j : Idx M4 (N + 1),
        restCoef β N i * restCoef β N j *
          wcov (sliceHaar3D SU2Group M4) (spatW SU2Group (wilsonP χ β)) (ft i) (ft j) ^ 2 ≤
      C * (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)) ^ 4) :
    cenForm (sliceHaar3D SU2Group M4) (spatW SU2Group (wilsonP χ β))
        (restKernel β (walkCoef β) walkFam) (restKernel β (walkCoef β) walkFam) ≤
      C * (vacLevel SU2Group M4 (wilsonP χ β) *
        (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)) ^ 2) ^ 2 := by
  have hw : ∀ p, Continuous (wilsonP χ β p) := fun p ↦ continuous_wilsonP β p
  have hpos : ∀ p g, 0 < wilsonP χ β p g := fun _ _ ↦ Real.exp_pos _
  have hρ : Continuous (spatW SU2Group (wilsonP χ β) : (Link3D M4 → SU2Group) → ℝ) :=
    continuous_spatW SU2Group hw
  have hρ0 : ∀ V : Link3D M4 → SU2Group, 0 ≤ spatW SU2Group (wilsonP χ β) V := fun V ↦ by
    unfold spatW
    exact Finset.prod_nonneg fun _ _ ↦ (hpos _ _).le
  have hvac : 0 < vacLevel SU2Group M4 (wilsonP χ β) := vacLevel_pos SU2Group hw hpos
  have hKc : Continuous fun p : (Link3D M4 → SU2Group) × (Link3D M4 → SU2Group) ↦
      vacLevel SU2Group M4 (wilsonP χ β) *
        ∑ i, walkCoef β i * (walkFam i p.1 * walkFam i p.2) :=
    continuous_const.mul (continuous_finsetSum _ fun i _ ↦
      continuous_const.mul (((continuous_walkFam i).comp continuous_fst).mul
        ((continuous_walkFam i).comp continuous_snd)))
  have hRc : Continuous fun p : (Link3D M4 → SU2Group) × (Link3D M4 → SU2Group) ↦
      restKernel β (walkCoef β) walkFam p.1 p.2 := by
    unfold restKernel
    exact (continuous_layerOf SU2Group hw).sub hKc
  have hKs : ∀ V W : Link3D M4 → SU2Group,
      vacLevel SU2Group M4 (wilsonP χ β) * ∑ i, walkCoef β i * (walkFam i V * walkFam i W) =
        vacLevel SU2Group M4 (wilsonP χ β) *
          ∑ i, walkCoef β i * (walkFam i W * walkFam i V) := fun V W ↦
    congrArg (fun r ↦ vacLevel SU2Group M4 (wilsonP χ β) * r)
      (Finset.sum_congr rfl fun i _ ↦ by ring)
  have hRs : ∀ V W : Link3D M4 → SU2Group,
      restKernel β (walkCoef β) walkFam V W = restKernel β (walkCoef β) walkFam W V :=
    fun V W ↦ by
      unfold restKernel
      rw [layerOf_wilsonP_comm β V W, hKs V W]
  have hδ0 : Tendsto (fun N : ℕ ↦ (Real.exp (2 * |β|) + cutErr (N + 1 + 1) β) ^
      (Finset.univ : Finset (Link3D M4)).card -
      Real.exp (2 * |β|) ^ (Finset.univ : Finset (Link3D M4)).card) atTop (𝓝 0) :=
    (tendsto_layerErr β _).comp (tendsto_add_atTop_nat 1)
  have hδ : Tendsto (fun N : ℕ ↦ vacLevel SU2Group M4 (wilsonP χ β) *
      ((Real.exp (2 * |β|) + cutErr (N + 1 + 1) β) ^ (Finset.univ : Finset (Link3D M4)).card -
        Real.exp (2 * |β|) ^ (Finset.univ : Finset (Link3D M4)).card)) atTop (𝓝 0) := by
    have h := hδ0.const_mul (vacLevel SU2Group M4 (wilsonP χ β))
    rwa [mul_zero] at h
  have hd : ∀ᶠ N : ℕ in atTop, ∀ V W : Link3D M4 → SU2Group,
      |restKernel β (walkCoef β) walkFam V W -
          vacLevel SU2Group M4 (wilsonP χ β) *
            ∑ i : Idx M4 (N + 1), restCoef β N i * (ft i V * ft i W)| ≤
        vacLevel SU2Group M4 (wilsonP χ β) *
          ((Real.exp (2 * |β|) + cutErr (N + 1 + 1) β) ^
              (Finset.univ : Finset (Link3D M4)).card -
            Real.exp (2 * |β|) ^ (Finset.univ : Finset (Link3D M4)).card) := by
    filter_upwards [eventually_cut β] with N hN V W
    have hN1 : 2 * |β| ≤ (((N + 1 : ℕ) : ℝ) + 2) / 2 := by
      push_cast
      linarith
    rw [restKernel_sub_eq β N V W, abs_mul, abs_of_pos hvac]
    exact mul_le_mul_of_nonneg_left (abs_layer_sub_cutL_le hN1 V W) hvac.le
  exact cenForm_le_of_rankOne_approx (sliceHaar3D SU2Group M4) hρ hρ0 hC hvac.le
    (restKernel β (walkCoef β) walkFam) hRc hRs (ι := fun N ↦ Idx M4 (N + 1))
    (fun N ↦ restCoef β N) (fun _ ↦ ft) (fun _ i ↦ continuous_ft i) _ hδ hd hoth

/-- **The second rung of SU(2) from the start `1/10`, from the sums over the pairs of the other
choices of spins of the layer.** -/
theorem su2_second_rung_from_tenth_of_other_choices
    (hoth : ∀ β : ℝ, 48890 / 100000 ≤ β → β ≤ 48892 / 100000 → ∀ N : ℕ,
      ∑ i : Idx M4 (N + 1), ∑ j : Idx M4 (N + 1), restCoef β N i * restCoef β N j *
          wcov (sliceHaar3D SU2Group M4) (spatW SU2Group (wilsonP χ β)) (ft i) (ft j) ^ 2 ≤
        61 / 10000 * (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)) ^ 4) :
    ColdCoupling (swapDefect4D SU2Group (su2Car).wilsonPlaq)
      (carrierTwoLoopStep su2Car (carrierTwoLoopStep su2Car (1 / 10))) :=
  su2_second_rung_from_tenth_of_rest_classes_at fun β h1 h2 ↦
    cenForm_restKernel_le_of_other_choices (by norm_num) (hoth β h1 h2)

end

end Aperanton.SecondRungFromTheOtherChoices4D
