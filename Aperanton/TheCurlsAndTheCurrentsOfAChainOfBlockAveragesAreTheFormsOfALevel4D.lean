/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.LiftsThroughATowerOfFramedBlockStepsWhoseInnerStepsCarryNoNoise4D
import Aperanton.TheFormsOfALevelGiveTheRowsOfOneBoxWithNumbersFreeOfTheVolume4D
/-!
# The curls and the currents of a chain of block averages are the forms of a level

Namespace `Aperanton.TheCurlsAndTheCurrentsOfAChainOfBlockAveragesAreTheFormsOfALevel4D`.

## What it binds

`cellOf Nc i x`: the coarse site whose cell contains the site `x` of the level `i`.
`chainForm H U a J`: the linear forms of the coarsest real link field given by a chain of `J`
averages of side two: the curl of the finest potential at each plaquette, and the current of each
level above it at each link times the root of the compliance of the step. `chainPlace`: their coarse
sites. `chainNumber`: a number of the sharpnesses.

## What it proves

1. `nearWeights_inv`, `slopedWeights_inv`: the inverses of the weights of the levels are weights of
   the levels, with the same slope and the same factors.
2. `sum_chainForm_sq`: THE SQUARES OF THE FORMS ADD UP TO THE ENERGY OF THE CHAIN, the pairing of
   the coarsest current with the coarsest field.
3. `chainForm_null`: the forms do not see gradients.
4. `chainForm_fall`: the numbers of the forms at one coarse link fall with the distance, in the
   square sum over all forms.
5. `chainForm_sees`: the square of a plaquette of the coarsest field is bounded by the squares of
   the forms near it.
6. `levelForms_of_chain`, `exists_levelForms_offset`: THE FORMS OF A LEVEL (`LevelForms`) exist for
   every tower of framed block steps, with a rate and a number free of the depth, of the sides of
   the steps and of the volume.

## The proof

The fall is the bound of a chain in norms with weights that grow with the distance from the coarse
link. The bound of a plaquette is the bound of the coarsest curls by the finest curls and the
currents, with weights that fall with the distance from the plaquette. For a gradient the energy of
the chain is zero, so each form is zero.

## The row

The comparison of the actions of two clean fields (set 1222tu) takes a family of forms with a rate
and a number. Here is that family for every level of a tower of framed block steps.

## The constants at the values the hypotheses force

At the sharpnesses `amin = amax = 1` the number is `4 * 10 ^ 21` and the rate is above
`10 ^ (- 24)`: absolute numbers, whatever the depth is.

## The controls

For a tower of one step the forms are the curls of the least fine field above the coarse one and the
noise of its links, and the sum of their squares is the least energy. The forged claim says that the
forms see every plaquette with the number zero.

## The field it works towards

The comparison of the action of a level with its quadratic part on clean fields, for the chance of a
rough place at the next level and the exchange of outsides (roots 2982, 3002) in the second
hypothesis of the end theorem of SU(2) (root 2935).

## The names it supplies

`inv_le_mul_inv_of_le`; `nearWeights_inv`; `slopedWeights_inv`; `cellOf`; `levelWeight_eq`;
`exp_cell_le`; `inv_weight_le`; `wNormSq_eq_links`; `ChainIndex`; `chainForm`; `chainPlace`;
`chainForm_inl`; `chainForm_inr`; `sum_chainForm_sq`; `plaqSum_eq_curl`; `chainNumber`;
`avgConst_ge`; `chainForm_null`; `chainForm_fall`; `chainForm_sees`; `levelForms_of_chain`;
`exists_levelForms_offset`.

## The domain of the statements

Every torus in four dimensions, every depth of at least one, all averages with the laws of a block
average; compliances that may vanish and are at most `amin⁻¹`, the first sharpness at most `amax`.
-/

set_option autoImplicit false

namespace Aperanton.TheCurlsAndTheCurrentsOfAChainOfBlockAveragesAreTheFormsOfALevel4D



noncomputable section

open Finset
open Aperanton.LatticeGaugeModel4D
open Aperanton.OneLoopBackgroundDetShift4D (linPlaqCurl)
open Aperanton.UVMultiscalePolymerDescent4D (scaleBox4D)
open Aperanton.UVCurvedFibreAndCoarseCumulant4D (siteInfDist)
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D (fineBlock4D)
open Aperanton.GaugeFormSchurComplementAndTrilinearCochainBlockStep4D (latticeGrad4D)
open Aperanton.ExactLawOfThePullInWeightedNorms4D (wNormSq levelWeight)
open Aperanton.LocalEnergyIdentityOfAChainOfPotentials4D (wCurlSq)
open Aperanton.PotentialOfACurrentUnderTheFormOfJBlockStepsWithTheSumOfTheCompliances4D
  (linkPair curlPair curlMapLin)
open Aperanton.FormOfJBlockStepsFromBelowByTheCurlFormWithTheCoefficientOneAtEveryDepth4D
  (linkPair_latticeGrad_of_closedNull)
open Aperanton.CurlsAndNormsOfThePotentialsOfAChainAtEveryLevelInWeightedNorms4D
  (SlopedWeights cornerSeq distWeight slopedWeights_distWeight exp_slope_le)
open Aperanton.EnergyIdentityOfAChainClosesInWeightedNormsAtASlopeFreeOfTheDepth4D
  (sloped_level_le)
open Aperanton.LiftsOfACoarseFieldThroughAChainOfBlockStepsAndTheirDecayFreeOfTheDepth4D
  (linkPair_eq_sum curlPair_eq_sum wNormSq_single distWeight_zero_self)
open Aperanton.OneStepLawsOfTheReflectedAndMixedBlockAveragesInWeightedNorms4D
open Aperanton.LiftsThroughAChainOfBlockAveragesWithTheLawsAndTheirSizesFreeOfTheDepth4D
open Aperanton.TheAverageOverAllOffsetsOfABlockHasTheLawsOfABlockAverage4D (offsetLin
  stepLaws_offsetLin)
open Aperanton.LiftsThroughATowerOfFramedBlockStepsWhoseInnerStepsCarryNoNoise4D
open Aperanton.APlaquetteOfACleanFieldIsBoundedByTheSquaresOfTheBoxesNearIt4D (plaqSum plaqSum_eq)
open Aperanton.ALinearFormThatDoesNotSeeGradientsIsReadInABoxInTheGaugeOfItsComb4D
  (NullOnGradients)
open Aperanton.TheFormsOfALevelGiveTheRowsOfOneBoxWithNumbersFreeOfTheVolume4D (LevelForms)

/-! ## Section 1. The weights that fall with the distance, and the coarse cell of a fine site -/

section Weights

/-- The inverses of two numbers of which the first is at most a number times the second. -/
theorem inv_le_mul_inv_of_le {s t c : ℝ} (hs : 0 < s) (ht : 0 < t) (h : s ≤ c * t) :
    t⁻¹ ≤ c * s⁻¹ := by
  rw [← div_eq_mul_inv, le_div_iff₀ hs, inv_mul_le_iff₀ ht, mul_comm t c]
  exact h

/-- **THE INVERSES OF NEAR WEIGHTS ARE NEAR WEIGHTS**, with the same factor. -/
theorem nearWeights_inv {N₁ N₂ : Fin 4 → ℕ} {ω : Site4D N₁ → ℝ} {ω' : Site4D N₂ → ℝ} {Λ : ℝ}
    (h : NearWeights ω ω' Λ) : NearWeights (fun x ↦ (ω x)⁻¹) (fun y ↦ (ω' y)⁻¹) Λ where
  pos x := inv_pos.mpr (h.pos x)
  pos' y := inv_pos.mpr (h.pos' y)
  one_le := h.one_le
  near x y hxy := ⟨inv_le_mul_inv_of_le (h.pos' y) (h.pos x) (h.near x y hxy).2,
    inv_le_mul_inv_of_le (h.pos x) (h.pos' y) (h.near x y hxy).1⟩

variable {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {γ : ℝ}

/-- **THE INVERSES OF WEIGHTS OF THE LEVELS ARE WEIGHTS OF THE LEVELS**, with the same slope. -/
theorem slopedWeights_inv {ω : ∀ i : ℕ, Site4D (scaleBox4D i Nc) → ℝ}
    (hω : SlopedWeights Nc γ ω) : SlopedWeights Nc γ fun i x ↦ (ω i x)⁻¹ where
  pos i x := inv_pos.mpr (hω.pos i x)
  fwd i x μ := inv_le_mul_inv_of_le (hω.pos i x) (hω.pos i _) (hω.back i x μ)
  back i x μ := inv_le_mul_inv_of_le (hω.pos i _) (hω.pos i x) (hω.fwd i x μ)
  fine i y := inv_le_mul_inv_of_le (hω.pos i _) (hω.pos (i + 1) y) (hω.coarse i y)
  coarse i y := inv_le_mul_inv_of_le (hω.pos (i + 1) y) (hω.pos i _) (hω.fine i y)

/-- **THE COARSE SITE OF A SITE OF A LEVEL**: its block, the block of its block, and so on up to the
    coarsest box. -/
def cellOf (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] :
    ∀ i : ℕ, Site4D (scaleBox4D i Nc) → Site4D Nc
  | 0 => fun x ↦ x
  | i + 1 => fun x ↦ cellOf Nc i
      (fineBlock4D (Nc := scaleBox4D i Nc) (Nf := scaleBox4D (i + 1) Nc) (fun _ ↦ rfl) x)

/-- The weight of a level read at the coarse site. -/
theorem levelWeight_eq (w : Site4D Nc → ℝ) (i : ℕ) :
    ∀ x : Site4D (scaleBox4D i Nc), levelWeight Nc w i x = w (cellOf Nc i x) := by
  induction i with
  | zero => exact fun x ↦ rfl
  | succ i ih =>
    exact fun x ↦ ih
      (fineBlock4D (Nc := scaleBox4D i Nc) (Nf := scaleBox4D (i + 1) Nc) (fun _ ↦ rfl) x)

/-- The exponential of the distance of the coarse site is at most the weight of the level. -/
theorem exp_cell_le (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1 / 8) (p : Site4D Nc) (i : ℕ)
    (x : Site4D (scaleBox4D i Nc)) :
    Real.exp (γ * siteInfDist (cellOf Nc i x) p) ≤ 5 / 4 * distWeight Nc γ p i x := by
  have h1 := (sloped_level_le hγ hγ1 (slopedWeights_distWeight Nc hγ p) i x).2.2
  have h2 : levelWeight Nc (distWeight Nc γ p 0) i x =
      Real.exp (γ * siteInfDist (cellOf Nc i x) p) := by
    refine (levelWeight_eq (distWeight Nc γ p 0) i x).trans ?_
    change Real.exp (γ * (1 / 2) ^ 0 * (siteInfDist (cellOf Nc i x) p : ℝ)) = _
    rw [pow_zero, mul_one]
  refine (h2.ge.trans h1).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
  linarith only [hγ1]

/-- The inverse weight of the level is at most the exponential that falls with the distance of the
    coarse site. -/
theorem inv_weight_le (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1 / 8) (p : Site4D Nc) (i : ℕ)
    (x : Site4D (scaleBox4D i Nc)) :
    (distWeight Nc γ p i x)⁻¹ ≤ 5 / 4 * Real.exp (-(γ * siteInfDist (cellOf Nc i x) p)) := by
  rw [Real.exp_neg]
  exact inv_le_mul_inv_of_le (Real.exp_pos _) (Real.exp_pos _) (exp_cell_le hγ hγ1 p i x)

/-- The weighted square of a link field as a sum over the links. -/
theorem wNormSq_eq_links {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (w : Site4D N → ℝ)
    (g : Link4D N → ℝ) : wNormSq w g = ∑ e : Link4D N, w e.1 * g e ^ 2 := by
  unfold wNormSq
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun x _ ↦ mul_sum _ _ _

end Weights

/-! ## Section 2. The curls of the finest field and the currents of the levels above -/

section Forms

/-- **THE INDICES OF THE FORMS** of a chain of `J` steps: the plaquettes of the finest level, and
    the links of the levels above it. -/
abbrev ChainIndex (Nc : Fin 4 → ℕ) (J : ℕ) : Type :=
  Plaquette4D (scaleBox4D J Nc) ⊕ (i : Fin J) × Link4D (scaleBox4D i Nc)

variable {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
  {S : ∀ i, (Link4D (scaleBox4D (i + 1) Nc) → ℝ) →ₗ[ℝ] (Link4D (scaleBox4D i Nc) → ℝ)} {J : ℕ}
  {a : ℕ → ℝ}
  {H U : ∀ i : ℕ, (Link4D (scaleBox4D 0 Nc) → ℝ) →ₗ[ℝ] (Link4D (scaleBox4D i Nc) → ℝ)}

/-- **THE FORMS OF A CHAIN**, as linear forms of the coarsest field: the curls of the finest
    potential, and the currents of the levels above it times the roots of their compliances. -/
def chainForm
    (H U : ∀ i : ℕ, (Link4D (scaleBox4D 0 Nc) → ℝ) →ₗ[ℝ] (Link4D (scaleBox4D i Nc) → ℝ))
    (a : ℕ → ℝ) (J : ℕ) : ChainIndex Nc J → (Link4D Nc → ℝ) →ₗ[ℝ] ℝ
  | .inl P => LinearMap.comp
      (LinearMap.proj (R := ℝ) (φ := fun _ : Plaquette4D (scaleBox4D J Nc) ↦ ℝ) P)
      (LinearMap.comp (curlMapLin ℝ (scaleBox4D J Nc)) (U J))
  | .inr e => √((a e.1)⁻¹) • LinearMap.comp
      (LinearMap.proj (R := ℝ) (φ := fun _ : Link4D (scaleBox4D e.1 Nc) ↦ ℝ) e.2) (H e.1)

/-- The coarse sites of the forms. -/
def chainPlace (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (J : ℕ) : ChainIndex Nc J → Site4D Nc
  | .inl P => cellOf Nc J P.1
  | .inr e => cellOf Nc e.1 e.2.1

theorem chainForm_inl (P : Plaquette4D (scaleBox4D J Nc)) (X : Link4D Nc → ℝ) :
    chainForm H U a J (Sum.inl P) X = linPlaqCurl (U J X) P := rfl

theorem chainForm_inr (i : Fin J) (e : Link4D (scaleBox4D i Nc)) (X : Link4D Nc → ℝ) :
    chainForm H U a J (Sum.inr ⟨i, e⟩) X = √((a i)⁻¹) * H i X e := rfl

/-- **THE SQUARES OF THE FORMS ADD UP TO THE ENERGY OF THE CHAIN**: the pairing of the coarsest
    current with the coarsest field. -/
theorem sum_chainForm_sq (ha : ∀ i, i < J → 0 ≤ (a i)⁻¹)
    (hc : ∀ X : Link4D (scaleBox4D 0 Nc) → ℝ, U 0 X = X ∧
      AvgChain (fun i ↦ scaleBox4D i Nc) S J a (fun i ↦ H i X) fun i ↦ U i X)
    (X : Link4D Nc → ℝ) :
    ∑ b, chainForm H U a J b X ^ 2 = linkPair (H 0 X) X := by
  have h1 : linkPair (H 0 X) (U 0 X) =
      ∑ i ∈ range J, (a i)⁻¹ * linkPair (H i X) (H i X) + curlPair (U J X) (U J X) :=
    (hc X).2.pairing (hc X).2
  rw [(hc X).1] at h1
  have e1 : ∑ P, chainForm H U a J (Sum.inl P) X ^ 2 = curlPair (U J X) (U J X) := by
    rw [curlPair_eq_sum]
    exact sum_congr rfl fun P _ ↦ sq _
  have e2 : ∀ i : Fin J, ∑ e, chainForm H U a J (Sum.inr ⟨i, e⟩) X ^ 2 =
      (a i)⁻¹ * linkPair (H i X) (H i X) := by
    intro i
    rw [linkPair_eq_sum, mul_sum]
    refine sum_congr rfl fun e _ ↦ ?_
    rw [chainForm_inr, mul_pow, Real.sq_sqrt (ha i i.2), sq (H i X e)]
  have e3 := Fin.sum_univ_eq_sum_range (fun i ↦ (a i)⁻¹ * linkPair (H i X) (H i X)) J
  rw [Fintype.sum_sum_type, Fintype.sum_sigma, e1, sum_congr rfl fun i _ ↦ e2 i, e3, add_comm]
  exact h1.symm

end Forms
/-! ## Section 3. The forms of a chain are the forms of a level -/

section Level

/-- The linear part of a plaquette of a real link field is its curl. -/
theorem plaqSum_eq_curl {N : Fin 4 → ℕ} (A : Link4D N → ℝ) (P : Plaquette4D N) :
    plaqSum A P = linPlaqCurl A P := by
  rw [plaqSum_eq]
  change _ = A (P.1, P.2.1.1) + A (shiftSite4D P.1 P.2.1.1, P.2.1.2) -
    A (shiftSite4D P.1 P.2.1.2, P.2.1.1) - A (P.1, P.2.1.2)
  ring

/-- **THE NUMBER OF THE FORMS OF A CHAIN**, a number of the sharpnesses alone. -/
def chainNumber (amin amax : ℝ) : ℝ := 5 / 2 * avgConst amin amax * (1 + amin⁻¹)

/-- The constant of a chain is large. -/
theorem avgConst_ge {amin amax : ℝ} (hA : 0 ≤ amax) : 2900000 ≤ avgConst amin amax := by
  have h1 := endConst_ge amin
  have h2 : (1 : ℝ) ≤ (1 + amax) ^ 2 := one_le_pow₀ (by linarith only [hA])
  have h3 : 5 * endConst amin * 1 ≤ 5 * endConst amin * (1 + amax) ^ 2 :=
    mul_le_mul_of_nonneg_left h2 (by linarith only [h1])
  unfold avgConst
  linarith only [h1, h3]

variable {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
  {S : ∀ i, (Link4D (scaleBox4D (i + 1) Nc) → ℝ) →ₗ[ℝ] (Link4D (scaleBox4D i Nc) → ℝ)} {J : ℕ}
  {a : ℕ → ℝ} {amin amax : ℝ}
  {H U : ∀ i : ℕ, (Link4D (scaleBox4D 0 Nc) → ℝ) →ₗ[ℝ] (Link4D (scaleBox4D i Nc) → ℝ)}

/-- The forms of a chain do not see gradients. -/
theorem chainForm_null (hS : ∀ i, StepLaws (S i) 7) (ha : ∀ i, i < J → 0 ≤ (a i)⁻¹)
    (hc : ∀ X : Link4D (scaleBox4D 0 Nc) → ℝ, U 0 X = X ∧
      AvgChain (fun i ↦ scaleBox4D i Nc) S J a (fun i ↦ H i X) fun i ↦ U i X)
    (b : ChainIndex Nc J) : NullOnGradients (chainForm H U a J b) := by
  intro f
  obtain ⟨X, hX⟩ : ∃ X : Link4D Nc → ℝ, X = fun e ↦ f e.1 - f (shiftSite4D e.1 e.2) := ⟨_, rfl⟩
  have h1 : X = latticeGrad4D fun z ↦ -f z := by
    rw [hX]
    funext e
    change f e.1 - f (shiftSite4D e.1 e.2) = -f (shiftSite4D e.1 e.2) - -f e.1
    ring
  have h2 := (hc X).2.null (fun _ _ ↦ rfl) hS J 0 (zero_add J)
  have h3 : linkPair (H 0 X) X = 0 := (congrArg (linkPair (H 0 X)) h1).trans
    (linkPair_latticeGrad_of_closedNull h2 fun z ↦ -f z)
  have h5 := sum_chainForm_sq ha hc X
  rw [h3] at h5
  have h6 := (sum_eq_zero_iff_of_nonneg fun b _ ↦ sq_nonneg (chainForm H U a J b X)).mp h5 b
    (mem_univ b)
  rw [← hX]
  exact (pow_eq_zero_iff two_ne_zero).mp h6

/-- **THE NUMBERS OF THE FORMS OF A CHAIN AT ONE COARSE LINK FALL WITH THE DISTANCE**, in the square
    sum over all forms and with a number of the sharpnesses alone. -/
theorem chainForm_fall (hJ : 1 ≤ J) (hS : ∀ i, StepLaws (S i) 7) (ha0 : 0 < amin)
    (ha : ∀ i, i < J → 0 ≤ (a i)⁻¹ ∧ (a i)⁻¹ ≤ amin⁻¹) (hf : 0 < a 0 ∧ a 0 ≤ amax)
    (hc : ∀ X : Link4D (scaleBox4D 0 Nc) → ℝ, U 0 X = X ∧
      AvgChain (fun i ↦ scaleBox4D i Nc) S J a (fun i ↦ H i X) fun i ↦ U i X)
    (e₀ : Link4D Nc) :
    ∑ b, Real.exp (avgSlope amin amax * siteInfDist (chainPlace Nc J b) e₀.1) *
      chainForm H U a J b (Pi.single e₀ 1) ^ 2 ≤ chainNumber amin amax := by
  have hA : 0 < amax := hf.1.trans_le hf.2
  obtain ⟨γ, hγd⟩ : ∃ γ, γ = avgSlope amin amax := ⟨_, rfl⟩
  have hγ : 0 ≤ γ := by
    rw [hγd]
    exact (avgSlope_pos hA).le
  have hγ8 : γ ≤ 1 / 8 := by
    rw [hγd]
    exact (avgSlope_le hA).trans (by norm_num)
  obtain ⟨X, hXd⟩ : ∃ X : Link4D Nc → ℝ, X = Pi.single e₀ 1 := ⟨_, rfl⟩
  obtain ⟨A, hAd⟩ : ∃ A, A = avgConst amin amax := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by
    rw [hAd]
    exact le_trans (by norm_num) (avgConst_ge hA.le)
  have hω := slopedWeights_distWeight Nc hγ e₀.1
  have hp : ∀ i x, 0 ≤ distWeight Nc γ e₀.1 i x := fun i x ↦ (hω.pos i x).le
  have hX : wNormSq (distWeight Nc γ e₀.1 0) (U 0 X) = 1 := by
    rw [(hc X).1, hXd]
    exact (wNormSq_single (N := Nc) (distWeight Nc γ e₀.1 0) e₀).trans
      (distWeight_zero_self Nc γ e₀.1)
  have hb : ∀ i, i ≤ J → wCurlSq (distWeight Nc γ e₀.1 i) (U i X) ≤ A ∧
      4 ^ i * wNormSq (distWeight Nc γ e₀.1 i) (H i X) ≤ A := by
    intro i hi
    have h1 := free_weighted_bounds (hc X).2 hJ hS ha0 ha hf hγ hγd.le hω
      (fun i ↦ nearWeights_distWeight hγ e₀.1 i) i hi
    rw [hX, mul_one, ← hAd] at h1
    exact ⟨h1.1, h1.2.2⟩
  -- the curls of the finest level
  have k1 : ∑ P : Plaquette4D (scaleBox4D J Nc), Real.exp (γ * siteInfDist (cellOf Nc J P.1) e₀.1) *
      linPlaqCurl (U J X) P ^ 2 ≤ 5 / 4 * A := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hb J le_rfl).1 (by norm_num))
    unfold wCurlSq
    rw [mul_sum]
    refine sum_le_sum fun P _ ↦ ?_
    exact (mul_le_mul_of_nonneg_right (exp_cell_le hγ hγ8 e₀.1 J P.1) (sq_nonneg _)).trans
      (le_of_eq (mul_assoc _ _ _))
  -- the currents of the levels above
  have k2 : ∀ i : Fin J, ∑ e : Link4D (scaleBox4D i Nc),
      Real.exp (γ * siteInfDist (cellOf Nc i e.1) e₀.1) * (√((a i)⁻¹) * H i X e) ^ 2 ≤
        5 / 4 * (amin⁻¹ * A) * (1 / 2) ^ (i : ℕ) := by
    intro i
    have hi := ha i i.2
    have h1 : ∑ e : Link4D (scaleBox4D i Nc),
        Real.exp (γ * siteInfDist (cellOf Nc i e.1) e₀.1) * (√((a i)⁻¹) * H i X e) ^ 2 ≤
          5 / 4 * ((a i)⁻¹ * wNormSq (distWeight Nc γ e₀.1 i) (H i X)) := by
      rw [wNormSq_eq_links, mul_sum, mul_sum]
      refine sum_le_sum fun e _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt hi.1]
      refine (mul_le_mul_of_nonneg_right (exp_cell_le hγ hγ8 e₀.1 i e.1)
        (mul_nonneg hi.1 (sq_nonneg _))).trans (le_of_eq ?_)
      ring
    have h2 := (hb i i.2.le).2
    have h3 := wNormSq_nn (hp i) (H i X)
    have h4 : wNormSq (distWeight Nc γ e₀.1 i) (H i X) ≤ A * (1 / 2) ^ (i : ℕ) := by
      have q1 : (1 / 2 : ℝ) ^ (i : ℕ) * 2 ^ (i : ℕ) = 1 := by
        rw [← mul_pow]
        norm_num
      have q2 : (2 : ℝ) ^ (i : ℕ) ≤ 4 ^ (i : ℕ) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      have q3 : 2 ^ (i : ℕ) * wNormSq (distWeight Nc γ e₀.1 i) (H i X) ≤ A :=
        (mul_le_mul_of_nonneg_right q2 h3).trans h2
      have q4 := mul_le_mul_of_nonneg_left q3 (by positivity : (0 : ℝ) ≤ (1 / 2) ^ (i : ℕ))
      rw [← mul_assoc, q1, one_mul, mul_comm] at q4
      exact q4
    have h5 : (a i)⁻¹ * wNormSq (distWeight Nc γ e₀.1 i) (H i X) ≤
        amin⁻¹ * (A * (1 / 2) ^ (i : ℕ)) :=
      mul_le_mul hi.2 h4 h3 (inv_pos.mpr ha0).le
    refine h1.trans ((mul_le_mul_of_nonneg_left h5 (by norm_num)).trans (le_of_eq ?_))
    ring
  have k3 : ∑ i : Fin J, 5 / 4 * (amin⁻¹ * A) * (1 / 2 : ℝ) ^ (i : ℕ) ≤ 5 / 2 * (amin⁻¹ * A) := by
    rw [← mul_sum, Fin.sum_univ_eq_sum_range (fun i ↦ (1 / 2 : ℝ) ^ i) J]
    have h1 := mul_le_mul_of_nonneg_left (sum_geometric_two_le J)
      (mul_nonneg (by norm_num) (mul_nonneg (inv_pos.mpr ha0).le hA0) :
        (0 : ℝ) ≤ 5 / 4 * (amin⁻¹ * A))
    refine h1.trans (le_of_eq ?_)
    ring
  rw [← hγd, ← hXd, Fintype.sum_sum_type, Fintype.sum_sigma]
  have k4 := add_le_add k1 ((sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin J))) ↦ k2 i).trans k3)
  refine le_trans k4 ?_
  unfold chainNumber
  rw [← hAd]
  linarith only [hA0]

/-- **A PLAQUETTE OF THE COARSEST FIELD IS SEEN BY THE FORMS OF A CHAIN NEAR IT.** -/
theorem chainForm_sees (hS : ∀ i, StepLaws (S i) 7) (ha0 : 0 < amin)
    (ha : ∀ i, i < J → 0 ≤ (a i)⁻¹ ∧ (a i)⁻¹ ≤ amin⁻¹) (hA : 0 < amax)
    (hc : ∀ X : Link4D (scaleBox4D 0 Nc) → ℝ, U 0 X = X ∧
      AvgChain (fun i ↦ scaleBox4D i Nc) S J a (fun i ↦ H i X) fun i ↦ U i X)
    (P : Plaquette4D Nc) (X : Link4D Nc → ℝ) :
    plaqSum X P ^ 2 ≤ chainNumber amin amax *
      ∑ b, Real.exp (-(avgSlope amin amax * siteInfDist (chainPlace Nc J b) P.1)) *
        chainForm H U a J b X ^ 2 := by
  obtain ⟨γ, hγd⟩ : ∃ γ, γ = avgSlope amin amax := ⟨_, rfl⟩
  have hγ : 0 ≤ γ := by
    rw [hγd]
    exact (avgSlope_pos hA).le
  have hγ1 : γ ≤ 1 / 1000 := by
    rw [hγd]
    exact avgSlope_le hA
  have hγ8 : γ ≤ 1 / 8 := hγ1.trans (by norm_num)
  have hω := slopedWeights_inv (slopedWeights_distWeight Nc hγ P.1)
  obtain ⟨ω, hωd⟩ : ∃ ω : ∀ i : ℕ, Site4D (scaleBox4D i Nc) → ℝ,
    ω = fun i x ↦ (distWeight Nc γ P.1 i x)⁻¹ := ⟨_, rfl⟩
  rw [← hωd] at hω
  have hp : ∀ i x, 0 ≤ ω i x := fun i x ↦ (hω.pos i x).le
  have hle : ∀ i x, ω i x ≤ 5 / 4 * Real.exp (-(γ * siteInfDist (cellOf Nc i x) P.1)) := by
    intro i x
    rw [hωd]
    exact inv_weight_le hγ hγ8 P.1 i x
  have hw : ∀ i, i < J → NearWeights (Nc := scaleBox4D i Nc) (Nf := scaleBox4D (i + 1) Nc) (ω i)
      (ω (i + 1)) (stepFactor γ i) := by
    intro i _
    rw [hωd]
    exact nearWeights_inv (nearWeights_distWeight hγ P.1 i)
  -- the energy of the currents with these weights
  obtain ⟨G, hG⟩ : ∃ G, G = ∑ i ∈ range J, (a i)⁻¹ * wNormSq (ω i) (H i X) := ⟨_, rfl⟩
  have hterm : ∀ i ∈ range J, 0 ≤ (a i)⁻¹ * wNormSq (ω i) (H i X) := fun i hi ↦
    mul_nonneg (ha i (mem_range.mp hi)).1 (wNormSq_nn (hp i) _)
  have hG0 : 0 ≤ G := by
    rw [hG]
    exact sum_nonneg hterm
  have hW : ∀ i, i < J → (a i)⁻¹ ^ 2 * wNormSq (ω i) (H i X) ≤ amin⁻¹ * G := by
    intro i hi
    have h1 : (a i)⁻¹ * wNormSq (ω i) (H i X) ≤ G := by
      rw [hG]
      exact single_le_sum hterm (mem_range.mpr hi)
    have h2 := mul_le_mul (ha i hi).2 h1 (hterm i (mem_range.mpr hi)) (inv_pos.mpr ha0).le
    refine le_trans (le_of_eq ?_) h2
    ring
  have hD : wCurlSq (ω 0) (U 0 X) ≤
      2900000 * wCurlSq (ω J) (U J X) + 1700 * (amin⁻¹ * G) :=
    (hc X).2.wCurlSq_level_le (ω := ω) (Λ := stepFactor γ) (fun _ _ ↦ rfl) (by norm_num) hS hω.pos
      (fun i x μ ↦ (hω.back i x μ).trans
        (mul_le_mul_of_nonneg_right (exp_slope_le hγ hγ8 i).2 (hp i _))) hw
      (fun i _ ↦ stepFactor_pow_le hγ hγ1 i) (fun i _ ↦ prod_stepFactor_le hγ hγ1 i J)
      (mul_nonneg (inv_pos.mpr ha0).le hG0) hW 0 (Nat.zero_le J)
  -- the plaquette itself
  have h1 : plaqSum X P ^ 2 ≤ wCurlSq (ω 0) (U 0 X) := by
    have h2 : ω 0 P.1 = 1 := by
      rw [hωd]
      change (distWeight Nc γ P.1 0 P.1)⁻¹ = 1
      rw [distWeight_zero_self Nc γ P.1, inv_one]
    have h3 : ω 0 P.1 * linPlaqCurl X P ^ 2 ≤ ∑ Q : Plaquette4D Nc, ω 0 Q.1 * linPlaqCurl X Q ^ 2 :=
      single_le_sum (f := fun Q : Plaquette4D Nc ↦ ω 0 Q.1 * linPlaqCurl X Q ^ 2)
        (fun Q _ ↦ mul_nonneg (hp 0 Q.1) (sq_nonneg _)) (mem_univ P)
    rw [h2, one_mul, ← plaqSum_eq_curl] at h3
    rw [(hc X).1]
    exact h3
  -- the forms with the exponentials
  have k1 : wCurlSq (ω J) (U J X) ≤ 5 / 4 * ∑ Q : Plaquette4D (scaleBox4D J Nc),
      Real.exp (-(γ * siteInfDist (cellOf Nc J Q.1) P.1)) * linPlaqCurl (U J X) Q ^ 2 := by
    unfold wCurlSq
    rw [mul_sum]
    refine sum_le_sum fun Q _ ↦ ?_
    exact (mul_le_mul_of_nonneg_right (hle J Q.1) (sq_nonneg _)).trans
      (le_of_eq (mul_assoc _ _ _))
  have k2 : G ≤ 5 / 4 * ∑ i : Fin J, ∑ e : Link4D (scaleBox4D i Nc),
      Real.exp (-(γ * siteInfDist (cellOf Nc i e.1) P.1)) * (√((a i)⁻¹) * H i X e) ^ 2 := by
    rw [hG, ← Fin.sum_univ_eq_sum_range (fun i ↦ (a i)⁻¹ * wNormSq (ω i) (H i X)) J, mul_sum]
    refine sum_le_sum fun i _ ↦ ?_
    have hi := ha i i.2
    rw [wNormSq_eq_links, mul_sum, mul_sum]
    refine sum_le_sum fun e _ ↦ ?_
    rw [mul_pow, Real.sq_sqrt hi.1]
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right (hle i e.1)
      (mul_nonneg hi.1 (sq_nonneg (H i X e)))).trans (le_of_eq (mul_assoc _ _ _)))
    ring
  rw [← hγd, Fintype.sum_sum_type, Fintype.sum_sigma]
  obtain ⟨G₁, hG₁⟩ : ∃ G₁, G₁ = ∑ Q : Plaquette4D (scaleBox4D J Nc),
    Real.exp (-(γ * siteInfDist (cellOf Nc J Q.1) P.1)) * linPlaqCurl (U J X) Q ^ 2 := ⟨_, rfl⟩
  obtain ⟨G₂, hG₂⟩ : ∃ G₂, G₂ = ∑ i : Fin J, ∑ e : Link4D (scaleBox4D i Nc),
    Real.exp (-(γ * siteInfDist (cellOf Nc i e.1) P.1)) * (√((a i)⁻¹) * H i X e) ^ 2 := ⟨_, rfl⟩
  have goal' : plaqSum X P ^ 2 ≤ chainNumber amin amax * (G₁ + G₂) := by
    rw [← hG₁] at k1
    rw [← hG₂] at k2
    have g1 : 0 ≤ G₁ := by
      rw [hG₁]
      exact sum_nonneg fun Q _ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
    have g2 : 0 ≤ G₂ := by
      rw [hG₂]
      exact sum_nonneg fun i _ ↦ sum_nonneg fun e _ ↦
        mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
    obtain ⟨r, hr⟩ : ∃ r, r = amin⁻¹ := ⟨_, rfl⟩
    have r0 : 0 ≤ r := by
      rw [hr]
      exact (inv_pos.mpr ha0).le
    have q1 := avgConst_ge (amin := amin) hA.le
    have q2 := mul_le_mul_of_nonneg_left k2 r0
    have q3 := mul_le_mul_of_nonneg_right q1 g1
    have q4 := mul_le_mul_of_nonneg_right q1 (mul_nonneg r0 g2)
    have q5 : 0 ≤ avgConst amin amax * (r * G₁) :=
      mul_nonneg (le_trans (by norm_num) q1) (mul_nonneg r0 g1)
    have q6 : 0 ≤ avgConst amin amax * G₂ := mul_nonneg (le_trans (by norm_num) q1) g2
    have q7 : 0 ≤ r * G₂ := mul_nonneg r0 g2
    rw [← hr] at hD
    unfold chainNumber
    rw [← hr]
    linarith only [h1, hD, k1, q2, q3, q4, q5, q6, q7, g1]
  rw [hG₁, hG₂] at goal'
  exact goal'

/-- **THE CURLS AND THE CURRENTS OF A CHAIN ARE THE FORMS OF A LEVEL**, with a rate and a number of
    the sharpnesses alone: free of the depth of the chain, of the averages and of the volume. -/
theorem levelForms_of_chain (hJ : 1 ≤ J) (hS : ∀ i, StepLaws (S i) 7) (ha0 : 0 < amin)
    (ha : ∀ i, i < J → 0 ≤ (a i)⁻¹ ∧ (a i)⁻¹ ≤ amin⁻¹) (hf : 0 < a 0 ∧ a 0 ≤ amax)
    (hc : ∀ X : Link4D (scaleBox4D 0 Nc) → ℝ, U 0 X = X ∧
      AvgChain (fun i ↦ scaleBox4D i Nc) S J a (fun i ↦ H i X) fun i ↦ U i X) :
    LevelForms (chainForm H U a J) (chainPlace Nc J) (avgSlope amin amax)
      (chainNumber amin amax) where
  null b := chainForm_null hS (fun i hi ↦ (ha i hi).1) hc b
  fall e₀ := chainForm_fall hJ hS ha0 ha hf hc e₀
  sees P X := chainForm_sees hS ha0 ha (hf.1.trans_le hf.2) hc P X

end Level

/-! ## Section 4. The forms of a tower of framed block steps -/

section Tower

variable (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]

/-- **THE FORMS OF A TOWER OF FRAMED BLOCK STEPS.** The averages of all steps of side two are those
    over the sixteen offsets; the sharpness is `0` at the steps inside a framed step, which carry no
    noise, and at least `amin` at the first of each framed step. There is a chain, linear in the
    coarsest field, whose curls and currents are the forms of a level, and the sum of their squares
    is the energy of the chain. -/
theorem exists_levelForms_offset {a : ℕ → ℝ} {amin amax : ℝ} (ha0 : 0 < amin)
    (ha : ∀ i, a i = 0 ∨ amin ≤ a i) (hf : 0 < a 0 ∧ a 0 ≤ amax) {J : ℕ} (hJ : 1 ≤ J) :
    ∃ H U : ∀ i : ℕ, (Link4D (scaleBox4D 0 Nc) → ℝ) →ₗ[ℝ] (Link4D (scaleBox4D i Nc) → ℝ),
      (∀ X : Link4D (scaleBox4D 0 Nc) → ℝ, U 0 X = X ∧ AvgChain (fun i ↦ scaleBox4D i Nc)
        (fun i ↦ offsetLin (scaleBox4D i Nc) (scaleBox4D (i + 1) Nc)) J a (fun i ↦ H i X)
          fun i ↦ U i X) ∧
      LevelForms (chainForm H U a J) (chainPlace Nc J) (avgSlope amin amax)
        (chainNumber amin amax) ∧
      ∀ X : Link4D Nc → ℝ, ∑ b, chainForm H U a J b X ^ 2 = linkPair (H 0 X) X := by
  have hS : ∀ i, StepLaws (offsetLin (scaleBox4D i Nc) (scaleBox4D (i + 1) Nc)) 7 :=
    fun i ↦ (stepLaws_offsetLin fun _ ↦ rfl).mono (by norm_num)
  have ha' : ∀ i, i < J → 0 ≤ (a i)⁻¹ ∧ (a i)⁻¹ ≤ amin⁻¹ := by
    intro i _
    rcases ha i with h | h
    · rw [h, inv_zero]
      exact ⟨le_rfl, (inv_pos.mpr ha0).le⟩
    · exact ⟨inv_nonneg.mpr (ha0.le.trans h), inv_anti₀ ha0 h⟩
  obtain ⟨H, U, hHU⟩ := exists_linear_avgChain_free (fun i ↦ scaleBox4D i Nc)
    (fun i ↦ offsetLin (scaleBox4D i Nc) (scaleBox4D (i + 1) Nc)) (a := a) (fun i ↦ by
      rcases ha i with h | h
      · exact Or.inr ⟨h, offsetLin_surjective fun _ ↦ rfl⟩
      · exact Or.inl (ha0.trans_le h)) J
  exact ⟨H, U, hHU, levelForms_of_chain hJ hS ha0 ha' hf hHU,
    fun X ↦ sum_chainForm_sq (fun i hi ↦ (ha' i hi).1) hHU X⟩

end Tower

end

end Aperanton.TheCurlsAndTheCurrentsOfAChainOfBlockAveragesAreTheFormsOfALevel4D
