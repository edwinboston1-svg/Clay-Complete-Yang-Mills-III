/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Aperanton.MomentsOfTheAnnulusMeanFromTheMixingOfEveryStepOfALadderWithAnyLinkKernels4D
import Aperanton.TheMixedDifferenceOfAWeightPassesToTheNextLevelWithTheFactorOneAcrossARingOfBlocks4D
import Aperanton.CovarianceAlongAChainOfMeansWithACutoffAtEveryLevelAgainstWeightsOfTheLevels4D
import Aperanton.ColdWindowMacroscopicTailElimination4D

/-!
# The moments of the annulus mean from the rings of a ladder with a cutoff at every level

Namespace `Aperanton.MomentsOfTheAnnulusMeanFromTheRingsOfALadderWithCutoffs4D`.

## What it binds

A ladder of `r` block steps with any link kernels and costs (`LadderLaws`, `ladMean`, `ladStep`,
`ladBlock`, root 2840) whose finest box is the cube with Wilson's weight. `ladCut`: THE CUT BLOCKS
of a function `H` of the finest field, `H` at the level `r` and, below it, the mean of the step of
the next cutoff times the next cut block. `LadderRings`: for each step `j < r` a ring `Γ j` of
blocks and its inside `Λ j`, a gauge invariant cutoff `χ i` with values in `[0, 1]` at every level,
and, AT THE FIELDS `V` OF THE LEVEL `j` WITH `χ j V ≠ 0` AND AT NO OTHER FIELD: the held weight of
the step times `χ (j + 1)` is a density with the four-point number `c j` across the ring
(`RingDensity`, root 2880), and the mean of `χ (j + 1)` under the step is at least
`1 - q j ≥ exp (-η j)`; the links of the level `j + 1` in the ring and its inside read the inside of
the next ring. `annulusCondCentred`, `ymExpect4D`: the centred annulus mean and Wilson's mean of the
library.

## What it proves

1. THE LADDER IS A CHAIN OF MEANS (`meanChain_ladder`), and the blocks of two functions with the cut
   blocks of the second are a chain of cut blocks (`cutChain_ladder`, root 2845).
2. THE CUT BLOCK OF A GAUGE INVARIANT FUNCTION `H ≥ 0` OF THE LINKS OUTSIDE A BALL IS CONSTANT ALONG
   THE HOLE OF EVERY LEVEL (`LadderRings.outsideUpTo`): at two fields of the level `i` in the
   support that differ on the links of the ring and its inside it moves by the factor at most
   `exp (Σ_(i ≤ l < r) (c l + η l))`.
3. THE COVARIANCE OF A STEP against it (`LadderRings.cov_le`), with the number
   `ringNumber j = (exp (c j + Σ_(j < l < r) (c l + η l)) - 1 + q j) / (1 - q j)`.
4. THE PAIRING (`LadderRings.pairing_le`) of a function `F` of the finest field with `H`, for
   functions `P i`, `|P i| ≤ CP i`, `P 0 = 0`, `P (j + 1)` of the inside of the ring of the step
   `j`, and continuous majorants `σ i ≥ 1 - χ i`: at most `Σ_(i ≤ r) ladMean i (cleanWeight i H_i)`,
   `H_i` the block of `H`, with

       cleanWeight i = |F_i - P i| + 2 (Σ_(l ≤ i) CP (l + 1)) σ i +
         ladStep i |F_(i + 1) - P (i + 1)| + CP (i + 1) (ringNumber i + ladStep i σ (i + 1)) ,

   the last two terms for `i < r` alone.
5. THE MOMENTS (`ymExpect4D_abs_pow_annulusCondCentred_le_of_rings`): for a continuous gauge
   invariant cell field, `F` the field less its mean, `θ i > 0` with the sum one and every `n`,

       ⟨|annulusCondCentred| ^ (n + 2)⟩ ≤
         Σ_(i ≤ r) (θ i ^ (n + 1))⁻¹ ladMean i (cleanWeight i ^ (n + 2)) .

## The proof

The conditional mean `Y` less its mean is a continuous gauge invariant function of the outside, so
`Y |Y| ^ n` splits into two nonnegative invariant functions of the outside; the pairing of the field
with each is at most the weights of the levels against its blocks, the weights are carried to the
finest field, and Young's inequality gives the moment. The constancy of a cut block along the hole
is an induction from the finest level down: a change of the coarse field at the links that the ring
and its inside read is a function of the inside of the next ring, and the quotient of the two means
passes with the factor `exp (c + b + η)`.

## The row

Root 2843 has these moments from a mixing of every step at all fields off an exceptional set; what
is lost at the exceptional set enters as one number times a power of the bound of the conditional
mean. Here nothing is asked at a field where the cutoff of the level vanishes, the function of the
outside is cut at the same places at every level, and the place where a cutoff fails is a weight of
its own level: in the moment of the order `n + 2` it is counted with the root of that order of its
probability, and no other term is left.

## The constants at the values the hypotheses force

With `θ i = 2 ^ (-(i + 1))` for `i < r` and `θ r = 2 ^ (-r)`, and the mean of `cleanWeight i ^ (n +
2)` at most `(w 4 ^ (-i)) ^ (n + 2)`, the right side of 5 is at most `(2 w) ^ (n + 2)`. A cutoff
that fails with the probability `p i` enters that mean with about `(2 C i) ^ (n + 2) p i`, `C i`
the sum of the `CP l` up to `i + 1`. This is below `(w 4 ^ (-i)) ^ (n + 2)` when `log (1 / p i)` is
at least `(n + 2) log (2 C i 4 ^ i / w)`: cutoffs held fixed serve the orders up to a multiple of
`log (1 / p i)`, and the orders above ask for cutoffs chosen for the order. The weight of the
finest level is Wilson's, which holds no cost: with `χ r = 1` that level has no such term. AGAINST
THE QUANTITY IT STANDS BESIDE: the trivial bound of the left side is the power of twice the
supremum of the field.

## The controls

For a constant cell field with `P = 0`, `CP = 0` every weight is zero and both sides are zero. With
the cutoffs one the cut blocks are the blocks. The forged claim leaves the shares `θ i` out of the
moments: at two equal weights `g` and a field that is `c` less twice `g` the left side is
`(2 g) ^ (n + 2)` and the forged right side `2 g ^ (n + 2)`.

## The field it works towards

The first clause of the statement on annulus orders (root 2371), the second premise of the end
theorem of SU(2) (root 2769): with the functions `P i` the local parts of the blocks of the cell
field, the clause is read from the four-point numbers of the steps across their rings at fields with
small curvature, the prices of the cutoffs, and the distances of the blocks to their local parts.

## The names it supplies

`parts_of_real`; `ymExpect4D_pow_le_of_weighted_pow`;
`ymExpect4D_abs_pow_ballCondExpect_sub_le_of_invariant_pairings`; `isMean_ladMean`;
`isMean_ladStep`; `bddMeas_ladStep`; `meanChain_ladder`; `ladCut`; `ladCut_top`; `ladCut_step`;
`bddMeas_ladCut`; `cutChain_ladder`; `ladFine_gauge`; `ladStep_gauge`; `ladCut_gauge`;
`scaleBox4D_of_succ`; `LadderRings`; `holeNumber`; `holeNumber_top`; `holeNumber_step`;
`holeNumber_nonneg`; `ringNumber`; `LadderRings.one_sub_pos`; `LadderRings.ringNumber_nonneg`;
`LadderRings.outsideUpTo`; `LadderRings.cov_le`; `cleanWeight`; `continuous_cleanWeight`;
`cleanWeight_nonneg`; `sum_levels_le_cleanWeight`; `castCfg_gauge`;
`ymExpect4D_abs_pow_annulusCondCentred_le_of_pairing`; `LadderRings.pairing_le`;
`ymExpect4D_abs_pow_annulusCondCentred_le_of_rings`.

## The domain of the statements

Every compact group with a countable base, every continuous real class function as action density,
every ladder with the laws of root 2840.
-/

set_option autoImplicit false

namespace Aperanton.MomentsOfTheAnnulusMeanFromTheRingsOfALadderWithCutoffs4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.Peristrophe (cube4)
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.UVMultiscalePolymerDescent4D (scaleBox4D)
open Aperanton.UVCompositeOperatorLocalization4D (ballCondExpect ballLinkPred annulusCondCentred
  continuous_ballCondExpect)
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D (fineBlock4D)
open Aperanton.BallConditionalMeanOntoLadderPyramidByBoxTransport4D
  (castCfg continuous_castCfg castCfg_symm_castCfg ymExpect4D_castCfg castLink
    castCfg_agree_of_agree)
open Aperanton.ClaySpecLatticeVariance4D (fieldMean)
open Aperanton.BallConditionalJensenAndAllOrderMoments4D (ymExpect4D_abs_pow_annulusCondCentred_le)
open Aperanton.ColdWindowMacroscopicTailElimination4D (ballCondExpect_gaugeTransform4D)
open Aperanton.NestedBallConditionalTowerLaw4D (ballCondExpect_congr_exterior)
open Aperanton.FineFibreGaussianShift4D (integral_linkHaar4D_pos)
open Aperanton.WilsonTimeSymmetries4D (ymExpect4D_mono ymExpect4D_add ymExpect4D_sub
  ymExpect4D_const_mul)
open Aperanton.MomentsOfTheAnnulusMeanFromWeightedPairingsOfTheFieldWithFunctionsOfTheOutside4D
  (mul_abs_pow_mul_self abs_mul_abs_pow mul_pow_le_young ymExpect4D_comp_mul_field_eq)
open Aperanton.MomentsOfTheAnnulusMeanFromAWeightAtEachLevelOfALadderByTheUpwardMeans4D
  (sum_pow_succ_le_sum_weight)
open Aperanton.AStepWithAnyLinkKernelIsAStepOfSharpnessZeroWhoseFineWeightHoldsTheKernel4D
open Aperanton.LadderOfBlockStepsWithAnyLinkKernelsItsLevelsItsBlocksAndTheirCovariances4D
open Aperanton.MomentsOfTheAnnulusMeanFromTheMixingOfEveryStepOfALadderWithAnyLinkKernels4D
open Aperanton.DerivativesUpToTheFourthOrderOfMinusTheLogarithmOfAnIntegralAlongALift4D
  (BddMeas bddMeas_const bddMeas_mul bddMeas_add bddMeas_const_mul)
open Aperanton.RelativeMixingAcrossARingOfBlocksWithAnyCouplings4D (IsCutoff)
open Aperanton.MixedDifferencePassesToTheNextLevelAcrossARing4D
open Aperanton.CovarianceAlongAChainOfMeansWithACutoffAtEveryLevel4D (IsMean MeanChain CutChain
  upWeight downWeight bddMeas_upWeight bddMeas_downWeight)
open Aperanton.OneRungTwoExteriorsClosedFormAtFlatRing4D (ReadsTreeGaugeOn)

noncomputable section

/-! ## Section 1. The moments of a conditional mean from its pairings with invariant functions -/

section Moments

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- A real number is the difference of its two parts, and its modulus is their sum. -/
theorem parts_of_real (a : ℝ) : max a 0 - max (-a) 0 = a ∧ max a 0 + max (-a) 0 = |a| := by
  rcases le_total 0 a with h | h
  · rw [max_eq_left h, max_eq_right (by linarith : -a ≤ 0), abs_of_nonneg h]
    constructor <;> ring
  · rw [max_eq_right h, max_eq_left (by linarith : 0 ≤ -a), abs_of_nonpos h]
    constructor <;> ring

/-- **YOUNG'S INEQUALITY UNDER WILSON'S MEAN**: a function `Y ≥ 0` for which the mean of
    `Y ^ (k + 2)` is at most that of `g Y ^ (k + 1)` has it at most the mean of `g ^ (k + 2)`. -/
theorem ymExpect4D_pow_le_of_weighted_pow {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {Y g : (Link4D N → G) → ℝ} (hY : Continuous Y)
    (hg : Continuous g) (hY0 : ∀ U, 0 ≤ Y U) (hg0 : ∀ U, 0 ≤ g U) (k : ℕ)
    (h : ymExpect4D G s β N (fun U ↦ Y U ^ (k + 2)) ≤
      ymExpect4D G s β N fun U ↦ g U * Y U ^ (k + 1)) :
    ymExpect4D G s β N (fun U ↦ Y U ^ (k + 2)) ≤ ymExpect4D G s β N fun U ↦ g U ^ (k + 2) := by
  have hm : ymExpect4D G s β N (fun U ↦ ((k : ℝ) + 2) * (g U * Y U ^ (k + 1))) ≤
      ymExpect4D G s β N fun U ↦ g U ^ (k + 2) + ((k : ℝ) + 1) * Y U ^ (k + 2) :=
    ymExpect4D_mono G hs β N (continuous_const.mul (hg.mul (hY.pow _)))
      ((hg.pow _).add (continuous_const.mul (hY.pow _)))
      fun U ↦ mul_pow_le_young (hg0 U) (hY0 U) k
  have e1 : ymExpect4D G s β N (fun U ↦ ((k : ℝ) + 2) * (g U * Y U ^ (k + 1))) =
      ((k : ℝ) + 2) * ymExpect4D G s β N fun U ↦ g U * Y U ^ (k + 1) :=
    ymExpect4D_const_mul G s β N _ _
  have e2 : ymExpect4D G s β N (fun U ↦ g U ^ (k + 2) + ((k : ℝ) + 1) * Y U ^ (k + 2)) =
      ymExpect4D G s β N (fun U ↦ g U ^ (k + 2)) +
        ymExpect4D G s β N fun U ↦ ((k : ℝ) + 1) * Y U ^ (k + 2) :=
    ymExpect4D_add G hs β N (hg.pow _) (continuous_const.mul (hY.pow _))
  have e3 : ymExpect4D G s β N (fun U ↦ ((k : ℝ) + 1) * Y U ^ (k + 2)) =
      ((k : ℝ) + 1) * ymExpect4D G s β N fun U ↦ Y U ^ (k + 2) :=
    ymExpect4D_const_mul G s β N _ _
  have hk : (0 : ℝ) ≤ (k : ℝ) + 2 := by positivity
  have h1 := mul_le_mul_of_nonneg_left h hk
  linarith

/-- **THE MOMENTS OF A CONDITIONAL MEAN FROM ITS PAIRINGS WITH THE INVARIANT FUNCTIONS OF THE
    OUTSIDE.** Let `Φ` be continuous and gauge invariant, `Y` its conditional mean given the links
    outside a ball less `c`, `g i ≥ 0` a continuous weight of the level `i ≤ r` of a ladder whose
    finest box is the cube, `θ i > 0` with the sum one. If for every continuous GAUGE INVARIANT
    `H ≥ 0` of the links outside the ball the pairing of `Φ - c` with `H` is in modulus at most the
    sum over the levels of the mean of `g i` times the block of `H`, then for every `n` the mean of
    `|Y| ^ (n + 2)` is at most `Σ_i (θ i ^ (n + 1))⁻¹ ladMean i (g i ^ (n + 2))`. -/
theorem ymExpect4D_abs_pow_ballCondExpect_sub_le_of_invariant_pairings
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (β₀ : ℝ)
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {Kr : LadderSteps G Nc} {Rd : LadderReads Nc}
    (hKr : LadderLaws G Nc Kr Rd) {r M' ρ : ℕ} [NeZero M']
    (h : scaleBox4D r Nc = cube4 M') (z : Site4D (cube4 M'))
    {Φ : (Link4D (cube4 M') → G) → ℝ} (hΦ : Continuous Φ)
    (hΦi : ∀ (γ : Site4D (cube4 M') → G) (U : Link4D (cube4 M') → G),
      Φ (gaugeTransform4D γ U) = Φ U) (c : ℝ)
    {g : (i : ℕ) → (Link4D (scaleBox4D i Nc) → G) → ℝ}
    (hgc : ∀ i < r + 1, Continuous (g i)) (hg0 : ∀ i < r + 1, ∀ V, 0 ≤ g i V)
    {θ : ℕ → ℝ} (hθ : ∀ i < r + 1, 0 < θ i) (hθ1 : ∑ i ∈ Finset.range (r + 1), θ i = 1)
    (hpair : ∀ H : (Link4D (cube4 M') → G) → ℝ, Continuous H → (∀ U, 0 ≤ H U) →
      (∀ (γ : Site4D (cube4 M') → G) (U : Link4D (cube4 M') → G),
        H (gaugeTransform4D γ U) = H U) →
      (∀ U₁ U₂ : Link4D (cube4 M') → G,
        (∀ e : Link4D (cube4 M'), ¬ ballLinkPred M' ρ z e → U₁ e = U₂ e) → H U₁ = H U₂) →
      |ymExpect4D G s β₀ (cube4 M') (fun U ↦ H U * (Φ U - c))| ≤
        ∑ i ∈ Finset.range (r + 1), ladMean s β₀ Nc Kr r i
          (fun V ↦ g i V * ladBlock s β₀ Nc Kr r (fun U ↦ H (castCfg h U)) i V))
    (n : ℕ) :
    ymExpect4D G s β₀ (cube4 M')
        (fun U ↦ |ballCondExpect G s β₀ M' ρ z Φ U - c| ^ (n + 2)) ≤
      ∑ i ∈ Finset.range (r + 1), (θ i ^ (n + 1))⁻¹ *
          ladMean s β₀ Nc Kr r i (fun V ↦ g i V ^ (n + 2)) := by
  have hex : ∀ i, i < r + 1 → ∃ Gf : (Link4D (scaleBox4D r Nc) → G) → ℝ,
      Continuous Gf ∧ (∀ U, 0 ≤ Gf U) ∧
      (∀ F : (Link4D (scaleBox4D r Nc) → G) → ℝ, Continuous F →
        ladMean s β₀ Nc Kr r i (fun V ↦ g i V * ladBlock s β₀ Nc Kr r F i V) =
          ladMean s β₀ Nc Kr r r (fun U ↦ Gf U * F U)) ∧
      (∀ p : ℕ, ladMean s β₀ Nc Kr r r (fun U ↦ Gf U ^ (p + 1)) ≤
        ladMean s β₀ Nc Kr r i (fun V ↦ g i V ^ (p + 1))) :=
    fun i hi ↦ exists_weight_on_the_finest_field hs β₀ Nc hKr r (r - i) i (by omega)
      (hgc i hi) (hg0 i hi)
  choose! Gf hGc hG0 hGpair hGmom using hex
  -- the one weight on the finest field
  obtain ⟨Gt, hGt⟩ : ∃ Gt : (Link4D (scaleBox4D r Nc) → G) → ℝ,
      Gt = fun U ↦ ∑ i ∈ Finset.range (r + 1), Gf i U := ⟨_, rfl⟩
  have hGtc : Continuous Gt := by
    rw [hGt]
    exact continuous_finsetSum _ fun i hi ↦ hGc i (Finset.mem_range.mp hi)
  have hGt0 : ∀ U, 0 ≤ Gt U := fun U ↦ by
    rw [hGt]
    exact Finset.sum_nonneg fun i hi ↦ hG0 i (Finset.mem_range.mp hi) U
  have hGfc : Continuous fun U' : Link4D (cube4 M') → G ↦ Gt (castCfg h.symm U') :=
    hGtc.comp (continuous_castCfg (G := G) h.symm)
  -- the mean on the cube of a function read through the transport
  have back : ∀ F : (Link4D (scaleBox4D r Nc) → G) → ℝ,
      ymExpect4D G s β₀ (cube4 M') (fun U' ↦ F (castCfg h.symm U')) =
        ladMean s β₀ Nc Kr r r F := fun F ↦ by
    rw [ladMean_top, ← ymExpect4D_castCfg G s β₀ h fun U' ↦ F (castCfg h.symm U')]
    exact congrArg _ (funext fun U ↦ by rw [castCfg_symm_castCfg h U])
  have hpair' : ∀ H : (Link4D (cube4 M') → G) → ℝ, Continuous H → (∀ U, 0 ≤ H U) →
      (∀ (γ : Site4D (cube4 M') → G) (U : Link4D (cube4 M') → G),
        H (gaugeTransform4D γ U) = H U) →
      (∀ U₁ U₂ : Link4D (cube4 M') → G,
        (∀ e : Link4D (cube4 M'), ¬ ballLinkPred M' ρ z e → U₁ e = U₂ e) → H U₁ = H U₂) →
      |ymExpect4D G s β₀ (cube4 M') (fun U ↦ H U * (Φ U - c))| ≤
        ymExpect4D G s β₀ (cube4 M') (fun U ↦ Gt (castCfg h.symm U) * H U) := by
    intro H hH hH0 hHi hHo
    refine (hpair H hH hH0 hHi hHo).trans (le_of_eq ?_)
    have hA : Continuous fun U : Link4D (scaleBox4D r Nc) → G ↦ H (castCfg h U) :=
      hH.comp (continuous_castCfg (G := G) h)
    have e1 := ladMean_sum_range hs β₀ Nc hKr r r (r + 1)
      (f := fun i U ↦ Gf i U * H (castCfg h U)) fun i hi ↦ (hGc i hi).mul hA
    have e2 : ymExpect4D G s β₀ (cube4 M') (fun U ↦ Gt (castCfg h.symm U) * H U) =
        ladMean s β₀ Nc Kr r r fun U ↦ ∑ i ∈ Finset.range (r + 1), Gf i U * H (castCfg h U) := by
      rw [ladMean_top, ← ymExpect4D_castCfg G s β₀ h fun U ↦ Gt (castCfg h.symm U) * H U]
      refine congrArg _ (funext fun U ↦ ?_)
      rw [castCfg_symm_castCfg h U, hGt, Finset.sum_mul]
    rw [e2, e1]
    exact Finset.sum_congr rfl fun i hi ↦ hGpair i (Finset.mem_range.mp hi) _ hA
  -- the conditional mean and its two parts
  obtain ⟨Y, hY⟩ : ∃ Y : (Link4D (cube4 M') → G) → ℝ,
      Y = fun U ↦ ballCondExpect G s β₀ M' ρ z Φ U - c := ⟨_, rfl⟩
  have hYa : ∀ U, ballCondExpect G s β₀ M' ρ z Φ U - c = Y U := fun U ↦ by rw [hY]
  have hYc : Continuous Y := by
    rw [hY]
    exact (continuous_ballCondExpect G hs β₀ M' ρ z hΦ).2.sub continuous_const
  have hYi : ∀ (γ : Site4D (cube4 M') → G) (U : Link4D (cube4 M') → G),
      Y (gaugeTransform4D γ U) = Y U := fun γ U ↦ by
    have e : (fun U ↦ Φ (gaugeTransform4D γ U)) = Φ := funext fun U ↦ hΦi γ U
    rw [← hYa, ← hYa, ballCondExpect_gaugeTransform4D G hs hs_conj β₀ ρ z hΦ γ U, e]
  have hYo : ∀ U₁ U₂ : Link4D (cube4 M') → G,
      (∀ e : Link4D (cube4 M'), ¬ ballLinkPred M' ρ z e → U₁ e = U₂ e) → Y U₁ = Y U₂ :=
    fun U₁ U₂ hU ↦ by
      rw [← hYa, ← hYa, ballCondExpect_congr_exterior G s β₀ z Φ hU]
  have hφ : Continuous fun y : ℝ ↦ y * |y| ^ n := continuous_id.mul (continuous_abs.pow n)
  have hHc : Continuous fun U ↦ Y U * |Y U| ^ n := hφ.comp hYc
  have cP : Continuous fun U ↦ max (Y U * |Y U| ^ n) 0 := hHc.max continuous_const
  have cN : Continuous fun U ↦ max (-(Y U * |Y U| ^ n)) 0 := hHc.neg.max continuous_const
  have hP : |ymExpect4D G s β₀ (cube4 M') fun U ↦ max (Y U * |Y U| ^ n) 0 * (Φ U - c)| ≤
      ymExpect4D G s β₀ (cube4 M') fun U ↦ Gt (castCfg h.symm U) * max (Y U * |Y U| ^ n) 0 :=
    hpair' (fun U ↦ max (Y U * |Y U| ^ n) 0) cP (fun U ↦ le_max_right _ _)
      (fun γ U ↦ by simp only [hYi γ U]) fun U₁ U₂ hU ↦ by simp only [hYo U₁ U₂ hU]
  have hN : |ymExpect4D G s β₀ (cube4 M') fun U ↦ max (-(Y U * |Y U| ^ n)) 0 * (Φ U - c)| ≤
      ymExpect4D G s β₀ (cube4 M') fun U ↦ Gt (castCfg h.symm U) * max (-(Y U * |Y U| ^ n)) 0 :=
    hpair' (fun U ↦ max (-(Y U * |Y U| ^ n)) 0) cN (fun U ↦ le_max_right _ _)
      (fun γ U ↦ by simp only [hYi γ U]) fun U₁ U₂ hU ↦ by simp only [hYo U₁ U₂ hU]
  have hF : Continuous fun U ↦ Φ U - c := hΦ.sub continuous_const
  have cPF : Continuous fun U ↦ max (Y U * |Y U| ^ n) 0 * (Φ U - c) := cP.mul hF
  have cNF : Continuous fun U ↦ max (-(Y U * |Y U| ^ n)) 0 * (Φ U - c) := cN.mul hF
  have cGP : Continuous fun U ↦ Gt (castCfg h.symm U) * max (Y U * |Y U| ^ n) 0 := hGfc.mul cP
  have cGN : Continuous fun U ↦ Gt (castCfg h.symm U) * max (-(Y U * |Y U| ^ n)) 0 :=
    hGfc.mul cN
  have hid : ymExpect4D G s β₀ (cube4 M') (fun U ↦ Y U * |Y U| ^ n * (Φ U - c)) =
      ymExpect4D G s β₀ (cube4 M') fun U ↦ |Y U| ^ (n + 2) := by
    have k := ymExpect4D_comp_mul_field_eq hs β₀ (ρ := ρ) z hΦ c hφ
    simp only [hYa] at k
    rw [k]
    exact congrArg _ (funext fun U ↦ mul_abs_pow_mul_self (Y U) n)
  have split : ymExpect4D G s β₀ (cube4 M') (fun U ↦ Y U * |Y U| ^ n * (Φ U - c)) =
      ymExpect4D G s β₀ (cube4 M') (fun U ↦ max (Y U * |Y U| ^ n) 0 * (Φ U - c)) -
        ymExpect4D G s β₀ (cube4 M') fun U ↦ max (-(Y U * |Y U| ^ n)) 0 * (Φ U - c) := by
    rw [← ymExpect4D_sub G hs β₀ (cube4 M') cPF cNF]
    refine congrArg _ (funext fun U ↦ ?_)
    rw [← sub_mul, (parts_of_real _).1]
  have join : ymExpect4D G s β₀ (cube4 M')
        (fun U ↦ Gt (castCfg h.symm U) * max (Y U * |Y U| ^ n) 0) +
        ymExpect4D G s β₀ (cube4 M')
          (fun U ↦ Gt (castCfg h.symm U) * max (-(Y U * |Y U| ^ n)) 0) =
      ymExpect4D G s β₀ (cube4 M') fun U ↦ Gt (castCfg h.symm U) * |Y U| ^ (n + 1) := by
    rw [← ymExpect4D_add G hs β₀ (cube4 M') cGP cGN]
    refine congrArg _ (funext fun U ↦ ?_)
    rw [← mul_add, (parts_of_real _).2, abs_mul_abs_pow]
  have hself : ymExpect4D G s β₀ (cube4 M') (fun U ↦ |Y U| ^ (n + 2)) ≤
      ymExpect4D G s β₀ (cube4 M') fun U ↦ Gt (castCfg h.symm U) * |Y U| ^ (n + 1) := by
    rw [← hid, split, ← join]
    exact (sub_le_sub (le_of_abs_le hP) (neg_le_of_abs_le hN)).trans (le_of_eq (by ring))
  have hmain := ymExpect4D_pow_le_of_weighted_pow hs β₀ hYc.abs hGfc (fun U ↦ abs_nonneg _)
    (fun U ↦ hGt0 _) n hself
  simp only [hYa]
  refine hmain.trans ?_
  -- the power of the sum of the carried weights
  rw [back fun U ↦ Gt U ^ (n + 2)]
  have hgc2 : Continuous fun U : Link4D (scaleBox4D r Nc) → G ↦
      ∑ i ∈ Finset.range (r + 1), (θ i ^ (n + 1))⁻¹ * Gf i U ^ (n + 2) :=
    continuous_finsetSum _ fun i hi ↦
      continuous_const.mul ((hGc i (Finset.mem_range.mp hi)).pow (n + 2))
  have hm1 : ladMean s β₀ Nc Kr r r (fun U ↦ Gt U ^ (n + 2)) ≤ ladMean s β₀ Nc Kr r r
      fun U ↦ ∑ i ∈ Finset.range (r + 1), (θ i ^ (n + 1))⁻¹ * Gf i U ^ (n + 2) :=
    ladMean_mono hs β₀ Nc hKr r r (hGtc.pow (n + 2)) hgc2 fun U ↦ by
      rw [hGt]
      exact sum_pow_succ_le_sum_weight (Finset.range (r + 1)) (θ := θ) (a := fun i ↦ Gf i U)
        (fun i hi ↦ hθ i (Finset.mem_range.mp hi)) hθ1
        (fun i hi ↦ hG0 i (Finset.mem_range.mp hi) U) (n + 1)
  have hs2 := ladMean_sum_range hs β₀ Nc hKr r r (r + 1)
    (f := fun i U ↦ (θ i ^ (n + 1))⁻¹ * Gf i U ^ (n + 2))
    fun i hi ↦ continuous_const.mul ((hGc i hi).pow (n + 2))
  refine hm1.trans (hs2.le.trans (Finset.sum_le_sum fun i hi ↦ ?_))
  have hi' := Finset.mem_range.mp hi
  have e : ladMean s β₀ Nc Kr r r (fun U ↦ (θ i ^ (n + 1))⁻¹ * Gf i U ^ (n + 2)) =
      (θ i ^ (n + 1))⁻¹ * ladMean s β₀ Nc Kr r r fun U ↦ Gf i U ^ (n + 2) :=
    ladMean_const_mul s β₀ Nc Kr r r _ _
  rw [e]
  exact mul_le_mul_of_nonneg_left (hGmom i hi' (n + 1))
    (inv_nonneg.mpr (pow_nonneg (hθ i hi').le _))

end Moments

/-! ## Section 2. The ladder is a chain of means, and the cut blocks of a function -/

section Chain

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {s : G → ℝ} {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {Kr : LadderSteps G Nc} {Rd : LadderReads Nc}

/-- The mean of a level of a ladder is a mean. -/
theorem isMean_ladMean (hs : Continuous s) (β₀ : ℝ) (hKr : LadderLaws G Nc Kr Rd) (r k : ℕ) :
    IsMean (ladMean s β₀ Nc Kr r k) where
  add f g hf hg := by
    obtain ⟨Cf, hCf⟩ := hf.2
    obtain ⟨Cg, hCg⟩ := hg.2
    exact ladMean_add_of_measurable hs β₀ Nc hKr r k hf.1 hg.1 hCf hCg
  smul c f := ladMean_const_mul s β₀ Nc Kr r k c f
  mono f g hf hg hfg := by
    obtain ⟨Cf, hCf⟩ := hf.2
    obtain ⟨Cg, hCg⟩ := hg.2
    exact ladMean_mono_of_measurable hs β₀ Nc hKr r k hf.1 hg.1 hCf hCg hfg
  one := by
    obtain ⟨hWc, hWpos⟩ := ladWeight_props G hs β₀ Nc hKr r k
    have hZ := integral_linkHaar4D_pos hWc hWpos
    unfold ladMean
    simp only [mul_one]
    exact div_self hZ.ne'

/-- The mean of a step of a ladder at a field is a mean. -/
theorem isMean_ladStep (hs : Continuous s) (β₀ : ℝ) (hKr : LadderLaws G Nc Kr Rd) (r k : ℕ)
    (X : Link4D (scaleBox4D k Nc) → G) : IsMean fun f ↦ ladStep s β₀ Nc Kr r k f X where
  add f g hf hg := by
    obtain ⟨Cf, hCf⟩ := hf.2
    obtain ⟨Cg, hCg⟩ := hg.2
    exact ladStep_add_of_measurable hs β₀ Nc hKr r k hf.1 hg.1 hCf hCg X
  smul c f := ladStep_const_mul s β₀ Nc Kr r k c f X
  mono f g hf hg hfg := by
    obtain ⟨Cf, hCf⟩ := hf.2
    obtain ⟨Cg, hCg⟩ := hg.2
    exact ladStep_mono_of_measurable hs β₀ Nc hKr r k hf.1 hg.1 hCf hCg hfg X
  one := by
    obtain ⟨hWc, hWpos⟩ := ladFine_props G hs β₀ Nc hKr r k
    change ladStep s β₀ Nc Kr r k (fun _ ↦ 1) X = 1
    rw [ladStep_eq_quot]
    simp only [mul_one]
    exact div_self ((hKr.step k).link.kerStepWeight_pos G hWc hWpos X).ne'

/-- The mean of a step of a bounded measurable function is bounded and measurable. -/
theorem bddMeas_ladStep (hs : Continuous s) (β₀ : ℝ) (hKr : LadderLaws G Nc Kr Rd) (r k : ℕ)
    {f : (Link4D (scaleBox4D (k + 1) Nc) → G) → ℝ} (hf : BddMeas f) :
    BddMeas (ladStep s β₀ Nc Kr r k f) := by
  obtain ⟨C, hC⟩ := hf.2
  exact bddMeas_of_continuous (continuous_ladStep_of_measurable hs β₀ Nc hKr r k hf.1 hC)

/-- **A LADDER IS A CHAIN OF MEANS.** -/
theorem meanChain_ladder (hs : Continuous s) (β₀ : ℝ) (hKr : LadderLaws G Nc Kr Rd) (r : ℕ) :
    MeanChain (Ω := fun i ↦ Link4D (scaleBox4D i Nc) → G) r
      (fun i ↦ ladMean s β₀ Nc Kr r i) (fun i ↦ ladStep s β₀ Nc Kr r i) where
  mean_isMean i _ := isMean_ladMean hs β₀ hKr r i
  step_isMean i _ X := isMean_ladStep hs β₀ hKr r i X
  step_meas i _ _ hf := bddMeas_ladStep hs β₀ hKr r i hf
  tower i hi f hf := by
    obtain ⟨C, hC⟩ := hf.2
    exact ladMean_succ_of_measurable hs β₀ Nc hKr hi hf.1 hC

/-- **`ladCut`.** THE CUT BLOCK OF A FUNCTION OF THE FINEST FIELD AT THE LEVEL `k`: `H` at the level
    `r`, and at a level `k < r` the one-step mean of the cutoff of the level `k + 1` times the cut
    block at the level `k + 1`. -/
def ladCut (s : G → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (Kr : LadderSteps G Nc)
    (χ : (i : ℕ) → (Link4D (scaleBox4D i Nc) → G) → ℝ) (r : ℕ)
    (H : (Link4D (scaleBox4D r Nc) → G) → ℝ) (k : ℕ) : (Link4D (scaleBox4D k Nc) → G) → ℝ :=
  if _hk : k < r then
    fun X ↦ ladStep s β₀ Nc Kr r k (fun U ↦ χ (k + 1) U * ladCut s β₀ Nc Kr χ r H (k + 1) U) X
  else if h : k = r then cast (by rw [h]) H
  else fun _ ↦ 0
termination_by r - k

omit [T2Space G] [SecondCountableTopology G] in
theorem ladCut_top (s : G → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (Kr : LadderSteps G Nc) (χ : (i : ℕ) → (Link4D (scaleBox4D i Nc) → G) → ℝ) (r : ℕ)
    (H : (Link4D (scaleBox4D r Nc) → G) → ℝ) : ladCut s β₀ Nc Kr χ r H r = H := by
  rw [ladCut]
  simp

omit [T2Space G] [SecondCountableTopology G] in
theorem ladCut_step (s : G → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (Kr : LadderSteps G Nc) (χ : (i : ℕ) → (Link4D (scaleBox4D i Nc) → G) → ℝ) {r k : ℕ}
    (hk : k < r) (H : (Link4D (scaleBox4D r Nc) → G) → ℝ) :
    ladCut s β₀ Nc Kr χ r H k = fun X ↦ ladStep s β₀ Nc Kr r k
      (fun U ↦ χ (k + 1) U * ladCut s β₀ Nc Kr χ r H (k + 1) U) X := by
  conv_lhs => rw [ladCut]
  simp [hk]

variable {χ : (i : ℕ) → (Link4D (scaleBox4D i Nc) → G) → ℝ}

theorem bddMeas_ladCut (hs : Continuous s) (β₀ : ℝ) (hKr : LadderLaws G Nc Kr Rd) {r : ℕ}
    (hχ : ∀ i ≤ r, BddMeas (χ i)) {H : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hH : BddMeas H) :
    ∀ d k : ℕ, k + d = r → BddMeas (ladCut s β₀ Nc Kr χ r H k) := by
  intro d
  induction d with
  | zero =>
    intro k hk
    obtain rfl : k = r := by omega
    rw [ladCut_top]
    exact hH
  | succ d ih =>
    intro k hk
    have hkr : k < r := by omega
    rw [ladCut_step s β₀ Nc Kr χ hkr H]
    exact bddMeas_ladStep hs β₀ hKr r k (bddMeas_mul (hχ (k + 1) hkr) (ih (k + 1) (by omega)))

/-- The blocks of two functions and the cut blocks of the second are a chain of cut blocks. -/
theorem cutChain_ladder (hs : Continuous s) (β₀ : ℝ) (hKr : LadderLaws G Nc Kr Rd) {r : ℕ}
    (hχ : ∀ i ≤ r, IsCutoff (χ i)) {F H : (Link4D (scaleBox4D r Nc) → G) → ℝ}
    (hF : Continuous F) (hH : Continuous H) (hH0 : ∀ U, 0 ≤ H U) :
    CutChain (Ω := fun i ↦ Link4D (scaleBox4D i Nc) → G) r (fun i ↦ ladStep s β₀ Nc Kr r i)
      (fun i ↦ ladBlock s β₀ Nc Kr r F i) (fun i ↦ ladBlock s β₀ Nc Kr r H i)
      (fun i ↦ ladCut s β₀ Nc Kr χ r H i) χ := by
  have mχ : ∀ i ≤ r, BddMeas (χ i) := fun i hi ↦ ⟨(hχ i hi).meas, 1, fun U ↦ by
    rw [abs_of_nonneg ((hχ i hi).nonneg U)]
    exact (hχ i hi).le_one U⟩
  exact {
    A_meas := fun i hi ↦ bddMeas_of_continuous (continuous_ladBlock hs β₀ Nc hKr r hF i hi)
    B_meas := fun i hi ↦ bddMeas_of_continuous (continuous_ladBlock hs β₀ Nc hKr r hH i hi)
    T_meas := fun i hi ↦ bddMeas_ladCut hs β₀ hKr mχ (bddMeas_of_continuous hH) (r - i) i
      (by omega)
    χ_meas := mχ
    χ_nonneg := fun i hi ↦ (hχ i hi).nonneg
    χ_le := fun i hi ↦ (hχ i hi).le_one
    B_nonneg := fun U ↦ by
      rw [ladBlock_top]
      exact hH0 U
    T_top := fun U ↦ by
      rw [ladCut_top, ladBlock_top]
    A_step := fun i hi U ↦ congrFun (ladBlock_step s β₀ Nc Kr hi F) U
    B_step := fun i hi U ↦ congrFun (ladBlock_step s β₀ Nc Kr hi H) U
    T_step := fun i hi U ↦ congrFun (ladCut_step s β₀ Nc Kr χ hi H) U }

/-- The fine weight of every step of a ladder is gauge invariant. -/
theorem ladFine_gauge (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (β₀ : ℝ)
    (hKr : LadderLaws G Nc Kr Rd) (r k : ℕ) (γ : Site4D (scaleBox4D (k + 1) Nc) → G)
    (U : Link4D (scaleBox4D (k + 1) Nc) → G) :
    ladFine G s β₀ Nc Kr r k (gaugeTransform4D γ U) = ladFine G s β₀ Nc Kr r k U := by
  unfold ladFine facFine
  rw [ladWeight_gauge G hs_conj β₀ Nc hKr r (k + 1) γ U,
    (hKr.step k).facMass_gauge (hKr.cost_gauge k) γ U]

/-- The mean of a step of a gauge invariant function is gauge invariant. -/
theorem ladStep_gauge (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (β₀ : ℝ)
    (hKr : LadderLaws G Nc Kr Rd) (r k : ℕ) {f : (Link4D (scaleBox4D (k + 1) Nc) → G) → ℝ}
    (hf : ∀ (γ : Site4D (scaleBox4D (k + 1) Nc) → G) (U : Link4D (scaleBox4D (k + 1) Nc) → G),
      f (gaugeTransform4D γ U) = f U) (γ : Site4D (scaleBox4D k Nc) → G)
    (V : Link4D (scaleBox4D k Nc) → G) :
    ladStep s β₀ Nc Kr r k f (gaugeTransform4D γ V) = ladStep s β₀ Nc Kr r k f V := by
  have hW := ladFine_gauge hs_conj β₀ hKr r k
  have a := (hKr.step k).weight_gauge (W := fun U ↦ ladFine G s β₀ Nc Kr r k U * f U)
    (fun g U ↦ by rw [hW g U, hf g U]) γ V
  have b := (hKr.step k).weight_gauge (W := ladFine G s β₀ Nc Kr r k) hW γ V
  rw [ladStep_eq_quot, ladStep_eq_quot, a, b]

/-- The cut blocks of a gauge invariant function are gauge invariant. -/
theorem ladCut_gauge (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (β₀ : ℝ)
    (hKr : LadderLaws G Nc Kr Rd) {r : ℕ}
    (hχ : ∀ i ≤ r, ∀ (γ : Site4D (scaleBox4D i Nc) → G) (V : Link4D (scaleBox4D i Nc) → G),
      χ i (gaugeTransform4D γ V) = χ i V) {H : (Link4D (scaleBox4D r Nc) → G) → ℝ}
    (hH : ∀ (γ : Site4D (scaleBox4D r Nc) → G) (U : Link4D (scaleBox4D r Nc) → G),
      H (gaugeTransform4D γ U) = H U) :
    ∀ d k : ℕ, k + d = r → ∀ (γ : Site4D (scaleBox4D k Nc) → G)
      (V : Link4D (scaleBox4D k Nc) → G),
      ladCut s β₀ Nc Kr χ r H k (gaugeTransform4D γ V) = ladCut s β₀ Nc Kr χ r H k V := by
  intro d
  induction d with
  | zero =>
    intro k hk γ V
    obtain rfl : k = r := by omega
    rw [ladCut_top]
    exact hH γ V
  | succ d ih =>
    intro k hk γ V
    have hkr : k < r := by omega
    rw [ladCut_step s β₀ Nc Kr χ hkr H]
    exact ladStep_gauge hs_conj β₀ hKr r k (fun g U ↦ by
      rw [hχ (k + 1) hkr g U, ih (k + 1) (by omega) g U]) γ V

end Chain

/-! ## Section 3. The rings of a ladder, and the cut block of a function of the outside -/

section Rings

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- The box of a level is the double of the box of the level before it. -/
theorem scaleBox4D_of_succ (Nc : Fin 4 → ℕ) {j r : ℕ} (hj : j + 1 = r) (μ : Fin 4) :
    scaleBox4D r Nc μ = 2 * scaleBox4D j Nc μ := by
  subst hj
  rfl

/-- **THE RINGS OF A LADDER**, with a cutoff at every level: for each step `j < r` a ring `Γ j` of
    blocks of the level `j` and its inside `Λ j`. AT EVERY FIELD `V` OF THE LEVEL `j` AT WHICH THE
    CUTOFF `χ j` IS NOT ZERO the held weight of the step times the next cutoff is a density with the
    four-point number `c j` across the ring, and the mean of the next cutoff under the step at `V`
    is at least `1 - q j ≥ exp (-η j)`; the links of the level `j + 1` in the ring and its inside
    read the inside of the next ring alone. -/
structure LadderRings (s : G → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (Kr : LadderSteps G Nc) (Rd : LadderReads Nc) (r : ℕ)
    (Γ Λ : (j : ℕ) → Finset (Site4D (scaleBox4D j Nc)))
    (χ : (i : ℕ) → (Link4D (scaleBox4D i Nc) → G) → ℝ) (c q η : ℕ → ℝ) : Prop where
  cut : ∀ i ≤ r, IsCutoff (χ i)
  cut_gauge : ∀ i ≤ r, ∀ (γ : Site4D (scaleBox4D i Nc) → G) (V : Link4D (scaleBox4D i Nc) → G),
    χ i (gaugeTransform4D γ V) = χ i V
  ring : ∀ j < r, ∀ V : Link4D (scaleBox4D j Nc) → G, χ j V ≠ 0 →
    RingDensity (Nc := scaleBox4D j Nc) (Nf := scaleBox4D (j + 1) Nc) (fun _ ↦ rfl) (Γ j) (Λ j)
      (fun U ↦ heldWeight (Kr.ker j) (ladFine G s β₀ Nc Kr r j) V U * χ (j + 1) U) (c j)
  price : ∀ j < r, ∀ V : Link4D (scaleBox4D j Nc) → G, χ j V ≠ 0 →
    1 - q j ≤ ladStep s β₀ Nc Kr r j (χ (j + 1)) V
  price_exp : ∀ j < r, Real.exp (-η j) ≤ 1 - q j
  nest : ∀ j, j + 1 < r → ∀ ℓ : Link4D (scaleBox4D (j + 1) Nc),
    fineBlock4D (Nc := scaleBox4D j Nc) (Nf := scaleBox4D (j + 1) Nc) (fun _ ↦ rfl) ℓ.1 ∈
      Γ j ∪ Λ j → Rd (j + 1) ℓ ⊆ Λ (j + 1)
  c_nonneg : ∀ j < r, 0 ≤ c j
  q_nonneg : ∀ j < r, 0 ≤ q j
  η_nonneg : ∀ j < r, 0 ≤ η j

/-- The number with which the cut block of a function of the outside is constant along the hole of
    the level `i`: the sum of the numbers and of the prices of the steps `i, …, r - 1`. -/
def holeNumber (c η : ℕ → ℝ) (r i : ℕ) : ℝ := ∑ l ∈ Finset.Ico i r, (c l + η l)

theorem holeNumber_top (c η : ℕ → ℝ) (r : ℕ) : holeNumber c η r r = 0 := by
  unfold holeNumber
  rw [Finset.Ico_self, Finset.sum_empty]

theorem holeNumber_step (c η : ℕ → ℝ) {r i : ℕ} (hi : i < r) :
    holeNumber c η r i = c i + η i + holeNumber c η r (i + 1) :=
  Finset.sum_eq_sum_Ico_succ_bot hi _

theorem holeNumber_nonneg {c η : ℕ → ℝ} {r : ℕ} (hc : ∀ j < r, 0 ≤ c j) (hη : ∀ j < r, 0 ≤ η j)
    (i : ℕ) : 0 ≤ holeNumber c η r i :=
  Finset.sum_nonneg fun l hl ↦
    add_nonneg (hc l (Finset.mem_Ico.mp hl).2) (hη l (Finset.mem_Ico.mp hl).2)

/-- The number of the covariance of the step `j` against the cut block of a function of the
    outside. -/
def ringNumber (c q η : ℕ → ℝ) (r j : ℕ) : ℝ :=
  (Real.exp (c j + holeNumber c η r (j + 1)) - 1 + q j) / (1 - q j)

variable {s : G → ℝ} {β₀ : ℝ} {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {Kr : LadderSteps G Nc}
  {Rd : LadderReads Nc} {r : ℕ} {Γ Λ : (j : ℕ) → Finset (Site4D (scaleBox4D j Nc))}
  {χ : (i : ℕ) → (Link4D (scaleBox4D i Nc) → G) → ℝ} {c q η : ℕ → ℝ}

omit [T2Space G] [SecondCountableTopology G] in
theorem LadderRings.one_sub_pos (h : LadderRings s β₀ Nc Kr Rd r Γ Λ χ c q η) {j : ℕ}
    (hj : j < r) : 0 < 1 - q j :=
  (Real.exp_pos _).trans_le (h.price_exp j hj)

omit [T2Space G] [SecondCountableTopology G] in
theorem LadderRings.ringNumber_nonneg (h : LadderRings s β₀ Nc Kr Rd r Γ Λ χ c q η) {j : ℕ}
    (hj : j < r) : 0 ≤ ringNumber c q η r j := by
  have h1 := Real.one_le_exp (add_nonneg (h.c_nonneg j hj)
    (holeNumber_nonneg h.c_nonneg h.η_nonneg (j + 1)))
  exact div_nonneg (by linarith [h.q_nonneg j hj]) (h.one_sub_pos hj).le

/-- **THE CUT BLOCK OF A FUNCTION OF THE OUTSIDE IS CONSTANT ALONG THE HOLE OF EVERY LEVEL**, up to
    the sum of the numbers of the steps behind it: for a continuous gauge invariant `H ≥ 0` of the
    finest field that does not read the links of the blocks of the last ring and its inside. -/
theorem LadderRings.outsideUpTo (h : LadderRings s β₀ Nc Kr Rd r Γ Λ χ c q η)
    (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (hKr : LadderLaws G Nc Kr Rd) {H : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hH : Continuous H)
    (hH0 : ∀ U, 0 ≤ H U)
    (hHi : ∀ (γ : Site4D (scaleBox4D r Nc) → G) (U : Link4D (scaleBox4D r Nc) → G),
      H (gaugeTransform4D γ U) = H U)
    (hHo : ∀ (j : ℕ) (hj : j + 1 = r) (U U' : Link4D (scaleBox4D r Nc) → G),
      (∀ e : Link4D (scaleBox4D r Nc),
        fineBlock4D (Nc := scaleBox4D j Nc) (Nf := scaleBox4D r Nc)
          (scaleBox4D_of_succ Nc hj) e.1 ∉ Γ j ∪ Λ j → U e = U' e) → H U = H U') :
    ∀ d j : ℕ, j + 1 + d = r → ∀ V : Link4D (scaleBox4D j Nc) → G, χ j V ≠ 0 →
      OutsideUpTo (Nc := scaleBox4D j Nc) (Nf := scaleBox4D (j + 1) Nc) (fun _ ↦ rfl) (Γ j ∪ Λ j)
        (fun U ↦ heldWeight (Kr.ker j) (ladFine G s β₀ Nc Kr r j) V U * χ (j + 1) U)
        (holeNumber c η r (j + 1)) (ladCut s β₀ Nc Kr χ r H (j + 1)) := by
  intro d
  induction d with
  | zero =>
    intro j hj V hV
    obtain rfl : r = j + 1 := by omega
    have hD := h.ring j (Nat.lt_succ_self j) V hV
    rw [holeNumber_top, ladCut_top]
    refine outsideUpTo_of_links (bddMeas_of_continuous hH) hH0 (fun g _ U ↦ hHi g U) hD.gauge
      fun U U' _ _ hU ↦ ?_
    rw [Real.exp_zero, one_mul]
    exact (hHo j rfl U U' hU).le
  | succ d ih =>
    intro j hj V hV
    have hjr : j < r := by omega
    have hj1 : j + 1 < r := by omega
    have hD := h.ring j hjr V hV
    have mχ : ∀ i ≤ r, BddMeas (χ i) := fun i hi ↦ ⟨(h.cut i hi).meas, 1, fun U ↦ by
      rw [abs_of_nonneg ((h.cut i hi).nonneg U)]
      exact (h.cut i hi).le_one U⟩
    have hbd := (cutChain_ladder hs β₀ hKr h.cut (F := fun _ ↦ 0) continuous_const hH hH0).bounds
      (meanChain_ladder hs β₀ hKr r) (r - (j + 1)) (j + 1) (by omega)
    refine outsideUpTo_of_links (bddMeas_ladCut hs β₀ hKr mχ (bddMeas_of_continuous hH)
      (r - (j + 1)) (j + 1) (by omega)) (fun U ↦ (hbd U).1)
      (fun g _ U ↦ ladCut_gauge hs_conj β₀ hKr h.cut_gauge hHi (r - (j + 1)) (j + 1) (by omega) g U)
      hD.gauge fun U U' _ hU' hag ↦ ?_
    have hχU' : χ (j + 1) U' ≠ 0 := fun h0 ↦ hU' (by
      rw [h0, mul_zero])
    have hv : ∀ ℓ : Link4D (scaleBox4D (j + 1) Nc), U ℓ ≠ U' ℓ → Rd (j + 1) ℓ ⊆ Λ (j + 1) :=
      fun ℓ hℓ ↦ by
        by_contra hcon
        exact hℓ (hag ℓ fun hm ↦ hcon (h.nest j hj1 ℓ hm))
    obtain ⟨hWc, hWpos⟩ := ladFine_props G hs β₀ Nc hKr r (j + 1)
    have key := kerStepMean_cut_le_of_ring (hKr.step (j + 1)).link hWc hWpos
      (h.cut (j + 1 + 1) hj1) (h.ring (j + 1) hj1 U' hχU') (ih (j + 1) (by omega) U' hχU')
      (h.price_exp (j + 1) hj1) (h.price (j + 1) hj1 U' hχU') hv
    have e : c (j + 1) + η (j + 1) + holeNumber c η r (j + 1 + 1) =
        c (j + 1) + holeNumber c η r (j + 1 + 1) + η (j + 1) := by ring
    rw [ladCut_step s β₀ Nc Kr χ hj1 H, holeNumber_step c η hj1, e]
    exact key

/-- **THE COVARIANCE OF A STEP** of a function of the inside of its ring and the cut block of a
    function of the outside, at every field at which the cutoff of the level is not zero. -/
theorem LadderRings.cov_le (h : LadderRings s β₀ Nc Kr Rd r Γ Λ χ c q η)
    (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (hKr : LadderLaws G Nc Kr Rd) {H : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hH : Continuous H)
    (hH0 : ∀ U, 0 ≤ H U)
    (hHi : ∀ (γ : Site4D (scaleBox4D r Nc) → G) (U : Link4D (scaleBox4D r Nc) → G),
      H (gaugeTransform4D γ U) = H U)
    (hHo : ∀ (j : ℕ) (hj : j + 1 = r) (U U' : Link4D (scaleBox4D r Nc) → G),
      (∀ e : Link4D (scaleBox4D r Nc),
        fineBlock4D (Nc := scaleBox4D j Nc) (Nf := scaleBox4D r Nc)
          (scaleBox4D_of_succ Nc hj) e.1 ∉ Γ j ∪ Λ j → U e = U' e) → H U = H U')
    {j : ℕ} (hj : j < r) {P : (Link4D (scaleBox4D (j + 1) Nc) → G) → ℝ} (hPm : BddMeas P)
    (hPr : ReadsTreeGaugeOn (Nc := scaleBox4D j Nc) (Nf := scaleBox4D (j + 1) Nc) (fun _ ↦ rfl)
      (Λ j) P) (V : Link4D (scaleBox4D j Nc) → G) (hV : χ j V ≠ 0) :
    |ladStep s β₀ Nc Kr r j (fun U ↦ P U * ladCut s β₀ Nc Kr χ r H (j + 1) U) V -
        ladStep s β₀ Nc Kr r j P V *
          ladStep s β₀ Nc Kr r j (ladCut s β₀ Nc Kr χ r H (j + 1)) V| ≤
      ringNumber c q η r j * (ladStep s β₀ Nc Kr r j (fun U ↦ |P U|) V *
          ladStep s β₀ Nc Kr r j (ladCut s β₀ Nc Kr χ r H (j + 1)) V) +
        ladStep s β₀ Nc Kr r j
          (fun U ↦ (1 - χ (j + 1) U) * (|P U| * ladCut s β₀ Nc Kr χ r H (j + 1) U)) V +
        (ladStep s β₀ Nc Kr r j (fun U ↦ (1 - χ (j + 1) U) * |P U|) V *
            ladStep s β₀ Nc Kr r j (ladCut s β₀ Nc Kr χ r H (j + 1)) V +
          ladStep s β₀ Nc Kr r j (fun U ↦ |P U|) V * ladStep s β₀ Nc Kr r j
            (fun U ↦ (1 - χ (j + 1) U) * ladCut s β₀ Nc Kr χ r H (j + 1) U) V) := by
  obtain ⟨hWc, hWpos⟩ := ladFine_props G hs β₀ Nc hKr r j
  exact abs_kerStepMean_cov_le_of_ring (hKr.step j).link hWc hWpos (h.cut (j + 1) hj)
    (h.ring j hj V hV) ⟨hPm, hPr⟩ (add_nonneg (h.c_nonneg j hj)
      (holeNumber_nonneg h.c_nonneg h.η_nonneg (j + 1)))
    (h.outsideUpTo hs hs_conj hKr hH hH0 hHi hHo (r - (j + 1)) j (by omega) V hV)
    (by linarith [h.one_sub_pos hj]) (h.price j hj V hV)

end Rings

/-! ## Section 4. The weights of the levels, and the moments of the annulus mean from a pairing -/

section Final

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- **THE WEIGHT OF A LEVEL**: the distance of the block of `F` to `P i`; twice the number `Cs i`
    times the majorant `σ i` of the place where the cutoff of the level fails; and, for `i < r`, the
    mean of the step `i` of the distance at the next level and the bound `CP (i + 1)` of `P (i + 1)`
    times the number `K i` of the step plus the mean of the step of `σ (i + 1)`. -/
def cleanWeight (s : G → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (Kr : LadderSteps G Nc)
    (r : ℕ) (F : (Link4D (scaleBox4D r Nc) → G) → ℝ)
    (P σ : (i : ℕ) → (Link4D (scaleBox4D i Nc) → G) → ℝ) (CP Cs K : ℕ → ℝ) (i : ℕ)
    (V : Link4D (scaleBox4D i Nc) → G) : ℝ :=
  |ladBlock s β₀ Nc Kr r F i V - P i V| + 2 * Cs i * σ i V +
    if i < r then
      ladStep s β₀ Nc Kr r i (fun U ↦ |ladBlock s β₀ Nc Kr r F (i + 1) U - P (i + 1) U|) V +
        CP (i + 1) * (K i + ladStep s β₀ Nc Kr r i (σ (i + 1)) V)
    else 0

variable {s : G → ℝ} {β₀ : ℝ} {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {Kr : LadderSteps G Nc}
  {Rd : LadderReads Nc} {r : ℕ} {F : (Link4D (scaleBox4D r Nc) → G) → ℝ}
  {P σ : (i : ℕ) → (Link4D (scaleBox4D i Nc) → G) → ℝ} {CP Cs K : ℕ → ℝ}

theorem continuous_cleanWeight (hs : Continuous s) (β₀ : ℝ) (hKr : LadderLaws G Nc Kr Rd)
    (hF : Continuous F) (hPc : ∀ i ≤ r, Continuous (P i)) (hσc : ∀ i ≤ r, Continuous (σ i))
    (CP Cs K : ℕ → ℝ) {i : ℕ} (hi : i ≤ r) :
    Continuous (cleanWeight s β₀ Nc Kr r F P σ CP Cs K i) := by
  have h1 : Continuous fun V ↦ |ladBlock s β₀ Nc Kr r F i V - P i V| + 2 * Cs i * σ i V :=
    ((continuous_ladBlock hs β₀ Nc hKr r hF i hi).sub (hPc i hi)).abs.add
      (continuous_const.mul (hσc i hi))
  by_cases hir : i < r
  · have h2 : Continuous fun V ↦ ladStep s β₀ Nc Kr r i
        (fun U ↦ |ladBlock s β₀ Nc Kr r F (i + 1) U - P (i + 1) U|) V +
          CP (i + 1) * (K i + ladStep s β₀ Nc Kr r i (σ (i + 1)) V) :=
      (continuous_ladStep hs β₀ Nc hKr r i ((continuous_ladBlock hs β₀ Nc hKr r hF (i + 1)
        hir).sub (hPc (i + 1) hir)).abs).add (continuous_const.mul (continuous_const.add
          (continuous_ladStep hs β₀ Nc hKr r i (hσc (i + 1) hir))))
    have e : cleanWeight s β₀ Nc Kr r F P σ CP Cs K i = fun V ↦
        |ladBlock s β₀ Nc Kr r F i V - P i V| + 2 * Cs i * σ i V +
        (ladStep s β₀ Nc Kr r i (fun U ↦ |ladBlock s β₀ Nc Kr r F (i + 1) U - P (i + 1) U|) V +
          CP (i + 1) * (K i + ladStep s β₀ Nc Kr r i (σ (i + 1)) V)) := funext fun V ↦ by
      unfold cleanWeight
      rw [ite_eq_left hir]
    rw [e]
    exact h1.add h2
  · have e : cleanWeight s β₀ Nc Kr r F P σ CP Cs K i = fun V ↦
        |ladBlock s β₀ Nc Kr r F i V - P i V| + 2 * Cs i * σ i V := funext fun V ↦ by
      unfold cleanWeight
      rw [ite_eq_right hir, add_zero]
    rw [e]
    exact h1

theorem cleanWeight_nonneg (hs : Continuous s) (β₀ : ℝ) (hKr : LadderLaws G Nc Kr Rd)
    (hσ0 : ∀ i ≤ r, ∀ V, 0 ≤ σ i V) (hCP0 : ∀ i, 0 ≤ CP i) (hCs0 : ∀ i, 0 ≤ Cs i)
    (hK : ∀ j < r, 0 ≤ K j) {i : ℕ} (hi : i ≤ r) (V : Link4D (scaleBox4D i Nc) → G) :
    0 ≤ cleanWeight s β₀ Nc Kr r F P σ CP Cs K i V := by
  unfold cleanWeight
  have h1 : 0 ≤ |ladBlock s β₀ Nc Kr r F i V - P i V| + 2 * Cs i * σ i V :=
    add_nonneg (abs_nonneg _) (mul_nonneg (mul_nonneg zero_le_two (hCs0 i)) (hσ0 i hi V))
  by_cases hir : i < r
  · rw [ite_eq_left hir]
    exact add_nonneg h1 (add_nonneg (ladStep_nonneg hs β₀ Nc hKr r i (fun U ↦ abs_nonneg _) V)
      (mul_nonneg (hCP0 (i + 1)) (add_nonneg (hK i hir)
        (ladStep_nonneg hs β₀ Nc hKr r i (hσ0 (i + 1) hir) V))))
  · rw [ite_eq_right hir, add_zero]
    exact h1

variable {Γ Λ : (j : ℕ) → Finset (Site4D (scaleBox4D j Nc))}
  {χ : (i : ℕ) → (Link4D (scaleBox4D i Nc) → G) → ℝ} {c q η : ℕ → ℝ}

/-- **FROM THE BOUND OF A CHAIN OF MEANS TO THE WEIGHTS OF THE LEVELS**: the two sums of a chain of
    cut blocks are at most the sum of the means of `cleanWeight` times the blocks. -/
theorem sum_levels_le_cleanWeight (hs : Continuous s) (hKr : LadderLaws G Nc Kr Rd)
    (hF : Continuous F) {H : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hH : Continuous H)
    (hH0 : ∀ U, 0 ≤ H U) (hχ : ∀ i ≤ r, IsCutoff (χ i)) (hPc : ∀ i ≤ r, Continuous (P i))
    (hCP0 : ∀ i, 0 ≤ CP i) (hCs0 : ∀ i, 0 ≤ Cs i) (hσc : ∀ i ≤ r, Continuous (σ i))
    (hσ : ∀ i ≤ r, ∀ V, 1 - χ i V ≤ σ i V) :
    ∑ l ∈ Finset.range (r + 1), ladMean s β₀ Nc Kr r l (fun V ↦
        upWeight (fun i ↦ ladBlock s β₀ Nc Kr r F i) P χ Cs l V * ladBlock s β₀ Nc Kr r H l V) +
      ∑ l ∈ Finset.range r, ladMean s β₀ Nc Kr r l (fun V ↦
        downWeight (fun i ↦ ladStep s β₀ Nc Kr r i) (fun i ↦ ladBlock s β₀ Nc Kr r F i) P χ CP K
          l V * ladBlock s β₀ Nc Kr r H l V) ≤
    ∑ i ∈ Finset.range (r + 1), ladMean s β₀ Nc Kr r i fun V ↦
      cleanWeight s β₀ Nc Kr r F P σ CP Cs K i V * ladBlock s β₀ Nc Kr r H i V := by
  have hM := meanChain_ladder hs β₀ hKr r
  have hC := cutChain_ladder hs β₀ hKr hχ hF hH hH0
  have mP : ∀ i ≤ r, BddMeas (P i) := fun i hi ↦ bddMeas_of_continuous (hPc i hi)
  have hB0 : ∀ i ≤ r, ∀ V, 0 ≤ ladBlock s β₀ Nc Kr r H i V := fun i hi V ↦ hC.nonneg hM hi V
  have mW : ∀ i ≤ r, BddMeas fun V ↦ cleanWeight s β₀ Nc Kr r F P σ CP Cs K i V *
      ladBlock s β₀ Nc Kr r H i V := fun i hi ↦
    bddMeas_of_continuous ((continuous_cleanWeight hs β₀ hKr hF hPc hσc CP Cs _ hi).mul
      (continuous_ladBlock hs β₀ Nc hKr r hH i hi))
  -- the weight of the level from the place where its cutoff fails
  have up : ∀ i ≤ r, ∀ V, upWeight (fun i ↦ ladBlock s β₀ Nc Kr r F i) P χ Cs i V ≤
      |ladBlock s β₀ Nc Kr r F i V - P i V| + 2 * Cs i * σ i V := fun i hi V ↦
    add_le_add le_rfl (mul_le_mul_of_nonneg_left (hσ i hi V)
      (mul_nonneg zero_le_two (hCs0 i)))
  have mU : ∀ i ≤ r, BddMeas fun V ↦ upWeight (fun i ↦ ladBlock s β₀ Nc Kr r F i) P χ Cs i V *
      ladBlock s β₀ Nc Kr r H i V :=
    fun i hi ↦ bddMeas_mul (bddMeas_upWeight hC mP _ hi) (hC.B_meas i hi)
  have mD : ∀ i < r, BddMeas fun V ↦ downWeight (fun i ↦ ladStep s β₀ Nc Kr r i)
      (fun i ↦ ladBlock s β₀ Nc Kr r F i) P χ CP K i V * ladBlock s β₀ Nc Kr r H i V := fun i hi ↦
    bddMeas_mul (bddMeas_downWeight hM hC mP CP _ hi) (hC.B_meas i hi.le)
  have level : ∀ i ∈ Finset.range (r + 1),
      (ladMean s β₀ Nc Kr r i fun V ↦ upWeight (fun i ↦ ladBlock s β₀ Nc Kr r F i) P χ Cs i V *
          ladBlock s β₀ Nc Kr r H i V) +
        (if i < r then ladMean s β₀ Nc Kr r i fun V ↦
          downWeight (fun i ↦ ladStep s β₀ Nc Kr r i) (fun i ↦ ladBlock s β₀ Nc Kr r F i) P χ CP K
            i V * ladBlock s β₀ Nc Kr r H i V else 0) ≤
      ladMean s β₀ Nc Kr r i fun V ↦
        cleanWeight s β₀ Nc Kr r F P σ CP Cs K i V * ladBlock s β₀ Nc Kr r H i V := fun i hi ↦ by
    have hi' : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hE := isMean_ladMean hs β₀ hKr r i
    by_cases hir : i < r
    · rw [ite_eq_left hir, ← hE.add _ _ (mU i hi') (mD i hir)]
      refine hE.mono _ _ (bddMeas_add (mU i hi') (mD i hir)) (mW i hi') fun V ↦ ?_
      rw [← add_mul]
      refine mul_le_mul_of_nonneg_right ?_ (hB0 i hi' V)
      unfold cleanWeight
      rw [ite_eq_left hir]
      refine add_le_add (up i hi' V) (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl ?_) (hCP0 (i + 1))))
      exact (isMean_ladStep hs β₀ hKr r i V).mono _ _
        (Aperanton.CovarianceAlongAChainOfMeansWithACutoffAtEveryLevel4D.bddMeas_sub
          (bddMeas_const 1) (hC.χ_meas (i + 1) hir))
        (bddMeas_of_continuous (hσc (i + 1) hir)) (hσ (i + 1) hir)
    · rw [ite_eq_right hir, add_zero]
      refine hE.mono _ _ (mU i hi') (mW i hi') fun V ↦
        mul_le_mul_of_nonneg_right ?_ (hB0 i hi' V)
      unfold cleanWeight
      rw [ite_eq_right hir, add_zero]
      exact up i hi' V
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum level)
  rw [Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) rfl ?_
  rw [Finset.sum_range_succ, ite_eq_right (lt_irrefl r), add_zero]
  exact Finset.sum_congr rfl fun j hj ↦ (ite_eq_left (Finset.mem_range.mp hj)).symm

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- A gauge change of a configuration is one of the transported configuration. -/
theorem castCfg_gauge {N₁ N₂ : Fin 4 → ℕ} (h : N₁ = N₂) (γ : Site4D N₁ → G) :
    ∃ γ' : Site4D N₂ → G, ∀ U : Link4D N₁ → G,
      castCfg h (gaugeTransform4D γ U) = gaugeTransform4D γ' (castCfg h U) := by
  subst h
  exact ⟨γ, fun U ↦ rfl⟩

/-- **THE MOMENTS OF THE ANNULUS MEAN FROM THE PAIRINGS OF ITS FIELD AGAINST THE WEIGHTS OF THE
    LEVELS**: on a cube that is the finest box of a ladder, for a continuous gauge invariant cell
    field `ψ z`, `F` the field less its mean. If for every continuous gauge invariant `H ≥ 0` of the
    links outside the ball of the radius `R` about `z` the pairing of `F` with `H` is at most the
    sum over the levels of the mean of `cleanWeight i` times the block of `H`, then for `θ i > 0`
    with the sum one and every `n` Wilson's mean of the `(n + 2)`-th power of the centred annulus
    mean is at most `Σ_(i ≤ r) (θ i ^ (n + 1))⁻¹ ladMean i (cleanWeight i ^ (n + 2))`. -/
theorem ymExpect4D_abs_pow_annulusCondCentred_le_of_pairing (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (hKr : LadderLaws G Nc Kr Rd) {M' R : ℕ}
    [NeZero M'] (h : scaleBox4D r Nc = cube4 M') (hR : 1 ≤ R)
    {ψ : Site4D (cube4 M') → (Link4D (cube4 M') → G) → ℝ} (z : Site4D (cube4 M'))
    (hψ : Continuous (ψ z))
    (hψi : ∀ (γ : Site4D (cube4 M') → G) (U : Link4D (cube4 M') → G),
      ψ z (gaugeTransform4D γ U) = ψ z U)
    (hPc : ∀ i ≤ r, Continuous (P i)) (hCP0 : ∀ i, 0 ≤ CP i) (hCs0 : ∀ i, 0 ≤ Cs i)
    (hK0 : ∀ j < r, 0 ≤ K j) (hσc : ∀ i ≤ r, Continuous (σ i)) (hσ0 : ∀ i ≤ r, ∀ V, 0 ≤ σ i V)
    (hpair : ∀ H : (Link4D (cube4 M') → G) → ℝ, Continuous H → (∀ U, 0 ≤ H U) →
      (∀ (γ : Site4D (cube4 M') → G) (U : Link4D (cube4 M') → G),
        H (gaugeTransform4D γ U) = H U) →
      (∀ U₁ U₂ : Link4D (cube4 M') → G,
        (∀ e : Link4D (cube4 M'), ¬ ballLinkPred M' R z e → U₁ e = U₂ e) → H U₁ = H U₂) →
      |ladMean s β₀ Nc Kr r r fun U ↦
          (ψ z (castCfg h U) - fieldMean s β₀ (cube4 M') ψ) * H (castCfg h U)| ≤
        ∑ i ∈ Finset.range (r + 1), ladMean s β₀ Nc Kr r i fun V ↦
          cleanWeight s β₀ Nc Kr r (fun U ↦ ψ z (castCfg h U) - fieldMean s β₀ (cube4 M') ψ) P σ
            CP Cs K i V * ladBlock s β₀ Nc Kr r (fun U ↦ H (castCfg h U)) i V)
    {θ : ℕ → ℝ} (hθ : ∀ i < r + 1, 0 < θ i) (hθ1 : ∑ i ∈ Finset.range (r + 1), θ i = 1) (n : ℕ) :
    ymExpect4D G s β₀ (cube4 M') (fun U ↦ |annulusCondCentred G s β₀ M' R ψ z U| ^ (n + 2)) ≤
      ∑ i ∈ Finset.range (r + 1), (θ i ^ (n + 1))⁻¹ * ladMean s β₀ Nc Kr r i fun V ↦
        cleanWeight s β₀ Nc Kr r (fun U ↦ ψ z (castCfg h U) - fieldMean s β₀ (cube4 M') ψ) P σ CP
          Cs K i V ^ (n + 2) := by
  have hF : Continuous fun U : Link4D (scaleBox4D r Nc) → G ↦
      ψ z (castCfg h U) - fieldMean s β₀ (cube4 M') ψ :=
    (hψ.comp (continuous_castCfg h)).sub continuous_const
  refine (ymExpect4D_abs_pow_annulusCondCentred_le G hs β₀ hR z hψ (n + 2)).trans
    (ymExpect4D_abs_pow_ballCondExpect_sub_le_of_invariant_pairings hs hs_conj β₀ hKr h z hψ hψi
      (fieldMean s β₀ (cube4 M') ψ)
      (fun i hi ↦ continuous_cleanWeight hs β₀ hKr hF hPc hσc CP Cs _ (Nat.lt_succ_iff.mp hi))
      (fun i hi V ↦ cleanWeight_nonneg hs β₀ hKr hσ0 hCP0 hCs0 hK0 (Nat.lt_succ_iff.mp hi) V) hθ hθ1
      (fun H hHc hH0 hHi hHo ↦ ?_) n)
  refine le_trans (le_of_eq (congrArg _ ?_)) (hpair H hHc hH0 hHi hHo)
  rw [ladMean_top, ← ymExpect4D_castCfg G s β₀ h fun U ↦
    H U * (ψ z U - fieldMean s β₀ (cube4 M') ψ)]
  exact congrArg _ (funext fun U ↦ mul_comm _ _)

/-! ## Section 5. The moments of the annulus mean from the rings of a ladder -/

/-- **THE PAIRING OF A FUNCTION OF THE FINEST FIELD WITH AN INVARIANT FUNCTION OF THE OUTSIDE**
    against the weights of the levels. -/
theorem LadderRings.pairing_le (h : LadderRings s β₀ Nc Kr Rd r Γ Λ χ c q η)
    (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (hKr : LadderLaws G Nc Kr Rd) (hF : Continuous F)
    {H : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hH : Continuous H) (hH0 : ∀ U, 0 ≤ H U)
    (hHi : ∀ (γ : Site4D (scaleBox4D r Nc) → G) (U : Link4D (scaleBox4D r Nc) → G),
      H (gaugeTransform4D γ U) = H U)
    (hHo : ∀ (j : ℕ) (hj : j + 1 = r) (U U' : Link4D (scaleBox4D r Nc) → G),
      (∀ e : Link4D (scaleBox4D r Nc),
        fineBlock4D (Nc := scaleBox4D j Nc) (Nf := scaleBox4D r Nc)
          (scaleBox4D_of_succ Nc hj) e.1 ∉ Γ j ∪ Λ j → U e = U' e) → H U = H U')
    (hPc : ∀ i ≤ r, Continuous (P i)) (hP0 : ∀ V, P 0 V = 0) (hCP0 : ∀ i, 0 ≤ CP i)
    (hCP : ∀ i ≤ r, ∀ V, |P i V| ≤ CP i)
    (hPr : ∀ j < r, ReadsTreeGaugeOn (Nc := scaleBox4D j Nc) (Nf := scaleBox4D (j + 1) Nc)
      (fun _ ↦ rfl) (Λ j) (P (j + 1)))
    (hσc : ∀ i ≤ r, Continuous (σ i)) (hσ : ∀ i ≤ r, ∀ V, 1 - χ i V ≤ σ i V) :
    |ladMean s β₀ Nc Kr r r fun U ↦ F U * H U| ≤
      ∑ i ∈ Finset.range (r + 1), ladMean s β₀ Nc Kr r i fun V ↦
        cleanWeight s β₀ Nc Kr r F P σ CP (fun i ↦ ∑ l ∈ Finset.range (i + 1), CP (l + 1))
          (ringNumber c q η r) i V * ladBlock s β₀ Nc Kr r H i V := by
  have hM := meanChain_ladder hs β₀ hKr r
  have hC := cutChain_ladder hs β₀ hKr h.cut hF hH hH0
  have mP : ∀ i ≤ r, BddMeas (P i) := fun i hi ↦ bddMeas_of_continuous (hPc i hi)
  have main := hC.pairing_le hM mP hP0 hCP0 hCP (K := ringNumber c q η r)
    (fun j hj ↦ h.ringNumber_nonneg hj) fun j hj V hV ↦
      h.cov_le hs hs_conj hKr hH hH0 hHi hHo hj (mP (j + 1) hj) (hPr j hj) V hV
  simp only [ladBlock_top] at main
  exact main.trans (sum_levels_le_cleanWeight hs hKr hF hH hH0 h.cut hPc hCP0
    (fun i ↦ Finset.sum_nonneg fun l _ ↦ hCP0 (l + 1)) hσc hσ)

/-- **THE MOMENTS OF THE ANNULUS MEAN FROM THE RINGS OF A LADDER**: on a cube that is the finest box
    of a ladder with rings (`LadderRings`), with every link of the blocks of the last ring and its
    inside in the ball of the radius `R` about `z`, for a continuous gauge invariant cell field
    `ψ z`, `F` the field less its mean, functions `P i` with `|P i| ≤ CP i`, `P 0 = 0`, `P (j + 1)`
    reading the inside of the ring of the step `j`, and continuous majorants `σ i ≥ 1 - χ i`: for
    `θ i > 0` with the sum one and every `n`, Wilson's mean of the `(n + 2)`-th power of the centred
    annulus mean is at most `Σ_(i ≤ r) (θ i ^ (n + 1))⁻¹ ladMean i (cleanWeight i ^ (n + 2))`. -/
theorem ymExpect4D_abs_pow_annulusCondCentred_le_of_rings (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (hKr : LadderLaws G Nc Kr Rd)
    (hL : LadderRings s β₀ Nc Kr Rd r Γ Λ χ c q η) {M' R : ℕ} [NeZero M']
    (h : scaleBox4D r Nc = cube4 M') (hR : 1 ≤ R)
    {ψ : Site4D (cube4 M') → (Link4D (cube4 M') → G) → ℝ} (z : Site4D (cube4 M'))
    (hψ : Continuous (ψ z))
    (hψi : ∀ (γ : Site4D (cube4 M') → G) (U : Link4D (cube4 M') → G),
      ψ z (gaugeTransform4D γ U) = ψ z U)
    (hball : ∀ (j : ℕ) (hj : j + 1 = r) (e : Link4D (scaleBox4D r Nc)),
      fineBlock4D (Nc := scaleBox4D j Nc) (Nf := scaleBox4D r Nc)
        (scaleBox4D_of_succ Nc hj) e.1 ∈ Γ j ∪ Λ j → ballLinkPred M' R z (castLink h e))
    (hPc : ∀ i ≤ r, Continuous (P i)) (hP0 : ∀ V, P 0 V = 0) (hCP0 : ∀ i, 0 ≤ CP i)
    (hCP : ∀ i ≤ r, ∀ V, |P i V| ≤ CP i)
    (hPr : ∀ j < r, ReadsTreeGaugeOn (Nc := scaleBox4D j Nc) (Nf := scaleBox4D (j + 1) Nc)
      (fun _ ↦ rfl) (Λ j) (P (j + 1)))
    (hσc : ∀ i ≤ r, Continuous (σ i)) (hσ : ∀ i ≤ r, ∀ V, 1 - χ i V ≤ σ i V)
    {θ : ℕ → ℝ} (hθ : ∀ i < r + 1, 0 < θ i) (hθ1 : ∑ i ∈ Finset.range (r + 1), θ i = 1) (n : ℕ) :
    ymExpect4D G s β₀ (cube4 M') (fun U ↦ |annulusCondCentred G s β₀ M' R ψ z U| ^ (n + 2)) ≤
      ∑ i ∈ Finset.range (r + 1), (θ i ^ (n + 1))⁻¹ * ladMean s β₀ Nc Kr r i fun V ↦
        cleanWeight s β₀ Nc Kr r (fun U ↦ ψ z (castCfg h U) - fieldMean s β₀ (cube4 M') ψ) P σ CP
          (fun i ↦ ∑ l ∈ Finset.range (i + 1), CP (l + 1)) (ringNumber c q η r) i V ^ (n + 2) := by
  have hF : Continuous fun U : Link4D (scaleBox4D r Nc) → G ↦
      ψ z (castCfg h U) - fieldMean s β₀ (cube4 M') ψ :=
    (hψ.comp (continuous_castCfg h)).sub continuous_const
  exact ymExpect4D_abs_pow_annulusCondCentred_le_of_pairing hs hs_conj hKr h hR z hψ hψi hPc hCP0
    (fun i ↦ Finset.sum_nonneg fun l _ ↦ hCP0 (l + 1)) (fun j hj ↦ hL.ringNumber_nonneg hj) hσc
    (fun i hi V ↦ (sub_nonneg.mpr ((hL.cut i hi).le_one V)).trans (hσ i hi V))
    (fun H hHc hH0 hHi hHo ↦ hL.pairing_le hs hs_conj hKr hF (H := fun U ↦ H (castCfg h U))
      (hHc.comp (continuous_castCfg h)) (fun U ↦ hH0 _) (fun γ U ↦ by
        obtain ⟨γ', hγ⟩ := castCfg_gauge (G := G) h γ
        rw [hγ U, hHi])
      (fun j hj U U' hU ↦ hHo _ _ (castCfg_agree_of_agree h (P := ballLinkPred M' R z) fun e he ↦
        hU e fun hm ↦ he (hball j hj e hm))) hPc hP0 hCP0 hCP hPr hσc hσ) hθ hθ1 n

end Final

end

end Aperanton.MomentsOfTheAnnulusMeanFromTheRingsOfALadderWithCutoffs4D
