/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D

/-!
# The mean of the excess variance is minus the variance of the conditional means

Namespace `Aperanton.MeanOfTheExcessVarianceIsMinusTheVarianceOfTheConditionalMeans4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file, without its probe and its forged claim for now. PROBE AND FORGED
CLAIM OWED: the probe (`#print axioms`) and the forged claim of this module were not run.

## What it binds

Wilson's law on the torus tilted by a continuous function, and its conditional laws given the
links outside a region: `torusTiltMean`, `condTiltMean`, `condTiltVar` (root 2298), the excess
conditional variance of one box `boxExcessVar` (root 2302), the covariance `torusTiltCov`
(root 2309), the joint excess variance `jointExcessVar` of several regions (root 2314).

## What it proves

1. `torusTiltMean_mul_condTiltMean`: THE PULL-OUT UNDER A TILT. If the tilt is `c * H` plus a
   function that reads no link of `P`, then under the tilted law the mean of `T` times the tilted
   conditional mean of `Φ` is the mean of `T * Φ`, for `T` that reads no link of `P`.
2. `torusTiltMean_boxExcessVar`: THE MEAN OF THE EXCESS VARIANCE, for every set `P` of links,
   every continuous `H` and every tilt `a`: under Wilson's law tilted by `a * H` it is minus the
   variance of the tilted conditional mean of `H`. `variance_condTiltMean_le`: a bound `-C` of the
   excess variance at every configuration asks `C` to be at least that variance.
3. `ymExpect4D_sq_condMean_sub_mean`, `ymExpect4D_sq_condMean_sub_mean_le`: at the tilt `0` the
   second moment of the conditional mean less the mean is minus the mean of the excess variance;
   with the bound `-C` on an event `E` it is at most `C` plus the variance of `H` times the weight
   of the complement of `E`.
4. `torusTiltMean_jointExcessVar`: the same law for the joint excess variance of several separated
   regions, with the sum of the tilted conditional means.
5. `mul_sq_le_of_neg_le_boxExcessVar`: WHAT TWO PHASES FORCE ON THE CONSTANT. If the conditional
   mean of `H` is at least `m₁` on an event of the weight `p` and at most `m₂ < m₁` on an event of
   the weight `q`, then `p * q * (m₁ - m₂) ^ 2` is at most `p + q` times the sum of `C` and the
   variance of `H` times the weight of the complement of `E`.

## The row

`ymExpect4D_sq_sub_const_eq_ballCondExpect_split` (root 644) is the law of the total variance for
the balls at the tilt `0`. Here it holds under the tilt, for every set of links and for several
regions, in the form that roots 2298, 2302 and 2314 ask for.

## The constants

For `H` that reads no link of `P` the conditional variance is `0` and the conditional mean is `H`:
the excess variance is minus the variance of `H` at every configuration, and statement 2 is an
equality of that number with itself. For two phases of the weights `1 / 2` whose conditional sums
over a box of `n` cells differ by `n * e`, statement 5 with `E` everything reads
`n ^ 2 * e ^ 2 / 4 ≤ C`.

## The controls

With the sign plus statement 2 fails for the `H` of the last paragraph when its variance is not
`0`. Without `m₂ < m₁` nothing separates the two events and the left side of statement 5 is not
bounded by the variance.

## The field it works towards

The lower bound of the excess conditional variance that roots 2298, 2302 and 2314 ask for: the
first conjunct of `CoverSpanningCutSetLayer2AHyp` (root 626, the premise `h2A` of root 1594) and
the joint moment clause in the third premise of root 1594.

## The proofs

Statement 1: the pull-out of the library (root 661) at the weight of the tilt, twice. Statement 2:
statement 1 for `H ^ 2` and for `H`. Statement 4: statement 1 region by region; the products of
two different regions pass to the products of their conditional means. Statement 5:
`p * q * (x + y) ^ 2 ≤ (p + q) * (p * x ^ 2 + q * y ^ 2)`.
-/

open MeasureTheory ProbabilityTheory
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.RegionConditionalExpectation4D Aperanton.FineFibreGaussianShift4D
open Aperanton.SelfCalibratingTiltedBoxChessboardForConditionalExponentialMoments4D
open Aperanton.ExcessConditionalVarianceBoundsTheCentredConditionalMeanOfABox4D
open Aperanton.MomentClauseOfTheAnnulusMeanFromTheExcessConditionalVarianceOfOneBox4D
open Aperanton.TileInteriorsTranslatesAndTheSusceptibilityFormOfTheCalibratedChessboard4D
open Aperanton.SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D

namespace Aperanton.MeanOfTheExcessVarianceIsMinusTheVarianceOfTheConditionalMeans4D

noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-! ## Section 1. Conditional means under a tilt -/

/-- The tilted conditional mean reads only the links outside `P`. -/
theorem condTiltMean_congr_exterior (s : G → ℝ) (β : ℝ) (P : Link4D N → Prop) [DecidablePred P]
    (H : (Link4D N → G) → ℝ) (c : ℝ) (Φ : (Link4D N → G) → ℝ) {U V : Link4D N → G}
    (hUV : ∀ e, ¬ P e → U e = V e) :
    condTiltMean G s β P H c Φ U = condTiltMean G s β P H c Φ V := by
  unfold condTiltMean
  rw [regionCondExpect_congr_exterior G s β P (fun U ↦ Φ U * Real.exp (c * H U)) hUV,
    regionCondExpect_congr_exterior G s β P (fun U ↦ Real.exp (c * H U)) hUV]

/-- The tilted conditional mean of functions that read a set `Q`, which holds every plaquette that
    reads `P`, reads only the links of `Q` outside `P`. -/
theorem condTiltMean_congr_closure (s : G → ℝ) (β : ℝ) (P : Link4D N → Prop) [DecidablePred P]
    {Q : Link4D N → Prop} (hPQ : ∀ p : Plaquette4D N, plaqReads P p → plaqInside Q p)
    {H Φ : (Link4D N → G) → ℝ} (c : ℝ)
    (hH : ∀ U V : Link4D N → G, (∀ e, Q e → U e = V e) → H U = H V)
    (hΦ : ∀ U V : Link4D N → G, (∀ e, Q e → U e = V e) → Φ U = Φ V) {U V : Link4D N → G}
    (hUV : ∀ e, Q e → ¬ P e → U e = V e) :
    condTiltMean G s β P H c Φ U = condTiltMean G s β P H c Φ V := by
  unfold condTiltMean
  rw [regionCondExpect_congr_closure G s β P hPQ (Φ := fun U ↦ Φ U * Real.exp (c * H U))
      (fun U V h ↦ by rw [hH U V h, hΦ U V h]) hUV,
    regionCondExpect_congr_closure G s β P hPQ (Φ := fun U ↦ Real.exp (c * H U))
      (fun U V h ↦ by rw [hH U V h]) hUV]

theorem continuous_condTiltMean {s : G → ℝ} (hs : Continuous s) (β : ℝ) (P : Link4D N → Prop)
    [DecidablePred P] {H Φ : (Link4D N → G) → ℝ} (hH : Continuous H) (hΦ : Continuous Φ)
    (c : ℝ) : Continuous (condTiltMean G s β P H c Φ) :=
  ((continuous_regionCondExpect G hs β P (hΦ.mul (continuous_exp_mul hH c))).2).div
    (continuous_regionCondExpect G hs β P (continuous_exp_mul hH c)).2 fun W ↦
      (regionCondExpect_pos hs β P (continuous_exp_mul hH c) (fun _ ↦ Real.exp_pos _) W).ne'

theorem continuous_condTiltVar {s : G → ℝ} (hs : Continuous s) (β : ℝ) (P : Link4D N → Prop)
    [DecidablePred P] {H : (Link4D N → G) → ℝ} (hH : Continuous H) (c : ℝ) :
    Continuous (condTiltVar G s β P H c) :=
  (continuous_condTiltMean hs β P hH (hH.pow 2) c).sub
    ((continuous_condTiltMean hs β P hH hH c).pow 2)

/-- **THE PULL-OUT UNDER A TILT.** Let the tilt `r * S` be `c * H` plus a function that reads no
    link of `P`, and let `T` read no link of `P`: under Wilson's law tilted by `r * S` the mean of
    `T` times the conditional mean of `Φ` under the conditional law tilted by `c * H` is the mean
    of `T` times `Φ`. -/
theorem torusTiltMean_mul_condTiltMean {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (P : Link4D N → Prop) [DecidablePred P] {S S' H T Φ : (Link4D N → G) → ℝ}
    (hS' : Continuous S') (hH : Continuous H) (hT : Continuous T) (hΦ : Continuous Φ) {r c : ℝ}
    (hS : ∀ U, r * S U = S' U + c * H U)
    (hS'_ext : ∀ U V : Link4D N → G, (∀ e, ¬ P e → U e = V e) → S' U = S' V)
    (hT_ext : ∀ U V : Link4D N → G, (∀ e, ¬ P e → U e = V e) → T U = T V) :
    torusTiltMean G s β S r (fun U ↦ T U * condTiltMean G s β P H c Φ U) =
      torusTiltMean G s β S r (fun U ↦ T U * Φ U) := by
  have hw : Continuous fun U ↦ Real.exp (c * H U) := continuous_exp_mul hH c
  have hE : Continuous fun U ↦ Real.exp (S' U) := Real.continuous_exp.comp hS'
  have hC := fun U ↦ (regionCondExpect_pos hs β P hw (fun _ ↦ Real.exp_pos _) U).ne'
  have hm := continuous_condTiltMean hs β P hH hΦ c
  have h1 := ymExpect4D_mul_regionCondExpect_eq G hs β P
    (H := fun U ↦ T U * Real.exp (S' U)) (Φ := fun U ↦ Φ U * Real.exp (c * H U))
    (hT.mul hE) (hΦ.mul hw) fun U V hUV ↦ by rw [hT_ext U V hUV, hS'_ext U V hUV]
  have h2 := ymExpect4D_mul_regionCondExpect_eq G hs β P
    (H := fun U ↦ T U * condTiltMean G s β P H c Φ U * Real.exp (S' U))
    (Φ := fun U ↦ Real.exp (c * H U)) ((hT.mul hm).mul hE) hw fun U V hUV ↦ by
      rw [hT_ext U V hUV, hS'_ext U V hUV, condTiltMean_congr_exterior s β P H c Φ hUV]
  have key : ymExpect4D G s β N
        (fun U ↦ T U * condTiltMean G s β P H c Φ U * Real.exp (r * S U)) =
      ymExpect4D G s β N (fun U ↦ T U * Φ U * Real.exp (r * S U)) := by
    calc ymExpect4D G s β N (fun U ↦ T U * condTiltMean G s β P H c Φ U * Real.exp (r * S U))
        = ymExpect4D G s β N (fun U ↦ T U * condTiltMean G s β P H c Φ U * Real.exp (S' U) *
            Real.exp (c * H U)) := by
          refine congrArg (ymExpect4D G s β N) (funext fun U ↦ ?_)
          rw [hS U, Real.exp_add]
          ring
      _ = ymExpect4D G s β N (fun U ↦ T U * condTiltMean G s β P H c Φ U * Real.exp (S' U) *
            regionCondExpect G s β P (fun U ↦ Real.exp (c * H U)) U) := h2
      _ = ymExpect4D G s β N (fun U ↦ T U * Real.exp (S' U) *
            regionCondExpect G s β P (fun U ↦ Φ U * Real.exp (c * H U)) U) := by
          refine congrArg (ymExpect4D G s β N) (funext fun U ↦ ?_)
          have h := hC U
          rw [condTiltMean]
          field_simp
      _ = ymExpect4D G s β N
            (fun U ↦ T U * Real.exp (S' U) * (Φ U * Real.exp (c * H U))) := h1.symm
      _ = ymExpect4D G s β N (fun U ↦ T U * Φ U * Real.exp (r * S U)) := by
          refine congrArg (ymExpect4D G s β N) (funext fun U ↦ ?_)
          rw [hS U, Real.exp_add]
          ring
  unfold torusTiltMean
  rw [key]

theorem torusTiltMean_const {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {S : (Link4D N → G) → ℝ} (hS : Continuous S) (r c : ℝ) :
    torusTiltMean G s β S r (fun _ ↦ c) = c := by
  have h := ymExpect4D_pos_of_pos hs β (continuous_exp_mul hS r) fun _ ↦ Real.exp_pos _
  unfold torusTiltMean
  rw [ymExpect4D_const_mul G s β N, mul_div_assoc, div_self h.ne', mul_one]

theorem torusTiltMean_sub {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {S : (Link4D N → G) → ℝ} (hS : Continuous S) (r : ℝ) {Φ Ψ : (Link4D N → G) → ℝ}
    (hΦ : Continuous Φ) (hΨ : Continuous Ψ) :
    torusTiltMean G s β S r (fun U ↦ Φ U - Ψ U) =
      torusTiltMean G s β S r Φ - torusTiltMean G s β S r Ψ := by
  unfold torusTiltMean
  simp only [sub_mul]
  rw [ymExpect4D_sub G hs β N (F := fun U ↦ Φ U * Real.exp (r * S U))
    (F' := fun U ↦ Ψ U * Real.exp (r * S U)) (hΦ.mul (continuous_exp_mul hS r))
    (hΨ.mul (continuous_exp_mul hS r)), sub_div]

theorem torusTiltMean_mono {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {S : (Link4D N → G) → ℝ} (hS : Continuous S) (r : ℝ) {Φ Ψ : (Link4D N → G) → ℝ}
    (hΦ : Continuous Φ) (hΨ : Continuous Ψ) (hle : ∀ U, Φ U ≤ Ψ U) :
    torusTiltMean G s β S r Φ ≤ torusTiltMean G s β S r Ψ := by
  unfold torusTiltMean
  refine div_le_div_of_nonneg_right (ymExpect4D_mono G hs β N
    (hΦ.mul (continuous_exp_mul hS r)) (hΨ.mul (continuous_exp_mul hS r)) fun U ↦
      mul_le_mul_of_nonneg_right (hle U) (Real.exp_pos _).le) ?_
  exact (ymExpect4D_pos_of_pos hs β (continuous_exp_mul hS r) fun _ ↦ Real.exp_pos _).le

/-! ## Section 2. The mean of the excess variance of one region -/

/-- **THE MEAN OF THE EXCESS VARIANCE OF ONE REGION**, for every set `P` of links, every continuous
    `H` and every tilt `a`: under Wilson's law tilted by `a * H` the mean of the excess
    conditional variance is minus the variance of the tilted conditional mean of `H`. -/
theorem torusTiltMean_boxExcessVar {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (P : Link4D N → Prop) [DecidablePred P] {H : (Link4D N → G) → ℝ} (hH : Continuous H)
    (a : ℝ) :
    torusTiltMean G s β H a (boxExcessVar G s β P H a) =
      -torusTiltCov s β H a (condTiltMean G s β P H a H) (condTiltMean G s β P H a H) := by
  have hm := continuous_condTiltMean hs β P hH hH a
  have hm2 := continuous_condTiltMean hs β P hH (hH.pow 2) a
  have hpull : ∀ {Φ : (Link4D N → G) → ℝ}, Continuous Φ →
      torusTiltMean G s β H a (condTiltMean G s β P H a Φ) = torusTiltMean G s β H a Φ := by
    intro Φ hΦ
    have h := torusTiltMean_mul_condTiltMean hs β P (S := H) (S' := fun _ ↦ 0) (T := fun _ ↦ 1)
      continuous_const hH continuous_const hΦ (r := a) (c := a) (fun U ↦ by rw [zero_add])
      (fun _ _ _ ↦ rfl) fun _ _ _ ↦ rfl
    simp only [one_mul] at h
    exact h
  have h1 : torusTiltMean G s β H a (boxExcessVar G s β P H a) =
      torusTiltMean G s β H a (condTiltMean G s β P H a fun U ↦ H U ^ 2) -
        torusTiltMean G s β H a (fun W ↦ condTiltMean G s β P H a H W ^ 2) -
          torusTiltVar G s β H a := by
    have e : boxExcessVar G s β P H a = fun W ↦
        (condTiltMean G s β P H a (fun U ↦ H U ^ 2) W - condTiltMean G s β P H a H W ^ 2) -
          torusTiltVar G s β H a := rfl
    have e1 : torusTiltMean G s β H a (fun W ↦
        (condTiltMean G s β P H a (fun U ↦ H U ^ 2) W - condTiltMean G s β P H a H W ^ 2) -
          torusTiltVar G s β H a) =
        torusTiltMean G s β H a (fun W ↦ condTiltMean G s β P H a (fun U ↦ H U ^ 2) W -
          condTiltMean G s β P H a H W ^ 2) -
            torusTiltMean G s β H a fun _ ↦ torusTiltVar G s β H a :=
      torusTiltMean_sub hs β hH a (hm2.sub (hm.pow 2)) continuous_const
    have e2 : torusTiltMean G s β H a (fun W ↦ condTiltMean G s β P H a (fun U ↦ H U ^ 2) W -
          condTiltMean G s β P H a H W ^ 2) =
        torusTiltMean G s β H a (condTiltMean G s β P H a fun U ↦ H U ^ 2) -
          torusTiltMean G s β H a (fun W ↦ condTiltMean G s β P H a H W ^ 2) :=
      torusTiltMean_sub hs β hH a hm2 (hm.pow 2)
    rw [e, e1, e2, torusTiltMean_const hs β hH]
  have h2 : torusTiltMean G s β H a (condTiltMean G s β P H a fun U ↦ H U ^ 2) =
      torusTiltMean G s β H a (fun U ↦ H U ^ 2) := hpull (hH.pow 2)
  rw [h1, h2, torusTiltVar, torusTiltCov, hpull hH]
  simp only [sq]
  ring

/-- **THE LEAST SIZE OF THE CONSTANT.** If the excess conditional variance at the tilt `a` is at
    least `-C` at every configuration, then under Wilson's law tilted by `a * H` the variance of
    the tilted conditional mean of `H` is at most `C`. -/
theorem variance_condTiltMean_le {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (P : Link4D N → Prop) [DecidablePred P] {H : (Link4D N → G) → ℝ} (hH : Continuous H)
    {a C : ℝ} (hV : ∀ W, -C ≤ boxExcessVar G s β P H a W) :
    torusTiltCov s β H a (condTiltMean G s β P H a H) (condTiltMean G s β P H a H) ≤ C := by
  have h := torusTiltMean_mono hs β hH a (Φ := fun _ ↦ -C) continuous_const
    ((continuous_condTiltVar hs β P hH a).sub continuous_const) hV
  rw [torusTiltMean_const hs β hH] at h
  have h2 : torusTiltMean G s β H a (fun W ↦ condTiltVar G s β P H a W - torusTiltVar G s β H a) =
      -torusTiltCov s β H a (condTiltMean G s β P H a H) (condTiltMean G s β P H a H) :=
    torusTiltMean_boxExcessVar hs β P hH a
  linarith [h.trans h2.le]

theorem torusTiltMean_zero {s : G → ℝ} (hs : Continuous s) (β : ℝ) (S Φ : (Link4D N → G) → ℝ) :
    torusTiltMean G s β S 0 Φ = ymExpect4D G s β N Φ := by
  unfold torusTiltMean
  simp only [zero_mul, Real.exp_zero, mul_one]
  rw [ymExpect4D_const G hs β N, div_one]

theorem condTiltMean_zero {s : G → ℝ} (hs : Continuous s) (β : ℝ) (P : Link4D N → Prop)
    [DecidablePred P] (H Φ : (Link4D N → G) → ℝ) (W : Link4D N → G) :
    condTiltMean G s β P H 0 Φ W = regionCondExpect G s β P Φ W := by
  have := isProbabilityMeasure_condLaw hs β P W
  unfold condTiltMean
  simp only [zero_mul, Real.exp_zero, mul_one]
  rw [← integral_condLaw G s β P (fun _ ↦ (1 : ℝ)) W, integral_const, probReal_univ, one_smul,
    div_one]

/-- **THE SECOND MOMENT OF THE CENTRED CONDITIONAL MEAN** is minus the mean of the excess
    conditional variance at the tilt `0`, for every set `P` of links and every continuous
    `H`. -/
theorem ymExpect4D_sq_condMean_sub_mean {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (P : Link4D N → Prop) [DecidablePred P] {H : (Link4D N → G) → ℝ} (hH : Continuous H) :
    ymExpect4D G s β N
        (fun W ↦ (regionCondExpect G s β P H W - ymExpect4D G s β N H) ^ 2) =
      -ymExpect4D G s β N (boxExcessVar G s β P H 0) := by
  have hc : Continuous (regionCondExpect G s β P H) :=
    (continuous_regionCondExpect G hs β P hH).2
  have h := torusTiltMean_boxExcessVar hs β P hH 0
  have e : condTiltMean G s β P H 0 H = regionCondExpect G s β P H :=
    funext fun W ↦ condTiltMean_zero hs β P H H W
  have hpull := ymExpect4D_mul_regionCondExpect_eq G hs β P (H := fun _ ↦ (1 : ℝ)) (Φ := H)
    continuous_const hH fun _ _ _ ↦ rfl
  simp only [one_mul] at hpull
  rw [e, torusTiltCov, torusTiltMean_zero hs, torusTiltMean_zero hs, torusTiltMean_zero hs,
    ← hpull] at h
  set μ := ymExpect4D G s β N H
  have e2 : (fun W ↦ (regionCondExpect G s β P H W - μ) ^ 2) = fun W ↦
      (regionCondExpect G s β P H W * regionCondExpect G s β P H W -
        2 * μ * regionCondExpect G s β P H W) + μ ^ 2 := funext fun W ↦ by ring
  have e3 : ymExpect4D G s β N (fun W ↦
      (regionCondExpect G s β P H W * regionCondExpect G s β P H W -
        2 * μ * regionCondExpect G s β P H W) + μ ^ 2) =
      ymExpect4D G s β N (fun W ↦ regionCondExpect G s β P H W * regionCondExpect G s β P H W -
        2 * μ * regionCondExpect G s β P H W) + ymExpect4D G s β N fun _ ↦ μ ^ 2 :=
    ymExpect4D_add G hs β N ((hc.mul hc).sub (continuous_const.mul hc)) continuous_const
  have e4 : ymExpect4D G s β N (fun W ↦
      regionCondExpect G s β P H W * regionCondExpect G s β P H W -
        2 * μ * regionCondExpect G s β P H W) =
      ymExpect4D G s β N (fun W ↦ regionCondExpect G s β P H W * regionCondExpect G s β P H W) -
        ymExpect4D G s β N fun W ↦ 2 * μ * regionCondExpect G s β P H W :=
    ymExpect4D_sub G hs β N (hc.mul hc) (continuous_const.mul hc)
  have e5 : ymExpect4D G s β N (fun W ↦ 2 * μ * regionCondExpect G s β P H W) = 2 * μ * μ := by
    rw [ymExpect4D_const_mul G s β N, ← hpull]
  rw [e2, e3, e4, e5, ymExpect4D_const G hs β N, h]
  ring

/-! ## Section 3. The mean of the joint excess variance of several regions -/

section Joint

variable {J : Type*} [Fintype J]

/-- **THE MEAN OF THE JOINT EXCESS VARIANCE.** Every plaquette that reads the region `P i` lies in
    `Q i`, the function `H i` reads only `Q i`, and `Q j` holds no link of `P i` for `j ≠ i`: under
    Wilson's law tilted by `r` times the sum of the `a i * H i` the mean of the joint excess
    variance is minus the variance of the sum of the `a i` times the tilted conditional means. -/
theorem torusTiltMean_jointExcessVar {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (P : J → Link4D N → Prop) [∀ i, DecidablePred (P i)] (Q : J → Link4D N → Prop)
    (hPQ : ∀ i, ∀ p : Plaquette4D N, plaqReads (P i) p → plaqInside (Q i) p)
    (hdisj : ∀ i j, i ≠ j → ∀ e, Q j e → ¬ P i e)
    {H : J → (Link4D N → G) → ℝ} (hH : ∀ i, Continuous (H i))
    (hloc : ∀ i, ∀ U V : Link4D N → G, (∀ e, Q i e → U e = V e) → H i U = H i V)
    (a : J → ℝ) (r : ℝ) :
    torusTiltMean G s β (sourceSum H a) r (jointExcessVar G s β P H a r) =
      -torusTiltCov s β (sourceSum H a) r
        (sourceSum (fun i ↦ condTiltMean G s β (P i) (H i) (r * a i) (H i)) a)
        (sourceSum (fun i ↦ condTiltMean G s β (P i) (H i) (r * a i) (H i)) a) := by
  classical
  have hS : Continuous (sourceSum H a) := continuous_sourceSum hH a
  let A : ((Link4D N → G) → ℝ) → ℝ := torusTiltMean G s β (sourceSum H a) r
  let M : J → (Link4D N → G) → ℝ := fun i ↦ condTiltMean G s β (P i) (H i) (r * a i) (H i)
  have hM : ∀ i, Continuous (M i) := fun i ↦
    continuous_condTiltMean hs β (P i) (hH i) (hH i) (r * a i)
  have hpull : ∀ (i : J) {T Φ : (Link4D N → G) → ℝ}, Continuous T → Continuous Φ →
      (∀ U V : Link4D N → G, (∀ e, ¬ P i e → U e = V e) → T U = T V) →
      A (fun U ↦ T U * condTiltMean G s β (P i) (H i) (r * a i) Φ U) =
        A (fun U ↦ T U * Φ U) := by
    intro i T Φ hT hΦ hT_ext
    refine torusTiltMean_mul_condTiltMean hs β (P i)
      (S' := fun U ↦ r * ∑ j ∈ Finset.univ.erase i, a j * H j U)
      (continuous_const.mul (continuous_finsetSum _ fun j _ ↦ continuous_const.mul (hH j)))
      (hH i) hT hΦ (fun U ↦ ?_) (fun U V hUV ↦ ?_) hT_ext
    · rw [sourceSum, ← Finset.sum_erase_add Finset.univ (fun j ↦ a j * H j U)
        (Finset.mem_univ i)]
      ring
    · congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [hloc j U V fun e he ↦ hUV e (hdisj i j (Finset.ne_of_mem_erase hj).symm e he)]
  have hM_ext : ∀ i j, i ≠ j → ∀ U V : Link4D N → G, (∀ e, ¬ P i e → U e = V e) →
      M j U = M j V := fun i j hij U V hUV ↦
    condTiltMean_congr_closure s β (P j) (hPQ j) (r * a j) (hloc j) (hloc j)
      fun e he _ ↦ hUV e (hdisj i j hij e he)
  have hmean : ∀ i, A (M i) = A (H i) := fun i ↦ by
    have h := hpull i (T := fun _ ↦ 1) continuous_const (hH i) fun _ _ _ ↦ rfl
    simp only [one_mul] at h
    exact h
  have hprod : ∀ i j, i ≠ j → A (fun U ↦ H i U * H j U) = A (fun U ↦ M i U * M j U) := by
    intro i j hij
    have h1 := hpull j (hH i) (hH j) fun U V hUV ↦
      hloc i U V fun e he ↦ hUV e (hdisj j i hij.symm e he)
    have h2 := hpull i (hM j) (hH i) (hM_ext i j hij)
    rw [← h1]
    have e1 : (fun U ↦ H i U * condTiltMean G s β (P j) (H j) (r * a j) (H j) U) =
        fun U ↦ M j U * H i U := funext fun U ↦ mul_comm _ _
    have e2 : (fun U ↦ M i U * M j U) =
        fun U ↦ M j U * condTiltMean G s β (P i) (H i) (r * a i) (H i) U :=
      funext fun U ↦ mul_comm _ _
    rw [e1, e2, h2]
  have hvar : ∀ i, A (condTiltVar G s β (P i) (H i) (r * a i)) =
      A (fun U ↦ H i U * H i U) - A (fun U ↦ M i U * M i U) := fun i ↦ by
    have h := hpull i (T := fun _ ↦ 1) (Φ := fun U ↦ H i U ^ 2) continuous_const ((hH i).pow 2)
      fun _ _ _ ↦ rfl
    simp only [one_mul] at h
    have e : condTiltVar G s β (P i) (H i) (r * a i) = fun W ↦
        condTiltMean G s β (P i) (H i) (r * a i) (fun U ↦ H i U ^ 2) W - M i W * M i W :=
      funext fun W ↦ by rw [condTiltVar, sq]
    have e1 : A (fun W ↦
        condTiltMean G s β (P i) (H i) (r * a i) (fun U ↦ H i U ^ 2) W - M i W * M i W) =
        A (condTiltMean G s β (P i) (H i) (r * a i) fun U ↦ H i U ^ 2) -
          A (fun W ↦ M i W * M i W) :=
      torusTiltMean_sub hs β hS r
        (continuous_condTiltMean hs β (P i) (hH i) ((hH i).pow 2) (r * a i))
        ((hM i).mul (hM i))
    have e2 : A (condTiltMean G s β (P i) (H i) (r * a i) fun U ↦ H i U ^ 2) =
        A (fun U ↦ H i U ^ 2) := h
    rw [e, e1, e2]
    simp only [sq]
  have h1 : A (jointExcessVar G s β P H a r) =
      ∑ i, a i ^ 2 * (A (fun U ↦ H i U * H i U) - A (fun U ↦ M i U * M i U)) -
        torusTiltVar G s β (sourceSum H a) r := by
    have e : jointExcessVar G s β P H a r = fun W ↦
        (∑ i, a i ^ 2 * condTiltVar G s β (P i) (H i) (r * a i) W) -
          torusTiltVar G s β (sourceSum H a) r := rfl
    have hc : ∀ i, Continuous (condTiltVar G s β (P i) (H i) (r * a i)) := fun i ↦
      continuous_condTiltVar hs β (P i) (hH i) (r * a i)
    have e1 : A (fun W ↦ (∑ i, a i ^ 2 * condTiltVar G s β (P i) (H i) (r * a i) W) -
        torusTiltVar G s β (sourceSum H a) r) =
        A (fun W ↦ ∑ i, a i ^ 2 * condTiltVar G s β (P i) (H i) (r * a i) W) -
          A (fun _ ↦ torusTiltVar G s β (sourceSum H a) r) :=
      torusTiltMean_sub hs β hS r
        (continuous_finsetSum _ fun i _ ↦ continuous_const.mul (hc i)) continuous_const
    have e2 : A (fun W ↦ ∑ i, a i ^ 2 * condTiltVar G s β (P i) (H i) (r * a i) W) =
        ∑ i, A (fun W ↦ a i ^ 2 * condTiltVar G s β (P i) (H i) (r * a i) W) :=
      torusTiltMean_sum hs β hS r Finset.univ
        (fun i W ↦ a i ^ 2 * condTiltVar G s β (P i) (H i) (r * a i) W)
        fun i _ ↦ continuous_const.mul (hc i)
    have e3 : A (fun _ ↦ torusTiltVar G s β (sourceSum H a) r) =
        torusTiltVar G s β (sourceSum H a) r := torusTiltMean_const hs β hS r _
    rw [e, e1, e2, e3]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have e4 : A (fun W ↦ a i ^ 2 * condTiltVar G s β (P i) (H i) (r * a i) W) =
        a i ^ 2 * A (condTiltVar G s β (P i) (H i) (r * a i)) :=
      torusTiltMean_const_mul s β (sourceSum H a) r (a i ^ 2) _
    rw [e4, hvar i]
  have h2 : ∑ i, a i ^ 2 * (A (fun U ↦ H i U * H i U) - A (fun U ↦ M i U * M i U)) =
      ∑ i, ∑ j, a i * a j * (A (fun U ↦ H i U * H j U) - A (fun U ↦ M i U * M j U)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by
      rw [hprod i j hj.symm, sub_self, mul_zero]) fun h ↦ (h (Finset.mem_univ i)).elim, sq]
  change A (jointExcessVar G s β P H a r) = _
  rw [h1, h2, torusTiltVar_sourceSum hs β hH a r, torusTiltCov_sourceSum hs β hS r hM a,
    ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hi : torusTiltMean G s β (sourceSum H a) r (M i) =
      torusTiltMean G s β (sourceSum H a) r (H i) := hmean i
  have hj : torusTiltMean G s β (sourceSum H a) r (M j) =
      torusTiltMean G s β (sourceSum H a) r (H j) := hmean j
  rw [torusTiltCov, torusTiltCov, hi, hj]
  change a i * a j * (torusTiltMean G s β (sourceSum H a) r (fun U ↦ H i U * H j U) -
    torusTiltMean G s β (sourceSum H a) r (fun U ↦ M i U * M j U)) - _ = _
  ring

end Joint

/-! ## Section 4. A good event, and two phases -/

theorem torusTiltVar_nonneg {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {S : (Link4D N → G) → ℝ} (hS : Continuous S) (a : ℝ) : 0 ≤ torusTiltVar G s β S a := by
  have := isProbabilityMeasure_wilsonLaw (N := N) hs β
  rw [torusTiltVar_eq_iteratedDeriv hs β hS, ← variance_tilted_mul
    (mem_interior_integrableExpSet hS a)]
  exact variance_nonneg _ _

/-- **THE SECOND MOMENT FROM A GOOD EVENT.** If the excess conditional variance at the tilt `0` is
    at least `-C` on a measurable event `E`, `0 ≤ C`, the second moment of the conditional mean
    less the mean is at most `C` plus the variance of `H` times the weight of the complement of
    `E`. -/
theorem ymExpect4D_sq_condMean_sub_mean_le {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (P : Link4D N → Prop) [DecidablePred P] {H : (Link4D N → G) → ℝ} (hH : Continuous H)
    {E : Set (Link4D N → G)} (hE : MeasurableSet E) {C : ℝ} (hC : 0 ≤ C)
    (hV : ∀ W ∈ E, -C ≤ boxExcessVar G s β P H 0 W) :
    ymExpect4D G s β N
        (fun W ↦ (regionCondExpect G s β P H W - ymExpect4D G s β N H) ^ 2) ≤
      C + torusTiltVar G s β H 0 * ymExpect4D G s β N (Eᶜ.indicator fun _ ↦ (1 : ℝ)) := by
  have hν := isProbabilityMeasure_wilsonLaw (N := N) hs β
  have h0 := torusTiltVar_nonneg hs β hH 0
  have hc : Continuous (boxExcessVar G s β P H 0) :=
    (continuous_condTiltVar hs β P hH 0).sub continuous_const
  have hi1 : Integrable (fun W ↦ -boxExcessVar G s β P H 0 W) (wilsonLaw G s β N) :=
    hc.neg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi2 : Integrable (Eᶜ.indicator fun _ ↦ (1 : ℝ)) (wilsonLaw G s β N) :=
    (integrable_const (1 : ℝ)).indicator hE.compl
  rw [ymExpect4D_sq_condMean_sub_mean hs β P hH, ← integral_wilsonLaw, ← integral_wilsonLaw,
    ← integral_neg]
  calc ∫ W, -boxExcessVar G s β P H 0 W ∂(wilsonLaw G s β N)
      ≤ ∫ W, (C + torusTiltVar G s β H 0 * Eᶜ.indicator (fun _ ↦ (1 : ℝ)) W)
          ∂(wilsonLaw G s β N) := by
        refine integral_mono hi1 ((integrable_const C).add (hi2.const_mul _)) fun W ↦ ?_
        change -boxExcessVar G s β P H 0 W ≤
          C + torusTiltVar G s β H 0 * Eᶜ.indicator (fun _ ↦ (1 : ℝ)) W
        by_cases hW : W ∈ E
        · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hW), mul_zero, add_zero]
          linarith [hV W hW]
        · rw [Set.indicator_of_mem (Set.mem_compl hW), mul_one, boxExcessVar]
          linarith [condTiltVar_nonneg hs β P hH 0 W]
    _ = C + torusTiltVar G s β H 0 *
          ∫ W, Eᶜ.indicator (fun _ ↦ (1 : ℝ)) W ∂(wilsonLaw G s β N) := by
        rw [integral_add (integrable_const C) (hi2.const_mul _), integral_const_mul,
          integral_const, probReal_univ, one_smul]

theorem mul_mul_add_sq_le (p q x y : ℝ) :
    p * q * (x + y) ^ 2 ≤ (p + q) * (p * x ^ 2 + q * y ^ 2) := by
  nlinarith [sq_nonneg (p * x - q * y)]

/-- **TWO PHASES.** Let the conditional mean of `H` given the links outside `P` be at least `m₁` on
    an event `A` of the weight `p` and at most `m₂` on an event `B` of the weight `q`, with
    `m₂ < m₁`: then `p * q * (m₁ - m₂) ^ 2` is at most `p + q` times the second moment of the
    conditional mean less the mean. -/
theorem mul_sq_le_mul_sq_condMean_sub_mean {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (P : Link4D N → Prop) [DecidablePred P] {H : (Link4D N → G) → ℝ} (hH : Continuous H)
    {A B : Set (Link4D N → G)} (hA : MeasurableSet A) (hB : MeasurableSet B) {m₁ m₂ p q : ℝ}
    (hm : m₂ < m₁) (h1 : ∀ W ∈ A, m₁ ≤ regionCondExpect G s β P H W)
    (h2 : ∀ W ∈ B, regionCondExpect G s β P H W ≤ m₂)
    (hp : ymExpect4D G s β N (A.indicator fun _ ↦ (1 : ℝ)) = p)
    (hq : ymExpect4D G s β N (B.indicator fun _ ↦ (1 : ℝ)) = q) :
    p * q * (m₁ - m₂) ^ 2 ≤ (p + q) * ymExpect4D G s β N
      (fun W ↦ (regionCondExpect G s β P H W - ymExpect4D G s β N H) ^ 2) := by
  have hν := isProbabilityMeasure_wilsonLaw (N := N) hs β
  have hp0 : 0 ≤ p := hp ▸ ymExpect4D_nonneg G hs β N fun W ↦
    Set.indicator_nonneg (fun _ _ ↦ zero_le_one) W
  have hq0 : 0 ≤ q := hq ▸ ymExpect4D_nonneg G hs β N fun W ↦
    Set.indicator_nonneg (fun _ _ ↦ zero_le_one) W
  set μ := ymExpect4D G s β N H
  set M := regionCondExpect G s β P H
  have hM : Continuous M := (continuous_regionCondExpect G hs β P hH).2
  let x : ℝ := max (m₁ - μ) 0
  let y : ℝ := max (μ - m₂) 0
  have hx : m₁ - μ ≤ x := le_max_left _ _
  have hy : μ - m₂ ≤ y := le_max_left _ _
  have hiA : Integrable (A.indicator fun _ ↦ (1 : ℝ)) (wilsonLaw G s β N) :=
    (integrable_const (1 : ℝ)).indicator hA
  have hiB : Integrable (B.indicator fun _ ↦ (1 : ℝ)) (wilsonLaw G s β N) :=
    (integrable_const (1 : ℝ)).indicator hB
  have hpt : ∀ W, x ^ 2 * A.indicator (fun _ ↦ (1 : ℝ)) W +
      y ^ 2 * B.indicator (fun _ ↦ (1 : ℝ)) W ≤ (M W - μ) ^ 2 := by
    intro W
    by_cases ha : W ∈ A
    · have hb : W ∉ B := fun hb ↦ (not_le.mpr hm) ((h1 W ha).trans (h2 W hb))
      rw [Set.indicator_of_mem ha, Set.indicator_of_notMem hb, mul_one, mul_zero, add_zero,
        ← sq_abs (M W - μ)]
      exact pow_le_pow_left₀ (le_max_right _ _)
        (max_le ((sub_le_sub_right (h1 W ha) μ).trans (le_abs_self _)) (abs_nonneg _)) 2
    · by_cases hb : W ∈ B
      · rw [Set.indicator_of_notMem ha, Set.indicator_of_mem hb, mul_one, mul_zero, zero_add,
          ← sq_abs (M W - μ)]
        exact pow_le_pow_left₀ (le_max_right _ _)
          (max_le (by linarith [h2 W hb, neg_abs_le (M W - μ)]) (abs_nonneg _)) 2
      · rw [Set.indicator_of_notMem ha, Set.indicator_of_notMem hb, mul_zero, mul_zero, add_zero]
        exact sq_nonneg _
  have hle := integral_mono ((hiA.const_mul (x ^ 2)).add (hiB.const_mul (y ^ 2)))
    (((hM.sub continuous_const).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) hpt
  have e : ∫ W, (x ^ 2 * A.indicator (fun _ ↦ (1 : ℝ)) W +
      y ^ 2 * B.indicator (fun _ ↦ (1 : ℝ)) W) ∂(wilsonLaw G s β N) = x ^ 2 * p + y ^ 2 * q := by
    rw [integral_add (hiA.const_mul _) (hiB.const_mul _), integral_const_mul, integral_const_mul,
      integral_wilsonLaw, integral_wilsonLaw, hp, hq]
  have hle2 : x ^ 2 * p + y ^ 2 * q ≤ ymExpect4D G s β N (fun W ↦ (M W - μ) ^ 2) := by
    rw [← e, ← integral_wilsonLaw]
    exact hle
  calc p * q * (m₁ - m₂) ^ 2 ≤ p * q * (x + y) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_pos.mpr hm).le (by linarith) 2)
          (mul_nonneg hp0 hq0)
    _ ≤ (p + q) * (p * x ^ 2 + q * y ^ 2) := mul_mul_add_sq_le p q x y
    _ ≤ (p + q) * ymExpect4D G s β N (fun W ↦ (M W - μ) ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (add_nonneg hp0 hq0)

/-- **WHAT TWO PHASES FORCE ON THE CONSTANT.** Under the hypotheses of the two statements before,
    `p * q * (m₁ - m₂) ^ 2` is at most `p + q` times the sum of `C` and the variance of `H` times
    the weight of the complement of the event `E` on which the excess conditional variance is at
    least `-C`. -/
theorem mul_sq_le_of_neg_le_boxExcessVar {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (P : Link4D N → Prop) [DecidablePred P] {H : (Link4D N → G) → ℝ} (hH : Continuous H)
    {E A B : Set (Link4D N → G)} (hE : MeasurableSet E) (hA : MeasurableSet A)
    (hB : MeasurableSet B) {C : ℝ} (hC : 0 ≤ C)
    (hV : ∀ W ∈ E, -C ≤ boxExcessVar G s β P H 0 W) {m₁ m₂ p q : ℝ} (hm : m₂ < m₁)
    (h1 : ∀ W ∈ A, m₁ ≤ regionCondExpect G s β P H W)
    (h2 : ∀ W ∈ B, regionCondExpect G s β P H W ≤ m₂)
    (hp : ymExpect4D G s β N (A.indicator fun _ ↦ (1 : ℝ)) = p)
    (hq : ymExpect4D G s β N (B.indicator fun _ ↦ (1 : ℝ)) = q) :
    p * q * (m₁ - m₂) ^ 2 ≤ (p + q) *
      (C + torusTiltVar G s β H 0 * ymExpect4D G s β N (Eᶜ.indicator fun _ ↦ (1 : ℝ))) := by
  have hp0 : 0 ≤ p := hp ▸ ymExpect4D_nonneg G hs β N fun W ↦
    Set.indicator_nonneg (fun _ _ ↦ zero_le_one) W
  have hq0 : 0 ≤ q := hq ▸ ymExpect4D_nonneg G hs β N fun W ↦
    Set.indicator_nonneg (fun _ _ ↦ zero_le_one) W
  exact (mul_sq_le_mul_sq_condMean_sub_mean hs β P hH hA hB hm h1 h2 hp hq).trans
    (mul_le_mul_of_nonneg_left (ymExpect4D_sq_condMean_sub_mean_le hs β P hH hE hC hV)
      (add_nonneg hp0 hq0))

end

end Aperanton.MeanOfTheExcessVarianceIsMinusTheVarianceOfTheConditionalMeans4D
