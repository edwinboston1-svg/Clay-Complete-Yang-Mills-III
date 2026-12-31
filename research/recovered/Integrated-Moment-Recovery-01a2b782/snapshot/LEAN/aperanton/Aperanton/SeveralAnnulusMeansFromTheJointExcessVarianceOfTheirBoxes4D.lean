/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.MomentClauseOfTheAnnulusMeanFromTheExcessConditionalVarianceOfOneBox4D
import Aperanton.TileInteriorsTranslatesAndTheSusceptibilityFormOfTheCalibratedChessboard4D
import Aperanton.IdentityCoverLayer3BBridgeDischarge4D

/-!
# Several annulus means from the joint excess variance of their boxes

Namespace `Aperanton.SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file, without its probe and its forged claim for now. PROBE AND FORGED
CLAIM OWED: the probe (`#print axioms`) and the forged claim of this module were not run.

## What it binds

Wilson's law on the torus and its conditional laws given the links outside several separated
regions; the conditional logarithmic moment `condLogMoment` and the logarithmic moment
`boxLogMoment` (root 2295); the tilted variances `condTiltVar`, `torusTiltVar` (root 2298) and
the tilted covariance `torusTiltCov` (root 2309); the annulus mean `annulusCondCentred` and the
interior oscillation `coreOsc` (root 2302); the two-loop schedule and the raw fields `idcRawField`
of the channels (root 659).

## What it proves

1. `ymExpect4D_exp_sum_condLogMoment_sub`: THE JOINT CALIBRATION. For regions `P i` such that the
   function `H i` and the plaquettes that read `P i` stay off the other regions: the mean of the
   exponential of the sum of the conditional logarithmic moments of the `a i * H i`, less the
   logarithmic moment of their sum, is `1`.
2. `jointExcessVar`: the sum of `a i ^ 2` times the tilted conditional variances, less the
   variance of the sum of the `a i * H i` under Wilson's law tilted by `r` times that sum.
   `ymExpect4D_indicator_exp_sum_abs_condMean_le`: if on an event `E` it is at least `-C` for
   every choice of the signs of the sources `σ i` and all `0 ≤ r ≤ 1`, the exponential moment on
   `E` of the sum of the `σ i` times the sizes of the conditional means less the means is at most
   `2 ^ card J * exp (C / 2)`.
3. `torusTiltVar_sourceSum`, `jointExcessVar_eq_sum_sub_cov`, `neg_sum_le_jointExcessVar`: the
   joint excess variance is the sum of those of the boxes, less the covariances of different
   boxes under the tilted law; a bound `-C i` for each box and a bound `D i` for the sum of the
   sizes of its covariances with the others give `-∑ i, (C i + D i)`.
4. `ymExpect4D_indicator_exp_sum_annulusCondCentred_le`: SEVERAL ANNULUS MEANS. At sites at
   distances above `4 R`, from the bound `-C` of the joint excess variance on `E` at the radii
   `R, …, 2 R - 1` and the bound `D` of the exponential moment of the interior oscillations: the
   exponential moment on `E` of the sum of the sizes of the annulus means, each times at most half
   the number of the sites of its box times its source, is at most
   `2 ^ card J * exp (C / 2) / 2 + D / 2`.
5. `JointExcessVarianceHyp`, `jointMomentClause_of_jointExcessVariance`,
   `idc_jointMomentClause_of_jointExcessVariance`: THE JOINT MOMENT CLAUSE. Along the two-loop
   schedule, from the hypothesis `JointExcessVarianceHyp` (joint excess variance at least
   `-(n * C_v)`, moment of the oscillations at most `D ^ n`, on events whose complement weighs at
   most `C_lf * exp (-γ_lf R)`): the joint moment clause of the annulus means at `n` sites with
   the constant `max (2 * exp (C_v / 2)) D` and the exponent `1`, for the raw fields of all the
   channels.

## The row

Roots 640, 715 and 1634 give the joint moment clause of the annulus means from a bound of the
conditional exponential moment at the origin at every exterior, or at every exterior that a good
event allows. Root 2302 gives the moment of one annulus mean from the excess variance of one
box. Here `n` annulus means are taken at once, from a lower bound of one variance of all the
boxes on one event and one moment of the interior oscillations.

## The constants

For constant fields the joint excess variance and the oscillations are `0`, the moment is the
weight of `E`, and the bound of statement 2 reads `2 ^ card J`. The tilt of a box is
`boxTilt c p R = 32 * (c⁻¹ * R ^ p) / R ^ 4`: at `p = 4` it is `32 / c` at every radius. With
`C = n * C_v` the bound is a power `n` of one constant, with no factorial of `n`.

## The controls

Statement 3 fails without the covariances of different boxes: for one function `H` at two
indices with the source `1` and with empty regions the joint excess variance is `-4` times the
variance of `H` under the tilted law, and the sum of the two single terms is `-2` times it. In
statement 5 the event cannot be empty at large radii: the weight of its complement would be `1`,
above `C_lf * exp (-γ_lf R)`.

## The field it works towards

The joint moment clause of `FreeBaseTowerClassLayer3BAtScheduleLimitHyp` (root 937), the third
premise of root 1594.

## The proofs

Statement 1: the conditional exponential moments of separated regions are factors that leave the
mean one by one. Statement 2: Taylor's formula of the second order along the ray `r * a`, whose
second derivative is the joint excess variance, and the sum over the signs. Statement 4: the
convexity of the exponential over the radii and over the two parts of the annulus mean.
Statement 5: along the schedule sites at the physical distance `δ / 3` are at a distance above
`4 R`, and the sum over a box reads the ball of the radius `R + 2`.
-/

open Filter Set Topology MeasureTheory ProbabilityTheory
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.RegionConditionalExpectation4D Aperanton.FineFibreGaussianShift4D
open Aperanton.SecondOrderPartOfTheCentredStepThroughTheVarianceAlongTheTilt4D
open Aperanton.SelfCalibratingTiltedBoxChessboardForConditionalExponentialMoments4D
open Aperanton.ExcessConditionalVarianceBoundsTheCentredConditionalMeanOfABox4D
open Aperanton.MomentClauseOfTheAnnulusMeanFromTheExcessConditionalVarianceOfOneBox4D
open Aperanton.TileInteriorsTranslatesAndTheSusceptibilityFormOfTheCalibratedChessboard4D

namespace Aperanton.SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D

noncomputable section

/-! ## Section 1. Several regions calibrated by one logarithmic moment -/

section Definitions

variable {G : Type*} {N : Fin 4 → ℕ} {J : Type*} [Fintype J]

/-- The sum over `i` of `a i` times the function `H i`. -/
def sourceSum (H : J → (Link4D N → G) → ℝ) (a : J → ℝ) (U : Link4D N → G) : ℝ :=
  ∑ i, a i * H i U

variable (G) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [∀ μ, NeZero (N μ)]

/-- **THE JOINT EXCESS VARIANCE** of the functions `H i` with the regions `P i` and the sources
    `a i`: the sum of `a i ^ 2` times the variance of `H i` under the conditional law given the
    links outside `P i`, tilted by `r * a i` times `H i`, less the variance of the sum of the
    `a i * H i` under Wilson's law on the torus tilted by `r` times that sum. -/
def jointExcessVar (s : G → ℝ) (β : ℝ) (P : J → Link4D N → Prop) [∀ i, DecidablePred (P i)]
    (H : J → (Link4D N → G) → ℝ) (a : J → ℝ) (r : ℝ) (W : Link4D N → G) : ℝ :=
  ∑ i, a i ^ 2 * condTiltVar G s β (P i) (H i) (r * a i) W -
    torusTiltVar G s β (sourceSum H a) r

end Definitions

section Several

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {J : Type*} [Fintype J]

theorem continuous_sourceSum {G : Type*} [TopologicalSpace G] {N : Fin 4 → ℕ} {J : Type*}
    [Fintype J] {H : J → (Link4D N → G) → ℝ} (hH : ∀ i, Continuous (H i)) (a : J → ℝ) :
    Continuous (sourceSum H a) :=
  continuous_finsetSum _ fun i _ ↦ continuous_const.mul (hH i)

theorem ymExpect4D_sourceSum {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {H : J → (Link4D N → G) → ℝ} (hH : ∀ i, Continuous (H i)) (a : J → ℝ) :
    ymExpect4D G s β N (sourceSum H a) = ∑ i, a i * ymExpect4D G s β N (H i) := by
  have h := ymExpect4D_sum (N := N) hs β Finset.univ (fun i U ↦ a i * H i U)
    fun i _ ↦ continuous_const.mul (hH i)
  change ymExpect4D G s β N (fun U ↦ ∑ i, a i * H i U) = _
  rw [h]
  exact Finset.sum_congr rfl fun i _ ↦ ymExpect4D_const_mul G s β N (a i) (H i)

theorem continuous_condLogMoment {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (P : Link4D N → Prop) [DecidablePred P] {H : (Link4D N → G) → ℝ} (hH : Continuous H)
    (a : ℝ) : Continuous (condLogMoment G s β P H a) := by
  have h := (continuous_regionCondExpect G hs β P (continuous_exp_mul hH a)).2
  exact h.log fun W ↦ (regionCondExpect_pos hs β P (continuous_exp_mul hH a)
    (fun _ ↦ Real.exp_pos _) W).ne'

/-- **THE JOINT CALIBRATION.** Every plaquette that reads the region `P i` lies in `Q i`, the
    function `H i` reads only `Q i`, and `Q j` holds no link of `P i` for `j ≠ i`: the mean of the
    exponential of the sum of the conditional logarithmic moments of the `a i * H i`, less the
    logarithmic moment of their sum, is `1`. -/
theorem ymExpect4D_exp_sum_condLogMoment_sub {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (P : J → Link4D N → Prop) [∀ i, DecidablePred (P i)] (Q : J → Link4D N → Prop)
    (hPQ : ∀ i, ∀ p : Plaquette4D N, plaqReads (P i) p → plaqInside (Q i) p)
    (hdisj : ∀ i j, i ≠ j → ∀ e, Q j e → ¬ P i e)
    {H : J → (Link4D N → G) → ℝ} (hH : ∀ i, Continuous (H i))
    (hloc : ∀ i, ∀ U V : Link4D N → G, (∀ e, Q i e → U e = V e) → H i U = H i V)
    (a : J → ℝ) :
    ymExpect4D G s β N (fun U ↦ Real.exp (∑ i, condLogMoment G s β (P i) (H i) (a i) U -
      boxLogMoment G s β (sourceSum H a) 1)) = 1 := by
  have hS : Continuous (sourceSum H a) := continuous_sourceSum hH a
  have hpos : 0 < ymExpect4D G s β N (fun U ↦ Real.exp (1 * sourceSum H a U)) :=
    ymExpect4D_pos_of_pos hs β (continuous_exp_mul hS 1) fun _ ↦ Real.exp_pos _
  have h := ymExpect4D_mul_prod_regionCondExpect_eq hs β P Q
    (fun i U ↦ Real.exp (a i * H i U)) (fun i ↦ continuous_exp_mul (hH i) (a i)) Finset.univ
    (fun i _ ↦ hPQ i) (fun i _ j _ ↦ hdisj i j)
    (fun i _ U V hUV ↦ by rw [hloc i U V hUV]) (fun _ ↦ 1) continuous_const
    fun _ _ _ _ _ ↦ rfl
  simp only [one_mul] at h
  have e1 : (fun U : Link4D N → G ↦ ∏ i, Real.exp (a i * H i U)) =
      fun U ↦ Real.exp (1 * sourceSum H a U) :=
    funext fun U ↦ by rw [one_mul, sourceSum, Real.exp_sum]
  have e2 : (fun U : Link4D N → G ↦ Real.exp
      (∑ i, condLogMoment G s β (P i) (H i) (a i) U - boxLogMoment G s β (sourceSum H a) 1)) =
      fun U ↦ (ymExpect4D G s β N (fun U ↦ Real.exp (1 * sourceSum H a U)))⁻¹ *
        ∏ i, regionCondExpect G s β (P i) (fun V ↦ Real.exp (a i * H i V)) U :=
    funext fun U ↦ by
      rw [Real.exp_sub, Real.exp_sum, boxLogMoment, Real.exp_log hpos, div_eq_inv_mul]
      congr 1
      exact Finset.prod_congr rfl fun i _ ↦ exp_condLogMoment hs β (P i) (hH i) (a i) U
  rw [e2, ymExpect4D_const_mul G s β N, h, e1, inv_mul_cancel₀ hpos.ne']

/-- With the joint excess variance at least `-C` along the ray `r * a`, `0 ≤ r ≤ 1`: the sum of
    the `a i` times the conditional means less the means is at most the sum of the conditional
    logarithmic moments less the logarithmic moment of the sum, plus `C / 2`. -/
theorem sum_mul_condMean_sub_mean_le {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (P : J → Link4D N → Prop) [∀ i, DecidablePred (P i)] {H : J → (Link4D N → G) → ℝ}
    (hH : ∀ i, Continuous (H i)) (a : J → ℝ) {W : Link4D N → G} {C : ℝ}
    (hV : ∀ r ∈ Set.Icc (0 : ℝ) 1, -C ≤ jointExcessVar G s β P H a r W) :
    ∑ i, a i * (regionCondExpect G s β (P i) (H i) W - ymExpect4D G s β N (H i)) ≤
      ∑ i, condLogMoment G s β (P i) (H i) (a i) W - boxLogMoment G s β (sourceSum H a) 1 +
        C / 2 := by
  have h1 := fun i ↦ isProbabilityMeasure_condLaw hs β (P i) W
  have h2 := isProbabilityMeasure_wilsonLaw (N := N) hs β
  have hS : Continuous (sourceSum H a) := continuous_sourceSum hH a
  have hX : ∀ i, Continuous fun u : Subtype (P i) → G ↦ H i (patchLinks (P i) u W) := fun i ↦
    (hH i).comp (continuous_patchLinks_left (P i) W)
  have hK1 : ∀ i r, HasDerivAt
      (fun r ↦ cgf (fun u ↦ H i (patchLinks (P i) u W)) (condLaw G s β (P i) W) (r * a i))
      (deriv (cgf (fun u ↦ H i (patchLinks (P i) u W)) (condLaw G s β (P i) W)) (r * a i) *
        a i) r := fun i r ↦
    HasDerivAt.comp (h₂ := cgf (fun u ↦ H i (patchLinks (P i) u W)) (condLaw G s β (P i) W))
      (h := fun r ↦ r * a i) r (hasDerivAt_cgf (hX i) (r * a i)) (hasDerivAt_mul_const (a i))
  have hK2 : ∀ i r, HasDerivAt
      (fun r ↦ deriv (cgf (fun u ↦ H i (patchLinks (P i) u W)) (condLaw G s β (P i) W))
        (r * a i))
      (iteratedDeriv 2 (cgf (fun u ↦ H i (patchLinks (P i) u W)) (condLaw G s β (P i) W))
        (r * a i) * a i) r := fun i r ↦
    HasDerivAt.comp
      (h₂ := deriv (cgf (fun u ↦ H i (patchLinks (P i) u W)) (condLaw G s β (P i) W)))
      (h := fun r ↦ r * a i) r (hasDerivAt_deriv_cgf (hX i) (r * a i))
      (hasDerivAt_mul_const (a i))
  have hd1 : ∀ r, HasDerivAt (fun r ↦ cgf (sourceSum H a) (wilsonLaw G s β N) r -
      ∑ i, cgf (fun u ↦ H i (patchLinks (P i) u W)) (condLaw G s β (P i) W) (r * a i))
      (deriv (cgf (sourceSum H a) (wilsonLaw G s β N)) r -
        ∑ i, deriv (cgf (fun u ↦ H i (patchLinks (P i) u W)) (condLaw G s β (P i) W))
          (r * a i) * a i) r := fun r ↦
    (hasDerivAt_cgf hS r).sub (HasDerivAt.fun_sum fun i _ ↦ hK1 i r)
  have hd2 : ∀ r, HasDerivAt (fun r ↦ deriv (cgf (sourceSum H a) (wilsonLaw G s β N)) r -
      ∑ i, deriv (cgf (fun u ↦ H i (patchLinks (P i) u W)) (condLaw G s β (P i) W))
        (r * a i) * a i) (-jointExcessVar G s β P H a r W) r := by
    intro r
    refine ((hasDerivAt_deriv_cgf hS r).sub (HasDerivAt.fun_sum fun i _ ↦
      (hK2 i r).mul_const (a i))).congr_deriv ?_
    rw [jointExcessVar, torusTiltVar_eq_iteratedDeriv hs β hS, neg_sub]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [condTiltVar_eq_iteratedDeriv hs β (P i) (hH i)]
    ring
  have h := le_taylor_two_of_deriv2_le (v := C) hd1 hd2 1 fun r hr ↦ by
    rw [Set.uIcc_of_le zero_le_one] at hr
    linarith [hV r hr]
  have d1 : ∀ i, deriv (cgf (fun u ↦ H i (patchLinks (P i) u W)) (condLaw G s β (P i) W)) 0 =
      regionCondExpect G s β (P i) (H i) W := fun i ↦ by
    rw [deriv_cgf_zero (mem_interior_integrableExpSet (hX i) 0), probReal_univ, div_one,
      integral_condLaw]
  have d2 : deriv (cgf (sourceSum H a) (wilsonLaw G s β N)) 0 =
      ∑ i, a i * ymExpect4D G s β N (H i) := by
    rw [deriv_cgf_zero (mem_interior_integrableExpSet hS 0), probReal_univ, div_one,
      integral_wilsonLaw, ymExpect4D_sourceSum hs β hH a]
  have e : ∑ i, a i * (regionCondExpect G s β (P i) (H i) W - ymExpect4D G s β N (H i)) =
      ∑ i, regionCondExpect G s β (P i) (H i) W * a i -
        ∑ i, a i * ymExpect4D G s β N (H i) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  simp only [zero_mul, one_mul, mul_one, one_pow, cgf_zero, d1, d2, Finset.sum_const_zero,
    sub_zero, zero_add] at h
  rw [e, boxLogMoment_eq_cgf]
  simp only [condLogMoment_eq_cgf]
  linarith

/-- **THE CONTINUOUS MAJORANT FOR SEVERAL REGIONS.** Under the hypotheses of
    `ymExpect4D_exp_sum_condLogMoment_sub`, let the joint excess variance be at least `-C` on the
    event `E` for every choice of the signs of the sources `σ i` along the ray `0 ≤ r ≤ 1`: the
    exponential of the sum of the `σ i` times the sizes of the conditional means less the means
    is, on `E`, at most a continuous function whose mean is `2 ^ card J * exp (C / 2)`. -/
theorem exists_continuous_majorant_joint {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (P : J → Link4D N → Prop) [∀ i, DecidablePred (P i)] (Q : J → Link4D N → Prop)
    (hPQ : ∀ i, ∀ p : Plaquette4D N, plaqReads (P i) p → plaqInside (Q i) p)
    (hdisj : ∀ i j, i ≠ j → ∀ e, Q j e → ¬ P i e)
    {H : J → (Link4D N → G) → ℝ} (hH : ∀ i, Continuous (H i))
    (hloc : ∀ i, ∀ U V : Link4D N → G, (∀ e, Q i e → U e = V e) → H i U = H i V)
    (E : Set (Link4D N → G)) {σ : J → ℝ} (hσ : ∀ i, 0 ≤ σ i) {C : ℝ}
    (hV : ∀ W ∈ E, ∀ a : J → ℝ, (∀ i, |a i| = σ i) → ∀ r ∈ Set.Icc (0 : ℝ) 1,
      -C ≤ jointExcessVar G s β P H a r W) :
    ∃ g : (Link4D N → G) → ℝ, Continuous g ∧ (∀ W, 0 ≤ g W) ∧
      (∀ W ∈ E, Real.exp (∑ i, σ i *
        |regionCondExpect G s β (P i) (H i) W - ymExpect4D G s β N (H i)|) ≤ g W) ∧
      ymExpect4D G s β N g = 2 ^ Fintype.card J * Real.exp (C / 2) := by
  classical
  let sgn : Finset J → J → ℝ := fun A i ↦ if i ∈ A then σ i else -σ i
  have habs : ∀ A i, |sgn A i| = σ i := fun A i ↦ by
    change |if i ∈ A then σ i else -σ i| = σ i
    by_cases hi : i ∈ A
    · rw [ite_eq_left hi, abs_of_nonneg (hσ i)]
    · rw [ite_eq_right hi, abs_neg, abs_of_nonneg (hσ i)]
  let F : Finset J → (Link4D N → G) → ℝ := fun A W ↦
    Real.exp (∑ i, condLogMoment G s β (P i) (H i) (sgn A i) W -
      boxLogMoment G s β (sourceSum H (sgn A)) 1)
  have hF : ∀ A, Continuous (F A) := fun A ↦
    Real.continuous_exp.comp ((continuous_finsetSum _ fun i _ ↦
      continuous_condLogMoment hs β (P i) (hH i) (sgn A i)).sub continuous_const)
  have hF0 : ∀ A W, 0 ≤ F A W := fun A W ↦ (Real.exp_pos _).le
  have hF1 : ∀ A, ymExpect4D G s β N (F A) = 1 := fun A ↦
    ymExpect4D_exp_sum_condLogMoment_sub hs β P Q hPQ hdisj hH hloc (sgn A)
  refine ⟨fun W ↦ Real.exp (C / 2) * ∑ A : Finset J, F A W,
    continuous_const.mul (continuous_finsetSum _ fun A _ ↦ hF A),
    fun W ↦ mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun A _ ↦ hF0 A W),
    fun W hW ↦ ?_, ?_⟩
  · let M : J → ℝ := fun i ↦ regionCondExpect G s β (P i) (H i) W - ymExpect4D G s β N (H i)
    let A : Finset J := Finset.univ.filter fun i ↦ 0 ≤ M i
    have hA : ∀ i, σ i * |M i| = sgn A i * M i := fun i ↦ by
      change σ i * |M i| = (if i ∈ A then σ i else -σ i) * M i
      by_cases hi : 0 ≤ M i
      · have hm : i ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
        rw [ite_eq_left hm, abs_of_nonneg hi]
      · have hm : i ∉ A := fun h ↦ hi (Finset.mem_filter.mp h).2
        rw [ite_eq_right hm, abs_of_neg (not_le.mp hi), neg_mul, mul_neg]
    have h1 : ∑ i, sgn A i * M i ≤
        ∑ i, condLogMoment G s β (P i) (H i) (sgn A i) W -
          boxLogMoment G s β (sourceSum H (sgn A)) 1 + C / 2 :=
      sum_mul_condMean_sub_mean_le hs β P hH (sgn A) (hV W hW (sgn A) (habs A))
    change Real.exp (∑ i, σ i * |M i|) ≤ Real.exp (C / 2) * ∑ A : Finset J, F A W
    rw [Finset.sum_congr rfl fun i _ ↦ hA i]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Finset.single_le_sum
      (f := fun A ↦ F A W) (fun A _ ↦ hF0 A W) (Finset.mem_univ A)) (Real.exp_pos _).le)
    change Real.exp (∑ i, sgn A i * M i) ≤ Real.exp (C / 2) *
      Real.exp (∑ i, condLogMoment G s β (P i) (H i) (sgn A i) W -
        boxLogMoment G s β (sourceSum H (sgn A)) 1)
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  · rw [ymExpect4D_const_mul G s β N,
      ymExpect4D_sum (N := N) hs β Finset.univ F fun A _ ↦ hF A,
      Finset.sum_congr rfl fun A _ ↦ hF1 A, Finset.sum_const, Finset.card_univ,
      Fintype.card_finset, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat, mul_comm]

/-- **SEVERAL REGIONS.** Under the hypotheses of `exists_continuous_majorant_joint` the exponential
    moment on `E` of the sum of the `σ i` times the sizes of the conditional means less the means
    is at most `2 ^ card J * exp (C / 2)`. -/
theorem ymExpect4D_indicator_exp_sum_abs_condMean_le {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (P : J → Link4D N → Prop) [∀ i, DecidablePred (P i)] (Q : J → Link4D N → Prop)
    (hPQ : ∀ i, ∀ p : Plaquette4D N, plaqReads (P i) p → plaqInside (Q i) p)
    (hdisj : ∀ i j, i ≠ j → ∀ e, Q j e → ¬ P i e)
    {H : J → (Link4D N → G) → ℝ} (hH : ∀ i, Continuous (H i))
    (hloc : ∀ i, ∀ U V : Link4D N → G, (∀ e, Q i e → U e = V e) → H i U = H i V)
    (E : Set (Link4D N → G)) {σ : J → ℝ} (hσ : ∀ i, 0 ≤ σ i) {C : ℝ}
    (hV : ∀ W ∈ E, ∀ a : J → ℝ, (∀ i, |a i| = σ i) → ∀ r ∈ Set.Icc (0 : ℝ) 1,
      -C ≤ jointExcessVar G s β P H a r W) :
    ymExpect4D G s β N (E.indicator fun W ↦ Real.exp (∑ i, σ i *
      |regionCondExpect G s β (P i) (H i) W - ymExpect4D G s β N (H i)|)) ≤
        2 ^ Fintype.card J * Real.exp (C / 2) := by
  obtain ⟨g, hg, hg0, hle, hmean⟩ :=
    exists_continuous_majorant_joint hs β P Q hPQ hdisj hH hloc E hσ hV
  refine (ymExpect4D_le_of_le_continuous hs β
    (Set.indicator_nonneg fun _ _ ↦ (Real.exp_pos _).le) hg fun W ↦ ?_).trans hmean.le
  by_cases hW : W ∈ E
  · rw [Set.indicator_of_mem hW]
    exact hle W hW
  · rw [Set.indicator_of_notMem hW]
    exact hg0 W

theorem torusTiltMean_const_mul (s : G → ℝ) (β : ℝ) (S : (Link4D N → G) → ℝ) (r c : ℝ)
    (Φ : (Link4D N → G) → ℝ) :
    torusTiltMean G s β S r (fun U ↦ c * Φ U) = c * torusTiltMean G s β S r Φ := by
  unfold torusTiltMean
  simp only [mul_assoc]
  rw [ymExpect4D_const_mul G s β N, mul_div_assoc]

/-- The covariance of a sum of functions with itself is the double sum of the covariances. -/
theorem torusTiltCov_sourceSum {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {S : (Link4D N → G) → ℝ} (hS : Continuous S) (r : ℝ) {f : J → (Link4D N → G) → ℝ}
    (hf : ∀ i, Continuous (f i)) (a : J → ℝ) :
    torusTiltCov s β S r (sourceSum f a) (sourceSum f a) =
      ∑ i, ∑ j, a i * a j * torusTiltCov s β S r (f i) (f j) := by
  have h1 : torusTiltMean G s β S r (sourceSum f a) =
      ∑ i, a i * torusTiltMean G s β S r (f i) := by
    have h := torusTiltMean_sum hs β hS r Finset.univ (fun i U ↦ a i * f i U)
      fun i _ ↦ continuous_const.mul (hf i)
    rw [Finset.sum_congr rfl fun i _ ↦ torusTiltMean_const_mul s β S r (a i) (f i)] at h
    exact h
  have h2 : torusTiltMean G s β S r (fun U ↦ sourceSum f a U * sourceSum f a U) =
      ∑ i, ∑ j, a i * a j * torusTiltMean G s β S r (fun U ↦ f i U * f j U) := by
    have e : (fun U : Link4D N → G ↦ sourceSum f a U * sourceSum f a U) =
        fun U ↦ ∑ i, ∑ j, a i * a j * (f i U * f j U) := funext fun U ↦ by
      rw [sourceSum, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [e, torusTiltMean_sum hs β hS r Finset.univ
      (fun i U ↦ ∑ j, a i * a j * (f i U * f j U))
      fun i _ ↦ continuous_finsetSum _ fun j _ ↦ continuous_const.mul ((hf i).mul (hf j))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [torusTiltMean_sum hs β hS r Finset.univ (fun j U ↦ a i * a j * (f i U * f j U))
      fun j _ ↦ continuous_const.mul ((hf i).mul (hf j))]
    exact Finset.sum_congr rfl fun j _ ↦
      torusTiltMean_const_mul s β S r (a i * a j) fun U ↦ f i U * f j U
  rw [torusTiltCov, h1, h2, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [torusTiltCov]
  ring

/-- The variance of the sum of the sources is the double sum of the covariances. -/
theorem torusTiltVar_sourceSum {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {H : J → (Link4D N → G) → ℝ} (hH : ∀ i, Continuous (H i)) (a : J → ℝ) (r : ℝ) :
    torusTiltVar G s β (sourceSum H a) r =
      ∑ i, ∑ j, a i * a j * torusTiltCov s β (sourceSum H a) r (H i) (H j) := by
  rw [← torusTiltCov_sourceSum hs β (continuous_sourceSum hH a) r hH a]
  simp only [torusTiltVar, torusTiltCov, sq]

/-- **THE JOINT EXCESS VARIANCE, SPLIT.** It is the sum over the boxes of `a i ^ 2` times the
    conditional variance of `H i` less its variance under Wilson's law tilted by all the sources,
    less the covariances under that law of the functions of different boxes. -/
theorem jointExcessVar_eq_sum_sub_cov [DecidableEq J] {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (P : J → Link4D N → Prop) [∀ i, DecidablePred (P i)] {H : J → (Link4D N → G) → ℝ}
    (hH : ∀ i, Continuous (H i)) (a : J → ℝ) (r : ℝ) (W : Link4D N → G) :
    jointExcessVar G s β P H a r W =
      ∑ i, (a i ^ 2 * (condTiltVar G s β (P i) (H i) (r * a i) W -
          torusTiltCov s β (sourceSum H a) r (H i) (H i)) -
        ∑ j ∈ Finset.univ.erase i,
          a i * a j * torusTiltCov s β (sourceSum H a) r (H i) (H j)) := by
  rw [jointExcessVar, torusTiltVar_sourceSum hs β hH, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h : a i * a i * torusTiltCov s β (sourceSum H a) r (H i) (H i) +
      ∑ j ∈ Finset.univ.erase i, a i * a j * torusTiltCov s β (sourceSum H a) r (H i) (H j) =
        ∑ j, a i * a j * torusTiltCov s β (sourceSum H a) r (H i) (H j) :=
    Finset.add_sum_erase Finset.univ
      (fun j ↦ a i * a j * torusTiltCov s β (sourceSum H a) r (H i) (H j)) (Finset.mem_univ i)
  rw [← h]
  ring

/-- **THE JOINT EXCESS VARIANCE FROM EACH BOX AND THE COVARIANCES OF DIFFERENT BOXES.** If for each
    box `a i ^ 2` times the excess of its conditional variance is at least `-C i`, and the sum of
    the sizes of its covariances with the other boxes, times the sources, is at most `D i`, the
    joint excess variance is at least minus the sum of the `C i + D i`. -/
theorem neg_sum_le_jointExcessVar [DecidableEq J] {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (P : J → Link4D N → Prop) [∀ i, DecidablePred (P i)] {H : J → (Link4D N → G) → ℝ}
    (hH : ∀ i, Continuous (H i)) (a : J → ℝ) (r : ℝ) (W : Link4D N → G) {C D : J → ℝ}
    (h1 : ∀ i, -C i ≤ a i ^ 2 * (condTiltVar G s β (P i) (H i) (r * a i) W -
      torusTiltCov s β (sourceSum H a) r (H i) (H i)))
    (h2 : ∀ i, ∑ j ∈ Finset.univ.erase i,
      |a i * a j * torusTiltCov s β (sourceSum H a) r (H i) (H j)| ≤ D i) :
    -∑ i, (C i + D i) ≤ jointExcessVar G s β P H a r W := by
  rw [jointExcessVar_eq_sum_sub_cov hs β P hH a r W, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h3 := (le_abs_self _).trans ((Finset.abs_sum_le_sum_abs
    (fun j ↦ a i * a j * torusTiltCov s β (sourceSum H a) r (H i) (H j))
    (Finset.univ.erase i)).trans (h2 i))
  linarith [h1 i]

end Several

/-! ## Section 2. The annulus means at several sites -/

section Balls

variable {M : ℕ} [NeZero M]

/-- Every plaquette that reads a ball lies in the ball whose radius is larger by `2`. -/
theorem plaqInside_ball_of_reads {r : ℕ} {z : Site4D (cube4 M)} (p : Plaquette4D (cube4 M))
    (hp : plaqReads (ballLinkPred M r z) p) : plaqInside (ballLinkPred M (r + 2) z) p := by
  have h1 := torusInfDist_shiftSite4D_le_one p.1 p.2.1.1
  have h2 := torusInfDist_shiftSite4D_le_one p.1 p.2.1.2
  have s1 := torusInfDist_symm M p.1 (shiftSite4D p.1 p.2.1.1)
  have s2 := torusInfDist_symm M p.1 (shiftSite4D p.1 p.2.1.2)
  have t1 := torusInfDist_triangle z p.1 (shiftSite4D p.1 p.2.1.1)
  have t2 := torusInfDist_triangle z p.1 (shiftSite4D p.1 p.2.1.2)
  have t3 := torusInfDist_triangle z (shiftSite4D p.1 p.2.1.1) p.1
  have t4 := torusInfDist_triangle z (shiftSite4D p.1 p.2.1.2) p.1
  unfold plaqReads ballLinkPred at hp
  unfold plaqInside ballLinkPred
  dsimp only at hp ⊢
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- The box of the sites `k + z` with the coordinates of `k` among `0, …, R / 2`. -/
def coreBoxAt (M R : ℕ) (z : Site4D (cube4 M)) : Finset (Site4D (cube4 M)) :=
  (coreBox M R).map (addRightEmbedding z)

omit [NeZero M] in
theorem torusInfDist_le_of_mem_coreBoxAt {R : ℕ} {z y : Site4D (cube4 M)}
    (hy : y ∈ coreBoxAt M R z) : torusInfDist M z y ≤ R / 2 := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hx
  have h := torusInfDist_add_right M 0 (fun μ ↦ ((k μ : ℕ) : ZMod (cube4 M μ))) z
  rw [zero_add] at h
  refine h.le.trans ?_
  unfold torusInfDist
  refine Finset.sup_le fun μ _ ↦ ?_
  unfold torusCoordDist
  refine (min_le_right _ _).trans ?_
  change (((k μ : ℕ) : ZMod M) - 0).val ≤ R / 2
  rw [sub_zero, ZMod.val_natCast]
  exact (Nat.mod_le _ _).trans (Nat.lt_succ_iff.mp (k μ).2)

/-- The sum over the box at `z` of a field that reads the links within the distance `m` of its
    site reads the ball of the radius `R + 2` about `z`, if `m + R / 2 ≤ R + 2`. -/
theorem coreSum_coreBoxAt_congr {G : Type*} {R m : ℕ} (hm : m + R / 2 ≤ R + 2)
    {z : Site4D (cube4 M)} {ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ}
    (hψ_loc : ∀ (x : Site4D (cube4 M)) (U V : Link4D (cube4 M) → G),
      (∀ e : Link4D (cube4 M), SiteNear4D (cube4 M) m x e.1 → U e = V e) → ψ x U = ψ x V)
    {U V : Link4D (cube4 M) → G} (hUV : ∀ e, ballLinkPred M (R + 2) z e → U e = V e) :
    coreSum ψ (coreBoxAt M R z) U = coreSum ψ (coreBoxAt M R z) V := by
  unfold coreSum
  refine Finset.sum_congr rfl fun y hy ↦ hψ_loc y U V fun e he ↦ hUV e ?_
  have h1 := torusInfDist_le_of_mem_coreBoxAt hy
  have h2 := siteNear4D_imp_torusInfDist_le he
  have h3 := torusInfDist_triangle z y e.1
  unfold ballLinkPred
  omega

end Balls

section Annulus

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {M : ℕ} [NeZero M] {J : Type*} [Fintype J]

theorem continuous_coreOsc {s : G → ℝ} (hs : Continuous s) (β : ℝ) (R : ℕ)
    {ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ} (hψ : ∀ x, Continuous (ψ x))
    (Y : Finset (Site4D (cube4 M))) (z : Site4D (cube4 M)) :
    Continuous (coreOsc s β R ψ Y z) := by
  have hc : ∀ (r : ℕ) (y : Site4D (cube4 M)), Continuous (ballCondExpect G s β M r z (ψ y)) :=
    fun r y ↦ (continuous_regionCondExpect G hs β (ballLinkPred M r z) (hψ y)).2
  exact continuous_const.mul (continuous_finsetSum _ fun j _ ↦ continuous_finsetSum _
    fun y _ ↦ (hc (R + j.1) z).sub (hc (R + j.1) y))

/-- With `2 * lam ≤ σ * card Y`: `lam` times the size of the annulus mean is at most half the mean
    over the radii of `σ` times the sizes of the conditional means of the sum over `Y` less its
    mean, plus half of `σ` times the size of the interior oscillation. -/
theorem mul_abs_annulusCondCentred_le {s : G → ℝ} (hs : Continuous s) (β : ℝ) {R : ℕ}
    {ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ} (hψ : ∀ x, Continuous (ψ x))
    (hcov : ∀ (x v : Site4D (cube4 M)) (U : Link4D (cube4 M) → G),
      ψ (x + v) (shiftConfig v U) = ψ x U)
    (Y : Finset (Site4D (cube4 M))) (z : Site4D (cube4 M)) {lam σ : ℝ} (hσ0 : 0 ≤ σ)
    (hσ : 2 * lam ≤ σ * Y.card) (W : Link4D (cube4 M) → G) :
    lam * |annulusCondCentred G s β M R ψ z W| ≤
      1 / 2 * (1 / (R : ℝ) * ∑ j : Fin R, σ *
        |regionCondExpect G s β (ballLinkPred M (R + j.1) z) (coreSum ψ Y) W -
          ymExpect4D G s β (cube4 M) (coreSum ψ Y)|) +
        1 / 2 * (σ * |coreOsc s β R ψ Y z W|) := by
  have hR1 : (0 : ℝ) ≤ 1 / R := one_div_nonneg.mpr (Nat.cast_nonneg R)
  have hid := card_mul_annulusCondCentred hs β R hψ hcov Y z W
  set A := annulusCondCentred G s β M R ψ z W
  set o := coreOsc s β R ψ Y z W
  set x : Fin R → ℝ := fun j ↦
    regionCondExpect G s β (ballLinkPred M (R + j.1) z) (coreSum ψ Y) W -
      ymExpect4D G s β (cube4 M) (coreSum ψ Y)
  have h2 : (Y.card : ℝ) * |A| ≤ 1 / (R : ℝ) * ∑ j : Fin R, |x j| + |o| := by
    have h : |(Y.card : ℝ) * A| = (Y.card : ℝ) * |A| := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    rw [← h, hid]
    refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
    rw [abs_mul, abs_of_nonneg hR1]
    exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hR1
  have h3 := mul_le_mul_of_nonneg_right hσ (abs_nonneg A)
  have h4 := mul_le_mul_of_nonneg_left h2 hσ0
  rw [← Finset.mul_sum]
  linarith

/-- **THE EXPONENTIAL MOMENT OF SEVERAL ANNULUS MEANS.** At sites `z i` at distances above `4 R`,
    with fields `ψ i` and sets `Y i` of sites whose sums read the ball of the radius `R + 2` about
    `z i`, let `2 * lam i ≤ σ i * card (Y i)`. If on the event `E`, at each of the radii
    `R, …, 2 R - 1`, the joint excess variance of the sums over the `Y i` is at least `-C` for
    every choice of the signs of the sources `σ i` along the ray `0 ≤ r ≤ 1`, and the exponential
    moment on `E` of the sum of the `σ i` times the sizes of the interior oscillations is at most
    `D`, then the exponential moment on `E` of the sum of the `lam i` times the sizes of the
    annulus means is at most `2 ^ card J * exp (C / 2) / 2 + D / 2`. -/
theorem ymExpect4D_indicator_exp_sum_annulusCondCentred_le {s : G → ℝ} (hs : Continuous s)
    (β : ℝ) {R : ℕ} (hR : 1 ≤ R) (z : J → Site4D (cube4 M))
    (hsep : ∀ i j, i ≠ j → 4 * R < torusInfDist M (z i) (z j))
    {ψ : J → Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ} (hψ : ∀ i x, Continuous (ψ i x))
    (hcov : ∀ i (x v : Site4D (cube4 M)) (U : Link4D (cube4 M) → G),
      ψ i (x + v) (shiftConfig v U) = ψ i x U)
    (Y : J → Finset (Site4D (cube4 M)))
    (hloc : ∀ i (U V : Link4D (cube4 M) → G),
      (∀ e, ballLinkPred M (R + 2) (z i) e → U e = V e) →
      coreSum (ψ i) (Y i) U = coreSum (ψ i) (Y i) V)
    {E : Set (Link4D (cube4 M) → G)} (hE : MeasurableSet E) {lam σ : J → ℝ}
    (hσ0 : ∀ i, 0 ≤ σ i) (hσ : ∀ i, 2 * lam i ≤ σ i * (Y i).card) {C D : ℝ}
    (hV : ∀ W ∈ E, ∀ j < R, ∀ a : J → ℝ, (∀ i, |a i| = σ i) → ∀ r ∈ Set.Icc (0 : ℝ) 1,
      -C ≤ jointExcessVar G s β (fun i ↦ ballLinkPred M (R + j) (z i))
        (fun i ↦ coreSum (ψ i) (Y i)) a r W)
    (hosc : ymExpect4D G s β (cube4 M) (E.indicator fun W ↦
      Real.exp (∑ i, σ i * |coreOsc s β R (ψ i) (Y i) (z i) W|)) ≤ D) :
    ymExpect4D G s β (cube4 M) (E.indicator fun W ↦
      Real.exp (∑ i, lam i * |annulusCondCentred G s β M R (ψ i) (z i) W|)) ≤
        2 ^ Fintype.card J * Real.exp (C / 2) / 2 + D / 2 := by
  have hcore : ∀ i, Continuous (coreSum (ψ i) (Y i)) := fun i ↦
    continuous_finsetSum _ fun y _ ↦ hψ i y
  have hd : ∀ (j : Fin R) (i i' : J), i ≠ i' → ∀ e : Link4D (cube4 M),
      ballLinkPred M (R + j.1 + 2) (z i') e → ¬ ballLinkPred M (R + j.1) (z i) e := by
    intro j i i' hne e he he'
    have h1 := hsep i i' hne
    have h2 := torusInfDist_triangle (z i) e.1 (z i')
    have h3 := torusInfDist_symm M e.1 (z i')
    have h4 := j.2
    unfold ballLinkPred at he he'
    omega
  have hbox := fun j : Fin R ↦ exists_continuous_majorant_joint hs β
    (fun i ↦ ballLinkPred M (R + j.1) (z i)) (fun i ↦ ballLinkPred M (R + j.1 + 2) (z i))
    (fun i p hp ↦ plaqInside_ball_of_reads p hp) (hd j)
    (H := fun i ↦ coreSum (ψ i) (Y i)) hcore
    (fun i U V hUV ↦ hloc i U V fun e he ↦ hUV e (by
      unfold ballLinkPred at he ⊢
      omega)) E hσ0 (fun W hW ↦ hV W hW j.1 j.2)
  choose g hg hg0 hgle hgmean using hbox
  have hR' : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  have hR1 : (0 : ℝ) ≤ 1 / R := (one_div_pos.mpr hR').le
  have hpt : ∀ W ∈ E,
      Real.exp (∑ i, lam i * |annulusCondCentred G s β M R (ψ i) (z i) W|) ≤
        1 / 2 * (1 / (R : ℝ) * ∑ j : Fin R, g j W) +
          1 / 2 * Real.exp (∑ i, σ i * |coreOsc s β R (ψ i) (Y i) (z i) W|) := by
    intro W hW
    let x : J → Fin R → ℝ := fun i j ↦
      regionCondExpect G s β (ballLinkPred M (R + j.1) (z i)) (coreSum (ψ i) (Y i)) W -
        ymExpect4D G s β (cube4 M) (coreSum (ψ i) (Y i))
    let o : J → ℝ := fun i ↦ coreOsc s β R (ψ i) (Y i) (z i) W
    have h0 : ∑ i, lam i * |annulusCondCentred G s β M R (ψ i) (z i) W| ≤
        ∑ i, (1 / 2 * (1 / (R : ℝ) * ∑ j : Fin R, σ i * |x i j|) + 1 / 2 * (σ i * |o i|)) :=
      Finset.sum_le_sum fun i _ ↦
        mul_abs_annulusCondCentred_le hs β (hψ i) (hcov i) (Y i) (z i) (hσ0 i) (hσ i) W
    have h1 : ∑ i, lam i * |annulusCondCentred G s β M R (ψ i) (z i) W| ≤
        1 / 2 * (1 / (R : ℝ) * ∑ j : Fin R, ∑ i, σ i * |x i j|) +
          1 / 2 * ∑ i, σ i * |o i| := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
        Finset.sum_comm] at h0
      exact h0
    have h5 : Real.exp (1 / (R : ℝ) * ∑ j : Fin R, ∑ i, σ i * |x i j|) ≤
        1 / (R : ℝ) * ∑ j : Fin R, Real.exp (∑ i, σ i * |x i j|) := by
      have h := convexOn_exp.map_sum_le (t := Finset.univ) (w := fun _ : Fin R ↦ 1 / (R : ℝ))
        (p := fun j ↦ ∑ i, σ i * |x i j|) (fun _ _ ↦ hR1)
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_one_div_cancel hR'.ne']) fun _ _ ↦ Set.mem_univ _
      simp only [smul_eq_mul] at h
      rw [Finset.mul_sum, Finset.mul_sum]
      exact h
    have h6 := convexOn_exp.2 (Set.mem_univ (1 / (R : ℝ) * ∑ j : Fin R, ∑ i, σ i * |x i j|))
      (Set.mem_univ (∑ i, σ i * |o i|)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at h6
    have h7 : 1 / (R : ℝ) * ∑ j : Fin R, Real.exp (∑ i, σ i * |x i j|) ≤
        1 / (R : ℝ) * ∑ j : Fin R, g j W :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hgle j W hW) hR1
    linarith [Real.exp_le_exp.mpr h1]
  have hν := isProbabilityMeasure_wilsonLaw (N := cube4 M) hs β
  have hint : ∀ j, Integrable (g j) (wilsonLaw G s β (cube4 M)) := fun j ↦
    (hg j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hintS : Integrable (fun W ↦ ∑ j : Fin R, g j W) (wilsonLaw G s β (cube4 M)) :=
    integrable_finsetSum _ fun j _ ↦ hint j
  have hoscc : Continuous fun W : Link4D (cube4 M) → G ↦
      Real.exp (∑ i, σ i * |coreOsc s β R (ψ i) (Y i) (z i) W|) :=
    Real.continuous_exp.comp (continuous_finsetSum _ fun i _ ↦ continuous_const.mul
      (continuous_coreOsc hs β R (hψ i) (Y i) (z i)).abs)
  have hintO : Integrable (E.indicator fun W ↦
      Real.exp (∑ i, σ i * |coreOsc s β R (ψ i) (Y i) (z i) W|))
      (wilsonLaw G s β (cube4 M)) :=
    (hoscc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).indicator hE
  rw [← integral_wilsonLaw] at hosc ⊢
  calc ∫ W, E.indicator (fun W ↦
          Real.exp (∑ i, lam i * |annulusCondCentred G s β M R (ψ i) (z i) W|)) W
          ∂(wilsonLaw G s β (cube4 M))
      ≤ ∫ W, (1 / 2 * (1 / (R : ℝ) * ∑ j : Fin R, g j W) + 1 / 2 *
          E.indicator (fun W ↦
            Real.exp (∑ i, σ i * |coreOsc s β R (ψ i) (Y i) (z i) W|)) W)
          ∂(wilsonLaw G s β (cube4 M)) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun W ↦
          Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) W)
          (((hintS.const_mul _).const_mul _).add (hintO.const_mul _))
          (Eventually.of_forall fun W ↦ ?_)
        by_cases hW : W ∈ E
        · simp only [Set.indicator_of_mem hW]
          exact hpt W hW
        · simp only [Set.indicator_of_notMem hW, mul_zero, add_zero]
          exact mul_nonneg (by norm_num)
            (mul_nonneg hR1 (Finset.sum_nonneg fun j _ ↦ hg0 j W))
    _ = 1 / 2 * (1 / (R : ℝ) * ∑ j : Fin R, ∫ W, g j W ∂(wilsonLaw G s β (cube4 M))) +
          1 / 2 * ∫ W, E.indicator (fun W ↦
            Real.exp (∑ i, σ i * |coreOsc s β R (ψ i) (Y i) (z i) W|)) W
            ∂(wilsonLaw G s β (cube4 M)) := by
        rw [integral_add ((hintS.const_mul _).const_mul _) (hintO.const_mul _),
          integral_const_mul, integral_const_mul, integral_const_mul,
          integral_finsetSum _ fun j _ ↦ hint j]
    _ ≤ 2 ^ Fintype.card J * Real.exp (C / 2) / 2 + D / 2 := by
        have h : ∀ j, ∫ W, g j W ∂(wilsonLaw G s β (cube4 M)) =
            2 ^ Fintype.card J * Real.exp (C / 2) := fun j ↦ by rw [integral_wilsonLaw, hgmean]
        have h' : 1 / (R : ℝ) * (R * (2 ^ Fintype.card J * Real.exp (C / 2))) =
            2 ^ Fintype.card J * Real.exp (C / 2) := by
          rw [← mul_assoc, one_div_mul_cancel hR'.ne', one_mul]
        rw [Finset.sum_congr rfl fun j _ ↦ h j, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, h']
        linarith

end Annulus

/-! ## Section 3. The joint moment clause along the two-loop schedule -/

section Schedule

/-- The strength of the tilt of the box of one annulus mean: `32 * (c⁻¹ * R ^ p) / R ^ 4`. -/
def boxTilt (c : ℝ) (p R : ℕ) : ℝ := 32 * (c⁻¹ * (R : ℝ) ^ p) / (R : ℝ) ^ 4

theorem boxTilt_nonneg {c : ℝ} (hc : 0 < c) (p R : ℕ) : 0 ≤ boxTilt c p R := by
  have := inv_pos.mpr hc
  unfold boxTilt
  positivity

theorem two_mul_le_boxTilt_mul_card {c : ℝ} (hc : 0 < c) (p : ℕ) {M R : ℕ} (hR : 1 ≤ R)
    (hRM : R / 2 < M) (z : Site4D (cube4 M)) :
    2 * (c⁻¹ * (R : ℝ) ^ p) ≤ boxTilt c p R * ((coreBoxAt M R z).card : ℝ) := by
  have hR4 : (0 : ℝ) < (R : ℝ) ^ 4 := pow_pos (Nat.cast_pos.mpr hR) 4
  have hl : 0 ≤ 2 * (c⁻¹ * (R : ℝ) ^ p) := by
    have := inv_pos.mpr hc
    positivity
  have h := mul_le_mul_of_nonneg_left (pow_four_le_card_coreBox hRM) hl
  rw [coreBoxAt, Finset.card_map, boxTilt, div_mul_eq_mul_div, le_div_iff₀ hR4]
  linarith

/-- Along the schedule the annulus radius `R` at the separation `δ` is at least `1`, the level `m`
    is at most `R / 2 + 2`, half of the radius is below the side of the torus, and two sites at
    the physical distance `δ / 3` are at a distance above `4 R`. -/
theorem eventually_uvAnnulusRadius {ℓ_conf δ : ℝ} (hℓ : 0 < ℓ_conf) (hδ : 0 < δ) {M₁ : ℕ}
    [NeZero M₁] {K : ℕ → ℕ} (hK : Tendsto K atTop atTop) :
    ∀ᶠ m : ℕ in atTop,
      1 ≤ uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) ∧
      m + uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) / 2 ≤
        uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) + 2 ∧
      uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) / 2 < twoLoopTorusSide M₁ K m ∧
      ∀ σ₁ σ₂ : Site4D (cube4 (twoLoopTorusSide M₁ K m)),
        δ / 3 ≤ twoLoopSpacing ℓ_conf M₁ m *
          (torusInfDist (twoLoopTorusSide M₁ K m) σ₁ σ₂ : ℝ) →
        4 * uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) <
          torusInfDist (twoLoopTorusSide M₁ K m) σ₁ σ₂ := by
  have ha := twoLoopSpacing_properties hℓ (NeZero.pos M₁)
  have hlim : Tendsto (fun m : ℕ ↦ 16 * (((2 * m : ℕ) : ℝ) + 3) * twoLoopSpacing ℓ_conf M₁ m)
      atTop (𝓝 0) := by
    have h1 := ((tendsto_natCast_mul_twoLoopSpacing hℓ M₁).const_mul 32).add
      (ha.2.2.2.const_mul 48)
    rw [mul_zero, mul_zero, add_zero] at h1
    refine h1.congr fun m ↦ ?_
    push_cast
    ring
  filter_upwards [hlim.eventually (Iic_mem_nhds hδ),
    eventually_window_lt_side (δ_uv := δ) hℓ (M₁ := M₁) hK] with m hm hw
  have hb := uvAnnulusRadius_bounds (r_loc := 2 * m) (ha.1 m) hδ hm
  refine ⟨hb.1, ?_, hw _ hb.2.2.1, fun σ₁ σ₂ h ↦ ?_⟩
  · have h1 := hb.2.1
    omega
  · have h1 := hb.2.2.2.2.2 h
    omega

/-- **THE JOINT EXCESS VARIANCE HYPOTHESIS** of a family of fields in the channels: for every
    `n ≥ 1`, every channels and every separation `δ ≤ r_UV`, for all large levels and every `n`
    sites at the physical distance at least `δ / 3` there is a measurable event on which

    * the joint excess variance of the sums of the fields over the boxes at the sites is at least
      `-(n * C_v)`, given the links outside the balls of each of the radii `R, …, 2 R - 1`, for
      every choice of the signs of the tilts `boxTilt` along the ray `0 ≤ r ≤ 1`;
    * the exponential moment of the sum of the tilts times the sizes of the interior oscillations
      is at most `D ^ n`;

    and whose complement has the weight at most `C_lf * exp (-γ_lf R)`. -/
def JointExcessVarianceHyp {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (s : G → ℝ) (ℓ_conf : ℝ) (M₁ : ℕ)
    [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) (p_uv : FullChannelIdx4D → ℕ)
    (c_weib : FullChannelIdx4D → ℝ)
    (ψ_sc : FullChannelIdx4D → ∀ m : ℕ, Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
      (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) → ℝ) (r_UV γ_lf C_v D : ℝ) : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ → δ ≤ r_UV →
    ∃ C_lf : ℝ, 0 ≤ C_lf ∧ ∀ᶠ m : ℕ in atTop,
      ∀ z : Fin n → Site4D (cube4 (twoLoopTorusSide M₁ K m)),
        (∀ i j : Fin n, i ≠ j → δ / 3 ≤ twoLoopSpacing ℓ_conf M₁ m *
          (torusInfDist (twoLoopTorusSide M₁ K m) (z i) (z j) : ℝ)) →
        ∃ E : Set (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G), MeasurableSet E ∧
          (∀ W ∈ E, ∀ j < uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m), ∀ a : Fin n → ℝ,
            (∀ i, |a i| = boxTilt (c_weib (αs i)) (p_uv (αs i))
              (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m))) →
            ∀ r ∈ Set.Icc (0 : ℝ) 1, -(n * C_v) ≤ jointExcessVar G s (β_sc m)
              (fun i ↦ ballLinkPred (twoLoopTorusSide M₁ K m)
                (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) + j) (z i))
              (fun i ↦ coreSum (ψ_sc (αs i) m) (coreBoxAt (twoLoopTorusSide M₁ K m)
                (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m)) (z i))) a r W) ∧
          ymExpect4D G s (β_sc m) (cube4 (twoLoopTorusSide M₁ K m)) (E.indicator fun W ↦
            Real.exp (∑ i, boxTilt (c_weib (αs i)) (p_uv (αs i))
              (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m)) *
              |coreOsc s (β_sc m) (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m))
                (ψ_sc (αs i) m) (coreBoxAt (twoLoopTorusSide M₁ K m)
                  (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m)) (z i)) (z i) W|)) ≤ D ^ n ∧
          ymExpect4D G s (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (Eᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
            C_lf * Real.exp (-(γ_lf * (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) : ℝ)))

/-- The constant of the joint moment clause is at least `1`. -/
theorem one_le_jointConstant {C_v : ℝ} (hC : 0 ≤ C_v) (D : ℝ) :
    1 ≤ max (2 * Real.exp (C_v / 2)) D := by
  have h := Real.one_le_exp (by linarith : (0 : ℝ) ≤ C_v / 2)
  exact le_max_of_le_left (by linarith)

/-- **THE JOINT MOMENT CLAUSE FROM THE JOINT EXCESS VARIANCE.** For fields in the channels that are
    continuous, covariant under the shifts, and read at the level `m` the links within the
    distance `m` of their site: the hypothesis `JointExcessVarianceHyp` gives the joint moment
    clause of the annulus means at `n` sites with the constant `max (2 exp (C_v / 2)) D`, the
    exponent `1`, the powers `p_uv` and the factors `c_weib`. -/
theorem jointMomentClause_of_jointExcessVariance
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s)
    {ℓ_conf r_UV γ_lf C_v D : ℝ} (hℓ : 0 < ℓ_conf) (hD : 0 ≤ D) {M₁ : ℕ} [NeZero M₁]
    {K : ℕ → ℕ} (hK : Tendsto K atTop atTop) (β_sc : ℕ → ℝ) (p_uv : FullChannelIdx4D → ℕ)
    {c_weib : FullChannelIdx4D → ℝ} (hc : ∀ α, 0 < c_weib α)
    {ψ_sc : FullChannelIdx4D → ∀ m : ℕ, Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
      (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) → ℝ}
    (hψ : ∀ α m z, Continuous (ψ_sc α m z))
    (hψ_shift : ∀ α m (x v : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
      ψ_sc α m (x + v) (shiftConfig v U) = ψ_sc α m x U)
    (hψ_loc : ∀ α m (x : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U V : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
      (∀ e : Link4D (cube4 (twoLoopTorusSide M₁ K m)),
        SiteNear4D (cube4 (twoLoopTorusSide M₁ K m)) m x e.1 → U e = V e) →
      ψ_sc α m x U = ψ_sc α m x V)
    (hjoint : JointExcessVarianceHyp s ℓ_conf M₁ K β_sc p_uv c_weib ψ_sc r_UV γ_lf C_v D) :
    ∀ (n : ℕ), 1 ≤ n → ∀ (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ → δ ≤ r_UV →
      ∃ C_lf_joint : ℝ, 0 ≤ C_lf_joint ∧ ∀ᶠ m : ℕ in atTop,
        ∀ σ : Fin n → Site4D (cube4 (twoLoopTorusSide M₁ K m)),
          (∀ i j : Fin n, i ≠ j → δ / 3 ≤ twoLoopSpacing ℓ_conf M₁ m *
            (torusInfDist (twoLoopTorusSide M₁ K m) (σ i) (σ j) : ℝ)) →
          ∃ (G_joint : Set (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G))
            (Y : Fin n → (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) → ℝ),
            MeasurableSet G_joint ∧
            (∀ i : Fin n, ∀ U ∈ G_joint, 0 ≤ Y i U) ∧
            (∀ i : Fin n, ∀ U ∈ G_joint,
              |annulusCondCentred G s (β_sc m) (twoLoopTorusSide M₁ K m)
                  (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m)) (ψ_sc (αs i) m) (σ i) U| ≤
                c_weib (αs i) *
                  ((uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) : ℝ)⁻¹) ^ (p_uv (αs i)) *
                  (Y i U) ^ 1) ∧
            Integrable (fun U ↦ wilsonBoltzmann4D s (β_sc m) U *
                G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W)) U)
              (linkHaar4D G (cube4 (twoLoopTorusSide M₁ K m))) ∧
            ymExpect4D G s (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W))) ≤
                max (2 * Real.exp (C_v / 2)) D ^ n ∧
            ymExpect4D G s (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (G_jointᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
              C_lf_joint *
                Real.exp (-(γ_lf * (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) : ℝ))) := by
  intro n hn αs δ hδ hδ_uv
  obtain ⟨C_lf, hC_lf, hev⟩ := hjoint n hn αs hδ hδ_uv
  refine ⟨C_lf, hC_lf, ?_⟩
  filter_upwards [hev, eventually_uvAnnulusRadius (M₁ := M₁) hℓ hδ hK] with m hm hR σ hσ
  obtain ⟨E, hE, hV, hosc, hbad⟩ := hm σ hσ
  obtain ⟨hR1, hRm, hRM, hRsep⟩ := hR
  set R := uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) with hRdef
  have hR0 : (0 : ℝ) < R := Nat.cast_pos.mpr hR1
  have hlam : ∀ i, 0 < (c_weib (αs i))⁻¹ * (R : ℝ) ^ p_uv (αs i) := fun i ↦
    mul_pos (inv_pos.mpr (hc _)) (pow_pos hR0 _)
  have hYc : Continuous fun W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G ↦
      Real.exp (∑ i, (c_weib (αs i))⁻¹ * (R : ℝ) ^ p_uv (αs i) *
        |annulusCondCentred G s (β_sc m) (twoLoopTorusSide M₁ K m) R (ψ_sc (αs i) m) (σ i) W|) :=
    Real.continuous_exp.comp (continuous_finsetSum _ fun i _ ↦ continuous_const.mul
      (continuous_annulusCondCentred G hs (β_sc m) (hψ (αs i) m) (σ i)).abs)
  refine ⟨E, fun i W ↦ (c_weib (αs i))⁻¹ * (R : ℝ) ^ p_uv (αs i) *
    |annulusCondCentred G s (β_sc m) (twoLoopTorusSide M₁ K m) R (ψ_sc (αs i) m) (σ i) W|,
    hE, fun i U _ ↦ mul_nonneg (hlam i).le (abs_nonneg _), fun i U _ ↦ ?_, ?_, ?_, hbad⟩
  · have h1 : c_weib (αs i) * (c_weib (αs i))⁻¹ = 1 := mul_inv_cancel₀ (hc _).ne'
    have h2 : ((R : ℝ)⁻¹) ^ p_uv (αs i) * (R : ℝ) ^ p_uv (αs i) = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hR0.ne', one_pow]
    refine le_of_eq ?_
    rw [pow_one]
    calc |annulusCondCentred G s (β_sc m) (twoLoopTorusSide M₁ K m) R (ψ_sc (αs i) m) (σ i) U|
        = (c_weib (αs i) * (c_weib (αs i))⁻¹) *
            (((R : ℝ)⁻¹) ^ p_uv (αs i) * (R : ℝ) ^ p_uv (αs i)) *
          |annulusCondCentred G s (β_sc m) (twoLoopTorusSide M₁ K m) R (ψ_sc (αs i) m)
            (σ i) U| := by rw [h1, h2, one_mul, one_mul]
      _ = _ := by ring
  · have e : (fun U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G ↦
        wilsonBoltzmann4D s (β_sc m) U * E.indicator (fun W ↦ Real.exp (∑ i,
          (c_weib (αs i))⁻¹ * (R : ℝ) ^ p_uv (αs i) *
            |annulusCondCentred G s (β_sc m) (twoLoopTorusSide M₁ K m) R (ψ_sc (αs i) m)
              (σ i) W|)) U) = E.indicator fun U ↦ wilsonBoltzmann4D s (β_sc m) U *
          Real.exp (∑ i, (c_weib (αs i))⁻¹ * (R : ℝ) ^ p_uv (αs i) *
            |annulusCondCentred G s (β_sc m) (twoLoopTorusSide M₁ K m) R (ψ_sc (αs i) m)
              (σ i) U|) :=
      funext fun U ↦ (Set.indicator_mul_right E _ _).symm
    rw [e]
    exact (integrable_continuous_linkHaar4D G
      ((continuous_wilsonBoltzmann4D G hs (β_sc m)).mul hYc)).indicator hE
  · have h := ymExpect4D_indicator_exp_sum_annulusCondCentred_le hs (β_sc m) hR1 σ
      (fun i j hij ↦ hRsep (σ i) (σ j) (hσ i j hij)) (ψ := fun i ↦ ψ_sc (αs i) m)
      (fun i ↦ hψ (αs i) m) (fun i ↦ hψ_shift (αs i) m)
      (fun i ↦ coreBoxAt (twoLoopTorusSide M₁ K m) R (σ i))
      (fun i U V hUV ↦ coreSum_coreBoxAt_congr hRm (hψ_loc (αs i) m) hUV) hE
      (lam := fun i ↦ (c_weib (αs i))⁻¹ * (R : ℝ) ^ p_uv (αs i))
      (σ := fun i ↦ boxTilt (c_weib (αs i)) (p_uv (αs i)) R)
      (fun i ↦ boxTilt_nonneg (hc _) _ _)
      (fun i ↦ two_mul_le_boxTilt_mul_card (hc _) _ hR1 hRM (σ i)) hV hosc
    refine h.trans ?_
    have h1 : (2 : ℝ) ^ Fintype.card (Fin n) * Real.exp (n * C_v / 2) =
        (2 * Real.exp (C_v / 2)) ^ n := by
      rw [Fintype.card_fin, mul_pow, ← Real.exp_nat_mul, mul_div_assoc]
    have h2 : (2 * Real.exp (C_v / 2)) ^ n ≤ max (2 * Real.exp (C_v / 2)) D ^ n :=
      pow_le_pow_left₀ (by positivity) (le_max_left _ _) n
    have h3 : D ^ n ≤ max (2 * Real.exp (C_v / 2)) D ^ n :=
      pow_le_pow_left₀ hD (le_max_right _ _) n
    rw [h1]
    linarith

/-- **THE JOINT MOMENT CLAUSE OF THE THIRD PREMISE.** The hypothesis `JointExcessVarianceHyp` for
    the raw fields `idcRawField` of the channels gives the joint moment clause of
    `FreeBaseTowerClassLayer3BAtScheduleLimitHyp` with the exponent `1`. -/
theorem idc_jointMomentClause_of_jointExcessVariance
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
    (L : IsCompactConnectedSimpleLieGroup G) (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf r_UV γ_lf C_v D : ℝ} (hℓ : 0 < ℓ_conf) (hD : 0 ≤ D) {M₁ : ℕ} [NeZero M₁]
    (β_cross : ℝ) (δβ β_sc : ℕ → ℝ) {K : ℕ → ℕ} (hK : Tendsto K atTop atTop)
    (base : CurvatureRenormTower4D) (p_uv : FullChannelIdx4D → ℕ)
    {c_weib : FullChannelIdx4D → ℝ} (hc : ∀ α, 0 < c_weib α)
    (hjoint : JointExcessVarianceHyp F_sc.wilsonPlaq ℓ_conf M₁ K β_sc p_uv c_weib
      (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base p_uv) r_UV γ_lf C_v D) :
    ∀ (n : ℕ), 1 ≤ n → ∀ (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ → δ ≤ r_UV →
      ∃ C_lf_joint : ℝ, 0 ≤ C_lf_joint ∧ ∀ᶠ m : ℕ in atTop,
        ∀ σ : Fin n → Site4D (cube4 (twoLoopTorusSide M₁ K m)),
          (∀ i j : Fin n, i ≠ j → δ / 3 ≤ twoLoopSpacing ℓ_conf M₁ m *
            (torusInfDist (twoLoopTorusSide M₁ K m) (σ i) (σ j) : ℝ)) →
          ∃ (G_joint : Set (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G))
            (Y : Fin n → (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) → ℝ),
            MeasurableSet G_joint ∧
            (∀ i : Fin n, ∀ U ∈ G_joint, 0 ≤ Y i U) ∧
            (∀ i : Fin n, ∀ U ∈ G_joint,
              |annulusCondCentred G F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m)
                  (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m))
                  (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base p_uv (αs i) m) (σ i) U| ≤
                c_weib (αs i) *
                  ((uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) : ℝ)⁻¹) ^ (p_uv (αs i)) *
                  (Y i U) ^ 1) ∧
            Integrable (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
                G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W)) U)
              (linkHaar4D G (cube4 (twoLoopTorusSide M₁ K m))) ∧
            ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W))) ≤
                max (2 * Real.exp (C_v / 2)) D ^ n ∧
            ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (G_jointᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
              C_lf_joint *
                Real.exp (-(γ_lf * (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) : ℝ))) :=
  have hlaws := fun α m ↦ idcRawField_laws L F_faith ℓ_conf M₁ β_cross δβ K base p_uv α m
  jointMomentClause_of_jointExcessVariance (continuous_charPlaq G F_sc.rep) hℓ hD hK β_sc p_uv hc
    (fun α m ↦ (hlaws α m).1) (fun α m ↦ (hlaws α m).2.1) (fun α m ↦ (hlaws α m).2.2) hjoint

end Schedule

end

end Aperanton.SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D
