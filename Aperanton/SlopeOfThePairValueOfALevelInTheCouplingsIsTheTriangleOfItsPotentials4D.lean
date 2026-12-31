/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ThirdCumulantOfThreeActionsFromThePairLawAndExponentialMomentsOfPlaquettes4D
import Aperanton.FormOfJBlockStepsSatisfiesTheParallelogramLawAndTheEquationOfAPotential4D
import Aperanton.InhomogeneousPlaquetteDialBlockSchurAndSixteenthTiltShare4D
import Aperanton.IteratedBlockSchurFormFromBelowByTheParallelFormOfItsLevelAtEveryDepth4D
import Aperanton.StapledAverageOfTheBlockStepIsTheStapledReadingAndContractsOnEuclideanFields4D

/-!
# The slope of the pair value of a level in the couplings is the triangle of its potentials

Namespace `Aperanton.SlopeOfThePairValueOfALevelInTheCouplingsIsTheTriangleOfItsPotentials4D`.

## What it binds

The potential of a current under a form of the link fields (`IsPotential`, `linkPair`, root 2499),
the parallelogram law and the polar of a form (`ParaLaw`, `polarOf`,
`polarOf_eq_linkPair_of_isPotential`, root 2516), the curl form with a weight on every plaquette
(`weightedPlaqCurlForm4D`, root 900), the form of `J` block steps (`iterBlockSchurForm4D`, root
872) with its bound from below by the curl form (`iterBlockSchurForm4D_ge_curl`, root 2486; the
contraction `stapContracts_real`), Wilson's action with a coupling on every plaquette
(`couplingAction`, root 2307) and the third cumulant of three actions as the slope of a pair
covariance in the couplings (`abs_expCum3_couplings_sub_deriv_le`, root 2690).

## What it holds

1. RULES OF A FORM WITH THE PARALLELOGRAM LAW: `paraLaw_map_zero`, `paraLaw_map_neg`,
   `polarOf_comm`, `polarOf_self`, `polarOf_add_right`, `polarOf_smul_smul`; the equation of a
   potential passes to multiples and to finite combinations (`polar_eq_smul`, `polar_eq_sum`);
   `abs_sum_weight_mul_le`.
2. THE FORM OF A LEVEL WITH A DIAL ON ITS PLAQUETTES (`dialForm`: `q + t Σ_P w P |curl P|²`):
   its parallelogram law, degree, polar and bound from below (`paraLaw_weightedPlaqCurlForm4D`,
   `weightedPlaqCurlForm4D_smul_field`, `polarOf_weightedPlaqCurlForm4D`,
   `neg_mul_coarseCurlForm_le`, `dialForm_zero`, `paraLaw_dialForm`, `dialForm_smul`,
   `polarOf_dialForm`, `dialForm_ge`); `isPotential_of_polar`: the equation of a potential gives a
   potential; `linkPair_potential_dial_sub`: THE CHANGE OF A PAIRING ALONG THE DIAL, EXACT.
3. THE POTENTIALS OF THE PLAQUETTES AND THEIR ENTRIES (`PlaqPotentials`, `plaqEntry`:
   `E (P, Q)` is the curl at `P` of the potential of `Q`; `inner_real_eq_mul`,
   `polarOf_eq_linPlaqCurl`): the entries are symmetric (`plaqEntry_comm`) and at most `1 / c`
   under a form above `c` times the curl form (`abs_plaqEntry_le`); `plaqEntry_dial_sub`:
   THE RESOLVENT IDENTITY `E' = E - (t' - t) E w E'`; `exists_plaqPotentials_dial`: the
   potentials exist at every dial with `|t| M < c`.
4. ALONG THE DIAL (`DialFamily`, `exists_dialFamily`, `dialFamily_abs_entry_le`,
   `dialFamily_entry_sub`, `dialWindow_mem_nhds`, `dialFamily_continuousAt_entry`):
   `dialFamily_hasDerivAt_entry`, `dialFamily_hasDerivAt_entryFlow`: THE FLOW OF THE ENTRIES
   `d E (P, Q) / dt = -Σ_R w R E (P, R) E (R, Q)` (`entryFlow`) and its derivative
   (`entryFlowSecond`).
5. THE PAIR VALUE `Σ a Q b P E (Q, P)²` AND THE TRIANGLE `Σ a Q b P w R E (Q, P) E (Q, R) E (R, P)`
   (`pairValue`, `triangleValue`, `pairSecond`, `neg_two_mul_triangleValue`):
   `dialFamily_hasDerivAt_pairValue`: THE SLOPE OF THE PAIR VALUE ALONG THE DIAL IS MINUS TWICE
   THE TRIANGLE; `dialFamily_hasDerivAt_triangleValue`, `abs_entryFlow_le`,
   `abs_entryFlowSecond_le`, `abs_pairSecond_le`: the second derivative and its size;
   `sum_abs_couplings_le`.
6. THE THIRD CUMULANT UNDER A WEIGHT WHOSE PAIRS FOLLOW THE PAIR VALUE
   (`abs_expCum3_add_triangle_le`, `exists_dial_third_cumulant_law`): for every `η > 0` there are
   `δ > 0`, `ε₀ > 0`, free of the box, the weight and the stiffness `κ`, such that a law of the
   pair within `ε₀` at the two dials `0` and `2 δ` and one exponential moment of each plaquette at
   the rate `c₁ κ` give `|κ³ κ₃ + 8 D triangle| ≤ η` for the third cumulant `κ₃` of the three
   actions.
7. AT EVERY DEPTH (`exists_plaqPotentials_iterBlockSchurForm4D`, `dialRate`,
   `exists_dialFamily_iterBlockSchurForm4D`): the form of `J` block steps has potentials of the
   plaquettes along the dial of every family of couplings, on every box, with one constant for
   all depths.

## From which hypotheses

(1) to (5): a real form of the link fields with the parallelogram law, homogeneous of the degree
two, above `c > 0` times the curl form, with potentials of the plaquettes; weights of size at most
`M`; `|t| M < c`, for the derivatives `|t| M < c / 2`. (6): a continuous exponent `S`, a
continuous plaquette function `s` with `s u ≤ s 1`, couplings that vanish off a set of `n`
plaquettes, the exponential moment of the deficit of each of them, and the law of the pair at the
two ends of the dial. (7): sharpnesses between `amin > 0` and `amax`; no hypothesis on a law.

## The constants at the values the hypotheses force

`dialRate amin amax = min (1/4) (19 amin / (1728 (1 + 21066 amax)))` holds no depth and no box;
for sharpnesses `amin = amax = a` below `10⁻⁵` it is of the order `a / 100`, the order of the
inverse of the entry of a plaquette with itself, whose value holds the compliance `|h|² / a` of
the kernel. The window of the dial `|t| M < c / 2` is a fraction of the sharpness, as the window
of the couplings that keep the chart modulus (root 2685). In (6) `δ` is the smallest of
`c / (8 M)`, `c₁ / (2 M n)` and `η / (2 (C + 1))` with
`C = 2 (8 K n V₀ / c₁)² (8 K n M / c₁)² + 384 D (n V₀)² (n M)² / c⁴`, and `ε₀ = η δ / 4`. With `D`
the dimension of the group, `s = Re tr` of SU(2) and `κ = 2 β` the numbers `2 D / κ²` and
`8 D / κ³` are `(3 / 2) / β²` and `3 / β³`, the weights of the pair kernel and of the stress
kernel (roots 1788 and 2451) before the factor `1 / 16` of each cube field.

## The controls

`w = 0`: the entries do not move and the triangle is zero. One plaquette, `a = b = w = 1`, one
entry `e`: `e' = e / (1 + (t' - t) e)`, the flow `-e²`, the pair value `e²` with the slope
`-2 e³`. A Gaussian vector of `D` coordinates with `E xᵢ yⱼ = δᵢⱼ e / κ`:
`Cov (|x|², |y|²) = 2 D e² / κ²`, the third cumulant of `|x|²`, `|y|²`, `|z|²` is
`8 D e₁₂ e₂₃ e₃₁ / κ³`, the numbers of (6) with the sign of three deficits.

## The row

Root 2516 holds the equation of a potential and the pairing at one form; root 900 the form of a
dial on the finest plaquettes pushed down through the block steps, root 925 the change of the form
of `J` block steps under such a dial; here the dial stands on the plaquettes of the level itself
and the potentials, their entries, the pair value and the triangle are followed along it exactly.
Root 2630 holds the kernels of chains of two and of three cubes at the scale of the lattice, sums
of the same products of entries over the faces of cubes.

## The field it works towards

The four-point conjunct of the second premise in the form of the excess of the third cumulant with
the stress field (`StressExcessAtLargeRungs`, root 2489): at a level of a ladder the third number
of two cubes with the stress cube of the level, the triangle of the three kernels, from the law of
the pair for the weights of the level with a dial on their plaquettes.

## The names it supplies

`paraLaw_map_zero`; `paraLaw_map_neg`; `polarOf_comm`; `polarOf_self`; `polarOf_add_right`;
`polarOf_smul_smul`; `polar_eq_smul`; `polar_eq_sum`; `abs_sum_weight_mul_le`;
`isPotential_of_polar`; `paraLaw_weightedPlaqCurlForm4D`; `weightedPlaqCurlForm4D_smul_field`;
`polarOf_weightedPlaqCurlForm4D`; `neg_mul_coarseCurlForm_le`; `dialForm`; `dialForm_zero`;
`paraLaw_dialForm`; `dialForm_smul`; `polarOf_dialForm`; `dialForm_ge`;
`linkPair_potential_dial_sub`; `inner_real_eq_mul`; `PlaqPotentials`; `plaqEntry`;
`polarOf_eq_linPlaqCurl`; `plaqEntry_comm`; `plaqEntry_dial_sub`; `abs_plaqEntry_le`;
`exists_plaqPotentials_dial`; `DialFamily`; `exists_dialFamily`; `dialFamily_abs_entry_le`;
`dialFamily_entry_sub`; `dialWindow_mem_nhds`; `dialFamily_continuousAt_entry`; `entryFlow`;
`entryFlowSecond`; `dialFamily_hasDerivAt_entry`; `dialFamily_hasDerivAt_entryFlow`; `pairValue`;
`triangleValue`; `pairSecond`; `neg_two_mul_triangleValue`; `abs_entryFlow_le`;
`abs_entryFlowSecond_le`; `abs_pairSecond_le`; `dialFamily_hasDerivAt_pairValue`;
`dialFamily_hasDerivAt_triangleValue`; `sum_abs_couplings_le`; `abs_expCum3_add_triangle_le`;
`exists_dial_third_cumulant_law`; `exists_plaqPotentials_iterBlockSchurForm4D`; `dialRate`;
`exists_dialFamily_iterBlockSchurForm4D`.

## The domain of the statement

Statements 1 to 5: every box with nonzero sides, every form with the named properties. Statement
6: every compact group with its Haar measure, every box, every continuous `S`. Statement 7: every
depth, every box, sharpnesses in an interval `[amin, amax]`, `amin > 0`.
-/

set_option autoImplicit false

namespace Aperanton.SlopeOfThePairValueOfALevelInTheCouplingsIsTheTriangleOfItsPotentials4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators InnerProductSpace
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.OneLoopBackgroundDetShift4D (linPlaqCurl)
open Aperanton.UVMultiscalePolymerDescent4D (scaleBox4D)
open Aperanton.SplitFormThroughTheStapledAverageFromBelowByTheCoarseParallelForm4D
  (coarseCurlForm)
open Aperanton.TwoHypothesesOfTheLadderStepForTheSixteenOffsetReadingsAtEveryLevel4D
  (linPlaqCurl_add_fields)
open Aperanton.PotentialOfACurrentUnderTheFormOfJBlockStepsWithTheSumOfTheCompliances4D
open Aperanton.FormOfJBlockStepsSatisfiesTheParallelogramLawAndTheEquationOfAPotential4D
open Aperanton.InhomogeneousPlaquetteDialBlockSchurAndSixteenthTiltShare4D
  (weightedPlaqCurlForm4D)
open Aperanton.MultiscaleSchurFormRecursionAndCurvedTrilinearStageStep4D
  (iterBlockSchurForm4D iterBlockSchurForm4D_nonneg_gauge_inv_and_upper_le)
open Aperanton.IteratedBlockSchurFormFromBelowByTheParallelFormOfItsLevelAtEveryDepth4D
  (iterBlockSchurForm4D_ge_curl)
open Aperanton.StapledAverageOfTheBlockStepIsTheStapledReadingAndContractsOnEuclideanFields4D
  (stapContracts_real)
open Aperanton.ColdTiltTransferBetweenTwoWeightPairs4D (expMean)
open Aperanton.TiltSlopeFromFirstWeightAndHalfVariance4D (expCov)
open Aperanton.CumulantLadderOfDialsAndTheFourPointCumulant4D (expCum3)
open Aperanton.TiltOfWilsonsLawByTheCellFieldIsAWilsonLawWithACouplingOnEveryPlaquette4D
  (couplingAction)
open Aperanton.ThirdCumulantOfThreeActionsFromThePairLawAndExponentialMomentsOfPlaquettes4D
  (abs_expCum3_couplings_sub_deriv_le)

noncomputable section

/-! ## Section 1. Rules of a form with the parallelogram law -/

/-- **(1) `paraLaw_map_zero`.** A form with the parallelogram law is zero at zero. -/
theorem paraLaw_map_zero {V : Type*} [AddCommGroup V] {q : V → ℝ} (hq : ParaLaw q) :
    q 0 = 0 := by
  have h := hq 0 0
  rw [add_zero, sub_zero] at h
  linarith

/-- **(1) `paraLaw_map_neg`.** A form with the parallelogram law is even. -/
theorem paraLaw_map_neg {V : Type*} [AddCommGroup V] {q : V → ℝ} (hq : ParaLaw q) (Y : V) :
    q (-Y) = q Y := by
  have h := hq 0 Y
  rw [zero_add, zero_sub, paraLaw_map_zero hq] at h
  linarith

/-- **(1) `polarOf_comm`.** The polar of a form with the parallelogram law is symmetric. -/
theorem polarOf_comm {V : Type*} [AddCommGroup V] {q : V → ℝ} (hq : ParaLaw q) (u Y : V) :
    polarOf q u Y = polarOf q Y u := by
  have e : u - Y = -(Y - u) := by abel
  unfold polarOf
  rw [add_comm u Y, e, paraLaw_map_neg hq]

/-- **(1) `polarOf_self`.** The polar at a pair of equal elements is the form. -/
theorem polarOf_self {V : Type*} [AddCommGroup V] {q : V → ℝ} (hq : ParaLaw q) (u : V) :
    polarOf q u u = q u := by
  have h := hq u u
  unfold polarOf
  rw [sub_self, paraLaw_map_zero hq] at h ⊢
  linarith

/-- **(1) `polarOf_add_right`.** The polar of a form with the parallelogram law is additive in its
    second argument. -/
theorem polarOf_add_right {V : Type*} [AddCommGroup V] {q : V → ℝ} (hq : ParaLaw q)
    (u A B : V) : polarOf q u (A + B) = polarOf q u A + polarOf q u B := by
  have h1 := polarOf_add_sub hq u A B
  have h2 := polarOf_add_sub hq u B A
  have h3 : polarOf q u (B - A) = -polarOf q u (A - B) := by
    have e1 : u + (B - A) = u - (A - B) := by abel
    have e2 : u - (B - A) = u + (A - B) := by abel
    unfold polarOf
    rw [e1, e2]
    ring
  rw [add_comm B A, h3] at h2
  linarith

/-- **(1) `polarOf_smul_smul`.** The polar of a form of the degree two at two multiples by one
    factor. -/
theorem polarOf_smul_smul {V : Type*} [AddCommGroup V] [Module ℝ V] {q : V → ℝ}
    (hhom : ∀ (c : ℝ) (A : V), q (c • A) = c ^ 2 * q A) (c : ℝ) (u Y : V) :
    polarOf q (c • u) (c • Y) = c ^ 2 * polarOf q u Y := by
  unfold polarOf
  rw [← smul_add, ← smul_sub, hhom, hhom]
  ring

/-- **(1) `polar_eq_smul`.** The equation of a potential passes to multiples: if the polar at `u`
    is the homogeneous function `l`, the polar at `x • u` is `x l`. -/
theorem polar_eq_smul {V : Type*} [AddCommGroup V] [Module ℝ V] {q : V → ℝ} (hq : ParaLaw q)
    (hhom : ∀ (c : ℝ) (A : V), q (c • A) = c ^ 2 * q A) {u : V} {l : V → ℝ}
    (hl : ∀ (c : ℝ) (Y : V), l (c • Y) = c * l Y) (hu : ∀ Y, polarOf q u Y = l Y) (x : ℝ)
    (Y : V) : polarOf q (x • u) Y = x * l Y := by
  rcases eq_or_ne x 0 with hx | hx
  · rw [hx, zero_smul, zero_mul, polarOf_comm hq, polarOf_zero]
  · have e : x • (x⁻¹ • Y) = Y := by rw [smul_smul, mul_inv_cancel₀ hx, one_smul]
    calc polarOf q (x • u) Y = polarOf q (x • u) (x • (x⁻¹ • Y)) := by rw [e]
      _ = x ^ 2 * (x⁻¹ * l Y) := by rw [polarOf_smul_smul hhom, hu, hl]
      _ = x * l Y := by
        rw [pow_two, mul_assoc, ← mul_assoc x x⁻¹, mul_inv_cancel₀ hx, one_mul]

/-- **(1) `polar_eq_sum`.** The equation of a potential passes to finite combinations. -/
theorem polar_eq_sum {V : Type*} [AddCommGroup V] [Module ℝ V] {q : V → ℝ} (hq : ParaLaw q)
    (hhom : ∀ (c : ℝ) (A : V), q (c • A) = c ^ 2 * q A) {ι : Type*} (I : Finset ι)
    {u : ι → V} {l : ι → V → ℝ} (hl : ∀ i, ∀ (c : ℝ) (Y : V), l i (c • Y) = c * l i Y)
    (hu : ∀ i Y, polarOf q (u i) Y = l i Y) (x : ι → ℝ) (Y : V) :
    polarOf q (∑ i ∈ I, x i • u i) Y = ∑ i ∈ I, x i * l i Y := by
  classical
  induction I using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, polarOf_comm hq, polarOf_zero]
  | insert i I hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, polarOf_comm hq, polarOf_add_right hq,
      polarOf_comm hq Y (x i • u i), polarOf_comm hq Y (∑ i ∈ I, x i • u i), ih,
      polar_eq_smul hq hhom (hl i) (hu i)]

/-- **(1) `abs_sum_weight_mul_le`.** A weighted sum of products of two bounded families. -/
theorem abs_sum_weight_mul_le {ι : Type*} [Fintype ι] (w a b : ι → ℝ) {A B : ℝ} (hA : 0 ≤ A)
    (ha : ∀ i, |a i| ≤ A) (hb : ∀ i, |b i| ≤ B) :
    |∑ i, w i * (a i * b i)| ≤ (∑ i, |w i|) * (A * B) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (ha i) (hb i) (abs_nonneg _) hA) (abs_nonneg _)

/-! ## Section 2. The form of a level with a dial on its plaquettes -/

section Dial

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {N : Fin 4 → ℕ}
  [∀ μ, NeZero (N μ)]

/-- **(2) `isPotential_of_polar`.** THE EQUATION OF A POTENTIAL GIVES A POTENTIAL: for a
    nonnegative form with the parallelogram law whose polar at `u` is the pairing with the
    current `h`, the field `u` is a potential of `h` with the value `⟨h, u⟩`. -/
theorem isPotential_of_polar {q : (Link4D N → E) → ℝ} (hq : ParaLaw q) (hnn : ∀ A, 0 ≤ q A)
    {h u : Link4D N → E} (hp : ∀ Y, polarOf q u Y = linkPair h Y) :
    IsPotential q h u (linkPair h u) := by
  have hself : q u = linkPair h u := by rw [← polarOf_self hq u, hp u]
  refine ⟨fun Y ↦ ?_, hself, rfl⟩
  have h1 := hnn (u - Y)
  have h2 := hq u Y
  have h3 := paraLaw_add_eq hq u Y
  rw [hp Y] at h3
  linarith

/-- **(2) `paraLaw_weightedPlaqCurlForm4D`.** The curl form with a weight on every plaquette
    satisfies the parallelogram law. -/
theorem paraLaw_weightedPlaqCurlForm4D (w : Plaquette4D N → ℝ) :
    ParaLaw (weightedPlaqCurlForm4D E w) := by
  intro Y Z
  unfold weightedPlaqCurlForm4D
  rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  rw [linPlaqCurl_add_fields, linPlaqCurl_sub_fields]
  have h := parallelogram_law_with_norm ℝ (linPlaqCurl Y P) (linPlaqCurl Z P)
  linear_combination w P * h

/-- **(2) `weightedPlaqCurlForm4D_smul_field`.** It is homogeneous of the degree two. -/
theorem weightedPlaqCurlForm4D_smul_field (w : Plaquette4D N → ℝ) (c : ℝ) (A : Link4D N → E) :
    weightedPlaqCurlForm4D E w (c • A) = c ^ 2 * weightedPlaqCurlForm4D E w A := by
  unfold weightedPlaqCurlForm4D
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  rw [linPlaqCurl_smul_field, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

/-- **(2) `polarOf_weightedPlaqCurlForm4D`.** Its polar is the weighted pairing of the curls. -/
theorem polarOf_weightedPlaqCurlForm4D (w : Plaquette4D N → ℝ) (u Y : Link4D N → E) :
    polarOf (weightedPlaqCurlForm4D E w) u Y =
      ∑ P, w P * ⟪linPlaqCurl u P, linPlaqCurl Y P⟫_ℝ := by
  unfold polarOf weightedPlaqCurlForm4D
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  rw [linPlaqCurl_add_fields, linPlaqCurl_sub_fields, norm_add_sq_real, norm_sub_sq_real]
  ring

omit [InnerProductSpace ℝ E] in
/-- **(2) `neg_mul_coarseCurlForm_le`.** For weights of size at most `M` the weighted curl form
    times `t` is at least `-|t| M` times the curl form. -/
theorem neg_mul_coarseCurlForm_le {w : Plaquette4D N → ℝ} {M : ℝ} (hw : ∀ P, |w P| ≤ M) (t : ℝ)
    (A : Link4D N → E) :
    -(|t| * M) * coarseCurlForm A ≤ t * weightedPlaqCurlForm4D E w A := by
  unfold weightedPlaqCurlForm4D coarseCurlForm
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun P _ ↦ ?_
  have h1 : |t * w P| ≤ |t| * M := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hw P) (abs_nonneg t)
  have h2 : -(|t| * M) ≤ t * w P := (neg_le_neg h1).trans (neg_abs_le _)
  calc -(|t| * M) * ‖linPlaqCurl A P‖ ^ 2 ≤ t * w P * ‖linPlaqCurl A P‖ ^ 2 :=
        mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
    _ = t * (w P * ‖linPlaqCurl A P‖ ^ 2) := by ring

/-- **(2) `dialForm`.** THE FORM OF A LEVEL WITH A DIAL ON ITS PLAQUETTES: `q` plus `t` times the
    curl form with the weights `w`. Under a weight `exp (-(κ / 2) Q)` of a level times
    `exp (lam couplingAction w)` it is the form at `t` proportional to `lam / κ`. -/
def dialForm (q : (Link4D N → E) → ℝ) (w : Plaquette4D N → ℝ) (t : ℝ) (A : Link4D N → E) : ℝ :=
  q A + t * weightedPlaqCurlForm4D E w A

omit [InnerProductSpace ℝ E] in
/-- **(2) `dialForm_zero`.** At the dial zero the form is `q`. -/
theorem dialForm_zero (q : (Link4D N → E) → ℝ) (w : Plaquette4D N → ℝ) :
    dialForm q w 0 = q := by
  funext A
  unfold dialForm
  rw [zero_mul, add_zero]

/-- **(2) `paraLaw_dialForm`.** The form with the dial satisfies the parallelogram law. -/
theorem paraLaw_dialForm {q : (Link4D N → E) → ℝ} (hq : ParaLaw q) (w : Plaquette4D N → ℝ)
    (t : ℝ) : ParaLaw (dialForm q w t) := by
  intro Y Z
  have h1 := hq Y Z
  have h2 := paraLaw_weightedPlaqCurlForm4D (E := E) w Y Z
  unfold dialForm
  linear_combination h1 + t * h2

/-- **(2) `dialForm_smul`.** The form with the dial is homogeneous of the degree two. -/
theorem dialForm_smul {q : (Link4D N → E) → ℝ}
    (hhom : ∀ (c : ℝ) (A : Link4D N → E), q (c • A) = c ^ 2 * q A) (w : Plaquette4D N → ℝ)
    (t c : ℝ) (A : Link4D N → E) : dialForm q w t (c • A) = c ^ 2 * dialForm q w t A := by
  unfold dialForm
  rw [hhom, weightedPlaqCurlForm4D_smul_field]
  ring

/-- **(2) `polarOf_dialForm`.** The polar of the form with the dial. -/
theorem polarOf_dialForm (q : (Link4D N → E) → ℝ) (w : Plaquette4D N → ℝ) (t : ℝ)
    (u Y : Link4D N → E) :
    polarOf (dialForm q w t) u Y =
      polarOf q u Y + t * ∑ P, w P * ⟪linPlaqCurl u P, linPlaqCurl Y P⟫_ℝ := by
  rw [← polarOf_weightedPlaqCurlForm4D]
  unfold polarOf dialForm
  ring

omit [InnerProductSpace ℝ E] in
/-- **(2) `dialForm_ge`.** A form above `c` times the curl form stays above `c - |t| M` times the
    curl form along the dial. -/
theorem dialForm_ge {q : (Link4D N → E) → ℝ} {c M : ℝ} (hlow : ∀ A, c * coarseCurlForm A ≤ q A)
    {w : Plaquette4D N → ℝ} (hw : ∀ P, |w P| ≤ M) (t : ℝ) (A : Link4D N → E) :
    (c - |t| * M) * coarseCurlForm A ≤ dialForm q w t A := by
  have h1 := hlow A
  have h2 := neg_mul_coarseCurlForm_le hw t A
  have e : (c - |t| * M) * coarseCurlForm A =
      c * coarseCurlForm A + -(|t| * M) * coarseCurlForm A := by ring
  unfold dialForm
  rw [e]
  exact add_le_add h1 h2

/-- **(2) `linkPair_potential_dial_sub`.** THE CHANGE OF A PAIRING ALONG THE DIAL, EXACT: for a
    potential `u` of the current `h` at the dial `t` and a potential `v` of the current `k` at the
    dial `t'`:

        ⟨h, v⟩ = ⟨k, u⟩ - (t' - t) Σ_P w P ⟪curl u P, curl v P⟫. -/
theorem linkPair_potential_dial_sub {q : (Link4D N → E) → ℝ} (hq : ParaLaw q)
    (hhom : ∀ (c : ℝ) (A : Link4D N → E), q (c • A) = c ^ 2 * q A) {w : Plaquette4D N → ℝ}
    {t t' : ℝ} {h k u v : Link4D N → E} {d d' : ℝ} (hu : IsPotential (dialForm q w t) h u d)
    (hv : IsPotential (dialForm q w t') k v d') :
    linkPair h v =
      linkPair k u - (t' - t) * ∑ P, w P * ⟪linPlaqCurl u P, linPlaqCurl v P⟫_ℝ := by
  have h1 := polarOf_eq_linkPair_of_isPotential (paraLaw_dialForm hq w t)
    (dialForm_smul hhom w t) hu v
  have h2 := polarOf_eq_linkPair_of_isPotential (paraLaw_dialForm hq w t')
    (dialForm_smul hhom w t') hv u
  rw [polarOf_dialForm] at h1 h2
  have e : ∑ P, w P * ⟪linPlaqCurl v P, linPlaqCurl u P⟫_ℝ =
      ∑ P, w P * ⟪linPlaqCurl u P, linPlaqCurl v P⟫_ℝ :=
    Finset.sum_congr rfl fun P _ ↦ by rw [real_inner_comm]
  rw [polarOf_comm hq v u, e] at h2
  linear_combination h2 - h1

end Dial

/-! ## Section 3. The potentials of the plaquettes and their entries at one form -/

section Entries

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- **(3) `inner_real_eq_mul`.** The inner product of two real numbers is their product. -/
theorem inner_real_eq_mul (a b : ℝ) : ⟪a, b⟫_ℝ = a * b := by
  simp [mul_comm]

/-- **(3) `PlaqPotentials`.** THE POTENTIALS OF THE PLAQUETTES under a form of the real link
    fields: `u Q` is a potential of the current of the plaquette `Q`, the current that pairs with
    a link field as the curl of the field at `Q`. -/
def PlaqPotentials (q : (Link4D N → ℝ) → ℝ) (u : Plaquette4D N → Link4D N → ℝ) : Prop :=
  ∃ (h : Plaquette4D N → Link4D N → ℝ) (d : Plaquette4D N → ℝ),
    (∀ Q Y, linkPair (h Q) Y = linPlaqCurl Y Q) ∧ ∀ Q, IsPotential q (h Q) (u Q) (d Q)

/-- **(3) `plaqEntry`.** The entry of a family of potentials at two plaquettes: the curl at `P` of
    the potential of `Q`. Under the weight `exp (-(κ / 2) q)` it is `κ` times the covariance of
    the curls at `P` and at `Q`. -/
def plaqEntry (u : Plaquette4D N → Link4D N → ℝ) (P Q : Plaquette4D N) : ℝ := linPlaqCurl (u Q) P

/-- **(3) `polarOf_eq_linPlaqCurl`.** The equation of the potential of a plaquette. -/
theorem polarOf_eq_linPlaqCurl {q : (Link4D N → ℝ) → ℝ} (hq : ParaLaw q)
    (hhom : ∀ (c : ℝ) (A : Link4D N → ℝ), q (c • A) = c ^ 2 * q A)
    {u : Plaquette4D N → Link4D N → ℝ} (hu : PlaqPotentials q u) (Q : Plaquette4D N)
    (Y : Link4D N → ℝ) : polarOf q (u Q) Y = linPlaqCurl Y Q := by
  obtain ⟨h, d, hh, hp⟩ := hu
  rw [polarOf_eq_linkPair_of_isPotential hq hhom (hp Q) Y, hh]

/-- **(3) `plaqEntry_comm`.** The entries are symmetric. -/
theorem plaqEntry_comm {q : (Link4D N → ℝ) → ℝ} (hq : ParaLaw q)
    (hhom : ∀ (c : ℝ) (A : Link4D N → ℝ), q (c • A) = c ^ 2 * q A)
    {u : Plaquette4D N → Link4D N → ℝ} (hu : PlaqPotentials q u) (P Q : Plaquette4D N) :
    plaqEntry u P Q = plaqEntry u Q P := by
  have h1 := polarOf_eq_linPlaqCurl hq hhom hu P (u Q)
  have h2 := polarOf_eq_linPlaqCurl hq hhom hu Q (u P)
  unfold plaqEntry
  rw [← h1, ← h2]
  exact polarOf_comm hq _ _

/-- **(3) `plaqEntry_dial_sub`.** THE RESOLVENT IDENTITY OF THE ENTRIES ALONG THE DIAL: for
    potentials `u` at the dial `t` and `u'` at the dial `t'`:

        E' (P, Q) = E (P, Q) - (t' - t) Σ_R w R E (P, R) E' (R, Q). -/
theorem plaqEntry_dial_sub {q : (Link4D N → ℝ) → ℝ} (hq : ParaLaw q)
    (hhom : ∀ (c : ℝ) (A : Link4D N → ℝ), q (c • A) = c ^ 2 * q A) {w : Plaquette4D N → ℝ}
    {t t' : ℝ} {u u' : Plaquette4D N → Link4D N → ℝ} (hu : PlaqPotentials (dialForm q w t) u)
    (hu' : PlaqPotentials (dialForm q w t') u') (P Q : Plaquette4D N) :
    plaqEntry u' P Q =
      plaqEntry u P Q - (t' - t) * ∑ R, w R * (plaqEntry u P R * plaqEntry u' R Q) := by
  have hc := plaqEntry_comm (paraLaw_dialForm hq w t) (dialForm_smul hhom w t) hu P
  have e : ∑ R, w R * (plaqEntry u P R * plaqEntry u' R Q) =
      ∑ R, w R * ⟪linPlaqCurl (u P) R, linPlaqCurl (u' Q) R⟫_ℝ := by
    refine Finset.sum_congr rfl fun R _ ↦ ?_
    rw [hc R, inner_real_eq_mul]
    rfl
  obtain ⟨h, d, hh, hp⟩ := hu
  obtain ⟨h', d', hh', hp'⟩ := hu'
  have h1 := linkPair_potential_dial_sub hq hhom (hp P) (hp' Q)
  rw [hh, hh'] at h1
  rw [e, hc Q]
  exact h1

/-- **(3) `abs_plaqEntry_le`.** THE SIZE OF AN ENTRY: under a form above `c` times the curl form
    every entry is at most `1 / c`. -/
theorem abs_plaqEntry_le {q : (Link4D N → ℝ) → ℝ} {c : ℝ} (hc : 0 < c)
    (hlow : ∀ A, c * coarseCurlForm A ≤ q A) {u : Plaquette4D N → Link4D N → ℝ}
    (hu : PlaqPotentials q u) (P Q : Plaquette4D N) : |plaqEntry u P Q| ≤ 1 / c := by
  obtain ⟨h, d, hh, hp⟩ := hu
  obtain ⟨-, hqd, hd⟩ := hp Q
  rw [hh] at hd
  have hS := hlow (u Q)
  rw [hqd, ← hd] at hS
  have hle : ∀ R, |linPlaqCurl (u Q) R| ^ 2 ≤ coarseCurlForm (u Q) := fun R ↦
    Finset.single_le_sum (f := fun R ↦ ‖linPlaqCurl (u Q) R‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ R)
  have h2 := hle Q
  have h3 := hle P
  rw [sq_abs] at h2
  unfold plaqEntry
  obtain ⟨S, hSe⟩ : ∃ S : ℝ, S = coarseCurlForm (u Q) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = linPlaqCurl (u Q) Q := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = |linPlaqCurl (u Q) P| := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by rw [hx]; exact abs_nonneg _
  rw [← hSe, ← hy] at hS h2
  rw [← hSe, ← hx] at h3
  rw [← hx]
  have hS0 : 0 ≤ S := (sq_nonneg x).trans h3
  have h4 : (c * S) ^ 2 ≤ S := (pow_le_pow_left₀ (mul_nonneg hc.le hS0) hS 2).trans h2
  have h5 : c ^ 2 * S ≤ 1 := by
    by_contra hcon
    rw [not_le] at hcon
    have hSpos : 0 < S := by
      rcases hS0.lt_or_eq with h6 | h6
      · exact h6
      · rw [← h6, mul_zero] at hcon
        linarith
    have h7 : S * 1 < S * (c ^ 2 * S) := mul_lt_mul_of_pos_left hcon hSpos
    have e : (c * S) ^ 2 = S * (c ^ 2 * S) := by ring
    rw [e] at h4
    linarith
  have h8 : (x * c) ^ 2 ≤ 1 := by
    calc (x * c) ^ 2 = c ^ 2 * x ^ 2 := by ring
      _ ≤ c ^ 2 * S := mul_le_mul_of_nonneg_left h3 (sq_nonneg c)
      _ ≤ 1 := h5
  rw [le_div_iff₀ hc]
  by_contra hcon
  rw [not_le] at hcon
  nlinarith [hcon, h8]

/-- **(3) `exists_plaqPotentials_dial`.** THE POTENTIALS OF THE PLAQUETTES EXIST AT EVERY DIAL
    WHOSE FORM IS POSITIVE ON THE CURLS: for a form above `c` times the curl form with potentials
    of the plaquettes, weights of size at most `M` and `|t| M < c`. -/
theorem exists_plaqPotentials_dial {q : (Link4D N → ℝ) → ℝ} (hq : ParaLaw q)
    (hhom : ∀ (c : ℝ) (A : Link4D N → ℝ), q (c • A) = c ^ 2 * q A) {c M : ℝ}
    (hlow : ∀ A, c * coarseCurlForm A ≤ q A) {u : Plaquette4D N → Link4D N → ℝ}
    (hu : PlaqPotentials q u) {w : Plaquette4D N → ℝ} (hw : ∀ P, |w P| ≤ M) {t : ℝ}
    (ht : |t| * M < c) :
    ∃ u' : Plaquette4D N → Link4D N → ℝ, PlaqPotentials (dialForm q w t) u' := by
  classical
  have hpos : 0 < c - |t| * M := sub_pos.mpr ht
  have hge := dialForm_ge hlow hw t
  have hnn : ∀ A, 0 ≤ dialForm q w t A := fun A ↦
    (mul_nonneg hpos.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans (hge A)
  have hpl := paraLaw_dialForm hq w t
  have hl1 : ∀ (R : Plaquette4D N) (a : ℝ) (Y : Link4D N → ℝ),
      linPlaqCurl (a • Y) R = a * linPlaqCurl Y R := fun R a Y ↦ by
    rw [linPlaqCurl_smul_field, smul_eq_mul]
  have hl2 : ∀ (R : Plaquette4D N) (a : ℝ) (Y : Link4D N → ℝ),
      w R * linPlaqCurl (a • Y) R = a * (w R * linPlaqCurl Y R) := fun R a Y ↦ by
    rw [hl1]
    ring
  have hl3 : ∀ (y : Plaquette4D N → ℝ) (a : ℝ) (Y : Link4D N → ℝ),
      ∑ R, y R * (w R * linPlaqCurl (a • Y) R) = a * ∑ R, y R * (w R * linPlaqCurl Y R) := by
    intro y a Y
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun R _ ↦ ?_
    rw [hl1]
    ring
  -- the combinations of the potentials
  obtain ⟨B, hB⟩ : ∃ B : (Plaquette4D N → ℝ) →ₗ[ℝ] (Link4D N → ℝ),
      ∀ y, B y = ∑ R, y R • (w R • u R) :=
    ⟨Fintype.linearCombination ℝ fun R ↦ w R • u R, fun _ ↦ rfl⟩
  have hpw : ∀ (R : Plaquette4D N) (Y : Link4D N → ℝ),
      polarOf q (w R • u R) Y = w R * linPlaqCurl Y R := fun R Y ↦
    polar_eq_smul hq hhom (l := fun Y ↦ linPlaqCurl Y R) (hl1 R)
      (polarOf_eq_linPlaqCurl hq hhom hu R) (w R) Y
  have hBpol : ∀ (y : Plaquette4D N → ℝ) (Y : Link4D N → ℝ),
      polarOf q (B y) Y = ∑ R, y R * (w R * linPlaqCurl Y R) := by
    intro y Y
    rw [hB]
    exact polar_eq_sum hq hhom Finset.univ (l := fun R Y ↦ w R * linPlaqCurl Y R) hl2 hpw y Y
  have hBneg : ∀ (y : Plaquette4D N → ℝ) (Y : Link4D N → ℝ),
      polarOf q ((-t) • B y) Y = -t * ∑ R, y R * (w R * linPlaqCurl Y R) := fun y Y ↦
    polar_eq_smul hq hhom (l := fun Y ↦ ∑ R, y R * (w R * linPlaqCurl Y R)) (hl3 y) (hBpol y)
      (-t) Y
  -- the finite system
  obtain ⟨L, hL⟩ : ∃ L : (Plaquette4D N → ℝ) →ₗ[ℝ] (Plaquette4D N → ℝ),
      ∀ y P, L y P = y P + t * linPlaqCurl (B y) P :=
    ⟨LinearMap.id + t • (curlMapLin ℝ N ∘ₗ B), fun _ _ ↦ rfl⟩
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    have hvP : ∀ P, linPlaqCurl ((-t) • B y) P = y P := fun P ↦ by
      have h1 := hL y P
      rw [hy] at h1
      have h2 : (0 : Plaquette4D N → ℝ) P = 0 := rfl
      rw [h2] at h1
      rw [hl1]
      linarith
    have hpolv : ∀ Y, polarOf (dialForm q w t) ((-t) • B y) Y = 0 := by
      intro Y
      have e : ∑ R, w R * ⟪linPlaqCurl ((-t) • B y) R, linPlaqCurl Y R⟫_ℝ =
          ∑ R, y R * (w R * linPlaqCurl Y R) := by
        refine Finset.sum_congr rfl fun R _ ↦ ?_
        rw [hvP R, inner_real_eq_mul]
        ring
      rw [polarOf_dialForm, hBneg, e]
      ring
    have h3 : dialForm q w t ((-t) • B y) = 0 := by
      rw [← polarOf_self hpl ((-t) • B y)]
      exact hpolv _
    have h4 := hge ((-t) • B y)
    rw [h3] at h4
    have h5 : coarseCurlForm ((-t) • B y) ≤ 0 := by
      by_contra hcon
      rw [not_le] at hcon
      exact absurd h4 (not_le.mpr (mul_pos hpos hcon))
    funext P
    have h6 : ‖linPlaqCurl ((-t) • B y) P‖ ^ 2 ≤ coarseCurlForm ((-t) • B y) :=
      Finset.single_le_sum (f := fun P ↦ ‖linPlaqCurl ((-t) • B y) P‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ P)
    have h7 : ‖linPlaqCurl ((-t) • B y) P‖ ^ 2 = 0 := le_antisymm (h6.trans h5) (sq_nonneg _)
    have h8 := norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h7)
    rw [hvP P] at h8
    exact h8
  have hsurj : Function.Surjective L := LinearMap.injective_iff_surjective.mp hinj
  choose y hy using fun Q ↦ hsurj fun P ↦ plaqEntry u P Q
  have hyP : ∀ Q P, y Q P + t * linPlaqCurl (B (y Q)) P = plaqEntry u P Q := fun Q P ↦ by
    rw [← hL, hy]
  have hpu := polarOf_eq_linPlaqCurl hq hhom hu
  obtain ⟨h, d, hh, hp⟩ := hu
  refine ⟨fun Q ↦ u Q + (-t) • B (y Q), h, fun Q ↦ linkPair (h Q) (u Q + (-t) • B (y Q)), hh,
    fun Q ↦ ?_⟩
  have hcurl : ∀ P, linPlaqCurl (u Q + (-t) • B (y Q)) P = y Q P := fun P ↦ by
    have h1 := hyP Q P
    unfold plaqEntry at h1
    rw [linPlaqCurl_add_fields, hl1]
    linarith
  refine isPotential_of_polar (q := dialForm q w t) (u := u Q + (-t) • B (y Q)) hpl hnn
    fun Y ↦ ?_
  have e : ∑ R, w R * ⟪linPlaqCurl (u Q + (-t) • B (y Q)) R, linPlaqCurl Y R⟫_ℝ =
      ∑ R, y Q R * (w R * linPlaqCurl Y R) := by
    refine Finset.sum_congr rfl fun R _ ↦ ?_
    rw [hcurl R, inner_real_eq_mul]
    ring
  have h2 : polarOf q (u Q + (-t) • B (y Q)) Y =
      linPlaqCurl Y Q + -t * ∑ R, y Q R * (w R * linPlaqCurl Y R) := by
    rw [polarOf_comm hq, polarOf_add_right hq, polarOf_comm hq Y (u Q),
      polarOf_comm hq Y ((-t) • B (y Q)), hpu, hBneg]
  rw [polarOf_dialForm, e, h2, hh]
  ring

/-! ## Section 4. The entries along the dial: continuity and the two derivatives -/

/-- **(4) `DialFamily`.** A FAMILY OF POTENTIALS OF THE PLAQUETTES ALONG THE DIAL of the weights
    `w`, `|w P| ≤ M`, over a form `q` above `c > 0` times the curl form: `U t` are potentials of
    the plaquettes under `q + t Σ_P w P |curl P|²` at every `t` with `|t| M < c`. -/
structure DialFamily (q : (Link4D N → ℝ) → ℝ) (w : Plaquette4D N → ℝ) (c M : ℝ)
    (U : ℝ → Plaquette4D N → Link4D N → ℝ) : Prop where
  /-- the parallelogram law of the form -/
  para : ParaLaw q
  /-- the form is homogeneous of the degree two -/
  hom : ∀ (a : ℝ) (A : Link4D N → ℝ), q (a • A) = a ^ 2 * q A
  /-- the constant is positive -/
  pos : 0 < c
  /-- the form is above `c` times the curl form -/
  low : ∀ A, c * coarseCurlForm A ≤ q A
  /-- the size of the weights -/
  size : ∀ P, |w P| ≤ M
  /-- the potentials at every value of the dial in the window -/
  pot : ∀ t, |t| * M < c → PlaqPotentials (dialForm q w t) (U t)

/-- **(4) `exists_dialFamily`.** Over every form above `c > 0` times the curl form with potentials
    of the plaquettes there is a family along the dial that begins at the given potentials. -/
theorem exists_dialFamily {q : (Link4D N → ℝ) → ℝ} (hq : ParaLaw q)
    (hhom : ∀ (c : ℝ) (A : Link4D N → ℝ), q (c • A) = c ^ 2 * q A) {c M : ℝ} (hc : 0 < c)
    (hlow : ∀ A, c * coarseCurlForm A ≤ q A) {u : Plaquette4D N → Link4D N → ℝ}
    (hu : PlaqPotentials q u) {w : Plaquette4D N → ℝ} (hw : ∀ P, |w P| ≤ M) :
    ∃ U : ℝ → Plaquette4D N → Link4D N → ℝ, U 0 = u ∧ DialFamily q w c M U := by
  have h : ∀ t : ℝ, ∃ u' : Plaquette4D N → Link4D N → ℝ, (t = 0 → u' = u) ∧
      (|t| * M < c → PlaqPotentials (dialForm q w t) u') := by
    intro t
    by_cases h0 : t = 0
    · refine ⟨u, fun _ ↦ rfl, fun _ ↦ ?_⟩
      rw [h0, dialForm_zero]
      exact hu
    · by_cases h1 : |t| * M < c
      · obtain ⟨u', hu'⟩ := exists_plaqPotentials_dial hq hhom hlow hu hw h1
        exact ⟨u', fun h2 ↦ absurd h2 h0, fun _ ↦ hu'⟩
      · exact ⟨u, fun _ ↦ rfl, fun h2 ↦ absurd h2 h1⟩
  choose U hU0 hU using h
  exact ⟨U, hU0 0 rfl, hq, hhom, hc, hlow, hw, hU⟩

variable {q : (Link4D N → ℝ) → ℝ} {w : Plaquette4D N → ℝ} {c M : ℝ}
  {U : ℝ → Plaquette4D N → Link4D N → ℝ}

/-- **(4) `dialFamily_abs_entry_le`.** On the half window `|t| M ≤ c / 2` every entry is at most
    `2 / c`. -/
theorem dialFamily_abs_entry_le (F : DialFamily q w c M U) {t : ℝ} (ht : |t| * M ≤ c / 2)
    (P Q : Plaquette4D N) : |plaqEntry (U t) P Q| ≤ 2 / c := by
  have hc := F.pos
  have hlow : ∀ A : Link4D N → ℝ, c / 2 * coarseCurlForm A ≤ dialForm q w t A := fun A ↦
    (mul_le_mul_of_nonneg_right (by linarith) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans
      (dialForm_ge F.low F.size t A)
  have h1 := abs_plaqEntry_le (half_pos hc) hlow (F.pot t (by linarith)) P Q
  rwa [one_div_div] at h1

/-- **(4) `dialFamily_entry_sub`.** The resolvent identity of the family. -/
theorem dialFamily_entry_sub (F : DialFamily q w c M U) {t t' : ℝ} (ht : |t| * M < c)
    (ht' : |t'| * M < c) (P Q : Plaquette4D N) :
    plaqEntry (U t') P Q = plaqEntry (U t) P Q -
      (t' - t) * ∑ R, w R * (plaqEntry (U t) P R * plaqEntry (U t') R Q) :=
  plaqEntry_dial_sub F.para F.hom (F.pot t ht) (F.pot t' ht') P Q

/-- The half window is a neighbourhood of each of its interior points. -/
theorem dialWindow_mem_nhds {c M t : ℝ} (ht : |t| * M < c / 2) :
    {s : ℝ | |s| * M < c / 2} ∈ 𝓝 t :=
  (isOpen_lt (continuous_abs.mul continuous_const) continuous_const).mem_nhds ht

/-- **(4) `dialFamily_continuousAt_entry`.** The entries are continuous along the dial. -/
theorem dialFamily_continuousAt_entry (F : DialFamily q w c M U) {t : ℝ}
    (ht : |t| * M < c / 2) (P Q : Plaquette4D N) :
    ContinuousAt (fun s ↦ plaqEntry (U s) P Q) t := by
  have hc := F.pos
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (dialWindow_mem_nhds ht)
  refine continuousAt_of_locally_lipschitz hr ((∑ R, |w R|) * (2 / c * (2 / c))) fun s hs ↦ ?_
  have hs' : |s| * M < c / 2 := hball hs
  rw [Real.dist_eq, Real.dist_eq, dialFamily_entry_sub F (t := t) (t' := s) (by linarith)
    (by linarith) P Q]
  have e : plaqEntry (U t) P Q -
      (s - t) * ∑ R, w R * (plaqEntry (U t) P R * plaqEntry (U s) R Q) - plaqEntry (U t) P Q =
      -((s - t) * ∑ R, w R * (plaqEntry (U t) P R * plaqEntry (U s) R Q)) := by ring
  rw [e, abs_neg, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right
    (abs_sum_weight_mul_le w _ _ (div_nonneg two_pos.le hc.le)
      (fun R ↦ dialFamily_abs_entry_le F ht.le P R)
      (fun R ↦ dialFamily_abs_entry_le F hs'.le R Q)) (abs_nonneg _)

/-- **(4) `entryFlow`.** The product of the entries through the weights of the dial, with the
    sign of its flow: `-Σ_R w R G (P, R) G (R, Q)`. -/
def entryFlow (w : Plaquette4D N → ℝ) (G : Plaquette4D N → Plaquette4D N → ℝ)
    (P Q : Plaquette4D N) : ℝ := -∑ R, w R * (G P R * G R Q)

/-- **(4) `entryFlowSecond`.** The derivative of `entryFlow` along the flow. -/
def entryFlowSecond (w : Plaquette4D N → ℝ) (G : Plaquette4D N → Plaquette4D N → ℝ)
    (P Q : Plaquette4D N) : ℝ :=
  -∑ R, w R * (entryFlow w G P R * G R Q + G P R * entryFlow w G R Q)

/-- **(4) `dialFamily_hasDerivAt_entry`.** THE FLOW OF THE ENTRIES ALONG THE DIAL:
    `d E (P, Q) / dt = -Σ_R w R E (P, R) E (R, Q)`. -/
theorem dialFamily_hasDerivAt_entry (F : DialFamily q w c M U) {t : ℝ} (ht : |t| * M < c / 2)
    (P Q : Plaquette4D N) :
    HasDerivAt (fun s ↦ plaqEntry (U s) P Q) (entryFlow w (plaqEntry (U t)) P Q) t := by
  have hc := F.pos
  have hφ : ContinuousAt
      (fun s ↦ -∑ R, w R * (plaqEntry (U t) P R * plaqEntry (U s) R Q)) t := by
    refine ContinuousAt.neg ?_
    refine tendsto_finsetSum _ fun R _ ↦ ?_
    exact continuousAt_const.mul
      (continuousAt_const.mul (dialFamily_continuousAt_entry F ht R Q))
  rw [hasDerivAt_iff_tendsto_slope]
  refine Filter.Tendsto.congr' ?_ (hφ.tendsto.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (dialWindow_mem_nhds ht)]
    with s hs hsw
  have hsw' : |s| * M < c / 2 := hsw
  have hne : s - t ≠ 0 := sub_ne_zero.mpr hs
  rw [slope_def_field, eq_div_iff hne, dialFamily_entry_sub F (t := t) (t' := s) (by linarith)
    (by linarith) P Q]
  ring

/-- **(4) `dialFamily_hasDerivAt_entryFlow`.** The second derivative of the entries along the
    dial. -/
theorem dialFamily_hasDerivAt_entryFlow (F : DialFamily q w c M U) {t : ℝ}
    (ht : |t| * M < c / 2) (P Q : Plaquette4D N) :
    HasDerivAt (fun s ↦ entryFlow w (plaqEntry (U s)) P Q)
      (entryFlowSecond w (plaqEntry (U t)) P Q) t := by
  have h : HasDerivAt (fun s ↦ ∑ R, w R * (plaqEntry (U s) P R * plaqEntry (U s) R Q))
      (∑ R, w R * (entryFlow w (plaqEntry (U t)) P R * plaqEntry (U t) R Q +
        plaqEntry (U t) P R * entryFlow w (plaqEntry (U t)) R Q)) t :=
    HasDerivAt.fun_sum fun R _ ↦ HasDerivAt.const_mul (w R)
      (HasDerivAt.mul (dialFamily_hasDerivAt_entry F ht P R)
        (dialFamily_hasDerivAt_entry F ht R Q))
  exact h.neg

end Entries

/-! ## Section 5. The pair value along the dial and its slope, the triangle -/

section Values

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- **(5) `pairValue`.** THE PAIR VALUE of two families `a`, `b` of couplings at the entries `G`:
    `Σ_Q Σ_P a Q b P G (Q, P)²`. -/
def pairValue (a b : Plaquette4D N → ℝ) (G : Plaquette4D N → Plaquette4D N → ℝ) : ℝ :=
  ∑ Q, ∑ P, a Q * b P * G Q P ^ 2

/-- **(5) `triangleValue`.** THE TRIANGLE of three families `a`, `b`, `w` of couplings at the
    entries `G`: `Σ_Q Σ_P Σ_R a Q b P w R G (Q, P) G (Q, R) G (R, P)`. -/
def triangleValue (a b w : Plaquette4D N → ℝ) (G : Plaquette4D N → Plaquette4D N → ℝ) : ℝ :=
  ∑ Q, ∑ P, ∑ R, a Q * b P * w R * (G Q P * G Q R * G R P)

/-- **(5) `pairSecond`.** The second derivative of the pair value along the flow of the
    entries. -/
def pairSecond (a b w : Plaquette4D N → ℝ) (G : Plaquette4D N → Plaquette4D N → ℝ) : ℝ :=
  ∑ Q, ∑ P, a Q * b P *
    (2 * (entryFlow w G Q P * entryFlow w G Q P + G Q P * entryFlowSecond w G Q P))

/-- **(5) `neg_two_mul_triangleValue`.** Minus twice the triangle in the flow of the entries. -/
theorem neg_two_mul_triangleValue (a b w : Plaquette4D N → ℝ)
    (G : Plaquette4D N → Plaquette4D N → ℝ) :
    -2 * triangleValue a b w G =
      ∑ Q, ∑ P, a Q * b P * (2 * (G Q P * entryFlow w G Q P)) := by
  unfold triangleValue
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun Q _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  unfold entryFlow
  have e : a Q * b P * (2 * (G Q P * -∑ R, w R * (G Q R * G R P))) =
      -2 * (a Q * b P * G Q P) * ∑ R, w R * (G Q R * G R P) := by ring
  rw [e, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun R _ ↦ ?_
  ring

/-- **(5) `abs_entryFlow_le`.** The size of the flow for entries of size at most `g`. -/
theorem abs_entryFlow_le (w : Plaquette4D N → ℝ) {G : Plaquette4D N → Plaquette4D N → ℝ} {g : ℝ}
    (hg : 0 ≤ g) (hG : ∀ P Q, |G P Q| ≤ g) (P Q : Plaquette4D N) :
    |entryFlow w G P Q| ≤ (∑ R, |w R|) * (g * g) := by
  unfold entryFlow
  rw [abs_neg]
  exact abs_sum_weight_mul_le w _ _ hg (fun R ↦ hG P R) (fun R ↦ hG R Q)

/-- **(5) `abs_entryFlowSecond_le`.** The size of the second derivative of an entry. -/
theorem abs_entryFlowSecond_le (w : Plaquette4D N → ℝ)
    {G : Plaquette4D N → Plaquette4D N → ℝ} {g : ℝ} (hg : 0 ≤ g) (hG : ∀ P Q, |G P Q| ≤ g)
    (P Q : Plaquette4D N) :
    |entryFlowSecond w G P Q| ≤ 2 * ((∑ R, |w R|) ^ 2 * g ^ 3) := by
  have hW : 0 ≤ ∑ R, |w R| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hf := abs_entryFlow_le w hg hG
  have hf0 : 0 ≤ (∑ R, |w R|) * (g * g) := mul_nonneg hW (mul_nonneg hg hg)
  have e : entryFlowSecond w G P Q = -(∑ R, w R * (entryFlow w G P R * G R Q) +
      ∑ R, w R * (G P R * entryFlow w G R Q)) := by
    unfold entryFlowSecond
    rw [← Finset.sum_add_distrib]
    exact congrArg Neg.neg (Finset.sum_congr rfl fun R _ ↦ mul_add _ _ _)
  rw [e, abs_neg]
  refine (abs_add_le _ _).trans ?_
  have h1 := abs_sum_weight_mul_le w (fun R ↦ entryFlow w G P R) (fun R ↦ G R Q) hf0
    (fun R ↦ hf P R) (fun R ↦ hG R Q)
  have h2 := abs_sum_weight_mul_le w (fun R ↦ G P R) (fun R ↦ entryFlow w G R Q) hg
    (fun R ↦ hG P R) (fun R ↦ hf R Q)
  refine (add_le_add h1 h2).trans (le_of_eq ?_)
  ring

/-- **(5) `abs_pairSecond_le`.** The second derivative of the pair value for entries of size at
    most `g`: at most `6 (Σ |a|) (Σ |b|) (Σ |w|)² g⁴`. -/
theorem abs_pairSecond_le (a b w : Plaquette4D N → ℝ) {G : Plaquette4D N → Plaquette4D N → ℝ}
    {g : ℝ} (hg : 0 ≤ g) (hG : ∀ P Q, |G P Q| ≤ g) :
    |pairSecond a b w G| ≤
      (∑ Q, |a Q|) * (∑ P, |b P|) * (6 * ((∑ R, |w R|) ^ 2 * g ^ 4)) := by
  have hf := abs_entryFlow_le w hg hG
  have hs := abs_entryFlowSecond_le w hg hG
  obtain ⟨W, hWe⟩ : ∃ W : ℝ, W = ∑ R, |w R| := ⟨_, rfl⟩
  have hW : 0 ≤ W := by
    rw [hWe]
    exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  simp only [← hWe] at hf hs ⊢
  have hterm : ∀ Q P, |a Q * b P *
      (2 * (entryFlow w G Q P * entryFlow w G Q P + G Q P * entryFlowSecond w G Q P))| ≤
      |a Q| * |b P| * (6 * (W ^ 2 * g ^ 4)) := by
    intro Q P
    rw [abs_mul, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    have h1 : |entryFlow w G Q P * entryFlow w G Q P| ≤ W * (g * g) * (W * (g * g)) := by
      rw [abs_mul]
      exact mul_le_mul (hf Q P) (hf Q P) (abs_nonneg _) (mul_nonneg hW (mul_nonneg hg hg))
    have h2 : |G Q P * entryFlowSecond w G Q P| ≤ g * (2 * (W ^ 2 * g ^ 3)) := by
      rw [abs_mul]
      exact mul_le_mul (hG Q P) (hs Q P) (abs_nonneg _) hg
    have h3 := (abs_add_le (entryFlow w G Q P * entryFlow w G Q P)
      (G Q P * entryFlowSecond w G Q P)).trans (add_le_add h1 h2)
    rw [abs_mul, abs_two]
    refine (mul_le_mul_of_nonneg_left h3 two_pos.le).trans (le_of_eq ?_)
    ring
  have e : ∑ Q, ∑ P, |a Q| * |b P| * (6 * (W ^ 2 * g ^ 4)) =
      (∑ Q, |a Q|) * (∑ P, |b P|) * (6 * (W ^ 2 * g ^ 4)) := by
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun Q _ ↦ (Finset.sum_mul _ _ _).symm
  rw [← e]
  unfold pairSecond
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun Q _ ↦ ?_)
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun P _ ↦ hterm Q P)

variable {q : (Link4D N → ℝ) → ℝ} {w : Plaquette4D N → ℝ} {c M : ℝ}
  {U : ℝ → Plaquette4D N → Link4D N → ℝ}

/-- **(5) `dialFamily_hasDerivAt_pairValue`.** THE SLOPE OF THE PAIR VALUE ALONG THE DIAL IS MINUS
    TWICE THE TRIANGLE of the two families with the weights of the dial. -/
theorem dialFamily_hasDerivAt_pairValue (F : DialFamily q w c M U) {t : ℝ}
    (ht : |t| * M < c / 2) (a b : Plaquette4D N → ℝ) :
    HasDerivAt (fun s ↦ pairValue a b (plaqEntry (U s)))
      (-2 * triangleValue a b w (plaqEntry (U t))) t := by
  have e : (fun s ↦ pairValue a b (plaqEntry (U s))) =
      fun s ↦ ∑ Q, ∑ P, a Q * b P * (plaqEntry (U s) Q P * plaqEntry (U s) Q P) := by
    funext s
    unfold pairValue
    simp only [pow_two]
  rw [neg_two_mul_triangleValue, e]
  refine HasDerivAt.fun_sum fun Q _ ↦ HasDerivAt.fun_sum fun P _ ↦
    HasDerivAt.const_mul (a Q * b P) ?_
  have h := HasDerivAt.mul (dialFamily_hasDerivAt_entry F ht Q P)
    (dialFamily_hasDerivAt_entry F ht Q P)
  refine HasDerivAt.congr_deriv h ?_
  ring

/-- **(5) `dialFamily_hasDerivAt_triangleValue`.** The second derivative of the pair value along
    the dial. -/
theorem dialFamily_hasDerivAt_triangleValue (F : DialFamily q w c M U) {t : ℝ}
    (ht : |t| * M < c / 2) (a b : Plaquette4D N → ℝ) :
    HasDerivAt (fun s ↦ -2 * triangleValue a b w (plaqEntry (U s)))
      (pairSecond a b w (plaqEntry (U t))) t := by
  have e : (fun s ↦ -2 * triangleValue a b w (plaqEntry (U s))) = fun s ↦
      ∑ Q, ∑ P, a Q * b P *
        (2 * (plaqEntry (U s) Q P * entryFlow w (plaqEntry (U s)) Q P)) :=
    funext fun s ↦ neg_two_mul_triangleValue a b w _
  rw [e]
  unfold pairSecond
  refine HasDerivAt.fun_sum fun Q _ ↦ HasDerivAt.fun_sum fun P _ ↦
    HasDerivAt.const_mul (a Q * b P) (HasDerivAt.const_mul 2 ?_)
  exact HasDerivAt.mul (dialFamily_hasDerivAt_entry F ht Q P)
    (dialFamily_hasDerivAt_entryFlow F ht Q P)

/-- **(5) `sum_abs_couplings_le`.** The sum of the sizes of couplings that vanish off a set of
    plaquettes. -/
theorem sum_abs_couplings_le {P : Finset (Plaquette4D N)} {v : Plaquette4D N → ℝ} {V₀ : ℝ}
    (h0 : ∀ p ∉ P, v p = 0) (hv : ∀ p, |v p| ≤ V₀) : ∑ p, |v p| ≤ (P.card : ℝ) * V₀ := by
  have e : ∑ p, |v p| = ∑ p ∈ P, |v p| :=
    (Finset.sum_subset (Finset.subset_univ P) fun p _ hp ↦ by rw [h0 p hp, abs_zero]).symm
  rw [e]
  exact (Finset.sum_le_card_nsmul P _ V₀ fun p _ ↦ hv p).trans (le_of_eq (nsmul_eq_mul _ _))

end Values

/-! ## Section 6. The third cumulant of three actions under a weight whose pairs follow the pair
value along the dial -/

section Law

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **(6) `abs_expCum3_add_triangle_le`.** THE THIRD CUMULANT OF THREE ACTIONS IS THE TRIANGLE OF
    THE POTENTIALS. Let `exp S` be a weight with `E exp (θ (s 1 - s (U_p))) ≤ K` at the `n`
    plaquettes of `P`, `v₀`, `v₁`, `w` couplings that vanish off `P`, `|v₀|, |v₁| ≤ V₀`,
    `|w| ≤ M`; `U` a family of potentials along the dial of `w` over a form `q` above `c` times
    the curl form; `κ > 0`, `h > 0`, `2 h M n ≤ θ`, `4 h M < c κ`. If the covariance of the
    actions with the couplings `v₀`, `v₁` is within `ε` of `2 D / κ²` times the pair value at the
    dial `0` under `exp S` and at the dial `2 h / κ` under `exp (S + h couplingAction w)`, then
    the third cumulant of the three actions under `exp S` is `-8 D / κ³` times the triangle at
    the dial `0`, within

        2 ε / h + 2 h (8 K n V₀ / θ)² (8 K n M / θ)² + 384 D (n V₀)² (n M)² h / (c κ)⁴. -/
theorem abs_expCum3_add_triangle_le {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {S : (Link4D N → G) → ℝ} (hS : Continuous S) {s : G → ℝ} (hs : Continuous s)
    (hs1 : ∀ u, s u ≤ s 1) {P : Finset (Plaquette4D N)} (hP : P.Nonempty) {θ K : ℝ}
    (hθ : 0 < θ) (hK1 : 1 ≤ K)
    (hK : ∀ p ∈ P, expMean G S
      (fun V ↦ Real.exp (θ * (s 1 - s (plaquetteHolonomy4D V p)))) ≤ K)
    {v₀ v₁ w : Plaquette4D N → ℝ} (h₀0 : ∀ p ∉ P, v₀ p = 0) (h₁0 : ∀ p ∉ P, v₁ p = 0)
    (hw0 : ∀ p ∉ P, w p = 0) {V₀ M : ℝ} (hV₀ : 0 < V₀) (hM : 0 < M)
    (hv₀ : ∀ p, |v₀ p| ≤ V₀) (hv₁ : ∀ p, |v₁ p| ≤ V₀) {q : (Link4D N → ℝ) → ℝ} {c : ℝ}
    {U : ℝ → Plaquette4D N → Link4D N → ℝ} (F : DialFamily q w c M U) {D κ h ε : ℝ}
    (hD : 0 ≤ D) (hκ : 0 < κ) (hh : 0 < h) (hhθ : 2 * h * M * (P.card : ℝ) ≤ θ)
    (hhκ : 4 * h * M < c * κ)
    (l₀ : |expCov G S (couplingAction s v₀) (couplingAction s v₁) -
      2 * D / κ ^ 2 * pairValue v₀ v₁ (plaqEntry (U 0))| ≤ ε)
    (l₁ : |expCov G (fun V ↦ S V + h * couplingAction s w V) (couplingAction s v₀)
      (couplingAction s v₁) - 2 * D / κ ^ 2 * pairValue v₀ v₁ (plaqEntry (U (2 * h / κ)))| ≤ ε) :
    |expCum3 G S (couplingAction s v₀) (couplingAction s v₁) (couplingAction s w) +
        8 * D / κ ^ 3 * triangleValue v₀ v₁ w (plaqEntry (U 0))| ≤
      2 * ε / h + 2 * h * ((8 * K * (P.card : ℝ) * V₀ / θ) * (8 * K * (P.card : ℝ) * V₀ / θ) *
        (8 * K * (P.card : ℝ) * M / θ) ^ 2) +
        384 * D * (((P.card : ℝ) * V₀) ^ 2 * ((P.card : ℝ) * M) ^ 2) * h / (c * κ) ^ 4 := by
  have hc := F.pos
  have hn : (0 : ℝ) < (P.card : ℝ) := Nat.cast_pos.mpr hP.card_pos
  have hin : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ 2 * y / κ) (2 / κ) x := fun x ↦ by
    have h1 := ((hasDerivAt_id x).const_mul 2).div_const κ
    simpa using h1
  have hwin : ∀ x ∈ Set.Icc 0 h, |2 * x / κ| * M < c / 2 := by
    intro x hx
    have h1 : 0 ≤ 2 * x / κ := div_nonneg (mul_nonneg two_pos.le hx.1) hκ.le
    rw [abs_of_nonneg h1, div_mul_eq_mul_div, div_lt_iff₀ hκ]
    have h2 : x * M ≤ h * M := mul_le_mul_of_nonneg_right hx.2 hM.le
    nlinarith [h2, hhκ]
  have hg4 : (0 : ℝ) ≤ 2 / c := div_nonneg two_pos.le hc.le
  have hκ2 : 0 < κ ^ 2 := pow_pos hκ 2
  have hA := sum_abs_couplings_le h₀0 hv₀
  have hB := sum_abs_couplings_le h₁0 hv₁
  have hW := sum_abs_couplings_le hw0 F.size
  have hA0 : 0 ≤ ∑ p, |v₀ p| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hB0 : 0 ≤ ∑ p, |v₁ p| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hW0 : 0 ≤ ∑ p, |w p| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  -- the pair value along the dial and its two derivatives
  have d₁ : ∀ x ∈ Set.Icc 0 h, HasDerivAt
      (fun y ↦ 2 * D / κ ^ 2 * pairValue v₀ v₁ (plaqEntry (U (2 * y / κ))))
      (2 * D / κ ^ 2 * (-2 * triangleValue v₀ v₁ w (plaqEntry (U (2 * x / κ))) * (2 / κ)))
      x := fun x hx ↦
    HasDerivAt.const_mul _ (HasDerivAt.comp (h₂ := fun t ↦ pairValue v₀ v₁ (plaqEntry (U t)))
      (h := fun y : ℝ ↦ 2 * y / κ) x (dialFamily_hasDerivAt_pairValue F (hwin x hx) v₀ v₁)
      (hin x))
  have d₂ : ∀ x ∈ Set.Icc 0 h, HasDerivAt
      (fun y ↦ 2 * D / κ ^ 2 *
        (-2 * triangleValue v₀ v₁ w (plaqEntry (U (2 * y / κ))) * (2 / κ)))
      (2 * D / κ ^ 2 * (pairSecond v₀ v₁ w (plaqEntry (U (2 * x / κ))) * (2 / κ) * (2 / κ)))
      x := fun x hx ↦
    HasDerivAt.const_mul _ (HasDerivAt.mul_const
      (HasDerivAt.comp (h₂ := fun t ↦ -2 * triangleValue v₀ v₁ w (plaqEntry (U t)))
        (h := fun y : ℝ ↦ 2 * y / κ) x
        (dialFamily_hasDerivAt_triangleValue F (hwin x hx) v₀ v₁) (hin x)) (2 / κ))
  have hbound : ∀ x ∈ Set.Icc 0 h,
      |2 * D / κ ^ 2 * (pairSecond v₀ v₁ w (plaqEntry (U (2 * x / κ))) * (2 / κ) * (2 / κ))| ≤
      768 * D * (((P.card : ℝ) * V₀) ^ 2 * ((P.card : ℝ) * M) ^ 2) / (c * κ) ^ 4 := by
    intro x hx
    have h1 := abs_pairSecond_le v₀ v₁ w hg4
      (fun P Q ↦ dialFamily_abs_entry_le F (hwin x hx).le P Q)
    have h2 : (∑ p, |v₀ p|) * (∑ p, |v₁ p|) * (6 * ((∑ p, |w p|) ^ 2 * (2 / c) ^ 4)) ≤
        ((P.card : ℝ) * V₀) * ((P.card : ℝ) * V₀) *
          (6 * (((P.card : ℝ) * M) ^ 2 * (2 / c) ^ 4)) := by
      refine mul_le_mul (mul_le_mul hA hB hB0 (mul_nonneg hn.le hV₀.le)) ?_ ?_ ?_
      · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ hW0 hW 2) (pow_nonneg hg4 4)) (by norm_num)
      · exact mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (pow_nonneg hg4 4))
      · exact mul_nonneg (mul_nonneg hn.le hV₀.le) (mul_nonneg hn.le hV₀.le)
    have e1 : 2 * D / κ ^ 2 *
        (pairSecond v₀ v₁ w (plaqEntry (U (2 * x / κ))) * (2 / κ) * (2 / κ)) =
        2 * D / κ ^ 2 * (2 / κ) ^ 2 * pairSecond v₀ v₁ w (plaqEntry (U (2 * x / κ))) := by ring
    have h3 : 0 ≤ 2 * D / κ ^ 2 * (2 / κ) ^ 2 :=
      mul_nonneg (div_nonneg (mul_nonneg two_pos.le hD) hκ2.le) (sq_nonneg _)
    rw [e1, abs_mul, abs_of_nonneg h3]
    refine (mul_le_mul_of_nonneg_left (h1.trans h2) h3).trans (le_of_eq ?_)
    have hc' : c ≠ 0 := hc.ne'
    have hκ' : κ ≠ 0 := hκ.ne'
    field_simp
    ring
  have hmain := abs_expCum3_couplings_sub_deriv_le hS hs hs1 hP hθ hK1 hK h₀0 h₁0 hw0 hV₀ hM
    hv₀ hv₁ F.size hh hhθ
    (g := fun y ↦ 2 * D / κ ^ 2 * pairValue v₀ v₁ (plaqEntry (U (2 * y / κ)))) d₁ d₂ hbound
    (by
      have e0 : 2 * (0 : ℝ) / κ = 0 := by rw [mul_zero, zero_div]
      simp only [e0]
      exact l₀) l₁
  have e0 : 2 * (0 : ℝ) / κ = 0 := by rw [mul_zero, zero_div]
  simp only [e0] at hmain
  have e2 : expCum3 G S (couplingAction s v₀) (couplingAction s v₁) (couplingAction s w) -
      2 * D / κ ^ 2 * (-2 * triangleValue v₀ v₁ w (plaqEntry (U 0)) * (2 / κ)) =
      expCum3 G S (couplingAction s v₀) (couplingAction s v₁) (couplingAction s w) +
        8 * D / κ ^ 3 * triangleValue v₀ v₁ w (plaqEntry (U 0)) := by
    have hκ' : κ ≠ 0 := hκ.ne'
    field_simp
    ring
  rw [e2] at hmain
  refine hmain.trans (le_of_eq ?_)
  ring

/-- **(6) `exists_dial_third_cumulant_law`.** THE LAW OF THE THIRD CUMULANT FROM THE LAW OF THE
    PAIR ALONG THE DIAL, WITH NUMBERS THAT HOLD NO STIFFNESS AND NO BOX. For `K ≥ 1`, `c`, `c₁`,
    `V₀`, `M` positive, `D ≥ 0`, `n ≥ 1` and every `η > 0` there are `δ > 0` and `ε₀ > 0` such
    that on every box, under every weight `exp S`, at every `κ > 0`: if the deficits of the `n`
    plaquettes of `P` have the exponential moment `K` at the rate `c₁ κ`, and `κ²` times the
    covariance of the actions with the couplings `v₀`, `v₁` is within `ε₀` of `2 D` times the
    pair value, under `exp S` at the dial `0` and under `exp (S + δ κ couplingAction w)` at the
    dial `2 δ`, then `κ³` times the third cumulant of the three actions under `exp S` is within
    `η` of `-8 D` times the triangle at the dial `0`. -/
theorem exists_dial_third_cumulant_law {K c c₁ D V₀ M η : ℝ} {n : ℕ} (hK1 : 1 ≤ K) (hc : 0 < c)
    (hc₁ : 0 < c₁) (hD : 0 ≤ D) (hV₀ : 0 < V₀) (hM : 0 < M) (hn : 0 < n) (hη : 0 < η) :
    ∃ δ ε₀ : ℝ, 0 < δ ∧ 0 < ε₀ ∧ ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
      (S : (Link4D N → G) → ℝ) (s : G → ℝ) (P : Finset (Plaquette4D N))
      (v₀ v₁ w : Plaquette4D N → ℝ) (q : (Link4D N → ℝ) → ℝ)
      (U : ℝ → Plaquette4D N → Link4D N → ℝ) (κ : ℝ), Continuous S → Continuous s →
      (∀ u, s u ≤ s 1) → P.card = n → (∀ p ∉ P, v₀ p = 0) → (∀ p ∉ P, v₁ p = 0) →
      (∀ p ∉ P, w p = 0) → (∀ p, |v₀ p| ≤ V₀) → (∀ p, |v₁ p| ≤ V₀) → DialFamily q w c M U →
      0 < κ →
      (∀ p ∈ P, expMean G S
        (fun V ↦ Real.exp (c₁ * κ * (s 1 - s (plaquetteHolonomy4D V p)))) ≤ K) →
      |κ ^ 2 * expCov G S (couplingAction s v₀) (couplingAction s v₁) -
        2 * D * pairValue v₀ v₁ (plaqEntry (U 0))| ≤ ε₀ →
      |κ ^ 2 * expCov G (fun V ↦ S V + δ * κ * couplingAction s w V) (couplingAction s v₀)
          (couplingAction s v₁) - 2 * D * pairValue v₀ v₁ (plaqEntry (U (2 * δ)))| ≤ ε₀ →
      |κ ^ 3 * expCum3 G S (couplingAction s v₀) (couplingAction s v₁) (couplingAction s w) +
        8 * D * triangleValue v₀ v₁ w (plaqEntry (U 0))| ≤ η := by
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hK0 : 0 < K := lt_of_lt_of_le one_pos hK1
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 2 * ((8 * K * (n : ℝ) * V₀ / c₁) * (8 * K * (n : ℝ) * V₀ / c₁) *
      (8 * K * (n : ℝ) * M / c₁) ^ 2) +
      384 * D * (((n : ℝ) * V₀) ^ 2 * ((n : ℝ) * M) ^ 2) / c ^ 4 := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by
    rw [hC]
    positivity
  obtain ⟨δ, hδe⟩ : ∃ δ : ℝ, δ = min (c / (8 * M)) (min (c₁ / (2 * M * (n : ℝ)))
      (η / (2 * (C + 1)))) := ⟨_, rfl⟩
  have hδ : 0 < δ := by
    rw [hδe]
    refine lt_min (div_pos hc (mul_pos (by norm_num) hM)) (lt_min ?_ ?_)
    · exact div_pos hc₁ (mul_pos (mul_pos two_pos hM) hn')
    · exact div_pos hη (mul_pos two_pos (by linarith))
  have hδ1 : δ * (8 * M) ≤ c := by
    have h1 : δ ≤ c / (8 * M) := by rw [hδe]; exact min_le_left _ _
    rwa [le_div_iff₀ (mul_pos (by norm_num) hM)] at h1
  have hδ2 : δ * (2 * M * (n : ℝ)) ≤ c₁ := by
    have h1 : δ ≤ c₁ / (2 * M * (n : ℝ)) := by
      rw [hδe]
      exact (min_le_right _ _).trans (min_le_left _ _)
    rwa [le_div_iff₀ (mul_pos (mul_pos two_pos hM) hn')] at h1
  have hδ3 : δ * (2 * (C + 1)) ≤ η := by
    have h1 : δ ≤ η / (2 * (C + 1)) := by
      rw [hδe]
      exact (min_le_right _ _).trans (min_le_right _ _)
    rwa [le_div_iff₀ (mul_pos two_pos (by linarith))] at h1
  refine ⟨δ, η * δ / 4, hδ, by positivity, ?_⟩
  intro N _ S s P v₀ v₁ w q U κ hS hs hs1 hPn h₀0 h₁0 hw0 hv₀ hv₁ F hκ hK l₀ l₁
  have hP : P.Nonempty := Finset.card_pos.mp (by rw [hPn]; exact hn)
  have hκ' : κ ≠ 0 := hκ.ne'
  have hκ2 : 0 < κ ^ 2 := pow_pos hκ 2
  have hκ3 : 0 < κ ^ 3 := pow_pos hκ 3
  have hscale : ∀ X Y : ℝ, |κ ^ 2 * X - 2 * D * Y| ≤ η * δ / 4 →
      |X - 2 * D / κ ^ 2 * Y| ≤ η * δ / 4 / κ ^ 2 := by
    intro X Y hXY
    have e : X - 2 * D / κ ^ 2 * Y = (κ ^ 2 * X - 2 * D * Y) / κ ^ 2 := by
      field_simp
    rw [e, abs_div, abs_of_pos hκ2]
    exact div_le_div_of_nonneg_right hXY hκ2.le
  have hdial : 2 * (δ * κ) / κ = 2 * δ := by
    field_simp
  have h1 := abs_expCum3_add_triangle_le hS hs hs1 hP (mul_pos hc₁ hκ) hK1 hK h₀0 h₁0 hw0 hV₀ hM
    hv₀ hv₁ F hD hκ (mul_pos hδ hκ)
    (by
      rw [hPn]
      calc 2 * (δ * κ) * M * (n : ℝ) = δ * (2 * M * (n : ℝ)) * κ := by ring
        _ ≤ c₁ * κ := mul_le_mul_of_nonneg_right hδ2 hκ.le)
    (by
      have h2 : δ * (8 * M) * κ ≤ c * κ := mul_le_mul_of_nonneg_right hδ1 hκ.le
      have h3 : 0 < δ * M * κ := mul_pos (mul_pos hδ hM) hκ
      have e : 4 * (δ * κ) * M = δ * (8 * M) * κ - 4 * (δ * M * κ) := by ring
      rw [e]
      linarith)
    (hscale _ _ l₀) (by rw [hdial]; exact hscale _ _ l₁)
  rw [hPn] at h1
  have e1 : κ ^ 3 * expCum3 G S (couplingAction s v₀) (couplingAction s v₁) (couplingAction s w) +
      8 * D * triangleValue v₀ v₁ w (plaqEntry (U 0)) =
      κ ^ 3 * (expCum3 G S (couplingAction s v₀) (couplingAction s v₁) (couplingAction s w) +
        8 * D / κ ^ 3 * triangleValue v₀ v₁ w (plaqEntry (U 0))) := by
    field_simp
  rw [e1, abs_mul, abs_of_pos hκ3]
  refine (mul_le_mul_of_nonneg_left h1 hκ3.le).trans ?_
  have e2 : κ ^ 3 * (2 * (η * δ / 4 / κ ^ 2) / (δ * κ) + 2 * (δ * κ) *
        ((8 * K * (n : ℝ) * V₀ / (c₁ * κ)) * (8 * K * (n : ℝ) * V₀ / (c₁ * κ)) *
          (8 * K * (n : ℝ) * M / (c₁ * κ)) ^ 2) +
        384 * D * (((n : ℝ) * V₀) ^ 2 * ((n : ℝ) * M) ^ 2) * (δ * κ) / (c * κ) ^ 4) =
      η / 2 + δ * C := by
    have hδ' : δ ≠ 0 := hδ.ne'
    have hc' : c ≠ 0 := hc.ne'
    have hc₁' : c₁ ≠ 0 := hc₁.ne'
    rw [hC]
    field_simp
    ring
  rw [e2]
  have h4 : δ * C ≤ η / 2 := by
    have e3 : δ * (2 * (C + 1)) = 2 * (δ * C) + 2 * δ := by ring
    rw [e3] at hδ3
    linarith
  linarith

end Law

/-! ## Section 7. The form of `J` block steps at every depth -/

section Steps

/-- **(7) `exists_plaqPotentials_iterBlockSchurForm4D`.** The potentials of the plaquettes under
    the form of `J` block steps, at every depth and on every box. -/
theorem exists_plaqPotentials_iterBlockSchurForm4D {aSeq : ℕ → ℝ} (ha : ∀ k, 0 < aSeq k)
    (J : ℕ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    ∃ u : Plaquette4D N → Link4D N → ℝ, PlaqPotentials (iterBlockSchurForm4D ℝ aSeq J N) u := by
  classical
  have h : ∀ Q : Plaquette4D N, ∃ (h u : Link4D N → ℝ) (d : ℝ),
      (∀ Y, linkPair h Y = linPlaqCurl Y Q) ∧
        IsPotential (iterBlockSchurForm4D ℝ aSeq J N) h u d := by
    intro Q
    obtain ⟨h, u, d, hh, -, hp⟩ :=
      exists_potential_of_curl_observable (E := ℝ) ha J N (Pi.single Q (1 : ℝ))
    refine ⟨h, u, d, fun Y ↦ ?_, hp⟩
    rw [hh]
    unfold platePair
    rw [Finset.sum_eq_single Q]
    · rw [Pi.single_eq_same, inner_real_eq_mul, one_mul]
    · intro P _ hP
      rw [Pi.single_eq_of_ne hP, inner_zero_left]
    · intro hQ
      exact absurd (Finset.mem_univ Q) hQ
  choose h u d hh hp using h
  exact ⟨u, h, d, hh, hp⟩

/-- **(7) `dialRate`.** The constant of the lower bound of the form of `J` block steps by the curl
    form, for sharpnesses between `amin` and `amax`: it holds no depth. -/
def dialRate (amin amax : ℝ) : ℝ := min (1 / 4) (19 * amin / (1728 * (1 + 21066 * amax)))

/-- **(7) `exists_dialFamily_iterBlockSchurForm4D`.** AT EVERY DEPTH AND ON EVERY BOX the form of
    `J` block steps with sharpnesses between `amin > 0` and `amax` has a family of potentials
    along the dial of every family of couplings, with the constant `dialRate amin amax > 0`. -/
theorem exists_dialFamily_iterBlockSchurForm4D {aSeq : ℕ → ℝ} {amin amax : ℝ}
    (hamin : 0 < amin) (ha : ∀ k, amin ≤ aSeq k) (ha' : ∀ k, aSeq k ≤ amax) (J : ℕ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] {w : Plaquette4D N → ℝ} {M : ℝ}
    (hw : ∀ P, |w P| ≤ M) :
    0 < dialRate amin amax ∧ ∃ U : ℝ → Plaquette4D N → Link4D N → ℝ,
      DialFamily (iterBlockSchurForm4D ℝ aSeq J N) w (dialRate amin amax) M U := by
  have hamax : 0 < amax := hamin.trans_le ((ha 0).trans (ha' 0))
  have ha0 : ∀ k, 0 < aSeq k := fun k ↦ hamin.trans_le (ha k)
  have ht : 0 < 21066 * amax := mul_pos (by norm_num) hamax
  have h1t : 0 < 1 + 21066 * amax := by linarith
  have hhalf : 10533 * amax / (21066 * amax) = 1 / 2 := by
    rw [mul_div_mul_right _ _ hamax.ne']
    norm_num
  have hpos : 0 < dialRate amin amax :=
    lt_min (by norm_num) (div_pos (mul_pos (by norm_num) hamin) (mul_pos (by norm_num) h1t))
  refine ⟨hpos, ?_⟩
  have hrate : dialRate amin amax = min ((1 - 10533 * amax / (21066 * amax)) / 2)
      (amin * (1 - 17 / 36) / (1 + 21066 * amax) / 48) := by
    unfold dialRate
    rw [hhalf]
    congr 1
    · norm_num
    · field_simp
      norm_num
  obtain ⟨u, hu⟩ := exists_plaqPotentials_iterBlockSchurForm4D ha0 J N
  have hprops := iterBlockSchurForm4D_nonneg_gauge_inv_and_upper_le (E := ℝ)
    (fun k ↦ (ha0 k).le) J N
  have hlow : ∀ Y : Link4D N → ℝ,
      dialRate amin amax * coarseCurlForm Y ≤ iterBlockSchurForm4D ℝ aSeq J N Y := by
    intro Y
    rw [hrate]
    exact iterBlockSchurForm4D_ge_curl (E := ℝ) (b := 17 / 36) (θ := 1 / 2) (Mc := 10533)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun M _ ↦ stapContracts_real (fun _ ↦ rfl)) hamin ha ha' ht
      (by rw [hhalf]; norm_num) J N Y
  obtain ⟨U, -, hU⟩ := exists_dialFamily (paraLaw_iterBlockSchurForm4D (fun k ↦ (ha0 k).le) J N)
    hprops.2.2.1 hpos hlow hu hw
  exact ⟨U, hU⟩

end Steps

end

end Aperanton.SlopeOfThePairValueOfALevelInTheCouplingsIsTheTriangleOfItsPotentials4D
