/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ThirdCumulantFromTwoPairCovariancesAndFourthMomentsAlongADial4D
import Aperanton.ConstantPrefactorPlaquetteBoundForEveryCarrierAndItsConsumers4D

/-!
# The third cumulant of three actions from the law of a pair and the exponential moments of
# plaquettes

Namespace
`Aperanton.ThirdCumulantOfThreeActionsFromThePairLawAndExponentialMomentsOfPlaquettes4D`.

## What it binds

The third cumulant as the slope of a pair covariance along a dial with fourth moments about the
mean uniform along the dial (`abs_expCov_dial_sub_le`, `abs_expCum3_sub_deriv_le`,
`centredFourth`, `expMean_sub_mul`, `expMean_mono`, root 2687); Wilson's action with a coupling on
every plaquette (`couplingAction`, root 2307; `continuous_couplingAction`, root 2685); the
exponential moment of the deficit of one plaquette under Wilson's law at the rate `β` with the
constant `exp (25 d²)` (`carrier_hexp_even`, root 1775).

## What it holds

1. `expMean_exp_sum_le`: for `n` nonnegative continuous functions with `E exp (θ f i) ≤ K` and
   coefficients `|w i| ≤ M`, `|t| M n ≤ θ`: `E exp (t ∑ w i f i) ≤ K`. `expMean_exp_pos`,
   `one_le_expMean_exp_mul`: `1 ≤ E exp X · E exp (-X)`.
2. `expMean_add_eq_div`, `expMean_add_const`, `expMean_add_le_of_sq`: the mean under
   `exp (S + X)` as a quotient of means under `exp S`; for `Φ ≥ 0` with `E Φ² ≤ B²`,
   `E exp (2 X) ≤ K`, `E exp (-X) ≤ K`: the mean of `Φ` under `exp (S + X)` is at most `K² B`.
3. `expMean_tilt_sum_exp_le`, `expMean_tilt_exp_half_le`: THE EXPONENTIAL MOMENTS ALONG A DIAL: a
   function with `E exp (θ φ) ≤ K` under `exp S` has `E exp ((θ / 2) φ) ≤ K³` under the weight
   `exp (S + t ∑ w i f i)`, `2 |t| M n ≤ θ`. `expMean_pow_four_ge`, `centredFourth_le`,
   `expMean_sum_pow_eight_le`, `centredFourth_tilt_sum_le`: FOURTH MOMENTS ALONG A DIAL FROM THE
   EXPONENTIAL MOMENTS OF THE TERMS AT ITS START: with `E exp (θ f i) ≤ K` under `exp S`, `1 ≤ K`,
   `|v i| ≤ V₀`, `|w i| ≤ M` and `2 |t| M n ≤ θ`, the fourth moment of `c + ∑ v i f i` about its
   mean under the weight `exp (S + t ∑ w i f i)` is at most `(8 K n V₀ / θ)⁴`.
4. `couplingAction_eq_const_sub`, `tilt_couplings_eq`, `expMean_couplings_exp_deficit_le`,
   `centredFourth_couplings_le`: the same for actions whose couplings vanish off a set `P` of `n`
   plaquettes, with the deficits `s 1 - s (U_p)` as the functions.
   `abs_expCum3_couplings_sub_deriv_le`: THE THIRD CUMULANT OF THREE ACTIONS FROM THE PAIR LAW IN
   THE COUPLINGS AND THE EXPONENTIAL MOMENTS OF SINGLE PLAQUETTES: under any weight `exp S` with
   `E exp (θ (s 1 - s (U_p))) ≤ K` at the plaquettes of `P`, for `2 h M n ≤ θ` and a function `g`
   with `|g''| ≤ B` whose values `g 0`, `g h` are within `ε` of the covariance of the first two
   actions under `exp S` and under `exp (S + h couplingAction w)`, the third cumulant of the three
   actions is within `2 ε / h + 2 h (8 K n V₀ / θ)² (8 K n M / θ)² + B h / 2` of `g' 0`.
5. `wilson_exp_deficit_le`, `wilson_abs_expCov_couplings_dial_sub_le`: AT WILSON'S WEIGHT, WITH
   NO HYPOTHESIS ON THE LAW: for every faithful carrier, every even torus of side at least four
   and every `β > 0`, with `θ = β` and `K = exp (25 d²)`: the covariance of two actions under
   Wilson's law with the couplings `β + h w p` less the one under Wilson's law is `h` times the
   third cumulant of the three actions within `2 h² (8 K n V₀ / β)² (8 K n M₀ / β)²`.

## From which hypotheses

(1) to (3): continuity, nonnegative terms, an exponential moment of every single term under the
weight at the start of the dial. (4): a continuous plaquette function `s` with `s u ≤ s 1`, the
exponential moments of the deficits of the plaquettes of `P` under `exp S`, couplings that vanish
off `P`; in the last statement also the values of the pair covariance at the two ends of the
dial. (5): a faithful carrier, an even torus of side at least four, `β > 0`, couplings that vanish
off a set of plaquettes, `2 h M₀ n ≤ β`.

## The constants at the values the hypotheses force

At the law of a level of the stiffness `κ` with `θ = c κ`, `h = δ κ`, a pair law
`g (t / κ) / κ²` within `ε / κ²` and `B'` a bound of `g''`: the bound of the last statement of
(4) is `(2 ε / δ + 2 δ (8 K n / c)⁴ V₀² M² + δ B' / 2) / κ³` against `g' (0) / κ³`, for
`2 δ M n ≤ c`: numbers that hold no `κ`. The number `n` of the plaquettes enters by its fourth
power: `P` is the set of the plaquettes of two cubes and of a stress cube of the level. In (5)
`K = exp (25 d²)` holds no `β` and no side of the torus (`exp 100` at `d = 2`); its right side is
at most `η h / β³` for `h ≤ η β / (2 (8 K n)⁴ V₀² M₀²)`, a fixed fraction of `β`.

## The controls

`w = 0`: the two covariances are equal, the third cumulant with a constant is zero, and the left
side of (5) is zero. One term, `f = 0`: `E exp 0 = 1`, `K = 1`, the fourth moment is zero.
`|t| M n ≤ θ` in (1) with `n` equal functions and `w = M`: the exponent is `t M n f`, and the
condition is the one of a single function. `X` a constant: `1 = exp a · exp (-a)`.

## The row

Root 2687 asks fourth moments about the mean at every value of the dial; here they come from one
exponential moment of every single term at the start of the dial. Root 1690 holds exponential
moments of many plaquettes together under Wilson's law of SU(2) at the rate `β / 48` for a product
over the set; root 1775 holds one plaquette at the rate `β` for every carrier. Roots 2265 and 2272
hold the third cumulant of three plaquettes and of three cubes of SU(2) with its Wick value on the
power window; here the third cumulant is read from a pair covariance at two values of the
couplings, for every carrier.

## The field it works towards

The four-point conjunct of the second premise in the form of the excess of the third cumulant with
the stress field (`StressExcessAtLargeRungs`, root 2489): at a level of a ladder whose plaquettes
have the exponential moment `E exp (c κ (s 1 - s (U_p))) ≤ K` (the member of the class of a level
on the moments of a plaquette), the third cumulant of two cubes with the stress cube of the level
is the slope of the law of the pair at the two weights `exp S` and `exp (S + h couplingAction w)`,
and no other property of the level is read. The tilted weights of the dial keep the exponential
moments of the plaquettes with the rate `c κ / 2` and the constant `K³`, beside the chart modulus
and the mixing off the change of root 2685.

## The names it supplies

`expMean_exp_sum_le`; `expMean_exp_pos`; `one_le_expMean_exp_mul`; `expMean_add_eq_div`;
`expMean_add_const`; `expMean_add_le_of_sq`; `expMean_pow_four_ge`; `centredFourth_le`;
`expMean_sum_pow_eight_le`; `expMean_tilt_sum_exp_le`; `expMean_tilt_exp_half_le`;
`centredFourth_tilt_sum_le`; `couplingAction_eq_const_sub`; `tilt_couplings_eq`;
`expMean_couplings_exp_deficit_le`; `centredFourth_couplings_le`;
`abs_expCum3_couplings_sub_deriv_le`; `wilson_exp_deficit_le`;
`wilson_abs_expCov_couplings_dial_sub_le`.

## The domain of the statement

Statements 1 to 4: every compact group with its Haar measure, every box, every continuous `S`.
Statement 5: every compact group with a faithful carrier, every torus of even side at least four,
every `β > 0`.
-/

set_option autoImplicit false

namespace Aperanton.ThirdCumulantOfThreeActionsFromThePairLawAndExponentialMomentsOfPlaquettes4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ColdTiltTransferBetweenTwoWeightPairs4D (expMean expZ expZ_pos
  integral_pos_linkHaar)
open Aperanton.TiltSlopeFromFirstWeightAndHalfVariance4D (expCov expMean_const)
open Aperanton.MultiplicativeLawOfTheComparisonUnderASliceEnergyAtEverySlice4D
  (expMean_finsetSum)
open Aperanton.CumulantLadderOfDialsAndTheFourPointCumulant4D (expCum3 ymExpect4D_eq_expMean)
open Aperanton.CompactSimpleGaugeData4D (FaithfulGaugeCarrier)
open Aperanton.TiltOfWilsonsLawByTheCellFieldIsAWilsonLawWithACouplingOnEveryPlaquette4D
  (couplingAction couplingAction_add_mul couplingAction_const)
open Aperanton.CouplingsOfThePlaquettesInTheChartModulusOfAStepAndInTheThirdNumberOfARung4D
  (continuous_couplingAction)
open Aperanton.ThirdCumulantFromTwoPairCovariancesAndFourthMomentsAlongADial4D
open Aperanton.ConstantPrefactorPlaquetteBoundForEveryCarrierAndItsConsumers4D
  (carrier_hexp_even)

noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-! ## Section 1. The exponential of a sum from the exponentials of its terms -/

/-- **(1) `expMean_exp_sum_le`.** THE EXPONENTIAL MOMENT OF A SUM FROM THOSE OF ITS TERMS: for
    finitely many nonnegative continuous functions `f i` with `E exp (θ f i) ≤ K` and coefficients
    with `|w i| ≤ M`, `|t| M n ≤ θ`, `n` the number of the terms:
    `E exp (t ∑ w i f i) ≤ K`. -/
theorem expMean_exp_sum_le {ι : Type*} {S : (Link4D N → G) → ℝ} (hS : Continuous S)
    {I : Finset ι} (hI : I.Nonempty) {f : ι → (Link4D N → G) → ℝ}
    (hf : ∀ i ∈ I, Continuous (f i)) (hf0 : ∀ i ∈ I, ∀ V, 0 ≤ f i V) {θ K : ℝ}
    (hK : ∀ i ∈ I, expMean G S (fun V ↦ Real.exp (θ * f i V)) ≤ K) {w : ι → ℝ} {M : ℝ}
    (hw : ∀ i ∈ I, |w i| ≤ M) {t : ℝ} (ht : |t| * M * (I.card : ℝ) ≤ θ) :
    expMean G S (fun V ↦ Real.exp (t * ∑ i ∈ I, w i * f i V)) ≤ K := by
  have hn : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr hI.card_pos
  have hcE : ∀ i ∈ I, Continuous fun V : Link4D N → G ↦ Real.exp (θ * f i V) := fun i hi ↦
    Real.continuous_exp.comp (continuous_const.mul (hf i hi))
  have hcL : Continuous fun V : Link4D N → G ↦ Real.exp (t * ∑ i ∈ I, w i * f i V) :=
    Real.continuous_exp.comp (continuous_const.mul
      (continuous_finsetSum _ fun i hi ↦ continuous_const.mul (hf i hi)))
  have hcR : Continuous fun V : Link4D N → G ↦ ∑ i ∈ I, Real.exp (θ * f i V) :=
    continuous_finsetSum _ hcE
  have h0 : Continuous fun _ : Link4D N → G ↦ (0 : ℝ) := continuous_const
  have hcR' : Continuous fun V : Link4D N → G ↦
      0 - (-(I.card : ℝ)⁻¹) * ∑ i ∈ I, Real.exp (θ * f i V) :=
    h0.sub (continuous_const.mul hcR)
  have h3 : |t| * M ≤ (I.card : ℝ)⁻¹ * θ := by
    rw [inv_mul_eq_div, le_div_iff₀ hn]
    exact ht
  have hpt : ∀ V : Link4D N → G, Real.exp (t * ∑ i ∈ I, w i * f i V) ≤
      0 - (-(I.card : ℝ)⁻¹) * ∑ i ∈ I, Real.exp (θ * f i V) := by
    intro V
    have h1 : t * ∑ i ∈ I, w i * f i V ≤ ∑ i ∈ I, (I.card : ℝ)⁻¹ * (θ * f i V) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      calc t * (w i * f i V) = t * w i * f i V := by ring
        _ ≤ |t * w i| * f i V := mul_le_mul_of_nonneg_right (le_abs_self _) (hf0 i hi V)
        _ = |t| * |w i| * f i V := by rw [abs_mul]
        _ ≤ |t| * M * f i V := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hw i hi) (abs_nonneg t)) (hf0 i hi V)
        _ ≤ (I.card : ℝ)⁻¹ * θ * f i V := mul_le_mul_of_nonneg_right h3 (hf0 i hi V)
        _ = (I.card : ℝ)⁻¹ * (θ * f i V) := by ring
    have h4 := convexOn_exp.map_sum_le (t := I) (w := fun _ ↦ (I.card : ℝ)⁻¹)
      (p := fun i ↦ θ * f i V) (fun _ _ ↦ (inv_pos.mpr hn).le)
      (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hn.ne'])
      (fun _ _ ↦ Set.mem_univ _)
    simp only [smul_eq_mul] at h4
    have h5 : ∑ i ∈ I, (I.card : ℝ)⁻¹ * Real.exp (θ * f i V) =
        0 - (-(I.card : ℝ)⁻¹) * ∑ i ∈ I, Real.exp (θ * f i V) := by
      rw [← Finset.mul_sum]
      ring
    exact ((Real.exp_le_exp.mpr h1).trans h4).trans (le_of_eq h5)
  refine (expMean_mono hS hcL hcR' hpt).trans ?_
  rw [expMean_sub_mul hS h0 hcR, expMean_const G hS, expMean_finsetSum G hS I _ hcE]
  have h6 : ∑ i ∈ I, expMean G S (fun V ↦ Real.exp (θ * f i V)) ≤ (I.card : ℝ) * K := by
    have h7 := Finset.sum_le_card_nsmul I _ K hK
    rwa [nsmul_eq_mul] at h7
  have h8 := mul_le_mul_of_nonneg_left h6 (inv_pos.mpr hn).le
  rw [← mul_assoc, inv_mul_cancel₀ hn.ne', one_mul] at h8
  linarith

/-- **(1) `expMean_exp_pos`.** The mean of an exponential is positive. -/
theorem expMean_exp_pos {S X : (Link4D N → G) → ℝ} (hS : Continuous S) (hX : Continuous X) :
    0 < expMean G S (fun V ↦ Real.exp (X V)) := by
  have hE : Continuous fun V : Link4D N → G ↦ Real.exp (S V) * Real.exp (X V) :=
    (Real.continuous_exp.comp hS).mul (Real.continuous_exp.comp hX)
  unfold expMean
  exact div_pos (integral_pos_linkHaar G hE fun V ↦ mul_pos (Real.exp_pos _) (Real.exp_pos _))
    (expZ_pos G hS)

/-- **(1) `one_le_expMean_exp_mul`.** `1 ≤ E exp X · E exp (-X)`. -/
theorem one_le_expMean_exp_mul {S X : (Link4D N → G) → ℝ} (hS : Continuous S)
    (hX : Continuous X) :
    1 ≤ expMean G S (fun V ↦ Real.exp (X V)) * expMean G S (fun V ↦ Real.exp (-X V)) := by
  have ha := expMean_exp_pos hS hX
  obtain ⟨a, haE⟩ : ∃ a : ℝ, a = expMean G S (fun V ↦ Real.exp (X V)) := ⟨_, rfl⟩
  rw [← haE] at ha ⊢
  have h2 : Continuous fun _ : Link4D N → G ↦ (2 : ℝ) := continuous_const
  have h0 : Continuous fun _ : Link4D N → G ↦ (0 : ℝ) := continuous_const
  have hA : Continuous fun V : Link4D N → G ↦ Real.exp (X V) := Real.continuous_exp.comp hX
  have hB : Continuous fun V : Link4D N → G ↦ Real.exp (-X V) :=
    Real.continuous_exp.comp hX.neg
  have hC : Continuous fun V : Link4D N → G ↦ 0 - (-a⁻¹) * Real.exp (X V) :=
    h0.sub (continuous_const.mul hA)
  have hD : Continuous fun V : Link4D N → G ↦
      (0 - (-a⁻¹) * Real.exp (X V)) - (-a) * Real.exp (-X V) := hC.sub (continuous_const.mul hB)
  have hpt : ∀ V : Link4D N → G, (2 : ℝ) ≤
      (0 - (-a⁻¹) * Real.exp (X V)) - (-a) * Real.exp (-X V) := by
    intro V
    obtain ⟨x, hx⟩ : ∃ x : ℝ, x = Real.exp (X V) := ⟨_, rfl⟩
    obtain ⟨y, hy⟩ : ∃ y : ℝ, y = Real.exp (-X V) := ⟨_, rfl⟩
    have hxy : x * y = 1 := by rw [hx, hy, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hy0 : 0 ≤ y := by
      rw [hy]
      exact (Real.exp_pos _).le
    rw [← hx, ← hy]
    have h1 : 0 ≤ a⁻¹ * ((x - a) ^ 2 * y) :=
      mul_nonneg (inv_pos.mpr ha).le (mul_nonneg (sq_nonneg _) hy0)
    have h3 : a⁻¹ * ((x - a) ^ 2 * y) =
        a⁻¹ * x * (x * y) - 2 * (a⁻¹ * a) * (x * y) + a⁻¹ * a * (a * y) := by ring
    rw [h3, hxy, inv_mul_cancel₀ ha.ne'] at h1
    linarith
  have h := expMean_mono hS h2 hD hpt
  rw [expMean_const G hS, expMean_sub_mul hS hC hB, expMean_sub_mul hS h0 hA,
    expMean_const G hS, ← haE] at h
  have h4 : a⁻¹ * a = 1 := inv_mul_cancel₀ ha.ne'
  linarith

/-! ## Section 2. The mean under a tilted weight -/

/-- **(2) `expMean_add_eq_div`.** The mean under `exp (S + X)` is a quotient of two means under
    `exp S`. -/
theorem expMean_add_eq_div {S : (Link4D N → G) → ℝ} (hS : Continuous S)
    (X Φ : (Link4D N → G) → ℝ) :
    expMean G (fun V ↦ S V + X V) Φ =
      expMean G S (fun V ↦ Φ V * Real.exp (X V)) / expMean G S (fun V ↦ Real.exp (X V)) := by
  have hZ : expZ G S ≠ 0 := (expZ_pos G hS).ne'
  have e1 : (∫ V : Link4D N → G, Real.exp (S V + X V) * Φ V ∂(linkHaar4D G N)) =
      ∫ V : Link4D N → G, Real.exp (S V) * (Φ V * Real.exp (X V)) ∂(linkHaar4D G N) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
    beta_reduce
    rw [Real.exp_add]
    ring
  have e2 : expZ G (fun V ↦ S V + X V) =
      ∫ V : Link4D N → G, Real.exp (S V) * Real.exp (X V) ∂(linkHaar4D G N) := by
    unfold expZ
    refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
    beta_reduce
    rw [Real.exp_add]
  unfold expMean
  rw [div_div_div_cancel_right₀ hZ, e1, e2]

/-- **(2) `expMean_add_const`.** A constant added to the exponent does not change the mean. -/
theorem expMean_add_const {S : (Link4D N → G) → ℝ} (hS : Continuous S) (a : ℝ)
    (Φ : (Link4D N → G) → ℝ) : expMean G (fun V ↦ S V + a) Φ = expMean G S Φ := by
  have hZ : expZ G S ≠ 0 := (expZ_pos G hS).ne'
  have e1 : (∫ V : Link4D N → G, Real.exp (S V + a) * Φ V ∂(linkHaar4D G N)) =
      Real.exp a * ∫ V : Link4D N → G, Real.exp (S V) * Φ V ∂(linkHaar4D G N) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
    beta_reduce
    rw [Real.exp_add]
    ring
  have e2 : expZ G (fun V ↦ S V + a) = Real.exp a * expZ G S := by
    unfold expZ
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
    beta_reduce
    rw [Real.exp_add, mul_comm]
  unfold expMean
  rw [e1, e2, mul_div_mul_left _ _ (Real.exp_pos a).ne']

/-- **(2) `expMean_add_le_of_sq`.** A MEAN UNDER THE TILTED WEIGHT FROM A SECOND MOMENT UNDER THE
    WEIGHT: for `Φ ≥ 0` with `E Φ² ≤ B²`, `E exp (2 X) ≤ K`, `E exp (-X) ≤ K`, `1 ≤ K`: the mean
    of `Φ` under `exp (S + X)` is at most `K² B`. -/
theorem expMean_add_le_of_sq {S X Φ : (Link4D N → G) → ℝ} (hS : Continuous S)
    (hX : Continuous X) (hΦ : Continuous Φ) {B K : ℝ} (hB : 0 < B) (hK1 : 1 ≤ K)
    (h2 : expMean G S (fun V ↦ Φ V ^ 2) ≤ B ^ 2)
    (hp : expMean G S (fun V ↦ Real.exp (2 * X V)) ≤ K)
    (hm : expMean G S (fun V ↦ Real.exp (-X V)) ≤ K) :
    expMean G (fun V ↦ S V + X V) Φ ≤ K ^ 2 * B := by
  have ha := expMean_exp_pos hS hX
  have hab := one_le_expMean_exp_mul hS hX
  rw [expMean_add_eq_div hS X Φ]
  obtain ⟨a, haE⟩ : ∃ a : ℝ, a = expMean G S (fun V ↦ Real.exp (X V)) := ⟨_, rfl⟩
  rw [← haE] at ha hab ⊢
  have haK : 1 ≤ a * K := hab.trans (mul_le_mul_of_nonneg_left hm ha.le)
  -- the numerator
  have hA : Continuous fun V : Link4D N → G ↦ Φ V * Real.exp (X V) :=
    hΦ.mul (Real.continuous_exp.comp hX)
  have h0 : Continuous fun _ : Link4D N → G ↦ (0 : ℝ) := continuous_const
  have hΦ2 : Continuous fun V : Link4D N → G ↦ Φ V ^ 2 := hΦ.pow 2
  have hE2 : Continuous fun V : Link4D N → G ↦ Real.exp (2 * X V) :=
    Real.continuous_exp.comp (continuous_const.mul hX)
  have hC : Continuous fun V : Link4D N → G ↦ 0 - (-(B⁻¹ / 2)) * Φ V ^ 2 :=
    h0.sub (continuous_const.mul hΦ2)
  have hD : Continuous fun V : Link4D N → G ↦
      (0 - (-(B⁻¹ / 2)) * Φ V ^ 2) - (-(B / 2)) * Real.exp (2 * X V) :=
    hC.sub (continuous_const.mul hE2)
  have hpt : ∀ V : Link4D N → G, Φ V * Real.exp (X V) ≤
      (0 - (-(B⁻¹ / 2)) * Φ V ^ 2) - (-(B / 2)) * Real.exp (2 * X V) := by
    intro V
    obtain ⟨x, hx⟩ : ∃ x : ℝ, x = Real.exp (X V) := ⟨_, rfl⟩
    have hx2 : Real.exp (2 * X V) = x ^ 2 := by
      rw [hx, ← Real.exp_nat_mul]
      norm_num
    rw [hx2, ← hx]
    have h1 : 0 ≤ B⁻¹ * (Φ V - B * x) ^ 2 := mul_nonneg (inv_pos.mpr hB).le (sq_nonneg _)
    have h3 : B⁻¹ * (Φ V - B * x) ^ 2 =
        B⁻¹ * Φ V ^ 2 - 2 * (B⁻¹ * B) * (Φ V * x) + B⁻¹ * B * (B * x ^ 2) := by ring
    rw [h3, inv_mul_cancel₀ hB.ne'] at h1
    linarith
  have hnum := expMean_mono hS hA hD hpt
  rw [expMean_sub_mul hS hC hE2, expMean_sub_mul hS h0 hΦ2, expMean_const G hS] at hnum
  have h4 : B⁻¹ / 2 * expMean G S (fun V ↦ Φ V ^ 2) ≤ B / 2 := by
    have h5 := mul_le_mul_of_nonneg_left h2 (half_pos (inv_pos.mpr hB)).le
    have h6 : B⁻¹ / 2 * B ^ 2 = B / 2 := by
      have h7 : B⁻¹ / 2 * B ^ 2 = B⁻¹ * B * B / 2 := by ring
      rw [h7, inv_mul_cancel₀ hB.ne', one_mul]
    linarith
  have h8 : B / 2 * expMean G S (fun V ↦ Real.exp (2 * X V)) ≤ B / 2 * K :=
    mul_le_mul_of_nonneg_left hp (half_pos hB).le
  have h9 : expMean G S (fun V ↦ Φ V * Real.exp (X V)) ≤ K * B := by
    have h10 : B ≤ K * B := le_mul_of_one_le_left hB.le hK1
    linarith
  rw [div_le_iff₀ ha]
  have hKB : 0 ≤ K * B := mul_nonneg (zero_le_one.trans hK1) hB.le
  calc expMean G S (fun V ↦ Φ V * Real.exp (X V)) ≤ K * B := h9
    _ ≤ K * B * (a * K) := le_mul_of_one_le_right hKB haK
    _ = K ^ 2 * B * a := by ring

/-! ## Section 3. Fourth moments about the mean along the dial -/

/-- **(3) `expMean_pow_four_ge`.** The fourth power of a mean is at most the mean of the fourth
    power. -/
theorem expMean_pow_four_ge {S u : (Link4D N → G) → ℝ} (hS : Continuous S)
    (hu : Continuous u) : expMean G S u ^ 4 ≤ expMean G S (fun V ↦ u V ^ 4) := by
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = expMean G S u := ⟨_, rfl⟩
  rw [← hm]
  have hu4 : Continuous fun V : Link4D N → G ↦ u V ^ 4 := hu.pow 4
  have hc : Continuous fun _ : Link4D N → G ↦ (m ^ 4 - 4 * m ^ 3 * m) := continuous_const
  have hL : Continuous fun V : Link4D N → G ↦
      (m ^ 4 - 4 * m ^ 3 * m) - (-(4 * m ^ 3)) * u V := hc.sub (continuous_const.mul hu)
  have h := expMean_mono hS hL hu4 fun V ↦ by
    have h1 : 0 ≤ (u V - m) ^ 2 * ((u V + m) ^ 2 + 2 * m ^ 2) :=
      mul_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (mul_nonneg two_pos.le (sq_nonneg m)))
    have h2 : (u V - m) ^ 2 * ((u V + m) ^ 2 + 2 * m ^ 2) =
        u V ^ 4 - ((m ^ 4 - 4 * m ^ 3 * m) - (-(4 * m ^ 3)) * u V) := by ring
    rw [h2] at h1
    linarith
  rw [expMean_sub_mul hS hc hu, expMean_const G hS, ← hm] at h
  have e : m ^ 4 - 4 * m ^ 3 * m - (-(4 * m ^ 3)) * m = m ^ 4 := by ring
  rwa [e] at h

/-- **(3) `centredFourth_le`.** The fourth moment of a function about its mean is at most sixteen
    times its fourth moment about any number. -/
theorem centredFourth_le {S F : (Link4D N → G) → ℝ} (hS : Continuous S) (hF : Continuous F)
    (c : ℝ) : centredFourth G S F ≤ 16 * expMean G S (fun V ↦ (F V - c) ^ 4) := by
  have hu : Continuous fun V : Link4D N → G ↦ F V - c := hF.sub continuous_const
  have hu4 : Continuous fun V : Link4D N → G ↦ (F V - c) ^ 4 := hu.pow 4
  have hJ := expMean_pow_four_ge hS hu
  rw [expMean_sub_const hS hF] at hJ
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = expMean G S F := ⟨_, rfl⟩
  have hc : Continuous fun _ : Link4D N → G ↦ (8 * (m - c) ^ 4) := continuous_const
  have hR : Continuous fun V : Link4D N → G ↦ 8 * (m - c) ^ 4 - (-8) * (F V - c) ^ 4 :=
    hc.sub (continuous_const.mul hu4)
  have hL : Continuous fun V : Link4D N → G ↦ (F V - m) ^ 4 :=
    (hF.sub continuous_const).pow 4
  have h := expMean_mono hS hL hR fun V ↦ by
    obtain ⟨x, hx⟩ : ∃ x : ℝ, x = F V - c := ⟨_, rfl⟩
    obtain ⟨y, hy⟩ : ∃ y : ℝ, y = m - c := ⟨_, rfl⟩
    have e : F V - m = x - y := by rw [hx, hy]; ring
    rw [e, ← hx, ← hy]
    have h1 : 0 ≤ (x + y) ^ 2 * (2 * (x ^ 2 + y ^ 2) + (x - y) ^ 2) :=
      mul_nonneg (sq_nonneg _) (add_nonneg
        (mul_nonneg two_pos.le (add_nonneg (sq_nonneg x) (sq_nonneg y))) (sq_nonneg _))
    have h2 : 0 ≤ 4 * (x ^ 2 - y ^ 2) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
    have h3 : 8 * y ^ 4 - (-8) * x ^ 4 - (x - y) ^ 4 =
        (x + y) ^ 2 * (2 * (x ^ 2 + y ^ 2) + (x - y) ^ 2) + 4 * (x ^ 2 - y ^ 2) ^ 2 := by ring
    linarith
  rw [expMean_sub_mul hS hc hu4, expMean_const G hS] at h
  unfold centredFourth
  rw [← hm] at hJ ⊢
  linarith

/-- **(3) `expMean_sum_pow_eight_le`.** The eighth moment of a sum from the exponential moments
    of its terms: with `|v i| ≤ V₀`, `0 < τ`, `τ V₀ n ≤ θ`:
    `E (∑ v i f i)⁸ ≤ 40320 K / τ⁸`. -/
theorem expMean_sum_pow_eight_le {ι : Type*} {S : (Link4D N → G) → ℝ} (hS : Continuous S)
    {I : Finset ι} (hI : I.Nonempty) {f : ι → (Link4D N → G) → ℝ}
    (hf : ∀ i ∈ I, Continuous (f i)) (hf0 : ∀ i ∈ I, ∀ V, 0 ≤ f i V) {θ K : ℝ}
    (hK : ∀ i ∈ I, expMean G S (fun V ↦ Real.exp (θ * f i V)) ≤ K) {v : ι → ℝ} {V₀ : ℝ}
    (hv : ∀ i ∈ I, |v i| ≤ V₀) {τ : ℝ} (hτ : 0 < τ) (hτθ : τ * V₀ * (I.card : ℝ) ≤ θ) :
    expMean G S (fun V ↦ (∑ i ∈ I, v i * f i V) ^ 8) ≤ 40320 * K / τ ^ 8 := by
  have hY : Continuous fun V : Link4D N → G ↦ ∑ i ∈ I, v i * f i V :=
    continuous_finsetSum _ fun i hi ↦ continuous_const.mul (hf i hi)
  have hY' : Continuous fun V : Link4D N → G ↦ ∑ i ∈ I, |v i| * f i V :=
    continuous_finsetSum _ fun i hi ↦ continuous_const.mul (hf i hi)
  have hE : Continuous fun V : Link4D N → G ↦ Real.exp (τ * ∑ i ∈ I, |v i| * f i V) :=
    Real.continuous_exp.comp (continuous_const.mul hY')
  have h0 : Continuous fun _ : Link4D N → G ↦ (0 : ℝ) := continuous_const
  have hR : Continuous fun V : Link4D N → G ↦
      0 - (-(40320 / τ ^ 8)) * Real.exp (τ * ∑ i ∈ I, |v i| * f i V) :=
    h0.sub (continuous_const.mul hE)
  have hτ8 : 0 < τ ^ 8 := pow_pos hτ 8
  have hpt : ∀ V : Link4D N → G, (∑ i ∈ I, v i * f i V) ^ 8 ≤
      0 - (-(40320 / τ ^ 8)) * Real.exp (τ * ∑ i ∈ I, |v i| * f i V) := by
    intro V
    obtain ⟨y, hy⟩ : ∃ y : ℝ, y = ∑ i ∈ I, |v i| * f i V := ⟨_, rfl⟩
    have hy0 : 0 ≤ y := by
      rw [hy]
      exact Finset.sum_nonneg fun i hi ↦ mul_nonneg (abs_nonneg _) (hf0 i hi V)
    have hle : |∑ i ∈ I, v i * f i V| ≤ y := by
      rw [hy]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
      rw [abs_mul, abs_of_nonneg (hf0 i hi V)]
    rw [← hy]
    have h1 := Real.pow_div_factorial_le_exp (τ * y) (mul_nonneg hτ.le hy0) 8
    have h2 : ((Nat.factorial 8 : ℕ) : ℝ) = 40320 := by norm_num [Nat.factorial]
    rw [h2, div_le_iff₀ (by norm_num : (0 : ℝ) < 40320), mul_pow] at h1
    have h3 : (∑ i ∈ I, v i * f i V) ^ 8 ≤ y ^ 8 := by
      have h4 := pow_le_pow_left₀ (abs_nonneg _) hle 8
      rwa [Even.pow_abs (by decide : Even 8)] at h4
    have h5 : y ^ 8 ≤ 40320 / τ ^ 8 * Real.exp (τ * y) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hτ8]
      linarith
    linarith
  have hexp := expMean_exp_sum_le hS hI hf hf0 hK (w := fun i ↦ |v i|) (M := V₀)
    (fun i hi ↦ by rw [abs_abs]; exact hv i hi) (t := τ) (by rwa [abs_of_pos hτ])
  refine (expMean_mono hS (hY.pow 8) hR hpt).trans ?_
  rw [expMean_sub_mul hS h0 hE, expMean_const G hS]
  have h6 := mul_le_mul_of_nonneg_left hexp (div_pos (by norm_num : (0 : ℝ) < 40320) hτ8).le
  have h7 : 40320 / τ ^ 8 * K = 40320 * K / τ ^ 8 := by ring
  linarith

/-- **(3) `expMean_tilt_sum_exp_le`.** The two exponentials of a tilt: with `2 |t| M n ≤ θ` the
    means under `exp S` of `exp (2 X)` and of `exp (-X)`, `X = t ∑ w i f i`, are at most `K`. -/
theorem expMean_tilt_sum_exp_le {ι : Type*} {S : (Link4D N → G) → ℝ} (hS : Continuous S)
    {I : Finset ι} (hI : I.Nonempty) {f : ι → (Link4D N → G) → ℝ}
    (hf : ∀ i ∈ I, Continuous (f i)) (hf0 : ∀ i ∈ I, ∀ V, 0 ≤ f i V) {θ K : ℝ}
    (hK : ∀ i ∈ I, expMean G S (fun V ↦ Real.exp (θ * f i V)) ≤ K) {w : ι → ℝ} {M : ℝ}
    (hw : ∀ i ∈ I, |w i| ≤ M) {t : ℝ} (ht : 2 * |t| * M * (I.card : ℝ) ≤ θ) :
    expMean G S (fun V ↦ Real.exp (2 * (t * ∑ i ∈ I, w i * f i V))) ≤ K ∧
      expMean G S (fun V ↦ Real.exp (-(t * ∑ i ∈ I, w i * f i V))) ≤ K := by
  obtain ⟨i₀, hi₀⟩ := hI
  have hM : 0 ≤ M := (abs_nonneg _).trans (hw i₀ hi₀)
  have hI : I.Nonempty := ⟨i₀, hi₀⟩
  constructor
  · have h1 := expMean_exp_sum_le hS hI hf hf0 hK hw (t := 2 * t)
      (by rw [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]; exact ht)
    simp only [mul_assoc] at h1 ⊢
    exact h1
  · have h2 : |t| * M * (I.card : ℝ) ≤ θ := by
      have h3 : 0 ≤ |t| * M * (I.card : ℝ) :=
        mul_nonneg (mul_nonneg (abs_nonneg t) hM) (Nat.cast_nonneg _)
      have h4 : 2 * |t| * M * (I.card : ℝ) = 2 * (|t| * M * (I.card : ℝ)) := by ring
      linarith
    have h1 := expMean_exp_sum_le hS hI hf hf0 hK hw (t := -t) (by rw [abs_neg]; exact h2)
    simp only [neg_mul] at h1
    exact h1

/-- **(3) `expMean_tilt_exp_half_le`.** THE EXPONENTIAL MOMENTS ALONG THE DIAL: a continuous
    function `φ` with `E exp (θ φ) ≤ K` under `exp S` has `E exp ((θ / 2) φ) ≤ K³` under the
    weight `exp (S + t ∑ w i f i)` at every `t` with `2 |t| M n ≤ θ`. -/
theorem expMean_tilt_exp_half_le {ι : Type*} {S : (Link4D N → G) → ℝ} (hS : Continuous S)
    {I : Finset ι} (hI : I.Nonempty) {f : ι → (Link4D N → G) → ℝ}
    (hf : ∀ i ∈ I, Continuous (f i)) (hf0 : ∀ i ∈ I, ∀ V, 0 ≤ f i V) {θ K : ℝ} (hK1 : 1 ≤ K)
    (hK : ∀ i ∈ I, expMean G S (fun V ↦ Real.exp (θ * f i V)) ≤ K) {w : ι → ℝ} {M : ℝ}
    (hw : ∀ i ∈ I, |w i| ≤ M) {t : ℝ} (ht : 2 * |t| * M * (I.card : ℝ) ≤ θ)
    {φ : (Link4D N → G) → ℝ} (hφ : Continuous φ)
    (hφK : expMean G S (fun V ↦ Real.exp (θ * φ V)) ≤ K) :
    expMean G (fun V ↦ S V + t * ∑ i ∈ I, w i * f i V) (fun V ↦ Real.exp (θ / 2 * φ V)) ≤
      K ^ 3 := by
  have hX : Continuous fun V : Link4D N → G ↦ t * ∑ i ∈ I, w i * f i V :=
    continuous_const.mul (continuous_finsetSum _ fun i hi ↦ continuous_const.mul (hf i hi))
  have hΦ : Continuous fun V : Link4D N → G ↦ Real.exp (θ / 2 * φ V) :=
    Real.continuous_exp.comp (continuous_const.mul hφ)
  obtain ⟨hp, hm⟩ := expMean_tilt_sum_exp_le hS hI hf hf0 hK hw ht
  have e : (fun V : Link4D N → G ↦ Real.exp (θ / 2 * φ V) ^ 2) = fun V ↦ Real.exp (θ * φ V) := by
    funext V
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hsq : expMean G S (fun V ↦ Real.exp (θ / 2 * φ V) ^ 2) ≤ K ^ 2 := by
    rw [e]
    refine hφK.trans ?_
    nlinarith [hK1]
  exact (expMean_add_le_of_sq hS hX hΦ (lt_of_lt_of_le one_pos hK1) hK1 hsq hp hm).trans
    (le_of_eq (by ring))

/-- **(3) `centredFourth_tilt_sum_le`.** FOURTH MOMENTS ALONG A DIAL FROM THE EXPONENTIAL MOMENTS
    OF THE TERMS AT ITS START. For finitely many nonnegative continuous functions `f i`, `n` of
    them, with `E exp (θ f i) ≤ K` under `exp S`, `θ > 0`, `1 ≤ K`; a function
    `c + ∑ v i f i`, `|v i| ≤ V₀`; a tilt `t ∑ w i f i`, `|w i| ≤ M`, `2 |t| M n ≤ θ`: the fourth
    moment of the function about its mean under the weight `exp (S + t ∑ w i f i)` is at most
    `(8 K n V₀ / θ)⁴`. -/
theorem centredFourth_tilt_sum_le {ι : Type*} {S : (Link4D N → G) → ℝ} (hS : Continuous S)
    {I : Finset ι} (hI : I.Nonempty) {f : ι → (Link4D N → G) → ℝ}
    (hf : ∀ i ∈ I, Continuous (f i)) (hf0 : ∀ i ∈ I, ∀ V, 0 ≤ f i V) {θ K : ℝ} (hθ : 0 < θ)
    (hK1 : 1 ≤ K) (hK : ∀ i ∈ I, expMean G S (fun V ↦ Real.exp (θ * f i V)) ≤ K)
    {v w : ι → ℝ} {V₀ M : ℝ} (hV₀ : 0 < V₀) (hv : ∀ i ∈ I, |v i| ≤ V₀)
    (hw : ∀ i ∈ I, |w i| ≤ M) {t : ℝ} (ht : 2 * |t| * M * (I.card : ℝ) ≤ θ) (c : ℝ) :
    centredFourth G (fun V ↦ S V + t * ∑ i ∈ I, w i * f i V)
        (fun V ↦ c + ∑ i ∈ I, v i * f i V) ≤
      (8 * K * (I.card : ℝ) * V₀ / θ) ^ 4 := by
  have hn : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr hI.card_pos
  have hY : Continuous fun V : Link4D N → G ↦ ∑ i ∈ I, v i * f i V :=
    continuous_finsetSum _ fun i hi ↦ continuous_const.mul (hf i hi)
  have hW : Continuous fun V : Link4D N → G ↦ ∑ i ∈ I, w i * f i V :=
    continuous_finsetSum _ fun i hi ↦ continuous_const.mul (hf i hi)
  have hX : Continuous fun V : Link4D N → G ↦ t * ∑ i ∈ I, w i * f i V :=
    continuous_const.mul hW
  have hSX : Continuous fun V : Link4D N → G ↦ S V + t * ∑ i ∈ I, w i * f i V := hS.add hX
  have hF : Continuous fun V : Link4D N → G ↦ c + ∑ i ∈ I, v i * f i V :=
    continuous_const.add hY
  -- the length at which the exponential moments are read
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = θ / (V₀ * (I.card : ℝ)) := ⟨_, rfl⟩
  have hVn : 0 < V₀ * (I.card : ℝ) := mul_pos hV₀ hn
  have hτ0 : 0 < τ := by
    rw [hτ]
    exact div_pos hθ hVn
  have hτθ : τ * V₀ * (I.card : ℝ) = θ := by
    rw [mul_assoc, hτ, div_mul_cancel₀ _ hVn.ne']
  have h8 := expMean_sum_pow_eight_le hS hI hf hf0 hK hv hτ0 hτθ.le
  obtain ⟨hp, hm⟩ := expMean_tilt_sum_exp_le hS hI hf hf0 hK hw ht
  -- the fourth power
  have hτ4 : 0 < τ ^ 4 := pow_pos hτ0 4
  have hB : 0 < 201 * K / τ ^ 4 := div_pos (mul_pos (by norm_num) (by linarith)) hτ4
  have hsq : expMean G S (fun V ↦ ((∑ i ∈ I, v i * f i V) ^ 4) ^ 2) ≤
      (201 * K / τ ^ 4) ^ 2 := by
    have e : (fun V : Link4D N → G ↦ ((∑ i ∈ I, v i * f i V) ^ 4) ^ 2) =
        fun V ↦ (∑ i ∈ I, v i * f i V) ^ 8 := funext fun V ↦ by rw [← pow_mul]
    rw [e]
    refine h8.trans ?_
    have e2 : (201 * K / τ ^ 4) ^ 2 = 40401 * K ^ 2 / τ ^ 8 := by
      rw [div_pow, ← pow_mul]
      ring
    rw [e2]
    refine div_le_div_of_nonneg_right ?_ (pow_pos hτ0 8).le
    nlinarith [hK1]
  have h4 := expMean_add_le_of_sq hS hX (hY.pow 4) hB hK1 hsq hp hm
  -- the moment about the mean
  have h5 := centredFourth_le hSX hF c
  have e3 : (fun V : Link4D N → G ↦ (c + ∑ i ∈ I, v i * f i V - c) ^ 4) =
      fun V ↦ (∑ i ∈ I, v i * f i V) ^ 4 := funext fun V ↦ by rw [add_sub_cancel_left]
  rw [e3] at h5
  refine h5.trans ?_
  have e4 : 8 * K * (I.card : ℝ) * V₀ / θ = 8 * K / τ := by
    rw [hτ, div_div_eq_mul_div]
    ring
  rw [e4]
  have h6 : 16 * (K ^ 2 * (201 * K / τ ^ 4)) ≤ (8 * K / τ) ^ 4 := by
    have e5 : (8 * K / τ) ^ 4 = 4096 * K ^ 4 / τ ^ 4 := by
      rw [div_pow]
      ring
    have e6 : 16 * (K ^ 2 * (201 * K / τ ^ 4)) = 3216 * K ^ 3 / τ ^ 4 := by ring
    rw [e5, e6]
    refine div_le_div_of_nonneg_right ?_ hτ4.le
    have hK3 : 0 ≤ K ^ 3 := pow_nonneg (by linarith) 3
    have e7 : K ^ 4 = K * K ^ 3 := by ring
    rw [e7]
    nlinarith [mul_le_mul_of_nonneg_right hK1 hK3]
  have h7 := mul_le_mul_of_nonneg_left h4 (by norm_num : (0 : ℝ) ≤ 16)
  exact h7.trans h6

/-! ## Section 4. Three actions with couplings of the plaquettes -/

/-- **(4) `couplingAction_eq_const_sub`.** An action whose couplings vanish off a finite set `P` of
    plaquettes is a constant plus the sum over `P` of the couplings, with the sign changed, times
    the deficits `s 1 - s (holonomy)`. -/
theorem couplingAction_eq_const_sub {H : Type*} [Group H] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (s : H → ℝ) {v : Plaquette4D N → ℝ} {P : Finset (Plaquette4D N)} (hv : ∀ p ∉ P, v p = 0)
    (U : Link4D N → H) :
    couplingAction s v U = s 1 * ∑ p ∈ P, v p +
      ∑ p ∈ P, -v p * (s 1 - s (plaquetteHolonomy4D U p)) := by
  have h1 : couplingAction s v U = ∑ p ∈ P, v p * s (plaquetteHolonomy4D U p) := by
    unfold couplingAction
    refine (Finset.sum_subset (Finset.subset_univ P) fun p _ hp ↦ ?_).symm
    rw [hv p hp, zero_mul]
  rw [h1, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ ↦ by ring

/-- **(4) `tilt_couplings_eq`.** The exponent `S + t couplingAction w`, for couplings that vanish
    off `P`, in the deficits of the plaquettes of `P`, up to a constant. -/
theorem tilt_couplings_eq {H : Type*} [Group H] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (S : (Link4D N → H) → ℝ) (s : H → ℝ) {w : Plaquette4D N → ℝ} {P : Finset (Plaquette4D N)}
    (hw0 : ∀ p ∉ P, w p = 0) (t : ℝ) :
    (fun V : Link4D N → H ↦ S V + t * couplingAction s w V) = fun V ↦
      (S V + t * ∑ p ∈ P, -w p * (s 1 - s (plaquetteHolonomy4D V p))) +
        t * (s 1 * ∑ p ∈ P, w p) := by
  funext V
  rw [couplingAction_eq_const_sub s hw0 V]
  ring

/-- **(4) `expMean_couplings_exp_deficit_le`.** THE EXPONENTIAL MOMENT OF A PLAQUETTE IS KEPT BY A
    CHANGE OF THE COUPLINGS: with the hypotheses of the statement below on `S`, `s`, `P`, `w`, a
    plaquette `p₀` whose deficit has `E exp (θ (s 1 - s (U_p₀))) ≤ K` under `exp S` has
    `E exp ((θ / 2) (s 1 - s (U_p₀))) ≤ K³` under `exp (S + t couplingAction w)` at every `t` with
    `2 |t| M n ≤ θ`. -/
theorem expMean_couplings_exp_deficit_le {S : (Link4D N → G) → ℝ} (hS : Continuous S)
    {s : G → ℝ} (hs : Continuous s) (hs1 : ∀ u, s u ≤ s 1) {P : Finset (Plaquette4D N)}
    (hP : P.Nonempty) {θ K : ℝ} (hK1 : 1 ≤ K)
    (hK : ∀ p ∈ P, expMean G S
      (fun V ↦ Real.exp (θ * (s 1 - s (plaquetteHolonomy4D V p)))) ≤ K)
    {w : Plaquette4D N → ℝ} (hw0 : ∀ p ∉ P, w p = 0) {M : ℝ} (hw : ∀ p, |w p| ≤ M) {t : ℝ}
    (ht : 2 * |t| * M * (P.card : ℝ) ≤ θ) {p₀ : Plaquette4D N}
    (hp₀ : expMean G S (fun V ↦ Real.exp (θ * (s 1 - s (plaquetteHolonomy4D V p₀)))) ≤ K) :
    expMean G (fun V ↦ S V + t * couplingAction s w V)
      (fun V ↦ Real.exp (θ / 2 * (s 1 - s (plaquetteHolonomy4D V p₀)))) ≤ K ^ 3 := by
  have hf : ∀ p : Plaquette4D N, Continuous fun V : Link4D N → G ↦
      s 1 - s (plaquetteHolonomy4D V p) := fun p ↦
    continuous_const.sub (hs.comp (continuous_plaquetteHolonomy4D G p))
  have hSt : Continuous fun V : Link4D N → G ↦
      S V + t * ∑ p ∈ P, -w p * (s 1 - s (plaquetteHolonomy4D V p)) :=
    hS.add (continuous_const.mul
      (continuous_finsetSum _ fun p _ ↦ continuous_const.mul (hf p)))
  rw [tilt_couplings_eq S s hw0 t, expMean_add_const hSt]
  exact expMean_tilt_exp_half_le hS hP (fun p _ ↦ hf p) (fun p _ V ↦ sub_nonneg.mpr (hs1 _))
    hK1 hK (w := fun p ↦ -w p) (fun p _ ↦ by rw [abs_neg]; exact hw p) ht (hf p₀) hp₀

/-- **(4) `centredFourth_couplings_le`.** THE FOURTH MOMENTS OF AN ACTION ALONG A DIAL IN THE
    COUPLINGS OF THE PLAQUETTES. For a continuous plaquette function `s` with `s u ≤ s 1`, a set
    `P` of `n ≥ 1` plaquettes whose deficits have `E exp (θ (s 1 - s (U_p))) ≤ K` under `exp S`,
    couplings `v`, `w` that vanish off `P` with `|v p| ≤ V₀`, `|w p| ≤ M` and
    `2 |t| M n ≤ θ`: the fourth moment about its mean of the action with the couplings `v`, under
    the weight `exp (S + t couplingAction w)`, is at most `(8 K n V₀ / θ)⁴`. -/
theorem centredFourth_couplings_le {S : (Link4D N → G) → ℝ} (hS : Continuous S) {s : G → ℝ}
    (hs : Continuous s) (hs1 : ∀ u, s u ≤ s 1) {P : Finset (Plaquette4D N)} (hP : P.Nonempty)
    {θ K : ℝ} (hθ : 0 < θ) (hK1 : 1 ≤ K)
    (hK : ∀ p ∈ P, expMean G S
      (fun V ↦ Real.exp (θ * (s 1 - s (plaquetteHolonomy4D V p)))) ≤ K)
    {v w : Plaquette4D N → ℝ} (hv0 : ∀ p ∉ P, v p = 0) (hw0 : ∀ p ∉ P, w p = 0) {V₀ M : ℝ}
    (hV₀ : 0 < V₀) (hv : ∀ p, |v p| ≤ V₀) (hw : ∀ p, |w p| ≤ M) {t : ℝ}
    (ht : 2 * |t| * M * (P.card : ℝ) ≤ θ) :
    centredFourth G (fun V ↦ S V + t * couplingAction s w V) (couplingAction s v) ≤
      (8 * K * (P.card : ℝ) * V₀ / θ) ^ 4 := by
  have hf : ∀ p ∈ P, Continuous fun V : Link4D N → G ↦ s 1 - s (plaquetteHolonomy4D V p) :=
    fun p _ ↦ continuous_const.sub (hs.comp (continuous_plaquetteHolonomy4D G p))
  have h := centredFourth_tilt_sum_le hS hP hf
    (fun p _ V ↦ sub_nonneg.mpr (hs1 _)) hθ hK1 hK (v := fun p ↦ -v p) (w := fun p ↦ -w p) hV₀
    (fun p _ ↦ by rw [abs_neg]; exact hv p) (fun p _ ↦ by rw [abs_neg]; exact hw p) ht
    (s 1 * ∑ p ∈ P, v p)
  -- the constant of the tilt does not change the law
  have hSt : Continuous fun V : Link4D N → G ↦
      S V + t * ∑ p ∈ P, -w p * (s 1 - s (plaquetteHolonomy4D V p)) :=
    hS.add (continuous_const.mul
      (continuous_finsetSum _ fun p hp ↦ continuous_const.mul (hf p hp)))
  have e2 : (couplingAction s v : (Link4D N → G) → ℝ) = fun V ↦ s 1 * ∑ p ∈ P, v p +
      ∑ p ∈ P, -v p * (s 1 - s (plaquetteHolonomy4D V p)) :=
    funext fun V ↦ couplingAction_eq_const_sub s hv0 V
  rw [tilt_couplings_eq S s hw0 t, e2]
  unfold centredFourth at h ⊢
  rw [expMean_add_const hSt, expMean_add_const hSt]
  exact h

/-- **(4) `abs_expCum3_couplings_sub_deriv_le`.** THE THIRD CUMULANT OF THREE ACTIONS FROM THE PAIR
    LAW IN THE COUPLINGS AND THE EXPONENTIAL MOMENTS OF SINGLE PLAQUETTES. Let `S` be continuous,
    `s` a continuous plaquette function with `s u ≤ s 1`, `P` a set of `n ≥ 1` plaquettes with
    `E exp (θ (s 1 - s (U_p))) ≤ K` under `exp S` at every `p ∈ P`, `θ > 0`, `1 ≤ K`; couplings
    `v₀`, `v₁`, `w` that vanish off `P`, `|v₀ p|, |v₁ p| ≤ V₀`, `|w p| ≤ M`; `h > 0` with
    `2 h M n ≤ θ`. If the covariance of the actions with the couplings `v₀`, `v₁` under `exp S`
    and under `exp (S + h couplingAction w)` is within `ε` of `g 0` and `g h`, for a function `g`
    with `g' = g₁`, `g₁' = g₂`, `|g₂| ≤ B` on `[0, h]`, then the third cumulant of the three
    actions under `exp S` is within
    `2 ε / h + 2 h (8 K n V₀ / θ)² (8 K n M / θ)² + B h / 2` of `g₁ 0`. -/
theorem abs_expCum3_couplings_sub_deriv_le {S : (Link4D N → G) → ℝ} (hS : Continuous S)
    {s : G → ℝ} (hs : Continuous s) (hs1 : ∀ u, s u ≤ s 1) {P : Finset (Plaquette4D N)}
    (hP : P.Nonempty) {θ K : ℝ} (hθ : 0 < θ) (hK1 : 1 ≤ K)
    (hK : ∀ p ∈ P, expMean G S
      (fun V ↦ Real.exp (θ * (s 1 - s (plaquetteHolonomy4D V p)))) ≤ K)
    {v₀ v₁ w : Plaquette4D N → ℝ} (h₀0 : ∀ p ∉ P, v₀ p = 0) (h₁0 : ∀ p ∉ P, v₁ p = 0)
    (hw0 : ∀ p ∉ P, w p = 0) {V₀ M : ℝ} (hV₀ : 0 < V₀) (hM : 0 < M)
    (hv₀ : ∀ p, |v₀ p| ≤ V₀) (hv₁ : ∀ p, |v₁ p| ≤ V₀) (hw : ∀ p, |w p| ≤ M) {h : ℝ}
    (hh : 0 < h) (hhθ : 2 * h * M * (P.card : ℝ) ≤ θ) {ε B : ℝ} {g g₁ g₂ : ℝ → ℝ}
    (d₁ : ∀ t ∈ Set.Icc 0 h, HasDerivAt g (g₁ t) t)
    (d₂ : ∀ t ∈ Set.Icc 0 h, HasDerivAt g₁ (g₂ t) t) (hB : ∀ t ∈ Set.Icc 0 h, |g₂ t| ≤ B)
    (l₀ : |expCov G S (couplingAction s v₀) (couplingAction s v₁) - g 0| ≤ ε)
    (l₁ : |expCov G (fun V ↦ S V + h * couplingAction s w V) (couplingAction s v₀)
      (couplingAction s v₁) - g h| ≤ ε) :
    |expCum3 G S (couplingAction s v₀) (couplingAction s v₁) (couplingAction s w) - g₁ 0| ≤
      2 * ε / h + 2 * h * ((8 * K * (P.card : ℝ) * V₀ / θ) * (8 * K * (P.card : ℝ) * V₀ / θ) *
        (8 * K * (P.card : ℝ) * M / θ) ^ 2) + B * h / 2 := by
  have hn : (0 : ℝ) < (P.card : ℝ) := Nat.cast_pos.mpr hP.card_pos
  have hK0 : 0 < K := lt_of_lt_of_le one_pos hK1
  have hpos : ∀ {A : ℝ}, 0 < A → 0 < 8 * K * (P.card : ℝ) * A / θ := fun hA ↦
    div_pos (mul_pos (mul_pos (mul_pos (by norm_num) hK0) hn) hA) hθ
  have hdial : ∀ t ∈ Set.Icc 0 h, 2 * |t| * M * (P.card : ℝ) ≤ θ := by
    intro t ht
    rw [abs_of_nonneg ht.1]
    refine le_trans ?_ hhθ
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ht.2 two_pos.le) hM.le) hn.le
  exact abs_expCum3_sub_deriv_le hS (continuous_couplingAction hs w)
    (continuous_couplingAction hs v₀) (continuous_couplingAction hs v₁) hh (hpos hV₀) (hpos hV₀)
    (hpos hM)
    (fun t ht ↦ centredFourth_couplings_le hS hs hs1 hP hθ hK1 hK h₀0 hw0 hV₀ hv₀ hw (hdial t ht))
    (fun t ht ↦ centredFourth_couplings_le hS hs hs1 hP hθ hK1 hK h₁0 hw0 hV₀ hv₁ hw (hdial t ht))
    (fun t ht ↦ centredFourth_couplings_le hS hs hs1 hP hθ hK1 hK hw0 hw0 hM hw hw (hdial t ht))
    d₁ d₂ hB l₀ l₁

/-! ## Section 5. At Wilson's weight -/

section Wilson

variable {d : ℕ} (F : FaithfulGaugeCarrier G d)

/-- **(5) `wilson_exp_deficit_le`.** The exponential moment of the deficit of one plaquette under
    Wilson's law on an even torus at the rate `β`, at most `exp (25 d²)` at every `β > 0` and on
    every side (`carrier_hexp_even`, root 1775), in the letters of the mean under an action with
    couplings. -/
theorem wilson_exp_deficit_le {n M : ℕ} [NeZero M] (hn : 2 ≤ n) (hM : M = 2 * n) {β : ℝ}
    (hβ : 0 < β) (p : Plaquette4D (cube4 M)) :
    expMean G (couplingAction F.wilsonPlaq fun _ ↦ β) (fun U ↦ Real.exp (β *
      (F.wilsonPlaq 1 - F.wilsonPlaq (plaquetteHolonomy4D U p)))) ≤
      Real.exp (25 * (d : ℝ) ^ 2) := by
  have h := carrier_hexp_even F n M hn hM hβ p
  simp only [one_mul] at h
  rw [ymExpect4D_eq_expMean] at h
  have e : (couplingAction F.wilsonPlaq fun _ ↦ β : (Link4D (cube4 M) → G) → ℝ) =
      fun U ↦ wilsonAction4D F.wilsonPlaq β U :=
    funext fun U ↦ couplingAction_const F.wilsonPlaq β U
  rw [e]
  exact h

/-- **(5) `wilson_abs_expCov_couplings_dial_sub_le`.** AT WILSON'S WEIGHT, WITH NO HYPOTHESIS ON THE
    LAW: THE THIRD CUMULANT OF THREE ACTIONS IS THE SLOPE OF THE PAIR COVARIANCE IN THE COUPLINGS.
    For every faithful carrier, every even torus of side at least four and every `β > 0`:
    couplings `v₀`, `v₁`, `w` that vanish off a set `P` of `n ≥ 1` plaquettes, `|v₀ p|`,
    `|v₁ p| ≤ V₀`, `|w p| ≤ M₀`, and `h > 0` with `2 h M₀ n ≤ β`. With `K = exp (25 d²)`, the
    covariance of the actions with the couplings `v₀`, `v₁` under Wilson's law with the couplings
    `β + h w p` less the one under Wilson's law is `h` times the third cumulant of the three
    actions within `2 h² (8 K n V₀ / β)² (8 K n M₀ / β)²`. -/
theorem wilson_abs_expCov_couplings_dial_sub_le {n M : ℕ} [NeZero M] (hn : 2 ≤ n)
    (hM : M = 2 * n) {β : ℝ} (hβ : 0 < β) {P : Finset (Plaquette4D (cube4 M))}
    (hP : P.Nonempty) {v₀ v₁ w : Plaquette4D (cube4 M) → ℝ} (h₀0 : ∀ p ∉ P, v₀ p = 0)
    (h₁0 : ∀ p ∉ P, v₁ p = 0) (hw0 : ∀ p ∉ P, w p = 0) {V₀ M₀ : ℝ} (hV₀ : 0 < V₀)
    (hM₀ : 0 < M₀) (hv₀ : ∀ p, |v₀ p| ≤ V₀) (hv₁ : ∀ p, |v₁ p| ≤ V₀) (hw : ∀ p, |w p| ≤ M₀)
    {h : ℝ} (hh : 0 < h) (hhβ : 2 * h * M₀ * (P.card : ℝ) ≤ β) :
    |expCov G (couplingAction F.wilsonPlaq fun p ↦ β + h * w p) (couplingAction F.wilsonPlaq v₀)
          (couplingAction F.wilsonPlaq v₁) -
        expCov G (couplingAction F.wilsonPlaq fun _ ↦ β) (couplingAction F.wilsonPlaq v₀)
          (couplingAction F.wilsonPlaq v₁) -
        h * expCum3 G (couplingAction F.wilsonPlaq fun _ ↦ β) (couplingAction F.wilsonPlaq v₀)
          (couplingAction F.wilsonPlaq v₁) (couplingAction F.wilsonPlaq w)| ≤
      2 * h ^ 2 * ((8 * Real.exp (25 * (d : ℝ) ^ 2) * (P.card : ℝ) * V₀ / β) *
        (8 * Real.exp (25 * (d : ℝ) ^ 2) * (P.card : ℝ) * V₀ / β) *
        (8 * Real.exp (25 * (d : ℝ) ^ 2) * (P.card : ℝ) * M₀ / β) ^ 2) := by
  have hs : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  have hs1 : ∀ u, F.wilsonPlaq u ≤ F.wilsonPlaq 1 := fun u ↦ by
    have h1 : F.wilsonPlaq 1 = (d : ℝ) := CarrierSmallBallRate4D.charPlaq_one_dim F.rep
    rw [h1]
    exact (le_abs_self _).trans (abs_charPlaq_le_dim G F.rep u)
  have hK1 : 1 ≤ Real.exp (25 * (d : ℝ) ^ 2) := Real.one_le_exp (by positivity)
  have hK0 : 0 < Real.exp (25 * (d : ℝ) ^ 2) := Real.exp_pos _
  have hnP : (0 : ℝ) < (P.card : ℝ) := Nat.cast_pos.mpr hP.card_pos
  have hS := continuous_couplingAction (N := cube4 M) hs fun _ ↦ β
  have hK := fun p (_ : p ∈ P) ↦ wilson_exp_deficit_le F hn hM hβ p
  have hpos : ∀ {A : ℝ}, 0 < A →
      0 < 8 * Real.exp (25 * (d : ℝ) ^ 2) * (P.card : ℝ) * A / β := fun hA ↦
    div_pos (mul_pos (mul_pos (mul_pos (by norm_num) hK0) hnP) hA) hβ
  have hdial : ∀ t ∈ Set.Icc 0 h, 2 * |t| * M₀ * (P.card : ℝ) ≤ β := by
    intro t ht
    rw [abs_of_nonneg ht.1]
    refine le_trans ?_ hhβ
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ht.2 two_pos.le) hM₀.le) hnP.le
  have e : (couplingAction F.wilsonPlaq fun p ↦ β + h * w p : (Link4D (cube4 M) → G) → ℝ) =
      fun U ↦ couplingAction F.wilsonPlaq (fun _ ↦ β) U + h * couplingAction F.wilsonPlaq w U := by
    funext U
    rw [couplingAction_add_mul, couplingAction_const]
  rw [e]
  exact abs_expCov_dial_sub_le hS (continuous_couplingAction hs w)
    (continuous_couplingAction hs v₀) (continuous_couplingAction hs v₁) hh (hpos hV₀) (hpos hV₀)
    (hpos hM₀)
    (fun t ht ↦ centredFourth_couplings_le hS hs hs1 hP hβ hK1 hK h₀0 hw0 hV₀ hv₀ hw (hdial t ht))
    (fun t ht ↦ centredFourth_couplings_le hS hs hs1 hP hβ hK1 hK h₁0 hw0 hV₀ hv₁ hw (hdial t ht))
    (fun t ht ↦ centredFourth_couplings_le hS hs hs1 hP hβ hK1 hK hw0 hw0 hM₀ hw hw (hdial t ht))

end Wilson

end

end Aperanton.ThirdCumulantOfThreeActionsFromThePairLawAndExponentialMomentsOfPlaquettes4D
