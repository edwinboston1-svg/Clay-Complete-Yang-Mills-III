/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.DerivativesOfAFreeEnergyAlongLiftsThatVanishAtRoughFields4D
/-!
# Derivatives of a free energy from bounds on an event of large probability

Namespace
`Aperanton.DerivativesOfAFreeEnergyFromBoundsOnAnEventOfLargeProbability4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`linDer` (root 2684); `BddMeas`, `potMean`, `potCov`, `potCum3` with their rules (root 2680): the
mean, the covariance and the third cumulant under the weight `exp (-Φ)`; `paramFree`, `paramMean`,
`paramCov`, `potCumFour`, `bddMeas_param` (root 2694): the free energy
`v ↦ -log ∫ exp (-P (v, ι ξ)) dμ (ξ)` and its cumulants; `LiftRule`, `liftRule_two`,
`liftRule_three`, `liftRule_four` (root 2704): the derivatives of a free energy by lifts that may
vanish at the rough points of the integration.

## What it proves

1. `NearTo b M a c f`: `|f - c| ≤ a + M b` at every point. `nearTo_of_event`: a function within `a`
   of the number `c` on an event and within `M` of it everywhere is of this kind with `b` the
   indicator of the complement. `nearLe_mul`: the product of functions of this kind.
2. `SmallWeight μ Φ b e n`: `b` has its values between zero and one and its mean under the weight
   `exp (-Φ)` is at most `e ^ n`, `0 < e ≤ 1`: for the indicator of the complement of an event, its
   probability. With `A = a + e M` for a function of the oscillation `a`:

       |mean - c| ≤ A,   |covariance| ≤ 2 A A',   |third cumulant| ≤ 6 A A' A'',
       |fourth cumulant| ≤ 26 A⁴

   (`abs_potMean_sub_le_of_nearTo`, `abs_potCov_le_of_nearTo`, `abs_potCum3_le_of_nearTo`,
   `abs_potCumFour_le_of_nearTo`, `n = 1, 2, 3, 4` in this order).
3. THE DERIVATIVES OF THE FREE ENERGY. The forces `J_i` within `a₁` of numbers on the event, the
   second functions within `a₂`, the third ones within `a₃`, the fourth one within `a₄`, all of them
   within `M` of these numbers off the event; `A_k = a_k + e M`; `c` the number of the function of
   the top order. Then the derivative of the order two, three, four of the free energy is within

       A₂ + 2 A₁²,     A₃ + 6 A₂ A₁ + 6 A₁³,     A₄ + 8 A₃ A₁ + 3 w + 36 A₂ A₁² + 26 A₁⁴

   of `c` (`abs_linDer_paramFree_two_sub_le`, `abs_linDer_paramFree_three_sub_le`,
   `abs_linDer_paramFree_four_sub_le`), `w` a bound of the three covariances of two second
   functions. THE COVARIANCES READ THE OSCILLATIONS ON THE EVENT ALONE, the size of the functions
   off the event stands with the factor `e`.

## The row

Root 2680 has the derivatives of a free energy up to the fourth order along one lift as cumulants
under the conditional law, root 2694 the same in mixed directions with their bounds by the
supremum of the functions, root 2704 the same for lifts with a cut-off. Here the supremum over all
points is replaced by the oscillation on an event of large probability.

## The constants at the values the hypotheses force

For a step of a tower at the sharpness `κ`: on the event that the fluctuation is at most
`κ^(-1/2) log κ` in the region, the forces along lifts that are exact for the quadratic part
have the oscillation `a₁` of the order of a power of `log κ`, the second functions `a₂` of the
order `κ^(1/2)` times one; the complement has a probability at most `exp (-c log² κ)`, and `M`
is of the order `κ⁴`, so `e M ≤ 1` for `e = exp (-(c/4) log² κ)`. AGAINST THE QUANTITY IT
STANDS BESIDE: the number `c` of the second order is of the size `κ`, and `A₂ + 2 A₁²` is of
the order `κ^(1/2)` times a power of `log κ`.

## The controls

`a_k = 0` and `M = 0`: the functions are constant, every covariance is zero, and the bounds read
zero beside `3 w`, where `w` may be taken zero. `b = 1`, `e = 1`: the event is empty and the
bounds are those by the supremum, `A = a + M`. A space of one point: the free energy is the
potential itself, all cumulants vanish.

## The field it works towards

The bounds of the second, third and fourth derivatives of the potential of the next level at a
clean field (the plan page of the wall, section 24.77, the order of the texts, (i)): the first
member of the class of a level, from which the chart modulus of the weight of every level is read
(the ingredient (iii-a) of root 845; parts (d1), (d2) of the rung theorem, the plan of the seven
statements, section 3), for the first clause of `CoverAnnulusOrdersLayer2AHyp` (root 2371), the
second premise of `complete_of_cold_schedule_and_annulus_orders` (root 2374).

## The names it supplies

`NearTo`; `nearTo_of_event`; `NearLe`; `nearLe_of_nearTo`; `nearLe_mul`; `SmallWeight`;
`smallWeight_mono`; `abs_potMean_le_of_abs_le_add`; `abs_potMean_le_of_nearLe`; `potMean_shift`;
`potCov_shift`; `potCum3_shift`; `potCumFour_shift_first`; `potCumFour_rotate`; `potCumFour_shift`;
`abs_potMean_sub_le_of_nearTo`; `abs_potCov_le_of_nearTo`; `abs_potCum3_le_of_nearTo`;
`abs_potCumFour_le_of_nearTo`; `abs_linDer_paramFree_sub_le`; `abs_linDer_paramMean_sub_le`;
`abs_linDer_paramFree_two_sub_le`; `abs_linDer_paramFree_three_sub_le`;
`abs_linDer_paramFree_four_sub_le`.

## The domain of the statements

Section 1: every set, all functions on it. Section 2: every probability measure, bounded measurable
functions. Section 3: every compact space with a probability measure, every real normed space of
parameters, smooth joint potentials, all families of lifts with the rules of `LiftRule`.
-/

set_option autoImplicit false

namespace Aperanton.DerivativesOfAFreeEnergyFromBoundsOnAnEventOfLargeProbability4D

open Filter Set Topology MeasureTheory Matrix Finset ComplexConjugate MvPolynomial
open scoped RealInnerProductSpace ENNReal
open Aperanton.LatticeGaugeModel4D
open Aperanton.IdentityOfAGaugeInvariantFunctionAtEveryOrderOfItsDerivativesAlongRightMoves4D
open Aperanton.DerivativesOfAFreeEnergyInMixedDirectionsAlongAnyLiftsOfTheJointPotential4D
open Aperanton.DerivativesOfAFreeEnergyAlongLiftsThatVanishAtRoughFields4D

noncomputable section

open scoped ContDiff
open Aperanton.IdentityOfAGaugeInvariantFunctionAtEveryOrderOfItsDerivativesAlongRightMoves4D
  (linDer)
open Aperanton.DerivativesUpToTheFourthOrderOfMinusTheLogarithmOfAnIntegralAlongALift4D
  (BddMeas bddMeas_const bddMeas_add bddMeas_mul bddMeas_const_mul bddMeas_sub_const potMean
    potCov potCum3 potMean_const potMean_const_mul potMean_nonneg potMean_mul_add
    potCov_eq_centred potCum3_eq_centred)
open Aperanton.DerivativesOfAFreeEnergyInMixedDirectionsAlongAnyLiftsOfTheJointPotential4D
  (paramMean paramFree paramCov paramCumThree paramCumFour potCumFour bddMeas_param)
open Aperanton.DerivativesOfAFreeEnergyAlongLiftsThatVanishAtRoughFields4D
  (LiftRule liftRule_two liftRule_three liftRule_four)

/-! ## Section 1. Functions near a number up to a function of small mean -/

section Near

variable {Ω : Type*}

/-- **A function within `a` of the number `c` up to `M` times a function `b`.** For `b` the
    indicator of the complement of an event: within `a` of `c` on the event and within `a + M`
    everywhere. -/
def NearTo (b : Ω → ℝ) (M a c : ℝ) (f : Ω → ℝ) : Prop := ∀ ξ, |f ξ - c| ≤ a + M * b ξ

theorem nearTo_of_event {S : Set Ω} {M a c : ℝ} (ha : 0 ≤ a) {f : Ω → ℝ}
    (h1 : ∀ ξ ∈ S, |f ξ - c| ≤ a) (h2 : ∀ ξ, |f ξ - c| ≤ M) :
    NearTo (Sᶜ.indicator fun _ ↦ (1 : ℝ)) M a c f := fun ξ ↦ by
  by_cases hξ : ξ ∈ S
  · have e : Sᶜ.indicator (fun _ ↦ (1 : ℝ)) ξ = 0 :=
      Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hξ) _
    rw [e, mul_zero, add_zero]
    exact h1 ξ hξ
  · have e : Sᶜ.indicator (fun _ ↦ (1 : ℝ)) ξ = 1 := Set.indicator_of_mem hξ _
    rw [e, mul_one]
    linarith [h2 ξ]

/-- The bound of a product of `k` such functions: at most `p`, up to `A - p` times `b / e ^ k`. -/
def NearLe (b : Ω → ℝ) (e : ℝ) (k : ℕ) (p A : ℝ) (g : Ω → ℝ) : Prop :=
  0 ≤ p ∧ p ≤ A ∧ ∀ ξ, |g ξ| ≤ p + (A - p) * (b ξ / e ^ k)

theorem nearLe_of_nearTo {b : Ω → ℝ} {e M a c : ℝ} (he : 0 < e) (hM : 0 ≤ M) (ha : 0 ≤ a)
    {f : Ω → ℝ} (h : NearTo b M a c f) : NearLe b e 1 a (a + e * M) fun ξ ↦ f ξ - c := by
  refine ⟨ha, le_add_of_nonneg_right (mul_nonneg he.le hM), fun ξ ↦ (h ξ).trans (le_of_eq ?_)⟩
  have e1 : e * M * (b ξ / e) = M * b ξ := by
    have h1 : e * (b ξ / e) = b ξ := mul_div_cancel₀ (b ξ) he.ne'
    linear_combination M * h1
  rw [pow_one, add_sub_cancel_left, e1]

/-- **The product of two such functions.** -/
theorem nearLe_mul {b : Ω → ℝ} (hb0 : ∀ ξ, 0 ≤ b ξ) (hb1 : ∀ ξ, b ξ ≤ 1) {e : ℝ}
    (he0 : 0 < e) (he1 : e ≤ 1) {k l : ℕ} {p A p' A' : ℝ} {g g' : Ω → ℝ}
    (h : NearLe b e k p A g) (h' : NearLe b e l p' A' g') :
    NearLe b e (k + l) (p * p') (A * A') fun ξ ↦ g ξ * g' ξ := by
  obtain ⟨h0, h1, h2⟩ := h
  obtain ⟨h0', h1', h2'⟩ := h'
  refine ⟨mul_nonneg h0 h0', mul_le_mul h1 h1' h0' (h0.trans h1), fun ξ ↦ ?_⟩
  have ek : 0 < e ^ k := pow_pos he0 k
  have el : 0 < e ^ l := pow_pos he0 l
  have ek1 : e ^ k ≤ 1 := pow_le_one₀ he0.le he1
  have el1 : e ^ l ≤ 1 := pow_le_one₀ he0.le he1
  obtain ⟨x, hx⟩ : ∃ x, x = b ξ / e ^ k := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = b ξ / e ^ l := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = b ξ / e ^ (k + l) := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by
    rw [hx]
    exact div_nonneg (hb0 ξ) ek.le
  have hz0 : 0 ≤ z := by
    rw [hz]
    exact div_nonneg (hb0 ξ) (pow_pos he0 _).le
  have e1 : z * e ^ l = x := by
    rw [hz, hx, pow_add]
    field_simp
  have e2 : z * e ^ k = y := by
    rw [hz, hy, pow_add]
    field_simp
  have e3 : z * b ξ = x * y := by
    rw [hz, hx, hy, pow_add]
    field_simp
  have xz : x ≤ z := by
    rw [← e1]
    exact mul_le_of_le_one_right hz0 el1
  have yz : y ≤ z := by
    rw [← e2]
    exact mul_le_of_le_one_right hz0 ek1
  have xyz : x * y ≤ z := by
    rw [← e3]
    exact mul_le_of_le_one_right hz0 (hb1 ξ)
  have hA : 0 ≤ A - p := sub_nonneg.mpr h1
  have hA' : 0 ≤ A' - p' := sub_nonneg.mpr h1'
  have k1 := h2 ξ
  have k2 := h2' ξ
  rw [← hx] at k1
  rw [← hy] at k2
  rw [abs_mul, ← hz]
  refine (mul_le_mul k1 k2 (abs_nonneg _) (add_nonneg h0 (mul_nonneg hA hx0))).trans ?_
  have q1 := mul_le_mul_of_nonneg_left yz (mul_nonneg h0 hA')
  have q2 := mul_le_mul_of_nonneg_left xz (mul_nonneg h0' hA)
  have q3 := mul_le_mul_of_nonneg_left xyz (mul_nonneg hA hA')
  have e4 : (p + (A - p) * x) * (p' + (A' - p') * y) =
      p * p' + p * (A' - p') * y + p' * (A - p) * x + (A - p) * (A' - p') * (x * y) := by ring
  have e5 : p * p' + (A * A' - p * p') * z =
      p * p' + p * (A' - p') * z + p' * (A - p) * z + (A - p) * (A' - p') * z := by ring
  rw [e4, e5]
  linarith

end Near

/-! ## Section 2. The means, the covariances and the cumulants of such functions -/

section Cumulants

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {Φ : Ω → ℝ}

/-- **A function of small mean under the weight `exp (-Φ)`**: values between zero and one and the
    mean at most `e ^ n`, `0 < e ≤ 1`. For the indicator of the complement of an event: the
    probability of the complement is at most `e ^ n`. -/
structure SmallWeight (Φ b : Ω → ℝ) (e : ℝ) (n : ℕ) : Prop where
  meas : BddMeas b
  nonneg : ∀ ξ, 0 ≤ b ξ
  le_one : ∀ ξ, b ξ ≤ 1
  pos : 0 < e
  small : e ≤ 1
  mean : potMean μ Φ b ≤ e ^ n

variable {μ} in
theorem smallWeight_mono {b : Ω → ℝ} {e : ℝ} {n m : ℕ} (h : SmallWeight μ Φ b e n)
    (hm : m ≤ n) : SmallWeight μ Φ b e m :=
  ⟨h.meas, h.nonneg, h.le_one, h.pos, h.small,
    h.mean.trans (pow_le_pow_of_le_one h.pos.le h.small hm)⟩

variable [IsProbabilityMeasure μ]

theorem abs_potMean_le_of_abs_le_add (hΦ : BddMeas Φ) {g b : Ω → ℝ} (hg : BddMeas g)
    (hb : BddMeas b) {p c : ℝ} (h : ∀ ξ, |g ξ| ≤ p + c * b ξ) :
    |potMean μ Φ g| ≤ p + c * potMean μ Φ b := by
  have hc := bddMeas_const (Ω := Ω) p
  have k1 := potMean_nonneg μ Φ (A := fun ξ ↦ -1 * g ξ + (c * b ξ + p)) fun ξ ↦ by
    have h1 := (abs_le.mp (h ξ)).2
    linarith
  have k2 := potMean_nonneg μ Φ (A := fun ξ ↦ 1 * g ξ + (c * b ξ + p)) fun ξ ↦ by
    have h1 := (abs_le.mp (h ξ)).1
    linarith
  rw [potMean_mul_add μ hΦ hg (bddMeas_add (bddMeas_const_mul c hb) hc),
    potMean_mul_add μ hΦ hb hc, potMean_const μ hΦ] at k1 k2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem abs_potMean_le_of_nearLe (hΦ : BddMeas Φ) {g b : Ω → ℝ} (hg : BddMeas g) {e : ℝ}
    {k : ℕ} (hb : SmallWeight μ Φ b e k) {p A : ℝ} (h : NearLe b e k p A g) :
    |potMean μ Φ g| ≤ A := by
  have ek : 0 < e ^ k := pow_pos hb.pos k
  have h1 := abs_potMean_le_of_abs_le_add μ hΦ hg hb.meas (p := p) (c := (A - p) / e ^ k)
    fun ξ ↦ (h.2.2 ξ).trans (le_of_eq (by ring))
  have h2 : (A - p) / e ^ k * potMean μ Φ b ≤ (A - p) / e ^ k * e ^ k :=
    mul_le_mul_of_nonneg_left hb.mean (div_nonneg (sub_nonneg.mpr h.2.1) ek.le)
  rw [div_mul_cancel₀ _ ek.ne'] at h2
  linarith

theorem potMean_shift (hΦ : BddMeas Φ) {A : Ω → ℝ} (hA : BddMeas A) (a : ℝ) :
    potMean μ Φ (fun ξ ↦ A ξ - a) = potMean μ Φ A - a := by
  have e : (fun ξ ↦ A ξ - a) = fun ξ ↦ 1 * A ξ + -a := funext fun ξ ↦ by ring
  rw [e, potMean_mul_add μ hΦ hA (bddMeas_const _), potMean_const μ hΦ]
  ring

theorem potCov_shift (hΦ : BddMeas Φ) {A B : Ω → ℝ} (hA : BddMeas A) (hB : BddMeas B)
    (a b : ℝ) : potCov μ Φ (fun ξ ↦ A ξ - a) (fun ξ ↦ B ξ - b) = potCov μ Φ A B := by
  rw [potCov_eq_centred μ hΦ (bddMeas_sub_const hA a) (bddMeas_sub_const hB b),
    potMean_shift μ hΦ hA, potMean_shift μ hΦ hB, potCov_eq_centred μ hΦ hA hB]
  congr 1
  funext ξ
  ring

theorem potCum3_shift (hΦ : BddMeas Φ) {A B C : Ω → ℝ} (hA : BddMeas A) (hB : BddMeas B)
    (hC : BddMeas C) (a b c : ℝ) :
    potCum3 μ Φ (fun ξ ↦ A ξ - a) (fun ξ ↦ B ξ - b) (fun ξ ↦ C ξ - c) = potCum3 μ Φ A B C := by
  rw [potCum3_eq_centred μ hΦ (bddMeas_sub_const hA a) (bddMeas_sub_const hB b)
      (bddMeas_sub_const hC c), potMean_shift μ hΦ hA, potMean_shift μ hΦ hB,
    potMean_shift μ hΦ hC, potCum3_eq_centred μ hΦ hA hB hC]
  congr 1
  funext ξ
  ring

/-- The fourth cumulant is unchanged by a constant taken from its first entry. -/
theorem potCumFour_shift_first (hΦ : BddMeas Φ) {A B C D : Ω → ℝ} (hA : BddMeas A)
    (hB : BddMeas B) (hC : BddMeas C) (hD : BddMeas D) (a : ℝ) :
    potCumFour μ Φ (fun ξ ↦ A ξ - a) B C D = potCumFour μ Φ A B C D := by
  have key : ∀ {Y X Z : Ω → ℝ}, BddMeas Y → BddMeas X → (∀ ξ, Z ξ = 1 * Y ξ + -a * X ξ) →
      potMean μ Φ Z = potMean μ Φ Y - a * potMean μ Φ X := fun {Y X Z} hY hX hZ ↦ by
    rw [funext hZ, potMean_mul_add μ hΦ hY (bddMeas_const_mul _ hX), potMean_const_mul]
    ring
  have hAB := bddMeas_mul hA hB
  have hAC := bddMeas_mul hA hC
  have hAD := bddMeas_mul hA hD
  have hBC := bddMeas_mul hB hC
  have m4 := key (Z := fun ξ ↦ (A ξ - a) * B ξ * C ξ * D ξ)
    (bddMeas_mul (bddMeas_mul hAB hC) hD) (bddMeas_mul hBC hD) fun ξ ↦ by ring
  have m3a := key (Z := fun ξ ↦ (A ξ - a) * B ξ * C ξ) (bddMeas_mul hAB hC) hBC fun ξ ↦ by ring
  have m3b := key (Z := fun ξ ↦ (A ξ - a) * B ξ * D ξ) (bddMeas_mul hAB hD)
    (bddMeas_mul hB hD) fun ξ ↦ by ring
  have m3c := key (Z := fun ξ ↦ (A ξ - a) * C ξ * D ξ) (bddMeas_mul hAC hD)
    (bddMeas_mul hC hD) fun ξ ↦ by ring
  have m2a := key (Z := fun ξ ↦ (A ξ - a) * B ξ) hAB hB fun ξ ↦ by ring
  have m2b := key (Z := fun ξ ↦ (A ξ - a) * C ξ) hAC hC fun ξ ↦ by ring
  have m2c := key (Z := fun ξ ↦ (A ξ - a) * D ξ) hAD hD fun ξ ↦ by ring
  unfold potCumFour
  rw [m4, m3a, m3b, m3c, m2a, m2b, m2c, potMean_shift μ hΦ hA]
  ring

omit [IsProbabilityMeasure μ] in
/-- The fourth cumulant is unchanged when its first entry goes to the end. -/
theorem potCumFour_rotate (A B C D : Ω → ℝ) :
    potCumFour μ Φ A B C D = potCumFour μ Φ B C D A := by
  have c4 : (fun ξ ↦ B ξ * C ξ * D ξ * A ξ) = fun ξ ↦ A ξ * B ξ * C ξ * D ξ :=
    funext fun ξ ↦ by ring
  have c3a : (fun ξ ↦ B ξ * C ξ * A ξ) = fun ξ ↦ A ξ * B ξ * C ξ := funext fun ξ ↦ by ring
  have c3b : (fun ξ ↦ B ξ * D ξ * A ξ) = fun ξ ↦ A ξ * B ξ * D ξ := funext fun ξ ↦ by ring
  have c3c : (fun ξ ↦ C ξ * D ξ * A ξ) = fun ξ ↦ A ξ * C ξ * D ξ := funext fun ξ ↦ by ring
  have c2a : (fun ξ ↦ B ξ * A ξ) = fun ξ ↦ A ξ * B ξ := funext fun ξ ↦ mul_comm _ _
  have c2b : (fun ξ ↦ C ξ * A ξ) = fun ξ ↦ A ξ * C ξ := funext fun ξ ↦ mul_comm _ _
  have c2c : (fun ξ ↦ D ξ * A ξ) = fun ξ ↦ A ξ * D ξ := funext fun ξ ↦ mul_comm _ _
  unfold potCumFour
  rw [c4, c3a, c3b, c3c, c2a, c2b, c2c]
  ring

theorem potCumFour_shift (hΦ : BddMeas Φ) {A B C D : Ω → ℝ} (hA : BddMeas A)
    (hB : BddMeas B) (hC : BddMeas C) (hD : BddMeas D) (a b c d : ℝ) :
    potCumFour μ Φ (fun ξ ↦ A ξ - a) (fun ξ ↦ B ξ - b) (fun ξ ↦ C ξ - c) (fun ξ ↦ D ξ - d) =
      potCumFour μ Φ A B C D := by
  have hB' := bddMeas_sub_const hB b
  have hC' := bddMeas_sub_const hC c
  have hD' := bddMeas_sub_const hD d
  rw [potCumFour_shift_first μ hΦ hA hB' hC' hD', potCumFour_rotate,
    potCumFour_shift_first μ hΦ hB hC' hD' hA, potCumFour_rotate,
    potCumFour_shift_first μ hΦ hC hD' hA hB, potCumFour_rotate,
    potCumFour_shift_first μ hΦ hD hA hB hC, potCumFour_rotate]

/-- The mean of a function near a number. -/
theorem abs_potMean_sub_le_of_nearTo (hΦ : BddMeas Φ) {A b : Ω → ℝ} (hA : BddMeas A) {e : ℝ}
    (hb : SmallWeight μ Φ b e 1) {M a c : ℝ} (hM : 0 ≤ M) (ha : 0 ≤ a)
    (h : NearTo b M a c A) : |potMean μ Φ A - c| ≤ a + e * M := by
  rw [← potMean_shift μ hΦ hA c]
  exact abs_potMean_le_of_nearLe μ hΦ (bddMeas_sub_const hA c) hb
    (nearLe_of_nearTo hb.pos hM ha h)

private theorem abs_mul_le_mul {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) :
    |x * y| ≤ X * Y := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

/-- **The covariance of two functions near numbers.** -/
theorem abs_potCov_le_of_nearTo (hΦ : BddMeas Φ) {A B b : Ω → ℝ} (hA : BddMeas A)
    (hB : BddMeas B) {e : ℝ} (hb : SmallWeight μ Φ b e 2) {M a a' : ℝ} (hM : 0 ≤ M)
    (ha : 0 ≤ a) (ha' : 0 ≤ a') (h : ∃ c, NearTo b M a c A) (h' : ∃ c, NearTo b M a' c B) :
    |potCov μ Φ A B| ≤ 2 * ((a + e * M) * (a' + e * M)) := by
  obtain ⟨c, h⟩ := h
  obtain ⟨c', h'⟩ := h'
  have n := nearLe_of_nearTo hb.pos hM ha h
  have n' := nearLe_of_nearTo hb.pos hM ha' h'
  have b1 := smallWeight_mono hb (Nat.le_succ 1)
  have m := bddMeas_sub_const hA c
  have m' := bddMeas_sub_const hB c'
  have k1 := abs_potMean_le_of_nearLe μ hΦ m b1 n
  have k2 := abs_potMean_le_of_nearLe μ hΦ m' b1 n'
  have k3 := abs_potMean_le_of_nearLe μ hΦ (bddMeas_mul m m') hb
    (nearLe_mul hb.nonneg hb.le_one hb.pos hb.small n n')
  have k4 := abs_mul_le_mul k1 k2
  rw [← potCov_shift μ hΦ hA hB c c']
  unfold potCov
  refine (abs_sub _ _).trans ((add_le_add k3 k4).trans (le_of_eq ?_))
  ring

private theorem abs_cum_three_le {x₀ x₁ x₂ x₃ x₄ t : ℝ} (h₀ : |x₀| ≤ t) (h₁ : |x₁| ≤ t)
    (h₂ : |x₂| ≤ t) (h₃ : |x₃| ≤ t) (h₄ : |x₄| ≤ t) :
    |x₀ - x₁ - x₂ - x₃ + 2 * x₄| ≤ 6 * t := by
  obtain ⟨a₀, b₀⟩ := abs_le.mp h₀
  obtain ⟨a₁, b₁⟩ := abs_le.mp h₁
  obtain ⟨a₂, b₂⟩ := abs_le.mp h₂
  obtain ⟨a₃, b₃⟩ := abs_le.mp h₃
  obtain ⟨a₄, b₄⟩ := abs_le.mp h₄
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **The third cumulant of three functions near numbers.** -/
theorem abs_potCum3_le_of_nearTo (hΦ : BddMeas Φ) {A B C b : Ω → ℝ} (hA : BddMeas A)
    (hB : BddMeas B) (hC : BddMeas C) {e : ℝ} (hb : SmallWeight μ Φ b e 3)
    {M a₁ a₂ a₃ : ℝ} (hM : 0 ≤ M) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (ha₃ : 0 ≤ a₃)
    (h₁ : ∃ c, NearTo b M a₁ c A) (h₂ : ∃ c, NearTo b M a₂ c B) (h₃ : ∃ c, NearTo b M a₃ c C) :
    |potCum3 μ Φ A B C| ≤ 6 * ((a₁ + e * M) * (a₂ + e * M) * (a₃ + e * M)) := by
  obtain ⟨c₁, h₁⟩ := h₁
  obtain ⟨c₂, h₂⟩ := h₂
  obtain ⟨c₃, h₃⟩ := h₃
  have n₁ := nearLe_of_nearTo hb.pos hM ha₁ h₁
  have n₂ := nearLe_of_nearTo hb.pos hM ha₂ h₂
  have n₃ := nearLe_of_nearTo hb.pos hM ha₃ h₃
  have b1 := smallWeight_mono hb (by norm_num : 1 ≤ 3)
  have b2 := smallWeight_mono hb (by norm_num : 1 + 1 ≤ 3)
  have m₁ := bddMeas_sub_const hA c₁
  have m₂ := bddMeas_sub_const hB c₂
  have m₃ := bddMeas_sub_const hC c₃
  have pr {k l : ℕ} {p q p' q' : ℝ} {g g' : Ω → ℝ} (h : NearLe b e k p q g)
      (h' : NearLe b e l p' q' g') := nearLe_mul hb.nonneg hb.le_one hb.pos hb.small h h'
  have s₁ := abs_potMean_le_of_nearLe μ hΦ m₁ b1 n₁
  have s₂ := abs_potMean_le_of_nearLe μ hΦ m₂ b1 n₂
  have s₃ := abs_potMean_le_of_nearLe μ hΦ m₃ b1 n₃
  have s₁₂ := abs_potMean_le_of_nearLe μ hΦ (bddMeas_mul m₁ m₂) b2 (pr n₁ n₂)
  have s₁₃ := abs_potMean_le_of_nearLe μ hΦ (bddMeas_mul m₁ m₃) b2 (pr n₁ n₃)
  have s₂₃ := abs_potMean_le_of_nearLe μ hΦ (bddMeas_mul m₂ m₃) b2 (pr n₂ n₃)
  have s₁₂₃ := abs_potMean_le_of_nearLe μ hΦ (bddMeas_mul (bddMeas_mul m₁ m₂) m₃) hb
    (pr (pr n₁ n₂) n₃)
  rw [← potCum3_shift μ hΦ hA hB hC c₁ c₂ c₃]
  have t := abs_cum_three_le s₁₂₃ (abs_mul_le_mul s₁₂ s₃)
    ((abs_mul_le_mul s₁₃ s₂).trans (le_of_eq (mul_right_comm _ _ _)))
    ((abs_mul_le_mul s₂₃ s₁).trans (le_of_eq (by ring)))
    (abs_mul_le_mul (abs_mul_le_mul s₁ s₂) s₃)
  refine (le_of_eq (congrArg _ ?_)).trans t
  unfold potCum3
  ring

private theorem abs_cum_four_le {x₀ x₁ x₂ x₃ x₄ y₁ y₂ y₃ z₁ z₂ z₃ z₄ z₅ z₆ w t : ℝ}
    (h₀ : |x₀| ≤ t) (h₁ : |x₁| ≤ t) (h₂ : |x₂| ≤ t) (h₃ : |x₃| ≤ t) (h₄ : |x₄| ≤ t)
    (i₁ : |y₁| ≤ t) (i₂ : |y₂| ≤ t) (i₃ : |y₃| ≤ t) (j₁ : |z₁| ≤ t) (j₂ : |z₂| ≤ t)
    (j₃ : |z₃| ≤ t) (j₄ : |z₄| ≤ t) (j₅ : |z₅| ≤ t) (j₆ : |z₆| ≤ t) (hw : |w| ≤ t) :
    |x₀ - x₁ - x₂ - x₃ - x₄ - y₁ - y₂ - y₃ + 2 * (z₁ + z₂ + z₃ + z₄ + z₅ + z₆) - 6 * w| ≤
      26 * t := by
  rw [abs_le] at *
  constructor <;> linarith [h₀.1, h₀.2, h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2, h₄.1, h₄.2, i₁.1,
    i₁.2, i₂.1, i₂.2, i₃.1, i₃.2, j₁.1, j₁.2, j₂.1, j₂.2, j₃.1, j₃.2, j₄.1, j₄.2, j₅.1, j₅.2,
    j₆.1, j₆.2, hw.1, hw.2]

/-- **The fourth cumulant of four functions near numbers.** -/
theorem abs_potCumFour_le_of_nearTo (hΦ : BddMeas Φ) {A B C D b : Ω → ℝ} (hA : BddMeas A)
    (hB : BddMeas B) (hC : BddMeas C) (hD : BddMeas D) {e : ℝ} (hb : SmallWeight μ Φ b e 4)
    {M a : ℝ} (hM : 0 ≤ M) (ha : 0 ≤ a) (h₁ : ∃ c, NearTo b M a c A)
    (h₂ : ∃ c, NearTo b M a c B) (h₃ : ∃ c, NearTo b M a c C) (h₄ : ∃ c, NearTo b M a c D) :
    |potCumFour μ Φ A B C D| ≤ 26 * (a + e * M) ^ 4 := by
  obtain ⟨c₁, h₁⟩ := h₁
  obtain ⟨c₂, h₂⟩ := h₂
  obtain ⟨c₃, h₃⟩ := h₃
  obtain ⟨c₄, h₄⟩ := h₄
  have n₁ := nearLe_of_nearTo hb.pos hM ha h₁
  have n₂ := nearLe_of_nearTo hb.pos hM ha h₂
  have n₃ := nearLe_of_nearTo hb.pos hM ha h₃
  have n₄ := nearLe_of_nearTo hb.pos hM ha h₄
  have b1 := smallWeight_mono hb (by norm_num : 1 ≤ 4)
  have b2 := smallWeight_mono hb (by norm_num : 1 + 1 ≤ 4)
  have b3 := smallWeight_mono hb (by norm_num : 1 + 1 + 1 ≤ 4)
  have m₁ := bddMeas_sub_const hA c₁
  have m₂ := bddMeas_sub_const hB c₂
  have m₃ := bddMeas_sub_const hC c₃
  have m₄ := bddMeas_sub_const hD c₄
  obtain ⟨x, hx⟩ : ∃ x, x = a + e * M := ⟨_, rfl⟩
  rw [← hx] at n₁ n₂ n₃ n₄ ⊢
  have pr {k l : ℕ} {p q p' q' : ℝ} {g g' : Ω → ℝ} (h : NearLe b e k p q g)
      (h' : NearLe b e l p' q' g') := nearLe_mul hb.nonneg hb.le_one hb.pos hb.small h h'
  have s₁ := abs_potMean_le_of_nearLe μ hΦ m₁ b1 n₁
  have s₂ := abs_potMean_le_of_nearLe μ hΦ m₂ b1 n₂
  have s₃ := abs_potMean_le_of_nearLe μ hΦ m₃ b1 n₃
  have s₄ := abs_potMean_le_of_nearLe μ hΦ m₄ b1 n₄
  have s₁₂ := abs_potMean_le_of_nearLe μ hΦ (bddMeas_mul m₁ m₂) b2 (pr n₁ n₂)
  have s₁₃ := abs_potMean_le_of_nearLe μ hΦ (bddMeas_mul m₁ m₃) b2 (pr n₁ n₃)
  have s₁₄ := abs_potMean_le_of_nearLe μ hΦ (bddMeas_mul m₁ m₄) b2 (pr n₁ n₄)
  have s₂₃ := abs_potMean_le_of_nearLe μ hΦ (bddMeas_mul m₂ m₃) b2 (pr n₂ n₃)
  have s₂₄ := abs_potMean_le_of_nearLe μ hΦ (bddMeas_mul m₂ m₄) b2 (pr n₂ n₄)
  have s₃₄ := abs_potMean_le_of_nearLe μ hΦ (bddMeas_mul m₃ m₄) b2 (pr n₃ n₄)
  have s₁₂₃ := abs_potMean_le_of_nearLe μ hΦ (bddMeas_mul (bddMeas_mul m₁ m₂) m₃) b3
    (pr (pr n₁ n₂) n₃)
  have s₁₂₄ := abs_potMean_le_of_nearLe μ hΦ (bddMeas_mul (bddMeas_mul m₁ m₂) m₄) b3
    (pr (pr n₁ n₂) n₄)
  have s₁₃₄ := abs_potMean_le_of_nearLe μ hΦ (bddMeas_mul (bddMeas_mul m₁ m₃) m₄) b3
    (pr (pr n₁ n₃) n₄)
  have s₂₃₄ := abs_potMean_le_of_nearLe μ hΦ (bddMeas_mul (bddMeas_mul m₂ m₃) m₄) b3
    (pr (pr n₂ n₃) n₄)
  have s := abs_potMean_le_of_nearLe μ hΦ
    (bddMeas_mul (bddMeas_mul (bddMeas_mul m₁ m₂) m₃) m₄) hb (pr (pr (pr n₁ n₂) n₃) n₄)
  rw [← potCumFour_shift μ hΦ hA hB hC hD c₁ c₂ c₃ c₄]
  have r3 : x * x * x * x = x ^ 4 := by ring
  have r2 : x * x * (x * x) = x ^ 4 := by ring
  have t := abs_cum_four_le (s.trans r3.le) ((abs_mul_le_mul s₁₂₃ s₄).trans r3.le)
    ((abs_mul_le_mul s₁₂₄ s₃).trans r3.le) ((abs_mul_le_mul s₁₃₄ s₂).trans r3.le)
    ((abs_mul_le_mul s₂₃₄ s₁).trans r3.le) ((abs_mul_le_mul s₁₂ s₃₄).trans r2.le)
    ((abs_mul_le_mul s₁₃ s₂₄).trans r2.le) ((abs_mul_le_mul s₁₄ s₂₃).trans r2.le)
    ((abs_mul_le_mul (abs_mul_le_mul s₁₂ s₃) s₄).trans r3.le)
    ((abs_mul_le_mul (abs_mul_le_mul s₁₃ s₂) s₄).trans r3.le)
    ((abs_mul_le_mul (abs_mul_le_mul s₁₄ s₂) s₃).trans r3.le)
    ((abs_mul_le_mul (abs_mul_le_mul s₂₃ s₁) s₄).trans r3.le)
    ((abs_mul_le_mul (abs_mul_le_mul s₂₄ s₁) s₃).trans r3.le)
    ((abs_mul_le_mul (abs_mul_le_mul s₃₄ s₁) s₂).trans r3.le)
    ((abs_mul_le_mul (abs_mul_le_mul (abs_mul_le_mul s₁ s₂) s₃) s₄).trans r3.le)
  exact t

end Cumulants

/-! ## Section 3. The derivatives of the free energy -/

section Free

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω] [CompactSpace Ω]
  [BorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {ι : Ω → F} {P : E × F → ℝ}
  {B₁ B₂ B₃ B₄ : E →L[ℝ] E} {T₁ T₂ T₃ T₄ : (E × F → ℝ) → E × F → ℝ} {J₁ J₂ J₃ J₄ : E × F → ℝ}

/-- **The first derivative of the free energy** by a rule: near the number the force is near. -/
theorem abs_linDer_paramFree_sub_le (hι : Continuous ι) (hP : ContDiff ℝ ∞ P)
    (h₁ : LiftRule μ ι P B₁ T₁ J₁) (v : E) {b : Ω → ℝ} {e : ℝ}
    (hb : SmallWeight μ (fun ξ ↦ P (v, ι ξ)) b e 1) {M a₁ c₁ : ℝ} (hM : 0 ≤ M) (ha₁ : 0 ≤ a₁)
    (H₁ : NearTo b M a₁ c₁ fun ξ ↦ J₁ (v, ι ξ)) :
    |linDer B₁ (paramFree μ ι P) v - c₁| ≤ a₁ + e * M := by
  rw [h₁.free v]
  exact abs_potMean_sub_le_of_nearTo μ (bddMeas_param hι hP.continuous v)
    (bddMeas_param hι h₁.force.continuous v) hb hM ha₁ H₁

/-- **The derivative of the mean of a function** by a rule. -/
theorem abs_linDer_paramMean_sub_le (hι : Continuous ι) (hP : ContDiff ℝ ∞ P)
    (h₁ : LiftRule μ ι P B₁ T₁ J₁) {Q : E × F → ℝ} (hQ : ContDiff ℝ ∞ Q) (v : E) {b : Ω → ℝ}
    {e : ℝ} (hb : SmallWeight μ (fun ξ ↦ P (v, ι ξ)) b e 2) {M a₁ q q₁ c : ℝ} (hM : 0 ≤ M)
    (ha₁ : 0 ≤ a₁) (hq : 0 ≤ q) (hq₁ : 0 ≤ q₁) (H₁ : ∃ c, NearTo b M a₁ c fun ξ ↦ J₁ (v, ι ξ))
    (HQ : ∃ c, NearTo b M q c fun ξ ↦ Q (v, ι ξ))
    (HQ₁ : NearTo b M q₁ c fun ξ ↦ T₁ Q (v, ι ξ)) :
    |linDer B₁ (paramMean μ ι P Q) v - c| ≤
      (q₁ + e * M) + 2 * ((q + e * M) * (a₁ + e * M)) := by
  have hΦ := bddMeas_param hι hP.continuous v
  have k₁ := abs_potMean_sub_le_of_nearTo μ hΦ
    (bddMeas_param hι (h₁.smooth Q hQ).continuous v) (smallWeight_mono hb one_le_two) hM hq₁ HQ₁
  have k₂ := abs_potCov_le_of_nearTo μ hΦ (bddMeas_param hι hQ.continuous v)
    (bddMeas_param hι h₁.force.continuous v) hb hM hq ha₁ HQ H₁
  rw [(h₁.mean Q hQ v).2]
  change |potMean μ (fun ξ ↦ P (v, ι ξ)) (fun ξ ↦ T₁ Q (v, ι ξ)) -
    potCov μ (fun ξ ↦ P (v, ι ξ)) (fun ξ ↦ Q (v, ι ξ)) (fun ξ ↦ J₁ (v, ι ξ)) - c| ≤ _
  rw [sub_right_comm]
  exact (abs_sub _ _).trans (add_le_add k₁ k₂)

/-- **THE SECOND DERIVATIVE OF THE FREE ENERGY from bounds on an event**: the force of each
    direction within `a₁` of a number, the second function within `a₂` of the number `c`, up to `M`
    on the complement. -/
theorem abs_linDer_paramFree_two_sub_le (hι : Continuous ι) (hP : ContDiff ℝ ∞ P)
    (h₁ : LiftRule μ ι P B₁ T₁ J₁) (h₂ : LiftRule μ ι P B₂ T₂ J₂) (v : E) {b : Ω → ℝ} {e : ℝ}
    (hb : SmallWeight μ (fun ξ ↦ P (v, ι ξ)) b e 2) {M a₁ a₂ c : ℝ} (hM : 0 ≤ M)
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (H₁ : ∃ c, NearTo b M a₁ c fun ξ ↦ J₁ (v, ι ξ))
    (H₂ : ∃ c, NearTo b M a₁ c fun ξ ↦ J₂ (v, ι ξ))
    (H₁₂ : NearTo b M a₂ c fun ξ ↦ T₂ J₁ (v, ι ξ)) :
    |linDer B₂ (linDer B₁ (paramFree μ ι P)) v - c| ≤ (a₂ + e * M) + 2 * (a₁ + e * M) ^ 2 := by
  have e₁ : linDer B₁ (paramFree μ ι P) = paramMean μ ι P J₁ := funext h₁.free
  rw [e₁]
  refine (abs_linDer_paramMean_sub_le hι hP h₂ h₁.force v hb hM ha₁ ha₁ ha₂ H₂ H₁ H₁₂).trans
    (le_of_eq ?_)
  ring

/-- **THE THIRD DERIVATIVE OF THE FREE ENERGY from bounds on an event**: the forces within `a₁`, the
    second functions within `a₂` of numbers, the third function within `a₃` of the number `c`, up
    to `M` on the complement of the event. THE COVARIANCES AND THE THIRD CUMULANT READ THE
    FLUCTUATIONS `a₁`, `a₂` ALONE. -/
theorem abs_linDer_paramFree_three_sub_le (hι : Continuous ι) (hP : ContDiff ℝ ∞ P)
    (h₁ : LiftRule μ ι P B₁ T₁ J₁) (h₂ : LiftRule μ ι P B₂ T₂ J₂)
    (h₃ : LiftRule μ ι P B₃ T₃ J₃) (v : E) {b : Ω → ℝ} {e : ℝ}
    (hb : SmallWeight μ (fun ξ ↦ P (v, ι ξ)) b e 3) {M a₁ a₂ a₃ c : ℝ} (hM : 0 ≤ M)
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (ha₃ : 0 ≤ a₃)
    (H₁ : ∃ c, NearTo b M a₁ c fun ξ ↦ J₁ (v, ι ξ))
    (H₂ : ∃ c, NearTo b M a₁ c fun ξ ↦ J₂ (v, ι ξ))
    (H₃ : ∃ c, NearTo b M a₁ c fun ξ ↦ J₃ (v, ι ξ))
    (H₁₂ : ∃ c, NearTo b M a₂ c fun ξ ↦ T₂ J₁ (v, ι ξ))
    (H₁₃ : ∃ c, NearTo b M a₂ c fun ξ ↦ T₃ J₁ (v, ι ξ))
    (H₂₃ : ∃ c, NearTo b M a₂ c fun ξ ↦ T₃ J₂ (v, ι ξ))
    (H₁₂₃ : NearTo b M a₃ c fun ξ ↦ T₃ (T₂ J₁) (v, ι ξ)) :
    |linDer B₃ (linDer B₂ (linDer B₁ (paramFree μ ι P))) v - c| ≤
      (a₃ + e * M) + 6 * ((a₂ + e * M) * (a₁ + e * M)) + 6 * (a₁ + e * M) ^ 3 := by
  have hΦ := bddMeas_param hι hP.continuous v
  have b1 := smallWeight_mono hb (by norm_num : 1 ≤ 3)
  have b2 := smallWeight_mono hb (by norm_num : 2 ≤ 3)
  have m {Q : E × F → ℝ} (hQ : ContDiff ℝ ∞ Q) := bddMeas_param hι hQ.continuous v
  have j₁ := h₁.force
  have j₂ := h₂.force
  have j₃ := h₃.force
  have j₁₂ := h₂.smooth _ j₁
  have k₀ := abs_potMean_sub_le_of_nearTo μ hΦ (m (h₃.smooth _ j₁₂)) b1 hM ha₃ H₁₂₃
  have k₁ := abs_potCov_le_of_nearTo μ hΦ (m j₁₂) (m j₃) b2 hM ha₂ ha₁ H₁₂ H₃
  have k₂ := abs_potCov_le_of_nearTo μ hΦ (m (h₃.smooth _ j₁)) (m j₂) b2 hM ha₂ ha₁ H₁₃ H₂
  have k₃ := abs_potCov_le_of_nearTo μ hΦ (m j₁) (m (h₃.smooth _ j₂)) b2 hM ha₁ ha₂ H₁ H₂₃
  have k₄ := abs_potCum3_le_of_nearTo μ hΦ (m j₁) (m j₂) (m j₃) hb hM ha₁ ha₁ ha₁ H₁ H₂ H₃
  rw [liftRule_three hι hP h₁ h₂ h₃ v]
  change |potMean μ (fun ξ ↦ P (v, ι ξ)) (fun ξ ↦ T₃ (T₂ J₁) (v, ι ξ)) -
    potCov μ (fun ξ ↦ P (v, ι ξ)) (fun ξ ↦ T₂ J₁ (v, ι ξ)) (fun ξ ↦ J₃ (v, ι ξ)) -
    (potCov μ (fun ξ ↦ P (v, ι ξ)) (fun ξ ↦ T₃ J₁ (v, ι ξ)) (fun ξ ↦ J₂ (v, ι ξ)) +
      potCov μ (fun ξ ↦ P (v, ι ξ)) (fun ξ ↦ J₁ (v, ι ξ)) (fun ξ ↦ T₃ J₂ (v, ι ξ)) -
      potCum3 μ (fun ξ ↦ P (v, ι ξ)) (fun ξ ↦ J₁ (v, ι ξ)) (fun ξ ↦ J₂ (v, ι ξ))
        (fun ξ ↦ J₃ (v, ι ξ))) - c| ≤ _
  obtain ⟨l₀, u₀⟩ := abs_le.mp k₀
  obtain ⟨l₁, u₁⟩ := abs_le.mp k₁
  obtain ⟨l₂, u₂⟩ := abs_le.mp k₂
  obtain ⟨l₃, u₃⟩ := abs_le.mp k₃
  obtain ⟨l₄, u₄⟩ := abs_le.mp k₄
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **THE FOURTH DERIVATIVE OF THE FREE ENERGY from bounds on an event** and from a bound `w` of the
    three covariances of two second functions. -/
theorem abs_linDer_paramFree_four_sub_le (hι : Continuous ι) (hP : ContDiff ℝ ∞ P)
    (h₁ : LiftRule μ ι P B₁ T₁ J₁) (h₂ : LiftRule μ ι P B₂ T₂ J₂)
    (h₃ : LiftRule μ ι P B₃ T₃ J₃) (h₄ : LiftRule μ ι P B₄ T₄ J₄) (v : E) {b : Ω → ℝ} {e : ℝ}
    (hb : SmallWeight μ (fun ξ ↦ P (v, ι ξ)) b e 4) {M a₁ a₂ a₃ a₄ w c : ℝ} (hM : 0 ≤ M)
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (ha₃ : 0 ≤ a₃) (ha₄ : 0 ≤ a₄)
    (H₁ : ∃ c, NearTo b M a₁ c fun ξ ↦ J₁ (v, ι ξ))
    (H₂ : ∃ c, NearTo b M a₁ c fun ξ ↦ J₂ (v, ι ξ))
    (H₃ : ∃ c, NearTo b M a₁ c fun ξ ↦ J₃ (v, ι ξ))
    (H₄ : ∃ c, NearTo b M a₁ c fun ξ ↦ J₄ (v, ι ξ))
    (H₁₂ : ∃ c, NearTo b M a₂ c fun ξ ↦ T₂ J₁ (v, ι ξ))
    (H₁₃ : ∃ c, NearTo b M a₂ c fun ξ ↦ T₃ J₁ (v, ι ξ))
    (H₁₄ : ∃ c, NearTo b M a₂ c fun ξ ↦ T₄ J₁ (v, ι ξ))
    (H₂₃ : ∃ c, NearTo b M a₂ c fun ξ ↦ T₃ J₂ (v, ι ξ))
    (H₂₄ : ∃ c, NearTo b M a₂ c fun ξ ↦ T₄ J₂ (v, ι ξ))
    (H₃₄ : ∃ c, NearTo b M a₂ c fun ξ ↦ T₄ J₃ (v, ι ξ))
    (H₁₂₃ : ∃ c, NearTo b M a₃ c fun ξ ↦ T₃ (T₂ J₁) (v, ι ξ))
    (H₁₂₄ : ∃ c, NearTo b M a₃ c fun ξ ↦ T₄ (T₂ J₁) (v, ι ξ))
    (H₁₃₄ : ∃ c, NearTo b M a₃ c fun ξ ↦ T₄ (T₃ J₁) (v, ι ξ))
    (H₂₃₄ : ∃ c, NearTo b M a₃ c fun ξ ↦ T₄ (T₃ J₂) (v, ι ξ))
    (H₁₂₃₄ : NearTo b M a₄ c fun ξ ↦ T₄ (T₃ (T₂ J₁)) (v, ι ξ))
    (W₁ : |paramCov μ ι P (T₂ J₁) (T₄ J₃) v| ≤ w) (W₂ : |paramCov μ ι P (T₃ J₁) (T₄ J₂) v| ≤ w)
    (W₃ : |paramCov μ ι P (T₄ J₁) (T₃ J₂) v| ≤ w) :
    |linDer B₄ (linDer B₃ (linDer B₂ (linDer B₁ (paramFree μ ι P)))) v - c| ≤
      (a₄ + e * M) + 8 * ((a₃ + e * M) * (a₁ + e * M)) + 3 * w +
        36 * ((a₂ + e * M) * (a₁ + e * M) ^ 2) + 26 * (a₁ + e * M) ^ 4 := by
  have hΦ := bddMeas_param hι hP.continuous v
  have b1 := smallWeight_mono hb (by norm_num : 1 ≤ 4)
  have b2 := smallWeight_mono hb (by norm_num : 2 ≤ 4)
  have b3 := smallWeight_mono hb (by norm_num : 3 ≤ 4)
  have m {Q : E × F → ℝ} (hQ : ContDiff ℝ ∞ Q) := bddMeas_param hι hQ.continuous v
  have j₁ := h₁.force
  have j₂ := h₂.force
  have j₃ := h₃.force
  have j₄ := h₄.force
  have j₁₂ := h₂.smooth _ j₁
  have j₁₃ := h₃.smooth _ j₁
  have j₂₃ := h₃.smooth _ j₂
  have k₀ := abs_potMean_sub_le_of_nearTo μ hΦ (m (h₄.smooth _ (h₃.smooth _ j₁₂))) b1 hM ha₄
    H₁₂₃₄
  have c₁ := abs_potCov_le_of_nearTo μ hΦ (m (h₃.smooth _ j₁₂)) (m j₄) b2 hM ha₃ ha₁ H₁₂₃ H₄
  have c₂ := abs_potCov_le_of_nearTo μ hΦ (m (h₄.smooth _ j₁₂)) (m j₃) b2 hM ha₃ ha₁ H₁₂₄ H₃
  have c₃ := abs_potCov_le_of_nearTo μ hΦ (m (h₄.smooth _ j₁₃)) (m j₂) b2 hM ha₃ ha₁ H₁₃₄ H₂
  have c₄ := abs_potCov_le_of_nearTo μ hΦ (m j₁) (m (h₄.smooth _ j₂₃)) b2 hM ha₁ ha₃ H₁ H₂₃₄
  have d₁ := abs_potCum3_le_of_nearTo μ hΦ (m j₁₂) (m j₃) (m j₄) b3 hM ha₂ ha₁ ha₁ H₁₂ H₃ H₄
  have d₂ := abs_potCum3_le_of_nearTo μ hΦ (m j₁₃) (m j₂) (m j₄) b3 hM ha₂ ha₁ ha₁ H₁₃ H₂ H₄
  have d₃ := abs_potCum3_le_of_nearTo μ hΦ (m j₁) (m j₂₃) (m j₄) b3 hM ha₁ ha₂ ha₁ H₁ H₂₃ H₄
  have d₄ := abs_potCum3_le_of_nearTo μ hΦ (m (h₄.smooth _ j₁)) (m j₂) (m j₃) b3 hM ha₂ ha₁
    ha₁ H₁₄ H₂ H₃
  have d₅ := abs_potCum3_le_of_nearTo μ hΦ (m j₁) (m (h₄.smooth _ j₂)) (m j₃) b3 hM ha₁ ha₂
    ha₁ H₁ H₂₄ H₃
  have d₆ := abs_potCum3_le_of_nearTo μ hΦ (m j₁) (m j₂) (m (h₄.smooth _ j₃)) b3 hM ha₁ ha₁
    ha₂ H₁ H₂ H₃₄
  have q := abs_potCumFour_le_of_nearTo μ hΦ (m j₁) (m j₂) (m j₃) (m j₄) hb hM ha₁ H₁ H₂ H₃ H₄
  rw [liftRule_four hι hP h₁ h₂ h₃ h₄ v]
  change |(potMean μ (fun ξ ↦ P (v, ι ξ)) (fun ξ ↦ T₄ (T₃ (T₂ J₁)) (v, ι ξ)) -
    potCov μ (fun ξ ↦ P (v, ι ξ)) (fun ξ ↦ T₃ (T₂ J₁) (v, ι ξ)) (fun ξ ↦ J₄ (v, ι ξ)) -
    (potCov μ (fun ξ ↦ P (v, ι ξ)) (fun ξ ↦ T₄ (T₂ J₁) (v, ι ξ)) (fun ξ ↦ J₃ (v, ι ξ)) +
      paramCov μ ι P (T₂ J₁) (T₄ J₃) v -
      potCum3 μ (fun ξ ↦ P (v, ι ξ)) (fun ξ ↦ T₂ J₁ (v, ι ξ)) (fun ξ ↦ J₃ (v, ι ξ))
        (fun ξ ↦ J₄ (v, ι ξ)))) -
    ((potCov μ (fun ξ ↦ P (v, ι ξ)) (fun ξ ↦ T₄ (T₃ J₁) (v, ι ξ)) (fun ξ ↦ J₂ (v, ι ξ)) +
        paramCov μ ι P (T₃ J₁) (T₄ J₂) v -
        potCum3 μ (fun ξ ↦ P (v, ι ξ)) (fun ξ ↦ T₃ J₁ (v, ι ξ)) (fun ξ ↦ J₂ (v, ι ξ))
          (fun ξ ↦ J₄ (v, ι ξ))) +
      (paramCov μ ι P (T₄ J₁) (T₃ J₂) v +
        potCov μ (fun ξ ↦ P (v, ι ξ)) (fun ξ ↦ J₁ (v, ι ξ)) (fun ξ ↦ T₄ (T₃ J₂) (v, ι ξ)) -
        potCum3 μ (fun ξ ↦ P (v, ι ξ)) (fun ξ ↦ J₁ (v, ι ξ)) (fun ξ ↦ T₃ J₂ (v, ι ξ))
          (fun ξ ↦ J₄ (v, ι ξ))) -
      (potCum3 μ (fun ξ ↦ P (v, ι ξ)) (fun ξ ↦ T₄ J₁ (v, ι ξ)) (fun ξ ↦ J₂ (v, ι ξ))
          (fun ξ ↦ J₃ (v, ι ξ)) +
        potCum3 μ (fun ξ ↦ P (v, ι ξ)) (fun ξ ↦ J₁ (v, ι ξ)) (fun ξ ↦ T₄ J₂ (v, ι ξ))
          (fun ξ ↦ J₃ (v, ι ξ)) +
        potCum3 μ (fun ξ ↦ P (v, ι ξ)) (fun ξ ↦ J₁ (v, ι ξ)) (fun ξ ↦ J₂ (v, ι ξ))
          (fun ξ ↦ T₄ J₃ (v, ι ξ)) -
        potCumFour μ (fun ξ ↦ P (v, ι ξ)) (fun ξ ↦ J₁ (v, ι ξ)) (fun ξ ↦ J₂ (v, ι ξ))
          (fun ξ ↦ J₃ (v, ι ξ)) (fun ξ ↦ J₄ (v, ι ξ)))) - c| ≤ _
  obtain ⟨l₀, u₀⟩ := abs_le.mp k₀
  obtain ⟨l₁, u₁⟩ := abs_le.mp c₁
  obtain ⟨l₂, u₂⟩ := abs_le.mp c₂
  obtain ⟨l₃, u₃⟩ := abs_le.mp c₃
  obtain ⟨l₄, u₄⟩ := abs_le.mp c₄
  obtain ⟨l₅, u₅⟩ := abs_le.mp d₁
  obtain ⟨l₆, u₆⟩ := abs_le.mp d₂
  obtain ⟨l₇, u₇⟩ := abs_le.mp d₃
  obtain ⟨l₈, u₈⟩ := abs_le.mp d₄
  obtain ⟨l₉, u₉⟩ := abs_le.mp d₅
  obtain ⟨r₀, s₀⟩ := abs_le.mp d₆
  obtain ⟨r₁, s₁⟩ := abs_le.mp q
  obtain ⟨r₂, s₂⟩ := abs_le.mp W₁
  obtain ⟨r₃, s₃⟩ := abs_le.mp W₂
  obtain ⟨r₄, s₄⟩ := abs_le.mp W₃
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Free

end

end Aperanton.DerivativesOfAFreeEnergyFromBoundsOnAnEventOfLargeProbability4D
