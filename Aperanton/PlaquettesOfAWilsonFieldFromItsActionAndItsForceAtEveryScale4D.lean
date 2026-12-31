/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.CancellationBetweenTheTwoWilsonTransportDerivativesAtEveryHeatStep4D

/-!
# Every plaquette of a Wilson field of SU(2) from its action and its force, at every scale

Namespace `Aperanton.PlaquettesOfAWilsonFieldFromItsActionAndItsForceAtEveryScale4D`.

## What it binds

A field `U` of SU(2) on a torus of four dimensions with any sides. `face U i j x` is the open
plaquette at `x`, the product of two links one way round less the product the other way round, so
its length is the distance of the plaquette from the unit; `mass X` is the sum of the squares of a
field over the sites; `force U j` is the covariant divergence of the plaquettes, the force of
Wilson's action on the links of the direction `j`; `rise U i` is the covariant difference in the
direction `i`; `evolve U d n` is the covariant heat semigroup of the transported walk.

## What it holds

1. THE COVARIANT HEAT SEMIGROUP AT A SITE (`resolver_site`, `evolve_long`, `resolver_split`): on a
   torus whose sides are at least `2 ^ k` the Green sum up to the time `16 · 4 ^ k` is at every site
   at most `512 + 3072 k` times the square norm, and from that time on a field is at most `1449 / 4
   ^ k` times its square norm. Split at the time `16 · 4 ^ m`, the Green sum is at most `4 ^ m`
   times the largest value plus `4347 (k - m)` times the square norm. The numbers do not read the
   field `U`.
2. THE QUADRATIC SOURCE OF THE CURL EQUATION (`mass_quadraticSource_le`, `norm_quadraticSource_le`):
   its square norm is at most 64 times the largest plaquette times the square norm of the plaquettes
   of one plane, and its values are at most 64 times the square of the largest plaquette.
3. EVERY PLAQUETTE (`face_le`): let the plaquettes of each plane have the square norm at most `S`,
   `10⁷ √S ≤ 1`, and let the force be `P + R`, where the covariant curl of `P` is at most `c` at
   every site up to a field of square norm at most `d`, and `R` has the square norm at most `r`.
   Then every plaquette is at most

       4100 √S / 4 ^ k + 3 · 4 ^ k c + 8300 (1 + k) d + 165 r .

   The smallness asked of `S` is free of `k`.
4. A FIELD WITHOUT FORCE (`face_le_of_force_zero`): a stationary field of Wilson's action with `10⁷
   √S ≤ 1` has every plaquette at most `4100 √S / 4 ^ k`, at every scale `2 ^ k` that the torus
   holds.

## From which hypotheses, and what supplies each

`S` is at most Wilson's action (`mass_face_le_action`), so the hypothesis on `S` is one on the
action alone. For a field that is least under a constraint the force is the current of the
constraint, which is split into a part with a small curl and a part that is small in the square
norm.

## The names that this module holds

`exists_reader`; `abs_pairing_le`; `evolve_site_of_spike`; `evolve_site`; `resolver_site`;
`evolve_sup`; `resolver_sup`; `resolver_rise`; `evolve_long`; `resolver_split`; `sum_sq_list_le`;
`mass_le_of_list`; `sum_loss_sq_le`; `losses`; `sum_losses_sq_le`; `oneSource_le_losses`;
`mass_oneSource_le`; `mass_quadraticSource_le`; `norm_quadraticSource_le`; `magnetic_eq`;
`mass_magnetic_le`; `green_curl_le`; `magnetic_site_le`; `lossAt_le_two_mul`; `exists_scale`;
`face_le_of_green`; `face_le`; `face_le_of_force_zero`; `mass_face_le_action`.

## The domain of the statement

Every torus of four dimensions whose sides are at least `2 ^ k`, every `k`, every field of SU(2).

## The proof

The covariant curl equation of a plaquette gives the covariant Laplacian of its closed form as the
curl of the force plus a quadratic source (`magnetic_site_le`). The heat semigroup of the
transported walk is bounded at a site by the kernel of the walk without a field, so its sum over the
times up to `4 ^ k` loses one logarithm in the square norm and none in the largest value, and the
value at the last time is read in the square norm. THE SCALE OF THE LARGEST PLAQUETTE
(`exists_scale`) takes the logarithm away from the source: with `K` the largest plaquette the
equation is read up to the time `4 ^ n`, `4 ^ n K ≤ 1`, the square `K²` of the source up to a small
part of this time and the square norm on the six steps that are left, so the source is at most `K /
5`. If the scale stops before `k`, the last value of the semigroup is a small part of `K` as well,
and only the force is left.

## The constants at the values the hypotheses force

`10⁷ √S ≤ 1` asks the action to be below `10 ^ (-14)`, at every scale. AGAINST THE QUANTITY IT
STANDS BESIDE: `√S / 4 ^ k` is the size of a plaquette of a field whose action `S` is spread over a
box of the side `2 ^ k`, so the first term is of the right order for every `k`.

## The row

Root 1952 has the covariant curl equation, the resolver and the semigroup of the transported walk.
The statement reads all plaquettes of a field from two numbers of the square norm and from the curl
of its force; the searches of 2026-12-27 over the library find no statement of this form.

## The controls

The constant field: all terms are zero. A flat torus field with one curved plane has the whole
action in that plane, so the bound of one plane by the action (`mass_face_le_action`) has the number
one: the forged claim puts one half there and is refused.

## The field it works towards

The clause on the finest plaquettes of the least field of a block step of any side, section 11.12 of
`DOCS/THE_CHANCE_OF_A_ROUGH_PLACE_AT_EVERY_OUTSIDE_RECURSION_WITH_A_HEALING_STEP_2026-12-26.md`, for
the second hypothesis of the end theorem of SU(2) (root 2935).
-/

set_option autoImplicit false

namespace Aperanton.PlaquettesOfAWilsonFieldFromItsActionAndItsForceAtEveryScale4D

noncomputable section

open Finset
open scoped Quaternion
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.StiffnessOfTheIntegratedSliceIsASecondMomentOfItsHessianKernel4D (sum_add_right_eq)
open Aperanton.TheWilsonActionAroundALinkWithSmallStapleRadius4D (unitStep)
open Aperanton.AClassDistanceLowerBoundForTheWilsonCovariantDirichletForm4D
open Aperanton.TheConditionalWilsonLawInOneDirectionOnATransverseQuadraticForm4D (Plane)
open Aperanton.FiniteRangeInversionOfTheTransverseWilsonFormInOneDirection4D
open Aperanton.TheTransverseWilsonCurrentAndItsVanishingAwayFromContact4D (spike spike_pair)
open Aperanton.TheCovariantCurlEquationForTheActualWilsonPlaquette4D (face lap4 face_anti face_self)
open Aperanton.ExactTangentContactInTheFourDimensionalWilsonCurvatureEquation4D (sum_faces)
open Aperanton.AnUnnormalizedSumOverCovariantHeatTimesForTheWilsonSlope4D
open Aperanton.CancellationOfThePrincipalWilsonContactAtAllAdjointHeatTimes4D
open Aperanton.TheAdjointCurlEquationOfTheWilsonLawWithAQuadraticSource4D
open Aperanton.HeatKernelDecayAndTransienceOfTheTransverseWilsonWalk4D
  (size size_nn cauchy spike_size mass_le)
open Aperanton.PointBoundsForTheAdjointWilsonGreenSumWithOneDerivative4D (site_green gradient)
open Aperanton.CancellationBetweenTheTwoWilsonTransportDerivativesAtEveryHeatStep4D
  (Spreads spreads_bound dyadic_nash waitTime evolve_size)
open Aperanton.Klitys (plaqSum)

local notation "G" => SU2Group
local notation "χ" => charPlaq G su2FundRep
variable {N : Fin 4 → ℕ} [∀ i, NeZero (N i)]
local notation "Λ" => Site4D N
local notation "Ω" => (Link4D N → G)
local notation "Y" => (Site4D N → ℍ)
local notation "V" => (Fintype.card (Site4D N) : ℝ)

/-! ## Section 1. Values of the covariant heat semigroup at a site -/

omit [∀ i, NeZero (N i)] in
/-- The size of a value is read by a vector of length at most one at its site. -/
theorem exists_reader (X : Y) (x : Λ) :
    ∃ v : ℍ, ‖v‖ ≤ 1 ∧ ‖X x‖ = inner ℝ v (X x) := by
  by_cases hz : X x = 0
  · exact ⟨0, by simp, by rw [hz]; simp⟩
  have h0 : ‖X x‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  refine ⟨‖X x‖⁻¹ • X x, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0]
  · rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc, inv_mul_cancel₀ h0,
      one_mul]

theorem abs_pairing_le (X Z : Y) : |pairing X Z| ≤ √(mass X) * √(mass Z) := by
  rw [← Real.sqrt_mul (mass_nn X), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (cauchy X Z)

/-- The value of an evolved field at a site, from the square norm of the evolved unit vector
    there. -/
theorem evolve_site_of_spike (U : Ω) (r : ℕ) {b : ℝ} (hb : 0 ≤ b) {x : Λ}
    (h : ∀ v : ℍ, ‖v‖ ≤ 1 → mass (evolve U 0 r (spike x v)) ≤ b ^ 2) (X : Y) :
    ‖evolve U 0 r X x‖ ≤ b * √(mass X) := by
  obtain ⟨v, hv, he⟩ := exists_reader (evolve U 0 r X) x
  rw [he, ← spike_pair, evolve_symm]
  refine (le_abs_self _).trans ((abs_pairing_le _ _).trans
    (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)))
  exact Real.sqrt_le_iff.mpr ⟨hb, h v hv⟩

theorem evolve_site (U : Ω) {p r : ℕ} {q : ℕ → ℝ} (hq : Spreads U p q) (hr : r < p) (X : Y)
    (x : Λ) : ‖evolve U 0 r X x‖ ≤ q r * √(mass X) := by
  obtain ⟨h0, h1⟩ := hq r hr
  refine evolve_site_of_spike U r h0 (fun v hv ↦ (h1 x v).trans ?_) X
  exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) hv)

/-- **THE GREEN SUM UP TO THE TIME `16 · 4 ^ k`, READ IN THE SQUARE NORM**: its values lose a number
    linear in `k`, the logarithm of the side `2 ^ k`, and nothing else. -/
theorem resolver_site (U : Ω) {k n : ℕ} (hk : ∀ i, 2 ^ k ≤ N i) (hn : n ≤ 16 * 4 ^ k) (X : Y)
    (x : Λ) : ‖resolver U n X x‖ ≤ (512 + 3072 * (k : ℝ)) * √(mass X) := by
  obtain ⟨q, hq, hs⟩ := spreads_bound U hk hn
  have h1 : resolver U n X x = (1 / 16 : ℝ) • ∑ r ∈ range n, evolve U 0 r X x := by
    rw [resolver, LinearMap.smul_apply, LinearMap.sum_apply, Pi.smul_apply, Finset.sum_apply]
  have h2 : ‖∑ r ∈ range n, evolve U 0 r X x‖ ≤ (∑ r ∈ range n, q r) * √(mass X) := by
    rw [sum_mul]
    exact (norm_sum_le _ _).trans
      (sum_le_sum fun r hr ↦ evolve_site U hq (mem_range.mp hr) X x)
  have h3 := h2.trans (mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _))
  rw [h1, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16)]
  linarith

theorem evolve_sup (U : Ω) (r : ℕ) {X : Y} {c : ℝ} (hc : ∀ x, ‖X x‖ ≤ c) (x : Λ) :
    ‖evolve U 0 r X x‖ ≤ c := by
  obtain ⟨v, hv, he⟩ := exists_reader (evolve U 0 r X) x
  have hc0 : 0 ≤ c := (norm_nonneg _).trans (hc x)
  rw [he, ← spike_pair, evolve_symm, pairing]
  calc ∑ y, inner ℝ (evolve U 0 r (spike x v) y) (X y)
      ≤ ∑ y, ‖evolve U 0 r (spike x v) y‖ * c := sum_le_sum fun y _ ↦
        (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hc y) (norm_nonneg _))
    _ = size (evolve U 0 r (spike x v)) * c := by rw [size, sum_mul]
    _ ≤ 1 * c := mul_le_mul_of_nonneg_right
        (((evolve_size U r _).trans_eq (spike_size x v)).trans hv) hc0
    _ = c := one_mul c

/-- The Green sum of a bounded field is at most the time over sixteen times its bound. -/
theorem resolver_sup (U : Ω) (n : ℕ) {X : Y} {c : ℝ} (hc : ∀ x, ‖X x‖ ≤ c) (x : Λ) :
    ‖resolver U n X x‖ ≤ n / 16 * c := by
  have h1 : resolver U n X x = (1 / 16 : ℝ) • ∑ r ∈ range n, evolve U 0 r X x := by
    rw [resolver, LinearMap.smul_apply, LinearMap.sum_apply, Pi.smul_apply, Finset.sum_apply]
  have h2 : ‖∑ r ∈ range n, evolve U 0 r X x‖ ≤ n * c := by
    refine (norm_sum_le _ _).trans ((sum_le_sum fun r _ ↦ evolve_sup U r hc x).trans (le_of_eq ?_))
    rw [sum_const, card_range, nsmul_eq_mul]
  rw [h1, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16)]
  linarith

/-- The Green sum of a covariant difference, read in the square norm, loses no logarithm. -/
theorem resolver_rise (U : Ω) {k n : ℕ} (hk : ∀ i, 2 ^ k ≤ N i) (hn : n ≤ 16 * 4 ^ k)
    (i : Fin 4) (X : Y) (x : Λ) : ‖resolver U n (rise U i X) x‖ ≤ 29 * √(mass X) :=
  (site_green U _ hk hn x).trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (gradient U X i n)) (by norm_num))

/-- **FROM THE TIME `16 · 4 ^ k` ON A FIELD IS BELOW `1449 / 4 ^ k` TIMES ITS SQUARE NORM AT EVERY
    SITE.** -/
theorem evolve_long (U : Ω) {k n : ℕ} (hk : ∀ i, 2 ^ k ≤ N i) (hn : 16 * 4 ^ k ≤ n) (X : Y)
    (x : Λ) : ‖evolve U 0 n X x‖ ≤ 1449 / 4 ^ k * √(mass X) := by
  refine evolve_site_of_spike U _ (by positivity) (fun v hv ↦ ?_) X
  have hv2 : ‖v‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hv
  by_cases h5 : 5 ≤ k
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h5
    have hj : ∀ i, 2 ^ j ≤ N i := fun i ↦
      (Nat.pow_le_pow_right (by norm_num) (by omega)).trans (hk i)
    have hw : waitTime (2 ^ j) ≤ n := by
      refine le_trans ?_ hn
      have e : ((2 : ℕ) ^ j) ^ 2 = 4 ^ j := by rw [← pow_mul, mul_comm j 2, pow_mul]; norm_num
      have e' : 16 * 4 ^ (5 + j) = 16384 * 4 ^ j := by rw [pow_add]; ring
      unfold waitTime
      rw [e, e']
      exact Nat.mul_le_mul_right _ (by norm_num)
    have h := dyadic_nash U (spike x v) hj hw
    rw [spike_size] at h
    refine h.trans ?_
    have e1 : ((2 : ℝ) ^ j) ^ 4 = (4 ^ j) ^ 2 := by
      have e0 : (4 : ℝ) ^ j = (2 ^ j) ^ 2 := by
        rw [← pow_mul, mul_comm j 2, pow_mul]
        norm_num
      rw [e0]
      ring
    have e2 : (1449 / (4 : ℝ) ^ (5 + j)) ^ 2 = 2099601 / 1048576 / (4 ^ j) ^ 2 := by
      have e0 : (4 : ℝ) ^ (5 + j) = 1024 * 4 ^ j := by
        rw [pow_add]
        norm_num
      rw [e0, div_pow, mul_pow, div_div]
      norm_num
    rw [e1, e2]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    linarith
  · have h := evolve_mass U 0 n (spike x v)
    have h1 : mass (spike x v) ≤ ‖v‖ ^ 2 := (mass_le (spike x v)).trans_eq (by rw [spike_size])
    have h2 : (4 : ℝ) ^ k ≤ 256 := by
      calc (4 : ℝ) ^ k ≤ 4 ^ 4 := pow_le_pow_right₀ (by norm_num) (by omega)
        _ = 256 := by norm_num
    have h3 : (1 : ℝ) ≤ 1449 / 4 ^ k := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have h4 : (1 : ℝ) ≤ (1449 / 4 ^ k) ^ 2 := one_le_pow₀ h3
    linarith

/-- **THE GREEN SUM SPLIT AT A TIME.** Up to the time `16 · 4 ^ m` a field is read by its largest
    value, from there to the time `16 · 4 ^ (m + b)` by its square norm, with a number linear in
    `b`. -/
theorem resolver_split (U : Ω) (m : ℕ) {X : Y} {c : ℝ} (hc : ∀ x, ‖X x‖ ≤ c) (x : Λ) :
    ∀ b : ℕ, (∀ i, 2 ^ (m + b) ≤ N i) →
      ‖resolver U (16 * 4 ^ (m + b)) X x‖ ≤ 4 ^ m * c + 4347 * b * √(mass X)
  | 0, _ => by
    refine (resolver_sup U _ hc x).trans (le_of_eq ?_)
    push_cast
    ring
  | b + 1, hb => by
    have hb' : ∀ i, 2 ^ (m + b) ≤ N i := fun i ↦
      (Nat.pow_le_pow_right (by norm_num) (by omega)).trans (hb i)
    have h1 := resolver_split U m hc x b hb'
    have e0 : 16 * 4 ^ (m + (b + 1)) = 16 * 4 ^ (m + b) + 48 * 4 ^ (m + b) := by
      rw [← add_assoc, pow_succ]
      ring
    have h (n : ℕ) : resolver U n X x = (1 / 16 : ℝ) • ∑ r ∈ range n, evolve U 0 r X x := by
      rw [resolver, LinearMap.smul_apply, LinearMap.sum_apply, Pi.smul_apply, Finset.sum_apply]
    have e : resolver U (16 * 4 ^ (m + (b + 1))) X x = resolver U (16 * 4 ^ (m + b)) X x +
        (1 / 16 : ℝ) • ∑ r ∈ range (48 * 4 ^ (m + b)),
          evolve U 0 (16 * 4 ^ (m + b) + r) X x := by
      rw [h, h, e0, sum_range_add, smul_add]
    have h0 : (4 : ℝ) ^ (m + b) ≠ 0 := by positivity
    have hn : ((48 * 4 ^ (m + b) : ℕ) : ℝ) = 48 * 4 ^ (m + b) := by norm_num
    have h2 : ‖∑ r ∈ range (48 * 4 ^ (m + b)), evolve U 0 (16 * 4 ^ (m + b) + r) X x‖ ≤
        69552 * √(mass X) := by
      refine (norm_sum_le _ _).trans ((sum_le_sum fun r _ ↦
        evolve_long U hb' (Nat.le_add_right _ r) X x).trans (le_of_eq ?_))
      rw [sum_const, card_range, nsmul_eq_mul, hn]
      calc (48 : ℝ) * 4 ^ (m + b) * (1449 / 4 ^ (m + b) * √(mass X)) =
            69552 * √(mass X) * (4 ^ (m + b) / 4 ^ (m + b)) := by ring
        _ = 69552 * √(mass X) := by rw [div_self h0, mul_one]
    have h3 : ‖(1 / 16 : ℝ) • ∑ r ∈ range (48 * 4 ^ (m + b)),
        evolve U 0 (16 * 4 ^ (m + b) + r) X x‖ ≤ 4347 * √(mass X) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16)]
      linarith
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add h1 h3).trans (le_of_eq ?_))
    push_cast
    ring

/-! ## Section 2. The square norm of the quadratic source -/

theorem sum_sq_list_le {M : ℝ} (hM : 0 ≤ M) : ∀ gs : List (Λ → ℝ),
    (∀ g ∈ gs, ∑ x, g x ^ 2 ≤ M) →
      ∑ x, ((gs.map fun g ↦ g x).sum) ^ 2 ≤ (gs.length : ℝ) ^ 2 * M
  | [], _ => by simp
  | g :: gs, h => by
      have h1 := h g (by simp)
      obtain ⟨s, hs⟩ : ∃ s : Λ → ℝ, ∀ x, s x = (gs.map fun g ↦ g x).sum := ⟨_, fun _ ↦ rfl⟩
      have h2 : ∑ x, s x ^ 2 ≤ (gs.length : ℝ) ^ 2 * M := by
        simp_rw [hs]
        exact sum_sq_list_le hM gs fun g' hg' ↦ h g' (by simp [hg'])
      have h3 : ∑ x, g x * s x ≤ gs.length * M := by
        have h4 := Finset.sum_mul_sq_le_sq_mul_sq univ g s
        have h5 : (∑ x, g x * s x) ^ 2 ≤ (gs.length * M) ^ 2 :=
          calc _ ≤ (∑ x, g x ^ 2) * ∑ x, s x ^ 2 := h4
            _ ≤ M * (gs.length ^ 2 * M) :=
                mul_le_mul h1 h2 (sum_nonneg fun _ _ ↦ sq_nonneg _) hM
            _ = _ := by ring
        exact le_of_sq_le_sq h5 (by positivity)
      have h6 : ∑ x, (g x + s x) ^ 2 =
          ∑ x, g x ^ 2 + 2 * ∑ x, g x * s x + ∑ x, s x ^ 2 := by
        rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun x _ ↦ by ring
      have h7 : ∑ x, (((g :: gs).map fun g ↦ g x).sum) ^ 2 = ∑ x, (g x + s x) ^ 2 :=
        sum_congr rfl fun x _ ↦ by simp [hs]
      rw [h7, h6, List.length_cons]
      push_cast
      nlinarith

theorem mass_le_of_list {M : ℝ} (hM : 0 ≤ M) {X : Y} (gs : List (Λ → ℝ))
    (hg : ∀ g ∈ gs, ∑ x, g x ^ 2 ≤ M) (hX : ∀ x, ‖X x‖ ≤ (gs.map fun g ↦ g x).sum) :
    mass X ≤ (gs.length : ℝ) ^ 2 * M :=
  (sum_le_sum fun x _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hX x) 2).trans
    (sum_sq_list_le hM gs hg)

section Source

variable (U : Link4D N → G) {K S : ℝ}

theorem sum_loss_sq_le (hK : ∀ a b x, ‖face U a b x‖ ≤ K) (hS : ∀ a b, mass (face U a b) ≤ S)
    (a b : Fin 4) : ∑ x, lossAt U a b x ^ 2 ≤ K ^ 2 * S :=
  calc ∑ x, lossAt U a b x ^ 2 ≤ ∑ x, K ^ 2 * ‖face U a b x‖ ^ 2 := sum_le_sum fun x _ ↦ by
        have h : ‖face U a b x‖ ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hK a b x) 2
        have h0 := sq_nonneg ‖face U a b x‖
        unfold lossAt
        nlinarith
    _ = K ^ 2 * mass (face U a b) := by
        unfold mass
        rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hS a b) (sq_nonneg K)

/-- The sixteen moved losses that bound one part of the source. -/
def losses (k i j : Fin 4) : List (Λ → ℝ) :=
  [fun x ↦ lossAt U k i (x + -unitStep k), fun x ↦ lossAt U k j (x + (-unitStep k + unitStep i)),
    fun x ↦ lossAt U i j (x + -unitStep k), fun x ↦ lossAt U i j (x + (-unitStep k + unitStep k)),
    fun x ↦ lossAt U k j (x + -unitStep k), fun x ↦ lossAt U k i (x + (-unitStep k + unitStep j)),
    fun x ↦ lossAt U k i x, fun x ↦ lossAt U k j (x + unitStep i), fun x ↦ lossAt U i j x,
    fun x ↦ lossAt U i j (x + unitStep k), fun x ↦ lossAt U k j x,
    fun x ↦ lossAt U k i (x + unitStep j), fun x ↦ lossAt U i k (x + -unitStep k),
    fun x ↦ lossAt U k j (x + (-unitStep k + unitStep i)), fun x ↦ lossAt U j k (x + -unitStep k),
    fun x ↦ lossAt U k i (x + (-unitStep k + unitStep j))]

theorem sum_losses_sq_le (hK : ∀ a b x, ‖face U a b x‖ ≤ K) (hS : ∀ a b, mass (face U a b) ≤ S)
    (k i j : Fin 4) : ∀ g ∈ losses U k i j, ∑ x, g x ^ 2 ≤ K ^ 2 * S := by
  have hsq := sum_loss_sq_le U hK hS
  have hp (a b : Fin 4) (d : Λ) : ∑ x, lossAt U a b (x + d) ^ 2 ≤ K ^ 2 * S := by
    rw [sum_add_right_eq (fun x ↦ lossAt U a b x ^ 2) d]
    exact hsq a b
  unfold losses
  refine List.forall_mem_cons.mpr ⟨hp k i (-unitStep k), ?_⟩
  refine List.forall_mem_cons.mpr ⟨hp k j (-unitStep k + unitStep i), ?_⟩
  refine List.forall_mem_cons.mpr ⟨hp i j (-unitStep k), ?_⟩
  refine List.forall_mem_cons.mpr ⟨hp i j (-unitStep k + unitStep k), ?_⟩
  refine List.forall_mem_cons.mpr ⟨hp k j (-unitStep k), ?_⟩
  refine List.forall_mem_cons.mpr ⟨hp k i (-unitStep k + unitStep j), ?_⟩
  refine List.forall_mem_cons.mpr ⟨hsq k i, ?_⟩
  refine List.forall_mem_cons.mpr ⟨hp k j (unitStep i), ?_⟩
  refine List.forall_mem_cons.mpr ⟨hsq i j, ?_⟩
  refine List.forall_mem_cons.mpr ⟨hp i j (unitStep k), ?_⟩
  refine List.forall_mem_cons.mpr ⟨hsq k j, ?_⟩
  refine List.forall_mem_cons.mpr ⟨hp k i (unitStep j), ?_⟩
  refine List.forall_mem_cons.mpr ⟨hp i k (-unitStep k), ?_⟩
  refine List.forall_mem_cons.mpr ⟨hp k j (-unitStep k + unitStep i), ?_⟩
  refine List.forall_mem_cons.mpr ⟨hp j k (-unitStep k), ?_⟩
  refine List.forall_mem_cons.mpr ⟨hp k i (-unitStep k + unitStep j), ?_⟩
  exact fun _ h ↦ absurd h List.not_mem_nil

omit [∀ (i : Fin 4), NeZero (N i)] in
theorem oneSource_le_losses (k i j : Fin 4) (x : Λ) :
    ‖oneSource U k i j x‖ ≤ ((losses U k i j).map fun g ↦ g x).sum := by
  refine (source_bound U k i j x).trans (le_of_eq ?_)
  simp only [losses, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cubeBudget,
    sub_eq_add_neg, add_assoc]
  ring

theorem mass_oneSource_le (hK : ∀ a b x, ‖face U a b x‖ ≤ K)
    (hS : ∀ a b, mass (face U a b) ≤ S) (k i j : Fin 4) :
    mass (oneSource U k i j) ≤ 256 * (K ^ 2 * S) := by
  have hS0 : 0 ≤ S := (mass_nn (face U 0 0)).trans (hS 0 0)
  have h := mass_le_of_list (by positivity) (X := oneSource U k i j) (losses U k i j)
    (sum_losses_sq_le U hK hS k i j) (oneSource_le_losses U k i j)
  refine h.trans (le_of_eq ?_)
  have e : (losses U k i j).length = 16 := rfl
  rw [e]
  push_cast
  ring

/-- **THE SQUARE NORM OF THE QUADRATIC SOURCE** is at most `64` times the largest open plaquette
    times the square norm of the plaquettes of one plane. -/
theorem mass_quadraticSource_le (hK : ∀ a b x, ‖face U a b x‖ ≤ K)
    (hS : ∀ a b, mass (face U a b) ≤ S) (i j : Fin 4) :
    mass (quadraticSource U i j) ≤ 4096 * (K ^ 2 * S) := by
  have hS0 : 0 ≤ S := (mass_nn (face U 0 0)).trans (hS 0 0)
  have h := mass_le_of_list (M := 256 * (K ^ 2 * S)) (by positivity) (X := quadraticSource U i j)
    [fun x ↦ ‖oneSource U 0 i j x‖, fun x ↦ ‖oneSource U 1 i j x‖, fun x ↦ ‖oneSource U 2 i j x‖,
      fun x ↦ ‖oneSource U 3 i j x‖]
    (by
      intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl <;> exact mass_oneSource_le U hK hS _ i j)
    (fun x ↦ by
      rw [quadraticSource, Finset.sum_apply]
      refine (norm_sum_le _ _).trans (le_of_eq ?_)
      rw [Fin.sum_univ_four]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      ring)
  refine h.trans (le_of_eq ?_)
  simp only [List.length_cons, List.length_nil]
  push_cast
  ring

omit [∀ (i : Fin 4), NeZero (N i)] in
/-- The quadratic source is at most `64` times the square of the largest open plaquette. -/
theorem norm_quadraticSource_le (hK : ∀ a b x, ‖face U a b x‖ ≤ K) (i j : Fin 4) (x : Λ) :
    ‖quadraticSource U i j x‖ ≤ 64 * K ^ 2 := by
  have hl : ∀ a b x, lossAt U a b x ≤ K ^ 2 := fun a b x ↦
    pow_le_pow_left₀ (norm_nonneg _) (hK a b x) 2
  have hb : ∀ k x, cubeBudget U k i j x ≤ 6 * K ^ 2 := by
    intro k x
    unfold cubeBudget
    linarith [hl k i x, hl k j (x + unitStep i), hl i j x, hl i j (x + unitStep k), hl k j x,
      hl k i (x + unitStep j)]
  have h1 : ∀ k, ‖oneSource U k i j x‖ ≤ 16 * K ^ 2 := by
    intro k
    refine (source_bound U k i j x).trans ?_
    linarith [hb k (x - unitStep k), hb k x, hl i k (x - unitStep k),
      hl k j (x - unitStep k + unitStep i), hl j k (x - unitStep k),
      hl k i (x - unitStep k + unitStep j)]
  rw [quadraticSource, Finset.sum_apply]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun k _ ↦ h1 k).trans (le_of_eq ?_))
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

end Source

/-! ## Section 3. The closed plaquette at a site from the curl equation -/

omit [∀ (i : Fin 4), NeZero (N i)] in
/-- The curl equation solved by the Green sum up to a time `n`. -/
theorem magnetic_eq (U : Ω) (n : ℕ) (i j : Fin 4) :
    magnetic U i j = evolve U 0 n (magnetic U i j) +
      resolver U n (rise U i (force U j) - rise U j (force U i)) +
        resolver U n (quadraticSource U i j) := by
  have h := resolver_lap U n (magnetic U i j)
  rw [adjoint_curl, map_add] at h
  rw [add_assoc, h]
  abel

theorem mass_magnetic_le (U : Ω) (i j : Fin 4) : mass (magnetic U i j) ≤ mass (face U i j) :=
  sum_le_sum fun x _ ↦ pow_le_pow_left₀ (norm_nonneg _) (magnetic_bound U i j x) 2

/-- **THE GREEN SUM OF THE CURL OF THE FORCE** at a site, from a part `P` of the force whose curl is
    bounded at every site up to a field `Z` that is small in the square norm, and a part `R` of the
    force that is small in the square norm. -/
theorem green_curl_le (U : Ω) {k : ℕ} (hk : ∀ i, 2 ^ k ≤ N i)
    {P R : Fin 4 → Y} (hf : ∀ j, force U j = P j + R j) {Z : Fin 4 → Fin 4 → Y} {c d r : ℝ}
    (hc : ∀ i j x, ‖(rise U i (P j) - rise U j (P i) - Z i j) x‖ ≤ c)
    (hd : ∀ i j, √(mass (Z i j)) ≤ d) (hr : ∀ j, √(mass (R j)) ≤ r)
    (i j : Fin 4) (x : Λ) :
    ‖resolver U (16 * 4 ^ k) (rise U i (force U j) - rise U j (force U i)) x‖ ≤
      4 ^ k * c + (512 + 3072 * (k : ℝ)) * d + 58 * r := by
  have e2 : rise U i (force U j) - rise U j (force U i) =
      (rise U i (P j) - rise U j (P i) - Z i j) + Z i j + (rise U i (R j) - rise U j (R i)) := by
    rw [hf i, hf j, map_add, map_add]
    abel
  rw [e2, map_add, map_add, map_sub (resolver U (16 * 4 ^ k)) (rise U i (R j)), Pi.add_apply,
    Pi.add_apply, Pi.sub_apply]
  have h3 := resolver_sup U (16 * 4 ^ k) (hc i j) x
  have h7 := (resolver_site U hk le_rfl (Z i j) x).trans
    (mul_le_mul_of_nonneg_left (hd i j) (by positivity))
  have h4 := (resolver_rise U hk le_rfl i (R j) x).trans
    (mul_le_mul_of_nonneg_left (hr j) (by norm_num))
  have h5 := (resolver_rise U hk le_rfl j (R i) x).trans
    (mul_le_mul_of_nonneg_left (hr i) (by norm_num))
  have e3 : ((16 * 4 ^ k : ℕ) : ℝ) / 16 * c = 4 ^ k * c := by push_cast; ring
  rw [e3] at h3
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h3 h7))
    ((norm_sub_le _ _).trans ?_))
  linarith

/-- **THE CLOSED PLAQUETTE AT EVERY SITE** from the square norm of the plaquettes, a bound `B` of
    the Green sum of the curl of the force, and the largest plaquette `K`, whose square is read up
    to the time `4 ^ m` and which stands beside the square norm afterwards. -/
theorem magnetic_site_le (U : Ω) {k m b : ℕ} (hk : ∀ i, 2 ^ k ≤ N i) (hkm : k = m + b) {K S B : ℝ}
    (hK0 : 0 ≤ K) (hK : ∀ a b x, ‖face U a b x‖ ≤ K) (hS : ∀ a b, mass (face U a b) ≤ S)
    (i j : Fin 4) (x : Λ)
    (hB : ‖resolver U (16 * 4 ^ k) (rise U i (force U j) - rise U j (force U i)) x‖ ≤ B) :
    ‖magnetic U i j x‖ ≤ 1449 / 4 ^ k * √S + B +
      (4 ^ m * (64 * K ^ 2) + 4347 * b * (64 * (K * √S))) := by
  have hS0 : 0 ≤ S := (mass_nn (face U 0 0)).trans (hS 0 0)
  have e := congrFun (magnetic_eq U (16 * 4 ^ k) i j) x
  rw [Pi.add_apply, Pi.add_apply] at e
  have h1 : ‖evolve U 0 (16 * 4 ^ k) (magnetic U i j) x‖ ≤ 1449 / 4 ^ k * √S :=
    (evolve_long U hk le_rfl _ x).trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt ((mass_magnetic_le U i j).trans (hS i j))) (by positivity))
  have h6 : ‖resolver U (16 * 4 ^ k) (quadraticSource U i j) x‖ ≤
      4 ^ m * (64 * K ^ 2) + 4347 * b * (64 * (K * √S)) := by
    subst hkm
    refine (resolver_split U m (norm_quadraticSource_le U hK i j) x b hk).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity)))
    refine Real.sqrt_le_iff.mpr ⟨by positivity, (mass_quadraticSource_le U hK hS i j).trans ?_⟩
    rw [mul_pow, mul_pow, Real.sq_sqrt hS0]
    norm_num
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 hB)) h6)

/-! ## Section 4. Every plaquette from the action and the force -/

omit [∀ (i : Fin 4), NeZero (N i)] in
theorem lossAt_le_two_mul (U : Ω) {i j : Fin 4} {x : Λ} (h : lossAt U i j x ≤ 2) :
    lossAt U i j x ≤ 2 * ‖magnetic U i j x‖ ^ 2 := by
  have h1 := magnetic_square U i j x
  have h0 : 0 ≤ lossAt U i j x := sq_nonneg _
  nlinarith

/-- The scale of a number `K ≤ 1`: a step `n ≤ k` with `4 ^ n K ≤ 1` which is the last one, or after
    which `4 ^ (n + 1) K` is above one. -/
theorem exists_scale {K : ℝ} (hK : K ≤ 1) (k : ℕ) :
    ∃ n, n ≤ k ∧ 4 ^ n * K ≤ 1 ∧ (n = k ∨ 1 < 4 ^ (n + 1) * K) := by
  induction k with
  | zero => exact ⟨0, le_rfl, by rw [pow_zero, one_mul]; exact hK, Or.inl rfl⟩
  | succ k ih =>
    obtain ⟨n, h1, h2, h3⟩ := ih
    rcases h3 with h3 | h3
    · rw [h3] at h2
      by_cases h : 4 ^ (k + 1) * K ≤ 1
      · exact ⟨k + 1, le_rfl, h, Or.inl rfl⟩
      · exact ⟨k, Nat.le_succ k, h2, Or.inr (not_le.mp h)⟩
    · exact ⟨n, h1.trans (Nat.le_succ k), h2, Or.inr h3⟩

/-- **EVERY PLAQUETTE OF AN SU(2) FIELD FROM ITS ACTION AND A GREEN SUM.** Let every side of the
    torus be at least `2 ^ k`, let the open plaquettes of each plane have a square norm at most `S`,
    with `10⁷ √S ≤ 1`, and let the Green sums of the curl of the force up to the times
    `16 · 4 ^ n`, `n ≤ k`, be at most `B` at every site. Then every plaquette is at most
    `4100 √S / 4 ^ k + 2.1 B`. The smallness of `S` does not read `k`. -/
theorem face_le_of_green (U : Ω) {k : ℕ} (hk : ∀ i, 2 ^ k ≤ N i) {S : ℝ}
    (hS : ∀ a b, mass (face U a b) ≤ S) (hs : 10000000 * √S ≤ 1) {B : ℝ}
    (hB : ∀ n ≤ k, ∀ i j x,
      ‖resolver U (16 * 4 ^ n) (rise U i (force U j) - rise U j (force U i)) x‖ ≤ B)
    (i j : Fin 4) (x : Λ) :
    ‖face U i j x‖ ≤ 4100 / 4 ^ k * √S + 21 / 10 * B := by
  have hS0 : 0 ≤ S := (mass_nn (face U 0 0)).trans (hS 0 0)
  have hq0 : 0 ≤ √S := Real.sqrt_nonneg S
  have hq1 : √S ≤ 1 / 10000000 := by linarith
  have hS1 : S ≤ 1 := by
    have h1 := pow_le_pow_left₀ hq0 hq1 2
    rw [Real.sq_sqrt hS0] at h1
    exact h1.trans (by norm_num)
  obtain ⟨⟨a, e, y⟩, -, hy⟩ := Finset.exists_max_image
    (Finset.univ : Finset (Fin 4 × Fin 4 × Site4D N))
    (fun t ↦ ‖face U t.1 t.2.1 t.2.2‖) Finset.univ_nonempty
  set K : ℝ := ‖face U a e y‖ with hKdef
  have hK : ∀ a' b' x', ‖face U a' b' x'‖ ≤ K := fun a' b' x' ↦
    hy (a', b', x') (Finset.mem_univ _)
  have hK0 : 0 ≤ K := norm_nonneg _
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Nat.zero_le k) 0 0 x)
  have hone : K ^ 2 ≤ S :=
    (Finset.single_le_sum (f := fun x ↦ ‖face U a e x‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ y)).trans (hS a e)
  have hKS : K ≤ √S := Real.le_sqrt_of_sq_le hone
  -- the scale of the largest plaquette
  obtain ⟨n, hnk, hn1, hn2⟩ := exists_scale (K := K) (by linarith) k
  obtain ⟨m, b, hmb, hb6, hm⟩ : ∃ m b : ℕ, n = m + b ∧ b ≤ 6 ∧ 4 ^ m * K ≤ 1 / 4096 := by
    by_cases h : n ≤ 6
    · exact ⟨0, n, (zero_add n).symm, h, by rw [pow_zero, one_mul]; linarith⟩
    · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (not_le.mp h).le
      refine ⟨m, 6, hm, le_rfl, ?_⟩
      have h6 : (4 : ℝ) ^ 6 = 4096 := by norm_num
      rw [hm, pow_add, h6] at hn1
      linarith
  have hkn : ∀ i, 2 ^ n ≤ N i := fun i ↦
    (Nat.pow_le_pow_right (by norm_num) hnk).trans (hk i)
  have hmag := magnetic_site_le U hkn hmb hK0 hK hS a e y (hB n hnk a e y)
  have hl : lossAt U a e y ≤ 2 := by
    have h1 : lossAt U a e y = K ^ 2 := rfl
    linarith
  have h2 : K ^ 2 ≤ 2 * ‖magnetic U a e y‖ ^ 2 := lossAt_le_two_mul U hl
  have h3 : K ≤ 71 / 50 * ‖magnetic U a e y‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow]
    have := sq_nonneg ‖magnetic U a e y‖
    linarith
  -- the source is a small part of the largest plaquette
  have h4 : 4 ^ m * (64 * K ^ 2) + 4347 * (b : ℝ) * (64 * (K * √S)) ≤ K * (1 / 5) := by
    have h5 : 4 ^ m * (64 * K ^ 2) ≤ 1 / 64 * K := by
      have h7 := mul_le_mul_of_nonneg_right hm hK0
      calc 4 ^ m * (64 * K ^ 2) = 64 * (4 ^ m * K * K) := by ring
        _ ≤ 64 * (1 / 4096 * K) := mul_le_mul_of_nonneg_left h7 (by norm_num)
        _ = 1 / 64 * K := by ring
    have h6 : 4347 * (b : ℝ) * (64 * (K * √S)) ≤ 17 / 100 * K := by
      have hb : (b : ℝ) ≤ 6 := by exact_mod_cast hb6
      have h8 := mul_le_mul_of_nonneg_right hb (mul_nonneg hK0 hq0)
      have h9 := mul_le_mul_of_nonneg_left hq1 hK0
      calc 4347 * (b : ℝ) * (64 * (K * √S)) = 278208 * ((b : ℝ) * (K * √S)) := by ring
        _ ≤ 278208 * (6 * (K * √S)) := mul_le_mul_of_nonneg_left h8 (by norm_num)
        _ = 1669248 * (K * √S) := by ring
        _ ≤ 1669248 * (K * (1 / 10000000)) := mul_le_mul_of_nonneg_left h9 (by norm_num)
        _ ≤ 17 / 100 * K := by linarith
    linarith
  have h7 : K ≤ 2 * (1449 / 4 ^ n * √S + B) := by linarith
  -- from the scale `n` to the scale `k`
  have g3 : (0 : ℝ) ≤ 1 / 4 ^ k * √S := by positivity
  have e1 : 4100 / 4 ^ k * √S = 4100 * (1 / 4 ^ k * √S) := by ring
  refine (hK i j x).trans ?_
  rw [e1]
  rcases hn2 with hn2 | hn2
  · have e2 : 1449 / 4 ^ n * √S = 1449 * (1 / 4 ^ k * √S) := by
      rw [hn2]
      ring
    rw [e2] at h7
    linarith
  · have e3 : 1449 / 4 ^ n * √S ≤ 1 / 1000 * K := by
      have h8 : 1 / (4 : ℝ) ^ n ≤ 4 * K := by
        rw [div_le_iff₀ (by positivity)]
        rw [pow_succ] at hn2
        linarith
      have h9 := mul_le_mul h8 hq1 hq0 (by positivity)
      calc 1449 / 4 ^ n * √S = 1449 * (1 / 4 ^ n * √S) := by ring
        _ ≤ 1449 * (4 * K * (1 / 10000000)) := mul_le_mul_of_nonneg_left h9 (by norm_num)
        _ ≤ 1 / 1000 * K := by linarith
    linarith

/-- **EVERY PLAQUETTE OF AN SU(2) FIELD FROM ITS ACTION AND ITS FORCE.** Let every side of the torus
    be at least `2 ^ k`, let the open plaquettes of each plane have a square norm at most `S`, with
    `10⁷ √S ≤ 1`, and let the force be `P + R`, the curl of `P` at most `c` at every site up to a
    field that is at most `d` in the square norm, `R` at most `r` in the square norm. Then every
    plaquette is at most `4100 √S / 4 ^ k + 3 · 4 ^ k c + 8300 (1 + k) d + 165 r`. -/
theorem face_le (U : Ω) {k : ℕ} (hk : ∀ i, 2 ^ k ≤ N i) {S : ℝ}
    (hS : ∀ a b, mass (face U a b) ≤ S) (hs : 10000000 * √S ≤ 1)
    {P R : Fin 4 → Y} (hf : ∀ j, force U j = P j + R j) {Z : Fin 4 → Fin 4 → Y} {c d r : ℝ}
    (hc : ∀ i j x, ‖(rise U i (P j) - rise U j (P i) - Z i j) x‖ ≤ c)
    (hd : ∀ i j, √(mass (Z i j)) ≤ d) (hr : ∀ j, √(mass (R j)) ≤ r)
    (i j : Fin 4) (x : Λ) :
    ‖face U i j x‖ ≤
      4100 / 4 ^ k * √S + 3 * 4 ^ k * c + 8300 * (1 + k) * d + 165 * r := by
  have hc0 : 0 ≤ c := (norm_nonneg _).trans (hc 0 0 x)
  have hr0 : 0 ≤ r := (Real.sqrt_nonneg _).trans (hr 0)
  have hd0 : 0 ≤ d := (Real.sqrt_nonneg _).trans (hd 0 0)
  have h := face_le_of_green U hk hS hs
    (B := 4 ^ k * c + (512 + 3072 * (k : ℝ)) * d + 58 * r) (fun n hn i j x ↦ ?_) i j x
  · have g4 : (0 : ℝ) ≤ 4 ^ k * c := by positivity
    have g5 : (0 : ℝ) ≤ k * d := by positivity
    linarith
  · have hkn : ∀ i, 2 ^ n ≤ N i := fun i ↦
      (Nat.pow_le_pow_right (by norm_num) hn).trans (hk i)
    refine (green_curl_le U hkn hf hc hd hr i j x).trans ?_
    have g1 := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hn) hc0
    have g2 := mul_le_mul_of_nonneg_right (by exact_mod_cast hn : (n : ℝ) ≤ k) hd0
    linarith

/-- **A FIELD WITHOUT FORCE.** Every plaquette of a stationary field of the Wilson action, on a
    torus whose sides are at least `2 ^ k`, is at most `4100 √S / 4 ^ k` when `10⁷ √S ≤ 1`, for
    every `k`. -/
theorem face_le_of_force_zero (U : Ω) {k : ℕ} (hk : ∀ i, 2 ^ k ≤ N i) {S : ℝ}
    (hS : ∀ a b, mass (face U a b) ≤ S) (hs : 10000000 * √S ≤ 1)
    (hf : ∀ j, force U j = 0) (i j : Fin 4) (x : Λ) :
    ‖face U i j x‖ ≤ 4100 / 4 ^ k * √S := by
  have h := face_le U hk hS hs (P := fun _ ↦ 0) (R := fun _ ↦ 0) (Z := fun _ _ ↦ 0) (c := 0)
    (d := 0) (r := 0) (fun j ↦ by rw [hf j, add_zero]) (fun i j x ↦ by simp)
    (fun i j ↦ by simp [mass]) (fun j ↦ by simp [mass]) i j x
  linarith

/-- The square norm of the open plaquettes of one ordered pair of directions is at most the Wilson
    action, the sum over all plaquettes of two minus the trace. -/
theorem mass_face_le_action (U : Ω) (a b : Fin 4) :
    mass (face U a b) ≤ 12 * V - plaqSum χ U := by
  rw [← sum_faces]
  have hp (p : Plane) : mass (face U p.val.1 p.val.2) ≤
      ∑ p : Plane, mass (face U p.val.1 p.val.2) :=
    Finset.single_le_sum (f := fun p : Plane ↦ mass (face U p.val.1 p.val.2))
      (fun _ _ ↦ mass_nn _) (Finset.mem_univ p)
  rcases lt_trichotomy a b with h | h | h
  · exact hp ⟨(a, b), h⟩
  · subst h
    rw [face_self]
    refine le_trans (le_of_eq ?_) (Finset.sum_nonneg fun _ _ ↦ mass_nn _)
    simp [mass]
  · refine le_trans (le_of_eq ?_) (hp ⟨(b, a), h⟩)
    rw [face_anti U a b]
    simp [mass]

end

end Aperanton.PlaquettesOfAWilsonFieldFromItsActionAndItsForceAtEveryScale4D
