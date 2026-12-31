/-
  Vary just the six incident couplings, using z = (s / t) ^ 2. An exact integrated
  two-law cancellation for the finite polynomial, and a uniform bound on the
  positive kernel which multiplies a signed comparison. Includes the last
  occupied level. The signed comparison itself is an explicit hypothesis.
-/
import Aperanton.SignedOccupiedExchangeOnTheWilsonCrossingStrip4D
import Aperanton.ReflectionPlaneGaussianDominationAndBianchi4D
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

set_option linter.style.header false
set_option linter.style.setOption false

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.WilsonTimeSymmetries4D Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.Psychrotes Aperanton.LatticeStressSliceAndWard4D
open Aperanton.LinkForceSchwingerDyson4D Aperanton.ReflectionPlaneGaussianDominationAndBianchi4D
open Aperanton.OccupiedWilsonStar4D Aperanton.OccupiedStrip4D
open MeasureTheory Finset

namespace Aperanton.WardExchange4D
noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep
local notation "hχ" => continuous_charPlaq SU2Group su2FundRep
local notation "E" => ymExpect4D SU2Group χ

def poly (k : ℕ) (p : ℕ → ℝ) (z : ℝ) := ∑ j ∈ range k, p j * z ^ j

/-- The j(j + 1) multiplier, including the contact j. -/
def contact (p : ℕ → ℝ) (j : ℕ) : ℝ := (j : ℝ) * (j + 1) * p j

def invMass (k : ℕ) (p : ℕ → ℝ) : ℝ := ∑ j ∈ range k, (1 / ((j : ℝ) + 1)) * p j

def kernel (k : ℕ) (p q : ℕ → ℝ) : ℝ :=
  ∫ z in (0 : ℝ)..1, z ^ 1 * poly k p z * poly k q z

lemma cont_poly (k : ℕ) (p : ℕ → ℝ) : Continuous (poly k p) :=
  continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_id'.pow j)

private lemma product_integral (k i : ℕ) (p q : ℕ → ℝ) :
    (∫ z in (0 : ℝ)..1, z ^ i * poly k p z * poly k q z) =
      ∑ a ∈ range k, ∑ b ∈ range k, p a * q b / ((i : ℝ) + a + b + 1) := by
  let f (a b : ℕ) (z : ℝ) := p a * q b * z ^ (i + a + b)
  have he (z : ℝ) : z ^ i * poly k p z * poly k q z =
      ∑ a ∈ range k, ∑ b ∈ range k, f a b z := by
    unfold poly
    rw [mul_sum (range k) (fun j ↦ p j * z ^ j) (z ^ i), sum_mul]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun b _ ↦ ?_
    unfold f
    rw [pow_add, pow_add]
    ring
  have hc (a b : ℕ) : Continuous (f a b) := by unfold f; fun_prop
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum (f := fun a z ↦ ∑ b ∈ range k, f a b z)
    (fun a _ ↦ (continuous_finsetSum _ (fun b _ ↦ hc a b)).intervalIntegrable _ _)]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [intervalIntegral.integral_finsetSum (f := f a)
    (fun b _ ↦ (hc a b).intervalIntegrable _ _)]
  refine sum_congr rfl fun b _ ↦ ?_
  unfold f
  rw [intervalIntegral.integral_const_mul, integral_pow, one_pow, zero_pow (by omega), sub_zero]
  push_cast
  ring

/-- No cost for differentiating a denominator or dropping the last occupied index.
The mixed j * j' terms cancel at each common value of z. -/
theorem contact_identity (k : ℕ) (p q : ℕ → ℝ) :
    exchange k p q = ∫ z in (0 : ℝ)..1,
      poly k (contact p) z * poly k q z - poly k p z * poly k (contact q) z := by
  have h (v w : ℕ → ℝ) := product_integral k 0 v w
  simp only [pow_zero, one_mul, Nat.cast_zero, zero_add] at h
  have hint (v w : ℕ → ℝ) : IntervalIntegrable (fun z ↦ poly k v z * poly k w z)
      volume 0 1 := ((cont_poly k v).mul (cont_poly k w)).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub (hint (contact p) q) (hint p (contact q)),
    h, h, exchange_eq]
  unfold first mass
  rw [mul_comm (∑ j ∈ range k, (j : ℝ) * q j), sum_mul, sum_mul,
    ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun b _ ↦ ?_
  unfold contact
  field_simp
  ring

theorem kernel_bound {k : ℕ} {p q : ℕ → ℝ} (hp : ∀ j, 0 ≤ p j) (hq : ∀ j, 0 ≤ q j)
    (hm : mass k p ≤ 1) (hn : mass k q ≤ 1) :
    4 * kernel k p q ≤ invMass k p + invMass k q := by
  rw [kernel, product_integral]
  calc
    _ ≤ invMass k p * mass k q + mass k p * invMass k q := by
      unfold invMass mass
      rw [mul_sum, sum_mul, sum_mul, ← sum_add_distrib]
      refine sum_le_sum fun a _ ↦ ?_
      rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun b _ ↦ ?_
      push_cast
      have hx := mul_nonneg (mul_nonneg (hp a) (hq b)) (sq_nonneg ((a : ℝ) - b))
      field_simp
      linarith only [hx]
    _ ≤ _ := add_le_add (mul_le_of_le_one_right
      (sum_nonneg fun j _ ↦ mul_nonneg (by positivity) (hp j)) hn)
      (mul_le_of_le_one_left (sum_nonneg fun j _ ↦ mul_nonneg (by positivity) (hq j)) hm)

private lemma coeff_step (x : ℝ) (j : ℕ) :
    (2 * (j : ℝ) + 1) * (2 * j + 2) * coeff (j + 1) x = x ^ 2 * coeff j x := by
  unfold coeff
  rw [show 2 * (j + 1) = 2 * j + 1 + 1 by omega, Nat.factorial_succ (2 * j + 1),
    Nat.factorial_succ (2 * j), pow_succ, pow_succ x (2 * j)]
  push_cast
  have h : 0 < (Nat.factorial (2 * j) : ℝ) := by positivity
  field_simp
  ring

private lemma coeff_bound (x : ℝ) (j : ℕ) :
    |x| * (1 / ((j : ℝ) + 1) * coeff j x) ≤ coeff j x + coeff (j + 1) x := by
  have hsq := mul_nonneg (sq_nonneg (|x| - 2 * ((j : ℝ) + 1))) (coeff_nn j x)
  have haux : |x| * coeff j x ≤ ((j : ℝ) + 1) * (coeff j x + coeff (j + 1) x) := by
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 4 * ((j : ℝ) + 1) by positivity)
    rw [sub_sq, sq_abs] at hsq
    linarith only [hsq, coeff_step x j, mul_nonneg (show 0 ≤ 2 * ((j : ℝ) + 1) by positivity)
      (coeff_nn (j + 1) x)]
  field_simp
  linarith only [haux]

private lemma invMass_point (k : ℕ) {x c : ℝ} (hx : |x| ≤ c) :
    c * invMass k (fun j ↦ coeff j x) + 2 * (x / 2 * Real.sinh x) ≤
      (2 + c) * Real.cosh x := by
  have hc : HasSum (fun j ↦ coeff j x) (Real.cosh x) := Real.hasSum_cosh x
  have hu (l : ℕ) : ∑ j ∈ range l, coeff j x ≤ Real.cosh x := by
    have ht := (hasSum_nat_add_iff' l).mpr hc
    exact sub_nonneg.mp (hasSum_le (fun j ↦ coeff_nn (j + l) x) hasSum_zero ht)
  have hv : invMass k (fun j ↦ coeff j x) ≤ Real.cosh x := by
    refine le_trans (sum_le_sum fun j _ ↦ ?_) (hu k)
    exact mul_le_of_le_one_left (coeff_nn _ _) (by
      rw [div_le_iff₀ (by positivity)]; simp)
  have hw : |x| * invMass k (fun j ↦ coeff j x) ≤ 2 * Real.cosh x := by
    unfold invMass
    rw [mul_sum]
    refine (sum_le_sum fun j _ ↦ coeff_bound x j).trans ?_
    rw [sum_add_distrib]
    have h := hu (k + 1)
    rw [sum_range_succ'] at h
    linarith only [hu k, h, coeff_nn 0 x]
  have hh : |Real.sinh x| ≤ Real.cosh x := by
    rw [Real.sinh_eq, Real.cosh_eq, abs_le]
    constructor <;> linarith [Real.exp_pos x, Real.exp_pos (-x)]
  have hg : x * Real.sinh x ≤ |x| * Real.cosh x := (le_abs_self _).trans (by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hh (abs_nonneg x))
  linarith only [hg, hw, mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hx)]

section Geometry

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- Rectangular boxes, with a reflection plane available in each direction. -/
def Sides (N : Fin 4 → ℕ) : Prop := ∀ μ, ∃ m, N μ = 2 * m ∧ 2 ≤ m

omit [∀ μ, NeZero (N μ)] in
lemma Sides.large (h : Sides N) : ∀ μ, 2 ≤ N μ := by
  intro μ
  obtain ⟨m, he, hm⟩ := h μ
  omega

/-- Use the periodic estimate only under the original, homogeneous Wilson law. -/
theorem mean_floor (h : Sides N) {t : ℝ} (ht : 0 < t) (e : Link4D N) :
    12 * t - 2 * mean t e ≤ 12 := by
  have hp (p : Plaquette4D N) :
      t * (2 - E t N (fun U ↦ χ (plaquetteHolonomy4D U p))) ≤ 2 := by
    obtain ⟨m, he, hm⟩ := h p.2.1.1
    have hz := su2_plaquette_deficit_mean_le_two_4D (p := p) p.2.1.1 (Or.inl rfl) he hm ht
    have hpl : Continuous (fun U : Link4D N → SU2Group ↦ χ (plaquetteHolonomy4D U p)) :=
      (hχ).comp (continuous_plaquetteHolonomy4D SU2Group p)
    rw [ymExpect4D_const_mul, ymExpect4D_sub SU2Group hχ t N continuous_const hpl,
      ymExpect4D_const SU2Group hχ] at hz
    exact hz
  have hs := sum_le_sum (s := linkStaplePlaquettes N e) (fun p _ ↦ hp p)
  rw [← mul_sum, sum_sub_distrib, sum_const, card_linkStaplePlaquettes h.large,
    nsmul_eq_mul] at hs
  have he := Aperanton.Peristrophe.ymExpect4D_sum hχ t (linkStaplePlaquettes N e)
    (fun p U ↦ χ (plaquetteHolonomy4D U p))
    (fun p _ ↦ (hχ).comp (continuous_plaquetteHolonomy4D SU2Group p))
  unfold mean stapleSum
  rw [he]
  push_cast at hs
  linarith only [hs]

/-- Control of inverse occupation without any lower bound at a fixed exterior. -/
theorem inverse_bound (h : Sides N) {t : ℝ} (ht : 0 < t) (e : Link4D N) (k : ℕ) :
    12 * t * invMass k (occupied t e) ≤ 14 := by
  let v (x : ℝ) := invMass k (fun j ↦ coeff j x)
  let b (x : ℝ) := x / 2 * Real.sinh x
  have hv : Continuous v := by
    unfold v invMass coeff
    exact continuous_finsetSum _ fun _ _ ↦ by fun_prop
  have hb : Continuous b := by unfold b; fun_prop
  have he : deleted t e v = invMass k (occupied t e) :=
    deleted_sum t e k (fun j ↦ 1 / ((j : ℝ) + 1))
  have hi : deleted t e (fun x ↦ 12 * t * v x + 2 * b x) ≤
      deleted t e (fun x ↦ (2 + 12 * t) * Real.cosh x) := by
    have ha := cont_arg t e
    refine ymExpect4D_mono SU2Group hχ t N
      ((Real.continuous_exp.comp ha.neg).mul ((continuous_const.mul (hv.comp ha)).add
        (continuous_const.mul (hb.comp ha))))
      ((Real.continuous_exp.comp ha.neg).mul
        (continuous_const.mul (Real.continuous_cosh.comp ha))) ?_
    intro U
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    apply invMass_point
    rw [arg, abs_mul, abs_of_pos ht, mul_comm (12 : ℝ)]
    exact mul_le_mul_of_nonneg_left (abs_stapleSum_le h.large e U) ht.le
  have h1 : Continuous (fun x ↦ 12 * t * v x) := continuous_const.mul hv
  have h2 : Continuous (fun x ↦ 2 * b x) := continuous_const.mul hb
  rw [deleted_add t e h1 h2,
    deleted_scale, deleted_scale, deleted_scale, he, mass_complete h.large] at hi
  unfold b at hi
  rw [first_complete h.large] at hi
  linarith only [hi, mean_floor h ht e]

variable {M : Fin 4 → ℕ} [∀ μ, NeZero (M μ)]

/-- Uniform in the size, the coupling, the cut-off and the marked directions. -/
theorem wilson_kernel (hN : Sides N) (hM : Sides M) {t : ℝ} (ht : 0 < t)
    (e : Link4D N) (f : Link4D M) (k : ℕ) :
    t * kernel k (occupied t e) (occupied t f) ≤ 7 / 12 := by
  have hu := kernel_bound (occupied_nn t e) (occupied_nn t f)
    (sub_nonneg.mp (mass_tail hN.large ht.le e k).1)
    (sub_nonneg.mp (mass_tail hM.large ht.le f k).1)
  linarith only [mul_le_mul_of_nonneg_left hu ht.le,
    inverse_bound hN ht e k, inverse_bound hM ht f k]

/-- Compare the unnormalized polynomials, with the original partition functions
inside p and q. No last coefficient has been discarded in this condition. -/
def ContactBound (k : ℕ) (t δ : ℝ) (p q : ℕ → ℝ) : Prop :=
  ∀ z ∈ Set.Icc (0 : ℝ) 1,
    poly k (contact p) z * poly k q z - poly k p z * poly k (contact q) z ≤
      (t ^ 2 * δ) * (z ^ 1 * poly k p z * poly k q z)

theorem signed_comparison (hN : Sides N) (hM : Sides M) {t δ : ℝ} (ht : 0 < t)
    (hδ : 0 ≤ δ) (e : Link4D N) (f : Link4D M) (k : ℕ)
    (hc : ContactBound k t δ (occupied t e) (occupied t f)) :
    exchange k (occupied t e) (occupied t f) ≤ t * δ * (7 / 12) := by
  rw [contact_identity]
  calc
    _ ≤ t ^ 2 * δ * kernel k (occupied t e) (occupied t f) := by
      rw [kernel, ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_mono_on zero_le_one _ _ hc
      · exact (((cont_poly _ _).mul (cont_poly _ _)).sub
          ((cont_poly _ _).mul (cont_poly _ _))).intervalIntegrable _ _
      · exact (continuous_const.mul (((continuous_id'.pow 1).mul
          (cont_poly _ _)).mul (cont_poly _ _))).intervalIntegrable _ _
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_left (wilson_kernel hN hM ht e f k)
        (mul_nonneg ht.le hδ)]

end Geometry

variable {n : ℕ} [NeZero n] {l u : ℝ}

omit [NeZero n] in
lemma both_sides (hn : 4 ≤ n) (he : Even n) : Sides (boxHalf4D n) ∧ Sides (boxFull4D n) := by
  obtain ⟨m, hm⟩ := he
  constructor
  · intro μ
    fin_cases μ
    · exact ⟨m, by simp [boxHalf4D]; omega, by omega⟩
    · exact ⟨n, rfl, by omega⟩
    · exact ⟨n, rfl, by omega⟩
    · exact ⟨n, rfl, by omega⟩
  · intro μ
    refine ⟨n, ?_, by omega⟩
    fin_cases μ <;> rfl

/-- A sufficient one-sided test. The scale is independent of t. -/
def LocalTest (n : ℕ) [NeZero n] (t : ℝ) (μ : Fin 4) : Prop :=
  ContactBound (cutoff n) t (0.013368 / (n : ℝ) ^ 4)
    (occupied t ((0 : Site4D (boxHalf4D n)), μ))
    (occupied t ((0 : Site4D (boxFull4D n)), μ))

theorem point_budget (hn : 4 ≤ n) (he : Even n) {t : ℝ} (ht : 0 < t)
    (ha : 0.035 ≤ A n t) (hc : ∀ μ, LocalTest n t μ) :
    rate n t ≤ 6 * 0.0099975 := by
  obtain ⟨hH, hF⟩ := both_sides hn he
  have hm : ∑ μ : Fin 4, row n t μ ≤ 4 * (t * (0.013368 / (n : ℝ) ^ 4) * (7 / 12)) := by
    calc
      _ ≤ ∑ _μ : Fin 4, t * (0.013368 / (n : ℝ) ^ 4) * (7 / 12) := by
        refine sum_le_sum fun μ _ ↦ ?_
        exact signed_comparison hH hF ht (by positivity) _ _ _ (hc μ)
      _ = _ := by simp
  have hs := sigma_pos ha
  rw [rate, div_le_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (n : ℝ) ^ 4)).trans ?_
  have hp : 0 < (n : ℝ) := by positivity
  field_simp
  linarith only [sigma_lower ha]

theorem contact_suffices (h : Strip n l u) (he : Even n)
    (hc : ∀ t ∈ Set.Icc l u, ∀ μ, LocalTest n t μ) : balance n l u ≤ 0.0099975 := by
  have hc' (t : ℝ) (ht : t ∈ Set.Icc l u) : 0 < t := by linarith [h.left, ht.1]
  have hr := rate_integrable h
  have hle := intervalIntegral.integral_mono_on h.order hr
    (intervalIntegrable_const (c := (6 * 0.0099975 : ℝ))) (fun t ht ↦
      point_budget (by have := h.size; omega) he (hc' t ht) (h.band t ht).1 (hc t ht))
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle
  unfold balance
  linarith only [hle, h.width]

/-- A witness must occur on the actual interval, with one common auxiliary coupling. -/
theorem crossing_witness (h : Strip n l u) (he : Even n)
    (hl : A n l = 0.035) (hu : A n u = 0.10) :
    ∃ t ∈ Set.Icc l u, ∃ μ, ¬ LocalTest n t μ := by
  by_contra! hn
  exact excludes_crossing h hl (contact_suffices h he hn) hu

end
end Aperanton.WardExchange4D
