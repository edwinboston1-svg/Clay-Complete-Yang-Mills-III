import Aperanton.StrictVacuumResponseOfSpatiallySmearedWilsonSquares4D

/-!
# An earlier-time normalization and the actual one-step quotient

The normalization reads two strictly earlier reflected pairs. Log convexity
extrapolates a lower bound to a later physical separation, without giving
an upper bound. The cost of bounding the earlier normalized response is
tracked separately. All powers here are powers of the divided kernel.
-/

noncomputable section

open MeasureTheory Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.BondMoveDecimation4D (integrable_of_continuous_compact)
open Aperanton.NormalizedReplicaIdentityForTheWilsonMeasure4D
open Aperanton.OnePinnedSliceAndTheWilsonVacuumFraction4D
open Aperanton.TheWholeThermalRemainderOfTheExactWilsonTransfer4D
open Aperanton.AllTimesForTheCenteredWilsonTransferAtOneColdBox4D
open Aperanton.WeightedGramBlocks (integral_mul_sq_le)

namespace Aperanton.WilsonSquareSignal

section Prices

variable {E : ℕ → ℝ}

theorem propagates (hn : ∀ j, 0 ≤ E j)
    (hc : ∀ j, E (j + 1) ^ 2 ≤ E j * E (j + 2)) (hf : 0 < E 1) :
    ∀ j, 0 < E j := by
  have h (j : ℕ) : 0 < E (j + 1) := by
    induction j with
    | zero => exact hf
    | succ j ih =>
      exact pos_of_mul_pos_right ((sq_pos_of_pos ih).trans_le (hc j)) (hn j)
  rintro (_|j)
  · exact pos_of_mul_pos_left ((sq_pos_of_pos hf).trans_le (hc 0)) (hn 2)
  · exact h j

/-- Logarithmic loss per step, measured between reflected pairs at d and 2d. -/
def loss (E : ℕ → ℝ) (d : ℕ) := (Real.log (E d) - Real.log (E (2*d))) / d

/-- Field multiplier. Neither the requested response at 4d nor any later
response occurs in this definition. -/
def strength (E : ℕ → ℝ) (d : ℕ) := E d / (E (2*d) * Real.sqrt (E (2*d)))

theorem price (hp : ∀ j, 0 < E j) (d : ℕ) :
    strength E d ^ 2 * E (2*d) = (E d / E (2*d)) ^ 2 := by
  rw [strength, div_pow, mul_pow, Real.sq_sqrt (hp _).le, div_pow]
  have h := hp (2*d)
  field_simp

theorem step_floor (hp : ∀ j, 0 < E j) (hc : ∀ j, E (j + 1) ^ 2 ≤ E j * E (j + 2))
    {d : ℕ} (hd : 0 < d) {j : ℕ} (hj : 2 * d ≤ j) :
    Real.exp (-loss E d) * E j ≤ E (j + 1) := by
  let D := fun k ↦ Real.log (E (k+1)) - Real.log (E k)
  have hm : Monotone D := by
    apply monotone_nat_of_le_succ
    intro i
    have h := Real.log_le_log (sq_pos_of_pos (hp _)) (hc i)
    rw [Real.log_pow, Real.log_mul (hp i).ne' (hp _).ne', Nat.cast_ofNat] at h
    unfold D
    change Real.log (E (i+1)) - Real.log (E i) ≤ Real.log (E (i+2)) - Real.log (E (i+1))
    linarith
  have h (k : ℕ) (hk : k ≤ d) :
      Real.log (E (d+k)) - Real.log (E d) ≤ (k : ℝ) * D j := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hh := hm (show d+k ≤ j by omega)
      rw [Nat.cast_succ, add_mul, one_mul, ← Nat.add_assoc]
      exact (le_trans (le_of_eq (by unfold D; ring :
        Real.log (E (d+k+1)) - Real.log (E d) =
          (Real.log (E (d+k)) - Real.log (E d)) + D (d+k)))
        (add_le_add (ih (by omega)) hh))
  have hh := h d le_rfl
  rw [← two_mul, mul_comm (d : ℝ)] at hh
  have hu : -loss E d ≤ D j := by
    rw [loss, ← neg_div, neg_sub]
    exact (div_le_iff₀ (by positivity)).mpr hh
  rw [← Real.log_le_log_iff (mul_pos (Real.exp_pos _) (hp _)) (hp _),
    Real.log_mul (Real.exp_pos _).ne' (hp _).ne', Real.log_exp]
  exact le_sub_iff_add_le.mp hu

theorem later_floor (hp : ∀ j, 0 < E j) (hc : ∀ j, E (j + 1) ^ 2 ≤ E j * E (j + 2))
    {d : ℕ} (hd : 0 < d) (n : ℕ) :
    Real.exp (-(n : ℝ) * loss E d) ≤ strength E d ^ 2 * E (4*d+n) := by
  have h (i : ℕ) : Real.exp (-(i : ℝ) * loss E d) * E (2*d) ≤ E (2*d+i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.cast_succ, show -((i : ℝ)+1) * loss E d =
        -loss E d + -(i : ℝ) * loss E d by ring, Real.exp_add, mul_assoc, ← Nat.add_assoc]
      exact (mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le).trans
        (step_floor hp hc hd (by omega))
  have hh := mul_le_mul_of_nonneg_left (h (2*d+n)) (sq_nonneg (strength E d))
  rw [show 2*d+(2*d+n) = 4*d+n by omega, mul_left_comm, price hp, Nat.cast_add,
    show -(((2*d : ℕ) : ℝ) + (n : ℝ)) * loss E d =
      -(n : ℝ) * loss E d + 2 * (Real.log (E (2*d)) - Real.log (E d)) by
        push_cast
        unfold loss
        field_simp
        ring, Real.exp_add, mul_assoc, two_mul (Real.log _ - Real.log _),
        Real.exp_add, Real.exp_sub,
        Real.exp_log (hp _), Real.exp_log (hp _)] at hh
  refine le_trans (le_of_eq ?_) hh
  have h₁ := hp d
  have h₂ := hp (2*d)
  field_simp

theorem rate_of_price (hp : ∀ j, 0 < E j) {d : ℕ} (hd : 0 < d) {B : ℝ}
    (h : strength E d ^ 2 * E (2 * d) ≤ B) :
    loss E d ≤ (4 * Real.log B) * (1 / (8 * (d : ℝ))) := by
  rw [price hp] at h
  have hh := Real.log_le_log (sq_pos_of_pos (div_pos (hp _) (hp _))) h
  rw [Real.log_pow, Nat.cast_ofNat, Real.log_div (hp _).ne' (hp _).ne'] at hh
  rw [loss, div_le_iff₀ (by positivity)]
  convert (show Real.log (E d) - Real.log (E (2*d)) ≤ Real.log B / 2 by linarith) using 1
  field_simp
  ring

end Prices

section Kernel

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [SecondCountableTopology Y]
  [MeasurableSpace Y] [BorelSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]
  {w : Y → Y → ℝ}

def form (w : Y → Y → ℝ) (f : Y → ℝ) := ∫ x, f x * evolve μ w f x ∂μ

def quotient (w : Y → Y → ℝ) (f : Y → ℝ) := form μ w f / energy μ f

def series (w : Y → Y → ℝ) (f : Y → ℝ) (i : ℕ) :=
  energy μ ((evolve μ w)^[i] f)

theorem quadratic (hw : Continuous (Function.uncurry w)) (hs : ∀ x y, w x y = w y x)
    (hp : ∀ g, Continuous g → 0 ≤ form μ w g)
    {f : Y → ℝ} (hf : Continuous f) (c : ℝ) :
    0 ≤ form μ w (evolve μ w f) - 2 * c * energy μ (evolve μ w f) +
      c ^ 2 * form μ w f := by
  let g := evolve μ w f
  have hg := evolve_cont μ hw hf
  have ht := evolve_cont μ hw hg
  have he (x : Y) : evolve μ w (fun y ↦ g y - c * f y) x =
      evolve μ w g x - c * g x := by
    have hx : Continuous (w x) := hw.comp (continuous_const.prodMk continuous_id)
    change (∫ y, w x y * (g y - c * f y) ∂μ) = evolve μ w g x - c * evolve μ w f x
    simp_rw [mul_sub, mul_left_comm (w x _) c]
    erw [integral_sub (integrable_of_continuous_compact _ (hx.mul hg))
      (integrable_of_continuous_compact _ ((continuous_const (y := c)).mul (hx.mul hf)))]
    simp only [Pi.mul_apply, integral_const_mul, evolve]
    rfl
  have hl := hp (fun y ↦ g y - c * f y) (hg.sub (continuous_const.mul hf))
  have eq (x : Y) : (g x - c * f x) * evolve μ w (fun y ↦ g y - c * f y) x =
      (g x * evolve μ w g x - c * (g x * g x)) -
      (c * (f x * evolve μ w g x) - c ^ 2 * (f x * g x)) := by
    rw [he]
    ring
  unfold form at hl
  simp_rw [eq] at hl
  have h₀ := integrable_of_continuous_compact μ (hg.mul ht)
  have h₁ := integrable_of_continuous_compact μ (continuous_const (y := c) |>.mul (hg.mul hg))
  have h₂ := integrable_of_continuous_compact μ (continuous_const (y := c) |>.mul (hf.mul ht))
  have h₃ := integrable_of_continuous_compact μ (continuous_const (y := c^2) |>.mul (hf.mul hg))
  dsimp only [g] at hl
  erw [integral_sub (h₀.sub h₁) (h₂.sub h₃)] at hl
  simp only [Pi.sub_apply, Pi.mul_apply] at hl
  erw [integral_sub h₀ h₁, integral_sub h₂ h₃] at hl
  simp only [Pi.mul_apply, integral_const_mul] at hl
  rw [symmetry μ hw hs hf hg] at hl
  unfold form energy
  simp only [sq]
  linarith only [hl]

theorem form_bounds (hw : Continuous (Function.uncurry w)) (hs : ∀ x y, w x y = w y x)
    (hp : ∀ g, Continuous g → 0 ≤ form μ w g)
    (hb : ∀ g, Continuous g → energy μ (evolve μ w g) ≤ energy μ g)
    {f : Y → ℝ} (hf : Continuous f) :
    energy μ (evolve μ w f) ≤ form μ w f ∧ form μ w f ≤ energy μ f ∧
    form μ w f ^ 2 ≤ energy μ f * energy μ (evolve μ w f) := by
  have cs (g : Y → ℝ) (hg : Continuous g) : form μ w g ^ 2 ≤
      energy μ g * energy μ (evolve μ w g) := by
    simpa only [form, energy, sq] using integral_mul_sq_le μ hg (evolve_cont μ hw hg)
  have ub (g : Y → ℝ) (hg : Continuous g) : form μ w g ≤ energy μ g := by
    have h := (cs g hg).trans (mul_le_mul_of_nonneg_left (hb g hg) (energy_nonneg μ _))
    rw [← sq (energy μ g)] at h
    exact (le_abs_self _).trans ((sq_le_sq.mp h).trans_eq (abs_of_nonneg (energy_nonneg μ _)))
  exact ⟨by linarith only [quadratic μ hw hs hp hf 1, ub _ (evolve_cont μ hw hf)],
    ub _ hf, cs _ hf⟩

theorem quotient_rises (hw : Continuous (Function.uncurry w)) (hs : ∀ x y, w x y = w y x)
    (hp : ∀ g, Continuous g → 0 ≤ form μ w g)
    {f : Y → ℝ} (hf : Continuous f) (h₀ : 0 < energy μ f)
    (h₁ : 0 < energy μ (evolve μ w f)) :
    quotient μ w f ≤ quotient μ w (evolve μ w f) := by
  let q := quotient μ w f
  have hq : 0 ≤ q := div_nonneg (hp f hf) h₀.le
  have hc : form μ w f ^ 2 ≤ energy μ f * energy μ (evolve μ w f) := by
    simpa only [form, energy, sq] using integral_mul_sq_le μ hf (evolve_cont μ hw hf)
  have hu : q * form μ w f ≤ energy μ (evolve μ w f) := by
    rw [show q = form μ w f / energy μ f from rfl, div_mul_eq_mul_div,
      div_le_iff₀ h₀, ← sq, mul_comm (energy μ (evolve μ w f)) (energy μ f)]
    exact hc
  change q ≤ _ / _
  rw [le_div_iff₀ h₁]
  linarith only [quadratic μ hw hs hp hf q, mul_le_mul_of_nonneg_left hu hq]

omit [TopologicalSpace Y] [CompactSpace Y] [SecondCountableTopology Y] [BorelSpace Y]
  [IsProbabilityMeasure μ] in
theorem scaled_iterate (w : Y → Y → ℝ) (l : ℝ) (f : Y → ℝ) (n : ℕ) (x : Y) :
    (evolve μ (fun z y ↦ w z y / l))^[n] f x = (evolve μ w)^[n] f x / l ^ n := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ']
    unfold evolve at ih ⊢
    simp_rw [ih, div_mul_div_comm, integral_div]

theorem shift_pair (hw : Continuous (Function.uncurry w)) (hs : ∀ x y, w x y = w y x)
    {f g : Y → ℝ} (hf : Continuous f) (hg : Continuous g) (n : ℕ) :
    (∫ x, f x * (evolve μ w)^[n] g x ∂μ) =
      ∫ x, (evolve μ w)^[n] f x * g x ∂μ := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih (evolve_cont μ hw hg), Function.iterate_succ_apply',
      symmetry μ hw hs (iterate_cont μ hw hf n) hg]

theorem even_pair (hw : Continuous (Function.uncurry w)) (hs : ∀ x y, w x y = w y x)
    {f : Y → ℝ} (hf : Continuous f) (n : ℕ) :
    (∫ x, f x * (evolve μ w)^[n+n] f x ∂μ) = series μ w f n := by
  simp_rw [Function.iterate_add_apply]
  rw [shift_pair μ hw hs hf (iterate_cont μ hw hf n)]
  simp only [series, energy, sq]

end Kernel

end Aperanton.WilsonSquareSignal
