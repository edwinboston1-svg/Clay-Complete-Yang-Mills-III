import Aperanton.FourStepCrossRatioForTheSU2WilsonLineInExternalFields4D
import Aperanton.ReplicaExchangeAlongAnInteriorSequenceOfWilsonBonds4D

/-!
# Loss of endpoint dependence on a Wilson line with arbitrary staples

The four-step estimate controls all ratios of transition rows, also
after weighting the rows by a common positive function. The contraction
below uses the square root of the cross ratio. It holds for inhomogeneous
products with arbitrary positive weights at the intervening sites.
-/

noncomputable section

open MeasureTheory Filter Topology
open Aperanton.LatticeGaugeModel4D
open Aperanton.FourStepCrossRatioForTheSU2WilsonLineInExternalFields4D
  (Gauge Staples lineKernel line_pos line_cont wilson_cross_ratio mass mass_pos mass_le)
open Aperanton.ReplicaExchangeAlongAnInteriorSequenceOfWilsonBonds4D (refined_band)
open Aperanton.VanishingPlaquetteThresholdOnTheFixedWilsonIntervals4D (band)

namespace Aperanton.LossOfBoundaryDependenceAlongAStapledSU2WilsonLine4D

theorem comparison {a b c d R : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hR : 1 ≤ R) (h : a * d ≤ R ^ 2 * (b * c)) :
    (R + 1) * (a * d - b * c) ≤ (R - 1) * ((a + b) * (c + d)) := by
  have hp : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hf : 2 * (a * d) ≤ R * (a * c + b * d) := by
    have he := mul_le_mul_of_nonneg_right h (mul_nonneg ha hd)
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [he, sq_nonneg (R * (a * c - b * d))]
  have hm := mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr hR)
  apply le_of_mul_le_mul_left _ hp
  linarith only [h, hm]

section Integral

variable {X : Type} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]

private lemma cInt {f : X → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem weighed_cross {f g p q : X → ℝ} {R : ℝ}
    (hf : Continuous f) (hg : Continuous g) (hp : Continuous p) (hq : Continuous q)
    (hp' : ∀ x, 0 ≤ p x) (hq' : ∀ x, 0 ≤ q x)
    (h : ∀ x y, f x * g y ≤ R ^ 2 * (g x * f y)) :
    (∫ x, f x * p x ∂μ) * (∫ y, g y * q y ∂μ) ≤
      R ^ 2 * ((∫ y, f y * q y ∂μ) * (∫ x, g x * p x ∂μ)) := by
  rw [mul_comm (∫ y, f y * q y ∂μ), ← integral_mul_const, ← integral_mul_const,
    ← integral_const_mul]
  refine integral_mono (cInt ((hf.mul hp).mul continuous_const))
    (cInt (continuous_const.mul ((hg.mul hp).mul continuous_const))) fun x ↦ ?_
  dsimp only
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  refine integral_mono (cInt (continuous_const.mul (hg.mul hq)))
    (cInt (continuous_const.mul (continuous_const.mul (hf.mul hq)))) fun y ↦ ?_
  linarith only [mul_le_mul_of_nonneg_right (h x y) (mul_nonneg (hp' x) (hq' y))]

theorem contraction {f g u : X → ℝ} {R m M : ℝ}
    (hf : Continuous f) (hg : Continuous g) (hu : Continuous u)
    (hf' : ∀ x, 0 ≤ f x) (hg' : ∀ x, 0 ≤ g x) (hR : 1 ≤ R)
    (h : ∀ x y, f x * g y ≤ R ^ 2 * (g x * f y))
    (hm : m < M) (hl : ∀ x, m ≤ u x) (hh : ∀ x, u x ≤ M) :
    (R + 1) * ((∫ x, f x * u x ∂μ) * (∫ x, g x ∂μ) -
      (∫ x, f x ∂μ) * (∫ x, g x * u x ∂μ)) ≤
      (R - 1) * (M - m) * (∫ x, f x ∂μ) * (∫ x, g x ∂μ) := by
  have hu₁ : Continuous (fun x ↦ u x - m) := hu.sub continuous_const
  have hu₂ : Continuous (fun x ↦ M - u x) := continuous_const.sub hu
  have h₁ (x) := sub_nonneg.mpr (hl x)
  have h₂ (x) := sub_nonneg.mpr (hh x)
  have he := weighed_cross (μ := μ) hf hg hu₁ hu₂ h₁ h₂ h
  have ht := comparison (integral_nonneg (fun x ↦ mul_nonneg (hf' x) (h₁ x)))
    (integral_nonneg (fun x ↦ mul_nonneg (hf' x) (h₂ x)))
    (integral_nonneg (fun x ↦ mul_nonneg (hg' x) (h₁ x)))
    (integral_nonneg (fun x ↦ mul_nonneg (hg' x) (h₂ x))) hR he
  have lo (v : X → ℝ) (hv : Continuous v) :
      (∫ x, v x * (u x - m) ∂μ) = (∫ x, v x * u x ∂μ) - (∫ x, v x ∂μ) * m := by
    simp_rw [mul_sub]
    have hi : Integrable (fun x ↦ v x * u x) μ := cInt (hv.mul hu)
    rw [integral_sub hi ((cInt hv).mul_const m), integral_mul_const]
  have up (v : X → ℝ) (hv : Continuous v) :
      (∫ x, v x * (M - u x) ∂μ) = (∫ x, v x ∂μ) * M - (∫ x, v x * u x ∂μ) := by
    simp_rw [mul_sub]
    have hi : Integrable (fun x ↦ v x * u x) μ := cInt (hv.mul hu)
    rw [integral_sub ((cInt hv).mul_const M) hi, integral_mul_const]
  rw [lo _ hf, up _ hf, lo _ hg, up _ hg] at ht
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hm)
  linarith only [ht]

end Integral

local notation "G" => SU2Group
local notation "ν" => probHaar G
abbrev K := G → G → ℝ

def Positive (k : K) : Prop := Continuous (Function.uncurry k) ∧ ∀ x y, 0 < k x y

theorem Positive.left {k : K} (h : Positive k) (x : G) : Continuous (k x) :=
  h.1.comp (f := fun y : G ↦ (x,y)) (continuous_const.prodMk continuous_id)

theorem Positive.right {k : K} (h : Positive k) (y : G) : Continuous (fun x ↦ k x y) :=
  h.1.comp (f := fun x : G ↦ (x,y)) (continuous_id.prodMk continuous_const)

def Cross (a : ℝ) (k : K) : Prop :=
  ∀ x y z w, k x z * k y w ≤ a * (k x w * k y z)

def join (p q : K) (x z : G) := ∫ y, p x y * q y z ∂ν

theorem Positive.join {p q : K} (hp : Positive p) (hq : Positive q) : Positive (join p q) := by
  have hf (x z : G) : Continuous (fun y ↦ p x y * q y z) := (hp.left x).mul (hq.right z)
  constructor
  · refine continuous_integral_compact ν (fun a : G × G ↦ fun y ↦ p a.1 y * q y a.2) ?_
    exact (hp.1.comp ((continuous_fst.fst).prodMk continuous_snd)).mul
      (hq.1.comp (continuous_snd.prodMk continuous_fst.snd))
  · intro x z
    exact integral_pos_of_integrable_nonneg_nonzero (hf x z) (cInt (hf x z))
      (fun y ↦ (mul_pos (hp.2 x y) (hq.2 y z)).le)
      (show p x 1 * q 1 z ≠ 0 from (mul_pos (hp.2 _ _) (hq.2 _ _)).ne')

theorem contraction_factor {R : ℝ} (hR : 1 ≤ R) :
    R - 1 ≤ (R + 1) * Real.exp (-(1 / R)) := by
  have hr : 0 < R := by linarith
  have hi : 1 / R ≤ 1 := (div_le_iff₀ hr).mpr (by linarith)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity))
  field_simp
  linarith

/-- The left endpoint has already propagated through p. Passing through q
multiplies its excess over one by at most exp(-1/R). -/
theorem contract_join {R a : ℝ} (hR : 1 ≤ R) (ha : 0 < a)
    {p q : K} (hp : Positive p) (hq : Positive q)
    (hp' : Cross (1 + a) p) (hq' : Cross (R ^ 2) q) :
    Cross (1 + a * Real.exp (-(1 / R))) (join p q) := by
  intro x y z w
  let u (b : G) := p x b / p y b
  have hu : Continuous u := (hp.left x).div (hp.left y) (fun b ↦ (hp.2 _ b).ne')
  obtain ⟨b,_,hb⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hu.continuousOn
  let m := u b
  have hm : 0 < m := div_pos (hp.2 _ _) (hp.2 _ _)
  have hl (v) : m ≤ u v := hb (Set.mem_univ v)
  have hh (v) : u v ≤ (1 + a) * m := by
    dsimp only [m,u]
    rw [← mul_div_assoc, div_le_div_iff₀ (hp.2 _ _) (hp.2 _ _), mul_assoc]
    exact hp' x y v b
  let f (t : G) (v : G) := p y v * q v t
  have hf (t) : Continuous (f t) := (hp.left y).mul (hq.right t)
  have hf' (t v) : 0 ≤ f t v := (mul_pos (hp.2 _ _) (hq.2 _ _)).le
  have he (i j) : f z i * f w j ≤ R ^ 2 * (f w i * f z j) := by
    have hv := mul_le_mul_of_nonneg_left (hq' i j z w) (mul_nonneg (hp.2 y i).le (hp.2 y j).le)
    unfold f
    linarith only [hv]
  have hc := contraction (μ := ν) (hf z) (hf w) hu (hf' z) (hf' w) hR he
    (show m < (1 + a) * m by nlinarith) hl hh
  have hy (t) : ∫ v, f t v ∂ν = join p q y t := rfl
  have hx (t) : ∫ v, f t v * u v ∂ν = join p q x t := by
    refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
    dsimp only [u, f]
    have ht := hp.2 y v
    field_simp
  rw [hx, hx, hy, hy] at hc
  have hb' : m * join p q y w ≤ join p q x w := by
    rw [← hy, ← hx, ← integral_const_mul]
    refine integral_mono (cInt (continuous_const.mul (hf w))) (cInt ((hf w).mul hu)) ?_
    intro v
    exact (mul_comm _ _).le.trans (mul_le_mul_of_nonneg_left (hl v) (hf' w v))
  have hi := (hp.join hq).2 y z
  have hr : 0 < R + 1 := by linarith
  have hh₁ := mul_le_mul_of_nonneg_right hb' (mul_nonneg
    (mul_nonneg (sub_nonneg.mpr hR) ha.le) hi.le)
  have hh₂ := mul_le_mul_of_nonneg_right (contraction_factor hR)
    (mul_pos (mul_pos ha ((hp.join hq).2 x w)) hi).le
  apply le_of_mul_le_mul_left _ hr
  linarith only [hc, hh₁, hh₂]

def productKernel (k : ℕ → K) : ℕ → K
  | 0 => k 0
  | n + 1 => join (productKernel k n) (k (n + 1))

theorem positive_product {k : ℕ → K} (h : ∀ i, Positive (k i)) (n : ℕ) :
    Positive (productKernel k n) := by
  induction n with
  | zero => exact h 0
  | succ n ih => exact ih.join (h _)

def excess (R : ℝ) (n : ℕ) := R ^ 2 * Real.exp (-(n : ℝ) / R)

theorem product_bound {R : ℝ} (hR : 1 ≤ R) {k : ℕ → K}
    (h : ∀ i, Positive (k i)) (hc : ∀ i, Cross (R ^ 2) (k i)) (n : ℕ) :
    Cross (1 + excess R n) (productKernel k n) := by
  have hr : 0 < R := lt_of_lt_of_le zero_lt_one hR
  induction n with
  | zero =>
    intro x y z w
    refine (hc 0 x y z w).trans (mul_le_mul_of_nonneg_right ?_
      (mul_pos ((h 0).2 _ _) ((h 0).2 _ _)).le)
    simp [excess]
  | succ n ih =>
    have he : excess R (n + 1) = excess R n * Real.exp (-(1 / R)) := by
      unfold excess
      rw [mul_assoc, ← Real.exp_add, Nat.cast_succ]
      congr 2
      ring
    rw [he]
    exact contract_join hR (show 0 < excess R n by unfold excess; positivity)
      (positive_product h n) (h _) ih (hc _)

def factor (t : ℝ) := Real.exp (5 / 2 * t) / mass

theorem factor_ge {t : ℝ} (ht : 0 ≤ t) : 1 ≤ factor t := by
  rw [factor, le_div_iff₀ mass_pos, one_mul]
  exact mass_le.trans (Real.one_le_exp (by positivity))

/-- A weight at the left endpoint of a block is completely arbitrary.
In particular, the remaining one-site staples can be included here. -/
structure Piece where
  d : Gauge
  s : Staples
  u : C(G, ℝ)
  pos : ∀ x, 0 < u x

def step (t : ℝ) (p : Piece) (x z : G) := p.u x * lineKernel t p.d p.s x z

theorem step_positive (t : ℝ) (p : Piece) : Positive (step t p) :=
  ⟨(p.u.continuous.comp continuous_fst).mul (line_cont _ _ _),
    fun _ _ ↦ mul_pos (p.pos _) (line_pos _ _ _ _ _)⟩

theorem step_bound {t : ℝ} (ht : 0 ≤ t) (p : Piece) : Cross (factor t ^ 2) (step t p) := by
  intro x y z w
  unfold step
  rw [mul_mul_mul_comm, mul_mul_mul_comm (p.u x) (lineKernel t p.d p.s x w),
    mul_left_comm (factor t ^ 2)]
  refine mul_le_mul_of_nonneg_left ?_ (mul_pos (p.pos _) (p.pos _)).le
  rw [factor, div_pow, ← mul_div_right_comm, le_div_iff₀ (pow_pos mass_pos 2),
    sq (Real.exp _), ← Real.exp_add, show 5 / 2 * t + 5 / 2 * t = 5 * t by ring,
    mul_comm _ (mass ^ 2)]
  exact wilson_cross_ratio ht p.d p.s x y z w

def line (t : ℝ) (p : ℕ → Piece) := productKernel fun i ↦ step t (p i)

theorem line_bound {t : ℝ} (ht : 0 ≤ t) (p : ℕ → Piece) (n : ℕ) :
    Cross (1 + excess (factor t) n) (line t p n) :=
  product_bound (factor_ge ht) (fun i ↦ step_positive _ (p i)) (fun i ↦ step_bound ht (p i)) n

theorem factor_upper {t : ℝ} {j : ℕ} (hj : 2000000 ≤ j) (hβ : t ∈ band j)
    (hj' : 400 * (1 / mass) ≤ (j : ℝ)) :
    factor t ≤ Real.exp (13 / 40 * (j : ℝ)) := by
  have hm : 1 / mass ≤ Real.exp ((j : ℝ) / 400) :=
    (show 1 / mass ≤ (j : ℝ) / 400 + 1 by linarith only [hj']).trans (Real.add_one_le_exp _)
  rw [factor, div_eq_mul_inv]
  rw [one_div] at hm
  refine (mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith only [refined_band hj hβ]

theorem excess_bound {j n : ℕ} {A R : ℝ} (hr : 0 < R)
    (hR : R ≤ Real.exp (13 / 40 * (j : ℝ))) (hn : Real.exp ((j : ℝ) / 3) ≤ (n : ℝ))
    (hj : 57600 * (A + 1) ≤ (j : ℝ)) :
    excess R n ≤ Real.exp (-(A * j)) := by
  have h₁ : Real.exp ((j : ℝ) / 120) ≤ (n : ℝ) / R := by
    rw [le_div_iff₀ hr]
    refine (mul_le_mul_of_nonneg_left hR (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, show (j : ℝ) / 120 + 13 / 40 * j = j / 3 by ring]
    exact hn
  have h₂ : (A + 1) * j ≤ Real.exp ((j : ℝ) / 120) := by
    have he : (j : ℝ) / 240 ≤ Real.exp ((j : ℝ) / 240) :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    have hh := pow_le_pow_left₀ (by positivity) he 2
    rw [sq (Real.exp _), ← Real.exp_add,
      show (j : ℝ) / 240 + j / 240 = j / 120 by ring] at hh
    linarith only [hh, mul_le_mul_of_nonneg_right hj (Nat.cast_nonneg (α := ℝ) j)]
  unfold excess
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le hR 2) (Real.exp_pos _).le).trans ?_
  rw [sq, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, neg_div]
  linarith only [h₁, h₂, Nat.cast_nonneg (α := ℝ) j]

theorem interval_bound (A : ℝ) :
    ∀ᶠ j : ℕ in atTop, ∀ t ∈ band j, ∀ n : ℕ, Real.exp ((j : ℝ) / 3) ≤ (n : ℝ) →
      ∀ p : ℕ → Piece, Cross (1 + Real.exp (-(A * j))) (line t p n) := by
  filter_upwards [eventually_ge_atTop (2000000 : ℕ),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (400 * (1 / mass))),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (57600 * (A + 1)))]
      with j hj hm hA t hβ n hn p x y z w
  have ht := (LinearDegreeControlOfTheSignedWilsonComparisonOnTheTwoLoopIntervals4D.band_bound
    (by omega) hβ).1.le
  have he := excess_bound (lt_of_lt_of_le zero_lt_one (factor_ge ht))
    (factor_upper hj hβ hm) hn hA
  have hp : Positive (line t p n) := positive_product (fun i ↦ step_positive _ (p i)) n
  exact (line_bound ht p n x y z w).trans (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl he) (mul_pos (hp.2 _ _) (hp.2 _ _)).le)

/-- Spacing of the retained spins, in original bonds. -/
def spacing (j : ℕ) := 4 * (⌈Real.exp ((j : ℝ) / 3)⌉₊ + 1)

theorem spacing_pos (j : ℕ) : 0 < spacing j := by unfold spacing; omega

theorem two_spacings {j : ℕ} (hj : 1440 ≤ j) :
    ((2 * spacing j : ℕ) : ℝ) ≤ Real.exp ((j : ℝ) * (7 / 20)) := by
  have hj' : (1440 : ℝ) ≤ j := by exact_mod_cast hj
  have he : 24 ≤ Real.exp ((j : ℝ) / 60) :=
    (show (24 : ℝ) ≤ j / 60 + 1 by linarith).trans (Real.add_one_le_exp _)
  have hf : 1 ≤ Real.exp ((j : ℝ) / 3) := Real.one_le_exp (by positivity)
  unfold spacing
  push_cast
  rw [show (j : ℝ) * (7 / 20) = j / 3 + j / 60 by ring, Real.exp_add]
  linarith only [Nat.ceil_lt_add_one (Real.exp_pos ((j : ℝ) / 3)).le, hf,
    mul_le_mul_of_nonneg_left he (Real.exp_pos ((j : ℝ) / 3)).le]

theorem accumulated (M : ℕ) :
    ∀ᶠ j : ℕ in atTop, (1 + Real.exp (-(4 * (j : ℝ)))) ^ (2 ^ j * M) ≤ 2 := by
  filter_upwards [eventually_ge_atTop M, eventually_ge_atTop (1 : ℕ)] with j hj hj'
  have hm : (M : ℝ) ≤ Real.exp (j : ℝ) :=
    (show (M : ℝ) ≤ j + 1 by exact_mod_cast Nat.le_succ_of_le hj).trans (Real.add_one_le_exp _)
  let a := Real.exp (-(4 * (j : ℝ)))
  have he : 1 + a ≤ Real.exp a := by rw [add_comm]; exact Real.add_one_le_exp _
  refine (pow_le_pow_left₀ (by unfold a; positivity) he _).trans ?_
  rw [← Real.exp_nat_mul, ← Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.exp_le_exp]
  unfold a
  push_cast
  rw [show (2 : ℝ) ^ j = Real.exp (j * Real.log 2) by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le)
    (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, ← Real.exp_add]
  have hj'' : (1 : ℝ) ≤ j := by exact_mod_cast hj'
  have h : j * Real.log 2 + j + -(4 * (j : ℝ)) ≤ -Real.log 2 := by
    linarith only [mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le
      (Nat.cast_nonneg (α := ℝ) j), hj'', Real.log_two_lt_d9]
  refine (Real.exp_le_exp.mpr h).trans ?_
  rw [Real.exp_neg, Real.exp_log (by norm_num)]
  linarith only [Real.log_two_gt_d9]

/-- Every comparison between retained sites at this spacing has a
simultaneous bound whose product over a full side is at most two. -/
theorem spaced (M : ℕ) :
    ∀ᶠ j : ℕ in atTop,
      ((2 * spacing j : ℕ) : ℝ) ≤ Real.exp ((j : ℝ) * (7 / 20)) ∧
      ∃ a : ℝ, 1 ≤ a ∧ a ^ (2 ^ j * M) ≤ 2 ∧
        ∀ t ∈ band j, ∀ p : ℕ → Piece,
          Cross a (line t p ⌈Real.exp ((j : ℝ) / 3)⌉₊) := by
  filter_upwards [eventually_ge_atTop (1440 : ℕ), accumulated M, interval_bound 4]
    with j hj hm he
  exact ⟨two_spacings hj, _, le_add_of_nonneg_right (Real.exp_pos _).le, hm,
    fun t ht p ↦ he t ht _ (Nat.le_ceil _) p⟩

end Aperanton.LossOfBoundaryDependenceAlongAStapledSU2WilsonLine4D
