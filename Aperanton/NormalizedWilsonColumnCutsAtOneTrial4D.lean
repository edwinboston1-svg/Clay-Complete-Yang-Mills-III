/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.LossOfBoundaryDependenceAlongAStapledSU2WilsonLine4D
import Aperanton.WeightedWilsonGramComparisonOnTheSameTrial4D

/-!
# Removing direct endpoint interactions in parallel Wilson columns

At fixed retained data, replace an integrated line K(x,z) by
K(x,w) K(y,z) / K(y,w) with one fixed pair of anchors y,w. This is a
rank-one kernel at that data. Keep the cost of the factor K(y,w).
The line includes every intermediate normalization through the actual
Haar integrals of the four-step Wilson kernels of roots 1762 and 1763.

The product estimate is pointwise in the retained data. In particular
it needs no independence of the fields, anchors or test coefficients.
It gives no smallness of a covariance transmitted by those data.
-/

namespace Aperanton.NormalizedWilsonColumnCutsAtOneTrial4D

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.LossOfBoundaryDependenceAlongAStapledSU2WilsonLine4D
open Aperanton.WilsonSignedCurrentComparisonThroughOneLayer4D (intC)

set_option autoImplicit false
noncomputable section

local notation "G" => SU2Group

/-- A column has n+1 blocks of four bonds. The left weights of the
pieces may include all other one-site factors at the junctions. -/
structure Column where
  data : ℕ → Piece
  x : G
  z : G
  y : G
  w : G

def splitValue (β : ℝ) (n : ℕ) (c : Column) :=
  line β c.data n c.x c.w * line β c.data n c.y c.z / line β c.data n c.y c.w

def multiplier (β : ℝ) (n : ℕ) (c : Column) :=
  splitValue β n c / line β c.data n c.x c.z

theorem positive_line (β : ℝ) (n : ℕ) (p : ℕ → Piece) : Positive (line β p n) :=
  positive_product (fun i ↦ step_positive β (p i)) n

theorem split_identity (β : ℝ) (n : ℕ) (c : Column) :
    line β c.data n c.x c.z * multiplier β n c = splitValue β n c := by
  exact mul_div_cancel₀ _ ((positive_line β n c.data).2 _ _).ne'

theorem multiplier_pos (β : ℝ) (n : ℕ) (c : Column) : 0 < multiplier β n c := by
  have h := (positive_line β n c.data).2
  exact div_pos (div_pos (mul_pos (h _ _) (h _ _)) (h _ _)) (h _ _)

def rowCost (β : ℝ) (n : ℕ) := 1 + excess (factor β) n

theorem rowCost_ge (β : ℝ) (n : ℕ) : 1 ≤ rowCost β n := by
  unfold rowCost excess
  exact le_add_of_nonneg_right (by positivity)

theorem multiplier_le {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) (c : Column) :
    multiplier β n c ≤ rowCost β n ∧ (multiplier β n c)⁻¹ ≤ rowCost β n := by
  have h := (positive_line β n c.data).2
  have p := mul_pos (h c.x c.z) (h c.y c.w)
  have q := mul_pos (h c.x c.w) (h c.y c.z)
  rw [multiplier, splitValue, div_div, mul_comm (line β c.data n c.y c.w)]
  constructor
  · exact (div_le_iff₀ p).mpr (line_bound hβ c.data n c.x c.y c.w c.z)
  rw [inv_div]
  exact (div_le_iff₀ q).mpr (line_bound hβ c.data n c.x c.y c.z c.w)

/-- All direct changes at the same field, before normalizing either child. -/
def ratio {k : ℕ} (β : ℝ) (n : ℕ) (c : Fin k → Column) :=
  ∏ j, multiplier β n (c j)

def cost (β : ℝ) (n k : ℕ) := rowCost β n ^ k - 1

theorem cost_nonneg (β : ℝ) (n k : ℕ) : 0 ≤ cost β n k :=
  sub_nonneg.mpr (one_le_pow₀ (rowCost_ge β n))

theorem ratio_pos {k : ℕ} (β : ℝ) (n : ℕ) (c : Fin k → Column) :
    0 < ratio β n c :=
  Finset.prod_pos fun _ _ ↦ multiplier_pos _ _ _

theorem ratio_le {k : ℕ} {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) (c : Fin k → Column) :
    |ratio β n c - 1| ≤ cost β n k := by
  have h₁ : ratio β n c ≤ rowCost β n ^ k := by
    simpa only [ratio, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      (Finset.prod_le_prod₀ (s := Finset.univ)
        (fun j _ ↦ (multiplier_pos β n (c j)).le)
        (fun j _ ↦ (multiplier_le hβ n (c j)).1))
  have h₂ : (ratio β n c)⁻¹ ≤ rowCost β n ^ k := by
    simpa only [ratio, Finset.prod_inv_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin] using (Finset.prod_le_prod₀ (s := Finset.univ)
        (fun j _ ↦ (inv_pos.mpr (multiplier_pos β n (c j))).le)
        (fun j _ ↦ (multiplier_le hβ n (c j)).2))
  have h₃ := sq_nonneg (ratio β n c - 1)
  have hp := ratio_pos β n c
  have h₄ := mul_le_mul_of_nonneg_left h₂ hp.le
  rw [mul_inv_cancel₀ hp.ne'] at h₄
  unfold cost
  rw [abs_le]
  constructor
  · apply le_of_mul_le_mul_left _ hp
    nlinarith only [h₃, h₄]
  linarith only [h₁]

theorem exponential_cost (β : ℝ) (n k : ℕ) :
    cost β n k ≤ Real.exp (k * excess (factor β) n) - 1 := by
  unfold cost rowCost
  rw [Real.exp_nat_mul]
  exact sub_le_sub_right
    (pow_le_pow_left₀ (zero_le_one.trans (rowCost_ge β n))
      (by rw [rowCost, add_comm]; exact Real.add_one_le_exp _) k) _

/-- A finite error allocation, with no asymptotic hypothesis on the coupling. -/
theorem small_cost {β δ : ℝ} {n k : ℕ} (hd : δ ≤ 1 / 2)
    (h : k * excess (factor β) n ≤ δ) :
    cost β n k ≤ 2 * δ := by
  let a := (k : ℝ) * excess (factor β) n
  have ha : 0 ≤ a := by unfold a excess; positivity
  change a ≤ δ at h
  have he := Real.add_one_le_exp (-a)
  rw [Real.exp_neg] at he
  have hb := (le_inv_comm₀ (by linarith : 0 < -a + 1) (Real.exp_pos a)).mp he
  have hc : Real.exp a ≤ 1 + 2 * a := by
    refine hb.trans ((inv_le_iff_one_le_mul₀ (by linarith : 0 < -a + 1)).mpr ?_)
    nlinarith only [mul_nonneg ha (show 0 ≤ 1 / 2 - a by linarith)]
  exact (exponential_cost β n k).trans (by change Real.exp a - 1 ≤ _; linarith)

open Aperanton.FourStepCrossRatioForTheSU2WilsonLineInExternalFields4D (mass)

/-- With L = log R the hypotheses follow eventually from
β = (11/(6π²)) L + O(1+log L), uniformly for at most R^5 cuts.
The finite thresholds are explicit and precede the column parameters. -/
theorem schedule {L β : ℝ} {n k : ℕ} (hb : 0 ≤ β)
    (hβ : β ≤ 3 * L / 16) (hL : 640000 ≤ L) (hm : 100 / mass ≤ L)
    (hn : Real.exp (L / 2) ≤ (n : ℝ)) (hk : (k : ℝ) ≤ Real.exp (5 * L)) :
    cost β n k ≤ Real.exp (-(56 * L)) := by
  have h0 : 0 ≤ L := by linarith only [hL]
  have hf : factor β ≤ Real.exp (12 / 25 * L) := by
    have hu : mass⁻¹ ≤ Real.exp (L/100) := by
      rw [div_eq_mul_inv] at hm
      exact (show mass⁻¹ ≤ L/100 + 1 by linarith only [hm]).trans (Real.add_one_le_exp _)
    rw [factor, div_eq_mul_inv]
    refine (mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith only [hβ, h0]
  have hp : 0 < factor β := zero_lt_one.trans_le (factor_ge hb)
  have ha : Real.exp (L/50) ≤ (n : ℝ) / factor β := by
    rw [le_div_iff₀ hp]
    refine (mul_le_mul_of_nonneg_left hf (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, show L/50 + 12/25*L = L/2 by ring]
    exact hn
  have hu : 64 * L ≤ Real.exp (L/50) := by
    have ht : L/100 ≤ Real.exp (L/100) :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    have hs := pow_le_pow_left₀ (by positivity) ht 2
    rw [sq (Real.exp _), ← Real.exp_add, show L/100+L/100=L/50 by ring] at hs
    linarith only [hs, mul_le_mul_of_nonneg_right hL h0]
  have hc : k * excess (factor β) n ≤ Real.exp (-(58 * L)) := by
    unfold excess
    refine (mul_le_mul hk (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le hf 2)
      (Real.exp_pos _).le) (by positivity) (Real.exp_pos _).le).trans ?_
    rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, neg_div]
    linarith only [ha, hu, h0]
  have hd : Real.exp (-(58*L)) ≤ 1/2 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      ((show (2:ℝ) ≤ 58*L+1 by linarith only [hL]).trans (Real.add_one_le_exp _))
  refine (small_cost hd hc).trans ?_
  have ht : 2 ≤ Real.exp (2*L) :=
    (show 2 ≤ 2*L + 1 by linarith only [hL]).trans (Real.add_one_le_exp _)
  refine (mul_le_mul_of_nonneg_right ht (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, show 2*L + -(58*L) = -(56*L) by ring]

section Normalization

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
variable (μ : Measure Y) [IsProbabilityMeasure μ]
variable {p r f : Y → ℝ}

def mean (p f : Y → ℝ) := (∫ y, p y * f y ∂μ) / (∫ y, p y ∂μ)

theorem den_pos (hp : Continuous p) (h : ∀ y, 0 < p y) :
    0 < ∫ y, p y ∂μ := by
  let : Nonempty Y := nonempty_of_isProbabilityMeasure μ
  obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hp.continuousOn
  have hle := integral_mono (μ := μ) (integrable_const (p x)) (intC hp)
    (fun y ↦ hx (Set.mem_univ y))
  simp only [integral_const, probReal_univ, one_smul] at hle
  exact (h x).trans_le hle

theorem mean_abs (hp : Continuous p) (h : ∀ y, 0 < p y)
    {A : ℝ} (hf : Continuous f) (ha : ∀ y, |f y| ≤ A) :
    |mean μ p f| ≤ A := by
  have hle : |∫ y, p y * f y ∂μ| ≤ ∫ y, p y * A ∂μ := by
    refine (abs_integral_le_integral_abs).trans ?_
    refine integral_mono (intC ((hp.mul hf).abs)) (intC (hp.mul continuous_const)) ?_
    intro y
    change |p y * f y| ≤ p y * A
    rw [abs_mul, abs_of_pos (h y)]
    exact mul_le_mul_of_nonneg_left (ha y) (h y).le
  rw [integral_mul_const] at hle
  rw [mean, abs_div, abs_of_pos (den_pos μ hp h), div_le_iff₀ (den_pos μ hp h), mul_comm A]
  exact hle

/-- The second centering uses the changed denominator. No smallness of a
likelihood ratio between the ordinary and the tilted child is used. -/
theorem mean_change (hp : Continuous p) (h : ∀ y, 0 < p y)
    (hr : Continuous r) (hrp : ∀ y, 0 < r y)
    {A ε : ℝ} (hf : Continuous f) (ha : ∀ y, |f y| ≤ A)
    (he : ∀ y, |r y - 1| ≤ ε) :
    |mean μ p f - mean μ (fun y ↦ p y * r y) f| ≤ 2 * ε * A := by
  let q := fun y ↦ p y * r y
  let c := mean μ q f
  have hq : Continuous q := hp.mul hr
  have hqp : ∀ y, 0 < q y := fun y ↦ mul_pos (h y) (hrp y)
  have hc : |c| ≤ A := mean_abs μ hq hqp hf ha
  have h0 : (∫ y, q y * (f y - c) ∂μ) = 0 := by
    simp only [mul_sub]
    erw [integral_sub (intC (hq.mul hf)) (intC (hq.mul continuous_const)),
      integral_mul_const]
    exact sub_eq_zero.mpr (mul_div_cancel₀ _ (den_pos μ hq hqp).ne').symm
  have hd : mean μ p (fun y ↦ (1 - r y) * (f y - c)) = mean μ p f - c := by
    have hh (y) : p y * ((1 - r y) * (f y - c)) = p y * f y - p y * c -
        q y * (f y - c) := by unfold q; ring
    unfold mean
    simp_rw [hh]
    erw [integral_sub (intC ((hp.mul hf).sub (hp.mul continuous_const)))
        (intC (hq.mul (hf.sub continuous_const))), h0, sub_zero,
      integral_sub (intC (hp.mul hf)) (intC (hp.mul continuous_const)), integral_mul_const,
      sub_div, mul_div_cancel_left₀ _ (den_pos μ hp h).ne']
    rfl
  change |mean μ p f - c| ≤ _
  rw [← hd]
  refine mean_abs μ hp h ((continuous_const.sub hr).mul (hf.sub continuous_const)) ?_
  intro y
  rw [abs_mul, abs_sub_comm 1]
  have hle := (abs_sub (f y) c).trans (add_le_add (ha y) hc)
  exact (mul_le_mul (he y) hle (abs_nonneg _) ((abs_nonneg _).trans (he y))).trans_eq
    (by ring)

/-- A changed expectation paired with another changed expectation.
In particular their product cannot be dropped from a covariance. -/
theorem product_error {x y X Y A B t : ℝ} (hx : |x - X| ≤ 2 * t * A) (hy : |y - Y| ≤ 2 * t * B)
    (hX : |X| ≤ A) (hb : |y| ≤ B) :
    |x*y - X*Y| ≤ 4*t*A*B := by
  rw [show x*y-X*Y = (x-X)*y + X*(y-Y) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact (add_le_add (mul_le_mul hx hb (abs_nonneg _) ((abs_nonneg _).trans hx))
    (mul_le_mul hX hy (abs_nonneg _) ((abs_nonneg _).trans hX))).trans_eq (by ring)

def covariance (p f g : Y → ℝ) :=
  mean μ p (fun y ↦ f y * g y) - mean μ p f * mean μ p g

theorem covariance_change (hp : Continuous p) (h : ∀ y, 0 < p y)
    (hr : Continuous r) (hrp : ∀ y, 0 < r y) {A B ε : ℝ}
    (hf : Continuous f) (ha : ∀ y, |f y| ≤ A)
    {g : Y → ℝ} (hg : Continuous g) (hb : ∀ y, |g y| ≤ B)
    (he : ∀ y, |r y - 1| ≤ ε) :
    |covariance μ p f g - covariance μ (fun y ↦ p y * r y) f g| ≤ 6 * ε * A * B := by
  have hab (y) : |f y * g y| ≤ A * B := by
    rw [abs_mul]
    exact mul_le_mul (ha y) (hb y) (abs_nonneg _) ((abs_nonneg _).trans (ha y))
  have hm := mean_change μ hp h hr hrp (hf.mul hg) hab he
  have hu := product_error (mean_change μ hp h hr hrp hf ha he)
    (mean_change μ hp h hr hrp hg hb he)
    (mean_abs μ (hp.mul hr) (fun y ↦ mul_pos (h y) (hrp y)) hf ha)
    (mean_abs μ hp h hg hb)
  unfold covariance
  rw [sub_sub_sub_comm]
  exact ((abs_sub _ _).trans (add_le_add hm hu)).trans_eq (by ring)

end Normalization
end
end Aperanton.NormalizedWilsonColumnCutsAtOneTrial4D
