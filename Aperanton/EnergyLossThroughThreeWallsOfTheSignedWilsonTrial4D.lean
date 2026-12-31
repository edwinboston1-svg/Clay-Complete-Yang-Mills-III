/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.DiffusiveReturnBoundForTheProjectedWilsonForce4D

/-!
# A low projection on three walls at a time

Finite Hilbert space estimates for LowEnergyOnThreeWallsOfASignedWilsonTrial4D.
Work in the actual weighted space of a fixed child. The arrivals, center
and exits use that same space. The comparison uses the collar energy of
one smoothed central prediction and the spectral cutoff inequality on that
prediction. It does not assume a gap below the cutoff. The predictions at
successive centers only share their common exit and arrival.

The mixed Hessian count, the disintegration and resolvent estimates in
sections 1 and 2 of the paper remain analytic inputs. This file does not
give smallness of the low projection of either end of the physical current.
-/

namespace Aperanton.EnergyLossThroughThreeWallsOfTheSignedWilsonTrial4D

open scoped InnerProductSpace
open Real
set_option autoImplicit false
noncomputable section

/-- The three errors are the entry loss, the change under smoothing, and
the part of the smoothed vector outside the low subspace. -/
theorem three_cost {θ : ℝ} (ht : 0 < θ) (a b c : ℝ) :
    (a+b+c)^2 ≤ (2+θ)*(a^2+b^2+c^2/θ) := by
  field_simp
  nlinarith only [mul_nonneg ht.le (sq_nonneg (a-b)),
    sq_nonneg (θ*a-c), sq_nonneg (θ*b-c)]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (P : Submodule ℝ E) [P.HasOrthogonalProjection]

/-- A prior and a posterior prediction on either side of the center.
The spectral estimate is used just for u. The remaining cost refers to
the original input A, before these two steps. -/
theorem collar {β cutoff energy : ℝ} (hb : 0 < β) (hl : 0 < cutoff)
    {A x y z u : E}
    (arrival : P.starProjection x = P.starProjection A)
    (first : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - ‖y‖ ^ 2)
    (smooth : ‖y - u‖ ^ 2 + energy / (72 * β) ≤ ‖y‖ ^ 2 - ‖z‖ ^ 2)
    (cut : cutoff * ‖Pᗮ.starProjection u‖ ^ 2 ≤ energy) :
    ‖z‖^2 ≤ (1 - 1/(2+72*β/cutoff))*‖x‖ ^ 2 +
      (1/(2+72*β/cutoff))*‖P.starProjection A‖^2 := by
  let θ := 72*β/cutoff
  have ht : 0 < θ := by unfold θ; positivity
  have hu : ‖Pᗮ.starProjection u‖ ^ 2 / θ ≤ energy / (72 * β) := by
    unfold θ
    rw [div_div_eq_mul_div, mul_comm _ cutoff]
    exact div_le_div_of_nonneg_right cut (by positivity)
  have hx : ‖Pᗮ.starProjection x‖ ≤ ‖x - y‖ + ‖y - u‖ + ‖Pᗮ.starProjection u‖ := by
    calc
      _ = ‖Pᗮ.starProjection (x-y) + Pᗮ.starProjection (y-u) + Pᗮ.starProjection u‖ := by
        rw [← map_add, ← map_add, sub_add_sub_cancel, sub_add_cancel]
      _ ≤ _ := norm_add_le_of_le
        (norm_add_le_of_le (Pᗮ.norm_starProjection_apply_le _) (Pᗮ.norm_starProjection_apply_le _))
        le_rfl
  have hh := (pow_le_pow_left₀ (norm_nonneg _) hx 2).trans (three_cost ht _ _ _)
  have he : ‖Pᗮ.starProjection x‖^2 ≤ (2+θ)*(‖x‖ ^ 2 - ‖z‖ ^ 2) := by
    refine hh.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    linarith only [first, smooth, hu]
  have hp := P.norm_sq_eq_add_norm_sq_starProjection x
  rw [arrival] at hp
  change ‖z‖^2 ≤ (1-1/(2+θ))*‖x‖ ^ 2+1/(2+θ)*‖P.starProjection A‖^2
  field_simp
  linarith only [hp, he]

/-- Projections need not commute. The orthogonal error of the original
vector is charged once, even if the incoming vector has already changed. -/
theorem redraw (x y : E) :
    ‖x-P.starProjection y‖ ^ 2 ≤ ‖x-P.starProjection x‖^2 + ‖x - y‖ ^ 2 := by
  have he := P.norm_sq_eq_add_norm_sq_starProjection (x-P.starProjection y)
  rw [P.starProjection_orthogonal_val, map_sub,
    P.starProjection_eq_self_iff.mpr (P.starProjection_apply_mem y),
    sub_sub_sub_cancel_right, ← map_sub] at he
  rw [he, add_comm]
  exact add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) (P.norm_starProjection_apply_le _) 2)

theorem sweep (Q : ℕ → Submodule ℝ E) [∀ j, (Q j).HasOrthogonalProjection]
    (x : E) (v : ℕ → E) (hv : v 0 = x)
    (hs : ∀ j, v (j + 1) = (Q j).starProjection (v j)) (m : ℕ) :
    ‖x - v m‖^2 ≤ ∑ j ∈ Finset.range m, ‖x-(Q j).starProjection x‖^2 := by
  induction m with
  | zero => simp [hv]
  | succ m ih =>
    rw [Finset.sum_range_succ, hs, ← add_comm (‖x-(Q m).starProjection x‖^2)]
    exact (redraw (Q m) _ _).trans (add_le_add le_rfl ih)

/-- Sum in order. The low price at each center is measured in its own
collar marginal, lifted to the common space at this trial. -/
def charge (r : ℝ) (b : ℕ → ℝ) (m : ℕ) :=
  ∑ j ∈ Finset.range m, (1 - r)*r^(m-1-j)*b j

theorem charge_step (r : ℝ) (b : ℕ → ℝ) (m : ℕ) :
    charge r b (m+1) = r * charge r b m + (1 - r) * b m := by
  rw [charge, charge, Finset.sum_range_succ, Finset.mul_sum]
  simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' := Finset.mem_range.mp hj
  rw [show m-j = m-1-j+1 by omega, pow_succ]
  ring

theorem traverse {r : ℝ} (hr : 0 ≤ r) (b v : ℕ → ℝ) (m : ℕ)
    (h : ∀ j < m, v (j + 1) ≤ r * v j + (1 - r) * b j) :
    v m ≤ r^m * v 0 + charge r b m := by
  induction m with
  | zero => simp [charge]
  | succ m ih =>
    rw [charge_step, pow_succ]
    exact (h m (Nat.lt_succ_self _)).trans ((add_le_add
      (mul_le_mul_of_nonneg_left (ih fun j hj ↦ h j (by omega)) hr) le_rfl).trans_eq (by ring))

theorem rate {L R β : ℝ} {m : ℕ} (hb : 0 < β) (hL : 0 < L)
    (hR : 0 < R) (h : 131072 * L ≤ 36 * R) (hm : R ≤ 10 * (m : ℝ)) :
    let cutoff := 131072*β*L/R
    (1-1/(2+72*β/cutoff))^m ≤ exp (-(90 * L)) := by
  intro cutoff
  have hp : 0 < cutoff := by unfold cutoff; positivity
  have hc : cutoff ≤ 36 * β := by
    unfold cutoff
    rw [div_le_iff₀ hR]
    linarith only [mul_le_mul_of_nonneg_left h hb.le]
  let d := 2+72*β/cutoff
  have hd : 0 < d := by unfold d; positivity
  have hd1 : 1 ≤ d := by
    unfold d
    linarith only [show 0 ≤ 72*β/cutoff by positivity]
  have hu : 90*L*d ≤ (m : ℝ) := by
    have hx : d*cutoff ≤ 144*β := by
      unfold d
      rw [add_mul, div_mul_cancel₀ _ hp.ne']
      linarith only [hc]
    have hz : 131072*β*L ≤ 10 * (m : ℝ)*cutoff := by
      have he : cutoff * R = 131072*β*L := div_mul_cancel₀ _ hR.ne'
      linarith only [he, mul_le_mul_of_nonneg_right hm hp.le]
    apply le_of_mul_le_mul_right _ hp
    linarith only [hz, mul_le_mul_of_nonneg_left hx hL.le, mul_nonneg hb.le hL.le]
  have he : 1-1/d ≤ exp (-(1/d)) :=
    (show 1-1/d = -(1/d)+1 by ring).trans_le (add_one_le_exp _)
  have hr : 0 ≤ 1-1/d := sub_nonneg.mpr ((one_div_le_one_div_of_le zero_lt_one hd1).trans_eq
    (by norm_num))
  refine (pow_le_pow_left₀ hr he m).trans ?_
  rw [← exp_nat_mul, exp_le_exp]
  have hv := (le_div_iff₀ hd).mpr hu
  linarith only [hv, show (m:ℝ)* -(1/d) = -((m:ℝ)/d) by ring]

/-- The two end prices can be different. The inner input for C is the
signed difference before projection. -/
theorem pair_price {L f g a b x y J : ℝ} (hl : 0 ≤ L) (hf : 0 ≤ f) (hg : 0 ≤ g)
    (ha : a ≤ f) (hb : b ≤ g) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h₁ : x ≤ exp (-(90 * L)) * f + a) (h₂ : y ≤ exp (-(90 * L)) * g + b)
    (h : J ^ 2 ≤ x * y) :
    J ^ 2 ≤ a*b + 3 * exp (-(90 * L)) * f*g := by
  let r := exp (-(90 * L))
  have hr : 0 ≤ r := (exp_pos _).le
  have hr' : r ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have hu := mul_le_mul h₁ h₂ hy (hx.trans h₁)
  have hs := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr' hr) (mul_nonneg hf hg)
  change x*y ≤ (r*f + a)*(r*g + b) at hu
  change J ^ 2 ≤ a*b+3*r*f*g
  linarith only [h, hu, hs, mul_le_mul_of_nonneg_left ha (mul_nonneg hr hg),
    mul_le_mul_of_nonneg_left hb (mul_nonneg hr hf)]


/-! ## Disjoint collars in one thick block

Equations (4) to (6) of RetainedWilsonEvidenceAcrossAThickAnnulus4D.
The energy e is divided by 72β. The current trial and the input are
fixed throughout this calculation. -/

def mass (m j : ℕ) : ℝ := (j : ℝ) ^ 2 / (m : ℝ) ^ 2

def weight (m j : ℕ) := mass m (j + 1) - mass m j

theorem weight_nonneg (m j : ℕ) : 0 ≤ weight m j := by
  unfold weight mass
  apply sub_nonneg.mpr
  exact div_le_div_of_nonneg_right
    (by push_cast; nlinarith [show 0 ≤ (j : ℝ) by positivity]) (sq_nonneg _)

theorem weight_sum {m : ℕ} (hm : 0 < m) :
    (∑ j ∈ Finset.range m, weight m j) = 1 := by
  simp only [weight]
  rw [Finset.sum_range_sub]
  simp [mass, hm.ne']

theorem paid_weight {m : ℕ} (hm : 0 < m) (j : ℕ) :
    (m : ℝ) ^ 2 / 4 * (weight m j) ^ 2 ≤ mass m (j + 1) := by
  have h : 0 < (m : ℝ) := by exact_mod_cast hm
  unfold weight mass
  push_cast
  field_simp
  nlinarith [show 0 ≤ (j : ℝ) by positivity]

theorem block_loss {m : ℕ} (hm : 0 < m) (a b e : ℕ → ℝ)
    (hb : ∀ j < m, b j ≤ a j)
    (h0 : ∀ j < m, 0 ≤ e j)
    (he : ∀ j < m, e j ≤ a (j + 1) - a j) :
    (∑ j ∈ Finset.range m, weight m j * b j) + (m : ℝ) ^ 2 / 4 *
      (∑ j ∈ Finset.range m, (weight m j) ^ 2 * e j) ≤ a m := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  have ht : (∑ j ∈ Finset.range m,
      (mass m (j + 1) * a (j + 1) - mass m j * a j)) = a m := by
    rw [Finset.sum_range_sub (fun j ↦ mass m j * a j)]
    simp [mass, hm.ne']
  refine le_trans ?_ ht.le
  refine Finset.sum_le_sum ?_
  intro j hj
  have h := Finset.mem_range.mp hj
  rw [← mul_assoc ((m : ℝ) ^ 2 / 4)]
  have hf : 0 ≤ mass m (j + 1) := by unfold mass; positivity
  refine (add_le_add (mul_le_mul_of_nonneg_left (hb j h) (weight_nonneg m j))
    (mul_le_mul (paid_weight hm j) (he j h) (h0 j h) hf)).trans_eq ?_
  unfold weight
  ring

theorem average_distance {m : ℕ} (hm : 0 < m) (x : E) (v : ℕ → E) :
    ‖x - ∑ j ∈ Finset.range m, weight m j • v j‖ ^ 2 ≤
      ∑ j ∈ Finset.range m, weight m j * ‖x - v j‖ ^ 2 := by
  let r := ∑ j ∈ Finset.range m, weight m j * ‖x - v j‖
  have hx : x - ∑ j ∈ Finset.range m, weight m j • v j =
      ∑ j ∈ Finset.range m, weight m j • (x-v j) := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, weight_sum hm, one_smul]
  rw [hx]
  have hn : ‖∑ j ∈ Finset.range m, weight m j • (x-v j)‖ ≤ r := by
    refine (norm_sum_le _ _).trans_eq ?_
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (weight_nonneg m j)]
  refine (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans ?_
  have hh : (∑ j ∈ Finset.range m, (2*r*(weight m j * ‖x - v j‖) -
      r^2 * weight m j)) ≤ ∑ j ∈ Finset.range m, weight m j * ‖x - v j‖ ^ 2 := by
    refine Finset.sum_le_sum ?_
    intro j _
    linarith only [mul_nonneg (weight_nonneg m j) (sq_nonneg (r-‖x - v j‖))]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, weight_sum hm] at hh
  change 2*r*r-r^2*1 ≤ _ at hh
  linarith only [hh]

/-- Each summand uses its own exit loss. The spectral projection here
belongs to the larger block. Neither input has been averaged over pivots. -/
theorem thick_exit {m : ℕ} (hm : 0 < m) {A x : E} (y v : ℕ → E) (e : ℕ → ℝ)
    (arrival : P.starProjection x = P.starProjection A)
    (smooth : ∀ j < m, ‖x - v j‖ ^ 2 ≤ ‖x‖ ^ 2 - ‖y j‖ ^ 2)
    (epos : ∀ j < m, 0 ≤ e j)
    (energy : ∀ j < m, e j ≤ ‖y j‖ ^ 2 - ‖y (j + 1)‖ ^ 2)
    (cut : ‖Pᗮ.starProjection (∑ j ∈ Finset.range m, weight m j • v j)‖ ^ 2 ≤
      (m : ℝ) ^ 2 / 4 * ∑ j ∈ Finset.range m, (weight m j) ^ 2 * e j) :
    ‖y m‖^2 ≤ (1 / 2)*‖x‖ ^ 2 + (1 / 2)*‖P.starProjection A‖^2 := by
  let u := ∑ j ∈ Finset.range m, weight m j • v j
  have h := block_loss hm (fun j ↦ ‖x‖ ^ 2 - ‖y j‖ ^ 2) (fun j ↦ ‖x - v j‖ ^ 2) e
    smooth epos (fun j hj ↦ by linarith only [energy j hj])
  have ha : ‖x-u‖ ^ 2 + ‖Pᗮ.starProjection u‖ ^ 2 ≤ ‖x‖ ^ 2 - ‖y m‖^2 :=
    (add_le_add (average_distance hm x v) cut).trans h
  have ht : ‖Pᗮ.starProjection x‖ ≤ ‖x-u‖ + ‖Pᗮ.starProjection u‖ := by
    calc
      _ = ‖Pᗮ.starProjection (x-u) + Pᗮ.starProjection u‖ := by
        rw [← map_add, sub_add_cancel]
      _ ≤ _ := norm_add_le_of_le (Pᗮ.norm_starProjection_apply_le _) le_rfl
  have hp := P.norm_sq_eq_add_norm_sq_starProjection x
  rw [arrival] at hp
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) ht 2, ha, hp,
    sq_nonneg (‖x-u‖-‖Pᗮ.starProjection u‖)]

end
end Aperanton.EnergyLossThroughThreeWallsOfTheSignedWilsonTrial4D
