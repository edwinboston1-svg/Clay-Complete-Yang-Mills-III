/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CompactTorusU1DefectAndExitTubeScopedWeld4D

/-!
# The reading of free light falls at every doubling of the box, from the side eight on

Namespace `Aperanton.FreeLightFallsAtEveryDoubling4D`.

`u1CompactTorusOSDefect4D T L β` is the reading (twice the logarithm of the partition function
of the half box less that of the full box) of the free lattice photon field on `T × L³`: two
polarizations over the momenta that are not zero, with the exact dispersion of the lattice, and
the part of the three holonomies. On the boxes of the swap defect, `L = 2 T`, the part of the
holonomies does not depend on the side, and the reading is a sum of `log coth` over momenta.

## The statements
* `logCoth_le`, `logCoth_anti`, `gain_le`: `log coth y ≤ 2 / (e^{2y} - 1)`; `log coth` falls;
  between `x ≤ y` it falls by at least `4 (y - x) e^{-2y}`.
* `liftMode`, `four_mul_sin_sq_liftMode`: every momentum of the coarse box has a momentum of
  the fine box over it, its representative of least size, with
  `sin²(π k / 2N) = 4 a (1 - a)`, `a` the square of the sine at the fine momentum.
* `coarse_half_le_fine`: the energy of the fine momentum over two fine steps is at least the
  energy of the coarse one over one coarse step: the lattice law
  `sinh²(ω) = 4 A (1 + A)` against `4 Σ a_j (1 - a_j)`, `A = Σ a_j`. So every coarse mode falls.
* `fine_rest_le`: a fine momentum that lies over no coarse one has the square of a sine at
  least `1/2`, and its term is at most `2 / (12^N - 1)`.
* `lowest_gain`: the lowest mode alone falls by at least `32 / (1815 N²)`.
* `u1CompactTorusOSDefect4D_double_lt`: FOR EVERY SIDE `N ≥ 8` AND EVERY COUPLING `β > 0`
  the reading of the box of the side `2N` is less than the reading of the box of the side `N`.
* `u1CompactTorusOSDefect4D_doublings_le`: after any number of doublings the reading is at
  most the one of the first box.
* `u1CompactTorusOSDefect4D_falls_and_never_cold`: from the coupling `1 / (4 π)` on the reading
  is above the bar `1/80` after any number of doublings, though every doubling lowers it.

## The field it works towards
The sideways term of one zoom (roots 1498 to 1500; `grid_from_hierarchy` of root 2364): the
reading of the box of the side `2N` less the reading of the box of the side `N` with the weight
of the next step of the hierarchy. A free field goes over into itself under that step, so for
free light the term is the difference bounded here: it is negative at every size at once, with
no hypothesis. It is the control of that sum: a field whose term is negative at every zoom and
whose boxes are never cold, so that the sign of the terms alone gives no cold box; the cold end
has to come from the hierarchy. The free field is the leading term of the box at large settings;
that the box of a compact group goes over into it is not used and not stated here.

Entered on the fast path: the probe and its forged claim are owed.

Zero proof holes, zero custom postulates, zero kernel-bypass evaluators.
-/

set_option autoImplicit false

open Finset

namespace Aperanton.FreeLightFallsAtEveryDoubling4D

open Aperanton.CompactTorusU1DefectAndExitTubeScopedWeld4D

/-! ## Section 1. The logarithm of the hyperbolic cotangent -/

/-- `log coth y`. -/
noncomputable def logCoth (y : ℝ) : ℝ := Real.log (Real.cosh y / Real.sinh y)

/-- `log coth y ≤ 2 / (e^{2y} - 1)`. -/
theorem logCoth_le {y : ℝ} (hy : 0 < y) : logCoth y ≤ 2 / (Real.exp (2 * y) - 1) := by
  have he : 1 < Real.exp y := Real.one_lt_exp_iff.mpr hy
  have h0 : Real.exp y ≠ 0 := (Real.exp_pos y).ne'
  have h1 : 0 < Real.exp y * Real.exp y - 1 := by nlinarith
  have h2 : Real.exp (2 * y) = Real.exp y * Real.exp y := by rw [two_mul, Real.exp_add]
  have hc : Real.cosh y = (Real.exp y * Real.exp y + 1) / (2 * Real.exp y) := by
    rw [Real.cosh_eq, Real.exp_neg, eq_div_iff (by positivity)]
    linear_combination inv_mul_cancel₀ h0
  have hs : Real.sinh y = (Real.exp y * Real.exp y - 1) / (2 * Real.exp y) := by
    rw [Real.sinh_eq, Real.exp_neg, eq_div_iff (by positivity)]
    linear_combination -inv_mul_cancel₀ h0
  have hpos : 0 < Real.cosh y / Real.sinh y :=
    div_pos (Real.cosh_pos y) (Real.sinh_pos_iff.mpr hy)
  have hq : Real.cosh y / Real.sinh y - 1 = 2 / (Real.exp (2 * y) - 1) := by
    rw [hc, hs, h2, div_div_div_cancel_right₀ (by positivity : 2 * Real.exp y ≠ 0),
      div_sub_one h1.ne']
    congr 1
    ring
  unfold logCoth
  rw [← hq]
  exact Real.log_le_sub_one_of_pos hpos

/-- `log coth` falls on the positive numbers. -/
theorem logCoth_anti {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : logCoth y ≤ logCoth x := by
  have hy : 0 < y := hx.trans_le hxy
  have hsx := Real.sinh_pos_iff.mpr hx
  have hsy := Real.sinh_pos_iff.mpr hy
  unfold logCoth
  refine Real.log_le_log (div_pos (Real.cosh_pos y) hsy) ?_
  rw [div_le_div_iff₀ hsy hsx]
  have h := Real.sinh_nonneg_iff.mpr (sub_nonneg.mpr hxy)
  rw [Real.sinh_sub] at h
  linarith

/-- Between `x ≤ y` the function `log coth` falls by at least `4 (y - x) e^{-2y}`. -/
theorem gain_le {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    4 * (y - x) / Real.exp (2 * y) ≤ logCoth x - logCoth y := by
  have hy : 0 < y := hx.trans_le hxy
  have hsx := Real.sinh_pos_iff.mpr hx
  have hsy := Real.sinh_pos_iff.mpr hy
  have hcx := Real.cosh_pos x
  have hcy := Real.cosh_pos y
  have hr : 0 < Real.cosh x / Real.sinh x / (Real.cosh y / Real.sinh y) :=
    div_pos (div_pos hcx hsx) (div_pos hcy hsy)
  have h1 : logCoth x - logCoth y =
      Real.log (Real.cosh x / Real.sinh x / (Real.cosh y / Real.sinh y)) := by
    unfold logCoth
    rw [Real.log_div (div_pos hcx hsx).ne' (div_pos hcy hsy).ne']
  have h2 := Real.one_sub_inv_le_log_of_pos hr
  have hd : 0 < Real.cosh x * Real.sinh y := mul_pos hcx hsy
  have h3 : 1 - (Real.cosh x / Real.sinh x / (Real.cosh y / Real.sinh y))⁻¹ =
      Real.sinh (y - x) / (Real.cosh x * Real.sinh y) := by
    rw [div_div_div_eq, inv_div, one_sub_div hd.ne', Real.sinh_sub]
    congr 1
    ring
  have h4 : y - x ≤ Real.sinh (y - x) := Real.self_le_sinh_iff.mpr (sub_nonneg.mpr hxy)
  have h5 : Real.cosh x * Real.sinh y ≤ Real.exp (2 * y) / 4 := by
    have hc : Real.cosh x ≤ Real.cosh y :=
      Real.cosh_le_cosh.mpr (by rw [abs_of_pos hx, abs_of_pos hy]; exact hxy)
    have h6 : Real.cosh y * Real.sinh y ≤ Real.exp (2 * y) / 4 := by
      have e2 : Real.exp (2 * y) = Real.exp y * Real.exp y := by rw [two_mul, Real.exp_add]
      rw [Real.cosh_eq, Real.sinh_eq, e2]
      nlinarith [mul_self_nonneg (Real.exp (-y))]
    exact (mul_le_mul_of_nonneg_right hc hsy.le).trans h6
  rw [h1]
  refine le_trans ?_ h2
  rw [h3]
  have hE : 0 < Real.exp (2 * y) := Real.exp_pos _
  calc 4 * (y - x) / Real.exp (2 * y) = (y - x) / (Real.exp (2 * y) / 4) := by
        rw [div_div_eq_mul_div]
        ring
    _ ≤ (y - x) / (Real.cosh x * Real.sinh y) :=
        div_le_div_of_nonneg_left (sub_nonneg.mpr hxy) hd h5
    _ ≤ Real.sinh (y - x) / (Real.cosh x * Real.sinh y) :=
        div_le_div_of_nonneg_right h4 hd.le

/-- The slope of `sinh` between `u ≤ v`, both at least zero, is at most `cosh v`. -/
theorem sinh_sub_sinh_le {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    Real.sinh v - Real.sinh u ≤ Real.cosh v * (v - u) := by
  refine Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc u v)
    Real.continuous_sinh.continuousOn Real.differentiable_sinh.differentiableOn
    (fun z hz ↦ ?_) u (Set.left_mem_Icc.mpr huv) v (Set.right_mem_Icc.mpr huv) huv
  rw [interior_Icc] at hz
  rw [Real.deriv_sinh]
  refine Real.cosh_le_cosh.mpr ?_
  rw [abs_of_nonneg (hu.trans hz.1.le), abs_of_nonneg (hu.trans huv)]
  exact hz.2.le

/-! ## Section 2. The momenta of the two boxes -/

/-- The sum of the squares of the sines of the half momenta. -/
noncomputable def sinSum (L : ℕ) (p : Fin 3 → Fin L) : ℝ :=
  ∑ j : Fin 3, Real.sin (Real.pi * ((p j : ℕ) : ℝ) / (L : ℝ)) ^ 2

theorem sinSum_nonneg (L : ℕ) (p : Fin 3 → Fin L) : 0 ≤ sinSum L p :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Half the energy of a momentum. -/
noncomputable def halfEnergy (L : ℕ) (p : Fin 3 → Fin L) : ℝ :=
  u1LatticePhotonDispersion3D L p / 2

theorem sinh_halfEnergy {L : ℕ} (hL : 1 ≤ L) (p : Fin 3 → Fin L) :
    Real.sinh (halfEnergy L p) = Real.sqrt (sinSum L p) :=
  (u1CompactTorusOSDefect4D_decomposition_and_unbounded (T := 1) le_rfl hL).1 p

theorem halfEnergy_nonneg {L : ℕ} (hL : 1 ≤ L) (p : Fin 3 → Fin L) : 0 ≤ halfEnergy L p := by
  rw [← Real.sinh_nonneg_iff, sinh_halfEnergy hL p]
  exact Real.sqrt_nonneg _

theorem sinh_halfEnergy_sq {L : ℕ} (hL : 1 ≤ L) (p : Fin 3 → Fin L) :
    Real.sinh (halfEnergy L p) ^ 2 = sinSum L p := by
  rw [sinh_halfEnergy hL p, Real.sq_sqrt (sinSum_nonneg L p)]

/-- A momentum that is not zero has a positive energy. -/
theorem halfEnergy_pos {L : ℕ} (hL : 1 ≤ L) {p : Fin 3 → Fin L}
    (hp : ∃ j : Fin 3, (p j).val ≠ 0) : 0 < halfEnergy L p := by
  obtain ⟨j, hj⟩ := hp
  rw [← Real.sinh_pos_iff, sinh_halfEnergy hL p, Real.sqrt_pos]
  have hL0 : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have h1 : (0 : ℝ) < ((p j : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hj
  have h2 : ((p j : ℕ) : ℝ) < (L : ℝ) := by exact_mod_cast (p j).isLt
  have h3 : 0 < Real.sin (Real.pi * ((p j : ℕ) : ℝ) / (L : ℝ)) := by
    refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
    rw [div_lt_iff₀ hL0]
    exact mul_lt_mul_of_pos_left h2 Real.pi_pos
  refine lt_of_lt_of_le (pow_pos h3 2) ?_
  exact Finset.single_le_sum
    (f := fun j : Fin 3 ↦ Real.sin (Real.pi * ((p j : ℕ) : ℝ) / (L : ℝ)) ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)

/-- The momenta that are not zero. -/
def modes (L : ℕ) : Finset (Fin 3 → Fin L) :=
  (Finset.univ : Finset (Fin 3 → Fin L)).filter fun p ↦ ∃ j : Fin 3, (p j).val ≠ 0

/-- **The reading of free light on the box `T × L³`** as a sum of `log coth` over the momenta
that are not zero, and the part of the three holonomies. -/
theorem reading_eq {T L : ℕ} (hT : 1 ≤ T) (hL : 1 ≤ L) {β : ℝ} (hβ : 0 < β) :
    u1CompactTorusOSDefect4D T L β =
      2 * ∑ p ∈ modes L, logCoth ((T : ℝ) * halfEnergy L p) +
        (3 / 2 : ℝ) * Real.log (4 * Real.pi * β * (L : ℝ) / (T : ℝ)) := by
  rw [((u1CompactTorusOSDefect4D_decomposition_and_unbounded hT hL).2.1 hβ).1]
  congr 2
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have h : u1LatticePhotonDispersion3D L p * (T : ℝ) / 2 = (T : ℝ) * halfEnergy L p := by
    unfold halfEnergy
    ring
  rw [h, logCoth]

/-- The momentum of the fine box over a momentum of the coarse box: its representative of least
size. -/
def liftMode (N : ℕ) (k : Fin (2 * N)) : Fin (2 * (2 * N)) :=
  ⟨if k.val ≤ N then k.val else k.val + 2 * N, by have := k.isLt; split_ifs <;> omega⟩

theorem liftMode_injective (N : ℕ) : Function.Injective (liftMode N) := by
  intro k l h
  have h' : (if k.val ≤ N then k.val else k.val + 2 * N) =
      if l.val ≤ N then l.val else l.val + 2 * N := congrArg Fin.val h
  have hk := k.isLt
  have hl := l.isLt
  apply Fin.ext
  split_ifs at h' <;> omega

/-- With `a` the square of the sine at the fine momentum, `4 a (1 - a)` is the square of the
sine at the coarse one. -/
theorem four_mul_sin_sq_liftMode {N : ℕ} (hN : 1 ≤ N) (k : Fin (2 * N)) :
    Real.sin (Real.pi * ((k : ℕ) : ℝ) / ((2 * N : ℕ) : ℝ)) ^ 2 =
      4 * Real.sin (Real.pi * ((liftMode N k : ℕ) : ℝ) / ((2 * (2 * N) : ℕ) : ℝ)) ^ 2 *
        (1 - Real.sin (Real.pi * ((liftMode N k : ℕ) : ℝ) / ((2 * (2 * N) : ℕ) : ℝ)) ^ 2) := by
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  set x : ℝ := Real.pi * ((k : ℕ) : ℝ) / (4 * (N : ℝ)) with hx
  have h2 : Real.pi * ((k : ℕ) : ℝ) / ((2 * N : ℕ) : ℝ) = 2 * x := by
    rw [hx]
    push_cast
    ring
  have hsc := Real.sin_sq_add_cos_sq x
  rw [h2, Real.sin_two_mul]
  by_cases hk : k.val ≤ N
  · have h3 : Real.pi * ((liftMode N k : ℕ) : ℝ) / ((2 * (2 * N) : ℕ) : ℝ) = x := by
      have : (liftMode N k : ℕ) = k.val := by simp [liftMode, hk]
      rw [this, hx]
      push_cast
      ring
    rw [h3]
    have : Real.cos x ^ 2 = 1 - Real.sin x ^ 2 := by linarith
    rw [mul_pow, mul_pow, this]
    ring
  · have h3 : Real.pi * ((liftMode N k : ℕ) : ℝ) / ((2 * (2 * N) : ℕ) : ℝ) =
        x + Real.pi / 2 := by
      have : (liftMode N k : ℕ) = k.val + 2 * N := by simp [liftMode, hk]
      rw [this, hx]
      push_cast
      rw [div_add_div _ _ (by positivity) (by norm_num), div_eq_div_iff (by positivity)
        (by positivity)]
      ring
    rw [h3, Real.sin_add_pi_div_two]
    have : 1 - Real.cos x ^ 2 = Real.sin x ^ 2 := by linarith
    rw [this]
    ring

/-- A fine momentum that is not of least size has the square of its sine at least `1/2`. -/
theorem half_le_sin_sq {N : ℕ} (hN : 1 ≤ N) {q : ℕ} (h1 : N < q) (h2 : q ≤ 3 * N) :
    1 / 2 ≤ Real.sin (Real.pi * (q : ℝ) / ((2 * (2 * N) : ℕ) : ℝ)) ^ 2 := by
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have h1' : (N : ℝ) ≤ (q : ℝ) := by exact_mod_cast h1.le
  have h2' : (q : ℝ) ≤ 3 * (N : ℝ) := by exact_mod_cast h2
  set y : ℝ := Real.pi * (q : ℝ) / ((2 * (2 * N) : ℕ) : ℝ) with hy
  have hy2 : 2 * y = Real.pi * (q : ℝ) / (2 * (N : ℝ)) := by
    rw [hy]
    push_cast
    ring
  have hlow : Real.pi / 2 ≤ 2 * y := by
    rw [hy2, le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left h1' Real.pi_pos.le]
  have hup : 2 * y ≤ Real.pi + Real.pi / 2 := by
    rw [hy2, div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left h2' Real.pi_pos.le]
  have hc := Real.cos_nonpos_of_pi_div_two_le_of_le hlow hup
  rw [Real.cos_two_mul] at hc
  have hsc := Real.sin_sq_add_cos_sq y
  linarith

/-! ## Section 3. Every coarse mode falls, and the rest is small -/

/-- **Every coarse mode falls**: the energy of the fine momentum over two steps is at least the
energy of the coarse momentum over one step. -/
theorem coarse_half_le_fine {N : ℕ} (hN : 1 ≤ N) (p : Fin 3 → Fin (2 * N)) :
    halfEnergy (2 * N) p ≤ 2 * halfEnergy (2 * (2 * N)) (fun j ↦ liftMode N (p j)) := by
  have hLc : 1 ≤ 2 * N := by omega
  have hLf : 1 ≤ 2 * (2 * N) := by omega
  set q : Fin 3 → Fin (2 * (2 * N)) := fun j ↦ liftMode N (p j)
  have hq0 := halfEnergy_nonneg hLf q
  rw [← Real.sinh_le_sinh, sinh_halfEnergy hLc p, Real.sqrt_le_iff]
  refine ⟨Real.sinh_nonneg_iff.mpr (by linarith), ?_⟩
  have hS := sinh_halfEnergy_sq hLf q
  have hch := Real.cosh_sq (halfEnergy (2 * (2 * N)) q)
  have hA := sinSum_nonneg (2 * (2 * N)) q
  rw [Real.sinh_two_mul, mul_pow, mul_pow, hch, hS]
  have hc : sinSum (2 * N) p ≤ 4 * sinSum (2 * (2 * N)) q := by
    unfold sinSum
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [four_mul_sin_sq_liftMode hN (p j)]
    have h0 := sq_nonneg (Real.sin (Real.pi * ((q j : ℕ) : ℝ) / ((2 * (2 * N) : ℕ) : ℝ)))
    have hqj : q j = liftMode N (p j) := rfl
    rw [hqj] at h0 ⊢
    nlinarith [mul_nonneg h0 h0]
  nlinarith [mul_nonneg hA hA]

/-- A fine momentum over no coarse one: its term is at most `2 / (12^N - 1)`. -/
theorem fine_rest_le {N : ℕ} (hN : 1 ≤ N) {q : Fin 3 → Fin (2 * (2 * N))}
    (hS : 1 / 2 ≤ sinSum (2 * (2 * N)) q) :
    logCoth ((N : ℝ) * (2 * halfEnergy (2 * (2 * N)) q)) ≤ 2 / ((12 : ℝ) ^ N - 1) := by
  have hLf : 1 ≤ 2 * (2 * N) := by omega
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  set h : ℝ := halfEnergy (2 * (2 * N)) q
  have h0 : 0 ≤ h := halfEnergy_nonneg hLf q
  have hsq : Real.sinh h ^ 2 = sinSum (2 * (2 * N)) q := sinh_halfEnergy_sq hLf q
  have hC : 2 ≤ Real.cosh (2 * h) := by
    rw [Real.cosh_two_mul, Real.cosh_sq]
    linarith
  have hD0 : 0 ≤ Real.sinh (2 * h) := Real.sinh_nonneg_iff.mpr (by linarith)
  have hCD := Real.cosh_sq (2 * h)
  have hD : 17 / 10 ≤ Real.sinh (2 * h) := by
    by_contra hlt
    rw [not_le] at hlt
    nlinarith [mul_nonneg (sub_nonneg.mpr hlt.le) hD0,
      mul_nonneg (sub_nonneg.mpr hC) (sub_nonneg.mpr hC)]
  have hE : 37 / 10 ≤ Real.exp (2 * h) := by
    rw [← Real.cosh_add_sinh]
    linarith
  have h12 : (12 : ℝ) ≤ Real.exp (4 * h) := by
    have : Real.exp (4 * h) = Real.exp (2 * h) * Real.exp (2 * h) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [this]
    nlinarith
  have hpow : (12 : ℝ) ^ N ≤ Real.exp (2 * ((N : ℝ) * (2 * h))) := by
    have : Real.exp (2 * ((N : ℝ) * (2 * h))) = Real.exp (4 * h) ^ N := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [this]
    exact pow_le_pow_left₀ (by norm_num) h12 N
  have hpos : 0 < h := by
    rcases h0.lt_or_eq with h1 | h1
    · exact h1
    · exfalso
      rw [← h1] at hC
      norm_num at hC
  have h1 : (1 : ℝ) < (12 : ℝ) ^ N := one_lt_pow₀ (by norm_num) (by omega)
  refine (logCoth_le (mul_pos hN0 (mul_pos two_pos hpos))).trans ?_
  exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)

/-- The lowest momentum of the coarse box: one step along the first axis. -/
def lowMode {N : ℕ} (hN : 1 ≤ N) : Fin 3 → Fin (2 * N) :=
  fun j ↦ if j = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩

/-- **The lowest mode alone falls by at least `32 / (1815 N²)`.** -/
theorem lowest_gain {N : ℕ} (hN : 8 ≤ N) :
    32 / (1815 * (N : ℝ) ^ 2) ≤
      logCoth ((N : ℝ) * halfEnergy (2 * N) (lowMode (by omega : 1 ≤ N))) -
        logCoth ((N : ℝ) * (2 * halfEnergy (2 * (2 * N))
          (fun j ↦ liftMode N (lowMode (by omega : 1 ≤ N) j)))) := by
  have hN1 : 1 ≤ N := by omega
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hN8 : (8 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hLc : 1 ≤ 2 * N := by omega
  have hLf : 1 ≤ 2 * (2 * N) := by omega
  set p : Fin 3 → Fin (2 * N) := lowMode hN1 with hp
  set q : Fin 3 → Fin (2 * (2 * N)) := fun j ↦ liftMode N (p j) with hq
  set u : ℝ := halfEnergy (2 * N) p with hu
  set w : ℝ := halfEnergy (2 * (2 * N)) q with hw
  set θ : ℝ := Real.pi / (4 * (N : ℝ)) with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 / 8 := by
    rw [hθ, div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_le_four]
  have hθ2 : θ ≤ Real.pi / 2 := by
    have := Real.pi_gt_three
    linarith
  set σ : ℝ := Real.sin θ with hσ
  set c : ℝ := Real.cos θ with hc
  have hσup : σ ≤ θ := Real.sin_le hθ0.le
  have hσlow : 1 / (2 * (N : ℝ)) ≤ σ := by
    have h := Real.mul_le_sin hθ0.le hθ2
    have h' : 2 / Real.pi * θ = 1 / (2 * (N : ℝ)) := by
      rw [hθ, div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity)]
      ring
    rw [h'] at h
    exact h
  have hσ0 : 0 < σ := lt_of_lt_of_le (by positivity) hσlow
  have hc0 : 0 ≤ c := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) hθ2
  have hsc : σ ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  -- the sums of squares at the lowest mode
  have hSc : sinSum (2 * N) p = (2 * σ * c) ^ 2 := by
    unfold sinSum
    rw [Fin.sum_univ_three]
    have h0 : ((p 0 : ℕ) : ℝ) = 1 := by simp [hp, lowMode]
    have h1 : ((p 1 : ℕ) : ℝ) = 0 := by simp [hp, lowMode]
    have h2 : ((p 2 : ℕ) : ℝ) = 0 := by simp [hp, lowMode]
    have h3 : Real.pi * 1 / ((2 * N : ℕ) : ℝ) = 2 * θ := by
      rw [hθ]
      push_cast
      ring
    rw [h0, h1, h2, h3, Real.sin_two_mul]
    simp [hσ, hc]
  have hSf : sinSum (2 * (2 * N)) q = σ ^ 2 := by
    unfold sinSum
    rw [Fin.sum_univ_three]
    have h0 : ((q 0 : ℕ) : ℝ) = 1 := by simp [hq, hp, lowMode, liftMode, hN1]
    have h1 : ((q 1 : ℕ) : ℝ) = 0 := by simp [hq, hp, lowMode, liftMode]
    have h2 : ((q 2 : ℕ) : ℝ) = 0 := by simp [hq, hp, lowMode, liftMode]
    have h3 : Real.pi * 1 / ((2 * (2 * N) : ℕ) : ℝ) = θ := by
      rw [hθ]
      push_cast
      ring
    rw [h0, h1, h2, h3]
    simp [hσ]
  have hsu : Real.sinh u = 2 * σ * c := by
    rw [hu, sinh_halfEnergy hLc p, hSc]
    exact Real.sqrt_sq (by positivity)
  have hsw : Real.sinh w = σ := by
    rw [hw, sinh_halfEnergy hLf q, hSf]
    exact Real.sqrt_sq hσ0.le
  have hw0 : 0 ≤ w := halfEnergy_nonneg hLf q
  have hu0 : 0 < u := by
    rw [hu]
    exact halfEnergy_pos hLc ⟨0, by simp [hp, lowMode]⟩
  have huv : u ≤ 2 * w := coarse_half_le_fine hN1 p
  -- the difference of the two energies
  have hC := Real.cosh_sq w
  have hC0 := Real.cosh_pos w
  rw [hsw] at hC
  have hsum : Real.cosh w + c ≤ 2 := by
    by_contra hlt
    rw [not_le, ← sub_pos] at hlt
    nlinarith [sq_nonneg (Real.cosh w - c), mul_pos hlt hC0, mul_nonneg hlt.le hc0]
  have hle : c ≤ Real.cosh w := (Real.cos_le_one θ).trans (Real.one_le_cosh w)
  have hdiff : σ ^ 2 ≤ Real.cosh w - c := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr hsum)]
  have hslope := sinh_sub_sinh_le hu0.le huv
  rw [Real.sinh_two_mul, Real.cosh_two_mul, hsw, hsu, hC] at hslope
  have hσ8 : σ ≤ 1 / 8 := hσup.trans hθ1
  have hσsq : σ ^ 2 ≤ 1 / 64 := by nlinarith
  have hvu : 0 ≤ 2 * w - u := sub_nonneg.mpr huv
  have h3 : 2 * σ ^ 3 ≤ 33 / 32 * (2 * w - u) := by
    have h31 : 2 * σ * σ ^ 2 ≤ 2 * σ * (Real.cosh w - c) :=
      mul_le_mul_of_nonneg_left hdiff (by positivity)
    have h32 : (σ ^ 2 + 1 + σ ^ 2) * (2 * w - u) ≤ 33 / 32 * (2 * w - u) :=
      mul_le_mul_of_nonneg_right (by linarith) hvu
    nlinarith
  have h4 : 1 / (8 * (N : ℝ) ^ 3) ≤ σ ^ 3 := by
    have h41 := pow_le_pow_left₀ (by positivity) hσlow 3
    have h42 : (1 / (2 * (N : ℝ))) ^ 3 = 1 / (8 * (N : ℝ) ^ 3) := by
      rw [div_pow, mul_pow]
      norm_num
    rw [h42] at h41
    exact h41
  have h5 : 8 / (33 * (N : ℝ) ^ 2) ≤ (N : ℝ) * (2 * w) - (N : ℝ) * u := by
    have h51 : 8 / (33 * (N : ℝ) ^ 3) ≤ 2 * w - u := by
      have h52 : 8 / (33 * (N : ℝ) ^ 3) = 32 / 33 * (2 * (1 / (8 * (N : ℝ) ^ 3))) := by
        ring
      rw [h52]
      linarith
    have h53 := mul_le_mul_of_nonneg_left h51 hN0.le
    have h54 : (N : ℝ) * (8 / (33 * (N : ℝ) ^ 3)) = 8 / (33 * (N : ℝ) ^ 2) := by
      rw [mul_div_assoc', div_eq_div_iff (by positivity) (by positivity)]
      ring
    rw [h54] at h53
    linarith
  -- the exponential
  have hy : 2 * ((N : ℝ) * (2 * w)) ≤ 4 := by
    have hwσ : w ≤ σ := by
      rw [← hsw]
      exact Real.self_le_sinh_iff.mpr hw0
    have h6 : (N : ℝ) * w ≤ (N : ℝ) * θ := mul_le_mul_of_nonneg_left (hwσ.trans hσup) hN0.le
    have h7 : (N : ℝ) * θ = Real.pi / 4 := by
      rw [hθ, mul_div_assoc', div_eq_div_iff (by positivity) (by norm_num)]
      ring
    have := Real.pi_le_four
    linarith
  have hE : Real.exp (2 * ((N : ℝ) * (2 * w))) ≤ 55 := by
    refine (Real.exp_le_exp.mpr hy).trans ?_
    have h8 : Real.exp 4 = Real.exp 1 ^ 4 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [h8]
    have h9 := Real.exp_one_lt_d9
    have h10 := pow_le_pow_left₀ (Real.exp_pos 1).le h9.le 4
    refine h10.trans ?_
    norm_num
  have hg := gain_le (mul_pos hN0 hu0) (mul_le_mul_of_nonneg_left huv hN0.le)
  refine le_trans ?_ hg
  have hEp : 0 < Real.exp (2 * ((N : ℝ) * (2 * w))) := Real.exp_pos _
  rw [le_div_iff₀ hEp]
  have h11 : 32 / (1815 * (N : ℝ) ^ 2) * Real.exp (2 * ((N : ℝ) * (2 * w))) ≤
      32 / (1815 * (N : ℝ) ^ 2) * 55 := mul_le_mul_of_nonneg_left hE (by positivity)
  refine h11.trans ?_
  have h12 : 32 / (1815 * (N : ℝ) ^ 2) * 55 = 4 * (8 / (33 * (N : ℝ) ^ 2)) := by
    ring
  rw [h12]
  linarith

/-! ## Section 4. The reading falls at every doubling -/

/-- `7260 N⁵ + 1 < 12^N` from `N = 8` on. -/
theorem pow_five_lt {N : ℕ} (hN : 8 ≤ N) : 7260 * N ^ 5 + 1 < 12 ^ N := by
  induction N, hN using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h1 : (n + 1) ^ 5 ≤ 2 * n ^ 5 := by
      have h2 : 8 * (n + 1) ≤ 9 * n := by omega
      have h3 := Nat.pow_le_pow_left h2 5
      rw [mul_pow, mul_pow] at h3
      norm_num at h3
      omega
    rw [pow_succ 12 n]
    omega

/-- A fine momentum that is not zero lies over a coarse momentum that is not zero, or the sum of
the squares of its sines is at least `1/2`. -/
theorem over_or_half {N : ℕ} (hN : 1 ≤ N) {q : Fin 3 → Fin (2 * (2 * N))}
    (hq : q ∈ modes (2 * (2 * N)))
    (hq' : q ∉ (modes (2 * N)).image fun p j ↦ liftMode N (p j)) :
    1 / 2 ≤ sinSum (2 * (2 * N)) q := by
  by_cases h : ∃ j, N < (q j).val ∧ (q j).val ≤ 3 * N
  · obtain ⟨j, h1, h2⟩ := h
    refine (half_le_sin_sq hN h1 h2).trans ?_
    exact Finset.single_le_sum
      (f := fun j : Fin 3 ↦ Real.sin (Real.pi * ((q j : ℕ) : ℝ) / ((2 * (2 * N) : ℕ) : ℝ)) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
  · exfalso
    apply hq'
    have h' : ∀ j, (q j).val ≤ N ∨ 3 * N < (q j).val := by
      intro j
      by_contra hj
      exact h ⟨j, by omega, by omega⟩
    have hlt : ∀ j, (if (q j).val ≤ N then (q j).val else (q j).val - 2 * N) < 2 * N := by
      intro j
      have := (q j).isLt
      split_ifs <;> omega
    rw [Finset.mem_image]
    refine ⟨fun j ↦ ⟨if (q j).val ≤ N then (q j).val else (q j).val - 2 * N, hlt j⟩, ?_, ?_⟩
    · obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hq).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, ?_⟩
      have := h' j
      change (if (q j).val ≤ N then (q j).val else (q j).val - 2 * N) ≠ 0
      split_ifs <;> omega
    · funext j
      apply Fin.ext
      have h1 := h' j
      have h2 := (q j).isLt
      change (if (if (q j).val ≤ N then (q j).val else (q j).val - 2 * N) ≤ N then
          (if (q j).val ≤ N then (q j).val else (q j).val - 2 * N) else
          (if (q j).val ≤ N then (q j).val else (q j).val - 2 * N) + 2 * N) = (q j).val
      split_ifs <;> omega

/-- **The reading of free light falls at every doubling of the box, from the side eight on, at
every coupling.** -/
theorem u1CompactTorusOSDefect4D_double_lt {N : ℕ} (hN : 8 ≤ N) {β : ℝ} (hβ : 0 < β) :
    u1CompactTorusOSDefect4D (2 * N) (2 * (2 * N)) β < u1CompactTorusOSDefect4D N (2 * N) β := by
  have hN1 : 1 ≤ N := by omega
  have hNn : 0 < N := by omega
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNn
  have hLf : 1 ≤ 2 * (2 * N) := by omega
  rw [reading_eq (T := 2 * N) (by omega) hLf hβ, reading_eq (L := 2 * N) hN1 (by omega) hβ]
  have hlog : 4 * Real.pi * β * ((2 * (2 * N) : ℕ) : ℝ) / ((2 * N : ℕ) : ℝ) =
      4 * Real.pi * β * ((2 * N : ℕ) : ℝ) / (N : ℝ) := by
    rw [div_eq_div_iff (by positivity) (by positivity)]
    push_cast
    ring
  rw [hlog]
  have hterm : ∀ q : Fin 3 → Fin (2 * (2 * N)),
      logCoth (((2 * N : ℕ) : ℝ) * halfEnergy (2 * (2 * N)) q) =
        logCoth ((N : ℝ) * (2 * halfEnergy (2 * (2 * N)) q)) := by
    intro q
    congr 1
    push_cast
    ring
  simp only [hterm]
  set Φ : (Fin 3 → Fin (2 * N)) → Fin 3 → Fin (2 * (2 * N)) :=
    fun p j ↦ liftMode N (p j)
  set tf : (Fin 3 → Fin (2 * (2 * N))) → ℝ :=
    fun q ↦ logCoth ((N : ℝ) * (2 * halfEnergy (2 * (2 * N)) q))
  set tc : (Fin 3 → Fin (2 * N)) → ℝ :=
    fun p ↦ logCoth ((N : ℝ) * halfEnergy (2 * N) p)
  have hinj : Function.Injective Φ := fun p p' h ↦
    funext fun j ↦ liftMode_injective N (congrFun h j)
  have hsub : (modes (2 * N)).image Φ ⊆ modes (2 * (2 * N)) := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hp).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, ?_⟩
    change (if (p j).val ≤ N then (p j).val else (p j).val + 2 * N) ≠ 0
    split_ifs <;> omega
  -- the part over the coarse momenta
  have himage : ∑ q ∈ (modes (2 * N)).image Φ, tf q = ∑ p ∈ modes (2 * N), tf (Φ p) :=
    Finset.sum_image fun p _ p' _ h ↦ hinj h
  have hlowmem : lowMode hN1 ∈ modes (2 * N) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, by simp [lowMode]⟩
  have hfall : ∀ p ∈ modes (2 * N), 0 ≤ tc p - tf (Φ p) := by
    intro p hp
    refine sub_nonneg.mpr (logCoth_anti ?_ ?_)
    · exact mul_pos hN0 (halfEnergy_pos (by omega) (Finset.mem_filter.mp hp).2)
    · exact mul_le_mul_of_nonneg_left (coarse_half_le_fine hN1 p) hN0.le
  have hgain : 32 / (1815 * (N : ℝ) ^ 2) ≤
      ∑ p ∈ modes (2 * N), tc p - ∑ p ∈ modes (2 * N), tf (Φ p) := by
    rw [← Finset.sum_sub_distrib]
    exact (lowest_gain hN).trans (Finset.single_le_sum (f := fun p ↦ tc p - tf (Φ p))
      hfall hlowmem)
  -- the rest
  have h12 : (7260 : ℝ) * (N : ℝ) ^ 5 + 1 < (12 : ℝ) ^ N := by exact_mod_cast pow_five_lt hN
  have hP : (0 : ℝ) < (12 : ℝ) ^ N - 1 := by
    have : (0 : ℝ) < 7260 * (N : ℝ) ^ 5 := by positivity
    linarith
  have hrest : ∑ q ∈ modes (2 * (2 * N)) \ (modes (2 * N)).image Φ, tf q ≤
      64 * (N : ℝ) ^ 3 * (2 / ((12 : ℝ) ^ N - 1)) := by
    have h1 : ∀ q ∈ modes (2 * (2 * N)) \ (modes (2 * N)).image Φ,
        tf q ≤ 2 / ((12 : ℝ) ^ N - 1) := by
      intro q hq
      obtain ⟨h2, h3⟩ := Finset.mem_sdiff.mp hq
      exact fine_rest_le hN1 (over_or_half hN1 h2 h3)
    refine (Finset.sum_le_card_nsmul _ _ _ h1).trans ?_
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (by norm_num) hP.le)
    have h4 : (modes (2 * (2 * N)) \ (modes (2 * N)).image Φ).card ≤ 64 * N ^ 3 := by
      refine (Finset.card_le_univ _).trans (le_of_eq ?_)
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      ring
    exact_mod_cast h4
  have hsmall : 64 * (N : ℝ) ^ 3 * (2 / ((12 : ℝ) ^ N - 1)) < 32 / (1815 * (N : ℝ) ^ 2) := by
    rw [mul_div_assoc', div_lt_div_iff₀ hP (by positivity)]
    have h5 : 64 * (N : ℝ) ^ 3 * 2 * (1815 * (N : ℝ) ^ 2) = 32 * (7260 * (N : ℝ) ^ 5) := by ring
    rw [h5]
    linarith
  have hsplit := Finset.sum_sdiff (f := tf) hsub
  rw [himage] at hsplit
  linarith

/-- After any number of doublings the reading of free light is at most that of the first box. -/
theorem u1CompactTorusOSDefect4D_doublings_le {N : ℕ} (hN : 8 ≤ N) {β : ℝ} (hβ : 0 < β)
    (n : ℕ) :
    u1CompactTorusOSDefect4D (2 ^ n * N) (2 * (2 ^ n * N)) β ≤
      u1CompactTorusOSDefect4D N (2 * N) β := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : 2 ^ (n + 1) * N = 2 * (2 ^ n * N) := by ring
    have h2 : 8 ≤ 2 ^ n * N := hN.trans (Nat.le_mul_of_pos_left N (by positivity))
    rw [h1]
    exact (u1CompactTorusOSDefect4D_double_lt h2 hβ).le.trans ih

/-- **A field that falls at every zoom and is never cold**: from the coupling `1 / (4 π)` on, after
any number of doublings from a side at least eight, the reading of free light is above the bar
`1/80`, and the next doubling lowers it. -/
theorem u1CompactTorusOSDefect4D_falls_and_never_cold {N : ℕ} (hN : 8 ≤ N) {β : ℝ}
    (hβ : 1 / (4 * Real.pi) ≤ β) (n : ℕ) :
    1 / 80 < u1CompactTorusOSDefect4D (2 ^ n * N) (2 * (2 ^ n * N)) β ∧
      u1CompactTorusOSDefect4D (2 ^ (n + 1) * N) (2 * (2 ^ (n + 1) * N)) β <
        u1CompactTorusOSDefect4D (2 ^ n * N) (2 * (2 ^ n * N)) β := by
  have hβ0 : 0 < β := lt_of_lt_of_le (by positivity) hβ
  have h2 : 8 ≤ 2 ^ n * N := hN.trans (Nat.le_mul_of_pos_left N (by positivity))
  have h3 : 1 ≤ 2 ^ n * N := by omega
  have h1 : 2 ^ (n + 1) * N = 2 * (2 ^ n * N) := by ring
  refine ⟨(u1CompactTorusOSDefect4D_decomposition_and_unbounded h3 h3).2.2.2.1 hβ, ?_⟩
  rw [h1]
  exact u1CompactTorusOSDefect4D_double_lt h2 hβ0

end Aperanton.FreeLightFallsAtEveryDoubling4D
