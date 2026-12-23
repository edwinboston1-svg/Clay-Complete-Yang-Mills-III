/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SecondDifferencesOfTheGreenFunctionOfZ4AgainstTheContinuumKernel4D

/-!
# The limit of the second differences of the Green function of `ℤ⁴` at large distance

Namespace `Aperanton.LimitOfTheSecondDifferencesOfTheGreenFunctionOfZ4AtLargeDistance4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed. PROBE AND FORGED CLAIM OWED
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).

## What it binds

The comparison `tendsto_scaled_error` of the second difference `dd α β green` with the second
difference of the continuum kernel `phi z = 1 / (4 π² |z|²)` (root 2339), the
squared norm `normSq` and the norm `infNormZ4` of root 705.

## What it proves

* `hess α β x = (8 x_α x_β - 2 δ_αβ |x|²) / (4 π² |x|²)`: the fourth power of the distance times
  the second derivative `∂_α ∂_β` of `1 / (4 π² |x|²)`; `abs_hess_le`: `|hess α β x| ≤ 1`.
* `Small s`: `s x / |x|² → 0` along the cofinite filter and `s x ² ≤ K |x|²` at all but
  finitely many sites; constants, coordinates, sums and multiples are of this kind.
  `tendsto_rem`: for such `s`,

      |x|⁴ / (|x|² + s x) - (|x|² - s x + s x ² / |x|²) → 0.

* `tendsto_dd_phi`: for every fixed site `c`, `|x|⁴ dd α β phi (x + c) - hess α β x → 0`.
* `tendsto_dd_green`: THE LIMIT. For every fixed site `c` and all `α β`,

      |x|⁴ dd α β green (x + c) - hess α β x → 0   along the cofinite filter of `ℤ⁴`:

  the second differences of the Green function of the lattice, at the sites `x + c`, are
  `(8 x_α x_β - 2 δ_αβ |x|²) / (4 π² |x|⁶)` up to a term below every multiple of `|x|⁻⁴`.

## The controls

The trace: `∑_α hess α α x = (8 |x|² - 8 |x|²) / (4 π² |x|²) = 0`, as for a harmonic function
(a number at the desk; the sum is not a statement of this text). `hess` is `0` at the origin
by the division by zero of Lean, and the limit is along the cofinite filter, where the origin
does not count. The limit is the same for every fixed `c`: a shift of the site by a bounded
vector changes `|x|⁴ dd` by a term that tends to `0`.

## The field it works towards

The coarse two-point law of `CoverSpanningCutSetLayer2AHyp` (root 626; the premise `h2A` of the
end theorem of root 1594), through `pairKernel` (root 1788): each of its entries is a
combination of at most four second differences of `green` at a site `x + c` with `c` among
finitely many vectors, and its square times `|x|⁸` has the limit that this text gives.
-/

namespace Aperanton.LimitOfTheSecondDifferencesOfTheGreenFunctionOfZ4AtLargeDistance4D

open Filter
open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.GreenFunctionOfTheLatticeZ4AsTheTimeIntegralOfItsHeatKernel4D
open Aperanton.EntriesOfTheLatticeProjectionAsSecondDifferencesOfTheGreenFunction4D
open Aperanton.SecondDifferencesOfTheGreenFunctionOfZ4AgainstTheContinuumKernel4D
open scoped Real Topology

set_option autoImplicit false
noncomputable section

/-! ## The squared norm at infinity -/

theorem tendsto_normSq_cofinite : Tendsto normSq cofinite atTop :=
  tendsto_atTop_mono sq_infNorm_le_normSq
    ((tendsto_pow_atTop (two_ne_zero)).comp tendsto_infNorm_cofinite)

theorem eventually_one_le_normSq : ∀ᶠ x : SiteZ4 in cofinite, 1 ≤ normSq x :=
  tendsto_normSq_cofinite.eventually (eventually_ge_atTop 1)

theorem tendsto_inv_normSq : Tendsto (fun x : SiteZ4 => (normSq x)⁻¹) cofinite (𝓝 0) :=
  tendsto_inv_atTop_zero.comp tendsto_normSq_cofinite

theorem sq_coord_le_normSq (x : SiteZ4) (μ : Fin 4) : (x μ : ℝ) ^ 2 ≤ normSq x := by
  unfold normSq
  exact Finset.single_le_sum (f := fun ν : Fin 4 => (x ν : ℝ) ^ 2) (fun ν _ => sq_nonneg _)
    (Finset.mem_univ μ)

theorem tendsto_coord_div_normSq (μ : Fin 4) :
    Tendsto (fun x : SiteZ4 => (x μ : ℝ) / normSq x) cofinite (𝓝 0) := by
  have hN : Tendsto (fun x : SiteZ4 => ((infNormZ4 x : ℝ))⁻¹) cofinite (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_infNorm_cofinite
  refine squeeze_zero_norm' ?_ hN
  filter_upwards [tendsto_infNorm_cofinite.eventually (eventually_ge_atTop (1 : ℝ))] with x hx
  have hN0 : (0 : ℝ) < (infNormZ4 x : ℝ) := by linarith
  have hQ : (infNormZ4 x : ℝ) ^ 2 ≤ normSq x := sq_infNorm_le_normSq x
  have hQ0 : 0 < normSq x := lt_of_lt_of_le (pow_pos hN0 2) hQ
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hQ0, div_le_iff₀ hQ0]
  calc |(x μ : ℝ)| ≤ (infNormZ4 x : ℝ) := abs_coord_le_infNorm x μ
    _ = ((infNormZ4 x : ℝ))⁻¹ * (infNormZ4 x : ℝ) ^ 2 := by
        rw [pow_two, ← mul_assoc, inv_mul_cancel₀ hN0.ne', one_mul]
    _ ≤ ((infNormZ4 x : ℝ))⁻¹ * normSq x :=
        mul_le_mul_of_nonneg_left hQ (inv_nonneg.mpr hN0.le)

theorem infNorm_le_add (x c : SiteZ4) : infNormZ4 x ≤ infNormZ4 (x + c) + infNormZ4 c := by
  obtain ⟨μ, hμ⟩ := exists_coord_eq_infNorm x
  have h1 := natAbs_le_infNorm (x + c) μ
  have h2 := natAbs_le_infNorm c μ
  rw [Pi.add_apply] at h1
  omega

/-! ## The functions below the norm -/

/-- A function of the sites below the norm: its quotient by `|x|²` tends to `0`, and its square
is at most a multiple of `|x|²` at all but finitely many sites. -/
def Small (s : SiteZ4 → ℝ) : Prop :=
  Tendsto (fun x => s x / normSq x) cofinite (𝓝 0) ∧
    ∃ K : ℝ, ∀ᶠ x in cofinite, s x ^ 2 ≤ K * normSq x

theorem Small.congr {s t : SiteZ4 → ℝ} (hs : Small s) (h : ∀ x, s x = t x) : Small t := by
  have e : s = t := funext h
  rwa [e] at hs

theorem small_const (a : ℝ) : Small fun _ => a := by
  refine ⟨?_, a ^ 2, ?_⟩
  · have h := tendsto_inv_normSq.const_mul a
    rw [mul_zero] at h
    refine h.congr fun x => ?_
    rw [div_eq_mul_inv]
  · filter_upwards [eventually_one_le_normSq] with x hx
    exact le_mul_of_one_le_right (sq_nonneg a) hx

theorem small_coord (μ : Fin 4) : Small fun x => (x μ : ℝ) :=
  ⟨tendsto_coord_div_normSq μ, 1, Eventually.of_forall fun x => by
    rw [one_mul]
    exact sq_coord_le_normSq x μ⟩

theorem Small.add {s t : SiteZ4 → ℝ} (hs : Small s) (ht : Small t) :
    Small fun x => s x + t x := by
  obtain ⟨hs1, K, hK⟩ := hs
  obtain ⟨ht1, K', hK'⟩ := ht
  refine ⟨?_, 2 * K + 2 * K', ?_⟩
  · have h := hs1.add ht1
    rw [add_zero] at h
    refine h.congr fun x => ?_
    rw [add_div]
  · filter_upwards [hK, hK'] with x h1 h2
    nlinarith [sq_nonneg (s x - t x)]

theorem Small.const_mul {s : SiteZ4 → ℝ} (a : ℝ) (hs : Small s) :
    Small fun x => a * s x := by
  obtain ⟨hs1, K, hK⟩ := hs
  refine ⟨?_, a ^ 2 * K, ?_⟩
  · have h := hs1.const_mul a
    rw [mul_zero] at h
    refine h.congr fun x => ?_
    rw [mul_div_assoc]
  · filter_upwards [hK] with x h1
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg a)
    calc (a * s x) ^ 2 = a ^ 2 * s x ^ 2 := by ring
      _ ≤ a ^ 2 * (K * normSq x) := h2
      _ = a ^ 2 * K * normSq x := by ring

theorem Small.neg {s : SiteZ4 → ℝ} (hs : Small s) : Small fun x => -s x :=
  (hs.const_mul (-1)).congr fun x => by ring

theorem Small.sub {s t : SiteZ4 → ℝ} (hs : Small s) (ht : Small t) :
    Small fun x => s x - t x :=
  (hs.add ht.neg).congr fun x => by ring

/-! ## The expansion of `|x|⁴ / (|x|² + s)` to the second order -/

/-- The remainder of the expansion of `|x|⁴ / (|x|² + s)` to the second order in `s`. -/
def rem (s : SiteZ4 → ℝ) (x : SiteZ4) : ℝ :=
  normSq x ^ 2 / (normSq x + s x) - (normSq x - s x + s x ^ 2 / normSq x)

theorem rem_eq {a s : ℝ} (ha : 0 < a) (has : 0 < a + s) :
    a ^ 2 / (a + s) - (a - s + s ^ 2 / a) = -(s / a * (s ^ 2 / (a + s))) := by
  have hu : a ^ 2 / (a + s) * (a + s) = a ^ 2 := div_mul_cancel₀ _ has.ne'
  have hw : s ^ 2 / a * a = s ^ 2 := div_mul_cancel₀ _ ha.ne'
  have hv : s ^ 2 / (a + s) * (a + s) = s ^ 2 := div_mul_cancel₀ _ has.ne'
  have hr : s / a * a = s := div_mul_cancel₀ _ ha.ne'
  have hE : (a ^ 2 / (a + s) - (a - s + s ^ 2 / a) + s / a * (s ^ 2 / (a + s))) *
      (a * (a + s)) = 0 := by
    linear_combination a * hu - (a + s) * hw + s / a * a * hv + s ^ 2 * hr
  have hne : a * (a + s) ≠ 0 := (mul_pos ha has).ne'
  have h0 := (mul_eq_zero.mp hE).resolve_right hne
  linarith

theorem tendsto_rem {s : SiteZ4 → ℝ} (hs : Small s) :
    Tendsto (fun x => rem s x) cofinite (𝓝 0) := by
  obtain ⟨hs1, K, hK⟩ := hs
  have hlim : Tendsto (fun x => 2 * K * ‖s x / normSq x‖) cofinite (𝓝 0) := by
    have h := (hs1.norm).const_mul (2 * K)
    rwa [norm_zero, mul_zero] at h
  have hhalf : ∀ᶠ x in cofinite, dist (s x / normSq x) 0 < 1 / 2 :=
    (Metric.tendsto_nhds.mp hs1) (1 / 2) (by norm_num)
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [hK, hhalf, eventually_one_le_normSq] with x hKx hhx h1x
  have hQ : 0 < normSq x := by linarith
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hQ, div_lt_iff₀ hQ] at hhx
  have hQs : normSq x / 2 ≤ normSq x + s x := by
    have h := neg_abs_le (s x)
    linarith
  have hQs0 : 0 < normSq x + s x := by linarith
  have hK0 : 0 ≤ K := nonneg_of_mul_nonneg_left ((sq_nonneg (s x)).trans hKx) hQ
  have hv0 : 0 ≤ s x ^ 2 / (normSq x + s x) := div_nonneg (sq_nonneg _) hQs0.le
  have hv : s x ^ 2 / (normSq x + s x) ≤ 2 * K := by
    rw [div_le_iff₀ hQs0]
    have h := mul_le_mul_of_nonneg_left hQs (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hK0)
    have e : 2 * K * (normSq x / 2) = K * normSq x := by ring
    rw [e] at h
    exact hKx.trans h
  have e : ‖rem s x‖ = ‖s x / normSq x‖ * (s x ^ 2 / (normSq x + s x)) := by
    unfold rem
    rw [rem_eq hQ hQs0, norm_neg, norm_mul, Real.norm_eq_abs (s x ^ 2 / (normSq x + s x)),
      abs_of_nonneg hv0]
  rw [e]
  calc ‖s x / normSq x‖ * (s x ^ 2 / (normSq x + s x)) ≤ ‖s x / normSq x‖ * (2 * K) :=
        mul_le_mul_of_nonneg_left hv (norm_nonneg _)
    _ = 2 * K * ‖s x / normSq x‖ := by ring

/-! ## The squared norm of the shifted sites -/

theorem normSq_add (x c : SiteZ4) :
    normSq (x + c) = normSq x + 2 * ∑ μ : Fin 4, (c μ : ℝ) * (x μ : ℝ) + normSq c := by
  unfold normSq
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Pi.add_apply]
  push_cast
  ring

theorem normSq_shift (z : SiteZ4) (α : Fin 4) :
    normSq (shiftZ4 z α) = normSq z + 2 * (z α : ℝ) + 1 := by
  have h : ∀ μ : Fin 4, ((shiftZ4 z α μ : ℤ) : ℝ) ^ 2 =
      (z μ : ℝ) ^ 2 + if μ = α then 2 * (z μ : ℝ) + 1 else 0 := by
    intro μ
    simp only [shiftZ4]
    split_ifs <;> push_cast <;> ring
  unfold normSq
  rw [Finset.sum_congr rfl fun μ _ => h μ, Finset.sum_add_distrib,
    Finset.sum_ite_eq' Finset.univ α, ite_eq_left (Finset.mem_univ α)]
  ring

theorem normSq_unshift (z : SiteZ4) (β : Fin 4) :
    normSq (unshiftZ4 z β) = normSq z - 2 * (z β : ℝ) + 1 := by
  have h : ∀ μ : Fin 4, ((unshiftZ4 z β μ : ℤ) : ℝ) ^ 2 =
      (z μ : ℝ) ^ 2 + if μ = β then -(2 * (z μ : ℝ)) + 1 else 0 := by
    intro μ
    simp only [unshiftZ4]
    split_ifs <;> push_cast <;> ring
  unfold normSq
  rw [Finset.sum_congr rfl fun μ _ => h μ, Finset.sum_add_distrib,
    Finset.sum_ite_eq' Finset.univ β, ite_eq_left (Finset.mem_univ β)]
  ring

/-- `|x + c|² - |x|²`. -/
def sS (c : SiteZ4) (x : SiteZ4) : ℝ := 2 * ∑ μ : Fin 4, (c μ : ℝ) * (x μ : ℝ) + normSq c

/-- The increment of `|·|²` under the forward step in the direction `α`, at the site `x + c`. -/
def sA (c : SiteZ4) (α : Fin 4) (x : SiteZ4) : ℝ := 2 * ((x α : ℝ) + (c α : ℝ)) + 1

/-- The increment of `|·|²` under the backward step in the direction `β`, at the site `x + c`. -/
def sB (c : SiteZ4) (β : Fin 4) (x : SiteZ4) : ℝ := -(2 * ((x β : ℝ) + (c β : ℝ))) + 1

/-- The Kronecker symbol of two directions. -/
def kr (α β : Fin 4) : ℝ := if β = α then 1 else 0

/-- `|x + c + e_α|² - |x|²`. -/
def s1 (c : SiteZ4) (α : Fin 4) (x : SiteZ4) : ℝ := sS c x + sA c α x

/-- `|x + c + e_α - e_β|² - |x|²`. -/
def s2 (c : SiteZ4) (α β : Fin 4) (x : SiteZ4) : ℝ :=
  sS c x + sA c α x + sB c β x - 2 * kr α β

/-- `|x + c - e_β|² - |x|²`. -/
def s4 (c : SiteZ4) (β : Fin 4) (x : SiteZ4) : ℝ := sS c x + sB c β x

theorem normSq_site3 (c x : SiteZ4) : normSq (x + c) = normSq x + sS c x := by
  unfold sS
  rw [normSq_add]
  ring

theorem normSq_site1 (c : SiteZ4) (α : Fin 4) (x : SiteZ4) :
    normSq (shiftZ4 (x + c) α) = normSq x + s1 c α x := by
  rw [normSq_shift, normSq_site3]
  unfold s1 sA
  rw [Pi.add_apply]
  push_cast
  ring

theorem normSq_site4 (c : SiteZ4) (β : Fin 4) (x : SiteZ4) :
    normSq (unshiftZ4 (x + c) β) = normSq x + s4 c β x := by
  rw [normSq_unshift, normSq_site3]
  unfold s4 sB
  rw [Pi.add_apply]
  push_cast
  ring

theorem normSq_site2 (c : SiteZ4) (α β : Fin 4) (x : SiteZ4) :
    normSq (unshiftZ4 (shiftZ4 (x + c) α) β) = normSq x + s2 c α β x := by
  rw [normSq_unshift, normSq_site1]
  unfold s2 s1 sB kr
  simp only [shiftZ4, Pi.add_apply]
  split_ifs <;> push_cast <;> ring

theorem small_sS (c : SiteZ4) : Small (sS c) := by
  have h0 := (small_coord 0).const_mul (c 0 : ℝ)
  have h1 := (small_coord 1).const_mul (c 1 : ℝ)
  have h2 := (small_coord 2).const_mul (c 2 : ℝ)
  have h3 := (small_coord 3).const_mul (c 3 : ℝ)
  have h := ((((h0.add h1).add h2).add h3).const_mul 2).add (small_const (normSq c))
  refine h.congr fun x => ?_
  unfold sS
  rw [Fin.sum_univ_four]

theorem small_sA (c : SiteZ4) (α : Fin 4) : Small (sA c α) :=
  ((((small_coord α).add (small_const (c α : ℝ))).const_mul 2).add (small_const 1)).congr
    fun _ => rfl

theorem small_sB (c : SiteZ4) (β : Fin 4) : Small (sB c β) :=
  (((((small_coord β).add (small_const (c β : ℝ))).const_mul 2).neg).add (small_const 1)).congr
    fun _ => rfl

theorem small_s1 (c : SiteZ4) (α : Fin 4) : Small (s1 c α) :=
  ((small_sS c).add (small_sA c α)).congr fun _ => rfl

theorem small_s4 (c : SiteZ4) (β : Fin 4) : Small (s4 c β) :=
  ((small_sS c).add (small_sB c β)).congr fun _ => rfl

theorem small_s2 (c : SiteZ4) (α β : Fin 4) : Small (s2 c α β) :=
  ((((small_sS c).add (small_sA c α)).add (small_sB c β)).sub
    (small_const (2 * kr α β))).congr fun _ => rfl

/-- The part of the second order of the expansion that is of the first degree in the site. -/
def sR (c : SiteZ4) (α β : Fin 4) (x : SiteZ4) : ℝ :=
  -(2 * sA c α x * sB c β x) - 8 * (x α : ℝ) * (x β : ℝ) +
    4 * kr α β * (sS c x + sA c α x + sB c β x - kr α β)

theorem small_sR (c : SiteZ4) (α β : Fin 4) : Small (sR c α β) := by
  have h1 := (small_coord α).const_mul (-(4 * (-(2 * (c β : ℝ)) + 1)))
  have h2 := (small_coord β).const_mul (4 * (2 * (c α : ℝ) + 1))
  have h3 := small_const (-(2 * (2 * (c α : ℝ) + 1) * (-(2 * (c β : ℝ)) + 1)))
  have h4 := ((((small_sS c).add (small_sA c α)).add (small_sB c β)).sub
    (small_const (kr α β))).const_mul (4 * kr α β)
  refine (((h1.add h2).add h3).add h4).congr fun x => ?_
  unfold sR sA sB
  ring

/-! ## The second derivative of the continuum kernel -/

/-- The fourth power of the distance times the second derivative `∂_α ∂_β` of the continuum
kernel `1 / (4 π² |x|²)`. -/
def hess (α β : Fin 4) (x : SiteZ4) : ℝ :=
  (8 * (x α : ℝ) * (x β : ℝ) - 2 * kr α β * normSq x) / (4 * π ^ 2 * normSq x)

theorem hess_eq (α β : Fin 4) {x : SiteZ4} (hQ : normSq x ≠ 0) :
    hess α β x = (4 * π ^ 2)⁻¹ * (8 * (x α : ℝ) * (x β : ℝ) / normSq x - 2 * kr α β) := by
  have h4 : (4 * π ^ 2 : ℝ) ≠ 0 := by positivity
  have h1 : 8 * (x α : ℝ) * (x β : ℝ) / normSq x * normSq x = 8 * (x α : ℝ) * (x β : ℝ) :=
    div_mul_cancel₀ _ hQ
  have h2 : (4 * π ^ 2 : ℝ)⁻¹ * (4 * π ^ 2) = 1 := inv_mul_cancel₀ h4
  unfold hess
  rw [div_eq_iff (mul_ne_zero h4 hQ)]
  calc 8 * (x α : ℝ) * (x β : ℝ) - 2 * kr α β * normSq x
      = (4 * π ^ 2)⁻¹ * (4 * π ^ 2) *
          (8 * (x α : ℝ) * (x β : ℝ) / normSq x * normSq x - 2 * kr α β * normSq x) := by
        rw [h1, h2, one_mul]
    _ = (4 * π ^ 2)⁻¹ * (8 * (x α : ℝ) * (x β : ℝ) / normSq x - 2 * kr α β) *
          (4 * π ^ 2 * normSq x) := by ring

theorem abs_kr_le (α β : Fin 4) : |kr α β| ≤ 1 := by
  unfold kr
  split_ifs
  · rw [abs_one]
  · rw [abs_zero]
    exact zero_le_one

theorem abs_hess_le (α β : Fin 4) (x : SiteZ4) : |hess α β x| ≤ 1 := by
  have hQ0 := normSq_nonneg x
  have hk := abs_kr_le α β
  have ha := sq_coord_le_normSq x α
  have hb := sq_coord_le_normSq x β
  have hpi : (9 : ℝ) < π ^ 2 := by nlinarith [Real.pi_gt_three]
  have h4pos : (0 : ℝ) ≤ 4 * π ^ 2 := by positivity
  have h1 : |(x α : ℝ) * (x β : ℝ)| ≤ normSq x := by
    rw [abs_le]
    constructor <;>
      nlinarith [sq_nonneg ((x α : ℝ) - (x β : ℝ)), sq_nonneg ((x α : ℝ) + (x β : ℝ))]
  have e1 : |8 * (x α : ℝ) * (x β : ℝ)| ≤ 8 * normSq x := by
    rw [mul_assoc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    linarith
  have e2 : |2 * kr α β * normSq x| ≤ 2 * normSq x := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hQ0]
    nlinarith [abs_nonneg (kr α β)]
  have hnum : |8 * (x α : ℝ) * (x β : ℝ) - 2 * kr α β * normSq x| ≤ 4 * π ^ 2 * normSq x := by
    have h3 := abs_add_le (8 * (x α : ℝ) * (x β : ℝ)) (-(2 * kr α β * normSq x))
    rw [abs_neg, ← sub_eq_add_neg] at h3
    nlinarith
  unfold hess
  rw [abs_div, abs_of_nonneg (mul_nonneg h4pos hQ0)]
  exact div_le_one_of_le₀ hnum (mul_nonneg h4pos hQ0)

theorem phi_eq (z : SiteZ4) : phi z = (4 * π ^ 2)⁻¹ * (normSq z)⁻¹ := by
  unfold phi
  rw [mul_inv]

/-- The second difference of the continuum kernel at the sites `x + c`, times `|x|⁴`, tends to
the second derivative at `x`. -/
theorem tendsto_dd_phi (α β : Fin 4) (c : SiteZ4) :
    Tendsto (fun x : SiteZ4 => normSq x ^ 2 * dd α β phi (x + c) - hess α β x) cofinite
      (𝓝 0) := by
  have t1 := tendsto_rem (small_s1 c α)
  have t2 := tendsto_rem (small_s2 c α β)
  have t3 := tendsto_rem (small_sS c)
  have t4 := tendsto_rem (small_s4 c β)
  have tR := (small_sR c α β).1
  have h := ((((t1.sub t2).sub t3).add t4).add tR).const_mul ((4 * π ^ 2)⁻¹)
  simp only [sub_zero, add_zero, mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_one_le_normSq] with x hx
  have hQ : normSq x ≠ 0 := (lt_of_lt_of_le one_pos hx).ne'
  rw [hess_eq α β hQ]
  unfold dd rem sR s1 s2 s4
  rw [phi_eq, phi_eq, phi_eq, phi_eq, normSq_site1, normSq_site2, normSq_site3, normSq_site4]
  unfold s1 s2 s4
  ring

/-! ## The limit -/

theorem tendsto_scaled_diff (α β : Fin 4) (c : SiteZ4) :
    Tendsto
      (fun x : SiteZ4 => normSq x ^ 2 * (dd α β green (x + c) - dd α β phi (x + c)))
      cofinite (𝓝 0) := by
  have hinj : Function.Injective fun x : SiteZ4 => x + c := add_left_injective c
  have h0 := (tendsto_scaled_error α β).comp hinj.tendsto_cofinite
  have h1 := h0.const_mul 256
  rw [mul_zero] at h1
  refine squeeze_zero_norm' ?_ h1
  have hN : ∀ᶠ x : SiteZ4 in cofinite, (infNormZ4 c : ℝ) ≤ (infNormZ4 (x + c) : ℝ) :=
    (tendsto_infNorm_cofinite.comp hinj.tendsto_cofinite).eventually (eventually_ge_atTop _)
  filter_upwards [hN] with x hx
  have htri : (infNormZ4 x : ℝ) ≤ (infNormZ4 (x + c) : ℝ) + (infNormZ4 c : ℝ) := by
    exact_mod_cast infNorm_le_add x c
  have h2 : (infNormZ4 x : ℝ) ≤ 2 * (infNormZ4 (x + c) : ℝ) := by linarith
  have h4 := normSq_le x
  have h5 : (infNormZ4 x : ℝ) ^ 2 ≤ (2 * (infNormZ4 (x + c) : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) h2 2
  have h3 : normSq x ≤ 16 * (infNormZ4 (x + c) : ℝ) ^ 2 := by nlinarith
  have h6 : normSq x ^ 2 ≤ 256 * (infNormZ4 (x + c) : ℝ) ^ 4 := by
    have h7 := pow_le_pow_left₀ (normSq_nonneg x) h3 2
    calc normSq x ^ 2 ≤ (16 * (infNormZ4 (x + c) : ℝ) ^ 2) ^ 2 := h7
      _ = 256 * (infNormZ4 (x + c) : ℝ) ^ 4 := by ring
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (normSq x))]
  calc normSq x ^ 2 * |dd α β green (x + c) - dd α β phi (x + c)|
      ≤ 256 * (infNormZ4 (x + c) : ℝ) ^ 4 * |dd α β green (x + c) - dd α β phi (x + c)| :=
        mul_le_mul_of_nonneg_right h6 (abs_nonneg _)
    _ = 256 * ((infNormZ4 (x + c) : ℝ) ^ 4 * |dd α β green (x + c) - dd α β phi (x + c)|) := by
        ring

/-- THE LIMIT of the second differences of the Green function of `ℤ⁴`: at the sites `x + c`,
times `|x|⁴`, they tend to the second derivatives of `1 / (4 π² |x|²)` times `|x|⁴`. -/
theorem tendsto_dd_green (α β : Fin 4) (c : SiteZ4) :
    Tendsto (fun x : SiteZ4 => normSq x ^ 2 * dd α β green (x + c) - hess α β x) cofinite
      (𝓝 0) := by
  have h := (tendsto_scaled_diff α β c).add (tendsto_dd_phi α β c)
  rw [add_zero] at h
  refine h.congr fun x => ?_
  ring

end

end Aperanton.LimitOfTheSecondDifferencesOfTheGreenFunctionOfZ4AtLargeDistance4D
