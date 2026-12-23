/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.EntriesOfTheLatticeProjectionAsSecondDifferencesOfTheGreenFunction4D

/-!
# The second differences of the Green function of `ℤ⁴` against the continuum kernel

Namespace `Aperanton.SecondDifferencesOfTheGreenFunctionOfZ4AgainstTheContinuumKernel4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed. PROBE AND FORGED CLAIM OWED
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).

## What it binds

The Green function `green` of `ℤ⁴` and the products `pk κ t x` of the kernels of the integer
line with their bounds (root 2327); the Gaussian kernels `gk κ t n` and the
comparison `abs_lk_sub_gk_le`, `abs_gk_le` (root 2318);
the second difference `dd α β` (root 2334).

## What it proves

* `dd_pf`, `dd_pk`, `dd_green`: the second difference `dd α β` of a product over the four
  coordinates of one function of the integers is the product with the kinds `kdd α β` (a
  second difference in the coordinate `α` if `α = β`, a forward difference in `α` and a backward
  difference in `β` otherwise); so `dd α β green x = ∫_0^∞ pk (kdd α β) t x dt`.
* `prod_gam`, `integral_gauss_Ioi`, `integral_gpr_kdd`: the product of the four Gaussians is
  `(16 π² t²)⁻¹ exp (-|x|² / (4 t))`, its integral over `t > θ` is
  `(1 - exp (-|x|² / (4 θ))) / (4 π² |x|²)`, and the integral over `t > θ` of the product of
  the Gaussian kernels of the kinds `kdd α β` is `dd α β phi x - dd α β (psi θ) x`, with
  `phi z = 1 / (4 π² |z|²)` the continuum kernel and `psi θ z = exp (-|z|² / (4 θ)) phi z`.
* `abs_pk_sub_gpr_le`: for `t ≥ 1` the product of the lattice kernels differs from the product of
  the Gaussian kernels by at most `4 (cK + cG)⁴ (√t)⁻¹ ^ (tord κ + 5)`.
* `abs_dd_green_sub_dd_phi_le`: THE COMPARISON. For a site `x` with `N = infNormZ4 x ≥ 4` and
  every `θ ≥ max 1 (N / 4)`,

      |dd α β green x - dd α β phi x|
        ≤ N / 4 · cE⁴ exp (-N / 2) + (16 cK⁴ + 2 / π²) N⁻² exp (-N² / (16 θ))
            + 4 (cK + cG)⁴ (√θ)⁻¹ ^ 5.

* `scaled_error_le`, `tendsto_errN`, `tendsto_scaled_error`: with `θ = N² / (48 log N)`,
  `N⁴ |dd α β green x - dd α β phi x| ≤ errN N`, where
  `errN N = cE⁴ / 4 · N⁵ exp (-N / 2) + (16 cK⁴ + 2 / π²) / N + 4 (cK + cG)⁴ (48 log N)³ / N`
  tends to `0`; so `N⁴ |dd α β green x - dd α β phi x|` tends to `0` along the cofinite filter
  of `ℤ⁴`: the second differences of the Green function are those of `1 / (4 π² |x|²)` up to
  a term below every multiple of the fourth power of the distance.

## The constants at the values the hypotheses force

`cK < 8931` and `cK + cG < 9595`: `4 (cK + cG)⁴ < 3.4 · 10¹⁶`. The second differences of `phi`
have the size `1 / (2 π² N⁴)`, about `0.05 N⁻⁴`, so `errN N` is below that size only for
`N` above `10²⁸`: the statement is a limit, and the constants are not sharp. The rate
`(log N)³ / N` comes from the cut at `θ = N² / (48 log N)`: below the cut the lattice kernel
is bounded by its Gaussian bound, above it by the Gaussian limit with the relative error
`(√t)⁻¹`.

## The controls

For `α = β` the kinds `kdd α α` hold one second difference, and for `α ≠ β` one forward and one
backward difference: `tord (kdd α β) = 2` in both cases (`tord_kdd`). The comparison is not
stated at the origin: `phi 0` is `0` in Lean (a division by zero), and `green 0` is not. The
bound of `psi θ` uses `|z|² ≥ N² / 4` at the four sites of the second difference, which needs
`N ≥ 2`.

## The field it works towards

The coarse two-point law of `CoverSpanningCutSetLayer2AHyp` (root 626; the premise `h2A` of the
end theorem of root 1594), through `pairKernel` (root 1788): its entries are second differences
of `green` (root 2334), and this text gives their limit
at large distance.
-/

namespace Aperanton.SecondDifferencesOfTheGreenFunctionOfZ4AgainstTheContinuumKernel4D

open MeasureTheory Set Filter
open Aperanton.HeatKernelOfTheIntegerLineItsDifferencesAndTheirGaussianBounds
open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.GreenFunctionOfTheLatticeZ4AsTheTimeIntegralOfItsHeatKernel4D
open Aperanton.EntriesOfTheLatticeProjectionAsSecondDifferencesOfTheGreenFunction4D
open scoped Real Topology

set_option autoImplicit false
noncomputable section

/-! ## The difference of a kind and products over the four coordinates -/

/-- The difference of a kind of a function on the integers. -/
def dk (f : ℤ → ℝ) : Kind → ℤ → ℝ
  | .zero, n => f n
  | .fwd, n => f (n + 1) - f n
  | .bwd, n => f n - f (n - 1)
  | .snd, n => f (n + 1) + f (n - 1) - 2 * f n

theorem lk_eq_dk (κ : Kind) (t : ℝ) (n : ℤ) : lk κ t n = dk (q t) κ n := by
  cases κ <;> rfl

theorem gk_eq_dk (κ : Kind) (t : ℝ) (n : ℤ) :
    gk κ t n = dk (fun m : ℤ => gam t (m : ℝ)) κ n := by
  cases κ <;> rfl

/-- The product over the four coordinates of a family of functions on the integers. -/
def prodZ (g : Fin 4 → ℤ → ℝ) (x : SiteZ4) : ℝ := ∏ μ : Fin 4, g μ (x μ)

theorem prodZ_split (g : Fin 4 → ℤ → ℝ) (x : SiteZ4) (μ : Fin 4) :
    prodZ g x = g μ (x μ) * ∏ ν ∈ Finset.univ.erase μ, g ν (x ν) :=
  (Finset.mul_prod_erase Finset.univ (fun ν => g ν (x ν)) (Finset.mem_univ μ)).symm

theorem prodZ_shift (g : Fin 4 → ℤ → ℝ) (x : SiteZ4) (μ : Fin 4) :
    prodZ g (shiftZ4 x μ) = g μ (x μ + 1) * ∏ ν ∈ Finset.univ.erase μ, g ν (x ν) := by
  have h1 : shiftZ4 x μ μ = x μ + 1 := by simp [shiftZ4]
  rw [prodZ_split g (shiftZ4 x μ) μ, h1]
  congr 1
  refine Finset.prod_congr rfl fun ν hν => ?_
  have hne : ν ≠ μ := Finset.ne_of_mem_erase hν
  have h2 : shiftZ4 x μ ν = x ν := by simp [shiftZ4, hne]
  rw [h2]

theorem prodZ_unshift (g : Fin 4 → ℤ → ℝ) (x : SiteZ4) (μ : Fin 4) :
    prodZ g (unshiftZ4 x μ) = g μ (x μ - 1) * ∏ ν ∈ Finset.univ.erase μ, g ν (x ν) := by
  have h1 : unshiftZ4 x μ μ = x μ - 1 := by simp [unshiftZ4]
  rw [prodZ_split g (unshiftZ4 x μ) μ, h1]
  congr 1
  refine Finset.prod_congr rfl fun ν hν => ?_
  have hne : ν ≠ μ := Finset.ne_of_mem_erase hν
  have h2 : unshiftZ4 x μ ν = x ν := by simp [unshiftZ4, hne]
  rw [h2]

theorem prodZ_update (g : Fin 4 → ℤ → ℝ) (μ : Fin 4) (h : ℤ → ℝ) (x : SiteZ4) :
    prodZ (Function.update g μ h) x = h (x μ) * ∏ ν ∈ Finset.univ.erase μ, g ν (x ν) := by
  rw [prodZ_split (Function.update g μ h) x μ, Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun ν hν => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hν)]

theorem prodZ_fwd (g : Fin 4 → ℤ → ℝ) (α : Fin 4) (x : SiteZ4) :
    prodZ g (shiftZ4 x α) - prodZ g x =
      prodZ (Function.update g α fun n => g α (n + 1) - g α n) x := by
  rw [prodZ_shift, prodZ_split g x α, prodZ_update]
  ring

theorem prodZ_bwd (g : Fin 4 → ℤ → ℝ) (β : Fin 4) (x : SiteZ4) :
    prodZ g x - prodZ g (unshiftZ4 x β) =
      prodZ (Function.update g β fun n => g β n - g β (n - 1)) x := by
  rw [prodZ_unshift, prodZ_split g x β, prodZ_update]
  ring

/-- The second difference of a product over the four coordinates. -/
theorem dd_prodZ (g : Fin 4 → ℤ → ℝ) (α β : Fin 4) (x : SiteZ4) :
    dd α β (prodZ g) x =
      prodZ (Function.update (Function.update g β fun n => g β n - g β (n - 1)) α fun n =>
        (Function.update g β fun m => g β m - g β (m - 1)) α (n + 1) -
          (Function.update g β fun m => g β m - g β (m - 1)) α n) x := by
  have h1 := prodZ_bwd g β (shiftZ4 x α)
  have h2 := prodZ_bwd g β x
  have h3 := prodZ_fwd (Function.update g β fun n => g β n - g β (n - 1)) α x
  unfold dd
  linarith

/-- The product of the differences of the kinds `κ` of one function on the integers. -/
def pf (f : ℤ → ℝ) (κ : Fin 4 → Kind) : SiteZ4 → ℝ := prodZ fun μ => dk f (κ μ)

/-- The kinds of the second difference `dd α β`. -/
def kdd (α β : Fin 4) : Fin 4 → Kind :=
  if α = β then Function.update kz α Kind.snd
  else Function.update (Function.update kz α Kind.fwd) β Kind.bwd

theorem dd_pf (f : ℤ → ℝ) (α β : Fin 4) (x : SiteZ4) :
    dd α β (pf f kz) x = pf f (kdd α β) x := by
  have e := dd_prodZ (fun μ => dk f (kz μ)) α β x
  unfold pf
  rw [e]
  unfold prodZ
  refine Finset.prod_congr rfl fun μ _ => ?_
  unfold kdd
  by_cases hαβ : α = β
  · subst hαβ
    rw [ite_eq_left rfl]
    by_cases hμ : μ = α
    · subst hμ
      simp only [Function.update_self, kz, dk, add_sub_cancel_right]
      ring
    · simp only [Function.update_of_ne hμ, kz, dk]
  · rw [ite_eq_right hαβ]
    by_cases hμ : μ = α
    · subst hμ
      have hne : μ ≠ β := hαβ
      simp only [Function.update_self, Function.update_of_ne hne, kz, dk]
    · by_cases hμ' : μ = β
      · subst hμ'
        simp only [Function.update_self, Function.update_of_ne hμ, kz, dk]
      · simp only [Function.update_of_ne hμ, Function.update_of_ne hμ', kz, dk]

theorem tord_update (κ : Fin 4 → Kind) (μ : Fin 4) (k : Kind) :
    tord (Function.update κ μ k) + (κ μ).ord = tord κ + k.ord := by
  have h1 : tord (Function.update κ μ k) =
      k.ord + ∑ ν ∈ Finset.univ.erase μ, (κ ν).ord := by
    unfold tord
    rw [← Finset.add_sum_erase Finset.univ (fun ν => (Function.update κ μ k ν).ord)
      (Finset.mem_univ μ), Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun ν hν => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hν)]
  have h2 : tord κ = (κ μ).ord + ∑ ν ∈ Finset.univ.erase μ, (κ ν).ord := by
    unfold tord
    rw [Finset.add_sum_erase Finset.univ (fun ν => (κ ν).ord) (Finset.mem_univ μ)]
  omega

theorem tord_kdd (α β : Fin 4) : tord (kdd α β) = 2 := by
  have hz : ∀ μ : Fin 4, (kz μ).ord = 0 := fun _ => rfl
  have e0 : Kind.snd.ord = 2 := rfl
  have e1 : Kind.fwd.ord = 1 := rfl
  have e2 : Kind.bwd.ord = 1 := rfl
  have ht := tord_kz
  unfold kdd
  by_cases hαβ : α = β
  · rw [ite_eq_left hαβ]
    have h := tord_update kz α Kind.snd
    rw [hz] at h
    omega
  · rw [ite_eq_right hαβ]
    have h1 := tord_update kz α Kind.fwd
    have h2 := tord_update (Function.update kz α Kind.fwd) β Kind.bwd
    rw [hz] at h1
    rw [Function.update_of_ne (Ne.symm hαβ), hz] at h2
    omega

theorem pk_eq_pf (κ : Fin 4 → Kind) (t : ℝ) (x : SiteZ4) : pk κ t x = pf (q t) κ x := by
  unfold pk pf prodZ
  exact Finset.prod_congr rfl fun μ _ => lk_eq_dk (κ μ) t (x μ)

theorem dd_pk (α β : Fin 4) (t : ℝ) (x : SiteZ4) :
    dd α β (pk kz t) x = pk (kdd α β) t x := by
  have h : pk kz t = pf (q t) kz := funext fun z => pk_eq_pf kz t z
  rw [h, dd_pf, pk_eq_pf]

/-- The second difference of the Green function is the time integral of the product of the
kernels of the kinds `kdd α β`. -/
theorem dd_green (α β : Fin 4) (x : SiteZ4) : dd α β green x = kern (kdd α β) x := by
  have hI := integrableOn_pk kz
  have h12 : IntegrableOn
      (fun t => pk kz t (shiftZ4 x α) - pk kz t (unshiftZ4 (shiftZ4 x α) β)) (Ioi 0) :=
    Integrable.sub (hI _) (hI _)
  have h123 : IntegrableOn
      (fun t => pk kz t (shiftZ4 x α) - pk kz t (unshiftZ4 (shiftZ4 x α) β) - pk kz t x)
      (Ioi 0) :=
    Integrable.sub h12 (hI _)
  have e : (fun t => pk (kdd α β) t x) = fun t =>
      pk kz t (shiftZ4 x α) - pk kz t (unshiftZ4 (shiftZ4 x α) β) - pk kz t x +
        pk kz t (unshiftZ4 x β) := by
    funext t
    rw [← dd_pk]
    rfl
  unfold kern
  rw [e, integral_add h123 (hI _), integral_sub h12 (hI _), integral_sub (hI _) (hI _)]
  rfl

/-! ## The norms of a site -/

/-- The squared Euclidean norm of a site. -/
def normSq (x : SiteZ4) : ℝ := ∑ μ : Fin 4, (x μ : ℝ) ^ 2

theorem normSq_nonneg (x : SiteZ4) : 0 ≤ normSq x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem natAbs_le_infNorm (x : SiteZ4) (μ : Fin 4) : (x μ).natAbs ≤ infNormZ4 x := by
  unfold infNormZ4
  exact Finset.le_sup (f := fun μ : Fin 4 => (x μ).natAbs) (Finset.mem_univ μ)

theorem abs_coord_le_infNorm (x : SiteZ4) (μ : Fin 4) : |(x μ : ℝ)| ≤ (infNormZ4 x : ℝ) := by
  have h : ((x μ).natAbs : ℝ) ≤ (infNormZ4 x : ℝ) := by exact_mod_cast natAbs_le_infNorm x μ
  rwa [Nat.cast_natAbs, Int.cast_abs] at h

theorem sq_infNorm_le_normSq (x : SiteZ4) : (infNormZ4 x : ℝ) ^ 2 ≤ normSq x := by
  obtain ⟨μ, hμ⟩ := exists_coord_eq_infNorm x
  rw [← abs_coord_eq_infNorm hμ, sq_abs]
  unfold normSq
  exact Finset.single_le_sum (f := fun ν : Fin 4 => (x ν : ℝ) ^ 2) (fun ν _ => sq_nonneg _)
    (Finset.mem_univ μ)

theorem normSq_le (x : SiteZ4) : normSq x ≤ 4 * (infNormZ4 x : ℝ) ^ 2 := by
  have h : ∀ μ ∈ (Finset.univ : Finset (Fin 4)), (x μ : ℝ) ^ 2 ≤ (infNormZ4 x : ℝ) ^ 2 :=
    fun μ _ => by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_coord_le_infNorm x μ) 2
  unfold normSq
  calc ∑ μ : Fin 4, (x μ : ℝ) ^ 2 ≤ ∑ _μ : Fin 4, (infNormZ4 x : ℝ) ^ 2 := Finset.sum_le_sum h
    _ = 4 * (infNormZ4 x : ℝ) ^ 2 := by simp

theorem infNorm_le_add_one {x z : SiteZ4} (h : ∀ μ, (x μ - z μ).natAbs ≤ 1) :
    infNormZ4 x ≤ infNormZ4 z + 1 := by
  obtain ⟨μ, hμ⟩ := exists_coord_eq_infNorm x
  have h1 := h μ
  have h2 := natAbs_le_infNorm z μ
  omega

theorem infNorm_le_shift (x : SiteZ4) (α : Fin 4) :
    infNormZ4 x ≤ infNormZ4 (shiftZ4 x α) + 1 :=
  infNorm_le_add_one fun μ => by
    simp only [shiftZ4]
    split_ifs <;> omega

theorem infNorm_le_unshift (x : SiteZ4) (β : Fin 4) :
    infNormZ4 x ≤ infNormZ4 (unshiftZ4 x β) + 1 :=
  infNorm_le_add_one fun μ => by
    simp only [unshiftZ4]
    split_ifs <;> omega

theorem infNorm_le_unshift_shift (x : SiteZ4) (α β : Fin 4) :
    infNormZ4 x ≤ infNormZ4 (unshiftZ4 (shiftZ4 x α) β) + 1 :=
  infNorm_le_add_one fun μ => by
    simp only [shiftZ4, unshiftZ4]
    split_ifs <;> omega

theorem tendsto_infNorm_cofinite :
    Tendsto (fun x : SiteZ4 => (infNormZ4 x : ℝ)) cofinite atTop := by
  rw [tendsto_atTop]
  intro b
  rw [Filter.eventually_cofinite]
  obtain ⟨K, hK⟩ := exists_nat_gt b
  refine (Finset.finite_toSet (boxZ4 K)).subset fun x hx => ?_
  rw [Finset.mem_coe, mem_boxZ4_iff]
  by_contra hlt
  apply hx
  have h : (K : ℝ) < (infNormZ4 x : ℝ) := by exact_mod_cast not_le.mp hlt
  linarith

/-! ## The Gaussian of `ℝ⁴` and its time integral -/

theorem prod_gam {t : ℝ} (ht : 0 < t) (x : SiteZ4) :
    ∏ μ : Fin 4, gam t (x μ) =
      (16 * π ^ 2 * t ^ 2)⁻¹ * Real.exp (-(normSq x / (4 * t))) := by
  have hs : Real.sqrt (π / t) ^ 4 = (π / t) ^ 2 := by
    have h : Real.sqrt (π / t) ^ 4 = (Real.sqrt (π / t) ^ 2) ^ 2 := by ring
    rw [h, Real.sq_sqrt (div_pos Real.pi_pos ht).le]
  have he : Real.exp (-(normSq x / (4 * t))) =
      Real.exp (-((x 0 : ℝ) ^ 2 / (4 * t))) * Real.exp (-((x 1 : ℝ) ^ 2 / (4 * t))) *
        Real.exp (-((x 2 : ℝ) ^ 2 / (4 * t))) * Real.exp (-((x 3 : ℝ) ^ 2 / (4 * t))) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    unfold normSq
    rw [Fin.sum_univ_four]
    ring
  have key : (2 * π)⁻¹ ^ 4 * (π / t) ^ 2 = (16 * π ^ 2 * t ^ 2)⁻¹ := by
    have h1 : π * π⁻¹ = 1 := mul_inv_cancel₀ Real.pi_ne_zero
    have h2 : t * t⁻¹ = 1 := mul_inv_cancel₀ ht.ne'
    refine eq_inv_of_mul_eq_one_left ?_
    calc (2 * π)⁻¹ ^ 4 * (π / t) ^ 2 * (16 * π ^ 2 * t ^ 2)
        = (π * π⁻¹) ^ 4 * (t * t⁻¹) ^ 2 := by ring
      _ = 1 := by rw [h1, h2, one_pow, one_pow, mul_one]
  rw [Fin.prod_univ_four, he]
  unfold gam
  rw [← key, ← hs]
  ring

theorem hasDerivAt_gaussPrim {c : ℝ} (hc : 0 < c) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => Real.exp (-(c / (4 * s))) / (4 * π ^ 2 * c))
      ((16 * π ^ 2 * t ^ 2)⁻¹ * Real.exp (-(c / (4 * t)))) t := by
  have h0 : HasDerivAt (fun s : ℝ => c / 4 * s⁻¹) (c / 4 * -(t ^ 2)⁻¹) t :=
    (hasDerivAt_inv ht.ne').const_mul (c / 4)
  have h1 : HasDerivAt (fun s : ℝ => -(c / 4 * s⁻¹)) (-(c / 4 * -(t ^ 2)⁻¹)) t := h0.neg
  have h2 := (h1.exp).div_const (4 * π ^ 2 * c)
  have e : (fun s : ℝ => Real.exp (-(c / (4 * s))) / (4 * π ^ 2 * c)) =
      fun s : ℝ => Real.exp (-(c / 4 * s⁻¹)) / (4 * π ^ 2 * c) := by
    funext s
    have e0 : c / (4 * s) = c / 4 * s⁻¹ := by ring
    rw [e0]
  rw [e]
  refine h2.congr_deriv ?_
  have e2 : c / 4 * t⁻¹ = c / (4 * t) := by ring
  have hcc : c * c⁻¹ = 1 := mul_inv_cancel₀ hc.ne'
  rw [e2]
  calc Real.exp (-(c / (4 * t))) * -(c / 4 * -(t ^ 2)⁻¹) / (4 * π ^ 2 * c)
      = (16 * π ^ 2 * t ^ 2)⁻¹ * Real.exp (-(c / (4 * t))) * (c * c⁻¹) := by ring
    _ = (16 * π ^ 2 * t ^ 2)⁻¹ * Real.exp (-(c / (4 * t))) := by rw [hcc, mul_one]

theorem integral_gauss_Ioi {c : ℝ} (hc : 0 < c) {θ : ℝ} (hθ : 0 < θ) :
    IntegrableOn (fun t : ℝ => (16 * π ^ 2 * t ^ 2)⁻¹ * Real.exp (-(c / (4 * t)))) (Ioi θ) ∧
      ∫ t in Ioi θ, (16 * π ^ 2 * t ^ 2)⁻¹ * Real.exp (-(c / (4 * t))) =
        (1 - Real.exp (-(c / (4 * θ)))) / (4 * π ^ 2 * c) := by
  have hd : ∀ t ∈ Ici θ,
      HasDerivAt (fun s : ℝ => Real.exp (-(c / (4 * s))) / (4 * π ^ 2 * c))
        ((16 * π ^ 2 * t ^ 2)⁻¹ * Real.exp (-(c / (4 * t)))) t :=
    fun t ht => hasDerivAt_gaussPrim hc (hθ.trans_le ht)
  have hl : Tendsto (fun s : ℝ => Real.exp (-(c / (4 * s))) / (4 * π ^ 2 * c)) atTop
      (𝓝 (1 / (4 * π ^ 2 * c))) := by
    have h0 : Tendsto (fun s : ℝ => -(c / 4 * s⁻¹)) atTop (𝓝 0) := by
      have h := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (c / 4)).neg
      rwa [mul_zero, neg_zero] at h
    have h1 := (Real.continuous_exp.tendsto 0).comp h0
    rw [Real.exp_zero] at h1
    have h2 := h1.div_const (4 * π ^ 2 * c)
    refine h2.congr fun s => ?_
    have e0 : c / (4 * s) = c / 4 * s⁻¹ := by ring
    rw [e0]
    rfl
  have hint : IntegrableOn
      (fun t : ℝ => (16 * π ^ 2 * t ^ 2)⁻¹ * Real.exp (-(c / (4 * t)))) (Ioi θ) :=
    integrableOn_Ioi_deriv_of_nonneg' hd (fun t _ => by positivity) hl
  refine ⟨hint, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd hint hl]
  ring

/-- The product of the Gaussian kernels of the kinds `κ`. -/
def gpr (κ : Fin 4 → Kind) (t : ℝ) : SiteZ4 → ℝ := pf (fun m : ℤ => gam t (m : ℝ)) κ

theorem gpr_eq (κ : Fin 4 → Kind) (t : ℝ) (x : SiteZ4) :
    gpr κ t x = ∏ μ : Fin 4, gk (κ μ) t (x μ) := by
  unfold gpr pf prodZ
  exact Finset.prod_congr rfl fun μ _ => (gk_eq_dk (κ μ) t (x μ)).symm

theorem gpr_kz {t : ℝ} (ht : 0 < t) (x : SiteZ4) :
    gpr kz t x = (16 * π ^ 2 * t ^ 2)⁻¹ * Real.exp (-(normSq x / (4 * t))) := by
  have e : gpr kz t x = ∏ μ : Fin 4, gam t (x μ) := by
    rw [gpr_eq]
    exact Finset.prod_congr rfl fun _ _ => rfl
  rw [e, prod_gam ht x]

theorem dd_gpr (α β : Fin 4) (t : ℝ) (x : SiteZ4) :
    dd α β (gpr kz t) x = gpr (kdd α β) t x :=
  dd_pf (fun m : ℤ => gam t (m : ℝ)) α β x

/-- The continuum kernel `1 / (4 π² |z|²)` at a site. -/
def phi (z : SiteZ4) : ℝ := (4 * π ^ 2 * normSq z)⁻¹

/-- The part of the continuum kernel that comes from the times up to `θ`. -/
def psi (θ : ℝ) (z : SiteZ4) : ℝ :=
  Real.exp (-(normSq z / (4 * θ))) / (4 * π ^ 2 * normSq z)

theorem integral_gpr_kz {θ : ℝ} (hθ : 0 < θ) {z : SiteZ4} (hz : 0 < normSq z) :
    IntegrableOn (fun t => gpr kz t z) (Ioi θ) ∧
      ∫ t in Ioi θ, gpr kz t z = phi z - psi θ z := by
  obtain ⟨h1, h2⟩ := integral_gauss_Ioi hz hθ
  have e : EqOn (fun t => gpr kz t z)
      (fun t : ℝ => (16 * π ^ 2 * t ^ 2)⁻¹ * Real.exp (-(normSq z / (4 * t)))) (Ioi θ) :=
    fun t ht => gpr_kz (hθ.trans ht) z
  refine ⟨h1.congr_fun e.symm measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi e, h2]
  unfold phi psi
  ring

theorem integral_gpr_kdd (α β : Fin 4) {θ : ℝ} (hθ : 0 < θ) {x : SiteZ4}
    (h1 : 0 < normSq (shiftZ4 x α)) (h2 : 0 < normSq (unshiftZ4 (shiftZ4 x α) β))
    (h3 : 0 < normSq x) (h4 : 0 < normSq (unshiftZ4 x β)) :
    IntegrableOn (fun t => gpr (kdd α β) t x) (Ioi θ) ∧
      ∫ t in Ioi θ, gpr (kdd α β) t x = dd α β phi x - dd α β (psi θ) x := by
  obtain ⟨i1, e1⟩ := integral_gpr_kz hθ h1
  obtain ⟨i2, e2⟩ := integral_gpr_kz hθ h2
  obtain ⟨i3, e3⟩ := integral_gpr_kz hθ h3
  obtain ⟨i4, e4⟩ := integral_gpr_kz hθ h4
  have e : (fun t => gpr (kdd α β) t x) = fun t =>
      gpr kz t (shiftZ4 x α) - gpr kz t (unshiftZ4 (shiftZ4 x α) β) - gpr kz t x +
        gpr kz t (unshiftZ4 x β) := by
    funext t
    rw [← dd_gpr]
    rfl
  have i12 : IntegrableOn
      (fun t => gpr kz t (shiftZ4 x α) - gpr kz t (unshiftZ4 (shiftZ4 x α) β)) (Ioi θ) :=
    Integrable.sub i1 i2
  have i123 : IntegrableOn
      (fun t => gpr kz t (shiftZ4 x α) - gpr kz t (unshiftZ4 (shiftZ4 x α) β) - gpr kz t x)
      (Ioi θ) :=
    Integrable.sub i12 i3
  refine ⟨?_, ?_⟩
  · rw [e]
    exact Integrable.add i123 i4
  · rw [e, integral_add i123 i4, integral_sub i12 i3, integral_sub i1 i2, e1, e2, e3, e4]
    unfold dd
    ring

/-! ## The product of the lattice kernels against the product of the Gaussian kernels -/

theorem abs_mul_four_le {p r s u P R S U : ℝ} (hp : |p| ≤ P) (hr : |r| ≤ R) (hs : |s| ≤ S)
    (hu : |u| ≤ U) (hP : 0 ≤ P) (hR : 0 ≤ R) (hS : 0 ≤ S) :
    |p * r * s * u| ≤ P * R * S * U := by
  rw [abs_mul, abs_mul, abs_mul]
  exact mul_le_mul (mul_le_mul (mul_le_mul hp hr (abs_nonneg _) hP) hs (abs_nonneg _)
    (mul_nonneg hP hR)) hu (abs_nonneg _) (mul_nonneg (mul_nonneg hP hR) hS)

theorem abs_add_four_le (A B C D : ℝ) : |A + B + C + D| ≤ |A| + |B| + |C| + |D| := by
  have h1 := abs_add_le (A + B + C) D
  have h2 := abs_add_le (A + B) C
  have h3 := abs_add_le A B
  linarith

theorem abs_prod_sub_prod_le {a b U : Fin 4 → ℝ} {ε : ℝ} (hε : 0 ≤ ε) (hU : ∀ μ, 0 ≤ U μ)
    (ha : ∀ μ, |a μ| ≤ U μ) (hb : ∀ μ, |b μ| ≤ U μ) (hab : ∀ μ, |a μ - b μ| ≤ U μ * ε) :
    |(∏ μ : Fin 4, a μ) - ∏ μ : Fin 4, b μ| ≤ 4 * ((∏ μ : Fin 4, U μ) * ε) := by
  rw [Fin.prod_univ_four, Fin.prod_univ_four, Fin.prod_univ_four]
  have e : a 0 * a 1 * a 2 * a 3 - b 0 * b 1 * b 2 * b 3 =
      (a 0 - b 0) * a 1 * a 2 * a 3 + b 0 * (a 1 - b 1) * a 2 * a 3 +
        b 0 * b 1 * (a 2 - b 2) * a 3 + b 0 * b 1 * b 2 * (a 3 - b 3) := by ring
  have t0 := abs_mul_four_le (hab 0) (ha 1) (ha 2) (ha 3) (mul_nonneg (hU 0) hε) (hU 1) (hU 2)
  have t1 := abs_mul_four_le (hb 0) (hab 1) (ha 2) (ha 3) (hU 0) (mul_nonneg (hU 1) hε) (hU 2)
  have t2 := abs_mul_four_le (hb 0) (hb 1) (hab 2) (ha 3) (hU 0) (hU 1) (mul_nonneg (hU 2) hε)
  have t3 := abs_mul_four_le (hb 0) (hb 1) (hb 2) (hab 3) (hU 0) (hU 1) (hU 2)
  rw [e]
  refine (abs_add_four_le _ _ _ _).trans ?_
  have e' : 4 * (U 0 * U 1 * U 2 * U 3 * ε) =
      U 0 * ε * U 1 * U 2 * U 3 + U 0 * (U 1 * ε) * U 2 * U 3 +
        U 0 * U 1 * (U 2 * ε) * U 3 + U 0 * U 1 * U 2 * (U 3 * ε) := by ring
  rw [e']
  linarith

/-- For `t ≥ 1` the product of the lattice kernels of the kinds `κ` differs from the product of
the Gaussian kernels by one more inverse root of the time. -/
theorem abs_pk_sub_gpr_le (κ : Fin 4 → Kind) (x : SiteZ4) {t : ℝ} (ht : 1 ≤ t) :
    |pk κ t x - gpr κ t x| ≤ 4 * ((cK + cG) ^ 4 * (Real.sqrt t)⁻¹ ^ (tord κ + 5)) := by
  have ht0 : 0 < t := by linarith
  obtain ⟨hr0, _⟩ := sqrt_inv_le_one ht
  have hKG : 0 ≤ cK + cG := add_nonneg cK_pos.le cG_nonneg
  have h := abs_prod_sub_prod_le (a := fun μ => lk (κ μ) t (x μ))
    (b := fun μ => gk (κ μ) t (x μ))
    (U := fun μ => (cK + cG) * (Real.sqrt t)⁻¹ ^ ((κ μ).ord + 1)) hr0
    (fun μ => mul_nonneg hKG (pow_nonneg hr0 _))
    (fun μ => (abs_lk_le_pow (κ μ) (x μ) ht0).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right cG_nonneg) (pow_nonneg hr0 _)))
    (fun μ => abs_gk_le (κ μ) (x μ) ht)
    (fun μ => by
      have h1 := abs_lk_sub_gk_le (κ μ) (x μ) ht
      have e : (cK + cG) * (Real.sqrt t)⁻¹ ^ ((κ μ).ord + 1) * (Real.sqrt t)⁻¹ =
          (cK + cG) * (Real.sqrt t)⁻¹ ^ ((κ μ).ord + 2) := by ring
      rw [e]
      exact h1.trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left cK_pos.le) (pow_nonneg hr0 _)))
  rw [prod_bound_eq] at h
  have e : pk κ t x - gpr κ t x =
      (∏ μ : Fin 4, lk (κ μ) t (x μ)) - ∏ μ : Fin 4, gk (κ μ) t (x μ) := by
    rw [gpr_eq]
    rfl
  rw [e]
  refine h.trans (le_of_eq ?_)
  ring

/-! ## Bounds of integrals -/

theorem abs_integral_Ioc_le {f M : ℝ → ℝ} {a b : ℝ} (hM : IntegrableOn M (Ioc a b))
    (h : ∀ t ∈ Ioc a b, |f t| ≤ M t) : |∫ t in Ioc a b, f t| ≤ ∫ t in Ioc a b, M t := by
  have h' := norm_integral_le_of_norm_le (μ := volume.restrict (Ioc a b)) hM
    ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht => by
      rw [Real.norm_eq_abs]
      exact h t ht))
  rwa [Real.norm_eq_abs] at h'

theorem abs_integral_Ioi_le {f M : ℝ → ℝ} {a : ℝ} (hM : IntegrableOn M (Ioi a))
    (h : ∀ t ∈ Ioi a, |f t| ≤ M t) : |∫ t in Ioi a, f t| ≤ ∫ t in Ioi a, M t := by
  have h' := norm_integral_le_of_norm_le (μ := volume.restrict (Ioi a)) hM
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => by
      rw [Real.norm_eq_abs]
      exact h t ht))
  rwa [Real.norm_eq_abs] at h'

theorem abs_integral_pk_Ioc_le_exp (κ : Fin 4 → Kind) (x : SiteZ4) (μ₀ : Fin 4) {a : ℝ}
    (ha : 0 ≤ a) (h4 : 4 * a ≤ |(x μ₀ : ℝ)|) :
    |∫ t in Ioc 0 a, pk κ t x| ≤ a * (cE ^ 4 * Real.exp (-(|(x μ₀ : ℝ)| / 2))) := by
  have hpt : ∀ t ∈ Ioc (0 : ℝ) a,
      |pk κ t x| ≤ cE ^ 4 * Real.exp (-(|(x μ₀ : ℝ)| / 2)) := by
    intro t ht
    exact abs_pk_le_exp κ ht.1.le x μ₀ (by linarith [ht.2])
  have h := abs_integral_Ioc_le (f := fun t => pk κ t x)
    (M := fun _ => cE ^ 4 * Real.exp (-(|(x μ₀ : ℝ)| / 2))) continuous_const.integrableOn_Ioc
    hpt
  have i1 : ∫ _t in Ioc (0 : ℝ) a, cE ^ 4 * Real.exp (-(|(x μ₀ : ℝ)| / 2)) =
      a * (cE ^ 4 * Real.exp (-(|(x μ₀ : ℝ)| / 2))) := by
    rw [← intervalIntegral.integral_of_le ha, intervalIntegral.integral_const, smul_eq_mul,
      sub_zero]
  rwa [i1] at h

theorem abs_integral_pk_Ioc_le_gauss (κ : Fin 4 → Kind) (hκ : tord κ = 2) (x : SiteZ4)
    (μ₀ : Fin 4) {a θ : ℝ} (ha : 0 < a) (h4 : |(x μ₀ : ℝ)| ≤ 4 * a) :
    |∫ t in Ioc a θ, pk κ t x| ≤
      cK ^ 4 * a⁻¹ * Real.exp (-((x μ₀ : ℝ) ^ 2 / (16 * θ))) * a⁻¹ := by
  have hI2 := integral_Ioi_inv_sq ha
  have hK4 : 0 ≤ cK ^ 4 := pow_nonneg cK_pos.le _
  have hai : 0 ≤ a⁻¹ := inv_nonneg.mpr ha.le
  obtain ⟨C, hC⟩ : ∃ C : ℝ,
      C = cK ^ 4 * a⁻¹ * Real.exp (-((x μ₀ : ℝ) ^ 2 / (16 * θ))) := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by
    rw [hC]
    exact mul_nonneg (mul_nonneg hK4 hai) (Real.exp_pos _).le
  have hpt : ∀ t ∈ Ioc a θ, |pk κ t x| ≤ C * (t ^ 2)⁻¹ := by
    intro t ht
    have ht0 : 0 < t := ha.trans ht.1
    have h := abs_pk_le_gauss κ ht0 x μ₀ (by linarith [ht.1])
    rw [hκ] at h
    have e6 : (Real.sqrt t)⁻¹ ^ (2 + 4) = (t ^ 2)⁻¹ * t⁻¹ := by
      rw [pow_add, sqrt_inv_sq ht0, sqrt_inv_pow_four ht0]
      ring
    rw [e6] at h
    have hti : 0 ≤ (t ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg t)
    have h1 : t⁻¹ ≤ a⁻¹ := inv_anti₀ ha ht.1.le
    have h2 : Real.exp (-((x μ₀ : ℝ) ^ 2 / (16 * t))) ≤
        Real.exp (-((x μ₀ : ℝ) ^ 2 / (16 * θ))) := by
      apply Real.exp_le_exp.mpr
      have h3 : (x μ₀ : ℝ) ^ 2 / (16 * θ) ≤ (x μ₀ : ℝ) ^ 2 / (16 * t) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith [ht.2])
      linarith
    calc |pk κ t x|
        ≤ cK ^ 4 * ((t ^ 2)⁻¹ * t⁻¹) * Real.exp (-((x μ₀ : ℝ) ^ 2 / (16 * t))) := h
      _ ≤ cK ^ 4 * ((t ^ 2)⁻¹ * a⁻¹) * Real.exp (-((x μ₀ : ℝ) ^ 2 / (16 * θ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hti) hK4) h2
            (Real.exp_pos _).le (mul_nonneg hK4 (mul_nonneg hti hai))
      _ = C * (t ^ 2)⁻¹ := by
          rw [hC]
          ring
  have hM : IntegrableOn (fun t : ℝ => C * (t ^ 2)⁻¹) (Ioi a) := Integrable.const_mul hI2.1 C
  have h := abs_integral_Ioc_le (f := fun t => pk κ t x) (M := fun t => C * (t ^ 2)⁻¹)
    (hM.mono_set Ioc_subset_Ioi_self) hpt
  have hst : Ioc a θ ≤ᵐ[volume] Ioi a := by
    rw [ae_le_set, Set.sdiff_eq_empty.mpr Ioc_subset_Ioi_self]
    exact measure_empty
  have hmono : ∫ t in Ioc a θ, C * (t ^ 2)⁻¹ ≤ ∫ t in Ioi a, C * (t ^ 2)⁻¹ :=
    setIntegral_mono_set hM
      (Eventually.of_forall fun t => mul_nonneg hC0 (inv_nonneg.mpr (sq_nonneg t))) hst
  have i2 : ∫ t in Ioi a, C * (t ^ 2)⁻¹ = C * a⁻¹ := by rw [integral_const_mul, hI2.2]
  rw [i2] at hmono
  rw [← hC]
  exact h.trans hmono

theorem abs_integral_pk_sub_gpr_le (κ : Fin 4 → Kind) (hκ : tord κ = 2) (x : SiteZ4) {θ : ℝ}
    (hθ : 1 ≤ θ) (hG : IntegrableOn (fun t => gpr κ t x) (Ioi θ)) :
    |(∫ t in Ioi θ, pk κ t x) - ∫ t in Ioi θ, gpr κ t x| ≤
      4 * (cK + cG) ^ 4 * (Real.sqrt θ)⁻¹ ^ 5 := by
  have hθ0 : 0 < θ := by linarith
  have hP : IntegrableOn (fun t => pk κ t x) (Ioi θ) :=
    (integrableOn_pk κ x).mono_set (Ioi_subset_Ioi hθ0.le)
  have hI2 := integral_Ioi_inv_sq hθ0
  have hKG : 0 ≤ (cK + cG) ^ 4 := pow_nonneg (add_nonneg cK_pos.le cG_nonneg) _
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 4 * (cK + cG) ^ 4 * (Real.sqrt θ)⁻¹ ^ 3 := ⟨_, rfl⟩
  have hpt : ∀ t ∈ Ioi θ, |pk κ t x - gpr κ t x| ≤ C * (t ^ 2)⁻¹ := by
    intro t ht
    have ht1 : 1 ≤ t := hθ.trans (le_of_lt ht)
    have ht0 : 0 < t := by linarith
    have h := abs_pk_sub_gpr_le κ x ht1
    rw [hκ] at h
    have e7 : (Real.sqrt t)⁻¹ ^ (2 + 5) = (Real.sqrt t)⁻¹ ^ 3 * (t ^ 2)⁻¹ := by
      rw [← sqrt_inv_pow_four ht0]
      ring
    rw [e7] at h
    have hti : 0 ≤ (t ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg t)
    have hs : (Real.sqrt t)⁻¹ ≤ (Real.sqrt θ)⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.mpr hθ0) (Real.sqrt_le_sqrt (le_of_lt ht))
    have hs3 : (Real.sqrt t)⁻¹ ^ 3 ≤ (Real.sqrt θ)⁻¹ ^ 3 :=
      pow_le_pow_left₀ (inv_nonneg.mpr (Real.sqrt_nonneg t)) hs 3
    have h5 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs3 hti) hKG
    calc |pk κ t x - gpr κ t x|
        ≤ 4 * ((cK + cG) ^ 4 * ((Real.sqrt t)⁻¹ ^ 3 * (t ^ 2)⁻¹)) := h
      _ ≤ 4 * ((cK + cG) ^ 4 * ((Real.sqrt θ)⁻¹ ^ 3 * (t ^ 2)⁻¹)) := by linarith
      _ = C * (t ^ 2)⁻¹ := by
          rw [hC]
          ring
  have hM : IntegrableOn (fun t : ℝ => C * (t ^ 2)⁻¹) (Ioi θ) := Integrable.const_mul hI2.1 C
  have h := abs_integral_Ioi_le (f := fun t => pk κ t x - gpr κ t x) hM hpt
  rw [integral_sub hP hG] at h
  have i2 : ∫ t in Ioi θ, C * (t ^ 2)⁻¹ = C * θ⁻¹ := by rw [integral_const_mul, hI2.2]
  rw [i2, hC, ← sqrt_inv_sq hθ0] at h
  refine h.trans (le_of_eq ?_)
  ring

/-! ## The part of the continuum kernel from the small times -/

theorem psi_le {θ : ℝ} (hθ : 0 < θ) {z : SiteZ4} {m : ℝ} (hm : 0 < m) (hz : m ≤ normSq z) :
    0 ≤ psi θ z ∧ psi θ z ≤ Real.exp (-(m / (4 * θ))) / (4 * π ^ 2 * m) := by
  have hQ : 0 < normSq z := hm.trans_le hz
  have h4 : (0 : ℝ) < 4 * π ^ 2 := by positivity
  unfold psi
  refine ⟨div_nonneg (Real.exp_pos _).le (mul_pos h4 hQ).le, ?_⟩
  have h1 : Real.exp (-(normSq z / (4 * θ))) ≤ Real.exp (-(m / (4 * θ))) := by
    apply Real.exp_le_exp.mpr
    have h3 : m / (4 * θ) ≤ normSq z / (4 * θ) :=
      div_le_div_of_nonneg_right hz (by positivity)
    linarith
  exact div_le_div₀ (Real.exp_pos _).le h1 (mul_pos h4 hm) (mul_le_mul_of_nonneg_left hz h4.le)

theorem abs_dd_le_of_mem {φ : SiteZ4 → ℝ} {α β : Fin 4} {x : SiteZ4} {b : ℝ}
    (h1 : 0 ≤ φ (shiftZ4 x α) ∧ φ (shiftZ4 x α) ≤ b)
    (h2 : 0 ≤ φ (unshiftZ4 (shiftZ4 x α) β) ∧ φ (unshiftZ4 (shiftZ4 x α) β) ≤ b)
    (h3 : 0 ≤ φ x ∧ φ x ≤ b) (h4 : 0 ≤ φ (unshiftZ4 x β) ∧ φ (unshiftZ4 x β) ≤ b) :
    |dd α β φ x| ≤ 2 * b := by
  unfold dd
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

theorem abs_three_sub_le (A B C D : ℝ) : |A + B + C - D| ≤ |A| + |B| + |C| + |D| := by
  have h1 := abs_add_le (A + B + C) (-D)
  have h2 := abs_add_le (A + B) C
  have h3 := abs_add_le A B
  rw [abs_neg, ← sub_eq_add_neg] at h1
  linarith

/-! ## The comparison -/

/-- THE COMPARISON of the second difference of the Green function with the second difference of
the continuum kernel, with a free cut `θ` of the times. -/
theorem abs_dd_green_sub_dd_phi_le (α β : Fin 4) (x : SiteZ4) {θ : ℝ} (hx : 4 ≤ infNormZ4 x)
    (hθ1 : 1 ≤ θ) (hθN : (infNormZ4 x : ℝ) / 4 ≤ θ) :
    |dd α β green x - dd α β phi x| ≤
      (infNormZ4 x : ℝ) / 4 * (cE ^ 4 * Real.exp (-((infNormZ4 x : ℝ) / 2))) +
        (16 * cK ^ 4 + 2 / π ^ 2) * ((infNormZ4 x : ℝ) ^ 2)⁻¹ *
          Real.exp (-((infNormZ4 x : ℝ) ^ 2 / (16 * θ))) +
        4 * (cK + cG) ^ 4 * (Real.sqrt θ)⁻¹ ^ 5 := by
  obtain ⟨N, hNdef⟩ : ∃ N : ℝ, N = (infNormZ4 x : ℝ) := ⟨_, rfl⟩
  rw [← hNdef] at hθN ⊢
  have hN4 : (4 : ℝ) ≤ N := by
    rw [hNdef]
    exact_mod_cast hx
  have hN0 : 0 < N := by linarith
  have hθ0 : 0 < θ := by linarith
  obtain ⟨μ₀, hμ₀⟩ := exists_coord_eq_infNorm x
  have eμ : |(x μ₀ : ℝ)| = N := by
    rw [hNdef]
    exact abs_coord_eq_infNorm hμ₀
  have eμ2 : (x μ₀ : ℝ) ^ 2 = N ^ 2 := by rw [← eμ, sq_abs]
  have hκ := tord_kdd α β
  have hm : (0 : ℝ) < N ^ 2 / 4 := by positivity
  have hpt : ∀ z : SiteZ4, infNormZ4 x ≤ infNormZ4 z + 1 → N ^ 2 / 4 ≤ normSq z := by
    intro z hz
    have h1 := sq_infNorm_le_normSq z
    have h2 : N ≤ (infNormZ4 z : ℝ) + 1 := by
      rw [hNdef]
      exact_mod_cast hz
    have h4 : N / 2 ≤ (infNormZ4 z : ℝ) := by linarith
    have h5 : (N / 2) ^ 2 ≤ (infNormZ4 z : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h4 2
    have e : (N / 2) ^ 2 = N ^ 2 / 4 := by ring
    rw [e] at h5
    exact h5.trans h1
  have q1 := hpt _ (infNorm_le_shift x α)
  have q2 := hpt _ (infNorm_le_unshift_shift x α β)
  have q3 := hpt x (Nat.le_succ _)
  have q4 := hpt _ (infNorm_le_unshift x β)
  obtain ⟨iG, eG⟩ := integral_gpr_kdd α β hθ0 (hm.trans_le q1) (hm.trans_le q2)
    (hm.trans_le q3) (hm.trans_le q4)
  have ha : (0 : ℝ) < N / 4 := by positivity
  have hf := integrableOn_pk (kdd α β) x
  have hU1 : Ioc 0 θ ∪ Ioi θ = Ioi 0 := Ioc_union_Ioi_eq_Ioi hθ0.le
  have hU2 : Ioc 0 (N / 4) ∪ Ioc (N / 4) θ = Ioc 0 θ := Ioc_union_Ioc_eq_Ioc ha.le hθN
  have hd1 : Disjoint (Ioc 0 θ) (Ioi θ) := by
    rw [Set.disjoint_left]
    intro t ht1 ht2
    exact absurd ht1.2 (not_le.mpr ht2)
  have hd2 : Disjoint (Ioc 0 (N / 4)) (Ioc (N / 4) θ) := by
    rw [Set.disjoint_left]
    intro t ht1 ht2
    exact absurd ht1.2 (not_le.mpr ht2.1)
  have hfa : IntegrableOn (fun t => pk (kdd α β) t x) (Ioc 0 θ) :=
    hf.mono_set Ioc_subset_Ioi_self
  have hfb : IntegrableOn (fun t => pk (kdd α β) t x) (Ioi θ) :=
    hf.mono_set (Ioi_subset_Ioi hθ0.le)
  have hf1 : IntegrableOn (fun t => pk (kdd α β) t x) (Ioc 0 (N / 4)) :=
    hfa.mono_set (Ioc_subset_Ioc_right hθN)
  have hf2 : IntegrableOn (fun t => pk (kdd α β) t x) (Ioc (N / 4) θ) :=
    hfa.mono_set (Ioc_subset_Ioc_left ha.le)
  have split : ∫ t in Ioi 0, pk (kdd α β) t x =
      (∫ t in Ioc 0 (N / 4), pk (kdd α β) t x) + (∫ t in Ioc (N / 4) θ, pk (kdd α β) t x) +
        ∫ t in Ioi θ, pk (kdd α β) t x := by
    rw [← hU1, setIntegral_union hd1 measurableSet_Ioi hfa hfb, ← hU2,
      setIntegral_union hd2 measurableSet_Ioc hf1 hf2]
  have b1 := abs_integral_pk_Ioc_le_exp (kdd α β) x μ₀ ha.le (by
    rw [eμ]
    linarith)
  have b2 := abs_integral_pk_Ioc_le_gauss (θ := θ) (kdd α β) hκ x μ₀ ha (by
    rw [eμ]
    linarith)
  have b3 := abs_integral_pk_sub_gpr_le (kdd α β) hκ x hθ1 iG
  rw [eμ] at b1
  rw [eμ2] at b2
  have p : ∀ z : SiteZ4, N ^ 2 / 4 ≤ normSq z →
      0 ≤ psi θ z ∧ psi θ z ≤ Real.exp (-(N ^ 2 / (16 * θ))) / (π ^ 2 * N ^ 2) := by
    intro z hz
    have h := psi_le hθ0 hm hz
    have e1 : N ^ 2 / 4 / (4 * θ) = N ^ 2 / (16 * θ) := by ring
    have e2 : 4 * π ^ 2 * (N ^ 2 / 4) = π ^ 2 * N ^ 2 := by ring
    rwa [e1, e2] at h
  have b4 := abs_dd_le_of_mem (α := α) (β := β) (x := x) (p _ q1) (p _ q2) (p _ q3) (p _ q4)
  have key : dd α β green x - dd α β phi x =
      (∫ t in Ioc 0 (N / 4), pk (kdd α β) t x) + (∫ t in Ioc (N / 4) θ, pk (kdd α β) t x) +
        ((∫ t in Ioi θ, pk (kdd α β) t x) - ∫ t in Ioi θ, gpr (kdd α β) t x) -
        dd α β (psi θ) x := by
    rw [dd_green]
    unfold kern
    rw [split, eG]
    ring
  have t2 : cK ^ 4 * (N / 4)⁻¹ * Real.exp (-(N ^ 2 / (16 * θ))) * (N / 4)⁻¹ =
      16 * cK ^ 4 * (N ^ 2)⁻¹ * Real.exp (-(N ^ 2 / (16 * θ))) := by ring
  have t4 : 2 * (Real.exp (-(N ^ 2 / (16 * θ))) / (π ^ 2 * N ^ 2)) =
      2 / π ^ 2 * (N ^ 2)⁻¹ * Real.exp (-(N ^ 2 / (16 * θ))) := by ring
  rw [t2] at b2
  rw [t4] at b4
  have e : (16 * cK ^ 4 + 2 / π ^ 2) * (N ^ 2)⁻¹ * Real.exp (-(N ^ 2 / (16 * θ))) =
      16 * cK ^ 4 * (N ^ 2)⁻¹ * Real.exp (-(N ^ 2 / (16 * θ))) +
        2 / π ^ 2 * (N ^ 2)⁻¹ * Real.exp (-(N ^ 2 / (16 * θ))) := by ring
  rw [key, e]
  refine (abs_three_sub_le _ _ _ _).trans ?_
  linarith

/-! ## The cut at `N² / (48 log N)` and the limit -/

/-- The bound of the comparison, times the fourth power of the norm, at the norm `N`. -/
def errN (N : ℝ) : ℝ :=
  cE ^ 4 / 4 * (N ^ 5 * Real.exp (-(N / 2))) + (16 * cK ^ 4 + 2 / π ^ 2) * N⁻¹ +
    4 * (cK + cG) ^ 4 * ((48 * Real.log N) ^ 3 / N)

theorem tendsto_errN : Tendsto errN atTop (𝓝 0) := by
  have h1 : Tendsto (fun N : ℝ => N ^ 5 * Real.exp (-(N / 2))) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 5).comp
      (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))
    have h' := h.const_mul ((2 : ℝ) ^ 5)
    rw [mul_zero] at h'
    refine h'.congr fun N => ?_
    simp only [Function.comp_apply, id_eq]
    ring
  have h2 : Tendsto (fun N : ℝ => N⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have h3 : Tendsto (fun N : ℝ => (48 * Real.log N) ^ 3 / N) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 3 one_ne_zero).const_mul ((48 : ℝ) ^ 3)
    rw [mul_zero] at h
    refine h.congr fun N => ?_
    ring
  have h := ((h1.const_mul (cE ^ 4 / 4)).add (h2.const_mul (16 * cK ^ 4 + 2 / π ^ 2))).add
    (h3.const_mul (4 * (cK + cG) ^ 4))
  simp only [mul_zero, add_zero] at h
  exact h

/-- THE COMPARISON at the cut `θ = N² / (48 log N)`. -/
theorem scaled_error_le (α β : Fin 4) (x : SiteZ4) (hx : 4 ≤ infNormZ4 x)
    (hL : 48 * Real.log (infNormZ4 x : ℝ) ≤ (infNormZ4 x : ℝ)) :
    (infNormZ4 x : ℝ) ^ 4 * |dd α β green x - dd α β phi x| ≤ errN (infNormZ4 x : ℝ) := by
  obtain ⟨N, hNdef⟩ : ∃ N : ℝ, N = (infNormZ4 x : ℝ) := ⟨_, rfl⟩
  have hN4 : (4 : ℝ) ≤ N := by
    rw [hNdef]
    exact_mod_cast hx
  have hN0 : 0 < N := by linarith
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = 48 * Real.log N := ⟨_, rfl⟩
  have hlog : (1 / 2 : ℝ) ≤ Real.log N := by
    have h2 : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) (by linarith)
    have h3 := Real.log_two_gt_d9
    linarith
  have hL1 : 1 ≤ L := by
    rw [hLdef]
    linarith
  have hLN : L ≤ N := by
    rw [hLdef, hNdef]
    exact hL
  have hL0 : 0 < L := by linarith
  obtain ⟨θ, hθdef⟩ : ∃ θ : ℝ, θ = N ^ 2 / L := ⟨_, rfl⟩
  have hθL : θ * L = N ^ 2 := by
    rw [hθdef]
    exact div_mul_cancel₀ _ hL0.ne'
  have hθN' : N ≤ θ := by
    rw [hθdef, le_div_iff₀ hL0, pow_two]
    exact mul_le_mul_of_nonneg_left hLN hN0.le
  have hθ1 : 1 ≤ θ := by linarith
  have hθ0 : 0 < θ := by linarith
  have hθN : (infNormZ4 x : ℝ) / 4 ≤ θ := by
    rw [← hNdef]
    linarith
  have h := abs_dd_green_sub_dd_phi_le α β x hx hθ1 hθN
  rw [← hNdef] at h ⊢
  have e1 : N ^ 2 / (16 * θ) = ((3 : ℕ) : ℝ) * Real.log N := by
    rw [div_eq_iff (by positivity)]
    push_cast
    rw [hLdef] at hθL
    linarith
  have e2 : Real.exp (-(N ^ 2 / (16 * θ))) = (N ^ 3)⁻¹ := by
    rw [e1, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hN0]
  have hNL : N / L ≤ Real.sqrt θ := by
    rw [Real.le_sqrt' (by positivity), div_pow, div_le_iff₀ (by positivity)]
    have e : θ * L ^ 2 = N ^ 2 * L := by
      rw [← hθL]
      ring
    rw [e]
    exact le_mul_of_one_le_right (sq_nonneg N) hL1
  have hsq : (Real.sqrt θ)⁻¹ ≤ L / N := by
    have h2 := inv_anti₀ (by positivity : (0 : ℝ) < N / L) hNL
    rwa [inv_div] at h2
  have hs5 : (Real.sqrt θ)⁻¹ ^ 5 ≤ L ^ 3 / N ^ 5 := by
    have h4 : (Real.sqrt θ)⁻¹ ^ 4 = L ^ 2 / (N ^ 2) ^ 2 := by
      rw [sqrt_inv_pow_four hθ0, hθdef, div_pow, inv_div]
    calc (Real.sqrt θ)⁻¹ ^ 5 = (Real.sqrt θ)⁻¹ ^ 4 * (Real.sqrt θ)⁻¹ := by ring
      _ ≤ L ^ 2 / (N ^ 2) ^ 2 * (L / N) := by
          rw [h4]
          exact mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = L ^ 3 / N ^ 5 := by ring
  have hK : 0 ≤ 4 * (cK + cG) ^ 4 :=
    mul_nonneg (by norm_num) (pow_nonneg (add_nonneg cK_pos.le cG_nonneg) _)
  have h3 : 4 * (cK + cG) ^ 4 * (Real.sqrt θ)⁻¹ ^ 5 ≤ 4 * (cK + cG) ^ 4 * (L ^ 3 / N ^ 5) :=
    mul_le_mul_of_nonneg_left hs5 hK
  rw [e2] at h
  have h' : |dd α β green x - dd α β phi x| ≤
      N / 4 * (cE ^ 4 * Real.exp (-(N / 2))) + (16 * cK ^ 4 + 2 / π ^ 2) * (N ^ 2)⁻¹ * (N ^ 3)⁻¹ +
        4 * (cK + cG) ^ 4 * (L ^ 3 / N ^ 5) := by linarith
  have hNN : N * N⁻¹ = 1 := mul_inv_cancel₀ hN0.ne'
  refine (mul_le_mul_of_nonneg_left h' (pow_nonneg hN0.le 4)).trans (le_of_eq ?_)
  unfold errN
  rw [← hLdef]
  calc N ^ 4 * (N / 4 * (cE ^ 4 * Real.exp (-(N / 2))) +
        (16 * cK ^ 4 + 2 / π ^ 2) * (N ^ 2)⁻¹ * (N ^ 3)⁻¹ + 4 * (cK + cG) ^ 4 * (L ^ 3 / N ^ 5))
      = cE ^ 4 / 4 * (N ^ 5 * Real.exp (-(N / 2))) +
          (16 * cK ^ 4 + 2 / π ^ 2) * ((N * N⁻¹) ^ 4 * N⁻¹) +
          4 * (cK + cG) ^ 4 * ((N * N⁻¹) ^ 4 * (L ^ 3 / N)) := by ring
    _ = cE ^ 4 / 4 * (N ^ 5 * Real.exp (-(N / 2))) + (16 * cK ^ 4 + 2 / π ^ 2) * N⁻¹ +
          4 * (cK + cG) ^ 4 * (L ^ 3 / N) := by rw [hNN, one_pow, one_mul, one_mul]

/-- THE LIMIT: the second difference of the Green function is the second difference of the
continuum kernel up to a term below every multiple of the fourth power of the distance. -/
theorem tendsto_scaled_error (α β : Fin 4) :
    Tendsto (fun x : SiteZ4 => (infNormZ4 x : ℝ) ^ 4 * |dd α β green x - dd α β phi x|)
      cofinite (𝓝 0) := by
  have hE := tendsto_errN.comp tendsto_infNorm_cofinite
  have hlog : ∀ᶠ N : ℝ in atTop, 48 * Real.log N ≤ N := by
    have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h' := h.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 48))
    filter_upwards [h', eventually_gt_atTop (0 : ℝ)] with N hN hN0
    rw [pow_one, one_mul, add_zero, div_lt_iff₀ hN0] at hN
    linarith
  have hev : ∀ᶠ x : SiteZ4 in cofinite,
      4 ≤ infNormZ4 x ∧ 48 * Real.log (infNormZ4 x : ℝ) ≤ (infNormZ4 x : ℝ) := by
    have h4 := tendsto_infNorm_cofinite.eventually (eventually_ge_atTop (4 : ℝ))
    have hl := tendsto_infNorm_cofinite.eventually hlog
    filter_upwards [h4, hl] with x h4x hlx
    exact ⟨by exact_mod_cast h4x, hlx⟩
  refine squeeze_zero' (Eventually.of_forall fun x => by positivity) ?_ hE
  filter_upwards [hev] with x hx
  exact scaled_error_le α β x hx.1 hx.2

end

end Aperanton.SecondDifferencesOfTheGreenFunctionOfZ4AgainstTheContinuumKernel4D
