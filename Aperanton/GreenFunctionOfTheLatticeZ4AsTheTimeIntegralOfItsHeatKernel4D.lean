/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.HeatKernelOfTheIntegerLineItsDifferencesAndTheirGaussianBounds
import Aperanton.WeitzenbockLatticeGreenTent4D

/-!
# The Green function of the lattice `ℤ⁴` as the time integral of its heat kernel

Namespace `Aperanton.GreenFunctionOfTheLatticeZ4AsTheTimeIntegralOfItsHeatKernel4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed. PROBE AND FORGED CLAIM OWED
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).

## What it binds

The lattice Laplacian `lapZ4` of `ℤ⁴` with the shifts `shiftZ4`, `unshiftZ4`, the box `boxZ4` and
the norm `infNormZ4` (root 705, `WeitzenbockLatticeGreenTent4D`), and the four kernels
`lk κ t n` of the integer line with their bounds (the root of the heat kernel of the integer
line). Root 705 states its representation of a function by an annulus
(`discrete_green_tent_annulus_representation`) for a function `G_z4` with
`-(lapZ4 G_z4 x) = if x = 0 then 1 else 0`; no function with that property was in the library.

## What it proves

* `pk κ t x`: the product over the four coordinates of the kernels of the kinds `κ`;
  `abs_pk_le_const`, `abs_pk_le_pow`, `abs_pk_le_exp`, `abs_pk_le_gauss`: its bounds, the last
  two with the decay in one coordinate; `hasDerivAt_pk`: THE HEAT EQUATION of `ℤ⁴`,
  `d/dt pk κ t x = lapZ4 (pk κ t) x`.
* `kern κ x = ∫_0^∞ pk κ t x dt` and `lapZ4_kern`: `lapZ4 (kern κ) x = -(pk κ 0 x)`.
* `green`, `neg_lapZ4_green`: THE GREEN FUNCTION. `green x = ∫_0^∞ ∏_μ q t (x μ) dt` satisfies
  `-(lapZ4 green x) = if x = 0 then 1 else 0`: the hypothesis `hGreen` of root 705 holds for it.
* `abs_green_le`, `abs_green_le_infNorm`, `tendsto_green_cofinite`: THE DECAY.
  `|green x| ≤ cGr / |x μ|` for every coordinate with `|x μ| ≥ 1`, so
  `|green x| ≤ cGr / infNormZ4 x`, and `green` tends to `0` along the cofinite filter of `ℤ⁴`.
* `abs_integral_Ioi_le_of_split`, `integral_Ioi_inv_sq`: the bound of an integral over the
  half line by two majorants, and `∫_a^∞ t⁻² dt = a⁻¹`.

## The constant at the values the hypotheses force

`cGr = 2 cE⁴ + 4 cK⁴` with `cE < 155` and `cK < 8931`: `cGr < 2.6 · 10¹⁶`. The true size is
`green x ≈ 1 / (4 π² |x|²)`, with the second power of the distance: the bound proved here has
the first power, and is what the uniqueness of a solution that tends to `0` asks. The second
power with its constant belongs to the continuum limit of the kernels.

## The field it works towards

The coarse two-point law of `CoverSpanningCutSetLayer2AHyp` (root 626; the premise `h2A` of the
end theorem of root 1594), through the pair kernel of two cube fields (`pairKernel`, root 1788):
its entries are entries of the lattice projection onto closed two-forms (root 1747), and those
are second differences of `green`; this text supplies `green` with its equation and its decay.
-/

namespace Aperanton.GreenFunctionOfTheLatticeZ4AsTheTimeIntegralOfItsHeatKernel4D

open MeasureTheory Set Filter
open Aperanton.HeatKernelOfTheIntegerLineItsDifferencesAndTheirGaussianBounds
open Aperanton.WeitzenbockLatticeGreenTent4D
open scoped Real Topology

set_option autoImplicit false
noncomputable section

/-! ## Products of the kernels over the four coordinates -/

/-- The product over the four coordinates of the kernels of the kinds `κ`. -/
def pk (κ : Fin 4 → Kind) (t : ℝ) (x : SiteZ4) : ℝ := ∏ μ : Fin 4, lk (κ μ) t (x μ)

/-- The total order of the kinds. -/
def tord (κ : Fin 4 → Kind) : ℕ := ∑ μ : Fin 4, (κ μ).ord

/-- The kinds of the heat kernel itself. -/
def kz : Fin 4 → Kind := fun _ => Kind.zero

theorem tord_kz : tord kz = 0 := by
  simp [tord, kz, Kind.ord]

theorem abs_prod_le {a B : Fin 4 → ℝ} (h : ∀ μ, |a μ| ≤ B μ) :
    |∏ μ : Fin 4, a μ| ≤ ∏ μ : Fin 4, B μ := by
  rw [Finset.abs_prod]
  exact Finset.prod_le_prod₀ (fun μ _ => abs_nonneg _) (fun μ _ => h μ)

theorem abs_prod_le_mul {a B : Fin 4 → ℝ} {E : ℝ} (μ₀ : Fin 4) (hE : 0 ≤ E)
    (hB : ∀ μ, 0 ≤ B μ) (h : ∀ μ, |a μ| ≤ B μ) (h₀ : |a μ₀| ≤ B μ₀ * E) :
    |∏ μ : Fin 4, a μ| ≤ (∏ μ : Fin 4, B μ) * E := by
  rw [Finset.abs_prod,
    ← Finset.mul_prod_erase Finset.univ (fun μ => |a μ|) (Finset.mem_univ μ₀),
    ← Finset.mul_prod_erase Finset.univ B (Finset.mem_univ μ₀)]
  calc |a μ₀| * ∏ μ ∈ Finset.univ.erase μ₀, |a μ|
      ≤ B μ₀ * E * ∏ μ ∈ Finset.univ.erase μ₀, B μ :=
        mul_le_mul h₀ (Finset.prod_le_prod₀ (fun μ _ => abs_nonneg _) (fun μ _ => h μ))
          (Finset.prod_nonneg fun μ _ => abs_nonneg _) (mul_nonneg (hB μ₀) hE)
    _ = (B μ₀ * ∏ μ ∈ Finset.univ.erase μ₀, B μ) * E := by ring

theorem prod_bound_eq (c r : ℝ) (κ : Fin 4 → Kind) :
    ∏ μ : Fin 4, (c * r ^ ((κ μ).ord + 1)) = c ^ 4 * r ^ (tord κ + 4) := by
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum,
    Finset.sum_add_distrib]
  simp [tord]

theorem abs_pk_le_const (κ : Fin 4 → Kind) {t : ℝ} (ht : 0 ≤ t) (x : SiteZ4) :
    |pk κ t x| ≤ cE ^ 4 := by
  calc |pk κ t x| ≤ ∏ _μ : Fin 4, cE :=
        abs_prod_le (fun μ => abs_lk_le_const (κ μ) (x μ) ht)
    _ = cE ^ 4 := by simp

theorem abs_pk_le_pow (κ : Fin 4 → Kind) {t : ℝ} (ht : 0 < t) (x : SiteZ4) :
    |pk κ t x| ≤ cK ^ 4 * (Real.sqrt t)⁻¹ ^ (tord κ + 4) := by
  calc |pk κ t x| ≤ ∏ μ : Fin 4, (cK * (Real.sqrt t)⁻¹ ^ ((κ μ).ord + 1)) :=
        abs_prod_le (fun μ => abs_lk_le_pow (κ μ) (x μ) ht)
    _ = cK ^ 4 * (Real.sqrt t)⁻¹ ^ (tord κ + 4) := prod_bound_eq _ _ κ

theorem abs_pk_le_exp (κ : Fin 4 → Kind) {t : ℝ} (ht : 0 ≤ t) (x : SiteZ4) (μ₀ : Fin 4)
    (hn : 4 * t ≤ |(x μ₀ : ℝ)|) :
    |pk κ t x| ≤ cE ^ 4 * Real.exp (-(|(x μ₀ : ℝ)| / 2)) := by
  have h := abs_prod_le_mul (a := fun μ => lk (κ μ) t (x μ)) (B := fun _ => cE) μ₀
    (Real.exp_pos (-(|(x μ₀ : ℝ)| / 2))).le (fun _ => cE_pos.le)
    (fun μ => abs_lk_le_const (κ μ) (x μ) ht) (abs_lk_le_exp (κ μ₀) (x μ₀) ht hn)
  calc |pk κ t x| ≤ (∏ _μ : Fin 4, cE) * Real.exp (-(|(x μ₀ : ℝ)| / 2)) := h
    _ = cE ^ 4 * Real.exp (-(|(x μ₀ : ℝ)| / 2)) := by simp

theorem abs_pk_le_gauss (κ : Fin 4 → Kind) {t : ℝ} (ht : 0 < t) (x : SiteZ4) (μ₀ : Fin 4)
    (hn : |(x μ₀ : ℝ)| ≤ 4 * t) :
    |pk κ t x| ≤ cK ^ 4 * (Real.sqrt t)⁻¹ ^ (tord κ + 4) *
      Real.exp (-((x μ₀ : ℝ) ^ 2 / (16 * t))) := by
  have hsq : 0 < (Real.sqrt t)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr ht)
  have h := abs_prod_le_mul (a := fun μ => lk (κ μ) t (x μ))
    (B := fun μ => cK * (Real.sqrt t)⁻¹ ^ ((κ μ).ord + 1)) μ₀
    (Real.exp_pos (-((x μ₀ : ℝ) ^ 2 / (16 * t)))).le
    (fun μ => mul_nonneg cK_pos.le (pow_nonneg hsq.le _))
    (fun μ => abs_lk_le_pow (κ μ) (x μ) ht) (abs_lk_le_gauss (κ μ₀) (x μ₀) ht hn)
  rw [prod_bound_eq] at h
  exact h

/-! ## The heat equation of the product -/

theorem pk_split (κ : Fin 4 → Kind) (t : ℝ) (x : SiteZ4) (μ : Fin 4) :
    pk κ t x = lk (κ μ) t (x μ) * ∏ ν ∈ Finset.univ.erase μ, lk (κ ν) t (x ν) :=
  (Finset.mul_prod_erase Finset.univ (fun ν => lk (κ ν) t (x ν)) (Finset.mem_univ μ)).symm

theorem pk_shift (κ : Fin 4 → Kind) (t : ℝ) (x : SiteZ4) (μ : Fin 4) :
    pk κ t (shiftZ4 x μ) =
      lk (κ μ) t (x μ + 1) * ∏ ν ∈ Finset.univ.erase μ, lk (κ ν) t (x ν) := by
  have h1 : shiftZ4 x μ μ = x μ + 1 := by simp [shiftZ4]
  rw [pk_split κ t (shiftZ4 x μ) μ, h1]
  congr 1
  refine Finset.prod_congr rfl fun ν hν => ?_
  have hne : ν ≠ μ := Finset.ne_of_mem_erase hν
  have h2 : shiftZ4 x μ ν = x ν := by simp [shiftZ4, hne]
  rw [h2]

theorem pk_unshift (κ : Fin 4 → Kind) (t : ℝ) (x : SiteZ4) (μ : Fin 4) :
    pk κ t (unshiftZ4 x μ) =
      lk (κ μ) t (x μ - 1) * ∏ ν ∈ Finset.univ.erase μ, lk (κ ν) t (x ν) := by
  have h1 : unshiftZ4 x μ μ = x μ - 1 := by simp [unshiftZ4]
  rw [pk_split κ t (unshiftZ4 x μ) μ, h1]
  congr 1
  refine Finset.prod_congr rfl fun ν hν => ?_
  have hne : ν ≠ μ := Finset.ne_of_mem_erase hν
  have h2 : unshiftZ4 x μ ν = x ν := by simp [unshiftZ4, hne]
  rw [h2]

/-- THE HEAT EQUATION of `ℤ⁴` for the product of the kernels. -/
theorem hasDerivAt_pk (κ : Fin 4 → Kind) (x : SiteZ4) (t : ℝ) :
    HasDerivAt (fun s => pk κ s x) (lapZ4 (pk κ t) x) t := by
  have h : HasDerivAt (fun s => pk κ s x)
      (∑ μ : Fin 4, (∏ ν ∈ Finset.univ.erase μ, lk (κ ν) t (x ν)) *
        (lk (κ μ) t (x μ + 1) + lk (κ μ) t (x μ - 1) - 2 * lk (κ μ) t (x μ))) t :=
    HasDerivAt.fun_finsetProd (u := Finset.univ) (f := fun μ s => lk (κ μ) s (x μ))
      (f' := fun μ => lk (κ μ) t (x μ + 1) + lk (κ μ) t (x μ - 1) - 2 * lk (κ μ) t (x μ))
      (fun μ _ => hasDerivAt_lk (κ μ) (x μ) t)
  refine h.congr_deriv ?_
  rw [lapZ4_eq_sum_secondDiff]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [pk_shift, pk_unshift, pk_split κ t x μ]
  ring

theorem continuous_pk (κ : Fin 4 → Kind) (x : SiteZ4) : Continuous fun t => pk κ t x :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_pk κ x t).continuousAt

theorem sqrt_inv_pow_four {t : ℝ} (ht : 0 < t) : (Real.sqrt t)⁻¹ ^ 4 = (t ^ 2)⁻¹ := by
  have h : Real.sqrt t ^ 4 = (Real.sqrt t ^ 2) ^ 2 := by ring
  rw [inv_pow, h, Real.sq_sqrt ht.le]

theorem sqrt_inv_sq {t : ℝ} (ht : 0 < t) : (Real.sqrt t)⁻¹ ^ 2 = t⁻¹ := by
  rw [inv_pow, Real.sq_sqrt ht.le]

theorem sqrt_inv_le_one {t : ℝ} (ht : 1 ≤ t) :
    0 ≤ (Real.sqrt t)⁻¹ ∧ (Real.sqrt t)⁻¹ ≤ 1 := by
  have ht0 : 0 < t := by linarith
  have hsq : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
  have hr1 : 1 ≤ Real.sqrt t := by
    rw [Real.le_sqrt' one_pos, one_pow]
    exact ht
  exact ⟨(inv_pos.mpr hsq).le, inv_le_one_of_one_le₀ hr1⟩

theorem abs_pk_le_majorant (κ : Fin 4 → Kind) (x : SiteZ4) {t : ℝ} (ht : 0 < t) :
    |pk κ t x| ≤ (cE ^ 4 + cK ^ 4) * (2 * (1 + t ^ 2)⁻¹) := by
  have hE : 0 ≤ cE ^ 4 := pow_nonneg cE_pos.le _
  have hK : 0 ≤ cK ^ 4 := pow_nonneg cK_pos.le _
  have hpos : 0 < 1 + t ^ 2 := by positivity
  have hM0 : (0 : ℝ) ≤ 2 * (1 + t ^ 2)⁻¹ := by positivity
  rcases le_total t 1 with h1 | h1
  · have h := abs_pk_le_const κ ht.le x
    have h2 : 1 ≤ 2 * (1 + t ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hpos]
      nlinarith
    nlinarith [mul_nonneg hK hM0, mul_nonneg hE (sub_nonneg.mpr h2)]
  · have h := abs_pk_le_pow κ ht x
    obtain ⟨hri0, hri1⟩ := sqrt_inv_le_one h1
    have hp : (Real.sqrt t)⁻¹ ^ (tord κ + 4) ≤ (Real.sqrt t)⁻¹ ^ 4 :=
      pow_le_pow_of_le_one hri0 hri1 (by omega)
    rw [sqrt_inv_pow_four ht] at hp
    have h3 : (t ^ 2)⁻¹ ≤ 2 * (1 + t ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hpos, inv_mul_le_iff₀ (by positivity)]
      nlinarith
    calc |pk κ t x| ≤ cK ^ 4 * (Real.sqrt t)⁻¹ ^ (tord κ + 4) := h
      _ ≤ cK ^ 4 * (2 * (1 + t ^ 2)⁻¹) := mul_le_mul_of_nonneg_left (hp.trans h3) hK
      _ ≤ (cE ^ 4 + cK ^ 4) * (2 * (1 + t ^ 2)⁻¹) := by nlinarith [mul_nonneg hE hM0]

theorem integrableOn_pk (κ : Fin 4 → Kind) (x : SiteZ4) :
    IntegrableOn (fun t => pk κ t x) (Ioi 0) := by
  have hM : Integrable fun t : ℝ => (cE ^ 4 + cK ^ 4) * (2 * (1 + t ^ 2)⁻¹) :=
    (integrable_inv_one_add_sq.const_mul 2).const_mul _
  refine Integrable.mono' hM.integrableOn (continuous_pk κ x).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
  rw [Real.norm_eq_abs]
  exact abs_pk_le_majorant κ x ht

theorem tendsto_pk_atTop (κ : Fin 4 → Kind) (x : SiteZ4) :
    Tendsto (fun t => pk κ t x) atTop (𝓝 0) := by
  have hlim : Tendsto (fun t : ℝ => cK ^ 4 * t⁻¹) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (cK ^ 4)
    rwa [mul_zero] at h
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  have ht0 : 0 < t := by linarith
  have h := abs_pk_le_pow κ ht0 x
  obtain ⟨hri0, hri1⟩ := sqrt_inv_le_one ht
  have hp : (Real.sqrt t)⁻¹ ^ (tord κ + 4) ≤ (Real.sqrt t)⁻¹ ^ 2 :=
    pow_le_pow_of_le_one hri0 hri1 (by omega)
  rw [sqrt_inv_sq ht0] at hp
  rw [Real.norm_eq_abs]
  exact h.trans (mul_le_mul_of_nonneg_left hp (pow_nonneg cK_pos.le _))

/-! ## The time integral and its Laplacian -/

/-- The time integral of the product of the kernels of the kinds `κ`. -/
def kern (κ : Fin 4 → Kind) (x : SiteZ4) : ℝ := ∫ t in Ioi (0 : ℝ), pk κ t x

theorem lapZ4_pk_eq (κ : Fin 4 → Kind) (x : SiteZ4) :
    (fun t => lapZ4 (pk κ t) x) = fun t =>
      ∑ μ : Fin 4, (pk κ t (shiftZ4 x μ) + pk κ t (unshiftZ4 x μ) - 2 * pk κ t x) := by
  funext t
  exact lapZ4_eq_sum_secondDiff _ _

theorem integrableOn_summand (κ : Fin 4 → Kind) (x : SiteZ4) (μ : Fin 4) :
    IntegrableOn
      (fun t => pk κ t (shiftZ4 x μ) + pk κ t (unshiftZ4 x μ) - 2 * pk κ t x) (Ioi 0) :=
  Integrable.sub (Integrable.add (integrableOn_pk κ _) (integrableOn_pk κ _))
    (Integrable.const_mul (integrableOn_pk κ x) 2)

theorem integrableOn_lapZ4_pk (κ : Fin 4 → Kind) (x : SiteZ4) :
    IntegrableOn (fun t => lapZ4 (pk κ t) x) (Ioi 0) := by
  rw [lapZ4_pk_eq]
  exact integrable_finsetSum _ fun μ _ => integrableOn_summand κ x μ

theorem lapZ4_kern (κ : Fin 4 → Kind) (x : SiteZ4) : lapZ4 (kern κ) x = -(pk κ 0 x) := by
  have hI := integrableOn_pk κ
  have hF := integral_Ioi_of_hasDerivAt_of_tendsto' (a := (0 : ℝ)) (f := fun t => pk κ t x)
    (f' := fun t => lapZ4 (pk κ t) x) (m := 0) (fun t _ => hasDerivAt_pk κ x t)
    (integrableOn_lapZ4_pk κ x) (tendsto_pk_atTop κ x)
  have e : lapZ4 (kern κ) x = ∫ t in Ioi (0 : ℝ), lapZ4 (pk κ t) x := by
    rw [lapZ4_pk_eq, lapZ4_eq_sum_secondDiff, integral_finsetSum]
    · refine Finset.sum_congr rfl fun μ _ => ?_
      have hadd : IntegrableOn
          (fun t => pk κ t (shiftZ4 x μ) + pk κ t (unshiftZ4 x μ)) (Ioi 0) :=
        Integrable.add (hI _) (hI _)
      have hmul : IntegrableOn (fun t => 2 * pk κ t x) (Ioi 0) :=
        Integrable.const_mul (hI x) 2
      unfold kern
      rw [integral_sub hadd hmul, integral_add (hI _) (hI _), integral_const_mul]
    · intro μ _
      exact integrableOn_summand κ x μ
  rw [e, hF, zero_sub]

/-! ## The Green function -/

/-- The Green function of the lattice Laplacian of `ℤ⁴`. -/
def green (x : SiteZ4) : ℝ := kern kz x

theorem pk_kz_zero (x : SiteZ4) : pk kz 0 x = if x = 0 then 1 else 0 := by
  have h : ∀ μ : Fin 4, lk (kz μ) 0 (x μ) = if x μ = 0 then 1 else 0 := fun μ => q_zero (x μ)
  unfold pk
  simp_rw [h]
  split_ifs with hx
  · subst hx
    simp
  · obtain ⟨μ, hμ⟩ := Function.ne_iff.mp hx
    have hμ' : x μ ≠ 0 := hμ
    exact Finset.prod_eq_zero (Finset.mem_univ μ) (ite_eq_right hμ')

/-- THE GREEN FUNCTION of `ℤ⁴`: `-Δ green = δ_0`. -/
theorem neg_lapZ4_green (x : SiteZ4) : -(lapZ4 green x) = if x = 0 then 1 else 0 := by
  have h := lapZ4_kern kz x
  rw [pk_kz_zero] at h
  change -(lapZ4 (kern kz) x) = _
  rw [h, neg_neg]

/-! ## The decay of the Green function -/

theorem integral_Ioi_inv_sq {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => (t ^ 2)⁻¹) (Ioi a) ∧ ∫ t in Ioi a, (t ^ 2)⁻¹ = a⁻¹ := by
  have hd : ∀ t ∈ Ici a, HasDerivAt (fun y : ℝ => -y⁻¹) ((t ^ 2)⁻¹) t := by
    intro t ht
    have ht0 : t ≠ 0 := (ha.trans_le ht).ne'
    exact ((hasDerivAt_inv ht0).neg).congr_deriv (neg_neg _)
  have hl : Tendsto (fun y : ℝ => -y⁻¹) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero (𝕜 := ℝ)).neg
    rwa [neg_zero] at h
  have hint : IntegrableOn (fun t : ℝ => (t ^ 2)⁻¹) (Ioi a) :=
    integrableOn_Ioi_deriv_of_nonneg' hd (fun t _ => by positivity) hl
  refine ⟨hint, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd hint hl]
  simp

theorem abs_integral_Ioi_le_of_split {f M₁ M₂ : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hf : IntegrableOn f (Ioi 0)) (hM₁ : IntegrableOn M₁ (Ioc 0 a))
    (hM₂ : IntegrableOn M₂ (Ioi a)) (h₁ : ∀ t ∈ Ioc 0 a, |f t| ≤ M₁ t)
    (h₂ : ∀ t ∈ Ioi a, |f t| ≤ M₂ t) :
    |∫ t in Ioi 0, f t| ≤ (∫ t in Ioc 0 a, M₁ t) + ∫ t in Ioi a, M₂ t := by
  have hU : Ioc 0 a ∪ Ioi a = Ioi 0 := Ioc_union_Ioi_eq_Ioi ha
  have hd : Disjoint (Ioc 0 a) (Ioi a) := by
    rw [Set.disjoint_left]
    intro t ht1 ht2
    exact absurd ht1.2 (not_le.mpr ht2)
  have hf1 : IntegrableOn f (Ioc 0 a) := hf.mono_set Ioc_subset_Ioi_self
  have hf2 : IntegrableOn f (Ioi a) := hf.mono_set (Ioi_subset_Ioi ha)
  have b1 : |∫ t in Ioc 0 a, f t| ≤ ∫ t in Ioc 0 a, M₁ t := by
    have h := norm_integral_le_of_norm_le (μ := volume.restrict (Ioc 0 a)) hM₁
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht => by
        rw [Real.norm_eq_abs]
        exact h₁ t ht))
    rwa [Real.norm_eq_abs] at h
  have b2 : |∫ t in Ioi a, f t| ≤ ∫ t in Ioi a, M₂ t := by
    have h := norm_integral_le_of_norm_le (μ := volume.restrict (Ioi a)) hM₂
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => by
        rw [Real.norm_eq_abs]
        exact h₂ t ht))
    rwa [Real.norm_eq_abs] at h
  rw [← hU, setIntegral_union hd measurableSet_Ioi hf1 hf2]
  exact (abs_add_le _ _).trans (add_le_add b1 b2)

/-- The constant of the decay of the Green function. -/
def cGr : ℝ := 2 * cE ^ 4 + 4 * cK ^ 4

theorem cGr_nonneg : 0 ≤ cGr := by
  have hE : 0 ≤ cE ^ 4 := pow_nonneg cE_pos.le _
  have hK : 0 ≤ cK ^ 4 := pow_nonneg cK_pos.le _
  unfold cGr
  linarith

/-- THE DECAY of the Green function in one coordinate. -/
theorem abs_green_le (x : SiteZ4) (μ₀ : Fin 4) (hN : 1 ≤ |(x μ₀ : ℝ)|) :
    |green x| ≤ cGr / |(x μ₀ : ℝ)| := by
  obtain ⟨N, hNdef⟩ : ∃ N : ℝ, N = |(x μ₀ : ℝ)| := ⟨_, rfl⟩
  rw [← hNdef] at hN ⊢
  have hN0 : 0 < N := by linarith
  have ha : (0 : ℝ) < N / 4 := by positivity
  have hI2 := integral_Ioi_inv_sq ha
  have hE4 : 0 ≤ cE ^ 4 := pow_nonneg cE_pos.le _
  have h1 : ∀ t ∈ Ioc (0 : ℝ) (N / 4), |pk kz t x| ≤ cE ^ 4 * Real.exp (-(N / 2)) := by
    intro t ht
    have h4 : 4 * t ≤ |(x μ₀ : ℝ)| := by
      rw [← hNdef]
      linarith [ht.2]
    have h := abs_pk_le_exp kz ht.1.le x μ₀ h4
    rwa [← hNdef] at h
  have h2 : ∀ t ∈ Ioi (N / 4), |pk kz t x| ≤ cK ^ 4 * (t ^ 2)⁻¹ := by
    intro t ht
    have ht0 : 0 < t := ha.trans ht
    have h := abs_pk_le_pow kz ht0 x
    rwa [tord_kz, zero_add, sqrt_inv_pow_four ht0] at h
  have h := abs_integral_Ioi_le_of_split (f := fun t => pk kz t x)
    (M₁ := fun _ => cE ^ 4 * Real.exp (-(N / 2))) (M₂ := fun t => cK ^ 4 * (t ^ 2)⁻¹) ha.le
    (integrableOn_pk kz x) continuous_const.integrableOn_Ioc
    (Integrable.const_mul hI2.1 (cK ^ 4)) h1 h2
  have i1 : ∫ _t in Ioc (0 : ℝ) (N / 4), cE ^ 4 * Real.exp (-(N / 2)) =
      N / 4 * (cE ^ 4 * Real.exp (-(N / 2))) := by
    rw [← intervalIntegral.integral_of_le ha.le, intervalIntegral.integral_const, smul_eq_mul,
      sub_zero]
  have i2 : ∫ t in Ioi (N / 4), cK ^ 4 * (t ^ 2)⁻¹ = cK ^ 4 * (N / 4)⁻¹ := by
    rw [integral_const_mul, hI2.2]
  rw [i1, i2] at h
  have hexp : N * Real.exp (-(N / 2)) ≤ 8 / N := by
    have hq := Real.quadratic_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ N / 2)
    have hpos : 0 < Real.exp (N / 2) := Real.exp_pos _
    have h8 : N ^ 2 ≤ 8 * Real.exp (N / 2) := by nlinarith
    rw [Real.exp_neg, le_div_iff₀ hN0]
    calc N * (Real.exp (N / 2))⁻¹ * N = N ^ 2 * (Real.exp (N / 2))⁻¹ := by ring
      _ ≤ 8 * Real.exp (N / 2) * (Real.exp (N / 2))⁻¹ :=
          mul_le_mul_of_nonneg_right h8 (inv_pos.mpr hpos).le
      _ = 8 := mul_inv_cancel_right₀ hpos.ne' 8
  have e1 : N / 4 * (cE ^ 4 * Real.exp (-(N / 2))) =
      cE ^ 4 / 4 * (N * Real.exp (-(N / 2))) := by ring
  have e2 : cK ^ 4 * (N / 4)⁻¹ = 4 * cK ^ 4 / N := by
    rw [inv_div]
    ring
  have e3 : cGr / N = cE ^ 4 / 4 * (8 / N) + 4 * cK ^ 4 / N := by
    unfold cGr
    ring
  have h4 : cE ^ 4 / 4 * (N * Real.exp (-(N / 2))) ≤ cE ^ 4 / 4 * (8 / N) :=
    mul_le_mul_of_nonneg_left hexp (div_nonneg hE4 (by norm_num))
  rw [e1, e2] at h
  rw [e3]
  change |kern kz x| ≤ _
  unfold kern
  linarith

theorem exists_coord_eq_infNorm (x : SiteZ4) :
    ∃ μ : Fin 4, (x μ).natAbs = infNormZ4 x := by
  obtain ⟨μ, _, hμ⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun μ : Fin 4 => (x μ).natAbs)
  exact ⟨μ, hμ.symm⟩

theorem abs_coord_eq_infNorm {x : SiteZ4} {μ : Fin 4} (hμ : (x μ).natAbs = infNormZ4 x) :
    |(x μ : ℝ)| = (infNormZ4 x : ℝ) := by
  rw [← hμ, Nat.cast_natAbs, Int.cast_abs]

/-- THE DECAY of the Green function in the norm of the lattice. -/
theorem abs_green_le_infNorm (x : SiteZ4) (hx : 1 ≤ infNormZ4 x) :
    |green x| ≤ cGr / (infNormZ4 x : ℝ) := by
  obtain ⟨μ, hμ⟩ := exists_coord_eq_infNorm x
  have e := abs_coord_eq_infNorm hμ
  have h := abs_green_le x μ (by
    rw [e]
    exact_mod_cast hx)
  rwa [e] at h

/-- The Green function tends to `0` at infinity. -/
theorem tendsto_green_cofinite : Tendsto green cofinite (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [Filter.eventually_cofinite]
  obtain ⟨K, hK⟩ := exists_nat_gt (cGr / ε)
  refine (Finset.finite_toSet (boxZ4 K)).subset fun x hx => ?_
  by_contra hmem
  apply hx
  have hlt : K < infNormZ4 x := by
    by_contra hle
    exact hmem (Finset.mem_coe.mpr ((mem_boxZ4_iff K x).mpr (not_lt.mp hle)))
  have h1 : 1 ≤ infNormZ4 x := by omega
  have h := abs_green_le_infNorm x h1
  have hKr : (K : ℝ) < (infNormZ4 x : ℝ) := by exact_mod_cast hlt
  have hpos : (0 : ℝ) < (infNormZ4 x : ℝ) := by exact_mod_cast h1
  have h5 : cGr / ε < (infNormZ4 x : ℝ) := hK.trans hKr
  rw [div_lt_iff₀ hε] at h5
  rw [Real.dist_eq, sub_zero]
  refine h.trans_lt ?_
  rw [div_lt_iff₀ hpos]
  linarith

end

end Aperanton.GreenFunctionOfTheLatticeZ4AsTheTimeIntegralOfItsHeatKernel4D
