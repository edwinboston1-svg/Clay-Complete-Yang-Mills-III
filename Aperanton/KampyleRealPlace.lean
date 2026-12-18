/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Mathlib
import Aperanton.KampyleAdelicAmplitudes
import Aperanton.KampylePadicIntegrals

/-!
# The real place of KAMPYLE's amplitudes: Theorem G as an integral over `ℝ³`, and the product
# over all the places in Tate's form

Page: `DOCS/III-HEXAPYLON-THE-SIX-GATES-PREREGISTRATION.md`, Addendum VIII (rows G6-i1 to G6-i7),
staked at `ba1690b93e` before this file existed; Addendum IX (rows G6-j1 to G6-j3), staked at
`1413ac7ce7` before Part 10 existed.

`KampyleAdelicAmplitudes` says of itself: the real place enters through its gamma factor only, no
sum over trees is its amplitude. `KampylePadicIntegrals` put the integrals over `ℚ_p` behind the
sums over the trees. This file puts the integral over `ℝ` behind the gamma factors of the real
place: the amplitude of the real place is an integral, and on the family `G` it is the product
of the nine.

## What this file proves
* Part 1. `gammaInf`: the gamma factor of the real place at a real argument,
  `2 (2π)^(-s) Γ(s) cos(π s / 2)`. `gammaReal_eq_Gammaℝ_div`, `gammaReal_ofReal`: the library's
  `gammaReal` is `Γ_ℝ(s) / Γ_ℝ(1 - s)`, and at a real argument it is `gammaInf`.
  `beta_sum_eq_gammaInf`: for `α + β + γ = 1` the three Beta functions of the three intervals of
  the line add up to the product of the three gamma factors.
* Parts 2 and 3. `lintegral_Ioo_beta`, `lintegral_beta_line`: THE BETA FUNCTION OF THE REAL LINE.
  For `α, β, γ > 0` of sum one, `∫ |t|^(α-1) |1-t|^(β-1) dt` over `ℝ` is
  `Γ_∞(α) Γ_∞(β) Γ_∞(γ)`: the amplitude of four legs at the real place, as an integral.
* Part 4 (G6-i1, G6-i2). `lintegral_two_centres`, `lintegral_three_centres`: two centres, and
  THE STAR AND THE TRIANGLE OVER `ℝ`: for three distinct centres and three exponents above `-1`
  of sum `-2`, the integral of the three powers of the distances is the product of three gamma
  factors and of the three powers of the sides.
* Parts 5 and 6 (G6-i3, G6-i6). `sixLegInf`, `RealDomain`, `lintegral_theorem_G_real`,
  `integrable_sixLegInf_G`, `integral_theorem_G_real`: THEOREM G AT THE REAL PLACE. Where the
  triangle `(1, 2, 4)` can be opened and the nine arguments are positive, the integrand of six
  legs is integrable on `ℝ × ℝ × ℝ` and its integral is the product of the nine gamma factors
  `nineGammaInf`. The proof: the triangle is opened into a star at a fourth variable, and four
  integrals of one variable follow (`z`, `x`, `y`, `w`), every exchange an exchange of integrals
  of functions that are not negative. `tendsto_integral_theorem_G_real_zero`: at the zero family
  `F` (`δ → 0` from below) the integral tends to `0`.
* Part 7 (G6-i4). `gammaReal_mul_riemannZeta`: `Γ_∞(s) ζ(s) = ζ(1 - s)`. `euler_halves`: the
  gamma factor of a prime is the quotient of the factor of `1/ζ(1-s)` by the factor of `1/ζ(s)`;
  the two products over the primes converge in `Re s < 0` and in `Re s > 1`; no `s` is in both.
  `sixLeg_reciprocity`: on `RealDomain`, the integral over `ℝ³` times the nine values `ζ(s_k)` is
  the product of the nine values `ζ(1 - s_k)`. `sum_nineArgs`: the nine arguments sum to three.
* Part 8 (G6-i5). `tendsto_prod_gammaFinite_atTop`, `tendsto_prod_gammaFinite_zero`,
  `gammaFinite_half`: AS A PRODUCT OF NUMBERS THE PRODUCT OVER THE PRIMES DOES NOT EXIST. The
  products of `Γ_p(s)` over the primes below `N` tend to `+∞` for `0 < s < 1/2` and to `0` for
  `1/2 < s < 1`; at one half every factor is one.
* Part 9. `realDomain_chan_pos`, `theorem_G_every_place`: `RealDomain` lies in the domain of the
  integrals over `ℚ_p`, and on it Theorem G holds as an integral at every prime and at the real
  place.

* Part 10 (G6-j). ONE LOOP, THE PRODUCT OVER THE PRIMES OF THE COUNT AT ELEVEN POINTS.
  `genus1BarEleven_ge`, `one_add_inv_le_volume`: at a prime `p ≥ 5` the count is at least
  `p¹¹ + p¹⁰`. `tendsto_prod_genus1BarEleven_atTop`: the products of the volumes `N_p / p¹¹` over
  the primes tend to `+∞`, by the classes of degree two and not by the cusp form.
  `summable_abs_cuspTerm`, `multipliable_one_sub_cuspTerm`, `one_sub_cuspTerm_pos`: the cusp form
  sits in the factor `1 - τ(p) / P(p)`, whose product over the primes converges absolutely, every
  factor positive.

## What it does not prove
The real integral on the rest of the domain where the 25 channel exponents are positive (the
opening needs `A < 0`, `B < 0`, `A + B > -1`). The divergence of the product over the primes of
the amplitude of six legs itself (Part 8 is one gamma factor; nine arguments of sum three cannot
pair off, and the page gives the argument). That the family `G` is maximal: the page holds what
was read in exact arithmetic at the place one, and nothing of it is in this file. At one loop:
no statement in which `L(Δ, s)` is a function of `s`, and no product law over all the places;
no amplitude of genus one at the real place is defined in the library.
-/

set_option autoImplicit false

namespace Aperanton.KampyleRealPlace

open MeasureTheory Set Real Aperanton.KampyleAdelicAmplitudes
open scoped ENNReal

/-! ## Part 1. The gamma factor of the real place at a real argument -/

/-- The gamma factor of the real place at a real argument: `2 (2π)^(-s) Γ(s) cos(π s / 2)`. -/
noncomputable def gammaInf (s : ℝ) : ℝ :=
  2 * (2 * π) ^ (-s) * Real.Gamma s * Real.cos (π * s / 2)

/-- The library's `gammaReal` is the quotient of Deligne's factors `Γ_ℝ(s) / Γ_ℝ(1 - s)`. -/
theorem gammaReal_eq_Gammaℝ_div (s : ℂ) :
    gammaReal s = Complex.Gammaℝ s / Complex.Gammaℝ (1 - s) := by
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hpow : (π : ℂ) ^ ((1 / 2 : ℂ) - s) = (π : ℂ) ^ (-s / 2) / (π : ℂ) ^ (-(1 - s) / 2) := by
    rw [← Complex.cpow_sub _ _ hpi]
    congr 1
    ring
  rw [gammaReal, Complex.Gammaℝ_def, Complex.Gammaℝ_def, hpow]
  field_simp

/-- At a real argument that is not an odd negative integer the library's `gammaReal` is the real
number `gammaInf`. -/
theorem gammaReal_ofReal {s : ℝ} (hs : ∀ n : ℕ, s ≠ -(2 * n + 1)) :
    gammaReal (s : ℂ) = (gammaInf s : ℂ) := by
  have hs' : ∀ n : ℕ, (s : ℂ) ≠ -(2 * n + 1) := fun n h ↦ hs n (by exact_mod_cast h)
  rw [gammaReal_eq_Gammaℝ_div, Complex.Gammaℝ_div_Gammaℝ_one_sub hs', Complex.Gammaℂ_def,
    gammaInf, Complex.Gamma_ofReal]
  have h2pi : (0 : ℝ) ≤ 2 * π := by positivity
  have hc : (2 * (π : ℂ)) ^ (-(s : ℂ)) = (((2 * π) ^ (-s) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow h2pi]; push_cast; rfl
  have hcos : Complex.cos ((π : ℂ) * s / 2) = ((Real.cos (π * s / 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cos]; push_cast; rfl
  rw [hc, hcos]
  push_cast
  ring

theorem gammaInf_pos {s : ℝ} (h0 : 0 < s) (h1 : s < 1) : 0 < gammaInf s := by
  unfold gammaInf
  have hcos : 0 < Real.cos (π * s / 2) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> nlinarith [Real.pi_pos]
  have := Real.Gamma_pos_of_pos h0
  positivity

/-- `sin πα + sin πβ + sin πγ = 4 cos(πα/2) cos(πβ/2) cos(πγ/2)` when `α + β + γ = 1`. -/
theorem sin_add_sin_add_sin {α β γ : ℝ} (h : α + β + γ = 1) :
    Real.sin (π * α) + Real.sin (π * β) + Real.sin (π * γ)
      = 4 * Real.cos (π * α / 2) * Real.cos (π * β / 2) * Real.cos (π * γ / 2) := by
  generalize hx : π * α / 2 = x
  generalize hy : π * β / 2 = y
  have a1 : π * α = 2 * x := by rw [← hx]; ring
  have a2 : π * β = 2 * y := by rw [← hy]; ring
  have a3 : π * γ = π - (2 * x + 2 * y) := by
    have : γ = 1 - α - β := by linarith
    rw [← hx, ← hy, this]; ring
  have a4 : π * γ / 2 = π / 2 - (x + y) := by rw [a3]; ring
  rw [a4, a3, a1, a2, Real.sin_pi_sub, Real.cos_pi_div_two_sub, Real.sin_add (2 * x) (2 * y),
    Real.sin_add x y, Real.sin_two_mul, Real.sin_two_mul, Real.cos_two_mul, Real.cos_two_mul]
  ring

/-- THE BETA FUNCTION OF THE REAL LINE IN TATE'S FORM: the three Beta functions of the three
intervals add up to the product of the three gamma factors of the real place. -/
theorem beta_sum_eq_gammaInf {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (h : α + β + γ = 1) :
    Real.Gamma α * Real.Gamma β / Real.Gamma (α + β)
        + Real.Gamma γ * Real.Gamma β / Real.Gamma (γ + β)
        + Real.Gamma γ * Real.Gamma α / Real.Gamma (γ + α)
      = gammaInf α * gammaInf β * gammaInf γ := by
  have key : ∀ {x : ℝ}, 0 < x → x < 1 →
      1 / Real.Gamma (1 - x) = Real.Gamma x * Real.sin (π * x) / π := by
    intro x h0 h1
    have hsin : 0 < Real.sin (π * x) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
    have hG : 0 < Real.Gamma (1 - x) := Real.Gamma_pos_of_pos (by linarith)
    have hr := Real.Gamma_mul_Gamma_one_sub x
    rw [eq_div_iff hsin.ne'] at hr
    rw [div_eq_div_iff hG.ne' Real.pi_ne_zero]
    linear_combination -hr
  have e1 : α + β = 1 - γ := by linarith
  have e2 : γ + β = 1 - α := by linarith
  have e3 : γ + α = 1 - β := by linarith
  have k1 := key hγ (by linarith)
  have k2 := key hα (by linarith)
  have k3 := key hβ (by linarith)
  have hpow : (2 * π) ^ (-α) * (2 * π) ^ (-β) * (2 * π) ^ (-γ) = (2 * π)⁻¹ := by
    have h2pi : (0 : ℝ) < 2 * π := by positivity
    rw [← Real.rpow_add h2pi, ← Real.rpow_add h2pi]
    have : -α + -β + -γ = -1 := by linarith
    rw [this, Real.rpow_neg_one]
  have htrig := sin_add_sin_add_sin h
  rw [e1, e2, e3, div_eq_mul_one_div, div_eq_mul_one_div (Real.Gamma γ * Real.Gamma β),
    div_eq_mul_one_div (Real.Gamma γ * Real.Gamma α), k1, k2, k3]
  unfold gammaInf
  have hpi : π ≠ 0 := Real.pi_ne_zero
  calc Real.Gamma α * Real.Gamma β * (Real.Gamma γ * Real.sin (π * γ) / π)
        + Real.Gamma γ * Real.Gamma β * (Real.Gamma α * Real.sin (π * α) / π)
        + Real.Gamma γ * Real.Gamma α * (Real.Gamma β * Real.sin (π * β) / π)
      = Real.Gamma α * Real.Gamma β * Real.Gamma γ
          * (Real.sin (π * α) + Real.sin (π * β) + Real.sin (π * γ)) / π := by ring
    _ = Real.Gamma α * Real.Gamma β * Real.Gamma γ
          * (4 * Real.cos (π * α / 2) * Real.cos (π * β / 2) * Real.cos (π * γ / 2)) / π := by
        rw [htrig]
    _ = 8 * ((2 * π) ^ (-α) * (2 * π) ^ (-β) * (2 * π) ^ (-γ))
          * (Real.Gamma α * Real.Gamma β * Real.Gamma γ)
          * (Real.cos (π * α / 2) * Real.cos (π * β / 2) * Real.cos (π * γ / 2)) := by
        rw [hpow]; field_simp; ring
    _ = _ := by ring

/-! ## Part 2. The Beta integral of `(0, 1)` in `[0, ∞]` -/

/-- The Beta integral over `(0, 1)`, as an integral in `[0, ∞]`. -/
theorem lintegral_Ioo_beta {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ (α - 1) * (1 - t) ^ (β - 1))
      = ENNReal.ofReal (Real.Gamma α * Real.Gamma β / Real.Gamma (α + β)) := by
  have hconv := Complex.betaIntegral_convergent (u := (α : ℂ)) (v := (β : ℂ))
    (by simpa using hα) (by simpa using hβ)
  have hpt : ∀ x ∈ Icc (0 : ℝ) 1,
      (x : ℂ) ^ ((α : ℂ) - 1) * (1 - (x : ℂ)) ^ ((β : ℂ) - 1)
        = ((x ^ (α - 1) * (1 - x) ^ (β - 1) : ℝ) : ℂ) := by
    intro x hx
    have h1 : (0 : ℝ) ≤ 1 - x := sub_nonneg.mpr hx.2
    have e1 : ((α : ℂ) - 1) = ((α - 1 : ℝ) : ℂ) := by push_cast; rfl
    have e2 : ((β : ℂ) - 1) = ((β - 1 : ℝ) : ℂ) := by push_cast; rfl
    have e3 : (1 - (x : ℂ)) = ((1 - x : ℝ) : ℂ) := by push_cast; rfl
    rw [e1, e2, e3, ← Complex.ofReal_cpow hx.1, ← Complex.ofReal_cpow h1, ← Complex.ofReal_mul]
  -- the real integrand is integrable on `(0, 1]`
  have hint : IntegrableOn (fun x : ℝ ↦ x ^ (α - 1) * (1 - x) ^ (β - 1)) (Ioc 0 1) := by
    have h := hconv.1.re
    refine h.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    change (((x : ℂ) ^ ((α : ℂ) - 1) * (1 - (x : ℂ)) ^ ((β : ℂ) - 1) : ℂ)).re = _
    rw [hpt x ⟨hx.1.le, hx.2⟩, Complex.ofReal_re]
  -- its value
  have hval : ∫ x in (0 : ℝ)..1, x ^ (α - 1) * (1 - x) ^ (β - 1)
      = Real.Gamma α * Real.Gamma β / Real.Gamma (α + β) := by
    have hG := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := (α : ℂ)) (t := (β : ℂ))
      (by simpa using hα) (by simpa using hβ)
    have hbeta : Complex.betaIntegral (α : ℂ) (β : ℂ)
        = ((∫ x in (0 : ℝ)..1, x ^ (α - 1) * (1 - x) ^ (β - 1) : ℝ) : ℂ) := by
      rw [Complex.betaIntegral, ← intervalIntegral.integral_ofReal]
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le zero_le_one] at hx
      exact hpt x hx
    have hpos : 0 < Real.Gamma (α + β) := Real.Gamma_pos_of_pos (by linarith)
    rw [hbeta, ← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
      Complex.Gamma_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul] at hG
    have hG' : Real.Gamma α * Real.Gamma β
        = Real.Gamma (α + β) * ∫ x in (0 : ℝ)..1, x ^ (α - 1) * (1 - x) ^ (β - 1) := by
      exact_mod_cast hG
    rw [hG']
    field_simp
  rw [setLIntegral_congr Ioo_ae_eq_Ioc, ← hval, intervalIntegral.integral_of_le zero_le_one]
  refine (ofReal_integral_eq_lintegral_ofReal hint ?_).symm
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have h1 : (0 : ℝ) ≤ 1 - x := sub_nonneg.mpr hx.2
  have := Real.rpow_nonneg hx.1.le (α - 1)
  have := Real.rpow_nonneg h1 (β - 1)
  positivity

/-! ## Part 3. The Beta integral of the whole line -/

/-- The integral over the line is the sum of the integrals over `(-∞, 0)`, `(0, 1)`, `(1, ∞)`. -/
theorem lintegral_three_pieces (g : ℝ → ℝ≥0∞) :
    ∫⁻ t, g t = (∫⁻ t in Iio 0, g t) + (∫⁻ t in Ioo 0 1, g t) + ∫⁻ t in Ioi 1, g t := by
  rw [← lintegral_add_compl g (measurableSet_Iic (a := (0 : ℝ))), compl_Iic,
    ← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ), lintegral_union measurableSet_Ioi
      (Set.disjoint_left.mpr fun x hx hx' ↦ not_lt.mpr hx.2 hx'),
    setLIntegral_congr Iio_ae_eq_Iic, setLIntegral_congr Ioo_ae_eq_Ioc, add_assoc]

private lemma image_inv_Ioo : (fun s : ℝ ↦ s⁻¹) '' Ioo 0 1 = Ioi 1 := by
  rw [Set.image_inv_eq_inv, inv_Ioo_0_left one_pos, inv_one]

private lemma rpow_collect {x a b c : ℝ} (hx : 0 < x) (h : c = -2 + a + b) :
    (x ^ 2)⁻¹ * (x ^ a * x ^ b) = x ^ c := by
  rw [h, Real.rpow_add hx, Real.rpow_add hx, Real.rpow_neg hx.le, Real.rpow_two]
  ring

/-- The piece `(1, ∞)`: the Beta function of `γ` and `β`. -/
theorem lintegral_Ioi_one {α β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (h : α + β + γ = 1) :
    ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (|t| ^ (α - 1) * |1 - t| ^ (β - 1))
      = ENNReal.ofReal (Real.Gamma γ * Real.Gamma β / Real.Gamma (γ + β)) := by
  rw [← image_inv_Ioo, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (fun x hx ↦ (hasDerivAt_inv hx.1.ne').hasDerivWithinAt) inv_injective.injOn,
    ← lintegral_Ioo_beta hγ hβ]
  refine setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
  have hx0 : 0 < x := hx.1
  have h1x : 0 < 1 - x := sub_pos.mpr hx.2
  have hinv : 1 < x⁻¹ := (one_lt_inv₀ hx0).mpr hx.2
  have e1 : |1 - x⁻¹| = (1 - x) * x⁻¹ := by
    rw [abs_of_neg (sub_neg.mpr hinv)]; field_simp; ring
  have e2 : |x⁻¹| = x⁻¹ := abs_of_pos (inv_pos.mpr hx0)
  have e3 : |-(x ^ 2)⁻¹| = (x ^ 2)⁻¹ := by rw [abs_neg, abs_of_pos (by positivity)]
  rw [← ENNReal.ofReal_mul (abs_nonneg _), e1, e2, e3, Real.mul_rpow h1x.le (inv_pos.mpr hx0).le,
    Real.inv_rpow hx0.le, Real.inv_rpow hx0.le, ← Real.rpow_neg hx0.le, ← Real.rpow_neg hx0.le]
  congr 1
  rw [← rpow_collect hx0 (a := -(α - 1)) (b := -(β - 1)) (c := γ - 1) (by linarith)]
  ring

/-- The piece `(-∞, 0)`: the Beta function of `γ` and `α`. -/
theorem lintegral_Iio_zero {α β γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) (h : α + β + γ = 1) :
    ∫⁻ t in Iio (0 : ℝ), ENNReal.ofReal (|t| ^ (α - 1) * |1 - t| ^ (β - 1))
      = ENNReal.ofReal (Real.Gamma γ * Real.Gamma α / Real.Gamma (γ + α)) := by
  have himg : (fun s : ℝ ↦ 1 - s⁻¹) '' Ioo 0 1 = Iio 0 := by
    have hc : (fun s : ℝ ↦ 1 - s⁻¹) = (fun y : ℝ ↦ 1 - y) ∘ fun s : ℝ ↦ s⁻¹ := rfl
    rw [hc, Set.image_comp, image_inv_Ioo, Set.image_const_sub_Ioi, sub_self]
  rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (fun x hx ↦ ((hasDerivAt_inv hx.1.ne').const_sub 1).hasDerivWithinAt)
    (fun a _ b _ hab ↦ inv_injective (sub_right_injective hab)),
    ← lintegral_Ioo_beta hγ hα]
  refine setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
  have hx0 : 0 < x := hx.1
  have h1x : 0 < 1 - x := sub_pos.mpr hx.2
  have hinv : 1 < x⁻¹ := (one_lt_inv₀ hx0).mpr hx.2
  have e1 : |1 - x⁻¹| = (1 - x) * x⁻¹ := by
    rw [abs_of_neg (sub_neg.mpr hinv)]; field_simp; ring
  have e2 : |1 - (1 - x⁻¹)| = x⁻¹ := by
    rw [sub_sub_cancel, abs_of_pos (inv_pos.mpr hx0)]
  have e3 : |-(-(x ^ 2)⁻¹)| = (x ^ 2)⁻¹ := by rw [neg_neg, abs_of_pos (by positivity)]
  rw [← ENNReal.ofReal_mul (abs_nonneg _), e1, e2, e3, Real.mul_rpow h1x.le (inv_pos.mpr hx0).le,
    Real.inv_rpow hx0.le, Real.inv_rpow hx0.le, ← Real.rpow_neg hx0.le, ← Real.rpow_neg hx0.le]
  congr 1
  rw [← rpow_collect hx0 (a := -(α - 1)) (b := -(β - 1)) (c := γ - 1) (by linarith)]
  ring

/-- THE BETA FUNCTION OF THE REAL LINE. For `α, β, γ > 0` of sum one, the integral over `ℝ` of
`|t| ^ (α - 1) * |1 - t| ^ (β - 1)` is the product of the three gamma factors of the real place. -/
theorem lintegral_beta_line {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (h : α + β + γ = 1) :
    ∫⁻ t : ℝ, ENNReal.ofReal (|t| ^ (α - 1) * |1 - t| ^ (β - 1))
      = ENNReal.ofReal (gammaInf α * gammaInf β * gammaInf γ) := by
  have hpiece : ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (|t| ^ (α - 1) * |1 - t| ^ (β - 1))
      = ENNReal.ofReal (Real.Gamma α * Real.Gamma β / Real.Gamma (α + β)) := by
    rw [← lintegral_Ioo_beta hα hβ]
    refine setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    rw [abs_of_pos hx.1, abs_of_pos (sub_pos.mpr hx.2)]
  have gp : ∀ {x : ℝ}, 0 < x → 0 < Real.Gamma x := fun hx ↦ Real.Gamma_pos_of_pos hx
  have n1 : 0 ≤ Real.Gamma γ * Real.Gamma α / Real.Gamma (γ + α) :=
    (div_pos (mul_pos (gp hγ) (gp hα)) (gp (by linarith))).le
  have n2 : 0 ≤ Real.Gamma α * Real.Gamma β / Real.Gamma (α + β) :=
    (div_pos (mul_pos (gp hα) (gp hβ)) (gp (by linarith))).le
  have n3 : 0 ≤ Real.Gamma γ * Real.Gamma β / Real.Gamma (γ + β) :=
    (div_pos (mul_pos (gp hγ) (gp hβ)) (gp (by linarith))).le
  rw [lintegral_three_pieces, lintegral_Iio_zero hα hγ h, hpiece, lintegral_Ioi_one hβ hγ h,
    ← ENNReal.ofReal_add n1 n2, ← ENNReal.ofReal_add (add_nonneg n1 n2) n3,
    ← beta_sum_eq_gammaInf hα hβ hγ h]
  congr 1
  ring

/-! ## Part 4. Two centres, and the star and triangle of three centres -/

private lemma lintegral_compl_singleton (g : ℝ → ℝ≥0∞) (c : ℝ) :
    ∫⁻ t in ({c} : Set ℝ)ᶜ, g t = ∫⁻ t, g t := by
  have h := lintegral_add_compl (μ := volume) g (measurableSet_singleton c)
  rw [setLIntegral_measure_zero _ _ Real.volume_singleton, zero_add] at h
  exact h

/-- TWO CENTRES. For `a, b > -1` with `a + b < -1` and two distinct centres, the integral over
`ℝ` of `|t - u| ^ a * |t - v| ^ b` is the product of three gamma factors of the real place and a
power of the distance of the centres. -/
theorem lintegral_two_centres {a b u v : ℝ} (ha : -1 < a) (hb : -1 < b) (hab : a + b < -1)
    (huv : u ≠ v) :
    ∫⁻ t : ℝ, ENNReal.ofReal (|t - u| ^ a * |t - v| ^ b)
      = ENNReal.ofReal (gammaInf (1 + a) * gammaInf (1 + b) * gammaInf (-1 - a - b)
          * |u - v| ^ (1 + a + b)) := by
  have hd : v - u ≠ 0 := sub_ne_zero.mpr (Ne.symm huv)
  have hdpos : 0 < |v - u| := abs_pos.mpr hd
  have hline := lintegral_beta_line (α := 1 + a) (β := 1 + b) (γ := -1 - a - b)
    (by linarith) (by linarith) (by linarith) (by ring)
  simp only [add_sub_cancel_left] at hline
  have himg : (fun s : ℝ ↦ u + (v - u) * s) '' univ = univ := by
    rw [Set.image_univ, Set.range_eq_univ]
    intro t
    exact ⟨(t - u) / (v - u), by field_simp; ring⟩
  have hcv := lintegral_image_eq_lintegral_abs_deriv_mul (s := univ)
    (f := fun s : ℝ ↦ u + (v - u) * s) (f' := fun _ ↦ v - u) MeasurableSet.univ
    (fun x _ ↦ (((hasDerivAt_id x).const_mul (v - u)).const_add u).hasDerivWithinAt.congr_deriv
      (by simp))
    (fun x _ y _ hxy ↦ by
      have : (v - u) * x = (v - u) * y := by linarith
      exact mul_left_cancel₀ hd this)
    (fun t ↦ ENNReal.ofReal (|t - u| ^ a * |t - v| ^ b))
  rw [himg, Measure.restrict_univ] at hcv
  rw [hcv]
  have hpt : ∀ s : ℝ, ENNReal.ofReal |v - u|
      * ENNReal.ofReal (|u + (v - u) * s - u| ^ a * |u + (v - u) * s - v| ^ b)
      = ENNReal.ofReal (|v - u| ^ (1 + a + b)) * ENNReal.ofReal (|s| ^ a * |1 - s| ^ b) := by
    intro s
    have e1 : |u + (v - u) * s - u| = |v - u| * |s| := by rw [← abs_mul]; congr 1; ring
    have e2 : |u + (v - u) * s - v| = |v - u| * |1 - s| := by
      rw [← abs_mul, ← abs_neg]; congr 1; ring
    rw [e1, e2, Real.mul_rpow hdpos.le (abs_nonneg s), Real.mul_rpow hdpos.le (abs_nonneg _),
      ← ENNReal.ofReal_mul hdpos.le, ← ENNReal.ofReal_mul (Real.rpow_nonneg hdpos.le _)]
    congr 1
    rw [show (1 + a + b : ℝ) = 1 + (a + b) by ring, Real.rpow_add hdpos, Real.rpow_add hdpos,
      Real.rpow_one]
    ring
  simp only [hpt]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hline,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hdpos.le _), abs_sub_comm u v]
  congr 1
  ring

private lemma rpow_cancel {p x y z : ℝ} (hp : 0 < p) (h : x + y + z = -2) :
    (p ^ 2)⁻¹ * (p⁻¹ ^ x * p⁻¹ ^ y * p⁻¹ ^ z) = 1 := by
  rw [Real.inv_rpow hp.le, Real.inv_rpow hp.le, Real.inv_rpow hp.le, ← Real.rpow_neg hp.le,
    ← Real.rpow_neg hp.le, ← Real.rpow_neg hp.le, ← Real.rpow_two, ← Real.rpow_neg hp.le,
    ← Real.rpow_add hp, ← Real.rpow_add hp, ← Real.rpow_add hp]
  have : -(2 : ℝ) + (-x + -y + -z) = 0 := by linarith
  rw [this, Real.rpow_zero]

/-- THE STAR AND THE TRIANGLE OVER `ℝ`. For three distinct centres and three exponents above `-1`
of sum `-2`, the integral over `ℝ` of the product of the three powers of the distances to the
centres is the product of the three gamma factors and of the three powers of the sides of the
triangle. -/
theorem lintegral_three_centres {a₁ a₂ a₃ u₁ u₂ u₃ : ℝ} (h₁ : -1 < a₁) (h₂ : -1 < a₂)
    (h₃ : -1 < a₃) (hsum : a₁ + a₂ + a₃ = -2) (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h23 : u₂ ≠ u₃) :
    ∫⁻ t : ℝ, ENNReal.ofReal (|t - u₁| ^ a₁ * |t - u₂| ^ a₂ * |t - u₃| ^ a₃)
      = ENNReal.ofReal (gammaInf (1 + a₁) * gammaInf (1 + a₂) * gammaInf (1 + a₃)
          * (|u₁ - u₂| ^ (-1 - a₃) * |u₁ - u₃| ^ (-1 - a₂) * |u₂ - u₃| ^ (-1 - a₁))) := by
  have hd1 : u₃ - u₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm h13)
  have hd2 : u₃ - u₂ ≠ 0 := sub_ne_zero.mpr (Ne.symm h23)
  have hd12 : u₁ - u₂ ≠ 0 := sub_ne_zero.mpr h12
  have p1 : 0 < |u₃ - u₁| := abs_pos.mpr hd1
  have p2 : 0 < |u₃ - u₂| := abs_pos.mpr hd2
  have p12 : 0 < |u₁ - u₂| := abs_pos.mpr hd12
  -- the images of the two other centres
  set s₁ : ℝ := -(u₃ - u₁)⁻¹ with hs₁
  set s₂ : ℝ := -(u₃ - u₂)⁻¹ with hs₂
  have hs12 : s₁ ≠ s₂ := by
    intro h
    apply h12
    have := neg_injective h
    have := inv_injective this
    linarith
  have himg : (fun s : ℝ ↦ u₃ + s⁻¹) '' ({0} : Set ℝ)ᶜ = ({u₃} : Set ℝ)ᶜ := by
    ext t
    simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨s, hs, rfl⟩ h
      exact hs (inv_eq_zero.mp (by linarith))
    · intro ht
      have ht' : t - u₃ ≠ 0 := sub_ne_zero.mpr ht
      exact ⟨(t - u₃)⁻¹, inv_ne_zero ht', by rw [inv_inv]; ring⟩
  have two := lintegral_two_centres (a := a₁) (b := a₂) (u := s₁) (v := s₂) h₁ h₂ (by linarith)
    hs12
  rw [← lintegral_compl_singleton _ u₃, ← himg,
    lintegral_image_eq_lintegral_abs_deriv_mul (measurableSet_singleton (0 : ℝ)).compl
      (fun x hx ↦ ((hasDerivAt_inv hx).const_add u₃).hasDerivWithinAt)
      (fun x _ y _ hxy ↦ inv_injective (by linarith))]
  have hpt : ∀ s ∈ ({0} : Set ℝ)ᶜ, ENNReal.ofReal |-(s ^ 2)⁻¹|
        * ENNReal.ofReal (|u₃ + s⁻¹ - u₁| ^ a₁ * |u₃ + s⁻¹ - u₂| ^ a₂ * |u₃ + s⁻¹ - u₃| ^ a₃)
      = ENNReal.ofReal (|u₃ - u₁| ^ a₁ * |u₃ - u₂| ^ a₂)
        * ENNReal.ofReal (|s - s₁| ^ a₁ * |s - s₂| ^ a₂) := by
    intro s hs
    have hs0 : s ≠ 0 := hs
    have hp : 0 < |s| := abs_pos.mpr hs0
    have e1 : |u₃ + s⁻¹ - u₁| = |s|⁻¹ * (|u₃ - u₁| * |s - s₁|) := by
      rw [← abs_inv, ← abs_mul, ← abs_mul]; congr 1; rw [hs₁]; field_simp; ring
    have e2 : |u₃ + s⁻¹ - u₂| = |s|⁻¹ * (|u₃ - u₂| * |s - s₂|) := by
      rw [← abs_inv, ← abs_mul, ← abs_mul]; congr 1; rw [hs₂]; field_simp; ring
    have e3 : |u₃ + s⁻¹ - u₃| = |s|⁻¹ := by rw [add_sub_cancel_left, abs_inv]
    have e4 : |-(s ^ 2)⁻¹| = (|s| ^ 2)⁻¹ := by
      rw [abs_neg, abs_inv, abs_pow]
    have n1 : 0 ≤ |u₃ - u₁| * |s - s₁| := by positivity
    have n2 : 0 ≤ |u₃ - u₂| * |s - s₂| := by positivity
    have ni : 0 ≤ |s|⁻¹ := by positivity
    rw [e1, e2, e3, e4, Real.mul_rpow ni n1, Real.mul_rpow ni n2,
      Real.mul_rpow p1.le (abs_nonneg _), Real.mul_rpow p2.le (abs_nonneg _),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hc := rpow_cancel hp hsum
    calc (|s| ^ 2)⁻¹ * (|s|⁻¹ ^ a₁ * (|u₃ - u₁| ^ a₁ * |s - s₁| ^ a₁)
            * (|s|⁻¹ ^ a₂ * (|u₃ - u₂| ^ a₂ * |s - s₂| ^ a₂)) * |s|⁻¹ ^ a₃)
        = ((|s| ^ 2)⁻¹ * (|s|⁻¹ ^ a₁ * |s|⁻¹ ^ a₂ * |s|⁻¹ ^ a₃))
            * (|u₃ - u₁| ^ a₁ * |u₃ - u₂| ^ a₂ * (|s - s₁| ^ a₁ * |s - s₂| ^ a₂)) := by ring
      _ = _ := by rw [hc]; ring
  rw [setLIntegral_congr_fun (measurableSet_singleton (0 : ℝ)).compl hpt,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_compl_singleton, two,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  -- the side of the triangle between the two images
  have hside : |s₁ - s₂| = |u₁ - u₂| * (|u₃ - u₁|⁻¹ * |u₃ - u₂|⁻¹) := by
    rw [abs_sub_comm u₁ u₂, ← abs_inv, ← abs_inv, ← abs_mul, ← abs_mul]
    congr 1
    rw [hs₁, hs₂]
    field_simp
    ring
  have e13 : |u₁ - u₃| = |u₃ - u₁| := abs_sub_comm _ _
  have e23 : |u₂ - u₃| = |u₃ - u₂| := abs_sub_comm _ _
  have hg : (-1 - a₁ - a₂ : ℝ) = 1 + a₃ := by linarith
  have hx : (1 + a₁ + a₂ : ℝ) = -1 - a₃ := by linarith
  rw [hside, hg, hx, e13, e23, Real.mul_rpow p12.le (by positivity),
    Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow p1.le, Real.inv_rpow p2.le,
    ← Real.rpow_neg p1.le, ← Real.rpow_neg p2.le]
  have q1 : |u₃ - u₁| ^ a₁ * |u₃ - u₁| ^ (-(-1 - a₃)) = |u₃ - u₁| ^ (-1 - a₂) := by
    rw [← Real.rpow_add p1]; congr 1; linarith
  have q2 : |u₃ - u₂| ^ a₂ * |u₃ - u₂| ^ (-(-1 - a₃)) = |u₃ - u₂| ^ (-1 - a₁) := by
    rw [← Real.rpow_add p2]; congr 1; linarith
  rw [← q1, ← q2]
  ring

/-! ## Part 5. Theorem G at the real place -/

private lemma ae_ne_real (c : ℝ) : ∀ᵐ t : ℝ, t ≠ c := by
  simp [ae_iff]

/-- The order of a fourfold integral of a measurable function with values in `[0, ∞]`: the last
variable to the front and the first to the third place. -/
private lemma lintegral_reorder (f : ℝ → ℝ → ℝ → ℝ → ℝ≥0∞)
    (hf : Measurable fun p : ℝ × ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2.1 p.2.2.2) :
    ∫⁻ x, ∫⁻ y, ∫⁻ z, ∫⁻ w, f x y z w = ∫⁻ w, ∫⁻ y, ∫⁻ x, ∫⁻ z, f x y z w := by
  -- `(z, w)` under `x, y`
  have s1 : ∀ x y, ∫⁻ z, ∫⁻ w, f x y z w = ∫⁻ w, ∫⁻ z, f x y z w := fun x y ↦
    lintegral_lintegral_swap
      (hf.comp (f := fun q : ℝ × ℝ ↦ (x, y, q.1, q.2)) (by fun_prop)).aemeasurable
  -- `(y, w)` under `x`
  have m2 : ∀ x, Measurable fun q : ℝ × ℝ ↦ ∫⁻ z, f x q.1 z q.2 := fun x ↦
    (hf.comp (f := fun r : (ℝ × ℝ) × ℝ ↦ (x, r.1.1, r.2, r.1.2))
      (by fun_prop)).lintegral_prod_right'
  have s2 : ∀ x, ∫⁻ y, ∫⁻ w, ∫⁻ z, f x y z w = ∫⁻ w, ∫⁻ y, ∫⁻ z, f x y z w := fun x ↦
    lintegral_lintegral_swap (f := fun y w ↦ ∫⁻ z, f x y z w) (m2 x).aemeasurable
  -- `(x, w)`
  have m3a : Measurable fun r : (ℝ × ℝ) × ℝ ↦ ∫⁻ z, f r.1.1 r.2 z r.1.2 :=
    (hf.comp (f := fun r : ((ℝ × ℝ) × ℝ) × ℝ ↦ (r.1.1.1, r.1.2, r.2, r.1.1.2))
      (by fun_prop)).lintegral_prod_right'
  have m3 : Measurable fun q : ℝ × ℝ ↦ ∫⁻ y, ∫⁻ z, f q.1 y z q.2 := m3a.lintegral_prod_right'
  have s3 : ∫⁻ x, ∫⁻ w, ∫⁻ y, ∫⁻ z, f x y z w = ∫⁻ w, ∫⁻ x, ∫⁻ y, ∫⁻ z, f x y z w :=
    lintegral_lintegral_swap (f := fun x w ↦ ∫⁻ y, ∫⁻ z, f x y z w) m3.aemeasurable
  -- `(x, y)` under `w`
  have m4 : ∀ w, Measurable fun q : ℝ × ℝ ↦ ∫⁻ z, f q.1 q.2 z w := fun w ↦
    (hf.comp (f := fun r : (ℝ × ℝ) × ℝ ↦ (r.1.1, r.1.2, r.2, w))
      (by fun_prop)).lintegral_prod_right'
  have s4 : ∀ w, ∫⁻ x, ∫⁻ y, ∫⁻ z, f x y z w = ∫⁻ y, ∫⁻ x, ∫⁻ z, f x y z w := fun w ↦
    lintegral_lintegral_swap (f := fun x y ↦ ∫⁻ z, f x y z w) (m4 w).aemeasurable
  calc ∫⁻ x, ∫⁻ y, ∫⁻ z, ∫⁻ w, f x y z w
      = ∫⁻ x, ∫⁻ y, ∫⁻ w, ∫⁻ z, f x y z w := by simp only [s1]
    _ = ∫⁻ x, ∫⁻ w, ∫⁻ y, ∫⁻ z, f x y z w := by simp only [s2]
    _ = ∫⁻ w, ∫⁻ x, ∫⁻ y, ∫⁻ z, f x y z w := s3
    _ = ∫⁻ w, ∫⁻ y, ∫⁻ x, ∫⁻ z, f x y z w := by simp only [s4]

/-- The integrand of six legs at the real place, in the gauge `(z₁, z₅, z₆) = (0, 1, ∞)`: the
integrand of `KampylePadicIntegrals.sixLegReal` with the absolute value of `ℝ` for the norm of
`ℚ_p`. -/
noncomputable def sixLegInf (e12 e13 e14 e25 e35 e45 e23 e24 e34 : ℝ) (q : ℝ × ℝ × ℝ) : ℝ :=
  |q.1| ^ e12 * |q.2.1| ^ e13 * |q.2.2| ^ e14 * |1 - q.1| ^ e25 * |1 - q.2.1| ^ e35
    * |1 - q.2.2| ^ e45 * |q.1 - q.2.1| ^ e23 * |q.1 - q.2.2| ^ e24 * |q.2.1 - q.2.2| ^ e34

lemma measurable_sixLegInf (e12 e13 e14 e25 e35 e45 e23 e24 e34 : ℝ) :
    Measurable (sixLegInf e12 e13 e14 e25 e35 e45 e23 e24 e34) := by
  unfold sixLegInf
  fun_prop

lemma sixLegInf_nonneg (e12 e13 e14 e25 e35 e45 e23 e24 e34 : ℝ) (q : ℝ × ℝ × ℝ) :
    0 ≤ sixLegInf e12 e13 e14 e25 e35 e45 e23 e24 e34 q := by
  unfold sixLegInf
  positivity

/-- The integrand after the triangle `(1, 2, 4)` is opened into a star at `w`. -/
private noncomputable def opened (A B C D δ : ℝ) (x y z w : ℝ) : ℝ :=
  |w| ^ (A + B) * |w - x| ^ (-1 - B) * |w - z| ^ (-1 - A) * |1 - x| ^ (-1 + B - D)
    * |1 - y| ^ (-2 - A - 2 * B - C + D - δ) * |x - y| ^ D * |y - z| ^ (A + B - D + δ)

private lemma measurable_opened (A B C D δ : ℝ) :
    Measurable fun p : ℝ × ℝ × ℝ × ℝ ↦
      ENNReal.ofReal (opened A B C D δ p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  unfold opened
  fun_prop

private lemma lintegral_ofReal_mul_const {T : ℝ → ℝ} (hT : ∀ t, 0 ≤ T t) (R : ℝ) :
    ∫⁻ t, ENNReal.ofReal (T t * R) = (∫⁻ t, ENNReal.ofReal (T t)) * ENNReal.ofReal R := by
  simp only [ENNReal.ofReal_mul (hT _)]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]

/-- The opening: the integral over `w` of the opened integrand is the integrand of six legs times
the three gamma factors of the star. -/
private lemma step_open (A B C D δ : ℝ) (hA : A < 0) (hB : B < 0) (hAB : -1 < A + B)
    {x z : ℝ} (hx : x ≠ 0) (hz : z ≠ 0) (hxz : x ≠ z) (y : ℝ) :
    ∫⁻ w, ENNReal.ofReal (opened A B C D δ x y z w)
      = ENNReal.ofReal (gammaInf (1 + A + B) * gammaInf (-B) * gammaInf (-A))
        * ENNReal.ofReal (sixLegInf A 0 B (-1 + B - D) (-2 - A - 2 * B - C + D - δ) 0 D
            (-1 - A - B) (A + B - D + δ) (x, y, z)) := by
  have three := lintegral_three_centres (a₁ := A + B) (a₂ := -1 - B) (a₃ := -1 - A) (u₁ := 0)
    (u₂ := x) (u₃ := z) hAB (by linarith) (by linarith) (by ring) (Ne.symm hx) (Ne.symm hz) hxz
  have e1 : (1 + (A + B) : ℝ) = 1 + A + B := by ring
  have e2 : (1 + (-1 - B) : ℝ) = -B := by ring
  have e3 : (1 + (-1 - A) : ℝ) = -A := by ring
  have e4 : (-1 - (-1 - A) : ℝ) = A := by ring
  have e5 : (-1 - (-1 - B) : ℝ) = B := by ring
  have e6 : (-1 - (A + B) : ℝ) = -1 - A - B := by ring
  simp only [sub_zero, zero_sub, abs_neg] at three
  rw [e1, e2, e3, e4, e5, e6] at three
  have hT : ∀ w : ℝ, 0 ≤ |w| ^ (A + B) * |w - x| ^ (-1 - B) * |w - z| ^ (-1 - A) :=
    fun w ↦ by positivity
  have hpt : ∀ w : ℝ, opened A B C D δ x y z w
      = |w| ^ (A + B) * |w - x| ^ (-1 - B) * |w - z| ^ (-1 - A)
        * (|1 - x| ^ (-1 + B - D) * |1 - y| ^ (-2 - A - 2 * B - C + D - δ) * |x - y| ^ D
          * |y - z| ^ (A + B - D + δ)) := fun w ↦ by
    unfold opened
    ring
  simp only [hpt]
  rw [lintegral_ofReal_mul_const hT, three, ← ENNReal.ofReal_mul' (by positivity),
    ← ENNReal.ofReal_mul' (sixLegInf_nonneg _ _ _ _ _ _ _ _ _ _)]
  congr 1
  simp only [sixLegInf, Real.rpow_zero]
  ring

/-- The integral over `z`: two centres `w`, `y`. -/
private lemma step_z (A B C D δ : ℝ) (hA : A < 0) (h5 : 0 < 1 + A + B - D + δ)
    (h6 : 0 < D - B - δ) {w y : ℝ} (hwy : w ≠ y) (x : ℝ) :
    ∫⁻ z, ENNReal.ofReal (opened A B C D δ x y z w)
      = ENNReal.ofReal (gammaInf (-A) * gammaInf (1 + A + B - D + δ) * gammaInf (D - B - δ)
          * (|w| ^ (A + B) * |w - x| ^ (-1 - B) * |1 - x| ^ (-1 + B - D)
            * |1 - y| ^ (-2 - A - 2 * B - C + D - δ) * |x - y| ^ D * |w - y| ^ (B - D + δ))) := by
  have two := lintegral_two_centres (a := -1 - A) (b := A + B - D + δ) (u := w) (v := y)
    (by linarith) (by linarith) (by linarith) hwy
  have e1 : (1 + (-1 - A) : ℝ) = -A := by ring
  have e2 : (1 + (A + B - D + δ) : ℝ) = 1 + A + B - D + δ := by ring
  have e3 : (-1 - (-1 - A) - (A + B - D + δ) : ℝ) = D - B - δ := by ring
  have e4 : (1 + (-1 - A) + (A + B - D + δ) : ℝ) = B - D + δ := by ring
  rw [e4, e3, e1, e2] at two
  have hT : ∀ z : ℝ, 0 ≤ |z - w| ^ (-1 - A) * |z - y| ^ (A + B - D + δ) := fun z ↦ by positivity
  have hpt : ∀ z : ℝ, opened A B C D δ x y z w
      = |z - w| ^ (-1 - A) * |z - y| ^ (A + B - D + δ)
        * (|w| ^ (A + B) * |w - x| ^ (-1 - B) * |1 - x| ^ (-1 + B - D)
          * |1 - y| ^ (-2 - A - 2 * B - C + D - δ) * |x - y| ^ D) := fun z ↦ by
    unfold opened
    rw [abs_sub_comm w z, abs_sub_comm y z]
    ring
  simp only [hpt]
  rw [lintegral_ofReal_mul_const hT, two, ← ENNReal.ofReal_mul' (by positivity)]
  congr 1
  ring

/-- The integral over `x`: the star of the three centres `w`, `1`, `y`. -/
private lemma step_x (A B C D δ : ℝ) (hB : B < 0) (h3 : 0 < 1 + D) (h4 : 0 < B - D) {G : ℝ}
    (hG : 0 ≤ G) {w y : ℝ} (hw1 : w ≠ 1) (hwy : w ≠ y) (hy1 : y ≠ 1) :
    ∫⁻ x, ENNReal.ofReal (G * (|w| ^ (A + B) * |w - x| ^ (-1 - B) * |1 - x| ^ (-1 + B - D)
        * |1 - y| ^ (-2 - A - 2 * B - C + D - δ) * |x - y| ^ D * |w - y| ^ (B - D + δ)))
      = ENNReal.ofReal (gammaInf (-B) * gammaInf (B - D) * gammaInf (1 + D) * G
          * (|w| ^ (A + B) * |w - 1| ^ (-1 - D) * |w - y| ^ δ
            * |1 - y| ^ (-2 - A - B - C + D - δ))) := by
  have three := lintegral_three_centres (a₁ := -1 - B) (a₂ := -1 + B - D) (a₃ := D) (u₁ := w)
    (u₂ := 1) (u₃ := y) (by linarith) (by linarith) (by linarith) (by ring) hw1 hwy
    (Ne.symm hy1)
  have e1 : (1 + (-1 - B) : ℝ) = -B := by ring
  have e2 : (1 + (-1 + B - D) : ℝ) = B - D := by ring
  have e3 : (-1 - (-1 + B - D) : ℝ) = D - B := by ring
  have e4 : (-1 - (-1 - B) : ℝ) = B := by ring
  rw [e1, e2, e3, e4] at three
  have pwy : 0 < |w - y| := abs_pos.mpr (sub_ne_zero.mpr hwy)
  have p1y : 0 < |1 - y| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hy1))
  have q1 : |w - y| ^ δ = |w - y| ^ (D - B) * |w - y| ^ (B - D + δ) := by
    rw [← Real.rpow_add pwy]; congr 1; ring
  have q2 : |1 - y| ^ (-2 - A - B - C + D - δ)
      = |1 - y| ^ B * |1 - y| ^ (-2 - A - 2 * B - C + D - δ) := by
    rw [← Real.rpow_add p1y]; congr 1; ring
  have hT : ∀ x : ℝ, 0 ≤ |x - w| ^ (-1 - B) * |x - 1| ^ (-1 + B - D) * |x - y| ^ D :=
    fun x ↦ by positivity
  have hpt : ∀ x : ℝ, G * (|w| ^ (A + B) * |w - x| ^ (-1 - B) * |1 - x| ^ (-1 + B - D)
        * |1 - y| ^ (-2 - A - 2 * B - C + D - δ) * |x - y| ^ D * |w - y| ^ (B - D + δ))
      = |x - w| ^ (-1 - B) * |x - 1| ^ (-1 + B - D) * |x - y| ^ D
        * (G * (|w| ^ (A + B) * |1 - y| ^ (-2 - A - 2 * B - C + D - δ)
          * |w - y| ^ (B - D + δ))) := fun x ↦ by
    rw [abs_sub_comm w x, abs_sub_comm 1 x]
    ring
  simp only [hpt]
  rw [lintegral_ofReal_mul_const hT, three, ← ENNReal.ofReal_mul' (by positivity), q1, q2]
  congr 1
  ring

/-- The integral over `y`: two centres `w`, `1`. -/
private lemma step_y (A B C D δ : ℝ) (h7 : 0 < 1 + A + B + C - D)
    (h8 : 0 < -1 - A - B - C + D - δ) (h9 : 0 < 1 + δ) {G : ℝ} (hG : 0 ≤ G) {w : ℝ}
    (hw1 : w ≠ 1) :
    ∫⁻ y, ENNReal.ofReal (G * (|w| ^ (A + B) * |w - 1| ^ (-1 - D) * |w - y| ^ δ
        * |1 - y| ^ (-2 - A - B - C + D - δ)))
      = ENNReal.ofReal (gammaInf (1 + δ) * gammaInf (-1 - A - B - C + D - δ)
          * gammaInf (1 + A + B + C - D) * G
          * (|w| ^ (A + B) * |w - 1| ^ (-2 - A - B - C))) := by
  have two := lintegral_two_centres (a := δ) (b := -2 - A - B - C + D - δ) (u := w) (v := 1)
    (by linarith) (by linarith) (by linarith) hw1
  have e1 : (1 + (-2 - A - B - C + D - δ) : ℝ) = -1 - A - B - C + D - δ := by ring
  have e2 : (-1 - δ - (-2 - A - B - C + D - δ) : ℝ) = 1 + A + B + C - D := by ring
  have e3 : (1 + δ + (-2 - A - B - C + D - δ) : ℝ) = -1 - A - B - C + D := by ring
  rw [e1, e2, e3] at two
  have pw1 : 0 < |w - 1| := abs_pos.mpr (sub_ne_zero.mpr hw1)
  have q1 : |w - 1| ^ (-2 - A - B - C) = |w - 1| ^ (-1 - D) * |w - 1| ^ (-1 - A - B - C + D) := by
    rw [← Real.rpow_add pw1]; congr 1; ring
  have hT : ∀ y : ℝ, 0 ≤ |y - w| ^ δ * |y - 1| ^ (-2 - A - B - C + D - δ) :=
    fun y ↦ by positivity
  have hpt : ∀ y : ℝ, G * (|w| ^ (A + B) * |w - 1| ^ (-1 - D) * |w - y| ^ δ
        * |1 - y| ^ (-2 - A - B - C + D - δ))
      = |y - w| ^ δ * |y - 1| ^ (-2 - A - B - C + D - δ)
        * (G * (|w| ^ (A + B) * |w - 1| ^ (-1 - D))) := fun y ↦ by
    rw [abs_sub_comm w y, abs_sub_comm 1 y]
    ring
  simp only [hpt]
  rw [lintegral_ofReal_mul_const hT, two, ← ENNReal.ofReal_mul' (by positivity), q1]
  congr 1
  ring

/-- The integral over `w`: two centres `0`, `1`. -/
private lemma step_w (A B C : ℝ) (hAB : -1 < A + B) (h1 : 0 < 1 + C) (h2 : 0 < -1 - A - B - C)
    {G : ℝ} (hG : 0 ≤ G) :
    ∫⁻ w, ENNReal.ofReal (G * (|w| ^ (A + B) * |w - 1| ^ (-2 - A - B - C)))
      = ENNReal.ofReal (gammaInf (1 + A + B) * gammaInf (-1 - A - B - C) * gammaInf (1 + C)
          * G) := by
  have two := lintegral_two_centres (a := A + B) (b := -2 - A - B - C) (u := 0) (v := 1)
    hAB (by linarith) (by linarith) zero_ne_one
  have e1 : (1 + (A + B) : ℝ) = 1 + A + B := by ring
  have e2 : (1 + (-2 - A - B - C) : ℝ) = -1 - A - B - C := by ring
  have e3 : (-1 - (A + B) - (-2 - A - B - C) : ℝ) = 1 + C := by ring
  simp only [sub_zero, zero_sub, abs_neg, abs_one, Real.one_rpow, mul_one] at two
  rw [e1, e2, e3] at two
  have hT : ∀ w : ℝ, 0 ≤ |w| ^ (A + B) * |w - 1| ^ (-2 - A - B - C) := fun w ↦ by positivity
  have hpt : ∀ w : ℝ, G * (|w| ^ (A + B) * |w - 1| ^ (-2 - A - B - C))
      = |w| ^ (A + B) * |w - 1| ^ (-2 - A - B - C) * G := fun w ↦ by ring
  simp only [hpt]
  rw [lintegral_ofReal_mul_const hT, two, ← ENNReal.ofReal_mul' hG]

/-- THEOREM G AT THE REAL PLACE, IN `[0, ∞]`. On the family `G`, where the triangle `(1, 2, 4)`
can be opened (`A < 0`, `B < 0`, `A + B > -1`) and the nine arguments are positive, the iterated
integral over `ℝ` three times of the integrand of six legs is the product of the nine gamma
factors of the real place. -/
theorem lintegral_theorem_G_real (A B C D δ : ℝ) (hA : A < 0) (hB : B < 0) (hAB : -1 < A + B)
    (h1 : 0 < 1 + C) (h2 : 0 < -1 - A - B - C) (h3 : 0 < 1 + D) (h4 : 0 < B - D)
    (h5 : 0 < 1 + A + B - D + δ) (h6 : 0 < D - B - δ) (h7 : 0 < 1 + A + B + C - D)
    (h8 : 0 < -1 - A - B - C + D - δ) (h9 : 0 < 1 + δ) :
    ∫⁻ x : ℝ, ∫⁻ y : ℝ, ∫⁻ z : ℝ, ENNReal.ofReal
        (sixLegInf A 0 B (-1 + B - D) (-2 - A - 2 * B - C + D - δ) 0 D (-1 - A - B) (A + B - D +
          δ) (x, y, z))
      = ENNReal.ofReal
        (gammaInf (1 + C) * gammaInf (-1 - A - B - C) * gammaInf (1 + D) * gammaInf (B - D) *
          gammaInf (1 + A + B - D + δ) * gammaInf (D - B - δ) * gammaInf (1 + A + B + C - D) *
          gammaInf (-1 - A - B - C + D - δ) * gammaInf (1 + δ)) := by
  have pA : 0 < gammaInf (-A) := gammaInf_pos (by linarith) (by linarith)
  have pB : 0 < gammaInf (-B) := gammaInf_pos (by linarith) (by linarith)
  have pAB : 0 < gammaInf (1 + A + B) := gammaInf_pos (by linarith) (by linarith)
  have p1 : 0 < gammaInf (1 + C) := gammaInf_pos h1 (by linarith)
  have p2 : 0 < gammaInf (-1 - A - B - C) := gammaInf_pos h2 (by linarith)
  have p3 : 0 < gammaInf (1 + D) := gammaInf_pos h3 (by linarith)
  have p4 : 0 < gammaInf (B - D) := gammaInf_pos h4 (by linarith)
  have p5 : 0 < gammaInf (1 + A + B - D + δ) := gammaInf_pos h5 (by linarith)
  have p6 : 0 < gammaInf (D - B - δ) := gammaInf_pos h6 (by linarith)
  have p7 : 0 < gammaInf (1 + A + B + C - D) := gammaInf_pos h7 (by linarith)
  have p8 : 0 < gammaInf (-1 - A - B - C + D - δ) := gammaInf_pos h8 (by linarith)
  have p9 : 0 < gammaInf (1 + δ) := gammaInf_pos h9 (by linarith)
  have hc : 0 < gammaInf (1 + A + B) * gammaInf (-B) * gammaInf (-A) := by positivity
  have hG2 : 0 ≤ gammaInf (-A) * gammaInf (1 + A + B - D + δ) * gammaInf (D - B - δ) := by
    positivity
  have hG1 : 0 ≤
      gammaInf (-B) * gammaInf (B - D) * gammaInf (1 + D) * (gammaInf (-A) * gammaInf (1 + A + B
        - D + δ) * gammaInf (D - B - δ)) := by positivity
  have hG3 : 0 ≤
      gammaInf (1 + δ) * gammaInf (-1 - A - B - C + D - δ) * gammaInf (1 + A + B + C - D) *
        (gammaInf (-B) * gammaInf (B - D) * gammaInf (1 + D) * (gammaInf (-A) * gammaInf (1 + A +
        B - D + δ) * gammaInf (D - B - δ))) := by positivity
  -- the triangle opened: a fourth integral, over `w`
  have hopen : ∫⁻ x, ∫⁻ y, ∫⁻ z, ∫⁻ w, ENNReal.ofReal (opened A B C D δ x y z w)
      = ENNReal.ofReal (gammaInf (1 + A + B) * gammaInf (-B) * gammaInf (-A))
        * ∫⁻ x, ∫⁻ y, ∫⁻ z, ENNReal.ofReal
            (sixLegInf A 0 B (-1 + B - D) (-2 - A - 2 * B - C + D - δ) 0 D (-1 - A - B) (A + B -
              D + δ) (x, y, z)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_ne_real 0] with x hx
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun y ↦ ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_ne_real 0, ae_ne_real x] with z hz hzx
    exact step_open A B C D δ hA hB hAB hx hz (Ne.symm hzx) y
  -- the four integrals, `z`, `x`, `y`, `w`
  have hcomp : ∫⁻ w, ∫⁻ y, ∫⁻ x, ∫⁻ z, ENNReal.ofReal (opened A B C D δ x y z w)
      = ENNReal.ofReal ((gammaInf (1 + A + B) * gammaInf (-B) * gammaInf (-A))
        * (gammaInf (1 + C) * gammaInf (-1 - A - B - C) * gammaInf (1 + D)
          * gammaInf (B - D) * gammaInf (1 + A + B - D + δ)
          * gammaInf (D - B - δ) * gammaInf (1 + A + B + C - D)
          * gammaInf (-1 - A - B - C + D - δ) * gammaInf (1 + δ))) := by
    calc ∫⁻ w, ∫⁻ y, ∫⁻ x, ∫⁻ z, ENNReal.ofReal (opened A B C D δ x y z w)
        = ∫⁻ w, ∫⁻ y, ∫⁻ x, ENNReal.ofReal
            (gammaInf (-A) * gammaInf (1 + A + B - D + δ) * gammaInf (D - B - δ) * (|w| ^ (A + B)
              * |w - x| ^ (-1 - B) * |1 - x| ^ (-1 + B - D) * |1 - y| ^ (-2 - A - 2 * B - C + D -
              δ) * |x - y| ^ D * |w - y| ^ (B - D + δ))) := by
          refine lintegral_congr fun w ↦ lintegral_congr_ae ?_
          filter_upwards [ae_ne_real w] with y hy
          exact lintegral_congr fun x ↦ step_z A B C D δ hA h5 h6 (Ne.symm hy) x
      _ = ∫⁻ w, ∫⁻ y, ENNReal.ofReal
            (gammaInf (-B) * gammaInf (B - D) * gammaInf (1 + D) * (gammaInf (-A) * gammaInf (1 +
              A + B - D + δ) * gammaInf (D - B - δ)) * (|w| ^ (A + B) * |w - 1| ^ (-1 - D) * |w -
              y| ^ δ * |1 - y| ^ (-2 - A - B - C + D - δ))) := by
          refine lintegral_congr_ae ?_
          filter_upwards [ae_ne_real 1] with w hw
          refine lintegral_congr_ae ?_
          filter_upwards [ae_ne_real w, ae_ne_real 1] with y hyw hy1
          exact step_x A B C D δ hB h3 h4 hG2 hw (Ne.symm hyw) hy1
      _ = ∫⁻ w, ENNReal.ofReal
            (gammaInf (1 + δ) * gammaInf (-1 - A - B - C + D - δ) * gammaInf (1 + A + B + C - D)
              * (gammaInf (-B) * gammaInf (B - D) * gammaInf (1 + D) * (gammaInf (-A) * gammaInf
              (1 + A + B - D + δ) * gammaInf (D - B - δ))) * (|w| ^ (A + B) * |w - 1| ^ (-2 - A -
              B - C))) := by
          refine lintegral_congr_ae ?_
          filter_upwards [ae_ne_real 1] with w hw
          exact step_y A B C D δ h7 h8 h9 hG1 hw
      _ = ENNReal.ofReal
            (gammaInf (1 + A + B) * gammaInf (-1 - A - B - C) * gammaInf (1 + C) * (gammaInf (1 +
              δ) * gammaInf (-1 - A - B - C + D - δ) * gammaInf (1 + A + B + C - D) * (gammaInf
              (-B) * gammaInf (B - D) * gammaInf (1 + D) * (gammaInf (-A) * gammaInf (1 + A + B -
              D + δ) * gammaInf (D - B - δ))))) :=
          step_w A B C hAB h1 h2 hG3
      _ = _ := by congr 1; ring
  have hre := lintegral_reorder (fun x y z w ↦ ENNReal.ofReal (opened A B C D δ x y z w))
    (measurable_opened A B C D δ)
  rw [hopen, hcomp, ENNReal.ofReal_mul hc.le] at hre
  exact (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top).mp hre

/-! ## Part 6. The Bochner integral, the limit at the zero family, and Tate's reciprocity -/

/-- The product of the nine gamma factors of the real place on the family `G`. -/
noncomputable def nineGammaInf (A B C D δ : ℝ) : ℝ :=
  gammaInf (1 + C) * gammaInf (-1 - A - B - C) * gammaInf (1 + D) * gammaInf (B - D)
    * gammaInf (1 + A + B - D + δ) * gammaInf (D - B - δ) * gammaInf (1 + A + B + C - D)
    * gammaInf (-1 - A - B - C + D - δ) * gammaInf (1 + δ)

/-- The part of the family `G` on which the real integral is computed: the triangle `(1, 2, 4)`
can be opened and the nine arguments are positive. -/
def RealDomain (A B C D δ : ℝ) : Prop :=
  A < 0 ∧ B < 0 ∧ -1 < A + B ∧ 0 < 1 + C ∧ 0 < -1 - A - B - C ∧ 0 < 1 + D ∧ 0 < B - D
    ∧ 0 < 1 + A + B - D + δ ∧ 0 < D - B - δ ∧ 0 < 1 + A + B + C - D
    ∧ 0 < -1 - A - B - C + D - δ ∧ 0 < 1 + δ

/-- The domain is not empty: the point of `theoremG_convergence_witness`. -/
theorem realDomain_witness : RealDomain (-1 / 2) (-1 / 5) (-1 / 2) (-3 / 5) (-1 / 2) := by
  unfold RealDomain; norm_num

theorem nineGammaInf_nonneg {A B C D δ : ℝ} (h : RealDomain A B C D δ) :
    0 ≤ nineGammaInf A B C D δ := by
  obtain ⟨hA, hB, hAB, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have p1 := gammaInf_pos h1 (by linarith)
  have p2 := gammaInf_pos h2 (by linarith)
  have p3 := gammaInf_pos h3 (by linarith)
  have p4 := gammaInf_pos h4 (by linarith)
  have p5 := gammaInf_pos h5 (by linarith)
  have p6 := gammaInf_pos h6 (by linarith)
  have p7 := gammaInf_pos h7 (by linarith)
  have p8 := gammaInf_pos h8 (by linarith)
  have p9 := gammaInf_pos h9 (by linarith)
  unfold nineGammaInf
  positivity

private lemma lintegral_sixLegInf_prod (e12 e13 e14 e25 e35 e45 e23 e24 e34 : ℝ) :
    ∫⁻ q : ℝ × ℝ × ℝ, ENNReal.ofReal (sixLegInf e12 e13 e14 e25 e35 e45 e23 e24 e34 q)
      = ∫⁻ x : ℝ, ∫⁻ y : ℝ, ∫⁻ z : ℝ,
          ENNReal.ofReal (sixLegInf e12 e13 e14 e25 e35 e45 e23 e24 e34 (x, y, z)) := by
  have hm : Measurable fun q : ℝ × ℝ × ℝ ↦
      ENNReal.ofReal (sixLegInf e12 e13 e14 e25 e35 e45 e23 e24 e34 q) :=
    (measurable_sixLegInf _ _ _ _ _ _ _ _ _).ennreal_ofReal
  rw [Measure.volume_eq_prod, lintegral_prod _ hm.aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  rw [Measure.volume_eq_prod]
  exact lintegral_prod (fun p : ℝ × ℝ ↦ ENNReal.ofReal
    (sixLegInf e12 e13 e14 e25 e35 e45 e23 e24 e34 (x, p)))
    (hm.comp measurable_prodMk_left).aemeasurable

/-- THEOREM G AT THE REAL PLACE, AS A BOCHNER INTEGRAL. On `RealDomain` the integrand of six legs
is integrable on `ℝ × ℝ × ℝ` and its integral is the product of the nine gamma factors. -/
theorem integrable_sixLegInf_G {A B C D δ : ℝ} (h : RealDomain A B C D δ) :
    Integrable (sixLegInf A 0 B (-1 + B - D) (-2 - A - 2 * B - C + D - δ) 0 D (-1 - A - B)
      (A + B - D + δ)) := by
  obtain ⟨hA, hB, hAB, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨(measurable_sixLegInf _ _ _ _ _ _ _ _ _).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (sixLegInf_nonneg _ _ _ _ _ _ _ _ _)),
    lintegral_sixLegInf_prod,
    lintegral_theorem_G_real A B C D δ hA hB hAB h1 h2 h3 h4 h5 h6 h7 h8 h9]
  exact ENNReal.ofReal_lt_top

theorem integral_theorem_G_real {A B C D δ : ℝ} (h : RealDomain A B C D δ) :
    ∫ q : ℝ × ℝ × ℝ, sixLegInf A 0 B (-1 + B - D) (-2 - A - 2 * B - C + D - δ) 0 D
        (-1 - A - B) (A + B - D + δ) q = nineGammaInf A B C D δ := by
  have hnn := nineGammaInf_nonneg h
  obtain ⟨hA, hB, hAB, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (sixLegInf_nonneg _ _ _ _ _ _ _ _ _))
      (measurable_sixLegInf _ _ _ _ _ _ _ _ _).aestronglyMeasurable,
    lintegral_sixLegInf_prod,
    lintegral_theorem_G_real A B C D δ hA hB hAB h1 h2 h3 h4 h5 h6 h7 h8 h9]
  exact ENNReal.toReal_ofReal hnn

/-- `gammaInf` is continuous at every positive argument. -/
theorem continuousAt_gammaInf {s : ℝ} (hs : 0 < s) : ContinuousAt gammaInf s := by
  unfold gammaInf
  have hG : ContinuousAt Real.Gamma s :=
    (Real.differentiableAt_Gamma fun m h ↦ by
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith).continuousAt
  have hp : ContinuousAt (fun t : ℝ ↦ (2 * π) ^ (-t)) s :=
    (Real.continuousAt_const_rpow (by positivity)).comp continuousAt_neg
  have hcos : ContinuousAt (fun t : ℝ ↦ Real.cos (π * t / 2)) s := by fun_prop
  exact ((continuousAt_const.mul hp).mul hG).mul hcos

theorem gammaInf_one : gammaInf 1 = 0 := by
  unfold gammaInf
  rw [mul_one, Real.cos_pi_div_two, mul_zero]

/-- THE ZERO FAMILY `F` AT THE REAL PLACE. With the other four parameters fixed so that the domain
holds at `δ = 0` but for its last condition, the real integral of six legs tends to `0` as
`δ → 0` from below. -/
theorem tendsto_integral_theorem_G_real_zero {A B C D : ℝ} (hA : A < 0) (hB : B < 0)
    (hAB : -1 < A + B) (h1 : 0 < 1 + C) (h2 : 0 < -1 - A - B - C) (h3 : 0 < 1 + D)
    (h4 : 0 < B - D) (h5 : 0 < 1 + A + B - D) (h6 : 0 < D - B) (h7 : 0 < 1 + A + B + C - D)
    (h8 : 0 < -1 - A - B - C + D) :
    Filter.Tendsto (fun δ : ℝ ↦ ∫ q : ℝ × ℝ × ℝ, sixLegInf A 0 B (-1 + B - D)
        (-2 - A - 2 * B - C + D - δ) 0 D (-1 - A - B) (A + B - D + δ) q)
      (nhdsWithin 0 (Iio 0)) (nhds 0) := by
  -- the value of the nine at `δ = 0` is zero, and the nine are continuous there
  have a5 : (0 : ℝ) < 1 + A + B - D + 0 := by rw [add_zero]; exact h5
  have a8 : (0 : ℝ) < -1 - A - B - C + D - 0 := by rw [sub_zero]; exact h8
  have hcont : ContinuousAt (fun δ : ℝ ↦ nineGammaInf A B C D δ) 0 := by
    unfold nineGammaInf
    have c5 : ContinuousAt (fun δ : ℝ ↦ gammaInf (1 + A + B - D + δ)) 0 :=
      ContinuousAt.comp (g := gammaInf) (continuousAt_gammaInf a5)
        (by fun_prop)
    have c6 : ContinuousAt (fun δ : ℝ ↦ gammaInf (D - B - δ)) 0 :=
      ContinuousAt.comp (g := gammaInf) (continuousAt_gammaInf (by linarith)) (by fun_prop)
    have c8 : ContinuousAt (fun δ : ℝ ↦ gammaInf (-1 - A - B - C + D - δ)) 0 :=
      ContinuousAt.comp (g := gammaInf) (continuousAt_gammaInf a8) (by fun_prop)
    have c9 : ContinuousAt (fun δ : ℝ ↦ gammaInf (1 + δ)) 0 :=
      ContinuousAt.comp (g := gammaInf) (continuousAt_gammaInf (by linarith)) (by fun_prop)
    exact ((((((((continuousAt_const.mul continuousAt_const).mul continuousAt_const).mul
      continuousAt_const).mul c5).mul c6).mul continuousAt_const).mul c8).mul c9)
  have hzero : nineGammaInf A B C D 0 = 0 := by
    unfold nineGammaInf
    simp only [add_zero, gammaInf_one, mul_zero]
  have hlim : Filter.Tendsto (fun δ : ℝ ↦ nineGammaInf A B C D δ) (nhdsWithin 0 (Iio 0))
      (nhds 0) := by
    have := hcont.tendsto
    rw [hzero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  have hev : ∀ᶠ δ : ℝ in nhdsWithin 0 (Iio 0), RealDomain A B C D δ := by
    have hopen : ∀ᶠ δ : ℝ in nhds 0,
        0 < 1 + A + B - D + δ ∧ 0 < D - B - δ ∧ 0 < -1 - A - B - C + D - δ ∧ 0 < 1 + δ := by
      have e5 : ∀ᶠ δ : ℝ in nhds 0, 0 < 1 + A + B - D + δ :=
        (show ContinuousAt (fun δ : ℝ ↦ 1 + A + B - D + δ) 0 by fun_prop).eventually
          (lt_mem_nhds a5)
      have e6 : ∀ᶠ δ : ℝ in nhds 0, 0 < D - B - δ :=
        (show ContinuousAt (fun δ : ℝ ↦ D - B - δ) 0 by fun_prop).eventually
          (lt_mem_nhds (by linarith))
      have e8 : ∀ᶠ δ : ℝ in nhds 0, 0 < -1 - A - B - C + D - δ :=
        (show ContinuousAt (fun δ : ℝ ↦ -1 - A - B - C + D - δ) 0 by fun_prop).eventually
          (lt_mem_nhds a8)
      have e9 : ∀ᶠ δ : ℝ in nhds 0, 0 < 1 + δ :=
        (show ContinuousAt (fun δ : ℝ ↦ 1 + δ) 0 by fun_prop).eventually
          (lt_mem_nhds (by linarith))
      filter_upwards [e5, e6, e8, e9] with δ a b c d using ⟨a, b, c, d⟩
    filter_upwards [nhdsWithin_le_nhds hopen] with δ hδ
    exact ⟨hA, hB, hAB, h1, h2, h3, h4, hδ.1, hδ.2.1, h7, hδ.2.2.1, hδ.2.2.2⟩
  filter_upwards [hev] with δ hδ
  exact (integral_theorem_G_real hδ).symm

/-! ## Part 7. Tate's reciprocity: the real gamma factor against the zeta function -/

/-- `Γ_∞(s) ζ(s) = ζ(1 - s)`: the functional equation, with the library's `gammaReal`. -/
theorem gammaReal_mul_riemannZeta {s : ℂ} (hs : ∀ n : ℕ, s ≠ -n) (hs1 : s ≠ 1) :
    gammaReal s * riemannZeta s = riemannZeta (1 - s) := by
  have hodd : ∀ n : ℕ, s ≠ -(2 * n + 1) := fun n h ↦ hs (2 * n + 1) (by rw [h]; push_cast; ring)
  rw [riemannZeta_one_sub hs hs1, gammaReal_eq_Gammaℝ_div,
    Complex.Gammaℝ_div_Gammaℝ_one_sub hodd, Complex.Gammaℂ_def]

/-- The same at a real argument between `0` and `1`. -/
theorem gammaInf_mul_riemannZeta {s : ℝ} (h0 : 0 < s) (h1 : s < 1) :
    (gammaInf s : ℂ) * riemannZeta s = riemannZeta (1 - s) := by
  have hneg : ∀ n : ℕ, s ≠ -(2 * n + 1) := fun n h ↦ by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  rw [← gammaReal_ofReal hneg]
  refine gammaReal_mul_riemannZeta (fun n h ↦ ?_) (fun h ↦ ?_)
  · have h' : s = -(n : ℝ) := by exact_mod_cast h
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  · have h' : s = 1 := by exact_mod_cast h
    linarith

/-- THE TWO HALVES OF THE PRODUCT OVER THE PRIMES. The gamma factor of a prime is the quotient of
the factor of `1 / ζ(1 - s)` by the factor of `1 / ζ(s)`; the product of the second converges to
`ζ(s)` for `Re s > 1`, that of the first to `ζ(1 - s)` for `Re s < 0`; no `s` is in both. -/
theorem euler_halves :
    (∀ (p : Nat.Primes) (s : ℂ), gammaFiniteC (p : ℕ) s
        = (1 - ((p : ℕ) : ℂ) ^ (s - 1)) / (1 - ((p : ℕ) : ℂ) ^ (-s))) ∧
      (∀ s : ℂ, 1 < s.re → ∏' p : Nat.Primes, (1 - ((p : ℕ) : ℂ) ^ (-s))⁻¹ = riemannZeta s) ∧
      (∀ s : ℂ, s.re < 0 →
        ∏' p : Nat.Primes, (1 - ((p : ℕ) : ℂ) ^ (s - 1))⁻¹ = riemannZeta (1 - s)) ∧
      ∀ s : ℂ, ¬ (1 < s.re ∧ s.re < 0) := by
  refine ⟨fun p s ↦ ?_, fun s hs ↦ riemannZeta_eulerProduct_tprod hs, fun s hs ↦ ?_,
    fun s h ↦ by linarith [h.1, h.2]⟩
  · simp [gammaFiniteC]
  · have h := riemannZeta_eulerProduct_tprod (s := 1 - s)
      (by rw [Complex.sub_re, Complex.one_re]; linarith)
    simpa only [neg_sub] using h

/-- The nine arguments of Theorem G. -/
def nineArgs (A B C D δ : ℝ) : Fin 9 → ℝ :=
  ![1 + C, -1 - A - B - C, 1 + D, B - D, 1 + A + B - D + δ, D - B - δ, 1 + A + B + C - D,
    -1 - A - B - C + D - δ, 1 + δ]

theorem nineGammaInf_eq_prod (A B C D δ : ℝ) :
    nineGammaInf A B C D δ = ∏ k : Fin 9, gammaInf (nineArgs A B C D δ k) := by
  simp [nineGammaInf, nineArgs, Fin.prod_univ_succ]
  ring

/-- The nine arguments sum to three. -/
theorem sum_nineArgs (A B C D δ : ℝ) : ∑ k : Fin 9, nineArgs A B C D δ k = 3 := by
  simp [nineArgs, Fin.sum_univ_succ]
  ring

theorem nineArgs_mem_Ioo {A B C D δ : ℝ} (h : RealDomain A B C D δ) (k : Fin 9) :
    0 < nineArgs A B C D δ k ∧ nineArgs A B C D δ k < 1 := by
  obtain ⟨hA, hB, hAB, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  fin_cases k <;> simp [nineArgs] <;> constructor <;> linarith

/-- SIX LEGS ACROSS THE PLACES, IN TATE'S FORM. On `RealDomain` the integral over `ℝ³` of the
integrand of six legs, times the values of zeta at the nine arguments, is the product of the
values of zeta at one less the nine arguments. -/
theorem sixLeg_reciprocity {A B C D δ : ℝ} (h : RealDomain A B C D δ) :
    ((∫ q : ℝ × ℝ × ℝ, sixLegInf A 0 B (-1 + B - D) (-2 - A - 2 * B - C + D - δ) 0 D
          (-1 - A - B) (A + B - D + δ) q : ℝ) : ℂ)
        * ∏ k : Fin 9, riemannZeta (nineArgs A B C D δ k)
      = ∏ k : Fin 9, riemannZeta (1 - nineArgs A B C D δ k) := by
  rw [integral_theorem_G_real h, nineGammaInf_eq_prod, Complex.ofReal_prod,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun k _ ↦
    gammaInf_mul_riemannZeta (nineArgs_mem_Ioo h k).1 (nineArgs_mem_Ioo h k).2

/-! ## Part 8. The product of the gamma factors over the primes, as a product of numbers -/

private lemma one_add_sum_le_prod {ι : Type*} (S : Finset ι) (t : ι → ℝ) (ht : ∀ i ∈ S, 0 ≤ t i) :
    1 + ∑ i ∈ S, t i ≤ ∏ i ∈ S, (1 + t i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have hta : 0 ≤ t a := ht a (Finset.mem_insert_self a S)
    have hS : ∀ i ∈ S, 0 ≤ t i := fun i hi ↦ ht i (Finset.mem_insert_of_mem hi)
    have hsum : 0 ≤ ∑ i ∈ S, t i := Finset.sum_nonneg hS
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    nlinarith [ih hS, mul_nonneg hta hsum]

private lemma prod_le_prod_nonneg {ι : Type*} (S : Finset ι) (f g : ι → ℝ)
    (h0 : ∀ i ∈ S, 0 ≤ f i) (h1 : ∀ i ∈ S, f i ≤ g i) : ∏ i ∈ S, f i ≤ ∏ i ∈ S, g i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have ha0 := h0 a (Finset.mem_insert_self a S)
    have ha1 := h1 a (Finset.mem_insert_self a S)
    have hS0 : ∀ i ∈ S, 0 ≤ f i := fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi)
    have hS1 : ∀ i ∈ S, f i ≤ g i := fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul ha1 (ih hS0 hS1) (Finset.prod_nonneg hS0) (ha0.trans ha1)

private lemma kappa_pos {s : ℝ} (h1 : s < 1 / 2) : 0 < 1 - (2 : ℝ) ^ (2 * s - 1) := by
  have : (2 : ℝ) ^ (2 * s - 1) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  linarith

/-- At a prime, for `0 < s < 1/2`, the gamma factor is at least `1 + κ p^(-s)`, with
`κ = 1 - 2^(2s - 1) > 0`. -/
private lemma gammaFinite_ge {p : ℕ} (hp : p.Prime) {s : ℝ} (h0 : 0 < s) (h1 : s < 1 / 2) :
    1 + (1 - (2 : ℝ) ^ (2 * s - 1)) * (p : ℝ) ^ (-s) ≤ gammaFinite p s := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hb0 : 0 < (p : ℝ) ^ (-s) := Real.rpow_pos_of_pos hp0 _
  have hb1 : (p : ℝ) ^ (-s) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
  have hsplit : (p : ℝ) ^ (s - 1) = (p : ℝ) ^ (-s) * (p : ℝ) ^ (2 * s - 1) := by
    rw [← Real.rpow_add hp0]; congr 1; ring
  have hmono : (p : ℝ) ^ (2 * s - 1) ≤ (2 : ℝ) ^ (2 * s - 1) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by linarith)
  have hc0 : 0 < (p : ℝ) ^ (2 * s - 1) := Real.rpow_pos_of_pos hp0 _
  have hd : 0 < 1 - (p : ℝ) ^ (-s) := by linarith
  unfold gammaFinite
  rw [le_div_iff₀ hd, hsplit]
  nlinarith [mul_nonneg hb0.le (sub_nonneg.mpr hmono),
    mul_nonneg (kappa_pos h1).le (mul_pos hb0 hb0).le]

private lemma tendsto_sum_primes_rpow {s : ℝ} (h1 : s ≤ 1) :
    Filter.Tendsto (fun N : ℕ ↦ ∑ p ∈ Nat.primesBelow N, (p : ℝ) ^ (-s)) Filter.atTop
      Filter.atTop := by
  have hns : ¬ Summable (Set.indicator {n : ℕ | n.Prime} fun n : ℕ ↦ (n : ℝ) ^ (-s)) := by
    rw [← summable_subtype_iff_indicator]
    have h := (Nat.Primes.summable_rpow (r := -s)).not.mpr (by linarith)
    exact h
  have hnn : ∀ n : ℕ, 0 ≤ Set.indicator {n : ℕ | n.Prime} (fun n : ℕ ↦ (n : ℝ) ^ (-s)) n :=
    fun n ↦ Set.indicator_nonneg (fun m _ ↦ Real.rpow_nonneg (Nat.cast_nonneg m) _) n
  have ht := (not_summable_iff_tendsto_nat_atTop_of_nonneg hnn).mp hns
  refine ht.congr fun N ↦ ?_
  rw [Nat.primesBelow, Finset.sum_filter]
  exact Finset.sum_congr rfl fun n _ ↦ by simp [Set.indicator_apply]

/-- THE PRODUCT OF NUMBERS DIVERGES. For `0 < s < 1/2` the products over the primes below `N` of
the gamma factors `Γ_p(s)` tend to `+∞`. -/
theorem tendsto_prod_gammaFinite_atTop {s : ℝ} (h0 : 0 < s) (h1 : s < 1 / 2) :
    Filter.Tendsto (fun N : ℕ ↦ ∏ p ∈ Nat.primesBelow N, gammaFinite p s) Filter.atTop
      Filter.atTop := by
  have hκ := kappa_pos h1
  have hsum := (tendsto_sum_primes_rpow (s := s) (by linarith)).const_mul_atTop hκ
  have hlow := Filter.tendsto_atTop_add_const_left Filter.atTop (1 : ℝ) hsum
  refine Filter.tendsto_atTop_mono (fun N ↦ ?_) hlow
  have hpr : ∀ p ∈ Nat.primesBelow N, p.Prime := fun p hp ↦ Nat.prime_of_mem_primesBelow hp
  calc 1 + (1 - (2 : ℝ) ^ (2 * s - 1)) * ∑ p ∈ Nat.primesBelow N, (p : ℝ) ^ (-s)
      = 1 + ∑ p ∈ Nat.primesBelow N, (1 - (2 : ℝ) ^ (2 * s - 1)) * (p : ℝ) ^ (-s) := by
        rw [Finset.mul_sum]
    _ ≤ ∏ p ∈ Nat.primesBelow N, (1 + (1 - (2 : ℝ) ^ (2 * s - 1)) * (p : ℝ) ^ (-s)) :=
        one_add_sum_le_prod _ _ fun p _ ↦
          mul_nonneg hκ.le (Real.rpow_nonneg (Nat.cast_nonneg p) _)
    _ ≤ ∏ p ∈ Nat.primesBelow N, gammaFinite p s :=
        prod_le_prod_nonneg _ _ _ (fun p _ ↦ add_nonneg zero_le_one
          (mul_nonneg hκ.le (Real.rpow_nonneg (Nat.cast_nonneg p) _)))
          fun p hp ↦ gammaFinite_ge (hpr p hp) h0 h1

/-- For `1/2 < s < 1` the products over the primes below `N` of `Γ_p(s)` tend to `0`: with the
theorem above, at no real `s` in `(0, 1)` other than one half does the product of the gamma
factors over the primes converge to a number that is not zero. -/
theorem tendsto_prod_gammaFinite_zero {s : ℝ} (h0 : 1 / 2 < s) (h1 : s < 1) :
    Filter.Tendsto (fun N : ℕ ↦ ∏ p ∈ Nat.primesBelow N, gammaFinite p s) Filter.atTop
      (nhds 0) := by
  have hinv : ∀ N : ℕ, ∏ p ∈ Nat.primesBelow N, gammaFinite p s
      = (∏ p ∈ Nat.primesBelow N, gammaFinite p (1 - s))⁻¹ := by
    intro N
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hpp : p.Prime := Nat.prime_of_mem_primesBelow hp
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hpp.one_lt
    have e1 : (p : ℝ) ^ (-s) ≠ 1 :=
      (Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)).ne
    have e2 : (p : ℝ) ^ (s - 1) ≠ 1 :=
      (Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)).ne
    exact eq_inv_of_mul_eq_one_left (gammaFinite_reflection e1 e2)
  simp only [hinv]
  exact (tendsto_prod_gammaFinite_atTop (s := 1 - s) (by linarith) (by linarith)).inv_tendsto_atTop

/-- At one half every gamma factor is one. -/
theorem gammaFinite_half {q : ℝ} (hq : 1 < q) : gammaFinite q (1 / 2) = 1 := by
  unfold gammaFinite
  have h : (1 / 2 : ℝ) - 1 = -(1 / 2) := by norm_num
  rw [h]
  have hne : 1 - q ^ (-(1 / 2 : ℝ)) ≠ 0 := by
    have := Real.rpow_lt_one_of_one_lt_of_neg hq (by norm_num : (-(1 / 2) : ℝ) < 0)
    linarith
  exact div_self hne

/-! ## Part 9. Theorem G at every place -/

/-- On `RealDomain` the 25 channel exponents of the family `G` are positive: the domain of the
integrals over `ℚ_p` holds the domain of the integral over `ℝ`. -/
theorem realDomain_chan_pos {A B C D δ : ℝ} (h : RealDomain A B C D δ) :
    ∀ k < 25, 0 < chan6OfEdge (edgeG A B C D δ) k := by
  obtain ⟨hA, hB, hAB, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  intro k hk
  interval_cases k <;> simp [chan6OfEdge, edgeG] <;> linarith

/-- THEOREM G AT EVERY PLACE, AS INTEGRALS. On `RealDomain`, at every prime `p` the integral over
`ℚ_p × ℚ_p × ℚ_p` of the integrand of six legs is the product of the nine gamma factors of `p`,
and the integral over `ℝ × ℝ × ℝ` of the same integrand, with the absolute value of `ℝ`, is the
product of the nine gamma factors of the real place. -/
theorem theorem_G_every_place {A B C D δ : ℝ} (h : RealDomain A B C D δ) :
    (∀ (p : ℕ) [Fact p.Prime],
        ∫ q, KampylePadicIntegrals.sixLegReal p A 0 B (-1 + B - D)
            (-2 - A - 2 * B - C + D - δ) 0 D (-1 - A - B) (A + B - D + δ) q
            ∂(KampylePadicIntegrals.haar3 p)
          = ∏ k : Fin 9, gammaFinite p (nineArgs A B C D δ k)) ∧
      ∫ q : ℝ × ℝ × ℝ, sixLegInf A 0 B (-1 + B - D) (-2 - A - 2 * B - C + D - δ) 0 D
          (-1 - A - B) (A + B - D + δ) q
        = ∏ k : Fin 9, gammaInf (nineArgs A B C D δ k) := by
  refine ⟨fun p _ ↦ ?_, ?_⟩
  · rw [KampylePadicIntegrals.integral_theorem_G p A B C D δ (realDomain_chan_pos h)]
    simp [nineArgs, Fin.prod_univ_succ]
    ring
  · rw [integral_theorem_G_real h, nineGammaInf_eq_prod]

/-! ## Part 10. One loop: the product over the primes of the count at eleven points -/

/-- At a prime `p ≥ 5` the compactified count at eleven points is at least `p¹¹ + p¹⁰`: the
palindrome is at least `p¹¹ + 2037 p¹⁰` and `|τ(p)| ≤ 1024 p⁶`. -/
theorem genus1BarEleven_ge (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) :
    (p : ℤ) ^ 11 + (p : ℤ) ^ 10 ≤ genus1BarEleven (p : ℤ) := by
  rw [genus1BarEleven_of_prime p hp5]
  have hτ : Aperanton.DeltaLaw.tauZ p ≤ 1024 * (p : ℤ) ^ 6 :=
    (le_abs_self _).trans (abs_tauZ_le p hp5)
  have hp1 : (1 : ℤ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  have hp0 : (0 : ℤ) ≤ p := by linarith
  have h6 : (p : ℤ) ^ 6 ≤ (p : ℤ) ^ 10 := pow_le_pow_right₀ hp1 (by norm_num)
  have h10 : (0 : ℤ) ≤ (p : ℤ) ^ 10 := by positivity
  have hP : (p : ℤ) ^ 11 + 2037 * (p : ℤ) ^ 10 ≤ genus1BarElevenPoly.eval (p : ℤ) := by
    simp only [genus1BarElevenPoly, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one]
    have : (0 : ℤ) ≤ 213677 * (p : ℤ) ^ 9 + 4577630 * (p : ℤ) ^ 8 + 30215924 * (p : ℤ) ^ 7
        + 74269967 * (p : ℤ) ^ 6 + 74269967 * (p : ℤ) ^ 5 + 30215924 * (p : ℤ) ^ 4
        + 4577630 * (p : ℤ) ^ 3 + 213677 * (p : ℤ) ^ 2 + 2037 * (p : ℤ) + 1 := by positivity
    linarith
  linarith

/-- G6-j1. At a prime `p ≥ 5` the volume `N_p / p¹¹` is at least `1 + 1/p`. -/
theorem one_add_inv_le_volume (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) :
    1 + (p : ℝ) ^ (-(1 : ℝ)) ≤ (genus1BarEleven (p : ℤ) : ℝ) / (p : ℝ) ^ 11 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have h := genus1BarEleven_ge p hp5
  have hr : ((p : ℝ) ^ 11 + (p : ℝ) ^ 10) ≤ (genus1BarEleven (p : ℤ) : ℝ) := by
    exact_mod_cast h
  rw [le_div_iff₀ (by positivity), Real.rpow_neg_one]
  have : (1 + (p : ℝ)⁻¹) * (p : ℝ) ^ 11 = (p : ℝ) ^ 11 + (p : ℝ) ^ 10 := by
    field_simp
  linarith

/-- G6-j2. THE PRODUCT OVER THE PRIMES OF THE ELEVEN-POINT VOLUMES DIVERGES: the products of
`N_p / p¹¹` over the primes `5 ≤ p < N` tend to `+∞`. -/
theorem tendsto_prod_genus1BarEleven_atTop :
    Filter.Tendsto (fun N : ℕ ↦ ∏ p ∈ (Nat.primesBelow N).filter (5 ≤ ·),
        (genus1BarEleven (p : ℤ) : ℝ) / (p : ℝ) ^ 11) Filter.atTop Filter.atTop := by
  have hsum := tendsto_sum_primes_rpow (s := 1) le_rfl
  have hlow : Filter.Tendsto (fun N : ℕ ↦ ∑ p ∈ Nat.primesBelow N, (p : ℝ) ^ (-(1 : ℝ)) - 1 + 1)
      Filter.atTop Filter.atTop := by
    simpa using hsum
  have hlow' : Filter.Tendsto (fun N : ℕ ↦ ∑ p ∈ Nat.primesBelow N, (p : ℝ) ^ (-(1 : ℝ)) - 1)
      Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right Filter.atTop (-1 : ℝ) hsum
  refine Filter.tendsto_atTop_mono (fun N ↦ ?_) hlow'
  set S := Nat.primesBelow N with hS
  have hnn : ∀ p : ℕ, 0 ≤ (p : ℝ) ^ (-(1 : ℝ)) := fun p ↦ Real.rpow_nonneg (Nat.cast_nonneg p) _
  -- the primes below five carry at most one
  have hsmall : ∑ p ∈ S.filter (fun p ↦ ¬ 5 ≤ p), (p : ℝ) ^ (-(1 : ℝ)) ≤ 1 := by
    have hsub : S.filter (fun p ↦ ¬ 5 ≤ p) ⊆ ({2, 3} : Finset ℕ) := by
      intro p hp
      rw [Finset.mem_filter] at hp
      have hpp : p.Prime := Nat.prime_of_mem_primesBelow hp.1
      have hlt : p < 5 := not_le.mp hp.2
      have h2 := hpp.two_le
      interval_cases p
      · simp
      · simp
      · exact absurd hpp (by decide)
    calc ∑ p ∈ S.filter (fun p ↦ ¬ 5 ≤ p), (p : ℝ) ^ (-(1 : ℝ))
        ≤ ∑ p ∈ ({2, 3} : Finset ℕ), (p : ℝ) ^ (-(1 : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦ hnn p
      _ ≤ 1 := by
          rw [Finset.sum_pair (by norm_num)]
          norm_num [Real.rpow_neg_one]
  have hsplit := Finset.sum_filter_add_sum_filter_not S (fun p ↦ 5 ≤ p)
    (fun p : ℕ ↦ (p : ℝ) ^ (-(1 : ℝ)))
  have hmem : ∀ p ∈ S.filter (5 ≤ ·), p.Prime ∧ 5 ≤ p := fun p hp ↦ by
    rw [Finset.mem_filter] at hp
    exact ⟨Nat.prime_of_mem_primesBelow hp.1, hp.2⟩
  calc ∑ p ∈ S, (p : ℝ) ^ (-(1 : ℝ)) - 1
      ≤ 1 + ∑ p ∈ S.filter (5 ≤ ·), (p : ℝ) ^ (-(1 : ℝ)) := by linarith
    _ ≤ ∏ p ∈ S.filter (5 ≤ ·), (1 + (p : ℝ) ^ (-(1 : ℝ))) :=
        one_add_sum_le_prod _ _ fun p _ ↦ hnn p
    _ ≤ ∏ p ∈ S.filter (5 ≤ ·), (genus1BarEleven (p : ℤ) : ℝ) / (p : ℝ) ^ 11 :=
        prod_le_prod_nonneg _ _ _ (fun p _ ↦ add_nonneg zero_le_one (hnn p)) fun p hp ↦ by
          have : Fact p.Prime := ⟨(hmem p hp).1⟩
          exact one_add_inv_le_volume p (hmem p hp).2

/-- The term of the cusp form in the volume at `p`: `τ(p) / P(p)` at the primes `p ≥ 5`. -/
noncomputable def cuspTerm (p : Nat.Primes) : ℝ :=
  if 5 ≤ (p : ℕ) then (Aperanton.DeltaLaw.tauZ p : ℝ)
    / ((genus1BarElevenPoly.eval ((p : ℕ) : ℤ) : ℤ) : ℝ) else 0

theorem abs_cuspTerm_le (p : Nat.Primes) : |cuspTerm p| ≤ 1024 * ((p : ℕ) : ℝ) ^ (-(5 : ℝ)) := by
  have hpos : (0 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.2.pos
  unfold cuspTerm
  split_ifs with h5
  · have : Fact (p : ℕ).Prime := ⟨p.2⟩
    have hτ : |(Aperanton.DeltaLaw.tauZ p : ℝ)| ≤ 1024 * ((p : ℕ) : ℝ) ^ 6 := by
      have := abs_tauZ_le (p : ℕ) h5
      exact_mod_cast this
    have hP : ((p : ℕ) : ℝ) ^ 11 ≤ ((genus1BarElevenPoly.eval ((p : ℕ) : ℤ) : ℤ) : ℝ) := by
      have h := genus1BarEleven_ge (p : ℕ) h5
      rw [genus1BarEleven_of_prime (p : ℕ) h5] at h
      have hτ' := neg_abs_le (Aperanton.DeltaLaw.tauZ (p : ℕ))
      have h1 : ((p : ℕ) : ℤ) ^ 11 ≤ genus1BarElevenPoly.eval ((p : ℕ) : ℤ) := by
        simp only [genus1BarElevenPoly, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one]
        have hp0 : (0 : ℤ) ≤ ((p : ℕ) : ℤ) := Int.natCast_nonneg _
        have : (0 : ℤ) ≤ 2037 * ((p : ℕ) : ℤ) ^ 10 + 213677 * ((p : ℕ) : ℤ) ^ 9
            + 4577630 * ((p : ℕ) : ℤ) ^ 8 + 30215924 * ((p : ℕ) : ℤ) ^ 7
            + 74269967 * ((p : ℕ) : ℤ) ^ 6 + 74269967 * ((p : ℕ) : ℤ) ^ 5
            + 30215924 * ((p : ℕ) : ℤ) ^ 4 + 4577630 * ((p : ℕ) : ℤ) ^ 3
            + 213677 * ((p : ℕ) : ℤ) ^ 2 + 2037 * ((p : ℕ) : ℤ) + 1 := by positivity
        linarith
      exact_mod_cast h1
    have hP0 : (0 : ℝ) < ((genus1BarElevenPoly.eval ((p : ℕ) : ℤ) : ℤ) : ℝ) :=
      lt_of_lt_of_le (by positivity) hP
    rw [abs_div, abs_of_pos hP0, div_le_iff₀ hP0]
    have e : ((p : ℕ) : ℝ) ^ (-(5 : ℝ)) * ((p : ℕ) : ℝ) ^ 11 = ((p : ℕ) : ℝ) ^ 6 := by
      rw [← Real.rpow_natCast _ 11, ← Real.rpow_add hpos, ← Real.rpow_natCast _ 6]
      norm_num
    calc |(Aperanton.DeltaLaw.tauZ p : ℝ)| ≤ 1024 * ((p : ℕ) : ℝ) ^ 6 := hτ
      _ = 1024 * ((p : ℕ) : ℝ) ^ (-(5 : ℝ)) * ((p : ℕ) : ℝ) ^ 11 := by rw [mul_assoc, e]
      _ ≤ 1024 * ((p : ℕ) : ℝ) ^ (-(5 : ℝ)) * ((genus1BarElevenPoly.eval ((p : ℕ) : ℤ) : ℤ) : ℝ) :=
          mul_le_mul_of_nonneg_left hP (by positivity)
  · rw [abs_zero]
    positivity

/-- G6-j3. THE CUSP FORM SITS IN A FACTOR THAT CONVERGES ABSOLUTELY: the sum over the primes of
`|τ(p)| / P(p)` converges, and the product over the primes of `1 - τ(p) / P(p)` is multipliable. -/
theorem summable_abs_cuspTerm : Summable fun p : Nat.Primes ↦ |cuspTerm p| :=
  Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) abs_cuspTerm_le
    ((Nat.Primes.summable_rpow.mpr (by norm_num : (-(5 : ℝ)) < -1)).mul_left 1024)

theorem multipliable_one_sub_cuspTerm : Multipliable fun p : Nat.Primes ↦ 1 - cuspTerm p := by
  have h : Summable fun p : Nat.Primes ↦ -cuspTerm p :=
    (Summable.of_abs summable_abs_cuspTerm).neg
  simpa [sub_eq_add_neg] using Real.multipliable_one_add_of_summable h

/-- Every factor is positive: at a prime `p ≥ 5`, `|τ(p)| < P(p)`. -/
theorem one_sub_cuspTerm_pos (p : Nat.Primes) : 0 < 1 - cuspTerm p := by
  have hle := abs_cuspTerm_le p
  have hpos : (0 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.2.pos
  by_cases h5 : 5 ≤ (p : ℕ)
  · have h5' : (5 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast h5
    have hlt : 1024 * ((p : ℕ) : ℝ) ^ (-(5 : ℝ)) < 1 := by
      rw [Real.rpow_neg hpos.le, ← div_eq_mul_inv, div_lt_one (by positivity)]
      have : (5 : ℝ) ^ (5 : ℝ) ≤ ((p : ℕ) : ℝ) ^ (5 : ℝ) :=
        Real.rpow_le_rpow (by norm_num) h5' (by norm_num)
      have e5 : (5 : ℝ) ^ (5 : ℝ) = 3125 := by
        rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
      linarith
    have := (abs_le.mp (hle.trans hlt.le)).2
    have h2 := (abs_lt.mp (lt_of_le_of_lt hle hlt)).2
    linarith
  · simp [cuspTerm, h5]

end Aperanton.KampyleRealPlace
