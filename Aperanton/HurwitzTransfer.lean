/-
  Aperanton/HurwitzTransfer.lean

  THE TRANSFER FOR THE HURWITZ ORDER AT EVERY `n`: module F of the thirty-fourth stake (Langlands page,
  section 75, staked at `60328daa43` before any line of this file).  Item 2 of the page's 13.1.

  WHAT THIS FILE PROVES.
    TH  `theta_eq_eta`: for `Im z > 0`,
        `(thetaSix z + thetaSix (z + 1)) / 2 = -48 * (η(z)⁸ η(2z)⁸)`.
    `sixCoeff_two_mul`: `sixCoeff (2 * n) = -48 * etaCoeff n` at every `n`.
    HT  `hurwitz_transfer (n : ℕ)`:
        `(1 / 24) * ∑ α ∈ hurwitzSphere n, heckeSeq (2 * α.re) (normSq α) 6 = etaCoeff n`:
        the twenty-fourth of the sum over the elements of norm `n` of the Hurwitz order of the sixth Hecke
        polynomial of the trace and the norm is the coefficient of `qⁿ` in `q ∏ (1 - q^m)⁸ (1 - q^(2m))⁸`.
    `hurwitzTheta8Coeff_eq`: `hurwitzTheta8Coeff n = etaCoeff n` at every `n`, for the sequence of
        `JacquetLanglandsEight`.

  The road.  `g = Θ + 48 η(z)⁸ η(2z)⁸` with `Θ(z) = (Ψ(z) + Ψ(z + 1)) / 2`, and `g_S(z) = z⁻⁸ g(-1/z)`.
  `g(z + 1) = g(z)`; `g_S(z + 2) = g_S(z)`; `g_S(1 - 1/z) = z⁸ g_S(z + 1)`.  The product
  `Π(z) = g(z) g_S(z) g_S(z + 1)` has `Π(z + 1) = Π(z)` and `Π(-1/z) = z²⁴ Π(z)`, so
  `W = Π / (η⁸)⁶` is invariant under `z ↦ z + 1` and `z ↦ -1/z`.  The three first coefficients of `g`
  are zero, `g_S` is at most a polynomial in `Im z` on a vertical strip, and `(η⁸)⁶` is at least
  `e^(-4π Im z) / 2^48`: `W` is bounded far up and tends to zero.  A modular form of level one and weight
  zero is constant (Mathlib): `W = 0`, `Π = 0`, and `g = 0` because the half plane is connected.
  No form of level two is used.  Textbook mathematics (Eichler 1955; Jacquet and Langlands 1970): W = 0.
-/
module

public import Mathlib
public import Aperanton.ThetaLattice
public import Aperanton.EtaProductEight
public import Aperanton.HurwitzOrder

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false

@[expose] public section

namespace Aperanton.HurwitzTransfer

open Complex Filter Topology
open scoped Real MatrixGroups Manifold ModularForm
open Aperanton.DiskSeries Aperanton.ThetaMoments Aperanton.ThetaLattice
open Aperanton.EtaProductEight Aperanton.HurwitzOrder Aperanton.HeckeSatake

noncomputable section

/-! ### The function `g` and its series -/

/-- `Θ(z) = (Ψ(z) + Ψ(z + 1)) / 2`. -/
def thetaEven (z : ℂ) : ℂ := (thetaSix z + thetaSix (z + 1)) / 2

/-- The series of `Θ` in the variable `q`. -/
def thetaDisc (q : ℂ) : ℂ := ∑' n : ℕ, (sixCoeff (2 * n) : ℂ) * q ^ n

theorem diskExp_thetaDisc : DiskExp (fun n ↦ (sixCoeff (2 * n) : ℂ)) thetaDisc := by
  intro q hq
  by_cases hq0 : q = 0
  · subst hq0
    have hz : ∀ n ∉ ({0} : Finset ℕ), (sixCoeff (2 * n) : ℂ) * (0 : ℂ) ^ n = 0 := by
      intro n hn
      have hn0 : n ≠ 0 := by simpa using hn
      rw [zero_pow hn0, mul_zero]
    have hs : HasSum (fun n : ℕ ↦ (sixCoeff (2 * n) : ℂ) * (0 : ℂ) ^ n)
        (∑ n ∈ ({0} : Finset ℕ), (sixCoeff (2 * n) : ℂ) * (0 : ℂ) ^ n) :=
      hasSum_sum_of_ne_finset_zero hz
    exact hs.summable.hasSum
  · obtain ⟨z, hz, rfl⟩ := exists_qq_eq hq0 hq
    exact (hasSum_thetaEven hz).summable.hasSum

theorem thetaEven_eq_thetaDisc {z : ℂ} (hz : 0 < z.im) : thetaEven z = thetaDisc (qq z) :=
  ((hasSum_thetaEven hz).tsum_eq).symm

/-- `g = Θ + 48 η(z)⁸ η(2z)⁸`. -/
def gFun (z : ℂ) : ℂ := thetaEven z + 48 * (etaEight z * etaEight (2 * z))

/-- The function of `g` on the disc. -/
def gDisc (q : ℂ) : ℂ := thetaDisc q + 48 * etaF q

theorem gFun_eq_gDisc {z : ℂ} (hz : 0 < z.im) : gFun z = gDisc (qq z) := by
  unfold gFun gDisc
  rw [thetaEven_eq_thetaDisc hz, etaEight_mul_eq]

/-- The coefficients of `g`. -/
def gCoeff (n : ℕ) : ℂ := (sixCoeff (2 * n) : ℂ) + 48 * (etaCoeff n : ℂ)

theorem diskExp_gDisc : DiskExp gCoeff gDisc :=
  diskExp_thetaDisc.add (diskExp_etaCoeff.const_mul 48)

theorem gCoeff_zero : gCoeff 0 = 0 := by
  unfold gCoeff
  rw [show (2 * 0 : ℕ) = 0 from rfl, sixCoeff_zero, etaCoeff_zero]
  norm_num

theorem gCoeff_one : gCoeff 1 = 0 := by
  unfold gCoeff
  rw [show (2 * 1 : ℕ) = 2 from rfl, sixCoeff_two, etaCoeff_one]
  norm_num

theorem gCoeff_two : gCoeff 2 = 0 := by
  unfold gCoeff
  rw [show (2 * 2 : ℕ) = 4 from rfl, sixCoeff_four, etaCoeff_two]
  norm_num

theorem gCoeff_zero_of_lt : ∀ k : ℕ, k < 3 → gCoeff k = 0
  | 0, _ => gCoeff_zero
  | 1, _ => gCoeff_one
  | 2, _ => gCoeff_two
  | (k + 3), h => absurd h (by omega)

theorem exists_norm_gDisc_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℂ, ‖q‖ ≤ 1 / 2 → ‖gDisc q‖ ≤ C * ‖q‖ ^ 3 :=
  diskExp_gDisc.norm_le_of_coeff_zero (N := 3) gCoeff_zero_of_lt

/-! ### The laws of `g` -/

theorem thetaEven_add_one (z : ℂ) : thetaEven (z + 1) = thetaEven z := by
  unfold thetaEven
  have h : z + 1 + 1 = z + 2 := by ring
  rw [h, thetaSix_add_two]
  ring

theorem etaPair_add_one (z : ℂ) :
    etaEight (z + 1) * etaEight (2 * (z + 1)) = etaEight z * etaEight (2 * z) := by
  have h2 : 2 * (z + 1) = 2 * z + 1 + 1 := by ring
  rw [h2, etaEight_add_one, etaEight_add_one, etaEight_add_one]
  linear_combination (etaEight z * etaEight (2 * z)) * omega_cube

theorem gFun_add_one (z : ℂ) : gFun (z + 1) = gFun z := by
  unfold gFun
  rw [thetaEven_add_one, etaPair_add_one]

/-- `g_S(z) = z⁻⁸ g(-1/z)`. -/
def gS (z : ℂ) : ℂ := (z ^ 8)⁻¹ * gFun (-1 / z)

theorem gS_def (z : ℂ) : gS z = (z ^ 8)⁻¹ * gFun (-1 / z) := rfl

theorem im_one_sub_inv_pos {z : ℂ} (hz : 0 < z.im) : 0 < (1 - 1 / z).im := by
  have h := ThetaMoments.neg_one_div_im_pos hz
  have e : (1 - 1 / z : ℂ) = 1 + -1 / z := by ring
  rw [e, Complex.add_im, Complex.one_im, zero_add]
  exact h

theorem im_half {z : ℂ} : (z / 2).im = z.im / 2 := by simp

/-- `g_S` in terms of `Ψ` and `η⁸`. -/
theorem gS_eq {z : ℂ} (hz : 0 < z.im) :
    gS z = (-thetaSix z + (z ^ 8)⁻¹ * thetaSix (1 - 1 / z)) / 2
      + 3 * (etaEight z * etaEight (z / 2)) := by
  have hz0 : z ≠ 0 := EtaProductEight.ne_zero_of_im_pos hz
  have hz2 : 0 < (z / 2).im := by
    rw [im_half]
    positivity
  have e1 : (-1 / z + 1 : ℂ) = 1 - 1 / z := by ring
  have e2 : (2 * (-1 / z) : ℂ) = -1 / (z / 2) := by
    rw [div_div_eq_mul_div]
    ring
  have hz8 : z ^ 8 ≠ 0 := pow_ne_zero 8 hz0
  unfold gS gFun thetaEven
  rw [thetaSix_S hz, e1, etaEight_S hz, e2, etaEight_S hz2]
  have e3 : (z ^ 8)⁻¹ * ((-z ^ 8 * thetaSix z + thetaSix (1 - 1 / z)) / 2
      + 48 * (z ^ 4 * etaEight z * ((z / 2) ^ 4 * etaEight (z / 2)))) =
      (-((z ^ 8)⁻¹ * z ^ 8) * thetaSix z + (z ^ 8)⁻¹ * thetaSix (1 - 1 / z)) / 2
      + 3 * ((z ^ 8)⁻¹ * z ^ 8) * (etaEight z * etaEight (z / 2)) := by ring
  rw [e3, inv_mul_cancel₀ hz8]
  ring

theorem gS_S (z : ℂ) : gS (-1 / z) = z ^ 8 * gFun z := by
  have e : (-1 / (-1 / z) : ℂ) = z := by
    rw [div_div_eq_mul_div]
    ring
  have e8 : ((-1 / z : ℂ) ^ 8)⁻¹ = z ^ 8 := by
    rw [div_pow, inv_div]
    norm_num
  rw [gS_def, e, e8]

theorem gFun_S {z : ℂ} (hz : 0 < z.im) : gFun (-1 / z) = z ^ 8 * gS z := by
  have hz0 : z ≠ 0 := EtaProductEight.ne_zero_of_im_pos hz
  rw [gS_def, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 8 hz0), one_mul]

/-- `Ψ(1 - 1/(z+1))` in terms of `Ψ(1 - 1/z)`. -/
theorem thetaSix_one_sub_inv_step {z : ℂ} (hz : 0 < z.im) :
    thetaSix (1 - 1 / (z + 1)) = -((1 - 1 / (z + 1)) ^ 8)⁻¹ * thetaSix (1 - 1 / z) := by
  have hz0 : z ≠ 0 := EtaProductEight.ne_zero_of_im_pos hz
  have hz1 : 0 < (z + 1).im := by simpa using hz
  have hz1' : z + 1 ≠ 0 := EtaProductEight.ne_zero_of_im_pos hz1
  have hW : 0 < (1 - 1 / (z + 1)).im := im_one_sub_inv_pos hz1
  have hW0 : (1 - 1 / (z + 1) : ℂ) ≠ 0 := EtaProductEight.ne_zero_of_im_pos hW
  have hW8 : (1 - 1 / (z + 1) : ℂ) ^ 8 ≠ 0 := pow_ne_zero 8 hW0
  have h1 := thetaSix_S hW
  have hWeq : (1 - 1 / (z + 1) : ℂ) = z / (z + 1) := by
    rw [eq_div_iff hz1', sub_mul, one_mul, one_div_mul_cancel hz1']
    ring
  have e0 : (1 - 1 / z - 2 : ℂ) = -1 * (z + 1) / z := by
    rw [eq_div_iff hz0, sub_mul, sub_mul, one_mul, one_div_mul_cancel hz0]
    ring
  have e : (-1 / (1 - 1 / (z + 1)) : ℂ) = 1 - 1 / z - 2 := by
    rw [hWeq, div_div_eq_mul_div, e0]
  have h2 := thetaSix_add_two (1 - 1 / z - 2)
  have e2 : (1 - 1 / z - 2 + 2 : ℂ) = 1 - 1 / z := by ring
  rw [e2] at h2
  rw [e, ← h2] at h1
  have e3 : -((1 - 1 / (z + 1) : ℂ) ^ 8)⁻¹ * (-(1 - 1 / (z + 1)) ^ 8 * thetaSix (1 - 1 / (z + 1)))
      = ((1 - 1 / (z + 1) : ℂ) ^ 8)⁻¹ * (1 - 1 / (z + 1)) ^ 8 * thetaSix (1 - 1 / (z + 1)) := by
    ring
  rw [h1, e3, inv_mul_cancel₀ hW8, one_mul]

theorem phi_add_two {z : ℂ} (hz : 0 < z.im) :
    ((z + 2) ^ 8)⁻¹ * thetaSix (1 - 1 / (z + 2)) = (z ^ 8)⁻¹ * thetaSix (1 - 1 / z) := by
  have hz1 : 0 < (z + 1).im := by simpa using hz
  have hz2 : 0 < (z + 2).im := by simpa using hz
  have hz1' : z + 1 ≠ 0 := EtaProductEight.ne_zero_of_im_pos hz1
  have hz2' : z + 2 ≠ 0 := EtaProductEight.ne_zero_of_im_pos hz2
  have h1 := thetaSix_one_sub_inv_step hz
  have h2 := thetaSix_one_sub_inv_step hz1
  have e : z + 1 + 1 = z + 2 := by ring
  rw [e] at h2
  have a1 : (z + 2) * (1 - 1 / (z + 2)) = z + 1 := by
    rw [mul_sub, mul_one, mul_one_div_cancel hz2']
    ring
  have a2 : (z + 1) * (1 - 1 / (z + 1)) = z := by
    rw [mul_sub, mul_one, mul_one_div_cancel hz1']
    ring
  have key : (z + 2) ^ 8 * (1 - 1 / (z + 2)) ^ 8 * (1 - 1 / (z + 1)) ^ 8 = z ^ 8 := by
    rw [← mul_pow, a1, ← mul_pow, a2]
  rw [h2, h1, ← key, mul_inv, mul_inv]
  ring

theorem etaHalf_add_two (z : ℂ) :
    etaEight (z + 2) * etaEight ((z + 2) / 2) = etaEight z * etaEight (z / 2) := by
  have e1 : z + 2 = z + 1 + 1 := by ring
  have e2 : (z + 2) / 2 = z / 2 + 1 := by ring
  rw [e2, e1, etaEight_add_one, etaEight_add_one, etaEight_add_one]
  linear_combination (etaEight z * etaEight (z / 2)) * omega_cube

theorem gS_add_two {z : ℂ} (hz : 0 < z.im) : gS (z + 2) = gS z := by
  have hz2 : 0 < (z + 2).im := by simpa using hz
  rw [gS_eq hz2, gS_eq hz, thetaSix_add_two, phi_add_two hz, etaHalf_add_two]

theorem gS_one_sub_inv {z : ℂ} (hz : 0 < z.im) : gS (1 - 1 / z) = z ^ 8 * gS (z + 1) := by
  have hz0 : z ≠ 0 := EtaProductEight.ne_zero_of_im_pos hz
  have hm : 0 < (z - 1).im := by simpa using hz
  have hm0 : z - 1 ≠ 0 := EtaProductEight.ne_zero_of_im_pos hm
  have hu : (1 - 1 / z : ℂ) = (z - 1) / z := by
    rw [eq_div_iff hz0, sub_mul, one_mul, one_div_mul_cancel hz0]
  have e0 : (-1 / (z - 1) - 1 : ℂ) = -1 * z / (z - 1) := by
    rw [eq_div_iff hm0, sub_mul, div_mul_cancel₀ _ hm0]
    ring
  have e : (-1 / ((z - 1) / z) : ℂ) = -1 / (z - 1) - 1 := by
    rw [div_div_eq_mul_div, e0]
  have h1 : gFun (-1 / (z - 1) - 1) = gFun (-1 / (z - 1)) := by
    have h := gFun_add_one (-1 / (z - 1) - 1)
    rw [sub_add_cancel] at h
    exact h.symm
  have h2 := gFun_S hm
  have h3 : gS (z - 1) = gS (z + 1) := by
    have h := gS_add_two hm
    have e3 : z - 1 + 2 = z + 1 := by ring
    rw [e3] at h
    exact h.symm
  rw [gS_def (1 - 1 / z), hu, e, h1, h2, h3, div_pow, inv_div, ← mul_assoc,
    div_mul_cancel₀ _ (pow_ne_zero 8 hm0)]

/-! ### The product of the three translates -/

/-- `Π(z) = g(z) g_S(z) g_S(z + 1)`. -/
def piFun (z : ℂ) : ℂ := gFun z * gS z * gS (z + 1)

theorem piFun_add_one {z : ℂ} (hz : 0 < z.im) : piFun (z + 1) = piFun z := by
  unfold piFun
  have e : z + 1 + 1 = z + 2 := by ring
  rw [gFun_add_one, e, gS_add_two hz]
  ring

theorem piFun_S {z : ℂ} (hz : 0 < z.im) : piFun (-1 / z) = z ^ 24 * piFun z := by
  unfold piFun
  have e : (-1 / z + 1 : ℂ) = 1 - 1 / z := by ring
  rw [gFun_S hz, gS_S z, e, gS_one_sub_inv hz]
  ring

/-- `W = Π / (η⁸)⁶`. -/
def wFun (z : ℂ) : ℂ := piFun z / etaEight z ^ 6

theorem wFun_add_one {z : ℂ} (hz : 0 < z.im) : wFun (z + 1) = wFun z := by
  have h6 : cexp (2 * π * I / 3) ^ 6 = 1 := by
    have h : cexp (2 * π * I / 3) ^ 6 = (cexp (2 * π * I / 3) ^ 3) ^ 2 := by ring
    rw [h, omega_cube, one_pow]
  unfold wFun
  rw [piFun_add_one hz, etaEight_add_one, mul_pow, h6, one_mul]

theorem wFun_S {z : ℂ} (hz : 0 < z.im) : wFun (-1 / z) = wFun z := by
  have hz0 : z ≠ 0 := EtaProductEight.ne_zero_of_im_pos hz
  have e24 : (z ^ 4 * etaEight z) ^ 6 = z ^ 24 * etaEight z ^ 6 := by ring
  unfold wFun
  rw [piFun_S hz, etaEight_S hz, e24, mul_div_mul_left _ _ (pow_ne_zero 24 hz0)]

theorem wFun_add_int {z : ℂ} (hz : 0 < z.im) (n : ℤ) : wFun (z + n) = wFun z := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have hk : 0 < (z + ((k : ℤ) : ℂ)).im := by simpa using hz
    have e : z + (((k : ℤ) + 1 : ℤ) : ℂ) = z + ((k : ℤ) : ℂ) + 1 := by
      push_cast
      ring
    rw [e, wFun_add_one hk, ih]
  | pred k ih =>
    have hk : 0 < (z + ((-(k : ℤ) - 1 : ℤ) : ℂ)).im := by simpa using hz
    have h1 := wFun_add_one hk
    have e : z + ((-(k : ℤ) - 1 : ℤ) : ℂ) + 1 = z + ((-(k : ℤ) : ℤ) : ℂ) := by
      push_cast
      ring
    rw [e] at h1
    exact h1.symm.trans ih

/-! ### Differentiability -/

theorem differentiableAt_gFun {z : ℂ} (hz : 0 < z.im) : DifferentiableAt ℂ gFun z := by
  have hz1 : 0 < (z + 1).im := by simpa using hz
  have hz2 : 0 < (2 * z).im := by
    have h : (2 * z).im = 2 * z.im := by simp
    rw [h]
    positivity
  have hadd : DifferentiableAt ℂ (fun w : ℂ ↦ w + 1) z := by fun_prop
  have hmul : DifferentiableAt ℂ (fun w : ℂ ↦ 2 * w) z := by fun_prop
  have d1 : DifferentiableAt ℂ (fun w : ℂ ↦ thetaSix (w + 1)) z :=
    DifferentiableAt.fun_comp' z (g := thetaSix) (f := fun w : ℂ ↦ w + 1)
      (differentiableAt_thetaSix hz1) hadd
  have d2 : DifferentiableAt ℂ (fun w : ℂ ↦ etaEight (2 * w)) z :=
    (differentiableAt_etaEight hz2).comp z hmul
  unfold gFun thetaEven
  exact (((differentiableAt_thetaSix hz).add d1).div_const 2).add
    ((differentiableAt_const (48 : ℂ)).mul ((differentiableAt_etaEight hz).mul d2))

theorem differentiableAt_gS {z : ℂ} (hz : 0 < z.im) : DifferentiableAt ℂ gS z := by
  have hz0 : z ≠ 0 := EtaProductEight.ne_zero_of_im_pos hz
  have hinv : DifferentiableAt ℂ (fun w : ℂ ↦ -1 / w) z :=
    (differentiableAt_const (-1 : ℂ)).div differentiableAt_id hz0
  have d1 : DifferentiableAt ℂ (fun w : ℂ ↦ gFun (-1 / w)) z :=
    (differentiableAt_gFun (ThetaMoments.neg_one_div_im_pos hz)).comp z hinv
  have d2 : DifferentiableAt ℂ (fun w : ℂ ↦ (w ^ 8)⁻¹) z :=
    (differentiableAt_pow 8).inv (pow_ne_zero 8 hz0)
  unfold gS
  exact d2.mul d1

theorem differentiableAt_gS_add_one {z : ℂ} (hz : 0 < z.im) :
    DifferentiableAt ℂ (fun w : ℂ ↦ gS (w + 1)) z := by
  have hz1 : 0 < (z + 1).im := by simpa using hz
  have hadd : DifferentiableAt ℂ (fun w : ℂ ↦ w + 1) z := by fun_prop
  exact (differentiableAt_gS hz1).comp z hadd

theorem differentiableAt_wFun {z : ℂ} (hz : 0 < z.im) : DifferentiableAt ℂ wFun z := by
  have dP : DifferentiableAt ℂ piFun z := by
    unfold piFun
    exact ((differentiableAt_gFun hz).mul (differentiableAt_gS hz)).mul
      (differentiableAt_gS_add_one hz)
  unfold wFun
  exact dP.div ((differentiableAt_etaEight hz).pow 6) (pow_ne_zero 6 (etaEight_ne_zero hz))

/-! ### The bounds far up -/

theorem exists_norm_gFun_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 1 / 2 ≤ z.im → ‖gFun z‖ ≤ C * Real.exp (-2 * π * z.im) ^ 3 := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_gDisc_le
  refine ⟨C, hC0, fun z hz ↦ ?_⟩
  have hz0 : 0 < z.im := by linarith
  have hq := norm_qq_le hz
  have h := hC (qq z) (by linarith)
  rw [norm_qq] at h
  rw [gFun_eq_gDisc hz0]
  exact h

theorem exists_norm_etaPair_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 1 ≤ z.im → ‖etaEight z * etaEight (z / 2)‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ := diskExp_etaCoeff.norm_le_of_coeff_zero (N := 0)
    (fun k hk ↦ absurd hk (Nat.not_lt_zero k))
  refine ⟨C, hC0, fun z hz ↦ ?_⟩
  have hz2 : 1 / 2 ≤ (z / 2).im := by
    rw [im_half]
    linarith
  have hq := norm_qq_le hz2
  have h := hC (qq (z / 2)) (by linarith)
  rw [pow_zero, mul_one] at h
  have e := etaEight_mul_eq (z / 2)
  have e2 : 2 * (z / 2) = z := by ring
  rw [e2] at e
  rw [mul_comm, e]
  exact h

theorem exists_norm_gS_le :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : ℂ, 1 ≤ z.im → |z.re| ≤ 3 / 2 → ‖gS z‖ ≤ K * z.im ^ 10 := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_etaPair_le
  refine ⟨26880 * 1024 + 26880 * 5 ^ 10 + 3 * C, by positivity, fun z hz hre ↦ ?_⟩
  have hz0 : 0 < z.im := by linarith
  have hy10 : (1 : ℝ) ≤ z.im ^ 10 := one_le_pow₀ hz
  have t1 : ‖thetaSix z‖ ≤ 26880 * 1024 := by
    have h := norm_thetaSix_le hz0
    have hle : 1 / z.im ≤ 1 := by
      rw [div_le_one hz0]
      exact hz
    have hnn : (0 : ℝ) ≤ 1 + 1 / z.im := by positivity
    have h1 : (1 + 1 / z.im) ^ 10 ≤ (2 : ℝ) ^ 10 := pow_le_pow_left₀ hnn (by linarith) 10
    calc ‖thetaSix z‖ ≤ 26880 * (1 + 1 / z.im) ^ 10 := h
      _ ≤ 26880 * 2 ^ 10 := mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = 26880 * 1024 := by norm_num
  have hW : 0 < (1 - 1 / z).im := im_one_sub_inv_pos hz0
  have him : (1 - 1 / z).im = z.im / Complex.normSq z := by
    rw [one_div, Complex.sub_im, Complex.one_im, Complex.inv_im]
    ring
  have hns : Complex.normSq z = z.re * z.re + z.im * z.im := Complex.normSq_apply z
  have hx2 : z.re * z.re ≤ 9 / 4 := by
    have h := abs_le.mp hre
    nlinarith [h.1, h.2]
  have h2a : 1 / (1 - 1 / z).im ≤ 9 / 4 + z.im := by
    rw [him, one_div_div, div_le_iff₀ hz0, hns]
    nlinarith
  have t2 : ‖(z ^ 8)⁻¹ * thetaSix (1 - 1 / z)‖ ≤ 26880 * 5 ^ 10 * z.im ^ 10 := by
    have h := norm_thetaSix_le hW
    have hzn : (1 : ℝ) ≤ ‖z‖ := hz.trans ((le_abs_self z.im).trans (Complex.abs_im_le_norm z))
    have hinv : ‖(z ^ 8)⁻¹‖ ≤ 1 := by
      rw [norm_inv, norm_pow]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ hzn)
    have hpos : (0 : ℝ) ≤ 1 + 1 / (1 - 1 / z).im := by
      have h0 := one_div_pos.mpr hW
      linarith
    have h1 : (1 + 1 / (1 - 1 / z).im) ^ 10 ≤ (5 * z.im) ^ 10 :=
      pow_le_pow_left₀ hpos (by linarith) 10
    have h3 : ‖thetaSix (1 - 1 / z)‖ ≤ 26880 * (5 * z.im) ^ 10 :=
      h.trans (mul_le_mul_of_nonneg_left h1 (by norm_num))
    rw [norm_mul]
    calc ‖(z ^ 8)⁻¹‖ * ‖thetaSix (1 - 1 / z)‖ ≤ 1 * (26880 * (5 * z.im) ^ 10) :=
          mul_le_mul hinv h3 (norm_nonneg _) zero_le_one
      _ = 26880 * 5 ^ 10 * z.im ^ 10 := by ring
  have t3 := hC z hz
  have hCY : C ≤ C * z.im ^ 10 := le_mul_of_one_le_right hC0 hy10
  rw [gS_eq hz0]
  have a := norm_add_le ((-thetaSix z + (z ^ 8)⁻¹ * thetaSix (1 - 1 / z)) / 2)
    (3 * (etaEight z * etaEight (z / 2)))
  have b := norm_add_le (-thetaSix z) ((z ^ 8)⁻¹ * thetaSix (1 - 1 / z))
  rw [norm_neg] at b
  have h2 : ‖(-thetaSix z + (z ^ 8)⁻¹ * thetaSix (1 - 1 / z)) / 2‖ =
      ‖-thetaSix z + (z ^ 8)⁻¹ * thetaSix (1 - 1 / z)‖ / 2 := by
    rw [norm_div]
    norm_num
  have h3 : ‖3 * (etaEight z * etaEight (z / 2))‖ = 3 * ‖etaEight z * etaEight (z / 2)‖ := by
    rw [norm_mul]
    norm_num
  rw [h2, h3] at a
  nlinarith

theorem exists_norm_wFun_le :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z : ℂ, 1 ≤ z.im → ‖wFun z‖ ≤ B * (z.im ^ 20 * Real.exp (-z.im)) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_gFun_le
  obtain ⟨K, hK0, hK⟩ := exists_norm_gS_le
  have key : ∀ z : ℂ, 1 ≤ z.im → |z.re| ≤ 1 / 2 →
      ‖wFun z‖ ≤ 2 ^ 48 * (C * K ^ 2) * (z.im ^ 20 * Real.exp (-z.im)) := by
    intro z hz hre
    have hz0 : 0 < z.im := by linarith
    have h1 := hC z (by linarith)
    have h2 := hK z hz (by linarith)
    have h3 : ‖gS (z + 1)‖ ≤ K * z.im ^ 10 := by
      have him : (z + 1).im = z.im := by simp
      have hre' : (z + 1).re = z.re + 1 := by simp
      have hre1 : |(z + 1).re| ≤ 3 / 2 := by
        have h := abs_le.mp hre
        rw [hre', abs_le]
        constructor <;> linarith [h.1, h.2]
      have h := hK (z + 1) (by rw [him]; exact hz) hre1
      rwa [him] at h
    have hη := exp_le_norm_etaEight_pow_six (z := z) (by linarith)
    have hηpos : 0 < ‖etaEight z‖ ^ 6 := pow_pos (norm_pos_iff.mpr (etaEight_ne_zero hz0)) 6
    have hP : ‖piFun z‖ ≤
        C * Real.exp (-2 * π * z.im) ^ 3 * (K * z.im ^ 10) * (K * z.im ^ 10) := by
      unfold piFun
      rw [norm_mul, norm_mul]
      exact mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)) h3 (norm_nonneg _)
        (by positivity)
    have hexp : Real.exp (-2 * π * z.im) ^ 3 =
        Real.exp (-4 * π * z.im) * Real.exp (-2 * π * z.im) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      push_cast
      ring
    have hexp2 : Real.exp (-2 * π * z.im) ≤ Real.exp (-z.im) := by
      apply Real.exp_le_exp.mpr
      nlinarith [Real.pi_gt_three]
    unfold wFun
    rw [norm_div, norm_pow, div_le_iff₀ hηpos]
    calc ‖piFun z‖ ≤ C * Real.exp (-2 * π * z.im) ^ 3 * (K * z.im ^ 10) * (K * z.im ^ 10) := hP
      _ = (C * K ^ 2 * z.im ^ 20 * Real.exp (-2 * π * z.im)) * Real.exp (-4 * π * z.im) := by
          rw [hexp]
          ring
      _ ≤ (C * K ^ 2 * z.im ^ 20 * Real.exp (-z.im)) * (2 ^ 48 * ‖etaEight z‖ ^ 6) := by
          refine mul_le_mul ?_ hη (Real.exp_pos _).le (by positivity)
          exact mul_le_mul_of_nonneg_left hexp2 (by positivity)
      _ = 2 ^ 48 * (C * K ^ 2) * (z.im ^ 20 * Real.exp (-z.im)) * ‖etaEight z‖ ^ 6 := by ring
  refine ⟨2 ^ 48 * (C * K ^ 2), by positivity, fun z hz ↦ ?_⟩
  have hz0 : 0 < z.im := by linarith
  have ht := wFun_add_int hz0 (-round z.re)
  have him : (z + ((-round z.re : ℤ) : ℂ)).im = z.im := by simp
  have hre : |(z + ((-round z.re : ℤ) : ℂ)).re| ≤ 1 / 2 := by
    have h : (z + ((-round z.re : ℤ) : ℂ)).re = z.re - round z.re := by
      rw [Complex.add_re, Complex.intCast_re, Int.cast_neg]
      ring
    rw [h]
    exact abs_sub_round z.re
  have h := key (z + ((-round z.re : ℤ) : ℂ)) (by rw [him]; exact hz) hre
  rw [ht, him] at h
  exact h

theorem exists_bound_wFun : ∃ M A : ℝ, ∀ z : ℂ, A ≤ z.im → ‖wFun z‖ ≤ M := by
  obtain ⟨B, hB0, hB⟩ := exists_norm_wFun_le
  have ht := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 20
  have hev : ∀ᶠ y : ℝ in atTop, y ^ 20 * Real.exp (-y) ≤ 1 :=
    ht.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1))
  obtain ⟨A, hA⟩ := Filter.eventually_atTop.mp hev
  refine ⟨B, max A 1, fun z hz ↦ ?_⟩
  have h1 : 1 ≤ z.im := (le_max_right A 1).trans hz
  have h2 := hA z.im ((le_max_left A 1).trans hz)
  calc ‖wFun z‖ ≤ B * (z.im ^ 20 * Real.exp (-z.im)) := hB z h1
    _ ≤ B * 1 := mul_le_mul_of_nonneg_left h2 hB0
    _ = B := mul_one B

/-! ### The form of weight zero -/

/-- `W` on the upper half plane. -/
def wUHP (z : UpperHalfPlane) : ℂ := wFun (z : ℂ)

theorem wUHP_T : (wUHP ∣[(0 : ℤ)] ModularGroup.T) = wUHP := by
  ext z
  rw [ModularForm.SL_slash_apply, neg_zero, zpow_zero, mul_one]
  show wFun ((ModularGroup.T • z : UpperHalfPlane) : ℂ) = wFun (z : ℂ)
  rw [UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd]
  have e : ((1 : ℝ) : ℂ) + (z : ℂ) = (z : ℂ) + 1 := by
    push_cast
    ring
  rw [e, wFun_add_one z.2]

theorem wUHP_S : (wUHP ∣[(0 : ℤ)] ModularGroup.S) = wUHP := by
  ext z
  rw [ModularForm.SL_slash_apply, neg_zero, zpow_zero, mul_one]
  show wFun ((ModularGroup.S • z : UpperHalfPlane) : ℂ) = wFun (z : ℂ)
  have hS : ((ModularGroup.S • z : UpperHalfPlane) : ℂ) = -1 / (z : ℂ) := by
    rw [UpperHalfPlane.modular_S_smul]
    show (-(z : ℂ))⁻¹ = -1 / (z : ℂ)
    rw [neg_div, one_div, inv_neg]
  rw [hS, wFun_S z.2]

theorem wUHP_bdd : UpperHalfPlane.IsBoundedAtImInfty wUHP := by
  rw [UpperHalfPlane.isBoundedAtImInfty_iff]
  obtain ⟨M, A, h⟩ := exists_bound_wFun
  exact ⟨M, A, fun z hz ↦ h (z : ℂ) hz⟩

/-- `W` as a modular form of level one and weight zero. -/
def wForm : ModularForm 𝒮ℒ 0 where
  toFun := wUHP
  slash_action_eq' := fun A hA => by
    obtain ⟨A, rfl⟩ := hA
    exact SlashInvariantForm.slash_action_generators_SL2Z wUHP_S wUHP_T A
  holo' := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    intro z hz
    have hd : DifferentiableWithinAt ℂ wFun {w : ℂ | 0 < w.im} z :=
      (differentiableAt_wFun hz).differentiableWithinAt
    refine hd.congr (fun w hw ↦ ?_) ?_
    · show wUHP (UpperHalfPlane.ofComplex w) = wFun w
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos hw]
      rfl
    · show wUHP (UpperHalfPlane.ofComplex z) = wFun z
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos hz]
      rfl
  bdd_at_cusps' := fun {c} hc => by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    intro γ _
    rw [SlashInvariantForm.slash_action_generators_SL2Z wUHP_S wUHP_T γ]
    exact wUHP_bdd

/-- `W` is zero on the upper half plane. -/
theorem wFun_eq_zero {z : ℂ} (hz : 0 < z.im) : wFun z = 0 := by
  obtain ⟨c, hc⟩ := ModularFormClass.levelOne_weight_zero_const wForm
  have hval : ∀ w : ℂ, ∀ hw : 0 < w.im, wFun w = c := fun w hw ↦ congrFun hc ⟨w, hw⟩
  obtain ⟨B, hB0, hB⟩ := exists_norm_wFun_le
  have ht : Tendsto (fun y : ℝ ↦ B * (y ^ 20 * Real.exp (-y))) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 20).const_mul B
    rwa [mul_zero] at h
  have hle : ∀ᶠ y : ℝ in atTop, ‖c‖ ≤ B * (y ^ 20 * Real.exp (-y)) := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with y hy
    have hpos : 0 < (⟨0, y⟩ : ℂ).im := lt_of_lt_of_le one_pos hy
    have h := hB ⟨0, y⟩ hy
    rw [hval _ hpos] at h
    exact h
  have hc0 : ‖c‖ ≤ 0 := ge_of_tendsto ht hle
  rw [hval z hz, norm_le_zero_iff.mp hc0]

theorem piFun_eq_zero {z : ℂ} (hz : 0 < z.im) : piFun z = 0 := by
  have h := wFun_eq_zero hz
  unfold wFun at h
  exact (div_eq_zero_iff.mp h).resolve_right (pow_ne_zero 6 (etaEight_ne_zero hz))

theorem gFun_of_gS_zero (h : ∀ w ∈ {w : ℂ | 0 < w.im}, gS w = 0) {z : ℂ} (hz : 0 < z.im) :
    gFun z = 0 := by
  have hm : 0 < (-1 / z).im := ThetaMoments.neg_one_div_im_pos hz
  have h1 := gFun_S hm
  have e : (-1 / (-1 / z) : ℂ) = z := by
    rw [div_div_eq_mul_div]
    ring
  rw [e, h (-1 / z) hm, mul_zero] at h1
  exact h1

/-- `g` is zero on the upper half plane. -/
theorem gFun_eq_zero {z : ℂ} (hz : 0 < z.im) : gFun z = 0 := by
  have hU : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  have hUc : IsPreconnected {w : ℂ | 0 < w.im} := (convex_halfSpace_im_gt 0).isPreconnected
  have hg : AnalyticOnNhd ℂ gFun {w : ℂ | 0 < w.im} :=
    DifferentiableOn.analyticOnNhd
      (fun w hw ↦ (differentiableAt_gFun hw).differentiableWithinAt) hU
  have hgS : AnalyticOnNhd ℂ gS {w : ℂ | 0 < w.im} :=
    DifferentiableOn.analyticOnNhd
      (fun w hw ↦ (differentiableAt_gS hw).differentiableWithinAt) hU
  have hgS1 : AnalyticOnNhd ℂ (fun w : ℂ ↦ gS (w + 1)) {w : ℂ | 0 < w.im} :=
    DifferentiableOn.analyticOnNhd
      (fun w hw ↦ (differentiableAt_gS_add_one hw).differentiableWithinAt) hU
  have hprod : ∀ w ∈ {w : ℂ | 0 < w.im}, gFun w * (gS * fun w : ℂ ↦ gS (w + 1)) w = 0 := by
    intro w hw
    have h := piFun_eq_zero hw
    unfold piFun at h
    rw [mul_assoc] at h
    exact h
  rcases AnalyticOnNhd.eq_zero_or_eq_zero_of_mul_eq_zero hg (hgS.mul hgS1) hprod hUc with h | h
  · exact h z hz
  · rcases AnalyticOnNhd.eq_zero_or_eq_zero_of_mul_eq_zero hgS hgS1 h hUc with h' | h'
    · exact gFun_of_gS_zero h' hz
    · refine gFun_of_gS_zero (fun w hw ↦ ?_) hz
      have hw1 : 0 < (w - 1).im := by simpa using hw
      have h1 : gS (w - 1 + 1) = 0 := h' (w - 1) hw1
      rwa [sub_add_cancel] at h1

/-! ### TH and HT -/

/-- **TH.** `(Ψ(z) + Ψ(z + 1)) / 2 = -48 η(z)⁸ η(2z)⁸` on the upper half plane. -/
theorem theta_eq_eta {z : ℂ} (hz : 0 < z.im) :
    (thetaSix z + thetaSix (z + 1)) / 2 = -48 * (etaEight z * etaEight (2 * z)) := by
  have h := gFun_eq_zero hz
  unfold gFun thetaEven at h
  linear_combination h

theorem gCoeff_eq_zero (n : ℕ) : gCoeff n = 0 := by
  have hzero : DiskExp (fun _ : ℕ ↦ (0 : ℂ)) (fun _ : ℂ ↦ (0 : ℂ)) := by
    intro q _
    simp only [zero_mul]
    exact hasSum_zero
  have he : ∀ q : ℂ, 0 < ‖q‖ → ‖q‖ < 1 → gDisc q = (fun _ : ℂ ↦ (0 : ℂ)) q := by
    intro q hq0 hq1
    obtain ⟨z, hz, rfl⟩ := exists_qq_eq (norm_pos_iff.mp hq0) hq1
    rw [← gFun_eq_gDisc hz, gFun_eq_zero hz]
  have h := diskExp_gDisc.coeff_eq_of_eqOn hzero he
  exact congrFun h n

/-- The coefficient of even index of the theta series is `-48` times that of the eta product. -/
theorem sixCoeff_two_mul (n : ℕ) : sixCoeff (2 * n) = -48 * etaCoeff n := by
  have h := gCoeff_eq_zero n
  unfold gCoeff at h
  have h' : ((sixCoeff (2 * n) + 48 * etaCoeff n : ℤ) : ℂ) = 0 := by
    push_cast
    exact h
  have h'' : sixCoeff (2 * n) + 48 * etaCoeff n = 0 := by exact_mod_cast h'
  linarith

/-- The transfer, with the norm written `n`. -/
theorem hurwitz_transfer_aux (n : ℕ) :
    (1 / 24 : ℚ) * ∑ α ∈ hurwitzSphere n, heckeSeq (2 * α.re) (n : ℚ) 6 = (etaCoeff n : ℚ) := by
  rw [sum_heckeSeq_hurwitzSphere]
  have h2 := sum_heckeSeq_sphere (2 * n)
  have e : ((2 * n : ℕ) : ℚ) / 2 = (n : ℚ) := by
    push_cast
    ring
  rw [e] at h2
  rw [h2, sixCoeff_two_mul]
  push_cast
  ring

/-- **HT, the transfer for the Hurwitz order at every `n`.**  The twenty-fourth of the sum, over the
elements `α` of norm `n` of the Hurwitz order, of the sixth Hecke polynomial of the trace `2 re α` and
the norm, is the coefficient of `qⁿ` in `q ∏ (1 - q^m)⁸ (1 - q^(2m))⁸`. -/
theorem hurwitz_transfer (n : ℕ) :
    (1 / 24 : ℚ) * ∑ α ∈ hurwitzSphere n, heckeSeq (2 * α.re) (Quaternion.normSq α) 6 =
      (etaCoeff n : ℚ) := by
  have h1 : ∑ α ∈ hurwitzSphere n, heckeSeq (2 * α.re) (Quaternion.normSq α) 6 =
      ∑ α ∈ hurwitzSphere n, heckeSeq (2 * α.re) (n : ℚ) 6 :=
    Finset.sum_congr rfl fun α hα ↦ by rw [(mem_hurwitzSphere.mp hα).2]
  rw [h1]
  exact hurwitz_transfer_aux n

open Aperanton.JacquetLanglandsEight in
/-- The sequence of `JacquetLanglandsEight` is the sequence of the eta product at every `n`. -/
theorem hurwitzTheta8Coeff_eq (n : ℕ) : hurwitzTheta8Coeff n = (etaCoeff n : ℚ) := by
  unfold hurwitzTheta8Coeff
  rw [hurwitzTheta8Sum24_eq, ← hurwitz_transfer_aux n]
  ring

end

end Aperanton.HurwitzTransfer
