import Aperanton.SU2DecimatedInterval

set_option linter.style.header false
set_option linter.unusedDecidableInType false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.whitespace false

/-!
# The decimated row of SU(2) at the coupling 2413/20000, and the cold window up to it

Namespace `Aperanton.SU2DecimatedInterval`. The module imports `Aperanton.SU2DecimatedInterval`.

* `alphaD_2413`: `alphaD (2413 / 20000) ≤ 9999 / 10000`, from rational bounds of `mbar` at ten
  and at twelve times `2413/20000`, of `etaD`, of `rhoW`, and of `π` from below (`Real.pi_gt_d4`).
* `cold_window_2413`: there is `N₁` with
  `swapDefect4D SU2Group (charPlaq SU2Group su2FundRep) β N ≤ 1/80` for every `N ≥ N₁` and every
  `0 ≤ β ≤ 2413/20000`: `cold_window_of_row` at `b = 2413/20000` and `q = 9999/10000`.

Root 497 holds the window `0 ≤ β ≤ 241/2000` (`su2_cold_window_le_241`).
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.SimpleLieSharpRateAndE8Group4D

namespace Aperanton.SU2DecimatedInterval

theorem alphaD_2413 : alphaD (2413 / 20000) ≤ 9999 / 10000 := by
  have hm10 : mbar (10 * (2413 / 20000)) ≤ 285263 / 1000000 := by
    unfold mbar
    have hs : (2229445 / 1000000 : ℝ) ≤ Real.sqrt (4 + 2 / 3 * (10 * (2413 / 20000)) ^ 2) :=
      Real.le_sqrt_of_sq_le (by norm_num)
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hm12 : mbar (12 * (2413 / 20000)) ≤ 334889 / 1000000 := by
    unfold mbar
    have hs : (2323234 / 1000000 : ℝ) ≤ Real.sqrt (4 + 2 / 3 * (12 * (2413 / 20000)) ^ 2) :=
      Real.le_sqrt_of_sq_le (by norm_num)
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hm10' := mbar_nonneg (by norm_num : (0 : ℝ) ≤ 10 * (2413 / 20000))
  have hm12' := mbar_nonneg (by norm_num : (0 : ℝ) ≤ 12 * (2413 / 20000))
  have he0 := etaD_nonneg (by norm_num : (0 : ℝ) ≤ 2413 / 20000)
  have he : etaD (2413 / 20000) ≤ 787 / 1000000 := by
    have h1 : mbar (10 * (2413 / 20000)) ^ 2 ≤ (285263 / 1000000) ^ 2 :=
      pow_le_pow_left₀ hm10' hm10 2
    unfold etaD
    linarith
  have hρ : rhoW (12 * etaD (2413 / 20000)) ≤ 101431 / 100000 := by
    unfold rhoW
    have hx0 : 0 ≤ 12 * etaD (2413 / 20000) := by linarith
    have hx1 : 12 * etaD (2413 / 20000) ≤ 9444 / 1000000 := by linarith
    have hexp := Real.exp_bound_div_one_sub_of_interval hx0 (by linarith)
    have h2 : 1 / (1 - 12 * etaD (2413 / 20000)) ≤ 1 / (1 - 9444 / 1000000) :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    have h3 : (1 : ℝ) / (1 - 9444 / 1000000) ≤ 100954 / 100000 := by norm_num
    linarith
  have hpi := Real.pi_gt_d4
  have hπ8 : 8 / (3 * Real.pi) ≤ 8 / 3 * (31832 / 100000) := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hπ4 : 4 / (3 * Real.pi) ≤ 4 / 3 * (31832 / 100000) := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hπ80 : (0 : ℝ) ≤ 8 / (3 * Real.pi) := by positivity
  have hπ40 : (0 : ℝ) ≤ 4 / (3 * Real.pi) := by positivity
  -- the two products
  have hA1 : 8 / (3 * Real.pi) * (2413 / 20000 * mbar (10 * (2413 / 20000))) ≤
      8 / 3 * (31832 / 100000) * (2413 / 20000 * (285263 / 1000000)) :=
    mul_le_mul hπ8 (mul_le_mul_of_nonneg_left hm10 (by norm_num))
      (mul_nonneg (by norm_num) hm10') (by norm_num)
  have hA : rhoW (12 * etaD (2413 / 20000)) *
      (8 / (3 * Real.pi) * (2413 / 20000 * mbar (10 * (2413 / 20000)))) ≤
      101431 / 100000 * (8 / 3 * (31832 / 100000) * (2413 / 20000 * (285263 / 1000000))) :=
    mul_le_mul hρ hA1 (mul_nonneg hπ80 (mul_nonneg (by norm_num) hm10')) (by norm_num)
  have hB1 : 4 / (3 * Real.pi) * (2413 / 20000 : ℝ) ^ 2 ≤
      4 / 3 * (31832 / 100000) * (2413 / 20000) ^ 2 :=
    mul_le_mul_of_nonneg_right hπ4 (by norm_num)
  have hB : rhoW (12 * etaD (2413 / 20000)) * (4 / (3 * Real.pi) * (2413 / 20000 : ℝ) ^ 2) ≤
      101431 / 100000 * (4 / 3 * (31832 / 100000) * (2413 / 20000) ^ 2) :=
    mul_le_mul hρ hB1 (mul_nonneg hπ40 (by norm_num)) (by norm_num)
  unfold alphaD cDir cMed
  have hnum : 12 * (101431 / 100000 * (8 / 3 * (31832 / 100000) *
        (2413 / 20000 * (285263 / 1000000))) + 787 / 1000000) +
      90 * (101431 / 100000 * (4 / 3 * (31832 / 100000) * (2413 / 20000) ^ 2) +
        787 / 1000000) ≤ (9999 / 10000 : ℝ) := by norm_num
  linarith

theorem cold_window_2413 :
    ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ 2413 / 20000 →
      swapDefect4D SU2Group (charPlaq SU2Group su2FundRep) β N ≤ 1 / 80 :=
  cold_window_of_row (by norm_num) (by norm_num) (by norm_num) alphaD_2413

end Aperanton.SU2DecimatedInterval
