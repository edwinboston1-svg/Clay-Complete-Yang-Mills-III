/-
  PerfectDecimationProbe.lean -- the ACCEPTED side of the probe of the landing of `0.241`
  (`Aperanton/PerfectDecimation`, Parts II to IV, and `Aperanton/Su2OneLinkSharpRow4D`, Part 8;
  the stake is section 31 of the EXOTHEN II page).

  K1: equality in both Turán inequalities at `κ = 0` (the two theorems, read against each other).
  K2: the row's number at `t = 241/2000`, two-sided: `0.9969 ≤ alphaD (241/2000) ≤ 0.9973`; the
      reading of the stake is `0.997069022`.
  K3: `π/48 < 241/2000`: the window contains the window of Part 7 of `Su2OneLinkSharpRow4D`.
  K4: the two constants of the row vanish at `t = 0`.
  K5: the matrix of the row is the one the stake writes, by `rfl`; ROW used from outside.
  K6: the closing statement, used from outside as stated.
-/
import Aperanton.PerfectDecimation

set_option autoImplicit false

open MeasureTheory
open scoped Matrix
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.LinkForceSchwingerDyson4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.OneLinkDobrushinColdWindow4D
open Aperanton.Su2OneLinkSharpRow4D Aperanton.PerfectCoverDecimation4D

/-- K1: at `κ = 0` both Turán inequalities are equalities. -/
theorem k1_turan_equalities :
    3 * hbJ 2 0 = (2 + Real.sqrt (4 + (0 : ℝ) ^ 2)) * hbJ 4 0 ∧
      (2 + Real.sqrt (4 + 2 / 3 * (0 : ℝ) ^ 2)) * hbJ 4 0 = 3 * hbJ 2 0 := by
  have hl := turan_lower (le_refl (0 : ℝ))
  have hu := turan_upper (le_refl (0 : ℝ))
  have h4 : Real.sqrt (4 + (0 : ℝ) ^ 2) = 2 := by
    rw [show (4 + (0 : ℝ) ^ 2) = 2 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have h4' : Real.sqrt (4 + 2 / 3 * (0 : ℝ) ^ 2) = 2 := by
    rw [show (4 + 2 / 3 * (0 : ℝ) ^ 2) = 2 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [h4] at hl ⊢
  rw [h4'] at hu ⊢
  constructor <;> linarith

/-- K2: the row's number at the end of the window, from below and from above. -/
theorem k2_alphaD_two_sided :
    9969 / 10000 ≤ alphaD (241 / 2000) ∧ alphaD (241 / 2000) ≤ 9973 / 10000 := by
  refine ⟨?_, alphaD_le⟩
  have hm10 : (284943 / 1000000 : ℝ) ≤ mbar (10 * (241 / 2000)) := by
    unfold mbar
    have hs : Real.sqrt (4 + 2 / 3 * (10 * (241 / 2000 : ℝ)) ^ 2) ≤ 222891 / 100000 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hs0 := Real.sqrt_nonneg (4 + 2 / 3 * (10 * (241 / 2000 : ℝ)) ^ 2)
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hm12 : (334529 / 1000000 : ℝ) ≤ mbar (12 * (241 / 2000)) := by
    unfold mbar
    have hs : Real.sqrt (4 + 2 / 3 * (12 * (241 / 2000 : ℝ)) ^ 2) ≤ 232249 / 100000 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hs0 := Real.sqrt_nonneg (4 + 2 / 3 * (12 * (241 / 2000 : ℝ)) ^ 2)
    rw [le_div_iff₀ (by linarith)]
    linarith
  have he : (78319 / 100000000 : ℝ) ≤ etaD (241 / 2000) := by
    have h1 : (284943 / 1000000 : ℝ) ^ 2 ≤ mbar (10 * (241 / 2000)) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hm10 2
    unfold etaD
    linarith
  have hρ : (1014097 / 1000000 : ℝ) ≤ rhoW (12 * etaD (241 / 2000)) := by
    unfold rhoW
    have hexp := Real.add_one_le_exp (12 * etaD (241 / 2000))
    linarith
  have hpi := Real.pi_lt_d6
  have hpos := Real.pi_pos
  have hπ8 : 8 / 3 * (318309 / 1000000 : ℝ) ≤ 8 / (3 * Real.pi) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hπ4 : 4 / 3 * (318309 / 1000000 : ℝ) ≤ 4 / (3 * Real.pi) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hπ80 : (0 : ℝ) ≤ 8 / (3 * Real.pi) := by positivity
  have hπ40 : (0 : ℝ) ≤ 4 / (3 * Real.pi) := by positivity
  have hρ0 : (0 : ℝ) ≤ rhoW (12 * etaD (241 / 2000)) := le_trans (by norm_num) hρ
  have hA1 : 8 / 3 * (318309 / 1000000 : ℝ) * (241 / 2000 * (284943 / 1000000)) ≤
      8 / (3 * Real.pi) * (241 / 2000 * mbar (10 * (241 / 2000))) :=
    mul_le_mul hπ8 (mul_le_mul_of_nonneg_left hm10 (by norm_num)) (by norm_num) hπ80
  have hA : 1014097 / 1000000 *
        (8 / 3 * (318309 / 1000000 : ℝ) * (241 / 2000 * (284943 / 1000000))) ≤
      rhoW (12 * etaD (241 / 2000)) *
        (8 / (3 * Real.pi) * (241 / 2000 * mbar (10 * (241 / 2000)))) :=
    mul_le_mul hρ hA1 (by norm_num) hρ0
  have hB1 : 4 / 3 * (318309 / 1000000 : ℝ) * (241 / 2000) ^ 2 ≤
      4 / (3 * Real.pi) * (241 / 2000 : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_right hπ4 (by norm_num)
  have hB : 1014097 / 1000000 * (4 / 3 * (318309 / 1000000 : ℝ) * (241 / 2000) ^ 2) ≤
      rhoW (12 * etaD (241 / 2000)) * (4 / (3 * Real.pi) * (241 / 2000 : ℝ) ^ 2) :=
    mul_le_mul hρ hB1 (by norm_num) hρ0
  unfold alphaD cDir cMed
  have hnum : (9969 / 10000 : ℝ) ≤
      12 * (1014097 / 1000000 *
          (8 / 3 * (318309 / 1000000) * (241 / 2000 * (284943 / 1000000))) +
        78319 / 100000000) +
      90 * (1014097 / 1000000 * (4 / 3 * (318309 / 1000000) * (241 / 2000) ^ 2) +
        78319 / 100000000) := by norm_num
  linarith

/-- K3: the window of Part 7 of `Su2OneLinkSharpRow4D` is inside this one. -/
theorem k3_window_contains : Real.pi / 48 < 241 / 2000 := by
  have := Real.pi_lt_d2
  linarith

/-- K4: the two constants of the row vanish at `t = 0`. -/
theorem k4_constants_at_zero : cDir 0 = 0 ∧ cMed 0 = 0 := by
  have h : etaD 0 = 0 := by simp [etaD]
  constructor
  · simp [cDir, h]
  · simp [cMed, h]

/-- K5: the matrix of the row is the one the stake writes. -/
example {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (t : ℝ) (x y : KeptLink N) :
    decimC t x y =
      if x = y then 0 else
        cDir t * ((∑ a : CoverLink N, triPlaq a.1 x.1 y.1 : ℕ) : ℝ) +
          cMed t * ((∑ a : CoverLink N, medPlaq a.1 x.1 y.1 : ℕ) : ℝ) := rfl

/-- K5: ROW, used from outside as stated. -/
example {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (h3 : ∀ μ : Fin 4, 3 ≤ N μ)
    (hE : ∀ μ : Fin 4, Even (N μ)) {t : ℝ} (ht : 0 ≤ t) :
    Measure.Interdep (probHaar SU2Group)
      (decimatedWeight (charPlaq SU2Group su2FundRep) t : (KeptLink N → SU2Group) → ℝ)
      (decimC t) :=
  su2_decimated_interdep h3 hE ht

/-- K6: the closing statement, used from outside as stated. -/
example :
    ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ 241 / 2000 →
      swapDefect4D SU2Group (charPlaq SU2Group su2FundRep) β N ≤ 1 / 80 :=
  su2_cold_window_le_241

#print axioms k1_turan_equalities
#print axioms k2_alphaD_two_sided
#print axioms k3_window_contains
#print axioms k4_constants_at_zero
#print axioms su2_decimated_interdep
#print axioms su2_cold_window_le_241
