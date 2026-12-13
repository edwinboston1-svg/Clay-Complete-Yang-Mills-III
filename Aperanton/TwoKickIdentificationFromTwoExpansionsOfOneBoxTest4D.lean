/-
  Aperanton.TwoKickIdentificationFromTwoExpansionsOfOneBoxTest4D
  The algebra of the identification of the two kicks (S1, the drift's two coefficients): the
  same box test expanded at fixed volume and after s blocking steps, its two inverse-coupling
  coefficients compared, pins the cumulative kicks B_s and C_s up to bounded errors; kicks that
  converge exponentially have the limits those cumulative sums dictate.
-/
import Aperanton.LastColdTwoLoopStepsFromOneStepMatchingOfBoxTests4D

set_option linter.style.header false

/-!
# The identification of the two kicks from two expansions of one box test

OpenAI's *Sharp mass bounds for the two-dimensional O(4) model* (2026-09-23, Section 6) identifies
the two coefficients of its kinetic drift by computing one finite-volume box test twice: by an
ordinary Laplace expansion at fixed volume, where the doubling cancels the bulk and leaves
logarithms of the side; and after `s` exact blocking steps, where the coefficients are bounded
uniformly in `s`. Writing `A(s)`, `Z(s)` for the coefficients of `β⁻¹`, `β⁻²` of the box test at
the side `n_s`, the blocked expansion gives `A(s) = D₀ B_s + X_s` and
`Z(s) = D₀ (C_s − B_s²/2) − B_s X_s + Y_s`, with `B_s`, `C_s` the cumulative kicks and
`|X_s|, |Y_s|` bounded. This module proves the comparison:

* `abs_cumulativeKick_one_le`: `|A(s) + a log n_s| ≤ K₁` and `|X_s| ≤ K₂` give
  `|B_s + (a/D₀) log n_s| ≤ (K₁ + K₂)/D₀`;
* `secondCoefficient_add_sq_eq`: `Z + A²/(2D₀) = D₀ C_s + Y_s + X_s²/(2D₀)` exactly (the `B_s²` and
  `B_s X_s` terms cancel);
* `abs_cumulativeKick_two_le`: `|Z(s) + A(s)²/(2D₀) + b log n_s| ≤ K₃`, `|X_s| ≤ K₂`, `|Y_s| ≤ K₄`
  give `|C_s + (b/D₀) log n_s| ≤ (K₃ + K₄ + K₂²/(2D₀))/D₀`;
* `kickLimit_eq_of_cumulative`: kicks with `|α_h − α_∞| ≤ C ρ^h`, `0 ≤ ρ < 1`, and cumulative sums
  `|Σ_{h<s} α_h + γ s| ≤ K` at every `s` have `α_∞ = −γ`.
-/

set_option autoImplicit false

namespace Aperanton.TwoKickIdentificationFromTwoExpansionsOfOneBoxTest4D

open Finset

/-- **The first cumulative kick.** The bare logarithm of the first coefficient and the blocked form
`A = D₀ B + X` pin `B` to `−(a/D₀) log n` within `(K₁ + K₂)/D₀`. -/
theorem abs_cumulativeKick_one_le {A B X a D₀ K₁ K₂ logn : ℝ} (hD : 0 < D₀)
    (hbare : |A + a * logn| ≤ K₁) (hblock : A = D₀ * B + X) (hX : |X| ≤ K₂) :
    |B + a / D₀ * logn| ≤ (K₁ + K₂) / D₀ := by
  have key : B + a / D₀ * logn = ((A + a * logn) - X) / D₀ := by
    rw [hblock]
    field_simp
    ring
  rw [key, abs_div, abs_of_pos hD]
  apply div_le_div_of_nonneg_right _ hD.le
  have h1 := abs_le.mp hbare
  have h2 := abs_le.mp hX
  rw [abs_le]
  constructor <;> linarith

/-- **The exact cancellation.** With `A = D₀ B + X` and `Z = D₀ (C − B²/2) − B X + Y`,
`Z + A²/(2D₀) = D₀ C + Y + X²/(2D₀)`. -/
theorem secondCoefficient_add_sq_eq {A Z B C X Y D₀ : ℝ} (hD : 0 < D₀)
    (hA : A = D₀ * B + X) (hZ : Z = D₀ * (C - B ^ 2 / 2) - B * X + Y) :
    Z + A ^ 2 / (2 * D₀) = D₀ * C + Y + X ^ 2 / (2 * D₀) := by
  rw [hA, hZ]
  field_simp
  ring

/-- **The second cumulative kick.** The bare logarithm of `Z + A²/(2D₀)` and the blocked forms pin
`C` to `−(b/D₀) log n` within `(K₃ + K₄ + K₂²/(2D₀))/D₀`. -/
theorem abs_cumulativeKick_two_le {A Z B C X Y b D₀ K₂ K₃ K₄ logn : ℝ} (hD : 0 < D₀)
    (hA : A = D₀ * B + X) (hZ : Z = D₀ * (C - B ^ 2 / 2) - B * X + Y)
    (hbare : |Z + A ^ 2 / (2 * D₀) + b * logn| ≤ K₃) (hX : |X| ≤ K₂) (hY : |Y| ≤ K₄) :
    |C + b / D₀ * logn| ≤ (K₃ + K₄ + K₂ ^ 2 / (2 * D₀)) / D₀ := by
  have hcanc := secondCoefficient_add_sq_eq hD hA hZ
  have key : C + b / D₀ * logn =
      ((Z + A ^ 2 / (2 * D₀) + b * logn) - Y - X ^ 2 / (2 * D₀)) / D₀ := by
    rw [hcanc]
    field_simp
    ring
  have hX2 : X ^ 2 / (2 * D₀) ≤ K₂ ^ 2 / (2 * D₀) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h0 : 0 ≤ |X| := abs_nonneg X
    have := mul_le_mul hX hX h0 (h0.trans hX)
    calc X ^ 2 = |X| * |X| := by rw [abs_mul_abs_self, sq]
      _ ≤ K₂ * K₂ := this
      _ = K₂ ^ 2 := by ring
  have hX2' : 0 ≤ X ^ 2 / (2 * D₀) := by positivity
  rw [key, abs_div, abs_of_pos hD]
  apply div_le_div_of_nonneg_right _ hD.le
  have h1 := abs_le.mp hbare
  have h2 := abs_le.mp hY
  rw [abs_le]
  constructor <;> linarith

/-- **The limit of the kicks.** Kicks converging at the rate `C ρ^h` (`0 ≤ ρ < 1`) whose cumulative
sums stay within `K` of `−γ s` at every `s` converge to `−γ`. -/
theorem kickLimit_eq_of_cumulative {α : ℕ → ℝ} {αinf γ C K ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hconv : ∀ h, |α h - αinf| ≤ C * ρ ^ h)
    (hcum : ∀ s, |(∑ h ∈ range s, α h) + γ * s| ≤ K) :
    αinf = -γ := by
  have hC : 0 ≤ C := by
    have := (abs_nonneg _).trans (hconv 0)
    simpa using this
  have hgeom : ∀ s, ∑ h ∈ range s, |α h - αinf| ≤ C / (1 - ρ) := by
    intro s
    calc ∑ h ∈ range s, |α h - αinf| ≤ ∑ h ∈ range s, C * ρ ^ h :=
          sum_le_sum fun h _ => hconv h
      _ = C * ∑ h ∈ range s, ρ ^ h := by rw [mul_sum]
      _ ≤ C * (1 / (1 - ρ)) := by
          apply mul_le_mul_of_nonneg_left _ hC
          have hpos : 0 < 1 - ρ := by linarith
          have hne : ρ - 1 ≠ 0 := (sub_neg.mpr hρ1).ne
          rw [geom_sum_eq (by linarith : ρ ≠ 1)]
          have e : (ρ ^ s - 1) / (ρ - 1) = (1 - ρ ^ s) / (1 - ρ) := by
            rw [div_eq_div_iff hne hpos.ne']
            ring
          rw [e]
          apply div_le_div_of_nonneg_right _ hpos.le
          linarith [pow_nonneg hρ0 s]
      _ = C / (1 - ρ) := by ring
  by_contra hne
  have hd : 0 < |αinf + γ| := abs_pos.mpr (fun h => hne (by linarith))
  obtain ⟨s, hs⟩ := exists_nat_gt ((K + C / (1 - ρ)) / |αinf + γ|)
  have hsum : (∑ h ∈ range s, α h) + γ * s =
      (s : ℝ) * (αinf + γ) + ∑ h ∈ range s, (α h - αinf) := by
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    ring
  have hdev : |∑ h ∈ range s, (α h - αinf)| ≤ C / (1 - ρ) :=
    (abs_sum_le_sum_abs _ _).trans (hgeom s)
  have hbig : (K + C / (1 - ρ)) < (s : ℝ) * |αinf + γ| := by
    rwa [div_lt_iff₀ hd] at hs
  have hcs := hcum s
  rw [hsum] at hcs
  have htri : (s : ℝ) * |αinf + γ| ≤
      |(s : ℝ) * (αinf + γ) + ∑ h ∈ range s, (α h - αinf)| +
        |∑ h ∈ range s, (α h - αinf)| := by
    have := abs_sub_le ((s : ℝ) * (αinf + γ) + ∑ h ∈ range s, (α h - αinf))
      0 (∑ h ∈ range s, (α h - αinf))
    have e : |(s : ℝ) * (αinf + γ)| = (s : ℝ) * |αinf + γ| := by
      rw [abs_mul, Nat.abs_cast]
    have e2 : (s : ℝ) * (αinf + γ) =
        ((s : ℝ) * (αinf + γ) + ∑ h ∈ range s, (α h - αinf)) -
          ∑ h ∈ range s, (α h - αinf) := by ring
    calc (s : ℝ) * |αinf + γ| = |(s : ℝ) * (αinf + γ)| := e.symm
      _ = |((s : ℝ) * (αinf + γ) + ∑ h ∈ range s, (α h - αinf)) -
            ∑ h ∈ range s, (α h - αinf)| := by rw [← e2]
      _ ≤ |(s : ℝ) * (αinf + γ) + ∑ h ∈ range s, (α h - αinf)| +
            |∑ h ∈ range s, (α h - αinf)| := abs_sub _ _
  linarith

end Aperanton.TwoKickIdentificationFromTwoExpansionsOfOneBoxTest4D
