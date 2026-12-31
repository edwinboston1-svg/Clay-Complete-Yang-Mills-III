/-
  LayerReflectionCharProbe.lean -- known answers K72 for the module LayerReflectionChar4D
  (the Clay spec page's section 107, staked `2da8a2c36b`; there K-LX and K-LF6).

    K72a  three values of the coefficient of a pattern of parts in `Re (z₁ z₂ conj z₃ conj z₄)`,
          worked by hand on the page before the file existed: the pattern of four imaginary
          parts has the coefficient `+1` (`i⁴ = 1`, and the two conjugates give `(-1)²`); the
          pattern imaginary, real, imaginary, real has `+1` (`i² = -1`, one conjugate); the
          pattern real, real, imaginary, imaginary has `-1` (`i² = -1`, two conjugates).
    K72b  the count of the expansion at dimension two is `128 = 8 · 2⁴`.
    K72c  (iii) for the fundamental representation of SU(2), the weight of the kernel's Wilson
          action: the constant is `128 · shiftConst 4 β 8 · exp (8 β)` (K-LF6 of the page).
  Expected: accepted; the `#print axioms` lines within [propext, Classical.choice, Quot.sound].
-/
import Aperanton.LayerReflectionChar4D

open Aperanton.LatticeGaugeModel4D Aperanton.PositiveFormShift
open Aperanton.LayerReflectionConfig4D Aperanton.LayerReflectionChar4D

namespace Aperanton.Probes.LayerReflectionChar

/-- K72a, the pattern of four imaginary parts. -/
theorem k72a_iiii : charLam4 (true, true, true, true) = 1 := rfl

/-- K72a, the pattern imaginary, real, imaginary, real. -/
theorem k72a_irir : charLam4 (true, false, true, false) = 1 := rfl

/-- K72a, the pattern real, real, imaginary, imaginary. -/
theorem k72a_rrii : charLam4 (false, false, true, true) = -1 := rfl

/-- K72b. -/
theorem k72b :
    ∑ a : (Fin 2 × Fin 2 × Fin 2 × Fin 2) × (Bool × Bool × Bool × Bool), charLam4 a.2 ^ 2 =
      128 := by
  rw [sum_charLam_sq]
  norm_num

/-- K72c. -/
theorem k72c {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {Ms : Fin 3 → ℕ} {m : ℕ}
    (hN : N = cons4 (2 * (m + 1)) Ms) (hm : 0 < m) (h2 : ∀ μ : Fin 4, μ ≠ 0 → 2 ≤ N μ)
    {β : ℝ} (hβ : 0 < β) (p : Plaquette4D N) (hp0 : p.1 0 = 0) (hp1 : p.2.1.1 ≠ 0)
    {F : (Link4D N → SU2Group) → ℝ} (hF : Continuous F) (hFs : ReadsHalf m F)
    (hFg : EndInv m F) :
    (ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N
          (fun U ↦ F U * charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p)) -
        ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N F *
          ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N
            (fun U ↦ charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p))) ^ 2 ≤
      (128 * shiftConst 4 β 8 * Real.exp (β * 8)) *
        (ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N
            (fun U ↦ F (layerRefl U) * F U) -
          ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N F ^ 2) := by
  have h := layer_refl_plaq_cov_sq_le_char hN hm h2 su2FundRep hβ p hp0 hp1 hF hFs hFg
  have e1 : (8 : ℝ) * ((2 : ℕ) : ℝ) ^ 4 = 128 := by norm_num
  have e2 : (4 : ℝ) * ((2 : ℕ) : ℝ) = 8 := by norm_num
  rw [e1, e2] at h
  exact h

end Aperanton.Probes.LayerReflectionChar

#print axioms Aperanton.Probes.LayerReflectionChar.k72a_iiii
#print axioms Aperanton.Probes.LayerReflectionChar.k72b
#print axioms Aperanton.Probes.LayerReflectionChar.k72c
