/-
  Aperanton/OneStepAbelianControl4D.lean -- THE ABELIAN ROW IN THE KERNEL: THEOREM O AND THE SCHEDULE
  WITH A TOLERANCE HOLD ON THE CIRCLE GROUP.

  The page: DOCS/III-THE-AFFINE-NODE-THE-EDGE-FORM-OF-THE-EXTENDED-DIAGRAM-AND-THE-DUAL-COXETER-NUMBER.md,
  section 6 (staked before this module, commit 389ab55342); prediction F6.

  `circleRe`: the real part on the circle group.
  `isCentralSym_circleRe`: continuous, invariant under conjugation and inversion.
  `integral_circleRe`: its Haar mean is `0` (the translation by `-1` changes its sign).
  `circleRe_one`: its value at the identity is not `0`.
  `circle_one_step_inequality`: Theorem O (`one_step_inequality`) at the circle.
  `circle_interval_one_rung`: every open interval of couplings holds one with a positive lattice
     variance functional (`interval_one_rung`) at the circle.

  WHAT THIS SAYS.  The nonzero connected correlation at strong coupling and the schedule near any
  prescribed one are properties of every compact group, the abelian ones included.  They are on
  both sides of the line a proof of the gap must draw.

  What is NOT in this module.  Any statement at weak coupling.  The four-dimensional continuum gap
  is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.OneStepInterval4D

set_option linter.style.header false
set_option maxSynthPendingDepth 3
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

open Filter Topology MeasureTheory

namespace Aperanton.OneStep4D

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Psychrotes Aperanton.Peristrophe
open Aperanton.PlaquetteFourthCumulant4D Aperanton.PlaquetteSliceCumulant4D
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D

noncomputable section

/-- The real part on the circle group. -/
def circleRe (z : Circle) : ℝ := (z : ℂ).re

theorem isCentralSym_circleRe : IsCentralSym circleRe where
  cont := Complex.continuous_re.comp continuous_subtype_val
  conj := fun g u ↦ by rw [mul_comm g u, mul_inv_cancel_right]
  inv := fun u ↦ by
    unfold circleRe
    rw [Circle.coe_inv_eq_conj, Complex.conj_re]

/-- **THE HAAR MEAN OF THE REAL PART ON THE CIRCLE IS `0`.** -/
theorem integral_circleRe : ∫ z : Circle, circleRe z ∂(probHaar Circle) = 0 := by
  have hneg : ∀ z : Circle, circleRe ((-1 : Circle) * z) = -circleRe z := by
    intro z
    unfold circleRe
    rw [neg_one_mul, Circle.coe_neg, Complex.neg_re]
  have h := integral_mul_left_eq_self (μ := probHaar Circle) circleRe (-1 : Circle)
  simp only [hneg] at h
  rw [integral_neg] at h
  linarith

theorem circleRe_one : circleRe 1 ≠ 0 := by
  unfold circleRe
  rw [Circle.coe_one, Complex.one_re]
  exact one_ne_zero

section Lattice

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- **THEOREM O ON THE CIRCLE GROUP.** -/
theorem circle_one_step_inequality (hN : ∀ μ : Fin 4, 3 ≤ N μ) (hev : ∀ μ : Fin 4, 2 ∣ N μ)
    {n : ℕ} (hN0 : N 0 = 2 * n) (hn : 8 ≤ n) {a : ℝ} (ha : 0 < a) (y : Sym)
    {R t₀ : ℝ} (hR : 0 < R)
    (hbdd : ∀ v : Spacetime4, y.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hpos : ∀ v : Spacetime4, y.1 v ≠ 0 → t₀ ≤ v 0)
    (hlow : ((2 : ℕ) : ℝ) * a ≤ t₀) (hhigh : R + ((2 : ℕ) : ℝ) * a < (n : ℝ) * a)
    {σ : Site4D N} (hσ : (σ 0).val = 2) (hcσ : cellCoeffR N a y.1 σ ≠ 0) :
    ∃ b₁ : ℝ, 0 < b₁ ∧ ∀ β : ℝ, 0 < β → β ≤ b₁ →
      0 < Aperanton.ClaySpecZeroPropagation4D.conn N a (plaqCellField circleRe) circleRe β
        (MvPolynomial.X y) (MvPolynomial.X y) :=
  one_step_inequality hN hev hN0 hn isCentralSym_circleRe integral_circleRe circleRe_one ha y hR
    hbdd hpos hlow hhigh hσ hcσ

/-- **EVERY OPEN INTERVAL OF COUPLINGS HOLDS A GOOD ONE, ON THE CIRCLE GROUP.** -/
theorem circle_interval_one_rung (hN : ∀ μ : Fin 4, 3 ≤ N μ) (hev : ∀ μ : Fin 4, 2 ∣ N μ)
    {n : ℕ} (hN0 : N 0 = 2 * n) (hn : 8 ≤ n) {a : ℝ} (ha : 0 < a) (x : Sym) {R t₀ : ℝ}
    (hR : 0 < R) (ht₀ : 0 < t₀)
    (hbdd : ∀ v : Spacetime4, x.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hpos : ∀ v : Spacetime4, x.1 v ≠ 0 → t₀ ≤ v 0)
    (hre : ∀ v : Spacetime4, 0 ≤ (x.1 v).re) {k : ℕ} (hk : 1 ≤ k)
    (hlayer : ((k : ℝ) + 1) * a ≤ t₀) (vstar : Spacetime4) (hvpos : 0 < (x.1 vstar).re)
    (hvlayer : ⌊vstar 0 / a⌋ = (k : ℤ) + 1)
    (hroom : R + a * (2 * (k : ℝ) + 2) < (n : ℝ) * a) {c d : ℝ} (hcd : c < d) :
    ∃ β : ℝ, c < β ∧ β < d ∧ 0 < Aperanton.ClaySpecLatticeVariance4D.latVar circleRe β N a
      (plaqCellField circleRe) R hR t₀ ht₀ x.1 hbdd hpos :=
  interval_one_rung hN hev hN0 hn isCentralSym_circleRe integral_circleRe circleRe_one ha x hR
    ht₀ hbdd hpos hre hk hlayer vstar hvpos hvlayer hroom hcd

end Lattice

end

end Aperanton.OneStep4D

#print axioms Aperanton.OneStep4D.isCentralSym_circleRe
#print axioms Aperanton.OneStep4D.integral_circleRe
#print axioms Aperanton.OneStep4D.circle_one_step_inequality
#print axioms Aperanton.OneStep4D.circle_interval_one_rung
