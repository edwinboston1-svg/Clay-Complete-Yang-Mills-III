/-
  Aperanton.LinkNormalisationSecondDerivativeFromWordJets4D
  For a finite family of words through the unit with first derivative curves and second derivatives
  at 0, and a link exponent r times the sum of the characters of the words times the coarse value,
  the second derivative at 0 of the logarithm of the normalisation is given by the first
  derivatives alone: d (r n) (log N)''(0) = -E[charPlaq] r ((r n) sum |m1|^2 - r |sum m1|^2); the
  lattice's link action is one case; a step on the route to S1 that proves no statement of the
  seven.
-/
import Aperanton.SecondDerivativeOfTheLogOfALinkNormalisationAtTheUnit4D
import Aperanton.VelocitiesOfWordsAndCharacterSecondDerivativeAtAUnitStart4D

set_option linter.style.header false

/-
  Aperanton.LinkNormalisationSecondDerivativeFromWordJets4D
  The second derivative of the logarithm of a link's normalisation, for an exponent that is a
  multiple of a sum of characters of words `x π e * v`, read off the two derivatives of the
  matrices of the words at a unit start. FROM the modules before it and root 1215's unitarity
  differentiated twice; no hypothesis on Wilson's weight.
-/

/-!
The second derivative of the logarithm of a link's normalisation from the jets of its words.

WHAT IT BINDS. `charPlaq G R`, `probHaar G`, the mean `linkTiltMean`, the Frobenius norm, root
1211's derivative of a real trace (`hasDerivAt_re_trace_entry`), root 1215's
`re_trace_second_deriv_of_unitary_curve`, and `card_mul_deriv_deriv_log_linkNorm_of_paths_eq`.

WHAT IT PROVES. `WJ1`: the derivative of `e ↦ Re tr (M e C)` and of `e ↦ charPlaq (x e * v)`
from the derivatives of the entries. `WJ2`: for a finite family of curves `x π` of group
elements whose matrices pass through the unit at `0`, with a first derivative curve `m₁ π` and
a second derivative `m₂ π` at `0`, and the exponent `h v e = r Σ charPlaq (x π e * v)` with two
derivative curves in `e` (continuous in `v`, bounded):
`d (r n) (log ∫ exp (h v e) dv)'' (0)
  = −E[charPlaq] r ((r n) Σ ‖m₁ π 0‖² − r ‖Σ m₁ π 0‖²)`,
`n` the number of words, the mean under the link measure at the sharpness `r n`. The second
derivatives `m₂ π` do not appear on the right: unitarity gives `Re tr (m₂ π) = −‖m₁ π 0‖²`.

ITS STRENGTH. Every compact group, every Schur-irreducible continuous unitary carrier of
dimension `d ≠ 0`; the sum of the velocities `m₁ π 0` must be a skew-Hermitian generator of a
one-parameter subgroup. The lattice's link action is the case `x π e` the inverse stapled path
under the right move, `r = a / 192`. It is a step on the route to the first marked statement
(Task B1) and proves no statement of the seven.

THE DOMAIN. A compact Hausdorff second countable group with its Borel sets and its Haar
probability measure; a finite family of words.
-/

namespace Aperanton.LinkNormalisationSecondDerivativeFromWordJets4D

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.ParametricJetsOfUnitaryWordsUnderOneParameterRightMoves4D
open Aperanton.VelocitiesOfWordsAndCharacterSecondDerivativeAtAUnitStart4D
open Aperanton.WardIdentityOfTheLinkMeasureAlongAOneParameterSubgroup4D
open Aperanton.SecondDerivativeOfTheLogOfALinkNormalisationAtTheUnit4D

/-- **`WJ1` (`hasDerivAt_re_trace_mul_const`).** The real trace of a matrix curve times a fixed
    matrix has the real trace of the derivative times that matrix as its derivative. -/
theorem hasDerivAt_re_trace_mul_const {d : ℕ} {M : ℝ → Matrix (Fin d) (Fin d) ℂ}
    {M' : Matrix (Fin d) (Fin d) ℂ} {ε : ℝ} (C : Matrix (Fin d) (Fin d) ℂ)
    (hM : ∀ i j, HasDerivAt (fun e : ℝ ↦ M e i j) (M' i j) ε) :
    HasDerivAt (fun e : ℝ ↦ (Matrix.trace (M e * C)).re) ((Matrix.trace (M' * C)).re) ε := by
  refine hasDerivAt_re_trace_entry (M := fun e : ℝ ↦ M e * C) (M' := M' * C) fun i j ↦ ?_
  simp only [Matrix.mul_apply]
  exact HasDerivAt.fun_sum fun k _ ↦ (hM i k).mul_const (C k j)

/-- **`WJ1` (`hasDerivAt_charPlaq_mul_right`).** The character of a curve of group elements
    times a fixed element: its derivative is `Re tr (M' ρ v)`, `M'` the derivative of the
    matrix of the curve. -/
theorem hasDerivAt_charPlaq_mul_right {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {x : ℝ → G} {M' : Matrix (Fin d) (Fin d) ℂ} {ε : ℝ}
    (hx : ∀ i j, HasDerivAt (fun e : ℝ ↦ R.ρ (x e) i j) (M' i j) ε) (v : G) :
    HasDerivAt (fun e : ℝ ↦ charPlaq G R (x e * v)) ((Matrix.trace (M' * R.ρ v)).re) ε := by
  have h := hasDerivAt_re_trace_mul_const (M := fun e : ℝ ↦ R.ρ (x e)) (R.ρ v) hx
  have hf : (fun e : ℝ ↦ charPlaq G R (x e * v)) =
      fun e ↦ (Matrix.trace (R.ρ (x e) * R.ρ v)).re := by
    funext e
    change (Matrix.trace (R.ρ (x e * v))).re = (Matrix.trace (R.ρ (x e) * R.ρ v)).re
    rw [R.ρ_mul]
  rw [hf]
  exact h

/-- **`WJ2` (`card_mul_deriv_deriv_log_linkNorm_of_word_jets`).** THE SECOND DERIVATIVE OF THE
    LOGARITHM OF A LINK'S NORMALISATION FROM THE JETS OF ITS WORDS. For words `x π` through the
    unit with first derivative curves `m₁ π` and second derivatives `m₂ π` at `0`, and the
    exponent `r Σ charPlaq (x π e * v)`:
    `d (r n) (log ∫ exp)'' (0) = −E[charPlaq] r ((r n) Σ ‖m₁ π 0‖² − r ‖Σ m₁ π 0‖²)`. -/
theorem card_mul_deriv_deriv_log_linkNorm_of_word_jets {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (hirr : R.IsSchurIrreducible) (hd : d ≠ 0) (r : ℝ)
    {ι : Type*} [Fintype ι] (x : ι → ℝ → G)
    (m₁ : ι → ℝ → Matrix (Fin d) (Fin d) ℂ) (m₂ : ι → Matrix (Fin d) (Fin d) ℂ)
    (hx0 : ∀ π, R.ρ (x π 0) = 1)
    (hx1 : ∀ π ε i j, HasDerivAt (fun e : ℝ ↦ R.ρ (x π e) i j) (m₁ π ε i j) ε)
    (hx2 : ∀ π i j, HasDerivAt (fun e : ℝ ↦ m₁ π e i j) (m₂ π i j) 0)
    (hY : (∑ π, m₁ π 0).conjTranspose = -∑ π, m₁ π 0) (φ : ℝ → G)
    (hφ : ∀ ε, R.ρ (φ ε) = NormedSpace.exp (ε • ∑ π, m₁ π 0))
    {h₁ h₂ : G → ℝ → ℝ} {c₀ c₁ c₂ : ℝ}
    (d1 : ∀ v ε, HasDerivAt (fun e : ℝ ↦ r * ∑ π, charPlaq G R (x π e * v)) (h₁ v ε) ε)
    (d2 : ∀ v ε, HasDerivAt (h₁ v) (h₂ v ε) ε)
    (ch : ∀ ε, Continuous (fun v ↦ r * ∑ π, charPlaq G R (x π ε * v)))
    (ch1 : ∀ ε, Continuous (fun v ↦ h₁ v ε)) (ch2 : ∀ ε, Continuous (fun v ↦ h₂ v ε))
    (b0 : ∀ v ε, |r * ∑ π, charPlaq G R (x π ε * v)| ≤ c₀)
    (b1 : ∀ v ε, |h₁ v ε| ≤ c₁) (b2 : ∀ v ε, |h₂ v ε| ≤ c₂) :
    (d : ℝ) * (r * Fintype.card ι * deriv (deriv fun e : ℝ ↦
        Real.log (∫ v, Real.exp (r * ∑ π, charPlaq G R (x π e * v)) ∂probHaar G)) 0) =
      -(linkTiltMean R (r * Fintype.card ι) (fun v ↦ charPlaq G R v) * r *
        (r * Fintype.card ι * ∑ π, frobNorm (m₁ π 0) ^ 2 -
          r * frobNorm (∑ π, m₁ π 0) ^ 2)) := by
  have e1 : ∀ (v : G) (ε : ℝ),
      HasDerivAt (fun e : ℝ ↦ r * ∑ π, charPlaq G R (x π e * v))
        (r * ∑ π, (Matrix.trace (m₁ π ε * R.ρ v)).re) ε := fun v ε ↦
    (HasDerivAt.fun_sum fun π _ ↦ hasDerivAt_charPlaq_mul_right R (hx1 π ε) v).const_mul r
  have hh1 : ∀ (v : G) (ε : ℝ), h₁ v ε = r * ∑ π, (Matrix.trace (m₁ π ε * R.ρ v)).re :=
    fun v ε ↦ (d1 v ε).unique (e1 v ε)
  have e2 : ∀ v : G,
      HasDerivAt (fun e : ℝ ↦ r * ∑ π, (Matrix.trace (m₁ π e * R.ρ v)).re)
        (r * ∑ π, (Matrix.trace (m₂ π * R.ρ v)).re) 0 := fun v ↦
    (HasDerivAt.fun_sum fun π _ ↦
      hasDerivAt_re_trace_mul_const (M := fun e : ℝ ↦ m₁ π e) (R.ρ v) (hx2 π)).const_mul r
  have hh2 : ∀ v : G, h₂ v 0 = r * ∑ π, (Matrix.trace (m₂ π * R.ρ v)).re := by
    intro v
    have hfun : h₁ v = fun e ↦ r * ∑ π, (Matrix.trace (m₁ π e * R.ρ v)).re :=
      funext fun e ↦ hh1 v e
    have hd2 := d2 v 0
    rw [hfun] at hd2
    exact hd2.unique (e2 v)
  have h0 : ∀ v : G, r * ∑ π, charPlaq G R (x π 0 * v) =
      r * Fintype.card ι * charPlaq G R v := by
    intro v
    have hc : ∀ π, charPlaq G R (x π 0 * v) = charPlaq G R v := by
      intro π
      change (Matrix.trace (R.ρ (x π 0 * v))).re = (Matrix.trace (R.ρ v)).re
      rw [R.ρ_mul, hx0 π, Matrix.one_mul]
    simp only [hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have hm : ∀ π, (Matrix.trace (m₂ π)).re = -frobNorm (m₁ π 0) ^ 2 := fun π ↦
    re_trace_second_deriv_of_unitary_curve (M := fun e : ℝ ↦ R.ρ (x π e))
      (fun ε ↦ R.ρ_unitary (x π ε)) (hx1 π) (hx2 π) (hx0 π)
  exact card_mul_deriv_deriv_log_linkNorm_of_paths_eq R hirr hd (r * Fintype.card ι) r
    (fun π ↦ m₁ π 0) m₂ hm hY φ hφ
    (h := fun v e ↦ r * ∑ π, charPlaq G R (x π e * v)) d1 d2 ch ch1 ch2 b0 b1 b2 h0
    (fun v ↦ hh1 v 0) hh2

end Aperanton.LinkNormalisationSecondDerivativeFromWordJets4D
