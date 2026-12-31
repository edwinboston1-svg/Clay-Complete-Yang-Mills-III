/-
  Aperanton.SecondDerivativeOfTheLogOfALinkNormalisationAtTheUnit4D
  The consequence of item N2 at the level of the group: for a link exponent h with two derivative
  curves and h(v,0) = a charPlaq v, the second derivative at 0 of log of the integral of exp h is
  the second cumulant under the link measure, and with the path data of the unit fine field (first
  derivatives y, second derivatives m with Re tr m = -|y|^2) it is minus a c_a times the spread of
  the path velocities, stated as d a (log N)''(0) = -E[charPlaq] r (a sum |y|^2 - r |sum y|^2); a
  tool on the route to S1 that proves no statement of the seven; the lattice's own stapledLinkNorm
  is not named in it.
-/
import Aperanton.SecondCumulantOfTheLinkMeasureFromWardAndMeanMatrix4D
import Aperanton.SecondDerivativeOfTheLogOfAnIntegralOfExponentials4D

set_option linter.style.header false

/-
  Aperanton.SecondDerivativeOfTheLogOfALinkNormalisationAtTheUnit4D
  The second derivative of the logarithm of the normalisation of a link, at a parameter where
  the exponent is `a charPlaq`, is the second cumulant under the link measure; with the path
  data of the unit fine field it is minus `a c_a` times the spread of the path velocities.
  FROM the two halves compiled before it; no hypothesis on Wilson's weight.
-/

/-!
The second derivative of the logarithm of a link's normalisation at the unit.

WHAT IT BINDS. `probHaar G`, `charPlaq G R`, the mean `linkTiltMean R a` under the link measure,
the analytic half (`deriv_deriv_log_integral_exp`) and the algebraic half
(`card_mul_link_second_cumulant_of_paths_eq`).

WHAT IT PROVES. `LN1`: for an exponent `h : G → ℝ → ℝ` with two derivative curves `h₁`, `h₂`
(continuous in the group variable, bounded) and `h v 0 = a charPlaq v`:
`(log ∫ exp (h v e) dv)'' (0) = E_a[h₂(·, 0)] + E_a[h₁(·, 0)²] − E_a[h₁(·, 0)]²`.
`LN2`: THE CONSEQUENCE OF ITEM N2. If moreover `h₁ v 0 = r Σ Re tr (y π ρ v)` and
`h₂ v 0 = r Σ Re tr (m π ρ v)` over a finite family of paths with `Re tr (m π) = −‖y π‖²`, and
the sum of the `y π` is a skew-Hermitian generator of a one-parameter subgroup, then
`d · a · (log ∫ exp (h v e) dv)'' (0) = −E_a[charPlaq] · r · (a Σ ‖y π‖² − r ‖Σ y π‖²)`;
for `r = a / n` this is `−a c_a` times the variance of the `y π` over the `n` paths, times
`a d`, with `c_a = E_a[charPlaq] / d`.

ITS STRENGTH. Every compact group and every Schur-irreducible continuous unitary carrier of
dimension `d ≠ 0`; the exponent is any function with the stated curves, so the lattice's link
action along a right move is one case of it once its curves at the unit fine field are read
(root 1215). It is a tool on the route to the first marked statement (Task B1) and proves no
statement of the seven; the lattice's own normalisation `stapledLinkNorm` is not named here.

THE DOMAIN. A compact Hausdorff second countable group with its Borel sets and its Haar
probability measure; bounds of the curves that hold at every group element and every real
value of the parameter.
-/

namespace Aperanton.SecondDerivativeOfTheLogOfALinkNormalisationAtTheUnit4D

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.WardIdentityOfTheLinkMeasureAlongAOneParameterSubgroup4D
open Aperanton.SecondCumulantOfTheLinkMeasureFromWardAndMeanMatrix4D
open Aperanton.SecondDerivativeOfTheLogOfAnIntegralOfExponentials4D

/-- **`LN1` (`deriv_deriv_log_integral_exp_eq_linkTiltMean`).** THE SECOND DERIVATIVE OF THE
    LOGARITHM OF A NORMALISATION IS A CUMULANT UNDER THE LINK MEASURE: where the exponent is
    `a charPlaq`, `(log ∫ exp h)'' = E_a[h₂] + E_a[h₁²] − E_a[h₁]²`. -/
theorem deriv_deriv_log_integral_exp_eq_linkTiltMean {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (a : ℝ) {h h₁ h₂ : G → ℝ → ℝ} {c₀ c₁ c₂ : ℝ}
    (d1 : ∀ v ε, HasDerivAt (h v) (h₁ v ε) ε) (d2 : ∀ v ε, HasDerivAt (h₁ v) (h₂ v ε) ε)
    (ch : ∀ ε, Continuous (fun v ↦ h v ε)) (ch1 : ∀ ε, Continuous (fun v ↦ h₁ v ε))
    (ch2 : ∀ ε, Continuous (fun v ↦ h₂ v ε))
    (b0 : ∀ v ε, |h v ε| ≤ c₀) (b1 : ∀ v ε, |h₁ v ε| ≤ c₁) (b2 : ∀ v ε, |h₂ v ε| ≤ c₂)
    (h0 : ∀ v, h v 0 = a * charPlaq G R v) :
    deriv (deriv fun e : ℝ ↦ Real.log (∫ v, Real.exp (h v e) ∂probHaar G)) 0 =
      linkTiltMean R a (fun v ↦ h₂ v 0) + linkTiltMean R a (fun v ↦ h₁ v 0 ^ 2) -
        linkTiltMean R a (fun v ↦ h₁ v 0) ^ 2 := by
  have hw : ∀ v : G, Real.exp (h v 0) = Real.exp (a * charPlaq G R v) := fun v ↦ by
    rw [h0 v]
  have cw : Continuous (fun v : G ↦ Real.exp (a * charPlaq G R v)) := by
    have c : Continuous (fun v : G ↦ Real.exp (h v 0)) := Real.continuous_exp.comp (ch 0)
    rwa [funext hw] at c
  have i1 : Integrable (fun v : G ↦ h₁ v 0 ^ 2 * Real.exp (a * charPlaq G R v))
      (probHaar G) :=
    (((ch1 0).pow 2).mul cw).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have i2 : Integrable (fun v : G ↦ h₂ v 0 * Real.exp (a * charPlaq G R v))
      (probHaar G) :=
    ((ch2 0).mul cw).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have eN : ∫ v, Real.exp (h v 0) ∂probHaar G =
      ∫ v, Real.exp (a * charPlaq G R v) ∂probHaar G :=
    integral_congr_ae (Filter.Eventually.of_forall hw)
  have hpt1 : ∀ v : G, Real.exp (h v 0) * h₁ v 0 =
      h₁ v 0 * Real.exp (a * charPlaq G R v) := fun v ↦ by
    rw [hw v]
    exact mul_comm _ _
  have eN1 : ∫ v, Real.exp (h v 0) * h₁ v 0 ∂probHaar G =
      ∫ v, h₁ v 0 * Real.exp (a * charPlaq G R v) ∂probHaar G :=
    integral_congr_ae (Filter.Eventually.of_forall hpt1)
  have hpt2 : ∀ v : G, Real.exp (h v 0) * h₁ v 0 * h₁ v 0 + Real.exp (h v 0) * h₂ v 0 =
      h₁ v 0 ^ 2 * Real.exp (a * charPlaq G R v) +
        h₂ v 0 * Real.exp (a * charPlaq G R v) := fun v ↦ by
    rw [hw v]
    ring
  have eN2 : ∫ v, (Real.exp (h v 0) * h₁ v 0 * h₁ v 0 + Real.exp (h v 0) * h₂ v 0)
      ∂probHaar G =
      (∫ v, h₁ v 0 ^ 2 * Real.exp (a * charPlaq G R v) ∂probHaar G) +
        ∫ v, h₂ v 0 * Real.exp (a * charPlaq G R v) ∂probHaar G :=
    (integral_congr_ae (Filter.Eventually.of_forall hpt2)).trans (integral_add i1 i2)
  rw [deriv_deriv_log_integral_exp (probHaar G) d1 d2 ch ch1 ch2 b0 b1 b2 0]
  simp only [linkTiltMean]
  rw [eN, eN1, eN2]
  ring

/-- **`LN2` (`card_mul_deriv_deriv_log_linkNorm_of_paths_eq`).** THE CONSEQUENCE OF ITEM N2: THE
    SECOND DERIVATIVE OF THE LOGARITHM OF A LINK'S NORMALISATION AT THE UNIT. With the first
    derivatives `y π` and the second derivatives `m π` of the words of a finite family of paths,
    `Re tr (m π) = −‖y π‖²`, the sum of the `y π` a skew-Hermitian generator:
    `d a (log ∫ exp h)'' (0) = −E_a[charPlaq] r (a Σ ‖y π‖² − r ‖Σ y π‖²)`; for `r = a / n` the
    second derivative is `−a c_a` times the variance of the `y π` over the `n` paths. -/
theorem card_mul_deriv_deriv_log_linkNorm_of_paths_eq {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (hirr : R.IsSchurIrreducible) (hd : d ≠ 0) (a r : ℝ)
    {ι : Type*} [Fintype ι] (y m : ι → Matrix (Fin d) (Fin d) ℂ)
    (hm : ∀ π, (Matrix.trace (m π)).re = -frobNorm (y π) ^ 2)
    (hY : (∑ π, y π).conjTranspose = -∑ π, y π) (φ : ℝ → G)
    (hφ : ∀ ε, R.ρ (φ ε) = NormedSpace.exp (ε • ∑ π, y π))
    {h h₁ h₂ : G → ℝ → ℝ} {c₀ c₁ c₂ : ℝ}
    (d1 : ∀ v ε, HasDerivAt (h v) (h₁ v ε) ε) (d2 : ∀ v ε, HasDerivAt (h₁ v) (h₂ v ε) ε)
    (ch : ∀ ε, Continuous (fun v ↦ h v ε)) (ch1 : ∀ ε, Continuous (fun v ↦ h₁ v ε))
    (ch2 : ∀ ε, Continuous (fun v ↦ h₂ v ε))
    (b0 : ∀ v ε, |h v ε| ≤ c₀) (b1 : ∀ v ε, |h₁ v ε| ≤ c₁) (b2 : ∀ v ε, |h₂ v ε| ≤ c₂)
    (h0 : ∀ v, h v 0 = a * charPlaq G R v)
    (h10 : ∀ v, h₁ v 0 = r * ∑ π, (Matrix.trace (y π * R.ρ v)).re)
    (h20 : ∀ v, h₂ v 0 = r * ∑ π, (Matrix.trace (m π * R.ρ v)).re) :
    (d : ℝ) * (a * deriv (deriv fun e : ℝ ↦
        Real.log (∫ v, Real.exp (h v e) ∂probHaar G)) 0) =
      -(linkTiltMean R a (fun v ↦ charPlaq G R v) * r *
        (a * ∑ π, frobNorm (y π) ^ 2 - r * frobNorm (∑ π, y π) ^ 2)) := by
  have hsq : (fun v : G ↦ h₁ v 0 ^ 2) =
      fun v ↦ (r * ∑ π, (Matrix.trace (y π * R.ρ v)).re) ^ 2 :=
    funext fun v ↦ congrArg (fun t ↦ t ^ 2) (h10 v)
  rw [deriv_deriv_log_integral_exp_eq_linkTiltMean R a d1 d2 ch ch1 ch2 b0 b1 b2 h0,
    funext h20, hsq, funext h10]
  exact card_mul_link_second_cumulant_of_paths_eq R hirr hd a r y m hm hY φ hφ

end Aperanton.SecondDerivativeOfTheLogOfALinkNormalisationAtTheUnit4D
