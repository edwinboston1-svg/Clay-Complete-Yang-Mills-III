/-
  Aperanton.SecondCumulantOfTheLinkMeasureFromWardAndMeanMatrix4D
  The algebraic half of the consequence of item N2: under the link measure exp(a charPlaq v) dv / Z,
  the second cumulant E[h2] + E[h1^2] - E[h1]^2 of the first and second derivatives of a link's
  exponent at the unit fine field equals minus E[charPlaq] r (a sum |y|^2 - r |sum y|^2) over a d,
  which for r = a/n is minus a c_a times the variance of the path velocities; a tool on the route
  to S1 that proves no statement of the seven, and the analytic half (differentiating the integral
  twice) is not in it.
-/
import Aperanton.LinkMeasureMeanMatrixRealScalarAndWardNorm4D

set_option linter.style.header false

/-
  Aperanton.SecondCumulantOfTheLinkMeasureFromWardAndMeanMatrix4D
  The second cumulant that the logarithm of a link's normalisation has at the unit fine field,
  computed under the link measure exp (a charPlaq v) dv / Z from the Ward identity and the mean
  matrix: it is minus the spread of the path velocities. FROM the two modules of item N2; no
  hypothesis on Wilson's weight.
-/

/-!
The second cumulant of the link measure at the unit.

WHAT IT BINDS. The mean `linkTiltMean R a` under the link measure, `charPlaq G R`, the Frobenius
norm `frobNorm`, the Ward identity with the norm (`card_mul_ward_linkTiltMean_eq`) and the mean
of a real trace (`card_mul_linkTiltMean_re_trace_eq`).

WHAT IT PROVES. `SC1`: the mean under the link measure is homogeneous, also under a square; a
sum of real traces is the real trace of the sum. `SC2`: THE SECOND CUMULANT IN MATRIX FORM: for
a skew-Hermitian generator `Y`, a matrix `M` with `Re tr M = −S` and reals `a`, `r`,
`d · a · (E[r Re tr (M v)] + E[(r Re tr (Y v))²] − E[r Re tr (Y v)]²)
  = −E[charPlaq] · r · (a S − r ‖Y‖²)`.
`SC3`: THE SAME FOR A FAMILY OF PATHS: with first derivatives `y π` and second derivatives `m π`
of the words of the paths, `Re tr (m π) = −‖y π‖²`,
`d · a · (E[h₂] + E[h₁²] − E[h₁]²) = −E[charPlaq] · r · (a Σ ‖y π‖² − r ‖Σ y π‖²)`,
`h₁ = r Σ Re tr (y π v)`, `h₂ = r Σ Re tr (m π v)`. With `r = a / n` for `n` paths the right
side is `−a² E[charPlaq]` times the variance of the `y π` over the paths: the second derivative
of the logarithm of the normalisation is `−a c_a` times that variance, `c_a = E[charPlaq] / d`.

ITS STRENGTH. Every compact group, every Schur-irreducible continuous unitary carrier of
dimension `d ≠ 0`, every real `a` and `r`, every finite family; the generator of the Ward
identity is the SUM of the velocities, which must itself generate a one-parameter subgroup.
It is the algebraic half of the consequence of item N2 (Task B1, the route to the first marked
statement); the analytic half (the two derivatives of the integral) is not here. It proves no
statement of the seven.

THE DOMAIN. A compact Hausdorff second countable group with its Borel sets and its Haar
probability measure.
-/

namespace Aperanton.SecondCumulantOfTheLinkMeasureFromWardAndMeanMatrix4D

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.WardIdentityOfTheLinkMeasureAlongAOneParameterSubgroup4D
open Aperanton.LinkMeasureMeanMatrixRealScalarAndWardNorm4D

/-- **`SC1` (`linkTiltMean_const_mul`).** The mean under the link measure is homogeneous. -/
theorem linkTiltMean_const_mul {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d) (a r : ℝ)
    (f : G → ℝ) :
    linkTiltMean R a (fun v ↦ r * f v) = r * linkTiltMean R a f := by
  have h : ∫ v, r * f v * Real.exp (a * charPlaq G R v) ∂probHaar G =
      r * ∫ v, f v * Real.exp (a * charPlaq G R v) ∂probHaar G := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun v ↦ mul_assoc _ _ _)
  simp only [linkTiltMean]
  rw [h, mul_div_assoc]

/-- **`SC1` (`linkTiltMean_sq_const_mul`).** The mean of the square of a multiple. -/
theorem linkTiltMean_sq_const_mul {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d) (a r : ℝ)
    (f : G → ℝ) :
    linkTiltMean R a (fun v ↦ (r * f v) ^ 2) = r ^ 2 * linkTiltMean R a (fun v ↦ f v ^ 2) := by
  have hfun : (fun v : G ↦ (r * f v) ^ 2) = fun v ↦ r ^ 2 * f v ^ 2 :=
    funext fun v ↦ mul_pow _ _ _
  rw [hfun]
  exact linkTiltMean_const_mul R a (r ^ 2) fun v ↦ f v ^ 2

/-- **`SC1` (`sum_re_trace_mul_rho_eq`).** A sum of real traces against the matrix of the
    representation is the real trace of the sum. -/
theorem sum_re_trace_mul_rho_eq {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {ι : Type*} [Fintype ι] (y : ι → Matrix (Fin d) (Fin d) ℂ)
    (v : G) :
    ∑ π, (Matrix.trace (y π * R.ρ v)).re = (Matrix.trace ((∑ π, y π) * R.ρ v)).re := by
  rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]

/-- **`SC2` (`card_mul_link_second_cumulant_eq`).** THE SECOND CUMULANT OF THE LINK MEASURE IN
    MATRIX FORM. For a skew-Hermitian generator `Y` of a one-parameter subgroup, a matrix `M`
    with `Re tr M = −S`, and reals `a`, `r`:
    `d a (E[r Re tr (M v)] + E[(r Re tr (Y v))²] − E[r Re tr (Y v)]²)
      = −E[charPlaq] r (a S − r ‖Y‖²)`. -/
theorem card_mul_link_second_cumulant_eq {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    (hirr : R.IsSchurIrreducible) (hd : d ≠ 0) (a r S : ℝ)
    (Y M : Matrix (Fin d) (Fin d) ℂ) (hM : (Matrix.trace M).re = -S)
    (hY : Y.conjTranspose = -Y) (φ : ℝ → G)
    (hφ : ∀ ε, R.ρ (φ ε) = NormedSpace.exp (ε • Y)) :
    (d : ℝ) * (a * (linkTiltMean R a (fun v ↦ r * (Matrix.trace (M * R.ρ v)).re) +
        linkTiltMean R a (fun v ↦ (r * (Matrix.trace (Y * R.ρ v)).re) ^ 2) -
        linkTiltMean R a (fun v ↦ r * (Matrix.trace (Y * R.ρ v)).re) ^ 2)) =
      -(linkTiltMean R a (fun v ↦ charPlaq G R v) * r * (a * S - r * frobNorm Y ^ 2)) := by
  have hYtr : (Matrix.trace Y).re = 0 := by
    have h := congrArg Matrix.trace hY
    rw [Matrix.trace_conjTranspose, Matrix.trace_neg] at h
    have h' := congrArg Complex.re h
    rw [Complex.neg_re] at h'
    have h'' : (Matrix.trace Y).re = -(Matrix.trace Y).re :=
      (Complex.conj_re _).symm.trans h'
    linarith
  have h3 := card_mul_linkTiltMean_re_trace_eq R hirr a M
  rw [hM] at h3
  have h4 := card_mul_ward_linkTiltMean_eq R hirr a Y hY φ hφ
  have h5 : linkTiltMean R a (fun v ↦ (Matrix.trace (Y * R.ρ v)).re) = 0 := by
    have h := card_mul_linkTiltMean_re_trace_eq R hirr a Y
    rw [hYtr, mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr hd)
  have e1 : linkTiltMean R a (fun v ↦ r * (Matrix.trace (M * R.ρ v)).re) =
      r * linkTiltMean R a (fun v ↦ (Matrix.trace (M * R.ρ v)).re) :=
    linkTiltMean_const_mul R a r _
  have e2 : linkTiltMean R a (fun v ↦ (r * (Matrix.trace (Y * R.ρ v)).re) ^ 2) =
      r ^ 2 * linkTiltMean R a (fun v ↦ (Matrix.trace (Y * R.ρ v)).re ^ 2) :=
    linkTiltMean_sq_const_mul R a r _
  have e3 : linkTiltMean R a (fun v ↦ r * (Matrix.trace (Y * R.ρ v)).re) =
      r * linkTiltMean R a (fun v ↦ (Matrix.trace (Y * R.ρ v)).re) :=
    linkTiltMean_const_mul R a r _
  rw [e1, e2, e3, h5]
  linear_combination (a * r) * h3 + r ^ 2 * h4

/-- **`SC3` (`card_mul_link_second_cumulant_of_paths_eq`).** THE SECOND CUMULANT FOR A FAMILY OF
    PATHS. With first derivatives `y π` and second derivatives `m π` of the words of the paths
    at the unit, `Re tr (m π) = −‖y π‖²`, the sum of the `y π` a skew-Hermitian generator:
    `d a (E[h₂] + E[h₁²] − E[h₁]²) = −E[charPlaq] r (a Σ ‖y π‖² − r ‖Σ y π‖²)` with
    `h₁ = r Σ Re tr (y π v)` and `h₂ = r Σ Re tr (m π v)`; for `r = a / n` the right side is
    `−a² E[charPlaq]` times the variance of the `y π` over the `n` paths. -/
theorem card_mul_link_second_cumulant_of_paths_eq {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    (hirr : R.IsSchurIrreducible) (hd : d ≠ 0) (a r : ℝ) {ι : Type*} [Fintype ι]
    (y m : ι → Matrix (Fin d) (Fin d) ℂ)
    (hm : ∀ π, (Matrix.trace (m π)).re = -frobNorm (y π) ^ 2)
    (hY : (∑ π, y π).conjTranspose = -∑ π, y π) (φ : ℝ → G)
    (hφ : ∀ ε, R.ρ (φ ε) = NormedSpace.exp (ε • ∑ π, y π)) :
    (d : ℝ) * (a * (linkTiltMean R a (fun v ↦ r * ∑ π, (Matrix.trace (m π * R.ρ v)).re) +
        linkTiltMean R a (fun v ↦ (r * ∑ π, (Matrix.trace (y π * R.ρ v)).re) ^ 2) -
        linkTiltMean R a (fun v ↦ r * ∑ π, (Matrix.trace (y π * R.ρ v)).re) ^ 2)) =
      -(linkTiltMean R a (fun v ↦ charPlaq G R v) * r *
        (a * ∑ π, frobNorm (y π) ^ 2 - r * frobNorm (∑ π, y π) ^ 2)) := by
  have hfy : (fun v : G ↦ r * ∑ π, (Matrix.trace (y π * R.ρ v)).re) =
      fun v ↦ r * (Matrix.trace ((∑ π, y π) * R.ρ v)).re :=
    funext fun v ↦ congrArg (fun t ↦ r * t) (sum_re_trace_mul_rho_eq R y v)
  have hfy2 : (fun v : G ↦ (r * ∑ π, (Matrix.trace (y π * R.ρ v)).re) ^ 2) =
      fun v ↦ (r * (Matrix.trace ((∑ π, y π) * R.ρ v)).re) ^ 2 :=
    funext fun v ↦ congrArg (fun t ↦ (r * t) ^ 2) (sum_re_trace_mul_rho_eq R y v)
  have hfm : (fun v : G ↦ r * ∑ π, (Matrix.trace (m π * R.ρ v)).re) =
      fun v ↦ r * (Matrix.trace ((∑ π, m π) * R.ρ v)).re :=
    funext fun v ↦ congrArg (fun t ↦ r * t) (sum_re_trace_mul_rho_eq R m v)
  have hM : (Matrix.trace (∑ π, m π)).re = -∑ π, frobNorm (y π) ^ 2 := by
    rw [Matrix.trace_sum, Complex.re_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun π _ ↦ hm π
  rw [hfy, hfy2, hfm]
  exact card_mul_link_second_cumulant_eq R hirr hd a r _ _ _ hM hY φ hφ

end Aperanton.SecondCumulantOfTheLinkMeasureFromWardAndMeanMatrix4D
