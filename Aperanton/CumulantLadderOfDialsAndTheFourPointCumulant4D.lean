/-
  Aperanton.CumulantLadderOfDialsAndTheFourPointCumulant4D
  Exact identities with no hypothesis on the weight: the derivative of a tilted covariance in a dial
  is a third cumulant, the derivative of a third cumulant is a fourth, and the connected four-site
  cumulant of a lattice field (the object of the fourth named statement) is the fourth cumulant
  under Wilson's weight, hence the dial derivative of the third cumulant; the first line of
  carrying the four-point cumulant through a block step exactly, which closes no named statement.
-/
import Aperanton.TiltSlopeFromFirstWeightAndHalfVariance4D
import Aperanton.LatticePlanarSquareCumulant4D

set_option linter.style.header false

/-!
THE CUMULANT LADDER OF DIALS AND THE FOUR-POINT CUMULANT OF A LATTICE FIELD

WHAT IT BINDS. The tilted means `expMean` and covariances `expCov` of the configurations of a
box under a weight `exp S`; Wilson's expectation `ymExpect4D`, which is `expMean` at the
exponent `wilsonAction4D`; the connected four-site cumulant `connSiteCumulant4` of a lattice
field, in which the fourth named statement of the finish line is typed.

WHAT IT PROVES.
* `expCum3` and `expCum4` (definitions): the third and the fourth joint cumulant under
  `exp S`, written in tilted means.
* `hasDerivAt_expCov_tilt`: the derivative of a covariance under `exp (S + t R)` in the dial
  `t` is the third cumulant with `R`.
* `hasDerivAt_expCum3_tilt`: the derivative of a third cumulant under `exp (S + t T)` in the
  dial `t` is the fourth cumulant with `T`.
* `expCum4_eq_of_mean_zero`: for four functions of mean zero the fourth cumulant is the
  mean of the product minus the three products of pair means.
* `ymExpect4D_eq_expMean`: Wilson's expectation is the tilted mean at the Wilson exponent.
* `ymExpect4D_centred_eq_zero`: the centred field has mean zero at a site whose mean is the
  field's mean.
* `connSiteCumulant4_eq_expCum4`: the connected four-site cumulant of a field whose centred
  values have mean zero is the fourth cumulant of those values under Wilson's weight.
* `hasDerivAt_expCum3_dial_connSiteCumulant4`: the connected four-site cumulant is the
  derivative at zero, in the dial of the fourth site, of the third cumulant of the other
  three sites under the dialled Wilson weight.

FROM WHICH HYPOTHESES. None on the weight: continuity of the functions, and for the last two
that every site's mean is the field's mean (true of every field that is covariant under the
shifts of the lattice). These are exact identities; no estimate is made.

THE DOMAIN. Compact second countable Hausdorff groups, every box, every continuous exponent
and every continuous function of the configurations.
-/

namespace Aperanton.CumulantLadderOfDialsAndTheFourPointCumulant4D

open Aperanton.LatticeGaugeModel4D
open Aperanton.ColdTiltTransferBetweenTwoWeightPairs4D
open Aperanton.TiltSlopeFromFirstWeightAndHalfVariance4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.LatticePlanarSquareCumulant4D

/-- The third joint cumulant of `F`, `H`, `R` under the weight `exp S`. -/
noncomputable def expCum3 (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (S F H R : (Link4D N → G) → ℝ) : ℝ :=
  expCov G S (fun V ↦ F V * H V) R - expMean G S F * expCov G S H R -
    expMean G S H * expCov G S F R

/-- The fourth joint cumulant of `F`, `H`, `R`, `T` under the weight `exp S`. -/
noncomputable def expCum4 (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (S F H R T : (Link4D N → G) → ℝ) : ℝ :=
  expCum3 G S (fun V ↦ F V * H V) R T - expMean G S F * expCum3 G S H R T -
    expMean G S H * expCum3 G S F R T - expCov G S F T * expCov G S H R -
    expCov G S H T * expCov G S F R

/-- **The derivative of a tilted covariance is a third cumulant.** For continuous `S`, `R`,
    `F`, `H`, the covariance of `F` and `H` under `exp (S + t R)` has the third cumulant of
    `F`, `H`, `R` under that weight as its derivative in `t`. -/
theorem hasDerivAt_expCov_tilt
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {S R F H : (Link4D N → G) → ℝ} (hS : Continuous S) (hR : Continuous R)
    (hF : Continuous F) (hH : Continuous H) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ expCov G (fun V ↦ S V + t * R V) F H)
      (expCum3 G (fun V ↦ S V + t₀ * R V) F H R) t₀ := by
  have h1 := hasDerivAt_expMean_tilt G hS hR (hF.mul hH) t₀
  have h2 := hasDerivAt_expMean_tilt G hS hR hF t₀
  have h3 := hasDerivAt_expMean_tilt G hS hR hH t₀
  have h : HasDerivAt
      (fun t : ℝ ↦ expMean G (fun V ↦ S V + t * R V) (fun V ↦ F V * H V) -
        expMean G (fun V ↦ S V + t * R V) F * expMean G (fun V ↦ S V + t * R V) H)
      (expCov G (fun V ↦ S V + t₀ * R V) (fun V ↦ F V * H V) R -
        (expCov G (fun V ↦ S V + t₀ * R V) F R * expMean G (fun V ↦ S V + t₀ * R V) H +
          expMean G (fun V ↦ S V + t₀ * R V) F * expCov G (fun V ↦ S V + t₀ * R V) H R))
      t₀ := h1.sub (h2.mul h3)
  refine h.congr_deriv ?_
  unfold expCum3
  ring

/-- **The derivative of a tilted third cumulant is a fourth cumulant.** For continuous `S`,
    `T`, `F`, `H`, `R`, the third cumulant of `F`, `H`, `R` under `exp (S + t T)` has the
    fourth cumulant of `F`, `H`, `R`, `T` under that weight as its derivative in `t`. -/
theorem hasDerivAt_expCum3_tilt
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {S T F H R : (Link4D N → G) → ℝ} (hS : Continuous S) (hT : Continuous T)
    (hF : Continuous F) (hH : Continuous H) (hR : Continuous R) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ expCum3 G (fun V ↦ S V + t * T V) F H R)
      (expCum4 G (fun V ↦ S V + t₀ * T V) F H R T) t₀ := by
  have c1 := hasDerivAt_expCov_tilt hS hT (hF.mul hH) hR t₀
  have c2 := hasDerivAt_expCov_tilt hS hT hH hR t₀
  have c3 := hasDerivAt_expCov_tilt hS hT hF hR t₀
  have m1 := hasDerivAt_expMean_tilt G hS hT hF t₀
  have m2 := hasDerivAt_expMean_tilt G hS hT hH t₀
  have h : HasDerivAt
      (fun t : ℝ ↦ expCov G (fun V ↦ S V + t * T V) (fun V ↦ F V * H V) R -
        expMean G (fun V ↦ S V + t * T V) F * expCov G (fun V ↦ S V + t * T V) H R -
        expMean G (fun V ↦ S V + t * T V) H * expCov G (fun V ↦ S V + t * T V) F R)
      (expCum3 G (fun V ↦ S V + t₀ * T V) (fun V ↦ F V * H V) R T -
        (expCov G (fun V ↦ S V + t₀ * T V) F T * expCov G (fun V ↦ S V + t₀ * T V) H R +
          expMean G (fun V ↦ S V + t₀ * T V) F *
            expCum3 G (fun V ↦ S V + t₀ * T V) H R T) -
        (expCov G (fun V ↦ S V + t₀ * T V) H T * expCov G (fun V ↦ S V + t₀ * T V) F R +
          expMean G (fun V ↦ S V + t₀ * T V) H *
            expCum3 G (fun V ↦ S V + t₀ * T V) F R T))
      t₀ := (c1.sub (m1.mul c2)).sub (m2.mul c3)
  refine h.congr_deriv ?_
  unfold expCum4
  ring

/-- **The fourth cumulant of four functions of mean zero.** It is the mean of the product
    minus the three products of the means of the pairs. -/
theorem expCum4_eq_of_mean_zero
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (S F H R T : (Link4D N → G) → ℝ)
    (hF : expMean G S F = 0) (hH : expMean G S H = 0) (hR : expMean G S R = 0)
    (hT : expMean G S T = 0) :
    expCum4 G S F H R T =
      expMean G S (fun V ↦ F V * H V * R V * T V) -
        expMean G S (fun V ↦ F V * H V) * expMean G S (fun V ↦ R V * T V) -
        expMean G S (fun V ↦ F V * T V) * expMean G S (fun V ↦ H V * R V) -
        expMean G S (fun V ↦ H V * T V) * expMean G S (fun V ↦ F V * R V) := by
  simp only [expCum4, expCum3, expCov, hF, hH, hR, hT]
  ring

/-- Wilson's expectation is the tilted mean at the Wilson exponent. -/
theorem ymExpect4D_eq_expMean
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (s : G → ℝ) (β : ℝ)
    (F : (Link4D N → G) → ℝ) :
    ymExpect4D G s β N F = expMean G (fun U ↦ wilsonAction4D s β U) F :=
  rfl

/-- The centred field has mean zero at a site whose mean is the field's mean. -/
theorem ymExpect4D_centred_eq_zero
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (φ : Site4D N → (Link4D N → G) → ℝ) (x : Site4D N) (hc : Continuous (φ x))
    (hm : ymExpect4D G s β N (φ x) = fieldMean s β N φ) :
    ymExpect4D G s β N (centred s β N φ x) = 0 := by
  have hsplit : centred s β N φ x = fun U ↦ φ x U + -fieldMean s β N φ := by
    funext U
    exact sub_eq_add_neg (φ x U) (fieldMean s β N φ)
  rw [hsplit, WilsonTimeSymmetries4D.ymExpect4D_add G hs β N hc continuous_const,
    WilsonTimeSymmetries4D.ymExpect4D_const G hs β N, hm]
  ring

/-- **The connected four-site cumulant is a fourth cumulant under Wilson's weight.** For a
    field whose centred values at the four sites have mean zero, `connSiteCumulant4` is the
    fourth joint cumulant `expCum4` of those values at the Wilson exponent. -/
theorem connSiteCumulant4_eq_expCum4
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (s : G → ℝ) (β : ℝ)
    (φ : Site4D N → (Link4D N → G) → ℝ) (σ : Fin 4 → Site4D N)
    (hmean : ∀ i : Fin 4, ymExpect4D G s β N (centred s β N φ (σ i)) = 0) :
    connSiteCumulant4 G s β N φ σ =
      expCum4 G (fun U ↦ wilsonAction4D s β U)
        (centred s β N φ (σ 0)) (centred s β N φ (σ 1))
        (centred s β N φ (σ 2)) (centred s β N φ (σ 3)) := by
  have h0 : expMean G (fun U ↦ wilsonAction4D s β U) (centred s β N φ (σ 0)) = 0 :=
    hmean 0
  have h1 : expMean G (fun U ↦ wilsonAction4D s β U) (centred s β N φ (σ 1)) = 0 :=
    hmean 1
  have h2 : expMean G (fun U ↦ wilsonAction4D s β U) (centred s β N φ (σ 2)) = 0 :=
    hmean 2
  have h3 : expMean G (fun U ↦ wilsonAction4D s β U) (centred s β N φ (σ 3)) = 0 :=
    hmean 3
  rw [expCum4_eq_of_mean_zero (fun U ↦ wilsonAction4D s β U) _ _ _ _ h0 h1 h2 h3]
  simp only [connSiteCumulant4, Fin.prod_univ_four, ymExpect4D_eq_expMean]
  ring

/-- **The connected four-site cumulant as a dial derivative.** For a continuous field every
    site of which has the field's mean: the third cumulant of the centred values at the
    first three sites, under Wilson's weight dialled by the centred value at the fourth
    site, has `connSiteCumulant4` as its derivative in the dial at zero. -/
theorem hasDerivAt_expCum3_dial_connSiteCumulant4
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (φ : Site4D N → (Link4D N → G) → ℝ) (σ : Fin 4 → Site4D N)
    (hφ : ∀ x : Site4D N, Continuous (φ x))
    (hm : ∀ x : Site4D N, ymExpect4D G s β N (φ x) = fieldMean s β N φ) :
    HasDerivAt
      (fun t : ℝ ↦ expCum3 G
        (fun U ↦ wilsonAction4D s β U + t * centred s β N φ (σ 3) U)
        (centred s β N φ (σ 0)) (centred s β N φ (σ 1)) (centred s β N φ (σ 2)))
      (connSiteCumulant4 G s β N φ σ) 0 := by
  have hc : ∀ x : Site4D N, Continuous (centred s β N φ x) := fun x ↦
    (hφ x).sub continuous_const
  have h := hasDerivAt_expCum3_tilt (continuous_wilsonAction4D_tilt G hs β)
    (hc (σ 3)) (hc (σ 0)) (hc (σ 1)) (hc (σ 2)) 0
  have hS0 : (fun U : Link4D N → G ↦
      wilsonAction4D s β U + 0 * centred s β N φ (σ 3) U) =
      fun U ↦ wilsonAction4D s β U := by
    funext U
    ring
  rw [hS0] at h
  rw [connSiteCumulant4_eq_expCum4 s β φ σ fun i ↦
    ymExpect4D_centred_eq_zero hs β φ (σ i) (hφ (σ i)) (hm (σ i))]
  exact h

end Aperanton.CumulantLadderOfDialsAndTheFourPointCumulant4D
