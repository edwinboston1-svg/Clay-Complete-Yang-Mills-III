/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.QuarterOfTheSlopeOnTheSquaresOfTheCoarsePlanesAndTheMoveOfTheSettingOntoThem4D
import Aperanton.CubeFieldStaticResponse4D

/-!
# The curvature of the move at Wilson's weight, and the cross moment of the squares of the
coarse planes with a function that the translations leave

Namespace
`Aperanton.CurvatureOfTheMoveAtWilsonsWeightAndTheCrossMomentOfTheCoarsePlaneSquares4D`.

Under Wilson's weight on a torus the mean of a function of a square times a function `H` that
the translations of the torus leave does not depend on the site of the square. On a fine box
of the doubled sides one fine square of four lies in a coarse plane, so the mean of the sum
over those squares times `H` is a quarter of the mean of the sum over all the squares times
`H`.

* `ymExpect4D_hol_mul_site_const`: the mean of `f (U_(x; pq)) · H U` is its mean at the site
  `0`, for `H` with `H (shiftConfig v U) = H U`.
* `ymExpect4D_coarsePlaneSum_mul`: for a continuous `s`, a real `β`, a continuous `f` and a
  continuous `H` that the translations leave,
  `⟨coarsePlaneSum Nc f · H⟩ = ⟨plaqSum f · H⟩ / 4`.
* `ymExpect4D_coarsePlaneSum_mul_plaqSum`: the cross moment with the sum over all the squares,
  `⟨coarsePlaneSum Nc f · plaqSum g⟩ = ⟨plaqSum f · plaqSum g⟩ / 4`.
* `tiltVar_moveEnergy_zero`: under Wilson's weight at `β` the variance of the energy of the
  move is `β² (16 Var (coarsePlaneSum) − Var (plaqSum))`:
  `tiltVar G W (moveEnergy Nc s β) 0 = β² (16 tiltVar G W (coarsePlaneSum Nc s) 0 −
  actionVariance s β Nf)`, `W` Wilson's weight at `β`.
* `wilsonPlaneDefect G s β N t`, `wilsonPlaneShift`, `wilsonPlaneCurv`: the comparison of the
  two fine boxes of the side `2N` for Wilson's weights at `β` tilted by `t` times the sum over
  the squares of the coarse planes, the shift of the mean and the curvature along the tilt;
  `hasDerivAt_wilsonPlaneDefect`, `hasDerivAt_wilsonPlaneShift`; `wilsonPlaneDefect_zero` (for
  `0 ≤ β` it is `swapDefect4D G s β (2N)` at tilt zero); `wilsonPlaneShift_zero` (the shift at
  tilt zero is `defectSlope s β (2N) / 4`).
* `moveCurv_zero`: for a continuous `s`, every real `β` and every side `N`,
  `moveCurv G s β N 0 = β² (16 wilsonPlaneCurv G s β N 0 − defectCurvature s β (2N))`: at
  Wilson's weight the curvature of the move is `β²` times sixteen times the curvature of the
  tilt by the squares of the coarse planes less the curvature of the comparison in the
  setting.
-/

set_option autoImplicit false

open Filter MeasureTheory

namespace Aperanton.CurvatureOfTheMoveAtWilsonsWeightAndTheCrossMomentOfTheCoarsePlaneSquares4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimplyConnectedHeatKernelBridge4D
open Aperanton.UnboundedCold Aperanton.SwapDefectEnlargement
open Aperanton.OptimalFourDimSymBoxContraction4D
open Aperanton.TraceRung Aperanton.WilsonTimeSymmetries4D
open Aperanton.SecondOrderPartOfTheCentredStepThroughTheVarianceAlongTheTilt4D
open Aperanton.StepFromExponentialMeansOnBothBoxesAndTheShiftOfTheMeanAlongTheTilt4D
open Aperanton.RelativeRateOfTheShiftOfTheMeanAlongTheTiltOfTwoEnergies4D
open Aperanton.FineSquaresOfTheCoarsePlanesUnderTheBlockFieldAndTheCoarseWeightTheyCarry4D
open Aperanton.QuarterOfTheSlopeOnTheSquaresOfTheCoarsePlanesAndTheMoveOfTheSettingOntoThem4D
open Aperanton.ComparisonStepFromTheLogarithmsOfTheTwoTotals4D (swapDefect4D_eq_logs)
open Aperanton.DressedBlockedTheory4D (boxHalf4D_double_eq boxFull4D_double_eq)
open Aperanton.Klitys (plaqSum continuous_plaqSum defectSlope defectCurvature actionVariance
  actionVarianceHalf_of_pos actionVarianceFull_of_pos)
open Aperanton.Peristrophe (shiftConfig plaquetteHolonomy4D_shiftConfig ymExpect4D_site_const
  ymExpect4D_sum)
open Aperanton.CubeFieldStaticResponse4D (plaqSum_shiftConfig)

noncomputable section

/-! ## Part 1. The cross moment of the squares of the coarse planes -/

section Cross

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

omit [T2Space G] [SecondCountableTopology G] in
/-- **Under Wilson's weight on a torus the mean of a function of a square times a function
    that the translations leave does not depend on the site of the square.** -/
theorem ymExpect4D_hol_mul_site_const {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (s : G → ℝ) (β : ℝ)
    (f : G → ℝ) {H : (Link4D N → G) → ℝ}
    (hH : ∀ (v : Site4D N) (U : Link4D N → G), H (shiftConfig v U) = H U) (x : Site4D N)
    (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) :
    ymExpect4D G s β N (fun U ↦ f (plaquetteHolonomy4D U (x, pq)) * H U) =
      ymExpect4D G s β N (fun U ↦ f (plaquetteHolonomy4D U (0, pq)) * H U) :=
  ymExpect4D_site_const s β (fun y U ↦ f (plaquetteHolonomy4D U (y, pq)) * H U)
    (fun y v U ↦ by rw [plaquetteHolonomy4D_shiftConfig, hH]) x

variable {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]

/-- **Under Wilson's weight the mean of the sum over the fine squares of the coarse planes
    times a function that the translations leave is a quarter of the mean of the sum over all
    the fine squares times that function.** On a fine box of the doubled sides, for Wilson's
    weight of a continuous `s` at a real setting `β`, a continuous `f`, and a continuous `H`
    of the fine configurations with `H (shiftConfig v U) = H U`. -/
theorem ymExpect4D_coarsePlaneSum_mul [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {f : G → ℝ} (hf : Continuous f)
    {H : (Link4D Nf → G) → ℝ} (hHc : Continuous H)
    (hH : ∀ (v : Site4D Nf) (U : Link4D Nf → G), H (shiftConfig v U) = H U) :
    ymExpect4D G s β Nf (fun U ↦ coarsePlaneSum Nc f U * H U) =
      ymExpect4D G s β Nf (fun U ↦ plaqSum f U * H U) / 4 := by
  obtain ⟨m, hm⟩ : ∃ m : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } → ℝ,
      ∀ (x : Site4D Nf) (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }),
        ymExpect4D G s β Nf (fun U ↦ f (plaquetteHolonomy4D U (x, pq)) * H U) = m pq :=
    ⟨fun pq ↦ ymExpect4D G s β Nf (fun U ↦ f (plaquetteHolonomy4D U (0, pq)) * H U),
      fun x pq ↦ ymExpect4D_hol_mul_site_const s β f hH x pq⟩
  have hc : ∀ p : Plaquette4D Nf,
      Continuous (fun U : Link4D Nf → G ↦ f (plaquetteHolonomy4D U p) * H U) :=
    fun p ↦ (hf.comp (continuous_plaquetteHolonomy4D G p)).mul hHc
  -- the sum over all the fine squares
  have hP : ymExpect4D G s β Nf (fun U ↦ plaqSum f U * H U) =
      (Fintype.card (Site4D Nf) : ℝ) * ∑ pq, m pq := by
    have e : (fun U : Link4D Nf → G ↦ plaqSum f U * H U) =
        fun U ↦ ∑ p : Plaquette4D Nf, f (plaquetteHolonomy4D U p) * H U := by
      funext U
      unfold plaqSum
      rw [Finset.sum_mul]
    have h1 : ymExpect4D G s β Nf
          (fun U ↦ ∑ p : Plaquette4D Nf, f (plaquetteHolonomy4D U p) * H U) =
        ∑ p : Plaquette4D Nf,
          ymExpect4D G s β Nf (fun U ↦ f (plaquetteHolonomy4D U p) * H U) :=
      ymExpect4D_sum hs β Finset.univ (fun p U ↦ f (plaquetteHolonomy4D U p) * H U)
        (fun p _ ↦ hc p)
    rw [e, h1, Fintype.sum_prod_type]
    simp only [hm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  -- the sum over the fine squares of the coarse planes
  have h2 : ∀ P : Plaquette4D Nc,
      ymExpect4D G s β Nf (fun U ↦
        f (plaquetteHolonomy4D U (dblSite4D P.1, P.2)) * H U +
            f (plaquetteHolonomy4D U (shiftSite4D (dblSite4D P.1) P.2.1.1, P.2)) * H U +
          (f (plaquetteHolonomy4D U (shiftSite4D (dblSite4D P.1) P.2.1.2, P.2)) * H U +
            f (plaquetteHolonomy4D U
              (shiftSite4D (shiftSite4D (dblSite4D P.1) P.2.1.1) P.2.1.2, P.2)) * H U)) =
        4 * m P.2 := fun P ↦ by
    have c1 := hc (dblSite4D P.1, P.2)
    have c2 := hc (shiftSite4D (dblSite4D P.1) P.2.1.1, P.2)
    have c3 := hc (shiftSite4D (dblSite4D P.1) P.2.1.2, P.2)
    have c4 := hc (shiftSite4D (shiftSite4D (dblSite4D P.1) P.2.1.1) P.2.1.2, P.2)
    have c12 : Continuous (fun U : Link4D Nf → G ↦
        f (plaquetteHolonomy4D U (dblSite4D P.1, P.2)) * H U +
          f (plaquetteHolonomy4D U (shiftSite4D (dblSite4D P.1) P.2.1.1, P.2)) * H U) :=
      c1.add c2
    have c34 : Continuous (fun U : Link4D Nf → G ↦
        f (plaquetteHolonomy4D U (shiftSite4D (dblSite4D P.1) P.2.1.2, P.2)) * H U +
          f (plaquetteHolonomy4D U
            (shiftSite4D (shiftSite4D (dblSite4D P.1) P.2.1.1) P.2.1.2, P.2)) * H U) :=
      c3.add c4
    have e := ymExpect4D_add G hs β Nf c12 c34
    have e1 := ymExpect4D_add G hs β Nf c1 c2
    have e2 := ymExpect4D_add G hs β Nf c3 c4
    have q1 := hm (dblSite4D P.1) P.2
    have q2 := hm (shiftSite4D (dblSite4D P.1) P.2.1.1) P.2
    have q3 := hm (shiftSite4D (dblSite4D P.1) P.2.1.2) P.2
    have q4 := hm (shiftSite4D (shiftSite4D (dblSite4D P.1) P.2.1.1) P.2.1.2) P.2
    rw [q1, q2] at e1
    rw [q3, q4] at e2
    rw [e1, e2] at e
    rw [e]
    ring
  have hC : ymExpect4D G s β Nf (fun U ↦ coarsePlaneSum Nc f U * H U) =
      (Fintype.card (Site4D Nc) : ℝ) * ∑ pq, 4 * m pq := by
    have e : (fun U : Link4D Nf → G ↦ coarsePlaneSum Nc f U * H U) =
        fun U ↦ ∑ P : Plaquette4D Nc,
          (f (plaquetteHolonomy4D U (dblSite4D P.1, P.2)) * H U +
              f (plaquetteHolonomy4D U (shiftSite4D (dblSite4D P.1) P.2.1.1, P.2)) * H U +
            (f (plaquetteHolonomy4D U (shiftSite4D (dblSite4D P.1) P.2.1.2, P.2)) * H U +
              f (plaquetteHolonomy4D U
                (shiftSite4D (shiftSite4D (dblSite4D P.1) P.2.1.1) P.2.1.2, P.2)) * H U)) := by
      funext U
      unfold coarsePlaneSum
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun P _ ↦ ?_
      ring
    have h1 : ymExpect4D G s β Nf (fun U ↦ ∑ P : Plaquette4D Nc,
          (f (plaquetteHolonomy4D U (dblSite4D P.1, P.2)) * H U +
              f (plaquetteHolonomy4D U (shiftSite4D (dblSite4D P.1) P.2.1.1, P.2)) * H U +
            (f (plaquetteHolonomy4D U (shiftSite4D (dblSite4D P.1) P.2.1.2, P.2)) * H U +
              f (plaquetteHolonomy4D U
                (shiftSite4D (shiftSite4D (dblSite4D P.1) P.2.1.1) P.2.1.2, P.2)) * H U))) =
        ∑ P : Plaquette4D Nc, ymExpect4D G s β Nf (fun U ↦
          f (plaquetteHolonomy4D U (dblSite4D P.1, P.2)) * H U +
              f (plaquetteHolonomy4D U (shiftSite4D (dblSite4D P.1) P.2.1.1, P.2)) * H U +
            (f (plaquetteHolonomy4D U (shiftSite4D (dblSite4D P.1) P.2.1.2, P.2)) * H U +
              f (plaquetteHolonomy4D U
                (shiftSite4D (shiftSite4D (dblSite4D P.1) P.2.1.1) P.2.1.2, P.2)) * H U)) :=
      ymExpect4D_sum hs β Finset.univ (fun (P : Plaquette4D Nc) (U : Link4D Nf → G) ↦
          f (plaquetteHolonomy4D U (dblSite4D P.1, P.2)) * H U +
              f (plaquetteHolonomy4D U (shiftSite4D (dblSite4D P.1) P.2.1.1, P.2)) * H U +
            (f (plaquetteHolonomy4D U (shiftSite4D (dblSite4D P.1) P.2.1.2, P.2)) * H U +
              f (plaquetteHolonomy4D U
                (shiftSite4D (shiftSite4D (dblSite4D P.1) P.2.1.1) P.2.1.2, P.2)) * H U))
        (fun P _ ↦ ((hc _).add (hc _)).add ((hc _).add (hc _)))
    rw [e, h1]
    simp only [h2]
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card (Site4D Nf) : ℝ) = 16 * (Fintype.card (Site4D Nc) : ℝ) := by
    have h : Fintype.card (Site4D Nf) = 16 * Fintype.card (Site4D Nc) := by
      rw [card_site4D, card_site4D]
      simp only [Fin.prod_univ_four, hNf]
      ring
    rw [h]
    push_cast
    ring
  rw [hC, hP, hcard, ← Finset.mul_sum]
  ring

/-- **The cross moment of the squares of the coarse planes with the sum over all the
    squares.** On a fine box of the doubled sides, under Wilson's weight of a continuous `s`
    at a real setting `β`, for continuous `f`, `g`:
    `⟨coarsePlaneSum Nc f · plaqSum g⟩ = ⟨plaqSum f · plaqSum g⟩ / 4`. -/
theorem ymExpect4D_coarsePlaneSum_mul_plaqSum [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {f g : G → ℝ} (hf : Continuous f) (hg : Continuous g) :
    ymExpect4D G s β Nf (fun U ↦ coarsePlaneSum Nc f U * plaqSum g U) =
      ymExpect4D G s β Nf (fun U ↦ plaqSum f U * plaqSum g U) / 4 :=
  ymExpect4D_coarsePlaneSum_mul hNf hs β hf (continuous_plaqSum hg)
    (fun v U ↦ plaqSum_shiftConfig g v U)

end Cross

/-! ## Part 2. The variance of the energy of the move under Wilson's weight -/

section Variance

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

omit [T2Space G] [SecondCountableTopology G] in
/-- The variance along a tilt of Wilson's weight, at tilt zero, is Wilson's variance. -/
private lemma tiltVar_wilson_zero {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (s : G → ℝ) (β : ℝ)
    (X : (Link4D N → G) → ℝ) :
    tiltVar G (wilsonBoltzmann4D s β) X 0 =
      ymExpect4D G s β N (fun U ↦ X U ^ 2) - ymExpect4D G s β N X ^ 2 := by
  have h0 : tiltMom G (wilsonBoltzmann4D s β) X 0 0 = wilsonPartition4D G s β N :=
    tiltMom_zero_at_zero G _ X
  have h1 : tiltMom G (wilsonBoltzmann4D s β) X 1 0 =
      ∫ U : Link4D N → G, wilsonBoltzmann4D s β U * X U ∂(linkHaar4D G N) :=
    integral_congr_ae (Filter.Eventually.of_forall fun V ↦ by
      change Real.exp (0 * X V) * (X V ^ 1 * wilsonBoltzmann4D s β V) =
        wilsonBoltzmann4D s β V * X V
      rw [zero_mul, Real.exp_zero, one_mul, pow_one, mul_comm])
  have h2 : tiltMom G (wilsonBoltzmann4D s β) X 2 0 =
      ∫ U : Link4D N → G, wilsonBoltzmann4D s β U * X U ^ 2 ∂(linkHaar4D G N) :=
    integral_congr_ae (Filter.Eventually.of_forall fun V ↦ by
      change Real.exp (0 * X V) * (X V ^ 2 * wilsonBoltzmann4D s β V) =
        wilsonBoltzmann4D s β V * X V ^ 2
      rw [zero_mul, Real.exp_zero, one_mul, mul_comm])
  unfold tiltVar ymExpect4D
  rw [h0, h1, h2]

variable {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]

/-- **Under Wilson's weight the variance of the energy of the move is `β²` times sixteen
    times the variance of the sum over the squares of the coarse planes less the variance of
    the sum over all the squares.** On a fine box of the doubled sides, for a continuous `s`
    and a real `β`. -/
theorem tiltVar_moveEnergy_zero [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) :
    tiltVar G (wilsonBoltzmann4D s β) (moveEnergy Nc (Nf := Nf) s β) 0 =
      β ^ 2 * (16 * tiltVar G (wilsonBoltzmann4D s β) (coarsePlaneSum Nc (Nf := Nf) s) 0 -
        actionVariance s β Nf) := by
  have hP : Continuous (coarsePlaneSum Nc (Nf := Nf) s) := continuous_coarsePlaneSum hs
  have hS : Continuous (plaqSum s : (Link4D Nf → G) → ℝ) := continuous_plaqSum hs
  -- the three second moments
  have hPP : Continuous (fun U : Link4D Nf → G ↦ coarsePlaneSum Nc s U ^ 2) := hP.pow 2
  have hPS : Continuous (fun U : Link4D Nf → G ↦ coarsePlaneSum Nc s U * plaqSum s U) :=
    hP.mul hS
  have hSS : Continuous (fun U : Link4D Nf → G ↦ plaqSum s U ^ 2) := hS.pow 2
  have h16 : Continuous (fun U : Link4D Nf → G ↦ 16 * coarsePlaneSum Nc s U ^ 2) :=
    continuous_const.mul hPP
  have h8 : Continuous (fun U : Link4D Nf → G ↦ 8 * (coarsePlaneSum Nc s U * plaqSum s U)) :=
    continuous_const.mul hPS
  have h168 : Continuous (fun U : Link4D Nf → G ↦
      16 * coarsePlaneSum Nc s U ^ 2 - 8 * (coarsePlaneSum Nc s U * plaqSum s U)) :=
    h16.sub h8
  -- the cross moment
  have hcross : ymExpect4D G s β Nf (fun U ↦ coarsePlaneSum Nc s U * plaqSum s U) =
      ymExpect4D G s β Nf (fun U ↦ plaqSum s U ^ 2) / 4 := by
    have h := ymExpect4D_coarsePlaneSum_mul_plaqSum (Nc := Nc) hNf hs β hs hs
    have e : (fun U : Link4D Nf → G ↦ plaqSum s U * plaqSum s U) =
        fun U ↦ plaqSum s U ^ 2 := funext fun U ↦ (pow_two _).symm
    rw [e] at h
    exact h
  -- the second moment of the energy
  have hM2 : ymExpect4D G s β Nf (fun U ↦ moveEnergy Nc s β U ^ 2) =
      β ^ 2 * (16 * ymExpect4D G s β Nf (fun U ↦ coarsePlaneSum Nc s U ^ 2) -
        ymExpect4D G s β Nf (fun U ↦ plaqSum s U ^ 2)) := by
    have e : (fun U : Link4D Nf → G ↦ moveEnergy Nc s β U ^ 2) =
        fun U ↦ β ^ 2 * (16 * coarsePlaneSum Nc s U ^ 2 -
          8 * (coarsePlaneSum Nc s U * plaqSum s U) + plaqSum s U ^ 2) := by
      funext U
      unfold moveEnergy
      ring
    have e1 := ymExpect4D_const_mul G s β Nf (β ^ 2) (fun U : Link4D Nf → G ↦
      16 * coarsePlaneSum Nc s U ^ 2 - 8 * (coarsePlaneSum Nc s U * plaqSum s U) +
        plaqSum s U ^ 2)
    have e2 := ymExpect4D_add G hs β Nf h168 hSS
    have e3 := ymExpect4D_sub G hs β Nf h16 h8
    have e4 := ymExpect4D_const_mul G s β Nf 16 (fun U : Link4D Nf → G ↦
      coarsePlaneSum Nc s U ^ 2)
    have e5 := ymExpect4D_const_mul G s β Nf 8 (fun U : Link4D Nf → G ↦
      coarsePlaneSum Nc s U * plaqSum s U)
    rw [e, e1, e2, e3, e4, e5, hcross]
    ring
  have hM1 : ymExpect4D G s β Nf (moveEnergy Nc s β) = 0 := ymExpect4D_moveEnergy hNf hs β
  have hP1 : ymExpect4D G s β Nf (coarsePlaneSum Nc s) =
      ymExpect4D G s β Nf (plaqSum s) / 4 := ymExpect4D_coarsePlaneSum hNf hs β hs
  rw [tiltVar_wilson_zero, tiltVar_wilson_zero, hM2, hM1, hP1]
  unfold actionVariance
  ring

end Variance

/-! ## Part 3. The tilt of Wilson's weights by the squares of the coarse planes, and the
curvature of the move at Wilson's weight -/

section MoveZero

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- The comparison of the two fine boxes of the side `2N` for Wilson's weights at `β` tilted
    by `t` times the sum over the fine squares of the coarse planes. -/
def wilsonPlaneDefect (s : G → ℝ) (β : ℝ) (N : ℕ) [NeZero N] (t : ℝ) : ℝ :=
  envDefect G (wilsonBoltzmann4D s β : (Link4D (boxHalf4D (2 * N)) → G) → ℝ)
    (coarsePlaneSum (boxHalf4D N) (Nf := boxHalf4D (2 * N)) s)
    (wilsonBoltzmann4D s β : (Link4D (boxFull4D (2 * N)) → G) → ℝ)
    (coarsePlaneSum (boxFull4D N) (Nf := boxFull4D (2 * N)) s) t

/-- The shift of the mean along that tilt: twice the tilted mean of `coarsePlaneSum` on the
    half box less its tilted mean on the full box. -/
def wilsonPlaneShift (s : G → ℝ) (β : ℝ) (N : ℕ) [NeZero N] (t : ℝ) : ℝ :=
  2 * tiltMean G (wilsonBoltzmann4D s β : (Link4D (boxHalf4D (2 * N)) → G) → ℝ)
      (coarsePlaneSum (boxHalf4D N) (Nf := boxHalf4D (2 * N)) s) t -
    tiltMean G (wilsonBoltzmann4D s β : (Link4D (boxFull4D (2 * N)) → G) → ℝ)
      (coarsePlaneSum (boxFull4D N) (Nf := boxFull4D (2 * N)) s) t

/-- The curvature along that tilt: twice the tilted variance of `coarsePlaneSum` on the half
    box less its tilted variance on the full box. -/
def wilsonPlaneCurv (s : G → ℝ) (β : ℝ) (N : ℕ) [NeZero N] (t : ℝ) : ℝ :=
  2 * tiltVar G (wilsonBoltzmann4D s β : (Link4D (boxHalf4D (2 * N)) → G) → ℝ)
      (coarsePlaneSum (boxHalf4D N) (Nf := boxHalf4D (2 * N)) s) t -
    tiltVar G (wilsonBoltzmann4D s β : (Link4D (boxFull4D (2 * N)) → G) → ℝ)
      (coarsePlaneSum (boxFull4D N) (Nf := boxFull4D (2 * N)) s) t

/-- Wilson's weight is continuous, nonnegative and of positive integral. -/
private lemma wilson_facts {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ}
    (hs : Continuous s) (β : ℝ) :
    Continuous (wilsonBoltzmann4D s β : (Link4D N → G) → ℝ) ∧
      (∀ U : Link4D N → G, 0 ≤ wilsonBoltzmann4D s β U) ∧
      0 < ∫ U : Link4D N → G, wilsonBoltzmann4D s β U ∂(linkHaar4D G N) :=
  ⟨continuous_wilsonBoltzmann4D G hs β, fun U ↦ (wilsonBoltzmann4D_pos s β U).le,
    wilsonPartition4D_pos G hs β N⟩

/-- **The derivative of the comparison along the tilt of Wilson's weights by the squares of
    the coarse planes is the shift of the mean.** -/
theorem hasDerivAt_wilsonPlaneDefect {s : G → ℝ} (hs : Continuous s) (β : ℝ) (N : ℕ)
    [NeZero N] (t : ℝ) :
    HasDerivAt (wilsonPlaneDefect G s β N) (wilsonPlaneShift G s β N t) t := by
  obtain ⟨hCh, hCh0, hZh⟩ := wilson_facts G (N := boxHalf4D (2 * N)) hs β
  obtain ⟨hCf, hCf0, hZf⟩ := wilson_facts G (N := boxFull4D (2 * N)) hs β
  exact hasDerivAt_envDefect G hCh (continuous_coarsePlaneSum (Nc := boxHalf4D N) hs) hCh0 hZh
    hCf (continuous_coarsePlaneSum (Nc := boxFull4D N) hs) hCf0 hZf t

/-- **The derivative of the shift of the mean along that tilt is the curvature.** -/
theorem hasDerivAt_wilsonPlaneShift {s : G → ℝ} (hs : Continuous s) (β : ℝ) (N : ℕ)
    [NeZero N] (t : ℝ) :
    HasDerivAt (wilsonPlaneShift G s β N) (wilsonPlaneCurv G s β N t) t := by
  obtain ⟨hCh, hCh0, hZh⟩ := wilson_facts G (N := boxHalf4D (2 * N)) hs β
  obtain ⟨hCf, hCf0, hZf⟩ := wilson_facts G (N := boxFull4D (2 * N)) hs β
  exact ((tiltMean_hasDerivAt G hCh (continuous_coarsePlaneSum (Nc := boxHalf4D N) hs) hCh0 hZh
    t).const_mul 2).sub
    (tiltMean_hasDerivAt G hCf (continuous_coarsePlaneSum (Nc := boxFull4D N) hs) hCf0 hZf t)

/-- **At tilt zero the comparison is the comparison of the fine boxes at `β`.** -/
theorem wilsonPlaneDefect_zero (s : G → ℝ) {β : ℝ} (hβ : 0 ≤ β) (N : ℕ) [NeZero N] :
    wilsonPlaneDefect G s β N 0 = swapDefect4D G s β (2 * N) := by
  unfold wilsonPlaneDefect
  rw [envDefect_zero]
  exact (swapDefect4D_eq_logs (G := G) s hβ (2 * N)).symm

/-- **At tilt zero the shift of the mean is a quarter of the slope of the comparison in the
    setting.** -/
theorem wilsonPlaneShift_zero {s : G → ℝ} (hs : Continuous s) (β : ℝ) (N : ℕ) [NeZero N] :
    wilsonPlaneShift G s β N 0 = defectSlope s β (2 * N) / 4 :=
  (hasDerivAt_wilsonPlaneDefect G hs β N 0).unique
    (hasDerivAt_envDefect_wilson_coarsePlaneSum G hs β N)

/-- **The curvature of the move at Wilson's weight.** For a continuous `s`, every real `β`
    and every side `N`: at tilt zero the curvature along the move of the setting onto the
    squares of the coarse planes is `β²` times sixteen times the curvature of the tilt of
    Wilson's weights by those squares, at tilt zero, less the curvature of the comparison of
    the fine boxes in the setting. -/
theorem moveCurv_zero {s : G → ℝ} (hs : Continuous s) (β : ℝ) (N : ℕ) [NeZero N] :
    moveCurv G s β N 0 =
      β ^ 2 * (16 * wilsonPlaneCurv G s β N 0 - defectCurvature s β (2 * N)) := by
  have hN2 : 0 < 2 * N := Nat.mul_pos (by norm_num) (Nat.pos_of_ne_zero (NeZero.ne N))
  unfold moveCurv wilsonPlaneCurv defectCurvature
  rw [tiltVar_moveEnergy_zero G (boxHalf4D_double_eq N) hs β,
    tiltVar_moveEnergy_zero G (boxFull4D_double_eq N) hs β,
    actionVarianceHalf_of_pos s β hN2, actionVarianceFull_of_pos s β hN2]
  ring

end MoveZero

end

end Aperanton.CurvatureOfTheMoveAtWilsonsWeightAndTheCrossMomentOfTheCoarsePlaneSquares4D
