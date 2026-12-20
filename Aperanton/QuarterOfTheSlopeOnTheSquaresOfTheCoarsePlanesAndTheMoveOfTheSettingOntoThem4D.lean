/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FineSquaresOfTheCoarsePlanesUnderTheBlockFieldAndTheCoarseWeightTheyCarry4D
import Aperanton.LatticeSchwingerO4

/-!
# The squares of the coarse planes under Wilson's weight, and the move of the setting onto them

Namespace
`Aperanton.QuarterOfTheSlopeOnTheSquaresOfTheCoarsePlanesAndTheMoveOfTheSettingOntoThem4D`.

Under Wilson's weight on a torus the mean of a function of a square does not depend on the
site of the square. On a fine box of the doubled sides one fine square of four lies in a
coarse plane, so the mean of the sum over those squares is a quarter of the mean of the sum
over all the squares.

* `ymExpect4D_hol_site_const`: the mean of `f` at the square `(x; pq)` under Wilson's weight is
  its mean at the square `(0; pq)`.
* `continuous_coarsePlaneSum`, `ymExpect4D_coarsePlaneSum`: under Wilson's weight of a
  continuous `s` at any real setting, for a continuous `f`,
  `⟨coarsePlaneSum Nc f⟩ = ⟨plaqSum f⟩ / 4`.
* `hasDerivAt_envDefect_wilson_coarsePlaneSum`: for the two fine boxes of the side `2N` with
  Wilson's weights at `β` and the energies `coarsePlaneSum`, the comparison of the tilted
  weights has, at tilt zero, the derivative `defectSlope s β (2N) / 4`: a quarter of the slope
  of the comparison in the setting.
* `moveEnergy Nc s β U = β (4 coarsePlaneSum Nc s U - plaqSum s U)`: the energy that moves
  the setting `β` from all the squares onto the squares of the coarse planes, where it stands
  at `4β`; `continuous_moveEnergy`; `ymExpect4D_moveEnergy`: its mean under Wilson's weight at
  `β` is zero.
* `moveDefect G s β N t`: the comparison of the two fine boxes of the side `2N` for the
  weights `exp (t · moveEnergy) · (Wilson's weight at β)`. `moveDefect_zero`: for `0 ≤ β` it
  is `swapDefect4D G s β (2N)` at `t = 0`. `moveDefect_one`: for a continuous class function
  `s` it is `swapDefect4D G (convLog s (4β) 0) 1 N` at `t = 1`, the comparison of the coarse
  boxes for the logarithm of the fourfold convolution of `exp (4β s)`.
* `moveShift G s β N t`: twice the tilted mean of the energy of the move on the half box less
  its tilted mean on the full box; `hasDerivAt_moveDefect`: it is the derivative of
  `moveDefect` at every tilt; `moveShift_zero`: it is zero at `t = 0`, so the comparison along
  the move has slope zero at Wilson's weight.
* `moveCurv G s β N t`: twice the variance of the energy of the move on the tilted half box
  less its variance on the tilted full box; `hasDerivAt_moveShift`: it is the derivative of
  `moveShift` at every tilt. `swapDefect4D_convLog_le_of_moveCurv_le`: if `moveCurv ≤ w` on
  `(0, 1)`, the comparison at the moved end is at most the comparison at Wilson's end plus
  `w / 2`. `swapDefect4D_le_convLog_of_le_moveCurv`: if `-w ≤ moveCurv` on `(0, 1)`, the
  comparison at Wilson's end is at most the comparison at the moved end plus `w / 2`.
  `abs_swapDefect4D_sub_convLog_le_of_abs_moveCurv_le`: the two together.

No order between the two ends is stated here: the two ends differ by the curvature along the
move, and each bound above asks a bound of that curvature.
-/

set_option autoImplicit false

open Filter MeasureTheory

namespace Aperanton.QuarterOfTheSlopeOnTheSquaresOfTheCoarsePlanesAndTheMoveOfTheSettingOntoThem4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimplyConnectedHeatKernelBridge4D
open Aperanton.UnboundedCold Aperanton.SwapDefectEnlargement
open Aperanton.OptimalFourDimSymBoxContraction4D
open Aperanton.TraceRung Aperanton.WilsonTimeSymmetries4D
open Aperanton.SecondOrderPartOfTheCentredStepThroughTheVarianceAlongTheTilt4D
open Aperanton.StepFromExponentialMeansOnBothBoxesAndTheShiftOfTheMeanAlongTheTilt4D
open Aperanton.RelativeRateOfTheShiftOfTheMeanAlongTheTiltOfTwoEnergies4D
open Aperanton.CurvatureOfTheReadTiltAskedOnlyAtTheColdTilts4D
open Aperanton.FineSquaresOfTheCoarsePlanesUnderTheBlockFieldAndTheCoarseWeightTheyCarry4D
open Aperanton.ComparisonStepFromTheLogarithmsOfTheTwoTotals4D (swapDefect4D_eq_logs)
open Aperanton.DressedBlockedTheory4D (boxHalf4D_double_eq boxFull4D_double_eq)
open Aperanton.Klitys (plaqSum continuous_plaqSum defectSlope meanActionHalf_of_pos
  meanActionFull_of_pos)
open Aperanton.Peristrophe (shiftConfig plaquetteHolonomy4D_shiftConfig ymExpect4D_site_const
  ymExpect4D_sum)

noncomputable section

/-! ## Part 1. The mean of the squares of the coarse planes under Wilson's weight -/

section Means

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

omit [T2Space G] [SecondCountableTopology G] in
/-- **Under Wilson's weight on a torus the mean of a function of a square does not depend on
    the site of the square.** -/
theorem ymExpect4D_hol_site_const {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (s : G → ℝ) (β : ℝ)
    (f : G → ℝ) (x : Site4D N) (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) :
    ymExpect4D G s β N (fun U ↦ f (plaquetteHolonomy4D U (x, pq))) =
      ymExpect4D G s β N (fun U ↦ f (plaquetteHolonomy4D U (0, pq))) :=
  ymExpect4D_site_const s β (fun y U ↦ f (plaquetteHolonomy4D U (y, pq)))
    (fun y v U ↦ by rw [plaquetteHolonomy4D_shiftConfig]) x

variable {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] in
/-- The sum of a continuous function over the fine squares of the coarse planes is
    continuous. -/
theorem continuous_coarsePlaneSum {s : G → ℝ} (hs : Continuous s) :
    Continuous (coarsePlaneSum Nc (Nf := Nf) s) := by
  unfold coarsePlaneSum
  exact continuous_finsetSum _ fun P _ ↦
    ((hs.comp (continuous_plaquetteHolonomy4D G _)).add
      (hs.comp (continuous_plaquetteHolonomy4D G _))).add
    ((hs.comp (continuous_plaquetteHolonomy4D G _)).add
      (hs.comp (continuous_plaquetteHolonomy4D G _)))

/-- **Under Wilson's weight the mean of the sum over the fine squares of the coarse planes is
    a quarter of the mean of the sum over all the fine squares.** On a fine box of the doubled
    sides, for Wilson's weight of a continuous `s` at a real setting `β` and a continuous
    `f`. -/
theorem ymExpect4D_coarsePlaneSum [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {f : G → ℝ} (hf : Continuous f) :
    ymExpect4D G s β Nf (coarsePlaneSum Nc f) = ymExpect4D G s β Nf (plaqSum f) / 4 := by
  obtain ⟨m, hm⟩ : ∃ m : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } → ℝ,
      ∀ (x : Site4D Nf) (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }),
        ymExpect4D G s β Nf (fun U ↦ f (plaquetteHolonomy4D U (x, pq))) = m pq :=
    ⟨fun pq ↦ ymExpect4D G s β Nf (fun U ↦ f (plaquetteHolonomy4D U (0, pq))),
      fun x pq ↦ ymExpect4D_hol_site_const s β f x pq⟩
  have hc : ∀ p : Plaquette4D Nf,
      Continuous (fun U : Link4D Nf → G ↦ f (plaquetteHolonomy4D U p)) :=
    fun p ↦ hf.comp (continuous_plaquetteHolonomy4D G p)
  -- the sum over all the fine squares
  have hP : ymExpect4D G s β Nf (plaqSum f) =
      (Fintype.card (Site4D Nf) : ℝ) * ∑ pq, m pq := by
    have h1 : ymExpect4D G s β Nf (plaqSum f) =
        ∑ p : Plaquette4D Nf, ymExpect4D G s β Nf (fun U ↦ f (plaquetteHolonomy4D U p)) :=
      ymExpect4D_sum hs β Finset.univ (fun p U ↦ f (plaquetteHolonomy4D U p))
        (fun p _ ↦ hc p)
    rw [h1, Fintype.sum_prod_type]
    simp only [hm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  -- the sum over the fine squares of the coarse planes
  have h2 : ∀ P : Plaquette4D Nc,
      ymExpect4D G s β Nf (fun U ↦
        f (plaquetteHolonomy4D U (dblSite4D P.1, P.2)) +
            f (plaquetteHolonomy4D U (shiftSite4D (dblSite4D P.1) P.2.1.1, P.2)) +
          (f (plaquetteHolonomy4D U (shiftSite4D (dblSite4D P.1) P.2.1.2, P.2)) +
            f (plaquetteHolonomy4D U
              (shiftSite4D (shiftSite4D (dblSite4D P.1) P.2.1.1) P.2.1.2, P.2)))) =
        4 * m P.2 := fun P ↦ by
    have c1 := hc (dblSite4D P.1, P.2)
    have c2 := hc (shiftSite4D (dblSite4D P.1) P.2.1.1, P.2)
    have c3 := hc (shiftSite4D (dblSite4D P.1) P.2.1.2, P.2)
    have c4 := hc (shiftSite4D (shiftSite4D (dblSite4D P.1) P.2.1.1) P.2.1.2, P.2)
    have c12 : Continuous (fun U : Link4D Nf → G ↦
        f (plaquetteHolonomy4D U (dblSite4D P.1, P.2)) +
          f (plaquetteHolonomy4D U (shiftSite4D (dblSite4D P.1) P.2.1.1, P.2))) := c1.add c2
    have c34 : Continuous (fun U : Link4D Nf → G ↦
        f (plaquetteHolonomy4D U (shiftSite4D (dblSite4D P.1) P.2.1.2, P.2)) +
          f (plaquetteHolonomy4D U
            (shiftSite4D (shiftSite4D (dblSite4D P.1) P.2.1.1) P.2.1.2, P.2))) := c3.add c4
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
  have hC : ymExpect4D G s β Nf (coarsePlaneSum Nc f) =
      (Fintype.card (Site4D Nc) : ℝ) * ∑ pq, 4 * m pq := by
    have h1 : ymExpect4D G s β Nf (coarsePlaneSum Nc f) =
        ∑ P : Plaquette4D Nc, ymExpect4D G s β Nf (fun U ↦
          f (plaquetteHolonomy4D U (dblSite4D P.1, P.2)) +
              f (plaquetteHolonomy4D U (shiftSite4D (dblSite4D P.1) P.2.1.1, P.2)) +
            (f (plaquetteHolonomy4D U (shiftSite4D (dblSite4D P.1) P.2.1.2, P.2)) +
              f (plaquetteHolonomy4D U
                (shiftSite4D (shiftSite4D (dblSite4D P.1) P.2.1.1) P.2.1.2, P.2)))) :=
      ymExpect4D_sum hs β Finset.univ (fun (P : Plaquette4D Nc) (U : Link4D Nf → G) ↦
          f (plaquetteHolonomy4D U (dblSite4D P.1, P.2)) +
              f (plaquetteHolonomy4D U (shiftSite4D (dblSite4D P.1) P.2.1.1, P.2)) +
            (f (plaquetteHolonomy4D U (shiftSite4D (dblSite4D P.1) P.2.1.2, P.2)) +
              f (plaquetteHolonomy4D U
                (shiftSite4D (shiftSite4D (dblSite4D P.1) P.2.1.1) P.2.1.2, P.2))))
        (fun P _ ↦ ((hc _).add (hc _)).add ((hc _).add (hc _)))
    rw [h1]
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

/-- The energy of the move of the setting `β` onto the fine squares of the coarse planes:
    `β (4 coarsePlaneSum - plaqSum)`. Added to Wilson's action at `β` it leaves the setting
    `4β` on the squares of the coarse planes and nothing on the other squares. -/
def moveEnergy (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] {Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)]
    (s : G → ℝ) (β : ℝ) (U : Link4D Nf → G) : ℝ :=
  β * (4 * coarsePlaneSum Nc s U - plaqSum s U)

/-- The energy of the move is continuous. -/
theorem continuous_moveEnergy [∀ μ, NeZero (Nf μ)] {s : G → ℝ} (hs : Continuous s) (β : ℝ) :
    Continuous (moveEnergy Nc (Nf := Nf) s β) := by
  unfold moveEnergy
  exact continuous_const.mul
    ((continuous_const.mul (continuous_coarsePlaneSum hs)).sub (continuous_plaqSum hs))

/-- **Under Wilson's weight at `β` the mean of the energy of the move is zero.** -/
theorem ymExpect4D_moveEnergy [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) :
    ymExpect4D G s β Nf (moveEnergy Nc s β) = 0 := by
  have h1 := ymExpect4D_coarsePlaneSum (Nc := Nc) hNf hs β hs
  have hcs : Continuous (coarsePlaneSum Nc (Nf := Nf) s) := continuous_coarsePlaneSum hs
  have hp : Continuous (plaqSum s : (Link4D Nf → G) → ℝ) := continuous_plaqSum hs
  have h4 : Continuous (fun U : Link4D Nf → G ↦ 4 * coarsePlaneSum Nc s U) :=
    continuous_const.mul hcs
  have e1 : ymExpect4D G s β Nf (moveEnergy Nc s β) =
      β * ymExpect4D G s β Nf (fun U ↦ 4 * coarsePlaneSum Nc s U - plaqSum s U) :=
    ymExpect4D_const_mul G s β Nf β _
  have e2 : ymExpect4D G s β Nf (fun U ↦ 4 * coarsePlaneSum Nc s U - plaqSum s U) =
      ymExpect4D G s β Nf (fun U ↦ 4 * coarsePlaneSum Nc s U) -
        ymExpect4D G s β Nf (plaqSum s) :=
    ymExpect4D_sub G hs β Nf h4 hp
  have e3 : ymExpect4D G s β Nf (fun U ↦ 4 * coarsePlaneSum Nc s U) =
      4 * ymExpect4D G s β Nf (coarsePlaneSum Nc s) :=
    ymExpect4D_const_mul G s β Nf 4 _
  rw [e1, e2, e3, h1]
  ring

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- Wilson's weight at `β` tilted fully by the energy of the move is the weight of the setting
    `4β` on the fine squares of the coarse planes. -/
private lemma exp_moveEnergy_mul_wilsonBoltzmann4D [∀ μ, NeZero (Nf μ)] (s : G → ℝ) (β : ℝ)
    (U : Link4D Nf → G) :
    Real.exp (moveEnergy Nc s β U) * wilsonBoltzmann4D s β U =
      Real.exp (4 * β * coarsePlaneSum Nc s U) := by
  have hw : wilsonBoltzmann4D s β U = Real.exp (β * plaqSum s U) := rfl
  rw [hw, ← Real.exp_add]
  congr 1
  unfold moveEnergy
  ring

end Means

/-! ## Part 2. The comparison of the two fine boxes along the move -/

section Move

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- Wilson's weight is continuous, nonnegative and of positive integral. -/
private lemma wilson_facts {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ}
    (hs : Continuous s) (β : ℝ) :
    Continuous (wilsonBoltzmann4D s β : (Link4D N → G) → ℝ) ∧
      (∀ U : Link4D N → G, 0 ≤ wilsonBoltzmann4D s β U) ∧
      0 < ∫ U : Link4D N → G, wilsonBoltzmann4D s β U ∂(linkHaar4D G N) :=
  ⟨continuous_wilsonBoltzmann4D G hs β, fun U ↦ (wilsonBoltzmann4D_pos s β U).le,
    wilsonPartition4D_pos G hs β N⟩

omit [T2Space G] [SecondCountableTopology G] in
/-- The mean at tilt zero under Wilson's weight is Wilson's mean. -/
private lemma tiltMean_wilson_zero {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (s : G → ℝ) (β : ℝ)
    (X : (Link4D N → G) → ℝ) :
    tiltMean G (wilsonBoltzmann4D s β) X 0 = ymExpect4D G s β N X := by
  rw [tiltMean_zero]
  rfl

/-- **At Wilson's weight the tilt by the squares of the coarse planes has a quarter of the
    slope of the comparison.** For a continuous `s`, a real `β` and a side `N`: for the two
    fine boxes of the side `2N` with Wilson's weights at `β` and the energies
    `coarsePlaneSum`, the comparison of the tilted weights has the derivative
    `defectSlope s β (2N) / 4` at tilt zero. -/
theorem hasDerivAt_envDefect_wilson_coarsePlaneSum {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (N : ℕ) [NeZero N] :
    HasDerivAt
      (envDefect G (wilsonBoltzmann4D s β : (Link4D (boxHalf4D (2 * N)) → G) → ℝ)
        (coarsePlaneSum (boxHalf4D N) (Nf := boxHalf4D (2 * N)) s)
        (wilsonBoltzmann4D s β : (Link4D (boxFull4D (2 * N)) → G) → ℝ)
        (coarsePlaneSum (boxFull4D N) (Nf := boxFull4D (2 * N)) s))
      (defectSlope s β (2 * N) / 4) 0 := by
  have hN2 : 0 < 2 * N := Nat.mul_pos (by norm_num) (Nat.pos_of_ne_zero (NeZero.ne N))
  obtain ⟨hCh, hCh0, hZh⟩ := wilson_facts G (N := boxHalf4D (2 * N)) hs β
  obtain ⟨hCf, hCf0, hZf⟩ := wilson_facts G (N := boxFull4D (2 * N)) hs β
  have h := hasDerivAt_envDefect G hCh (continuous_coarsePlaneSum (Nc := boxHalf4D N) hs)
    hCh0 hZh hCf (continuous_coarsePlaneSum (Nc := boxFull4D N) hs) hCf0 hZf 0
  refine h.congr_deriv ?_
  rw [tiltMean_wilson_zero, tiltMean_wilson_zero,
    ymExpect4D_coarsePlaneSum (boxHalf4D_double_eq N) hs β hs,
    ymExpect4D_coarsePlaneSum (boxFull4D_double_eq N) hs β hs]
  unfold defectSlope
  rw [meanActionHalf_of_pos s β hN2, meanActionFull_of_pos s β hN2]
  ring

/-- The comparison along the move: twice the logarithm of the total of the half box less the
    logarithm of the total of the full box, for the weights
    `exp (t · moveEnergy) · (Wilson's weight at β)` on the two fine boxes of the side `2N`. -/
def moveDefect (s : G → ℝ) (β : ℝ) (N : ℕ) [NeZero N] (t : ℝ) : ℝ :=
  envDefect G (wilsonBoltzmann4D s β : (Link4D (boxHalf4D (2 * N)) → G) → ℝ)
    (moveEnergy (boxHalf4D N) (Nf := boxHalf4D (2 * N)) s β)
    (wilsonBoltzmann4D s β : (Link4D (boxFull4D (2 * N)) → G) → ℝ)
    (moveEnergy (boxFull4D N) (Nf := boxFull4D (2 * N)) s β) t

/-- The shift of the mean along the move: twice the tilted mean of the energy of the move on
    the half box less its tilted mean on the full box. -/
def moveShift (s : G → ℝ) (β : ℝ) (N : ℕ) [NeZero N] (t : ℝ) : ℝ :=
  2 * tiltMean G (wilsonBoltzmann4D s β : (Link4D (boxHalf4D (2 * N)) → G) → ℝ)
      (moveEnergy (boxHalf4D N) (Nf := boxHalf4D (2 * N)) s β) t -
    tiltMean G (wilsonBoltzmann4D s β : (Link4D (boxFull4D (2 * N)) → G) → ℝ)
      (moveEnergy (boxFull4D N) (Nf := boxFull4D (2 * N)) s β) t

/-- The curvature along the move: twice the variance of the energy of the move on the tilted
    half box less its variance on the tilted full box. -/
def moveCurv (s : G → ℝ) (β : ℝ) (N : ℕ) [NeZero N] (t : ℝ) : ℝ :=
  2 * tiltVar G (wilsonBoltzmann4D s β : (Link4D (boxHalf4D (2 * N)) → G) → ℝ)
      (moveEnergy (boxHalf4D N) (Nf := boxHalf4D (2 * N)) s β) t -
    tiltVar G (wilsonBoltzmann4D s β : (Link4D (boxFull4D (2 * N)) → G) → ℝ)
      (moveEnergy (boxFull4D N) (Nf := boxFull4D (2 * N)) s β) t

/-- The weights and the energies of the two boxes: they are continuous, the weights are
    nonnegative, and their integrals are positive. -/
private lemma move_pair_facts {s : G → ℝ} (hs : Continuous s) (β : ℝ) (N : ℕ) [NeZero N] :
    Continuous (wilsonBoltzmann4D s β : (Link4D (boxHalf4D (2 * N)) → G) → ℝ) ∧
      Continuous (moveEnergy (G := G) (boxHalf4D N) (Nf := boxHalf4D (2 * N)) s β) ∧
      (∀ U : Link4D (boxHalf4D (2 * N)) → G, 0 ≤ wilsonBoltzmann4D s β U) ∧
      (0 < ∫ U : Link4D (boxHalf4D (2 * N)) → G, wilsonBoltzmann4D s β U
        ∂(linkHaar4D G (boxHalf4D (2 * N)))) ∧
      Continuous (wilsonBoltzmann4D s β : (Link4D (boxFull4D (2 * N)) → G) → ℝ) ∧
      Continuous (moveEnergy (G := G) (boxFull4D N) (Nf := boxFull4D (2 * N)) s β) ∧
      (∀ U : Link4D (boxFull4D (2 * N)) → G, 0 ≤ wilsonBoltzmann4D s β U) ∧
      (0 < ∫ U : Link4D (boxFull4D (2 * N)) → G, wilsonBoltzmann4D s β U
        ∂(linkHaar4D G (boxFull4D (2 * N)))) := by
  obtain ⟨hCh, hCh0, hZh⟩ := wilson_facts G (N := boxHalf4D (2 * N)) hs β
  obtain ⟨hCf, hCf0, hZf⟩ := wilson_facts G (N := boxFull4D (2 * N)) hs β
  exact ⟨hCh, continuous_moveEnergy hs β, hCh0, hZh, hCf, continuous_moveEnergy hs β, hCf0,
    hZf⟩

/-- **The derivative of the comparison along the move is the shift of the mean.** -/
theorem hasDerivAt_moveDefect {s : G → ℝ} (hs : Continuous s) (β : ℝ) (N : ℕ) [NeZero N]
    (t : ℝ) : HasDerivAt (moveDefect G s β N) (moveShift G s β N t) t := by
  obtain ⟨hCh, hXh, hCh0, hZh, hCf, hXf, hCf0, hZf⟩ := move_pair_facts G hs β N
  exact hasDerivAt_envDefect G hCh hXh hCh0 hZh hCf hXf hCf0 hZf t

/-- **The derivative of the shift of the mean along the move is the curvature.** -/
theorem hasDerivAt_moveShift {s : G → ℝ} (hs : Continuous s) (β : ℝ) (N : ℕ) [NeZero N]
    (t : ℝ) : HasDerivAt (moveShift G s β N) (moveCurv G s β N t) t := by
  obtain ⟨hCh, hXh, hCh0, hZh, hCf, hXf, hCf0, hZf⟩ := move_pair_facts G hs β N
  exact ((tiltMean_hasDerivAt G hCh hXh hCh0 hZh t).const_mul 2).sub
    (tiltMean_hasDerivAt G hCf hXf hCf0 hZf t)

/-- **The comparison along the move has slope zero at Wilson's weight.** -/
theorem moveShift_zero {s : G → ℝ} (hs : Continuous s) (β : ℝ) (N : ℕ) [NeZero N] :
    moveShift G s β N 0 = 0 := by
  unfold moveShift
  rw [tiltMean_wilson_zero, tiltMean_wilson_zero,
    ymExpect4D_moveEnergy (boxHalf4D_double_eq N) hs β,
    ymExpect4D_moveEnergy (boxFull4D_double_eq N) hs β]
  ring

/-- **At tilt zero the comparison along the move is the comparison of the fine boxes at
    `β`.** -/
theorem moveDefect_zero (s : G → ℝ) {β : ℝ} (hβ : 0 ≤ β) (N : ℕ) [NeZero N] :
    moveDefect G s β N 0 = swapDefect4D G s β (2 * N) := by
  unfold moveDefect
  rw [envDefect_zero]
  exact (swapDefect4D_eq_logs (G := G) s hβ (2 * N)).symm

/-- **At tilt one the comparison along the move is the comparison of the coarse boxes for the
    fourfold convolution at four times the setting.** For a continuous class function `s`:
    `moveDefect G s β N 1 = swapDefect4D G (convLog s (4β) 0) 1 N`. -/
theorem moveDefect_one {s : G → ℝ} (hs : Continuous s)
    (hsc : ∀ g u : G, s (g * u * g⁻¹) = s u) (β : ℝ) (N : ℕ) [NeZero N] :
    moveDefect G s β N 1 = swapDefect4D G (convLog s (4 * β) 0) 1 N := by
  have hh : ∫ U : Link4D (boxHalf4D (2 * N)) → G,
        Real.exp (moveEnergy (boxHalf4D N) s β U) * wilsonBoltzmann4D s β U
          ∂(linkHaar4D G (boxHalf4D (2 * N))) =
      wilsonPartition4D G (convLog s (4 * β) 0) 1 (boxHalf4D N) :=
    (integral_congr_ae (Filter.Eventually.of_forall fun U ↦
      exp_moveEnergy_mul_wilsonBoltzmann4D (Nc := boxHalf4D N) s β U)).trans
      (integral_exp_coarsePlaneSum (boxHalf4D_double_eq N) hs hsc (4 * β))
  have hf : ∫ U : Link4D (boxFull4D (2 * N)) → G,
        Real.exp (moveEnergy (boxFull4D N) s β U) * wilsonBoltzmann4D s β U
          ∂(linkHaar4D G (boxFull4D (2 * N))) =
      wilsonPartition4D G (convLog s (4 * β) 0) 1 (boxFull4D N) :=
    (integral_congr_ae (Filter.Eventually.of_forall fun U ↦
      exp_moveEnergy_mul_wilsonBoltzmann4D (Nc := boxFull4D N) s β U)).trans
      (integral_exp_coarsePlaneSum (boxFull4D_double_eq N) hs hsc (4 * β))
  unfold moveDefect
  rw [envDefect_one, hh, hf]
  exact (swapDefect4D_eq_logs (G := G) (convLog s (4 * β) 0) zero_le_one N).symm

/-- **The moved end from above, from an upper bound of the curvature along the move.** For a
    continuous class function `s` and `0 ≤ β`: if the curvature along the move is at most `w`
    on `(0, 1)`, the comparison of the coarse boxes for the fourfold convolution at `4β` is at
    most the comparison of the fine boxes at `β` plus `w / 2`. -/
theorem swapDefect4D_convLog_le_of_moveCurv_le {s : G → ℝ} (hs : Continuous s)
    (hsc : ∀ g u : G, s (g * u * g⁻¹) = s u) {β : ℝ} (hβ : 0 ≤ β) (N : ℕ) [NeZero N] {w : ℝ}
    (hw : ∀ t ∈ Set.Ioo (0 : ℝ) 1, moveCurv G s β N t ≤ w) :
    swapDefect4D G (convLog s (4 * β) 0) 1 N ≤ swapDefect4D G s β (2 * N) + w / 2 := by
  have h := le_second_order_of_second_deriv_le (f := moveDefect G s β N)
    (g := moveShift G s β N) (h := moveCurv G s β N) (a := moveDefect G s β N 0) (s₀ := 0)
    (w := w) zero_le_one (hasDerivAt_moveDefect G hs β N) (hasDerivAt_moveShift G hs β N)
    le_rfl (moveShift_zero G hs β N).le hw
  have h0 := moveDefect_zero G s hβ N
  have h1 := moveDefect_one G hs hsc β N
  simp only [add_zero, mul_one] at h
  linarith

/-- **Wilson's end from above, from a lower bound of the curvature along the move.** For a
    continuous class function `s` and `0 ≤ β`: if the curvature along the move is at least
    `-w` on `(0, 1)`, the comparison of the fine boxes at `β` is at most the comparison of the
    coarse boxes for the fourfold convolution at `4β` plus `w / 2`. -/
theorem swapDefect4D_le_convLog_of_le_moveCurv {s : G → ℝ} (hs : Continuous s)
    (hsc : ∀ g u : G, s (g * u * g⁻¹) = s u) {β : ℝ} (hβ : 0 ≤ β) (N : ℕ) [NeZero N] {w : ℝ}
    (hw : ∀ t ∈ Set.Ioo (0 : ℝ) 1, -w ≤ moveCurv G s β N t) :
    swapDefect4D G s β (2 * N) ≤ swapDefect4D G (convLog s (4 * β) 0) 1 N + w / 2 := by
  have hf : ∀ t : ℝ, HasDerivAt (fun τ : ℝ ↦ -moveDefect G s β N τ)
      (-moveShift G s β N t) t := fun t ↦ (hasDerivAt_moveDefect G hs β N t).neg
  have hg : ∀ t : ℝ, HasDerivAt (fun τ : ℝ ↦ -moveShift G s β N τ)
      (-moveCurv G s β N t) t := fun t ↦ (hasDerivAt_moveShift G hs β N t).neg
  have hg0 : -moveShift G s β N 0 ≤ 0 := by
    rw [moveShift_zero G hs β N]
    norm_num
  have hcurv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, -moveCurv G s β N t ≤ w := fun t ht ↦ by
    have := hw t ht
    linarith
  have h := le_second_order_of_second_deriv_le (f := fun τ : ℝ ↦ -moveDefect G s β N τ)
    (g := fun τ : ℝ ↦ -moveShift G s β N τ) (h := fun τ : ℝ ↦ -moveCurv G s β N τ)
    (a := -moveDefect G s β N 0) (s₀ := 0) (w := w) zero_le_one hf hg le_rfl hg0 hcurv
  have h0 := moveDefect_zero G s hβ N
  have h1 := moveDefect_one G hs hsc β N
  simp only [add_zero, mul_one] at h
  linarith

/-- **The two ends of the move differ by at most half a bound of the curvature along it.**
    For a continuous class function `s` and `0 ≤ β`: if `|moveCurv| ≤ w` on `(0, 1)`, then
    `|swapDefect4D G s β (2N) - swapDefect4D G (convLog s (4β) 0) 1 N| ≤ w / 2`. -/
theorem abs_swapDefect4D_sub_convLog_le_of_abs_moveCurv_le {s : G → ℝ} (hs : Continuous s)
    (hsc : ∀ g u : G, s (g * u * g⁻¹) = s u) {β : ℝ} (hβ : 0 ≤ β) (N : ℕ) [NeZero N] {w : ℝ}
    (hw : ∀ t ∈ Set.Ioo (0 : ℝ) 1, |moveCurv G s β N t| ≤ w) :
    |swapDefect4D G s β (2 * N) - swapDefect4D G (convLog s (4 * β) 0) 1 N| ≤ w / 2 := by
  have h1 := swapDefect4D_convLog_le_of_moveCurv_le G hs hsc hβ N
    (fun t ht ↦ (abs_le.mp (hw t ht)).2)
  have h2 := swapDefect4D_le_convLog_of_le_moveCurv G hs hsc hβ N
    (fun t ht ↦ (abs_le.mp (hw t ht)).1)
  rw [abs_le]
  constructor <;> linarith

end Move

end

end Aperanton.QuarterOfTheSlopeOnTheSquaresOfTheCoarsePlanesAndTheMoveOfTheSettingOntoThem4D
