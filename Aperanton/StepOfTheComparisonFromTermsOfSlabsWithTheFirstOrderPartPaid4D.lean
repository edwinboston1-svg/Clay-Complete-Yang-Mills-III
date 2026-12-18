/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ShiftOfTheMeanOfATermOfASlabBetweenTwoLongCirclesWithTheSlabCarriedOver4D
import Aperanton.SlopeAtTiltZeroOfTheStapledStepFromTermsOnTwoSlicesAndTheStepWithTheCurvature4D
import Aperanton.StepFromExponentialMeansOnBothBoxesAndTheShiftOfTheMeanAlongTheTilt4D

/-!
# The step of the comparison from energies that are sums of terms of slabs

Namespace `Aperanton.StepOfTheComparisonFromTermsOfSlabsWithTheFirstOrderPartPaid4D`.

At the side `2N` with the slice `slice4 N`, on the half box `cons4 (2N) (slice4 N)` and the full
box `cons4 (4N) (slice4 N)`: the energy of the half box is a finite sum of continuous
gauge-invariant functions `F i` of the links of closed slabs of at most `N` layers, with
`|F i| ≤ C i`, and the energy of the full box is the sum of two carried copies of each term.
The first-order part of the step, `2 ⟨E_h⟩ - ⟨E_f⟩`, is at most `6 (∑ C i) (exp (43 r) - 1)` in
absolute value, `r ≤ 1/40` a bound of the comparison of the box of the side `N` at the colder
coupling. A plaquette with a time side, a loop, and any gauge-invariant function of the links
between `n + 2` consecutive slices is such a term.

* `abs_two_mul_mean_sub_mean_of_slab_terms`: the first-order part.
* `comparison_step_le_of_slab_terms`: with two bounds of carried weights between exponentials of
  the two energies times Wilson's weight,
  `A(y'; 4N) ≤ A(y; 2N) + 2 κ_h - κ_f + 2 log ⟨exp (E_h - ⟨E_h⟩)⟩ + 6 (∑ C i) (exp (43 r) - 1)`.
* `tiltSlope_zero_le_of_energy_sandwich`, `swapDefect4D_le_of_energy_sandwich_and_curvature`:
  for ANY two continuous energies that bound the remainders of the stapled step, the slope at
  tilt zero is at most `2 κ_h - κ_f + (2 ⟨E_h⟩ - ⟨E_f⟩)`, and the step follows with half a bound
  of the curvature of the tilt.
* `tiltSlope_zero_le_of_slab_sandwich`, `swapDefect4D_le_of_slab_sandwich_and_curvature`: the
  same with energies that are sums of terms of slabs:
  `A(β; 4N) ≤ A(b; 2N) + 2 κ_h - κ_f + 6 (∑ C i) (exp (43 r) - 1) + c_hi / 2`.
* `SlabTermStep`, `swapDefect4D_le_of_slabTermStep`, `StapledSlabSandwich`,
  `swapDefect4D_le_of_stapledSlabSandwich`: the two forms as one statement each.
* `slabTermStep_of_tiltVar`: the step from terms of slabs holds where
  `2 κ_h - κ_f + v + (∑ C i) σ ≤ δ`, `v` a bound of the variance of `E_h - ⟨E_h⟩` along the tilt
  of Wilson's weight by `exp (t (E_h - ⟨E_h⟩))`, `t` between `0` and `1`.
* `simple_gap_along_lastCold_and_tendsto_of_slabTermStep_where_cold_at_a_depth`,
  `simple_gap_along_lastCold_and_tendsto_of_stapledSlabSandwich_where_cold_at_a_depth`: for
  every compact connected simple Lie group, cold boxes at unbounded couplings, the mass gap
  `(13 / 80) / (M a_UV)` along the last cold couplings and their divergence, from either form
  at the half side `K = 2 ^ J N · N` with the factor `516 deepBar (J N)` and the budget
  `1 / 45 - deepBar (J N + 1)`, asked only where the boxes of the sides `K` and `2K` at the
  colder coupling read at most `deepBar (J N)` and `deepBar (J N + 1)`.
-/

set_option autoImplicit false

open Filter MeasureTheory

namespace Aperanton.StepOfTheComparisonFromTermsOfSlabsWithTheFirstOrderPartPaid4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.PolymerSoftBlockAndCovariantWalsh4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.StapledStepAtColdTiltsAndSelfResettingGain4D
open Aperanton.BulkCancelledTiltCurvatureAndEndpointTwoStageWeld4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimplyConnectedHeatKernelBridge4D
open Aperanton.UnboundedCold Aperanton.SwapDefectEnlargement
open Aperanton.TraceRung Aperanton.WilsonTimeSymmetries4D
open Aperanton.CentreFluxSlab4D (boxHalf4D_two_mul_eq_cons4)
open Aperanton.GapAlongTheLastColdCouplingsFromTwoBoundsOfTheCoarseWeightsAtAColderCoupling4D
open Aperanton.StepOfTheComparisonFromSliceTermsWithTheFirstOrderPartPaid4D
open Aperanton.WalkAtADepthThatIsAFunctionOfTheSideAndTheSliceTermStep4D
open Aperanton.EffectiveActionInTheSlopeAtTiltZeroAndBudgetsWhereTheColderBoxIsDeepCold4D
open Aperanton.StepOfTheComparisonFromTermsOnTwoSlicesWithTheFirstOrderPartPaid4D
open Aperanton.SlopeAtTiltZeroOfTheStapledStepFromTermsOnTwoSlicesAndTheStepWithTheCurvature4D
open Aperanton.SlabTwoSliceReduction4D (slabClosed)
open Aperanton.ShiftOfTheMeanOfATermOfASlabBetweenTwoLongCirclesWithTheSlabCarriedOver4D
open Aperanton.SecondOrderPartOfTheCentredStepThroughTheVarianceAlongTheTilt4D
open Aperanton.StepFromExponentialMeansOnBothBoxesAndTheShiftOfTheMeanAlongTheTilt4D

noncomputable section

/-! ## Part 1. The first-order part, and the step on Wilson's weights -/

section Step

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **The first-order part for energies that are sums of terms of slabs.** At the side `2N` with
    the slice `slice4 N`: finitely many continuous gauge-invariant functions `F i` of the half
    box, each reading only the closed slab of the slices `q i, …, q i + n i + 1`,
    `n i + 1 ≤ N`, with `|F i| ≤ C i`. With `E_h = ∑ F i` on the half box and `E_f` the sum of
    the copies of each `F i` at the two slabs `p i`, `p' i` of the full box, where the box of
    the side `N` reads at most `r ≤ 1/40`:

    `|2 ⟨E_h⟩ - ⟨E_f⟩| ≤ 6 (∑ C i) (exp (43 r) - 1)`. -/
theorem abs_two_mul_mean_sub_mean_of_slab_terms {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 ≤ β) (N : ℕ) [NeZero N] [NeZero (2 * N)] [NeZero (2 * (2 * N))] {r : ℝ}
    (hr : swapDefect4D G (charPlaq G R) β N ≤ r) (hr40 : r ≤ 1 / 40)
    {ι : Type*} (S : Finset ι) (n : ι → ℕ) (hn : ∀ i ∈ S, n i + 1 ≤ N)
    (q : ι → ZMod (2 * N)) (p p' : ι → ZMod (2 * (2 * N)))
    (F : ι → (Link4D (cons4 (2 * N) (slice4 N)) → G) → ℝ) (hF : ∀ i ∈ S, Continuous (F i))
    (hloc : ∀ i ∈ S, ∀ U₁ U₂ : Link4D (cons4 (2 * N) (slice4 N)) → G,
      (∀ e : Link4D (cons4 (2 * N) (slice4 N)), slabClosed (q i) (n i + 1) e → U₁ e = U₂ e) →
        F i U₁ = F i U₂)
    (hgauge : ∀ i ∈ S, ∀ (γ : Site4D (cons4 (2 * N) (slice4 N)) → G)
      (U : Link4D (cons4 (2 * N) (slice4 N)) → G), F i (gaugeTransform4D γ U) = F i U)
    (C : ι → ℝ) (hC : ∀ i ∈ S, ∀ U, |F i U| ≤ C i) :
    |2 * ymExpect4D G (charPlaq G R) β (cons4 (2 * N) (slice4 N)) (fun V ↦ ∑ i ∈ S, F i V) -
        ymExpect4D G (charPlaq G R) β (cons4 (2 * (2 * N)) (slice4 N))
          (fun V ↦ ∑ i ∈ S,
            (F i (pullConfig (q i) (p i) V) + F i (pullConfig (q i) (p' i) V)))| ≤
      6 * ((∑ i ∈ S, C i) * (Real.exp (43 * r) - 1)) := by
  have hs : Continuous (charPlaq G R) := continuous_charPlaq G R
  have hcp : ∀ i ∈ S, Continuous (fun V : Link4D (cons4 (2 * (2 * N)) (slice4 N)) → G ↦
      F i (pullConfig (q i) (p i) V)) := fun i hi ↦
    (hF i hi).comp (continuous_pullConfig (q i) (p i))
  have hcp' : ∀ i ∈ S, Continuous (fun V : Link4D (cons4 (2 * (2 * N)) (slice4 N)) → G ↦
      F i (pullConfig (q i) (p' i) V)) := fun i hi ↦
    (hF i hi).comp (continuous_pullConfig (q i) (p' i))
  have hmh : ymExpect4D G (charPlaq G R) β (cons4 (2 * N) (slice4 N))
        (fun V ↦ ∑ i ∈ S, F i V) =
      ∑ i ∈ S, ymExpect4D G (charPlaq G R) β (cons4 (2 * N) (slice4 N)) (F i) :=
    Aperanton.Peristrophe.ymExpect4D_sum hs β S F hF
  have hmf : ymExpect4D G (charPlaq G R) β (cons4 (2 * (2 * N)) (slice4 N))
        (fun V ↦ ∑ i ∈ S,
          (F i (pullConfig (q i) (p i) V) + F i (pullConfig (q i) (p' i) V))) =
      ∑ i ∈ S, (ymExpect4D G (charPlaq G R) β (cons4 (2 * (2 * N)) (slice4 N))
          (fun V ↦ F i (pullConfig (q i) (p i) V)) +
        ymExpect4D G (charPlaq G R) β (cons4 (2 * (2 * N)) (slice4 N))
          (fun V ↦ F i (pullConfig (q i) (p' i) V))) := by
    rw [Aperanton.Peristrophe.ymExpect4D_sum hs β S
      (fun i (V : Link4D (cons4 (2 * (2 * N)) (slice4 N)) → G) ↦
        F i (pullConfig (q i) (p i) V) + F i (pullConfig (q i) (p' i) V))
      fun i hi ↦ (hcp i hi).add (hcp' i hi)]
    exact Finset.sum_congr rfl fun i hi ↦
      ymExpect4D_add G hs β (cons4 (2 * (2 * N)) (slice4 N)) (hcp i hi) (hcp' i hi)
  have hfam := box_slabTerm_family_mean_shift_of_le G R hβ N hr hr40 S n hn q p p' F hF hloc
    hgauge C hC
  have hsum : ∑ i ∈ S, (ymExpect4D G (charPlaq G R) β (cons4 (2 * (2 * N)) (slice4 N))
            (fun U ↦ F i (pullConfig (q i) (p i) U)) +
          ymExpect4D G (charPlaq G R) β (cons4 (2 * (2 * N)) (slice4 N))
            (fun U ↦ F i (pullConfig (q i) (p' i) U)) -
          2 * ymExpect4D G (charPlaq G R) β (cons4 (2 * N) (slice4 N)) (F i)) =
      ∑ i ∈ S, (ymExpect4D G (charPlaq G R) β (cons4 (2 * (2 * N)) (slice4 N))
          (fun V ↦ F i (pullConfig (q i) (p i) V)) +
        ymExpect4D G (charPlaq G R) β (cons4 (2 * (2 * N)) (slice4 N))
          (fun V ↦ F i (pullConfig (q i) (p' i) V))) -
      2 * ∑ i ∈ S, ymExpect4D G (charPlaq G R) β (cons4 (2 * N) (slice4 N)) (F i) := by
    rw [Finset.sum_sub_distrib, Finset.mul_sum]
  rw [hmh, hmf]
  have h := abs_le.mp hfam
  exact abs_le.mpr ⟨by linarith [h.1, h.2, hsum], by linarith [h.1, h.2, hsum]⟩

/-- **The step from terms of slabs, with the first-order part paid by the reading of the box
    of half the side.** At the even side `2N`, on the boxes `cons4 (2N) (slice4 N)` and
    `cons4 (4N) (slice4 N)`: let `P_h`, `P_f` have the totals of the two boxes of the side `4N`
    at `y'`, let `F i`, `i ∈ S`, be finitely many continuous gauge-invariant functions of the
    half box, each reading only a closed slab of `n i + 1 ≤ N` layers, with `|F i| ≤ C i`, and
    suppose

    `P_h ≤ exp (κ_h + ∑ F i) W`,
    `exp (κ_f + ∑ (F i at p i + F i at p' i)) W ≤ P_f`

    at every configuration, `W` Wilson's weight at `y`. Then, with `E_h = ∑ F i` and `r` a bound
    of the comparison of the side `N` at `y`, `r ≤ 1/40`,

    `A(y'; 4N) ≤ A(y; 2N) + 2 κ_h - κ_f + 2 log ⟨exp (E_h - ⟨E_h⟩)⟩ + 6 (∑ C i) (exp (43 r) - 1)`.
    No sign of the terms is asked. -/
theorem comparison_step_le_of_slab_terms {d : ℕ} (R : ContUnitaryRep G d) {y y' : ℝ}
    (hy : 0 ≤ y) (hy' : 0 ≤ y') (N : ℕ) [NeZero N] [NeZero (2 * N)] [NeZero (2 * (2 * N))]
    {r : ℝ} (hr : swapDefect4D G (charPlaq G R) y N ≤ r) (hr40 : r ≤ 1 / 40)
    {Ph : (Link4D (cons4 (2 * N) (slice4 N)) → G) → ℝ}
    {Pf : (Link4D (cons4 (2 * (2 * N)) (slice4 N)) → G) → ℝ}
    (hIh : ∫ V, Ph V ∂(linkHaar4D G (cons4 (2 * N) (slice4 N))) =
      wilsonPartition4D G (charPlaq G R) y' (boxHalf4D (2 * (2 * N))))
    (hIf : ∫ V, Pf V ∂(linkHaar4D G (cons4 (2 * (2 * N)) (slice4 N))) =
      wilsonPartition4D G (charPlaq G R) y' (boxFull4D (2 * (2 * N))))
    {ι : Type*} (S : Finset ι) (n : ι → ℕ) (hn : ∀ i ∈ S, n i + 1 ≤ N)
    (q : ι → ZMod (2 * N)) (p p' : ι → ZMod (2 * (2 * N)))
    (F : ι → (Link4D (cons4 (2 * N) (slice4 N)) → G) → ℝ) (hF : ∀ i ∈ S, Continuous (F i))
    (hloc : ∀ i ∈ S, ∀ U₁ U₂ : Link4D (cons4 (2 * N) (slice4 N)) → G,
      (∀ e : Link4D (cons4 (2 * N) (slice4 N)), slabClosed (q i) (n i + 1) e → U₁ e = U₂ e) →
        F i U₁ = F i U₂)
    (hgauge : ∀ i ∈ S, ∀ (γ : Site4D (cons4 (2 * N) (slice4 N)) → G)
      (U : Link4D (cons4 (2 * N) (slice4 N)) → G), F i (gaugeTransform4D γ U) = F i U)
    (C : ι → ℝ) (hC : ∀ i ∈ S, ∀ U, |F i U| ≤ C i) {κh κf : ℝ}
    (hup : ∀ V, Ph V ≤ Real.exp (κh + ∑ i ∈ S, F i V) *
      wilsonBoltzmann4D (charPlaq G R) y V)
    (hlo : ∀ V, Real.exp (κf + ∑ i ∈ S,
        (F i (pullConfig (q i) (p i) V) + F i (pullConfig (q i) (p' i) V))) *
      wilsonBoltzmann4D (charPlaq G R) y V ≤ Pf V) :
    swapDefect4D G (charPlaq G R) y' (2 * (2 * N)) ≤
      swapDefect4D G (charPlaq G R) y (2 * N) +
        (2 * κh - κf +
          2 * Real.log (ymExpect4D G (charPlaq G R) y (cons4 (2 * N) (slice4 N))
            (fun V ↦ Real.exp ((∑ i ∈ S, F i V) -
              ymExpect4D G (charPlaq G R) y (cons4 (2 * N) (slice4 N))
                (fun W ↦ ∑ i ∈ S, F i W)))) +
          6 * ((∑ i ∈ S, C i) * (Real.exp (43 * r) - 1))) := by
  have hEh : Continuous fun V : Link4D (cons4 (2 * N) (slice4 N)) → G ↦ ∑ i ∈ S, F i V :=
    continuous_finsetSum S hF
  have hEf : Continuous fun V : Link4D (cons4 (2 * (2 * N)) (slice4 N)) → G ↦
      ∑ i ∈ S, (F i (pullConfig (q i) (p i) V) + F i (pullConfig (q i) (p' i) V)) :=
    continuous_finsetSum S fun i hi ↦
      ((hF i hi).comp (continuous_pullConfig (q i) (p i))).add
        ((hF i hi).comp (continuous_pullConfig (q i) (p' i)))
  have h := comparison_step_le_of_energy_bounds G R hy hy' N hIh hIf hEh hEf hup hlo
  have hfirst := abs_le.mp (abs_two_mul_mean_sub_mean_of_slab_terms G R hy N hr hr40 S n hn q
    p p' F hF hloc hgauge C hC)
  linarith [h, hfirst.2]

/-! ## Part 2. The stapled step: any two energies, and energies that are sums of terms of
slabs -/

/-- **The slope at tilt zero of the stapled step from a sandwich of the two remainders by any
    two energies.** At the side `2N`, for the plaquette function of a representation, a
    sharpness `a` and couplings `β`, `b`: if `E_h`, `E_f` are continuous on the two coarse
    boxes, the remainder of the coarse half box is at most `κ_h + E_h` and the remainder of the
    coarse full box is at least `κ_f + E_f` at every configuration, then the slope at tilt zero
    is at most `2 κ_h - κ_f + (2 ⟨E_h⟩ - ⟨E_f⟩)`, the means under Wilson's weight at `b`. -/
theorem tiltSlope_zero_le_of_energy_sandwich {d : ℕ} (R : ContUnitaryRep G d) (a β b : ℝ)
    (N : ℕ) [NeZero N] [NeZero (2 * N)] [NeZero (2 * (2 * N))]
    {Eh : (Link4D (cons4 (2 * N) (slice4 N)) → G) → ℝ}
    {Ef : (Link4D (cons4 (2 * (2 * N)) (slice4 N)) → G) → ℝ}
    (hEh : Continuous Eh) (hEf : Continuous Ef) {κh κf : ℝ}
    (hup : ∀ V : Link4D (cons4 (2 * N) (slice4 N)) → G,
      polymerRem G (stapledBlockKer G (Nf := boxHalf4D (2 * (2 * N)))
          (Nc := cons4 (2 * N) (slice4 N)) (charPlaq G R) a) (charPlaq G R) β b V ≤
        κh + Eh V)
    (hlo : ∀ V : Link4D (cons4 (2 * (2 * N)) (slice4 N)) → G,
      κf + Ef V ≤
        polymerRem G (stapledBlockKer G (Nf := boxFull4D (2 * (2 * N)))
          (Nc := cons4 (2 * (2 * N)) (slice4 N)) (charPlaq G R) a) (charPlaq G R) β b V) :
    tiltSlope G (charPlaq G R) a β b (2 * N) 0 ≤
      2 * κh - κf + (2 * ymExpect4D G (charPlaq G R) b (cons4 (2 * N) (slice4 N)) Eh -
        ymExpect4D G (charPlaq G R) b (cons4 (2 * (2 * N)) (slice4 N)) Ef) := by
  have hs : Continuous (charPlaq G R) := continuous_charPlaq G R
  obtain ⟨h0, -, -⟩ := tiltSlope_zero_and_twoSided_bounds_of_tiltCurvature hs a β b (2 * N)
  have eh : ymExpect4D G (charPlaq G R) b (boxHalf4D (2 * N))
        (remHalf G (charPlaq G R) a β b (2 * N)) =
      ymExpect4D G (charPlaq G R) b (cons4 (2 * N) (slice4 N))
        (polymerRem G (stapledBlockKer G (Nf := boxHalf4D (2 * (2 * N)))
          (Nc := cons4 (2 * N) (slice4 N)) (charPlaq G R) a) (charPlaq G R) β b) :=
    ymExpect4D_polymerRem_stapled_congr_coarse G (boxHalf4D_two_mul_eq_cons4 N)
      (charPlaq G R) a β b
  have ef : ymExpect4D G (charPlaq G R) b (boxFull4D (2 * N))
        (remFull G (charPlaq G R) a β b (2 * N)) =
      ymExpect4D G (charPlaq G R) b (cons4 (2 * (2 * N)) (slice4 N))
        (polymerRem G (stapledBlockKer G (Nf := boxFull4D (2 * (2 * N)))
          (Nc := cons4 (2 * (2 * N)) (slice4 N)) (charPlaq G R) a) (charPlaq G R) β b) :=
    ymExpect4D_polymerRem_stapled_congr_coarse G (boxFull4D_two_mul_eq_cons4 N)
      (charPlaq G R) a β b
  rw [h0, eh, ef]
  have hmonoh : ymExpect4D G (charPlaq G R) b (cons4 (2 * N) (slice4 N))
        (polymerRem G (stapledBlockKer G (Nf := boxHalf4D (2 * (2 * N)))
          (Nc := cons4 (2 * N) (slice4 N)) (charPlaq G R) a) (charPlaq G R) β b) ≤
      ymExpect4D G (charPlaq G R) b (cons4 (2 * N) (slice4 N)) (fun V ↦ κh + Eh V) :=
    ymExpect4D_mono G hs b (cons4 (2 * N) (slice4 N))
      (continuous_polymerRem_stapled G (Nf := boxHalf4D (2 * (2 * N)))
        (Nc := cons4 (2 * N) (slice4 N)) hs a β b)
      (continuous_const.add hEh) hup
  have hmonof : ymExpect4D G (charPlaq G R) b (cons4 (2 * (2 * N)) (slice4 N))
        (fun V ↦ κf + Ef V) ≤
      ymExpect4D G (charPlaq G R) b (cons4 (2 * (2 * N)) (slice4 N))
        (polymerRem G (stapledBlockKer G (Nf := boxFull4D (2 * (2 * N)))
          (Nc := cons4 (2 * (2 * N)) (slice4 N)) (charPlaq G R) a) (charPlaq G R) β b) :=
    ymExpect4D_mono G hs b (cons4 (2 * (2 * N)) (slice4 N))
      (continuous_const.add hEf)
      (continuous_polymerRem_stapled G (Nf := boxFull4D (2 * (2 * N)))
        (Nc := cons4 (2 * (2 * N)) (slice4 N)) hs a β b) hlo
  have hconsth : ymExpect4D G (charPlaq G R) b (cons4 (2 * N) (slice4 N))
        (fun V ↦ κh + Eh V) =
      κh + ymExpect4D G (charPlaq G R) b (cons4 (2 * N) (slice4 N)) Eh := by
    rw [ymExpect4D_add G hs b (cons4 (2 * N) (slice4 N)) (continuous_const (y := κh)) hEh,
      ymExpect4D_const G hs b (cons4 (2 * N) (slice4 N)) κh]
  have hconstf : ymExpect4D G (charPlaq G R) b (cons4 (2 * (2 * N)) (slice4 N))
        (fun V ↦ κf + Ef V) =
      κf + ymExpect4D G (charPlaq G R) b (cons4 (2 * (2 * N)) (slice4 N)) Ef := by
    rw [ymExpect4D_add G hs b (cons4 (2 * (2 * N)) (slice4 N)) (continuous_const (y := κf))
      hEf, ymExpect4D_const G hs b (cons4 (2 * (2 * N)) (slice4 N)) κf]
  linarith [hmonoh, hmonof, hconsth, hconstf]

/-- **The step of the stapled kernel from a sandwich of the remainders by any two energies and
    the curvature of the tilt.** With the data of `tiltSlope_zero_le_of_energy_sandwich`,
    `β ≥ 0`, `b ≥ 0` and a bound `c_hi` of the curvature of the tilt on `[0, 1]`:

    `A(β; 4N) ≤ A(b; 2N) + 2 κ_h - κ_f + (2 ⟨E_h⟩ - ⟨E_f⟩) + c_hi / 2`. -/
theorem swapDefect4D_le_of_energy_sandwich_and_curvature {d : ℕ} (R : ContUnitaryRep G d)
    {b β : ℝ} (hb : 0 ≤ b) (hβ : 0 ≤ β) (a : ℝ) (N : ℕ) [NeZero N] [NeZero (2 * N)]
    [NeZero (2 * (2 * N))]
    {Eh : (Link4D (cons4 (2 * N) (slice4 N)) → G) → ℝ}
    {Ef : (Link4D (cons4 (2 * (2 * N)) (slice4 N)) → G) → ℝ}
    (hEh : Continuous Eh) (hEf : Continuous Ef) {κh κf c_hi : ℝ}
    (hup : ∀ V : Link4D (cons4 (2 * N) (slice4 N)) → G,
      polymerRem G (stapledBlockKer G (Nf := boxHalf4D (2 * (2 * N)))
          (Nc := cons4 (2 * N) (slice4 N)) (charPlaq G R) a) (charPlaq G R) β b V ≤
        κh + Eh V)
    (hlo : ∀ V : Link4D (cons4 (2 * (2 * N)) (slice4 N)) → G,
      κf + Ef V ≤
        polymerRem G (stapledBlockKer G (Nf := boxFull4D (2 * (2 * N)))
          (Nc := cons4 (2 * (2 * N)) (slice4 N)) (charPlaq G R) a) (charPlaq G R) β b V)
    (hcurv : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      tiltCurvature G (charPlaq G R) a β b (2 * N) τ ≤ c_hi) :
    swapDefect4D G (charPlaq G R) β (2 * (2 * N)) ≤
      swapDefect4D G (charPlaq G R) b (2 * N) +
        (2 * κh - κf + (2 * ymExpect4D G (charPlaq G R) b (cons4 (2 * N) (slice4 N)) Eh -
          ymExpect4D G (charPlaq G R) b (cons4 (2 * (2 * N)) (slice4 N)) Ef) +
          (1 / 2 : ℝ) * c_hi) := by
  obtain ⟨_, hup', _⟩ := tiltSlope_zero_and_twoSided_bounds_of_tiltCurvature
    (continuous_charPlaq G R) a β b (2 * N)
  have h2 := (hup' hcurv).2 hβ hb
  have h3 := tiltSlope_zero_le_of_energy_sandwich G R a β b N hEh hEf hup hlo
  linarith

/-- **The slope at tilt zero of the stapled step from a sandwich of the two remainders by
    terms of slabs.** At the side `2N`, a sharpness `a`, couplings `β` and `b ≥ 0`: let `F i`,
    `i ∈ S`, be finitely many continuous gauge-invariant functions of the coarse half box, each
    reading only a closed slab of `n i + 1 ≤ N` layers, with `|F i| ≤ C i`, and suppose that at
    every configuration the remainder of the coarse half box is at most `κ_h + ∑ F i` and the
    remainder of the coarse full box is at least `κ_f + ∑ (F i at p i + F i at p' i)`. Then,
    with `r ≤ 1/40` a bound of the comparison of the side `N` at `b`, the slope at tilt zero
    is at most `2 κ_h - κ_f + 6 (∑ C i) (exp (43 r) - 1)`. -/
theorem tiltSlope_zero_le_of_slab_sandwich {d : ℕ} (R : ContUnitaryRep G d) {b : ℝ}
    (hb : 0 ≤ b) (a β : ℝ) (N : ℕ) [NeZero N] [NeZero (2 * N)] [NeZero (2 * (2 * N))]
    {r : ℝ} (hr : swapDefect4D G (charPlaq G R) b N ≤ r) (hr40 : r ≤ 1 / 40)
    {ι : Type*} (S : Finset ι) (n : ι → ℕ) (hn : ∀ i ∈ S, n i + 1 ≤ N)
    (q : ι → ZMod (2 * N)) (p p' : ι → ZMod (2 * (2 * N)))
    (F : ι → (Link4D (cons4 (2 * N) (slice4 N)) → G) → ℝ) (hF : ∀ i ∈ S, Continuous (F i))
    (hloc : ∀ i ∈ S, ∀ U₁ U₂ : Link4D (cons4 (2 * N) (slice4 N)) → G,
      (∀ e : Link4D (cons4 (2 * N) (slice4 N)), slabClosed (q i) (n i + 1) e → U₁ e = U₂ e) →
        F i U₁ = F i U₂)
    (hgauge : ∀ i ∈ S, ∀ (γ : Site4D (cons4 (2 * N) (slice4 N)) → G)
      (U : Link4D (cons4 (2 * N) (slice4 N)) → G), F i (gaugeTransform4D γ U) = F i U)
    (C : ι → ℝ) (hC : ∀ i ∈ S, ∀ U, |F i U| ≤ C i) {κh κf : ℝ}
    (hup : ∀ V : Link4D (cons4 (2 * N) (slice4 N)) → G,
      polymerRem G (stapledBlockKer G (Nf := boxHalf4D (2 * (2 * N)))
          (Nc := cons4 (2 * N) (slice4 N)) (charPlaq G R) a) (charPlaq G R) β b V ≤
        κh + ∑ i ∈ S, F i V)
    (hlo : ∀ V : Link4D (cons4 (2 * (2 * N)) (slice4 N)) → G,
      κf + ∑ i ∈ S, (F i (pullConfig (q i) (p i) V) + F i (pullConfig (q i) (p' i) V)) ≤
        polymerRem G (stapledBlockKer G (Nf := boxFull4D (2 * (2 * N)))
          (Nc := cons4 (2 * (2 * N)) (slice4 N)) (charPlaq G R) a) (charPlaq G R) β b V) :
    tiltSlope G (charPlaq G R) a β b (2 * N) 0 ≤
      2 * κh - κf + 6 * ((∑ i ∈ S, C i) * (Real.exp (43 * r) - 1)) := by
  have hEh : Continuous fun V : Link4D (cons4 (2 * N) (slice4 N)) → G ↦ ∑ i ∈ S, F i V :=
    continuous_finsetSum S hF
  have hEf : Continuous fun V : Link4D (cons4 (2 * (2 * N)) (slice4 N)) → G ↦
      ∑ i ∈ S, (F i (pullConfig (q i) (p i) V) + F i (pullConfig (q i) (p' i) V)) :=
    continuous_finsetSum S fun i hi ↦
      ((hF i hi).comp (continuous_pullConfig (q i) (p i))).add
        ((hF i hi).comp (continuous_pullConfig (q i) (p' i)))
  have h := tiltSlope_zero_le_of_energy_sandwich G R a β b N hEh hEf hup hlo
  have hfirst := abs_le.mp (abs_two_mul_mean_sub_mean_of_slab_terms G R hb N hr hr40 S n hn q
    p p' F hF hloc hgauge C hC)
  linarith [h, hfirst.2]

/-- **The step of the stapled kernel from a sandwich of the remainders by terms of slabs and
    the curvature of the tilt.** With the data of `tiltSlope_zero_le_of_slab_sandwich`,
    `β ≥ 0` and a bound `c_hi` of the curvature of the tilt on `[0, 1]`:

    `A(β; 4N) ≤ A(b; 2N) + 2 κ_h - κ_f + 6 (∑ C i) (exp (43 r) - 1) + c_hi / 2`. -/
theorem swapDefect4D_le_of_slab_sandwich_and_curvature {d : ℕ} (R : ContUnitaryRep G d)
    {b β : ℝ} (hb : 0 ≤ b) (hβ : 0 ≤ β) (a : ℝ) (N : ℕ) [NeZero N] [NeZero (2 * N)]
    [NeZero (2 * (2 * N))] {r : ℝ} (hr : swapDefect4D G (charPlaq G R) b N ≤ r)
    (hr40 : r ≤ 1 / 40) {ι : Type*} (S : Finset ι) (n : ι → ℕ) (hn : ∀ i ∈ S, n i + 1 ≤ N)
    (q : ι → ZMod (2 * N)) (p p' : ι → ZMod (2 * (2 * N)))
    (F : ι → (Link4D (cons4 (2 * N) (slice4 N)) → G) → ℝ) (hF : ∀ i ∈ S, Continuous (F i))
    (hloc : ∀ i ∈ S, ∀ U₁ U₂ : Link4D (cons4 (2 * N) (slice4 N)) → G,
      (∀ e : Link4D (cons4 (2 * N) (slice4 N)), slabClosed (q i) (n i + 1) e → U₁ e = U₂ e) →
        F i U₁ = F i U₂)
    (hgauge : ∀ i ∈ S, ∀ (γ : Site4D (cons4 (2 * N) (slice4 N)) → G)
      (U : Link4D (cons4 (2 * N) (slice4 N)) → G), F i (gaugeTransform4D γ U) = F i U)
    (C : ι → ℝ) (hC : ∀ i ∈ S, ∀ U, |F i U| ≤ C i) {κh κf c_hi : ℝ}
    (hup : ∀ V : Link4D (cons4 (2 * N) (slice4 N)) → G,
      polymerRem G (stapledBlockKer G (Nf := boxHalf4D (2 * (2 * N)))
          (Nc := cons4 (2 * N) (slice4 N)) (charPlaq G R) a) (charPlaq G R) β b V ≤
        κh + ∑ i ∈ S, F i V)
    (hlo : ∀ V : Link4D (cons4 (2 * (2 * N)) (slice4 N)) → G,
      κf + ∑ i ∈ S, (F i (pullConfig (q i) (p i) V) + F i (pullConfig (q i) (p' i) V)) ≤
        polymerRem G (stapledBlockKer G (Nf := boxFull4D (2 * (2 * N)))
          (Nc := cons4 (2 * (2 * N)) (slice4 N)) (charPlaq G R) a) (charPlaq G R) β b V)
    (hcurv : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      tiltCurvature G (charPlaq G R) a β b (2 * N) τ ≤ c_hi) :
    swapDefect4D G (charPlaq G R) β (2 * (2 * N)) ≤
      swapDefect4D G (charPlaq G R) b (2 * N) +
        (2 * κh - κf + 6 * ((∑ i ∈ S, C i) * (Real.exp (43 * r) - 1)) + (1 / 2 : ℝ) * c_hi) := by
  obtain ⟨_, hup', _⟩ := tiltSlope_zero_and_twoSided_bounds_of_tiltCurvature
    (continuous_charPlaq G R) a β b (2 * N)
  have h2 := (hup' hcurv).2 hβ hb
  have h3 := tiltSlope_zero_le_of_slab_sandwich G R hb a β N hr hr40 S n hn q p p' F hF hloc
    hgauge C hC hup hlo
  linarith

end Step

/-! ## Part 3. The two forms as one statement each, and the gap along the last cold
couplings -/

section Simple

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **The step from terms of slabs, as one statement.** At the half side `K`, on the boxes
    `cons4 (2K) (slice4 K)` and `cons4 (4K) (slice4 K)`: there are functions `P_h`, `P_f` with
    the totals of the two boxes of the side `4K` at `y'`, finitely many continuous
    gauge-invariant functions `F i` of the half box, each reading only the closed slab of the
    slices `q i, …, q i + n i + 1`, `n i + 1 ≤ K`, with `|F i| ≤ C i`, and constants `κ_h`,
    `κ_f` with

    `P_h ≤ exp (κ_h + ∑ F i) W`,
    `exp (κ_f + ∑ (F i at p i + F i at p' i)) W ≤ P_f`

    at every configuration, `W` Wilson's weight at `y`, and

    `2 κ_h - κ_f + 2 log ⟨exp (E_h - ⟨E_h⟩)⟩ + (∑ C i) σ ≤ δ`,

    `E_h = ∑ F i`, the means under Wilson's measure of the half box at `y`. -/
def SlabTermStep {d : ℕ} (R : ContUnitaryRep G d) (y y' σ δ : ℝ) (K : ℕ) [NeZero K]
    [NeZero (2 * K)] [NeZero (2 * (2 * K))] : Prop :=
  ∃ (Ph : (Link4D (cons4 (2 * K) (slice4 K)) → G) → ℝ)
    (Pf : (Link4D (cons4 (2 * (2 * K)) (slice4 K)) → G) → ℝ)
    (ι : Type) (S : Finset ι) (n : ι → ℕ) (q : ι → ZMod (2 * K))
    (p p' : ι → ZMod (2 * (2 * K)))
    (F : ι → (Link4D (cons4 (2 * K) (slice4 K)) → G) → ℝ) (C : ι → ℝ) (κh κf : ℝ),
    (∫ V, Ph V ∂(linkHaar4D G (cons4 (2 * K) (slice4 K))) =
      wilsonPartition4D G (charPlaq G R) y' (boxHalf4D (2 * (2 * K)))) ∧
    (∫ V, Pf V ∂(linkHaar4D G (cons4 (2 * (2 * K)) (slice4 K))) =
      wilsonPartition4D G (charPlaq G R) y' (boxFull4D (2 * (2 * K)))) ∧
    (∀ i ∈ S, n i + 1 ≤ K) ∧
    (∀ i ∈ S, Continuous (F i)) ∧
    (∀ i ∈ S, ∀ U₁ U₂ : Link4D (cons4 (2 * K) (slice4 K)) → G,
      (∀ e : Link4D (cons4 (2 * K) (slice4 K)), slabClosed (q i) (n i + 1) e → U₁ e = U₂ e) →
        F i U₁ = F i U₂) ∧
    (∀ i ∈ S, ∀ (γ : Site4D (cons4 (2 * K) (slice4 K)) → G)
      (U : Link4D (cons4 (2 * K) (slice4 K)) → G), F i (gaugeTransform4D γ U) = F i U) ∧
    (∀ i ∈ S, ∀ U, |F i U| ≤ C i) ∧
    (∀ V, Ph V ≤ Real.exp (κh + ∑ i ∈ S, F i V) * wilsonBoltzmann4D (charPlaq G R) y V) ∧
    (∀ V, Real.exp (κf + ∑ i ∈ S,
        (F i (pullConfig (q i) (p i) V) + F i (pullConfig (q i) (p' i) V))) *
      wilsonBoltzmann4D (charPlaq G R) y V ≤ Pf V) ∧
    2 * κh - κf +
        2 * Real.log (ymExpect4D G (charPlaq G R) y (cons4 (2 * K) (slice4 K))
          (fun V ↦ Real.exp ((∑ i ∈ S, F i V) -
            ymExpect4D G (charPlaq G R) y (cons4 (2 * K) (slice4 K))
              (fun W ↦ ∑ i ∈ S, F i W)))) +
        (∑ i ∈ S, C i) * σ ≤ δ

/-- **The step from terms of slabs gives the comparison of the doubled side.** Where the box of
    the side `K` at `y` reads at most `r ≤ 1/40` and `6 (exp (43 r) - 1) ≤ σ`, the step with the
    factor `σ` and the budget `δ` gives `A(y'; 4K) ≤ A(y; 2K) + δ`. -/
theorem swapDefect4D_le_of_slabTermStep {d : ℕ} (R : ContUnitaryRep G d)
    {y y' σ δ r : ℝ} (hy : 0 ≤ y) (hy' : 0 ≤ y') (K : ℕ) [NeZero K] [NeZero (2 * K)]
    [NeZero (2 * (2 * K))] (hr : swapDefect4D G (charPlaq G R) y K ≤ r) (hr40 : r ≤ 1 / 40)
    (hσ : 6 * (Real.exp (43 * r) - 1) ≤ σ) (h : SlabTermStep R y y' σ δ K) :
    swapDefect4D G (charPlaq G R) y' (2 * (2 * K)) ≤
      swapDefect4D G (charPlaq G R) y (2 * K) + δ := by
  obtain ⟨Ph, Pf, ι, S, n, q, p, p', F, C, κh, κf, hIh, hIf, hn, hF, hloc, hgauge, hC, hup,
    hlo, hbud⟩ := h
  have hw := comparison_step_le_of_slab_terms G R hy hy' K hr hr40 hIh hIf S n hn q p p' F hF
    hloc hgauge C hC hup hlo
  have hc0 : 0 ≤ ∑ i ∈ S, C i := Finset.sum_nonneg fun i hi ↦
    (abs_nonneg _).trans (hC i hi (fun _ ↦ 1))
  have hfirst := mul_le_mul_of_nonneg_left hσ hc0
  linarith

/-- **The step from terms of slabs holds with the variance along the tilt in the place of the
    exponential mean.** With the functions, the terms and the two bounds of `SlabTermStep`,
    `E_h = ∑ F i` and a bound `v` of the variance of `E_h - ⟨E_h⟩` under Wilson's weight at `y`
    tilted by `exp (t (E_h - ⟨E_h⟩))`, `t` between `0` and `1`: if
    `2 κ_h - κ_f + v + (∑ C i) σ ≤ δ`, the step holds with the factor `σ` and the budget `δ`. -/
theorem slabTermStep_of_tiltVar {d : ℕ} (R : ContUnitaryRep G d) {y y' σ δ : ℝ} (K : ℕ)
    [NeZero K] [NeZero (2 * K)] [NeZero (2 * (2 * K))]
    {Ph : (Link4D (cons4 (2 * K) (slice4 K)) → G) → ℝ}
    {Pf : (Link4D (cons4 (2 * (2 * K)) (slice4 K)) → G) → ℝ}
    (hIh : ∫ V, Ph V ∂(linkHaar4D G (cons4 (2 * K) (slice4 K))) =
      wilsonPartition4D G (charPlaq G R) y' (boxHalf4D (2 * (2 * K))))
    (hIf : ∫ V, Pf V ∂(linkHaar4D G (cons4 (2 * (2 * K)) (slice4 K))) =
      wilsonPartition4D G (charPlaq G R) y' (boxFull4D (2 * (2 * K))))
    {ι : Type} (S : Finset ι) (n : ι → ℕ) (hn : ∀ i ∈ S, n i + 1 ≤ K)
    (q : ι → ZMod (2 * K)) (p p' : ι → ZMod (2 * (2 * K)))
    (F : ι → (Link4D (cons4 (2 * K) (slice4 K)) → G) → ℝ) (hF : ∀ i ∈ S, Continuous (F i))
    (hloc : ∀ i ∈ S, ∀ U₁ U₂ : Link4D (cons4 (2 * K) (slice4 K)) → G,
      (∀ e : Link4D (cons4 (2 * K) (slice4 K)), slabClosed (q i) (n i + 1) e → U₁ e = U₂ e) →
        F i U₁ = F i U₂)
    (hgauge : ∀ i ∈ S, ∀ (γ : Site4D (cons4 (2 * K) (slice4 K)) → G)
      (U : Link4D (cons4 (2 * K) (slice4 K)) → G), F i (gaugeTransform4D γ U) = F i U)
    (C : ι → ℝ) (hC : ∀ i ∈ S, ∀ U, |F i U| ≤ C i) {κh κf v : ℝ}
    (hup : ∀ V, Ph V ≤ Real.exp (κh + ∑ i ∈ S, F i V) *
      wilsonBoltzmann4D (charPlaq G R) y V)
    (hlo : ∀ V, Real.exp (κf + ∑ i ∈ S,
        (F i (pullConfig (q i) (p i) V) + F i (pullConfig (q i) (p' i) V))) *
      wilsonBoltzmann4D (charPlaq G R) y V ≤ Pf V)
    (hv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      tiltVar G (wilsonBoltzmann4D (charPlaq G R) y)
        (fun V : Link4D (cons4 (2 * K) (slice4 K)) → G ↦
          (∑ i ∈ S, F i V) -
            ymExpect4D G (charPlaq G R) y (cons4 (2 * K) (slice4 K))
              (fun W ↦ ∑ i ∈ S, F i W)) t ≤ v)
    (hbud : 2 * κh - κf + v + (∑ i ∈ S, C i) * σ ≤ δ) :
    SlabTermStep R y y' σ δ K := by
  have hs : Continuous (charPlaq G R) := continuous_charPlaq G R
  have hEh : Continuous fun V : Link4D (cons4 (2 * K) (slice4 K)) → G ↦ ∑ i ∈ S, F i V :=
    continuous_finsetSum S hF
  have hlog : 2 * Real.log (ymExpect4D G (charPlaq G R) y (cons4 (2 * K) (slice4 K))
      (fun V ↦ Real.exp ((∑ i ∈ S, F i V) -
        ymExpect4D G (charPlaq G R) y (cons4 (2 * K) (slice4 K))
          (fun W ↦ ∑ i ∈ S, F i W)))) ≤ v :=
    two_log_ymExpect_exp_centred_le_of_tiltVar G hs y hEh hv
  exact ⟨Ph, Pf, ι, S, n, q, p, p', F, C, κh, κf, hIh, hIf, hn, hF, hloc, hgauge, hC, hup, hlo,
    by linarith⟩

/-- **The sandwich of the remainders of the stapled step by terms of slabs, as one
    statement.** At the half side `K`, the sharpness `a`, the hotter coupling `β` and the colder
    coupling `b`: there are finitely many continuous gauge-invariant functions `F i` of the
    coarse half box, each reading only the closed slab of the slices `q i, …, q i + n i + 1`,
    `n i + 1 ≤ K`, with `|F i| ≤ C i`, constants `κ_h`, `κ_f` and a number `c_hi` with

    `R_h ≤ κ_h + ∑ F i`,   `κ_f + ∑ (F i at p i + F i at p' i) ≤ R_f`

    at every configuration, `R_h`, `R_f` the remainders of the stapled step on the two coarse
    boxes, the curvature of the tilt at most `c_hi` on `[0, 1]`, and

    `2 κ_h - κ_f + (∑ C i) σ + c_hi / 2 ≤ δ`. -/
def StapledSlabSandwich {d : ℕ} (R : ContUnitaryRep G d) (a β b σ δ : ℝ) (K : ℕ)
    [NeZero K] [NeZero (2 * K)] [NeZero (2 * (2 * K))] : Prop :=
  ∃ (ι : Type) (S : Finset ι) (n : ι → ℕ) (q : ι → ZMod (2 * K))
    (p p' : ι → ZMod (2 * (2 * K)))
    (F : ι → (Link4D (cons4 (2 * K) (slice4 K)) → G) → ℝ) (C : ι → ℝ) (κh κf c_hi : ℝ),
    (∀ i ∈ S, n i + 1 ≤ K) ∧
    (∀ i ∈ S, Continuous (F i)) ∧
    (∀ i ∈ S, ∀ U₁ U₂ : Link4D (cons4 (2 * K) (slice4 K)) → G,
      (∀ e : Link4D (cons4 (2 * K) (slice4 K)), slabClosed (q i) (n i + 1) e → U₁ e = U₂ e) →
        F i U₁ = F i U₂) ∧
    (∀ i ∈ S, ∀ (γ : Site4D (cons4 (2 * K) (slice4 K)) → G)
      (U : Link4D (cons4 (2 * K) (slice4 K)) → G), F i (gaugeTransform4D γ U) = F i U) ∧
    (∀ i ∈ S, ∀ U, |F i U| ≤ C i) ∧
    (∀ V : Link4D (cons4 (2 * K) (slice4 K)) → G,
      polymerRem G (stapledBlockKer G (Nf := boxHalf4D (2 * (2 * K)))
          (Nc := cons4 (2 * K) (slice4 K)) (charPlaq G R) a) (charPlaq G R) β b V ≤
        κh + ∑ i ∈ S, F i V) ∧
    (∀ V : Link4D (cons4 (2 * (2 * K)) (slice4 K)) → G,
      κf + ∑ i ∈ S, (F i (pullConfig (q i) (p i) V) + F i (pullConfig (q i) (p' i) V)) ≤
        polymerRem G (stapledBlockKer G (Nf := boxFull4D (2 * (2 * K)))
          (Nc := cons4 (2 * (2 * K)) (slice4 K)) (charPlaq G R) a) (charPlaq G R) β b V) ∧
    (∀ τ ∈ Set.Icc (0 : ℝ) 1, tiltCurvature G (charPlaq G R) a β b (2 * K) τ ≤ c_hi) ∧
    2 * κh - κf + (∑ i ∈ S, C i) * σ + (1 / 2 : ℝ) * c_hi ≤ δ

/-- **The sandwich by terms of slabs gives the comparison of the doubled side.** Where the box
    of the side `K` at the colder coupling `b` reads at most `r ≤ 1/40` and
    `6 (exp (43 r) - 1) ≤ σ`, the sandwich with the factor `σ` and the budget `δ` gives
    `A(β; 4K) ≤ A(b; 2K) + δ`. -/
theorem swapDefect4D_le_of_stapledSlabSandwich {d : ℕ} (R : ContUnitaryRep G d)
    {a β b σ δ r : ℝ} (hb : 0 ≤ b) (hβ : 0 ≤ β) (K : ℕ) [NeZero K] [NeZero (2 * K)]
    [NeZero (2 * (2 * K))] (hr : swapDefect4D G (charPlaq G R) b K ≤ r) (hr40 : r ≤ 1 / 40)
    (hσ : 6 * (Real.exp (43 * r) - 1) ≤ σ) (h : StapledSlabSandwich R a β b σ δ K) :
    swapDefect4D G (charPlaq G R) β (2 * (2 * K)) ≤
      swapDefect4D G (charPlaq G R) b (2 * K) + δ := by
  obtain ⟨ι, S, n, q, p, p', F, C, κh, κf, c_hi, hn, hF, hloc, hgauge, hC, hup, hlo, hcurv,
    hbud⟩ := h
  have hw := swapDefect4D_le_of_slab_sandwich_and_curvature G R hb hβ a K hr hr40 S n hn q p
    p' F hF hloc hgauge C hC hup hlo hcurv
  have hc0 : 0 ≤ ∑ i ∈ S, C i := Finset.sum_nonneg fun i hi ↦
    (abs_nonneg _).trans (hC i hi (fun _ ↦ 1))
  have hfirst := mul_le_mul_of_nonneg_left hσ hc0
  linarith

/-- **The gap along the last cold couplings, their divergence and cold boxes at unbounded
    couplings from the step from terms of slabs, asked where the colder boxes are deep cold.**
    Let `(G, L)` be a compact connected simple Lie group, `M > 0` a base side, `a_UV > 0` a
    spacing, `Δ > 0` a shift and `J` any function of the side. Suppose that for every coupling
    `β_f ≥ dobrushinColdCeiling d` and every side `N ≥ 32 · 13728` there is a colder coupling
    `β_c` of `[0, β_f - Δ]` such that, where the boxes of the sides `K = 2 ^ J N · N` and `2K` at
    `β_c` read at most `deepBar (J N)` and `deepBar (J N + 1)`, the step from terms of slabs
    holds at the half side `K` with the factor `516 deepBar (J N)` and the budget
    `1 / 45 - deepBar (J N + 1)`, that is

    `2 κ_h - κ_f + 2 log ⟨exp (E_h - ⟨E_h⟩)⟩ + 516 (∑ C i) deepBar (J N) + deepBar (J N + 1)`

    is at most `1 / 45`. Then cold boxes exist at unbounded couplings, the datum of the
    time-slice fields along the last cold couplings of the base has the mass gap
    `(13 / 80) / (M a_UV)`, and the last cold couplings tend to infinity. -/
theorem simple_gap_along_lastCold_and_tendsto_of_slabTermStep_where_cold_at_a_depth
    (L : IsCompactConnectedSimpleLieGroup G) (M : ℕ) [NeZero M]
    {a_UV : ℝ} (ha : 0 < a_UV) {Δ : ℝ} (hΔ : 0 < Δ) (J : ℕ → ℕ)
    (hstep : ∀ (β_f : ℝ) (N : ℕ) [NeZero (2 ^ J N * N)] [NeZero (2 * (2 ^ J N * N))]
        [NeZero (2 * (2 * (2 ^ J N * N)))],
      32 * 13728 ≤ N → dobrushinColdCeiling L.repDim ≤ β_f →
      ∃ β_c : ℝ, 0 ≤ β_c ∧ β_c ≤ β_f - Δ ∧
        (swapDefect4D G L.carrier.wilsonPlaq β_c (2 ^ J N * N) ≤ deepBar (J N) →
          swapDefect4D G L.carrier.wilsonPlaq β_c (2 * (2 ^ J N * N)) ≤ deepBar (J N + 1) →
          SlabTermStep L.carrier.rep β_c β_f (516 * deepBar (J N))
            (1 / 45 - deepBar (J N + 1)) (2 ^ J N * N))) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) ∧
      Aperanton.W4Bridge.OSHasMassGap
        (Aperanton.SliceFieldState4D.sliceScheme (carrierRangeGaugeCarrier L)
          (lastColdScheduleOf G L M) M ha).datum.toOSData
        ((13 / 80 : ℝ) / ((M : ℝ) * a_UV)) ∧
      Tendsto (lastColdScheduleOf G L M) atTop atTop := by
  have hunb : UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) := by
    refine simple_unboundedCold_of_two_deep_step_below L J hΔ ?_
    intro β_f N hN hβ
    have hK : 0 < 2 ^ J N * N := Nat.mul_pos (pow_pos (by decide : 0 < 2) _) (by omega)
    have i1 : NeZero (2 ^ J N * N) := ⟨hK.ne'⟩
    have i2 : NeZero (2 * (2 ^ J N * N)) := ⟨Nat.mul_ne_zero two_ne_zero hK.ne'⟩
    have i4 : NeZero (2 * (2 * (2 ^ J N * N))) :=
      ⟨Nat.mul_ne_zero two_ne_zero (Nat.mul_ne_zero two_ne_zero hK.ne')⟩
    obtain ⟨β_c, h1, h2, hS⟩ := hstep β_f N hN hβ
    refine ⟨β_c, h1, h2, fun hcoldK hcold ↦ ?_⟩
    have hT := hS hcoldK hcold
    have hplaq : L.carrier.wilsonPlaq = charPlaq G L.carrier.rep := rfl
    rw [hplaq] at hcoldK hcold ⊢
    have hy' : 0 ≤ β_f := by
      have h0 := (simple_dobrushin_cold_window G L).1
      linarith
    have hbar := deepBar_le (J N)
    have hpos := deepBar_pos (J N)
    have hx := exp_fortythree_mul_sub_one_le hpos.le (by linarith)
    have hσ : 6 * (Real.exp (43 * deepBar (J N)) - 1) ≤ 516 * deepBar (J N) := by linarith
    have hw := swapDefect4D_le_of_slabTermStep L.carrier.rep h1 hy' (2 ^ J N * N) hcoldK
      (by linarith) hσ hT
    linarith
  exact ⟨hunb, general_slice_gap_along_lastCold L M ha,
    (unboundedCold_iff_tendsto_lastColdScheduleOf G L (NeZero.pos M)).mp hunb⟩

/-- **The gap along the last cold couplings, their divergence and cold boxes at unbounded
    couplings from the sandwich of the remainders of the stapled step by terms of slabs and
    the curvature of the tilt, asked where the colder boxes are deep cold.** With `(G, L)`, `M`,
    `a_UV`, `Δ`, `J` as before: suppose that for every coupling `β_f ≥ dobrushinColdCeiling d`
    and every side `N ≥ 32 · 13728` there is a colder coupling `β_c` of `[0, β_f - Δ]` such that,
    where the boxes of the sides `K = 2 ^ J N · N` and `2K` at `β_c` read at most `deepBar (J N)`
    and `deepBar (J N + 1)`, some sharpness has the sandwich by terms of slabs at the half side
    `K` with the factor `516 deepBar (J N)` and the budget `1 / 45 - deepBar (J N + 1)`, that is

    `2 κ_h - κ_f + 516 (∑ C i) deepBar (J N) + c_hi / 2 + deepBar (J N + 1) ≤ 1 / 45`.

    Then cold boxes exist at unbounded couplings, the datum of the time-slice fields along the
    last cold couplings of the base has the mass gap `(13 / 80) / (M a_UV)`, and the last cold
    couplings tend to infinity. -/
theorem simple_gap_along_lastCold_and_tendsto_of_stapledSlabSandwich_where_cold_at_a_depth
    (L : IsCompactConnectedSimpleLieGroup G) (M : ℕ) [NeZero M]
    {a_UV : ℝ} (ha : 0 < a_UV) {Δ : ℝ} (hΔ : 0 < Δ) (J : ℕ → ℕ)
    (hstep : ∀ (β_f : ℝ) (N : ℕ) [NeZero (2 ^ J N * N)] [NeZero (2 * (2 ^ J N * N))]
        [NeZero (2 * (2 * (2 ^ J N * N)))],
      32 * 13728 ≤ N → dobrushinColdCeiling L.repDim ≤ β_f →
      ∃ β_c : ℝ, 0 ≤ β_c ∧ β_c ≤ β_f - Δ ∧
        (swapDefect4D G L.carrier.wilsonPlaq β_c (2 ^ J N * N) ≤ deepBar (J N) →
          swapDefect4D G L.carrier.wilsonPlaq β_c (2 * (2 ^ J N * N)) ≤ deepBar (J N + 1) →
          ∃ a : ℝ, StapledSlabSandwich L.carrier.rep a β_f β_c (516 * deepBar (J N))
            (1 / 45 - deepBar (J N + 1)) (2 ^ J N * N))) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) ∧
      Aperanton.W4Bridge.OSHasMassGap
        (Aperanton.SliceFieldState4D.sliceScheme (carrierRangeGaugeCarrier L)
          (lastColdScheduleOf G L M) M ha).datum.toOSData
        ((13 / 80 : ℝ) / ((M : ℝ) * a_UV)) ∧
      Tendsto (lastColdScheduleOf G L M) atTop atTop := by
  have hunb : UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) := by
    refine simple_unboundedCold_of_two_deep_step_below L J hΔ ?_
    intro β_f N hN hβ
    have hK : 0 < 2 ^ J N * N := Nat.mul_pos (pow_pos (by decide : 0 < 2) _) (by omega)
    have i1 : NeZero (2 ^ J N * N) := ⟨hK.ne'⟩
    have i2 : NeZero (2 * (2 ^ J N * N)) := ⟨Nat.mul_ne_zero two_ne_zero hK.ne'⟩
    have i4 : NeZero (2 * (2 * (2 ^ J N * N))) :=
      ⟨Nat.mul_ne_zero two_ne_zero (Nat.mul_ne_zero two_ne_zero hK.ne')⟩
    obtain ⟨β_c, h1, h2, hS⟩ := hstep β_f N hN hβ
    refine ⟨β_c, h1, h2, fun hcoldK hcold ↦ ?_⟩
    obtain ⟨a, hT⟩ := hS hcoldK hcold
    have hplaq : L.carrier.wilsonPlaq = charPlaq G L.carrier.rep := rfl
    rw [hplaq] at hcoldK hcold ⊢
    have hy' : 0 ≤ β_f := by
      have h0 := (simple_dobrushin_cold_window G L).1
      linarith
    have hbar := deepBar_le (J N)
    have hpos := deepBar_pos (J N)
    have hx := exp_fortythree_mul_sub_one_le hpos.le (by linarith)
    have hσ : 6 * (Real.exp (43 * deepBar (J N)) - 1) ≤ 516 * deepBar (J N) := by linarith
    have hw := swapDefect4D_le_of_stapledSlabSandwich L.carrier.rep h1 hy' (2 ^ J N * N)
      hcoldK (by linarith) hσ hT
    linarith
  exact ⟨hunb, general_slice_gap_along_lastCold L M ha,
    (unboundedCold_iff_tendsto_lastColdScheduleOf G L (NeZero.pos M)).mp hunb⟩

end Simple

end

end Aperanton.StepOfTheComparisonFromTermsOfSlabsWithTheFirstOrderPartPaid4D
