/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.LinearShiftOfTheMeanOfASliceFunctionBetweenTheHalfAndTheFullBox4D
import Aperanton.IdentityOfTheStepOfTheComparisonAndItsOneSidedFormsAtTheSideN4D
import Aperanton.GapAlongTheLastColdCouplingsFromTwoBoundsOfTheCoarseWeightsAtAColderCoupling4D
import Aperanton.CentreFluxSlab4D
import Aperanton.FineFibreGaussianShift4D
import Aperanton.LatticeSchwingerO4

/-!
# The step of the comparison from slice terms, with the first-order part paid

Namespace `Aperanton.StepOfTheComparisonFromSliceTermsWithTheFirstOrderPartPaid4D`.

At an even side `2N`, with the slice `slice4 N`: `cons4 (2N) (slice4 N)` is the half box and
`cons4 (4N) (slice4 N)` the full box of the side `2N`. Let `P_h`, `P_f` be functions of the
configurations of these two boxes whose totals are the totals of the two boxes of the side `4N`
at `y'` (the coarse weights of a block step from the side `4N`), and `W` Wilson's weight of
`charPlaq G R` at `y`.

* `boxFull4D_two_mul_eq_cons4`: `boxFull4D (2N) = cons4 (2 (2N)) (slice4 N)`.
* `comparison_step_le_of_energy_bounds`: THE STEP WITH THE LOSS SPLIT IN TWO PARTS. If
  `P_h ≤ exp (κ_h + E_h) W` and `exp (κ_f + E_f) W ≤ P_f` at every configuration, with continuous
  energies `E_h`, `E_f`, then the comparison of the side `4N` at `y'` is at most the comparison of
  the side `2N` at `y` plus

  `2 κ_h - κ_f + 2 log ⟨exp (E_h - ⟨E_h⟩)⟩ + (2 ⟨E_h⟩ - ⟨E_f⟩)`,

  the means of `E_h` under Wilson's measure of the half box and the mean of `E_f` under that of
  the full box, both at `y`: a second-order part, the logarithm of the centred exponential mean
  on the half box, and a first-order part, a difference of means between the two boxes.
* `comparison_step_le_of_slice_terms`: THE FIRST-ORDER PART PAID BY THE COMPARISON OF THE COLDER
  BOXES. If the two energies are sums of the same finitely many slice terms, `E_h` with one
  slice `q i` of the half box for each term and `E_f` with two slices `p i`, `p' i` of the full
  box, the terms continuous, gauge-invariant and `0 ≤ o i ≤ c i`, then the first-order part is
  at most `2 (∑ c i) (exp A - 1)`, `A = swapDefect4D G (charPlaq G R) y (2N)`
  (`swapDefect_slice_family_shift_abs_le`), and

  `A(y'; 4N) ≤ A(y; 2N) + 2 κ_h - κ_f + 2 log ⟨exp (E_h - ⟨E_h⟩)⟩ + 2 (∑ c i) (exp A(y; 2N) - 1)`.
* `simple_unboundedCold_of_doubled_step_below`: THE WALK AT THE RATIO FOUR. For every compact
  connected simple Lie group: cold boxes at unbounded couplings follow if at every coupling
  `β_f ≥ dobrushinColdCeiling d` and every side `N ≥ 32 · 13728` there is a colder coupling
  `β_c ≤ β_f - Δ` for which the box of the side `4 N` at `β_f` is at most `1 / 45` whenever the
  box of the side `2 N` at `β_c` is at most `68 / 490000` (the doubling law at a box that is at
  most `1 / 700`).
* `simple_gap_along_lastCold_and_tendsto_of_slice_terms`: for every compact connected simple
  Lie group, cold boxes at unbounded couplings, the mass gap `(13 / 80) / (M a_UV)` of the
  time-slice datum along the last cold couplings and the divergence of those couplings, from
  the two bounds of `comparison_step_le_of_slice_terms` at one colder coupling with

  `2 κ_h - κ_f + 2 log ⟨exp (E_h - ⟨E_h⟩)⟩ + (∑ c i) / 3500 ≤ 1 / 50`:

  the first-order part costs the sum of the suprema divided by `3500`, since
  `exp (68 / 490000) - 1 ≤ 1 / 7000` (`exp_sub_one_le_one_div_seven_thousand`).
-/

set_option autoImplicit false

open MeasureTheory

namespace Aperanton.StepOfTheComparisonFromSliceTermsWithTheFirstOrderPartPaid4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.TraceRung
open Aperanton.CentreFluxSlab4D (boxHalf4D_two_mul_eq_cons4)
open Aperanton.FineFibreGaussianShift4D (ymExpect4D_pos_of_pos)
open Aperanton.IdentityOfTheStepOfTheComparisonAndItsOneSidedFormsAtTheSideN4D
open Aperanton.LinearShiftOfTheMeanOfASliceFunctionBetweenTheHalfAndTheFullBox4D

noncomputable section

/-- The full box of an even side on the slice `slice4`. -/
lemma boxFull4D_two_mul_eq_cons4 (N : ℕ) :
    boxFull4D (2 * N) = cons4 (2 * (2 * N)) (slice4 N) := by
  funext μ
  refine Fin.cases ?_ (fun a ↦ ?_) μ
  · rfl
  · have h : boxFull4D (2 * N) (Fin.succ a) = 2 * (2 * N) := by
      fin_cases a <;> rfl
    rw [h]
    change 2 * (2 * N) = 4 * N
    ring

section Step

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **The step with the loss split in a second-order part and a first-order part.** At the even
    side `2N`, on the boxes `cons4 (2N) (slice4 N)` and `cons4 (4N) (slice4 N)`: let `P_h`, `P_f`
    have the totals of the two boxes of the side `4N` at `y'`, and let `E_h`, `E_f` be continuous
    energies with `P_h ≤ exp (κ_h + E_h) W` and `exp (κ_f + E_f) W ≤ P_f` at every
    configuration, `W` Wilson's weight at `y`. Then the comparison of the side `4N` at `y'` is at
    most the comparison of the side `2N` at `y` plus `2 κ_h - κ_f`, plus twice the logarithm of
    the mean of `exp (E_h - ⟨E_h⟩)` on the half box, plus `2 ⟨E_h⟩ - ⟨E_f⟩`. -/
theorem comparison_step_le_of_energy_bounds {d : ℕ} (R : ContUnitaryRep G d) {y y' : ℝ}
    (hy : 0 ≤ y) (hy' : 0 ≤ y') (N : ℕ) [NeZero N] [NeZero (2 * N)] [NeZero (2 * (2 * N))]
    {Ph Eh : (Link4D (cons4 (2 * N) (slice4 N)) → G) → ℝ}
    {Pf Ef : (Link4D (cons4 (2 * (2 * N)) (slice4 N)) → G) → ℝ}
    (hIh : ∫ V, Ph V ∂(linkHaar4D G (cons4 (2 * N) (slice4 N))) =
      wilsonPartition4D G (charPlaq G R) y' (boxHalf4D (2 * (2 * N))))
    (hIf : ∫ V, Pf V ∂(linkHaar4D G (cons4 (2 * (2 * N)) (slice4 N))) =
      wilsonPartition4D G (charPlaq G R) y' (boxFull4D (2 * (2 * N))))
    (hEh : Continuous Eh) (hEf : Continuous Ef) {κh κf : ℝ}
    (hup : ∀ V, Ph V ≤ Real.exp (κh + Eh V) * wilsonBoltzmann4D (charPlaq G R) y V)
    (hlo : ∀ V, Real.exp (κf + Ef V) * wilsonBoltzmann4D (charPlaq G R) y V ≤ Pf V) :
    swapDefect4D G (charPlaq G R) y' (2 * (2 * N)) ≤
      swapDefect4D G (charPlaq G R) y (2 * N) +
        (2 * κh - κf +
          2 * Real.log (ymExpect4D G (charPlaq G R) y (cons4 (2 * N) (slice4 N))
            (fun V ↦ Real.exp (Eh V -
              ymExpect4D G (charPlaq G R) y (cons4 (2 * N) (slice4 N)) Eh))) +
          (2 * ymExpect4D G (charPlaq G R) y (cons4 (2 * N) (slice4 N)) Eh -
            ymExpect4D G (charPlaq G R) y (cons4 (2 * (2 * N)) (slice4 N)) Ef)) := by
  have hs : Continuous (charPlaq G R) := continuous_charPlaq G R
  have hWh : Continuous (wilsonBoltzmann4D (charPlaq G R) y :
      (Link4D (cons4 (2 * N) (slice4 N)) → G) → ℝ) := continuous_wilsonBoltzmann4D G hs y
  have hWf : Continuous (wilsonBoltzmann4D (charPlaq G R) y :
      (Link4D (cons4 (2 * (2 * N)) (slice4 N)) → G) → ℝ) :=
    continuous_wilsonBoltzmann4D G hs y
  have h1h : ∫ V, wilsonBoltzmann4D (charPlaq G R) y V
      ∂(linkHaar4D G (cons4 (2 * N) (slice4 N))) =
      wilsonPartition4D G (charPlaq G R) y (boxHalf4D (2 * N)) :=
    wilsonPartition4D_congr_sides G (s := charPlaq G R) (β := y)
      (boxHalf4D_two_mul_eq_cons4 N).symm
  have h1f : ∫ V, wilsonBoltzmann4D (charPlaq G R) y V
      ∂(linkHaar4D G (cons4 (2 * (2 * N)) (slice4 N))) =
      wilsonPartition4D G (charPlaq G R) y (boxFull4D (2 * N)) :=
    wilsonPartition4D_congr_sides G (s := charPlaq G R) (β := y)
      (boxFull4D_two_mul_eq_cons4 N).symm
  have hstep := comparison_step_le_of_weight_bounds hs hy hy' (2 * N)
    (linkHaar4D G (cons4 (2 * N) (slice4 N)))
    (linkHaar4D G (cons4 (2 * (2 * N)) (slice4 N)))
    (Wh := wilsonBoltzmann4D (charPlaq G R) y) (Ph := Ph) (Eh := Eh)
    (Wf := wilsonBoltzmann4D (charPlaq G R) y) (Pf := Pf) (Ef := fun V ↦ -Ef V)
    (fun V ↦ (wilsonBoltzmann4D_pos (charPlaq G R) y V).le) h1h h1f hIh hIf
    (κh := κh) (κf := κf) (εh := 1) (εf := 1)
    (fun V ↦ by
      have h := hup V
      simpa only [one_mul] using h)
    (fun V ↦ by
      have h := hlo V
      simpa only [one_mul, sub_neg_eq_add] using h)
    (((Real.continuous_exp.comp (continuous_const.mul hEh)).mul
      hWh).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hWf.mul hEf.neg).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  -- the half box: the exponential mean, centred
  have hT1 : (∫ V, Real.exp (1 * Eh V) * wilsonBoltzmann4D (charPlaq G R) y V
        ∂(linkHaar4D G (cons4 (2 * N) (slice4 N)))) /
      ∫ V, wilsonBoltzmann4D (charPlaq G R) y V ∂(linkHaar4D G (cons4 (2 * N) (slice4 N))) =
      ymExpect4D G (charPlaq G R) y (cons4 (2 * N) (slice4 N)) (fun V ↦ Real.exp (Eh V)) := by
    unfold ymExpect4D wilsonPartition4D
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
    change Real.exp (1 * Eh V) * wilsonBoltzmann4D (charPlaq G R) y V =
      wilsonBoltzmann4D (charPlaq G R) y V * Real.exp (Eh V)
    rw [one_mul, mul_comm]
  have hcen : Continuous fun V : Link4D (cons4 (2 * N) (slice4 N)) → G ↦
      Real.exp (Eh V - ymExpect4D G (charPlaq G R) y (cons4 (2 * N) (slice4 N)) Eh) :=
    Real.continuous_exp.comp (hEh.sub continuous_const)
  have hXpos := ymExpect4D_pos_of_pos hs y hcen fun V ↦ Real.exp_pos _
  have hexp : ymExpect4D G (charPlaq G R) y (cons4 (2 * N) (slice4 N))
        (fun V ↦ Real.exp (Eh V)) =
      Real.exp (ymExpect4D G (charPlaq G R) y (cons4 (2 * N) (slice4 N)) Eh) *
        ymExpect4D G (charPlaq G R) y (cons4 (2 * N) (slice4 N))
          (fun V ↦ Real.exp (Eh V -
            ymExpect4D G (charPlaq G R) y (cons4 (2 * N) (slice4 N)) Eh)) := by
    rw [← ymExpect4D_const_mul G (charPlaq G R) y (cons4 (2 * N) (slice4 N))]
    congr 1
    funext V
    rw [← Real.exp_add, add_sub_cancel]
  -- the full box: the mean of the energy
  have hT2 : (∫ V, wilsonBoltzmann4D (charPlaq G R) y V * -Ef V
        ∂(linkHaar4D G (cons4 (2 * (2 * N)) (slice4 N)))) /
      ∫ V, wilsonBoltzmann4D (charPlaq G R) y V
        ∂(linkHaar4D G (cons4 (2 * (2 * N)) (slice4 N))) =
      -ymExpect4D G (charPlaq G R) y (cons4 (2 * (2 * N)) (slice4 N)) Ef := by
    rw [← ymExpect4D_neg G (charPlaq G R) y (cons4 (2 * (2 * N)) (slice4 N)) Ef]
    rfl
  rw [hT1, hT2, hexp, Real.log_mul (Real.exp_pos _).ne' hXpos.ne', Real.log_exp] at hstep
  linarith

/-- **The step from slice terms, with the first-order part paid by the comparison of the colder
    boxes.** At the even side `2N`, on the boxes `cons4 (2N) (slice4 N)` and
    `cons4 (4N) (slice4 N)`: let `P_h`, `P_f` have the totals of the two boxes of the side `4N`
    at `y'`. Let `o i`, `i ∈ S`, be finitely many continuous gauge-invariant functions of one
    time slice with `0 ≤ o i ≤ c i`, read at one slice `q i` of the half box and at two slices
    `p i`, `p' i` of the full box, and suppose

    `P_h ≤ exp (κ_h + ∑ o i (slice q i)) W`,
    `exp (κ_f + ∑ (o i (slice p i) + o i (slice p' i))) W ≤ P_f`

    at every configuration, `W` Wilson's weight at `y`. Then, with `E_h = ∑ o i (slice q i)` and
    `A = swapDefect4D G (charPlaq G R) y (2N)`,

    `A(y'; 4N) ≤ A + 2 κ_h - κ_f + 2 log ⟨exp (E_h - ⟨E_h⟩)⟩ + 2 (∑ c i) (exp A - 1)`. -/
theorem comparison_step_le_of_slice_terms {d : ℕ} (R : ContUnitaryRep G d) {y y' : ℝ}
    (hy : 0 ≤ y) (hy' : 0 ≤ y') (N : ℕ) [NeZero N] [NeZero (2 * N)] [NeZero (2 * (2 * N))]
    {Ph : (Link4D (cons4 (2 * N) (slice4 N)) → G) → ℝ}
    {Pf : (Link4D (cons4 (2 * (2 * N)) (slice4 N)) → G) → ℝ}
    (hIh : ∫ V, Ph V ∂(linkHaar4D G (cons4 (2 * N) (slice4 N))) =
      wilsonPartition4D G (charPlaq G R) y' (boxHalf4D (2 * (2 * N))))
    (hIf : ∫ V, Pf V ∂(linkHaar4D G (cons4 (2 * (2 * N)) (slice4 N))) =
      wilsonPartition4D G (charPlaq G R) y' (boxFull4D (2 * (2 * N))))
    {ι : Type*} (S : Finset ι) (o : ι → (Link3D (slice4 N) → G) → ℝ)
    (ho : ∀ i ∈ S, Continuous (o i))
    (hog : ∀ i ∈ S, ∀ (g : Site3D (slice4 N) → G) (V : Link3D (slice4 N) → G),
      o i (gauge3D g V) = o i V)
    (c : ι → ℝ) (ho0 : ∀ i ∈ S, ∀ V, 0 ≤ o i V) (hoc : ∀ i ∈ S, ∀ V, o i V ≤ c i)
    (p p' : ι → ZMod (2 * (2 * N))) (q : ι → ZMod (2 * N)) {κh κf : ℝ}
    (hup : ∀ V, Ph V ≤ Real.exp (κh + ∑ i ∈ S, o i (sliceAt (q i) V)) *
      wilsonBoltzmann4D (charPlaq G R) y V)
    (hlo : ∀ V, Real.exp (κf + ∑ i ∈ S, (o i (sliceAt (p i) V) + o i (sliceAt (p' i) V))) *
      wilsonBoltzmann4D (charPlaq G R) y V ≤ Pf V) :
    swapDefect4D G (charPlaq G R) y' (2 * (2 * N)) ≤
      swapDefect4D G (charPlaq G R) y (2 * N) +
        (2 * κh - κf +
          2 * Real.log (ymExpect4D G (charPlaq G R) y (cons4 (2 * N) (slice4 N))
            (fun V ↦ Real.exp ((∑ i ∈ S, o i (sliceAt (q i) V)) -
              ymExpect4D G (charPlaq G R) y (cons4 (2 * N) (slice4 N))
                (fun W ↦ ∑ i ∈ S, o i (sliceAt (q i) W))))) +
          2 * (∑ i ∈ S, c i) * (Real.exp (swapDefect4D G (charPlaq G R) y (2 * N)) - 1)) := by
  have hs : Continuous (charPlaq G R) := continuous_charPlaq G R
  have hcq : ∀ i ∈ S, Continuous fun V : Link4D (cons4 (2 * N) (slice4 N)) → G ↦
      o i (sliceAt (q i) V) := fun i hi ↦ (ho i hi).comp (continuous_sliceAt (q i))
  have hcp : ∀ i ∈ S, Continuous fun V : Link4D (cons4 (2 * (2 * N)) (slice4 N)) → G ↦
      o i (sliceAt (p i) V) := fun i hi ↦ (ho i hi).comp (continuous_sliceAt (p i))
  have hcp' : ∀ i ∈ S, Continuous fun V : Link4D (cons4 (2 * (2 * N)) (slice4 N)) → G ↦
      o i (sliceAt (p' i) V) := fun i hi ↦ (ho i hi).comp (continuous_sliceAt (p' i))
  have hEh : Continuous fun V : Link4D (cons4 (2 * N) (slice4 N)) → G ↦
      ∑ i ∈ S, o i (sliceAt (q i) V) := continuous_finsetSum S hcq
  have hEf : Continuous fun V : Link4D (cons4 (2 * (2 * N)) (slice4 N)) → G ↦
      ∑ i ∈ S, (o i (sliceAt (p i) V) + o i (sliceAt (p' i) V)) :=
    continuous_finsetSum S fun i hi ↦ (hcp i hi).add (hcp' i hi)
  have h := comparison_step_le_of_energy_bounds G R hy hy' N hIh hIf hEh hEf hup hlo
  -- the two means of the energies, term by term
  have hmh : ymExpect4D G (charPlaq G R) y (cons4 (2 * N) (slice4 N))
        (fun V ↦ ∑ i ∈ S, o i (sliceAt (q i) V)) =
      ∑ i ∈ S, ymExpect4D G (charPlaq G R) y (cons4 (2 * N) (slice4 N))
        (fun V ↦ o i (sliceAt (q i) V)) :=
    Aperanton.Peristrophe.ymExpect4D_sum hs y S
      (fun i (V : Link4D (cons4 (2 * N) (slice4 N)) → G) ↦ o i (sliceAt (q i) V)) hcq
  have hmf : ymExpect4D G (charPlaq G R) y (cons4 (2 * (2 * N)) (slice4 N))
        (fun V ↦ ∑ i ∈ S, (o i (sliceAt (p i) V) + o i (sliceAt (p' i) V))) =
      ∑ i ∈ S, (ymExpect4D G (charPlaq G R) y (cons4 (2 * (2 * N)) (slice4 N))
          (fun V ↦ o i (sliceAt (p i) V)) +
        ymExpect4D G (charPlaq G R) y (cons4 (2 * (2 * N)) (slice4 N))
          (fun V ↦ o i (sliceAt (p' i) V))) := by
    rw [Aperanton.Peristrophe.ymExpect4D_sum hs y S
      (fun i (V : Link4D (cons4 (2 * (2 * N)) (slice4 N)) → G) ↦
        o i (sliceAt (p i) V) + o i (sliceAt (p' i) V))
      fun i hi ↦ (hcp i hi).add (hcp' i hi)]
    exact Finset.sum_congr rfl fun i hi ↦
      ymExpect4D_add G hs y (cons4 (2 * (2 * N)) (slice4 N)) (hcp i hi) (hcp' i hi)
  have hfam := swapDefect_slice_family_shift_abs_le G R hy N S o ho hog c ho0 hoc p p' q
  have hsum : ∑ i ∈ S, (ymExpect4D G (charPlaq G R) y (cons4 (2 * (2 * N)) (slice4 N))
          (fun U ↦ o i (sliceAt (p i) U)) +
        ymExpect4D G (charPlaq G R) y (cons4 (2 * (2 * N)) (slice4 N))
          (fun U ↦ o i (sliceAt (p' i) U)) -
        2 * ymExpect4D G (charPlaq G R) y (cons4 (2 * N) (slice4 N))
          (fun U ↦ o i (sliceAt (q i) U))) =
      ∑ i ∈ S, (ymExpect4D G (charPlaq G R) y (cons4 (2 * (2 * N)) (slice4 N))
          (fun V ↦ o i (sliceAt (p i) V)) +
        ymExpect4D G (charPlaq G R) y (cons4 (2 * (2 * N)) (slice4 N))
          (fun V ↦ o i (sliceAt (p' i) V))) -
      2 * ∑ i ∈ S, ymExpect4D G (charPlaq G R) y (cons4 (2 * N) (slice4 N))
        (fun V ↦ o i (sliceAt (q i) V)) := by
    rw [Finset.sum_sub_distrib, Finset.mul_sum]
  have hlow := (abs_le.mp hfam).1
  linarith [h, hmh, hmf, hlow, hsum]

end Step

/-! ## The walk at the ratio four and the gap -/

section Walk

open Filter
open Aperanton.ClayYangMillsDefs
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimplyConnectedHeatKernelBridge4D
open Aperanton.UnboundedCold
open Aperanton.GapAlongTheLastColdCouplingsFromTwoBoundsOfTheCoarseWeightsAtAColderCoupling4D

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- `exp (68 / 490000) - 1 ≤ 1 / 7000`. -/
lemma exp_sub_one_le_one_div_seven_thousand : Real.exp (68 / 490000) - 1 ≤ 1 / 7000 := by
  have h := Real.add_one_le_exp (-(68 / 490000) : ℝ)
  rw [Real.exp_neg] at h
  have he : 0 < Real.exp (68 / 490000) := Real.exp_pos _
  have h2 := mul_le_mul_of_nonneg_right h he.le
  rw [inv_mul_cancel₀ he.ne'] at h2
  linarith

/-- **Cold boxes at unbounded couplings from the step of the doubled side, asked below the
    doubled bar.** For every compact connected simple Lie group and one shift `Δ > 0`: if every
    coupling `β_f ≥ dobrushinColdCeiling d` and every side `N ≥ 32 · 13728` admit a coupling
    `β_c` of `[0, β_f - Δ]` such that the box of the side `4 N` is at most `1 / 45` at `β_f`
    whenever the box of the side `2 N` is at most `68 / 490000` at `β_c`, then cold boxes exist
    at unbounded couplings. On the window of the walk the box of the side `N` is at most
    `1 / 700`, and the doubling law gives the side `2 N` at most `68 / 700 ^ 2`. -/
theorem simple_unboundedCold_of_doubled_step_below
    (L : IsCompactConnectedSimpleLieGroup G) {Δ : ℝ} (hΔ : 0 < Δ)
    (hstep : ∀ (β_f : ℝ) (N : ℕ), 32 * 13728 ≤ N → dobrushinColdCeiling L.repDim ≤ β_f →
      ∃ β_c : ℝ, 0 ≤ β_c ∧ β_c ≤ β_f - Δ ∧
        (swapDefect4D G L.carrier.wilsonPlaq β_c (2 * N) ≤ 68 / 490000 →
          swapDefect4D G L.carrier.wilsonPlaq β_f (2 * (2 * N)) ≤ 1 / 45)) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) := by
  refine unboundedCold_of_step_below_far_cold_couplings L.carrier (M₀ := 13728) (b := 4)
    (β_floor := 0) (β_IR := dobrushinColdCeiling L.repDim) (by norm_num) (by norm_num) hΔ
    (fun γ hγ hγ' ↦ ((simple_dobrushin_cold_window G L).2.1 hγ hγ').2 le_rfl) ?_
  intro β_f N hN hβ hwin
  obtain ⟨β_c, h1, h2, h3⟩ := hstep β_f N hN hβ
  have h700 := hwin β_c h1 h2
  have hplaq : L.carrier.wilsonPlaq = charPlaq G L.carrier.rep := rfl
  have hdoub : swapDefect4D G L.carrier.wilsonPlaq β_c (2 * N) ≤ 68 / 490000 := by
    rw [hplaq] at h700 ⊢
    have hd := (interfaceICrit_swapDefect4D_char G L.carrier.rep).hdoub β_c N (by linarith)
    have h0 := (interfaceICrit_swapDefect4D_char G L.carrier.rep).hA_nonneg β_c N
    have hsq : swapDefect4D G (charPlaq G L.carrier.rep) β_c N ^ 2 ≤ (1 / 700 : ℝ) ^ 2 :=
      pow_le_pow_left₀ h0 h700 2
    have hd' : swapDefect4D G (charPlaq G L.carrier.rep) β_c (2 * N) ≤
        68 * swapDefect4D G (charPlaq G L.carrier.rep) β_c N ^ 2 := hd
    nlinarith
  have h4 : 4 * N = 2 * (2 * N) := by ring
  rw [h4]
  exact h3 hdoub

/-- **The gap along the last cold couplings, their divergence and cold boxes at unbounded
    couplings from a hot coarse weight between two exponentials of slice terms.** Let `(G, L)`
    be a compact connected simple Lie group, `M > 0` a base side, `a_UV > 0` a spacing and
    `Δ > 0` a shift. Suppose that for every coupling `β_f ≥ dobrushinColdCeiling d` and every
    side `N ≥ 32 · 13728` there are a colder coupling `β_c` of `[0, β_f - Δ]`, functions `P_h`,
    `P_f` on the half box and the full box of the side `2 N` with the totals of the two boxes
    of the side `4 N` at `β_f`, finitely many continuous gauge-invariant functions `o i` of one
    time slice with `0 ≤ o i ≤ c i`, slices `q i` of the half box and `p i`, `p' i` of the full
    box, and constants `κ_h`, `κ_f` with

    `P_h ≤ exp (κ_h + ∑ o i (slice q i)) W`,
    `exp (κ_f + ∑ (o i (slice p i) + o i (slice p' i))) W ≤ P_f`

    at every configuration, `W` Wilson's weight at `β_c`, and

    `2 κ_h - κ_f + 2 log ⟨exp (E_h - ⟨E_h⟩)⟩ + (∑ c i) / 3500 ≤ 1 / 50`,

    `E_h = ∑ o i (slice q i)`, the means under Wilson's measure of the half box at `β_c`. Then
    cold boxes exist at unbounded couplings, the datum of the time-slice fields along the last
    cold couplings of the base has the mass gap `(13 / 80) / (M a_UV)`, and the last cold
    couplings tend to infinity. The first-order part of the loss, the difference of the means
    of the energies of the two boxes, does not enter the budget: it is at most
    `2 (∑ c i) (exp A - 1)` with `A ≤ 68 / 490000` the comparison of the side `2 N` at `β_c`. -/
theorem simple_gap_along_lastCold_and_tendsto_of_slice_terms
    (L : IsCompactConnectedSimpleLieGroup G) (M : ℕ) [NeZero M]
    {a_UV : ℝ} (ha : 0 < a_UV) {Δ : ℝ} (hΔ : 0 < Δ)
    (hstep : ∀ (β_f : ℝ) (N : ℕ) [NeZero N] [NeZero (2 * N)] [NeZero (2 * (2 * N))],
      32 * 13728 ≤ N → dobrushinColdCeiling L.repDim ≤ β_f →
      ∃ β_c : ℝ, 0 ≤ β_c ∧ β_c ≤ β_f - Δ ∧
        ∃ (Ph : (Link4D (cons4 (2 * N) (slice4 N)) → G) → ℝ)
          (Pf : (Link4D (cons4 (2 * (2 * N)) (slice4 N)) → G) → ℝ)
          (ι : Type) (S : Finset ι) (o : ι → (Link3D (slice4 N) → G) → ℝ) (c : ι → ℝ)
          (p p' : ι → ZMod (2 * (2 * N))) (q : ι → ZMod (2 * N)) (κh κf : ℝ),
          (∫ V, Ph V ∂(linkHaar4D G (cons4 (2 * N) (slice4 N))) =
            wilsonPartition4D G (charPlaq G L.carrier.rep) β_f (boxHalf4D (2 * (2 * N)))) ∧
          (∫ V, Pf V ∂(linkHaar4D G (cons4 (2 * (2 * N)) (slice4 N))) =
            wilsonPartition4D G (charPlaq G L.carrier.rep) β_f (boxFull4D (2 * (2 * N)))) ∧
          (∀ i ∈ S, Continuous (o i)) ∧
          (∀ i ∈ S, ∀ (g : Site3D (slice4 N) → G) (V : Link3D (slice4 N) → G),
            o i (gauge3D g V) = o i V) ∧
          (∀ i ∈ S, ∀ V, 0 ≤ o i V) ∧ (∀ i ∈ S, ∀ V, o i V ≤ c i) ∧
          (∀ V, Ph V ≤ Real.exp (κh + ∑ i ∈ S, o i (sliceAt (q i) V)) *
            wilsonBoltzmann4D (charPlaq G L.carrier.rep) β_c V) ∧
          (∀ V, Real.exp (κf + ∑ i ∈ S, (o i (sliceAt (p i) V) + o i (sliceAt (p' i) V))) *
            wilsonBoltzmann4D (charPlaq G L.carrier.rep) β_c V ≤ Pf V) ∧
          2 * κh - κf +
              2 * Real.log (ymExpect4D G (charPlaq G L.carrier.rep) β_c
                (cons4 (2 * N) (slice4 N))
                (fun V ↦ Real.exp ((∑ i ∈ S, o i (sliceAt (q i) V)) -
                  ymExpect4D G (charPlaq G L.carrier.rep) β_c (cons4 (2 * N) (slice4 N))
                    (fun W ↦ ∑ i ∈ S, o i (sliceAt (q i) W))))) +
              (∑ i ∈ S, c i) / 3500 ≤ 1 / 50) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) ∧
      Aperanton.W4Bridge.OSHasMassGap
        (Aperanton.SliceFieldState4D.sliceScheme (carrierRangeGaugeCarrier L)
          (lastColdScheduleOf G L M) M ha).datum.toOSData
        ((13 / 80 : ℝ) / ((M : ℝ) * a_UV)) ∧
      Tendsto (lastColdScheduleOf G L M) atTop atTop := by
  have hunb : UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) := by
    refine simple_unboundedCold_of_doubled_step_below L hΔ ?_
    intro β_f N hN hβ
    have iN : NeZero N := ⟨by omega⟩
    have i2 : NeZero (2 * N) := ⟨by omega⟩
    have i4 : NeZero (2 * (2 * N)) := ⟨by omega⟩
    obtain ⟨β_c, h1, h2, Ph, Pf, ι, S, o, c, p, p', q, κh, κf, hIh, hIf, ho, hog, ho0, hoc,
      hup, hlo, hbud⟩ := hstep β_f N hN hβ
    refine ⟨β_c, h1, h2, fun hcold ↦ ?_⟩
    have hplaq : L.carrier.wilsonPlaq = charPlaq G L.carrier.rep := rfl
    rw [hplaq] at hcold ⊢
    have hy' : 0 ≤ β_f := by
      have h0 := (simple_dobrushin_cold_window G L).1
      linarith
    have hw := comparison_step_le_of_slice_terms G L.carrier.rep h1 hy' N hIh hIf S o ho hog c
      ho0 hoc p p' q hup hlo
    have hc0 : 0 ≤ ∑ i ∈ S, c i := Finset.sum_nonneg fun i hi ↦
      (ho0 i hi (fun _ ↦ 1)).trans (hoc i hi (fun _ ↦ 1))
    have hexp : Real.exp (swapDefect4D G (charPlaq G L.carrier.rep) β_c (2 * N)) - 1 ≤
        1 / 7000 :=
      (sub_le_sub_right (Real.exp_le_exp.mpr hcold) 1).trans
        exp_sub_one_le_one_div_seven_thousand
    have hfirst : 2 * (∑ i ∈ S, c i) *
        (Real.exp (swapDefect4D G (charPlaq G L.carrier.rep) β_c (2 * N)) - 1) ≤
        (∑ i ∈ S, c i) / 3500 := by
      have h := mul_le_mul_of_nonneg_left hexp (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hc0)
      linarith
    linarith
  exact ⟨hunb, general_slice_gap_along_lastCold L M ha,
    (unboundedCold_iff_tendsto_lastColdScheduleOf G L (NeZero.pos M)).mp hunb⟩

end Walk

end

end Aperanton.StepOfTheComparisonFromSliceTermsWithTheFirstOrderPartPaid4D
