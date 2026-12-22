/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FirstRungsOfTheColdOrbitAreColdCouplingsAndTheFirstRungOfSU2OnTheSideTwo4D
import Aperanton.HalfTimeEntropyAllCouplings4D
import Aperanton.ColdCubeVarianceRate4D

/-!
# The first rung of SU(2) from the normalised trace of the slice at the time two

Namespace `Aperanton.FirstRungOfSU2FromTheNormalisedTraceOfTheSliceAtTheTimeTwo4D`.

`A(β; N) = swapDefect4D G s β N`. For a truncation `K` and a spatial slice `M`,
`normTrace G M R β K n` is the sum of the `n`-th powers of the eigenvalues of the Gram slice
divided by the `n`-th power of the largest one: one plus the excited trace at the time `n`. The
box of the side `N` has the slice `(2N)³`, written `fun _ : Fin 3 ↦ 2 * N`.

* `swapDefect4D_le_of_eventually_normTrace_le_exp`: THE READING FROM THE NORMALISED TRACE. For
  the plaquette function of a representation, a coupling `β ≥ 0` and a side `N`: if for every
  large truncation the normalised trace of the slice `(2N)³` at the time `N` is at most
  `exp (a / 2)`, the box of the side `N` reads at most `a`.
* `swapDefect4D_le_two_mul_of_eventually_excited_le`: if for every large truncation the excited
  trace of the slice `(2N)³` at the time `N` is at most `ε`, the box reads at most `2 ε`.
* `eventually_normTrace_le_exp_of_swapDefect4D_le`: THE CONVERSE WITH A MARGIN. If the box of
  the side `N` reads at most `a`, then for every `ε > 0` and every large truncation the
  normalised trace of the slice `(2N)³` at the time `N` is at most `exp (a + ε)`.
* `su2_first_rung_of_normTrace`: THE FIRST RUNG OF SU(2) FROM THE SLICE `4³`. For
  `0 < x₀ ≤ 241 / 2000` and `x₁ = carrierTwoLoopStep x₀`: if for every large truncation the
  normalised trace of the slice `4³` at the time `2` is at most `exp (1 / 90)` at `x₁`, the
  coupling `x₁` has a cold box and for every large `M`, `A(x₁; 2M) ≤ A(x₀; M) + 1 / 700` with
  `A(x₀; M) ≤ 1 / 700`.

The field it supplies: `h2` of `su2_first_rung_of_side_two`.
-/

set_option autoImplicit false

open Filter MeasureTheory

namespace Aperanton.FirstRungOfSU2FromTheNormalisedTraceOfTheSliceAtTheTimeTwo4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ColdGainOneTargetWeakCoupling4D
open Aperanton.FinishLineOnOneColdSequenceWithSummableTwoLoopSteps4D
open Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D
open Aperanton.FinishLineOnEveryReducedFormAtOnceWithTheEntryBoxFromDecimation4D
open Aperanton.FirstRungsOfTheColdOrbitAreColdCouplingsAndTheFirstRungOfSU2OnTheSideTwo4D
open Aperanton.TraceRung

noncomputable section

section Rep

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Section 1. The reading and the normalised trace of its slice -/

/-- **The reading from the normalised trace.** For the plaquette function of a representation,
a coupling `β ≥ 0` and a side `N`: if for every large truncation the normalised trace of the
slice `(2N)³` at the time `N` is at most `exp (a / 2)`, the box of the side `N` reads at most
`a`. -/
theorem swapDefect4D_le_of_eventually_normTrace_le_exp {d : ℕ} (R : ContUnitaryRep G d)
    {β : ℝ} (hβ : 0 ≤ β) (N : ℕ) [NeZero N] {a : ℝ}
    (hev : ∀ᶠ K : ℕ in atTop,
      normTrace G (fun _ : Fin 3 ↦ 2 * N) R β K N ≤ Real.exp (a / 2)) :
    swapDefect4D G (charPlaq G R) β N ≤ a := by
  have hN : 0 < N := NeZero.pos N
  rw [Aperanton.ColdCubeVarianceRate4D.swapDefect4D_eq_exactAxis0Defect_cubeRep G R hβ N]
  refine le_of_tendsto (tendsto_polyAxis0Defect G R hβ N (fun _ : Fin 3 ↦ 2 * N)) ?_
  filter_upwards [hev] with K hK
  obtain ⟨hS0, hQ0, -, -⟩ := normTrace_facts G R hβ (fun _ : Fin 3 ↦ 2 * N) K N
  have heq : polyAxis0Defect G R β K N (fun _ : Fin 3 ↦ 2 * N) =
      2 * Real.log (normTrace G (fun _ : Fin 3 ↦ 2 * N) R β K N) -
        Real.log (normTrace G (fun _ : Fin 3 ↦ 2 * N) R β K (2 * N)) :=
    polyAxis0Defect_eq_normTrace G R (K := K) hβ N hN (fun _ : Fin 3 ↦ 2 * N)
  have hpos : 0 < normTrace G (fun _ : Fin 3 ↦ 2 * N) R β K N := by linarith
  have h1 : Real.log (normTrace G (fun _ : Fin 3 ↦ 2 * N) R β K N) ≤ a / 2 :=
    (Real.log_le_iff_le_exp hpos).mpr hK
  have h2 : 0 ≤ Real.log (normTrace G (fun _ : Fin 3 ↦ 2 * N) R β K (2 * N)) :=
    Real.log_nonneg (by linarith)
  change polyAxis0Defect G R β K N (fun _ : Fin 3 ↦ 2 * N) ≤ a
  rw [heq]
  linarith

/-- **From the excited trace.** If for every large truncation the excited trace of the slice
`(2N)³` at the time `N` is at most `ε`, the box of the side `N` reads at most `2 ε`. -/
theorem swapDefect4D_le_two_mul_of_eventually_excited_le {d : ℕ} (R : ContUnitaryRep G d)
    {β : ℝ} (hβ : 0 ≤ β) (N : ℕ) [NeZero N] {ε : ℝ}
    (hev : ∀ᶠ K : ℕ in atTop,
      normTrace G (fun _ : Fin 3 ↦ 2 * N) R β K N - 1 ≤ ε) :
    swapDefect4D G (charPlaq G R) β N ≤ 2 * ε := by
  refine swapDefect4D_le_of_eventually_normTrace_le_exp G R hβ N ?_
  filter_upwards [hev] with K hK
  have h := Real.add_one_le_exp ε
  have e : 2 * ε / 2 = ε := by ring
  rw [e]
  linarith

/-- **The converse with a margin.** If the box of the side `N` reads at most `a` at a coupling
`β ≥ 0`, then for every `ε > 0` and every large truncation the normalised trace of the slice
`(2N)³` at the time `N` is at most `exp (a + ε)`. -/
theorem eventually_normTrace_le_exp_of_swapDefect4D_le {d : ℕ} (R : ContUnitaryRep G d)
    {β : ℝ} (hβ : 0 ≤ β) (N : ℕ) [NeZero N] {a ε : ℝ} (hε : 0 < ε)
    (hA : swapDefect4D G (charPlaq G R) β N ≤ a) :
    ∀ᶠ K : ℕ in atTop,
      normTrace G (fun _ : Fin 3 ↦ 2 * N) R β K N ≤ Real.exp (a + ε) := by
  rw [Aperanton.ColdCubeVarianceRate4D.swapDefect4D_eq_exactAxis0Defect_cubeRep G R hβ N] at hA
  filter_upwards [Aperanton.HalfTimeEntropyAllCouplings4D.eventually_polyAxis0Defect_le G R hβ N
    (fun _ : Fin 3 ↦ 2 * N) hε] with K hK
  exact le_trans
    (Aperanton.HalfTimeEntropyAllCouplings4D.normTrace_le_exp_polyAxis0Defect G R hβ N
      (fun _ : Fin 3 ↦ 2 * N))
    (Real.exp_le_exp.mpr (by linarith))

end Rep

/-! ## Section 2. The first rung of SU(2) from the slice `4³` -/

/-- **The first rung of SU(2) from the slice `4³`.** For `0 < x₀ ≤ 241 / 2000` and
`x₁ = carrierTwoLoopStep x₀`: if for every large truncation the normalised trace of the slice
`4³` at the time `2` is at most `exp (1 / 90)` at `x₁`, the coupling `x₁` has a cold box, and
there is a base side `M₁ > 0` such that for every `M ≥ M₁` the box of the side `M` at `x₀`
reads at most `1 / 700` and `A(x₁; 2M) ≤ A(x₀; M) + 1 / 700`. -/
theorem su2_first_rung_of_normTrace {x₀ : ℝ} (hx₀ : 0 < x₀) (hx₀' : x₀ ≤ 241 / 2000)
    (hev : ∀ᶠ K : ℕ in atTop,
      normTrace SU2Group (fun _ : Fin 3 ↦ 2 * 2)
          (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
            su2_carrier_faithful).rep
          (carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
            su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) x₀) K 2 ≤
        Real.exp (1 / 90)) :
    ColdCoupling
        (swapDefect4D SU2Group
          (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
            su2_carrier_faithful).wilsonPlaq)
        (carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
          su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) x₀) ∧
      ∃ M₁ : ℕ, 0 < M₁ ∧ ∀ M : ℕ, M₁ ≤ M →
        swapDefect4D SU2Group
            (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
              su2_carrier_faithful).wilsonPlaq x₀ M ≤ 1 / 700 ∧
        swapDefect4D SU2Group
            (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
              su2_carrier_faithful).wilsonPlaq
            (carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
              su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) x₀) (2 * M) ≤
          swapDefect4D SU2Group
            (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
              su2_carrier_faithful).wilsonPlaq x₀ M + 1 / 700 := by
  have hx1 : (0 : ℝ) ≤ carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
      su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) x₀ :=
    le_trans (by norm_num) (su2_carrierTwoLoopStep_ge hx₀)
  have h2 : swapDefect4D SU2Group
      (charPlaq SU2Group (FaithfulGaugeCarrier.ofSimpleLieGroup
        su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful).rep)
      (carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
        su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) x₀) 2 ≤ 1 / 45 := by
    refine swapDefect4D_le_of_eventually_normTrace_le_exp SU2Group _ hx1 2 ?_
    filter_upwards [hev] with K hK
    have e : (1 / 45 : ℝ) / 2 = 1 / 90 := by norm_num
    rw [e]
    exact hK
  exact su2_first_rung_of_side_two hx₀ hx₀' h2

end

end Aperanton.FirstRungOfSU2FromTheNormalisedTraceOfTheSliceAtTheTimeTwo4D
