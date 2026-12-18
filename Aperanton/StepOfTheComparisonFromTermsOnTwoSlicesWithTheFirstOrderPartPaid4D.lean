/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ShiftOfTheMeanOfAFunctionOfTwoSlicesBetweenTwoLongCircles4D
import Aperanton.WalkAtADepthThatIsAFunctionOfTheSideAndTheSliceTermStep4D

/-!
# The step of the comparison from terms on two slices, with the first-order part paid

Namespace `Aperanton.StepOfTheComparisonFromTermsOnTwoSlicesWithTheFirstOrderPartPaid4D`.

`comparison_step_le_of_slice_terms` and `SliceTermStep` take energies that are sums of functions
of ONE time slice with `0 ≤ o i ≤ c i`. Here the energies are sums of functions `Φ i` of TWO
slices, `n i + 1` stops apart, of either sign, with `|Φ i| ≤ C i`. The first-order part of the
loss, `2 ⟨E_h⟩ - ⟨E_f⟩`, is at most `6 (∑ C i) (exp (43 a) - 1)`, `a` a bound of the comparison
of the box of HALF the side at the colder coupling
(`wilson_twoSliceFn_family_mean_shift`, `q0_4d_le_mul`). On the walk at a depth that box reads at
most `deepBar (J N)`, so the sum of the suprema enters only times `516 deepBar (J N)`.

* `exp_fortythree_mul_sub_one_le`: `exp (43 a) - 1 ≤ 86 a` for `0 ≤ a ≤ 1/86`.
* `box_twoSliceFn_family_mean_shift_of_le`: at the side `2N` with the slice `slice4 N`, for a
  finite family of continuous functions of two slices, gauge invariant in each, `|Φ i| ≤ C i`,
  `n i + 1 ≤ N`, each read at two places of the full box and one place of the half box: where
  the box of the side `N` reads at most `a ≤ 1/40`,
  `|∑ (⟨Φ i⟩_full + ⟨Φ i⟩'_full - 2 ⟨Φ i⟩_half)| ≤ 6 (∑ C i) (exp (43 a) - 1)`.
* `comparison_step_le_of_twoSlice_terms`: THE STEP. With `P_h ≤ exp (κ_h + E_h) W`,
  `exp (κ_f + E_f) W ≤ P_f`, `W` Wilson's weight at `y`, `E_h = ∑ Φ i` at the places `q i` of
  the half box and `E_f` the same terms at the places `p i`, `p' i` of the full box:
  `A(y'; 4N) ≤ A(y; 2N) + 2 κ_h - κ_f + 2 log ⟨exp (E_h - ⟨E_h⟩)⟩ + 6 (∑ C i) (exp (43 a) - 1)`.
* `unboundedCold_of_step_below_two_deep_cold_couplings`,
  `simple_unboundedCold_of_two_deep_step_below`: THE WALK AT A DEPTH WITH TWO READINGS. The
  step of the walk of `unboundedCold_of_step_below_deep_cold_couplings` may also assume the box
  of the side `2 ^ J N · N` at most `deepBar (J N)` at the colder couplings, beside the box of
  twice that side at most `deepBar (J N + 1)`.
* `TwoSliceTermStep`, `swapDefect4D_le_of_twoSliceTermStep`: the step as one statement, with a
  factor `σ` for the first-order part and a budget `δ`; where the box of the side `K` reads at
  most `a ≤ 1/40` and `6 (exp (43 a) - 1) ≤ σ` it gives `A(y'; 4K) ≤ A(y; 2K) + δ`.
* `simple_gap_along_lastCold_and_tendsto_of_twoSliceTermStep_where_cold_at_a_depth`,
  `simple_gap_along_lastCold_and_tendsto_of_twoSliceTermStep_at_a_depth`: for every compact
  connected simple Lie group, cold boxes at unbounded couplings, the mass gap
  `(13 / 80) / (M a_UV)` along the last cold couplings and their divergence, from the step from
  terms on two slices at the half side `K = 2 ^ J N · N` with the factor `516 deepBar (J N)` and
  the budget `1 / 45 - deepBar (J N + 1)`:

  `2 κ_h - κ_f + 2 log ⟨exp (E_h - ⟨E_h⟩)⟩ + 516 (∑ C i) deepBar (J N) + deepBar (J N + 1) ≤ 1/45`;

  in the first form the step is asked only where the boxes of the sides `K` and `2K` at the
  colder coupling read at most `deepBar (J N)` and `deepBar (J N + 1)`.
-/

set_option autoImplicit false

open Filter MeasureTheory

namespace Aperanton.StepOfTheComparisonFromTermsOnTwoSlicesWithTheFirstOrderPartPaid4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimplyConnectedHeatKernelBridge4D
open Aperanton.UnboundedCold Aperanton.SwapDefectEnlargement
open Aperanton.OptimalFourDimSymBoxContraction4D
open Aperanton.TraceRung Aperanton.WilsonTimeSymmetries4D
open Aperanton.GapAlongTheLastColdCouplingsFromTwoBoundsOfTheCoarseWeightsAtAColderCoupling4D
open Aperanton.StepOfTheComparisonFromSliceTermsWithTheFirstOrderPartPaid4D
open Aperanton.WalkAtADepthThatIsAFunctionOfTheSideAndTheSliceTermStep4D
open Aperanton.ShiftOfTheMeanOfAFunctionOfTwoSlicesBetweenTwoLongCircles4D

noncomputable section

/-- `exp (43 a) - 1 ≤ 86 a` for `0 ≤ a ≤ 1/86`. -/
lemma exp_fortythree_mul_sub_one_le {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1 / 86) :
    Real.exp (43 * a) - 1 ≤ 86 * a := by
  have h := UnboundedCold.exp_sub_one_le_two_mul (t := 43 * a) (by linarith) (by linarith)
  linarith

/-! ## Part 1. The first-order part of a family at the boxes, and the step -/

section Step

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **A family of terms on two slices between the half box and the full box, with the reading
    of the box of half the side.** At the side `2N`, with the slice `slice4 N`: finitely many
    continuous functions `Φ i` of two slices, gauge invariant in each, with `|Φ i| ≤ C i`, each
    read on two slices `n i + 1 ≤ N` stops apart, at two places `p i`, `p' i` of the full box
    and one place `q i` of the half box. Where the box of the side `N` reads at most
    `a ≤ 1/40`, the sum of the means on the full box less twice the sum of the means on the half
    box is at most `6 (∑ C i) (exp (43 a) - 1)` in absolute value. -/
theorem box_twoSliceFn_family_mean_shift_of_le {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 ≤ β) (N : ℕ) [NeZero N] [NeZero (2 * N)] [NeZero (2 * (2 * N))] {a : ℝ}
    (ha : swapDefect4D G (charPlaq G R) β N ≤ a) (ha40 : a ≤ 1 / 40)
    {κ : Type*} (S : Finset κ)
    (Φ : κ → (Link3D (slice4 N) → G) → (Link3D (slice4 N) → G) → ℝ)
    (hΦ : ∀ i ∈ S, Continuous
      (fun x : (Link3D (slice4 N) → G) × (Link3D (slice4 N) → G) ↦ Φ i x.1 x.2))
    (hΦl : ∀ i ∈ S, ∀ (g : Site3D (slice4 N) → G) (Va Vb : Link3D (slice4 N) → G),
      Φ i (gauge3D g Va) Vb = Φ i Va Vb)
    (hΦr : ∀ i ∈ S, ∀ (g : Site3D (slice4 N) → G) (Va Vb : Link3D (slice4 N) → G),
      Φ i Va (gauge3D g Vb) = Φ i Va Vb)
    (C : κ → ℝ) (hC : ∀ i ∈ S, ∀ Va Vb : Link3D (slice4 N) → G, |Φ i Va Vb| ≤ C i)
    (n : κ → ℕ) (hn : ∀ i ∈ S, n i + 1 ≤ N)
    (p p' : κ → ZMod (2 * (2 * N))) (q : κ → ZMod (2 * N)) :
    |∑ i ∈ S, (ymExpect4D G (charPlaq G R) β (cons4 (2 * (2 * N)) (slice4 N))
            (pairAt (Φ i) (n i) (p i)) +
          ymExpect4D G (charPlaq G R) β (cons4 (2 * (2 * N)) (slice4 N))
            (pairAt (Φ i) (n i) (p' i)) -
          2 * ymExpect4D G (charPlaq G R) β (cons4 (2 * N) (slice4 N))
            (pairAt (Φ i) (n i) (q i)))| ≤
      6 * ((∑ i ∈ S, C i) * (Real.exp (43 * a) - 1)) := by
  have h := wilson_twoSliceFn_family_mean_shift G R hβ (slice4 N) N (2 * N) (2 * (2 * N)) S Φ
    hΦ hΦl hΦr C hC n (fun i hi ↦ by have := hn i hi; omega)
    (fun i hi ↦ by have := hn i hi; omega) q p p'
  have hA0 : 0 ≤ swapDefect4D G (charPlaq G R) β N :=
    (interfaceICrit_swapDefect4D_char G R).hA_nonneg β N
  obtain ⟨hq1, hq0⟩ := q0_4d_le_mul hA0 (ha.trans ha40)
  have hlog : (11 : ℝ) * swapDefect4D G (charPlaq G R) β N ≤ Real.log 2 := by
    have := SwapDefectChain.two_fifths_lt_log_two
    linarith
  have hA : exactAxis0Defect G R β N (slice4 N) ≤
      SwapDefectChain.q0_4d (swapDefect4D G (charPlaq G R) β N) :=
    (kernel_box_facts G R hβ N).2.2 (hq1.trans hlog)
  have he : Real.exp (exactAxis0Defect G R β N (slice4 N)) ≤ Real.exp (43 * a) :=
    Real.exp_le_exp.mpr (by linarith)
  have hc0 : 0 ≤ ∑ i ∈ S, C i := Finset.sum_nonneg fun i hi ↦
    (abs_nonneg _).trans (hC i hi (fun _ ↦ 1) (fun _ ↦ 1))
  have hmul : (∑ i ∈ S, C i) * (Real.exp (exactAxis0Defect G R β N (slice4 N)) - 1) ≤
      (∑ i ∈ S, C i) * (Real.exp (43 * a) - 1) :=
    mul_le_mul_of_nonneg_left (by linarith) hc0
  linarith

/-- **The step from terms on two slices, with the first-order part paid by the reading of the
    box of half the side.** At the even side `2N`, on the boxes `cons4 (2N) (slice4 N)` and
    `cons4 (4N) (slice4 N)`: let `P_h`, `P_f` have the totals of the two boxes of the side `4N`
    at `y'`. Let `Φ i`, `i ∈ S`, be finitely many continuous functions of two slices, gauge
    invariant in each, with `|Φ i| ≤ C i`, read on two slices `n i + 1 ≤ N` stops apart, at one
    place `q i` of the half box and at two places `p i`, `p' i` of the full box, and suppose

    `P_h ≤ exp (κ_h + ∑ Φ i (q i)) W`,
    `exp (κ_f + ∑ (Φ i (p i) + Φ i (p' i))) W ≤ P_f`

    at every configuration, `W` Wilson's weight at `y`. Then, with `E_h = ∑ Φ i (q i)` and `a`
    a bound of the comparison of the side `N` at `y`, `a ≤ 1/40`,

    `A(y'; 4N) ≤ A(y; 2N) + 2 κ_h - κ_f + 2 log ⟨exp (E_h - ⟨E_h⟩)⟩ + 6 (∑ C i) (exp (43 a) - 1)`.
    No sign of the terms is asked. -/
theorem comparison_step_le_of_twoSlice_terms {d : ℕ} (R : ContUnitaryRep G d) {y y' : ℝ}
    (hy : 0 ≤ y) (hy' : 0 ≤ y') (N : ℕ) [NeZero N] [NeZero (2 * N)] [NeZero (2 * (2 * N))]
    {a : ℝ} (ha : swapDefect4D G (charPlaq G R) y N ≤ a) (ha40 : a ≤ 1 / 40)
    {Ph : (Link4D (cons4 (2 * N) (slice4 N)) → G) → ℝ}
    {Pf : (Link4D (cons4 (2 * (2 * N)) (slice4 N)) → G) → ℝ}
    (hIh : ∫ V, Ph V ∂(linkHaar4D G (cons4 (2 * N) (slice4 N))) =
      wilsonPartition4D G (charPlaq G R) y' (boxHalf4D (2 * (2 * N))))
    (hIf : ∫ V, Pf V ∂(linkHaar4D G (cons4 (2 * (2 * N)) (slice4 N))) =
      wilsonPartition4D G (charPlaq G R) y' (boxFull4D (2 * (2 * N))))
    {ι : Type*} (S : Finset ι)
    (Φ : ι → (Link3D (slice4 N) → G) → (Link3D (slice4 N) → G) → ℝ)
    (hΦ : ∀ i ∈ S, Continuous
      (fun x : (Link3D (slice4 N) → G) × (Link3D (slice4 N) → G) ↦ Φ i x.1 x.2))
    (hΦl : ∀ i ∈ S, ∀ (g : Site3D (slice4 N) → G) (Va Vb : Link3D (slice4 N) → G),
      Φ i (gauge3D g Va) Vb = Φ i Va Vb)
    (hΦr : ∀ i ∈ S, ∀ (g : Site3D (slice4 N) → G) (Va Vb : Link3D (slice4 N) → G),
      Φ i Va (gauge3D g Vb) = Φ i Va Vb)
    (C : ι → ℝ) (hC : ∀ i ∈ S, ∀ Va Vb : Link3D (slice4 N) → G, |Φ i Va Vb| ≤ C i)
    (n : ι → ℕ) (hn : ∀ i ∈ S, n i + 1 ≤ N)
    (p p' : ι → ZMod (2 * (2 * N))) (q : ι → ZMod (2 * N)) {κh κf : ℝ}
    (hup : ∀ V, Ph V ≤ Real.exp (κh + ∑ i ∈ S, pairAt (Φ i) (n i) (q i) V) *
      wilsonBoltzmann4D (charPlaq G R) y V)
    (hlo : ∀ V, Real.exp (κf + ∑ i ∈ S,
        (pairAt (Φ i) (n i) (p i) V + pairAt (Φ i) (n i) (p' i) V)) *
      wilsonBoltzmann4D (charPlaq G R) y V ≤ Pf V) :
    swapDefect4D G (charPlaq G R) y' (2 * (2 * N)) ≤
      swapDefect4D G (charPlaq G R) y (2 * N) +
        (2 * κh - κf +
          2 * Real.log (ymExpect4D G (charPlaq G R) y (cons4 (2 * N) (slice4 N))
            (fun V ↦ Real.exp ((∑ i ∈ S, pairAt (Φ i) (n i) (q i) V) -
              ymExpect4D G (charPlaq G R) y (cons4 (2 * N) (slice4 N))
                (fun W ↦ ∑ i ∈ S, pairAt (Φ i) (n i) (q i) W)))) +
          6 * ((∑ i ∈ S, C i) * (Real.exp (43 * a) - 1))) := by
  have hs : Continuous (charPlaq G R) := continuous_charPlaq G R
  have hcq : ∀ i ∈ S, Continuous (pairAt (L := 2 * N) (Φ i) (n i) (q i)) := fun i hi ↦
    continuous_pairAt (hΦ i hi) (n i) (q i)
  have hcp : ∀ i ∈ S, Continuous (pairAt (L := 2 * (2 * N)) (Φ i) (n i) (p i)) := fun i hi ↦
    continuous_pairAt (hΦ i hi) (n i) (p i)
  have hcp' : ∀ i ∈ S, Continuous (pairAt (L := 2 * (2 * N)) (Φ i) (n i) (p' i)) :=
    fun i hi ↦ continuous_pairAt (hΦ i hi) (n i) (p' i)
  have hEh : Continuous fun V : Link4D (cons4 (2 * N) (slice4 N)) → G ↦
      ∑ i ∈ S, pairAt (Φ i) (n i) (q i) V := continuous_finsetSum S hcq
  have hEf : Continuous fun V : Link4D (cons4 (2 * (2 * N)) (slice4 N)) → G ↦
      ∑ i ∈ S, (pairAt (Φ i) (n i) (p i) V + pairAt (Φ i) (n i) (p' i) V) :=
    continuous_finsetSum S fun i hi ↦ (hcp i hi).add (hcp' i hi)
  have h := comparison_step_le_of_energy_bounds G R hy hy' N hIh hIf hEh hEf hup hlo
  -- the two means of the energies, term by term
  have hmh : ymExpect4D G (charPlaq G R) y (cons4 (2 * N) (slice4 N))
        (fun V ↦ ∑ i ∈ S, pairAt (Φ i) (n i) (q i) V) =
      ∑ i ∈ S, ymExpect4D G (charPlaq G R) y (cons4 (2 * N) (slice4 N))
        (pairAt (Φ i) (n i) (q i)) :=
    Aperanton.Peristrophe.ymExpect4D_sum hs y S (fun i ↦ pairAt (Φ i) (n i) (q i)) hcq
  have hmf : ymExpect4D G (charPlaq G R) y (cons4 (2 * (2 * N)) (slice4 N))
        (fun V ↦ ∑ i ∈ S, (pairAt (Φ i) (n i) (p i) V + pairAt (Φ i) (n i) (p' i) V)) =
      ∑ i ∈ S, (ymExpect4D G (charPlaq G R) y (cons4 (2 * (2 * N)) (slice4 N))
          (pairAt (Φ i) (n i) (p i)) +
        ymExpect4D G (charPlaq G R) y (cons4 (2 * (2 * N)) (slice4 N))
          (pairAt (Φ i) (n i) (p' i))) := by
    rw [Aperanton.Peristrophe.ymExpect4D_sum hs y S
      (fun i (V : Link4D (cons4 (2 * (2 * N)) (slice4 N)) → G) ↦
        pairAt (Φ i) (n i) (p i) V + pairAt (Φ i) (n i) (p' i) V)
      fun i hi ↦ (hcp i hi).add (hcp' i hi)]
    exact Finset.sum_congr rfl fun i hi ↦
      ymExpect4D_add G hs y (cons4 (2 * (2 * N)) (slice4 N)) (hcp i hi) (hcp' i hi)
  have hfam := box_twoSliceFn_family_mean_shift_of_le G R hy N ha ha40 S Φ hΦ hΦl hΦr C hC n
    hn p p' q
  have hsum : ∑ i ∈ S, (ymExpect4D G (charPlaq G R) y (cons4 (2 * (2 * N)) (slice4 N))
            (pairAt (Φ i) (n i) (p i)) +
          ymExpect4D G (charPlaq G R) y (cons4 (2 * (2 * N)) (slice4 N))
            (pairAt (Φ i) (n i) (p' i)) -
          2 * ymExpect4D G (charPlaq G R) y (cons4 (2 * N) (slice4 N))
            (pairAt (Φ i) (n i) (q i))) =
      ∑ i ∈ S, (ymExpect4D G (charPlaq G R) y (cons4 (2 * (2 * N)) (slice4 N))
          (pairAt (Φ i) (n i) (p i)) +
        ymExpect4D G (charPlaq G R) y (cons4 (2 * (2 * N)) (slice4 N))
          (pairAt (Φ i) (n i) (p' i))) -
      2 * ∑ i ∈ S, ymExpect4D G (charPlaq G R) y (cons4 (2 * N) (slice4 N))
        (pairAt (Φ i) (n i) (q i)) := by
    rw [Finset.sum_sub_distrib, Finset.mul_sum]
  have hlow := (abs_le.mp hfam).1
  linarith [h, hmh, hmf, hlow, hsum]

end Step

/-! ## Part 2. The walk at a depth with two readings of the colder box -/

section Carrier

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **Cold boxes at unbounded couplings from the step asked at a depth, with the readings of
    the colder box at two sides.** For a gauge carrier: from a side `M₀ > 0` cold on a base
    window `[β_floor, β_IR]`, one shift `Δ > 0` and any function `J` of the side: if at every
    coupling `β_f ≥ β_IR` and every side `N ≥ 32 M₀` the box of the side `2 (2 (2 ^ J N · N))` is
    at most `1 / 45` at `β_f` whenever, at every coupling of `[β_floor, β_f - Δ]`, the box of the
    side `2 ^ J N · N` is at most `deepBar (J N)` and the box of the side `2 (2 ^ J N · N)` is at
    most `deepBar (J N + 1)`, then cold boxes exist at unbounded couplings. -/
theorem unboundedCold_of_step_below_two_deep_cold_couplings {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d) (J : ℕ → ℕ)
    {M₀ : ℕ} {β_floor β_IR Δ : ℝ} (hM₀ : 0 < M₀) (hΔ : 0 < Δ)
    (hbase : ∀ γ : ℝ, β_floor ≤ γ → γ ≤ β_IR →
      swapDefect4D G C.wilsonPlaq γ M₀ ≤ 1 / 80)
    (hstep : ∀ (β_f : ℝ) (N : ℕ), 32 * M₀ ≤ N → β_IR ≤ β_f →
      (∀ γ : ℝ, β_floor ≤ γ → γ ≤ β_f - Δ →
        swapDefect4D G C.wilsonPlaq γ (2 ^ J N * N) ≤ deepBar (J N) ∧
          swapDefect4D G C.wilsonPlaq γ (2 * (2 ^ J N * N)) ≤ deepBar (J N + 1)) →
      swapDefect4D G C.wilsonPlaq β_f (2 * (2 * (2 ^ J N * N))) ≤ 1 / 45) :
    UnboundedCold (swapDefect4D G C.wilsonPlaq) := by
  have hplaq : C.wilsonPlaq = charPlaq G C.rep := rfl
  have hbase_far : ∀ {γ : ℝ}, β_floor ≤ γ → γ ≤ β_IR → ∀ (N : ℕ), 32 * M₀ ≤ N →
      swapDefect4D G C.wilsonPlaq γ N ≤ 1 / 700 := fun hlo hhi N hN ↦
    (carrier_far C _ hM₀ (hbase _ hlo hhi) hN).2
  have h32_pos : 0 < 32 * M₀ := Nat.mul_pos (by decide) hM₀
  have hind : ∀ (n : ℕ) {β : ℝ}, β_floor ≤ β → β ≤ β_IR + (n : ℝ) * Δ →
      swapDefect4D G C.wilsonPlaq β (deepSide J M₀ n) ≤ 1 / 80 := by
    intro n
    induction n with
    | zero =>
      intro β hlo hhi
      simp only [Nat.cast_zero, zero_mul, add_zero] at hhi
      have h700 := hbase_far hlo hhi (32 * M₀) le_rfl
      simp only [deepSide]
      linarith
    | succ m ih =>
      intro β hlo hhi
      by_cases hIR : β ≤ β_IR
      · have h700 := hbase_far hlo hIR (deepSide J M₀ (m + 1)) (le_deepSide J M₀ (m + 1))
        linarith
      · have hside_pos : 0 < deepSide J M₀ m := lt_of_lt_of_le h32_pos (le_deepSide J M₀ m)
        have hN'_ge : 32 * M₀ ≤ 32 * deepSide J M₀ m :=
          (le_deepSide J M₀ m).trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 32))
        have hIR_le : β_IR ≤ β := (not_le.mp hIR).le
        have h45 : swapDefect4D G C.wilsonPlaq β
            (2 * (2 * (2 ^ J (32 * deepSide J M₀ m) * (32 * deepSide J M₀ m)))) ≤ 1 / 45 := by
          refine hstep β (32 * deepSide J M₀ m) hN'_ge hIR_le fun γ hγ1 hγ2 ↦ ?_
          have hc : swapDefect4D G C.wilsonPlaq γ (deepSide J M₀ m) ≤ 1 / 80 := by
            refine ih hγ1 ?_
            push_cast at hhi
            linarith
          have h700 := (carrier_far C γ hside_pos hc le_rfl).2
          rw [hplaq] at h700 ⊢
          have hdeep0 := swapDefect4D_deep C.rep γ (32 * deepSide J M₀ m) h700
            (J (32 * deepSide J M₀ m))
          have hdeep := swapDefect4D_deep C.rep γ (32 * deepSide J M₀ m) h700
            (J (32 * deepSide J M₀ m) + 1)
          have e : 2 ^ (J (32 * deepSide J M₀ m) + 1) * (32 * deepSide J M₀ m) =
              2 * (2 ^ J (32 * deepSide J M₀ m) * (32 * deepSide J M₀ m)) := by ring
          rw [e] at hdeep
          exact ⟨hdeep0, hdeep⟩
        rw [hplaq] at h45
        have h16 := swapDefect4D_sixteen_le_cold_of_le_one_fortyfifth G C.rep β _ h45
        simp only [deepSide]
        rwa [← hplaq] at h16
  intro B
  obtain ⟨n, hn⟩ := exists_nat_ge (max 0 ((max B β_floor - β_IR) / Δ))
  have hdiv : (max B β_floor - β_IR) / Δ ≤ (n : ℝ) := (le_max_right _ _).trans hn
  have hβ_le : max B β_floor ≤ β_IR + (n : ℝ) * Δ := by
    have hm := (div_le_iff₀ hΔ).mp hdiv
    linarith
  exact ⟨max B β_floor, le_max_left B β_floor, deepSide J M₀ n,
    lt_of_lt_of_le h32_pos (le_deepSide J M₀ n), hind n (le_max_right B β_floor) hβ_le⟩

end Carrier

/-! ## Part 3. Every compact connected simple Lie group, and the step as one statement -/

section Simple

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **Cold boxes at unbounded couplings of every compact connected simple Lie group from the
    step asked at a depth with two readings, at one colder coupling.** With the proved cold
    window `[0, dobrushinColdCeiling d]` at the side `13728`, one shift `Δ > 0` and any function
    `J` of the side: if every coupling `β_f ≥ dobrushinColdCeiling d` and every side
    `N ≥ 32 · 13728` admit a coupling `β_c` of `[0, β_f - Δ]` for which the box of the side
    `2 (2 (2 ^ J N · N))` at `β_f` is at most `1 / 45` whenever at `β_c` the box of the side
    `2 ^ J N · N` is at most `deepBar (J N)` and the box of the side `2 (2 ^ J N · N)` is at most
    `deepBar (J N + 1)`, then cold boxes exist at unbounded couplings. -/
theorem simple_unboundedCold_of_two_deep_step_below
    (L : IsCompactConnectedSimpleLieGroup G) (J : ℕ → ℕ) {Δ : ℝ} (hΔ : 0 < Δ)
    (hstep : ∀ (β_f : ℝ) (N : ℕ), 32 * 13728 ≤ N → dobrushinColdCeiling L.repDim ≤ β_f →
      ∃ β_c : ℝ, 0 ≤ β_c ∧ β_c ≤ β_f - Δ ∧
        (swapDefect4D G L.carrier.wilsonPlaq β_c (2 ^ J N * N) ≤ deepBar (J N) →
          swapDefect4D G L.carrier.wilsonPlaq β_c (2 * (2 ^ J N * N)) ≤ deepBar (J N + 1) →
          swapDefect4D G L.carrier.wilsonPlaq β_f (2 * (2 * (2 ^ J N * N))) ≤ 1 / 45)) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) := by
  refine unboundedCold_of_step_below_two_deep_cold_couplings L.carrier J (M₀ := 13728)
    (β_floor := 0) (β_IR := dobrushinColdCeiling L.repDim) (by norm_num) hΔ
    (fun γ hγ hγ' ↦ ((simple_dobrushin_cold_window G L).2.1 hγ hγ').2 le_rfl) ?_
  intro β_f N hN hβ hwin
  obtain ⟨β_c, h1, h2, h3⟩ := hstep β_f N hN hβ
  exact h3 (hwin β_c h1 h2).1 (hwin β_c h1 h2).2

/-- **The step from terms on two slices, as one statement.** At the half side `K`, on the boxes
    `cons4 (2K) (slice4 K)` and `cons4 (4K) (slice4 K)`: there are functions `P_h`, `P_f` with
    the totals of the two boxes of the side `4K` at `y'`, finitely many continuous functions
    `Φ i` of two slices, gauge invariant in each, with `|Φ i| ≤ C i`, read on two slices
    `n i + 1 ≤ K` stops apart at the places `q i` of the half box and `p i`, `p' i` of the full
    box, and constants `κ_h`, `κ_f` with

    `P_h ≤ exp (κ_h + ∑ Φ i (q i)) W`,
    `exp (κ_f + ∑ (Φ i (p i) + Φ i (p' i))) W ≤ P_f`

    at every configuration, `W` Wilson's weight at `y`, and

    `2 κ_h - κ_f + 2 log ⟨exp (E_h - ⟨E_h⟩)⟩ + (∑ C i) σ ≤ δ`,

    `E_h = ∑ Φ i (q i)`, the means under Wilson's measure of the half box at `y`. -/
def TwoSliceTermStep {d : ℕ} (R : ContUnitaryRep G d) (y y' σ δ : ℝ) (K : ℕ) [NeZero K]
    [NeZero (2 * K)] [NeZero (2 * (2 * K))] : Prop :=
  ∃ (Ph : (Link4D (cons4 (2 * K) (slice4 K)) → G) → ℝ)
    (Pf : (Link4D (cons4 (2 * (2 * K)) (slice4 K)) → G) → ℝ)
    (ι : Type) (S : Finset ι)
    (Φ : ι → (Link3D (slice4 K) → G) → (Link3D (slice4 K) → G) → ℝ) (C : ι → ℝ)
    (n : ι → ℕ) (p p' : ι → ZMod (2 * (2 * K))) (q : ι → ZMod (2 * K)) (κh κf : ℝ),
    (∫ V, Ph V ∂(linkHaar4D G (cons4 (2 * K) (slice4 K))) =
      wilsonPartition4D G (charPlaq G R) y' (boxHalf4D (2 * (2 * K)))) ∧
    (∫ V, Pf V ∂(linkHaar4D G (cons4 (2 * (2 * K)) (slice4 K))) =
      wilsonPartition4D G (charPlaq G R) y' (boxFull4D (2 * (2 * K)))) ∧
    (∀ i ∈ S, Continuous
      (fun x : (Link3D (slice4 K) → G) × (Link3D (slice4 K) → G) ↦ Φ i x.1 x.2)) ∧
    (∀ i ∈ S, ∀ (g : Site3D (slice4 K) → G) (Va Vb : Link3D (slice4 K) → G),
      Φ i (gauge3D g Va) Vb = Φ i Va Vb) ∧
    (∀ i ∈ S, ∀ (g : Site3D (slice4 K) → G) (Va Vb : Link3D (slice4 K) → G),
      Φ i Va (gauge3D g Vb) = Φ i Va Vb) ∧
    (∀ i ∈ S, ∀ Va Vb : Link3D (slice4 K) → G, |Φ i Va Vb| ≤ C i) ∧
    (∀ i ∈ S, n i + 1 ≤ K) ∧
    (∀ V, Ph V ≤ Real.exp (κh + ∑ i ∈ S, pairAt (Φ i) (n i) (q i) V) *
      wilsonBoltzmann4D (charPlaq G R) y V) ∧
    (∀ V, Real.exp (κf + ∑ i ∈ S,
        (pairAt (Φ i) (n i) (p i) V + pairAt (Φ i) (n i) (p' i) V)) *
      wilsonBoltzmann4D (charPlaq G R) y V ≤ Pf V) ∧
    2 * κh - κf +
        2 * Real.log (ymExpect4D G (charPlaq G R) y (cons4 (2 * K) (slice4 K))
          (fun V ↦ Real.exp ((∑ i ∈ S, pairAt (Φ i) (n i) (q i) V) -
            ymExpect4D G (charPlaq G R) y (cons4 (2 * K) (slice4 K))
              (fun W ↦ ∑ i ∈ S, pairAt (Φ i) (n i) (q i) W)))) +
        (∑ i ∈ S, C i) * σ ≤ δ

/-- **The step from terms on two slices gives the comparison of the doubled side.** Where the
    box of the side `K` at `y` reads at most `a ≤ 1/40` and `6 (exp (43 a) - 1) ≤ σ`, the step
    with the factor `σ` and the budget `δ` gives `A(y'; 4K) ≤ A(y; 2K) + δ`. -/
theorem swapDefect4D_le_of_twoSliceTermStep {d : ℕ} (R : ContUnitaryRep G d)
    {y y' σ δ a : ℝ} (hy : 0 ≤ y) (hy' : 0 ≤ y') (K : ℕ) [NeZero K] [NeZero (2 * K)]
    [NeZero (2 * (2 * K))] (ha : swapDefect4D G (charPlaq G R) y K ≤ a) (ha40 : a ≤ 1 / 40)
    (hσ : 6 * (Real.exp (43 * a) - 1) ≤ σ) (h : TwoSliceTermStep R y y' σ δ K) :
    swapDefect4D G (charPlaq G R) y' (2 * (2 * K)) ≤
      swapDefect4D G (charPlaq G R) y (2 * K) + δ := by
  obtain ⟨Ph, Pf, ι, S, Φ, C, n, p, p', q, κh, κf, hIh, hIf, hΦ, hΦl, hΦr, hC, hn, hup, hlo,
    hbud⟩ := h
  have hw := comparison_step_le_of_twoSlice_terms G R hy hy' K ha ha40 hIh hIf S Φ hΦ hΦl hΦr
    C hC n hn p p' q hup hlo
  have hc0 : 0 ≤ ∑ i ∈ S, C i := Finset.sum_nonneg fun i hi ↦
    (abs_nonneg _).trans (hC i hi (fun _ ↦ 1) (fun _ ↦ 1))
  have hfirst := mul_le_mul_of_nonneg_left hσ hc0
  linarith

/-- **The gap along the last cold couplings, their divergence and cold boxes at unbounded
    couplings from the step from terms on two slices, asked where the colder boxes are deep
    cold.** Let `(G, L)` be a compact connected simple Lie group, `M > 0` a base side,
    `a_UV > 0` a spacing, `Δ > 0` a shift and `J` any function of the side. Suppose that for
    every coupling `β_f ≥ dobrushinColdCeiling d` and every side `N ≥ 32 · 13728` there is a
    colder coupling `β_c` of `[0, β_f - Δ]` such that, where the boxes of the sides
    `K = 2 ^ J N · N` and `2K` at `β_c` read at most `deepBar (J N)` and `deepBar (J N + 1)`, the
    step from terms on two slices holds at the half side `K` with the factor
    `516 deepBar (J N)` and the budget `1 / 45 - deepBar (J N + 1)`, that is

    `2 κ_h - κ_f + 2 log ⟨exp (E_h - ⟨E_h⟩)⟩ + 516 (∑ C i) deepBar (J N) + deepBar (J N + 1)`

    is at most `1 / 45`. Then cold boxes exist at unbounded couplings, the datum of the
    time-slice fields along the last cold couplings of the base has the mass gap
    `(13 / 80) / (M a_UV)`, and the last cold couplings tend to infinity. The sum of the
    suprema of the terms enters only times
    `deepBar (J N) = (68 / 700) ^ (2 ^ J N) / 68`. -/
theorem simple_gap_along_lastCold_and_tendsto_of_twoSliceTermStep_where_cold_at_a_depth
    (L : IsCompactConnectedSimpleLieGroup G) (M : ℕ) [NeZero M]
    {a_UV : ℝ} (ha : 0 < a_UV) {Δ : ℝ} (hΔ : 0 < Δ) (J : ℕ → ℕ)
    (hstep : ∀ (β_f : ℝ) (N : ℕ) [NeZero (2 ^ J N * N)] [NeZero (2 * (2 ^ J N * N))]
        [NeZero (2 * (2 * (2 ^ J N * N)))],
      32 * 13728 ≤ N → dobrushinColdCeiling L.repDim ≤ β_f →
      ∃ β_c : ℝ, 0 ≤ β_c ∧ β_c ≤ β_f - Δ ∧
        (swapDefect4D G L.carrier.wilsonPlaq β_c (2 ^ J N * N) ≤ deepBar (J N) →
          swapDefect4D G L.carrier.wilsonPlaq β_c (2 * (2 ^ J N * N)) ≤ deepBar (J N + 1) →
          TwoSliceTermStep L.carrier.rep β_c β_f (516 * deepBar (J N))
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
    have hw := swapDefect4D_le_of_twoSliceTermStep L.carrier.rep h1 hy' (2 ^ J N * N) hcoldK
      (by linarith) hσ hT
    linarith
  exact ⟨hunb, general_slice_gap_along_lastCold L M ha,
    (unboundedCold_iff_tendsto_lastColdScheduleOf G L (NeZero.pos M)).mp hunb⟩

/-- **The same with the step asked at every pair.** The hypothesis of the statement before
    without its two premises on the colder boxes. -/
theorem simple_gap_along_lastCold_and_tendsto_of_twoSliceTermStep_at_a_depth
    (L : IsCompactConnectedSimpleLieGroup G) (M : ℕ) [NeZero M]
    {a_UV : ℝ} (ha : 0 < a_UV) {Δ : ℝ} (hΔ : 0 < Δ) (J : ℕ → ℕ)
    (hstep : ∀ (β_f : ℝ) (N : ℕ) [NeZero (2 ^ J N * N)] [NeZero (2 * (2 ^ J N * N))]
        [NeZero (2 * (2 * (2 ^ J N * N)))],
      32 * 13728 ≤ N → dobrushinColdCeiling L.repDim ≤ β_f →
      ∃ β_c : ℝ, 0 ≤ β_c ∧ β_c ≤ β_f - Δ ∧
        TwoSliceTermStep L.carrier.rep β_c β_f (516 * deepBar (J N))
          (1 / 45 - deepBar (J N + 1)) (2 ^ J N * N)) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) ∧
      Aperanton.W4Bridge.OSHasMassGap
        (Aperanton.SliceFieldState4D.sliceScheme (carrierRangeGaugeCarrier L)
          (lastColdScheduleOf G L M) M ha).datum.toOSData
        ((13 / 80 : ℝ) / ((M : ℝ) * a_UV)) ∧
      Tendsto (lastColdScheduleOf G L M) atTop atTop :=
  simple_gap_along_lastCold_and_tendsto_of_twoSliceTermStep_where_cold_at_a_depth L M ha hΔ J
    fun β_f N _ _ _ hN hβ ↦ by
      obtain ⟨β_c, h1, h2, hS⟩ := hstep β_f N hN hβ
      exact ⟨β_c, h1, h2, fun _ _ ↦ hS⟩

end Simple

end

end Aperanton.StepOfTheComparisonFromTermsOnTwoSlicesWithTheFirstOrderPartPaid4D
