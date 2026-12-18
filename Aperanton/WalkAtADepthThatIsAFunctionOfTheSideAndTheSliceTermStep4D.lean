/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.StepOfTheComparisonFromSliceTermsWithTheFirstOrderPartPaid4D

/-!
# The walk with the depth of the colder box a function of the side, and the step from slice
terms with no cap on the sum of their suprema

Namespace `Aperanton.WalkAtADepthThatIsAFunctionOfTheSideAndTheSliceTermStep4D`.

On the window of the walk of
`GapAlongTheLastColdCouplingsFromTwoBoundsOfTheCoarseWeightsAtAColderCoupling4D` the box of
the side `N` reads at most `1 / 700` at every colder coupling. The doubling law
`A(β; 2N) ≤ 68 A(β; N)²` then gives the box of the side `2^j N` at most

`deepBar j = (68 / 700) ^ (2 ^ j) / 68`,

doubly exponentially small in the depth `j`. This file lets the step of the walk be asked at a
depth that is any function `J` of the side, and so pays a first-order part of any size.

* `deepBar`, `deepBar_zero`, `deepBar_pos`, `deepBar_le`, `deepBar_succ`,
  `swapDefect4D_deep`: a box at most `1 / 700` gives the box of the side `2^j N` at most
  `deepBar j`; `deepBar_one`, `deepBar_four_lt`, `deepBar_six_lt`: `deepBar 1 = 68 / 490000`,
  `deepBar 4 < 10⁻¹⁸`, `deepBar 6 < 10⁻⁶⁶`.
* `deepSide`, `le_deepSide`, `unboundedCold_of_step_below_deep_cold_couplings`: THE WALK AT A
  DEPTH. For a gauge carrier, a side `M₀` cold on `[β_floor, β_IR]`, a shift `Δ > 0` and any
  `J : ℕ → ℕ`: if at every coupling `β_f ≥ β_IR` and every side `N ≥ 32 M₀` the box of the side
  `2 (2 (2^(J N) N))` is at most `1 / 45` at `β_f` whenever the box of the side
  `2 (2^(J N) N)` is at most `deepBar (J N + 1)` at every coupling of `[β_floor, β_f - Δ]`, then
  cold boxes exist at unbounded couplings.
* `simple_unboundedCold_of_deep_step_below`: the same for every compact connected simple Lie
  group, from the proved cold window, at one colder coupling.
* `SliceTermStep`, `swapDefect4D_le_of_sliceTermStep`: the two bounds of
  `comparison_step_le_of_slice_terms` at the side `2K`, with a factor `σ` for the first-order
  part and a budget `δ`: `2 κ_h - κ_f + 2 log ⟨exp (E_h - ⟨E_h⟩)⟩ + (∑ c i) σ ≤ δ`; where
  `2 (exp A(y; 2K) - 1) ≤ σ` it gives `A(y'; 4K) ≤ A(y; 2K) + δ`.
* `exp_sub_one_le_two_mul`: `exp x - 1 ≤ 2 x` on `[0, 1/2]`.
* `simple_gap_along_lastCold_and_tendsto_of_sliceTermStep_at_a_depth`: for every compact
  connected simple Lie group, cold boxes at unbounded couplings, the mass gap
  `(13 / 80) / (M a_UV)` along the last cold couplings and their divergence, from the step from
  slice terms at the half side `K = 2^(J N) N` with the factor `4 deepBar (J N + 1)` and the
  budget `1 / 45 - deepBar (J N + 1)`:

  `2 κ_h - κ_f + 2 log ⟨exp (E_h - ⟨E_h⟩)⟩ + (4 ∑ c i + 1) deepBar (J N + 1) ≤ 1 / 45`.

  The sum of the suprema of the slice terms enters only times `deepBar (J N + 1)`.
-/

set_option autoImplicit false

open Filter MeasureTheory

namespace Aperanton.WalkAtADepthThatIsAFunctionOfTheSideAndTheSliceTermStep4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimplyConnectedHeatKernelBridge4D
open Aperanton.UnboundedCold Aperanton.SwapDefectEnlargement
open Aperanton.OptimalFourDimSymBoxContraction4D
open Aperanton.TraceRung Aperanton.WilsonTimeSymmetries4D
open Aperanton.GapAlongTheLastColdCouplingsFromTwoBoundsOfTheCoarseWeightsAtAColderCoupling4D
open Aperanton.StepOfTheComparisonFromSliceTermsWithTheFirstOrderPartPaid4D

noncomputable section

/-! ## Part 0. The bar at a depth -/

/-- The bound of the comparison after `j` doublings from `1 / 700`. -/
def deepBar (j : ℕ) : ℝ := (68 / 700 : ℝ) ^ (2 ^ j) / 68

lemma deepBar_zero : deepBar 0 = 1 / 700 := by
  unfold deepBar
  norm_num

lemma deepBar_pos (j : ℕ) : 0 < deepBar j := by
  unfold deepBar
  positivity

lemma deepBar_le (j : ℕ) : deepBar j ≤ 1 / 700 := by
  unfold deepBar
  have h1 : (68 / 700 : ℝ) ^ (2 ^ j) ≤ (68 / 700 : ℝ) ^ 1 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) Nat.one_le_two_pow
  have h2 : (68 / 700 : ℝ) ^ (2 ^ j) / 68 ≤ (68 / 700 : ℝ) ^ 1 / 68 :=
    div_le_div_of_nonneg_right h1 (by norm_num)
  have h3 : (68 / 700 : ℝ) ^ 1 / 68 = 1 / 700 := by norm_num
  linarith

/-- One doubling carries the bar of the depth `j` to the bar of the depth `j + 1`. -/
lemma deepBar_succ (j : ℕ) : 68 * deepBar j ^ 2 = deepBar (j + 1) := by
  unfold deepBar
  rw [pow_succ 2 j, pow_mul]
  ring

/-- The bar at the depth `1` is `68 / 490000`. -/
lemma deepBar_one : deepBar 1 = 68 / 490000 := by
  unfold deepBar
  norm_num

/-- The bar at the depth `4` is below `10⁻¹⁸`. -/
lemma deepBar_four_lt : deepBar 4 < 1 / 10 ^ 18 := by
  unfold deepBar
  norm_num

/-- The bar at the depth `6` is below `10⁻⁶⁶`. -/
lemma deepBar_six_lt : deepBar 6 < 1 / 10 ^ 66 := by
  unfold deepBar
  norm_num

/-- `exp x - 1 ≤ 2 x` on `[0, 1/2]`. -/
lemma exp_sub_one_le_two_mul {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) :
    Real.exp x - 1 ≤ 2 * x := by
  have h := Real.add_one_le_exp (-x)
  rw [Real.exp_neg] at h
  have he : 0 < Real.exp x := Real.exp_pos _
  have h2 := mul_le_mul_of_nonneg_right h he.le
  rw [inv_mul_cancel₀ he.ne'] at h2
  have hx1 : 0 < 1 - x := by linarith
  have h3 : Real.exp x ≤ 1 / (1 - x) := by
    rw [le_div_iff₀ hx1]
    linarith
  have h4 : 1 / (1 - x) ≤ 1 + 2 * x := by
    rw [div_le_iff₀ hx1]
    nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]
  linarith

/-! ## Part 1. The walk at a depth -/

/-- The sides of the walk at the depth `J`: `32 M₀`, then sixteen times the side
    `2 (2 (2^(J N) N))` at `N` thirty-two times the side before. -/
def deepSide (J : ℕ → ℕ) (M₀ : ℕ) : ℕ → ℕ
  | 0 => 32 * M₀
  | n + 1 => 16 * (2 * (2 * (2 ^ J (32 * deepSide J M₀ n) * (32 * deepSide J M₀ n))))

/-- Every side of the walk is at least `32 M₀`. -/
theorem le_deepSide (J : ℕ → ℕ) (M₀ n : ℕ) : 32 * M₀ ≤ deepSide J M₀ n := by
  induction n with
  | zero => exact le_of_eq (by simp only [deepSide])
  | succ m ih =>
    simp only [deepSide]
    have h1 : deepSide J M₀ m ≤ 32 * deepSide J M₀ m :=
      Nat.le_mul_of_pos_left _ (by decide : 0 < 32)
    have h2 : 32 * deepSide J M₀ m ≤
        2 ^ J (32 * deepSide J M₀ m) * (32 * deepSide J M₀ m) :=
      Nat.le_mul_of_pos_left _ (pow_pos (by decide : 0 < 2) _)
    have h3 : ∀ x : ℕ, x ≤ 16 * (2 * (2 * x)) := fun x ↦ by omega
    exact ih.trans (h1.trans (h2.trans (h3 _)))

section Carrier

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **The comparison at a depth.** A box that is at most `1 / 700` gives the box of the side
    `2 ^ j N` at most `deepBar j`: the doubling law `j` times. -/
theorem swapDefect4D_deep {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (N : ℕ)
    (h : swapDefect4D G (charPlaq G R) β N ≤ 1 / 700) (j : ℕ) :
    swapDefect4D G (charPlaq G R) β (2 ^ j * N) ≤ deepBar j := by
  induction j with
  | zero =>
    rw [pow_zero, one_mul, deepBar_zero]
    exact h
  | succ j ih =>
    have IC := interfaceICrit_swapDefect4D_char G R
    have h80 : swapDefect4D G (charPlaq G R) β (2 ^ j * N) ≤ 1 / 80 :=
      ih.trans ((deepBar_le j).trans (by norm_num))
    have hd : swapDefect4D G (charPlaq G R) β (2 * (2 ^ j * N)) ≤
        68 * swapDefect4D G (charPlaq G R) β (2 ^ j * N) ^ 2 := IC.hdoub β (2 ^ j * N) h80
    have h0 : 0 ≤ swapDefect4D G (charPlaq G R) β (2 ^ j * N) := IC.hA_nonneg β (2 ^ j * N)
    have hsq : swapDefect4D G (charPlaq G R) β (2 ^ j * N) ^ 2 ≤ deepBar j ^ 2 :=
      pow_le_pow_left₀ h0 ih 2
    have e : 2 ^ (j + 1) * N = 2 * (2 ^ j * N) := by ring
    rw [e, ← deepBar_succ j]
    linarith

/-- **Cold boxes at unbounded couplings from the step asked at a depth of the colder box.** For
    a gauge carrier: from a side `M₀ > 0` cold on a base window `[β_floor, β_IR]`, one shift
    `Δ > 0` and any function `J` of the side: if at every coupling `β_f ≥ β_IR` and every side
    `N ≥ 32 M₀` the box of the side `2 (2 (2 ^ J N · N))` is at most `1 / 45` at `β_f` whenever
    the box of the side `2 (2 ^ J N · N)` is at most `deepBar (J N + 1)` at every coupling of
    `[β_floor, β_f - Δ]`, then cold boxes exist at unbounded couplings. -/
theorem unboundedCold_of_step_below_deep_cold_couplings {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d) (J : ℕ → ℕ)
    {M₀ : ℕ} {β_floor β_IR Δ : ℝ} (hM₀ : 0 < M₀) (hΔ : 0 < Δ)
    (hbase : ∀ γ : ℝ, β_floor ≤ γ → γ ≤ β_IR →
      swapDefect4D G C.wilsonPlaq γ M₀ ≤ 1 / 80)
    (hstep : ∀ (β_f : ℝ) (N : ℕ), 32 * M₀ ≤ N → β_IR ≤ β_f →
      (∀ γ : ℝ, β_floor ≤ γ → γ ≤ β_f - Δ →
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
          have hdeep := swapDefect4D_deep C.rep γ (32 * deepSide J M₀ m) h700
            (J (32 * deepSide J M₀ m) + 1)
          have e : 2 ^ (J (32 * deepSide J M₀ m) + 1) * (32 * deepSide J M₀ m) =
              2 * (2 ^ J (32 * deepSide J M₀ m) * (32 * deepSide J M₀ m)) := by ring
          rwa [e] at hdeep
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

/-! ## Part 2. Every compact connected simple Lie group, and the step from slice terms -/

section Simple

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **Cold boxes at unbounded couplings of every compact connected simple Lie group from the
    step asked at a depth, at one colder coupling.** With the proved cold window
    `[0, dobrushinColdCeiling d]` at the side `13728`, one shift `Δ > 0` and any function `J` of
    the side: if every coupling `β_f ≥ dobrushinColdCeiling d` and every side `N ≥ 32 · 13728`
    admit a coupling `β_c` of `[0, β_f - Δ]` for which the box of the side `2 (2 (2 ^ J N · N))`
    at `β_f` is at most `1 / 45` whenever the box of the side `2 (2 ^ J N · N)` at `β_c` is at
    most `deepBar (J N + 1)`, then cold boxes exist at unbounded couplings. -/
theorem simple_unboundedCold_of_deep_step_below
    (L : IsCompactConnectedSimpleLieGroup G) (J : ℕ → ℕ) {Δ : ℝ} (hΔ : 0 < Δ)
    (hstep : ∀ (β_f : ℝ) (N : ℕ), 32 * 13728 ≤ N → dobrushinColdCeiling L.repDim ≤ β_f →
      ∃ β_c : ℝ, 0 ≤ β_c ∧ β_c ≤ β_f - Δ ∧
        (swapDefect4D G L.carrier.wilsonPlaq β_c (2 * (2 ^ J N * N)) ≤ deepBar (J N + 1) →
          swapDefect4D G L.carrier.wilsonPlaq β_f (2 * (2 * (2 ^ J N * N))) ≤ 1 / 45)) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) := by
  refine unboundedCold_of_step_below_deep_cold_couplings L.carrier J (M₀ := 13728)
    (β_floor := 0) (β_IR := dobrushinColdCeiling L.repDim) (by norm_num) hΔ
    (fun γ hγ hγ' ↦ ((simple_dobrushin_cold_window G L).2.1 hγ hγ').2 le_rfl) ?_
  intro β_f N hN hβ hwin
  obtain ⟨β_c, h1, h2, h3⟩ := hstep β_f N hN hβ
  exact h3 (hwin β_c h1 h2)

/-- **The step from slice terms, as one statement.** At the half side `K`, on the boxes
    `cons4 (2K) (slice4 K)` and `cons4 (4K) (slice4 K)`: there are functions `P_h`, `P_f` with
    the totals of the two boxes of the side `4K` at `y'`, finitely many continuous
    gauge-invariant functions `o i` of one time slice with `0 ≤ o i ≤ c i`, slices `q i` of the
    half box and `p i`, `p' i` of the full box, and constants `κ_h`, `κ_f` with

    `P_h ≤ exp (κ_h + ∑ o i (slice q i)) W`,
    `exp (κ_f + ∑ (o i (slice p i) + o i (slice p' i))) W ≤ P_f`

    at every configuration, `W` Wilson's weight at `y`, and

    `2 κ_h - κ_f + 2 log ⟨exp (E_h - ⟨E_h⟩)⟩ + (∑ c i) σ ≤ δ`,

    `E_h = ∑ o i (slice q i)`, the means under Wilson's measure of the half box at `y`. -/
def SliceTermStep {d : ℕ} (R : ContUnitaryRep G d) (y y' σ δ : ℝ) (K : ℕ) [NeZero K]
    [NeZero (2 * K)] [NeZero (2 * (2 * K))] : Prop :=
  ∃ (Ph : (Link4D (cons4 (2 * K) (slice4 K)) → G) → ℝ)
    (Pf : (Link4D (cons4 (2 * (2 * K)) (slice4 K)) → G) → ℝ)
    (ι : Type) (S : Finset ι) (o : ι → (Link3D (slice4 K) → G) → ℝ) (c : ι → ℝ)
    (p p' : ι → ZMod (2 * (2 * K))) (q : ι → ZMod (2 * K)) (κh κf : ℝ),
    (∫ V, Ph V ∂(linkHaar4D G (cons4 (2 * K) (slice4 K))) =
      wilsonPartition4D G (charPlaq G R) y' (boxHalf4D (2 * (2 * K)))) ∧
    (∫ V, Pf V ∂(linkHaar4D G (cons4 (2 * (2 * K)) (slice4 K))) =
      wilsonPartition4D G (charPlaq G R) y' (boxFull4D (2 * (2 * K)))) ∧
    (∀ i ∈ S, Continuous (o i)) ∧
    (∀ i ∈ S, ∀ (g : Site3D (slice4 K) → G) (V : Link3D (slice4 K) → G),
      o i (gauge3D g V) = o i V) ∧
    (∀ i ∈ S, ∀ V, 0 ≤ o i V) ∧ (∀ i ∈ S, ∀ V, o i V ≤ c i) ∧
    (∀ V, Ph V ≤ Real.exp (κh + ∑ i ∈ S, o i (sliceAt (q i) V)) *
      wilsonBoltzmann4D (charPlaq G R) y V) ∧
    (∀ V, Real.exp (κf + ∑ i ∈ S, (o i (sliceAt (p i) V) + o i (sliceAt (p' i) V))) *
      wilsonBoltzmann4D (charPlaq G R) y V ≤ Pf V) ∧
    2 * κh - κf +
        2 * Real.log (ymExpect4D G (charPlaq G R) y (cons4 (2 * K) (slice4 K))
          (fun V ↦ Real.exp ((∑ i ∈ S, o i (sliceAt (q i) V)) -
            ymExpect4D G (charPlaq G R) y (cons4 (2 * K) (slice4 K))
              (fun W ↦ ∑ i ∈ S, o i (sliceAt (q i) W))))) +
        (∑ i ∈ S, c i) * σ ≤ δ

/-- **The step from slice terms gives the comparison of the doubled side.** Where
    `2 (exp A(y; 2K) - 1) ≤ σ`, the step with the factor `σ` and the budget `δ` gives
    `A(y'; 4K) ≤ A(y; 2K) + δ`. -/
theorem swapDefect4D_le_of_sliceTermStep {d : ℕ} (R : ContUnitaryRep G d) {y y' σ δ : ℝ}
    (hy : 0 ≤ y) (hy' : 0 ≤ y') (K : ℕ) [NeZero K] [NeZero (2 * K)] [NeZero (2 * (2 * K))]
    (hσ : 2 * (Real.exp (swapDefect4D G (charPlaq G R) y (2 * K)) - 1) ≤ σ)
    (h : SliceTermStep R y y' σ δ K) :
    swapDefect4D G (charPlaq G R) y' (2 * (2 * K)) ≤
      swapDefect4D G (charPlaq G R) y (2 * K) + δ := by
  obtain ⟨Ph, Pf, ι, S, o, c, p, p', q, κh, κf, hIh, hIf, ho, hog, ho0, hoc, hup, hlo, hbud⟩ := h
  have hw := comparison_step_le_of_slice_terms G R hy hy' K hIh hIf S o ho hog c ho0 hoc p p' q
    hup hlo
  have hc0 : 0 ≤ ∑ i ∈ S, c i := Finset.sum_nonneg fun i hi ↦
    (ho0 i hi (fun _ ↦ 1)).trans (hoc i hi (fun _ ↦ 1))
  have hfirst := mul_le_mul_of_nonneg_left hσ hc0
  linarith

/-- **The gap along the last cold couplings, their divergence and cold boxes at unbounded
    couplings from the step from slice terms at a depth.** Let `(G, L)` be a compact connected
    simple Lie group, `M > 0` a base side, `a_UV > 0` a spacing, `Δ > 0` a shift and `J` any
    function of the side. Suppose that for every coupling `β_f ≥ dobrushinColdCeiling d` and
    every side `N ≥ 32 · 13728` there is a colder coupling `β_c` of `[0, β_f - Δ]` with the step
    from slice terms at the half side `K = 2 ^ J N · N`, the factor `4 deepBar (J N + 1)` and
    the budget `1 / 45 - deepBar (J N + 1)`, that is

    `2 κ_h - κ_f + 2 log ⟨exp (E_h - ⟨E_h⟩)⟩ + (4 ∑ c i + 1) deepBar (J N + 1) ≤ 1 / 45`.

    Then cold boxes exist at unbounded couplings, the datum of the time-slice fields along the
    last cold couplings of the base has the mass gap `(13 / 80) / (M a_UV)`, and the last cold
    couplings tend to infinity. The sum of the suprema of the slice terms enters only times
    `deepBar (J N + 1) = (68 / 700) ^ (2 ^ (J N + 1)) / 68`. -/
theorem simple_gap_along_lastCold_and_tendsto_of_sliceTermStep_at_a_depth
    (L : IsCompactConnectedSimpleLieGroup G) (M : ℕ) [NeZero M]
    {a_UV : ℝ} (ha : 0 < a_UV) {Δ : ℝ} (hΔ : 0 < Δ) (J : ℕ → ℕ)
    (hstep : ∀ (β_f : ℝ) (N : ℕ) [NeZero (2 ^ J N * N)] [NeZero (2 * (2 ^ J N * N))]
        [NeZero (2 * (2 * (2 ^ J N * N)))],
      32 * 13728 ≤ N → dobrushinColdCeiling L.repDim ≤ β_f →
      ∃ β_c : ℝ, 0 ≤ β_c ∧ β_c ≤ β_f - Δ ∧
        SliceTermStep L.carrier.rep β_c β_f (4 * deepBar (J N + 1))
          (1 / 45 - deepBar (J N + 1)) (2 ^ J N * N)) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) ∧
      Aperanton.W4Bridge.OSHasMassGap
        (Aperanton.SliceFieldState4D.sliceScheme (carrierRangeGaugeCarrier L)
          (lastColdScheduleOf G L M) M ha).datum.toOSData
        ((13 / 80 : ℝ) / ((M : ℝ) * a_UV)) ∧
      Tendsto (lastColdScheduleOf G L M) atTop atTop := by
  have hunb : UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) := by
    refine simple_unboundedCold_of_deep_step_below L J hΔ ?_
    intro β_f N hN hβ
    have hK : 0 < 2 ^ J N * N := Nat.mul_pos (pow_pos (by decide : 0 < 2) _) (by omega)
    have i1 : NeZero (2 ^ J N * N) := ⟨hK.ne'⟩
    have i2 : NeZero (2 * (2 ^ J N * N)) := ⟨Nat.mul_ne_zero two_ne_zero hK.ne'⟩
    have i4 : NeZero (2 * (2 * (2 ^ J N * N))) :=
      ⟨Nat.mul_ne_zero two_ne_zero (Nat.mul_ne_zero two_ne_zero hK.ne')⟩
    obtain ⟨β_c, h1, h2, hS⟩ := hstep β_f N hN hβ
    refine ⟨β_c, h1, h2, fun hcold ↦ ?_⟩
    have hplaq : L.carrier.wilsonPlaq = charPlaq G L.carrier.rep := rfl
    rw [hplaq] at hcold ⊢
    have hy' : 0 ≤ β_f := by
      have h0 := (simple_dobrushin_cold_window G L).1
      linarith
    have hbar := deepBar_le (J N + 1)
    have hA0 : 0 ≤ swapDefect4D G (charPlaq G L.carrier.rep) β_c (2 * (2 ^ J N * N)) :=
      (interfaceICrit_swapDefect4D_char G L.carrier.rep).hA_nonneg β_c (2 * (2 ^ J N * N))
    have hx := exp_sub_one_le_two_mul hA0 (by linarith)
    have hσ : 2 * (Real.exp (swapDefect4D G (charPlaq G L.carrier.rep) β_c
        (2 * (2 ^ J N * N))) - 1) ≤ 4 * deepBar (J N + 1) := by linarith
    have hw := swapDefect4D_le_of_sliceTermStep L.carrier.rep h1 hy' (2 ^ J N * N) hσ hS
    linarith
  exact ⟨hunb, general_slice_gap_along_lastCold L M ha,
    (unboundedCold_iff_tendsto_lastColdScheduleOf G L (NeZero.pos M)).mp hunb⟩

end Simple

end

end Aperanton.WalkAtADepthThatIsAFunctionOfTheSideAndTheSliceTermStep4D
