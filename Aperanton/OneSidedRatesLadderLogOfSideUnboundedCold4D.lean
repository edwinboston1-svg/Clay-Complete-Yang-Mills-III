/-
  Aperanton/OneSidedRatesLadderLogOfSideUnboundedCold4D.lean -- THE LADDER FORM OF THE ONE-SIDED
  RATES: ONE SCHEDULE, ONE SLICE PER STEP, AND A CONSTANT THAT MAY GROW LIKE THE LOGARITHM OF THE
  SIDE (LD1 TO LD4).

  The page: the pair-tensor page (s4/pinbox/PAIR_TENSOR_2026-12-05.md of the nullcone folder),
  section 30 (staked before the first compile of this module, commit 4a324e4c8c).

  (UNB) IS NOT PROVED.  (A) IS NOT PROVED.  Nothing here proves either: LD1 to LD4 are welds.

  WHY.  The window form of root 811 (`OneSidedRatesWindowHyp`) asks ONE constant for every cold
  coupling of a window.  The walk does not use that.  At its step `j` it uses the rates on ONE
  slice, of the side `16 S j`, over ONE stretch `[βs j, βs (j + 1)]`, and the rung asks only
  `2 γs j (βs (j + 1) - βs j) ≤ 1`.  So the constant may grow with the side, as long as the
  schedule still goes to infinity.  With `γs j = c (j + 1)` (a constant times the logarithm of
  the side `16 · 32 ^ j`) the steps are the harmonic series.

    LD1 `cold_of_oneSided_rates_ladder`.
    LD2 `unboundedCold_of_oneSided_rates_ladder`.
    LD3 `harmonicSchedule`, `harmonicSchedule_zero`, `harmonicSchedule_succ`,
        `tendsto_harmonicSchedule`.
    LD4 `unboundedCold_of_oneSided_rates_ladder_log`.

  WHAT THIS IS NOT.  No rate is proved on any lattice at any coupling.  The ladder form and the
  window form are two sufficient forms; neither is derived from the other here.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.OneSidedRatesWindowNoBudgetUnboundedCold4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option autoImplicit false

namespace Aperanton.OneSidedRatesLadderLogOfSideUnboundedCold4D

noncomputable section

open Filter Topology Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.TraceRung Aperanton.UnboundedCold
open Aperanton.OneSidedRayleighRatesUnboundedCold4D
open Aperanton.OneSidedRatesWindowNoBudgetUnboundedCold4D

/-! ## Part 1. LD1, LD2: the ladder -/

/-- **LD1 (`cold_of_oneSided_rates_ladder`).** Along a schedule `βs` that starts at a positive
    coupling and does not fall, with sides `S (j + 1) = 32 * S j` and a cold box of the side `S 0`
    at `βs 0`: if at every step `j` the one-sided rates with the constant `γs j` hold on the slice
    of the side `16 * S j` at every coupling of `[βs j, βs (j + 1)]` (at every large truncation;
    asked only when the box of that side is under `aW 4` at `βs j`), and
    `2 γs j (βs (j + 1) - βs j) ≤ 1`, then the box of the side `S j` is cold at `βs j` for every
    `j`.  One slice per step; the constant may depend on the step. -/
theorem cold_of_oneSided_rates_ladder (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) (βs γs : ℕ → ℝ) (S : ℕ → ℕ)
    (hS0 : 0 < S 0) (hS : ∀ j, S (j + 1) = 32 * S j)
    (hβ0 : 0 < βs 0) (hmono : ∀ j, βs j ≤ βs (j + 1))
    (hγδ : ∀ j, 2 * (γs j * (βs (j + 1) - βs j)) ≤ 1)
    (hanchor : swapDefect4D G C.wilsonPlaq (βs 0) (S 0) ≤ 1 / 80)
    (hrates : ∀ j : ℕ, ∀ [NeZero (16 * S j)],
      swapDefect4D G C.wilsonPlaq (βs j) (16 * S j) ≤ W9Walk.aW 4 →
      ∀ᶠ K : ℕ in atTop, ∀ β ∈ Set.Icc (βs j) (βs (j + 1)),
        GramSliceOneSidedRates G (slice4 (16 * S j)) C.rep β K (γs j)) :
    ∀ j : ℕ, swapDefect4D G C.wilsonPlaq (βs j) (S j) ≤ 1 / 80 := by
  have hpos : ∀ j : ℕ, 0 < βs j := fun j ↦ by
    induction j with
    | zero => exact hβ0
    | succ j ih => exact lt_of_lt_of_le ih (hmono j)
  have hSpos : ∀ j : ℕ, 0 < S j := fun j ↦ by
    induction j with
    | zero => exact hS0
    | succ j ih =>
      rw [hS j]
      exact Nat.mul_pos (by norm_num) ih
  intro j
  induction j with
  | zero => exact hanchor
  | succ j ih =>
    have hN : 0 < 16 * S j := Nat.mul_pos (by norm_num) (hSpos j)
    have : NeZero (16 * S j) := ⟨hN.ne'⟩
    have h16 : swapDefect4D G C.wilsonPlaq (βs j) (2 ^ 4 * S j) ≤ W9Walk.aW 4 :=
      W9Walk.lemma_W1 C.interfaceICrit_swapDefect4D (βs j) (S j) ih 4
    have e16 : (2 : ℕ) ^ 4 * S j = 16 * S j := by norm_num
    rw [e16] at h16
    have hδ : 0 ≤ βs (j + 1) - βs j := sub_nonneg.mpr (hmono j)
    have e1 : βs j + (βs (j + 1) - βs j) = βs (j + 1) := by ring
    have hr : ∀ᶠ K : ℕ in atTop, ∀ β ∈ Set.Icc (βs j) (βs j + (βs (j + 1) - βs j)),
        GramSliceOneSidedRates G (slice4 (16 * S j)) C.rep β K (γs j) := by
      rw [e1]
      exact hrates j h16
    have h3 : 3 ≤ 16 * S j :=
      le_trans (by norm_num : 3 ≤ 16 * 1) (Nat.mul_le_mul_left 16 (hSpos j))
    have h := cold_next_of_oneSided_rates G C (hpos j) hδ (hγδ j) (16 * S j) h3 h16 hr
    have e2 : 2 * (16 * S j) = S (j + 1) := by
      rw [hS j]
      ring
    rw [e1, e2] at h
    exact h

/-- **LD2 (`unboundedCold_of_oneSided_rates_ladder`).** If moreover the schedule goes to
    infinity: (UNB). -/
theorem unboundedCold_of_oneSided_rates_ladder (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) (βs γs : ℕ → ℝ) (S : ℕ → ℕ)
    (hS0 : 0 < S 0) (hS : ∀ j, S (j + 1) = 32 * S j)
    (hβ0 : 0 < βs 0) (hmono : ∀ j, βs j ≤ βs (j + 1))
    (htop : Tendsto βs atTop atTop)
    (hγδ : ∀ j, 2 * (γs j * (βs (j + 1) - βs j)) ≤ 1)
    (hanchor : swapDefect4D G C.wilsonPlaq (βs 0) (S 0) ≤ 1 / 80)
    (hrates : ∀ j : ℕ, ∀ [NeZero (16 * S j)],
      swapDefect4D G C.wilsonPlaq (βs j) (16 * S j) ≤ W9Walk.aW 4 →
      ∀ᶠ K : ℕ in atTop, ∀ β ∈ Set.Icc (βs j) (βs (j + 1)),
        GramSliceOneSidedRates G (slice4 (16 * S j)) C.rep β K (γs j)) :
    UnboundedCold (swapDefect4D G C.wilsonPlaq) := by
  have hSpos : ∀ j : ℕ, 0 < S j := fun j ↦ by
    induction j with
    | zero => exact hS0
    | succ j ih =>
      rw [hS j]
      exact Nat.mul_pos (by norm_num) ih
  intro B
  obtain ⟨J, hJ⟩ := (Filter.tendsto_atTop.mp htop B).exists
  exact ⟨βs J, hJ, S J, hSpos J,
    cold_of_oneSided_rates_ladder G C βs γs S hS0 hS hβ0 hmono hγδ hanchor hrates J⟩

/-! ## Part 2. LD3: the harmonic schedule -/

/-- **LD3 (`harmonicSchedule`).** The schedule `β₀ + (1 / (2 c)) ∑_{i < j} 1 / (i + 1)`: its
    step number `j` is `1 / (2 c (j + 1))`. -/
def harmonicSchedule (β₀ c : ℝ) (j : ℕ) : ℝ :=
  β₀ + 1 / (2 * c) * ∑ i ∈ Finset.range j, 1 / ((i : ℝ) + 1)

lemma harmonicSchedule_zero (β₀ c : ℝ) : harmonicSchedule β₀ c 0 = β₀ := by
  simp [harmonicSchedule]

lemma harmonicSchedule_succ (β₀ c : ℝ) (j : ℕ) :
    harmonicSchedule β₀ c (j + 1) - harmonicSchedule β₀ c j =
      1 / (2 * c) * (1 / ((j : ℝ) + 1)) := by
  unfold harmonicSchedule
  rw [Finset.sum_range_succ]
  ring

lemma tendsto_harmonicSchedule (β₀ : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (harmonicSchedule β₀ c) atTop atTop := by
  have h1 : Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1)) atTop atTop :=
    Real.tendsto_sum_range_one_div_nat_succ_atTop
  have h2 : Tendsto (fun n : ℕ ↦ 1 / (2 * c) * ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1))
      atTop atTop := h1.const_mul_atTop (by positivity)
  exact tendsto_atTop_add_const_left atTop β₀ h2

/-! ## Part 3. LD4: a constant times the logarithm of the side is enough -/

/-- **LD4 (`unboundedCold_of_oneSided_rates_ladder_log`).** (UNB) from the one-sided rates along
    the harmonic schedule from the coupling `1 / (430 d)`, with the constant `c (j + 1)` on the
    slice of the side `16 * 32 ^ j`: the constant grows like the logarithm of the side.  The
    anchor is the library's (the box of the side one is cold at `1 / (430 d)`). -/
theorem unboundedCold_of_oneSided_rates_ladder_log (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) {c : ℝ} (hc : 0 < c)
    (hrates : ∀ j : ℕ, ∀ [NeZero (16 * 32 ^ j)],
      swapDefect4D G C.wilsonPlaq (harmonicSchedule (1 / (430 * (d : ℝ))) c j) (16 * 32 ^ j) ≤
          W9Walk.aW 4 →
      ∀ᶠ K : ℕ in atTop,
        ∀ β ∈ Set.Icc (harmonicSchedule (1 / (430 * (d : ℝ))) c j)
            (harmonicSchedule (1 / (430 * (d : ℝ))) c (j + 1)),
          GramSliceOneSidedRates G (slice4 (16 * 32 ^ j)) C.rep β K (c * ((j : ℝ) + 1))) :
    UnboundedCold (swapDefect4D G C.wilsonPlaq) := by
  have hd : (0 : ℝ) < (d : ℝ) := by
    have := C.two_le_dim
    exact_mod_cast (by omega : 0 < d)
  have hstep : ∀ j : ℕ, harmonicSchedule (1 / (430 * (d : ℝ))) c (j + 1) -
      harmonicSchedule (1 / (430 * (d : ℝ))) c j = 1 / (2 * c) * (1 / ((j : ℝ) + 1)) :=
    harmonicSchedule_succ _ c
  refine unboundedCold_of_oneSided_rates_ladder G C (harmonicSchedule (1 / (430 * (d : ℝ))) c)
    (fun j ↦ c * ((j : ℝ) + 1)) (fun j ↦ 32 ^ j) (by norm_num) (fun j ↦ pow_succ' 32 j)
    ?_ ?_ (tendsto_harmonicSchedule _ hc) ?_ ?_ hrates
  · rw [harmonicSchedule_zero]
    positivity
  · intro j
    have h := hstep j
    have hnn : 0 ≤ 1 / (2 * c) * (1 / ((j : ℝ) + 1)) := by positivity
    linarith
  · intro j
    rw [hstep j]
    have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have e : 2 * (c * ((j : ℝ) + 1) * (1 / (2 * c) * (1 / ((j : ℝ) + 1)))) = 1 := by
      field_simp
    rw [e]
  · rw [harmonicSchedule_zero]
    have h := Aperanton.Psychrotes.carrier_cold_side_one C (le_refl (1 / (430 * (d : ℝ))))
    simpa using h

end

end Aperanton.OneSidedRatesLadderLogOfSideUnboundedCold4D
