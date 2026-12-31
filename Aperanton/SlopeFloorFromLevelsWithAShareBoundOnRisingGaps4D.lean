/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SlopeOfTheExactDefectFromTheTruncatedDefects4D
import Aperanton.GapFormOfTheSlopeWithTheHalfTimeTrace4D

/-!
# A floor of the slope from levels with a share bound on the gaps that rise
(`Aperanton.SlopeFloorFromLevelsWithAShareBoundOnRisingGaps4D`, `LSF1` to `LSF8`)

The matching form asks a positive lower bound of the slope of the box test near the last cold
coupling (the slope clause) and that the box test does not decrease there (the window clause).
In the level form the slope is `∑ 2 L (- m_i') x_i w_i`, `x_i = exp (- L m_i)` the excited
traces and `w_i` weights in `[1 / (1 + s) - s, 1]` when the excited trace is at most `s ≤ 1 / 2`.
A level that FALLS adds a nonnegative term; a level that RISES subtracts at most `2 L m_i' x_i`.
On the exact two-dimensional twin most gaps rise on the ordered side and carry a share of the
excited trace below `3e-8` (the bed `bed_gap_form`), so a clause that asks every gap to fall does
not apply there. Here the floor is stated with the mass of the rising rates:

`slope ≥ 2 L ((1 / (1 + s) - s) g x_{i₀} - Nr)`,

`g` a rate of fall of one level `i₀`, `Nr ≥ ∑ max (m_i', 0) x_i`. It is positive as soon as the
rising gaps carry a small enough share.

## What it binds

`excitedSpectralDefect`, `hasDerivAt_excitedSpectralDefect` of root 690;
`deriv_le_of_tendsto_of_increment_le`, `deriv_le_of_tendsto_of_deriv_le` of root 1140;
`polyAxis0Defect`, `tendsto_polyAxis0Defect`, `kernel_box_facts`, `slice4`, `charPlaq`,
`swapDefect4D`, `defectSlope`, `hasDerivAt_swapDefect4D`.

## What it proves

1. **`LSF1` (`weighted_rate_sum_ge`).** The inequality on finite sums.
2. **`LSF2` (`rising_mass_le_of_share`).** If the levels outside a finite set do not rise, the
   levels of the set rise at most at the rate `ρ`, and the set carries at most the excited trace
   `σ`, then `∑ max (m_i', 0) x_i ≤ ρ σ`.
3. **`LSF3` (`excitedSpectralDefect_deriv_ge_of_rising_mass`).** The derivative of a finite level
   defect is at least `2 L ((1 / (1 + s) - s) g x_{i₀} - Nr)`.
4. **`LSF4`, `LSF5` (`le_deriv_of_tendsto_of_increment_ge`, `le_deriv_of_tendsto_of_le_deriv`).**
   A lower bound of the increments, or of the derivatives, of approximants passes to the
   derivative of their pointwise limit.
5. **`LSF6` (`le_defectSlope_of_truncated_derivs`).** The slope of the exact swap defect on the
   side `2 N` is at least `C` if, for every large truncation, the truncated defect has on
   `[β, β + ε)` a derivative at least `C`.
6. **`LSF7` (`le_defectSlope_of_truncated_level_forms`).** THE FLOOR ON THE TRUNCATIONS: the same
   from a finite level form of every large truncation with the hypotheses of `LSF3`.
7. **`LSF8` (`slope_floor_of_levels`).** The floor for a box test that is near `β` a finite level
   defect.

## Its strength

`LSF1` to `LSF5` are statements on finite sums and on real functions. `LSF6` to `LSF8` take the
level form, the rate of fall of one level and the mass of the rising rates as hypotheses; they
are not derived here. The count read from root 961 stays seven.
-/

set_option autoImplicit false

namespace Aperanton.SlopeFloorFromLevelsWithAShareBoundOnRisingGaps4D

open Filter Set Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.Klitys Aperanton.TraceRung
open Aperanton.DefectCurvatureSeamCovariance4D
open Aperanton.SlopeOfTheExactDefectFromTheTruncatedDefects4D

noncomputable section

/-! ## Section 1. The inequality on finite sums -/

/-- **`LSF1` (`weighted_rate_sum_ge`).** With excited traces `x i ≥ 0` of total at most
    `s ≤ 1 / 2`, one level `i₀` with `g ≤ - μ i₀`, `g ≥ 0`, and the mass of the rising rates at
    most `Nr`, the weighted sum of the rates is at least
    `2 Lr ((1 / (1 + s) - s) g x_{i₀} - Nr)`. -/
theorem weighted_rate_sum_ge {ι : Type*} [Fintype ι] {x μ : ι → ℝ} {Lr g s Nr : ℝ} (i₀ : ι)
    (hLr : 0 ≤ Lr) (hx : ∀ i, 0 ≤ x i) (htrace : ∑ j, x j ≤ s) (hs : s ≤ 1 / 2)
    (hg0 : 0 ≤ g) (hfall : g ≤ -μ i₀) (hrise : ∑ i, max (μ i) 0 * x i ≤ Nr) :
    2 * Lr * ((1 / (1 + s) - s) * g * x i₀ - Nr) ≤
      ∑ i, 2 * Lr * (-μ i) * x i * (1 / (1 + ∑ j, x j) - x i / (1 + ∑ j, x j ^ 2)) := by
  classical
  have hS₁ : 0 ≤ ∑ j, x j := Finset.sum_nonneg fun j _ ↦ hx j
  have hS₂ : 0 ≤ ∑ j, x j ^ 2 := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hs0 : 0 ≤ s := hS₁.trans htrace
  have h2L : 0 ≤ 2 * Lr := by linarith
  have hω0 : 0 ≤ 1 / (1 + s) - s := by
    rw [sub_nonneg, le_div_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_right hs hs0]
  have hxs : ∀ i, x i ≤ s := fun i ↦
    (Finset.single_le_sum (fun j _ ↦ hx j) (Finset.mem_univ i)).trans htrace
  have hw_hi : ∀ i, 1 / (1 + ∑ j, x j) - x i / (1 + ∑ j, x j ^ 2) ≤ 1 := fun i ↦ by
    have h1 : 1 / (1 + ∑ j, x j) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    have h2 : 0 ≤ x i / (1 + ∑ j, x j ^ 2) := div_nonneg (hx i) (by linarith)
    linarith
  have hw_lo : ∀ i, 1 / (1 + s) - s ≤
      1 / (1 + ∑ j, x j) - x i / (1 + ∑ j, x j ^ 2) := fun i ↦ by
    have h1 : 1 / (1 + s) ≤ 1 / (1 + ∑ j, x j) :=
      one_div_le_one_div_of_le (by linarith) (by linarith)
    have h2 : x i / (1 + ∑ j, x j ^ 2) ≤ x i := div_le_self (hx i) (by linarith)
    linarith [hxs i]
  have hterm : ∀ i,
      (if i = i₀ then 2 * Lr * ((1 / (1 + s) - s) * g * x i₀) else 0) -
          2 * Lr * (max (μ i) 0 * x i) ≤
        2 * Lr * (-μ i) * x i * (1 / (1 + ∑ j, x j) - x i / (1 + ∑ j, x j ^ 2)) := by
    intro i
    have hwl := hw_lo i
    have hwh := hw_hi i
    generalize (1 / (1 + ∑ j, x j) - x i / (1 + ∑ j, x j ^ 2)) = w at hwl hwh ⊢
    by_cases hpos : 0 < μ i
    · have hne : i ≠ i₀ := fun h ↦ by
        rw [h] at hpos
        linarith
      rw [ite_eq_right hne, max_eq_left hpos.le, zero_sub]
      have h2 : μ i * x i * w ≤ μ i * x i := by
        linarith [mul_nonneg (mul_nonneg hpos.le (hx i)) (sub_nonneg.mpr hwh)]
      have h3 := mul_le_mul_of_nonneg_left h2 h2L
      have e : 2 * Lr * (-μ i) * x i * w = -(2 * Lr * (μ i * x i * w)) := by ring
      rw [e]
      linarith
    · have hle : μ i ≤ 0 := not_lt.mp hpos
      rw [max_eq_right hle, zero_mul, mul_zero, sub_zero]
      by_cases hi : i = i₀
      · rw [ite_eq_left hi]
        have hfall' : g ≤ -μ i := by
          rw [hi]
          exact hfall
        have hxi : x i₀ = x i := by rw [hi]
        rw [hxi]
        have h1 : (1 / (1 + s) - s) * g ≤ w * (-μ i) :=
          mul_le_mul hwl hfall' hg0 (hω0.trans hwl)
        have h2 := mul_le_mul_of_nonneg_right h1 (hx i)
        have h3 := mul_le_mul_of_nonneg_left h2 h2L
        have e : 2 * Lr * (-μ i) * x i * w = 2 * Lr * (w * (-μ i) * x i) := by ring
        rw [e]
        exact h3
      · rw [ite_eq_right hi]
        have h0 : 0 ≤ -μ i * x i * w :=
          mul_nonneg (mul_nonneg (by linarith) (hx i)) (hω0.trans hwl)
        have e : 2 * Lr * (-μ i) * x i * w = 2 * Lr * (-μ i * x i * w) := by ring
        rw [e]
        exact mul_nonneg h2L h0
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) ↦ hterm i)
  have hsplit : ∑ i : ι, ((if i = i₀ then 2 * Lr * ((1 / (1 + s) - s) * g * x i₀) else 0) -
      2 * Lr * (max (μ i) 0 * x i)) =
      2 * Lr * ((1 / (1 + s) - s) * g * x i₀) - 2 * Lr * ∑ i : ι, max (μ i) 0 * x i := by
    rw [Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    simp
  have h4 := mul_le_mul_of_nonneg_left hrise h2L
  have e : 2 * Lr * ((1 / (1 + s) - s) * g * x i₀ - Nr) =
      2 * Lr * ((1 / (1 + s) - s) * g * x i₀) - 2 * Lr * Nr := by ring
  rw [e]
  linarith

/-- **`LSF2` (`rising_mass_le_of_share`).** The mass of the rising rates from a bound `ρ` of the
    rates that rise and the excited trace `σ` they carry. -/
theorem rising_mass_le_of_share {ι : Type*} [Fintype ι] {x μ : ι → ℝ} {ρ σ : ℝ}
    (Rs : Finset ι) (hx : ∀ i, 0 ≤ x i) (hρ : 0 ≤ ρ)
    (hout : ∀ i, i ∉ Rs → μ i ≤ 0) (hin : ∀ i ∈ Rs, μ i ≤ ρ) (hshare : ∑ i ∈ Rs, x i ≤ σ) :
    ∑ i, max (μ i) 0 * x i ≤ ρ * σ := by
  classical
  have h1 : ∑ i ∈ Rs, max (μ i) 0 * x i = ∑ i, max (μ i) 0 * x i :=
    Finset.sum_subset (Finset.subset_univ Rs) fun i _ hi ↦ by
      rw [max_eq_right (hout i hi), zero_mul]
  rw [← h1]
  calc ∑ i ∈ Rs, max (μ i) 0 * x i ≤ ∑ i ∈ Rs, ρ * x i :=
        Finset.sum_le_sum fun i hi ↦
          mul_le_mul_of_nonneg_right (max_le (hin i hi) hρ) (hx i)
    _ = ρ * ∑ i ∈ Rs, x i := by rw [Finset.mul_sum]
    _ ≤ ρ * σ := mul_le_mul_of_nonneg_left hshare hρ

/-! ## Section 2. The level defect -/

/-- **`LSF3` (`excitedSpectralDefect_deriv_ge_of_rising_mass`).** The derivative of a finite
    level defect is at least `2 L ((1 / (1 + s) - s) g x_{i₀} - Nr)`. -/
theorem excitedSpectralDefect_deriv_ge_of_rising_mass {ι : Type*} [Fintype ι] (L : ℕ)
    {m : ι → ℝ → ℝ} {m' : ι → ℝ} {b g s Nr : ℝ} (i₀ : ι)
    (hm : ∀ i : ι, HasDerivAt (m i) (m' i) b)
    (htrace : (∑ j : ι, Real.exp (-(L : ℝ) * m j b)) ≤ s) (hs : s ≤ 1 / 2)
    (hg0 : 0 ≤ g) (hfall : g ≤ -m' i₀)
    (hrise : ∑ i : ι, max (m' i) 0 * Real.exp (-(L : ℝ) * m i b) ≤ Nr) :
    ∃ d : ℝ, HasDerivAt (excitedSpectralDefect L m) d b ∧
      2 * (L : ℝ) * ((1 / (1 + s) - s) * g * Real.exp (-(L : ℝ) * m i₀ b) - Nr) ≤ d := by
  have hd : HasDerivAt (excitedSpectralDefect L m)
      (∑ i : ι, 2 * (L : ℝ) * (-m' i) * Real.exp (-(L : ℝ) * m i b) *
        (1 / (1 + ∑ j : ι, Real.exp (-(L : ℝ) * m j b)) -
          Real.exp (-(L : ℝ) * m i b) /
            (1 + ∑ j : ι, Real.exp (-(L : ℝ) * m j b) ^ 2))) b :=
    hasDerivAt_excitedSpectralDefect L hm
  exact ⟨_, hd, weighted_rate_sum_ge (x := fun i ↦ Real.exp (-(L : ℝ) * m i b)) (μ := m') i₀
    (Nat.cast_nonneg L) (fun i ↦ (Real.exp_pos _).le) htrace hs hg0 hfall hrise⟩

/-! ## Section 3. Lower bounds pass to the limit of the truncations -/

/-- **`LSF4` (`le_deriv_of_tendsto_of_increment_ge`).** A lower bound of the increments of
    approximants passes to the derivative of their pointwise limit. -/
theorem le_deriv_of_tendsto_of_increment_ge {f : ℝ → ℝ} {F : ℕ → ℝ → ℝ} {β f' C ε : ℝ}
    (hε : 0 < ε) (hf : HasDerivAt f f' β)
    (hlim : ∀ b ∈ Set.Ico β (β + ε), Tendsto (fun K ↦ F K b) atTop (𝓝 (f b)))
    (hinc : ∀ y ∈ Set.Ioo β (β + ε), ∀ᶠ K in atTop, C * (y - β) ≤ F K y - F K β) :
    C ≤ f' := by
  have h := deriv_le_of_tendsto_of_increment_le (f := fun b ↦ -f b) (F := fun K b ↦ -F K b)
    (f' := -f') (C := -C) hε hf.neg (fun b hb ↦ (hlim b hb).neg) (fun y hy ↦ by
      filter_upwards [hinc y hy] with K hK
      linarith)
  linarith

/-- **`LSF5` (`le_deriv_of_tendsto_of_le_deriv`).** A lower bound of the derivatives of
    approximants passes to the derivative of their pointwise limit. -/
theorem le_deriv_of_tendsto_of_le_deriv {f : ℝ → ℝ} {F : ℕ → ℝ → ℝ} {β f' C ε : ℝ}
    (hε : 0 < ε) (hf : HasDerivAt f f' β)
    (hlim : ∀ b ∈ Set.Ico β (β + ε), Tendsto (fun K ↦ F K b) atTop (𝓝 (f b)))
    (hder : ∀ᶠ K in atTop, ∀ b ∈ Set.Ico β (β + ε), ∃ d : ℝ, HasDerivAt (F K) d b ∧ C ≤ d) :
    C ≤ f' := by
  have h := deriv_le_of_tendsto_of_deriv_le (f := fun b ↦ -f b) (F := fun K b ↦ -F K b)
    (f' := -f') (C := -C) hε hf.neg (fun b hb ↦ (hlim b hb).neg) (by
      filter_upwards [hder] with K hK b hb
      obtain ⟨d, hd, hCd⟩ := hK b hb
      exact ⟨-d, hd.neg, by linarith⟩)
  linarith

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **`LSF6` (`le_defectSlope_of_truncated_derivs`).** The slope of the exact swap defect on the
    side `2 N` is at least `C` if, for every large truncation, the truncated defect has on
    `[β, β + ε)` a derivative at least `C`. -/
theorem le_defectSlope_of_truncated_derivs {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 < β) (N : ℕ) [NeZero N] {C ε : ℝ} (hε : 0 < ε)
    (hder : letI : NeZero (2 * N) := ⟨mul_ne_zero two_ne_zero (NeZero.ne N)⟩
      ∀ᶠ K in atTop, ∀ b ∈ Set.Ico β (β + ε), ∃ dd : ℝ,
        HasDerivAt (fun b' : ℝ ↦ polyAxis0Defect G R b' K (2 * N) (slice4 N)) dd b ∧ C ≤ dd) :
    C ≤ defectSlope (charPlaq G R) β (2 * N) := by
  have : NeZero (2 * N) := ⟨mul_ne_zero two_ne_zero (NeZero.ne N)⟩
  have hN2 : 0 < 2 * N := Nat.pos_of_ne_zero (NeZero.ne (2 * N))
  have hf := hasDerivAt_swapDefect4D (G := G) (continuous_charPlaq G R) hβ hN2
  refine le_deriv_of_tendsto_of_le_deriv
    (F := fun K b ↦ polyAxis0Defect G R b K (2 * N) (slice4 N)) hε hf ?_ hder
  intro b hb
  have hb0 : 0 ≤ b := le_trans hβ.le hb.1
  have h1 := tendsto_polyAxis0Defect G R hb0 (2 * N) (slice4 N)
  rw [← (kernel_box_facts G R hb0 N).1] at h1
  exact h1

/-- **`LSF7` (`le_defectSlope_of_truncated_level_forms`).** THE FLOOR ON THE TRUNCATIONS. The
    slope of the exact swap defect on the side `2 N` is at least `C` if, for every large
    truncation and every coupling `b` of `[β, β + ε)`, the truncated defect is near `b` a finite
    level defect with excited trace at most `s ≤ 1 / 2`, one level that falls at the rate `g`,
    the mass of the rising rates at most `Nr`, and
    `C ≤ 2 (2 N) ((1 / (1 + s) - s) g x_{i₀} - Nr)`. -/
theorem le_defectSlope_of_truncated_level_forms {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 < β) (N : ℕ) [NeZero N] {C ε : ℝ} (hε : 0 < ε)
    (hlev : letI : NeZero (2 * N) := ⟨mul_ne_zero two_ne_zero (NeZero.ne N)⟩
      ∀ᶠ K in atTop, ∀ b ∈ Set.Ico β (β + ε),
        ∃ (ι : Type) (_ : Fintype ι) (m : ι → ℝ → ℝ) (m' : ι → ℝ) (i₀ : ι) (g s Nr : ℝ),
          (∀ᶠ b' in 𝓝 b, polyAxis0Defect G R b' K (2 * N) (slice4 N) =
            excitedSpectralDefect (2 * N) m b') ∧
          (∀ i : ι, HasDerivAt (m i) (m' i) b) ∧
          (∑ j : ι, Real.exp (-((2 * N : ℕ) : ℝ) * m j b)) ≤ s ∧ s ≤ 1 / 2 ∧
          0 ≤ g ∧ g ≤ -m' i₀ ∧
          (∑ i : ι, max (m' i) 0 * Real.exp (-((2 * N : ℕ) : ℝ) * m i b)) ≤ Nr ∧
          C ≤ 2 * ((2 * N : ℕ) : ℝ) *
            ((1 / (1 + s) - s) * g * Real.exp (-((2 * N : ℕ) : ℝ) * m i₀ b) - Nr)) :
    C ≤ defectSlope (charPlaq G R) β (2 * N) := by
  have : NeZero (2 * N) := ⟨mul_ne_zero two_ne_zero (NeZero.ne N)⟩
  refine le_defectSlope_of_truncated_derivs G R hβ N hε ?_
  filter_upwards [hlev] with K hK b hb
  obtain ⟨ι, hF, m, m', i₀, g, s, Nr, hform, hm, htr, hs, hg0, hfall, hrise, hC⟩ := hK b hb
  obtain ⟨dd, hdd, hle⟩ :=
    excitedSpectralDefect_deriv_ge_of_rising_mass (2 * N) i₀ hm htr hs hg0 hfall hrise
  exact ⟨dd, hdd.congr_of_eventuallyEq hform, hC.trans hle⟩

/-- **`LSF8` (`slope_floor_of_levels`).** The floor of the slope for a box test that is near `β`
    a finite level defect. -/
theorem slope_floor_of_levels {sp : G → ℝ} (hsp : Continuous sp) {β : ℝ} (hβ : 0 < β) {L : ℕ}
    (hL : 0 < L) {ι : Type*} [Fintype ι] {m : ι → ℝ → ℝ} {m' : ι → ℝ} (i₀ : ι) {g s Nr : ℝ}
    (hm : ∀ i : ι, HasDerivAt (m i) (m' i) β)
    (hspec : ∀ᶠ b in 𝓝 β, swapDefect4D G sp b L = excitedSpectralDefect L m b)
    (htrace : (∑ j : ι, Real.exp (-(L : ℝ) * m j β)) ≤ s) (hs : s ≤ 1 / 2)
    (hg0 : 0 ≤ g) (hfall : g ≤ -m' i₀)
    (hrise : ∑ i : ι, max (m' i) 0 * Real.exp (-(L : ℝ) * m i β) ≤ Nr) :
    2 * (L : ℝ) * ((1 / (1 + s) - s) * g * Real.exp (-(L : ℝ) * m i₀ β) - Nr) ≤
      defectSlope sp β L := by
  obtain ⟨dd, hdd, hle⟩ :=
    excitedSpectralDefect_deriv_ge_of_rising_mass L i₀ hm htrace hs hg0 hfall hrise
  have e : defectSlope sp β L = dd :=
    (hasDerivAt_swapDefect4D (G := G) hsp hβ hL).unique (hdd.congr_of_eventuallyEq hspec)
  rw [e]
  exact hle

end

end Aperanton.SlopeFloorFromLevelsWithAShareBoundOnRisingGaps4D
