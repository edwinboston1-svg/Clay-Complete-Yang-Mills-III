/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SwapDefectTraceRung4D
import Aperanton.SlopeFromOneAnchorAndTheOneLinkSensitivities4D

/-!
# The slope of the exact swap defect from one-sided increments of the truncated defects
(`Aperanton.SlopeOfTheExactDefectFromTheTruncatedDefects4D`, `GTR1` to `GTR4`)

Root 690 bounds the slope from a spectral form of the box test over a FINITE family of gaps. The
transfer operator of a compact gauge group has infinitely many levels, so the exact box test has
no such form. Each TRUNCATION has one: the truncated defect is `2 log T(L) - log T(2 L)` over
the eigenvalues of the Gram slice (`polyAxis0Defect_eq_normTrace`), and the truncated defects
tend to the exact one (`tendsto_polyAxis0Defect`). A one-sided bound of the increments of the
truncated defects, for every large truncation, passes to the limit and bounds the slope of the
exact defect. No convergence of the slopes is asked.

## What it binds

`polyAxis0Defect`, `exactAxis0Defect`, `tendsto_polyAxis0Defect`, `kernel_box_facts`, `slice4`,
`charPlaq`; `swapDefect4D`, `defectSlope`, `hasDerivAt_swapDefect4D`; `lastColdOf`,
`lastColdOf_pos`, `unboundedCold_of_linear_slopes`.

## What it proves

1. **`GTR1` (`deriv_le_of_tendsto_of_increment_le`).** If `f` has the derivative `f'` at `β`,
   `F K → f` pointwise on `[β, β + ε)`, and for every `y` in `(β, β + ε)` and every large `K`
   `F K y - F K β ≤ C (y - β)`, then `f' ≤ C`.
2. **`GTR2` (`deriv_le_of_tendsto_of_deriv_le`).** The same from derivatives: if for every large
   `K` the function `F K` has on `[β, β + ε)` a derivative at most `C`.
3. **`GTR3` (`defectSlope_le_of_truncated_increments`).** For the character plaquette function of
   a continuous unitary representation, at a coupling `β > 0` and the side `2 N`: if for every
   `y` in `(β, β + ε)` and every large truncation `K` the truncated defect over the slice
   `(4 N)³` rises by at most `C (y - β)` from `β` to `y`, then `slope ≤ C`.
4. **`GTR4` (`unboundedCold_of_truncated_increments`).** THE WALK FROM THE TRUNCATIONS: if in
   every cold box of the side `2^k (2 M₀)`, at every coupling above its last cold coupling, the
   truncated defects of every large truncation rise by at most `C (y - β)` on a right
   neighbourhood, with `C ≤ c (k + 1)`, the cold boxes are unbounded.

## Its strength

`GTR1`, `GTR2` are statements on functions of one real variable. `GTR3` takes no hypothesis
beyond the increments it names. In `GTR4` the bound of the increments of the truncated defects,
uniform in the truncation, is the hypothesis; it is not derived here. At each truncation the
defect is a finite sum over levels, so the level bounds on file (roots 130, 690, 696, 1136)
apply there to objects that exist. The count read from root 961 stays seven.
-/

set_option autoImplicit false

namespace Aperanton.SlopeOfTheExactDefectFromTheTruncatedDefects4D

open Filter Set Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.ClayYangMillsDefs Aperanton.SimpleLieMatrixReduction4D
open Aperanton.UnboundedCold Aperanton.RungOrbitUnboundedCold4D
open Aperanton.Klitys Aperanton.TraceRung

noncomputable section

/-- **`GTR1` (`deriv_le_of_tendsto_of_increment_le`).** A one-sided bound of the increments of
    approximants passes to the derivative of their pointwise limit. -/
theorem deriv_le_of_tendsto_of_increment_le {f : ℝ → ℝ} {F : ℕ → ℝ → ℝ} {β f' C ε : ℝ}
    (hε : 0 < ε) (hf : HasDerivAt f f' β)
    (hlim : ∀ b ∈ Set.Ico β (β + ε), Tendsto (fun K ↦ F K b) atTop (𝓝 (f b)))
    (hinc : ∀ y ∈ Set.Ioo β (β + ε), ∀ᶠ K in atTop, F K y - F K β ≤ C * (y - β)) :
    f' ≤ C := by
  have hinc' : ∀ y ∈ Set.Ioo β (β + ε), f y - f β ≤ C * (y - β) := by
    intro y hy
    have ht : Tendsto (fun K ↦ F K y - F K β) atTop (𝓝 (f y - f β)) :=
      (hlim y ⟨hy.1.le, hy.2⟩).sub (hlim β ⟨le_refl β, by linarith⟩)
    exact le_of_tendsto ht (hinc y hy)
  obtain ⟨y, hy⟩ : ∃ y : ℕ → ℝ, ∀ n, y n = β + ε / ((n + 2 : ℕ) : ℝ) := ⟨_, fun _ ↦ rfl⟩
  have hpos : ∀ n : ℕ, 0 < ε / ((n + 2 : ℕ) : ℝ) := fun n ↦ div_pos hε (by positivity)
  have hlt : ∀ n : ℕ, ε / ((n + 2 : ℕ) : ℝ) < ε := fun n ↦ by
    apply div_lt_self hε
    have h2 : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) n]
    linarith
  have hdiv : Tendsto (fun n : ℕ ↦ ε / ((n + 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat ε).comp (tendsto_add_atTop_nat 2)
  have hy0 : Tendsto y atTop (𝓝 β) := by
    have hfun : y = fun n : ℕ ↦ β + ε / ((n + 2 : ℕ) : ℝ) := funext hy
    rw [hfun]
    have h := (tendsto_const_nhds (x := β) (f := (atTop : Filter ℕ))).add hdiv
    simpa using h
  have hyne : Tendsto y atTop (𝓝[≠] β) :=
    tendsto_nhdsWithin_iff.mpr ⟨hy0, Filter.Eventually.of_forall (fun n ↦ by
      have h1 : y n ≠ β := by
        rw [hy n]
        intro h
        linarith [hpos n]
      exact h1)⟩
  have hs : Tendsto (fun n ↦ slope f β (y n)) atTop (𝓝 f') :=
    (hasDerivAt_iff_tendsto_slope.mp hf).comp hyne
  refine le_of_tendsto' hs (fun n ↦ ?_)
  have hyn : y n ∈ Set.Ioo β (β + ε) := by
    rw [hy n]
    exact ⟨by linarith [hpos n], by linarith [hlt n]⟩
  rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hyn.1)]
  exact hinc' (y n) hyn

/-- **`GTR2` (`deriv_le_of_tendsto_of_deriv_le`).** A one-sided bound of the derivatives of
    approximants passes to the derivative of their pointwise limit. -/
theorem deriv_le_of_tendsto_of_deriv_le {f : ℝ → ℝ} {F : ℕ → ℝ → ℝ} {β f' C ε : ℝ}
    (hε : 0 < ε) (hf : HasDerivAt f f' β)
    (hlim : ∀ b ∈ Set.Ico β (β + ε), Tendsto (fun K ↦ F K b) atTop (𝓝 (f b)))
    (hder : ∀ᶠ K in atTop, ∀ b ∈ Set.Ico β (β + ε), ∃ d : ℝ, HasDerivAt (F K) d b ∧ d ≤ C) :
    f' ≤ C := by
  refine deriv_le_of_tendsto_of_increment_le hε hf hlim (fun y hy ↦ ?_)
  filter_upwards [hder] with K hK
  have hsub : ∀ b ∈ Set.Icc β y, b ∈ Set.Ico β (β + ε) :=
    fun b hb ↦ ⟨hb.1, lt_of_le_of_lt hb.2 hy.2⟩
  have hcont : ContinuousOn (F K) (Set.Icc β y) := fun b hb ↦ by
    obtain ⟨d, hd, _⟩ := hK b (hsub b hb)
    exact hd.continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (F K) (interior (Set.Icc β y)) := fun b hb ↦ by
    obtain ⟨d, hd, _⟩ := hK b (hsub b (interior_subset hb))
    exact hd.differentiableAt.differentiableWithinAt
  have hle : ∀ b ∈ interior (Set.Icc β y), deriv (F K) b ≤ C := fun b hb ↦ by
    obtain ⟨d, hd, hdC⟩ := hK b (hsub b (interior_subset hb))
    rw [hd.deriv]
    exact hdC
  exact Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc β y) hcont hdiff hle β
    (Set.left_mem_Icc.mpr hy.1.le) y (Set.right_mem_Icc.mpr hy.1.le) hy.1.le

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **`GTR3` (`defectSlope_le_of_truncated_increments`).** The slope of the exact swap defect on
    the side `2 N` is at most `C` if, for every large truncation, the truncated defect over the
    slice `(4 N)³` rises by at most `C (y - β)` from `β` to every `y` of a right neighbourhood. -/
theorem defectSlope_le_of_truncated_increments {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 < β) (N : ℕ) [NeZero N] {C ε : ℝ} (hε : 0 < ε)
    (hinc : letI : NeZero (2 * N) := ⟨mul_ne_zero two_ne_zero (NeZero.ne N)⟩
      ∀ y ∈ Set.Ioo β (β + ε), ∀ᶠ K in atTop,
        polyAxis0Defect G R y K (2 * N) (slice4 N) -
          polyAxis0Defect G R β K (2 * N) (slice4 N) ≤ C * (y - β)) :
    defectSlope (charPlaq G R) β (2 * N) ≤ C := by
  have : NeZero (2 * N) := ⟨mul_ne_zero two_ne_zero (NeZero.ne N)⟩
  have hN2 : 0 < 2 * N := Nat.pos_of_ne_zero (NeZero.ne (2 * N))
  have hf := hasDerivAt_swapDefect4D (G := G) (continuous_charPlaq G R) hβ hN2
  refine deriv_le_of_tendsto_of_increment_le
    (F := fun K b ↦ polyAxis0Defect G R b K (2 * N) (slice4 N)) hε hf ?_ hinc
  intro b hb
  have hb0 : 0 ≤ b := le_trans hβ.le hb.1
  have h1 := tendsto_polyAxis0Defect G R hb0 (2 * N) (slice4 N)
  rw [← (kernel_box_facts G R hb0 N).1] at h1
  exact h1

/-- **`GTR4` (`unboundedCold_of_truncated_increments`).** THE WALK FROM THE TRUNCATIONS. -/
theorem unboundedCold_of_truncated_increments (L : IsCompactConnectedSimpleLieGroup G)
    {M₀ : ℕ} [NeZero M₀] {c : ℝ} (hc : 0 < c)
    (hpin : ∀ (k : ℕ) (β : ℝ), lastColdOf G L (2 ^ k * (2 * M₀)) ≤ β →
      swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * (2 * M₀)) ≤ 1 / 75 →
      ∃ (C ε : ℝ), 0 < ε ∧ C ≤ c * ((k : ℝ) + 1) ∧
        ∀ y ∈ Set.Ioo β (β + ε), ∀ᶠ K in atTop,
          polyAxis0Defect G L.carrier.rep y K (2 * (2 ^ k * M₀)) (slice4 (2 ^ k * M₀)) -
            polyAxis0Defect G L.carrier.rep β K (2 * (2 ^ k * M₀)) (slice4 (2 ^ k * M₀)) ≤
              C * (y - β)) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) := by
  refine unboundedCold_of_linear_slopes G L (Nat.mul_pos two_pos (NeZero.pos M₀)) hc
    fun k β hβ hcold ↦ ?_
  obtain ⟨C, ε, hε, hCc, hinc⟩ := hpin k β hβ hcold
  have hside : 2 ^ k * (2 * M₀) = 2 * (2 ^ k * M₀) := by ring
  have hpos : 0 < β :=
    lt_of_lt_of_le
      (lastColdOf_pos G L (Nat.mul_pos (pow_pos two_pos k) (Nat.mul_pos two_pos (NeZero.pos M₀))))
      hβ
  have hw : L.carrier.wilsonPlaq = charPlaq G L.carrier.rep := by
    funext g
    rfl
  rw [hside, hw]
  exact (defectSlope_le_of_truncated_increments G L.carrier.rep hpos (2 ^ k * M₀) hε hinc).trans
    hCc

end

end Aperanton.SlopeOfTheExactDefectFromTheTruncatedDefects4D
