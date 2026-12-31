/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TruncatedDefectSlopeFromTheGapRateAndTheHalfTimeTrace4D
import Aperanton.TwoLadderBaseLogRatioIsATiltedPinnedBlockOfTheTopRungRemainder4D

/-!
# The unbounded cold couplings from the band rate of the truncated levels, and the entry box in
# slope form
(`Aperanton.UnboundedColdFromTheBandRateAndTheEntryBoxInSlopeForm4D`, `BRL1` to `BRL4`)

Two forms of the slope clause as declarations whose conclusion is the unbounded cold couplings.
FROM ABOVE: root 1142 bounds the slope of the exact swap defect by `4 γ S log (H / S)` when
every large truncation of the defect is a finite level defect whose gaps fall no faster than
`γ` times themselves; that bound, at most linear in the depth, is put into the walk of the
last cold couplings. FROM BELOW: the entry form (root 1146) asks of the entry box a two-point
slope clause on a window about its last cold coupling; a floor of the slope on that window
gives it, so the entry box is read through `defectSlope`, the quantity every form of the slope
on file bounds.

## What it binds

`defectSlope_le_of_truncated_level_forms` of root 1142; `polyAxis0Defect`,
`excitedSpectralDefect`, `slice4`, `charPlaq`; `hasDerivAt_swapDefect4D`, `defectSlope`;
`unboundedCold_of_linear_slopes`, `lastColdOf_pos`; `unboundedCold_of_entry_box_and_matching`
of root 1146; `unboundedCold_of_entry_box_and_tiltedPinnedBlocks`, `tiltedPinnedBlock`,
`topRungRemainder` of root 1168.

## What it proves

1. **`BRL1` (`unboundedCold_of_band_rate`).** If at every depth `k`, at every coupling above
   the last cold coupling of a box of the side `2 ^ k (2 M₀)` with defect at most `1 / 75`,
   there are a rate `γ ≥ 0` and a right neighbourhood on which every large truncation of the
   defect is a finite level defect with positive differentiable gaps that fall no faster than
   `γ` times themselves, excited trace at most `1 / 2` and `4 γ S log (H / S) ≤ c (k + 1)`, the
   cold boxes are unbounded.
2. **`BRL2` (`mul_sub_le_swapDefect4D_sub_of_le_defectSlope`).** A floor `κ` of the slope on
   `[lo, hi]`, `lo > 0`, gives `κ (x - x') ≤ A(x) - A(x')` for `lo ≤ x' ≤ x ≤ hi`.
3. **`BRL3` (`unboundedCold_of_entry_slope_floor_and_matching`).** Root 1146's theorem with the
   slope clause of the entry box supplied by a floor of its slope on the window.
4. **`BRL4` (`unboundedCold_of_entry_slope_floor_and_tiltedPinnedBlocks`).** Root 1168's weld
   with the same replacement: the unbounded cold couplings FROM a floor of the slope and a
   margin at ONE box, a step map with a positive gain, and the tilted pinned blocks of the
   top-rung remainders along its orbit.

## Its strength

In `BRL1` one rate serves all large truncations and all couplings of the neighbourhood; gaps
that rise are allowed; the number of levels does not enter. `BRL2` takes no hypothesis beyond
the floor. In `BRL1`, `BRL3`, `BRL4` the rate, the floor and the margin at the entry box, the
step map and the bounds along its orbit are hypotheses. The count read from root 961 stays
seven.
-/

set_option autoImplicit false

namespace Aperanton.UnboundedColdFromTheBandRateAndTheEntryBoxInSlopeForm4D

open Filter Set Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.ClayYangMillsDefs Aperanton.SimpleLieMatrixReduction4D
open Aperanton.UnboundedCold Aperanton.RungOrbitUnboundedCold4D
open Aperanton.Klitys Aperanton.TraceRung
open Aperanton.DefectCurvatureSeamCovariance4D
open Aperanton.GapFormOfTheSlopeWithTheHalfTimeTrace4D
open Aperanton.SlopeOfTheExactDefectFromTheTruncatedDefects4D
open Aperanton.TruncatedDefectSlopeFromTheGapRateAndTheHalfTimeTrace4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.TwistExcessActionThroughThePinnedBlock4D
open Aperanton.LastColdCouplingShadowsTheInverseFlowOfTheEntryBox4D
open Aperanton.TwoLadderBaseLogRatioIsATiltedPinnedBlockOfTheTopRungRemainder4D

noncomputable section

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **`BRL1` (`unboundedCold_of_band_rate`).** THE WALK FROM THE BAND RATE. One rate `γ ≥ 0` of
    the gaps of the truncated levels, uniform in the truncation and on a right neighbourhood of
    the coupling, with `4 γ S log (H / S)` at most linear in the depth, gives the unbounded
    cold couplings. -/
theorem unboundedCold_of_band_rate (L : IsCompactConnectedSimpleLieGroup G)
    {M₀ : ℕ} [NeZero M₀] {c : ℝ} (hc : 0 < c)
    (hpin : ∀ (k : ℕ) (β : ℝ), lastColdOf G L (2 ^ k * (2 * M₀)) ≤ β →
      swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * (2 * M₀)) ≤ 1 / 75 →
      ∃ (γ ε : ℝ), 0 < ε ∧ 0 ≤ γ ∧
        ∀ᶠ K in atTop, ∀ b ∈ Set.Ico β (β + ε),
          ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (m : ι → ℝ → ℝ) (m' : ι → ℝ),
            (∀ᶠ b' in 𝓝 b,
              polyAxis0Defect G L.carrier.rep b' K (2 * (2 ^ k * M₀)) (slice4 (2 ^ k * M₀)) =
                excitedSpectralDefect (2 * (2 ^ k * M₀)) m b') ∧
            (∀ i : ι, HasDerivAt (m i) (m' i) b) ∧ (∀ i : ι, 0 < m i b) ∧
            (∑ j : ι, Real.exp (-((2 * (2 ^ k * M₀) : ℕ) : ℝ) * m j b)) ≤ 1 / 2 ∧
            (∀ i : ι, -m' i ≤ γ * m i b) ∧
            4 * γ * (∑ i : ι, Real.exp (-((2 * (2 ^ k * M₀) : ℕ) : ℝ) * m i b)) *
              Real.log ((∑ i : ι, Real.exp (-(((2 * (2 ^ k * M₀) : ℕ) : ℝ) / 2) * m i b)) /
                ∑ i : ι, Real.exp (-((2 * (2 ^ k * M₀) : ℕ) : ℝ) * m i b)) ≤
              c * ((k : ℝ) + 1)) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) := by
  refine unboundedCold_of_linear_slopes G L (Nat.mul_pos two_pos (NeZero.pos M₀)) hc
    fun k β hβ hcold ↦ ?_
  obtain ⟨γ, ε, hε, hγ, hlev⟩ := hpin k β hβ hcold
  have hside : 2 ^ k * (2 * M₀) = 2 * (2 ^ k * M₀) := by ring
  have hpos : 0 < β :=
    lt_of_lt_of_le
      (lastColdOf_pos G L (Nat.mul_pos (pow_pos two_pos k) (Nat.mul_pos two_pos (NeZero.pos M₀))))
      hβ
  have hw : L.carrier.wilsonPlaq = charPlaq G L.carrier.rep := by
    funext g
    rfl
  rw [hside, hw]
  exact defectSlope_le_of_truncated_level_forms G L.carrier.rep hpos (2 ^ k * M₀) hε hγ hlev

/-- **`BRL2` (`mul_sub_le_swapDefect4D_sub_of_le_defectSlope`).** A FLOOR OF THE SLOPE GIVES THE
    TWO-POINT SLOPE CLAUSE: if the slope of the swap defect on the side `N` is at least `κ` at
    every coupling of `[lo, hi]`, `lo > 0`, the defect rises by at least `κ (x - x')` from `x'`
    to `x` for `lo ≤ x' ≤ x ≤ hi`. -/
theorem mul_sub_le_swapDefect4D_sub_of_le_defectSlope {s : G → ℝ} (hs : Continuous s) {N : ℕ}
    (hN : 0 < N) {lo hi κ : ℝ} (hlo : 0 < lo)
    (hfloor : ∀ b, lo ≤ b → b ≤ hi → κ ≤ defectSlope s b N) {x' x : ℝ} (hx' : lo ≤ x')
    (hxx : x' ≤ x) (hx : x ≤ hi) :
    κ * (x - x') ≤ swapDefect4D G s x N - swapDefect4D G s x' N := by
  have hd : ∀ b ∈ Set.Icc x' x,
      HasDerivAt (fun b : ℝ ↦ swapDefect4D G s b N) (defectSlope s b N) b :=
    fun b hb ↦ hasDerivAt_swapDefect4D (G := G) hs (lt_of_lt_of_le hlo (hx'.trans hb.1)) hN
  have hcont : ContinuousOn (fun b : ℝ ↦ swapDefect4D G s b N) (Set.Icc x' x) :=
    fun b hb ↦ (hd b hb).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (fun b : ℝ ↦ swapDefect4D G s b N)
      (interior (Set.Icc x' x)) :=
    fun b hb ↦ (hd b (interior_subset hb)).differentiableAt.differentiableWithinAt
  have hge : ∀ b ∈ interior (Set.Icc x' x),
      κ ≤ deriv (fun b : ℝ ↦ swapDefect4D G s b N) b := fun b hb ↦ by
    have hb' := interior_subset hb
    rw [(hd b hb').deriv]
    exact hfloor b (hx'.trans hb'.1) (hb'.2.trans hx)
  exact Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc x' x) hcont hdiff hge x'
    (Set.left_mem_Icc.mpr hxx) x (Set.right_mem_Icc.mpr hxx) hxx

/-- **`BRL3` (`unboundedCold_of_entry_slope_floor_and_matching`).** UNBOUNDED COLD FROM THE ENTRY
    BOX IN SLOPE FORM AND THE MATCHING. Root 1146's theorem, the slope clause of the entry box
    supplied by a floor `κ₀` of its slope on the window of half-width `w₀` about its last cold
    coupling. -/
theorem unboundedCold_of_entry_slope_floor_and_matching (L : IsCompactConnectedSimpleLieGroup G)
    {M₁ : ℕ} (hM₁ : 0 < M₁) {R : ℝ → ℝ} {X w₀ κ₀ η₀ t Δ c : ℝ} {δ : ℕ → ℝ}
    (hc : 0 < c) (hstep : ∀ y, X ≤ y → y + c ≤ R y)
    (hstrict : ∀ k x' x, X ≤ x' → x' < x → R^[k] x' < R^[k] x)
    (hsurj : ∀ k β, R^[k] X ≤ β → ∃ x, X ≤ x ∧ R^[k] x = β)
    (hX : X ≤ lastColdOf G L M₁ - w₀) (ht0 : 0 ≤ t) (ht : t ≤ w₀) (hκ₀ : 0 < κ₀)
    (hlo : 0 < lastColdOf G L M₁ - w₀)
    (hfloor : ∀ b, lastColdOf G L M₁ - w₀ ≤ b → b ≤ lastColdOf G L M₁ + w₀ →
      κ₀ ≤ defectSlope L.carrier.wilsonPlaq b M₁)
    (hmargin0 : ∀ x, lastColdOf G L M₁ + w₀ ≤ x →
      1 / 80 + η₀ ≤ swapDefect4D G L.carrier.wilsonPlaq x M₁)
    (hmatch : ∀ k x, X ≤ x →
      |swapDefect4D G L.carrier.wilsonPlaq (R^[k + 1] x) (2 ^ (k + 1) * M₁) -
        swapDefect4D G L.carrier.wilsonPlaq (R^[k] x) (2 ^ k * M₁)| ≤ δ k)
    (hΔ : ∀ k, ∑ j ∈ Finset.range k, δ j ≤ Δ) (hΔκ : Δ < κ₀ * t) (hΔη : Δ < η₀) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) :=
  unboundedCold_of_entry_box_and_matching G L hM₁ hc hstep hstrict hsurj hX ht0 ht hκ₀
    (fun _ _ hx' hxx hx ↦ mul_sub_le_swapDefect4D_sub_of_le_defectSlope G
      L.carrier.continuous_wilsonPlaq hM₁ hlo hfloor hx' hxx hx)
    hmargin0 hmatch hΔ hΔκ hΔη

/-- **`BRL4` (`unboundedCold_of_entry_slope_floor_and_tiltedPinnedBlocks`).** UNBOUNDED COLD FROM
    A FLOOR OF THE SLOPE AND A MARGIN AT ONE BOX, A STEP MAP WITH A POSITIVE GAIN, AND THE
    TILTED PINNED BLOCKS OF THE TOP-RUNG REMAINDERS ALONG ITS ORBIT. Root 1168's weld with the
    slope clause of the entry box supplied by a floor of its slope on the window. -/
theorem unboundedCold_of_entry_slope_floor_and_tiltedPinnedBlocks
    (L : IsCompactConnectedSimpleLieGroup G) {M₁ : ℕ} [NeZero M₁] {R : ℝ → ℝ}
    {X w₀ κ₀ η₀ t Δ c : ℝ} {δ : ℕ → ℝ} (hX0 : 0 ≤ X)
    (hc : 0 < c) (hstep : ∀ y, X ≤ y → y + c ≤ R y)
    (hstrict : ∀ k x' x, X ≤ x' → x' < x → R^[k] x' < R^[k] x)
    (hsurj : ∀ k β, R^[k] X ≤ β → ∃ x, X ≤ x ∧ R^[k] x = β)
    (hX : X ≤ lastColdOf G L M₁ - w₀) (ht0 : 0 ≤ t) (ht : t ≤ w₀) (hκ₀ : 0 < κ₀)
    (hlo : 0 < lastColdOf G L M₁ - w₀)
    (hfloor : ∀ b, lastColdOf G L M₁ - w₀ ≤ b → b ≤ lastColdOf G L M₁ + w₀ →
      κ₀ ≤ defectSlope L.carrier.wilsonPlaq b M₁)
    (hmargin0 : ∀ x, lastColdOf G L M₁ + w₀ ≤ x →
      1 / 80 + η₀ ≤ swapDefect4D G L.carrier.wilsonPlaq x M₁)
    (hpin : ∀ k x, X ≤ x → ∃ (aSeq : ℕ → ℝ) (c_h δ_h δ_f : ℝ),
      (∀ V : Link4D (boxHalf4D M₁) → G, ∀ τ ∈ Set.Ioo (0 : ℝ) 1,
        |tiltedPinnedBlock L.carrier.wilsonPlaq aSeq (R^[k] x) (boxHalf4D M₁) k
            (fun U ↦ Real.exp (τ * topRungRemainder L.carrier.wilsonPlaq aSeq (R^[k + 1] x)
              (R^[k] x) (boxHalf4D M₁) k U))
            (topRungRemainder L.carrier.wilsonPlaq aSeq (R^[k + 1] x) (R^[k] x)
              (boxHalf4D M₁) k) V - c_h| ≤ δ_h) ∧
      (∀ V : Link4D (boxFull4D M₁) → G, ∀ τ ∈ Set.Ioo (0 : ℝ) 1,
        |tiltedPinnedBlock L.carrier.wilsonPlaq aSeq (R^[k] x) (boxFull4D M₁) k
            (fun U ↦ Real.exp (τ * topRungRemainder L.carrier.wilsonPlaq aSeq (R^[k + 1] x)
              (R^[k] x) (boxFull4D M₁) k U))
            (topRungRemainder L.carrier.wilsonPlaq aSeq (R^[k + 1] x) (R^[k] x)
              (boxFull4D M₁) k) V - 2 * c_h| ≤ δ_f) ∧
      2 * δ_h + δ_f ≤ δ k)
    (hΔ : ∀ k, ∑ j ∈ Finset.range k, δ j ≤ Δ) (hΔκ : Δ < κ₀ * t) (hΔη : Δ < η₀) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) :=
  unboundedCold_of_entry_box_and_tiltedPinnedBlocks L hX0 hc hstep hstrict hsurj hX ht0 ht hκ₀
    (fun _ _ hx' hxx hx ↦ mul_sub_le_swapDefect4D_sub_of_le_defectSlope G
      L.carrier.continuous_wilsonPlaq (NeZero.pos M₁) hlo hfloor hx' hxx hx)
    hmargin0 hpin hΔ hΔκ hΔη

end

end Aperanton.UnboundedColdFromTheBandRateAndTheEntryBoxInSlopeForm4D
