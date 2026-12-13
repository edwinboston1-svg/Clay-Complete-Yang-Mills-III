/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.DobrushinComparisonWithWeightedRowsAndTheLadderWeight4D
import Aperanton.DressedDobrushinColdBase4D

/-!
# The half box against the full box: the mean of a base observable of the ladder
(`Aperanton.HalfBoxAgainstFullBoxMeanOfABaseObservableOfTheLadder4D`, `HFM1`, `HFM2`)

The operator's plan for S2 of 2026-12-10, Stage 2, the second act of the repair of the error
term of roots 1044, 1045 and 1049. The swap defect compares two half boxes with one full box.
On the links of the full base box the two half boxes are one weight, the split weight
`splitWeight W_half` of `Aperanton.DressedDobrushinColdBase4D`; an observable of the first half
has the same mean under the split weight as under the half box's own weight
(`gibbs_splitWeight_fst`). So the mismatch of the mean of a base observable between the half
box and the full box is one comparison of two weights on one set of links, and root 1055's
comparison with weighted rows reads it with no range condition.

## What it binds

The ladder weight `iterStapledBoltzmann4D` on `boxHalf4D L_c` and on `boxFull4D L_c`;
`splitWeight`, `halfProj0`, `splitWeight_weight`, `gibbs_splitWeight_fst`
(`Aperanton.DressedDobrushinColdBase4D`, stated there for every weight of the half box);
`Aperanton.Measure.Obs`, `OscBound`, `Discrep`, `gibbs`; root 1049's `KernelRatioCovBound`;
root 1055's `abs_gibbs_sub_gibbs_ladderWeight_le`.

## What it proves

1. **`HFM1` (`obs_comp_halfProj0`).** An observable of the half box read on the first half of
   the full box is an observable of the full box with the same bound.
2. **`HFM2` (`abs_gibbs_ladder_half_sub_full_le`).** THE MISMATCH OF THE MEAN OF A BASE
   OBSERVABLE. FROM a bound `ε` of the fibre covariance of the kernel ratios of the bottom rung
   on the FULL base box whose rows in the positive weights `w` are at most `α < 1` after the
   factor `exp (4 |aSeq 0| b)`, and a discrepancy `bd ℓ ≤ B * w ℓ` between the one-link
   conditionals of the full box's ladder weight and of the split weight of the half box's: the
   mean of a base observable `g₀` under the half box's ladder weight is within
   `B * (Σ_ℓ w ℓ * d ℓ) / (1 - α)` of the mean of `g₀` read on the first half under the full
   box's ladder weight, `d` the oscillation of that reading. The bound does not carry the
   number of the links: with weights that grow from the observable to the seam it is the
   size of the discrepancy at the seam in those weights.

## Its strength

`HFM1` has no hypothesis beyond its own. `HFM2` holds FROM the covariance bound on the full box
and the discrepancy bound; neither is proved here. No statement about the swap defect is
proved here. The acts after it: the pinned block of one fine plaquette as a base observable on
the two boxes, with its oscillation and with the difference of the two boxes' pinned blocks;
the discrepancy of the split and the full ladder weights through root 1049's one-link
conditional as a fibre mean; the slope of the swap defect in the coupling as the sum of these
mismatches, at every coupling up to the entrance. The count read from root 961 stays seven.
-/

set_option autoImplicit false

namespace Aperanton.HalfBoxAgainstFullBoxMeanOfABaseObservableOfTheLadder4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.IteratedLadderMixedSecondDiffAndDobrushin4D
open Aperanton.CoarseTimeSeamDefectComparison4D
open Aperanton.SwapDefectFromTheConditionedFibreAtTheReferenceField4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.DobrushinComparisonWithWeightedRowsAndTheLadderWeight4D

noncomputable section

/-! ## Section 1 (`HFM1`). An observable of the half box on the full box -/

/-- **`HFM1` (`obs_comp_halfProj0`).** An observable of the half box read on the first half
    of the full box is an observable of the full box with the same bound. -/
theorem obs_comp_halfProj0 (G : Type*) [MeasurableSpace G] (L_c : ℕ) [NeZero L_c]
    {g₀ : (Link4D (boxHalf4D L_c) → G) → ℝ} {K : ℝ} (hg₀ : Aperanton.Measure.Obs g₀ K) :
    Aperanton.Measure.Obs (fun V : Link4D (boxFull4D L_c) → G ↦ g₀ (halfProj0 G L_c V)) K := by
  have hm0 : Measurable (halfProj0 G L_c) :=
    measurable_pi_iff.mpr fun e ↦ measurable_pi_apply (embedSite0 L_c e.1, e.2)
  exact ⟨hg₀.meas.comp hm0, fun V ↦ hg₀.bd (halfProj0 G L_c V)⟩

/-! ## Section 2 (`HFM2`). The mismatch of the mean of a base observable -/

/-- **`HFM2` (`abs_gibbs_ladder_half_sub_full_le`).** THE MEAN OF A BASE OBSERVABLE ON THE HALF
    BOX AGAINST ITS MEAN ON THE FULL BOX. FROM a bound `ε` of the fibre covariance of the
    kernel ratios of the bottom rung on the full base box with weighted rows at most `α < 1`,
    and a discrepancy `bd ℓ ≤ B * w ℓ` between the one-link conditionals of the full box's
    ladder weight and of the split weight of the half box's ladder weight: the two means of
    `g₀` differ by at most `B * (Σ_ℓ w ℓ * d ℓ) / (1 - α)`. -/
theorem abs_gibbs_ladder_half_sub_full_le (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) {b : ℝ}
    (hb : ∀ g, |s g| ≤ b) (aSeq : ℕ → ℝ) (β₀ : ℝ) (L_c : ℕ) [NeZero L_c] (r : ℕ)
    {ε : Link4D (boxFull4D L_c) → Link4D (boxFull4D L_c) → ℝ} (hε : ∀ ℓ ℓ', 0 ≤ ε ℓ ℓ')
    (hcov : KernelRatioCovBound G s aSeq β₀ (boxFull4D L_c) r ε)
    (w : Link4D (boxFull4D L_c) → ℝ) (hw : ∀ ℓ, 0 < w ℓ) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < 1)
    (hrow : ∀ ℓ, ∑ ℓ', Real.exp (4 * (|aSeq 0| * b)) * ε ℓ ℓ' * w ℓ' ≤ α * w ℓ)
    (bd : Link4D (boxFull4D L_c) → ℝ)
    (hbd : Aperanton.Measure.Discrep (probHaar G)
      (iterStapledBoltzmann4D G s aSeq β₀ (boxFull4D L_c) (r + 1))
      (splitWeight (iterStapledBoltzmann4D G s aSeq β₀ (boxHalf4D L_c) (r + 1))) bd)
    {g₀ : (Link4D (boxHalf4D L_c) → G) → ℝ} {K : ℝ} (hg₀ : Aperanton.Measure.Obs g₀ K)
    (d : Link4D (boxFull4D L_c) → ℝ)
    (hfd : Aperanton.Measure.OscBound
      (fun V : Link4D (boxFull4D L_c) → G ↦ g₀ (halfProj0 G L_c V)) d)
    (B : ℝ) (hB0 : 0 ≤ B) (hbB : ∀ ℓ, bd ℓ ≤ B * w ℓ) :
    |Aperanton.Measure.gibbs (probHaar G)
          (iterStapledBoltzmann4D G s aSeq β₀ (boxHalf4D L_c) (r + 1)) g₀ -
        Aperanton.Measure.gibbs (probHaar G)
          (iterStapledBoltzmann4D G s aSeq β₀ (boxFull4D L_c) (r + 1))
          (fun V ↦ g₀ (halfProj0 G L_c V))| ≤
      B * (∑ ℓ, w ℓ * d ℓ) / (1 - α) := by
  obtain ⟨m, M, hWh⟩ := weight_of_continuous_pos
    (continuous_iterStapledBoltzmann4D' G hs aSeq β₀ (boxHalf4D L_c) (r + 1))
    (fun V ↦ iterStapledBoltzmann4D_pos' G hs aSeq β₀ (boxHalf4D L_c) (r + 1) V)
  rw [← gibbs_splitWeight_fst hWh hg₀]
  exact abs_gibbs_sub_gibbs_ladderWeight_le G hs hb aSeq β₀ (boxFull4D L_c) r hε hcov w hw
    hα0 hα1 hrow (splitWeight_weight hWh) bd hbd (obs_comp_halfProj0 G L_c hg₀) d hfd B hB0
    hbB

end

end Aperanton.HalfBoxAgainstFullBoxMeanOfABaseObservableOfTheLadder4D
