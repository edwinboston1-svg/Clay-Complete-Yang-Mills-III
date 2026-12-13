/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MeanSquareSweepCovarianceAndComparisonAlongAFamilyOfWeights4D
import Aperanton.SplitWeightConditionalAndDiscrepancyFromFibreMeanMatch4D

/-!
# The two fibre hypotheses of the ladder in mean-square form, and the half box against the full
box read from them
(`Aperanton.LadderFibreHypothesesInMeanSquareAndHalfBoxAgainstFullBox4D`, `LMS1` to `LMS6`)

The operator's order of 2026-12-10 for S2, its second half: `KernelRatioCovBound` (root 1049) and
`FibreMeanMatch` (root 1058) restated in mean-square form, and the half box against the full box
(roots 1056, 1058) read from root 1064's comparison. Root 1049's hypothesis is a bound of a
fibre covariance at every base field and every pair of values; root 1058's is a two-sided ratio
of two fibre means at every base field and every value. Both are suprema. Here each is a mean
square under a weight on the base fields.

## What it binds

Root 1064's `msDev`, `MSOscBound`, `MSInterdep`, `tiltW`, `comparison_meanSquare_segment`,
`msOscBound_of_oscBound`; the ladder weight `iterStapledBoltzmann4D` with root 1058's
`ladder_update_eq` (the update ratio of the ladder weight at a link is the fibre mean of the
kernel ratio of the link); `splitWeight`, `halfProj0`, `halfProj1`, `gibbs_splitWeight_fst`
(`DressedDobrushinColdBase4D`); root 1056's `obs_comp_halfProj0`; root 1058's `FibreMeanMatch`.

## What it proves

1. **`LMS1` (`sub_condExp_eq_neg_integral`, `abs_sub_condExp_le_of_update`,
   `sqrt_msDev_le_of_abs_le`).** The deviation of an observable at a site is minus the
   conditional mean of its change at the site; a bound of that change at every value is a bound
   of the root mean square deviation.
2. **`LMS2` (`seamLog`, `seamSegment`, `KernelRatioCovBoundMS`, `FibreMeanMatchMS`).** THE TWO
   HYPOTHESES IN MEAN-SQUARE FORM. `seamLog` is the logarithm of the ratio of the split weight
   of the half box's ladder weight and the full box's ladder weight; `seamSegment lam` is the
   weight `full ^ (1 - lam) * split ^ lam`. `KernelRatioCovBoundMS C`: the mean-square sweep
   inequality `MSInterdep` of every weight of the segment, with the matrix `C`.
   `FibreMeanMatchMS b`: the root mean square deviation of `seamLog` at the link `ℓ`, under
   every weight of the segment, is at most `b ℓ`.
3. **`LMS3` (`stepFibreMean_linkKerRatio_pos`, `seamLog_update_embed0`,
   `seamLog_update_embed1`).** WHAT `seamLog` READS AT A LINK: a change of one link of the full
   box changes `seamLog` by `log nH - log nF`, `nF` the fibre mean of the kernel ratio of the
   link on the full box and `nH` its fibre mean on the half box that holds the link.
4. **`LMS4` (`seamLog_sub_condExp_embed0`, `seamLog_sub_condExp_embed1`).** THE DEVIATION OF
   `seamLog` AT A LINK is minus the conditional mean, over the value of the link, of
   `log nH - log nF`: `FibreMeanMatchMS` is the mean square under the weight of the conditional
   mean of the logarithm of the ratio of the two boxes' fibre means.
5. **`LMS5` (`fibreMeanMatchMS_of_fibreMeanMatch`).** THE MEAN-SQUARE FORM ASKS LESS: FROM root
   1058's `FibreMeanMatch ρ₀ ρ₁`, `FibreMeanMatchMS` holds with `b = log ρ₀`, `log ρ₁`.
6. **`LMS6` (`abs_gibbs_ladder_half_sub_full_le_meanSquare`).** THE MEAN OF A BASE OBSERVABLE ON
   THE HALF BOX AGAINST ITS MEAN ON THE FULL BOX, IN MEAN-SQUARE FORM. FROM
   `KernelRatioCovBoundMS C` with rows `Σ_ℓ' C ℓ ℓ' * w ℓ' ≤ α * w ℓ`, `α < 1`, and
   `FibreMeanMatchMS b` with `b ℓ ≤ B * w ℓ`: for an observable `g₀` of the half box whose
   reading on the full box has oscillation `d`, the two means differ by at most
   `B * (Σ_ℓ w ℓ * d ℓ) / (1 - α)`.

## Its strength

`LMS1`, `LMS3`, `LMS4` have no hypothesis beyond the ones they name. `LMS5` holds FROM
`FibreMeanMatch`. `LMS6` holds FROM the two mean-square hypotheses; neither reads a supremum
over base fields or over values of a link. The two hypotheses are read on the segment between
the full box's ladder weight and the split weight, because root 1064's comparison of two
weights passes along a family that joins them. THE ACTS AFTER IT, BY NAME: a family that joins
the two weights through ladder weights (the couplings of the seam plaquettes and the kernels of
the seam links moved from the full box's to the half box's), on which `MSInterdep` is a
statement about a fibre; the sufficient form of `MSInterdep` in the chi-square distance of the
one-link conditionals; the weld from the mismatch of base observables to the slope of the swap
defect in the coupling. The count read from root 961 stays seven.
-/

set_option autoImplicit false

namespace Aperanton.Measure

open MeasureTheory Finset
open scoped BigOperators

/-! ## Section 1 (`LMS1`). The deviation at a site as a conditional mean of the change -/

section DeviationAtASite

variable {S : Type*} [Finite S] [DecidableEq S] {G : Type*} [MeasurableSpace G]
  {μ : MeasureTheory.Measure G} [IsProbabilityMeasure μ] [Nonempty G]

/-- **`LMS1` (`sub_condExp_eq_neg_integral`).** The deviation of an observable at a site is
    minus the conditional mean of its change at the site. -/
theorem sub_condExp_eq_neg_integral {W : (S → G) → ℝ} {m M : ℝ} (hW : Weight W m M) (ℓ : S)
    {f : (S → G) → ℝ} {K : ℝ} (hf : Obs f K) (ω : S → G) :
    f ω - condExp μ W ℓ f ω =
      -∫ g, cond μ W ℓ ω g * (f (Function.update ω ℓ g) - f ω) ∂μ := by
  rw [← condExp_const_sub_obs hW ℓ hf (f ω) ω, ← integral_neg]
  change ∫ g, cond μ W ℓ ω g * (f ω - f (Function.update ω ℓ g)) ∂μ =
    ∫ g, -(cond μ W ℓ ω g * (f (Function.update ω ℓ g) - f ω)) ∂μ
  apply integral_congr_ae
  filter_upwards with g
  ring

/-- **`LMS1` (`abs_sub_condExp_le_of_update`).** A bound of the change of an observable at a
    site, at every value, bounds its deviation at the site. -/
theorem abs_sub_condExp_le_of_update {W : (S → G) → ℝ} {m M : ℝ} (hW : Weight W m M) (ℓ : S)
    {f : (S → G) → ℝ} {K : ℝ} (hf : Obs f K) (ω : S → G) (D : ℝ)
    (h : ∀ g, |f (Function.update ω ℓ g) - f ω| ≤ D) : |f ω - condExp μ W ℓ f ω| ≤ D := by
  have : Fintype S := Fintype.ofFinite S
  have hobs : Obs (fun ω' ↦ f ω - f ω') (|f ω| + K) :=
    obs_sub_of_obs (obs_const_fun (f ω)) hf
  have hint := integrable_cond_mul_obs (μ := μ) hW ℓ hobs ω
  rw [← condExp_const_sub_obs hW ℓ hf (f ω) ω]
  change |∫ g, cond μ W ℓ ω g * (f ω - f (Function.update ω ℓ g)) ∂μ| ≤ D
  calc |∫ g, cond μ W ℓ ω g * (f ω - f (Function.update ω ℓ g)) ∂μ|
      ≤ ∫ g, |cond μ W ℓ ω g * (f ω - f (Function.update ω ℓ g))| ∂μ :=
        abs_integral_le_integral_abs
    _ ≤ ∫ g, cond μ W ℓ ω g * D ∂μ := by
        refine integral_mono hint.abs ((cond_integrable hW ℓ ω).mul_const D) fun g ↦ ?_
        have hc := cond_nonneg (μ := μ) hW ℓ ω g
        calc |cond μ W ℓ ω g * (f ω - f (Function.update ω ℓ g))|
            = cond μ W ℓ ω g * |f ω - f (Function.update ω ℓ g)| := by
              rw [abs_mul, abs_of_nonneg hc]
          _ ≤ cond μ W ℓ ω g * D :=
              mul_le_mul_of_nonneg_left (by rw [abs_sub_comm]; exact h g) hc
    _ = D := by rw [integral_mul_const, cond_integral hW ℓ ω, one_mul]

end DeviationAtASite

section DeviationBound

variable {S : Type*} [Fintype S] [DecidableEq S] {G : Type*} [MeasurableSpace G]
  {μ : MeasureTheory.Measure G} [IsProbabilityMeasure μ] [Nonempty G]

/-- **`LMS1` (`sqrt_msDev_le_of_abs_le`).** A bound of the deviation at every configuration
    bounds the root mean square deviation. -/
theorem sqrt_msDev_le_of_abs_le {W : (S → G) → ℝ} {m M : ℝ} (hW : Weight W m M) (ℓ : S)
    {f : (S → G) → ℝ} {K : ℝ} (hf : Obs f K) (D : ℝ)
    (h : ∀ ω, |f ω - condExp μ W ℓ f ω| ≤ D) : Real.sqrt (msDev μ W ℓ f) ≤ D := by
  obtain ⟨ω₀⟩ : Nonempty (S → G) := ⟨fun _ ↦ Classical.arbitrary G⟩
  have hD0 : 0 ≤ D := le_trans (abs_nonneg _) (h ω₀)
  have hsq : msDev μ W ℓ f ≤ D ^ 2 :=
    gibbs_le_of_le hW (obs_dev_sq hW ℓ hf) (D ^ 2) fun ω ↦
      sq_le_sq' (abs_le.mp (h ω)).1 (abs_le.mp (h ω)).2
  calc Real.sqrt (msDev μ W ℓ f) ≤ Real.sqrt (D ^ 2) := Real.sqrt_le_sqrt hsq
    _ = D := Real.sqrt_sq hD0

end DeviationBound

end Aperanton.Measure

namespace Aperanton.LadderFibreHypothesesInMeanSquareAndHalfBoxAgainstFullBox4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.MixedSecondDifferenceOfTheIntegratedSliceIsAFibreCovariance4D
open Aperanton.IteratedLadderMixedSecondDiffAndDobrushin4D
open Aperanton.CoarseTimeSeamDefectComparison4D
open Aperanton.SwapDefectFromTheConditionedFibreAtTheReferenceField4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.DobrushinComparisonWithWeightedRowsAndTheLadderWeight4D
open Aperanton.HalfBoxAgainstFullBoxMeanOfABaseObservableOfTheLadder4D
open Aperanton.SplitWeightConditionalAndDiscrepancyFromFibreMeanMatch4D

noncomputable section

/-! ## Section 2 (`LMS2`). The two hypotheses in mean-square form -/

/-- **`LMS2` (`seamLog`).** The logarithm of the ratio of the split weight of the half box's
    ladder weight and the full box's ladder weight, at a field of the full box. -/
def seamLog (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ) (L_c : ℕ)
    [NeZero L_c] (r : ℕ) (V : Link4D (boxFull4D L_c) → G) : ℝ :=
  Real.log (splitWeight (iterStapledBoltzmann4D G s aSeq β₀ (boxHalf4D L_c) (r + 1)) V /
    iterStapledBoltzmann4D G s aSeq β₀ (boxFull4D L_c) (r + 1) V)

/-- **`LMS2` (`seamSegment`).** The segment between the full box's ladder weight (at `0`) and
    the split weight of the half box's ladder weight (at `1`). -/
def seamSegment (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (L_c : ℕ) [NeZero L_c] (r : ℕ) (lam : ℝ) : (Link4D (boxFull4D L_c) → G) → ℝ :=
  Aperanton.Measure.tiltW (iterStapledBoltzmann4D G s aSeq β₀ (boxFull4D L_c) (r + 1))
    (seamLog G s aSeq β₀ L_c r) lam

/-- **`LMS2` (`KernelRatioCovBoundMS`).** THE PAIR HYPOTHESIS OF THE LADDER IN MEAN-SQUARE FORM:
    under every weight of the segment, conditioning at a link `ℓ` raises the root mean square
    deviation at `ℓ' ≠ ℓ` of every bounded base observable by at most `C ℓ ℓ'` times its root
    mean square deviation at `ℓ`. -/
def KernelRatioCovBoundMS (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (L_c : ℕ) [NeZero L_c] (r : ℕ)
    (C : Link4D (boxFull4D L_c) → Link4D (boxFull4D L_c) → ℝ) : Prop :=
  ∀ lam ∈ Set.Icc (0 : ℝ) 1,
    Aperanton.Measure.MSInterdep (probHaar G) (seamSegment G s aSeq β₀ L_c r lam) C

/-- **`LMS2` (`FibreMeanMatchMS`).** THE MATCH OF THE FIBRE MEANS OF THE TWO BOXES IN
    MEAN-SQUARE FORM: under every weight of the segment, the root mean square deviation of
    `seamLog` at the link `ℓ` is at most `b ℓ`. -/
def FibreMeanMatchMS (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (L_c : ℕ) [NeZero L_c] (r : ℕ) (b : Link4D (boxFull4D L_c) → ℝ) : Prop :=
  ∀ lam ∈ Set.Icc (0 : ℝ) 1,
    Aperanton.Measure.MSOscBound (probHaar G) (seamSegment G s aSeq β₀ L_c r lam)
      (seamLog G s aSeq β₀ L_c r) b

/-! ## Section 3 (`LMS3`). What `seamLog` reads at a link -/

/-- **`LMS3` (`stepFibreMean_linkKerRatio_pos`).** The fibre mean of the kernel ratio of a link
    is positive: it is the update ratio of the ladder weight. -/
theorem stepFibreMean_linkKerRatio_pos (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ)
    (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) (V : Link4D Nc → G)
    (ℓ : Link4D Nc) (g : G) :
    0 < stepFibreMean G s (aSeq 0) (ladderUpperWeight G s aSeq β₀ Nc r) V
      (fun U ↦ linkKerRatio G s (aSeq 0) ℓ (V ℓ) g U) := by
  have hV := iterStapledBoltzmann4D_pos' G hs aSeq β₀ Nc (r + 1) V
  have hU := iterStapledBoltzmann4D_pos' G hs aSeq β₀ Nc (r + 1) (Function.update V ℓ g)
  rw [ladder_update_eq G hs aSeq β₀ Nc r V ℓ g] at hU
  exact (mul_pos_iff_of_pos_left hV).mp hU

/-- The logarithm of the ratio after a change of a link of the first half. -/
theorem log_seam_alg0 {A B F nH nF : ℝ} (hA : 0 < A) (hB : 0 < B) (hF : 0 < F) (hnH : 0 < nH)
    (hnF : 0 < nF) :
    Real.log (A * nH * B / (F * nF)) = Real.log (A * B / F) + (Real.log nH - Real.log nF) := by
  have e1 : A * nH * B / (F * nF) = A * B / F * (nH / nF) := by
    rw [mul_right_comm, mul_div_mul_comm]
  rw [e1, Real.log_mul (div_pos (mul_pos hA hB) hF).ne' (div_pos hnH hnF).ne',
    Real.log_div hnH.ne' hnF.ne']

/-- The logarithm of the ratio after a change of a link of the second half. -/
theorem log_seam_alg1 {A B F nH nF : ℝ} (hA : 0 < A) (hB : 0 < B) (hF : 0 < F) (hnH : 0 < nH)
    (hnF : 0 < nF) :
    Real.log (A * (B * nH) / (F * nF)) = Real.log (A * B / F) + (Real.log nH - Real.log nF) := by
  have e1 : A * (B * nH) / (F * nF) = A * B / F * (nH / nF) := by
    rw [← mul_assoc, mul_div_mul_comm]
  rw [e1, Real.log_mul (div_pos (mul_pos hA hB) hF).ne' (div_pos hnH hnF).ne',
    Real.log_div hnH.ne' hnF.ne']

/-- **`LMS3` (`seamLog_update_embed0`).** A CHANGE OF A LINK OF THE FIRST HALF changes `seamLog`
    by the logarithm of the fibre mean of the kernel ratio of the link on the half box minus
    the logarithm of its fibre mean on the full box. -/
theorem seamLog_update_embed0 (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ) (L_c : ℕ)
    [NeZero L_c] (r : ℕ) (V : Link4D (boxFull4D L_c) → G) (e : Link4D (boxHalf4D L_c))
    (g : G) :
    seamLog G s aSeq β₀ L_c r (Function.update V (embedSite0 L_c e.1, e.2) g) =
      seamLog G s aSeq β₀ L_c r V +
        (Real.log (stepFibreMean G s (aSeq 0)
            (ladderUpperWeight G s aSeq β₀ (boxHalf4D L_c) r) (halfProj0 G L_c V)
            (fun U ↦ linkKerRatio G s (aSeq 0) e (halfProj0 G L_c V e) g U)) -
          Real.log (stepFibreMean G s (aSeq 0)
            (ladderUpperWeight G s aSeq β₀ (boxFull4D L_c) r) V
            (fun U ↦ linkKerRatio G s (aSeq 0)
              ((embedSite0 L_c e.1, e.2) : Link4D (boxFull4D L_c))
              (V (embedSite0 L_c e.1, e.2)) g U))) := by
  have hfV := iterStapledBoltzmann4D_pos' G hs aSeq β₀ (boxFull4D L_c) (r + 1) V
  have hh0 := iterStapledBoltzmann4D_pos' G hs aSeq β₀ (boxHalf4D L_c) (r + 1)
    (halfProj0 G L_c V)
  have hh1 := iterStapledBoltzmann4D_pos' G hs aSeq β₀ (boxHalf4D L_c) (r + 1)
    (halfProj1 G L_c V)
  have hnF := stepFibreMean_linkKerRatio_pos G hs aSeq β₀ (boxFull4D L_c) r V
    (embedSite0 L_c e.1, e.2) g
  have hnH := stepFibreMean_linkKerRatio_pos G hs aSeq β₀ (boxHalf4D L_c) r
    (halfProj0 G L_c V) e g
  unfold seamLog splitWeight
  rw [halfProj0_update_embed0, halfProj1_update_embed0,
    ladder_update_eq G hs aSeq β₀ (boxFull4D L_c) r V (embedSite0 L_c e.1, e.2) g,
    ladder_update_eq G hs aSeq β₀ (boxHalf4D L_c) r (halfProj0 G L_c V) e g]
  exact log_seam_alg0 hh0 hh1 hfV hnH hnF

/-- **`LMS3` (`seamLog_update_embed1`).** The same at a link of the second half. -/
theorem seamLog_update_embed1 (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ) (L_c : ℕ)
    [NeZero L_c] (r : ℕ) (V : Link4D (boxFull4D L_c) → G) (e : Link4D (boxHalf4D L_c))
    (g : G) :
    seamLog G s aSeq β₀ L_c r (Function.update V (embedSite1 L_c e.1, e.2) g) =
      seamLog G s aSeq β₀ L_c r V +
        (Real.log (stepFibreMean G s (aSeq 0)
            (ladderUpperWeight G s aSeq β₀ (boxHalf4D L_c) r) (halfProj1 G L_c V)
            (fun U ↦ linkKerRatio G s (aSeq 0) e (halfProj1 G L_c V e) g U)) -
          Real.log (stepFibreMean G s (aSeq 0)
            (ladderUpperWeight G s aSeq β₀ (boxFull4D L_c) r) V
            (fun U ↦ linkKerRatio G s (aSeq 0)
              ((embedSite1 L_c e.1, e.2) : Link4D (boxFull4D L_c))
              (V (embedSite1 L_c e.1, e.2)) g U))) := by
  have hfV := iterStapledBoltzmann4D_pos' G hs aSeq β₀ (boxFull4D L_c) (r + 1) V
  have hh0 := iterStapledBoltzmann4D_pos' G hs aSeq β₀ (boxHalf4D L_c) (r + 1)
    (halfProj0 G L_c V)
  have hh1 := iterStapledBoltzmann4D_pos' G hs aSeq β₀ (boxHalf4D L_c) (r + 1)
    (halfProj1 G L_c V)
  have hnF := stepFibreMean_linkKerRatio_pos G hs aSeq β₀ (boxFull4D L_c) r V
    (embedSite1 L_c e.1, e.2) g
  have hnH := stepFibreMean_linkKerRatio_pos G hs aSeq β₀ (boxHalf4D L_c) r
    (halfProj1 G L_c V) e g
  unfold seamLog splitWeight
  rw [halfProj0_update_embed1, halfProj1_update_embed1,
    ladder_update_eq G hs aSeq β₀ (boxFull4D L_c) r V (embedSite1 L_c e.1, e.2) g,
    ladder_update_eq G hs aSeq β₀ (boxHalf4D L_c) r (halfProj1 G L_c V) e g]
  exact log_seam_alg1 hh0 hh1 hfV hnH hnF

/-! ## Section 4 (`LMS4`). The deviation of `seamLog` at a link -/

/-- `seamLog` is a bounded observable. -/
theorem exists_obs_seamLog (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ) (L_c : ℕ)
    [NeZero L_c] (r : ℕ) :
    ∃ K : ℝ, Aperanton.Measure.Obs (seamLog G s aSeq β₀ L_c r) K := by
  obtain ⟨mf, Mf, hWf⟩ := weight_of_continuous_pos
    (continuous_iterStapledBoltzmann4D' G hs aSeq β₀ (boxFull4D L_c) (r + 1))
    (fun V ↦ iterStapledBoltzmann4D_pos' G hs aSeq β₀ (boxFull4D L_c) (r + 1) V)
  obtain ⟨mh, Mh, hWh⟩ := weight_of_continuous_pos
    (continuous_iterStapledBoltzmann4D' G hs aSeq β₀ (boxHalf4D L_c) (r + 1))
    (fun V ↦ iterStapledBoltzmann4D_pos' G hs aSeq β₀ (boxHalf4D L_c) (r + 1) V)
  exact ⟨_, Aperanton.Measure.obs_log_ratio hWf (splitWeight_weight hWh)⟩

/-- **`LMS4` (`seamLog_sub_condExp_embed0`).** THE DEVIATION OF `seamLog` AT A LINK OF THE FIRST
    HALF, under any weight on the fields of the full box, is minus the conditional mean over
    the value of the link of `log nH - log nF`. -/
theorem seamLog_sub_condExp_embed0 (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ)
    (β₀ : ℝ) (L_c : ℕ) [NeZero L_c] (r : ℕ) {Wt : (Link4D (boxFull4D L_c) → G) → ℝ}
    {m M : ℝ} (hWt : Aperanton.Measure.Weight Wt m M) (V : Link4D (boxFull4D L_c) → G)
    (e : Link4D (boxHalf4D L_c)) :
    seamLog G s aSeq β₀ L_c r V -
        Aperanton.Measure.condExp (probHaar G) Wt (embedSite0 L_c e.1, e.2)
          (seamLog G s aSeq β₀ L_c r) V =
      -∫ g, Aperanton.Measure.cond (probHaar G) Wt (embedSite0 L_c e.1, e.2) V g *
        (Real.log (stepFibreMean G s (aSeq 0)
            (ladderUpperWeight G s aSeq β₀ (boxHalf4D L_c) r) (halfProj0 G L_c V)
            (fun U ↦ linkKerRatio G s (aSeq 0) e (halfProj0 G L_c V e) g U)) -
          Real.log (stepFibreMean G s (aSeq 0)
            (ladderUpperWeight G s aSeq β₀ (boxFull4D L_c) r) V
            (fun U ↦ linkKerRatio G s (aSeq 0)
              ((embedSite0 L_c e.1, e.2) : Link4D (boxFull4D L_c))
              (V (embedSite0 L_c e.1, e.2)) g U))) ∂(probHaar G) := by
  obtain ⟨K, hK⟩ := exists_obs_seamLog G hs aSeq β₀ L_c r
  rw [Aperanton.Measure.sub_condExp_eq_neg_integral hWt (embedSite0 L_c e.1, e.2) hK V]
  refine congrArg Neg.neg (integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_))
  change Aperanton.Measure.cond (probHaar G) Wt (embedSite0 L_c e.1, e.2) V g *
      (seamLog G s aSeq β₀ L_c r (Function.update V (embedSite0 L_c e.1, e.2) g) -
        seamLog G s aSeq β₀ L_c r V) = _
  rw [seamLog_update_embed0 G hs aSeq β₀ L_c r V e g, add_sub_cancel_left]

/-- **`LMS4` (`seamLog_sub_condExp_embed1`).** The same at a link of the second half. -/
theorem seamLog_sub_condExp_embed1 (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ)
    (β₀ : ℝ) (L_c : ℕ) [NeZero L_c] (r : ℕ) {Wt : (Link4D (boxFull4D L_c) → G) → ℝ}
    {m M : ℝ} (hWt : Aperanton.Measure.Weight Wt m M) (V : Link4D (boxFull4D L_c) → G)
    (e : Link4D (boxHalf4D L_c)) :
    seamLog G s aSeq β₀ L_c r V -
        Aperanton.Measure.condExp (probHaar G) Wt (embedSite1 L_c e.1, e.2)
          (seamLog G s aSeq β₀ L_c r) V =
      -∫ g, Aperanton.Measure.cond (probHaar G) Wt (embedSite1 L_c e.1, e.2) V g *
        (Real.log (stepFibreMean G s (aSeq 0)
            (ladderUpperWeight G s aSeq β₀ (boxHalf4D L_c) r) (halfProj1 G L_c V)
            (fun U ↦ linkKerRatio G s (aSeq 0) e (halfProj1 G L_c V e) g U)) -
          Real.log (stepFibreMean G s (aSeq 0)
            (ladderUpperWeight G s aSeq β₀ (boxFull4D L_c) r) V
            (fun U ↦ linkKerRatio G s (aSeq 0)
              ((embedSite1 L_c e.1, e.2) : Link4D (boxFull4D L_c))
              (V (embedSite1 L_c e.1, e.2)) g U))) ∂(probHaar G) := by
  obtain ⟨K, hK⟩ := exists_obs_seamLog G hs aSeq β₀ L_c r
  rw [Aperanton.Measure.sub_condExp_eq_neg_integral hWt (embedSite1 L_c e.1, e.2) hK V]
  refine congrArg Neg.neg (integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_))
  change Aperanton.Measure.cond (probHaar G) Wt (embedSite1 L_c e.1, e.2) V g *
      (seamLog G s aSeq β₀ L_c r (Function.update V (embedSite1 L_c e.1, e.2) g) -
        seamLog G s aSeq β₀ L_c r V) = _
  rw [seamLog_update_embed1 G hs aSeq β₀ L_c r V e g, add_sub_cancel_left]

/-! ## Section 5 (`LMS5`). The mean-square form asks less than root 1058's -/

/-- Two positive numbers within the factor `ρ` of each other, both ways, have logarithms within
    `log ρ`. -/
theorem abs_log_sub_log_le {x y ρ : ℝ} (hx : 0 < x) (hy : 0 < y) (h1 : x ≤ ρ * y)
    (h2 : y ≤ ρ * x) : |Real.log y - Real.log x| ≤ Real.log ρ := by
  have hρ : 0 < ρ := (mul_pos_iff_of_pos_right hy).mp (lt_of_lt_of_le hx h1)
  have e1 : Real.log x ≤ Real.log ρ + Real.log y := by
    rw [← Real.log_mul hρ.ne' hy.ne']
    exact Real.log_le_log hx h1
  have e2 : Real.log y ≤ Real.log ρ + Real.log x := by
    rw [← Real.log_mul hρ.ne' hx.ne']
    exact Real.log_le_log hy h2
  rw [abs_le]
  constructor <;> linarith

/-- **`LMS5` (`fibreMeanMatchMS_of_fibreMeanMatch`).** THE MEAN-SQUARE FORM ASKS LESS. FROM the
    match of the fibre means of the two boxes within the factors `ρ₀`, `ρ₁` at every field and
    every value (root 1058's `FibreMeanMatch`), the mean-square match holds with the bound
    `log ρ₀ e` at the link `e` of the first half and `log ρ₁ e` at the link `e` of the second
    half. -/
theorem fibreMeanMatchMS_of_fibreMeanMatch (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ)
    (β₀ : ℝ) (L_c : ℕ) [NeZero L_c] (r : ℕ) {ρ₀ ρ₁ : Link4D (boxHalf4D L_c) → ℝ}
    (hmatch : FibreMeanMatch G s aSeq β₀ L_c r ρ₀ ρ₁) :
    FibreMeanMatchMS G s aSeq β₀ L_c r
      (fun ℓ ↦ Sum.elim (fun e ↦ Real.log (ρ₀ e)) (fun e ↦ Real.log (ρ₁ e))
        ((splitLinkEquiv L_c).symm ℓ)) := by
  obtain ⟨mf, Mf, hWf⟩ := weight_of_continuous_pos
    (continuous_iterStapledBoltzmann4D' G hs aSeq β₀ (boxFull4D L_c) (r + 1))
    (fun V ↦ iterStapledBoltzmann4D_pos' G hs aSeq β₀ (boxFull4D L_c) (r + 1) V)
  obtain ⟨K, hK⟩ := exists_obs_seamLog G hs aSeq β₀ L_c r
  intro lam _ ℓ
  have hWt : Aperanton.Measure.Weight (seamSegment G s aSeq β₀ L_c r lam)
      (mf * Real.exp (-(|lam| * K))) (Mf * Real.exp (|lam| * K)) :=
    Aperanton.Measure.weight_tiltW hWf hK lam
  obtain ⟨x, rfl⟩ := (splitLinkEquiv L_c).surjective ℓ
  simp only [Equiv.symm_apply_apply]
  rcases x with e | e
  · rw [Sum.elim_inl, splitLinkEquiv_inl]
    refine Aperanton.Measure.sqrt_msDev_le_of_abs_le hWt _ hK _ fun V ↦ ?_
    refine Aperanton.Measure.abs_sub_condExp_le_of_update hWt _ hK V _ fun g ↦ ?_
    rw [seamLog_update_embed0 G hs aSeq β₀ L_c r V e g, add_sub_cancel_left]
    exact abs_log_sub_log_le
      (stepFibreMean_linkKerRatio_pos G hs aSeq β₀ (boxFull4D L_c) r V
        (embedSite0 L_c e.1, e.2) g)
      (stepFibreMean_linkKerRatio_pos G hs aSeq β₀ (boxHalf4D L_c) r (halfProj0 G L_c V) e g)
      (hmatch e V g).1.1 (hmatch e V g).1.2
  · rw [Sum.elim_inr, splitLinkEquiv_inr]
    refine Aperanton.Measure.sqrt_msDev_le_of_abs_le hWt _ hK _ fun V ↦ ?_
    refine Aperanton.Measure.abs_sub_condExp_le_of_update hWt _ hK V _ fun g ↦ ?_
    rw [seamLog_update_embed1 G hs aSeq β₀ L_c r V e g, add_sub_cancel_left]
    exact abs_log_sub_log_le
      (stepFibreMean_linkKerRatio_pos G hs aSeq β₀ (boxFull4D L_c) r V
        (embedSite1 L_c e.1, e.2) g)
      (stepFibreMean_linkKerRatio_pos G hs aSeq β₀ (boxHalf4D L_c) r (halfProj1 G L_c V) e g)
      (hmatch e V g).2.1 (hmatch e V g).2.2

/-! ## Section 6 (`LMS6`). The half box against the full box, in mean-square form -/

/-- **`LMS6` (`abs_gibbs_ladder_half_sub_full_le_meanSquare`).** THE MEAN OF A BASE OBSERVABLE
    ON THE HALF BOX AGAINST ITS MEAN ON THE FULL BOX, IN MEAN-SQUARE FORM. FROM the mean-square
    pair hypothesis `KernelRatioCovBoundMS C` with rows in the positive weights `w` at most
    `α < 1`, and the mean-square match `FibreMeanMatchMS b` with `b ℓ ≤ B * w ℓ`: for an
    observable `g₀` of the half box whose reading on the first half of the full box has
    oscillation `d`, the mean of `g₀` under the half box's ladder weight and the mean of its
    reading under the full box's ladder weight differ by at most
    `B * (Σ_ℓ w ℓ * d ℓ) / (1 - α)`. -/
theorem abs_gibbs_ladder_half_sub_full_le_meanSquare (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ)
    (β₀ : ℝ) (L_c : ℕ) [NeZero L_c] (r : ℕ)
    (C : Link4D (boxFull4D L_c) → Link4D (boxFull4D L_c) → ℝ) (hC0 : ∀ ℓ ℓ', 0 ≤ C ℓ ℓ')
    (hC : KernelRatioCovBoundMS G s aSeq β₀ L_c r C) (w : Link4D (boxFull4D L_c) → ℝ)
    (hw : ∀ ℓ, 0 < w ℓ) {α : ℝ} (hα1 : α < 1) (hrow : ∀ ℓ, ∑ ℓ', C ℓ ℓ' * w ℓ' ≤ α * w ℓ)
    (b : Link4D (boxFull4D L_c) → ℝ) (hb : FibreMeanMatchMS G s aSeq β₀ L_c r b)
    {g₀ : (Link4D (boxHalf4D L_c) → G) → ℝ} {K : ℝ} (hg₀ : Aperanton.Measure.Obs g₀ K)
    (d : Link4D (boxFull4D L_c) → ℝ)
    (hfd : Aperanton.Measure.OscBound
      (fun V : Link4D (boxFull4D L_c) → G ↦ g₀ (halfProj0 G L_c V)) d)
    (B : ℝ) (hB0 : 0 ≤ B) (hbB : ∀ ℓ, b ℓ ≤ B * w ℓ) :
    |Aperanton.Measure.gibbs (probHaar G)
          (iterStapledBoltzmann4D G s aSeq β₀ (boxHalf4D L_c) (r + 1)) g₀ -
        Aperanton.Measure.gibbs (probHaar G)
          (iterStapledBoltzmann4D G s aSeq β₀ (boxFull4D L_c) (r + 1))
          (fun V ↦ g₀ (halfProj0 G L_c V))| ≤
      B * (∑ ℓ, w ℓ * d ℓ) / (1 - α) := by
  obtain ⟨mf, Mf, hWf⟩ := weight_of_continuous_pos
    (continuous_iterStapledBoltzmann4D' G hs aSeq β₀ (boxFull4D L_c) (r + 1))
    (fun V ↦ iterStapledBoltzmann4D_pos' G hs aSeq β₀ (boxFull4D L_c) (r + 1) V)
  obtain ⟨mh, Mh, hWh⟩ := weight_of_continuous_pos
    (continuous_iterStapledBoltzmann4D' G hs aSeq β₀ (boxHalf4D L_c) (r + 1))
    (fun V ↦ iterStapledBoltzmann4D_pos' G hs aSeq β₀ (boxHalf4D L_c) (r + 1) V)
  have hWs := splitWeight_weight hWh
  have hobs := obs_comp_halfProj0 G L_c hg₀
  rw [← gibbs_splitWeight_fst hWh hg₀]
  exact Aperanton.Measure.comparison_meanSquare_segment hWf hWs hobs C hC0 hC w hw α hα1 hrow d
    (fun lam _ ↦ Aperanton.Measure.msOscBound_of_oscBound
      (Aperanton.Measure.weight_tiltW hWf (Aperanton.Measure.obs_log_ratio hWf hWs) lam) hobs
      d hfd)
    b hb B hB0 hbB

end

end Aperanton.LadderFibreHypothesesInMeanSquareAndHalfBoxAgainstFullBox4D
