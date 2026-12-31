/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SlopeFromTheMeanSquareOscillationOfThePinnedBlock4D

/-!
# The slope of the swap defect from the second moment of the seam density
(`Aperanton.SlopeFromTheSecondMomentOfTheSeamDensity4D`, `SMD1` to `SMD6`)

The slope theorems of roots 1078 and 1094 compare the half box's coarsest law with the full
box's through an interdependence matrix with rows below one (hypotheses (a), (b)) and the
oscillations of the pinned block at every link (hypothesis (c)). The base box of the ladder is
a fixed finite set of links, and on it the comparison needs none of the three: the difference of
two Gibbs means is a covariance against the density of one weight in the other, and Schwarz'
inequality bounds it by one number of the pair of weights times one number of the observable.

## What it binds

`gibbs`, `Weight`, `Obs`, root 1064's `sq_gibbs_mul_le`, root 1085's `gibbs_centred_mul`,
`splitWeight` with `gibbs_splitWeight_fst`, `gibbs_splitWeight_snd` and
`measurePreserving_splitConfigEquiv`, `iterStapledBoltzmann4D` with
`iterStapledBoltzmann4D_partition_eq`, `swapDefect4D`, `defectSlope`, `pinnedBlock`, root 1094's
`defectSlope_eq_brackets_add_mismatch`.

## What it proves

1. **`SMD1` (`obs_weight_ratio`, `gibbs_ratio_eq`, `gibbs_ratio_pos`, `gibbs_ratio_mul`).** The
   ratio `W' / W` of two weights is an observable; its mean under `W` is `∫ W' / ∫ W`, positive;
   and `E_W[(W' / W) f] = E_W[W' / W] · E_{W'}[f]`.
2. **`SMD2` (`relDev`, `gibbsSD`, `abs_gibbs_sub_gibbs_le_relDev_mul_gibbsSD`).** THE COMPARISON
   BY ONE SECOND MOMENT. `|E_{W'}[f] - E_W[f]| ≤ relDev W W' · gibbsSD W f`, with `relDev W W'`
   the standard deviation of `W' / W` under `W` over its mean and `gibbsSD W f` the standard
   deviation of `f` under `W`.
3. **`SMD3` (`gibbsSD_splitWeight_fst`, `gibbsSD_splitWeight_snd`).** Under the split weight the
   standard deviation of a half-box observable read on one half is its standard deviation
   under the half box's own weight.
4. **`SMD4` (the four comparisons of the ladder).** The half box's mean of `g₀` against the
   full box's mean of `g₀` read on either half: at most
   `relDev W_full W_split · gibbsSD W_full (g₀ ∘ π)` (the full side), and at most
   `relDev W_split W_full · gibbsSD W_half g₀` (the split side).
5. **`SMD5` (`abs_defectSlope_le_of_relDev_full`, `abs_defectSlope_le_of_relDev_split`).** THE
   SLOPE WITH NO INTERDEPENDENCE MATRIX. On the side `2 ^ (r + 1) L_c`, FROM a bound `m` of the
   mismatch alone: `|slope| ≤ χ_f σ₀ + χ_f σ₁ + m` and `|slope| ≤ 2 χ_s σ_h + m`, with
   `χ_f = relDev W_full W_split`, `σ₀`, `σ₁` the standard deviations under the full box's
   coarsest law of the half box's pinned block of the plaquette sum read on the two halves,
   `χ_s = relDev W_split W_full` and `σ_h` the standard deviation of that pinned block under
   the half box's own coarsest law.
6. **`SMD6` (`integral_splitWeight`, `log_gibbs_seamDensity_eq_swapDefect4D`).** THE BOX TEST IS
   THE LOGARITHM OF THE MEAN OF THE SEAM DENSITY: for `0 ≤ β₀`,
   `log E_full[W_split / W_full] = swapDefect4D (2 ^ (r + 1) L_c)`. So `relDev W_full W_split`
   squared is `E_full[(W_split / W_full)²] · exp (-2 A) - 1`, `A` the box test.

## Its strength

`SMD1` to `SMD4` and `SMD6` take no hypothesis beyond continuity (and `0 ≤ β₀` in `SMD6`).
`SMD5` takes the mismatch (d) only. Hypotheses (a), (b), (c) of the paper's Theorem 8.21 are
replaced by two numbers of the base box: the relative standard deviation of the seam density
and the standard deviation of the pinned block. The count read from root 961 stays seven.
-/

set_option autoImplicit false

namespace Aperanton.Measure

open MeasureTheory Finset
open scoped BigOperators

noncomputable section

section SMDRatio

variable {S : Type*} {G : Type*} [MeasurableSpace G]

/-- **`SMD1` (`obs_weight_ratio`).** The ratio of two weights is an observable. -/
theorem obs_weight_ratio {W W' : (S → G) → ℝ} {m M m' M' : ℝ} (hW : Weight W m M)
    (hW' : Weight W' m' M') : Obs (fun ω ↦ W' ω / W ω) (M' / m) := by
  refine ⟨hW'.meas.div hW.meas, fun ω ↦ ?_⟩
  have hm := hW.mpos
  have hM' : 0 ≤ M' := le_trans hW'.mpos.le ((hW'.lo ω).trans (hW'.hi ω))
  have e : M' / m * m = M' := by field_simp
  rw [abs_div, abs_of_pos (lt_of_lt_of_le hW'.mpos (hW'.lo ω)),
    abs_of_pos (lt_of_lt_of_le hW.mpos (hW.lo ω)), div_le_iff₀ (lt_of_lt_of_le hW.mpos (hW.lo ω))]
  have h := mul_le_mul_of_nonneg_left (hW.lo ω) (div_nonneg hM' hm.le)
  linarith [hW'.hi ω]

end SMDRatio

section SMDGeneral

variable {S : Type*} [Fintype S] {G : Type*} [MeasurableSpace G]
  {μ : MeasureTheory.Measure G} [IsProbabilityMeasure μ] [Nonempty G]

omit [IsProbabilityMeasure μ] [Nonempty G] in
/-- **`SMD1` (`gibbs_ratio_eq`).** The mean of `W' / W` under `W` is the ratio of the two
    integrals. -/
theorem gibbs_ratio_eq {W W' : (S → G) → ℝ} {m M : ℝ} (hW : Weight W m M) :
    gibbs μ W (fun ω ↦ W' ω / W ω) = (∫ ω, W' ω ∂(conf μ)) / ∫ ω, W ω ∂(conf μ) := by
  have e2 : (fun ω ↦ W ω * (W' ω / W ω)) = W' := by
    funext ω
    have h := (lt_of_lt_of_le hW.mpos (hW.lo ω)).ne'
    field_simp
  simp only [gibbs]
  rw [e2]

/-- **`SMD1` (`gibbs_ratio_pos`).** The mean of `W' / W` under `W` is positive. -/
theorem gibbs_ratio_pos {W W' : (S → G) → ℝ} {m M m' M' : ℝ} (hW : Weight W m M)
    (hW' : Weight W' m' M') : 0 < gibbs μ W (fun ω ↦ W' ω / W ω) := by
  classical
  rw [gibbs_ratio_eq (μ := μ) (W' := W') hW]
  exact div_pos (integral_W_pos (μ := μ) hW') (integral_W_pos (μ := μ) hW)

/-- **`SMD1` (`gibbs_ratio_mul`).** `E_W[(W' / W) f] = E_W[W' / W] · E_{W'}[f]`. -/
theorem gibbs_ratio_mul {W W' : (S → G) → ℝ} {m M m' M' : ℝ} (hW : Weight W m M)
    (hW' : Weight W' m' M') (f : (S → G) → ℝ) :
    gibbs μ W (fun ω ↦ W' ω / W ω * f ω) =
      gibbs μ W (fun ω ↦ W' ω / W ω) * gibbs μ W' f := by
  classical
  have e1 : (fun ω ↦ W ω * (W' ω / W ω * f ω)) = fun ω ↦ W' ω * f ω := by
    funext ω
    have h := (lt_of_lt_of_le hW.mpos (hW.lo ω)).ne'
    field_simp
  have hZ : (∫ ω, W ω ∂(conf μ)) ≠ 0 := (integral_W_pos (μ := μ) hW).ne'
  have hZ' : (∫ ω, W' ω ∂(conf μ)) ≠ 0 := (integral_W_pos (μ := μ) hW').ne'
  rw [gibbs_ratio_eq (μ := μ) (W' := W') hW]
  simp only [gibbs]
  rw [e1]
  field_simp

/-- **`SMD2` (`relDev`).** THE RELATIVE STANDARD DEVIATION OF THE DENSITY of `W'` against `W`:
    the standard deviation of `W' / W` under `W` over its mean. -/
def relDev (μ : MeasureTheory.Measure G) (W W' : (S → G) → ℝ) : ℝ :=
  Real.sqrt (gibbs μ W (fun ω ↦ (W' ω / W ω - gibbs μ W (fun ω ↦ W' ω / W ω)) ^ 2)) /
    gibbs μ W (fun ω ↦ W' ω / W ω)

/-- **`SMD2` (`gibbsSD`).** The standard deviation of an observable under a weight. -/
def gibbsSD (μ : MeasureTheory.Measure G) (W f : (S → G) → ℝ) : ℝ :=
  Real.sqrt (gibbs μ W (fun ω ↦ (f ω - gibbs μ W f) ^ 2))

/-- **`SMD2` (`abs_gibbs_sub_gibbs_le_relDev_mul_gibbsSD`).** THE COMPARISON OF TWO WEIGHTS BY
    ONE SECOND MOMENT: `|E_{W'}[f] - E_W[f]| ≤ relDev W W' · gibbsSD W f`. -/
theorem abs_gibbs_sub_gibbs_le_relDev_mul_gibbsSD {W W' : (S → G) → ℝ} {m M m' M' : ℝ}
    (hW : Weight W m M) (hW' : Weight W' m' M') {f : (S → G) → ℝ} {K : ℝ} (hf : Obs f K) :
    |gibbs μ W' f - gibbs μ W f| ≤ relDev μ W W' * gibbsSD μ W f := by
  classical
  have hρ : Obs (fun ω ↦ W' ω / W ω) (M' / m) := obs_weight_ratio hW hW'
  have hR : 0 < gibbs μ W (fun ω ↦ W' ω / W ω) := gibbs_ratio_pos (μ := μ) hW hW'
  have ha : Obs (fun ω ↦ W' ω / W ω - gibbs μ W (fun ω ↦ W' ω / W ω)) _ :=
    obs_sub_of_obs hρ (obs_const_fun (gibbs μ W (fun ω ↦ W' ω / W ω)))
  have hb : Obs (fun ω ↦ f ω - gibbs μ W f) _ :=
    obs_sub_of_obs hf (obs_const_fun (gibbs μ W f))
  have hcs := sq_gibbs_mul_le (μ := μ) hW ha hb
  have hid := gibbs_centred_mul (μ := μ) hW hρ hf
  rw [gibbs_ratio_mul (μ := μ) hW hW' f] at hid
  have hga : 0 ≤ gibbs μ W
      (fun ω ↦ (W' ω / W ω - gibbs μ W (fun ω ↦ W' ω / W ω)) ^ 2) := by
    have h := gibbs_le_gibbs_msi (μ := μ) hW (obs_const_fun 0) (obs_sq_of_obs ha)
      (fun ω ↦ sq_nonneg _)
    rwa [gibbs_const_sbr (μ := μ) hW 0] at h
  have habs := Real.abs_le_sqrt hcs
  rw [Real.sqrt_mul hga, hid] at habs
  have hfac : gibbs μ W (fun ω ↦ W' ω / W ω) * gibbs μ W' f -
      gibbs μ W (fun ω ↦ W' ω / W ω) * gibbs μ W f =
      gibbs μ W (fun ω ↦ W' ω / W ω) * (gibbs μ W' f - gibbs μ W f) := by ring
  rw [hfac, abs_mul, abs_of_pos hR] at habs
  unfold relDev gibbsSD
  rw [div_mul_eq_mul_div, le_div_iff₀ hR]
  exact (mul_comm _ _).trans_le habs

end SMDGeneral

end

end Aperanton.Measure

namespace Aperanton.SlopeFromTheSecondMomentOfTheSeamDensity4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.Klitys
open Aperanton.ContinuumRungBridge4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.UnboundedCold Aperanton.RungOrbitUnboundedCold4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.ExteriorMeanJensenOntoLadderPyramid4D
open Aperanton.IteratedLadderMixedSecondDiffAndDobrushin4D
open Aperanton.CoarseTimeSeamDefectComparison4D
open Aperanton.LadderTrajectoryFirstDifferenceVarianceAndPatchFluctuation4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.HalfBoxAgainstFullBoxMeanOfABaseObservableOfTheLadder4D
open Aperanton.SplitWeightConditionalAndDiscrepancyFromFibreMeanMatch4D
open Aperanton.LadderFibreHypothesesInMeanSquareAndHalfBoxAgainstFullBox4D
open Aperanton.SwapDefectSlopeThroughThePinnedBlock4D
open Aperanton.SlopeOfTheSwapDefectFromTheMeanSquareComparison4D
open Aperanton.TheTwoMeanSquareHypothesesAtASoftBottomRung4D
open Aperanton.SlopeFromTheMeanSquareOscillationOfThePinnedBlock4D

noncomputable section

/-! ## Section 3 (`SMD3`). The standard deviation under the split weight -/

/-- **`SMD3` (`gibbsSD_splitWeight_fst`).** Under the split weight the standard deviation of a
    half-box observable read on the first half is its standard deviation under the half box's
    weight. -/
theorem gibbsSD_splitWeight_fst {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {L : ℕ} [NeZero L]
    {W_h : (Link4D (boxHalf4D L) → G) → ℝ} {m M : ℝ} (hW : Aperanton.Measure.Weight W_h m M)
    {g₀ : (Link4D (boxHalf4D L) → G) → ℝ} {K : ℝ} (hg₀ : Aperanton.Measure.Obs g₀ K) :
    Aperanton.Measure.gibbsSD (probHaar G) (splitWeight W_h)
        (fun V ↦ g₀ (halfProj0 G L V)) =
      Aperanton.Measure.gibbsSD (probHaar G) W_h g₀ := by
  unfold Aperanton.Measure.gibbsSD
  rw [gibbs_splitWeight_fst hW hg₀]
  exact congrArg Real.sqrt (gibbs_splitWeight_fst hW
    (Aperanton.Measure.obs_sq_of_obs (Aperanton.Measure.obs_sub_of_obs hg₀
      (Aperanton.Measure.obs_const_fun (Aperanton.Measure.gibbs (probHaar G) W_h g₀)))))

/-- **`SMD3` (`gibbsSD_splitWeight_snd`).** The same on the second half. -/
theorem gibbsSD_splitWeight_snd {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {L : ℕ} [NeZero L]
    {W_h : (Link4D (boxHalf4D L) → G) → ℝ} {m M : ℝ} (hW : Aperanton.Measure.Weight W_h m M)
    {g₀ : (Link4D (boxHalf4D L) → G) → ℝ} {K : ℝ} (hg₀ : Aperanton.Measure.Obs g₀ K) :
    Aperanton.Measure.gibbsSD (probHaar G) (splitWeight W_h)
        (fun V ↦ g₀ (halfProj1 G L V)) =
      Aperanton.Measure.gibbsSD (probHaar G) W_h g₀ := by
  unfold Aperanton.Measure.gibbsSD
  rw [gibbs_splitWeight_snd hW hg₀]
  exact congrArg Real.sqrt (gibbs_splitWeight_snd hW
    (Aperanton.Measure.obs_sq_of_obs (Aperanton.Measure.obs_sub_of_obs hg₀
      (Aperanton.Measure.obs_const_fun (Aperanton.Measure.gibbs (probHaar G) W_h g₀)))))

/-! ## Section 4 (`SMD4`). The half box against the full box by one second moment -/

/-- **`SMD4` (`abs_gibbs_ladder_half_sub_full_le_relDev_full`).** The full side, first half. -/
theorem abs_gibbs_ladder_half_sub_full_le_relDev_full (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {s : G → ℝ}
    (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ) (L_c : ℕ) [NeZero L_c] (r : ℕ)
    {g₀ : (Link4D (boxHalf4D L_c) → G) → ℝ} {K : ℝ} (hg₀ : Aperanton.Measure.Obs g₀ K) :
    |Aperanton.Measure.gibbs (probHaar G)
          (iterStapledBoltzmann4D G s aSeq β₀ (boxHalf4D L_c) (r + 1)) g₀ -
        Aperanton.Measure.gibbs (probHaar G)
          (iterStapledBoltzmann4D G s aSeq β₀ (boxFull4D L_c) (r + 1))
          (fun V ↦ g₀ (halfProj0 G L_c V))| ≤
      Aperanton.Measure.relDev (probHaar G)
          (iterStapledBoltzmann4D G s aSeq β₀ (boxFull4D L_c) (r + 1))
          (splitWeight (iterStapledBoltzmann4D G s aSeq β₀ (boxHalf4D L_c) (r + 1))) *
        Aperanton.Measure.gibbsSD (probHaar G)
          (iterStapledBoltzmann4D G s aSeq β₀ (boxFull4D L_c) (r + 1))
          (fun V ↦ g₀ (halfProj0 G L_c V)) := by
  obtain ⟨mf, Mf, hWf⟩ := weight_of_continuous_pos
    (continuous_iterStapledBoltzmann4D' G hs aSeq β₀ (boxFull4D L_c) (r + 1))
    (fun V ↦ iterStapledBoltzmann4D_pos' G hs aSeq β₀ (boxFull4D L_c) (r + 1) V)
  obtain ⟨mh, Mh, hWh⟩ := weight_of_continuous_pos
    (continuous_iterStapledBoltzmann4D' G hs aSeq β₀ (boxHalf4D L_c) (r + 1))
    (fun V ↦ iterStapledBoltzmann4D_pos' G hs aSeq β₀ (boxHalf4D L_c) (r + 1) V)
  have hWs := splitWeight_weight hWh
  rw [← gibbs_splitWeight_fst hWh hg₀]
  exact Aperanton.Measure.abs_gibbs_sub_gibbs_le_relDev_mul_gibbsSD hWf hWs
    (obs_comp_halfProj0 G L_c hg₀)

/-- **`SMD4` (`abs_gibbs_ladder_half_sub_full_le_relDev_full_snd`).** The full side, second
    half. -/
theorem abs_gibbs_ladder_half_sub_full_le_relDev_full_snd (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {s : G → ℝ}
    (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ) (L_c : ℕ) [NeZero L_c] (r : ℕ)
    {g₀ : (Link4D (boxHalf4D L_c) → G) → ℝ} {K : ℝ} (hg₀ : Aperanton.Measure.Obs g₀ K) :
    |Aperanton.Measure.gibbs (probHaar G)
          (iterStapledBoltzmann4D G s aSeq β₀ (boxHalf4D L_c) (r + 1)) g₀ -
        Aperanton.Measure.gibbs (probHaar G)
          (iterStapledBoltzmann4D G s aSeq β₀ (boxFull4D L_c) (r + 1))
          (fun V ↦ g₀ (halfProj1 G L_c V))| ≤
      Aperanton.Measure.relDev (probHaar G)
          (iterStapledBoltzmann4D G s aSeq β₀ (boxFull4D L_c) (r + 1))
          (splitWeight (iterStapledBoltzmann4D G s aSeq β₀ (boxHalf4D L_c) (r + 1))) *
        Aperanton.Measure.gibbsSD (probHaar G)
          (iterStapledBoltzmann4D G s aSeq β₀ (boxFull4D L_c) (r + 1))
          (fun V ↦ g₀ (halfProj1 G L_c V)) := by
  obtain ⟨mf, Mf, hWf⟩ := weight_of_continuous_pos
    (continuous_iterStapledBoltzmann4D' G hs aSeq β₀ (boxFull4D L_c) (r + 1))
    (fun V ↦ iterStapledBoltzmann4D_pos' G hs aSeq β₀ (boxFull4D L_c) (r + 1) V)
  obtain ⟨mh, Mh, hWh⟩ := weight_of_continuous_pos
    (continuous_iterStapledBoltzmann4D' G hs aSeq β₀ (boxHalf4D L_c) (r + 1))
    (fun V ↦ iterStapledBoltzmann4D_pos' G hs aSeq β₀ (boxHalf4D L_c) (r + 1) V)
  have hWs := splitWeight_weight hWh
  rw [← gibbs_splitWeight_snd hWh hg₀]
  exact Aperanton.Measure.abs_gibbs_sub_gibbs_le_relDev_mul_gibbsSD hWf hWs
    (obs_comp_halfProj1 G L_c hg₀)

/-- **`SMD4` (`abs_gibbs_ladder_half_sub_full_le_relDev_split`).** The split side, first half:
    the standard deviation is the one of the half box's own weight. -/
theorem abs_gibbs_ladder_half_sub_full_le_relDev_split (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {s : G → ℝ}
    (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ) (L_c : ℕ) [NeZero L_c] (r : ℕ)
    {g₀ : (Link4D (boxHalf4D L_c) → G) → ℝ} {K : ℝ} (hg₀ : Aperanton.Measure.Obs g₀ K) :
    |Aperanton.Measure.gibbs (probHaar G)
          (iterStapledBoltzmann4D G s aSeq β₀ (boxHalf4D L_c) (r + 1)) g₀ -
        Aperanton.Measure.gibbs (probHaar G)
          (iterStapledBoltzmann4D G s aSeq β₀ (boxFull4D L_c) (r + 1))
          (fun V ↦ g₀ (halfProj0 G L_c V))| ≤
      Aperanton.Measure.relDev (probHaar G)
          (splitWeight (iterStapledBoltzmann4D G s aSeq β₀ (boxHalf4D L_c) (r + 1)))
          (iterStapledBoltzmann4D G s aSeq β₀ (boxFull4D L_c) (r + 1)) *
        Aperanton.Measure.gibbsSD (probHaar G)
          (iterStapledBoltzmann4D G s aSeq β₀ (boxHalf4D L_c) (r + 1)) g₀ := by
  obtain ⟨mf, Mf, hWf⟩ := weight_of_continuous_pos
    (continuous_iterStapledBoltzmann4D' G hs aSeq β₀ (boxFull4D L_c) (r + 1))
    (fun V ↦ iterStapledBoltzmann4D_pos' G hs aSeq β₀ (boxFull4D L_c) (r + 1) V)
  obtain ⟨mh, Mh, hWh⟩ := weight_of_continuous_pos
    (continuous_iterStapledBoltzmann4D' G hs aSeq β₀ (boxHalf4D L_c) (r + 1))
    (fun V ↦ iterStapledBoltzmann4D_pos' G hs aSeq β₀ (boxHalf4D L_c) (r + 1) V)
  have hWs := splitWeight_weight hWh
  have h := Aperanton.Measure.abs_gibbs_sub_gibbs_le_relDev_mul_gibbsSD (μ := probHaar G) hWs hWf
    (obs_comp_halfProj0 G L_c hg₀)
  rw [gibbs_splitWeight_fst hWh hg₀, gibbsSD_splitWeight_fst hWh hg₀, abs_sub_comm] at h
  exact h

/-- **`SMD4` (`abs_gibbs_ladder_half_sub_full_le_relDev_split_snd`).** The split side, second
    half. -/
theorem abs_gibbs_ladder_half_sub_full_le_relDev_split_snd (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {s : G → ℝ}
    (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ) (L_c : ℕ) [NeZero L_c] (r : ℕ)
    {g₀ : (Link4D (boxHalf4D L_c) → G) → ℝ} {K : ℝ} (hg₀ : Aperanton.Measure.Obs g₀ K) :
    |Aperanton.Measure.gibbs (probHaar G)
          (iterStapledBoltzmann4D G s aSeq β₀ (boxHalf4D L_c) (r + 1)) g₀ -
        Aperanton.Measure.gibbs (probHaar G)
          (iterStapledBoltzmann4D G s aSeq β₀ (boxFull4D L_c) (r + 1))
          (fun V ↦ g₀ (halfProj1 G L_c V))| ≤
      Aperanton.Measure.relDev (probHaar G)
          (splitWeight (iterStapledBoltzmann4D G s aSeq β₀ (boxHalf4D L_c) (r + 1)))
          (iterStapledBoltzmann4D G s aSeq β₀ (boxFull4D L_c) (r + 1)) *
        Aperanton.Measure.gibbsSD (probHaar G)
          (iterStapledBoltzmann4D G s aSeq β₀ (boxHalf4D L_c) (r + 1)) g₀ := by
  obtain ⟨mf, Mf, hWf⟩ := weight_of_continuous_pos
    (continuous_iterStapledBoltzmann4D' G hs aSeq β₀ (boxFull4D L_c) (r + 1))
    (fun V ↦ iterStapledBoltzmann4D_pos' G hs aSeq β₀ (boxFull4D L_c) (r + 1) V)
  obtain ⟨mh, Mh, hWh⟩ := weight_of_continuous_pos
    (continuous_iterStapledBoltzmann4D' G hs aSeq β₀ (boxHalf4D L_c) (r + 1))
    (fun V ↦ iterStapledBoltzmann4D_pos' G hs aSeq β₀ (boxHalf4D L_c) (r + 1) V)
  have hWs := splitWeight_weight hWh
  have h := Aperanton.Measure.abs_gibbs_sub_gibbs_le_relDev_mul_gibbsSD (μ := probHaar G) hWs hWf
    (obs_comp_halfProj1 G L_c hg₀)
  rw [gibbs_splitWeight_snd hWh hg₀, gibbsSD_splitWeight_snd hWh hg₀, abs_sub_comm] at h
  exact h

/-! ## Section 5 (`SMD5`). The slope with no interdependence matrix -/

/-- **`SMD5` (`abs_defectSlope_le_of_relDev_full`).** THE SLOPE FROM THE SECOND MOMENT OF THE
    SEAM DENSITY, THE FULL SIDE. On the side `2 ^ (r + 1) L_c`, FROM a bound `m` of the mismatch:
    `|slope| ≤ χ_f σ₀ + χ_f σ₁ + m`, `χ_f` the relative standard deviation of the split weight
    against the full box's coarsest weight, `σ₀`, `σ₁` the standard deviations, under the full
    box's coarsest law, of the half box's pinned block of the plaquette sum read on the two
    halves. -/
theorem abs_defectSlope_le_of_relDev_full (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ)
    (β₀ : ℝ) (L_c : ℕ) [NeZero L_c] (r : ℕ) {m : ℝ}
    (hmis : |Aperanton.Measure.gibbs (probHaar G)
          (iterStapledBoltzmann4D G s aSeq β₀ (boxFull4D L_c) (r + 1))
          (fun V ↦ pinnedBlock s aSeq β₀ (boxHalf4D L_c) (r + 1) (plaqSum s)
            (halfProj0 G L_c V)) +
        Aperanton.Measure.gibbs (probHaar G)
          (iterStapledBoltzmann4D G s aSeq β₀ (boxFull4D L_c) (r + 1))
          (fun V ↦ pinnedBlock s aSeq β₀ (boxHalf4D L_c) (r + 1) (plaqSum s)
            (halfProj1 G L_c V)) -
        Aperanton.Measure.gibbs (probHaar G)
          (iterStapledBoltzmann4D G s aSeq β₀ (boxFull4D L_c) (r + 1))
          (pinnedBlock s aSeq β₀ (boxFull4D L_c) (r + 1) (plaqSum s))| ≤ m) :
    |defectSlope s β₀ (2 ^ (r + 1) * L_c)| ≤
      Aperanton.Measure.relDev (probHaar G)
          (iterStapledBoltzmann4D G s aSeq β₀ (boxFull4D L_c) (r + 1))
          (splitWeight (iterStapledBoltzmann4D G s aSeq β₀ (boxHalf4D L_c) (r + 1))) *
        Aperanton.Measure.gibbsSD (probHaar G)
          (iterStapledBoltzmann4D G s aSeq β₀ (boxFull4D L_c) (r + 1))
          (fun V ↦ pinnedBlock s aSeq β₀ (boxHalf4D L_c) (r + 1) (plaqSum s)
            (halfProj0 G L_c V)) +
      Aperanton.Measure.relDev (probHaar G)
          (iterStapledBoltzmann4D G s aSeq β₀ (boxFull4D L_c) (r + 1))
          (splitWeight (iterStapledBoltzmann4D G s aSeq β₀ (boxHalf4D L_c) (r + 1))) *
        Aperanton.Measure.gibbsSD (probHaar G)
          (iterStapledBoltzmann4D G s aSeq β₀ (boxFull4D L_c) (r + 1))
          (fun V ↦ pinnedBlock s aSeq β₀ (boxHalf4D L_c) (r + 1) (plaqSum s)
            (halfProj1 G L_c V)) + m := by
  obtain ⟨K, hK⟩ := exists_obs_of_continuous
    (continuous_pinnedBlock G hs aSeq β₀ (boxHalf4D L_c) (r + 1)
      (continuous_plaqSum (N := scaleBox4D (r + 1) (boxHalf4D L_c)) hs))
  have h0 := abs_gibbs_ladder_half_sub_full_le_relDev_full G hs aSeq β₀ L_c r hK
  have h1 := abs_gibbs_ladder_half_sub_full_le_relDev_full_snd G hs aSeq β₀ L_c r hK
  rw [defectSlope_eq_brackets_add_mismatch G hs aSeq β₀ L_c r]
  have e0 := abs_le.mp h0
  have e1 := abs_le.mp h1
  have em := abs_le.mp hmis
  rw [abs_le]
  constructor <;> linarith [e0.1, e0.2, e1.1, e1.2, em.1, em.2]

/-- **`SMD5` (`abs_defectSlope_le_of_relDev_split`).** THE SPLIT SIDE:
    `|slope| ≤ 2 χ_s σ_h + m`, `χ_s` the relative standard deviation of the full box's coarsest
    weight against the split weight, `σ_h` the standard deviation, under the half box's own
    coarsest law, of its pinned block of the plaquette sum. -/
theorem abs_defectSlope_le_of_relDev_split (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ)
    (β₀ : ℝ) (L_c : ℕ) [NeZero L_c] (r : ℕ) {m : ℝ}
    (hmis : |Aperanton.Measure.gibbs (probHaar G)
          (iterStapledBoltzmann4D G s aSeq β₀ (boxFull4D L_c) (r + 1))
          (fun V ↦ pinnedBlock s aSeq β₀ (boxHalf4D L_c) (r + 1) (plaqSum s)
            (halfProj0 G L_c V)) +
        Aperanton.Measure.gibbs (probHaar G)
          (iterStapledBoltzmann4D G s aSeq β₀ (boxFull4D L_c) (r + 1))
          (fun V ↦ pinnedBlock s aSeq β₀ (boxHalf4D L_c) (r + 1) (plaqSum s)
            (halfProj1 G L_c V)) -
        Aperanton.Measure.gibbs (probHaar G)
          (iterStapledBoltzmann4D G s aSeq β₀ (boxFull4D L_c) (r + 1))
          (pinnedBlock s aSeq β₀ (boxFull4D L_c) (r + 1) (plaqSum s))| ≤ m) :
    |defectSlope s β₀ (2 ^ (r + 1) * L_c)| ≤
      2 * (Aperanton.Measure.relDev (probHaar G)
          (splitWeight (iterStapledBoltzmann4D G s aSeq β₀ (boxHalf4D L_c) (r + 1)))
          (iterStapledBoltzmann4D G s aSeq β₀ (boxFull4D L_c) (r + 1)) *
        Aperanton.Measure.gibbsSD (probHaar G)
          (iterStapledBoltzmann4D G s aSeq β₀ (boxHalf4D L_c) (r + 1))
          (pinnedBlock s aSeq β₀ (boxHalf4D L_c) (r + 1) (plaqSum s))) + m := by
  obtain ⟨K, hK⟩ := exists_obs_of_continuous
    (continuous_pinnedBlock G hs aSeq β₀ (boxHalf4D L_c) (r + 1)
      (continuous_plaqSum (N := scaleBox4D (r + 1) (boxHalf4D L_c)) hs))
  have h0 := abs_gibbs_ladder_half_sub_full_le_relDev_split G hs aSeq β₀ L_c r hK
  have h1 := abs_gibbs_ladder_half_sub_full_le_relDev_split_snd G hs aSeq β₀ L_c r hK
  rw [defectSlope_eq_brackets_add_mismatch G hs aSeq β₀ L_c r]
  have e0 := abs_le.mp h0
  have e1 := abs_le.mp h1
  have em := abs_le.mp hmis
  rw [abs_le]
  constructor <;> linarith [e0.1, e0.2, e1.1, e1.2, em.1, em.2]

/-! ## Section 6 (`SMD6`). The box test is the logarithm of the mean of the seam density -/

/-- **`SMD6` (`integral_splitWeight`).** The integral of the split weight is the square of the
    integral of the half box's weight. -/
theorem integral_splitWeight (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (L : ℕ) [NeZero L]
    (W_h : (Link4D (boxHalf4D L) → G) → ℝ) :
    (∫ V, splitWeight W_h V ∂(Aperanton.Measure.conf (probHaar G))) =
      (∫ U, W_h U ∂(Aperanton.Measure.conf (probHaar G))) *
        ∫ U, W_h U ∂(Aperanton.Measure.conf (probHaar G)) := by
  have hmp := measurePreserving_splitConfigEquiv G L
  rw [← hmp.integral_comp' (splitWeight W_h)]
  have heq : (fun p : (Link4D (boxHalf4D L) → G) × (Link4D (boxHalf4D L) → G) ↦
      splitWeight W_h (splitConfigEquiv G L p)) = fun p ↦ W_h p.1 * W_h p.2 := by
    funext p
    unfold splitWeight halfProj0 halfProj1
    rw [MeasurableEquiv.symm_apply_apply]
  rw [heq]
  exact MeasureTheory.integral_prod_mul (μ := Aperanton.Measure.conf (probHaar G))
    (ν := Aperanton.Measure.conf (probHaar G)) W_h W_h

/-- **`SMD6` (`log_gibbs_seamDensity_eq_swapDefect4D`).** THE BOX TEST IS THE LOGARITHM OF THE
    MEAN OF THE SEAM DENSITY: for `0 ≤ β₀`, the logarithm of the mean, under the full box's
    coarsest law, of the split weight over the full box's coarsest weight is the swap defect at
    the side `2 ^ (r + 1) L_c`. -/
theorem log_gibbs_seamDensity_eq_swapDefect4D (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ)
    {β₀ : ℝ} (hβ₀ : 0 ≤ β₀) (L_c : ℕ) [NeZero L_c] (r : ℕ) :
    Real.log (Aperanton.Measure.gibbs (probHaar G)
        (iterStapledBoltzmann4D G s aSeq β₀ (boxFull4D L_c) (r + 1))
        (fun V ↦ splitWeight (iterStapledBoltzmann4D G s aSeq β₀ (boxHalf4D L_c) (r + 1)) V /
          iterStapledBoltzmann4D G s aSeq β₀ (boxFull4D L_c) (r + 1) V)) =
      swapDefect4D G s β₀ (2 ^ (r + 1) * L_c) := by
  obtain ⟨mf, Mf, hWf⟩ := weight_of_continuous_pos
    (continuous_iterStapledBoltzmann4D' G hs aSeq β₀ (boxFull4D L_c) (r + 1))
    (fun V ↦ iterStapledBoltzmann4D_pos' G hs aSeq β₀ (boxFull4D L_c) (r + 1) V)
  have hZh : (∫ V, iterStapledBoltzmann4D G s aSeq β₀ (boxHalf4D L_c) (r + 1) V
        ∂(Aperanton.Measure.conf (probHaar G))) =
      wilsonPartition4D G s β₀ (scaleBox4D (r + 1) (boxHalf4D L_c)) :=
    iterStapledBoltzmann4D_partition_eq G hs aSeq β₀ (boxHalf4D L_c) (r + 1)
  have hZf : (∫ V, iterStapledBoltzmann4D G s aSeq β₀ (boxFull4D L_c) (r + 1) V
        ∂(Aperanton.Measure.conf (probHaar G))) =
      wilsonPartition4D G s β₀ (scaleBox4D (r + 1) (boxFull4D L_c)) :=
    iterStapledBoltzmann4D_partition_eq G hs aSeq β₀ (boxFull4D L_c) (r + 1)
  have hPh : 0 < wilsonPartition4D G s β₀ (scaleBox4D (r + 1) (boxHalf4D L_c)) :=
    wilsonPartition4D_pos G hs β₀ _
  have hPf : 0 < wilsonPartition4D G s β₀ (scaleBox4D (r + 1) (boxFull4D L_c)) :=
    wilsonPartition4D_pos G hs β₀ _
  have hL : 0 < 2 ^ (r + 1) * L_c :=
    Nat.mul_pos (pow_pos (by norm_num) (r + 1)) (Nat.pos_of_ne_zero (NeZero.ne L_c))
  have hNe : NeZero (2 ^ (r + 1) * L_c) := ⟨hL.ne'⟩
  have hsw : swapDefect4D G s β₀ (2 ^ (r + 1) * L_c) =
      2 * Real.log (wilsonPartition4D G s β₀ (boxHalf4D (2 ^ (r + 1) * L_c))) -
        Real.log (wilsonPartition4D G s β₀ (boxFull4D (2 ^ (r + 1) * L_c))) := by
    unfold swapDefect4D
    simp only [hL, ↓reduceDIte, max_eq_left hβ₀]
  have hh : wilsonPartition4D G s β₀ (boxHalf4D (2 ^ (r + 1) * L_c)) =
      wilsonPartition4D G s β₀ (scaleBox4D (r + 1) (boxHalf4D L_c)) :=
    wilsonPartition4D_congr_sides G (scaleBox4D_boxHalf4D (r + 1) L_c).symm
  have hf : wilsonPartition4D G s β₀ (boxFull4D (2 ^ (r + 1) * L_c)) =
      wilsonPartition4D G s β₀ (scaleBox4D (r + 1) (boxFull4D L_c)) :=
    wilsonPartition4D_congr_sides G (scaleBox4D_boxFull4D (r + 1) L_c).symm
  rw [Aperanton.Measure.gibbs_ratio_eq (μ := probHaar G)
      (W' := splitWeight (iterStapledBoltzmann4D G s aSeq β₀ (boxHalf4D L_c) (r + 1))) hWf,
    integral_splitWeight G L_c (iterStapledBoltzmann4D G s aSeq β₀ (boxHalf4D L_c) (r + 1)),
    hZh, hZf, hsw, hh, hf, Real.log_div (mul_pos hPh hPh).ne' hPf.ne',
    Real.log_mul hPh.ne' hPh.ne']
  ring

end

end Aperanton.SlopeFromTheSecondMomentOfTheSeamDensity4D
