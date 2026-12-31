/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.PinnedBlockChangeIsALadderCovariance4D

/-!
# The local form of the change of the pinned block: a sum over cells, with no exponential
# constant
(`Aperanton.LocalFormOfThePinnedBlockChange4D`, `LPC1` to `LPC5`)

Root 1093 writes the change of the pinned block under one coarsest link as a covariance, under
the ladder's law at the coarsest field, of the bottom kernel ratio with the level-1 block, and
bounds it by `((exp (4 |a| b) - 1) / 2)` times a standard deviation. This module reads the same
covariance cell by cell and bounds each cell with no exponential constant.

## What it binds

Root 1093's `pinnedBlock_update_sub_eq_cov_levelBlock`, `continuous_bottomKerRatio`,
`exists_weight_iterTrajBoltzmann`; `levelBlock`, `continuous_levelBlock` and
`pinnedBlock_finset_sum` of `PinnedBlockOscillationAlongTheRungs4D`; `linkKerRatio` with its
two bounds; `plaqSum`, `plaquetteHolonomy4D`; `gibbs`, root 1085's `gibbs_centred_mul`.

## What it proves

1. **`LPC1` (`abs_cov_div_le_range`, `abs_cov_div_le_absDev_mul_range`).** Under any weight, for
   a positive observable `f` and an observable `F` with values in `[lo, hi]`: the covariance of
   `f` and `F` over the mean of `f` is at most `hi - lo` in absolute value, and at most
   `(E|f - E f| / E f) (hi - lo)`.
2. **`LPC2` (`abs_pinnedBlock_update_sub_le_range`,
   `abs_pinnedBlock_update_sub_le_absDev_mul_range`).** THE CHANGE OF THE PINNED BLOCK WITH NO
   EXPONENTIAL CONSTANT. If the level-1 block of `φ` at the coarsest field `V` has values in
   `[lo, hi]`, the change of the pinned block of `φ` under one link of `V` is at most `hi - lo`;
   and at most the mean absolute deviation of the normalised bottom kernel ratio times
   `hi - lo`.
3. **`LPC3` (`absDev_bottomKerRatio_le`).** For `|s| ≤ b` that mean absolute deviation is at
   most `exp (4 |aSeq 0| b) - 1`: of first order in a small width.
4. **`LPC4` (`pinnedBlock_sum_update_sub_eq_sum_cov`,
   `abs_pinnedBlock_sum_update_sub_le_sum_range`,
   `abs_pinnedBlock_sum_update_sub_le_sum`).** THE LOCAL FORM. For `φ` a finite sum of
   continuous cells `φ c`: the change of the pinned block under one coarsest link IS the sum
   over the cells of the covariance, under the ladder's law at `V`, of the bottom kernel ratio
   of the link with the level-1 block of the cell, over the mean of the ratio. It is at most
   the sum of the ranges of the cells' level-1 blocks, and at most the sum of any bounds of
   the cells' terms.
5. **`LPC5` (`pinnedBlock_plaqSum_update_sub_eq_sum_cov`,
   `abs_pinnedBlock_plaqSum_update_sub_le_sum_range`).** The same for the plaquette sum, the
   cells being the plaquettes of the finest box.

## Its strength

Every statement holds with no hypothesis beyond continuity, the bound of the plaquette
function in `LPC3`, and the bounds it names. The range of the level-1 block of a cell is not
derived here: a cell whose level-1 block does not move with the level-1 field gives no term,
and a bound of the covariances of the far cells is the clustering of the fibre, which no
statement on file supplies. The count read from root 961 stays seven.
-/

set_option autoImplicit false

namespace Aperanton.Measure

open MeasureTheory Finset
open scoped BigOperators

noncomputable section

section LPCGeneral

variable {S : Type*} [Fintype S] {G : Type*} [MeasurableSpace G]
  {μ : MeasureTheory.Measure G} [IsProbabilityMeasure μ] [Nonempty G]

/-- **`LPC1` (`abs_cov_div_le_range`).** For a positive observable `f` and an observable `F`
    with values in `[lo, hi]`: the covariance of `f` and `F` over the mean of `f` is at most
    `hi - lo` in absolute value. -/
theorem abs_cov_div_le_range {W : (S → G) → ℝ} {m M : ℝ} (hW : Weight W m M)
    {f F : (S → G) → ℝ} {K K' : ℝ} (hf : Obs f K) (hF : Obs F K') {c lo hi : ℝ} (hc : 0 < c)
    (hfc : ∀ ω, c ≤ f ω) (hFl : ∀ ω, lo ≤ F ω) (hFh : ∀ ω, F ω ≤ hi) :
    |(gibbs μ W (fun ω ↦ f ω * F ω) - gibbs μ W f * gibbs μ W F) / gibbs μ W f| ≤
      hi - lo := by
  classical
  have hfpos : 0 < gibbs μ W f := lt_of_lt_of_le hc (le_gibbs_of_le hW hf c hfc)
  have hne := hfpos.ne'
  have hfF : Obs (fun ω ↦ f ω * F ω) (K * K') := obs_mul_of_obs hf hF
  have hup : gibbs μ W (fun ω ↦ f ω * F ω) ≤ hi * gibbs μ W f := by
    rw [← gibbs_const_mul_fun (μ := μ) W f hi]
    exact gibbs_le_gibbs_msi (μ := μ) hW hfF (obs_mul_of_obs (obs_const_fun hi) hf)
      (fun ω ↦ by
        have h0 : 0 ≤ f ω := le_trans hc.le (hfc ω)
        nlinarith [mul_nonneg h0 (sub_nonneg.mpr (hFh ω))])
  have hdn : lo * gibbs μ W f ≤ gibbs μ W (fun ω ↦ f ω * F ω) := by
    rw [← gibbs_const_mul_fun (μ := μ) W f lo]
    exact gibbs_le_gibbs_msi (μ := μ) hW (obs_mul_of_obs (obs_const_fun lo) hf) hfF
      (fun ω ↦ by
        have h0 : 0 ≤ f ω := le_trans hc.le (hfc ω)
        nlinarith [mul_nonneg h0 (sub_nonneg.mpr (hFl ω))])
  have hFg1 : lo ≤ gibbs μ W F := le_gibbs_of_le hW hF lo hFl
  have hFg2 : gibbs μ W F ≤ hi := gibbs_le_of_le hW hF hi hFh
  have hx : (gibbs μ W (fun ω ↦ f ω * F ω) - gibbs μ W f * gibbs μ W F) / gibbs μ W f =
      gibbs μ W (fun ω ↦ f ω * F ω) / gibbs μ W f - gibbs μ W F := by
    field_simp
  have h1 : gibbs μ W (fun ω ↦ f ω * F ω) / gibbs μ W f ≤ hi := by
    rw [div_le_iff₀ hfpos]
    exact hup
  have h2 : lo ≤ gibbs μ W (fun ω ↦ f ω * F ω) / gibbs μ W f := by
    rw [le_div_iff₀ hfpos]
    exact hdn
  rw [hx, abs_le]
  constructor <;> linarith

/-- **`LPC1` (`abs_cov_div_le_absDev_mul_range`).** The same covariance over the mean of `f` is
    at most the mean absolute deviation of `f` over its mean, times `hi - lo`. -/
theorem abs_cov_div_le_absDev_mul_range {W : (S → G) → ℝ} {m M : ℝ} (hW : Weight W m M)
    {f F : (S → G) → ℝ} {K K' : ℝ} (hf : Obs f K) (hF : Obs F K') {c lo hi : ℝ} (hc : 0 < c)
    (hfc : ∀ ω, c ≤ f ω) (hFl : ∀ ω, lo ≤ F ω) (hFh : ∀ ω, F ω ≤ hi) :
    |(gibbs μ W (fun ω ↦ f ω * F ω) - gibbs μ W f * gibbs μ W F) / gibbs μ W f| ≤
      gibbs μ W (fun ω ↦ |f ω - gibbs μ W f|) / gibbs μ W f * (hi - lo) := by
  classical
  have hfpos : 0 < gibbs μ W f := lt_of_lt_of_le hc (le_gibbs_of_le hW hf c hfc)
  have hFg1 : lo ≤ gibbs μ W F := le_gibbs_of_le hW hF lo hFl
  have hFg2 : gibbs μ W F ≤ hi := gibbs_le_of_le hW hF hi hFh
  have ha : Obs (fun ω ↦ f ω - gibbs μ W f) _ := obs_sub_of_obs hf (obs_const_fun (gibbs μ W f))
  have hb : Obs (fun ω ↦ F ω - gibbs μ W F) _ := obs_sub_of_obs hF (obs_const_fun (gibbs μ W F))
  have habs : Obs (fun ω ↦ |f ω - gibbs μ W f|) _ := obs_abs_msi ha
  have hB : Obs (fun ω ↦ (hi - lo) * |f ω - gibbs μ W f|) _ :=
    obs_mul_of_obs (obs_const_fun (hi - lo)) habs
  have hnB : Obs (fun ω ↦ (-1 : ℝ) * ((hi - lo) * |f ω - gibbs μ W f|)) _ :=
    obs_mul_of_obs (obs_const_fun (-1 : ℝ)) hB
  have hprod : Obs (fun ω ↦ (f ω - gibbs μ W f) * (F ω - gibbs μ W F)) _ := obs_mul_of_obs ha hb
  have hpt : ∀ ω, |(f ω - gibbs μ W f) * (F ω - gibbs μ W F)| ≤
      (hi - lo) * |f ω - gibbs μ W f| := by
    intro ω
    have h1 : |F ω - gibbs μ W F| ≤ hi - lo := by
      rw [abs_le]
      constructor <;> linarith [hFl ω, hFh ω]
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
  have hup : gibbs μ W (fun ω ↦ (f ω - gibbs μ W f) * (F ω - gibbs μ W F)) ≤
      (hi - lo) * gibbs μ W (fun ω ↦ |f ω - gibbs μ W f|) := by
    rw [← gibbs_const_mul_fun (μ := μ) W (fun ω ↦ |f ω - gibbs μ W f|) (hi - lo)]
    exact gibbs_le_gibbs_msi (μ := μ) hW hprod hB (fun ω ↦ (le_abs_self _).trans (hpt ω))
  have hdn : -((hi - lo) * gibbs μ W (fun ω ↦ |f ω - gibbs μ W f|)) ≤
      gibbs μ W (fun ω ↦ (f ω - gibbs μ W f) * (F ω - gibbs μ W F)) := by
    have e : -((hi - lo) * gibbs μ W (fun ω ↦ |f ω - gibbs μ W f|)) =
        gibbs μ W (fun ω ↦ (-1 : ℝ) * ((hi - lo) * |f ω - gibbs μ W f|)) := by
      rw [gibbs_const_mul_fun (μ := μ) W (fun ω ↦ (hi - lo) * |f ω - gibbs μ W f|) (-1),
        gibbs_const_mul_fun (μ := μ) W (fun ω ↦ |f ω - gibbs μ W f|) (hi - lo)]
      ring
    rw [e]
    exact gibbs_le_gibbs_msi (μ := μ) hW hnB hprod (fun ω ↦ by
      have h := neg_abs_le ((f ω - gibbs μ W f) * (F ω - gibbs μ W F))
      linarith [hpt ω])
  have hcov := gibbs_centred_mul (μ := μ) hW hf hF
  rw [← hcov, abs_div, abs_of_pos hfpos, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hfpos,
    abs_le]
  constructor <;> linarith

end LPCGeneral

end

end Aperanton.Measure

namespace Aperanton.LocalFormOfThePinnedBlockChange4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.Klitys
open Aperanton.ContinuumRungBridge4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.UnboundedCold Aperanton.RungOrbitUnboundedCold4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.LadderLinkSetConditionalMeanAndTowerRule4D
open Aperanton.SwapDefectSlopeThroughThePinnedBlock4D
open Aperanton.PinnedBlockOscillationAlongTheRungs4D
open Aperanton.SoftBlockOfRungsContractsThePinnedBlock4D
open Aperanton.MixedSecondDifferenceOfTheIntegratedSliceIsAFibreCovariance4D
open Aperanton.IteratedLadderMixedSecondDiffAndDobrushin4D
open Aperanton.LadderTrajectoryFirstDifferenceVarianceAndPatchFluctuation4D
open Aperanton.TheTwoMeanSquareHypothesesAtASoftBottomRung4D
open Aperanton.PinnedBlockChangeIsALadderCovariance4D

noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-! ## Section 2 (`LPC2`). The change of the pinned block with no exponential constant -/

/-- **`LPC2` (`abs_pinnedBlock_update_sub_le_range`).** If the level-1 block of `φ` at the
    coarsest field `V` has values in `[lo, hi]`, the change of the pinned block of `φ` under
    one link of `V` is at most `hi - lo`. -/
theorem abs_pinnedBlock_update_sub_le_range {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ)
    (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) (hr : 0 < r)
    {φ : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hφ : Continuous φ) (V : Link4D Nc → G)
    (ℓ : Link4D Nc) (g : G) {lo hi : ℝ}
    (hlo : ∀ ω, lo ≤ levelBlock s aSeq β Nc r 1 φ V ω)
    (hhi : ∀ ω, levelBlock s aSeq β Nc r 1 φ V ω ≤ hi) :
    |pinnedBlock s aSeq β Nc r φ (Function.update V ℓ g) - pinnedBlock s aSeq β Nc r φ V| ≤
      hi - lo := by
  rw [pinnedBlock_update_sub_eq_cov_levelBlock hs aSeq β Nc r hr hφ V ℓ g]
  obtain ⟨m, M, hW⟩ := exists_weight_iterTrajBoltzmann hs aSeq β Nc r V
  obtain ⟨K, hK⟩ := exists_obs_of_continuous (continuous_levelBlock hs aSeq β Nc r 1 hφ V)
  have hRc := continuous_bottomKerRatio hs aSeq Nc r hr ℓ (V ℓ) g
  obtain ⟨KR, hKR⟩ := exists_obs_of_continuous hRc
  obtain ⟨mR, MR, hWR⟩ := weight_of_continuous_pos hRc
    (fun ω ↦ linkKerRatio_pos G hs (aSeq 0) ℓ (V ℓ) g _)
  exact Aperanton.Measure.abs_cov_div_le_range (μ := probHaar G) hW hKR hK hWR.mpos hWR.lo
    hlo hhi

/-- **`LPC2` (`abs_pinnedBlock_update_sub_le_absDev_mul_range`).** The same change is at most
    the mean absolute deviation, under the ladder's law at `V`, of the bottom kernel ratio of
    the link over its mean, times `hi - lo`. -/
theorem abs_pinnedBlock_update_sub_le_absDev_mul_range {s : G → ℝ} (hs : Continuous s)
    (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) (hr : 0 < r)
    {φ : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hφ : Continuous φ) (V : Link4D Nc → G)
    (ℓ : Link4D Nc) (g : G) {lo hi : ℝ}
    (hlo : ∀ ω, lo ≤ levelBlock s aSeq β Nc r 1 φ V ω)
    (hhi : ∀ ω, levelBlock s aSeq β Nc r 1 φ V ω ≤ hi) :
    |pinnedBlock s aSeq β Nc r φ (Function.update V ℓ g) - pinnedBlock s aSeq β Nc r φ V| ≤
      iterTrajExpect G s aSeq β Nc r V
          (fun ω ↦ |linkKerRatio G s (aSeq 0) ℓ (V ℓ) g
              (fun e : Link4D (scaleBox4D 1 Nc) ↦ ω ⟨⟨0, hr⟩, e⟩) -
            iterTrajExpect G s aSeq β Nc r V
              (fun ω ↦ linkKerRatio G s (aSeq 0) ℓ (V ℓ) g
                (fun e : Link4D (scaleBox4D 1 Nc) ↦ ω ⟨⟨0, hr⟩, e⟩))|) /
        iterTrajExpect G s aSeq β Nc r V
          (fun ω ↦ linkKerRatio G s (aSeq 0) ℓ (V ℓ) g
            (fun e : Link4D (scaleBox4D 1 Nc) ↦ ω ⟨⟨0, hr⟩, e⟩)) * (hi - lo) := by
  rw [pinnedBlock_update_sub_eq_cov_levelBlock hs aSeq β Nc r hr hφ V ℓ g]
  obtain ⟨m, M, hW⟩ := exists_weight_iterTrajBoltzmann hs aSeq β Nc r V
  obtain ⟨K, hK⟩ := exists_obs_of_continuous (continuous_levelBlock hs aSeq β Nc r 1 hφ V)
  have hRc := continuous_bottomKerRatio hs aSeq Nc r hr ℓ (V ℓ) g
  obtain ⟨KR, hKR⟩ := exists_obs_of_continuous hRc
  obtain ⟨mR, MR, hWR⟩ := weight_of_continuous_pos hRc
    (fun ω ↦ linkKerRatio_pos G hs (aSeq 0) ℓ (V ℓ) g _)
  exact Aperanton.Measure.abs_cov_div_le_absDev_mul_range (μ := probHaar G) hW hKR hK hWR.mpos
    hWR.lo hlo hhi

/-! ## Section 3 (`LPC3`). The mean absolute deviation of the bottom kernel ratio -/

/-- **`LPC3` (`absDev_bottomKerRatio_le`).** For `|s| ≤ b`: the mean absolute deviation of the
    bottom kernel ratio of a link over its mean is at most `exp (4 |aSeq 0| b) - 1`. -/
theorem absDev_bottomKerRatio_le {s : G → ℝ} (hs : Continuous s) {b : ℝ}
    (hb : ∀ g, |s g| ≤ b) (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (r : ℕ) (hr : 0 < r) (V : Link4D Nc → G) (ℓ : Link4D Nc) (g : G) :
    iterTrajExpect G s aSeq β Nc r V
          (fun ω ↦ |linkKerRatio G s (aSeq 0) ℓ (V ℓ) g
              (fun e : Link4D (scaleBox4D 1 Nc) ↦ ω ⟨⟨0, hr⟩, e⟩) -
            iterTrajExpect G s aSeq β Nc r V
              (fun ω ↦ linkKerRatio G s (aSeq 0) ℓ (V ℓ) g
                (fun e : Link4D (scaleBox4D 1 Nc) ↦ ω ⟨⟨0, hr⟩, e⟩))|) /
        iterTrajExpect G s aSeq β Nc r V
          (fun ω ↦ linkKerRatio G s (aSeq 0) ℓ (V ℓ) g
            (fun e : Link4D (scaleBox4D 1 Nc) ↦ ω ⟨⟨0, hr⟩, e⟩)) ≤
      Real.exp (4 * (|aSeq 0| * b)) - 1 := by
  obtain ⟨m, M, hW⟩ := exists_weight_iterTrajBoltzmann hs aSeq β Nc r V
  have hRc := continuous_bottomKerRatio hs aSeq Nc r hr ℓ (V ℓ) g
  obtain ⟨KR, hKR⟩ := exists_obs_of_continuous hRc
  set R : (TrajLink4D Nc r → G) → ℝ := fun ω ↦ linkKerRatio G s (aSeq 0) ℓ (V ℓ) g
    (fun e : Link4D (scaleBox4D 1 Nc) ↦ ω ⟨⟨0, hr⟩, e⟩) with hRdef
  have hRlo : ∀ ω, Real.exp (-(2 * (|aSeq 0| * b))) ≤ R ω :=
    fun ω ↦ linkKerRatio_ge G hs hb (aSeq 0) ℓ (V ℓ) g _
  have hRhi : ∀ ω, R ω ≤ Real.exp (2 * (|aSeq 0| * b)) :=
    fun ω ↦ linkKerRatio_le_exp G hs hb (aSeq 0) ℓ (V ℓ) g _
  have hElo : Real.exp (-(2 * (|aSeq 0| * b))) ≤
      Aperanton.Measure.gibbs (probHaar G) (iterTrajBoltzmann G s aSeq β Nc r V) R :=
    Aperanton.Measure.le_gibbs_of_le hW hKR _ hRlo
  have hEhi : Aperanton.Measure.gibbs (probHaar G) (iterTrajBoltzmann G s aSeq β Nc r V) R ≤
      Real.exp (2 * (|aSeq 0| * b)) :=
    Aperanton.Measure.gibbs_le_of_le hW hKR _ hRhi
  have hl : 0 < Real.exp (-(2 * (|aSeq 0| * b))) := Real.exp_pos _
  have hEpos : 0 < Aperanton.Measure.gibbs (probHaar G) (iterTrajBoltzmann G s aSeq β Nc r V) R :=
    lt_of_lt_of_le hl hElo
  have hE : Real.exp (4 * (|aSeq 0| * b)) * Real.exp (-(2 * (|aSeq 0| * b))) =
      Real.exp (2 * (|aSeq 0| * b)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have habsObs : Aperanton.Measure.Obs (fun ω ↦ |R ω -
      Aperanton.Measure.gibbs (probHaar G) (iterTrajBoltzmann G s aSeq β Nc r V) R|) _ :=
    Aperanton.Measure.obs_abs_msi (Aperanton.Measure.obs_sub_of_obs hKR
      (Aperanton.Measure.obs_const_fun _))
  have hdev : Aperanton.Measure.gibbs (probHaar G) (iterTrajBoltzmann G s aSeq β Nc r V)
      (fun ω ↦ |R ω -
        Aperanton.Measure.gibbs (probHaar G) (iterTrajBoltzmann G s aSeq β Nc r V) R|) ≤
      Real.exp (2 * (|aSeq 0| * b)) - Real.exp (-(2 * (|aSeq 0| * b))) :=
    Aperanton.Measure.gibbs_le_of_le hW habsObs _ (fun ω ↦ by
      rw [abs_le]
      constructor <;> linarith [hRlo ω, hRhi ω])
  change Aperanton.Measure.gibbs (probHaar G) (iterTrajBoltzmann G s aSeq β Nc r V)
      (fun ω ↦ |R ω -
        Aperanton.Measure.gibbs (probHaar G) (iterTrajBoltzmann G s aSeq β Nc r V) R|) /
      Aperanton.Measure.gibbs (probHaar G) (iterTrajBoltzmann G s aSeq β Nc r V) R ≤
    Real.exp (4 * (|aSeq 0| * b)) - 1
  rw [div_le_iff₀ hEpos]
  have hb0 : 0 ≤ b := le_trans (abs_nonneg _) (hb 1)
  have h4 : (0 : ℝ) ≤ 4 * (|aSeq 0| * b) := mul_nonneg (by norm_num) (mul_nonneg (abs_nonneg _) hb0)
  nlinarith [mul_le_mul_of_nonneg_left hElo (sub_nonneg.mpr (Real.one_le_exp h4))]

/-! ## Section 4 (`LPC4`). The local form: a sum over cells -/

/-- **`LPC4` (`pinnedBlock_sum_update_sub_eq_sum_cov`).** THE LOCAL FORM. For a finite sum of
    continuous cells: the change of the pinned block under one coarsest link IS the sum over
    the cells of the covariance, under the ladder's law at `V`, of the bottom kernel ratio of
    the link with the level-1 block of the cell, over the mean of the ratio. -/
theorem pinnedBlock_sum_update_sub_eq_sum_cov {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ)
    (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) (hr : 0 < r) {ι : Type*}
    (t : Finset ι) (φ : ι → (Link4D (scaleBox4D r Nc) → G) → ℝ)
    (hφ : ∀ c ∈ t, Continuous (φ c)) (V : Link4D Nc → G) (ℓ : Link4D Nc) (g : G) :
    pinnedBlock s aSeq β Nc r (fun U ↦ ∑ c ∈ t, φ c U) (Function.update V ℓ g) -
        pinnedBlock s aSeq β Nc r (fun U ↦ ∑ c ∈ t, φ c U) V =
      ∑ c ∈ t,
        (iterTrajExpect G s aSeq β Nc r V
              (fun ω ↦ linkKerRatio G s (aSeq 0) ℓ (V ℓ) g
                (fun e : Link4D (scaleBox4D 1 Nc) ↦ ω ⟨⟨0, hr⟩, e⟩) *
                  levelBlock s aSeq β Nc r 1 (φ c) V ω) -
            iterTrajExpect G s aSeq β Nc r V
                (fun ω ↦ linkKerRatio G s (aSeq 0) ℓ (V ℓ) g
                  (fun e : Link4D (scaleBox4D 1 Nc) ↦ ω ⟨⟨0, hr⟩, e⟩)) *
              iterTrajExpect G s aSeq β Nc r V (levelBlock s aSeq β Nc r 1 (φ c) V)) /
          iterTrajExpect G s aSeq β Nc r V
            (fun ω ↦ linkKerRatio G s (aSeq 0) ℓ (V ℓ) g
              (fun e : Link4D (scaleBox4D 1 Nc) ↦ ω ⟨⟨0, hr⟩, e⟩)) := by
  rw [pinnedBlock_finset_sum hs aSeq β Nc r t φ hφ, pinnedBlock_finset_sum hs aSeq β Nc r t φ hφ,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun c hc ↦
    pinnedBlock_update_sub_eq_cov_levelBlock hs aSeq β Nc r hr (hφ c hc) V ℓ g

/-- **`LPC4` (`abs_pinnedBlock_sum_update_sub_le_sum`).** The change of the pinned block of a
    finite sum of cells under one coarsest link is at most the sum of any bounds of the
    changes of the cells' pinned blocks. -/
theorem abs_pinnedBlock_sum_update_sub_le_sum {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ)
    (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) {ι : Type*}
    (t : Finset ι) (φ : ι → (Link4D (scaleBox4D r Nc) → G) → ℝ)
    (hφ : ∀ c ∈ t, Continuous (φ c)) (V : Link4D Nc → G) (ℓ : Link4D Nc) (g : G)
    (κ : ι → ℝ)
    (hκ : ∀ c ∈ t, |pinnedBlock s aSeq β Nc r (φ c) (Function.update V ℓ g) -
      pinnedBlock s aSeq β Nc r (φ c) V| ≤ κ c) :
    |pinnedBlock s aSeq β Nc r (fun U ↦ ∑ c ∈ t, φ c U) (Function.update V ℓ g) -
        pinnedBlock s aSeq β Nc r (fun U ↦ ∑ c ∈ t, φ c U) V| ≤ ∑ c ∈ t, κ c := by
  rw [pinnedBlock_finset_sum hs aSeq β Nc r t φ hφ, pinnedBlock_finset_sum hs aSeq β Nc r t φ hφ,
    ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hκ)

/-- **`LPC4` (`abs_pinnedBlock_sum_update_sub_le_sum_range`).** It is at most the sum of the
    ranges of the cells' level-1 blocks at `V`. No exponential constant. -/
theorem abs_pinnedBlock_sum_update_sub_le_sum_range {s : G → ℝ} (hs : Continuous s)
    (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) (hr : 0 < r)
    {ι : Type*} (t : Finset ι) (φ : ι → (Link4D (scaleBox4D r Nc) → G) → ℝ)
    (hφ : ∀ c ∈ t, Continuous (φ c)) (V : Link4D Nc → G) (ℓ : Link4D Nc) (g : G)
    (lo hi : ι → ℝ)
    (hlo : ∀ c ∈ t, ∀ ω, lo c ≤ levelBlock s aSeq β Nc r 1 (φ c) V ω)
    (hhi : ∀ c ∈ t, ∀ ω, levelBlock s aSeq β Nc r 1 (φ c) V ω ≤ hi c) :
    |pinnedBlock s aSeq β Nc r (fun U ↦ ∑ c ∈ t, φ c U) (Function.update V ℓ g) -
        pinnedBlock s aSeq β Nc r (fun U ↦ ∑ c ∈ t, φ c U) V| ≤ ∑ c ∈ t, (hi c - lo c) :=
  abs_pinnedBlock_sum_update_sub_le_sum hs aSeq β Nc r t φ hφ V ℓ g (fun c ↦ hi c - lo c)
    (fun c hc ↦ abs_pinnedBlock_update_sub_le_range hs aSeq β Nc r hr (hφ c hc) V ℓ g
      (hlo c hc) (hhi c hc))

/-! ## Section 5 (`LPC5`). The plaquette sum: the cells are the plaquettes -/

/-- **`LPC5` (`pinnedBlock_plaqSum_update_sub_eq_sum_cov`).** The change of the pinned block of
    the plaquette sum under one coarsest link IS the sum over the plaquettes of the finest box
    of the covariance of the bottom kernel ratio of the link with the level-1 block of the
    plaquette's term, over the mean of the ratio. -/
theorem pinnedBlock_plaqSum_update_sub_eq_sum_cov {s : G → ℝ} (hs : Continuous s)
    (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) (hr : 0 < r)
    (V : Link4D Nc → G) (ℓ : Link4D Nc) (g : G) :
    pinnedBlock s aSeq β Nc r (plaqSum s) (Function.update V ℓ g) -
        pinnedBlock s aSeq β Nc r (plaqSum s) V =
      ∑ p : Plaquette4D (scaleBox4D r Nc),
        (iterTrajExpect G s aSeq β Nc r V
              (fun ω ↦ linkKerRatio G s (aSeq 0) ℓ (V ℓ) g
                (fun e : Link4D (scaleBox4D 1 Nc) ↦ ω ⟨⟨0, hr⟩, e⟩) *
                  levelBlock s aSeq β Nc r 1 (fun U ↦ s (plaquetteHolonomy4D U p)) V ω) -
            iterTrajExpect G s aSeq β Nc r V
                (fun ω ↦ linkKerRatio G s (aSeq 0) ℓ (V ℓ) g
                  (fun e : Link4D (scaleBox4D 1 Nc) ↦ ω ⟨⟨0, hr⟩, e⟩)) *
              iterTrajExpect G s aSeq β Nc r V
                (levelBlock s aSeq β Nc r 1 (fun U ↦ s (plaquetteHolonomy4D U p)) V)) /
          iterTrajExpect G s aSeq β Nc r V
            (fun ω ↦ linkKerRatio G s (aSeq 0) ℓ (V ℓ) g
              (fun e : Link4D (scaleBox4D 1 Nc) ↦ ω ⟨⟨0, hr⟩, e⟩)) :=
  pinnedBlock_sum_update_sub_eq_sum_cov hs aSeq β Nc r hr Finset.univ
    (fun p U ↦ s (plaquetteHolonomy4D U p))
    (fun p _ ↦ hs.comp (continuous_plaquetteHolonomy4D G p)) V ℓ g

/-- **`LPC5` (`abs_pinnedBlock_plaqSum_update_sub_le_sum_range`).** It is at most the sum over
    the plaquettes of the ranges of the level-1 blocks of their terms at `V`. -/
theorem abs_pinnedBlock_plaqSum_update_sub_le_sum_range {s : G → ℝ} (hs : Continuous s)
    (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) (hr : 0 < r)
    (V : Link4D Nc → G) (ℓ : Link4D Nc) (g : G)
    (lo hi : Plaquette4D (scaleBox4D r Nc) → ℝ)
    (hlo : ∀ p ω, lo p ≤ levelBlock s aSeq β Nc r 1 (fun U ↦ s (plaquetteHolonomy4D U p)) V ω)
    (hhi : ∀ p ω, levelBlock s aSeq β Nc r 1 (fun U ↦ s (plaquetteHolonomy4D U p)) V ω ≤ hi p) :
    |pinnedBlock s aSeq β Nc r (plaqSum s) (Function.update V ℓ g) -
        pinnedBlock s aSeq β Nc r (plaqSum s) V| ≤
      ∑ p : Plaquette4D (scaleBox4D r Nc), (hi p - lo p) :=
  abs_pinnedBlock_sum_update_sub_le_sum_range hs aSeq β Nc r hr Finset.univ
    (fun p U ↦ s (plaquetteHolonomy4D U p))
    (fun p _ ↦ hs.comp (continuous_plaquetteHolonomy4D G p)) V ℓ g lo hi
    (fun p _ ω ↦ hlo p ω) (fun p _ ω ↦ hhi p ω)

end

end Aperanton.LocalFormOfThePinnedBlockChange4D
