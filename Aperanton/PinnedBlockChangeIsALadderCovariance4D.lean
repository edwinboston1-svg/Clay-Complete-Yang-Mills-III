/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SoftBlockOfRungsContractsThePinnedBlock4D
import Aperanton.TheTwoMeanSquareHypothesesAtASoftBottomRung4D

/-!
# The change of the pinned block under one coarsest link is a covariance of the ladder
(`Aperanton.PinnedBlockChangeIsALadderCovariance4D`, `PBC1` to `PBC5`)

Hypothesis (c) of the slope theorem (the paper's Theorem 8.21, root 1078) asks the oscillation
of the pinned block of the plaquette sum in one link of the coarsest field. This module writes
that change exactly: it is a covariance, under the ladder's law at the coarsest field, of the
bottom kernel ratio of the link with the observable, divided by the mean of the ratio; and the
observable may be replaced by its level block at the level 1, the pinned block one level up.

## What it binds

The pinned block `pinnedBlock` (root 970), the ladder's mean `iterTrajExpect` and its variance
`trajVar` (root 973, with `iterTrajExpect_eq_gibbs`), root 975's change of the coarsest field
(`botRatio`, `iterTrajBoltzmann_eq_mul_botRatio`), the tower rule of the conditional mean over a
set of the ladder's links (`iterTrajExpect_mul_trajCondExpect_eq`) with the level block
`levelBlock`, root 1039's `stapledBlockKer_update` and `linkKerRatio`, and root 1085's Gibbs
tools (`gibbs_centred_mul`, `gibbs_sq_dev_le_of_bounds`) with the two bounds of the kernel
ratio.

## What it proves

1. **`PBC1` (`abs_cov_div_le_of_bounds`).** Under any weight, for `f` with values in
   `[lo, hi]`, `0 < lo`, and any observable `F`:
   `|(E[f F] - E[f] E[F]) / E[f]| ≤ ((hi - lo) / (2 lo)) sqrt (Var F)`.
2. **`PBC2` (`iterTrajExpect_botRatio_pos`, `pinnedBlock_eq_ratio_of_botRatio`,
   `pinnedBlock_sub_eq_cov`).** THE CHANGE OF THE COARSEST FIELD. With at least one rung: the
   pinned block at `Vo` is the ratio of the ladder's means at `Vb` of `botRatio · φ` and of
   `botRatio`; so the difference of the pinned blocks at `Vo` and `Vb` is
   `(E_b[R Ψ] - E_b[R] E_b[Ψ]) / E_b[R]`, `R` the ratio of the kernel of the lowest step.
3. **`PBC3` (`botRatio_update_eq_linkKerRatio`, `pinnedBlock_update_sub_eq_cov`).** ONE LINK.
   For `Vo = V[ℓ ↦ g]` the ratio is the kernel ratio of the link `ℓ`, a function of the level
   `1` of the trajectory:
   `P(V[ℓ ↦ g]) - P(V) = (E_V[r_ℓ Ψ] - E_V[r_ℓ] E_V[Ψ]) / E_V[r_ℓ]`.
4. **`PBC4` (`pinnedBlock_update_sub_eq_cov_levelBlock`).** THE LEVEL-1 FORM. The observable
   may be replaced by its level block at the level `1`:
   `P(V[ℓ ↦ g]) - P(V) = (E_V[r_ℓ P¹] - E_V[r_ℓ] E_V[P¹]) / E_V[r_ℓ]`, with
   `P¹ = levelBlock … 1 φ V`, the conditional mean of `φ` given the level `1`. Both factors
   read the level `1` alone: the covariance is one of the bottom fibre.
5. **`PBC5` (`abs_pinnedBlock_update_sub_le_of_trajVar`,
   `abs_pinnedBlock_update_sub_le_of_trajVar_levelBlock`,
   `oscBound_pinnedBlock_of_trajVar_levelBlock`).** THE BOUND BY THE VARIANCE OF THE LADDER.
   For `|s| ≤ b`: the change of the pinned block under one coarsest link is at most
   `((exp (4 |aSeq 0| b) - 1) / 2)` times the standard deviation, under the ladder's law at
   `V`, of the observable, and of its level block at the level `1`. So a bound `σ` of that
   standard deviation at every coarsest field gives `OscBound` of the pinned block with the
   constant `((exp (4 |aSeq 0| b) - 1) / 2) σ` at every link.

## Its strength

Every statement holds at every depth `r ≥ 1`, every bare coupling, every box, every sharpness
sequence and every continuous `φ`, with no hypothesis beyond continuity of `s` (and `|s| ≤ b`
in `PBC5`). `PBC5` is hypothesis (c) FROM a second-moment statement: the variance, under the
ladder's law at a fixed coarsest field, of the level-1 block of the plaquette sum. The factor
`(exp (4 |aSeq 0| b) - 1) / 2` is of order one at a bottom rung of order one and small at a
soft one; the variance is what a sharp rung has to control. The count read from root 961
stays seven.
-/

set_option autoImplicit false

namespace Aperanton.Measure

open MeasureTheory Finset
open scoped BigOperators

noncomputable section

section PBCGeneral

variable {S : Type*} [Fintype S] {G : Type*} [MeasurableSpace G]
  {μ : MeasureTheory.Measure G} [IsProbabilityMeasure μ] [Nonempty G]

/-- **`PBC1` (`abs_cov_div_le_of_bounds`).** THE NORMALISED COVARIANCE WITH A BOUNDED POSITIVE
    FACTOR. For `f` with values in `[lo, hi]`, `0 < lo`, and an observable `F`, under any
    weight: `|(E[f F] - E[f] E[F]) / E[f]| ≤ ((hi - lo) / (2 lo)) sqrt (Var F)`. -/
theorem abs_cov_div_le_of_bounds {W : (S → G) → ℝ} {m M : ℝ} (hW : Weight W m M)
    {f F : (S → G) → ℝ} {K K' : ℝ} (hf : Obs f K) (hF : Obs F K') {lo hi : ℝ}
    (hlo : 0 < lo) (hfl : ∀ ω, lo ≤ f ω) (hfh : ∀ ω, f ω ≤ hi) :
    |(gibbs μ W (fun ω ↦ f ω * F ω) - gibbs μ W f * gibbs μ W F) / gibbs μ W f| ≤
      (hi - lo) / (2 * lo) *
        Real.sqrt (gibbs μ W (fun ω ↦ (F ω - gibbs μ W F) ^ 2)) := by
  classical
  have hElo : lo ≤ gibbs μ W f := le_gibbs_of_le hW hf lo hfl
  have hE0 : 0 < gibbs μ W f := lt_of_lt_of_le hlo hElo
  have hcen := gibbs_centred_mul (μ := μ) hW hf hF
  have hvf := gibbs_sq_dev_le_of_bounds (μ := μ) hW hf hfl hfh
  have oA : Obs (fun _ : S → G ↦ gibbs μ W f) |gibbs μ W f| := ⟨measurable_const, fun _ ↦ le_rfl⟩
  have oB : Obs (fun _ : S → G ↦ gibbs μ W F) |gibbs μ W F| := ⟨measurable_const, fun _ ↦ le_rfl⟩
  have oa : Obs (fun ω ↦ f ω - gibbs μ W f) _ := obs_sub_of_obs hf oA
  have ob : Obs (fun ω ↦ F ω - gibbs μ W F) _ := obs_sub_of_obs hF oB
  have hsch := sq_gibbs_mul_le (μ := μ) hW oa ob
  have hT0 : 0 ≤ gibbs μ W (fun ω ↦ (F ω - gibbs μ W F) ^ 2) :=
    le_gibbs_of_le hW (obs_sq_of_obs ob) 0 (fun ω ↦ sq_nonneg _)
  have hlohi : lo ≤ hi := le_trans (hfl (fun _ ↦ Classical.arbitrary G)) (hfh _)
  have hD0 : 0 ≤ (hi - lo) / 2 := by linarith
  -- the covariance is at most `((hi - lo)/2) sqrt (Var F)`
  have hsq : gibbs μ W (fun ω ↦ (f ω - gibbs μ W f) * (F ω - gibbs μ W F)) ^ 2 ≤
      ((hi - lo) / 2 * Real.sqrt (gibbs μ W (fun ω ↦ (F ω - gibbs μ W F) ^ 2))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hT0]
    exact le_trans hsch (mul_le_mul_of_nonneg_right hvf hT0)
  have habs : |gibbs μ W (fun ω ↦ (f ω - gibbs μ W f) * (F ω - gibbs μ W F))| ≤
      (hi - lo) / 2 * Real.sqrt (gibbs μ W (fun ω ↦ (F ω - gibbs μ W F) ^ 2)) :=
    abs_le_of_sq_le_sq' hsq (mul_nonneg hD0 (Real.sqrt_nonneg _)) |>.2 |> fun h ↦
      abs_le.mpr ⟨(abs_le_of_sq_le_sq' hsq (mul_nonneg hD0 (Real.sqrt_nonneg _))).1, h⟩
  rw [← hcen, abs_div, abs_of_pos hE0, div_le_iff₀ hE0]
  have hc0 : 0 ≤ (hi - lo) / (2 * lo) * Real.sqrt (gibbs μ W (fun ω ↦ (F ω - gibbs μ W F) ^ 2)) :=
    mul_nonneg (div_nonneg (by linarith) (by positivity)) (Real.sqrt_nonneg _)
  have hlo' : lo ≠ 0 := hlo.ne'
  have hrew : (hi - lo) / (2 * lo) *
      Real.sqrt (gibbs μ W (fun ω ↦ (F ω - gibbs μ W F) ^ 2)) * lo =
      (hi - lo) / 2 * Real.sqrt (gibbs μ W (fun ω ↦ (F ω - gibbs μ W F) ^ 2)) := by
    field_simp
  calc |gibbs μ W (fun ω ↦ (f ω - gibbs μ W f) * (F ω - gibbs μ W F))|
      ≤ (hi - lo) / 2 * Real.sqrt (gibbs μ W (fun ω ↦ (F ω - gibbs μ W F) ^ 2)) := habs
    _ = (hi - lo) / (2 * lo) *
          Real.sqrt (gibbs μ W (fun ω ↦ (F ω - gibbs μ W F) ^ 2)) * lo := hrew.symm
    _ ≤ (hi - lo) / (2 * lo) *
          Real.sqrt (gibbs μ W (fun ω ↦ (F ω - gibbs μ W F) ^ 2)) * gibbs μ W f :=
        mul_le_mul_of_nonneg_left hElo hc0

end PBCGeneral

end

end Aperanton.Measure

namespace Aperanton.PinnedBlockChangeIsALadderCovariance4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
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

noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Section 2 (`PBC2`). The change of the coarsest field -/

/-- **`PBC2` (`iterTrajExpect_botRatio_pos`).** The ladder's mean at `Vb` of the ratio of the
    kernel of the lowest step is the ratio of the two partition functions; it is positive. -/
theorem iterTrajExpect_botRatio_pos {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) (hr : 0 < r) (Vb Vo : Link4D Nc → G) :
    0 < iterTrajExpect G s aSeq β Nc r Vb (botRatio s aSeq Nc r hr Vb Vo) := by
  have hZb := iterTrajExpect_pos_den G hs aSeq β Nc r Vb
  have hZo := iterTrajExpect_pos_den G hs aSeq β Nc r Vo
  have hden : ∫ ω : TrajLink4D Nc r → G, iterTrajBoltzmann G s aSeq β Nc r Vb ω *
        botRatio s aSeq Nc r hr Vb Vo ω ∂(trajHaar4D G Nc r) =
      iterTrajPartition G s aSeq β Nc r Vo := by
    unfold iterTrajPartition
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    exact (iterTrajBoltzmann_eq_mul_botRatio hs aSeq β Nc r hr Vb Vo ω).symm
  have hE : iterTrajExpect G s aSeq β Nc r Vb (botRatio s aSeq Nc r hr Vb Vo) =
      iterTrajPartition G s aSeq β Nc r Vo / iterTrajPartition G s aSeq β Nc r Vb := by
    rw [← hden]
    rfl
  rw [hE]
  exact div_pos hZo hZb

/-- **`PBC2` (`pinnedBlock_eq_ratio_of_botRatio`).** THE PINNED BLOCK AT ANOTHER COARSEST FIELD.
    With at least one rung, the pinned block of `φ` at `Vo` is the ratio of the ladder's means
    at `Vb` of `botRatio · φ` and of `botRatio`. -/
theorem pinnedBlock_eq_ratio_of_botRatio {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ)
    (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) (hr : 0 < r)
    (φ : (Link4D (scaleBox4D r Nc) → G) → ℝ) (Vb Vo : Link4D Nc → G) :
    pinnedBlock s aSeq β Nc r φ Vo =
      iterTrajExpect G s aSeq β Nc r Vb
          (fun ω ↦ botRatio s aSeq Nc r hr Vb Vo ω * φ (trajTopConfig Vb ω)) /
        iterTrajExpect G s aSeq β Nc r Vb (botRatio s aSeq Nc r hr Vb Vo) := by
  have hZb := iterTrajExpect_pos_den G hs aSeq β Nc r Vb
  have hnum : ∫ ω : TrajLink4D Nc r → G, iterTrajBoltzmann G s aSeq β Nc r Vo ω *
        φ (trajTopConfig Vo ω) ∂(trajHaar4D G Nc r) =
      ∫ ω : TrajLink4D Nc r → G, iterTrajBoltzmann G s aSeq β Nc r Vb ω *
        (botRatio s aSeq Nc r hr Vb Vo ω * φ (trajTopConfig Vb ω)) ∂(trajHaar4D G Nc r) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    change iterTrajBoltzmann G s aSeq β Nc r Vo ω * φ (trajTopConfig Vo ω) =
      iterTrajBoltzmann G s aSeq β Nc r Vb ω *
        (botRatio s aSeq Nc r hr Vb Vo ω * φ (trajTopConfig Vb ω))
    rw [iterTrajBoltzmann_eq_mul_botRatio hs aSeq β Nc r hr Vb Vo ω,
      trajTopConfig_eq_of_pos Vo Vb ω hr]
    ring
  have hden : ∫ ω : TrajLink4D Nc r → G, iterTrajBoltzmann G s aSeq β Nc r Vo ω
        ∂(trajHaar4D G Nc r) =
      ∫ ω : TrajLink4D Nc r → G, iterTrajBoltzmann G s aSeq β Nc r Vb ω *
        botRatio s aSeq Nc r hr Vb Vo ω ∂(trajHaar4D G Nc r) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    exact iterTrajBoltzmann_eq_mul_botRatio hs aSeq β Nc r hr Vb Vo ω
  have hL : pinnedBlock s aSeq β Nc r φ Vo =
      (∫ ω : TrajLink4D Nc r → G, iterTrajBoltzmann G s aSeq β Nc r Vo ω *
          φ (trajTopConfig Vo ω) ∂(trajHaar4D G Nc r)) /
        ∫ ω : TrajLink4D Nc r → G, iterTrajBoltzmann G s aSeq β Nc r Vo ω
          ∂(trajHaar4D G Nc r) := rfl
  have hR1 : iterTrajExpect G s aSeq β Nc r Vb
        (fun ω ↦ botRatio s aSeq Nc r hr Vb Vo ω * φ (trajTopConfig Vb ω)) =
      (∫ ω : TrajLink4D Nc r → G, iterTrajBoltzmann G s aSeq β Nc r Vb ω *
          (botRatio s aSeq Nc r hr Vb Vo ω * φ (trajTopConfig Vb ω))
          ∂(trajHaar4D G Nc r)) / iterTrajPartition G s aSeq β Nc r Vb := rfl
  have hR2 : iterTrajExpect G s aSeq β Nc r Vb (botRatio s aSeq Nc r hr Vb Vo) =
      (∫ ω : TrajLink4D Nc r → G, iterTrajBoltzmann G s aSeq β Nc r Vb ω *
          botRatio s aSeq Nc r hr Vb Vo ω ∂(trajHaar4D G Nc r)) /
        iterTrajPartition G s aSeq β Nc r Vb := rfl
  rw [hL, hR1, hR2, hnum, hden, div_div_div_cancel_right₀ hZb.ne']

/-- **`PBC2` (`pinnedBlock_sub_eq_cov`).** THE DIFFERENCE OF THE PINNED BLOCKS AT TWO COARSEST
    FIELDS IS A NORMALISED COVARIANCE OF THE LADDER at the first of them. -/
theorem pinnedBlock_sub_eq_cov {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) (hr : 0 < r)
    (φ : (Link4D (scaleBox4D r Nc) → G) → ℝ) (Vb Vo : Link4D Nc → G) :
    pinnedBlock s aSeq β Nc r φ Vo - pinnedBlock s aSeq β Nc r φ Vb =
      (iterTrajExpect G s aSeq β Nc r Vb
            (fun ω ↦ botRatio s aSeq Nc r hr Vb Vo ω * φ (trajTopConfig Vb ω)) -
          iterTrajExpect G s aSeq β Nc r Vb (botRatio s aSeq Nc r hr Vb Vo) *
            iterTrajExpect G s aSeq β Nc r Vb (fun ω ↦ φ (trajTopConfig Vb ω))) /
        iterTrajExpect G s aSeq β Nc r Vb (botRatio s aSeq Nc r hr Vb Vo) := by
  have hE := iterTrajExpect_botRatio_pos hs aSeq β Nc r hr Vb Vo
  have hb : pinnedBlock s aSeq β Nc r φ Vb =
      iterTrajExpect G s aSeq β Nc r Vb (fun ω ↦ φ (trajTopConfig Vb ω)) := rfl
  rw [pinnedBlock_eq_ratio_of_botRatio hs aSeq β Nc r hr φ Vb Vo, hb]
  field_simp

/-! ## Section 3 (`PBC3`). One link of the coarsest field -/

omit [T2Space G] [SecondCountableTopology G] in
/-- **`PBC3` (`botRatio_update_eq_linkKerRatio`).** For a change of one coarsest link the
    ratio of the kernel of the lowest step is the kernel ratio of that link, read at the level
    `1` of the trajectory. -/
theorem botRatio_update_eq_linkKerRatio {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) (hr : 0 < r) (V : Link4D Nc → G)
    (ℓ : Link4D Nc) (g : G) (η : TrajLink4D Nc r → G) :
    botRatio s aSeq Nc r hr V (Function.update V ℓ g) η =
      linkKerRatio G s (aSeq 0) ℓ (V ℓ) g
        (fun e : Link4D (scaleBox4D 1 Nc) ↦ η ⟨⟨0, hr⟩, e⟩) := by
  unfold botRatio botKer
  rw [stapledBlockKer_update G hs (aSeq 0) _ V ℓ g]
  exact mul_div_cancel_left₀ _ (stapledBlockKer_pos G hs _ _ _).ne'

/-- **`PBC3` (`pinnedBlock_update_sub_eq_cov`).** THE CHANGE OF THE PINNED BLOCK UNDER ONE
    COARSEST LINK: the covariance, under the ladder's law at `V`, of the kernel ratio of the
    link with the observable, divided by the mean of the ratio. -/
theorem pinnedBlock_update_sub_eq_cov {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ)
    (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) (hr : 0 < r)
    (φ : (Link4D (scaleBox4D r Nc) → G) → ℝ) (V : Link4D Nc → G) (ℓ : Link4D Nc) (g : G) :
    pinnedBlock s aSeq β Nc r φ (Function.update V ℓ g) - pinnedBlock s aSeq β Nc r φ V =
      (iterTrajExpect G s aSeq β Nc r V
            (fun ω ↦ linkKerRatio G s (aSeq 0) ℓ (V ℓ) g
              (fun e : Link4D (scaleBox4D 1 Nc) ↦ ω ⟨⟨0, hr⟩, e⟩) * φ (trajTopConfig V ω)) -
          iterTrajExpect G s aSeq β Nc r V
              (fun ω ↦ linkKerRatio G s (aSeq 0) ℓ (V ℓ) g
                (fun e : Link4D (scaleBox4D 1 Nc) ↦ ω ⟨⟨0, hr⟩, e⟩)) *
            iterTrajExpect G s aSeq β Nc r V (fun ω ↦ φ (trajTopConfig V ω))) /
        iterTrajExpect G s aSeq β Nc r V
          (fun ω ↦ linkKerRatio G s (aSeq 0) ℓ (V ℓ) g
            (fun e : Link4D (scaleBox4D 1 Nc) ↦ ω ⟨⟨0, hr⟩, e⟩)) := by
  have h := pinnedBlock_sub_eq_cov hs aSeq β Nc r hr φ V (Function.update V ℓ g)
  have e : botRatio s aSeq Nc r hr V (Function.update V ℓ g) =
      fun ω ↦ linkKerRatio G s (aSeq 0) ℓ (V ℓ) g
        (fun e : Link4D (scaleBox4D 1 Nc) ↦ ω ⟨⟨0, hr⟩, e⟩) := by
    funext ω
    exact botRatio_update_eq_linkKerRatio hs aSeq Nc r hr V ℓ g ω
  simp only [e] at h
  exact h

/-! ## Section 4 (`PBC4`). The level-1 form -/

omit [T2Space G] in
/-- The kernel ratio of a coarsest link, as a function of the trajectory, is continuous. -/
theorem continuous_bottomKerRatio {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) (hr : 0 < r) (ℓ : Link4D Nc) (v g : G) :
    Continuous fun ω : TrajLink4D Nc r → G ↦ linkKerRatio G s (aSeq 0) ℓ v g
      (fun e : Link4D (scaleBox4D 1 Nc) ↦ ω ⟨⟨0, hr⟩, e⟩) :=
  (continuous_linkKerRatio G (Nf := scaleBox4D 1 Nc) hs (aSeq 0) ℓ v g).comp
    (continuous_pi fun e ↦ continuous_apply (⟨⟨0, hr⟩, e⟩ : TrajLink4D Nc r))

omit [T2Space G] [SecondCountableTopology G] in
/-- The kernel ratio of a coarsest link reads the trajectory at the level `1` alone. -/
theorem bottomKerRatio_congr_level_one (s : G → ℝ) (aSeq : ℕ → ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (r : ℕ) (hr : 0 < r) (ℓ : Link4D Nc) (v g : G)
    (ω₁ ω₂ : TrajLink4D Nc r → G)
    (h : ∀ q : TrajLink4D Nc r, ¬ levelAbovePred Nc r 1 q → ω₁ q = ω₂ q) :
    linkKerRatio G s (aSeq 0) ℓ v g (fun e : Link4D (scaleBox4D 1 Nc) ↦ ω₁ ⟨⟨0, hr⟩, e⟩) =
      linkKerRatio G s (aSeq 0) ℓ v g
        (fun e : Link4D (scaleBox4D 1 Nc) ↦ ω₂ ⟨⟨0, hr⟩, e⟩) := by
  have hfun : (fun e : Link4D (scaleBox4D 1 Nc) ↦ ω₁ ⟨⟨0, hr⟩, e⟩) =
      fun e ↦ ω₂ ⟨⟨0, hr⟩, e⟩ := by
    funext e
    exact h ⟨⟨0, hr⟩, e⟩ (by
      unfold levelAbovePred
      simp)
  rw [hfun]

/-- **`PBC4` (`pinnedBlock_update_sub_eq_cov_levelBlock`).** THE LEVEL-1 FORM. In `PBC3` the
    observable may be replaced by its level block at the level `1`, the conditional mean of `φ`
    given the level `1`: the change of the pinned block under one coarsest link is the
    covariance, under the ladder's law at `V`, of the kernel ratio of the link with the pinned
    block one level up, divided by the mean of the ratio. -/
theorem pinnedBlock_update_sub_eq_cov_levelBlock {s : G → ℝ} (hs : Continuous s)
    (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) (hr : 0 < r)
    {φ : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hφ : Continuous φ) (V : Link4D Nc → G)
    (ℓ : Link4D Nc) (g : G) :
    pinnedBlock s aSeq β Nc r φ (Function.update V ℓ g) - pinnedBlock s aSeq β Nc r φ V =
      (iterTrajExpect G s aSeq β Nc r V
            (fun ω ↦ linkKerRatio G s (aSeq 0) ℓ (V ℓ) g
              (fun e : Link4D (scaleBox4D 1 Nc) ↦ ω ⟨⟨0, hr⟩, e⟩) *
                levelBlock s aSeq β Nc r 1 φ V ω) -
          iterTrajExpect G s aSeq β Nc r V
              (fun ω ↦ linkKerRatio G s (aSeq 0) ℓ (V ℓ) g
                (fun e : Link4D (scaleBox4D 1 Nc) ↦ ω ⟨⟨0, hr⟩, e⟩)) *
            iterTrajExpect G s aSeq β Nc r V (levelBlock s aSeq β Nc r 1 φ V)) /
        iterTrajExpect G s aSeq β Nc r V
          (fun ω ↦ linkKerRatio G s (aSeq 0) ℓ (V ℓ) g
            (fun e : Link4D (scaleBox4D 1 Nc) ↦ ω ⟨⟨0, hr⟩, e⟩)) := by
  have hΨ : Continuous fun ω : TrajLink4D Nc r → G ↦ φ (trajTopConfig V ω) :=
    hφ.comp (continuous_trajTopConfig G V)
  have hR := continuous_bottomKerRatio hs aSeq Nc r hr ℓ (V ℓ) g
  have t1 := iterTrajExpect_mul_trajCondExpect_eq G hs aSeq β Nc r (levelAbovePred Nc r 1) V
    hR hΨ (bottomKerRatio_congr_level_one s aSeq Nc r hr ℓ (V ℓ) g)
  have t0 := iterTrajExpect_mul_trajCondExpect_eq G hs aSeq β Nc r (levelAbovePred Nc r 1) V
    (G_ext := fun _ ↦ (1 : ℝ)) continuous_const hΨ (fun _ _ _ ↦ rfl)
  simp only [one_mul] at t0
  have e1 : iterTrajExpect G s aSeq β Nc r V
        (fun ω ↦ linkKerRatio G s (aSeq 0) ℓ (V ℓ) g
          (fun e : Link4D (scaleBox4D 1 Nc) ↦ ω ⟨⟨0, hr⟩, e⟩) *
            levelBlock s aSeq β Nc r 1 φ V ω) =
      iterTrajExpect G s aSeq β Nc r V
        (fun ω ↦ linkKerRatio G s (aSeq 0) ℓ (V ℓ) g
          (fun e : Link4D (scaleBox4D 1 Nc) ↦ ω ⟨⟨0, hr⟩, e⟩) * φ (trajTopConfig V ω)) :=
    t1.symm
  have e0 : iterTrajExpect G s aSeq β Nc r V (levelBlock s aSeq β Nc r 1 φ V) =
      iterTrajExpect G s aSeq β Nc r V (fun ω ↦ φ (trajTopConfig V ω)) := t0.symm
  rw [e1, e0]
  exact pinnedBlock_update_sub_eq_cov hs aSeq β Nc r hr φ V ℓ g

/-! ## Section 5 (`PBC5`). The bound by the variance of the ladder -/

/-- The ladder's weight at a coarsest field is a weight on the trajectory space. -/
theorem exists_weight_iterTrajBoltzmann {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ)
    (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) (V : Link4D Nc → G) :
    ∃ m M : ℝ, Aperanton.Measure.Weight (iterTrajBoltzmann G s aSeq β Nc r V) m M :=
  weight_of_continuous_pos (continuous_iterTrajBoltzmann G hs aSeq β Nc r V)
    (fun ω ↦ iterTrajBoltzmann_pos G hs aSeq β Nc r V ω)

/-- The normalised covariance of the kernel ratio of a coarsest link with a continuous function
    of the trajectory is at most `((exp (4 |aSeq 0| b) - 1) / 2)` times the standard deviation
    of that function under the ladder's law. -/
theorem abs_ladder_cov_div_le {s : G → ℝ} (hs : Continuous s) {b : ℝ} (hb : ∀ g, |s g| ≤ b)
    (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) (hr : 0 < r)
    (V : Link4D Nc → G) (ℓ : Link4D Nc) (g : G) {F : (TrajLink4D Nc r → G) → ℝ}
    (hF : Continuous F) :
    |(iterTrajExpect G s aSeq β Nc r V
            (fun ω ↦ linkKerRatio G s (aSeq 0) ℓ (V ℓ) g
              (fun e : Link4D (scaleBox4D 1 Nc) ↦ ω ⟨⟨0, hr⟩, e⟩) * F ω) -
          iterTrajExpect G s aSeq β Nc r V
              (fun ω ↦ linkKerRatio G s (aSeq 0) ℓ (V ℓ) g
                (fun e : Link4D (scaleBox4D 1 Nc) ↦ ω ⟨⟨0, hr⟩, e⟩)) *
            iterTrajExpect G s aSeq β Nc r V F) /
        iterTrajExpect G s aSeq β Nc r V
          (fun ω ↦ linkKerRatio G s (aSeq 0) ℓ (V ℓ) g
            (fun e : Link4D (scaleBox4D 1 Nc) ↦ ω ⟨⟨0, hr⟩, e⟩))| ≤
      (Real.exp (4 * (|aSeq 0| * b)) - 1) / 2 *
        Real.sqrt (trajVar G s aSeq β Nc r V F) := by
  obtain ⟨m, M, hW⟩ := exists_weight_iterTrajBoltzmann hs aSeq β Nc r V
  obtain ⟨K, hK⟩ := exists_obs_of_continuous hF
  have hRc := continuous_bottomKerRatio hs aSeq Nc r hr ℓ (V ℓ) g
  have hR : Aperanton.Measure.Obs (fun ω : TrajLink4D Nc r → G ↦
      linkKerRatio G s (aSeq 0) ℓ (V ℓ) g
        (fun e : Link4D (scaleBox4D 1 Nc) ↦ ω ⟨⟨0, hr⟩, e⟩))
      (Real.exp (2 * (|aSeq 0| * b))) :=
    ⟨hRc.measurable, fun ω ↦ by
      rw [abs_of_pos (linkKerRatio_pos G hs (aSeq 0) ℓ (V ℓ) g _)]
      exact linkKerRatio_le_exp G hs hb (aSeq 0) ℓ (V ℓ) g _⟩
  have key := Aperanton.Measure.abs_cov_div_le_of_bounds (μ := probHaar G) hW hR hK
    (Real.exp_pos (-(2 * (|aSeq 0| * b))))
    (fun ω ↦ linkKerRatio_ge G hs hb (aSeq 0) ℓ (V ℓ) g _)
    (fun ω ↦ linkKerRatio_le_exp G hs hb (aSeq 0) ℓ (V ℓ) g _)
  have hc : (Real.exp (2 * (|aSeq 0| * b)) - Real.exp (-(2 * (|aSeq 0| * b)))) /
      (2 * Real.exp (-(2 * (|aSeq 0| * b)))) = (Real.exp (4 * (|aSeq 0| * b)) - 1) / 2 := by
    have hE : Real.exp (4 * (|aSeq 0| * b)) * Real.exp (-(2 * (|aSeq 0| * b))) =
        Real.exp (2 * (|aSeq 0| * b)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hl : 0 < Real.exp (-(2 * (|aSeq 0| * b))) := Real.exp_pos _
    rw [div_eq_div_iff (by positivity) (by norm_num)]
    linear_combination (-2 : ℝ) * hE
  rw [hc] at key
  exact key

/-- **`PBC5` (`abs_pinnedBlock_update_sub_le_of_trajVar`).** For `|s| ≤ b`: the change of the
    pinned block under one coarsest link is at most `((exp (4 |aSeq 0| b) - 1) / 2)` times the
    standard deviation of the observable under the ladder's law at `V`. -/
theorem abs_pinnedBlock_update_sub_le_of_trajVar {s : G → ℝ} (hs : Continuous s) {b : ℝ}
    (hb : ∀ g, |s g| ≤ b) (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (r : ℕ) (hr : 0 < r) {φ : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hφ : Continuous φ)
    (V : Link4D Nc → G) (ℓ : Link4D Nc) (g : G) :
    |pinnedBlock s aSeq β Nc r φ (Function.update V ℓ g) - pinnedBlock s aSeq β Nc r φ V| ≤
      (Real.exp (4 * (|aSeq 0| * b)) - 1) / 2 *
        Real.sqrt (trajVar G s aSeq β Nc r V (fun ω ↦ φ (trajTopConfig V ω))) := by
  rw [pinnedBlock_update_sub_eq_cov hs aSeq β Nc r hr φ V ℓ g]
  exact abs_ladder_cov_div_le hs hb aSeq β Nc r hr V ℓ g
    (hφ.comp (continuous_trajTopConfig G V))

/-- **`PBC5` (`abs_pinnedBlock_update_sub_le_of_trajVar_levelBlock`).** The same with the
    standard deviation of the level block at the level `1`: the part of the observable's
    fluctuation, under the ladder's law at `V`, that the level `1` carries. -/
theorem abs_pinnedBlock_update_sub_le_of_trajVar_levelBlock {s : G → ℝ} (hs : Continuous s)
    {b : ℝ} (hb : ∀ g, |s g| ≤ b) (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (r : ℕ) (hr : 0 < r) {φ : (Link4D (scaleBox4D r Nc) → G) → ℝ}
    (hφ : Continuous φ) (V : Link4D Nc → G) (ℓ : Link4D Nc) (g : G) :
    |pinnedBlock s aSeq β Nc r φ (Function.update V ℓ g) - pinnedBlock s aSeq β Nc r φ V| ≤
      (Real.exp (4 * (|aSeq 0| * b)) - 1) / 2 *
        Real.sqrt (trajVar G s aSeq β Nc r V (levelBlock s aSeq β Nc r 1 φ V)) := by
  rw [pinnedBlock_update_sub_eq_cov_levelBlock hs aSeq β Nc r hr hφ V ℓ g]
  exact abs_ladder_cov_div_le hs hb aSeq β Nc r hr V ℓ g
    (continuous_levelBlock hs aSeq β Nc r 1 hφ V)

/-- **`PBC5` (`oscBound_pinnedBlock_of_trajVar_levelBlock`).** HYPOTHESIS (c) FROM A SECOND
    MOMENT. For `|s| ≤ b`: FROM a bound `σ` of the standard deviation, under the ladder's law at
    every coarsest field, of the level block of `φ` at the level `1`: the pinned block of `φ`
    has oscillation at most `((exp (4 |aSeq 0| b) - 1) / 2) σ` in every coarsest link. -/
theorem oscBound_pinnedBlock_of_trajVar_levelBlock {s : G → ℝ} (hs : Continuous s) {b : ℝ}
    (hb : ∀ g, |s g| ≤ b) (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (r : ℕ) (hr : 0 < r) {φ : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hφ : Continuous φ)
    {σ : ℝ}
    (hσ : ∀ V : Link4D Nc → G,
      Real.sqrt (trajVar G s aSeq β Nc r V (levelBlock s aSeq β Nc r 1 φ V)) ≤ σ) :
    Aperanton.Measure.OscBound (pinnedBlock s aSeq β Nc r φ)
      (fun _ ↦ (Real.exp (4 * (|aSeq 0| * b)) - 1) / 2 * σ) := by
  have hb0 : 0 ≤ b := le_trans (abs_nonneg _) (hb 1)
  have hc0 : 0 ≤ (Real.exp (4 * (|aSeq 0| * b)) - 1) / 2 := by
    have h1 : (1 : ℝ) ≤ Real.exp (4 * (|aSeq 0| * b)) :=
      Real.one_le_exp (mul_nonneg (by norm_num) (mul_nonneg (abs_nonneg _) hb0))
    linarith
  intro ℓ V g g'
  have h := abs_pinnedBlock_update_sub_le_of_trajVar_levelBlock hs hb aSeq β Nc r hr hφ
    (Function.update V ℓ g') ℓ g
  rw [Function.update_idem] at h
  exact le_trans h (mul_le_mul_of_nonneg_left (hσ _) hc0)

end

end Aperanton.PinnedBlockChangeIsALadderCovariance4D
