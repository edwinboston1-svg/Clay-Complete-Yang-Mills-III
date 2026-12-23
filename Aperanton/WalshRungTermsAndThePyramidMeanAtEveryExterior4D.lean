/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ConstantPyramidFiltrationPointwiseRungTelescope4D
import Aperanton.PinnedBlockOscillationAlongTheRungs4D

/-!
# The Walsh rung terms and the mean of the pyramid at every exterior

## What it binds

The pyramid's conditional mean `pyrCondExpect` of the cell field `plaqCubeCellField` at the Walsh
site `walshSite`, the conditional mean `trajCondExpect` over a set of the ladder's links, the
mean `fieldMean` of the cell field on the finest box, the bump `bottleneckSpanBump4D`, the read
schedules `ColdReadSchedule`, the two named statements `WalshRungTermsUVWindowHyp` and
`WalshRungTermsAlongReadSchedulesHyp` (S3′, root 1009), and root 1033's reduction of S3′ to
level functions of the exterior
(`walshRungTermsAlongReadSchedules_of_pointwise_pyrExpect_levels`).

## What it proves

* `WPE1` (`abs_sub_le_sum_range_of_abs_step_le`). The distance of the two ends of a chain of
  functions is at most the sum of the bounds of its steps.
* `WPE2` (`pyrCondExpect_congr_off_pyrLinkPred`). THE PYRAMID'S CONDITIONAL MEAN READS THE
  EXTERIOR ONLY: two trajectories that agree on every link outside the pyramid have the same
  conditional mean, for every function of the finest field.
* `WPE3` (`exists_pyrCondExpect_levels_iff_uniform_bound`). THE LEVEL FAMILY OF ROOT 1033 IS ONE
  INEQUALITY: continuous level functions `f 0, …, f (r+1)` of the exterior, from a constant
  `μ₀` to the pyramid's conditional mean, with steps at most
  `C_step (1/16)^(r+1-j) ρ_pad^(j+1)` at every trajectory, exist IF AND ONLY IF the conditional
  mean is within `C_step * Σ_{j ≤ r} (1/16)^(r+1-j) ρ_pad^(j+1)` of `μ₀` at every trajectory.
* `WPE4` (`walshRungTermsAlongReadSchedules_of_uniform_pyrCondExpect_bound`,
  `walshRungTermsAlongReadSchedules_of_uniform_pyrCondExpect_inv16_pow`). S3′ FROM ONE BOUND PER
  PYRAMID, at every exterior of the pyramid; the second form asks `C (1/16)^(r+1)`.
* `WPE5` (`trajCondExpect_const_mul`, `trajCondExpect_add`, `abs_trajCondExpect_le_of_abs_le`).
  The conditional mean over a set of the ladder's links is homogeneous, additive on continuous
  functions, and keeps a bound of the absolute value.
* `WPE6` (`trajCondExpect_le_of_exp_le`, `abs_trajCondExpect_le_of_signed_exp_le`). FROM THE
  EXPONENTIAL MOMENTS TO THE MEAN: if the conditional means of `exp (a Ψ)` and of `exp (-a Ψ)`
  are at most `exp (a ε)` with `a > 0`, the conditional mean of `Ψ` is at most `ε` in absolute
  value. The proof is the tangent line of the exponential, `1 + y ≤ exp y`.
* `WPE7` (`abs_trajCondExpect_sum_le_of_nested_signed_exp_le`). For nested link sets `Q` and
  rung terms `D j` whose two signed conditional exponential moments over `Q (j+1)` are at most
  `exp (a ε j)` AT EVERY TRAJECTORY, the conditional mean over the last set of the sum of the
  rung terms is at most `Σ ε j` in absolute value, at every trajectory (the tower rule).
* `WPE8` (`walshRungTermsUVWindow_condMean_bound_at_every_exterior`). WHAT S3′ HOLDS AS TYPED:
  from `WalshRungTermsUVWindowHyp`, for all large `m` and every radius of the window there are
  a pyramid and a link set `Q_top` that the bump does not read such that, AT EVERY coarsest
  field and EVERY trajectory, the conditional mean over `Q_top` of the pyramid's conditional
  mean of the cell at the Walsh site is within
  `C_step * Σ_{j ≤ r} (1/16)^(r+1-j) ρ_pad^(j+1)` of the mean of the cell field.

## How it meets the other roots

Root 1033 (the concurrent session's `CPFT3`) takes S3′ to a family of level functions; `WPE3`
reads that family at its letter, with the same constants in both directions, and `WPE4` is the
weld of S3′ on the one inequality. Root 1009 types S3′ with conditional exponential moments
asked at every conditioning; `WPE8` reads what that asks: a bound of a conditional mean at
every exterior of a link set, the rough exteriors included. Root 1023's weld draws from S3′ the
exponential moment of the annulus mean WEIGHTED BY THE BUMP (its `DWSP3a`), which reads the
exteriors with their weight. Root 1030's shield and root 1023's consumer are typed at coarse
fields that are flat on a collar. So the two ends of S3′ as typed are: enough, the bound of
`WPE4` at every exterior of the pyramid; needed, the bound of `WPE8` at every exterior of
`Q_top`. This is the form in which Stage 1 of the operator's paste of 2026-12-10 reads the
rung tool into S3′. The count read from root 961 stays seven.

## Its strength

`WPE1`, `WPE2`, `WPE3`, `WPE5`, `WPE6`, `WPE7` take no named hypothesis. `WPE4` takes the one
bound as its hypothesis `hread`, along every read schedule, for all large `m` and every pyramid
of the dyadic radix, with a sharpness sequence whose rung `0` is `0`. `WPE8` takes S3′ on one
schedule as its hypothesis and concludes the bound it holds.

## The domain of the theorems

`WPE2`, `WPE5` to `WPE7`: every compact second-countable Hausdorff group, every continuous
plaquette function, every box and height. `WPE3`: the same, every pyramid. `WPE4`: every
compact connected simple Lie group with a faithful carrier, every positive confinement scale.
`WPE8`: every compact second-countable Hausdorff group with a faithful carrier.
-/

set_option autoImplicit false

namespace Aperanton.WalshRungTermsAndThePyramidMeanAtEveryExterior4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.FaithfulRescaledCubeField4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.ExteriorMeanJensenOntoLadderPyramid4D
open Aperanton.LadderLinkSetConditionalMeanAndTowerRule4D
open Aperanton.PinnedBlockOscillationAlongTheRungs4D
open Aperanton.BallConditionalMeanOntoLadderPyramidByBoxTransport4D
open Aperanton.TouchSplitBufferedChartEquipartitionAndBottleneckBumpMGF4D
open Aperanton.DyadicRadixFourStructuresPyramidWeldAndFixedEtaPocket4D
open Aperanton.ZeroSharpnessRungCutsTheLadder4D
open Aperanton.FinishLineFourStructuresFromStatementsAlongReadSchedules4D
open Aperanton.OneRungRoughCoarseDilutionAndWalshSiteTransport4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.ConstantPyramidFiltrationPointwiseRungTelescope4D

noncomputable section

/-! ## Section 1 (`WPE1`). The sum of the steps bounds the distance of the two ends -/

/-- **`WPE1` (`abs_sub_le_sum_range_of_abs_step_le`).** The distance of the two ends of a chain
    of functions is at most the sum of the bounds of its steps. -/
theorem abs_sub_le_sum_range_of_abs_step_le {α : Type*} (f : ℕ → α → ℝ) (w : ℕ → ℝ) (n : ℕ)
    (hstep : ∀ j < n, ∀ ω : α, |f (j + 1) ω - f j ω| ≤ w j) (ω : α) :
    |f n ω - f 0 ω| ≤ ∑ j ∈ Finset.range n, w j := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h1 : |f k ω - f 0 ω| ≤ ∑ j ∈ Finset.range k, w j :=
      ih fun j hj ω' ↦ hstep j (Nat.lt_succ_of_lt hj) ω'
    have h2 : |f (k + 1) ω - f k ω| ≤ w k := hstep k (Nat.lt_succ_self k) ω
    have hsplit : f (k + 1) ω - f 0 ω = (f (k + 1) ω - f k ω) + (f k ω - f 0 ω) := by ring
    rw [Finset.sum_range_succ, hsplit]
    exact (abs_add_le _ _).trans (by linarith)

/-! ## Section 2 (`WPE2`). The pyramid's conditional mean reads the exterior only -/

/-- **`WPE2` (`pyrCondExpect_congr_off_pyrLinkPred`).** THE PYRAMID'S CONDITIONAL MEAN READS THE
    EXTERIOR ONLY: two trajectories that agree on every link outside the pyramid have the same
    conditional mean. -/
theorem pyrCondExpect_congr_off_pyrLinkPred (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ) (M r R : ℕ) [NeZero M] (z : Site4D (cube4 M))
    (F : (Link4D (scaleBox4D r (cube4 M)) → G) → ℝ) (V : Link4D (cube4 M) → G)
    {ω₁ ω₂ : TrajLink4D (cube4 M) r → G}
    (h : ∀ q : TrajLink4D (cube4 M) r, ¬ pyrLinkPred M r R z q → ω₁ q = ω₂ q) :
    pyrCondExpect G s aSeq β₀ M r R z F V ω₁ = pyrCondExpect G s aSeq β₀ M r R z F V ω₂ := by
  have hpatch : ∀ u_in : Subtype (pyrLinkPred M r R z) → G,
      patchPyrTraj M r R z u_in ω₁ = patchPyrTraj M r R z u_in ω₂ := fun u_in ↦ by
    funext q
    unfold patchPyrTraj
    by_cases hq : pyrLinkPred M r R z q
    · simp only [hq, ↓reduceDIte]
    · simp only [hq, ↓reduceDIte]
      exact h q hq
  unfold pyrCondExpect pyrCondPartition
  simp only [hpatch]

/-! ## Section 3 (`WPE3`). The level family of root 1033 is one inequality -/

/-- **`WPE3` (`exists_pyrCondExpect_levels_iff_uniform_bound`).** THE LEVEL FAMILY IS ONE
    INEQUALITY: continuous level functions of the exterior from the constant `μ₀` to the
    pyramid's conditional mean, with steps at most `C_step (1/16)^(r+1-j) ρ_pad^(j+1)` at every
    trajectory, exist if and only if the conditional mean is within
    `C_step * Σ_{j ≤ r} (1/16)^(r+1-j) ρ_pad^(j+1)` of `μ₀` at every trajectory. -/
theorem exists_pyrCondExpect_levels_iff_uniform_bound
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ) (M r R : ℕ) [NeZero M]
    (z : Site4D (cube4 M))
    {F : (Link4D (scaleBox4D (r + 1) (cube4 M)) → G) → ℝ} (hF : Continuous F)
    (V : Link4D (cube4 M) → G) (μ₀ : ℝ) {C_step ρ_pad : ℝ} (hC : 0 ≤ C_step)
    (hρ0 : 0 ≤ ρ_pad) :
    (∃ f : ℕ → (TrajLink4D (cube4 M) (r + 1) → G) → ℝ,
        (∀ j ≤ r + 1, Continuous (f j)) ∧
        (∀ j ≤ r + 1, ∀ ω₁ ω₂ : TrajLink4D (cube4 M) (r + 1) → G,
          (∀ q : TrajLink4D (cube4 M) (r + 1),
            ¬ pyrLinkPred M (r + 1) R z q → ω₁ q = ω₂ q) →
          f j ω₁ = f j ω₂) ∧
        (∀ ω : TrajLink4D (cube4 M) (r + 1) → G, f 0 ω = μ₀) ∧
        (∀ ω : TrajLink4D (cube4 M) (r + 1) → G,
          f (r + 1) ω = pyrCondExpect G s aSeq β₀ M (r + 1) R z F V ω) ∧
        (∀ j < r + 1, ∀ ω : TrajLink4D (cube4 M) (r + 1) → G,
          |f (j + 1) ω - f j ω| ≤
            C_step * (1 / 16 : ℝ) ^ (r + 1 - j) * ρ_pad ^ (j + 1))) ↔
      ∀ ω : TrajLink4D (cube4 M) (r + 1) → G,
        |pyrCondExpect G s aSeq β₀ M (r + 1) R z F V ω - μ₀| ≤
          C_step * ∑ j ∈ Finset.range (r + 1),
            (1 / 16 : ℝ) ^ (r + 1 - j) * ρ_pad ^ (j + 1) := by
  constructor
  · rintro ⟨f, -, -, h0, htop, hstep⟩ ω
    have htel : |f (r + 1) ω - f 0 ω| ≤ ∑ j ∈ Finset.range (r + 1),
        C_step * (1 / 16 : ℝ) ^ (r + 1 - j) * ρ_pad ^ (j + 1) :=
      abs_sub_le_sum_range_of_abs_step_le f _ (r + 1) hstep ω
    rw [htop ω, h0 ω] at htel
    refine htel.trans (le_of_eq ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ mul_assoc _ _ _
  · intro hbound
    have hPc : Continuous (pyrCondExpect G s aSeq β₀ M (r + 1) R z F V) :=
      (continuous_pyrCondExpect G hs aSeq β₀ M (r + 1) R z hF V).2
    have hPcongr : ∀ ω₁ ω₂ : TrajLink4D (cube4 M) (r + 1) → G,
        (∀ q : TrajLink4D (cube4 M) (r + 1), ¬ pyrLinkPred M (r + 1) R z q → ω₁ q = ω₂ q) →
        pyrCondExpect G s aSeq β₀ M (r + 1) R z F V ω₁ =
          pyrCondExpect G s aSeq β₀ M (r + 1) R z F V ω₂ := fun ω₁ ω₂ hag ↦
      pyrCondExpect_congr_off_pyrLinkPred G s aSeq β₀ M (r + 1) R z F V hag
    -- the weights of the steps and their partial sums
    obtain ⟨w, hw⟩ : ∃ w : ℕ → ℝ,
        ∀ j, w j = (1 / 16 : ℝ) ^ (r + 1 - j) * ρ_pad ^ (j + 1) :=
      ⟨fun j ↦ (1 / 16 : ℝ) ^ (r + 1 - j) * ρ_pad ^ (j + 1), fun _ ↦ rfl⟩
    have hw0 : ∀ j, 0 ≤ w j := fun j ↦ by
      rw [hw j]
      exact mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg hρ0 _)
    obtain ⟨S, hS⟩ : ∃ S : ℕ → ℝ, ∀ k, S k = ∑ j ∈ Finset.range k, w j :=
      ⟨fun k ↦ ∑ j ∈ Finset.range k, w j, fun _ ↦ rfl⟩
    have hS_succ : ∀ k, S (k + 1) = S k + w k := fun k ↦ by
      rw [hS (k + 1), hS k]
      exact Finset.sum_range_succ w k
    have hSnn : ∀ k, 0 ≤ S k := fun k ↦ by
      rw [hS k]
      exact Finset.sum_nonneg fun j _ ↦ hw0 j
    have hb : ∀ ω : TrajLink4D (cube4 M) (r + 1) → G,
        |pyrCondExpect G s aSeq β₀ M (r + 1) R z F V ω - μ₀| ≤ C_step * S (r + 1) := by
      intro ω
      have hsum : ∑ j ∈ Finset.range (r + 1), w j =
          ∑ j ∈ Finset.range (r + 1), (1 / 16 : ℝ) ^ (r + 1 - j) * ρ_pad ^ (j + 1) :=
        Finset.sum_congr rfl fun j _ ↦ hw j
      rw [hS (r + 1), hsum]
      exact hbound ω
    by_cases hW : S (r + 1) = 0
    · -- the bound is zero: the conditional mean is the constant, and the constant family works
      have hPμ : ∀ ω : TrajLink4D (cube4 M) (r + 1) → G,
          pyrCondExpect G s aSeq β₀ M (r + 1) R z F V ω = μ₀ := by
        intro ω
        have hbω := hb ω
        rw [hW, mul_zero] at hbω
        exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hbω (abs_nonneg _)))
      refine ⟨fun _ _ ↦ μ₀, fun _ _ ↦ continuous_const, fun _ _ _ _ _ ↦ rfl, fun _ ↦ rfl,
        fun ω ↦ (hPμ ω).symm, ?_⟩
      intro j _ ω
      change |μ₀ - μ₀| ≤ C_step * (1 / 16 : ℝ) ^ (r + 1 - j) * ρ_pad ^ (j + 1)
      rw [sub_self, abs_zero]
      exact mul_nonneg (mul_nonneg hC (pow_nonneg (by norm_num) _)) (pow_nonneg hρ0 _)
    · -- the level `k` is the fraction `S k / S (r + 1)` of the way from the constant
      have hWpos : 0 < S (r + 1) := lt_of_le_of_ne (hSnn (r + 1)) (Ne.symm hW)
      refine ⟨fun k ω ↦ μ₀ + S k / S (r + 1) *
        (pyrCondExpect G s aSeq β₀ M (r + 1) R z F V ω - μ₀), ?_, ?_, ?_, ?_, ?_⟩
      · intro j _
        exact continuous_const.add (continuous_const.mul (hPc.sub continuous_const))
      · intro j _ ω₁ ω₂ hag
        change μ₀ + S j / S (r + 1) * (pyrCondExpect G s aSeq β₀ M (r + 1) R z F V ω₁ - μ₀) =
          μ₀ + S j / S (r + 1) * (pyrCondExpect G s aSeq β₀ M (r + 1) R z F V ω₂ - μ₀)
        rw [hPcongr ω₁ ω₂ hag]
      · intro ω
        change μ₀ + S 0 / S (r + 1) * (pyrCondExpect G s aSeq β₀ M (r + 1) R z F V ω - μ₀) =
          μ₀
        rw [hS 0, Finset.sum_range_zero, zero_div, zero_mul, add_zero]
      · intro ω
        change μ₀ + S (r + 1) / S (r + 1) *
            (pyrCondExpect G s aSeq β₀ M (r + 1) R z F V ω - μ₀) =
          pyrCondExpect G s aSeq β₀ M (r + 1) R z F V ω
        rw [div_self hW]
        ring
      · intro j hj ω
        change |(μ₀ + S (j + 1) / S (r + 1) *
              (pyrCondExpect G s aSeq β₀ M (r + 1) R z F V ω - μ₀)) -
            (μ₀ + S j / S (r + 1) * (pyrCondExpect G s aSeq β₀ M (r + 1) R z F V ω - μ₀))| ≤
          C_step * (1 / 16 : ℝ) ^ (r + 1 - j) * ρ_pad ^ (j + 1)
        have hbω := hb ω
        have hRHS : C_step * (1 / 16 : ℝ) ^ (r + 1 - j) * ρ_pad ^ (j + 1) = C_step * w j := by
          rw [hw j, mul_assoc]
        have hdiff : (μ₀ + S (j + 1) / S (r + 1) *
              (pyrCondExpect G s aSeq β₀ M (r + 1) R z F V ω - μ₀)) -
            (μ₀ + S j / S (r + 1) * (pyrCondExpect G s aSeq β₀ M (r + 1) R z F V ω - μ₀)) =
            w j / S (r + 1) * (pyrCondExpect G s aSeq β₀ M (r + 1) R z F V ω - μ₀) := by
          rw [hS_succ j]
          ring
        have hnn : 0 ≤ w j / S (r + 1) := div_nonneg (hw0 j) hWpos.le
        rw [hRHS, hdiff, abs_mul, abs_of_nonneg hnn]
        have hcancel : w j / S (r + 1) * (C_step * S (r + 1)) =
            C_step * w j * (S (r + 1) / S (r + 1)) := by ring
        calc w j / S (r + 1) * |pyrCondExpect G s aSeq β₀ M (r + 1) R z F V ω - μ₀|
            ≤ w j / S (r + 1) * (C_step * S (r + 1)) := mul_le_mul_of_nonneg_left hbω hnn
          _ = C_step * w j := by rw [hcancel, div_self hWpos.ne', mul_one]

/-! ## Section 4 (`WPE4`). S3′ from one bound per pyramid -/

/-- **`WPE4` (`walshRungTermsAlongReadSchedules_of_uniform_pyrCondExpect_bound`).** S3′ FROM ONE
    BOUND OF THE PYRAMID'S CONDITIONAL MEAN AT EVERY EXTERIOR: along every read schedule, for
    all large `m` and every pyramid of the dyadic radix, a sharpness sequence with `aSeq 0 = 0`
    for which the conditional mean of the cell at the Walsh site is, at every trajectory,
    within `C_step * Σ_{j ≤ r} (1/16)^(r+1-j) ρ_pad^(j+1)` of the mean of the cell field. -/
theorem walshRungTermsAlongReadSchedules_of_uniform_pyrCondExpect_bound
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d : ℕ} (F_sc : FaithfulGaugeCarrier G d)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₀ : ℕ)
    (hread : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Tendsto K atTop atTop → ColdReadSchedule L F_sc M₀ M₁ β_sc →
      ∃ (C_step ρ_pad ε₀ : ℝ) (s_UV M_base : ℕ),
        0 ≤ C_step ∧ 0 ≤ ρ_pad ∧ ρ_pad ≤ 1 / 32 ∧ 0 < ε₀ ∧
        M₁ ≤ M_base ∧ 1 ≤ M_base ∧
        ∀ᶠ m : ℕ in atTop,
          ∀ (r R' M_c : ℕ) [NeZero M_c],
            M_base ≤ R' → R' ≤ 2 * M_base + 1 →
            r + 1 ≤ m - s_UV →
            M₁ * 2 ^ s_UV ≤ M_c →
            ∀ (h : scaleBox4D (r + 1) (cube4 M_c) = cube4 (twoLoopTorusSide M₁ K m)),
              ∃ aSeq : ℕ → ℝ, aSeq 0 = 0 ∧
                ∀ ω : TrajLink4D (cube4 M_c) (r + 1) → G,
                  |pyrCondExpect G F_sc.wilsonPlaq aSeq (β_sc m) M_c (r + 1) R'
                        (coarseProjSite (r + 1) (walshSite M_c (r + 1)))
                        (fun U ↦ plaqCubeCellField F_sc.wilsonPlaq
                          (castSite h (walshSite M_c (r + 1))) (castCfg h U))
                        (fun _ ↦ 1) ω -
                      fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                        (plaqCubeCellField F_sc.wilsonPlaq)| ≤
                    C_step * ∑ j ∈ Finset.range (r + 1),
                      (1 / 16 : ℝ) ^ (r + 1 - j) * ρ_pad ^ (j + 1)) :
    WalshRungTermsAlongReadSchedulesHyp L F_sc ℓ_conf M₀ := by
  refine walshRungTermsAlongReadSchedules_of_pointwise_pyrExpect_levels L F_sc hℓ M₀ ?_
  intro M₁ _ K β_sc hK hcs
  obtain ⟨C_step, ρ_pad, ε₀, s_UV, M_base, hC, hρ0, hρ32, hε₀, hMb1, hMb2, hev⟩ :=
    hread K β_sc hK hcs
  refine ⟨C_step, ρ_pad, ε₀, s_UV, M_base, hC, hρ0, hρ32, hε₀, hMb1, hMb2, ?_⟩
  filter_upwards [hev] with m hm
  intro r R' M_c _ hR1 hR2 hr hMc h
  obtain ⟨aSeq, ha0, hbound⟩ := hm r R' M_c hR1 hR2 hr hMc h
  have hs : Continuous F_sc.wilsonPlaq := F_sc.continuous_wilsonPlaq
  have hFc : Continuous fun U : Link4D (scaleBox4D (r + 1) (cube4 M_c)) → G ↦
      plaqCubeCellField F_sc.wilsonPlaq (castSite h (walshSite M_c (r + 1))) (castCfg h U) :=
    (continuous_plaqCubeCellField hs (castSite h (walshSite M_c (r + 1)))).comp
      (continuous_castCfg h)
  obtain ⟨f, hc, hoff, h0, htop, hstep⟩ :=
    (exists_pyrCondExpect_levels_iff_uniform_bound G hs aSeq (β_sc m) M_c r R'
      (coarseProjSite (r + 1) (walshSite M_c (r + 1))) hFc (fun _ ↦ 1)
      (fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (plaqCubeCellField F_sc.wilsonPlaq)) hC hρ0).mpr hbound
  exact ⟨aSeq, f, ha0, hc, hoff, h0, htop, hstep⟩

/-- **`WPE4` (`walshRungTermsAlongReadSchedules_of_uniform_pyrCondExpect_inv16_pow`).** S3′ FROM
    THE BOUND `C (1/16)^(r+1)`: along every read schedule, for all large `m` and every pyramid
    of the dyadic radix, a sharpness sequence with `aSeq 0 = 0` for which the conditional mean
    of the cell at the Walsh site is, at every trajectory, within `C (1/16)^(r+1)` of the mean
    of the cell field. -/
theorem walshRungTermsAlongReadSchedules_of_uniform_pyrCondExpect_inv16_pow
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d : ℕ} (F_sc : FaithfulGaugeCarrier G d)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₀ : ℕ)
    (hread : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Tendsto K atTop atTop → ColdReadSchedule L F_sc M₀ M₁ β_sc →
      ∃ (C ε₀ : ℝ) (s_UV M_base : ℕ),
        0 ≤ C ∧ 0 < ε₀ ∧ M₁ ≤ M_base ∧ 1 ≤ M_base ∧
        ∀ᶠ m : ℕ in atTop,
          ∀ (r R' M_c : ℕ) [NeZero M_c],
            M_base ≤ R' → R' ≤ 2 * M_base + 1 →
            r + 1 ≤ m - s_UV →
            M₁ * 2 ^ s_UV ≤ M_c →
            ∀ (h : scaleBox4D (r + 1) (cube4 M_c) = cube4 (twoLoopTorusSide M₁ K m)),
              ∃ aSeq : ℕ → ℝ, aSeq 0 = 0 ∧
                ∀ ω : TrajLink4D (cube4 M_c) (r + 1) → G,
                  |pyrCondExpect G F_sc.wilsonPlaq aSeq (β_sc m) M_c (r + 1) R'
                        (coarseProjSite (r + 1) (walshSite M_c (r + 1)))
                        (fun U ↦ plaqCubeCellField F_sc.wilsonPlaq
                          (castSite h (walshSite M_c (r + 1))) (castCfg h U))
                        (fun _ ↦ 1) ω -
                      fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                        (plaqCubeCellField F_sc.wilsonPlaq)| ≤
                    C * (1 / 16 : ℝ) ^ (r + 1)) :
    WalshRungTermsAlongReadSchedulesHyp L F_sc ℓ_conf M₀ := by
  refine walshRungTermsAlongReadSchedules_of_uniform_pyrCondExpect_bound L F_sc hℓ M₀ ?_
  intro M₁ _ K β_sc hK hcs
  obtain ⟨C, ε₀, s_UV, M_base, hC, hε₀, hMb1, hMb2, hev⟩ := hread K β_sc hK hcs
  refine ⟨32 * C, 1 / 32, ε₀, s_UV, M_base, mul_nonneg (by norm_num) hC, by norm_num, le_rfl,
    hε₀, hMb1, hMb2, ?_⟩
  filter_upwards [hev] with m hm
  intro r R' M_c _ hR1 hR2 hr hMc h
  obtain ⟨aSeq, ha0, hbound⟩ := hm r R' M_c hR1 hR2 hr hMc h
  refine ⟨aSeq, ha0, fun ω ↦ (hbound ω).trans ?_⟩
  have hterm : (1 / 16 : ℝ) ^ (r + 1 - 0) * (1 / 32 : ℝ) ^ (0 + 1) ≤
      ∑ j ∈ Finset.range (r + 1), (1 / 16 : ℝ) ^ (r + 1 - j) * (1 / 32 : ℝ) ^ (j + 1) :=
    Finset.single_le_sum
      (f := fun j ↦ (1 / 16 : ℝ) ^ (r + 1 - j) * (1 / 32 : ℝ) ^ (j + 1))
      (fun j _ ↦ mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg (by norm_num) _))
      (Finset.mem_range.mpr (Nat.succ_pos r))
  have hpow : (1 / 16 : ℝ) ^ (r + 1 - 0) * (1 / 32 : ℝ) ^ (0 + 1) =
      (1 / 16 : ℝ) ^ (r + 1) / 32 := by
    rw [Nat.sub_zero, zero_add, pow_one]
    ring
  rw [hpow] at hterm
  calc C * (1 / 16 : ℝ) ^ (r + 1) = 32 * C * ((1 / 16 : ℝ) ^ (r + 1) / 32) := by ring
    _ ≤ 32 * C * ∑ j ∈ Finset.range (r + 1),
          (1 / 16 : ℝ) ^ (r + 1 - j) * (1 / 32 : ℝ) ^ (j + 1) :=
        mul_le_mul_of_nonneg_left hterm (mul_nonneg (by norm_num) hC)

/-! ## Section 5 (`WPE5`). Laws of the conditional mean over a set of the ladder's links -/

/-- **`WPE5` (`trajCondExpect_const_mul`).** The conditional mean over a set of the ladder's
    links is homogeneous. -/
theorem trajCondExpect_const_mul
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (P : TrajLink4D Nc r → Prop) [DecidablePred P]
    (Ψ : (TrajLink4D Nc r → G) → ℝ) (V : Link4D Nc → G) (ω : TrajLink4D Nc r → G) (c : ℝ) :
    trajCondExpect G s aSeq β₀ Nc r P (fun ω' ↦ c * Ψ ω') V ω =
      c * trajCondExpect G s aSeq β₀ Nc r P Ψ V ω := by
  unfold trajCondExpect
  have hfun : (fun u_in : Subtype P → G ↦
        iterTrajBoltzmann G s aSeq β₀ Nc r V (patchTraj P u_in ω) *
          (c * Ψ (patchTraj P u_in ω))) =
      fun u_in ↦ c * (iterTrajBoltzmann G s aSeq β₀ Nc r V (patchTraj P u_in ω) *
          Ψ (patchTraj P u_in ω)) := by
    funext u_in
    ring
  rw [hfun, integral_const_mul, mul_div_assoc]

/-- **`WPE5` (`trajCondExpect_add`).** The conditional mean over a set of the ladder's links of
    the sum of two continuous functions is the sum of their conditional means. -/
theorem trajCondExpect_add
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (P : TrajLink4D Nc r → Prop) [DecidablePred P] (V : Link4D Nc → G)
    {Ψ₁ Ψ₂ : (TrajLink4D Nc r → G) → ℝ} (h₁ : Continuous Ψ₁) (h₂ : Continuous Ψ₂)
    (ω : TrajLink4D Nc r → G) :
    trajCondExpect G s aSeq β₀ Nc r P (fun ω' ↦ Ψ₁ ω' + Ψ₂ ω') V ω =
      trajCondExpect G s aSeq β₀ Nc r P Ψ₁ V ω + trajCondExpect G s aSeq β₀ Nc r P Ψ₂ V ω := by
  have h := trajCondExpect_finset_sum hs aSeq β₀ Nc r P V (Finset.univ : Finset Bool)
    (fun b ↦ _root_.cond b Ψ₁ Ψ₂) (fun b _ ↦ by cases b <;> first | exact h₂ | exact h₁) ω
  simp only [Fintype.sum_bool] at h
  exact h

/-- **`WPE5` (`abs_trajCondExpect_le_of_abs_le`).** A bound of the absolute value of a
    continuous function of the trajectory is a bound of the absolute value of its conditional
    mean over a set of the ladder's links. -/
theorem abs_trajCondExpect_le_of_abs_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (P : TrajLink4D Nc r → Prop) [DecidablePred P] (V : Link4D Nc → G)
    {Ψ : (TrajLink4D Nc r → G) → ℝ} (hΨ : Continuous Ψ) {B : ℝ}
    (hB : ∀ ω, |Ψ ω| ≤ B) (ω : TrajLink4D Nc r → G) :
    |trajCondExpect G s aSeq β₀ Nc r P Ψ V ω| ≤ B :=
  abs_le.mpr
    ⟨le_trajCondExpect_of_le hs aSeq β₀ Nc r P V hΨ (fun ω' ↦ (abs_le.mp (hB ω')).1) ω,
      trajCondExpect_le_of_le hs aSeq β₀ Nc r P V hΨ (fun ω' ↦ (abs_le.mp (hB ω')).2) ω⟩

/-! ## Section 6 (`WPE6`). From the exponential moments to the mean -/

/-- **`WPE6` (`trajCondExpect_le_of_exp_le`).** If the conditional mean of `exp (a Ψ)` is at
    most `exp (a ε)` with `a > 0`, the conditional mean of `Ψ` is at most `ε`: the tangent line
    of the exponential at `a ε`. -/
theorem trajCondExpect_le_of_exp_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (P : TrajLink4D Nc r → Prop) [DecidablePred P] (V : Link4D Nc → G)
    {Ψ : (TrajLink4D Nc r → G) → ℝ} (hΨ : Continuous Ψ) {a ε : ℝ} (ha : 0 < a)
    (ω : TrajLink4D Nc r → G)
    (hexp : trajCondExpect G s aSeq β₀ Nc r P (fun ω' ↦ Real.exp (a * Ψ ω')) V ω ≤
      Real.exp (a * ε)) :
    trajCondExpect G s aSeq β₀ Nc r P Ψ V ω ≤ ε := by
  obtain ⟨c, hc_def⟩ : ∃ c : ℝ, c = Real.exp (-(a * ε)) / a := ⟨_, rfl⟩
  have hc_pos : 0 < c := by
    rw [hc_def]
    exact div_pos (Real.exp_pos _) ha
  have hac : a * c = Real.exp (-(a * ε)) := by
    rw [hc_def, ← mul_div_assoc]
    exact mul_div_cancel_left₀ _ ha.ne'
  have ha1 : a * (1 / a) = 1 := mul_one_div_cancel ha.ne'
  have hpt : ∀ ω' : TrajLink4D Nc r → G,
      Ψ ω' + (-c) * Real.exp (a * Ψ ω') ≤ ε - 1 / a := by
    intro ω'
    have h1 := Real.add_one_le_exp (a * Ψ ω' + -(a * ε))
    rw [Real.exp_add] at h1
    refine le_of_mul_le_mul_left ?_ ha
    calc a * (Ψ ω' + (-c) * Real.exp (a * Ψ ω'))
        = a * Ψ ω' - Real.exp (a * Ψ ω') * (a * c) := by ring
      _ = a * Ψ ω' - Real.exp (a * Ψ ω') * Real.exp (-(a * ε)) := by rw [hac]
      _ ≤ a * ε - 1 := by linarith
      _ = a * (ε - 1 / a) := by rw [mul_sub, ha1]
  have hEc : Continuous fun ω' : TrajLink4D Nc r → G ↦ (-c) * Real.exp (a * Ψ ω') :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul hΨ))
  have hΦc : Continuous fun ω' : TrajLink4D Nc r → G ↦
      Ψ ω' + (-c) * Real.exp (a * Ψ ω') := hΨ.add hEc
  have hE1 : trajCondExpect G s aSeq β₀ Nc r P
      (fun ω' ↦ Ψ ω' + (-c) * Real.exp (a * Ψ ω')) V ω ≤ ε - 1 / a :=
    trajCondExpect_le_of_le hs aSeq β₀ Nc r P V hΦc hpt ω
  rw [trajCondExpect_add G hs aSeq β₀ Nc r P V hΨ hEc ω,
    trajCondExpect_const_mul G s aSeq β₀ Nc r P (fun ω' ↦ Real.exp (a * Ψ ω')) V ω (-c)]
    at hE1
  have hce : c * Real.exp (a * ε) = 1 / a := by
    rw [hc_def, div_mul_eq_mul_div, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hprod : c * trajCondExpect G s aSeq β₀ Nc r P
      (fun ω' ↦ Real.exp (a * Ψ ω')) V ω ≤ 1 / a :=
    (mul_le_mul_of_nonneg_left hexp hc_pos.le).trans_eq hce
  linarith

/-- **`WPE6` (`abs_trajCondExpect_le_of_signed_exp_le`).** FROM THE EXPONENTIAL MOMENTS TO THE
    MEAN: if the conditional means of `exp (a Ψ)` and of `exp (-a Ψ)` are at most `exp (a ε)`
    with `a > 0`, the conditional mean of `Ψ` is at most `ε` in absolute value. -/
theorem abs_trajCondExpect_le_of_signed_exp_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (P : TrajLink4D Nc r → Prop) [DecidablePred P] (V : Link4D Nc → G)
    {Ψ : (TrajLink4D Nc r → G) → ℝ} (hΨ : Continuous Ψ) {a ε : ℝ} (ha : 0 < a)
    (ω : TrajLink4D Nc r → G)
    (hpos : trajCondExpect G s aSeq β₀ Nc r P (fun ω' ↦ Real.exp (a * Ψ ω')) V ω ≤
      Real.exp (a * ε))
    (hneg : trajCondExpect G s aSeq β₀ Nc r P (fun ω' ↦ Real.exp (-a * Ψ ω')) V ω ≤
      Real.exp (a * ε)) :
    |trajCondExpect G s aSeq β₀ Nc r P Ψ V ω| ≤ ε := by
  have hup := trajCondExpect_le_of_exp_le G hs aSeq β₀ Nc r P V hΨ ha ω hpos
  have hfun : (fun ω' : TrajLink4D Nc r → G ↦ Real.exp (a * (-1 * Ψ ω'))) =
      fun ω' ↦ Real.exp (-a * Ψ ω') := by
    funext ω'
    congr 1
    ring
  have hneg' : trajCondExpect G s aSeq β₀ Nc r P
      (fun ω' ↦ Real.exp (a * (-1 * Ψ ω'))) V ω ≤ Real.exp (a * ε) := by
    rw [hfun]
    exact hneg
  have hlo := trajCondExpect_le_of_exp_le G hs aSeq β₀ Nc r P V
    (Ψ := fun ω' ↦ -1 * Ψ ω') (continuous_const.mul hΨ) ha ω hneg'
  rw [trajCondExpect_const_mul G s aSeq β₀ Nc r P Ψ V ω (-1)] at hlo
  exact abs_le.mpr ⟨by linarith, hup⟩

/-! ## Section 7 (`WPE7`). Nested link sets: the mean of the sum of the rung terms -/

/-- **`WPE7` (`abs_trajCondExpect_sum_le_of_nested_signed_exp_le`).** For nested link sets `Q`
    and rung terms `D j` whose two signed conditional exponential moments over `Q (j+1)` are at
    most `exp (a ε j)` at every trajectory, the conditional mean over `Q N` of the sum of the
    rung terms is at most `Σ ε j` in absolute value, at every trajectory. -/
theorem abs_trajCondExpect_sum_le_of_nested_signed_exp_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (n : ℕ)
    (Q : ℕ → TrajLink4D Nc n → Prop) [∀ k, DecidablePred (Q k)]
    (hQ : ∀ k : ℕ, ∀ q : TrajLink4D Nc n, Q k q → Q (k + 1) q)
    (V : Link4D Nc → G) (D : ℕ → (TrajLink4D Nc n → G) → ℝ) (N : ℕ)
    (hD : ∀ j < N, Continuous (D j)) {a : ℝ} (ha : 0 < a) (ε : ℕ → ℝ)
    (hpos : ∀ j < N, ∀ ω : TrajLink4D Nc n → G,
      trajCondExpect G s aSeq β₀ Nc n (Q (j + 1)) (fun ω' ↦ Real.exp (a * D j ω')) V ω ≤
        Real.exp (a * ε j))
    (hneg : ∀ j < N, ∀ ω : TrajLink4D Nc n → G,
      trajCondExpect G s aSeq β₀ Nc n (Q (j + 1)) (fun ω' ↦ Real.exp (-a * D j ω')) V ω ≤
        Real.exp (a * ε j))
    (ω : TrajLink4D Nc n → G) :
    |trajCondExpect G s aSeq β₀ Nc n (Q N) (fun ω' ↦ ∑ j ∈ Finset.range N, D j ω') V ω| ≤
      ∑ j ∈ Finset.range N, ε j := by
  have hmono : ∀ t j : ℕ, ∀ q : TrajLink4D Nc n, Q j q → Q (j + t) q := by
    intro t
    induction t with
    | zero => exact fun j q hq ↦ hq
    | succ t ih => exact fun j q hq ↦ hQ (j + t) q (ih j q hq)
  rw [trajCondExpect_finset_sum hs aSeq β₀ Nc n (Q N) V (Finset.range N) D
    (fun j hj ↦ hD j (Finset.mem_range.mp hj)) ω]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
  have hjN : j + 1 ≤ N := Finset.mem_range.mp hj
  have hsub : ∀ q : TrajLink4D Nc n, Q (j + 1) q → Q N q := by
    intro q hq
    have h1 := hmono (N - (j + 1)) (j + 1) q hq
    rwa [Nat.add_sub_cancel' hjN] at h1
  have hg : Continuous (trajCondExpect G s aSeq β₀ Nc n (Q (j + 1)) (D j) V) :=
    (continuous_trajCondExpect G hs aSeq β₀ Nc n (Q (j + 1)) V (hD j hjN)).2
  have hinner : ∀ ω' : TrajLink4D Nc n → G,
      |trajCondExpect G s aSeq β₀ Nc n (Q (j + 1)) (D j) V ω'| ≤ ε j := fun ω' ↦
    abs_trajCondExpect_le_of_signed_exp_le G hs aSeq β₀ Nc n (Q (j + 1)) V (hD j hjN) ha ω'
      (hpos j hjN ω') (hneg j hjN ω')
  have ht := trajCondExpect_tower G hs aSeq β₀ Nc n (Q (j + 1)) (Q N) hsub V (hD j hjN) ω
  have key : |trajCondExpect G s aSeq β₀ Nc n (Q N) (D j) V ω| ≤ ε j := by
    rw [← ht]
    exact abs_trajCondExpect_le_of_abs_le G hs aSeq β₀ Nc n (Q N) V hg hinner ω
  exact key

/-! ## Section 8 (`WPE8`). What S3′ holds as typed -/

/-- **`WPE8` (`walshRungTermsUVWindow_condMean_bound_at_every_exterior`).** WHAT S3′ HOLDS AS
    TYPED: from `WalshRungTermsUVWindowHyp`, for all large `m` and every radius of the window
    there are a pyramid and a link set `Q_top` that the bump does not read such that, at every
    coarsest field and every trajectory, the conditional mean over `Q_top` of the pyramid's
    conditional mean of the cell at the Walsh site is within
    `C_step * Σ_{j ≤ r} (1/16)^(r+1-j) ρ_pad^(j+1)` of the mean of the cell field. -/
theorem walshRungTermsUVWindow_condMean_bound_at_every_exterior
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) {β_sc : ℕ → ℝ}
    (hwalsh : WalshRungTermsUVWindowHyp F_sc ℓ_conf M₁ K β_sc) :
    ∃ (C_step ρ_pad δ_uv ε₀ : ℝ) (R_small M_base : ℕ),
      0 ≤ C_step ∧ 0 ≤ ρ_pad ∧ ρ_pad ≤ 1 / 32 ∧ 0 < δ_uv ∧ δ_uv ≤ 1 ∧ 0 < ε₀ ∧
      ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
        R_small < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
        ∃ (M_c r R' : ℕ) (_ : NeZero M_c) (aSeq : ℕ → ℝ)
          (h : scaleBox4D (r + 1) (cube4 M_c) = cube4 (twoLoopTorusSide M₁ K m))
          (Q_top : TrajLink4D (cube4 M_c) (r + 1) → Prop) (_ : DecidablePred Q_top),
          2 ^ (r + 1) * (R' + 1) ≤ R + 1 ∧
          R ≤ 2 ^ (r + 1) * (R' + 2) ∧
          R' ≤ 2 * M_base + 1 ∧
          (∀ (V : Link4D (cube4 M_c) → G_sc)
            (ω₁ ω₂ : TrajLink4D (cube4 M_c) (r + 1) → G_sc),
            (∀ q : TrajLink4D (cube4 M_c) (r + 1), ¬ Q_top q → ω₁ q = ω₂ q) →
            bottleneckSpanBump4D F_sc ε₀ (twoLoopTorusSide M₁ K m) R
              (shiftConfig (-castSite h (walshSite M_c (r + 1)))
                (castCfg h (towerTopConfig (r + 1)
                  ((towerToTrajHomeomorph G_sc (cube4 M_c) (r + 1)).symm (V, ω₁))))) =
            bottleneckSpanBump4D F_sc ε₀ (twoLoopTorusSide M₁ K m) R
              (shiftConfig (-castSite h (walshSite M_c (r + 1)))
                (castCfg h (towerTopConfig (r + 1)
                  ((towerToTrajHomeomorph G_sc (cube4 M_c) (r + 1)).symm (V, ω₂)))))) ∧
          ∀ (V : Link4D (cube4 M_c) → G_sc) (ω : TrajLink4D (cube4 M_c) (r + 1) → G_sc),
            |trajCondExpect G_sc F_sc.wilsonPlaq aSeq (β_sc m) (cube4 M_c) (r + 1) Q_top
                (pyrCondExpect G_sc F_sc.wilsonPlaq aSeq (β_sc m) M_c (r + 1) R'
                  (coarseProjSite (r + 1) (walshSite M_c (r + 1)))
                  (fun U ↦ plaqCubeCellField F_sc.wilsonPlaq
                    (castSite h (walshSite M_c (r + 1))) (castCfg h U)) V) V ω -
              fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                (plaqCubeCellField F_sc.wilsonPlaq)| ≤
            C_step * ∑ j ∈ Finset.range (r + 1),
              (1 / 16 : ℝ) ^ (r + 1 - j) * ρ_pad ^ (j + 1) := by
  obtain ⟨C_ann₀, C_step, ρ_pad, δ_uv, ε₀, R_small, M_base, hC₀, _, hC, hρ0, hρ32,
    huv_pos, huv_le1, hε₀, hev⟩ := hwalsh
  have hs : Continuous F_sc.wilsonPlaq := F_sc.continuous_wilsonPlaq
  have hcR_pos : 0 < F_sc.c_R := F_sc.hc_R_pos
  have hC_pos : 0 < C_ann₀ := lt_of_lt_of_le zero_lt_one hC₀
  refine ⟨C_step, ρ_pad, δ_uv, ε₀, R_small, M_base, hC, hρ0, hρ32, huv_pos, huv_le1, hε₀, ?_⟩
  filter_upwards [hev] with m hm R hgt huv
  obtain ⟨M_c, r, R', hMc_nz, aSeq, hsc, Q, hQdec, d, hρ_lo, hρ_hi, hRp, hQ, hd_cont, _,
    hχ_off, htel, hstep_pos, hstep_neg⟩ := hm R hgt huv
  have : NeZero M_c := hMc_nz
  let _instQ : ∀ k, DecidablePred (Q k) := hQdec
  refine ⟨M_c, r, R', hMc_nz, aSeq, hsc, Q (r + 1), hQdec (r + 1), hρ_lo, hρ_hi, hRp,
    hχ_off, ?_⟩
  intro V ω
  have hR_pos : (0 : ℝ) < (R : ℝ) := by
    have hR0 : 0 < R := lt_of_le_of_lt (Nat.zero_le _) hgt
    exact_mod_cast hR0
  have ha : 0 < (F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4 :=
    mul_pos (inv_pos.mpr (mul_pos hcR_pos hC_pos)) (pow_pos hR_pos 4)
  have hFc : Continuous fun U : Link4D (scaleBox4D (r + 1) (cube4 M_c)) → G_sc ↦
      plaqCubeCellField F_sc.wilsonPlaq (castSite hsc (walshSite M_c (r + 1)))
        (castCfg hsc U) :=
    (continuous_plaqCubeCellField hs (castSite hsc (walshSite M_c (r + 1)))).comp
      (continuous_castCfg hsc)
  obtain ⟨Pm, hPm⟩ : ∃ Pm : (TrajLink4D (cube4 M_c) (r + 1) → G_sc) → ℝ,
      Pm = pyrCondExpect G_sc F_sc.wilsonPlaq aSeq (β_sc m) M_c (r + 1) R'
        (coarseProjSite (r + 1) (walshSite M_c (r + 1)))
        (fun U ↦ plaqCubeCellField F_sc.wilsonPlaq
          (castSite hsc (walshSite M_c (r + 1))) (castCfg hsc U)) V := ⟨_, rfl⟩
  obtain ⟨μ₀, hμ₀⟩ : ∃ μ₀ : ℝ,
      μ₀ = fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (plaqCubeCellField F_sc.wilsonPlaq) := ⟨_, rfl⟩
  have hPc : Continuous Pm := by
    rw [hPm]
    exact (continuous_pyrCondExpect G_sc hs aSeq (β_sc m) M_c (r + 1) R'
      (coarseProjSite (r + 1) (walshSite M_c (r + 1))) hFc V).2
  have hDc : ∀ j < r + 1, Continuous fun ω' : TrajLink4D (cube4 M_c) (r + 1) → G_sc ↦
      d j (V, ω') := fun j hj ↦
    (hd_cont j hj).comp
      ((continuous_const : Continuous fun _ : TrajLink4D (cube4 M_c) (r + 1) → G_sc ↦ V).prodMk
        continuous_id)
  have hsum := abs_trajCondExpect_sum_le_of_nested_signed_exp_le G_sc hs aSeq (β_sc m)
    (cube4 M_c) (r + 1) Q hQ V (fun j ω' ↦ d j (V, ω')) (r + 1) hDc ha
    (fun j ↦ C_step * (1 / 16 : ℝ) ^ (r + 1 - j) * ρ_pad ^ (j + 1))
    (fun j hj ω' ↦ hstep_pos j hj V ω') (fun j hj ω' ↦ hstep_neg j hj V ω') ω
  have hfun : (fun ω' : TrajLink4D (cube4 M_c) (r + 1) → G_sc ↦ Pm ω' + -μ₀) =
      fun ω' ↦ ∑ j ∈ Finset.range (r + 1), d j (V, ω') := by
    funext ω'
    rw [hPm, hμ₀]
    exact (sub_eq_add_neg _ _).symm.trans (htel (V, ω'))
  have hlin : trajCondExpect G_sc F_sc.wilsonPlaq aSeq (β_sc m) (cube4 M_c) (r + 1)
        (Q (r + 1)) (fun ω' ↦ Pm ω' + -μ₀) V ω =
      trajCondExpect G_sc F_sc.wilsonPlaq aSeq (β_sc m) (cube4 M_c) (r + 1)
        (Q (r + 1)) Pm V ω + -μ₀ := by
    rw [trajCondExpect_add G_sc hs aSeq (β_sc m) (cube4 M_c) (r + 1) (Q (r + 1)) V hPc
        (continuous_const : Continuous fun _ : TrajLink4D (cube4 M_c) (r + 1) → G_sc ↦ -μ₀) ω,
      trajCondExpect_const G_sc hs aSeq (β_sc m) (cube4 M_c) (r + 1) (Q (r + 1)) V ω (-μ₀)]
  have hmain : |trajCondExpect G_sc F_sc.wilsonPlaq aSeq (β_sc m) (cube4 M_c) (r + 1)
        (Q (r + 1)) Pm V ω - μ₀| ≤
      C_step * ∑ j ∈ Finset.range (r + 1),
        (1 / 16 : ℝ) ^ (r + 1 - j) * ρ_pad ^ (j + 1) := by
    rw [sub_eq_add_neg, ← hlin, hfun]
    refine hsum.trans (le_of_eq ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ mul_assoc _ _ _
  rw [hPm, hμ₀] at hmain
  exact hmain

end

end Aperanton.WalshRungTermsAndThePyramidMeanAtEveryExterior4D
