/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.BlockedWeightSchurExtraction4D
import Aperanton.ColdSetStructure4D
import Aperanton.CutSlabHeatBathCrossover4D
import Aperanton.CubicColdBoxEquivalence4D
import Aperanton.FaithfulTwoLoopScheduleAndStaggeredSchur4D
import Aperanton.SUNCompactSimpleLieGroup4D

/-!
# Coupled `L¹`-Dressed UV Exit Balls, Range-`r₀` Heat-Bath Coldness, and `SU(2)`/`SU(3)` Staple
Dichotomy (`Aperanton.CoupledSchurExitAndDressedHeatBath4D`)

Serves `DOCS/III-UNB-DRESSED-BLOCKED-STEP-AND-TWOLOOP-CROSSOVER-4D-PREREGISTRATION.md`,
Section 35, rows `CSXD1`–`CSXD4` (staked at `7730115ccc` strictly before this file existed).

`W = 0` on classical Markov `L¹` contraction, Lieb–Robinson / Dobrushin covariance decay, and
`SU(2)` / `SU(3)` matrix algebra. Zero `sorry`, zero custom `axiom`, zero `native_decide`.

## What this file proves

* **`CSXD1` (`not_coldAt_schurUVTargetBall`, `stapledBlockKer_l1_pushforward_le`):**
  Certifies Section 30.5 in the kernel: for every compact connected simple Lie group `(G, L)`,
  every `β_target ≥ betaUVFloor G L`, and every side `M₀ : ℕ [NeZero M₀]`, proves
  `¬ GradedBridgeReduction4D.ColdAt G (SchurUVTargetBall G L β_target M₀) M₀` (exhibiting
  `β_bare ≥ 0` via `Psychrotes.integral_plaquette_eq_integral_haar` + `exp_le_chord` +
  `intermediate_value_Icc` such that `wilsonTheory G L.carrier.continuous_wilsonPlaq β_bare ∈
  SchurUVTargetBall G L β_target M₀` with `∫ E_lf_h = 0 = ∫ E_lf_f` while
  `theoryDefect > 1 / 80`), paired with exact `L¹` Markov contraction of `stapledBlockKer`.
* **`CSXD2` (`patchGaugeTransform`, `IsPatchGaugeInvariant`, `CoupledL1SchurTheory`,
  `InCoupledL1SchurTube`, `CoupledL1FaithfulTargetBall`, `CoupledL1SchurUVTargetBall`,
  `coupledL1SchurUVTargetBall_two_subset_schurUVTargetBall`,
  `coupledL1Tube_defect_close_to_dressed`, `bareWilson_mem_coupledL1FaithfulTargetBall`,
  `bareWilson_mem_coupledL1SchurUVTargetBall`,
  `exists_hot_wilsonTheory_notMem_coupledL1FaithfulTargetBall`,
  `exists_hot_wilsonTheory_notMem_coupledL1SchurUVTargetBall`):**
  Defines local patch gauge invariance `IsPatchGaugeInvariant` on `PatchLinkIdx r₀ → G` and the
  `r₀`-parametric, DAG-pure (`0` `ColdAt` / `defect` / `swapDefect4D` / `theoryDefect` tokens)
  coupled `L¹`-dressed target balls for both arbitrary `F : FaithfulGaugeCarrier G d`
  (`CoupledL1FaithfulTargetBall`, covering `Spin(4k)` Dirac carriers) and `L.carrier`
  (`CoupledL1SchurUVTargetBall`), proving `r₀ = 2` subset coercion into `SchurUVTargetBall`,
  `≤ 1 / 160` dressed-defect closeness, uniform defect ceilings, and two-sided bare-Wilson UV
  admission vs `ColdClassHotWilsonGuard4D`-compatible hot-Wilson exclusion across all `r₀ : ℕ`.
* **`CSXD3` (`dressedAdjC`, `modCoarseCircleLev`, `dressedCutMid_lazyHeatBath_cold_of_gap`,
  `coupledL1Ball_cold_of_dressedCutMid_heatBath_gap`,
  `faithfulFormB_of_coupledL1Exit_heatBath_gap`):**
  Defines the coupling-independent range-`r₀` patch-sharing adjacency `dressedAdjC r₀`
  (`Measure.Interdep (probHaar G)` on `dressedCutMidBoltzmann4D` with row sum
  `≤ 4 * (r₀ + 1) ^ 8`) and coarse circle-distance level `modCoarseCircleLev L r₀`
  (`RangeOne` for `2 ≤ r₀`, `8 * r₀ ≤ L`, `L ∣ N 0`). Proves
  `|dressedSwapDefect4D| ≤ 1 / 160`
  and `theoryDefect G T.sideTheory M₀ ≤ 1 / 80` directly from a sublinear gauge-invariant
  heat-bath Poincaré lower bound on `dressedCutMidBoltzmann4D` (eliminating `CSH5`'s bare-Wilson
  `hblock_le` hypothesis), and welds `blockAlong` exit into `CoupledL1FaithfulTargetBall` with
  `CubicColdBoxEquivalence4D` to give Form B, `cubicDefect ≤ 1 / 120`, and `UnboundedCold` on
  `[SimplyConnectedSpace G]` + `F : FaithfulGaugeCarrier G d`.
* **`CSXD4` (`su2_realLinearSpan_eq_nonneg_smul_su2`, `su3_trace_re_ge_neg_three_halves`,
  `su3_centerFrustrated_staple_doubleWell`):**
  Certifies Theorem `V-CLASS` (Campaign Section 69.71): proves `SU(2)` quaternion closure on
  arbitrary real-linear staple sums vs the global sharp lower bound
  `-3 / 2 ≤ ((W.1.1).trace).re` on `SU3Group` (`SUNGroup 3`) and the `ℤ_3`-frustrated 6-staple
  sum `M₃ = (-3 : ℂ) • 1` outside `ℝ_{\ge 0} • SU3Group` with two distinct center global
  maxima `z₁ ≠ z₂`.

## What this file does not prove

* `CSXD3` (`dressedCutMid_lazyHeatBath_cold_of_gap`,
  `coupledL1Ball_cold_of_dressedCutMid_heatBath_gap`, and
  `faithfulFormB_of_coupledL1Exit_heatBath_gap`) takes the sublinear gauge-invariant heat-bath
  Poincaré lower bound on `dressedCutMidBoltzmann4D` (and in `CSXD3e`, the `m`-step `blockAlong`
  witness in `InCoupledL1SchurTube`) as explicit hypotheses; neither is discharged
  unconditionally here.
* `CSXD1`, `CSXD2`, and `CSXD4` establish `¬ ColdAt` on the uncoupled `SchurUVTargetBall`, the
  coupled `L¹`-dressed target balls, and `SU(2)`/`SU(3)` single-link staple geometry without
  proving a weak-to-strong 4D crossover bound.
* `(UNB)` is not proved. The four-dimensional continuum Yang–Mills mass gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.CoupledSchurExitAndDressedHeatBath4D

section Slice1Scope
open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.GradedBridgeReduction4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.SymanzikPolymerLatticeReblock4D
open Aperanton.DressedBlockedTheory4D
open Aperanton.BlockedWeightSchurExtraction4D
open Aperanton.ColdClassHotWilsonGuard4D
open Aperanton.FaithfulTwoLoopScheduleAndStaggeredSchur4D
open Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.CubicColdBoxEquivalence4D

noncomputable section

/-! ## Section 1 (`CSXD1`): `¬ ColdAt` on Uncoupled `SchurUVTargetBall` and `L¹` Pushforward -/

section CSXD1

private instance instNeZeroBoxHalfCSXD (L : ℕ) [NeZero L] :
    ∀ μ : Fin 4, NeZero (boxHalf4D L μ) := fun μ ↦
  Fin.cases inferInstance
    (fun i ↦ by fin_cases i <;> exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩) μ

private instance instNeZeroBoxFullCSXD (L : ℕ) [NeZero L] :
    ∀ μ : Fin 4, NeZero (boxFull4D L μ) := fun μ ↦ by
  fin_cases μ <;> exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

private lemma pos_and_abs_log_one_add_le_two_csxd {x : ℝ} (hx : |x| ≤ 1 / 2) :
    0 < 1 + x ∧ |Real.log (1 + x)| ≤ 2 * |x| := by
  have hx1 := (abs_le.mp hx).1
  have hx2 := (abs_le.mp hx).2
  have hpos : 0 < 1 + x := by linarith
  refine ⟨hpos, abs_le.mpr ⟨?_, ?_⟩⟩
  · have hinv_le : (1 + 2 * |x|)⁻¹ ≤ 1 + x := by
      have hd : (0 : ℝ) < 1 + 2 * |x| := by positivity
      rw [inv_le_iff_one_le_mul₀' hd]
      have h1 : -|x| ≤ x := neg_abs_le x
      have h2 : -2 * |x| ^ 2 ≤ 2 * x * |x| := by nlinarith [abs_nonneg x, h1]
      nlinarith [abs_nonneg x, hx]
    have hexp : Real.exp (-(2 * |x|)) ≤ (1 + 2 * |x|)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (2 * |x|)])
    have hlog := Real.log_le_log (Real.exp_pos _) (hexp.trans hinv_le)
    rwa [Real.log_exp] at hlog
  · have hle : 1 + x ≤ Real.exp (2 * |x|) := by
      have h1 : 1 + x ≤ 1 + 2 * |x| := by linarith [le_abs_self x, abs_nonneg x]
      exact h1.trans (by linarith [Real.add_one_le_exp (2 * |x|)])
    have hlog := Real.log_le_log hpos hle
    rwa [Real.log_exp] at hlog

private lemma swapDefect4D_zero_csxd
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (M₀ : ℕ) :
    swapDefect4D G s 0 M₀ = 0 := by
  have hpart0 : ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)],
      wilsonPartition4D G s 0 N = 1 := by
    intro N _
    unfold wilsonPartition4D wilsonBoltzmann4D wilsonAction4D
    simp
  unfold swapDefect4D
  split_ifs with hM
  · let : NeZero M₀ := ⟨hM.ne'⟩
    simp [hpart0]
  · rfl

/-- **CSXD1a (`not_coldAt_schurUVTargetBall`):**
    Certifies Section 30.5 in the kernel: for every compact connected simple Lie group `(G, L)`,
    every `β_target ≥ betaUVFloor G L`, and every side `M₀ : ℕ [NeZero M₀]`, the uncoupled
    `SchurUVTargetBall G L β_target M₀` is **not** cold at side `M₀`
    (`¬ GradedBridgeReduction4D.ColdAt G (SchurUVTargetBall G L β_target M₀) M₀`). -/
theorem not_coldAt_schurUVTargetBall
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {β_target : ℝ} (hβt : betaUVFloor G L ≤ β_target)
    (M₀ : ℕ) [NeZero M₀] :
    ¬ GradedBridgeReduction4D.ColdAt G (SchurUVTargetBall G L β_target M₀) M₀ := by
  intro hcold
  set s := L.carrier.wilsonPlaq
  have hs : Continuous s := L.carrier.continuous_wilsonPlaq
  set d : ℕ := L.repDim
  have hd2 : 2 ≤ d := L.hrepDim
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
  have hs1 : s 1 = (d : ℝ) := charPlaq_one_dim L.carrier.rep
  have hs_abs : ∀ g : G, |s g| ≤ (d : ℝ) := abs_charPlaq_le_dim G L.carrier.rep
  have hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u := charPlaq_conj G L.carrier.rep
  have hs_max : ∀ g : G, s g ≤ s 1 := fun g ↦ by
    rw [hs1]; exact (le_abs_self _).trans (hs_abs g)
  have hs_min : ∀ g : G, -s 1 ≤ s g := fun g ↦ by
    rw [hs1]; exact (abs_le.mp (hs_abs g)).1
  have hs1_nn : 0 ≤ s 1 := by rw [hs1]; positivity
  obtain ⟨hfl4, hfl_pos, _⟩ := betaUVFloor_ge_four_and_pos G L
  set β₀ : ℝ := betaUVFloor G L
  have hM₀_pos : 0 < M₀ := Nat.pos_of_ne_zero (NeZero.ne M₀)
  have hiter0 := (S_cl_iter_props hs hs_conj hs1_nn hs_max hs_min).1
    (Nc := boxFull4D M₀) 0 Fin.elim0 (fun j ↦ Fin.elim0 j)
  have hScl_eq : S_cl_iter (Nc := boxFull4D M₀) s 0 Fin.elim0 = S_cl_zero s := rfl
  rw [hScl_eq] at hiter0
  obtain ⟨hScl_f_cont, hScl_f_nn, hScl_f_vac, _, _, _, hScl_f_ceil, hScl_f_osc⟩ := hiter0
  let Kf₀ : (Link4D (boxFull4D M₀) → G) → ℝ := fun V ↦ -β₀ * S_cl_zero s V
  set Z_f₀ : ℝ := dressedPartition4D G s 0 0 (boxFull4D M₀) Kf₀
  have hKf₀_eq : ∀ V : Link4D (boxFull4D M₀) → G,
      dressedBoltzmann4D s 0 0 Kf₀ V = Real.exp (-β₀ * S_cl_zero s V) := by
    intro V
    unfold dressedBoltzmann4D wilsonBoltzmann4D wilsonAction4D symanzikPolymerTilt
    simp [Kf₀]
  have hZf₀_pos : 0 < Z_f₀ := by
    unfold Z_f₀ dressedPartition4D
    have hc : Continuous (fun V : Link4D (boxFull4D M₀) → G ↦
        Real.exp (-β₀ * S_cl_zero s V)) :=
      Real.continuous_exp.comp (continuous_const.mul hScl_f_cont)
    obtain ⟨v₀, _, hv₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hc.continuousOn
    simp_rw [hKf₀_eq]
    calc (0 : ℝ) < Real.exp (-β₀ * S_cl_zero s v₀) := Real.exp_pos _
      _ = ∫ _ : Link4D (boxFull4D M₀) → G,
            Real.exp (-β₀ * S_cl_zero s v₀) ∂(linkHaar4D G (boxFull4D M₀)) := by simp
      _ ≤ ∫ V, Real.exp (-β₀ * S_cl_zero s V) ∂(linkHaar4D G (boxFull4D M₀)) :=
          integral_mono (integrable_const _) (integrable_continuous_linkHaar4D G hc)
            fun V ↦ hv₀ (Set.mem_univ V)
  let p₀ : Plaquette4D (boxFull4D M₀) := (0, ⟨(0, 1), by decide⟩)
  have hp₀_side : 1 < boxFull4D M₀ p₀.2.1.2 := by
    change 1 < boxFull4D M₀ 1
    have : boxFull4D M₀ 1 = 2 * M₀ := rfl
    omega
  have hpt_le : ∀ V : Link4D (boxFull4D M₀) → G,
      Real.exp (-β₀ * S_cl_zero s V) ≤
        Real.exp (-(4 * (d : ℝ))) * Real.exp (4 * s (plaquetteHolonomy4D V p₀)) := by
    intro V
    have hsingle : s 1 - s (plaquetteHolonomy4D V p₀) ≤ S_cl_zero s V := by
      unfold S_cl_zero wilsonDeficit4D
      exact Finset.single_le_sum (fun p _ ↦ sub_nonneg.mpr (hs_max _)) (Finset.mem_univ p₀)
    have hnn_p₀ : 0 ≤ s 1 - s (plaquetteHolonomy4D V p₀) := sub_nonneg.mpr (hs_max _)
    have hmul : 4 * (s 1 - s (plaquetteHolonomy4D V p₀)) ≤ β₀ * S_cl_zero s V :=
      mul_le_mul hfl4 hsingle hnn_p₀ hfl_pos.le
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    rw [hs1] at hmul
    linarith
  have hZf₀_le_haar : Z_f₀ ≤
      Real.exp (-(4 * (d : ℝ))) * ∫ g : G, Real.exp (4 * s g) ∂(probHaar G) := by
    unfold Z_f₀ dressedPartition4D
    simp_rw [hKf₀_eq]
    have hc1 : Continuous (fun V : Link4D (boxFull4D M₀) → G ↦
        Real.exp (-β₀ * S_cl_zero s V)) :=
      Real.continuous_exp.comp (continuous_const.mul hScl_f_cont)
    have hc2 : Continuous (fun V : Link4D (boxFull4D M₀) → G ↦
        Real.exp (-(4 * (d : ℝ))) * Real.exp (4 * s (plaquetteHolonomy4D V p₀))) :=
      continuous_const.mul ((Real.continuous_exp.comp (continuous_const.mul hs)).comp
        (continuous_plaquetteHolonomy4D G p₀))
    calc (∫ V, Real.exp (-β₀ * S_cl_zero s V) ∂(linkHaar4D G (boxFull4D M₀)))
        ≤ ∫ V, Real.exp (-(4 * (d : ℝ))) * Real.exp (4 * s (plaquetteHolonomy4D V p₀))
            ∂(linkHaar4D G (boxFull4D M₀)) :=
          integral_mono (integrable_continuous_linkHaar4D G hc1)
            (integrable_continuous_linkHaar4D G hc2) hpt_le
      _ = Real.exp (-(4 * (d : ℝ))) *
            ∫ V, Real.exp (4 * s (plaquetteHolonomy4D V p₀))
              ∂(linkHaar4D G (boxFull4D M₀)) :=
          integral_const_mul _ _
      _ = Real.exp (-(4 * (d : ℝ))) * ∫ g : G, Real.exp (4 * s g) ∂(probHaar G) := by
          rw [Psychrotes.integral_plaquette_eq_integral_haar
            (s := fun g ↦ Real.exp (4 * s g))
            (Real.continuous_exp.comp (continuous_const.mul hs)) p₀ hp₀_side]
  have hint_s0 : ∫ g : G, s g ∂(probHaar G) = 0 :=
    Psychrotes.integral_charPlaq_eq_zero hd2 L.carrier.rep L.carrier.subspace_irred
  have hhaar_chord : ∫ g : G, Real.exp (4 * s g) ∂(probHaar G) ≤
      (Real.exp (4 * (d : ℝ)) + Real.exp (-(4 * (d : ℝ)))) / 2 := by
    set m : ℝ := 4 * (d : ℝ)
    set c_lin : ℝ := (Real.exp m - Real.exp (-m)) / (2 * m)
    have hm_pos : 0 < m := by dsimp [m]; linarith
    have hpt_ch : ∀ g : G, Real.exp (4 * s g) ≤
        (Real.exp m + Real.exp (-m)) / 2 + (4 * c_lin) * s g := fun g ↦ by
      have hy : |4 * s g| ≤ m := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        dsimp [m]; linarith [hs_abs g]
      have h := Psychrotes.exp_le_chord hm_pos hy
      linarith [show 4 * s g * c_lin = (4 * c_lin) * s g by ring]
    have his : Integrable s (probHaar G) :=
      hs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hi1 : Integrable (fun g : G ↦ Real.exp (4 * s g)) (probHaar G) :=
      (Real.continuous_exp.comp (continuous_const.mul hs)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hi2 : Integrable (fun g : G ↦
        (Real.exp m + Real.exp (-m)) / 2 + (4 * c_lin) * s g) (probHaar G) :=
      (integrable_const _).add (his.const_mul _)
    calc (∫ g : G, Real.exp (4 * s g) ∂(probHaar G))
        ≤ ∫ g : G, ((Real.exp m + Real.exp (-m)) / 2 + (4 * c_lin) * s g) ∂(probHaar G) :=
          integral_mono hi1 hi2 hpt_ch
      _ = (∫ _ : G, (Real.exp m + Real.exp (-m)) / 2 ∂(probHaar G)) +
            (4 * c_lin) * ∫ g : G, s g ∂(probHaar G) := by
          rw [integral_add (integrable_const _) (his.const_mul _), integral_const_mul]
      _ = (Real.exp m + Real.exp (-m)) / 2 := by
          rw [hint_s0, mul_zero, add_zero]; simp
  have hZf₀_le_34 : Z_f₀ ≤ 3 / 4 := by
    have hprod : Real.exp (-(4 * (d : ℝ))) *
        ((Real.exp (4 * (d : ℝ)) + Real.exp (-(4 * (d : ℝ)))) / 2) =
        (1 + Real.exp (-(8 * (d : ℝ)))) / 2 := by
      have h1 : Real.exp (-(4 * (d : ℝ))) * Real.exp (4 * (d : ℝ)) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have h2 : Real.exp (-(4 * (d : ℝ))) * Real.exp (-(4 * (d : ℝ))) =
          Real.exp (-(8 * (d : ℝ))) := by
        rw [← Real.exp_add]; congr 1; ring
      linarith
    have hexp8 : Real.exp (-(8 * (d : ℝ))) ≤ 1 / 2 := by
      have hle1 : Real.exp (-(8 * (d : ℝ))) ≤ Real.exp (-1) :=
        Real.exp_le_exp.mpr (by linarith)
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hinv : Real.exp (-1) ≤ 1 / 2 := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ two_pos he1
      exact hle1.trans hinv
    have hm := mul_le_mul_of_nonneg_left hhaar_chord (Real.exp_nonneg (-(4 * (d : ℝ))))
    linarith [hZf₀_le_haar]
  have htarget_gt : (1 / 80 : ℝ) < -Real.log Z_f₀ := by
    have h45 : (4 / 5 : ℝ) ≤ Real.exp (-(1 / 5 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 5 : ℝ))]
    have hlt_exp : Z_f₀ < Real.exp (-(1 / 5 : ℝ)) := by linarith
    have hlog_lt : Real.log Z_f₀ < -(1 / 5 : ℝ) := by
      have := Real.log_lt_log hZf₀_pos hlt_exp
      rwa [Real.log_exp] at this
    linarith
  set target : ℝ := -Real.log Z_f₀
  obtain ⟨c_hot, hc_pos, hhot⟩ := general_exp_swapDefect_ge L hM₀_pos
  set β_hi : ℝ := max 1 ((Real.exp target / c_hot) ^ 2)
  have hβ_hi_ge1 : 1 ≤ β_hi := le_max_left _ _
  have hβ_hi_nn : 0 ≤ β_hi := zero_le_one.trans hβ_hi_ge1
  have hsw_hi : target ≤ swapDefect4D G s β_hi M₀ := by
    have ht_sq : (Real.exp target / c_hot) ^ 2 ≤ β_hi := le_max_right _ _
    have hrt : Real.exp target / c_hot ≤ Real.sqrt β_hi :=
      (Real.le_sqrt (by positivity) hβ_hi_nn).mpr ht_sq
    have h1 : Real.exp target ≤ c_hot * Real.sqrt β_hi := by
      rwa [div_le_iff₀' hc_pos] at hrt
    exact Real.exp_le_exp.mp (h1.trans (hhot β_hi hβ_hi_ge1))
  have hsw_0 : swapDefect4D G s 0 M₀ = 0 := swapDefect4D_zero_csxd G s M₀
  have hcont_sw : ContinuousOn (fun β : ℝ ↦ swapDefect4D G s β M₀) (Set.Icc 0 β_hi) :=
    (Psychrotes.continuous_swapDefect4D_charPlaq L.carrier.rep M₀).continuousOn
  obtain ⟨β_bare, ⟨hβ_bare_nn, _⟩, hβ_bare_eq⟩ :=
    intermediate_value_Icc hβ_hi_nn hcont_sw ⟨by rw [hsw_0]; linarith, hsw_hi⟩
  set z_h : ℝ := wilsonPartition4D G s β_bare (boxHalf4D M₀)
  have hz_h_pos : 0 < z_h := wilsonPartition4D_pos G hs β_bare (boxHalf4D M₀)
  have hZf_bare_pos : 0 < wilsonPartition4D G s β_bare (boxFull4D M₀) :=
    wilsonPartition4D_pos G hs β_bare (boxFull4D M₀)
  have hZf_bare_eq : wilsonPartition4D G s β_bare (boxFull4D M₀) = z_h ^ 2 * Z_f₀ := by
    have hsw_unfold : swapDefect4D G s β_bare M₀ =
        2 * Real.log z_h - Real.log (wilsonPartition4D G s β_bare (boxFull4D M₀)) := by
      unfold swapDefect4D
      simp only [hM₀_pos, ↓reduceDIte, max_eq_left hβ_bare_nn]
      rfl
    have hlog_eq : Real.log (wilsonPartition4D G s β_bare (boxFull4D M₀)) =
        Real.log (z_h ^ 2 * Z_f₀) := by
      rw [Real.log_mul (pow_pos hz_h_pos 2).ne' hZf₀_pos.ne', Real.log_pow]
      push_cast
      have : 2 * Real.log z_h - Real.log (wilsonPartition4D G s β_bare (boxFull4D M₀)) =
          -Real.log Z_f₀ := hsw_unfold.symm.trans hβ_bare_eq
      linarith
    have hexp := congrArg Real.exp hlog_eq
    rwa [Real.exp_log hZf_bare_pos,
      Real.exp_log (mul_pos (pow_pos hz_h_pos 2) hZf₀_pos)] at hexp
  let Kh_m : (Link4D (boxHalf4D M₀) → G) → ℝ := fun _ ↦ 0
  let Kf_m : (Link4D (boxFull4D M₀) → G) → ℝ := fun V ↦ -β₀ * S_cl_zero s V
  let E_h : (Link4D (boxHalf4D M₀) → G) → ℝ := fun U ↦
    wilsonBoltzmann4D s β_bare U - z_h * dressedBoltzmann4D s 0 0 Kh_m U
  let E_f : (Link4D (boxFull4D M₀) → G) → ℝ := fun V ↦
    wilsonBoltzmann4D s β_bare V - z_h ^ 2 * dressedBoltzmann4D s 0 0 Kf_m V
  have hBh_m_eq : ∀ U : Link4D (boxHalf4D M₀) → G, dressedBoltzmann4D s 0 0 Kh_m U = 1 := by
    intro U
    unfold dressedBoltzmann4D wilsonBoltzmann4D wilsonAction4D symanzikPolymerTilt
    simp [Kh_m]
  have hEf_cont : Continuous E_f := by
    refine (continuous_wilsonBoltzmann4D G hs β_bare).sub (continuous_const.mul ?_)
    have : dressedBoltzmann4D s 0 0 Kf_m = fun V ↦ Real.exp (-β₀ * S_cl_zero s V) :=
      funext hKf₀_eq
    rw [this]
    exact Real.continuous_exp.comp (continuous_const.mul hScl_f_cont)
  have hEh_cont : Continuous E_h := by
    refine (continuous_wilsonBoltzmann4D G hs β_bare).sub (continuous_const.mul ?_)
    have : dressedBoltzmann4D s 0 0 Kh_m = fun _ ↦ (1 : ℝ) := funext hBh_m_eq
    rw [this]; exact continuous_const
  let T_bad : SchurDressedUVTheory G M₀ :=
    { sideTheory := wilsonTheory G hs β_bare
      β_orth := β₀
      c_rect := 0
      S_cl_h := fun _ ↦ 0
      S_cl_f := S_cl_zero s
      Φ_loc := fun _ ↦ 0
      W_pin_h := fun _ _ ↦ 0
      W_pin_f := fun _ _ ↦ 0
      K_poly_h := fun _ ↦ 0
      K_poly := fun _ ↦ 0
      hScl_h_cont := continuous_const
      hScl_f_cont := hScl_f_cont
      hScl_h_nonneg := fun _ ↦ le_rfl
      hScl_f_nonneg := hScl_f_nn
      hScl_h_vac := rfl
      hScl_f_vac := hScl_f_vac
      hΦ_cont := continuous_const
      hW_h_cont := fun _ ↦ continuous_const
      hW_f_cont := fun _ ↦ continuous_const
      hW_h_long := fun _ _ _ ↦ rfl
      hW_f_long := fun _ _ _ ↦ rfl
      hW_h_pinned := fun _ _ _ ↦ rfl
      hW_f_pinned := fun _ _ _ ↦ rfl
      hK_h_nonneg := fun _ ↦ le_rfl
      hK_h_pinned := fun _ _ ↦ rfl
      hW_h_le_K := fun _ _ ↦ by simp
      hK_nonneg := fun _ ↦ le_rfl
      hK_pinned := fun _ _ ↦ rfl
      hW_f_le_K := fun _ _ ↦ by simp
      s_plaq := s
      hs_cont := hs
      β_bare := β_bare
      hβ_bare := hβ_bare_nn
      sharpnesses := []
      hsharp_pos := by intro _ h; cases h
      hpush := rfl
      hside_pos := fun _ _ ↦ ⟨fun _ ↦ Real.exp_pos _, fun _ ↦ Real.exp_pos _⟩
      z_half := z_h
      hz_half_pos := hz_h_pos
      R_wrap_h := fun _ ↦ 0
      R_wrap_f := fun _ ↦ 0
      E_lf_h := E_h
      E_lf_f := E_f
      hR_h_cont := continuous_const
      hR_f_cont := continuous_const
      hE_h_cont := hEh_cont
      hE_f_cont := hEf_cont
      hdensity_half := fun U ↦ by
        change wilsonBoltzmann4D s β_bare U = _
        have hK : (fun U' : Link4D (boxHalf4D M₀) → G ↦
            -β₀ * (0 : ℝ) +
              localPatchAction4D (fun _ : PatchLinkIdx 2 → G ↦ (0 : ℝ)) U' +
              pinnedLongPolymerAction4D (fun _ _ ↦ (0 : ℝ)) U' + (0 : ℝ)) = Kh_m := by
          funext U'; simp [Kh_m, localPatchAction4D, pinnedLongPolymerAction4D]
        rw [hK]; dsimp only [E_h]; ring
      hdensity_full := fun V ↦ by
        change wilsonBoltzmann4D s β_bare V = _
        have hK : (fun V' : Link4D (boxFull4D M₀) → G ↦
            -β₀ * S_cl_zero s V' +
              localPatchAction4D (fun _ : PatchLinkIdx 2 → G ↦ (0 : ℝ)) V' +
              pinnedLongPolymerAction4D (fun _ _ ↦ (0 : ℝ)) V' + (0 : ℝ)) = Kf_m := by
          funext V'; simp [Kf_m, localPatchAction4D, pinnedLongPolymerAction4D]
        rw [hK]; dsimp only [E_f]; ring }
  have hbn0_f : polymerBanachNorm kappaBanachUV (torusSpan4D (boxFull4D M₀))
      (fun _ ↦ (0 : ℝ)) = 0 := by unfold polymerBanachNorm; simp
  have hbn0_h : polymerBanachNorm kappaBanachUV (torusSpan4D (boxHalf4D M₀))
      (fun _ ↦ (0 : ℝ)) = 0 := by unfold polymerBanachNorm; simp
  have hC_rect_nn : 0 ≤ cRectGenUV G L := (oneLoopBetaShift2_pos G L).1.le
  have hEh_int0 : ∫ U, T_bad.E_lf_h U ∂(linkHaar4D G (boxHalf4D M₀)) = 0 := by
    change ∫ U, (wilsonBoltzmann4D s β_bare U - z_h * dressedBoltzmann4D s 0 0 Kh_m U)
        ∂(linkHaar4D G (boxHalf4D M₀)) = 0
    simp_rw [hBh_m_eq, mul_one]
    rw [integral_sub
      (integrable_continuous_linkHaar4D G (continuous_wilsonBoltzmann4D G hs β_bare))
      (integrable_const _)]
    simp [z_h, wilsonPartition4D]
  have hEf_int0 : ∫ V, T_bad.E_lf_f V ∂(linkHaar4D G (boxFull4D M₀)) = 0 := by
    change ∫ V, (wilsonBoltzmann4D s β_bare V - z_h ^ 2 * dressedBoltzmann4D s 0 0 Kf_m V)
        ∂(linkHaar4D G (boxFull4D M₀)) = 0
    have hc_m : Continuous (dressedBoltzmann4D s 0 0 Kf_m) := by
      have : dressedBoltzmann4D s 0 0 Kf_m = fun V ↦ Real.exp (-β₀ * S_cl_zero s V) :=
        funext hKf₀_eq
      rw [this]; exact Real.continuous_exp.comp (continuous_const.mul hScl_f_cont)
    rw [integral_sub
      (integrable_continuous_linkHaar4D G (continuous_wilsonBoltzmann4D G hs β_bare))
      ((integrable_continuous_linkHaar4D G hc_m).const_mul _), integral_const_mul]
    have hZeq :
        (∫ V, dressedBoltzmann4D s 0 0 Kf_m V ∂(linkHaar4D G (boxFull4D M₀))) = Z_f₀ :=
      rfl
    change wilsonPartition4D G s β_bare (boxFull4D M₀) -
      z_h ^ 2 * (∫ V, dressedBoltzmann4D s 0 0 Kf_m V ∂(linkHaar4D G (boxFull4D M₀))) = 0
    rw [hZeq]
    linarith [hZf_bare_eq]
  have hZh_m_nn : 0 ≤ dressedPartition4D G T_bad.s_plaq 0 T_bad.c_rect (boxHalf4D M₀)
      (fun U' ↦ -T_bad.β_orth * T_bad.S_cl_h U' + localPatchAction4D T_bad.Φ_loc U' +
        pinnedLongPolymerAction4D T_bad.W_pin_h U' + T_bad.R_wrap_h U') :=
    integral_nonneg fun _ ↦ (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
  have hZf_m_nn : 0 ≤ dressedPartition4D G T_bad.s_plaq 0 T_bad.c_rect (boxFull4D M₀)
      (fun V' ↦ -T_bad.β_orth * T_bad.S_cl_f V' + localPatchAction4D T_bad.Φ_loc V' +
        pinnedLongPolymerAction4D T_bad.W_pin_f V' + T_bad.R_wrap_f V') :=
    integral_nonneg fun _ ↦ (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
  have hmem : wilsonTheory G hs β_bare ∈ SchurUVTargetBall G L β_target M₀ := by
    refine ⟨T_bad, rfl, rfl,
      { hβ_lo := le_rfl
        hβ_hi := hβt
        htube_f := ⟨le_rfl, by dsimp [T_bad]; rw [abs_zero]; positivity,
          by dsimp [T_bad]; rw [hbn0_f]; positivity⟩
        htube_h := ⟨le_rfl, by dsimp [T_bad]; rw [abs_zero]; positivity,
          by dsimp [T_bad]; rw [hbn0_h]; positivity⟩
        hΦ_bd := fun _ ↦ by dsimp [T_bad]; rw [abs_zero]; positivity
        hΦ_osc := fun _ _ _ _ ↦ by dsimp [T_bad]; rw [sub_self, abs_zero]; positivity
        hScl_h_ceil := fun _ ↦ by dsimp [T_bad]; positivity
        hScl_f_ceil := fun V ↦ by
          dsimp [T_bad]; rw [abs_of_nonneg hs1_nn]; exact hScl_f_ceil V
        hScl_h_osc := fun _ _ _ _ ↦ by dsimp [T_bad]; rw [sub_self, abs_zero]; positivity
        hScl_f_osc := by
          dsimp [T_bad]; simp_rw [abs_of_nonneg hs1_nn]; exact hScl_f_osc
        hRw_h_bd := fun _ ↦ by dsimp [T_bad]; rw [abs_zero]; norm_num
        hRw_f_bd := fun _ ↦ by dsimp [T_bad]; rw [abs_zero]; norm_num
        hElf_h_bd := by
          rw [hEh_int0, abs_zero]
          exact mul_nonneg (by norm_num) (mul_nonneg hz_h_pos.le hZh_m_nn)
        hElf_f_bd := by
          rw [hEf_int0, abs_zero]
          exact mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg hz_h_pos.le 2) hZf_m_nn) }⟩
  have hcold_bad := hcold _ hmem
  dsimp only at hβ_bare_eq
  rw [theoryDefect_wilsonTheory G hs hβ_bare_nn M₀, hβ_bare_eq] at hcold_bad
  linarith [htarget_gt]

/-- **CSXD1b (`stapledBlockKer_l1_pushforward_le`):**
    Exact `L¹` Markov contraction of `stapledBlockKer`: for every continuous fine remainder
    `E : (Link4D Nf → G) → ℝ`, its `stapledBlockKer` pushforward is continuous, preserves the
    signed `linkHaar4D` integral, and contracts the `L¹` norm. -/
theorem stapledBlockKer_l1_pushforward_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {E : (Link4D Nf → G) → ℝ} (hE : Continuous E) :
    Continuous (fun V : Link4D Nc → G ↦
      ∫ U : Link4D Nf → G, stapledBlockKer G s a U V * E U ∂(linkHaar4D G Nf)) ∧
    (∫ V : Link4D Nc → G,
      (∫ U : Link4D Nf → G, stapledBlockKer G s a U V * E U ∂(linkHaar4D G Nf))
      ∂(linkHaar4D G Nc)) =
      ∫ U : Link4D Nf → G, E U ∂(linkHaar4D G Nf) ∧
    (∫ V : Link4D Nc → G,
      |∫ U : Link4D Nf → G, stapledBlockKer G s a U V * E U ∂(linkHaar4D G Nf)|
      ∂(linkHaar4D G Nc)) ≤
      ∫ U : Link4D Nf → G, |E U| ∂(linkHaar4D G Nf) := by
  have hK := continuous_stapledBlockKer G (Nf := Nf) (Nc := Nc) hs a
  let F : (Link4D Nc → G) → (Link4D Nf → G) → ℝ :=
    fun V U ↦ stapledBlockKer G s a U V * E U
  have hswap : Continuous fun p : (Link4D Nc → G) × (Link4D Nf → G) ↦ (p.2, p.1) :=
    continuous_snd.prodMk continuous_fst
  have hF_uncurry : Continuous (Function.uncurry F) :=
    (hK.comp hswap).mul (hE.comp continuous_snd)
  let univProd : Set ((Link4D Nc → G) × (Link4D Nf → G)) := Set.univ
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn
    (s := univProd) hF_uncurry.continuousOn
  have hcont_push : Continuous (fun V : Link4D Nc → G ↦
      ∫ U : Link4D Nf → G, F V U ∂(linkHaar4D G Nf)) :=
    continuous_of_dominated
      (fun V ↦ (hF_uncurry.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (fun V ↦ Filter.Eventually.of_forall fun U ↦ hM (V, U) (Set.mem_univ _))
      (integrable_const M)
      (Filter.Eventually.of_forall fun U ↦
        hF_uncurry.comp (continuous_id.prodMk continuous_const))
  have hint_prod : Integrable (Function.uncurry F)
      ((linkHaar4D G Nc).prod (linkHaar4D G Nf)) :=
    hF_uncurry.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsigned : (∫ V : Link4D Nc → G,
      (∫ U : Link4D Nf → G, F V U ∂(linkHaar4D G Nf)) ∂(linkHaar4D G Nc)) =
      ∫ U : Link4D Nf → G, E U ∂(linkHaar4D G Nf) := by
    rw [integral_integral_swap hint_prod]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    dsimp only [F]
    rw [integral_mul_const, integral_stapledBlockKer G hs a U, one_mul]
  let F_abs : (Link4D Nc → G) → (Link4D Nf → G) → ℝ :=
    fun V U ↦ stapledBlockKer G s a U V * |E U|
  have hFabs_uncurry : Continuous (Function.uncurry F_abs) :=
    (hK.comp hswap).mul ((continuous_abs.comp hE).comp continuous_snd)
  have hint_abs_prod : Integrable (Function.uncurry F_abs)
      ((linkHaar4D G Nc).prod (linkHaar4D G Nf)) :=
    hFabs_uncurry.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨Ma, hMa⟩ := isCompact_univ.exists_bound_of_continuousOn
    (s := univProd) hFabs_uncurry.continuousOn
  have hcont_abs_push : Continuous (fun V : Link4D Nc → G ↦
      ∫ U : Link4D Nf → G, F_abs V U ∂(linkHaar4D G Nf)) :=
    continuous_of_dominated
      (fun V ↦ (hFabs_uncurry.comp
        (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (fun V ↦ Filter.Eventually.of_forall fun U ↦ hMa (V, U) (Set.mem_univ _))
      (integrable_const Ma)
      (Filter.Eventually.of_forall fun U ↦
        hFabs_uncurry.comp (continuous_id.prodMk continuous_const))
  have hpt_l1 : ∀ V : Link4D Nc → G,
      |∫ U : Link4D Nf → G, F V U ∂(linkHaar4D G Nf)| ≤
        ∫ U : Link4D Nf → G, F_abs V U ∂(linkHaar4D G Nf) := by
    intro V
    calc |∫ U : Link4D Nf → G, F V U ∂(linkHaar4D G Nf)|
        ≤ ∫ U : Link4D Nf → G, |F V U| ∂(linkHaar4D G Nf) :=
          abs_integral_le_integral_abs
      _ = ∫ U : Link4D Nf → G, F_abs V U ∂(linkHaar4D G Nf) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
          dsimp only [F, F_abs]
          rw [abs_mul, abs_of_pos (stapledBlockKer_pos G hs a U V)]
  have hl1 : (∫ V : Link4D Nc → G,
      |∫ U : Link4D Nf → G, F V U ∂(linkHaar4D G Nf)| ∂(linkHaar4D G Nc)) ≤
      ∫ U : Link4D Nf → G, |E U| ∂(linkHaar4D G Nf) := by
    calc (∫ V : Link4D Nc → G,
          |∫ U : Link4D Nf → G, F V U ∂(linkHaar4D G Nf)| ∂(linkHaar4D G Nc))
        ≤ ∫ V : Link4D Nc → G,
            (∫ U : Link4D Nf → G, F_abs V U ∂(linkHaar4D G Nf)) ∂(linkHaar4D G Nc) :=
          integral_mono (integrable_continuous_linkHaar4D G (continuous_abs.comp hcont_push))
            (integrable_continuous_linkHaar4D G hcont_abs_push) hpt_l1
      _ = ∫ U : Link4D Nf → G,
            (∫ V : Link4D Nc → G, F_abs V U ∂(linkHaar4D G Nc)) ∂(linkHaar4D G Nf) :=
          integral_integral_swap hint_abs_prod
      _ = ∫ U : Link4D Nf → G, |E U| ∂(linkHaar4D G Nf) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
          dsimp only [F_abs]
          rw [integral_mul_const, integral_stapledBlockKer G hs a U, one_mul]
  exact ⟨hcont_push, hsigned, hl1⟩

end CSXD1

/-! ## Section 2 (`CSXD2`): Coupled Range-`r₀` `L¹`-Dressed Target Balls -/

section CSXD2

/-- Local gauge transformation on a range-`r₀` hypercube `[0, r₀]^4` driven by site elements on
    `[0, r₀ + 1]^4`. -/
def patchGaugeTransform {r₀ : ℕ} {G : Type*} [Group G]
    (g : (Fin 4 → Fin (r₀ + 2)) → G)
    (P : PatchLinkIdx r₀ → G) : PatchLinkIdx r₀ → G :=
  fun p ↦
    let u_base : Fin 4 → Fin (r₀ + 2) := fun ρ ↦ ⟨(p.1 ρ).val, by omega⟩
    let u_tip : Fin 4 → Fin (r₀ + 2) :=
      Function.update u_base p.2 ⟨(p.1 p.2).val + 1, by omega⟩
    g u_base * P p * (g u_tip)⁻¹

/-- Torus-independent local gauge invariance of a range-`r₀` patch potential
    `Φ : (PatchLinkIdx r₀ → G) → ℝ`. -/
def IsPatchGaugeInvariant {r₀ : ℕ} {G : Type*} [Group G]
    (Φ : (PatchLinkIdx r₀ → G) → ℝ) : Prop :=
  ∀ (g : (Fin 4 → Fin (r₀ + 2)) → G) (P : PatchLinkIdx r₀ → G),
    Φ (patchGaugeTransform g P) = Φ P

lemma isPatchGaugeInvariant_zero {r₀ : ℕ} {G : Type*} [Group G] :
    IsPatchGaugeInvariant (0 : (PatchLinkIdx r₀ → G) → ℝ) :=
  fun _ _ ↦ rfl

lemma patchAt4D_gaugeTransform_eq {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {r₀ : ℕ}
    {G : Type*} [Group G] (g : Site4D N → G) (U : Link4D N → G) (x : Site4D N) :
    patchAt4D r₀ (gaugeTransform4D g U) x =
      patchGaugeTransform
        (fun v : Fin 4 → Fin (r₀ + 2) ↦ g (fun ρ ↦ x ρ + ((v ρ).val : ZMod (N ρ))))
        (patchAt4D r₀ U x) := by
  funext p
  unfold patchAt4D gaugeTransform4D patchGaugeTransform
  dsimp only
  have hbase : (fun ρ ↦ x ρ + (((p.1 ρ).val : ℕ) : ZMod (N ρ))) = offsetSite4D x p.1 := rfl
  have htip : (fun ρ ↦ x ρ +
      (((Function.update (fun ρ' : Fin 4 ↦ (⟨(p.1 ρ').val, by omega⟩ : Fin (r₀ + 2)))
        p.2 ⟨(p.1 p.2).val + 1, by omega⟩ ρ).val : ℕ) : ZMod (N ρ))) =
      shiftSite4D (offsetSite4D x p.1) p.2 := by
    funext ρ
    by_cases hρ : ρ = p.2
    · subst hρ
      simp only [Function.update_self, shiftSite4D, offsetSite4D]
      push_cast
      ring
    · simp [Function.update_of_ne hρ, shiftSite4D, offsetSite4D]
  rw [hbase, htip]

lemma rect1x2Holonomy4D_gaugeTransform_conj {N : Fin 4 → ℕ} {G : Type*} [Group G]
    (g : Site4D N → G) (U : Link4D N → G) (x : Site4D N) (μ ν : Fin 4) :
    rect1x2Holonomy4D (gaugeTransform4D g U) x μ ν =
      g x * rect1x2Holonomy4D U x μ ν * (g x)⁻¹ := by
  have hcomm : shiftSite4D (shiftSite4D (shiftSite4D x ν) μ) μ =
      shiftSite4D (shiftSite4D (shiftSite4D x μ) μ) ν := by
    by_cases hne : μ = ν
    · subst hne; rfl
    · rw [shiftSite4D_comm x (Ne.symm hne),
        shiftSite4D_comm (shiftSite4D x μ) (Ne.symm hne)]
  unfold rect1x2Holonomy4D gaugeTransform4D
  dsimp only
  rw [hcomm]
  group

lemma dressedSiteTerm_gaugeInvariant {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {r₀ : ℕ}
    {G : Type*} [Group G]
    {s : G → ℝ} (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (β c_rect : ℝ) {Φ : (PatchLinkIdx r₀ → G) → ℝ} (hΦ_gi : IsPatchGaugeInvariant Φ)
    (x : Site4D N) :
    IsGaugeInvariantObs (dressedSiteTerm (N := N) s β c_rect Φ x) := by
  intro g U
  unfold dressedSiteTerm
  have hp : (∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
      s (plaquetteHolonomy4D (gaugeTransform4D g U) (x, pq))) =
      ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, s (plaquetteHolonomy4D U (x, pq)) :=
    Finset.sum_congr rfl fun pq _ ↦ by rw [plaquetteHolonomy4D_gaugeTransform, hs_conj]
  have hr : (∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ,
      s (rect1x2Holonomy4D (gaugeTransform4D g U) x μ ν)) =
      ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ, s (rect1x2Holonomy4D U x μ ν) :=
    Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ by
      rw [rect1x2Holonomy4D_gaugeTransform_conj, hs_conj]
  rw [hp, hr, patchAt4D_gaugeTransform_eq, hΦ_gi]

/-- **CSXD2a (`CoupledL1SchurTheory`):**
    `r₀`-parametric coupled `L¹`-dressed packaging sharing `(β_eff, c_rect, Φ_loc)` across
    `boxHalf4D L_cur` and `boxFull4D L_cur` (`0` `ColdAt`/`defect` tokens in definition DAG). -/
structure CoupledL1SchurTheory
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (r₀ L_cur : ℕ) [NeZero L_cur] where
  sideTheory : GradedBridgeReduction4D.SideTheory G
  β_eff : ℝ
  c_rect : ℝ
  Φ_loc : (PatchLinkIdx r₀ → G) → ℝ
  hΦ_cont : Continuous Φ_loc
  hΦ_gi : IsPatchGaugeInvariant Φ_loc
  s_plaq : G → ℝ
  hs_cont : Continuous s_plaq
  β_bare : ℝ
  hβ_bare : 0 ≤ β_bare
  sharpnesses : List ℝ
  hsharp_pos : ∀ a ∈ sharpnesses, 0 < a
  hpush : sideTheory =
    GradedBridgeReduction4D.blockAlong G hs_cont sharpnesses
      (GradedBridgeReduction4D.wilsonTheory G hs_cont β_bare)
  hside_pos : ∀ (M : ℕ) [NeZero M],
    (∀ U, 0 < (sideTheory M).half U) ∧ (∀ V, 0 < (sideTheory M).full V)
  z_half : ℝ
  hz_half_pos : 0 < z_half
  R_wrap_h : (Link4D (boxHalf4D L_cur) → G) → ℝ
  R_wrap_f : (Link4D (boxFull4D L_cur) → G) → ℝ
  E_lf_h : (Link4D (boxHalf4D L_cur) → G) → ℝ
  E_lf_f : (Link4D (boxFull4D L_cur) → G) → ℝ
  hR_h_cont : Continuous R_wrap_h
  hR_f_cont : Continuous R_wrap_f
  hE_h_cont : Continuous E_lf_h
  hE_f_cont : Continuous E_lf_f
  hdensity_half : ∀ U : Link4D (boxHalf4D L_cur) → G,
    (sideTheory L_cur).half U =
      z_half * dressedBoltzmann4D s_plaq β_eff c_rect
        (fun U' ↦ localPatchAction4D Φ_loc U' + R_wrap_h U') U + E_lf_h U
  hdensity_full : ∀ V : Link4D (boxFull4D L_cur) → G,
    (sideTheory L_cur).full V =
      z_half ^ 2 * dressedBoltzmann4D s_plaq β_eff c_rect
        (fun V' ↦ localPatchAction4D Φ_loc V' + R_wrap_f V') V + E_lf_f V

/-- **CSXD2b (`InCoupledL1SchurTube`):**
    Quantitative coupled `L¹`-dressed tube domain (`betaUVFloor G L ≤ β_eff ≤ β_target`,
    rectangular and range-`r₀` patch bounds, wrapping bounds `(1 / 2560, 1 / 1280)`, and
    `L¹` `linkHaar4D` remainder bounds `(1 / 5120, 1 / 2560)`). -/
structure InCoupledL1SchurTube
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (r₀ : ℕ) (β_target : ℝ)
    {L_cur : ℕ} [NeZero L_cur] (T : CoupledL1SchurTheory G r₀ L_cur) : Prop where
  hβ_lo : betaUVFloor G L ≤ T.β_eff
  hβ_hi : T.β_eff ≤ β_target
  hrect_bd : |T.c_rect| ≤ 4 * cRectGenUV G L / T.β_eff
  hΦ_bd : ∀ p : PatchLinkIdx r₀ → G,
    |T.Φ_loc p| ≤ 4 * cKpUV G L * Real.exp (-(cLfUV * betaUVFloor G L))
  hΦ_osc : Aperanton.Measure.OscBound T.Φ_loc
    (fun _ ↦ 8 * cKpUV G L * Real.exp (-(cLfUV * betaUVFloor G L)))
  hRw_h_bd : ∀ U : Link4D (boxHalf4D L_cur) → G, |T.R_wrap_h U| ≤ 1 / 2560
  hRw_f_bd : ∀ V : Link4D (boxFull4D L_cur) → G, |T.R_wrap_f V| ≤ 1 / 1280
  hElf_h_l1 : ∫ U, |T.E_lf_h U| ∂(linkHaar4D G (boxHalf4D L_cur)) ≤
    (1 / 5120 : ℝ) *
      (T.z_half * dressedPartition4D G T.s_plaq T.β_eff T.c_rect (boxHalf4D L_cur)
        (fun U' ↦ localPatchAction4D T.Φ_loc U' + T.R_wrap_h U'))
  hElf_f_l1 : ∫ V, |T.E_lf_f V| ∂(linkHaar4D G (boxFull4D L_cur)) ≤
    (1 / 2560 : ℝ) * (T.z_half ^ 2 *
      dressedPartition4D G T.s_plaq T.β_eff T.c_rect (boxFull4D L_cur)
        (fun V' ↦ localPatchAction4D T.Φ_loc V' + T.R_wrap_f V'))

/-- **CSXD2c (`CoupledL1FaithfulTargetBall`):**
    Carrier-parametric coupled `L¹`-dressed target ball for arbitrary
    `F : FaithfulGaugeCarrier G d` (`0` `ColdAt`/`defect` tokens in definition DAG, covering
    reducible Dirac `spin4kDiracFaithfulCarrier` on `Spin(4k)`). -/
def CoupledL1FaithfulTargetBall
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (r₀ : ℕ) (β_target : ℝ) (M₀ : ℕ) [NeZero M₀] :
    Set (GradedBridgeReduction4D.SideTheory G) :=
  {S | ∃ T : CoupledL1SchurTheory G r₀ M₀,
    T.sideTheory = S ∧
    T.s_plaq = F.wilsonPlaq ∧
    InCoupledL1SchurTube G L r₀ β_target T}

/-- **CSXD2d (`CoupledL1SchurUVTargetBall`):**
    Coupled `L¹`-dressed target ball specialized to `L.carrier.wilsonPlaq`
    (`0` `ColdAt`/`defect` tokens in definition DAG). -/
def CoupledL1SchurUVTargetBall
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (r₀ : ℕ) (β_target : ℝ) (M₀ : ℕ) [NeZero M₀] :
    Set (GradedBridgeReduction4D.SideTheory G) :=
  {S | ∃ T : CoupledL1SchurTheory G r₀ M₀,
    T.sideTheory = S ∧
    T.s_plaq = L.carrier.wilsonPlaq ∧
    InCoupledL1SchurTube G L r₀ β_target T}

private lemma card_plaquette4D_full_eq_two_half_csxd (M₀ : ℕ) [NeZero M₀] :
    (Fintype.card (Plaquette4D (boxFull4D M₀)) : ℝ) =
      2 * (Fintype.card (Plaquette4D (boxHalf4D M₀)) : ℝ) := by
  rw [card_plaquette4D, card_plaquette4D]
  push_cast
  simp [Fin.prod_univ_four, boxFull4D, boxHalf4D]
  ring

private lemma dressedBoltzmann4D_shift_Scl_zero {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {G : Type*} [Group G] (s : G → ℝ) (β c_rect : ℝ)
    (K : (Link4D N → G) → ℝ) (U : Link4D N → G) :
    dressedBoltzmann4D s β c_rect K U =
      Real.exp (β * (Fintype.card (Plaquette4D N) : ℝ) * s 1) *
        dressedBoltzmann4D s 0 c_rect (fun U' ↦ -β * S_cl_zero s U' + K U') U := by
  unfold dressedBoltzmann4D wilsonBoltzmann4D wilsonAction4D symanzikPolymerTilt
    S_cl_zero wilsonDeficit4D
  simp only [zero_mul, Real.exp_zero, one_mul]
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- **CSXD2e (`coupledL1SchurUVTargetBall_two_subset_schurUVTargetBall`):**
    At patch radius `r₀ = 2`, every theory in `CoupledL1SchurUVTargetBall G L 2 β_target M₀`
    coerces into `SchurUVTargetBall G L β_target M₀` (`|∫ E_lf| ≤ ∫ |E_lf|`). -/
theorem coupledL1SchurUVTargetBall_two_subset_schurUVTargetBall
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (β_target : ℝ) (M₀ : ℕ) [NeZero M₀] :
    CoupledL1SchurUVTargetBall G L 2 β_target M₀ ⊆ SchurUVTargetBall G L β_target M₀ := by
  rintro S ⟨T, rfl, hsT, htube⟩
  set s := L.carrier.wilsonPlaq
  have hs : Continuous s := L.carrier.continuous_wilsonPlaq
  have hs1 : s 1 = (L.repDim : ℝ) := charPlaq_one_dim L.carrier.rep
  have hs1_nn : 0 ≤ s 1 := by rw [hs1]; positivity
  have hs_abs : ∀ g : G, |s g| ≤ (L.repDim : ℝ) := abs_charPlaq_le_dim G L.carrier.rep
  have hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u := charPlaq_conj G L.carrier.rep
  have hs_max : ∀ g : G, s g ≤ s 1 := fun g ↦ by
    rw [hs1]; exact (le_abs_self _).trans (hs_abs g)
  have hs_min : ∀ g : G, -s 1 ≤ s g := fun g ↦ by
    rw [hs1]; exact (abs_le.mp (hs_abs g)).1
  have hiter_h := (S_cl_iter_props hs hs_conj hs1_nn hs_max hs_min).1
    (Nc := boxHalf4D M₀) 0 Fin.elim0 (fun j ↦ Fin.elim0 j)
  have hiter_f := (S_cl_iter_props hs hs_conj hs1_nn hs_max hs_min).1
    (Nc := boxFull4D M₀) 0 Fin.elim0 (fun j ↦ Fin.elim0 j)
  change Continuous (S_cl_zero (N := boxHalf4D M₀) s) ∧ _ at hiter_h
  change Continuous (S_cl_zero (N := boxFull4D M₀) s) ∧ _ at hiter_f
  obtain ⟨hScl_h_cont, hScl_h_nn, hScl_h_vac, _, _, _, hScl_h_ceil, hScl_h_osc⟩ := hiter_h
  obtain ⟨hScl_f_cont, hScl_f_nn, hScl_f_vac, _, _, _, hScl_f_ceil, hScl_f_osc⟩ := hiter_f
  let P_h : ℝ := (Fintype.card (Plaquette4D (boxHalf4D M₀)) : ℝ)
  let P_f : ℝ := (Fintype.card (Plaquette4D (boxFull4D M₀)) : ℝ)
  let e_h : ℝ := Real.exp (T.β_eff * P_h * T.s_plaq 1)
  have he_f : Real.exp (T.β_eff * P_f * T.s_plaq 1) = e_h ^ 2 := by
    dsimp [e_h, P_f, P_h]
    rw [sq, ← Real.exp_add, card_plaquette4D_full_eq_two_half_csxd M₀]
    congr 1; ring
  let T_bws : SchurDressedUVTheory G M₀ :=
    { sideTheory := T.sideTheory
      β_orth := T.β_eff
      c_rect := T.c_rect
      S_cl_h := S_cl_zero T.s_plaq
      S_cl_f := S_cl_zero T.s_plaq
      Φ_loc := T.Φ_loc
      W_pin_h := fun _ _ ↦ 0
      W_pin_f := fun _ _ ↦ 0
      K_poly_h := fun _ ↦ 0
      K_poly := fun _ ↦ 0
      hScl_h_cont := by rw [hsT]; exact hScl_h_cont
      hScl_f_cont := by rw [hsT]; exact hScl_f_cont
      hScl_h_nonneg := by rw [hsT]; exact hScl_h_nn
      hScl_f_nonneg := by rw [hsT]; exact hScl_f_nn
      hScl_h_vac := by rw [hsT]; exact hScl_h_vac
      hScl_f_vac := by rw [hsT]; exact hScl_f_vac
      hΦ_cont := T.hΦ_cont
      hW_h_cont := fun _ ↦ continuous_const
      hW_f_cont := fun _ ↦ continuous_const
      hW_h_long := fun _ _ _ ↦ rfl
      hW_f_long := fun _ _ _ ↦ rfl
      hW_h_pinned := fun _ _ _ ↦ rfl
      hW_f_pinned := fun _ _ _ ↦ rfl
      hK_h_nonneg := fun _ ↦ le_rfl
      hK_h_pinned := fun _ _ ↦ rfl
      hW_h_le_K := fun _ _ ↦ by simp
      hK_nonneg := fun _ ↦ le_rfl
      hK_pinned := fun _ _ ↦ rfl
      hW_f_le_K := fun _ _ ↦ by simp
      s_plaq := T.s_plaq
      hs_cont := T.hs_cont
      β_bare := T.β_bare
      hβ_bare := T.hβ_bare
      sharpnesses := T.sharpnesses
      hsharp_pos := T.hsharp_pos
      hpush := T.hpush
      hside_pos := T.hside_pos
      z_half := T.z_half * e_h
      hz_half_pos := mul_pos T.hz_half_pos (Real.exp_pos _)
      R_wrap_h := T.R_wrap_h
      R_wrap_f := T.R_wrap_f
      E_lf_h := T.E_lf_h
      E_lf_f := T.E_lf_f
      hR_h_cont := T.hR_h_cont
      hR_f_cont := T.hR_f_cont
      hE_h_cont := T.hE_h_cont
      hE_f_cont := T.hE_f_cont
      hdensity_half := fun U ↦ by
        rw [T.hdensity_half U, dressedBoltzmann4D_shift_Scl_zero T.s_plaq T.β_eff T.c_rect
          (fun U' ↦ localPatchAction4D T.Φ_loc U' + T.R_wrap_h U') U]
        dsimp only [e_h, P_h, pinnedLongPolymerAction4D]
        simp only [Finset.sum_const_zero, add_zero]
        have hK : (fun U' : Link4D (boxHalf4D M₀) → G ↦
            -T.β_eff * S_cl_zero T.s_plaq U' +
              (localPatchAction4D T.Φ_loc U' + T.R_wrap_h U')) =
            (fun U' ↦ -T.β_eff * S_cl_zero T.s_plaq U' + localPatchAction4D T.Φ_loc U' +
              T.R_wrap_h U') := funext fun U' ↦ by ring
        rw [hK]; ring
      hdensity_full := fun V ↦ by
        rw [T.hdensity_full V, dressedBoltzmann4D_shift_Scl_zero T.s_plaq T.β_eff T.c_rect
          (fun V' ↦ localPatchAction4D T.Φ_loc V' + T.R_wrap_f V') V]
        rw [mul_pow, ← he_f]
        dsimp only [P_f, pinnedLongPolymerAction4D]
        simp only [Finset.sum_const_zero, add_zero]
        have hK : (fun V' : Link4D (boxFull4D M₀) → G ↦
            -T.β_eff * S_cl_zero T.s_plaq V' +
              (localPatchAction4D T.Φ_loc V' + T.R_wrap_f V')) =
            (fun V' ↦ -T.β_eff * S_cl_zero T.s_plaq V' + localPatchAction4D T.Φ_loc V' +
              T.R_wrap_f V') := funext fun V' ↦ by ring
        rw [hK]; ring }
  have hbn0_f : polymerBanachNorm kappaBanachUV (torusSpan4D (boxFull4D M₀))
      (fun _ ↦ (0 : ℝ)) = 0 := by unfold polymerBanachNorm; simp
  have hbn0_h : polymerBanachNorm kappaBanachUV (torusSpan4D (boxHalf4D M₀))
      (fun _ ↦ (0 : ℝ)) = 0 := by unfold polymerBanachNorm; simp
  obtain ⟨_, _, hCkp_pos⟩ := betaUVFloor_ge_four_and_pos G L
  have hZh_prod : T_bws.z_half * dressedPartition4D G T_bws.s_plaq 0 T_bws.c_rect (boxHalf4D M₀)
      (fun U' ↦ -T_bws.β_orth * T_bws.S_cl_h U' + localPatchAction4D T_bws.Φ_loc U' +
        pinnedLongPolymerAction4D T_bws.W_pin_h U' + T_bws.R_wrap_h U') =
      T.z_half * dressedPartition4D G T.s_plaq T.β_eff T.c_rect (boxHalf4D M₀)
        (fun U' ↦ localPatchAction4D T.Φ_loc U' + T.R_wrap_h U') := by
    dsimp only [T_bws]
    unfold dressedPartition4D
    rw [mul_assoc, ← integral_const_mul]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    rw [dressedBoltzmann4D_shift_Scl_zero T.s_plaq T.β_eff T.c_rect
      (fun U' ↦ localPatchAction4D T.Φ_loc U' + T.R_wrap_h U') U]
    dsimp only [e_h, P_h, pinnedLongPolymerAction4D]
    simp only [Finset.sum_const_zero, add_zero]
    have hK : (fun U' : Link4D (boxHalf4D M₀) → G ↦
        -T.β_eff * S_cl_zero T.s_plaq U' + localPatchAction4D T.Φ_loc U' + T.R_wrap_h U') =
        (fun U' ↦ -T.β_eff * S_cl_zero T.s_plaq U' +
          (localPatchAction4D T.Φ_loc U' + T.R_wrap_h U')) := funext fun U' ↦ by ring
    rw [hK]
  have hZf_prod : T_bws.z_half ^ 2 *
      dressedPartition4D G T_bws.s_plaq 0 T_bws.c_rect (boxFull4D M₀)
        (fun V' ↦ -T_bws.β_orth * T_bws.S_cl_f V' + localPatchAction4D T_bws.Φ_loc V' +
          pinnedLongPolymerAction4D T_bws.W_pin_f V' + T_bws.R_wrap_f V') =
      T.z_half ^ 2 * dressedPartition4D G T.s_plaq T.β_eff T.c_rect (boxFull4D M₀)
        (fun V' ↦ localPatchAction4D T.Φ_loc V' + T.R_wrap_f V') := by
    dsimp only [T_bws]
    unfold dressedPartition4D
    rw [mul_pow, ← he_f, mul_assoc, ← integral_const_mul]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
    rw [dressedBoltzmann4D_shift_Scl_zero T.s_plaq T.β_eff T.c_rect
      (fun V' ↦ localPatchAction4D T.Φ_loc V' + T.R_wrap_f V') V]
    dsimp only [P_f, pinnedLongPolymerAction4D]
    simp only [Finset.sum_const_zero, add_zero]
    have hK : (fun V' : Link4D (boxFull4D M₀) → G ↦
        -T.β_eff * S_cl_zero T.s_plaq V' + localPatchAction4D T.Φ_loc V' + T.R_wrap_f V') =
        (fun V' ↦ -T.β_eff * S_cl_zero T.s_plaq V' +
          (localPatchAction4D T.Φ_loc V' + T.R_wrap_f V')) := funext fun V' ↦ by ring
    rw [hK]
  refine ⟨T_bws, rfl, hsT,
    { hβ_lo := htube.hβ_lo
      hβ_hi := htube.hβ_hi
      htube_f := ⟨htube.hβ_lo, htube.hrect_bd, by dsimp [T_bws]; rw [hbn0_f]; positivity⟩
      htube_h := ⟨htube.hβ_lo, htube.hrect_bd, by dsimp [T_bws]; rw [hbn0_h]; positivity⟩
      hΦ_bd := htube.hΦ_bd
      hΦ_osc := htube.hΦ_osc
      hScl_h_ceil := fun U ↦ by
        dsimp [T_bws]; rw [hsT, abs_of_nonneg hs1_nn]; exact hScl_h_ceil U
      hScl_f_ceil := fun V ↦ by
        dsimp [T_bws]; rw [hsT, abs_of_nonneg hs1_nn]; exact hScl_f_ceil V
      hScl_h_osc := by
        dsimp [T_bws]; rw [hsT]; simp_rw [abs_of_nonneg hs1_nn]; exact hScl_h_osc
      hScl_f_osc := by
        dsimp [T_bws]; rw [hsT]; simp_rw [abs_of_nonneg hs1_nn]; exact hScl_f_osc
      hRw_h_bd := htube.hRw_h_bd
      hRw_f_bd := htube.hRw_f_bd
      hElf_h_bd := by
        rw [hZh_prod]
        exact abs_integral_le_integral_abs.trans htube.hElf_h_l1
      hElf_f_bd := by
        rw [hZf_prod]
        exact abs_integral_le_integral_abs.trans htube.hElf_f_l1 }⟩

/-- **CSXD2f (`coupledL1Tube_defect_close_to_dressed`):**
    1. Every `T : CoupledL1SchurTheory G r₀ M₀` in `InCoupledL1SchurTube G L r₀ β_target`
       satisfies
       `|theoryDefect G T.sideTheory M₀ - dressedSwapDefect4D G T.s_plaq T.β_eff T.c_rect M₀
         (localPatchAction4D T.Φ_loc) (localPatchAction4D T.Φ_loc)| ≤ 1 / 160`
       (`4 * (1 / 1280) = 1 / 320 ≤ 1 / 160`).
    2. Across any `CoupledL1FaithfulTargetBall` or `CoupledL1SchurUVTargetBall`
       (`|s_plaq| ≤ b_s`), `theoryDefect G S M₀` is uniformly bounded above by a finite
       ceiling depending only on `(G, L, b_s, β_target, M₀)`. -/
theorem coupledL1Tube_defect_close_to_dressed
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (r₀ : ℕ) {β_target : ℝ} (hβt : betaUVFloor G L ≤ β_target)
    (M₀ : ℕ) [NeZero M₀] :
    (∀ (T : CoupledL1SchurTheory G r₀ M₀), InCoupledL1SchurTube G L r₀ β_target T →
      |GradedBridgeReduction4D.theoryDefect G T.sideTheory M₀ -
        dressedSwapDefect4D G T.s_plaq T.β_eff T.c_rect M₀
          (localPatchAction4D T.Φ_loc) (localPatchAction4D T.Φ_loc)| ≤ 1 / 160) ∧
    (∀ {b_s : ℝ} (_hb_nn : 0 ≤ b_s),
      ∃ M_ceil : ℝ, ∀ (T : CoupledL1SchurTheory G r₀ M₀),
        (∀ g : G, |T.s_plaq g| ≤ b_s) →
        InCoupledL1SchurTube G L r₀ β_target T →
        GradedBridgeReduction4D.theoryDefect G T.sideTheory M₀ ≤ M_ceil) := by
  have hclose : ∀ (T : CoupledL1SchurTheory G r₀ M₀),
      InCoupledL1SchurTube G L r₀ β_target T →
      |GradedBridgeReduction4D.theoryDefect G T.sideTheory M₀ -
        dressedSwapDefect4D G T.s_plaq T.β_eff T.c_rect M₀
          (localPatchAction4D T.Φ_loc) (localPatchAction4D T.Φ_loc)| ≤ 1 / 160 := by
    intro T htube
    let Kh₀ : (Link4D (boxHalf4D M₀) → G) → ℝ :=
      fun U ↦ localPatchAction4D T.Φ_loc U + T.R_wrap_h U
    let Kf₀ : (Link4D (boxFull4D M₀) → G) → ℝ :=
      fun V ↦ localPatchAction4D T.Φ_loc V + T.R_wrap_f V
    have hKh₀_cont : Continuous Kh₀ :=
      (continuous_localPatchAction4D T.hΦ_cont).add T.hR_h_cont
    have hKf₀_cont : Continuous Kf₀ :=
      (continuous_localPatchAction4D T.hΦ_cont).add T.hR_f_cont
    have hBh_cont : Continuous (dressedBoltzmann4D T.s_plaq T.β_eff T.c_rect Kh₀) :=
      (continuous_wilsonBoltzmann4D G T.hs_cont T.β_eff).mul
        (Real.continuous_exp.comp
          ((continuous_const.mul (continuous_symanzikRectAction4D T.hs_cont)).add hKh₀_cont))
    have hBf_cont : Continuous (dressedBoltzmann4D T.s_plaq T.β_eff T.c_rect Kf₀) :=
      (continuous_wilsonBoltzmann4D G T.hs_cont T.β_eff).mul
        (Real.continuous_exp.comp
          ((continuous_const.mul (continuous_symanzikRectAction4D T.hs_cont)).add hKf₀_cont))
    set Z_h₀ := dressedPartition4D G T.s_plaq T.β_eff T.c_rect (boxHalf4D M₀) Kh₀
    set Z_f₀ := dressedPartition4D G T.s_plaq T.β_eff T.c_rect (boxFull4D M₀) Kf₀
    have hZh₀_pos : 0 < Z_h₀ := by
      unfold Z_h₀ dressedPartition4D
      obtain ⟨u₀, _, hu₀⟩ :=
        isCompact_univ.exists_isMinOn Set.univ_nonempty hBh_cont.continuousOn
      calc (0 : ℝ) < dressedBoltzmann4D T.s_plaq T.β_eff T.c_rect Kh₀ u₀ :=
            mul_pos (Real.exp_pos _) (Real.exp_pos _)
        _ = ∫ _ : Link4D (boxHalf4D M₀) → G,
              dressedBoltzmann4D T.s_plaq T.β_eff T.c_rect Kh₀ u₀
              ∂(linkHaar4D G (boxHalf4D M₀)) := by simp
        _ ≤ ∫ U, dressedBoltzmann4D T.s_plaq T.β_eff T.c_rect Kh₀ U
              ∂(linkHaar4D G (boxHalf4D M₀)) :=
            integral_mono (integrable_const _) (integrable_continuous_linkHaar4D G hBh_cont)
              fun U ↦ hu₀ (Set.mem_univ U)
    have hZf₀_pos : 0 < Z_f₀ := by
      unfold Z_f₀ dressedPartition4D
      obtain ⟨v₀, _, hv₀⟩ :=
        isCompact_univ.exists_isMinOn Set.univ_nonempty hBf_cont.continuousOn
      calc (0 : ℝ) < dressedBoltzmann4D T.s_plaq T.β_eff T.c_rect Kf₀ v₀ :=
            mul_pos (Real.exp_pos _) (Real.exp_pos _)
        _ = ∫ _ : Link4D (boxFull4D M₀) → G,
              dressedBoltzmann4D T.s_plaq T.β_eff T.c_rect Kf₀ v₀
              ∂(linkHaar4D G (boxFull4D M₀)) := by simp
        _ ≤ ∫ V, dressedBoltzmann4D T.s_plaq T.β_eff T.c_rect Kf₀ V
              ∂(linkHaar4D G (boxFull4D M₀)) :=
            integral_mono (integrable_const _) (integrable_continuous_linkHaar4D G hBf_cont)
              fun V ↦ hv₀ (Set.mem_univ V)
    set I_eh := ∫ U, T.E_lf_h U ∂(linkHaar4D G (boxHalf4D M₀))
    set I_ef := ∫ V, T.E_lf_f V ∂(linkHaar4D G (boxFull4D M₀))
    set θ_h : ℝ := I_eh / (T.z_half * Z_h₀)
    set θ_f : ℝ := I_ef / (T.z_half ^ 2 * Z_f₀)
    have hden_h : 0 < T.z_half * Z_h₀ := mul_pos T.hz_half_pos hZh₀_pos
    have hden_f : 0 < T.z_half ^ 2 * Z_f₀ := mul_pos (pow_pos T.hz_half_pos 2) hZf₀_pos
    have hθ_h_le : |θ_h| ≤ 1 / 5120 := by
      rw [abs_div, abs_of_pos hden_h, div_le_iff₀ hden_h]
      exact abs_integral_le_integral_abs.trans htube.hElf_h_l1
    have hθ_f_le : |θ_f| ≤ 1 / 2560 := by
      rw [abs_div, abs_of_pos hden_f, div_le_iff₀ hden_f]
      exact abs_integral_le_integral_abs.trans htube.hElf_f_l1
    obtain ⟨h1θh_pos, hlog_θh⟩ := pos_and_abs_log_one_add_le_two_csxd
      (hθ_h_le.trans (by norm_num : (1 / 5120 : ℝ) ≤ 1 / 2))
    obtain ⟨h1θf_pos, hlog_θf⟩ := pos_and_abs_log_one_add_le_two_csxd
      (hθ_f_le.trans (by norm_num : (1 / 2560 : ℝ) ≤ 1 / 2))
    let R_tot_h : (Link4D (boxHalf4D M₀) → G) → ℝ :=
      fun U ↦ T.R_wrap_h U + Real.log (1 + θ_h)
    let R_tot_f : (Link4D (boxFull4D M₀) → G) → ℝ :=
      fun V ↦ T.R_wrap_f V + Real.log (1 + θ_f)
    have hRh_bd : ∀ U, |R_tot_h U| ≤ 1 / 1280 := fun U ↦ by
      calc |T.R_wrap_h U + Real.log (1 + θ_h)|
          ≤ |T.R_wrap_h U| + |Real.log (1 + θ_h)| := abs_add_le _ _
        _ ≤ 1 / 2560 + 2 * (1 / 5120) := add_le_add (htube.hRw_h_bd U)
            (hlog_θh.trans (mul_le_mul_of_nonneg_left hθ_h_le (by norm_num)))
        _ = 1 / 1280 := by norm_num
    have hRf_bd : ∀ V, |R_tot_f V| ≤ 2 * (1 / 1280) := fun V ↦ by
      calc |T.R_wrap_f V + Real.log (1 + θ_f)|
          ≤ |T.R_wrap_f V| + |Real.log (1 + θ_f)| := abs_add_le _ _
        _ ≤ 1 / 1280 + 2 * (1 / 2560) := add_le_add (htube.hRw_f_bd V)
            (hlog_θf.trans (mul_le_mul_of_nonneg_left hθ_f_le (by norm_num)))
        _ = 2 * (1 / 1280) := by norm_num
    have hPh_int : (∫ U, (T.sideTheory M₀).half U ∂(linkHaar4D G (boxHalf4D M₀))) =
        T.z_half * ((1 + θ_h) * Z_h₀) := by
      have h1 : (∫ U, (T.sideTheory M₀).half U ∂(linkHaar4D G (boxHalf4D M₀))) =
          (∫ U, T.z_half * dressedBoltzmann4D T.s_plaq T.β_eff T.c_rect Kh₀ U
            ∂(linkHaar4D G (boxHalf4D M₀))) + I_eh := by
        simp_rw [T.hdensity_half]
        exact integral_add (integrable_continuous_linkHaar4D G (continuous_const.mul hBh_cont))
          (integrable_continuous_linkHaar4D G T.hE_h_cont)
      rw [h1, integral_const_mul]
      change T.z_half * Z_h₀ + I_eh = T.z_half * ((1 + θ_h) * Z_h₀)
      have hθZ : θ_h * (T.z_half * Z_h₀) = I_eh := div_mul_cancel₀ I_eh hden_h.ne'
      linear_combination -hθZ
    have hPf_int : (∫ V, (T.sideTheory M₀).full V ∂(linkHaar4D G (boxFull4D M₀))) =
        T.z_half ^ 2 * ((1 + θ_f) * Z_f₀) := by
      have h1 : (∫ V, (T.sideTheory M₀).full V ∂(linkHaar4D G (boxFull4D M₀))) =
          (∫ V, T.z_half ^ 2 * dressedBoltzmann4D T.s_plaq T.β_eff T.c_rect Kf₀ V
            ∂(linkHaar4D G (boxFull4D M₀))) + I_ef := by
        simp_rw [T.hdensity_full]
        exact integral_add (integrable_continuous_linkHaar4D G (continuous_const.mul hBf_cont))
          (integrable_continuous_linkHaar4D G T.hE_f_cont)
      rw [h1, integral_const_mul]
      change T.z_half ^ 2 * Z_f₀ + I_ef = T.z_half ^ 2 * ((1 + θ_f) * Z_f₀)
      have hθZ : θ_f * (T.z_half ^ 2 * Z_f₀) = I_ef := div_mul_cancel₀ I_ef hden_f.ne'
      linear_combination -hθZ
    have hZt_h : dressedPartition4D G T.s_plaq T.β_eff T.c_rect (boxHalf4D M₀)
        (fun U ↦ localPatchAction4D T.Φ_loc U + R_tot_h U) = (1 + θ_h) * Z_h₀ := by
      unfold dressedPartition4D
      have hpt : ∀ U, dressedBoltzmann4D T.s_plaq T.β_eff T.c_rect
          (fun U' ↦ localPatchAction4D T.Φ_loc U' + R_tot_h U') U =
          (1 + θ_h) * dressedBoltzmann4D T.s_plaq T.β_eff T.c_rect Kh₀ U := fun U ↦ by
        unfold dressedBoltzmann4D symanzikPolymerTilt; dsimp only [R_tot_h, Kh₀]
        have hexp : T.c_rect * symanzikRectAction4D T.s_plaq U +
            (localPatchAction4D T.Φ_loc U + (T.R_wrap_h U + Real.log (1 + θ_h))) =
            (T.c_rect * symanzikRectAction4D T.s_plaq U +
              (localPatchAction4D T.Φ_loc U + T.R_wrap_h U)) + Real.log (1 + θ_h) := by ring
        rw [hexp, Real.exp_add, Real.exp_log h1θh_pos]; ring
      simp_rw [hpt]; exact integral_const_mul (1 + θ_h) _
    have hZt_f : dressedPartition4D G T.s_plaq T.β_eff T.c_rect (boxFull4D M₀)
        (fun V ↦ localPatchAction4D T.Φ_loc V + R_tot_f V) = (1 + θ_f) * Z_f₀ := by
      unfold dressedPartition4D
      have hpt : ∀ V, dressedBoltzmann4D T.s_plaq T.β_eff T.c_rect
          (fun V' ↦ localPatchAction4D T.Φ_loc V' + R_tot_f V') V =
          (1 + θ_f) * dressedBoltzmann4D T.s_plaq T.β_eff T.c_rect Kf₀ V := fun V ↦ by
        unfold dressedBoltzmann4D symanzikPolymerTilt; dsimp only [R_tot_f, Kf₀]
        have hexp : T.c_rect * symanzikRectAction4D T.s_plaq V +
            (localPatchAction4D T.Φ_loc V + (T.R_wrap_f V + Real.log (1 + θ_f))) =
            (T.c_rect * symanzikRectAction4D T.s_plaq V +
              (localPatchAction4D T.Φ_loc V + T.R_wrap_f V)) + Real.log (1 + θ_f) := by ring
        rw [hexp, Real.exp_add, Real.exp_log h1θf_pos]; ring
      simp_rw [hpt]; exact integral_const_mul (1 + θ_f) _
    have hdef_eq : GradedBridgeReduction4D.theoryDefect G T.sideTheory M₀ =
        dressedSwapDefect4D G T.s_plaq T.β_eff T.c_rect M₀
          (fun U ↦ localPatchAction4D T.Φ_loc U + R_tot_h U)
          (fun V ↦ localPatchAction4D T.Φ_loc V + R_tot_f V) := by
      unfold GradedBridgeReduction4D.theoryDefect GradedBridgeReduction4D.pairDefect
        dressedSwapDefect4D
      rw [hPh_int, hPf_int, hZt_h, hZt_f,
        Real.log_mul T.hz_half_pos.ne' (mul_pos h1θh_pos hZh₀_pos).ne',
        Real.log_mul (pow_pos T.hz_half_pos 2).ne' (mul_pos h1θf_pos hZf₀_pos).ne',
        Real.log_pow]
      push_cast; ring
    rw [hdef_eq]
    have hwrap := dressedSwapDefect4D_add_wrap_le (L := M₀) T.hs_cont T.β_eff T.c_rect
      (continuous_localPatchAction4D T.hΦ_cont) (T.hR_h_cont.add continuous_const)
      (continuous_localPatchAction4D T.hΦ_cont) (T.hR_f_cont.add continuous_const)
      hRh_bd hRf_bd
    exact hwrap.trans (by norm_num)
  refine ⟨hclose, fun {b_s} _hb_nn ↦ ?_⟩
  let N_h : ℝ := (Fintype.card (Site4D (boxHalf4D M₀)) : ℝ)
  let N_f : ℝ := (Fintype.card (Site4D (boxFull4D M₀)) : ℝ)
  let P_h : ℝ := (Fintype.card (Plaquette4D (boxHalf4D M₀)) : ℝ)
  let P_f : ℝ := (Fintype.card (Plaquette4D (boxFull4D M₀)) : ℝ)
  let B_h : ℝ := β_target * P_h * b_s + cRectGenUV G L * (12 * N_h * b_s) +
    N_h * (4 * cKpUV G L)
  let B_f : ℝ := β_target * P_f * b_s + cRectGenUV G L * (12 * N_f * b_s) +
    N_f * (4 * cKpUV G L)
  refine ⟨2 * B_h + B_f + 1, fun T hbs htube ↦ ?_⟩
  have hcl := hclose T htube
  obtain ⟨hfl4, hfl_pos, hCkp_pos⟩ := betaUVFloor_ge_four_and_pos G L
  have hβ_pos : 0 < T.β_eff := lt_of_lt_of_le hfl_pos htube.hβ_lo
  have hcr_le : |T.c_rect| ≤ cRectGenUV G L := by
    have h4 : 4 ≤ T.β_eff := hfl4.trans htube.hβ_lo
    have hC_pos : 0 < cRectGenUV G L := (oneLoopBetaShift2_pos G L).1
    have hdiv : 4 * cRectGenUV G L / T.β_eff ≤ cRectGenUV G L := by
      rw [div_le_iff₀ hβ_pos]; nlinarith
    exact htube.hrect_bd.trans hdiv
  have hexp_fl_le1 : Real.exp (-(cLfUV * betaUVFloor G L)) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr; unfold cLfUV; linarith
  have hΦ_pt : ∀ p : PatchLinkIdx r₀ → G, |T.Φ_loc p| ≤ 4 * cKpUV G L := fun p ↦
    (htube.hΦ_bd p).trans (by nlinarith)
  have hrect_abs : ∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (U : Link4D N → G),
      |symanzikRectAction4D T.s_plaq U| ≤ 12 * (Fintype.card (Site4D N) : ℝ) * b_s := by
    intro N _ U
    rw [symanzikRectAction4D_eq_sum_rect1x2]
    calc |∑ r : Rect1x2_4D N, T.s_plaq (rect1x2Holonomy4D U r.1 r.2.1.1 r.2.1.2)|
        ≤ ∑ r : Rect1x2_4D N, |T.s_plaq (rect1x2Holonomy4D U r.1 r.2.1.1 r.2.1.2)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r : Rect1x2_4D N, b_s := Finset.sum_le_sum fun _ _ ↦ hbs _
      _ = 12 * (Fintype.card (Site4D N) : ℝ) * b_s := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod,
            card_orderedDistinctAxes4D, nsmul_eq_mul]
          push_cast; ring
  have hplaq_abs : ∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (U : Link4D N → G),
      |wilsonAction4D T.s_plaq T.β_eff U| ≤
        β_target * ((Fintype.card (Plaquette4D N) : ℝ) * b_s) := by
    intro N _ U
    unfold wilsonAction4D
    rw [abs_mul, abs_of_pos hβ_pos]
    refine mul_le_mul htube.hβ_hi ?_ (abs_nonneg _) (lt_of_lt_of_le hfl_pos hβt).le
    calc |∑ p : Plaquette4D N, T.s_plaq (plaquetteHolonomy4D U p)|
        ≤ ∑ p : Plaquette4D N, |T.s_plaq (plaquetteHolonomy4D U p)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p : Plaquette4D N, b_s := Finset.sum_le_sum fun _ _ ↦ hbs _
      _ = (Fintype.card (Plaquette4D N) : ℝ) * b_s := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hloc_abs : ∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (U : Link4D N → G),
      |localPatchAction4D T.Φ_loc U| ≤ (Fintype.card (Site4D N) : ℝ) * (4 * cKpUV G L) := by
    intro N _ U
    unfold localPatchAction4D
    calc |∑ x : Site4D N, T.Φ_loc (patchAt4D r₀ U x)|
        ≤ ∑ x : Site4D N, |T.Φ_loc (patchAt4D r₀ U x)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x : Site4D N, (4 * cKpUV G L) := Finset.sum_le_sum fun _ _ ↦ hΦ_pt _
      _ = (Fintype.card (Site4D N) : ℝ) * (4 * cKpUV G L) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hBh_pt : ∀ U : Link4D (boxHalf4D M₀) → G,
      dressedBoltzmann4D T.s_plaq T.β_eff T.c_rect (localPatchAction4D T.Φ_loc) U ≤
        Real.exp B_h := fun U ↦ by
    unfold dressedBoltzmann4D wilsonBoltzmann4D symanzikPolymerTilt
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hp : wilsonAction4D T.s_plaq T.β_eff U ≤ β_target * P_h * b_s := by
      have h1 := hplaq_abs U
      dsimp only [P_h]; linarith [le_abs_self (wilsonAction4D T.s_plaq T.β_eff U)]
    have hr : T.c_rect * symanzikRectAction4D T.s_plaq U ≤ cRectGenUV G L * (12 * N_h * b_s) := by
      have h1 : |T.c_rect * symanzikRectAction4D T.s_plaq U| ≤
          cRectGenUV G L * (12 * N_h * b_s) := by
        rw [abs_mul]
        exact mul_le_mul hcr_le (hrect_abs U) (abs_nonneg _) (oneLoopBetaShift2_pos G L).1.le
      linarith [le_abs_self (T.c_rect * symanzikRectAction4D T.s_plaq U)]
    have hl := (abs_le.mp (hloc_abs U)).2
    dsimp only [B_h, N_h, P_h]; linarith
  have hBf_pt : ∀ V : Link4D (boxFull4D M₀) → G,
      Real.exp (-B_f) ≤
        dressedBoltzmann4D T.s_plaq T.β_eff T.c_rect
          (localPatchAction4D T.Φ_loc) V := fun V ↦ by
    unfold dressedBoltzmann4D wilsonBoltzmann4D symanzikPolymerTilt
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hp : -(β_target * P_f * b_s) ≤ wilsonAction4D T.s_plaq T.β_eff V := by
      have h1 := hplaq_abs V
      dsimp only [P_f]; linarith [(abs_le.mp h1).1]
    have hr : -(cRectGenUV G L * (12 * N_f * b_s)) ≤
        T.c_rect * symanzikRectAction4D T.s_plaq V := by
      have h1 : |T.c_rect * symanzikRectAction4D T.s_plaq V| ≤
          cRectGenUV G L * (12 * N_f * b_s) := by
        rw [abs_mul]
        exact mul_le_mul hcr_le (hrect_abs V) (abs_nonneg _) (oneLoopBetaShift2_pos G L).1.le
      linarith [(abs_le.mp h1).1]
    have hl := (abs_le.mp (hloc_abs V)).1
    dsimp only [B_f, N_f, P_f]; linarith
  have hWh_c : Continuous
      (dressedBoltzmann4D (N := boxHalf4D M₀) T.s_plaq T.β_eff T.c_rect
        (localPatchAction4D T.Φ_loc)) :=
    (continuous_wilsonBoltzmann4D G T.hs_cont T.β_eff).mul
      (Real.continuous_exp.comp
        ((continuous_const.mul (continuous_symanzikRectAction4D T.hs_cont)).add
          (continuous_localPatchAction4D T.hΦ_cont)))
  have hWf_c : Continuous
      (dressedBoltzmann4D (N := boxFull4D M₀) T.s_plaq T.β_eff T.c_rect
        (localPatchAction4D T.Φ_loc)) :=
    (continuous_wilsonBoltzmann4D G T.hs_cont T.β_eff).mul
      (Real.continuous_exp.comp
        ((continuous_const.mul (continuous_symanzikRectAction4D T.hs_cont)).add
          (continuous_localPatchAction4D T.hΦ_cont)))
  have hZh_pos : 0 < dressedPartition4D G T.s_plaq T.β_eff T.c_rect (boxHalf4D M₀)
      (localPatchAction4D T.Φ_loc) := by
    unfold dressedPartition4D
    obtain ⟨u₀, _, hu₀⟩ :=
      isCompact_univ.exists_isMinOn Set.univ_nonempty hWh_c.continuousOn
    calc (0 : ℝ) < dressedBoltzmann4D T.s_plaq T.β_eff T.c_rect
          (localPatchAction4D T.Φ_loc) u₀ := mul_pos (Real.exp_pos _) (Real.exp_pos _)
      _ = ∫ _ : Link4D (boxHalf4D M₀) → G,
            dressedBoltzmann4D T.s_plaq T.β_eff T.c_rect (localPatchAction4D T.Φ_loc) u₀
            ∂(linkHaar4D G (boxHalf4D M₀)) := by simp
      _ ≤ ∫ U, dressedBoltzmann4D T.s_plaq T.β_eff T.c_rect (localPatchAction4D T.Φ_loc) U
            ∂(linkHaar4D G (boxHalf4D M₀)) :=
          integral_mono (integrable_const _) (integrable_continuous_linkHaar4D G hWh_c)
            fun U ↦ hu₀ (Set.mem_univ U)
  have hZh_le : dressedPartition4D G T.s_plaq T.β_eff T.c_rect (boxHalf4D M₀)
      (localPatchAction4D T.Φ_loc) ≤ Real.exp B_h := by
    unfold dressedPartition4D
    calc (∫ U, dressedBoltzmann4D T.s_plaq T.β_eff T.c_rect (localPatchAction4D T.Φ_loc) U
          ∂(linkHaar4D G (boxHalf4D M₀)))
        ≤ ∫ _ : Link4D (boxHalf4D M₀) → G,
            Real.exp B_h ∂(linkHaar4D G (boxHalf4D M₀)) :=
          integral_mono (integrable_continuous_linkHaar4D G hWh_c) (integrable_const _) hBh_pt
      _ = Real.exp B_h := by simp
  have hZf_ge : Real.exp (-B_f) ≤ dressedPartition4D G T.s_plaq T.β_eff T.c_rect (boxFull4D M₀)
      (localPatchAction4D T.Φ_loc) := by
    unfold dressedPartition4D
    calc Real.exp (-B_f)
        = ∫ _ : Link4D (boxFull4D M₀) → G,
            Real.exp (-B_f) ∂(linkHaar4D G (boxFull4D M₀)) := by
          simp
      _ ≤ ∫ V, dressedBoltzmann4D T.s_plaq T.β_eff T.c_rect (localPatchAction4D T.Φ_loc) V
            ∂(linkHaar4D G (boxFull4D M₀)) :=
          integral_mono (integrable_const _) (integrable_continuous_linkHaar4D G hWf_c) hBf_pt
  have hlog_h : Real.log (dressedPartition4D G T.s_plaq T.β_eff T.c_rect (boxHalf4D M₀)
      (localPatchAction4D T.Φ_loc)) ≤ B_h := by
    rw [← Real.log_exp B_h]; exact Real.log_le_log hZh_pos hZh_le
  have hlog_f : -B_f ≤ Real.log (dressedPartition4D G T.s_plaq T.β_eff T.c_rect (boxFull4D M₀)
      (localPatchAction4D T.Φ_loc)) := by
    rw [← Real.log_exp (-B_f)]; exact Real.log_le_log (Real.exp_pos _) hZf_ge
  have hdressed_le : dressedSwapDefect4D G T.s_plaq T.β_eff T.c_rect M₀
      (localPatchAction4D T.Φ_loc) (localPatchAction4D T.Φ_loc) ≤ 2 * B_h + B_f := by
    unfold dressedSwapDefect4D; linarith
  linarith [(abs_le.mp hcl).2]

private lemma bareWilson_mem_coupledL1_aux
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {s : G → ℝ} (hs : Continuous s)
    (r₀ : ℕ) {β_target β : ℝ} (M₀ : ℕ) [NeZero M₀]
    (hβ_lo : betaUVFloor G L ≤ β) (hβ_hi : β ≤ β_target) :
    ∃ T : CoupledL1SchurTheory G r₀ M₀,
      T.sideTheory = GradedBridgeReduction4D.wilsonTheory G hs β ∧
      T.s_plaq = s ∧
      InCoupledL1SchurTube G L r₀ β_target T := by
  obtain ⟨_, hfl_pos, hCkp_pos⟩ := betaUVFloor_ge_four_and_pos G L
  have hβ_pos : 0 < β := lt_of_lt_of_le hfl_pos hβ_lo
  have hC_rect_nn : 0 ≤ cRectGenUV G L := (oneLoopBetaShift2_pos G L).1.le
  let T₀ : CoupledL1SchurTheory G r₀ M₀ :=
    { sideTheory := GradedBridgeReduction4D.wilsonTheory G hs β
      β_eff := β
      c_rect := 0
      Φ_loc := 0
      hΦ_cont := continuous_const
      hΦ_gi := isPatchGaugeInvariant_zero
      s_plaq := s
      hs_cont := hs
      β_bare := β
      hβ_bare := hβ_pos.le
      sharpnesses := []
      hsharp_pos := by intro _ h; cases h
      hpush := rfl
      hside_pos := fun _ _ ↦ ⟨fun _ ↦ Real.exp_pos _, fun _ ↦ Real.exp_pos _⟩
      z_half := 1
      hz_half_pos := zero_lt_one
      R_wrap_h := 0
      R_wrap_f := 0
      E_lf_h := 0
      E_lf_f := 0
      hR_h_cont := continuous_const
      hR_f_cont := continuous_const
      hE_h_cont := continuous_const
      hE_f_cont := continuous_const
      hdensity_half := fun U ↦ by
        change wilsonBoltzmann4D s β U = _
        unfold dressedBoltzmann4D symanzikPolymerTilt localPatchAction4D
        simp
      hdensity_full := fun V ↦ by
        change wilsonBoltzmann4D s β V = _
        unfold dressedBoltzmann4D symanzikPolymerTilt localPatchAction4D
        simp }
  have hZh_nn : 0 ≤ dressedPartition4D G T₀.s_plaq T₀.β_eff T₀.c_rect (boxHalf4D M₀)
      (fun U' ↦ localPatchAction4D T₀.Φ_loc U' + T₀.R_wrap_h U') :=
    integral_nonneg fun _ ↦ (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
  have hZf_nn : 0 ≤ dressedPartition4D G T₀.s_plaq T₀.β_eff T₀.c_rect (boxFull4D M₀)
      (fun V' ↦ localPatchAction4D T₀.Φ_loc V' + T₀.R_wrap_f V') :=
    integral_nonneg fun _ ↦ (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
  refine ⟨T₀, rfl, rfl,
    { hβ_lo := hβ_lo
      hβ_hi := hβ_hi
      hrect_bd := by dsimp [T₀]; rw [abs_zero]; positivity
      hΦ_bd := fun _ ↦ by dsimp [T₀]; simp only [abs_zero]; positivity
      hΦ_osc := fun _ _ _ _ ↦ by
        dsimp [T₀]; simp only [sub_self, abs_zero]; positivity
      hRw_h_bd := fun _ ↦ by dsimp [T₀]; simp only [abs_zero]; norm_num
      hRw_f_bd := fun _ ↦ by dsimp [T₀]; simp only [abs_zero]; norm_num
      hElf_h_l1 := by
        dsimp [T₀]
        simp only [abs_zero, integral_zero]
        exact mul_nonneg (by norm_num) (mul_nonneg T₀.hz_half_pos.le hZh_nn)
      hElf_f_l1 := by
        dsimp [T₀]
        simp only [abs_zero, integral_zero]
        exact mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg T₀.hz_half_pos.le 2) hZf_nn) }⟩

/-- **CSXD2g (`bareWilson_mem_coupledL1FaithfulTargetBall`):**
    Bare Wilson gauge theory for `F : FaithfulGaugeCarrier G d` at any
    `betaUVFloor G L ≤ β ≤ β_target` belongs to
    `CoupledL1FaithfulTargetBall G L F r₀ β_target M₀`. -/
theorem bareWilson_mem_coupledL1FaithfulTargetBall
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (r₀ : ℕ) {β_target β : ℝ} (M₀ : ℕ) [NeZero M₀]
    (hβ_lo : betaUVFloor G L ≤ β) (hβ_hi : β ≤ β_target) :
    GradedBridgeReduction4D.wilsonTheory G F.continuous_wilsonPlaq β ∈
      CoupledL1FaithfulTargetBall G L F r₀ β_target M₀ :=
  bareWilson_mem_coupledL1_aux G L F.continuous_wilsonPlaq r₀ M₀ hβ_lo hβ_hi

/-- **CSXD2h (`bareWilson_mem_coupledL1SchurUVTargetBall`):**
    Bare Wilson gauge theory for `L.carrier` at any `betaUVFloor G L ≤ β ≤ β_target`
    belongs to `CoupledL1SchurUVTargetBall G L r₀ β_target M₀`. -/
theorem bareWilson_mem_coupledL1SchurUVTargetBall
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (r₀ : ℕ) {β_target β : ℝ} (M₀ : ℕ) [NeZero M₀]
    (hβ_lo : betaUVFloor G L ≤ β) (hβ_hi : β ≤ β_target) :
    GradedBridgeReduction4D.wilsonTheory G L.carrier.continuous_wilsonPlaq β ∈
      CoupledL1SchurUVTargetBall G L r₀ β_target M₀ :=
  bareWilson_mem_coupledL1_aux G L L.carrier.continuous_wilsonPlaq r₀ M₀ hβ_lo hβ_hi

/-- **CSXD2i (`exists_hot_wilsonTheory_notMem_coupledL1FaithfulTargetBall`):**
    `ColdClassHotWilsonGuard4D`-compatible hot-Wilson exclusion on
    `CoupledL1FaithfulTargetBall G L F r₀ β_target M₀` across every `r₀ : ℕ` and
    `F : FaithfulGaugeCarrier G d` (via `FTS5b`). -/
theorem exists_hot_wilsonTheory_notMem_coupledL1FaithfulTargetBall
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (r₀ : ℕ) {β_target : ℝ} (hβt : betaUVFloor G L ≤ β_target)
    (M₀ : ℕ) [NeZero M₀] :
    ∃ b : ℝ, ∀ β : ℝ, b < β → 0 ≤ β →
      GradedBridgeReduction4D.wilsonTheory G F.continuous_wilsonPlaq β ∉
        CoupledL1FaithfulTargetBall G L F r₀ β_target M₀ := by
  obtain ⟨M_ceil, hceil⟩ := (coupledL1Tube_defect_close_to_dressed G L r₀ hβt M₀).2
    (b_s := (d : ℝ)) (Nat.cast_nonneg d)
  refine faithful_exists_threshold_wilsonTheory_notMem_of_defect_le F (M := M₀) (C := M_ceil) ?_
  rintro S ⟨T, rfl, hsT, htube⟩
  exact hceil T (fun g ↦ by rw [hsT]; exact abs_charPlaq_le_dim G F.rep g) htube

/-- **CSXD2j (`exists_hot_wilsonTheory_notMem_coupledL1SchurUVTargetBall`):**
    `ColdClassHotWilsonGuard4D`-compatible hot-Wilson exclusion on
    `CoupledL1SchurUVTargetBall G L r₀ β_target M₀` across every `r₀ : ℕ`. -/
theorem exists_hot_wilsonTheory_notMem_coupledL1SchurUVTargetBall
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (r₀ : ℕ) {β_target : ℝ} (hβt : betaUVFloor G L ≤ β_target)
    (M₀ : ℕ) [NeZero M₀] :
    ∃ b : ℝ, ∀ β : ℝ, b < β → 0 ≤ β →
      GradedBridgeReduction4D.wilsonTheory G L.carrier.continuous_wilsonPlaq β ∉
        CoupledL1SchurUVTargetBall G L r₀ β_target M₀ := by
  obtain ⟨M_ceil, hceil⟩ := (coupledL1Tube_defect_close_to_dressed G L r₀ hβt M₀).2
    (b_s := (L.repDim : ℝ)) (Nat.cast_nonneg L.repDim)
  obtain ⟨c, hc, hexp⟩ := general_exp_swapDefect_ge L (Nat.pos_of_ne_zero (NeZero.ne M₀))
  refine ⟨max 1 ((Real.exp M_ceil / c) ^ 2), fun β hβ hβ0 ⟨T, hS, hsT, htube⟩ ↦ ?_⟩
  have h1 : 1 ≤ β := le_trans (le_max_left _ _) hβ.le
  have ht : (Real.exp M_ceil / c) ^ 2 < β := lt_of_le_of_lt (le_max_right _ _) hβ
  have hs : Real.exp M_ceil / c < Real.sqrt β := (Real.lt_sqrt (by positivity)).mpr ht
  have hlt : Real.exp M_ceil < c * Real.sqrt β := by rwa [div_lt_iff₀' hc] at hs
  have hhot : M_ceil < swapDefect4D G L.carrier.wilsonPlaq β M₀ :=
    Real.exp_lt_exp.mp (lt_of_lt_of_le hlt (hexp β h1))
  have hdef := hceil T (fun g ↦ by rw [hsT]; exact abs_charPlaq_le_dim G L.carrier.rep g) htube
  rw [hS, GradedBridgeReduction4D.theoryDefect_wilsonTheory G L.carrier.continuous_wilsonPlaq
    hβ0 M₀] at hdef
  exact absurd hdef (not_le.mpr hhot)

end CSXD2

end
end Slice1Scope

section Slice2Scope
open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.GradedBridgeReduction4D
open Aperanton.OneLinkDobrushinColdWindow4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.SymanzikPolymerLatticeReblock4D
open Aperanton.DressedBlockedTheory4D
open Aperanton.BlockedWeightSchurExtraction4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.FaithfulTwoLoopScheduleAndStaggeredSchur4D
open Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.CubicColdBoxCriterion4D
open Aperanton.CubicColdBoxEquivalence4D
open Aperanton.UnboundedCold
open Aperanton.Measure

noncomputable section

/-! ## Section 3 (`CSXD3`): Range-`r₀` Dressed Heat-Bath Coldness and Form-B Weld -/

section CSXD3

private instance instNeZeroBoxHalfCSXD3 (L : ℕ) [NeZero L] :
    ∀ μ : Fin 4, NeZero (boxHalf4D L μ) := fun μ ↦
  Fin.cases inferInstance
    (fun i ↦ by fin_cases i <;> exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩) μ

private instance instNeZeroBoxFullCSXD3 (L : ℕ) [NeZero L] :
    ∀ μ : Fin 4, NeZero (boxFull4D L μ) := fun μ ↦ by
  fin_cases μ <;> exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

private def patchLinksAt {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (r₀ : ℕ)
    (x : Site4D N) : Finset (Link4D N) :=
  Finset.univ.image fun p : PatchLinkIdx r₀ ↦ ((offsetSite4D x p.1, p.2) : Link4D N)

private lemma card_patchLinksAt_le {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (r₀ : ℕ)
    (x : Site4D N) :
    (patchLinksAt r₀ x).card ≤ 4 * (r₀ + 1) ^ 4 := by
  calc (patchLinksAt r₀ x).card
      ≤ (Finset.univ : Finset (PatchLinkIdx r₀)).card := Finset.card_image_le
    _ = 4 * (r₀ + 1) ^ 4 := by
        rw [Finset.card_univ, Fintype.card_prod, Fintype.card_pi, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
        ring

private lemma baseLink_mem_patchLinksAt {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {r₀ : ℕ}
    (x : Site4D N) (μ : Fin 4) :
    ((x, μ) : Link4D N) ∈ patchLinksAt r₀ x := by
  refine Finset.mem_image.mpr
    ⟨(fun _ ↦ ⟨0, Nat.succ_pos r₀⟩, μ), Finset.mem_univ _, ?_⟩
  refine Prod.ext (funext fun ρ ↦ ?_) rfl
  simp [offsetSite4D]

private lemma shiftLink_mem_patchLinksAt {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {r₀ : ℕ}
    (hr1 : 1 ≤ r₀) (x : Site4D N) (α μ : Fin 4) :
    ((shiftSite4D x α, μ) : Link4D N) ∈ patchLinksAt r₀ x := by
  let u : Fin 4 → Fin (r₀ + 1) :=
    Function.update (fun _ ↦ ⟨0, Nat.succ_pos r₀⟩) α ⟨1, by omega⟩
  refine Finset.mem_image.mpr ⟨(u, μ), Finset.mem_univ _, ?_⟩
  refine Prod.ext (funext fun ρ ↦ ?_) rfl
  by_cases hρ : ρ = α
  · subst hρ; simp [u, offsetSite4D, shiftSite4D]
  · simp [u, hρ, offsetSite4D, shiftSite4D]

private lemma shiftTwiceLink_mem_patchLinksAt {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {r₀ : ℕ} (hr2 : 2 ≤ r₀) (x : Site4D N) (α μ : Fin 4) :
    ((shiftSite4D (shiftSite4D x α) α, μ) : Link4D N) ∈ patchLinksAt r₀ x := by
  let u : Fin 4 → Fin (r₀ + 1) :=
    Function.update (fun _ ↦ ⟨0, Nat.succ_pos r₀⟩) α ⟨2, by omega⟩
  refine Finset.mem_image.mpr ⟨(u, μ), Finset.mem_univ _, ?_⟩
  refine Prod.ext (funext fun ρ ↦ ?_) rfl
  by_cases hρ : ρ = α
  · subst hρ
    simp only [u, Function.update_self, offsetSite4D, shiftSite4D]
    push_cast; ring
  · simp [u, hρ, offsetSite4D, shiftSite4D]

private lemma shiftTwoDistinctLink_mem_patchLinksAt {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {r₀ : ℕ} (hr1 : 1 ≤ r₀) (x : Site4D N) {α β : Fin 4} (hne : α ≠ β) (μ : Fin 4) :
    ((shiftSite4D (shiftSite4D x α) β, μ) : Link4D N) ∈ patchLinksAt r₀ x := by
  let u₀ : Fin 4 → Fin (r₀ + 1) :=
    Function.update (fun _ ↦ ⟨0, Nat.succ_pos r₀⟩) α ⟨1, by omega⟩
  let u : Fin 4 → Fin (r₀ + 1) := Function.update u₀ β ⟨1, by omega⟩
  refine Finset.mem_image.mpr ⟨(u, μ), Finset.mem_univ _, ?_⟩
  refine Prod.ext (funext fun ρ ↦ ?_) rfl
  by_cases hρβ : ρ = β
  · subst hρβ
    simp [u, u₀, hne.symm, offsetSite4D, shiftSite4D]
  · by_cases hρα : ρ = α
    · subst hρα
      simp [u, u₀, hρβ, offsetSite4D, shiftSite4D]
    · simp [u, u₀, hρβ, hρα, offsetSite4D, shiftSite4D]

private lemma dressedSiteTerm_update_of_not_mem {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {r₀ : ℕ} (hr₀ : 2 ≤ r₀) {G : Type*} [Group G]
    (s : G → ℝ) (β c_rect : ℝ) (Φ : (PatchLinkIdx r₀ → G) → ℝ)
    (x : Site4D N) {e : Link4D N} (he : e ∉ patchLinksAt r₀ x)
    (U : Link4D N → G) (g : G) :
    dressedSiteTerm s β c_rect Φ x (Function.update U e g) =
      dressedSiteTerm s β c_rect Φ x U := by
  have hr1 : 1 ≤ r₀ := by omega
  have hne_of_mem : ∀ {e' : Link4D N}, e' ∈ patchLinksAt r₀ x → e' ≠ e :=
    fun hmem heq ↦ he (heq ▸ hmem)
  have hpatch : patchAt4D r₀ (Function.update U e g) x = patchAt4D r₀ U x := by
    apply patchAt4D_update_of_forall_ne
    intro p
    exact hne_of_mem (Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩)
  unfold dressedSiteTerm
  rw [hpatch]
  congr 1
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun pq _ ↦ congrArg s ?_
    unfold plaquetteHolonomy4D
    dsimp only
    rw [Function.update_of_ne (hne_of_mem (baseLink_mem_patchLinksAt x pq.1.1)),
      Function.update_of_ne (hne_of_mem (shiftLink_mem_patchLinksAt hr1 x pq.1.1 pq.1.2)),
      Function.update_of_ne (hne_of_mem (shiftLink_mem_patchLinksAt hr1 x pq.1.2 pq.1.1)),
      Function.update_of_ne (hne_of_mem (baseLink_mem_patchLinksAt x pq.1.2))]
  · congr 1
    refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν hν ↦ congrArg s ?_
    have hne_μν : μ ≠ ν := (Finset.mem_erase.mp hν).1.symm
    unfold rect1x2Holonomy4D
    dsimp only
    rw [Function.update_of_ne (hne_of_mem (baseLink_mem_patchLinksAt x μ)),
      Function.update_of_ne (hne_of_mem (shiftLink_mem_patchLinksAt hr1 x μ μ)),
      Function.update_of_ne (hne_of_mem (shiftTwiceLink_mem_patchLinksAt hr₀ x μ ν)),
      Function.update_of_ne
        (hne_of_mem (shiftTwoDistinctLink_mem_patchLinksAt hr1 x hne_μν.symm μ)),
      Function.update_of_ne (hne_of_mem (shiftLink_mem_patchLinksAt hr1 x ν μ)),
      Function.update_of_ne (hne_of_mem (baseLink_mem_patchLinksAt x ν))]

/-- **CSXD3a (`dressedAdjC`):**
    Coupling-independent range-`r₀` patch-sharing adjacency on `Link4D N` (`0` on the diagonal,
    `1` when some `x : Site4D N` has both `e` and `e'` in `patchLinksAt r₀ x`, `0` otherwise). -/
def dressedAdjC (r₀ : ℕ) {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (e e' : Link4D N) : ℝ :=
  if e = e' then 0
  else if (Finset.univ.filter fun z : Site4D N ↦
      e ∈ patchLinksAt r₀ z ∧ e' ∈ patchLinksAt r₀ z).Nonempty then 1 else 0

lemma dressedAdjC_nonneg (r₀ : ℕ) {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (e e' : Link4D N) :
    0 ≤ dressedAdjC r₀ e e' := by
  unfold dressedAdjC
  split_ifs <;> norm_num

lemma rowsum_dressedAdjC_le (r₀ : ℕ) {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (e : Link4D N) :
    ∑ e' : Link4D N, dressedAdjC r₀ e e' ≤ 4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8 := by
  have hpt : ∀ e' : Link4D N, dressedAdjC r₀ e e' ≤
      ∑ z : Site4D N,
        if e ∈ patchLinksAt r₀ z ∧ e' ∈ patchLinksAt r₀ z then (1 : ℝ) else 0 := by
    intro e'
    unfold dressedAdjC
    split_ifs with heq hne
    · exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
    · obtain ⟨z₀, hz₀⟩ := hne
      have hz₀_cond : e ∈ patchLinksAt r₀ z₀ ∧ e' ∈ patchLinksAt r₀ z₀ :=
        (Finset.mem_filter.mp hz₀).2
      calc (1 : ℝ) =
            if e ∈ patchLinksAt r₀ z₀ ∧ e' ∈ patchLinksAt r₀ z₀ then 1 else 0 := by
            simp [hz₀_cond]
        _ ≤ ∑ z : Site4D N,
              if e ∈ patchLinksAt r₀ z ∧ e' ∈ patchLinksAt r₀ z then (1 : ℝ) else 0 :=
            Finset.single_le_sum
              (f := fun z : Site4D N ↦
                if e ∈ patchLinksAt r₀ z ∧ e' ∈ patchLinksAt r₀ z then (1 : ℝ) else 0)
              (fun _ _ ↦ by split_ifs <;> norm_num) (Finset.mem_univ z₀)
    · exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
  have hsum1 : ∑ e' : Link4D N, dressedAdjC r₀ e e' ≤
      ∑ z : Site4D N, ∑ e' : Link4D N,
        if e ∈ patchLinksAt r₀ z ∧ e' ∈ patchLinksAt r₀ z then (1 : ℝ) else 0 := by
    rw [← Finset.sum_comm]
    exact Finset.sum_le_sum fun e' _ ↦ hpt e'
  have hinner : ∀ z : Site4D N,
      (∑ e' : Link4D N,
        if e ∈ patchLinksAt r₀ z ∧ e' ∈ patchLinksAt r₀ z then (1 : ℝ) else 0) ≤
      if e ∈ patchLinksAt r₀ z then 4 * ((r₀ + 1 : ℕ) : ℝ) ^ 4 else 0 := by
    intro z
    by_cases hz : e ∈ patchLinksAt r₀ z
    · simp only [hz, true_and, ↓reduceIte]
      have hc : (∑ e' : Link4D N, if e' ∈ patchLinksAt r₀ z then (1 : ℝ) else 0) =
          ((patchLinksAt r₀ z).card : ℝ) := by
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hc]
      exact_mod_cast card_patchLinksAt_le r₀ z
    · simp [hz]
  let Z_e : Finset (Site4D N) := Finset.univ.filter fun z ↦ e ∈ patchLinksAt r₀ z
  have hZe_card : Z_e.card ≤ (r₀ + 1) ^ 4 := by
    let back : (Fin 4 → Fin (r₀ + 1)) → Site4D N :=
      fun u ρ ↦ e.1 ρ - ((u ρ).val : ZMod (N ρ))
    have hsub : Z_e ⊆ Finset.univ.image back := by
      intro z hz
      have hmem := (Finset.mem_filter.mp hz).2
      obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hmem
      have hx_eq := (Prod.ext_iff.mp hp).1
      refine Finset.mem_image.mpr ⟨p.1, Finset.mem_univ _, funext fun ρ ↦ ?_⟩
      have hρ := congrFun hx_eq ρ
      simp only [offsetSite4D, back] at hρ ⊢
      rw [← hρ, add_sub_cancel_right]
    calc Z_e.card ≤ (Finset.univ.image back).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin 4 → Fin (r₀ + 1))).card := Finset.card_image_le
      _ = (r₀ + 1) ^ 4 := by
          rw [Finset.card_univ, Fintype.card_pi, Finset.prod_const,
            Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
  calc ∑ e' : Link4D N, dressedAdjC r₀ e e'
      ≤ ∑ z : Site4D N,
          if e ∈ patchLinksAt r₀ z then 4 * ((r₀ + 1 : ℕ) : ℝ) ^ 4 else 0 :=
        hsum1.trans (Finset.sum_le_sum fun z _ ↦ hinner z)
    _ = (Z_e.card : ℝ) * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 4) := by
        dsimp only [Z_e]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (((r₀ + 1) ^ 4 : ℕ) : ℝ) * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 4) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hZe_card) (by positivity)
    _ = 4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8 := by push_cast; ring

private lemma dressedCutMid_weight {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {r₀ : ℕ}
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : ℕ) {s : G → ℝ} (hs : Continuous s) {b : ℝ} (hb : ∀ g, |s g| ≤ b)
    (β c_rect : ℝ) {Φ : (PatchLinkIdx r₀ → G) → ℝ} (hΦ : Continuous Φ)
    {B_Φ : ℝ} (hΦb : ∀ p, |Φ p| ≤ B_Φ) (τ u : ℝ) :
    ∃ m M, Measure.Weight (dressedCutMidBoltzmann4D (N := N) L s β c_rect Φ τ u) m M := by
  have hb0 : 0 ≤ b := (abs_nonneg _).trans (hb 1)
  have hBΦ0 : 0 ≤ B_Φ := (abs_nonneg _).trans
    (hΦb (fun _ ↦ (1 : G)))
  let K_st : ℝ := 6 * b * |β| + 12 * b * |c_rect| + B_Φ
  let M_exp : ℝ := (Fintype.card (Site4D N) : ℝ) * ((|τ| + |u| + 1) * K_st)
  have hcont_sum : Continuous (fun U : Link4D N → G ↦ ∑ x : Site4D N,
      (if isDressedCutSite4D L r₀ x then τ
       else if isDressedMidSite4D L r₀ x then u
       else 1) * dressedSiteTerm s β c_rect Φ x U) :=
    continuous_finsetSum _ fun x _ ↦
      continuous_const.mul (continuous_dressedSiteTerm hs β c_rect hΦ x)
  have hW_meas : Measurable (dressedCutMidBoltzmann4D (N := N) L s β c_rect Φ τ u) :=
    (Real.continuous_exp.comp hcont_sum).measurable
  have hst_bd : ∀ (x : Site4D N) (U : Link4D N → G),
      |dressedSiteTerm s β c_rect Φ x U| ≤ K_st := by
    intro x U
    unfold dressedSiteTerm
    have hp : |β * ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
        s (plaquetteHolonomy4D U (x, pq))| ≤ 6 * b * |β| := by
      rw [abs_mul]
      have hcard6 : Fintype.card { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } = 6 := by decide
      have hsum : |∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
          s (plaquetteHolonomy4D U (x, pq))| ≤ 6 * b := by
        calc |∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
              s (plaquetteHolonomy4D U (x, pq))|
            ≤ ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
                |s (plaquetteHolonomy4D U (x, pq))| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, b :=
              Finset.sum_le_sum fun _ _ ↦ hb _
          _ = 6 * b := by rw [Finset.sum_const, Finset.card_univ, hcard6, nsmul_eq_mul]; ring
      nlinarith [abs_nonneg β]
    have hr : |c_rect * ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ,
        s (rect1x2Holonomy4D U x μ ν)| ≤ 12 * b * |c_rect| := by
      rw [abs_mul]
      have hμ_le : ∀ μ : Fin 4,
          |∑ ν ∈ Finset.univ.erase μ,
            s (rect1x2Holonomy4D U x μ ν)| ≤ 3 * b := fun μ ↦ by
        have hc3 : (Finset.univ.erase μ).card = 3 := by fin_cases μ <;> decide
        calc |∑ ν ∈ Finset.univ.erase μ, s (rect1x2Holonomy4D U x μ ν)|
            ≤ ∑ ν ∈ Finset.univ.erase μ, |s (rect1x2Holonomy4D U x μ ν)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _ν ∈ Finset.univ.erase μ, b := Finset.sum_le_sum fun _ _ ↦ hb _
          _ = 3 * b := by rw [Finset.sum_const, hc3, nsmul_eq_mul]; ring
      have hsum : |∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ,
          s (rect1x2Holonomy4D U x μ ν)| ≤ 12 * b := by
        calc |∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ, s (rect1x2Holonomy4D U x μ ν)|
            ≤ ∑ μ : Fin 4,
                |∑ ν ∈ Finset.univ.erase μ, s (rect1x2Holonomy4D U x μ ν)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _μ : Fin 4, (3 * b) := Finset.sum_le_sum fun μ _ ↦ hμ_le μ
          _ = 12 * b := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      nlinarith [abs_nonneg c_rect]
    have hφ := hΦb (patchAt4D r₀ U x)
    calc |β * _ + c_rect * _ + Φ (patchAt4D r₀ U x)|
        ≤ |β * _ + c_rect * _| + |Φ (patchAt4D r₀ U x)| := abs_add_le _ _
      _ ≤ |β * _| + |c_rect * _| + |Φ (patchAt4D r₀ U x)| :=
          add_le_add (abs_add_le _ _) le_rfl
      _ ≤ 6 * b * |β| + 12 * b * |c_rect| + B_Φ := by linarith only [hp, hr, hφ]
  have hsum_bd : ∀ U : Link4D N → G,
      |∑ x : Site4D N,
        (if isDressedCutSite4D L r₀ x then τ
         else if isDressedMidSite4D L r₀ x then u
         else 1) * dressedSiteTerm s β c_rect Φ x U| ≤ M_exp := by
    intro U
    calc |∑ x : Site4D N, _ * dressedSiteTerm s β c_rect Φ x U|
        ≤ ∑ x : Site4D N, |_ * dressedSiteTerm s β c_rect Φ x U| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x : Site4D N, ((|τ| + |u| + 1) * K_st) := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          rw [abs_mul]
          have hcoeff : |if isDressedCutSite4D L r₀ x then τ
              else if isDressedMidSite4D L r₀ x then u else 1| ≤ |τ| + |u| + 1 := by
            split_ifs
            · linarith [abs_nonneg u]
            · linarith [abs_nonneg τ]
            · rw [abs_one]; linarith [abs_nonneg τ, abs_nonneg u]
          exact mul_le_mul hcoeff (hst_bd x U) (abs_nonneg _) (by positivity)
      _ = M_exp := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  refine ⟨Real.exp (-M_exp), Real.exp M_exp, hW_meas, Real.exp_pos _,
    fun U ↦ Real.exp_le_exp.mpr (abs_le.mp (hsum_bd U)).1,
    fun U ↦ Real.exp_le_exp.mpr (abs_le.mp (hsum_bd U)).2⟩

private lemma dressedAdjC_interdep_dressedCutMid {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {r₀ : ℕ} (hr₀ : 2 ≤ r₀)
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : ℕ) {s : G → ℝ} (hs : Continuous s) {b : ℝ} (hb : ∀ g, |s g| ≤ b)
    (β c_rect : ℝ) {Φ : (PatchLinkIdx r₀ → G) → ℝ} (hΦ : Continuous Φ)
    {B_Φ : ℝ} (hΦb : ∀ p, |Φ p| ≤ B_Φ) (τ u : ℝ) :
    Measure.Interdep (probHaar G)
      (dressedCutMidBoltzmann4D (N := N) L s β c_rect Φ τ u)
      (dressedAdjC r₀) := by
  obtain ⟨mW, MW, hW⟩ := dressedCutMid_weight (N := N) L hs hb β c_rect hΦ hΦb τ u
  intro e e' hne_ee' ω y
  unfold dressedAdjC
  simp only [hne_ee', ↓reduceIte]
  split_ifs with hne
  · exact Measure.tv_le_one (probHaar G) _ _
      (Measure.cond_nonneg hW e ω) (Measure.cond_nonneg hW e _)
      (Measure.cond_integrable hW e ω) (Measure.cond_integrable hW e _)
      (Measure.cond_integral hW e ω) (Measure.cond_integral hW e _)
  · -- Disjoint patches: split `Site4D N` by `e ∈ patchLinksAt r₀ z`
    let term : Site4D N → (Link4D N → G) → ℝ := fun z U ↦
      (if isDressedCutSite4D L r₀ z then τ
       else if isDressedMidSite4D L r₀ z then u
       else 1) * dressedSiteTerm s β c_rect Φ z U
    let S_e : Finset (Site4D N) := Finset.univ.filter fun z ↦ e ∈ patchLinksAt r₀ z
    let S_r : Finset (Site4D N) := Finset.univ.filter fun z ↦ e ∉ patchLinksAt r₀ z
    have hsplit : ∀ U : Link4D N → G,
        dressedCutMidBoltzmann4D (N := N) L s β c_rect Φ τ u U =
          Real.exp (∑ z ∈ S_r, term z U) * Real.exp (∑ z ∈ S_e, term z U) := by
      intro U
      unfold dressedCutMidBoltzmann4D
      rw [← Real.exp_add]
      congr 1
      have hpart := (Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
        (p := fun z : Site4D N ↦ e ∈ patchLinksAt r₀ z) (f := fun z ↦ term z U)).symm
      dsimp only [S_e, S_r, term] at hpart ⊢
      linarith only [hpart]
    have hSr_inv : ∀ (ω₀ : Link4D N → G) (x : G),
        Real.exp (∑ z ∈ S_r, term z (Function.update ω₀ e x)) =
          Real.exp (∑ z ∈ S_r, term z ω₀) := by
      intro ω₀ x
      congr 1
      refine Finset.sum_congr rfl fun z hz ↦ ?_
      dsimp only [term]
      rw [dressedSiteTerm_update_of_not_mem hr₀ s β c_rect Φ z
        (Finset.mem_filter.mp hz).2 ω₀ x]
    have hSe_eq : ∀ x : G,
        Real.exp (∑ z ∈ S_e, term z (Function.update (Function.update ω e' y) e x)) =
          Real.exp (∑ z ∈ S_e, term z (Function.update ω e x)) := by
      intro x
      congr 1
      refine Finset.sum_congr rfl fun z hz ↦ ?_
      have hz_e : e ∈ patchLinksAt r₀ z := (Finset.mem_filter.mp hz).2
      have hz_not_e' : e' ∉ patchLinksAt r₀ z := fun hmem' ↦
        hne ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz_e, hmem'⟩⟩
      rw [Function.update_comm (Ne.symm hne_ee')]
      dsimp only [term]
      rw [dressedSiteTerm_update_of_not_mem hr₀ s β c_rect Φ z hz_not_e'
        (Function.update ω e x) y]
    set C₁ : ℝ := Real.exp (∑ z ∈ S_r, term z ω)
    set C₂ : ℝ := Real.exp (∑ z ∈ S_r, term z (Function.update ω e' y))
    have hC₁ : 0 < C₁ := Real.exp_pos _
    have hC₂ : 0 < C₂ := Real.exp_pos _
    have hcond_eq : Measure.cond (probHaar G)
        (dressedCutMidBoltzmann4D (N := N) L s β c_rect Φ τ u) e ω =
        Measure.cond (probHaar G)
          (dressedCutMidBoltzmann4D (N := N) L s β c_rect Φ τ u) e
          (Function.update ω e' y) := by
      funext x
      unfold Measure.cond Measure.zsite
      have hf₁ : ∀ g' : G, dressedCutMidBoltzmann4D (N := N) L s β c_rect Φ τ u
          (Function.update ω e g') =
          C₁ * Real.exp (∑ z ∈ S_e, term z (Function.update ω e g')) := fun g' ↦ by
        rw [hsplit, hSr_inv]
      have hf₂ : ∀ g' : G, dressedCutMidBoltzmann4D (N := N) L s β c_rect Φ τ u
          (Function.update (Function.update ω e' y) e g') =
          C₂ * Real.exp (∑ z ∈ S_e, term z (Function.update ω e g')) := fun g' ↦ by
        rw [hsplit, hSr_inv, hSe_eq]
      simp_rw [hf₁, hf₂]
      rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
        mul_div_mul_left _ _ hC₁.ne', mul_div_mul_left _ _ hC₂.ne']
    rw [hcond_eq, Measure.tv_self]

/-- **CSXD3b (`modCoarseCircleLev`):**
    Modulo-`L` coarse circle-distance level of step `r₀` on `Link4D N`. -/
def modCoarseCircleLev {N : Fin 4 → ℕ} (L r₀ : ℕ) (e : Link4D N) : ℕ :=
  torusTimeDist L (linkTime e % L) 0 / r₀

private lemma mod_add_offset_eq_zmod_val {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {L : ℕ} [NeZero L] (hdvd : L ∣ N 0) (z : Site4D N) {w : ℕ} (hw : w < L) :
    (z 0 + (w : ZMod (N 0))).val % L =
      (((z 0).val % L : ZMod L) + (w : ZMod L)).val := by
  obtain ⟨k, hk⟩ := hdvd
  have hk_pos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · exfalso; apply NeZero.ne (N 0); rw [hk, mul_zero]
    · exact hpos
  have hLk : L ≤ N 0 := by rw [hk]; exact Nat.le_mul_of_pos_right L hk_pos
  have hc := zmod_val_add_nat_cases (z 0) (u := w) (by omega : w < N 0)
  have hlhs : (z 0 + (w : ZMod (N 0))).val % L = ((z 0).val + w) % L := by
    rcases hc with hc | hc
    · rw [hc]
    · have hsub : (z 0 + (w : ZMod (N 0))).val = (z 0).val + w - N 0 := by omega
      rw [hsub]
      have heq_add : (z 0).val + w = ((z 0).val + w - N 0) + L * k := by
        rw [← hk]; omega
      conv_rhs => rw [heq_add, Nat.add_mul_mod_self_left]
  rw [hlhs, ZMod.val_add, ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega)),
    ZMod.val_natCast_of_lt hw, Nat.mod_add_mod]

private lemma rangeOne_dressedAdjC_modCoarseCircleLev {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {L r₀ : ℕ} [NeZero L] (hr₀ : 2 ≤ r₀) (hL : 8 * r₀ ≤ L) (hdvd : L ∣ N 0) :
    RangeOne (dressedAdjC r₀ (N := N)) (modCoarseCircleLev L r₀) := by
  intro e e' hlev
  unfold dressedAdjC
  split_ifs with heq hne
  · rfl
  · exfalso
    obtain ⟨z, hz⟩ := hne
    obtain ⟨hze, hze'⟩ := (Finset.mem_filter.mp hz).2
    obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hze
    obtain ⟨q, _, hq⟩ := Finset.mem_image.mp hze'
    have hu_le : (p.1 0).val ≤ r₀ := Nat.lt_succ_iff.mp (p.1 0).isLt
    have hv_le : (q.1 0).val ≤ r₀ := Nat.lt_succ_iff.mp (q.1 0).isLt
    have he0 : e.1 0 = z 0 + ((p.1 0).val : ZMod (N 0)) :=
      (congrFun (Prod.ext_iff.mp hp).1 0).symm
    have he'0 : e'.1 0 = z 0 + ((q.1 0).val : ZMod (N 0)) :=
      (congrFun (Prod.ext_iff.mp hq).1 0).symm
    have ht_e : linkTime e % L =
        (((z 0).val % L : ZMod L) + ((p.1 0).val : ZMod L)).val := by
      unfold linkTime; rw [he0, mod_add_offset_eq_zmod_val hdvd z (by omega)]
    have ht_e' : linkTime e' % L =
        (((z 0).val % L : ZMod L) + ((q.1 0).val : ZMod L)).val := by
      unfold linkTime; rw [he'0, mod_add_offset_eq_zmod_val hdvd z (by omega)]
    have hpair := torusTimeDist_of_common_base (n := L) (r₀ := r₀) (by omega)
      ((z 0).val % L : ZMod L) hu_le hv_le
    rw [← ht_e, ← ht_e'] at hpair
    have htri := torusTimeDist_triangle
      (Nat.mod_lt (linkTime e') (by omega))
      (Nat.mod_lt (linkTime e) (by omega))
      (by omega : 0 < L)
    have hsym : torusTimeDist L (linkTime e' % L) (linkTime e % L) =
        torusTimeDist L (linkTime e % L) (linkTime e' % L) := by
      unfold torusTimeDist; rw [Nat.dist_comm]
    rw [hsym] at htri
    set A := torusTimeDist L (linkTime e % L) 0
    set B := torusTimeDist L (linkTime e' % L) 0
    have hBA : B ≤ A + r₀ := by omega
    have hr₀_pos : 0 < r₀ := by omega
    have hd2 : B / r₀ ≤ A / r₀ + 1 :=
      (Nat.div_le_div_right hBA).trans_eq (Nat.add_div_right A hr₀_pos)
    unfold modCoarseCircleLev at hlev
    dsimp only [A, B] at hd2
    omega
  · rfl

private lemma lazyHeatBathStep_gaugeInvariant_csxd
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {W : (Link4D N → G) → ℝ} (hW_inv : IsGaugeInvariantObs W)
    {u : (Link4D N → G) → ℝ} (hu_inv : IsGaugeInvariantObs u) :
    IsGaugeInvariantObs (lazyHeatBathStep (probHaar G) W u) := by
  intro g U
  rw [lazyHeatBathStep_eq, lazyHeatBathStep_eq, hu_inv g U]
  congr 2
  unfold unifHeatBathStep
  congr 1
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  let a := g e.1
  let b := (g (shiftSite4D e.1 e.2))⁻¹
  have hupd_eq : ∀ h : G,
      Function.update (gaugeTransform4D g U) e (a * h * b) =
        gaugeTransform4D g (Function.update U e h) := by
    intro h; funext e'
    by_cases hee : e' = e
    · subst hee; rw [Function.update_self]; unfold gaugeTransform4D; rw [Function.update_self]
    · rw [Function.update_of_ne hee]; unfold gaugeTransform4D; rw [Function.update_of_ne hee]
  let mulEquiv : G ≃ᵐ G := (MeasurableEquiv.mulLeft a).trans (MeasurableEquiv.mulRight b)
  have hmp_mul : MeasurePreserving mulEquiv (probHaar G) (probHaar G) :=
    (MeasureTheory.measurePreserving_mul_right (probHaar G) b).comp
      (MeasureTheory.measurePreserving_mul_left (probHaar G) a)
  have hmul_apply : ∀ h : G, mulEquiv h = a * h * b := fun _ ↦ rfl
  have hz_eq : Measure.zsite (probHaar G) W e (gaugeTransform4D g U) =
      Measure.zsite (probHaar G) W e U := by
    unfold Measure.zsite
    rw [← hmp_mul.integral_comp' (fun x ↦ W (Function.update (gaugeTransform4D g U) e x))]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun h ↦ ?_)
    dsimp only
    rw [hmul_apply h, hupd_eq h, hW_inv g (Function.update U e h)]
  unfold Measure.condExp Measure.cond
  rw [← hmp_mul.integral_comp' (fun x ↦
    W (Function.update (gaugeTransform4D g U) e x) /
      Measure.zsite (probHaar G) W e (gaugeTransform4D g U) *
    u (Function.update (gaugeTransform4D g U) e x))]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun h ↦ ?_)
  dsimp only
  rw [hmul_apply h, hz_eq, hupd_eq h,
    hW_inv g (Function.update U e h), hu_inv g (Function.update U e h)]

private lemma dressedCutMid_cov_arith_le
    {L r₀ : ℕ} (hr₀ : 2 ≤ r₀) {K_st γ Δ : ℝ}
    (hKst_nn : 0 ≤ K_st) (hγ0 : 0 ≤ γ)
    (hΔ_eq : Δ = 4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8)
    (hlen : 500 * (r₀ : ℝ) * Δ *
      Real.log (Real.exp 1 + (r₀ : ℝ) * K_st * (L : ℝ) ^ 3) ≤ (L : ℝ))
    (hgap_scale : 1000 * (r₀ : ℝ) * Δ *
      Real.log (Real.exp 1 + (r₀ : ℝ) * K_st * (L : ℝ) ^ 3) / (L : ℝ) ≤ γ) :
    8 * r₀ ≤ L ∧
    384 * (r₀ : ℝ) ^ 2 * (L : ℝ) ^ 6 *
      (2 * K_st * K_st *
        Real.exp (-min γ 2 * (((L / (2 * r₀) - 3 : ℕ) : ℝ) + 2) /
          (4 * Real.exp 1 * Δ)) +
       K_st * (8 * ((r₀ + 1 : ℕ) : ℝ) ^ 4 * K_st) * Δ⁻¹ *
         Real.exp (-(((L / (2 * r₀) - 3 : ℕ) : ℝ) + 2) / 2)) ≤ 1 / 160 := by
  have hp1 : (1 : ℝ) ≤ ((r₀ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos r₀
  have hp8 : (1 : ℝ) ≤ ((r₀ + 1 : ℕ) : ℝ) ^ 8 := one_le_pow₀ hp1
  have hΔ1 : (1 : ℝ) ≤ Δ := by rw [hΔ_eq]; linarith only [hp8]
  have hΔ_nn : 0 ≤ Δ := zero_le_one.trans hΔ1
  have hr_nn : (0 : ℝ) ≤ (r₀ : ℝ) := Nat.cast_nonneg r₀
  have hr_pos : (0 : ℝ) < (r₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  generalize hΛ_def : Real.exp 1 + (r₀ : ℝ) * K_st * (L : ℝ) ^ 3 = Λ at hlen hgap_scale
  generalize hR_def : L / (2 * r₀) - 3 = R
  have hΛ_ge_e : Real.exp 1 ≤ Λ := by
    rw [← hΛ_def]
    have hnn : 0 ≤ (r₀ : ℝ) * K_st * (L : ℝ) ^ 3 := by positivity
    linarith only [hnn]
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le (Real.exp_pos 1) hΛ_ge_e
  have hlogΛ_ge1 : 1 ≤ Real.log Λ :=
    (Real.log_exp 1).symm.le.trans (Real.log_le_log (Real.exp_pos 1) hΛ_ge_e)
  have hlog_nn : 0 ≤ Real.log Λ := zero_le_one.trans hlogΛ_ge1
  have hprod1 : (1 : ℝ) ≤ Δ * Real.log Λ :=
    one_le_mul_of_one_le_of_one_le hΔ1 hlogΛ_ge1
  have hL8 : 8 * r₀ ≤ L := by
    have h8_real : ((8 * r₀ : ℕ) : ℝ) ≤ (L : ℝ) := by
      push_cast
      have hmul := mul_le_mul_of_nonneg_left hprod1
        (show (0 : ℝ) ≤ 500 * (r₀ : ℝ) by positivity)
      linarith only [hmul, hlen, hr_nn]
    exact_mod_cast h8_real
  refine ⟨hL8, ?_⟩
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hR2_real : (L : ℝ) / (4 * (r₀ : ℝ)) ≤ (R : ℝ) + 2 := by
    let q : ℕ := L / (2 * r₀)
    have hq4 : 4 ≤ q := (Nat.le_div_iff_mul_le (by omega : 0 < 2 * r₀)).mpr (by omega)
    have hRq : q + 1 ≤ 2 * (R + 2) := by rw [← hR_def]; dsimp only [q]; omega
    have hL_lt : L ≤ 2 * r₀ * (q + 1) := by
      have hmod := Nat.div_add_mod L (2 * r₀)
      have hlt := Nat.mod_lt L (by omega : 0 < 2 * r₀)
      have hmul : 2 * r₀ * (q + 1) = 2 * r₀ * q + 2 * r₀ := by ring
      dsimp only [q] at hmul ⊢
      omega
    have hnat : L ≤ 4 * r₀ * (R + 2) := calc
      L ≤ 2 * r₀ * (q + 1) := hL_lt
      _ ≤ 2 * r₀ * (2 * (R + 2)) := Nat.mul_le_mul_left (2 * r₀) hRq
      _ = 4 * r₀ * (R + 2) := by ring
    have hcast : (L : ℝ) ≤ 4 * (r₀ : ℝ) * ((R : ℝ) + 2) := by exact_mod_cast hnat
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (r₀ : ℝ))).mpr
      (by linarith only [hcast])
  have hscale_sq : ((r₀ : ℝ) * K_st * (L : ℝ) ^ 3) ^ 2 ≤ Real.exp (2 * Real.log Λ) := by
    have hle : (r₀ : ℝ) * K_st * (L : ℝ) ^ 3 ≤ Real.exp (Real.log Λ) := by
      rw [Real.exp_log hΛ_pos, ← hΛ_def]
      have he0 := Real.exp_pos 1
      linarith only [he0]
    calc ((r₀ : ℝ) * K_st * (L : ℝ) ^ 3) ^ 2 ≤ (Real.exp (Real.log Λ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hle 2
      _ = Real.exp (2 * Real.log Λ) := by rw [← Real.exp_nat_mul]; push_cast; rfl
  have hexp18_gt : (245760 : ℝ) ≤ Real.exp (18 * Real.log Λ) := by
    have he2 : (2 : ℝ) ≤ Real.exp 1 := by
      have h := Real.add_one_le_exp (1 : ℝ); linarith only [h]
    have hp18 : (2 : ℝ) ^ 18 ≤ (Real.exp 1) ^ 18 :=
      pow_le_pow_left₀ (by norm_num) he2 18
    rw [← Real.exp_nat_mul] at hp18
    have hnum : (245760 : ℝ) ≤ (2 : ℝ) ^ 18 := by norm_num
    have hmono : Real.exp (((18 : ℕ) : ℝ) * 1) ≤ Real.exp (18 * Real.log Λ) :=
      Real.exp_le_exp.mpr (by push_cast; linarith only [hlogΛ_ge1])
    exact hnum.trans (hp18.trans hmono)
  have he_le3 : 4 * Real.exp 1 ≤ 12 := by
    have h := Real.exp_one_lt_d9; linarith only [h]
  have h3_le : 20 * Real.log Λ * (4 * Real.exp 1 * Δ) ≤ 240 * Δ * Real.log Λ := by
    have h20_nn : 0 ≤ 20 * Δ * Real.log Λ :=
      mul_nonneg (mul_nonneg (by norm_num) hΔ_nn) hlog_nn
    calc 20 * Real.log Λ * (4 * Real.exp 1 * Δ)
        = (4 * Real.exp 1) * (20 * Δ * Real.log Λ) := by ring
      _ ≤ 12 * (20 * Δ * Real.log Λ) := mul_le_mul_of_nonneg_right he_le3 h20_nn
      _ = 240 * Δ * Real.log Λ := by ring
  have hterm1 :
      768 * ((r₀ : ℝ) * K_st * (L : ℝ) ^ 3) ^ 2 *
        Real.exp (-min γ 2 * ((R : ℝ) + 2) / (4 * Real.exp 1 * Δ)) ≤ 1 / 320 := by
    have hexp_decay :
        20 * Real.log Λ ≤ min γ 2 * ((R : ℝ) + 2) / (4 * Real.exp 1 * Δ) := by
      have hden_pos : 0 < 4 * Real.exp 1 * Δ := by positivity
      rcases le_or_gt γ 2 with hγ2 | hγ2
      · rw [min_eq_left hγ2, le_div_iff₀ hden_pos]
        have h1 : 1000 * (r₀ : ℝ) * Δ * Real.log Λ ≤ γ * (L : ℝ) :=
          (div_le_iff₀ hL_pos).mp hgap_scale
        have h1_div : 250 * Δ * Real.log Λ ≤ γ * ((L : ℝ) / (4 * (r₀ : ℝ))) := by
          have h4r_pos : (0 : ℝ) < 4 * (r₀ : ℝ) := by positivity
          have hmul := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr h4r_pos.le)
          have hlhs : 1000 * (r₀ : ℝ) * Δ * Real.log Λ * (4 * (r₀ : ℝ))⁻¹ =
              250 * Δ * Real.log Λ := by
            calc 1000 * (r₀ : ℝ) * Δ * Real.log Λ * (4 * (r₀ : ℝ))⁻¹
                = 250 * Δ * Real.log Λ * ((4 * (r₀ : ℝ)) * (4 * (r₀ : ℝ))⁻¹) := by ring
              _ = 250 * Δ * Real.log Λ := by rw [mul_inv_cancel₀ h4r_pos.ne', mul_one]
          rw [hlhs] at hmul
          simpa only [div_eq_mul_inv, mul_assoc] using hmul
        have h2 : γ * ((L : ℝ) / (4 * (r₀ : ℝ))) ≤ γ * ((R : ℝ) + 2) :=
          mul_le_mul_of_nonneg_left hR2_real hγ0
        have h240 : 240 * Δ * Real.log Λ ≤ 250 * Δ * Real.log Λ := by
          linarith only [hprod1]
        exact h3_le.trans (h240.trans (h1_div.trans h2))
      · rw [min_eq_right hγ2.le, le_div_iff₀ hden_pos]
        have h1_div : 125 * Δ * Real.log Λ ≤ (L : ℝ) / (4 * (r₀ : ℝ)) :=
          (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (r₀ : ℝ))).mpr
            (by linarith only [hlen])
        linarith only [h3_le, hprod1, h1_div, hR2_real]
    calc 768 * ((r₀ : ℝ) * K_st * (L : ℝ) ^ 3) ^ 2 *
            Real.exp (-min γ 2 * ((R : ℝ) + 2) / (4 * Real.exp 1 * Δ))
        = (1 / 320 : ℝ) * (245760 * ((r₀ : ℝ) * K_st * (L : ℝ) ^ 3) ^ 2 *
            Real.exp (-min γ 2 * ((R : ℝ) + 2) / (4 * Real.exp 1 * Δ))) := by ring
      _ ≤ (1 / 320 : ℝ) * (Real.exp (18 * Real.log Λ) * Real.exp (2 * Real.log Λ) *
            Real.exp (-20 * Real.log Λ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          refine mul_le_mul
            (mul_le_mul hexp18_gt hscale_sq (sq_nonneg _) (Real.exp_nonneg _))
            (Real.exp_le_exp.mpr (by rw [neg_mul, neg_div, neg_mul]; exact neg_le_neg hexp_decay))
            (Real.exp_nonneg _) (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
      _ = 1 / 320 := by
          rw [← Real.exp_add, ← Real.exp_add]
          have h0 : 18 * Real.log Λ + 2 * Real.log Λ + (-20 * Real.log Λ) = 0 := by ring
          rw [h0, Real.exp_zero, mul_one]
  have hterm2 :
      384 * (r₀ : ℝ) ^ 2 * (L : ℝ) ^ 6 *
        (K_st * (8 * ((r₀ + 1 : ℕ) : ℝ) ^ 4 * K_st) * Δ⁻¹ *
          Real.exp (-((R : ℝ) + 2) / 2)) ≤ 1 / 320 := by
    have hcoeff_le : (8 * ((r₀ + 1 : ℕ) : ℝ) ^ 4) * Δ⁻¹ ≤ 2 := by
      rw [hΔ_eq]
      have hp_pos : (0 : ℝ) < 4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8 := by positivity
      rw [← div_eq_mul_inv, div_le_iff₀ hp_pos]
      have hp4 : (1 : ℝ) ≤ ((r₀ + 1 : ℕ) : ℝ) ^ 4 := one_le_pow₀ hp1
      have hp8_sq : ((r₀ + 1 : ℕ) : ℝ) ^ 8 = (((r₀ + 1 : ℕ) : ℝ) ^ 4) ^ 2 := by ring
      rw [hp8_sq]
      nlinarith only [hp4]
    have hstep_le :
        384 * (r₀ : ℝ) ^ 2 * (L : ℝ) ^ 6 *
          (K_st * (8 * ((r₀ + 1 : ℕ) : ℝ) ^ 4 * K_st) * Δ⁻¹ *
            Real.exp (-((R : ℝ) + 2) / 2)) ≤
        768 * ((r₀ : ℝ) * K_st * (L : ℝ) ^ 3) ^ 2 * Real.exp (-((R : ℝ) + 2) / 2) := by
      have hrew : 384 * (r₀ : ℝ) ^ 2 * (L : ℝ) ^ 6 *
          (K_st * (8 * ((r₀ + 1 : ℕ) : ℝ) ^ 4 * K_st) * Δ⁻¹ *
            Real.exp (-((R : ℝ) + 2) / 2)) =
          384 * ((r₀ : ℝ) * K_st * (L : ℝ) ^ 3) ^ 2 * Real.exp (-((R : ℝ) + 2) / 2) *
            ((8 * ((r₀ + 1 : ℕ) : ℝ) ^ 4) * Δ⁻¹) := by ring
      rw [hrew]
      have hnn : 0 ≤ 384 * ((r₀ : ℝ) * K_st * (L : ℝ) ^ 3) ^ 2 *
          Real.exp (-((R : ℝ) + 2) / 2) := by positivity
      have hm := mul_le_mul_of_nonneg_left hcoeff_le hnn
      linarith only [hm]
    have hexp_decay2 : 20 * Real.log Λ ≤ ((R : ℝ) + 2) / 2 := by
      have h1_div : 125 * Δ * Real.log Λ ≤ (L : ℝ) / (4 * (r₀ : ℝ)) :=
        (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (r₀ : ℝ))).mpr
          (by linarith only [hlen])
      have h40 : 40 * Real.log Λ ≤ 125 * Δ * Real.log Λ := by
        calc 40 * Real.log Λ = 40 * (1 * Real.log Λ) := by ring
          _ ≤ 40 * (Δ * Real.log Λ) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hΔ1 hlog_nn) (by norm_num)
          _ ≤ 125 * Δ * Real.log Λ := by linarith only [hprod1]
      linarith only [h40, h1_div, hR2_real]
    calc 384 * (r₀ : ℝ) ^ 2 * (L : ℝ) ^ 6 *
          (K_st * (8 * ((r₀ + 1 : ℕ) : ℝ) ^ 4 * K_st) * Δ⁻¹ *
            Real.exp (-((R : ℝ) + 2) / 2))
        ≤ 768 * ((r₀ : ℝ) * K_st * (L : ℝ) ^ 3) ^ 2 * Real.exp (-((R : ℝ) + 2) / 2) :=
          hstep_le
      _ = (1 / 320 : ℝ) * (245760 * ((r₀ : ℝ) * K_st * (L : ℝ) ^ 3) ^ 2 *
            Real.exp (-((R : ℝ) + 2) / 2)) := by ring
      _ ≤ (1 / 320 : ℝ) * (Real.exp (18 * Real.log Λ) * Real.exp (2 * Real.log Λ) *
            Real.exp (-20 * Real.log Λ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          refine mul_le_mul
            (mul_le_mul hexp18_gt hscale_sq (sq_nonneg _) (Real.exp_nonneg _))
            (Real.exp_le_exp.mpr (by rw [neg_div, neg_mul]; exact neg_le_neg hexp_decay2))
            (Real.exp_nonneg _) (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
      _ = 1 / 320 := by
          rw [← Real.exp_add, ← Real.exp_add]
          have h0 : 18 * Real.log Λ + 2 * Real.log Λ + (-20 * Real.log Λ) = 0 := by ring
          rw [h0, Real.exp_zero, mul_one]
  have hexpand : 384 * (r₀ : ℝ) ^ 2 * (L : ℝ) ^ 6 *
      (2 * K_st * K_st * Real.exp (-min γ 2 * ((R : ℝ) + 2) / (4 * Real.exp 1 * Δ)) +
       K_st * (8 * ((r₀ + 1 : ℕ) : ℝ) ^ 4 * K_st) * Δ⁻¹ *
         Real.exp (-((R : ℝ) + 2) / 2)) =
      768 * ((r₀ : ℝ) * K_st * (L : ℝ) ^ 3) ^ 2 *
        Real.exp (-min γ 2 * ((R : ℝ) + 2) / (4 * Real.exp 1 * Δ)) +
      384 * (r₀ : ℝ) ^ 2 * (L : ℝ) ^ 6 *
        (K_st * (8 * ((r₀ + 1 : ℕ) : ℝ) ^ 4 * K_st) * Δ⁻¹ *
          Real.exp (-((R : ℝ) + 2) / 2)) := by ring
  linarith only [hexpand, hterm1, hterm2]

/-- **CSXD3c (`dressedCutMid_lazyHeatBath_cold_of_gap`):**
    Range-`r₀` (`2 ≤ r₀`) lazy heat-bath Lieb–Robinson coldness directly on
    `dressedCutMidBoltzmann4D`: under the sublinear gauge-invariant heat-bath Poincaré bound
    `1000 * r₀ * Δ_r₀ * log Λ / L ≤ γ` (`500 * r₀ * Δ_r₀ * log Λ ≤ L`,
    `Δ_r₀ = 4 * (r₀ + 1)^8`, `Λ = e + r₀ * (6 b |β| + 12 b |c_rect| + B_Φ) * L^3`),
    `|dressedSwapDefect4D ...| ≤ 1 / 160` with zero bare-Wilson comparison hypothesis. -/
theorem dressedCutMid_lazyHeatBath_cold_of_gap
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {L r₀ : ℕ} [NeZero L] (hr₀ : 2 ≤ r₀)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h x : G, s (h * x * h⁻¹) = s x)
    {b : ℝ} (hb : ∀ g, |s g| ≤ b)
    (β c_rect : ℝ) {Φ : (PatchLinkIdx r₀ → G) → ℝ}
    (hΦ : Continuous Φ) (hΦ_gi : IsPatchGaugeInvariant Φ)
    {B_Φ γ : ℝ} (hΦb : ∀ p, |Φ p| ≤ B_Φ) (hγ0 : 0 ≤ γ)
    (hlen : 500 * (r₀ : ℝ) * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) *
      Real.log (Real.exp 1 +
        (r₀ : ℝ) * (6 * b * |β| + 12 * b * |c_rect| + B_Φ) * (L : ℝ) ^ 3) ≤ (L : ℝ))
    (hgap_scale : 1000 * (r₀ : ℝ) * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) *
      Real.log (Real.exp 1 +
        (r₀ : ℝ) * (6 * b * |β| + 12 * b * |c_rect| + B_Φ) * (L : ℝ) ^ 3) /
          (L : ℝ) ≤ γ)
    (hpoinc_half : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ∀ {f : (Link4D (boxHalf4D L) → G) → ℝ} {Kf : ℝ},
        Measure.Obs f Kf → IsGaugeInvariantObs f →
        γ * gibbsVar (probHaar G)
            (dressedCutMidBoltzmann4D (N := boxHalf4D L) L s β c_rect Φ τ u) f ≤
          heatBathDirichlet (probHaar G)
            (dressedCutMidBoltzmann4D (N := boxHalf4D L) L s β c_rect Φ τ u) f)
    (hpoinc_full : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ∀ {f : (Link4D (boxFull4D L) → G) → ℝ} {Kf : ℝ},
        Measure.Obs f Kf → IsGaugeInvariantObs f →
        γ * gibbsVar (probHaar G)
            (dressedCutMidBoltzmann4D (N := boxFull4D L) L s β c_rect Φ τ u) f ≤
          heatBathDirichlet (probHaar G)
            (dressedCutMidBoltzmann4D (N := boxFull4D L) L s β c_rect Φ τ u) f) :
    |dressedSwapDefect4D G s β c_rect L
      (localPatchAction4D (N := boxHalf4D L) Φ)
      (localPatchAction4D (N := boxFull4D L) Φ)| ≤ 1 / 160 := by
  have hb0 : 0 ≤ b := (abs_nonneg _).trans (hb 1)
  have hBΦ0 : 0 ≤ B_Φ := (abs_nonneg _).trans (hΦb (fun _ ↦ (1 : G)))
  set K_st : ℝ := 6 * b * |β| + 12 * b * |c_rect| + B_Φ
  have hKst_nn : 0 ≤ K_st := by dsimp [K_st]; positivity
  set Δ_r₀ : ℝ := 4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8
  have hp1 : (1 : ℝ) ≤ ((r₀ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos r₀
  have hp8 : (1 : ℝ) ≤ ((r₀ + 1 : ℕ) : ℝ) ^ 8 := one_le_pow₀ hp1
  have hΔ1 : (1 : ℝ) ≤ Δ_r₀ := by dsimp only [Δ_r₀]; linarith only [hp8]
  obtain ⟨hL8, harith⟩ := dressedCutMid_cov_arith_le hr₀ hKst_nn hγ0
    (rfl : Δ_r₀ = 4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) hlen hgap_scale
  have hL6 : 6 * r₀ ≤ L := by omega
  set R : ℕ := L / (2 * r₀) - 3
  set C_cov : ℝ :=
    2 * K_st * K_st * Real.exp (-min γ 2 * ((R : ℝ) + 2) / (4 * Real.exp 1 * Δ_r₀)) +
      K_st * (8 * ((r₀ + 1 : ℕ) : ℝ) ^ 4 * K_st) * Δ_r₀⁻¹ *
        Real.exp (-((R : ℝ) + 2) / 2)
  have hC_nn : 0 ≤ C_cov := by dsimp [C_cov]; positivity
  -- Site term `Obs` and `OscBound`
  have hsite_obs : ∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (x : Site4D N),
      Measure.Obs (dressedSiteTerm (N := N) s β c_rect Φ x) K_st := by
    intro N _ x
    refine ⟨(continuous_dressedSiteTerm hs β c_rect hΦ x).measurable, fun U ↦ ?_⟩
    unfold dressedSiteTerm
    have hp : |β * ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
        s (plaquetteHolonomy4D U (x, pq))| ≤ 6 * b * |β| := by
      rw [abs_mul]
      have hc6 : Fintype.card { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } = 6 := by decide
      have hsum : |∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
          s (plaquetteHolonomy4D U (x, pq))| ≤ 6 * b := by
        calc |∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
              s (plaquetteHolonomy4D U (x, pq))|
            ≤ ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
                |s (plaquetteHolonomy4D U (x, pq))| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, b :=
              Finset.sum_le_sum fun _ _ ↦ hb _
          _ = 6 * b := by rw [Finset.sum_const, Finset.card_univ, hc6, nsmul_eq_mul]; ring
      nlinarith [abs_nonneg β]
    have hr : |c_rect * ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ,
        s (rect1x2Holonomy4D U x μ ν)| ≤ 12 * b * |c_rect| := by
      rw [abs_mul]
      have hμ_le : ∀ μ : Fin 4,
          |∑ ν ∈ Finset.univ.erase μ,
            s (rect1x2Holonomy4D U x μ ν)| ≤ 3 * b := fun μ ↦ by
        have hc3 : (Finset.univ.erase μ).card = 3 := by fin_cases μ <;> decide
        calc |∑ ν ∈ Finset.univ.erase μ, s (rect1x2Holonomy4D U x μ ν)|
            ≤ ∑ ν ∈ Finset.univ.erase μ, |s (rect1x2Holonomy4D U x μ ν)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _ν ∈ Finset.univ.erase μ, b := Finset.sum_le_sum fun _ _ ↦ hb _
          _ = 3 * b := by rw [Finset.sum_const, hc3, nsmul_eq_mul]; ring
      have hsum : |∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ,
          s (rect1x2Holonomy4D U x μ ν)| ≤ 12 * b := by
        calc |∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ, s (rect1x2Holonomy4D U x μ ν)|
            ≤ ∑ μ : Fin 4,
                |∑ ν ∈ Finset.univ.erase μ, s (rect1x2Holonomy4D U x μ ν)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _μ : Fin 4, (3 * b) := Finset.sum_le_sum fun μ _ ↦ hμ_le μ
          _ = 12 * b := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      nlinarith [abs_nonneg c_rect]
    have hφ := hΦb (patchAt4D r₀ U x)
    calc |β * _ + c_rect * _ + Φ (patchAt4D r₀ U x)|
        ≤ |β * _ + c_rect * _| + |Φ (patchAt4D r₀ U x)| := abs_add_le _ _
      _ ≤ |β * _| + |c_rect * _| + |Φ (patchAt4D r₀ U x)| :=
          add_le_add (abs_add_le _ _) le_rfl
      _ ≤ K_st := by dsimp [K_st]; linarith only [hp, hr, hφ]
  -- Uniform covariance bound on any box `N` with `L ∣ N 0`
  have hcov_box : ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (hdvd : L ∣ N 0) (τ u : ℝ)
      (hpoinc : ∀ {f : (Link4D N → G) → ℝ} {Kf : ℝ},
        Measure.Obs f Kf → IsGaugeInvariantObs f →
        γ * gibbsVar (probHaar G)
            (dressedCutMidBoltzmann4D (N := N) L s β c_rect Φ τ u) f ≤
          heatBathDirichlet (probHaar G)
            (dressedCutMidBoltzmann4D (N := N) L s β c_rect Φ τ u) f)
      {x y : Site4D N}
      (hx : isDressedCutSite4D L r₀ x = true)
      (hy : isDressedMidSite4D L r₀ y = true),
      |gibbsCov (probHaar G)
        (dressedCutMidBoltzmann4D (N := N) L s β c_rect Φ τ u)
        (dressedSiteTerm s β c_rect Φ x)
        (dressedSiteTerm s β c_rect Φ y)| ≤ C_cov := by
    intro N _ hdvd τ u hpoinc x y hx hy
    obtain ⟨mW, MW, hW⟩ := dressedCutMid_weight (N := N) L hs hb β c_rect hΦ hΦb τ u
    have hW_gi : IsGaugeInvariantObs
        (dressedCutMidBoltzmann4D (N := N) L s β c_rect Φ τ u) := by
      intro g U
      unfold dressedCutMidBoltzmann4D
      congr 1
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [dressedSiteTerm_gaugeInvariant hs_conj β c_rect hΦ_gi z g U]
    let df : Link4D N → ℝ := fun e ↦ if e ∈ patchLinksAt r₀ x then 2 * K_st else 0
    have hdf_osc : Measure.OscBound (dressedSiteTerm (N := N) s β c_rect Φ x) df := by
      intro e U g₁ g₂
      dsimp only [df]
      split_ifs with he_mem
      · calc |dressedSiteTerm s β c_rect Φ x (Function.update U e g₁) -
              dressedSiteTerm s β c_rect Φ x (Function.update U e g₂)|
            ≤ |dressedSiteTerm s β c_rect Φ x (Function.update U e g₁)| +
                |dressedSiteTerm s β c_rect Φ x (Function.update U e g₂)| := abs_sub _ _
          _ ≤ K_st + K_st := add_le_add ((hsite_obs x).bd _) ((hsite_obs x).bd _)
          _ = 2 * K_st := by ring
      · rw [dressedSiteTerm_update_of_not_mem hr₀ s β c_rect Φ x he_mem U g₁,
          dressedSiteTerm_update_of_not_mem hr₀ s β c_rect Φ x he_mem U g₂,
          sub_self, abs_zero]
    have hdf_supp : ∀ e : Link4D N, 1 < modCoarseCircleLev L r₀ e → df e = 0 := by
      intro e hlev
      dsimp only [df]
      split_ifs with he_mem
      · exfalso
        obtain ⟨p, _, hp⟩ := Finset.mem_image.mp he_mem
        have hw_le : (p.1 0).val ≤ r₀ := Nat.lt_succ_iff.mp (p.1 0).isLt
        have he0 : e.1 0 = x 0 + ((p.1 0).val : ZMod (N 0)) :=
          (congrFun (Prod.ext_iff.mp hp).1 0).symm
        have hx_ge : L - r₀ ≤ (x 0).val % L := of_decide_eq_true hx
        have hx_lt : (x 0).val % L < L := Nat.mod_lt _ (by omega)
        have hmod : linkTime e % L = ((x 0).val % L + (p.1 0).val) % L := by
          unfold linkTime
          rw [he0, mod_add_offset_eq_zmod_val hdvd x (by omega), ZMod.val_add,
            ZMod.val_natCast_of_lt hx_lt, ZMod.val_natCast_of_lt (by omega : (p.1 0).val < L),
            Nat.mod_add_mod]
        have hdist_le : torusTimeDist L (linkTime e % L) 0 ≤ r₀ := by
          rw [hmod]
          unfold torusTimeDist Nat.dist
          by_cases hlt : (x 0).val % L + (p.1 0).val < L
          · rw [Nat.mod_eq_of_lt hlt]; omega
          · have hsub : ((x 0).val % L + (p.1 0).val) % L =
                (x 0).val % L + (p.1 0).val - L := by
              have h1 : (x 0).val % L + (p.1 0).val =
                  ((x 0).val % L + (p.1 0).val - L) + L := by omega
              conv_lhs => rw [h1]
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hsub]; omega
        have hdiv : modCoarseCircleLev L r₀ e ≤ 1 := by
          unfold modCoarseCircleLev
          calc torusTimeDist L (linkTime e % L) 0 / r₀
              ≤ r₀ / r₀ := Nat.div_le_div_right hdist_le
            _ = 1 := Nat.div_self (by omega)
        omega
      · rfl
    have hy_sep : ∀ e ∈ patchLinksAt r₀ y, 1 + R < modCoarseCircleLev L r₀ e := by
      intro e he_mem
      obtain ⟨p, _, hp⟩ := Finset.mem_image.mp he_mem
      have hw_le : (p.1 0).val ≤ r₀ := Nat.lt_succ_iff.mp (p.1 0).isLt
      have he0 : e.1 0 = y 0 + ((p.1 0).val : ZMod (N 0)) :=
        (congrFun (Prod.ext_iff.mp hp).1 0).symm
      obtain ⟨hy_ge, hy_lt⟩ := of_decide_eq_true hy
      have hy_ltL : (y 0).val % L < L := Nat.mod_lt _ (by omega)
      have hmod : linkTime e % L = (y 0).val % L + (p.1 0).val := by
        unfold linkTime
        rw [he0, mod_add_offset_eq_zmod_val hdvd y (by omega), ZMod.val_add,
          ZMod.val_natCast_of_lt hy_ltL, ZMod.val_natCast_of_lt (by omega : (p.1 0).val < L),
          Nat.mod_eq_of_lt (by omega)]
      have hdist_ge : L / 2 - r₀ ≤ torusTimeDist L (linkTime e % L) 0 := by
        rw [hmod]
        unfold torusTimeDist Nat.dist
        omega
      have hq_mul : (L / (2 * r₀)) * r₀ ≤ L / 2 := by
        rw [Nat.le_div_iff_mul_le zero_lt_two]
        have h1 : (L / (2 * r₀)) * r₀ * 2 = (L / (2 * r₀)) * (2 * r₀) := by ring
        rw [h1]
        exact Nat.div_mul_le_self L (2 * r₀)
      have hmul_le : (L / (2 * r₀) - 1) * r₀ ≤ torusTimeDist L (linkTime e % L) 0 := by
        rw [Nat.sub_mul, one_mul]
        exact (Nat.sub_le_sub_right hq_mul r₀).trans hdist_ge
      have hdiv_ge : L / (2 * r₀) - 1 ≤ modCoarseCircleLev L r₀ e := by
        unfold modCoarseCircleLev
        exact (Nat.le_div_iff_mul_le (by omega : 0 < r₀)).mpr hmul_le
      have hq4 : 4 ≤ L / (2 * r₀) := by
        rw [Nat.le_div_iff_mul_le (by omega)]; omega
      dsimp only [R]
      omega
    have hlr := gibbsCov_le_of_lazyHeatBath_gap_and_rangeOne (probHaar G) hW
      (dressedAdjC r₀) (dressedAdjC_nonneg r₀)
      (dressedAdjC_interdep_dressedCutMid hr₀ L hs hb β c_rect hΦ hΦb τ u)
      hΔ1 (rowsum_dressedAdjC_le r₀)
      (modCoarseCircleLev L r₀) (rangeOne_dressedAdjC_modCoarseCircleLev hr₀ hL8 hdvd)
      IsGaugeInvariantObs
      (fun {u'} c hu' g U ↦ by dsimp only; rw [hu' g U])
      (fun hu' ↦ lazyHeatBathStep_gaugeInvariant_csxd hW_gi hu')
      hγ0 hpoinc
      (hsite_obs x) (hsite_obs y)
      (dressedSiteTerm_gaugeInvariant hs_conj β c_rect hΦ_gi x)
      hdf_osc 1 R hdf_supp
      (patchLinksAt r₀ y)
      (fun e he U g ↦ dressedSiteTerm_update_of_not_mem hr₀ s β c_rect Φ y he U g)
      hy_sep
    have hsum_df : ∑ e : Link4D N, df e ≤ 8 * ((r₀ + 1 : ℕ) : ℝ) ^ 4 * K_st := by
      dsimp only [df]
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      calc ((patchLinksAt r₀ x).card : ℝ) * (2 * K_st)
          ≤ ((4 * (r₀ + 1) ^ 4 : ℕ) : ℝ) * (2 * K_st) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast card_patchLinksAt_le r₀ x)
              (by positivity)
        _ = 8 * ((r₀ + 1 : ℕ) : ℝ) ^ 4 * K_st := by push_cast; ring
    have h2_mono :
        K_st * (∑ e : Link4D N, df e) * Δ_r₀⁻¹ * Real.exp (-((R : ℝ) + 2) / 2) ≤
          K_st * (8 * ((r₀ + 1 : ℕ) : ℝ) ^ 4 * K_st) * Δ_r₀⁻¹ *
            Real.exp (-((R : ℝ) + 2) / 2) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsum_df hKst_nn) (by positivity))
        (Real.exp_nonneg _)
    exact hlr.trans (by dsimp only [C_cov]; linarith only [h2_mono])
  have hcut_emb : ∀ x ∈ dressedCutSites4D (boxHalf4D L) L r₀,
      isDressedCutSite4D L r₀ (embedSite0 L x) = true := by
    intro x hx
    have hx' := (Finset.mem_filter.mp hx).2
    unfold isDressedCutSite4D at hx' ⊢
    rwa [embedSite0_val_zero]
  have hmain := dressedCutMidSlab_swapDefect_le hr₀ hL6 hs hb β c_rect hΦ hΦb hC_nn
    (fun τ hτ u hu x hx y hy ↦ hcov_box (boxHalf4D L) ⟨1, by simp [boxHalf4D]⟩
      τ u (hpoinc_half τ hτ u hu)
      (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2)
    (fun τ hτ u hu x hx y hy ↦ hcov_box (boxFull4D L) ⟨2, by simp [boxFull4D]; ring⟩
      τ u (hpoinc_full τ hτ u hu)
      (hcut_emb x hx) (Finset.mem_filter.mp hy).2)
  exact hmain.trans harith

/-- **CSXD3d (`coupledL1Ball_cold_of_dressedCutMid_heatBath_gap`):**
    Welds `CSXD2f` (`≤ 1 / 160` wrapping + `L¹` remainder shift) and `CSXD3c`
    (`≤ 1 / 160` `dressedCutMidBoltzmann4D` heat-bath Lieb–Robinson decay) into
    `theoryDefect G T.sideTheory M₀ ≤ 1 / 80` with zero bare-Wilson comparison hypothesis. -/
theorem coupledL1Ball_cold_of_dressedCutMid_heatBath_gap
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {r₀ M₀ : ℕ} [NeZero M₀] (hr₀ : 2 ≤ r₀)
    {β_target : ℝ} (hβt : betaUVFloor G L ≤ β_target)
    (T : CoupledL1SchurTheory G r₀ M₀)
    (htube : InCoupledL1SchurTube G L r₀ β_target T)
    (hs_conj : ∀ h x : G, T.s_plaq (h * x * h⁻¹) = T.s_plaq x)
    {b B_Φ γ : ℝ} (hb : ∀ g, |T.s_plaq g| ≤ b)
    (hΦb : ∀ p, |T.Φ_loc p| ≤ B_Φ) (hγ0 : 0 ≤ γ)
    (hlen : 500 * (r₀ : ℝ) * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) *
      Real.log (Real.exp 1 +
        (r₀ : ℝ) * (6 * b * |T.β_eff| + 12 * b * |T.c_rect| + B_Φ) * (M₀ : ℝ) ^ 3) ≤
        (M₀ : ℝ))
    (hgap_scale : 1000 * (r₀ : ℝ) * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) *
      Real.log (Real.exp 1 +
        (r₀ : ℝ) * (6 * b * |T.β_eff| + 12 * b * |T.c_rect| + B_Φ) * (M₀ : ℝ) ^ 3) /
        (M₀ : ℝ) ≤ γ)
    (hpoinc_half : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ∀ {f : (Link4D (boxHalf4D M₀) → G) → ℝ} {Kf : ℝ},
        Measure.Obs f Kf → IsGaugeInvariantObs f →
        γ * gibbsVar (probHaar G)
            (dressedCutMidBoltzmann4D (N := boxHalf4D M₀) M₀ T.s_plaq T.β_eff T.c_rect
              T.Φ_loc τ u) f ≤
          heatBathDirichlet (probHaar G)
            (dressedCutMidBoltzmann4D (N := boxHalf4D M₀) M₀ T.s_plaq T.β_eff T.c_rect
              T.Φ_loc τ u) f)
    (hpoinc_full : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ∀ {f : (Link4D (boxFull4D M₀) → G) → ℝ} {Kf : ℝ},
        Measure.Obs f Kf → IsGaugeInvariantObs f →
        γ * gibbsVar (probHaar G)
            (dressedCutMidBoltzmann4D (N := boxFull4D M₀) M₀ T.s_plaq T.β_eff T.c_rect
              T.Φ_loc τ u) f ≤
          heatBathDirichlet (probHaar G)
            (dressedCutMidBoltzmann4D (N := boxFull4D M₀) M₀ T.s_plaq T.β_eff T.c_rect
              T.Φ_loc τ u) f) :
    GradedBridgeReduction4D.theoryDefect G T.sideTheory M₀ ≤ 1 / 80 := by
  have hclose := (coupledL1Tube_defect_close_to_dressed G L r₀ hβt M₀).1 T htube
  have hdressed := dressedCutMid_lazyHeatBath_cold_of_gap (L := M₀) hr₀ T.hs_cont hs_conj hb
    T.β_eff T.c_rect T.hΦ_cont T.hΦ_gi hΦb hγ0 hlen hgap_scale hpoinc_half hpoinc_full
  linarith [(abs_le.mp hclose).2, (abs_le.mp hdressed).2]

/-- **CSXD3e (`faithfulFormB_of_coupledL1Exit_heatBath_gap`):**
    Upgraded `[SimplyConnectedSpace G]` + `F : FaithfulGaugeCarrier G d` Form-B / `cubicDefect` /
    `UnboundedCold` weld eliminating `CSH5`'s bare-Wilson comparison hypothesis `hblock_le`:
    if each rung `m` of `faithfulTwoLoopBetaSchedule F β_cross δβ` blocks via `as m`
    (`(as m).length = m`) to a `CoupledL1SchurTheory G r₀ M₀` witness `T_exit m` inside
    `InCoupledL1SchurTube G L r₀ β_target` (`T_exit m` sharing `F.wilsonPlaq`) whose
    `dressedCutMidBoltzmann4D` satisfies the sublinear heat-bath Poincaré bound at `M₀`, then
    every rung is cold (`swapDefect4D ≤ 1 / 80` on `dyadicConfBase M₀ m` and
    `cubicDefect ≤ 1 / 120` on `8 * dyadicConfBase M₀ m`) and
    `UnboundedCold (swapDefect4D G F.wilsonPlaq)` holds. -/
theorem faithfulFormB_of_coupledL1Exit_heatBath_gap
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {r₀ M₀ : ℕ} [NeZero M₀] (hr₀ : 2 ≤ r₀)
    {β_target : ℝ} (hβt : betaUVFloor G L ≤ β_target)
    {β_cross : ℝ} (hβc : 2 * faithfulOneLoopSlope F ≤ β_cross)
    {δβ : ℕ → ℝ} (hδ_lo : ∀ m : ℕ, -faithfulOneLoopSlope F ≤ δβ m)
    (hδ_zero : Tendsto δβ atTop (𝓝 0))
    (as : ℕ → List ℝ) (has_len : ∀ m : ℕ, (as m).length = m)
    (T_exit : ℕ → CoupledL1SchurTheory G r₀ M₀)
    (hT_side : ∀ m : ℕ, (T_exit m).sideTheory =
      GradedBridgeReduction4D.blockAlong G (continuous_charPlaq G F.rep) (as m)
        (GradedBridgeReduction4D.wilsonTheory G (continuous_charPlaq G F.rep)
          (faithfulTwoLoopBetaSchedule F β_cross δβ m)))
    (hT_splaq : ∀ m : ℕ, (T_exit m).s_plaq = F.wilsonPlaq)
    (hT_tube : ∀ m : ℕ, InCoupledL1SchurTube G L r₀ β_target (T_exit m))
    (γ_exit : ℕ → ℝ) (hγ_nn : ∀ m : ℕ, 0 ≤ γ_exit m)
    (hlen_exit : ∀ m : ℕ,
      500 * (r₀ : ℝ) * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) *
        Real.log (Real.exp 1 +
          (r₀ : ℝ) * (6 * (d : ℝ) * |(T_exit m).β_eff| +
            12 * (d : ℝ) * |(T_exit m).c_rect| + 4 * cKpUV G L) *
              (M₀ : ℝ) ^ 3) ≤ (M₀ : ℝ))
    (hgap_exit : ∀ m : ℕ,
      1000 * (r₀ : ℝ) * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) *
        Real.log (Real.exp 1 +
          (r₀ : ℝ) * (6 * (d : ℝ) * |(T_exit m).β_eff| +
            12 * (d : ℝ) * |(T_exit m).c_rect| + 4 * cKpUV G L) *
              (M₀ : ℝ) ^ 3) / (M₀ : ℝ) ≤
        γ_exit m)
    (hpoinc_half : ∀ (m : ℕ), ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ∀ {f : (Link4D (boxHalf4D M₀) → G) → ℝ} {Kf : ℝ},
        Measure.Obs f Kf → IsGaugeInvariantObs f →
        γ_exit m * gibbsVar (probHaar G)
            (dressedCutMidBoltzmann4D (N := boxHalf4D M₀) M₀ (T_exit m).s_plaq
              (T_exit m).β_eff (T_exit m).c_rect (T_exit m).Φ_loc τ u) f ≤
          heatBathDirichlet (probHaar G)
            (dressedCutMidBoltzmann4D (N := boxHalf4D M₀) M₀ (T_exit m).s_plaq
              (T_exit m).β_eff (T_exit m).c_rect (T_exit m).Φ_loc τ u) f)
    (hpoinc_full : ∀ (m : ℕ), ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ∀ {f : (Link4D (boxFull4D M₀) → G) → ℝ} {Kf : ℝ},
        Measure.Obs f Kf → IsGaugeInvariantObs f →
        γ_exit m * gibbsVar (probHaar G)
            (dressedCutMidBoltzmann4D (N := boxFull4D M₀) M₀ (T_exit m).s_plaq
              (T_exit m).β_eff (T_exit m).c_rect (T_exit m).Φ_loc τ u) f ≤
          heatBathDirichlet (probHaar G)
            (dressedCutMidBoltzmann4D (N := boxFull4D M₀) M₀ (T_exit m).s_plaq
              (T_exit m).β_eff (T_exit m).c_rect (T_exit m).Φ_loc τ u) f) :
    (∀ γ : Path (1 : G) 1, Path.Homotopic γ (Path.refl 1)) ∧
    0 < killingRatio L ∧
    (∀ m : ℕ,
      swapDefect4D G F.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F β_cross δβ m) (dyadicConfBase M₀ m) ≤ 1 / 80 ∧
      cubicDefect G F.rep
        (faithfulTwoLoopBetaSchedule F β_cross δβ m) (8 * dyadicConfBase M₀ m) ≤ 1 / 120) ∧
    UnboundedCold (swapDefect4D G F.wilsonPlaq) := by
  have hgsc := simplyConnected_lie_and_dobrushin_ground G L F
  have hM₀_pos : 0 < M₀ := Nat.pos_of_ne_zero (NeZero.ne M₀)
  have hasymp := faithfulTwoLoopBetaSchedule_subseq_asymptotics F
    (hℓ := zero_lt_one) hM₀_pos hβc hδ_lo hδ_zero strictMono_id
  have hsched_pos : ∀ m : ℕ, 0 < faithfulTwoLoopBetaSchedule F β_cross δβ m := hasymp.2.1
  have hsched_top : Tendsto (faithfulTwoLoopBetaSchedule F β_cross δβ) atTop atTop :=
    hasymp.2.2.1
  obtain ⟨_, hfl_pos, hCkp_pos⟩ := betaUVFloor_ge_four_and_pos G L
  have hexp_fl_le1 : Real.exp (-(cLfUV * betaUVFloor G L)) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr; unfold cLfUV; linarith
  let hs_cont := continuous_charPlaq G F.rep
  have hcold_rung : ∀ m : ℕ,
      swapDefect4D G F.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F β_cross δβ m) (dyadicConfBase M₀ m) ≤ 1 / 80 ∧
      cubicDefect G F.rep
        (faithfulTwoLoopBetaSchedule F β_cross δβ m)
        (8 * dyadicConfBase M₀ m) ≤ 1 / 120 := by
    intro m
    have hs_conj_m : ∀ h x : G, (T_exit m).s_plaq (h * x * h⁻¹) = (T_exit m).s_plaq x := by
      rw [hT_splaq m]; exact fun h x ↦ charPlaq_conj G F.rep h x
    have hb_m : ∀ g : G, |(T_exit m).s_plaq g| ≤ (d : ℝ) := by
      rw [hT_splaq m]; exact fun g ↦ abs_charPlaq_le_dim G F.rep g
    have hΦb_m : ∀ p : PatchLinkIdx r₀ → G,
        |(T_exit m).Φ_loc p| ≤ 4 * cKpUV G L := fun p ↦
      ((hT_tube m).hΦ_bd p).trans (by nlinarith)
    have hdef_bar : GradedBridgeReduction4D.theoryDefect G (T_exit m).sideTheory M₀ ≤ 1 / 80 :=
      coupledL1Ball_cold_of_dressedCutMid_heatBath_gap G L hr₀ hβt (T_exit m) (hT_tube m)
        hs_conj_m hb_m hΦb_m (hγ_nn m) (hlen_exit m) (hgap_exit m)
        (hpoinc_half m) (hpoinc_full m)
    have : NeZero (2 ^ (as m).length * M₀) :=
      ⟨Nat.mul_ne_zero (Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos _)) (NeZero.ne M₀)⟩
    have hside_eq : 2 ^ (as m).length * M₀ = dyadicConfBase M₀ m := by
      rw [has_len m]; rfl
    have hw_eq := theoryDefect_wilsonTheory G hs_cont (hsched_pos m).le
      (2 ^ (as m).length * M₀)
    have hb_eq := theoryDefect_blockAlong G hs_cont (as m)
      (wilsonTheory G hs_cont (faithfulTwoLoopBetaSchedule F β_cross δβ m)) M₀
    have hsw_bar : swapDefect4D G F.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F β_cross δβ m) (dyadicConfBase M₀ m) ≤ 1 / 80 := by
      change swapDefect4D G (charPlaq G F.rep)
        (faithfulTwoLoopBetaSchedule F β_cross δβ m) (dyadicConfBase M₀ m) ≤ 1 / 80
      rw [← hside_eq, ← hw_eq, ← hb_eq, ← hT_side m]
      exact hdef_bar
    have hcub_bar : cubicDefect G F.rep
        (faithfulTwoLoopBetaSchedule F β_cross δβ m) (8 * dyadicConfBase M₀ m) ≤ 1 / 120 :=
      (cubicDefect_eight_mul_le_bar_of_swapDefect_le_bar G F.rep (hsched_pos m).le
        (dyadicConfBase_pos hM₀_pos m) hsw_bar).1
    exact ⟨hsw_bar, hcub_bar⟩
  refine ⟨hgsc.1, hgsc.2.1, hcold_rung, fun B ↦ ?_⟩
  obtain ⟨m, hm⟩ := (hsched_top.eventually_ge_atTop B).exists
  exact ⟨faithfulTwoLoopBetaSchedule F β_cross δβ m, hm, dyadicConfBase M₀ m,
    dyadicConfBase_pos hM₀_pos m, (hcold_rung m).1⟩

end CSXD3

end
end Slice2Scope

section Slice3Scope
open Matrix Finset
open Aperanton Aperanton.SUNCompactSimpleLieGroup4D

noncomputable section

/-! ## Section 4 (`CSXD4`): `SU(2)` vs `SU(3)` Single-Link Staple Dichotomy (Theorem `V-CLASS`) -/

section CSXD4

private lemma sun2_entries_of_mem (g : SUNGroup 2) :
    let A : Matrix (Fin 2) (Fin 2) ℂ := g.1.1
    A 1 1 = star (A 0 0) ∧ A 1 0 = -star (A 0 1) ∧
    Complex.normSq (A 0 0) + Complex.normSq (A 0 1) = 1 := by
  set A : Matrix (Fin 2) (Fin 2) ℂ := g.1.1
  have hdet : A.det = 1 := sun_det g
  have hmul : A * Aᴴ = 1 := sun_mul_conjTranspose g
  have hdet2 : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
    simpa [Matrix.det_fin_two] using hdet
  have h00 : A 0 0 * star (A 0 0) + A 0 1 * star (A 0 1) = 1 := by
    have h := congrFun (congrFun hmul 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] using h
  have h01 : A 0 0 * star (A 1 0) + A 0 1 * star (A 1 1) = 0 := by
    have h := congrFun (congrFun hmul 0) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] using h
  have h01_conj : star (A 0 0) * A 1 0 + star (A 0 1) * A 1 1 = 0 := by
    have h := congrArg star h01
    simpa only [star_add, star_mul', star_star, star_zero, mul_comm] using h
  have h11_eq : A 1 1 = star (A 0 0) := by
    calc A 1 1 = A 1 1 * (A 0 0 * star (A 0 0) + A 0 1 * star (A 0 1)) := by rw [h00, mul_one]
      _ = (A 0 0 * A 1 1 - A 0 1 * A 1 0) * star (A 0 0) +
            A 0 1 * (star (A 0 0) * A 1 0 + star (A 0 1) * A 1 1) := by ring
      _ = star (A 0 0) := by rw [hdet2, h01_conj, one_mul, mul_zero, add_zero]
  have h10_eq : A 1 0 = -star (A 0 1) := by
    calc A 1 0 = A 1 0 * (A 0 0 * star (A 0 0) + A 0 1 * star (A 0 1)) := by rw [h00, mul_one]
      _ = -(A 0 0 * A 1 1 - A 0 1 * A 1 0) * star (A 0 1) +
            A 0 0 * (star (A 0 0) * A 1 0 + star (A 0 1) * A 1 1) := by ring
      _ = -star (A 0 1) := by rw [hdet2, h01_conj, mul_zero, add_zero, neg_one_mul]
  have hnsq : Complex.normSq (A 0 0) + Complex.normSq (A 0 1) = 1 := by
    have hre := congrArg Complex.re h00
    simpa [Complex.star_def, Complex.mul_conj, Complex.add_re] using hre
  exact ⟨h11_eq, h10_eq, hnsq⟩

private lemma sun2_trace_re_le_two (g : SUNGroup 2) :
    ((g.1.1 : Matrix (Fin 2) (Fin 2) ℂ).trace).re ≤ 2 := by
  obtain ⟨h11, _, hnsq⟩ := sun2_entries_of_mem g
  set A : Matrix (Fin 2) (Fin 2) ℂ := g.1.1
  have htr : A.trace = A 0 0 + star (A 0 0) := by
    rw [Matrix.trace, Fin.sum_univ_two]
    simp only [Matrix.diag, h11]
  have hre : (A.trace).re = 2 * (A 0 0).re := by
    rw [htr, Complex.add_re, Complex.star_def, Complex.conj_re]; ring
  have hsq : ((A 0 0).re) ^ 2 ≤ 1 := by
    have h1 : ((A 0 0).re) ^ 2 + ((A 0 0).im) ^ 2 + Complex.normSq (A 0 1) = 1 := by
      simpa [Complex.normSq_apply, sq] using hnsq
    nlinarith [sq_nonneg ((A 0 0).im), Complex.normSq_nonneg (A 0 1)]
  nlinarith [sq_nonneg ((A 0 0).re - 1)]

/-- **CSXD4a (`su2_realLinearSpan_eq_nonneg_smul_su2`):**
    Quaternion closure on `SUNGroup 2` (`SU(2)`): every finite real-linear combination
    `M = ∑ i, (c i : ℂ) • (U i).1.1` equals `(r : ℂ) • V₀.1.1` for some `r ≥ 0` and
    `V₀ : SUNGroup 2`, reducing every single-link staple potential `((W.1.1 * Mᴴ).trace).re`
    to `r * (((W * V₀⁻¹).1.1).trace).re ≤ 2 * r` (attained at `W = V₀`). -/
theorem su2_realLinearSpan_eq_nonneg_smul_su2
    {ι : Type*} [Fintype ι] (c : ι → ℝ) (U : ι → SUNGroup 2) :
    let M : Matrix (Fin 2) (Fin 2) ℂ := ∑ i : ι, (c i : ℂ) • ((U i).1.1)
    ∃ (r : ℝ) (V₀ : SUNGroup 2),
      0 ≤ r ∧
      M = (r : ℂ) • (V₀.1.1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      (∀ W : SUNGroup 2,
        ((W.1.1 * Mᴴ).trace).re =
          r * (((W * V₀⁻¹).1.1 : Matrix (Fin 2) (Fin 2) ℂ).trace).re ∧
        ((W.1.1 * Mᴴ).trace).re ≤ 2 * r) ∧
      ((V₀.1.1 * Mᴴ).trace).re = 2 * r := by
  set M : Matrix (Fin 2) (Fin 2) ℂ := ∑ i : ι, (c i : ℂ) • ((U i).1.1)
  have hc_star : ∀ i : ι, star (c i : ℂ) = (c i : ℂ) := fun i ↦ by
    rw [Complex.star_def, Complex.conj_ofReal]
  have hM11 : M 1 1 = star (M 0 0) := by
    simp only [M, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [star_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [star_mul', hc_star i, (sun2_entries_of_mem (U i)).1, mul_comm]
  have hM10 : M 1 0 = -star (M 0 1) := by
    simp only [M, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [star_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [star_mul', hc_star i, (sun2_entries_of_mem (U i)).2.1]; ring
  set s : ℝ := Complex.normSq (M 0 0) + Complex.normSq (M 0 1)
  have hs_nn : 0 ≤ s := add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  set r : ℝ := Real.sqrt s
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg s
  have hr_sq : r ^ 2 = s := Real.sq_sqrt hs_nn
  have hV_claims : ∃ V₀ : SUNGroup 2,
      M = (r : ℂ) • (V₀.1.1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rcases eq_or_lt_of_le hr_nn with hr0 | hr_pos
    · refine ⟨1, ?_⟩
      have hs0 : s = 0 := by nlinarith [hr_sq, hr0]
      have h00 : M 0 0 = 0 := Complex.normSq_eq_zero.mp
        (le_antisymm (by linarith [Complex.normSq_nonneg (M 0 1)]) (Complex.normSq_nonneg _))
      have h01 : M 0 1 = 0 := Complex.normSq_eq_zero.mp
        (le_antisymm (by linarith [Complex.normSq_nonneg (M 0 0)]) (Complex.normSq_nonneg _))
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [Fin.zero_eta, Fin.mk_one, ← hr0, hM11, hM10, h00, h01]
    · let B : Matrix (Fin 2) (Fin 2) ℂ := ((r⁻¹ : ℝ) : ℂ) • M
      have hrinv_star : star ((r⁻¹ : ℝ) : ℂ) = ((r⁻¹ : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_ofReal]
      have hB11 : B 1 1 = star (B 0 0) := by
        change ((r⁻¹ : ℝ) : ℂ) * M 1 1 = star (((r⁻¹ : ℝ) : ℂ) * M 0 0)
        rw [star_mul', hrinv_star, hM11, mul_comm]
      have hB10 : B 1 0 = -star (B 0 1) := by
        change ((r⁻¹ : ℝ) : ℂ) * M 1 0 = -star (((r⁻¹ : ℝ) : ℂ) * M 0 1)
        rw [star_mul', hrinv_star, hM10]; ring
      have hnsq_sum : M 0 0 * star (M 0 0) + M 0 1 * star (M 0 1) = (r : ℂ) ^ 2 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.mul_conj, ← Complex.ofReal_add]
        change (s : ℂ) = (r : ℂ) ^ 2
        rw [← hr_sq]
        norm_cast
      have hr_c_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
      have hB_diag : B 0 0 * star (B 0 0) + B 0 1 * star (B 0 1) = 1 := by
        change ((r⁻¹ : ℝ) : ℂ) * M 0 0 * star (((r⁻¹ : ℝ) : ℂ) * M 0 0) +
          ((r⁻¹ : ℝ) : ℂ) * M 0 1 * star (((r⁻¹ : ℝ) : ℂ) * M 0 1) = 1
        rw [star_mul', star_mul', hrinv_star]
        simp only [Complex.ofReal_inv]
        have hmul : (r : ℂ)⁻¹ * M 0 0 * ((r : ℂ)⁻¹ * star (M 0 0)) +
            (r : ℂ)⁻¹ * M 0 1 * ((r : ℂ)⁻¹ * star (M 0 1)) =
            ((r : ℂ)⁻¹) ^ 2 * (M 0 0 * star (M 0 0) + M 0 1 * star (M 0 1)) := by ring
        rw [hmul, hnsq_sum]
        field_simp [hr_c_ne]
      have hBBh : B * Bᴴ = 1 := by
        ext a b
        fin_cases a <;> fin_cases b <;>
          simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two,
            Matrix.conjTranspose_apply, Matrix.one_apply, Fin.isValue, ↓reduceIte]
        · exact hB_diag
        · simp only [hB10, hB11, star_neg, star_star, Fin.reduceEq, ↓reduceIte]; ring
        · simp only [hB10, hB11, Fin.reduceEq, ↓reduceIte]; ring
        · simp only [hB10, hB11, star_neg, star_star]
          linear_combination hB_diag
      have hBhB : Bᴴ * B = 1 := by
        ext a b
        fin_cases a <;> fin_cases b <;>
          simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two,
            Matrix.conjTranspose_apply, Matrix.one_apply, Fin.isValue, ↓reduceIte]
        · simp only [hB10, star_neg, star_star]
          linear_combination hB_diag
        · simp only [hB10, hB11, star_neg, star_star, Fin.reduceEq, ↓reduceIte]; ring
        · simp only [hB10, hB11, star_star, Fin.reduceEq, ↓reduceIte]; ring
        · simp only [hB11, star_star]
          linear_combination hB_diag
      have hB_det : B.det = 1 := by
        rw [Matrix.det_fin_two, hB11, hB10]
        simpa [sub_neg_eq_add] using hB_diag
      have hB_unit : B ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
        Unitary.mem_iff.mpr ⟨by simpa [Matrix.star_eq_conjTranspose] using hBhB,
          by simpa [Matrix.star_eq_conjTranspose] using hBBh⟩
      let V₀ : SUNGroup 2 := ⟨⟨B, hB_unit⟩, hB_det⟩
      refine ⟨V₀, ?_⟩
      change M = (r : ℂ) • (((r⁻¹ : ℝ) : ℂ) • M)
      rw [smul_smul, Complex.ofReal_inv, mul_inv_cancel₀ hr_c_ne, one_smul]
  obtain ⟨V₀, hM_eq⟩ := hV_claims
  refine ⟨r, V₀, hr_nn, hM_eq, fun W ↦ ?_, ?_⟩
  · have htr_eq : ((W.1.1 * Mᴴ).trace).re =
        r * (((W * V₀⁻¹).1.1 : Matrix (Fin 2) (Fin 2) ℂ).trace).re := by
      rw [hM_eq, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        Matrix.mul_smul, Matrix.trace_smul, ← sun_coe_inv V₀, ← sun_coe_mul W V₀⁻¹,
        smul_eq_mul, Complex.re_ofReal_mul]
    refine ⟨htr_eq, ?_⟩
    rw [htr_eq, mul_comm (2 : ℝ) r]
    exact mul_le_mul_of_nonneg_left (sun2_trace_re_le_two (W * V₀⁻¹)) hr_nn
  · rw [hM_eq, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.mul_smul, Matrix.trace_smul, sun_mul_conjTranspose V₀]
    have htr1 : (1 : Matrix (Fin 2) (Fin 2) ℂ).trace = 2 := by
      simp [Matrix.trace, Matrix.diag]
    rw [htr1, smul_eq_mul]
    simp [mul_comm]

private lemma complex_cauchy_lagrange_fin3 (u v : Fin 3 → ℂ) :
    Complex.normSq (∑ j : Fin 3, u j * star (v j)) +
      (Complex.normSq (u 1 * v 2 - u 2 * v 1) +
       Complex.normSq (u 2 * v 0 - u 0 * v 2) +
       Complex.normSq (u 0 * v 1 - u 1 * v 0)) =
      (∑ j : Fin 3, Complex.normSq (u j)) * (∑ j : Fin 3, Complex.normSq (v j)) := by
  simp only [Fin.sum_univ_three, Complex.star_def, Complex.normSq_apply,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

private lemma det_fin3_normSq_le_prod_rowNormSq (A : Matrix (Fin 3) (Fin 3) ℂ) :
    Complex.normSq A.det ≤
      (∑ j : Fin 3, Complex.normSq (A 0 j)) *
      (∑ j : Fin 3, Complex.normSq (A 1 j)) *
      (∑ j : Fin 3, Complex.normSq (A 2 j)) := by
  let w : Fin 3 → ℂ := fun j ↦
    match j with
    | 0 => star (A 1 1 * A 2 2 - A 1 2 * A 2 1)
    | 1 => star (A 1 2 * A 2 0 - A 1 0 * A 2 2)
    | 2 => star (A 1 0 * A 2 1 - A 1 1 * A 2 0)
  have hdet_eq : A.det = ∑ j : Fin 3, A 0 j * star (w j) := by
    rw [Matrix.det_fin_three, Fin.sum_univ_three]
    dsimp only [w]
    simp only [star_star]
    ring
  have hcs := complex_cauchy_lagrange_fin3 (A 0) w
  have hlag := complex_cauchy_lagrange_fin3 (A 1) (A 2)
  have hw_norm : ∑ j : Fin 3, Complex.normSq (w j) =
      Complex.normSq (A 1 1 * A 2 2 - A 1 2 * A 2 1) +
      Complex.normSq (A 1 2 * A 2 0 - A 1 0 * A 2 2) +
      Complex.normSq (A 1 0 * A 2 1 - A 1 1 * A 2 0) := by
    rw [Fin.sum_univ_three]
    dsimp only [w]
    simp only [Complex.star_def, Complex.normSq_conj]
  have hcs_le : Complex.normSq A.det ≤
      (∑ j : Fin 3, Complex.normSq (A 0 j)) * (∑ j : Fin 3, Complex.normSq (w j)) := by
    rw [hdet_eq]
    nlinarith [hcs, Complex.normSq_nonneg (A 0 1 * w 2 - A 0 2 * w 1),
      Complex.normSq_nonneg (A 0 2 * w 0 - A 0 0 * w 2),
      Complex.normSq_nonneg (A 0 0 * w 1 - A 0 1 * w 0)]
  have hw_le : ∑ j : Fin 3, Complex.normSq (w j) ≤
      (∑ j : Fin 3, Complex.normSq (A 1 j)) * (∑ j : Fin 3, Complex.normSq (A 2 j)) := by
    rw [hw_norm]
    nlinarith [hlag, Complex.normSq_nonneg (∑ j : Fin 3, A 1 j * star (A 2 j))]
  have hr0_nn : 0 ≤ ∑ j : Fin 3, Complex.normSq (A 0 j) :=
    Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
  exact hcs_le.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hw_le hr0_nn)

private lemma am_gm_three {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    27 * (a * b * c) ≤ (a + b + c) ^ 3 := by
  have hexact : 2 * ((a + b + c) ^ 3 - 27 * (a * b * c)) =
      (a + b + 7 * c) * (a - b) ^ 2 +
      (b + c + 7 * a) * (b - c) ^ 2 +
      (c + a + 7 * b) * (c - a) ^ 2 := by ring
  have hnn_rhs : 0 ≤ (a + b + 7 * c) * (a - b) ^ 2 +
      (b + c + 7 * a) * (b - c) ^ 2 +
      (c + a + 7 * b) * (c - a) ^ 2 := by positivity
  linarith

/-- **CSXD4b (`su3_trace_re_ge_neg_three_halves`):**
    Global sharp lower bound on `SU3Group` (`SUNGroup 3`): every `W : SU3Group` satisfies
    `-3 / 2 ≤ ((W.1.1 : Matrix (Fin 3) (Fin 3) ℂ).trace).re`. -/
theorem su3_trace_re_ge_neg_three_halves (W : SU3Group) :
    (-3 / 2 : ℝ) ≤ ((W.1.1 : Matrix (Fin 3) (Fin 3) ℂ).trace).re := by
  set U : Matrix (Fin 3) (Fin 3) ℂ := W.1.1
  have hU_det : U.det = 1 := sun_det W
  have hUUh : U * Uᴴ = 1 := sun_mul_conjTranspose W
  have hUhU : Uᴴ * U = 1 := sun_conjTranspose_mul W
  have hadj : Matrix.adjugate U = Uᴴ := by
    calc Matrix.adjugate U = (Uᴴ * U) * Matrix.adjugate U := by rw [hUhU, Matrix.one_mul]
      _ = Uᴴ * (U * Matrix.adjugate U) := Matrix.mul_assoc _ _ _
      _ = Uᴴ * (U.det • 1) := by rw [Matrix.mul_adjugate]
      _ = Uᴴ := by rw [hU_det, one_smul, Matrix.mul_one]
  have hdet_one_add : ((1 : Matrix (Fin 3) (Fin 3) ℂ) + U).det =
      2 + U.trace + star U.trace := by
    have htr_uh : (U 1 1 * U 2 2 - U 1 2 * U 2 1) +
        (U 0 0 * U 2 2 - U 0 2 * U 2 0) +
        (U 0 0 * U 1 1 - U 0 1 * U 1 0) = star U.trace := by
      have h00 : U.adjugate 0 0 = U 1 1 * U 2 2 - U 1 2 * U 2 1 := by
        rw [Matrix.adjugate_fin_three]; rfl
      have h11 : U.adjugate 1 1 = U 0 0 * U 2 2 - U 0 2 * U 2 0 := by
        rw [Matrix.adjugate_fin_three]; rfl
      have h22 : U.adjugate 2 2 = U 0 0 * U 1 1 - U 0 1 * U 1 0 := by
        rw [Matrix.adjugate_fin_three]; rfl
      have htr_eq : U.adjugate.trace = star U.trace := by
        rw [hadj, Matrix.trace, Matrix.trace, Fin.sum_univ_three, Fin.sum_univ_three]
        simp [Matrix.diag]
      rw [Matrix.trace, Fin.sum_univ_three] at htr_eq
      dsimp only [Matrix.diag] at htr_eq
      rw [h00, h11, h22] at htr_eq
      linear_combination htr_eq
    have hexpand : ((1 : Matrix (Fin 3) (Fin 3) ℂ) + U).det =
        1 + U.trace +
        ((U 1 1 * U 2 2 - U 1 2 * U 2 1) +
         (U 0 0 * U 2 2 - U 0 2 * U 2 0) +
         (U 0 0 * U 1 1 - U 0 1 * U 1 0)) + U.det := by
      rw [Matrix.det_fin_three, Matrix.det_fin_three, Matrix.trace, Fin.sum_univ_three]
      simp only [Matrix.add_apply, Matrix.one_apply, Matrix.diag, Fin.isValue,
        Fin.reduceEq, ↓reduceIte]
      ring
    rw [hexpand, htr_uh, hU_det]
    ring
  set x : ℝ := (U.trace).re
  have hdet_real : ((1 : Matrix (Fin 3) (Fin 3) ℂ) + U).det = ((2 + 2 * x : ℝ) : ℂ) := by
    rw [hdet_one_add]
    apply Complex.ext
    · simp [x]; ring
    · simp
  let A : Matrix (Fin 3) (Fin 3) ℂ := 1 + U
  let r0 : ℝ := ∑ j : Fin 3, Complex.normSq (A 0 j)
  let r1 : ℝ := ∑ j : Fin 3, Complex.normSq (A 1 j)
  let r2 : ℝ := ∑ j : Fin 3, Complex.normSq (A 2 j)
  have hr0_nn : 0 ≤ r0 := Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
  have hr1_nn : 0 ≤ r1 := Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
  have hr2_nn : 0 ≤ r2 := Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
  have hAAh_tr : r0 + r1 + r2 = 6 + 2 * x := by
    have hdiag : ∀ i : Fin 3, ∑ j : Fin 3, Complex.normSq (A i j) =
        ((A * Aᴴ) i i).re := fun i ↦ by
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.mul_conj]
    have hAAh_eq : A * Aᴴ = (2 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) + U + Uᴴ := by
      calc A * Aᴴ = (1 + U) * (1 + Uᴴ) := by
            dsimp only [A]; rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one]
        _ = 1 * (1 + Uᴴ) + U * (1 + Uᴴ) := Matrix.add_mul 1 U (1 + Uᴴ)
        _ = 1 + Uᴴ + (U + U * Uᴴ) := by rw [Matrix.one_mul, Matrix.mul_add, Matrix.mul_one]
        _ = (2 : ℂ) • 1 + U + Uᴴ := by
            rw [hUUh]; ext a b
            simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    dsimp only [r0, r1, r2]
    rw [hdiag 0, hdiag 1, hdiag 2, hAAh_eq]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Fin.isValue, ↓reduceIte, mul_one, Matrix.conjTranspose_apply,
      Complex.add_re, Complex.star_def, Complex.conj_re, Complex.re_ofNat]
    have htr_re : x = (U 0 0).re + (U 1 1).re + (U 2 2).re := by
      dsimp [x]; rw [Matrix.trace, Fin.sum_univ_three]; simp [Matrix.diag]
    linarith
  have hhad := det_fin3_normSq_le_prod_rowNormSq A
  have hdet_nsq : Complex.normSq A.det = (2 + 2 * x) ^ 2 := by
    dsimp only [A]
    rw [hdet_real, Complex.normSq_ofReal]
    ring
  rw [hdet_nsq] at hhad
  have ham := am_gm_three hr0_nn hr1_nn hr2_nn
  rw [hAAh_tr] at ham
  have hpoly : 0 ≤ (2 * x + 3) * (2 * x - 6) ^ 2 := by
    have hid : (6 + 2 * x) ^ 3 - 27 * (2 + 2 * x) ^ 2 =
        (2 * x + 3) * (2 * x - 6) ^ 2 := by ring
    linarith [hhad, ham]
  by_cases hx3 : 2 * x - 6 = 0
  · linarith
  · have hpos : 0 < (2 * x - 6) ^ 2 := sq_pos_of_ne_zero hx3
    have h2x3 : 0 ≤ 2 * x + 3 := nonneg_of_mul_nonneg_left hpoly hpos
    linarith

/-- **CSXD4c (`su3_centerFrustrated_staple_doubleWell`):**
    `SU(3)` `ℤ_3`-frustrated 6-staple witness certifying Theorem `V-CLASS` (Section 69.71):
    there exist two distinct center elements `z₁ ≠ z₂` in `SU3Group` (`SUNGroup 3`) whose
    positive real-weighted 6-staple sum `M₃ := (3 : ℂ) • z₁.1.1 + (3 : ℂ) • z₂.1.1`
    equals `(-3 : ℂ) • 1`, lies strictly outside `ℝ_{\ge 0} • SU3Group`, and induces a
    single-link staple potential `W ↦ ((W.1.1 * M₃ᴴ).trace).re` with global maximum `9 / 2`
    attained at two distinct group elements `z₁ ≠ z₂` (`-9` at `W = 1`). -/
theorem su3_centerFrustrated_staple_doubleWell :
    ∃ (z₁ z₂ : SU3Group),
      z₁ ≠ z₂ ∧
      z₁ ∈ Subgroup.center SU3Group ∧
      z₂ ∈ Subgroup.center SU3Group ∧
      let M₃ : Matrix (Fin 3) (Fin 3) ℂ := (3 : ℂ) • z₁.1.1 + (3 : ℂ) • z₂.1.1
      M₃ = (-3 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) ∧
      (∀ (r : ℝ) (V₀ : SU3Group), 0 ≤ r →
        M₃ ≠ (r : ℂ) • (V₀.1.1 : Matrix (Fin 3) (Fin 3) ℂ)) ∧
      (((1 : SU3Group).1.1 * M₃ᴴ).trace).re = -9 ∧
      (∀ W : SU3Group, ((W.1.1 * M₃ᴴ).trace).re ≤ 9 / 2) ∧
      ((z₁.1.1 * M₃ᴴ).trace).re = 9 / 2 ∧
      ((z₂.1.1 * M₃ᴴ).trace).re = 9 / 2 := by
  let ω : ℂ := -1 / 2 + (Real.sqrt 3 : ℂ) / 2 * Complex.I
  have hrt3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hωbar : star ω = -1 / 2 - (Real.sqrt 3 : ℂ) / 2 * Complex.I := by
    dsimp [ω]
    simp only [map_add, map_neg, map_div₀, map_one, map_ofNat,
      map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  have hω_norm : ω * star ω = 1 := by
    rw [hωbar]
    dsimp [ω]
    calc (-1 / 2 + (Real.sqrt 3 : ℂ) / 2 * Complex.I) *
          (-1 / 2 - (Real.sqrt 3 : ℂ) / 2 * Complex.I)
        = 1 / 4 - (Real.sqrt 3 : ℂ) ^ 2 / 4 * Complex.I ^ 2 := by ring
      _ = 1 := by rw [hrt3, Complex.I_sq]; ring
  have hω_cube : ω ^ 3 = 1 := by
    have hω2 : ω ^ 2 = star ω := by
      rw [hωbar]
      dsimp [ω]
      calc (-1 / 2 + (Real.sqrt 3 : ℂ) / 2 * Complex.I) ^ 2
          = 1 / 4 - (Real.sqrt 3 : ℂ) / 2 * Complex.I +
              (Real.sqrt 3 : ℂ) ^ 2 / 4 * Complex.I ^ 2 := by ring
        _ = -1 / 2 - (Real.sqrt 3 : ℂ) / 2 * Complex.I := by
            rw [hrt3, Complex.I_sq]; ring
    calc ω ^ 3 = ω * ω ^ 2 := by ring
      _ = ω * star ω := by rw [hω2]
      _ = 1 := hω_norm
  have hωbar_cube : (star ω) ^ 3 = 1 := by
    rw [← star_pow, hω_cube, star_one]
  let Z₁_mat : Matrix (Fin 3) (Fin 3) ℂ := ω • 1
  let Z₂_mat : Matrix (Fin 3) (Fin 3) ℂ := star ω • 1
  have hcomm : star ω * ω = 1 := by rw [mul_comm]; exact hω_norm
  have hZ₁_u : Z₁_mat ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
    rw [Unitary.mem_iff]
    dsimp only [Z₁_mat]
    simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.one_mul, smul_smul,
      hcomm, hω_norm, one_smul]
    exact ⟨trivial, trivial⟩
  have hZ₂_u : Z₂_mat ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
    rw [Unitary.mem_iff]
    dsimp only [Z₂_mat]
    simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, star_star, Matrix.smul_mul, Matrix.one_mul, smul_smul,
      hω_norm, hcomm, one_smul]
    exact ⟨trivial, trivial⟩
  have hZ₁_det : Z₁_mat.det = 1 := by
    dsimp only [Z₁_mat]
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one, hω_cube]
  have hZ₂_det : Z₂_mat.det = 1 := by
    dsimp only [Z₂_mat]
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one, hωbar_cube]
  let z₁ : SU3Group := ⟨⟨Z₁_mat, hZ₁_u⟩, hZ₁_det⟩
  let z₂ : SU3Group := ⟨⟨Z₂_mat, hZ₂_u⟩, hZ₂_det⟩
  have hz_ne : z₁ ≠ z₂ := by
    intro heq
    have h00 : Z₁_mat 0 0 = Z₂_mat 0 0 :=
      congrFun (congrFun (congrArg (fun g : SU3Group ↦ g.1.1) heq) 0) 0
    have hsc : ω = star ω := by
      simpa only [Z₁_mat, Z₂_mat, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte,
        smul_eq_mul, mul_one] using h00
    have him := congrArg Complex.im hsc
    rw [hωbar] at him
    dsimp only [ω] at him
    simp only [Complex.add_im, Complex.sub_im, Complex.neg_im, Complex.div_ofNat_im,
      Complex.one_im, neg_zero, zero_div, zero_add, zero_sub, Complex.mul_I_im,
      Complex.div_ofNat_re, Complex.ofReal_re] at him
    have hrt3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  have hz₁_cen : z₁ ∈ Subgroup.center SU3Group := by
    rw [Subgroup.mem_center_iff]
    intro g
    apply sun_ext
    change g.1.1 * (ω • 1) = (ω • 1) * g.1.1
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
  have hz₂_cen : z₂ ∈ Subgroup.center SU3Group := by
    rw [Subgroup.mem_center_iff]
    intro g
    apply sun_ext
    change g.1.1 * (star ω • 1) = (star ω • 1) * g.1.1
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
  have hM₃_eq : (3 : ℂ) • (z₁.1.1 : Matrix (Fin 3) (Fin 3) ℂ) +
      (3 : ℂ) • (z₂.1.1 : Matrix (Fin 3) (Fin 3) ℂ) =
      (-3 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
    change (3 : ℂ) • (ω • 1) + (3 : ℂ) • (star ω • 1) = (-3 : ℂ) • 1
    rw [smul_smul, smul_smul, ← add_smul, hωbar]
    congr 1
    dsimp only [ω]
    ring
  have htr1 : (1 : Matrix (Fin 3) (Fin 3) ℂ).trace = 3 := by
    simp [Matrix.trace, Matrix.diag]
  have hstar_neg3 : star (-3 : ℂ) = (-3 : ℂ) := by simp
  refine ⟨z₁, z₂, hz_ne, hz₁_cen, hz₂_cen, hM₃_eq, ?_, ?_, ?_, ?_, ?_⟩
  · intro r V₀ hr hEq
    rw [hM₃_eq] at hEq
    have hdet := congrArg Matrix.det hEq
    rw [Matrix.det_smul, Matrix.det_smul, Matrix.det_one, sun_det V₀, Fintype.card_fin,
      mul_one, mul_one] at hdet
    have hre := congrArg Complex.re hdet
    have hlhs : ((-3 : ℂ) ^ 3).re = -27 := by norm_num
    have hrhs : ((r : ℂ) ^ 3).re = r ^ 3 := by norm_cast
    rw [hlhs, hrhs] at hre
    have hr3_nn : 0 ≤ r ^ 3 := pow_nonneg hr 3
    linarith
  · rw [hM₃_eq, sun_coe_one, Matrix.one_mul, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, hstar_neg3, Matrix.trace_smul, htr1, smul_eq_mul]
    norm_num
  · intro W
    rw [hM₃_eq, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.mul_smul,
      Matrix.mul_one, Matrix.trace_smul]
    have hstar : star (-3 : ℂ) = ((-3 : ℝ) : ℂ) := by rw [hstar_neg3]; norm_num
    rw [hstar, smul_eq_mul, Complex.re_ofReal_mul]
    linarith [su3_trace_re_ge_neg_three_halves W]
  · rw [hM₃_eq, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hstar_neg3,
      Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul]
    change ((-3 : ℂ) • (ω • (1 : Matrix (Fin 3) (Fin 3) ℂ)).trace).re = 9 / 2
    rw [Matrix.trace_smul, htr1, smul_eq_mul, smul_eq_mul]
    have hre : (-3 * (ω * 3)).re = 9 / 2 := by
      have hcalc : -3 * (ω * 3) = (9 / 2 : ℂ) - 9 * ((Real.sqrt 3 : ℂ) / 2) * Complex.I := by
        dsimp only [ω]; ring
      rw [hcalc]
      simp
    exact hre
  · rw [hM₃_eq, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hstar_neg3,
      Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul]
    change ((-3 : ℂ) • (star ω • (1 : Matrix (Fin 3) (Fin 3) ℂ)).trace).re = 9 / 2
    rw [Matrix.trace_smul, htr1, smul_eq_mul, smul_eq_mul]
    have hre : (-3 * (star ω * 3)).re = 9 / 2 := by
      have hcalc : -3 * (star ω * 3) =
          (9 / 2 : ℂ) + 9 * ((Real.sqrt 3 : ℂ) / 2) * Complex.I := by
        rw [hωbar]; ring
      rw [hcalc]
      simp
    exact hre

end CSXD4

end
end Slice3Scope

end Aperanton.CoupledSchurExitAndDressedHeatBath4D
