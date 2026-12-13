/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVCurvedPyramidAndBoxCumulant4D
import Aperanton.UVCurvedCollarAndLatticeAF4D
import Aperanton.IteratedSchurClusterAndCutoffComparison4D
import Aperanton.IntraBlockHessianDecay4D

/-!
# Source-Carrying Multi-Pyramid CGF Factorization, Collins–Duncan–Joglekar 2-Loop Jacobian
# Cancellation, `M_c⁴`-Free Mandatory-Cover Coarse-Ball Cumulant Weld, and Semicircle `κ₄ = -1`
# Dichotomy (`Aperanton.UVSourceCarryingCumulantAndCoarseBox4D`)

Serves `DOCS/III-COVARIANT-STAPLED-HESSIAN-AND-CONTINUUM-WALLS-4D-PREREGISTRATION.md`, Section 29,
rows `USCC1`–`USCC5` (staked strictly prior to placing this file in `LEAN/`, commit `24dfbddbaf`;
and the 2026-11-22 Crossover Reading Log, §§53.10, 53.11, 53.16–53.17, 56.2 `G11`).

## Classical Attribution (`W = 0`)

Wilsonian source-carrying renormalization-group generating functionals (Wilson–Kogut 1974,
Polchinski 1984), Collins–Duncan–Joglekar trace-anomaly renormalization (1977), Bałaban multiscale
polymer localization (1984–1989), Dobrushin–Lanford–Ruelle conditional Gibbs measures (1968–1969),
and Weyl's `SU(2)` class-integral / Wigner semicircle moments (`κ₄ = -1`) are classical (`W = 0`).
Zero `sorry`, zero custom `axiom`, zero `native_decide`, zero `decide +kernel`.

## What this file holds

1. **Source-Carrying 4-Pyramid CGF Factorization & Collins–Duncan–Joglekar 1-Loop Cancellation
   (`USCC1`):**
   Defines `fineSourceGenZ` and the single-pyramid conditional cumulant generating functional
   `pyrSourceCGF`, proving zero-source normalization, `R + 2` collar locality, the exact zero-error
   4-pyramid identity `fineSourceGenZ_eq_jointTraj_pyrSourceCGF` across ALL `r : ℕ` (with **zero**
   cross-pyramid `t_i * t_j` source terms), and exact source differentiation
   `hasDerivAt_pyrSourceCGF_zero` (`∂_τ|_0 pyrSourceCGF = pyrCondExpect`). Defines `twoLoopFlowStep`
   and `twoLoopFlowIter` and proves `hasDerivAt_twoLoopFlowIter_and_cdj_jacobian_bound`: because
   `-c₁ log 2` is constant in `β`, `∂(twoLoopFlowStep c₁ c₂ β)/∂β = 1 + c₂ log 2 / β²` has **zero**
   `O(1 / β)` 1-loop anomalous dimension, discharging `hε_jac` of `UCPB4b`.

2. **`M_c⁴`-Free Mandatory-Cover Coarse-Octave Density & Cumulant Transfer (`USCC2`):**
   Defines `dressedCoarseExpect` and `dressedCoarseCumulant4` under
   `dressedBoltzmann4D s β_eff c_rect (localPatchAction4D Φ_loc)` and proves
   `coupledCoarseDensity_expect_and_cumulant4_transfer_le`: whenever `iterStapledBoltzmann4D`
   decomposes into `z_vac * dressedBoltzmann4D ... (localPatchAction4D Φ_loc + R_wrap) + E_lf`
   (`|R_wrap| ≤ η_wrap`, `∫ |E_lf| ≤ η_l1 * z_vac * Z_wrap`), `iterCoarseCumulant4` transfers to
   `dressedCoarseCumulant4` within `7 * (2 * exp η_wrap * (exp η_wrap - 1) + 4 * η_l1) * B_obs ^ 4`
   with **zero `M_c⁴` coarse-volume factor** and **zero `B_Φ` patch-amplitude penalty**.

3. **Coarse-Ball Dressed Markov Localization & `M_c⁴`-Free Multi-Channel Gaussian Box Cumulant Weld
   (`USCC3`):**
   Defines `dressedBallCondPartition` and `dressedBallCondExpect` on `ballLinkPred M R_b z_box`,
   proves the exact tower law `dressedCoarseExpect_mul_dressedBallCondExpect_eq` and exact
   cancellation of exterior plaquettes, `1 × 2` Symanzik rectangles, and `r₀`-patches outside
   collar `R_b + 2 * r₀ + 4` (`dressedBallCondExpect_congr_collar`), and proves
   `dressedCoarseCumulant4_ball_goodEvent_and_gauss_le` welding `UCPB3a` + `UCPB2a` (`16 * N_g`
   3-cycle trace) with **zero `M⁴` factor** as `M = M_c → ∞`.

4. **Intrinsic `(2B)` `hUrsell4_lb` & Turnkey Layer-2A + Layer-2B Continuum Weld (`USCC4`):**
   Proves `faithful_hUrsell4_lb_of_sourceCarrying_mandatoryCover_and_ballGauss` (`USCC4a`) and
   `faithful_full_uv_contract_and_quotient_continuum_of_source_and_collar` (`USCC4b`), combining
   `USCC4a`, `UCCL2`, and `UPSW4b` to deliver `GroundedYangMills4D G L`, `OSHasMassGap`,
   `ursellCumulant4 S T_u ≠ 0`, and short-distance asymptotic freedom on any compact connected
   simple gauge group `(G, L)`.

5. **`§56.2 G11` `SU(2)` Semicircle `κ₄ = -1` Terminal Floor & Two-Sided Foils (`USCC5`):**
   Proves `su2_semicircle_fourth_cumulant_neg_one_and_abelian_vs_nonabelian_foils`: exact `[0, π]`
   Weyl `SU(2)` moments `(1, 0, 1, 2)` giving `κ₄ = 2 - 3 = -1 < 0`, the `L^4` aligned-mode
   terminal floor `jointTrajCumulant4 ≤ -1 / 2` (`|Cum₄| ≥ 1 / 2`), abelian `c₁ = 0` `(β₀ + m)⁻⁴
   → 0` vanishing vs non-abelian `c₁ > 0` coarse coupling floor, and full coarse-torus `M_c⁴ *
   p_coarse → +∞` divergence as `K m → ∞`.

## What this file does not prove

* In `USCC4a` (`faithful_hUrsell4_lb_of_sourceCarrying_mandatoryCover_and_ballGauss`), the `m`-step
  Mandatory-Cover coupled-`L¹` coarse decomposition (`hdens`, `hR_bd`, `hE_l1`), the single-pyramid
  `L^8` moment and good-event localization bounds (`M_8`, `ε_good`, `p_bad`), and the dressed
  coarse-octave `s₁` 4-point cumulant bound in `hdesc_mc` are explicit hypotheses; unconditional
  multiscale nonlinear polymer closure across arbitrarily many curved steps `r = m - s₁` is not
  proved here.
* In `USCC4b` (`faithful_full_uv_contract_and_quotient_continuum_of_source_and_collar`), Form B
  `hcold_faithful` on `(G_sc, F_sc)`, the Layer-2A collar/midpoint package `h2A_collar`, the
  Layer-2B bound `h2B_source_mc`, and the cover-to-quotient site-correlation bound `hsite_diff_ge2`
  are explicit hypotheses.
* `(UNB)` is not proved. The four-dimensional continuum Yang–Mills mass gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.UVSourceCarryingCumulantAndCoarseBox4D

open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.OffDiagOSDatum Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.RescaledOffDiagShellBound4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.SuzukiEMTAndNonTrivial4D
open Aperanton.ContinuumUrsell4NonVanishing4D Aperanton.LatticePlanarSquareCumulant4D
open Aperanton.PlanarSquareUrsellAndX3Exclusion4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.BalabanMultiscaleDescent4D
open Aperanton.KoteckyPreissSymanzikDress4D Aperanton.DressedDobrushinColdBase4D
open Aperanton.DressedBlockedTheory4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVPropagatorAndAnisotropySymanzik4D
open Aperanton.UVPlanarSquareCumulantDischarge4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.FaithfulTwoLoopScheduleAndStaggeredSchur4D
open Aperanton.CoupledSchurExitAndDressedHeatBath4D
open Aperanton.UVPlanarSquareCumulantWeld4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.UVCurvedCollarAndLatticeAF4D
open Aperanton.IteratedSchurClusterAndCutoffComparison4D
open Aperanton.UVCurvedPyramidAndBoxCumulant4D

noncomputable section

/-! ## Part 1 (`USCC1`): Source-Carrying Multi-Pyramid CGF Factorization &
Collins–Duncan–Joglekar 2-Loop Jacobian Cancellation -/

/-- Fine-lattice 4-source moment generating functional
    `ymExpect4D G s β₀ (scaleBox4D r (cube4 M)) (fun U ↦ exp (∑ i : Fin 4, t i * F i U))`. -/
def fineSourceGenZ (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β₀ : ℝ) (M r : ℕ) [NeZero M]
    (F : Fin 4 → (Link4D (scaleBox4D r (cube4 M)) → G) → ℝ) (t : Fin 4 → ℝ) : ℝ :=
  ymExpect4D G s β₀ (scaleBox4D r (cube4 M))
    (fun U ↦ Real.exp (∑ i : Fin 4, t i * F i U))

/-- Single-pyramid conditional cumulant generating functional
    `log (pyrCondExpect G s aSeq β₀ M r R z (fun U ↦ exp (t_i * F_i U)) V ω)`
    over pyramid `Π(z, R)`. -/
def pyrSourceCGF (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ) (M r R : ℕ) [NeZero M] (z : Site4D (cube4 M))
    (F_i : (Link4D (scaleBox4D r (cube4 M)) → G) → ℝ) (t_i : ℝ)
    (V : Link4D (cube4 M) → G) (ω : TrajLink4D (cube4 M) r → G) : ℝ :=
  Real.log (pyrCondExpect G s aSeq β₀ M r R z (fun U ↦ Real.exp (t_i * F_i U)) V ω)

private lemma pyrCondExpect_exp_pos
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (M r R : ℕ) [NeZero M] (z : Site4D (cube4 M))
    {F_i : (Link4D (scaleBox4D r (cube4 M)) → G) → ℝ} (hF : Continuous F_i)
    (t_i : ℝ) (V : Link4D (cube4 M) → G) (ω : TrajLink4D (cube4 M) r → G) :
    0 < pyrCondExpect G s aSeq β₀ M r R z (fun U ↦ Real.exp (t_i * F_i U)) V ω := by
  have : IsProbabilityMeasure (pyrLinkHaar G M r R z) := by unfold pyrLinkHaar; infer_instance
  have hZ_pos := pyrCondPartition_pos G hs aSeq β₀ M r R z V ω
  let numFn : (Subtype (pyrLinkPred M r R z) → G) → ℝ := fun u_in ↦
    iterTrajBoltzmann G s aSeq β₀ (cube4 M) r V (patchPyrTraj M r R z u_in ω) *
      Real.exp (t_i * F_i (trajTopConfig V (patchPyrTraj M r R z u_in ω)))
  have hpatch : Continuous (fun u_in : Subtype (pyrLinkPred M r R z) → G ↦
      patchPyrTraj M r R z u_in ω) :=
    (continuous_patchPyrTraj_pair G M r R z).comp
      ((continuous_const : Continuous fun _ : Subtype (pyrLinkPred M r R z) → G ↦ ω).prodMk
        continuous_id)
  have hnum_cont : Continuous numFn :=
    ((continuous_iterTrajBoltzmann G hs aSeq β₀ (cube4 M) r V).comp hpatch).mul
      (Real.continuous_exp.comp (continuous_const.mul
        (hF.comp ((continuous_trajTopConfig G V).comp hpatch))))
  obtain ⟨u₀, _, hu₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hnum_cont.continuousOn
  have hu₀_pos : 0 < numFn u₀ :=
    mul_pos (iterTrajBoltzmann_pos G hs aSeq β₀ (cube4 M) r V _) (Real.exp_pos _)
  have hmono : (∫ _ : Subtype (pyrLinkPred M r R z) → G, numFn u₀ ∂(pyrLinkHaar G M r R z)) ≤
      ∫ u_in, numFn u_in ∂(pyrLinkHaar G M r R z) :=
    integral_mono (integrable_const _)
      (hnum_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      fun u ↦ hu₀ (Set.mem_univ u)
  rw [integral_const, probReal_univ, one_smul] at hmono
  unfold pyrCondExpect
  exact div_pos (lt_of_lt_of_le hu₀_pos hmono) hZ_pos

/-- Zero-source normalization (`pyrSourceCGF ... 0 = 0`), continuity on `JointTrajCfg`, and
    collar locality (`torusInfDist M z (coarseProjSite (q.1.1 + 1) q.2.1) ≤ R + 2`) of
    `pyrSourceCGF` across all `r : ℕ`. -/
theorem pyrSourceCGF_zero_and_collar_congr
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    {M r R : ℕ} [NeZero M] (z : Site4D (cube4 M))
    {F_i : (Link4D (scaleBox4D r (cube4 M)) → G) → ℝ} (hF_cont : Continuous F_i) :
    (∀ (V : Link4D (cube4 M) → G) (ω : TrajLink4D (cube4 M) r → G),
      pyrSourceCGF G s aSeq β₀ M r R z F_i 0 V ω = 0) ∧
    (∀ t_i : ℝ,
      Continuous (fun p : JointTrajCfg G (cube4 M) r ↦
        pyrSourceCGF G s aSeq β₀ M r R z F_i t_i p.1 p.2)) ∧
    ((∀ U₁ U₂ : Link4D (scaleBox4D r (cube4 M)) → G,
        (∀ e : Link4D (scaleBox4D r (cube4 M)),
          torusInfDist M z (coarseProjSite r e.1) ≤ R → U₁ e = U₂ e) → F_i U₁ = F_i U₂) →
      ∀ (t_i : ℝ) (V : Link4D (cube4 M) → G)
        {ω₁ ω₂ : TrajLink4D (cube4 M) r → G},
        (∀ q : TrajLink4D (cube4 M) r,
          torusInfDist M z (coarseProjSite (q.1.1 + 1) q.2.1) ≤ R + 2 → ω₁ q = ω₂ q) →
        pyrSourceCGF G s aSeq β₀ M r R z F_i t_i V ω₁ =
          pyrSourceCGF G s aSeq β₀ M r R z F_i t_i V ω₂) := by
  refine ⟨fun V ω ↦ ?_, fun t_i ↦ ?_, fun hF_loc t_i V {ω₁ ω₂} hω ↦ ?_⟩
  · unfold pyrSourceCGF
    have hexp0 : (fun U : Link4D (scaleBox4D r (cube4 M)) → G ↦ Real.exp (0 * F_i U)) =
        fun _ ↦ 1 := by funext U; simp
    rw [hexp0]
    have hZ_ne := (pyrCondPartition_pos G hs aSeq β₀ M r R z V ω).ne'
    have hcond1 : pyrCondExpect G s aSeq β₀ M r R z (fun _ ↦ 1) V ω = 1 := by
      unfold pyrCondExpect pyrCondPartition
      simp only [mul_one]
      exact div_self hZ_ne
    rw [hcond1, Real.log_one]
  · unfold pyrSourceCGF
    have hexp_cont : Continuous (fun U : Link4D (scaleBox4D r (cube4 M)) → G ↦
        Real.exp (t_i * F_i U)) :=
      Real.continuous_exp.comp (continuous_const.mul hF_cont)
    exact Continuous.log
      (continuous_joint_pyrCondExpect G hs aSeq β₀ M r R z hexp_cont)
      fun p ↦ (pyrCondExpect_exp_pos G hs aSeq β₀ M r R z hF_cont t_i p.1 p.2).ne'
  · unfold pyrSourceCGF
    have hexp_loc : ∀ U₁ U₂ : Link4D (scaleBox4D r (cube4 M)) → G,
        (∀ e : Link4D (scaleBox4D r (cube4 M)),
          torusInfDist M z (coarseProjSite r e.1) ≤ R → U₁ e = U₂ e) →
        Real.exp (t_i * F_i U₁) = Real.exp (t_i * F_i U₂) :=
      fun U₁ U₂ hU ↦ by rw [hF_loc U₁ U₂ hU]
    rw [pyrCondExpect_congr_collar G hs aSeq β₀ z hexp_loc V hω]

/-- **USCC1a.1 (`fineSourceGenZ_eq_jointTraj_pyrSourceCGF`):**
    Exact zero-error 4-pyramid source-carrying generating functional identity across ALL `r : ℕ`:
    whenever four continuous observables `F i` are localized in `(2 * R + 3)`-separated coarse
    pyramids `Π(z i, R)` on `cube4 M`, `fineSourceGenZ G s β₀ M r F t` equals the joint trajectory
    expectation of `exp (∑ i : Fin 4, pyrSourceCGF G s aSeq β₀ M r R (z i) (F i) (t i) p.1 p.2)`
    with **zero cross-pyramid `t_i * t_j` (`i ≠ j`) source terms**! -/
theorem fineSourceGenZ_eq_jointTraj_pyrSourceCGF
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    {M r R : ℕ} [NeZero M] (z : Fin 4 → Site4D (cube4 M))
    (hsep : ∀ i j : Fin 4, i ≠ j → 2 * R + 3 ≤ torusInfDist M (z i) (z j))
    (F : Fin 4 → (Link4D (scaleBox4D r (cube4 M)) → G) → ℝ)
    (hF_cont : ∀ i : Fin 4, Continuous (F i))
    (hF_loc : ∀ (i : Fin 4) (U₁ U₂ : Link4D (scaleBox4D r (cube4 M)) → G),
      (∀ e : Link4D (scaleBox4D r (cube4 M)),
        torusInfDist M (z i) (coarseProjSite r e.1) ≤ R → U₁ e = U₂ e) → F i U₁ = F i U₂)
    (t : Fin 4 → ℝ) :
    fineSourceGenZ G s β₀ M r F t =
      jointTrajExpect G s aSeq β₀ (cube4 M) r
        (fun p ↦ Real.exp (∑ i : Fin 4,
          pyrSourceCGF G s aSeq β₀ M r R (z i) (F i) (t i) p.1 p.2)) := by
  have hfub := jointTrajExpect_fubini_laws G hs aSeq β₀ (cube4 M) r
  let E_top : (Link4D (scaleBox4D r (cube4 M)) → G) → ℝ :=
    fun U ↦ Real.exp (∑ i : Fin 4, t i * F i U)
  have hEtop_cont : Continuous E_top :=
    Real.continuous_exp.comp
      (continuous_finsetSum Finset.univ fun i _ ↦ continuous_const.mul (hF_cont i))
  unfold fineSourceGenZ
  rw [← hfub.2.2.1 hEtop_cont,
    hfub.1 (Ψ := fun p ↦ E_top (trajTopConfig p.1 p.2))
      (hEtop_cont.comp (continuous_joint_trajTopConfig G))]
  have hcgf_cont : Continuous (fun p : JointTrajCfg G (cube4 M) r ↦
      Real.exp (∑ i : Fin 4, pyrSourceCGF G s aSeq β₀ M r R (z i) (F i) (t i) p.1 p.2)) :=
    Real.continuous_exp.comp (continuous_finsetSum Finset.univ fun i _ ↦
      (pyrSourceCGF_zero_and_collar_congr G hs aSeq β₀ (z i) (hF_cont i)).2.1 (t i))
  rw [hfub.1 hcgf_cont]
  congr 1
  funext V
  have hexp_prod : E_top = fun U ↦ ∏ i : Fin 4, Real.exp (t i * F i U) := by
    funext U; dsimp only [E_top]; exact Real.exp_sum Finset.univ (fun i ↦ t i * F i U)
  have hsep' : ∀ i j : Fin 4, i ≠ j → R + R + 3 ≤ torusInfDist M (z i) (z j) := by
    intro i j hij; have h := hsep i j hij; omega
  have hexp_i_cont : ∀ i : Fin 4,
      Continuous (fun U : Link4D (scaleBox4D r (cube4 M)) → G ↦ Real.exp (t i * F i U)) :=
    fun i ↦ Real.continuous_exp.comp (continuous_const.mul (hF_cont i))
  have hexp_i_loc : ∀ (i : Fin 4) (U₁ U₂ : Link4D (scaleBox4D r (cube4 M)) → G),
      (∀ e : Link4D (scaleBox4D r (cube4 M)),
        torusInfDist M (z i) (coarseProjSite r e.1) ≤ R → U₁ e = U₂ e) →
      Real.exp (t i * F i U₁) = Real.exp (t i * F i U₂) :=
    fun i U₁ U₂ hU ↦ by rw [hF_loc i U₁ U₂ hU]
  rw [iterTrajExpect_top_eq_iterCondExpect G hs aSeq β₀ (cube4 M) r hEtop_cont V,
    hexp_prod,
    iterCondExpect_disjoint_pyramids_prod_eq G hs aSeq β₀ (k := 4) z (fun _ ↦ R)
      hsep' (fun i U ↦ Real.exp (t i * F i U)) hexp_i_cont hexp_i_loc V]
  congr 1
  funext ω
  rw [Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  unfold pyrSourceCGF
  exact (Real.exp_log (pyrCondExpect_exp_pos G hs aSeq β₀ M r R (z i) (hF_cont i) (t i) V ω)).symm

/-- **USCC1a.2 (`hasDerivAt_pyrSourceCGF_zero`):**
    Exact parametric Fréchet/source derivative of `pyrSourceCGF` at arbitrary `τ₀ : ℝ` and at
    `τ₀ = 0` (`∂_{τ}|_{τ=0} pyrSourceCGF = pyrCondExpect G s aSeq β₀ M r R z F_i V ω`). -/
theorem hasDerivAt_pyrSourceCGF_zero
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (M r R : ℕ) [NeZero M] (z : Site4D (cube4 M))
    {F_i : (Link4D (scaleBox4D r (cube4 M)) → G) → ℝ} (hF_cont : Continuous F_i)
    (V : Link4D (cube4 M) → G) (ω : TrajLink4D (cube4 M) r → G) :
    (∀ τ₀ : ℝ,
      HasDerivAt (fun τ : ℝ ↦ pyrSourceCGF G s aSeq β₀ M r R z F_i τ V ω)
        (pyrCondExpect G s aSeq β₀ M r R z (fun U ↦ Real.exp (τ₀ * F_i U) * F_i U) V ω /
          pyrCondExpect G s aSeq β₀ M r R z (fun U ↦ Real.exp (τ₀ * F_i U)) V ω) τ₀) ∧
    HasDerivAt (fun τ : ℝ ↦ pyrSourceCGF G s aSeq β₀ M r R z F_i τ V ω)
      (pyrCondExpect G s aSeq β₀ M r R z F_i V ω) 0 := by
  have : IsProbabilityMeasure (pyrLinkHaar G M r R z) := by unfold pyrLinkHaar; infer_instance
  let μ_in := pyrLinkHaar G M r R z
  let hpatch : Continuous (fun u_in : Subtype (pyrLinkPred M r R z) → G ↦
      patchPyrTraj M r R z u_in ω) :=
    (continuous_patchPyrTraj_pair G M r R z).comp
      ((continuous_const : Continuous fun _ : Subtype (pyrLinkPred M r R z) → G ↦ ω).prodMk
        continuous_id)
  let w_in : (Subtype (pyrLinkPred M r R z) → G) → ℝ :=
    fun u_in ↦ iterTrajBoltzmann G s aSeq β₀ (cube4 M) r V (patchPyrTraj M r R z u_in ω)
  let f_in : (Subtype (pyrLinkPred M r R z) → G) → ℝ :=
    fun u_in ↦ F_i (trajTopConfig V (patchPyrTraj M r R z u_in ω))
  have hw_cont : Continuous w_in :=
    (continuous_iterTrajBoltzmann G hs aSeq β₀ (cube4 M) r V).comp hpatch
  have hf_cont : Continuous f_in :=
    hF_cont.comp ((continuous_trajTopConfig G V).comp hpatch)
  obtain ⟨Cw, hCw⟩ := (isCompact_range hw_cont.abs).bddAbove
  obtain ⟨Cf, hCf⟩ := (isCompact_range hf_cont.abs).bddAbove
  have hgen : ∀ τ₀ : ℝ,
      HasDerivAt (fun τ : ℝ ↦ pyrSourceCGF G s aSeq β₀ M r R z F_i τ V ω)
        (pyrCondExpect G s aSeq β₀ M r R z (fun U ↦ Real.exp (τ₀ * F_i U) * F_i U) V ω /
          pyrCondExpect G s aSeq β₀ M r R z (fun U ↦ Real.exp (τ₀ * F_i U)) V ω) τ₀ := by
    intro τ₀
    let B_dom : ℝ := max Cw 0 * Real.exp ((|τ₀| + 1) * max Cf 0) * max Cf 0
    have hnum_d : HasDerivAt
        (fun τ : ℝ ↦ ∫ u_in, w_in u_in * Real.exp (τ * f_in u_in) ∂μ_in)
        (∫ u_in, w_in u_in * (Real.exp (τ₀ * f_in u_in) * f_in u_in) ∂μ_in) τ₀ := by
      refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F := fun τ u_in ↦ w_in u_in * Real.exp (τ * f_in u_in))
        (F' := fun τ u_in ↦ w_in u_in * (Real.exp (τ * f_in u_in) * f_in u_in))
        (Metric.ball_mem_nhds τ₀ one_pos)
        ?_ ?_ ?_ ?_ (integrable_const (μ := μ_in) B_dom) ?_).2
      · exact Eventually.of_forall fun τ ↦
          (hw_cont.mul (Real.continuous_exp.comp
            (continuous_const.mul hf_cont))).aestronglyMeasurable
      · exact (hw_cont.mul (Real.continuous_exp.comp
          (continuous_const.mul hf_cont))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      · exact (hw_cont.mul ((Real.continuous_exp.comp
          (continuous_const.mul hf_cont)).mul hf_cont)).aestronglyMeasurable
      · refine Eventually.of_forall fun u_in τ hτ ↦ ?_
        rw [Metric.mem_ball, Real.dist_eq] at hτ
        have hτ_abs : |τ| ≤ |τ₀| + 1 := by linarith [abs_sub_abs_le_abs_sub τ τ₀]
        have bw : |w_in u_in| ≤ max Cw 0 :=
          (hCw (Set.mem_range_self u_in)).trans (le_max_left _ 0)
        have bf : |f_in u_in| ≤ max Cf 0 :=
          (hCf (Set.mem_range_self u_in)).trans (le_max_left _ 0)
        have hexp_le : Real.exp (τ * f_in u_in) ≤ Real.exp ((|τ₀| + 1) * max Cf 0) := by
          refine Real.exp_le_exp.mpr ?_
          calc τ * f_in u_in ≤ |τ * f_in u_in| := le_abs_self _
            _ = |τ| * |f_in u_in| := abs_mul τ _
            _ ≤ (|τ₀| + 1) * max Cf 0 := mul_le_mul hτ_abs bf (abs_nonneg _) (by positivity)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        dsimp only [B_dom]
        calc |w_in u_in| * (Real.exp (τ * f_in u_in) * |f_in u_in|)
            = (|w_in u_in| * Real.exp (τ * f_in u_in)) * |f_in u_in| := by ring
          _ ≤ (max Cw 0 * Real.exp ((|τ₀| + 1) * max Cf 0)) * max Cf 0 :=
              mul_le_mul (mul_le_mul bw hexp_le (Real.exp_pos _).le (le_max_right _ 0))
                bf (abs_nonneg _) (by positivity)
      · refine Eventually.of_forall fun u_in τ _ ↦ ?_
        have hd_in : HasDerivAt (fun s_t : ℝ ↦ s_t * f_in u_in) (f_in u_in) τ := by
          simpa using (hasDerivAt_id τ).mul_const (f_in u_in)
        have hexp_d := ((Real.hasDerivAt_exp _).comp τ hd_in).const_mul (w_in u_in)
        exact hexp_d
    have hcond_d : HasDerivAt
        (fun τ : ℝ ↦ pyrCondExpect G s aSeq β₀ M r R z (fun U ↦ Real.exp (τ * F_i U)) V ω)
        (pyrCondExpect G s aSeq β₀ M r R z (fun U ↦ Real.exp (τ₀ * F_i U) * F_i U) V ω) τ₀ :=
      hnum_d.div_const (pyrCondPartition G s aSeq β₀ M r R z V ω)
    exact hcond_d.log (pyrCondExpect_exp_pos G hs aSeq β₀ M r R z hF_cont τ₀ V ω).ne'
  refine ⟨hgen, ?_⟩
  refine (hgen 0).congr_deriv ?_
  have hexp0_mul : (fun U : Link4D (scaleBox4D r (cube4 M)) → G ↦
      Real.exp (0 * F_i U) * F_i U) = F_i := by funext U; simp
  have hexp0 : (fun U : Link4D (scaleBox4D r (cube4 M)) → G ↦ Real.exp (0 * F_i U)) =
      fun _ ↦ 1 := by funext U; simp
  rw [hexp0_mul, hexp0]
  have hZ_ne := (pyrCondPartition_pos G hs aSeq β₀ M r R z V ω).ne'
  have hcond1 : pyrCondExpect G s aSeq β₀ M r R z (fun _ ↦ 1) V ω = 1 := by
    unfold pyrCondExpect pyrCondPartition
    simp only [mul_one]
    exact div_self hZ_ne
  rw [hcond1, div_one]

/-- Single downward 2-loop coupling map `β ↦ β - c₁ log 2 - (c₂ log 2) / β`. -/
def twoLoopFlowStep (c₁ c₂ β : ℝ) : ℝ :=
  β - c₁ * Real.log 2 - c₂ * Real.log 2 / β

/-- Iterated `r`-step downward 2-loop coupling trajectory starting from `β₀`. -/
def twoLoopFlowIter (c₁ c₂ : ℝ) : ℕ → ℝ → ℝ
  | 0, β => β
  | k + 1, β => twoLoopFlowStep c₁ c₂ (twoLoopFlowIter c₁ c₂ k β)

/-- **USCC1b (`hasDerivAt_twoLoopFlowIter_and_cdj_jacobian_bound`):**
    Collins–Duncan–Joglekar (1977) 1-loop trace-anomaly Jacobian cancellation:
    1. Because `-c₁ log 2` is constant in `β`, `∂(twoLoopFlowStep c₁ c₂ β)/∂β = 1 + c₂ log 2 / β²`
       for every `β ≠ 0` — **independent of `c₁`** (`zero` `O(1 / β)` 1-loop anomalous dimension);
    2. Across `r` steps (`∀ j < r, β_j ≠ 0`),
       `∂(twoLoopFlowIter c₁ c₂ r β₀)/∂β₀ = ∏ j ∈ range r, (1 + c₂ log 2 / β_j²)`;
    3. Along `faithfulTwoLoopBetaSchedule F β_sc₁ δβ_sc₁`, any 2-loop + higher-order step error
       `ε_cdj m j = c₂_eff * log 2 / β_{s₁+j}² + ρ_2loop m j` (`|ρ_2loop m j| ≤ C_rem / β_{s₁+j}²`)
       satisfies `|ε_cdj m j| ≤ (|c₂_eff| * log 2 + C_rem) / β_{s₁+j}²`, discharging `hε_jac` of
       `UCPB4b`! -/
theorem hasDerivAt_twoLoopFlowIter_and_cdj_jacobian_bound :
    (∀ (c₁ c₂ β : ℝ), β ≠ 0 →
      HasDerivAt (twoLoopFlowStep c₁ c₂) (1 + c₂ * Real.log 2 / β ^ 2) β) ∧
    (∀ (c₁ c₂ : ℝ) (r : ℕ) (β₀ : ℝ),
      (∀ j < r, twoLoopFlowIter c₁ c₂ j β₀ ≠ 0) →
      HasDerivAt (twoLoopFlowIter c₁ c₂ r)
        (∏ j ∈ Finset.range r,
          (1 + c₂ * Real.log 2 / (twoLoopFlowIter c₁ c₂ j β₀) ^ 2)) β₀) ∧
    (∀ {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d)
      (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ) (s₁ : ℕ) (c₂_eff C_rem : ℝ) (_hC_rem : 0 ≤ C_rem)
      (ρ_2loop : ℕ → ℕ → ℝ),
      (∀ m j : ℕ, j < m - s₁ →
        |ρ_2loop m j| ≤ C_rem / (faithfulTwoLoopBetaSchedule F β_sc₁ δβ_sc₁ (s₁ + j)) ^ 2) →
      ∀ m j : ℕ, j < m - s₁ →
        |c₂_eff * Real.log 2 / (faithfulTwoLoopBetaSchedule F β_sc₁ δβ_sc₁ (s₁ + j)) ^ 2 +
            ρ_2loop m j| ≤
          (|c₂_eff| * Real.log 2 + C_rem) /
            (faithfulTwoLoopBetaSchedule F β_sc₁ δβ_sc₁ (s₁ + j)) ^ 2) := by
  have hstep : ∀ (c₁ c₂ β : ℝ), β ≠ 0 →
      HasDerivAt (twoLoopFlowStep c₁ c₂) (1 + c₂ * Real.log 2 / β ^ 2) β := by
    intro c₁ c₂ β hβ
    have hfn : twoLoopFlowStep c₁ c₂ =
        fun x : ℝ ↦ (x - c₁ * Real.log 2) - (c₂ * Real.log 2) * x⁻¹ := by
      funext x; unfold twoLoopFlowStep; ring
    rw [hfn]
    have hd1 : HasDerivAt (fun x : ℝ ↦ x - c₁ * Real.log 2) 1 β :=
      (hasDerivAt_id β).sub_const (c₁ * Real.log 2)
    have hd2 : HasDerivAt (fun x : ℝ ↦ (c₂ * Real.log 2) * x⁻¹)
        ((c₂ * Real.log 2) * (-(β ^ 2)⁻¹)) β :=
      (hasDerivAt_inv hβ).const_mul (c₂ * Real.log 2)
    refine (hd1.sub hd2).congr_deriv ?_
    ring
  have hiter : ∀ (c₁ c₂ : ℝ) (r : ℕ) (β₀ : ℝ),
      (∀ j < r, twoLoopFlowIter c₁ c₂ j β₀ ≠ 0) →
      HasDerivAt (twoLoopFlowIter c₁ c₂ r)
        (∏ j ∈ Finset.range r,
          (1 + c₂ * Real.log 2 / (twoLoopFlowIter c₁ c₂ j β₀) ^ 2)) β₀ := by
    intro c₁ c₂ r
    induction r with
    | zero =>
      intro β₀ _
      simp only [twoLoopFlowIter, Finset.range_zero, Finset.prod_empty]
      exact hasDerivAt_id β₀
    | succ k ih =>
      intro β₀ hne
      have hk := ih β₀ (fun j hj ↦ hne j (Nat.lt_succ_of_lt hj))
      have htop := hstep c₁ c₂ (twoLoopFlowIter c₁ c₂ k β₀) (hne k (Nat.lt_succ_self k))
      have hcomp := htop.comp β₀ hk
      have hfn : twoLoopFlowIter c₁ c₂ (k + 1) =
          twoLoopFlowStep c₁ c₂ ∘ twoLoopFlowIter c₁ c₂ k := rfl
      rw [hfn, Finset.prod_range_succ, mul_comm]
      exact hcomp
  refine ⟨hstep, hiter, ?_⟩
  intro G _ _ d F β_sc₁ δβ_sc₁ s₁ c₂_eff C_rem _ ρ_2loop hρ m j hj
  set B := (faithfulTwoLoopBetaSchedule F β_sc₁ δβ_sc₁ (s₁ + j)) ^ 2
  have hB_nn : 0 ≤ B := sq_nonneg _
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1 : |c₂_eff * Real.log 2 / B| = |c₂_eff| * Real.log 2 / B := by
    rw [abs_div, abs_mul, abs_of_pos hlog2_pos, abs_of_nonneg hB_nn]
  calc |c₂_eff * Real.log 2 / B + ρ_2loop m j|
      ≤ |c₂_eff * Real.log 2 / B| + |ρ_2loop m j| := abs_add_le _ _
    _ ≤ |c₂_eff| * Real.log 2 / B + C_rem / B := by
        rw [h1]; exact add_le_add le_rfl (hρ m j hj)
    _ = (|c₂_eff| * Real.log 2 + C_rem) / B := (add_div _ _ _).symm

/-! ## Part 2 (`USCC2`): `M_c⁴`-Free Mandatory-Cover Coarse-Octave Density & Cumulant Transfer -/

/-- Coarse-octave expectation under `dressedBoltzmann4D s β_eff c_rect (localPatchAction4D Φ_loc)`
    on `Link4D Nc → G`. -/
def dressedCoarseExpect (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β_eff c_rect : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    {r₀ : ℕ} (Φ_loc : (PatchLinkIdx r₀ → G) → ℝ)
    (Ψ : (Link4D Nc → G) → ℝ) : ℝ :=
  (∫ V : Link4D Nc → G,
      dressedBoltzmann4D s β_eff c_rect (localPatchAction4D Φ_loc) V * Ψ V ∂(linkHaar4D G Nc)) /
    dressedPartition4D G s β_eff c_rect Nc (localPatchAction4D Φ_loc)

/-- Connected 4-point coarse cumulant under `dressedCoarseExpect`. -/
def dressedCoarseCumulant4 (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β_eff c_rect : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    {r₀ : ℕ} (Φ_loc : (PatchLinkIdx r₀ → G) → ℝ)
    (Φ : Fin 4 → (Link4D Nc → G) → ℝ) : ℝ :=
  dressedCoarseExpect G s β_eff c_rect Nc Φ_loc (fun V ↦ ∏ i : Fin 4, Φ i V) -
    dressedCoarseExpect G s β_eff c_rect Nc Φ_loc (fun V ↦ Φ 0 V * Φ 1 V) *
      dressedCoarseExpect G s β_eff c_rect Nc Φ_loc (fun V ↦ Φ 2 V * Φ 3 V) -
    dressedCoarseExpect G s β_eff c_rect Nc Φ_loc (fun V ↦ Φ 0 V * Φ 2 V) *
      dressedCoarseExpect G s β_eff c_rect Nc Φ_loc (fun V ↦ Φ 1 V * Φ 3 V) -
    dressedCoarseExpect G s β_eff c_rect Nc Φ_loc (fun V ↦ Φ 0 V * Φ 3 V) *
      dressedCoarseExpect G s β_eff c_rect Nc Φ_loc (fun V ↦ Φ 1 V * Φ 2 V)

lemma continuous_dressedBoltzmann4D_local
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs : Continuous s) (β c_rect : ℝ)
    {K_poly : (Link4D N → G) → ℝ} (hK : Continuous K_poly) :
    Continuous (dressedBoltzmann4D (N := N) s β c_rect K_poly) := by
  let ca : ∀ e : Link4D N, Continuous (fun U : Link4D N → G ↦ U e) := fun e ↦ continuous_apply e
  refine (continuous_wilsonBoltzmann4D G hs β).mul
    (Real.continuous_exp.comp
      ((continuous_const.mul ?_).add hK))
  have heq : symanzikRectAction4D (N := N) s =
      fun U ↦ ∑ r : Rect1x2_4D N, s (rect1x2Holonomy4D U r.1 r.2.1.1 r.2.1.2) :=
    funext (symanzikRectAction4D_eq_sum_rect1x2 s)
  rw [heq]
  refine continuous_finsetSum _ fun r _ ↦ hs.comp ?_
  unfold rect1x2Holonomy4D; dsimp only
  exact ((((((ca _).mul (ca _)).mul (ca _)).mul (ca _).inv).mul (ca _).inv).mul (ca _).inv)

lemma dressedPartition4D_pos_local
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs : Continuous s) (β c_rect : ℝ)
    {K_poly : (Link4D N → G) → ℝ} (hK : Continuous K_poly) :
    0 < dressedPartition4D G s β c_rect N K_poly := by
  have : IsProbabilityMeasure (linkHaar4D G N) := by unfold linkHaar4D; infer_instance
  have hB_cont := continuous_dressedBoltzmann4D_local G (N := N) hs β c_rect hK
  obtain ⟨u₀, _, hu₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hB_cont.continuousOn
  have hu₀_pos : 0 < dressedBoltzmann4D s β c_rect K_poly u₀ :=
    mul_pos (Real.exp_pos _) (Real.exp_pos _)
  unfold dressedPartition4D
  have hmono : (∫ _ : Link4D N → G, dressedBoltzmann4D s β c_rect K_poly u₀ ∂(linkHaar4D G N)) ≤
      ∫ U, dressedBoltzmann4D s β c_rect K_poly U ∂(linkHaar4D G N) :=
    integral_mono (integrable_const _) (integrable_continuous_linkHaar4D G hB_cont)
      fun U ↦ hu₀ (Set.mem_univ U)
  rw [integral_const, probReal_univ, one_smul] at hmono
  exact lt_of_lt_of_le hu₀_pos hmono

/-- **USCC2a (`coupledCoarseDensity_expect_and_cumulant4_transfer_le`):**
    **`M_c⁴`-Free Mandatory-Cover Coarse-Octave Density & Cumulant Transfer** (`#168` Conclusion 1
    & `Reading Log §53.11`):
    Whenever `iterStapledBoltzmann4D G s aSeq β₀ Nc r` decomposes as a Mandatory-Cover coupled
    `L¹` density
      `z_vac * dressedBoltzmann4D s β_eff c_rect (localPatchAction4D Φ_loc + R_wrap) + E_lf`
    with `0 < z_vac`, `|R_wrap V| ≤ η_wrap` (`0 ≤ η_wrap`), and
    `∫ |E_lf| ≤ η_l1 * (z_vac * Z_wrap)` (`0 ≤ η_l1 ≤ 1 / 2`), and `Φ_loc` is continuous of
    **arbitrary amplitude**:
    1. Every bounded continuous coarse observable `|Ψ V| ≤ M_Ψ` (`0 ≤ M_Ψ`) satisfies
       `|iterCoarseExpect ... Ψ - dressedCoarseExpect ... Ψ| ≤
         (2 * exp η_wrap * (exp η_wrap - 1) + 4 * η_l1) * M_Ψ`;
    2. Every 4-tuple `Φ` with `|Φ i V| ≤ B_obs` (`0 ≤ B_obs`) satisfies
       `|iterCoarseCumulant4 ... Φ - dressedCoarseCumulant4 ... Φ| ≤
         7 * (2 * exp η_wrap * (exp η_wrap - 1) + 4 * η_l1) * B_obs ^ 4`
       — with **zero `|Site4D Nc|` (`M_c⁴`) factor** and **zero `B_Φ` oscillation dependence**! -/
theorem coupledCoarseDensity_expect_and_cumulant4_transfer_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ β_eff c_rect : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r r₀ : ℕ)
    {Φ_loc : (PatchLinkIdx r₀ → G) → ℝ} (hΦ_loc_cont : Continuous Φ_loc)
    {R_wrap E_lf : (Link4D Nc → G) → ℝ}
    (hR_cont : Continuous R_wrap) (hE_cont : Continuous E_lf)
    {z_vac η_wrap η_l1 : ℝ} (hz_pos : 0 < z_vac)
    (hwrap_nn : 0 ≤ η_wrap) (_hl1_nn : 0 ≤ η_l1) (hl1_half : η_l1 ≤ 1 / 2)
    (hdens : ∀ V : Link4D Nc → G,
      iterStapledBoltzmann4D G s aSeq β₀ Nc r V =
        z_vac * dressedBoltzmann4D s β_eff c_rect
          (fun V' ↦ localPatchAction4D Φ_loc V' + R_wrap V') V + E_lf V)
    (hR_bd : ∀ V : Link4D Nc → G, |R_wrap V| ≤ η_wrap)
    (hE_l1 : (∫ V, |E_lf V| ∂(linkHaar4D G Nc)) ≤
      η_l1 * (z_vac * dressedPartition4D G s β_eff c_rect Nc
        (fun V' ↦ localPatchAction4D Φ_loc V' + R_wrap V'))) :
    let ε_tr := 2 * Real.exp η_wrap * (Real.exp η_wrap - 1) + 4 * η_l1
    (∀ {Ψ : (Link4D Nc → G) → ℝ} {M_Ψ : ℝ},
      Continuous Ψ → 0 ≤ M_Ψ → (∀ V : Link4D Nc → G, |Ψ V| ≤ M_Ψ) →
      |iterCoarseExpect G s aSeq β₀ Nc r Ψ -
          dressedCoarseExpect G s β_eff c_rect Nc Φ_loc Ψ| ≤ ε_tr * M_Ψ) ∧
    (∀ {Φ : Fin 4 → (Link4D Nc → G) → ℝ} {B_obs : ℝ},
      (∀ i : Fin 4, Continuous (Φ i)) → 0 ≤ B_obs →
      (∀ (i : Fin 4) (V : Link4D Nc → G), |Φ i V| ≤ B_obs) →
      |iterCoarseCumulant4 G s aSeq β₀ Nc r Φ -
          dressedCoarseCumulant4 G s β_eff c_rect Nc Φ_loc Φ| ≤
        7 * ε_tr * B_obs ^ 4) := by
  intro ε_tr
  have : IsProbabilityMeasure (linkHaar4D G Nc) := by unfold linkHaar4D; infer_instance
  let K_d : (Link4D Nc → G) → ℝ := localPatchAction4D Φ_loc
  let K_w : (Link4D Nc → G) → ℝ := fun V ↦ localPatchAction4D Φ_loc V + R_wrap V
  have hKd_cont : Continuous K_d := continuous_localPatchAction4D hΦ_loc_cont
  have hKw_cont : Continuous K_w := hKd_cont.add hR_cont
  let W_d := dressedBoltzmann4D s β_eff c_rect K_d
  let W_w := dressedBoltzmann4D s β_eff c_rect K_w
  have hWd_cont : Continuous W_d := continuous_dressedBoltzmann4D_local G hs β_eff c_rect hKd_cont
  have hWw_cont : Continuous W_w := continuous_dressedBoltzmann4D_local G hs β_eff c_rect hKw_cont
  set Z_d := dressedPartition4D G s β_eff c_rect Nc K_d
  set Z_w := dressedPartition4D G s β_eff c_rect Nc K_w
  have hZd_pos : 0 < Z_d := dressedPartition4D_pos_local G hs β_eff c_rect hKd_cont
  have hZw_pos : 0 < Z_w := dressedPartition4D_pos_local G hs β_eff c_rect hKw_cont
  set Z_ex := wilsonPartition4D G s β₀ (scaleBox4D r Nc)
  have hZex_pos : 0 < Z_ex := wilsonPartition4D_pos G hs β₀ (scaleBox4D r Nc)
  have hZex_eq_int : Z_ex = ∫ V, iterStapledBoltzmann4D G s aSeq β₀ Nc r V ∂(linkHaar4D G Nc) :=
    (iterStapledBoltzmann4D_partition_eq G hs aSeq β₀ Nc r).symm
  have hZex_split : Z_ex = z_vac * Z_w + ∫ V, E_lf V ∂(linkHaar4D G Nc) := by
    rw [hZex_eq_int]
    have hpt : (fun V ↦ iterStapledBoltzmann4D G s aSeq β₀ Nc r V) =
        fun V ↦ z_vac * W_w V + E_lf V := by
      funext V; exact hdens V
    rw [hpt, integral_add (f := fun V ↦ z_vac * W_w V) (g := E_lf)
      (integrable_continuous_linkHaar4D G (continuous_const.mul hWw_cont))
      (integrable_continuous_linkHaar4D G hE_cont), integral_const_mul]
    rfl
  have hIE_abs : |∫ V, E_lf V ∂(linkHaar4D G Nc)| ≤ η_l1 * (z_vac * Z_w) :=
    abs_integral_le_integral_abs.trans hE_l1
  have hZex_ge : (1 / 2 : ℝ) * (z_vac * Z_w) ≤ Z_ex := by
    have h1 := (abs_le.mp hIE_abs).1
    nlinarith [hZex_split, mul_pos hz_pos hZw_pos]
  have hexp_sub_nn : 0 ≤ Real.exp η_wrap - 1 := by linarith [Real.one_le_exp hwrap_nn]
  have hexp_sym : 1 - Real.exp (-η_wrap) ≤ Real.exp η_wrap - 1 := by
    have hid : (Real.exp η_wrap - 1) - (1 - Real.exp (-η_wrap)) =
        Real.exp (-η_wrap) * (Real.exp η_wrap - 1) ^ 2 := by
      rw [Real.exp_neg]; field_simp [(Real.exp_pos η_wrap).ne']
    have hnn : 0 ≤ Real.exp (-η_wrap) * (Real.exp η_wrap - 1) ^ 2 := by positivity
    linarith
  have hWw_sandwich : ∀ V : Link4D Nc → G,
      Real.exp (-η_wrap) * W_d V ≤ W_w V ∧
      W_w V ≤ Real.exp η_wrap * W_d V ∧
      |W_w V - W_d V| ≤ (Real.exp η_wrap - 1) * W_d V := by
    intro V
    have hWd_pos : 0 < W_d V := mul_pos (Real.exp_pos _) (Real.exp_pos _)
    have hfac : W_w V = Real.exp (R_wrap V) * W_d V := by
      dsimp only [W_w, W_d, K_w, K_d]
      unfold dressedBoltzmann4D symanzikPolymerTilt
      rw [show c_rect * symanzikRectAction4D s V + (localPatchAction4D Φ_loc V + R_wrap V) =
        R_wrap V + (c_rect * symanzikRectAction4D s V + localPatchAction4D Φ_loc V) by ring,
        Real.exp_add]
      ring
    have hbd := abs_le.mp (hR_bd V)
    have hlo : Real.exp (-η_wrap) * W_d V ≤ W_w V := by
      rw [hfac]; exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hbd.1) hWd_pos.le
    have hhi : W_w V ≤ Real.exp η_wrap * W_d V := by
      rw [hfac]; exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hbd.2) hWd_pos.le
    refine ⟨hlo, hhi, abs_sub_le_iff.mpr ⟨by linarith, ?_⟩⟩
    have hm := mul_le_mul_of_nonneg_right hexp_sym hWd_pos.le
    linarith
  have hZw_ge : Real.exp (-η_wrap) * Z_d ≤ Z_w := by
    unfold Z_w Z_d dressedPartition4D
    rw [← integral_const_mul]
    exact integral_mono ((integrable_continuous_linkHaar4D G hWd_cont).const_mul _)
      (integrable_continuous_linkHaar4D G hWw_cont) fun V ↦ (hWw_sandwich V).1
  have hZd_div_Zw : Z_d / Z_w ≤ Real.exp η_wrap := by
    rw [div_le_iff₀ hZw_pos]
    calc Z_d = Real.exp η_wrap * (Real.exp (-η_wrap) * Z_d) := by
          rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      _ ≤ Real.exp η_wrap * Z_w := mul_le_mul_of_nonneg_left hZw_ge (Real.exp_pos _).le
  have hZw_sub_Zd : |Z_w - Z_d| ≤ (Real.exp η_wrap - 1) * Z_d := by
    have hrew : Z_w - Z_d = ∫ V, (W_w V - W_d V) ∂(linkHaar4D G Nc) :=
      (integral_sub (integrable_continuous_linkHaar4D G hWw_cont)
        (integrable_continuous_linkHaar4D G hWd_cont)).symm
    rw [hrew]
    calc |∫ V, (W_w V - W_d V) ∂(linkHaar4D G Nc)|
        ≤ ∫ V, |W_w V - W_d V| ∂(linkHaar4D G Nc) := abs_integral_le_integral_abs
      _ ≤ ∫ V, (Real.exp η_wrap - 1) * W_d V ∂(linkHaar4D G Nc) :=
          integral_mono (integrable_continuous_linkHaar4D G (hWw_cont.sub hWd_cont).abs)
            ((integrable_continuous_linkHaar4D G hWd_cont).const_mul _)
            fun V ↦ (hWw_sandwich V).2.2
      _ = (Real.exp η_wrap - 1) * Z_d := integral_const_mul _ _
  have hexpect_bound : ∀ {Ψ : (Link4D Nc → G) → ℝ} {M_Ψ : ℝ},
      Continuous Ψ → 0 ≤ M_Ψ → (∀ V : Link4D Nc → G, |Ψ V| ≤ M_Ψ) →
      |iterCoarseExpect G s aSeq β₀ Nc r Ψ -
          dressedCoarseExpect G s β_eff c_rect Nc Φ_loc Ψ| ≤ ε_tr * M_Ψ := by
    intro Ψ M_Ψ hΨ hMΨ_nn hΨ_bd
    set N_w := ∫ V, W_w V * Ψ V ∂(linkHaar4D G Nc)
    set N_d := ∫ V, W_d V * Ψ V ∂(linkHaar4D G Nc)
    set E_w := N_w / Z_w
    set E_d := dressedCoarseExpect G s β_eff c_rect Nc Φ_loc Ψ
    have hNw_le : |N_w| ≤ M_Ψ * Z_w := by
      calc |N_w| ≤ ∫ V, |W_w V * Ψ V| ∂(linkHaar4D G Nc) := abs_integral_le_integral_abs
        _ ≤ ∫ V, M_Ψ * W_w V ∂(linkHaar4D G Nc) :=
            integral_mono (integrable_continuous_linkHaar4D G (hWw_cont.mul hΨ).abs)
              ((integrable_continuous_linkHaar4D G hWw_cont).const_mul _) fun V ↦ by
                have hw_pos : 0 < W_w V := mul_pos (Real.exp_pos _) (Real.exp_pos _)
                rw [abs_mul, abs_of_pos hw_pos, mul_comm]
                exact mul_le_mul_of_nonneg_right (hΨ_bd V) hw_pos.le
        _ = M_Ψ * Z_w := integral_const_mul _ _
    have hEw_abs : |E_w| ≤ M_Ψ := by
      dsimp only [E_w]
      rw [abs_div, abs_of_pos hZw_pos, div_le_iff₀ hZw_pos]
      exact hNw_le
    have hNd_le : |N_d| ≤ M_Ψ * Z_d := by
      calc |N_d| ≤ ∫ V, |W_d V * Ψ V| ∂(linkHaar4D G Nc) := abs_integral_le_integral_abs
        _ ≤ ∫ V, M_Ψ * W_d V ∂(linkHaar4D G Nc) :=
            integral_mono (integrable_continuous_linkHaar4D G (hWd_cont.mul hΨ).abs)
              ((integrable_continuous_linkHaar4D G hWd_cont).const_mul _) fun V ↦ by
                have hw_pos : 0 < W_d V := mul_pos (Real.exp_pos _) (Real.exp_pos _)
                rw [abs_mul, abs_of_pos hw_pos, mul_comm]
                exact mul_le_mul_of_nonneg_right (hΨ_bd V) hw_pos.le
        _ = M_Ψ * Z_d := integral_const_mul _ _
    have hEd_abs : |E_d| ≤ M_Ψ := by
      unfold E_d dressedCoarseExpect
      rw [abs_div, abs_of_pos hZd_pos, div_le_iff₀ hZd_pos]
      exact hNd_le
    -- Step 1: `|iterCoarseExpect ... Ψ - E_w| ≤ 4 * η_l1 * M_Ψ`:
    set I_EΨ := ∫ V, E_lf V * Ψ V ∂(linkHaar4D G Nc)
    have hIEΨ_abs : |I_EΨ| ≤ M_Ψ * (η_l1 * (z_vac * Z_w)) := by
      have h1 : |I_EΨ| ≤ M_Ψ * ∫ V, |E_lf V| ∂(linkHaar4D G Nc) := by
        calc |I_EΨ| ≤ ∫ V, |E_lf V * Ψ V| ∂(linkHaar4D G Nc) := abs_integral_le_integral_abs
          _ ≤ ∫ V, M_Ψ * |E_lf V| ∂(linkHaar4D G Nc) :=
              integral_mono (integrable_continuous_linkHaar4D G (hE_cont.mul hΨ).abs)
                ((integrable_continuous_linkHaar4D G hE_cont.abs).const_mul _) fun V ↦ by
                  rw [abs_mul, mul_comm]
                  exact mul_le_mul_of_nonneg_right (hΨ_bd V) (abs_nonneg _)
          _ = M_Ψ * ∫ V, |E_lf V| ∂(linkHaar4D G Nc) := integral_const_mul _ _
      exact h1.trans (mul_le_mul_of_nonneg_left hE_l1 hMΨ_nn)
    have hN_ex_split : (∫ V, iterStapledBoltzmann4D G s aSeq β₀ Nc r V * Ψ V ∂(linkHaar4D G Nc)) =
        z_vac * N_w + I_EΨ := by
      have hpt : (fun V ↦ iterStapledBoltzmann4D G s aSeq β₀ Nc r V * Ψ V) =
          fun V ↦ z_vac * (W_w V * Ψ V) + E_lf V * Ψ V := by
        funext V; rw [hdens V]; ring
      rw [hpt, integral_add (f := fun V ↦ z_vac * (W_w V * Ψ V)) (g := fun V ↦ E_lf V * Ψ V)
        (integrable_continuous_linkHaar4D G (continuous_const.mul (hWw_cont.mul hΨ)))
        (integrable_continuous_linkHaar4D G (hE_cont.mul hΨ)), integral_const_mul]
    have hstep1 : |iterCoarseExpect G s aSeq β₀ Nc r Ψ - E_w| ≤ 4 * η_l1 * M_Ψ := by
      have halg : (iterCoarseExpect G s aSeq β₀ Nc r Ψ - E_w) * Z_ex =
          I_EΨ - E_w * ∫ V, E_lf V ∂(linkHaar4D G Nc) := by
        unfold iterCoarseExpect
        change ((∫ V, iterStapledBoltzmann4D G s aSeq β₀ Nc r V * Ψ V ∂(linkHaar4D G Nc)) / Z_ex -
          N_w / Z_w) * Z_ex = _
        rw [sub_mul, div_mul_cancel₀ _ hZex_pos.ne', hN_ex_split, hZex_split]
        dsimp only [E_w]
        have hcan : (N_w / Z_w) * (z_vac * Z_w) = z_vac * N_w := by
          rw [mul_comm z_vac Z_w, ← mul_assoc, div_mul_cancel₀ N_w hZw_pos.ne', mul_comm]
        linarith
      have hnum : |(iterCoarseExpect G s aSeq β₀ Nc r Ψ - E_w) * Z_ex| ≤
          2 * M_Ψ * η_l1 * (z_vac * Z_w) := by
        rw [halg]
        have ht := abs_sub I_EΨ (E_w * ∫ V, E_lf V ∂(linkHaar4D G Nc))
        rw [abs_mul] at ht
        have hm := mul_le_mul hEw_abs hIE_abs (abs_nonneg _) hMΨ_nn
        linarith
      rw [abs_mul, abs_of_pos hZex_pos] at hnum
      have hzw_pos : 0 < z_vac * Z_w := mul_pos hz_pos hZw_pos
      have hdiv_le : |iterCoarseExpect G s aSeq β₀ Nc r Ψ - E_w| * ((1 / 2 : ℝ) * (z_vac * Z_w)) ≤
          (4 * η_l1 * M_Ψ) * ((1 / 2 : ℝ) * (z_vac * Z_w)) := by
        calc |iterCoarseExpect G s aSeq β₀ Nc r Ψ - E_w| * ((1 / 2 : ℝ) * (z_vac * Z_w))
            ≤ |iterCoarseExpect G s aSeq β₀ Nc r Ψ - E_w| * Z_ex :=
              mul_le_mul_of_nonneg_left hZex_ge (abs_nonneg _)
          _ ≤ 2 * M_Ψ * η_l1 * (z_vac * Z_w) := hnum
          _ = (4 * η_l1 * M_Ψ) * ((1 / 2 : ℝ) * (z_vac * Z_w)) := by ring
      exact le_of_mul_le_mul_right hdiv_le (by positivity)
    -- Step 2: `|E_w - E_d| ≤ 2 * Real.exp η_wrap * (Real.exp η_wrap - 1) * M_Ψ`:
    have hNw_sub_Nd : |N_w - N_d| ≤ (Real.exp η_wrap - 1) * M_Ψ * Z_d := by
      have hrew : N_w - N_d = ∫ V, ((W_w V - W_d V) * Ψ V) ∂(linkHaar4D G Nc) := by
        dsimp only [N_w, N_d]
        rw [← integral_sub (f := fun V ↦ W_w V * Ψ V) (g := fun V ↦ W_d V * Ψ V)
          (integrable_continuous_linkHaar4D G (hWw_cont.mul hΨ))
          (integrable_continuous_linkHaar4D G (hWd_cont.mul hΨ))]
        exact integral_congr_ae (Eventually.of_forall fun V ↦ by ring)
      rw [hrew]
      calc |∫ V, ((W_w V - W_d V) * Ψ V) ∂(linkHaar4D G Nc)|
          ≤ ∫ V, |(W_w V - W_d V) * Ψ V| ∂(linkHaar4D G Nc) := abs_integral_le_integral_abs
        _ ≤ ∫ V, ((Real.exp η_wrap - 1) * M_Ψ) * W_d V ∂(linkHaar4D G Nc) :=
            integral_mono
              (integrable_continuous_linkHaar4D G ((hWw_cont.sub hWd_cont).mul hΨ).abs)
              ((integrable_continuous_linkHaar4D G hWd_cont).const_mul _) fun V ↦ by
                rw [abs_mul]
                have hm := mul_le_mul (hWw_sandwich V).2.2 (hΨ_bd V) (abs_nonneg _)
                  (mul_nonneg hexp_sub_nn (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le)
                linarith
        _ = (Real.exp η_wrap - 1) * M_Ψ * Z_d := by
            rw [integral_const_mul]
            change ((Real.exp η_wrap - 1) * M_Ψ) * Z_d = _
            ring
    have hstep2 : |E_w - E_d| ≤ 2 * Real.exp η_wrap * (Real.exp η_wrap - 1) * M_Ψ := by
      have halg : (E_w - E_d) * Z_w = (N_w - N_d) + E_d * (Z_d - Z_w) := by
        dsimp only [E_w, E_d]
        unfold dressedCoarseExpect
        change (N_w / Z_w - N_d / Z_d) * Z_w = (N_w - N_d) + (N_d / Z_d) * (Z_d - Z_w)
        calc (N_w / Z_w - N_d / Z_d) * Z_w
            = N_w / Z_w * Z_w - (N_d / Z_d) * Z_w := sub_mul _ _ _
          _ = N_w - (N_d / Z_d) * Z_w := by rw [div_mul_cancel₀ N_w hZw_pos.ne']
          _ = N_w - (N_d / Z_d) * Z_d + (N_d / Z_d) * (Z_d - Z_w) := by ring
          _ = (N_w - N_d) + (N_d / Z_d) * (Z_d - Z_w) := by rw [div_mul_cancel₀ N_d hZd_pos.ne']
      have hnum : |(E_w - E_d) * Z_w| ≤ 2 * (Real.exp η_wrap - 1) * M_Ψ * Z_d := by
        rw [halg]
        have ht := abs_add_le (N_w - N_d) (E_d * (Z_d - Z_w))
        rw [abs_mul, abs_sub_comm Z_d Z_w] at ht
        have hm := mul_le_mul hEd_abs hZw_sub_Zd (abs_nonneg _) hMΨ_nn
        linarith
      rw [abs_mul, abs_of_pos hZw_pos] at hnum
      have hdiv : |E_w - E_d| ≤ (2 * (Real.exp η_wrap - 1) * M_Ψ) * (Z_d / Z_w) := by
        rw [← mul_div_assoc]; exact (le_div_iff₀ hZw_pos).mpr hnum
      calc |E_w - E_d|
          ≤ (2 * (Real.exp η_wrap - 1) * M_Ψ) * (Z_d / Z_w) := hdiv
        _ ≤ (2 * (Real.exp η_wrap - 1) * M_Ψ) * Real.exp η_wrap :=
            mul_le_mul_of_nonneg_left hZd_div_Zw (by positivity)
        _ = 2 * Real.exp η_wrap * (Real.exp η_wrap - 1) * M_Ψ := by ring
    have htri : |iterCoarseExpect G s aSeq β₀ Nc r Ψ - E_d| ≤
        |iterCoarseExpect G s aSeq β₀ Nc r Ψ - E_w| + |E_w - E_d| := by
      have h := abs_add_le (iterCoarseExpect G s aSeq β₀ Nc r Ψ - E_w) (E_w - E_d)
      rwa [sub_add_sub_cancel] at h
    dsimp only [ε_tr]
    linarith
  refine ⟨hexpect_bound, ?_⟩
  intro Φ B_obs hΦ_cont hB_nn hΦ_bd
  have hε_nn : 0 ≤ ε_tr := by dsimp only [ε_tr]; positivity
  -- Bound 4-point product and all 3 pair products:
  have h4_bd : ∀ V : Link4D Nc → G, |∏ i : Fin 4, Φ i V| ≤ B_obs ^ 4 := fun V ↦ by
    rw [Finset.abs_prod]
    calc (∏ i : Fin 4, |Φ i V|)
        ≤ ∏ _i : Fin 4, B_obs := Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ hΦ_bd i V
      _ = B_obs ^ 4 := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hd4 := hexpect_bound (continuous_finsetProd Finset.univ fun i _ ↦ hΦ_cont i)
    (pow_nonneg hB_nn 4) h4_bd
  have hpair_prod : ∀ i j k l : Fin 4,
      |iterCoarseExpect G s aSeq β₀ Nc r (fun V ↦ Φ i V * Φ j V) *
          iterCoarseExpect G s aSeq β₀ Nc r (fun V ↦ Φ k V * Φ l V) -
        dressedCoarseExpect G s β_eff c_rect Nc Φ_loc (fun V ↦ Φ i V * Φ j V) *
          dressedCoarseExpect G s β_eff c_rect Nc Φ_loc (fun V ↦ Φ k V * Φ l V)| ≤
        2 * ε_tr * B_obs ^ 4 := by
    intro i j k l
    have hp_bd : ∀ a b : Fin 4, ∀ V : Link4D Nc → G, |Φ a V * Φ b V| ≤ B_obs ^ 2 := fun a b V ↦ by
      rw [abs_mul]
      calc |Φ a V| * |Φ b V| ≤ B_obs * B_obs :=
            mul_le_mul (hΦ_bd a V) (hΦ_bd b V) (abs_nonneg _) hB_nn
        _ = B_obs ^ 2 := (sq B_obs).symm
    have hd_ij := hexpect_bound ((hΦ_cont i).mul (hΦ_cont j)) (sq_nonneg B_obs) (hp_bd i j)
    have hd_kl := hexpect_bound ((hΦ_cont k).mul (hΦ_cont l)) (sq_nonneg B_obs) (hp_bd k l)
    have hex_kl : |iterCoarseExpect G s aSeq β₀ Nc r (fun V ↦ Φ k V * Φ l V)| ≤ B_obs ^ 2 := by
      unfold iterCoarseExpect
      rw [abs_div, abs_of_pos hZex_pos, div_le_iff₀ hZex_pos]
      have hB_iter : Continuous (iterStapledBoltzmann4D G s aSeq β₀ Nc r) := by
        rw [show iterStapledBoltzmann4D G s aSeq β₀ Nc r = fun V ↦ z_vac * W_w V + E_lf V from
          funext hdens]
        exact (continuous_const.mul hWw_cont).add hE_cont
      calc |∫ V, iterStapledBoltzmann4D G s aSeq β₀ Nc r V * (Φ k V * Φ l V) ∂(linkHaar4D G Nc)|
          ≤ ∫ V, |iterStapledBoltzmann4D G s aSeq β₀ Nc r V * (Φ k V * Φ l V)|
              ∂(linkHaar4D G Nc) := abs_integral_le_integral_abs
        _ ≤ ∫ V, B_obs ^ 2 * iterStapledBoltzmann4D G s aSeq β₀ Nc r V ∂(linkHaar4D G Nc) :=
            integral_mono
              (integrable_continuous_linkHaar4D G (hB_iter.mul ((hΦ_cont k).mul (hΦ_cont l))).abs)
              ((integrable_continuous_linkHaar4D G hB_iter).const_mul _) fun V ↦ by
                have hw_pos : 0 < iterStapledBoltzmann4D G s aSeq β₀ Nc r V := by
                  rw [← iterTrajPartition_eq_iterStapledBoltzmann4D G hs aSeq β₀ Nc r V]
                  exact iterTrajExpect_pos_den G hs aSeq β₀ Nc r V
                rw [abs_mul, abs_of_pos hw_pos, mul_comm]
                exact mul_le_mul_of_nonneg_right (hp_bd k l V) hw_pos.le
        _ = B_obs ^ 2 * Z_ex := by rw [integral_const_mul, ← hZex_eq_int]
    have hdr_ij : |dressedCoarseExpect G s β_eff c_rect Nc Φ_loc (fun V ↦ Φ i V * Φ j V)| ≤
        B_obs ^ 2 := by
      unfold dressedCoarseExpect
      rw [abs_div, abs_of_pos hZd_pos, div_le_iff₀ hZd_pos]
      calc |∫ V, W_d V * (Φ i V * Φ j V) ∂(linkHaar4D G Nc)|
          ≤ ∫ V, |W_d V * (Φ i V * Φ j V)| ∂(linkHaar4D G Nc) := abs_integral_le_integral_abs
        _ ≤ ∫ V, B_obs ^ 2 * W_d V ∂(linkHaar4D G Nc) :=
            integral_mono
              (integrable_continuous_linkHaar4D G (hWd_cont.mul ((hΦ_cont i).mul (hΦ_cont j))).abs)
              ((integrable_continuous_linkHaar4D G hWd_cont).const_mul _) fun V ↦ by
                have hw_pos : 0 < W_d V := mul_pos (Real.exp_pos _) (Real.exp_pos _)
                rw [abs_mul, abs_of_pos hw_pos, mul_comm]
                exact mul_le_mul_of_nonneg_right (hp_bd i j V) hw_pos.le
        _ = B_obs ^ 2 * Z_d := integral_const_mul _ _
    set A₁ := iterCoarseExpect G s aSeq β₀ Nc r (fun V ↦ Φ i V * Φ j V)
    set A₂ := iterCoarseExpect G s aSeq β₀ Nc r (fun V ↦ Φ k V * Φ l V)
    set C₁ := dressedCoarseExpect G s β_eff c_rect Nc Φ_loc (fun V ↦ Φ i V * Φ j V)
    set C₂ := dressedCoarseExpect G s β_eff c_rect Nc Φ_loc (fun V ↦ Φ k V * Φ l V)
    calc |A₁ * A₂ - C₁ * C₂|
        = |(A₁ - C₁) * A₂ + C₁ * (A₂ - C₂)| := congrArg abs (by ring)
      _ ≤ |(A₁ - C₁) * A₂| + |C₁ * (A₂ - C₂)| := abs_add_le _ _
      _ = |A₁ - C₁| * |A₂| + |C₁| * |A₂ - C₂| := by rw [abs_mul, abs_mul]
      _ ≤ (ε_tr * B_obs ^ 2) * B_obs ^ 2 + B_obs ^ 2 * (ε_tr * B_obs ^ 2) :=
          add_le_add
            (mul_le_mul hd_ij hex_kl (abs_nonneg _) (by positivity))
            (mul_le_mul hdr_ij hd_kl (abs_nonneg _) (by positivity))
      _ = 2 * ε_tr * B_obs ^ 4 := by ring
  unfold iterCoarseCumulant4 dressedCoarseCumulant4
  set d4 := iterCoarseExpect G s aSeq β₀ Nc r (fun V ↦ ∏ i : Fin 4, Φ i V) -
    dressedCoarseExpect G s β_eff c_rect Nc Φ_loc (fun V ↦ ∏ i : Fin 4, Φ i V)
  set dp1 := iterCoarseExpect G s aSeq β₀ Nc r (fun V ↦ Φ 0 V * Φ 1 V) *
      iterCoarseExpect G s aSeq β₀ Nc r (fun V ↦ Φ 2 V * Φ 3 V) -
    dressedCoarseExpect G s β_eff c_rect Nc Φ_loc (fun V ↦ Φ 0 V * Φ 1 V) *
      dressedCoarseExpect G s β_eff c_rect Nc Φ_loc (fun V ↦ Φ 2 V * Φ 3 V)
  set dp2 := iterCoarseExpect G s aSeq β₀ Nc r (fun V ↦ Φ 0 V * Φ 2 V) *
      iterCoarseExpect G s aSeq β₀ Nc r (fun V ↦ Φ 1 V * Φ 3 V) -
    dressedCoarseExpect G s β_eff c_rect Nc Φ_loc (fun V ↦ Φ 0 V * Φ 2 V) *
      dressedCoarseExpect G s β_eff c_rect Nc Φ_loc (fun V ↦ Φ 1 V * Φ 3 V)
  set dp3 := iterCoarseExpect G s aSeq β₀ Nc r (fun V ↦ Φ 0 V * Φ 3 V) *
      iterCoarseExpect G s aSeq β₀ Nc r (fun V ↦ Φ 1 V * Φ 2 V) -
    dressedCoarseExpect G s β_eff c_rect Nc Φ_loc (fun V ↦ Φ 0 V * Φ 3 V) *
      dressedCoarseExpect G s β_eff c_rect Nc Φ_loc (fun V ↦ Φ 1 V * Φ 2 V)
  have hcomb :
      (iterCoarseExpect G s aSeq β₀ Nc r (fun V ↦ ∏ i : Fin 4, Φ i V) -
          iterCoarseExpect G s aSeq β₀ Nc r (fun V ↦ Φ 0 V * Φ 1 V) *
            iterCoarseExpect G s aSeq β₀ Nc r (fun V ↦ Φ 2 V * Φ 3 V) -
          iterCoarseExpect G s aSeq β₀ Nc r (fun V ↦ Φ 0 V * Φ 2 V) *
            iterCoarseExpect G s aSeq β₀ Nc r (fun V ↦ Φ 1 V * Φ 3 V) -
          iterCoarseExpect G s aSeq β₀ Nc r (fun V ↦ Φ 0 V * Φ 3 V) *
            iterCoarseExpect G s aSeq β₀ Nc r (fun V ↦ Φ 1 V * Φ 2 V)) -
        (dressedCoarseExpect G s β_eff c_rect Nc Φ_loc (fun V ↦ ∏ i : Fin 4, Φ i V) -
          dressedCoarseExpect G s β_eff c_rect Nc Φ_loc (fun V ↦ Φ 0 V * Φ 1 V) *
            dressedCoarseExpect G s β_eff c_rect Nc Φ_loc (fun V ↦ Φ 2 V * Φ 3 V) -
          dressedCoarseExpect G s β_eff c_rect Nc Φ_loc (fun V ↦ Φ 0 V * Φ 2 V) *
            dressedCoarseExpect G s β_eff c_rect Nc Φ_loc (fun V ↦ Φ 1 V * Φ 3 V) -
          dressedCoarseExpect G s β_eff c_rect Nc Φ_loc (fun V ↦ Φ 0 V * Φ 3 V) *
            dressedCoarseExpect G s β_eff c_rect Nc Φ_loc (fun V ↦ Φ 1 V * Φ 2 V)) =
      ((d4 - dp1) - dp2) - dp3 := by
    dsimp only [d4, dp1, dp2, dp3]; ring
  rw [hcomb]
  have s1 := abs_sub ((d4 - dp1) - dp2) dp3
  have s2 := abs_sub (d4 - dp1) dp2
  have s3 := abs_sub d4 dp1
  linarith [hd4, hpair_prod 0 1 2 3, hpair_prod 0 2 1 3, hpair_prod 0 3 1 2]


/-! ## Part 3 (`USCC3`): Coarse-Ball Dressed Markov Localization & `M_c⁴`-Free Perturbed
Multi-Channel Gaussian Box Cumulant Weld -/

/-- Conditional partition integral of `dressedBoltzmann4D s β_eff c_rect (localPatchAction4D Φ_loc)`
    over interior coarse-ball links `ballLinkPred M R_b z_box` holding exterior links of `W`
    fixed. -/
def dressedBallCondPartition (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β_eff c_rect : ℝ) (M R_b : ℕ) [NeZero M] (z_box : Site4D (cube4 M))
    {r₀ : ℕ} (Φ_loc : (PatchLinkIdx r₀ → G) → ℝ) (W : Link4D (cube4 M) → G) : ℝ :=
  ∫ u_in : Subtype (ballLinkPred M R_b z_box) → G,
    dressedBoltzmann4D s β_eff c_rect (localPatchAction4D Φ_loc)
      (patchBallLinks M R_b z_box u_in W) ∂(ballLinkHaar G M R_b z_box)

/-- Conditional expectation of `Ψ` over interior coarse-ball links `ballLinkPred M R_b z_box`
    under `dressedBoltzmann4D s β_eff c_rect (localPatchAction4D Φ_loc)`. -/
def dressedBallCondExpect (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β_eff c_rect : ℝ) (M R_b : ℕ) [NeZero M] (z_box : Site4D (cube4 M))
    {r₀ : ℕ} (Φ_loc : (PatchLinkIdx r₀ → G) → ℝ)
    (Ψ : (Link4D (cube4 M) → G) → ℝ) (W : Link4D (cube4 M) → G) : ℝ :=
  (∫ u_in : Subtype (ballLinkPred M R_b z_box) → G,
      dressedBoltzmann4D s β_eff c_rect (localPatchAction4D Φ_loc)
        (patchBallLinks M R_b z_box u_in W) *
        Ψ (patchBallLinks M R_b z_box u_in W) ∂(ballLinkHaar G M R_b z_box)) /
    dressedBallCondPartition G s β_eff c_rect M R_b z_box Φ_loc W

private lemma continuous_patchBallLinks_pair_local (G : Type*) [TopologicalSpace G]
    (M R_b : ℕ) (z_box : Site4D (cube4 M)) :
    Continuous (fun p : (Link4D (cube4 M) → G) × (Subtype (ballLinkPred M R_b z_box) → G) ↦
      patchBallLinks M R_b z_box p.2 p.1) := by
  refine continuous_pi fun e ↦ ?_
  unfold patchBallLinks
  by_cases he : ballLinkPred M R_b z_box e
  · simp only [he, ↓reduceDIte]
    exact (continuous_apply (⟨e, he⟩ : Subtype (ballLinkPred M R_b z_box))).comp continuous_snd
  · simp only [he, ↓reduceDIte]
    exact (continuous_apply e).comp continuous_fst

lemma dressedBallCondPartition_pos_and_continuous
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β_eff c_rect : ℝ)
    (M R_b : ℕ) [NeZero M] (z_box : Site4D (cube4 M))
    {r₀ : ℕ} {Φ_loc : (PatchLinkIdx r₀ → G) → ℝ} (hΦ_loc : Continuous Φ_loc) :
    (∀ W : Link4D (cube4 M) → G,
      0 < dressedBallCondPartition G s β_eff c_rect M R_b z_box Φ_loc W) ∧
    Continuous (dressedBallCondPartition G s β_eff c_rect M R_b z_box Φ_loc) ∧
    (∀ {Ψ : (Link4D (cube4 M) → G) → ℝ}, Continuous Ψ →
      Continuous (dressedBallCondExpect G s β_eff c_rect M R_b z_box Φ_loc Ψ)) := by
  have : IsProbabilityMeasure (ballLinkHaar G M R_b z_box) := by
    unfold ballLinkHaar; infer_instance
  have hB_cont := continuous_dressedBoltzmann4D_local G (N := cube4 M) hs β_eff c_rect
    (continuous_localPatchAction4D hΦ_loc)
  have hpatch := continuous_patchBallLinks_pair_local G M R_b z_box
  have hpos : ∀ W : Link4D (cube4 M) → G,
      0 < dressedBallCondPartition G s β_eff c_rect M R_b z_box Φ_loc W := by
    intro W
    let f : (Subtype (ballLinkPred M R_b z_box) → G) → ℝ := fun u_in ↦
      dressedBoltzmann4D s β_eff c_rect (localPatchAction4D Φ_loc)
        (patchBallLinks M R_b z_box u_in W)
    have hf_cont : Continuous f := hB_cont.comp
      (hpatch.comp ((continuous_const : Continuous fun _ ↦ W).prodMk continuous_id))
    obtain ⟨u₀, _, hu₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hf_cont.continuousOn
    have hu₀_pos : 0 < f u₀ := mul_pos (Real.exp_pos _) (Real.exp_pos _)
    unfold dressedBallCondPartition
    have hmono : (∫ _ : Subtype (ballLinkPred M R_b z_box) → G, f u₀
          ∂(ballLinkHaar G M R_b z_box)) ≤
        ∫ u_in, f u_in ∂(ballLinkHaar G M R_b z_box) :=
      integral_mono (integrable_const _)
        (hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        fun u ↦ hu₀ (Set.mem_univ u)
    rw [integral_const, probReal_univ, one_smul] at hmono
    exact lt_of_lt_of_le hu₀_pos hmono
  have hpart_s := continuous_parametric_integral_of_continuous
    (μ := ballLinkHaar G M R_b z_box)
    (f := fun (W : Link4D (cube4 M) → G) (u_in : Subtype (ballLinkPred M R_b z_box) → G) ↦
      dressedBoltzmann4D s β_eff c_rect (localPatchAction4D Φ_loc)
        (patchBallLinks M R_b z_box u_in W))
    (hB_cont.comp hpatch) isCompact_univ
  simp only [Measure.restrict_univ] at hpart_s
  refine ⟨hpos, hpart_s, fun {Ψ} hΨ ↦ ?_⟩
  have hnum_s := continuous_parametric_integral_of_continuous
    (μ := ballLinkHaar G M R_b z_box)
    (f := fun (W : Link4D (cube4 M) → G) (u_in : Subtype (ballLinkPred M R_b z_box) → G) ↦
      dressedBoltzmann4D s β_eff c_rect (localPatchAction4D Φ_loc)
        (patchBallLinks M R_b z_box u_in W) * Ψ (patchBallLinks M R_b z_box u_in W))
    ((hB_cont.comp hpatch).mul (hΨ.comp hpatch)) isCompact_univ
  simp only [Measure.restrict_univ] at hnum_s
  exact hnum_s.div hpart_s fun W ↦ (hpos W).ne'

/-- **USCC3a.1 (`dressedCoarseExpect_mul_dressedBallCondExpect_eq`):**
    Exact Dressed Coarse-Ball Markov Tower Law on `cube4 M`:
    for every continuous exterior observable `G_ext` independent of `ballLinkPred M R_b z_box`
    and every continuous `Ψ`,
      `dressedCoarseExpect (G_ext * Ψ) =
        dressedCoarseExpect (G_ext * dressedBallCondExpect Ψ)`
    (and at `G_ext = 1`, `dressedCoarseExpect Ψ =
    dressedCoarseExpect (dressedBallCondExpect Ψ)`). -/
theorem dressedCoarseExpect_mul_dressedBallCondExpect_eq
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β_eff c_rect : ℝ)
    {M R_b r₀ : ℕ} [NeZero M] (z_box : Site4D (cube4 M))
    {Φ_loc : (PatchLinkIdx r₀ → G) → ℝ} (hΦ_loc : Continuous Φ_loc)
    {G_ext Ψ : (Link4D (cube4 M) → G) → ℝ}
    (hG_cont : Continuous G_ext) (hΨ_cont : Continuous Ψ)
    (hG_ext : ∀ W₁ W₂ : Link4D (cube4 M) → G,
      (∀ e : Link4D (cube4 M), ¬ ballLinkPred M R_b z_box e → W₁ e = W₂ e) →
        G_ext W₁ = G_ext W₂) :
    dressedCoarseExpect G s β_eff c_rect (cube4 M) Φ_loc (fun V ↦ G_ext V * Ψ V) =
      dressedCoarseExpect G s β_eff c_rect (cube4 M) Φ_loc
        (fun V ↦ G_ext V * dressedBallCondExpect G s β_eff c_rect M R_b z_box Φ_loc Ψ V) := by
  unfold dressedCoarseExpect
  congr 1
  let me := MeasurableEquiv.piEquivPiSubtypeProd
    (fun _ : Link4D (cube4 M) ↦ G) (ballLinkPred M R_b z_box)
  let μ_in := ballLinkHaar G M R_b z_box
  let μ_out : Measure ({e : Link4D (cube4 M) // ¬ ballLinkPred M R_b z_box e} → G) :=
    Measure.pi (fun _ ↦ probHaar G)
  have : IsProbabilityMeasure μ_in := by unfold μ_in ballLinkHaar; infer_instance
  have : IsProbabilityMeasure μ_out := by unfold μ_out; infer_instance
  have hmp : MeasurePreserving me.symm (μ_in.prod μ_out) (linkHaar4D G (cube4 M)) := by
    unfold linkHaar4D μ_in ballLinkHaar μ_out
    exact (MeasureTheory.measurePreserving_piEquivPiSubtypeProd
      (fun _ : Link4D (cube4 M) ↦ probHaar G) (ballLinkPred M R_b z_box)).symm
  let liftOut : ({e : Link4D (cube4 M) // ¬ ballLinkPred M R_b z_box e} → G) →
      (Link4D (cube4 M) → G) :=
    fun w_out ↦ me.symm (fun _ ↦ 1, w_out)
  have hme_patch : ∀ (u_in : Subtype (ballLinkPred M R_b z_box) → G)
      (w_out : {e : Link4D (cube4 M) // ¬ ballLinkPred M R_b z_box e} → G),
      me.symm (u_in, w_out) = patchBallLinks M R_b z_box u_in (liftOut w_out) := by
    intro u_in w_out; funext e
    by_cases he : ballLinkPred M R_b z_box e <;>
      simp [me, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd,
        patchBallLinks, liftOut, he]
  have hsymm_cont : Continuous me.symm := by
    refine continuous_pi fun e ↦ ?_
    by_cases he : ballLinkPred M R_b z_box e
    · have h1 : (fun p : (Subtype (ballLinkPred M R_b z_box) → G) ×
          ({e' // ¬ ballLinkPred M R_b z_box e'} → G) ↦ me.symm p e) =
          fun p ↦ p.1 ⟨e, he⟩ := by
        funext p; simp [me, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, he]
      rw [h1]; exact (continuous_apply (⟨e, he⟩ : Subtype (ballLinkPred M R_b z_box))).comp
        continuous_fst
    · have h2 : (fun p : (Subtype (ballLinkPred M R_b z_box) → G) ×
          ({e' // ¬ ballLinkPred M R_b z_box e'} → G) ↦ me.symm p e) =
          fun p ↦ p.2 ⟨e, he⟩ := by
        funext p; simp [me, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, he]
      rw [h2]; exact (continuous_apply (⟨e, he⟩ : {e' // ¬ ballLinkPred M R_b z_box e'})).comp
        continuous_snd
  let B_d := dressedBoltzmann4D (N := cube4 M) s β_eff c_rect (localPatchAction4D Φ_loc)
  have hB_cont := continuous_dressedBoltzmann4D_local G (N := cube4 M) hs β_eff c_rect
    (continuous_localPatchAction4D hΦ_loc)
  obtain ⟨hZ_pos, -, hcond_c⟩ := dressedBallCondPartition_pos_and_continuous G hs β_eff c_rect
    M R_b z_box hΦ_loc
  have hcond_cont := hcond_c hΨ_cont
  rw [← hmp.map_eq, me.symm.measurableEmbedding.integral_map,
    me.symm.measurableEmbedding.integral_map]
  have hint_L : Integrable (fun p ↦ B_d (me.symm p) * (G_ext (me.symm p) * Ψ (me.symm p)))
      (μ_in.prod μ_out) :=
    ((hB_cont.comp hsymm_cont).mul ((hG_cont.comp hsymm_cont).mul
      (hΨ_cont.comp hsymm_cont))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_R : Integrable (fun p ↦ B_d (me.symm p) *
      (G_ext (me.symm p) *
        dressedBallCondExpect G s β_eff c_rect M R_b z_box Φ_loc Ψ (me.symm p)))
      (μ_in.prod μ_out) :=
    ((hB_cont.comp hsymm_cont).mul ((hG_cont.comp hsymm_cont).mul
      (hcond_cont.comp hsymm_cont))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [MeasureTheory.integral_prod_symm _ hint_L, MeasureTheory.integral_prod_symm _ hint_R]
  refine integral_congr_ae (Eventually.of_forall fun w_out ↦ ?_)
  dsimp only
  have hG_indep : ∀ u_in : Subtype (ballLinkPred M R_b z_box) → G,
      G_ext (me.symm (u_in, w_out)) = G_ext (liftOut w_out) :=
    fun u_in ↦ hG_ext _ _ fun e he ↦ by rw [hme_patch]; simp [patchBallLinks, he]
  have hC_indep : ∀ u_in : Subtype (ballLinkPred M R_b z_box) → G,
      dressedBallCondExpect G s β_eff c_rect M R_b z_box Φ_loc Ψ (me.symm (u_in, w_out)) =
        dressedBallCondExpect G s β_eff c_rect M R_b z_box Φ_loc Ψ (liftOut w_out) := by
    intro u_in
    have hp_eq : ∀ v_in : Subtype (ballLinkPred M R_b z_box) → G,
        patchBallLinks M R_b z_box v_in (me.symm (u_in, w_out)) =
          patchBallLinks M R_b z_box v_in (liftOut w_out) := by
      intro v_in; funext e
      by_cases he : ballLinkPred M R_b z_box e
      · simp only [patchBallLinks, he, ↓reduceDIte]
      · rw [hme_patch]; simp only [patchBallLinks, he, ↓reduceDIte]
    unfold dressedBallCondExpect dressedBallCondPartition
    simp_rw [hp_eq]
  have hlhs_pull : (∫ u_in, B_d (me.symm (u_in, w_out)) *
        (G_ext (me.symm (u_in, w_out)) * Ψ (me.symm (u_in, w_out))) ∂μ_in) =
      G_ext (liftOut w_out) *
        ∫ u_in, B_d (patchBallLinks M R_b z_box u_in (liftOut w_out)) *
          Ψ (patchBallLinks M R_b z_box u_in (liftOut w_out)) ∂μ_in := by
    have hpt : ∀ u_in, B_d (me.symm (u_in, w_out)) *
          (G_ext (me.symm (u_in, w_out)) * Ψ (me.symm (u_in, w_out))) =
        G_ext (liftOut w_out) *
          (B_d (patchBallLinks M R_b z_box u_in (liftOut w_out)) *
            Ψ (patchBallLinks M R_b z_box u_in (liftOut w_out))) := fun u_in ↦ by
      rw [hG_indep u_in, hme_patch u_in w_out]; ring
    simp_rw [hpt, integral_const_mul]
  have hrhs_pull : (∫ u_in, B_d (me.symm (u_in, w_out)) *
        (G_ext (me.symm (u_in, w_out)) *
          dressedBallCondExpect G s β_eff c_rect M R_b z_box Φ_loc Ψ
            (me.symm (u_in, w_out))) ∂μ_in) =
      (G_ext (liftOut w_out) *
          dressedBallCondExpect G s β_eff c_rect M R_b z_box Φ_loc Ψ (liftOut w_out)) *
        dressedBallCondPartition G s β_eff c_rect M R_b z_box Φ_loc (liftOut w_out) := by
    have hpt : ∀ u_in, B_d (me.symm (u_in, w_out)) *
          (G_ext (me.symm (u_in, w_out)) *
            dressedBallCondExpect G s β_eff c_rect M R_b z_box Φ_loc Ψ
              (me.symm (u_in, w_out))) =
        (G_ext (liftOut w_out) *
          dressedBallCondExpect G s β_eff c_rect M R_b z_box Φ_loc Ψ (liftOut w_out)) *
          B_d (patchBallLinks M R_b z_box u_in (liftOut w_out)) := fun u_in ↦ by
      rw [hG_indep u_in, hC_indep u_in, hme_patch u_in w_out]; ring
    simp_rw [hpt, integral_const_mul]; rfl
  rw [hlhs_pull, hrhs_pull]
  unfold dressedBallCondExpect
  rw [mul_assoc, div_mul_cancel₀ _ (hZ_pos (liftOut w_out)).ne']

private lemma torusInfDist_add_natCast_le {M : ℕ} [NeZero M]
    (x : Site4D (cube4 M)) (u : Fin 4 → ℕ) {k : ℕ} (hu : ∀ μ : Fin 4, u μ ≤ k) :
    torusInfDist M x (fun μ ↦ x μ + ((u μ : ℕ) : ZMod (cube4 M μ))) ≤ k := by
  have hM_pos : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  unfold torusInfDist
  refine Finset.sup_le fun μ _ ↦ ?_
  unfold torusCoordDist
  let a : ZMod M := x μ
  let b : ZMod M := ((u μ : ℕ) : ZMod M)
  change min (a - (a + b)).val ((a + b) - a).val ≤ k
  have hsub : (a + b) - a = b := by ring
  rw [hsub]
  refine (min_le_right _ _).trans ?_
  dsimp only [b]
  cases M with
  | zero => exact absurd rfl hM_pos.ne'
  | succ m =>
    rw [ZMod.val_natCast]
    exact (Nat.mod_le (u μ) (m + 1)).trans (hu μ)

private lemma torusInfDist_shiftSite4D_le_one_local {M : ℕ} [NeZero M]
    (x : Site4D (cube4 M)) (μ : Fin 4) :
    torusInfDist M x (shiftSite4D x μ) ≤ 1 := by
  have heq : shiftSite4D x μ =
      fun ρ : Fin 4 ↦ x ρ + (((if ρ = μ then 1 else 0 : ℕ) : ZMod (cube4 M ρ))) := by
    funext ρ
    by_cases h : ρ = μ
    · subst h; simp [shiftSite4D]
    · simp [shiftSite4D, h]
  rw [heq]
  exact torusInfDist_add_natCast_le x (fun ρ ↦ if ρ = μ then 1 else 0)
    fun ρ ↦ by split_ifs <;> omega

private lemma torusInfDist_offsetSite4D_le {M r₀ : ℕ} [NeZero M]
    (x : Site4D (cube4 M)) (u : Fin 4 → Fin (r₀ + 1)) :
    torusInfDist M x (offsetSite4D x u) ≤ r₀ :=
  torusInfDist_add_natCast_le x (fun μ ↦ (u μ).val)
    fun μ ↦ Nat.lt_succ_iff.mp (u μ).isLt

private def rectTouchesBall (M R_b : ℕ) (z_box : Site4D (cube4 M))
    (r : Rect1x2_4D (cube4 M)) : Bool :=
  decide (∃ e ∈ rectBoundary r, ballLinkPred M R_b z_box e)

private def patchTouchesBall (M R_b r₀ : ℕ) [NeZero M] (z_box : Site4D (cube4 M))
    (x : Site4D (cube4 M)) : Bool :=
  decide (∃ p : PatchLinkIdx r₀, ballLinkPred M R_b z_box (offsetSite4D x p.1, p.2))

private lemma rectBoundary_dist_le_two {M : ℕ} [NeZero M]
    (r : Rect1x2_4D (cube4 M)) {e : Link4D (cube4 M)} (he : e ∈ rectBoundary r) :
    torusInfDist M r.1 e.1 ≤ 2 := by
  unfold rectBoundary at he
  dsimp only at he
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [torusInfDist_self]; omega
  · exact (torusInfDist_shiftSite4D_le_one_local r.1 r.2.1.1).trans (by omega)
  · dsimp only
    have h1 := torusInfDist_shiftSite4D_le_one_local r.1 r.2.1.1
    have h2 := torusInfDist_shiftSite4D_le_one_local (shiftSite4D r.1 r.2.1.1) r.2.1.1
    have htr := torusInfDist_triangle r.1 (shiftSite4D r.1 r.2.1.1)
      (shiftSite4D (shiftSite4D r.1 r.2.1.1) r.2.1.1)
    omega
  · dsimp only
    have h1 := torusInfDist_shiftSite4D_le_one_local r.1 r.2.1.2
    have h2 := torusInfDist_shiftSite4D_le_one_local (shiftSite4D r.1 r.2.1.2) r.2.1.1
    have htr := torusInfDist_triangle r.1 (shiftSite4D r.1 r.2.1.2)
      (shiftSite4D (shiftSite4D r.1 r.2.1.2) r.2.1.1)
    omega
  · exact (torusInfDist_shiftSite4D_le_one_local r.1 r.2.1.2).trans (by omega)
  · rw [torusInfDist_self]; omega

private lemma rect1x2Holonomy4D_congr_boundary {G : Type*} [Group G] {N : Fin 4 → ℕ}
    {U₁ U₂ : Link4D N → G} (r : Rect1x2_4D N)
    (h : ∀ e ∈ rectBoundary r, U₁ e = U₂ e) :
    rect1x2Holonomy4D U₁ r.1 r.2.1.1 r.2.1.2 =
      rect1x2Holonomy4D U₂ r.1 r.2.1.1 r.2.1.2 := by
  have m1 : (r.1, r.2.1.1) ∈ rectBoundary r := by simp [rectBoundary]
  have m2 : (shiftSite4D r.1 r.2.1.1, r.2.1.1) ∈ rectBoundary r := by simp [rectBoundary]
  have m3 : (shiftSite4D (shiftSite4D r.1 r.2.1.1) r.2.1.1, r.2.1.2) ∈ rectBoundary r := by
    simp [rectBoundary]
  have m4 : (shiftSite4D (shiftSite4D r.1 r.2.1.2) r.2.1.1, r.2.1.1) ∈ rectBoundary r := by
    simp [rectBoundary]
  have m5 : (shiftSite4D r.1 r.2.1.2, r.2.1.1) ∈ rectBoundary r := by simp [rectBoundary]
  have m6 : (r.1, r.2.1.2) ∈ rectBoundary r := by simp [rectBoundary]
  unfold rect1x2Holonomy4D
  dsimp only
  rw [h _ m1, h _ m2, h _ m3, h _ m4, h _ m5, h _ m6]

/-- **USCC3a.2 (`dressedBallCondExpect_congr_collar`):**
    **Exact Cancellation of Exterior Plaquettes, `1 × 2` Rectangles, & `r₀`-Patches:**
    Across ALL torus sides `M : ℕ [NeZero M]` (in particular `M_c → ∞`), ALL `R_b, r₀ : ℕ`,
    ALL `β_eff, c_rect : ℝ`, and ALL continuous `Φ_loc : (PatchLinkIdx r₀ → G) → ℝ`, every
    observable `Ψ` supported inside `ballLinkPred M R_b z_box` satisfies
      `dressedBallCondExpect ... Ψ W₁ = dressedBallCondExpect ... Ψ W₂`
    whenever `W₁, W₂` agree on the fixed-radius collar
    `torusInfDist M z_box e.1 ≤ R_b + 2 * r₀ + 4`! -/
theorem dressedBallCondExpect_congr_collar
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β_eff c_rect : ℝ)
    {M R_b r₀ : ℕ} [NeZero M] (z_box : Site4D (cube4 M))
    (Φ_loc : (PatchLinkIdx r₀ → G) → ℝ)
    {Ψ : (Link4D (cube4 M) → G) → ℝ}
    (hΨ_loc : ∀ U₁ U₂ : Link4D (cube4 M) → G,
      (∀ e : Link4D (cube4 M), torusInfDist M z_box e.1 ≤ R_b → U₁ e = U₂ e) → Ψ U₁ = Ψ U₂)
    {W₁ W₂ : Link4D (cube4 M) → G}
    (hW : ∀ e : Link4D (cube4 M),
      torusInfDist M z_box e.1 ≤ R_b + 2 * r₀ + 4 → W₁ e = W₂ e) :
    dressedBallCondExpect G s β_eff c_rect M R_b z_box Φ_loc Ψ W₁ =
      dressedBallCondExpect G s β_eff c_rect M R_b z_box Φ_loc Ψ W₂ := by
  let S_in (U : Link4D (cube4 M) → G) : ℝ :=
    β_eff * (∑ p ∈ Finset.univ.filter (fun p ↦ plaqTouchesBall M R_b z_box p = true),
        s (plaquetteHolonomy4D U p)) +
      c_rect * (∑ r ∈ Finset.univ.filter (fun r ↦ rectTouchesBall M R_b z_box r = true),
        s (rect1x2Holonomy4D U r.1 r.2.1.1 r.2.1.2)) +
      (∑ x ∈ Finset.univ.filter (fun x ↦ patchTouchesBall M R_b r₀ z_box x = true),
        Φ_loc (patchAt4D r₀ U x))
  let S_out (U : Link4D (cube4 M) → G) : ℝ :=
    β_eff * (∑ p ∈ Finset.univ.filter (fun p ↦ ¬ (plaqTouchesBall M R_b z_box p = true)),
        s (plaquetteHolonomy4D U p)) +
      c_rect * (∑ r ∈ Finset.univ.filter (fun r ↦ ¬ (rectTouchesBall M R_b z_box r = true)),
        s (rect1x2Holonomy4D U r.1 r.2.1.1 r.2.1.2)) +
      (∑ x ∈ Finset.univ.filter (fun x ↦ ¬ (patchTouchesBall M R_b r₀ z_box x = true)),
        Φ_loc (patchAt4D r₀ U x))
  have hB_split : ∀ U : Link4D (cube4 M) → G,
      dressedBoltzmann4D s β_eff c_rect (localPatchAction4D Φ_loc) U =
        Real.exp (S_out U) * Real.exp (S_in U) := by
    intro U
    unfold dressedBoltzmann4D symanzikPolymerTilt wilsonBoltzmann4D wilsonAction4D
      localPatchAction4D
    rw [symanzikRectAction4D_eq_sum_rect1x2, ← Real.exp_add, ← Real.exp_add]
    congr 1
    have hp := Finset.sum_filter_add_sum_filter_not
      (s := (Finset.univ : Finset (Plaquette4D (cube4 M))))
      (p := fun p ↦ plaqTouchesBall M R_b z_box p = true)
      (f := fun p ↦ s (plaquetteHolonomy4D U p))
    have hr := Finset.sum_filter_add_sum_filter_not
      (s := (Finset.univ : Finset (Rect1x2_4D (cube4 M))))
      (p := fun r ↦ rectTouchesBall M R_b z_box r = true)
      (f := fun r ↦ s (rect1x2Holonomy4D U r.1 r.2.1.1 r.2.1.2))
    have hx := Finset.sum_filter_add_sum_filter_not
      (s := (Finset.univ : Finset (Site4D (cube4 M))))
      (p := fun x ↦ patchTouchesBall M R_b r₀ z_box x = true)
      (f := fun x ↦ Φ_loc (patchAt4D r₀ U x))
    dsimp only [S_in, S_out]
    rw [← hp, ← hr, ← hx]
    ring
  have hSout_patch : ∀ (W : Link4D (cube4 M) → G)
      (u_in : Subtype (ballLinkPred M R_b z_box) → G),
      S_out (patchBallLinks M R_b z_box u_in W) = S_out W := by
    intro W u_in
    dsimp only [S_out]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
    · congr 1
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hnot : ¬ (plaqTouchesBall M R_b z_box p = true) := (Finset.mem_filter.mp hp).2
      unfold plaqTouchesBall at hnot
      rw [decide_eq_true_eq] at hnot
      push Not at hnot
      rcases hnot with ⟨h0, h1, h2⟩
      have hn0 : ¬ ballLinkPred M R_b z_box (p.1, p.2.1.1) := not_le.mpr h0
      have hn0' : ¬ ballLinkPred M R_b z_box (p.1, p.2.1.2) := not_le.mpr h0
      have hn1 : ¬ ballLinkPred M R_b z_box (shiftSite4D p.1 p.2.1.1, p.2.1.2) := not_le.mpr h1
      have hn2 : ¬ ballLinkPred M R_b z_box (shiftSite4D p.1 p.2.1.2, p.2.1.1) := not_le.mpr h2
      congr 1
      unfold plaquetteHolonomy4D patchBallLinks
      simp only [hn0, hn0', hn1, hn2, ↓reduceDIte]
    · congr 1
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hnot : ¬ (rectTouchesBall M R_b z_box r = true) := (Finset.mem_filter.mp hr).2
      unfold rectTouchesBall at hnot
      rw [decide_eq_true_eq] at hnot
      push Not at hnot
      congr 1
      refine rect1x2Holonomy4D_congr_boundary r fun e he ↦ ?_
      have hne := hnot e he
      unfold patchBallLinks
      simp only [hne, ↓reduceDIte]
    · refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hnot : ¬ (patchTouchesBall M R_b r₀ z_box x = true) := (Finset.mem_filter.mp hx).2
      unfold patchTouchesBall at hnot
      rw [decide_eq_true_eq] at hnot
      push Not at hnot
      congr 1
      funext p
      have hnp := hnot p
      unfold patchAt4D patchBallLinks
      simp only [hnp, ↓reduceDIte]
  have hcancel_out : ∀ W : Link4D (cube4 M) → G,
      dressedBallCondExpect G s β_eff c_rect M R_b z_box Φ_loc Ψ W =
        (∫ u_in, Real.exp (S_in (patchBallLinks M R_b z_box u_in W)) *
            Ψ (patchBallLinks M R_b z_box u_in W) ∂(ballLinkHaar G M R_b z_box)) /
          (∫ u_in, Real.exp (S_in (patchBallLinks M R_b z_box u_in W))
            ∂(ballLinkHaar G M R_b z_box)) := by
    intro W
    unfold dressedBallCondExpect dressedBallCondPartition
    have hn : ∀ u_in,
        dressedBoltzmann4D s β_eff c_rect (localPatchAction4D Φ_loc)
            (patchBallLinks M R_b z_box u_in W) *
          Ψ (patchBallLinks M R_b z_box u_in W) =
        Real.exp (S_out W) *
          (Real.exp (S_in (patchBallLinks M R_b z_box u_in W)) *
            Ψ (patchBallLinks M R_b z_box u_in W)) := fun u_in ↦ by
      rw [hB_split, hSout_patch W u_in, mul_assoc]
    have hd : ∀ u_in,
        dressedBoltzmann4D s β_eff c_rect (localPatchAction4D Φ_loc)
          (patchBallLinks M R_b z_box u_in W) =
        Real.exp (S_out W) * Real.exp (S_in (patchBallLinks M R_b z_box u_in W)) := fun u_in ↦ by
      rw [hB_split, hSout_patch W u_in]
    simp_rw [hn, hd, integral_const_mul]
    exact mul_div_mul_left _ _ (Real.exp_pos (S_out W)).ne'
  rw [hcancel_out W₁, hcancel_out W₂]
  have hpatch_col : ∀ (u_in : Subtype (ballLinkPred M R_b z_box) → G)
      (e : Link4D (cube4 M)),
      torusInfDist M z_box e.1 ≤ R_b + 2 * r₀ + 4 →
      patchBallLinks M R_b z_box u_in W₁ e = patchBallLinks M R_b z_box u_in W₂ e := by
    intro u_in e he
    unfold patchBallLinks
    by_cases hb : ballLinkPred M R_b z_box e
    · simp only [hb, ↓reduceDIte]
    · simp only [hb, ↓reduceDIte, hW e he]
  have hΨ_eq : ∀ u_in,
      Ψ (patchBallLinks M R_b z_box u_in W₁) = Ψ (patchBallLinks M R_b z_box u_in W₂) :=
    fun u_in ↦ hΨ_loc _ _ fun e he ↦ hpatch_col u_in e (by omega)
  have hSin_eq : ∀ u_in,
      S_in (patchBallLinks M R_b z_box u_in W₁) =
        S_in (patchBallLinks M R_b z_box u_in W₂) := by
    intro u_in
    dsimp only [S_in]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
    · congr 1
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have htouch : plaqTouchesBall M R_b z_box p = true := (Finset.mem_filter.mp hp).2
      unfold plaqTouchesBall at htouch
      rw [decide_eq_true_eq] at htouch
      have hp1 : torusInfDist M z_box p.1 ≤ R_b + 1 := by
        rcases htouch with h0 | h1 | h2
        · omega
        · have hs := torusInfDist_shiftSite4D_le_one_local p.1 p.2.1.1
          rw [torusInfDist_symm] at hs
          have htr := torusInfDist_triangle z_box (shiftSite4D p.1 p.2.1.1) p.1
          omega
        · have hs := torusInfDist_shiftSite4D_le_one_local p.1 p.2.1.2
          rw [torusInfDist_symm] at hs
          have htr := torusInfDist_triangle z_box (shiftSite4D p.1 p.2.1.2) p.1
          omega
      have hs1 : torusInfDist M z_box (shiftSite4D p.1 p.2.1.1) ≤ R_b + 2 * r₀ + 4 := by
        have htr := torusInfDist_triangle z_box p.1 (shiftSite4D p.1 p.2.1.1)
        have hs := torusInfDist_shiftSite4D_le_one_local p.1 p.2.1.1
        omega
      have hs2 : torusInfDist M z_box (shiftSite4D p.1 p.2.1.2) ≤ R_b + 2 * r₀ + 4 := by
        have htr := torusInfDist_triangle z_box p.1 (shiftSite4D p.1 p.2.1.2)
        have hs := torusInfDist_shiftSite4D_le_one_local p.1 p.2.1.2
        omega
      have hp0 : torusInfDist M z_box p.1 ≤ R_b + 2 * r₀ + 4 := by omega
      congr 1
      unfold plaquetteHolonomy4D; dsimp only
      rw [hpatch_col u_in (p.1, p.2.1.1) hp0,
        hpatch_col u_in (shiftSite4D p.1 p.2.1.1, p.2.1.2) hs1,
        hpatch_col u_in (shiftSite4D p.1 p.2.1.2, p.2.1.1) hs2,
        hpatch_col u_in (p.1, p.2.1.2) hp0]
    · congr 1
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have htouch : rectTouchesBall M R_b z_box r = true := (Finset.mem_filter.mp hr).2
      unfold rectTouchesBall at htouch
      rw [decide_eq_true_eq] at htouch
      obtain ⟨e₀, he₀_mem, he₀_le⟩ := htouch
      unfold ballLinkPred at he₀_le
      have hr_dist : torusInfDist M z_box r.1 ≤ R_b + 2 := by
        have hd0 := rectBoundary_dist_le_two r he₀_mem
        rw [torusInfDist_symm] at hd0
        have htr := torusInfDist_triangle z_box e₀.1 r.1
        omega
      congr 1
      refine rect1x2Holonomy4D_congr_boundary r fun e he ↦ hpatch_col u_in e ?_
      have hde := rectBoundary_dist_le_two r he
      have htr := torusInfDist_triangle z_box r.1 e.1
      omega
    · refine Finset.sum_congr rfl fun x hx ↦ ?_
      have htouch : patchTouchesBall M R_b r₀ z_box x = true := (Finset.mem_filter.mp hx).2
      unfold patchTouchesBall at htouch
      rw [decide_eq_true_eq] at htouch
      obtain ⟨p₀, hp₀⟩ := htouch
      change torusInfDist M z_box (offsetSite4D x p₀.1) ≤ R_b at hp₀
      have hx_dist : torusInfDist M z_box x ≤ R_b + r₀ := by
        have hd0 := torusInfDist_offsetSite4D_le x p₀.1
        rw [torusInfDist_symm] at hd0
        have htr := torusInfDist_triangle z_box (offsetSite4D x p₀.1) x
        omega
      congr 1
      funext q
      unfold patchAt4D
      refine hpatch_col u_in (offsetSite4D x q.1, q.2) ?_
      dsimp only
      have hdq := torusInfDist_offsetSite4D_le x q.1
      have htr := torusInfDist_triangle z_box x (offsetSite4D x q.1)
      omega
  simp_rw [hSin_eq, hΨ_eq]

private lemma abs_dressedBallCondExpect_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β_eff c_rect : ℝ)
    (M R_b : ℕ) [NeZero M] (z_box : Site4D (cube4 M))
    {r₀ : ℕ} {Φ_loc : (PatchLinkIdx r₀ → G) → ℝ} (hΦ_loc : Continuous Φ_loc)
    {Ψ : (Link4D (cube4 M) → G) → ℝ} (hΨ : Continuous Ψ)
    {B : ℝ} (hB_bd : ∀ U : Link4D (cube4 M) → G, |Ψ U| ≤ B)
    (W : Link4D (cube4 M) → G) :
    |dressedBallCondExpect G s β_eff c_rect M R_b z_box Φ_loc Ψ W| ≤ B := by
  have : IsProbabilityMeasure (ballLinkHaar G M R_b z_box) := by
    unfold ballLinkHaar; infer_instance
  have hZ_pos := (dressedBallCondPartition_pos_and_continuous G hs β_eff c_rect
    M R_b z_box hΦ_loc).1 W
  have hBd_cont := continuous_dressedBoltzmann4D_local G (N := cube4 M) hs β_eff c_rect
    (continuous_localPatchAction4D hΦ_loc)
  have hpatch : Continuous (fun u_in : Subtype (ballLinkPred M R_b z_box) → G ↦
      patchBallLinks M R_b z_box u_in W) :=
    (continuous_patchBallLinks_pair_local G M R_b z_box).comp
      ((continuous_const : Continuous fun _ ↦ W).prodMk continuous_id)
  unfold dressedBallCondExpect
  rw [abs_div, abs_of_pos hZ_pos, div_le_iff₀ hZ_pos]
  calc |∫ u_in, dressedBoltzmann4D s β_eff c_rect (localPatchAction4D Φ_loc)
          (patchBallLinks M R_b z_box u_in W) * Ψ (patchBallLinks M R_b z_box u_in W)
          ∂(ballLinkHaar G M R_b z_box)|
      ≤ ∫ u_in, |dressedBoltzmann4D s β_eff c_rect (localPatchAction4D Φ_loc)
          (patchBallLinks M R_b z_box u_in W) * Ψ (patchBallLinks M R_b z_box u_in W)|
          ∂(ballLinkHaar G M R_b z_box) := abs_integral_le_integral_abs
    _ ≤ ∫ u_in, B * dressedBoltzmann4D s β_eff c_rect (localPatchAction4D Φ_loc)
          (patchBallLinks M R_b z_box u_in W) ∂(ballLinkHaar G M R_b z_box) :=
        integral_mono
          (((hBd_cont.comp hpatch).mul (hΨ.comp hpatch)).abs.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          (((hBd_cont.comp hpatch).const_mul B).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)) fun u_in ↦ by
            have hw_pos : 0 < dressedBoltzmann4D s β_eff c_rect (localPatchAction4D Φ_loc)
                (patchBallLinks M R_b z_box u_in W) := mul_pos (Real.exp_pos _) (Real.exp_pos _)
            rw [abs_mul, abs_of_pos hw_pos, mul_comm]
            exact mul_le_mul_of_nonneg_right (hB_bd _) hw_pos.le
    _ = B * dressedBallCondPartition G s β_eff c_rect M R_b z_box Φ_loc W :=
        integral_const_mul _ _

private lemma dressedCoarseExpect_goodEvent_scalar_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β_eff c_rect : ℝ)
    (M : ℕ) [NeZero M] {r₀ : ℕ}
    {Φ_loc : (PatchLinkIdx r₀ → G) → ℝ} (hΦ_loc : Continuous Φ_loc)
    {G_ball : Set (Link4D (cube4 M) → G)} (hG_meas : MeasurableSet G_ball)
    {p_ball : ℝ} (hp_le : dressedCoarseExpect G s β_eff c_rect (cube4 M) Φ_loc
      (G_ballᶜ.indicator fun _ ↦ (1 : ℝ)) ≤ p_ball)
    {H : (Link4D (cube4 M) → G) → ℝ} (hH_cont : Continuous H)
    {B_H μ Δ_good : ℝ} (hBH_nn : 0 ≤ B_H) (hΔ_nn : 0 ≤ Δ_good)
    (hH_bd : ∀ W : Link4D (cube4 M) → G, |H W| ≤ B_H)
    (hgood : ∀ W ∈ G_ball, |H W - μ| ≤ Δ_good) :
    |dressedCoarseExpect G s β_eff c_rect (cube4 M) Φ_loc H - μ| ≤
      Δ_good + (B_H + |μ|) * p_ball := by
  have : IsProbabilityMeasure (linkHaar4D G (cube4 M)) := by unfold linkHaar4D; infer_instance
  set W_d := dressedBoltzmann4D (N := cube4 M) s β_eff c_rect (localPatchAction4D Φ_loc)
  have hWd_cont := continuous_dressedBoltzmann4D_local G (N := cube4 M) hs β_eff c_rect
    (continuous_localPatchAction4D hΦ_loc)
  set Z_d := dressedPartition4D G s β_eff c_rect (cube4 M) (localPatchAction4D Φ_loc)
  have hZd_pos : 0 < Z_d := dressedPartition4D_pos_local G hs β_eff c_rect
    (continuous_localPatchAction4D hΦ_loc)
  have hdiff_eq : dressedCoarseExpect G s β_eff c_rect (cube4 M) Φ_loc H - μ =
      (∫ W, W_d W * (H W - μ) ∂(linkHaar4D G (cube4 M))) / Z_d := by
    unfold dressedCoarseExpect
    change (∫ W, W_d W * H W ∂(linkHaar4D G (cube4 M))) / Z_d - μ = _
    have hZ_int : μ = (∫ W, W_d W * μ ∂(linkHaar4D G (cube4 M))) / Z_d := by
      rw [integral_mul_const]
      change μ = Z_d * μ / Z_d
      exact (mul_div_cancel_left₀ μ hZd_pos.ne').symm
    conv_lhs => rw [hZ_int]
    rw [← sub_div, ← integral_sub
      (f := fun W ↦ W_d W * H W) (g := fun W ↦ W_d W * μ)
      (integrable_continuous_linkHaar4D G (hWd_cont.mul hH_cont))
      (integrable_continuous_linkHaar4D G (hWd_cont.mul continuous_const))]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun W ↦ by ring)
  rw [hdiff_eq, abs_div, abs_of_pos hZd_pos, div_le_iff₀ hZd_pos]
  let ind_c : (Link4D (cube4 M) → G) → ℝ := G_ballᶜ.indicator fun _ ↦ 1
  have hind_int : Integrable (fun W ↦ W_d W * ind_c W) (linkHaar4D G (cube4 M)) := by
    refine (integrable_continuous_linkHaar4D G hWd_cont).mono'
      (hWd_cont.aestronglyMeasurable.mul
        (measurable_const.indicator hG_meas.compl).aestronglyMeasurable)
      (Eventually.of_forall fun W ↦ ?_)
    have hw_pos : 0 < W_d W := mul_pos (Real.exp_pos _) (Real.exp_pos _)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hw_pos]
    by_cases hW : W ∈ G_ballᶜ
    · simp only [ind_c, Set.indicator_of_mem hW, abs_one, mul_one]
      exact le_rfl
    · simp only [ind_c, Set.indicator_of_notMem hW, abs_zero, mul_zero]
      exact hw_pos.le
  have hpt : ∀ W : Link4D (cube4 M) → G,
      |W_d W * (H W - μ)| ≤
        Δ_good * W_d W + (B_H + |μ|) * (W_d W * ind_c W) := by
    intro W
    have hw_pos : 0 < W_d W := mul_pos (Real.exp_pos _) (Real.exp_pos _)
    rw [abs_mul, abs_of_pos hw_pos]
    by_cases hW : W ∈ G_ball
    · have hnot : W ∉ G_ballᶜ := not_not.mpr hW
      simp only [ind_c, Set.indicator_of_notMem hnot, mul_zero, add_zero]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hgood W hW) hw_pos.le
    · have hmem : W ∈ G_ballᶜ := hW
      simp only [ind_c, Set.indicator_of_mem hmem, mul_one]
      have htri : |H W - μ| ≤ B_H + |μ| :=
        (abs_sub _ _).trans (add_le_add (hH_bd W) le_rfl)
      have hm := mul_le_mul_of_nonneg_left htri hw_pos.le
      have hnn : 0 ≤ Δ_good * W_d W := mul_nonneg hΔ_nn hw_pos.le
      linarith
  have hp_int : (∫ W, W_d W * ind_c W ∂(linkHaar4D G (cube4 M))) ≤ p_ball * Z_d := by
    unfold dressedCoarseExpect at hp_le
    change (∫ W, W_d W * ind_c W ∂(linkHaar4D G (cube4 M))) / Z_d ≤ p_ball at hp_le
    exact (div_le_iff₀ hZd_pos).mp hp_le
  calc |∫ W, W_d W * (H W - μ) ∂(linkHaar4D G (cube4 M))|
      ≤ ∫ W, |W_d W * (H W - μ)| ∂(linkHaar4D G (cube4 M)) := abs_integral_le_integral_abs
    _ ≤ ∫ W, (Δ_good * W_d W + (B_H + |μ|) * (W_d W * ind_c W))
          ∂(linkHaar4D G (cube4 M)) :=
        integral_mono
          (integrable_continuous_linkHaar4D G (hWd_cont.mul (hH_cont.sub continuous_const)).abs)
          (((integrable_continuous_linkHaar4D G hWd_cont).const_mul Δ_good).add
            (hind_int.const_mul (B_H + |μ|))) hpt
    _ = Δ_good * Z_d + (B_H + |μ|) * ∫ W, W_d W * ind_c W ∂(linkHaar4D G (cube4 M)) := by
        rw [integral_add ((integrable_continuous_linkHaar4D G hWd_cont).const_mul Δ_good)
          (hind_int.const_mul (B_H + |μ|)), integral_const_mul, integral_const_mul]
        rfl
    _ ≤ Δ_good * Z_d + (B_H + |μ|) * (p_ball * Z_d) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hp_int (by positivity))
    _ = (Δ_good + (B_H + |μ|) * p_ball) * Z_d := by ring

/-- **USCC3b (`dressedCoarseCumulant4_ball_goodEvent_and_gauss_le`):**
    **`M_c⁴`-Free Coarse-Ball Perturbed Multi-Channel Gaussian Cumulant Weld:**
    Across ALL coarse torus sides `M : ℕ [NeZero M]` (`M = M_c → ∞`), whenever four continuous
    coarse observables `Φ : Fin 4 → (Link4D (cube4 M) → G) → ℝ` (`|Φ i V| ≤ B_obs`) read only
    links inside a fixed-radius coarse ball `ballLinkPred M R_b z_box`, and on a measurable
    coarse-collar small-field event `G_ball` (`dressedCoarseExpect ... (G_ballᶜ.indicator 1) ≤
    p_ball`) each boundary `W ∈ G_ball` admits a small-domain perturbed density `w W` on `S_dom ⊆
    (Fin N_g × I_ball) → ℝ` around `Q_blk = blockDiagColorMat N_g Q_ball` (`UCPB3a` + `UCPB2a`),
    `dressedCoarseCumulant4` matches `16 * N_g` times the 3-cycle trace of
    `interChanCovMat Q_ball ℓ` up to `η₄ + 3 * (2 * M₂ + η₂) * η₂` — with **zero `M⁴` factor**! -/
theorem dressedCoarseCumulant4_ball_goodEvent_and_gauss_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β_eff c_rect : ℝ)
    (M R_b : ℕ) [NeZero M] (z_box : Site4D (cube4 M))
    {r₀ : ℕ} {Φ_loc : (PatchLinkIdx r₀ → G) → ℝ} (hΦ_loc : Continuous Φ_loc)
    {Φ : Fin 4 → (Link4D (cube4 M) → G) → ℝ} (hΦ_cont : ∀ i, Continuous (Φ i))
    {B_obs : ℝ} (hB_nn : 0 ≤ B_obs)
    (hΦ_bd : ∀ (i : Fin 4) (V : Link4D (cube4 M) → G), |Φ i V| ≤ B_obs)
    {G_ball : Set (Link4D (cube4 M) → G)} (hG_meas : MeasurableSet G_ball)
    {p_ball : ℝ} (_hp_nn : 0 ≤ p_ball)
    (hp_le : dressedCoarseExpect G s β_eff c_rect (cube4 M) Φ_loc
      (G_ballᶜ.indicator fun _ ↦ (1 : ℝ)) ≤ p_ball)
    {I_ball J : Type*} [Fintype I_ball] [DecidableEq I_ball] [Fintype J]
    (N_g : ℕ) (Q_ball : Matrix I_ball I_ball ℝ) (hQ : Q_ball.IsHermitian)
    {c_min : ℝ} (hc : 0 < c_min)
    (hcoerc : ∀ u : I_ball → ℝ, c_min * (∑ i : I_ball, (u i) ^ 2) ≤ quadFormMat Q_ball u)
    (ℓ : Fin 4 → J → I_ball → ℝ)
    {S_dom : Set ((Fin N_g × I_ball) → ℝ)} (hS_meas : MeasurableSet S_dom)
    (w : (Link4D (cube4 M) → G) → ((Fin N_g × I_ball) → ℝ) → ℝ)
    {δ_anh ε_tail M₂ M₄ ε₂ ε₄ ε_bch2 ε_bch4 : ℝ}
    (hδ_nn : 0 ≤ δ_anh) (hεt_nn : 0 ≤ ε_tail) (hεt_half : ε_tail ≤ 1 / 2)
    (hM₂_nn : 0 ≤ M₂) (hM₄_nn : 0 ≤ M₄) (_hε₂_nn : 0 ≤ ε₂) (_hε₄_nn : 0 ≤ ε₄)
    (hbch2_nn : 0 ≤ ε_bch2) (hbch4_nn : 0 ≤ ε_bch4)
    (htail : (∫ v in S_domᶜ,
        Real.exp (-(1 / 2 : ℝ) * quadFormMat (blockDiagColorMat N_g Q_ball) v)) /
        multidimGaussZ (blockDiagColorMat N_g Q_ball) ≤ ε_tail)
    (hgauss_mom :
      let Q_blk := blockDiagColorMat N_g Q_ball
      let Φ_g := fun (r : Fin 4) (v : (Fin N_g × I_ball) → ℝ) ↦
        gaussColorMultiChanQuad Q_ball N_g (ℓ r) v
      gaussFullExpect Q_blk (fun v ↦ |∏ r : Fin 4, Φ_g r v|) ≤ M₄ ∧
      (∫ v in S_domᶜ, |∏ r : Fin 4, Φ_g r v| *
          Real.exp (-(1 / 2 : ℝ) * quadFormMat Q_blk v)) / multidimGaussZ Q_blk ≤ ε₄ ∧
      ∀ i j : Fin 4, i < j →
        gaussFullExpect Q_blk (fun v ↦ |Φ_g i v * Φ_g j v|) ≤ M₂ ∧
        (∫ v in S_domᶜ, |Φ_g i v * Φ_g j v| *
            Real.exp (-(1 / 2 : ℝ) * quadFormMat Q_blk v)) / multidimGaussZ Q_blk ≤ ε₂)
    (hgood_ball : ∀ W ∈ G_ball,
      let Q_blk := blockDiagColorMat N_g Q_ball
      let Φ_g := fun (r : Fin 4) (v : (Fin N_g × I_ball) → ℝ) ↦
        gaussColorMultiChanQuad Q_ball N_g (ℓ r) v
      IntegrableOn (w W) S_dom volume ∧
      (∀ v ∈ S_dom,
        Real.exp (-δ_anh) * Real.exp (-(1 / 2 : ℝ) * quadFormMat Q_blk v) ≤ w W v) ∧
      (∀ v ∈ S_dom,
        w W v ≤ Real.exp δ_anh * Real.exp (-(1 / 2 : ℝ) * quadFormMat Q_blk v)) ∧
      IntegrableOn (fun v ↦ (∏ r : Fin 4, Φ_g r v) * w W v) S_dom volume ∧
      (∀ i j : Fin 4, i < j →
        IntegrableOn (fun v ↦ (Φ_g i v * Φ_g j v) * w W v) S_dom volume) ∧
      |dressedBallCondExpect G s β_eff c_rect M R_b z_box Φ_loc (fun V ↦ ∏ i : Fin 4, Φ i V) W -
          pertDomExpect S_dom (w W) (fun v ↦ ∏ r : Fin 4, Φ_g r v)| ≤ ε_bch4 ∧
      (∀ i j : Fin 4, i < j →
        |dressedBallCondExpect G s β_eff c_rect M R_b z_box Φ_loc (fun V ↦ Φ i V * Φ j V) W -
            pertDomExpect S_dom (w W) (fun v ↦ Φ_g i v * Φ_g j v)| ≤ ε_bch2)) :
    let M_cov := interChanCovMat Q_ball ℓ
    let Δ₂ := 2 * Real.exp δ_anh * ((2 * (Real.exp δ_anh - 1) + ε_tail) * M₂ + ε₂)
    let Δ₄ := 2 * Real.exp δ_anh * ((2 * (Real.exp δ_anh - 1) + ε_tail) * M₄ + ε₄)
    let η₂ := ε_bch2 + Δ₂ + (B_obs ^ 2 + M₂) * p_ball
    let η₄ := ε_bch4 + Δ₄ + (B_obs ^ 4 + M₄) * p_ball
    |dressedCoarseCumulant4 G s β_eff c_rect (cube4 M) Φ_loc Φ -
        16 * (N_g : ℝ) *
          ((M_cov 0 1 * M_cov 1 2 * M_cov 2 3 * M_cov 3 0).trace +
            (M_cov 0 1 * M_cov 1 3 * M_cov 3 2 * M_cov 2 0).trace +
            (M_cov 0 2 * M_cov 2 1 * M_cov 1 3 * M_cov 3 0).trace)| ≤
      η₄ + 3 * (2 * M₂ + η₂) * η₂ := by
  intro M_cov Δ₂ Δ₄ η₂ η₄
  set Q_blk := blockDiagColorMat N_g Q_ball
  let Φ_g : Fin 4 → ((Fin N_g × I_ball) → ℝ) → ℝ :=
    fun r v ↦ gaussColorMultiChanQuad Q_ball N_g (ℓ r) v
  have hQ_blk_herm : Q_blk.IsHermitian := by
    ext ⟨a, i⟩ ⟨b, j⟩
    simp only [Q_blk, Matrix.conjTranspose_apply, star_trivial, blockDiagColorMat]
    by_cases hab : b = a
    · subst hab; simp only [↓reduceIte]
      have h := congrFun (congrFun hQ i) j
      simpa [Matrix.conjTranspose_apply, star_trivial] using h
    · have hba : a ≠ b := fun h ↦ hab h.symm
      simp [hab, hba]
  have hQ_blk_coerc : ∀ v : (Fin N_g × I_ball) → ℝ,
      c_min * (∑ p : Fin N_g × I_ball, (v p) ^ 2) ≤ quadFormMat Q_blk v := by
    intro v
    have hq : quadFormMat Q_blk v = ∑ a : Fin N_g, quadFormMat Q_ball (fun i ↦ v (a, i)) := by
      unfold Q_blk quadFormMat blockDiagColorMat
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hba; simp [hba.symm]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    rw [hq, Fintype.sum_prod_type, Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ ↦ hcoerc (fun i ↦ v (a, i))
  obtain ⟨hdet_pos, hint_W₀, hZ₀_eq⟩ :=
    gaussian_multidim_integral_eq_det Q_blk hQ_blk_herm hc hQ_blk_coerc
  have hZ₀_pos : 0 < multidimGaussZ Q_blk := by
    rw [hZ₀_eq]
    exact div_pos (pow_pos (Real.sqrt_pos.mpr (by positivity)) _) (Real.sqrt_pos.mpr hdet_pos)
  -- Integrability of polynomial * Gaussian on `(Fin N_g × I_ball) → ℝ`:
  have hQ_half_herm : ((1 / 2 : ℝ) • Q_blk).IsHermitian := by
    ext p q
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, star_trivial, smul_eq_mul]
    have h := congrFun (congrFun hQ_blk_herm p) q
    simpa [Matrix.conjTranspose_apply, star_trivial] using h
  have hsm_q : ∀ v, quadFormMat ((1 / 2 : ℝ) • Q_blk) v = (1 / 2 : ℝ) * quadFormMat Q_blk v := by
    intro v; unfold quadFormMat; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ ↦ by simp [smul_eq_mul]; ring
  have hcoerc_half : ∀ v, (c_min / 2) * (∑ p, (v p) ^ 2) ≤ quadFormMat ((1 / 2 : ℝ) • Q_blk) v :=
    fun v ↦ by rw [hsm_q v]; linarith [hQ_blk_coerc v]
  obtain ⟨-, hint_half, -⟩ :=
    gaussian_multidim_integral_eq_det ((1 / 2 : ℝ) • Q_blk) hQ_half_herm (half_pos hc) hcoerc_half
  have hint_dom : Integrable
      (fun v ↦ Real.exp (-(1 / 4 : ℝ) * quadFormMat Q_blk v)) volume := by
    refine hint_half.congr (Eventually.of_forall fun v ↦ ?_)
    change Real.exp (-(1 / 2 : ℝ) * quadFormMat ((1 / 2 : ℝ) • Q_blk) v) = _
    rw [hsm_q v]; congr 1; ring
  have hΦg_int_single : ∀ r : Fin 4, ∃ C_r : ℝ, 0 < C_r ∧ Continuous (Φ_g r) ∧
      ∀ v, |Φ_g r v| ≤ C_r * (1 + quadFormMat Q_blk v / 16) := by
    intro r
    have hcont_r : Continuous (Φ_g r) := by
      dsimp only [Φ_g]; unfold gaussColorMultiChanQuad gaussCentredSq
      refine continuous_finsetSum _ fun a _ ↦ continuous_finsetSum _ fun α _ ↦ ?_
      exact ((continuous_finsetSum _ fun i _ ↦
        continuous_const.mul (continuous_apply (a, i))).pow 2).sub continuous_const
    let W_r : ℝ := ∑ a : Fin N_g, ∑ α : J, ∑ i : I_ball, (ℓ r α i) ^ 2
    let c_r : ℝ := ∑ a : Fin N_g, ∑ α : J, |dotProduct (ℓ r α) (Q_ball⁻¹.mulVec (ℓ r α))|
    let C_r : ℝ := 16 * (W_r / c_min) + c_r + 1
    have hW_nn : 0 ≤ W_r := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hc_nn : 0 ≤ c_r := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    refine ⟨C_r, by dsimp [C_r]; positivity, hcont_r, fun v ↦ ?_⟩
    set q := quadFormMat Q_blk v
    have hq_nn : 0 ≤ q := le_trans (mul_nonneg hc.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      (hQ_blk_coerc v)
    have hv_le : ∑ p : Fin N_g × I_ball, (v p) ^ 2 ≤ q / c_min :=
      (le_div_iff₀ hc).mpr (by linarith [hQ_blk_coerc v])
    dsimp only [Φ_g]; unfold gaussColorMultiChanQuad
    have hsum_le : |∑ a : Fin N_g, ∑ α : J, gaussCentredSq Q_ball (ℓ r α) (fun i ↦ v (a, i))| ≤
        (W_r / c_min) * q + c_r := by
      calc |∑ a : Fin N_g, ∑ α : J, gaussCentredSq Q_ball (ℓ r α) (fun i ↦ v (a, i))|
          ≤ ∑ a : Fin N_g, ∑ α : J, |gaussCentredSq Q_ball (ℓ r α) (fun i ↦ v (a, i))| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun a _ ↦ Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ a : Fin N_g, ∑ α : J,
              (((∑ i : I_ball, (ℓ r α i) ^ 2) / c_min) * q +
                |dotProduct (ℓ r α) (Q_ball⁻¹.mulVec (ℓ r α))|) := by
            refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun α _ ↦ ?_
            unfold gaussCentredSq
            have hcs : (dotProduct (ℓ r α) (fun i ↦ v (a, i))) ^ 2 ≤
                (∑ i : I_ball, (ℓ r α i) ^ 2) * ∑ i : I_ball, (v (a, i)) ^ 2 :=
              Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (ℓ r α) (fun i ↦ v (a, i))
            have hva : (∑ i : I_ball, (v (a, i)) ^ 2) ≤ q / c_min := by
              refine le_trans ?_ hv_le
              rw [Fintype.sum_prod_type]
              exact Finset.single_le_sum (f := fun b : Fin N_g ↦ ∑ i : I_ball, (v (b, i)) ^ 2)
                (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ a)
            have h1 : (dotProduct (ℓ r α) (fun i ↦ v (a, i))) ^ 2 ≤
                ((∑ i : I_ball, (ℓ r α i) ^ 2) / c_min) * q := by
              have hm := hcs.trans (mul_le_mul_of_nonneg_left hva
                (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
              have hrew : (∑ i : I_ball, (ℓ r α i) ^ 2) * (q / c_min) =
                  ((∑ i : I_ball, (ℓ r α i) ^ 2) / c_min) * q := by ring
              rwa [hrew] at hm
            have hsub := (abs_sub (dotProduct (ℓ r α) (fun i ↦ v (a, i)) ^ 2)
              (dotProduct (ℓ r α) (Q_ball⁻¹.mulVec (ℓ r α)))).trans
              (by rw [abs_of_nonneg (sq_nonneg _)])
            linarith
        _ = (W_r / c_min) * q + c_r := by
            simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div]
            rfl
    dsimp only [C_r]
    have hw0 : 0 ≤ W_r / c_min := div_nonneg hW_nn hc.le
    have hcq : 0 ≤ (c_r + 1) * (q / 16) := by positivity
    have hexp : (16 * (W_r / c_min) + c_r + 1) * (1 + q / 16) =
        (W_r / c_min) * q + c_r + 16 * (W_r / c_min) + 1 + (c_r + 1) * (q / 16) := by ring
    linarith
  obtain ⟨C0, hC0, hc0, hb0⟩ := hΦg_int_single 0
  obtain ⟨C1, hC1, hc1, hb1⟩ := hΦg_int_single 1
  obtain ⟨C2, hC2, hc2, hb2⟩ := hΦg_int_single 2
  obtain ⟨C3, hC3, hc3, hb3⟩ := hΦg_int_single 3
  let C_max := max (max C0 C1) (max C2 C3)
  have hCm_pos : 0 < C_max := lt_of_lt_of_le hC0 ((le_max_left _ _).trans (le_max_left _ _))
  have hb_all : ∀ r : Fin 4, Continuous (Φ_g r) ∧
      ∀ v, |Φ_g r v| ≤ C_max * (1 + quadFormMat Q_blk v / 16) := by
    intro r
    have hq_fac : ∀ v, 0 ≤ 1 + quadFormMat Q_blk v / 16 := fun v ↦ by
      have hq := le_trans (mul_nonneg hc.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
        (hQ_blk_coerc v)
      linarith
    fin_cases r
    · exact ⟨hc0, fun v ↦ (hb0 v).trans (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_max_left _ _)) (hq_fac v))⟩
    · exact ⟨hc1, fun v ↦ (hb1 v).trans (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_max_left _ _)) (hq_fac v))⟩
    · exact ⟨hc2, fun v ↦ (hb2 v).trans (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_max_right _ _)) (hq_fac v))⟩
    · exact ⟨hc3, fun v ↦ (hb3 v).trans (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_max_right _ _)) (hq_fac v))⟩
  have hw0_cont : Continuous (fun v ↦ Real.exp (-(1 / 2 : ℝ) * quadFormMat Q_blk v)) :=
    Real.continuous_exp.comp (continuous_const.mul
      (continuous_finsetSum _ fun p _ ↦ continuous_finsetSum _ fun q _ ↦
        ((continuous_apply p).mul continuous_const).mul (continuous_apply q)))
  have hint_4_0 : Integrable (fun v ↦ (∏ r : Fin 4, Φ_g r v) *
      Real.exp (-(1 / 2 : ℝ) * quadFormMat Q_blk v)) volume := by
    refine (hint_dom.const_mul (C_max ^ 4)).mono'
      ((continuous_finsetProd Finset.univ fun r _ ↦ (hb_all r).1).mul
        hw0_cont).aestronglyMeasurable
      (Eventually.of_forall fun v ↦ ?_)
    set q := quadFormMat Q_blk v
    have hq_nn : 0 ≤ q := le_trans (mul_nonneg hc.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      (hQ_blk_coerc v)
    have hp4 : |∏ r : Fin 4, Φ_g r v| ≤ C_max ^ 4 * (1 + q / 16) ^ 4 := by
      rw [Finset.abs_prod]
      calc (∏ r : Fin 4, |Φ_g r v|)
          ≤ ∏ _r : Fin 4, (C_max * (1 + q / 16)) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun r _ ↦ (hb_all r).2 v
        _ = C_max ^ 4 * (1 + q / 16) ^ 4 := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow]
    have hexp4 : (1 + q / 16) ^ 4 ≤ Real.exp (q / 4) := by
      have h1 : 1 + q / 16 ≤ Real.exp (q / 16) := by linarith [Real.add_one_le_exp (q / 16)]
      calc (1 + q / 16) ^ 4 ≤ (Real.exp (q / 16)) ^ 4 := pow_le_pow_left₀ (by positivity) h1 4
        _ = Real.exp (((4 : ℕ) : ℝ) * (q / 16)) := (Real.exp_nat_mul _ 4).symm
        _ = Real.exp (q / 4) := by congr 1; push_cast; ring
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |∏ r : Fin 4, Φ_g r v| * Real.exp (-(1 / 2 : ℝ) * q)
        ≤ (C_max ^ 4 * Real.exp (q / 4)) * Real.exp (-(1 / 2 : ℝ) * q) :=
          mul_le_mul_of_nonneg_right
            (hp4.trans (mul_le_mul_of_nonneg_left hexp4 (pow_nonneg hCm_pos.le 4)))
            (Real.exp_pos _).le
      _ = C_max ^ 4 * Real.exp (-(1 / 4 : ℝ) * q) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hint_2_0 : ∀ i j : Fin 4, Integrable (fun v ↦ (Φ_g i v * Φ_g j v) *
      Real.exp (-(1 / 2 : ℝ) * quadFormMat Q_blk v)) volume := by
    intro i j
    refine (hint_dom.const_mul (C_max ^ 2)).mono'
      (((hb_all i).1.mul (hb_all j).1).mul hw0_cont).aestronglyMeasurable
      (Eventually.of_forall fun v ↦ ?_)
    set q := quadFormMat Q_blk v
    have hq_nn : 0 ≤ q := le_trans (mul_nonneg hc.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      (hQ_blk_coerc v)
    have hp2 : |Φ_g i v * Φ_g j v| ≤ C_max ^ 2 * (1 + q / 16) ^ 2 := by
      rw [abs_mul]
      calc |Φ_g i v| * |Φ_g j v|
          ≤ (C_max * (1 + q / 16)) * (C_max * (1 + q / 16)) :=
            mul_le_mul ((hb_all i).2 v) ((hb_all j).2 v) (abs_nonneg _) (by positivity)
        _ = C_max ^ 2 * (1 + q / 16) ^ 2 := by ring
    have hexp2 : (1 + q / 16) ^ 2 ≤ Real.exp (q / 4) := by
      have h1 : 1 + q / 16 ≤ Real.exp (q / 16) := by linarith [Real.add_one_le_exp (q / 16)]
      calc (1 + q / 16) ^ 2 ≤ (Real.exp (q / 16)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        _ = Real.exp (((2 : ℕ) : ℝ) * (q / 16)) := (Real.exp_nat_mul _ 2).symm
        _ ≤ Real.exp (q / 4) := Real.exp_le_exp.mpr (by push_cast; linarith)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |Φ_g i v * Φ_g j v| * Real.exp (-(1 / 2 : ℝ) * q)
        ≤ (C_max ^ 2 * Real.exp (q / 4)) * Real.exp (-(1 / 2 : ℝ) * q) :=
          mul_le_mul_of_nonneg_right
            (hp2.trans (mul_le_mul_of_nonneg_left hexp2 (sq_nonneg C_max)))
            (Real.exp_pos _).le
      _ = C_max ^ 2 * Real.exp (-(1 / 4 : ℝ) * q) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  -- Gaussian target moments `μ₄` and `μ₂ i j`:
  set μ₄ := gaussFullExpect Q_blk (fun v ↦ ∏ r : Fin 4, Φ_g r v)
  let μ₂ (i j : Fin 4) : ℝ := gaussFullExpect Q_blk (fun v ↦ Φ_g i v * Φ_g j v)
  have hμ₄_abs : |μ₄| ≤ M₄ := by
    refine le_trans ?_ hgauss_mom.1
    unfold μ₄ gaussFullExpect
    rw [abs_div, abs_of_pos hZ₀_pos]
    refine div_le_div_of_nonneg_right ?_ hZ₀_pos.le
    calc |∫ v, (∏ r : Fin 4, Φ_g r v) * Real.exp (-(1 / 2 : ℝ) * quadFormMat Q_blk v)|
        ≤ ∫ v, ‖(∏ r : Fin 4, Φ_g r v) * Real.exp (-(1 / 2 : ℝ) * quadFormMat Q_blk v)‖ :=
          (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
      _ = ∫ v, |∏ r : Fin 4, Φ_g r v| * Real.exp (-(1 / 2 : ℝ) * quadFormMat Q_blk v) :=
          integral_congr_ae (Eventually.of_forall fun v ↦ by
            simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)])
  have hμ₂_abs : ∀ i j : Fin 4, i < j → |μ₂ i j| ≤ M₂ := by
    intro i j hij
    refine le_trans ?_ (hgauss_mom.2.2 i j hij).1
    unfold μ₂ gaussFullExpect
    rw [abs_div, abs_of_pos hZ₀_pos]
    refine div_le_div_of_nonneg_right ?_ hZ₀_pos.le
    calc |∫ v, (Φ_g i v * Φ_g j v) * Real.exp (-(1 / 2 : ℝ) * quadFormMat Q_blk v)|
        ≤ ∫ v, ‖(Φ_g i v * Φ_g j v) * Real.exp (-(1 / 2 : ℝ) * quadFormMat Q_blk v)‖ :=
          (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
      _ = ∫ v, |Φ_g i v * Φ_g j v| * Real.exp (-(1 / 2 : ℝ) * quadFormMat Q_blk v) :=
          integral_congr_ae (Eventually.of_forall fun v ↦ by
            simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)])
  -- Tower law `dressedCoarseExpect Ψ = dressedCoarseExpect (dressedBallCondExpect Ψ)`:
  have htower : ∀ {Ψ : (Link4D (cube4 M) → G) → ℝ}, Continuous Ψ →
      dressedCoarseExpect G s β_eff c_rect (cube4 M) Φ_loc Ψ =
        dressedCoarseExpect G s β_eff c_rect (cube4 M) Φ_loc
          (dressedBallCondExpect G s β_eff c_rect M R_b z_box Φ_loc Ψ) := by
    intro Ψ hΨ
    have h1 := dressedCoarseExpect_mul_dressedBallCondExpect_eq G hs β_eff c_rect
      (R_b := R_b) z_box hΦ_loc (G_ext := fun _ ↦ 1) continuous_const hΨ (fun _ _ _ ↦ rfl)
    simpa only [one_mul] using h1
  obtain ⟨-, -, hcond_c⟩ :=
    dressedBallCondPartition_pos_and_continuous G hs β_eff c_rect M R_b z_box hΦ_loc
  have hexp_sub_nn : 0 ≤ Real.exp δ_anh - 1 := by linarith [Real.one_le_exp hδ_nn]
  have hΔ₄_nn : 0 ≤ Δ₄ := by dsimp only [Δ₄]; positivity
  have hΔ₂_nn : 0 ≤ Δ₂ := by dsimp only [Δ₂]; positivity
  -- Bound 4-point expectation against `μ₄`:
  have hd4_le : |dressedCoarseExpect G s β_eff c_rect (cube4 M) Φ_loc
        (fun V ↦ ∏ i : Fin 4, Φ i V) - μ₄| ≤ η₄ := by
    have h4_cont : Continuous (fun V : Link4D (cube4 M) → G ↦ ∏ i : Fin 4, Φ i V) :=
      continuous_finsetProd Finset.univ fun i _ ↦ hΦ_cont i
    rw [htower h4_cont]
    have h4_bd : ∀ V : Link4D (cube4 M) → G, |∏ i : Fin 4, Φ i V| ≤ B_obs ^ 4 := fun V ↦ by
      rw [Finset.abs_prod]
      calc (∏ i : Fin 4, |Φ i V|)
          ≤ ∏ _i : Fin 4, B_obs := Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
              fun i _ ↦ hΦ_bd i V
        _ = B_obs ^ 4 := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hgood4 : ∀ W ∈ G_ball,
        |dressedBallCondExpect G s β_eff c_rect M R_b z_box Φ_loc
            (fun V ↦ ∏ i : Fin 4, Φ i V) W - μ₄| ≤ ε_bch4 + Δ₄ := by
      intro W hW
      obtain ⟨hw_int, hw_lo, hw_hi, hi4_w, _, hbch4_W, _⟩ := hgood_ball W hW
      have hpert := (smallDomain_perturbed_expect_and_cumulant4_diff_le Q_blk hQ_blk_herm hc
        hQ_blk_coerc hS_meas hw_int hδ_nn hεt_nn hεt_half hw_lo hw_hi htail).2.1
        (fun v ↦ ∏ r : Fin 4, Φ_g r v) ε₄ hint_4_0 hi4_w hgauss_mom.2.1
      have hpert_M : |pertDomExpect S_dom (w W) (fun v ↦ ∏ r : Fin 4, Φ_g r v) - μ₄| ≤ Δ₄ := by
        refine hpert.trans ?_
        dsimp only [Δ₄]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith [mul_le_mul_of_nonneg_left hgauss_mom.1
          (show 0 ≤ 2 * (Real.exp δ_anh - 1) + ε_tail by linarith)]
      have ht := abs_add_le
        (dressedBallCondExpect G s β_eff c_rect M R_b z_box Φ_loc
          (fun V ↦ ∏ i : Fin 4, Φ i V) W -
          pertDomExpect S_dom (w W) (fun v ↦ ∏ r : Fin 4, Φ_g r v))
        (pertDomExpect S_dom (w W) (fun v ↦ ∏ r : Fin 4, Φ_g r v) - μ₄)
      rw [sub_add_sub_cancel] at ht
      linarith
    have hsc := dressedCoarseExpect_goodEvent_scalar_le G hs β_eff c_rect M hΦ_loc hG_meas hp_le
      (hcond_c h4_cont) (pow_nonneg hB_nn 4) (add_nonneg hbch4_nn hΔ₄_nn)
      (abs_dressedBallCondExpect_le G hs β_eff c_rect M R_b z_box hΦ_loc h4_cont h4_bd) hgood4
    refine hsc.trans ?_
    have hp_m := mul_le_mul_of_nonneg_right (add_le_add_left hμ₄_abs (B_obs ^ 4)) _hp_nn
    dsimp only [η₄]
    linarith
  -- Bound each pair expectation `i < j` against `μ₂ i j`:
  have hd2_le : ∀ i j : Fin 4, i < j →
      |dressedCoarseExpect G s β_eff c_rect (cube4 M) Φ_loc (fun V ↦ Φ i V * Φ j V) -
          μ₂ i j| ≤ η₂ := by
    intro i j hij
    have hij_cont : Continuous (fun V : Link4D (cube4 M) → G ↦ Φ i V * Φ j V) :=
      (hΦ_cont i).mul (hΦ_cont j)
    rw [htower hij_cont]
    have hij_bd : ∀ V : Link4D (cube4 M) → G, |Φ i V * Φ j V| ≤ B_obs ^ 2 := fun V ↦ by
      rw [abs_mul]
      calc |Φ i V| * |Φ j V| ≤ B_obs * B_obs :=
            mul_le_mul (hΦ_bd i V) (hΦ_bd j V) (abs_nonneg _) hB_nn
        _ = B_obs ^ 2 := (sq B_obs).symm
    have hgood2 : ∀ W ∈ G_ball,
        |dressedBallCondExpect G s β_eff c_rect M R_b z_box Φ_loc
            (fun V ↦ Φ i V * Φ j V) W - μ₂ i j| ≤ ε_bch2 + Δ₂ := by
      intro W hW
      obtain ⟨hw_int, hw_lo, hw_hi, _, hi2_w, _, hbch2_W⟩ := hgood_ball W hW
      have hpert := (smallDomain_perturbed_expect_and_cumulant4_diff_le Q_blk hQ_blk_herm hc
        hQ_blk_coerc hS_meas hw_int hδ_nn hεt_nn hεt_half hw_lo hw_hi htail).2.1
        (fun v ↦ Φ_g i v * Φ_g j v) ε₂ (hint_2_0 i j) (hi2_w i j hij)
        (hgauss_mom.2.2 i j hij).2
      have hpert_M : |pertDomExpect S_dom (w W) (fun v ↦ Φ_g i v * Φ_g j v) - μ₂ i j| ≤ Δ₂ := by
        refine hpert.trans ?_
        dsimp only [Δ₂]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith [mul_le_mul_of_nonneg_left (hgauss_mom.2.2 i j hij).1
          (show 0 ≤ 2 * (Real.exp δ_anh - 1) + ε_tail by linarith)]
      have ht := abs_add_le
        (dressedBallCondExpect G s β_eff c_rect M R_b z_box Φ_loc (fun V ↦ Φ i V * Φ j V) W -
          pertDomExpect S_dom (w W) (fun v ↦ Φ_g i v * Φ_g j v))
        (pertDomExpect S_dom (w W) (fun v ↦ Φ_g i v * Φ_g j v) - μ₂ i j)
      rw [sub_add_sub_cancel] at ht
      linarith [hbch2_W i j hij]
    have hsc := dressedCoarseExpect_goodEvent_scalar_le G hs β_eff c_rect M hΦ_loc hG_meas hp_le
      (hcond_c hij_cont) (sq_nonneg B_obs) (add_nonneg hbch2_nn hΔ₂_nn)
      (abs_dressedBallCondExpect_le G hs β_eff c_rect M R_b z_box hΦ_loc hij_cont hij_bd) hgood2
    refine hsc.trans ?_
    have hp_m := mul_le_mul_of_nonneg_right (add_le_add_left (hμ₂_abs i j hij) (B_obs ^ 2)) _hp_nn
    dsimp only [η₂]
    linarith
  -- Combine with `UCPB2a` (`multidim_gauss_color_multiChan_quad_four_conn_eq`):
  have hη₂_nn : 0 ≤ η₂ := by dsimp only [η₂]; positivity
  have hmul_pair : ∀ (a b a₀ b₀ : ℝ),
      |a - a₀| ≤ η₂ → |b - b₀| ≤ η₂ → |a₀| ≤ M₂ → |b₀| ≤ M₂ →
      |a * b - a₀ * b₀| ≤ (2 * M₂ + η₂) * η₂ := by
    intro a b a₀ b₀ ha hb ha₀ hb₀
    have ha_le : |a| ≤ M₂ + η₂ := by
      have h1 := abs_add_le (a - a₀) a₀
      rw [sub_add_cancel] at h1; linarith
    have hid : a * b - a₀ * b₀ = (a - a₀) * b₀ + a * (b - b₀) := by ring
    rw [hid]
    have ht := abs_add_le ((a - a₀) * b₀) (a * (b - b₀))
    rw [abs_mul, abs_mul] at ht
    have m1 : |a - a₀| * |b₀| ≤ η₂ * M₂ := mul_le_mul ha hb₀ (abs_nonneg _) hη₂_nn
    have m2 : |a| * |b - b₀| ≤ (M₂ + η₂) * η₂ :=
      mul_le_mul ha_le hb (abs_nonneg _) (by linarith)
    have hexp : η₂ * M₂ + (M₂ + η₂) * η₂ = (2 * M₂ + η₂) * η₂ := by ring
    linarith
  have hp1 := hmul_pair _ _ _ _ (hd2_le 0 1 (by decide)) (hd2_le 2 3 (by decide))
    (hμ₂_abs 0 1 (by decide)) (hμ₂_abs 2 3 (by decide))
  have hp2 := hmul_pair _ _ _ _ (hd2_le 0 2 (by decide)) (hd2_le 1 3 (by decide))
    (hμ₂_abs 0 2 (by decide)) (hμ₂_abs 1 3 (by decide))
  have hp3 := hmul_pair _ _ _ _ (hd2_le 0 3 (by decide)) (hd2_le 1 2 (by decide))
    (hμ₂_abs 0 3 (by decide)) (hμ₂_abs 1 2 (by decide))
  have hucpb2a := multidim_gauss_color_multiChan_quad_four_conn_eq N_g Q_ball hQ hc hcoerc ℓ
  dsimp only at hucpb2a
  change |dressedCoarseCumulant4 G s β_eff c_rect (cube4 M) Φ_loc Φ -
      16 * (N_g : ℝ) *
        ((M_cov 0 1 * M_cov 1 2 * M_cov 2 3 * M_cov 3 0).trace +
          (M_cov 0 1 * M_cov 1 3 * M_cov 3 2 * M_cov 2 0).trace +
          (M_cov 0 2 * M_cov 2 1 * M_cov 1 3 * M_cov 3 0).trace)| ≤ _
  rw [← hucpb2a]
  unfold dressedCoarseCumulant4 gaussFullCumulant4
  set d4 := dressedCoarseExpect G s β_eff c_rect (cube4 M) Φ_loc (fun V ↦ ∏ i : Fin 4, Φ i V) - μ₄
  set dp1 := dressedCoarseExpect G s β_eff c_rect (cube4 M) Φ_loc (fun V ↦ Φ 0 V * Φ 1 V) *
      dressedCoarseExpect G s β_eff c_rect (cube4 M) Φ_loc (fun V ↦ Φ 2 V * Φ 3 V) -
    μ₂ 0 1 * μ₂ 2 3
  set dp2 := dressedCoarseExpect G s β_eff c_rect (cube4 M) Φ_loc (fun V ↦ Φ 0 V * Φ 2 V) *
      dressedCoarseExpect G s β_eff c_rect (cube4 M) Φ_loc (fun V ↦ Φ 1 V * Φ 3 V) -
    μ₂ 0 2 * μ₂ 1 3
  set dp3 := dressedCoarseExpect G s β_eff c_rect (cube4 M) Φ_loc (fun V ↦ Φ 0 V * Φ 3 V) *
      dressedCoarseExpect G s β_eff c_rect (cube4 M) Φ_loc (fun V ↦ Φ 1 V * Φ 2 V) -
    μ₂ 0 3 * μ₂ 1 2
  have hcomb :
      (dressedCoarseExpect G s β_eff c_rect (cube4 M) Φ_loc (fun V ↦ ∏ i : Fin 4, Φ i V) -
          dressedCoarseExpect G s β_eff c_rect (cube4 M) Φ_loc (fun V ↦ Φ 0 V * Φ 1 V) *
            dressedCoarseExpect G s β_eff c_rect (cube4 M) Φ_loc (fun V ↦ Φ 2 V * Φ 3 V) -
          dressedCoarseExpect G s β_eff c_rect (cube4 M) Φ_loc (fun V ↦ Φ 0 V * Φ 2 V) *
            dressedCoarseExpect G s β_eff c_rect (cube4 M) Φ_loc (fun V ↦ Φ 1 V * Φ 3 V) -
          dressedCoarseExpect G s β_eff c_rect (cube4 M) Φ_loc (fun V ↦ Φ 0 V * Φ 3 V) *
            dressedCoarseExpect G s β_eff c_rect (cube4 M) Φ_loc (fun V ↦ Φ 1 V * Φ 2 V)) -
        (gaussFullExpect Q_blk (fun v ↦ ∏ r : Fin 4, Φ_g r v) -
          gaussFullExpect Q_blk (fun v ↦ Φ_g 0 v * Φ_g 1 v) *
            gaussFullExpect Q_blk (fun v ↦ Φ_g 2 v * Φ_g 3 v) -
          gaussFullExpect Q_blk (fun v ↦ Φ_g 0 v * Φ_g 2 v) *
            gaussFullExpect Q_blk (fun v ↦ Φ_g 1 v * Φ_g 3 v) -
          gaussFullExpect Q_blk (fun v ↦ Φ_g 0 v * Φ_g 3 v) *
            gaussFullExpect Q_blk (fun v ↦ Φ_g 1 v * Φ_g 2 v)) =
      ((d4 - dp1) - dp2) - dp3 := by
    dsimp only [d4, dp1, dp2, dp3, μ₄, μ₂]; ring
  rw [hcomb]
  have s1 := abs_sub ((d4 - dp1) - dp2) dp3
  have s2 := abs_sub (d4 - dp1) dp2
  have s3 := abs_sub d4 dp1
  linarith

/-! ## Part 4 (`USCC4`): Source-Carrying + Mandatory-Cover + Coarse-Ball Intrinsic `hUrsell4_lb`
(`(2B)`) & Turnkey Layer-2A + Layer-2B Scalar UV Weld -/

/-- **USCC4a (`faithful_hUrsell4_lb_of_sourceCarrying_mandatoryCover_and_ballGauss`):**
    Welds:
    1. **Collins–Duncan–Joglekar 2-Loop Jacobian (`USCC1b`)** — discharging `hε_jac` of `UCPB4b`
       directly from `c₂_eff * log 2 / β_{s₁+j}² + ρ_2loop m j` (`0` `O(1/β)` 1-loop error);
    2. **`16^m`-Free `L^4`/`L^8` Pyramid Good-Event Transfer (`UCPB4b`)**; and
    3. **`M_c⁴`-Free Mandatory-Cover Coarse Transfer (`USCC2a`)** from `iterCoarseCumulant4` to
       `dressedCoarseCumulant4` (which `USCC3b` localizes to a fixed-radius coarse ball),
    delivering `∃ δ4_F > 0, ∀ᶠ m in atTop,
      δ4_F ≤ ‖ursellCumulant4 (faithfulRescaledCubeFam ...) T₀‖`
    directly on `(L_sc, F_sc)`! -/
theorem faithful_hUrsell4_lb_of_sourceCarrying_mandatoryCover_and_ballGauss
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    {β_sc₁ : ℝ} (hβ_sc₁ : 2 * faithfulOneLoopSlope F_sc ≤ β_sc₁)
    {δβ_sc₁ : ℕ → ℝ} (hδ_sc₁_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc₁ m)
    (K : ℕ → ℕ)
    (s₀ : ℕ) {s₁ R r₀ : ℕ} (hs₁_pos : 1 ≤ s₁) (hR : 1 ≤ R)
    (hscale : 80 * (2 * R + 3) * 2 ^ s₀ ≤ 2 ^ s₁ * M₁)
    (c₂_eff : ℝ) {C_rem : ℝ} (hC_rem : 0 ≤ C_rem)
    (hs₁_large : 1024 * (|c₂_eff| * Real.log 2 + C_rem) ≤
      (faithfulOneLoopSlope F_sc) ^ 2 * (s₁ : ℝ))
    (ρ_2loop aSeq : ℕ → ℕ → ℝ)
    (hρ_2loop : ∀ m j : ℕ, j < m - s₁ →
      |ρ_2loop m j| ≤
        C_rem / (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ (s₁ + j)) ^ 2)
    {g_floor : ℝ} (hg_floor : 0 < g_floor) (g_eff : ℕ → ℝ)
    (β_eff_c c_rect_c z_vac η_wrap η_l1 B_obs : ℕ → ℝ)
    (Φ_loc : ℕ → (PatchLinkIdx r₀ → G_sc) → ℝ)
    (hΦ_loc_cont : ∀ m : ℕ, Continuous (Φ_loc m))
    (R_wrap E_lf : ∀ m : ℕ, (Link4D (cube4 (uvCoarseSide M₁ K s₁ m)) → G_sc) → ℝ)
    (hR_cont : ∀ m : ℕ, Continuous (R_wrap m))
    (hE_cont : ∀ m : ℕ, Continuous (E_lf m))
    (Φ : ∀ m : ℕ, SpacetimeN 4 → Fin 4 →
      (Link4D (cube4 (uvCoarseSide M₁ K s₁ m)) → G_sc) → ℝ)
    (hΦ_cont : ∀ (m : ℕ) (x : SpacetimeN 4) (i : Fin 4), Continuous (Φ m x i))
    (M_8 ε_good p_bad : ℕ → ℝ)
    (G_good : ∀ m : ℕ, SpacetimeN 4 →
      Set (JointTrajCfg G_sc (cube4 (uvCoarseSide M₁ K s₁ m)) (m - s₁)))
    (hdesc_mc : ∀ᶠ m : ℕ in atTop,
      have : NeZero (uvCoarseSide M₁ K s₁ m) :=
        ⟨(twoLoopTorusSide_pos (Nat.pos_of_ne_zero (NeZero.ne M₁)) (fun _ ↦ K m) s₁).ne'⟩
      let M_c := uvCoarseSide M₁ K s₁ m
      let Nc := cube4 M_c
      let r := m - s₁
      let β_m := faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m
      let Z_m := canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m
      let ε_cdj := fun j : ℕ ↦
        c₂_eff * Real.log 2 / (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ (s₁ + j)) ^ 2 +
          ρ_2loop m j
      let ζ := ∏ j ∈ Finset.range r, (1 + ε_cdj j)
      let r_sq := uvOctaveScale ℓ_conf s₀ / 20
      let ε_tot := (ε_good m ^ 4 + 16 * M_8 m ^ 4 * Real.sqrt (p_bad m)) ^ ((1 / 4 : ℝ))
      let ε_tr := 2 * Real.exp (η_wrap m) * (Real.exp (η_wrap m) - 1) + 4 * η_l1 m
      0 < z_vac m ∧ 0 ≤ η_wrap m ∧ 0 ≤ η_l1 m ∧ η_l1 m ≤ 1 / 2 ∧ 0 ≤ B_obs m ∧
      (∀ V : Link4D Nc → G_sc,
        iterStapledBoltzmann4D G_sc F_sc.wilsonPlaq (aSeq m) β_m Nc r V =
          z_vac m * dressedBoltzmann4D F_sc.wilsonPlaq (β_eff_c m) (c_rect_c m)
            (fun V' ↦ localPatchAction4D (Φ_loc m) V' + R_wrap m V') V + E_lf m V) ∧
      (∀ V : Link4D Nc → G_sc, |R_wrap m V| ≤ η_wrap m) ∧
      (∫ V, |E_lf m V| ∂(linkHaar4D G_sc Nc)) ≤
        η_l1 m * (z_vac m * dressedPartition4D G_sc F_sc.wilsonPlaq (β_eff_c m) (c_rect_c m) Nc
          (fun V' ↦ localPatchAction4D (Φ_loc m) V' + R_wrap m V')) ∧
      0 ≤ M_8 m ∧ 0 ≤ ε_good m ∧ 0 ≤ p_bad m ∧
      g_floor ≤ |g_eff m| ∧
      16 * M_8 m ^ 3 * ε_tot ≤
        (1 / 16 : ℝ) * (ymFreeUrsell4 (simpleLieDim L_sc) (squareConfig4D r_sq) * (g_eff m) ^ 4) ∧
      7 * ε_tr * (B_obs m) ^ 4 ≤
        (1 / 32 : ℝ) * (ymFreeUrsell4 (simpleLieDim L_sc) (squareConfig4D r_sq) * (g_eff m) ^ 4) ∧
      ∀ x : SpacetimeN 4,
        (∀ i : Fin 4, (uvPlanarSquareQuadruple4D ℓ_conf hℓ s₀).f i (x i) ≠ 0) →
        let σ_x : Fin 4 → Site4D (scaleBox4D r Nc) :=
          fun i ↦ idxSite (scaleBox4D r Nc) (cellIdx (twoLoopSpacing ℓ_conf M₁ m) 4 x i)
        let g_pyr : Fin 4 → JointTrajCfg G_sc Nc r → ℝ :=
          fun i p ↦ pyrCondExpect G_sc F_sc.wilsonPlaq (aSeq m) β_m M_c r R
            (coarseProjSite r (σ_x i))
            (fun U ↦ Z_m * centred F_sc.wilsonPlaq β_m (scaleBox4D r Nc)
              (plaqCubeCellField F_sc.wilsonPlaq) (σ_x i) U) p.1 p.2
        (∀ (i : Fin 4) (V : Link4D Nc → G_sc), |Φ m x i V| ≤ B_obs m) ∧
        MeasurableSet (G_good m x) ∧
        jointTrajExpect G_sc F_sc.wilsonPlaq (aSeq m) β_m Nc r
            ((G_good m x)ᶜ.indicator fun _ ↦ (1 : ℝ)) ≤ p_bad m ∧
        (∀ i : Fin 4,
          jointTrajExpect G_sc F_sc.wilsonPlaq (aSeq m) β_m Nc r
            (fun p ↦ (g_pyr i p) ^ 8) ≤ M_8 m ^ 8) ∧
        (∀ i : Fin 4,
          jointTrajExpect G_sc F_sc.wilsonPlaq (aSeq m) β_m Nc r
            (fun p ↦ (ζ * Φ m x i p.1) ^ 8) ≤ M_8 m ^ 8) ∧
        (∀ (i : Fin 4) (p : JointTrajCfg G_sc Nc r), p ∈ G_good m x →
          |g_pyr i p - ζ * Φ m x i p.1| ≤ ε_good m) ∧
        |dressedCoarseCumulant4 G_sc F_sc.wilsonPlaq (β_eff_c m) (c_rect_c m) Nc
            (Φ_loc m) (Φ m x) -
            ymFreeUrsell4 (simpleLieDim L_sc) x * (g_eff m) ^ 4| ≤
          (1 / 32 : ℝ) *
            (ymFreeUrsell4 (simpleLieDim L_sc) (squareConfig4D r_sq) * (g_eff m) ^ 4)) :
    let T₀ := uvPlanarSquareQuadruple4D ℓ_conf hℓ s₀
    ∃ δ4_F : ℝ, 0 < δ4_F ∧
      ∀ᶠ m : ℕ in atTop,
        δ4_F ≤ ‖ursellCumulant4
          (faithfulRescaledCubeFam F_sc (twoLoopTorusSide M₁ K) (twoLoopSpacing ℓ_conf M₁)
            (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁)
            (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁)) m) T₀‖ := by
  let C_Z : ℝ := |c₂_eff| * Real.log 2 + C_rem
  have hC_Z : 0 ≤ C_Z := by
    dsimp only [C_Z]
    exact add_nonneg (mul_nonneg (abs_nonneg _) (Real.log_pos one_lt_two).le) hC_rem
  let ε_jac : ℕ → ℕ → ℝ := fun m j ↦
    c₂_eff * Real.log 2 / (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ (s₁ + j)) ^ 2 +
      ρ_2loop m j
  have hε_jac := hasDerivAt_twoLoopFlowIter_and_cdj_jacobian_bound.2.2
    F_sc β_sc₁ δβ_sc₁ s₁ c₂_eff C_rem hC_rem ρ_2loop hρ_2loop
  have hs_sc : Continuous F_sc.wilsonPlaq := F_sc.continuous_wilsonPlaq
  have hM₁_pos : 0 < M₁ := Nat.pos_of_ne_zero (NeZero.ne M₁)
  refine faithful_hUrsell4_lb_of_L8_goodEvent_and_coarse_box L_sc F_sc hℓ hβ_sc₁ hδ_sc₁_lo K s₀
    hs₁_pos hR hscale hC_Z hs₁_large ε_jac aSeq hε_jac hg_floor g_eff Φ hΦ_cont M_8 ε_good p_bad
    G_good ?_
  filter_upwards [hdesc_mc] with m hm
  have : NeZero (uvCoarseSide M₁ K s₁ m) :=
    ⟨(twoLoopTorusSide_pos hM₁_pos (fun _ ↦ K m) s₁).ne'⟩
  obtain ⟨hz_pos, hwrap_nn, hl1_nn, hl1_half, hB_nn, hdens, hR_bd, hE_l1,
    hM8_nn, hεg_nn, hp_nn, hgm, herr_L8, herr_tr, hxm⟩ := hm
  refine ⟨hM8_nn, hεg_nn, hp_nn, hgm, herr_L8, fun x hx ↦ ?_⟩
  obtain ⟨hΦ_bd_x, hG_meas, hp_le, hg8_le, hψ8_le, hgood_x, hdressed_x⟩ := hxm x hx
  have hmc := (coupledCoarseDensity_expect_and_cumulant4_transfer_le G_sc hs_sc (aSeq m)
    (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m) (β_eff_c m) (c_rect_c m)
    (cube4 (uvCoarseSide M₁ K s₁ m)) (m - s₁) r₀ (hΦ_loc_cont m) (hR_cont m) (hE_cont m)
    hz_pos hwrap_nn hl1_nn hl1_half hdens hR_bd hE_l1).2 (hΦ_cont m x) hB_nn hΦ_bd_x
  refine ⟨hG_meas, hp_le, hg8_le, hψ8_le, hgood_x, ?_⟩
  have htri := abs_add_le
    (iterCoarseCumulant4 G_sc F_sc.wilsonPlaq (aSeq m)
      (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m)
      (cube4 (uvCoarseSide M₁ K s₁ m)) (m - s₁) (Φ m x) -
      dressedCoarseCumulant4 G_sc F_sc.wilsonPlaq (β_eff_c m) (c_rect_c m)
        (cube4 (uvCoarseSide M₁ K s₁ m)) (Φ_loc m) (Φ m x))
    (dressedCoarseCumulant4 G_sc F_sc.wilsonPlaq (β_eff_c m) (c_rect_c m)
        (cube4 (uvCoarseSide M₁ K s₁ m)) (Φ_loc m) (Φ m x) -
      ymFreeUrsell4 (simpleLieDim L_sc) x * (g_eff m) ^ 4)
  rw [sub_add_sub_cancel] at htri
  linarith

/-- **USCC4b (`faithful_full_uv_contract_and_quotient_continuum_of_source_and_collar`):**
    Turnkey Layer-2A (`UCCL2` discrete midpoint Symanzik kernel) + Layer-2B (`USCC4a`
    source-carrying CDJ + Mandatory-Cover + coarse-ball `hUrsell4_lb`) + quotient Hasenfratz
    continuum weld (`UPSW4b`) delivering `GroundedYangMills4D G L`, `OSHasMassGap`,
    `ursellCumulant4 S T_u ≠ 0`, and asymptotic freedom on ANY compact connected simple gauge
    group `(G, L)`! -/
theorem faithful_full_uv_contract_and_quotient_continuum_of_source_and_collar
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [SimplyConnectedSpace G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {ρ : ℝ} (hρ : 0 < ρ)
    (Δβ_1loop : ℝ) (f_af_sc : ℝ → ℝ)
    {β_sc : ℝ} {δβ_sc : ℕ → ℝ}
    (hβ_sc : 2 * faithfulOneLoopSlope F_sc ≤ β_sc)
    (hβ_shift : 2 * faithfulOneLoopSlope F_sc ≤ β_sc - Δβ_1loop)
    (hδ_sc_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc m)
    (hδ_sc_zero : Tendsto δβ_sc atTop (𝓝 0))
    (hcold_faithful : ∀ m : ℕ,
      swapDefect4D G_sc F_sc.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F_sc β_sc δβ_sc m) (dyadicConfBase M₀ m) ≤ 1 / 80)
    (s₀ : ℕ)
    (h2A_collar : ∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
      let β_sc_seq := faithfulTwoLoopBetaSchedule F_sc β_sc δβ_sc
      ∃ (C₀_sc : ℝ) (_ : 1 ≤ C₀_sc) (c_uv : ℝ) (_ : 0 < c_uv),
        (∀ (k : ℕ) {δ : ℝ}, 0 < δ →
          ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
            y ∈ ballN k ((twoLoopTorusSide M₀ K m : ℝ) * twoLoopSpacing ℓ_conf M₀ m / 4) →
            |siteCorr F_sc.wilsonPlaq (β_sc_seq m)
              (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
              (faithfulRescaledCubeField F_sc
                (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m)
                (β_sc_seq m) (cube4 (twoLoopTorusSide M₀ K m))) k y| ≤
              C₀_sc ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) ∧
        (∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ {δ R_s : ℝ} (F_s : OffDiagSchwartzSubmodule k),
          IsOffDiagWithSep k δ R_s F_s.1 →
          ∃ (K_iso : ℕ → SpacetimeN k → ℝ) (C_sym C_reg : ℝ) (p_k : ℕ),
            0 ≤ C_sym ∧ 0 ≤ C_reg ∧
            (∀ (m : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (x : SpacetimeN k),
              K_iso m (o4EquivN k Q x) = K_iso m x) ∧
            (∀ (m : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ),
              ContDiff ℝ (2 : ℕ)
                (fun x : SpacetimeN k ↦ schwartzO4N k Q⁻¹ F_s.1 x * ((K_iso m x : ℝ) : ℂ))) ∧
            ∀ᶠ m : ℕ in atTop,
              let a_m := twoLoopSpacing ℓ_conf M₀ m
              let N_m := twoLoopTorusSide M₀ K m
              let φ_m := faithfulRescaledCubeField F_sc
                (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m)
                (β_sc_seq m) (cube4 N_m)
              (∀ (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (x : SpacetimeN k),
                ‖fderiv ℝ (fderiv ℝ
                  (fun z : SpacetimeN k ↦ schwartzO4N k Q⁻¹ F_s.1 z * ((K_iso m z : ℝ) : ℂ))) x‖ ≤
                  C_reg * (1 + |Real.log a_m|) ^ p_k) ∧
              (∀ n : Fin k → Fin 4 → ℤ,
                gridMidpointN a_m k n ∈ offDiagShell4D k δ →
                (∀ i : Fin k, euclidNormSq4 (gridMidpointN a_m k n i) ≤ R_s ^ 2) →
                |siteCorrSites F_sc.wilsonPlaq (β_sc_seq m) (cube4 N_m) φ_m k
                    (fun i ↦ idxSite (cube4 N_m) (n i)) -
                  K_iso m (gridMidpointN a_m k n)| ≤
                  C_sym * a_m ^ 2 * (1 + |Real.log a_m|) ^ p_k)) ∧
        (∀ᶠ m : ℕ in atTop,
          let B := deepUVRefBump4D ℓ_conf hℓ s₀
          let β_m := β_sc_seq m
          ∀ x : SpacetimeN 2,
            (reflPairOffDiag B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos).1 x ≠ 0 →
            c_uv ≤ (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m) ^ 2 *
              siteCorr F_sc.wilsonPlaq β_m
                (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
                (centred F_sc.wilsonPlaq β_m
                  (cube4 (twoLoopTorusSide M₀ K m))
                  (plaqCubeCellField F_sc.wilsonPlaq)) 2 x) ∧
        (∀ ε : ℝ, 0 < ε → ∃ r₀_af : ℝ, 0 < r₀_af ∧
          ∀ (r : ℝ), 0 < r → r ≤ r₀_af → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
          ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
            euclidNormSq4 (x 0) ≤ δ ^ 2 →
            euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
            r ^ 8 * (Real.log (1 / r)) ^ 2 *
              |siteCorr F_sc.wilsonPlaq (β_sc_seq m)
                  (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
                  (faithfulRescaledCubeField F_sc
                    (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m)
                    (β_sc_seq m) (cube4 (twoLoopTorusSide M₀ K m))) 2 x -
                f_af_sc (euclidNorm4 (x 0 - x 1))| ≤ ε))
    (h2B_source_mc : ∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
      ∃ δ4_F : ℝ, 0 < δ4_F ∧
        ∀ᶠ m : ℕ in atTop,
          δ4_F ≤ ‖ursellCumulant4
            (faithfulRescaledCubeFam F_sc (twoLoopTorusSide M₀ K) (twoLoopSpacing ℓ_conf M₀)
              (faithfulTwoLoopBetaSchedule F_sc β_sc δβ_sc)
              (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀)) m)
            (uvPlanarSquareQuadruple4D ℓ_conf hℓ s₀)‖)
    (hsite_diff_ge2 : ∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
      let β_cross := (β_sc - Δβ_1loop) / killingCouplingRatio F_sc L
      let δβ := fun m : ℕ ↦ δβ_sc m / killingCouplingRatio F_sc L
      let β_sc_seq := faithfulTwoLoopBetaSchedule F_sc β_sc δβ_sc
      ∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ {δ : ℝ}, 0 < δ →
        ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
          ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
            (∀ i : Fin n,
              euclidNormSq4 (y i) ≤
                ((twoLoopTorusSide M₀ K m : ℝ) * twoLoopSpacing ℓ_conf M₀ m / 4) ^ 2) →
            |siteCorr L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
                (rescaledCubeField L.carrier
                  (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
                  (twoLoopBetaSchedule G L β_cross δβ m)
                  (cube4 (twoLoopTorusSide M₀ K m))) n y -
              siteCorr F_sc.wilsonPlaq (β_sc_seq m)
                (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
                (faithfulRescaledCubeField F_sc
                  (ρ * canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m)
                  (β_sc_seq m)
                  (cube4 (twoLoopTorusSide M₀ K m))) n y| ≤ ε_seq m) :
    let r_K := killingCouplingRatio F_sc L
    let β_cross := (β_sc - Δβ_1loop) / r_K
    let δβ := fun m : ℕ ↦ δβ_sc m / r_K
    let Λ_YM := transmutedLambdaYM G L ℓ_conf M₀ β_cross
    0 < Λ_YM ∧
    Nonempty (GroundedYangMills4D G L) ∧
    ∃ (K : ℕ → ℕ), Tendsto K atTop atTop ∧
      ∃ (ν₀ : ℕ → ℕ), StrictMono ν₀ ∧
        ∃ (C₀_G : ℝ) (hC₀_G : 1 ≤ C₀_G)
          (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
          (hlaws : OffDiagLimitLaws C₀_G S),
          Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag (hlaws.osHyp hC₀_G))
            (Real.log (20 / 17) / ℓ_conf) ∧
          (∃ T_u : SeparatedTestQuadruple4D, ursellCumulant4 S T_u ≠ 0) ∧
          (∀ ε : ℝ, 0 < ε → ∃ r₀_af : ℝ, 0 < r₀_af ∧
            ∀ (r : ℝ), 0 < r → r ≤ r₀_af → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
            ∀ᶠ k : ℕ in atTop, ∀ x : SpacetimeN 2,
              euclidNormSq4 (x 0) ≤ δ ^ 2 →
              euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
              r ^ 8 * (Real.log (1 / r)) ^ 2 *
                |siteCorr L.carrier.wilsonPlaq
                    (twoLoopBetaSchedule G L β_cross δβ (ν₀ k))
                    (cube4 (twoLoopTorusSide M₀ K (ν₀ k))) (twoLoopSpacing ℓ_conf M₀ (ν₀ k))
                    (rescaledCubeField L.carrier
                      (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) (ν₀ k))
                      (twoLoopBetaSchedule G L β_cross δβ (ν₀ k))
                      (cube4 (twoLoopTorusSide M₀ K (ν₀ k)))) 2 x -
                  ρ ^ 2 * f_af_sc (euclidNorm4 (x 0 - x 1))| ≤ ε) := by
  intro r_K β_cross δβ Λ_YM
  have huv_sc : ∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
      let β_sc_seq := faithfulTwoLoopBetaSchedule F_sc β_sc δβ_sc
      ∃ (C₀_sc : ℝ) (_ : 1 ≤ C₀_sc)
        (s₀_w : ℕ) (c_uv : ℝ) (_ : 0 < c_uv)
        (T₀ : SeparatedTestQuadruple4D) (δ4 : ℝ) (_ : 0 < δ4),
        (∀ (k : ℕ) {δ : ℝ}, 0 < δ →
          ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
            y ∈ ballN k ((twoLoopTorusSide M₀ K m : ℝ) * twoLoopSpacing ℓ_conf M₀ m / 4) →
            |siteCorr F_sc.wilsonPlaq (β_sc_seq m)
              (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
              (faithfulRescaledCubeField F_sc
                (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m)
                (β_sc_seq m) (cube4 (twoLoopTorusSide M₀ K m))) k y| ≤
              C₀_sc ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) ∧
        (∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ (F_s : OffDiagSchwartzSubmodule k),
          ∃ (C_F : ℝ) (p_k : ℕ), ∀ᶠ m : ℕ in atTop,
            let a_m := twoLoopSpacing ℓ_conf M₀ m
            let β_m := β_sc_seq m
            let φ_m := faithfulRescaledCubeField F_sc
              (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m)
              β_m (cube4 (twoLoopTorusSide M₀ K m))
            ‖latticeSchwinger F_sc.wilsonPlaq β_m
                (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m k F_s.1 -
              o4HaarIsoSchwinger F_sc.wilsonPlaq β_m
                (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m k F_s.1‖ ≤
              C_F * a_m ^ 2 * (1 + |Real.log a_m|) ^ p_k) ∧
        (∀ᶠ m : ℕ in atTop,
          let B := deepUVRefBump4D ℓ_conf hℓ s₀_w
          let β_m := β_sc_seq m
          ∀ x : SpacetimeN 2,
            (reflPairOffDiag B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos).1 x ≠ 0 →
            c_uv ≤ (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m) ^ 2 *
              siteCorr F_sc.wilsonPlaq β_m
                (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
                (centred F_sc.wilsonPlaq β_m
                  (cube4 (twoLoopTorusSide M₀ K m))
                  (plaqCubeCellField F_sc.wilsonPlaq)) 2 x) ∧
        (∀ ε : ℝ, 0 < ε → ∃ r₀_af : ℝ, 0 < r₀_af ∧
          ∀ (r : ℝ), 0 < r → r ≤ r₀_af → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
          ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
            euclidNormSq4 (x 0) ≤ δ ^ 2 →
            euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
            r ^ 8 * (Real.log (1 / r)) ^ 2 *
              |siteCorr F_sc.wilsonPlaq (β_sc_seq m)
                  (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
                  (faithfulRescaledCubeField F_sc
                    (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m)
                    (β_sc_seq m) (cube4 (twoLoopTorusSide M₀ K m))) 2 x -
                f_af_sc (euclidNorm4 (x 0 - x 1))| ≤ ε) ∧
        (∀ᶠ m : ℕ in atTop,
          δ4 ≤ ‖ursellCumulant4
            (faithfulRescaledCubeFam F_sc (twoLoopTorusSide M₀ K) (twoLoopSpacing ℓ_conf M₀)
              β_sc_seq (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀)) m) T₀‖) := by
    intro K hK_top
    obtain ⟨C₀_sc, hC₀_sc, c_uv, hc_uv, hoffB, hmid_sym, huv_prop, hLat_af⟩ :=
      h2A_collar K hK_top
    obtain ⟨δ4_F, hδ4_F, hUrs4⟩ := h2B_source_mc K hK_top
    have hoff_shell : ∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ {δ : ℝ}, 0 < δ →
        ∃ B_shell : ℝ, 0 ≤ B_shell ∧ ∀ᶠ m : ℕ in atTop,
          ∀ x ∈ offDiagShell4D k δ,
            x ∈ ballN k ((twoLoopTorusSide M₀ K m : ℝ) * twoLoopSpacing ℓ_conf M₀ m / 4) →
            |siteCorr F_sc.wilsonPlaq (faithfulTwoLoopBetaSchedule F_sc β_sc δβ_sc m)
              (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
              (faithfulRescaledCubeField F_sc
                (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m)
                (faithfulTwoLoopBetaSchedule F_sc β_sc δβ_sc m)
                (cube4 (twoLoopTorusSide M₀ K m))) k x| ≤ B_shell := by
      intro k _ δ hδ
      have hC_nn : 0 ≤ C₀_sc := le_trans zero_le_one hC₀_sc
      have hB_nn : 0 ≤ C₀_sc ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3))) :=
        mul_nonneg (mul_nonneg (pow_nonneg hC_nn k) (sq_nonneg _))
          (add_nonneg zero_le_one (zpow_nonneg hδ.le _))
      exact ⟨_, hB_nn, hoffB k hδ⟩
    have hsym_ge2 := (midpoint_siteCorrSites_symanzik_implies_hsym_and_hrot F_sc hℓ
      (faithfulTwoLoopBetaSchedule F_sc β_sc δβ_sc) K hK_top hoff_shell hmid_sym).1
    exact ⟨C₀_sc, hC₀_sc, s₀, c_uv, hc_uv, uvPlanarSquareQuadruple4D ℓ_conf hℓ s₀,
      δ4_F, hδ4_F, hoffB, hsym_ge2, huv_prop, hLat_af, hUrs4⟩
  obtain ⟨hΛ_pos, -, -, -, -, -, hgrounded, K, hK_top, ν₀, hν₀, C₀_G, hC₀_G, S, hlaws,
    -, -, -, -, hgap, -, hUrs, hLat_af_G⟩ :=
    unpacked_continuum_and_grounded_of_faithfulFormB_cover L_sc F_sc L hℓ hρ Δβ_1loop f_af_sc
      hβ_sc hβ_shift hδ_sc_lo hδ_sc_zero hcold_faithful huv_sc hsite_diff_ge2
  exact ⟨hΛ_pos, hgrounded, K, hK_top, ν₀, hν₀, C₀_G, hC₀_G, S, hlaws, hgap, hUrs, hLat_af_G⟩

/-! ## Part 5 (`USCC5`): `§56.2 G11` Semicircle `κ₄ = -1` Terminal Cumulant Floor &
Abelian vs. Non-Abelian / Full Coarse-Torus Two-Sided Foils -/

/-- Weyl reduced `SU(2)` Haar class density `(2 / π) sin² θ` on `[0, π]`. -/
def su2HaarClassDensity (θ : ℝ) : ℝ :=
  (2 / Real.pi) * (Real.sin θ) ^ 2

/-- Fundamental `SU(2)` character class observable `2 cos θ` (`Tr U`, range `[-2, 2]`). -/
def su2CharClass (θ : ℝ) : ℝ :=
  2 * Real.cos θ

private lemma hasDerivAt_sin_mul_cos_pow (k : ℕ) (θ : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.sin x * (Real.cos x) ^ (k + 1))
      ((Real.cos θ) ^ (k + 2) - ((k + 1 : ℕ) : ℝ) * (Real.sin θ) ^ 2 * (Real.cos θ) ^ k) θ := by
  have hd := (Real.hasDerivAt_sin θ).mul ((Real.hasDerivAt_cos θ).pow (k + 1))
  refine hd.congr_deriv ?_
  simp only [Pi.pow_apply, Nat.add_sub_cancel, pow_add, pow_one, pow_two]
  ring

/-- **USCC5 (`su2_semicircle_fourth_cumulant_neg_one_and_abelian_vs_nonabelian_foils`):**
    1. **`§56.2 G11` `SU(2)` Haar Semicircle `κ₄ = -1 < 0` & Aligned-Mode Terminal Floor (`#181`
       §3):** Under `su2HaarClassDensity θ = (2 / π) sin² θ` on `[0, π]`, `su2CharClass θ =
       2 cos θ` has exact moments `E[1] = 1, E[X] = 0, E[X²] = 1, E[X⁴] = 2`, hence fourth
       cumulant `κ₄ = 2 - 3 * 1² = -1 < 0`! Consequently, on any `jointTrajExpect` probability
       space, any 4 continuous observables `g : Fin 4 → JointTrajCfg G Nc r → ℝ` within `L^4`
       distance `ε` (`16 * B³ * ε ≤ 1 / 2`) of a common semicircle-moment mode `X` (`E[X²] = 1,
       E[X⁴] = 2 ≤ B⁴`) satisfy `jointTrajCumulant4 ... g ≤ -1 / 2` (`1 / 2 ≤ |Cum₄(g)|`);
    2. **Abelian (`c₁ = 0`) vs. Non-Abelian (`c₁ > 0`) Coarse-Scale Cumulant Dichotomy (`§53.10`):**
       When `c₁ = 0` (`β_m = β₀ + m`), `(1 / β_{s₁}(m)) ^ 4 = (1 / (β₀ + m)) ^ 4 → 0` as `m → ∞`
       (continuum triviality), whereas when `c₁ > 0` (`β_m = β_cross + c₁ m log 2`), `m - s₁`
       downward 1-loop steps pin `β_{s₁} = β_cross + c₁ s₁ log 2 > 0` independently of `m`;
    3. **Full Coarse-Torus `M_c⁴` Union-Bound Divergence (`#168` Conclusion 1 & `§53.11`):**
       Whenever `Tendsto K atTop atTop` and `0 < p_coarse`,
       `(Fintype.card (Site4D (cube4 (uvCoarseSide M₁ K s₁ m))) : ℝ) * p_coarse → +∞` as `m → ∞`,
       certifying why `USCC2` + `USCC3` must localize via Mandatory-Cover + `dressedBallCondExpect`
       rather than full-torus truncation on `cube4 M_c`! -/
theorem su2_semicircle_fourth_cumulant_neg_one_and_abelian_vs_nonabelian_foils :
    ((∫ θ in (0 : ℝ)..Real.pi, su2HaarClassDensity θ) = 1 ∧
      (∫ θ in (0 : ℝ)..Real.pi, su2HaarClassDensity θ * su2CharClass θ) = 0 ∧
      (∫ θ in (0 : ℝ)..Real.pi, su2HaarClassDensity θ * (su2CharClass θ) ^ 2) = 1 ∧
      (∫ θ in (0 : ℝ)..Real.pi, su2HaarClassDensity θ * (su2CharClass θ) ^ 4) = 2 ∧
      (∫ θ in (0 : ℝ)..Real.pi, su2HaarClassDensity θ * (su2CharClass θ) ^ 4) -
          3 * (∫ θ in (0 : ℝ)..Real.pi, su2HaarClassDensity θ * (su2CharClass θ) ^ 2) ^ 2 = -1) ∧
    (∀ (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
        [CompactSpace G] [T2Space G] [SecondCountableTopology G]
        [MeasurableSpace G] [BorelSpace G]
        {s : G → ℝ} (_hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
        (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
        {X : JointTrajCfg G Nc r → ℝ} (_hX : Continuous X)
        (_hX2 : jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ (X p) ^ 2) = 1)
        (_hX4 : jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ (X p) ^ 4) = 2)
        {g : Fin 4 → JointTrajCfg G Nc r → ℝ} (_hg : ∀ i, Continuous (g i))
        {B ε : ℝ} (_hB : 0 ≤ B) (_hε : 0 ≤ ε) (_hB4 : (2 : ℝ) ≤ B ^ 4)
        (_hg4 : ∀ i : Fin 4, jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ (g i p) ^ 4) ≤ B ^ 4)
        (_hd4 : ∀ i : Fin 4, jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ (g i p - X p) ^ 4) ≤ ε ^ 4)
        (_herr : 16 * B ^ 3 * ε ≤ 1 / 2),
      jointTrajCumulant4 G s aSeq β₀ Nc r g ≤ -(1 / 2 : ℝ) ∧
        (1 / 2 : ℝ) ≤ |jointTrajCumulant4 G s aSeq β₀ Nc r g|) ∧
    (∀ {β₀ : ℝ}, 0 < β₀ →
      Tendsto (fun m : ℕ ↦ (1 / (β₀ + (m : ℝ))) ^ 4) atTop (𝓝 0)) ∧
    (∀ {c₁ β_cross : ℝ}, 0 < c₁ → 0 < β_cross → ∀ s₁ : ℕ,
      let β_m := fun m : ℕ ↦ β_cross + c₁ * (m : ℝ) * Real.log 2
      0 < (1 / (β_cross + c₁ * (s₁ : ℝ) * Real.log 2)) ^ 4 ∧
        ∀ m : ℕ, s₁ ≤ m →
          β_m m - ((m - s₁ : ℕ) : ℝ) * (c₁ * Real.log 2) =
            β_cross + c₁ * (s₁ : ℝ) * Real.log 2) ∧
    (∀ {M₁ : ℕ} [NeZero M₁] (s₁ : ℕ) {K : ℕ → ℕ}, Tendsto K atTop atTop →
      ∀ {p_coarse : ℝ}, 0 < p_coarse →
        Tendsto (fun m : ℕ ↦
          (Fintype.card (Site4D (cube4 (uvCoarseSide M₁ K s₁ m))) : ℝ) * p_coarse)
          atTop atTop) := by
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  -- 1. Exact `[0, π]` semicircle integrals via `intervalIntegral.integral_eq_sub_of_hasDerivAt`:
  have hm0 : (∫ θ in (0 : ℝ)..Real.pi, su2HaarClassDensity θ) = 1 := by
    let F₀ (x : ℝ) : ℝ := (2 / Real.pi) * (x / 2 - Real.sin x * Real.cos x / 2)
    have hd : ∀ θ : ℝ, HasDerivAt F₀ (su2HaarClassDensity θ) θ := fun θ ↦ by
      have hsc := hasDerivAt_sin_mul_cos_pow 0 θ
      simp only [Nat.zero_add, pow_one, pow_zero, mul_one, Nat.cast_one, one_mul] at hsc
      have hsub := ((hasDerivAt_id θ).div_const 2).sub (hsc.div_const 2)
      refine (hsub.const_mul (2 / Real.pi)).congr_deriv ?_
      unfold su2HaarClassDensity
      have hc2 : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
      rw [hc2]; ring
    have hc : Continuous su2HaarClassDensity :=
      continuous_const.mul (Real.continuous_sin.pow 2)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hd θ)
      (hc.intervalIntegrable 0 Real.pi)]
    dsimp only [F₀]
    rw [Real.sin_pi, Real.sin_zero]
    field_simp [hpi_ne]
    ring
  have hm1 : (∫ θ in (0 : ℝ)..Real.pi, su2HaarClassDensity θ * su2CharClass θ) = 0 := by
    let F₁ (x : ℝ) : ℝ := (4 / (3 * Real.pi)) * (Real.sin x) ^ 3
    have hd : ∀ θ : ℝ, HasDerivAt F₁ (su2HaarClassDensity θ * su2CharClass θ) θ := fun θ ↦ by
      have hs3 := ((Real.hasDerivAt_sin θ).pow 3).const_mul (4 / (3 * Real.pi))
      refine hs3.congr_deriv ?_
      unfold su2HaarClassDensity su2CharClass
      field_simp [hpi_ne]
      ring
    have hc : Continuous (fun θ ↦ su2HaarClassDensity θ * su2CharClass θ) :=
      (continuous_const.mul (Real.continuous_sin.pow 2)).mul
        (continuous_const.mul Real.continuous_cos)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hd θ)
      (hc.intervalIntegrable 0 Real.pi)]
    dsimp only [F₁]
    rw [Real.sin_pi, Real.sin_zero]
    ring
  have hm2 : (∫ θ in (0 : ℝ)..Real.pi, su2HaarClassDensity θ * (su2CharClass θ) ^ 2) = 1 := by
    let F₂ (x : ℝ) : ℝ := (8 / Real.pi) *
      (x / 8 + Real.sin x * Real.cos x / 8 - Real.sin x * (Real.cos x) ^ 3 / 4)
    have hd : ∀ θ : ℝ, HasDerivAt F₂ (su2HaarClassDensity θ * (su2CharClass θ) ^ 2) θ := fun θ ↦ by
      have hsc1 := hasDerivAt_sin_mul_cos_pow 0 θ
      simp only [Nat.zero_add, pow_one, pow_zero, mul_one, Nat.cast_one, one_mul] at hsc1
      have hsc3 := hasDerivAt_sin_mul_cos_pow 2 θ
      have hcomb := (((hasDerivAt_id θ).div_const 8).add (hsc1.div_const 8)).sub
        (hsc3.div_const 4)
      refine (hcomb.const_mul (8 / Real.pi)).congr_deriv ?_
      unfold su2HaarClassDensity su2CharClass
      have hc2 : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
      have hc4 : Real.cos θ ^ 4 = (1 - Real.sin θ ^ 2) ^ 2 := by rw [← hc2]; ring
      push_cast
      rw [mul_pow, hc4, hc2]
      ring
    have hc : Continuous (fun θ ↦ su2HaarClassDensity θ * (su2CharClass θ) ^ 2) :=
      (continuous_const.mul (Real.continuous_sin.pow 2)).mul
        ((continuous_const.mul Real.continuous_cos).pow 2)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hd θ)
      (hc.intervalIntegrable 0 Real.pi)]
    dsimp only [F₂]
    rw [Real.sin_pi, Real.sin_zero]
    field_simp [hpi_ne]
    ring
  have hm4 : (∫ θ in (0 : ℝ)..Real.pi, su2HaarClassDensity θ * (su2CharClass θ) ^ 4) = 2 := by
    let F₄ (x : ℝ) : ℝ := (32 / Real.pi) *
      (x / 16 + Real.sin x * Real.cos x / 16 +
        Real.sin x * (Real.cos x) ^ 3 / 24 - Real.sin x * (Real.cos x) ^ 5 / 6)
    have hd : ∀ θ : ℝ, HasDerivAt F₄ (su2HaarClassDensity θ * (su2CharClass θ) ^ 4) θ := fun θ ↦ by
      have hsc1 := hasDerivAt_sin_mul_cos_pow 0 θ
      simp only [Nat.zero_add, pow_one, pow_zero, mul_one, Nat.cast_one, one_mul] at hsc1
      have hsc3 := hasDerivAt_sin_mul_cos_pow 2 θ
      have hsc5 := hasDerivAt_sin_mul_cos_pow 4 θ
      have hcomb := ((((hasDerivAt_id θ).div_const 16).add (hsc1.div_const 16)).add
        (hsc3.div_const 24)).sub (hsc5.div_const 6)
      refine (hcomb.const_mul (32 / Real.pi)).congr_deriv ?_
      unfold su2HaarClassDensity su2CharClass
      have hc2 : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
      have hc4 : Real.cos θ ^ 4 = (1 - Real.sin θ ^ 2) ^ 2 := by rw [← hc2]; ring
      have hc6 : Real.cos θ ^ 6 = (1 - Real.sin θ ^ 2) ^ 3 := by rw [← hc2]; ring
      push_cast
      rw [mul_pow, hc6, hc4, hc2]
      ring
    have hc : Continuous (fun θ ↦ su2HaarClassDensity θ * (su2CharClass θ) ^ 4) :=
      (continuous_const.mul (Real.continuous_sin.pow 2)).mul
        ((continuous_const.mul Real.continuous_cos).pow 4)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hd θ)
      (hc.intervalIntegrable 0 Real.pi)]
    dsimp only [F₄]
    rw [Real.sin_pi, Real.sin_zero]
    field_simp [hpi_ne]
    ring
  have hcum_semi : (∫ θ in (0 : ℝ)..Real.pi, su2HaarClassDensity θ * (su2CharClass θ) ^ 4) -
      3 * (∫ θ in (0 : ℝ)..Real.pi, su2HaarClassDensity θ * (su2CharClass θ) ^ 2) ^ 2 = -1 := by
    rw [hm4, hm2]; norm_num
  refine ⟨⟨hm0, hm1, hm2, hm4, hcum_semi⟩, ?_, ?_, ?_, ?_⟩
  · -- 2. `G11` terminal aligned-mode fourth cumulant floor (`≤ -1/2`, `|Cum₄| ≥ 1/2`):
    intro G _ _ _ _ _ _ _ _ s hs aSeq β₀ Nc _ r X hX hX2 hX4 g hg B ε hB hε hB4 hg4 hd4 herr
    let ψ : Fin 4 → JointTrajCfg G Nc r → ℝ := fun _ ↦ X
    have htr := (jointTrajCumulant4_L4_transfer_and_L8_goodEvent_le G hs aSeq β₀ Nc r
      hg (fun _ ↦ hX)).1 hB hε hg4 (fun _ ↦ by rw [hX4]; exact hB4) hd4
    have hψ_cum : jointTrajCumulant4 G s aSeq β₀ Nc r ψ = -1 := by
      unfold jointTrajCumulant4
      have hp4 : (fun p : JointTrajCfg G Nc r ↦ ∏ i : Fin 4, ψ i p) = fun p ↦ (X p) ^ 4 := by
        funext p; rw [Fin.prod_univ_four]; dsimp only [ψ]; ring
      have hp2 : (fun p : JointTrajCfg G Nc r ↦ X p * X p) = fun p ↦ (X p) ^ 2 := by
        funext p; ring
      dsimp only [ψ] at hp4 ⊢
      rw [hp4, hp2, hX4, hX2]
      norm_num
    rw [hψ_cum] at htr
    have hle : jointTrajCumulant4 G s aSeq β₀ Nc r g ≤ -(1 / 2 : ℝ) := by
      linarith [(abs_le.mp htr).2]
    exact ⟨hle, by rw [abs_of_neg (by linarith)]; linarith⟩
  · -- 3. Abelian (`c₁ = 0`) vanishing `(1 / (β₀ + m)) ^ 4 → 0`:
    intro β₀ _hβ₀
    have htop : Tendsto (fun m : ℕ ↦ β₀ + (m : ℝ)) atTop atTop :=
      tendsto_atTop_add_const_left atTop β₀ tendsto_natCast_atTop_atTop
    have hinv : Tendsto (fun m : ℕ ↦ 1 / (β₀ + (m : ℝ))) atTop (𝓝 0) :=
      (tendsto_inv_atTop_zero.comp htop).congr fun m ↦ (one_div (β₀ + (m : ℝ))).symm
    have hp4 := hinv.pow 4
    rwa [zero_pow (by decide : 4 ≠ 0)] at hp4
  · -- 4. Non-Abelian (`c₁ > 0`) `m`-independent coarse coupling `β_cross + c₁ * s₁ * log 2 > 0`:
    intro c₁ β_cross hc₁ hβc s₁
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hs1_pos : 0 < β_cross + c₁ * (s₁ : ℝ) * Real.log 2 := by positivity
    refine ⟨pow_pos (one_div_pos.mpr hs1_pos) 4, fun m hm ↦ ?_⟩
    rw [Nat.cast_sub hm]
    ring
  · -- 5. Full coarse-torus `M_c⁴ * p_coarse → +∞` as `K m → ∞`:
    intro M₁ _ s₁ K hK_top p_coarse hp_pos
    have hM₁_pos : 0 < M₁ := Nat.pos_of_ne_zero (NeZero.ne M₁)
    have hle_pow2 : ∀ k : ℕ, k ≤ 2 ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hk_pos : 1 ≤ 2 ^ k := Nat.succ_le_of_lt (Nat.two_pow_pos k)
        calc k + 1 ≤ 2 ^ k + 2 ^ k := Nat.add_le_add ih hk_pos
          _ = 2 ^ (k + 1) := by ring
    have hMc_nat : Tendsto (fun m : ℕ ↦ uvCoarseSide M₁ K s₁ m) atTop atTop := by
      refine tendsto_atTop_mono (fun m ↦ ?_) hK_top
      unfold uvCoarseSide twoLoopTorusSide dyadicConfBase
      have hpos_fac : 1 ≤ 2 * (2 ^ s₁ * M₁) :=
        Nat.succ_le_of_lt (Nat.mul_pos (by decide) (Nat.mul_pos (Nat.two_pow_pos s₁) hM₁_pos))
      calc K m ≤ 2 ^ K m := hle_pow2 (K m)
        _ = 2 ^ K m * 1 := (Nat.mul_one _).symm
        _ ≤ 2 ^ K m * (2 * (2 ^ s₁ * M₁)) := Nat.mul_le_mul_left _ hpos_fac
        _ = 2 * (2 ^ K m * (2 ^ s₁ * M₁)) := by ring
    have hMc_real : Tendsto (fun m : ℕ ↦ (uvCoarseSide M₁ K s₁ m : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hMc_nat
    have hcard_top : Tendsto
        (fun m : ℕ ↦ (Fintype.card (Site4D (cube4 (uvCoarseSide M₁ K s₁ m))) : ℝ))
        atTop atTop := by
      have hp4 : Tendsto (fun m : ℕ ↦ (uvCoarseSide M₁ K s₁ m : ℝ) ^ 4) atTop atTop :=
        (tendsto_pow_atTop (by decide : 4 ≠ 0)).comp hMc_real
      refine hp4.congr fun m ↦ ?_
      rw [card_site4D]
      simp only [cube4, Fin.prod_univ_four, Nat.cast_mul]
      ring
    exact Tendsto.atTop_mul_const hp_pos hcard_top

/-- Standalone non-conjunction `SU(2)` Haar semicircle fourth cumulant identity `κ₄ = -1`. -/
theorem su2_semicircle_haar_fourth_cumulant_eq_neg_one :
    (∫ θ in (0 : ℝ)..Real.pi, su2HaarClassDensity θ * (su2CharClass θ) ^ 4) -
      3 * (∫ θ in (0 : ℝ)..Real.pi, su2HaarClassDensity θ * (su2CharClass θ) ^ 2) ^ 2 = -1 :=
  su2_semicircle_fourth_cumulant_neg_one_and_abelian_vs_nonabelian_foils.{0}.1.2.2.2.2

/-- Home-export witness bundling key Stage-4 definitions by `rfl`. -/
theorem stage4_source_carrying_and_coarse_box_home_exports :
    su2HaarClassDensity 0 = (2 / Real.pi) * (Real.sin 0) ^ 2 ∧
    su2CharClass 0 = 2 * Real.cos 0 ∧
    twoLoopFlowStep 1 0 4 = 4 - 1 * Real.log 2 - 0 * Real.log 2 / 4 :=
  ⟨rfl, rfl, rfl⟩

end

end Aperanton.UVSourceCarryingCumulantAndCoarseBox4D
