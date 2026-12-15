/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IteratedFineCubeScheduleAndColdBoxFloor4D

/-!
# Intrinsic Orbit-Space Covariant Laplacian (`D_U^* D_U ≥ 0` vs Landau Gribov Foil), Full `[-K, K]³`
Momentum-Summed Cold-Box Bounds, and Volume-Independent Intensive `sitePolymerNorm` RG Step
(`IOBS1`–`IOBS4`)

Preregistration:
`DOCS/III-UNB-DRESSED-BLOCKED-STEP-AND-TWOLOOP-CROSSOVER-4D-PREREGISTRATION.md`, Section 50
(staked at `8275508c50` before any file of this module existed in `LEAN/` or scratch).

## What this file proves

1. **`IOBS1` (`covGaugeDiff4D`, `orbitCovLapQuad4D`, `landauGaugeBilin4D`,
   `orbitCovLapQuad4D_nonneg_and_landau_neg_witness`, `orbitCovLapQuad4D_zero_iff_and_plaq_comm`,
   `abelian_const_zeroMode_vs_noncomm_holonomy_rigidity`, `boxDispersion3D`,
   `boxMomentumRenyi2Cube`, `boxMomentumRenyi2Cube_cold_one_and_six_species`):**
   - Formalizes on any 4D torus `Site4D N` and `R : ContUnitaryRep G d` the covariant gauge-orbit
     difference `covGaugeDiff4D R U ω e := R.ρ (U e) * ω (shiftSite4D e.1 e.2) * (R.ρ (U e))ᴴ -
     ω e.1`, the intrinsic orbit-space Laplacian quadratic form `orbitCovLapQuad4D R U ω :=
     ∑ e, frobNorm (covGaugeDiff4D R U ω e) ^ 2` (`⟨ω, D_U^* D_U ω⟩_F`), and the Landau-gauge
     bilinear form `landauGaugeBilin4D R U ω := ∑ e, frobInner (D_1 ω e) (covGaugeDiff4D R U ω e)`.
   - Proves `0 ≤ orbitCovLapQuad4D R U ω` universally while exhibiting an explicit `SUNGroup 2`
     configuration on `2⁴` (`N := fun _ ↦ 2`) with `landauGaugeBilin4D = -32 < 0 < 160 =
     orbitCovLapQuad4D` (`#204` `Test G2` Gribov-horizon crossing of `D_0^T D_U` vs Gribov-free
     positivity of `D_U^* D_U`).
   - Proves `orbitCovLapQuad4D R U ω = 0 ↔ ∀ e, covGaugeDiff4D R U ω e = 0`, deduces that `ω p.1`
     commutes with `R.ρ (plaquetteHolonomy4D U p)` for every based plaquette `p` and satisfies
     `frobNorm (ω x) = frobNorm (ω 0)` across all `x : Site4D N`, and contrasts abelian constant
     zero modes (`orbitCovLapQuad4D = 0`) against non-commuting plaquette-holonomy rigidity
     (`ω = 0` identically across `Site4D N`, explicitly witnessed on `SUNGroup 2`).
   - Formalizes the full 3D aspect-2 spatial momentum sum `boxMomentumRenyi2Cube u K :=
     ∑ n ∈ [-K, K]³, oscillatorRenyi2Mode (√(u² + π² ∑_i n_i²))` (`Reading Log §§59.1(b), 59.9`,
     `free_defect2.txt`, `free_defect3.txt`), proving both the exact `n = 0` + `6` nearest
     `|n|_1 = 1` shell lower bound (`6 * oscillatorRenyi2Mode (√(u² + π²)) <
     6 * oscillatorRenyi2Mode u`) and, via the 3D concave-Jensen / Cauchy–Schwarz factorization
     `√(u² + π² ∑ n_i²) ≥ (1 / 3) * ∑_i √(u² + 3 π² n_i²)`, that **`boxMomentumRenyi2Cube u K <
     1 / 80` for 1 species at `8 ≤ u` AND `6 * boxMomentumRenyi2Cube u K < 1 / 80` for 6 degenerate
     species at `10 ≤ u` uniformly for every `K : ℕ`**.
2. **`IOBS2` (`BanachPolymerExitTheory`, `InBanachPolymerGradedTube`, `BanachPolymerGradedTower`,
   `banachPolymerTower_bareWilson_base`, `banachPolymerTower_reblock_contraction_step`):**
   Upgrades `DyadicGradedTower` at `r₀ = 6` (`minSpan = 7`) to carry non-wrapping polymer channels
   `(W_poly_h j, W_poly_f j)` bounded in the **volume-independent** intensive norm
   `sitePolymerNorm kappaBanachUV _ (K_poly j) ≤ B_poly`, proves unconditional `k = 0` bare-Wilson
   inhabitation, and proves via `SPLR3c'` (`sitePolymerNorm_reblock_le_half`,
   `16 * (2 - √3)³ < 1 / 3 < 1 / 2`) + `SPLR4f` + `SFRB1`–`SFRB2` that every downward step
   `2 * Nc → Nc` contracts `sitePolymerNorm` by `< 1 / 2` with **zero `2 ^ j * M₀` volume blowup**.
3. **`IOBS3` (`BanachPolymerSingleStepWitness`, `iterated_banachPolymer_twoLoop_from_bareWilson`):**
   Iterates `IOBS2` for `k = 0, …, m` from bare `wilsonBoltzmann4D` at
   `faithfulTwoLoopBetaSchedule F β_sc₀ (fun _ ↦ 0) m` with Kotecký–Preiss polymer source
   `C_kp * exp(-c_lf * W.β_eff)`, landing at `j = 0` (`M₀`) inside `[β_center - c₁ / 2,
   β_center + c₁ / 2]` with `sitePolymerNorm ≤ 2 * C_kp * exp(-(c_lf / 2) * β_sc₀)` and
   `η_l1 m ≤ 1 / 5120`.
4. **`IOBS4` (`banachPolymer_exit_absorption_to_gradedBudget`,
   `faithful_banachPolymer_formB_and_momentumCold_weld`):**
   Absorbs `∑_Γ W_poly_0 Γ` into `GradedBudgetExitTube` at `j = 0` whenever
   `8 * M₀ ^ 4 * B_poly + η_wrap ≤ 1 / 2560`, discharges polynomial `M₀(β_sc₀) ^ 4` vs exponential
   `exp(-(c_lf / 2) * β_sc₀)` growth via `DWPR1` (`quartic_mul_exp_neg_le_inv_side`), and welds
   `IOBS1`–`IOBS3` + `EPFC4` + `DWPR1` on `[SimplyConnectedSpace G_sc]` to `10 ≤ M₀ * m_gap`,
   `∀ K, 6 * boxMomentumRenyi2Cube (M₀ * m_gap) K < 1 / 80`, `Layer1UnbContract.formB_faithful`,
   and `UnboundedCold`.

## Classical tools (`W = 0`)

Covariant Laplacian positivity, Cauchy–Schwarz / Jensen concavity inequalities, and Kotecký–Preiss
Banach-space RG contraction carry `W = 0`.

## From which hypotheses

Each statement takes the hypotheses it names.  In `IOBS3` and `IOBS4` the single-step curved
`BanachPolymerSingleStepWitness` above `β_uv_min` and the Poincaré lower bound `γ₀ > 0` of
`dressedCutMidBoltzmann4D` on the exit window are hypotheses.

## Origin

A text of the working directory of 2026-11-26, the fifth of a chain of seventeen texts: folder
`STDLIB/build/aperanton/exothen2/unify/integrate_2026-11-26/stack`, file
`IntrinsicOrbitLaplacianAndBanachStep4D.lean`.  As found it did not compile (59 errors on the
repaired texts below it, two of them breaks of the syntax that hid the lines after them).  The
repairs of 2026-12-14 are in proof bodies (the scripts `chain5_fix1.cjs`, `chain5_fix2.cjs`,
`chain5_fix3.cjs`, folder `STDLIB/build/aperanton/exothen2/unify/hand_20261210b/chain`): the two
elements of SU(2) with their determinant read by a change, identities of quotients, integrals
of sums with the summands written out, the invariant of the induction of `IOBS3b` with the
budget of the tower as a number of its own, and the cast of the numeral 6 kept in one form.
Statements: in two private lemmas a hypothesis that the proof does not use has a name that
starts with an underscore; every other statement is as found.  `IOBS2e` and `IOBS3b` are
compiled with a budget of 1600000 heartbeats.
-/

set_option autoImplicit false

namespace Aperanton.IntrinsicOrbitLaplacianAndBanachStep4D

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.AllTwentySimpleFamiliesComplete4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.DressedBlockedTheory4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.SymanzikPolymerLatticeReblock4D
open Aperanton.GradedBridgeReduction4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.QuotientCoverAndUVEquiv4D
open Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.CubicColdBoxCriterion4D Aperanton.CubicColdBoxEquivalence4D
open Aperanton.CoupledSchurExitAndDressedHeatBath4D
open Aperanton.UnboundedCold (UnboundedCold)
open Aperanton.FaithfulTwoLoopScheduleAndStaggeredSchur4D
open Aperanton.FaithfulCurvedSaddleIntegralAndDeckDet4D
open Aperanton.IteratedSchurClusterAndCutoffComparison4D
open Aperanton.FaithfulQuarticHessianAndMandatoryCover4D
open Aperanton.EvenParityJacobianAndFirstCrossingWeld4D
open Aperanton.CombesThomasLogDetAndNonlinearStepClosure4D
open Aperanton.SingleStepCurvedSaddleAndClusterPushforward4D
open Aperanton.DyadicWrappingMonotonicityAndPolymerReblockStep4D
open Aperanton.SmallFieldPolymerReblockAndFormBWeld4D
open Aperanton.IteratedFineCubeScheduleAndColdBoxFloor4D

noncomputable section

/-! ## Section 1 (`IOBS1`): Intrinsic Orbit-Space Covariant Laplacian & Full `[-K, K]³` Box Sum -/

section IOBS1

/-- **`IOBS1a` (`covGaugeDiff4D`):**
    Covariant forward gauge-orbit difference `(D_U ω)(x, μ) := ρ(U_{x,μ}) ω(x + e_μ) ρ(U_{x,μ})ᴴ -
    ω(x)` on a 4D periodic torus `Site4D N`. -/
def covGaugeDiff4D {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (U : Link4D N → G)
    (ω : Site4D N → Matrix (Fin d) (Fin d) ℂ) (e : Link4D N) :
    Matrix (Fin d) (Fin d) ℂ :=
  R.ρ (U e) * ω (shiftSite4D e.1 e.2) * (R.ρ (U e))ᴴ - ω e.1

/-- **`IOBS1b` (`orbitCovLapQuad4D`):**
    Intrinsic orbit-space Faddeev–Popov quadratic form `⟨ω, D_U^* D_U ω⟩_F :=
    ∑_{e : Link4D N} ‖(D_U ω)(e)‖_F²` (`#204` `Test G2`). -/
def orbitCovLapQuad4D {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (U : Link4D N → G)
    (ω : Site4D N → Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  ∑ e : Link4D N, frobNorm (covGaugeDiff4D R U ω e) ^ 2

/-- **`IOBS1c` (`landauGaugeBilin4D`):**
    Non-symmetric Landau-gauge Faddeev–Popov bilinear form `⟨D_1 ω, D_U ω⟩_F :=
    ∑_{e : Link4D N} ⟨ω(x + e_μ) - ω(x), (D_U ω)(e)⟩_F`, which crosses zero across Gribov horizons
    even while `orbitCovLapQuad4D` remains strictly positive (`#204` `Test G2`). -/
def landauGaugeBilin4D {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (U : Link4D N → G)
    (ω : Site4D N → Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  ∑ e : Link4D N,
    frobInner (ω (shiftSite4D e.1 e.2) - ω e.1) (covGaugeDiff4D R U ω e)

private def su2DiagI_iobs : SUNGroup 2 :=
  ⟨⟨Matrix.of ![![Complex.I, 0], ![0, -Complex.I]], by
      rw [Matrix.mem_unitaryGroup_iff]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.conj_I]⟩,
    by
      change (Matrix.of ![![Complex.I, 0], ![0, -Complex.I]] : Matrix (Fin 2) (Fin 2) ℂ).det = 1
      simp [Matrix.det_fin_two]⟩

private def su2OffOne_iobs : SUNGroup 2 :=
  ⟨⟨Matrix.of ![![0, (1 : ℂ)], ![(-1 : ℂ), 0]], by
      rw [Matrix.mem_unitaryGroup_iff]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two]⟩,
    by
      change (Matrix.of ![![0, (1 : ℂ)], ![(-1 : ℂ), 0]] : Matrix (Fin 2) (Fin 2) ℂ).det = 1
      simp [Matrix.det_fin_two]⟩

private def su2GenX_iobs : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![0, (1 : ℂ)], ![(-1 : ℂ), 0]]

private lemma su2DiagI_conj_genX_iobs :
    ((sunFaithfulGaugeCarrier 2 (by norm_num)).rep.ρ su2DiagI_iobs) * su2GenX_iobs *
        ((sunFaithfulGaugeCarrier 2 (by norm_num)).rep.ρ su2DiagI_iobs)ᴴ =
      -su2GenX_iobs := by
  have hρ : (sunFaithfulGaugeCarrier 2 (by norm_num)).rep.ρ su2DiagI_iobs =
      su2DiagI_iobs.1.1 := rfl
  rw [hρ]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [su2DiagI_iobs, su2GenX_iobs, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, Complex.conj_I]

private lemma frobInner_su2GenX_self_iobs :
    frobInner su2GenX_iobs su2GenX_iobs = 2 ∧ frobNorm su2GenX_iobs ^ 2 = 2 := by
  have h1 : frobInner su2GenX_iobs su2GenX_iobs = 2 := by
    unfold frobInner su2GenX_iobs
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply]
    norm_num
  exact ⟨h1, by rwa [← frobInner_self_eq_frobNorm_sq]⟩

/-- **`IOBS1d` (`orbitCovLapQuad4D_nonneg_and_landau_neg_witness`):**
    1. **Universal Gribov-freeness:** `0 ≤ orbitCovLapQuad4D R U ω` for **every** `U` and `ω`;
    2. **Explicit `SUNGroup 2` Landau-gauge Gribov horizon witness (`#204` `Test G2`):** on the
       `2⁴` periodic torus `N := fun _ ↦ 2`, there exist `U : Link4D (fun _ ↦ 2) → SUNGroup 2` and
       skew-Hermitian `ω : Site4D (fun _ ↦ 2) → Matrix (Fin 2) (Fin 2) ℂ` (`∀ x, (ω x)ᴴ = -ω x` and
       `Matrix.trace (ω x) = 0`) such that
       `landauGaugeBilin4D (sunFaithfulGaugeCarrier 2 _).rep U ω = -32` (`< 0`, inside the Landau
       Gribov horizon!) while `orbitCovLapQuad4D (sunFaithfulGaugeCarrier 2 _).rep U ω = 160`
       (`> 0`). -/
theorem orbitCovLapQuad4D_nonneg_and_landau_neg_witness :
    (∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
      {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
      (R : ContUnitaryRep G d) (U : Link4D N → G)
      (ω : Site4D N → Matrix (Fin d) (Fin d) ℂ),
      0 ≤ orbitCovLapQuad4D R U ω) ∧
    ∃ (U : Link4D (fun _ : Fin 4 ↦ 2) → SUNGroup 2)
      (ω : Site4D (fun _ : Fin 4 ↦ 2) → Matrix (Fin 2) (Fin 2) ℂ),
      (∀ x : Site4D (fun _ : Fin 4 ↦ 2), (ω x)ᴴ = -ω x ∧ Matrix.trace (ω x) = 0) ∧
      landauGaugeBilin4D (sunFaithfulGaugeCarrier 2 (by norm_num)).rep U ω = -32 ∧
      orbitCovLapQuad4D (sunFaithfulGaugeCarrier 2 (by norm_num)).rep U ω = 160 := by
  refine ⟨fun R U ω ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _, ?_⟩
  let N₂ : Fin 4 → ℕ := fun _ ↦ 2
  have : ∀ μ : Fin 4, NeZero (N₂ μ) := fun _ ↦ ⟨two_ne_zero⟩
  let R₂ := (sunFaithfulGaugeCarrier 2 (by norm_num)).rep
  let U : Link4D N₂ → SUNGroup 2 := fun e ↦
    if e.2 = 0 ∧ e.1 0 = 0 then su2DiagI_iobs else 1
  let ω : Site4D N₂ → Matrix (Fin 2) (Fin 2) ℂ := fun x ↦
    if x 0 = 0 then su2GenX_iobs else (2 : ℝ) • su2GenX_iobs
  have hX_skew : su2GenX_iobsᴴ = -su2GenX_iobs := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [su2GenX_iobs, Matrix.conjTranspose_apply]
  have hX_tr : Matrix.trace su2GenX_iobs = 0 := by
    simp [su2GenX_iobs, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  have hω_prop : ∀ x : Site4D N₂, (ω x)ᴴ = -ω x ∧ Matrix.trace (ω x) = 0 := fun x ↦ by
    dsimp [ω]
    split_ifs
    · exact ⟨hX_skew, hX_tr⟩
    · rw [Matrix.conjTranspose_smul, hX_skew, smul_neg, Matrix.trace_smul, hX_tr, smul_zero]
      exact ⟨rfl, rfl⟩
  have hshift_sp : ∀ (x : Site4D N₂) (μ : Fin 4), μ ≠ 0 → shiftSite4D x μ 0 = x 0 := by
    intro x μ hμ
    simp [shiftSite4D, hμ.symm]
  have hshift_0 : ∀ x : Site4D N₂, shiftSite4D x 0 0 = x 0 + 1 := fun x ↦ by
    simp [shiftSite4D]
  have hz2_cases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have hz2_add1 : ((0 : ZMod 2) + 1 = 1) ∧ ((1 : ZMod 2) + 1 = 0) := by decide
  obtain ⟨hinn_X, hnsq_X⟩ := frobInner_su2GenX_self_iobs
  -- Evaluate link terms along `μ ≠ 0` (`= 0`) and along `μ = 0`.
  have hterm_sp : ∀ (x : Site4D N₂) (μ : Fin 4), μ ≠ 0 →
      covGaugeDiff4D R₂ U ω (x, μ) = 0 ∧ ω (shiftSite4D x μ) - ω x = 0 := by
    intro x μ hμ
    have hs0 := hshift_sp x μ hμ
    have hU1 : U (x, μ) = 1 := by simp [U, hμ]
    have hω_eq : ω (shiftSite4D x μ) = ω x := by dsimp [ω]; rw [hs0]
    refine ⟨?_, sub_eq_zero.mpr hω_eq⟩
    unfold covGaugeDiff4D
    rw [hU1, R₂.ρ_one, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, hω_eq, sub_self]
  have hterm_t0 : ∀ x : Site4D N₂, x 0 = 0 →
      frobInner (ω (shiftSite4D x 0) - ω x) (covGaugeDiff4D R₂ U ω (x, 0)) = -6 ∧
      frobNorm (covGaugeDiff4D R₂ U ω (x, 0)) ^ 2 = 18 := by
    intro x hx0
    have hs1 : shiftSite4D x 0 0 = 1 := by rw [hshift_0, hx0, hz2_add1.1]
    have hs_ne0 : shiftSite4D x 0 0 ≠ 0 := by rw [hs1]; decide
    have hU : U (x, 0) = su2DiagI_iobs := by simp [U, hx0]
    have hω0 : ω x = su2GenX_iobs := by simp [ω, hx0]
    have hω1 : ω (shiftSite4D x 0) = (2 : ℝ) • su2GenX_iobs := by simp [ω, hs_ne0]
    have hfree : ω (shiftSite4D x 0) - ω x = su2GenX_iobs := by
      rw [hω1, hω0, two_smul, add_sub_cancel_right]
    have hcov : covGaugeDiff4D R₂ U ω (x, 0) = (-3 : ℝ) • su2GenX_iobs := by
      unfold covGaugeDiff4D
      rw [hU, hω1, hω0, Matrix.mul_smul, Matrix.smul_mul, su2DiagI_conj_genX_iobs]
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply,
        Complex.real_smul, Complex.ofReal_ofNat, Complex.ofReal_neg]
      ring
    rw [hfree, hcov, frobInner_smul_right, hinn_X, frobNorm_smul, mul_pow, hnsq_X]
    norm_num
  have hterm_t1 : ∀ x : Site4D N₂, x 0 = 1 →
      frobInner (ω (shiftSite4D x 0) - ω x) (covGaugeDiff4D R₂ U ω (x, 0)) = 2 ∧
      frobNorm (covGaugeDiff4D R₂ U ω (x, 0)) ^ 2 = 2 := by
    intro x hx1
    have hx_ne0 : x 0 ≠ 0 := by rw [hx1]; decide
    have hs0 : shiftSite4D x 0 0 = 0 := by rw [hshift_0, hx1, hz2_add1.2]
    have hU : U (x, 0) = 1 := by simp [U, hx_ne0]
    have hω1 : ω x = (2 : ℝ) • su2GenX_iobs := by simp [ω, hx_ne0]
    have hω0 : ω (shiftSite4D x 0) = su2GenX_iobs := by simp [ω, hs0]
    have hfree : ω (shiftSite4D x 0) - ω x = (-1 : ℝ) • su2GenX_iobs := by
      rw [hω0, hω1]; ext i j; simp [two_smul]
    have hcov : covGaugeDiff4D R₂ U ω (x, 0) = (-1 : ℝ) • su2GenX_iobs := by
      unfold covGaugeDiff4D
      rw [hU, R₂.ρ_one, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, hfree]
    rw [hfree, hcov, frobInner_smul_left, frobInner_smul_right, hinn_X, frobNorm_smul]
    norm_num [hnsq_X]
  have hcard0 : (Finset.univ.filter (fun x : Site4D N₂ ↦ x 0 = 0)).card = 8 ∧
      (Finset.univ.filter (fun x : Site4D N₂ ↦ x 0 = 1)).card = 8 := by decide
  have hsum_sites : ∀ f : Site4D N₂ → ℝ, (∀ x, x 0 = 0 → f x = f 0) →
      (∀ x, x 0 = 1 → f x = f (fun _ ↦ 1)) →
      (∑ x : Site4D N₂, f x) = 8 * f 0 + 8 * f (fun _ ↦ 1) := by
    intro f hf0 hf1
    have hpart : (Finset.univ : Finset (Site4D N₂)) =
        Finset.univ.filter (fun x : Site4D N₂ ↦ x 0 = 0) ∪
          Finset.univ.filter (fun x : Site4D N₂ ↦ x 0 = 1) := by
      ext x; simp [hz2_cases (x 0)]
    have hdisj : Disjoint (Finset.univ.filter (fun x : Site4D N₂ ↦ x 0 = 0))
        (Finset.univ.filter (fun x : Site4D N₂ ↦ x 0 = 1)) :=
      Finset.disjoint_filter.mpr fun x _ h0 h1 ↦ by rw [h0] at h1; exact absurd h1 (by decide)
    rw [hpart, Finset.sum_union hdisj,
      Finset.sum_congr rfl (fun x hx ↦ hf0 x (Finset.mem_filter.mp hx).2),
      Finset.sum_congr rfl (fun x hx ↦ hf1 x (Finset.mem_filter.mp hx).2),
      Finset.sum_const, Finset.sum_const, hcard0.1, hcard0.2, nsmul_eq_mul, nsmul_eq_mul]
    norm_num
  refine ⟨U, ω, hω_prop, ?_, ?_⟩
  · unfold landauGaugeBilin4D
    rw [Fintype.sum_prod_type]
    have hsite_sum : ∀ x : Site4D N₂,
        (∑ μ : Fin 4, frobInner (ω (shiftSite4D x μ) - ω x) (covGaugeDiff4D R₂ U ω (x, μ))) =
          frobInner (ω (shiftSite4D x 0) - ω x) (covGaugeDiff4D R₂ U ω (x, 0)) := fun x ↦ by
      rw [Fin.sum_univ_four]
      rw [(hterm_sp x 1 (by decide)).2, (hterm_sp x 2 (by decide)).2,
        (hterm_sp x 3 (by decide)).2, frobInner_zero_left, frobInner_zero_left,
        frobInner_zero_left]
      ring
    rw [Finset.sum_congr rfl fun x _ ↦ hsite_sum x]
    rw [hsum_sites _
      (fun x hx ↦ by rw [(hterm_t0 x hx).1, (hterm_t0 0 rfl).1])
      (fun x hx ↦ by rw [(hterm_t1 x hx).1, (hterm_t1 (fun _ ↦ 1) rfl).1]),
      (hterm_t0 0 rfl).1, (hterm_t1 (fun _ ↦ 1) rfl).1]
    norm_num
  · unfold orbitCovLapQuad4D
    rw [Fintype.sum_prod_type]
    have hsite_sum : ∀ x : Site4D N₂,
        (∑ μ : Fin 4, frobNorm (covGaugeDiff4D R₂ U ω (x, μ)) ^ 2) =
          frobNorm (covGaugeDiff4D R₂ U ω (x, 0)) ^ 2 := fun x ↦ by
      rw [Fin.sum_univ_four]
      rw [(hterm_sp x 1 (by decide)).1, (hterm_sp x 2 (by decide)).1,
        (hterm_sp x 3 (by decide)).1, frobNorm_zero]
      ring
    rw [Finset.sum_congr rfl fun x _ ↦ hsite_sum x]
    rw [hsum_sites _
      (fun x hx ↦ by rw [(hterm_t0 x hx).2, (hterm_t0 0 rfl).2])
      (fun x hx ↦ by rw [(hterm_t1 x hx).2, (hterm_t1 (fun _ ↦ 1) rfl).2]),
      (hterm_t0 0 rfl).2, (hterm_t1 (fun _ ↦ 1) rfl).2]
    norm_num

private lemma frobNorm_unitary_conj_eq_iobs {d : ℕ}
    {M : Matrix (Fin d) (Fin d) ℂ} (_hMMh : M * Mᴴ = 1) (hMhM : Mᴴ * M = 1)
    (A : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (M * A * Mᴴ) = frobNorm A := by
  have hsq : frobNorm (M * A * Mᴴ) ^ 2 = frobNorm A ^ 2 := by
    rw [← frobInner_self_eq_frobNorm_sq, ← frobInner_self_eq_frobNorm_sq]
    unfold frobInner
    have hconj : (M * A * Mᴴ)ᴴ = M * Aᴴ * Mᴴ := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_assoc]
    have hprod : (M * Aᴴ * Mᴴ) * (M * A * Mᴴ) = M * (Aᴴ * A) * Mᴴ := by
      calc (M * Aᴴ * Mᴴ) * (M * A * Mᴴ)
          = M * Aᴴ * (Mᴴ * M) * A * Mᴴ := by simp only [Matrix.mul_assoc]
        _ = M * (Aᴴ * A) * Mᴴ := by rw [hMhM, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hconj, hprod, Matrix.trace_mul_cycle M (Aᴴ * A) Mᴴ,
      hMhM, Matrix.one_mul]
  have h1 := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (frobNorm_nonneg _), Real.sqrt_sq (frobNorm_nonneg _)] at h1

private lemma site4D_connected_induction_iobs {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {P : Site4D N → Prop} (h0 : P 0)
    (hstep : ∀ (x : Site4D N) (μ : Fin 4), P x → P (shiftSite4D x μ)) :
    ∀ x : Site4D N, P x := by
  have hcoord : ∀ (μ : Fin 4) (k : ℕ) (x : Site4D N),
      P x → P (Function.update x μ (x μ + (k : ZMod (N μ)))) := by
    intro μ k
    induction k with
    | zero =>
      intro x hx
      simpa using hx
    | succ k ih =>
      intro x hx
      have hk := ih x hx
      have hs := hstep (Function.update x μ (x μ + (k : ZMod (N μ)))) μ hk
      have heq : shiftSite4D (Function.update x μ (x μ + (k : ZMod (N μ)))) μ =
          Function.update x μ (x μ + ((k + 1 : ℕ) : ZMod (N μ))) := by
        ext ν
        by_cases hν : ν = μ
        · subst hν
          simp [shiftSite4D, add_assoc]
        · simp [shiftSite4D, hν]
      rwa [heq] at hs
  intro x
  let x₁ := Function.update (0 : Site4D N) 0 (0 + ((x 0).val : ZMod (N 0)))
  let x₂ := Function.update x₁ 1 (x₁ 1 + ((x 1).val : ZMod (N 1)))
  let x₃ := Function.update x₂ 2 (x₂ 2 + ((x 2).val : ZMod (N 2)))
  let x₄ := Function.update x₃ 3 (x₃ 3 + ((x 3).val : ZMod (N 3)))
  have hx₁ : P x₁ := hcoord 0 (x 0).val 0 h0
  have hx₂ : P x₂ := hcoord 1 (x 1).val x₁ hx₁
  have hx₃ : P x₃ := hcoord 2 (x 2).val x₂ hx₂
  have hx₄ : P x₄ := hcoord 3 (x 3).val x₃ hx₃
  have heq : x₄ = x := by
    ext μ
    fin_cases μ <;> simp [x₁, x₂, x₃, x₄]
  rwa [heq] at hx₄

/-- **`IOBS1e` (`orbitCovLapQuad4D_zero_iff_and_plaq_comm`):**
    1. `orbitCovLapQuad4D R U ω = 0 ↔ ∀ e : Link4D N, covGaugeDiff4D R U ω e = 0`;
    2. Whenever `orbitCovLapQuad4D R U ω = 0`:
       - `frobNorm (ω x) = frobNorm (ω 0)` for **every** site `x : Site4D N`;
       - `R.ρ (plaquetteHolonomy4D U p) * ω p.1 = ω p.1 * R.ρ (plaquetteHolonomy4D U p)` for
         **every** plaquette `p : Plaquette4D N`. -/
theorem orbitCovLapQuad4D_zero_iff_and_plaq_comm
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (U : Link4D N → G)
    (ω : Site4D N → Matrix (Fin d) (Fin d) ℂ) :
    (orbitCovLapQuad4D R U ω = 0 ↔ ∀ e : Link4D N, covGaugeDiff4D R U ω e = 0) ∧
    (orbitCovLapQuad4D R U ω = 0 →
      (∀ x : Site4D N, frobNorm (ω x) = frobNorm (ω 0)) ∧
      (∀ p : Plaquette4D N,
        R.ρ (plaquetteHolonomy4D U p) * ω p.1 = ω p.1 * R.ρ (plaquetteHolonomy4D U p))) := by
  have hiff : orbitCovLapQuad4D R U ω = 0 ↔ ∀ e : Link4D N, covGaugeDiff4D R U ω e = 0 := by
    unfold orbitCovLapQuad4D
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
    constructor
    · intro hall e
      exact frobNorm_eq_zero.mp (sq_eq_zero_iff.mp (hall e (Finset.mem_univ e)))
    · intro hall e _
      rw [hall e, frobNorm_zero, sq, zero_mul]
  refine ⟨hiff, fun h0 ↦ ?_⟩
  have hall := hiff.mp h0
  have hpar : ∀ (x : Site4D N) (μ : Fin 4),
      R.ρ (U (x, μ)) * ω (shiftSite4D x μ) = ω x * R.ρ (U (x, μ)) := by
    intro x μ
    have h1 : R.ρ (U (x, μ)) * ω (shiftSite4D x μ) * (R.ρ (U (x, μ)))ᴴ = ω x :=
      sub_eq_zero.mp (hall (x, μ))
    calc R.ρ (U (x, μ)) * ω (shiftSite4D x μ)
        = (R.ρ (U (x, μ)) * ω (shiftSite4D x μ) * (R.ρ (U (x, μ)))ᴴ) * R.ρ (U (x, μ)) := by
          rw [Matrix.mul_assoc _ ((R.ρ (U (x, μ)))ᴴ) _, R.ρ_conjTranspose_mul, Matrix.mul_one]
      _ = ω x * R.ρ (U (x, μ)) := by rw [h1]
  have hpar_inv : ∀ (x : Site4D N) (μ : Fin 4),
      R.ρ ((U (x, μ))⁻¹) * ω x = ω (shiftSite4D x μ) * R.ρ ((U (x, μ))⁻¹) := by
    intro x μ
    have hmul1 : R.ρ ((U (x, μ))⁻¹) * R.ρ (U (x, μ)) = 1 := by
      rw [← R.ρ_mul, inv_mul_cancel, R.ρ_one]
    have hmul2 : R.ρ (U (x, μ)) * R.ρ ((U (x, μ))⁻¹) = 1 := by
      rw [← R.ρ_mul, mul_inv_cancel, R.ρ_one]
    calc R.ρ ((U (x, μ))⁻¹) * ω x
        = R.ρ ((U (x, μ))⁻¹) * (ω x * (R.ρ (U (x, μ)) * R.ρ ((U (x, μ))⁻¹))) := by
          rw [hmul2, Matrix.mul_one]
      _ = R.ρ ((U (x, μ))⁻¹) * (R.ρ (U (x, μ)) * ω (shiftSite4D x μ)) *
            R.ρ ((U (x, μ))⁻¹) := by
          rw [← Matrix.mul_assoc (ω x), ← hpar x μ]; simp only [Matrix.mul_assoc]
      _ = ω (shiftSite4D x μ) * R.ρ ((U (x, μ))⁻¹) := by
          rw [← Matrix.mul_assoc (R.ρ ((U (x, μ))⁻¹)) (R.ρ (U (x, μ))), hmul1, Matrix.one_mul]
  have hnorm : ∀ x : Site4D N, frobNorm (ω x) = frobNorm (ω 0) :=
    site4D_connected_induction_iobs rfl fun x μ hx ↦ by
      have h1 : ω x = R.ρ (U (x, μ)) * ω (shiftSite4D x μ) * (R.ρ (U (x, μ)))ᴴ :=
        (sub_eq_zero.mp (hall (x, μ))).symm
      rw [h1, frobNorm_unitary_conj_eq_iobs (R.ρ_unitary _) (R.ρ_conjTranspose_mul _) _] at hx
      exact hx
  refine ⟨hnorm, fun p ↦ ?_⟩
  set x := p.1
  set μ := p.2.1.1
  set ν := p.2.1.2
  have hcomm_sh : shiftSite4D (shiftSite4D x μ) ν = shiftSite4D (shiftSite4D x ν) μ := by
    rw [shiftSite4D_eq_add_single, shiftSite4D_eq_add_single,
      shiftSite4D_eq_add_single, shiftSite4D_eq_add_single]
    abel
  change R.ρ (U (x, μ) * U (shiftSite4D x μ, ν) * (U (shiftSite4D x ν, μ))⁻¹ * (U (x, ν))⁻¹) *
      ω x =
    ω x * R.ρ (U (x, μ) * U (shiftSite4D x μ, ν) * (U (shiftSite4D x ν, μ))⁻¹ * (U (x, ν))⁻¹)
  rw [R.ρ_mul, R.ρ_mul, R.ρ_mul]
  calc R.ρ (U (x, μ)) * R.ρ (U (shiftSite4D x μ, ν)) * R.ρ ((U (shiftSite4D x ν, μ))⁻¹) *
          R.ρ ((U (x, ν))⁻¹) * ω x
      = R.ρ (U (x, μ)) * R.ρ (U (shiftSite4D x μ, ν)) * R.ρ ((U (shiftSite4D x ν, μ))⁻¹) *
          (R.ρ ((U (x, ν))⁻¹) * ω x) := by simp only [Matrix.mul_assoc]
    _ = R.ρ (U (x, μ)) * R.ρ (U (shiftSite4D x μ, ν)) *
          (R.ρ ((U (shiftSite4D x ν, μ))⁻¹) * ω (shiftSite4D x ν)) * R.ρ ((U (x, ν))⁻¹) := by
        rw [hpar_inv x ν]; simp only [Matrix.mul_assoc]
    _ = R.ρ (U (x, μ)) * (R.ρ (U (shiftSite4D x μ, ν)) * ω (shiftSite4D (shiftSite4D x μ) ν)) *
          R.ρ ((U (shiftSite4D x ν, μ))⁻¹) * R.ρ ((U (x, ν))⁻¹) := by
        rw [hpar_inv (shiftSite4D x ν) μ, ← hcomm_sh]; simp only [Matrix.mul_assoc]
    _ = (R.ρ (U (x, μ)) * ω (shiftSite4D x μ)) * R.ρ (U (shiftSite4D x μ, ν)) *
          R.ρ ((U (shiftSite4D x ν, μ))⁻¹) * R.ρ ((U (x, ν))⁻¹) := by
        rw [hpar (shiftSite4D x μ) ν]; simp only [Matrix.mul_assoc]
    _ = ω x * (R.ρ (U (x, μ)) * R.ρ (U (shiftSite4D x μ, ν)) * R.ρ ((U (shiftSite4D x ν, μ))⁻¹) *
          R.ρ ((U (x, ν))⁻¹)) := by
        rw [hpar x μ]; simp only [Matrix.mul_assoc]

/-- **`IOBS1f` (`abelian_const_zeroMode_vs_noncomm_holonomy_rigidity`):**
    1. **Abelian flat zero mode (`U(1)`):** whenever `R.ρ (U e)` commutes with `A₀` on every link,
       the constant field `ω _ := A₀` satisfies `orbitCovLapQuad4D R U (fun _ ↦ A₀) = 0`;
    2. **Non-abelian holonomy zero-mode lifting:** whenever two plaquettes `p₁, p₂` based at `0`
       have trivial centralizer in the target subspace `V` (`∀ A ∈ V, [P₁, A] = 0 → [P₂, A] = 0 →
       A = 0`), every `V`-valued mode `ω` with `orbitCovLapQuad4D R U ω = 0` vanishes **identically
       across `Site4D N`** (`ω = 0`, hence `0 < orbitCovLapQuad4D R U ω` for all `ω ≠ 0`),
       accompanied by the explicit `SUNGroup 2` traceless pair `(su2DiagI, su2OffOne)` whose
       `su(2)` centralizer is `{0}`. -/
theorem abelian_const_zeroMode_vs_noncomm_holonomy_rigidity :
    (∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
      {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
      (R : ContUnitaryRep G d) (U : Link4D N → G) (A₀ : Matrix (Fin d) (Fin d) ℂ),
      (∀ e : Link4D N, R.ρ (U e) * A₀ = A₀ * R.ρ (U e)) →
      orbitCovLapQuad4D R U (fun _ ↦ A₀) = 0) ∧
    (∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
      {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
      (R : ContUnitaryRep G d) (U : Link4D N → G)
      (V : Set (Matrix (Fin d) (Fin d) ℂ))
      (p₁ p₂ : Plaquette4D N),
      p₁.1 = 0 → p₂.1 = 0 →
      (∀ A ∈ V, R.ρ (plaquetteHolonomy4D U p₁) * A = A * R.ρ (plaquetteHolonomy4D U p₁) →
        R.ρ (plaquetteHolonomy4D U p₂) * A = A * R.ρ (plaquetteHolonomy4D U p₂) → A = 0) →
      ∀ ω : Site4D N → Matrix (Fin d) (Fin d) ℂ,
        (∀ x, ω x ∈ V) → orbitCovLapQuad4D R U ω = 0 → ω = 0) ∧
    (∃ g₁ g₂ : SUNGroup 2, ∀ A : Matrix (Fin 2) (Fin 2) ℂ,
      Matrix.trace A = 0 →
      (sunFaithfulGaugeCarrier 2 (by norm_num)).rep.ρ g₁ * A =
        A * (sunFaithfulGaugeCarrier 2 (by norm_num)).rep.ρ g₁ →
      (sunFaithfulGaugeCarrier 2 (by norm_num)).rep.ρ g₂ * A =
        A * (sunFaithfulGaugeCarrier 2 (by norm_num)).rep.ρ g₂ →
      A = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro N _ G _ _ d R U A₀ hcomm
    refine (orbitCovLapQuad4D_zero_iff_and_plaq_comm R U (fun _ ↦ A₀)).1.mpr fun e ↦ ?_
    unfold covGaugeDiff4D
    rw [hcomm e, Matrix.mul_assoc A₀ (R.ρ (U e)) ((R.ρ (U e))ᴴ), R.ρ_unitary (U e),
      Matrix.mul_one, sub_self]
  · intro N _ G _ _ d R U V p₁ p₂ hp₁ hp₂ hcent ω hωV hlap0
    obtain ⟨hnorm, hplaq⟩ := (orbitCovLapQuad4D_zero_iff_and_plaq_comm R U ω).2 hlap0
    have hc₁ := hplaq p₁; rw [hp₁] at hc₁
    have hc₂ := hplaq p₂; rw [hp₂] at hc₂
    have hω0 : ω 0 = 0 := hcent (ω 0) (hωV 0) hc₁ hc₂
    funext x
    have hnx : frobNorm (ω x) = 0 := by rw [hnorm x, hω0, frobNorm_zero]
    exact frobNorm_eq_zero.mp hnx
  · refine ⟨su2DiagI_iobs, su2OffOne_iobs, fun A htr hc1 hc2 ↦ ?_⟩
    have hρ1 : (sunFaithfulGaugeCarrier 2 (by norm_num)).rep.ρ su2DiagI_iobs =
        su2DiagI_iobs.1.1 := rfl
    have hρ2 : (sunFaithfulGaugeCarrier 2 (by norm_num)).rep.ρ su2OffOne_iobs =
        su2OffOne_iobs.1.1 := rfl
    rw [hρ1] at hc1
    rw [hρ2] at hc2
    have htr0 : A 0 0 + A 1 1 = 0 := by
      simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using htr
    have h01 : Complex.I * A 0 1 = -(Complex.I * A 0 1) := by
      have h := congrFun (congrFun hc1 0) 1
      simpa [su2DiagI_iobs, Matrix.mul_apply, Fin.sum_univ_two, mul_comm] using h
    have h10 : -(Complex.I * A 1 0) = Complex.I * A 1 0 := by
      have h := congrFun (congrFun hc1 1) 0
      simpa [su2DiagI_iobs, Matrix.mul_apply, Fin.sum_univ_two, mul_comm] using h
    have hA01 : A 0 1 = 0 := by
      have h2 : (2 : ℂ) * (Complex.I * A 0 1) = 0 := by
        rw [two_mul]
        exact (congrArg (· + Complex.I * A 0 1) h01).trans (neg_add_cancel _)
      exact (mul_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left two_ne_zero)).resolve_left
        Complex.I_ne_zero
    have hA10 : A 1 0 = 0 := by
      have h2 : (2 : ℂ) * (Complex.I * A 1 0) = 0 := by
        rw [two_mul]
        exact (congrArg (· + Complex.I * A 1 0) h10.symm).trans (neg_add_cancel _)
      exact (mul_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left two_ne_zero)).resolve_left
        Complex.I_ne_zero
    have hdiag_eq : A 1 1 = A 0 0 := by
      have h := congrFun (congrFun hc2 0) 1
      simpa [su2OffOne_iobs, Matrix.mul_apply, Fin.sum_univ_two] using h
    have hA00 : A 0 0 = 0 := by
      have h2 : (2 : ℂ) * A 0 0 = 0 := by rw [two_mul]; rw [hdiag_eq] at htr0; exact htr0
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
    ext i j
    fin_cases i <;> fin_cases j
    · exact hA00
    · exact hA01
    · exact hA10
    · exact hdiag_eq.trans hA00

/-- **`IOBS1g` (`boxDispersion3D`):**
    Dimensionless continuum / aspect-2 spatial torus frequency `√(u² + π² ∑_{i : Fin 3} n_i²)` for
    dimensionless mass `u = N * m_gap` and spatial momentum `n : Fin 3 → ℤ`
    (`free_defect.txt`, `free_defect2.txt`, `free_defect3.txt`). -/
def boxDispersion3D (u : ℝ) (n : Fin 3 → ℤ) : ℝ :=
  Real.sqrt (u ^ 2 + Real.pi ^ 2 * ∑ i : Fin 3, ((n i : ℝ) ^ 2))

/-- **`IOBS1h` (`boxMomentumRenyi2Cube`):**
    Full 3D spatial momentum-summed Rényi-2 box defect over the cube `[-K, K]³ ⊂ ℤ³`
    (`Reading Log §§15.1–15.3, 59.1(b), 59.9`). -/
def boxMomentumRenyi2Cube (u : ℝ) (K : ℕ) : ℝ :=
  ∑ n ∈ Fintype.piFinset (fun _ : Fin 3 ↦ Finset.Icc (-(K : ℤ)) (K : ℤ)),
    oscillatorRenyi2Mode (boxDispersion3D u n)

private lemma exp_neg_le_inv_poly5_iobs (n : ℕ) {r : ℝ} (hr0 : 0 ≤ r) :
    Real.exp (-((n : ℝ) + r)) ≤
      1 / ((271828 / 100000 : ℝ) ^ n *
        (1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24 + r ^ 5 / 120)) := by
  have he_gt : (271828 / 100000 : ℝ) < Real.exp 1 := by
    have h10 := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 10
    have hval : (271828 / 100000 : ℝ) <
        ∑ i ∈ Finset.range 10, (1 : ℝ) ^ i / (Nat.factorial i : ℝ) := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
      norm_num
    linarith
  have hn_le : (271828 / 100000 : ℝ) ^ n ≤ Real.exp (n : ℝ) := by
    have hp := pow_le_pow_left₀ (by norm_num) he_gt.le n
    have heq : (Real.exp 1) ^ n = Real.exp (n : ℝ) := by
      rw [← Real.exp_nat_mul, mul_one]
    rwa [heq] at hp
  have hr_le : 1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24 + r ^ 5 / 120 ≤ Real.exp r := by
    have hs := Real.sum_le_exp_of_nonneg hr0 6
    have hexp6 : (∑ i ∈ Finset.range 6, r ^ i / (Nat.factorial i : ℝ)) =
        1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24 + r ^ 5 / 120 := by
      simp [Finset.sum_range_succ, Nat.factorial]
    rwa [hexp6] at hs
  set P := (271828 / 100000 : ℝ) ^ n *
    (1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24 + r ^ 5 / 120)
  have hP_pos : 0 < P := by dsimp [P]; positivity
  have hP_le : P ≤ Real.exp ((n : ℝ) + r) := by
    rw [Real.exp_add]
    exact mul_le_mul hn_le hr_le (by positivity) (Real.exp_pos _).le
  have hmul : Real.exp (-((n : ℝ) + r)) * P ≤ 1 := by
    calc Real.exp (-((n : ℝ) + r)) * P
        ≤ Real.exp (-((n : ℝ) + r)) * Real.exp ((n : ℝ) + r) :=
          mul_le_mul_of_nonneg_left hP_le (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  exact (le_div_iff₀ hP_pos).mpr hmul

private lemma sum_icc_even_le_iobs (h : ℕ → ℝ) (hh_nn : ∀ m : ℕ, 0 ≤ h m) (K : ℕ) :
    (∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), h k.natAbs) ≤
      h 0 + 2 * h 1 + 2 * ∑ j ∈ Finset.range K, h (j + 2) := by
  induction K with
  | zero =>
    have h0 : Finset.Icc (-((0 : ℕ) : ℤ)) ((0 : ℕ) : ℤ) = {0} := by simp
    rw [h0, Finset.sum_singleton]
    simp only [Int.natAbs_zero, Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
    linarith [hh_nn 1]
  | succ m _ =>
    have hexact : ∀ n : ℕ,
        (∑ k ∈ Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ), h k.natAbs) =
          h 0 + 2 * h 1 + 2 * ∑ j ∈ Finset.range n, h (j + 2) := by
      intro n
      induction n with
      | zero =>
        have h1 : Finset.Icc (-((0 + 1 : ℕ) : ℤ)) ((0 + 1 : ℕ) : ℤ) = {-1, 0, 1} := by decide
        rw [h1]
        simp [Finset.sum_insert]
        ring
      | succ n ihn =>
        set S_prev := Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ)
        set a_pos : ℤ := ((n + 2 : ℕ) : ℤ)
        set a_neg : ℤ := -((n + 2 : ℕ) : ℤ)
        have hsplit : Finset.Icc a_neg a_pos = insert a_pos (insert a_neg S_prev) := by
          ext z
          simp only [S_prev, a_pos, a_neg, Finset.mem_Icc, Finset.mem_insert]
          omega
        have hnot1 : a_pos ∉ insert a_neg S_prev := by
          simp only [S_prev, a_pos, a_neg, Finset.mem_insert, Finset.mem_Icc]
          omega
        have hnot2 : a_neg ∉ S_prev := by
          simp only [S_prev, a_neg, Finset.mem_Icc]
          omega
        have habs_p : a_pos.natAbs = n + 2 := Int.natAbs_natCast (n + 2)
        have habs_n : a_neg.natAbs = n + 2 := by
          dsimp only [a_neg]; rw [Int.natAbs_neg]; exact Int.natAbs_natCast (n + 2)
        change (∑ k ∈ Finset.Icc a_neg a_pos, h k.natAbs) = _
        rw [hsplit, Finset.sum_insert hnot1, Finset.sum_insert hnot2, habs_p, habs_n, ihn,
          Finset.sum_range_succ]
        ring
    have hn_le : (∑ j ∈ Finset.range m, h (j + 2)) ≤ ∑ j ∈ Finset.range (m + 1), h (j + 2) := by
      rw [Finset.sum_range_succ]
      linarith [hh_nn (m + 2)]
    rw [hexact m]
    linarith

private lemma boxDispersion3D_three_axis_lower_iobs {u : ℝ} (_hu : 0 ≤ u) (n : Fin 3 → ℤ) :
    (1 / 3 : ℝ) * Real.sqrt (u ^ 2 + 3 * Real.pi ^ 2 * (n 0 : ℝ) ^ 2) +
      (1 / 3 : ℝ) * Real.sqrt (u ^ 2 + 3 * Real.pi ^ 2 * (n 1 : ℝ) ^ 2) +
      (1 / 3 : ℝ) * Real.sqrt (u ^ 2 + 3 * Real.pi ^ 2 * (n 2 : ℝ) ^ 2) ≤
      boxDispersion3D u n := by
  set A₀ := Real.sqrt (u ^ 2 + 3 * Real.pi ^ 2 * (n 0 : ℝ) ^ 2)
  set A₁ := Real.sqrt (u ^ 2 + 3 * Real.pi ^ 2 * (n 1 : ℝ) ^ 2)
  set A₂ := Real.sqrt (u ^ 2 + 3 * Real.pi ^ 2 * (n 2 : ℝ) ^ 2)
  have hA₀_sq : A₀ ^ 2 = u ^ 2 + 3 * Real.pi ^ 2 * (n 0 : ℝ) ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hA₁_sq : A₁ ^ 2 = u ^ 2 + 3 * Real.pi ^ 2 * (n 1 : ℝ) ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hA₂_sq : A₂ ^ 2 = u ^ 2 + 3 * Real.pi ^ 2 * (n 2 : ℝ) ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hsum_fin3 : (∑ i : Fin 3, ((n i : ℝ) ^ 2)) =
      (n 0 : ℝ) ^ 2 + (n 1 : ℝ) ^ 2 + (n 2 : ℝ) ^ 2 := by
    rw [Fin.sum_univ_three]
  have hcs : ((1 / 3 : ℝ) * A₀ + (1 / 3 : ℝ) * A₁ + (1 / 3 : ℝ) * A₂) ^ 2 ≤
      u ^ 2 + Real.pi ^ 2 * ∑ i : Fin 3, ((n i : ℝ) ^ 2) := by
    rw [hsum_fin3]
    nlinarith [sq_nonneg (A₀ - A₁), sq_nonneg (A₁ - A₂), sq_nonneg (A₂ - A₀),
      hA₀_sq, hA₁_sq, hA₂_sq]
  have hnn : 0 ≤ (1 / 3 : ℝ) * A₀ + (1 / 3 : ℝ) * A₁ + (1 / 3 : ℝ) * A₂ := by
    have : 0 ≤ A₀ := Real.sqrt_nonneg _
    have : 0 ≤ A₁ := Real.sqrt_nonneg _
    have : 0 ≤ A₂ := Real.sqrt_nonneg _
    linarith
  unfold boxDispersion3D
  have hrt := Real.sqrt_le_sqrt hcs
  rwa [Real.sqrt_sq hnn] at hrt

private lemma boxMomentumRenyi2Cube_le_cubed_1d_iobs
    {u a w₁ : ℝ} (hu_pos : 0 < u) (ha_nn : 0 ≤ a)
    (hw₁ : w₁ ≤ (1 / 3 : ℝ) * Real.sqrt (u ^ 2 + (148 / 5 : ℝ)))
    (hquad : ∀ m : ℝ, 9 * (a + (3 / 2 : ℝ) * m) ^ 2 ≤ u ^ 2 + (148 / 5 : ℝ) * m ^ 2)
    (K : ℕ) :
    let q : ℝ := Real.exp (-3 / 2)
    boxMomentumRenyi2Cube u K ≤
      (2 / (1 - Real.exp (-u))) *
        (Real.exp (-(u / 3)) + 2 * Real.exp (-w₁) +
          2 * Real.exp (-(a + 3)) / (1 - q)) ^ 3 := by
  intro q
  have hpi_gt : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  have h3pi2 : (148 / 5 : ℝ) ≤ 3 * Real.pi ^ 2 := by
    have hp := pow_le_pow_left₀ (by norm_num) hpi_gt.le 2
    nlinarith
  have heu_lt1 : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1meu_pos : 0 < 1 - Real.exp (-u) := by linarith
  obtain ⟨hb_mode, _, _⟩ := oscillatorRenyi2Mode_bounds_and_massless_hot
  -- Pointwise bound `oscillatorRenyi2Mode w ≤ (2 / (1 - exp(-u))) * exp(-w)` for `u ≤ w`.
  have hmode_exp : ∀ {w : ℝ}, u ≤ w →
      oscillatorRenyi2Mode w ≤ (2 / (1 - Real.exp (-u))) * Real.exp (-w) := fun {w} hwu ↦ by
    have hw_pos : 0 < w := lt_of_lt_of_le hu_pos hwu
    have hub := (hb_mode hw_pos).2
    have hew_gt1 : 1 < Real.exp w := Real.one_lt_exp_iff.mpr hw_pos
    have hden_pos : 0 < Real.exp w - 1 := by linarith
    have he_neg_le : Real.exp (-w) ≤ Real.exp (-u) := Real.exp_le_exp.mpr (by linarith)
    have h1 : 1 - Real.exp (-u) ≤ 1 - Real.exp (-w) := by linarith
    have hid : Real.exp w * (1 - Real.exp (-w)) = Real.exp w - 1 := by
      rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hmul : (1 - Real.exp (-u)) * 2 ≤ (Real.exp w - 1) * (2 * Real.exp (-w)) := by
      have hm : Real.exp w * (1 - Real.exp (-u)) ≤ Real.exp w - 1 := by
        rw [← hid]
        exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos w).le
      have hm2 := mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ 2 * Real.exp (-w))
      have hexp_c : Real.exp w * (2 * Real.exp (-w)) = 2 := by
        calc Real.exp w * (2 * Real.exp (-w))
            = 2 * (Real.exp w * Real.exp (-w)) := by ring
          _ = 2 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      linarith [show Real.exp w * (1 - Real.exp (-u)) * (2 * Real.exp (-w)) =
        (1 - Real.exp (-u)) * (Real.exp w * (2 * Real.exp (-w))) by ring]
    refine hub.trans ?_
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hden_pos h1meu_pos]
    linarith
  let g1 : ℤ → ℝ := fun k ↦
    Real.exp (-(1 / 3 : ℝ) * Real.sqrt (u ^ 2 + 3 * Real.pi ^ 2 * (k : ℝ) ^ 2))
  let h1 : ℕ → ℝ := fun m ↦
    Real.exp (-(1 / 3 : ℝ) * Real.sqrt (u ^ 2 + 3 * Real.pi ^ 2 * (m : ℝ) ^ 2))
  have hg1_eq : ∀ k : ℤ, g1 k = h1 k.natAbs := fun k ↦ by
    dsimp [g1, h1]
    have hsq : (k : ℝ) ^ 2 = (k.natAbs : ℝ) ^ 2 := by
      have habs : |(k : ℝ)| = (k.natAbs : ℝ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rw [← sq_abs (k : ℝ), habs]
    rw [hsq]
  have hterm_3d : ∀ n : Fin 3 → ℤ,
      oscillatorRenyi2Mode (boxDispersion3D u n) ≤
        (2 / (1 - Real.exp (-u))) * ∏ i : Fin 3, g1 (n i) := fun n ↦ by
    have hdisp_ge_u : u ≤ boxDispersion3D u n := by
      unfold boxDispersion3D
      refine (Real.sqrt_sq hu_pos.le).symm.le.trans (Real.sqrt_le_sqrt ?_)
      have hnn : 0 ≤ Real.pi ^ 2 * ∑ i : Fin 3, ((n i : ℝ) ^ 2) :=
        mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      linarith
    have hm1 := hmode_exp hdisp_ge_u
    have h3ax := boxDispersion3D_three_axis_lower_iobs hu_pos.le n
    have hexp_le : Real.exp (-boxDispersion3D u n) ≤ ∏ i : Fin 3, g1 (n i) := by
      rw [Fin.prod_univ_three]
      dsimp [g1]
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    exact hm1.trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))
  set S_K := Finset.Icc (-(K : ℤ)) (K : ℤ)
  have hcube_le : boxMomentumRenyi2Cube u K ≤
      (2 / (1 - Real.exp (-u))) * (∑ k ∈ S_K, g1 k) ^ 3 := by
    unfold boxMomentumRenyi2Cube
    calc (∑ n ∈ Fintype.piFinset (fun _ : Fin 3 ↦ S_K),
            oscillatorRenyi2Mode (boxDispersion3D u n))
        ≤ ∑ n ∈ Fintype.piFinset (fun _ : Fin 3 ↦ S_K),
            (2 / (1 - Real.exp (-u))) * ∏ i : Fin 3, g1 (n i) :=
          Finset.sum_le_sum fun n _ ↦ hterm_3d n
      _ = (2 / (1 - Real.exp (-u))) *
            ∑ n ∈ Fintype.piFinset (fun _ : Fin 3 ↦ S_K), ∏ i : Fin 3, g1 (n i) := by
          rw [← Finset.mul_sum]
      _ = (2 / (1 - Real.exp (-u))) * (∑ k ∈ S_K, g1 k) ^ 3 := by
          rw [← Finset.sum_pow' S_K g1 3]
  -- Bound the 1D sum `∑ k ∈ S_K, g1 k`!
  have hh0 : h1 0 = Real.exp (-(u / 3)) := by
    have hz : Real.sqrt (u ^ 2 + 3 * Real.pi ^ 2 * ((0 : ℕ) : ℝ) ^ 2) = u := by
      rw [Nat.cast_zero, zero_pow two_ne_zero, mul_zero, add_zero, Real.sqrt_sq hu_pos.le]
    change Real.exp (-(1 / 3 : ℝ) * Real.sqrt (u ^ 2 + 3 * Real.pi ^ 2 * ((0 : ℕ) : ℝ) ^ 2)) = _
    rw [hz]; congr 1; ring
  have hh1 : h1 1 ≤ Real.exp (-w₁) := by
    dsimp [h1]
    refine Real.exp_le_exp.mpr ?_
    have hrt : Real.sqrt (u ^ 2 + (148 / 5 : ℝ)) ≤
        Real.sqrt (u ^ 2 + 3 * Real.pi ^ 2 * (1 : ℝ) ^ 2) :=
      Real.sqrt_le_sqrt (by linarith)
    linarith
  have hhm : ∀ j : ℕ, h1 (j + 2) ≤ Real.exp (-(a + 3)) * q ^ j := fun j ↦ by
    dsimp [h1]
    set m : ℝ := ((j + 2 : ℕ) : ℝ)
    have hm_pos : 0 ≤ a + (3 / 2 : ℝ) * m := by dsimp [m]; positivity
    have hsq_le : (a + (3 / 2 : ℝ) * m) ^ 2 ≤
        ((1 / 3 : ℝ) * Real.sqrt (u ^ 2 + 3 * Real.pi ^ 2 * m ^ 2)) ^ 2 := by
      have h1 : 9 * (a + (3 / 2 : ℝ) * m) ^ 2 ≤ u ^ 2 + 3 * Real.pi ^ 2 * m ^ 2 :=
        (hquad m).trans (by nlinarith [sq_nonneg m, h3pi2])
      have h2 : ((1 / 3 : ℝ) * Real.sqrt (u ^ 2 + 3 * Real.pi ^ 2 * m ^ 2)) ^ 2 =
          (1 / 9 : ℝ) * (u ^ 2 + 3 * Real.pi ^ 2 * m ^ 2) := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; norm_num
      rw [h2]; linarith
    have hlin : a + (3 / 2 : ℝ) * m ≤
        (1 / 3 : ℝ) * Real.sqrt (u ^ 2 + 3 * Real.pi ^ 2 * m ^ 2) := by
      have hrt := Real.sqrt_le_sqrt hsq_le
      rwa [Real.sqrt_sq hm_pos, Real.sqrt_sq (by positivity)] at hrt
    have hpow : q ^ j = Real.exp ((j : ℝ) * (-3 / 2 : ℝ)) := (Real.exp_nat_mul _ j).symm
    rw [hpow, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hm_eq : m = (j : ℝ) + 2 := by dsimp [m]; push_cast; ring
    linarith
  have hq_nn : 0 ≤ q := (Real.exp_pos _).le
  have hq_lt1 : q < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hgeom : (∑ j ∈ Finset.range K, q ^ j) ≤ 1 / (1 - q) := by
    have h1mq : 0 < 1 - q := by linarith
    refine (le_div_iff₀ h1mq).mpr ?_
    have hid : (∑ j ∈ Finset.range K, q ^ j) * (1 - q) = 1 - q ^ K := by
      have h := geom_sum_mul q K
      linarith [show q - 1 = -(1 - q) by ring]
    rw [hid]
    linarith [pow_nonneg hq_nn K]
  have h1d_le : (∑ k ∈ S_K, g1 k) ≤
      Real.exp (-(u / 3)) + 2 * Real.exp (-w₁) + 2 * Real.exp (-(a + 3)) / (1 - q) := by
    simp_rw [hg1_eq]
    have hs := sum_icc_even_le_iobs h1 (fun m ↦ (Real.exp_pos _).le) K
    have htail : (∑ j ∈ Finset.range K, h1 (j + 2)) ≤ Real.exp (-(a + 3)) / (1 - q) := by
      calc (∑ j ∈ Finset.range K, h1 (j + 2))
          ≤ ∑ j ∈ Finset.range K, Real.exp (-(a + 3)) * q ^ j :=
            Finset.sum_le_sum fun j _ ↦ hhm j
        _ = Real.exp (-(a + 3)) * ∑ j ∈ Finset.range K, q ^ j := (Finset.mul_sum _ _ _).symm
        _ ≤ Real.exp (-(a + 3)) * (1 / (1 - q)) :=
            mul_le_mul_of_nonneg_left hgeom (Real.exp_pos _).le
        _ = Real.exp (-(a + 3)) / (1 - q) := mul_one_div _ _
    rw [hh0] at hs
    have htail2 : 2 * (∑ j ∈ Finset.range K, h1 (j + 2)) ≤
        2 * Real.exp (-(a + 3)) / (1 - q) := by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left htail (by norm_num)
    exact hs.trans (by linarith [hh1, htail2])
  have h1d_nn : 0 ≤ ∑ k ∈ S_K, g1 k := Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
  exact hcube_le.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1d_nn h1d_le 3) (by positivity))

/-- **`IOBS1i` (`boxMomentumRenyi2Cube_cold_one_and_six_species`):**
    1. **Exact `n = 0` + `6` nearest `|n|_1 = 1` shell bounds (`free_defect3.txt`, `§59.9`):**
       for `0 < u` and `1 ≤ K`, `6 * oscillatorRenyi2Mode (Real.sqrt (u ^ 2 + Real.pi ^ 2)) <
       6 * oscillatorRenyi2Mode u` and
       `oscillatorRenyi2Mode u + 6 * oscillatorRenyi2Mode (Real.sqrt (u ^ 2 + Real.pi ^ 2)) ≤
       boxMomentumRenyi2Cube u K`;
    2. **1-species full momentum-summed cold bound (`free_defect.txt` / `free_defect3.txt`):**
       for **every** `8 ≤ u` and **every** `K : ℕ`, `boxMomentumRenyi2Cube u K < 1 / 80`;
    3. **6-species full momentum-summed cold bound (`free_defect2.txt`, `§59.1(b)`):**
       for **every** `10 ≤ u` and **every** `K : ℕ`, `6 * boxMomentumRenyi2Cube u K < 1 / 80`. -/
theorem boxMomentumRenyi2Cube_cold_one_and_six_species :
    (∀ {u : ℝ} (K : ℕ), 0 < u → 1 ≤ K →
      6 * oscillatorRenyi2Mode (Real.sqrt (u ^ 2 + Real.pi ^ 2)) <
        6 * oscillatorRenyi2Mode u ∧
      oscillatorRenyi2Mode u +
        6 * oscillatorRenyi2Mode (Real.sqrt (u ^ 2 + Real.pi ^ 2)) ≤
          boxMomentumRenyi2Cube u K) ∧
    (∀ {u : ℝ} (K : ℕ), 8 ≤ u → boxMomentumRenyi2Cube u K < 1 / 80) ∧
    (∀ {u : ℝ} (K : ℕ), 10 ≤ u → 6 * boxMomentumRenyi2Cube u K < 1 / 80) := by
  obtain ⟨_, hanti, _⟩ := oscillatorRenyi2Mode_bounds_and_massless_hot
  have hcube_anti : ∀ {u₁ u₂ : ℝ} (K : ℕ), 0 < u₁ → u₁ ≤ u₂ →
      boxMomentumRenyi2Cube u₂ K ≤ boxMomentumRenyi2Cube u₁ K := fun {u₁ u₂} K hu₁ h12 ↦ by
    unfold boxMomentumRenyi2Cube
    refine Finset.sum_le_sum fun n _ ↦ ?_
    rcases eq_or_lt_of_le h12 with rfl | hlt
    · exact le_rfl
    · have hw1_pos : 0 < boxDispersion3D u₁ n := by
        unfold boxDispersion3D
        exact Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos hu₁)
          (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
      have hw_lt : boxDispersion3D u₁ n < boxDispersion3D u₂ n := by
        unfold boxDispersion3D
        exact Real.sqrt_lt_sqrt
          (add_nonneg (sq_nonneg _)
            (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
          (by nlinarith)
      exact (hanti hw1_pos hw_lt).le
  refine ⟨?_, ?_, ?_⟩
  · intro u K hu hK1
    have hlt_w : u < Real.sqrt (u ^ 2 + Real.pi ^ 2) :=
      (Real.sqrt_sq hu.le).symm.le.trans_lt
        (Real.sqrt_lt_sqrt (sq_nonneg u) (by linarith [sq_pos_of_pos Real.pi_pos]))
    have h6_lt : 6 * oscillatorRenyi2Mode (Real.sqrt (u ^ 2 + Real.pi ^ 2)) <
        6 * oscillatorRenyi2Mode u := by linarith [hanti hu hlt_w]
    -- Exhibit the 7 distinct lattice vectors `{0, ±e₀, ±e₁, ±e₂}` inside `[-K, K]³` for `1 ≤ K`.
    let v0 : Fin 3 → ℤ := ![0, 0, 0]
    let vp0 : Fin 3 → ℤ := ![1, 0, 0]
    let vm0 : Fin 3 → ℤ := ![-1, 0, 0]
    let vp1 : Fin 3 → ℤ := ![0, 1, 0]
    let vm1 : Fin 3 → ℤ := ![0, -1, 0]
    let vp2 : Fin 3 → ℤ := ![0, 0, 1]
    let vm2 : Fin 3 → ℤ := ![0, 0, -1]
    let S7 : Finset (Fin 3 → ℤ) := {v0, vp0, vm0, vp1, vm1, vp2, vm2}
    have hsub : S7 ⊆ Fintype.piFinset (fun _ : Fin 3 ↦ Finset.Icc (-(K : ℤ)) (K : ℤ)) := by
      intro v hv
      rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_Icc]
      have hK_z : (1 : ℤ) ≤ (K : ℤ) := by exact_mod_cast hK1
      simp only [S7, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        fin_cases i <;> simp [v0, vp0, vm0, vp1, vm1, vp2, vm2] <;> omega
    have hmode_nn : ∀ n : Fin 3 → ℤ, 0 ≤ oscillatorRenyi2Mode (boxDispersion3D u n) := fun n ↦ by
      have hw_pos : 0 < boxDispersion3D u n := by
        unfold boxDispersion3D
        exact Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos hu)
          (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
      exact le_trans (by positivity) (oscillatorRenyi2Mode_bounds_and_massless_hot.1 hw_pos).1
    have hle_sum : (∑ n ∈ S7, oscillatorRenyi2Mode (boxDispersion3D u n)) ≤
        boxMomentumRenyi2Cube u K :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ ↦ hmode_nn n
    have hdisp0 : boxDispersion3D u v0 = u := by
      unfold boxDispersion3D
      rw [Fin.sum_univ_three]
      simp [v0, Real.sqrt_sq hu.le]
    have hdisp1 : ∀ v ∈ ({vp0, vm0, vp1, vm1, vp2, vm2} : Finset (Fin 3 → ℤ)),
        boxDispersion3D u v = Real.sqrt (u ^ 2 + Real.pi ^ 2) := by
      intro v hv
      unfold boxDispersion3D
      rw [Fin.sum_univ_three]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [vp0, vm0, vp1, vm1, vp2, vm2]
    have hne0 : v0 ∉ ({vp0, vm0, vp1, vm1, vp2, vm2} : Finset (Fin 3 → ℤ)) := by decide
    have hcard6 : ({vp0, vm0, vp1, vm1, vp2, vm2} : Finset (Fin 3 → ℤ)).card = 6 := by decide
    have hS7_eq : (∑ n ∈ S7, oscillatorRenyi2Mode (boxDispersion3D u n)) =
        oscillatorRenyi2Mode u +
          6 * oscillatorRenyi2Mode (Real.sqrt (u ^ 2 + Real.pi ^ 2)) := by
      dsimp [S7]
      rw [Finset.sum_insert hne0, hdisp0,
        Finset.sum_congr rfl (fun v hv ↦ by rw [hdisp1 v hv]),
        Finset.sum_const, hcard6, nsmul_eq_mul]
      norm_num
    exact ⟨h6_lt, hS7_eq ▸ hle_sum⟩
  · -- 1-species bound at `8 ≤ u` (`boxMomentumRenyi2Cube 8 K < 1 / 80`).
    intro u K hu8
    refine lt_of_le_of_lt (hcube_anti K (by norm_num) hu8) ?_
    have hw1_8 : (161 / 50 : ℝ) ≤ (1 / 3 : ℝ) * Real.sqrt ((8 : ℝ) ^ 2 + (148 / 5 : ℝ)) := by
      have hsq : ((483 / 50 : ℝ)) ^ 2 ≤ (8 : ℝ) ^ 2 + (148 / 5 : ℝ) := by norm_num
      have hrt := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (by norm_num)] at hrt
      linarith
    have hquad_8 : ∀ m : ℝ, 9 * ((7 / 5 : ℝ) + (3 / 2 : ℝ) * m) ^ 2 ≤
        (8 : ℝ) ^ 2 + (148 / 5 : ℝ) * m ^ 2 := fun m ↦ by
      nlinarith [sq_nonneg ((187 / 20 : ℝ) * m - (189 / 10 : ℝ))]
    have hmain8 := boxMomentumRenyi2Cube_le_cubed_1d_iobs (u := 8) (a := 7 / 5) (w₁ := 161 / 50)
      (by norm_num) (by norm_num) hw1_8 hquad_8 K
    have he8 := exp_neg_le_inv_poly5_iobs 8 (r := 0) le_rfl
    have he83 := exp_neg_le_inv_poly5_iobs 2 (r := 2 / 3) (by norm_num)
    have hew1 := exp_neg_le_inv_poly5_iobs 3 (r := 11 / 50) (by norm_num)
    have hea3 := exp_neg_le_inv_poly5_iobs 4 (r := 2 / 5) (by norm_num)
    have heq := exp_neg_le_inv_poly5_iobs 1 (r := 1 / 2) (by norm_num)
    have hb_e8 : Real.exp (-8 : ℝ) ≤ 1 / (271828 / 100000 : ℝ) ^ 8 := by
      simpa using he8
    have hb_83 : Real.exp (-((8 : ℝ) / 3)) ≤
        1 / ((271828 / 100000 : ℝ) ^ 2 *
          (1 + (2 / 3 : ℝ) + (2 / 3 : ℝ) ^ 2 / 2 + (2 / 3 : ℝ) ^ 3 / 6 +
            (2 / 3 : ℝ) ^ 4 / 24 + (2 / 3 : ℝ) ^ 5 / 120)) := by
      have h := he83
      rw [show -(((2 : ℕ) : ℝ) + 2 / 3) = -((8 : ℝ) / 3) by norm_num] at h
      exact h
    have hb_w1 : Real.exp (-(161 / 50 : ℝ)) ≤
        1 / ((271828 / 100000 : ℝ) ^ 3 *
          (1 + (11 / 50 : ℝ) + (11 / 50 : ℝ) ^ 2 / 2 + (11 / 50 : ℝ) ^ 3 / 6 +
            (11 / 50 : ℝ) ^ 4 / 24 + (11 / 50 : ℝ) ^ 5 / 120)) := by
      have h := hew1
      rw [show -(((3 : ℕ) : ℝ) + 11 / 50) = -(161 / 50 : ℝ) by norm_num] at h
      exact h
    have hb_a3 : Real.exp (-((7 / 5 : ℝ) + 3)) ≤
        1 / ((271828 / 100000 : ℝ) ^ 4 *
          (1 + (2 / 5 : ℝ) + (2 / 5 : ℝ) ^ 2 / 2 + (2 / 5 : ℝ) ^ 3 / 6 +
            (2 / 5 : ℝ) ^ 4 / 24 + (2 / 5 : ℝ) ^ 5 / 120)) := by
      have h := hea3
      rw [show -(((4 : ℕ) : ℝ) + 2 / 5) = -((7 / 5 : ℝ) + 3) by norm_num] at h
      exact h
    have hb_q : Real.exp (-3 / 2 : ℝ) ≤
        1 / ((271828 / 100000 : ℝ) ^ 1 *
          (1 + (1 / 2 : ℝ) + (1 / 2 : ℝ) ^ 2 / 2 + (1 / 2 : ℝ) ^ 3 / 6 +
            (1 / 2 : ℝ) ^ 4 / 24 + (1 / 2 : ℝ) ^ 5 / 120)) := by
      have h := heq
      rw [show -(((1 : ℕ) : ℝ) + 1 / 2) = (-3 / 2 : ℝ) by norm_num] at h
      exact h
    -- Replace each irrational exponential by a compact 4-digit rational ceiling!
    have cr_e8 : Real.exp (-8 : ℝ) ≤ 1 / 2900 := hb_e8.trans (by norm_num)
    have cr_83 : Real.exp (-((8 : ℝ) / 3)) ≤ 696 / 10000 := hb_83.trans (by norm_num)
    have cr_w1 : Real.exp (-(161 / 50 : ℝ)) ≤ 400 / 10000 := hb_w1.trans (by norm_num)
    have cr_a3 : Real.exp (-((7 / 5 : ℝ) + 3)) ≤ 123 / 10000 := hb_a3.trans (by norm_num)
    have cr_q : Real.exp (-3 / 2 : ℝ) ≤ 2232 / 10000 := hb_q.trans (by norm_num)
    have hpref : 2 / (1 - Real.exp (-8 : ℝ)) ≤ 2 / (1 - 1 / 2900) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    have htail : 2 * Real.exp (-((7 / 5 : ℝ) + 3)) / (1 - Real.exp (-3 / 2 : ℝ)) ≤
        2 * (123 / 10000 : ℝ) / (1 - 2232 / 10000) := by
      have hn : 2 * Real.exp (-((7 / 5 : ℝ) + 3)) ≤ 2 * (123 / 10000 : ℝ) := by linarith
      have hq1 : Real.exp (-3 / 2 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      exact (div_le_div_of_nonneg_right hn (by linarith)).trans
        (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith))
    have hs_le : Real.exp (-((8 : ℝ) / 3)) + 2 * Real.exp (-(161 / 50 : ℝ)) +
        2 * Real.exp (-((7 / 5 : ℝ) + 3)) / (1 - Real.exp (-3 / 2 : ℝ)) ≤
        (696 / 10000 : ℝ) + 2 * (400 / 10000 : ℝ) +
          2 * (123 / 10000 : ℝ) / (1 - 2232 / 10000) := by linarith
    have hs_nn : 0 ≤ Real.exp (-((8 : ℝ) / 3)) + 2 * Real.exp (-(161 / 50 : ℝ)) +
        2 * Real.exp (-((7 / 5 : ℝ) + 3)) / (1 - Real.exp (-3 / 2 : ℝ)) := by
      have : Real.exp (-3 / 2 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      have : 0 < 1 - Real.exp (-3 / 2 : ℝ) := by linarith
      positivity
    calc boxMomentumRenyi2Cube 8 K
        ≤ (2 / (1 - 1 / 2900 : ℝ)) *
            ((696 / 10000 : ℝ) + 2 * (400 / 10000 : ℝ) +
              2 * (123 / 10000 : ℝ) / (1 - 2232 / 10000)) ^ 3 :=
          hmain8.trans (mul_le_mul hpref (pow_le_pow_left₀ hs_nn hs_le 3)
            (pow_nonneg hs_nn 3) (by norm_num))
      _ < 1 / 80 := by norm_num
  · -- 6-species bound at `10 ≤ u` (`6 * boxMomentumRenyi2Cube 10 K < 1 / 80`).
    intro u K hu10
    have hle10 := hcube_anti K (by norm_num) hu10
    have hw1_10 : (379 / 100 : ℝ) ≤ (1 / 3 : ℝ) * Real.sqrt ((10 : ℝ) ^ 2 + (148 / 5 : ℝ)) := by
      have hsq : ((1137 / 100 : ℝ)) ^ 2 ≤ (10 : ℝ) ^ 2 + (148 / 5 : ℝ) := by norm_num
      have hrt := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (by norm_num)] at hrt
      linarith
    have hquad_10 : ∀ m : ℝ, 9 * ((37 / 20 : ℝ) + (3 / 2 : ℝ) * m) ^ 2 ≤
        (10 : ℝ) ^ 2 + (148 / 5 : ℝ) * m ^ 2 := fun m ↦ by
      nlinarith [sq_nonneg ((187 / 20 : ℝ) * m - (999 / 40 : ℝ))]
    have hmain10 := boxMomentumRenyi2Cube_le_cubed_1d_iobs (u := 10) (a := 37 / 20)
      (w₁ := 379 / 100) (by norm_num) (by norm_num) hw1_10 hquad_10 K
    have he10 := exp_neg_le_inv_poly5_iobs 10 (r := 0) le_rfl
    have he103 := exp_neg_le_inv_poly5_iobs 3 (r := 1 / 3) (by norm_num)
    have hew1 := exp_neg_le_inv_poly5_iobs 3 (r := 79 / 100) (by norm_num)
    have hea3 := exp_neg_le_inv_poly5_iobs 4 (r := 17 / 20) (by norm_num)
    have heq := exp_neg_le_inv_poly5_iobs 1 (r := 1 / 2) (by norm_num)
    have hb_e10 : Real.exp (-10 : ℝ) ≤ 1 / (271828 / 100000 : ℝ) ^ 10 := by
      simpa using he10
    have hb_103 : Real.exp (-((10 : ℝ) / 3)) ≤
        1 / ((271828 / 100000 : ℝ) ^ 3 *
          (1 + (1 / 3 : ℝ) + (1 / 3 : ℝ) ^ 2 / 2 + (1 / 3 : ℝ) ^ 3 / 6 +
            (1 / 3 : ℝ) ^ 4 / 24 + (1 / 3 : ℝ) ^ 5 / 120)) := by
      have h := he103
      rw [show -(((3 : ℕ) : ℝ) + 1 / 3) = -((10 : ℝ) / 3) by norm_num] at h
      exact h
    have hb_w1 : Real.exp (-(379 / 100 : ℝ)) ≤
        1 / ((271828 / 100000 : ℝ) ^ 3 *
          (1 + (79 / 100 : ℝ) + (79 / 100 : ℝ) ^ 2 / 2 + (79 / 100 : ℝ) ^ 3 / 6 +
            (79 / 100 : ℝ) ^ 4 / 24 + (79 / 100 : ℝ) ^ 5 / 120)) := by
      have h := hew1
      rw [show -(((3 : ℕ) : ℝ) + 79 / 100) = -(379 / 100 : ℝ) by norm_num] at h
      exact h
    have hb_a3 : Real.exp (-((37 / 20 : ℝ) + 3)) ≤
        1 / ((271828 / 100000 : ℝ) ^ 4 *
          (1 + (17 / 20 : ℝ) + (17 / 20 : ℝ) ^ 2 / 2 + (17 / 20 : ℝ) ^ 3 / 6 +
            (17 / 20 : ℝ) ^ 4 / 24 + (17 / 20 : ℝ) ^ 5 / 120)) := by
      have h := hea3
      rw [show -(((4 : ℕ) : ℝ) + 17 / 20) = -((37 / 20 : ℝ) + 3) by norm_num] at h
      exact h
    have hb_q : Real.exp (-3 / 2 : ℝ) ≤
        1 / ((271828 / 100000 : ℝ) ^ 1 *
          (1 + (1 / 2 : ℝ) + (1 / 2 : ℝ) ^ 2 / 2 + (1 / 2 : ℝ) ^ 3 / 6 +
            (1 / 2 : ℝ) ^ 4 / 24 + (1 / 2 : ℝ) ^ 5 / 120)) := by
      have h := heq
      rw [show -(((1 : ℕ) : ℝ) + 1 / 2) = (-3 / 2 : ℝ) by norm_num] at h
      exact h
    have cr_e10 : Real.exp (-10 : ℝ) ≤ 1 / 20000 := hb_e10.trans (by norm_num)
    have cr_103 : Real.exp (-((10 : ℝ) / 3)) ≤ 3568 / 100000 := hb_103.trans (by norm_num)
    have cr_w1 : Real.exp (-(379 / 100 : ℝ)) ≤ 2260 / 100000 := hb_w1.trans (by norm_num)
    have cr_a3 : Real.exp (-((37 / 20 : ℝ) + 3)) ≤ 784 / 100000 := hb_a3.trans (by norm_num)
    have cr_q : Real.exp (-3 / 2 : ℝ) ≤ 2232 / 10000 := hb_q.trans (by norm_num)
    have hpref : 2 / (1 - Real.exp (-10 : ℝ)) ≤ 2 / (1 - 1 / 20000) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    have htail : 2 * Real.exp (-((37 / 20 : ℝ) + 3)) / (1 - Real.exp (-3 / 2 : ℝ)) ≤
        2 * (784 / 100000 : ℝ) / (1 - 2232 / 10000) := by
      have hn : 2 * Real.exp (-((37 / 20 : ℝ) + 3)) ≤ 2 * (784 / 100000 : ℝ) := by linarith
      have hq1 : Real.exp (-3 / 2 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      exact (div_le_div_of_nonneg_right hn (by linarith)).trans
        (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith))
    have hs_le : Real.exp (-((10 : ℝ) / 3)) + 2 * Real.exp (-(379 / 100 : ℝ)) +
        2 * Real.exp (-((37 / 20 : ℝ) + 3)) / (1 - Real.exp (-3 / 2 : ℝ)) ≤
        (3568 / 100000 : ℝ) + 2 * (2260 / 100000 : ℝ) +
          2 * (784 / 100000 : ℝ) / (1 - 2232 / 10000) := by linarith
    have hs_nn : 0 ≤ Real.exp (-((10 : ℝ) / 3)) + 2 * Real.exp (-(379 / 100 : ℝ)) +
        2 * Real.exp (-((37 / 20 : ℝ) + 3)) / (1 - Real.exp (-3 / 2 : ℝ)) := by
      have : Real.exp (-3 / 2 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      have : 0 < 1 - Real.exp (-3 / 2 : ℝ) := by linarith
      positivity
    have h10_lt : 6 * boxMomentumRenyi2Cube 10 K < 1 / 80 := by
      calc 6 * boxMomentumRenyi2Cube 10 K
          ≤ 6 * ((2 / (1 - 1 / 20000 : ℝ)) *
              ((3568 / 100000 : ℝ) + 2 * (2260 / 100000 : ℝ) +
                2 * (784 / 100000 : ℝ) / (1 - 2232 / 10000)) ^ 3) :=
            mul_le_mul_of_nonneg_left
              (hmain10.trans (mul_le_mul hpref (pow_le_pow_left₀ hs_nn hs_le 3)
                (pow_nonneg hs_nn 3) (by norm_num)))
              (by norm_num)
        _ < 1 / 80 := by norm_num
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle10 (by norm_num)) h10_lt

end IOBS1

/-! ## Section 2 (`IOBS2`): Intensive `sitePolymerNorm` Graded Tower (`0` `2 ^ j * M₀` Blowup) -/

section IOBS2

local instance instNeZeroTwoMul_iobs2 (L : ℕ) [NeZero L] : NeZero (2 * L) :=
  ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

local instance instNeZeroTwoPowMul_iobs2 (j M₀ : ℕ) [NeZero M₀] : NeZero (2 ^ j * M₀) :=
  ⟨Nat.mul_ne_zero (Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos j)) (NeZero.ne M₀)⟩

local instance instNeZeroBoxHalf_iobs2 (L : ℕ) [NeZero L] :
    ∀ μ : Fin 4, NeZero (boxHalf4D L μ) := fun μ ↦ by
  fin_cases μ
  · exact inferInstance
  · exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩
  · exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩
  · exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

local instance instNeZeroBoxFull_iobs2 (L : ℕ) [NeZero L] :
    ∀ μ : Fin 4, NeZero (boxFull4D L μ) := fun μ ↦ by
  fin_cases μ <;> exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

/-- **`IOBS2a` (`BanachPolymerExitTheory`):**
    DAG-pure (`0` `ColdAt` / `swapDefect4D` / `theoryDefect` / `cubicDefect` tokens) dressed exit
    theory at range `r₀ = 6` (`minSpan = 7`), refining `GeneralRangeCoupledExitTheory G d F 6 B_Φ L`
    by splitting `base.R_wrap` into:
    - a non-wrapping polymer channel `(W_poly_h, K_poly_h, W_poly_f, K_poly_f)` measured in the
      **volume-independent** intensive norm `sitePolymerNorm kappaBanachUV _ K_poly ≤ B_poly`, and
    - a genuine torus-wrapping channel `(R_true_h, R_true_f)` decaying with torus side `L`. -/
structure BanachPolymerExitTheory
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (d : ℕ) (F : FaithfulGaugeCarrier G d) (B_Φ B_poly : ℝ) (L : ℕ) [NeZero L] where
  base : GeneralRangeCoupledExitTheory G d F 6 B_Φ L
  W_poly_h : Finset (Site4D (boxHalf4D L)) → (Link4D (boxHalf4D L) → G) → ℝ
  K_poly_h : Finset (Site4D (boxHalf4D L)) → ℝ
  W_poly_f : Finset (Site4D (boxFull4D L)) → (Link4D (boxFull4D L) → G) → ℝ
  K_poly_f : Finset (Site4D (boxFull4D L)) → ℝ
  R_true_h : (Link4D (boxHalf4D L) → G) → ℝ
  R_true_f : (Link4D (boxFull4D L) → G) → ℝ
  hWp_h_cont : ∀ Γ : Finset (Site4D (boxHalf4D L)), Continuous (W_poly_h Γ)
  hWp_f_cont : ∀ Γ : Finset (Site4D (boxFull4D L)), Continuous (W_poly_f Γ)
  hRt_h_cont : Continuous R_true_h
  hRt_f_cont : Continuous R_true_f
  hR_split_h : base.R_wrap_h = fun U ↦ (∑ Γ, W_poly_h Γ U) + R_true_h U
  hR_split_f : base.R_wrap_f = fun V ↦ (∑ Γ, W_poly_f Γ V) + R_true_f V

/-- **`IOBS2b` (`InBanachPolymerGradedTube`):**
    DAG-pure (`0` `ColdAt` / `swapDefect4D` / `theoryDefect` / `cubicDefect` tokens) intensive-norm
    graded tube bounding `sitePolymerNorm kappaBanachUV _ K_poly ≤ B_poly` **without** any torus
    volume factor `|Site4D _|`, `|R_true_h| ≤ η_wrap`, `|R_true_f| ≤ 2 * η_wrap`, and `E_lf` in
    `linkHaar4D` `L¹` by `η_l1`. -/
structure InBanachPolymerGradedTube
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (B_Φ B_poly β_lo β_hi C_rect η_wrap η_l1 : ℝ) {L : ℕ} [NeZero L]
    (T : BanachPolymerExitTheory G d F B_Φ B_poly L) : Prop where
  hBΦ_nn : 0 ≤ B_Φ
  hBp_nn : 0 ≤ B_poly
  hηw_nn : 0 ≤ η_wrap
  hηl1_nn : 0 ≤ η_l1
  hβ_lo : β_lo ≤ T.base.β_eff
  hβ_hi : T.base.β_eff ≤ β_hi
  hrect_bd : |T.base.c_rect| ≤ C_rect
  hΦ_bd : ∀ p : PatchLinkIdx 6 → G, |T.base.Φ_loc p| ≤ B_Φ
  hWK_h : ∀ (Γ : Finset (Site4D (boxHalf4D L))) (U : Link4D (boxHalf4D L) → G),
    |T.W_poly_h Γ U| ≤ |T.K_poly_h Γ|
  hWK_f : ∀ (Γ : Finset (Site4D (boxFull4D L))) (V : Link4D (boxFull4D L) → G),
    |T.W_poly_f Γ V| ≤ |T.K_poly_f Γ|
  hKp_h_norm : sitePolymerNorm kappaBanachUV (boxHalf4D L) T.K_poly_h ≤ B_poly
  hKp_f_norm : sitePolymerNorm kappaBanachUV (boxFull4D L) T.K_poly_f ≤ B_poly
  hRt_h_bd : ∀ U : Link4D (boxHalf4D L) → G, |T.R_true_h U| ≤ η_wrap
  hRt_f_bd : ∀ V : Link4D (boxFull4D L) → G, |T.R_true_f V| ≤ 2 * η_wrap
  hElf_h_l1 : ∫ U, |T.base.E_lf_h U| ∂(linkHaar4D G (boxHalf4D L)) ≤
    η_l1 *
      (T.base.z_half * dressedPartition4D G F.wilsonPlaq T.base.β_eff T.base.c_rect (boxHalf4D L)
        (fun U' ↦ localPatchAction4D T.base.Φ_loc U' + T.base.R_wrap_h U'))
  hElf_f_l1 : ∫ V, |T.base.E_lf_f V| ∂(linkHaar4D G (boxFull4D L)) ≤
    (2 * η_l1) * (T.base.z_half ^ 2 *
      dressedPartition4D G F.wilsonPlaq T.base.β_eff T.base.c_rect (boxFull4D L)
        (fun V' ↦ localPatchAction4D T.base.Φ_loc V' + T.base.R_wrap_f V'))

/-- **`IOBS2c` (`BanachPolymerGradedTower`):**
    Dyadic-uniform intensive-norm graded tower across all `2 ^ j * M₀` (`j : ℕ`) at `r₀ = 6`. -/
structure BanachPolymerGradedTower
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (d : ℕ) (F : FaithfulGaugeCarrier G d)
    (B_Φ B_poly β_lo β_hi C_rect η_wrap η_l1 : ℝ) (M₀ : ℕ) [NeZero M₀] where
  β_bare : ℝ
  β_eff : ℝ
  c_rect : ℝ
  Φ_loc : (PatchLinkIdx 6 → G) → ℝ
  sharpnesses : List ℝ
  level : ∀ j : ℕ, BanachPolymerExitTheory G d F B_Φ B_poly (2 ^ j * M₀)
  hbare_eq : ∀ j : ℕ, (level j).base.β_bare = β_bare
  hsharp_eq : ∀ j : ℕ, (level j).base.sharpnesses = sharpnesses
  heff_eq : ∀ j : ℕ, (level j).base.β_eff = β_eff
  hrect_eq : ∀ j : ℕ, (level j).base.c_rect = c_rect
  hΦ_eq : ∀ j : ℕ, (level j).base.Φ_loc = Φ_loc
  htube : ∀ j : ℕ,
    InBanachPolymerGradedTube G F B_Φ B_poly β_lo β_hi C_rect η_wrap η_l1 (level j)

private lemma sum_abs_le_card_mul_sitePolymerNorm_iobs
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (K : Finset (Site4D N) → ℝ) :
    (∑ Γ : Finset (Site4D N), |K Γ|) ≤
      (Fintype.card (Site4D N) : ℝ) * sitePolymerNorm kappaBanachUV N K := by
  have hk_nn : 0 ≤ kappaBanachUV := kappaBanachUV_gt_13_20.2.le
  have hcard_pos : (0 : ℝ) < (Fintype.card (Site4D N) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hsum_le_ban : (∑ Γ : Finset (Site4D N), |K Γ|) ≤
      polymerBanachNorm kappaBanachUV (torusSpan4D N) K := by
    unfold polymerBanachNorm
    refine Finset.sum_le_sum fun Γ _ ↦ ?_
    have h1 : (1 : ℝ) ≤ Real.exp (kappaBanachUV * (torusSpan4D N Γ : ℝ)) :=
      Real.one_le_exp (by positivity)
    calc |K Γ| = |K Γ| * 1 := (mul_one _).symm
      _ ≤ |K Γ| * Real.exp (kappaBanachUV * (torusSpan4D N Γ : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
  unfold sitePolymerNorm
  rwa [← mul_assoc, mul_one_div_cancel hcard_pos.ne', one_mul]

private lemma card_boxHalf_and_Full_eq_iobs (L : ℕ) [NeZero L] :
    (Fintype.card (Site4D (boxHalf4D L)) : ℝ) = 8 * (L : ℝ) ^ 4 ∧
    (Fintype.card (Site4D (boxFull4D L)) : ℝ) = 16 * (L : ℝ) ^ 4 := by
  have hh : (Fintype.card (Site4D (boxHalf4D L)) : ℝ) = 8 * (L : ℝ) ^ 4 := by
    rw [Fintype.card_pi, Fin.prod_univ_four, ZMod.card (boxHalf4D L 0),
      ZMod.card (boxHalf4D L 1), ZMod.card (boxHalf4D L 2), ZMod.card (boxHalf4D L 3)]
    dsimp [boxHalf4D]
    push_cast; ring
  have hf : (Fintype.card (Site4D (boxFull4D L)) : ℝ) = 16 * (L : ℝ) ^ 4 := by
    rw [(boxFull4D_site_card_eq_two_mul_boxHalf4D L).1, Nat.cast_mul, Nat.cast_ofNat, hh]
    ring
  exact ⟨hh, hf⟩

/-- **`IOBS2d` (`banachPolymerTower_bareWilson_base`):**
    Unconditional `k = 0` (`B_poly = 0` or any `0 ≤ B_poly`, `η_wrap = 0`, `η_l1 = 0`) bare-Wilson
    inhabitation of `BanachPolymerGradedTower` across all `j : ℕ` (`Φ_loc = 0`, `W_poly = 0`,
    `K_poly = 0`, `R_true = 0`). -/
theorem banachPolymerTower_bareWilson_base
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (M₀ : ℕ) [NeZero M₀]
    {B_Φ B_poly β_lo β_hi C_rect β_bare : ℝ}
    (hBΦ : 0 ≤ B_Φ) (hBp : 0 ≤ B_poly) (hCr : 0 ≤ C_rect)
    (hβ_nn : 0 ≤ β_bare) (hβ_lo : β_lo ≤ β_bare) (hβ_hi : β_bare ≤ β_hi) :
    ∃ W₀ : BanachPolymerGradedTower G d F B_Φ B_poly β_lo β_hi C_rect 0 0 M₀,
      W₀.β_bare = β_bare ∧
      W₀.sharpnesses = [] ∧
      W₀.β_eff = β_bare ∧
      W₀.c_rect = 0 ∧
      W₀.Φ_loc = (fun _ ↦ 0) := by
  have hp0 : ∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (U : Link4D N → G),
      localPatchAction4D (r₀ := 6) (fun _ : PatchLinkIdx 6 → G ↦ (0 : ℝ)) U = 0 := by
    intro N _ U
    unfold localPatchAction4D
    simp
  have hd0 : ∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (U : Link4D N → G),
      dressedBoltzmann4D F.wilsonPlaq β_bare 0
        (fun U' ↦ localPatchAction4D (r₀ := 6) (fun _ ↦ (0 : ℝ)) U' + 0) U =
      wilsonBoltzmann4D F.wilsonPlaq β_bare U := by
    intro N _ U
    unfold dressedBoltzmann4D symanzikPolymerTilt
    dsimp only
    rw [hp0 U, zero_mul, add_zero, add_zero, Real.exp_zero, mul_one]
  let mkLevel := fun j : ℕ ↦
    let L := 2 ^ j * M₀
    let base_j : GeneralRangeCoupledExitTheory G d F 6 B_Φ L :=
      { sideTheory := GradedBridgeReduction4D.wilsonTheory G F.continuous_wilsonPlaq β_bare
        β_eff := β_bare
        c_rect := 0
        Φ_loc := fun _ ↦ 0
        hΦ_cont := continuous_const
        hΦ_gi := fun _ _ ↦ rfl
        β_bare := β_bare
        hβ_bare := hβ_nn
        sharpnesses := []
        hsharp_pos := fun _ ha ↦ False.elim (List.not_mem_nil ha)
        hpush := rfl
        z_half := 1
        hz_half_pos := one_pos
        R_wrap_h := fun _ ↦ 0
        R_wrap_f := fun _ ↦ 0
        E_lf_h := fun _ ↦ 0
        E_lf_f := fun _ ↦ 0
        hR_h_cont := continuous_const
        hR_f_cont := continuous_const
        hE_h_cont := continuous_const
        hE_f_cont := continuous_const
        hdensity_half := fun U ↦ by
          change wilsonBoltzmann4D F.wilsonPlaq β_bare U = _
          rw [hd0 U, one_mul, add_zero]
        hdensity_full := fun V ↦ by
          change wilsonBoltzmann4D F.wilsonPlaq β_bare V = _
          rw [hd0 V, one_pow, one_mul, add_zero] }
    ({ base := base_j
       W_poly_h := fun _ _ ↦ 0
       K_poly_h := fun _ ↦ 0
       W_poly_f := fun _ _ ↦ 0
       K_poly_f := fun _ ↦ 0
       R_true_h := fun _ ↦ 0
       R_true_f := fun _ ↦ 0
       hWp_h_cont := fun _ ↦ continuous_const
       hWp_f_cont := fun _ ↦ continuous_const
       hRt_h_cont := continuous_const
       hRt_f_cont := continuous_const
       hR_split_h := by funext _; simp [base_j]
       hR_split_f := by funext _; simp [base_j] } :
      BanachPolymerExitTheory G d F B_Φ B_poly (2 ^ j * M₀))
  have htube_j : ∀ j : ℕ,
      InBanachPolymerGradedTube G F B_Φ B_poly β_lo β_hi C_rect 0 0 (mkLevel j) := fun j ↦
    { hBΦ_nn := hBΦ
      hBp_nn := hBp
      hηw_nn := le_rfl
      hηl1_nn := le_rfl
      hβ_lo := hβ_lo
      hβ_hi := hβ_hi
      hrect_bd := by simpa [mkLevel] using hCr
      hΦ_bd := fun _ ↦ by simpa [mkLevel] using hBΦ
      hWK_h := fun _ _ ↦ le_rfl
      hWK_f := fun _ _ ↦ le_rfl
      hKp_h_norm := by
        unfold sitePolymerNorm polymerBanachNorm
        simpa [mkLevel] using hBp
      hKp_f_norm := by
        unfold sitePolymerNorm polymerBanachNorm
        simpa [mkLevel] using hBp
      hRt_h_bd := fun _ ↦ by simp [mkLevel]
      hRt_f_bd := fun _ ↦ by simp [mkLevel]
      hElf_h_l1 := by
        change (∫ _, |(0 : ℝ)| ∂_) ≤ _
        simp
      hElf_f_l1 := by
        change (∫ _, |(0 : ℝ)| ∂_) ≤ _
        simp }
  exact ⟨{ β_bare := β_bare
           β_eff := β_bare
           c_rect := 0
           Φ_loc := fun _ ↦ 0
           sharpnesses := []
           level := mkLevel
           hbare_eq := fun _ ↦ rfl
           hsharp_eq := fun _ ↦ rfl
           heff_eq := fun _ ↦ rfl
           hrect_eq := fun _ ↦ rfl
           hΦ_eq := fun _ ↦ rfl
           htube := htube_j }, rfl, rfl, rfl, rfl, rfl⟩

private lemma blockTheory_blockAlong_eq_append_iobs
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (a₀ : ℝ) :
    ∀ (as : List ℝ) (W : GradedBridgeReduction4D.SideTheory G),
      GradedBridgeReduction4D.blockTheory G hs a₀
        (GradedBridgeReduction4D.blockAlong G hs as W) =
      GradedBridgeReduction4D.blockAlong G hs (as ++ [a₀]) W
  | [], _ => rfl
  | a :: rest, W =>
      blockTheory_blockAlong_eq_append_iobs hs a₀ rest
        (GradedBridgeReduction4D.blockTheory G hs a W)

set_option maxHeartbeats 1600000 in
-- one long weld: the default budget of heartbeats ends inside its proof
/-- **`IOBS2e` (`banachPolymerTower_reblock_contraction_step`):**
    Volume-independent downward step on `BanachPolymerGradedTower` (`2 ^ (j + 1) * M₀ →
    2 ^ j * M₀` across all `j : ℕ`):
    - reblocking `K_tot_h j` and `K_tot_f j` (`sitePolymerNorm ≤ B_poly + δ_kp`) at `minSpan = 7`
      (`r₀ = 6`) via `SPLR3c'` (`sitePolymerNorm_reblock_le_half`) contracts `sitePolymerNorm` to
      `≤ (1 / 2) * (B_poly + δ_kp) ≤ B_poly` whenever `δ_kp ≤ B_poly` (**zero `2 ^ j * M₀` volume
      factor!**);
    - short (`1..6`-span) polymers route into `Φ'_loc := Φ_reblock + patchFromFineCubeRule 6 w_cube`
      with `|Φ'_loc p| ≤ B_Φ`;
    - genuine wrapping remainders obey `η'_w := 8 * M₀ ^ 4 * B_banach * exp(-(κ / 2) * M₀)`. -/
theorem banachPolymerTower_reblock_contraction_step
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (M₀ : ℕ) [NeZero M₀]
    {δ a₀ B_Φ B_poly β_lo β_target β_hi C_rect η_wrap η_l1 κ B_banach : ℝ}
    {ρ_r C_r1 ρ_p C_p1 C_p2 δ_kp : ℝ}
    (ha₀ : 0 < a₀) (hκ : 0 < κ) (hB_ban : 0 ≤ B_banach)
    (h4_le : 4 ≤ (κ / 2) * (M₀ : ℝ))
    (hβt_pos : 0 < β_target) (hCr_nn : 0 ≤ C_rect) (hBΦ_nn : 0 ≤ B_Φ) (hBp_nn : 0 ≤ B_poly)
    (hρr_nn : 0 ≤ ρ_r) (hρr_lt1 : ρ_r < 1) (hCr1_nn : 0 ≤ C_r1)
    (hρp_nn : 0 ≤ ρ_p) (hρp_lt1 : ρ_p < 1) (hCp1_nn : 0 ≤ C_p1) (hCp2_nn : 0 ≤ C_p2)
    (W : BanachPolymerGradedTower G d F B_Φ B_poly β_lo β_hi C_rect η_wrap η_l1 M₀)
    (hhot : β_target < W.β_eff)
    {z_cell β'_eff c'_rect δ_l1 : ℝ}
    (hz_cell : 0 < z_cell) (hδ_l1_nn : 0 ≤ δ_l1) (hδ_kp_le : δ_kp ≤ B_poly)
    (hβ'_lo : β_lo ≤ β'_eff) (hβ'_hi : β'_eff ≤ β_hi)
    (hrect_step : |c'_rect - ρ_r * W.c_rect| ≤ C_r1 / W.β_eff)
    (hrect_cap : C_r1 / β_target ≤ (1 - ρ_r) * C_rect)
    (Φ_reblock : (PatchLinkIdx 6 → G) → ℝ)
    (hreb_cont : Continuous Φ_reblock) (hreb_gi : IsPatchGaugeInvariant Φ_reblock)
    (hreb_bd : ∀ p : PatchLinkIdx 6 → G, |Φ_reblock p| ≤ ρ_p * B_Φ)
    (w_cube : Finset (FineCubeSite4D 6) → (PatchLinkIdx 6 → G) → ℝ)
    (k_cube : Finset (FineCubeSite4D 6) → ℝ)
    (hw_cont : ∀ γ₀ : Finset (FineCubeSite4D 6), Continuous (w_cube γ₀))
    (hw_gi : ∀ γ₀ : Finset (FineCubeSite4D 6), IsPatchGaugeInvariant (w_cube γ₀))
    (hw_bd : ∀ (γ₀ : Finset (FineCubeSite4D 6)) (p : PatchLinkIdx 6 → G),
      |w_cube γ₀ p| ≤ |k_cube γ₀|)
    (hk_new : (∑ γ₀ : Finset (FineCubeSite4D 6), |k_cube γ₀|) ≤
      C_p1 / W.β_eff + C_p2 / W.β_eff ^ 2)
    (hpatch_cap : C_p1 / β_target + C_p2 / β_target ^ 2 ≤ (1 - ρ_p) * B_Φ)
    (hNf_h : ∀ (j : ℕ) (μ : Fin 4),
      boxHalf4D (2 ^ (j + 1) * M₀) μ = 2 * boxHalf4D (2 ^ j * M₀) μ)
    (hNf_f : ∀ (j : ℕ) (μ : Fin 4),
      boxFull4D (2 ^ (j + 1) * M₀) μ = 2 * boxFull4D (2 ^ j * M₀) μ)
    (W_tot_h : ∀ j : ℕ, Finset (Site4D (boxHalf4D (2 ^ (j + 1) * M₀))) →
      (Link4D (boxHalf4D (2 ^ j * M₀)) → G) → ℝ)
    (K_tot_h : ∀ j : ℕ, Finset (Site4D (boxHalf4D (2 ^ (j + 1) * M₀))) → ℝ)
    (W_tot_f : ∀ j : ℕ, Finset (Site4D (boxFull4D (2 ^ (j + 1) * M₀))) →
      (Link4D (boxFull4D (2 ^ j * M₀)) → G) → ℝ)
    (K_tot_f : ∀ j : ℕ, Finset (Site4D (boxFull4D (2 ^ (j + 1) * M₀))) → ℝ)
    (hWt_h_cont : ∀ (j : ℕ) γ, Continuous (W_tot_h j γ))
    (hWt_f_cont : ∀ (j : ℕ) γ, Continuous (W_tot_f j γ))
    (hWKt_h : ∀ (j : ℕ) γ U, |W_tot_h j γ U| ≤ |K_tot_h j γ|)
    (hWKt_f : ∀ (j : ℕ) γ V, |W_tot_f j γ V| ≤ |K_tot_f j γ|)
    (hKt_h_norm : ∀ j : ℕ,
      sitePolymerNorm kappaBanachUV (boxHalf4D (2 ^ (j + 1) * M₀)) (K_tot_h j) ≤ B_poly + δ_kp)
    (hKt_f_norm : ∀ j : ℕ,
      sitePolymerNorm kappaBanachUV (boxFull4D (2 ^ (j + 1) * M₀)) (K_tot_f j) ≤ B_poly + δ_kp)
    (R'_true_h : ∀ j : ℕ, (Link4D (boxHalf4D (2 ^ j * M₀)) → G) → ℝ)
    (R'_true_f : ∀ j : ℕ, (Link4D (boxFull4D (2 ^ j * M₀)) → G) → ℝ)
    (hRt'_h_cont : ∀ j : ℕ, Continuous (R'_true_h j))
    (hRt'_f_cont : ∀ j : ℕ, Continuous (R'_true_f j))
    (hRt'_h_ct : ∀ (j : ℕ) (U : Link4D (boxHalf4D (2 ^ j * M₀)) → G),
      |R'_true_h j U| ≤
        (Fintype.card (Site4D (boxHalf4D (2 ^ j * M₀))) : ℝ) * B_banach *
          Real.exp (-(κ / 2) * ((2 ^ j * M₀ : ℕ) : ℝ)))
    (hRt'_f_ct : ∀ (j : ℕ) (V : Link4D (boxFull4D (2 ^ j * M₀)) → G),
      |R'_true_f j V| ≤
        (Fintype.card (Site4D (boxFull4D (2 ^ j * M₀))) : ℝ) * B_banach *
          Real.exp (-(κ / 2) * ((2 ^ j * M₀ : ℕ) : ℝ)))
    (hsmall_h : ∀ (j : ℕ) (U : Link4D (boxHalf4D (2 ^ j * M₀)) → G),
      cellCustomPolymerWeight G F.wilsonPlaq δ a₀ (hNf_h j)
        (dressedBoltzmann4D F.wilsonPlaq (W.level (j + 1)).base.β_eff (W.level (j + 1)).base.c_rect
          (fun Uf' ↦ localPatchAction4D (W.level (j + 1)).base.Φ_loc Uf' +
            (W.level (j + 1)).base.R_wrap_h Uf'))
        ∅ U =
      z_cell ^ (Fintype.card (Site4D (boxHalf4D (2 ^ j * M₀)))) *
        dressedBoltzmann4D F.wilsonPlaq β'_eff c'_rect
          (fun U' ↦
            localPatchAction4D (fun p ↦ Φ_reblock p + patchFromFineCubeRule 6 w_cube p) U' +
            ((∑ Γ_c, reblockPolymerActivity (hNf_h j) 7 (fun γ ↦ W_tot_h j γ U') Γ_c) +
              R'_true_h j U')) U)
    (hsmall_f : ∀ (j : ℕ) (V : Link4D (boxFull4D (2 ^ j * M₀)) → G),
      cellCustomPolymerWeight G F.wilsonPlaq δ a₀ (hNf_f j)
        (dressedBoltzmann4D F.wilsonPlaq (W.level (j + 1)).base.β_eff (W.level (j + 1)).base.c_rect
          (fun Vf' ↦ localPatchAction4D (W.level (j + 1)).base.Φ_loc Vf' +
            (W.level (j + 1)).base.R_wrap_f Vf'))
        ∅ V =
      z_cell ^ (Fintype.card (Site4D (boxFull4D (2 ^ j * M₀)))) *
        dressedBoltzmann4D F.wilsonPlaq β'_eff c'_rect
          (fun V' ↦
            localPatchAction4D (fun p ↦ Φ_reblock p + patchFromFineCubeRule 6 w_cube p) V' +
            ((∑ Γ_c, reblockPolymerActivity (hNf_f j) 7 (fun γ ↦ W_tot_f j γ V') Γ_c) +
              R'_true_f j V')) V)
    (hmayer_h_l1 : ∀ j : ℕ,
      ∫ U, |∑ Λ ∈ (Finset.univ : Finset (Finset (Site4D (boxHalf4D (2 ^ j * M₀))))).erase ∅,
          cellCustomPolymerWeight G F.wilsonPlaq δ a₀ (hNf_h j)
            (dressedBoltzmann4D F.wilsonPlaq (W.level (j + 1)).base.β_eff
              (W.level (j + 1)).base.c_rect
              (fun Uf' ↦ localPatchAction4D (W.level (j + 1)).base.Φ_loc Uf' +
                (W.level (j + 1)).base.R_wrap_h Uf'))
            Λ U| ∂(linkHaar4D G (boxHalf4D (2 ^ j * M₀))) ≤
      δ_l1 *
        (z_cell ^ (Fintype.card (Site4D (boxHalf4D (2 ^ j * M₀)))) *
          dressedPartition4D G F.wilsonPlaq β'_eff c'_rect (boxHalf4D (2 ^ j * M₀))
            (fun U' ↦
              localPatchAction4D (fun p ↦ Φ_reblock p + patchFromFineCubeRule 6 w_cube p) U' +
              ((∑ Γ_c, reblockPolymerActivity (hNf_h j) 7 (fun γ ↦ W_tot_h j γ U') Γ_c) +
                R'_true_h j U'))))
    (hmayer_f_l1 : ∀ j : ℕ,
      ∫ V, |∑ Λ ∈ (Finset.univ : Finset (Finset (Site4D (boxFull4D (2 ^ j * M₀))))).erase ∅,
          cellCustomPolymerWeight G F.wilsonPlaq δ a₀ (hNf_f j)
            (dressedBoltzmann4D F.wilsonPlaq (W.level (j + 1)).base.β_eff
              (W.level (j + 1)).base.c_rect
              (fun Vf' ↦ localPatchAction4D (W.level (j + 1)).base.Φ_loc Vf' +
                (W.level (j + 1)).base.R_wrap_f Vf'))
            Λ V| ∂(linkHaar4D G (boxFull4D (2 ^ j * M₀))) ≤
      (2 * δ_l1) *
        (z_cell ^ (Fintype.card (Site4D (boxFull4D (2 ^ j * M₀)))) *
          dressedPartition4D G F.wilsonPlaq β'_eff c'_rect (boxFull4D (2 ^ j * M₀))
            (fun V' ↦
              localPatchAction4D (fun p ↦ Φ_reblock p + patchFromFineCubeRule 6 w_cube p) V' +
              ((∑ Γ_c, reblockPolymerActivity (hNf_f j) 7 (fun γ ↦ W_tot_f j γ V') Γ_c) +
                R'_true_f j V')))) :
    let Φ'_loc : (PatchLinkIdx 6 → G) → ℝ :=
      fun p ↦ Φ_reblock p + patchFromFineCubeRule 6 w_cube p
    let η'_w : ℝ := 8 * (M₀ : ℝ) ^ 4 * B_banach * Real.exp (-(κ / 2) * (M₀ : ℝ))
    |c'_rect| ≤ C_rect ∧
    Continuous Φ'_loc ∧
    IsPatchGaugeInvariant Φ'_loc ∧
    (∀ p : PatchLinkIdx 6 → G, |Φ'_loc p| ≤ B_Φ) ∧
    ∃ W' : BanachPolymerGradedTower G d F B_Φ B_poly β_lo β_hi C_rect
        η'_w (η_l1 + δ_l1 + 2 * η_l1 * δ_l1) M₀,
      W'.β_bare = W.β_bare ∧
      W'.sharpnesses = W.sharpnesses ++ [a₀] ∧
      W'.β_eff = β'_eff ∧
      W'.c_rect = c'_rect ∧
      W'.Φ_loc = Φ'_loc := by
  intro Φ'_loc η'_w
  have hη'w_nn : 0 ≤ η'_w := by dsimp [η'_w]; positivity
  obtain ⟨hc_cont, hc_gi, hc_sup⟩ :=
    continuous_and_gaugeInv_patchFromFineCubeRule 6 hw_cont hw_gi hw_bd
  have hrect_in : |W.c_rect| ≤ C_rect := by
    rw [← W.hrect_eq 0]; exact (W.htube 0).hrect_bd
  obtain ⟨hc'_bd, hpatch_two⟩ :=
    symanzikRect_and_patch_twoChannel_contraction hβt_pos hhot hCr_nn hBΦ_nn
      hρr_nn hρr_lt1 hCr1_nn hρp_nn hρp_lt1 hCp1_nn hCp2_nn hrect_in hrect_step hrect_cap
  have hΦ'_cont : Continuous Φ'_loc := hreb_cont.add hc_cont
  have hΦ'_gi : IsPatchGaugeInvariant Φ'_loc := fun g P ↦ by
    dsimp [Φ'_loc]; rw [hreb_gi g P, hc_gi g P]
  have hΦ'_bd : ∀ p : PatchLinkIdx 6 → G, |Φ'_loc p| ≤ B_Φ :=
    hpatch_two Φ_reblock (patchFromFineCubeRule 6 w_cube) hreb_bd
      (fun p ↦ (hc_sup p).trans hk_new) hpatch_cap
  -- Monotonicity of true wrapping bound across all `j : ℕ` (`DWPR1`).
  have hwrap_h_j : ∀ (j : ℕ) (U : Link4D (boxHalf4D (2 ^ j * M₀)) → G),
      |R'_true_h j U| ≤ η'_w := fun j U ↦ by
    have hct := hRt'_h_ct j U
    rw [(card_boxHalf_and_Full_eq_iobs (2 ^ j * M₀)).1] at hct
    have henv := (dyadicWrapEnvelope_antitone_of_four_le (half_pos hκ).le h4_le).2 j
    have heq : 8 * (((2 ^ j * M₀ : ℕ) : ℝ) ^ 4) * B_banach *
        Real.exp (-(κ / 2) * ((2 ^ j * M₀ : ℕ) : ℝ)) =
        8 * B_banach * dyadicWrapEnvelope (κ / 2) M₀ j := by
      dsimp [dyadicWrapEnvelope]; ring
    rw [heq] at hct
    exact hct.trans ((mul_le_mul_of_nonneg_left henv (by positivity)).trans_eq
      (by dsimp [η'_w]; ring))
  have hwrap_f_j : ∀ (j : ℕ) (V : Link4D (boxFull4D (2 ^ j * M₀)) → G),
      |R'_true_f j V| ≤ 2 * η'_w := fun j V ↦ by
    have hct := hRt'_f_ct j V
    rw [(card_boxHalf_and_Full_eq_iobs (2 ^ j * M₀)).2] at hct
    have henv := (dyadicWrapEnvelope_antitone_of_four_le (half_pos hκ).le h4_le).2 j
    have heq : 16 * (((2 ^ j * M₀ : ℕ) : ℝ) ^ 4) * B_banach *
        Real.exp (-(κ / 2) * ((2 ^ j * M₀ : ℕ) : ℝ)) =
        16 * B_banach * dyadicWrapEnvelope (κ / 2) M₀ j := by
      dsimp [dyadicWrapEnvelope]; ring
    rw [heq] at hct
    exact hct.trans ((mul_le_mul_of_nonneg_left henv (by positivity)).trans_eq
      (by dsimp [η'_w]; ring))
  -- Construct coarse level `j` for every `j : ℕ` via `SPLR3c'` (`sitePolymerNorm_reblock_le_half`).
  have hex_j : ∀ j : ℕ,
      ∃ T'_j : BanachPolymerExitTheory G d F B_Φ B_poly (2 ^ j * M₀),
        T'_j.base.β_bare = W.β_bare ∧
        T'_j.base.sharpnesses = W.sharpnesses ++ [a₀] ∧
        T'_j.base.β_eff = β'_eff ∧
        T'_j.base.c_rect = c'_rect ∧
        T'_j.base.Φ_loc = Φ'_loc ∧
        InBanachPolymerGradedTube G F B_Φ B_poly β_lo β_hi C_rect
          η'_w (η_l1 + δ_l1 + 2 * η_l1 * δ_l1) T'_j := fun j ↦ by
    let L := 2 ^ j * M₀
    let Tf := W.level (j + 1)
    have hTf_tb := W.htube (j + 1)
    have hpow_succ : 2 * L = 2 ^ (j + 1) * M₀ := by dsimp [L]; ring
    -- Lift fine `InBanachPolymerGradedTube` to `GradedBudgetExitTube` with slack `η_f_tot`.
    let η_f_tot : ℝ := (Fintype.card (Site4D (boxHalf4D (2 ^ (j + 1) * M₀))) : ℝ) * B_poly + η_wrap
    have hηf_nn : 0 ≤ η_f_tot := by
      dsimp [η_f_tot]; have := hTf_tb.hηw_nn; positivity
    have hTf_gr : GradedBudgetExitTube G F 6 B_Φ β_lo β_hi C_rect η_f_tot η_l1 Tf.base :=
      { hr₀ := by norm_num
        hBΦ_nn := hBΦ_nn
        hηw_nn := hηf_nn
        hηl1_nn := hTf_tb.hηl1_nn
        hβ_lo := hTf_tb.hβ_lo
        hβ_hi := hTf_tb.hβ_hi
        hrect_bd := hTf_tb.hrect_bd
        hΦ_bd := hTf_tb.hΦ_bd
        hRw_h_bd := fun U ↦ by
          rw [Tf.hR_split_h]
          have h1 : |∑ Γ, Tf.W_poly_h Γ U| ≤
              (Fintype.card (Site4D (boxHalf4D (2 ^ (j + 1) * M₀))) : ℝ) * B_poly :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              ((Finset.sum_le_sum fun Γ _ ↦ hTf_tb.hWK_h Γ U).trans
                ((sum_abs_le_card_mul_sitePolymerNorm_iobs Tf.K_poly_h).trans
                  (mul_le_mul_of_nonneg_left hTf_tb.hKp_h_norm (Nat.cast_nonneg _))))
          linarith [abs_add_le (∑ Γ, Tf.W_poly_h Γ U) (Tf.R_true_h U), hTf_tb.hRt_h_bd U]
        hRw_f_bd := fun V ↦ by
          rw [Tf.hR_split_f]
          have h1 : |∑ Γ, Tf.W_poly_f Γ V| ≤
              (Fintype.card (Site4D (boxFull4D (2 ^ (j + 1) * M₀))) : ℝ) * B_poly :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              ((Finset.sum_le_sum fun Γ _ ↦ hTf_tb.hWK_f Γ V).trans
                ((sum_abs_le_card_mul_sitePolymerNorm_iobs Tf.K_poly_f).trans
                  (mul_le_mul_of_nonneg_left hTf_tb.hKp_f_norm (Nat.cast_nonneg _))))
          have hcard2 : (Fintype.card (Site4D (boxFull4D (2 ^ (j + 1) * M₀))) : ℝ) =
              2 * (Fintype.card (Site4D (boxHalf4D (2 ^ (j + 1) * M₀))) : ℝ) := by
            exact_mod_cast (boxFull4D_site_card_eq_two_mul_boxHalf4D (2 ^ (j + 1) * M₀)).1
          rw [hcard2] at h1
          dsimp [η_f_tot]
          linarith [abs_add_le (∑ Γ, Tf.W_poly_f Γ V) (Tf.R_true_f V), hTf_tb.hRt_f_bd V]
        hElf_h_l1 := hTf_tb.hElf_h_l1
        hElf_f_l1 := hTf_tb.hElf_f_l1 }
    -- Define reblocked coarse polymer channels (`minSpan = 7`) and verify `< 1 / 2` contraction.
    let W'_p_h : Finset (Site4D (boxHalf4D L)) → (Link4D (boxHalf4D L) → G) → ℝ :=
      fun Γ_c U ↦ reblockPolymerActivity (hNf_h j) 7 (fun γ ↦ W_tot_h j γ U) Γ_c
    let K'_p_h : Finset (Site4D (boxHalf4D L)) → ℝ :=
      reblockPolymerActivity (hNf_h j) 7 (fun γ ↦ |K_tot_h j γ|)
    let W'_p_f : Finset (Site4D (boxFull4D L)) → (Link4D (boxFull4D L) → G) → ℝ :=
      fun Γ_c V ↦ reblockPolymerActivity (hNf_f j) 7 (fun γ ↦ W_tot_f j γ V) Γ_c
    let K'_p_f : Finset (Site4D (boxFull4D L)) → ℝ :=
      reblockPolymerActivity (hNf_f j) 7 (fun γ ↦ |K_tot_f j γ|)
    have hW'p_h_cont : ∀ Γ_c, Continuous (W'_p_h Γ_c) := fun Γ_c ↦ by
      dsimp [W'_p_h]; unfold reblockPolymerActivity
      split_ifs
      · exact continuous_finsetSum _ fun γ _ ↦ hWt_h_cont j γ
      · exact continuous_const
    have hW'p_f_cont : ∀ Γ_c, Continuous (W'_p_f Γ_c) := fun Γ_c ↦ by
      dsimp [W'_p_f]; unfold reblockPolymerActivity
      split_ifs
      · exact continuous_finsetSum _ fun γ _ ↦ hWt_f_cont j γ
      · exact continuous_const
    have hWK'_h : ∀ Γ_c U, |W'_p_h Γ_c U| ≤ |K'_p_h Γ_c| := fun Γ_c U ↦ by
      dsimp [W'_p_h, K'_p_h]; unfold reblockPolymerActivity
      split_ifs
      · refine (Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_sum fun γ _ ↦ hWKt_h j γ U).trans (le_abs_self _))
      · simp
    have hWK'_f : ∀ Γ_c V, |W'_p_f Γ_c V| ≤ |K'_p_f Γ_c| := fun Γ_c V ↦ by
      dsimp [W'_p_f, K'_p_f]; unfold reblockPolymerActivity
      split_ifs
      · refine (Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_sum fun γ _ ↦ hWKt_f j γ V).trans (le_abs_self _))
      · simp
    have hnorm_abs_eq_h : sitePolymerNorm kappaBanachUV (boxHalf4D (2 ^ (j + 1) * M₀))
        (fun γ ↦ |K_tot_h j γ|) =
        sitePolymerNorm kappaBanachUV (boxHalf4D (2 ^ (j + 1) * M₀)) (K_tot_h j) := by
      unfold sitePolymerNorm polymerBanachNorm
      simp only [abs_abs]
    have hnorm_abs_eq_f : sitePolymerNorm kappaBanachUV (boxFull4D (2 ^ (j + 1) * M₀))
        (fun γ ↦ |K_tot_f j γ|) =
        sitePolymerNorm kappaBanachUV (boxFull4D (2 ^ (j + 1) * M₀)) (K_tot_f j) := by
      unfold sitePolymerNorm polymerBanachNorm
      simp only [abs_abs]
    have hK'p_h_norm : sitePolymerNorm kappaBanachUV (boxHalf4D L) K'_p_h ≤ B_poly := by
      have hc := (sitePolymerNorm_reblock_le_half (hNf_h j) (fun γ ↦ |K_tot_h j γ|)).2
      rw [hnorm_abs_eq_h] at hc
      linarith [hKt_h_norm j]
    have hK'p_f_norm : sitePolymerNorm kappaBanachUV (boxFull4D L) K'_p_f ≤ B_poly := by
      have hc := (sitePolymerNorm_reblock_le_half (hNf_f j) (fun γ ↦ |K_tot_f j γ|)).2
      rw [hnorm_abs_eq_f] at hc
      linarith [hKt_f_norm j]
    let R'_tot_h : (Link4D (boxHalf4D L) → G) → ℝ :=
      fun U ↦ (∑ Γ_c, W'_p_h Γ_c U) + R'_true_h j U
    let R'_tot_f : (Link4D (boxFull4D L) → G) → ℝ :=
      fun V ↦ (∑ Γ_c, W'_p_f Γ_c V) + R'_true_f j V
    let η'_c_tot : ℝ := (Fintype.card (Site4D (boxHalf4D L)) : ℝ) * B_poly + η'_w
    have hη'c_nn : 0 ≤ η'_c_tot := by dsimp [η'_c_tot]; positivity
    have hR'_tot_h_cont : Continuous R'_tot_h :=
      (continuous_finsetSum _ fun Γ_c _ ↦ hW'p_h_cont Γ_c).add (hRt'_h_cont j)
    have hR'_tot_f_cont : Continuous R'_tot_f :=
      (continuous_finsetSum _ fun Γ_c _ ↦ hW'p_f_cont Γ_c).add (hRt'_f_cont j)
    have hR'_tot_h_bd : ∀ U, |R'_tot_h U| ≤ η'_c_tot := fun U ↦ by
      have h1 : |∑ Γ_c, W'_p_h Γ_c U| ≤ (Fintype.card (Site4D (boxHalf4D L)) : ℝ) * B_poly :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_sum fun Γ_c _ ↦ hWK'_h Γ_c U).trans
            ((sum_abs_le_card_mul_sitePolymerNorm_iobs K'_p_h).trans
              (mul_le_mul_of_nonneg_left hK'p_h_norm (Nat.cast_nonneg _))))
      linarith [abs_add_le (∑ Γ_c, W'_p_h Γ_c U) (R'_true_h j U), hwrap_h_j j U]
    have hR'_tot_f_bd : ∀ V, |R'_tot_f V| ≤ 2 * η'_c_tot := fun V ↦ by
      have h1 : |∑ Γ_c, W'_p_f Γ_c V| ≤ (Fintype.card (Site4D (boxFull4D L)) : ℝ) * B_poly :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_sum fun Γ_c _ ↦ hWK'_f Γ_c V).trans
            ((sum_abs_le_card_mul_sitePolymerNorm_iobs K'_p_f).trans
              (mul_le_mul_of_nonneg_left hK'p_f_norm (Nat.cast_nonneg _))))
      have hcard2 : (Fintype.card (Site4D (boxFull4D L)) : ℝ) =
          2 * (Fintype.card (Site4D (boxHalf4D L)) : ℝ) := by
        exact_mod_cast (boxFull4D_site_card_eq_two_mul_boxHalf4D L).1
      rw [hcard2] at h1
      dsimp [η'_c_tot]
      linarith [abs_add_le (∑ Γ_c, W'_p_f Γ_c V) (R'_true_f j V), hwrap_f_j j V]
    -- Transport `2 ^ (j + 1) * M₀` to `2 * L` via `hpow_succ.symm` and invoke `SSCP3c`!
    have hstep_L : ∀ {Mf : ℕ} [NeZero Mf] (hMf : Mf = 2 * L)
        (T_f : GeneralRangeCoupledExitTheory G d F 6 B_Φ Mf),
        GradedBudgetExitTube G F 6 B_Φ β_lo β_hi C_rect η_f_tot η_l1 T_f →
        (hNfh : ∀ μ : Fin 4, boxHalf4D Mf μ = 2 * boxHalf4D L μ) →
        (hNff : ∀ μ : Fin 4, boxFull4D Mf μ = 2 * boxFull4D L μ) →
        (∀ U, cellCustomPolymerWeight G F.wilsonPlaq δ a₀ hNfh
            (dressedBoltzmann4D F.wilsonPlaq T_f.β_eff T_f.c_rect
              (fun Uf' ↦ localPatchAction4D T_f.Φ_loc Uf' + T_f.R_wrap_h Uf')) ∅ U =
          z_cell ^ (Fintype.card (Site4D (boxHalf4D L))) *
            dressedBoltzmann4D F.wilsonPlaq β'_eff c'_rect
              (fun U' ↦ localPatchAction4D Φ'_loc U' + R'_tot_h U') U) →
        (∀ V, cellCustomPolymerWeight G F.wilsonPlaq δ a₀ hNff
            (dressedBoltzmann4D F.wilsonPlaq T_f.β_eff T_f.c_rect
              (fun Vf' ↦ localPatchAction4D T_f.Φ_loc Vf' + T_f.R_wrap_f Vf')) ∅ V =
          z_cell ^ (Fintype.card (Site4D (boxFull4D L))) *
            dressedBoltzmann4D F.wilsonPlaq β'_eff c'_rect
              (fun V' ↦ localPatchAction4D Φ'_loc V' + R'_tot_f V') V) →
        (∫ U, |∑ Λ ∈ (Finset.univ : Finset (Finset (Site4D (boxHalf4D L)))).erase ∅,
            cellCustomPolymerWeight G F.wilsonPlaq δ a₀ hNfh
              (dressedBoltzmann4D F.wilsonPlaq T_f.β_eff T_f.c_rect
                (fun Uf' ↦ localPatchAction4D T_f.Φ_loc Uf' + T_f.R_wrap_h Uf')) Λ U|
            ∂(linkHaar4D G (boxHalf4D L)) ≤
          δ_l1 * (z_cell ^ (Fintype.card (Site4D (boxHalf4D L))) *
            dressedPartition4D G F.wilsonPlaq β'_eff c'_rect (boxHalf4D L)
              (fun U' ↦ localPatchAction4D Φ'_loc U' + R'_tot_h U'))) →
        (∫ V, |∑ Λ ∈ (Finset.univ : Finset (Finset (Site4D (boxFull4D L)))).erase ∅,
            cellCustomPolymerWeight G F.wilsonPlaq δ a₀ hNff
              (dressedBoltzmann4D F.wilsonPlaq T_f.β_eff T_f.c_rect
                (fun Vf' ↦ localPatchAction4D T_f.Φ_loc Vf' + T_f.R_wrap_f Vf')) Λ V|
            ∂(linkHaar4D G (boxFull4D L)) ≤
          (2 * δ_l1) * (z_cell ^ (Fintype.card (Site4D (boxFull4D L))) *
            dressedPartition4D G F.wilsonPlaq β'_eff c'_rect (boxFull4D L)
              (fun V' ↦ localPatchAction4D Φ'_loc V' + R'_tot_f V'))) →
        ∃ T_c : GeneralRangeCoupledExitTheory G d F 6 B_Φ L,
          T_c.β_bare = T_f.β_bare ∧
          T_c.sharpnesses = T_f.sharpnesses ++ [a₀] ∧
          T_c.β_eff = β'_eff ∧
          T_c.c_rect = c'_rect ∧
          T_c.Φ_loc = Φ'_loc ∧
          T_c.R_wrap_h = R'_tot_h ∧
          T_c.R_wrap_f = R'_tot_f ∧
          GradedBudgetExitTube G F 6 B_Φ β_lo β_hi C_rect
            η'_c_tot (η_l1 + δ_l1 + 2 * η_l1 * δ_l1) T_c := by
      intro Mf _ hMf T_f hgr_f hNfh hNff hsm_h hsm_f hmay_h hmay_f
      subst hMf
      let hs := F.continuous_wilsonPlaq
      let B_fh := dressedBoltzmann4D F.wilsonPlaq T_f.β_eff T_f.c_rect
        (fun Uf' ↦ localPatchAction4D T_f.Φ_loc Uf' + T_f.R_wrap_h Uf')
      let B_ff := dressedBoltzmann4D F.wilsonPlaq T_f.β_eff T_f.c_rect
        (fun Vf' ↦ localPatchAction4D T_f.Φ_loc Vf' + T_f.R_wrap_f Vf')
      have hBfh_cont : Continuous B_fh :=
        (continuous_wilsonBoltzmann4D G hs T_f.β_eff).mul
          (Real.continuous_exp.comp
            ((continuous_const.mul (continuous_symanzikRectAction4D hs)).add
              ((continuous_localPatchAction4D T_f.hΦ_cont).add T_f.hR_h_cont)))
      have hBff_cont : Continuous B_ff :=
        (continuous_wilsonBoltzmann4D G hs T_f.β_eff).mul
          (Real.continuous_exp.comp
            ((continuous_const.mul (continuous_symanzikRectAction4D hs)).add
              ((continuous_localPatchAction4D T_f.hΦ_cont).add T_f.hR_f_cont)))
      obtain ⟨_, _, hmayer_eq, _, _⟩ := faithful_cellCustom_mayer_partition_and_peierls_le G F
      let ΔE_h : (Link4D (boxHalf4D L) → G) → ℝ := fun U ↦
        ∑ Λ ∈ (Finset.univ : Finset (Finset (Site4D (boxHalf4D L)))).erase ∅,
          cellCustomPolymerWeight G F.wilsonPlaq δ a₀ hNfh B_fh Λ U
      let ΔE_f : (Link4D (boxFull4D L) → G) → ℝ := fun V ↦
        ∑ Λ ∈ (Finset.univ : Finset (Finset (Site4D (boxFull4D L)))).erase ∅,
          cellCustomPolymerWeight G F.wilsonPlaq δ a₀ hNff B_ff Λ V
      have hΔE_h_cont : Continuous ΔE_h :=
        continuous_finsetSum _ fun Λ _ ↦
          continuous_cellCustomPolymerWeight G hs δ a₀ hNfh hBfh_cont Λ
      have hΔE_f_cont : Continuous ΔE_f :=
        continuous_finsetSum _ fun Λ _ ↦
          continuous_cellCustomPolymerWeight G hs δ a₀ hNff hBff_cont Λ
      have hpush_h : ∀ U, (∫ Uf, stapledBlockKer G (Nf := boxHalf4D (2 * L)) (Nc := boxHalf4D L)
            F.wilsonPlaq a₀ Uf U * B_fh Uf ∂(linkHaar4D G (boxHalf4D (2 * L)))) =
          z_cell ^ (Fintype.card (Site4D (boxHalf4D L))) *
            dressedBoltzmann4D F.wilsonPlaq β'_eff c'_rect
              (fun U' ↦ localPatchAction4D Φ'_loc U' + R'_tot_h U') U + ΔE_h U := fun U ↦ by
        have hm := hmayer_eq hNfh δ a₀ hBfh_cont U
        unfold stepStapledWeight at hm
        rw [← hm, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ∅), hsm_h U]
      have hpush_f : ∀ V, (∫ Vf, stapledBlockKer G (Nf := boxFull4D (2 * L)) (Nc := boxFull4D L)
            F.wilsonPlaq a₀ Vf V * B_ff Vf ∂(linkHaar4D G (boxFull4D (2 * L)))) =
          z_cell ^ (Fintype.card (Site4D (boxFull4D L))) *
            dressedBoltzmann4D F.wilsonPlaq β'_eff c'_rect
              (fun V' ↦ localPatchAction4D Φ'_loc V' + R'_tot_f V') V + ΔE_f V := fun V ↦ by
        have hm := hmayer_eq hNff δ a₀ hBff_cont V
        unfold stepStapledWeight at hm
        rw [← hm, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ∅), hsm_f V]
      have hBch_cont : Continuous
          (dressedBoltzmann4D F.wilsonPlaq β'_eff c'_rect
            (fun U' ↦ localPatchAction4D Φ'_loc U' + R'_tot_h U')) :=
        (continuous_wilsonBoltzmann4D G hs β'_eff).mul
          (Real.continuous_exp.comp
            ((continuous_const.mul (continuous_symanzikRectAction4D hs)).add
              ((continuous_localPatchAction4D hΦ'_cont).add hR'_tot_h_cont)))
      have hBcf_cont : Continuous
          (dressedBoltzmann4D F.wilsonPlaq β'_eff c'_rect
            (fun V' ↦ localPatchAction4D Φ'_loc V' + R'_tot_f V')) :=
        (continuous_wilsonBoltzmann4D G hs β'_eff).mul
          (Real.continuous_exp.comp
            ((continuous_const.mul (continuous_symanzikRectAction4D hs)).add
              ((continuous_localPatchAction4D hΦ'_cont).add hR'_tot_f_cont)))
      obtain ⟨hKEh_cont, _, hKEh_l1⟩ := stapledBlockKer_l1_pushforward_le G
        (Nf := boxHalf4D (2 * L)) (Nc := boxHalf4D L) hs a₀ T_f.hE_h_cont
      obtain ⟨hKEf_cont, _, hKEf_l1⟩ := stapledBlockKer_l1_pushforward_le G
        (Nf := boxFull4D (2 * L)) (Nc := boxFull4D L) hs a₀ T_f.hE_f_cont
      let z_coarse : ℝ := T_f.z_half * z_cell ^ (Fintype.card (Site4D (boxHalf4D L)))
      have hzc_pos : 0 < z_coarse := mul_pos T_f.hz_half_pos (pow_pos hz_cell _)
      have hzc_sq : z_coarse ^ 2 =
          T_f.z_half ^ 2 * z_cell ^ (Fintype.card (Site4D (boxFull4D L))) :=
        (boxFull4D_site_card_eq_two_mul_boxHalf4D L).2 T_f.z_half z_cell
      let E'_h : (Link4D (boxHalf4D L) → G) → ℝ := fun U ↦
        T_f.z_half * ΔE_h U +
          ∫ Uf, stapledBlockKer G (Nf := boxHalf4D (2 * L)) (Nc := boxHalf4D L)
              F.wilsonPlaq a₀ Uf U * T_f.E_lf_h Uf ∂(linkHaar4D G (boxHalf4D (2 * L)))
      let E'_f : (Link4D (boxFull4D L) → G) → ℝ := fun V ↦
        T_f.z_half ^ 2 * ΔE_f V +
          ∫ Vf, stapledBlockKer G (Nf := boxFull4D (2 * L)) (Nc := boxFull4D L)
              F.wilsonPlaq a₀ Vf V * T_f.E_lf_f Vf ∂(linkHaar4D G (boxFull4D (2 * L)))
      let T_c : GeneralRangeCoupledExitTheory G d F 6 B_Φ L :=
        { sideTheory := GradedBridgeReduction4D.blockTheory G hs a₀ T_f.sideTheory
          β_eff := β'_eff
          c_rect := c'_rect
          Φ_loc := Φ'_loc
          hΦ_cont := hΦ'_cont
          hΦ_gi := hΦ'_gi
          β_bare := T_f.β_bare
          hβ_bare := T_f.hβ_bare
          sharpnesses := T_f.sharpnesses ++ [a₀]
          hsharp_pos := fun a ha ↦ by
            rcases List.mem_append.mp ha with h1 | h2
            · exact T_f.hsharp_pos a h1
            · rwa [List.mem_singleton.mp h2]
          hpush := by
            rw [T_f.hpush, blockTheory_blockAlong_eq_append_iobs hs a₀]
          z_half := z_coarse
          hz_half_pos := hzc_pos
          R_wrap_h := R'_tot_h
          R_wrap_f := R'_tot_f
          E_lf_h := E'_h
          E_lf_f := E'_f
          hR_h_cont := hR'_tot_h_cont
          hR_f_cont := hR'_tot_f_cont
          hE_h_cont := (continuous_const.mul hΔE_h_cont).add hKEh_cont
          hE_f_cont := (continuous_const.mul hΔE_f_cont).add hKEf_cont
          hdensity_half := fun U ↦ by
            change (∫ Uf, stapledBlockKer G F.wilsonPlaq a₀ Uf U *
                (T_f.sideTheory (2 * L)).half Uf ∂(linkHaar4D G (boxHalf4D (2 * L)))) = _
            have hpt : ∀ Uf, stapledBlockKer G F.wilsonPlaq a₀ Uf U *
                (T_f.sideTheory (2 * L)).half Uf =
                T_f.z_half * (stapledBlockKer G F.wilsonPlaq a₀ Uf U * B_fh Uf) +
                  stapledBlockKer G F.wilsonPlaq a₀ Uf U * T_f.E_lf_h Uf := fun Uf ↦ by
              rw [T_f.hdensity_half Uf]; dsimp [B_fh]; ring
            simp_rw [hpt]
            have hK_left := continuous_stapledBlockKer_left G
              (Nf := boxHalf4D (2 * L)) (Nc := boxHalf4D L) hs a₀ U
            have hi1 : Integrable (fun Uf ↦ T_f.z_half *
                (stapledBlockKer G F.wilsonPlaq a₀ Uf U * B_fh Uf))
                (linkHaar4D G (boxHalf4D (2 * L))) :=
              integrable_continuous_linkHaar4D G (continuous_const.mul (hK_left.mul hBfh_cont))
            have hi2 : Integrable (fun Uf ↦ stapledBlockKer G F.wilsonPlaq a₀ Uf U * T_f.E_lf_h Uf)
                (linkHaar4D G (boxHalf4D (2 * L))) :=
              integrable_continuous_linkHaar4D G (hK_left.mul T_f.hE_h_cont)
            rw [integral_add hi1 hi2, integral_const_mul, hpush_h U]
            dsimp [z_coarse, E'_h]; ring
          hdensity_full := fun V ↦ by
            change (∫ Vf, stapledBlockKer G F.wilsonPlaq a₀ Vf V *
                (T_f.sideTheory (2 * L)).full Vf ∂(linkHaar4D G (boxFull4D (2 * L)))) = _
            have hpt : ∀ Vf, stapledBlockKer G F.wilsonPlaq a₀ Vf V *
                (T_f.sideTheory (2 * L)).full Vf =
                T_f.z_half ^ 2 * (stapledBlockKer G F.wilsonPlaq a₀ Vf V * B_ff Vf) +
                  stapledBlockKer G F.wilsonPlaq a₀ Vf V * T_f.E_lf_f Vf := fun Vf ↦ by
              rw [T_f.hdensity_full Vf]; dsimp [B_ff]; ring
            simp_rw [hpt]
            have hK_left := continuous_stapledBlockKer_left G
              (Nf := boxFull4D (2 * L)) (Nc := boxFull4D L) hs a₀ V
            have hi1 : Integrable (fun Vf ↦ T_f.z_half ^ 2 *
                (stapledBlockKer G F.wilsonPlaq a₀ Vf V * B_ff Vf))
                (linkHaar4D G (boxFull4D (2 * L))) :=
              integrable_continuous_linkHaar4D G (continuous_const.mul (hK_left.mul hBff_cont))
            have hi2 : Integrable (fun Vf ↦ stapledBlockKer G F.wilsonPlaq a₀ Vf V * T_f.E_lf_f Vf)
                (linkHaar4D G (boxFull4D (2 * L))) :=
              integrable_continuous_linkHaar4D G (hK_left.mul T_f.hE_f_cont)
            rw [integral_add hi1 hi2, integral_const_mul, hpush_f V, hzc_sq]
            dsimp [E'_f]; ring }
      set Z_fh := dressedPartition4D G F.wilsonPlaq T_f.β_eff T_f.c_rect (boxHalf4D (2 * L))
        (fun Uf' ↦ localPatchAction4D T_f.Φ_loc Uf' + T_f.R_wrap_h Uf')
      set Z_ff := dressedPartition4D G F.wilsonPlaq T_f.β_eff T_f.c_rect (boxFull4D (2 * L))
        (fun Vf' ↦ localPatchAction4D T_f.Φ_loc Vf' + T_f.R_wrap_f Vf')
      set Z_ch := dressedPartition4D G F.wilsonPlaq β'_eff c'_rect (boxHalf4D L)
        (fun U' ↦ localPatchAction4D Φ'_loc U' + R'_tot_h U')
      set Z_cf := dressedPartition4D G F.wilsonPlaq β'_eff c'_rect (boxFull4D L)
        (fun V' ↦ localPatchAction4D Φ'_loc V' + R'_tot_f V')
      have hZfh_le : Z_fh ≤
          (1 + δ_l1) * (z_cell ^ (Fintype.card (Site4D (boxHalf4D L))) * Z_ch) := by
        have hmark := (GradedBridgeReduction4D.integral_blockWeight G
          (Nf := boxHalf4D (2 * L)) (Nc := boxHalf4D L)
          (continuous_stapledBlockKer G (Nf := boxHalf4D (2 * L)) (Nc := boxHalf4D L) hs a₀)
          (integral_stapledBlockKer G (Nf := boxHalf4D (2 * L)) (Nc := boxHalf4D L) hs a₀)
          hBfh_cont).symm
        change Z_fh = _ at hmark
        rw [hmark]
        simp_rw [hpush_h]
        have hi1 : Integrable (fun V ↦ z_cell ^ (Fintype.card (Site4D (boxHalf4D L))) *
            dressedBoltzmann4D F.wilsonPlaq β'_eff c'_rect
              (fun U' ↦ localPatchAction4D Φ'_loc U' + R'_tot_h U') V)
            (linkHaar4D G (boxHalf4D L)) :=
          integrable_continuous_linkHaar4D G (continuous_const.mul hBch_cont)
        rw [integral_add hi1 (integrable_continuous_linkHaar4D G hΔE_h_cont), integral_const_mul]
        change z_cell ^ (Fintype.card (Site4D (boxHalf4D L))) * Z_ch +
          (∫ U, ΔE_h U ∂(linkHaar4D G (boxHalf4D L))) ≤ _
        have h1 : (∫ U, ΔE_h U ∂(linkHaar4D G (boxHalf4D L))) ≤
            ∫ U, |ΔE_h U| ∂(linkHaar4D G (boxHalf4D L)) :=
          (le_abs_self _).trans abs_integral_le_integral_abs
        linarith [h1.trans hmay_h]
      have hZff_le : Z_ff ≤
          (1 + 2 * δ_l1) * (z_cell ^ (Fintype.card (Site4D (boxFull4D L))) * Z_cf) := by
        have hmark := (GradedBridgeReduction4D.integral_blockWeight G
          (Nf := boxFull4D (2 * L)) (Nc := boxFull4D L)
          (continuous_stapledBlockKer G (Nf := boxFull4D (2 * L)) (Nc := boxFull4D L) hs a₀)
          (integral_stapledBlockKer G (Nf := boxFull4D (2 * L)) (Nc := boxFull4D L) hs a₀)
          hBff_cont).symm
        change Z_ff = _ at hmark
        rw [hmark]
        simp_rw [hpush_f]
        have hi1 : Integrable (fun V ↦ z_cell ^ (Fintype.card (Site4D (boxFull4D L))) *
            dressedBoltzmann4D F.wilsonPlaq β'_eff c'_rect
              (fun V' ↦ localPatchAction4D Φ'_loc V' + R'_tot_f V') V)
            (linkHaar4D G (boxFull4D L)) :=
          integrable_continuous_linkHaar4D G (continuous_const.mul hBcf_cont)
        rw [integral_add hi1 (integrable_continuous_linkHaar4D G hΔE_f_cont), integral_const_mul]
        change z_cell ^ (Fintype.card (Site4D (boxFull4D L))) * Z_cf +
          (∫ V, ΔE_f V ∂(linkHaar4D G (boxFull4D L))) ≤ _
        have h1 : (∫ V, ΔE_f V ∂(linkHaar4D G (boxFull4D L))) ≤
            ∫ V, |ΔE_f V| ∂(linkHaar4D G (boxFull4D L)) :=
          (le_abs_self _).trans abs_integral_le_integral_abs
        linarith [h1.trans hmay_f]
      have hZch_nn : 0 ≤ Z_ch :=
        integral_nonneg fun _ ↦ mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
      have hZcf_nn : 0 ≤ Z_cf :=
        integral_nonneg fun _ ↦ mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
      refine ⟨T_c, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
      exact
        { hr₀ := hgr_f.hr₀
          hBΦ_nn := hgr_f.hBΦ_nn
          hηw_nn := hη'c_nn
          hηl1_nn := by nlinarith [hgr_f.hηl1_nn, hδ_l1_nn]
          hβ_lo := hβ'_lo
          hβ_hi := hβ'_hi
          hrect_bd := hc'_bd
          hΦ_bd := hΦ'_bd
          hRw_h_bd := hR'_tot_h_bd
          hRw_f_bd := hR'_tot_f_bd
          hElf_h_l1 := by
            dsimp [T_c, E'_h]
            let g1 := fun U ↦ |T_f.z_half * ΔE_h U|
            let g2 := fun U : Link4D (boxHalf4D L) → G ↦
              |∫ Uf, stapledBlockKer G F.wilsonPlaq a₀ Uf U * T_f.E_lf_h Uf
                ∂(linkHaar4D G (boxHalf4D (2 * L)))|
            have htri : (∫ U, |T_f.z_half * ΔE_h U +
                  ∫ Uf, stapledBlockKer G F.wilsonPlaq a₀ Uf U * T_f.E_lf_h Uf
                    ∂(linkHaar4D G (boxHalf4D (2 * L)))| ∂(linkHaar4D G (boxHalf4D L))) ≤
                (∫ U, g1 U ∂(linkHaar4D G (boxHalf4D L))) +
                  (∫ U, g2 U ∂(linkHaar4D G (boxHalf4D L))) := by
              refine (integral_mono
                (integrable_continuous_linkHaar4D G
                  (continuous_abs.comp ((continuous_const.mul hΔE_h_cont).add hKEh_cont)))
                ((integrable_continuous_linkHaar4D G
                  (continuous_abs.comp (continuous_const.mul hΔE_h_cont))).add
                  (integrable_continuous_linkHaar4D G (continuous_abs.comp hKEh_cont)))
                fun U ↦ abs_add_le _ _).trans_eq
                (integral_add
                  (integrable_continuous_linkHaar4D G
                    (continuous_abs.comp (continuous_const.mul hΔE_h_cont)))
                  (integrable_continuous_linkHaar4D G (continuous_abs.comp hKEh_cont)))
            have hg1 : (∫ U, g1 U ∂(linkHaar4D G (boxHalf4D L))) ≤ δ_l1 * (z_coarse * Z_ch) := by
              have h1 : ∀ U, g1 U = T_f.z_half * |ΔE_h U| := fun U ↦ by
                dsimp [g1]; rw [abs_mul, abs_of_pos T_f.hz_half_pos]
              simp_rw [h1]
              rw [integral_const_mul]
              exact (mul_le_mul_of_nonneg_left hmay_h T_f.hz_half_pos.le).trans_eq
                (by dsimp [z_coarse]; ring)
            have hg2 : (∫ U, g2 U ∂(linkHaar4D G (boxHalf4D L))) ≤
                η_l1 * (1 + δ_l1) * (z_coarse * Z_ch) := by
              refine hKEh_l1.trans (hgr_f.hElf_h_l1.trans ?_)
              have hm := mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hZfh_le T_f.hz_half_pos.le) hgr_f.hηl1_nn
              exact hm.trans_eq (by dsimp [z_coarse]; ring)
            calc _ ≤ (∫ U, g1 U ∂(linkHaar4D G (boxHalf4D L))) +
                    (∫ U, g2 U ∂(linkHaar4D G (boxHalf4D L))) := htri
              _ ≤ δ_l1 * (z_coarse * Z_ch) + η_l1 * (1 + δ_l1) * (z_coarse * Z_ch) :=
                  add_le_add hg1 hg2
              _ ≤ (η_l1 + δ_l1 + 2 * η_l1 * δ_l1) * (z_coarse * Z_ch) := by
                  have hnn : 0 ≤ (η_l1 * δ_l1) * (z_coarse * Z_ch) :=
                    mul_nonneg (mul_nonneg hgr_f.hηl1_nn hδ_l1_nn)
                      (mul_nonneg hzc_pos.le hZch_nn)
                  linarith
          hElf_f_l1 := by
            dsimp [T_c, E'_f]
            let g1 := fun V ↦ |T_f.z_half ^ 2 * ΔE_f V|
            let g2 := fun V : Link4D (boxFull4D L) → G ↦
              |∫ Vf, stapledBlockKer G F.wilsonPlaq a₀ Vf V * T_f.E_lf_f Vf
                ∂(linkHaar4D G (boxFull4D (2 * L)))|
            have htri : (∫ V, |T_f.z_half ^ 2 * ΔE_f V +
                  ∫ Vf, stapledBlockKer G F.wilsonPlaq a₀ Vf V * T_f.E_lf_f Vf
                    ∂(linkHaar4D G (boxFull4D (2 * L)))| ∂(linkHaar4D G (boxFull4D L))) ≤
                (∫ V, g1 V ∂(linkHaar4D G (boxFull4D L))) +
                  (∫ V, g2 V ∂(linkHaar4D G (boxFull4D L))) := by
              refine (integral_mono
                (integrable_continuous_linkHaar4D G
                  (continuous_abs.comp ((continuous_const.mul hΔE_f_cont).add hKEf_cont)))
                ((integrable_continuous_linkHaar4D G
                  (continuous_abs.comp (continuous_const.mul hΔE_f_cont))).add
                  (integrable_continuous_linkHaar4D G (continuous_abs.comp hKEf_cont)))
                fun V ↦ abs_add_le _ _).trans_eq
                (integral_add
                  (integrable_continuous_linkHaar4D G
                    (continuous_abs.comp (continuous_const.mul hΔE_f_cont)))
                  (integrable_continuous_linkHaar4D G (continuous_abs.comp hKEf_cont)))
            have hg1 : (∫ V, g1 V ∂(linkHaar4D G (boxFull4D L))) ≤
                (2 * δ_l1) * (z_coarse ^ 2 * Z_cf) := by
              have h1 : ∀ V, g1 V = T_f.z_half ^ 2 * |ΔE_f V| := fun V ↦ by
                dsimp [g1]; rw [abs_mul, abs_of_pos (pow_pos T_f.hz_half_pos 2)]
              simp_rw [h1]
              rw [integral_const_mul]
              exact (mul_le_mul_of_nonneg_left hmay_f (pow_nonneg T_f.hz_half_pos.le 2)).trans_eq
                (by rw [hzc_sq]; ring)
            have hg2 : (∫ V, g2 V ∂(linkHaar4D G (boxFull4D L))) ≤
                (2 * η_l1) * (1 + 2 * δ_l1) * (z_coarse ^ 2 * Z_cf) := by
              refine hKEf_l1.trans (hgr_f.hElf_f_l1.trans ?_)
              have hm := mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hZff_le (pow_nonneg T_f.hz_half_pos.le 2))
                (by linarith [hgr_f.hηl1_nn] : 0 ≤ 2 * η_l1)
              exact hm.trans_eq (by rw [hzc_sq]; ring)
            calc _ ≤ (∫ V, g1 V ∂(linkHaar4D G (boxFull4D L))) +
                    (∫ V, g2 V ∂(linkHaar4D G (boxFull4D L))) := htri
              _ ≤ (2 * δ_l1) * (z_coarse ^ 2 * Z_cf) +
                    (2 * η_l1) * (1 + 2 * δ_l1) * (z_coarse ^ 2 * Z_cf) :=
                  add_le_add hg1 hg2
              _ = (2 * (η_l1 + δ_l1 + 2 * η_l1 * δ_l1)) * (z_coarse ^ 2 * Z_cf) := by ring }
    obtain ⟨T_c, hb, hsh, heff, hcr, hΦ, hRh, hRf, hgr_c⟩ :=
      hstep_L hpow_succ.symm Tf.base hTf_gr (hNf_h j) (hNf_f j)
        (hsmall_h j) (hsmall_f j) (hmayer_h_l1 j) (hmayer_f_l1 j)
    let T'_j : BanachPolymerExitTheory G d F B_Φ B_poly L :=
      { base := T_c
        W_poly_h := W'_p_h
        K_poly_h := K'_p_h
        W_poly_f := W'_p_f
        K_poly_f := K'_p_f
        R_true_h := R'_true_h j
        R_true_f := R'_true_f j
        hWp_h_cont := hW'p_h_cont
        hWp_f_cont := hW'p_f_cont
        hRt_h_cont := hRt'_h_cont j
        hRt_f_cont := hRt'_f_cont j
        hR_split_h := hRh
        hR_split_f := hRf }
    refine ⟨T'_j, hb.trans (W.hbare_eq (j + 1)), by rw [hsh, W.hsharp_eq (j + 1)],
      heff, hcr, hΦ, ?_⟩
    exact
      { hBΦ_nn := hBΦ_nn
        hBp_nn := hBp_nn
        hηw_nn := hη'w_nn
        hηl1_nn := hgr_c.hηl1_nn
        hβ_lo := le_of_le_of_eq hβ'_lo heff.symm
        hβ_hi := le_of_eq_of_le heff hβ'_hi
        hrect_bd := (congrArg abs hcr).trans_le hc'_bd
        hΦ_bd := hΦ ▸ hΦ'_bd
        hWK_h := hWK'_h
        hWK_f := hWK'_f
        hKp_h_norm := hK'p_h_norm
        hKp_f_norm := hK'p_f_norm
        hRt_h_bd := hwrap_h_j j
        hRt_f_bd := hwrap_f_j j
        hElf_h_l1 := hgr_c.hElf_h_l1
        hElf_f_l1 := hgr_c.hElf_f_l1 }
  refine ⟨hc'_bd, hΦ'_cont, hΦ'_gi, hΦ'_bd,
    { β_bare := W.β_bare
      β_eff := β'_eff
      c_rect := c'_rect
      Φ_loc := Φ'_loc
      sharpnesses := W.sharpnesses ++ [a₀]
      level := fun j ↦ (hex_j j).choose
      hbare_eq := fun j ↦ (hex_j j).choose_spec.1
      hsharp_eq := fun j ↦ (hex_j j).choose_spec.2.1
      heff_eq := fun j ↦ (hex_j j).choose_spec.2.2.1
      hrect_eq := fun j ↦ (hex_j j).choose_spec.2.2.2.1
      hΦ_eq := fun j ↦ (hex_j j).choose_spec.2.2.2.2.1
      htube := fun j ↦ (hex_j j).choose_spec.2.2.2.2.2 },
    rfl, rfl, rfl, rfl, rfl⟩

end IOBS2


/-! ## Section 3 (`IOBS3`): `m`-Step Iterated Banach-Polymer RG from Bare Wilson -/

section IOBS3

local instance instNeZeroTwoPowMul_iobs3 (j M₀ : ℕ) [NeZero M₀] : NeZero (2 ^ j * M₀) :=
  ⟨Nat.mul_ne_zero (Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos j)) (NeZero.ne M₀)⟩

local instance instNeZeroBoxHalf_iobs3 (L : ℕ) [NeZero L] :
    ∀ μ : Fin 4, NeZero (boxHalf4D L μ) := fun μ ↦ by
  fin_cases μ
  · exact inferInstance
  · exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩
  · exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩
  · exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

local instance instNeZeroBoxFull_iobs3 (L : ℕ) [NeZero L] :
    ∀ μ : Fin 4, NeZero (boxFull4D L μ) := fun μ ↦ by
  fin_cases μ <;> exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

/-- **`IOBS3a` (`BanachPolymerSingleStepWitness`):**
    DAG-pure (`0` `ColdAt` / `defect` / `swapDefect4D` / `theoryDefect` / `cubicDefect` tokens)
    single-step curved RG witness advancing `BanachPolymerGradedTower` across all `j : ℕ` at
    `r₀ = 6` (`minSpan = 7`) with:
    - 2-loop coupling drift up to `C_rem / W.β_eff ^ 2`,
    - Symanzik `1×2` contraction (`ρ_r`) and `FineCubeSite4D 6` patch contraction (`ρ_p`),
    - **volume-independent** intensive Banach polymer source `C_kp * exp(-c_lf * W.β_eff)` on
      `(W_tot_h, K_tot_h, W_tot_f, K_tot_f)` contracted by `< 1 / 2` via `SPLR3c'`,
    - Combes–Thomas genuine wrapping remainders `(R'_true_h, R'_true_f)`,
    - `Λ = ∅` Boltzmann factorization and `Λ ≠ ∅` cell-Mayer `L¹` bound
      `A_2 / W.β_eff ^ 2 + A_0 * exp(-α_0 * W.β_eff)`. -/
structure BanachPolymerSingleStepWitness
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (M₀ : ℕ) [NeZero M₀]
    (δ a₀ B_Φ B_poly β_lo β_hi C_rect η_wrap η_l1 κ B_banach : ℝ)
    (ρ_r C_r1 ρ_p C_p1 C_p2 C_rem α_0 A_2 A_0 c_lf C_kp : ℝ)
    (W : BanachPolymerGradedTower G d F B_Φ B_poly β_lo β_hi C_rect η_wrap η_l1 M₀) where
  z_cell : ℝ
  hz_cell : 0 < z_cell
  β'_eff : ℝ
  c'_rect : ℝ
  hβ_drift :
    |β'_eff - (W.β_eff - faithfulOneLoopShift2 F -
        ((51 / 121 : ℝ) * (faithfulOneLoopSlope F) ^ 2 * Real.log 2) / W.β_eff)| ≤
      C_rem / W.β_eff ^ 2
  hrect_step : |c'_rect - ρ_r * W.c_rect| ≤ C_r1 / W.β_eff
  Φ_reblock : (PatchLinkIdx 6 → G) → ℝ
  hreb_cont : Continuous Φ_reblock
  hreb_gi : IsPatchGaugeInvariant Φ_reblock
  hreb_bd : ∀ p : PatchLinkIdx 6 → G, |Φ_reblock p| ≤ ρ_p * B_Φ
  w_cube : Finset (FineCubeSite4D 6) → (PatchLinkIdx 6 → G) → ℝ
  k_cube : Finset (FineCubeSite4D 6) → ℝ
  hw_cont : ∀ γ₀ : Finset (FineCubeSite4D 6), Continuous (w_cube γ₀)
  hw_gi : ∀ γ₀ : Finset (FineCubeSite4D 6), IsPatchGaugeInvariant (w_cube γ₀)
  hw_bd : ∀ (γ₀ : Finset (FineCubeSite4D 6)) (p : PatchLinkIdx 6 → G),
    |w_cube γ₀ p| ≤ |k_cube γ₀|
  hk_new : (∑ γ₀ : Finset (FineCubeSite4D 6), |k_cube γ₀|) ≤
    C_p1 / W.β_eff + C_p2 / W.β_eff ^ 2
  hNf_h : ∀ (j : ℕ) (μ : Fin 4),
    boxHalf4D (2 ^ (j + 1) * M₀) μ = 2 * boxHalf4D (2 ^ j * M₀) μ
  hNf_f : ∀ (j : ℕ) (μ : Fin 4),
    boxFull4D (2 ^ (j + 1) * M₀) μ = 2 * boxFull4D (2 ^ j * M₀) μ
  W_tot_h : ∀ j : ℕ, Finset (Site4D (boxHalf4D (2 ^ (j + 1) * M₀))) →
    (Link4D (boxHalf4D (2 ^ j * M₀)) → G) → ℝ
  K_tot_h : ∀ j : ℕ, Finset (Site4D (boxHalf4D (2 ^ (j + 1) * M₀))) → ℝ
  W_tot_f : ∀ j : ℕ, Finset (Site4D (boxFull4D (2 ^ (j + 1) * M₀))) →
    (Link4D (boxFull4D (2 ^ j * M₀)) → G) → ℝ
  K_tot_f : ∀ j : ℕ, Finset (Site4D (boxFull4D (2 ^ (j + 1) * M₀))) → ℝ
  hWt_h_cont : ∀ (j : ℕ) γ, Continuous (W_tot_h j γ)
  hWt_f_cont : ∀ (j : ℕ) γ, Continuous (W_tot_f j γ)
  hWKt_h : ∀ (j : ℕ) γ U, |W_tot_h j γ U| ≤ |K_tot_h j γ|
  hWKt_f : ∀ (j : ℕ) γ V, |W_tot_f j γ V| ≤ |K_tot_f j γ|
  hKt_h_norm : ∀ j : ℕ,
    sitePolymerNorm kappaBanachUV (boxHalf4D (2 ^ (j + 1) * M₀)) (K_tot_h j) ≤
      B_poly + C_kp * Real.exp (-c_lf * W.β_eff)
  hKt_f_norm : ∀ j : ℕ,
    sitePolymerNorm kappaBanachUV (boxFull4D (2 ^ (j + 1) * M₀)) (K_tot_f j) ≤
      B_poly + C_kp * Real.exp (-c_lf * W.β_eff)
  R'_true_h : ∀ j : ℕ, (Link4D (boxHalf4D (2 ^ j * M₀)) → G) → ℝ
  R'_true_f : ∀ j : ℕ, (Link4D (boxFull4D (2 ^ j * M₀)) → G) → ℝ
  hRt'_h_cont : ∀ j : ℕ, Continuous (R'_true_h j)
  hRt'_f_cont : ∀ j : ℕ, Continuous (R'_true_f j)
  hRt'_h_ct : ∀ (j : ℕ) (U : Link4D (boxHalf4D (2 ^ j * M₀)) → G),
    |R'_true_h j U| ≤
      (Fintype.card (Site4D (boxHalf4D (2 ^ j * M₀))) : ℝ) * B_banach *
        Real.exp (-(κ / 2) * ((2 ^ j * M₀ : ℕ) : ℝ))
  hRt'_f_ct : ∀ (j : ℕ) (V : Link4D (boxFull4D (2 ^ j * M₀)) → G),
    |R'_true_f j V| ≤
      (Fintype.card (Site4D (boxFull4D (2 ^ j * M₀))) : ℝ) * B_banach *
        Real.exp (-(κ / 2) * ((2 ^ j * M₀ : ℕ) : ℝ))
  hsmall_h : ∀ (j : ℕ) (U : Link4D (boxHalf4D (2 ^ j * M₀)) → G),
    cellCustomPolymerWeight G F.wilsonPlaq δ a₀ (hNf_h j)
      (dressedBoltzmann4D F.wilsonPlaq (W.level (j + 1)).base.β_eff (W.level (j + 1)).base.c_rect
        (fun Uf' ↦ localPatchAction4D (W.level (j + 1)).base.Φ_loc Uf' +
          (W.level (j + 1)).base.R_wrap_h Uf'))
      ∅ U =
    z_cell ^ (Fintype.card (Site4D (boxHalf4D (2 ^ j * M₀)))) *
      dressedBoltzmann4D F.wilsonPlaq β'_eff c'_rect
        (fun U' ↦
          localPatchAction4D (fun p ↦ Φ_reblock p + patchFromFineCubeRule 6 w_cube p) U' +
          ((∑ Γ_c, reblockPolymerActivity (hNf_h j) 7 (fun γ ↦ W_tot_h j γ U') Γ_c) +
            R'_true_h j U')) U
  hsmall_f : ∀ (j : ℕ) (V : Link4D (boxFull4D (2 ^ j * M₀)) → G),
    cellCustomPolymerWeight G F.wilsonPlaq δ a₀ (hNf_f j)
      (dressedBoltzmann4D F.wilsonPlaq (W.level (j + 1)).base.β_eff (W.level (j + 1)).base.c_rect
        (fun Vf' ↦ localPatchAction4D (W.level (j + 1)).base.Φ_loc Vf' +
          (W.level (j + 1)).base.R_wrap_f Vf'))
      ∅ V =
    z_cell ^ (Fintype.card (Site4D (boxFull4D (2 ^ j * M₀)))) *
      dressedBoltzmann4D F.wilsonPlaq β'_eff c'_rect
        (fun V' ↦
          localPatchAction4D (fun p ↦ Φ_reblock p + patchFromFineCubeRule 6 w_cube p) V' +
          ((∑ Γ_c, reblockPolymerActivity (hNf_f j) 7 (fun γ ↦ W_tot_f j γ V') Γ_c) +
            R'_true_f j V')) V
  hmayer_h_l1 : ∀ j : ℕ,
    ∫ U, |∑ Λ ∈ (Finset.univ : Finset (Finset (Site4D (boxHalf4D (2 ^ j * M₀))))).erase ∅,
        cellCustomPolymerWeight G F.wilsonPlaq δ a₀ (hNf_h j)
          (dressedBoltzmann4D F.wilsonPlaq (W.level (j + 1)).base.β_eff
            (W.level (j + 1)).base.c_rect
            (fun Uf' ↦ localPatchAction4D (W.level (j + 1)).base.Φ_loc Uf' +
              (W.level (j + 1)).base.R_wrap_h Uf'))
          Λ U| ∂(linkHaar4D G (boxHalf4D (2 ^ j * M₀))) ≤
    (A_2 / W.β_eff ^ 2 + A_0 * Real.exp (-α_0 * W.β_eff)) *
      (z_cell ^ (Fintype.card (Site4D (boxHalf4D (2 ^ j * M₀)))) *
        dressedPartition4D G F.wilsonPlaq β'_eff c'_rect (boxHalf4D (2 ^ j * M₀))
          (fun U' ↦
            localPatchAction4D (fun p ↦ Φ_reblock p + patchFromFineCubeRule 6 w_cube p) U' +
            ((∑ Γ_c, reblockPolymerActivity (hNf_h j) 7 (fun γ ↦ W_tot_h j γ U') Γ_c) +
              R'_true_h j U')))
  hmayer_f_l1 : ∀ j : ℕ,
    ∫ V, |∑ Λ ∈ (Finset.univ : Finset (Finset (Site4D (boxFull4D (2 ^ j * M₀))))).erase ∅,
        cellCustomPolymerWeight G F.wilsonPlaq δ a₀ (hNf_f j)
          (dressedBoltzmann4D F.wilsonPlaq (W.level (j + 1)).base.β_eff
            (W.level (j + 1)).base.c_rect
            (fun Vf' ↦ localPatchAction4D (W.level (j + 1)).base.Φ_loc Vf' +
              (W.level (j + 1)).base.R_wrap_f Vf'))
          Λ V| ∂(linkHaar4D G (boxFull4D (2 ^ j * M₀))) ≤
    (2 * (A_2 / W.β_eff ^ 2 + A_0 * Real.exp (-α_0 * W.β_eff))) *
      (z_cell ^ (Fintype.card (Site4D (boxFull4D (2 ^ j * M₀)))) *
        dressedPartition4D G F.wilsonPlaq β'_eff c'_rect (boxFull4D (2 ^ j * M₀))
          (fun V' ↦
            localPatchAction4D (fun p ↦ Φ_reblock p + patchFromFineCubeRule 6 w_cube p) V' +
            ((∑ Γ_c, reblockPolymerActivity (hNf_f j) 7 (fun γ ↦ W_tot_f j γ V') Γ_c) +
              R'_true_f j V')))

private lemma inv_add_log2_sq_le_four_diff_iobs {w : ℝ} (hw2 : 2 ≤ w) :
    1 / (w + Real.log 2) ^ 2 ≤
      4 * (1 / Real.sqrt w - 1 / Real.sqrt (w + Real.log 2)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hd_lo : (1 / 2 : ℝ) < Real.log 2 := by
    by_contra hle
    have hle' : Real.log 2 ≤ 1 / 2 := le_of_not_gt hle
    have hexp := Real.exp_le_exp.mpr hle'
    rw [Real.exp_log zero_lt_two] at hexp
    have h1 : (9 / 16 : ℝ) ≤ Real.exp (-7 / 16 : ℝ) := by
      linarith [Real.add_one_le_exp (-7 / 16 : ℝ)]
    have h3 : (15 / 16 : ℝ) ≤ Real.exp (-1 / 16 : ℝ) := by
      linarith [Real.add_one_le_exp (-1 / 16 : ℝ)]
    have hprod : Real.exp (-7 / 16 : ℝ) * Real.exp (-1 / 16 : ℝ) * Real.exp (1 / 2 : ℝ) = 1 := by
      rw [← Real.exp_add, ← Real.exp_add]; norm_num
    have hmul := mul_le_mul h1 h3 (by norm_num) (Real.exp_pos _).le
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  set d := Real.log 2
  have hw_pos : 0 < w := by linarith
  have hw' : 0 < w + d := by linarith
  set sw := Real.sqrt w
  set sv := Real.sqrt (w + d)
  have hsw : 0 < sw := Real.sqrt_pos.mpr hw_pos
  have hsv : 0 < sv := Real.sqrt_pos.mpr hw'
  have hsv_sq : sv ^ 2 = w + d := Real.sq_sqrt hw'.le
  have hsw_sq : sw ^ 2 = w := Real.sq_sqrt hw_pos.le
  have hbase : d / (2 * (w + d) * sv) ≤ 1 / sw - 1 / sv := by
    have hd_eq : (sv - sw) * (sv + sw) = d := by nlinarith [hsv_sq, hsw_sq]
    have hden_pos : 0 < sw * sv * (sv + sw) := by positivity
    have hle_sv : sw ≤ sv := Real.sqrt_le_sqrt (by linarith)
    have hden_le : sw * sv * (sv + sw) ≤ 2 * (w + d) * sv := by
      have h1 : sw * sv ≤ w + d := by
        nlinarith [hsv_sq, mul_le_mul_of_nonneg_right hle_sv hsv.le]
      nlinarith
    have hdiv := div_le_div_of_nonneg_left hlog2.le hden_pos hden_le
    have hid : d / (sw * sv * (sv + sw)) = 1 / sw - 1 / sv := by
      have hs_ne : sv + sw ≠ 0 := (add_pos hsv hsw).ne'
      rw [← hd_eq]; field_simp [hsw.ne', hsv.ne', hs_ne]
    linarith
  have hsv_ge1 : 1 ≤ sv := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
  have hden : 2 * (w + d) * sv ≤ 4 * d * (w + d) ^ 2 := by
    have h1 : sv ≤ w + d := by nlinarith [hsv_sq, hsv_ge1]
    have h2 : (2 : ℝ) ≤ 4 * d := by dsimp [d]; linarith
    calc 2 * (w + d) * sv ≤ 2 * (w + d) * (w + d) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 2 * (w + d) ^ 2 := by ring
      _ ≤ 4 * d * (w + d) ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
  have hstep : 1 / (w + d) ^ 2 ≤ (4 * d) / (2 * (w + d) * sv) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have heq4 : (4 * d) / (2 * (w + d) * sv) = 4 * (d / (2 * (w + d) * sv)) := by ring
  linarith

private lemma twoLoop_oneStep_advance_core_iobs
    {c₁ c₂ C_pos β_k β'_eff : ℝ} {u B : ℕ → ℝ} (j m : ℕ)
    (hc₁ : 0 < c₁) (hc₂_pos : 0 < c₂) (hc₂_le : c₂ ≤ (1 / 2 : ℝ) * c₁ ^ 2)
    (hC_nn : 0 ≤ C_pos)
    (hu_step : ∀ n : ℕ, u (n + 1) = u n + Real.log 2)
    (hu_ge2 : ∀ n : ℕ, 2 ≤ u n)
    (hB_ge : ∀ n : ℕ, c₁ * u n ≤ B n)
    (hBj_le_Bm : B j ≤ B m)
    (href_j :
      |B (j + 1) - B j - c₁ * Real.log 2 - c₂ / B (j + 1)| ≤
        4 * c₁ * (1 / Real.sqrt (u j) - 1 / Real.sqrt (u (j + 1))))
    (hcap : (8 * c₁ + 16 * C_pos / c₁ ^ 2) / Real.sqrt (u 0) ≤ (1 / 4 : ℝ) * c₁)
    (hprev :
      |β_k - B (j + 1)| ≤
        (8 * c₁ + 16 * C_pos / c₁ ^ 2) *
          (1 / Real.sqrt (u (j + 1)) - 1 / Real.sqrt (u m)))
    (hstep :
      |β'_eff - (β_k - c₁ * Real.log 2 - c₂ / β_k)| ≤ C_pos / β_k ^ 2) :
    let M_err : ℝ := 8 * c₁ + 16 * C_pos / c₁ ^ 2
    |β'_eff - B j| ≤ M_err * (1 / Real.sqrt (u j) - 1 / Real.sqrt (u m)) ∧
    0 ≤ β'_eff ∧
    β'_eff ≤ B m + c₁ := by
  intro M_err
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hM_nn : 0 ≤ M_err := by dsimp [M_err]; positivity
  have hu0_le : ∀ n : ℕ, u 0 ≤ u n := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih => rw [hu_step n]; linarith
  have hinv_le : ∀ n : ℕ,
      1 / Real.sqrt (u n) - 1 / Real.sqrt (u m) ≤ 1 / Real.sqrt (u 0) := fun n ↦ by
    have h1 : 1 / Real.sqrt (u n) ≤ 1 / Real.sqrt (u 0) :=
      one_div_le_one_div_of_le (Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_two (hu_ge2 0)))
        (Real.sqrt_le_sqrt (hu0_le n))
    have h2 : 0 ≤ 1 / Real.sqrt (u m) := by have := hu_ge2 m; positivity
    linarith
  have herr_qtr : |β_k - B (j + 1)| ≤ (1 / 4 : ℝ) * c₁ := by
    calc |β_k - B (j + 1)|
        ≤ M_err * (1 / Real.sqrt (u (j + 1)) - 1 / Real.sqrt (u m)) := hprev
      _ ≤ M_err * (1 / Real.sqrt (u 0)) := mul_le_mul_of_nonneg_left (hinv_le (j + 1)) hM_nn
      _ = M_err / Real.sqrt (u 0) := mul_one_div _ _
      _ ≤ (1 / 4 : ℝ) * c₁ := hcap
  have hBj1_ge2c : 2 * c₁ ≤ B (j + 1) := by
    have h1 : c₁ * 2 ≤ c₁ * u (j + 1) := mul_le_mul_of_nonneg_left (hu_ge2 (j + 1)) hc₁.le
    linarith [hB_ge (j + 1)]
  have hβ_half : (1 / 2 : ℝ) * B (j + 1) ≤ β_k := by
    linarith [hBj1_ge2c, (abs_le.mp herr_qtr).1]
  have huj1_pos : 0 < u (j + 1) := lt_of_lt_of_le zero_lt_two (hu_ge2 (j + 1))
  have hBj1_pos : 0 < B (j + 1) := lt_of_lt_of_le (mul_pos hc₁ huj1_pos) (hB_ge (j + 1))
  have hβ_cu : (1 / 2 : ℝ) * (c₁ * u (j + 1)) ≤ β_k :=
    (mul_le_mul_of_nonneg_left (hB_ge (j + 1)) (by norm_num)).trans hβ_half
  have hβ_pos : 0 < β_k := lt_of_lt_of_le (by positivity) hβ_cu
  have hr3_raw := inv_add_log2_sq_le_four_diff_iobs (hu_ge2 j)
  rw [← hu_step j] at hr3_raw
  let Δs : ℝ := 1 / Real.sqrt (u j) - 1 / Real.sqrt (u (j + 1))
  have hr3 : 1 / u (j + 1) ^ 2 ≤ 4 * Δs := hr3_raw
  have hlip : |c₂ * (1 / B (j + 1) - 1 / β_k)| ≤ 4 * c₁ * Δs := by
    have hdiff_eq : c₂ * (1 / B (j + 1) - 1 / β_k) =
        c₂ * (β_k - B (j + 1)) / (B (j + 1) * β_k) := by
      field_simp [hBj1_pos.ne', hβ_pos.ne']
    rw [hdiff_eq, abs_div, abs_mul, abs_of_pos hc₂_pos,
      abs_of_pos (mul_pos hBj1_pos hβ_pos)]
    have hden : (1 / 2 : ℝ) * (c₁ * u (j + 1)) ^ 2 ≤ B (j + 1) * β_k := by
      have hm := mul_le_mul (hB_ge (j + 1)) hβ_cu (by positivity) hBj1_pos.le
      linarith [show (c₁ * u (j + 1)) * ((1 / 2 : ℝ) * (c₁ * u (j + 1))) =
        (1 / 2 : ℝ) * (c₁ * u (j + 1)) ^ 2 by ring]
    have hnum : c₂ * |β_k - B (j + 1)| ≤ (1 / 2 : ℝ) * c₁ ^ 3 := by
      have herr_c1 : |β_k - B (j + 1)| ≤ c₁ := by linarith
      calc c₂ * |β_k - B (j + 1)| ≤ ((1 / 2 : ℝ) * c₁ ^ 2) * c₁ :=
            mul_le_mul hc₂_le herr_c1 (abs_nonneg _) (by positivity)
        _ = (1 / 2 : ℝ) * c₁ ^ 3 := by ring
    have hs1 : c₂ * |β_k - B (j + 1)| / (B (j + 1) * β_k) ≤
        ((1 / 2 : ℝ) * c₁ ^ 3) / ((1 / 2 : ℝ) * (c₁ * u (j + 1)) ^ 2) :=
      (div_le_div_of_nonneg_right hnum (by positivity)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
    have hsimp : ((1 / 2 : ℝ) * c₁ ^ 3) / ((1 / 2 : ℝ) * (c₁ * u (j + 1)) ^ 2) =
        c₁ * (1 / u (j + 1) ^ 2) := by field_simp [hc₁.ne', huj1_pos.ne']
    rw [hsimp] at hs1
    exact hs1.trans ((mul_le_mul_of_nonneg_left hr3 hc₁.le).trans_eq (by ring))
  have hrem_bd : C_pos / β_k ^ 2 ≤ (16 * C_pos / c₁ ^ 2) * Δs := by
    have hsq : (1 / 4 : ℝ) * (c₁ * u (j + 1)) ^ 2 ≤ β_k ^ 2 := by
      have hp := pow_le_pow_left₀ (by positivity) hβ_cu 2
      linarith [show ((1 / 2 : ℝ) * (c₁ * u (j + 1))) ^ 2 =
        (1 / 4 : ℝ) * (c₁ * u (j + 1)) ^ 2 by ring]
    have hs1 : C_pos / β_k ^ 2 ≤ C_pos / ((1 / 4 : ℝ) * (c₁ * u (j + 1)) ^ 2) :=
      div_le_div_of_nonneg_left hC_nn (by positivity) hsq
    have hsimp : C_pos / ((1 / 4 : ℝ) * (c₁ * u (j + 1)) ^ 2) =
        (4 * C_pos / c₁ ^ 2) * (1 / u (j + 1) ^ 2) := by field_simp [hc₁.ne', huj1_pos.ne']
    rw [hsimp] at hs1
    exact hs1.trans ((mul_le_mul_of_nonneg_left hr3 (by positivity)).trans_eq (by ring))
  let r_step := β'_eff - (β_k - c₁ * Real.log 2 - c₂ / β_k)
  let δ_ref := B (j + 1) - B j - c₁ * Real.log 2 - c₂ / B (j + 1)
  have hdecomp : β'_eff - B j =
      (β_k - B (j + 1)) + c₂ * (1 / B (j + 1) - 1 / β_k) + r_step + δ_ref := by
    dsimp [r_step, δ_ref]; ring
  have htri : |β'_eff - B j| ≤
      |β_k - B (j + 1)| + |c₂ * (1 / B (j + 1) - 1 / β_k)| + |r_step| + |δ_ref| := by
    rw [hdecomp]
    linarith [abs_add_le ((β_k - B (j + 1)) + c₂ * (1 / B (j + 1) - 1 / β_k) + r_step) δ_ref,
      abs_add_le ((β_k - B (j + 1)) + c₂ * (1 / B (j + 1) - 1 / β_k)) r_step,
      abs_add_le (β_k - B (j + 1)) (c₂ * (1 / B (j + 1) - 1 / β_k))]
  have hmain : |β'_eff - B j| ≤ M_err * (1 / Real.sqrt (u j) - 1 / Real.sqrt (u m)) := by
    calc |β'_eff - B j|
        ≤ |β_k - B (j + 1)| + M_err * Δs := by
          dsimp [M_err]; linarith [htri, hlip, hstep, hrem_bd, href_j]
      _ ≤ M_err * (1 / Real.sqrt (u (j + 1)) - 1 / Real.sqrt (u m)) + M_err * Δs := by
          linarith [hprev]
      _ = M_err * (1 / Real.sqrt (u j) - 1 / Real.sqrt (u m)) := by
          dsimp [Δs]; ring
  have herr'_qtr : |β'_eff - B j| ≤ (1 / 4 : ℝ) * c₁ := by
    calc |β'_eff - B j|
        ≤ M_err * (1 / Real.sqrt (u j) - 1 / Real.sqrt (u m)) := hmain
      _ ≤ M_err * (1 / Real.sqrt (u 0)) := mul_le_mul_of_nonneg_left (hinv_le j) hM_nn
      _ = M_err / Real.sqrt (u 0) := mul_one_div _ _
      _ ≤ (1 / 4 : ℝ) * c₁ := hcap
  have hBj_ge2c : 2 * c₁ ≤ B j := by
    have h1 : c₁ * 2 ≤ c₁ * u j := mul_le_mul_of_nonneg_left (hu_ge2 j) hc₁.le
    linarith [hB_ge j]
  exact ⟨hmain, by linarith [(abs_le.mp herr'_qtr).1, hBj_ge2c],
    by linarith [(abs_le.mp herr'_qtr).2, hBj_le_Bm]⟩

set_option maxHeartbeats 1600000 in
-- one long weld: the default budget of heartbeats ends inside its proof
/-- **`IOBS3b` (`iterated_banachPolymer_twoLoop_from_bareWilson`):**
    Iterates `IOBS2e` (`banachPolymerTower_reblock_contraction_step`) for `k = 0, …, m` starting
    from bare `wilsonBoltzmann4D` (`IOBS2d`) at `faithfulTwoLoopBetaSchedule F β_sc₀ (fun _ ↦ 0) m`
    with Kotecký–Preiss polymer source `C_kp * exp(-c_lf * W.β_eff)`, landing at `j = 0` (`M₀`)
    inside `[faithfulTwoLoopTargetCenter F β_sc₀ - c₁ / 2, faithfulTwoLoopTargetCenter F β_sc₀ +
    c₁ / 2]` with **volume-independent** `sitePolymerNorm ≤ 2 * C_kp * exp(-(c_lf / 2) * β_sc₀)`
    and `η_l1 m ≤ 1 / 5120`! -/
theorem iterated_banachPolymer_twoLoop_from_bareWilson
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (M₀ : ℕ) [NeZero M₀]
    {δ a₀ B_Φ C_rect κ B_banach : ℝ}
    {ρ_r C_r1 ρ_p C_p1 C_p2 C_rem α_0 A_2 A_0 c_lf C_kp β_uv_min β_sc₀ : ℝ}
    (ha₀ : 0 < a₀) (hκ : 0 < κ) (hB_ban : 0 ≤ B_banach)
    (h4_le : 4 ≤ (κ / 2) * (M₀ : ℝ))
    (hBΦ_pos : 0 < B_Φ) (hCr_pos : 0 < C_rect)
    (hρr_nn : 0 ≤ ρ_r) (hρr_lt1 : ρ_r < 1) (hCr1_nn : 0 ≤ C_r1)
    (hρp_nn : 0 ≤ ρ_p) (hρp_lt1 : ρ_p < 1) (hCp1_nn : 0 ≤ C_p1) (hCp2_nn : 0 ≤ C_p2)
    (hα : 0 < α_0) (hA2 : 0 ≤ A_2) (hA0 : 0 ≤ A_0)
    (hc_lf : 0 < c_lf) (hC_kp : 0 ≤ C_kp)
    (hβ0 : 2 * faithfulOneLoopSlope F ≤ β_sc₀)
    (huv : β_uv_min ≤ (1 / 2 : ℝ) * β_sc₀)
    (hcap :
      (8 * faithfulOneLoopSlope F + 16 * max C_rem 0 / (faithfulOneLoopSlope F) ^ 2) /
          Real.sqrt (β_sc₀ / faithfulOneLoopSlope F) ≤
        (1 / 4 : ℝ) * faithfulOneLoopSlope F)
    (hrect_cap : C_r1 / ((1 / 2 : ℝ) * β_sc₀) ≤ (1 - ρ_r) * C_rect)
    (hpatch_cap : C_p1 / ((1 / 2 : ℝ) * β_sc₀) + C_p2 / ((1 / 2 : ℝ) * β_sc₀) ^ 2 ≤
      (1 - ρ_p) * B_Φ)
    (hl1_cap :
      A_2 * (4 / β_sc₀ ^ 2 + 4 / (faithfulOneLoopShift2 F * β_sc₀)) +
        A_0 * Real.exp (-(α_0 / 2) * β_sc₀) /
          (1 - Real.exp (-(α_0 * faithfulOneLoopShift2 F / 2))) ≤ 1 / 12000)
    (hstep_rg : ∀ {β_top B_poly η_w η_l1 : ℝ}
      (W : BanachPolymerGradedTower G d F B_Φ B_poly 0 β_top C_rect η_w η_l1 M₀),
      β_uv_min < W.β_eff →
      Nonempty (BanachPolymerSingleStepWitness G F M₀ δ a₀ B_Φ B_poly 0 β_top C_rect η_w η_l1
        κ B_banach ρ_r C_r1 ρ_p C_p1 C_p2 C_rem α_0 A_2 A_0 c_lf C_kp W)) :
    let c₁ := faithfulOneLoopSlope F
    let β_center := faithfulTwoLoopTargetCenter F β_sc₀
    let B_poly := 2 * C_kp * Real.exp (-(c_lf / 2) * β_sc₀)
    ∃ (T_exit : ℕ → BanachPolymerExitTheory G d F B_Φ B_poly M₀)
      (η_w η_l1 : ℕ → ℝ),
      (∀ m : ℕ, (T_exit m).base.β_bare = faithfulTwoLoopBetaSchedule F β_sc₀ (fun _ ↦ 0) m) ∧
      (∀ m : ℕ, (T_exit m).base.sharpnesses.length = m) ∧
      (∀ m : ℕ, η_w m ≤ 8 * (M₀ : ℝ) ^ 4 * B_banach * Real.exp (-(κ / 2) * (M₀ : ℝ))) ∧
      (∀ m : ℕ, η_l1 m ≤ 1 / 5120) ∧
      (∀ m : ℕ,
        InBanachPolymerGradedTube G F B_Φ B_poly (β_center - (1 / 2 : ℝ) * c₁)
          (β_center + (1 / 2 : ℝ) * c₁) C_rect (η_w m) (η_l1 m) (T_exit m)) := by
  intro c₁ β_center B_poly
  have hc₁ : 0 < c₁ := by dsimp [c₁]; unfold faithfulOneLoopSlope; have := F.hc_R_pos; positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hshift_pos : 0 < faithfulOneLoopShift2 F := mul_pos hc₁ hlog2
  have hβ0_pos : 0 < β_sc₀ := by linarith
  have hhalf_pos : 0 < (1 / 2 : ℝ) * β_sc₀ := by linarith
  have hBp_nn : 0 ≤ B_poly := by dsimp [B_poly]; positivity
  let c₂ : ℝ := (51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2
  have hd_hi : Real.log 2 < 1 := by
    have ha : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
      linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
    have hp2 := pow_le_pow_left₀ (by norm_num) ha 2
    have he2 : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    rw [he2] at hp2
    exact (Real.log_lt_iff_lt_exp zero_lt_two).mpr (by linarith)
  have hc₂_pos : 0 < c₂ := by dsimp [c₂]; positivity
  have hc₂_le : c₂ ≤ (1 / 2 : ℝ) * c₁ ^ 2 := by
    dsimp [c₂]
    have m1 : (51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2 ≤ (51 / 121 : ℝ) * c₁ ^ 2 * 1 :=
      mul_le_mul_of_nonneg_left hd_hi.le (by positivity)
    exact m1.trans (by
      rw [mul_one]
      exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg c₁))
  let u : ℕ → ℝ := fun n ↦ β_sc₀ / c₁ + (n : ℝ) * Real.log 2
  let B : ℕ → ℝ := fun n ↦ faithfulTwoLoopBetaSchedule F β_sc₀ (fun _ ↦ 0) n
  let M_err : ℝ := 8 * c₁ + 16 * max C_rem 0 / c₁ ^ 2
  have hM_nn : 0 ≤ M_err := by dsimp [M_err]; positivity
  let η_w_ceil : ℝ := 8 * (M₀ : ℝ) ^ 4 * B_banach * Real.exp (-(κ / 2) * (M₀ : ℝ))
  have hηw_ceil_nn : 0 ≤ η_w_ceil := by dsimp [η_w_ceil]; positivity
  obtain ⟨href, _, _⟩ := faithfulTwoLoop_step_drift_telescope F hβ0 0
  have hu0_eq : u 0 = β_sc₀ / c₁ := by dsimp [u]; simp
  have hu_step : ∀ n : ℕ, u (n + 1) = u n + Real.log 2 := fun n ↦ by
    dsimp [u]; push_cast; ring
  have hu_ge2 : ∀ n : ℕ, 2 ≤ u n := fun n ↦ by
    dsimp [u]
    have h0 : 2 ≤ β_sc₀ / c₁ := (le_div_iff₀ hc₁).mpr hβ0
    have hn : 0 ≤ (n : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg n) hlog2.le
    linarith
  have hB_ge_cu : ∀ n : ℕ, c₁ * u n ≤ B n := fun n ↦ by
    dsimp [B, u]
    unfold faithfulTwoLoopBetaSchedule
    dsimp only
    have hln : 0 < Real.log (β_sc₀ / c₁ + (n : ℝ) * Real.log 2) :=
      Real.log_pos (lt_of_lt_of_le one_lt_two (hu_ge2 n))
    have h2 : 0 ≤ c₁ * (51 / 121 : ℝ) * Real.log (β_sc₀ / c₁ + (n : ℝ) * Real.log 2) :=
      mul_nonneg (mul_nonneg hc₁.le (by norm_num)) hln.le
    have h1 : c₁ * (β_sc₀ / c₁ + (n : ℝ) * Real.log 2) =
        β_sc₀ + (n : ℝ) * (c₁ * Real.log 2) := by
      rw [mul_add, mul_div_cancel₀ _ hc₁.ne', mul_left_comm]
    linarith
  have hB_ge : ∀ n : ℕ, β_sc₀ + (n : ℝ) * faithfulOneLoopShift2 F ≤ B n := fun n ↦ by
    have h1 := hB_ge_cu n
    have h2 : c₁ * u n = β_sc₀ + (n : ℝ) * faithfulOneLoopShift2 F := by
      dsimp [u]; unfold faithfulOneLoopShift2
      rw [mul_add, mul_div_cancel₀ _ hc₁.ne']; ring
    linarith
  have hB_mono : ∀ {j m : ℕ}, j ≤ m → B j ≤ B m := fun {j m} hjm ↦ by
    dsimp [B]
    unfold faithfulTwoLoopBetaSchedule
    dsimp only
    have hj_le_m : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast hjm
    have h1 : (j : ℝ) * (c₁ * Real.log 2) ≤ (m : ℝ) * (c₁ * Real.log 2) :=
      mul_le_mul_of_nonneg_right hj_le_m (by positivity)
    have huj_pos : 0 < β_sc₀ / c₁ + (j : ℝ) * Real.log 2 := lt_of_lt_of_le zero_lt_two (hu_ge2 j)
    have hln_le : Real.log (β_sc₀ / c₁ + (j : ℝ) * Real.log 2) ≤
        Real.log (β_sc₀ / c₁ + (m : ℝ) * Real.log 2) :=
      Real.log_le_log huj_pos (by
        have := mul_le_mul_of_nonneg_right hj_le_m hlog2.le; linarith)
    have h2 : c₁ * (51 / 121 : ℝ) * Real.log (β_sc₀ / c₁ + (j : ℝ) * Real.log 2) ≤
        c₁ * (51 / 121 : ℝ) * Real.log (β_sc₀ / c₁ + (m : ℝ) * Real.log 2) :=
      mul_le_mul_of_nonneg_left hln_le (by positivity)
    linarith
  have hcap_u0 : (8 * c₁ + 16 * max C_rem 0 / c₁ ^ 2) / Real.sqrt (u 0) ≤ (1 / 4 : ℝ) * c₁ := by
    rwa [hu0_eq]
  have hex_m : ∀ m : ℕ,
      ∃ (T_m : BanachPolymerExitTheory G d F B_Φ B_poly M₀) (ηw_m ηl1_m : ℝ),
        T_m.base.β_bare = B m ∧
        T_m.base.sharpnesses.length = m ∧
        ηw_m ≤ η_w_ceil ∧
        ηl1_m ≤ 1 / 5120 ∧
        InBanachPolymerGradedTube G F B_Φ B_poly (β_center - (1 / 2 : ℝ) * c₁)
          (β_center + (1 / 2 : ℝ) * c₁) C_rect ηw_m ηl1_m T_m := fun m ↦ by
    let β_bare := B m
    let B_top := β_bare + c₁
    have hβ_bare_ge : β_sc₀ ≤ β_bare := by
      have h := hB_ge m
      have hn : 0 ≤ (m : ℝ) * faithfulOneLoopShift2 F :=
        mul_nonneg (Nat.cast_nonneg m) hshift_pos.le
      dsimp [β_bare]; linarith
    have hβ_bare_nn : 0 ≤ β_bare := by linarith
    have hbare_le_top : β_bare ≤ B_top := by dsimp [B_top]; linarith
    obtain ⟨W₀, hW₀b, hW₀sh, hW₀eff, _, _⟩ :=
      banachPolymerTower_bareWilson_base G F M₀ hBΦ_pos.le hBp_nn hCr_pos.le
        hβ_bare_nn hβ_bare_nn hbare_le_top
    have hind : ∀ k ≤ m,
        ∃ (βseq : ℕ → ℝ) (ηseq : ℕ → ℝ) (η_w η_l : ℝ)
          (W : BanachPolymerGradedTower G d F B_Φ B_poly 0 B_top C_rect η_w η_l M₀),
          η_l = ηseq k ∧
          ηseq 0 = 0 ∧
          (∀ s ≤ k, 0 ≤ ηseq s) ∧
          (∀ s < k,
            (1 / 2 : ℝ) * B (m - s) ≤ βseq s ∧
            ηseq (s + 1) ≤ ηseq s +
              (A_2 / (βseq s) ^ 2 + A_0 * Real.exp (-α_0 * βseq s)) +
              2 * ηseq s * (A_2 / (βseq s) ^ 2 + A_0 * Real.exp (-α_0 * βseq s))) ∧
          W.β_bare = β_bare ∧
          W.sharpnesses.length = k ∧
          W.β_eff = βseq k ∧
          η_w ≤ η_w_ceil ∧
          |βseq k - B (m - k)| ≤ M_err * (1 / Real.sqrt (u (m - k)) - 1 / Real.sqrt (u m)) := by
      intro k
      induction k with
      | zero =>
        intro _
        exact ⟨fun _ ↦ β_bare, fun _ ↦ 0, 0, 0, W₀, rfl, rfl, fun _ _ ↦ le_rfl,
          fun _ hs ↦ absurd hs (Nat.not_lt_zero _), hW₀b, by rw [hW₀sh]; rfl, hW₀eff,
          hηw_ceil_nn, by dsimp [β_bare]; simp⟩
      | succ k ih =>
        intro hk1
        have hkm : k < m := Nat.lt_of_succ_le hk1
        obtain ⟨βseq, ηseq, η_w, η_l, W, hηl, hη0, hη_nn, hhist, hWb, hWlen, hWeff, _, hprev⟩ :=
          ih hkm.le
        subst hηl
        set j := m - (k + 1)
        have hjm : j < m := by dsimp [j]; omega
        have hmk : m - k = j + 1 := by dsimp [j]; omega
        rw [hmk] at hprev
        have hu0_le : u 0 ≤ u (j + 1) := by
          dsimp [u]
          have : 0 ≤ ((j + 1 : ℕ) : ℝ) * Real.log 2 := by positivity
          linarith
        have hinv_j1 : 1 / Real.sqrt (u (j + 1)) - 1 / Real.sqrt (u m) ≤
            1 / Real.sqrt (u 0) := by
          have h1 : 1 / Real.sqrt (u (j + 1)) ≤ 1 / Real.sqrt (u 0) :=
            one_div_le_one_div_of_le (Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_two (hu_ge2 0)))
              (Real.sqrt_le_sqrt hu0_le)
          have h2 : 0 ≤ 1 / Real.sqrt (u m) := by have := hu_ge2 m; positivity
          linarith
        have herr_qtr : |βseq k - B (j + 1)| ≤ (1 / 4 : ℝ) * c₁ := by
          calc |βseq k - B (j + 1)|
              ≤ M_err * (1 / Real.sqrt (u (j + 1)) - 1 / Real.sqrt (u m)) := hprev
            _ ≤ M_err * (1 / Real.sqrt (u 0)) := mul_le_mul_of_nonneg_left hinv_j1 hM_nn
            _ = M_err / Real.sqrt (u 0) := mul_one_div _ _
            _ ≤ (1 / 4 : ℝ) * c₁ := hcap_u0
        have hBj1_gt : β_sc₀ + faithfulOneLoopShift2 F ≤ B (j + 1) := by
          have h := hB_ge (j + 1)
          have hj_ge1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
          have hm1 := mul_le_mul_of_nonneg_right hj_ge1 hshift_pos.le
          linarith
        have hBj1_ge2c : 2 * c₁ ≤ B (j + 1) := by linarith
        have hβk_half : (1 / 2 : ℝ) * B (j + 1) ≤ βseq k := by
          linarith [hBj1_ge2c, (abs_le.mp herr_qtr).1]
        have hhot_half : (1 / 2 : ℝ) * β_sc₀ < W.β_eff := by
          rw [hWeff]; linarith [hBj1_gt, hβk_half, hshift_pos]
        have hhot_uv : β_uv_min < W.β_eff := lt_of_le_of_lt huv hhot_half
        obtain ⟨S⟩ := hstep_rg W hhot_uv
        have hdrift_max : |S.β'_eff - (βseq k - c₁ * Real.log 2 - c₂ / βseq k)| ≤
            max C_rem 0 / (βseq k) ^ 2 := by
          rw [← hWeff]
          exact S.hβ_drift.trans
            (div_le_div_of_nonneg_right (le_max_left C_rem 0) (sq_nonneg W.β_eff))
        obtain ⟨hnext_drift, hβ'_nn, hβ'_top⟩ :=
          twoLoop_oneStep_advance_core_iobs j m hc₁ hc₂_pos hc₂_le (le_max_right C_rem 0)
            hu_step hu_ge2 hB_ge_cu (hB_mono hjm.le) (href j) hcap_u0 hprev hdrift_max
        let δ_k : ℝ := A_2 / W.β_eff ^ 2 + A_0 * Real.exp (-α_0 * W.β_eff)
        have hδ_nn : 0 ≤ δ_k := by dsimp [δ_k]; positivity
        let δ_kp : ℝ := C_kp * Real.exp (-c_lf * W.β_eff)
        have hδ_kp_le : δ_kp ≤ B_poly := by
          dsimp [δ_kp, B_poly]
          have hexp_le : Real.exp (-c_lf * W.β_eff) ≤ Real.exp (-(c_lf / 2) * β_sc₀) :=
            Real.exp_le_exp.mpr (by nlinarith)
          have h1 : C_kp * Real.exp (-c_lf * W.β_eff) ≤
              C_kp * Real.exp (-(c_lf / 2) * β_sc₀) :=
            mul_le_mul_of_nonneg_left hexp_le hC_kp
          have hnn : 0 ≤ C_kp * Real.exp (-(c_lf / 2) * β_sc₀) := by positivity
          linarith
        obtain ⟨_, _, _, _, W', hW'b, hW'sh, hW'eff, _, _⟩ :=
          banachPolymerTower_reblock_contraction_step G F M₀
            ha₀ hκ hB_ban h4_le hhalf_pos hCr_pos.le hBΦ_pos.le hBp_nn
            hρr_nn hρr_lt1 hCr1_nn hρp_nn hρp_lt1 hCp1_nn hCp2_nn
            W hhot_half S.hz_cell hδ_nn hδ_kp_le hβ'_nn hβ'_top S.hrect_step hrect_cap
            S.Φ_reblock S.hreb_cont S.hreb_gi S.hreb_bd
            S.w_cube S.k_cube S.hw_cont S.hw_gi S.hw_bd S.hk_new hpatch_cap
            S.hNf_h S.hNf_f S.W_tot_h S.K_tot_h S.W_tot_f S.K_tot_f
            S.hWt_h_cont S.hWt_f_cont S.hWKt_h S.hWKt_f S.hKt_h_norm S.hKt_f_norm
            S.R'_true_h S.R'_true_f S.hRt'_h_cont S.hRt'_f_cont S.hRt'_h_ct S.hRt'_f_ct
            S.hsmall_h S.hsmall_f S.hmayer_h_l1 S.hmayer_f_l1
        let βseq' : ℕ → ℝ := fun n ↦ if n ≤ k then βseq n else S.β'_eff
        let η_next : ℝ := ηseq k + δ_k + 2 * ηseq k * δ_k
        let ηseq' : ℕ → ℝ := fun n ↦ if n ≤ k then ηseq n else η_next
        have hη'0 : ηseq' 0 = 0 := by simp [ηseq', hη0]
        have hη'_k1 : ηseq' (k + 1) = η_next := by
          dsimp [ηseq']; rw [ite_eq_right (by omega)]
        have hβ'_k1 : βseq' (k + 1) = S.β'_eff := by
          dsimp [βseq']; rw [ite_eq_right (by omega)]
        have hη_next_nn : 0 ≤ η_next := by
          dsimp [η_next]; have := hη_nn k le_rfl; positivity
        have hη'_nn : ∀ s ≤ k + 1, 0 ≤ ηseq' s := fun s hs ↦ by
          dsimp [ηseq']
          split_ifs with hle
          · exact hη_nn s hle
          · exact hη_next_nn
        have hhist' : ∀ s < k + 1,
            (1 / 2 : ℝ) * B (m - s) ≤ βseq' s ∧
            ηseq' (s + 1) ≤ ηseq' s +
              (A_2 / (βseq' s) ^ 2 + A_0 * Real.exp (-α_0 * βseq' s)) +
              2 * ηseq' s * (A_2 / (βseq' s) ^ 2 + A_0 * Real.exp (-α_0 * βseq' s)) := by
          intro s hs
          rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | hsk
          · have h1 : s ≤ k := hlt.le
            have h2 : s + 1 ≤ k := hlt
            have hs_old := hhist s hlt
            simp only [βseq', ηseq', ite_eq_left h1, ite_eq_left h2]
            exact hs_old
          · rw [hsk]
            have hk_le : k ≤ k := le_rfl
            have hβk : βseq' k = βseq k := by dsimp [βseq']; rw [ite_eq_left hk_le]
            have hηk : ηseq' k = ηseq k := by dsimp [ηseq']; rw [ite_eq_left hk_le]
            have hδ_eq : δ_k = A_2 / (βseq k) ^ 2 + A_0 * Real.exp (-α_0 * βseq k) := by
              dsimp [δ_k]; rw [hWeff]
            rw [hη'_k1, hβk, hηk]
            refine ⟨by rw [hmk]; exact hβk_half, le_of_eq ?_⟩
            dsimp only [η_next]
            rw [hδ_eq]
        have hW'len : W'.sharpnesses.length = k + 1 := by
          rw [hW'sh, List.length_append, hWlen]; rfl
        have hη_cast : ηseq k + δ_k + 2 * ηseq k * δ_k = ηseq' (k + 1) := hη'_k1.symm
        refine ⟨βseq', ηseq', η_w_ceil, _, W', hη_cast, hη'0, hη'_nn, hhist', hW'b.trans hWb,
          hW'len, ?_, le_rfl, ?_⟩
        · rw [hβ'_k1]; exact hW'eff
        · rw [hβ'_k1]; exact hnext_drift
    obtain ⟨βseq, ηseq, η_w, η_l, W_m, hηl, hη0, _, hhist, hWmb, hWmlen, hWmeff, hηw_bd,
      hm_drift⟩ := hind m le_rfl
    subst hηl
    simp only [Nat.sub_self] at hm_drift
    have hcenter_eq : B 0 = β_center := rfl
    rw [hcenter_eq] at hm_drift
    have hm_qtr : |βseq m - β_center| ≤ (1 / 4 : ℝ) * c₁ := by
      have hum_nn : 0 ≤ 1 / Real.sqrt (u m) := by positivity
      calc |βseq m - β_center|
          ≤ M_err * (1 / Real.sqrt (u 0) - 1 / Real.sqrt (u m)) := hm_drift
        _ ≤ M_err * (1 / Real.sqrt (u 0)) := mul_le_mul_of_nonneg_left (by linarith) hM_nn
        _ = M_err / Real.sqrt (u 0) := mul_one_div _ _
        _ ≤ (1 / 4 : ℝ) * c₁ := hcap_u0
    have hlo_m : β_center - (1 / 2 : ℝ) * c₁ ≤ W_m.β_eff := by
      linarith [(abs_le.mp hm_qtr).1, hc₁]
    have hhi_m : W_m.β_eff ≤ β_center + (1 / 2 : ℝ) * c₁ := by
      linarith [(abs_le.mp hm_qtr).2, hc₁]
    let δseq : ℕ → ℝ := fun s ↦ A_2 / (βseq s) ^ 2 + A_0 * Real.exp (-α_0 * βseq s)
    have hδ_nn_all : ∀ s < m, 0 ≤ δseq s := fun s _ ↦ by dsimp [δseq]; positivity
    have hsum_δ_le : (∑ s ∈ Finset.range m, δseq s) ≤ 1 / 12000 :=
      (twoLoop_schedule_tube_sum_invSq_and_exp_le F hβ0 hα hA2 hA0 m βseq
        (fun s hs ↦ (hhist s hs).1)).trans hl1_cap
    have hηm_le : ηseq m ≤ 1 / 5120 :=
      (nonlinear_l1_step_gronwall_le ηseq δseq m hη0 hδ_nn_all
        (fun s hs ↦ (hhist s hs).2)).2.2 hsum_δ_le
    let T₀ : BanachPolymerExitTheory G d F B_Φ B_poly (2 ^ 0 * M₀) := W_m.level 0
    have hT₀_tb : InBanachPolymerGradedTube G F B_Φ B_poly
        (β_center - (1 / 2 : ℝ) * c₁) (β_center + (1 / 2 : ℝ) * c₁)
        C_rect η_w (ηseq m) T₀ :=
      { hBΦ_nn := (W_m.htube 0).hBΦ_nn
        hBp_nn := (W_m.htube 0).hBp_nn
        hηw_nn := (W_m.htube 0).hηw_nn
        hηl1_nn := (W_m.htube 0).hηl1_nn
        hβ_lo := (W_m.heff_eq 0).symm ▸ hlo_m
        hβ_hi := (W_m.heff_eq 0).symm ▸ hhi_m
        hrect_bd := (W_m.htube 0).hrect_bd
        hΦ_bd := (W_m.htube 0).hΦ_bd
        hWK_h := (W_m.htube 0).hWK_h
        hWK_f := (W_m.htube 0).hWK_f
        hKp_h_norm := (W_m.htube 0).hKp_h_norm
        hKp_f_norm := (W_m.htube 0).hKp_f_norm
        hRt_h_bd := (W_m.htube 0).hRt_h_bd
        hRt_f_bd := (W_m.htube 0).hRt_f_bd
        hElf_h_l1 := (W_m.htube 0).hElf_h_l1
        hElf_f_l1 := (W_m.htube 0).hElf_f_l1 }
    have hpow0 : 2 ^ 0 * M₀ = M₀ := one_mul M₀
    have hcast_bp : ∀ {L : ℕ} [NeZero L] (hL : L = M₀)
        (T : BanachPolymerExitTheory G d F B_Φ B_poly L),
        T.base.β_bare = B m →
        T.base.sharpnesses.length = m →
        InBanachPolymerGradedTube G F B_Φ B_poly
          (β_center - (1 / 2 : ℝ) * c₁) (β_center + (1 / 2 : ℝ) * c₁)
          C_rect η_w (ηseq m) T →
        ∃ T_m : BanachPolymerExitTheory G d F B_Φ B_poly M₀,
          T_m.base.β_bare = B m ∧
          T_m.base.sharpnesses.length = m ∧
          InBanachPolymerGradedTube G F B_Φ B_poly
            (β_center - (1 / 2 : ℝ) * c₁) (β_center + (1 / 2 : ℝ) * c₁)
            C_rect η_w (ηseq m) T_m := by
      intro L _ hL T hb hlen htb
      subst hL
      exact ⟨T, hb, hlen, htb⟩
    obtain ⟨T_m, hTmb, hTmlen, hTm_tb⟩ := hcast_bp hpow0 T₀
      ((W_m.hbare_eq 0).trans hWmb)
      (by rw [W_m.hsharp_eq 0, hWmlen])
      hT₀_tb
    exact ⟨T_m, η_w, ηseq m, hTmb, hTmlen, hηw_bd, hηm_le, hTm_tb⟩
  exact ⟨fun m ↦ (hex_m m).choose,
    fun m ↦ (hex_m m).choose_spec.choose,
    fun m ↦ (hex_m m).choose_spec.choose_spec.choose,
    fun m ↦ (hex_m m).choose_spec.choose_spec.choose_spec.1,
    fun m ↦ (hex_m m).choose_spec.choose_spec.choose_spec.2.1,
    fun m ↦ (hex_m m).choose_spec.choose_spec.choose_spec.2.2.1,
    fun m ↦ (hex_m m).choose_spec.choose_spec.choose_spec.2.2.2.1,
    fun m ↦ (hex_m m).choose_spec.choose_spec.choose_spec.2.2.2.2⟩

end IOBS3

/-! ## Section 4 (`IOBS4`): Exit Absorption `8 * M₀ ^ 4 * B_poly` & Momentum-Summed `Form B` -/

section IOBS4

local instance instNeZeroBoxHalf_iobs4 (L : ℕ) [NeZero L] :
    ∀ μ : Fin 4, NeZero (boxHalf4D L μ) := fun μ ↦ by
  fin_cases μ
  · exact inferInstance
  · exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩
  · exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩
  · exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

local instance instNeZeroBoxFull_iobs4 (L : ℕ) [NeZero L] :
    ∀ μ : Fin 4, NeZero (boxFull4D L μ) := fun μ ↦ by
  fin_cases μ <;> exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

/-- **`IOBS4a` (`banachPolymer_exit_absorption_to_gradedBudget`):**
    At the exit scale `j = 0` (`L = M₀`), absorbing the intensive-norm polymer channel
    `∑ Γ, T.W_poly Γ` (`≤ 8 * M₀ ^ 4 * B_poly` on `boxHalf4D M₀`, `≤ 16 * M₀ ^ 4 * B_poly` on
    `boxFull4D M₀`) into `T.base.R_wrap` converts `InBanachPolymerGradedTube` directly into
    `GradedBudgetExitTube` (and `InGeneralRangeCoupledExitTube` when `η_tot ≤ 1 / 2560`,
    `η_l1 ≤ 1 / 5120`). -/
theorem banachPolymer_exit_absorption_to_gradedBudget
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (M₀ : ℕ) [NeZero M₀]
    {B_Φ B_poly β_lo β_hi C_rect η_wrap η_l1 η_tot : ℝ}
    (T : BanachPolymerExitTheory G d F B_Φ B_poly M₀)
    (htube : InBanachPolymerGradedTube G F B_Φ B_poly β_lo β_hi C_rect η_wrap η_l1 T)
    (habs : 8 * (M₀ : ℝ) ^ 4 * B_poly + η_wrap ≤ η_tot) :
    GradedBudgetExitTube G F 6 B_Φ β_lo β_hi C_rect η_tot η_l1 T.base ∧
    (η_tot ≤ 1 / 2560 → η_l1 ≤ 1 / 5120 →
      InGeneralRangeCoupledExitTube G F 6 B_Φ β_lo β_hi C_rect T.base) := by
  have hηt_nn : 0 ≤ η_tot := by
    have h1 : 0 ≤ 8 * (M₀ : ℝ) ^ 4 * B_poly :=
      mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg _) 4)) htube.hBp_nn
    linarith [htube.hηw_nn]
  have hgr : GradedBudgetExitTube G F 6 B_Φ β_lo β_hi C_rect η_tot η_l1 T.base :=
    { hr₀ := by norm_num
      hBΦ_nn := htube.hBΦ_nn
      hηw_nn := hηt_nn
      hηl1_nn := htube.hηl1_nn
      hβ_lo := htube.hβ_lo
      hβ_hi := htube.hβ_hi
      hrect_bd := htube.hrect_bd
      hΦ_bd := htube.hΦ_bd
      hRw_h_bd := fun U ↦ by
        rw [T.hR_split_h]
        have h1 : |∑ Γ, T.W_poly_h Γ U| ≤
            (Fintype.card (Site4D (boxHalf4D M₀)) : ℝ) * B_poly :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            ((Finset.sum_le_sum fun Γ _ ↦ htube.hWK_h Γ U).trans
              ((sum_abs_le_card_mul_sitePolymerNorm_iobs T.K_poly_h).trans
                (mul_le_mul_of_nonneg_left htube.hKp_h_norm (Nat.cast_nonneg _))))
        rw [(card_boxHalf_and_Full_eq_iobs M₀).1] at h1
        linarith [abs_add_le (∑ Γ, T.W_poly_h Γ U) (T.R_true_h U), htube.hRt_h_bd U]
      hRw_f_bd := fun V ↦ by
        rw [T.hR_split_f]
        have h1 : |∑ Γ, T.W_poly_f Γ V| ≤
            (Fintype.card (Site4D (boxFull4D M₀)) : ℝ) * B_poly :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            ((Finset.sum_le_sum fun Γ _ ↦ htube.hWK_f Γ V).trans
              ((sum_abs_le_card_mul_sitePolymerNorm_iobs T.K_poly_f).trans
                (mul_le_mul_of_nonneg_left htube.hKp_f_norm (Nat.cast_nonneg _))))
        rw [(card_boxHalf_and_Full_eq_iobs M₀).2] at h1
        linarith [abs_add_le (∑ Γ, T.W_poly_f Γ V) (T.R_true_f V), htube.hRt_f_bd V]
      hElf_h_l1 := htube.hElf_h_l1
      hElf_f_l1 := htube.hElf_f_l1 }
  exact ⟨hgr, fun hηw hηl1 ↦
    (bareWilson_and_gradedBudget_to_exitTube G F 6 (by norm_num)).2 M₀ T.base hgr hηw hηl1⟩

private lemma explicit_exitSide_heatBath_bound_iobs
    (d M₀ : ℕ) {B_Φ β_max C_rect γ₀ : ℝ}
    (hBΦ : 0 ≤ B_Φ) (hβ_max : 0 ≤ β_max) (hC_rect : 0 ≤ C_rect) (hγ₀ : 0 < γ₀)
    (hM_ge_K1 : Real.exp 1 + (6 : ℝ) * (6 * (d : ℝ) * β_max + 12 * (d : ℝ) * C_rect + B_Φ) ≤
      (M₀ : ℝ))
    (hM_ge_sq :
      (8 * max (500 * (6 : ℝ) * (4 * ((6 + 1 : ℕ) : ℝ) ^ 8))
        (1000 * (6 : ℝ) * (4 * ((6 + 1 : ℕ) : ℝ) ^ 8) / γ₀)) ^ 2 ≤ (M₀ : ℝ))
    {β_eff c_rect : ℝ} (hβ : |β_eff| ≤ β_max) (hcr : |c_rect| ≤ C_rect) :
    500 * ((6 : ℕ) : ℝ) * (4 * ((6 + 1 : ℕ) : ℝ) ^ 8) *
      Real.log (Real.exp 1 +
        ((6 : ℕ) : ℝ) * (6 * (d : ℝ) * |β_eff| + 12 * (d : ℝ) * |c_rect| + B_Φ) *
          (M₀ : ℝ) ^ 3) ≤ (M₀ : ℝ) ∧
    1000 * ((6 : ℕ) : ℝ) * (4 * ((6 + 1 : ℕ) : ℝ) ^ 8) *
      Real.log (Real.exp 1 +
        ((6 : ℕ) : ℝ) * (6 * (d : ℝ) * |β_eff| + 12 * (d : ℝ) * |c_rect| + B_Φ) *
          (M₀ : ℝ) ^ 3) / (M₀ : ℝ) ≤ γ₀ := by
  let Δ_6 : ℝ := 4 * ((6 + 1 : ℕ) : ℝ) ^ 8
  have hΔ_pos : 0 < Δ_6 := by dsimp [Δ_6]; positivity
  let C_coeff : ℝ := max (500 * (6 : ℝ) * Δ_6) (1000 * (6 : ℝ) * Δ_6 / γ₀)
  have hCc_pos : 0 < C_coeff := lt_max_of_lt_left (by positivity)
  let K_amp : ℝ := (6 : ℝ) * (6 * (d : ℝ) * β_max + 12 * (d : ℝ) * C_rect + B_Φ)
  have hK_nn : 0 ≤ K_amp := by dsimp [K_amp]; positivity
  have hM_ge1 : (1 : ℝ) ≤ (M₀ : ℝ) := by
    have he1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    linarith
  have hM_pos : (0 : ℝ) < (M₀ : ℝ) := by linarith
  set s := Real.sqrt (M₀ : ℝ)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hM_pos
  have hs_sq : s ^ 2 = (M₀ : ℝ) := Real.sq_sqrt hM_pos.le
  have h8C_le_s : 8 * C_coeff ≤ s := by
    have h1 := Real.sqrt_le_sqrt hM_ge_sq
    rwa [Real.sqrt_sq (by positivity : 0 ≤ 8 * C_coeff)] at h1
  have hK_cur_le : (6 : ℝ) * (6 * (d : ℝ) * |β_eff| + 12 * (d : ℝ) * |c_rect| + B_Φ) ≤ K_amp := by
    dsimp [K_amp]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    linarith [mul_le_mul_of_nonneg_left hβ (by positivity : (0 : ℝ) ≤ 6 * (d : ℝ)),
      mul_le_mul_of_nonneg_left hcr (by positivity : (0 : ℝ) ≤ 12 * (d : ℝ))]
  let Λ : ℝ := Real.exp 1 +
    ((6 : ℕ) : ℝ) * (6 * (d : ℝ) * |β_eff| + 12 * (d : ℝ) * |c_rect| + B_Φ) * (M₀ : ℝ) ^ 3
  have hΛ_pos : 0 < Λ := by
    dsimp only [Λ]
    have hnn : 0 ≤ ((6 : ℕ) : ℝ) * (6 * (d : ℝ) * |β_eff| + 12 * (d : ℝ) * |c_rect| + B_Φ) *
        (M₀ : ℝ) ^ 3 := by positivity
    linarith [Real.exp_pos 1]
  have hΛ_le_s8 : Λ ≤ s ^ 8 := by
    have hM3_ge1 : (1 : ℝ) ≤ (M₀ : ℝ) ^ 3 := one_le_pow₀ hM_ge1
    have h1 : Λ ≤ (Real.exp 1 + K_amp) * (M₀ : ℝ) ^ 3 := by
      dsimp only [Λ]
      have hK' : ((6 : ℕ) : ℝ) * (6 * (d : ℝ) * |β_eff| + 12 * (d : ℝ) * |c_rect| + B_Φ) ≤
          K_amp := by simpa using hK_cur_le
      have hm := mul_le_mul_of_nonneg_right hK' (by positivity : (0 : ℝ) ≤ (M₀ : ℝ) ^ 3)
      have he_le : Real.exp 1 ≤ Real.exp 1 * (M₀ : ℝ) ^ 3 :=
        le_mul_of_one_le_right (Real.exp_pos 1).le hM3_ge1
      linarith
    have h2 : (Real.exp 1 + K_amp) * (M₀ : ℝ) ^ 3 ≤ (M₀ : ℝ) ^ 4 := by
      calc (Real.exp 1 + K_amp) * (M₀ : ℝ) ^ 3
          ≤ (M₀ : ℝ) * (M₀ : ℝ) ^ 3 := mul_le_mul_of_nonneg_right hM_ge_K1 (by positivity)
        _ = (M₀ : ℝ) ^ 4 := by ring
    have hs8 : (M₀ : ℝ) ^ 4 = s ^ 8 := by
      calc (M₀ : ℝ) ^ 4 = (s ^ 2) ^ 4 := by rw [hs_sq]
        _ = s ^ 8 := by ring
    linarith
  have hlogΛ_le : Real.log Λ ≤ 8 * s := by
    have hl1 : Real.log Λ ≤ Real.log (s ^ 8) := Real.log_le_log hΛ_pos hΛ_le_s8
    rw [Real.log_pow] at hl1
    have hl2 : Real.log s ≤ s := (Real.log_le_sub_one_of_pos hs_pos).trans (by linarith)
    push_cast at hl1
    linarith
  have hlog_nn : 0 ≤ Real.log Λ := by
    have hΛ_ge1 : 1 ≤ Λ := by
      dsimp only [Λ]
      have hnn : 0 ≤ ((6 : ℕ) : ℝ) * (6 * (d : ℝ) * |β_eff| + 12 * (d : ℝ) * |c_rect| + B_Φ) *
          (M₀ : ℝ) ^ 3 := by positivity
      linarith [Real.add_one_le_exp (1 : ℝ)]
    exact Real.log_nonneg hΛ_ge1
  have hmain_Cc : C_coeff * Real.log Λ ≤ (M₀ : ℝ) := by
    calc C_coeff * Real.log Λ
        ≤ C_coeff * (8 * s) := mul_le_mul_of_nonneg_left hlogΛ_le hCc_pos.le
      _ = (8 * C_coeff) * s := by ring
      _ ≤ s * s := mul_le_mul_of_nonneg_right h8C_le_s hs_pos.le
      _ = (M₀ : ℝ) := by rw [← sq, hs_sq]
  refine ⟨?_, ?_⟩
  · have hc1 : 500 * ((6 : ℕ) : ℝ) * Δ_6 ≤ C_coeff := by
      rw [Nat.cast_ofNat]; exact le_max_left _ _
    exact (mul_le_mul_of_nonneg_right hc1 hlog_nn).trans hmain_Cc
  · rw [div_le_iff₀ hM_pos]
    have hc2 : 1000 * ((6 : ℕ) : ℝ) * Δ_6 / γ₀ ≤ C_coeff := by
      rw [Nat.cast_ofNat]; exact le_max_right _ _
    have hm := (mul_le_mul_of_nonneg_right hc2 hlog_nn).trans hmain_Cc
    have hm' := mul_le_mul_of_nonneg_right hm hγ₀.le
    have hlhs : (1000 * ((6 : ℕ) : ℝ) * Δ_6 / γ₀ * Real.log Λ) * γ₀ =
        1000 * ((6 : ℕ) : ℝ) * Δ_6 * Real.log Λ := by field_simp [hγ₀.ne']
    have hgoal : 1000 * ((6 : ℕ) : ℝ) * Δ_6 * Real.log Λ ≤ γ₀ * (M₀ : ℝ) :=
      hlhs.symm.le.trans (hm'.trans_eq (mul_comm _ _))
    exact hgoal

/-- **`IOBS4b` (`faithful_banachPolymer_formB_and_momentumCold_weld`):**
    Complete volume-independent Banach-polymer Layer-1A synthesis on `[SimplyConnectedSpace G_sc]`
    and `F_sc : FaithfulGaugeCarrier G_sc d_sc` (`Spin(4k)` reducible Dirac included, contrasted
    with `¬ SimplyConnectedSpace (SONGroup 3)`):
    - computes an explicit exit threshold `β_min` using `IFCF2c` AND `DWPR1b-1`
      (`quartic_mul_exp_neg_le_inv_side` at `α = c_lf / 2 > 0`) so that linear-in-`β_sc₀` growth of
      `M₀(β_sc₀)` is overwhelmed by `exp(-(c_lf / 2) * β_sc₀)`, guaranteeing
      `8 * M₀ ^ 4 * (2 * C_kp * exp(-(c_lf / 2) * β_sc₀)) ≤ 1 / 5120` AND
      `η_w ≤ 1 / 5120` (`total ≤ 1 / 2560`);
    - welds `IOBS1` (`boxMomentumRenyi2Cube_cold_one_and_six_species`, `10 ≤ M₀ * m_gap`),
      `IOBS3b`, `IOBS4a`, `EPFC4`, and `CubicColdBoxEquivalence4D` directly to
      `Layer1UnbContract.formB_faithful`, `∀ K, 6 * boxMomentumRenyi2Cube ((M₀ : ℝ) * m_gap) K <
      1 / 80`, and `UnboundedCold` for `swapDefect4D` and `cubicDefect`! -/
theorem faithful_banachPolymer_formB_and_momentumCold_weld
    (G_sc : Type*) [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc] [SimplyConnectedSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {δ a₀ B_Φ C_rect κ B_banach m_gap γ₀ : ℝ}
    {ρ_r C_r1 ρ_p C_p1 C_p2 C_rem α_0 A_2 A_0 c_lf C_kp β_uv_min : ℝ}
    (ha₀ : 0 < a₀) (hκ : 0 < κ) (hB_ban : 0 ≤ B_banach) (hm_gap : 0 < m_gap) (hγ₀ : 0 < γ₀)
    (hBΦ_pos : 0 < B_Φ) (hCr_pos : 0 < C_rect)
    (hρr_nn : 0 ≤ ρ_r) (hρr_lt1 : ρ_r < 1) (hCr1_nn : 0 ≤ C_r1)
    (hρp_nn : 0 ≤ ρ_p) (hρp_lt1 : ρ_p < 1) (hCp1_nn : 0 ≤ C_p1) (hCp2_nn : 0 ≤ C_p2)
    (hα : 0 < α_0) (hA2 : 0 ≤ A_2) (hA0 : 0 ≤ A_0)
    (hc_lf : 0 < c_lf) (hC_kp : 0 ≤ C_kp)
    (hstep_rg : ∀ (M₀ : ℕ) [NeZero M₀],
      48 ≤ M₀ →
      4 ≤ (κ / 2) * (M₀ : ℝ) →
      ∀ {β_top B_poly η_w η_l1 : ℝ}
        (W : BanachPolymerGradedTower G_sc d_sc F_sc B_Φ B_poly 0 β_top C_rect η_w η_l1 M₀),
        β_uv_min < W.β_eff →
        Nonempty (BanachPolymerSingleStepWitness G_sc F_sc M₀ δ a₀ B_Φ B_poly 0 β_top C_rect
          η_w η_l1 κ B_banach ρ_r C_r1 ρ_p C_p1 C_p2 C_rem α_0 A_2 A_0 c_lf C_kp W))
    (hexit_poinc : ∀ β_min : ℝ, 2 * faithfulOneLoopSlope F_sc ≤ β_min →
      ∃ β_sc₀ : ℝ,
        β_min ≤ β_sc₀ ∧
        ∀ (M₀ : ℕ) [NeZero M₀], 48 ≤ M₀ →
          ∀ {β_eff c_rect : ℝ},
            faithfulTwoLoopTargetCenter F_sc β_sc₀ - (1 / 2 : ℝ) * faithfulOneLoopSlope F_sc ≤
              β_eff →
            β_eff ≤
              faithfulTwoLoopTargetCenter F_sc β_sc₀ + (1 / 2 : ℝ) * faithfulOneLoopSlope F_sc →
            |c_rect| ≤ C_rect →
            ∀ {Φ : (PatchLinkIdx 6 → G_sc) → ℝ},
              Continuous Φ → IsPatchGaugeInvariant Φ → (∀ p, |Φ p| ≤ B_Φ) →
              (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
                ∀ {f : (Link4D (boxHalf4D M₀) → G_sc) → ℝ} {Kf : ℝ},
                  Measure.Obs f Kf → IsGaugeInvariantObs f →
                  γ₀ * gibbsVar (probHaar G_sc)
                      (dressedCutMidBoltzmann4D (N := boxHalf4D M₀) M₀ F_sc.wilsonPlaq
                        β_eff c_rect Φ τ u) f ≤
                    heatBathDirichlet (probHaar G_sc)
                      (dressedCutMidBoltzmann4D (N := boxHalf4D M₀) M₀ F_sc.wilsonPlaq
                        β_eff c_rect Φ τ u) f) ∧
              (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
                ∀ {f : (Link4D (boxFull4D M₀) → G_sc) → ℝ} {Kf : ℝ},
                  Measure.Obs f Kf → IsGaugeInvariantObs f →
                  γ₀ * gibbsVar (probHaar G_sc)
                      (dressedCutMidBoltzmann4D (N := boxFull4D M₀) M₀ F_sc.wilsonPlaq
                        β_eff c_rect Φ τ u) f ≤
                    heatBathDirichlet (probHaar G_sc)
                      (dressedCutMidBoltzmann4D (N := boxFull4D M₀) M₀ F_sc.wilsonPlaq
                        β_eff c_rect Φ τ u) f)) :
    ¬ SimplyConnectedSpace (SONGroup 3) ∧
    ∃ (ℓ_conf : ℝ) (_ : 0 < ℓ_conf) (M₀ : ℕ) (_ : NeZero M₀)
      (β_sc₀ : ℝ) (δβ_sc : ℕ → ℝ),
      10 ≤ (M₀ : ℝ) * m_gap ∧
      (∀ K : ℕ, 6 * boxMomentumRenyi2Cube ((M₀ : ℝ) * m_gap) K < 1 / 80) ∧
      2 * faithfulOneLoopSlope F_sc ≤ β_sc₀ ∧
      (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc m) ∧
      Tendsto δβ_sc atTop (𝓝 0) ∧
      (∀ m : ℕ,
        swapDefect4D G_sc F_sc.wilsonPlaq
          (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m)
          (dyadicConfBase M₀ m) ≤ 1 / 80 ∧
        cubicDefect G_sc F_sc.rep
          (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m)
          (8 * dyadicConfBase M₀ m) ≤ 1 / 120) ∧
      UnboundedCold (swapDefect4D G_sc F_sc.wilsonPlaq) ∧
      UnboundedCold (cubicDefect G_sc F_sc.rep) := by
  have hnot_so3 : ¬ SimplyConnectedSpace (SONGroup 3) :=
    so3_not_simplyConnectedSpace_and_guard_refusal.1
  have hc₁ : 0 < faithfulOneLoopSlope F_sc := by
    unfold faithfulOneLoopSlope; have := F_sc.hc_R_pos; positivity
  obtain ⟨β_min₀, hβmin₀_ge, hcaps₀⟩ :=
    exists_twoLoop_exitCoupling_for_drift_and_caps F_sc
      (C_r1 := C_r1) (C_p1 := C_p1) (C_rem := C_rem) (β_uv_min := β_uv_min)
      hBΦ_pos hCr_pos hρr_lt1 hρp_lt1 hCp2_nn hα hA2 hA0
  obtain ⟨M_wrap, hMw_pos, h4_Mw, hwrap_cap⟩ :=
    exists_dyadic_wrapping_side_threshold hκ hB_ban (by norm_num : (0 : ℝ) < 1 / 5120)
  let M_corr : ℕ := max 1 (Nat.ceil (10 / m_gap))
  have hMc_pos : 0 < M_corr := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  let Δ_6 : ℝ := 4 * ((6 + 1 : ℕ) : ℝ) ^ 8
  let C_coeff : ℝ := max (500 * (6 : ℝ) * Δ_6) (1000 * (6 : ℝ) * Δ_6 / γ₀)
  -- Linear upper bound `C_lin * β_sc₀` for `M₀(β_sc₀)` across all `β_sc₀ ≥ 1`!
  let C_const : ℝ := (M_corr : ℝ) + (M_wrap : ℝ) + 50 + Real.exp 1 + (8 * C_coeff) ^ 2 +
    72 * (d_sc : ℝ) * C_rect + 6 * B_Φ
  let C_lin : ℝ := C_const + 108 * (d_sc : ℝ)
  have hClin_pos : 0 < C_lin := by dsimp [C_lin, C_const, C_coeff, Δ_6]; positivity
  let α_lf : ℝ := c_lf / 2
  have hα_lf : 0 < α_lf := half_pos hc_lf
  let β_abs_req : ℝ := 5120 * (16 * C_kp * C_lin ^ 4 * (5 / α_lf) ^ 5) + 1
  let β_min : ℝ := max β_min₀ (max 1 β_abs_req)
  have hβmin_ge : 2 * faithfulOneLoopSlope F_sc ≤ β_min := hβmin₀_ge.trans (le_max_left _ _)
  obtain ⟨β_sc₀, hβ_ge, hwin_poinc⟩ := hexit_poinc β_min hβmin_ge
  have hβ_ge0 : β_min₀ ≤ β_sc₀ := (le_max_left _ _).trans hβ_ge
  have hβ_ge1 : (1 : ℝ) ≤ β_sc₀ := (le_max_left _ _).trans ((le_max_right _ _).trans hβ_ge)
  have hβ_ge_abs : β_abs_req ≤ β_sc₀ := (le_max_right _ _).trans ((le_max_right _ _).trans hβ_ge)
  have hβ_pos : 0 < β_sc₀ := by linarith
  obtain ⟨hβ0, huv, hcap, hrect_cap, hpatch_cap, hl1_cap⟩ := hcaps₀ hβ_ge0
  set β_floor := faithfulTwoLoopTargetCenter F_sc β_sc₀ - (1 / 2 : ℝ) * faithfulOneLoopSlope F_sc
  set β_target := faithfulTwoLoopTargetCenter F_sc β_sc₀ + (1 / 2 : ℝ) * faithfulOneLoopSlope F_sc
  have hβ_max_le : max (|β_floor|) (|β_target|) ≤ 3 * β_sc₀ := by
    have hlog_le : Real.log (β_sc₀ / faithfulOneLoopSlope F_sc) ≤
        β_sc₀ / faithfulOneLoopSlope F_sc :=
      (Real.log_le_sub_one_of_pos (div_pos hβ_pos hc₁)).trans (by linarith)
    have hlog_nn : 0 ≤ Real.log (β_sc₀ / faithfulOneLoopSlope F_sc) :=
      Real.log_nonneg (by
        have h2 : 2 ≤ β_sc₀ / faithfulOneLoopSlope F_sc := (le_div_iff₀ hc₁).mpr hβ0
        linarith)
    have hctr_hi : faithfulTwoLoopTargetCenter F_sc β_sc₀ ≤ 2 * β_sc₀ := by
      unfold faithfulTwoLoopTargetCenter faithfulTwoLoopBetaSchedule
      dsimp only
      simp only [Nat.cast_zero, zero_mul, add_zero]
      have hm1 : faithfulOneLoopSlope F_sc * (51 / 121 : ℝ) *
            Real.log (β_sc₀ / faithfulOneLoopSlope F_sc) ≤
          faithfulOneLoopSlope F_sc * (51 / 121 : ℝ) * (β_sc₀ / faithfulOneLoopSlope F_sc) :=
        mul_le_mul_of_nonneg_left hlog_le (by positivity)
      have hsimp : faithfulOneLoopSlope F_sc * (51 / 121 : ℝ) *
            (β_sc₀ / faithfulOneLoopSlope F_sc) = (51 / 121 : ℝ) * β_sc₀ := by
        field_simp [hc₁.ne']
      linarith
    have hctr_lo : β_sc₀ ≤ faithfulTwoLoopTargetCenter F_sc β_sc₀ := by
      unfold faithfulTwoLoopTargetCenter faithfulTwoLoopBetaSchedule
      dsimp only
      simp only [Nat.cast_zero, zero_mul, add_zero]
      have hnn : 0 ≤ faithfulOneLoopSlope F_sc * (51 / 121 : ℝ) *
          Real.log (β_sc₀ / faithfulOneLoopSlope F_sc) := by positivity
      linarith
    have hfl_nn : 0 ≤ β_floor := by dsimp [β_floor]; linarith
    have htg_nn : 0 ≤ β_target := by dsimp [β_target]; linarith
    rw [max_le_iff, abs_of_nonneg hfl_nn, abs_of_nonneg htg_nn]
    exact ⟨by dsimp [β_floor]; linarith, by dsimp [β_target]; linarith⟩
  let β_max : ℝ := max (|β_floor|) (|β_target|)
  have hβ_max_nn : 0 ≤ β_max := le_trans (abs_nonneg _) (le_max_left _ _)
  let K_amp : ℝ := (6 : ℝ) * (6 * (d_sc : ℝ) * β_max + 12 * (d_sc : ℝ) * C_rect + B_Φ)
  let X_thresh : ℝ := max (Real.exp 1 + K_amp) ((8 * C_coeff) ^ 2)
  let M_hb : ℕ := max 48 (Nat.ceil X_thresh + 1)
  let M₀ : ℕ := max M_corr (max M_wrap M_hb)
  have hM₀_ge_corr : M_corr ≤ M₀ := le_max_left _ _
  have hM₀_ge_wrap : M_wrap ≤ M₀ := le_trans (le_max_left M_wrap M_hb) (le_max_right _ _)
  have hM₀_ge_hb : M_hb ≤ M₀ := le_trans (le_max_right M_wrap M_hb) (le_max_right _ _)
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le hMc_pos hM₀_ge_corr
  have : NeZero M₀ := ⟨hM₀_pos.ne'⟩
  have h48_M₀ : 48 ≤ M₀ := (le_max_left 48 _).trans hM₀_ge_hb
  have h4_M₀ : 4 ≤ (κ / 2) * (M₀ : ℝ) := by
    have hm : (M_wrap : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast hM₀_ge_wrap
    exact h4_Mw.trans (mul_le_mul_of_nonneg_left hm (half_pos hκ).le)
  have hM_ge_X : X_thresh ≤ (M₀ : ℝ) := by
    have hceil : Nat.ceil X_thresh + 1 ≤ M₀ := (le_max_right 48 _).trans hM₀_ge_hb
    exact (Nat.le_ceil X_thresh).trans (by exact_mod_cast (by omega : Nat.ceil X_thresh ≤ M₀))
  have hM_ge_K1 : Real.exp 1 + K_amp ≤ (M₀ : ℝ) := (le_max_left _ _).trans hM_ge_X
  have hM_ge_sq : (8 * C_coeff) ^ 2 ≤ (M₀ : ℝ) := (le_max_right _ _).trans hM_ge_X
  -- Show `(M₀ : ℝ) ≤ C_lin * β_sc₀` and absorb `8 * M₀ ^ 4 * B_poly ≤ 1 / 5120` via `DWPR1b-1`!
  have hM₀_le_lin : (M₀ : ℝ) ≤ C_lin * β_sc₀ := by
    have hX_nn : 0 ≤ X_thresh :=
      le_trans (sq_nonneg (8 * C_coeff)) (le_max_right _ _)
    have hK_le : K_amp ≤ 108 * (d_sc : ℝ) * β_sc₀ + 72 * (d_sc : ℝ) * C_rect + 6 * B_Φ := by
      dsimp [K_amp]
      have hm := mul_le_mul_of_nonneg_left hβ_max_le (by positivity : (0 : ℝ) ≤ 6 * (d_sc : ℝ))
      linarith
    have hX_le : X_thresh ≤ Real.exp 1 + (8 * C_coeff) ^ 2 +
        108 * (d_sc : ℝ) * β_sc₀ + 72 * (d_sc : ℝ) * C_rect + 6 * B_Φ := by
      dsimp [X_thresh]
      have hK_nn : 0 ≤ K_amp := by dsimp [K_amp]; positivity
      exact max_le (by linarith [sq_nonneg (8 * C_coeff)])
        (by linarith [Real.exp_pos 1, hK_nn, hK_le])
    have hceil_lt : (Nat.ceil X_thresh : ℝ) < X_thresh + 1 := Nat.ceil_lt_add_one hX_nn
    have hMhb_le : (M_hb : ℝ) ≤ max 48 (X_thresh + 2) := by
      dsimp [M_hb]
      push_cast
      exact max_le_max_left 48 (by linarith)
    have hM₀_le_sum : (M₀ : ℝ) ≤ (M_corr : ℝ) + (M_wrap : ℝ) + 50 + X_thresh := by
      have hm1 : (M₀ : ℝ) = max (M_corr : ℝ) (max (M_wrap : ℝ) (M_hb : ℝ)) := by
        dsimp [M₀]; push_cast; rfl
      rw [hm1]
      refine max_le (by linarith [Nat.cast_nonneg (α := ℝ) M_wrap]) (max_le ?_ ?_)
      · linarith [Nat.cast_nonneg (α := ℝ) M_corr]
      · have hc_nn : (0 : ℝ) ≤ (M_corr : ℝ) := Nat.cast_nonneg M_corr
        have hw_nn : (0 : ℝ) ≤ (M_wrap : ℝ) := Nat.cast_nonneg M_wrap
        exact hMhb_le.trans (max_le (by linarith) (by linarith))
    have h1 : (M₀ : ℝ) ≤ C_const + 108 * (d_sc : ℝ) * β_sc₀ := by
      dsimp [C_const]; linarith
    have hCc_nn : 0 ≤ C_const := by dsimp [C_const]; positivity
    have hCc_mul : C_const ≤ C_const * β_sc₀ := le_mul_of_one_le_right hCc_nn hβ_ge1
    dsimp [C_lin]; linarith
  let B_poly : ℝ := 2 * C_kp * Real.exp (-(c_lf / 2) * β_sc₀)
  have hpoly_abs_le : 8 * (M₀ : ℝ) ^ 4 * B_poly ≤ 1 / 5120 := by
    have hM4 : (M₀ : ℝ) ^ 4 ≤ (C_lin * β_sc₀) ^ 4 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hM₀_le_lin 4
    have hq := quartic_mul_exp_neg_le_inv_side hα_lf hβ_pos
    have hstep1 : 8 * (M₀ : ℝ) ^ 4 * B_poly ≤
        16 * C_kp * C_lin ^ 4 * (β_sc₀ ^ 4 * Real.exp (-α_lf * β_sc₀)) := by
      dsimp [B_poly, α_lf]
      have hexp_nn : 0 ≤ Real.exp (-(c_lf / 2) * β_sc₀) := (Real.exp_pos _).le
      have hrew1 : 8 * (M₀ : ℝ) ^ 4 * (2 * C_kp * Real.exp (-(c_lf / 2) * β_sc₀)) =
          (16 * C_kp * Real.exp (-(c_lf / 2) * β_sc₀)) * (M₀ : ℝ) ^ 4 := by ring
      have hrew2 : 16 * C_kp * C_lin ^ 4 * (β_sc₀ ^ 4 * Real.exp (-(c_lf / 2) * β_sc₀)) =
          (16 * C_kp * Real.exp (-(c_lf / 2) * β_sc₀)) * (C_lin * β_sc₀) ^ 4 := by ring
      rw [hrew1, hrew2]
      exact mul_le_mul_of_nonneg_left hM4 (by positivity)
    have hstep2 : 16 * C_kp * C_lin ^ 4 * (β_sc₀ ^ 4 * Real.exp (-α_lf * β_sc₀)) ≤
        (16 * C_kp * C_lin ^ 4 * (5 / α_lf) ^ 5) / β_sc₀ := by
      exact (mul_le_mul_of_nonneg_left hq (by positivity)).trans_eq (by ring)
    have hstep3 : (16 * C_kp * C_lin ^ 4 * (5 / α_lf) ^ 5) / β_sc₀ ≤ 1 / 5120 := by
      rw [div_le_iff₀ hβ_pos]
      dsimp [β_abs_req] at hβ_ge_abs
      linarith
    exact hstep1.trans (hstep2.trans hstep3)
  have hηw_M₀ : 8 * (M₀ : ℝ) ^ 4 * B_banach * Real.exp (-(κ / 2) * (M₀ : ℝ)) ≤ 1 / 5120 := by
    have h0 := (hwrap_cap M₀ hM₀_ge_wrap 0).1
    have hcard_M₀ : (Fintype.card (Site4D (boxHalf4D (2 ^ 0 * M₀))) : ℝ) = 8 * (M₀ : ℝ) ^ 4 := by
      simpa using (card_boxHalf_and_Full_eq_iobs M₀).1
    have hpow0_r : ((2 ^ 0 * M₀ : ℕ) : ℝ) = (M₀ : ℝ) := by simp
    rwa [hcard_M₀, hpow0_r] at h0
  -- Momentum-summed 6-species cold-box bound (`IOBS1`): `10 ≤ M₀ * m_gap`.
  have h10_mass : 10 ≤ (M₀ : ℝ) * m_gap := by
    have h1 : (Nat.ceil (10 / m_gap) : ℝ) ≤ (M₀ : ℝ) := by
      exact_mod_cast (le_max_right 1 _).trans hM₀_ge_corr
    have h2 : 10 / m_gap ≤ (M₀ : ℝ) := (Nat.le_ceil _).trans h1
    exact (div_le_iff₀ hm_gap).mp h2
  have h6_mom : ∀ K : ℕ, 6 * boxMomentumRenyi2Cube ((M₀ : ℝ) * m_gap) K < 1 / 80 :=
    fun K ↦ boxMomentumRenyi2Cube_cold_one_and_six_species.2.2 K h10_mass
  obtain ⟨T_exit, η_w, η_l1, hTbare, hTlen, hηw_bd, hηl1_bd, hT_tb⟩ :=
    iterated_banachPolymer_twoLoop_from_bareWilson G_sc F_sc M₀
      ha₀ hκ hB_ban h4_M₀ hBΦ_pos hCr_pos hρr_nn hρr_lt1 hCr1_nn
      hρp_nn hρp_lt1 hCp1_nn hCp2_nn hα hA2 hA0 hc_lf hC_kp
      hβ0 huv hcap hrect_cap hpatch_cap hl1_cap (hstep_rg M₀ h48_M₀ h4_M₀)
  have hδ_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ (fun _ : ℕ ↦ (0 : ℝ)) m :=
    fun _ ↦ by linarith
  have hδ_zero : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
  have hasymp := faithfulTwoLoopBetaSchedule_subseq_asymptotics F_sc
    (hℓ := zero_lt_one) hM₀_pos hβ0 hδ_lo hδ_zero strictMono_id
  have hsched_pos : ∀ m : ℕ, 0 < faithfulTwoLoopBetaSchedule F_sc β_sc₀ (fun _ ↦ 0) m :=
    hasymp.2.1
  have hsched_top : Tendsto (faithfulTwoLoopBetaSchedule F_sc β_sc₀ (fun _ ↦ 0)) atTop atTop :=
    hasymp.2.2.1
  have hrung : ∀ m : ℕ,
      swapDefect4D G_sc F_sc.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F_sc β_sc₀ (fun _ ↦ 0) m) (dyadicConfBase M₀ m) ≤ 1 / 80 ∧
      cubicDefect G_sc F_sc.rep
        (faithfulTwoLoopBetaSchedule F_sc β_sc₀ (fun _ ↦ 0) m)
        (8 * dyadicConfBase M₀ m) ≤ 1 / 120 := fun m ↦ by
    have habs_m : 8 * (M₀ : ℝ) ^ 4 * B_poly + η_w m ≤ 1 / 2560 := by
      have hw_m : η_w m ≤ 1 / 5120 := (hηw_bd m).trans hηw_M₀
      linarith
    have hTm_exit : InGeneralRangeCoupledExitTube G_sc F_sc 6 B_Φ β_floor β_target C_rect
        (T_exit m).base :=
      (banachPolymer_exit_absorption_to_gradedBudget G_sc F_sc M₀ (T_exit m)
        (hT_tb m) habs_m).2 le_rfl (hηl1_bd m)
    have hβ_abs : |(T_exit m).base.β_eff| ≤ β_max := by
      rw [abs_le]
      refine ⟨?_, ?_⟩
      · have h1 : -|β_floor| ≤ β_floor := neg_abs_le β_floor
        have h2 : |β_floor| ≤ β_max := le_max_left _ _
        linarith [hTm_exit.hβ_lo]
      · have h1 : β_target ≤ |β_target| := le_abs_self β_target
        have h2 : |β_target| ≤ β_max := le_max_right _ _
        linarith [hTm_exit.hβ_hi]
    obtain ⟨hlen_m, hgap_m⟩ := explicit_exitSide_heatBath_bound_iobs d_sc M₀
      hBΦ_pos.le hβ_max_nn hCr_pos.le hγ₀ hM_ge_K1 hM_ge_sq hβ_abs hTm_exit.hrect_bd
    obtain ⟨hpoinc_h, hpoinc_f⟩ := hwin_poinc M₀ h48_M₀ hTm_exit.hβ_lo hTm_exit.hβ_hi
      hTm_exit.hrect_bd (T_exit m).base.hΦ_cont (T_exit m).base.hΦ_gi hTm_exit.hΦ_bd
    have htd_cold := generalRangeCoupledExit_cold_of_dressedCutMid_heatBath_gap
      G_sc F_sc 6 M₀ (T_exit m).base hTm_exit hγ₀.le hlen_m hgap_m hpoinc_h hpoinc_f
    have hdm_pos : 0 < dyadicConfBase M₀ m := dyadicConfBase_pos hM₀_pos m
    have hside_eq : 2 ^ (T_exit m).base.sharpnesses.length * M₀ = dyadicConfBase M₀ m := by
      rw [hTlen m]; rfl
    have : NeZero (2 ^ (T_exit m).base.sharpnesses.length * M₀) :=
      ⟨Nat.pos_iff_ne_zero.mp (by rw [hside_eq]; exact hdm_pos)⟩
    have htd_eq : GradedBridgeReduction4D.theoryDefect G_sc (T_exit m).base.sideTheory M₀ =
        swapDefect4D G_sc F_sc.wilsonPlaq
          (faithfulTwoLoopBetaSchedule F_sc β_sc₀ (fun _ ↦ 0) m) (dyadicConfBase M₀ m) := by
      rw [(T_exit m).base.hpush,
        GradedBridgeReduction4D.theoryDefect_blockAlong G_sc F_sc.continuous_wilsonPlaq
          (T_exit m).base.sharpnesses _ M₀,
        GradedBridgeReduction4D.theoryDefect_wilsonTheory G_sc F_sc.continuous_wilsonPlaq
          (T_exit m).base.hβ_bare (2 ^ (T_exit m).base.sharpnesses.length * M₀),
        hTbare m, hside_eq]
    have hbridge : swapDefect4D G_sc F_sc.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F_sc β_sc₀ (fun _ ↦ 0) m) (dyadicConfBase M₀ m) ≤ 1 / 80 :=
      htd_eq ▸ htd_cold
    have hcub := (cubicDefect_eight_mul_le_bar_of_swapDefect_le_bar G_sc F_sc.rep
      (hsched_pos m).le hdm_pos hbridge).1
    exact ⟨hbridge, hcub⟩
  have hunb_swap : UnboundedCold (swapDefect4D G_sc F_sc.wilsonPlaq) := by
    intro B_min
    obtain ⟨m₁, hm₁⟩ := (hsched_top.eventually_ge_atTop B_min).exists
    exact ⟨faithfulTwoLoopBetaSchedule F_sc β_sc₀ (fun _ ↦ 0) m₁, hm₁,
      dyadicConfBase M₀ m₁, dyadicConfBase_pos hM₀_pos m₁, (hrung m₁).1⟩
  have hunb_cub : UnboundedCold (cubicDefect G_sc F_sc.rep) :=
    (unboundedCold_cubicDefect_iff_swapDefect4D G_sc F_sc.rep).mpr hunb_swap
  exact ⟨hnot_so3, 1, zero_lt_one, M₀, inferInstance, β_sc₀, fun _ ↦ 0,
    h10_mass, h6_mom, hβ0, hδ_lo, hδ_zero, hrung, hunb_swap, hunb_cub⟩

end IOBS4

end

end Aperanton.IntrinsicOrbitLaplacianAndBanachStep4D
