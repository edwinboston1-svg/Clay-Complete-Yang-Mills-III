/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FixedOctaveSmallFieldTruncationAndCoulombAF4D
import Aperanton.CoarseBallPropagatorSumAndBetaBallWeld4D

/-!
# Small-Field Lie-Algebra Quadratic Action Expansion, `6 × 6` Wick Coulomb Matching,
# and Dyadic IR Octave Telescoping (`Aperanton.SmallFieldLaplaceCoulombAndIROctaveStability4D`)

Reduces `hsmallField_laplace` and `hrg_ir` of
`Aperanton.FixedOctaveSmallFieldTruncationAndCoulombAF4D` (`FOSC2a`–`FOSC3b`) across four
results (`SFLC1`–`SFLC4`):

* **`SFLC1` (`faithfulLieExp`, `faithfulExpConfig`, `quadCubeCurvField`,
  `globalPlaqSmallFieldEvent_frobNorm_iff_and_action_deficit`,
  `faithfulExpConfig_smallField_and_wilsonAction4D_quadratic_expansion`,
  `scaled_sqrtBeta_action_and_curvedHaar_linkProd_bounds`):**
  Establishes across all 20 `FaithfulGaugeCarrier` families the exact unitary Frobenius
  characterization
  `U ∈ globalPlaqSmallFieldEvent F ε M ↔ ∀ p, ‖ρ(U_p) - 1‖_F < √(2 ε)`, the
  single-configuration `O(β M^4 δ_A^3)` and `±X`-symmetrized **pure quartic** `O(β M^4 δ_A^4)`
  expansions of `wilsonAction4D` around `(β / 2) ∑_p ‖linPlaqCurl X p‖_F²` (and of
  `1 - plaqCubeCellField` around `quadCubeCurvField`), and the
  `X_β = (1 / √β) • B` weak-coupling
  scaling bounds together with `O(M^4 R_B^2 / β)` and `O(M^4 R_B^4 / β^2)` curved-Haar link
  product expansions via `SmallFieldBrascampLiebFibre4D` and `OneLoopBackgroundDetShift4D`.
* **`SFLC2` (`gaussianCurvWickSiteCorr4D`,
  `fixedOctave_physicalBox_and_torusImage_bounds`,
  `gaussianCurvWick_cAFCube_identity_and_perturb_bound`,
  `hsmallField_laplace_of_gaussianWick_and_quartic_pinch`):**
  Proves unconditional physical-volume and periodic torus-wrap bounds on
  `fixedOctaveSide M₁ (q_uv + k_ir)`, proves the exact `π⁴`-cancelling identity equating the
  `6 × 6` continuum curvature Wick trace `gaussianCurvWickSiteCorr4D` on `cbpbContCurvCovMat z`
  to `(c₁ / β)^2 * cAFCube d_sc c_R N_g / |z|^8`, bounds lattice-to-continuum `6 × 6` covariance
  perturbations uniformly along `movingOctaveSel`, and reduces `FOSC2a`'s `hsmallField_laplace`
  strictly to `6 × 6` lattice propagator convergence plus the small-field quartic/Jacobian
  Laplace remainder.
* **`SFLC3` (`irOctaveSteps`, `dyadic_uvCoarseSide_eq_scaleBox4D_fixedOctaveSide`,
  `iterStapled_total_cov_and_shell_bound_cube4`, `dyadic_octave_geom_telescoping`,
  `hrg_ir_of_dyadic_octave_step_decay`, `sflc_master_hLat_af_sc_and_hv_floor_weld`):**
  Proves exact dyadic factorization `scaleBox4D t_ir (cube4 (fixedOctaveSide M₁ q_uv)) =
  cube4 (uvCoarseSide M₁ K s₁ m)` (`q_uv + 2 <= K m + s₁`), composes `UVD2d` and `UVD2e` from
  `UVMultiscalePolymerDescent4D` for single-step total-covariance shell localization, telescopes
  geometric `γ_ir > 1` IR octave differences uniformly in `m` to discharge `hrg_ir`, and welds
  directly into `fosc_master_hLat_af_sc_and_hv_floor_of_smallField_laplace` (`FOSC3b`).
* **`SFLC4` (`su2_smallField_quadratic_action_and_cAFCube_wick`,
  `su2_cubic_nonAbelian_and_critical_ratio_foils`):**
  Unconditional `SUNGroup 2` (`d = 2, c_R = 4, N_g = 3, cAFCube = 9 / 7744`) specialization and
  compiled countermodels refuting all four forged controls together with an exact `4 β sin³ t`
  non-abelian 3-gluon cubic asymmetry formula on `cube4 4`.

## Classical attribution (`W = 0`)

Lattice BCH / Symanzik action expansions (Wilson 1974, Weisz 1983, Lüscher–Weisz 1985), curved
Lie-Haar Duhamel volume expansions (Helgason 1978, Balaban 1984), and multiscale RG covariance
telescoping (Dimock 2013) carry `W = 0`; the Lean 4 formalization is what is earned.

## What this file does not prove

* `hsmallField_laplace_of_gaussianWick_and_quartic_pinch`,
  `hrg_ir_of_dyadic_octave_step_decay`, and `sflc_master_hLat_af_sc_and_hv_floor_weld` take
  lattice propagator convergence `hprop_uv`, the small-field quartic/Jacobian Laplace pinch
  `hquartic_pinch`, and single-octave IR step decay `hstep_ir` as explicit hypotheses;
  `hsmallField_laplace`, `hrg_ir`, `hcoarse_coulomb`, `hLat_af`, `hLat_af_sc`, and `hv_floor`
  are not proved unconditionally from the bare 4D Wilson measure here.
* `(UNB)` is not proved. `hoffB` is not proved. `hseq` and `hmgf` are not proved.
  The four-dimensional continuum Yang–Mills mass gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.SmallFieldLaplaceCoulombAndIROctaveStability4D

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.LatticeGroup4D Aperanton.GaugeCurvatureDualAndStress4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.LieExpHaarJacobian4D Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.PlaquetteBCHSymanzikExpansion4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.QuotientContinuumUniversality4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.CoarseBallPropagatorSumAndBetaBallWeld4D
open Aperanton.MovingOctaveAsymptoticFreedomAndTreeCumulant4D
open Aperanton.FixedOctaveSmallFieldTruncationAndCoulombAF4D

noncomputable section

/-!
## Section 1 (`SFLC1`): All-20-Family Lie-Algebra Quadratic & `±X`-Quartic Expansion of
`wilsonAction4D` and `plaqCubeCellField` on `globalPlaqSmallFieldEvent`, Plus Curved-Haar Decay
-/

/-- Canonical Lie-algebra exponential `F.lieAlg → G` for any `FaithfulGaugeCarrier G d`,
    characterized uniquely via `F.faithful` by `F.rep.ρ (faithfulLieExp F X) = exp(X.1)`. -/
def faithfulLieExp
    {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (X : F.lieAlg) : G :=
  (F.hLie_exp X.1 X.2 1).choose

/-- Lattice link configuration on `cube4 M` exponentiating Lie-algebra link coordinates
    `X : Link4D (cube4 M) → F.lieAlg` bond-by-bond. -/
def faithfulExpConfig
    {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {M : ℕ}
    (X : Link4D (cube4 M) → F.lieAlg) : Link4D (cube4 M) → G :=
  fun e ↦ faithfulLieExp F (X e)

/-- Quadratic 24-face hypercube curvature observable
    `(1 / (48 * d)) * ∑_f ‖linPlaqCurl B p_f‖_F²`,
    the exact leading tangent-space quadratic form of `1 - plaqCubeCellField F.wilsonPlaq z`. -/
def quadCubeCurvField
    {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {M : ℕ}
    (z : Site4D (cube4 M)) (B : Link4D (cube4 M) → F.lieAlg) : ℝ :=
  (1 / (48 * (d : ℝ))) *
    ∑ f : CubeFace4D,
      frobNorm (linPlaqCurl (fun e ↦ (B e).1) (cubeShiftSite z f.1.1, f.1.2)) ^ 2

private lemma faithfulLieExp_rep
    {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (X : F.lieAlg) :
    F.rep.ρ (faithfulLieExp F X) = NormedSpace.exp X.1 :=
  (F.hLie_exp X.1 X.2 1).choose_spec.trans (by rw [one_smul])

private lemma faithfulLieExp_zero
    {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) :
    faithfulLieExp F 0 = 1 := by
  apply F.faithful
  rw [faithfulLieExp_rep, Submodule.coe_zero, NormedSpace.exp_zero, F.rep.ρ_one]

private lemma faithfulLieExp_neg
    {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (X : F.lieAlg) :
    faithfulLieExp F (-X) = (faithfulLieExp F X)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  apply F.faithful
  rw [F.rep.ρ_mul, faithfulLieExp_rep, faithfulLieExp_rep, Submodule.coe_neg, F.rep.ρ_one]
  simpa using exp_mul_exp_neg (-X.1)

private lemma card_plaquette4D_cube4_real (M : ℕ) [NeZero M] :
    (Fintype.card (Plaquette4D (cube4 M)) : ℝ) = 6 * (M : ℝ) ^ 4 := by
  have hnat : Fintype.card (Plaquette4D (cube4 M)) = 6 * M ^ 4 := by
    rw [card_plaquette4D, Fin.prod_univ_four]
    dsimp only [cube4]
    ring
  exact_mod_cast hnat

private lemma card_link4D_cube4_real (M : ℕ) [NeZero M] :
    (Fintype.card (Link4D (cube4 M)) : ℝ) = 4 * (M : ℝ) ^ 4 := by
  have hnat : Fintype.card (Link4D (cube4 M)) = 4 * M ^ 4 := by
    change Fintype.card (Site4D (cube4 M) × Fin 4) = 4 * M ^ 4
    rw [Fintype.card_prod, Fintype.card_fin]
    change Fintype.card (Fin 4 → ZMod M) * 4 = 4 * M ^ 4
    rw [Fintype.card_pi, Fin.prod_univ_four]
    simp only [ZMod.card]
    ring
  exact_mod_cast hnat

private lemma char_deficit_eq_half_frobNorm_sq
    {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (g : G) :
    F.wilsonPlaq 1 - F.wilsonPlaq g = (1 / 2 : ℝ) * frobNorm (F.rep.ρ g - 1) ^ 2 := by
  have hone : F.wilsonPlaq 1 = (d : ℝ) := charPlaq_one_dim F.rep
  have hud := unitaryDefect_eq_half_frobNorm_sub_sq (repToUnitaryHom F.rep g)
  rw [frobNorm_sub_rev] at hud
  rw [hone]
  exact hud

/-- **`SFLC1a` (`globalPlaqSmallFieldEvent_frobNorm_iff_and_action_deficit`):**
    Across all 20 `FaithfulGaugeCarrier` families on `cube4 M`:
    1. `F.wilsonPlaq 1 - F.wilsonPlaq g = (1 / 2) * ‖F.rep.ρ g - 1‖_F²`,
    2. `wilsonAction4D F.wilsonPlaq β 1 - wilsonAction4D F.wilsonPlaq β U =
       (β / 2) * ∑_p ‖F.rep.ρ (plaquetteHolonomy4D U p) - 1‖_F²`,
    3. For `0 < ε`, `U ∈ globalPlaqSmallFieldEvent F ε M` iff every plaquette holonomy satisfies
       `‖F.rep.ρ (plaquetteHolonomy4D U p) - 1‖_F < √(2 * ε)`, and
    4. For `0 ≤ β` and `U ∈ globalPlaqSmallFieldEvent F ε M`, the global action deficit
       lies in
       `[0, 6 * β * M^4 * ε]`. -/
theorem globalPlaqSmallFieldEvent_frobNorm_iff_and_action_deficit
    {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {M : ℕ} [NeZero M] :
    (∀ g : G, F.wilsonPlaq 1 - F.wilsonPlaq g =
      (1 / 2 : ℝ) * frobNorm (F.rep.ρ g - 1) ^ 2) ∧
    (∀ (β : ℝ) (U : Link4D (cube4 M) → G),
      wilsonAction4D F.wilsonPlaq β (fun _ : Link4D (cube4 M) ↦ 1) -
          wilsonAction4D F.wilsonPlaq β U =
        (β / 2) * ∑ p : Plaquette4D (cube4 M),
          frobNorm (F.rep.ρ (plaquetteHolonomy4D U p) - 1) ^ 2) ∧
    (∀ {ε : ℝ}, 0 < ε → ∀ U : Link4D (cube4 M) → G,
      U ∈ globalPlaqSmallFieldEvent F ε M ↔
        ∀ p : Plaquette4D (cube4 M),
          frobNorm (F.rep.ρ (plaquetteHolonomy4D U p) - 1) < Real.sqrt (2 * ε)) ∧
    (∀ {β ε : ℝ}, 0 ≤ β → ∀ {U : Link4D (cube4 M) → G},
      U ∈ globalPlaqSmallFieldEvent F ε M →
      0 ≤ wilsonAction4D F.wilsonPlaq β (fun _ : Link4D (cube4 M) ↦ 1) -
          wilsonAction4D F.wilsonPlaq β U ∧
      wilsonAction4D F.wilsonPlaq β (fun _ : Link4D (cube4 M) ↦ 1) -
          wilsonAction4D F.wilsonPlaq β U ≤
        6 * β * (M : ℝ) ^ 4 * ε) := by
  have hhol_one : ∀ p : Plaquette4D (cube4 M),
      plaquetteHolonomy4D (fun _ : Link4D (cube4 M) ↦ (1 : G)) p = 1 := by
    intro p; unfold plaquetteHolonomy4D; simp
  have hact : ∀ (β : ℝ) (U : Link4D (cube4 M) → G),
      wilsonAction4D F.wilsonPlaq β (fun _ : Link4D (cube4 M) ↦ 1) -
          wilsonAction4D F.wilsonPlaq β U =
        (β / 2) * ∑ p : Plaquette4D (cube4 M),
          frobNorm (F.rep.ρ (plaquetteHolonomy4D U p) - 1) ^ 2 := by
    intro β U
    unfold wilsonAction4D
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    have hsum : (∑ p : Plaquette4D (cube4 M),
          (F.wilsonPlaq (plaquetteHolonomy4D (fun _ : Link4D (cube4 M) ↦ 1) p) -
            F.wilsonPlaq (plaquetteHolonomy4D U p))) =
        ∑ p : Plaquette4D (cube4 M),
          (1 / 2 : ℝ) * frobNorm (F.rep.ρ (plaquetteHolonomy4D U p) - 1) ^ 2 := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [hhol_one p, char_deficit_eq_half_frobNorm_sq]
    rw [hsum, ← Finset.mul_sum]
    ring
  refine ⟨char_deficit_eq_half_frobNorm_sq F, hact,
    fun {ε} hε U ↦ ?_, fun {β ε} hβ {U} hU ↦ ?_⟩
  · constructor
    · intro hU p
      have hp := hU p
      rw [char_deficit_eq_half_frobNorm_sq] at hp
      have hsq : frobNorm (F.rep.ρ (plaquetteHolonomy4D U p) - 1) ^ 2 <
          (Real.sqrt (2 * ε)) ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]; linarith
      exact (sq_lt_sq₀ (frobNorm_nonneg _) (Real.sqrt_nonneg _)).mp hsq
    · intro hfn p
      rw [char_deficit_eq_half_frobNorm_sq]
      have hsq := (sq_lt_sq₀ (frobNorm_nonneg _) (Real.sqrt_nonneg _)).mpr (hfn p)
      rw [Real.sq_sqrt (by positivity)] at hsq
      linarith
  · refine ⟨?_, ?_⟩
    · rw [hact]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun p _ ↦ sq_nonneg _)
    · unfold wilsonAction4D
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      have hle_sum : (∑ p : Plaquette4D (cube4 M),
            (F.wilsonPlaq (plaquetteHolonomy4D (fun _ : Link4D (cube4 M) ↦ 1) p) -
              F.wilsonPlaq (plaquetteHolonomy4D U p))) ≤
          ∑ _p : Plaquette4D (cube4 M), ε := by
        refine Finset.sum_le_sum fun p _ ↦ ?_
        rw [hhol_one p]
        exact (hU p).le
      have hm := mul_le_mul_of_nonneg_left hle_sum hβ
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        card_plaquette4D_cube4_real M] at hm
      linarith

private lemma exp_le_four_of_le_one_sflc {x : ℝ} (hx : x ≤ 1) : Real.exp x ≤ 4 := by
  have hhalf : Real.exp (1 / 2 : ℝ) ≤ 2 := exp_le_two_of_le_half le_rfl
  have h1 : Real.exp 1 ≤ 4 := by
    calc Real.exp 1 = Real.exp ((1 / 2 : ℝ) + (1 / 2 : ℝ)) := by norm_num
      _ = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := Real.exp_add _ _
      _ ≤ 2 * 2 := mul_le_mul hhalf hhalf (Real.exp_pos _).le (by norm_num)
      _ = 4 := by norm_num
  exact (Real.exp_le_exp.mpr hx).trans h1

private lemma exp_mul_exp_sub_twoExpQuad_one_le {d : ℕ}
    {A B : Matrix (Fin d) (Fin d) ℂ} (hA : Aᴴ = -A) {δ_A : ℝ}
    (hδ0 : 0 ≤ δ_A) (hδ1 : δ_A ≤ 1)
    (hAn : frobNorm A ≤ δ_A) (hBn : frobNorm B ≤ δ_A) :
    frobNorm (NormedSpace.exp A * NormedSpace.exp B - twoExpQuad 1 A B) ≤
      4 * δ_A ^ 3 := by
  set RA := NormedSpace.exp A - expTaylorPoly 3 A
  set RB := NormedSpace.exp B - expTaylorPoly 3 B
  have hRA : frobNorm RA ≤ (2 / 3 : ℝ) * δ_A ^ 3 := by
    have h := exp_sub_taylorPoly_frobNorm_le (m := 3) (by omega) A
    have hf3 : ((Nat.factorial 3 : ℝ)⁻¹) = (1 / 6 : ℝ) := by norm_num [Nat.factorial]
    rw [hf3] at h
    have hexp4 : Real.exp (frobNorm A) ≤ 4 := exp_le_four_of_le_one_sflc (hAn.trans hδ1)
    have hp3 : frobNorm A ^ 3 ≤ δ_A ^ 3 := pow_le_pow_left₀ (frobNorm_nonneg _) hAn 3
    calc frobNorm RA ≤ (1 / 6 : ℝ) * frobNorm A ^ 3 * Real.exp (frobNorm A) := h
      _ ≤ (1 / 6 : ℝ) * δ_A ^ 3 * 4 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hp3 (by norm_num)) hexp4
            (Real.exp_pos _).le (by positivity)
      _ = (2 / 3 : ℝ) * δ_A ^ 3 := by ring
  have hRB : frobNorm RB ≤ (2 / 3 : ℝ) * δ_A ^ 3 := by
    have h := exp_sub_taylorPoly_frobNorm_le (m := 3) (by omega) B
    have hf3 : ((Nat.factorial 3 : ℝ)⁻¹) = (1 / 6 : ℝ) := by norm_num [Nat.factorial]
    rw [hf3] at h
    have hexp4 : Real.exp (frobNorm B) ≤ 4 := exp_le_four_of_le_one_sflc (hBn.trans hδ1)
    have hp3 : frobNorm B ^ 3 ≤ δ_A ^ 3 := pow_le_pow_left₀ (frobNorm_nonneg _) hBn 3
    calc frobNorm RB ≤ (1 / 6 : ℝ) * frobNorm B ^ 3 * Real.exp (frobNorm B) := h
      _ ≤ (1 / 6 : ℝ) * δ_A ^ 3 * 4 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hp3 (by norm_num)) hexp4
            (Real.exp_pos _).le (by positivity)
      _ = (2 / 3 : ℝ) * δ_A ^ 3 := by ring
  set PA := expTaylorPoly 3 A
  set PB := expTaylorPoly 3 B
  have hEA : NormedSpace.exp A = PA + RA := by dsimp only [RA, PA]; abel
  have hEB : NormedSpace.exp B = PB + RB := by dsimp only [RB, PB]; abel
  have hPA_eq : PA = 1 + A + (1 / 2 : ℝ) • A ^ 2 := expTaylorPoly_three A
  have hPB_eq : PB = 1 + B + (1 / 2 : ℝ) • B ^ 2 := expTaylorPoly_three B
  have hA2 : frobNorm (A ^ 2) ≤ δ_A ^ 2 :=
    (frobNorm_pow_le_of_pos (by omega : 1 ≤ 2) A).trans
      (pow_le_pow_left₀ (frobNorm_nonneg A) hAn 2)
  have hB2 : frobNorm (B ^ 2) ≤ δ_A ^ 2 :=
    (frobNorm_pow_le_of_pos (by omega : 1 ≤ 2) B).trans
      (pow_le_pow_left₀ (frobNorm_nonneg B) hBn 2)
  have hPB_sub_1 : frobNorm (PB - 1) ≤ (3 / 2 : ℝ) * δ_A := by
    have heq : PB - 1 = B + (1 / 2 : ℝ) • B ^ 2 := by rw [hPB_eq]; abel
    rw [heq]
    have h1 := frobNorm_add_le B ((1 / 2 : ℝ) • B ^ 2)
    have h2 : frobNorm ((1 / 2 : ℝ) • B ^ 2) ≤ (1 / 2 : ℝ) * δ_A ^ 2 := by
      rw [frobNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      exact mul_le_mul_of_nonneg_left hB2 (by norm_num)
    nlinarith
  have hpoly : PA * PB - twoExpQuad 1 A B =
      (1 / 2 : ℝ) • (A ^ 2 * B + A * B ^ 2) + (1 / 4 : ℝ) • (A ^ 2 * B ^ 2) := by
    rw [hPA_eq, hPB_eq]
    unfold twoExpQuad
    simp only [one_pow, one_smul, one_div, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
      Matrix.mul_one, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, smul_add, two_smul]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
    push_cast
    ring
  have hpoly_le : frobNorm (PA * PB - twoExpQuad 1 A B) ≤ (5 / 4 : ℝ) * δ_A ^ 3 := by
    rw [hpoly]
    have h1 := frobNorm_add_le ((1 / 2 : ℝ) • (A ^ 2 * B + A * B ^ 2))
      ((1 / 4 : ℝ) • (A ^ 2 * B ^ 2))
    have hA2B : frobNorm (A ^ 2 * B) ≤ δ_A ^ 3 := by
      calc frobNorm (A ^ 2 * B) ≤ frobNorm (A ^ 2) * frobNorm B := frobNorm_mul_le _ _
        _ ≤ δ_A ^ 2 * δ_A := mul_le_mul hA2 hBn (frobNorm_nonneg _) (by positivity)
        _ = δ_A ^ 3 := by ring
    have hAB2 : frobNorm (A * B ^ 2) ≤ δ_A ^ 3 := by
      calc frobNorm (A * B ^ 2) ≤ frobNorm A * frobNorm (B ^ 2) := frobNorm_mul_le _ _
        _ ≤ δ_A * δ_A ^ 2 := mul_le_mul hAn hB2 (frobNorm_nonneg _) hδ0
        _ = δ_A ^ 3 := by ring
    have hA2B2 : frobNorm (A ^ 2 * B ^ 2) ≤ δ_A ^ 4 := by
      calc frobNorm (A ^ 2 * B ^ 2) ≤ frobNorm (A ^ 2) * frobNorm (B ^ 2) := frobNorm_mul_le _ _
        _ ≤ δ_A ^ 2 * δ_A ^ 2 := mul_le_mul hA2 hB2 (frobNorm_nonneg _) (by positivity)
        _ = δ_A ^ 4 := by ring
    have hc3 : frobNorm ((1 / 2 : ℝ) • (A ^ 2 * B + A * B ^ 2)) ≤ δ_A ^ 3 := by
      rw [frobNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hsum := frobNorm_add_le (A ^ 2 * B) (A * B ^ 2)
      linarith
    have hc4 : frobNorm ((1 / 4 : ℝ) • (A ^ 2 * B ^ 2)) ≤ (1 / 4 : ℝ) * δ_A ^ 4 := by
      rw [frobNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      exact mul_le_mul_of_nonneg_left hA2B2 (by norm_num)
    have hδ4_le : δ_A ^ 4 ≤ δ_A ^ 3 := by
      calc δ_A ^ 4 = δ_A ^ 3 * δ_A := by ring
        _ ≤ δ_A ^ 3 * 1 := mul_le_mul_of_nonneg_left hδ1 (by positivity)
        _ = δ_A ^ 3 := mul_one _
    linarith
  have hsplit : NormedSpace.exp A * NormedSpace.exp B - twoExpQuad 1 A B =
      (PA * PB - twoExpQuad 1 A B) + NormedSpace.exp A * RB + (RA + RA * (PB - 1)) := by
    have h1 : NormedSpace.exp A * NormedSpace.exp B =
        NormedSpace.exp A * PB + NormedSpace.exp A * RB := by rw [hEB, Matrix.mul_add]
    have h2 : NormedSpace.exp A * PB = PA * PB + RA * PB := by rw [hEA, Matrix.add_mul]
    have h3 : RA + RA * (PB - 1) = RA * PB := by rw [Matrix.mul_sub, Matrix.mul_one]; abel
    rw [h1, h2, h3]; abel
  rw [hsplit]
  have huRB : frobNorm (NormedSpace.exp A * RB) = frobNorm RB :=
    frobNorm_unitary_mul_left (expUnitary A hA) RB
  have hRAPB : frobNorm (RA + RA * (PB - 1)) ≤ (5 / 3 : ℝ) * δ_A ^ 3 := by
    have h1 := frobNorm_add_le RA (RA * (PB - 1))
    have h2 := frobNorm_mul_le RA (PB - 1)
    have hpb1 : 1 + frobNorm (PB - 1) ≤ 5 / 2 := by linarith [hPB_sub_1, hδ1]
    calc frobNorm (RA + RA * (PB - 1))
        ≤ frobNorm RA * (1 + frobNorm (PB - 1)) := by linarith
      _ ≤ ((2 / 3 : ℝ) * δ_A ^ 3) * (5 / 2 : ℝ) :=
          mul_le_mul hRA hpb1 (by linarith [frobNorm_nonneg (PB - 1)]) (by positivity)
      _ = (5 / 3 : ℝ) * δ_A ^ 3 := by ring
  have hs1 := frobNorm_add_le
    ((PA * PB - twoExpQuad 1 A B) + NormedSpace.exp A * RB) (RA + RA * (PB - 1))
  have hs2 := frobNorm_add_le (PA * PB - twoExpQuad 1 A B) (NormedSpace.exp A * RB)
  rw [huRB] at hs2
  linarith [pow_nonneg hδ0 3]

private lemma plaq_faithfulExp_twoStep_eq
    {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {M : ℕ}
    (X : Link4D (cube4 M) → F.lieAlg) (p : Plaquette4D (cube4 M)) :
    F.wilsonPlaq 1 - F.wilsonPlaq (plaquetteHolonomy4D (faithfulExpConfig F X) p) =
      (1 / 2 : ℝ) *
        frobNorm
          (NormedSpace.exp (X (p.1, p.2.1.1)).1 *
              NormedSpace.exp (X (shiftSite4D p.1 p.2.1.1, p.2.1.2)).1 -
            NormedSpace.exp (X (p.1, p.2.1.2)).1 *
              NormedSpace.exp (X (shiftSite4D p.1 p.2.1.2, p.2.1.1)).1) ^ 2 := by
  rw [char_deficit_eq_half_frobNorm_sq]
  congr 2
  set u1 := repToUnitaryHom F.rep (faithfulExpConfig F X (p.1, p.2.1.1))
  set u2 := repToUnitaryHom F.rep (faithfulExpConfig F X (shiftSite4D p.1 p.2.1.1, p.2.1.2))
  set u3 := repToUnitaryHom F.rep (faithfulExpConfig F X (shiftSite4D p.1 p.2.1.2, p.2.1.1))
  set u4 := repToUnitaryHom F.rep (faithfulExpConfig F X (p.1, p.2.1.2))
  have hhol_u : repToUnitaryHom F.rep (plaquetteHolonomy4D (faithfulExpConfig F X) p) =
      u1 * u2 * u3⁻¹ * u4⁻¹ := by
    unfold plaquetteHolonomy4D
    simp only [map_mul, map_inv, u1, u2, u3, u4]
  have hhol_mat : F.rep.ρ (plaquetteHolonomy4D (faithfulExpConfig F X) p) =
      ((u1 * u2 * u3⁻¹ * u4⁻¹ : Matrix.unitaryGroup (Fin d) ℂ) :
        Matrix (Fin d) (Fin d) ℂ) :=
    congrArg Subtype.val hhol_u
  rw [hhol_mat, ← frobNorm_unitary_mul_right _ (u4 * u3)]
  have hgrp : (u1 * u2 * u3⁻¹ * u4⁻¹) * (u4 * u3) = u1 * u2 := by group
  have hval := congrArg (Subtype.val : Matrix.unitaryGroup (Fin d) ℂ →
    Matrix (Fin d) (Fin d) ℂ) hgrp
  have hmat : (((u1 * u2 * u3⁻¹ * u4⁻¹ : Matrix.unitaryGroup (Fin d) ℂ) :
      Matrix (Fin d) (Fin d) ℂ) - 1) *
        ((u4 * u3 : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) =
      u1.1 * u2.1 - u4.1 * u3.1 := by
    rw [Matrix.sub_mul, Matrix.one_mul]
    change ((u1 * u2 * u3⁻¹ * u4⁻¹) * (u4 * u3)).1 - (u4 * u3).1 = u1.1 * u2.1 - u4.1 * u3.1
    rw [hval]; rfl
  rw [hmat]
  have hu1 : u1.1 = NormedSpace.exp (X (p.1, p.2.1.1)).1 := faithfulLieExp_rep F _
  have hu2 : u2.1 = NormedSpace.exp (X (shiftSite4D p.1 p.2.1.1, p.2.1.2)).1 :=
    faithfulLieExp_rep F _
  have hu3 : u3.1 = NormedSpace.exp (X (shiftSite4D p.1 p.2.1.2, p.2.1.1)).1 :=
    faithfulLieExp_rep F _
  have hu4 : u4.1 = NormedSpace.exp (X (p.1, p.2.1.2)).1 := faithfulLieExp_rep F _
  change frobNorm ((u1.1 * u2.1) - (u4.1 * u3.1)) = _
  rw [hu1, hu2, hu3, hu4]

private lemma single_plaq_cubic_and_symm_quartic_le
    {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {M : ℕ}
    (X : Link4D (cube4 M) → F.lieAlg) {δ_A : ℝ}
    (hδ0 : 0 ≤ δ_A) (hδ1 : δ_A ≤ 1)
    (hX : ∀ e : Link4D (cube4 M), frobNorm (X e).1 ≤ δ_A)
    (p : Plaquette4D (cube4 M)) :
    (δ_A ≤ 1 / 2 →
      F.wilsonPlaq 1 - F.wilsonPlaq (plaquetteHolonomy4D (faithfulExpConfig F X) p) ≤
        32 * δ_A ^ 2) ∧
    |(F.wilsonPlaq 1 - F.wilsonPlaq (plaquetteHolonomy4D (faithfulExpConfig F X) p)) -
        (1 / 2 : ℝ) * frobNorm (linPlaqCurl (fun e ↦ (X e).1) p) ^ 2| ≤
      120 * δ_A ^ 3 ∧
    |(1 / 2 : ℝ) *
          ((F.wilsonPlaq 1 - F.wilsonPlaq (plaquetteHolonomy4D (faithfulExpConfig F X) p)) +
            (F.wilsonPlaq 1 - F.wilsonPlaq (plaquetteHolonomy4D (faithfulExpConfig F (-X)) p))) -
        (1 / 2 : ℝ) * frobNorm (linPlaqCurl (fun e ↦ (X e).1) p) ^ 2| ≤
      104 * δ_A ^ 4 := by
  have hsmall : δ_A ≤ 1 / 2 →
      F.wilsonPlaq 1 - F.wilsonPlaq (plaquetteHolonomy4D (faithfulExpConfig F X) p) ≤
        32 * δ_A ^ 2 := by
    intro hhalf
    rw [plaq_faithfulExp_twoStep_eq]
    have hexp_sub : ∀ e : Link4D (cube4 M),
        frobNorm (NormedSpace.exp (X e).1 - 1) ≤ 2 * δ_A := by
      intro e
      have h1 := exp_sub_taylorPoly_frobNorm_le (m := 1) le_rfl (X e).1
      have hp1 : expTaylorPoly 1 (X e).1 = 1 := by
        unfold expTaylorPoly
        rw [Finset.sum_range_one]
        simp [Nat.factorial]
      rw [hp1] at h1
      have hf1 : ((Nat.factorial 1 : ℝ)⁻¹) = 1 := by norm_num [Nat.factorial]
      rw [hf1, one_mul, pow_one] at h1
      have hexp2 : Real.exp (frobNorm (X e).1) ≤ 2 :=
        exp_le_two_of_le_half ((hX e).trans hhalf)
      calc frobNorm (NormedSpace.exp (X e).1 - 1)
          ≤ frobNorm (X e).1 * Real.exp (frobNorm (X e).1) := h1
        _ ≤ δ_A * 2 := mul_le_mul (hX e) hexp2 (Real.exp_pos _).le hδ0
        _ = 2 * δ_A := by ring
    have htwo : ∀ e₁ e₂ : Link4D (cube4 M),
        frobNorm (NormedSpace.exp (X e₁).1 * NormedSpace.exp (X e₂).1 - 1) ≤ 4 * δ_A := by
      intro e₁ e₂
      have hid : NormedSpace.exp (X e₁).1 * NormedSpace.exp (X e₂).1 - 1 =
          NormedSpace.exp (X e₁).1 * (NormedSpace.exp (X e₂).1 - 1) +
            (NormedSpace.exp (X e₁).1 - 1) := by
        rw [Matrix.mul_sub, Matrix.mul_one]; abel
      rw [hid]
      have ha := frobNorm_add_le (NormedSpace.exp (X e₁).1 * (NormedSpace.exp (X e₂).1 - 1))
        (NormedSpace.exp (X e₁).1 - 1)
      have hu := frobNorm_unitary_mul_left
        (expUnitary (X e₁).1 (F.hLie_skew _ (X e₁).2)) (NormedSpace.exp (X e₂).1 - 1)
      change frobNorm (NormedSpace.exp (X e₁).1 * (NormedSpace.exp (X e₂).1 - 1)) =
        frobNorm (NormedSpace.exp (X e₂).1 - 1) at hu
      rw [hu] at ha
      linarith [hexp_sub e₁, hexp_sub e₂]
    set D := NormedSpace.exp (X (p.1, p.2.1.1)).1 *
          NormedSpace.exp (X (shiftSite4D p.1 p.2.1.1, p.2.1.2)).1 -
        NormedSpace.exp (X (p.1, p.2.1.2)).1 *
          NormedSpace.exp (X (shiftSite4D p.1 p.2.1.2, p.2.1.1)).1
    have hD_le : frobNorm D ≤ 8 * δ_A := by
      have hid : D =
          (NormedSpace.exp (X (p.1, p.2.1.1)).1 *
              NormedSpace.exp (X (shiftSite4D p.1 p.2.1.1, p.2.1.2)).1 - 1) -
            (NormedSpace.exp (X (p.1, p.2.1.2)).1 *
              NormedSpace.exp (X (shiftSite4D p.1 p.2.1.2, p.2.1.1)).1 - 1) := by
        dsimp only [D]; abel
      rw [hid]
      have hs := frobNorm_sub_le
        (NormedSpace.exp (X (p.1, p.2.1.1)).1 *
          NormedSpace.exp (X (shiftSite4D p.1 p.2.1.1, p.2.1.2)).1 - 1)
        (NormedSpace.exp (X (p.1, p.2.1.2)).1 *
          NormedSpace.exp (X (shiftSite4D p.1 p.2.1.2, p.2.1.1)).1 - 1)
      linarith [htwo (p.1, p.2.1.1) (shiftSite4D p.1 p.2.1.1, p.2.1.2),
        htwo (p.1, p.2.1.2) (shiftSite4D p.1 p.2.1.2, p.2.1.1)]
    have hsq := pow_le_pow_left₀ (frobNorm_nonneg D) hD_le 2
    linarith
  have hexp_decomp : ∀ Y : Link4D (cube4 M) → F.lieAlg,
      (∀ e, frobNorm (Y e).1 ≤ δ_A) →
      let A₁ := (Y (p.1, p.2.1.1)).1
      let A₂ := (Y (shiftSite4D p.1 p.2.1.1, p.2.1.2)).1
      let A₃ := (Y (shiftSite4D p.1 p.2.1.2, p.2.1.1)).1
      let A₄ := (Y (p.1, p.2.1.2)).1
      let C₁ := linPlaqCurl (fun e ↦ (Y e).1) p
      let C₂ := (1 / 2 : ℝ) • ((A₁ ^ 2 + (2 : ℝ) • (A₁ * A₂) + A₂ ^ 2) -
          (A₄ ^ 2 + (2 : ℝ) • (A₄ * A₃) + A₃ ^ 2))
      |(F.wilsonPlaq 1 - F.wilsonPlaq (plaquetteHolonomy4D (faithfulExpConfig F Y) p)) -
          ((1 / 2 : ℝ) * frobNorm C₁ ^ 2 + frobInner C₁ C₂)| ≤
        104 * δ_A ^ 4 ∧
      |frobInner C₁ C₂| ≤ 16 * δ_A ^ 3 := by
    intro Y hY A₁ A₂ A₃ A₄ C₁ C₂
    set D := NormedSpace.exp A₁ * NormedSpace.exp A₂ -
      NormedSpace.exp A₄ * NormedSpace.exp A₃
    set R₃ := (NormedSpace.exp A₁ * NormedSpace.exp A₂ - twoExpQuad 1 A₁ A₂) -
      (NormedSpace.exp A₄ * NormedSpace.exp A₃ - twoExpQuad 1 A₄ A₃)
    have hquad_eq : twoExpQuad 1 A₁ A₂ - twoExpQuad 1 A₄ A₃ = C₁ + C₂ := by
      unfold twoExpQuad
      dsimp only [C₁, C₂, linPlaqCurl, A₁, A₂, A₃, A₄]
      simp only [one_pow, one_smul, one_div]
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
      push_cast
      ring
    have hD_eq : D = C₁ + (C₂ + R₃) := by
      dsimp only [D, R₃]
      rw [← add_assoc, ← hquad_eq]
      abel
    have hC₁_le : frobNorm C₁ ≤ 4 * δ_A := by
      dsimp only [C₁, linPlaqCurl]
      have h1 := frobNorm_sub_le
        (A₁ + A₂ - A₃) A₄
      have h2 := frobNorm_sub_le (A₁ + A₂) A₃
      have h3 := frobNorm_add_le A₁ A₂
      linarith [hY (p.1, p.2.1.1), hY (shiftSite4D p.1 p.2.1.1, p.2.1.2),
        hY (shiftSite4D p.1 p.2.1.2, p.2.1.1), hY (p.1, p.2.1.2)]
    have hC₂_half : ∀ P Q : Matrix (Fin d) (Fin d) ℂ,
        frobNorm P ≤ δ_A → frobNorm Q ≤ δ_A →
        frobNorm (P ^ 2 + (2 : ℝ) • (P * Q) + Q ^ 2) ≤ 4 * δ_A ^ 2 := by
      intro P Q hP hQ
      have hP2 : frobNorm (P ^ 2) ≤ δ_A ^ 2 :=
        (frobNorm_pow_le_of_pos (by omega : 1 ≤ 2) P).trans
          (pow_le_pow_left₀ (frobNorm_nonneg P) hP 2)
      have hQ2 : frobNorm (Q ^ 2) ≤ δ_A ^ 2 :=
        (frobNorm_pow_le_of_pos (by omega : 1 ≤ 2) Q).trans
          (pow_le_pow_left₀ (frobNorm_nonneg Q) hQ 2)
      have hPQ : frobNorm ((2 : ℝ) • (P * Q)) ≤ 2 * δ_A ^ 2 := by
        rw [frobNorm_smul, abs_of_pos zero_lt_two]
        have hm := (frobNorm_mul_le P Q).trans
          (mul_le_mul hP hQ (frobNorm_nonneg Q) hδ0)
        linarith [show δ_A * δ_A = δ_A ^ 2 by ring]
      have hs1 := frobNorm_add_le (P ^ 2 + (2 : ℝ) • (P * Q)) (Q ^ 2)
      have hs2 := frobNorm_add_le (P ^ 2) ((2 : ℝ) • (P * Q))
      linarith
    have hC₂_le : frobNorm C₂ ≤ 4 * δ_A ^ 2 := by
      dsimp only [C₂]
      rw [frobNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hs := frobNorm_sub_le
        (A₁ ^ 2 + (2 : ℝ) • (A₁ * A₂) + A₂ ^ 2)
        (A₄ ^ 2 + (2 : ℝ) • (A₄ * A₃) + A₃ ^ 2)
      have hb1 := hC₂_half A₁ A₂ (hY _) (hY _)
      have hb2 := hC₂_half A₄ A₃ (hY _) (hY _)
      linarith
    have hR₃_le : frobNorm R₃ ≤ 8 * δ_A ^ 3 := by
      dsimp only [R₃]
      have hs := frobNorm_sub_le
        (NormedSpace.exp A₁ * NormedSpace.exp A₂ - twoExpQuad 1 A₁ A₂)
        (NormedSpace.exp A₄ * NormedSpace.exp A₃ - twoExpQuad 1 A₄ A₃)
      have hr1 := exp_mul_exp_sub_twoExpQuad_one_le
        (F.hLie_skew _ (Y (p.1, p.2.1.1)).2) hδ0 hδ1
        (hY (p.1, p.2.1.1)) (hY (shiftSite4D p.1 p.2.1.1, p.2.1.2))
      have hr2 := exp_mul_exp_sub_twoExpQuad_one_le
        (F.hLie_skew _ (Y (p.1, p.2.1.2)).2) hδ0 hδ1
        (hY (p.1, p.2.1.2)) (hY (shiftSite4D p.1 p.2.1.2, p.2.1.1))
      linarith
    have h12 : |frobInner C₁ C₂| ≤ 16 * δ_A ^ 3 := by
      calc |frobInner C₁ C₂|
          ≤ frobNorm C₁ * frobNorm C₂ := abs_frobInner_le_frobNorm_mul _ _
        _ ≤ (4 * δ_A) * (4 * δ_A ^ 2) :=
            mul_le_mul hC₁_le hC₂_le (frobNorm_nonneg _) (by positivity)
        _ = 16 * δ_A ^ 3 := by ring
    have h13 : |frobInner C₁ R₃| ≤ 32 * δ_A ^ 4 := by
      calc |frobInner C₁ R₃|
          ≤ frobNorm C₁ * frobNorm R₃ := abs_frobInner_le_frobNorm_mul _ _
        _ ≤ (4 * δ_A) * (8 * δ_A ^ 3) :=
            mul_le_mul hC₁_le hR₃_le (frobNorm_nonneg _) (by positivity)
        _ = 32 * δ_A ^ 4 := by ring
    have h23_sq : (1 / 2 : ℝ) * frobNorm (C₂ + R₃) ^ 2 ≤ 72 * δ_A ^ 4 := by
      have hδ3_le : δ_A ^ 3 ≤ δ_A ^ 2 := by
        calc δ_A ^ 3 = δ_A ^ 2 * δ_A := by ring
          _ ≤ δ_A ^ 2 * 1 := mul_le_mul_of_nonneg_left hδ1 (by positivity)
          _ = δ_A ^ 2 := mul_one _
      have hsum : frobNorm (C₂ + R₃) ≤ 12 * δ_A ^ 2 := by
        have hs := frobNorm_add_le C₂ R₃
        linarith
      have hsq := pow_le_pow_left₀ (frobNorm_nonneg (C₂ + R₃)) hsum 2
      linarith [show (1 / 2 : ℝ) * (12 * δ_A ^ 2) ^ 2 = 72 * δ_A ^ 4 by ring]
    have hpyth : (1 / 2 : ℝ) * frobNorm D ^ 2 -
        ((1 / 2 : ℝ) * frobNorm C₁ ^ 2 + frobInner C₁ C₂) =
        frobInner C₁ R₃ + (1 / 2 : ℝ) * frobNorm (C₂ + R₃) ^ 2 := by
      rw [hD_eq, ← frobInner_self_eq_frobNorm_sq (C₁ + (C₂ + R₃)),
        frobInner_add_left, frobInner_add_right, frobInner_add_right, frobInner_add_right,
        frobInner_symm (C₂ + R₃) C₁, frobInner_add_right C₁ C₂ R₃,
        frobInner_self_eq_frobNorm_sq C₁, frobInner_self_eq_frobNorm_sq (C₂ + R₃)]
      ring
    rw [plaq_faithfulExp_twoStep_eq]
    change |(1 / 2 : ℝ) * frobNorm D ^ 2 -
      ((1 / 2 : ℝ) * frobNorm C₁ ^ 2 + frobInner C₁ C₂)| ≤ 104 * δ_A ^ 4 ∧ _
    rw [hpyth]
    have habs := abs_add_le (frobInner C₁ R₃) ((1 / 2 : ℝ) * frobNorm (C₂ + R₃) ^ 2)
    rw [abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) * frobNorm (C₂ + R₃) ^ 2)] at habs
    exact ⟨by linarith, h12⟩
  have hneg_norm : ∀ e : Link4D (cube4 M), frobNorm ((-X) e).1 ≤ δ_A := by
    intro e
    change frobNorm (-(X e).1) ≤ δ_A
    rw [frobNorm_neg]
    exact hX e
  obtain ⟨hpos4, hpos3⟩ := hexp_decomp X hX
  obtain ⟨hneg4, _⟩ := hexp_decomp (-X) hneg_norm
  set C₁X := linPlaqCurl (fun e ↦ (X e).1) p
  set C₂X := (1 / 2 : ℝ) •
    (((X (p.1, p.2.1.1)).1 ^ 2 +
        (2 : ℝ) • ((X (p.1, p.2.1.1)).1 * (X (shiftSite4D p.1 p.2.1.1, p.2.1.2)).1) +
        (X (shiftSite4D p.1 p.2.1.1, p.2.1.2)).1 ^ 2) -
      ((X (p.1, p.2.1.2)).1 ^ 2 +
        (2 : ℝ) • ((X (p.1, p.2.1.2)).1 * (X (shiftSite4D p.1 p.2.1.2, p.2.1.1)).1) +
        (X (shiftSite4D p.1 p.2.1.2, p.2.1.1)).1 ^ 2))
  have hcoe_neg : ∀ e : Link4D (cube4 M), ((-X) e).1 = -(X e).1 := fun _ ↦ rfl
  have hC₁_neg : linPlaqCurl (fun e ↦ ((-X) e).1) p = -C₁X := by
    dsimp only [C₁X]
    simp_rw [hcoe_neg]
    unfold linPlaqCurl
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply]
    ring
  have hC₂_neg : (1 / 2 : ℝ) •
      ((((-X) (p.1, p.2.1.1)).1 ^ 2 +
          (2 : ℝ) • (((-X) (p.1, p.2.1.1)).1 * ((-X) (shiftSite4D p.1 p.2.1.1, p.2.1.2)).1) +
          ((-X) (shiftSite4D p.1 p.2.1.1, p.2.1.2)).1 ^ 2) -
        (((-X) (p.1, p.2.1.2)).1 ^ 2 +
          (2 : ℝ) • (((-X) (p.1, p.2.1.2)).1 * ((-X) (shiftSite4D p.1 p.2.1.2, p.2.1.1)).1) +
          ((-X) (shiftSite4D p.1 p.2.1.2, p.2.1.1)).1 ^ 2)) = C₂X := by
    dsimp only [C₂X]
    simp_rw [hcoe_neg]
    simp only [neg_sq, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  rw [hC₁_neg, hC₂_neg, frobNorm_neg, frobInner_neg_left] at hneg4
  have hδ4_le3 : δ_A ^ 4 ≤ δ_A ^ 3 := by
    calc δ_A ^ 4 = δ_A ^ 3 * δ_A := by ring
      _ ≤ δ_A ^ 3 * 1 := mul_le_mul_of_nonneg_left hδ1 (by positivity)
      _ = δ_A ^ 3 := mul_one _
  have hcub : |(F.wilsonPlaq 1 - F.wilsonPlaq (plaquetteHolonomy4D (faithfulExpConfig F X) p)) -
      (1 / 2 : ℝ) * frobNorm C₁X ^ 2| ≤ 120 * δ_A ^ 3 := by
    set E_pos := F.wilsonPlaq 1 - F.wilsonPlaq (plaquetteHolonomy4D (faithfulExpConfig F X) p)
    have hsplit : E_pos - (1 / 2 : ℝ) * frobNorm C₁X ^ 2 =
        (E_pos - ((1 / 2 : ℝ) * frobNorm C₁X ^ 2 + frobInner C₁X C₂X)) +
          frobInner C₁X C₂X := by ring
    rw [hsplit]
    have ha := abs_add_le (E_pos - ((1 / 2 : ℝ) * frobNorm C₁X ^ 2 + frobInner C₁X C₂X))
      (frobInner C₁X C₂X)
    linarith
  have hquart : |(1 / 2 : ℝ) *
        ((F.wilsonPlaq 1 - F.wilsonPlaq (plaquetteHolonomy4D (faithfulExpConfig F X) p)) +
          (F.wilsonPlaq 1 - F.wilsonPlaq (plaquetteHolonomy4D (faithfulExpConfig F (-X)) p))) -
      (1 / 2 : ℝ) * frobNorm C₁X ^ 2| ≤ 104 * δ_A ^ 4 := by
    set E_pos := F.wilsonPlaq 1 - F.wilsonPlaq (plaquetteHolonomy4D (faithfulExpConfig F X) p)
    set E_neg := F.wilsonPlaq 1 - F.wilsonPlaq (plaquetteHolonomy4D (faithfulExpConfig F (-X)) p)
    have havg : (1 / 2 : ℝ) * (E_pos + E_neg) - (1 / 2 : ℝ) * frobNorm C₁X ^ 2 =
        (1 / 2 : ℝ) *
          ((E_pos - ((1 / 2 : ℝ) * frobNorm C₁X ^ 2 + frobInner C₁X C₂X)) +
            (E_neg - ((1 / 2 : ℝ) * frobNorm C₁X ^ 2 + -frobInner C₁X C₂X))) := by ring
    rw [havg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have ha := abs_add_le
      (E_pos - ((1 / 2 : ℝ) * frobNorm C₁X ^ 2 + frobInner C₁X C₂X))
      (E_neg - ((1 / 2 : ℝ) * frobNorm C₁X ^ 2 + -frobInner C₁X C₂X))
    linarith
  exact ⟨hsmall, hcub, hquart⟩

/-- **`SFLC1b` (`faithfulExpConfig_smallField_and_wilsonAction4D_quadratic_expansion`):**
    For any `F : FaithfulGaugeCarrier G d`, `[NeZero M]`, `X : Link4D (cube4 M) → F.lieAlg`, and
    `0 ≤ δ_A ≤ 1` with `∀ e, frobNorm (X e).1 ≤ δ_A`:
    1. When `δ_A ≤ 1 / 2` and `32 * δ_A ^ 2 < ε`, both `faithfulExpConfig F X` and
       `faithfulExpConfig F (-X)` belong to `globalPlaqSmallFieldEvent F ε M`.
    2. Single-configuration quadratic expansions (`0 ≤ β`): `wilsonAction4D` deficit matches
       `(β / 2) * ∑_p ‖linPlaqCurl X p‖_F²` within `720 * β * M^4 * δ_A^3`, and
       `1 - plaqCubeCellField F.wilsonPlaq z (faithfulExpConfig F X)` matches
       `quadCubeCurvField F z X` within `(120 / d) * δ_A^3`.
    3. **`±X`-symmetrized pure quartic expansions (`0 ≤ β`):** averaging `X` and `-X`
       cancels the
       3-gluon cubic cross term `<C₁(X), C₂(X)>_F` identically, matching
       `(β / 2) * ∑_p ‖linPlaqCurl X p‖_F²` within `624 * β * M^4 * δ_A^4` and
       `quadCubeCurvField F z X` within `(104 / d) * δ_A^4`. -/
theorem faithfulExpConfig_smallField_and_wilsonAction4D_quadratic_expansion
    {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {M : ℕ} [NeZero M]
    (X : Link4D (cube4 M) → F.lieAlg) {δ_A : ℝ}
    (hδ0 : 0 ≤ δ_A) (hδ1 : δ_A ≤ 1)
    (hX : ∀ e : Link4D (cube4 M), frobNorm (X e).1 ≤ δ_A) :
    (∀ {ε : ℝ}, δ_A ≤ 1 / 2 → 32 * δ_A ^ 2 < ε →
      faithfulExpConfig F X ∈ globalPlaqSmallFieldEvent F ε M ∧
      faithfulExpConfig F (-X) ∈ globalPlaqSmallFieldEvent F ε M) ∧
    (∀ {β : ℝ}, 0 ≤ β →
      |(wilsonAction4D F.wilsonPlaq β (fun _ : Link4D (cube4 M) ↦ 1) -
          wilsonAction4D F.wilsonPlaq β (faithfulExpConfig F X)) -
        (β / 2) * ∑ p : Plaquette4D (cube4 M),
          frobNorm (linPlaqCurl (fun e ↦ (X e).1) p) ^ 2| ≤
        720 * β * (M : ℝ) ^ 4 * δ_A ^ 3 ∧
      |(1 / 2 : ℝ) *
          ((wilsonAction4D F.wilsonPlaq β (fun _ : Link4D (cube4 M) ↦ 1) -
              wilsonAction4D F.wilsonPlaq β (faithfulExpConfig F X)) +
            (wilsonAction4D F.wilsonPlaq β (fun _ : Link4D (cube4 M) ↦ 1) -
              wilsonAction4D F.wilsonPlaq β (faithfulExpConfig F (-X)))) -
        (β / 2) * ∑ p : Plaquette4D (cube4 M),
          frobNorm (linPlaqCurl (fun e ↦ (X e).1) p) ^ 2| ≤
        624 * β * (M : ℝ) ^ 4 * δ_A ^ 4) ∧
    (∀ z : Site4D (cube4 M),
      |(1 - plaqCubeCellField F.wilsonPlaq z (faithfulExpConfig F X)) -
          quadCubeCurvField F z X| ≤
        (120 / (d : ℝ)) * δ_A ^ 3 ∧
      |(1 / 2 : ℝ) *
          ((1 - plaqCubeCellField F.wilsonPlaq z (faithfulExpConfig F X)) +
            (1 - plaqCubeCellField F.wilsonPlaq z (faithfulExpConfig F (-X)))) -
        quadCubeCurvField F z X| ≤
        (104 / (d : ℝ)) * δ_A ^ 4) := by
  have hneg_norm : ∀ e : Link4D (cube4 M), frobNorm ((-X) e).1 ≤ δ_A := by
    intro e
    change frobNorm (-(X e).1) ≤ δ_A
    rw [frobNorm_neg]
    exact hX e
  have hhol_one : ∀ p : Plaquette4D (cube4 M),
      plaquetteHolonomy4D (fun _ : Link4D (cube4 M) ↦ (1 : G)) p = 1 := by
    intro p; unfold plaquetteHolonomy4D; simp
  refine ⟨fun {ε} hhalf hlt ↦ ⟨fun p ↦ ?_, fun p ↦ ?_⟩,
    fun {β} hβ ↦ ⟨?_, ?_⟩, fun z ↦ ⟨?_, ?_⟩⟩
  · exact lt_of_le_of_lt
      ((single_plaq_cubic_and_symm_quartic_le F X hδ0 hδ1 hX p).1 hhalf) hlt
  · exact lt_of_le_of_lt
      ((single_plaq_cubic_and_symm_quartic_le F (-X) hδ0 hδ1 hneg_norm p).1 hhalf) hlt
  · have hrew : (wilsonAction4D F.wilsonPlaq β (fun _ : Link4D (cube4 M) ↦ 1) -
          wilsonAction4D F.wilsonPlaq β (faithfulExpConfig F X)) -
        (β / 2) * ∑ p : Plaquette4D (cube4 M),
          frobNorm (linPlaqCurl (fun e ↦ (X e).1) p) ^ 2 =
        β * ∑ p : Plaquette4D (cube4 M),
          ((F.wilsonPlaq 1 - F.wilsonPlaq (plaquetteHolonomy4D (faithfulExpConfig F X) p)) -
            (1 / 2 : ℝ) * frobNorm (linPlaqCurl (fun e ↦ (X e).1) p) ^ 2) := by
      unfold wilsonAction4D
      have h1 : (∑ p : Plaquette4D (cube4 M),
          F.wilsonPlaq (plaquetteHolonomy4D (fun _ : Link4D (cube4 M) ↦ 1) p)) =
          ∑ _p : Plaquette4D (cube4 M), F.wilsonPlaq 1 :=
        Finset.sum_congr rfl fun p _ ↦ by rw [hhol_one p]
      rw [h1]
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun p _ ↦ by ring
    rw [hrew, abs_mul, abs_of_nonneg hβ]
    have hsum_le : |∑ p : Plaquette4D (cube4 M),
          ((F.wilsonPlaq 1 - F.wilsonPlaq (plaquetteHolonomy4D (faithfulExpConfig F X) p)) -
            (1 / 2 : ℝ) * frobNorm (linPlaqCurl (fun e ↦ (X e).1) p) ^ 2)| ≤
        6 * (M : ℝ) ^ 4 * (120 * δ_A ^ 3) := by
      calc |∑ p : Plaquette4D (cube4 M), _|
          ≤ ∑ p : Plaquette4D (cube4 M), |_ - _| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p : Plaquette4D (cube4 M), 120 * δ_A ^ 3 :=
            Finset.sum_le_sum fun p _ ↦
              (single_plaq_cubic_and_symm_quartic_le F X hδ0 hδ1 hX p).2.1
        _ = 6 * (M : ℝ) ^ 4 * (120 * δ_A ^ 3) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_plaquette4D_cube4_real M]
    have hm := mul_le_mul_of_nonneg_left hsum_le hβ
    linarith
  · have hrew : (1 / 2 : ℝ) *
          ((wilsonAction4D F.wilsonPlaq β (fun _ : Link4D (cube4 M) ↦ 1) -
              wilsonAction4D F.wilsonPlaq β (faithfulExpConfig F X)) +
            (wilsonAction4D F.wilsonPlaq β (fun _ : Link4D (cube4 M) ↦ 1) -
              wilsonAction4D F.wilsonPlaq β (faithfulExpConfig F (-X)))) -
        (β / 2) * ∑ p : Plaquette4D (cube4 M),
          frobNorm (linPlaqCurl (fun e ↦ (X e).1) p) ^ 2 =
        β * ∑ p : Plaquette4D (cube4 M),
          ((1 / 2 : ℝ) *
              ((F.wilsonPlaq 1 - F.wilsonPlaq (plaquetteHolonomy4D (faithfulExpConfig F X) p)) +
                (F.wilsonPlaq 1 -
                  F.wilsonPlaq (plaquetteHolonomy4D (faithfulExpConfig F (-X)) p))) -
            (1 / 2 : ℝ) * frobNorm (linPlaqCurl (fun e ↦ (X e).1) p) ^ 2) := by
      unfold wilsonAction4D
      have h1 : (∑ p : Plaquette4D (cube4 M),
          F.wilsonPlaq (plaquetteHolonomy4D (fun _ : Link4D (cube4 M) ↦ 1) p)) =
          ∑ _p : Plaquette4D (cube4 M), F.wilsonPlaq 1 :=
        Finset.sum_congr rfl fun p _ ↦ by rw [hhol_one p]
      rw [h1]
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ ↦ by ring
    rw [hrew, abs_mul, abs_of_nonneg hβ]
    set g_q : Plaquette4D (cube4 M) → ℝ := fun p ↦
      (1 / 2 : ℝ) *
          ((F.wilsonPlaq 1 - F.wilsonPlaq (plaquetteHolonomy4D (faithfulExpConfig F X) p)) +
            (F.wilsonPlaq 1 - F.wilsonPlaq (plaquetteHolonomy4D (faithfulExpConfig F (-X)) p))) -
        (1 / 2 : ℝ) * frobNorm (linPlaqCurl (fun e ↦ (X e).1) p) ^ 2
    have hsum_le : |∑ p : Plaquette4D (cube4 M), g_q p| ≤
        6 * (M : ℝ) ^ 4 * (104 * δ_A ^ 4) := by
      calc |∑ p : Plaquette4D (cube4 M), g_q p|
          ≤ ∑ p : Plaquette4D (cube4 M), |g_q p| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p : Plaquette4D (cube4 M), 104 * δ_A ^ 4 :=
            Finset.sum_le_sum fun p _ ↦
              (single_plaq_cubic_and_symm_quartic_le F X hδ0 hδ1 hX p).2.2
        _ = 6 * (M : ℝ) ^ 4 * (104 * δ_A ^ 4) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_plaquette4D_cube4_real M]
    have hm := mul_le_mul_of_nonneg_left hsum_le hβ
    linarith
  · have hd_pos : (0 : ℝ) < (d : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_two F.two_le_dim)
    have hone : F.wilsonPlaq 1 = (d : ℝ) := charPlaq_one_dim F.rep
    have hcell : ∀ U : Link4D (cube4 M) → G,
        1 - plaqCubeCellField F.wilsonPlaq z U =
          (∑ f : CubeFace4D,
            (F.wilsonPlaq 1 -
              F.wilsonPlaq (plaquetteHolonomy4D U (cubeShiftSite z f.1.1, f.1.2)))) /
            (24 * (d : ℝ)) := by
      intro U
      unfold plaqCubeCellField
      rw [hone, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_cubeFace4D,
        nsmul_eq_mul, Nat.cast_ofNat, sub_div,
        div_self (mul_ne_zero (by norm_num) hd_pos.ne')]
    rw [hcell (faithfulExpConfig F X)]
    unfold quadCubeCurvField
    have hrew : (∑ f : CubeFace4D,
          (F.wilsonPlaq 1 -
            F.wilsonPlaq
              (plaquetteHolonomy4D (faithfulExpConfig F X) (cubeShiftSite z f.1.1, f.1.2)))) /
          (24 * (d : ℝ)) -
        (1 / (48 * (d : ℝ))) * ∑ f : CubeFace4D,
          frobNorm (linPlaqCurl (fun e ↦ (X e).1) (cubeShiftSite z f.1.1, f.1.2)) ^ 2 =
        (∑ f : CubeFace4D,
          ((F.wilsonPlaq 1 -
              F.wilsonPlaq
                (plaquetteHolonomy4D (faithfulExpConfig F X) (cubeShiftSite z f.1.1, f.1.2))) -
            (1 / 2 : ℝ) *
              frobNorm (linPlaqCurl (fun e ↦ (X e).1) (cubeShiftSite z f.1.1, f.1.2)) ^ 2)) /
          (24 * (d : ℝ)) := by
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [one_div_mul_eq_div, div_sub_div _ _ (by positivity) (by positivity),
        div_eq_div_iff (by positivity) (by positivity)]
      ring
    rw [hrew, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 24 * (d : ℝ))]
    set g_c3 : CubeFace4D → ℝ := fun f ↦
      (F.wilsonPlaq 1 -
          F.wilsonPlaq
            (plaquetteHolonomy4D (faithfulExpConfig F X) (cubeShiftSite z f.1.1, f.1.2))) -
        (1 / 2 : ℝ) *
          frobNorm (linPlaqCurl (fun e ↦ (X e).1) (cubeShiftSite z f.1.1, f.1.2)) ^ 2
    have hsum_le : |∑ f : CubeFace4D, g_c3 f| ≤ 24 * (120 * δ_A ^ 3) := by
      calc |∑ f : CubeFace4D, g_c3 f|
          ≤ ∑ f : CubeFace4D, |g_c3 f| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _f : CubeFace4D, 120 * δ_A ^ 3 :=
            Finset.sum_le_sum fun f _ ↦
              (single_plaq_cubic_and_symm_quartic_le F X hδ0 hδ1 hX
                (cubeShiftSite z f.1.1, f.1.2)).2.1
        _ = 24 * (120 * δ_A ^ 3) := by
            rw [Finset.sum_const, Finset.card_univ, card_cubeFace4D, nsmul_eq_mul]
            ring
    calc |∑ f : CubeFace4D, g_c3 f| / (24 * (d : ℝ))
        ≤ (24 * (120 * δ_A ^ 3)) / (24 * (d : ℝ)) :=
          div_le_div_of_nonneg_right hsum_le (by positivity)
      _ = (120 / (d : ℝ)) * δ_A ^ 3 := by field_simp [hd_pos.ne']
  · have hd_pos : (0 : ℝ) < (d : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_two F.two_le_dim)
    have hone : F.wilsonPlaq 1 = (d : ℝ) := charPlaq_one_dim F.rep
    have hcell : ∀ U : Link4D (cube4 M) → G,
        1 - plaqCubeCellField F.wilsonPlaq z U =
          (∑ f : CubeFace4D,
            (F.wilsonPlaq 1 -
              F.wilsonPlaq (plaquetteHolonomy4D U (cubeShiftSite z f.1.1, f.1.2)))) /
            (24 * (d : ℝ)) := by
      intro U
      unfold plaqCubeCellField
      rw [hone, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_cubeFace4D,
        nsmul_eq_mul, Nat.cast_ofNat, sub_div,
        div_self (mul_ne_zero (by norm_num) hd_pos.ne')]
    rw [hcell (faithfulExpConfig F X), hcell (faithfulExpConfig F (-X))]
    unfold quadCubeCurvField
    have hrew : (1 / 2 : ℝ) *
          ((∑ f : CubeFace4D,
              (F.wilsonPlaq 1 - F.wilsonPlaq
                (plaquetteHolonomy4D (faithfulExpConfig F X) (cubeShiftSite z f.1.1, f.1.2)))) /
              (24 * (d : ℝ)) +
            (∑ f : CubeFace4D,
              (F.wilsonPlaq 1 - F.wilsonPlaq
                (plaquetteHolonomy4D (faithfulExpConfig F (-X)) (cubeShiftSite z f.1.1, f.1.2)))) /
              (24 * (d : ℝ))) -
        (1 / (48 * (d : ℝ))) * ∑ f : CubeFace4D,
          frobNorm (linPlaqCurl (fun e ↦ (X e).1) (cubeShiftSite z f.1.1, f.1.2)) ^ 2 =
        (∑ f : CubeFace4D,
          ((1 / 2 : ℝ) *
              ((F.wilsonPlaq 1 - F.wilsonPlaq
                  (plaquetteHolonomy4D (faithfulExpConfig F X) (cubeShiftSite z f.1.1, f.1.2))) +
                (F.wilsonPlaq 1 - F.wilsonPlaq
                  (plaquetteHolonomy4D (faithfulExpConfig F (-X))
                    (cubeShiftSite z f.1.1, f.1.2)))) -
            (1 / 2 : ℝ) *
              frobNorm (linPlaqCurl (fun e ↦ (X e).1) (cubeShiftSite z f.1.1, f.1.2)) ^ 2)) /
          (24 * (d : ℝ)) := by
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]
      field_simp [hd_pos.ne']
      ring
    rw [hrew, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 24 * (d : ℝ))]
    set g_c4 : CubeFace4D → ℝ := fun f ↦
      (1 / 2 : ℝ) *
          ((F.wilsonPlaq 1 - F.wilsonPlaq
              (plaquetteHolonomy4D (faithfulExpConfig F X) (cubeShiftSite z f.1.1, f.1.2))) +
            (F.wilsonPlaq 1 - F.wilsonPlaq
              (plaquetteHolonomy4D (faithfulExpConfig F (-X))
                (cubeShiftSite z f.1.1, f.1.2)))) -
        (1 / 2 : ℝ) *
          frobNorm (linPlaqCurl (fun e ↦ (X e).1) (cubeShiftSite z f.1.1, f.1.2)) ^ 2
    have hsum_le : |∑ f : CubeFace4D, g_c4 f| ≤ 24 * (104 * δ_A ^ 4) := by
      calc |∑ f : CubeFace4D, g_c4 f|
          ≤ ∑ f : CubeFace4D, |g_c4 f| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _f : CubeFace4D, 104 * δ_A ^ 4 :=
            Finset.sum_le_sum fun f _ ↦
              (single_plaq_cubic_and_symm_quartic_le F X hδ0 hδ1 hX
                (cubeShiftSite z f.1.1, f.1.2)).2.2
        _ = 24 * (104 * δ_A ^ 4) := by
            rw [Finset.sum_const, Finset.card_univ, card_cubeFace4D, nsmul_eq_mul]
            ring
    calc |∑ f : CubeFace4D, g_c4 f| / (24 * (d : ℝ))
        ≤ (24 * (104 * δ_A ^ 4)) / (24 * (d : ℝ)) :=
          div_le_div_of_nonneg_right hsum_le (by positivity)
      _ = (104 / (d : ℝ)) * δ_A ^ 4 := by field_simp [hd_pos.ne']

/-- **`SFLC1c` (`scaled_sqrtBeta_action_and_curvedHaar_linkProd_bounds`):**
    Canonical weak-coupling fluctuation scaling `X_β(e) = (1 / √β) • B(e)`
    (`‖B(e)‖_F ≤ R_B`):
    1. Across all 20 `FaithfulGaugeCarrier` families, when `max 1 ((2 * R_B) ^ 2) ≤ β` and
       `(32 * R_B ^ 2) ^ 2 < β`, `faithfulExpConfig F ((1 / √β) • B)` lies in
       `globalPlaqSmallFieldEvent F (1 / √β) M`, the quadratic Maxwell action
       `(β / 2) * ∑_p ‖linPlaqCurl X_β p‖_F² = (1 / 2) * ∑_p ‖linPlaqCurl B p‖_F²`
       is
       `β`-independent, single-configuration action error is `≤ 720 * M^4 * R_B^3 / √β`, and
       `±B`-symmetrized action error is `≤ 624 * M^4 * R_B^4 / β`.
    2. For every compact connected simple Lie group `(G, L)`, `SmallFieldBrascampLiebFibre4D`
       and `OneLoopBackgroundDetShift4D` provide `r_haar, C_haar > 0` such that whenever
       `0 < β` and `(R_B / r_haar) ^ 2 ≤ β`, the curved-Haar link product Jacobian on `cube4 M`
       satisfies `0 ≤ -log(∏_e haarExpJacobian ((1 / √β) • B_e)) ≤
       (killingRatio L / 4) * M^4 *
       R_B^2 / β` and matches `-(killingRatio L / (24 * β)) * ∑_e ‖B_e‖_F²` within
       `4 * C_haar * M^4 * R_B^4 / β^2`. -/
theorem scaled_sqrtBeta_action_and_curvedHaar_linkProd_bounds
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (L : IsCompactConnectedSimpleLieGroup G) :
    (∀ {M : ℕ} [NeZero M] (B : Link4D (cube4 M) → F.lieAlg) {R_B β : ℝ},
      0 ≤ R_B →
      (∀ e : Link4D (cube4 M), frobNorm (B e).1 ≤ R_B) →
      max 1 ((2 * R_B) ^ 2) ≤ β →
      (32 * R_B ^ 2) ^ 2 < β →
      faithfulExpConfig F (fun e ↦ (1 / Real.sqrt β) • B e) ∈
        globalPlaqSmallFieldEvent F (1 / Real.sqrt β) M ∧
      (β / 2) * (∑ p : Plaquette4D (cube4 M),
          frobNorm (linPlaqCurl (fun e ↦ ((1 / Real.sqrt β) • B e).1) p) ^ 2) =
        (1 / 2 : ℝ) * ∑ p : Plaquette4D (cube4 M),
          frobNorm (linPlaqCurl (fun e ↦ (B e).1) p) ^ 2 ∧
      |(wilsonAction4D F.wilsonPlaq β (fun _ : Link4D (cube4 M) ↦ 1) -
          wilsonAction4D F.wilsonPlaq β
            (faithfulExpConfig F (fun e ↦ (1 / Real.sqrt β) • B e))) -
        (1 / 2 : ℝ) * ∑ p : Plaquette4D (cube4 M),
          frobNorm (linPlaqCurl (fun e ↦ (B e).1) p) ^ 2| ≤
        720 * (M : ℝ) ^ 4 * R_B ^ 3 / Real.sqrt β ∧
      |(1 / 2 : ℝ) *
          ((wilsonAction4D F.wilsonPlaq β (fun _ : Link4D (cube4 M) ↦ 1) -
              wilsonAction4D F.wilsonPlaq β
                (faithfulExpConfig F (fun e ↦ (1 / Real.sqrt β) • B e))) +
            (wilsonAction4D F.wilsonPlaq β (fun _ : Link4D (cube4 M) ↦ 1) -
              wilsonAction4D F.wilsonPlaq β
                (faithfulExpConfig F (fun e ↦ -((1 / Real.sqrt β) • B e))))) -
        (1 / 2 : ℝ) * ∑ p : Plaquette4D (cube4 M),
          frobNorm (linPlaqCurl (fun e ↦ (B e).1) p) ^ 2| ≤
        624 * (M : ℝ) ^ 4 * R_B ^ 4 / β) ∧
    (∃ (r_haar C_haar : ℝ), 0 < r_haar ∧ 0 < C_haar ∧
      ∀ {M : ℕ} [NeZero M]
        (B : Link4D (cube4 M) → lieTangent (carrierRange L) (isClosed_carrierRange L))
        {R_B β : ℝ},
        0 ≤ R_B → 0 < β → (R_B / r_haar) ^ 2 ≤ β →
        (∀ e : Link4D (cube4 M), frobNorm (B e).1 ≤ R_B) →
        0 ≤ -Real.log (∏ e : Link4D (cube4 M),
            haarExpJacobian ((1 / Real.sqrt β) • B e)) ∧
        -Real.log (∏ e : Link4D (cube4 M),
            haarExpJacobian ((1 / Real.sqrt β) • B e)) ≤
          (killingRatio L / 4) * (M : ℝ) ^ 4 * R_B ^ 2 / β ∧
        |Real.log (∏ e : Link4D (cube4 M),
              haarExpJacobian ((1 / Real.sqrt β) • B e)) +
            (killingRatio L / (24 * β)) *
              ∑ e : Link4D (cube4 M), frobNorm (B e).1 ^ 2| ≤
          4 * C_haar * (M : ℝ) ^ 4 * R_B ^ 4 / β ^ 2) := by
  refine ⟨fun {M} _ B {R_B β} hRB hB hβ_max hβ_sf ↦ ?_, ?_⟩
  · have hβ1 : 1 ≤ β := le_trans (le_max_left _ _) hβ_max
    have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ1
    have hsq_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ_pos
    set δ_A : ℝ := R_B / Real.sqrt β
    have hδ0 : 0 ≤ δ_A := div_nonneg hRB hsq_pos.le
    have h2RB : (2 * R_B) ^ 2 ≤ β := le_trans (le_max_right _ _) hβ_max
    have hδ_half : δ_A ≤ 1 / 2 := by
      dsimp only [δ_A]
      rw [div_le_div_iff₀ hsq_pos zero_lt_two, one_mul]
      have h1 := Real.sqrt_le_sqrt h2RB
      rw [Real.sqrt_sq (by positivity)] at h1
      linarith
    have hδ1 : δ_A ≤ 1 := hδ_half.trans (by norm_num)
    have hX_le : ∀ e : Link4D (cube4 M), frobNorm ((1 / Real.sqrt β) • B e).1 ≤ δ_A := by
      intro e
      rw [Submodule.coe_smul_of_tower, frobNorm_smul, abs_of_pos (one_div_pos.mpr hsq_pos)]
      calc (1 / Real.sqrt β) * frobNorm (B e).1
          ≤ (1 / Real.sqrt β) * R_B := mul_le_mul_of_nonneg_left (hB e) (by positivity)
        _ = δ_A := by dsimp only [δ_A]; ring
    have h32_lt : 32 * δ_A ^ 2 < 1 / Real.sqrt β := by
      dsimp only [δ_A]
      have hsq_lt : 32 * R_B ^ 2 < Real.sqrt β := by
        have h1 := Real.sqrt_lt_sqrt (by positivity) hβ_sf
        rwa [Real.sqrt_sq (by positivity)] at h1
      have hβ_eq : (Real.sqrt β) ^ 2 = β := Real.sq_sqrt hβ_pos.le
      rw [div_pow, hβ_eq, ← mul_div_assoc, div_lt_div_iff₀ hβ_pos hsq_pos]
      have hm := mul_lt_mul_of_pos_right hsq_lt hsq_pos
      have hr : Real.sqrt β * Real.sqrt β = β := Real.mul_self_sqrt hβ_pos.le
      linarith
    have hexp := faithfulExpConfig_smallField_and_wilsonAction4D_quadratic_expansion
      F (fun e ↦ (1 / Real.sqrt β) • B e) hδ0 hδ1 hX_le
    have hquad_scale : (β / 2) * (∑ p : Plaquette4D (cube4 M),
          frobNorm (linPlaqCurl (fun e ↦ ((1 / Real.sqrt β) • B e).1) p) ^ 2) =
        (1 / 2 : ℝ) * ∑ p : Plaquette4D (cube4 M),
          frobNorm (linPlaqCurl (fun e ↦ (B e).1) p) ^ 2 := by
      have hterm : ∀ p : Plaquette4D (cube4 M),
          frobNorm (linPlaqCurl (fun e ↦ ((1 / Real.sqrt β) • B e).1) p) ^ 2 =
            (1 / β) * frobNorm (linPlaqCurl (fun e ↦ (B e).1) p) ^ 2 := by
        intro p
        have hcurl : linPlaqCurl (fun e ↦ ((1 / Real.sqrt β) • B e).1) p =
            (1 / Real.sqrt β) • linPlaqCurl (fun e ↦ (B e).1) p := by
          unfold linPlaqCurl
          simp only [Submodule.coe_smul_of_tower, smul_add, smul_sub]
        rw [hcurl, frobNorm_smul, abs_of_pos (one_div_pos.mpr hsq_pos), mul_pow,
          _root_.one_div_pow, Real.sq_sqrt hβ_pos.le]
      simp_rw [hterm, ← Finset.mul_sum]
      field_simp [hβ_pos.ne']
    have hc3_eq : 720 * β * (M : ℝ) ^ 4 * δ_A ^ 3 =
        720 * (M : ℝ) ^ 4 * R_B ^ 3 / Real.sqrt β := by
      dsimp only [δ_A]
      have hsq3 : (Real.sqrt β) ^ 3 = β * Real.sqrt β := by
        calc (Real.sqrt β) ^ 3 = (Real.sqrt β) ^ 2 * Real.sqrt β := by ring
          _ = β * Real.sqrt β := by rw [Real.sq_sqrt hβ_pos.le]
      rw [div_pow, hsq3, ← mul_div_assoc,
        div_eq_div_iff (mul_ne_zero hβ_pos.ne' hsq_pos.ne') hsq_pos.ne']
      ring
    have hc4_eq : 624 * β * (M : ℝ) ^ 4 * δ_A ^ 4 =
        624 * (M : ℝ) ^ 4 * R_B ^ 4 / β := by
      dsimp only [δ_A]
      rw [div_pow]
      have hβ4 : (Real.sqrt β) ^ 4 = β ^ 2 := by
        calc (Real.sqrt β) ^ 4 = ((Real.sqrt β) ^ 2) ^ 2 := by ring
          _ = β ^ 2 := by rw [Real.sq_sqrt hβ_pos.le]
      rw [hβ4]
      field_simp [hβ_pos.ne']
    obtain ⟨hcub, hquart⟩ := hexp.2.1 hβ_pos.le
    rw [hquad_scale, hc3_eq] at hcub
    rw [hquad_scale, hc4_eq] at hquart
    exact ⟨(hexp.1 hδ_half h32_lt).1, hquad_scale, hcub, hquart⟩
  · obtain ⟨r_w, hr_w_pos, hr_w_chart, hwell⟩ :=
      SmallFieldBrascampLiebFibre4D.curved_haar_smallBall_quadratic_well L
    obtain ⟨C_h, hC_h_pos, hprod_exp⟩ := haarExpJacobian_prod_quadratic_expansion L
    have hr_tenth : r_w ≤ 1 / 10 :=
      hr_w_chart.trans (haarChartRadius_le_tenth (carrierRange L) (isClosed_carrierRange L))
    refine ⟨r_w, C_h, hr_w_pos, hC_h_pos, fun {M} _ B {R_B β} hRB hβ_pos hβ_haar hB ↦ ?_⟩
    have hsq_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ_pos
    have hRB_le : R_B / Real.sqrt β ≤ r_w := by
      have h1 := Real.sqrt_le_sqrt hβ_haar
      rw [Real.sqrt_sq (div_nonneg hRB hr_w_pos.le), div_le_iff₀ hr_w_pos] at h1
      rw [div_le_iff₀ hsq_pos]
      linarith
    let A : Link4D (cube4 M) → lieTangent (carrierRange L) (isClosed_carrierRange L) :=
      fun e ↦ (1 / Real.sqrt β) • B e
    have hA_norm : ∀ e : Link4D (cube4 M),
        frobNorm (A e).1 = frobNorm (B e).1 / Real.sqrt β := by
      intro e
      dsimp only [A]
      rw [Submodule.coe_smul_of_tower, frobNorm_smul, abs_of_pos (one_div_pos.mpr hsq_pos)]
      ring
    have hA_rw : ∀ e : Link4D (cube4 M), frobNorm (A e).1 ≤ r_w := fun e ↦ by
      rw [hA_norm e]
      exact (div_le_div_of_nonneg_right (hB e) hsq_pos.le).trans hRB_le
    have hA_tenth : ∀ e : Link4D (cube4 M), frobNorm (A e).1 ≤ 1 / 10 :=
      fun e ↦ (hA_rw e).trans hr_tenth
    have hJ_pos : ∀ e ∈ (Finset.univ : Finset (Link4D (cube4 M))), 0 < haarExpJacobian (A e) :=
      fun e _ ↦ haarExpJacobian_pos (hA_tenth e)
    have hlog_neg : -Real.log (∏ e : Link4D (cube4 M), haarExpJacobian (A e)) =
        ∑ e : Link4D (cube4 M), (-Real.log (haarExpJacobian (A e))) := by
      rw [Real.log_prod fun e he ↦ (hJ_pos e he).ne', Finset.sum_neg_distrib]
    have hnn : 0 ≤ -Real.log (∏ e : Link4D (cube4 M), haarExpJacobian (A e)) := by
      rw [hlog_neg]
      refine Finset.sum_nonneg fun e _ ↦ ?_
      have hk := killingRatio_pos L
      exact le_trans (by positivity) (hwell (A e) (hA_rw e)).1
    have hup : -Real.log (∏ e : Link4D (cube4 M), haarExpJacobian (A e)) ≤
        (killingRatio L / 4) * (M : ℝ) ^ 4 * R_B ^ 2 / β := by
      rw [hlog_neg]
      have hk_pos := killingRatio_pos L
      calc ∑ e : Link4D (cube4 M), (-Real.log (haarExpJacobian (A e)))
          ≤ ∑ e : Link4D (cube4 M), (killingRatio L / 16) * frobNorm (A e).1 ^ 2 :=
            Finset.sum_le_sum fun e _ ↦ (hwell (A e) (hA_rw e)).2.1
        _ ≤ ∑ _e : Link4D (cube4 M), (killingRatio L / 16) * (R_B / Real.sqrt β) ^ 2 := by
            refine Finset.sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [hA_norm e]
            exact pow_le_pow_left₀ (div_nonneg (frobNorm_nonneg _) hsq_pos.le)
              (div_le_div_of_nonneg_right (hB e) hsq_pos.le) 2
        _ = (killingRatio L / 4) * (M : ℝ) ^ 4 * R_B ^ 2 / β := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_link4D_cube4_real M,
              div_pow, Real.sq_sqrt hβ_pos.le]
            ring
    have hexp_q := hprod_exp A hA_tenth
    have hsum_sq : (killingRatio L / 24) * (∑ e : Link4D (cube4 M), frobNorm (A e).1 ^ 2) =
        (killingRatio L / (24 * β)) * ∑ e : Link4D (cube4 M), frobNorm (B e).1 ^ 2 := by
      have ht : ∀ e : Link4D (cube4 M), frobNorm (A e).1 ^ 2 = frobNorm (B e).1 ^ 2 / β := by
        intro e
        rw [hA_norm e, div_pow, Real.sq_sqrt hβ_pos.le]
      simp_rw [ht, ← Finset.sum_div]
      ring
    have hsum_fourth : C_h * (∑ e : Link4D (cube4 M), frobNorm (A e).1 ^ 4) ≤
        4 * C_h * (M : ℝ) ^ 4 * R_B ^ 4 / β ^ 2 := by
      have hβ4 : (Real.sqrt β) ^ 4 = β ^ 2 := by
        calc (Real.sqrt β) ^ 4 = ((Real.sqrt β) ^ 2) ^ 2 := by ring
          _ = β ^ 2 := by rw [Real.sq_sqrt hβ_pos.le]
      have hle4 : (∑ e : Link4D (cube4 M), frobNorm (A e).1 ^ 4) ≤
          4 * (M : ℝ) ^ 4 * (R_B ^ 4 / β ^ 2) := by
        calc ∑ e : Link4D (cube4 M), frobNorm (A e).1 ^ 4
            ≤ ∑ _e : Link4D (cube4 M), (R_B / Real.sqrt β) ^ 4 := by
              refine Finset.sum_le_sum fun e _ ↦ ?_
              rw [hA_norm e]
              exact pow_le_pow_left₀ (div_nonneg (frobNorm_nonneg _) hsq_pos.le)
                (div_le_div_of_nonneg_right (hB e) hsq_pos.le) 4
          _ = 4 * (M : ℝ) ^ 4 * (R_B ^ 4 / β ^ 2) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_link4D_cube4_real M,
                div_pow, hβ4]
      calc C_h * ∑ e : Link4D (cube4 M), frobNorm (A e).1 ^ 4
          ≤ C_h * (4 * (M : ℝ) ^ 4 * (R_B ^ 4 / β ^ 2)) :=
            mul_le_mul_of_nonneg_left hle4 hC_h_pos.le
        _ = 4 * C_h * (M : ℝ) ^ 4 * R_B ^ 4 / β ^ 2 := by ring
    rw [hsum_sq] at hexp_q
    exact ⟨hnn, hup, hexp_q.trans hsum_fourth⟩

/-!
## Section 2 (`SFLC2`): Fixed-Octave Torus-Wrap Bounds, Exact `π⁴`-Cancelling `6 × 6` Wick Trace
Coulomb Match, and Reduction of `hsmallField_laplace`
-/

/-- Quadratic Gaussian Wick 2-point correlator `(1 / (12 * d * c_R * β))^2 * (2 * N_g) *
    Tr(M_lat * M_latᵀ)` associated to a `6 × 6` lattice curvature propagator covariance
    `M_lat`. -/
def gaussianCurvWickSiteCorr4D
    (d : ℕ) (c_R : ℝ) (N_g : ℕ) (β : ℝ) (M_lat : Matrix (Fin 6) (Fin 6) ℝ) : ℝ :=
  (1 / (12 * (d : ℝ) * c_R * β)) ^ 2 * (2 * (N_g : ℝ)) * (M_lat * M_lat.transpose).trace

private lemma euclidNorm4_add_le_sflc (u v : Spacetime4) :
    euclidNorm4 (u + v) ≤ euclidNorm4 u + euclidNorm4 v := by
  have hu_nn : 0 ≤ euclidNormSq4 u := Finset.sum_nonneg fun μ _ ↦ sq_nonneg (u μ)
  have hv_nn : 0 ≤ euclidNormSq4 v := Finset.sum_nonneg fun μ _ ↦ sq_nonneg (v μ)
  have huv_nn : 0 ≤ euclidNormSq4 (u + v) := Finset.sum_nonneg fun μ _ ↦ sq_nonneg ((u + v) μ)
  have hcs_sq : (∑ μ : Fin 4, u μ * v μ) ^ 2 ≤ euclidNormSq4 u * euclidNormSq4 v := by
    unfold euclidNormSq4
    simp only [Fin.sum_univ_four]
    nlinarith [sq_nonneg (u 0 * v 1 - u 1 * v 0), sq_nonneg (u 0 * v 2 - u 2 * v 0),
      sq_nonneg (u 0 * v 3 - u 3 * v 0), sq_nonneg (u 1 * v 2 - u 2 * v 1),
      sq_nonneg (u 1 * v 3 - u 3 * v 1), sq_nonneg (u 2 * v 3 - u 3 * v 2)]
  have hcs : ∑ μ : Fin 4, u μ * v μ ≤ euclidNorm4 u * euclidNorm4 v := by
    unfold euclidNorm4
    have hrhs_nn : 0 ≤ Real.sqrt (euclidNormSq4 u) * Real.sqrt (euclidNormSq4 v) := by positivity
    have hsq_eq : (Real.sqrt (euclidNormSq4 u) * Real.sqrt (euclidNormSq4 v)) ^ 2 =
        euclidNormSq4 u * euclidNormSq4 v := by
      rw [mul_pow, Real.sq_sqrt hu_nn, Real.sq_sqrt hv_nn]
    rw [← hsq_eq] at hcs_sq
    exact (abs_le_of_sq_le_sq' hcs_sq hrhs_nn).2
  have hexp : euclidNormSq4 (u + v) =
      euclidNormSq4 u + 2 * (∑ μ : Fin 4, u μ * v μ) + euclidNormSq4 v := by
    unfold euclidNormSq4
    simp only [Pi.add_apply, Fin.sum_univ_four]
    ring
  have hsq_le : (euclidNorm4 (u + v)) ^ 2 ≤ (euclidNorm4 u + euclidNorm4 v) ^ 2 := by
    have hlhs : (euclidNorm4 (u + v)) ^ 2 = euclidNormSq4 (u + v) :=
      Real.sq_sqrt huv_nn
    have hrhs : (euclidNorm4 u + euclidNorm4 v) ^ 2 =
        euclidNormSq4 u + 2 * (euclidNorm4 u * euclidNorm4 v) + euclidNormSq4 v := by
      unfold euclidNorm4
      nlinarith [Real.sq_sqrt hu_nn, Real.sq_sqrt hv_nn]
    rw [hlhs, hrhs, hexp]
    linarith
  exact (sq_le_sq₀ (Real.sqrt_nonneg _)
    (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp hsq_le

private lemma offDiag_sep_norm_enclosure
    {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) (h4δ : 4 * δ ≤ r)
    {x : SpacetimeN 2}
    (hx0 : euclidNormSq4 (x 0) ≤ δ ^ 2)
    (hx1 : euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2) :
    (1 / 2 : ℝ) * r ≤ euclidNorm4 (x 0 - x 1) ∧
    euclidNorm4 (x 0 - x 1) ≤ (3 / 2 : ℝ) * r ∧
    0 < euclidNormSq4 (x 0 - x 1) := by
  have coord_le : ∀ (v : Spacetime4) (μ : Fin 4), |v μ| ≤ euclidNorm4 v := fun v μ ↦ by
    unfold euclidNorm4
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt
      (Finset.single_le_sum (fun τ _ ↦ sq_nonneg (v τ)) (Finset.mem_univ μ))
  have hn0 : euclidNorm4 (x 0) ≤ δ := by
    unfold euclidNorm4
    have h := Real.sqrt_le_sqrt hx0
    rwa [Real.sqrt_sq hδ.le] at h
  have hn1 : euclidNorm4 (x 1 - ![r, 0, 0, 0]) ≤ δ := by
    unfold euclidNorm4
    have h := Real.sqrt_le_sqrt hx1
    rwa [Real.sqrt_sq hδ.le] at h
  have hc0 : |x 0 0| ≤ δ := (coord_le (x 0) 0).trans hn0
  have hc1 : |x 1 0 - r| ≤ δ := by
    have h := (coord_le (x 1 - ![r, 0, 0, 0]) 0).trans hn1
    simpa using h
  have hz0_ge : (1 / 2 : ℝ) * r ≤ |(x 0 - x 1) 0| := by
    change (1 / 2 : ℝ) * r ≤ |x 0 0 - x 1 0|
    have hid : (-r : ℝ) = (x 0 0 - x 1 0) - x 0 0 + (x 1 0 - r) := by ring
    have ht1 := abs_add_le ((x 0 0 - x 1 0) - x 0 0) (x 1 0 - r)
    have ht2 := abs_sub (x 0 0 - x 1 0) (x 0 0)
    rw [← hid, abs_neg, abs_of_pos hr] at ht1
    linarith
  have hlo : (1 / 2 : ℝ) * r ≤ euclidNorm4 (x 0 - x 1) :=
    hz0_ge.trans (coord_le (x 0 - x 1) 0)
  let e_r : Spacetime4 := ![-r, 0, 0, 0]
  let d1 : Spacetime4 := -(x 1 - ![r, 0, 0, 0])
  have hsplit : x 0 - x 1 = (x 0 + d1) + e_r := by
    funext μ
    simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, d1, e_r]
    fin_cases μ <;> simp <;> ring
  have hd1 : euclidNorm4 d1 = euclidNorm4 (x 1 - ![r, 0, 0, 0]) := by
    unfold euclidNorm4 euclidNormSq4
    congr 1
    exact Finset.sum_congr rfl fun μ _ ↦ neg_sq _
  have hes : euclidNormSq4 e_r = r ^ 2 := by
    unfold euclidNormSq4
    simp [e_r, Fin.sum_univ_four]
  have her : euclidNorm4 e_r = r := by
    unfold euclidNorm4
    rw [hes]
    exact Real.sqrt_sq hr.le
  have hhi : euclidNorm4 (x 0 - x 1) ≤ (3 / 2 : ℝ) * r := by
    rw [hsplit]
    have h1 := euclidNorm4_add_le_sflc (x 0 + d1) e_r
    have h2 := euclidNorm4_add_le_sflc (x 0) d1
    rw [her] at h1
    rw [hd1] at h2
    linarith
  have hpos_norm : 0 < euclidNorm4 (x 0 - x 1) := lt_of_lt_of_le (by positivity) hlo
  have hpos_sq : 0 < euclidNormSq4 (x 0 - x 1) := by
    by_contra hnot
    have hle : euclidNormSq4 (x 0 - x 1) ≤ 0 := le_of_not_gt hnot
    have hnn : 0 ≤ euclidNormSq4 (x 0 - x 1) :=
      Finset.sum_nonneg fun μ _ ↦ sq_nonneg ((x 0 - x 1) μ)
    have hz0 : euclidNormSq4 (x 0 - x 1) = 0 := le_antisymm hle hnn
    unfold euclidNorm4 at hpos_norm
    rw [hz0, Real.sqrt_zero] at hpos_norm
    exact lt_irrefl 0 hpos_norm
  exact ⟨hlo, hhi, hpos_sq⟩

/-- **`SFLC2a` (`fixedOctave_physicalBox_and_torusImage_bounds`):**
    Along `s₁ = movingOctaveSel ℓ_conf M₁ q_uv r`
    (`0 < r ≤ movingOctaveRadiusCap ℓ_conf M₁`), the IR-padded fixed-octave box
    `fixedOctaveSide M₁ (q_uv + k_ir)` has physical side length
    `L_pad ∈ (4 * 2^k_ir * M₁ * r, 8 * 2^k_ir * M₁ * r]`, every off-diagonal pair
    (`4 * δ ≤ r`) obeys `(1 / 2) * r ≤ |x₀ - x₁| ≤ (3 / 2) * r`, every non-zero wrap
    shift `n : Fin 4 → ℤ` obeys `(5 / 2) * 2^k_ir * M₁ * r ≤ |(x₀ - x₁) + L_pad • n|`
    and `(r / |z_img|)^4 ≤ (16 / 625) / (16^k_ir * M₁^4)` unconditionally, and for
    `2 ≤ 2^k_ir * M₁` obeys `CBPB3` (`(r / |z_img|)^4 ≤ 1 / (16 * 16^k_ir * M₁^4)`). -/
theorem fixedOctave_physicalBox_and_torusImage_bounds
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    (q_uv k_ir : ℕ) {r : ℝ} (hr_pos : 0 < r)
    (hr_le : r ≤ movingOctaveRadiusCap ℓ_conf M₁) :
    q_uv + 1 ≤ movingOctaveSel ℓ_conf M₁ q_uv r ∧
    4 * (2 : ℝ) ^ k_ir * (M₁ : ℝ) * r <
      (fixedOctaveSide M₁ (q_uv + k_ir) : ℝ) *
        twoLoopSpacing ℓ_conf M₁ (movingOctaveSel ℓ_conf M₁ q_uv r) ∧
    (fixedOctaveSide M₁ (q_uv + k_ir) : ℝ) *
        twoLoopSpacing ℓ_conf M₁ (movingOctaveSel ℓ_conf M₁ q_uv r) ≤
      8 * (2 : ℝ) ^ k_ir * (M₁ : ℝ) * r ∧
    (∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r → ∀ x : SpacetimeN 2,
      euclidNormSq4 (x 0) ≤ δ ^ 2 →
      euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
      ((1 / 2 : ℝ) * r ≤ euclidNorm4 (x 0 - x 1) ∧
        euclidNorm4 (x 0 - x 1) ≤ (3 / 2 : ℝ) * r) ∧
      (∀ {n : Fin 4 → ℤ}, (∃ μ : Fin 4, (1 : ℤ) ≤ |n μ|) →
        (5 / 2 : ℝ) * (2 : ℝ) ^ k_ir * (M₁ : ℝ) * r ≤
          euclidNorm4 (fun μ ↦ (x 0 - x 1) μ +
            ((fixedOctaveSide M₁ (q_uv + k_ir) : ℝ) *
              twoLoopSpacing ℓ_conf M₁ (movingOctaveSel ℓ_conf M₁ q_uv r)) *
              (n μ : ℝ)) ∧
        (r / euclidNorm4 (fun μ ↦ (x 0 - x 1) μ +
            ((fixedOctaveSide M₁ (q_uv + k_ir) : ℝ) *
              twoLoopSpacing ℓ_conf M₁ (movingOctaveSel ℓ_conf M₁ q_uv r)) *
              (n μ : ℝ))) ^ 4 ≤
          (16 / 625 : ℝ) / ((16 : ℝ) ^ k_ir * (M₁ : ℝ) ^ 4)) ∧
      (2 ≤ 2 ^ k_ir * M₁ → ∀ {n : Fin 4 → ℤ}, (∃ μ : Fin 4, (1 : ℤ) ≤ |n μ|) →
        (r / euclidNorm4 (fun μ ↦ (x 0 - x 1) μ +
            ((fixedOctaveSide M₁ (q_uv + k_ir) : ℝ) *
              twoLoopSpacing ℓ_conf M₁ (movingOctaveSel ℓ_conf M₁ q_uv r)) *
              (n μ : ℝ))) ^ 4 ≤
          1 / (16 * (16 : ℝ) ^ k_ir * (M₁ : ℝ) ^ 4))) := by
  have hM₁_pos : 0 < M₁ := Nat.pos_of_ne_zero (NeZero.ne M₁)
  have hM₁_ge1 : (1 : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hM₁_pos
  have hwin := movingOctaveSel_spacing_and_log_window hℓ hM₁_pos q_uv hr_pos hr_le
  set s₁ := movingOctaveSel ℓ_conf M₁ q_uv r
  set a₁ := twoLoopSpacing ℓ_conf M₁ s₁
  have hside_cast : (fixedOctaveSide M₁ (q_uv + k_ir) : ℝ) =
      8 * (2 : ℝ) ^ q_uv * (2 : ℝ) ^ k_ir * (M₁ : ℝ) := by
    unfold fixedOctaveSide
    rw [pow_add]
    push_cast
    ring
  have h2q_pos : (0 : ℝ) < (2 : ℝ) ^ q_uv := by positivity
  have ha_lo : r < 2 * (2 : ℝ) ^ q_uv * a₁ := by
    have h := (div_lt_iff₀ h2q_pos).mp hwin.2.2.2.1
    linarith
  have ha_hi : (2 : ℝ) ^ q_uv * a₁ ≤ r := by
    have h := (le_div_iff₀ h2q_pos).mp hwin.2.2.1
    linarith
  set M_eff : ℝ := (2 : ℝ) ^ k_ir * (M₁ : ℝ)
  have hMeff_ge1 : 1 ≤ M_eff := by
    dsimp only [M_eff]
    have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k_ir := one_le_pow₀ (by norm_num)
    nlinarith
  have hMeff_pos : 0 < M_eff := lt_of_lt_of_le zero_lt_one hMeff_ge1
  set L_pad : ℝ := (fixedOctaveSide M₁ (q_uv + k_ir) : ℝ) * a₁
  have hL_lo : 4 * (2 : ℝ) ^ k_ir * (M₁ : ℝ) * r < L_pad := by
    dsimp only [L_pad]
    rw [hside_cast]
    have hm := mul_lt_mul_of_pos_left ha_lo (by positivity : 0 < 4 * M_eff)
    dsimp only [M_eff] at hm
    linarith
  have hL_hi : L_pad ≤ 8 * (2 : ℝ) ^ k_ir * (M₁ : ℝ) * r := by
    dsimp only [L_pad]
    rw [hside_cast]
    have hm := mul_le_mul_of_nonneg_left ha_hi (by positivity : 0 ≤ 8 * M_eff)
    dsimp only [M_eff] at hm
    linarith
  refine ⟨hwin.2.1, hL_lo, hL_hi, fun {δ} hδ h4δ x hx0 hx1 ↦ ?_⟩
  obtain ⟨hz_lo, hz_hi, _⟩ := offDiag_sep_norm_enclosure hr_pos hδ h4δ hx0 hx1
  refine ⟨⟨hz_lo, hz_hi⟩, fun {n} hn ↦ ?_, fun hM2 {n} hn ↦ ?_⟩
  · obtain ⟨μ, hμ⟩ := hn
    set z_img : Spacetime4 := fun τ ↦ (x 0 - x 1) τ + L_pad * (n τ : ℝ)
    have hL_pos : 0 < L_pad := lt_trans (by positivity) hL_lo
    have hn_cast : (1 : ℝ) ≤ |(n μ : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast hμ
    have hshift : 4 * M_eff * r ≤ |L_pad * (n μ : ℝ)| := by
      rw [abs_mul, abs_of_pos hL_pos]
      have h1 : 4 * M_eff * r ≤ L_pad := by dsimp only [M_eff]; linarith
      calc 4 * M_eff * r ≤ L_pad * 1 := by linarith
        _ ≤ L_pad * |(n μ : ℝ)| := mul_le_mul_of_nonneg_left hn_cast hL_pos.le
    have hzμ : |(x 0 - x 1) μ| ≤ (3 / 2 : ℝ) * M_eff * r := by
      have hc : |(x 0 - x 1) μ| ≤ euclidNorm4 (x 0 - x 1) := by
        unfold euclidNorm4
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt
          (Finset.single_le_sum (fun τ _ ↦ sq_nonneg ((x 0 - x 1) τ)) (Finset.mem_univ μ))
      calc |(x 0 - x 1) μ| ≤ (3 / 2 : ℝ) * r := hc.trans hz_hi
        _ ≤ (3 / 2 : ℝ) * M_eff * r := by nlinarith
    have hcoord_ge : (5 / 2 : ℝ) * M_eff * r ≤ |z_img μ| := by
      dsimp only [z_img]
      have ht := abs_add_le ((x 0 - x 1) μ + L_pad * (n μ : ℝ)) (-(x 0 - x 1) μ)
      have hs : (x 0 - x 1) μ + L_pad * (n μ : ℝ) + -(x 0 - x 1) μ =
          L_pad * (n μ : ℝ) := by ring
      rw [hs, abs_neg] at ht
      linarith
    have hnorm_ge : (5 / 2 : ℝ) * M_eff * r ≤ euclidNorm4 z_img := by
      refine hcoord_ge.trans ?_
      unfold euclidNorm4
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt
        (Finset.single_le_sum (fun τ _ ↦ sq_nonneg (z_img τ)) (Finset.mem_univ μ))
    have hnorm_pos : 0 < euclidNorm4 z_img := lt_of_lt_of_le (by positivity) hnorm_ge
    have hrat : r / euclidNorm4 z_img ≤ 2 / (5 * M_eff) := by
      rw [div_le_div_iff₀ hnorm_pos (by positivity)]
      linarith
    have hpow4 : ((2 : ℝ) ^ k_ir) ^ 4 = (16 : ℝ) ^ k_ir := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    refine ⟨by dsimp only [M_eff] at hnorm_ge; linarith, ?_⟩
    calc (r / euclidNorm4 z_img) ^ 4
        ≤ (2 / (5 * M_eff)) ^ 4 := pow_le_pow_left₀ (by positivity) hrat 4
      _ = (16 / 625 : ℝ) / ((16 : ℝ) ^ k_ir * (M₁ : ℝ) ^ 4) := by
          dsimp only [M_eff]
          rw [div_pow, mul_pow, mul_pow, hpow4]
          ring
  · have hMeff_ge2 : (2 : ℝ) ≤ M_eff := by
      dsimp only [M_eff]
      exact_mod_cast hM2
    have hK8 : 8 ≤ 4 * M_eff := by linarith
    have hKL : (4 * M_eff) * r ≤ L_pad := by dsimp only [M_eff]; linarith
    have hcb := (torusImageShift_inv_fourth_le_of_kir hK8 hr_pos hKL hz_hi hn).2
    have hpow4 : ((2 : ℝ) ^ k_ir) ^ 4 = (16 : ℝ) ^ k_ir := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hrhs : 16 / (4 * M_eff) ^ 4 = 1 / (16 * (16 : ℝ) ^ k_ir * (M₁ : ℝ) ^ 4) := by
      dsimp only [M_eff]
      rw [mul_pow, mul_pow, hpow4]
      field_simp [hMeff_pos.ne']
      ring
    exact hcb.trans_eq hrhs

/-- **`SFLC2b` (`gaussianCurvWick_cAFCube_identity_and_perturb_bound`):**
    1. Exact `π⁴`-cancelling algebraic bridge: `gaussianCurvWickSiteCorr4D d_sc F_sc.c_R N_g β
       (cbpbContCurvCovMat z) = (faithfulOneLoopSlope F_sc / β)^2 * cAFCube d_sc F_sc.c_R N_g /
       |z|^8` whenever `β ≠ 0` and `0 < euclidNormSq4 z`.
    2. Quantitative `6 × 6` lattice-propagator-to-Coulomb bound (`CBPB2b`): for `0 < β`,
       `4 * δ ≤ r`, and `|(M_lat - cbpbContCurvCovMat (x 0 - x 1)) α γ| ≤ η_uv / r^4`,
       `r^8 * (log(1 / r))^2 * |gaussianCurvWickSiteCorr4D ... M_lat - Coulomb| ≤
       (log(1 / r) / β)^2 * (N_g / (2 * d_sc^2 * c_R^2)) * (64 / π^2 + η_uv) * η_uv`. -/
theorem gaussianCurvWick_cAFCube_identity_and_perturb_bound
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc) (N_g : ℕ) :
    (∀ {β : ℝ}, β ≠ 0 → ∀ {z : Spacetime4}, 0 < euclidNormSq4 z →
      gaussianCurvWickSiteCorr4D d_sc F_sc.c_R N_g β (cbpbContCurvCovMat z) =
        (faithfulOneLoopSlope F_sc / β) ^ 2 *
          cAFCube d_sc F_sc.c_R N_g / (euclidNorm4 z) ^ 8) ∧
    (∀ {r δ β η_uv : ℝ}, 0 < r → 0 < δ → 4 * δ ≤ r → 0 < β → 0 ≤ η_uv →
      ∀ (x : SpacetimeN 2) (M_lat : Matrix (Fin 6) (Fin 6) ℝ),
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        (∀ α γ : Fin 6, |(M_lat - cbpbContCurvCovMat (x 0 - x 1)) α γ| ≤ η_uv / r ^ 4) →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |gaussianCurvWickSiteCorr4D d_sc F_sc.c_R N_g β M_lat -
            (faithfulOneLoopSlope F_sc / β) ^ 2 *
              cAFCube d_sc F_sc.c_R N_g / (euclidNorm4 (x 0 - x 1)) ^ 8| ≤
          (Real.log (1 / r) / β) ^ 2 *
            ((N_g : ℝ) / (2 * (d_sc : ℝ) ^ 2 * F_sc.c_R ^ 2)) *
            (64 / Real.pi ^ 2 + η_uv) * η_uv) := by
  have hd_pos : (0 : ℝ) < (d_sc : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_two F_sc.two_le_dim)
  have hcR_pos : 0 < F_sc.c_R := F_sc.hc_R_pos
  have hcont_id : ∀ {β : ℝ}, β ≠ 0 → ∀ {z : Spacetime4}, 0 < euclidNormSq4 z →
      gaussianCurvWickSiteCorr4D d_sc F_sc.c_R N_g β (cbpbContCurvCovMat z) =
        (faithfulOneLoopSlope F_sc / β) ^ 2 *
          cAFCube d_sc F_sc.c_R N_g / (euclidNorm4 z) ^ 8 := by
    intro β hβ z hz
    have htr0 := (contCurvCov_entry_bound_and_twoPoint_trace_perturb hz).2
      le_rfl (M_lat := cbpbContCurvCovMat z) (fun α γ ↦ by simp)
    rw [mul_zero] at htr0
    have htr_eq : (cbpbContCurvCovMat z * (cbpbContCurvCovMat z).transpose).trace =
        6 / (Real.pi ^ 4 * (euclidNorm4 z) ^ 8) :=
      sub_eq_zero.mp (abs_nonpos_iff.mp htr0)
    have hzn : euclidNorm4 z ≠ 0 := (Real.sqrt_pos.mpr hz).ne'
    unfold gaussianCurvWickSiteCorr4D faithfulOneLoopSlope cAFCube
    rw [htr_eq]
    field_simp [hd_pos.ne', hcR_pos.ne', hβ, Real.pi_pos.ne', hzn]
    ring
  refine ⟨hcont_id, fun {r δ β η_uv} hr hδ h4δ hβ hη x M_lat hx0 hx1 hd_ent ↦ ?_⟩
  obtain ⟨hz_lo, _, hz_sq_pos⟩ := offDiag_sep_norm_enclosure hr hδ h4δ hx0 hx1
  rw [← hcont_id hβ.ne' hz_sq_pos]
  have hpert := (contCurvCov_entry_bound_and_twoPoint_trace_perturb hz_sq_pos).2
    (div_nonneg hη (by positivity)) hd_ent
  have hz_sq_ge : r ^ 2 / 4 ≤ euclidNormSq4 (x 0 - x 1) := by
    have h1 := pow_le_pow_left₀ (by positivity) hz_lo 2
    have h2 : (euclidNorm4 (x 0 - x 1)) ^ 2 = euclidNormSq4 (x 0 - x 1) :=
      Real.sq_sqrt hz_sq_pos.le
    rw [h2] at h1
    linarith
  have hz4_ge : r ^ 4 / 16 ≤ (euclidNormSq4 (x 0 - x 1)) ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hz_sq_ge 2
    linarith
  have hcov_le : 4 / (Real.pi ^ 2 * (euclidNormSq4 (x 0 - x 1)) ^ 2) ≤
      64 / (Real.pi ^ 2 * r ^ 4) := by
    have hden_le : Real.pi ^ 2 * (r ^ 4 / 16) ≤
        Real.pi ^ 2 * (euclidNormSq4 (x 0 - x 1)) ^ 2 :=
      mul_le_mul_of_nonneg_left hz4_ge (sq_nonneg Real.pi)
    calc 4 / (Real.pi ^ 2 * (euclidNormSq4 (x 0 - x 1)) ^ 2)
        ≤ 4 / (Real.pi ^ 2 * (r ^ 4 / 16)) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hden_le
      _ = 64 / (Real.pi ^ 2 * r ^ 4) := by field_simp [Real.pi_pos.ne', hr.ne']; ring
  have htr_le : |(M_lat * M_lat.transpose).trace -
        (cbpbContCurvCovMat (x 0 - x 1) * (cbpbContCurvCovMat (x 0 - x 1)).transpose).trace| ≤
      36 * (64 / Real.pi ^ 2 + η_uv) * η_uv / r ^ 8 := by
    have htr0 := (contCurvCov_entry_bound_and_twoPoint_trace_perturb hz_sq_pos).2
      le_rfl (M_lat := cbpbContCurvCovMat (x 0 - x 1)) (fun α γ ↦ by simp)
    rw [mul_zero] at htr0
    have htr_eq : (cbpbContCurvCovMat (x 0 - x 1) *
        (cbpbContCurvCovMat (x 0 - x 1)).transpose).trace =
        6 / (Real.pi ^ 4 * (euclidNorm4 (x 0 - x 1)) ^ 8) :=
      sub_eq_zero.mp (abs_nonpos_iff.mp htr0)
    rw [htr_eq]
    calc |(M_lat * M_lat.transpose).trace -
            6 / (Real.pi ^ 4 * (euclidNorm4 (x 0 - x 1)) ^ 8)|
        ≤ 36 * (4 / (Real.pi ^ 2 * (euclidNormSq4 (x 0 - x 1)) ^ 2) + η_uv / r ^ 4) *
            (η_uv / r ^ 4) := hpert
      _ ≤ 36 * (64 / (Real.pi ^ 2 * r ^ 4) + η_uv / r ^ 4) * (η_uv / r ^ 4) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul_of_nonneg_left (add_le_add hcov_le le_rfl) (by norm_num)
      _ = 36 * (64 / Real.pi ^ 2 + η_uv) * η_uv / r ^ 8 := by
          field_simp [Real.pi_pos.ne', hr.ne']
  unfold gaussianCurvWickSiteCorr4D
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity :
    0 ≤ (1 / (12 * (d_sc : ℝ) * F_sc.c_R * β)) ^ 2 * (2 * (N_g : ℝ)))]
  have hm := mul_le_mul_of_nonneg_left htr_le
    (by positivity : 0 ≤ r ^ 8 * (Real.log (1 / r)) ^ 2 *
      ((1 / (12 * (d_sc : ℝ) * F_sc.c_R * β)) ^ 2 * (2 * (N_g : ℝ))))
  have hlhs : r ^ 8 * (Real.log (1 / r)) ^ 2 *
      (((1 / (12 * (d_sc : ℝ) * F_sc.c_R * β)) ^ 2 * (2 * (N_g : ℝ))) *
        |(M_lat * M_lat.transpose).trace -
          (cbpbContCurvCovMat (x 0 - x 1) *
            (cbpbContCurvCovMat (x 0 - x 1)).transpose).trace|) =
      r ^ 8 * (Real.log (1 / r)) ^ 2 *
        ((1 / (12 * (d_sc : ℝ) * F_sc.c_R * β)) ^ 2 * (2 * (N_g : ℝ))) *
        |(M_lat * M_lat.transpose).trace -
          (cbpbContCurvCovMat (x 0 - x 1) *
            (cbpbContCurvCovMat (x 0 - x 1)).transpose).trace| := by ring
  have hrhs : r ^ 8 * (Real.log (1 / r)) ^ 2 *
      ((1 / (12 * (d_sc : ℝ) * F_sc.c_R * β)) ^ 2 * (2 * (N_g : ℝ))) *
      (36 * (64 / Real.pi ^ 2 + η_uv) * η_uv / r ^ 8) =
      (Real.log (1 / r) / β) ^ 2 *
        ((N_g : ℝ) / (2 * (d_sc : ℝ) ^ 2 * F_sc.c_R ^ 2)) *
        (64 / Real.pi ^ 2 + η_uv) * η_uv := by
    field_simp [hd_pos.ne', hcR_pos.ne', hβ.ne', hr.ne', Real.pi_pos.ne']
    ring
  rw [hlhs]
  exact hm.trans_eq hrhs

/-- **`SFLC2c` (`hsmallField_laplace_of_gaussianWick_and_quartic_pinch`):**
    Reduces `FOSC2a`'s `hsmallField_laplace` strictly to:
    1. Entrywise `6 × 6` lattice curvature propagator convergence `η_uv q_uv → 0`
       as `q_uv → ∞`
       (`|(M_lat q_uv r x - cbpbContCurvCovMat (x 0 - x 1)) α γ| ≤ η_uv q_uv / r^4`), and
    2. The small-field quartic / curved-Haar Jacobian Laplace remainder pinching
       `smallFieldCondSiteCorr` to `gaussianCurvWickSiteCorr4D ... (M_lat q_uv r x)` at fixed
       `q_uv` as `r → 0+`. -/
theorem hsmallField_laplace_of_gaussianWick_and_quartic_pinch
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    {β_cross : ℝ} (hβc : 2 * faithfulOneLoopSlope F_sc ≤ β_cross)
    {δβ : ℕ → ℝ} {B_δ : ℝ} (hB_nn : 0 ≤ B_δ)
    (hδ_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ m)
    (hδ_abs : ∀ m : ℕ, |δβ m| ≤ B_δ)
    (M_lat : ℕ → ℝ → SpacetimeN 2 → Matrix (Fin 6) (Fin 6) ℝ)
    {η_uv : ℕ → ℝ} (hη_nn : ∀ q_uv : ℕ, 0 ≤ η_uv q_uv)
    (hη_zero : Tendsto η_uv atTop (𝓝 0))
    (hprop_uv : ∀ (q_uv : ℕ) {r : ℝ}, 0 < r → r ≤ movingOctaveRadiusCap ℓ_conf M₁ →
      ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r → ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        ∀ α γ : Fin 6, |(M_lat q_uv r x - cbpbContCurvCovMat (x 0 - x 1)) α γ| ≤
          η_uv q_uv / r ^ 4)
    (hquartic_pinch : ∀ (q_uv : ℕ) (ε : ℝ), 0 < ε → ∃ r_q : ℝ, 0 < r_q ∧
      ∀ (r : ℝ), 0 < r → r ≤ r_q → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
        ∀ x : SpacetimeN 2,
          euclidNormSq4 (x 0) ≤ δ ^ 2 →
          euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
          r ^ 8 * (Real.log (1 / r)) ^ 2 *
            |smallFieldCondSiteCorr G_sc F_sc
                (1 / Real.sqrt
                  (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                    (movingOctaveSel ℓ_conf M₁ q_uv r)))
                (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                  (movingOctaveSel ℓ_conf M₁ q_uv r))
                (fixedOctaveSide M₁ q_uv)
                (twoLoopSpacing ℓ_conf M₁ (movingOctaveSel ℓ_conf M₁ q_uv r))
                (faithfulRescaledCubeField F_sc
                  (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁)
                    (movingOctaveSel ℓ_conf M₁ q_uv r))
                  (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                    (movingOctaveSel ℓ_conf M₁ q_uv r))
                  (cube4 (fixedOctaveSide M₁ q_uv)))
                2 x -
              gaussianCurvWickSiteCorr4D d_sc F_sc.c_R (simpleLieDim L)
                (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                  (movingOctaveSel ℓ_conf M₁ q_uv r))
                (M_lat q_uv r x)| ≤ ε) :
    ∀ ε : ℝ, 0 < ε → ∃ (q_uv : ℕ) (r_sf : ℝ), 0 < r_sf ∧
      ∀ (r : ℝ), 0 < r → r ≤ r_sf → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
        ∀ x : SpacetimeN 2,
          euclidNormSq4 (x 0) ≤ δ ^ 2 →
          euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
          r ^ 8 * (Real.log (1 / r)) ^ 2 *
            |smallFieldCondSiteCorr G_sc F_sc
                (1 / Real.sqrt
                  (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                    (movingOctaveSel ℓ_conf M₁ q_uv r)))
                (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                  (movingOctaveSel ℓ_conf M₁ q_uv r))
                (fixedOctaveSide M₁ q_uv)
                (twoLoopSpacing ℓ_conf M₁ (movingOctaveSel ℓ_conf M₁ q_uv r))
                (faithfulRescaledCubeField F_sc
                  (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁)
                    (movingOctaveSel ℓ_conf M₁ q_uv r))
                  (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                    (movingOctaveSel ℓ_conf M₁ q_uv r))
                  (cube4 (fixedOctaveSide M₁ q_uv)))
                2 x -
              (faithfulOneLoopSlope F_sc /
                faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                  (movingOctaveSel ℓ_conf M₁ q_uv r)) ^ 2 *
                cAFCube d_sc F_sc.c_R (simpleLieDim L) /
                (euclidNorm4 (x 0 - x 1)) ^ 8| ≤ ε := by
  intro ε hε
  have hM₁_pos : 0 < M₁ := Nat.pos_of_ne_zero (NeZero.ne M₁)
  have hd_pos : (0 : ℝ) < (d_sc : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_two F_sc.two_le_dim)
  have hcR_pos : 0 < F_sc.c_R := F_sc.hc_R_pos
  have hc₁_pos : 0 < faithfulOneLoopSlope F_sc := by
    unfold faithfulOneLoopSlope; positivity
  set C_pref : ℝ := (2 / (faithfulOneLoopSlope F_sc) ^ 2) *
    ((simpleLieDim L : ℝ) / (2 * (d_sc : ℝ) ^ 2 * F_sc.c_R ^ 2)) + 1
  have hC_pref_pos : 0 < C_pref := by dsimp only [C_pref]; positivity
  have hfn_zero : Tendsto
      (fun q_uv : ℕ ↦ C_pref * (64 / Real.pi ^ 2 + η_uv q_uv) * η_uv q_uv)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun q_uv : ℕ ↦ 64 / Real.pi ^ 2 + η_uv q_uv)
        atTop (𝓝 (64 / Real.pi ^ 2 + 0)) := hη_zero.const_add _
    have h2 := (h1.const_mul C_pref).mul hη_zero
    simpa using h2
  obtain ⟨q_uv, hq_lt⟩ := (hfn_zero.eventually (gt_mem_nhds (half_pos hε))).exists
  obtain ⟨r_q, hr_q_pos, hqp⟩ := hquartic_pinch q_uv (ε / 2) (half_pos hε)
  have hbsq := movingOctaveSel_twoLoopBeta_squeeze_and_tendsto F_sc hℓ hM₁_pos q_uv
    hβc hB_nn hδ_lo hδ_abs
  have hrat_tend := hbsq.2.2.2.2.2
  rw [Metric.tendsto_nhdsWithin_nhds] at hrat_tend
  obtain ⟨δ_rat, hδ_rat_pos, hδ_rat_lt⟩ := hrat_tend 1 zero_lt_one
  have hcap_pos : 0 < movingOctaveRadiusCap ℓ_conf M₁ :=
    lt_min (by norm_num) (div_pos hℓ (by positivity))
  let r_sf : ℝ := min (movingOctaveRadiusCap ℓ_conf M₁) (min r_q (δ_rat / 2))
  refine ⟨q_uv, r_sf, lt_min hcap_pos (lt_min hr_q_pos (half_pos hδ_rat_pos)),
    fun r hr_pos hr_le {δ} hδ h4δ x hx0 hx1 ↦ ?_⟩
  have hr_cap : r ≤ movingOctaveRadiusCap ℓ_conf M₁ := le_trans hr_le (min_le_left _ _)
  have hr_rq : r ≤ r_q :=
    le_trans hr_le ((min_le_right _ _).trans (min_le_left _ _))
  have hr_rat : r ≤ δ_rat / 2 :=
    le_trans hr_le ((min_le_right _ _).trans (min_le_right _ _))
  set s₁ := movingOctaveSel ℓ_conf M₁ q_uv r
  set β₁ := faithfulTwoLoopBetaSchedule F_sc β_cross δβ s₁
  have hβ₁_pos : 0 < β₁ := hbsq.2.2.1 s₁
  have hrat_sq : (Real.log (1 / r) / β₁) ^ 2 ≤ 2 / (faithfulOneLoopSlope F_sc) ^ 2 := by
    have hdist : dist r 0 < δ_rat := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos]; linarith
    have hlt2 := hδ_rat_lt hr_pos hdist
    rw [Real.dist_eq] at hlt2
    have hle2 : (faithfulOneLoopSlope F_sc * Real.log (1 / r) / β₁) ^ 2 ≤ 2 := by
      linarith [(abs_lt.mp hlt2).2]
    have hmul_eq : (faithfulOneLoopSlope F_sc * Real.log (1 / r) / β₁) ^ 2 =
        (faithfulOneLoopSlope F_sc) ^ 2 * (Real.log (1 / r) / β₁) ^ 2 := by ring
    rw [hmul_eq] at hle2
    rw [le_div_iff₀ (sq_pos_of_pos hc₁_pos)]
    linarith [hle2]
  have hwick := (gaussianCurvWick_cAFCube_identity_and_perturb_bound F_sc (simpleLieDim L)).2
    hr_pos hδ h4δ hβ₁_pos (hη_nn q_uv) x (M_lat q_uv r x) hx0 hx1
    (hprop_uv q_uv hr_pos hr_cap hδ h4δ x hx0 hx1)
  have hwick_half : r ^ 8 * (Real.log (1 / r)) ^ 2 *
      |gaussianCurvWickSiteCorr4D d_sc F_sc.c_R (simpleLieDim L) β₁ (M_lat q_uv r x) -
        (faithfulOneLoopSlope F_sc / β₁) ^ 2 *
          cAFCube d_sc F_sc.c_R (simpleLieDim L) / (euclidNorm4 (x 0 - x 1)) ^ 8| ≤
      ε / 2 := by
    have hcoef_le : (Real.log (1 / r) / β₁) ^ 2 *
        ((simpleLieDim L : ℝ) / (2 * (d_sc : ℝ) ^ 2 * F_sc.c_R ^ 2)) ≤ C_pref := by
      have hm := mul_le_mul_of_nonneg_right hrat_sq
        (by positivity : 0 ≤ (simpleLieDim L : ℝ) / (2 * (d_sc : ℝ) ^ 2 * F_sc.c_R ^ 2))
      dsimp only [C_pref]
      linarith
    have hprod_nn : 0 ≤ (64 / Real.pi ^ 2 + η_uv q_uv) * η_uv q_uv :=
      mul_nonneg (add_nonneg (by positivity) (hη_nn q_uv)) (hη_nn q_uv)
    have hm2 := mul_le_mul_of_nonneg_right hcoef_le hprod_nn
    have hrew : ((Real.log (1 / r) / β₁) ^ 2 *
          ((simpleLieDim L : ℝ) / (2 * (d_sc : ℝ) ^ 2 * F_sc.c_R ^ 2))) *
          ((64 / Real.pi ^ 2 + η_uv q_uv) * η_uv q_uv) =
        (Real.log (1 / r) / β₁) ^ 2 *
          ((simpleLieDim L : ℝ) / (2 * (d_sc : ℝ) ^ 2 * F_sc.c_R ^ 2)) *
          (64 / Real.pi ^ 2 + η_uv q_uv) * η_uv q_uv := by ring
    have hrew2 : C_pref * ((64 / Real.pi ^ 2 + η_uv q_uv) * η_uv q_uv) =
        C_pref * (64 / Real.pi ^ 2 + η_uv q_uv) * η_uv q_uv := by ring
    rw [hrew, hrew2] at hm2
    exact (hwick.trans hm2).trans hq_lt.le
  have hpinch_half := hqp r hr_pos hr_rq hδ h4δ x hx0 hx1
  set S_sf := smallFieldCondSiteCorr G_sc F_sc (1 / Real.sqrt β₁) β₁
    (fixedOctaveSide M₁ q_uv) (twoLoopSpacing ℓ_conf M₁ s₁)
    (faithfulRescaledCubeField F_sc
      (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) s₁) β₁
      (cube4 (fixedOctaveSide M₁ q_uv))) 2 x
  set G_wick := gaussianCurvWickSiteCorr4D d_sc F_sc.c_R (simpleLieDim L) β₁ (M_lat q_uv r x)
  set K_coul := (faithfulOneLoopSlope F_sc / β₁) ^ 2 *
    cAFCube d_sc F_sc.c_R (simpleLieDim L) / (euclidNorm4 (x 0 - x 1)) ^ 8
  change r ^ 8 * (Real.log (1 / r)) ^ 2 * |S_sf - G_wick| ≤ ε / 2 at hpinch_half
  change r ^ 8 * (Real.log (1 / r)) ^ 2 * |G_wick - K_coul| ≤ ε / 2 at hwick_half
  change r ^ 8 * (Real.log (1 / r)) ^ 2 * |S_sf - K_coul| ≤ ε
  have htri := mul_le_mul_of_nonneg_left (abs_sub_le S_sf G_wick K_coul)
    (by positivity : 0 ≤ r ^ 8 * (Real.log (1 / r)) ^ 2)
  rw [mul_add] at htri
  linarith

/-!
## Section 3 (`SFLC3`): Exact Dyadic Box Factorization, `UVMultiscalePolymerDescent4D` Shell
Covariance Bound, Geometric IR Octave Telescoping (`hrg_ir`), and Master Weld to `FOSC3b`
-/

/-- Number of dyadic IR doubling steps `K m + s₁ - (q_uv + 2)` from
    `fixedOctaveSide M₁ q_uv = 8 * 2^q_uv * M₁` up to `uvCoarseSide M₁ K s₁ m`. -/
def irOctaveSteps (K : ℕ → ℕ) (s₁ q_uv m : ℕ) : ℕ :=
  K m + s₁ - (q_uv + 2)

/-- **`SFLC3a` (`dyadic_uvCoarseSide_eq_scaleBox4D_fixedOctaveSide`):**
    1. Whenever `q_uv + 2 ≤ K m + s₁`, `uvCoarseSide M₁ K s₁ m =
       2 ^ (irOctaveSteps K s₁ q_uv m) * fixedOctaveSide M₁ q_uv` and
       `scaleBox4D (irOctaveSteps K s₁ q_uv m) (cube4 (fixedOctaveSide M₁ q_uv)) =
       cube4 (uvCoarseSide M₁ K s₁ m)`.
    2. Along `s₁ = movingOctaveSel ℓ_conf M₁ q_uv r`
       (`0 < r ≤ movingOctaveRadiusCap ℓ_conf M₁`), `q_uv + 2 ≤ K m + s₁` holds
       unconditionally whenever `1 ≤ K m` (hence `∀ᶠ m in atTop`
       whenever `Tendsto K atTop atTop`). -/
theorem dyadic_uvCoarseSide_eq_scaleBox4D_fixedOctaveSide
    (M₁ : ℕ) (K : ℕ → ℕ) :
    (∀ {s₁ q_uv m : ℕ}, q_uv + 2 ≤ K m + s₁ →
      uvCoarseSide M₁ K s₁ m =
        2 ^ (irOctaveSteps K s₁ q_uv m) * fixedOctaveSide M₁ q_uv ∧
      scaleBox4D (irOctaveSteps K s₁ q_uv m) (cube4 (fixedOctaveSide M₁ q_uv)) =
        cube4 (uvCoarseSide M₁ K s₁ m)) ∧
    (∀ {ℓ_conf : ℝ}, 0 < ℓ_conf → 0 < M₁ → ∀ (q_uv : ℕ) {r : ℝ},
      0 < r → r ≤ movingOctaveRadiusCap ℓ_conf M₁ →
      (∀ {m : ℕ}, 1 ≤ K m →
        q_uv + 2 ≤ K m + movingOctaveSel ℓ_conf M₁ q_uv r) ∧
      (Tendsto K atTop atTop →
        ∀ᶠ m : ℕ in atTop,
          scaleBox4D (irOctaveSteps K (movingOctaveSel ℓ_conf M₁ q_uv r) q_uv m)
            (cube4 (fixedOctaveSide M₁ q_uv)) =
          cube4 (uvCoarseSide M₁ K (movingOctaveSel ℓ_conf M₁ q_uv r) m))) := by
  have hfact : ∀ {s₁ q_uv m : ℕ}, q_uv + 2 ≤ K m + s₁ →
      uvCoarseSide M₁ K s₁ m =
        2 ^ (irOctaveSteps K s₁ q_uv m) * fixedOctaveSide M₁ q_uv ∧
      scaleBox4D (irOctaveSteps K s₁ q_uv m) (cube4 (fixedOctaveSide M₁ q_uv)) =
        cube4 (uvCoarseSide M₁ K s₁ m) := by
    intro s₁ q_uv m hle
    have hside : uvCoarseSide M₁ K s₁ m =
        2 ^ (irOctaveSteps K s₁ q_uv m) * fixedOctaveSide M₁ q_uv := by
      unfold uvCoarseSide twoLoopTorusSide dyadicConfBase fixedOctaveSide irOctaveSteps
      have h8 : 8 * 2 ^ q_uv = 2 * 2 ^ (q_uv + 2) := by rw [pow_add]; ring
      have hpow : 2 ^ (K m + s₁ - (q_uv + 2)) * (8 * 2 ^ q_uv * M₁) =
          2 * (2 ^ (K m + s₁ - (q_uv + 2)) * 2 ^ (q_uv + 2)) * M₁ := by
        rw [h8]; ring
      rw [hpow, ← pow_add, Nat.sub_add_cancel hle, pow_add]
      ring
    refine ⟨hside, ?_⟩
    funext μ
    rw [scaleBox4D_apply]
    dsimp only [cube4]
    exact hside.symm
  refine ⟨hfact, fun {ℓ_conf} hℓ hM₁ q_uv {r} hr_pos hr_le ↦ ?_⟩
  have hwin := (movingOctaveSel_spacing_and_log_window hℓ hM₁ q_uv hr_pos hr_le).2.1
  have h1le : ∀ {m : ℕ}, 1 ≤ K m →
      q_uv + 2 ≤ K m + movingOctaveSel ℓ_conf M₁ q_uv r := by
    intro m hm; omega
  refine ⟨h1le, fun hK_top ↦ ?_⟩
  filter_upwards [hK_top.eventually (eventually_ge_atTop 1)] with m hm
  exact (hfact (h1le hm)).2

private lemma abs_iterCoarseExpect_le_of_bdd
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    {Ψ : (Link4D Nc → G) → ℝ} (hΨ : Continuous Ψ) {B_Ψ : ℝ}
    (_hB : 0 ≤ B_Ψ) (hbdd : ∀ V, |Ψ V| ≤ B_Ψ) :
    |iterCoarseExpect G s aSeq β₀ Nc r Ψ| ≤ B_Ψ := by
  let W := iterStapledBoltzmann4D G s aSeq β₀ Nc r
  have hW_cont : Continuous W :=
    continuous_iterStapledWeight G hs aSeq Nc r
      (continuous_wilsonBoltzmann4D G (N := scaleBox4D r Nc) hs β₀)
  have hW_pos : ∀ V, 0 < W V :=
    iterStapledWeight_pos G hs aSeq Nc r
      (continuous_wilsonBoltzmann4D G (N := scaleBox4D r Nc) hs β₀)
      (fun _ ↦ Real.exp_pos _)
  have hZ_pos : 0 < wilsonPartition4D G s β₀ (scaleBox4D r Nc) :=
    wilsonPartition4D_pos G hs β₀ (scaleBox4D r Nc)
  unfold iterCoarseExpect
  rw [abs_div, abs_of_pos hZ_pos, div_le_iff₀ hZ_pos]
  calc |∫ V : Link4D Nc → G, W V * Ψ V ∂(linkHaar4D G Nc)|
      ≤ ∫ V : Link4D Nc → G, ‖W V * Ψ V‖ ∂(linkHaar4D G Nc) :=
        (Real.norm_eq_abs _).symm.trans_le (MeasureTheory.norm_integral_le_integral_norm _)
    _ ≤ ∫ V : Link4D Nc → G, W V * B_Ψ ∂(linkHaar4D G Nc) := by
        refine MeasureTheory.integral_mono
          (integrable_continuous_linkHaar4D G (hW_cont.mul hΨ).norm)
          (integrable_continuous_linkHaar4D G (hW_cont.mul continuous_const))
          (fun V ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hW_pos V)]
        exact mul_le_mul_of_nonneg_left (hbdd V) (hW_pos V).le
    _ = B_Ψ * wilsonPartition4D G s β₀ (scaleBox4D r Nc) := by
        rw [MeasureTheory.integral_mul_const,
          iterStapledBoltzmann4D_partition_eq G hs aSeq β₀ Nc r, mul_comm]

/-- **`SFLC3b` (`iterStapled_total_cov_and_shell_bound_cube4`):**
    Composes `UVD2d` (`ymExpect4D_conn2_eq_iterStapled_total_cov`) and `UVD2e`
    (`iterCondExpect_local_shell_cov_diff_le`) on `scaleBox4D r_step (cube4 M_oct)`: if the
    conditional fiber covariance has coarse expectation bounded by `ε_fib` and `iterCondExpect`
    of `F₀, F₁` localizes to `Φ₀, Φ₁` (`|Φ_i| ≤ M_loc`) within polymer shell tail
    `ε_tail`, then
    the connected 2-point covariance of `(F₀, F₁)` on `scaleBox4D r_step (cube4 M_oct)` differs
    from the coarse connected covariance of `(Φ₀, Φ₁)` on `cube4 M_oct` by at most
    `ε_fib + 4 * M_loc * ε_tail + 2 * ε_tail ^ 2`. -/
theorem iterStapled_total_cov_and_shell_bound_cube4
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (aSeq : ℕ → ℝ) (β₀ : ℝ) (M_oct : ℕ) [NeZero M_oct] (r_step : ℕ)
    {F₀ F₁ : (Link4D (scaleBox4D r_step (cube4 M_oct)) → G) → ℝ}
    (hF₀ : Continuous F₀) (hF₁ : Continuous F₁)
    {Φ₀ Φ₁ : (Link4D (cube4 M_oct) → G) → ℝ}
    (hΦ₀ : Continuous Φ₀) (hΦ₁ : Continuous Φ₁)
    {M_loc ε_tail ε_fib : ℝ} (hM : 0 ≤ M_loc) (hε_t : 0 ≤ ε_tail)
    (hloc₀ : ∀ V, |Φ₀ V| ≤ M_loc) (hloc₁ : ∀ V, |Φ₁ V| ≤ M_loc)
    (htail₀ : ∀ V,
      |iterCondExpect G F.wilsonPlaq aSeq β₀ (cube4 M_oct) r_step F₀ V - Φ₀ V| ≤ ε_tail)
    (htail₁ : ∀ V,
      |iterCondExpect G F.wilsonPlaq aSeq β₀ (cube4 M_oct) r_step F₁ V - Φ₁ V| ≤ ε_tail)
    (hfib : |iterCoarseExpect G F.wilsonPlaq aSeq β₀ (cube4 M_oct) r_step
      (fun V ↦
        iterCondExpect G F.wilsonPlaq aSeq β₀ (cube4 M_oct) r_step
          (fun U ↦ F₀ U * F₁ U) V -
          iterCondExpect G F.wilsonPlaq aSeq β₀ (cube4 M_oct) r_step F₀ V *
            iterCondExpect G F.wilsonPlaq aSeq β₀ (cube4 M_oct) r_step F₁ V)| ≤ ε_fib) :
    |(ymExpect4D G F.wilsonPlaq β₀ (scaleBox4D r_step (cube4 M_oct))
          (fun U ↦ F₀ U * F₁ U) -
        ymExpect4D G F.wilsonPlaq β₀ (scaleBox4D r_step (cube4 M_oct)) F₀ *
          ymExpect4D G F.wilsonPlaq β₀ (scaleBox4D r_step (cube4 M_oct)) F₁) -
      (iterCoarseExpect G F.wilsonPlaq aSeq β₀ (cube4 M_oct) r_step
          (fun V ↦ Φ₀ V * Φ₁ V) -
        iterCoarseExpect G F.wilsonPlaq aSeq β₀ (cube4 M_oct) r_step Φ₀ *
          iterCoarseExpect G F.wilsonPlaq aSeq β₀ (cube4 M_oct) r_step Φ₁)| ≤
      ε_fib + 4 * M_loc * ε_tail + 2 * ε_tail ^ 2 := by
  have hs : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  have htot := ymExpect4D_conn2_eq_iterStapled_total_cov G hs aSeq β₀ (cube4 M_oct) r_step
    hF₀ hF₁
  have hprod_diff := iterCondExpect_local_shell_cov_diff_le G hs aSeq β₀ (cube4 M_oct) r_step
    hF₀ hF₁ hΦ₀ hΦ₁ hM hε_t hloc₀ hloc₁ htail₀ htail₁
  set E₀ := iterCondExpect G F.wilsonPlaq aSeq β₀ (cube4 M_oct) r_step F₀
  set E₁ := iterCondExpect G F.wilsonPlaq aSeq β₀ (cube4 M_oct) r_step F₁
  have hE₀_cont : Continuous E₀ :=
    continuous_iterCondExpect G hs aSeq β₀ (cube4 M_oct) r_step hF₀
  have hE₁_cont : Continuous E₁ :=
    continuous_iterCondExpect G hs aSeq β₀ (cube4 M_oct) r_step hF₁
  have hlin_sub : ∀ {Ψ₁ Ψ₂ : (Link4D (cube4 M_oct) → G) → ℝ},
      Continuous Ψ₁ → Continuous Ψ₂ →
      iterCoarseExpect G F.wilsonPlaq aSeq β₀ (cube4 M_oct) r_step Ψ₁ -
        iterCoarseExpect G F.wilsonPlaq aSeq β₀ (cube4 M_oct) r_step Ψ₂ =
      iterCoarseExpect G F.wilsonPlaq aSeq β₀ (cube4 M_oct) r_step
        (fun V ↦ Ψ₁ V - Ψ₂ V) := by
    intro Ψ₁ Ψ₂ h₁ h₂
    let W := iterStapledBoltzmann4D G F.wilsonPlaq aSeq β₀ (cube4 M_oct) r_step
    have hW_cont : Continuous W :=
      continuous_iterStapledWeight G hs aSeq (cube4 M_oct) r_step
        (continuous_wilsonBoltzmann4D G (N := scaleBox4D r_step (cube4 M_oct)) hs β₀)
    unfold iterCoarseExpect
    rw [← sub_div]
    congr 1
    have hrew : (fun V : Link4D (cube4 M_oct) → G ↦ W V * (Ψ₁ V - Ψ₂ V)) =
        fun V ↦ W V * Ψ₁ V - W V * Ψ₂ V := by funext V; ring
    rw [hrew]
    exact (MeasureTheory.integral_sub
      (integrable_continuous_linkHaar4D G (hW_cont.mul h₁))
      (integrable_continuous_linkHaar4D G (hW_cont.mul h₂))).symm
  have hm₀_le :
      |iterCoarseExpect G F.wilsonPlaq aSeq β₀ (cube4 M_oct) r_step Φ₀| ≤ M_loc :=
    abs_iterCoarseExpect_le_of_bdd hs aSeq β₀ (cube4 M_oct) r_step hΦ₀ hM hloc₀
  have hm₁_le :
      |iterCoarseExpect G F.wilsonPlaq aSeq β₀ (cube4 M_oct) r_step Φ₁| ≤ M_loc :=
    abs_iterCoarseExpect_le_of_bdd hs aSeq β₀ (cube4 M_oct) r_step hΦ₁ hM hloc₁
  have hd₀_le : |iterCoarseExpect G F.wilsonPlaq aSeq β₀ (cube4 M_oct) r_step E₀ -
      iterCoarseExpect G F.wilsonPlaq aSeq β₀ (cube4 M_oct) r_step Φ₀| ≤ ε_tail := by
    rw [hlin_sub hE₀_cont hΦ₀]
    exact abs_iterCoarseExpect_le_of_bdd hs aSeq β₀ (cube4 M_oct) r_step
      (hE₀_cont.sub hΦ₀) hε_t htail₀
  have hd₁_le : |iterCoarseExpect G F.wilsonPlaq aSeq β₀ (cube4 M_oct) r_step E₁ -
      iterCoarseExpect G F.wilsonPlaq aSeq β₀ (cube4 M_oct) r_step Φ₁| ≤ ε_tail := by
    rw [hlin_sub hE₁_cont hΦ₁]
    exact abs_iterCoarseExpect_le_of_bdd hs aSeq β₀ (cube4 M_oct) r_step
      (hE₁_cont.sub hΦ₁) hε_t htail₁
  set μE₀ := iterCoarseExpect G F.wilsonPlaq aSeq β₀ (cube4 M_oct) r_step E₀
  set μE₁ := iterCoarseExpect G F.wilsonPlaq aSeq β₀ (cube4 M_oct) r_step E₁
  set μΦ₀ := iterCoarseExpect G F.wilsonPlaq aSeq β₀ (cube4 M_oct) r_step Φ₀
  set μΦ₁ := iterCoarseExpect G F.wilsonPlaq aSeq β₀ (cube4 M_oct) r_step Φ₁
  have hmean_diff :
      |μE₀ * μE₁ - μΦ₀ * μΦ₁| ≤ 2 * M_loc * ε_tail + ε_tail ^ 2 := by
    have hid : μE₀ * μE₁ - μΦ₀ * μΦ₁ =
        μΦ₀ * (μE₁ - μΦ₁) + (μE₀ - μΦ₀) * μΦ₁ +
          (μE₀ - μΦ₀) * (μE₁ - μΦ₁) := by ring
    rw [hid]
    have ht1 := abs_add_le (μΦ₀ * (μE₁ - μΦ₁) + (μE₀ - μΦ₀) * μΦ₁)
      ((μE₀ - μΦ₀) * (μE₁ - μΦ₁))
    have ht2 := abs_add_le (μΦ₀ * (μE₁ - μΦ₁)) ((μE₀ - μΦ₀) * μΦ₁)
    rw [abs_mul] at ht1
    rw [abs_mul, abs_mul] at ht2
    have hb1 : |μΦ₀| * |μE₁ - μΦ₁| ≤ M_loc * ε_tail :=
      mul_le_mul hm₀_le hd₁_le (abs_nonneg _) hM
    have hb2 : |μE₀ - μΦ₀| * |μΦ₁| ≤ ε_tail * M_loc :=
      mul_le_mul hd₀_le hm₁_le (abs_nonneg _) hε_t
    have hb3 : |μE₀ - μΦ₀| * |μE₁ - μΦ₁| ≤ ε_tail * ε_tail :=
      mul_le_mul hd₀_le hd₁_le (abs_nonneg _) hε_t
    linarith
  rw [htot]
  set Fib := iterCoarseExpect G F.wilsonPlaq aSeq β₀ (cube4 M_oct) r_step
    (fun V ↦
      iterCondExpect G F.wilsonPlaq aSeq β₀ (cube4 M_oct) r_step (fun U ↦ F₀ U * F₁ U) V -
        E₀ V * E₁ V)
  set P_E := iterCoarseExpect G F.wilsonPlaq aSeq β₀ (cube4 M_oct) r_step
    (fun V ↦ E₀ V * E₁ V)
  set P_Φ := iterCoarseExpect G F.wilsonPlaq aSeq β₀ (cube4 M_oct) r_step
    (fun V ↦ Φ₀ V * Φ₁ V)
  have hsplit : (Fib + (P_E - μE₀ * μE₁)) - (P_Φ - μΦ₀ * μΦ₁) =
      Fib + ((P_E - P_Φ) - (μE₀ * μE₁ - μΦ₀ * μΦ₁)) := by ring
  rw [hsplit]
  have ha1 := abs_add_le Fib ((P_E - P_Φ) - (μE₀ * μE₁ - μΦ₀ * μΦ₁))
  have ha2 := abs_sub (P_E - P_Φ) (μE₀ * μE₁ - μΦ₀ * μΦ₁)
  linarith

/-- **`SFLC3c-1` (`dyadic_octave_geom_telescoping`):**
    Uniform geometric telescoping bound across any number `T : ℕ` of dyadic IR octave steps:
    if `0 ≤ C_step`, `1 < γ_ir`, and `∀ k, |f (k + 1) - f k| ≤ C_step / γ_ir ^ k`,
    then for all
    `k₀ T : ℕ`, `|f (k₀ + T) - f k₀| ≤ (C_step * γ_ir / (γ_ir - 1)) / γ_ir ^ k₀`. -/
theorem dyadic_octave_geom_telescoping
    (f : ℕ → ℝ) {C_step γ_ir : ℝ} (hC : 0 ≤ C_step) (hγ : 1 < γ_ir)
    (hstep : ∀ k : ℕ, |f (k + 1) - f k| ≤ C_step / γ_ir ^ k)
    (k₀ T : ℕ) :
    |f (k₀ + T) - f k₀| ≤ (C_step * γ_ir / (γ_ir - 1)) / γ_ir ^ k₀ := by
  have hγ_pos : 0 < γ_ir := lt_trans zero_lt_one hγ
  have hsub_pos : 0 < γ_ir - 1 := sub_pos.mpr hγ
  have hrec : ∀ n : ℕ,
      |f (k₀ + n) - f k₀| ≤
        (C_step * γ_ir / ((γ_ir - 1) * γ_ir ^ k₀)) * (1 - (1 / γ_ir) ^ n) := by
    intro n
    induction n with
    | zero =>
        simp
    | succ m ih =>
        have htel : f (k₀ + (m + 1)) - f k₀ =
            (f (k₀ + m) - f k₀) + (f (k₀ + m + 1) - f (k₀ + m)) := by
          have hk : k₀ + (m + 1) = k₀ + m + 1 := by omega
          rw [hk]; ring
        rw [htel]
        have hsm := hstep (k₀ + m)
        have halg : (C_step * γ_ir / ((γ_ir - 1) * γ_ir ^ k₀)) * (1 - (1 / γ_ir) ^ m) +
            C_step / γ_ir ^ (k₀ + m) =
            (C_step * γ_ir / ((γ_ir - 1) * γ_ir ^ k₀)) * (1 - (1 / γ_ir) ^ (m + 1)) := by
          rw [_root_.one_div_pow, _root_.one_div_pow, pow_add, pow_succ]
          have hgm : γ_ir ^ m ≠ 0 := pow_ne_zero m hγ_pos.ne'
          have hgk : γ_ir ^ k₀ ≠ 0 := pow_ne_zero k₀ hγ_pos.ne'
          field_simp [hγ_pos.ne', hsub_pos.ne', hgm, hgk]
          ring
        calc |f (k₀ + m) - f k₀ + (f (k₀ + m + 1) - f (k₀ + m))|
            ≤ |f (k₀ + m) - f k₀| + |f (k₀ + m + 1) - f (k₀ + m)| := abs_add_le _ _
          _ ≤ (C_step * γ_ir / ((γ_ir - 1) * γ_ir ^ k₀)) * (1 - (1 / γ_ir) ^ m) +
                C_step / γ_ir ^ (k₀ + m) := add_le_add ih hsm
          _ = (C_step * γ_ir / ((γ_ir - 1) * γ_ir ^ k₀)) * (1 - (1 / γ_ir) ^ (m + 1)) := halg
  have hT := hrec T
  have h1_le : 1 - (1 / γ_ir) ^ T ≤ 1 := by
    have hp : 0 ≤ (1 / γ_ir) ^ T := by positivity
    linarith
  calc |f (k₀ + T) - f k₀|
      ≤ (C_step * γ_ir / ((γ_ir - 1) * γ_ir ^ k₀)) * (1 - (1 / γ_ir) ^ T) := hT
    _ ≤ (C_step * γ_ir / ((γ_ir - 1) * γ_ir ^ k₀)) * 1 :=
        mul_le_mul_of_nonneg_left h1_le (by positivity)
    _ = (C_step * γ_ir / (γ_ir - 1)) / γ_ir ^ k₀ := by
        rw [mul_one, div_div]

/-- **`SFLC3c-2` (`hrg_ir_of_dyadic_octave_step_decay`):**
    Discharges `FOSC2b`'s `(m - s₁)`-step RG/IR-localization transfer `hrg_ir` by telescoping
    an intermediate IR octave chain `C_oct q_uv r m : ℕ → SpacetimeN 2 → ℝ` from
    `k = 0` (`siteCorr` on `cube4 (fixedOctaveSide M₁ q_uv)`) up to
    `k = irOctaveSteps K s₁ q_uv m`
    (`iterCoarseSiteCorr` on `cube4 (uvCoarseSide M₁ K s₁ m)`),
    assuming geometric step decay `η_ir q_uv r / γ_ir ^ k` (`1 < γ_ir`, `η_ir q_uv r → 0`). -/
theorem hrg_ir_of_dyadic_octave_step_decay
    {G_sc : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop)
    (aSeq : ℕ → ℕ → ℝ) (β_cross : ℝ) (δβ : ℕ → ℝ)
    (C_oct : ℕ → ℝ → ℕ → ℕ → SpacetimeN 2 → ℝ)
    {γ_ir : ℝ} (hγ : 1 < γ_ir)
    {η_ir : ℕ → ℝ → ℝ}
    (hη_nn : ∀ (q_uv : ℕ) {r : ℝ}, 0 < r → r ≤ movingOctaveRadiusCap ℓ_conf M₁ →
      0 ≤ η_ir q_uv r)
    (hη_zero : ∀ q_uv : ℕ, Tendsto (η_ir q_uv) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0))
    (hstep_ir : ∀ (q_uv : ℕ) {r : ℝ}, 0 < r → r ≤ movingOctaveRadiusCap ℓ_conf M₁ →
      ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
        ∀ᶠ m : ℕ in atTop,
          ∀ (_hsm : movingOctaveSel ℓ_conf M₁ q_uv r ≤ m) (x : SpacetimeN 2),
            euclidNormSq4 (x 0) ≤ δ ^ 2 →
            euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
            C_oct q_uv r m 0 x =
              siteCorr F_sc.wilsonPlaq
                (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                  (movingOctaveSel ℓ_conf M₁ q_uv r))
                (cube4 (fixedOctaveSide M₁ q_uv))
                (twoLoopSpacing ℓ_conf M₁ (movingOctaveSel ℓ_conf M₁ q_uv r))
                (faithfulRescaledCubeField F_sc
                  (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁)
                    (movingOctaveSel ℓ_conf M₁ q_uv r))
                  (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                    (movingOctaveSel ℓ_conf M₁ q_uv r))
                  (cube4 (fixedOctaveSide M₁ q_uv)))
                2 x ∧
            C_oct q_uv r m (irOctaveSteps K (movingOctaveSel ℓ_conf M₁ q_uv r) q_uv m) x =
              iterCoarseSiteCorr G_sc F_sc.wilsonPlaq (aSeq m)
                (faithfulTwoLoopBetaSchedule F_sc β_cross δβ m)
                (cube4 (uvCoarseSide M₁ K (movingOctaveSel ℓ_conf M₁ q_uv r) m))
                (m - movingOctaveSel ℓ_conf M₁ q_uv r)
                (twoLoopSpacing ℓ_conf M₁ m)
                (faithfulRescaledCubeField F_sc
                  (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
                  (faithfulTwoLoopBetaSchedule F_sc β_cross δβ m)
                  (scaleBox4D (m - movingOctaveSel ℓ_conf M₁ q_uv r)
                    (cube4 (uvCoarseSide M₁ K (movingOctaveSel ℓ_conf M₁ q_uv r) m))))
                2 x ∧
            ∀ k : ℕ,
              r ^ 8 * (Real.log (1 / r)) ^ 2 *
                |C_oct q_uv r m (k + 1) x - C_oct q_uv r m k x| ≤
                η_ir q_uv r / γ_ir ^ k) :
    ∀ (q_uv : ℕ) (ε : ℝ), 0 < ε → ∃ r_rg : ℝ, 0 < r_rg ∧
      ∀ (r : ℝ), 0 < r → r ≤ r_rg → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
        ∀ᶠ m : ℕ in atTop,
          ∀ (_hsm : movingOctaveSel ℓ_conf M₁ q_uv r ≤ m) (x : SpacetimeN 2),
            euclidNormSq4 (x 0) ≤ δ ^ 2 →
            euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
            r ^ 8 * (Real.log (1 / r)) ^ 2 *
              |iterCoarseSiteCorr G_sc F_sc.wilsonPlaq (aSeq m)
                  (faithfulTwoLoopBetaSchedule F_sc β_cross δβ m)
                  (cube4 (uvCoarseSide M₁ K (movingOctaveSel ℓ_conf M₁ q_uv r) m))
                  (m - movingOctaveSel ℓ_conf M₁ q_uv r)
                  (twoLoopSpacing ℓ_conf M₁ m)
                  (faithfulRescaledCubeField F_sc
                    (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
                    (faithfulTwoLoopBetaSchedule F_sc β_cross δβ m)
                    (scaleBox4D (m - movingOctaveSel ℓ_conf M₁ q_uv r)
                      (cube4 (uvCoarseSide M₁ K (movingOctaveSel ℓ_conf M₁ q_uv r) m))))
                  2 x -
                siteCorr F_sc.wilsonPlaq
                  (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                    (movingOctaveSel ℓ_conf M₁ q_uv r))
                  (cube4 (fixedOctaveSide M₁ q_uv))
                  (twoLoopSpacing ℓ_conf M₁ (movingOctaveSel ℓ_conf M₁ q_uv r))
                  (faithfulRescaledCubeField F_sc
                    (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁)
                      (movingOctaveSel ℓ_conf M₁ q_uv r))
                    (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                      (movingOctaveSel ℓ_conf M₁ q_uv r))
                    (cube4 (fixedOctaveSide M₁ q_uv)))
                  2 x| ≤ ε := by
  intro q_uv ε hε
  have hM₁_pos : 0 < M₁ := Nat.pos_of_ne_zero (NeZero.ne M₁)
  have hγ_pos : 0 < γ_ir := lt_trans zero_lt_one hγ
  have hsub_pos : 0 < γ_ir - 1 := sub_pos.mpr hγ
  have hcap_pos : 0 < movingOctaveRadiusCap ℓ_conf M₁ :=
    lt_min (by norm_num) (div_pos hℓ (by positivity))
  have hsc_zero : Tendsto (fun r : ℝ ↦ η_ir q_uv r * γ_ir / (γ_ir - 1))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    have h1 := ((hη_zero q_uv).mul_const γ_ir).div_const (γ_ir - 1)
    simpa using h1
  rw [Metric.tendsto_nhdsWithin_nhds] at hsc_zero
  obtain ⟨δ_r, hδ_r_pos, hδ_r_lt⟩ := hsc_zero ε hε
  let r_rg : ℝ := min (movingOctaveRadiusCap ℓ_conf M₁) (δ_r / 2)
  have hr_rg_pos : 0 < r_rg := lt_min hcap_pos (half_pos hδ_r_pos)
  refine ⟨r_rg, hr_rg_pos, fun r hr_pos hr_le {δ} hδ h4δ ↦ ?_⟩
  have hr_cap : r ≤ movingOctaveRadiusCap ℓ_conf M₁ := le_trans hr_le (min_le_left _ _)
  have hr_dist : dist r 0 < δ_r := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos]
    have hle2 : r ≤ δ_r / 2 := le_trans hr_le (min_le_right _ _)
    linarith
  have hη_eps : η_ir q_uv r * γ_ir / (γ_ir - 1) ≤ ε := by
    have hlt := hδ_r_lt hr_pos hr_dist
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (div_nonneg (mul_nonneg (hη_nn q_uv hr_pos hr_cap) hγ_pos.le) hsub_pos.le)]
      at hlt
    exact hlt.le
  have hbox_ev := ((dyadic_uvCoarseSide_eq_scaleBox4D_fixedOctaveSide M₁ K).2
    hℓ hM₁_pos q_uv hr_pos hr_cap).2 hK_top
  filter_upwards [hbox_ev, hstep_ir q_uv hr_pos hr_cap hδ h4δ] with m _hbox hm hsm x hx0 hx1
  obtain ⟨hc0, hcT, hstep_k⟩ := hm hsm x hx0 hx1
  set w : ℝ := r ^ 8 * (Real.log (1 / r)) ^ 2
  have hw_nn : 0 ≤ w := by dsimp only [w]; positivity
  let f : ℕ → ℝ := fun k ↦ w * C_oct q_uv r m k x
  have hf_step : ∀ k : ℕ, |f (k + 1) - f k| ≤ η_ir q_uv r / γ_ir ^ k := by
    intro k
    dsimp only [f]
    rw [← mul_sub, abs_mul, abs_of_nonneg hw_nn]
    exact hstep_k k
  set T := irOctaveSteps K (movingOctaveSel ℓ_conf M₁ q_uv r) q_uv m
  have htel := dyadic_octave_geom_telescoping f (hη_nn q_uv hr_pos hr_cap) hγ hf_step 0 T
  rw [zero_add, pow_zero, div_one] at htel
  have hlhs : |f T - f 0| =
      w * |C_oct q_uv r m T x - C_oct q_uv r m 0 x| := by
    dsimp only [f]
    rw [← mul_sub, abs_mul, abs_of_nonneg hw_nn]
  rw [hlhs, hcT, hc0] at htel
  exact htel.trans hη_eps

/-- **`SFLC3d` (`sflc_master_hLat_af_sc_and_hv_floor_weld`):**
    Full Wave-6 synthesis composing `SFLC2c`
    (`hsmallField_laplace_of_gaussianWick_and_quartic_pinch`),
    `SFLC3c` (`hrg_ir_of_dyadic_octave_step_decay`), and `FOSC3b`
    (`fosc_master_hLat_af_sc_and_hv_floor_of_smallField_laplace`) to establish simultaneously:
    1. Strict positivity `0 < faithfulTwoLoopBetaSchedule F_sc β_cross δβ m` and `0 < cAFCube`,
    2. Unshifted short-distance 2-point AF `hLat_af`,
    3. Hasenfratz-rescaled short-distance 2-point AF `hLat_af_sc`, and
    4. Non-degenerate deep-UV variance floor `hv_floor` (`0 < c_uv`, `0 < v₀`). -/
theorem sflc_master_hLat_af_sc_and_hv_floor_weld
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (hdim : simpleLieDim L_sc = simpleLieDim L)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop)
    (aSeq : ℕ → ℕ → ℝ)
    {β_cross : ℝ} (hβc : 2 * faithfulOneLoopSlope F_sc ≤ β_cross)
    {δβ : ℕ → ℝ} {B_δ : ℝ} (hB_nn : 0 ≤ B_δ)
    (hδ_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ m)
    (hδ_abs : ∀ m : ℕ, |δβ m| ≤ B_δ)
    (M_lat : ℕ → ℝ → SpacetimeN 2 → Matrix (Fin 6) (Fin 6) ℝ)
    {η_uv : ℕ → ℝ} (hη_uv_nn : ∀ q_uv : ℕ, 0 ≤ η_uv q_uv)
    (hη_uv_zero : Tendsto η_uv atTop (𝓝 0))
    (hprop_uv : ∀ (q_uv : ℕ) {r : ℝ}, 0 < r → r ≤ movingOctaveRadiusCap ℓ_conf M₁ →
      ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r → ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        ∀ α γ : Fin 6, |(M_lat q_uv r x - cbpbContCurvCovMat (x 0 - x 1)) α γ| ≤
          η_uv q_uv / r ^ 4)
    (hquartic_pinch : ∀ (q_uv : ℕ) (ε : ℝ), 0 < ε → ∃ r_q : ℝ, 0 < r_q ∧
      ∀ (r : ℝ), 0 < r → r ≤ r_q → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
        ∀ x : SpacetimeN 2,
          euclidNormSq4 (x 0) ≤ δ ^ 2 →
          euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
          r ^ 8 * (Real.log (1 / r)) ^ 2 *
            |smallFieldCondSiteCorr G_sc F_sc
                (1 / Real.sqrt
                  (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                    (movingOctaveSel ℓ_conf M₁ q_uv r)))
                (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                  (movingOctaveSel ℓ_conf M₁ q_uv r))
                (fixedOctaveSide M₁ q_uv)
                (twoLoopSpacing ℓ_conf M₁ (movingOctaveSel ℓ_conf M₁ q_uv r))
                (faithfulRescaledCubeField F_sc
                  (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁)
                    (movingOctaveSel ℓ_conf M₁ q_uv r))
                  (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                    (movingOctaveSel ℓ_conf M₁ q_uv r))
                  (cube4 (fixedOctaveSide M₁ q_uv)))
                2 x -
              gaussianCurvWickSiteCorr4D d_sc F_sc.c_R (simpleLieDim L)
                (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                  (movingOctaveSel ℓ_conf M₁ q_uv r))
                (M_lat q_uv r x)| ≤ ε)
    (C_oct : ℕ → ℝ → ℕ → ℕ → SpacetimeN 2 → ℝ)
    {γ_ir : ℝ} (hγ : 1 < γ_ir)
    {η_ir : ℕ → ℝ → ℝ}
    (hη_ir_nn : ∀ (q_uv : ℕ) {r : ℝ}, 0 < r → r ≤ movingOctaveRadiusCap ℓ_conf M₁ →
      0 ≤ η_ir q_uv r)
    (hη_ir_zero : ∀ q_uv : ℕ, Tendsto (η_ir q_uv) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0))
    (hstep_ir : ∀ (q_uv : ℕ) {r : ℝ}, 0 < r → r ≤ movingOctaveRadiusCap ℓ_conf M₁ →
      ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
        ∀ᶠ m : ℕ in atTop,
          ∀ (_hsm : movingOctaveSel ℓ_conf M₁ q_uv r ≤ m) (x : SpacetimeN 2),
            euclidNormSq4 (x 0) ≤ δ ^ 2 →
            euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
            C_oct q_uv r m 0 x =
              siteCorr F_sc.wilsonPlaq
                (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                  (movingOctaveSel ℓ_conf M₁ q_uv r))
                (cube4 (fixedOctaveSide M₁ q_uv))
                (twoLoopSpacing ℓ_conf M₁ (movingOctaveSel ℓ_conf M₁ q_uv r))
                (faithfulRescaledCubeField F_sc
                  (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁)
                    (movingOctaveSel ℓ_conf M₁ q_uv r))
                  (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                    (movingOctaveSel ℓ_conf M₁ q_uv r))
                  (cube4 (fixedOctaveSide M₁ q_uv)))
                2 x ∧
            C_oct q_uv r m (irOctaveSteps K (movingOctaveSel ℓ_conf M₁ q_uv r) q_uv m) x =
              iterCoarseSiteCorr G_sc F_sc.wilsonPlaq (aSeq m)
                (faithfulTwoLoopBetaSchedule F_sc β_cross δβ m)
                (cube4 (uvCoarseSide M₁ K (movingOctaveSel ℓ_conf M₁ q_uv r) m))
                (m - movingOctaveSel ℓ_conf M₁ q_uv r)
                (twoLoopSpacing ℓ_conf M₁ m)
                (faithfulRescaledCubeField F_sc
                  (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
                  (faithfulTwoLoopBetaSchedule F_sc β_cross δβ m)
                  (scaleBox4D (m - movingOctaveSel ℓ_conf M₁ q_uv r)
                    (cube4 (uvCoarseSide M₁ K (movingOctaveSel ℓ_conf M₁ q_uv r) m))))
                2 x ∧
            ∀ k : ℕ,
              r ^ 8 * (Real.log (1 / r)) ^ 2 *
                |C_oct q_uv r m (k + 1) x - C_oct q_uv r m k x| ≤
                η_ir q_uv r / γ_ir ^ k) :
    (∀ m : ℕ, 0 < faithfulTwoLoopBetaSchedule F_sc β_cross δβ m) ∧
    0 < cAFCube d_sc F_sc.c_R (simpleLieDim L) ∧
    (∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr F_sc.wilsonPlaq
              (faithfulTwoLoopBetaSchedule F_sc β_cross δβ m)
              (cube4 (twoLoopTorusSide M₁ K m))
              (twoLoopSpacing ℓ_conf M₁ m)
              (faithfulRescaledCubeField F_sc
                (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
                (faithfulTwoLoopBetaSchedule F_sc β_cross δβ m)
                (cube4 (twoLoopTorusSide M₁ K m))) 2 x -
            twoPointRadialAF (cAFCube d_sc F_sc.c_R (simpleLieDim L))
              (euclidNorm4 (x 0 - x 1))| ≤ ε) ∧
    (∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr F_sc.wilsonPlaq
              (faithfulTwoLoopBetaSchedule F_sc β_cross δβ m)
              (cube4 (twoLoopTorusSide M₁ K m))
              (twoLoopSpacing ℓ_conf M₁ m)
              (faithfulRescaledCubeField F_sc
                (killingAmplitudeRatio F_sc L *
                  canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
                (faithfulTwoLoopBetaSchedule F_sc β_cross δβ m)
                (cube4 (twoLoopTorusSide M₁ K m))) 2 x -
            twoPointRadialAF (cAFCube L.repDim (killingRatio L) (simpleLieDim L))
              (euclidNorm4 (x 0 - x 1))| ≤ ε) ∧
    (∃ (s₀ : ℕ) (c_uv v₀ : ℝ),
      0 < c_uv ∧ 0 < v₀ ∧
      (∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
        (deepUVReflPairTest4D ℓ_conf hℓ s₀).1 x ≠ 0 →
        c_uv ≤ (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) ^ 2 *
          siteCorr F_sc.wilsonPlaq
            (faithfulTwoLoopBetaSchedule F_sc β_cross δβ m)
            (cube4 (twoLoopTorusSide M₁ K m))
            (twoLoopSpacing ℓ_conf M₁ m)
            (centred F_sc.wilsonPlaq
              (faithfulTwoLoopBetaSchedule F_sc β_cross δβ m)
              (cube4 (twoLoopTorusSide M₁ K m))
              (plaqCubeCellField F_sc.wilsonPlaq)) 2 x) ∧
      (∀ᶠ m : ℕ in atTop,
        v₀ ≤ (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) ^ 2 *
          deepUVBumpLatVar4D F_sc
            (faithfulTwoLoopBetaSchedule F_sc β_cross δβ m)
            (twoLoopTorusSide M₁ K m)
            (twoLoopSpacing ℓ_conf M₁ m)
            ℓ_conf hℓ s₀)) :=
  fosc_master_hLat_af_sc_and_hv_floor_of_smallField_laplace
    L_sc F_sc L hdim hℓ K aSeq hβc hB_nn hδ_lo hδ_abs
    (hsmallField_laplace_of_gaussianWick_and_quartic_pinch F_sc L hℓ
      hβc hB_nn hδ_lo hδ_abs M_lat hη_uv_nn hη_uv_zero hprop_uv hquartic_pinch)
    (hrg_ir_of_dyadic_octave_step_decay F_sc hℓ hK_top aSeq β_cross δβ C_oct
      hγ hη_ir_nn hη_ir_zero hstep_ir)

/-!
## Section 4 (`SFLC4`): Unconditional `SUNGroup 2` Verification and Non-Abelian / Critical-Ratio
Sharpness Countermodels
-/

section SFLC4Section

open scoped Matrix.Norms.Frobenius

private def su2Quat1 : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, Complex.I; Complex.I, 0]

private def su2Quat2 : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, -1; 1, 0]

private def su2Quat3 : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.I, 0; 0, -Complex.I]

private lemma exp_smul_skew_invol_fin2
    {J : Matrix (Fin 2) (Fin 2) ℂ} (hsq : J * J = -1) (t : ℝ) :
    NormedSpace.exp (t • J) =
      (Real.cos t) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (Real.sin t) • J := by
  let φ : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun s ↦
    NormedSpace.exp (s • (-J)) *
      ((Real.cos s) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (Real.sin s) • J)
  have hderiv : ∀ s : ℝ, HasDerivAt φ 0 s := by
    intro s
    have hd1 : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • (-J)))
        (NormedSpace.exp (s • (-J)) * (-J)) s :=
      hasDerivAt_exp_smul_const (-J) s
    have hd2 : HasDerivAt
        (fun u : ℝ ↦ (Real.cos u) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (Real.sin u) • J)
        ((-Real.sin s) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (Real.cos s) • J) s :=
      ((Real.hasDerivAt_cos s).smul_const (1 : Matrix (Fin 2) (Fin 2) ℂ)).add
        ((Real.hasDerivAt_sin s).smul_const J)
    refine (hd1.mul hd2).congr_deriv ?_
    have halg : (-J) * ((Real.cos s) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (Real.sin s) • J) +
        ((-Real.sin s) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (Real.cos s) • J) = 0 := by
      rw [Matrix.mul_add, Algebra.mul_smul_comm, Algebra.mul_smul_comm, Matrix.mul_one,
        Matrix.neg_mul, hsq, smul_neg, neg_neg, neg_smul]
      abel
    have hmul : NormedSpace.exp (s • (-J)) * (-J) *
          ((Real.cos s) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (Real.sin s) • J) +
        NormedSpace.exp (s • (-J)) *
          ((-Real.sin s) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (Real.cos s) • J) =
        NormedSpace.exp (s • (-J)) *
          ((-J) * ((Real.cos s) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (Real.sin s) • J) +
            ((-Real.sin s) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (Real.cos s) • J)) := by
      rw [Matrix.mul_assoc, ← Matrix.mul_add]
    rw [hmul, halg, Matrix.mul_zero]
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
    (fun s ↦ (hderiv s).deriv) t 0
  have hφ0 : φ 0 = 1 := by
    dsimp only [φ]
    rw [zero_smul, NormedSpace.exp_zero, Real.cos_zero, Real.sin_zero, one_smul, zero_smul,
      add_zero, Matrix.one_mul]
  rw [hφ0] at hconst
  have hl := congrArg (NormedSpace.exp (t • J) * ·) hconst
  dsimp only [φ] at hl
  rw [← Matrix.mul_assoc, smul_neg, exp_mul_exp_neg (t • J), Matrix.one_mul,
    Matrix.mul_one] at hl
  exact hl.symm

private lemma su2Quat_props :
    (su2Quat1ᴴ = -su2Quat1 ∧ su2Quat1 * su2Quat1 = -1) ∧
    (su2Quat2ᴴ = -su2Quat2 ∧ su2Quat2 * su2Quat2 = -1) ∧
    (su2Quat3ᴴ = -su2Quat3 ∧ su2Quat3 * su2Quat3 = -1) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [su2Quat1]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [su2Quat1, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [su2Quat2]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [su2Quat2, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [su2Quat3]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [su2Quat3, Matrix.mul_apply, Fin.sum_univ_two]

private lemma su2Quat1_mem : su2Quat1 ∈ (sunFaithfulGaugeCarrier 2 le_rfl).lieAlg := by
  set F₀ := sunFaithfulGaugeCarrier 2 le_rfl
  obtain ⟨hskew, hsq⟩ := su2Quat_props.1
  refine F₀.hLie_maximal su2Quat1 hskew fun u ↦ ?_
  have hexp := exp_smul_skew_invol_fin2 hsq u
  have hcs := Complex.cos_sq_add_sin_sq (u : ℂ)
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hdet : (NormedSpace.exp (u • su2Quat1)).det = 1 := by
    rw [hexp, Matrix.det_fin_two]
    simp [su2Quat1]
    linear_combination hcs - (Complex.sin (u : ℂ)) ^ 2 * hI2
  exact ⟨⟨expUnitary (u • su2Quat1) (skew_real_smul u hskew), hdet⟩, rfl⟩

private lemma su2Quat2_mem : su2Quat2 ∈ (sunFaithfulGaugeCarrier 2 le_rfl).lieAlg := by
  set F₀ := sunFaithfulGaugeCarrier 2 le_rfl
  obtain ⟨hskew, hsq⟩ := su2Quat_props.2.1
  refine F₀.hLie_maximal su2Quat2 hskew fun u ↦ ?_
  have hexp := exp_smul_skew_invol_fin2 hsq u
  have hcs := Complex.cos_sq_add_sin_sq (u : ℂ)
  have hdet : (NormedSpace.exp (u • su2Quat2)).det = 1 := by
    rw [hexp, Matrix.det_fin_two]
    simp [su2Quat2]
    linear_combination hcs
  exact ⟨⟨expUnitary (u • su2Quat2) (skew_real_smul u hskew), hdet⟩, rfl⟩

private lemma su2Quat3_mem : su2Quat3 ∈ (sunFaithfulGaugeCarrier 2 le_rfl).lieAlg := by
  set F₀ := sunFaithfulGaugeCarrier 2 le_rfl
  obtain ⟨hskew, hsq⟩ := su2Quat_props.2.2
  refine F₀.hLie_maximal su2Quat3 hskew fun u ↦ ?_
  have hexp := exp_smul_skew_invol_fin2 hsq u
  have hcs := Complex.cos_sq_add_sin_sq (u : ℂ)
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hdet : (NormedSpace.exp (u • su2Quat3)).det = 1 := by
    rw [hexp, Matrix.det_fin_two]
    simp [su2Quat3]
    linear_combination hcs - (Complex.sin (u : ℂ)) ^ 2 * hI2
  exact ⟨⟨expUnitary (u • su2Quat3) (skew_real_smul u hskew), hdet⟩, rfl⟩

end SFLC4Section

/-- Explicit `su(2)` Lie-algebra link configuration on `cube4 4` placing unit quaternion
    generators `t • i σ₁`, `t • (-i σ₂)`, `t • i σ₃` on three bonds of plaquette
    `(0, 0 < 1)`,
    witnessing a non-zero `4 * β * sin(t)^3` cubic 3-gluon asymmetry in `wilsonAction4D`. -/
def su2CubicPlaqCfg (t : ℝ) :
    Link4D (cube4 4) → (sunFaithfulGaugeCarrier 2 le_rfl).lieAlg :=
  fun e ↦
    if e = ((0 : Site4D (cube4 4)), 0) then t • ⟨su2Quat1, su2Quat1_mem⟩
    else if e = (shiftSite4D (0 : Site4D (cube4 4)) 0, 1) then t • ⟨su2Quat2, su2Quat2_mem⟩
    else if e = ((0 : Site4D (cube4 4)), 1) then t • ⟨su2Quat3, su2Quat3_mem⟩
    else 0

private lemma wilsonPlaq_inv_eq
    {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (g : G) :
    F.wilsonPlaq g⁻¹ = F.wilsonPlaq g := by
  unfold FaithfulGaugeCarrier.wilsonPlaq ContUnitaryRep.char
  rw [F.rep.ρ_inv, Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]

/-- **`SFLC4a` (`su2_smallField_quadratic_action_and_cAFCube_wick`):**
    Unconditional `SUNGroup 2` (`d = 2, c_R = 4, N_g = 3, cAFCube 2 4 3 = 9 / 7744`)
    specialization of `SFLC1a`–`SFLC1b` and `SFLC2b` (`0` open physics hypotheses). -/
theorem su2_smallField_quadratic_action_and_cAFCube_wick :
    cAFCube 2 4 3 = 9 / 7744 ∧
    (sunFaithfulGaugeCarrier 2 le_rfl).c_R = 4 ∧
    (∀ {M : ℕ} [NeZero M] {ε : ℝ}, 0 < ε →
      ∀ U : Link4D (cube4 M) → SUNGroup 2,
        U ∈ globalPlaqSmallFieldEvent (sunFaithfulGaugeCarrier 2 le_rfl) ε M ↔
          ∀ p : Plaquette4D (cube4 M),
            frobNorm ((sunFaithfulGaugeCarrier 2 le_rfl).rep.ρ
              (plaquetteHolonomy4D U p) - 1) < Real.sqrt (2 * ε)) ∧
    (∀ {M : ℕ} [NeZero M]
      (X : Link4D (cube4 M) → (sunFaithfulGaugeCarrier 2 le_rfl).lieAlg) {δ_A β : ℝ},
      0 ≤ δ_A → δ_A ≤ 1 → 0 ≤ β →
      (∀ e : Link4D (cube4 M), frobNorm (X e).1 ≤ δ_A) →
      |(1 / 2 : ℝ) *
          ((wilsonAction4D (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq β
                (fun _ : Link4D (cube4 M) ↦ 1) -
              wilsonAction4D (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq β
                (faithfulExpConfig (sunFaithfulGaugeCarrier 2 le_rfl) X)) +
            (wilsonAction4D (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq β
                (fun _ : Link4D (cube4 M) ↦ 1) -
              wilsonAction4D (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq β
                (faithfulExpConfig (sunFaithfulGaugeCarrier 2 le_rfl) (-X)))) -
        (β / 2) * ∑ p : Plaquette4D (cube4 M),
          frobNorm (linPlaqCurl (fun e ↦ (X e).1) p) ^ 2| ≤
        624 * β * (M : ℝ) ^ 4 * δ_A ^ 4) ∧
    (∀ {β : ℝ}, β ≠ 0 → ∀ {z : Spacetime4}, 0 < euclidNormSq4 z →
      gaussianCurvWickSiteCorr4D 2 4 3 β (cbpbContCurvCovMat z) =
        (faithfulOneLoopSlope (sunFaithfulGaugeCarrier 2 le_rfl) / β) ^ 2 *
          (9 / 7744 : ℝ) / (euclidNorm4 z) ^ 8) := by
  set F₀ := sunFaithfulGaugeCarrier 2 le_rfl
  let L₂ := su2IsCompactConnectedSimpleLieGroup
  have hcAF : cAFCube 2 4 3 = 9 / 7744 := by
    unfold cAFCube; norm_num
  have hrange₂ : carrierRange (sunIsCompactConnectedSimpleLieGroup 2 le_rfl) =
      carrierRange L₂ := by
    ext u
    constructor
    · rintro ⟨g, rfl⟩; exact ⟨⟨g.1, g.2⟩, rfl⟩
    · rintro ⟨g, rfl⟩; exact ⟨⟨g.1, g.2⟩, rfl⟩
  have hlie₂ : F₀.lieAlg = lieTangent (carrierRange L₂) (isClosed_carrierRange L₂) := by
    change lieTangent (carrierRange (sunIsCompactConnectedSimpleLieGroup 2 le_rfl))
        (isClosed_carrierRange (sunIsCompactConnectedSimpleLieGroup 2 le_rfl)) =
      lieTangent (carrierRange L₂) (isClosed_carrierRange L₂)
    ext X
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun t ↦ hrange₂ ▸ h2 t⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun t ↦ hrange₂.symm ▸ h2 t⟩
  have hcR : F₀.c_R = 4 := by
    obtain ⟨e, _, hspan⟩ := exists_frobOrthonormal_basis F₀.lieAlg
    obtain ⟨w₀, hw₀_ne⟩ : ∃ w : F₀.lieAlg, w.1 ≠ 0 := by
      by_contra hall
      have hall' : ∀ w : F₀.lieAlg, w.1 = 0 := fun w ↦ by_contra fun hw ↦ hall ⟨w, hw⟩
      have hsub : Subsingleton F₀.lieAlg :=
        ⟨fun a b ↦ Subtype.ext ((hall' a).trans (hall' b).symm)⟩
      have h0 : Module.finrank ℝ F₀.lieAlg = 0 := Module.finrank_zero_of_subsingleton
      linarith [F₀.hLie_dim]
    have hk1 := F₀.hKilling_prop e hspan w₀.1 w₀.2 w₀.1 w₀.2
    let e' : Fin _ → lieTangent (carrierRange L₂) (isClosed_carrierRange L₂) :=
      fun i ↦ ⟨(e i).1, hlie₂ ▸ (e i).2⟩
    have hspan' : ∀ w : lieTangent (carrierRange L₂) (isClosed_carrierRange L₂),
        w.1 = linComb e' (fun i ↦ frobInner (e' i).1 w.1) := by
      intro w
      exact hspan ⟨w.1, hlie₂.symm ▸ w.2⟩
    have hw₀_mem : w₀.1 ∈ lieTangent (carrierRange L₂) (isClosed_carrierRange L₂) := by
      rw [← hlie₂]; exact w₀.2
    have hk2 := killingBilinear_eq_killingRatio L₂ e' hspan' hw₀_mem hw₀_mem
    have hkeq : killingBilinear e w₀.1 w₀.1 = killingBilinear e' w₀.1 w₀.1 := rfl
    rw [hkeq, hk2] at hk1
    have hfn_pos : 0 < frobNorm w₀.1 ^ 2 :=
      sq_pos_of_pos (lt_of_le_of_ne (frobNorm_nonneg _)
        (fun h0 ↦ hw₀_ne (frobNorm_eq_zero.mp h0.symm)))
    have hfi_pos : 0 < frobInner w₀.1 w₀.1 := by
      rw [frobInner_self_eq_frobNorm_sq]; exact hfn_pos
    have heq_k : F₀.c_R = killingRatio L₂ := (mul_right_cancel₀ hfi_pos.ne' hk1).symm
    exact heq_k.trans killingRatio_su2_eq_kappaFund.1
  refine ⟨hcAF, hcR, fun {M} _ {ε} hε U ↦
      (globalPlaqSmallFieldEvent_frobNorm_iff_and_action_deficit F₀).2.2.1 hε U,
    fun {M} _ X {δ_A β} hδ0 hδ1 hβ hX ↦
      ((faithfulExpConfig_smallField_and_wilsonAction4D_quadratic_expansion
        F₀ X hδ0 hδ1 hX).2.1 hβ).2,
    fun {β} hβ {z} hz ↦ ?_⟩
  have hwick := (gaussianCurvWick_cAFCube_identity_and_perturb_bound F₀ 3).1 hβ hz
  rw [hcR, hcAF] at hwick
  exact hwick

private lemma wilsonAction4D_sub_eq_single_cube4
    {G : Type*} [Group G] (s : G → ℝ) (β : ℝ) {M : ℕ} [NeZero M]
    (U₁ U₂ : Link4D (cube4 M) → G) (p₀ : Plaquette4D (cube4 M))
    (hother : ∀ p : Plaquette4D (cube4 M), p ≠ p₀ →
      s (plaquetteHolonomy4D U₁ p) - s (plaquetteHolonomy4D U₂ p) = 0) :
    wilsonAction4D s β U₁ - wilsonAction4D s β U₂ =
      β * (s (plaquetteHolonomy4D U₁ p₀) - s (plaquetteHolonomy4D U₂ p₀)) := by
  unfold wilsonAction4D
  rw [← mul_sub, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single p₀ (fun p _ hp ↦ hother p hp)
      (fun hp0 ↦ False.elim (hp0 (Finset.mem_univ p₀)))]

/-- **`SFLC4b` (`su2_cubic_nonAbelian_and_critical_ratio_foils`):**
    Concrete compiled sharpness countermodels (`0` open hypotheses) refuting all four forged
    controls together with an exact non-abelian 3-gluon cubic asymmetry formula on `cube4 4`:
    1. `faithfulExpConfig F₂ 0 = 1 ∉ globalPlaqSmallFieldEvent F₂ 0 4 = ∅` (refuting
       `32 * δ_A^2 ≤ ε` in `Forged1`),
    2. `movingOctaveSel 1 1 0 1 = 0 < 0 + 1` (refuting `r ≤ ℓ_conf` in `Forged2`),
    3. At `γ_ir = 1`, `f k = (k : ℝ)` satisfies `|f (k + 1) - f k| = 1 ≤ 1 / 1^k` yet
       `∀ B : ℝ, ∃ T : ℕ, B < |f T - f 0|` (refuting `1 ≤ γ_ir` in `Forged3`),
    4. `faithfulTwoLoopBetaSchedule F₂ (2 * c₁) (fun _ ↦ -3 * c₁) 0 ≤
       -(70 / 121) * c₁ < 0`
       (refuting `-3 * c₁ ≤ δβ m` in `Forged4`), and
    5. On `cube4 4`,
       `wilsonAction4D F₀.wilsonPlaq β (faithfulExpConfig F₀ (su2CubicPlaqCfg t)) -
       wilsonAction4D F₀.wilsonPlaq β (faithfulExpConfig F₀ (-su2CubicPlaqCfg t)) =
       4 * β * Real.sin t ^ 3` (`= (1 / 2) * β` at `t = π / 6`). -/
theorem su2_cubic_nonAbelian_and_critical_ratio_foils :
    (∀ (F₂ : FaithfulGaugeCarrier (SUNGroup 2) 2),
      faithfulExpConfig F₂ (0 : Link4D (cube4 4) → F₂.lieAlg) = (fun _ ↦ 1) ∧
      faithfulExpConfig F₂ (0 : Link4D (cube4 4) → F₂.lieAlg) ∉
        globalPlaqSmallFieldEvent F₂ 0 4) ∧
    (movingOctaveSel 1 1 0 1 = 0 ∧ ¬ (0 + 1 ≤ movingOctaveSel 1 1 0 1)) ∧
    ((∀ k : ℕ, |(((k + 1 : ℕ) : ℝ) - (k : ℝ))| ≤ 1 / (1 : ℝ) ^ k) ∧
      (∀ B : ℝ, ∃ T : ℕ, B < |((T : ℝ) - ((0 : ℕ) : ℝ))|)) ∧
    (∀ (F₂ : FaithfulGaugeCarrier (SUNGroup 2) 2),
      faithfulTwoLoopBetaSchedule F₂ (2 * faithfulOneLoopSlope F₂)
        (fun _ ↦ -3 * faithfulOneLoopSlope F₂) 0 ≤
          -(70 / 121 : ℝ) * faithfulOneLoopSlope F₂ ∧
      faithfulTwoLoopBetaSchedule F₂ (2 * faithfulOneLoopSlope F₂)
        (fun _ ↦ -3 * faithfulOneLoopSlope F₂) 0 < 0) ∧
    (∀ (β t : ℝ),
      wilsonAction4D (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq β
          (faithfulExpConfig (sunFaithfulGaugeCarrier 2 le_rfl) (su2CubicPlaqCfg t)) -
        wilsonAction4D (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq β
          (faithfulExpConfig (sunFaithfulGaugeCarrier 2 le_rfl) (-su2CubicPlaqCfg t)) =
        4 * β * Real.sin t ^ 3 ∧
      wilsonAction4D (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq β
          (faithfulExpConfig (sunFaithfulGaugeCarrier 2 le_rfl) (su2CubicPlaqCfg (Real.pi / 6))) -
        wilsonAction4D (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq β
          (faithfulExpConfig (sunFaithfulGaugeCarrier 2 le_rfl)
            (-su2CubicPlaqCfg (Real.pi / 6))) =
        (1 / 2 : ℝ) * β) := by
  refine ⟨fun F₂ ↦ ?_, ?_, ?_, fun F₂ ↦ ?_, fun β t ↦ ?_⟩
  · have hexp0 :
        faithfulExpConfig F₂ (0 : Link4D (cube4 4) → F₂.lieAlg) = (fun _ ↦ 1) := by
      funext e; exact faithfulLieExp_zero F₂
    have hempty := (su2_smallField_empty_nonpos_and_zero_beta_foils.1 F₂ (M := 4) le_rfl 1).1
    rw [hempty]
    exact ⟨hexp0, Set.notMem_empty _⟩
  · have hsel : movingOctaveSel 1 1 0 1 = 0 := by
      unfold movingOctaveSel
      norm_num
    exact ⟨hsel, by rw [hsel]; omega⟩
  · refine ⟨fun k ↦ ?_, fun B ↦ ?_⟩
    · push_cast
      rw [add_sub_cancel_left, abs_one, one_pow, div_one]
    · refine ⟨Nat.floor (max 0 B) + 1, ?_⟩
      push_cast
      rw [sub_zero, abs_of_pos (by positivity)]
      have hlt := Nat.lt_floor_add_one (max 0 B)
      have hle : B ≤ max 0 B := le_max_right 0 B
      linarith
  · have hcR : 0 < F₂.c_R := F₂.hc_R_pos
    have hc₁ : 0 < faithfulOneLoopSlope F₂ := by
      unfold faithfulOneLoopSlope; positivity
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hlog2_le1 : Real.log 2 ≤ 1 := by
      have h := Real.log_le_log zero_lt_two h2e
      rwa [Real.log_exp] at h
    have heval : faithfulTwoLoopBetaSchedule F₂ (2 * faithfulOneLoopSlope F₂)
        (fun _ ↦ -3 * faithfulOneLoopSlope F₂) 0 =
        -faithfulOneLoopSlope F₂ +
          faithfulOneLoopSlope F₂ * (51 / 121 : ℝ) * Real.log 2 := by
      unfold faithfulTwoLoopBetaSchedule
      dsimp only
      have hdiv2 : 2 * faithfulOneLoopSlope F₂ / faithfulOneLoopSlope F₂ = 2 :=
        mul_div_cancel_right₀ 2 hc₁.ne'
      rw [Nat.cast_zero, zero_mul, add_zero, zero_mul, add_zero, hdiv2]
      ring
    have hle70 : faithfulTwoLoopBetaSchedule F₂ (2 * faithfulOneLoopSlope F₂)
        (fun _ ↦ -3 * faithfulOneLoopSlope F₂) 0 ≤
        -(70 / 121 : ℝ) * faithfulOneLoopSlope F₂ := by
      rw [heval]
      nlinarith
    exact ⟨hle70, by linarith⟩
  · set F₀ := sunFaithfulGaugeCarrier 2 le_rfl
    let p₀ : Plaquette4D (cube4 4) := ((0 : Site4D (cube4 4)), ⟨(0, 1), zero_lt_one⟩)
    let e₁₀ : Link4D (cube4 4) := ((0 : Site4D (cube4 4)), 0)
    let e₂₀ : Link4D (cube4 4) := (shiftSite4D (0 : Site4D (cube4 4)) 0, 1)
    let e₄₀ : Link4D (cube4 4) := ((0 : Site4D (cube4 4)), 1)
    have hc_diff : ∀ u : ℝ,
        wilsonAction4D F₀.wilsonPlaq β (faithfulExpConfig F₀ (su2CubicPlaqCfg u)) -
          wilsonAction4D F₀.wilsonPlaq β (faithfulExpConfig F₀ (-su2CubicPlaqCfg u)) =
          4 * β * Real.sin u ^ 3 := by
      intro u
      set X := su2CubicPlaqCfg u
      have he12 : e₁₀ ≠ e₂₀ := fun h ↦ absurd (congrArg Prod.snd h) (by decide)
      have he14 : e₁₀ ≠ e₄₀ := fun h ↦ absurd (congrArg Prod.snd h) (by decide)
      have he24 : e₂₀ ≠ e₄₀ := by
        intro h
        have h1 := congrFun (congrArg Prod.fst h) 0
        dsimp only [e₂₀, e₄₀, shiftSite4D] at h1
        rw [Function.update_self] at h1
        change (0 : ZMod 4) + 1 = 0 at h1
        rw [zero_add] at h1
        exact absurd (congrArg ZMod.val h1) (by decide)
      have hb3_out : (shiftSite4D (0 : Site4D (cube4 4)) 1, (0 : Fin 4)) ≠ e₁₀ ∧
          (shiftSite4D (0 : Site4D (cube4 4)) 1, (0 : Fin 4)) ≠ e₂₀ ∧
          (shiftSite4D (0 : Site4D (cube4 4)) 1, (0 : Fin 4)) ≠ e₄₀ := by
        refine ⟨?_, fun h ↦ absurd (congrArg Prod.snd h) (by decide),
          fun h ↦ absurd (congrArg Prod.snd h) (by decide)⟩
        intro h
        have h1 := congrFun (congrArg Prod.fst h) 1
        dsimp only [e₁₀, shiftSite4D] at h1
        rw [Function.update_self] at h1
        change (0 : ZMod 4) + 1 = 0 at h1
        rw [zero_add] at h1
        exact absurd (congrArg ZMod.val h1) (by decide)
      have hX_e1 : X e₁₀ = u • ⟨su2Quat1, su2Quat1_mem⟩ := by
        dsimp only [X, su2CubicPlaqCfg]
        rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn rfl)]
      have hX_e2 : X e₂₀ = u • ⟨su2Quat2, su2Quat2_mem⟩ := by
        dsimp only [X, su2CubicPlaqCfg]
        rw [ite_eq_right_iff.mpr fun h ↦ False.elim (he12 h.symm),
          ite_eq_left_iff.mpr fun hn ↦ False.elim (hn rfl)]
      have hX_e4 : X e₄₀ = u • ⟨su2Quat3, su2Quat3_mem⟩ := by
        dsimp only [X, su2CubicPlaqCfg]
        rw [ite_eq_right_iff.mpr fun h ↦ False.elim (he14 h.symm),
          ite_eq_right_iff.mpr fun h ↦ False.elim (he24 h.symm),
          ite_eq_left_iff.mpr fun hn ↦ False.elim (hn rfl)]
      have hX_b3 : X (shiftSite4D (0 : Site4D (cube4 4)) 1, 0) = 0 := by
        dsimp only [X, su2CubicPlaqCfg]
        rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hb3_out.1 h),
          ite_eq_right_iff.mpr fun h ↦ False.elim (hb3_out.2.1 h),
          ite_eq_right_iff.mpr fun h ↦ False.elim (hb3_out.2.2 h)]
      have hother_zero : ∀ p : Plaquette4D (cube4 4), p ≠ p₀ →
          F₀.wilsonPlaq (plaquetteHolonomy4D (faithfulExpConfig F₀ X) p) -
            F₀.wilsonPlaq (plaquetteHolonomy4D (faithfulExpConfig F₀ (-X)) p) = 0 := by
        intro p hp_ne
        rcases p with ⟨x, ⟨⟨μ, ν⟩, hμν⟩⟩
        let b₁ : Link4D (cube4 4) := (x, μ)
        let b₂ : Link4D (cube4 4) := (shiftSite4D x μ, ν)
        let b₃ : Link4D (cube4 4) := (shiftSite4D x ν, μ)
        let b₄ : Link4D (cube4 4) := (x, ν)
        have hnot_mem_of_dir_ge2 : ∀ {y : Site4D (cube4 4)} {ρ : Fin 4},
            ρ ≠ 0 → ρ ≠ 1 → X (y, ρ) = 0 := by
          intro y ρ hρ0 hρ1
          dsimp only [X, su2CubicPlaqCfg]
          rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hρ0 (congrArg Prod.snd h)),
            ite_eq_right_iff.mpr fun h ↦ False.elim (hρ1 (congrArg Prod.snd h)),
            ite_eq_right_iff.mpr fun h ↦ False.elim (hρ1 (congrArg Prod.snd h))]
        have hsite_coord_zero : ∀ {y : Site4D (cube4 4)} {ρ τ : Fin 4},
            τ ≠ 0 → X (y, ρ) ≠ 0 → y τ = 0 := by
          intro y ρ τ hτ0 hXne
          dsimp only [X, su2CubicPlaqCfg] at hXne
          by_cases h1 : (y, ρ) = ((0 : Site4D (cube4 4)), 0)
          · have hy := congrArg Prod.fst h1; subst hy; rfl
          · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (h1 h)] at hXne
            by_cases h2 : (y, ρ) = (shiftSite4D (0 : Site4D (cube4 4)) 0, 1)
            · have hy := congrArg Prod.fst h2; subst hy
              dsimp only [shiftSite4D]
              rw [Function.update_of_ne hτ0]; rfl
            · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (h2 h)] at hXne
              by_cases h3 : (y, ρ) = ((0 : Site4D (cube4 4)), 1)
              · have hy := congrArg Prod.fst h3; subst hy; rfl
              · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (h3 h)] at hXne
                exact absurd rfl hXne
        have hat_most_one : (X b₂ = 0 ∧ X b₃ = 0 ∧ X b₄ = 0) ∨
            (X b₁ = 0 ∧ X b₃ = 0 ∧ X b₄ = 0) ∨
            (X b₁ = 0 ∧ X b₂ = 0 ∧ X b₄ = 0) ∨
            (X b₁ = 0 ∧ X b₂ = 0 ∧ X b₃ = 0) := by
          by_cases hν1 : ν = 1
          · subst hν1
            have hlt1 : μ < 1 := hμν
            have hμ0 : μ = 0 := by
              fin_cases μ
              · rfl
              · exact absurd hlt1 (by decide)
              · exact absurd hlt1 (by decide)
              · exact absurd hlt1 (by decide)
            subst hμ0
            have hx_ne0 : x ≠ 0 := by
              intro hx0; subst hx0
              apply hp_ne
              exact Prod.ext rfl (Subtype.ext rfl)
            have hb₁0 : X b₁ = 0 := by
              dsimp only [b₁, X, su2CubicPlaqCfg]
              rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hx_ne0 (congrArg Prod.fst h)),
                ite_eq_right_iff.mpr fun h ↦ False.elim ((by decide : (0 : Fin 4) ≠ 1)
                  (congrArg Prod.snd h)),
                ite_eq_right_iff.mpr fun h ↦ False.elim ((by decide : (0 : Fin 4) ≠ 1)
                  (congrArg Prod.snd h))]
            by_cases hb₃ : X b₃ = 0
            · by_cases hb₄ : X b₄ = 0
              · exact Or.inr (Or.inl ⟨hb₁0, hb₃, hb₄⟩)
              · right; right; right
                refine ⟨hb₁0, ?_, hb₃⟩
                have hb4_eq : x = shiftSite4D (0 : Site4D (cube4 4)) 0 := by
                  dsimp only [b₄, X, su2CubicPlaqCfg] at hb₄
                  rw [ite_eq_right_iff.mpr fun h ↦ False.elim ((by decide : (1 : Fin 4) ≠ 0)
                    (congrArg Prod.snd h))] at hb₄
                  by_cases heq2 : (x, (1 : Fin 4)) = (shiftSite4D (0 : Site4D (cube4 4)) 0, 1)
                  · exact congrArg Prod.fst heq2
                  · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (heq2 h),
                      ite_eq_right_iff.mpr fun h ↦ False.elim (hx_ne0 (congrArg Prod.fst h))]
                      at hb₄
                    exact absurd rfl hb₄
                subst hb4_eq
                dsimp only [b₂, X, su2CubicPlaqCfg]
                have h2_0 : (shiftSite4D (shiftSite4D (0 : Site4D (cube4 4)) 0) 0) 0 = 2 := by
                  dsimp only [shiftSite4D]
                  rw [Function.update_self, Function.update_self]
                  decide
                have hne_s0 : shiftSite4D (shiftSite4D (0 : Site4D (cube4 4)) 0) 0 ≠ 0 := by
                  intro h; rw [h] at h2_0; exact absurd h2_0 (by decide)
                have hne_s1 : shiftSite4D (shiftSite4D (0 : Site4D (cube4 4)) 0) 0 ≠
                    shiftSite4D (0 : Site4D (cube4 4)) 0 := by
                  intro h
                  rw [h] at h2_0
                  dsimp only [shiftSite4D] at h2_0
                  rw [Function.update_self] at h2_0
                  exact absurd h2_0 (by decide)
                rw [ite_eq_right_iff.mpr fun h ↦ False.elim ((by decide : (1 : Fin 4) ≠ 0)
                    (congrArg Prod.snd h)),
                  ite_eq_right_iff.mpr fun h ↦ False.elim (hne_s1 (congrArg Prod.fst h)),
                  ite_eq_right_iff.mpr fun h ↦ False.elim (hne_s0 (congrArg Prod.fst h))]
            · right; right; left
              have hsh0 : shiftSite4D x 1 = 0 := by
                dsimp only [b₃, X, su2CubicPlaqCfg] at hb₃
                by_cases h1 : (shiftSite4D x 1, (0 : Fin 4)) = ((0 : Site4D (cube4 4)), 0)
                · exact congrArg Prod.fst h1
                · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (h1 h),
                    ite_eq_right_iff.mpr fun h ↦ False.elim ((by decide : (0 : Fin 4) ≠ 1)
                      (congrArg Prod.snd h)),
                    ite_eq_right_iff.mpr fun h ↦ False.elim ((by decide : (0 : Fin 4) ≠ 1)
                      (congrArg Prod.snd h))] at hb₃
                  exact absurd rfl hb₃
              have hx1_ne0 : x 1 ≠ 0 := by
                intro hx10
                have h := congrFun hsh0 1
                dsimp only [shiftSite4D] at h
                rw [Function.update_self, hx10] at h
                exact absurd h (by decide)
              have hb₂0 : X b₂ = 0 := by
                by_contra hb₂_ne
                have hc := hsite_coord_zero (by decide : (1 : Fin 4) ≠ 0) hb₂_ne
                dsimp only [shiftSite4D] at hc
                rw [Function.update_of_ne (by decide : (1 : Fin 4) ≠ 0)] at hc
                exact hx1_ne0 hc
              have hb₄0 : X b₄ = 0 := by
                by_contra hb₄_ne
                exact hx1_ne0 (hsite_coord_zero (by decide : (1 : Fin 4) ≠ 0) hb₄_ne)
              exact ⟨hb₁0, hb₂0, hb₄0⟩
          · have hν0 : ν ≠ 0 := by intro h0; subst h0; exact Nat.not_lt_zero _ hμν
            have hb₂0 : X b₂ = 0 := hnot_mem_of_dir_ge2 hν0 hν1
            have hb₄0 : X b₄ = 0 := hnot_mem_of_dir_ge2 hν0 hν1
            by_cases hb₁ : X b₁ = 0
            · exact Or.inr (Or.inr (Or.inl ⟨hb₁, hb₂0, hb₄0⟩))
            · left
              refine ⟨hb₂0, ?_, hb₄0⟩
              by_contra hb₃_ne
              have hxν0 := hsite_coord_zero hν0 hb₁
              have hshν0 := hsite_coord_zero hν0 hb₃_ne
              dsimp only [shiftSite4D] at hshν0
              rw [Function.update_self, hxν0] at hshν0
              have hshν0' : ((0 : ZMod 4) + 1) = 0 := hshν0
              exact absurd hshν0' (by decide)
        have hhol_inv :
            plaquetteHolonomy4D (faithfulExpConfig F₀ (-X)) (x, ⟨(μ, ν), hμν⟩) =
            (plaquetteHolonomy4D (faithfulExpConfig F₀ X) (x, ⟨(μ, ν), hμν⟩))⁻¹ := by
          unfold plaquetteHolonomy4D faithfulExpConfig
          simp only [Pi.neg_apply, faithfulLieExp_neg]
          change (faithfulLieExp F₀ (X b₁))⁻¹ * (faithfulLieExp F₀ (X b₂))⁻¹ *
              ((faithfulLieExp F₀ (X b₃))⁻¹)⁻¹ *
                ((faithfulLieExp F₀ (X b₄))⁻¹)⁻¹ =
            (faithfulLieExp F₀ (X b₁) * faithfulLieExp F₀ (X b₂) *
              (faithfulLieExp F₀ (X b₃))⁻¹ * (faithfulLieExp F₀ (X b₄))⁻¹)⁻¹
          rcases hat_most_one with
            ⟨h2, h3, h4⟩ | ⟨h1, h3, h4⟩ | ⟨h1, h2, h4⟩ | ⟨h1, h2, h3⟩
          · rw [h2, h3, h4, faithfulLieExp_zero]; group
          · rw [h1, h3, h4, faithfulLieExp_zero]; group
          · rw [h1, h2, h4, faithfulLieExp_zero]; group
          · rw [h1, h2, h3, faithfulLieExp_zero]; group
        rw [hhol_inv, wilsonPlaq_inv_eq, sub_self]
      have hp0_val : ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) →
          F₀.wilsonPlaq
            (plaquetteHolonomy4D (faithfulExpConfig F₀ (sgn • X)) p₀) =
          2 * Real.cos (sgn * u) ^ 3 + 2 * Real.sin (sgn * u) ^ 3 := by
        intro sgn _hsgn
        unfold FaithfulGaugeCarrier.wilsonPlaq ContUnitaryRep.char plaquetteHolonomy4D
          faithfulExpConfig
        dsimp only [p₀]
        simp only [F₀.rep.ρ_mul, F₀.rep.ρ_inv, Pi.smul_apply, faithfulLieExp_rep]
        change (Matrix.trace
          (NormedSpace.exp (sgn • X e₁₀).1 * NormedSpace.exp (sgn • X e₂₀).1 *
            (NormedSpace.exp (sgn • X (shiftSite4D 0 1, 0)).1)ᴴ *
            (NormedSpace.exp (sgn • X e₄₀).1)ᴴ)).re = _
        rw [hX_e1, hX_e2, hX_b3, hX_e4, smul_zero, Submodule.coe_zero, NormedSpace.exp_zero,
          Matrix.conjTranspose_one, Matrix.mul_one]
        have he1 : (sgn • (u • (⟨su2Quat1, su2Quat1_mem⟩ : F₀.lieAlg))).1 =
            (sgn * u) • su2Quat1 := by
          rw [smul_smul]; rfl
        have he2 : (sgn • (u • (⟨su2Quat2, su2Quat2_mem⟩ : F₀.lieAlg))).1 =
            (sgn * u) • su2Quat2 := by
          rw [smul_smul]; rfl
        have he4 : (sgn • (u • (⟨su2Quat3, su2Quat3_mem⟩ : F₀.lieAlg))).1 =
            (sgn * u) • su2Quat3 := by
          rw [smul_smul]; rfl
        rw [he1, he2, he4,
          exp_smul_skew_invol_fin2 su2Quat_props.1.2 (sgn * u),
          exp_smul_skew_invol_fin2 su2Quat_props.2.1.2 (sgn * u),
          exp_smul_skew_invol_fin2 su2Quat_props.2.2.2 (sgn * u)]
        have htr_gen : ∀ (cr sr : ℝ),
            Matrix.trace
              (((cr • (1 : Matrix (Fin 2) (Fin 2) ℂ) + sr • su2Quat1) *
                  (cr • (1 : Matrix (Fin 2) (Fin 2) ℂ) + sr • su2Quat2)) *
                (cr • (1 : Matrix (Fin 2) (Fin 2) ℂ) + sr • su2Quat3)ᴴ) =
              (2 * cr ^ 3 + 2 * sr ^ 3 : ℝ) := by
          intro cr sr
          have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
          simp [su2Quat1, su2Quat2, su2Quat3, Matrix.trace_fin_two, Matrix.mul_apply,
            Fin.sum_univ_two]
          linear_combination -(2 * (sr : ℂ) ^ 3) * hI2
        have htr := htr_gen (Real.cos (sgn * u)) (Real.sin (sgn * u))
        rw [htr, Complex.ofReal_re]
      have hp0_pos : F₀.wilsonPlaq (plaquetteHolonomy4D (faithfulExpConfig F₀ X) p₀) =
          2 * Real.cos u ^ 3 + 2 * Real.sin u ^ 3 := by
        simpa using hp0_val 1 (Or.inl rfl)
      have hp0_neg : F₀.wilsonPlaq (plaquetteHolonomy4D (faithfulExpConfig F₀ (-X)) p₀) =
          2 * Real.cos u ^ 3 - 2 * Real.sin u ^ 3 := by
        have h := hp0_val (-1) (Or.inr rfl)
        have hnegX : (-1 : ℝ) • X = -X := neg_one_smul ℝ X
        rw [hnegX, neg_one_mul, Real.cos_neg, Real.sin_neg] at h
        linarith
      rw [wilsonAction4D_sub_eq_single_cube4 F₀.wilsonPlaq β
        (faithfulExpConfig F₀ X) (faithfulExpConfig F₀ (-X)) p₀ hother_zero,
        hp0_pos, hp0_neg]
      ring
    refine ⟨hc_diff t, ?_⟩
    rw [hc_diff (Real.pi / 6), Real.sin_pi_div_six]
    ring

end

end Aperanton.SmallFieldLaplaceCoulombAndIROctaveStability4D

