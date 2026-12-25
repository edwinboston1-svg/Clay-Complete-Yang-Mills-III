/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SmallFieldLaplaceCoulombAndIROctaveStability4D

/-!
# 4D Punctured-Brillouin Riemann Discretization & Comb-Tree Axial-Gauge Saddle (`LGAS1`–`LGAS4`)

Wave-8 (`LGAS1`–`LGAS4`) companion advancing Wall 2A.2–2A.4 (`hprop_uv`, `hquartic_pinch`, and
`hrg_ir` along simultaneously UV-refining and IR-expanding octaves
`lgasPaddedOctaveSide M₁ q_uv := fixedOctaveSide M₁ (2 * q_uv)`), incorporating the `§9BY`,
`§9CA`, and `§9CJ` kernel-audit conditions:

1. **Section 1 (`LGAS1` — 4D Punctured-Brillouin IR Ball, Annulus Lipschitz, Half-Period Lattice
   Cell Displacement `lgasCellDisp4D`, and Joint `(q_uv, r)` Wick Coulomb Limit):**
   - `punctured_brillouin_fourDim_ir_ball_and_lipschitz_bounds` (`LGAS1a`, `0` open hypotheses):
     proves `(intCube4D (m + 1) \ intCube4D m).card = (2 * m + 3)^4 - (2 * m + 1)^4`,
     `∑_{n ∈ intCube4D N \ {0}} 1 / |n|^2 ≤ 40 * N * (N + 1)`, uniform 4-torus IR-ball scalar
     `O((δ_ir + h_p)^2)` and curvature-mode `O((2 * δ_ir + h_p)^4)` Riemann sums, and annulus
     Lipschitz regularity `(4 * |z| + 16 / δ_ir) * |p - q|` on `{δ_ir ≤ |p|}` (`0 < δ_ir`).
   - `lgasCellDisp4D_lattice_halfPeriod_and_invEighth_diff` (`LGAS1b-0`, `0` open hypotheses):
     aligns propagator displacements with `siteCorr` / `smallFieldCondSiteCorr` cell indices
     `lgasCellDisp4D a_oct x = fun μ ↦ a_oct * (cellIdx a_oct 2 x 0 μ - cellIdx a_oct 2 x 1 μ)`
     (`z ∈ a_oct · ℤ^4`, `§9CJ.4`), proving `2 * euclidNorm4 z_lat ≤ L_pad * a₁`
     (`|z_lat μ| ≤ L_pad * a₁ / 2`) for `3 ≤ q_uv` (`§9CJ.1–3`) and
     `r^8 * |1 / |z_lat|^8 - 1 / |x 0 - x 1|^8| ≤ 2^35 / 2^q_uv`.
   - `riemann_ir_annulus_oscillatory_cutoff_to_hprop_uv` (`LGAS1b`): restricts `hosc_cutoff`
     strictly to lattice points `n : Fin 4 → ℤ` in
     `2 * euclidNorm4 (a_oct · n) ≤ L_pad * a_oct` and yields joint
     `∀ ε > 0, ∃ q₀, ∀ q_uv ≥ q₀, ∃ r_w > 0` Gaussian Wick Coulomb convergence.
2. **Section 2 (`LGAS2` — Ball-Rooted Comb-Tree Axial Gauge Measure Equivalence, Positive-Definite
   Tree-Fixed Curl Hessian, and Joint `(q_uv, r)` Saddle Pinch):**
   - `ymExpect4D_and_smallField_axialGauge_ball_enclosure` (`LGAS2a`, `0` open hypotheses) and
     `treeFixed_linPlaqCurl_coercive_and_zero_kernel` (`LGAS2b`, `0` open hypotheses).
   - `axialGauge_even_saddle_ratio_to_hquartic_pinch` (`LGAS2c`): composes `LGAS2a` + `LGAS2b`
     into unified comb-tree ball enclosure & Hessian coercivity (`§9CJ.6`), proves `cosh` and
     probability-ball ratio bounds, and derives the joint `(q_uv, r)` saddle pinch from
     `C_sad q_uv / √β_{s₁} + η_wrap_sad q_uv` (`Tendsto η_wrap_sad atTop (𝓝 0)`).
3. **Section 3 (`LGAS3` — Concrete Octave Correlator Chains & Master `FOSC` Weld):**
   - `lgasPaddedOctave_truncation_and_ir_telescoping` (`LGAS3a`) and
     `lgas_paddedOctave_master_hLat_af_sc_and_hv_floor_weld` (`LGAS3b`): eliminates free `M_lat`,
     `C_oct`, and `aSeq` binders (`§9CA.1`, `§9CJ.7`) via `lgasIrVolumeOctaveCorr` and
     `lgasRgStepOctaveCorr`, proves general even-side `r`-independent truncation (`§9CJ.8`), and
     welds joint `(q_uv, r)` bounds into `hLat_af`, `hLat_af_sc`, and `hv_floor`.
4. **Section 4 (`LGAS4` — `Rule 15.6` `SUNGroup 2` & `SUNGroup 3` Checks + `§9CJ.1` Torus
   Periodicity + 2D vs 4D IR Foil + Four Compiled Countermodels):**
   - `lgas_su2_and_su3_axialGauge_hessian_checks` (`LGAS4a`, `0` open hypotheses) and
     `fourDim_vs_twoDim_ir_foil_and_forged_countermodels` (`LGAS4b`, `0` open hypotheses).

## Classical attribution (`W = 0`)

4D Brillouin-zone Green-function discretization, contractible axial-gauge comb trees (Creutz 1977,
Balaban 1984–1989), and Elitzur's local gauge-invariance theorem (Elitzur 1975) are classical
(`W = 0`; the machine-checked 4D Lean 4 formalization is what is earned).

## What this file does not prove

- Half-period lattice oscillatory UV cutoff (`hosc_cutoff`), joint `(q_uv, r)` small-field saddle
  pinch (`hsaddle_joint`), and joint `(q_uv, r)` `lgasIrVolumeOctaveCorr` / `lgasRgStepOctaveCorr`
  step decay (`hir_rg_step`) remain explicit hypotheses in
  `lgas_paddedOctave_master_hLat_af_sc_and_hv_floor_weld`;
  `hLat_af`, `hLat_af_sc`, and `hv_floor` are not proved unconditionally from the bare 4D Wilson
  measure here.
- `(UNB)` is not proved.
- `hoffB` is not proved.
- `hseq` and `hmgf` are not proved.
- The four-dimensional continuum Yang–Mills mass gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.LatticeGreenRiemannDiscretizationAndAxialSaddleDischarge4D

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.WilsonTimeSymmetries4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.AllCompactSimpleLieGroups
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.QuotientContinuumUniversality4D
open Aperanton.LieExpHaarJacobian4D Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.SmallFieldBrascampLiebFibre4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.PlaquetteBCHSymanzikExpansion4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.SuzukiEMTAndNonTrivial4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.ToronRigidityAndGraphCombesThomas4D
open Aperanton.UVContractibleAxialGaugeAndPyramidCollar4D
open Aperanton.CoarseBallPropagatorSumAndBetaBallWeld4D
open Aperanton.MovingOctaveAsymptoticFreedomAndTreeCumulant4D
open Aperanton.FixedOctaveSmallFieldTruncationAndCoulombAF4D
open Aperanton.SmallFieldLaplaceCoulombAndIROctaveStability4D

noncomputable section

/-!
## Section 1 (`LGAS1`): 4D Punctured-Brillouin IR Ball, Annulus Lipschitz Regularity, and
Oscillatory Riemann-Sum Discretization
-/

/-- Centered integer Brillouin coordinate in `[-⌊L_pad / 2⌋, L_pad - 1 - ⌊L_pad / 2⌋]` for
    `c : ZMod L_pad`, mapping `0 ↦ 0` injectively with
    `|lgasBrillouinCoord L_pad c| ≤ L_pad / 2`. -/
def lgasBrillouinCoord (L_pad : ℕ) (c : ZMod L_pad) : ℤ :=
  if 2 * c.val ≤ L_pad then (c.val : ℤ) else (c.val : ℤ) - (L_pad : ℤ)

/-- Physical 4D torus Brillouin wavevector `p_μ = (2 π / (L_pad * a_oct)) * n_μ` associated to
    discrete mode `m : Site4D (cube4 L_pad)`. -/
def lgasTorusWavevec4D (L_pad : ℕ) (a_oct : ℝ) (m : Site4D (cube4 L_pad)) : Spacetime4 :=
  fun μ ↦ (2 * Real.pi / ((L_pad : ℝ) * a_oct)) * (lgasBrillouinCoord L_pad (m μ) : ℝ)

/-- Symmetric central-difference lattice derivative symbol `sin(a_oct * p_μ) / a_oct`. -/
def lgasCurvSymDiffVec4D (a_oct : ℝ) (p : Spacetime4) : Spacetime4 :=
  fun μ ↦ Real.sin (a_oct * p μ) / a_oct

/-- Linearized curvature polarization amplitude `k_μ δ_{ν,τ} - k_ν δ_{μ,τ}` on plane
    `a : Fin 6` (`(μ, ν) = planePair4D a`) for gauge polarization `τ : Fin 4`. -/
def lgasCurvPlanePolAmp4D (k_vec : Spacetime4) (τ : Fin 4) (a : Fin 6) : ℝ :=
  (if (planePair4D a).2 = τ then k_vec (planePair4D a).1 else 0) -
    (if (planePair4D a).1 = τ then k_vec (planePair4D a).2 else 0)

/-- Continuum `6 × 6` momentum-space Maxwell curvature mode matrix at wavevector `p`. -/
def lgasContCurvModeMat4D (p : Spacetime4) : Matrix (Fin 6) (Fin 6) ℝ :=
  fun a b ↦
    (∑ τ : Fin 4, lgasCurvPlanePolAmp4D p τ a * lgasCurvPlanePolAmp4D p τ b) / euclidNormSq4 p

/-- Lattice `6 × 6` momentum-space transverse Maxwell curvature mode matrix at spacing `a_oct`. -/
def lgasLatCurvModeMat4D (a_oct : ℝ) (p : Spacetime4) : Matrix (Fin 6) (Fin 6) ℝ :=
  fun a b ↦
    (∑ τ : Fin 4,
      lgasCurvPlanePolAmp4D (lgasCurvSymDiffVec4D a_oct p) τ a *
        lgasCurvPlanePolAmp4D (lgasCurvSymDiffVec4D a_oct p) τ b) /
      cbpbLatMomSq4D a_oct p

/-- Finite-torus 4D transverse lattice Maxwell curvature `6 × 6` covariance matrix on
    `(ℤ / L_pad ℤ)^4` at spacing `a_oct` and physical separation `z : Spacetime4`. -/
def lgasTransverseCurvCovMat4D
    (L_pad : ℕ) [NeZero L_pad] (a_oct : ℝ) (z : Spacetime4) : Matrix (Fin 6) (Fin 6) ℝ :=
  ((1 / ((L_pad : ℝ) * a_oct)) ^ 4) •
    ∑ m : Site4D (cube4 L_pad),
      Real.cos (∑ μ : Fin 4, lgasTorusWavevec4D L_pad a_oct m μ * z μ) •
        lgasLatCurvModeMat4D a_oct (lgasTorusWavevec4D L_pad a_oct m)

/-- Physical lattice cell displacement `a_oct · (cellIdx(x 0) - cellIdx(x 1)) ∈ a_oct · ℤ^4`
    read by `siteCorr` and `smallFieldCondSiteCorr` (`§9CJ.4`). -/
def lgasCellDisp4D (a_oct : ℝ) (x : SpacetimeN 2) : Spacetime4 :=
  fun μ ↦ a_oct * ((cellIdx a_oct 2 x 0 μ - cellIdx a_oct 2 x 1 μ : ℤ) : ℝ)

/-- Centered 4D integer `ℓ^∞`-cube `[-N, N]^4 ⊂ ℤ^4`. -/
def intCube4D (N : ℕ) : Finset (Fin 4 → ℤ) :=
  Fintype.piFinset fun _ : Fin 4 ↦ Finset.Icc (-(N : ℤ)) (N : ℤ)

/-- Centered 2D integer `ℓ^∞`-cube `[-N, N]^2 ⊂ ℤ^2` (for the 2D IR phase-space foil). -/
def intCube2D (N : ℕ) : Finset (Fin 2 → ℤ) :=
  Fintype.piFinset fun _ : Fin 2 ↦ Finset.Icc (-(N : ℤ)) (N : ℤ)

private def lgasPolSignIdx (τ : Fin 4) (a : Fin 6) : ℝ × Fin 4 :=
  if (planePair4D a).2 = τ then (1, (planePair4D a).1)
  else if (planePair4D a).1 = τ then (-1, (planePair4D a).2)
  else (0, 0)

private lemma lgasCurvPlanePolAmp4D_eq_sign (k_vec : Spacetime4) (τ : Fin 4) (a : Fin 6) :
    lgasCurvPlanePolAmp4D k_vec τ a = (lgasPolSignIdx τ a).1 * k_vec (lgasPolSignIdx τ a).2 ∧
    |(lgasPolSignIdx τ a).1| ≤ 1 := by
  fin_cases a <;> fin_cases τ <;>
    simp [lgasCurvPlanePolAmp4D, lgasPolSignIdx, planePair4D]

private lemma card_icc_symm_nat (N : ℕ) :
    (Finset.Icc (-(N : ℤ)) (N : ℤ)).card = 2 * N + 1 := by
  rw [Int.card_Icc]
  omega

private lemma card_intCube4D (N : ℕ) :
    (intCube4D N).card = (2 * N + 1) ^ 4 := by
  unfold intCube4D
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    card_icc_symm_nat]

private lemma card_intCube2D (N : ℕ) :
    (intCube2D N).card = (2 * N + 1) ^ 2 := by
  unfold intCube2D
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    card_icc_symm_nat]

private lemma mem_intCube4D_iff {N : ℕ} {n : Fin 4 → ℤ} :
    n ∈ intCube4D N ↔ ∀ μ : Fin 4, |n μ| ≤ (N : ℤ) := by
  unfold intCube4D
  rw [Fintype.mem_piFinset]
  constructor
  · intro h μ
    have hm := Finset.mem_Icc.mp (h μ)
    exact abs_le.mpr hm
  · intro h μ
    exact Finset.mem_Icc.mpr (abs_le.mp (h μ))

private lemma mem_intCube2D_iff {N : ℕ} {n : Fin 2 → ℤ} :
    n ∈ intCube2D N ↔ ∀ μ : Fin 2, |n μ| ≤ (N : ℤ) := by
  unfold intCube2D
  rw [Fintype.mem_piFinset]
  constructor
  · intro h μ
    exact abs_le.mpr (Finset.mem_Icc.mp (h μ))
  · intro h μ
    exact Finset.mem_Icc.mpr (abs_le.mp (h μ))

private lemma intCube4D_mono {M N : ℕ} (h : M ≤ N) :
    intCube4D M ⊆ intCube4D N := by
  intro n hn
  rw [mem_intCube4D_iff] at hn ⊢
  intro μ
  exact (hn μ).trans (by exact_mod_cast h)

private lemma intCube2D_mono {M N : ℕ} (h : M ≤ N) :
    intCube2D M ⊆ intCube2D N := by
  intro n hn
  rw [mem_intCube2D_iff] at hn ⊢
  intro μ
  exact (hn μ).trans (by exact_mod_cast h)

private lemma intCube4D_shell_card (m : ℕ) :
    (intCube4D (m + 1) \ intCube4D m).card = (2 * m + 3) ^ 4 - (2 * m + 1) ^ 4 ∧
    ((intCube4D (m + 1) \ intCube4D m).card : ℝ) =
      64 * ((m : ℝ) + 1) ^ 3 + 16 * ((m : ℝ) + 1) := by
  have hsub := intCube4D_mono (Nat.le_succ m)
  have hadd := Finset.card_sdiff_add_card_eq_card hsub
  have hc1 : (intCube4D (m + 1)).card = (2 * m + 3) ^ 4 := by
    have h23 : 2 * (m + 1) + 1 = 2 * m + 3 := by ring
    rw [card_intCube4D, h23]
  have hc0 : (intCube4D m).card = (2 * m + 1) ^ 4 := card_intCube4D m
  rw [hc1, hc0] at hadd
  refine ⟨Nat.eq_sub_of_add_eq hadd, ?_⟩
  have hcast : ((intCube4D (m + 1) \ intCube4D m).card : ℝ) +
      (((2 * m + 1) ^ 4 : ℕ) : ℝ) = (((2 * m + 3) ^ 4 : ℕ) : ℝ) := by
    exact_mod_cast hadd
  push_cast at hcast
  linarith [show (2 * (m : ℝ) + 3) ^ 4 - (2 * (m : ℝ) + 1) ^ 4 =
    64 * ((m : ℝ) + 1) ^ 3 + 16 * ((m : ℝ) + 1) by ring]

private lemma intCube4D_inv_sq_sum_le :
    ∀ N : ℕ,
      (∑ n ∈ intCube4D N \ {0}, (1 / ∑ τ : Fin 4, (n τ : ℝ) ^ 2)) ≤
        40 * (N : ℝ) * ((N : ℝ) + 1) := by
  intro N
  induction N with
  | zero =>
    have h0 : intCube4D 0 \ {0} = ∅ := by
      ext n
      simp only [Finset.mem_sdiff, mem_intCube4D_iff, Nat.cast_zero, Finset.mem_singleton,
        Finset.notMem_empty, iff_false, not_and, Classical.not_not]
      intro hn
      funext μ
      exact abs_nonpos_iff.mp (hn μ)
    rw [h0, Finset.sum_empty]
    norm_num
  | succ m ih =>
    have h0_mem : (0 : Fin 4 → ℤ) ∈ intCube4D m := by
      rw [mem_intCube4D_iff]
      intro μ; simp
    have hpart : intCube4D (m + 1) \ {0} =
        (intCube4D m \ {0}) ∪ (intCube4D (m + 1) \ intCube4D m) := by
      ext n
      simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_union]
      have hsub : n ∈ intCube4D m → n ∈ intCube4D (m + 1) := fun h ↦
        intCube4D_mono (Nat.le_succ m) h
      by_cases hm : n ∈ intCube4D m
      · simp [hm, hsub hm]
      · have hne0 : n ≠ 0 := fun h0 ↦ hm (h0 ▸ h0_mem)
        simp [hm, hne0]
    have hdisj : Disjoint (intCube4D m \ {0}) (intCube4D (m + 1) \ intCube4D m) := by
      rw [Finset.disjoint_left]
      intro n hn1 hn2
      exact (Finset.mem_sdiff.mp hn2).2 (Finset.mem_sdiff.mp hn1).1
    rw [hpart, Finset.sum_union hdisj]
    have hshell_term : ∀ n ∈ intCube4D (m + 1) \ intCube4D m,
        (1 / ∑ τ : Fin 4, (n τ : ℝ) ^ 2) ≤ 1 / ((m : ℝ) + 1) ^ 2 := by
      intro n hn
      have hnot : ¬ ∀ μ : Fin 4, |n μ| ≤ (m : ℤ) := by
        rw [← mem_intCube4D_iff]
        exact (Finset.mem_sdiff.mp hn).2
      obtain ⟨μ, hμ⟩ : ∃ μ : Fin 4, (m : ℤ) + 1 ≤ |n μ| := by
        by_contra hall
        apply hnot
        intro μ
        have hlt : ¬ ((m : ℤ) + 1 ≤ |n μ|) := fun h ↦ hall ⟨μ, h⟩
        omega
      have hμ_r : (m : ℝ) + 1 ≤ |(n μ : ℝ)| := by exact_mod_cast hμ
      have hsq_lo : ((m : ℝ) + 1) ^ 2 ≤ ∑ τ : Fin 4, (n τ : ℝ) ^ 2 := by
        calc ((m : ℝ) + 1) ^ 2
            ≤ |(n μ : ℝ)| ^ 2 := pow_le_pow_left₀ (by positivity) hμ_r 2
          _ = (n μ : ℝ) ^ 2 := sq_abs _
          _ ≤ ∑ τ : Fin 4, (n τ : ℝ) ^ 2 :=
              Finset.single_le_sum (f := fun τ : Fin 4 ↦ (n τ : ℝ) ^ 2)
                (fun τ _ ↦ sq_nonneg _) (Finset.mem_univ μ)
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) hsq_lo
    have hshell_sum : (∑ n ∈ intCube4D (m + 1) \ intCube4D m,
          (1 / ∑ τ : Fin 4, (n τ : ℝ) ^ 2)) ≤ 80 * ((m : ℝ) + 1) := by
      calc (∑ n ∈ intCube4D (m + 1) \ intCube4D m, (1 / ∑ τ : Fin 4, (n τ : ℝ) ^ 2))
          ≤ ∑ _n ∈ intCube4D (m + 1) \ intCube4D m, (1 / ((m : ℝ) + 1) ^ 2) :=
            Finset.sum_le_sum hshell_term
        _ = ((intCube4D (m + 1) \ intCube4D m).card : ℝ) * (1 / ((m : ℝ) + 1) ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = (64 * ((m : ℝ) + 1) ^ 3 + 16 * ((m : ℝ) + 1)) / ((m : ℝ) + 1) ^ 2 := by
            rw [(intCube4D_shell_card m).2, mul_one_div]
        _ ≤ (80 * ((m : ℝ) + 1) ^ 3) / ((m : ℝ) + 1) ^ 2 := by
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            have h1 : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by nlinarith
            nlinarith
        _ = 80 * ((m : ℝ) + 1) := by
            have hm_pos : (m : ℝ) + 1 ≠ 0 := by positivity
            field_simp [hm_pos]
    push_cast
    linarith [show 40 * (m : ℝ) * ((m : ℝ) + 1) + 80 * ((m : ℝ) + 1) =
      40 * ((m : ℝ) + 1) * ((m : ℝ) + 1 + 1) by ring]

private lemma lgasBrillouinCoord_props {L_pad : ℕ} [NeZero L_pad] :
    Function.Injective (lgasBrillouinCoord L_pad) ∧
    lgasBrillouinCoord L_pad 0 = 0 ∧
    (∀ c : ZMod L_pad, lgasBrillouinCoord L_pad c = 0 ↔ c = 0) ∧
    (∀ c : ZMod L_pad, |(lgasBrillouinCoord L_pad c : ℝ)| ≤ (L_pad : ℝ) / 2) := by
  have hlt : ∀ c : ZMod L_pad, c.val < L_pad := ZMod.val_lt
  refine ⟨?_, ?_, fun c ↦ ?_, fun c ↦ ?_⟩
  · intro c₁ c₂ heq
    unfold lgasBrillouinCoord at heq
    have h1 := hlt c₁
    have h2 := hlt c₂
    have hv : c₁.val = c₂.val := by
      by_cases ha : 2 * c₁.val ≤ L_pad <;> by_cases hb : 2 * c₂.val ≤ L_pad
      · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h ha),
          ite_eq_left_iff.mpr fun h ↦ False.elim (h hb)] at heq
        omega
      · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h ha),
          ite_eq_right_iff.mpr fun h ↦ False.elim (hb h)] at heq
        omega
      · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (ha h),
          ite_eq_left_iff.mpr fun h ↦ False.elim (h hb)] at heq
        omega
      · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (ha h),
          ite_eq_right_iff.mpr fun h ↦ False.elim (hb h)] at heq
        omega
    exact ZMod.val_injective L_pad hv
  · unfold lgasBrillouinCoord
    rw [ZMod.val_zero]
    simp
  · constructor
    · intro hz
      unfold lgasBrillouinCoord at hz
      have hc := hlt c
      by_cases h2 : 2 * c.val ≤ L_pad
      · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h h2)] at hz
        have hc0 : c.val = 0 := by omega
        rw [← ZMod.natCast_zmod_val c, hc0, Nat.cast_zero]
      · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (h2 h)] at hz
        omega
    · rintro rfl
      unfold lgasBrillouinCoord
      rw [ZMod.val_zero]
      simp
  · unfold lgasBrillouinCoord
    have hc := hlt c
    by_cases h2 : 2 * c.val ≤ L_pad
    · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h h2)]
      push_cast
      rw [abs_of_nonneg (Nat.cast_nonneg c.val)]
      have h2r : (2 : ℝ) * (c.val : ℝ) ≤ (L_pad : ℝ) := by exact_mod_cast h2
      linarith
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (h2 h)]
      push_cast
      have hgt : (L_pad : ℝ) < 2 * (c.val : ℝ) := by
        have hn : L_pad < 2 * c.val := by omega
        exact_mod_cast hn
      have hlt_r : (c.val : ℝ) < (L_pad : ℝ) := by exact_mod_cast hc
      rw [abs_of_neg (by linarith)]
      linarith

private lemma contCurv_pair_lipschitz_on_annulus
    {δ_ir : ℝ} (hδ : 0 < δ_ir) (μ ρ : Fin 4)
    {p q : Spacetime4} (hp : δ_ir ≤ euclidNorm4 p) (hq : δ_ir ≤ euclidNorm4 q) :
    |(p μ * p ρ) / euclidNormSq4 p - (q μ * q ρ) / euclidNormSq4 q| ≤
      (4 / δ_ir) * euclidNorm4 (p - q) := by
  have hdir : ∀ {u v : Spacetime4},
      δ_ir ≤ euclidNorm4 u → euclidNorm4 u ≤ euclidNorm4 v →
      |(v μ * v ρ) / euclidNormSq4 v - (u μ * u ρ) / euclidNormSq4 u| ≤
        (4 / δ_ir) * euclidNorm4 (v - u) := by
    intro u v hu huv
    have hu_pos : 0 < euclidNorm4 u := lt_of_lt_of_le hδ hu
    have hv_pos : 0 < euclidNorm4 v := lt_of_lt_of_le hu_pos huv
    have hu_sq_nn : 0 ≤ euclidNormSq4 u := Finset.sum_nonneg fun τ _ ↦ sq_nonneg (u τ)
    have hv_sq_nn : 0 ≤ euclidNormSq4 v := Finset.sum_nonneg fun τ _ ↦ sq_nonneg (v τ)
    have hu_sq : (euclidNorm4 u) ^ 2 = euclidNormSq4 u := Real.sq_sqrt hu_sq_nn
    have hv_sq : (euclidNorm4 v) ^ 2 = euclidNormSq4 v := Real.sq_sqrt hv_sq_nn
    have hu2_pos : 0 < euclidNormSq4 u := by rw [← hu_sq]; exact sq_pos_of_pos hu_pos
    have hv2_pos : 0 < euclidNormSq4 v := by rw [← hv_sq]; exact sq_pos_of_pos hv_pos
    have hcoord : ∀ (w : Spacetime4) (τ : Fin 4), |w τ| ≤ euclidNorm4 w := fun w τ ↦ by
      unfold euclidNorm4
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt
        (Finset.single_le_sum (fun κ _ ↦ sq_nonneg (w κ)) (Finset.mem_univ τ))
    have hnorm_sub : |euclidNorm4 v - euclidNorm4 u| ≤ euclidNorm4 (v - u) := by
      -- Minkowski triangle inequality on ℝ^4 via Cauchy-Schwarz:
      have htri : ∀ a b : Spacetime4, euclidNorm4 (a + b) ≤ euclidNorm4 a + euclidNorm4 b := by
        intro a b
        have hcs : (∑ τ : Fin 4, a τ * b τ) ≤ euclidNorm4 a * euclidNorm4 b := by
          have h1 : (∑ τ : Fin 4, a τ * b τ) ≤ ∑ τ : Fin 4, |a τ| * |b τ| :=
            Finset.sum_le_sum fun τ _ ↦ (le_abs_self _).trans_eq (abs_mul _ _)
          have hsq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
            (fun τ : Fin 4 ↦ |a τ|) (fun τ : Fin 4 ↦ |b τ|)
          simp_rw [sq_abs] at hsq
          have hrt := Real.sqrt_le_sqrt hsq
          rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)),
            Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hrt
          exact h1.trans hrt
        have hsum_sq : euclidNormSq4 (a + b) ≤ (euclidNorm4 a + euclidNorm4 b) ^ 2 := by
          have ha_sq : (euclidNorm4 a) ^ 2 = euclidNormSq4 a :=
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          have hb_sq : (euclidNorm4 b) ^ 2 = euclidNormSq4 b :=
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          have hexp : euclidNormSq4 (a + b) =
              euclidNormSq4 a + euclidNormSq4 b + 2 * ∑ τ : Fin 4, a τ * b τ := by
            unfold euclidNormSq4
            simp only [Pi.add_apply]
            rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun τ _ ↦ by ring
          nlinarith
        calc euclidNorm4 (a + b) = Real.sqrt (euclidNormSq4 (a + b)) := rfl
          _ ≤ Real.sqrt ((euclidNorm4 a + euclidNorm4 b) ^ 2) := Real.sqrt_le_sqrt hsum_sq
          _ = euclidNorm4 a + euclidNorm4 b :=
              Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      have h1 : euclidNorm4 v ≤ euclidNorm4 (v - u) + euclidNorm4 u := by
        have h := htri (v - u) u
        rwa [sub_add_cancel] at h
      have h2 : euclidNorm4 u ≤ euclidNorm4 (v - u) + euclidNorm4 v := by
        have h := htri (u - v) v
        rw [sub_add_cancel] at h
        have hsym : euclidNorm4 (u - v) = euclidNorm4 (v - u) := by
          unfold euclidNorm4 euclidNormSq4
          congr 1
          exact Finset.sum_congr rfl fun τ _ ↦ by simp only [Pi.sub_apply]; ring
        rwa [hsym] at h
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hsplit : (v μ * v ρ) / euclidNormSq4 v - (u μ * u ρ) / euclidNormSq4 u =
        ((v μ - u μ) * v ρ + u μ * (v ρ - u ρ)) / (euclidNorm4 v) ^ 2 +
          ((u μ * u ρ) / (euclidNorm4 u) ^ 2) *
            (((euclidNorm4 u) ^ 2 - (euclidNorm4 v) ^ 2) / (euclidNorm4 v) ^ 2) := by
      rw [hu_sq, hv_sq]
      field_simp [hu2_pos.ne', hv2_pos.ne']
      ring
    rw [hsplit]
    set D := euclidNorm4 (v - u)
    have hD_nn : 0 ≤ D := Real.sqrt_nonneg _
    have ht1 : |((v μ - u μ) * v ρ + u μ * (v ρ - u ρ)) / (euclidNorm4 v) ^ 2| ≤
        2 * D / euclidNorm4 v := by
      rw [abs_div, abs_of_pos (sq_pos_of_pos hv_pos)]
      have ha := abs_add_le ((v μ - u μ) * v ρ) (u μ * (v ρ - u ρ))
      have hb1 : |(v μ - u μ) * v ρ| ≤ D * euclidNorm4 v := by
        rw [abs_mul]
        exact mul_le_mul (hcoord (v - u) μ) (hcoord v ρ) (abs_nonneg _) hD_nn
      have hb2 : |u μ * (v ρ - u ρ)| ≤ D * euclidNorm4 v := by
        rw [abs_mul]
        calc |u μ| * |v ρ - u ρ| ≤ euclidNorm4 u * D :=
              mul_le_mul (hcoord u μ) (hcoord (v - u) ρ) (abs_nonneg _) hu_pos.le
          _ ≤ euclidNorm4 v * D := mul_le_mul_of_nonneg_right huv hD_nn
          _ = D * euclidNorm4 v := mul_comm _ _
      calc |(v μ - u μ) * v ρ + u μ * (v ρ - u ρ)| / (euclidNorm4 v) ^ 2
          ≤ (2 * D * euclidNorm4 v) / (euclidNorm4 v) ^ 2 :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ = 2 * D / euclidNorm4 v := by field_simp [hv_pos.ne']
    have huu_le1 : |(u μ * u ρ) / (euclidNorm4 u) ^ 2| ≤ 1 := by
      rw [abs_div, abs_mul, abs_of_pos (sq_pos_of_pos hu_pos), div_le_one (sq_pos_of_pos hu_pos)]
      calc |u μ| * |u ρ| ≤ euclidNorm4 u * euclidNorm4 u :=
            mul_le_mul (hcoord u μ) (hcoord u ρ) (abs_nonneg _) hu_pos.le
        _ = (euclidNorm4 u) ^ 2 := (sq _).symm
    have ht2 : |((u μ * u ρ) / (euclidNorm4 u) ^ 2) *
          (((euclidNorm4 u) ^ 2 - (euclidNorm4 v) ^ 2) / (euclidNorm4 v) ^ 2)| ≤
        2 * D / euclidNorm4 v := by
      rw [abs_mul]
      have hdiff_sq : |((euclidNorm4 u) ^ 2 - (euclidNorm4 v) ^ 2) / (euclidNorm4 v) ^ 2| ≤
          2 * D / euclidNorm4 v := by
        have hfac : (euclidNorm4 u) ^ 2 - (euclidNorm4 v) ^ 2 =
            -(euclidNorm4 v - euclidNorm4 u) * (euclidNorm4 u + euclidNorm4 v) := by ring
        rw [hfac, abs_div, abs_mul, abs_neg,
          abs_of_pos (add_pos hu_pos hv_pos), abs_of_pos (sq_pos_of_pos hv_pos)]
        calc |euclidNorm4 v - euclidNorm4 u| * (euclidNorm4 u + euclidNorm4 v) /
                (euclidNorm4 v) ^ 2
            ≤ (D * (2 * euclidNorm4 v)) / (euclidNorm4 v) ^ 2 :=
              div_le_div_of_nonneg_right
                (mul_le_mul hnorm_sub (by linarith) (by positivity) hD_nn)
                (by positivity)
          _ = 2 * D / euclidNorm4 v := by field_simp [hv_pos.ne']
      calc |(u μ * u ρ) / (euclidNorm4 u) ^ 2| *
              |((euclidNorm4 u) ^ 2 - (euclidNorm4 v) ^ 2) / (euclidNorm4 v) ^ 2|
          ≤ 1 * (2 * D / euclidNorm4 v) :=
            mul_le_mul huu_le1 hdiff_sq (abs_nonneg _) zero_le_one
        _ = 2 * D / euclidNorm4 v := one_mul _
    have h4v : 4 * D / euclidNorm4 v ≤ (4 / δ_ir) * D := by
      rw [mul_comm (4 / δ_ir) D, mul_div_assoc', mul_comm D 4]
      exact div_le_div_of_nonneg_left (by positivity) hδ (hu.trans huv)
    have ha_tot := abs_add_le
      (((v μ - u μ) * v ρ + u μ * (v ρ - u ρ)) / (euclidNorm4 v) ^ 2)
      (((u μ * u ρ) / (euclidNorm4 u) ^ 2) *
        (((euclidNorm4 u) ^ 2 - (euclidNorm4 v) ^ 2) / (euclidNorm4 v) ^ 2))
    have hsum_v : 2 * D / euclidNorm4 v + 2 * D / euclidNorm4 v = 4 * D / euclidNorm4 v := by ring
    linarith
  rcases le_total (euclidNorm4 p) (euclidNorm4 q) with hpq | hqp
  · rw [abs_sub_comm]
    have hsym : euclidNorm4 (q - p) = euclidNorm4 (p - q) := by
      unfold euclidNorm4 euclidNormSq4
      congr 1
      exact Finset.sum_congr rfl fun τ _ ↦ by simp only [Pi.sub_apply]; ring
    exact (hdir hp hpq).trans_eq (by rw [hsym])
  · exact hdir hq hqp

/-- **`LGAS1a` (`punctured_brillouin_fourDim_ir_ball_and_lipschitz_bounds`):**
    Unconditional 4D punctured-Brillouin IR-ball and annulus regularity bounds (`0` open
    hypotheses):
    1. Exact 4D `ℓ^∞`-shell count `(intCube4D (m + 1) \ intCube4D m).card = (2*m + 3)^4 -
       (2*m + 1)^4` and uniform 4D integer inverse-square sum
       `∑_{n ∈ intCube4D N \ {0}} 1 / |n|^2 ≤ 40 * N * (N + 1)`.
    2. Uniform 4-torus IR-ball scalar propagator Riemann sum: for `[NeZero L_pad]`, `0 < a_oct`,
       and `0 ≤ δ_ir`,
       `((1 / (L_pad * a_oct))^4) *
       ∑_{m ≠ 0, |p_m| ≤ δ_ir} (1 / cbpbLatMomSq4D a_oct p_m) ≤
       (5 / (4 * π^2)) * (δ_ir + 2 * π / (L_pad * a_oct))^2`.
    3. Uniform 4-torus IR-ball curvature-mode Riemann sum:
       `((1 / (L_pad * a_oct))^4) * ∑_{|p_m| ≤ δ_ir} |cos(p_m · z) *
       lgasLatCurvModeMat4D a_oct p_m a b| ≤
       (1 / (4 * π^2)) * (2 * δ_ir + 2 * π / (L_pad * a_oct))^4`.
    4. Exact annulus Lipschitz regularity (`0 < δ_ir`, `δ_ir ≤ |p|`, `δ_ir ≤ |q|`):
       `|cos(p · z) * lgasContCurvModeMat4D p a b - cos(q · z) * lgasContCurvModeMat4D q a b| ≤
       (4 * |z| + 16 / δ_ir) * euclidNorm4 (p - q)`. -/
theorem punctured_brillouin_fourDim_ir_ball_and_lipschitz_bounds :
    ((∀ m : ℕ, (intCube4D (m + 1) \ intCube4D m).card = (2 * m + 3) ^ 4 - (2 * m + 1) ^ 4) ∧
      ∀ N : ℕ, (∑ n ∈ intCube4D N \ {0}, (1 / ∑ τ : Fin 4, (n τ : ℝ) ^ 2)) ≤
        40 * (N : ℝ) * ((N : ℝ) + 1)) ∧
    (∀ (L_pad : ℕ) [NeZero L_pad] {a_oct δ_ir : ℝ}, 0 < a_oct → 0 ≤ δ_ir →
      ((1 / ((L_pad : ℝ) * a_oct)) ^ 4) *
          (∑ m : Site4D (cube4 L_pad),
            if m ≠ 0 ∧ euclidNorm4 (lgasTorusWavevec4D L_pad a_oct m) ≤ δ_ir then
              1 / cbpbLatMomSq4D a_oct (lgasTorusWavevec4D L_pad a_oct m)
            else 0) ≤
        (5 / (4 * Real.pi ^ 2)) * (δ_ir + 2 * Real.pi / ((L_pad : ℝ) * a_oct)) ^ 2 ∧
      ∀ (z : Spacetime4) (a b : Fin 6),
        ((1 / ((L_pad : ℝ) * a_oct)) ^ 4) *
            (∑ m : Site4D (cube4 L_pad),
              if euclidNorm4 (lgasTorusWavevec4D L_pad a_oct m) ≤ δ_ir then
                |Real.cos (∑ μ : Fin 4, lgasTorusWavevec4D L_pad a_oct m μ * z μ) *
                  lgasLatCurvModeMat4D a_oct (lgasTorusWavevec4D L_pad a_oct m) a b|
              else 0) ≤
          (1 / (4 * Real.pi ^ 2)) * (2 * δ_ir + 2 * Real.pi / ((L_pad : ℝ) * a_oct)) ^ 4) ∧
    (∀ {δ_ir : ℝ}, 0 < δ_ir → ∀ (z : Spacetime4) {p q : Spacetime4},
      δ_ir ≤ euclidNorm4 p → δ_ir ≤ euclidNorm4 q → ∀ a b : Fin 6,
        |Real.cos (∑ μ : Fin 4, p μ * z μ) * lgasContCurvModeMat4D p a b -
            Real.cos (∑ μ : Fin 4, q μ * z μ) * lgasContCurvModeMat4D q a b| ≤
          (4 * euclidNorm4 z + 16 / δ_ir) * euclidNorm4 (p - q)) := by
  refine ⟨⟨fun m ↦ (intCube4D_shell_card m).1, intCube4D_inv_sq_sum_le⟩,
    fun L_pad _ {a_oct δ_ir} ha hδ_nn ↦ ?_,
    fun {δ_ir} hδ z {p q} hp hq a b ↦ ?_⟩
  · have hL_pos : (0 : ℝ) < (L_pad : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne L_pad))
    set h_p : ℝ := 2 * Real.pi / ((L_pad : ℝ) * a_oct)
    have hhp_pos : 0 < h_p := by dsimp only [h_p]; positivity
    let N_ir : ℕ := Nat.floor (δ_ir / h_p)
    have hN_le : (N_ir : ℝ) ≤ δ_ir / h_p := Nat.floor_le (div_nonneg hδ_nn hhp_pos.le)
    let emb : Site4D (cube4 L_pad) → (Fin 4 → ℤ) :=
      fun m μ ↦ lgasBrillouinCoord L_pad (m μ)
    have hemb_inj : Function.Injective emb := by
      intro m₁ m₂ heq
      funext μ
      exact lgasBrillouinCoord_props.1 (congrFun heq μ)
    have hemb_zero : ∀ m : Site4D (cube4 L_pad), emb m = 0 ↔ m = 0 := by
      intro m
      constructor
      · intro h0
        funext μ
        exact (lgasBrillouinCoord_props.2.2.1 (m μ)).mp (congrFun h0 μ)
      · rintro rfl
        funext μ
        exact lgasBrillouinCoord_props.2.1
    have hmem_cube : ∀ m : Site4D (cube4 L_pad),
        euclidNorm4 (lgasTorusWavevec4D L_pad a_oct m) ≤ δ_ir → emb m ∈ intCube4D N_ir := by
      intro m hm_le
      rw [mem_intCube4D_iff]
      intro μ
      have hcoord : |lgasTorusWavevec4D L_pad a_oct m μ| ≤ δ_ir := by
        have h1 : |lgasTorusWavevec4D L_pad a_oct m μ| ≤
            euclidNorm4 (lgasTorusWavevec4D L_pad a_oct m) := by
          unfold euclidNorm4
          rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt
            (Finset.single_le_sum (fun τ _ ↦ sq_nonneg _) (Finset.mem_univ μ))
        exact h1.trans hm_le
      unfold lgasTorusWavevec4D at hcoord
      change |h_p * (emb m μ : ℝ)| ≤ δ_ir at hcoord
      rw [abs_mul, abs_of_pos hhp_pos, ← Int.cast_abs] at hcoord
      have hdiv : ((|emb m μ| : ℤ) : ℝ) ≤ δ_ir / h_p := (le_div_iff₀ hhp_pos).mpr
        (by linarith)
      have hnat_abs : (|emb m μ|.toNat : ℝ) ≤ δ_ir / h_p := by
        have hnn : 0 ≤ |emb m μ| := abs_nonneg _
        have heq_r : (|emb m μ|.toNat : ℝ) = ((|emb m μ| : ℤ) : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hnn
        exact heq_r.trans_le hdiv
      have hfl : |emb m μ|.toNat ≤ N_ir := Nat.le_floor hnat_abs
      have hnn : 0 ≤ |emb m μ| := abs_nonneg _
      have hz_le : |emb m μ| ≤ (N_ir : ℤ) := by
        rw [← Int.toNat_of_nonneg hnn]
        exact_mod_cast hfl
      exact hz_le
    have hcoerc_m : ∀ m : Site4D (cube4 L_pad), m ≠ 0 →
        (4 / Real.pi ^ 2) * (h_p ^ 2 * ∑ τ : Fin 4, (emb m τ : ℝ) ^ 2) ≤
          cbpbLatMomSq4D a_oct (lgasTorusWavevec4D L_pad a_oct m) ∧
        0 < ∑ τ : Fin 4, (emb m τ : ℝ) ^ 2 := by
      intro m hm_ne
      have hne_z : emb m ≠ 0 := fun h0 ↦ hm_ne ((hemb_zero m).mp h0)
      have hex : ∃ τ : Fin 4, emb m τ ≠ 0 := by
        by_contra hall
        apply hne_z
        funext τ
        exact Classical.not_not.mp fun h ↦ hall ⟨τ, h⟩
      obtain ⟨τ₀, hτ₀⟩ := hex
      have hsum_pos : 0 < ∑ τ : Fin 4, (emb m τ : ℝ) ^ 2 := by
        have hpos0 : 0 < (emb m τ₀ : ℝ) ^ 2 :=
          sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hτ₀)
        exact lt_of_lt_of_le hpos0
          (Finset.single_le_sum (f := fun τ : Fin 4 ↦ (emb m τ : ℝ) ^ 2)
            (fun τ _ ↦ sq_nonneg _) (Finset.mem_univ τ₀))
      refine ⟨?_, hsum_pos⟩
      have hnorm_eq : euclidNormSq4 (lgasTorusWavevec4D L_pad a_oct m) =
          h_p ^ 2 * ∑ τ : Fin 4, (emb m τ : ℝ) ^ 2 := by
        unfold euclidNormSq4 lgasTorusWavevec4D
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun τ _ ↦ by dsimp only [h_p, emb]; ring
      rw [← hnorm_eq]
      unfold cbpbLatMomSq4D euclidNormSq4
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun τ _ ↦ ?_
      have hbz_m : |lgasTorusWavevec4D L_pad a_oct m τ| ≤ Real.pi / a_oct := by
        unfold lgasTorusWavevec4D
        rw [abs_mul, abs_of_pos hhp_pos]
        calc h_p * |(lgasBrillouinCoord L_pad (m τ) : ℝ)|
            ≤ h_p * ((L_pad : ℝ) / 2) :=
              mul_le_mul_of_nonneg_left (lgasBrillouinCoord_props.2.2.2 (m τ)) hhp_pos.le
          _ = Real.pi / a_oct := by dsimp only [h_p]; field_simp [hL_pos.ne', ha.ne']
      have hθ_le : |a_oct * lgasTorusWavevec4D L_pad a_oct m τ / 2| ≤ Real.pi / 2 := by
        have habs : |a_oct * lgasTorusWavevec4D L_pad a_oct m τ / 2| =
            a_oct * |lgasTorusWavevec4D L_pad a_oct m τ| / 2 := by
          rw [abs_div, abs_mul, abs_of_pos ha, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        rw [habs]
        have hm := mul_le_mul_of_nonneg_left hbz_m ha.le
        rw [mul_div_cancel₀ Real.pi ha.ne'] at hm
        linarith
      have hjord := Real.mul_abs_le_abs_sin hθ_le
      have hsq := pow_le_pow_left₀
        (mul_nonneg (div_nonneg zero_le_two Real.pi_pos.le) (abs_nonneg _)) hjord 2
      rw [sq_abs] at hsq
      have hlhs_eq : (4 / a_oct ^ 2) *
          (2 / Real.pi * |a_oct * lgasTorusWavevec4D L_pad a_oct m τ / 2|) ^ 2 =
          (4 / Real.pi ^ 2) * (lgasTorusWavevec4D L_pad a_oct m τ) ^ 2 := by
        rw [mul_pow, sq_abs]
        field_simp [ha.ne', Real.pi_pos.ne']
      rw [← hlhs_eq]
      exact mul_le_mul_of_nonneg_left hsq (by positivity)
    refine ⟨?_, fun z a b ↦ ?_⟩
    · -- Scalar propagator IR-ball sum:
      let S_m := Finset.univ.filter fun m : Site4D (cube4 L_pad) ↦
        m ≠ 0 ∧ euclidNorm4 (lgasTorusWavevec4D L_pad a_oct m) ≤ δ_ir
      have hsum_flt :
          (∑ m : Site4D (cube4 L_pad),
            if m ≠ 0 ∧ euclidNorm4 (lgasTorusWavevec4D L_pad a_oct m) ≤ δ_ir then
              1 / cbpbLatMomSq4D a_oct (lgasTorusWavevec4D L_pad a_oct m)
            else 0) =
          ∑ m ∈ S_m, 1 / cbpbLatMomSq4D a_oct (lgasTorusWavevec4D L_pad a_oct m) := by
        rw [← Finset.sum_filter]
      rw [hsum_flt]
      have hterm_le : ∀ m ∈ S_m,
          1 / cbpbLatMomSq4D a_oct (lgasTorusWavevec4D L_pad a_oct m) ≤
            (Real.pi ^ 2 / (4 * h_p ^ 2)) * (1 / ∑ τ : Fin 4, (emb m τ : ℝ) ^ 2) := by
        intro m hm
        obtain ⟨hm_ne, _⟩ := (Finset.mem_filter.mp hm).2
        obtain ⟨hco, hsp⟩ := hcoerc_m m hm_ne
        have h1 := div_le_div_of_nonneg_left zero_le_one
          (mul_pos (div_pos (by norm_num) (sq_pos_of_pos Real.pi_pos))
            (mul_pos (sq_pos_of_pos hhp_pos) hsp)) hco
        have hrw : 1 / ((4 / Real.pi ^ 2) * (h_p ^ 2 * ∑ τ : Fin 4, (emb m τ : ℝ) ^ 2)) =
            (Real.pi ^ 2 / (4 * h_p ^ 2)) * (1 / ∑ τ : Fin 4, (emb m τ : ℝ) ^ 2) := by
          field_simp [Real.pi_pos.ne', hhp_pos.ne', hsp.ne']
        exact h1.trans_eq hrw
      have himg_sub : S_m.image emb ⊆ intCube4D N_ir \ {0} := by
        intro n hn
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
        obtain ⟨hm_ne, hm_le⟩ := (Finset.mem_filter.mp hm).2
        rw [Finset.mem_sdiff, Finset.mem_singleton]
        exact ⟨hmem_cube m hm_le, fun h0 ↦ hm_ne ((hemb_zero m).mp h0)⟩
      have hsum_img : (∑ m ∈ S_m, (1 / ∑ τ : Fin 4, (emb m τ : ℝ) ^ 2)) ≤
          40 * (N_ir : ℝ) * ((N_ir : ℝ) + 1) := by
        have hinj_on : Set.InjOn emb S_m := fun _ _ _ _ h ↦ hemb_inj h
        have himg_eq : (∑ n ∈ S_m.image emb, (1 / ∑ τ : Fin 4, (n τ : ℝ) ^ 2)) =
            ∑ m ∈ S_m, (1 / ∑ τ : Fin 4, (emb m τ : ℝ) ^ 2) :=
          Finset.sum_image hinj_on
        rw [← himg_eq]
        exact (Finset.sum_le_sum_of_subset_of_nonneg himg_sub
          (fun _ _ _ ↦ by positivity)).trans (intCube4D_inv_sq_sum_le N_ir)
      have hN_quad : (N_ir : ℝ) * ((N_ir : ℝ) + 1) * h_p ^ 2 ≤ (δ_ir + h_p) ^ 2 := by
        have hNh : (N_ir : ℝ) * h_p ≤ δ_ir := (le_div_iff₀ hhp_pos).mp hN_le
        have h1 : ((N_ir : ℝ) + 1) * h_p ≤ δ_ir + h_p := by linarith
        have h2 : (N_ir : ℝ) * h_p ≤ δ_ir + h_p := by linarith
        calc (N_ir : ℝ) * ((N_ir : ℝ) + 1) * h_p ^ 2
            = ((N_ir : ℝ) * h_p) * (((N_ir : ℝ) + 1) * h_p) := by ring
          _ ≤ (δ_ir + h_p) * (δ_ir + h_p) :=
              mul_le_mul h2 h1 (by positivity) (by positivity)
          _ = (δ_ir + h_p) ^ 2 := (sq _).symm
      have hpref_id : ((1 / ((L_pad : ℝ) * a_oct)) ^ 4) * (Real.pi ^ 2 / (4 * h_p ^ 2)) =
          h_p ^ 2 / (64 * Real.pi ^ 2) := by
        dsimp only [h_p]
        field_simp [hL_pos.ne', ha.ne', Real.pi_pos.ne']
        ring
      calc ((1 / ((L_pad : ℝ) * a_oct)) ^ 4) *
              ∑ m ∈ S_m, 1 / cbpbLatMomSq4D a_oct (lgasTorusWavevec4D L_pad a_oct m)
          ≤ ((1 / ((L_pad : ℝ) * a_oct)) ^ 4) *
              ((Real.pi ^ 2 / (4 * h_p ^ 2)) *
                ∑ m ∈ S_m, (1 / ∑ τ : Fin 4, (emb m τ : ℝ) ^ 2)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [Finset.mul_sum]
            exact Finset.sum_le_sum hterm_le
        _ ≤ ((1 / ((L_pad : ℝ) * a_oct)) ^ 4) *
              ((Real.pi ^ 2 / (4 * h_p ^ 2)) * (40 * (N_ir : ℝ) * ((N_ir : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hsum_img (by positivity)) (by positivity)
        _ = (40 / (64 * Real.pi ^ 2)) * ((N_ir : ℝ) * ((N_ir : ℝ) + 1) * h_p ^ 2) := by
            rw [← mul_assoc, hpref_id]; ring
        _ ≤ (40 / (64 * Real.pi ^ 2)) * (δ_ir + h_p) ^ 2 :=
            mul_le_mul_of_nonneg_left hN_quad (by positivity)
        _ = (5 / (4 * Real.pi ^ 2)) * ((1 / 2 : ℝ) * (δ_ir + h_p) ^ 2) := by ring
        _ ≤ (5 / (4 * Real.pi ^ 2)) * (δ_ir + h_p) ^ 2 :=
            mul_le_mul_of_nonneg_left
              (by nlinarith [sq_nonneg (δ_ir + h_p)]) (by positivity)
    · -- Curvature-mode IR-ball sum:
      let S_all := Finset.univ.filter fun m : Site4D (cube4 L_pad) ↦
        euclidNorm4 (lgasTorusWavevec4D L_pad a_oct m) ≤ δ_ir
      have hsum_flt :
          (∑ m : Site4D (cube4 L_pad),
            if euclidNorm4 (lgasTorusWavevec4D L_pad a_oct m) ≤ δ_ir then
              |Real.cos (∑ μ : Fin 4, lgasTorusWavevec4D L_pad a_oct m μ * z μ) *
                lgasLatCurvModeMat4D a_oct (lgasTorusWavevec4D L_pad a_oct m) a b|
            else 0) =
          ∑ m ∈ S_all,
            |Real.cos (∑ μ : Fin 4, lgasTorusWavevec4D L_pad a_oct m μ * z μ) *
              lgasLatCurvModeMat4D a_oct (lgasTorusWavevec4D L_pad a_oct m) a b| := by
        rw [← Finset.sum_filter]
      rw [hsum_flt]
      have hmode_le : ∀ m ∈ S_all,
          |Real.cos (∑ μ : Fin 4, lgasTorusWavevec4D L_pad a_oct m μ * z μ) *
              lgasLatCurvModeMat4D a_oct (lgasTorusWavevec4D L_pad a_oct m) a b| ≤
            Real.pi ^ 2 := by
        intro m _
        by_cases hm0 : m = 0
        · subst hm0
          have hw0 : lgasTorusWavevec4D L_pad a_oct 0 = 0 := by
            funext μ
            change h_p * (lgasBrillouinCoord L_pad (0 : ZMod L_pad) : ℝ) = 0
            rw [lgasBrillouinCoord_props.2.1, Int.cast_zero, mul_zero]
          rw [hw0]
          unfold lgasLatCurvModeMat4D cbpbLatMomSq4D lgasCurvSymDiffVec4D lgasCurvPlanePolAmp4D
          simp [sq_nonneg Real.pi]
        · obtain ⟨hco, hsp⟩ := hcoerc_m m hm0
          have hlat_pos : 0 < cbpbLatMomSq4D a_oct (lgasTorusWavevec4D L_pad a_oct m) :=
            lt_of_lt_of_le (mul_pos (div_pos (by norm_num) (sq_pos_of_pos Real.pi_pos))
              (mul_pos (sq_pos_of_pos hhp_pos) hsp)) hco
          rw [abs_mul]
          have hcos1 :
              |Real.cos (∑ μ : Fin 4, lgasTorusWavevec4D L_pad a_oct m μ * z μ)| ≤ 1 :=
            Real.abs_cos_le_one _
          set p_m := lgasTorusWavevec4D L_pad a_oct m
          have hp_eq : euclidNormSq4 p_m = h_p ^ 2 * ∑ τ : Fin 4, (emb m τ : ℝ) ^ 2 := by
            dsimp only [p_m]
            unfold euclidNormSq4 lgasTorusWavevec4D
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun τ _ ↦ by dsimp only [h_p, emb]; ring
          have hk_le : ∀ τ : Fin 4, |lgasCurvSymDiffVec4D a_oct p_m τ| ≤ euclidNorm4 p_m := by
            intro τ
            unfold lgasCurvSymDiffVec4D
            rw [abs_div, abs_of_pos ha, div_le_iff₀ ha]
            have hs : |Real.sin (a_oct * p_m τ)| ≤ |a_oct * p_m τ| := Real.abs_sin_le_abs
            rw [abs_mul, abs_of_pos ha] at hs
            have hc_le : |p_m τ| ≤ euclidNorm4 p_m := by
              unfold euclidNorm4
              rw [← Real.sqrt_sq_eq_abs]
              exact Real.sqrt_le_sqrt
                (Finset.single_le_sum (fun κ _ ↦ sq_nonneg _) (Finset.mem_univ τ))
            exact (hs.trans (mul_le_mul_of_nonneg_left hc_le ha.le)).trans_eq (mul_comm _ _)
          have hpol_le : ∀ (τ : Fin 4) (c : Fin 6),
              |lgasCurvPlanePolAmp4D (lgasCurvSymDiffVec4D a_oct p_m) τ c| ≤
                euclidNorm4 p_m := by
            intro τ c
            obtain ⟨he, hs1⟩ := lgasCurvPlanePolAmp4D_eq_sign
              (lgasCurvSymDiffVec4D a_oct p_m) τ c
            rw [he, abs_mul]
            calc |(lgasPolSignIdx τ c).1| *
                  |lgasCurvSymDiffVec4D a_oct p_m (lgasPolSignIdx τ c).2|
                ≤ 1 * euclidNorm4 p_m :=
                  mul_le_mul hs1 (hk_le _) (abs_nonneg _) zero_le_one
              _ = euclidNorm4 p_m := one_mul _
          have hmat_le : |lgasLatCurvModeMat4D a_oct p_m a b| ≤ Real.pi ^ 2 := by
            unfold lgasLatCurvModeMat4D
            rw [abs_div, abs_of_pos hlat_pos]
            have hnum : |∑ τ : Fin 4,
                  lgasCurvPlanePolAmp4D (lgasCurvSymDiffVec4D a_oct p_m) τ a *
                    lgasCurvPlanePolAmp4D (lgasCurvSymDiffVec4D a_oct p_m) τ b| ≤
                4 * euclidNormSq4 p_m := by
              have hsq_p : (euclidNorm4 p_m) ^ 2 = euclidNormSq4 p_m :=
                Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
              calc |∑ τ : Fin 4, _|
                  ≤ ∑ τ : Fin 4,
                      |lgasCurvPlanePolAmp4D (lgasCurvSymDiffVec4D a_oct p_m) τ a *
                        lgasCurvPlanePolAmp4D (lgasCurvSymDiffVec4D a_oct p_m) τ b| :=
                    Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ _τ : Fin 4, (euclidNorm4 p_m) ^ 2 := by
                    refine Finset.sum_le_sum fun τ _ ↦ ?_
                    rw [abs_mul, sq]
                    exact mul_le_mul (hpol_le τ a) (hpol_le τ b)
                      (abs_nonneg _) (Real.sqrt_nonneg _)
                _ = 4 * euclidNormSq4 p_m := by
                    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsq_p]
                    ring
            have hco' : (4 / Real.pi ^ 2) * euclidNormSq4 p_m ≤ cbpbLatMomSq4D a_oct p_m := by
              rwa [hp_eq]
            have hp2_pos : 0 < euclidNormSq4 p_m := by rw [hp_eq]; positivity
            calc |∑ τ : Fin 4, _| / cbpbLatMomSq4D a_oct p_m
                ≤ (4 * euclidNormSq4 p_m) / ((4 / Real.pi ^ 2) * euclidNormSq4 p_m) :=
                  div_le_div₀ (by positivity) hnum (by positivity) hco'
              _ = Real.pi ^ 2 := by
                  have hp_ne : euclidNormSq4 p_m ≠ 0 := by rw [hp_eq]; positivity
                  field_simp [hp_ne, Real.pi_pos.ne']
          calc |Real.cos _| * |lgasLatCurvModeMat4D a_oct p_m a b|
              ≤ 1 * Real.pi ^ 2 := mul_le_mul hcos1 hmat_le (abs_nonneg _) zero_le_one
            _ = Real.pi ^ 2 := one_mul _
      have hcard_all : (S_all.card : ℝ) ≤ (2 * (N_ir : ℝ) + 1) ^ 4 := by
        have himg : S_all.image emb ⊆ intCube4D N_ir := by
          intro n hn
          obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
          exact hmem_cube m (Finset.mem_filter.mp hm).2
        have hnat : S_all.card ≤ (2 * N_ir + 1) ^ 4 := by
          rw [← Finset.card_image_of_injOn (fun _ _ _ _ h ↦ hemb_inj h), ← card_intCube4D]
          exact Finset.card_le_card himg
        exact_mod_cast hnat
      have h4_pow : (2 * (N_ir : ℝ) + 1) ^ 4 * h_p ^ 4 ≤ (2 * δ_ir + h_p) ^ 4 := by
        have hNh : (N_ir : ℝ) * h_p ≤ δ_ir := (le_div_iff₀ hhp_pos).mp hN_le
        have h1 : (2 * (N_ir : ℝ) + 1) * h_p ≤ 2 * δ_ir + h_p := by linarith
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) h1 4
      have hpref4 : ((1 / ((L_pad : ℝ) * a_oct)) ^ 4) * Real.pi ^ 2 =
          h_p ^ 4 / (16 * Real.pi ^ 2) := by
        dsimp only [h_p]
        field_simp [hL_pos.ne', ha.ne', Real.pi_pos.ne']
        ring
      calc ((1 / ((L_pad : ℝ) * a_oct)) ^ 4) * ∑ m ∈ S_all, _
          ≤ ((1 / ((L_pad : ℝ) * a_oct)) ^ 4) * ((S_all.card : ℝ) * Real.pi ^ 2) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            calc (∑ m ∈ S_all, _)
                ≤ ∑ _m ∈ S_all, Real.pi ^ 2 := Finset.sum_le_sum hmode_le
              _ = (S_all.card : ℝ) * Real.pi ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((1 / ((L_pad : ℝ) * a_oct)) ^ 4) * ((2 * (N_ir : ℝ) + 1) ^ 4 * Real.pi ^ 2) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hcard_all (by positivity)) (by positivity)
        _ = (1 / (16 * Real.pi ^ 2)) * ((2 * (N_ir : ℝ) + 1) ^ 4 * h_p ^ 4) := by
            have hrw : ((1 / ((L_pad : ℝ) * a_oct)) ^ 4) *
                  ((2 * (N_ir : ℝ) + 1) ^ 4 * Real.pi ^ 2) =
                (((1 / ((L_pad : ℝ) * a_oct)) ^ 4) * Real.pi ^ 2) *
                  (2 * (N_ir : ℝ) + 1) ^ 4 := by ring
            rw [hrw, hpref4]; ring
        _ ≤ (1 / (4 * Real.pi ^ 2)) * (2 * δ_ir + h_p) ^ 4 := by
            have h16 : (1 / (16 * Real.pi ^ 2)) ≤ (1 / (4 * Real.pi ^ 2)) :=
              div_le_div_of_nonneg_left zero_le_one (by positivity)
                (by nlinarith [sq_pos_of_pos Real.pi_pos])
            exact (mul_le_mul_of_nonneg_left h4_pow (by positivity)).trans
              (mul_le_mul_of_nonneg_right h16 (by positivity))
  · -- Annulus Lipschitz bound:
    set cp := Real.cos (∑ μ : Fin 4, p μ * z μ)
    set cq := Real.cos (∑ μ : Fin 4, q μ * z μ)
    set Mp := lgasContCurvModeMat4D p a b
    set Mq := lgasContCurvModeMat4D q a b
    have hid : cp * Mp - cq * Mq = (cp - cq) * Mp + cq * (Mp - Mq) := by ring
    rw [hid]
    have hp_pos : 0 < euclidNorm4 p := lt_of_lt_of_le hδ hp
    have hp_sq : (euclidNorm4 p) ^ 2 = euclidNormSq4 p :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hp2_pos : 0 < euclidNormSq4 p := by rw [← hp_sq]; exact sq_pos_of_pos hp_pos
    have hMp_le : |Mp| ≤ 4 := by
      dsimp only [Mp, lgasContCurvModeMat4D]
      rw [abs_div, abs_of_pos hp2_pos, div_le_iff₀ hp2_pos]
      have hpol : ∀ (τ : Fin 4) (c : Fin 6),
          |lgasCurvPlanePolAmp4D p τ c| ≤ euclidNorm4 p := by
        intro τ c
        obtain ⟨he, hs1⟩ := lgasCurvPlanePolAmp4D_eq_sign p τ c
        rw [he, abs_mul]
        have hc_le : |p (lgasPolSignIdx τ c).2| ≤ euclidNorm4 p := by
          unfold euclidNorm4
          rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt
            (Finset.single_le_sum (fun κ _ ↦ sq_nonneg _) (Finset.mem_univ _))
        calc |(lgasPolSignIdx τ c).1| * |p (lgasPolSignIdx τ c).2|
            ≤ 1 * euclidNorm4 p := mul_le_mul hs1 hc_le (abs_nonneg _) zero_le_one
          _ = euclidNorm4 p := one_mul _
      calc |∑ τ : Fin 4, lgasCurvPlanePolAmp4D p τ a * lgasCurvPlanePolAmp4D p τ b|
          ≤ ∑ τ : Fin 4, |lgasCurvPlanePolAmp4D p τ a * lgasCurvPlanePolAmp4D p τ b| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _τ : Fin 4, (euclidNorm4 p) ^ 2 := by
            refine Finset.sum_le_sum fun τ _ ↦ ?_
            rw [abs_mul, sq]
            exact mul_le_mul (hpol τ a) (hpol τ b) (abs_nonneg _) hp_pos.le
        _ = 4 * euclidNormSq4 p := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hp_sq]
            ring
    have hcos_lip : |cp - cq| ≤ euclidNorm4 z * euclidNorm4 (p - q) := by
      -- |cos θ₁ - cos θ₂| ≤ |θ₁ - θ₂| ≤ |p - q| * |z|
      set θ₁ := ∑ μ : Fin 4, p μ * z μ
      set θ₂ := ∑ μ : Fin 4, q μ * z μ
      have hcs : |Real.cos θ₁ - Real.cos θ₂| ≤ |θ₁ - θ₂| := by
        rw [Real.cos_sub_cos, abs_mul, abs_mul, abs_neg,
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hs1 : |Real.sin ((θ₁ + θ₂) / 2)| ≤ 1 := Real.abs_sin_le_one _
        have hs2 : |Real.sin ((θ₁ - θ₂) / 2)| ≤ |(θ₁ - θ₂) / 2| := Real.abs_sin_le_abs
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hs2
        calc 2 * |Real.sin ((θ₁ + θ₂) / 2)| * |Real.sin ((θ₁ - θ₂) / 2)|
            ≤ 2 * 1 * (|θ₁ - θ₂| / 2) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hs1 zero_le_two) hs2
                (abs_nonneg _) (by norm_num)
          _ = |θ₁ - θ₂| := by ring
      have hdot : |θ₁ - θ₂| ≤ euclidNorm4 (p - q) * euclidNorm4 z := by
        have hsub : θ₁ - θ₂ = ∑ μ : Fin 4, (p - q) μ * z μ := by
          dsimp only [θ₁, θ₂]
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun μ _ ↦ by simp only [Pi.sub_apply]; ring
        rw [hsub]
        have h1 : |∑ μ : Fin 4, (p - q) μ * z μ| ≤ ∑ μ : Fin 4, |(p - q) μ| * |z μ| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun μ _ ↦ (abs_mul _ _).le)
        have hsq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun μ : Fin 4 ↦ |(p - q) μ|) (fun μ : Fin 4 ↦ |z μ|)
        simp_rw [sq_abs] at hsq
        have hrt := Real.sqrt_le_sqrt hsq
        rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)),
          Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hrt
        exact h1.trans hrt
      exact hcs.trans (hdot.trans_eq (mul_comm _ _))
    have hM_lip : |Mp - Mq| ≤ (16 / δ_ir) * euclidNorm4 (p - q) := by
      dsimp only [Mp, Mq, lgasContCurvModeMat4D]
      rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
      calc |∑ τ : Fin 4,
              (lgasCurvPlanePolAmp4D p τ a * lgasCurvPlanePolAmp4D p τ b / euclidNormSq4 p -
                lgasCurvPlanePolAmp4D q τ a * lgasCurvPlanePolAmp4D q τ b / euclidNormSq4 q)|
          ≤ ∑ τ : Fin 4,
              |lgasCurvPlanePolAmp4D p τ a * lgasCurvPlanePolAmp4D p τ b / euclidNormSq4 p -
                lgasCurvPlanePolAmp4D q τ a * lgasCurvPlanePolAmp4D q τ b / euclidNormSq4 q| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _τ : Fin 4, (4 / δ_ir) * euclidNorm4 (p - q) := by
            refine Finset.sum_le_sum fun τ _ ↦ ?_
            obtain ⟨hp_a, hs_a⟩ := lgasCurvPlanePolAmp4D_eq_sign p τ a
            obtain ⟨hp_b, hs_b⟩ := lgasCurvPlanePolAmp4D_eq_sign p τ b
            obtain ⟨hq_a, _⟩ := lgasCurvPlanePolAmp4D_eq_sign q τ a
            obtain ⟨hq_b, _⟩ := lgasCurvPlanePolAmp4D_eq_sign q τ b
            rw [hp_a, hp_b, hq_a, hq_b]
            set s_ab := (lgasPolSignIdx τ a).1 * (lgasPolSignIdx τ b).1
            set μ := (lgasPolSignIdx τ a).2
            set ρ := (lgasPolSignIdx τ b).2
            have hrw : (lgasPolSignIdx τ a).1 * p μ * ((lgasPolSignIdx τ b).1 * p ρ) /
                  euclidNormSq4 p -
                (lgasPolSignIdx τ a).1 * q μ * ((lgasPolSignIdx τ b).1 * q ρ) /
                  euclidNormSq4 q =
                s_ab * ((p μ * p ρ) / euclidNormSq4 p - (q μ * q ρ) / euclidNormSq4 q) := by
              dsimp only [s_ab]; ring
            rw [hrw, abs_mul]
            have hs_le1 : |s_ab| ≤ 1 := by
              dsimp only [s_ab]
              rw [abs_mul]
              calc |(lgasPolSignIdx τ a).1| * |(lgasPolSignIdx τ b).1|
                  ≤ 1 * 1 := mul_le_mul hs_a hs_b (abs_nonneg _) zero_le_one
                _ = 1 := one_mul 1
            calc |s_ab| * |(p μ * p ρ) / euclidNormSq4 p - (q μ * q ρ) / euclidNormSq4 q|
                ≤ 1 * ((4 / δ_ir) * euclidNorm4 (p - q)) :=
                  mul_le_mul hs_le1 (contCurv_pair_lipschitz_on_annulus hδ μ ρ hp hq)
                    (abs_nonneg _) zero_le_one
              _ = (4 / δ_ir) * euclidNorm4 (p - q) := one_mul _
        _ = (16 / δ_ir) * euclidNorm4 (p - q) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    have hc_le1 : |cq| ≤ 1 := Real.abs_cos_le_one _
    have ht1 : |(cp - cq) * Mp| ≤ 4 * euclidNorm4 z * euclidNorm4 (p - q) := by
      have hznn : 0 ≤ euclidNorm4 z * euclidNorm4 (p - q) :=
        mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      rw [abs_mul]
      calc |cp - cq| * |Mp|
          ≤ (euclidNorm4 z * euclidNorm4 (p - q)) * 4 :=
            mul_le_mul hcos_lip hMp_le (abs_nonneg _) hznn
        _ = 4 * euclidNorm4 z * euclidNorm4 (p - q) := by ring
    have ht2 : |cq * (Mp - Mq)| ≤ (16 / δ_ir) * euclidNorm4 (p - q) := by
      rw [abs_mul]
      calc |cq| * |Mp - Mq|
          ≤ 1 * ((16 / δ_ir) * euclidNorm4 (p - q)) :=
            mul_le_mul hc_le1 hM_lip (abs_nonneg _) zero_le_one
        _ = (16 / δ_ir) * euclidNorm4 (p - q) := one_mul _
    have ha_tot := abs_add_le ((cp - cq) * Mp) (cq * (Mp - Mq))
    linarith [show 4 * euclidNorm4 z * euclidNorm4 (p - q) +
        (16 / δ_ir) * euclidNorm4 (p - q) =
      (4 * euclidNorm4 z + 16 / δ_ir) * euclidNorm4 (p - q) by ring]

private lemma tendsto_poly_div_geom_atTop
    {γ : ℝ} (hγ : 1 < γ) (k : ℕ) :
    Tendsto (fun q : ℕ ↦ ((q : ℝ) + 1) ^ k / γ ^ q) atTop (𝓝 0) := by
  have hγ_pos : 0 < γ := lt_trans zero_lt_one hγ
  have hlog_pos : 0 < Real.log γ := Real.log_pos hγ
  set C_k : ℝ := (2 : ℝ) ^ (k + 1) * (((k + 1).factorial : ℝ) / (Real.log γ) ^ (k + 1))
  have h0 : Tendsto (fun q : ℕ ↦ C_k / ((q : ℝ) + 1)) atTop (𝓝 0) := by
    have ht : Tendsto (fun q : ℕ ↦ (q : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hinv := tendsto_inv_atTop_zero.comp ht
    have hm := hinv.const_mul C_k
    rw [mul_zero] at hm
    exact hm.congr fun q ↦ (div_eq_mul_inv C_k ((q : ℝ) + 1)).symm
  refine squeeze_zero_norm' ?_ h0
  filter_upwards [Filter.eventually_ge_atTop 1] with q hq1
  rw [Real.norm_of_nonneg (by positivity)]
  have hq_r1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hq_add : (q : ℝ) + 1 ≤ 2 * (q : ℝ) := by linarith
  have hnum_le : ((q : ℝ) + 1) ^ (k + 1) ≤ (2 : ℝ) ^ (k + 1) * (q : ℝ) ^ (k + 1) := by
    calc ((q : ℝ) + 1) ^ (k + 1) ≤ (2 * (q : ℝ)) ^ (k + 1) :=
          pow_le_pow_left₀ (by positivity) hq_add (k + 1)
      _ = (2 : ℝ) ^ (k + 1) * (q : ℝ) ^ (k + 1) := mul_pow _ _ _
  have hexp_eq : Real.exp ((q : ℝ) * Real.log γ) = γ ^ q := by
    rw [mul_comm, Real.exp_mul, Real.exp_log hγ_pos, Real.rpow_natCast]
  have hpow_fac := Real.pow_div_factorial_le_exp
    ((q : ℝ) * Real.log γ) (by positivity) (k + 1)
  rw [hexp_eq, mul_pow] at hpow_fac
  have hfac_pos : (0 : ℝ) < ((k + 1).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos (k + 1))
  rw [div_le_div_iff₀ (pow_pos hγ_pos q) (by positivity)]
  calc ((q : ℝ) + 1) ^ k * ((q : ℝ) + 1)
      = ((q : ℝ) + 1) ^ (k + 1) := (pow_succ _ _).symm
    _ ≤ (2 : ℝ) ^ (k + 1) * (q : ℝ) ^ (k + 1) := hnum_le
    _ = C_k * ((q : ℝ) ^ (k + 1) * (Real.log γ) ^ (k + 1) /
          ((k + 1).factorial : ℝ)) := by
        dsimp only [C_k]
        field_simp [hlog_pos.ne', hfac_pos.ne']
    _ ≤ C_k * γ ^ q :=
        mul_le_mul_of_nonneg_left hpow_fac (by dsimp only [C_k]; positivity)

private lemma lgas_euclidNorm4_triangle (u v : Spacetime4) :
    euclidNorm4 (u + v) ≤ euclidNorm4 u + euclidNorm4 v ∧
    |euclidNorm4 u - euclidNorm4 v| ≤ euclidNorm4 (u - v) := by
  have htri : ∀ a b : Spacetime4, euclidNorm4 (a + b) ≤ euclidNorm4 a + euclidNorm4 b := by
    intro a b
    have hdot : ∑ μ : Fin 4, a μ * b μ ≤ euclidNorm4 a * euclidNorm4 b := by
      have h1 : ∑ μ : Fin 4, a μ * b μ ≤ ∑ μ : Fin 4, |a μ| * |b μ| :=
        Finset.sum_le_sum fun μ _ ↦ by
          rw [← abs_mul]; exact le_abs_self (a μ * b μ)
      have hsq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun μ : Fin 4 ↦ |a μ|) (fun μ : Fin 4 ↦ |b μ|)
      simp_rw [sq_abs] at hsq
      have hrt := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)),
        Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hrt
      exact h1.trans hrt
    have hexp : euclidNormSq4 (a + b) =
        euclidNormSq4 a + 2 * (∑ μ : Fin 4, a μ * b μ) + euclidNormSq4 b := by
      unfold euclidNormSq4
      simp only [Pi.add_apply]
      have hlin : (∑ μ : Fin 4, (a μ + b μ) ^ 2) =
          ∑ μ : Fin 4, ((a μ) ^ 2 + 2 * (a μ * b μ) + (b μ) ^ 2) :=
        Finset.sum_congr rfl fun μ _ ↦ by ring
      rw [hlin, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have ha2 : (euclidNorm4 a) ^ 2 = euclidNormSq4 a :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hb2 : (euclidNorm4 b) ^ 2 = euclidNormSq4 b :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hsum_nn : 0 ≤ euclidNorm4 a + euclidNorm4 b :=
      add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hsq_le : euclidNormSq4 (a + b) ≤ (euclidNorm4 a + euclidNorm4 b) ^ 2 := by
      nlinarith [hexp, hdot, ha2, hb2]
    unfold euclidNorm4
    exact (Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq hsum_nn)
  refine ⟨htri u v, abs_le.mpr ⟨?_, ?_⟩⟩
  · have h := htri v (u - v)
    have hveq : v + (u - v) = u := funext fun μ ↦ by simp
    have hneg : euclidNorm4 (v - u) = euclidNorm4 (u - v) := by
      unfold euclidNorm4 euclidNormSq4
      congr 1
      exact Finset.sum_congr rfl fun μ _ ↦ by simp only [Pi.sub_apply]; ring
    rw [hveq] at h
    have h2 := htri u (v - u)
    have hueq : u + (v - u) = v := funext fun μ ↦ by simp
    rw [hueq, hneg] at h2
    linarith
  · have h := htri v (u - v)
    have hveq : v + (u - v) = u := funext fun μ ↦ by simp
    rw [hveq] at h
    linarith

/-- **`LGAS1b-0` (`lgasCellDisp4D_lattice_halfPeriod_and_invEighth_diff`):**
    Exact cell-displacement discretization properties (`§9CJ.1–4`, `0` open hypotheses):
    1. `lgasCellDisp4D a_oct x` lies in `a_oct · ℤ^4`, with coordinate error `≤ a_oct` and
       Euclidean error `≤ 2 * a_oct` from `x 0 - x 1`.
    2. Along `s₁ = movingOctaveSel ℓ_conf M₁ q_uv r` for `3 ≤ q_uv` and `4 * δ ≤ r` on
       `L_pad = fixedOctaveSide M₁ (2 * q_uv)`, `z_lat := lgasCellDisp4D a₁ x` satisfies
       `0 < euclidNormSq4 z_lat`, `r / 4 ≤ |z_lat| ≤ 2 * r`, fundamental half-period enclosure
       `2 * euclidNorm4 z_lat ≤ L_pad * a₁` (`∀ μ, |z_lat μ| ≤ L_pad * a₁ / 2`), and
       `r ^ 8 * |1 / |z_lat| ^ 8 - 1 / |x 0 - x 1| ^ 8| ≤ (2 ^ 35 : ℝ) / (2 : ℝ) ^ q_uv`. -/
theorem lgasCellDisp4D_lattice_halfPeriod_and_invEighth_diff :
    (∀ (a_oct : ℝ) (x : SpacetimeN 2),
      ∃ n : Fin 4 → ℤ, lgasCellDisp4D a_oct x = fun μ ↦ a_oct * (n μ : ℝ)) ∧
    (∀ {a_oct : ℝ}, 0 < a_oct → ∀ x : SpacetimeN 2,
      (∀ μ : Fin 4, |lgasCellDisp4D a_oct x μ - (x 0 - x 1) μ| ≤ a_oct) ∧
      euclidNorm4 (lgasCellDisp4D a_oct x - (x 0 - x 1)) ≤ 2 * a_oct) ∧
    (∀ {ℓ_conf : ℝ}, 0 < ℓ_conf →
      ∀ {M₁ : ℕ} [NeZero M₁] {q_uv : ℕ}, 3 ≤ q_uv →
      ∀ {r : ℝ}, 0 < r → r ≤ movingOctaveRadiusCap ℓ_conf M₁ →
      ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r → ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        0 < euclidNormSq4
            (lgasCellDisp4D
              (twoLoopSpacing ℓ_conf M₁ (movingOctaveSel ℓ_conf M₁ q_uv r)) x) ∧
          r / 4 ≤ euclidNorm4
            (lgasCellDisp4D
              (twoLoopSpacing ℓ_conf M₁ (movingOctaveSel ℓ_conf M₁ q_uv r)) x) ∧
          euclidNorm4
            (lgasCellDisp4D
              (twoLoopSpacing ℓ_conf M₁ (movingOctaveSel ℓ_conf M₁ q_uv r)) x) ≤
              2 * r ∧
          2 * euclidNorm4
              (lgasCellDisp4D
                (twoLoopSpacing ℓ_conf M₁ (movingOctaveSel ℓ_conf M₁ q_uv r)) x) ≤
            (fixedOctaveSide M₁ (2 * q_uv) : ℝ) *
              twoLoopSpacing ℓ_conf M₁ (movingOctaveSel ℓ_conf M₁ q_uv r) ∧
          (∀ μ : Fin 4,
            |lgasCellDisp4D
                (twoLoopSpacing ℓ_conf M₁ (movingOctaveSel ℓ_conf M₁ q_uv r)) x μ| ≤
              (fixedOctaveSide M₁ (2 * q_uv) : ℝ) *
                twoLoopSpacing ℓ_conf M₁ (movingOctaveSel ℓ_conf M₁ q_uv r) / 2) ∧
          r ^ 8 *
              |1 / (euclidNorm4
                  (lgasCellDisp4D
                    (twoLoopSpacing ℓ_conf M₁ (movingOctaveSel ℓ_conf M₁ q_uv r)) x)) ^ 8 -
                1 / (euclidNorm4 (x 0 - x 1)) ^ 8| ≤
            (2 ^ 35 : ℝ) / (2 : ℝ) ^ q_uv) := by
  have hcell_err : ∀ {a_oct : ℝ}, 0 < a_oct → ∀ x : SpacetimeN 2,
      (∀ μ : Fin 4, |lgasCellDisp4D a_oct x μ - (x 0 - x 1) μ| ≤ a_oct) ∧
      euclidNorm4 (lgasCellDisp4D a_oct x - (x 0 - x 1)) ≤ 2 * a_oct := by
    intro a_oct ha x
    have hcoord : ∀ μ : Fin 4, |lgasCellDisp4D a_oct x μ - (x 0 - x 1) μ| ≤ a_oct := by
      intro μ
      set u₀ := x 0 μ / a_oct
      set u₁ := x 1 μ / a_oct
      have h0_le : (⌊u₀⌋ : ℝ) ≤ u₀ := Int.floor_le u₀
      have h0_gt : u₀ - 1 < (⌊u₀⌋ : ℝ) := Int.sub_one_lt_floor u₀
      have h1_le : (⌊u₁⌋ : ℝ) ≤ u₁ := Int.floor_le u₁
      have h1_gt : u₁ - 1 < (⌊u₁⌋ : ℝ) := Int.sub_one_lt_floor u₁
      set q := ((⌊u₀⌋ : ℝ) - (⌊u₁⌋ : ℝ)) - (u₀ - u₁)
      have hq_abs : |q| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      have heq : lgasCellDisp4D a_oct x μ - (x 0 - x 1) μ = a_oct * q := by
        unfold lgasCellDisp4D cellIdx
        dsimp only [q, u₀, u₁, Pi.sub_apply]
        push_cast
        field_simp [ha.ne']
      rw [heq, abs_mul, abs_of_pos ha]
      calc a_oct * |q| ≤ a_oct * 1 := mul_le_mul_of_nonneg_left hq_abs ha.le
        _ = a_oct := mul_one a_oct
    refine ⟨hcoord, ?_⟩
    have hsq_le : euclidNormSq4 (lgasCellDisp4D a_oct x - (x 0 - x 1)) ≤ (2 * a_oct) ^ 2 := by
      unfold euclidNormSq4
      calc (∑ μ : Fin 4, (lgasCellDisp4D a_oct x - (x 0 - x 1)) μ ^ 2)
          ≤ ∑ _μ : Fin 4, a_oct ^ 2 := by
            refine Finset.sum_le_sum fun μ _ ↦ ?_
            simp only [Pi.sub_apply]
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hcoord μ) 2
        _ = (2 * a_oct) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    unfold euclidNorm4
    exact (Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq (by positivity))
  refine ⟨fun a_oct x ↦ ⟨fun μ ↦ cellIdx a_oct 2 x 0 μ - cellIdx a_oct 2 x 1 μ, rfl⟩,
    hcell_err,
    fun {ℓ_conf} hℓ {M₁} _ {q_uv} hq3 {r} hr_pos hr_cap {δ} hδ h4δ x hx0 hx1 ↦ ?_⟩
  have hM₁_pos : 0 < M₁ := Nat.pos_of_ne_zero (NeZero.ne M₁)
  set s₁ := movingOctaveSel ℓ_conf M₁ q_uv r
  set a₁ := twoLoopSpacing ℓ_conf M₁ s₁
  set L_pad := fixedOctaveSide M₁ (2 * q_uv)
  set z_lat := lgasCellDisp4D a₁ x
  set z_real := x 0 - x 1
  have ha₁_pos : 0 < a₁ := by unfold a₁ twoLoopSpacing dyadicConfBase; positivity
  have hwin := movingOctaveSel_spacing_and_log_window hℓ hM₁_pos q_uv hr_pos hr_cap
  have ha₁_hi : a₁ ≤ r / (2 : ℝ) ^ q_uv := hwin.2.2.1
  have hpow8 : (8 : ℝ) ≤ (2 : ℝ) ^ q_uv := by
    have hnat : 2 ^ 3 ≤ 2 ^ q_uv := Nat.pow_le_pow_right zero_lt_two hq3
    have hcast : ((2 ^ 3 : ℕ) : ℝ) ≤ ((2 ^ q_uv : ℕ) : ℝ) := by exact_mod_cast hnat
    norm_num at hcast
    exact hcast
  have h2a₁_le : 2 * a₁ ≤ r / 4 := by
    have h1 : a₁ ≤ r / 8 :=
      ha₁_hi.trans (div_le_div_of_nonneg_left hr_pos.le (by norm_num) hpow8)
    linarith
  have herr := (hcell_err ha₁_pos x).2
  have hrev := (lgas_euclidNorm4_triangle z_lat z_real).2
  have hdiff_norm : |euclidNorm4 z_lat - euclidNorm4 z_real| ≤ 2 * a₁ := hrev.trans herr
  have hbox := fixedOctave_physicalBox_and_torusImage_bounds
    (M₁ := M₁) hℓ q_uv q_uv hr_pos hr_cap
  have h2q : fixedOctaveSide M₁ (q_uv + q_uv) = L_pad := by dsimp only [L_pad]; rw [two_mul]
  have hL_lo : 4 * (2 : ℝ) ^ q_uv * (M₁ : ℝ) * r < (L_pad : ℝ) * a₁ := by
    have h := hbox.2.1; rwa [h2q] at h
  obtain ⟨hzr_lo, hzr_hi⟩ := (hbox.2.2.2 hδ h4δ x hx0 hx1).1
  have hzl_lo : r / 4 ≤ euclidNorm4 z_lat := by
    linarith [(abs_le.mp hdiff_norm).1, h2a₁_le, hzr_lo]
  have hzl_hi : euclidNorm4 z_lat ≤ 2 * r := by
    linarith [(abs_le.mp hdiff_norm).2, h2a₁_le, hzr_hi]
  have hzl_pos : 0 < euclidNorm4 z_lat := lt_of_lt_of_le (by positivity) hzl_lo
  have hzl_sq_pos : 0 < euclidNormSq4 z_lat := by
    by_contra hnot
    have h0 : euclidNormSq4 z_lat = 0 :=
      le_antisymm (le_of_not_gt hnot) (Finset.sum_nonneg fun μ _ ↦ sq_nonneg _)
    unfold euclidNorm4 at hzl_pos
    rw [h0, Real.sqrt_zero] at hzl_pos
    exact lt_irrefl 0 hzl_pos
  have hhalf_per : 2 * euclidNorm4 z_lat ≤ (L_pad : ℝ) * a₁ := by
    have hM₁_r : (1 : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast hM₁_pos
    have hm1 : 4 * 8 * 1 * r ≤ 4 * (2 : ℝ) ^ q_uv * (M₁ : ℝ) * r :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left hpow8 (by norm_num)) hM₁_r
          zero_le_one (by positivity)) hr_pos.le
    linarith
  have hcoord_half : ∀ μ : Fin 4, |z_lat μ| ≤ (L_pad : ℝ) * a₁ / 2 := by
    intro μ
    have hc : |z_lat μ| ≤ euclidNorm4 z_lat := by
      unfold euclidNorm4
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt
        (Finset.single_le_sum (fun κ _ ↦ sq_nonneg _) (Finset.mem_univ μ))
    linarith
  refine ⟨hzl_sq_pos, hzl_lo, hzl_hi, hhalf_per, hcoord_half, ?_⟩
  set u := euclidNorm4 z_lat
  set v := euclidNorm4 z_real
  have hv_lo : r / 2 ≤ v := by linarith [hzr_lo]
  have hv_hi : v ≤ 2 * r := by linarith [hzr_hi]
  have hv_pos : 0 < v := lt_of_lt_of_le (by positivity) hv_lo
  have hpow8_diff : |v ^ 8 - u ^ 8| ≤ 2048 * a₁ * r ^ 7 := by
    have hfac : v ^ 8 - u ^ 8 = (v - u) * ((v + u) * (v ^ 2 + u ^ 2) * (v ^ 4 + u ^ 4)) := by
      ring
    rw [hfac, abs_mul]
    have hvu_abs : |v - u| ≤ 2 * a₁ := by rw [abs_sub_comm]; exact hdiff_norm
    have hf1 : v + u ≤ 4 * r := by linarith
    have hu2 : u ^ 2 ≤ 4 * r ^ 2 := by
      calc u ^ 2 ≤ (2 * r) ^ 2 := pow_le_pow_left₀ hzl_pos.le hzl_hi 2
        _ = 4 * r ^ 2 := by ring
    have hv2 : v ^ 2 ≤ 4 * r ^ 2 := by
      calc v ^ 2 ≤ (2 * r) ^ 2 := pow_le_pow_left₀ hv_pos.le hv_hi 2
        _ = 4 * r ^ 2 := by ring
    have hf2 : v ^ 2 + u ^ 2 ≤ 8 * r ^ 2 := by linarith
    have hu4 : u ^ 4 ≤ 16 * r ^ 4 := by
      calc u ^ 4 = (u ^ 2) ^ 2 := by ring
        _ ≤ (4 * r ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg u) hu2 2
        _ = 16 * r ^ 4 := by ring
    have hv4 : v ^ 4 ≤ 16 * r ^ 4 := by
      calc v ^ 4 = (v ^ 2) ^ 2 := by ring
        _ ≤ (4 * r ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg v) hv2 2
        _ = 16 * r ^ 4 := by ring
    have hf3 : v ^ 4 + u ^ 4 ≤ 32 * r ^ 4 := by linarith
    have hprod_nn : 0 ≤ (v + u) * (v ^ 2 + u ^ 2) * (v ^ 4 + u ^ 4) := by positivity
    rw [abs_of_nonneg hprod_nn]
    have hprod_hi : (v + u) * (v ^ 2 + u ^ 2) * (v ^ 4 + u ^ 4) ≤ 1024 * r ^ 7 := by
      have hm12 : (v + u) * (v ^ 2 + u ^ 2) ≤ (4 * r) * (8 * r ^ 2) :=
        mul_le_mul hf1 hf2 (by positivity) (by positivity)
      have hm123 : (v + u) * (v ^ 2 + u ^ 2) * (v ^ 4 + u ^ 4) ≤
          ((4 * r) * (8 * r ^ 2)) * (32 * r ^ 4) :=
        mul_le_mul hm12 hf3 (by positivity) (by positivity)
      exact hm123.trans_eq (by ring)
    calc |v - u| * ((v + u) * (v ^ 2 + u ^ 2) * (v ^ 4 + u ^ 4))
        ≤ (2 * a₁) * (1024 * r ^ 7) :=
          mul_le_mul hvu_abs hprod_hi hprod_nn (by positivity)
      _ = 2048 * a₁ * r ^ 7 := by ring
  have hden_lo : r ^ 16 / (2 ^ 24 : ℝ) ≤ u ^ 8 * v ^ 8 := by
    have hu8 : (r / 4) ^ 8 ≤ u ^ 8 := pow_le_pow_left₀ (by positivity) hzl_lo 8
    have hv8 : (r / 2) ^ 8 ≤ v ^ 8 := pow_le_pow_left₀ (by positivity) hv_lo 8
    calc r ^ 16 / (2 ^ 24 : ℝ)
        = (r / 4) ^ 8 * (r / 2) ^ 8 := by ring
      _ ≤ u ^ 8 * v ^ 8 := mul_le_mul hu8 hv8 (by positivity) (by positivity)
  have hsub_inv : 1 / u ^ 8 - 1 / v ^ 8 = (v ^ 8 - u ^ 8) / (u ^ 8 * v ^ 8) := by
    field_simp [hzl_pos.ne', hv_pos.ne']
  rw [hsub_inv, abs_div, abs_of_pos (mul_pos (pow_pos hzl_pos 8) (pow_pos hv_pos 8))]
  calc r ^ 8 * (|v ^ 8 - u ^ 8| / (u ^ 8 * v ^ 8))
      = (r ^ 8 * |v ^ 8 - u ^ 8|) / (u ^ 8 * v ^ 8) := (mul_div_assoc _ _ _).symm
    _ ≤ (r ^ 8 * (2048 * a₁ * r ^ 7)) / (r ^ 16 / (2 ^ 24 : ℝ)) :=
        div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left hpow8_diff (by positivity))
          (by positivity) hden_lo
    _ = (2 ^ 35 : ℝ) * (a₁ / r) := by field_simp [hr_pos.ne']; ring
    _ ≤ (2 ^ 35 : ℝ) * (1 / (2 : ℝ) ^ q_uv) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        rw [div_le_iff₀ hr_pos]
        calc a₁ ≤ r / (2 : ℝ) ^ q_uv := ha₁_hi
          _ = 1 / (2 : ℝ) ^ q_uv * r := by ring
    _ = (2 ^ 35 : ℝ) / (2 : ℝ) ^ q_uv := by ring

/-- **`LGAS1b` (`riemann_ir_annulus_oscillatory_cutoff_to_hprop_uv`):**
    Restricts `hosc_cutoff` strictly to lattice points `n : Fin 4 → ℤ` inside the fundamental
    half-period ball `2 * euclidNorm4 (a_oct · n) ≤ L_pad * a_oct` (`§9CJ.1–4`) along
    `fixedOctaveSide M₁ (2 * q_uv)`:
    1. Constructs explicit `η_disc(q_uv) → 0` bounding `lgasTransverseCurvCovMat4D` minus
       `cbpbContCurvCovMat` at `lgasCellDisp4D a₁ x` for all `3 ≤ q_uv`.
    2. Establishes joint `∀ ε > 0, ∃ q₀ : ℕ, ∀ {q_uv}, q₀ ≤ q_uv` (`§9CJ.5`)
       Gaussian Wick Coulomb convergence at `lgasCellDisp4D a₁ x`. -/
theorem riemann_ir_annulus_oscillatory_cutoff_to_hprop_uv
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    {C_ir C_sym C_cell C_osc : ℝ}
    (hCir : 0 ≤ C_ir) (hCsym : 0 ≤ C_sym) (hCcell : 0 ≤ C_cell) (hCosc : 0 ≤ C_osc)
    (hosc_cutoff : ∀ (L_pad : ℕ) [NeZero L_pad] {a_oct : ℝ}, 0 < a_oct →
      ∀ (n : Fin 4 → ℤ),
        0 < euclidNormSq4 (fun μ ↦ a_oct * (n μ : ℝ)) →
        2 * euclidNorm4 (fun μ ↦ a_oct * (n μ : ℝ)) ≤ (L_pad : ℝ) * a_oct →
        ∀ (K_uv : ℝ), 1 ≤ K_uv → ∀ α γ : Fin 6,
          |(lgasTransverseCurvCovMat4D L_pad a_oct (fun μ ↦ a_oct * (n μ : ℝ)) -
              cbpbContCurvCovMat (fun μ ↦ a_oct * (n μ : ℝ))) α γ| ≤
            (C_ir / K_uv ^ 4 +
              C_sym * K_uv ^ 6 * (a_oct / euclidNorm4 (fun μ ↦ a_oct * (n μ : ℝ))) ^ 2 +
              C_cell * K_uv ^ 5 *
                (euclidNorm4 (fun μ ↦ a_oct * (n μ : ℝ)) / ((L_pad : ℝ) * a_oct)) +
              C_osc / K_uv ^ 2) /
              (euclidNorm4 (fun μ ↦ a_oct * (n μ : ℝ))) ^ 4) :
    (∀ q_uv : ℕ,
      0 ≤ 256 *
        (C_ir / ((q_uv : ℝ) + 1) ^ 4 +
          16 * C_sym * ((q_uv : ℝ) + 1) ^ 6 / (4 : ℝ) ^ q_uv +
          C_cell * ((q_uv : ℝ) + 1) ^ 5 / (2 : ℝ) ^ q_uv +
          C_osc / ((q_uv : ℝ) + 1) ^ 2)) ∧
    Tendsto
      (fun q_uv : ℕ ↦
        256 *
          (C_ir / ((q_uv : ℝ) + 1) ^ 4 +
            16 * C_sym * ((q_uv : ℝ) + 1) ^ 6 / (4 : ℝ) ^ q_uv +
            C_cell * ((q_uv : ℝ) + 1) ^ 5 / (2 : ℝ) ^ q_uv +
            C_osc / ((q_uv : ℝ) + 1) ^ 2))
      atTop (𝓝 0) ∧
    (∀ {q_uv : ℕ}, 3 ≤ q_uv →
      ∀ {r : ℝ}, 0 < r → r ≤ movingOctaveRadiusCap ℓ_conf M₁ →
      ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r → ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        ∀ α γ : Fin 6,
          |(lgasTransverseCurvCovMat4D
                (fixedOctaveSide M₁ (2 * q_uv))
                (twoLoopSpacing ℓ_conf M₁ (movingOctaveSel ℓ_conf M₁ q_uv r))
                (lgasCellDisp4D
                  (twoLoopSpacing ℓ_conf M₁ (movingOctaveSel ℓ_conf M₁ q_uv r)) x) -
              cbpbContCurvCovMat
                (lgasCellDisp4D
                  (twoLoopSpacing ℓ_conf M₁
                    (movingOctaveSel ℓ_conf M₁ q_uv r)) x)) α γ| ≤
            (256 *
              (C_ir / ((q_uv : ℝ) + 1) ^ 4 +
                16 * C_sym * ((q_uv : ℝ) + 1) ^ 6 / (4 : ℝ) ^ q_uv +
                C_cell * ((q_uv : ℝ) + 1) ^ 5 / (2 : ℝ) ^ q_uv +
                C_osc / ((q_uv : ℝ) + 1) ^ 2)) / r ^ 4) ∧
    (∀ {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
      [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
      [MeasurableSpace G_sc] [BorelSpace G_sc]
      {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc) (N_g : ℕ)
      {β_cross : ℝ}, 2 * faithfulOneLoopSlope F_sc ≤ β_cross →
      ∀ {δβ : ℕ → ℝ} {B_δ : ℝ}, 0 ≤ B_δ →
      (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ m) →
      (∀ m : ℕ, |δβ m| ≤ B_δ) →
      ∀ (ε : ℝ), 0 < ε → ∃ q₀ : ℕ, ∀ {q_uv : ℕ}, q₀ ≤ q_uv →
        ∃ r_w : ℝ, 0 < r_w ∧
          ∀ (r : ℝ), 0 < r → r ≤ r_w → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
            ∀ x : SpacetimeN 2,
              euclidNormSq4 (x 0) ≤ δ ^ 2 →
              euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
              r ^ 8 * (Real.log (1 / r)) ^ 2 *
                |gaussianCurvWickSiteCorr4D d_sc F_sc.c_R N_g
                    (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                      (movingOctaveSel ℓ_conf M₁ q_uv r))
                    (lgasTransverseCurvCovMat4D
                      (fixedOctaveSide M₁ (2 * q_uv))
                      (twoLoopSpacing ℓ_conf M₁ (movingOctaveSel ℓ_conf M₁ q_uv r))
                      (lgasCellDisp4D
                        (twoLoopSpacing ℓ_conf M₁ (movingOctaveSel ℓ_conf M₁ q_uv r)) x)) -
                  (faithfulOneLoopSlope F_sc /
                    faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                      (movingOctaveSel ℓ_conf M₁ q_uv r)) ^ 2 *
                    cAFCube d_sc F_sc.c_R N_g /
                    (euclidNorm4 (x 0 - x 1)) ^ 8| ≤ ε) := by
  have hM₁_pos : 0 < M₁ := Nat.pos_of_ne_zero (NeZero.ne M₁)
  set η_disc : ℕ → ℝ := fun q_uv ↦
    256 *
      (C_ir / ((q_uv : ℝ) + 1) ^ 4 +
        16 * C_sym * ((q_uv : ℝ) + 1) ^ 6 / (4 : ℝ) ^ q_uv +
        C_cell * ((q_uv : ℝ) + 1) ^ 5 / (2 : ℝ) ^ q_uv +
        C_osc / ((q_uv : ℝ) + 1) ^ 2)
  have hη_nn : ∀ q_uv : ℕ, 0 ≤ η_disc q_uv := fun q_uv ↦ by
    dsimp only [η_disc]; positivity
  have hinv_pow0 : ∀ (C : ℝ) {p : ℕ}, 1 ≤ p →
      Tendsto (fun q : ℕ ↦ C / ((q : ℝ) + 1) ^ p) atTop (𝓝 0) := by
    intro C p hp
    have ht : Tendsto (fun q : ℕ ↦ (q : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hinv : Tendsto (fun q : ℕ ↦ ((q : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp ht
    have hpw := hinv.pow p
    rw [zero_pow (by omega)] at hpw
    have hm := hpw.const_mul C
    rw [mul_zero] at hm
    refine hm.congr fun q ↦ ?_
    rw [inv_pow, div_eq_mul_inv]
  have hη_zero : Tendsto η_disc atTop (𝓝 0) := by
    have t1 : Tendsto (fun q : ℕ ↦ C_ir / ((q : ℝ) + 1) ^ 4) atTop (𝓝 0) :=
      hinv_pow0 C_ir (by omega)
    have t2 : Tendsto (fun q : ℕ ↦ 16 * C_sym * ((q : ℝ) + 1) ^ 6 / (4 : ℝ) ^ q)
        atTop (𝓝 0) := by
      have hb := (tendsto_poly_div_geom_atTop (by norm_num : (1 : ℝ) < 4) 6).const_mul
        (16 * C_sym)
      rw [mul_zero] at hb
      exact hb.congr fun q ↦ (mul_div_assoc _ _ _).symm
    have t3 : Tendsto (fun q : ℕ ↦ C_cell * ((q : ℝ) + 1) ^ 5 / (2 : ℝ) ^ q)
        atTop (𝓝 0) := by
      have hb := (tendsto_poly_div_geom_atTop (by norm_num : (1 : ℝ) < 2) 5).const_mul C_cell
      rw [mul_zero] at hb
      exact hb.congr fun q ↦ (mul_div_assoc _ _ _).symm
    have t4 : Tendsto (fun q : ℕ ↦ C_osc / ((q : ℝ) + 1) ^ 2) atTop (𝓝 0) :=
      hinv_pow0 C_osc (by omega)
    have tsum := (((t1.add t2).add t3).add t4).const_mul 256
    simpa only [η_disc, add_zero, mul_zero] using tsum
  have hcell_disc : ∀ {q_uv : ℕ}, 3 ≤ q_uv →
      ∀ {r : ℝ}, 0 < r → r ≤ movingOctaveRadiusCap ℓ_conf M₁ →
      ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r → ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        ∀ α γ : Fin 6,
          |(lgasTransverseCurvCovMat4D
                (fixedOctaveSide M₁ (2 * q_uv))
                (twoLoopSpacing ℓ_conf M₁ (movingOctaveSel ℓ_conf M₁ q_uv r))
                (lgasCellDisp4D
                  (twoLoopSpacing ℓ_conf M₁ (movingOctaveSel ℓ_conf M₁ q_uv r)) x) -
              cbpbContCurvCovMat
                (lgasCellDisp4D
                  (twoLoopSpacing ℓ_conf M₁
                    (movingOctaveSel ℓ_conf M₁ q_uv r)) x)) α γ| ≤
            η_disc q_uv / r ^ 4 := by
    intro q_uv hq3 r hr_pos hr_cap δ hδ h4δ x hx0 hx1 α γ
    set s₁ := movingOctaveSel ℓ_conf M₁ q_uv r
    set a₁ := twoLoopSpacing ℓ_conf M₁ s₁
    set L_pad := fixedOctaveSide M₁ (2 * q_uv)
    set z := lgasCellDisp4D a₁ x
    have ha₁_pos : 0 < a₁ := by unfold a₁ twoLoopSpacing dyadicConfBase; positivity
    have ha₁_hi : a₁ ≤ r / (2 : ℝ) ^ q_uv :=
      (movingOctaveSel_spacing_and_log_window hℓ hM₁_pos q_uv hr_pos hr_cap).2.2.1
    obtain ⟨hz_sq_pos, hz_lo, hz_hi, hhalf, _, _⟩ :=
      lgasCellDisp4D_lattice_halfPeriod_and_invEighth_diff.2.2 hℓ hq3 hr_pos hr_cap
        hδ h4δ x hx0 hx1
    have hz_pos : 0 < euclidNorm4 z := lt_of_lt_of_le (by positivity) hz_lo
    have hbox := fixedOctave_physicalBox_and_torusImage_bounds
      (M₁ := M₁) hℓ q_uv q_uv hr_pos hr_cap
    have h2q : fixedOctaveSide M₁ (q_uv + q_uv) = L_pad := by dsimp only [L_pad]; rw [two_mul]
    have hL_lo : 4 * (2 : ℝ) ^ q_uv * (M₁ : ℝ) * r < (L_pad : ℝ) * a₁ := by
      have h := hbox.2.1; rwa [h2q] at h
    set K_uv : ℝ := (q_uv : ℝ) + 1
    have hK1 : 1 ≤ K_uv := by dsimp only [K_uv]; linarith [Nat.cast_nonneg (α := ℝ) q_uv]
    let n_z : Fin 4 → ℤ := fun μ ↦ cellIdx a₁ 2 x 0 μ - cellIdx a₁ 2 x 1 μ
    have hz_eq : z = fun μ ↦ a₁ * (n_z μ : ℝ) := rfl
    have hcut := hosc_cutoff L_pad ha₁_pos n_z (hz_eq ▸ hz_sq_pos)
      (hz_eq ▸ hhalf) K_uv hK1 α γ
    rw [← hz_eq] at hcut
    have haz_sq : (a₁ / euclidNorm4 z) ^ 2 ≤ 16 / (4 : ℝ) ^ q_uv := by
      have haz_le : a₁ / euclidNorm4 z ≤ 4 / (2 : ℝ) ^ q_uv := by
        calc a₁ / euclidNorm4 z
            ≤ (r / (2 : ℝ) ^ q_uv) / (r / 4) :=
              div_le_div₀ (by positivity) ha₁_hi (by positivity) hz_lo
          _ = 4 / (2 : ℝ) ^ q_uv := by field_simp [hr_pos.ne']
      calc (a₁ / euclidNorm4 z) ^ 2
          ≤ (4 / (2 : ℝ) ^ q_uv) ^ 2 :=
            pow_le_pow_left₀ (div_nonneg ha₁_pos.le hz_pos.le) haz_le 2
        _ = 16 / (4 : ℝ) ^ q_uv := by
            rw [div_pow]
            have h4 : ((2 : ℝ) ^ q_uv) ^ 2 = (4 : ℝ) ^ q_uv := by
              calc ((2 : ℝ) ^ q_uv) ^ 2
                  = ((2 : ℝ) ^ 2) ^ q_uv := by rw [← pow_mul, mul_comm, pow_mul]
                _ = (4 : ℝ) ^ q_uv := by norm_num
            rw [h4]; norm_num
    have hzL_le : euclidNorm4 z / ((L_pad : ℝ) * a₁) ≤ 1 / (2 : ℝ) ^ q_uv := by
      have hM₁_ge1 : (1 : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast hM₁_pos
      have hden_ge : 2 * r * (2 : ℝ) ^ q_uv ≤ (L_pad : ℝ) * a₁ := by
        have hm : 4 * (2 : ℝ) ^ q_uv * 1 * r ≤ 4 * (2 : ℝ) ^ q_uv * (M₁ : ℝ) * r :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hM₁_ge1 (by positivity)) hr_pos.le
        linarith
      calc euclidNorm4 z / ((L_pad : ℝ) * a₁)
          ≤ (2 * r) / (2 * r * (2 : ℝ) ^ q_uv) :=
            div_le_div₀ (by positivity) hz_hi (by positivity) hden_ge
        _ = 1 / (2 : ℝ) ^ q_uv := by field_simp [hr_pos.ne']
    have hz4_lo : (r / 4) ^ 4 ≤ (euclidNorm4 z) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hz_lo 4
    have hnum_le :
        C_ir / K_uv ^ 4 +
          C_sym * K_uv ^ 6 * (a₁ / euclidNorm4 z) ^ 2 +
          C_cell * K_uv ^ 5 * (euclidNorm4 z / ((L_pad : ℝ) * a₁)) +
          C_osc / K_uv ^ 2 ≤
        C_ir / K_uv ^ 4 +
          16 * C_sym * K_uv ^ 6 / (4 : ℝ) ^ q_uv +
          C_cell * K_uv ^ 5 / (2 : ℝ) ^ q_uv +
          C_osc / K_uv ^ 2 := by
      have hs1 : C_sym * K_uv ^ 6 * (a₁ / euclidNorm4 z) ^ 2 ≤
          16 * C_sym * K_uv ^ 6 / (4 : ℝ) ^ q_uv := by
        calc C_sym * K_uv ^ 6 * (a₁ / euclidNorm4 z) ^ 2
            ≤ C_sym * K_uv ^ 6 * (16 / (4 : ℝ) ^ q_uv) :=
              mul_le_mul_of_nonneg_left haz_sq (by positivity)
          _ = 16 * C_sym * K_uv ^ 6 / (4 : ℝ) ^ q_uv := by ring
      have hs2 : C_cell * K_uv ^ 5 * (euclidNorm4 z / ((L_pad : ℝ) * a₁)) ≤
          C_cell * K_uv ^ 5 / (2 : ℝ) ^ q_uv := by
        calc C_cell * K_uv ^ 5 * (euclidNorm4 z / ((L_pad : ℝ) * a₁))
            ≤ C_cell * K_uv ^ 5 * (1 / (2 : ℝ) ^ q_uv) :=
              mul_le_mul_of_nonneg_left hzL_le (by positivity)
          _ = C_cell * K_uv ^ 5 / (2 : ℝ) ^ q_uv := by ring
      linarith
    calc |(lgasTransverseCurvCovMat4D L_pad a₁ z - cbpbContCurvCovMat z) α γ|
        ≤ (C_ir / K_uv ^ 4 +
              C_sym * K_uv ^ 6 * (a₁ / euclidNorm4 z) ^ 2 +
              C_cell * K_uv ^ 5 * (euclidNorm4 z / ((L_pad : ℝ) * a₁)) +
              C_osc / K_uv ^ 2) / (euclidNorm4 z) ^ 4 := hcut
      _ ≤ (C_ir / K_uv ^ 4 +
              16 * C_sym * K_uv ^ 6 / (4 : ℝ) ^ q_uv +
              C_cell * K_uv ^ 5 / (2 : ℝ) ^ q_uv +
              C_osc / K_uv ^ 2) / (r / 4) ^ 4 :=
          div_le_div₀ (by positivity) hnum_le (by positivity) hz4_lo
      _ = η_disc q_uv / r ^ 4 := by
          dsimp only [η_disc, K_uv]
          rw [div_pow]
          field_simp [hr_pos.ne']
          ring
  refine ⟨hη_nn, hη_zero, hcell_disc, ?_⟩
  intro G_sc _ _ _ _ _ _ _ _ d_sc F_sc N_g β_cross hβc δβ B_δ hB_nn
    hδ_lo hδ_abs ε hε
  have hd_pos : (0 : ℝ) < (d_sc : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_two F_sc.two_le_dim)
  have hcR_pos : 0 < F_sc.c_R := F_sc.hc_R_pos
  have hc₁_pos : 0 < faithfulOneLoopSlope F_sc := by unfold faithfulOneLoopSlope; positivity
  set C_tr : ℝ := (2 / (faithfulOneLoopSlope F_sc) ^ 2) *
    ((N_g : ℝ) / (72 * (d_sc : ℝ) ^ 2 * F_sc.c_R ^ 2)) * 36
  set C_sh : ℝ := 2 * cAFCube d_sc F_sc.c_R N_g * (2 ^ 35 : ℝ)
  have htr_zero : Tendsto
      (fun q : ℕ ↦ C_tr * (1024 / Real.pi ^ 2 + η_disc q) * η_disc q) atTop (𝓝 0) := by
    have h1 : Tendsto (fun q : ℕ ↦ 1024 / Real.pi ^ 2 + η_disc q)
        atTop (𝓝 (1024 / Real.pi ^ 2 + 0)) := hη_zero.const_add _
    have h2 := (h1.const_mul C_tr).mul hη_zero
    simpa using h2
  have hsh_zero : Tendsto (fun q : ℕ ↦ C_sh / (2 : ℝ) ^ q) atTop (𝓝 0) := by
    have hb := (tendsto_poly_div_geom_atTop one_lt_two 0).const_mul C_sh
    rw [mul_zero] at hb
    exact hb.congr fun q ↦ by rw [pow_zero, mul_one_div]
  obtain ⟨q₁, hq₁⟩ := Filter.eventually_atTop.mp
    (htr_zero.eventually (gt_mem_nhds (half_pos hε)))
  obtain ⟨q₂, hq₂⟩ := Filter.eventually_atTop.mp
    (hsh_zero.eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨max 3 (max q₁ q₂), fun {q_uv} hq_ge ↦ ?_⟩
  have hq3 : 3 ≤ q_uv := le_trans (le_max_left _ _) hq_ge
  have htr_lt : C_tr * (1024 / Real.pi ^ 2 + η_disc q_uv) * η_disc q_uv < ε / 2 :=
    hq₁ q_uv (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hq_ge)
  have hsh_lt : C_sh / (2 : ℝ) ^ q_uv < ε / 2 :=
    hq₂ q_uv (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hq_ge)
  have hbsq := movingOctaveSel_twoLoopBeta_squeeze_and_tendsto F_sc hℓ hM₁_pos q_uv
    hβc hB_nn hδ_lo hδ_abs
  obtain ⟨δ_rat, hδ_rat_pos, hδ_rat_lt⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp hbsq.2.2.2.2.2 1 zero_lt_one
  have hcap_pos : 0 < movingOctaveRadiusCap ℓ_conf M₁ :=
    lt_min (by norm_num) (div_pos hℓ (by positivity))
  let r_w : ℝ := min (movingOctaveRadiusCap ℓ_conf M₁) (δ_rat / 2)
  refine ⟨r_w, lt_min hcap_pos (half_pos hδ_rat_pos),
    fun r hr_pos hr_le {δ} hδ h4δ x hx0 hx1 ↦ ?_⟩
  have hr_cap : r ≤ movingOctaveRadiusCap ℓ_conf M₁ := le_trans hr_le (min_le_left _ _)
  have hr_dist : dist r 0 < δ_rat := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos]
    have h1 : r ≤ δ_rat / 2 := le_trans hr_le (min_le_right _ _)
    linarith
  set s₁ := movingOctaveSel ℓ_conf M₁ q_uv r
  set a₁ := twoLoopSpacing ℓ_conf M₁ s₁
  set β₁ := faithfulTwoLoopBetaSchedule F_sc β_cross δβ s₁
  set z_lat := lgasCellDisp4D a₁ x
  have hβ₁_pos : 0 < β₁ := hbsq.2.2.1 s₁
  have hrat_sq2 : (faithfulOneLoopSlope F_sc * Real.log (1 / r) / β₁) ^ 2 ≤ 2 := by
    have hlt2 := hδ_rat_lt hr_pos hr_dist
    rw [Real.dist_eq] at hlt2
    linarith [(abs_lt.mp hlt2).2]
  have hrat_sq : (Real.log (1 / r) / β₁) ^ 2 ≤ 2 / (faithfulOneLoopSlope F_sc) ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hc₁_pos)]
    linarith [show (faithfulOneLoopSlope F_sc * Real.log (1 / r) / β₁) ^ 2 =
      (faithfulOneLoopSlope F_sc) ^ 2 * (Real.log (1 / r) / β₁) ^ 2 by ring]
  obtain ⟨hz_sq_pos, hz_lo, _, _, _, hinv8⟩ :=
    lgasCellDisp4D_lattice_halfPeriod_and_invEighth_diff.2.2 hℓ hq3 hr_pos hr_cap
      hδ h4δ x hx0 hx1
  change 0 < euclidNormSq4 z_lat at hz_sq_pos
  set M_lat := lgasTransverseCurvCovMat4D (fixedOctaveSide M₁ (2 * q_uv)) a₁ z_lat
  have hd_ent : ∀ α γ : Fin 6,
      |(M_lat - cbpbContCurvCovMat z_lat) α γ| ≤ η_disc q_uv / r ^ 4 :=
    hcell_disc hq3 hr_pos hr_cap hδ h4δ x hx0 hx1
  have hpert := (contCurvCov_entry_bound_and_twoPoint_trace_perturb hz_sq_pos).2
    (div_nonneg (hη_nn q_uv) (by positivity)) hd_ent
  have hz_sq_ge : r ^ 2 / 16 ≤ euclidNormSq4 z_lat := by
    change r / 4 ≤ euclidNorm4 z_lat at hz_lo
    have h1 := pow_le_pow_left₀ (by positivity) hz_lo 2
    have h2 : (euclidNorm4 z_lat) ^ 2 = euclidNormSq4 z_lat :=
      Real.sq_sqrt hz_sq_pos.le
    rw [h2] at h1
    linarith
  have hz4_ge : r ^ 4 / 256 ≤ (euclidNormSq4 z_lat) ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hz_sq_ge 2
    linarith
  have hcov_le :
      4 / (Real.pi ^ 2 * (euclidNormSq4 z_lat) ^ 2) ≤ 1024 / (Real.pi ^ 2 * r ^ 4) := by
    have hden_le : Real.pi ^ 2 * (r ^ 4 / 256) ≤ Real.pi ^ 2 * (euclidNormSq4 z_lat) ^ 2 :=
      mul_le_mul_of_nonneg_left hz4_ge (sq_nonneg Real.pi)
    calc 4 / (Real.pi ^ 2 * (euclidNormSq4 z_lat) ^ 2)
        ≤ 4 / (Real.pi ^ 2 * (r ^ 4 / 256)) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hden_le
      _ = 1024 / (Real.pi ^ 2 * r ^ 4) := by field_simp [Real.pi_pos.ne', hr_pos.ne']; ring
  have hcont_lat := (gaussianCurvWick_cAFCube_identity_and_perturb_bound F_sc N_g).1
    hβ₁_pos.ne' hz_sq_pos
  set G_lat := gaussianCurvWickSiteCorr4D d_sc F_sc.c_R N_g β₁ M_lat
  set G_cont_lat := gaussianCurvWickSiteCorr4D d_sc F_sc.c_R N_g β₁ (cbpbContCurvCovMat z_lat)
  set K_lat := (faithfulOneLoopSlope F_sc / β₁) ^ 2 * cAFCube d_sc F_sc.c_R N_g /
    (euclidNorm4 z_lat) ^ 8
  set K_real := (faithfulOneLoopSlope F_sc / β₁) ^ 2 * cAFCube d_sc F_sc.c_R N_g /
    (euclidNorm4 (x 0 - x 1)) ^ 8
  have hG_eq : G_cont_lat = K_lat := hcont_lat
  have hpart1 : r ^ 8 * (Real.log (1 / r)) ^ 2 * |G_lat - G_cont_lat| ≤
      C_tr * (1024 / Real.pi ^ 2 + η_disc q_uv) * η_disc q_uv := by
    dsimp only [G_lat, G_cont_lat]
    unfold gaussianCurvWickSiteCorr4D
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity :
      0 ≤ (1 / (12 * (d_sc : ℝ) * F_sc.c_R * β₁)) ^ 2 * (2 * (N_g : ℝ)))]
    have htr0 := (contCurvCov_entry_bound_and_twoPoint_trace_perturb hz_sq_pos).2
      le_rfl (M_lat := cbpbContCurvCovMat z_lat) (fun _ _ ↦ by simp)
    rw [mul_zero] at htr0
    have htr_eq : (cbpbContCurvCovMat z_lat * (cbpbContCurvCovMat z_lat).transpose).trace =
        6 / (Real.pi ^ 4 * (euclidNorm4 z_lat) ^ 8) :=
      sub_eq_zero.mp (abs_nonpos_iff.mp htr0)
    have htr_r : |(M_lat * M_lat.transpose).trace -
          (cbpbContCurvCovMat z_lat * (cbpbContCurvCovMat z_lat).transpose).trace| ≤
        36 * (1024 / Real.pi ^ 2 + η_disc q_uv) * η_disc q_uv / r ^ 8 := by
      rw [htr_eq]
      change |(M_lat * M_lat.transpose).trace -
          6 / (Real.pi ^ 4 * (euclidNorm4 z_lat) ^ 8)| ≤ _ at hpert
      calc |(M_lat * M_lat.transpose).trace -
              6 / (Real.pi ^ 4 * (euclidNorm4 z_lat) ^ 8)|
          ≤ 36 * (4 / (Real.pi ^ 2 * (euclidNormSq4 z_lat) ^ 2) + η_disc q_uv / r ^ 4) *
              (η_disc q_uv / r ^ 4) := hpert
        _ ≤ 36 * (1024 / (Real.pi ^ 2 * r ^ 4) + η_disc q_uv / r ^ 4) *
              (η_disc q_uv / r ^ 4) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact mul_le_mul_of_nonneg_left (add_le_add hcov_le le_rfl) (by norm_num)
        _ = 36 * (1024 / Real.pi ^ 2 + η_disc q_uv) * η_disc q_uv / r ^ 8 := by
            field_simp [Real.pi_pos.ne', hr_pos.ne']
    have hm1 := mul_le_mul_of_nonneg_left htr_r
      (by positivity : 0 ≤ r ^ 8 * (Real.log (1 / r)) ^ 2 *
        ((1 / (12 * (d_sc : ℝ) * F_sc.c_R * β₁)) ^ 2 * (2 * (N_g : ℝ))))
    have hlhs : r ^ 8 * (Real.log (1 / r)) ^ 2 *
          (((1 / (12 * (d_sc : ℝ) * F_sc.c_R * β₁)) ^ 2 * (2 * (N_g : ℝ))) *
            |(M_lat * M_lat.transpose).trace -
              (cbpbContCurvCovMat z_lat * (cbpbContCurvCovMat z_lat).transpose).trace|) =
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          ((1 / (12 * (d_sc : ℝ) * F_sc.c_R * β₁)) ^ 2 * (2 * (N_g : ℝ))) *
          |(M_lat * M_lat.transpose).trace -
            (cbpbContCurvCovMat z_lat * (cbpbContCurvCovMat z_lat).transpose).trace| := by
      ring
    have hsimp1 : r ^ 8 * (Real.log (1 / r)) ^ 2 *
          ((1 / (12 * (d_sc : ℝ) * F_sc.c_R * β₁)) ^ 2 * (2 * (N_g : ℝ))) *
          (36 * (1024 / Real.pi ^ 2 + η_disc q_uv) * η_disc q_uv / r ^ 8) =
        ((Real.log (1 / r) / β₁) ^ 2 *
          ((N_g : ℝ) / (72 * (d_sc : ℝ) ^ 2 * F_sc.c_R ^ 2)) * 36) *
          ((1024 / Real.pi ^ 2 + η_disc q_uv) * η_disc q_uv) := by
      field_simp [hr_pos.ne', hd_pos.ne', hcR_pos.ne', hβ₁_pos.ne', Real.pi_pos.ne']
      ring
    have hm2 : ((Real.log (1 / r) / β₁) ^ 2 *
          ((N_g : ℝ) / (72 * (d_sc : ℝ) ^ 2 * F_sc.c_R ^ 2)) * 36) ≤ C_tr := by
      dsimp only [C_tr]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hrat_sq (by positivity)) (by norm_num)
    have hprod_nn : 0 ≤ (1024 / Real.pi ^ 2 + η_disc q_uv) * η_disc q_uv :=
      mul_nonneg (add_nonneg (by positivity) (hη_nn q_uv)) (hη_nn q_uv)
    rw [hlhs]
    calc r ^ 8 * (Real.log (1 / r)) ^ 2 *
            ((1 / (12 * (d_sc : ℝ) * F_sc.c_R * β₁)) ^ 2 * (2 * (N_g : ℝ))) *
            |(M_lat * M_lat.transpose).trace -
              (cbpbContCurvCovMat z_lat * (cbpbContCurvCovMat z_lat).transpose).trace|
        ≤ r ^ 8 * (Real.log (1 / r)) ^ 2 *
            ((1 / (12 * (d_sc : ℝ) * F_sc.c_R * β₁)) ^ 2 * (2 * (N_g : ℝ))) *
            (36 * (1024 / Real.pi ^ 2 + η_disc q_uv) * η_disc q_uv / r ^ 8) := hm1
      _ = ((Real.log (1 / r) / β₁) ^ 2 *
            ((N_g : ℝ) / (72 * (d_sc : ℝ) ^ 2 * F_sc.c_R ^ 2)) * 36) *
            ((1024 / Real.pi ^ 2 + η_disc q_uv) * η_disc q_uv) := hsimp1
      _ ≤ C_tr * ((1024 / Real.pi ^ 2 + η_disc q_uv) * η_disc q_uv) :=
          mul_le_mul_of_nonneg_right hm2 hprod_nn
      _ = C_tr * (1024 / Real.pi ^ 2 + η_disc q_uv) * η_disc q_uv := by ring
  have hpart2 : r ^ 8 * (Real.log (1 / r)) ^ 2 * |K_lat - K_real| ≤ C_sh / (2 : ℝ) ^ q_uv := by
    have hcAF_nn : 0 ≤ cAFCube d_sc F_sc.c_R N_g := by unfold cAFCube; positivity
    have hk_eq : K_lat - K_real =
        (faithfulOneLoopSlope F_sc / β₁) ^ 2 * cAFCube d_sc F_sc.c_R N_g *
          (1 / (euclidNorm4 z_lat) ^ 8 - 1 / (euclidNorm4 (x 0 - x 1)) ^ 8) := by
      dsimp only [K_lat, K_real]; ring
    rw [hk_eq, abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg _) hcAF_nn)]
    have hcoef : (Real.log (1 / r)) ^ 2 *
        ((faithfulOneLoopSlope F_sc / β₁) ^ 2 * cAFCube d_sc F_sc.c_R N_g) ≤
        2 * cAFCube d_sc F_sc.c_R N_g := by
      have hid : (Real.log (1 / r)) ^ 2 * (faithfulOneLoopSlope F_sc / β₁) ^ 2 =
          (faithfulOneLoopSlope F_sc * Real.log (1 / r) / β₁) ^ 2 := by ring
      calc (Real.log (1 / r)) ^ 2 *
              ((faithfulOneLoopSlope F_sc / β₁) ^ 2 * cAFCube d_sc F_sc.c_R N_g)
          = ((Real.log (1 / r)) ^ 2 * (faithfulOneLoopSlope F_sc / β₁) ^ 2) *
              cAFCube d_sc F_sc.c_R N_g := by ring
        _ = (faithfulOneLoopSlope F_sc * Real.log (1 / r) / β₁) ^ 2 *
              cAFCube d_sc F_sc.c_R N_g := by rw [hid]
        _ ≤ 2 * cAFCube d_sc F_sc.c_R N_g := mul_le_mul_of_nonneg_right hrat_sq2 hcAF_nn
    calc r ^ 8 * (Real.log (1 / r)) ^ 2 *
            ((faithfulOneLoopSlope F_sc / β₁) ^ 2 * cAFCube d_sc F_sc.c_R N_g *
              |1 / (euclidNorm4 z_lat) ^ 8 - 1 / (euclidNorm4 (x 0 - x 1)) ^ 8|)
        = ((Real.log (1 / r)) ^ 2 *
            ((faithfulOneLoopSlope F_sc / β₁) ^ 2 * cAFCube d_sc F_sc.c_R N_g)) *
            (r ^ 8 * |1 / (euclidNorm4 z_lat) ^ 8 - 1 / (euclidNorm4 (x 0 - x 1)) ^ 8|) := by
            ring
      _ ≤ (2 * cAFCube d_sc F_sc.c_R N_g) * ((2 ^ 35 : ℝ) / (2 : ℝ) ^ q_uv) :=
          mul_le_mul hcoef hinv8 (by positivity) (by positivity)
      _ = C_sh / (2 : ℝ) ^ q_uv := by dsimp only [C_sh]; ring
  rw [← hG_eq] at hpart2
  have htri := mul_le_mul_of_nonneg_left (abs_sub_le G_lat G_cont_lat K_real)
    (by positivity : 0 ≤ r ^ 8 * (Real.log (1 / r)) ^ 2)
  rw [mul_add] at htri
  linarith

/-!
## Section 2 (`LGAS2`): Ball-Rooted Comb-Tree Axial Gauge Measure Equivalence, Positive-Definite
Tree-Fixed Curl Hessian, and Even-`±B` Saddle Pinch
-/

/-- Ball-localized comb-tree axial-gauge vanishing condition on `[0, R_B + 1]^4` relative to `z₀`
    (matching the exact comb tree trivialized by `boxAxialGauge4D U z₀` on `cube4 M`). -/
def IsBoxCombTreeZero {M : ℕ} {α : Type*} [Zero α]
    (z₀ : Site4D (cube4 M)) (R_B : ℕ) (B : Link4D (cube4 M) → α) : Prop :=
  (∀ y : Site4D (cube4 M), (∀ τ : Fin 4, relBoxCoord4D z₀ y τ ≤ R_B + 1) →
    relBoxCoord4D z₀ y 3 ≤ R_B → relBoxCoord4D z₀ y 3 + 1 < M → B (y, 3) = 0) ∧
  (∀ y : Site4D (cube4 M), (∀ τ : Fin 4, relBoxCoord4D z₀ y τ ≤ R_B + 1) →
    relBoxCoord4D z₀ y 3 = 0 → relBoxCoord4D z₀ y 2 ≤ R_B →
    relBoxCoord4D z₀ y 2 + 1 < M → B (y, 2) = 0) ∧
  (∀ y : Site4D (cube4 M), (∀ τ : Fin 4, relBoxCoord4D z₀ y τ ≤ R_B + 1) →
    relBoxCoord4D z₀ y 3 = 0 → relBoxCoord4D z₀ y 2 = 0 → relBoxCoord4D z₀ y 1 ≤ R_B →
    relBoxCoord4D z₀ y 1 + 1 < M → B (y, 1) = 0) ∧
  (∀ y : Site4D (cube4 M), (∀ τ : Fin 4, relBoxCoord4D z₀ y τ ≤ R_B + 1) →
    relBoxCoord4D z₀ y 3 = 0 → relBoxCoord4D z₀ y 2 = 0 → relBoxCoord4D z₀ y 1 = 0 →
    relBoxCoord4D z₀ y 0 ≤ R_B → relBoxCoord4D z₀ y 0 + 1 < M → B (y, 0) = 0)

private lemma card_boxPlaqs4D_le (M R_B : ℕ) [NeZero M] (z₀ : Site4D (cube4 M)) :
    ((boxPlaqs4D M R_B z₀).card : ℝ) ≤ 6 * ((R_B : ℝ) + 1) ^ 4 := by
  let S_sites := Finset.univ.filter fun y : Site4D (cube4 M) ↦
    ∀ α : Fin 4, relBoxCoord4D z₀ y α ≤ R_B
  have hsub_prod : boxPlaqs4D M R_B z₀ ⊆ S_sites ×ˢ Finset.univ := by
    intro p hp
    rw [Finset.mem_product]
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩,
      Finset.mem_univ _⟩
  let f_coord : Site4D (cube4 M) → (Fin 4 → ℤ) :=
    fun y α ↦ (relBoxCoord4D z₀ y α : ℤ)
  have hf_inj : Function.Injective f_coord := by
    intro y₁ y₂ heq
    funext α
    have hv_z : (relBoxCoord4D z₀ y₁ α : ℤ) =
      (relBoxCoord4D z₀ y₂ α : ℤ) := congrFun heq α
    have hv : (y₁ α - z₀ α).val = (y₂ α - z₀ α).val := by exact_mod_cast hv_z
    have hsub := ZMod.val_injective M hv
    exact sub_left_inj.mp hsub
  let C_pos := Fintype.piFinset fun _ : Fin 4 ↦ Finset.Icc (0 : ℤ) (R_B : ℤ)
  have himg_sub : S_sites.image f_coord ⊆ C_pos := by
    intro n hn
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hn
    rw [Fintype.mem_piFinset]
    intro α
    rw [Finset.mem_Icc]
    dsimp only [f_coord]
    exact ⟨Nat.cast_nonneg _, by exact_mod_cast (Finset.mem_filter.mp hy).2 α⟩
  have hcard_C : C_pos.card = (R_B + 1) ^ 4 := by
    dsimp only [C_pos]
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Int.card_Icc]
    have hi : ((R_B : ℤ) + 1 - 0).toNat = R_B + 1 := by omega
    rw [hi]
  have hcard_S : S_sites.card ≤ (R_B + 1) ^ 4 := by
    rw [← Finset.card_image_of_injOn (fun _ _ _ _ h ↦ hf_inj h), ← hcard_C]
    exact Finset.card_le_card himg_sub
  have hcard_orient : Fintype.card {p : Fin 4 × Fin 4 // p.1 < p.2} = 6 := by decide
  have hnat : (boxPlaqs4D M R_B z₀).card ≤ (R_B + 1) ^ 4 * 6 := by
    calc (boxPlaqs4D M R_B z₀).card
        ≤ (S_sites ×ˢ (Finset.univ : Finset {p : Fin 4 × Fin 4 // p.1 < p.2})).card :=
          Finset.card_le_card hsub_prod
      _ = S_sites.card * 6 := by
          rw [Finset.card_product, Finset.card_univ, hcard_orient]
      _ ≤ (R_B + 1) ^ 4 * 6 := Nat.mul_le_mul_right 6 hcard_S
  have hcast : ((boxPlaqs4D M R_B z₀).card : ℝ) ≤ (((R_B + 1) ^ 4 * 6 : ℕ) : ℝ) := by
    exact_mod_cast hnat
  push_cast at hcast
  linarith

/-- **`LGAS2a` (`ymExpect4D_and_smallField_axialGauge_ball_enclosure`):**
    Unconditional comb-tree axial-gauge equivalence and small-field ball enclosure (`0` open
    hypotheses):
    1. For every gauge-invariant `Φ` (`∀ g U, Φ (gaugeTransform4D g U) = Φ U`),
       `ymExpect4D G F.wilsonPlaq β (cube4 M) (fun U ↦ Φ (boxAxialGauge4D U z₀)) =
       ymExpect4D G F.wilsonPlaq β (cube4 M) Φ`,
       `smallFieldCondExpect G F ε β M (fun U ↦ Φ (boxAxialGauge4D U z₀)) =
       smallFieldCondExpect G F ε β M Φ`, and likewise for `smallFieldCondSiteCorr` of any
       sitewise gauge-invariant field `φ`.
    2. `boxAxialGauge4D U z₀ ∈ globalPlaqSmallFieldEvent F ε M ↔
       U ∈ globalPlaqSmallFieldEvent F ε M`.
    3. Whenever `R_B + 1 < M` and `0 ≤ ε`, every `U ∈ globalPlaqSmallFieldEvent F ε M`
       satisfies
       comb-tree link trivialization (`IsBoxCombTreeZero z₀ R_B
       (fun e ↦ F.rep.ρ (boxAxialGauge4D U z₀ e) - 1)`) AND uniform link Frobenius enclosure
       `frobNorm (F.rep.ρ (boxAxialGauge4D U z₀ (x, μ)) - 1) ^ 2 ≤
       36 * (R_B : ℝ) * ((R_B : ℝ) + 1) ^ 4 * ε` for all `x` with
       `∀ α, relBoxCoord4D z₀ x α ≤ R_B` and `μ : Fin 4`. -/
theorem ymExpect4D_and_smallField_axialGauge_ball_enclosure
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {M : ℕ} [NeZero M] (z₀ : Site4D (cube4 M)) :
    (∀ (ε β : ℝ) {Φ : (Link4D (cube4 M) → G) → ℝ},
      (∀ (g : Site4D (cube4 M) → G) (U : Link4D (cube4 M) → G),
        Φ (gaugeTransform4D g U) = Φ U) →
      ymExpect4D G F.wilsonPlaq β (cube4 M) (fun U ↦ Φ (boxAxialGauge4D U z₀)) =
        ymExpect4D G F.wilsonPlaq β (cube4 M) Φ ∧
      smallFieldCondExpect G F ε β M (fun U ↦ Φ (boxAxialGauge4D U z₀)) =
        smallFieldCondExpect G F ε β M Φ) ∧
    (∀ (ε β a : ℝ) {φ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ},
      (∀ (z : Site4D (cube4 M)) (g : Site4D (cube4 M) → G) (U : Link4D (cube4 M) → G),
        φ z (gaugeTransform4D g U) = φ z U) →
      ∀ (k : ℕ) (x : SpacetimeN k),
        smallFieldCondSiteCorr G F ε β M a (fun z U ↦ φ z (boxAxialGauge4D U z₀)) k x =
          smallFieldCondSiteCorr G F ε β M a φ k x) ∧
    (∀ (ε : ℝ) (U : Link4D (cube4 M) → G),
      boxAxialGauge4D U z₀ ∈ globalPlaqSmallFieldEvent F ε M ↔
        U ∈ globalPlaqSmallFieldEvent F ε M) ∧
    (∀ {R_B : ℕ}, R_B + 1 < M → ∀ {ε : ℝ}, 0 ≤ ε →
      ∀ U ∈ globalPlaqSmallFieldEvent F ε M,
        IsBoxCombTreeZero z₀ R_B (fun e ↦ F.rep.ρ (boxAxialGauge4D U z₀ e) - 1) ∧
        ∀ (x : Site4D (cube4 M)), (∀ α : Fin 4, relBoxCoord4D z₀ x α ≤ R_B) →
          ∀ μ : Fin 4,
            frobNorm (F.rep.ρ (boxAxialGauge4D U z₀ (x, μ)) - 1) ^ 2 ≤
              36 * (R_B : ℝ) * ((R_B : ℝ) + 1) ^ 4 * ε) := by
  have hsf_iff : ∀ (ε : ℝ) (U : Link4D (cube4 M) → G),
      boxAxialGauge4D U z₀ ∈ globalPlaqSmallFieldEvent F ε M ↔
        U ∈ globalPlaqSmallFieldEvent F ε M := by
    intro ε U
    unfold boxAxialGauge4D
    exact (globalPlaqSmallFieldEvent_open_gaugeInv_and_tail_evenBox F).1 ε M
      |>.2.2.2.2.2 (boxAxialTreeHolonomy4D U z₀) U
  refine ⟨fun ε β {Φ} hΦ ↦ ?_, fun ε β a {φ} hφ k x ↦ ?_,
    hsf_iff, fun {R_B} hRM {ε} hε_nn U hU ↦ ?_⟩
  · have hpt : (fun U : Link4D (cube4 M) → G ↦ Φ (boxAxialGauge4D U z₀)) = Φ := by
      funext U
      exact hΦ (boxAxialTreeHolonomy4D U z₀) U
    rw [hpt]
    exact ⟨rfl, rfl⟩
  · have hpt : (fun z (U : Link4D (cube4 M) → G) ↦ φ z (boxAxialGauge4D U z₀)) = φ := by
      funext z U
      exact hφ z (boxAxialTreeHolonomy4D U z₀) U
    rw [hpt]
  · obtain ⟨_, _, h3, h2, h1, h0⟩ :=
      boxAxialGauge4D_gauge_and_tree_links_eq_one F.rep U z₀
    have htree :
        IsBoxCombTreeZero z₀ R_B (fun e ↦ F.rep.ρ (boxAxialGauge4D U z₀ e) - 1) := by
      refine ⟨fun y _ _ hy3 ↦ ?_, fun y _ hy30 _ hy2 ↦ ?_,
        fun y _ hy30 hy20 _ hy1 ↦ ?_, fun y _ hy30 hy20 hy10 _ hy0 ↦ ?_⟩
      · dsimp only; rw [h3 y hy3, F.rep.ρ_one, sub_self]
      · dsimp only; rw [h2 y hy30 hy2, F.rep.ρ_one, sub_self]
      · dsimp only; rw [h1 y hy30 hy20 hy1, F.rep.ρ_one, sub_self]
      · dsimp only; rw [h0 y hy30 hy20 hy10 hy0, F.rep.ρ_one, sub_self]
    refine ⟨htree, fun x hx μ ↦ ?_⟩
    have hlad := (boxAxialGauge4D_plaqLadder_deficit_and_frob_le hRM F.rep U z₀ x hx μ).2.1
    have hfrob_id := (globalPlaqSmallFieldEvent_frobNorm_iff_and_action_deficit
      (M := M) F).1 (boxAxialGauge4D U z₀ (x, μ))
    have hone : F.wilsonPlaq 1 = (d : ℝ) := charPlaq_one_dim F.rep
    have hdef_eq : ∀ g : G, (d : ℝ) - charPlaq G F.rep g = F.wilsonPlaq 1 - F.wilsonPlaq g := by
      intro g
      rw [hone]; rfl
    rw [hdef_eq] at hlad
    have hfrob_le : frobNorm (F.rep.ρ (boxAxialGauge4D U z₀ (x, μ)) - 1) ^ 2 ≤
        6 * (R_B : ℝ) * ∑ p ∈ boxPlaqs4D M R_B z₀,
          (F.wilsonPlaq 1 - F.wilsonPlaq (plaquetteHolonomy4D U p)) := by
      have hm := mul_le_mul_of_nonneg_left hlad zero_le_two
      have hrw : (d : ℝ) - charPlaq G F.rep (boxAxialGauge4D U z₀ (x, μ)) =
          F.wilsonPlaq 1 - F.wilsonPlaq (boxAxialGauge4D U z₀ (x, μ)) := hdef_eq _
      have hsum_rw : (∑ p ∈ boxPlaqs4D M R_B z₀,
            ((d : ℝ) - charPlaq G F.rep (plaquetteHolonomy4D U p))) =
          ∑ p ∈ boxPlaqs4D M R_B z₀,
            (F.wilsonPlaq 1 - F.wilsonPlaq (plaquetteHolonomy4D U p)) :=
        Finset.sum_congr rfl fun p _ ↦ hdef_eq _
      rw [hsum_rw] at hm
      linarith [hfrob_id]
    have hsum_eps : (∑ p ∈ boxPlaqs4D M R_B z₀,
          (F.wilsonPlaq 1 - F.wilsonPlaq (plaquetteHolonomy4D U p))) ≤
        6 * ((R_B : ℝ) + 1) ^ 4 * ε := by
      calc (∑ p ∈ boxPlaqs4D M R_B z₀,
              (F.wilsonPlaq 1 - F.wilsonPlaq (plaquetteHolonomy4D U p)))
          ≤ ∑ _p ∈ boxPlaqs4D M R_B z₀, ε :=
            Finset.sum_le_sum fun p _ ↦ (hU p).le
        _ = ((boxPlaqs4D M R_B z₀).card : ℝ) * ε := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (6 * ((R_B : ℝ) + 1) ^ 4) * ε :=
            mul_le_mul_of_nonneg_right (card_boxPlaqs4D_le M R_B z₀) hε_nn
    calc frobNorm (F.rep.ρ (boxAxialGauge4D U z₀ (x, μ)) - 1) ^ 2
        ≤ 6 * (R_B : ℝ) * (6 * ((R_B : ℝ) + 1) ^ 4 * ε) :=
          hfrob_le.trans (mul_le_mul_of_nonneg_left hsum_eps (by positivity))
      _ = 36 * (R_B : ℝ) * ((R_B : ℝ) + 1) ^ 4 * ε := by ring

private def lgasComb1 {M : ℕ} (z₀ x : Site4D (cube4 M)) : Site4D (cube4 M) :=
  shiftSiteIter4D z₀ 0 (relBoxCoord4D z₀ x 0)

private def lgasComb2 {M : ℕ} (z₀ x : Site4D (cube4 M)) : Site4D (cube4 M) :=
  shiftSiteIter4D (lgasComb1 z₀ x) 1 (relBoxCoord4D z₀ x 1)

private def lgasComb3 {M : ℕ} (z₀ x : Site4D (cube4 M)) : Site4D (cube4 M) :=
  shiftSiteIter4D (lgasComb2 z₀ x) 2 (relBoxCoord4D z₀ x 2)

private lemma lgas_shiftIter_coord {M : ℕ} (y : Site4D (cube4 M)) (μ : Fin 4) :
    ∀ (m : ℕ) (α : Fin 4),
      shiftSiteIter4D y μ m α =
        if α = μ then y α + (m : ZMod (cube4 M α)) else y α := by
  intro m
  induction m with
  | zero =>
    intro α; change y α = _; split_ifs <;> simp
  | succ m ih =>
    intro α
    change Function.update (shiftSiteIter4D y μ m) μ (shiftSiteIter4D y μ m μ + 1) α = _
    by_cases hα : α = μ
    · subst hα
      rw [Function.update_self, ih α]
      simp only [↓reduceIte, Nat.cast_add, Nat.cast_one]
      ring
    · rw [Function.update_of_ne hα, ih α]
      simp [hα]

private lemma lgas_relCoord_shift {M : ℕ} [NeZero M] (z₀ y : Site4D (cube4 M))
    (ν α : Fin 4) (hno_wrap : relBoxCoord4D z₀ y ν + 1 < M) :
    relBoxCoord4D z₀ (shiftSite4D y ν) α =
      if α = ν then relBoxCoord4D z₀ y ν + 1 else relBoxCoord4D z₀ y α := by
  by_cases hα : α = ν
  · subst hα
    simp only [↓reduceIte, relBoxCoord4D]
    unfold shiftSite4D
    rw [Function.update_self]
    have hsub : y α + 1 - z₀ α = ((relBoxCoord4D z₀ y α + 1 : ℕ) : ZMod (cube4 M α)) := by
      unfold relBoxCoord4D; push_cast; rw [ZMod.natCast_zmod_val]; ring
    rw [hsub]
    exact ZMod.val_natCast_of_lt hno_wrap
  · simp only [hα, ↓reduceIte, relBoxCoord4D]
    unfold shiftSite4D
    rw [Function.update_of_ne hα]

private lemma lgas_relCoord_iter {M : ℕ} [NeZero M] (z₀ y : Site4D (cube4 M)) (ν : Fin 4)
    (hy0 : relBoxCoord4D z₀ y ν = 0) {k : ℕ} (hk : k < M) (α : Fin 4) :
    relBoxCoord4D z₀ (shiftSiteIter4D y ν k) α =
      if α = ν then k else relBoxCoord4D z₀ y α := by
  unfold relBoxCoord4D
  rw [lgas_shiftIter_coord]
  by_cases hα : α = ν
  · subst hα
    simp only [↓reduceIte]
    have hy_eq : y α = z₀ α := by
      have hv : (y α - z₀ α).val = 0 := hy0
      have h0 : y α - z₀ α = 0 := by
        rw [← ZMod.natCast_zmod_val (y α - z₀ α), hv, Nat.cast_zero]
      exact sub_eq_zero.mp h0
    rw [hy_eq, add_sub_cancel_left]
    exact ZMod.val_natCast_of_lt hk
  · simp [hα]

private lemma lin_plaq_ladder_iter {d M : ℕ}
    (B : Link4D (cube4 M) → Matrix (Fin d) (Fin d) ℂ)
    (y : Site4D (cube4 M)) {μ ν : Fin 4} (hμν : μ < ν) :
    ∀ {n : ℕ},
      (∀ k < n, B (shiftSiteIter4D y ν k, ν) = 0 ∧
        B (shiftSite4D (shiftSiteIter4D y ν k) μ, ν) = 0) →
      B (shiftSiteIter4D y ν n, μ) =
        B (y, μ) -
          ∑ k ∈ Finset.range n,
            linPlaqCurl B (shiftSiteIter4D y ν k, ⟨(μ, ν), hμν⟩) := by
  intro n
  induction n with
  | zero =>
    intro _; change B (y, μ) = _; simp
  | succ n ih_n =>
    intro h0
    have ih := ih_n (fun k hk ↦ h0 k (Nat.lt_succ_of_lt hk))
    obtain ⟨hb0, hb1⟩ := h0 n (Nat.lt_succ_self n)
    set y_n := shiftSiteIter4D y ν n
    have hcurl : linPlaqCurl B (y_n, ⟨(μ, ν), hμν⟩) =
        B (y_n, μ) - B (shiftSite4D y_n ν, μ) := by
      unfold linPlaqCurl
      dsimp only
      rw [hb0, hb1, add_zero, sub_zero]
    change B (shiftSite4D y_n ν, μ) = _
    rw [Finset.sum_range_succ, ← sub_sub, ← ih, hcurl]
    abel

private lemma lgas_frobNorm_sum_range_le {d : ℕ}
    (f : ℕ → Matrix (Fin d) (Fin d) ℂ) :
    ∀ m : ℕ,
      frobNorm (∑ k ∈ Finset.range m, f k) ≤
        ∑ k ∈ Finset.range m, frobNorm (f k) := by
  intro m
  induction m with
  | zero => simp [frobNorm_zero]
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    exact (frobNorm_add_le (∑ k ∈ Finset.range m, f k) (f m)).trans
      (add_le_add_left ih _)

private lemma lgas_mat_sub3_sq_le {d : ℕ}
    (M₁ M₂ M₃ : Matrix (Fin d) (Fin d) ℂ) :
    ((-M₁) - M₂) - M₃ = -(M₁ + M₂ + M₃) ∧
    frobNorm (-(M₁ + M₂ + M₃)) ^ 2 ≤
      3 * (frobNorm M₁ ^ 2 + frobNorm M₂ ^ 2 + frobNorm M₃ ^ 2) := by
  refine ⟨by abel, ?_⟩
  rw [frobNorm_neg]
  have ht : frobNorm (M₁ + M₂ + M₃) ≤ frobNorm M₁ + frobNorm M₂ + frobNorm M₃ :=
    (frobNorm_add_le (M₁ + M₂) M₃).trans (add_le_add_left (frobNorm_add_le M₁ M₂) _)
  have hp := pow_le_pow_left₀ (frobNorm_nonneg _) ht 2
  nlinarith [sq_nonneg (frobNorm M₁ - frobNorm M₂),
    sq_nonneg (frobNorm M₁ - frobNorm M₃),
    sq_nonneg (frobNorm M₂ - frobNorm M₃)]

private lemma lgas_mat_sub2_sq_le {d : ℕ}
    (M₂ M₃ : Matrix (Fin d) (Fin d) ℂ) :
    (-M₂) - M₃ = -(M₂ + M₃) ∧
    frobNorm (-(M₂ + M₃)) ^ 2 ≤ 3 * (frobNorm M₂ ^ 2 + frobNorm M₃ ^ 2) := by
  refine ⟨by abel, ?_⟩
  rw [frobNorm_neg]
  have hp := pow_le_pow_left₀ (frobNorm_nonneg _) (frobNorm_add_le M₂ M₃) 2
  nlinarith [sq_nonneg (frobNorm M₂ - frobNorm M₃),
    sq_nonneg (frobNorm M₂), sq_nonneg (frobNorm M₃)]

private lemma axis_ladder_frobNorm_sq_le {d M R_B : ℕ} [NeZero M]
    (hRM : R_B + 1 < M) (z₀ y : Site4D (cube4 M))
    {μ ν : Fin 4} (hμν : μ < ν)
    (hy0 : relBoxCoord4D z₀ y ν = 0)
    (hy_box : ∀ α : Fin 4, relBoxCoord4D z₀ y α ≤ R_B)
    {n : ℕ} (hn_le : n ≤ R_B)
    (B : Link4D (cube4 M) → Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (∑ k ∈ Finset.range n,
        linPlaqCurl B (shiftSiteIter4D y ν k, ⟨(μ, ν), hμν⟩)) ^ 2 ≤
      (R_B : ℝ) *
        ∑ p ∈ (boxPlaqs4D M R_B z₀).filter (fun p ↦ p.2.1.2 = ν),
          frobNorm (linPlaqCurl B p) ^ 2 := by
  let p_of : ℕ → Plaquette4D (cube4 M) :=
    fun k ↦ (shiftSiteIter4D y ν k, ⟨(μ, ν), hμν⟩)
  have htri_range := lgas_frobNorm_sum_range_le (fun k ↦ linPlaqCurl B (p_of k))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n)
    (fun _ : ℕ ↦ (1 : ℝ)) (fun k : ℕ ↦ frobNorm (linPlaqCurl B (p_of k)))
  simp only [one_pow, one_mul, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one] at hcs
  have hsq_le : frobNorm (∑ k ∈ Finset.range n, linPlaqCurl B (p_of k)) ^ 2 ≤
      (R_B : ℝ) * ∑ k ∈ Finset.range n, frobNorm (linPlaqCurl B (p_of k)) ^ 2 := by
    have h1 := pow_le_pow_left₀ (frobNorm_nonneg _) (htri_range n) 2
    have hn_r : (n : ℝ) ≤ (R_B : ℝ) := by exact_mod_cast hn_le
    exact (h1.trans hcs).trans
      (mul_le_mul_of_nonneg_right hn_r (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hinj : Set.InjOn p_of (Finset.range n) := by
    intro k₁ hk₁ k₂ hk₂ heq
    have hk1_M : k₁ < M := by have := Finset.mem_range.mp hk₁; omega
    have hk2_M : k₂ < M := by have := Finset.mem_range.mp hk₂; omega
    have hs := congrArg Prod.fst heq
    have hc := congrArg (fun w ↦ relBoxCoord4D z₀ w ν) hs
    rw [lgas_relCoord_iter z₀ y ν hy0 hk1_M ν,
      lgas_relCoord_iter z₀ y ν hy0 hk2_M ν] at hc
    simpa using hc
  have himg_sub : (Finset.range n).image p_of ⊆
      (boxPlaqs4D M R_B z₀).filter (fun p ↦ p.2.1.2 = ν) := by
    intro p hp
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hp
    have hk_lt : k < n := Finset.mem_range.mp hk
    have hk_M : k < M := by omega
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun α ↦ ?_⟩, rfl⟩
    rw [lgas_relCoord_iter z₀ y ν hy0 hk_M α]
    by_cases hα : α = ν
    · simp only [hα, ↓reduceIte]; omega
    · simp only [hα, ↓reduceIte]; exact hy_box α
  have hsum_sub : (∑ k ∈ Finset.range n, frobNorm (linPlaqCurl B (p_of k)) ^ 2) ≤
      ∑ p ∈ (boxPlaqs4D M R_B z₀).filter (fun p ↦ p.2.1.2 = ν),
        frobNorm (linPlaqCurl B p) ^ 2 := by
    have himg_eq : (∑ p ∈ (Finset.range n).image p_of, frobNorm (linPlaqCurl B p) ^ 2) =
        ∑ k ∈ Finset.range n, frobNorm (linPlaqCurl B (p_of k)) ^ 2 :=
      Finset.sum_image hinj
    rw [← himg_eq]
    exact Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ ↦ sq_nonneg _
  exact hsq_le.trans (mul_le_mul_of_nonneg_left hsum_sub (Nat.cast_nonneg R_B))

/-- **`LGAS2b` (`treeFixed_linPlaqCurl_coercive_and_zero_kernel`):**
    Strict positive-definiteness and zero-kernel theorem for the comb-tree-fixed discrete curl
    quadratic form on `[0, R_B]^4 ⊂ cube4 M` (`R_B + 1 < M`, `0` open hypotheses):
    1. **Pointwise Link Coercivity:** for every `B` satisfying `IsBoxCombTreeZero z₀ R_B B`,
       every `x` with `∀ α, relBoxCoord4D z₀ x α ≤ R_B`, and every `μ : Fin 4`,
       `frobNorm (B (x, μ)) ^ 2 ≤ 3 * R_B * ∑_{boxPlaqs4D} frobNorm (linPlaqCurl B p)^2`.
    2. **Ball-Summed Hessian Coercivity (`λ_min ≥ 1 / (12 * R_B * (R_B + 1)^4)`):**
       summing over all links in `[0, R_B]^4` gives
       `∑_{x ∈ [0, R_B]^4} ∑_{μ : Fin 4} frobNorm (B (x, μ)) ^ 2 ≤
       12 * R_B * (R_B + 1)^4 * ∑_{p ∈ boxPlaqs4D M R_B z₀} frobNorm (linPlaqCurl B p) ^ 2`.
    3. **Zero-Kernel Triviality and Exact Dirichlet-Ball `↔`:**
       `∑_{boxPlaqs4D M R_B z₀} frobNorm (linPlaqCurl B p) ^ 2 = 0` forces `B (x, μ) = 0` on
       `[0, R_B]^4`, and for any `[0, R_B]^4`-supported `B` (`∀ y μ, (∃ α, R_B < rel y α) →
       B (y, μ) = 0`), `∑_{p ∈ boxPlaqs4D M R_B z₀} frobNorm (linPlaqCurl B p) ^ 2 = 0 ↔
       ∀ e, B e = 0`. -/
theorem treeFixed_linPlaqCurl_coercive_and_zero_kernel
    {d M R_B : ℕ} [NeZero M] (hRM : R_B + 1 < M)
    (z₀ : Site4D (cube4 M))
    (B : Link4D (cube4 M) → Matrix (Fin d) (Fin d) ℂ)
    (htree : IsBoxCombTreeZero z₀ R_B B) :
    (∀ (x : Site4D (cube4 M)), (∀ α : Fin 4, relBoxCoord4D z₀ x α ≤ R_B) →
      ∀ μ : Fin 4,
        frobNorm (B (x, μ)) ^ 2 ≤
          3 * (R_B : ℝ) *
            ∑ p ∈ boxPlaqs4D M R_B z₀, frobNorm (linPlaqCurl B p) ^ 2) ∧
    ((∑ x ∈ Finset.univ.filter (fun y : Site4D (cube4 M) ↦
          ∀ α : Fin 4, relBoxCoord4D z₀ y α ≤ R_B),
        ∑ μ : Fin 4, frobNorm (B (x, μ)) ^ 2) ≤
      12 * (R_B : ℝ) * ((R_B : ℝ) + 1) ^ 4 *
        ∑ p ∈ boxPlaqs4D M R_B z₀, frobNorm (linPlaqCurl B p) ^ 2) ∧
    ((∑ p ∈ boxPlaqs4D M R_B z₀, frobNorm (linPlaqCurl B p) ^ 2 = 0 →
        ∀ (x : Site4D (cube4 M)), (∀ α : Fin 4, relBoxCoord4D z₀ x α ≤ R_B) →
          ∀ μ : Fin 4, B (x, μ) = 0) ∧
      ((∀ (y : Site4D (cube4 M)) (μ : Fin 4),
          (∃ α : Fin 4, R_B < relBoxCoord4D z₀ y α) → B (y, μ) = 0) →
        ((∑ p ∈ boxPlaqs4D M R_B z₀, frobNorm (linPlaqCurl B p) ^ 2 = 0) ↔
          ∀ e : Link4D (cube4 M), B e = 0))) := by
  obtain ⟨ht3, ht2, ht1, ht0⟩ := htree
  have hpt : ∀ (x : Site4D (cube4 M)), (∀ α : Fin 4, relBoxCoord4D z₀ x α ≤ R_B) →
      ∀ μ : Fin 4,
        frobNorm (B (x, μ)) ^ 2 ≤
          3 * (R_B : ℝ) *
            ∑ p ∈ boxPlaqs4D M R_B z₀, frobNorm (linPlaqCurl B p) ^ 2 := by
    intro x hx μ
    have hadd_id : ∀ α : Fin 4,
        z₀ α + ((relBoxCoord4D z₀ x α : ℕ) : ZMod (cube4 M α)) = x α := fun α ↦ by
      unfold relBoxCoord4D
      rw [ZMod.natCast_zmod_val]
      ring
    set c₁ := lgasComb1 z₀ x
    set c₂ := lgasComb2 z₀ x
    set c₃ := lgasComb3 z₀ x
    have hc1 : ∀ α : Fin 4, relBoxCoord4D z₀ c₁ α =
        if α = 0 then relBoxCoord4D z₀ x 0 else 0 := fun α ↦ by
      dsimp only [c₁, lgasComb1]
      have hz0 : relBoxCoord4D z₀ z₀ 0 = 0 := by unfold relBoxCoord4D; simp
      rw [lgas_relCoord_iter z₀ z₀ 0 hz0 (lt_of_le_of_lt (hx 0) (by omega)) α]
      by_cases hα : α = 0 <;> simp [hα, relBoxCoord4D]
    have hc2 : ∀ α : Fin 4, relBoxCoord4D z₀ c₂ α =
        if α = 1 then relBoxCoord4D z₀ x 1
        else if α = 0 then relBoxCoord4D z₀ x 0 else 0 := fun α ↦ by
      dsimp only [c₂, lgasComb2]
      have hc1_1 : relBoxCoord4D z₀ c₁ 1 = 0 := by rw [hc1 1]; simp
      rw [lgas_relCoord_iter z₀ c₁ 1 hc1_1 (lt_of_le_of_lt (hx 1) (by omega)) α, hc1 α]
    have hc3 : ∀ α : Fin 4, relBoxCoord4D z₀ c₃ α =
        if α = 2 then relBoxCoord4D z₀ x 2
        else if α = 1 then relBoxCoord4D z₀ x 1
        else if α = 0 then relBoxCoord4D z₀ x 0 else 0 := fun α ↦ by
      dsimp only [c₃, lgasComb3]
      have hc2_2 : relBoxCoord4D z₀ c₂ 2 = 0 := by rw [hc2 2]; simp
      rw [lgas_relCoord_iter z₀ c₂ 2 hc2_2 (lt_of_le_of_lt (hx 2) (by omega)) α, hc2 α]
    have hc3_end : shiftSiteIter4D c₃ 3 (relBoxCoord4D z₀ x 3) = x := by
      funext α
      have hc3_3 : relBoxCoord4D z₀ c₃ 3 = 0 := by rw [hc3 3]; simp
      have hrel := lgas_relCoord_iter z₀ c₃ 3 hc3_3 (lt_of_le_of_lt (hx 3) (by omega)) α
      have hv : relBoxCoord4D z₀ (shiftSiteIter4D c₃ 3 (relBoxCoord4D z₀ x 3)) α =
          relBoxCoord4D z₀ x α := by
        rw [hrel, hc3 α]
        fin_cases α <;> simp
      have hz_eq :
          (shiftSiteIter4D c₃ 3 (relBoxCoord4D z₀ x 3) α - z₀ α) = (x α - z₀ α) :=
        ZMod.val_injective M hv
      exact sub_left_inj.mp hz_eq
    have hc1_box : ∀ α : Fin 4, relBoxCoord4D z₀ c₁ α ≤ R_B := fun α ↦ by
      rw [hc1 α]; split_ifs; exacts [hx 0, Nat.zero_le _]
    have hc2_box : ∀ α : Fin 4, relBoxCoord4D z₀ c₂ α ≤ R_B := fun α ↦ by
      rw [hc2 α]; split_ifs; exacts [hx 1, hx 0, Nat.zero_le _]
    have hc3_box : ∀ α : Fin 4, relBoxCoord4D z₀ c₃ α ≤ R_B := fun α ↦ by
      rw [hc3 α]; split_ifs; exacts [hx 2, hx 1, hx 0, Nat.zero_le _]
    -- Disjoint plane-orientation split of boxPlaqs4D M R_B z₀:
    set P_all := boxPlaqs4D M R_B z₀
    set S₃ := ∑ p ∈ P_all.filter (fun p ↦ p.2.1.2 = 3), frobNorm (linPlaqCurl B p) ^ 2
    set S₂ := ∑ p ∈ P_all.filter (fun p ↦ p.2.1.2 = 2), frobNorm (linPlaqCurl B p) ^ 2
    set S₁ := ∑ p ∈ P_all.filter (fun p ↦ p.2.1.2 = 1), frobNorm (linPlaqCurl B p) ^ 2
    have hdisj_sum : S₃ + S₂ + S₁ ≤ ∑ p ∈ P_all, frobNorm (linPlaqCurl B p) ^ 2 := by
      dsimp only [S₃, S₂, S₁]
      have hd32 : Disjoint (P_all.filter (fun p ↦ p.2.1.2 = 3))
          (P_all.filter (fun p ↦ p.2.1.2 = 2)) := by
        rw [Finset.disjoint_left]
        intro p hp3 hp2
        have e3 := (Finset.mem_filter.mp hp3).2
        have e2 := (Finset.mem_filter.mp hp2).2
        exact absurd (e3.symm.trans e2) (by decide)
      have hd_1 : Disjoint
          (P_all.filter (fun p ↦ p.2.1.2 = 3) ∪ P_all.filter (fun p ↦ p.2.1.2 = 2))
          (P_all.filter (fun p ↦ p.2.1.2 = 1)) := by
        rw [Finset.disjoint_left]
        intro p hpu hp1
        have e1 := (Finset.mem_filter.mp hp1).2
        rcases Finset.mem_union.mp hpu with hp3 | hp2
        · exact absurd ((Finset.mem_filter.mp hp3).2.symm.trans e1) (by decide)
        · exact absurd ((Finset.mem_filter.mp hp2).2.symm.trans e1) (by decide)
      rw [← Finset.sum_union hd32, ← Finset.sum_union hd_1]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_) (fun _ _ _ ↦ sq_nonneg _)
      rcases Finset.mem_union.mp hp with hp32 | hp1
      · rcases Finset.mem_union.mp hp32 with hp3 | hp2
        · exact (Finset.mem_filter.mp hp3).1
        · exact (Finset.mem_filter.mp hp2).1
      · exact (Finset.mem_filter.mp hp1).1
    -- Helper proving tree-vanishing on an axis-ν ladder:
    have hstep_zero3 : ∀ {μ' : Fin 4}, μ' < 3 → ∀ k < relBoxCoord4D z₀ x 3,
        B (shiftSiteIter4D c₃ 3 k, 3) = 0 ∧
        B (shiftSite4D (shiftSiteIter4D c₃ 3 k) μ', 3) = 0 := by
      intro μ' hμ3 k hk
      have hc3_3 : relBoxCoord4D z₀ c₃ 3 = 0 := by rw [hc3 3]; simp
      have hk_M : k < M := by have := hx 3; omega
      set y_k := shiftSiteIter4D c₃ 3 k
      have hyk_coord : ∀ α : Fin 4, relBoxCoord4D z₀ y_k α =
          if α = 3 then k else relBoxCoord4D z₀ c₃ α :=
        lgas_relCoord_iter z₀ c₃ 3 hc3_3 hk_M
      have hyk_R : ∀ α : Fin 4, relBoxCoord4D z₀ y_k α ≤ R_B := fun α ↦ by
        rw [hyk_coord α]; split_ifs
        · exact le_trans (Nat.le_of_lt hk) (hx 3)
        · exact hc3_box α
      have hyk3_R : relBoxCoord4D z₀ y_k 3 ≤ R_B := hyk_R 3
      have hb0 : B (y_k, 3) = 0 :=
        ht3 y_k (fun τ ↦ (hyk_R τ).trans (Nat.le_succ R_B)) hyk3_R (by omega)
      have hμ_M : relBoxCoord4D z₀ y_k μ' + 1 < M :=
        lt_of_le_of_lt (Nat.add_le_add_right (hyk_R μ') 1) hRM
      have hsh_R1 : ∀ τ : Fin 4,
          relBoxCoord4D z₀ (shiftSite4D y_k μ') τ ≤ R_B + 1 := fun τ ↦ by
        rw [lgas_relCoord_shift z₀ y_k μ' τ hμ_M]
        split_ifs
        · exact Nat.add_le_add_right (hyk_R μ') 1
        · exact (hyk_R τ).trans (Nat.le_succ R_B)
      have hsh3 : relBoxCoord4D z₀ (shiftSite4D y_k μ') 3 = relBoxCoord4D z₀ y_k 3 := by
        rw [lgas_relCoord_shift z₀ y_k μ' 3 hμ_M]
        exact ite_eq_right_iff.mpr fun h ↦ False.elim ((ne_of_gt hμ3) h)
      have hb1 : B (shiftSite4D y_k μ', 3) = 0 :=
        ht3 _ hsh_R1 (hsh3.trans_le hyk3_R) (by omega)
      exact ⟨hb0, hb1⟩
    have hstep_zero2 : ∀ {μ' : Fin 4}, μ' < 2 → ∀ k < relBoxCoord4D z₀ x 2,
        B (shiftSiteIter4D c₂ 2 k, 2) = 0 ∧
        B (shiftSite4D (shiftSiteIter4D c₂ 2 k) μ', 2) = 0 := by
      intro μ' hμ2 k hk
      have hc2_2 : relBoxCoord4D z₀ c₂ 2 = 0 := by rw [hc2 2]; simp
      have hk_M : k < M := by have := hx 2; omega
      set y_k := shiftSiteIter4D c₂ 2 k
      have hyk_coord : ∀ α : Fin 4, relBoxCoord4D z₀ y_k α =
          if α = 2 then k else relBoxCoord4D z₀ c₂ α :=
        lgas_relCoord_iter z₀ c₂ 2 hc2_2 hk_M
      have hyk_R : ∀ α : Fin 4, relBoxCoord4D z₀ y_k α ≤ R_B := fun α ↦ by
        rw [hyk_coord α]; split_ifs
        · exact le_trans (Nat.le_of_lt hk) (hx 2)
        · exact hc2_box α
      have hyk3_0 : relBoxCoord4D z₀ y_k 3 = 0 := by
        rw [hyk_coord 3]; simp [hc2 3]
      have hb0 : B (y_k, 2) = 0 :=
        ht2 y_k (fun τ ↦ (hyk_R τ).trans (Nat.le_succ R_B)) hyk3_0 (hyk_R 2)
          (lt_of_le_of_lt (Nat.add_le_add_right (hyk_R 2) 1) hRM)
      have hμ_M : relBoxCoord4D z₀ y_k μ' + 1 < M :=
        lt_of_le_of_lt (Nat.add_le_add_right (hyk_R μ') 1) hRM
      have hsh_R1 : ∀ τ : Fin 4,
          relBoxCoord4D z₀ (shiftSite4D y_k μ') τ ≤ R_B + 1 := fun τ ↦ by
        rw [lgas_relCoord_shift z₀ y_k μ' τ hμ_M]
        split_ifs
        · exact Nat.add_le_add_right (hyk_R μ') 1
        · exact (hyk_R τ).trans (Nat.le_succ R_B)
      have hμ_ne3 : (3 : Fin 4) ≠ μ' := by omega
      have hμ_ne2 : (2 : Fin 4) ≠ μ' := ne_of_gt hμ2
      have hsh3 : relBoxCoord4D z₀ (shiftSite4D y_k μ') 3 = 0 := by
        rw [lgas_relCoord_shift z₀ y_k μ' 3 hμ_M,
          ite_eq_right_iff.mpr fun h ↦ False.elim (hμ_ne3 h), hyk3_0]
      have hsh2 : relBoxCoord4D z₀ (shiftSite4D y_k μ') 2 ≤ R_B := by
        rw [lgas_relCoord_shift z₀ y_k μ' 2 hμ_M,
          ite_eq_right_iff.mpr fun h ↦ False.elim (hμ_ne2 h)]
        exact hyk_R 2
      have hb1 : B (shiftSite4D y_k μ', 2) = 0 :=
        ht2 _ hsh_R1 hsh3 hsh2 (lt_of_le_of_lt (Nat.add_le_add_right hsh2 1) hRM)
      exact ⟨hb0, hb1⟩
    have hstep_zero1 : ∀ k < relBoxCoord4D z₀ x 1,
        B (shiftSiteIter4D c₁ 1 k, 1) = 0 ∧
        B (shiftSite4D (shiftSiteIter4D c₁ 1 k) 0, 1) = 0 := by
      intro k hk
      have hc1_1 : relBoxCoord4D z₀ c₁ 1 = 0 := by rw [hc1 1]; simp
      have hk_M : k < M := by have := hx 1; omega
      set y_k := shiftSiteIter4D c₁ 1 k
      have hyk_coord : ∀ α : Fin 4, relBoxCoord4D z₀ y_k α =
          if α = 1 then k else relBoxCoord4D z₀ c₁ α :=
        lgas_relCoord_iter z₀ c₁ 1 hc1_1 hk_M
      have hyk_R : ∀ α : Fin 4, relBoxCoord4D z₀ y_k α ≤ R_B := fun α ↦ by
        rw [hyk_coord α]; split_ifs
        · exact le_trans (Nat.le_of_lt hk) (hx 1)
        · exact hc1_box α
      have hyk3_0 : relBoxCoord4D z₀ y_k 3 = 0 := by rw [hyk_coord 3]; simp [hc1 3]
      have hyk2_0 : relBoxCoord4D z₀ y_k 2 = 0 := by rw [hyk_coord 2]; simp [hc1 2]
      have hb0 : B (y_k, 1) = 0 :=
        ht1 y_k (fun τ ↦ (hyk_R τ).trans (Nat.le_succ R_B)) hyk3_0 hyk2_0 (hyk_R 1)
          (lt_of_le_of_lt (Nat.add_le_add_right (hyk_R 1) 1) hRM)
      have h0_M : relBoxCoord4D z₀ y_k 0 + 1 < M :=
        lt_of_le_of_lt (Nat.add_le_add_right (hyk_R 0) 1) hRM
      have hsh_R1 : ∀ τ : Fin 4,
          relBoxCoord4D z₀ (shiftSite4D y_k 0) τ ≤ R_B + 1 := fun τ ↦ by
        rw [lgas_relCoord_shift z₀ y_k 0 τ h0_M]
        split_ifs
        · exact Nat.add_le_add_right (hyk_R 0) 1
        · exact (hyk_R τ).trans (Nat.le_succ R_B)
      have hsh3 : relBoxCoord4D z₀ (shiftSite4D y_k 0) 3 = 0 := by
        rw [lgas_relCoord_shift z₀ y_k 0 3 h0_M]; simp [hyk3_0]
      have hsh2 : relBoxCoord4D z₀ (shiftSite4D y_k 0) 2 = 0 := by
        rw [lgas_relCoord_shift z₀ y_k 0 2 h0_M]; simp [hyk2_0]
      have hsh1 : relBoxCoord4D z₀ (shiftSite4D y_k 0) 1 ≤ R_B := by
        rw [lgas_relCoord_shift z₀ y_k 0 1 h0_M]; simp [hyk_R 1]
      have hb1 : B (shiftSite4D y_k 0, 1) = 0 :=
        ht1 _ hsh_R1 hsh3 hsh2 hsh1
          (lt_of_le_of_lt (Nat.add_le_add_right hsh1 1) hRM)
      exact ⟨hb0, hb1⟩
    have hc3_3 : relBoxCoord4D z₀ c₃ 3 = 0 := by rw [hc3 3]; simp
    have hc2_2 : relBoxCoord4D z₀ c₂ 2 = 0 := by rw [hc2 2]; simp
    have hc1_1 : relBoxCoord4D z₀ c₁ 1 = 0 := by rw [hc1 1]; simp
    fin_cases μ
    · -- μ = 0: 3 stages (3 → 2 → 1 → c₁, where B (c₁, 0) = 0):
      change frobNorm (B (x, 0)) ^ 2 ≤ _
      have hl3 := lin_plaq_ladder_iter B c₃ (by decide : (0 : Fin 4) < 3)
        (hstep_zero3 (by decide))
      rw [hc3_end] at hl3
      have hl2 := lin_plaq_ladder_iter B c₂ (by decide : (0 : Fin 4) < 2)
        (hstep_zero2 (by decide))
      change B (c₃, 0) = _ at hl2
      have hl1 := lin_plaq_ladder_iter B c₁ (by decide : (0 : Fin 4) < 1) hstep_zero1
      change B (c₂, 0) = _ at hl1
      have hBc1 : B (c₁, 0) = 0 :=
        ht0 c₁ (fun τ ↦ (hc1_box τ).trans (Nat.le_succ R_B))
          (by rw [hc1 3]; simp) (by rw [hc1 2]; simp) (by rw [hc1 1]; simp)
          (hc1_box 0) (lt_of_le_of_lt (Nat.add_le_add_right (hc1_box 0) 1) hRM)
      rw [hBc1, zero_sub] at hl1
      have hm3 := lgas_mat_sub3_sq_le
        (∑ k ∈ Finset.range (relBoxCoord4D z₀ x 1),
          linPlaqCurl B (shiftSiteIter4D c₁ 1 k, ⟨(0, 1), by decide⟩))
        (∑ k ∈ Finset.range (relBoxCoord4D z₀ x 2),
          linPlaqCurl B (shiftSiteIter4D c₂ 2 k, ⟨(0, 2), by decide⟩))
        (∑ k ∈ Finset.range (relBoxCoord4D z₀ x 3),
          linPlaqCurl B (shiftSiteIter4D c₃ 3 k, ⟨(0, 3), by decide⟩))
      have hBx : B (x, 0) =
          -((∑ k ∈ Finset.range (relBoxCoord4D z₀ x 1),
              linPlaqCurl B (shiftSiteIter4D c₁ 1 k, ⟨(0, 1), by decide⟩)) +
            (∑ k ∈ Finset.range (relBoxCoord4D z₀ x 2),
              linPlaqCurl B (shiftSiteIter4D c₂ 2 k, ⟨(0, 2), by decide⟩)) +
            (∑ k ∈ Finset.range (relBoxCoord4D z₀ x 3),
              linPlaqCurl B (shiftSiteIter4D c₃ 3 k, ⟨(0, 3), by decide⟩))) := by
        rw [hl3, hl2, hl1]
        exact hm3.1
      have hb3 := axis_ladder_frobNorm_sq_le hRM z₀ c₃ (by decide : (0 : Fin 4) < 3)
        hc3_3 hc3_box (hx 3) B
      have hb2 := axis_ladder_frobNorm_sq_le hRM z₀ c₂ (by decide : (0 : Fin 4) < 2)
        hc2_2 hc2_box (hx 2) B
      have hb1 := axis_ladder_frobNorm_sq_le hRM z₀ c₁ (by decide : (0 : Fin 4) < 1)
        hc1_1 hc1_box (hx 1) B
      rw [hBx]
      calc frobNorm _ ^ 2
          ≤ 3 * ((R_B : ℝ) * S₁ + (R_B : ℝ) * S₂ + (R_B : ℝ) * S₃) :=
            hm3.2.trans (by linarith)
        _ = 3 * (R_B : ℝ) * (S₃ + S₂ + S₁) := by ring
        _ ≤ 3 * (R_B : ℝ) * ∑ p ∈ P_all, frobNorm (linPlaqCurl B p) ^ 2 :=
            mul_le_mul_of_nonneg_left hdisj_sum (by positivity)
    · -- μ = 1: 2 stages (3 → 2 → c₂, where B (c₂, 1) = 0):
      change frobNorm (B (x, 1)) ^ 2 ≤ _
      have hl3 := lin_plaq_ladder_iter B c₃ (by decide : (1 : Fin 4) < 3)
        (hstep_zero3 (by decide))
      rw [hc3_end] at hl3
      have hl2 := lin_plaq_ladder_iter B c₂ (by decide : (1 : Fin 4) < 2)
        (hstep_zero2 (by decide))
      change B (c₃, 1) = _ at hl2
      have hBc2 : B (c₂, 1) = 0 :=
        ht1 c₂ (fun τ ↦ (hc2_box τ).trans (Nat.le_succ R_B))
          (by rw [hc2 3]; simp) (by rw [hc2 2]; simp)
          (hc2_box 1) (lt_of_le_of_lt (Nat.add_le_add_right (hc2_box 1) 1) hRM)
      rw [hBc2, zero_sub] at hl2
      have hm2 := lgas_mat_sub2_sq_le
        (∑ k ∈ Finset.range (relBoxCoord4D z₀ x 2),
          linPlaqCurl B (shiftSiteIter4D c₂ 2 k, ⟨(1, 2), by decide⟩))
        (∑ k ∈ Finset.range (relBoxCoord4D z₀ x 3),
          linPlaqCurl B (shiftSiteIter4D c₃ 3 k, ⟨(1, 3), by decide⟩))
      have hBx : B (x, 1) =
          -((∑ k ∈ Finset.range (relBoxCoord4D z₀ x 2),
              linPlaqCurl B (shiftSiteIter4D c₂ 2 k, ⟨(1, 2), by decide⟩)) +
            (∑ k ∈ Finset.range (relBoxCoord4D z₀ x 3),
              linPlaqCurl B (shiftSiteIter4D c₃ 3 k, ⟨(1, 3), by decide⟩))) := by
        rw [hl3, hl2]
        exact hm2.1
      have hb3 := axis_ladder_frobNorm_sq_le hRM z₀ c₃ (by decide : (1 : Fin 4) < 3)
        hc3_3 hc3_box (hx 3) B
      have hb2 := axis_ladder_frobNorm_sq_le hRM z₀ c₂ (by decide : (1 : Fin 4) < 2)
        hc2_2 hc2_box (hx 2) B
      have hS1_nn : 0 ≤ (R_B : ℝ) * S₁ :=
        mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      rw [hBx]
      calc frobNorm _ ^ 2
          ≤ 3 * ((R_B : ℝ) * S₃ + (R_B : ℝ) * S₂ + (R_B : ℝ) * S₁) :=
            hm2.2.trans (by linarith)
        _ = 3 * (R_B : ℝ) * (S₃ + S₂ + S₁) := by ring
        _ ≤ 3 * (R_B : ℝ) * ∑ p ∈ P_all, frobNorm (linPlaqCurl B p) ^ 2 :=
            mul_le_mul_of_nonneg_left hdisj_sum (by positivity)
    · -- μ = 2: 1 stage (3 → c₃, where B (c₃, 2) = 0):
      change frobNorm (B (x, 2)) ^ 2 ≤ _
      have hl3 := lin_plaq_ladder_iter B c₃ (by decide : (2 : Fin 4) < 3)
        (hstep_zero3 (by decide))
      rw [hc3_end] at hl3
      have hBc3 : B (c₃, 2) = 0 :=
        ht2 c₃ (fun τ ↦ (hc3_box τ).trans (Nat.le_succ R_B))
          hc3_3 (hc3_box 2) (lt_of_le_of_lt (Nat.add_le_add_right (hc3_box 2) 1) hRM)
      rw [hBc3, zero_sub] at hl3
      have hb3 := axis_ladder_frobNorm_sq_le hRM z₀ c₃ (by decide : (2 : Fin 4) < 3)
        hc3_3 hc3_box (hx 3) B
      rw [hl3, frobNorm_neg]
      have hS2_nn : 0 ≤ S₂ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hS1_nn : 0 ≤ S₁ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hS3_nn : 0 ≤ S₃ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hR_nn : 0 ≤ (R_B : ℝ) := Nat.cast_nonneg _
      calc frobNorm (∑ k ∈ Finset.range (relBoxCoord4D z₀ x 3),
              linPlaqCurl B (shiftSiteIter4D c₃ 3 k, ⟨(2, 3), by decide⟩)) ^ 2
          ≤ (R_B : ℝ) * S₃ := hb3
        _ ≤ 3 * (R_B : ℝ) * (S₃ + S₂ + S₁) := by nlinarith
        _ ≤ 3 * (R_B : ℝ) * ∑ p ∈ P_all, frobNorm (linPlaqCurl B p) ^ 2 :=
            mul_le_mul_of_nonneg_left hdisj_sum (by positivity)
    · -- μ = 3: B (x, 3) = 0 directly from ht3:
      change frobNorm (B (x, 3)) ^ 2 ≤ _
      have hBx : B (x, 3) = 0 :=
        ht3 x (fun τ ↦ (hx τ).trans (Nat.le_succ R_B)) (hx 3)
          (lt_of_le_of_lt (Nat.add_le_add_right (hx 3) 1) hRM)
      rw [hBx, frobNorm_zero, zero_pow two_ne_zero]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  refine ⟨hpt, ?_, ?_⟩
  · -- Sum over all sites in [0, R_B]^4 and μ : Fin 4:
    set S_sites := Finset.univ.filter fun y : Site4D (cube4 M) ↦
      ∀ α : Fin 4, relBoxCoord4D z₀ y α ≤ R_B
    let f_coord : Site4D (cube4 M) → (Fin 4 → ℤ) :=
      fun y α ↦ (relBoxCoord4D z₀ y α : ℤ)
    have hf_inj : Function.Injective f_coord := by
      intro y₁ y₂ heq
      funext α
      have hv_z : (relBoxCoord4D z₀ y₁ α : ℤ) =
        (relBoxCoord4D z₀ y₂ α : ℤ) := congrFun heq α
      have hv : (y₁ α - z₀ α).val = (y₂ α - z₀ α).val := by exact_mod_cast hv_z
      exact sub_left_inj.mp (ZMod.val_injective M hv)
    let C_pos := Fintype.piFinset fun _ : Fin 4 ↦ Finset.Icc (0 : ℤ) (R_B : ℤ)
    have himg_sub : S_sites.image f_coord ⊆ C_pos := by
      intro n hn
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hn
      rw [Fintype.mem_piFinset]
      intro α
      rw [Finset.mem_Icc]
      dsimp only [f_coord]
      exact ⟨Nat.cast_nonneg _, by exact_mod_cast (Finset.mem_filter.mp hy).2 α⟩
    have hcard_C : C_pos.card = (R_B + 1) ^ 4 := by
      dsimp only [C_pos]
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Int.card_Icc]
      have hi : ((R_B : ℤ) + 1 - 0).toNat = R_B + 1 := by omega
      rw [hi]
    have hcard_S : (S_sites.card : ℝ) ≤ ((R_B : ℝ) + 1) ^ 4 := by
      have hnat : S_sites.card ≤ (R_B + 1) ^ 4 := by
        rw [← Finset.card_image_of_injOn (fun _ _ _ _ h ↦ hf_inj h), ← hcard_C]
        exact Finset.card_le_card himg_sub
      have hc : (S_sites.card : ℝ) ≤ (((R_B + 1) ^ 4 : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at hc
      exact hc
    set Q_curl := ∑ p ∈ boxPlaqs4D M R_B z₀, frobNorm (linPlaqCurl B p) ^ 2
    have hQ_nn : 0 ≤ Q_curl := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    calc (∑ x ∈ S_sites, ∑ μ : Fin 4, frobNorm (B (x, μ)) ^ 2)
        ≤ ∑ _x ∈ S_sites, ∑ _μ : Fin 4, (3 * (R_B : ℝ) * Q_curl) :=
          Finset.sum_le_sum fun x hx ↦
            Finset.sum_le_sum fun μ _ ↦ hpt x (Finset.mem_filter.mp hx).2 μ
      _ = (S_sites.card : ℝ) * (12 * (R_B : ℝ) * Q_curl) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
      _ ≤ ((R_B : ℝ) + 1) ^ 4 * (12 * (R_B : ℝ) * Q_curl) :=
          mul_le_mul_of_nonneg_right hcard_S (by positivity)
      _ = 12 * (R_B : ℝ) * ((R_B : ℝ) + 1) ^ 4 * Q_curl := by ring
  · -- Zero-kernel triviality and Dirichlet-ball iff:
    have hker0 : (∑ p ∈ boxPlaqs4D M R_B z₀, frobNorm (linPlaqCurl B p) ^ 2 = 0) →
        ∀ (x : Site4D (cube4 M)), (∀ α : Fin 4, relBoxCoord4D z₀ x α ≤ R_B) →
          ∀ μ : Fin 4, B (x, μ) = 0 := by
      intro hzero x hx μ
      have hb := hpt x hx μ
      rw [hzero, mul_zero] at hb
      have hf0 : frobNorm (B (x, μ)) = 0 :=
        sq_eq_zero_iff.mp (le_antisymm hb (sq_nonneg _))
      exact frobNorm_eq_zero.mp hf0
    refine ⟨hker0, fun hsupp ↦ ⟨fun hzero ⟨y, μ⟩ ↦ ?_, fun hall ↦ ?_⟩⟩
    · by_cases hy : ∀ α : Fin 4, relBoxCoord4D z₀ y α ≤ R_B
      · exact hker0 hzero y hy μ
      · have hex : ∃ α : Fin 4, R_B < relBoxCoord4D z₀ y α := by
          by_contra hno
          apply hy
          intro α
          exact le_of_not_gt fun hgt ↦ hno ⟨α, hgt⟩
        exact hsupp y μ hex
    · refine Finset.sum_eq_zero fun p _ ↦ ?_
      have hc : linPlaqCurl B p = 0 := by
        unfold linPlaqCurl
        simp [hall]
      rw [hc, frobNorm_zero, zero_pow two_ne_zero]

private lemma lgas_exp_sub_one_sub_id_le_two_sq {u : ℝ} (hu : |u| ≤ 1) :
    |Real.exp u - 1 - u| ≤ 2 * u ^ 2 := by
  have hmvt : ∀ {f f' : ℝ → ℝ} {t : ℝ}, 0 ≤ t → f 0 = 0 →
      (∀ s : ℝ, HasDerivAt f (f' s) s) →
      (∀ s : ℝ, 0 ≤ s → s ≤ t → 0 ≤ f' s) → 0 ≤ f t := by
    intro f f' t ht hf0 hderiv hnn
    rcases eq_or_lt_of_le ht with rfl | hpos
    · rw [hf0]
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hpos
        (fun s _ ↦ (hderiv s).continuousAt.continuousWithinAt)
        (fun s _ ↦ hderiv s)
      rw [hf0, sub_zero, sub_zero] at hslope
      have hfc : 0 ≤ f' c := hnn c hc.1.le hc.2.le
      have hdiv : 0 ≤ f t / t := hslope ▸ hfc
      exact (div_nonneg_iff.mp hdiv).resolve_right
        (fun h ↦ absurd h.2 (not_le_of_gt hpos)) |>.1
  have hlo : 0 ≤ Real.exp u - 1 - u := by
    have h := Real.add_one_le_exp u
    linarith
  rcases le_total 0 u with hu0 | hu0
  · have hu1 : u ≤ 1 := (abs_le.mp hu).2
    have hexp4 : ∀ s : ℝ, s ≤ 1 → Real.exp s ≤ 4 := by
      intro s hs
      have hhalf : Real.exp (1 / 2 : ℝ) ≤ 2 := exp_le_two_of_le_half le_rfl
      have h1 : Real.exp 1 ≤ 4 := by
        calc Real.exp 1 = Real.exp ((1 / 2 : ℝ) + (1 / 2 : ℝ)) := by norm_num
          _ = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := Real.exp_add _ _
          _ ≤ 2 * 2 := mul_le_mul hhalf hhalf (Real.exp_pos _).le (by norm_num)
          _ = 4 := by norm_num
      exact (Real.exp_le_exp.mpr hs).trans h1
    have hf1 : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → Real.exp t - 1 ≤ 4 * t := by
      intro t ht0 ht1
      have hd : ∀ s : ℝ, HasDerivAt (fun x ↦ 4 * x - (Real.exp x - 1))
          (4 - Real.exp s) s := fun s ↦ by
        have hlin : HasDerivAt (fun x : ℝ ↦ 4 * x) 4 s := by
          have hp := (hasDerivAt_id s).const_mul (4 : ℝ)
          exact hp.congr_deriv (by ring)
        have hex : HasDerivAt (fun x : ℝ ↦ Real.exp x - 1) (Real.exp s) s := by
          simpa only [sub_zero] using (Real.hasDerivAt_exp s).sub_const 1
        exact hlin.sub hex
      have h := hmvt ht0 (by simp) hd
        (fun s _ hs_t ↦ sub_nonneg.mpr (hexp4 s (hs_t.trans ht1)))
      linarith
    have hf2 : Real.exp u - 1 - u ≤ 2 * u ^ 2 := by
      have hd : ∀ s : ℝ, HasDerivAt (fun x ↦ 2 * x ^ 2 - (Real.exp x - 1 - x))
          (4 * s - (Real.exp s - 1)) s := fun s ↦ by
        have hq : HasDerivAt (fun x : ℝ ↦ 2 * x ^ 2) (4 * s) s := by
          have hp := (hasDerivAt_pow 2 s).const_mul (2 : ℝ)
          exact hp.congr_deriv (by ring)
        have hr : HasDerivAt (fun x : ℝ ↦ Real.exp x - 1 - x) (Real.exp s - 1) s := by
          have he := (Real.hasDerivAt_exp s).sub_const 1
          exact (he.sub (hasDerivAt_id s)).congr_deriv (by ring)
        exact hq.sub hr
      have h := hmvt hu0 (by norm_num) hd
        (fun s hs0 hs_u ↦ sub_nonneg.mpr (hf1 s hs0 (hs_u.trans hu1)))
      linarith
    rw [abs_of_nonneg hlo]
    exact hf2
  · set t := -u
    have ht0 : 0 ≤ t := neg_nonneg.mpr hu0
    have hf_neg : Real.exp (-t) - 1 + t ≤ 2 * t ^ 2 := by
      have hd : ∀ s : ℝ, HasDerivAt (fun x ↦ 2 * x ^ 2 - (Real.exp (-x) - 1 + x))
          (4 * s + Real.exp (-s) - 1) s := fun s ↦ by
        have hq : HasDerivAt (fun x : ℝ ↦ 2 * x ^ 2) (4 * s) s := by
          have hp := (hasDerivAt_pow 2 s).const_mul (2 : ℝ)
          exact hp.congr_deriv (by ring)
        have hneg_exp : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-s)) s := by
          have hn := (hasDerivAt_id s).neg
          exact (Real.hasDerivAt_exp (-s)).comp s hn |>.congr_deriv (by ring)
        have hr : HasDerivAt (fun x : ℝ ↦ Real.exp (-x) - 1 + x)
            (-Real.exp (-s) + 1) s := by
          exact ((hneg_exp.sub_const 1).add (hasDerivAt_id s)).congr_deriv (by ring)
        exact (hq.sub hr).congr_deriv (by ring)
      have h := hmvt ht0 (by norm_num) hd fun s hs0 _ ↦ by
        have he := Real.add_one_le_exp (-s)
        linarith
      linarith
    have hu_eq : Real.exp u - 1 - u = Real.exp (-t) - 1 + t := by
      dsimp only [t]; ring_nf
    have hsq_eq : 2 * t ^ 2 = 2 * u ^ 2 := by dsimp only [t]; ring
    rw [abs_of_nonneg hlo, hu_eq, ← hsq_eq]
    exact hf_neg

/-- **`LGAS2c` (`axialGauge_even_saddle_ratio_to_hquartic_pinch`):**
    1. **`±`-Symmetrized Exponential `cosh` Bound (`0` open hypotheses):**
       `|(1 / 2) * (Real.exp u + Real.exp v) - 1| ≤ |(u + v) / 2| + u ^ 2 + v ^ 2`.
    2. **Normalized Probability-Ball Ratio Perturbation (`0` open hypotheses):** on probability
       measure `μ`, measurable ball `Ω_B` (`(μ Ω_Bᶜ).toReal ≤ η_tail ≤ 1 / 4`), and `W`
       (`|W b - 1| ≤ η_W ≤ 1 / 4` on `Ω_B`), and `|Φ - Φ_quad| ≤ η_obs` on `Ω_B`
       (`|Φ_quad| ≤ B_quad`), the normalized `W`-tilted expectation on `Ω_B` approximates
       `∫ Φ_quad dμ` within `2 * η_obs + 4 * B_quad * η_W + 4 * B_quad * η_tail`.
    3. **Composed Comb-Tree Ball Enclosure & Curl Hessian Coercivity (`§9CJ.6`, `0` open
       hypotheses):** composes `LGAS2a` and `LGAS2b` on `globalPlaqSmallFieldEvent F_sc ε M`
       (`R_B + 1 < M`).
    4. **Joint `(q_uv, r)` Saddle Reduction with Periodic-Box Wrap Floor (`§9CJ.5`):** along
       `faithfulTwoLoopBetaSchedule F_sc β_cross δβ`, a bound
       `r^8 * β_{s₁}^2 * |smallFieldCondSiteCorr - gaussianCurvWickSiteCorr4D| ≤
       C_sad q_uv / √β_{s₁} + η_wrap_sad q_uv` with
       `Tendsto η_wrap_sad atTop (𝓝 0)` yields
       `∀ ε > 0, ∃ q₀ : ℕ, ∀ {q_uv}, q₀ ≤ q_uv → ∃ r_q > 0, ... ≤ ε`. -/
theorem axialGauge_even_saddle_ratio_to_hquartic_pinch :
    (∀ {u_pos u_neg : ℝ}, |u_pos| ≤ 1 → |u_neg| ≤ 1 →
      |(1 / 2 : ℝ) * (Real.exp u_pos + Real.exp u_neg) - 1| ≤
        |(u_pos + u_neg) / 2| + u_pos ^ 2 + u_neg ^ 2) ∧
    (∀ {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
      {Ω_B : Set α}, MeasurableSet Ω_B →
      ∀ {W Φ Φ_quad : α → ℝ},
      Integrable (Ω_B.indicator W) μ →
      Integrable (Ω_B.indicator (fun b ↦ Φ b * W b)) μ →
      Integrable Φ_quad μ →
      ∀ {η_tail η_W η_obs B_quad : ℝ},
      0 ≤ η_tail → η_tail ≤ 1 / 4 →
      0 ≤ η_W → η_W ≤ 1 / 4 →
      0 ≤ η_obs → 0 ≤ B_quad →
      (μ Ω_Bᶜ).toReal ≤ η_tail →
      (∀ b ∈ Ω_B, |W b - 1| ≤ η_W) →
      (∀ b ∈ Ω_B, |Φ b - Φ_quad b| ≤ η_obs) →
      (∀ b : α, |Φ_quad b| ≤ B_quad) →
      (1 / 2 : ℝ) ≤ ∫ b, Ω_B.indicator W b ∂μ ∧
      |(∫ b, Ω_B.indicator (fun x ↦ Φ x * W x) b ∂μ) /
          (∫ b, Ω_B.indicator W b ∂μ) -
        ∫ b, Φ_quad b ∂μ| ≤
        2 * η_obs + 4 * B_quad * η_W + 4 * B_quad * η_tail) ∧
    (∀ {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
      [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
      [MeasurableSpace G_sc] [BorelSpace G_sc]
      {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
      {M R_B : ℕ} [NeZero M], R_B + 1 < M →
      ∀ (z₀ : Site4D (cube4 M)) {ε : ℝ}, 0 ≤ ε →
      ∀ U ∈ globalPlaqSmallFieldEvent F_sc ε M,
        IsBoxCombTreeZero z₀ R_B (fun e ↦ F_sc.rep.ρ (boxAxialGauge4D U z₀ e) - 1) ∧
        (∀ x : Site4D (cube4 M), (∀ α : Fin 4, relBoxCoord4D z₀ x α ≤ R_B) →
          ∀ μ : Fin 4,
            frobNorm (F_sc.rep.ρ (boxAxialGauge4D U z₀ (x, μ)) - 1) ^ 2 ≤
              36 * (R_B : ℝ) * ((R_B : ℝ) + 1) ^ 4 * ε) ∧
        (∑ x ∈ Finset.univ.filter (fun y : Site4D (cube4 M) ↦
              ∀ α : Fin 4, relBoxCoord4D z₀ y α ≤ R_B),
            ∑ μ : Fin 4, frobNorm (F_sc.rep.ρ (boxAxialGauge4D U z₀ (x, μ)) - 1) ^ 2) ≤
          12 * (R_B : ℝ) * ((R_B : ℝ) + 1) ^ 4 *
            ∑ p ∈ boxPlaqs4D M R_B z₀,
              frobNorm
                (linPlaqCurl (fun e ↦ F_sc.rep.ρ (boxAxialGauge4D U z₀ e) - 1) p) ^ 2) ∧
    (∀ {G_sc G : Type*}
      [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
      [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
      [MeasurableSpace G_sc] [BorelSpace G_sc]
      [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [T2Space G] [SecondCountableTopology G]
      [MeasurableSpace G] [BorelSpace G]
      {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
      (L : IsCompactConnectedSimpleLieGroup G)
      {ℓ_conf : ℝ}, 0 < ℓ_conf →
      ∀ {M₁ : ℕ} [NeZero M₁]
      {β_cross : ℝ}, 2 * faithfulOneLoopSlope F_sc ≤ β_cross →
      ∀ {δβ : ℕ → ℝ} {B_δ : ℝ}, 0 ≤ B_δ →
      (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ m) →
      (∀ m : ℕ, |δβ m| ≤ B_δ) →
      ∀ (M_oct : ℕ → ℕ) [∀ q_uv, NeZero (M_oct q_uv)]
      (M_lat : ℕ → ℝ → SpacetimeN 2 → Matrix (Fin 6) (Fin 6) ℝ)
      {C_sad η_wrap_sad : ℕ → ℝ},
      (∀ q_uv : ℕ, 0 ≤ C_sad q_uv) →
      (∀ q_uv : ℕ, 0 ≤ η_wrap_sad q_uv) →
      Tendsto η_wrap_sad atTop (𝓝 0) →
      (∀ (q_uv : ℕ) {r : ℝ},
        0 < r → r ≤ movingOctaveRadiusCap ℓ_conf M₁ →
        1 ≤ faithfulTwoLoopBetaSchedule F_sc β_cross δβ
          (movingOctaveSel ℓ_conf M₁ q_uv r) →
        ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r → ∀ x : SpacetimeN 2,
          euclidNormSq4 (x 0) ≤ δ ^ 2 →
          euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
          r ^ 8 *
            (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
              (movingOctaveSel ℓ_conf M₁ q_uv r)) ^ 2 *
            |smallFieldCondSiteCorr G_sc F_sc
                (1 / Real.sqrt
                  (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                    (movingOctaveSel ℓ_conf M₁ q_uv r)))
                (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                  (movingOctaveSel ℓ_conf M₁ q_uv r))
                (M_oct q_uv)
                (twoLoopSpacing ℓ_conf M₁ (movingOctaveSel ℓ_conf M₁ q_uv r))
                (faithfulRescaledCubeField F_sc
                  (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁)
                    (movingOctaveSel ℓ_conf M₁ q_uv r))
                  (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                    (movingOctaveSel ℓ_conf M₁ q_uv r))
                  (cube4 (M_oct q_uv)))
                2 x -
              gaussianCurvWickSiteCorr4D d_sc F_sc.c_R (simpleLieDim L)
                (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                  (movingOctaveSel ℓ_conf M₁ q_uv r))
                (M_lat q_uv r x)| ≤
            C_sad q_uv / Real.sqrt
              (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                (movingOctaveSel ℓ_conf M₁ q_uv r)) +
              η_wrap_sad q_uv) →
      ∀ (ε : ℝ), 0 < ε → ∃ q₀ : ℕ, ∀ {q_uv : ℕ}, q₀ ≤ q_uv →
        ∃ r_q : ℝ, 0 < r_q ∧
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
                    (M_oct q_uv)
                    (twoLoopSpacing ℓ_conf M₁ (movingOctaveSel ℓ_conf M₁ q_uv r))
                    (faithfulRescaledCubeField F_sc
                      (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁)
                        (movingOctaveSel ℓ_conf M₁ q_uv r))
                      (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                        (movingOctaveSel ℓ_conf M₁ q_uv r))
                      (cube4 (M_oct q_uv)))
                    2 x -
                  gaussianCurvWickSiteCorr4D d_sc F_sc.c_R (simpleLieDim L)
                    (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                      (movingOctaveSel ℓ_conf M₁ q_uv r))
                    (M_lat q_uv r x)| ≤ ε) := by
  refine ⟨fun {u_pos u_neg} h1 h2 ↦ ?_,
    fun {α} _ μ _ {Ω_B} hΩ {W Φ Φ_quad} hW_int hΦW_int hΦq_int
      {η_tail η_W η_obs B_quad} hη_t_nn hη_t_hi hη_W_nn hη_W_hi _hη_o_nn hBq_nn
      htail hW_bdd hobs_diff hBq ↦ ?_,
    fun {G_sc} _ _ _ _ _ _ _ _ {d_sc} F_sc {M R_B} _ hRM z₀ {ε} hε U hU ↦ ?_,
    ?_⟩
  · have hb1 := lgas_exp_sub_one_sub_id_le_two_sq h1
    have hb2 := lgas_exp_sub_one_sub_id_le_two_sq h2
    have hid : (1 / 2 : ℝ) * (Real.exp u_pos + Real.exp u_neg) - 1 =
        (u_pos + u_neg) / 2 +
          ((1 / 2 : ℝ) * (Real.exp u_pos - 1 - u_pos) +
            (1 / 2 : ℝ) * (Real.exp u_neg - 1 - u_neg)) := by ring
    rw [hid]
    have ha1 := abs_add_le ((u_pos + u_neg) / 2)
      ((1 / 2 : ℝ) * (Real.exp u_pos - 1 - u_pos) +
        (1 / 2 : ℝ) * (Real.exp u_neg - 1 - u_neg))
    have ha2 := abs_add_le
      ((1 / 2 : ℝ) * (Real.exp u_pos - 1 - u_pos))
      ((1 / 2 : ℝ) * (Real.exp u_neg - 1 - u_neg))
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at ha2
    linarith
  · have h1_int : Integrable (fun _ : α ↦ (1 : ℝ)) μ := integrable_const 1
    have h1Ω_int : Integrable (Ω_B.indicator (fun _ : α ↦ (1 : ℝ))) μ :=
      h1_int.indicator hΩ
    have h1Ωc_int : Integrable (Ω_Bᶜ.indicator (fun _ : α ↦ (1 : ℝ))) μ :=
      h1_int.indicator hΩ.compl
    have hp_Ωc :
        ∫ b, Ω_Bᶜ.indicator (fun _ : α ↦ (1 : ℝ)) b ∂μ = (μ Ω_Bᶜ).toReal := by
      rw [MeasureTheory.integral_indicator_const _ hΩ.compl, smul_eq_mul, mul_one]
      rfl
    have hp_sum : (∫ b, Ω_B.indicator (fun _ : α ↦ (1 : ℝ)) b ∂μ) +
        (∫ b, Ω_Bᶜ.indicator (fun _ : α ↦ (1 : ℝ)) b ∂μ) = 1 := by
      rw [← MeasureTheory.integral_add h1Ω_int h1Ωc_int]
      have hpt : ∀ a : α,
          Ω_B.indicator (fun _ : α ↦ (1 : ℝ)) a +
            Ω_Bᶜ.indicator (fun _ : α ↦ (1 : ℝ)) a = 1 :=
        fun a ↦ congr_fun (Set.indicator_self_add_compl Ω_B (fun _ ↦ (1 : ℝ))) a
      simp_rw [hpt]
      rw [MeasureTheory.integral_const, probReal_univ, one_smul]
    set p_Ω := ∫ b, Ω_B.indicator (fun _ : α ↦ (1 : ℝ)) b ∂μ
    have hp_Ω_le1 : p_Ω ≤ 1 := by
      have hnn : 0 ≤ (μ Ω_Bᶜ).toReal := ENNReal.toReal_nonneg
      linarith [hp_sum, hp_Ωc]
    have hp_Ω_ge : 1 - η_tail ≤ p_Ω := by linarith [hp_sum, hp_Ωc, htail]
    have hZ_diff : |(∫ b, Ω_B.indicator W b ∂μ) - p_Ω| ≤ η_W := by
      dsimp only [p_Ω]
      rw [← MeasureTheory.integral_sub hW_int h1Ω_int]
      have hle : ∀ b : α,
          |Ω_B.indicator W b - Ω_B.indicator (fun _ ↦ (1 : ℝ)) b| ≤
            Ω_B.indicator (fun _ ↦ η_W) b := by
        intro b
        by_cases hb : b ∈ Ω_B
        · simp [Set.indicator_of_mem hb, hW_bdd b hb]
        · simp [Set.indicator_of_notMem hb]
      calc |∫ b, (Ω_B.indicator W b - Ω_B.indicator (fun _ ↦ (1 : ℝ)) b) ∂μ|
          ≤ ∫ b, |Ω_B.indicator W b - Ω_B.indicator (fun _ ↦ (1 : ℝ)) b| ∂μ :=
            abs_integral_le_integral_abs
        _ ≤ ∫ b, Ω_B.indicator (fun _ ↦ η_W) b ∂μ :=
            MeasureTheory.integral_mono (hW_int.sub h1Ω_int).abs
              ((integrable_const η_W).indicator hΩ) hle
        _ ≤ ∫ _b, η_W ∂μ :=
            MeasureTheory.integral_mono ((integrable_const η_W).indicator hΩ)
              (integrable_const η_W) fun b ↦ by
                by_cases hb : b ∈ Ω_B <;> simp [hb, hη_W_nn]
        _ = η_W := by rw [MeasureTheory.integral_const, probReal_univ, one_smul]
    set Z_W := ∫ b, Ω_B.indicator W b ∂μ
    have hZ_half : (1 / 2 : ℝ) ≤ Z_W := by
      have hlo := (abs_le.mp hZ_diff).1
      linarith
    have hZ_pos : 0 < Z_W := lt_of_lt_of_le (by norm_num) hZ_half
    refine ⟨hZ_half, ?_⟩
    have hΦqΩ_int : Integrable (Ω_B.indicator Φ_quad) μ := hΦq_int.indicator hΩ
    have hΦqΩc_int : Integrable (Ω_Bᶜ.indicator Φ_quad) μ := hΦq_int.indicator hΩ.compl
    have hΦqW_int : Integrable (Ω_B.indicator (fun b ↦ Φ_quad b * W b)) μ := by
      have hprod_bdd : ∀ b : α,
          ‖Ω_B.indicator (fun x ↦ Φ_quad x * W x) b‖ ≤ B_quad * (1 + η_W) := by
        intro b
        by_cases hb : b ∈ Ω_B
        · rw [Set.indicator_of_mem hb, Real.norm_eq_abs, abs_mul]
          have hWb : |W b| ≤ 1 + η_W := by
            have ht := abs_add_le (W b - 1) 1
            rw [sub_add_cancel, abs_one] at ht
            linarith [hW_bdd b hb]
          exact mul_le_mul (hBq b) hWb (abs_nonneg _) hBq_nn
        · rw [Set.indicator_of_notMem hb, norm_zero]
          positivity
      have hm_qW : AEStronglyMeasurable
          (Ω_B.indicator (fun x ↦ Φ_quad x * W x)) μ := by
        refine (hΦq_int.aestronglyMeasurable.mul
          hW_int.aestronglyMeasurable).congr (Eventually.of_forall fun x ↦ ?_)
        by_cases hx : x ∈ Ω_B <;> simp [hx]
      exact Integrable.of_bound hm_qW (B_quad * (1 + η_W)) (Eventually.of_forall hprod_bdd)
    set N_Φ := ∫ b, Ω_B.indicator (fun x ↦ Φ x * W x) b ∂μ
    set N_qW := ∫ b, Ω_B.indicator (fun x ↦ Φ_quad x * W x) b ∂μ
    set N_q := ∫ b, Ω_B.indicator Φ_quad b ∂μ
    have hN_obs : |N_Φ - N_qW| ≤ η_obs * Z_W := by
      dsimp only [N_Φ, N_qW, Z_W]
      rw [← MeasureTheory.integral_sub hΦW_int hΦqW_int]
      have hW_nn_on : ∀ b ∈ Ω_B, 0 ≤ W b := by
        intro b hb
        have hlo := (abs_le.mp (hW_bdd b hb)).1
        linarith
      have hle : ∀ b : α,
          |Ω_B.indicator (fun x ↦ Φ x * W x) b -
              Ω_B.indicator (fun x ↦ Φ_quad x * W x) b| ≤
            η_obs * Ω_B.indicator W b := by
        intro b
        by_cases hb : b ∈ Ω_B
        · simp only [Set.indicator_of_mem hb]
          rw [← sub_mul, abs_mul, abs_of_nonneg (hW_nn_on b hb)]
          exact mul_le_mul_of_nonneg_right (hobs_diff b hb) (hW_nn_on b hb)
        · simp [Set.indicator_of_notMem hb]
      calc |∫ b, (Ω_B.indicator (fun x ↦ Φ x * W x) b -
              Ω_B.indicator (fun x ↦ Φ_quad x * W x) b) ∂μ|
          ≤ ∫ b, |Ω_B.indicator (fun x ↦ Φ x * W x) b -
              Ω_B.indicator (fun x ↦ Φ_quad x * W x) b| ∂μ :=
            abs_integral_le_integral_abs
        _ ≤ ∫ b, η_obs * Ω_B.indicator W b ∂μ :=
            MeasureTheory.integral_mono (hΦW_int.sub hΦqW_int).abs
              (hW_int.const_mul η_obs) hle
        _ = η_obs * ∫ b, Ω_B.indicator W b ∂μ := MeasureTheory.integral_const_mul _ _
    have hN_W : |N_qW - N_q| ≤ B_quad * η_W := by
      dsimp only [N_qW, N_q]
      rw [← MeasureTheory.integral_sub hΦqW_int hΦqΩ_int]
      have hle : ∀ b : α,
          |Ω_B.indicator (fun x ↦ Φ_quad x * W x) b - Ω_B.indicator Φ_quad b| ≤
            B_quad * η_W := by
        intro b
        by_cases hb : b ∈ Ω_B
        · simp only [Set.indicator_of_mem hb]
          have hrew : Φ_quad b * W b - Φ_quad b = Φ_quad b * (W b - 1) := by ring
          rw [hrew, abs_mul]
          exact mul_le_mul (hBq b) (hW_bdd b hb) (abs_nonneg _) hBq_nn
        · simp only [Set.indicator_of_notMem hb, sub_zero, abs_zero]
          positivity
      calc |∫ b, (Ω_B.indicator (fun x ↦ Φ_quad x * W x) b - Ω_B.indicator Φ_quad b) ∂μ|
          ≤ ∫ b, |Ω_B.indicator (fun x ↦ Φ_quad x * W x) b -
              Ω_B.indicator Φ_quad b| ∂μ :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _b, B_quad * η_W ∂μ :=
            MeasureTheory.integral_mono (hΦqW_int.sub hΦqΩ_int).abs
              (integrable_const (B_quad * η_W)) hle
        _ = B_quad * η_W := by rw [MeasureTheory.integral_const, probReal_univ, one_smul]
    have hN_q_abs : |N_q| ≤ B_quad := by
      dsimp only [N_q]
      calc |∫ b, Ω_B.indicator Φ_quad b ∂μ|
          ≤ ∫ b, |Ω_B.indicator Φ_quad b| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ _b, B_quad ∂μ :=
            MeasureTheory.integral_mono hΦqΩ_int.abs (integrable_const B_quad) fun b ↦ by
              by_cases hb : b ∈ Ω_B <;> simp [hb, hBq b, hBq_nn]
        _ = B_quad := by rw [MeasureTheory.integral_const, probReal_univ, one_smul]
    have hN_tail : |N_q - ∫ b, Φ_quad b ∂μ| ≤ B_quad * η_tail := by
      have hsp_q : ∫ b, Φ_quad b ∂μ = N_q + ∫ b, Ω_Bᶜ.indicator Φ_quad b ∂μ := by
        dsimp only [N_q]
        rw [← MeasureTheory.integral_add hΦqΩ_int hΦqΩc_int]
        have hpt : ∀ a : α,
            Ω_B.indicator Φ_quad a + Ω_Bᶜ.indicator Φ_quad a = Φ_quad a :=
          fun a ↦ congr_fun (Set.indicator_self_add_compl Ω_B Φ_quad) a
        simp_rw [hpt]
      have hsub_eq :
          N_q - ∫ b, Φ_quad b ∂μ = -(∫ b, Ω_Bᶜ.indicator Φ_quad b ∂μ) := by
        linarith
      rw [hsub_eq, abs_neg]
      calc |∫ b, Ω_Bᶜ.indicator Φ_quad b ∂μ|
          ≤ ∫ b, |Ω_Bᶜ.indicator Φ_quad b| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ b, B_quad * Ω_Bᶜ.indicator (fun _ ↦ (1 : ℝ)) b ∂μ :=
            MeasureTheory.integral_mono hΦqΩc_int.abs (h1Ωc_int.const_mul B_quad) fun b ↦ by
              by_cases hb : b ∈ Ω_Bᶜ
              · simp [Set.indicator_of_mem hb, hBq b]
              · simp [Set.indicator_of_notMem hb]
        _ = B_quad * (μ Ω_Bᶜ).toReal := by
            rw [MeasureTheory.integral_const_mul, hp_Ωc]
        _ ≤ B_quad * η_tail := mul_le_mul_of_nonneg_left htail hBq_nn
    have hZ_sub1 : |Z_W - 1| ≤ η_W + η_tail := by
      have ht := abs_add_le (Z_W - p_Ω) (p_Ω - 1)
      rw [sub_add_sub_cancel] at ht
      have hp1 : |p_Ω - 1| ≤ η_tail := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
    have hrat_q : |N_qW / Z_W - N_q| ≤ 4 * B_quad * η_W + 2 * B_quad * η_tail := by
      have hrew : N_qW / Z_W - N_q = ((N_qW - N_q) - N_q * (Z_W - 1)) / Z_W := by
        field_simp [hZ_pos.ne']; ring
      rw [hrew, abs_div, abs_of_pos hZ_pos, div_le_iff₀ hZ_pos]
      have ht := abs_sub (N_qW - N_q) (N_q * (Z_W - 1))
      rw [abs_mul] at ht
      have hm : |N_q| * |Z_W - 1| ≤ B_quad * (η_W + η_tail) :=
        mul_le_mul hN_q_abs hZ_sub1 (abs_nonneg _) hBq_nn
      have hnum : |N_qW - N_q - N_q * (Z_W - 1)| ≤ 2 * B_quad * η_W + B_quad * η_tail := by
        linarith
      have h2Z : 1 ≤ 2 * Z_W := by linarith
      have hrhs_ge : 2 * B_quad * η_W + B_quad * η_tail ≤
          (4 * B_quad * η_W + 2 * B_quad * η_tail) * Z_W := by
        have hnn : 0 ≤ 2 * B_quad * η_W + B_quad * η_tail := by positivity
        nlinarith
      exact hnum.trans hrhs_ge
    have hrat_obs : |N_Φ / Z_W - N_qW / Z_W| ≤ η_obs := by
      rw [← sub_div, abs_div, abs_of_pos hZ_pos, div_le_iff₀ hZ_pos]
      exact hN_obs
    have htel : N_Φ / Z_W - ∫ b, Φ_quad b ∂μ =
        (N_Φ / Z_W - N_qW / Z_W) + ((N_qW / Z_W - N_q) + (N_q - ∫ b, Φ_quad b ∂μ)) := by
      ring
    rw [htel]
    have ha1 := abs_add_le (N_Φ / Z_W - N_qW / Z_W)
      ((N_qW / Z_W - N_q) + (N_q - ∫ b, Φ_quad b ∂μ))
    have ha2 := abs_add_le (N_qW / Z_W - N_q) (N_q - ∫ b, Φ_quad b ∂μ)
    have hBt_nn : 0 ≤ B_quad * η_tail := mul_nonneg hBq_nn hη_t_nn
    linarith
  · obtain ⟨htree, hbd⟩ :=
      (ymExpect4D_and_smallField_axialGauge_ball_enclosure F_sc z₀).2.2.2 hRM hε U hU
    exact ⟨htree, hbd,
      (treeFixed_linPlaqCurl_coercive_and_zero_kernel hRM z₀
        (fun e ↦ F_sc.rep.ρ (boxAxialGauge4D U z₀ e) - 1) htree).2.1⟩
  · intro G_sc G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ d_sc F_sc L ℓ_conf hℓ M₁ _
      β_cross hβc δβ B_δ hB_nn hδ_lo hδ_abs M_oct _ M_lat C_sad η_wrap_sad
      hCsad_nn _hwrap_nn hwrap_zero hsaddle_sqrt ε hε
    have hM₁_pos : 0 < M₁ := Nat.pos_of_ne_zero (NeZero.ne M₁)
    set c₁ := faithfulOneLoopSlope F_sc
    have hc₁_pos : 0 < c₁ :=
      (movingOctaveSel_twoLoopBeta_squeeze_and_tendsto
        F_sc hℓ hM₁_pos 0 hβc hB_nn hδ_lo hδ_abs).1
    let K_mult : ℝ := (2 / c₁) ^ 2
    have hK_pos : 0 < K_mult := by dsimp only [K_mult]; positivity
    have hwrap_sc : Tendsto (fun q : ℕ ↦ K_mult * η_wrap_sad q) atTop (𝓝 0) := by
      simpa using hwrap_zero.const_mul K_mult
    obtain ⟨q₀, hq₀⟩ := Filter.eventually_atTop.mp
      (hwrap_sc.eventually (gt_mem_nhds (half_pos hε)))
    refine ⟨q₀, fun {q_uv} hq_ge ↦ ?_⟩
    have hwrap_lt : K_mult * η_wrap_sad q_uv < ε / 2 := hq₀ q_uv hq_ge
    have h2l := movingOctaveSel_twoLoopBeta_squeeze_and_tendsto
      F_sc hℓ hM₁_pos q_uv hβc hB_nn hδ_lo hδ_abs
    obtain ⟨r_rat, hr_rat_pos, hr_rat_spec⟩ :=
      Metric.tendsto_nhdsWithin_nhds.mp h2l.2.2.2.2.1 (1 / 2) (by norm_num)
    let B_req : ℝ := max 1 ((2 * K_mult * C_sad q_uv / ε + 1) ^ 2)
    have hB1 : 1 ≤ B_req := le_max_left _ _
    let L_req : ℝ := 2 * B_req / c₁ + 1
    have hL_pos : 0 < L_req := by dsimp only [L_req]; positivity
    have hcap_pos : 0 < movingOctaveRadiusCap ℓ_conf M₁ :=
      lt_min (by norm_num) (div_pos hℓ (by positivity))
    let r_q : ℝ :=
      min (min (movingOctaveRadiusCap ℓ_conf M₁) (r_rat / 2)) (Real.exp (-L_req) / 2)
    have hr_q_pos : 0 < r_q :=
      lt_min (lt_min hcap_pos (half_pos hr_rat_pos)) (half_pos (Real.exp_pos _))
    refine ⟨r_q, hr_q_pos, fun r hr_pos hr_le {δ} hδ h4δ x hx0 hx1 ↦ ?_⟩
    have hr_cap : r ≤ movingOctaveRadiusCap ℓ_conf M₁ :=
      le_trans hr_le (le_trans (min_le_left _ _) (min_le_left _ _))
    have hr_dist : dist r 0 < r_rat := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos]
      have hle2 : r ≤ r_rat / 2 :=
        le_trans hr_le (le_trans (min_le_left _ _) (min_le_right _ _))
      linarith
    have hr_lt_exp : r < Real.exp (-L_req) := by
      have h1 : r ≤ Real.exp (-L_req) / 2 := le_trans hr_le (min_le_right _ _)
      linarith [Real.exp_pos (-L_req)]
    have hinv_gt : Real.exp L_req < 1 / r := by
      rw [Real.exp_neg] at hr_lt_exp
      have h1 := one_div_lt_one_div_of_lt hr_pos hr_lt_exp
      conv at h1 => lhs; rw [one_div, inv_inv]
      exact h1
    have hLr_gt : L_req < Real.log (1 / r) := by
      have h := Real.log_lt_log (Real.exp_pos L_req) hinv_gt
      rwa [Real.log_exp] at h
    have hLr_pos : 0 < Real.log (1 / r) := lt_trans hL_pos hLr_gt
    set s₁ := movingOctaveSel ℓ_conf M₁ q_uv r
    set β₁ := faithfulTwoLoopBetaSchedule F_sc β_cross δβ s₁
    have hrat_half : |β₁ / (c₁ * Real.log (1 / r)) - 1| < 1 / 2 := by
      have h := hr_rat_spec hr_pos hr_dist
      rwa [Real.dist_eq] at h
    have hrat_lo : 1 / 2 ≤ β₁ / (c₁ * Real.log (1 / r)) := by
      linarith [(abs_lt.mp hrat_half).1]
    have hcL_pos : 0 < c₁ * Real.log (1 / r) := mul_pos hc₁_pos hLr_pos
    have hβ₁_lo_L : (c₁ / 2) * Real.log (1 / r) ≤ β₁ := by
      have hm := mul_le_mul_of_nonneg_right hrat_lo hcL_pos.le
      rw [div_mul_cancel₀ _ hcL_pos.ne'] at hm
      linarith
    have hβ₁_ge_B : B_req ≤ β₁ := by
      have hm : (c₁ / 2) * L_req < (c₁ / 2) * Real.log (1 / r) :=
        mul_lt_mul_of_pos_left hLr_gt (half_pos hc₁_pos)
      have heq : (c₁ / 2) * L_req = B_req + c₁ / 2 := by
        dsimp only [L_req]; field_simp [hc₁_pos.ne']
      linarith
    have hβ₁_ge1 : 1 ≤ β₁ := le_trans hB1 hβ₁_ge_B
    have hβ₁_pos : 0 < β₁ := lt_of_lt_of_le one_pos hβ₁_ge1
    have hsq_pos : 0 < Real.sqrt β₁ := Real.sqrt_pos.mpr hβ₁_pos
    have hLr_le_β : Real.log (1 / r) ≤ (2 / c₁) * β₁ := by
      have hm := mul_le_mul_of_nonneg_left hβ₁_lo_L (by positivity : 0 ≤ 2 / c₁)
      have hid : (2 / c₁) * ((c₁ / 2) * Real.log (1 / r)) = Real.log (1 / r) := by
        field_simp [hc₁_pos.ne']
      rwa [hid] at hm
    have hLr2_le : (Real.log (1 / r)) ^ 2 ≤ K_mult * β₁ ^ 2 := by
      calc (Real.log (1 / r)) ^ 2 ≤ ((2 / c₁) * β₁) ^ 2 :=
            pow_le_pow_left₀ hLr_pos.le hLr_le_β 2
        _ = K_mult * β₁ ^ 2 := by dsimp only [K_mult]; ring
    have hsad := hsaddle_sqrt q_uv hr_pos hr_cap hβ₁_ge1 hδ h4δ x hx0 hx1
    set D_corr := |smallFieldCondSiteCorr G_sc F_sc (1 / Real.sqrt β₁) β₁ (M_oct q_uv)
        (twoLoopSpacing ℓ_conf M₁ s₁)
        (faithfulRescaledCubeField F_sc
          (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) s₁) β₁
          (cube4 (M_oct q_uv))) 2 x -
      gaussianCurvWickSiteCorr4D d_sc F_sc.c_R (simpleLieDim L) β₁ (M_lat q_uv r x)|
    have hD_nn : 0 ≤ D_corr := abs_nonneg _
    have h1 : r ^ 8 * (Real.log (1 / r)) ^ 2 * D_corr ≤
        K_mult * (r ^ 8 * β₁ ^ 2 * D_corr) := by
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hLr2_le (by positivity : 0 ≤ r ^ 8))
        hD_nn
      linarith
    have h2 : K_mult * (r ^ 8 * β₁ ^ 2 * D_corr) ≤
        K_mult * (C_sad q_uv / Real.sqrt β₁) + K_mult * η_wrap_sad q_uv := by
      have hm := mul_le_mul_of_nonneg_left hsad hK_pos.le
      linarith
    have hsq_ge : 2 * K_mult * C_sad q_uv / ε + 1 ≤ Real.sqrt β₁ := by
      have hb2 : (2 * K_mult * C_sad q_uv / ε + 1) ^ 2 ≤ β₁ :=
        le_trans (le_max_right _ _) hβ₁_ge_B
      have hr1 := Real.sqrt_le_sqrt hb2
      have hnn : 0 ≤ 2 * K_mult * C_sad q_uv / ε + 1 := by
        have hCs := hCsad_nn q_uv; positivity
      rwa [Real.sqrt_sq hnn] at hr1
    have h3 : K_mult * (C_sad q_uv / Real.sqrt β₁) ≤ ε / 2 := by
      rw [← mul_div_assoc, div_le_iff₀ hsq_pos]
      have hm := mul_le_mul_of_nonneg_right hsq_ge (half_pos hε).le
      have halg : (2 * K_mult * C_sad q_uv / ε + 1) * (ε / 2) =
          K_mult * C_sad q_uv + ε / 2 := by
        field_simp [hε.ne']
      linarith [hm, halg]
    linarith [h1, h2, h3, hwrap_lt]

/-!
## Section 3 (`LGAS3`): Concrete Octave Correlator Chains & Master `FOSC` Weld along
`lgasPaddedOctaveSide M₁ q_uv := fixedOctaveSide M₁ (2 * q_uv)`
-/

/-- Simultaneously UV-refining and IR-expanding intermediate torus side
    `fixedOctaveSide M₁ (2 * q_uv) = 8 * 4 ^ q_uv * M₁`. -/
def lgasPaddedOctaveSide (M₁ q_uv : ℕ) : ℕ :=
  fixedOctaveSide M₁ (2 * q_uv)

/-- Automatic `NeZero` instance for `lgasPaddedOctaveSide M₁ q_uv` whenever `[NeZero M₁]`. -/
instance instNeZeroLgasPaddedOctaveSide (M₁ q_uv : ℕ) [NeZero M₁] :
    NeZero (lgasPaddedOctaveSide M₁ q_uv) := by
  unfold lgasPaddedOctaveSide
  infer_instance

/-- Number of dyadic IR coarse-blocking steps `K m + s₁ - (2 * q_uv + 2)` from
    `cube4 (lgasPaddedOctaveSide M₁ q_uv)` to `cube4 (uvCoarseSide M₁ K s₁ m)`. -/
def lgasPaddedIrSteps (K : ℕ → ℕ) (s₁ q_uv m : ℕ) : ℕ :=
  irOctaveSteps K s₁ (2 * q_uv) m

/-- Concrete IR volume-doubling Wilson `siteCorr` sequence on
    `scaleBox4D k (cube4 (lgasPaddedOctaveSide M₁ q_uv))` at fixed spacing `a_{s₁}` and coupling
    `β_{s₁}` (eliminating free `C_oct` per `§9CA.1` & `§9CJ.7`). -/
def lgasIrVolumeOctaveCorr
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁]
    (β_cross : ℝ) (δβ : ℕ → ℝ) (s₁ q_uv k : ℕ) (x : SpacetimeN 2) : ℝ :=
  siteCorr F_sc.wilsonPlaq
    (faithfulTwoLoopBetaSchedule F_sc β_cross δβ s₁)
    (scaleBox4D k (cube4 (lgasPaddedOctaveSide M₁ q_uv)))
    (twoLoopSpacing ℓ_conf M₁ s₁)
    (faithfulRescaledCubeField F_sc
      (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) s₁)
      (faithfulTwoLoopBetaSchedule F_sc β_cross δβ s₁)
      (scaleBox4D k (cube4 (lgasPaddedOctaveSide M₁ q_uv)))) 2 x

/-- Concrete RG step-refinement Wilson `siteCorr` sequence on
    `scaleBox4D j (cube4 (uvCoarseSide M₁ K s₁ m))` along rungs `s₁ + j` at fixed physical box
    volume (eliminating free `C_oct` and `aSeq` per `§9CA.1` & `§9CJ.7`). -/
def lgasRgStepOctaveCorr
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ)
    (β_cross : ℝ) (δβ : ℕ → ℝ) (s₁ m j : ℕ) (x : SpacetimeN 2) : ℝ :=
  siteCorr F_sc.wilsonPlaq
    (faithfulTwoLoopBetaSchedule F_sc β_cross δβ (s₁ + j))
    (scaleBox4D j (cube4 (uvCoarseSide M₁ K s₁ m)))
    (twoLoopSpacing ℓ_conf M₁ (s₁ + j))
    (faithfulRescaledCubeField F_sc
      (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) (s₁ + j))
      (faithfulTwoLoopBetaSchedule F_sc β_cross δβ (s₁ + j))
      (scaleBox4D j (cube4 (uvCoarseSide M₁ K s₁ m)))) 2 x

private lemma lgas_siteCorr_rescaled_congr_box
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (Z β a : ℝ) {N₁ N₂ : Fin 4 → ℕ}
    [i₁ : ∀ μ, NeZero (N₁ μ)] [i₂ : ∀ μ, NeZero (N₂ μ)]
    (hN : N₁ = N₂) (x : SpacetimeN 2) :
    siteCorr F_sc.wilsonPlaq β N₁ a (faithfulRescaledCubeField F_sc Z β N₁) 2 x =
      siteCorr F_sc.wilsonPlaq β N₂ a (faithfulRescaledCubeField F_sc Z β N₂) 2 x := by
  subst hN
  have hi : i₁ = i₂ := funext fun μ ↦ Subsingleton.elim (i₁ μ) (i₂ μ)
  subst hi
  rfl

/-- **`LGAS3a` (`lgasPaddedOctave_truncation_and_ir_telescoping`):**
    1. Exact dyadic factorization & concrete correlator endpoint bridges (`0` open hypotheses):
       - `lgasIrVolumeOctaveCorr ... 0 x = siteCorr ... (cube4 (lgasPaddedOctaveSide M₁ q_uv))`,
       - for `2 * q_uv + 2 ≤ K m + s₁`, `lgasIrVolumeOctaveCorr ... (lgasPaddedIrSteps ...) x =
         lgasRgStepOctaveCorr ... 0 x`,
       - for `s₁ ≤ m`, `lgasRgStepOctaveCorr ... (m - s₁) x =
         iterCoarseSiteCorr G_sc F_sc.wilsonPlaq (fun _ ↦ 0) ... 2 x`.
    2. General `r`-independent even-side `FOSC` truncation (`§9CJ.8`, `0` open hypotheses) for any
       `M_even = 2 * n_even` (`[NeZero M_even]`), specialized to `lgasPaddedOctaveSide M₁ q_uv`.
    3. Geometric `1 < γ_ir` step telescoping across `T : ℕ` octaves (`0` open hypotheses). -/
theorem lgasPaddedOctave_truncation_and_ir_telescoping
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    (K : ℕ → ℕ)
    {β_cross : ℝ} (hβc : 2 * faithfulOneLoopSlope F_sc ≤ β_cross)
    {δβ : ℕ → ℝ} {B_δ : ℝ} (hB_nn : 0 ≤ B_δ)
    (hδ_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ m)
    (hδ_abs : ∀ m : ℕ, |δβ m| ≤ B_δ) :
    (∀ {s₁ q_uv m : ℕ}, 2 * q_uv + 2 ≤ K m + s₁ →
      scaleBox4D (lgasPaddedIrSteps K s₁ q_uv m) (cube4 (lgasPaddedOctaveSide M₁ q_uv)) =
        cube4 (uvCoarseSide M₁ K s₁ m) ∧
      ∀ x : SpacetimeN 2,
        lgasIrVolumeOctaveCorr F_sc ℓ_conf M₁ β_cross δβ s₁ q_uv 0 x =
          siteCorr F_sc.wilsonPlaq
            (faithfulTwoLoopBetaSchedule F_sc β_cross δβ s₁)
            (cube4 (lgasPaddedOctaveSide M₁ q_uv))
            (twoLoopSpacing ℓ_conf M₁ s₁)
            (faithfulRescaledCubeField F_sc
              (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) s₁)
              (faithfulTwoLoopBetaSchedule F_sc β_cross δβ s₁)
              (cube4 (lgasPaddedOctaveSide M₁ q_uv))) 2 x ∧
        lgasIrVolumeOctaveCorr F_sc ℓ_conf M₁ β_cross δβ s₁ q_uv
            (lgasPaddedIrSteps K s₁ q_uv m) x =
          lgasRgStepOctaveCorr F_sc ℓ_conf M₁ K β_cross δβ s₁ m 0 x ∧
        (s₁ ≤ m →
          lgasRgStepOctaveCorr F_sc ℓ_conf M₁ K β_cross δβ s₁ m (m - s₁) x =
            iterCoarseSiteCorr G_sc F_sc.wilsonPlaq (fun _ ↦ 0)
              (faithfulTwoLoopBetaSchedule F_sc β_cross δβ m)
              (cube4 (uvCoarseSide M₁ K s₁ m))
              (m - s₁)
              (twoLoopSpacing ℓ_conf M₁ m)
              (faithfulRescaledCubeField F_sc
                (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
                (faithfulTwoLoopBetaSchedule F_sc β_cross δβ m)
                (scaleBox4D (m - s₁) (cube4 (uvCoarseSide M₁ K s₁ m)))) 2 x)) ∧
    (∀ {M_even n_even : ℕ} [NeZero M_even], M_even = 2 * n_even →
      ∀ (q_uv : ℕ) (ε : ℝ), 0 < ε → ∃ r_trunc : ℝ, 0 < r_trunc ∧
        ∀ (r : ℝ), 0 < r → r ≤ r_trunc →
          ∀ x : SpacetimeN 2,
            r ^ 8 * (Real.log (1 / r)) ^ 2 *
              |siteCorr F_sc.wilsonPlaq
                  (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                    (movingOctaveSel ℓ_conf M₁ q_uv r))
                  (cube4 M_even)
                  (twoLoopSpacing ℓ_conf M₁ (movingOctaveSel ℓ_conf M₁ q_uv r))
                  (faithfulRescaledCubeField F_sc
                    (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁)
                      (movingOctaveSel ℓ_conf M₁ q_uv r))
                    (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                      (movingOctaveSel ℓ_conf M₁ q_uv r))
                    (cube4 M_even))
                  2 x -
                smallFieldCondSiteCorr G_sc F_sc
                  (1 / Real.sqrt
                    (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                      (movingOctaveSel ℓ_conf M₁ q_uv r)))
                  (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                    (movingOctaveSel ℓ_conf M₁ q_uv r))
                  M_even
                  (twoLoopSpacing ℓ_conf M₁ (movingOctaveSel ℓ_conf M₁ q_uv r))
                  (faithfulRescaledCubeField F_sc
                    (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁)
                      (movingOctaveSel ℓ_conf M₁ q_uv r))
                    (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                      (movingOctaveSel ℓ_conf M₁ q_uv r))
                    (cube4 M_even))
                  2 x| ≤ ε) ∧
    (∀ (q_uv : ℕ) (ε : ℝ), 0 < ε → ∃ r_trunc : ℝ, 0 < r_trunc ∧
      ∀ (r : ℝ), 0 < r → r ≤ r_trunc →
        ∀ x : SpacetimeN 2,
          r ^ 8 * (Real.log (1 / r)) ^ 2 *
            |siteCorr F_sc.wilsonPlaq
                (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                  (movingOctaveSel ℓ_conf M₁ q_uv r))
                (cube4 (lgasPaddedOctaveSide M₁ q_uv))
                (twoLoopSpacing ℓ_conf M₁ (movingOctaveSel ℓ_conf M₁ q_uv r))
                (faithfulRescaledCubeField F_sc
                  (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁)
                    (movingOctaveSel ℓ_conf M₁ q_uv r))
                  (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                    (movingOctaveSel ℓ_conf M₁ q_uv r))
                  (cube4 (lgasPaddedOctaveSide M₁ q_uv)))
                2 x -
              smallFieldCondSiteCorr G_sc F_sc
                (1 / Real.sqrt
                  (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                    (movingOctaveSel ℓ_conf M₁ q_uv r)))
                (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                  (movingOctaveSel ℓ_conf M₁ q_uv r))
                (lgasPaddedOctaveSide M₁ q_uv)
                (twoLoopSpacing ℓ_conf M₁ (movingOctaveSel ℓ_conf M₁ q_uv r))
                (faithfulRescaledCubeField F_sc
                  (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁)
                    (movingOctaveSel ℓ_conf M₁ q_uv r))
                  (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                    (movingOctaveSel ℓ_conf M₁ q_uv r))
                  (cube4 (lgasPaddedOctaveSide M₁ q_uv)))
                2 x| ≤ ε) ∧
    (∀ (f : ℕ → ℝ) {C_step γ_ir : ℝ}, 0 ≤ C_step → 1 < γ_ir →
      (∀ k : ℕ, |f (k + 1) - f k| ≤ C_step / γ_ir ^ k) →
      ∀ T : ℕ, |f T - f 0| ≤ C_step * γ_ir / (γ_ir - 1)) := by
  have hM₁_pos : 0 < M₁ := Nat.pos_of_ne_zero (NeZero.ne M₁)
  have htrunc_even : ∀ {M_even n_even : ℕ} [NeZero M_even], M_even = 2 * n_even →
      ∀ (q_uv : ℕ) (ε : ℝ), 0 < ε → ∃ r_trunc : ℝ, 0 < r_trunc ∧
        ∀ (r : ℝ), 0 < r → r ≤ r_trunc →
          ∀ x : SpacetimeN 2,
            r ^ 8 * (Real.log (1 / r)) ^ 2 *
              |siteCorr F_sc.wilsonPlaq
                  (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                    (movingOctaveSel ℓ_conf M₁ q_uv r))
                  (cube4 M_even)
                  (twoLoopSpacing ℓ_conf M₁ (movingOctaveSel ℓ_conf M₁ q_uv r))
                  (faithfulRescaledCubeField F_sc
                    (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁)
                      (movingOctaveSel ℓ_conf M₁ q_uv r))
                    (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                      (movingOctaveSel ℓ_conf M₁ q_uv r))
                    (cube4 M_even))
                  2 x -
                smallFieldCondSiteCorr G_sc F_sc
                  (1 / Real.sqrt
                    (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                      (movingOctaveSel ℓ_conf M₁ q_uv r)))
                  (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                    (movingOctaveSel ℓ_conf M₁ q_uv r))
                  M_even
                  (twoLoopSpacing ℓ_conf M₁ (movingOctaveSel ℓ_conf M₁ q_uv r))
                  (faithfulRescaledCubeField F_sc
                    (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁)
                      (movingOctaveSel ℓ_conf M₁ q_uv r))
                    (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                      (movingOctaveSel ℓ_conf M₁ q_uv r))
                    (cube4 M_even))
                  2 x| ≤ ε := by
    intro M_pad n_even _ hM_even q_uv ε hε
    have hcR_pos : 0 < F_sc.c_R := F_sc.hc_R_pos
    set c₁ := faithfulOneLoopSlope F_sc
    set β_sc := faithfulTwoLoopBetaSchedule F_sc β_cross δβ
    have h2l := movingOctaveSel_twoLoopBeta_squeeze_and_tendsto F_sc hℓ hM₁_pos q_uv
      hβc hB_nn hδ_lo hδ_abs
    have hc₁_pos : 0 < c₁ := h2l.1
    obtain ⟨r_rat, hr_rat_pos, hr_rat_spec⟩ :=
      Metric.tendsto_nhdsWithin_nhds.mp h2l.2.2.2.2.1 (1 / 2) (by norm_num)
    let N_exp : ℕ := 2 + 16 * d_sc ^ 2
    let C_tail : ℝ := 6 * (M_pad : ℝ) ^ 4 * carrierRateConst d_sc *
      (((2 * N_exp : ℕ) : ℝ) + 1) ^ (2 * N_exp + 1)
    let C_res : ℝ := 16 * F_sc.c_R⁻¹ ^ 2 * (2 * (2 : ℝ) ^ q_uv) ^ 8 * (2 / c₁) ^ 2
    have hC_tail_pos : 0 < C_tail := by
      dsimp only [C_tail]
      have hM_pos : (0 : ℝ) < (M_pad : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M_pad))
      have hd_pos : (0 : ℝ) < (d_sc : ℝ) :=
        Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_two F_sc.two_le_dim)
      unfold carrierRateConst
      positivity
    have hC_res_pos : 0 < C_res := by dsimp only [C_res]; positivity
    let B_req : ℝ := max 1 (max ((2 * C_tail + 1) ^ 2) ((C_res * C_tail / ε + 1) ^ 2))
    have hB_ge1 : 1 ≤ B_req := le_max_left _ _
    let L_req : ℝ := 2 * B_req / c₁ + 1
    have hL_pos : 0 < L_req := by dsimp only [L_req]; positivity
    let r_trunc : ℝ :=
      min (min (movingOctaveRadiusCap ℓ_conf M₁) (r_rat / 2)) (Real.exp (-L_req) / 2)
    have hr_trunc_pos : 0 < r_trunc :=
      lt_min (lt_min (lt_min (by norm_num) (div_pos hℓ (by positivity))) (half_pos hr_rat_pos))
        (half_pos (Real.exp_pos _))
    refine ⟨r_trunc, hr_trunc_pos, fun r hr_pos hr_le x ↦ ?_⟩
    have hr_cap : r ≤ movingOctaveRadiusCap ℓ_conf M₁ :=
      le_trans hr_le (le_trans (min_le_left _ _) (min_le_left _ _))
    have hr_dist : dist r 0 < r_rat := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos]
      have h1 : r ≤ r_rat / 2 := le_trans hr_le (le_trans (min_le_left _ _) (min_le_right _ _))
      linarith
    have hr_lt_exp : r < Real.exp (-L_req) := by
      have h1 : r ≤ Real.exp (-L_req) / 2 := le_trans hr_le (min_le_right _ _)
      linarith [Real.exp_pos (-L_req)]
    have hinv_gt : Real.exp L_req < 1 / r := by
      rw [Real.exp_neg] at hr_lt_exp
      have h1 := one_div_lt_one_div_of_lt hr_pos hr_lt_exp
      conv at h1 => lhs; rw [one_div, inv_inv]
      exact h1
    have hLr_gt : L_req < Real.log (1 / r) := by
      have h := Real.log_lt_log (Real.exp_pos L_req) hinv_gt
      rwa [Real.log_exp] at h
    have hLr_pos : 0 < Real.log (1 / r) := lt_trans hL_pos hLr_gt
    set s₁ := movingOctaveSel ℓ_conf M₁ q_uv r
    set a₁ := twoLoopSpacing ℓ_conf M₁ s₁
    set β₁ := β_sc s₁
    have hrat_half : |β₁ / (c₁ * Real.log (1 / r)) - 1| < 1 / 2 := by
      have h := hr_rat_spec hr_pos hr_dist
      rwa [Real.dist_eq] at h
    have hrat_lo : 1 / 2 ≤ β₁ / (c₁ * Real.log (1 / r)) := by
      linarith [(abs_lt.mp hrat_half).1]
    have hcL_pos : 0 < c₁ * Real.log (1 / r) := mul_pos hc₁_pos hLr_pos
    have hβ₁_lo_L : (c₁ / 2) * Real.log (1 / r) ≤ β₁ := by
      have hm := mul_le_mul_of_nonneg_right hrat_lo hcL_pos.le
      rw [div_mul_cancel₀ _ hcL_pos.ne'] at hm
      linarith
    have hβ₁_ge_B : B_req ≤ β₁ := by
      have hm : (c₁ / 2) * L_req < (c₁ / 2) * Real.log (1 / r) :=
        mul_lt_mul_of_pos_left hLr_gt (half_pos hc₁_pos)
      have heq : (c₁ / 2) * L_req = B_req + c₁ / 2 := by
        dsimp only [L_req]; field_simp [hc₁_pos.ne']
      linarith
    have hβ₁_ge1 : 1 ≤ β₁ := le_trans hB_ge1 hβ₁_ge_B
    have hβ₁_pos : 0 < β₁ := lt_of_lt_of_le one_pos hβ₁_ge1
    have hsq_pos : 0 < Real.sqrt β₁ := Real.sqrt_pos.mpr hβ₁_pos
    have htail := ((globalPlaqSmallFieldEvent_open_gaugeInv_and_tail_evenBox F_sc).2.1
      hM_even hβ₁_ge1 (1 / Real.sqrt β₁)).1
    have hmul_sq : β₁ * (1 / Real.sqrt β₁) = Real.sqrt β₁ := by
      calc β₁ * (1 / Real.sqrt β₁)
          = (Real.sqrt β₁ * Real.sqrt β₁) / Real.sqrt β₁ := by
            rw [Real.mul_self_sqrt hβ₁_pos.le, mul_one_div]
        _ = Real.sqrt β₁ := mul_div_cancel_right₀ _ hsq_pos.ne'
    rw [hmul_sq] at htail
    set p_bad := ymExpect4D G_sc F_sc.wilsonPlaq β₁ (cube4 M_pad)
      (Set.indicator (globalPlaqSmallFieldEvent F_sc (1 / Real.sqrt β₁) M_pad)ᶜ
        (fun _ ↦ (1 : ℝ)))
    have hexp_dom : β₁ ^ N_exp * Real.exp (-Real.sqrt β₁) ≤
        (((2 * N_exp : ℕ) : ℝ) + 1) ^ (2 * N_exp + 1) / Real.sqrt β₁ := by
      set u := Real.sqrt β₁
      have hβ_u : β₁ ^ N_exp = u ^ (2 * N_exp) := by
        have hu2 : β₁ = u ^ 2 := (Real.sq_sqrt hβ₁_pos.le).symm
        rw [hu2, ← pow_mul]
      rw [hβ_u, Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos u) hsq_pos]
      have hpow_u : u ^ (2 * N_exp) * u = u ^ (2 * N_exp + 1) := (pow_succ u (2 * N_exp)).symm
      rw [hpow_u]
      let K_n : ℕ := 2 * N_exp + 1
      have hterm := Real.pow_div_factorial_le_exp u hsq_pos.le K_n
      have hfact_pos : (0 : ℝ) < (Nat.factorial K_n : ℝ) :=
        Nat.cast_pos.mpr (Nat.factorial_pos K_n)
      rw [div_le_iff₀ hfact_pos] at hterm
      have hfact_le : (Nat.factorial K_n : ℝ) ≤ (((2 * N_exp : ℕ) : ℝ) + 1) ^ K_n := by
        have hnat : Nat.factorial K_n ≤ K_n ^ K_n := Nat.factorial_le_pow K_n
        have hcast : (Nat.factorial K_n : ℝ) ≤ (K_n : ℝ) ^ K_n := by exact_mod_cast hnat
        have hK_eq : (K_n : ℝ) = ((2 * N_exp : ℕ) : ℝ) + 1 := by
          dsimp only [K_n]; push_cast; ring
        rwa [hK_eq] at hcast
      calc u ^ K_n ≤ Real.exp u * (Nat.factorial K_n : ℝ) := hterm
        _ ≤ Real.exp u * (((2 * N_exp : ℕ) : ℝ) + 1) ^ K_n :=
            mul_le_mul_of_nonneg_left hfact_le (Real.exp_pos u).le
        _ = (((2 * N_exp : ℕ) : ℝ) + 1) ^ K_n * Real.exp u := mul_comm _ _
    have hβ2_pbad : β₁ ^ 2 * p_bad ≤ C_tail / Real.sqrt β₁ := by
      have hm := mul_le_mul_of_nonneg_left htail (pow_nonneg hβ₁_pos.le 2)
      have hrew : β₁ ^ 2 *
          (6 * (M_pad : ℝ) ^ 4 * carrierRateConst d_sc *
            β₁ ^ (16 * d_sc ^ 2) * Real.exp (-Real.sqrt β₁)) =
          (6 * (M_pad : ℝ) ^ 4 * carrierRateConst d_sc) *
            (β₁ ^ N_exp * Real.exp (-Real.sqrt β₁)) := by
        dsimp only [N_exp]
        rw [pow_add]
        ring
      have hrc_nn : 0 ≤ 6 * (M_pad : ℝ) ^ 4 * carrierRateConst d_sc := by
        unfold carrierRateConst; positivity
      calc β₁ ^ 2 * p_bad
          ≤ (6 * (M_pad : ℝ) ^ 4 * carrierRateConst d_sc) *
              (β₁ ^ N_exp * Real.exp (-Real.sqrt β₁)) := hm.trans_eq hrew
        _ ≤ (6 * (M_pad : ℝ) ^ 4 * carrierRateConst d_sc) *
              ((((2 * N_exp : ℕ) : ℝ) + 1) ^ (2 * N_exp + 1) / Real.sqrt β₁) :=
            mul_le_mul_of_nonneg_left hexp_dom hrc_nn
        _ = C_tail / Real.sqrt β₁ := by dsimp only [C_tail]; ring
    have hs_cont : Continuous F_sc.wilsonPlaq := continuous_charPlaq G_sc F_sc.rep
    have hp_nn : 0 ≤ p_bad :=
      ymExpect4D_nonneg G_sc hs_cont β₁ (cube4 M_pad)
        (fun U ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) U)
    have hp_half : p_bad ≤ 1 / 2 := by
      have h1_le_β2 : 1 ≤ β₁ ^ 2 := one_le_pow₀ hβ₁_ge1
      have hp_le_β2 : p_bad ≤ β₁ ^ 2 * p_bad := le_mul_of_one_le_left hp_nn h1_le_β2
      have hB_sq1 : (2 * C_tail + 1) ^ 2 ≤ β₁ :=
        le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ₁_ge_B
      have hsq_ge1 : 2 * C_tail + 1 ≤ Real.sqrt β₁ := by
        have h1 := Real.sqrt_le_sqrt hB_sq1
        rwa [Real.sqrt_sq (by positivity)] at h1
      have hdiv_le : C_tail / Real.sqrt β₁ ≤ 1 / 2 := by
        rw [div_le_iff₀ hsq_pos]; linarith
      linarith
    have hw := movingOctaveSel_spacing_and_log_window hℓ hM₁_pos q_uv hr_pos hr_cap
    have ha₁_pos : 0 < a₁ := by unfold a₁ twoLoopSpacing dyadicConfBase; positivity
    have hra_le : r / a₁ ≤ 2 * (2 : ℝ) ^ q_uv := by
      have hlt : r / (2 : ℝ) ^ q_uv < 2 * a₁ := hw.2.2.2.1
      rw [div_lt_iff₀ (by positivity)] at hlt
      rw [div_le_iff₀ ha₁_pos]; linarith
    have hra8_le : (r / a₁) ^ 8 ≤ (2 * (2 : ℝ) ^ q_uv) ^ 8 :=
      pow_le_pow_left₀ (div_nonneg hr_pos.le ha₁_pos.le) hra_le 8
    have hLr_le_β : Real.log (1 / r) ≤ (2 / c₁) * β₁ := by
      have hm := mul_le_mul_of_nonneg_left hβ₁_lo_L (by positivity : 0 ≤ 2 / c₁)
      have hid : (2 / c₁) * ((c₁ / 2) * Real.log (1 / r)) = Real.log (1 / r) := by
        field_simp [hc₁_pos.ne']
      rwa [hid] at hm
    have hLr2_le : (Real.log (1 / r)) ^ 2 ≤ (2 / c₁) ^ 2 * β₁ ^ 2 := by
      calc (Real.log (1 / r)) ^ 2 ≤ ((2 / c₁) * β₁) ^ 2 :=
            pow_le_pow_left₀ hLr_pos.le hLr_le_β 2
        _ = (2 / c₁) ^ 2 * β₁ ^ 2 := by ring
    set Z₁ := canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) s₁
    have hZ_eq : r ^ 8 * Z₁ ^ 2 = F_sc.c_R⁻¹ ^ 2 * (r / a₁) ^ 8 := by
      dsimp only [Z₁, canonicalCubeScale, a₁]
      rw [div_pow]; field_simp [hcR_pos.ne', ha₁_pos.ne']
    set P₀ : (Link4D (cube4 M_pad) → G_sc) → ℝ :=
      fun U ↦ ∏ i : Fin 2,
        centred F_sc.wilsonPlaq β₁ (cube4 M_pad) (plaqCubeCellField F_sc.wilsonPlaq)
          (idxSite (cube4 M_pad) (cellIdx a₁ 2 x i)) U
    have hZ_pull :
        siteCorr F_sc.wilsonPlaq β₁ (cube4 M_pad) a₁
            (faithfulRescaledCubeField F_sc Z₁ β₁ (cube4 M_pad)) 2 x -
          smallFieldCondSiteCorr G_sc F_sc (1 / Real.sqrt β₁) β₁ M_pad a₁
            (faithfulRescaledCubeField F_sc Z₁ β₁ (cube4 M_pad)) 2 x =
        Z₁ ^ 2 *
          (siteCorr F_sc.wilsonPlaq β₁ (cube4 M_pad) a₁
              (centred F_sc.wilsonPlaq β₁ (cube4 M_pad) (plaqCubeCellField F_sc.wilsonPlaq))
              2 x -
            smallFieldCondSiteCorr G_sc F_sc (1 / Real.sqrt β₁) β₁ M_pad a₁
              (centred F_sc.wilsonPlaq β₁ (cube4 M_pad) (plaqCubeCellField F_sc.wilsonPlaq))
              2 x) := by
      have hprod : (fun U : Link4D (cube4 M_pad) → G_sc ↦
            ∏ i : Fin 2,
              faithfulRescaledCubeField F_sc Z₁ β₁ (cube4 M_pad)
                (idxSite (cube4 M_pad) (cellIdx a₁ 2 x i)) U) =
          fun U ↦ Z₁ ^ 2 * P₀ U := by
        funext U
        simp only [P₀, Fin.prod_univ_two, faithfulRescaledCubeField, aff, centred]
        ring
      unfold siteCorr siteCorrSites smallFieldCondSiteCorr smallFieldCondExpect
      change ymExpect4D G_sc F_sc.wilsonPlaq β₁ (cube4 M_pad)
          (fun U ↦ ∏ i : Fin 2,
            faithfulRescaledCubeField F_sc Z₁ β₁ (cube4 M_pad)
              (idxSite (cube4 M_pad) (cellIdx a₁ 2 x i)) U) -
        ymExpect4D G_sc F_sc.wilsonPlaq β₁ (cube4 M_pad)
            (Set.indicator (globalPlaqSmallFieldEvent F_sc (1 / Real.sqrt β₁) M_pad)
              (fun U ↦ ∏ i : Fin 2,
                faithfulRescaledCubeField F_sc Z₁ β₁ (cube4 M_pad)
                  (idxSite (cube4 M_pad) (cellIdx a₁ 2 x i)) U)) /
          ymExpect4D G_sc F_sc.wilsonPlaq β₁ (cube4 M_pad)
            (Set.indicator (globalPlaqSmallFieldEvent F_sc (1 / Real.sqrt β₁) M_pad)
              (fun _ ↦ (1 : ℝ))) =
        Z₁ ^ 2 *
          (ymExpect4D G_sc F_sc.wilsonPlaq β₁ (cube4 M_pad) P₀ -
            ymExpect4D G_sc F_sc.wilsonPlaq β₁ (cube4 M_pad)
                (Set.indicator (globalPlaqSmallFieldEvent F_sc (1 / Real.sqrt β₁) M_pad) P₀) /
              ymExpect4D G_sc F_sc.wilsonPlaq β₁ (cube4 M_pad)
                (Set.indicator (globalPlaqSmallFieldEvent F_sc (1 / Real.sqrt β₁) M_pad)
                  (fun _ ↦ (1 : ℝ))))
      rw [hprod,
        Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G_sc F_sc.wilsonPlaq β₁
          (cube4 M_pad) (Z₁ ^ 2) P₀]
      have hind : Set.indicator (globalPlaqSmallFieldEvent F_sc (1 / Real.sqrt β₁) M_pad)
            (fun U ↦ Z₁ ^ 2 * P₀ U) =
          fun U ↦ Z₁ ^ 2 *
            Set.indicator (globalPlaqSmallFieldEvent F_sc (1 / Real.sqrt β₁) M_pad) P₀ U := by
        funext U
        by_cases hU : U ∈ globalPlaqSmallFieldEvent F_sc (1 / Real.sqrt β₁) M_pad
        · simp only [Set.indicator_of_mem hU]
        · simp only [Set.indicator_of_notMem hU, mul_zero]
      rw [hind,
        Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G_sc F_sc.wilsonPlaq β₁
          (cube4 M_pad) (Z₁ ^ 2)]
      ring
    rw [hZ_pull, abs_mul, abs_of_nonneg (sq_nonneg Z₁)]
    have hb2 := (smallField_truncation_siteCorr24_and_cov2_bound F_sc
      (1 / Real.sqrt β₁) β₁ a₁ hp_half).2.2.1 x
    have hm1 := mul_le_mul_of_nonneg_left hb2
      (by positivity : 0 ≤ r ^ 8 * (Real.log (1 / r)) ^ 2 * Z₁ ^ 2)
    have hm2 : 16 * (F_sc.c_R⁻¹ ^ 2 * (r / a₁) ^ 8) * (Real.log (1 / r)) ^ 2 ≤
        16 * (F_sc.c_R⁻¹ ^ 2 * (2 * (2 : ℝ) ^ q_uv) ^ 8) * ((2 / c₁) ^ 2 * β₁ ^ 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hra8_le (by positivity)) (by norm_num))
        hLr2_le (sq_nonneg _) (by positivity)
    have hm3 := mul_le_mul_of_nonneg_right hm2 hp_nn
    have hprod_le :
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          (Z₁ ^ 2 *
            |siteCorr F_sc.wilsonPlaq β₁ (cube4 M_pad) a₁
                (centred F_sc.wilsonPlaq β₁ (cube4 M_pad) (plaqCubeCellField F_sc.wilsonPlaq))
                2 x -
              smallFieldCondSiteCorr G_sc F_sc (1 / Real.sqrt β₁) β₁ M_pad a₁
                (centred F_sc.wilsonPlaq β₁ (cube4 M_pad) (plaqCubeCellField F_sc.wilsonPlaq))
                2 x|) ≤
        C_res * (β₁ ^ 2 * p_bad) := by
      calc r ^ 8 * (Real.log (1 / r)) ^ 2 * (Z₁ ^ 2 * _)
          = r ^ 8 * (Real.log (1 / r)) ^ 2 * Z₁ ^ 2 * _ := by ring
        _ ≤ r ^ 8 * (Real.log (1 / r)) ^ 2 * Z₁ ^ 2 * (16 * p_bad) := hm1
        _ = 16 * (F_sc.c_R⁻¹ ^ 2 * (r / a₁) ^ 8) * (Real.log (1 / r)) ^ 2 * p_bad := by
            rw [← hZ_eq]; ring
        _ ≤ 16 * (F_sc.c_R⁻¹ ^ 2 * (2 * (2 : ℝ) ^ q_uv) ^ 8) *
              ((2 / c₁) ^ 2 * β₁ ^ 2) * p_bad := hm3
        _ = C_res * (β₁ ^ 2 * p_bad) := by dsimp only [C_res]; ring
    have hB_sq2 : (C_res * C_tail / ε + 1) ^ 2 ≤ β₁ :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβ₁_ge_B
    have hsq_ge2 : C_res * C_tail / ε + 1 ≤ Real.sqrt β₁ := by
      have h1 := Real.sqrt_le_sqrt hB_sq2
      rwa [Real.sqrt_sq (by positivity)] at h1
    have hfin : C_res * (C_tail / Real.sqrt β₁) ≤ ε := by
      rw [← mul_div_assoc, div_le_iff₀ hsq_pos]
      have hm := mul_le_mul_of_nonneg_right hsq_ge2 hε.le
      rw [add_mul, div_mul_cancel₀ _ hε.ne', one_mul] at hm
      linarith
    exact hprod_le.trans ((mul_le_mul_of_nonneg_left hβ2_pbad hC_res_pos.le).trans hfin)
  refine ⟨fun {s₁ q_uv m} hle ↦ ?_,
    fun {M_even n_even} _ hMe ↦ htrunc_even hMe,
    fun q_uv ε hε ↦ htrunc_even
      (show lgasPaddedOctaveSide M₁ q_uv = 2 * (4 * 2 ^ (2 * q_uv) * M₁) by
        unfold lgasPaddedOctaveSide fixedOctaveSide; ring) q_uv ε hε,
    fun f {C_step γ_ir} hC hγ hstep T ↦ ?_⟩
  · have hscale :
        scaleBox4D (lgasPaddedIrSteps K s₁ q_uv m) (cube4 (lgasPaddedOctaveSide M₁ q_uv)) =
          cube4 (uvCoarseSide M₁ K s₁ m) := by
      unfold lgasPaddedIrSteps lgasPaddedOctaveSide
      exact ((dyadic_uvCoarseSide_eq_scaleBox4D_fixedOctaveSide M₁ K).1 hle).2
    refine ⟨hscale, fun x ↦ ⟨rfl, ?_, fun hsm ↦ ?_⟩⟩
    · unfold lgasIrVolumeOctaveCorr lgasRgStepOctaveCorr
      simp only [Nat.add_zero, scaleBox4D_zero]
      exact lgas_siteCorr_rescaled_congr_box F_sc
        (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) s₁)
        (faithfulTwoLoopBetaSchedule F_sc β_cross δβ s₁)
        (twoLoopSpacing ℓ_conf M₁ s₁) hscale x
    · unfold lgasRgStepOctaveCorr
      rw [Nat.add_sub_of_le hsm]
      have hs_cont : Continuous F_sc.wilsonPlaq := continuous_charPlaq G_sc F_sc.rep
      have hφ_cont : ∀ z : Site4D (scaleBox4D (m - s₁) (cube4 (uvCoarseSide M₁ K s₁ m))),
          Continuous (faithfulRescaledCubeField F_sc
            (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
            (faithfulTwoLoopBetaSchedule F_sc β_cross δβ m)
            (scaleBox4D (m - s₁) (cube4 (uvCoarseSide M₁ K s₁ m))) z) := fun z ↦
        continuous_const.mul ((continuous_plaqCubeCellField hs_cont z).sub continuous_const)
      exact (latticeSchwinger_and_o4HaarIsoSchwinger_eq_iterCoarse G_sc hs_cont
        (fun _ ↦ 0) (faithfulTwoLoopBetaSchedule F_sc β_cross δβ m)
        (cube4 (uvCoarseSide M₁ K s₁ m)) (m - s₁) (twoLoopSpacing ℓ_conf M₁ m)
        (faithfulRescaledCubeField F_sc
          (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
          (faithfulTwoLoopBetaSchedule F_sc β_cross δβ m)
          (scaleBox4D (m - s₁) (cube4 (uvCoarseSide M₁ K s₁ m))))
        hφ_cont 2 0).1 x
  · have htel := dyadic_octave_geom_telescoping f hC hγ hstep 0 T
    simpa only [zero_add, pow_zero, div_one] using htel

/-- **`LGAS3b` (`lgas_paddedOctave_master_hLat_af_sc_and_hv_floor_weld`):**
    Full Wave-8 synthesis (`§9CA.1`, `§9CJ.1–8`, `0` free `M_lat`/`C_oct`/`aSeq` binders)
    welding `LGAS1b` (half-period lattice `lgasCellDisp4D` propagator discretization),
    `LGAS3a` (unconditional `FOSC` truncation + concrete `lgasIrVolumeOctaveCorr` /
    `lgasRgStepOctaveCorr` endpoint bridges + `1 < γ_ir` telescoping), and joint `(q_uv, r)`
    saddle pinch & IR/RG step decay directly into `FOSC3a`
    (`hLat_af_sc_and_hv_floor_of_movingOctave_coulomb`) to establish `0 < β_sc m`,
    `0 < cAFCube`, `hLat_af`, `hLat_af_sc`, and `hv_floor` (`0 < c_uv`, `0 < v₀`). -/
theorem lgas_paddedOctave_master_hLat_af_sc_and_hv_floor_weld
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
    (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop)
    {β_cross : ℝ} (hβc : 2 * faithfulOneLoopSlope F_sc ≤ β_cross)
    {δβ : ℕ → ℝ} {B_δ : ℝ} (hB_nn : 0 ≤ B_δ)
    (hδ_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ m)
    (hδ_abs : ∀ m : ℕ, |δβ m| ≤ B_δ)
    {C_ir C_sym C_cell C_osc : ℝ}
    (hCir : 0 ≤ C_ir) (hCsym : 0 ≤ C_sym) (hCcell : 0 ≤ C_cell) (hCosc : 0 ≤ C_osc)
    (hosc_cutoff : ∀ (L_pad : ℕ) [NeZero L_pad] {a_oct : ℝ}, 0 < a_oct →
      ∀ (n : Fin 4 → ℤ),
        0 < euclidNormSq4 (fun μ ↦ a_oct * (n μ : ℝ)) →
        2 * euclidNorm4 (fun μ ↦ a_oct * (n μ : ℝ)) ≤ (L_pad : ℝ) * a_oct →
        ∀ (K_uv : ℝ), 1 ≤ K_uv → ∀ α γ : Fin 6,
          |(lgasTransverseCurvCovMat4D L_pad a_oct (fun μ ↦ a_oct * (n μ : ℝ)) -
              cbpbContCurvCovMat (fun μ ↦ a_oct * (n μ : ℝ))) α γ| ≤
            (C_ir / K_uv ^ 4 +
              C_sym * K_uv ^ 6 * (a_oct / euclidNorm4 (fun μ ↦ a_oct * (n μ : ℝ))) ^ 2 +
              C_cell * K_uv ^ 5 *
                (euclidNorm4 (fun μ ↦ a_oct * (n μ : ℝ)) / ((L_pad : ℝ) * a_oct)) +
              C_osc / K_uv ^ 2) /
              (euclidNorm4 (fun μ ↦ a_oct * (n μ : ℝ))) ^ 4)
    (hsaddle_joint : ∀ (ε : ℝ), 0 < ε → ∃ q₀ : ℕ, ∀ {q_uv : ℕ}, q₀ ≤ q_uv →
      ∃ r_q : ℝ, 0 < r_q ∧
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
                  (lgasPaddedOctaveSide M₁ q_uv)
                  (twoLoopSpacing ℓ_conf M₁ (movingOctaveSel ℓ_conf M₁ q_uv r))
                  (faithfulRescaledCubeField F_sc
                    (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁)
                      (movingOctaveSel ℓ_conf M₁ q_uv r))
                    (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                      (movingOctaveSel ℓ_conf M₁ q_uv r))
                    (cube4 (lgasPaddedOctaveSide M₁ q_uv)))
                  2 x -
                gaussianCurvWickSiteCorr4D d_sc F_sc.c_R (simpleLieDim L)
                  (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                    (movingOctaveSel ℓ_conf M₁ q_uv r))
                  (lgasTransverseCurvCovMat4D (lgasPaddedOctaveSide M₁ q_uv)
                    (twoLoopSpacing ℓ_conf M₁ (movingOctaveSel ℓ_conf M₁ q_uv r))
                    (lgasCellDisp4D
                      (twoLoopSpacing ℓ_conf M₁
                        (movingOctaveSel ℓ_conf M₁ q_uv r)) x))| ≤ ε)
    {γ_ir : ℝ} (hγ : 1 < γ_ir)
    (hir_rg_step : ∀ (ε_step : ℝ), 0 < ε_step →
      ∃ q₀ : ℕ, ∀ {q_uv : ℕ}, q₀ ≤ q_uv →
      ∃ r_ir : ℝ, 0 < r_ir ∧
        ∀ (r : ℝ), 0 < r → r ≤ r_ir → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
          ∀ᶠ m : ℕ in atTop,
            ∀ (_hsm : movingOctaveSel ℓ_conf M₁ q_uv r ≤ m) (x : SpacetimeN 2),
              euclidNormSq4 (x 0) ≤ δ ^ 2 →
              euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
              (∀ k : ℕ,
                r ^ 8 * (Real.log (1 / r)) ^ 2 *
                  |lgasIrVolumeOctaveCorr F_sc ℓ_conf M₁ β_cross δβ
                      (movingOctaveSel ℓ_conf M₁ q_uv r) q_uv (k + 1) x -
                    lgasIrVolumeOctaveCorr F_sc ℓ_conf M₁ β_cross δβ
                      (movingOctaveSel ℓ_conf M₁ q_uv r) q_uv k x| ≤
                  ε_step / γ_ir ^ k) ∧
              (∀ j : ℕ,
                r ^ 8 * (Real.log (1 / r)) ^ 2 *
                  |lgasRgStepOctaveCorr F_sc ℓ_conf M₁ K β_cross δβ
                      (movingOctaveSel ℓ_conf M₁ q_uv r) m (j + 1) x -
                    lgasRgStepOctaveCorr F_sc ℓ_conf M₁ K β_cross δβ
                      (movingOctaveSel ℓ_conf M₁ q_uv r) m j x| ≤
                  ε_step / γ_ir ^ j)) :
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
            ℓ_conf hℓ s₀)) := by
  have hconv := riemann_ir_annulus_oscillatory_cutoff_to_hprop_uv
    (M₁ := M₁) hℓ hCir hCsym hCcell hCosc hosc_cutoff
  have hlgas3a := lgasPaddedOctave_truncation_and_ir_telescoping
    F_sc hℓ (M₁ := M₁) K hβc hB_nn hδ_lo hδ_abs
  have hγ_pos : 0 < γ_ir := lt_trans zero_lt_one hγ
  have hsub_pos : 0 < γ_ir - 1 := sub_pos.mpr hγ
  have hiter_coulomb : ∀ ε : ℝ, 0 < ε → ∃ (q_uv : ℕ) (r_c : ℝ), 0 < r_c ∧
      ∀ (r : ℝ), 0 < r → r ≤ r_c → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
        ∀ᶠ m : ℕ in atTop,
          ∀ (_hsm : movingOctaveSel ℓ_conf M₁ q_uv r ≤ m) (x : SpacetimeN 2),
            euclidNormSq4 (x 0) ≤ δ ^ 2 →
            euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
            r ^ 8 * (Real.log (1 / r)) ^ 2 *
              |iterCoarseSiteCorr G_sc F_sc.wilsonPlaq (fun _ ↦ 0)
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
                (faithfulOneLoopSlope F_sc /
                  faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                    (movingOctaveSel ℓ_conf M₁ q_uv r)) ^ 2 *
                  cAFCube d_sc F_sc.c_R (simpleLieDim L) /
                  (euclidNorm4 (x 0 - x 1)) ^ 8| ≤ ε := by
    intro ε hε
    let ε₅ : ℝ := ε / 5
    have hε₅_pos : 0 < ε₅ := by dsimp only [ε₅]; positivity
    let ε_st : ℝ := ε₅ * (γ_ir - 1) / γ_ir
    have hε_st_pos : 0 < ε_st := by dsimp only [ε_st]; positivity
    obtain ⟨q₁, hq₁⟩ :=
      hconv.2.2.2 F_sc (simpleLieDim L) hβc hB_nn hδ_lo hδ_abs ε₅ hε₅_pos
    obtain ⟨q₂, hq₂⟩ := hsaddle_joint ε₅ hε₅_pos
    obtain ⟨q₃, hq₃⟩ := hir_rg_step ε_st hε_st_pos
    let q_uv : ℕ := max (max q₁ q₂) q₃
    obtain ⟨r_w, hr_w_pos, hwick⟩ :=
      hq₁ (q_uv := q_uv) (le_trans (le_max_left _ _) (le_max_left _ _))
    obtain ⟨r_q, hr_q_pos, hsad⟩ :=
      hq₂ (q_uv := q_uv) (le_trans (le_max_right _ _) (le_max_left _ _))
    obtain ⟨r_ir, hr_ir_pos, hir⟩ := hq₃ (q_uv := q_uv) (le_max_right _ _)
    obtain ⟨r_tr, hr_tr_pos, htr⟩ := hlgas3a.2.2.1 q_uv ε₅ hε₅_pos
    let r_c : ℝ := min (min r_w r_q) (min r_ir r_tr)
    have hr_c_pos : 0 < r_c :=
      lt_min (lt_min hr_w_pos hr_q_pos) (lt_min hr_ir_pos hr_tr_pos)
    refine ⟨q_uv, r_c, hr_c_pos, fun r hr_pos hr_le {δ} hδ h4δ ↦ ?_⟩
    have hr_w : r ≤ r_w := le_trans (le_trans hr_le (min_le_left _ _)) (min_le_left _ _)
    have hr_q : r ≤ r_q := le_trans (le_trans hr_le (min_le_left _ _)) (min_le_right _ _)
    have hr_ir : r ≤ r_ir := le_trans (le_trans hr_le (min_le_right _ _)) (min_le_left _ _)
    have hr_tr : r ≤ r_tr := le_trans (le_trans hr_le (min_le_right _ _)) (min_le_right _ _)
    filter_upwards [hK_top.eventually_ge_atTop (2 * q_uv + 2),
      hir r hr_pos hr_ir hδ h4δ] with m hKm hm_ir hsm x hx0 hx1
    obtain ⟨hstep_vol, hstep_rg⟩ := hm_ir hsm x hx0 hx1
    set s₁ := movingOctaveSel ℓ_conf M₁ q_uv r
    obtain ⟨h0_vol, hT_vol, hT_rg⟩ :=
      (hlgas3a.1 (s₁ := s₁) (q_uv := q_uv) (m := m) (by omega)).2 x
    have hrg_end := hT_rg hsm
    set w : ℝ := r ^ 8 * (Real.log (1 / r)) ^ 2
    have hw_nn : 0 ≤ w := by dsimp only [w]; positivity
    let f_vol : ℕ → ℝ := fun k ↦
      w * lgasIrVolumeOctaveCorr F_sc ℓ_conf M₁ β_cross δβ s₁ q_uv k x
    let f_rg : ℕ → ℝ := fun j ↦
      w * lgasRgStepOctaveCorr F_sc ℓ_conf M₁ K β_cross δβ s₁ m j x
    have hf_vol_step : ∀ k : ℕ, |f_vol (k + 1) - f_vol k| ≤ ε_st / γ_ir ^ k := fun k ↦ by
      dsimp only [f_vol]
      rw [← mul_sub, abs_mul, abs_of_nonneg hw_nn]
      exact hstep_vol k
    have hf_rg_step : ∀ j : ℕ, |f_rg (j + 1) - f_rg j| ≤ ε_st / γ_ir ^ j := fun j ↦ by
      dsimp only [f_rg]
      rw [← mul_sub, abs_mul, abs_of_nonneg hw_nn]
      exact hstep_rg j
    have hε_st_cancel : ε_st * γ_ir / (γ_ir - 1) = ε₅ := by
      dsimp only [ε_st]
      field_simp [hγ_pos.ne', hsub_pos.ne']
    have htel_vol := (hlgas3a.2.2.2 f_vol hε_st_pos.le hγ hf_vol_step
      (lgasPaddedIrSteps K s₁ q_uv m)).trans_eq hε_st_cancel
    have htel_rg := (hlgas3a.2.2.2 f_rg hε_st_pos.le hγ hf_rg_step
      (m - s₁)).trans_eq hε_st_cancel
    dsimp only [f_vol] at htel_vol
    rw [← mul_sub, abs_mul, abs_of_nonneg hw_nn, hT_vol, h0_vol] at htel_vol
    dsimp only [f_rg] at htel_rg
    rw [← mul_sub, abs_mul, abs_of_nonneg hw_nn, hrg_end] at htel_rg
    have htr_bd := htr r hr_pos hr_tr x
    have hsad_bd := hsad r hr_pos hr_q hδ h4δ x hx0 hx1
    have hwick_bd := hwick r hr_pos hr_w hδ h4δ x hx0 hx1
    set I_m := iterCoarseSiteCorr G_sc F_sc.wilsonPlaq (fun _ ↦ 0)
      (faithfulTwoLoopBetaSchedule F_sc β_cross δβ m)
      (cube4 (uvCoarseSide M₁ K s₁ m)) (m - s₁) (twoLoopSpacing ℓ_conf M₁ m)
      (faithfulRescaledCubeField F_sc
        (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
        (faithfulTwoLoopBetaSchedule F_sc β_cross δβ m)
        (scaleBox4D (m - s₁) (cube4 (uvCoarseSide M₁ K s₁ m)))) 2 x
    set R_0 := lgasRgStepOctaveCorr F_sc ℓ_conf M₁ K β_cross δβ s₁ m 0 x
    set S_b := siteCorr F_sc.wilsonPlaq
      (faithfulTwoLoopBetaSchedule F_sc β_cross δβ s₁)
      (cube4 (lgasPaddedOctaveSide M₁ q_uv)) (twoLoopSpacing ℓ_conf M₁ s₁)
      (faithfulRescaledCubeField F_sc
        (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) s₁)
        (faithfulTwoLoopBetaSchedule F_sc β_cross δβ s₁)
        (cube4 (lgasPaddedOctaveSide M₁ q_uv))) 2 x
    set S_sf := smallFieldCondSiteCorr G_sc F_sc
      (1 / Real.sqrt (faithfulTwoLoopBetaSchedule F_sc β_cross δβ s₁))
      (faithfulTwoLoopBetaSchedule F_sc β_cross δβ s₁)
      (lgasPaddedOctaveSide M₁ q_uv) (twoLoopSpacing ℓ_conf M₁ s₁)
      (faithfulRescaledCubeField F_sc
        (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) s₁)
        (faithfulTwoLoopBetaSchedule F_sc β_cross δβ s₁)
        (cube4 (lgasPaddedOctaveSide M₁ q_uv))) 2 x
    set G_lat := gaussianCurvWickSiteCorr4D d_sc F_sc.c_R (simpleLieDim L)
      (faithfulTwoLoopBetaSchedule F_sc β_cross δβ s₁)
      (lgasTransverseCurvCovMat4D (lgasPaddedOctaveSide M₁ q_uv)
        (twoLoopSpacing ℓ_conf M₁ s₁) (lgasCellDisp4D (twoLoopSpacing ℓ_conf M₁ s₁) x))
    set K_c := (faithfulOneLoopSlope F_sc /
        faithfulTwoLoopBetaSchedule F_sc β_cross δβ s₁) ^ 2 *
      cAFCube d_sc F_sc.c_R (simpleLieDim L) / (euclidNorm4 (x 0 - x 1)) ^ 8
    change w * |I_m - R_0| ≤ ε₅ at htel_rg
    change w * |R_0 - S_b| ≤ ε₅ at htel_vol
    change w * |S_b - S_sf| ≤ ε₅ at htr_bd
    change w * |S_sf - G_lat| ≤ ε₅ at hsad_bd
    change w * |G_lat - K_c| ≤ ε₅ at hwick_bd
    change w * |I_m - K_c| ≤ ε
    have h5 : |I_m - K_c| ≤
        |I_m - R_0| + |R_0 - S_b| + |S_b - S_sf| + |S_sf - G_lat| + |G_lat - K_c| := by
      have t1 := abs_sub_le I_m R_0 K_c
      have t2 := abs_sub_le R_0 S_b K_c
      have t3 := abs_sub_le S_b S_sf K_c
      have t4 := abs_sub_le S_sf G_lat K_c
      linarith
    have hm5 := mul_le_mul_of_nonneg_left h5 hw_nn
    dsimp only [ε₅] at htel_rg htel_vol htr_bd hsad_bd hwick_bd
    linarith
  exact hLat_af_sc_and_hv_floor_of_movingOctave_coulomb
    L_sc F_sc L hdim hℓ K (fun _ _ ↦ 0) hβc hB_nn hδ_lo hδ_abs hiter_coulomb

/-!
## Section 4 (`LGAS4`): `Rule 15.6` `SUNGroup 2` & `SUNGroup 3` Checks + 2D vs 4D `|p|^{-2}` Foil
+ Four Compiled Countermodels Refuting `Forged1`–`Forged4`
-/

/-- Central element `-I₂ ∈ SUNGroup 2` (`det(-I₂) = 1`, negating fundamental Wilson character)
    witnessing Elitzur's single-link gauge cancellation on `ymExpect4D (SUNGroup 2)`. -/
def lgasSu2NegOne : SUNGroup 2 :=
  ⟨⟨-(1 : Matrix (Fin 2) (Fin 2) ℂ),
      Matrix.mem_unitaryGroup_iff.mpr (by
        rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_neg,
          Matrix.conjTranspose_one, neg_mul_neg, Matrix.one_mul])⟩,
    by
      change (-(1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 1
      rw [Matrix.det_neg, Fintype.card_fin, Matrix.det_one]
      norm_num⟩

/-- Periodic flat toron zero-mode on `cube4 2` (`M = 2, R_B = 1`, violating `R_B + 1 < M`):
    equals `1` on axis-`3` bonds at slice `y 3 = 1` and `0` elsewhere, satisfying
    `IsBoxCombTreeZero 0 1` and `linPlaqCurl = 0` everywhere while `frobNorm^2 = 2 > 0`. -/
def lgasToronZeroMode : Link4D (cube4 2) → Matrix (Fin 2) (Fin 2) ℂ :=
  fun e ↦ if e.2 = 3 ∧ e.1 3 = 1 then 1 else 0

private lemma lgas_wilsonPlaq_conj
    {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (h u : G) :
    F.wilsonPlaq (h * u * h⁻¹) = F.wilsonPlaq u := by
  unfold FaithfulGaugeCarrier.wilsonPlaq ContUnitaryRep.char
  congr 1
  rw [F.rep.ρ_mul, F.rep.ρ_mul,
    Matrix.trace_mul_comm (F.rep.ρ h * F.rep.ρ u) (F.rep.ρ h⁻¹),
    ← mul_assoc, ← F.rep.ρ_mul, inv_mul_cancel, F.rep.ρ_one, one_mul]

/-- **`LGAS4a` (`lgas_su2_and_su3_axialGauge_hessian_checks`):**
    Concrete `Rule 15.6` verification across both `SUNGroup 2` (`SU(2)`) and `SUNGroup 3`
    (`SU(3)`, concrete QCD gauge group) on `cube4 4` (`R_B = 1`, `1 + 1 < 4`, `0` open
    hypotheses):
    1. Gauge-invariant `ymExpect4D` and `smallFieldCondExpect` axial-gauge equivalence on
       `SUNGroup 2` and `SUNGroup 3` for elementary plaquette holonomy characters.
    2. Small-field comb-tree link trivialization and `576 * ε` (`36 * 1 * 2^4 = 576`) link
       Frobenius enclosure on both `SUNGroup 2` and `SUNGroup 3`.
    3. Strict `3 × 3` (`su(3)`) comb-tree-fixed curl Hessian coercivity (`λ_min ≥ 1 / 192 > 0`,
       `12 * 1 * 2^4 = 192`) and strict positivity of `SU(3)` `cAFCube`. -/
theorem lgas_su2_and_su3_axialGauge_hessian_checks :
    (∀ (ε β : ℝ),
      ymExpect4D (SUNGroup 2) (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq β (cube4 4)
          (fun U ↦ (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq
            (plaquetteHolonomy4D (boxAxialGauge4D U 0) (0, ⟨(0, 1), zero_lt_one⟩))) =
        ymExpect4D (SUNGroup 2) (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq β (cube4 4)
          (fun U ↦ (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq
            (plaquetteHolonomy4D U (0, ⟨(0, 1), zero_lt_one⟩))) ∧
      smallFieldCondExpect (SUNGroup 2) (sunFaithfulGaugeCarrier 2 le_rfl) ε β 4
          (fun U ↦ (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq
            (plaquetteHolonomy4D (boxAxialGauge4D U 0) (0, ⟨(0, 1), zero_lt_one⟩))) =
        smallFieldCondExpect (SUNGroup 2) (sunFaithfulGaugeCarrier 2 le_rfl) ε β 4
          (fun U ↦ (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq
            (plaquetteHolonomy4D U (0, ⟨(0, 1), zero_lt_one⟩)))) ∧
    (∀ (ε β : ℝ),
      ymExpect4D (SUNGroup 3) (sunFaithfulGaugeCarrier 3 (by decide)).wilsonPlaq β (cube4 4)
          (fun U ↦ (sunFaithfulGaugeCarrier 3 (by decide)).wilsonPlaq
            (plaquetteHolonomy4D (boxAxialGauge4D U 0) (0, ⟨(0, 1), zero_lt_one⟩))) =
        ymExpect4D (SUNGroup 3) (sunFaithfulGaugeCarrier 3 (by decide)).wilsonPlaq β (cube4 4)
          (fun U ↦ (sunFaithfulGaugeCarrier 3 (by decide)).wilsonPlaq
            (plaquetteHolonomy4D U (0, ⟨(0, 1), zero_lt_one⟩))) ∧
      smallFieldCondExpect (SUNGroup 3) (sunFaithfulGaugeCarrier 3 (by decide)) ε β 4
          (fun U ↦ (sunFaithfulGaugeCarrier 3 (by decide)).wilsonPlaq
            (plaquetteHolonomy4D (boxAxialGauge4D U 0) (0, ⟨(0, 1), zero_lt_one⟩))) =
        smallFieldCondExpect (SUNGroup 3) (sunFaithfulGaugeCarrier 3 (by decide)) ε β 4
          (fun U ↦ (sunFaithfulGaugeCarrier 3 (by decide)).wilsonPlaq
            (plaquetteHolonomy4D U (0, ⟨(0, 1), zero_lt_one⟩)))) ∧
    (∀ {ε : ℝ}, 0 ≤ ε →
      ∀ U ∈ globalPlaqSmallFieldEvent (sunFaithfulGaugeCarrier 3 (by decide)) ε 4,
        IsBoxCombTreeZero 0 1
          (fun e ↦ (sunFaithfulGaugeCarrier 3 (by decide)).rep.ρ (boxAxialGauge4D U 0 e) - 1) ∧
        ∀ (x : Site4D (cube4 4)), (∀ α : Fin 4, relBoxCoord4D 0 x α ≤ 1) →
          ∀ μ : Fin 4,
            frobNorm ((sunFaithfulGaugeCarrier 3 (by decide)).rep.ρ
                (boxAxialGauge4D U 0 (x, μ)) - 1) ^ 2 ≤
              576 * ε) ∧
    (∀ (B : Link4D (cube4 4) → Matrix (Fin 3) (Fin 3) ℂ),
      IsBoxCombTreeZero 0 1 B →
      (∑ x ∈ Finset.univ.filter (fun y : Site4D (cube4 4) ↦
            ∀ α : Fin 4, relBoxCoord4D 0 y α ≤ 1),
          ∑ μ : Fin 4, frobNorm (B (x, μ)) ^ 2) ≤
        192 * ∑ p ∈ boxPlaqs4D 4 1 0, frobNorm (linPlaqCurl B p) ^ 2) ∧
    0 < cAFCube 3 (sunFaithfulGaugeCarrier 3 (by decide)).c_R
      (simpleLieDim (sunIsCompactConnectedSimpleLieGroup 3 (by decide))) := by
  set F₂ := sunFaithfulGaugeCarrier 2 le_rfl
  set F₃ := sunFaithfulGaugeCarrier 3 (by decide)
  set L₃ := sunIsCompactConnectedSimpleLieGroup 3 (by decide)
  let p₀ : Plaquette4D (cube4 4) := (0, ⟨(0, 1), zero_lt_one⟩)
  refine ⟨fun ε β ↦ ?_, fun ε β ↦ ?_, fun {ε} hε U hU ↦ ?_, fun B htree ↦ ?_, ?_⟩
  · refine (ymExpect4D_and_smallField_axialGauge_ball_enclosure F₂ (M := 4) 0).1 ε β
      (Φ := fun U ↦ F₂.wilsonPlaq (plaquetteHolonomy4D U p₀)) ?_
    intro g U
    rw [plaquetteHolonomy4D_gaugeTransform, lgas_wilsonPlaq_conj]
  · refine (ymExpect4D_and_smallField_axialGauge_ball_enclosure F₃ (M := 4) 0).1 ε β
      (Φ := fun U ↦ F₃.wilsonPlaq (plaquetteHolonomy4D U p₀)) ?_
    intro g U
    rw [plaquetteHolonomy4D_gaugeTransform, lgas_wilsonPlaq_conj]
  · obtain ⟨htr, hbd⟩ :=
      (ymExpect4D_and_smallField_axialGauge_ball_enclosure F₃ (M := 4) 0).2.2.2
      (by decide : 1 + 1 < 4) hε U hU
    refine ⟨htr, fun x hx μ ↦ ?_⟩
    have h1 := hbd x hx μ
    linarith [show (36 : ℝ) * (1 : ℕ) * (((1 : ℕ) : ℝ) + 1) ^ 4 * ε = 576 * ε by norm_num]
  · have hco := (treeFixed_linPlaqCurl_coercive_and_zero_kernel
      (by decide : 1 + 1 < 4) 0 B htree).2.1
    have h192 : 12 * ((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) + 1) ^ 4 = 192 := by norm_num
    rwa [h192] at hco
  · have hcR : 0 < F₃.c_R := F₃.hc_R_pos
    have hdim3 : 3 ≤ simpleLieDim L₃ := three_le_finrank_lieTangent L₃
    have hdim_pos : (0 : ℝ) < (simpleLieDim L₃ : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 3) hdim3)
    unfold cAFCube
    positivity

private lemma intCube2D_shell_card_and_step (m : ℕ) :
    (intCube2D (m + 1) \ intCube2D m).card = 8 * (m + 1) ∧
    (∑ n ∈ intCube2D m \ {0}, (1 / ∑ τ : Fin 2, (n τ : ℝ) ^ 2)) +
        4 / ((m : ℝ) + 1) ≤
      ∑ n ∈ intCube2D (m + 1) \ {0}, (1 / ∑ τ : Fin 2, (n τ : ℝ) ^ 2) := by
  have hsub := intCube2D_mono (Nat.le_succ m)
  have hadd := Finset.card_sdiff_add_card_eq_card hsub
  rw [card_intCube2D (m + 1), card_intCube2D m] at hadd
  have hsq : (2 * (m + 1) + 1) ^ 2 = 8 * (m + 1) + (2 * m + 1) ^ 2 := by ring
  rw [hsq] at hadd
  have hcard : (intCube2D (m + 1) \ intCube2D m).card = 8 * (m + 1) :=
    Nat.add_right_cancel hadd
  refine ⟨hcard, ?_⟩
  have h0_mem : (0 : Fin 2 → ℤ) ∈ intCube2D m := by
    rw [mem_intCube2D_iff]; intro μ; simp
  have hpart : intCube2D (m + 1) \ {0} =
      (intCube2D m \ {0}) ∪ (intCube2D (m + 1) \ intCube2D m) := by
    ext n
    simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_union]
    by_cases hm : n ∈ intCube2D m
    · simp [hm, hsub hm]
    · have hne0 : n ≠ 0 := fun h0 ↦ hm (h0 ▸ h0_mem)
      simp [hm, hne0]
  have hdisj : Disjoint (intCube2D m \ {0}) (intCube2D (m + 1) \ intCube2D m) := by
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    exact (Finset.mem_sdiff.mp hn2).2 (Finset.mem_sdiff.mp hn1).1
  rw [hpart, Finset.sum_union hdisj]
  have hshell_lo : ∀ n ∈ intCube2D (m + 1) \ intCube2D m,
      1 / (2 * ((m : ℝ) + 1) ^ 2) ≤ (1 / ∑ τ : Fin 2, (n τ : ℝ) ^ 2) := by
    intro n hn
    obtain ⟨hn_in, hn_out⟩ := Finset.mem_sdiff.mp hn
    have hnot : ¬ ∀ μ : Fin 2, |n μ| ≤ (m : ℤ) := by
      rwa [mem_intCube2D_iff] at hn_out
    obtain ⟨μ₀, hμ₀⟩ : ∃ μ : Fin 2, (m : ℤ) + 1 ≤ |n μ| := by
      by_contra hall
      apply hnot
      intro μ
      have hlt : ¬ ((m : ℤ) + 1 ≤ |n μ|) := fun h ↦ hall ⟨μ, h⟩
      omega
    have hpos : 0 < ∑ τ : Fin 2, (n τ : ℝ) ^ 2 := by
      have h1 : (1 : ℝ) ≤ |(n μ₀ : ℝ)| := by
        have hc : (1 : ℤ) ≤ |n μ₀| := by omega
        exact_mod_cast hc
      have hsq1 : (1 : ℝ) ≤ (n μ₀ : ℝ) ^ 2 := by
        calc (1 : ℝ) = 1 ^ 2 := by norm_num
          _ ≤ |(n μ₀ : ℝ)| ^ 2 := pow_le_pow_left₀ zero_le_one h1 2
          _ = (n μ₀ : ℝ) ^ 2 := sq_abs _
      exact lt_of_lt_of_le one_pos
        (hsq1.trans (Finset.single_le_sum (f := fun τ : Fin 2 ↦ (n τ : ℝ) ^ 2)
          (fun τ _ ↦ sq_nonneg _) (Finset.mem_univ μ₀)))
    have hhi : (∑ τ : Fin 2, (n τ : ℝ) ^ 2) ≤ 2 * ((m : ℝ) + 1) ^ 2 := by
      have hle_c : ∀ τ : Fin 2, (n τ : ℝ) ^ 2 ≤ ((m : ℝ) + 1) ^ 2 := fun τ ↦ by
        have hc := (mem_intCube2D_iff.mp hn_in) τ
        have hr : |(n τ : ℝ)| ≤ (m : ℝ) + 1 := by exact_mod_cast hc
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hr 2
      rw [Fin.sum_univ_two]
      linarith [hle_c 0, hle_c 1]
    exact div_le_div_of_nonneg_left zero_le_one hpos hhi
  have hsum_lo : 4 / ((m : ℝ) + 1) ≤
      ∑ n ∈ intCube2D (m + 1) \ intCube2D m, (1 / ∑ τ : Fin 2, (n τ : ℝ) ^ 2) := by
    calc 4 / ((m : ℝ) + 1)
        = ((8 * (m + 1) : ℕ) : ℝ) * (1 / (2 * ((m : ℝ) + 1) ^ 2)) := by
            push_cast
            have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
            field_simp [hm1]; ring
      _ = ((intCube2D (m + 1) \ intCube2D m).card : ℝ) * (1 / (2 * ((m : ℝ) + 1) ^ 2)) := by
            rw [hcard]
      _ = ∑ _n ∈ intCube2D (m + 1) \ intCube2D m, (1 / (2 * ((m : ℝ) + 1) ^ 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ intCube2D (m + 1) \ intCube2D m, (1 / ∑ τ : Fin 2, (n τ : ℝ) ^ 2) :=
            Finset.sum_le_sum hshell_lo
  linarith

private lemma intCube2D_dyadic_inv_sq_sum_ge :
    ∀ q : ℕ,
      4 + 2 * (q : ℝ) ≤
        ∑ n ∈ intCube2D (2 ^ q) \ {0}, (1 / ∑ τ : Fin 2, (n τ : ℝ) ^ 2) := by
  let S2 : ℕ → ℝ := fun N ↦
    ∑ n ∈ intCube2D N \ {0}, (1 / ∑ τ : Fin 2, (n τ : ℝ) ^ 2)
  have hS0 : S2 0 = 0 := by
    dsimp only [S2]
    have h0 : intCube2D 0 \ {0} = ∅ := by
      ext n
      simp only [Finset.mem_sdiff, mem_intCube2D_iff, Nat.cast_zero, Finset.mem_singleton,
        Finset.notMem_empty, iff_false, not_and, Classical.not_not]
      intro hn
      funext μ
      exact abs_nonpos_iff.mp (hn μ)
    rw [h0, Finset.sum_empty]
  have hblock : ∀ (N M_c : ℕ), 0 < M_c →
      ∀ k : ℕ, N + k ≤ M_c → S2 N + 4 * (k : ℝ) / (M_c : ℝ) ≤ S2 (N + k) := by
    intro N M_c hMc k
    induction k with
    | zero =>
        intro _
        simp
    | succ k ih =>
        intro hle
        have ih_k := ih (by omega)
        have hstep' : S2 (N + k) + 4 / (((N + k : ℕ) : ℝ) + 1) ≤ S2 (N + (k + 1)) := by
          have hk_eq : N + (k + 1) = N + k + 1 := by omega
          rw [hk_eq]
          exact (intCube2D_shell_card_and_step (N + k)).2
        have hMc_r : (0 : ℝ) < (M_c : ℝ) := Nat.cast_pos.mpr hMc
        have hden_le : (((N + k : ℕ) : ℝ) + 1) ≤ (M_c : ℝ) := by
          have hc : N + k + 1 ≤ M_c := by omega
          exact_mod_cast hc
        have hdiv : 4 / (M_c : ℝ) ≤ 4 / (((N + k : ℕ) : ℝ) + 1) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hden_le
        have halg : 4 * ((k + 1 : ℕ) : ℝ) / (M_c : ℝ) =
            4 * (k : ℝ) / (M_c : ℝ) + 4 / (M_c : ℝ) := by
          push_cast; ring
        rw [halg]
        linarith
  intro q
  change 4 + 2 * (q : ℝ) ≤ S2 (2 ^ q)
  induction q with
  | zero =>
      have h1 : S2 0 + 4 / (((0 : ℕ) : ℝ) + 1) ≤ S2 1 :=
        (intCube2D_shell_card_and_step 0).2
      rw [hS0] at h1
      norm_num at h1 ⊢
      exact h1
  | succ q ih =>
      have hpow_add : 2 ^ q + 2 ^ q = 2 ^ (q + 1) := by ring
      have hb := hblock (2 ^ q) (2 ^ (q + 1)) (Nat.pos_of_ne_zero (by positivity))
        (2 ^ q) hpow_add.le
      rw [hpow_add] at hb
      have h2_eq : 4 * ((2 ^ q : ℕ) : ℝ) / ((2 ^ (q + 1) : ℕ) : ℝ) = 2 := by
        push_cast
        rw [pow_succ]
        have hp : (2 : ℝ) ^ q ≠ 0 := by positivity
        field_simp [hp]
        ring
      rw [h2_eq] at hb
      push_cast
      linarith

/-- **`LGAS4b` (`fourDim_vs_twoDim_ir_foil_and_forged_countermodels`):**
    1. **2D vs 4D `|p|^{-2}` IR Phase-Space Foil (`0` open hypotheses):** in 2D,
       `(intCube2D (m + 1) \ intCube2D m).card = 8 * (m + 1)` and
       `4 + 2 * q ≤ ∑_{intCube2D (2^q) \ {0}} 1 / |n|^2 → +∞` (logarithmic IR divergence).
    2. **`§9CJ.1` Torus Periodicity Foil (`0` open hypotheses):**
       `lgasTransverseCurvCovMat4D L_pad a_oct ![(L_pad : ℝ) * a_oct, 0, 0, 0] =
       lgasTransverseCurvCovMat4D L_pad a_oct 0` whenever `0 < a_oct`, witnessing why
       `hosc_cutoff` requires `2 * euclidNorm4 z ≤ L_pad * a_oct`.
    3. **`Forged1` Countermodel (Global vs Local Gauge Invariance on `ymExpect4D (SUNGroup 2)`):**
       `Φ U := F₂.wilsonPlaq (U (0, 3))` is invariant under all global `g₀ : SUNGroup 2`
       transformations (`fun _ ↦ g₀`), yet `ymExpect4D ... Φ = 0 ≠ 2`.
    4. **`Forged2` Countermodel (`M = 2, R_B = 1` Periodic Toron Zero-Mode):**
       `1 < 2` holds, `IsBoxCombTreeZero 0 1 lgasToronZeroMode`, and `linPlaqCurl = 0`, yet
       `frobNorm (lgasToronZeroMode (shiftSite4D 0 3, 3)) ^ 2 = 2 > 0`.
    5. **`Forged3` Countermodel (`r^8`-without-`log^2` Saddle Decay Failure):**
       `Δ(r) := 1 / (r^8 * Real.log (1 / r))` satisfies
       `∀ ε > 0, ∃ r₀ > 0, ∀ r ∈ (0, r₀], r^8 * |Δ r| ≤ ε`, yet
       `r^8 * (Real.log (1 / r))^2 * |Δ r|` is unbounded as `r → 0⁺`.
    6. **`Forged4` Countermodel (`γ_ir = 1` Non-Decaying Step Divergence):**
       `f k = k` satisfies `|f (k + 1) - f k| = 1 / 1^k`, yet `∀ B, ∃ T, B < |f T - f 0|`. -/
theorem fourDim_vs_twoDim_ir_foil_and_forged_countermodels :
    ((∀ m : ℕ, (intCube2D (m + 1) \ intCube2D m).card = 8 * (m + 1)) ∧
      (∀ q : ℕ, 4 + 2 * (q : ℝ) ≤
        ∑ n ∈ intCube2D (2 ^ q) \ {0}, (1 / ∑ τ : Fin 2, (n τ : ℝ) ^ 2)) ∧
      Tendsto
        (fun q : ℕ ↦ ∑ n ∈ intCube2D (2 ^ q) \ {0}, (1 / ∑ τ : Fin 2, (n τ : ℝ) ^ 2))
        atTop atTop) ∧
    (∀ (L_pad : ℕ) [NeZero L_pad] {a_oct : ℝ}, 0 < a_oct →
      lgasTransverseCurvCovMat4D L_pad a_oct ![(L_pad : ℝ) * a_oct, 0, 0, 0] =
        lgasTransverseCurvCovMat4D L_pad a_oct 0) ∧
    ((∀ (g₀ : SUNGroup 2) (U : Link4D (cube4 4) → SUNGroup 2),
        (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq
          (gaugeTransform4D (fun _ ↦ g₀) U (0, 3)) =
          (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq (U (0, 3))) ∧
      ∀ β : ℝ,
        ymExpect4D (SUNGroup 2) (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq β (cube4 4)
            (fun U ↦ (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq (U (0, 3))) = 0 ∧
        ymExpect4D (SUNGroup 2) (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq β (cube4 4)
            (fun U ↦ (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq
              (boxAxialGauge4D U 0 (0, 3))) = 2) ∧
    (IsBoxCombTreeZero 0 1 lgasToronZeroMode ∧
      (∀ p : Plaquette4D (cube4 2), linPlaqCurl lgasToronZeroMode p = 0) ∧
      (∑ p ∈ boxPlaqs4D 2 1 0, frobNorm (linPlaqCurl lgasToronZeroMode p) ^ 2 = 0) ∧
      (∀ α : Fin 4, relBoxCoord4D (0 : Site4D (cube4 2)) (shiftSite4D 0 3) α ≤ 1) ∧
      frobNorm (lgasToronZeroMode (shiftSite4D 0 3, 3)) ^ 2 = 2) ∧
    ((∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
        ∀ (r : ℝ), 0 < r → r ≤ r₀ →
          r ^ 8 * |1 / (r ^ 8 * Real.log (1 / r))| ≤ ε) ∧
      ∀ B : ℝ, ∃ r : ℝ, 0 < r ∧ r < 1 ∧
        B < r ^ 8 * (Real.log (1 / r)) ^ 2 * |1 / (r ^ 8 * Real.log (1 / r))|) ∧
    ((∀ k : ℕ, |(((k + 1 : ℕ) : ℝ) - (k : ℝ))| ≤ 1 / (1 : ℝ) ^ k) ∧
      ∀ B : ℝ, ∃ T : ℕ, B < |(T : ℝ) - ((0 : ℕ) : ℝ)|) := by
  refine ⟨⟨fun m ↦ (intCube2D_shell_card_and_step m).1,
      intCube2D_dyadic_inv_sq_sum_ge, ?_⟩,
    fun L_pad _ {a_oct} ha ↦ ?_,
    ⟨fun g₀ U ↦ ?_, fun β ↦ ?_⟩, ?_, ?_, ?_⟩
  · refine tendsto_atTop_mono intCube2D_dyadic_inv_sq_sum_ge ?_
    have hm : Tendsto (fun q : ℕ ↦ 2 * (q : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two
    exact tendsto_const_nhds.add_atTop hm
  · -- §9CJ.1: exact L_pad * a_oct periodicity of lgasTransverseCurvCovMat4D:
    have hL_pos : (0 : ℝ) < (L_pad : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne L_pad))
    unfold lgasTransverseCurvCovMat4D
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    congr 1
    have hdot_per : (∑ μ : Fin 4,
          lgasTorusWavevec4D L_pad a_oct m μ *
            (![(L_pad : ℝ) * a_oct, 0, 0, 0] : Spacetime4) μ) =
        0 + (lgasBrillouinCoord L_pad (m 0) : ℝ) * (2 * Real.pi) := by
      rw [Fin.sum_univ_four]
      have h0 : (![(L_pad : ℝ) * a_oct, 0, 0, 0] : Spacetime4) 0 = (L_pad : ℝ) * a_oct := rfl
      have h1 : (![(L_pad : ℝ) * a_oct, 0, 0, 0] : Spacetime4) 1 = 0 := rfl
      have h2 : (![(L_pad : ℝ) * a_oct, 0, 0, 0] : Spacetime4) 2 = 0 := rfl
      have h3 : (![(L_pad : ℝ) * a_oct, 0, 0, 0] : Spacetime4) 3 = 0 := rfl
      rw [h0, h1, h2, h3]
      unfold lgasTorusWavevec4D
      field_simp [hL_pos.ne', ha.ne']
      ring
    have hdot_zero : (∑ μ : Fin 4,
          lgasTorusWavevec4D L_pad a_oct m μ * (0 : Spacetime4) μ) = 0 := by
      simp
    rw [hdot_per, hdot_zero]
    exact Real.cos_add_int_mul_two_pi 0 (lgasBrillouinCoord L_pad (m 0))
  · -- Global SU(2) conjugation invariance of single-link character:
    unfold gaugeTransform4D
    exact lgas_wilsonPlaq_conj (sunFaithfulGaugeCarrier 2 le_rfl) g₀ (U (0, 3))
  · -- Forged1: Elitzur single-link theorem on SUNGroup 2 over cube4 4:
    set F₂ := sunFaithfulGaugeCarrier 2 le_rfl
    let g₀ : Site4D (cube4 4) → SUNGroup 2 :=
      fun x ↦ if x = 0 then lgasSu2NegOne else 1
    have hsh_ne0 : shiftSite4D (0 : Site4D (cube4 4)) 3 ≠ 0 := by
      intro h
      have h3 := congrFun h 3
      dsimp only [shiftSite4D] at h3
      rw [Function.update_self] at h3
      exact absurd h3 (by decide)
    have hneg_plaq : ∀ u : SUNGroup 2,
        F₂.wilsonPlaq (lgasSu2NegOne * u) = -F₂.wilsonPlaq u := fun u ↦ by
      change (Matrix.trace (lgasSu2NegOne * u).1.1).re = -(Matrix.trace u.1.1).re
      rw [sun_coe_mul]
      change (Matrix.trace (-(1 : Matrix (Fin 2) (Fin 2) ℂ) * u.1.1)).re = _
      rw [Matrix.neg_mul, Matrix.one_mul, Matrix.trace_neg, Complex.neg_re]
    have hgt_link : ∀ U : Link4D (cube4 4) → SUNGroup 2,
        F₂.wilsonPlaq (gaugeTransform4D g₀ U (0, 3)) =
          (-1 : ℝ) * F₂.wilsonPlaq (U (0, 3)) := fun U ↦ by
      unfold gaugeTransform4D
      dsimp only [g₀]
      rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn rfl),
        ite_eq_right_iff.mpr fun h ↦ False.elim (hsh_ne0 h),
        inv_one, mul_one, hneg_plaq]
      ring
    have hinv := ymExpect4D_gauge_invariant (SUNGroup 2) (lgas_wilsonPlaq_conj F₂) β
      (cube4 4) (fun U ↦ F₂.wilsonPlaq (U (0, 3))) g₀
    have hlhs : (fun U : Link4D (cube4 4) → SUNGroup 2 ↦
          F₂.wilsonPlaq (gaugeTransform4D g₀ U (0, 3))) =
        fun U ↦ (-1 : ℝ) * F₂.wilsonPlaq (U (0, 3)) := funext hgt_link
    rw [hlhs,
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul (SUNGroup 2) F₂.wilsonPlaq β
        (cube4 4) (-1)] at hinv
    have hzero : ymExpect4D (SUNGroup 2) F₂.wilsonPlaq β (cube4 4)
        (fun U ↦ F₂.wilsonPlaq (U (0, 3))) = 0 := by linarith
    have hax_val : (fun U : Link4D (cube4 4) → SUNGroup 2 ↦
          F₂.wilsonPlaq (boxAxialGauge4D U 0 (0, 3))) =
        fun _ ↦ (2 : ℝ) * (1 : ℝ) := by
      funext U
      have h1 : boxAxialGauge4D U 0 (0, 3) = 1 :=
        (boxAxialGauge4D_gauge_and_tree_links_eq_one F₂.rep U 0).2.2.1 0
          (by unfold relBoxCoord4D; simp)
      have hp1 : F₂.wilsonPlaq 1 = 2 := by
        have hd : charPlaq (SUNGroup 2) F₂.rep 1 = ((2 : ℕ) : ℝ) :=
          charPlaq_one_dim F₂.rep
        change charPlaq (SUNGroup 2) F₂.rep 1 = 2
        rw [hd]
        norm_num
      rw [h1, hp1]; ring
    have htwo : ymExpect4D (SUNGroup 2) F₂.wilsonPlaq β (cube4 4)
        (fun U ↦ F₂.wilsonPlaq (boxAxialGauge4D U 0 (0, 3))) = 2 := by
      have h1_exp : ymExpect4D (SUNGroup 2) F₂.wilsonPlaq β (cube4 4) (fun _ ↦ 1) = 1 :=
        ymExpect4D_one (SUNGroup 2) (continuous_charPlaq (SUNGroup 2) F₂.rep) β (cube4 4)
      rw [hax_val,
        Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul (SUNGroup 2) F₂.wilsonPlaq β
          (cube4 4) 2,
        h1_exp]
      ring
    exact ⟨hzero, htwo⟩
  · -- Forged2: M = 2, R_B = 1 periodic flat toron zero-mode:
    have htree : IsBoxCombTreeZero 0 1 lgasToronZeroMode := by
      refine ⟨fun y _ _ hy3 ↦ ?_, fun y _ _ _ _ ↦ ?_,
        fun y _ _ _ _ _ ↦ ?_, fun y _ _ _ _ _ _ ↦ ?_⟩
      · unfold lgasToronZeroMode
        have hv0 : (y 3).val = 0 := by
          unfold relBoxCoord4D at hy3
          simp only [Pi.zero_apply, sub_zero] at hy3
          omega
        have hy_ne1 : y 3 ≠ 1 := by
          intro h1
          rw [h1] at hv0
          exact absurd hv0 (by decide)
        simp [hy_ne1]
      · unfold lgasToronZeroMode; simp
      · unfold lgasToronZeroMode; simp
      · unfold lgasToronZeroMode; simp
    have hcurl : ∀ p : Plaquette4D (cube4 2), linPlaqCurl lgasToronZeroMode p = 0 := by
      intro ⟨x, ⟨⟨μ, ν⟩, hμν⟩⟩
      have hμ3 : μ ≠ 3 := by
        intro h3; subst h3
        fin_cases ν <;> exact absurd hμν (by decide)
      have hsh3 : (shiftSite4D x μ) 3 = x 3 := by
        unfold shiftSite4D
        rw [Function.update_of_ne hμ3.symm]
      unfold linPlaqCurl lgasToronZeroMode
      simp [hμ3, hsh3]
    have hsum0 :
        ∑ p ∈ boxPlaqs4D 2 1 0, frobNorm (linPlaqCurl lgasToronZeroMode p) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      rw [hcurl p, frobNorm_zero, zero_pow two_ne_zero]
    have hrel_le : ∀ α : Fin 4,
        relBoxCoord4D (0 : Site4D (cube4 2)) (shiftSite4D 0 3) α ≤ 1 := by
      intro α
      unfold relBoxCoord4D
      have hlt :
          (shiftSite4D (0 : Site4D (cube4 2)) 3 α - (0 : Site4D (cube4 2)) α).val < 2 :=
        ZMod.val_lt _
      omega
    have hfrob2 : frobNorm (lgasToronZeroMode (shiftSite4D 0 3, 3)) ^ 2 = 2 := by
      have hval1 : lgasToronZeroMode (shiftSite4D 0 3, 3) = 1 := by
        have hcond : (3 : Fin 4) = 3 ∧
            (shiftSite4D (0 : Site4D (cube4 2)) 3) 3 = 1 :=
          ⟨rfl, by unfold shiftSite4D; rw [Function.update_self]; decide⟩
        unfold lgasToronZeroMode
        exact ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hcond)
      rw [hval1]
      unfold frobNorm frobInner
      rw [Matrix.conjTranspose_one, Matrix.mul_one, Matrix.trace_one, Fintype.card_fin]
      norm_num
    exact ⟨htree, hcurl, hsum0, hrel_le, hfrob2⟩
  · -- Forged3: r^8-without-log^2 saddle decay failure on Δ(r) = 1 / (r^8 * log(1 / r)):
    refine ⟨fun ε hε ↦ ?_, fun B ↦ ?_⟩
    · let L_e : ℝ := max 1 (1 / ε)
      have hLe_pos : 0 < L_e := lt_of_lt_of_le one_pos (le_max_left _ _)
      let r₀ : ℝ := Real.exp (-L_e)
      have hr₀_pos : 0 < r₀ := Real.exp_pos _
      refine ⟨r₀, hr₀_pos, fun r hr_pos hr_le ↦ ?_⟩
      have hinv_ge : Real.exp L_e ≤ 1 / r := by
        have hle' : r ≤ (Real.exp L_e)⁻¹ := by rwa [← Real.exp_neg]
        have h1 := one_div_le_one_div_of_le hr_pos hle'
        rwa [one_div, inv_inv] at h1
      have hlog_ge : L_e ≤ Real.log (1 / r) := by
        have h := Real.log_le_log (Real.exp_pos L_e) hinv_ge
        rwa [Real.log_exp] at h
      have hlog_pos : 0 < Real.log (1 / r) := lt_of_lt_of_le hLe_pos hlog_ge
      rw [abs_of_pos (by positivity)]
      have hsimp : r ^ 8 * (1 / (r ^ 8 * Real.log (1 / r))) = 1 / Real.log (1 / r) := by
        field_simp [hr_pos.ne', hlog_pos.ne']
      rw [hsimp]
      have hle_inv : 1 / Real.log (1 / r) ≤ 1 / L_e :=
        div_le_div_of_nonneg_left zero_le_one hLe_pos hlog_ge
      have hLe_ge : 1 / ε ≤ L_e := le_max_right _ _
      have hdiv_ε : 1 / L_e ≤ ε := by
        have h1 := div_le_div_of_nonneg_left zero_le_one (one_div_pos.mpr hε) hLe_ge
        rwa [one_div_one_div] at h1
      exact hle_inv.trans hdiv_ε
    · let M_b : ℝ := max 1 (B + 1)
      have hMb_pos : 0 < M_b := lt_of_lt_of_le one_pos (le_max_left _ _)
      let r : ℝ := Real.exp (-M_b)
      have hr_pos : 0 < r := Real.exp_pos _
      have hr_lt1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      have hinv_eq : 1 / r = Real.exp M_b := by
        dsimp only [r]
        rw [Real.exp_neg, one_div, inv_inv]
      have hlog_eq : Real.log (1 / r) = M_b := by rw [hinv_eq, Real.log_exp]
      refine ⟨r, hr_pos, hr_lt1, ?_⟩
      rw [hlog_eq, abs_of_pos (by positivity)]
      have hsimp : r ^ 8 * M_b ^ 2 * (1 / (r ^ 8 * M_b)) = M_b := by
        field_simp [hr_pos.ne', hMb_pos.ne']
      rw [hsimp]
      have hB_le : B + 1 ≤ M_b := le_max_right _ _
      linarith
  · -- Forged4: γ_ir = 1 linear divergence:
    refine ⟨fun k ↦ ?_, fun B ↦ ?_⟩
    · push_cast
      rw [add_sub_cancel_left, abs_one, one_pow, div_one]
    · refine ⟨Nat.floor (max 0 B) + 1, ?_⟩
      push_cast
      rw [sub_zero, abs_of_pos (by positivity)]
      have hlt := Nat.lt_floor_add_one (max 0 B)
      have hle : B ≤ max 0 B := le_max_right 0 B
      linarith

end

end Aperanton.LatticeGreenRiemannDiscretizationAndAxialSaddleDischarge4D
