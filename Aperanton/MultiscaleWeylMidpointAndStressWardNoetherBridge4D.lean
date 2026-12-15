/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVSourceCarryingRGAndWeylO4Weld4D
import Aperanton.CrossLayerLogRateAndCenteredSynthesisWeld4D
import Aperanton.MultiChannelEuclideanWardOPEAndCP104D
import Aperanton.CentreFluxSU2Sectors4D

/-!
# Mesoscopic `⌊√m⌋` Weyl-to-Midpoint `O(4)` / `hrot` Telescoping, Separated `linkHaar4D`
# Schwinger–Dyson Contact Cancellation, `O(a²)` Stress-Ward Bridge, and Spatial-Annulus
# Exponential-Cluster `hLocal_noether` Weld
# (`Aperanton.MultiscaleWeylMidpointAndStressWardNoetherBridge4D`)

Closes four non-overlapping analytical seams identified in the post-pipeline `MMCG3a` audit
(`hrot` multiscale Weyl-to-midpoint telescoping and `hLayer3B` `JW-3` Euclidean Ward +
spatial-cutoff local Noether normalization) using strictly `HEAD`-committed imports and `0%`
overlap with `MultiChannelLatticeUVAndCover4D` (`MCLU3`), `MultiChannelEuclideanWardOPEAndCP104D`
(`MEWO1`–`MEWO4`), and `RotationalPythagoreanAndContinuumO4Bridge4D` (`RPCO1`–`RPCO4`).

## Classical Attribution (`W = 0`)

Discrete renormalization-group harmonic product bounds, elementary Lipschitz quadrature on
separated configuration shells, Haar left-invariance Schwinger–Dyson identities, and
polynomial-times-exponential spatial boundary decay carry classical credit `W = 0`.
No proof holes, no added postulates, no kernel-bypass evaluators.

## Summary of Proved Results (`MWWN1`–`MWWN4`)

1. **`MWWN1` (`mesoSqrtOctave`, `mesoSqrtOctave_weyl_and_spacing_tendsto_zero`):**
   Resolves the two-scale tension at fixed macroscopic separation `|x_0 - x_1| ≥ δ > 0`
   (where a fixed coarse octave `s₀` leaves `O(a_{s₀}²) ≠ 0` anisotropy while `s₀ = m`
   leaves zero RG steps for dimension-4 Weyl contraction): on the concrete mesoscopic octave
   `mesoSqrtOctave m := Nat.sqrt m`:
   * `mesoSqrtOctave m ≤ m`, `Tendsto mesoSqrtOctave atTop atTop`, and for every `1 ≤ s_shift`,
     `((mesoSqrtOctave m + s_shift : ℕ) : ℝ) / ((m + s_shift : ℕ) : ℝ) → 0`;
   * The mesoscopic coarse spacing `a_meso m := twoLoopSpacing ℓ_conf M₀ (mesoSqrtOctave m)`
     satisfies `0 < a_meso m`, `a_meso m → 0`, and `(a_meso m)² → 0`;
   * Simultaneously, for every `0 < α` and `1 ≤ s_shift` (and explicitly at the 1-loop 4D
     Yang–Mills Weyl ratio `α = 7 / 11`, `s_shift = 1`),
     `∏ s ∈ Finset.Ico (mesoSqrtOctave m) m, weylStepFactor α s_shift s → 0`;
   * Exact `(1 / 16)^{m - mesoSqrtOctave m}` canonical cube-scale cancellation (`USCW3a`) holds
     at every `m : ℕ` with zero `16^m` fine-volume factor.

2. **`MWWN2` (`multiscale_weyl_telescoping_to_o4Haar_and_hrot`,
   `twoPoint_mesoWeyl_twoPointRadialAF_implies_hrot`):**
   Combines `MWWN1` with cutoff-free shell-Lipschitz quadrature (for arbitrary scale sequence
   `Z_sc : ℕ → ℝ`): whenever `siteCorrSites` telescopes through an intermediate mesoscopic
   observable `M_meso m n` at octave `mesoSqrtOctave m` with fine-to-mesoscopic Weyl error
   `C_weyl * (∏_{s ∈ Ico (mesoSqrtOctave m) m} weylStepFactor (7 / 11) s_shift s) + η_uv m`
   and mesoscopic-to-continuum coarse discretization error `C_disc * (a_meso m)² + η_ir m`
   against a shell-Lipschitz `O(4)`-invariant kernel `K_iso m`, proves BOTH
   `‖latticeSchwinger - o4HaarIsoSchwinger‖ → 0` (`2 ≤ k`) AND cover `hrot` for all
   `k : ℕ`, specializing at `k = 2` directly to `twoPointRadialAF c_AF` with zero `C²`
   diagonal cutoff.

3. **`MWWN3` (`su2_linkHaar4D_schwingerDyson_disjoint_vs_coincident_plaquette`,
   `strictTimeOrdered_euclid_ward_of_sublinear_symDiffStress`):**
   * On genuine 4D `SU2Group` `linkHaar4D` / `ymExpect4D` (`cube4 L`, `2 ≤ L`), proves two-sided
     Schwinger–Dyson contact dichotomy: a separated spectator plaquette (`z_spec 2 ≠ 0`) has
     **identically zero** `linkMul (0, 0) g` contact term at **every** `β : ℝ`, whereas the
     coincident plaquette (`z_spec = 0`) at `g = su2NegOne`, `β = 0` yields `-2 ≠ 0` (`Forged1`
     target).
   * Identifies `slotDirDerivOffDiag = offDiagSlotDirDeriv` (`Subtype.ext rfl`) and proves
     (`hoffB`-free, using compact support of `OffDiagSchwartzSubmodule`) that any `o(a_k)`
     (in particular `O(a_k²)`) bound on the unrescaled symmetric stress difference expectation
     across strictly time-ordered separated configurations directly discharges `CLLC4`'s
     `offDiagSlotDirDeriv` `hEuclid_ward` (`L3375–3380`).

4. **`MWWN4` (`slab_annulus_exp_cluster_welds_mewo_to_local_noether`):**
   Composes `MEWO1`'s `euclidean_stress_slab_plus_annulus_decomposition` across `R_idx : ℕ` with
   unconditional polynomial-surface × exponential-gap decay
   `((R_idx : ℝ) + 3) ^ p_pol * Real.exp (-Δ_full * ((R_idx : ℝ) - R₀)) → 0`
   (`0 < Δ_full`, sharply contrasted with `Δ_full = 0` where terms stay `≥ 3` for
   `1 ≤ p_pol`), discharging both the Euclidean slab-to-contact limit and `CLLC4` / `MGFW3`'s
   exact `mcGNSState` `hLocal_noether` (`L3477–3496`) from exponential spatial-annulus
   clustering.


## From which hypotheses
Each statement takes the hypotheses it names.

## Origin
A text of the working directory, compiled against the library and entered on 2026-12-14:
folder `STDLIB/build/aperanton/brain_2026-11-25/7f0905c5-3870/scratch/wall12_specialist/_exo2_chk`,
file `MultiscaleWeylMidpointAndStressWardNoetherBridge4D.lean`.
-/

set_option autoImplicit false

namespace Aperanton.MultiscaleWeylMidpointAndStressWardNoetherBridge4D

open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators InnerProductSpace
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe Aperanton.Psychrotes
open Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecSmearedField4D Aperanton.ClaySpecCellReflection4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.AnisotropyDim6Suppression4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.RescaledPythagoreanRotLimit4D
open Aperanton.FaithfulRescaledCubeField4D
open Aperanton.UVPropagatorAndAnisotropySymanzik4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.UVCurvedCollarAndLatticeAF4D
open Aperanton.UVMultiscaleCollarAndSymanzikAF4D
open Aperanton.UVSourceCarryingRGAndWeylO4Weld4D
open Aperanton.RadialTwoPointAndStressWard4D
open Aperanton.GaugeCurvatureDualAndStress4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelOffDiagExtraction4D
open Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D
open Aperanton.MultiChannelEuclideanWardOPEAndCP104D
open Aperanton.PlaquetteFourthCumulant4D
open Aperanton.CentreFluxSU2Sectors4D
open Aperanton.SUNCompactSimpleLieGroup4D

/-! ## Section 1 (`MWWN1`): Mesoscopic `⌊√m⌋` Octave Simultaneous Weyl Contraction and
    Coarse-Spacing Discretization Decay -/

/-- Concrete mesoscopic RG octave `⌊√m⌋` interpolating between the fine bare UV rung `m`
    and fixed macroscopic physical separations `|x_0 - x_1| ≥ δ > 0`. -/
def mesoSqrtOctave (m : ℕ) : ℕ :=
  Nat.sqrt m

private lemma mesoSqrtOctave_nat_mul_le (s_shift N m : ℕ)
    (hm : N * (N + s_shift) ≤ m) :
    N * (mesoSqrtOctave m + s_shift) ≤ 2 * (m + s_shift) := by
  unfold mesoSqrtOctave
  by_cases hle : Nat.sqrt m ≤ N
  · have h1 : N * (Nat.sqrt m + s_shift) ≤ N * (N + s_shift) :=
      Nat.mul_le_mul_left N (Nat.add_le_add_right hle s_shift)
    omega
  · have hgt : N ≤ Nat.sqrt m := Nat.le_of_lt (Nat.lt_of_not_ge hle)
    have hmul1 : N * Nat.sqrt m ≤ m :=
      (Nat.mul_le_mul_right (Nat.sqrt m) hgt).trans (Nat.sqrt_le m)
    have hmul2 : N * s_shift ≤ m := by
      have hsub : N * s_shift ≤ N * (N + s_shift) :=
        Nat.mul_le_mul_left N (Nat.le_add_left s_shift N)
      exact hsub.trans hm
    rw [Nat.left_distrib]
    omega

noncomputable section

/-- **MWWN1 (`mesoSqrtOctave_weyl_and_spacing_tendsto_zero`):**
    Simultaneous fine-to-mesoscopic 1-loop Weyl contraction AND mesoscopic-to-continuum
    `O(a_meso²)` discretization decay along `mesoSqrtOctave m := Nat.sqrt m`:
    1. `mesoSqrtOctave m ≤ m` and `Tendsto mesoSqrtOctave atTop atTop`;
    2. For every `1 ≤ s_shift`,
       `((mesoSqrtOctave m + s_shift : ℕ) : ℝ) / ((m + s_shift : ℕ) : ℝ) → 0`;
    3. For `0 < ℓ_conf` and `[NeZero M₀]`,
       `a_meso m := twoLoopSpacing ℓ_conf M₀ (mesoSqrtOctave m)`
       satisfies `0 < a_meso m`, `a_meso m → 0`, and `(a_meso m)² → 0`;
    4. For every `0 < α` and `1 ≤ s_shift`, eventually
       `0 ≤ ∏_{Ico} weylStepFactor α s_shift` and
       `∏_{Ico} weylStepFactor α s_shift ≤ ((mesoSqrtOctave m + s_shift) / (m + s_shift))^α`,
       and the product tends to `0`;
    5. At the 1-loop 4D Yang–Mills Weyl exponent `α = 7 / 11`, `s_shift = 1`, the bound holds
       for **every** `m : ℕ` and tends to `0`;
    6. Exact `(1 / 16)^{m - mesoSqrtOctave m}` canonical cube-scale cancellation (`USCW3a`). -/
theorem mesoSqrtOctave_weyl_and_spacing_tendsto_zero
    {c_R ℓ_conf : ℝ} (hcR : 0 < c_R) (hℓ : 0 < ℓ_conf)
    (M₀ : ℕ) [NeZero M₀] {α : ℝ} (hα : 0 < α)
    {s_shift : ℕ} (hsh : 1 ≤ s_shift) (C_sad M_s : ℝ) :
    (∀ m : ℕ, mesoSqrtOctave m ≤ m) ∧
    Tendsto mesoSqrtOctave atTop atTop ∧
    Tendsto (fun m : ℕ ↦
      ((mesoSqrtOctave m + s_shift : ℕ) : ℝ) / ((m + s_shift : ℕ) : ℝ))
      atTop (𝓝 0) ∧
    (∀ m : ℕ, 0 < twoLoopSpacing ℓ_conf M₀ (mesoSqrtOctave m)) ∧
    Tendsto (fun m : ℕ ↦ twoLoopSpacing ℓ_conf M₀ (mesoSqrtOctave m)) atTop (𝓝 0) ∧
    Tendsto (fun m : ℕ ↦ (twoLoopSpacing ℓ_conf M₀ (mesoSqrtOctave m)) ^ 2)
      atTop (𝓝 0) ∧
    (∀ᶠ m : ℕ in atTop,
      0 ≤ (∏ s ∈ Finset.Ico (mesoSqrtOctave m) m, weylStepFactor α s_shift s) ∧
      (∏ s ∈ Finset.Ico (mesoSqrtOctave m) m, weylStepFactor α s_shift s) ≤
        Real.rpow
          (((mesoSqrtOctave m + s_shift : ℕ) : ℝ) / ((m + s_shift : ℕ) : ℝ)) α) ∧
    Tendsto (fun m : ℕ ↦
      ∏ s ∈ Finset.Ico (mesoSqrtOctave m) m, weylStepFactor α s_shift s)
      atTop (𝓝 0) ∧
    (∀ m : ℕ,
      0 ≤ (∏ s ∈ Finset.Ico (mesoSqrtOctave m) m, weylStepFactor (7 / 11 : ℝ) 1 s) ∧
      (∏ s ∈ Finset.Ico (mesoSqrtOctave m) m, weylStepFactor (7 / 11 : ℝ) 1 s) ≤
        Real.rpow
          (((mesoSqrtOctave m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) (7 / 11 : ℝ)) ∧
    Tendsto (fun m : ℕ ↦
      ∏ s ∈ Finset.Ico (mesoSqrtOctave m) m, weylStepFactor (7 / 11 : ℝ) 1 s)
      atTop (𝓝 0) ∧
    (∀ m : ℕ,
      canonicalCubeScale c_R (twoLoopSpacing ℓ_conf M₀) m *
        (C_sad * ((1 / 16 : ℝ)) ^ (m - mesoSqrtOctave m) * M_s ^ 2) =
      c_R⁻¹ * C_sad *
        ((twoLoopSpacing ℓ_conf M₀ (mesoSqrtOctave m))⁻¹) ^ 4 * M_s ^ 2) := by
  have hle_self : ∀ m : ℕ, mesoSqrtOctave m ≤ m := fun m ↦ Nat.sqrt_le_self m
  have hmeso_top : Tendsto mesoSqrtOctave atTop atTop := by
    rw [tendsto_atTop]
    intro B
    refine eventually_atTop.mpr ⟨B * B, fun m hm ↦ ?_⟩
    exact Nat.le_sqrt.mpr hm
  have hrat_any : ∀ {sh : ℕ}, 1 ≤ sh →
      Tendsto (fun m : ℕ ↦ ((mesoSqrtOctave m + sh : ℕ) : ℝ) / ((m + sh : ℕ) : ℝ))
        atTop (𝓝 0) := by
    intro sh hsh_ge1
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN_gt⟩ := exists_nat_gt (2 / ε + 1)
    have hN_pos : (0 : ℝ) < (N : ℝ) := lt_trans (by positivity) hN_gt
    refine ⟨N * (N + sh), fun m hm ↦ ?_⟩
    have hm_pos : (0 : ℝ) < ((m + sh : ℕ) : ℝ) := by
      have : 0 < m + sh := by omega
      exact_mod_cast this
    have hnn : 0 ≤ ((mesoSqrtOctave m + sh : ℕ) : ℝ) / ((m + sh : ℕ) : ℝ) := by
      positivity
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    have hnat := mesoSqrtOctave_nat_mul_le sh N m hm
    have hreal : (N : ℝ) * ((mesoSqrtOctave m + sh : ℕ) : ℝ) ≤
        2 * ((m + sh : ℕ) : ℝ) := by exact_mod_cast hnat
    have hdiv_le : ((mesoSqrtOctave m + sh : ℕ) : ℝ) / ((m + sh : ℕ) : ℝ) ≤
        2 / (N : ℝ) := by
      rw [div_le_div_iff₀ hm_pos hN_pos, mul_comm]
      exact hreal
    have h2N_lt : 2 / (N : ℝ) < ε := by
      rw [div_lt_iff₀ hN_pos, mul_comm]
      have hmul : (2 / ε) * ε < (N : ℝ) * ε :=
        mul_lt_mul_of_pos_right (by linarith [hN_gt]) hε
      rwa [div_mul_cancel₀ 2 hε.ne'] at hmul
    exact lt_of_le_of_lt hdiv_le h2N_lt
  have hrat_sh := hrat_any hsh
  have hM₀_pos : 0 < M₀ := Nat.pos_of_ne_zero (NeZero.ne M₀)
  obtain ⟨ha_pos, -, -, ha_zero⟩ := twoLoopSpacing_properties hℓ hM₀_pos
  have ha_meso_pos : ∀ m : ℕ, 0 < twoLoopSpacing ℓ_conf M₀ (mesoSqrtOctave m) :=
    fun m ↦ ha_pos (mesoSqrtOctave m)
  have ha_meso_zero : Tendsto (fun m : ℕ ↦ twoLoopSpacing ℓ_conf M₀ (mesoSqrtOctave m))
      atTop (𝓝 0) := ha_zero.comp hmeso_top
  have ha_meso_sq : Tendsto
      (fun m : ℕ ↦ (twoLoopSpacing ℓ_conf M₀ (mesoSqrtOctave m)) ^ 2) atTop (𝓝 0) := by
    have h := ha_meso_zero.pow 2
    rwa [zero_pow two_ne_zero] at h
  -- Eventual Weyl product bound for arbitrary `0 < α`:
  obtain ⟨S_α, hS_α⟩ := exists_nat_gt α
  have hev_α : ∀ᶠ m : ℕ in atTop, S_α ≤ mesoSqrtOctave m :=
    hmeso_top.eventually (eventually_ge_atTop S_α)
  have hev_weyl : ∀ᶠ m : ℕ in atTop,
      0 ≤ (∏ s ∈ Finset.Ico (mesoSqrtOctave m) m, weylStepFactor α s_shift s) ∧
      (∏ s ∈ Finset.Ico (mesoSqrtOctave m) m, weylStepFactor α s_shift s) ≤
        Real.rpow
          (((mesoSqrtOctave m + s_shift : ℕ) : ℝ) / ((m + s_shift : ℕ) : ℝ)) α := by
    filter_upwards [hev_α] with m hm
    have hα_le : α ≤ ((mesoSqrtOctave m + s_shift : ℕ) : ℝ) := by
      have hcast : (S_α : ℝ) ≤ ((mesoSqrtOctave m + s_shift : ℕ) : ℝ) := by
        exact_mod_cast (hm.trans (Nat.le_add_right _ _))
      exact hS_α.le.trans hcast
    exact weyl_anomalous_dim_contraction_le_rpow hα hsh hα_le (hle_self m)
  have hrpow_zero : ∀ {β_exp : ℝ}, 0 < β_exp → ∀ {sh : ℕ}, 1 ≤ sh →
      Tendsto (fun m : ℕ ↦
        Real.rpow (((mesoSqrtOctave m + sh : ℕ) : ℝ) / ((m + sh : ℕ) : ℝ)) β_exp)
        atTop (𝓝 0) := by
    intro β_exp hβ sh hsh1
    have hcont : ContinuousAt (fun x : ℝ ↦ Real.rpow x β_exp) 0 :=
      Real.continuousAt_rpow_const 0 β_exp (Or.inr hβ.le)
    have h := hcont.tendsto.comp (hrat_any hsh1)
    change Tendsto _ atTop (𝓝 ((0 : ℝ) ^ β_exp)) at h
    rwa [Real.zero_rpow hβ.ne'] at h
  have hweyl_zero : Tendsto (fun m : ℕ ↦
      ∏ s ∈ Finset.Ico (mesoSqrtOctave m) m, weylStepFactor α s_shift s)
      atTop (𝓝 0) :=
    squeeze_zero' (hev_weyl.mono fun _ h ↦ h.1)
      (hev_weyl.mono fun _ h ↦ h.2) (hrpow_zero hα hsh)
  -- Global `∀ m` 1-loop 4D Yang-Mills (`α = 7 / 11`, `s_shift = 1`) bound:
  have h711_all : ∀ m : ℕ,
      0 ≤ (∏ s ∈ Finset.Ico (mesoSqrtOctave m) m, weylStepFactor (7 / 11 : ℝ) 1 s) ∧
      (∏ s ∈ Finset.Ico (mesoSqrtOctave m) m, weylStepFactor (7 / 11 : ℝ) 1 s) ≤
        Real.rpow
          (((mesoSqrtOctave m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) (7 / 11 : ℝ) := by
    intro m
    have h711_le : (7 / 11 : ℝ) ≤ ((mesoSqrtOctave m + 1 : ℕ) : ℝ) := by
      have h1 : (1 : ℝ) ≤ ((mesoSqrtOctave m + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_pos (mesoSqrtOctave m)
      linarith
    exact weyl_anomalous_dim_contraction_le_rpow (by norm_num : (0 : ℝ) < 7 / 11)
      le_rfl h711_le (hle_self m)
  have h711_zero : Tendsto (fun m : ℕ ↦
      ∏ s ∈ Finset.Ico (mesoSqrtOctave m) m, weylStepFactor (7 / 11 : ℝ) 1 s)
      atTop (𝓝 0) :=
    squeeze_zero (fun m ↦ (h711_all m).1) (fun m ↦ (h711_all m).2)
      (hrpow_zero (by norm_num : (0 : ℝ) < 7 / 11) le_rfl)
  refine ⟨hle_self, hmeso_top, hrat_sh, ha_meso_pos, ha_meso_zero, ha_meso_sq,
    hev_weyl, hweyl_zero, h711_all, h711_zero, fun m ↦ ?_⟩
  exact dyadic_curvSq_step_cancels_canonicalCubeScale hcR hℓ M₀ C_sad M_s (hle_self m)

/-! ## Section 2 (`MWWN2`): Multiscale Weyl-Telescoped Midpoint-to-`O(4)` / `hrot` Bridge -/

private lemma o4EquivN_norm_le_two_mwwn (k : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ)
    (x : SpacetimeN k) :
    ‖o4EquivN k Q x‖ ≤ 2 * ‖x‖ := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg zero_le_two (norm_nonneg x))]
  intro i
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg zero_le_two (norm_nonneg x))]
  intro μ
  rw [Real.norm_eq_abs]
  have hxi_sq : ∀ ν : Fin 4, (x i ν) ^ 2 ≤ ‖x‖ ^ 2 := fun ν ↦ by
    have h1 : |x i ν| ≤ ‖x‖ := by
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm (x i) ν).trans (norm_le_pi_norm x i)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hnorm4 : euclidNormSq4 (o4EquivN k Q x i) ≤ 4 * ‖x‖ ^ 2 := by
    change euclidNormSq4 (o4Equiv4 Q (x i)) ≤ 4 * ‖x‖ ^ 2
    rw [euclidNormSq4_o4Equiv4]
    unfold euclidNormSq4
    simp only [Fin.sum_univ_four]
    linarith [hxi_sq 0, hxi_sq 1, hxi_sq 2, hxi_sq 3]
  have hμ_sq : (o4EquivN k Q x i μ) ^ 2 ≤ (2 * ‖x‖) ^ 2 := by
    have hs : (o4EquivN k Q x i μ) ^ 2 ≤ euclidNormSq4 (o4EquivN k Q x i) :=
      Finset.single_le_sum (fun α _ ↦ sq_nonneg _) (Finset.mem_univ μ)
    linarith [hs.trans hnorm4, show (2 * ‖x‖) ^ 2 = 4 * ‖x‖ ^ 2 by ring]
  exact abs_le.mpr (abs_le_of_sq_le_sq' hμ_sq (by positivity))

private lemma cellIdx_gridMidpointN_mwwn {a : ℝ} (ha : 0 < a) (k : ℕ)
    (n : Fin k → Fin 4 → ℤ) :
    cellIdx a k (gridMidpointN a k n) = n := by
  funext i μ
  change ⌊(((n i μ : ℝ) + 1 / 2) * a) / a⌋ = n i μ
  rw [mul_div_cancel_right₀ _ ha.ne']
  exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩

private lemma shell_and_ball_step_mwwn {k : ℕ} {a_m δ R_s R_q : ℝ}
    (ha_pos : 0 < a_m) (ha_le1 : a_m ≤ 1) (ha_leδ : a_m ≤ δ / 8)
    (hRs_pos : 0 < R_s) (hRq_ge : 2 * R_s + 2 ≤ R_q)
    {x y : SpacetimeN k} (hxy : ‖x - y‖ ≤ a_m / 2)
    (hx_sh : x ∈ offDiagShell4D k δ)
    (hx_sq : ∀ i : Fin k, euclidNormSq4 (x i) ≤ R_s ^ 2) :
    y ∈ offDiagShell4D k (δ / 2) ∧
    (∀ i : Fin k, euclidNormSq4 (y i) ≤ (2 * R_s + 2) ^ 2) ∧
    y ∈ ballN k R_q := by
  have hcoord : ∀ (p : Fin k) (μ : Fin 4), |y p μ - x p μ| ≤ a_m / 2 := fun p μ ↦ by
    rw [abs_sub_comm, ← Real.norm_eq_abs]
    exact ((norm_le_pi_norm ((x - y) p) μ).trans (norm_le_pi_norm (x - y) p)).trans hxy
  have hsq2_aux : ∀ a b : ℝ, (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := fun a b ↦ by
    have h0 : 0 ≤ (a - b) ^ 2 := sq_nonneg (a - b)
    have hid : 2 * a ^ 2 + 2 * b ^ 2 - (a + b) ^ 2 = (a - b) ^ 2 := by ring
    linarith
  have hsq_2R : ∀ i : Fin k, euclidNormSq4 (y i) ≤ (2 * R_s + 2) ^ 2 := fun i ↦ by
    have herr_sq : euclidNormSq4 (y i - x i) ≤ a_m ^ 2 := by
      have hc : ∀ μ : Fin 4, ((y i - x i) μ) ^ 2 ≤ a_m ^ 2 / 4 := fun μ ↦ by
        have h1 : ((y i - x i) μ) ^ 2 ≤ (a_m / 2) ^ 2 := by
          rw [Pi.sub_apply, ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hcoord i μ) 2
        exact h1.trans_eq (by ring)
      unfold euclidNormSq4
      simp only [Fin.sum_univ_four]
      linarith [hc 0, hc 1, hc 2, hc 3]
    have hsplit : y i = x i + (y i - x i) := by
      funext μ; simp only [Pi.add_apply, Pi.sub_apply]; ring
    have h2 : euclidNormSq4 (x i + (y i - x i)) ≤
        2 * euclidNormSq4 (x i) + 2 * euclidNormSq4 (y i - x i) := by
      unfold euclidNormSq4
      simp only [Fin.sum_univ_four, Pi.add_apply]
      linarith [hsq2_aux (x i 0) ((y i - x i) 0), hsq2_aux (x i 1) ((y i - x i) 1),
        hsq2_aux (x i 2) ((y i - x i) 2), hsq2_aux (x i 3) ((y i - x i) 3)]
    rw [← hsplit] at h2
    have hxi := hx_sq i
    have ha_sq1 : a_m ^ 2 ≤ 1 := pow_le_one₀ ha_pos.le ha_le1
    have h2R_exp : (2 * R_s + 2) ^ 2 = 4 * R_s ^ 2 + 8 * R_s + 4 := by ring
    rw [h2R_exp]
    linarith [sq_nonneg R_s, hRs_pos]
  have hsh_half : y ∈ offDiagShell4D k (δ / 2) := by
    intro i j hij
    have herr_sq : euclidNormSq4 ((x i - x j) - (y i - y j)) ≤ 4 * a_m ^ 2 := by
      have hc : ∀ μ : Fin 4, (((x i - x j) - (y i - y j)) μ) ^ 2 ≤ a_m ^ 2 := fun μ ↦ by
        have heq : ((x i - x j) - (y i - y j)) μ =
            (y j μ - x j μ) - (y i μ - x i μ) := by
          simp only [Pi.sub_apply]; ring
        rw [heq]
        have habs : |(y j μ - x j μ) - (y i μ - x i μ)| ≤ a_m :=
          (abs_sub _ _).trans (by linarith [hcoord j μ, hcoord i μ])
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      unfold euclidNormSq4
      simp only [Fin.sum_univ_four]
      linarith [hc 0, hc 1, hc 2, hc 3]
    have hsplit : x i - x j = (y i - y j) + ((x i - x j) - (y i - y j)) := by
      funext μ; simp only [Pi.add_apply, Pi.sub_apply]; ring
    have h2 : euclidNormSq4 ((y i - y j) + ((x i - x j) - (y i - y j))) ≤
        2 * euclidNormSq4 (y i - y j) + 2 * euclidNormSq4 ((x i - x j) - (y i - y j)) := by
      unfold euclidNormSq4
      simp only [Fin.sum_univ_four, Pi.add_apply]
      linarith [hsq2_aux ((y i - y j) 0) (((x i - x j) - (y i - y j)) 0),
        hsq2_aux ((y i - y j) 1) (((x i - x j) - (y i - y j)) 1),
        hsq2_aux ((y i - y j) 2) (((x i - x j) - (y i - y j)) 2),
        hsq2_aux ((y i - y j) 3) (((x i - x j) - (y i - y j)) 3)]
    rw [← hsplit] at h2
    have hx_ij : δ ^ 2 ≤ euclidNormSq4 (x i - x j) := hx_sh i j hij
    have ha_sq : a_m ^ 2 ≤ δ ^ 2 / 64 :=
      (pow_le_pow_left₀ ha_pos.le ha_leδ 2).trans_eq (by ring)
    have hd4 : (δ / 2) ^ 2 = δ ^ 2 / 4 := by ring
    rw [hd4]
    linarith [sq_nonneg δ]
  refine ⟨hsh_half, hsq_2R, fun i ↦ ?_⟩
  exact (hsq_2R i).trans (pow_le_pow_left₀ (by positivity) hRq_ge 2)

private lemma isOffDiagWithSep_schwartzO4N_mwwn (k : ℕ)
    (Q : Matrix.orthogonalGroup (Fin 4) ℝ) {δ R_s : ℝ}
    {F : SchwartzMap (SpacetimeN k) ℂ} (hsep : IsOffDiagWithSep k δ R_s F) :
    IsOffDiagWithSep k δ R_s (schwartzO4N k Q F) := by
  refine ⟨hsep.1, hsep.2.1, fun x hx ↦ ?_⟩
  have hF_ne : F (o4EquivN k Q x) ≠ 0 := hx
  obtain ⟨hb, hs⟩ := hsep.2.2 _ hF_ne
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [← euclidNormSq4_o4Equiv4 Q (x i)]; exact hb i
  · have hsub : o4EquivN k Q x i - o4EquivN k Q x j =
        o4Equiv4 Q (x i - x j) := by
      change o4Equiv4 Q (x i) - o4Equiv4 Q (x j) = o4Equiv4 Q (x i - x j)
      exact ((o4Equiv4 Q).map_sub (x i) (x j)).symm
    have hij_s := hs i j hij
    rwa [hsub, euclidNormSq4_o4Equiv4] at hij_s

private lemma continuousOn_of_lipschitz_mwwn {k : ℕ} {S_dom : Set (SpacetimeN k)}
    {K_fn : SpacetimeN k → ℝ} {L_K : ℝ} (hLK_nn : 0 ≤ L_K)
    (hlip : ∀ x ∈ S_dom, ∀ y ∈ S_dom, |K_fn x - K_fn y| ≤ L_K * ‖x - y‖) :
    ContinuousOn K_fn S_dom := by
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  let δ_c : ℝ := ε / (L_K + 1)
  have hδ_pos : 0 < δ_c := div_pos hε (by linarith)
  refine ⟨δ_c, hδ_pos, fun y hy hdist ↦ ?_⟩
  rw [Real.dist_eq]
  rw [dist_eq_norm] at hdist
  calc |K_fn y - K_fn x|
      ≤ L_K * ‖y - x‖ := hlip y hy x hx
    _ ≤ (L_K + 1) * ‖y - x‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (L_K + 1) * δ_c := mul_lt_mul_of_pos_left hdist (by linarith)
    _ = ε := mul_div_cancel₀ ε (by linarith)

private lemma single_order_shell_lipschitz_o4Haar_zero_mwwn
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    (Z_sc β_sc : ℕ → ℝ) (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop)
    (k : ℕ) {δ R_s : ℝ} (F_s : OffDiagSchwartzSubmodule k)
    (hsep : IsOffDiagWithSep k δ R_s F_s.1)
    (hoff_half : ∃ B_shell : ℝ, 0 ≤ B_shell ∧ ∀ᶠ m : ℕ in atTop,
      ∀ x ∈ offDiagShell4D k (δ / 2),
        x ∈ ballN k ((twoLoopTorusSide M₀ K m : ℝ) * twoLoopSpacing ℓ_conf M₀ m / 4) →
        |siteCorr F_sc.wilsonPlaq (β_sc m)
          (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
          (faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m)
            (cube4 (twoLoopTorusSide M₀ K m))) k x| ≤ B_shell)
    (K_iso : ℕ → SpacetimeN k → ℝ) (B_K L_K ε_mid : ℕ → ℝ)
    (hBK_nn : ∀ m : ℕ, 0 ≤ B_K m) (hLK_nn : ∀ m : ℕ, 0 ≤ L_K m)
    (hε_nn : ∀ m : ℕ, 0 ≤ ε_mid m)
    (hBK_zero : Tendsto (fun m : ℕ ↦ B_K m * twoLoopSpacing ℓ_conf M₀ m) atTop (𝓝 0))
    (hLK_zero : Tendsto (fun m : ℕ ↦ L_K m * twoLoopSpacing ℓ_conf M₀ m) atTop (𝓝 0))
    (hε_zero : Tendsto ε_mid atTop (𝓝 0))
    (hK_inv : ∀ (m : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (x : SpacetimeN k),
      K_iso m (o4EquivN k Q x) = K_iso m x)
    (hev_mid : ∀ᶠ m : ℕ in atTop,
      let a_m := twoLoopSpacing ℓ_conf M₀ m
      let N_m := twoLoopTorusSide M₀ K m
      let φ_m := faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m) (cube4 N_m)
      let S_dom := {z : SpacetimeN k | z ∈ offDiagShell4D k (δ / 2) ∧
        ∀ i : Fin k, euclidNormSq4 (z i) ≤ (2 * R_s + 2) ^ 2}
      (∀ x ∈ S_dom, |K_iso m x| ≤ B_K m) ∧
      (∀ x ∈ S_dom, ∀ y ∈ S_dom, |K_iso m x - K_iso m y| ≤ L_K m * ‖x - y‖) ∧
      (∀ n : Fin k → Fin 4 → ℤ,
        gridMidpointN a_m k n ∈ offDiagShell4D k (δ / 2) →
        (∀ i : Fin k, euclidNormSq4 (gridMidpointN a_m k n i) ≤ (2 * R_s + 2) ^ 2) →
        |siteCorrSites F_sc.wilsonPlaq (β_sc m) (cube4 N_m) φ_m k
            (fun i ↦ idxSite (cube4 N_m) (n i)) -
          K_iso m (gridMidpointN a_m k n)| ≤ ε_mid m)) :
    Tendsto (fun m : ℕ ↦
      let a_m := twoLoopSpacing ℓ_conf M₀ m
      let φ_m := faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m)
        (cube4 (twoLoopTorusSide M₀ K m))
      ‖latticeSchwinger F_sc.wilsonPlaq (β_sc m)
          (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m k F_s.1 -
        o4HaarIsoSchwinger F_sc.wilsonPlaq (β_sc m)
          (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m k F_s.1‖)
      atTop (𝓝 0) := by
  have hδ_pos : 0 < δ := hsep.1
  have hRs_pos : 0 < R_s := hsep.2.1
  have hM₀_pos : 0 < M₀ := Nat.pos_of_ne_zero (NeZero.ne M₀)
  obtain ⟨ha_pos, -, -, ha_zero⟩ := twoLoopSpacing_properties hℓ hM₀_pos
  obtain ⟨B_shell, hB_nn, hev_shell⟩ := hoff_half
  set M_sup_F : ℝ := max ((SchwartzMap.seminorm ℂ 0 0) F_s.1) 0
  have hMsup_nn : 0 ≤ M_sup_F := le_max_right _ 0
  have hF_pt_bdd : ∀ y : SpacetimeN k, ‖F_s.1 y‖ ≤ M_sup_F := fun y ↦
    (SchwartzMap.norm_le_seminorm ℂ F_s.1 y).trans (le_max_left _ 0)
  have hF_cd : ContDiff ℝ (2 : ℕ) (fun w : SpacetimeN k ↦ F_s.1 w) :=
    F_s.1.smooth'.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  have hF_diff : Differentiable ℝ (fun w : SpacetimeN k ↦ F_s.1 w) :=
    hF_cd.differentiable two_ne_zero
  have hf1_cont : Continuous (fderiv ℝ (fun w : SpacetimeN k ↦ F_s.1 w)) :=
    (hF_cd.fderiv_right (show (1 : WithTop ℕ∞) + 1 ≤ (2 : ℕ) by norm_num)).continuous
  have hF_supp_R : ∀ w : SpacetimeN k, F_s.1 w ≠ 0 → ‖w‖ ≤ R_s := by
    intro w hw
    have hb := (hsep.2.2 w hw).1
    rw [pi_norm_le_iff_of_nonneg hRs_pos.le]; intro i
    rw [pi_norm_le_iff_of_nonneg hRs_pos.le]; intro μ
    rw [Real.norm_eq_abs]
    have hμ := (Finset.single_le_sum (fun α _ ↦ sq_nonneg (w i α))
      (Finset.mem_univ μ)).trans (hb i)
    exact abs_le.mpr (abs_le_of_sq_le_sq' hμ hRs_pos.le)
  obtain ⟨M₁_0, hM₁_0⟩ := (isCompact_closedBall (0 : SpacetimeN k) (R_s + 1))
    |>.exists_bound_of_continuousOn hf1_cont.continuousOn
  set M₁_F : ℝ := max M₁_0 0
  have hM₁_nn : 0 ≤ M₁_F := le_max_right _ 0
  have hF_d1_bdd : ∀ w : SpacetimeN k,
      ‖fderiv ℝ (fun z : SpacetimeN k ↦ F_s.1 z) w‖ ≤ M₁_F := by
    intro w
    by_cases hw : w ∈ Metric.closedBall (0 : SpacetimeN k) (R_s + 1)
    · exact (hM₁_0 w hw).trans (le_max_left _ 0)
    · rw [Metric.mem_closedBall, dist_zero_right] at hw
      have hgt : R_s + 1 < ‖w‖ := not_le.mp hw
      have hnhd : (fun z : SpacetimeN k ↦ F_s.1 z) =ᶠ[𝓝 w] (fun _ ↦ (0 : ℂ)) := by
        have hop : IsOpen {z : SpacetimeN k | R_s + 1 / 2 < ‖z‖} :=
          isOpen_lt continuous_const continuous_norm
        filter_upwards [hop.mem_nhds (by linarith : R_s + 1 / 2 < ‖w‖)] with z hz
        exact Classical.not_not.mp fun hne ↦
          by linarith [hF_supp_R z hne, show R_s + 1 / 2 < ‖z‖ from hz]
      rw [hnhd.fderiv_eq, fderiv_const_apply, norm_zero]
      exact hM₁_nn
  have hF_lip : ∀ u v : SpacetimeN k, ‖F_s.1 u - F_s.1 v‖ ≤ M₁_F * ‖u - v‖ :=
    fun u v ↦ Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun w _ ↦ hF_diff w) (fun w _ ↦ hF_d1_bdd w) convex_univ (mem_univ v) (mem_univ u)
  have hGQ_lip : ∀ (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (x y : SpacetimeN k),
      ‖schwartzO4N k Q⁻¹ F_s.1 x - schwartzO4N k Q⁻¹ F_s.1 y‖ ≤
        2 * M₁_F * ‖x - y‖ := by
    intro Q x y
    change ‖F_s.1 (o4EquivN k Q⁻¹ x) - F_s.1 (o4EquivN k Q⁻¹ y)‖ ≤
      2 * M₁_F * ‖x - y‖
    have hsub : o4EquivN k Q⁻¹ x - o4EquivN k Q⁻¹ y = o4EquivN k Q⁻¹ (x - y) :=
      ((o4EquivN k Q⁻¹).map_sub x y).symm
    calc ‖F_s.1 (o4EquivN k Q⁻¹ x) - F_s.1 (o4EquivN k Q⁻¹ y)‖
        ≤ M₁_F * ‖o4EquivN k Q⁻¹ x - o4EquivN k Q⁻¹ y‖ := hF_lip _ _
      _ = M₁_F * ‖o4EquivN k Q⁻¹ (x - y)‖ := by rw [hsub]
      _ ≤ M₁_F * (2 * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left (o4EquivN_norm_le_two_mwwn k Q⁻¹ (x - y)) hM₁_nn
      _ = 2 * M₁_F * ‖x - y‖ := by ring
  have hGQ_supp : ∀ (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (x : SpacetimeN k),
      schwartzO4N k Q⁻¹ F_s.1 x ≠ 0 →
      ‖x‖ ≤ R_s ∧ x ∈ offDiagShell4D k δ ∧
        (∀ i : Fin k, euclidNormSq4 (x i) ≤ R_s ^ 2) := by
    intro Q x hx
    obtain ⟨hxi_sq, hsh⟩ := (isOffDiagWithSep_schwartzO4N_mwwn k Q⁻¹ hsep).2.2 x hx
    have hnorm : ‖x‖ ≤ R_s := by
      rw [pi_norm_le_iff_of_nonneg hRs_pos.le]; intro i
      rw [pi_norm_le_iff_of_nonneg hRs_pos.le]; intro μ
      rw [Real.norm_eq_abs]
      have hμ := (Finset.single_le_sum (fun ν _ ↦ sq_nonneg (x i ν))
        (Finset.mem_univ μ)).trans (hxi_sq i)
      exact abs_le.mpr (abs_le_of_sq_le_sq' hμ hRs_pos.le)
    exact ⟨hnorm, hsh, hxi_sq⟩
  let S_dom : Set (SpacetimeN k) :=
    {z : SpacetimeN k | z ∈ offDiagShell4D k (δ / 2) ∧
      ∀ i : Fin k, euclidNormSq4 (z i) ≤ (2 * R_s + 2) ^ 2}
  have hSdom_meas : MeasurableSet S_dom := by
    have hbl_cl : IsClosed
        {z : SpacetimeN k | ∀ i : Fin k, euclidNormSq4 (z i) ≤ (2 * R_s + 2) ^ 2} := by
      have heq : {z : SpacetimeN k | ∀ i : Fin k, euclidNormSq4 (z i) ≤ (2 * R_s + 2) ^ 2} =
          ⋂ i : Fin k, {z : SpacetimeN k | euclidNormSq4 (z i) ≤ (2 * R_s + 2) ^ 2} := by
        ext z; simp only [Set.mem_iInter]; rfl
      rw [heq]
      exact isClosed_iInter fun i ↦ isClosed_le
        (continuous_euclidNormSq4.comp (continuous_apply i)) continuous_const
    exact ((isClosed_offDiagShell4D k (δ / 2)).inter hbl_cl).measurableSet
  let dom_ball : Set (SpacetimeN k) := {x : SpacetimeN k | ‖x‖ ≤ R_s + 2}
  have hdom_meas : MeasurableSet dom_ball :=
    (isClosed_le continuous_norm continuous_const).measurableSet
  have hdom_fin : volume dom_ball < ⊤ := by
    have heq : dom_ball = Metric.closedBall (0 : SpacetimeN k) (R_s + 2) := by
      ext x; simp [dom_ball, Metric.mem_closedBall, dist_zero_right]
    rw [heq]
    exact (isCompact_closedBall (0 : SpacetimeN k) (R_s + 2)).measure_lt_top
  set V_ball : ℝ := Measure.real (volume : Measure (SpacetimeN k)) dom_ball
  let I_iso : ℕ → SchwartzMap (SpacetimeN k) ℂ → ℂ := fun m G_f ↦
    ∫ x : SpacetimeN k, G_f x * ((K_iso m x : ℝ) : ℂ)
  have hI_inv : ∀ (m : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ),
      I_iso m (schwartzO4N k Q⁻¹ F_s.1) = I_iso m F_s.1 := by
    intro m Q
    dsimp only [I_iso]
    have hpt : ∀ x : SpacetimeN k,
        schwartzO4N k Q⁻¹ F_s.1 x * ((K_iso m x : ℝ) : ℂ) =
          F_s.1 (o4EquivN k Q⁻¹ x) * ((K_iso m (o4EquivN k Q⁻¹ x) : ℝ) : ℂ) :=
      fun x ↦ by rw [hK_inv m Q⁻¹ x]; rfl
    rw [integral_congr_ae (Eventually.of_forall hpt)]
    exact MeasurePreserving.integral_comp'
      (f := (o4EquivN k Q⁻¹).toHomeomorph.toMeasurableEquiv)
      (measurePreserving_o4EquivN k Q⁻¹)
      (fun y : SpacetimeN k ↦ F_s.1 y * ((K_iso m y : ℝ) : ℂ))
  let Err_seq : ℕ → ℝ := fun m ↦
    let a_m := twoLoopSpacing ℓ_conf M₀ m
    V_ball * (M₁_F * B_shell * a_m + M_sup_F * ε_mid m +
      M₁_F * (B_K m * a_m) + (M_sup_F / 2) * (L_K m * a_m))
  have hErr_zero : Tendsto (fun m : ℕ ↦ 2 * Err_seq m) atTop (𝓝 0) := by
    have t1 : Tendsto (fun m : ℕ ↦ M₁_F * B_shell * twoLoopSpacing ℓ_conf M₀ m)
        atTop (𝓝 0) := by
      have h := ha_zero.const_mul (M₁_F * B_shell); rwa [mul_zero] at h
    have t2 : Tendsto (fun m : ℕ ↦ M_sup_F * ε_mid m) atTop (𝓝 0) := by
      have h := hε_zero.const_mul M_sup_F; rwa [mul_zero] at h
    have t3 : Tendsto (fun m : ℕ ↦ M₁_F * (B_K m * twoLoopSpacing ℓ_conf M₀ m))
        atTop (𝓝 0) := by
      have h := hBK_zero.const_mul M₁_F; rwa [mul_zero] at h
    have t4 : Tendsto (fun m : ℕ ↦ (M_sup_F / 2) * (L_K m * twoLoopSpacing ℓ_conf M₀ m))
        atTop (𝓝 0) := by
      have h := hLK_zero.const_mul (M_sup_F / 2); rwa [mul_zero] at h
    have hsum := ((t1.add t2).add t3).add t4
    rw [add_zero, add_zero, add_zero] at hsum
    have hm := (hsum.const_mul V_ball).const_mul 2
    rwa [mul_zero, mul_zero] at hm
  have hev_a1 : ∀ᶠ m : ℕ in atTop, twoLoopSpacing ℓ_conf M₀ m ≤ 1 :=
    ha_zero.eventually (ge_mem_nhds one_pos)
  have hev_aδ : ∀ᶠ m : ℕ in atTop, twoLoopSpacing ℓ_conf M₀ m ≤ δ / 8 :=
    ha_zero.eventually (ge_mem_nhds (by positivity : 0 < δ / 8))
  have hIR := (twoLoopTorusSide_physical_ir hℓ hM₀_pos hK_top).2
  have hev_ir : ∀ᶠ m : ℕ in atTop,
      4 * (2 * R_s + 2) ≤ (twoLoopTorusSide M₀ K m : ℝ) * twoLoopSpacing ℓ_conf M₀ m :=
    hIR.eventually (eventually_ge_atTop (4 * (2 * R_s + 2)))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hErr_zero
  filter_upwards [hev_shell, hev_mid, hev_a1, hev_aδ, hev_ir] with
    m hm_shell hm_mid ha_le1 ha_leδ hm_ir
  set a_m := twoLoopSpacing ℓ_conf M₀ m
  set N_m := twoLoopTorusSide M₀ K m
  have : NeZero N_m := ⟨(twoLoopTorusSide_pos hM₀_pos K m).ne'⟩
  set φ_m := faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m) (cube4 N_m)
  have ha_pos_m : 0 < a_m := ha_pos m
  obtain ⟨hm_K_bd, hm_K_lip, hm_K_mid⟩ := hm_mid
  have hQ_bound : ∀ Q : Matrix.orthogonalGroup (Fin 4) ℝ,
      ‖latticeSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 N_m) a_m φ_m k
          (schwartzO4N k Q⁻¹ F_s.1) - I_iso m F_s.1‖ ≤ Err_seq m := by
    intro Q
    rw [← hI_inv m Q]
    set G_Q : SpacetimeN k → ℂ := fun x ↦ schwartzO4N k Q⁻¹ F_s.1 x
    have hGQ_cont : Continuous G_Q :=
      F_s.1.continuous.comp (o4EquivN k Q⁻¹).continuous
    set R_q : ℝ := (N_m : ℝ) * a_m / 4
    have hRq_ge : 2 * R_s + 2 ≤ R_q := by dsimp only [R_q, N_m, a_m]; linarith [hm_ir]
    let H_trunc : (Fin k → Fin 4 → ℤ) → ℂ := fun n ↦
      open Classical in
      if gridMidpointN a_m k n ∈ offDiagShell4D k (δ / 2) ∧
          gridMidpointN a_m k n ∈ ballN k R_q then
        ((siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 N_m) a_m φ_m k
          (gridMidpointN a_m k n) : ℝ) : ℂ)
      else 0
    have hH_bdd : ∀ n : Fin k → Fin 4 → ℤ, ‖H_trunc n‖ ≤ B_shell := by
      intro n; dsimp only [H_trunc]
      split_ifs with hn
      · rw [Complex.norm_real, Real.norm_eq_abs]; exact hm_shell _ hn.1 hn.2
      · rw [norm_zero]; exact hB_nn
    have hnorm_mid : ∀ x : SpacetimeN k, ‖x - cellMidpointN a_m k x‖ ≤ a_m / 2 :=
      (measurePreserving_cellReflectN ha_pos_m k).2.1
    have hcm_eq_gm : ∀ x : SpacetimeN k,
        cellMidpointN a_m k x = gridMidpointN a_m k (cellIdx a_m k x) := fun _ ↦ rfl
    have hlat_eq :
        latticeSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 N_m) a_m φ_m k
          (schwartzO4N k Q⁻¹ F_s.1) =
        ∫ x : SpacetimeN k, G_Q x * H_trunc (cellIdx a_m k x) := by
      rw [latticeSchwinger_apply_siteCorr]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      change G_Q x * ((siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 N_m) a_m φ_m k x : ℝ) : ℂ) =
        G_Q x * H_trunc (cellIdx a_m k x)
      by_cases h0 : G_Q x = 0
      · rw [h0, zero_mul, zero_mul]
      · obtain ⟨-, hx_sh, hx_sq⟩ := hGQ_supp Q x h0
        obtain ⟨hc_sh, -, hc_bl⟩ := shell_and_ball_step_mwwn ha_pos_m ha_le1 ha_leδ
          hRs_pos hRq_ge (hnorm_mid x) hx_sh hx_sq
        have hH_eq : H_trunc (cellIdx a_m k x) =
            ((siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 N_m) a_m φ_m k x : ℝ) : ℂ) := by
          dsimp only [H_trunc]
          rw [← hcm_eq_gm]
          split_ifs with hcond
          · congr 1
            unfold siteCorr
            rw [hcm_eq_gm, cellIdx_gridMidpointN_mwwn ha_pos_m k (cellIdx a_m k x)]
          · exact (hcond ⟨hc_sh, hc_bl⟩).elim
        rw [hH_eq]
    have hidx_m : Measurable (cellIdx a_m k) := measurable_cellIdx a_m k
    have hK_contOn : ContinuousOn (K_iso m) S_dom :=
      continuousOn_of_lipschitz_mwwn (hLK_nn m) hm_K_lip
    have hPK_contOn : ContinuousOn (fun z : SpacetimeN k ↦
        G_Q z * ((K_iso m z : ℝ) : ℂ)) S_dom :=
      hGQ_cont.continuousOn.mul (Complex.continuous_ofReal.comp_continuousOn hK_contOn)
    have hGQ_in_Sdom : ∀ z : SpacetimeN k, G_Q z ≠ 0 → z ∈ S_dom ∧ ‖z‖ ≤ R_s := by
      intro z hz
      obtain ⟨hn_z, hsh_z, hsq_z⟩ := hGQ_supp Q z hz
      have hsh2 : z ∈ offDiagShell4D k (δ / 2) :=
        offDiagShell4D_anti k (half_pos hδ_pos).le (by linarith) hsh_z
      have hsq2 : ∀ i : Fin k, euclidNormSq4 (z i) ≤ (2 * R_s + 2) ^ 2 := fun i ↦
        (hsq_z i).trans (pow_le_pow_left₀ hRs_pos.le (by linarith) 2)
      exact ⟨⟨hsh2, hsq2⟩, hn_z⟩
    have hPK_eq_ind : (fun z : SpacetimeN k ↦ G_Q z * ((K_iso m z : ℝ) : ℂ)) =
        S_dom.indicator (fun z ↦ G_Q z * ((K_iso m z : ℝ) : ℂ)) := by
      funext z
      by_cases hz : z ∈ S_dom
      · rw [Set.indicator_of_mem hz]
      · rw [Set.indicator_of_notMem hz]
        have h0 : G_Q z = 0 := Classical.not_not.mp fun hne ↦ hz (hGQ_in_Sdom z hne).1
        rw [h0, zero_mul]
    have hPK_aesm : AEStronglyMeasurable
        (fun z : SpacetimeN k ↦ G_Q z * ((K_iso m z : ℝ) : ℂ)) volume := by
      rw [hPK_eq_ind]
      exact (aestronglyMeasurable_indicator_iff hSdom_meas).mpr
        (hPK_contOn.aestronglyMeasurable hSdom_meas)
    have hcap1 : Integrable (dom_ball.indicator fun _ ↦ M_sup_F * B_shell) volume :=
      (integrableOn_const hdom_fin.ne).integrable_indicator hdom_meas
    have hf1_int : Integrable
        (fun x : SpacetimeN k ↦ G_Q x * H_trunc (cellIdx a_m k x)) volume := by
      refine hcap1.mono'
        ((hGQ_cont.measurable.mul ((measurable_of_countable H_trunc).comp
          hidx_m)).aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ dom_ball
      · rw [Set.indicator_of_mem hx, norm_mul]
        exact mul_le_mul (hF_pt_bdd _) (hH_bdd _) (norm_nonneg _) hMsup_nn
      · rw [Set.indicator_of_notMem hx]
        have h0 : G_Q x = 0 := Classical.not_not.mp fun hne ↦
          hx ((hGQ_in_Sdom x hne).2.trans (by linarith))
        rw [h0, zero_mul, norm_zero]
    have hcap4 : Integrable (dom_ball.indicator fun _ ↦ M_sup_F * B_K m) volume :=
      (integrableOn_const hdom_fin.ne).integrable_indicator hdom_meas
    have hf4_int : Integrable
        (fun x : SpacetimeN k ↦ G_Q x * ((K_iso m x : ℝ) : ℂ)) volume := by
      refine hcap4.mono' hPK_aesm (Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ dom_ball
      · rw [Set.indicator_of_mem hx]
        by_cases h0 : G_Q x = 0
        · rw [h0, zero_mul, norm_zero]; exact mul_nonneg hMsup_nn (hBK_nn m)
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul (hF_pt_bdd _) (hm_K_bd x (hGQ_in_Sdom x h0).1)
            (abs_nonneg _) hMsup_nn
      · rw [Set.indicator_of_notMem hx]
        have h0 : G_Q x = 0 := Classical.not_not.mp fun hne ↦
          hx ((hGQ_in_Sdom x hne).2.trans (by linarith))
        rw [h0, zero_mul, norm_zero]
    set e_pt : ℝ := M₁_F * B_shell * a_m + M_sup_F * ε_mid m +
      M₁_F * (B_K m * a_m) + (M_sup_F / 2) * (L_K m * a_m)
    have hcap_tot : Integrable (dom_ball.indicator fun _ ↦ e_pt) volume :=
      (integrableOn_const hdom_fin.ne).integrable_indicator hdom_meas
    rw [hlat_eq]
    dsimp only [I_iso]
    rw [← integral_sub hf1_int hf4_int]
    calc ‖∫ x : SpacetimeN k,
            (G_Q x * H_trunc (cellIdx a_m k x) - G_Q x * ((K_iso m x : ℝ) : ℂ))‖
        ≤ ∫ x : SpacetimeN k, dom_ball.indicator (fun _ ↦ e_pt) x := by
          refine norm_integral_le_of_norm_le hcap_tot (Eventually.of_forall fun x ↦ ?_)
          by_cases hx : x ∈ dom_ball
          · rw [Set.indicator_of_mem hx]
            set c_x := cellMidpointN a_m k x
            have hsplit3 : G_Q x * H_trunc (cellIdx a_m k x) -
                  G_Q x * ((K_iso m x : ℝ) : ℂ) =
                (G_Q x - G_Q c_x) * H_trunc (cellIdx a_m k x) +
                G_Q c_x * (H_trunc (cellIdx a_m k x) - ((K_iso m c_x : ℝ) : ℂ)) +
                (G_Q c_x * ((K_iso m c_x : ℝ) : ℂ) -
                  G_Q x * ((K_iso m x : ℝ) : ℂ)) := by ring
            rw [hsplit3]
            have b1 : ‖(G_Q x - G_Q c_x) * H_trunc (cellIdx a_m k x)‖ ≤
                M₁_F * B_shell * a_m := by
              rw [norm_mul]
              have hg := (hGQ_lip Q x c_x).trans
                (mul_le_mul_of_nonneg_left (hnorm_mid x) (by positivity))
              calc ‖G_Q x - G_Q c_x‖ * ‖H_trunc (cellIdx a_m k x)‖
                  ≤ (2 * M₁_F * (a_m / 2)) * B_shell :=
                    mul_le_mul hg (hH_bdd _) (norm_nonneg _) (by positivity)
                _ = M₁_F * B_shell * a_m := by ring
            have b2 : ‖G_Q c_x * (H_trunc (cellIdx a_m k x) - ((K_iso m c_x : ℝ) : ℂ))‖ ≤
                M_sup_F * ε_mid m := by
              by_cases h0 : G_Q c_x = 0
              · rw [h0, zero_mul, norm_zero]; exact mul_nonneg hMsup_nn (hε_nn m)
              · obtain ⟨-, hcm_sh, hcm_sq⟩ := hGQ_supp Q c_x h0
                have hc_sh2 : gridMidpointN a_m k (cellIdx a_m k x) ∈
                    offDiagShell4D k (δ / 2) :=
                  offDiagShell4D_anti k (half_pos hδ_pos).le (by linarith) hcm_sh
                have hc_sq2 : ∀ i : Fin k,
                    euclidNormSq4 (gridMidpointN a_m k (cellIdx a_m k x) i) ≤
                      (2 * R_s + 2) ^ 2 := fun i ↦
                  (hcm_sq i).trans (pow_le_pow_left₀ hRs_pos.le (by linarith) 2)
                have hc_bl : gridMidpointN a_m k (cellIdx a_m k x) ∈ ballN k R_q := fun i ↦
                  (hc_sq2 i).trans (pow_le_pow_left₀ (by positivity) hRq_ge 2)
                have hH_eq : H_trunc (cellIdx a_m k x) =
                    ((siteCorrSites F_sc.wilsonPlaq (β_sc m) (cube4 N_m) φ_m k
                      (fun i ↦ idxSite (cube4 N_m) (cellIdx a_m k x i)) : ℝ) : ℂ) := by
                  dsimp only [H_trunc]
                  split_ifs with hcond
                  · congr 1
                    unfold siteCorr
                    rw [cellIdx_gridMidpointN_mwwn ha_pos_m k (cellIdx a_m k x)]
                  · exact (hcond ⟨hc_sh2, hc_bl⟩).elim
                have hKc : K_iso m c_x =
                    K_iso m (gridMidpointN a_m k (cellIdx a_m k x)) := rfl
                rw [hH_eq, hKc, norm_mul,
                  ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
                exact mul_le_mul (hF_pt_bdd _)
                  (hm_K_mid (cellIdx a_m k x) hc_sh2 hc_sq2) (abs_nonneg _) hMsup_nn
            have b3 : ‖G_Q c_x * ((K_iso m c_x : ℝ) : ℂ) -
                  G_Q x * ((K_iso m x : ℝ) : ℂ)‖ ≤
                M₁_F * (B_K m * a_m) + (M_sup_F / 2) * (L_K m * a_m) := by
              by_cases hboth0 : G_Q x = 0 ∧ G_Q c_x = 0
              · rw [hboth0.1, hboth0.2, zero_mul, zero_mul, sub_zero, norm_zero]
                have hbk := hBK_nn m
                have hlk := hLK_nn m
                positivity
              · have hboth_S : x ∈ S_dom ∧ c_x ∈ S_dom := by
                  by_cases hx0 : G_Q x = 0
                  · have hc_ne : G_Q c_x ≠ 0 := fun hc0 ↦ hboth0 ⟨hx0, hc0⟩
                    obtain ⟨-, hc_sh, hc_sq⟩ := hGQ_supp Q c_x hc_ne
                    have hcx_symm : ‖c_x - x‖ ≤ a_m / 2 := by
                      rw [norm_sub_rev]; exact hnorm_mid x
                    obtain ⟨hx_sh2, hx_sq2, -⟩ := shell_and_ball_step_mwwn ha_pos_m ha_le1
                      ha_leδ hRs_pos hRq_ge hcx_symm hc_sh hc_sq
                    exact ⟨⟨hx_sh2, hx_sq2⟩, (hGQ_in_Sdom c_x hc_ne).1⟩
                  · obtain ⟨-, hx_sh, hx_sq⟩ := hGQ_supp Q x hx0
                    obtain ⟨hc_sh2, hc_sq2, -⟩ := shell_and_ball_step_mwwn ha_pos_m ha_le1
                      ha_leδ hRs_pos hRq_ge (hnorm_mid x) hx_sh hx_sq
                    exact ⟨(hGQ_in_Sdom x hx0).1, ⟨hc_sh2, hc_sq2⟩⟩
                have hsplit_K : G_Q c_x * ((K_iso m c_x : ℝ) : ℂ) -
                      G_Q x * ((K_iso m x : ℝ) : ℂ) =
                    (G_Q c_x - G_Q x) * ((K_iso m x : ℝ) : ℂ) +
                      G_Q c_x * (((K_iso m c_x - K_iso m x : ℝ)) : ℂ) := by
                  push_cast; ring
                rw [hsplit_K]
                have k1 : ‖(G_Q c_x - G_Q x) * ((K_iso m x : ℝ) : ℂ)‖ ≤
                    M₁_F * (B_K m * a_m) := by
                  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_sub_rev]
                  have hg := (hGQ_lip Q x c_x).trans
                    (mul_le_mul_of_nonneg_left (hnorm_mid x) (by positivity))
                  calc ‖G_Q x - G_Q c_x‖ * |K_iso m x|
                      ≤ (2 * M₁_F * (a_m / 2)) * B_K m :=
                        mul_le_mul hg (hm_K_bd x hboth_S.1) (abs_nonneg _) (by positivity)
                    _ = M₁_F * (B_K m * a_m) := by ring
                have k2 : ‖G_Q c_x * (((K_iso m c_x - K_iso m x : ℝ)) : ℂ)‖ ≤
                    (M_sup_F / 2) * (L_K m * a_m) := by
                  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
                  have hk_d : |K_iso m c_x - K_iso m x| ≤ L_K m * (a_m / 2) :=
                    (hm_K_lip c_x hboth_S.2 x hboth_S.1).trans
                      (mul_le_mul_of_nonneg_left
                        (by rw [norm_sub_rev]; exact hnorm_mid x) (hLK_nn m))
                  calc ‖G_Q c_x‖ * |K_iso m c_x - K_iso m x|
                      ≤ M_sup_F * (L_K m * (a_m / 2)) :=
                        mul_le_mul (hF_pt_bdd _) hk_d (abs_nonneg _) hMsup_nn
                    _ = (M_sup_F / 2) * (L_K m * a_m) := by ring
                exact (norm_add_le _ _).trans (add_le_add k1 k2)
            have ht12 := norm_add_le
              ((G_Q x - G_Q c_x) * H_trunc (cellIdx a_m k x) +
                G_Q c_x * (H_trunc (cellIdx a_m k x) - ((K_iso m c_x : ℝ) : ℂ)))
              (G_Q c_x * ((K_iso m c_x : ℝ) : ℂ) - G_Q x * ((K_iso m x : ℝ) : ℂ))
            have ht1 := norm_add_le
              ((G_Q x - G_Q c_x) * H_trunc (cellIdx a_m k x))
              (G_Q c_x * (H_trunc (cellIdx a_m k x) - ((K_iso m c_x : ℝ) : ℂ)))
            dsimp only [e_pt]
            linarith
          · rw [Set.indicator_of_notMem hx]
            have h0 : G_Q x = 0 := Classical.not_not.mp fun hne ↦
              hx ((hGQ_in_Sdom x hne).2.trans (by linarith))
            rw [h0, zero_mul, zero_mul, sub_zero, norm_zero]
      _ = Err_seq m := by
          rw [integral_indicator_const _ hdom_meas, smul_eq_mul]
  have h1_eq : schwartzO4N k (1 : Matrix.orthogonalGroup (Fin 4) ℝ)⁻¹ F_s.1 = F_s.1 := by
    ext x; simp only [inv_one]
    change F_s.1 (o4EquivN k 1 x) = F_s.1 x
    congr 1; funext i
    exact Matrix.one_mulVec (x i)
  have hid_bd : ‖latticeSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 N_m) a_m φ_m k F_s.1 -
      I_iso m F_s.1‖ ≤ Err_seq m := by
    have h := hQ_bound 1; rwa [h1_eq] at h
  have : IsProbabilityMeasure (probHaar (Matrix.orthogonalGroup (Fin 4) ℝ)) := inferInstance
  have hc_Q : Continuous (fun Q : Matrix.orthogonalGroup (Fin 4) ℝ ↦
      latticeSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 N_m) a_m φ_m k
        (schwartzO4N k Q⁻¹ F_s.1)) := by
    set B_k : ℝ := max 0 (siteCorrBound F_sc.wilsonPlaq (β_sc m) (cube4 N_m) φ_m k)
    have hB0 : 0 ≤ B_k := le_max_left 0 _
    have hB_pt : ∀ x : SpacetimeN k,
        |siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 N_m) a_m φ_m k x| ≤ B_k := fun x ↦
      (abs_siteCorr_le F_sc.wilsonPlaq (β_sc m) (cube4 N_m) a_m φ_m k x).trans
        (le_max_right 0 _)
    let S_lin : OffDiagSchwartzSubmodule k →ₗ[ℂ] ℂ :=
      (latticeSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 N_m) a_m φ_m k).toLinearMap.comp
        (OffDiagSchwartzSubmodule k).subtype
    exact (continuous_offDiagO4_eval k S_lin
      (fun {δ'} _ ↦ ⟨B_k, hB0, fun G_f hG ↦
        norm_latticeSchwinger_le_of_shell_bound F_sc.wilsonPlaq (β_sc m) (cube4 N_m)
          a_m φ_m k hB0 (fun x _ ↦ hB_pt x) G_f.1 hG⟩) F_s).comp continuous_inv
  have hhaar_bd : ‖o4HaarIsoSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 N_m) a_m φ_m k F_s.1 -
      I_iso m F_s.1‖ ≤ Err_seq m := by
    unfold o4HaarIsoSchwinger
    have hint_Q : Integrable
        (fun Q : Matrix.orthogonalGroup (Fin 4) ℝ ↦
          latticeSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 N_m) a_m φ_m k
            (schwartzO4N k Q⁻¹ F_s.1))
        (probHaar (Matrix.orthogonalGroup (Fin 4) ℝ)) :=
      hc_Q.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hconst_int :
        (∫ _ : Matrix.orthogonalGroup (Fin 4) ℝ, I_iso m F_s.1
          ∂(probHaar (Matrix.orthogonalGroup (Fin 4) ℝ))) = I_iso m F_s.1 := by
      rw [integral_const, probReal_univ, one_smul]
    conv_lhs => rw [← hconst_int, ← integral_sub hint_Q (integrable_const _)]
    calc ‖∫ Q : Matrix.orthogonalGroup (Fin 4) ℝ,
            (latticeSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 N_m) a_m φ_m k
              (schwartzO4N k Q⁻¹ F_s.1) - I_iso m F_s.1)
            ∂(probHaar (Matrix.orthogonalGroup (Fin 4) ℝ))‖
        ≤ ∫ _ : Matrix.orthogonalGroup (Fin 4) ℝ, Err_seq m
            ∂(probHaar (Matrix.orthogonalGroup (Fin 4) ℝ)) :=
          norm_integral_le_of_norm_le (integrable_const _)
            (Eventually.of_forall hQ_bound)
      _ = Err_seq m := by rw [integral_const, probReal_univ, one_smul]
  have htri := norm_sub_le
    (latticeSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 N_m) a_m φ_m k F_s.1 - I_iso m F_s.1)
    (o4HaarIsoSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 N_m) a_m φ_m k F_s.1 - I_iso m F_s.1)
  rw [sub_sub_sub_cancel_right] at htri
  exact htri.trans (by linarith)

/-- **MWWN2a (`multiscale_weyl_telescoping_to_o4Haar_and_hrot`):**
    Telescopes fine `siteCorrSites` at rung `m` through an intermediate mesoscopic discrete
    observable `M_meso m n` at octave `mesoSqrtOctave m := Nat.sqrt m`:
    - fine-to-mesoscopic Weyl contraction error
      `C_weyl * (∏_{s ∈ Ico (mesoSqrtOctave m) m} weylStepFactor (7 / 11) s_shift s) + η_uv m`,
    - mesoscopic-to-continuum coarse discretization error
      `C_disc * (twoLoopSpacing ℓ_conf M₀ (mesoSqrtOctave m)) ^ 2 + η_ir m`,
    against a shell-Lipschitz `O(4)`-invariant kernel `K_iso m`, delivering BOTH
    `‖latticeSchwinger - o4HaarIsoSchwinger‖ → 0` (`2 ≤ k`) AND cover `hrot` across all
    `k : ℕ` (for arbitrary scale sequence `Z_sc : ℕ → ℝ`). -/
theorem multiscale_weyl_telescoping_to_o4Haar_and_hrot
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    (Z_sc β_sc : ℕ → ℝ) (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop)
    {s_shift : ℕ} (hsh : 1 ≤ s_shift)
    (hoff_shell : ∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ {δ : ℝ}, 0 < δ →
      ∃ B_shell : ℝ, 0 ≤ B_shell ∧ ∀ᶠ m : ℕ in atTop,
        ∀ x ∈ offDiagShell4D k δ,
          x ∈ ballN k ((twoLoopTorusSide M₀ K m : ℝ) * twoLoopSpacing ℓ_conf M₀ m / 4) →
          |siteCorr F_sc.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
            (faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m)
              (cube4 (twoLoopTorusSide M₀ K m))) k x| ≤ B_shell)
    (htel : ∀ ⦃k : ℕ⦄, 2 ≤ k →
      ∀ {δ R_s : ℝ} (F_s : OffDiagSchwartzSubmodule k),
      IsOffDiagWithSep k δ R_s F_s.1 →
      ∃ (M_meso : ℕ → (Fin k → Fin 4 → ℤ) → ℝ)
        (K_iso : ℕ → SpacetimeN k → ℝ)
        (B_K L_K η_uv η_ir : ℕ → ℝ) (C_weyl C_disc : ℝ),
        0 ≤ C_weyl ∧ 0 ≤ C_disc ∧
        (∀ m : ℕ, 0 ≤ B_K m) ∧ (∀ m : ℕ, 0 ≤ L_K m) ∧
        (∀ m : ℕ, 0 ≤ η_uv m) ∧ (∀ m : ℕ, 0 ≤ η_ir m) ∧
        Tendsto (fun m : ℕ ↦ B_K m * twoLoopSpacing ℓ_conf M₀ m) atTop (𝓝 0) ∧
        Tendsto (fun m : ℕ ↦ L_K m * twoLoopSpacing ℓ_conf M₀ m) atTop (𝓝 0) ∧
        Tendsto η_uv atTop (𝓝 0) ∧ Tendsto η_ir atTop (𝓝 0) ∧
        (∀ (m : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (x : SpacetimeN k),
          K_iso m (o4EquivN k Q x) = K_iso m x) ∧
        ∀ᶠ m : ℕ in atTop,
          let a_m := twoLoopSpacing ℓ_conf M₀ m
          let N_m := twoLoopTorusSide M₀ K m
          let φ_m := faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m) (cube4 N_m)
          let S_dom := {z : SpacetimeN k | z ∈ offDiagShell4D k (δ / 2) ∧
            ∀ i : Fin k, euclidNormSq4 (z i) ≤ (2 * R_s + 2) ^ 2}
          (∀ x ∈ S_dom, |K_iso m x| ≤ B_K m) ∧
          (∀ x ∈ S_dom, ∀ y ∈ S_dom, |K_iso m x - K_iso m y| ≤ L_K m * ‖x - y‖) ∧
          (∀ n : Fin k → Fin 4 → ℤ,
            gridMidpointN a_m k n ∈ offDiagShell4D k (δ / 2) →
            (∀ i : Fin k, euclidNormSq4 (gridMidpointN a_m k n i) ≤ (2 * R_s + 2) ^ 2) →
            |siteCorrSites F_sc.wilsonPlaq (β_sc m) (cube4 N_m) φ_m k
                (fun i ↦ idxSite (cube4 N_m) (n i)) - M_meso m n| ≤
              C_weyl * (∏ s ∈ Finset.Ico (mesoSqrtOctave m) m,
                weylStepFactor (7 / 11 : ℝ) s_shift s) + η_uv m ∧
            |M_meso m n - K_iso m (gridMidpointN a_m k n)| ≤
              C_disc * (twoLoopSpacing ℓ_conf M₀ (mesoSqrtOctave m)) ^ 2 + η_ir m)) :
    (∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ (F_s : OffDiagSchwartzSubmodule k),
      Tendsto (fun m : ℕ ↦
        let a_m := twoLoopSpacing ℓ_conf M₀ m
        let φ_m := faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m)
          (cube4 (twoLoopTorusSide M₀ K m))
        ‖latticeSchwinger F_sc.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m k F_s.1 -
          o4HaarIsoSchwinger F_sc.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m k F_s.1‖)
        atTop (𝓝 0)) ∧
    (∀ (k : ℕ) (F_s : OffDiagSchwartzSubmodule k),
      Tendsto (fun m : ℕ ↦
        latticeSchwinger F_sc.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
            (faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m)
              (cube4 (twoLoopTorusSide M₀ K m))) k
            (schwartzO4N k (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F_s.1) -
          latticeSchwinger F_sc.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
            (faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m)
              (cube4 (twoLoopTorusSide M₀ K m))) k F_s.1)
        atTop (𝓝 0)) := by
  have hM₀_pos : 0 < M₀ := Nat.pos_of_ne_zero (NeZero.ne M₀)
  have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₀ K m) :=
    fun m ↦ ⟨(twoLoopTorusSide_pos hM₀_pos K m).ne'⟩
  obtain ⟨-, -, -, -, -, ha_meso_sq, hev_w711, hw711_zero, -, -, -⟩ :=
    mesoSqrtOctave_weyl_and_spacing_tendsto_zero one_pos hℓ M₀
      (by norm_num : (0 : ℝ) < 7 / 11) hsh 0 0
  have ho4_zero : ∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ (F_s : OffDiagSchwartzSubmodule k),
      Tendsto (fun m : ℕ ↦
        let a_m := twoLoopSpacing ℓ_conf M₀ m
        let φ_m := faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m)
          (cube4 (twoLoopTorusSide M₀ K m))
        ‖latticeSchwinger F_sc.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m k F_s.1 -
          o4HaarIsoSchwinger F_sc.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m k F_s.1‖)
        atTop (𝓝 0) := by
    intro k hk F_s
    obtain ⟨δ, R_s, hsep⟩ := F_s.2
    obtain ⟨M_meso, K_iso, B_K, L_K, η_uv, η_ir, C_weyl, C_disc,
      hCw_nn, hCd_nn, hBK_nn, hLK_nn, hηu_nn, hηi_nn,
      hBK_zero, hLK_zero, hηu_zero, hηi_zero, hK_inv, hev_tel⟩ := htel hk F_s hsep
    let P_w : ℕ → ℝ := fun m ↦
      max 0 (∏ s ∈ Finset.Ico (mesoSqrtOctave m) m, weylStepFactor (7 / 11 : ℝ) s_shift s)
    have hPw_zero : Tendsto P_w atTop (𝓝 0) := by
      have h := (tendsto_const_nhds (x := (0 : ℝ))).max hw711_zero
      rwa [max_self] at h
    let ε_mid : ℕ → ℝ := fun m ↦
      C_weyl * P_w m + η_uv m +
        C_disc * (twoLoopSpacing ℓ_conf M₀ (mesoSqrtOctave m)) ^ 2 + η_ir m
    have hε_nn : ∀ m : ℕ, 0 ≤ ε_mid m := fun m ↦ by
      have hu := hηu_nn m
      have hi := hηi_nn m
      have hp : 0 ≤ P_w m := le_max_left 0 _
      dsimp only [ε_mid]
      positivity
    have hε_zero : Tendsto ε_mid atTop (𝓝 0) := by
      have t1 : Tendsto (fun m : ℕ ↦ C_weyl * P_w m) atTop (𝓝 0) := by
        have h := hPw_zero.const_mul C_weyl; rwa [mul_zero] at h
      have t3 : Tendsto
          (fun m : ℕ ↦ C_disc * (twoLoopSpacing ℓ_conf M₀ (mesoSqrtOctave m)) ^ 2)
          atTop (𝓝 0) := by
        have h := ha_meso_sq.const_mul C_disc; rwa [mul_zero] at h
      have hs := ((t1.add hηu_zero).add t3).add hηi_zero
      rwa [add_zero, add_zero, add_zero] at hs
    refine single_order_shell_lipschitz_o4Haar_zero_mwwn F_sc hℓ Z_sc β_sc K hK_top
      k F_s hsep (hoff_shell hk (half_pos hsep.1)) K_iso B_K L_K ε_mid
      hBK_nn hLK_nn hε_nn hBK_zero hLK_zero hε_zero hK_inv ?_
    filter_upwards [hev_tel] with m hm
    obtain ⟨hm_bd, hm_lip, hm_step⟩ := hm
    refine ⟨hm_bd, hm_lip, fun n hn_sh hn_sq ↦ ?_⟩
    obtain ⟨h_uv, h_ir⟩ := hm_step n hn_sh hn_sq
    have hle_Pw : (∏ s ∈ Finset.Ico (mesoSqrtOctave m) m,
        weylStepFactor (7 / 11 : ℝ) s_shift s) ≤ P_w m := le_max_right 0 _
    have hCw_le : C_weyl * (∏ s ∈ Finset.Ico (mesoSqrtOctave m) m,
        weylStepFactor (7 / 11 : ℝ) s_shift s) ≤ C_weyl * P_w m :=
      mul_le_mul_of_nonneg_left hle_Pw hCw_nn
    have hsplit : siteCorrSites F_sc.wilsonPlaq (β_sc m)
          (cube4 (twoLoopTorusSide M₀ K m))
          (faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m)
            (cube4 (twoLoopTorusSide M₀ K m))) k
          (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₀ K m)) (n i)) -
        K_iso m (gridMidpointN (twoLoopSpacing ℓ_conf M₀ m) k n) =
      (siteCorrSites F_sc.wilsonPlaq (β_sc m)
          (cube4 (twoLoopTorusSide M₀ K m))
          (faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m)
            (cube4 (twoLoopTorusSide M₀ K m))) k
          (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₀ K m)) (n i)) - M_meso m n) +
      (M_meso m n - K_iso m (gridMidpointN (twoLoopSpacing ℓ_conf M₀ m) k n)) := by ring
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    dsimp only [ε_mid]
    linarith
  refine ⟨ho4_zero, fun k F_s ↦ ?_⟩
  let R₃₅ := rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)
  match k with
  | 0 =>
      refine tendsto_const_nhds.congr fun m ↦ ?_
      exact (faithfulRescaledCubeField_zero_and_one_pythagorean_rot_eq_zero F_sc
        (twoLoopTorusSide M₀ K) (twoLoopSpacing ℓ_conf M₀) β_sc Z_sc m R₃₅
        F_s (0 : OffDiagSchwartzSubmodule 1)).2.2.2.1.symm
  | 1 =>
      refine tendsto_const_nhds.congr fun m ↦ ?_
      exact (faithfulRescaledCubeField_zero_and_one_pythagorean_rot_eq_zero F_sc
        (twoLoopTorusSide M₀ K) (twoLoopSpacing ℓ_conf M₀) β_sc Z_sc m R₃₅
        (0 : OffDiagSchwartzSubmodule 0) F_s).2.2.2.2.2.2.2.symm
  | k₂ + 2 =>
      obtain ⟨δ, R_s, hsep⟩ := F_s.2
      let F_rot : OffDiagSchwartzSubmodule (k₂ + 2) :=
        ⟨schwartzO4N (k₂ + 2) R₃₅ F_s.1,
          ⟨δ, R_s, isOffDiagWithSep_schwartzO4N_mwwn (k₂ + 2) R₃₅ hsep⟩⟩
      have hsum : Tendsto (fun m : ℕ ↦
          let a_m := twoLoopSpacing ℓ_conf M₀ m
          let φ_m := faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m)
            (cube4 (twoLoopTorusSide M₀ K m))
          ‖latticeSchwinger F_sc.wilsonPlaq (β_sc m)
              (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m (k₂ + 2) F_rot.1 -
            o4HaarIsoSchwinger F_sc.wilsonPlaq (β_sc m)
              (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m (k₂ + 2) F_rot.1‖ +
          ‖latticeSchwinger F_sc.wilsonPlaq (β_sc m)
              (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m (k₂ + 2) F_s.1 -
            o4HaarIsoSchwinger F_sc.wilsonPlaq (β_sc m)
              (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m (k₂ + 2) F_s.1‖)
          atTop (𝓝 0) := by
        have h := (ho4_zero (by omega) F_rot).add (ho4_zero (by omega) F_s)
        rwa [add_zero] at h
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hsum
      exact (o4HaarIsoSchwinger_invariant_and_defect_le F_sc.wilsonPlaq (β_sc m)
        (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
        (faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m)
          (cube4 (twoLoopTorusSide M₀ K m))) (k₂ + 2) R₃₅ F_s.1).2

private lemma twoPointRadialAF_shell_lipschitz_mwwn
    (c_AF : ℝ) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    let K_af : SpacetimeN 2 → ℝ := fun x ↦ twoPointRadialAF c_AF (euclidNorm4 (x 0 - x 1))
    (∀ (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (x : SpacetimeN 2),
      K_af (o4EquivN 2 Q x) = K_af x) ∧
    (∀ x ∈ offDiagShell4D 2 δ₀, |K_af x| ≤ |c_AF| / δ₀ ^ 8) ∧
    (∀ x ∈ offDiagShell4D 2 δ₀, ∀ y ∈ offDiagShell4D 2 δ₀,
      |K_af x - K_af y| ≤ (36 * |c_AF| / δ₀ ^ 9) * ‖x - y‖) := by
  intro K_af
  have hd_ge : ∀ x ∈ offDiagShell4D 2 δ₀,
      δ₀ ≤ euclidNorm4 (x 0 - x 1) := fun x hx ↦ by
    unfold euclidNorm4
    rw [← Real.sqrt_sq hδ₀.le]
    exact Real.sqrt_le_sqrt (hx 0 1 (by decide))
  have htri_4 : ∀ u v : Spacetime4, euclidNorm4 (u + v) ≤ euclidNorm4 u + euclidNorm4 v := by
    intro u v
    have hu_nn : 0 ≤ euclidNorm4 u := Real.sqrt_nonneg _
    have hv_nn : 0 ≤ euclidNorm4 v := Real.sqrt_nonneg _
    have hcs_sq : (∑ μ : Fin 4, u μ * v μ) ^ 2 ≤ euclidNormSq4 u * euclidNormSq4 v :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
    have hprod_eq : euclidNormSq4 u * euclidNormSq4 v = (euclidNorm4 u * euclidNorm4 v) ^ 2 := by
      unfold euclidNorm4
      rw [mul_pow, Real.sq_sqrt (euclidNormSq4_nonneg u), Real.sq_sqrt (euclidNormSq4_nonneg v)]
    rw [hprod_eq] at hcs_sq
    have hcs : ∑ μ : Fin 4, u μ * v μ ≤ euclidNorm4 u * euclidNorm4 v :=
      (abs_le_of_sq_le_sq' hcs_sq (mul_nonneg hu_nn hv_nn)).2
    have hexp : euclidNormSq4 (u + v) =
        euclidNormSq4 u + 2 * (∑ μ : Fin 4, u μ * v μ) + euclidNormSq4 v := by
      unfold euclidNormSq4; simp only [Fin.sum_univ_four, Pi.add_apply]; ring
    have hrhs_sq : (euclidNorm4 u + euclidNorm4 v) ^ 2 =
        euclidNormSq4 u + 2 * (euclidNorm4 u * euclidNorm4 v) + euclidNormSq4 v := by
      have hexp2 : (euclidNorm4 u + euclidNorm4 v) ^ 2 =
          (euclidNorm4 u) ^ 2 + 2 * (euclidNorm4 u * euclidNorm4 v) +
            (euclidNorm4 v) ^ 2 := by ring
      rw [hexp2]; unfold euclidNorm4
      rw [Real.sq_sqrt (euclidNormSq4_nonneg u), Real.sq_sqrt (euclidNormSq4_nonneg v)]
    conv_lhs => unfold euclidNorm4
    exact Real.sqrt_le_iff.mpr ⟨add_nonneg hu_nn hv_nn, by linarith⟩
  have hnorm_lip : ∀ x y : SpacetimeN 2,
      |euclidNorm4 (x 0 - x 1) - euclidNorm4 (y 0 - y 1)| ≤ 4 * ‖x - y‖ := by
    intro x y
    set u := x 0 - x 1; set v := y 0 - y 1
    have hneg_n : ∀ w : Spacetime4, euclidNorm4 (-w) = euclidNorm4 w := fun w ↦ by
      unfold euclidNorm4 euclidNormSq4
      exact congrArg Real.sqrt (Finset.sum_congr rfl fun μ _ ↦ neg_sq (w μ))
    have h1 : euclidNorm4 u - euclidNorm4 v ≤ euclidNorm4 (u - v) := by
      have ht := htri_4 v (u - v); rw [add_sub_cancel] at ht; linarith
    have h2 : euclidNorm4 v - euclidNorm4 u ≤ euclidNorm4 (u - v) := by
      have ht := htri_4 u (v - u); rw [add_sub_cancel] at ht
      have hvu : v - u = -(u - v) := by ext μ; simp only [Pi.sub_apply, Pi.neg_apply]; ring
      rw [hvu, hneg_n] at ht; linarith
    have hcoord : ∀ μ : Fin 4, ((u - v) μ) ^ 2 ≤ 4 * ‖x - y‖ ^ 2 := fun μ ↦ by
      have heq : (u - v) μ = (x - y) 0 μ - (x - y) 1 μ := by
        dsimp only [u, v]; simp only [Pi.sub_apply]; ring
      have b0 : |(x - y) 0 μ| ≤ ‖x - y‖ := by
        rw [← Real.norm_eq_abs]
        exact (norm_le_pi_norm ((x - y) 0) μ).trans (norm_le_pi_norm (x - y) 0)
      have b1 : |(x - y) 1 μ| ≤ ‖x - y‖ := by
        rw [← Real.norm_eq_abs]
        exact (norm_le_pi_norm ((x - y) 1) μ).trans (norm_le_pi_norm (x - y) 1)
      have habs : |(u - v) μ| ≤ 2 * ‖x - y‖ := by
        rw [heq]; exact (abs_sub _ _).trans (by linarith)
      have hsq1 : ((u - v) μ) ^ 2 ≤ (2 * ‖x - y‖) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      exact hsq1.trans_eq (by ring)
    have hsq16 : euclidNormSq4 (u - v) ≤ (4 * ‖x - y‖) ^ 2 := by
      have h16 : (4 * ‖x - y‖) ^ 2 = 16 * ‖x - y‖ ^ 2 := by ring
      rw [h16]; unfold euclidNormSq4; simp only [Fin.sum_univ_four]
      linarith [hcoord 0, hcoord 1, hcoord 2, hcoord 3]
    exact (abs_le.mpr ⟨by linarith, h1⟩).trans
      (Real.sqrt_le_iff.mpr ⟨by positivity, hsq16⟩)
  refine ⟨fun Q x ↦ ?_, fun x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
  · dsimp only [K_af]
    have hsub : o4EquivN 2 Q x 0 - o4EquivN 2 Q x 1 = o4Equiv4 Q (x 0 - x 1) :=
      ((o4Equiv4 Q).map_sub (x 0) (x 1)).symm
    have hn : euclidNorm4 (o4EquivN 2 Q x 0 - o4EquivN 2 Q x 1) = euclidNorm4 (x 0 - x 1) := by
      unfold euclidNorm4; rw [hsub, euclidNormSq4_o4Equiv4]
    rw [hn]
  · have hdx := hd_ge x hx
    have hd8 : δ₀ ^ 8 ≤ (euclidNorm4 (x 0 - x 1)) ^ 8 := pow_le_pow_left₀ hδ₀.le hdx 8
    have hδ8_pos : 0 < δ₀ ^ 8 := pow_pos hδ₀ 8
    have hd8_pos : 0 < (euclidNorm4 (x 0 - x 1)) ^ 8 := lt_of_lt_of_le hδ8_pos hd8
    dsimp only [K_af]; unfold twoPointRadialAF
    have hden : δ₀ ^ 8 ≤
        (euclidNorm4 (x 0 - x 1)) ^ 8 *
          (1 + (Real.log (1 / euclidNorm4 (x 0 - x 1))) ^ 2) :=
      hd8.trans (le_mul_of_one_le_right hd8_pos.le
        (by linarith [sq_nonneg (Real.log (1 / euclidNorm4 (x 0 - x 1)))]))
    rw [abs_div, abs_of_pos (lt_of_lt_of_le hδ8_pos hden)]
    exact div_le_div₀ (abs_nonneg c_AF) le_rfl hδ8_pos hden
  · set a := euclidNorm4 (x 0 - x 1)
    set b := euclidNorm4 (y 0 - y 1)
    have ha := hd_ge x hx; have hb := hd_ge y hy
    have ha_pos : 0 < a := lt_of_lt_of_le hδ₀ ha
    have hb_pos : 0 < b := lt_of_lt_of_le hδ₀ hb
    have hδ9_pos : 0 < δ₀ ^ 9 := pow_pos hδ₀ 9
    have hp8 : |1 / a ^ 8 - 1 / b ^ 8| ≤ (8 / δ₀ ^ 9) * |a - b| := by
      have hterm : ∀ j : ℕ, 1 ≤ j → j ≤ 8 →
          1 / (a ^ j * b ^ (9 - j)) ≤ 1 / δ₀ ^ 9 := fun j _ hj8 ↦ by
        have heq9 : δ₀ ^ 9 = δ₀ ^ j * δ₀ ^ (9 - j) := by
          rw [← pow_add, show j + (9 - j) = 9 by omega]
        refine div_le_div₀ zero_le_one le_rfl hδ9_pos ?_
        rw [heq9]
        exact mul_le_mul (pow_le_pow_left₀ hδ₀.le ha j)
          (pow_le_pow_left₀ hδ₀.le hb (9 - j))
          (pow_nonneg hδ₀.le _) (pow_nonneg ha_pos.le _)
      set S_8 : ℝ :=
        1 / (a ^ 8 * b ^ 1) + 1 / (a ^ 7 * b ^ 2) + 1 / (a ^ 6 * b ^ 3) +
          1 / (a ^ 5 * b ^ 4) + 1 / (a ^ 4 * b ^ 5) + 1 / (a ^ 3 * b ^ 6) +
          1 / (a ^ 2 * b ^ 7) + 1 / (a ^ 1 * b ^ 8)
      have hS8_nn : 0 ≤ S_8 := by dsimp only [S_8]; positivity
      have hS8_le : S_8 ≤ 8 / δ₀ ^ 9 := by
        have t1 := hterm 8 (by omega) (by omega); have t2 := hterm 7 (by omega) (by omega)
        have t3 := hterm 6 (by omega) (by omega); have t4 := hterm 5 (by omega) (by omega)
        have t5 := hterm 4 (by omega) (by omega); have t6 := hterm 3 (by omega) (by omega)
        have t7 := hterm 2 (by omega) (by omega); have t8 := hterm 1 (by omega) (by omega)
        have h8 : 8 / δ₀ ^ 9 = 8 * (1 / δ₀ ^ 9) := by ring
        rw [h8]; dsimp only [S_8]; linarith
      have hid : 1 / a ^ 8 - 1 / b ^ 8 = (b - a) * S_8 := by
        dsimp only [S_8]; field_simp [ha_pos.ne', hb_pos.ne']; ring
      rw [hid, abs_mul, abs_sub_comm, abs_of_nonneg hS8_nn, mul_comm]
      exact mul_le_mul_of_nonneg_right hS8_le (abs_nonneg _)
    set A_x := Real.log (1 / a); set A_y := Real.log (1 / b)
    have hlog_d : |A_x - A_y| ≤ |a - b| / δ₀ := by
      have hst : ∀ {u v : ℝ}, δ₀ ≤ u → u ≤ v →
          0 ≤ Real.log v - Real.log u ∧ Real.log v - Real.log u ≤ (v - u) / δ₀ := by
        intro u v hu huv
        have hu_p : 0 < u := lt_of_lt_of_le hδ₀ hu
        have hv_p : 0 < v := lt_of_lt_of_le hu_p huv
        have hexp := Real.add_one_le_exp (Real.log (v / u))
        rw [Real.exp_log (div_pos hv_p hu_p)] at hexp
        have h1 : Real.log v - Real.log u ≤ (v - u) / u := by
          rw [← Real.log_div hv_p.ne' hu_p.ne']
          have hdiv : v / u - 1 = (v - u) / u := by field_simp [hu_p.ne']
          linarith
        exact ⟨sub_nonneg.mpr (Real.log_le_log hu_p huv),
          h1.trans (div_le_div₀ (sub_nonneg.mpr huv) le_rfl hδ₀ hu)⟩
      have hrew : A_x - A_y = Real.log b - Real.log a := by
        dsimp only [A_x, A_y]; rw [one_div, one_div, Real.log_inv, Real.log_inv]; ring
      rw [hrew]
      rcases le_total a b with hab | hba
      · obtain ⟨hnn, hle⟩ := hst ha hab
        rwa [abs_of_nonneg hnn, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]
      · obtain ⟨hnn, hle⟩ := hst hb hba
        rwa [abs_sub_comm, abs_of_nonneg hnn, abs_of_nonneg (sub_nonneg.mpr hba)]
    have hAx_p : 0 < 1 + A_x ^ 2 := by positivity
    have hAy_p : 0 < 1 + A_y ^ 2 := by positivity
    have hsq_d : |1 / (1 + A_x ^ 2) - 1 / (1 + A_y ^ 2)| ≤ |a - b| / δ₀ := by
      have halg : 1 / (1 + A_x ^ 2) - 1 / (1 + A_y ^ 2) =
          (A_y - A_x) * ((A_y + A_x) / ((1 + A_x ^ 2) * (1 + A_y ^ 2))) := by
        field_simp [hAx_p.ne', hAy_p.ne']; ring
      have h2x : 2 * |A_x| ≤ 1 + A_x ^ 2 := by
        have h0 := sq_nonneg (|A_x| - 1)
        have heq : (|A_x| - 1) ^ 2 = |A_x| ^ 2 - 2 * |A_x| + 1 := by ring
        rw [heq, sq_abs] at h0; linarith
      have h2y : 2 * |A_y| ≤ 1 + A_y ^ 2 := by
        have h0 := sq_nonneg (|A_y| - 1)
        have heq : (|A_y| - 1) ^ 2 = |A_y| ^ 2 - 2 * |A_y| + 1 := by ring
        rw [heq, sq_abs] at h0; linarith
      have hsum_le : |A_y + A_x| ≤ (1 + A_x ^ 2) * (1 + A_y ^ 2) := by
        have htri := abs_add_le A_y A_x
        have hexp : (1 + A_x ^ 2) * (1 + A_y ^ 2) =
            1 + A_x ^ 2 + A_y ^ 2 + A_x ^ 2 * A_y ^ 2 := by ring
        rw [hexp]
        linarith [sq_nonneg A_x, sq_nonneg A_y, show 0 ≤ A_x ^ 2 * A_y ^ 2 by positivity]
      rw [halg, abs_mul, abs_sub_comm, abs_div, abs_of_pos (mul_pos hAx_p hAy_p)]
      exact (mul_le_of_le_one_right (abs_nonneg _)
        ((div_le_one (mul_pos hAx_p hAy_p)).mpr hsum_le)).trans hlog_d
    have hrew : K_af x - K_af y =
        c_AF * ((1 / a ^ 8 - 1 / b ^ 8) * (1 / (1 + A_x ^ 2)) +
          (1 / b ^ 8) * (1 / (1 + A_x ^ 2) - 1 / (1 + A_y ^ 2))) := by
      dsimp only [K_af]; unfold twoPointRadialAF
      change c_AF / (a ^ 8 * (1 + A_x ^ 2)) - c_AF / (b ^ 8 * (1 + A_y ^ 2)) = _
      field_simp [ha_pos.ne', hb_pos.ne', hAx_p.ne', hAy_p.ne']; ring
    rw [hrew, abs_mul]
    have t1 : |(1 / a ^ 8 - 1 / b ^ 8) * (1 / (1 + A_x ^ 2))| ≤
        (8 / δ₀ ^ 9) * |a - b| := by
      rw [abs_mul, abs_of_pos (div_pos one_pos hAx_p)]
      exact (mul_le_of_le_one_right (abs_nonneg _)
        ((div_le_one hAx_p).mpr (by linarith [sq_nonneg A_x]))).trans hp8
    have t2 : |(1 / b ^ 8) * (1 / (1 + A_x ^ 2) - 1 / (1 + A_y ^ 2))| ≤
        (1 / δ₀ ^ 9) * |a - b| := by
      rw [abs_mul, abs_of_pos (div_pos one_pos (pow_pos hb_pos 8))]
      calc (1 / b ^ 8) * |1 / (1 + A_x ^ 2) - 1 / (1 + A_y ^ 2)|
          ≤ (1 / δ₀ ^ 8) * (|a - b| / δ₀) :=
            mul_le_mul (div_le_div₀ zero_le_one le_rfl (pow_pos hδ₀ 8)
              (pow_le_pow_left₀ hδ₀.le hb 8)) hsq_d (abs_nonneg _) (by positivity)
        _ = (1 / δ₀ ^ 9) * |a - b| := by field_simp [hδ₀.ne']
    have hin : |(1 / a ^ 8 - 1 / b ^ 8) * (1 / (1 + A_x ^ 2)) +
        (1 / b ^ 8) * (1 / (1 + A_x ^ 2) - 1 / (1 + A_y ^ 2))| ≤
        (9 / δ₀ ^ 9) * |a - b| :=
      (abs_add_le _ _).trans ((add_le_add t1 t2).trans_eq (by ring))
    calc |c_AF| * |(1 / a ^ 8 - 1 / b ^ 8) * (1 / (1 + A_x ^ 2)) +
            (1 / b ^ 8) * (1 / (1 + A_x ^ 2) - 1 / (1 + A_y ^ 2))|
        ≤ |c_AF| * ((9 / δ₀ ^ 9) * |a - b|) :=
          mul_le_mul_of_nonneg_left hin (abs_nonneg c_AF)
      _ ≤ |c_AF| * ((9 / δ₀ ^ 9) * (4 * ‖x - y‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hnorm_lip x y) (by positivity))
            (abs_nonneg c_AF)
      _ = (36 * |c_AF| / δ₀ ^ 9) * ‖x - y‖ := by ring

/-- **MWWN2b (`twoPoint_mesoWeyl_twoPointRadialAF_implies_hrot`):**
    `k = 2` specialization of `MWWN2a` directly to `twoPointRadialAF c_AF |x 0 - x 1|`
    with **zero** `ContDiff ℝ 2` diagonal cutoff construction: telescoping `siteCorrSites`
    through `M_meso m n` at octave `mesoSqrtOctave m` yields both `o4HaarIsoSchwinger`
    convergence and `k = 2` Pythagorean `(3 / 5, 4 / 5)` rotational defect `→ 0`. -/
theorem twoPoint_mesoWeyl_twoPointRadialAF_implies_hrot
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    (c_AF : ℝ) (Z_sc β_sc : ℕ → ℝ) (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop)
    {s_shift : ℕ} (hsh : 1 ≤ s_shift)
    (hoff_shell2 : ∀ {δ : ℝ}, 0 < δ →
      ∃ B_shell : ℝ, 0 ≤ B_shell ∧ ∀ᶠ m : ℕ in atTop,
        ∀ x ∈ offDiagShell4D 2 δ,
          x ∈ ballN 2 ((twoLoopTorusSide M₀ K m : ℝ) * twoLoopSpacing ℓ_conf M₀ m / 4) →
          |siteCorr F_sc.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
            (faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m)
              (cube4 (twoLoopTorusSide M₀ K m))) 2 x| ≤ B_shell)
    (htel2 : ∀ {δ R_s : ℝ}, 0 < δ → 0 < R_s →
      ∃ (M_meso : ℕ → (Fin 2 → Fin 4 → ℤ) → ℝ)
        (η_uv η_ir : ℕ → ℝ) (C_weyl C_disc : ℝ),
        0 ≤ C_weyl ∧ 0 ≤ C_disc ∧
        (∀ m : ℕ, 0 ≤ η_uv m) ∧ (∀ m : ℕ, 0 ≤ η_ir m) ∧
        Tendsto η_uv atTop (𝓝 0) ∧ Tendsto η_ir atTop (𝓝 0) ∧
        ∀ᶠ m : ℕ in atTop,
          let a_m := twoLoopSpacing ℓ_conf M₀ m
          let N_m := twoLoopTorusSide M₀ K m
          let φ_m := faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m) (cube4 N_m)
          ∀ n : Fin 2 → Fin 4 → ℤ,
            gridMidpointN a_m 2 n ∈ offDiagShell4D 2 (δ / 2) →
            (∀ i : Fin 2, euclidNormSq4 (gridMidpointN a_m 2 n i) ≤ (2 * R_s + 2) ^ 2) →
            |siteCorrSites F_sc.wilsonPlaq (β_sc m) (cube4 N_m) φ_m 2
                (fun i ↦ idxSite (cube4 N_m) (n i)) - M_meso m n| ≤
              C_weyl * (∏ s ∈ Finset.Ico (mesoSqrtOctave m) m,
                weylStepFactor (7 / 11 : ℝ) s_shift s) + η_uv m ∧
            |M_meso m n - twoPointRadialAF c_AF
                (euclidNorm4 (gridMidpointN a_m 2 n 0 - gridMidpointN a_m 2 n 1))| ≤
              C_disc * (twoLoopSpacing ℓ_conf M₀ (mesoSqrtOctave m)) ^ 2 + η_ir m) :
    ∀ (F_s : OffDiagSchwartzSubmodule 2),
      Tendsto (fun m : ℕ ↦
        let a_m := twoLoopSpacing ℓ_conf M₀ m
        let φ_m := faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m)
          (cube4 (twoLoopTorusSide M₀ K m))
        ‖latticeSchwinger F_sc.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m 2 F_s.1 -
          o4HaarIsoSchwinger F_sc.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m 2 F_s.1‖)
        atTop (𝓝 0) ∧
      Tendsto (fun m : ℕ ↦
        latticeSchwinger F_sc.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
            (faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m)
              (cube4 (twoLoopTorusSide M₀ K m))) 2
            (schwartzO4N 2 (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F_s.1) -
          latticeSchwinger F_sc.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
            (faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m)
              (cube4 (twoLoopTorusSide M₀ K m))) 2 F_s.1)
        atTop (𝓝 0) := by
  have hM₀_pos : 0 < M₀ := Nat.pos_of_ne_zero (NeZero.ne M₀)
  have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₀ K m) :=
    fun m ↦ ⟨(twoLoopTorusSide_pos hM₀_pos K m).ne'⟩
  obtain ⟨-, -, -, ha_zero⟩ := twoLoopSpacing_properties hℓ hM₀_pos
  obtain ⟨-, -, -, -, -, ha_meso_sq, -, hw711_zero, -, -, -⟩ :=
    mesoSqrtOctave_weyl_and_spacing_tendsto_zero one_pos hℓ M₀
      (by norm_num : (0 : ℝ) < 7 / 11) hsh 0 0
  have ho4_2 : ∀ (F_s : OffDiagSchwartzSubmodule 2),
      Tendsto (fun m : ℕ ↦
        let a_m := twoLoopSpacing ℓ_conf M₀ m
        let φ_m := faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m)
          (cube4 (twoLoopTorusSide M₀ K m))
        ‖latticeSchwinger F_sc.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m 2 F_s.1 -
          o4HaarIsoSchwinger F_sc.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m 2 F_s.1‖)
        atTop (𝓝 0) := by
    intro F_s
    obtain ⟨δ, R_s, hsep⟩ := F_s.2
    have hδ2 : 0 < δ / 2 := half_pos hsep.1
    obtain ⟨hK_inv, hK_bd, hK_lip⟩ := twoPointRadialAF_shell_lipschitz_mwwn c_AF hδ2
    obtain ⟨M_meso, η_uv, η_ir, C_weyl, C_disc,
      hCw_nn, hCd_nn, hηu_nn, hηi_nn, hηu_zero, hηi_zero, hev2⟩ := htel2 hsep.1 hsep.2.1
    set B₀ : ℝ := |c_AF| / (δ / 2) ^ 8
    set L₀ : ℝ := 36 * |c_AF| / (δ / 2) ^ 9
    have hB₀_zero :
        Tendsto (fun m : ℕ ↦ B₀ * twoLoopSpacing ℓ_conf M₀ m) atTop (𝓝 0) := by
      have h := ha_zero.const_mul B₀; rwa [mul_zero] at h
    have hL₀_zero :
        Tendsto (fun m : ℕ ↦ L₀ * twoLoopSpacing ℓ_conf M₀ m) atTop (𝓝 0) := by
      have h := ha_zero.const_mul L₀; rwa [mul_zero] at h
    let P_w : ℕ → ℝ := fun m ↦
      max 0 (∏ s ∈ Finset.Ico (mesoSqrtOctave m) m, weylStepFactor (7 / 11 : ℝ) s_shift s)
    have hPw_zero : Tendsto P_w atTop (𝓝 0) := by
      have h := (tendsto_const_nhds (x := (0 : ℝ))).max hw711_zero
      rwa [max_self] at h
    let ε_mid : ℕ → ℝ := fun m ↦
      C_weyl * P_w m + η_uv m +
        C_disc * (twoLoopSpacing ℓ_conf M₀ (mesoSqrtOctave m)) ^ 2 + η_ir m
    have hε_nn : ∀ m : ℕ, 0 ≤ ε_mid m := fun m ↦ by
      have hu := hηu_nn m
      have hi := hηi_nn m
      have hp : 0 ≤ P_w m := le_max_left 0 _
      dsimp only [ε_mid]
      positivity
    have hε_zero : Tendsto ε_mid atTop (𝓝 0) := by
      have t1 : Tendsto (fun m : ℕ ↦ C_weyl * P_w m) atTop (𝓝 0) := by
        have h := hPw_zero.const_mul C_weyl; rwa [mul_zero] at h
      have t3 : Tendsto
          (fun m : ℕ ↦ C_disc * (twoLoopSpacing ℓ_conf M₀ (mesoSqrtOctave m)) ^ 2)
          atTop (𝓝 0) := by
        have h := ha_meso_sq.const_mul C_disc; rwa [mul_zero] at h
      have hs := ((t1.add hηu_zero).add t3).add hηi_zero
      rwa [add_zero, add_zero, add_zero] at hs
    refine single_order_shell_lipschitz_o4Haar_zero_mwwn F_sc hℓ Z_sc β_sc K hK_top
      2 F_s hsep (hoff_shell2 hδ2)
      (fun _ x ↦ twoPointRadialAF c_AF (euclidNorm4 (x 0 - x 1)))
      (fun _ ↦ B₀) (fun _ ↦ L₀) ε_mid
      (fun _ ↦ by dsimp only [B₀]; positivity)
      (fun _ ↦ by dsimp only [L₀]; positivity)
      hε_nn hB₀_zero hL₀_zero hε_zero
      (fun _ Q x ↦ hK_inv Q x) ?_
    filter_upwards [hev2] with m hm
    refine ⟨fun x hx ↦ hK_bd x hx.1, fun x hx y hy ↦ hK_lip x hx.1 y hy.1,
      fun n hn_sh hn_sq ↦ ?_⟩
    obtain ⟨h_uv, h_ir⟩ := hm n hn_sh hn_sq
    have hCw_le : C_weyl * (∏ s ∈ Finset.Ico (mesoSqrtOctave m) m,
        weylStepFactor (7 / 11 : ℝ) s_shift s) ≤ C_weyl * P_w m :=
      mul_le_mul_of_nonneg_left (le_max_right 0 _) hCw_nn
    have hsplit : siteCorrSites F_sc.wilsonPlaq (β_sc m)
          (cube4 (twoLoopTorusSide M₀ K m))
          (faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m)
            (cube4 (twoLoopTorusSide M₀ K m))) 2
          (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₀ K m)) (n i)) -
        twoPointRadialAF c_AF
          (euclidNorm4 (gridMidpointN (twoLoopSpacing ℓ_conf M₀ m) 2 n 0 -
            gridMidpointN (twoLoopSpacing ℓ_conf M₀ m) 2 n 1)) =
      (siteCorrSites F_sc.wilsonPlaq (β_sc m)
          (cube4 (twoLoopTorusSide M₀ K m))
          (faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m)
            (cube4 (twoLoopTorusSide M₀ K m))) 2
          (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₀ K m)) (n i)) - M_meso m n) +
      (M_meso m n - twoPointRadialAF c_AF
          (euclidNorm4 (gridMidpointN (twoLoopSpacing ℓ_conf M₀ m) 2 n 0 -
            gridMidpointN (twoLoopSpacing ℓ_conf M₀ m) 2 n 1))) := by ring
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    dsimp only [ε_mid]
    linarith
  intro F_s
  let R₃₅ := rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)
  obtain ⟨δ, R_s, hsep⟩ := F_s.2
  let F_rot : OffDiagSchwartzSubmodule 2 :=
    ⟨schwartzO4N 2 R₃₅ F_s.1,
      ⟨δ, R_s, isOffDiagWithSep_schwartzO4N_mwwn 2 R₃₅ hsep⟩⟩
  refine ⟨ho4_2 F_s, ?_⟩
  have hsum : Tendsto (fun m : ℕ ↦
      let a_m := twoLoopSpacing ℓ_conf M₀ m
      let φ_m := faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m)
        (cube4 (twoLoopTorusSide M₀ K m))
      ‖latticeSchwinger F_sc.wilsonPlaq (β_sc m)
          (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m 2 F_rot.1 -
        o4HaarIsoSchwinger F_sc.wilsonPlaq (β_sc m)
          (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m 2 F_rot.1‖ +
      ‖latticeSchwinger F_sc.wilsonPlaq (β_sc m)
          (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m 2 F_s.1 -
        o4HaarIsoSchwinger F_sc.wilsonPlaq (β_sc m)
          (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m 2 F_s.1‖)
      atTop (𝓝 0) := by
    have h := (ho4_2 F_rot).add (ho4_2 F_s); rwa [add_zero] at h
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hsum
  exact (o4HaarIsoSchwinger_invariant_and_defect_le F_sc.wilsonPlaq (β_sc m)
    (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
    (faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m)
      (cube4 (twoLoopTorusSide M₀ K m))) 2 R₃₅ F_s.1).2

/-! ## Section 3 (`MWWN3`): Genuine `linkHaar4D` Separated vs Coincident Schwinger–Dyson
    Dichotomy and Strictly Time-Ordered `O(a²)` / `o(a)` `hEuclid_ward` Bridge -/

/-- **MWWN3a (`su2_linkHaar4D_schwingerDyson_disjoint_vs_coincident_plaquette`):**
    Two-sided genuine 4D `SU2Group` `linkHaar4D` / `ymExpect4D` contact-term dichotomy on
    `cube4 L` (`2 ≤ L`):
    1. **Separated spectator plaquette (`z_spec 2 ≠ 0`):** For `e₀ = (0, 0)`,
       `p_spec = ⟨z_spec, ⟨(0, 1), by decide⟩⟩` (`z_spec 2 ≠ 0`), and **every**
       `β : ℝ`, `g : SU2Group`, and continuous `T_loc`,
       `p_spec ∉ linkStaplePlaquettes (cube4 L) e₀` and the `ymExpect4D` Schwinger–Dyson
       identity with spectator `charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p_spec)`
       holds with **identically zero contact term**;
    2. **Coincident spectator plaquette (`z_spec = 0`, omitting separation!):** At `p₀ =
       ⟨0, ⟨(0, 1), by decide⟩⟩`, `g = su2NegOne`, `T_loc U := charPlaq SU2Group su2FundRep
       (plaquetteHolonomy4D U p₀)`, and `β = 0` (`linkHaar4D SU2Group (cube4 L)`), the same
       expectation equals **`-2 ≠ 0`**, certifying on `linkHaar4D` that off-diagonal
       separation is strictly necessary. -/
theorem su2_linkHaar4D_schwingerDyson_disjoint_vs_coincident_plaquette
    (L : ℕ) [NeZero L] (hL : 2 ≤ L)
    (z_spec : Site4D (cube4 L)) (hz_sep : z_spec 2 ≠ 0) :
    let s₂ := charPlaq SU2Group su2FundRep
    let e₀ : Link4D (cube4 L) := (0, 0)
    let p_spec : Plaquette4D (cube4 L) := ⟨z_spec, ⟨(0, 1), by decide⟩⟩
    let p₀ : Plaquette4D (cube4 L) := ⟨0, ⟨(0, 1), by decide⟩⟩
    p_spec ∉ linkStaplePlaquettes (cube4 L) e₀ ∧
    (∀ (β : ℝ) (g : SU2Group) {T_loc : (Link4D (cube4 L) → SU2Group) → ℝ},
      Continuous T_loc →
      ymExpect4D SU2Group s₂ β (cube4 L)
        (fun U ↦
          (T_loc (linkMul e₀ g U) *
              Real.exp (linkMulDeltaAction s₂ β e₀ g U) - T_loc U) *
            s₂ (plaquetteHolonomy4D U p_spec)) = 0) ∧
    ymExpect4D SU2Group s₂ 0 (cube4 L)
      (fun U ↦
        (s₂ (plaquetteHolonomy4D (linkMul e₀ su2NegOne U) p₀) *
            Real.exp (linkMulDeltaAction s₂ 0 e₀ su2NegOne U) -
          s₂ (plaquetteHolonomy4D U p₀)) *
          s₂ (plaquetteHolonomy4D U p₀)) = -2 := by
  intro s₂ e₀ p_spec p₀
  have hs_cont : Continuous s₂ := continuous_charPlaq SU2Group su2FundRep
  -- 1. `p_spec ∉ linkStaplePlaquettes (cube4 L) e₀`:
  have hnot_mem : p_spec ∉ linkStaplePlaquettes (cube4 L) e₀ := by
    intro hmem
    unfold linkStaplePlaquettes at hmem
    rw [Finset.mem_filter] at hmem
    rcases hmem.2 with h1 | h2 | h3 | h4
    · have hz0 : z_spec = 0 := (Prod.ext_iff.mp h1).1
      exact hz_sep (by rw [hz0]; rfl)
    · have hb : (1 : Fin 4) = 0 := (Prod.ext_iff.mp h2).2
      exact absurd hb (by decide)
    · have hsh : shiftSite4D z_spec 1 = 0 := (Prod.ext_iff.mp h3).1
      have hc2 := congrFun hsh 2
      simp only [shiftSite4D, Function.update_of_ne (by decide : (2 : Fin 4) ≠ 1)] at hc2
      exact hz_sep hc2
    · have hb : (1 : Fin 4) = 0 := (Prod.ext_iff.mp h4).2
      exact absurd hb (by decide)
  -- 2. Zero contact term for separated `p_spec` across all `β`, `g`, `T_loc`:
  have hzero_sep : ∀ (β : ℝ) (g : SU2Group) {T_loc : (Link4D (cube4 L) → SU2Group) → ℝ},
      Continuous T_loc →
      ymExpect4D SU2Group s₂ β (cube4 L)
        (fun U ↦
          (T_loc (linkMul e₀ g U) *
              Real.exp (linkMulDeltaAction s₂ β e₀ g U) - T_loc U) *
            s₂ (plaquetteHolonomy4D U p_spec)) = 0 := by
    intro β g T_loc hT
    let F_prod : (Link4D (cube4 L) → SU2Group) → ℝ :=
      fun U ↦ T_loc U * s₂ (plaquetteHolonomy4D U p_spec)
    have hF_cont : Continuous F_prod :=
      hT.mul (hs_cont.comp (continuous_plaquetteHolonomy4D SU2Group p_spec))
    have hsd := (ymExpect4D_linkMul_schwingerDyson SU2Group hs_cont β e₀ g hF_cont).1
    have hinv_spec : ∀ U : Link4D (cube4 L) → SU2Group,
        plaquetteHolonomy4D (linkMul e₀ g U) p_spec = plaquetteHolonomy4D U p_spec :=
      fun U ↦ plaquetteHolonomy4D_linkMul_of_not_mem_staple e₀ g U hnot_mem
    have hlhs : (fun U : Link4D (cube4 L) → SU2Group ↦
          (T_loc (linkMul e₀ g U) *
              Real.exp (linkMulDeltaAction s₂ β e₀ g U) - T_loc U) *
            s₂ (plaquetteHolonomy4D U p_spec)) =
        fun U ↦ F_prod (linkMul e₀ g U) * Real.exp (linkMulDeltaAction s₂ β e₀ g U) -
          F_prod U := by
      funext U
      dsimp only [F_prod]
      rw [hinv_spec U]
      ring
    have hc_mul : Continuous (fun U : Link4D (cube4 L) → SU2Group ↦
        F_prod (linkMul e₀ g U) * Real.exp (linkMulDeltaAction s₂ β e₀ g U)) := by
      have hlm : Continuous (linkMul e₀ g) :=
        continuous_pi fun e ↦ by
          unfold linkMul
          split_ifs
          · exact continuous_const.mul (continuous_apply e)
          · exact continuous_apply e
      have hda : Continuous (fun U : Link4D (cube4 L) → SU2Group ↦
          linkMulDeltaAction s₂ β e₀ g U) := by
        unfold linkMulDeltaAction
        refine continuous_const.mul (continuous_finsetSum _ fun p _ ↦ ?_)
        exact (hs_cont.comp ((continuous_plaquetteHolonomy4D SU2Group p).comp hlm)).sub
          (hs_cont.comp (continuous_plaquetteHolonomy4D SU2Group p))
      exact (hF_cont.comp hlm).mul (Real.continuous_exp.comp hda)
    rw [hlhs, Aperanton.Peristrophe.ymExpect4D_sub hs_cont β hc_mul hF_cont, hsd, sub_self]
  refine ⟨hnot_mem, hzero_sep, ?_⟩
  -- 3. Coincident `p₀` at `β = 0`, `g = su2NegOne` evaluates to `-2`:
  have h1ne0 : (1 : ZMod L) ≠ 0 := by
    intro h0
    have hdvd : L ∣ 1 := (ZMod.natCast_eq_zero_iff 1 L).mp (by rwa [Nat.cast_one])
    exact absurd (Nat.le_of_dvd one_pos hdvd) (by omega)
  have hplaq_neg : ∀ U : Link4D (cube4 L) → SU2Group,
      plaquetteHolonomy4D (linkMul e₀ su2NegOne U) p₀ =
        su2NegOne * plaquetteHolonomy4D U p₀ := by
    intro U
    dsimp only [p₀, e₀]
    unfold plaquetteHolonomy4D linkMul
    have hne1 : (shiftSite4D (0 : Site4D (cube4 L)) 0, (1 : Fin 4)) ≠ (0, 0) :=
      fun h ↦ absurd (show (1 : Fin 4) = 0 from congrArg Prod.snd h) (by decide)
    have hne2 : (shiftSite4D (0 : Site4D (cube4 L)) 1, (0 : Fin 4)) ≠ (0, 0) := by
      intro h
      have hs1 := congrFun (congrArg Prod.fst h) 1
      simp only [shiftSite4D, Function.update_self, Pi.zero_apply, zero_add] at hs1
      exact h1ne0 hs1
    have hne3 : ((0 : Site4D (cube4 L)), (1 : Fin 4)) ≠ (0, 0) :=
      fun h ↦ absurd (show (1 : Fin 4) = 0 from congrArg Prod.snd h) (by decide)
    simp only [↓reduceIte, hne1, hne2, hne3]
    simp only [mul_assoc]
  have hfn_eq : (fun U : Link4D (cube4 L) → SU2Group ↦
        (s₂ (plaquetteHolonomy4D (linkMul e₀ su2NegOne U) p₀) *
            Real.exp (linkMulDeltaAction s₂ 0 e₀ su2NegOne U) -
          s₂ (plaquetteHolonomy4D U p₀)) *
          s₂ (plaquetteHolonomy4D U p₀)) =
      fun U ↦ (-2 : ℝ) * (s₂ (plaquetteHolonomy4D U p₀)) ^ 2 := by
    funext U
    have hda0 : linkMulDeltaAction s₂ 0 e₀ su2NegOne U = 0 := by
      unfold linkMulDeltaAction; ring
    have hs_neg : s₂ (plaquetteHolonomy4D (linkMul e₀ su2NegOne U) p₀) =
        -s₂ (plaquetteHolonomy4D U p₀) := by
      rw [hplaq_neg U]
      exact charPlaq_negOne_mul (plaquetteHolonomy4D U p₀)
    rw [hda0, Real.exp_zero, mul_one, hs_neg]
    ring
  have hm2 : ymExpect4D SU2Group s₂ 0 (cube4 L)
      (fun U ↦ (s₂ (plaquetteHolonomy4D U p₀)) ^ 2) = 1 := by
    have hp_side : 1 < cube4 L p₀.2.1.2 := hL
    have h := ymExpect4D_beta_zero_plaquette s₂ p₀ hp_side
      (f := fun g ↦ s₂ g ^ 2) (hs_cont.pow 2)
    rw [h]
    exact su2_haar_char_moment_two
  rw [hfn_eq, Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul, hm2]
  ring

/-- **MWWN3b (`strictTimeOrdered_euclid_ward_of_sublinear_symDiffStress`):**
    1. Exact subtype equality `slotDirDerivOffDiag n i₀ u G_s = offDiagSlotDirDeriv n i₀ u G_s`;
    2. `hoffB`-free reduction of `CLLC4`'s strictly time-ordered Euclidean Ward identity
       `hEuclid_ward` (`L3375–3380`): whenever on strictly time-ordered separated points
       `y ∈ offDiagShell4D (m + 1) δ ∩ ballN (m + 1) ((N_lat k : ℝ) * a_lat k / 4)`
       (`∀ j : Fin m, 0 < y j.succ 0 - y j.castSucc 0`), the unrescaled symmetric difference
       expectation satisfies `|ymExpect4D ...| ≤ 2 * a_lat k * ε_div k` with `ε_div → 0`
       (covering `C_ward * (a_lat k) ^ 2` operator-mixing remainders via
       `ε_div k := (C_ward / 2) * a_lat k`), both `latticeMixedSchwinger ... latRenormSymDivStress
       → 0` and `CLLC4`'s `offDiagSlotDirDeriv` `hEuclid_ward` hold identically. -/
theorem strictTimeOrdered_euclid_ward_of_sublinear_symDiffStress
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d d_aux : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (R_aux : ContUnitaryRep G d_aux)
    (N_lat : ℕ → ℕ) [∀ k : ℕ, NeZero (N_lat k)]
    (a_lat β_G : ℕ → ℝ) (ha_pos : ∀ k : ℕ, 0 < a_lat k)
    (ha_zero : Tendsto a_lat atTop (𝓝 0))
    (hIR : Tendsto (fun k : ℕ ↦ (N_lat k : ℝ) * a_lat k) atTop atTop)
    (φ_0pp : ∀ k : ℕ, Site4D (cube4 (N_lat k)) → (Link4D (cube4 (N_lat k)) → G) → ℝ)
    (hφ_cont : ∀ (k : ℕ) (x : Site4D (cube4 (N_lat k))), Continuous (φ_0pp k x))
    (P : CurvatureRenormTower4D)
    (S_mix : ∀ n : ℕ,
      (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hLat_mix : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeMixedSchwinger C.wilsonPlaq (β_G k) (cube4 (N_lat k)) (a_lat k) n
          (fun j ↦ latticeChannelObs4D C R_aux N_lat φ_0pp P (αs j) k) F_s.1)
        atTop (𝓝 (S_mix n αs F_s)))
    (M_shell : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → ℝ → ℝ)
    (hM_shell : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∀ᶠ k : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
        y ∈ ballN n ((N_lat k : ℝ) * a_lat k / 4) →
        |latticeMixedSiteCorr C.wilsonPlaq (β_G k) (cube4 (N_lat k)) (a_lat k) n
          (fun j ↦ latticeChannelObs4D C R_aux N_lat φ_0pp P (αs j) k) y| ≤
            M_shell n αs δ) :
    (∀ (n : ℕ) (i₀ : Fin n) (u : Spacetime4) (F_s : OffDiagSchwartzSubmodule n),
      slotDirDerivOffDiag n i₀ u F_s = offDiagSlotDirDeriv n i₀ u F_s) ∧
    (∀ (m : ℕ) (ξ₀ : Fin (m + 1) → FullChannelIdx4D) (i₀ : Fin (m + 1)) (ν_dir : Fin 4)
      (G_s : OffDiagSchwartzSubmodule (m + 1)),
      (∀ x : SpacetimeN (m + 1), G_s.1 x ≠ 0 →
        ∀ j : Fin m, 0 < x j.succ 0 - x j.castSucc 0) →
      (∀ {δ : ℝ}, 0 < δ →
        ∃ ε_div : ℕ → ℝ, Tendsto ε_div atTop (𝓝 0) ∧
          ∀ᶠ k : ℕ in atTop, ∀ y ∈ offDiagShell4D (m + 1) δ,
            y ∈ ballN (m + 1) ((N_lat k : ℝ) * a_lat k / 4) →
            (∀ j : Fin m, 0 < y j.succ 0 - y j.castSucc 0) →
            |ymExpect4D G C.wilsonPlaq (β_G k) (cube4 (N_lat k))
              (fun U ↦
                (∑ μ : Fin 4,
                  (latticeChannelObs4D C R_aux N_lat φ_0pp P
                      (embedTag4D (.stress2pp μ ν_dir)) k
                      (idxSite (cube4 (N_lat k)) (cellIdx (a_lat k) (m + 1) y i₀) +
                        Pi.single μ 1) U -
                    latticeChannelObs4D C R_aux N_lat φ_0pp P
                      (embedTag4D (.stress2pp μ ν_dir)) k
                      (idxSite (cube4 (N_lat k)) (cellIdx (a_lat k) (m + 1) y i₀) -
                        Pi.single μ 1) U)) *
                ∏ j ∈ Finset.univ.erase i₀,
                  latticeChannelObs4D C R_aux N_lat φ_0pp P (ξ₀ j) k
                    (idxSite (cube4 (N_lat k)) (cellIdx (a_lat k) (m + 1) y j)) U)| ≤
              2 * a_lat k * ε_div k) →
      Tendsto (fun k : ℕ ↦
        latticeMixedSchwinger C.wilsonPlaq (β_G k) (cube4 (N_lat k)) (a_lat k) (m + 1)
          (Function.update
            (fun j ↦ latticeChannelObs4D C R_aux N_lat φ_0pp P (ξ₀ j) k) i₀
            (latRenormSymDivStress C R_aux N_lat φ_0pp P (a_lat k) k ν_dir)) G_s.1)
        atTop (𝓝 0) ∧
      (∑ μ : Fin 4,
        S_mix (m + 1) (Function.update ξ₀ i₀ (embedTag4D (.stress2pp μ ν_dir)))
          (offDiagSlotDirDeriv (m + 1) i₀ (basisVec4 μ) G_s)) = 0) := by
  have hslot_eq : ∀ (n : ℕ) (i₀ : Fin n) (u : Spacetime4)
      (F_s : OffDiagSchwartzSubmodule n),
      slotDirDerivOffDiag n i₀ u F_s = offDiagSlotDirDeriv n i₀ u F_s :=
    fun _ _ _ _ ↦ Subtype.ext rfl
  refine ⟨hslot_eq, fun m ξ₀ i₀ ν_dir G_s htime hsublin ↦ ?_⟩
  obtain ⟨δ, R_s, hsep⟩ := G_s.2
  have hRs_pos : 0 < R_s := hsep.2.1
  obtain ⟨ε_div, hε_zero, hev_div⟩ := hsublin hsep.1
  let dom_R : Set (SpacetimeN (m + 1)) := {x : SpacetimeN (m + 1) | ‖x‖ ≤ R_s}
  have hdom_meas : MeasurableSet dom_R :=
    (isClosed_le continuous_norm continuous_const).measurableSet
  have hdom_fin : volume dom_R < ⊤ := by
    have heq : dom_R = Metric.closedBall (0 : SpacetimeN (m + 1)) R_s := by
      ext x; simp [dom_R, Metric.mem_closedBall, dist_zero_right]
    rw [heq]
    exact (isCompact_closedBall (0 : SpacetimeN (m + 1)) R_s).measure_lt_top
  set V_R : ℝ := Measure.real (volume : Measure (SpacetimeN (m + 1))) dom_R
  set M_sup : ℝ := max ((SchwartzMap.seminorm ℂ 0 0) G_s.1) 0
  have hM_nn : 0 ≤ M_sup := le_max_right _ 0
  have hmax_zero : Tendsto (fun k : ℕ ↦ (V_R * M_sup) * max (ε_div k) 0) atTop (𝓝 0) := by
    have hm0 : Tendsto (fun k : ℕ ↦ max (ε_div k) 0) atTop (𝓝 0) := by
      have h := hε_zero.max (tendsto_const_nhds (x := (0 : ℝ)))
      rwa [max_self] at h
    have hc := hm0.const_mul (V_R * M_sup)
    rwa [mul_zero] at hc
  have hev_ir : ∀ᶠ k : ℕ in atTop, 4 * R_s ≤ (N_lat k : ℝ) * a_lat k :=
    hIR.eventually (eventually_ge_atTop (4 * R_s))
  have hlat_zero : Tendsto (fun k : ℕ ↦
      latticeMixedSchwinger C.wilsonPlaq (β_G k) (cube4 (N_lat k)) (a_lat k) (m + 1)
        (Function.update
          (fun j ↦ latticeChannelObs4D C R_aux N_lat φ_0pp P (ξ₀ j) k) i₀
          (latRenormSymDivStress C R_aux N_lat φ_0pp P (a_lat k) k ν_dir)) G_s.1)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hmax_zero
    filter_upwards [hev_div, hev_ir] with k hk_div hk_ir
    have hak_pos : 0 < a_lat k := ha_pos k
    let φ_div := Function.update
      (fun j ↦ latticeChannelObs4D C R_aux N_lat φ_0pp P (ξ₀ j) k) i₀
      (latRenormSymDivStress C R_aux N_lat φ_0pp P (a_lat k) k ν_dir)
    rw [latticeMixedSchwinger_apply_siteCorr]
    have hcap : Integrable (dom_R.indicator fun _ ↦ M_sup * max (ε_div k) 0) volume :=
      (integrableOn_const hdom_fin.ne).integrable_indicator hdom_meas
    calc ‖∫ y : SpacetimeN (m + 1), G_s.1 y *
            ((latticeMixedSiteCorr C.wilsonPlaq (β_G k) (cube4 (N_lat k))
              (a_lat k) (m + 1) φ_div y : ℝ) : ℂ)‖
        ≤ ∫ y : SpacetimeN (m + 1), dom_R.indicator (fun _ ↦ M_sup * max (ε_div k) 0) y := by
          refine norm_integral_le_of_norm_le hcap (Eventually.of_forall fun y ↦ ?_)
          by_cases hGy : G_s.1 y = 0
          · rw [hGy, zero_mul, norm_zero]
            by_cases hy : y ∈ dom_R
            · rw [Set.indicator_of_mem hy]; exact mul_nonneg hM_nn (le_max_right _ 0)
            · rw [Set.indicator_of_notMem hy]
          · obtain ⟨hb, hsh⟩ := hsep.2.2 y hGy
            have hy_R : y ∈ dom_R := by
              change ‖y‖ ≤ R_s
              rw [pi_norm_le_iff_of_nonneg hRs_pos.le]; intro i
              rw [pi_norm_le_iff_of_nonneg hRs_pos.le]; intro μ
              rw [Real.norm_eq_abs]
              have hμ := (Finset.single_le_sum (fun α _ ↦ sq_nonneg (y i α))
                (Finset.mem_univ μ)).trans (hb i)
              exact abs_le.mpr (abs_le_of_sq_le_sq' hμ hRs_pos.le)
            have hy_ir : y ∈ ballN (m + 1) ((N_lat k : ℝ) * a_lat k / 4) := fun i ↦
              (hb i).trans (pow_le_pow_left₀ hRs_pos.le (by linarith [hk_ir]) 2)
            have hcorr_eq : latticeMixedSiteCorr C.wilsonPlaq (β_G k) (cube4 (N_lat k))
                  (a_lat k) (m + 1) φ_div y =
                (2 * a_lat k)⁻¹ * ymExpect4D G C.wilsonPlaq (β_G k) (cube4 (N_lat k))
                  (fun U ↦
                    (∑ μ : Fin 4,
                      (latticeChannelObs4D C R_aux N_lat φ_0pp P
                          (embedTag4D (.stress2pp μ ν_dir)) k
                          (idxSite (cube4 (N_lat k)) (cellIdx (a_lat k) (m + 1) y i₀) +
                            Pi.single μ 1) U -
                        latticeChannelObs4D C R_aux N_lat φ_0pp P
                          (embedTag4D (.stress2pp μ ν_dir)) k
                          (idxSite (cube4 (N_lat k)) (cellIdx (a_lat k) (m + 1) y i₀) -
                            Pi.single μ 1) U)) *
                    ∏ j ∈ Finset.univ.erase i₀,
                      latticeChannelObs4D C R_aux N_lat φ_0pp P (ξ₀ j) k
                        (idxSite (cube4 (N_lat k)) (cellIdx (a_lat k) (m + 1) y j)) U) := by
              unfold latticeMixedSiteCorr latticeMixedSiteCorrSites
              rw [← Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul]
              congr 1; funext U
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
              have h0 : φ_div i₀ (idxSite (cube4 (N_lat k))
                  (cellIdx (a_lat k) (m + 1) y i₀)) U =
                  latRenormSymDivStress C R_aux N_lat φ_0pp P (a_lat k) k ν_dir
                    (idxSite (cube4 (N_lat k)) (cellIdx (a_lat k) (m + 1) y i₀)) U := by
                simp [φ_div]
              have hrest : (∏ j ∈ Finset.univ.erase i₀,
                  φ_div j (idxSite (cube4 (N_lat k))
                    (cellIdx (a_lat k) (m + 1) y j)) U) =
                  ∏ j ∈ Finset.univ.erase i₀,
                    latticeChannelObs4D C R_aux N_lat φ_0pp P (ξ₀ j) k
                      (idxSite (cube4 (N_lat k)) (cellIdx (a_lat k) (m + 1) y j)) U :=
                Finset.prod_congr rfl fun j hj ↦ by
                  simp [φ_div, Finset.ne_of_mem_erase hj]
              rw [h0, hrest]
              unfold latRenormSymDivStress
              ring
            have hcorr_le : |latticeMixedSiteCorr C.wilsonPlaq (β_G k) (cube4 (N_lat k))
                (a_lat k) (m + 1) φ_div y| ≤ max (ε_div k) 0 := by
              rw [hcorr_eq, abs_mul, abs_inv, abs_of_pos (by positivity : 0 < 2 * a_lat k)]
              have hraw := hk_div y hsh hy_ir (htime y hGy)
              have h1 : (2 * a_lat k)⁻¹ * (2 * a_lat k * ε_div k) = ε_div k := by
                field_simp [hak_pos.ne']
              exact ((mul_le_mul_of_nonneg_left hraw (by positivity)).trans_eq h1).trans
                (le_max_left _ 0)
            rw [Set.indicator_of_mem hy_R, norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul
              ((SchwartzMap.norm_le_seminorm ℂ G_s.1 y).trans (le_max_left _ 0))
              hcorr_le (abs_nonneg _) hM_nn
      _ = (V_R * M_sup) * max (ε_div k) 0 := by
          rw [integral_indicator_const _ hdom_meas, smul_eq_mul]
          dsimp only [V_R]
          ring
  refine ⟨hlat_zero, ?_⟩
  have hiff := (euclid_stress_ward_iff_lattice_symDivStress_tendsto_zero (G_sc := G)
    C R_aux C.wilsonPlaq N_lat a_lat β_G β_G ha_pos ha_zero hIR φ_0pp hφ_cont P
    S_mix hLat_mix M_shell hM_shell m ξ₀ i₀ ν_dir G_s).2.1
  have hsum_slot := hiff.mp hlat_zero
  simp_rw [← hslot_eq]
  exact hsum_slot

/-! ## Section 4 (`MWWN4`): Spatial-Annulus Exponential-Cluster Weld from `MEWO1` to
    `CLLC4` / `MGFW3` `hLocal_noether` (with Two-Sided Massless `Δ_full = 0` Contrast) -/

private lemma poly_mul_exp_neg_gap_tendsto_zero_mwwn
    {Δ_full : ℝ} (hΔ : 0 < Δ_full) (R₀ : ℝ) (p_pol : ℕ) :
    Tendsto (fun R_idx : ℕ ↦
      ((R_idx : ℝ) + 3) ^ p_pol * Real.exp (-Δ_full * ((R_idx : ℝ) - R₀)))
      atTop (𝓝 0) := by
  have hp1_pos : (0 : ℝ) < ((p_pol + 1 : ℕ) : ℝ) := by positivity
  set c_scale : ℝ := Δ_full / (2 * ((p_pol + 1 : ℕ) : ℝ))
  have hc_pos : 0 < c_scale := div_pos hΔ (by positivity)
  set K_pref : ℝ := (1 / c_scale) ^ p_pol * Real.exp (Δ_full * R₀ + (3 / 2 : ℝ) * Δ_full)
  set q : ℝ := Real.exp (-(Δ_full / 2))
  have hq_nn : 0 ≤ q := (Real.exp_pos _).le
  have hq_lt1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom : Tendsto (fun R_idx : ℕ ↦ K_pref * q ^ R_idx) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt1).const_mul K_pref
    rwa [mul_zero] at h
  refine squeeze_zero (fun _ ↦ by positivity) (fun R_idx ↦ ?_) hgeom
  set u : ℝ := c_scale * ((R_idx : ℝ) + 3)
  have hu_nn : 0 ≤ u := by dsimp only [u]; positivity
  have hu_exp : u ^ p_pol ≤ Real.exp ((Δ_full / 2) * ((R_idx : ℝ) + 3)) := by
    have h1u : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
    have hp_u : u ^ p_pol ≤ (Real.exp u) ^ p_pol := pow_le_pow_left₀ hu_nn h1u p_pol
    rw [← Real.exp_nat_mul] at hp_u
    refine hp_u.trans (Real.exp_le_exp.mpr ?_)
    have hp_le : (p_pol : ℝ) ≤ ((p_pol + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ p_pol
    calc (p_pol : ℝ) * u
        ≤ ((p_pol + 1 : ℕ) : ℝ) * u := mul_le_mul_of_nonneg_right hp_le hu_nn
      _ = (Δ_full / 2) * ((R_idx : ℝ) + 3) := by
          dsimp only [u, c_scale]
          field_simp [hp1_pos.ne']
  have hr_pow : ((R_idx : ℝ) + 3) ^ p_pol ≤
      (1 / c_scale) ^ p_pol * Real.exp ((Δ_full / 2) * ((R_idx : ℝ) + 3)) := by
    have hid : ((R_idx : ℝ) + 3) ^ p_pol = (1 / c_scale) ^ p_pol * u ^ p_pol := by
      dsimp only [u]
      rw [mul_pow, ← mul_assoc, ← mul_pow, one_div_mul_cancel hc_pos.ne', one_pow, one_mul]
    rw [hid]
    exact mul_le_mul_of_nonneg_left hu_exp (by positivity)
  have hexp_eq : Real.exp ((Δ_full / 2) * ((R_idx : ℝ) + 3)) *
        Real.exp (-Δ_full * ((R_idx : ℝ) - R₀)) =
      Real.exp (Δ_full * R₀ + (3 / 2 : ℝ) * Δ_full) * q ^ R_idx := by
    dsimp only [q]
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  calc ((R_idx : ℝ) + 3) ^ p_pol * Real.exp (-Δ_full * ((R_idx : ℝ) - R₀))
      ≤ ((1 / c_scale) ^ p_pol * Real.exp ((Δ_full / 2) * ((R_idx : ℝ) + 3))) *
          Real.exp (-Δ_full * ((R_idx : ℝ) - R₀)) :=
        mul_le_mul_of_nonneg_right hr_pow (Real.exp_pos _).le
    _ = (1 / c_scale) ^ p_pol *
          (Real.exp ((Δ_full / 2) * ((R_idx : ℝ) + 3)) *
            Real.exp (-Δ_full * ((R_idx : ℝ) - R₀))) := by ring
    _ = K_pref * q ^ R_idx := by rw [hexp_eq]; dsimp only [K_pref]; ring

/-- **MWWN4 (`slab_annulus_exp_cluster_welds_mewo_to_local_noether`):**
    Composes `MEWO1`'s `euclidean_stress_slab_plus_annulus_decomposition` across `R_idx : ℕ`
    with exponential spatial-annulus clustering at mass gap `0 < Δ_full`:
    1. **Unconditional Polynomial-Surface × Exponential-Gap Decay (`0 < Δ_full`):**
       `((R_idx : ℝ) + 3) ^ p_pol * Real.exp (-Δ_full * ((R_idx : ℝ) - R₀)) → 0` for all
       `R₀ : ℝ` and `p_pol : ℕ` (crushing 3-sphere surface area `R_idx^3` and all
       `spatialBallCutoff3D` polynomial seminorm powers);
    2. **Sharp Massless `Δ_full = 0` Contrast:** For `1 ≤ p_pol`, setting `Δ_full = 0` keeps
       every term `≥ 3` and **refutes** convergence to `0`;
    3. **Euclidean `MEWO1` Slab-to-Contact Limit:** Whenever the 4-divergence shell flux
       `∑_μ S_mix (n + 1) (T_{μν} :: γs) (F_shell R_idx μ)` equals `W_contact` eventually and
       each of the 3 spatial-annulus terms `F_ann R_idx j` obeys the `Δ_full`-exponential bound,
       the equal-time slab pairing `S_mix (n + 1) (T_{0ν} :: γs) (F_slab R_idx)` converges to
       `W_contact`;
    4. **Exact `CLLC4` / `MGFW3` `mcGNSState` `hLocal_noether` Discharge (`L3477–3496`):**
       Whenever the exterior spatial-annulus defect between
       `⟪ms r αs F_r, ms (s + 1) (T_{0ν} :: βs) (schwartzCons cutoff G_s)⟫`
       and `⟪ms r αs F_r, Complex.I • ms s βs (schwartzDirDerivCLM ... G_s)⟫` is bounded
       eventually by `C_ann * ((R_idx : ℝ) + 3) ^ p_pol * exp(-Δ_full * (R_idx - R₀))`,
       `CLLC4` / `MGFW3`'s exact `hLocal_noether` holds identically. -/
theorem slab_annulus_exp_cluster_welds_mewo_to_local_noether
    {Δ_full : ℝ} (hΔ_full : 0 < Δ_full) :
    (∀ (R₀ : ℝ) (p_pol : ℕ),
      Tendsto (fun R_idx : ℕ ↦
        ((R_idx : ℝ) + 3) ^ p_pol * Real.exp (-Δ_full * ((R_idx : ℝ) - R₀)))
        atTop (𝓝 0)) ∧
    (∀ (R₀ : ℝ) {p_pol : ℕ}, 1 ≤ p_pol →
      (∀ R_idx : ℕ, (3 : ℝ) ≤
        ((R_idx : ℝ) + 3) ^ p_pol * Real.exp (-(0 : ℝ) * ((R_idx : ℝ) - R₀))) ∧
      ¬ Tendsto (fun R_idx : ℕ ↦
          ((R_idx : ℝ) + 3) ^ p_pol * Real.exp (-(0 : ℝ) * ((R_idx : ℝ) - R₀)))
        atTop (𝓝 0)) ∧
    (∀ (S_mix : ∀ n : ℕ,
        (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
      (n : ℕ) (γs : Fin n → FullChannelIdx4D) (ν : Fin 4)
      (χ_slab : SchwartzMap ℝ ℂ) (η_seq : ℕ → SchwartzMap (Fin 3 → ℝ) ℂ)
      (G_fn : SchwartzMap (SpacetimeN n) ℂ)
      (F_shell : ℕ → Fin 4 → OffDiagSchwartzSubmodule (n + 1))
      (F_slab : ℕ → OffDiagSchwartzSubmodule (n + 1))
      (F_ann : ℕ → Fin 3 → OffDiagSchwartzSubmodule (n + 1))
      (W_contact : ℂ) (R₀ C_ann : ℝ) (p_pol : ℕ),
      (∀ (R_idx : ℕ) (μ : Fin 4) (x : SpacetimeN (n + 1)),
        (F_shell R_idx μ).1 x =
          schwartzDirDerivCLM (basisVec4 μ)
            (schwartzTimeSpaceProd χ_slab (η_seq R_idx)) (x 0) * G_fn (Fin.tail x)) →
      (∀ (R_idx : ℕ) (x : SpacetimeN (n + 1)),
        (F_slab R_idx).1 x =
          schwartzTimeSpaceProd (schwartzDirDerivCLM (1 : ℝ) χ_slab) (η_seq R_idx) (x 0) *
            G_fn (Fin.tail x)) →
      (∀ (R_idx : ℕ) (j : Fin 3) (x : SpacetimeN (n + 1)),
        (F_ann R_idx j).1 x =
          schwartzTimeSpaceProd χ_slab
            (schwartzDirDerivCLM (Pi.single j (1 : ℝ)) (η_seq R_idx)) (x 0) *
            G_fn (Fin.tail x)) →
      (∀ᶠ R_idx : ℕ in atTop,
        (∑ μ : Fin 4,
          S_mix (n + 1) (Fin.cons (embedTag4D (.stress2pp μ ν)) γs) (F_shell R_idx μ)) =
          W_contact ∧
        ∀ j : Fin 3,
          ‖S_mix (n + 1) (Fin.cons (embedTag4D (.stress2pp j.succ ν)) γs) (F_ann R_idx j)‖ ≤
            C_ann * (((R_idx : ℝ) + 3) ^ p_pol *
              Real.exp (-Δ_full * ((R_idx : ℝ) - R₀)))) →
      Tendsto (fun R_idx : ℕ ↦
        S_mix (n + 1) (Fin.cons (embedTag4D (.stress2pp 0 ν)) γs) (F_slab R_idx))
        atTop (𝓝 W_contact)) ∧
    (∀ {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
      {S_mix : ∀ n : ℕ,
        (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
      {θ_sign : FullChannelIdx4D → ℝ}
      (sys : MCTensorSO4System S S_mix θ_sign)
      (hTimeRefl : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D)
        (F_s : OffDiagSchwartzSubmodule n),
        S_mix n αs (offDiagO4N n thetaMat4D F_s) =
          ((∏ i : Fin n, θ_sign (αs i) : ℝ) : ℂ) * S_mix n αs F_s),
      let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
        (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
        (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
      let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
      let ms := mcGNSState W_sys hpos_sys
      (∀ (r s : ℕ) (αs : Fin r → FullChannelIdx4D) (βs : Fin s → FullChannelIdx4D)
        {R₀ : ℝ} (hR₀ : 0 < R₀)
        (f : Fin r → SchwartzMap Spacetime4 ℂ) (g : Fin s → SchwartzMap Spacetime4 ℂ)
        (hf : ∀ k : Fin r, ∀ v : Spacetime4, f k v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2)
        (hg : ∀ k : Fin s, ∀ v : Spacetime4, g k v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2)
        (ν_dir : Fin 4),
        let F_r := schwartzProdOfCpt r R₀ f hR₀ hf
        let G_s := schwartzProdOfCpt s R₀ g hR₀ hg
        ∃ (C_ann : ℝ) (p_pol : ℕ),
          ∀ᶠ R_idx : ℕ in atTop,
            ‖⟪ms r αs F_r, ms (s + 1) (Fin.cons (embedTag4D (.stress2pp 0 ν_dir)) βs)
                (schwartzCons (canonicalSpatialCutoffSeq R_idx) G_s)⟫_ℂ -
              ⟪ms r αs F_r, Complex.I • ms s βs
                (schwartzDirDerivCLM (fun _ : Fin s ↦ basisVec4 ν_dir) G_s)⟫_ℂ‖ ≤
              C_ann * (((R_idx : ℝ) + 3) ^ p_pol *
                Real.exp (-Δ_full * ((R_idx : ℝ) - R₀)))) →
      ∀ (r s : ℕ) (αs : Fin r → FullChannelIdx4D) (βs : Fin s → FullChannelIdx4D)
        {R₀ : ℝ} (hR₀ : 0 < R₀)
        (f : Fin r → SchwartzMap Spacetime4 ℂ) (g : Fin s → SchwartzMap Spacetime4 ℂ)
        (hf : ∀ k : Fin r, ∀ v : Spacetime4, f k v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2)
        (hg : ∀ k : Fin s, ∀ v : Spacetime4, g k v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2)
        (ν_dir : Fin 4),
        let F_r := schwartzProdOfCpt r R₀ f hR₀ hf
        let G_s := schwartzProdOfCpt s R₀ g hR₀ hg
        Tendsto (fun R_idx : ℕ ↦
          ⟪ms r αs F_r, ms (s + 1) (Fin.cons (embedTag4D (.stress2pp 0 ν_dir)) βs)
            (schwartzCons (canonicalSpatialCutoffSeq R_idx) G_s)⟫_ℂ)
          atTop
          (𝓝 ⟪ms r αs F_r, Complex.I • ms s βs
            (schwartzDirDerivCLM (fun _ : Fin s ↦ basisVec4 ν_dir) G_s)⟫_ℂ)) := by
  refine ⟨fun R₀ p_pol ↦ poly_mul_exp_neg_gap_tendsto_zero_mwwn hΔ_full R₀ p_pol,
    fun R₀ {p_pol} hp_ge1 ↦ ?_,
    fun S_mix n γs ν χ_slab η_seq G_fn F_shell F_slab F_ann W_contact R₀ C_ann p_pol
      hF_sh hF_sl hF_an hev_cl ↦ ?_, ?_⟩
  · -- Part 2: Massless `Δ_full = 0` lower bound `≥ 3` and non-convergence to `0`:
    have hge3 : ∀ R_idx : ℕ, (3 : ℝ) ≤
        ((R_idx : ℝ) + 3) ^ p_pol * Real.exp (-(0 : ℝ) * ((R_idx : ℝ) - R₀)) := by
      intro R_idx
      rw [neg_zero, zero_mul, Real.exp_zero, mul_one]
      have hbase : (3 : ℝ) ≤ (R_idx : ℝ) + 3 := by
        linarith [Nat.cast_nonneg (α := ℝ) R_idx]
      calc (3 : ℝ)
          = ((3 : ℝ)) ^ 1 := (pow_one 3).symm
        _ ≤ ((R_idx : ℝ) + 3) ^ 1 := pow_le_pow_left₀ (by norm_num) hbase 1
        _ ≤ ((R_idx : ℝ) + 3) ^ p_pol := pow_le_pow_right₀ (by linarith) hp_ge1
    refine ⟨hge3, fun htend ↦ ?_⟩
    obtain ⟨R_idx, hlt⟩ := (htend.eventually (Iio_mem_nhds one_pos)).exists
    change _ < (1 : ℝ) at hlt
    linarith [hge3 R_idx]
  · -- Part 3: Compose `MEWO1`'s `euclidean_stress_slab_plus_annulus_decomposition`:
    have hdec_zero : Tendsto (fun R_idx : ℕ ↦
        (3 * max C_ann 0) *
          (((R_idx : ℝ) + 3) ^ p_pol * Real.exp (-Δ_full * ((R_idx : ℝ) - R₀))))
        atTop (𝓝 0) := by
      have h := (poly_mul_exp_neg_gap_tendsto_zero_mwwn hΔ_full R₀ p_pol).const_mul
        (3 * max C_ann 0)
      rwa [mul_zero] at h
    have hdiff0 : Tendsto (fun R_idx : ℕ ↦
        S_mix (n + 1) (Fin.cons (embedTag4D (.stress2pp 0 ν)) γs) (F_slab R_idx) - W_contact)
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hdec_zero
      filter_upwards [hev_cl] with R_idx hR
      have hmewo := euclidean_stress_slab_plus_annulus_decomposition S_mix n γs ν χ_slab
        (η_seq R_idx) G_fn (F_shell R_idx) (F_slab R_idx) (F_ann R_idx)
        (hF_sh R_idx) (hF_sl R_idx) (hF_an R_idx)
      rw [hR.1] at hmewo
      have hsub_eq : S_mix (n + 1) (Fin.cons (embedTag4D (.stress2pp 0 ν)) γs)
            (F_slab R_idx) - W_contact =
          -(∑ j : Fin 3,
            S_mix (n + 1) (Fin.cons (embedTag4D (.stress2pp j.succ ν)) γs)
              (F_ann R_idx j)) := by
        calc S_mix (n + 1) (Fin.cons (embedTag4D (.stress2pp 0 ν)) γs) (F_slab R_idx) - W_contact
            = S_mix (n + 1) (Fin.cons (embedTag4D (.stress2pp 0 ν)) γs) (F_slab R_idx) -
                (S_mix (n + 1) (Fin.cons (embedTag4D (.stress2pp 0 ν)) γs) (F_slab R_idx) +
                  ∑ j : Fin 3,
                    S_mix (n + 1) (Fin.cons (embedTag4D (.stress2pp j.succ ν)) γs)
                      (F_ann R_idx j)) := by rw [← hmewo]
          _ = _ := by ring
      rw [hsub_eq, norm_neg]
      set E_R : ℝ := ((R_idx : ℝ) + 3) ^ p_pol * Real.exp (-Δ_full * ((R_idx : ℝ) - R₀))
      have hE_nn : 0 ≤ E_R := by dsimp only [E_R]; positivity
      have hj_le : ∀ j : Fin 3,
          ‖S_mix (n + 1) (Fin.cons (embedTag4D (.stress2pp j.succ ν)) γs) (F_ann R_idx j)‖ ≤
            max C_ann 0 * E_R := fun j ↦
        (hR.2 j).trans (mul_le_mul_of_nonneg_right (le_max_left _ 0) hE_nn)
      calc ‖∑ j : Fin 3,
              S_mix (n + 1) (Fin.cons (embedTag4D (.stress2pp j.succ ν)) γs) (F_ann R_idx j)‖
          ≤ ∑ j : Fin 3,
              ‖S_mix (n + 1) (Fin.cons (embedTag4D (.stress2pp j.succ ν)) γs)
                (F_ann R_idx j)‖ := norm_sum_le _ _
        _ ≤ ∑ _j : Fin 3, (max C_ann 0 * E_R) := Finset.sum_le_sum fun j _ ↦ hj_le j
        _ = (3 * max C_ann 0) * E_R := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hadd := hdiff0.add (tendsto_const_nhds (x := W_contact))
    rw [zero_add] at hadd
    exact hadd.congr fun R_idx ↦ sub_add_cancel _ _
  · -- Part 4: Exact `CLLC4` / `MGFW3` `mcGNSState` `hLocal_noether` discharge:
    intro S S_mix θ_sign sys hTimeRefl W_sys hpos_sys ms hann_noether
      r s αs βs R₀ hR₀ f g hf hg ν_dir F_r G_s
    set p_target : ℂ := ⟪ms r αs F_r, Complex.I • ms s βs
      (schwartzDirDerivCLM (fun _ : Fin s ↦ basisVec4 ν_dir) G_s)⟫_ℂ
    obtain ⟨C_ann, p_pol, hev_bd⟩ := hann_noether r s αs βs hR₀ f g hf hg ν_dir
    have hmaj0 : Tendsto (fun R_idx : ℕ ↦
        max C_ann 0 * (((R_idx : ℝ) + 3) ^ p_pol *
          Real.exp (-Δ_full * ((R_idx : ℝ) - R₀))))
        atTop (𝓝 0) := by
      have h := (poly_mul_exp_neg_gap_tendsto_zero_mwwn hΔ_full R₀ p_pol).const_mul
        (max C_ann 0)
      rwa [mul_zero] at h
    have hd0 : Tendsto (fun R_idx : ℕ ↦
        ⟪ms r αs F_r, ms (s + 1) (Fin.cons (embedTag4D (.stress2pp 0 ν_dir)) βs)
          (schwartzCons (canonicalSpatialCutoffSeq R_idx) G_s)⟫_ℂ - p_target)
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hmaj0
      filter_upwards [hev_bd] with R_idx hR
      exact hR.trans (mul_le_mul_of_nonneg_right (le_max_left _ 0) (by positivity))
    have hadd := hd0.add (tendsto_const_nhds (x := p_target))
    rw [zero_add] at hadd
    exact hadd.congr fun R_idx ↦ sub_add_cancel _ _

end

end Aperanton.MultiscaleWeylMidpointAndStressWardNoetherBridge4D
