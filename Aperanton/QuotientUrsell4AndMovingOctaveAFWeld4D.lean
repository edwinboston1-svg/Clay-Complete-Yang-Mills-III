/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CrossLayerLogRateAndCenteredSynthesisWeld4D
import Aperanton.UVNonAbelianCumulantSeparationAndLogWeld4D

/-!
# Cover-to-Quotient 4-Point Ursell Transfer (`n ∈ {2, 4}`) and Moving-Octave `hLat_af_sc` Weld
(`Aperanton.QuotientUrsell4AndMovingOctaveAFWeld4D`, `QUAF1`–`QUAF4`)

Serves `DOCS/III-COVARIANT-STAPLED-HESSIAN-AND-CONTINUUM-WALLS-4D-PREREGISTRATION.md`,
Section 55, rows `QUAF1`–`QUAF4` (staked strictly prior to code at `3ab34d6761`).

Closes two structural bridges directly into `MasterMinimalCoreContinuumGap4D.lean` (`MMCG3a`,
`L690–721`):
1. **`QUAF1` (`ursellCumulant4_diff_tendsto_zero_of_schwinger_diff_24`,
   `quotient_hUrsell4_lb_of_faithfulCover_and_siteDiff24` — `URS-0`, `W = 0`):**
   Transfers any uniform 4-point connected Ursell cumulant lower bound `0 < δ4_F` from the cover
   `faithfulRescaledCubeFam F_sc` to `δ4 := (killingAmplitudeRatio F_sc L)^4 * δ4_F / 2 > 0` on
   the quotient `rescaledCubeFam L.carrier` (`MMCG3a` `hUrsell4_lb`, `L717–721`) using ONLY
   `hoffB_sc` at order `k = 2` and cover-to-quotient `siteCorr` convergence at `n ∈ {2, 4}`.
2. **`QUAF2` (`moving_octave_hLat_af_sc_of_iterCoarse_and_hasenfratz`):**
   Fixes `UCDC3`'s outer-`s₁` quantifier order by placing `∃ s₁ : ℕ` **inside**
   `∀ r ∈ (0, r₀]`, applying `USAA3c-2` at an `r`-dependent coarse octave `s₁(r, ε)`
   and scaling by `(killingAmplitudeRatio F_sc L)^2` via `CLLC5` to discharge `hLat_af_sc`.
3. **`QUAF3` (`exists_moving_octave_spacing_and_log_sandwich`):**
   Constructs via `exists_pow_gt` + `Nat.find` (zero `Real.logb` or `Nat.floor` dependencies)
   the dyadic moving octave `s₁(r, q_uv) ≥ q_uv + 2` satisfying BOTH
   `twoLoopSpacing ℓ_conf M₁ s₁ ≤ r / 2 ^ q_uv` AND
   `Real.log (ℓ_conf / r) + q_uv * log 2 ≤ s₁ * log 2 ≤
     Real.log (ℓ_conf / r) + (q_uv + 1) * log 2`.
4. **`QUAF4` (`quaf_zero_hyp_hasenfratz_ursell4_and_octave_controls`):**
   Zero-open-hypothesis `SU(2) → SO(3)` `(32 / 3)^4 = 1048576 / 81` 4-point Ursell ratio,
   `(32 / 3)^2 * (9 / 7744) = 16 / 121` 2-point `cAFCube` ratio, and moving-octave witness.

## Candor (`Law 51`)
`W = 0` on classical polarization/cumulant algebra, Hasenfratz–Hasenfratz scaling, and dyadic
logarithmic sandwiching. In `QUAF1b`, `hoffB_sc_2`, `hurs_F`, and `hsite_diff24` are explicit
hypotheses; in `QUAF2` and `QUAF3`, the moving-octave coarse correlator approximation is an
explicit hypothesis. Per `Reading Log §§62.62–62.71`, `(UNB)`, `52.8(2)`, `52.8(3)` (`52.5`), and
`CLAY_STATEMENT_4D` remain `OPEN`. The four-dimensional continuum Yang–Mills mass gap is not proved.
Zero `sorry`, zero custom `axiom`, zero `native_decide`, zero `decide +kernel`, zero direct
`Mathlib.*` imports.
-/

set_option autoImplicit false

namespace Aperanton.QuotientUrsell4AndMovingOctaveAFWeld4D

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.NonGaussianUrsell4Bridge4D Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.BalabanMultiscaleDescent4D
open Aperanton.OffDiagOSDatum Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.RescaledScheduleGroundedBridge4D Aperanton.RescaledOffDiagShellBound4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.LatticePlanarSquareCumulant4D Aperanton.RescaledUrsell4LowerBound4D
open Aperanton.QuotientCoverAndUVEquiv4D Aperanton.QuotientContinuumUniversality4D
open Aperanton.CentralQuotientLocalEquiv4D Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.UVSourceCarryingCumulantAndCoarseBox4D
open Aperanton.UVPlanarSquareCumulantWeld4D
open Aperanton.CrossLayerLogRateAndCenteredSynthesisWeld4D
open Aperanton.UVNonAbelianCumulantSeparationAndLogWeld4D

noncomputable section

/-! ## Section 1 (`QUAF1` / `URS-0`): Cover-to-Quotient `hUrsell4_lb` Transfer via `n ∈ {2, 4}` -/

private lemma prod_diff_tendsto_zero_of_bdd
    {a b a' b' : ℕ → ℂ}
    (ha : Tendsto (fun m : ℕ ↦ a m - a' m) atTop (𝓝 0))
    (hb : Tendsto (fun m : ℕ ↦ b m - b' m) atTop (𝓝 0))
    (ha_bdd : ∃ B_a : ℝ, ∀ᶠ m : ℕ in atTop, ‖a' m‖ ≤ B_a)
    (hb_bdd : ∃ B_b : ℝ, ∀ᶠ m : ℕ in atTop, ‖b' m‖ ≤ B_b) :
    Tendsto (fun m : ℕ ↦ a m * b m - a' m * b' m) atTop (𝓝 0) := by
  obtain ⟨B_a, hBa⟩ := ha_bdd
  obtain ⟨B_b, hBb⟩ := hb_bdd
  let Ma : ℝ := max B_a 0 + 1
  let Mb : ℝ := max B_b 0 + 1
  have hb_near : ∀ᶠ m : ℕ in atTop, ‖b m - b' m‖ < 1 := by
    have h := hb.norm
    rw [norm_zero] at h
    exact h.eventually_lt_const one_pos
  have hmaj : Tendsto
      (fun m : ℕ ↦ ‖a m - a' m‖ * Mb + Ma * ‖b m - b' m‖) atTop (𝓝 0) := by
    have h := (ha.norm.mul_const Mb).add (hb.norm.const_mul Ma)
    rwa [norm_zero, zero_mul, mul_zero, add_zero] at h
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hmaj)
  filter_upwards [hBa, hBb, hb_near] with m h1 h2 h3
  have hbm : ‖b m‖ ≤ Mb := by
    calc ‖b m‖ = ‖(b m - b' m) + b' m‖ := by rw [sub_add_cancel]
      _ ≤ ‖b m - b' m‖ + ‖b' m‖ := norm_add_le _ _
      _ ≤ 1 + max B_b 0 := add_le_add h3.le (h2.trans (le_max_left _ _))
      _ = Mb := by dsimp only [Mb]; ring
  have ham' : ‖a' m‖ ≤ Ma :=
    h1.trans ((le_max_left B_a 0).trans (by dsimp only [Ma]; linarith))
  have hid : a m * b m - a' m * b' m =
      (a m - a' m) * b m + a' m * (b m - b' m) := by ring
  rw [hid]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_left hbm (norm_nonneg _))
    (mul_le_mul_of_nonneg_right ham' (norm_nonneg _))

/-- **`QUAF1a` (`ursellCumulant4_diff_tendsto_zero_of_schwinger_diff_24`):**
    For any two zero-mean off-diagonal Schwinger sequences `S_G, S_F` (`S_m 1 = 0`), asymptotic
    agreement at orders `n = 4` and `n = 2` together with eventual boundedness of `S_F m 2`
    implies `ursellCumulant4 (S_G m) T - ursellCumulant4 (S_F m) T → 0`. -/
theorem ursellCumulant4_diff_tendsto_zero_of_schwinger_diff_24
    (S_G S_F : ℕ → ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (T : SeparatedTestQuadruple4D)
    (h1_G : ∀ (m : ℕ) (F₁ : OffDiagSchwartzSubmodule 1), S_G m 1 F₁ = 0)
    (h1_F : ∀ (m : ℕ) (F₁ : OffDiagSchwartzSubmodule 1), S_F m 1 F₁ = 0)
    (hdiff4 : ∀ F₄ : OffDiagSchwartzSubmodule 4,
      Tendsto (fun m : ℕ ↦ S_G m 4 F₄ - S_F m 4 F₄) atTop (𝓝 0))
    (hdiff2 : ∀ F₂ : OffDiagSchwartzSubmodule 2,
      Tendsto (fun m : ℕ ↦ S_G m 2 F₂ - S_F m 2 F₂) atTop (𝓝 0))
    (hbdd2 : ∀ F₂ : OffDiagSchwartzSubmodule 2,
      ∃ B : ℝ, ∀ᶠ m : ℕ in atTop, ‖S_F m 2 F₂‖ ≤ B) :
    Tendsto (fun m : ℕ ↦ ursellCumulant4 (S_G m) T - ursellCumulant4 (S_F m) T)
      atTop (𝓝 0) := by
  let F4 := T.subProd (Function.Embedding.refl (Fin 4))
  let F01 := T.subProd (quadEmb2 0 1 (by decide))
  let F23 := T.subProd (quadEmb2 2 3 (by decide))
  let F02 := T.subProd (quadEmb2 0 2 (by decide))
  let F13 := T.subProd (quadEmb2 1 3 (by decide))
  let F03 := T.subProd (quadEmb2 0 3 (by decide))
  let F12 := T.subProd (quadEmb2 1 2 (by decide))
  have hp1 := prod_diff_tendsto_zero_of_bdd (hdiff2 F01) (hdiff2 F23) (hbdd2 F01) (hbdd2 F23)
  have hp2 := prod_diff_tendsto_zero_of_bdd (hdiff2 F02) (hdiff2 F13) (hbdd2 F02) (hbdd2 F13)
  have hp3 := prod_diff_tendsto_zero_of_bdd (hdiff2 F03) (hdiff2 F12) (hbdd2 F03) (hbdd2 F12)
  have hcomb : Tendsto
      (fun m : ℕ ↦
        (S_G m 4 F4 - S_F m 4 F4) -
          (S_G m 2 F01 * S_G m 2 F23 - S_F m 2 F01 * S_F m 2 F23) -
          (S_G m 2 F02 * S_G m 2 F13 - S_F m 2 F02 * S_F m 2 F13) -
          (S_G m 2 F03 * S_G m 2 F12 - S_F m 2 F03 * S_F m 2 F12))
      atTop (𝓝 0) := by
    have h := (((hdiff4 F4).sub hp1).sub hp2).sub hp3
    rwa [sub_zero, sub_zero, sub_zero] at h
  refine hcomb.congr fun m ↦ ?_
  have hrG := ursellCumulant4_eq_of_one_eq_zero (S_G m) (h1_G m) T
  have hrF := ursellCumulant4_eq_of_one_eq_zero (S_F m) (h1_F m) T
  dsimp only [F4, F01, F23, F02, F13, F03, F12]
  rw [hrG, hrF]
  ring

private lemma schwinger_diff_single_order_tendsto_zero
    {G₁ G₂ : Type*}
    [Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁]
    [CompactSpace G₁] [T2Space G₁] [SecondCountableTopology G₁]
    [MeasurableSpace G₁] [BorelSpace G₁]
    [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂]
    [CompactSpace G₂] [T2Space G₂] [SecondCountableTopology G₂]
    [MeasurableSpace G₂] [BorelSpace G₂]
    (s₁ : G₁ → ℝ) (s₂ : G₂ → ℝ)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (a_lat : ℕ → ℝ) (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    (β₁ β₂ : ℕ → ℝ)
    (φ₁ : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G₁) → ℝ)
    (φ₂ : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G₂) → ℝ)
    (n : ℕ)
    (hsite_n : ∀ {δ : ℝ}, 0 < δ →
      ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
          (∀ i : Fin n, euclidNormSq4 (y i) ≤ ((N_lat m : ℝ) * a_lat m / 4) ^ 2) →
          |siteCorr s₁ (β₁ m) (cube4 (N_lat m)) (a_lat m) (φ₁ m) n y -
            siteCorr s₂ (β₂ m) (cube4 (N_lat m)) (a_lat m) (φ₂ m) n y| ≤ ε_seq m)
    (F : OffDiagSchwartzSubmodule n) :
    Tendsto (fun m : ℕ ↦
      latticeSchwinger s₁ (β₁ m) (cube4 (N_lat m)) (a_lat m) (φ₁ m) n F.1 -
        latticeSchwinger s₂ (β₂ m) (cube4 (N_lat m)) (a_lat m) (φ₂ m) n F.1)
      atTop (𝓝 0) := by
  obtain ⟨δ, R, hsep⟩ := F.2
  have hδ : 0 < δ := hsep.1
  have hR : 0 < R := hsep.2.1
  obtain ⟨ε_seq, hε_zero, hev_diff⟩ := hsite_n hδ
  have hball_ev : ∀ᶠ m : ℕ in atTop, 4 * R < (N_lat m : ℝ) * a_lat m :=
    hIR.eventually (eventually_gt_atTop (4 * R))
  let I_F : ℝ := ∫ y : SpacetimeN n, ‖F.1 y‖
  have hmaj_zero : Tendsto (fun m : ℕ ↦ max (ε_seq m) 0 * I_F) atTop (𝓝 0) := by
    have hmax0 : Tendsto (fun m : ℕ ↦ max (ε_seq m) 0) atTop (𝓝 0) := by
      have h := hε_zero.max
        (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0))
      rwa [max_self] at h
    have h := hmax0.mul_const I_F
    rwa [zero_mul] at h
  refine squeeze_zero_norm' ?_ hmaj_zero
  filter_upwards [hev_diff, hball_ev] with m hm_diff hm_ball
  rw [latticeSchwinger_apply_siteCorr, latticeSchwinger_apply_siteCorr]
  have hF_int : Integrable (fun y : SpacetimeN n ↦ F.1 y) volume := F.1.integrable
  have hint₁ : Integrable
      (fun y : SpacetimeN n ↦
        F.1 y * ((siteCorr s₁ (β₁ m) (cube4 (N_lat m)) (a_lat m) (φ₁ m) n y : ℝ) : ℂ))
      volume := by
    have hm : AEStronglyMeasurable
        (fun y : SpacetimeN n ↦
          ((siteCorr s₁ (β₁ m) (cube4 (N_lat m)) (a_lat m) (φ₁ m) n y : ℝ) : ℂ))
        volume :=
      (memLp_siteCorr s₁ (β₁ m) (cube4 (N_lat m)) (a_lat m) (φ₁ m) n).aestronglyMeasurable
    refine (hF_int.bdd_mul (c := siteCorrBound s₁ (β₁ m) (cube4 (N_lat m)) (φ₁ m) n) hm
      (Filter.Eventually.of_forall fun y ↦ ?_)).congr
      (Filter.Eventually.of_forall fun y ↦ mul_comm _ _)
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_siteCorr_le s₁ (β₁ m) (cube4 (N_lat m)) (a_lat m) (φ₁ m) n y
  have hint₂ : Integrable
      (fun y : SpacetimeN n ↦
        F.1 y * ((siteCorr s₂ (β₂ m) (cube4 (N_lat m)) (a_lat m) (φ₂ m) n y : ℝ) : ℂ))
      volume := by
    have hm : AEStronglyMeasurable
        (fun y : SpacetimeN n ↦
          ((siteCorr s₂ (β₂ m) (cube4 (N_lat m)) (a_lat m) (φ₂ m) n y : ℝ) : ℂ))
        volume :=
      (memLp_siteCorr s₂ (β₂ m) (cube4 (N_lat m)) (a_lat m) (φ₂ m) n).aestronglyMeasurable
    refine (hF_int.bdd_mul (c := siteCorrBound s₂ (β₂ m) (cube4 (N_lat m)) (φ₂ m) n) hm
      (Filter.Eventually.of_forall fun y ↦ ?_)).congr
      (Filter.Eventually.of_forall fun y ↦ mul_comm _ _)
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_siteCorr_le s₂ (β₂ m) (cube4 (N_lat m)) (a_lat m) (φ₂ m) n y
  have hsub : (∫ y : SpacetimeN n,
        F.1 y * ((siteCorr s₁ (β₁ m) (cube4 (N_lat m)) (a_lat m) (φ₁ m) n y : ℝ) : ℂ)) -
      ∫ y : SpacetimeN n,
        F.1 y * ((siteCorr s₂ (β₂ m) (cube4 (N_lat m)) (a_lat m) (φ₂ m) n y : ℝ) : ℂ) =
      ∫ y : SpacetimeN n, F.1 y *
        (((siteCorr s₁ (β₁ m) (cube4 (N_lat m)) (a_lat m) (φ₁ m) n y -
            siteCorr s₂ (β₂ m) (cube4 (N_lat m)) (a_lat m) (φ₂ m) n y : ℝ)) : ℂ) := by
    rw [← integral_sub hint₁ hint₂]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    push_cast; ring
  rw [hsub]
  calc ‖∫ y : SpacetimeN n, F.1 y *
          (((siteCorr s₁ (β₁ m) (cube4 (N_lat m)) (a_lat m) (φ₁ m) n y -
              siteCorr s₂ (β₂ m) (cube4 (N_lat m)) (a_lat m) (φ₂ m) n y : ℝ)) : ℂ)‖
      ≤ ∫ y : SpacetimeN n, max (ε_seq m) 0 * ‖F.1 y‖ := by
          refine norm_integral_le_of_norm_le (hF_int.norm.const_mul (max (ε_seq m) 0))
            (Filter.Eventually.of_forall fun y ↦ ?_)
          by_cases hFy : F.1 y = 0
          · simp [hFy]
          · have hy_bdd : ∀ i : Fin n, euclidNormSq4 (y i) ≤ R ^ 2 := (hsep.2.2 y hFy).1
            have hy_sh : y ∈ offDiagShell4D n δ := (hsep.2.2 y hFy).2
            have hy_qb : ∀ i : Fin n,
                euclidNormSq4 (y i) ≤ ((N_lat m : ℝ) * a_lat m / 4) ^ 2 := fun i ↦ by
              have hR_lt : R ≤ (N_lat m : ℝ) * a_lat m / 4 := by linarith
              exact (hy_bdd i).trans (pow_le_pow_left₀ hR.le hR_lt 2)
            have hd := (hm_diff y hy_sh hy_qb).trans (le_max_left (ε_seq m) 0)
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
            exact mul_le_mul_of_nonneg_right hd (norm_nonneg _)
    _ = max (ε_seq m) 0 * I_F := integral_const_mul (max (ε_seq m) 0) _

private lemma eventually_norm_bdd_latS_single_order
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ}
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (a_lat β_lat : ℕ → ℝ)
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    (φ_lat : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (n : ℕ) {C_n : ℝ}
    (hoffB_n : ∀ {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
        y ∈ ballN n ((N_lat m : ℝ) * a_lat m / 4) →
        |siteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m) n y| ≤
          C_n * (1 + δ ^ (-(4 * (n : ℤ) + 3))))
    (F : OffDiagSchwartzSubmodule n) :
    ∃ B : ℝ, ∀ᶠ m : ℕ in atTop,
      ‖latS s (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m) n F‖ ≤ B := by
  rcases F.2 with ⟨δ_F, R_F, hδ_F, hR_F, hsep⟩
  set M_F : ℝ := max (C_n * (1 + δ_F ^ (-(4 * (n : ℤ) + 3)))) 0
  have hIR_R : ∀ᶠ m : ℕ in atTop, 4 * R_F ≤ (N_lat m : ℝ) * a_lat m :=
    hIR.eventually_ge_atTop (4 * R_F)
  refine ⟨M_F * ∫ x : SpacetimeN n, ‖F.1 x‖, ?_⟩
  filter_upwards [hIR_R, hoffB_n hδ_F] with m hmR hmB
  rw [latS_apply, latticeSchwinger_apply_siteCorr]
  calc ‖∫ x : SpacetimeN n,
        F.1 x * ((siteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m) n x : ℝ) : ℂ)‖
      ≤ ∫ x : SpacetimeN n,
          ‖F.1 x *
            ((siteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m) n x : ℝ) : ℂ)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ x : SpacetimeN n, (M_F * ‖F.1 x‖) := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
          (F.1.integrable.norm.const_mul M_F) (Filter.Eventually.of_forall fun x ↦ ?_)
        by_cases hx0 : F.1 x = 0
        · simp [hx0]
        · obtain ⟨hb, hs⟩ := hsep x hx0
          have hball : x ∈ ballN n ((N_lat m : ℝ) * a_lat m / 4) := by
            intro i
            have hle_R : R_F ≤ (N_lat m : ℝ) * a_lat m / 4 := by linarith
            exact (hb i).trans (pow_le_pow_left₀ hR_F.le hle_R 2)
          have hcorr :
              |siteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m) n x| ≤ M_F :=
            (hmB x hs hball).trans (le_max_left _ _)
          dsimp only
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
          exact mul_le_mul_of_nonneg_right hcorr (norm_nonneg _)
    _ = M_F * ∫ x : SpacetimeN n, ‖F.1 x‖ := integral_const_mul M_F _

/-- **`QUAF1b` (`quotient_hUrsell4_lb_of_faithfulCover_and_siteDiff24` — `URS-0`, `W = 0`):**
    Transfers `δ4_F > 0` on `faithfulRescaledCubeFam F_sc` at any `T₀ : SeparatedTestQuadruple4D`
    directly to `δ4 := (killingAmplitudeRatio F_sc L)^4 * δ4_F / 2 > 0` on quotient
    `rescaledCubeFam L.carrier` (`MMCG3a` `hUrsell4_lb`, `L717–721`) using ONLY order-2 cover
    `hoffB_sc_2` and cover-to-quotient `siteCorr` convergence at `n ∈ {2, 4}`. -/
theorem quotient_hUrsell4_lb_of_faithfulCover_and_siteDiff24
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
    (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop)
    (β_sc β_G : ℕ → ℝ)
    {C₀_sc : ℝ}
    (hoffB_sc_2 : ∀ {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D 2 δ,
        y ∈ ballN 2 ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
        |siteCorr F_sc.wilsonPlaq (β_sc m)
          (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
          (faithfulRescaledCubeField F_sc
            (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) (β_sc m)
            (cube4 (twoLoopTorusSide M₁ K m))) 2 y| ≤
          C₀_sc ^ 2 * (Nat.factorial 2 : ℝ) ^ 2 * (1 + δ ^ (-(4 * ((2 : ℕ) : ℤ) + 3))))
    (T₀ : SeparatedTestQuadruple4D) {δ4_F : ℝ} (hδ4_F : 0 < δ4_F)
    (hurs_F : ∀ᶠ m : ℕ in atTop,
      δ4_F ≤ ‖ursellCumulant4
        (faithfulRescaledCubeFam F_sc (twoLoopTorusSide M₁ K) (twoLoopSpacing ℓ_conf M₁)
          β_sc (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁)) m) T₀‖)
    (hsite_diff24 : ∀ n ∈ ({2, 4} : Finset ℕ), ∀ {δ_s : ℝ}, 0 < δ_s →
      ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ_s,
          (∀ i : Fin n,
            euclidNormSq4 (y i) ≤
              ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) ^ 2) →
          |siteCorr L.carrier.wilsonPlaq (β_G m)
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
              (rescaledCubeField L.carrier
                (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
                (β_G m) (cube4 (twoLoopTorusSide M₁ K m))) n y -
            siteCorr F_sc.wilsonPlaq (β_sc m)
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
              (faithfulRescaledCubeField F_sc
                (killingAmplitudeRatio F_sc L *
                  canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
                (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))) n y| ≤ ε_seq m) :
    let δ4 := (killingAmplitudeRatio F_sc L) ^ 4 * δ4_F / 2
    0 < δ4 ∧
    ∀ᶠ m : ℕ in atTop,
      δ4 ≤ ‖ursellCumulant4
        (rescaledCubeFam L.carrier (twoLoopTorusSide M₁ K) (twoLoopSpacing ℓ_conf M₁)
          β_G (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁)) m) T₀‖ := by
  intro δ4
  have hM₁_pos : 0 < M₁ := Nat.pos_of_ne_zero (NeZero.ne M₁)
  have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) :=
    fun m ↦ ⟨(twoLoopTorusSide_pos hM₁_pos K m).ne'⟩
  have hIR := (twoLoopTorusSide_physical_ir hℓ hM₁_pos hK_top).2
  have hNg_pos : 0 < simpleLieDim L :=
    lt_of_lt_of_le (by norm_num) (three_le_finrank_lieTangent L)
  set ρ := killingAmplitudeRatio F_sc L
  have hρ : 0 < ρ := (killingAmplitudeRatio_and_cAFCube_laws F_sc L hNg_pos one_pos).1
  have hρ' : 0 < killingAmplitudeRatio F_sc L := hρ
  have hδ4_pos : 0 < δ4 := by dsimp only [δ4]; positivity
  let N_lat := twoLoopTorusSide M₁ K
  let a_lat := twoLoopSpacing ℓ_conf M₁
  let Z_G := canonicalCubeScale (killingRatio L) a_lat
  let Z_F := canonicalCubeScale F_sc.c_R a_lat
  let Z_match : ℕ → ℝ := fun m ↦ ρ * Z_F m
  let S_G := rescaledCubeFam L.carrier N_lat a_lat β_G Z_G
  let S_F := faithfulRescaledCubeFam F_sc N_lat a_lat β_sc Z_match
  have hmul_field : ∀ (m : ℕ),
      faithfulRescaledCubeField F_sc (Z_match m) (β_sc m) (cube4 (N_lat m)) =
        fun x U ↦ ρ *
          faithfulRescaledCubeField F_sc (Z_F m) (β_sc m) (cube4 (N_lat m)) x U := by
    intro m; funext x U; unfold faithfulRescaledCubeField aff; dsimp only [Z_match]; ring
  have hoffB_match_2 : ∀ {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D 2 δ,
        y ∈ ballN 2 ((N_lat m : ℝ) * a_lat m / 4) →
        |siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (N_lat m)) (a_lat m)
          (faithfulRescaledCubeField F_sc (Z_match m) (β_sc m) (cube4 (N_lat m))) 2 y| ≤
          (ρ ^ 2 * C₀_sc ^ 2 * (Nat.factorial 2 : ℝ) ^ 2) *
            (1 + δ ^ (-(4 * ((2 : ℕ) : ℤ) + 3))) := by
    intro δ hδ
    filter_upwards [hoffB_sc_2 hδ] with m hm y hy hball
    rw [hmul_field m, siteCorr_smul, abs_mul, abs_pow, abs_of_pos hρ]
    calc ρ ^ 2 * |siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (N_lat m)) (a_lat m)
            (faithfulRescaledCubeField F_sc (Z_F m) (β_sc m) (cube4 (N_lat m))) 2 y|
        ≤ ρ ^ 2 * (C₀_sc ^ 2 * (Nat.factorial 2 : ℝ) ^ 2 *
            (1 + δ ^ (-(4 * ((2 : ℕ) : ℤ) + 3)))) :=
          mul_le_mul_of_nonneg_left (hm y hy hball) (sq_pos_of_pos hρ).le
      _ = (ρ ^ 2 * C₀_sc ^ 2 * (Nat.factorial 2 : ℝ) ^ 2) *
            (1 + δ ^ (-(4 * ((2 : ℕ) : ℤ) + 3))) := by ring
  have hbdd2 : ∀ F₂ : OffDiagSchwartzSubmodule 2,
      ∃ B : ℝ, ∀ᶠ m : ℕ in atTop, ‖S_F m 2 F₂‖ ≤ B :=
    eventually_norm_bdd_latS_single_order N_lat a_lat β_sc hIR
      (fun m ↦ faithfulRescaledCubeField F_sc (Z_match m) (β_sc m) (cube4 (N_lat m)))
      2 hoffB_match_2
  have hdiff2 : ∀ F₂ : OffDiagSchwartzSubmodule 2,
      Tendsto (fun m : ℕ ↦ S_G m 2 F₂ - S_F m 2 F₂) atTop (𝓝 0) :=
    schwinger_diff_single_order_tendsto_zero L.carrier.wilsonPlaq F_sc.wilsonPlaq
      N_lat a_lat hIR β_G β_sc
      (fun m ↦ rescaledCubeField L.carrier (Z_G m) (β_G m) (cube4 (N_lat m)))
      (fun m ↦ faithfulRescaledCubeField F_sc (Z_match m) (β_sc m) (cube4 (N_lat m)))
      2 (hsite_diff24 2 (by simp))
  have hdiff4 : ∀ F₄ : OffDiagSchwartzSubmodule 4,
      Tendsto (fun m : ℕ ↦ S_G m 4 F₄ - S_F m 4 F₄) atTop (𝓝 0) :=
    schwinger_diff_single_order_tendsto_zero L.carrier.wilsonPlaq F_sc.wilsonPlaq
      N_lat a_lat hIR β_G β_sc
      (fun m ↦ rescaledCubeField L.carrier (Z_G m) (β_G m) (cube4 (N_lat m)))
      (fun m ↦ faithfulRescaledCubeField F_sc (Z_match m) (β_sc m) (cube4 (N_lat m)))
      4 (hsite_diff24 4 (by simp))
  have hurs_diff : Tendsto
      (fun m : ℕ ↦ ursellCumulant4 (S_G m) T₀ - ursellCumulant4 (S_F m) T₀)
      atTop (𝓝 0) :=
    ursellCumulant4_diff_tendsto_zero_of_schwinger_diff_24 S_G S_F T₀
      (fun m ↦ rescaledCubeFam_one_eq_zero L.carrier N_lat a_lat β_G Z_G m)
      (fun m ↦ faithfulRescaledCubeFam_one_eq_zero F_sc N_lat a_lat β_sc Z_match m)
      hdiff4 hdiff2 hbdd2
  have hurs_match : ∀ᶠ m : ℕ in atTop,
      2 * δ4 ≤ ‖ursellCumulant4 (S_F m) T₀‖ := by
    filter_upwards [hurs_F] with m hm
    have h1 := (ursellCumulant4_faithfulRescaledCubeFam_eq_four_sub_pairs_and_integral F_sc
      N_lat a_lat β_sc Z_match m T₀).2.2.2.2.2.1
    have h2 := (ursellCumulant4_faithfulRescaledCubeFam_eq_four_sub_pairs_and_integral F_sc
      N_lat a_lat β_sc Z_F m T₀).2.2.2.2.2.1
    have hmul : ursellCumulant4 (S_F m) T₀ =
        ((ρ : ℝ) : ℂ) ^ 4 * ursellCumulant4
          (faithfulRescaledCubeFam F_sc N_lat a_lat β_sc Z_F m) T₀ := by
      dsimp only [S_F]
      rw [h1, h2]; dsimp only [Z_match]; push_cast; ring
    rw [hmul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
    have h2δ : 2 * δ4 = ρ ^ 4 * δ4_F := by dsimp only [δ4, ρ]; ring
    rw [h2δ]
    exact mul_le_mul_of_nonneg_left hm (pow_pos hρ 4).le
  have hnear : ∀ᶠ m : ℕ in atTop,
      ‖ursellCumulant4 (S_G m) T₀ - ursellCumulant4 (S_F m) T₀‖ < δ4 := by
    have h := hurs_diff.norm
    rw [norm_zero] at h
    exact h.eventually_lt_const hδ4_pos
  refine ⟨hδ4_pos, ?_⟩
  filter_upwards [hurs_match, hnear] with m hm_lb hm_diff
  have htri : ‖ursellCumulant4 (S_F m) T₀‖ ≤
      ‖ursellCumulant4 (S_F m) T₀ - ursellCumulant4 (S_G m) T₀‖ +
        ‖ursellCumulant4 (S_G m) T₀‖ := by
    calc ‖ursellCumulant4 (S_F m) T₀‖
        = ‖(ursellCumulant4 (S_F m) T₀ - ursellCumulant4 (S_G m) T₀) +
            ursellCumulant4 (S_G m) T₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖ursellCumulant4 (S_F m) T₀ - ursellCumulant4 (S_G m) T₀‖ +
            ‖ursellCumulant4 (S_G m) T₀‖ := norm_add_le _ _
  rw [norm_sub_rev] at htri
  linarith

/-! ## Section 2 (`QUAF2` & `QUAF3`): Moving-Octave `hLat_af_sc` & Dyadic Log Sandwich -/

/-- **`QUAF2` (`moving_octave_hLat_af_sc_of_iterCoarse_and_hasenfratz`):**
    Upgrades `iterCoarseSiteCorr` short-distance AF at an **`r`-dependent coarse octave
    `∃ s₁ : ℕ` inside `∀ r ∈ (0, r₀]`** (correcting `UCDC3`'s quantifier order!) to
    BOTH unshifted cover `hLat_af` and Hasenfratz-rescaled `MMCG3a` `hLat_af_sc` (`L690–700`). -/
theorem moving_octave_hLat_af_sc_of_iterCoarse_and_hasenfratz
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    {ℓ_conf : ℝ} (_hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    (K : ℕ → ℕ) (β_sc : ℕ → ℝ) (aSeq : ℕ → ℕ → ℝ)
    (hcoarse_af : ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∃ s₁ : ℕ,
        ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
        ∀ᶠ m : ℕ in atTop, ∀ (_hsm : s₁ ≤ m) (x : SpacetimeN 2),
          euclidNormSq4 (x 0) ≤ δ ^ 2 →
          euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
          have : NeZero (uvCoarseSide M₁ K s₁ m) :=
            ⟨(twoLoopTorusSide_pos (Nat.pos_of_ne_zero (NeZero.ne M₁))
              (fun _ ↦ K m) s₁).ne'⟩
          let Nc_m := cube4 (uvCoarseSide M₁ K s₁ m)
          let φ_coarse := faithfulRescaledCubeField F_sc
            (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) (β_sc m)
            (scaleBox4D (m - s₁) Nc_m)
          r ^ 8 * (Real.log (1 / r)) ^ 2 *
            |iterCoarseSiteCorr G_sc F_sc.wilsonPlaq (aSeq m) (β_sc m) Nc_m (m - s₁)
                (twoLoopSpacing ℓ_conf M₁ m) φ_coarse 2 x -
              twoPointRadialAF (cAFCube d_sc F_sc.c_R (simpleLieDim L))
                (euclidNorm4 (x 0 - x 1))| ≤ ε) :
    let c_AF_sc := cAFCube d_sc F_sc.c_R (simpleLieDim L)
    let c_AF_G := cAFCube L.repDim (killingRatio L) (simpleLieDim L)
    let Z_sc := fun m : ℕ ↦
      killingAmplitudeRatio F_sc L *
        canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m
    (∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (twoLoopSpacing ℓ_conf M₁ m)
              (faithfulRescaledCubeField F_sc
                (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
                (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))) 2 x -
            twoPointRadialAF c_AF_sc (euclidNorm4 (x 0 - x 1))| ≤ ε) ∧
    (∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (twoLoopSpacing ℓ_conf M₁ m)
              (faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m)
                (cube4 (twoLoopTorusSide M₁ K m))) 2 x -
            twoPointRadialAF c_AF_G (euclidNorm4 (x 0 - x 1))| ≤ ε) := by
  intro c_AF_sc c_AF_G Z_sc
  have hM₁_pos : 0 < M₁ := Nat.pos_of_ne_zero (NeZero.ne M₁)
  have hLat_F : ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (twoLoopSpacing ℓ_conf M₁ m)
              (faithfulRescaledCubeField F_sc
                (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
                (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))) 2 x -
            twoPointRadialAF c_AF_sc (euclidNorm4 (x 0 - x 1))| ≤ ε := by
    intro ε hε
    obtain ⟨r₀, hr₀_pos, hcoarse⟩ := hcoarse_af ε hε
    refine ⟨r₀, hr₀_pos, fun r hr_pos hr_le {δ} hδ h4δ ↦ ?_⟩
    obtain ⟨s₁, hs₁_ev⟩ := hcoarse r hr_pos hr_le
    filter_upwards [eventually_ge_atTop s₁, hs₁_ev hδ h4δ] with m hsm hm_c x hx0 hx1
    have : NeZero (twoLoopTorusSide M₁ K m) := ⟨(twoLoopTorusSide_pos hM₁_pos K m).ne'⟩
    have : NeZero (uvCoarseSide M₁ K s₁ m) :=
      ⟨(twoLoopTorusSide_pos hM₁_pos (fun _ ↦ K m) s₁).ne'⟩
    have hbox_eq : scaleBox4D (m - s₁) (cube4 (uvCoarseSide M₁ K s₁ m)) =
        cube4 (twoLoopTorusSide M₁ K m) := by
      funext μ
      rw [scaleBox4D_apply]
      change 2 ^ (m - s₁) * (2 * (2 ^ K m * (2 ^ s₁ * M₁))) = 2 * (2 ^ K m * (2 ^ m * M₁))
      have hexp : 2 ^ (m - s₁) * 2 ^ s₁ = 2 ^ m := by
        rw [← pow_add, Nat.sub_add_cancel hsm]
      calc 2 ^ (m - s₁) * (2 * (2 ^ K m * (2 ^ s₁ * M₁)))
          = 2 * (2 ^ K m * ((2 ^ (m - s₁) * 2 ^ s₁) * M₁)) := by ring
        _ = 2 * (2 ^ K m * (2 ^ m * M₁)) := by rw [hexp]
    have hs_cont : Continuous F_sc.wilsonPlaq := continuous_charPlaq G_sc F_sc.rep
    set Nc_m := cube4 (uvCoarseSide M₁ K s₁ m)
    set Z_m := canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m
    have hφ_cont : ∀ z : Site4D (scaleBox4D (m - s₁) Nc_m),
        Continuous (faithfulRescaledCubeField F_sc Z_m (β_sc m) (scaleBox4D (m - s₁) Nc_m) z) :=
      fun z ↦ continuous_const.mul ((continuous_plaqCubeCellField hs_cont z).sub continuous_const)
    have hpush := (latticeSchwinger_and_o4HaarIsoSchwinger_eq_iterCoarse G_sc hs_cont (aSeq m)
      (β_sc m) Nc_m (m - s₁) (twoLoopSpacing ℓ_conf M₁ m)
      (faithfulRescaledCubeField F_sc Z_m (β_sc m) (scaleBox4D (m - s₁) Nc_m))
      hφ_cont 2 0).1 x
    have hsite_eq : siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          (twoLoopSpacing ℓ_conf M₁ m)
          (faithfulRescaledCubeField F_sc Z_m (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))) 2 x =
        siteCorr F_sc.wilsonPlaq (β_sc m) (scaleBox4D (m - s₁) Nc_m)
          (twoLoopSpacing ℓ_conf M₁ m)
          (faithfulRescaledCubeField F_sc Z_m (β_sc m) (scaleBox4D (m - s₁) Nc_m)) 2 x := by
      have hN : cube4 (twoLoopTorusSide M₁ K m) = scaleBox4D (m - s₁) Nc_m := hbox_eq.symm
      let P : ∀ (N' : Fin 4 → ℕ) [∀ μ, NeZero (N' μ)], ℝ :=
        fun N' _ ↦ siteCorr F_sc.wilsonPlaq (β_sc m) N' (twoLoopSpacing ℓ_conf M₁ m)
          (faithfulRescaledCubeField F_sc Z_m (β_sc m) N') 2 x
      have hP_eq : ∀ (N₁ N₂ : Fin 4 → ℕ) (h1 : ∀ μ, NeZero (N₁ μ)) (h2 : ∀ μ, NeZero (N₂ μ)),
          N₁ = N₂ → @P N₁ h1 = @P N₂ h2 := by
        rintro N₁ _ h1 h2 rfl; rw [Subsingleton.elim h1 h2]
      exact hP_eq _ _ _ _ hN
    rw [hsite_eq, hpush]
    exact hm_c hsm x hx0 hx1
  refine ⟨hLat_F, fun ε hε ↦ ?_⟩
  have hNg_pos : 0 < simpleLieDim L :=
    lt_of_lt_of_le (by norm_num) (three_le_finrank_lieTangent L)
  have hcllc := killingAmplitudeRatio_and_cAFCube_laws F_sc L hNg_pos one_pos
  set ρ := killingAmplitudeRatio F_sc L
  have hρ : 0 < ρ := hcllc.1
  have hρ2 : 0 < ρ ^ 2 := sq_pos_of_pos hρ
  have hcov : ρ ^ 2 * c_AF_sc = c_AF_G := hcllc.2.2.2.2.2.1
  obtain ⟨r₀, hr₀_pos, hF_ev⟩ := hLat_F (ε / ρ ^ 2) (div_pos hε hρ2)
  refine ⟨r₀, hr₀_pos, fun r hr_pos hr_le {δ} hδ h4δ ↦ ?_⟩
  filter_upwards [hF_ev r hr_pos hr_le hδ h4δ] with m hm x hx0 hx1
  have : NeZero (twoLoopTorusSide M₁ K m) := ⟨(twoLoopTorusSide_pos hM₁_pos K m).ne'⟩
  have hmul_field : faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m)
        (cube4 (twoLoopTorusSide M₁ K m)) =
      fun y U ↦ ρ * faithfulRescaledCubeField F_sc
        (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
        (β_sc m) (cube4 (twoLoopTorusSide M₁ K m)) y U := by
    funext y U; unfold faithfulRescaledCubeField aff; dsimp only [Z_sc, ρ]; ring
  have hrad_mul : twoPointRadialAF c_AF_G (euclidNorm4 (x 0 - x 1)) =
      ρ ^ 2 * twoPointRadialAF c_AF_sc (euclidNorm4 (x 0 - x 1)) := by
    unfold twoPointRadialAF
    rw [← hcov]; ring
  rw [hmul_field, siteCorr_smul, hrad_mul, ← mul_sub, abs_mul, abs_of_pos hρ2]
  calc r ^ 8 * (Real.log (1 / r)) ^ 2 *
        (ρ ^ 2 * |siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (twoLoopSpacing ℓ_conf M₁ m)
            (faithfulRescaledCubeField F_sc
              (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
              (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))) 2 x -
          twoPointRadialAF c_AF_sc (euclidNorm4 (x 0 - x 1))|)
      = ρ ^ 2 * (r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (twoLoopSpacing ℓ_conf M₁ m)
              (faithfulRescaledCubeField F_sc
                (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
                (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))) 2 x -
            twoPointRadialAF c_AF_sc (euclidNorm4 (x 0 - x 1))|) := by ring
    _ ≤ ρ ^ 2 * (ε / ρ ^ 2) := mul_le_mul_of_nonneg_left (hm x hx0 hx1) hρ2.le
    _ = ε := mul_div_cancel₀ ε hρ2.ne'

/-- **`QUAF3` (`exists_moving_octave_spacing_and_log_sandwich`):**
    For every `0 < ℓ_conf`, `[NeZero M₁]`, `q_uv : ℕ`, and `0 < r ≤ ℓ_conf / 2`,
    exhibits a deep-UV octave `s₁ : ℕ` (`q_uv + 2 ≤ s₁`) such that:
    1. `twoLoopSpacing ℓ_conf M₁ s₁ ≤ r / (2 : ℝ) ^ q_uv`,
    2. `Real.log (ℓ_conf / r) + (q_uv : ℝ) * Real.log 2 ≤ (s₁ : ℝ) * Real.log 2`, and
    3. `(s₁ : ℝ) * Real.log 2 ≤ Real.log (ℓ_conf / r) + ((q_uv : ℝ) + 1) * Real.log 2`. -/
theorem exists_moving_octave_spacing_and_log_sandwich
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁]
    (q_uv : ℕ) {r : ℝ} (hr_pos : 0 < r) (hr_le : r ≤ ℓ_conf / 2) :
    ∃ s₁ : ℕ,
      q_uv + 2 ≤ s₁ ∧
      twoLoopSpacing ℓ_conf M₁ s₁ ≤ r / (2 : ℝ) ^ q_uv ∧
      Real.log (ℓ_conf / r) + (q_uv : ℝ) * Real.log 2 ≤ (s₁ : ℝ) * Real.log 2 ∧
      (s₁ : ℝ) * Real.log 2 ≤ Real.log (ℓ_conf / r) + ((q_uv : ℝ) + 1) * Real.log 2 := by
  classical
  have hdiv_ge2 : (2 : ℝ) ≤ ℓ_conf / r := by
    rw [le_div_iff₀ hr_pos]; linarith
  have hex : ∃ k : ℕ, ℓ_conf / r < (2 : ℝ) ^ k :=
    pow_unbounded_of_one_lt (ℓ_conf / r) one_lt_two
  let k_r : ℕ := Nat.find hex
  have hk_spec : ℓ_conf / r < (2 : ℝ) ^ k_r := Nat.find_spec hex
  have hk_ge2 : 2 ≤ k_r := by
    by_contra hlt
    push Not at hlt
    interval_cases k_r
    · norm_num at hk_spec; linarith
    · norm_num at hk_spec; linarith
  have hk_prev : (2 : ℝ) ^ (k_r - 1) ≤ ℓ_conf / r := by
    have hlt_k : k_r - 1 < k_r := Nat.sub_lt (by omega) one_pos
    exact le_of_not_gt (Nat.find_min hex hlt_k)
  let s₁ : ℕ := k_r + q_uv
  refine ⟨s₁, by omega, ?_, ?_, ?_⟩
  · have hM₁_ge1 : (1 : ℝ) ≤ (M₁ : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne M₁)
    have h2s_pos : (0 : ℝ) < (2 : ℝ) ^ s₁ := by positivity
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k_r := by positivity
    have h2q_pos : (0 : ℝ) < (2 : ℝ) ^ q_uv := by positivity
    have hbase_ge : (2 : ℝ) ^ s₁ ≤ (dyadicConfBase M₁ s₁ : ℝ) := by
      unfold dyadicConfBase
      push_cast
      nlinarith
    have hℓ_lt : ℓ_conf < (2 : ℝ) ^ k_r * r := (div_lt_iff₀ hr_pos).mp hk_spec
    calc twoLoopSpacing ℓ_conf M₁ s₁
        = ℓ_conf / (dyadicConfBase M₁ s₁ : ℝ) := rfl
      _ ≤ ℓ_conf / (2 : ℝ) ^ s₁ := div_le_div_of_nonneg_left hℓ.le h2s_pos hbase_ge
      _ ≤ ((2 : ℝ) ^ k_r * r) / ((2 : ℝ) ^ k_r * (2 : ℝ) ^ q_uv) := by
          dsimp only [s₁]; rw [pow_add]
          exact div_le_div_of_nonneg_right hℓ_lt.le (by positivity)
      _ = r / (2 : ℝ) ^ q_uv := by field_simp [h2k_pos.ne', h2q_pos.ne']
  · have hlog_lo : Real.log (ℓ_conf / r) ≤ (k_r : ℝ) * Real.log 2 := by
      have h1 := Real.log_le_log (div_pos hℓ hr_pos) hk_spec.le
      rwa [Real.log_pow] at h1
    dsimp only [s₁]; push_cast; linarith
  · have hk_pow_eq : (2 : ℝ) ^ k_r = 2 * (2 : ℝ) ^ (k_r - 1) := by
      have hk1 : k_r = (k_r - 1) + 1 := by omega
      conv_lhs => rw [hk1, pow_succ']
    have hpow_hi : (2 : ℝ) ^ k_r ≤ 2 * (ℓ_conf / r) := by
      rw [hk_pow_eq]; linarith
    have hlog_hi : (k_r : ℝ) * Real.log 2 ≤ Real.log 2 + Real.log (ℓ_conf / r) := by
      have h1 := Real.log_le_log (by positivity) hpow_hi
      rwa [Real.log_pow, Real.log_mul two_ne_zero (div_pos hℓ hr_pos).ne'] at h1
    dsimp only [s₁]; push_cast; linarith

/-! ## Section 3 (`QUAF4`): Zero-Open-Hypothesis Scaling & Octave Controls -/

/-- **`QUAF4` (`quaf_zero_hyp_hasenfratz_ursell4_and_octave_controls`):**
    Zero-open-hypothesis controls certifying `QUAF1`–`QUAF3`:
    1. Exact `SU(2) → SO(3)` (`d_sc = 2, c_R = 4` vs `repDim = 3, k_R = 1`) 4-point Ursell
       scaling factor `(32 / 3)^4 = 1048576 / 81` and 2-point `cAFCube` covariance
       `(32 / 3)^2 * (9 / 7744) = 16 / 121`;
    2. Explicit moving-octave witness on `ℓ_conf = 1`, `M₁ = 1`, `q_uv = 3`, `r = 1 / 4`. -/
theorem quaf_zero_hyp_hasenfratz_ursell4_and_octave_controls :
    (((2 : ℝ) * 4 ^ 2 / (3 * 1 ^ 2)) ^ 4 = 1048576 / 81 ∧
      (32 / 3 : ℝ) ^ 2 * cAFCube 2 4 3 = cAFCube 3 1 3) ∧
    (∃ s₁ : ℕ, 5 ≤ s₁ ∧
      twoLoopSpacing 1 1 s₁ ≤ (1 / 4 : ℝ) / (2 : ℝ) ^ 3 ∧
      Real.log (1 / (1 / 4 : ℝ)) + 3 * Real.log 2 ≤ (s₁ : ℝ) * Real.log 2 ∧
      (s₁ : ℝ) * Real.log 2 ≤ Real.log (1 / (1 / 4 : ℝ)) + (3 + 1) * Real.log 2) := by
  refine ⟨⟨by norm_num, by unfold cAFCube; norm_num⟩, ?_⟩
  obtain ⟨s₁, h1, h2, h3, h4⟩ := exists_moving_octave_spacing_and_log_sandwich
    (ℓ_conf := 1) one_pos 1 3 (r := 1 / 4) (by norm_num) (by norm_num)
  push_cast at h3 h4
  exact ⟨s₁, h1, h2, h3, h4⟩

end

end Aperanton.QuotientUrsell4AndMovingOctaveAFWeld4D
