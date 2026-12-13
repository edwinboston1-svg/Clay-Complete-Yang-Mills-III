/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.QuotientMonopoleAndTwistDecoupling4D
import Aperanton.UVCompositeOperatorLocalization4D
import Aperanton.MultiChannelOffDiagExtraction4D
import Aperanton.ShortDistanceVarianceFloor4D

/-!
# Representation-Amplitude Matching, Single-Plaquette Sheet-Tamed Gibbs Identity, Ball Markov
# Pullback, and Multi-Channel Quotient Continuum Transfer in 4D
(`Aperanton.QuotientContinuumUniversality4D`)

Serves `DOCS/III-WALL5-QUOTIENT-TWIST-DECOUPLING-AND-MULTICHANNEL-DISCHARGE-4D-PREREGISTRATION.md`,
Section 9 (staked at `79e1223fcc`, strictly before any line of this file or its probes).

## What this file proves

1. **Section 1 (`QCUv1`, Killing Wave-Function Amplitude Ratio, Quartic Cell-Field Cancellation,
   `32 / 3 ≠ 1` `SU(2) → SO(3)` Foil, & Cover-Scale Homogeneity):**
   - `killingAmplitudeRatio`: exact representation-dependent ratio
     `((d_sc : ℝ) * F_sc.c_R ^ 2) / ((L.repDim : ℝ) * (killingRatio L) ^ 2)` relating the leading
     continuum curvature normalization of `rescaledCubeField L.carrier` at
     `canonicalCubeScale (killingRatio L)` to that of `faithfulRescaledCubeField F_sc` at
     `canonicalCubeScale F_sc.c_R`.
   - `QCUv1a` (`killingAmplitudeRatio_pos_and_plaq_quartic_diff`): proves
     `0 < killingAmplitudeRatio F_sc L`, `killingAmplitudeRatio (carrierRangeFaithfulCarrier L) L
     = 1`, `killingAmplitudeRatio (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) L = 1`, and
     exact quadratic `O(‖X‖_F²)` cancellation between
     `(killingRatio L)⁻¹ * (1 - matrixPlaq L u / L.repDim)` and
     `killingAmplitudeRatio F_sc L * ((F_sc.c_R)⁻¹ * (1 - F_sc.wilsonPlaq g_sc / d_sc))` up to an
     explicit `O(frobNorm X.1 ^ 4)` remainder for `frobNorm X.1 ≤ 1`.
   - `QCUv1b` (`so3_killingRatio_eq_one_and_amplitudeRatio_eq_32_div_3`): proves
     `killingRatio so3IsCompactConnectedSimpleLieGroup = 1`,
     `(sunFaithfulGaugeCarrier 2 le_rfl).c_R = 4`,
     `killingAmplitudeRatio (sunFaithfulGaugeCarrier 2 le_rfl)
       so3IsCompactConnectedSimpleLieGroup = 32 / 3`, and `(32 / 3 : ℝ) ≠ 1`.
   - `QCUv1c` (`cover_uv_bounds_of_rescaled_Z_sc`): proves exact degree-`k` homogeneity of
     `siteCorr` and `latticeSchwinger`, exact degree-`4` homogeneity of `ursellCumulant4`, and
     preservation of `hdecay_sc`, `hv_floor_sc`, `hoffB_sc`, `hrot_sc`, and `hUrsell4_lb_sc`
     under `Z_sc' m := ρ * Z_sc m` for any `0 < ρ`.
2. **Section 2 (`QCUv2`, Single-Plaquette `sheetTamedCoverPlaq` Gibbs Identity & Periodic-Ball
   Twist Locality):**
   - `QCUv2a` (`antipodalTwistExpect_zero_eq_ymExpect4D_sheetTamed` & `sheetTamedCoverPlaq_laws`):
     at `0 < β`, `antipodalTwistExpect F_sc π_G hcent s β α n 0 Φ` equals the standard single-
     plaquette Wilson expectation `ymExpect4D G_sc (sheetTamedCoverPlaq F_sc π_G s β α) β
     (cube4 (2 * n)) Φ`, with continuity, `G_sc`-conjugation invariance, inversion invariance,
     global `0 ≤ s (π_G u) - sheetTamedCoverPlaq ... u ≤ β⁻¹ * |Z'| * exp(-α δ_Z / 2)` small-field
     agreement for all `0 ≤ α`, and strict center-sheet penalty on `π_G.ker \ {1}`.
   - `QCUv2b` (`antipodalTwistCochain_eq_one_of_torusInfDist_lt` &
     `antipodalTwist_ball_boltzmann_eq_sheetTamed`): proves `torusInfDist (2 * n) 0 p.1 < n →
     antipodalTwistCochain n π_G hcent f p = 1` across all `f : Plane4D → Additive π_G.ker`, and
     proves that for `torusInfDist (2 * n) 0 z + r + 2 < n`, every plaquette touching
     `ballLinkPred (2 * n) r z` carries identical local Boltzmann weight
     `ballWilsonBoltzmann G_sc (sheetTamedCoverPlaq ...) β (2 * n) r z` across all `|Z'|^6`
     antipodal twist sectors.
3. **Section 3 (`QCUv3`, `ballCondExpect` Universal-Cover Pullback & Disjoint-Ball Markov
   Telescoping):**
   - `QCUv3a` (`ballCondExpect_and_annulus_cover_pullback_eq`): proves exact pullback invariance
     of `ballCondPartition`, `ballCondExpect`, and `annulusCondCentred` along any continuous
     `π_G : G_sc →* G` satisfying `Measure.map π_G (probHaar G_sc) = probHaar G`.
   - `QCUv3b` (`disjoint_balls_markov_prod_diff_le`): combines `ymExpect4D_disjoint_balls_prod_eq`
     (`UCOL1a`) with telescoping product bounds to reduce separated `k`-point expectation
     differences on `cube4 M` (with zero `M^4` torus-volume factor) to single-ball
     `ballCondExpect` matching plus exterior collar-decoupling remainders.
4. **Section 4 (`QCUv4`, Amplitude- & Hasenfratz–Hasenfratz-Matched Quotient Continuum Weld &
   Multi-Channel `latticeMixedSchwinger` Transfer):**
   - `QCUv4a` (`quotient_continuum_and_af_of_amplitude_hasenfratz_cover`): welds
     `[SimplyConnectedSpace G_sc]` Form-B + cover UV bounds + `QMTD4b` (`Δβ_1loop : ℝ`) +
     `QCUv1c` (`ρ = killingAmplitudeRatio F_sc L`) + amplitude-matched `hsite_diff_ge2` into
     `Nonempty (GroundedYangMills4D G L)` together with short-distance radial asymptotic-freedom
     transfer (`(killingAmplitudeRatio F_sc L) ^ 2 * κ_sc * twoPointAFModel G L`).
   - `QCUv4b` (`quotient_latticeMixed_shell_and_schwinger_transfer`): multi-channel counterpart of
     `QMTD4c-1` & `CQL6c`, transferring both `hM_shell` (`M_shell_sc + 1`) and off-diagonal
     `latticeMixedSchwinger` convergence across all arities `n : ℕ` and channel tuples `αs`.

## What this file does not prove

* `QCUv3b` and `QCUv4a` take the non-abelian curved-background multiscale polymer/cluster inputs
  (cover Form-B `hcold_sc`, cover UV bounds `hv_floor_sc`, `hoffB_sc`, `hrot_sc`,
  `hUrsell4_lb_sc`, `hLat_af_sc`, and amplitude-matched `hsite_diff_ge2` / collar clustering
  across `[SimplyConnectedSpace G_sc]`) as explicit hypotheses; no theorem in this file computes
  the numerical value of `Δβ_1loop` on curved non-abelian backgrounds without remainder.
* `QCUv4b` takes `hM_shell_sc` and `hmixed_diff` as explicit hypotheses.
* `(UNB)` is not proved. The four-dimensional continuum gap is not proved.

## Attribution (W = 0)

Mack–Petkova / Tomboulis–Yaffe center-sheet decompositions, Hasenfratz–Hasenfratz 1-loop scale
shifts, and Markov conditional expectations carry `W = 0` as classical techniques; the exact
`killingAmplitudeRatio = 32 / 3 ≠ 1` normalization reconciliation, single-plaquette `f = 0`
`sheetTamedCoverPlaq` identity, periodic-ball twist locality, and Lean 4 kernel proofs are earned
here.
-/

set_option autoImplicit false

namespace Aperanton.QuotientContinuumUniversality4D

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.ClaySpecLatticeVariance4D Aperanton.OffDiagOSDatum
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.ClaySpecCompactness4D
open Aperanton.RescaledOffDiagShellBound4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.MonopoleFreeOpenCylinder4D (Plane4D)
open Aperanton.RescaledScheduleGroundedBridge4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.ShortDistanceVarianceFloor4D Aperanton.UVOctaveScales4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.FaithfulRescaledCubeField4D
open Aperanton.TorusH2ExactClassification4D
open Aperanton.QuotientCoverAndUVEquiv4D Aperanton.CentralQuotientLocalEquiv4D
open Aperanton.QuotientMonopoleAndTwistDecoupling4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.MultiChannelWightmanAndEMT4D Aperanton.MultiChannelOffDiagExtraction4D
open Aperanton.ClayCompleteJaffeWittenTarget4D

noncomputable section

/-!
## Section 1 (`QCUv1`): Killing Wave-Function Amplitude Ratio, Quartic Cell-Field Cancellation,
`32 / 3 ≠ 1` `SU(2) → SO(3)` Foil, & Cover-Scale Homogeneity
-/

section KillingAmplitudeRatioAndScaleHomogeneity

/-- Canonical `FaithfulGaugeCarrier` on `carrierRange L` with `c_R = killingRatio L`. -/
def carrierRangeFaithfulCarrier
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    FaithfulGaugeCarrier (carrierRange L) L.repDim where
  rep := (carrierRangeGaugeCarrier L).rep
  two_le_dim := L.hrepDim
  faithful := fun _ _ h ↦ Subtype.ext (Subtype.ext h)
  not_mul_comm := (carrierRangeGaugeCarrier L).not_mul_comm
  invForm := stdHermForm
  hForm_pos := fun _ hv ↦ stdHermForm_pos hv
  hForm_inv := fun g u v ↦
    stdHermForm_unitary_inv ((carrierRangeGaugeCarrier L).rep.ρ_conjTranspose_mul g) u v
  lieAlg := lieTangent (carrierRange L) (isClosed_carrierRange L)
  hLie_skew := fun _ hX ↦ lieTangent_skew hX
  hLie_brack := fun _ hX _ hY ↦ lieTangent_commutator_mem hX hY
  hLie_exp := fun X hX t ↦ ⟨⟨expUnitary (t • X) (skew_real_smul t hX.1), hX.2 t⟩, rfl⟩
  hLie_maximal := fun X hX hexp ↦ ⟨hX, fun t ↦ by
    obtain ⟨g, hg⟩ := hexp t
    have heq : g.1 = expUnitary (t • X) (skew_real_smul t hX) := Subtype.ext hg
    exact heq ▸ g.2⟩
  hLie_dim := three_le_finrank_lieTangent L
  c_R := killingRatio L
  hc_R_pos := killingRatio_pos L
  hKilling_prop := fun e hspan _ hX _ hY ↦ killingBilinear_eq_killingRatio L e hspan hX hY

/-- Representation-dependent wave-function amplitude ratio
    `((d_sc : ℝ) * F_sc.c_R ^ 2) / ((L.repDim : ℝ) * (killingRatio L) ^ 2)` matching the quadratic
    continuum curvature normalization of `faithfulRescaledCubeField F_sc` at
    `canonicalCubeScale F_sc.c_R` to `rescaledCubeField L.carrier` at
    `canonicalCubeScale (killingRatio L)`. -/
def killingAmplitudeRatio
    {G_sc G : Type*} [Group G_sc] [TopologicalSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G) : ℝ :=
  ((d_sc : ℝ) * F_sc.c_R ^ 2) / ((L.repDim : ℝ) * (killingRatio L) ^ 2)

/-- **`QCUv1a` (`killingAmplitudeRatio_pos_and_plaq_quartic_diff` — zero open hypotheses):**
    Proves `0 < killingAmplitudeRatio F_sc L`, unit value `= 1` on both
    `carrierRangeFaithfulCarrier L` and `FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith`, and exact
    quadratic `O(‖X‖_F²)` cancellation between
    `(killingRatio L)⁻¹ * (1 - matrixPlaq L u / L.repDim)` and
    `killingAmplitudeRatio F_sc L * ((F_sc.c_R)⁻¹ * (1 - F_sc.wilsonPlaq g_sc / d_sc))` up to
    an explicit `O(frobNorm X.1 ^ 4)` remainder for `frobNorm X.1 ≤ 1`. -/
theorem killingAmplitudeRatio_pos_and_plaq_quartic_diff
    {G_sc G : Type*} [Group G_sc] [TopologicalSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G) :
    0 < killingAmplitudeRatio F_sc L ∧
    killingAmplitudeRatio (carrierRangeFaithfulCarrier L) L = 1 ∧
    (∀ hfaith : Function.Injective L.carrier.rep.ρ,
      killingAmplitudeRatio (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) L = 1) ∧
    ∀ (Φ : F_sc.lieAlg ≃ₗ[ℝ] lieTangent (carrierRange L) (isClosed_carrierRange L)),
      (∀ A B : F_sc.lieAlg,
        (Φ ⟨A.1 * B.1 - B.1 * A.1, F_sc.hLie_brack A.1 A.2 B.1 B.2⟩).1 =
          (Φ A).1 * (Φ B).1 - (Φ B).1 * (Φ A).1) →
      ∀ (X : F_sc.lieAlg), frobNorm X.1 ≤ 1 →
      ∀ {g_sc : G_sc}, F_sc.rep.ρ g_sc = NormedSpace.exp X.1 →
      ∀ {u : carrierRange L},
        ((u.1 : Matrix.unitaryGroup (Fin L.repDim) ℂ) :
          Matrix (Fin L.repDim) (Fin L.repDim) ℂ) = NormedSpace.exp (Φ X).1 →
      let r : ℝ := F_sc.c_R / killingRatio L
      |(killingRatio L)⁻¹ * (1 - matrixPlaq L u / (L.repDim : ℝ)) -
          killingAmplitudeRatio F_sc L *
            ((F_sc.c_R)⁻¹ * (1 - F_sc.wilsonPlaq g_sc / (d_sc : ℝ)))| ≤
        ((L.repDim : ℝ) * killingRatio L)⁻¹ *
          (r * ((d_sc : ℝ) / 24) * Real.exp 1 +
            ((L.repDim : ℝ) / 24) * Real.exp (Real.sqrt r) * r ^ 2) *
          frobNorm X.1 ^ 4 := by
  have hd_sc : (0 : ℝ) < (d_sc : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) F_sc.two_le_dim)
  have hd_G : (0 : ℝ) < (L.repDim : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) L.hrepDim)
  have hcR : 0 < F_sc.c_R := F_sc.hc_R_pos
  have hkL : 0 < killingRatio L := killingRatio_pos L
  have hpos : 0 < killingAmplitudeRatio F_sc L :=
    div_pos (mul_pos hd_sc (sq_pos_of_pos hcR)) (mul_pos hd_G (sq_pos_of_pos hkL))
  have hden_ne : (L.repDim : ℝ) * (killingRatio L) ^ 2 ≠ 0 :=
    (mul_pos hd_G (sq_pos_of_pos hkL)).ne'
  have hone1 : killingAmplitudeRatio (carrierRangeFaithfulCarrier L) L = 1 :=
    div_self hden_ne
  have hone2 : ∀ hfaith : Function.Injective L.carrier.rep.ρ,
      killingAmplitudeRatio (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) L = 1 :=
    fun _ ↦ div_self hden_ne
  refine ⟨hpos, hone1, hone2, fun Φ hΦ_brack X hX1 {g_sc} hg_sc {u} hu ↦ ?_⟩
  intro r
  have hq := killingMatched_plaq_deficit_quartic_diff F_sc L Φ hΦ_brack 1 X hX1 hg_sc hu
  dsimp only at hq
  rw [abs_one, one_mul, mul_one, one_mul] at hq
  have hd_sc_ne : (d_sc : ℝ) ≠ 0 := hd_sc.ne'
  have hd_G_ne : (L.repDim : ℝ) ≠ 0 := hd_G.ne'
  have hcR_ne : F_sc.c_R ≠ 0 := hcR.ne'
  have hkL_ne : killingRatio L ≠ 0 := hkL.ne'
  have hrew : (killingRatio L)⁻¹ * (1 - matrixPlaq L u / (L.repDim : ℝ)) -
      killingAmplitudeRatio F_sc L *
        ((F_sc.c_R)⁻¹ * (1 - F_sc.wilsonPlaq g_sc / (d_sc : ℝ))) =
      -(((L.repDim : ℝ) * killingRatio L)⁻¹ *
        (r * ((d_sc : ℝ) - F_sc.wilsonPlaq g_sc) - ((L.repDim : ℝ) - matrixPlaq L u))) := by
    dsimp only [r, killingAmplitudeRatio]
    field_simp [hd_sc_ne, hd_G_ne, hcR_ne, hkL_ne]
    ring
  have hinv_pos : 0 < ((L.repDim : ℝ) * killingRatio L)⁻¹ :=
    inv_pos.mpr (mul_pos hd_G hkL)
  rw [hrew, abs_neg, abs_mul, abs_of_pos hinv_pos, mul_assoc]
  exact mul_le_mul_of_nonneg_left hq hinv_pos.le

private lemma c_R_eq_killingRatio_of_lieAlg_eq
    {G₁ G₂ : Type*} [Group G₁] [TopologicalSpace G₁]
    [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂]
    [CompactSpace G₂] [T2Space G₂] [SecondCountableTopology G₂]
    [MeasurableSpace G₂] [BorelSpace G₂]
    {d : ℕ} (F : FaithfulGaugeCarrier G₁ d)
    (L : IsCompactConnectedSimpleLieGroup G₂)
    (hd : d = L.repDim)
    (h_eq : F.lieAlg = hd ▸ lieTangent (carrierRange L) (isClosed_carrierRange L)) :
    F.c_R = killingRatio L := by
  subst hd
  have hne_bot : F.lieAlg ≠ ⊥ := by
    intro hbot
    have hdim := F.hLie_dim
    rw [hbot, finrank_bot] at hdim
    omega
  obtain ⟨X₀, hX₀_mem, hX₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  let Φ : F.lieAlg ≃ₗ[ℝ] lieTangent (carrierRange L) (isClosed_carrierRange L) :=
    LinearEquiv.ofEq F.lieAlg (lieTangent (carrierRange L) (isClosed_carrierRange L)) h_eq
  have hmatch := killingMatched_frobNorm_sq_eq F L Φ (fun _ _ ↦ rfl) ⟨X₀, hX₀_mem⟩
  change F.c_R * frobNorm X₀ ^ 2 = killingRatio L * frobNorm X₀ ^ 2 at hmatch
  have hfn_ne : frobNorm X₀ ≠ 0 := fun h0 ↦ hX₀_ne (frobNorm_eq_zero.mp h0)
  have hsq_ne : frobNorm X₀ ^ 2 ≠ 0 := pow_ne_zero 2 hfn_ne
  exact mul_right_cancel₀ hsq_ne hmatch

/-- **`QCUv1b` (`so3_killingRatio_eq_one_and_amplitudeRatio_eq_32_div_3` — zero open hypotheses):**
    Evaluates `killingRatio so3IsCompactConnectedSimpleLieGroup = 1`,
    `(sunFaithfulGaugeCarrier 2 le_rfl).c_R = 4`, and
    `killingAmplitudeRatio (sunFaithfulGaugeCarrier 2 le_rfl)
      so3IsCompactConnectedSimpleLieGroup = 32 / 3 ≠ 1`, refuting naive `ρ = 1`
    `canonicalCubeScale` correlator matching on `SU(2) → SO(3)`. -/
theorem so3_killingRatio_eq_one_and_amplitudeRatio_eq_32_div_3 :
    killingRatio so3IsCompactConnectedSimpleLieGroup = 1 ∧
    (sunFaithfulGaugeCarrier 2 le_rfl).c_R = 4 ∧
    killingAmplitudeRatio (sunFaithfulGaugeCarrier 2 le_rfl)
      so3IsCompactConnectedSimpleLieGroup = 32 / 3 ∧
    (32 / 3 : ℝ) ≠ 1 := by
  -- 1. `killingRatio so3IsCompactConnectedSimpleLieGroup = 1` via `sonFaithfulGaugeCarrier 3`
  let F₃ := sonFaithfulGaugeCarrier 3 (by decide)
  let L₃ := so3IsCompactConnectedSimpleLieGroup
  have hlie₃ : F₃.lieAlg = lieTangent (carrierRange L₃) (isClosed_carrierRange L₃) := by
    ext X
    constructor
    · intro hX
      refine ⟨F₃.hLie_skew X hX, fun t ↦ ?_⟩
      obtain ⟨g, hg⟩ := F₃.hLie_exp X hX t
      exact ⟨g, Subtype.ext hg⟩
    · rintro ⟨hX_sk, hX_exp⟩
      refine F₃.hLie_maximal X hX_sk fun t ↦ ?_
      obtain ⟨g, hg⟩ := hX_exp t
      exact ⟨g, congrArg Subtype.val hg⟩
  have hkr_so3 : killingRatio so3IsCompactConnectedSimpleLieGroup = 1 := by
    have hcR3 : F₃.c_R = killingRatio L₃ :=
      c_R_eq_killingRatio_of_lieAlg_eq F₃ L₃ rfl hlie₃
    have hval3 : F₃.c_R = (3 : ℝ) - 2 := rfl
    linarith
  -- 2. `(sunFaithfulGaugeCarrier 2 le_rfl).c_R = 4` via `su2IsCompactConnectedSimpleLieGroup`
  let F₂ := sunFaithfulGaugeCarrier 2 le_rfl
  let L₂ := su2IsCompactConnectedSimpleLieGroup
  have hrange₂ : carrierRange (sunIsCompactConnectedSimpleLieGroup 2 le_rfl) =
      carrierRange L₂ := by
    ext u
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨⟨g.1, g.2⟩, rfl⟩
    · rintro ⟨g, rfl⟩
      exact ⟨⟨g.1, g.2⟩, rfl⟩
  have hlie₂ : F₂.lieAlg = lieTangent (carrierRange L₂) (isClosed_carrierRange L₂) := by
    change lieTangent (carrierRange (sunIsCompactConnectedSimpleLieGroup 2 le_rfl))
        (isClosed_carrierRange (sunIsCompactConnectedSimpleLieGroup 2 le_rfl)) =
      lieTangent (carrierRange L₂) (isClosed_carrierRange L₂)
    ext X
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun t ↦ hrange₂ ▸ h2 t⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun t ↦ hrange₂.symm ▸ h2 t⟩
  have hcR_su2 : (sunFaithfulGaugeCarrier 2 le_rfl).c_R = 4 := by
    have hcR2 : F₂.c_R = killingRatio L₂ :=
      c_R_eq_killingRatio_of_lieAlg_eq F₂ L₂ rfl hlie₂
    exact hcR2.trans killingRatio_su2_eq_kappaFund.1
  -- 3. `killingAmplitudeRatio = 32 / 3 ≠ 1`
  have hamp : killingAmplitudeRatio (sunFaithfulGaugeCarrier 2 le_rfl)
      so3IsCompactConnectedSimpleLieGroup = 32 / 3 := by
    unfold killingAmplitudeRatio
    have hrep3 : (so3IsCompactConnectedSimpleLieGroup.repDim : ℝ) = 3 := rfl
    rw [hcR_su2, hrep3, hkr_so3]
    norm_num
  exact ⟨hkr_so3, hcR_su2, hamp, by norm_num⟩

private lemma siteCorr_smul_field
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β a ρ : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (ψ : Site4D N → (Link4D N → G) → ℝ) (k : ℕ) (y : SpacetimeN k) :
    siteCorr s β N a (fun x U ↦ ρ * ψ x U) k y = ρ ^ k * siteCorr s β N a ψ k y := by
  unfold siteCorr siteCorrSites
  have hprod : (fun U : Link4D N → G ↦
        ∏ i : Fin k, (ρ * ψ (idxSite N (cellIdx a k y i)) U)) =
      fun U ↦ ρ ^ k * ∏ i : Fin k, ψ (idxSite N (cellIdx a k y i)) U := by
    funext U
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hprod, Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β N (ρ ^ k)]

private lemma latticeSchwinger_smul_field
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β a ρ : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (ψ : Site4D N → (Link4D N → G) → ℝ) (k : ℕ) (F : SchwartzMap (SpacetimeN k) ℂ) :
    latticeSchwinger s β N a (fun x U ↦ ρ * ψ x U) k F =
      ((ρ : ℂ) ^ k) * latticeSchwinger s β N a ψ k F := by
  rw [latticeSchwinger_apply_siteCorr, latticeSchwinger_apply_siteCorr, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [siteCorr_smul_field]
  push_cast
  ring

/-- **`QCUv1c` (`cover_uv_bounds_of_rescaled_Z_sc` — zero open hypotheses on the lattice measure):**
    Proves exact degree-`k` homogeneity of `siteCorr` and `latticeSchwinger`, exact degree-`4`
    homogeneity of `ursellCumulant4`, and automatic preservation of `hdecay_sc`, `hv_floor_sc`,
    `hoffB_sc`, `hrot_sc`, and `hUrsell4_lb_sc` under `Z_sc' m := ρ * Z_sc m` for any `0 < ρ`. -/
theorem cover_uv_bounds_of_rescaled_Z_sc
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (a_lat β_sc Z_sc : ℕ → ℝ) (K : ℕ → ℕ)
    {ρ : ℝ} (hρ : 0 < ρ) :
    let Z_sc' : ℕ → ℝ := fun m ↦ ρ * Z_sc m
    (∀ (m k : ℕ) (y : SpacetimeN k),
      siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (N_lat m)) (a_lat m)
        (faithfulRescaledCubeField F_sc (Z_sc' m) (β_sc m) (cube4 (N_lat m))) k y =
      ρ ^ k * siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (N_lat m)) (a_lat m)
        (faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m) (cube4 (N_lat m))) k y) ∧
    (∀ (m k : ℕ) (F_s : SchwartzMap (SpacetimeN k) ℂ),
      latticeSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 (N_lat m)) (a_lat m)
        (faithfulRescaledCubeField F_sc (Z_sc' m) (β_sc m) (cube4 (N_lat m))) k F_s =
      ((ρ : ℂ) ^ k) * latticeSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 (N_lat m)) (a_lat m)
        (faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m) (cube4 (N_lat m))) k F_s) ∧
    (∀ (m : ℕ) (T : SeparatedTestQuadruple4D),
      ursellCumulant4 (faithfulRescaledCubeFam F_sc N_lat a_lat β_sc Z_sc' m) T =
        ((ρ : ℂ) ^ 4) *
          ursellCumulant4 (faithfulRescaledCubeFam F_sc N_lat a_lat β_sc Z_sc m) T) ∧
    ((∀ p : ℕ, Tendsto
        (fun m : ℕ ↦ (17 / 20 : ℝ) ^ (2 ^ K m) * (1 + |Z_sc m|) ^ p) atTop (𝓝 0)) →
      ∀ p : ℕ, Tendsto
        (fun m : ℕ ↦ (17 / 20 : ℝ) ^ (2 ^ K m) * (1 + |Z_sc' m|) ^ p) atTop (𝓝 0)) ∧
    (∀ (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
      (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
      (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0) {v₀ : ℝ},
      0 < v₀ →
      (∀ᶠ m : ℕ in atTop,
        v₀ ≤ (Z_sc m) ^ 2 *
          latVar F_sc.wilsonPlaq (β_sc m) (cube4 (N_lat m)) (a_lat m)
            (plaqCubeCellField F_sc.wilsonPlaq) R hR t₀ ht₀ f hf_bdd hf_pos) →
      0 < ρ ^ 2 * v₀ ∧
      ∀ᶠ m : ℕ in atTop,
        ρ ^ 2 * v₀ ≤ (Z_sc' m) ^ 2 *
          latVar F_sc.wilsonPlaq (β_sc m) (cube4 (N_lat m)) (a_lat m)
            (plaqCubeCellField F_sc.wilsonPlaq) R hR t₀ ht₀ f hf_bdd hf_pos) ∧
    (∀ {C₀_sc : ℝ}, 1 ≤ C₀_sc →
      (∀ (k : ℕ) {δ : ℝ}, 0 < δ →
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
          y ∈ ballN k ((N_lat m : ℝ) * a_lat m / 4) →
          |siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (N_lat m)) (a_lat m)
            (faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m) (cube4 (N_lat m))) k y| ≤
            C₀_sc ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) →
      1 ≤ max 1 ρ * C₀_sc ∧
      ∀ (k : ℕ) {δ : ℝ}, 0 < δ →
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
          y ∈ ballN k ((N_lat m : ℝ) * a_lat m / 4) →
          |siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (N_lat m)) (a_lat m)
            (faithfulRescaledCubeField F_sc (Z_sc' m) (β_sc m) (cube4 (N_lat m))) k y| ≤
            (max 1 ρ * C₀_sc) ^ k * (Nat.factorial k : ℝ) ^ 2 *
              (1 + δ ^ (-(4 * (k : ℤ) + 3)))) ∧
    ((∀ (k : ℕ) (F_s : OffDiagSchwartzSubmodule k),
        Tendsto (fun m : ℕ ↦
          latticeSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 (N_lat m)) (a_lat m)
              (faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m) (cube4 (N_lat m))) k
              (schwartzO4N k (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F_s.1) -
            latticeSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 (N_lat m)) (a_lat m)
              (faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m) (cube4 (N_lat m))) k F_s.1)
          atTop (𝓝 0)) →
      ∀ (k : ℕ) (F_s : OffDiagSchwartzSubmodule k),
        Tendsto (fun m : ℕ ↦
          latticeSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 (N_lat m)) (a_lat m)
              (faithfulRescaledCubeField F_sc (Z_sc' m) (β_sc m) (cube4 (N_lat m))) k
              (schwartzO4N k (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F_s.1) -
            latticeSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 (N_lat m)) (a_lat m)
              (faithfulRescaledCubeField F_sc (Z_sc' m) (β_sc m) (cube4 (N_lat m))) k F_s.1)
          atTop (𝓝 0)) ∧
    (∀ (T₀ : SeparatedTestQuadruple4D) {δ4 : ℝ}, 0 < δ4 →
      (∀ᶠ m : ℕ in atTop,
        δ4 ≤ ‖ursellCumulant4 (faithfulRescaledCubeFam F_sc N_lat a_lat β_sc Z_sc m) T₀‖) →
      0 < ρ ^ 4 * δ4 ∧
      ∀ᶠ m : ℕ in atTop,
        ρ ^ 4 * δ4 ≤
          ‖ursellCumulant4 (faithfulRescaledCubeFam F_sc N_lat a_lat β_sc Z_sc' m) T₀‖) := by
  intro Z_sc'
  have hfield : ∀ m : ℕ,
      faithfulRescaledCubeField F_sc (Z_sc' m) (β_sc m) (cube4 (N_lat m)) =
      fun x U ↦ ρ * faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m) (cube4 (N_lat m)) x U := by
    intro m
    funext x U
    dsimp only [Z_sc', faithfulRescaledCubeField, aff]
    ring
  have hcorr : ∀ (m k : ℕ) (y : SpacetimeN k),
      siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (N_lat m)) (a_lat m)
        (faithfulRescaledCubeField F_sc (Z_sc' m) (β_sc m) (cube4 (N_lat m))) k y =
      ρ ^ k * siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (N_lat m)) (a_lat m)
        (faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m) (cube4 (N_lat m))) k y := by
    intro m k y
    rw [hfield m]
    exact siteCorr_smul_field F_sc.wilsonPlaq (β_sc m) (a_lat m) ρ (cube4 (N_lat m)) _ k y
  have hschw : ∀ (m k : ℕ) (F_s : SchwartzMap (SpacetimeN k) ℂ),
      latticeSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 (N_lat m)) (a_lat m)
        (faithfulRescaledCubeField F_sc (Z_sc' m) (β_sc m) (cube4 (N_lat m))) k F_s =
      ((ρ : ℂ) ^ k) * latticeSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 (N_lat m)) (a_lat m)
        (faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m) (cube4 (N_lat m))) k F_s := by
    intro m k F_s
    rw [hfield m]
    exact latticeSchwinger_smul_field F_sc.wilsonPlaq (β_sc m) (a_lat m) ρ (cube4 (N_lat m))
      _ k F_s
  have hurs : ∀ (m : ℕ) (T : SeparatedTestQuadruple4D),
      ursellCumulant4 (faithfulRescaledCubeFam F_sc N_lat a_lat β_sc Z_sc' m) T =
        ((ρ : ℂ) ^ 4) *
          ursellCumulant4 (faithfulRescaledCubeFam F_sc N_lat a_lat β_sc Z_sc m) T := by
    intro m T
    unfold ursellCumulant4 faithfulRescaledCubeFam
    simp only [latS_apply, hschw m]
    dsimp only [ursellPoly4]
    ring
  refine ⟨hcorr, hschw, hurs, ?_, ?_, ?_, ?_, ?_⟩
  · -- `hdecay_sc`
    intro hdecay p
    let M_ρ : ℝ := max 1 ρ
    have hMρ_ge1 : 1 ≤ M_ρ := le_max_left 1 ρ
    have hMρ_geρ : ρ ≤ M_ρ := le_max_right 1 ρ
    have hdom_zero : Tendsto
        (fun m : ℕ ↦ M_ρ ^ p * ((17 / 20 : ℝ) ^ (2 ^ K m) * (1 + |Z_sc m|) ^ p))
        atTop (𝓝 0) := by
      have hm := (hdecay p).const_mul (M_ρ ^ p)
      rwa [mul_zero] at hm
    refine squeeze_zero (fun m ↦ by positivity) (fun m ↦ ?_) hdom_zero
    have h1 : 1 + |Z_sc' m| ≤ M_ρ * (1 + |Z_sc m|) := by
      dsimp only [Z_sc']
      rw [abs_mul, abs_of_pos hρ]
      have hmul : ρ * |Z_sc m| ≤ M_ρ * |Z_sc m| :=
        mul_le_mul_of_nonneg_right hMρ_geρ (abs_nonneg _)
      linarith
    have hpow : (1 + |Z_sc' m|) ^ p ≤ (M_ρ * (1 + |Z_sc m|)) ^ p :=
      pow_le_pow_left₀ (by positivity) h1 p
    rw [mul_pow] at hpow
    calc (17 / 20 : ℝ) ^ (2 ^ K m) * (1 + |Z_sc' m|) ^ p
        ≤ (17 / 20 : ℝ) ^ (2 ^ K m) * (M_ρ ^ p * (1 + |Z_sc m|) ^ p) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = M_ρ ^ p * ((17 / 20 : ℝ) ^ (2 ^ K m) * (1 + |Z_sc m|) ^ p) := by ring
  · -- `hv_floor_sc`
    intro R hR t₀ ht₀ f hf_bdd hf_pos v₀ hv₀ hv_floor
    refine ⟨mul_pos (sq_pos_of_pos hρ) hv₀, hv_floor.mono fun m hm ↦ ?_⟩
    dsimp only [Z_sc']
    rw [mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left hm (sq_nonneg ρ)
  · -- `hoffB_sc`
    intro C₀_sc hC₀ hoffB
    have hmax1 : 1 ≤ max 1 ρ := le_max_left 1 ρ
    have hC₀' : 1 ≤ max 1 ρ * C₀_sc := by nlinarith
    refine ⟨hC₀', fun k {δ} hδ ↦ (hoffB k hδ).mono fun m hm y hy_sh hy_bl ↦ ?_⟩
    rw [hcorr m k y, abs_mul, abs_of_pos (pow_pos hρ k)]
    have hρ_le : ρ ^ k ≤ (max 1 ρ) ^ k :=
      pow_le_pow_left₀ hρ.le (le_max_right 1 ρ) k
    have hsc := hm y hy_sh hy_bl
    calc ρ ^ k * |siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (N_lat m)) (a_lat m)
            (faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m) (cube4 (N_lat m))) k y|
        ≤ (max 1 ρ) ^ k *
            (C₀_sc ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) :=
          mul_le_mul hρ_le hsc (abs_nonneg _) (by positivity)
      _ = (max 1 ρ * C₀_sc) ^ k * (Nat.factorial k : ℝ) ^ 2 *
            (1 + δ ^ (-(4 * (k : ℤ) + 3))) := by rw [mul_pow]; ring
  · -- `hrot_sc`
    intro hrot k F_s
    have hm := (hrot k F_s).const_mul ((ρ : ℂ) ^ k)
    rw [mul_zero] at hm
    refine hm.congr fun m ↦ ?_
    rw [hschw m k _, hschw m k _, mul_sub]
  · -- `hUrsell4_lb_sc`
    intro T₀ δ4 hδ4 hUrs
    refine ⟨mul_pos (pow_pos hρ 4) hδ4, hUrs.mono fun m hm ↦ ?_⟩
    rw [hurs m T₀, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
    exact mul_le_mul_of_nonneg_left hm (pow_nonneg hρ.le 4)

end KillingAmplitudeRatioAndScaleHomogeneity

/-!
## Section 2 (`QCUv2`): Single-Plaquette `sheetTamedCoverPlaq` Gibbs Identity & Periodic-Ball
Twist Locality
-/

section SheetTamedCoverPlaqAndBallLocality

/-- Effective single-plaquette action density on `G_sc` whose standard Wilson Gibbs measure at
    `0 < β` equals the `f = 0` antipodal twist sector `antipodalTwistExpect ... 0` identically. -/
def sheetTamedCoverPlaq
    {G_sc G : Type*} [Group G_sc] [TopologicalSpace G_sc] [Group G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (π_G : G_sc →* G) [Fintype π_G.ker]
    (s : G → ℝ) (β α : ℝ) (u : G_sc) : ℝ :=
  s (π_G u) + β⁻¹ * Real.log (sheetWeight F_sc π_G α u)

private lemma sheetWeight_pos_and_le_one
    {G_sc G : Type*} [Group G_sc] [TopologicalSpace G_sc] [Group G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (π_G : G_sc →* G) [Fintype π_G.ker] (α : ℝ) (u : G_sc) :
    0 < sheetWeight F_sc π_G α u ∧ sheetWeight F_sc π_G α u ≤ 1 := by
  have hden_pos : 0 < ∑ z : π_G.ker, Real.exp (α * F_sc.wilsonPlaq (z.1⁻¹ * u)) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨1, Finset.mem_univ 1⟩
  have h1_le : Real.exp (α * F_sc.wilsonPlaq u) ≤
      ∑ z : π_G.ker, Real.exp (α * F_sc.wilsonPlaq (z.1⁻¹ * u)) := by
    have h := Finset.single_le_sum
      (f := fun z : π_G.ker ↦ Real.exp (α * F_sc.wilsonPlaq (z.1⁻¹ * u)))
      (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ (1 : π_G.ker))
    simpa using h
  exact ⟨div_pos (Real.exp_pos _) hden_pos, (div_le_one hden_pos).mpr h1_le⟩

private lemma continuous_sheetWeight
    {G_sc G : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [Group G] {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (π_G : G_sc →* G) [Fintype π_G.ker] (α : ℝ) :
    Continuous (sheetWeight F_sc π_G α) := by
  have hcont_F : Continuous F_sc.wilsonPlaq := (faithful_wilsonPlaq_laws F_sc).2.1
  have hnum : Continuous (fun u : G_sc ↦ Real.exp (α * F_sc.wilsonPlaq u)) :=
    Real.continuous_exp.comp (continuous_const.mul hcont_F)
  have hden : Continuous (fun u : G_sc ↦
      ∑ z : π_G.ker, Real.exp (α * F_sc.wilsonPlaq (z.1⁻¹ * u))) :=
    continuous_finsetSum Finset.univ fun z _ ↦
      Real.continuous_exp.comp
        (continuous_const.mul (hcont_F.comp (continuous_const.mul continuous_id)))
  exact hnum.div hden fun u ↦
    (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨(1 : π_G.ker), Finset.mem_univ 1⟩).ne'

private lemma exp_beta_sheetTamedCoverPlaq
    {G_sc G : Type*} [Group G_sc] [TopologicalSpace G_sc] [Group G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (π_G : G_sc →* G) [Fintype π_G.ker]
    (s : G → ℝ) {β : ℝ} (hβ : 0 < β) (α : ℝ) (u : G_sc) :
    Real.exp (β * sheetTamedCoverPlaq F_sc π_G s β α u) =
      Real.exp (β * s (π_G u)) * sheetWeight F_sc π_G α u := by
  have hsw_pos := (sheetWeight_pos_and_le_one F_sc π_G α u).1
  unfold sheetTamedCoverPlaq
  rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hβ.ne', one_mul, Real.exp_add, Real.exp_log hsw_pos]

/-- **`QCUv2a-1` (`antipodalTwistExpect_zero_eq_ymExpect4D_sheetTamed` — zero open hypotheses):**
    For every `0 < β`, the `f = 0` antipodal twist sector expectation
    `antipodalTwistExpect F_sc π_G hcent s β α n 0 Φ` equals the standard single-plaquette Wilson
    expectation `ymExpect4D G_sc (sheetTamedCoverPlaq F_sc π_G s β α) β (cube4 (2 * n)) Φ`
    **identically** (and `antipodalTwistIntegral ... 0 (fun _ ↦ 1)` equals `wilsonPartition4D`). -/
theorem antipodalTwistExpect_zero_eq_ymExpect4D_sheetTamed
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc] [Group G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (π_G : G_sc →* G) (hcent : π_G.ker ≤ Subgroup.center G_sc) [Fintype π_G.ker]
    (s : G → ℝ) {β : ℝ} (hβ : 0 < β) (α : ℝ) (n : ℕ) [NeZero n]
    (Φ : (Link4D (cube4 (2 * n)) → G_sc) → ℝ) :
    antipodalTwistIntegral F_sc π_G hcent s β α n 0 (fun _ ↦ 1) =
      wilsonPartition4D G_sc (sheetTamedCoverPlaq F_sc π_G s β α) β (cube4 (2 * n)) ∧
    antipodalTwistExpect F_sc π_G hcent s β α n 0 Φ =
      ymExpect4D G_sc (sheetTamedCoverPlaq F_sc π_G s β α) β (cube4 (2 * n)) Φ := by
  have hboltz : ∀ U : Link4D (cube4 (2 * n)) → G_sc,
      wilsonBoltzmann4D (s ∘ π_G) β U *
        (∏ p : Plaquette4D (cube4 (2 * n)),
          sheetWeight F_sc π_G α
            ((antipodalTwistCochain n π_G hcent 0 p).1⁻¹ * plaquetteHolonomy4D U p)) =
      wilsonBoltzmann4D (sheetTamedCoverPlaq F_sc π_G s β α) β U := by
    intro U
    have h0 : ∀ p : Plaquette4D (cube4 (2 * n)),
        (antipodalTwistCochain n π_G hcent 0 p).1⁻¹ * plaquetteHolonomy4D U p =
          plaquetteHolonomy4D U p := by
      intro p
      rw [(antipodalTwistCochain_closed_and_local_one n π_G hcent 0).2.1 p]
      simp
    simp_rw [h0]
    unfold wilsonBoltzmann4D wilsonAction4D sheetTamedCoverPlaq
    have hsum_eq : β * (∑ p : Plaquette4D (cube4 (2 * n)),
          (s (π_G (plaquetteHolonomy4D U p)) +
            β⁻¹ * Real.log (sheetWeight F_sc π_G α (plaquetteHolonomy4D U p)))) =
        β * (∑ p : Plaquette4D (cube4 (2 * n)), (s ∘ π_G) (plaquetteHolonomy4D U p)) +
          ∑ p : Plaquette4D (cube4 (2 * n)),
            Real.log (sheetWeight F_sc π_G α (plaquetteHolonomy4D U p)) := by
      rw [Finset.sum_add_distrib, mul_add, ← Finset.mul_sum, ← mul_assoc,
        mul_inv_cancel₀ hβ.ne', one_mul]
      rfl
    rw [hsum_eq, Real.exp_add, Real.exp_sum]
    congr 1
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    exact (Real.exp_log (sheetWeight_pos_and_le_one F_sc π_G α (plaquetteHolonomy4D U p)).1).symm
  have hint : ∀ Ψ : (Link4D (cube4 (2 * n)) → G_sc) → ℝ,
      antipodalTwistIntegral F_sc π_G hcent s β α n 0 Ψ =
        ∫ U : Link4D (cube4 (2 * n)) → G_sc,
          wilsonBoltzmann4D (sheetTamedCoverPlaq F_sc π_G s β α) β U * Ψ U
          ∂(linkHaar4D G_sc (cube4 (2 * n))) := by
    intro Ψ
    unfold antipodalTwistIntegral
    exact integral_congr_ae (Filter.Eventually.of_forall fun U ↦ by dsimp only; rw [hboltz U])
  have hpart : antipodalTwistIntegral F_sc π_G hcent s β α n 0 (fun _ ↦ 1) =
      wilsonPartition4D G_sc (sheetTamedCoverPlaq F_sc π_G s β α) β (cube4 (2 * n)) := by
    rw [hint]
    unfold wilsonPartition4D
    exact integral_congr_ae (Filter.Eventually.of_forall fun U ↦ mul_one _)
  refine ⟨hpart, ?_⟩
  unfold antipodalTwistExpect ymExpect4D
  rw [hint Φ, hpart]

/-- **`QCUv2a-2` (`sheetTamedCoverPlaq_laws` — zero open hypotheses):**
    Establishes continuity, `G_sc`-conjugation invariance, inversion invariance, global small-field
    exponential agreement `0 ≤ s (π_G u) - sheetTamedCoverPlaq ... u ≤ β⁻¹ * |Z'| * exp(-α δ_Z / 2)`
    for ALL `0 < β` and `0 ≤ α` (making `Δβ = 0` to all loop orders when `α = c_α * β`), and strict
    center-sheet penalty `≤ s 1 - (α / β) * δ_Z` on every nontrivial `z ∈ π_G.ker \ {1}`. -/
theorem sheetTamedCoverPlaq_laws
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (π_G : G_sc →* G) (hcent : π_G.ker ≤ Subgroup.center G_sc) [Fintype π_G.ker]
    {s : G → ℝ} (hs_cont : Continuous (s ∘ π_G))
    (hs_conj : ∀ g h : G, s (h * g * h⁻¹) = s g)
    (hs_inv : ∀ g : G, s g⁻¹ = s g) :
    (∀ (β α : ℝ), Continuous (sheetTamedCoverPlaq F_sc π_G s β α)) ∧
    (∀ (β α : ℝ) (u h : G_sc),
      sheetTamedCoverPlaq F_sc π_G s β α (h * u * h⁻¹) =
        sheetTamedCoverPlaq F_sc π_G s β α u) ∧
    (∀ (β α : ℝ) (u : G_sc),
      sheetTamedCoverPlaq F_sc π_G s β α u⁻¹ = sheetTamedCoverPlaq F_sc π_G s β α u) ∧
    ∃ δ_Z : ℝ, 0 < δ_Z ∧
      (∀ {β α : ℝ}, 0 < β → 0 ≤ α → ∀ u : G_sc,
        (d_sc : ℝ) - F_sc.wilsonPlaq u ≤ δ_Z / 4 →
        0 ≤ s (π_G u) - sheetTamedCoverPlaq F_sc π_G s β α u ∧
        s (π_G u) - sheetTamedCoverPlaq F_sc π_G s β α u ≤
          β⁻¹ * (Fintype.card π_G.ker : ℝ) * Real.exp (-(α * (δ_Z / 2)))) ∧
      (∀ {β α : ℝ}, 0 < β → 0 ≤ α → ∀ z : π_G.ker, z ≠ 1 →
        sheetTamedCoverPlaq F_sc π_G s β α z.1 ≤ s 1 - (α / β) * δ_Z) := by
  have hlaws := faithful_wilsonPlaq_laws F_sc
  have hcont_F : Continuous F_sc.wilsonPlaq := hlaws.2.1
  have hconj_F := hlaws.2.2.1
  have hinv_F := hlaws.2.2.2.1
  have hone_F := hlaws.2.2.2.2.1
  have habs_F := hlaws.2.2.2.2.2.1
  have hiff_F := hlaws.2.2.2.2.2.2.2
  -- 1. Continuity
  have hcont : ∀ (β α : ℝ), Continuous (sheetTamedCoverPlaq F_sc π_G s β α) := fun β α ↦ by
    unfold sheetTamedCoverPlaq
    have hlog_c : Continuous (fun u : G_sc ↦ Real.log (sheetWeight F_sc π_G α u)) :=
      Real.continuousOn_log.comp_continuous (continuous_sheetWeight F_sc π_G α)
        fun u ↦ (sheetWeight_pos_and_le_one F_sc π_G α u).1.ne'
    exact hs_cont.add (continuous_const.mul hlog_c)
  -- 2. Conjugation invariance
  have hconj : ∀ (β α : ℝ) (u h : G_sc),
      sheetTamedCoverPlaq F_sc π_G s β α (h * u * h⁻¹) =
        sheetTamedCoverPlaq F_sc π_G s β α u := fun β α u h ↦ by
    unfold sheetTamedCoverPlaq sheetWeight
    have hs_eq : s (π_G (h * u * h⁻¹)) = s (π_G u) := by
      rw [map_mul, map_mul, map_inv]
      exact hs_conj (π_G u) (π_G h)
    have hden_eq : (∑ z : π_G.ker, Real.exp (α * F_sc.wilsonPlaq (z.1⁻¹ * (h * u * h⁻¹)))) =
        ∑ z : π_G.ker, Real.exp (α * F_sc.wilsonPlaq (z.1⁻¹ * u)) := by
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      have hc : z.1⁻¹ * (h * u * h⁻¹) = h * (z.1⁻¹ * u) * h⁻¹ := by
        have hz := Subgroup.mem_center_iff.mp
          (Subgroup.inv_mem (Subgroup.center G_sc) (hcent z.2)) h
        calc z.1⁻¹ * (h * u * h⁻¹)
            = (z.1⁻¹ * h) * u * h⁻¹ := by group
          _ = (h * z.1⁻¹) * u * h⁻¹ := by rw [hz.symm]
          _ = h * (z.1⁻¹ * u) * h⁻¹ := by group
      rw [hc, hconj_F h (z.1⁻¹ * u)]
    rw [hs_eq, hconj_F h u, hden_eq]
  -- 3. Inversion invariance
  have hinv : ∀ (β α : ℝ) (u : G_sc),
      sheetTamedCoverPlaq F_sc π_G s β α u⁻¹ =
        sheetTamedCoverPlaq F_sc π_G s β α u := fun β α u ↦ by
    unfold sheetTamedCoverPlaq sheetWeight
    have hs_eq : s (π_G u⁻¹) = s (π_G u) := by rw [map_inv]; exact hs_inv (π_G u)
    have hden_eq : (∑ z : π_G.ker, Real.exp (α * F_sc.wilsonPlaq (z.1⁻¹ * u⁻¹))) =
        ∑ z : π_G.ker, Real.exp (α * F_sc.wilsonPlaq (z.1⁻¹ * u)) := by
      have hterm : ∀ z : π_G.ker,
          Real.exp (α * F_sc.wilsonPlaq (z.1⁻¹ * u⁻¹)) =
            Real.exp (α * F_sc.wilsonPlaq ((z⁻¹).1⁻¹ * u)) := fun z ↦ by
        have hc : z.1⁻¹ * u⁻¹ = ((z⁻¹).1⁻¹ * u)⁻¹ := by
          rw [Subgroup.coe_inv, inv_inv, _root_.mul_inv_rev]
          exact (Subgroup.mem_center_iff.mp
            (Subgroup.inv_mem (Subgroup.center G_sc) (hcent z.2)) u⁻¹).symm
        rw [hc, hinv_F]
      simp_rw [hterm]
      exact Fintype.sum_equiv (Equiv.inv π_G.ker)
        (fun z ↦ Real.exp (α * F_sc.wilsonPlaq ((z⁻¹).1⁻¹ * u)))
        (fun z ↦ Real.exp (α * F_sc.wilsonPlaq (z.1⁻¹ * u)))
        (fun _ ↦ rfl)
    rw [hs_eq, hinv_F u, hden_eq]
  -- 4. Two-sheet compactness gap δ_Z > 0
  classical
  let K_ker : Finset π_G.ker := Finset.univ.erase 1
  let defSc : G_sc → ℝ := fun u ↦ (d_sc : ℝ) - F_sc.wilsonPlaq u
  have hdef_cont : Continuous defSc := continuous_const.sub hcont_F
  have hdef_nn : ∀ u : G_sc, 0 ≤ defSc u := fun u ↦ by
    have hle : F_sc.wilsonPlaq u ≤ (d_sc : ℝ) := (le_abs_self _).trans (habs_F u)
    dsimp only [defSc]
    linarith
  have hex_gap : ∃ δ_Z : ℝ, 0 < δ_Z ∧
      ∀ (u : G_sc) (z : π_G.ker), z ≠ 1 → δ_Z ≤ defSc u + defSc (z.1⁻¹ * u) := by
    by_cases hKne : K_ker.Nonempty
    · have hex_z : ∀ z ∈ K_ker, ∃ δ_z : ℝ, 0 < δ_z ∧
          ∀ u : G_sc, δ_z ≤ defSc u + defSc (z.1⁻¹ * u) := by
        intro z hz
        have hz_ne1 : z ≠ 1 := (Finset.mem_erase.mp hz).1
        let gz : G_sc → ℝ := fun u ↦ defSc u + defSc (z.1⁻¹ * u)
        have hgz_cont : Continuous gz :=
          hdef_cont.add (hdef_cont.comp (continuous_const.mul continuous_id))
        obtain ⟨u₀, _, hu₀_min⟩ :=
          isCompact_univ.exists_isMinOn ⟨(1 : G_sc), Set.mem_univ 1⟩ hgz_cont.continuousOn
        have hgz_pos : 0 < gz u₀ := by
          by_contra hle
          have h1_nn := hdef_nn u₀
          have h2_nn := hdef_nn (z.1⁻¹ * u₀)
          have h1_eq : defSc u₀ = 0 := by dsimp only [gz] at hle; linarith
          have h2_eq : defSc (z.1⁻¹ * u₀) = 0 := by dsimp only [gz] at hle; linarith
          have hu₀_1 : u₀ = 1 :=
            (hiff_F u₀).mp (by dsimp only [defSc] at h1_eq; linarith)
          have hzu₀_1 : z.1⁻¹ * u₀ = 1 :=
            (hiff_F (z.1⁻¹ * u₀)).mp (by dsimp only [defSc] at h2_eq; linarith)
          rw [hu₀_1, mul_one, inv_eq_one] at hzu₀_1
          exact hz_ne1 (Subtype.ext hzu₀_1)
        exact ⟨gz u₀, hgz_pos, fun u ↦ isMinOn_iff.mp hu₀_min u (Set.mem_univ u)⟩
      choose δ_fn hδ_fn using hex_z
      let δ_Z : ℝ := K_ker.inf' hKne (fun z ↦ if hz : z ∈ K_ker then δ_fn z hz else 1)
      have hδZ_pos : 0 < δ_Z := by
        rw [Finset.lt_inf'_iff]
        intro z hz
        simp only [hz, ↓reduceDIte]
        exact (hδ_fn z hz).1
      refine ⟨δ_Z, hδZ_pos, fun u z hz_ne ↦ ?_⟩
      have hzK : z ∈ K_ker := Finset.mem_erase.mpr ⟨hz_ne, Finset.mem_univ z⟩
      have hmin_le : δ_Z ≤ δ_fn z hzK := by
        have h := Finset.inf'_le (f := fun w ↦ if hw : w ∈ K_ker then δ_fn w hw else 1) hzK
        simpa [hzK] using h
      exact hmin_le.trans ((hδ_fn z hzK).2 u)
    · rw [Finset.not_nonempty_iff_eq_empty] at hKne
      refine ⟨1, one_pos, fun _ z hz_ne ↦ ?_⟩
      have hzK : z ∈ K_ker := Finset.mem_erase.mpr ⟨hz_ne, Finset.mem_univ z⟩
      rw [hKne] at hzK
      exact (Finset.notMem_empty z hzK).elim
  obtain ⟨δ_Z, hδ_Z, hgap⟩ := hex_gap
  refine ⟨hcont, hconj, hinv, δ_Z, hδ_Z, ?_, ?_⟩
  · -- Small-field agreement: `0 ≤ s (π_G u) - sheetTamedCoverPlaq ≤ β⁻¹ * |Z'| * exp(-α δ_Z / 2)`
    intro β α hβ hα u hu_sm
    have hsw := sheetWeight_pos_and_le_one F_sc π_G α u
    have hdiff_eq : s (π_G u) - sheetTamedCoverPlaq F_sc π_G s β α u =
        β⁻¹ * (-Real.log (sheetWeight F_sc π_G α u)) := by
      unfold sheetTamedCoverPlaq
      ring
    rw [hdiff_eq]
    have hlog_np : Real.log (sheetWeight F_sc π_G α u) ≤ 0 :=
      Real.log_nonpos hsw.1.le hsw.2
    have hnn : 0 ≤ β⁻¹ * (-Real.log (sheetWeight F_sc π_G α u)) :=
      mul_nonneg (inv_pos.mpr hβ).le (neg_nonneg.mpr hlog_np)
    -- Bound `(sheetWeight F_sc π_G α u)⁻¹ - 1` by summing over `K_ker = Finset.univ.erase 1`
    have hinv_le : (sheetWeight F_sc π_G α u)⁻¹ - 1 ≤
        (Fintype.card π_G.ker : ℝ) * Real.exp (-(α * (δ_Z / 2))) := by
      unfold sheetWeight
      rw [inv_div]
      have hexp_pos : 0 < Real.exp (α * F_sc.wilsonPlaq u) := Real.exp_pos _
      have hsplit : (∑ z : π_G.ker, Real.exp (α * F_sc.wilsonPlaq (z.1⁻¹ * u))) /
            Real.exp (α * F_sc.wilsonPlaq u) - 1 =
          ∑ z ∈ K_ker,
            Real.exp (α * F_sc.wilsonPlaq (z.1⁻¹ * u) - α * F_sc.wilsonPlaq u) := by
        have huniv : (Finset.univ : Finset π_G.ker) = insert 1 K_ker :=
          (Finset.insert_erase (Finset.mem_univ (1 : π_G.ker))).symm
        rw [huniv, Finset.sum_insert (Finset.notMem_erase 1 Finset.univ)]
        simp only [Subgroup.coe_one, inv_one, one_mul, add_div, div_self hexp_pos.ne',
          add_sub_cancel_left, Finset.sum_div]
        refine Finset.sum_congr rfl fun z _ ↦ (Real.exp_sub _ _).symm
      rw [hsplit]
      have hterm_le : ∀ z ∈ K_ker,
          Real.exp (α * F_sc.wilsonPlaq (z.1⁻¹ * u) - α * F_sc.wilsonPlaq u) ≤
            Real.exp (-(α * (δ_Z / 2))) := by
        intro z hz
        have hz_ne : z ≠ 1 := (Finset.mem_erase.mp hz).1
        have hg := hgap u z hz_ne
        have hdf : F_sc.wilsonPlaq (z.1⁻¹ * u) - F_sc.wilsonPlaq u ≤ -(δ_Z / 2) := by
          dsimp only [defSc] at hg
          linarith
        exact Real.exp_le_exp.mpr (by nlinarith)
      have hsum_le := (Finset.sum_le_sum hterm_le).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul])
      have hcard_le : (K_ker.card : ℝ) ≤ (Fintype.card π_G.ker : ℝ) := by
        exact_mod_cast Finset.card_le_univ K_ker
      exact hsum_le.trans (mul_le_mul_of_nonneg_right hcard_le (Real.exp_pos _).le)
    have hneg_log : -Real.log (sheetWeight F_sc π_G α u) ≤
        (sheetWeight F_sc π_G α u)⁻¹ - 1 := by
      rw [← Real.log_inv]
      exact Real.log_le_sub_one_of_pos (inv_pos.mpr hsw.1)
    exact ⟨hnn, (mul_le_mul_of_nonneg_left (hneg_log.trans hinv_le) (inv_pos.mpr hβ).le).trans_eq
      (mul_assoc _ _ _).symm⟩
  · -- Center-sheet penalty on `z ∈ π_G.ker \ {1}`
    intro β α hβ hα z hz_ne
    have hπz : π_G z.1 = 1 := MonoidHom.mem_ker.mp z.2
    have hg1 := hgap 1 z⁻¹ (inv_ne_one.mpr hz_ne)
    have hdef1 : defSc 1 = 0 := by dsimp only [defSc]; rw [hone_F, sub_self]
    have hzz : (z⁻¹).1⁻¹ * (1 : G_sc) = z.1 := by
      rw [Subgroup.coe_inv, inv_inv, mul_one]
    rw [hdef1, zero_add, hzz] at hg1
    have hden_ge : Real.exp (α * (d_sc : ℝ)) ≤
        ∑ w : π_G.ker, Real.exp (α * F_sc.wilsonPlaq (w.1⁻¹ * z.1)) := by
      have h := Finset.single_le_sum
        (f := fun w : π_G.ker ↦ Real.exp (α * F_sc.wilsonPlaq (w.1⁻¹ * z.1)))
        (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ z)
      simpa [hone_F] using h
    have hsw_le : sheetWeight F_sc π_G α z.1 ≤ Real.exp (-(α * δ_Z)) := by
      calc sheetWeight F_sc π_G α z.1
          ≤ Real.exp (α * F_sc.wilsonPlaq z.1) / Real.exp (α * (d_sc : ℝ)) :=
            div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) hden_ge
        _ = Real.exp (α * F_sc.wilsonPlaq z.1 - α * (d_sc : ℝ)) := (Real.exp_sub _ _).symm
        _ ≤ Real.exp (-(α * δ_Z)) := by
            apply Real.exp_le_exp.mpr
            dsimp only [defSc] at hg1
            nlinarith
    have hlog_le : Real.log (sheetWeight F_sc π_G α z.1) ≤ -(α * δ_Z) := by
      have h := Real.log_le_log (sheetWeight_pos_and_le_one F_sc π_G α z.1).1 hsw_le
      rwa [Real.log_exp] at h
    unfold sheetTamedCoverPlaq
    rw [hπz]
    have hm := mul_le_mul_of_nonneg_left hlog_le (inv_pos.mpr hβ).le
    have hrew : β⁻¹ * -(α * δ_Z) = -((α / β) * δ_Z) := by ring
    linarith

/-- **`QCUv2b-1` (`antipodalTwistCochain_eq_one_of_torusInfDist_lt` — zero open hypotheses):**
    Every plaquette `p` whose basepoint lies in the centered periodic `ℓ^∞` ball
    `torusInfDist (2 * n) 0 p.1 < n` (covering both positive and negative `ℤ`-displacements!)
    has `antipodalTwistCochain n π_G hcent f p = 1` across ALL `f : Plane4D → Additive π_G.ker`. -/
theorem antipodalTwistCochain_eq_one_of_torusInfDist_lt
    {G_sc G : Type*} [Group G_sc] [Group G]
    (n : ℕ) [NeZero n] (π_G : G_sc →* G) (hcent : π_G.ker ≤ Subgroup.center G_sc)
    (f : Plane4D → Additive π_G.ker)
    (p : Plaquette4D (cube4 (2 * n)))
    (hp : torusInfDist (2 * n) 0 p.1 < n) :
    antipodalTwistCochain n π_G hcent f p = 1 := by
  have _ : Fact (π_G.ker ≤ Subgroup.center G_sc) := ⟨hcent⟩
  have hn_pos : 0 < n := NeZero.pos n
  have h2n_pos : 0 < 2 * n := by omega
  have _ : NeZero (2 * n) := ⟨h2n_pos.ne'⟩
  have hcoord : torusCoordDist (2 * n) 0 (p.1 p.2.1.1) < n :=
    lt_of_le_of_lt
      (Finset.le_sup (f := fun μ : Fin 4 ↦ torusCoordDist (2 * n) 0 (p.1 μ))
        (Finset.mem_univ p.2.1.1)) hp
  have hne_n : (p.1 p.2.1.1).val ≠ n := by
    intro hval
    set u : ZMod (2 * n) := p.1 p.2.1.1
    have hu_eq : u = (n : ZMod (2 * n)) :=
      (ZMod.natCast_zmod_val u).symm.trans (congrArg Nat.cast hval)
    have hneg_eq : -u = (n : ZMod (2 * n)) := by
      rw [hu_eq, neg_eq_iff_add_eq_zero]
      have h2 : (n : ZMod (2 * n)) + (n : ZMod (2 * n)) = ((2 * n : ℕ) : ZMod (2 * n)) := by
        push_cast
        ring
      rw [h2, ZMod.natCast_self]
    have hn_val : ((n : ZMod (2 * n))).val = n := ZMod.val_cast_of_lt (by omega)
    have hcd : torusCoordDist (2 * n) 0 u = n := by
      unfold torusCoordDist
      rw [zero_sub, sub_zero, hneg_eq, hu_eq, hn_val, min_self]
    omega
  change Additive.toMul (shiftedFluxSheet (cube4 (2 * n)) (antipodalSite4D n) f p) = 1
  rw [shiftedFluxSheet_antipodal_eq_zero n f p (Or.inl hne_n)]
  rfl

/-- **`QCUv2b-2` (`antipodalTwist_ball_boltzmann_eq_sheetTamed` — zero open hypotheses):**
    Whenever `0 < β` and `torusInfDist (2 * n) 0 z + r + 2 < n`, EVERY plaquette `p` touching
    `ballLinkPred (2 * n) r z` satisfies `antipodalTwistCochain n π_G hcent f p = 1`, and the
    product of `(s ∘ π_G)`-Boltzmann times `sheetWeight` over all plaquettes touching that ball
    equals `ballWilsonBoltzmann G_sc (sheetTamedCoverPlaq F_sc π_G s β α) β (2 * n) r z U`
    **identically across all `|Z'|^6` antipodal twist sectors `f`**. -/
theorem antipodalTwist_ball_boltzmann_eq_sheetTamed
    {G_sc G : Type*} [Group G_sc] [TopologicalSpace G_sc] [Group G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (π_G : G_sc →* G) (hcent : π_G.ker ≤ Subgroup.center G_sc) [Fintype π_G.ker]
    (s : G → ℝ) {β : ℝ} (hβ : 0 < β) (α : ℝ)
    {n r : ℕ} [NeZero n] (z : Site4D (cube4 (2 * n)))
    (hz : torusInfDist (2 * n) 0 z + r + 2 < n)
    (f : Plane4D → Additive π_G.ker)
    (U : Link4D (cube4 (2 * n)) → G_sc) :
    let _ : NeZero (2 * n) := ⟨(Nat.mul_pos two_pos (NeZero.pos n)).ne'⟩
    (∀ p : Plaquette4D (cube4 (2 * n)),
      plaqTouchesBall (2 * n) r z p = true →
      antipodalTwistCochain n π_G hcent f p = 1) ∧
    Real.exp (β * ∑ p ∈ Finset.univ.filter (fun p ↦ plaqTouchesBall (2 * n) r z p = true),
        (s ∘ π_G) (plaquetteHolonomy4D U p)) *
      (∏ p ∈ Finset.univ.filter (fun p ↦ plaqTouchesBall (2 * n) r z p = true),
        sheetWeight F_sc π_G α
          ((antipodalTwistCochain n π_G hcent f p).1⁻¹ * plaquetteHolonomy4D U p)) =
      ballWilsonBoltzmann G_sc (sheetTamedCoverPlaq F_sc π_G s β α) β (2 * n) r z U := by
  have _ : NeZero (2 * n) := ⟨(Nat.mul_pos two_pos (NeZero.pos n)).ne'⟩
  have h1 : ∀ p : Plaquette4D (cube4 (2 * n)),
      plaqTouchesBall (2 * n) r z p = true →
      antipodalTwistCochain n π_G hcent f p = 1 := by
    intro p htouch
    unfold plaqTouchesBall at htouch
    rw [decide_eq_true_eq] at htouch
    have hp_z : torusInfDist (2 * n) z p.1 ≤ r + 1 := by
      rcases htouch with h0 | h1 | h2
      · omega
      · have hs := torusInfDist_shiftSite4D_le_one (M := 2 * n) p.1 p.2.1.1
        rw [torusInfDist_symm] at hs
        have htr := torusInfDist_triangle (M := 2 * n) z (shiftSite4D p.1 p.2.1.1) p.1
        omega
      · have hs := torusInfDist_shiftSite4D_le_one (M := 2 * n) p.1 p.2.1.2
        rw [torusInfDist_symm] at hs
        have htr := torusInfDist_triangle (M := 2 * n) z (shiftSite4D p.1 p.2.1.2) p.1
        omega
    have htr0 := torusInfDist_triangle (M := 2 * n) 0 z p.1
    exact antipodalTwistCochain_eq_one_of_torusInfDist_lt n π_G hcent f p (by omega)
  refine ⟨h1, ?_⟩
  let S_p := (Finset.univ : Finset (Plaquette4D (cube4 (2 * n)))).filter
    (fun p ↦ plaqTouchesBall (2 * n) r z p = true)
  have hprod_one : (∏ p ∈ S_p,
        sheetWeight F_sc π_G α
          ((antipodalTwistCochain n π_G hcent f p).1⁻¹ * plaquetteHolonomy4D U p)) =
      Real.exp (∑ p ∈ S_p,
        Real.log (sheetWeight F_sc π_G α (plaquetteHolonomy4D U p))) := by
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    rw [h1 p (Finset.mem_filter.mp hp).2]
    simp only [Subgroup.coe_one, inv_one, one_mul]
    exact (Real.exp_log (sheetWeight_pos_and_le_one F_sc π_G α (plaquetteHolonomy4D U p)).1).symm
  change Real.exp (β * ∑ p ∈ S_p, (s ∘ π_G) (plaquetteHolonomy4D U p)) *
      (∏ p ∈ S_p,
        sheetWeight F_sc π_G α
          ((antipodalTwistCochain n π_G hcent f p).1⁻¹ * plaquetteHolonomy4D U p)) =
    Real.exp (β * ∑ p ∈ S_p,
      sheetTamedCoverPlaq F_sc π_G s β α (plaquetteHolonomy4D U p))
  rw [hprod_one, ← Real.exp_add]
  congr 1
  unfold sheetTamedCoverPlaq
  rw [Finset.sum_add_distrib, mul_add, ← Finset.mul_sum, ← mul_assoc,
    mul_inv_cancel₀ hβ.ne', one_mul]
  rfl

end SheetTamedCoverPlaqAndBallLocality

/-!
## Section 3 (`QCUv3`): `ballCondExpect` Universal-Cover Pullback & Disjoint-Ball Markov
Telescoping
-/

section BallCondCoverPullbackAndMarkovTelescoping

/-- **`QCUv3a` (`ballCondExpect_and_annulus_cover_pullback_eq` — zero open hypotheses):**
    For any continuous homomorphism `π_G : G_sc →* G` pushing `probHaar G_sc` forward to
    `probHaar G`, `ballCondPartition`, `ballCondExpect`, and `annulusCondCentred` on
    `(G_sc, s ∘ π_G)` equal the pullbacks of their `(G, s)` counterparts identically at every
    `(β, M, r, R, z, W)`. -/
theorem ballCondExpect_and_annulus_cover_pullback_eq
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (π_G : G_sc →* G) (hπ_cont : Continuous π_G)
    (hhaar : Measure.map π_G (probHaar G_sc) = probHaar G)
    {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (M r R : ℕ) [NeZero M] (z : Site4D (cube4 M))
    (W : Link4D (cube4 M) → G_sc) :
    ballCondPartition G_sc (s ∘ π_G) β M r z W =
      ballCondPartition G s β M r z (fun e ↦ π_G (W e)) ∧
    (∀ {Φ : (Link4D (cube4 M) → G) → ℝ}, Continuous Φ →
      ballCondExpect G_sc (s ∘ π_G) β M r z (fun U ↦ Φ (fun e ↦ π_G (U e))) W =
        ballCondExpect G s β M r z Φ (fun e ↦ π_G (W e))) ∧
    (∀ {ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ},
      (∀ x : Site4D (cube4 M), Continuous (ψ x)) →
      annulusCondCentred G_sc (s ∘ π_G) β M R (fun x U ↦ ψ x (fun e ↦ π_G (U e))) z W =
        annulusCondCentred G s β M R ψ z (fun e ↦ π_G (W e))) := by
  let P_link : (Link4D (cube4 M) → G_sc) → (Link4D (cube4 M) → G) :=
    fun U e ↦ π_G (U e)
  have hP_link_cont : Continuous P_link :=
    continuous_pi fun e ↦ hπ_cont.comp (continuous_apply e)
  have hboltz_pull : ∀ U : Link4D (cube4 M) → G_sc,
      wilsonBoltzmann4D (s ∘ π_G) β U = wilsonBoltzmann4D s β (P_link U) := by
    intro U
    unfold wilsonBoltzmann4D wilsonAction4D
    congr 2
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    dsimp only [Function.comp_def, P_link]
    congr 1
    unfold plaquetteHolonomy4D
    simp only [map_mul, map_inv]
  -- Helper proving `ballCondPartition` and `ballCondExpect` pullback for any radius `rad : ℕ`
  have hball_any : ∀ (rad : ℕ),
      ballCondPartition G_sc (s ∘ π_G) β M rad z W =
        ballCondPartition G s β M rad z (P_link W) ∧
      ∀ {Φ : (Link4D (cube4 M) → G) → ℝ}, Continuous Φ →
        ballCondExpect G_sc (s ∘ π_G) β M rad z (fun U ↦ Φ (P_link U)) W =
          ballCondExpect G s β M rad z Φ (P_link W) := by
    intro rad
    let P_ball : (Subtype (ballLinkPred M rad z) → G_sc) →
        (Subtype (ballLinkPred M rad z) → G) := fun u_in e ↦ π_G (u_in e)
    have hPb_cont : Continuous P_ball :=
      continuous_pi fun e ↦ hπ_cont.comp (continuous_apply e)
    have hPb_map : Measure.map P_ball (ballLinkHaar G_sc M rad z) =
        ballLinkHaar G M rad z := by
      unfold ballLinkHaar
      symm
      refine Measure.pi_eq fun A hA ↦ ?_
      rw [Measure.map_apply hPb_cont.measurable (MeasurableSet.univ_pi hA)]
      have hpre : P_ball ⁻¹' (Set.univ.pi A) =
          Set.univ.pi (fun e : Subtype (ballLinkPred M rad z) ↦ π_G ⁻¹' (A e)) := by
        ext u_in
        simp [P_ball]
      rw [hpre, Measure.pi_pi]
      refine Finset.prod_congr rfl fun e _ ↦ ?_
      rw [← Measure.map_apply hπ_cont.measurable (hA e), hhaar]
    have hpatch_eq : ∀ u_in : Subtype (ballLinkPred M rad z) → G_sc,
        P_link (patchBallLinks M rad z u_in W) =
          patchBallLinks M rad z (P_ball u_in) (P_link W) := by
      intro u_in
      funext e
      unfold P_link P_ball patchBallLinks
      by_cases he : ballLinkPred M rad z e <;> simp [he]
    have hpatch_G_cont : Continuous
        (fun v_in : Subtype (ballLinkPred M rad z) → G ↦
          patchBallLinks M rad z v_in (P_link W)) := by
      refine continuous_pi fun e ↦ ?_
      unfold patchBallLinks
      by_cases he : ballLinkPred M rad z e
      · simp only [he, ↓reduceDIte]
        exact continuous_apply (⟨e, he⟩ : Subtype (ballLinkPred M rad z))
      · simp only [he, ↓reduceDIte]
        exact continuous_const
    have hpart_rad : ballCondPartition G_sc (s ∘ π_G) β M rad z W =
        ballCondPartition G s β M rad z (P_link W) := by
      unfold ballCondPartition
      let g_den : (Subtype (ballLinkPred M rad z) → G) → ℝ :=
        fun v_in ↦ wilsonBoltzmann4D s β (patchBallLinks M rad z v_in (P_link W))
      have hg_cont : Continuous g_den := (continuous_wilsonBoltzmann4D G hs β).comp hpatch_G_cont
      have hmap := integral_map (μ := ballLinkHaar G_sc M rad z) hPb_cont.measurable.aemeasurable
        (f := g_den) (by rw [hPb_map]; exact hg_cont.aestronglyMeasurable)
      rw [hPb_map] at hmap
      refine (integral_congr_ae (Filter.Eventually.of_forall fun u_in ↦ ?_)).trans hmap.symm
      rw [hboltz_pull, hpatch_eq]
    refine ⟨hpart_rad, fun {Φ} hΦ ↦ ?_⟩
    unfold ballCondExpect
    rw [hpart_rad]
    congr 1
    let g_num : (Subtype (ballLinkPred M rad z) → G) → ℝ :=
      fun v_in ↦ wilsonBoltzmann4D s β (patchBallLinks M rad z v_in (P_link W)) *
        Φ (patchBallLinks M rad z v_in (P_link W))
    have hg_num_cont : Continuous g_num :=
      ((continuous_wilsonBoltzmann4D G hs β).comp hpatch_G_cont).mul (hΦ.comp hpatch_G_cont)
    have hmap := integral_map (μ := ballLinkHaar G_sc M rad z) hPb_cont.measurable.aemeasurable
      (f := g_num) (by rw [hPb_map]; exact hg_num_cont.aestronglyMeasurable)
    rw [hPb_map] at hmap
    refine (integral_congr_ae (Filter.Eventually.of_forall fun u_in ↦ ?_)).trans hmap.symm
    dsimp only [g_num]
    rw [hboltz_pull, hpatch_eq]
  -- Full `linkHaar4D` pushforward for `fieldMean` inside `annulusCondCentred`
  have hlink_map : Measure.map P_link (linkHaar4D G_sc (cube4 M)) = linkHaar4D G (cube4 M) := by
    unfold linkHaar4D
    symm
    refine Measure.pi_eq fun A hA ↦ ?_
    rw [Measure.map_apply hP_link_cont.measurable (MeasurableSet.univ_pi hA)]
    have hpre : P_link ⁻¹' (Set.univ.pi A) =
        Set.univ.pi (fun e : Link4D (cube4 M) ↦ π_G ⁻¹' (A e)) := by
      ext U
      simp [P_link]
    rw [hpre, Measure.pi_pi]
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    rw [← Measure.map_apply hπ_cont.measurable (hA e), hhaar]
  have hmean_eq : ∀ {ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ},
      (∀ x : Site4D (cube4 M), Continuous (ψ x)) →
      fieldMean (s ∘ π_G) β (cube4 M) (fun x U ↦ ψ x (P_link U)) =
        fieldMean s β (cube4 M) ψ := by
    intro ψ hψ
    unfold fieldMean ymExpect4D wilsonPartition4D
    have hB_cont := continuous_wilsonBoltzmann4D G (N := cube4 M) hs β
    have hden_map := integral_map (μ := linkHaar4D G_sc (cube4 M))
      hP_link_cont.measurable.aemeasurable (f := wilsonBoltzmann4D s β)
      (by rw [hlink_map]; exact hB_cont.aestronglyMeasurable)
    rw [hlink_map] at hden_map
    have hden_eq : (∫ U, wilsonBoltzmann4D (s ∘ π_G) β U ∂(linkHaar4D G_sc (cube4 M))) =
        ∫ V, wilsonBoltzmann4D s β V ∂(linkHaar4D G (cube4 M)) :=
      (integral_congr_ae (Filter.Eventually.of_forall hboltz_pull)).trans hden_map.symm
    have hnum_map := integral_map (μ := linkHaar4D G_sc (cube4 M))
      hP_link_cont.measurable.aemeasurable
      (f := fun V : Link4D (cube4 M) → G ↦ wilsonBoltzmann4D s β V * ψ 0 V)
      (by rw [hlink_map]; exact (hB_cont.mul (hψ 0)).aestronglyMeasurable)
    rw [hlink_map] at hnum_map
    have hnum_eq : (∫ U, wilsonBoltzmann4D (s ∘ π_G) β U * ψ 0 (P_link U)
          ∂(linkHaar4D G_sc (cube4 M))) =
        ∫ V, wilsonBoltzmann4D s β V * ψ 0 V ∂(linkHaar4D G (cube4 M)) :=
      (integral_congr_ae (Filter.Eventually.of_forall fun U ↦ by
        rw [hboltz_pull])).trans hnum_map.symm
    rw [hnum_eq, hden_eq]
  refine ⟨(hball_any r).1, (hball_any r).2, fun {ψ} hψ ↦ ?_⟩
  unfold annulusCondCentred
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [(hball_any (R + j.1)).2 (hψ z), hmean_eq hψ]

private theorem prod_abs_le_pow {B : ℝ} (hB : 0 ≤ B) :
    ∀ {n : ℕ} (c : Fin n → ℝ), (∀ j : Fin n, |c j| ≤ B) →
      |∏ j : Fin n, c j| ≤ B ^ n
  | 0, _, _ => by simp
  | n + 1, c, hc => by
      rw [Fin.prod_univ_succ, abs_mul, pow_succ']
      exact mul_le_mul (hc 0)
        (prod_abs_le_pow hB (fun j ↦ c j.succ) (fun j ↦ hc j.succ))
        (abs_nonneg _) hB

/-- Elementary product telescoping: whenever `|a i| ≤ B` and `|b i| ≤ B` (`0 ≤ B`),
    `|∏ i : Fin k, a i - ∏ i : Fin k, b i| ≤ B ^ (k - 1) * ∑ i : Fin k, |a i - b i|`. -/
theorem abs_prod_sub_prod_le_pow_mul_sum :
    ∀ {k : ℕ} {B : ℝ}, 0 ≤ B →
      ∀ (a b : Fin k → ℝ),
        (∀ i : Fin k, |a i| ≤ B) → (∀ i : Fin k, |b i| ≤ B) →
        |∏ i : Fin k, a i - ∏ i : Fin k, b i| ≤
          B ^ (k - 1) * ∑ i : Fin k, |a i - b i|
  | 0, _, _, _, _, _, _ => by simp
  | 1, _, _, a, b, _, _ => by
      simp only [Nat.sub_self, pow_zero, one_mul, Fin.prod_univ_one, Fin.sum_univ_one]
      exact le_rfl
  | m + 2, B, hB, a, b, ha, hb => by
      rw [Fin.prod_univ_succ a, Fin.prod_univ_succ b, Fin.sum_univ_succ]
      have hsplit : a 0 * (∏ j : Fin (m + 1), a j.succ) - b 0 * (∏ j : Fin (m + 1), b j.succ) =
          (a 0 - b 0) * (∏ j : Fin (m + 1), a j.succ) +
          b 0 * ((∏ j : Fin (m + 1), a j.succ) - ∏ j : Fin (m + 1), b j.succ) := by ring
      have hprod_a : |∏ j : Fin (m + 1), a j.succ| ≤ B ^ (m + 1) :=
        prod_abs_le_pow hB (fun j ↦ a j.succ) (fun j ↦ ha j.succ)
      have ih := abs_prod_sub_prod_le_pow_mul_sum hB (fun j ↦ a j.succ) (fun j ↦ b j.succ)
        (fun j ↦ ha j.succ) (fun j ↦ hb j.succ)
      have hsub_idx : (m + 1) - 1 = m := Nat.add_sub_cancel m 1
      rw [hsub_idx] at ih
      have hsub_idx2 : (m + 2) - 1 = m + 1 := Nat.add_sub_cancel (m + 1) 1
      rw [hsub_idx2, hsplit]
      calc |(a 0 - b 0) * (∏ j : Fin (m + 1), a j.succ) +
              b 0 * ((∏ j : Fin (m + 1), a j.succ) - ∏ j : Fin (m + 1), b j.succ)|
          ≤ |(a 0 - b 0) * (∏ j : Fin (m + 1), a j.succ)| +
              |b 0 * ((∏ j : Fin (m + 1), a j.succ) - ∏ j : Fin (m + 1), b j.succ)| :=
            abs_add_le _ _
        _ = |a 0 - b 0| * |∏ j : Fin (m + 1), a j.succ| +
              |b 0| * |(∏ j : Fin (m + 1), a j.succ) - ∏ j : Fin (m + 1), b j.succ| := by
            rw [abs_mul, abs_mul]
        _ ≤ |a 0 - b 0| * B ^ (m + 1) +
              B * (B ^ m * ∑ j : Fin (m + 1), |a j.succ - b j.succ|) :=
            add_le_add (mul_le_mul_of_nonneg_left hprod_a (abs_nonneg _))
              (mul_le_mul (hb 0) ih (abs_nonneg _) hB)
        _ = B ^ (m + 1) * (|a 0 - b 0| + ∑ j : Fin (m + 1), |a j.succ - b j.succ|) := by ring

private lemma disjoint_balls_markov_prod_sub_ref_le
    {H : Type*}
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [T2Space H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H]
    {sh : H → ℝ} (hsh : Continuous sh) (βh : ℝ)
    {M k : ℕ} [NeZero M] (σ : Fin k → Site4D (cube4 M)) (r : Fin k → ℕ)
    (hsep : ∀ i j : Fin k, i ≠ j → r i + r j + 3 ≤ torusInfDist M (σ i) (σ j))
    (Ψ : Fin k → (Link4D (cube4 M) → H) → ℝ)
    (hΨ_cont : ∀ i : Fin k, Continuous (Ψ i))
    (hΨ_loc : ∀ (i : Fin k) (U₁ U₂ : Link4D (cube4 M) → H),
      (∀ e : Link4D (cube4 M), ballLinkPred M (r i) (σ i) e → U₁ e = U₂ e) → Ψ i U₁ = Ψ i U₂)
    {B : ℝ} (hB : 0 ≤ B)
    (hΨ_bdd : ∀ (i : Fin k) (U : Link4D (cube4 M) → H), |Ψ i U| ≤ B)
    (μ_ref : Fin k → ℝ) (hμ_bdd : ∀ i : Fin k, |μ_ref i| ≤ B)
    {ε : ℝ}
    (hε : ymExpect4D H sh βh (cube4 M)
      (fun U ↦ ∑ i : Fin k, |ballCondExpect H sh βh M (r i) (σ i) (Ψ i) U - μ_ref i|) ≤ ε) :
    |ymExpect4D H sh βh (cube4 M) (fun U ↦ ∏ i : Fin k, Ψ i U) - ∏ i : Fin k, μ_ref i| ≤
      B ^ (k - 1) * ε := by
  rw [ymExpect4D_disjoint_balls_prod_eq H hsh βh σ r hsep Ψ hΨ_cont hΨ_loc]
  have hconst := Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const H hsh βh (cube4 M)
    (∏ i : Fin k, μ_ref i)
  have hprod_c : Continuous
      (fun U ↦ ∏ i : Fin k, ballCondExpect H sh βh M (r i) (σ i) (Ψ i) U) :=
    continuous_finsetProd Finset.univ fun i _ ↦
      (continuous_ballCondExpect H hsh βh M (r i) (σ i) (hΨ_cont i)).2
  have hsum_c : Continuous
      (fun U ↦ ∑ i : Fin k, |ballCondExpect H sh βh M (r i) (σ i) (Ψ i) U - μ_ref i|) :=
    continuous_finsetSum Finset.univ fun i _ ↦
      (((continuous_ballCondExpect H hsh βh M (r i) (σ i) (hΨ_cont i)).2).sub
        continuous_const).abs
  have hsub_eq : ymExpect4D H sh βh (cube4 M)
        (fun U ↦ ∏ i : Fin k, ballCondExpect H sh βh M (r i) (σ i) (Ψ i) U) -
      (∏ i : Fin k, μ_ref i) =
      ymExpect4D H sh βh (cube4 M)
        (fun U ↦ (∏ i : Fin k, ballCondExpect H sh βh M (r i) (σ i) (Ψ i) U) -
          ∏ i : Fin k, μ_ref i) := by
    rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub H hsh βh (cube4 M) hprod_c
      continuous_const, hconst]
  rw [hsub_eq]
  have hZ_pos := wilsonPartition4D_pos H hsh βh (cube4 M)
  have hB_cont := continuous_wilsonBoltzmann4D H (N := cube4 M) hsh βh
  have hstep : |ymExpect4D H sh βh (cube4 M)
        (fun U ↦ (∏ i : Fin k, ballCondExpect H sh βh M (r i) (σ i) (Ψ i) U) -
          ∏ i : Fin k, μ_ref i)| ≤
      ymExpect4D H sh βh (cube4 M)
        (fun U ↦ B ^ (k - 1) *
          ∑ i : Fin k, |ballCondExpect H sh βh M (r i) (σ i) (Ψ i) U - μ_ref i|) := by
    unfold ymExpect4D
    rw [abs_div, abs_of_pos hZ_pos, div_le_div_iff_of_pos_right hZ_pos]
    calc |∫ U, wilsonBoltzmann4D sh βh U *
            ((∏ i : Fin k, ballCondExpect H sh βh M (r i) (σ i) (Ψ i) U) -
              ∏ i : Fin k, μ_ref i) ∂(linkHaar4D H (cube4 M))|
        ≤ ∫ U, ‖wilsonBoltzmann4D sh βh U *
            ((∏ i : Fin k, ballCondExpect H sh βh M (r i) (σ i) (Ψ i) U) -
              ∏ i : Fin k, μ_ref i)‖ ∂(linkHaar4D H (cube4 M)) :=
          (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
      _ ≤ ∫ U, wilsonBoltzmann4D sh βh U *
            (B ^ (k - 1) *
              ∑ i : Fin k, |ballCondExpect H sh βh M (r i) (σ i) (Ψ i) U - μ_ref i|)
            ∂(linkHaar4D H (cube4 M)) := by
          refine integral_mono
            (integrable_continuous_linkHaar4D H
              (hB_cont.mul (hprod_c.sub continuous_const)).norm)
            (integrable_continuous_linkHaar4D H
              (hB_cont.mul (continuous_const.mul hsum_c)))
            fun U ↦ ?_
          have hw_pos : 0 < wilsonBoltzmann4D sh βh U := Real.exp_pos _
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos hw_pos]
          refine mul_le_mul_of_nonneg_left ?_ hw_pos.le
          exact abs_prod_sub_prod_le_pow_mul_sum hB
            (fun i ↦ ballCondExpect H sh βh M (r i) (σ i) (Ψ i) U) μ_ref
            (fun i ↦ abs_ballCondExpect_le H hsh βh M (r i) (σ i) (hΨ_cont i) (hΨ_bdd i) U)
            hμ_bdd
  rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul H sh βh (cube4 M)
    (B ^ (k - 1))] at hstep
  exact hstep.trans (mul_le_mul_of_nonneg_left hε (pow_nonneg hB (k - 1)))

/-- **`QCUv3b` (`disjoint_balls_markov_prod_diff_le` — zero open hypotheses on the lattice
    measure):**
    Combines `ymExpect4D_disjoint_balls_prod_eq` (`UCOL1a`) with `abs_prod_sub_prod_le_pow_mul_sum`
    across any two compact groups `(G₁, s₁, β₁)` and `(G₂, s₂, β₂)` on `cube4 M`: whenever `k`
    sites `σ` satisfy pairwise separation `r i + r j + 3 ≤ torusInfDist M (σ i) (σ j)` (`i ≠ j`)
    and `μ_ref : Fin k → ℝ` (`|μ_ref i| ≤ B`) approximates each single-ball `ballCondExpect` in
    `L¹`, the `k`-point `ymExpect4D` difference is bounded with **zero `M^4` torus-volume
    factor**! -/
theorem disjoint_balls_markov_prod_diff_le
    {G₁ G₂ : Type*}
    [Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁]
    [CompactSpace G₁] [T2Space G₁] [SecondCountableTopology G₁]
    [MeasurableSpace G₁] [BorelSpace G₁]
    [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂]
    [CompactSpace G₂] [T2Space G₂] [SecondCountableTopology G₂]
    [MeasurableSpace G₂] [BorelSpace G₂]
    {s₁ : G₁ → ℝ} (hs₁ : Continuous s₁) (β₁ : ℝ)
    {s₂ : G₂ → ℝ} (hs₂ : Continuous s₂) (β₂ : ℝ)
    {M k : ℕ} [NeZero M] (σ : Fin k → Site4D (cube4 M)) (r : Fin k → ℕ)
    (hsep : ∀ i j : Fin k, i ≠ j → r i + r j + 3 ≤ torusInfDist M (σ i) (σ j))
    (Φ₁ : Fin k → (Link4D (cube4 M) → G₁) → ℝ)
    (hΦ₁_cont : ∀ i : Fin k, Continuous (Φ₁ i))
    (hΦ₁_loc : ∀ (i : Fin k) (U₁ U₂ : Link4D (cube4 M) → G₁),
      (∀ e : Link4D (cube4 M), ballLinkPred M (r i) (σ i) e → U₁ e = U₂ e) → Φ₁ i U₁ = Φ₁ i U₂)
    (Φ₂ : Fin k → (Link4D (cube4 M) → G₂) → ℝ)
    (hΦ₂_cont : ∀ i : Fin k, Continuous (Φ₂ i))
    (hΦ₂_loc : ∀ (i : Fin k) (V₁ V₂ : Link4D (cube4 M) → G₂),
      (∀ e : Link4D (cube4 M), ballLinkPred M (r i) (σ i) e → V₁ e = V₂ e) → Φ₂ i V₁ = Φ₂ i V₂)
    {B : ℝ} (hB : 0 ≤ B)
    (hΦ₁_bdd : ∀ (i : Fin k) (U : Link4D (cube4 M) → G₁), |Φ₁ i U| ≤ B)
    (hΦ₂_bdd : ∀ (i : Fin k) (V : Link4D (cube4 M) → G₂), |Φ₂ i V| ≤ B)
    (μ_ref : Fin k → ℝ) (hμ_bdd : ∀ i : Fin k, |μ_ref i| ≤ B)
    {ε₁ ε₂ : ℝ}
    (hε₁ : ymExpect4D G₁ s₁ β₁ (cube4 M)
      (fun U ↦ ∑ i : Fin k, |ballCondExpect G₁ s₁ β₁ M (r i) (σ i) (Φ₁ i) U - μ_ref i|) ≤ ε₁)
    (hε₂ : ymExpect4D G₂ s₂ β₂ (cube4 M)
      (fun V ↦ ∑ i : Fin k, |ballCondExpect G₂ s₂ β₂ M (r i) (σ i) (Φ₂ i) V - μ_ref i|) ≤ ε₂) :
    |ymExpect4D G₁ s₁ β₁ (cube4 M) (fun U ↦ ∏ i : Fin k, Φ₁ i U) - ∏ i : Fin k, μ_ref i| ≤
      B ^ (k - 1) * ε₁ ∧
    |ymExpect4D G₂ s₂ β₂ (cube4 M) (fun V ↦ ∏ i : Fin k, Φ₂ i V) - ∏ i : Fin k, μ_ref i| ≤
      B ^ (k - 1) * ε₂ ∧
    |ymExpect4D G₁ s₁ β₁ (cube4 M) (fun U ↦ ∏ i : Fin k, Φ₁ i U) -
        ymExpect4D G₂ s₂ β₂ (cube4 M) (fun V ↦ ∏ i : Fin k, Φ₂ i V)| ≤
      B ^ (k - 1) * (ε₁ + ε₂) := by
  have hb₁ := disjoint_balls_markov_prod_sub_ref_le hs₁ β₁ σ r hsep Φ₁
    hΦ₁_cont hΦ₁_loc hB hΦ₁_bdd μ_ref hμ_bdd hε₁
  have hb₂ := disjoint_balls_markov_prod_sub_ref_le hs₂ β₂ σ r hsep Φ₂
    hΦ₂_cont hΦ₂_loc hB hΦ₂_bdd μ_ref hμ_bdd hε₂
  refine ⟨hb₁, hb₂, ?_⟩
  set E₁ := ymExpect4D G₁ s₁ β₁ (cube4 M) (fun U ↦ ∏ i : Fin k, Φ₁ i U)
  set E₂ := ymExpect4D G₂ s₂ β₂ (cube4 M) (fun V ↦ ∏ i : Fin k, Φ₂ i V)
  set P_μ := ∏ i : Fin k, μ_ref i
  have htri : |E₁ - E₂| ≤ |E₁ - P_μ| + |E₂ - P_μ| := by
    have hid : E₁ - E₂ = (E₁ - P_μ) - (E₂ - P_μ) := by ring
    calc |E₁ - E₂| = |(E₁ - P_μ) - (E₂ - P_μ)| := congrArg abs hid
      _ ≤ |E₁ - P_μ| + |E₂ - P_μ| := abs_sub _ _
  calc |E₁ - E₂|
      ≤ B ^ (k - 1) * ε₁ + B ^ (k - 1) * ε₂ := htri.trans (add_le_add hb₁ hb₂)
    _ = B ^ (k - 1) * (ε₁ + ε₂) := by ring

end BallCondCoverPullbackAndMarkovTelescoping

/-!
## Section 4 (`QCUv4`): Amplitude- & Hasenfratz–Hasenfratz-Matched Quotient Continuum Weld &
Multi-Channel `latticeMixedSchwinger` Transfer
-/

section AmplitudeHasenfratzWeldAndMixedTransfer

private theorem eq_of_cube_params {α : Type*}
    {N₁ N₂ : ℕ} [∀ μ, NeZero (cube4 N₁ μ)] [∀ μ, NeZero (cube4 N₂ μ)]
    {a₁ a₂ β₁ β₂ Z₁ Z₂ : ℝ}
    (Φ : ∀ (N : ℕ) [∀ μ, NeZero (cube4 N μ)], ℝ → ℝ → ℝ → α)
    (hN : N₁ = N₂) (ha : a₁ = a₂) (hβ : β₁ = β₂) (hZ : Z₁ = Z₂) :
    Φ N₁ a₁ β₁ Z₁ = Φ N₂ a₂ β₂ Z₂ := by
  subst hN
  subst ha
  subst hβ
  subst hZ
  rfl

private theorem af_pair_in_shell_and_ball
    {r δ L_box : ℝ} (hr_pos : 0 < r) (hδ : 0 < δ) (h4δ : 4 * δ ≤ r)
    (h8r : 8 * r ≤ L_box)
    (x : SpacetimeN 2)
    (hx0 : euclidNormSq4 (x 0) ≤ δ ^ 2)
    (hx1 : euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2) :
    x ∈ offDiagShell4D 2 (r / 2) ∧ x ∈ ballN 2 (L_box / 4) := by
  have hx0_nn : 0 ≤ (x 0 1) ^ 2 + (x 0 2) ^ 2 + (x 0 3) ^ 2 := by positivity
  have hx0_sum : euclidNormSq4 (x 0) =
      (x 0 0) ^ 2 + ((x 0 1) ^ 2 + (x 0 2) ^ 2 + (x 0 3) ^ 2) := by
    unfold euclidNormSq4
    rw [Fin.sum_univ_four]
    ring
  have hx0_0_sq : (x 0 0) ^ 2 ≤ δ ^ 2 := by linarith
  have hx0_le : x 0 0 ≤ δ := by
    have habs : |x 0 0| ≤ |δ| := sq_le_sq.mp hx0_0_sq
    rw [abs_of_pos hδ] at habs
    exact (le_abs_self _).trans habs
  have hx1_nn : 0 ≤ (x 1 1) ^ 2 + (x 1 2) ^ 2 + (x 1 3) ^ 2 := by positivity
  have hx1_sum : euclidNormSq4 (x 1 - ![r, 0, 0, 0]) =
      (x 1 0 - r) ^ 2 + ((x 1 1) ^ 2 + (x 1 2) ^ 2 + (x 1 3) ^ 2) := by
    unfold euclidNormSq4
    rw [Fin.sum_univ_four]
    have hc0 : (![r, 0, 0, 0] : Spacetime4) 0 = r := rfl
    have hc1 : (![r, 0, 0, 0] : Spacetime4) 1 = 0 := rfl
    have hc2 : (![r, 0, 0, 0] : Spacetime4) 2 = 0 := rfl
    have hc3 : (![r, 0, 0, 0] : Spacetime4) 3 = 0 := rfl
    simp only [Pi.sub_apply, hc0, hc1, hc2, hc3, sub_zero]
    ring
  have hx1_0_sq : (x 1 0 - r) ^ 2 ≤ δ ^ 2 := by linarith
  have hx1_abs : |x 1 0 - r| ≤ δ := by
    have habs : |x 1 0 - r| ≤ |δ| := sq_le_sq.mp hx1_0_sq
    rwa [abs_of_pos hδ] at habs
  have hx1_bounds := abs_le.mp hx1_abs
  constructor
  · intro i j hij
    have hdiff_ge : r / 2 ≤ x 1 0 - x 0 0 := by linarith
    have hsq0 : (r / 2) ^ 2 ≤ (x 1 0 - x 0 0) ^ 2 :=
      pow_le_pow_left₀ (half_pos hr_pos).le hdiff_ge 2
    have hrest_nn : 0 ≤ (x 1 1 - x 0 1) ^ 2 + (x 1 2 - x 0 2) ^ 2 +
        (x 1 3 - x 0 3) ^ 2 := by positivity
    have h10_sum : euclidNormSq4 (x 1 - x 0) =
        (x 1 0 - x 0 0) ^ 2 +
          ((x 1 1 - x 0 1) ^ 2 + (x 1 2 - x 0 2) ^ 2 + (x 1 3 - x 0 3) ^ 2) := by
      unfold euclidNormSq4
      rw [Fin.sum_univ_four]
      simp only [Pi.sub_apply]
      ring
    have h10_sq : (r / 2) ^ 2 ≤ euclidNormSq4 (x 1 - x 0) := by linarith
    have hsymm01 : euclidNormSq4 (x 0 - x 1) = euclidNormSq4 (x 1 - x 0) := by
      unfold euclidNormSq4
      exact Finset.sum_congr rfl fun μ _ ↦ by simp only [Pi.sub_apply]; ring
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simpa only [Fin.zero_eta, Fin.mk_one, hsymm01] using h10_sq
    · simpa only [Fin.zero_eta, Fin.mk_one] using h10_sq
    · exact absurd rfl hij
  · intro i
    have h2r_le : 2 * r ≤ L_box / 4 := by linarith
    fin_cases i
    · have hδ_le : δ ≤ 2 * r := by linarith
      exact hx0.trans (pow_le_pow_left₀ hδ.le (hδ_le.trans h2r_le) 2)
    · have hx10_sq : (x 1 0) ^ 2 ≤ 2 * (x 1 0 - r) ^ 2 + 2 * r ^ 2 := by
        have hid : 2 * (x 1 0 - r) ^ 2 + 2 * r ^ 2 - (x 1 0) ^ 2 =
            ((x 1 0 - r) - r) ^ 2 := by ring
        have hnn : 0 ≤ ((x 1 0 - r) - r) ^ 2 := sq_nonneg _
        linarith
      have hx1_sum_full : euclidNormSq4 (x 1) =
          (x 1 0) ^ 2 + ((x 1 1) ^ 2 + (x 1 2) ^ 2 + (x 1 3) ^ 2) := by
        unfold euclidNormSq4
        rw [Fin.sum_univ_four]
        ring
      have hδ2_le_r2 : δ ^ 2 ≤ r ^ 2 :=
        pow_le_pow_left₀ hδ.le (by linarith : δ ≤ r) 2
      have hx1_le : euclidNormSq4 (x 1) ≤ (2 * r) ^ 2 := by
        have h4r2 : (2 * r) ^ 2 = 4 * r ^ 2 := by ring
        rw [h4r2]
        linarith
      exact hx1_le.trans (pow_le_pow_left₀ (by positivity) h2r_le 2)

private theorem af_step4_combine
    {F ε ρ cG cSc₀ cSc_ρ κ_sc M_val : ℝ}
    (hε : 0 < ε) (hρ : 0 < ρ) (hF_nn : 0 ≤ F)
    (hc_eq : cSc_ρ = ρ ^ 2 * cSc₀)
    (hdiff : |cG - cSc_ρ| ≤ (ε / 2) / (F + 1))
    (haf : F * |cSc₀ - κ_sc * M_val| ≤ (ε / 2) / ρ ^ 2) :
    F * |cG - (ρ ^ 2 * κ_sc) * M_val| ≤ ε := by
  have hW_pos : 0 < F + 1 := by linarith
  have hρ2_pos : 0 < ρ ^ 2 := sq_pos_of_pos hρ
  have hterm1 : F * |cG - cSc_ρ| ≤ ε / 2 := by
    have hd1 := mul_le_mul_of_nonneg_left hdiff hF_nn
    have hle_W : F ≤ F + 1 := le_add_of_nonneg_right zero_le_one
    have hd2 : F * ((ε / 2) / (F + 1)) ≤ (F + 1) * ((ε / 2) / (F + 1)) :=
      mul_le_mul_of_nonneg_right hle_W (div_nonneg (half_pos hε).le hW_pos.le)
    rw [mul_div_cancel₀ _ hW_pos.ne'] at hd2
    exact hd1.trans hd2
  have hterm2 : F * |cSc_ρ - (ρ ^ 2 * κ_sc) * M_val| ≤ ε / 2 := by
    have hsub_ρ : cSc_ρ - (ρ ^ 2 * κ_sc) * M_val = ρ ^ 2 * (cSc₀ - κ_sc * M_val) := by
      rw [hc_eq]; ring
    rw [hsub_ρ, abs_mul, abs_of_pos hρ2_pos]
    have hm_mul := mul_le_mul_of_nonneg_left haf hρ2_pos.le
    rw [mul_div_cancel₀ _ hρ2_pos.ne'] at hm_mul
    calc F * (ρ ^ 2 * |cSc₀ - κ_sc * M_val|)
        = ρ ^ 2 * (F * |cSc₀ - κ_sc * M_val|) := by ring
      _ ≤ ε / 2 := hm_mul
  calc F * |cG - (ρ ^ 2 * κ_sc) * M_val|
      ≤ F * (|cG - cSc_ρ| + |cSc_ρ - (ρ ^ 2 * κ_sc) * M_val|) :=
        mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) hF_nn
    _ = F * |cG - cSc_ρ| + F * |cSc_ρ - (ρ ^ 2 * κ_sc) * M_val| := mul_add _ _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add hterm1 hterm2
    _ = ε := add_halves ε

/-- **`QCUv4a` (`quotient_continuum_and_af_of_amplitude_hasenfratz_cover`):**
    Welds `[SimplyConnectedSpace G_sc]` Form-B + cover UV bounds + `QMTD4b` (`Δβ_1loop : ℝ`) +
    `QCUv1c` (`ρ := killingAmplitudeRatio F_sc L`) + amplitude-matched `hsite_diff_ge2` into
    `Nonempty (GroundedYangMills4D G L)` together with short-distance radial asymptotic-freedom
    transfer (`(killingAmplitudeRatio F_sc L) ^ 2 * κ_sc * twoPointAFModel G L`). -/
theorem quotient_continuum_and_af_of_amplitude_hasenfratz_cover
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc] [SimplyConnectedSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_sc₀ : ℝ} (hβ_sc₀ : 2 * faithfulOneLoopSlope F_sc ≤ β_sc₀)
    {δβ_sc : ℕ → ℝ} (hδ_sc_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc m)
    (hδ_sc_zero : Tendsto δβ_sc atTop (𝓝 0))
    (hcold_sc : ∀ m : ℕ,
      swapDefect4D G_sc F_sc.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m)
        (dyadicConfBase M₀ m) ≤ 1 / 80)
    (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop)
    (hdecay_sc : ∀ p : ℕ, Tendsto
      (fun m : ℕ ↦ (17 / 20 : ℝ) ^ (2 ^ K m) *
        (1 + |canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m|) ^ p)
      atTop (𝓝 0))
    (R_v : ℝ) (hR_v : 0 < R_v) (t₀_v : ℝ) (ht₀_v : 0 < t₀_v)
    (f_v : SchwartzMap Spacetime4 ℂ)
    (hf_bdd : ∀ v : Spacetime4, f_v v ≠ 0 → euclidNormSq4 v ≤ R_v ^ 2)
    (hf_pos : ∀ v : Spacetime4, f_v v ≠ 0 → t₀_v ≤ v 0)
    {v₀ : ℝ} (hv₀ : 0 < v₀)
    (hv_floor_sc : ∀ᶠ m : ℕ in atTop,
      v₀ ≤ (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m) ^ 2 *
        latVar F_sc.wilsonPlaq (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m)
          (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
          (plaqCubeCellField F_sc.wilsonPlaq) R_v hR_v t₀_v ht₀_v f_v hf_bdd hf_pos)
    {C₀_sc : ℝ} (hC₀_sc : 1 ≤ C₀_sc)
    (hoffB_sc : ∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((twoLoopTorusSide M₀ K m : ℝ) * twoLoopSpacing ℓ_conf M₀ m / 4) →
        |siteCorr F_sc.wilsonPlaq (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m)
          (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
          (faithfulRescaledCubeField F_sc
            (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m)
            (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m)
            (cube4 (twoLoopTorusSide M₀ K m))) k y| ≤
          C₀_sc ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3))))
    (hrot_sc : ∀ (k : ℕ) (F_s : OffDiagSchwartzSubmodule k),
      Tendsto (fun m : ℕ ↦
        latticeSchwinger F_sc.wilsonPlaq (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m)
            (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
            (faithfulRescaledCubeField F_sc
              (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m)
              (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m)
              (cube4 (twoLoopTorusSide M₀ K m))) k
            (schwartzO4N k (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F_s.1) -
          latticeSchwinger F_sc.wilsonPlaq (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m)
            (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
            (faithfulRescaledCubeField F_sc
              (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m)
              (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m)
              (cube4 (twoLoopTorusSide M₀ K m))) k F_s.1)
        atTop (𝓝 0))
    (T₀ : SeparatedTestQuadruple4D) {δ4 : ℝ} (hδ4 : 0 < δ4)
    (hUrsell4_lb_sc : ∀ᶠ m : ℕ in atTop,
      δ4 ≤ ‖ursellCumulant4
        (faithfulRescaledCubeFam F_sc (twoLoopTorusSide M₀ K) (twoLoopSpacing ℓ_conf M₀)
          (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc)
          (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀)) m) T₀‖)
    {κ_sc : ℝ} (hκ_sc : 0 < κ_sc)
    (hLat_af_sc : ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr F_sc.wilsonPlaq (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m)
              (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
              (faithfulRescaledCubeField F_sc
                (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m)
                (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m)
                (cube4 (twoLoopTorusSide M₀ K m))) 2 x -
            κ_sc * twoPointAFModel G L (euclidNorm4 (x 0 - x 1))| ≤ ε)
    (Δβ_1loop : ℝ)
    (hsite_diff_ge2 : ∀ (m₁ : ℕ) (hM₁_pos : 0 < dyadicConfBase M₀ m₁),
      let _ : NeZero (dyadicConfBase M₀ m₁) := ⟨hM₁_pos.ne'⟩
      ∀ (β_cross : ℝ) (δβ_G : ℕ → ℝ),
        2 * oneLoopBetaSlope4D G L ≤ β_cross →
        (∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ_G m) →
        Tendsto δβ_G atTop (𝓝 0) →
        (∀ m : ℕ,
          killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ_G m + Δβ_1loop =
            faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc (m + m₁)) →
        ∀ {k : ℕ}, 2 ≤ k → ∀ {δ : ℝ}, 0 < δ →
          ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
            ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
              y ∈ ballN k
                  ((twoLoopTorusSide (dyadicConfBase M₀ m₁) (fun j ↦ K (j + m₁)) m : ℝ) *
                    twoLoopSpacing ℓ_conf (dyadicConfBase M₀ m₁) m / 4) →
              |siteCorr L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ_G m)
                  (cube4 (twoLoopTorusSide (dyadicConfBase M₀ m₁) (fun j ↦ K (j + m₁)) m))
                  (twoLoopSpacing ℓ_conf (dyadicConfBase M₀ m₁) m)
                  (rescaledCubeField L.carrier
                    (canonicalCubeScale (killingRatio L)
                      (twoLoopSpacing ℓ_conf (dyadicConfBase M₀ m₁)) m)
                    (twoLoopBetaSchedule G L β_cross δβ_G m)
                    (cube4 (twoLoopTorusSide (dyadicConfBase M₀ m₁)
                      (fun j ↦ K (j + m₁)) m))) k y -
                siteCorr F_sc.wilsonPlaq
                  (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc (m + m₁))
                  (cube4 (twoLoopTorusSide (dyadicConfBase M₀ m₁) (fun j ↦ K (j + m₁)) m))
                  (twoLoopSpacing ℓ_conf (dyadicConfBase M₀ m₁) m)
                  (faithfulRescaledCubeField F_sc
                    (killingAmplitudeRatio F_sc L *
                      canonicalCubeScale F_sc.c_R
                        (twoLoopSpacing ℓ_conf (dyadicConfBase M₀ m₁)) m)
                    (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc (m + m₁))
                    (cube4 (twoLoopTorusSide (dyadicConfBase M₀ m₁)
                      (fun j ↦ K (j + m₁)) m))) k y| ≤ ε_seq m) :
    let ρ := killingAmplitudeRatio F_sc L
    0 < ρ ^ 2 * κ_sc ∧
    Nonempty (GroundedYangMills4D G L) ∧
    ∃ (m₁ : ℕ) (hM₁_pos : 0 < dyadicConfBase M₀ m₁)
      (β_cross : ℝ) (δβ_G : ℕ → ℝ) (ν : ℕ → ℕ),
      let M₁ := dyadicConfBase M₀ m₁
      let _ : NeZero M₁ := ⟨hM₁_pos.ne'⟩
      let K_G : ℕ → ℕ := fun m ↦ K (m + m₁)
      0 < transmutedLambdaYM G L ℓ_conf M₁ β_cross ∧
      2 * oneLoopBetaSlope4D G L ≤ β_cross ∧
      (∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ_G m) ∧
      Tendsto δβ_G atTop (𝓝 0) ∧
      StrictMono ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
        ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
        ∀ᶠ k : ℕ in atTop, ∀ x : SpacetimeN 2,
          euclidNormSq4 (x 0) ≤ δ ^ 2 →
          euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
          r ^ 8 * (Real.log (1 / r)) ^ 2 *
            |siteCorr L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ_G (ν k))
                (cube4 (twoLoopTorusSide M₁ K_G (ν k)))
                (twoLoopSpacing ℓ_conf M₁ (ν k))
                (rescaledCubeField L.carrier
                  (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) (ν k))
                  (twoLoopBetaSchedule G L β_cross δβ_G (ν k))
                  (cube4 (twoLoopTorusSide M₁ K_G (ν k)))) 2 x -
              (ρ ^ 2 * κ_sc) * twoPointAFModel G L (euclidNorm4 (x 0 - x 1))| ≤ ε) := by
  intro ρ
  have hρ_pos : 0 < ρ := (killingAmplitudeRatio_pos_and_plaq_quartic_diff F_sc L).1
  have hρκ_pos : 0 < ρ ^ 2 * κ_sc := mul_pos (sq_pos_of_pos hρ_pos) hκ_sc
  -- Step 1: Reindex cover schedule via `QMTD4b` for `Δβ_1loop`
  obtain ⟨m₁, β_cross, δβ_G, hM₁_pos, hβc, hδ_lo, hδ_zero,
    hdyad_eq, hsp_eq, hsc_pos, hβ_match⟩ :=
    hasenfratz_reindex_faithfulTwoLoop_to_quotient F_sc L ℓ_conf M₀
      hβ_sc₀ hδ_sc_lo hδ_sc_zero Δβ_1loop
  let M₁ : ℕ := dyadicConfBase M₀ m₁
  have _ : NeZero M₁ := ⟨hM₁_pos.ne'⟩
  let K_G : ℕ → ℕ := fun m ↦ K (m + m₁)
  have hKG_top : Tendsto K_G atTop atTop := hK_top.comp (tendsto_add_atTop_nat m₁)
  have hside_eq : ∀ m : ℕ, twoLoopTorusSide M₁ K_G m = twoLoopTorusSide M₀ K (m + m₁) := by
    intro m
    unfold twoLoopTorusSide
    dsimp only [K_G, M₁]
    rw [hdyad_eq m]
  let β_sc_sh : ℕ → ℝ := fun m ↦ faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc (m + m₁)
  let Z_sc₀_sh : ℕ → ℝ := canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁)
  have hZ₀_eq : ∀ m : ℕ, Z_sc₀_sh m =
      canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) (m + m₁) := by
    intro m
    dsimp only [Z_sc₀_sh, canonicalCubeScale]
    rw [hsp_eq m]
  -- Shift cover hypotheses by `m + m₁`
  have hcold_sh : ∀ m : ℕ,
      swapDefect4D G_sc F_sc.wilsonPlaq (β_sc_sh m) (dyadicConfBase M₁ m) ≤ 1 / 80 := by
    intro m
    dsimp only [β_sc_sh, M₁]
    rw [hdyad_eq m]
    exact hcold_sc (m + m₁)
  have hdecay_sh : ∀ p : ℕ, Tendsto
      (fun m : ℕ ↦ (17 / 20 : ℝ) ^ (2 ^ K_G m) * (1 + |Z_sc₀_sh m|) ^ p) atTop (𝓝 0) := by
    intro p
    refine ((hdecay_sc p).comp (tendsto_add_atTop_nat m₁)).congr fun m ↦ ?_
    dsimp only [Function.comp_def, K_G]
    rw [hZ₀_eq m]
  have hv_sh : ∀ᶠ m : ℕ in atTop,
      v₀ ≤ (Z_sc₀_sh m) ^ 2 *
        latVar F_sc.wilsonPlaq (β_sc_sh m)
          (cube4 (twoLoopTorusSide M₁ K_G m)) (twoLoopSpacing ℓ_conf M₁ m)
          (plaqCubeCellField F_sc.wilsonPlaq) R_v hR_v t₀_v ht₀_v f_v hf_bdd hf_pos := by
    refine ((tendsto_add_atTop_nat m₁).eventually hv_floor_sc).mono fun m hm ↦ ?_
    have heq := eq_of_cube_params
      (fun (N : ℕ) [∀ μ, NeZero (cube4 N μ)] (a β Z : ℝ) ↦
        Z ^ 2 * latVar F_sc.wilsonPlaq β (cube4 N) a
          (plaqCubeCellField F_sc.wilsonPlaq) R_v hR_v t₀_v ht₀_v f_v hf_bdd hf_pos)
      (hside_eq m) (hsp_eq m)
      (rfl : β_sc_sh m = faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc (m + m₁))
      (hZ₀_eq m)
    rwa [heq]
  have hoffB_sh : ∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((twoLoopTorusSide M₁ K_G m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
        |siteCorr F_sc.wilsonPlaq (β_sc_sh m)
          (cube4 (twoLoopTorusSide M₁ K_G m)) (twoLoopSpacing ℓ_conf M₁ m)
          (faithfulRescaledCubeField F_sc (Z_sc₀_sh m) (β_sc_sh m)
            (cube4 (twoLoopTorusSide M₁ K_G m))) k y| ≤
          C₀_sc ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3))) := by
    intro k δ hδ
    refine ((tendsto_add_atTop_nat m₁).eventually (hoffB_sc k hδ)).mono fun m hm y hy_sh hy_bl ↦ ?_
    have hy_bl' : y ∈ ballN k
        ((twoLoopTorusSide M₀ K (m + m₁) : ℝ) * twoLoopSpacing ℓ_conf M₀ (m + m₁) / 4) := by
      rwa [hside_eq m, hsp_eq m] at hy_bl
    have heq := eq_of_cube_params
      (fun (N : ℕ) [∀ μ, NeZero (cube4 N μ)] (a β Z : ℝ) ↦
        siteCorr F_sc.wilsonPlaq β (cube4 N) a
          (faithfulRescaledCubeField F_sc Z β (cube4 N)) k y)
      (hside_eq m) (hsp_eq m)
      (rfl : β_sc_sh m = faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc (m + m₁))
      (hZ₀_eq m)
    rw [heq]
    exact hm y hy_sh hy_bl'
  have hrot_sh : ∀ (k : ℕ) (F_s : OffDiagSchwartzSubmodule k),
      Tendsto (fun m : ℕ ↦
        latticeSchwinger F_sc.wilsonPlaq (β_sc_sh m)
            (cube4 (twoLoopTorusSide M₁ K_G m)) (twoLoopSpacing ℓ_conf M₁ m)
            (faithfulRescaledCubeField F_sc (Z_sc₀_sh m) (β_sc_sh m)
              (cube4 (twoLoopTorusSide M₁ K_G m))) k
            (schwartzO4N k (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F_s.1) -
          latticeSchwinger F_sc.wilsonPlaq (β_sc_sh m)
            (cube4 (twoLoopTorusSide M₁ K_G m)) (twoLoopSpacing ℓ_conf M₁ m)
            (faithfulRescaledCubeField F_sc (Z_sc₀_sh m) (β_sc_sh m)
              (cube4 (twoLoopTorusSide M₁ K_G m))) k F_s.1)
        atTop (𝓝 0) := by
    intro k F_s
    refine ((hrot_sc k F_s).comp (tendsto_add_atTop_nat m₁)).congr fun m ↦ ?_
    have heq := eq_of_cube_params
      (fun (N : ℕ) [∀ μ, NeZero (cube4 N μ)] (a β Z : ℝ) ↦
        latticeSchwinger F_sc.wilsonPlaq β (cube4 N) a
            (faithfulRescaledCubeField F_sc Z β (cube4 N)) k
            (schwartzO4N k (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F_s.1) -
          latticeSchwinger F_sc.wilsonPlaq β (cube4 N) a
            (faithfulRescaledCubeField F_sc Z β (cube4 N)) k F_s.1)
      (hside_eq m) (hsp_eq m)
      (rfl : β_sc_sh m = faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc (m + m₁))
      (hZ₀_eq m)
    exact heq.symm
  have hUrs_sh : ∀ᶠ m : ℕ in atTop,
      δ4 ≤ ‖ursellCumulant4
        (faithfulRescaledCubeFam F_sc (twoLoopTorusSide M₁ K_G) (twoLoopSpacing ℓ_conf M₁)
          β_sc_sh Z_sc₀_sh m) T₀‖ := by
    refine ((tendsto_add_atTop_nat m₁).eventually hUrsell4_lb_sc).mono fun m hm ↦ ?_
    unfold faithfulRescaledCubeFam at hm ⊢
    have heq := eq_of_cube_params
      (fun (N : ℕ) [∀ μ, NeZero (cube4 N μ)] (a β Z : ℝ) ↦
        latS F_sc.wilsonPlaq β (cube4 N) a
          (faithfulRescaledCubeField F_sc Z β (cube4 N)))
      (hside_eq m) (hsp_eq m)
      (rfl : β_sc_sh m = faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc (m + m₁))
      (hZ₀_eq m)
    rwa [heq]
  -- Step 2: Rescale `Z_sc₀_sh` by `ρ = killingAmplitudeRatio F_sc L` via `QCUv1c`
  have hscale := cover_uv_bounds_of_rescaled_Z_sc F_sc
    (twoLoopTorusSide M₁ K_G) (twoLoopSpacing ℓ_conf M₁) β_sc_sh Z_sc₀_sh K_G hρ_pos
  have hcorr_scale := hscale.1
  have hdecay_ρ := hscale.2.2.2.1 hdecay_sh
  obtain ⟨hv₀_ρ, hv_ρ⟩ := hscale.2.2.2.2.1 R_v hR_v t₀_v ht₀_v f_v hf_bdd hf_pos hv₀ hv_sh
  obtain ⟨hC₀_ρ, hoffB_ρ⟩ := hscale.2.2.2.2.2.1 hC₀_sc hoffB_sh
  have hrot_ρ := hscale.2.2.2.2.2.2.1 hrot_sh
  obtain ⟨hδ4_ρ, hUrs_ρ⟩ := hscale.2.2.2.2.2.2.2 T₀ hδ4 hUrs_sh
  have hdiff_ρ : ∀ {k : ℕ}, 2 ≤ k → ∀ {δ : ℝ}, 0 < δ →
      ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
          y ∈ ballN k ((twoLoopTorusSide M₁ K_G m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
          |siteCorr L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ_G m)
              (cube4 (twoLoopTorusSide M₁ K_G m)) (twoLoopSpacing ℓ_conf M₁ m)
              (rescaledCubeField L.carrier
                (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
                (twoLoopBetaSchedule G L β_cross δβ_G m)
                (cube4 (twoLoopTorusSide M₁ K_G m))) k y -
            siteCorr F_sc.wilsonPlaq (β_sc_sh m)
              (cube4 (twoLoopTorusSide M₁ K_G m)) (twoLoopSpacing ℓ_conf M₁ m)
              (faithfulRescaledCubeField F_sc (ρ * Z_sc₀_sh m) (β_sc_sh m)
                (cube4 (twoLoopTorusSide M₁ K_G m))) k y| ≤ ε_seq m := by
    intro k hk δ hδ
    exact hsite_diff_ge2 m₁ hM₁_pos β_cross δβ_G hβc hδ_lo hδ_zero hβ_match hk hδ
  -- Step 3: Apply `QMTD4c-2` & `QMTD4c-3` for `(hΛ_pos, ν, hν)` & `GroundedYangMills4D`
  obtain ⟨hΛ_pos, ν, hν, _⟩ :=
    quotient_unpacked_continuum_tuple_of_cover_hoffB_and_siteCorr_diff_general F_sc L
      hℓ hβc hδ_lo hδ_zero K_G hKG_top β_sc_sh hsc_pos (fun m ↦ ρ * Z_sc₀_sh m)
      hcold_sh hdecay_ρ R_v hR_v t₀_v ht₀_v f_v hf_bdd hf_pos hv₀_ρ hv_ρ
      (max 1 ρ * C₀_sc) hC₀_ρ hoffB_ρ hrot_ρ T₀ hδ4_ρ hUrs_ρ hdiff_ρ
  have hgrounded : Nonempty (GroundedYangMills4D G L) :=
    (groundedYangMills4D_of_cover_hoffB_and_siteCorr_diff F_sc L
      hℓ hβc hδ_lo hδ_zero K_G hKG_top β_sc_sh hsc_pos (fun m ↦ ρ * Z_sc₀_sh m)
      hcold_sh hdecay_ρ R_v hR_v t₀_v ht₀_v f_v hf_bdd hf_pos hv₀_ρ hv_ρ
      (max 1 ρ * C₀_sc) hC₀_ρ hoffB_ρ hrot_ρ T₀ hδ4_ρ hUrs_ρ hdiff_ρ).2
  refine ⟨hρκ_pos, hgrounded, m₁, hM₁_pos, β_cross, δβ_G, ν,
    hΛ_pos, hβc, hδ_lo, hδ_zero, hν, ?_⟩
  -- Step 4: Transfer short-distance radial AF limit `hLat_af_sc` to `(G, L)` with `ρ^2 * κ_sc`
  intro ε hε
  have hρ2_pos : 0 < ρ ^ 2 := sq_pos_of_pos hρ_pos
  obtain ⟨r₀, hr₀_pos, haf_r⟩ := hLat_af_sc ((ε / 2) / ρ ^ 2)
    (div_pos (half_pos hε) hρ2_pos)
  refine ⟨min r₀ (1 / 2), lt_min hr₀_pos (by norm_num), fun r hr_pos hr_le {δ} hδ h4δ ↦ ?_⟩
  have hr_le_r₀ : r ≤ r₀ := hr_le.trans (min_le_left _ _)
  have hev_af_sh : ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
      euclidNormSq4 (x 0) ≤ δ ^ 2 →
      euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
      r ^ 8 * (Real.log (1 / r)) ^ 2 *
        |siteCorr F_sc.wilsonPlaq (β_sc_sh m)
            (cube4 (twoLoopTorusSide M₁ K_G m)) (twoLoopSpacing ℓ_conf M₁ m)
            (faithfulRescaledCubeField F_sc (Z_sc₀_sh m) (β_sc_sh m)
              (cube4 (twoLoopTorusSide M₁ K_G m))) 2 x -
          κ_sc * twoPointAFModel G L (euclidNorm4 (x 0 - x 1))| ≤
        (ε / 2) / ρ ^ 2 := by
    refine ((tendsto_add_atTop_nat m₁).eventually
      (haf_r r hr_pos hr_le_r₀ hδ h4δ)).mono fun m hm x hx0 hx1 ↦ ?_
    have heq := eq_of_cube_params
      (fun (N : ℕ) [∀ μ, NeZero (cube4 N μ)] (a β Z : ℝ) ↦
        siteCorr F_sc.wilsonPlaq β (cube4 N) a
          (faithfulRescaledCubeField F_sc Z β (cube4 N)) 2 x)
      (hside_eq m) (hsp_eq m)
      (rfl : β_sc_sh m = faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc (m + m₁))
      (hZ₀_eq m)
    rw [heq]
    exact hm x hx0 hx1
  obtain ⟨ε_seq, hε_zero, hev_diff2⟩ := hdiff_ρ (k := 2) (le_refl 2) (δ := r / 2) (half_pos hr_pos)
  let W_r : ℝ := r ^ 8 * (Real.log (1 / r)) ^ 2 + 1
  have hW_pos : 0 < W_r := by dsimp only [W_r]; positivity
  have hev_ε : ∀ᶠ m : ℕ in atTop, ε_seq m ≤ (ε / 2) / W_r :=
    hε_zero.eventually (eventually_le_nhds (div_pos (half_pos hε) hW_pos))
  have hIR := (twoLoopTorusSide_physical_ir hℓ hM₁_pos hKG_top).2
  have hev_box : ∀ᶠ m : ℕ in atTop,
      8 * r ≤ (twoLoopTorusSide M₁ K_G m : ℝ) * twoLoopSpacing ℓ_conf M₁ m :=
    hIR.eventually (eventually_ge_atTop (8 * r))
  have hev_m : ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
      euclidNormSq4 (x 0) ≤ δ ^ 2 →
      euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
      r ^ 8 * (Real.log (1 / r)) ^ 2 *
        |siteCorr L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ_G m)
            (cube4 (twoLoopTorusSide M₁ K_G m)) (twoLoopSpacing ℓ_conf M₁ m)
            (rescaledCubeField L.carrier
              (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
              (twoLoopBetaSchedule G L β_cross δβ_G m)
              (cube4 (twoLoopTorusSide M₁ K_G m))) 2 x -
          (ρ ^ 2 * κ_sc) * twoPointAFModel G L (euclidNorm4 (x 0 - x 1))| ≤ ε := by
    filter_upwards [hev_af_sh, hev_diff2, hev_ε, hev_box] with
      m hm_af hm_diff hm_ε hm_box x hx0 hx1
    obtain ⟨hx_shell, hx_ball⟩ :=
      af_pair_in_shell_and_ball hr_pos hδ h4δ hm_box x hx0 hx1
    exact af_step4_combine hε hρ_pos (by positivity) (hcorr_scale m 2 x)
      ((hm_diff x hx_shell hx_ball).trans hm_ε) (hm_af x hx0 hx1)
  exact hν.tendsto_atTop.eventually hev_m

/-- **`QCUv4b` (`quotient_latticeMixed_shell_and_schwinger_transfer`):**
    Multi-channel counterpart of `QMTD4c-1` & `CQL6c`: given `hM_shell_sc` on `(G_sc, s_sc)` and
    uniform quarter-box shell convergence `hmixed_diff` of `latticeMixedSiteCorr` across all
    arities `n` and channel tuples `αs : Fin n → ι`, proves BOTH `hM_shell` on `(G, s_G)` with
    `max 0 (M_shell_sc n αs δ) + 1` AND full off-diagonal `latticeMixedSchwinger` convergence
    to `0` across all `(n, αs, F_s : OffDiagSchwartzSubmodule n)`. -/
theorem quotient_latticeMixed_shell_and_schwinger_transfer
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {ι : Type*}
    (s_G : G → ℝ) (s_sc : G_sc → ℝ)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (a_lat : ℕ → ℝ) (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    (β_G β_sc : ℕ → ℝ)
    (φ_G : ι → ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (φ_sc : ι → ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G_sc) → ℝ)
    (M_shell_sc : ∀ n : ℕ, (Fin n → ι) → ℝ → ℝ)
    (hM_shell_sc : ∀ (n : ℕ) (αs : Fin n → ι) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
        y ∈ ballN n ((N_lat m : ℝ) * a_lat m / 4) →
        |latticeMixedSiteCorr s_sc (β_sc m) (cube4 (N_lat m)) (a_lat m) n
          (fun i ↦ φ_sc (αs i) m) y| ≤ M_shell_sc n αs δ)
    (hmixed_diff : ∀ (n : ℕ) (αs : Fin n → ι) {δ : ℝ}, 0 < δ →
      ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
          y ∈ ballN n ((N_lat m : ℝ) * a_lat m / 4) →
          |latticeMixedSiteCorr s_G (β_G m) (cube4 (N_lat m)) (a_lat m) n
              (fun i ↦ φ_G (αs i) m) y -
            latticeMixedSiteCorr s_sc (β_sc m) (cube4 (N_lat m)) (a_lat m) n
              (fun i ↦ φ_sc (αs i) m) y| ≤ ε_seq m) :
    (∀ (n : ℕ) (αs : Fin n → ι) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
        y ∈ ballN n ((N_lat m : ℝ) * a_lat m / 4) →
        |latticeMixedSiteCorr s_G (β_G m) (cube4 (N_lat m)) (a_lat m) n
          (fun i ↦ φ_G (αs i) m) y| ≤ max 0 (M_shell_sc n αs δ) + 1) ∧
    (∀ (n : ℕ) (αs : Fin n → ι) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        latticeMixedSchwinger s_G (β_G m) (cube4 (N_lat m)) (a_lat m) n
            (fun i ↦ φ_G (αs i) m) F_s.1 -
          latticeMixedSchwinger s_sc (β_sc m) (cube4 (N_lat m)) (a_lat m) n
            (fun i ↦ φ_sc (αs i) m) F_s.1)
        atTop (𝓝 0)) := by
  refine ⟨?_, ?_⟩
  · -- 1. `hM_shell` on `(G, s_G)` with `max 0 (M_shell_sc n αs δ) + 1`
    intro n αs δ hδ
    obtain ⟨ε_seq, hε_zero, hev_diff⟩ := hmixed_diff n αs hδ
    have hev_le1 : ∀ᶠ m : ℕ in atTop, ε_seq m ≤ 1 :=
      hε_zero.eventually (eventually_le_nhds one_pos)
    filter_upwards [hM_shell_sc n αs hδ, hev_diff, hev_le1] with
      m hm_sc hm_diff hm_le1 y hy_sh hy_bl
    set cG := latticeMixedSiteCorr s_G (β_G m) (cube4 (N_lat m)) (a_lat m) n
      (fun i ↦ φ_G (αs i) m) y
    set cSc := latticeMixedSiteCorr s_sc (β_sc m) (cube4 (N_lat m)) (a_lat m) n
      (fun i ↦ φ_sc (αs i) m) y
    have htri : |cG| ≤ |cSc| + |cG - cSc| := by
      have hid : cG = cSc + (cG - cSc) := by ring
      calc |cG| = |cSc + (cG - cSc)| := congrArg abs hid
        _ ≤ |cSc| + |cG - cSc| := abs_add_le _ _
    have hsc_le : |cSc| ≤ max 0 (M_shell_sc n αs δ) :=
      (hm_sc y hy_sh hy_bl).trans (le_max_right 0 _)
    have hdiff_le : |cG - cSc| ≤ 1 := (hm_diff y hy_sh hy_bl).trans hm_le1
    linarith
  · -- 2. Off-diagonal `latticeMixedSchwinger` difference tends to `0`
    intro n αs F_s
    obtain ⟨δ, R, hsep⟩ := F_s.2
    have hδ : 0 < δ := hsep.1
    have hR : 0 < R := hsep.2.1
    obtain ⟨ε_seq, hε_zero, hev_diff⟩ := hmixed_diff n αs hδ
    have hball_ev : ∀ᶠ m : ℕ in atTop, 4 * R < (N_lat m : ℝ) * a_lat m :=
      hIR.eventually (eventually_gt_atTop (4 * R))
    let I_F : ℝ := ∫ y : SpacetimeN n, ‖F_s.1 y‖
    have hmaj_zero : Tendsto (fun m : ℕ ↦ max (ε_seq m) 0 * I_F) atTop (𝓝 0) := by
      have hmax0 : Tendsto (fun m : ℕ ↦ max (ε_seq m) 0) atTop (𝓝 0) := by
        have h := hε_zero.max (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0))
        rwa [max_self] at h
      simpa using hmax0.mul_const I_F
    refine squeeze_zero_norm' ?_ hmaj_zero
    filter_upwards [hev_diff, hball_ev] with m hm_diff hm_ball
    rw [latticeMixedSchwinger_apply_siteCorr, latticeMixedSchwinger_apply_siteCorr]
    have hF_int : Integrable (fun y : SpacetimeN n ↦ F_s.1 y) volume := F_s.1.integrable
    have hint₁ : Integrable
        (fun y : SpacetimeN n ↦
          F_s.1 y * ((latticeMixedSiteCorr s_G (β_G m) (cube4 (N_lat m)) (a_lat m) n
            (fun i ↦ φ_G (αs i) m) y : ℝ) : ℂ))
        volume := by
      have hm : AEStronglyMeasurable
          (fun y : SpacetimeN n ↦
            ((latticeMixedSiteCorr s_G (β_G m) (cube4 (N_lat m)) (a_lat m) n
              (fun i ↦ φ_G (αs i) m) y : ℝ) : ℂ)) volume :=
        (memLp_latticeMixedSiteCorr s_G (β_G m) (cube4 (N_lat m)) (a_lat m) n
          (fun i ↦ φ_G (αs i) m)).aestronglyMeasurable
      refine (hF_int.bdd_mul
        (c := latticeMixedSiteCorrBound s_G (β_G m) (cube4 (N_lat m)) n (fun i ↦ φ_G (αs i) m)) hm
        (Filter.Eventually.of_forall fun y ↦ ?_)).congr
        (Filter.Eventually.of_forall fun y ↦ mul_comm _ _)
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact abs_latticeMixedSiteCorr_le s_G (β_G m) (cube4 (N_lat m)) (a_lat m) n
        (fun i ↦ φ_G (αs i) m) y
    have hint₂ : Integrable
        (fun y : SpacetimeN n ↦
          F_s.1 y * ((latticeMixedSiteCorr s_sc (β_sc m) (cube4 (N_lat m)) (a_lat m) n
            (fun i ↦ φ_sc (αs i) m) y : ℝ) : ℂ))
        volume := by
      have hm : AEStronglyMeasurable
          (fun y : SpacetimeN n ↦
            ((latticeMixedSiteCorr s_sc (β_sc m) (cube4 (N_lat m)) (a_lat m) n
              (fun i ↦ φ_sc (αs i) m) y : ℝ) : ℂ)) volume :=
        (memLp_latticeMixedSiteCorr s_sc (β_sc m) (cube4 (N_lat m)) (a_lat m) n
          (fun i ↦ φ_sc (αs i) m)).aestronglyMeasurable
      refine (hF_int.bdd_mul
        (c := latticeMixedSiteCorrBound s_sc (β_sc m) (cube4 (N_lat m)) n
          (fun i ↦ φ_sc (αs i) m)) hm
        (Filter.Eventually.of_forall fun y ↦ ?_)).congr
        (Filter.Eventually.of_forall fun y ↦ mul_comm _ _)
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact abs_latticeMixedSiteCorr_le s_sc (β_sc m) (cube4 (N_lat m)) (a_lat m) n
        (fun i ↦ φ_sc (αs i) m) y
    have hsub : (∫ y : SpacetimeN n,
          F_s.1 y * ((latticeMixedSiteCorr s_G (β_G m) (cube4 (N_lat m)) (a_lat m) n
            (fun i ↦ φ_G (αs i) m) y : ℝ) : ℂ)) -
        ∫ y : SpacetimeN n,
          F_s.1 y * ((latticeMixedSiteCorr s_sc (β_sc m) (cube4 (N_lat m)) (a_lat m) n
            (fun i ↦ φ_sc (αs i) m) y : ℝ) : ℂ) =
        ∫ y : SpacetimeN n, F_s.1 y *
          (((latticeMixedSiteCorr s_G (β_G m) (cube4 (N_lat m)) (a_lat m) n
              (fun i ↦ φ_G (αs i) m) y -
            latticeMixedSiteCorr s_sc (β_sc m) (cube4 (N_lat m)) (a_lat m) n
              (fun i ↦ φ_sc (αs i) m) y : ℝ)) : ℂ) := by
      rw [← integral_sub hint₁ hint₂]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      dsimp only
      push_cast
      ring
    rw [hsub]
    calc ‖∫ y : SpacetimeN n, F_s.1 y *
            (((latticeMixedSiteCorr s_G (β_G m) (cube4 (N_lat m)) (a_lat m) n
                (fun i ↦ φ_G (αs i) m) y -
              latticeMixedSiteCorr s_sc (β_sc m) (cube4 (N_lat m)) (a_lat m) n
                (fun i ↦ φ_sc (αs i) m) y : ℝ)) : ℂ)‖
        ≤ ∫ y : SpacetimeN n, max (ε_seq m) 0 * ‖F_s.1 y‖ := by
            refine norm_integral_le_of_norm_le (hF_int.norm.const_mul (max (ε_seq m) 0))
              (Filter.Eventually.of_forall fun y ↦ ?_)
            by_cases hFy : F_s.1 y = 0
            · simp [hFy]
            · have hy_bdd : ∀ i : Fin n, euclidNormSq4 (y i) ≤ R ^ 2 := (hsep.2.2 y hFy).1
              have hy_sh : y ∈ offDiagShell4D n δ := (hsep.2.2 y hFy).2
              have hy_qb : y ∈ ballN n ((N_lat m : ℝ) * a_lat m / 4) := fun i ↦ by
                have hR_lt : R ≤ (N_lat m : ℝ) * a_lat m / 4 := by linarith
                exact (hy_bdd i).trans (pow_le_pow_left₀ hR.le hR_lt 2)
              have hd := (hm_diff y hy_sh hy_qb).trans (le_max_left (ε_seq m) 0)
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
              exact mul_le_mul_of_nonneg_right hd (norm_nonneg _)
      _ = max (ε_seq m) 0 * I_F := integral_const_mul (max (ε_seq m) 0) _

end AmplitudeHasenfratzWeldAndMixedTransfer

end

end Aperanton.QuotientContinuumUniversality4D
