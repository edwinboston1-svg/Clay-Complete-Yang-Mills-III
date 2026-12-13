/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IdentityCoverPolyTowerWitnessAndCollarVacuumSD4D

/-!
# DLR Cold-Vacuum Shift Elimination, Intrinsic Collar Weibull Reduction, Symmetric `O(a^2)`
# Reflection Taylor Cancellation, and `37 → 36` Minimal Ward-Kernel Bundle
# (`Aperanton.IdentityCoverCollarVacuumAndBallTaylorDischarge4D`)

Advances Wall 3B.1 (`IdentityCoverPolyTowerWitnessAndCollarVacuumSD4D`, `PTVS1`–`PTVS4`) across
four zero-`sorry`, zero-custom-`axiom` theorem families (`CVBT1`–`CVBT4`):

* **`CVBT1` (Exact DLR Cold-Vacuum Shift Elimination, Intrinsic `(2*R+1)`-Collar Weibull Variable,
  & Single-Plaquette Shell Covariance Reduction for `#13`):**
  1. `ymExpect4D_annulusCondCentred_eq_zero_and_coldVacuum_eq_neg_collarDiff` (`W = 0`):
     Proves unconditionally (`0` open premises) that at site `0` for every `R : ℕ`,
     `ymExpect4D G s β (cube4 M) (annulusCondCentred G s β M R ψ 0) = 0`, hence
     `annulusCondCentred G s β M R ψ 0 1 = - ymExpect4D G s β (cube4 M) (annulusCollarDiff ... 0)`,
     with universal sup-norm envelope `|annulusCollarDiff ... 0 W| ≤ 2 * siteZeroSupNorm ψ`.
  2. `restrictBallLinks`, `intrinsicCollarWeibullVar`, `intrinsicCollarWeibullVar_laws`, and
     `coldVacuum_shift_of_collarDiff_mgf_and_tail`:
     Constructs the canonical continuous `(2 * R + 1)`-ball-local Weibull variable directly from
     `annulusCollarDiff`, discharging `Continuous Y_col`, `Y_col` `(2*R+1)`-locality, `0 ≤ Y_col`,
     `|annulusCollarDiff| ≤ ... * Y_col^L`, **and** the entire cold-vacuum shift `c_vac` +
     `|annulusCondCentred ... 0 1| ≤ c_vac α * R_m^(-p_uv α)` **unconditionally (`0` extra
     hypotheses)** with `δ`-independent constant
     `max 1 (c_col α) * (Nat.factorial (max 1 (L_weib α)) : ℝ) * max 1 M_mgf + 1`.
  3. `collarWeibullMGF_of_singlePlaq_shellCov`:
     Collapses the conditional MGF of `intrinsicCollarWeibullVar` across all `FullChannelIdx4D` to a
     single two-point shell covariance bound `|duhamelSinglePlaqCollarCov ... 1 U p t| ≤
     c_shell α / (R + j + 2)^(p_uv α + 3)` via `PTVS3b`'s `768 * (R + j + 2)^3` collar surface area.
* **`CVBT2` (`O(a^2)` Central-Difference Even-Parity Reflection Cancellation, Radially Clamped
  `wilsonC`, & `G_ball` Midpoint/Jet Reduction):**
  1. `symCentralDiff_even_quadratic_cancel_and_cubic_bound` (`W = 0`):
     Exact `O(a^2)` even-parity quadratic cancellation `(P₂ a - P₂ (-a)) / (2 * a) = c₁` (contrasted
     with forward-difference `O(a)` error `c₂ * a`), sharp `≤ B₃ * a^2` central-difference bound
     from `≤ B₃ * a^3` cubic Taylor bounds at `±a`, and exact symmetric-midpoint odd-gradient
     cancellation `(P₁(x₀ + (1/2)•z) + P₁(x₀ - (1/2)•z)) / 2 = P₁(x₀)`.
  2. `wilsonCoeffBound`, `clampedWilsonC`, & `clampedWilsonC_laws`:
     Radially projects `wilsonC` onto the closed power-log ball of radius `wilsonCoeffBound`,
     discharging `#45 hWilsonC_power_log_bound` **unconditionally (`37 → 36` top-level conjuncts)**
     while agreeing identically with `wilsonC` whenever `wilsonC` already satisfies the bound.
  3. `gball_taylor_match_iff_single_ope_defect` & `rho_mul_inv_pow9_le_rpow_opeRem`:
     Exact `↔` equivalence retiring `S_jet, c_jet, C_match, ε_match` on `G_ball`, plus
     `ρ * |z|⁻⁹ ≤ |z|^(E_ope.M K_ord)` (`0 < |z| ≤ 1`) reducing `∀ (u_L, u_R)` in the `ρ`-balls
     around `x₀ ± (1/2)•z` to the single symmetric midpoint pair `(x₀ + (1/2)•z, x₀ - (1/2)•z)`
     under `ρ * |z|⁻⁹`-Lipschitz cell variation.
* **`CVBT3` (`Layer3BIdentityCoverMinimalWardKernelHyp` — `36` Conjuncts & `ClayCompleteYangMills4D`
  Weld):**
  Zero `let`/`letI`/`have`/`haveI` in `Prop` signatures; welds `CVBT1` + `CVBT2` + `PTVS3` into
  `GroundedYangMills4D`, `ClayCompleteYangMills4D`, and `ClayCompleteFaithfulYangMills4D`.
* **`CVBT4` (`su2_and_su3_collarVacuum_and_symTaylor_concrete`):**
  Unconditional concrete verification on `SUNGroup 2` (`SU(2)`) and `SU3Group` (`SU(3)`).

## What this file does not prove

- In `Layer3BIdentityCoverMinimalWardKernelAtLatticeLimitHyp` (`36` conjuncts), the `(2*R+1)`-local
  good-event tail + intrinsic collar Weibull MGF on `#13`, the `ν_dir`-indexed Ward discretization
  limit, the `0`-spectator `G_ball` conditional OPE defect bound, and Wall-3B.2's `29`
  spectral/`SO(4)` hypotheses remain explicit premises.
- `(UNB)` is not proved. `hoffB` is not proved. `hseq`, `hmgf`, and cold boxes are not proved.
- The four-dimensional continuum Yang–Mills mass gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.IdentityCoverCollarVacuumAndBallTaylorDischarge4D

open Filter Set Topology MeasureTheory Finset
open scoped InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.GaugeCurvatureDualAndStress4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.LorentzForwardTube4D Aperanton.OSGlobalPoincareGroupLaw4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.OffDiagTubePolyBoundAndLocality4D
open Aperanton.OffDiagOSDatum Aperanton.OffDiagGapMesh
open Aperanton.OSPoincareAndTube4D Aperanton.OSBorchersPositivityAndWightmanTarget4D
open Aperanton.OSRealTime Aperanton.OffDiagTimeGap Aperanton.OffDiagBoostCurves
open Aperanton.RadialTwoPointAndStressWard4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.RescaledOffDiagShellBound4D Aperanton.ShortDistanceVarianceFloor4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.LatticeGroup4D
open SignedPerm4
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.UVCurvedCollarAndLatticeAF4D
open Aperanton.UVCurvedDuhamelCollarAndContinuumAF4D
open Aperanton.UVSignedPerm384AndLayer2ASynthesis4D
open Aperanton.QuotientCoverAndUVEquiv4D Aperanton.QuotientTwoBridgeCorrelator4D
open Aperanton.QuotientMonopoleAndTwistDecoupling4D
open Aperanton.QuotientContinuumUniversality4D
open Aperanton.CrossLayerLogRateAndCenteredSynthesisWeld4D
open Aperanton.MultiChannelOffDiagExtraction4D
open Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelGoodEventAndContinuumSynthesis4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D
open Aperanton.MultiChannelCurvedUVAndOPEDischarge4D
open Aperanton.PeterWeylFiniteCenterCore
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.MixCenteredCurvatureRenormTower4D
open Aperanton.CentralQuotientLocalEquiv4D
open Aperanton.IdentityCoverLayer3ATransferAndSimplyConnectedClayJoin4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.MultiChannelTubeBoundO3WeylAndLoopNorm4D
open Aperanton.DisjointAnnulusJointWeibullMGF4D
open Aperanton.SpanningCutSetMomentCouplingRadii4D
open Aperanton.OffDiagZeroContactSchwingerDyson4D
open Aperanton.MultiChannelBallCondTaylorOPESynthesis4D
open Aperanton.WeibullJointMGFAndCrossoverLipschitz4D
open Aperanton.Psychrotes
open Aperanton.LinkForceSchwingerDyson4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.NestedBallConditionalTowerLaw4D
open Aperanton.NestedBallMartingaleMGFAndShellVariance4D
open Aperanton.IdentityCoverWardOPEAndCenteringDischarge4D
open Aperanton.IdentityCoverBallCondOPETaylorAndWardAnomaly4D
open Aperanton.IdentityCoverPolyTowerWitnessAndCollarVacuumSD4D

noncomputable section

/-! ## Section 1 (`CVBT1`): DLR Cold-Vacuum Shift Elimination & Intrinsic Collar Weibull -/

private lemma continuous_annulusCollarDiff
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (M R : ℕ) [NeZero M]
    (ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ)
    (z : Site4D (cube4 M)) (hψ : Continuous (ψ z)) :
    Continuous (annulusCollarDiff G s β M R ψ z) := by
  unfold annulusCollarDiff
  exact continuous_const.mul
    (continuous_finsetSum _ fun j _ ↦
      ((continuous_ballCondExpect G hs β M (R + j.1) z hψ).2).sub continuous_const)

/-- **`CVBT1a` (`ymExpect4D_annulusCondCentred_eq_zero_and_coldVacuum_eq_neg_collarDiff` —
    zero open hypotheses, `W = 0`):**
    For every compact gauge group `G`, continuous `s : G → ℝ`, `β : ℝ`, `M, R : ℕ` (`[NeZero M]`),
    and site observable `ψ` with `Continuous (ψ 0)`:
    1. `ymExpect4D G s β (cube4 M) (annulusCondCentred G s β M R ψ 0) = 0` identically;
    2. `annulusCondCentred G s β M R ψ 0 1 = - ymExpect4D G s β (cube4 M)
       (annulusCollarDiff G s β M R ψ 0)` identically (determining the cold-vacuum shift from
       `annulusCollarDiff` with zero extra parameters);
    3. For every exterior configuration `W`,
       `|annulusCollarDiff G s β M R ψ 0 W| ≤ 2 * siteZeroSupNorm ψ`. -/
theorem ymExpect4D_annulusCondCentred_eq_zero_and_coldVacuum_eq_neg_collarDiff
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (M R : ℕ) [NeZero M]
    (ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ) (hψ : Continuous (ψ 0)) :
    ymExpect4D G s β (cube4 M) (annulusCondCentred G s β M R ψ 0) = 0 ∧
    annulusCondCentred G s β M R ψ 0 1 =
      -ymExpect4D G s β (cube4 M) (annulusCollarDiff G s β M R ψ 0) ∧
    ∀ W : Link4D (cube4 M) → G,
      |annulusCollarDiff G s β M R ψ 0 W| ≤ 2 * siteZeroSupNorm ψ := by
  have hmean0 : ymExpect4D G s β (cube4 M) (annulusCondCentred G s β M R ψ 0) = 0 := by
    let term : Fin R → (Link4D (cube4 M) → G) → ℝ := fun j W ↦
      ballCondExpect G s β M (R + j.1) 0 (ψ 0) W - fieldMean s β (cube4 M) ψ
    have hterm_cont : ∀ j : Fin R, Continuous (term j) := fun j ↦
      ((continuous_ballCondExpect G hs β M (R + j.1) 0 hψ).2).sub continuous_const
    have hfn : annulusCondCentred G s β M R ψ 0 =
        fun W ↦ (1 / (R : ℝ)) * ∑ j : Fin R, term j W := rfl
    rw [hfn, WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β (cube4 M),
      Peristrophe.ymExpect4D_sum hs β Finset.univ term (fun j _ ↦ hterm_cont j)]
    have hsum0 : ∑ j ∈ (Finset.univ : Finset (Fin R)), ymExpect4D G s β (cube4 M) (term j) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      dsimp only [term]
      rw [WilsonTimeSymmetries4D.ymExpect4D_sub G hs β (cube4 M)
          (continuous_ballCondExpect G hs β M (R + j.1) 0 hψ).2 continuous_const,
        ymExpect4D_ballCondExpect_eq G hs β (r := R + j.1) 0 hψ,
        WilsonTimeSymmetries4D.ymExpect4D_const G hs β (cube4 M)]
      unfold fieldMean
      ring
    rw [hsum0, mul_zero]
  have hsplit := (annulusCondCentred_eq_collarDiff_add_coldVacuum G s β (M := M) (R := R) ψ 0).1
  have hcol_cont : Continuous (annulusCollarDiff G s β M R ψ 0) :=
    continuous_annulusCollarDiff hs β M R ψ 0 hψ
  have hvac_eq : annulusCondCentred G s β M R ψ 0 1 =
      -ymExpect4D G s β (cube4 M) (annulusCollarDiff G s β M R ψ 0) := by
    have hfn : annulusCondCentred G s β M R ψ 0 = fun W ↦
        annulusCollarDiff G s β M R ψ 0 W + annulusCondCentred G s β M R ψ 0 1 :=
      funext hsplit
    have h0 := hmean0
    rw [hfn, WilsonTimeSymmetries4D.ymExpect4D_add G hs β (cube4 M) hcol_cont continuous_const,
      WilsonTimeSymmetries4D.ymExpect4D_const G hs β (cube4 M)] at h0
    linarith
  refine ⟨hmean0, hvac_eq, fun W ↦ ?_⟩
  rcases eq_or_ne R 0 with rfl | hR_ne
  · unfold annulusCollarDiff
    simp only [Nat.cast_zero, div_zero, zero_mul, abs_zero]
    have hnn := (siteZeroSupNorm_laws ψ hψ).1
    linarith
  · have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hR_ne)
    have hsup := siteZeroSupNorm_laws ψ hψ
    have hj_bd : ∀ j : Fin R,
        |ballCondExpect G s β M (R + j.1) 0 (ψ 0) W -
          ballCondExpect G s β M (R + j.1) 0 (ψ 0) 1| ≤ 2 * siteZeroSupNorm ψ := fun j ↦ by
      have h1 := abs_ballCondExpect_le G hs β M (R + j.1) 0 hψ hsup.2.1 W
      have h2 := abs_ballCondExpect_le G hs β M (R + j.1) 0 hψ hsup.2.1 1
      exact (abs_sub _ _).trans (by linarith)
    unfold annulusCollarDiff
    rw [abs_mul, abs_of_pos (one_div_pos.mpr hR_pos)]
    calc (1 / (R : ℝ)) * |∑ j : Fin R,
            (ballCondExpect G s β M (R + j.1) 0 (ψ 0) W -
              ballCondExpect G s β M (R + j.1) 0 (ψ 0) 1)|
        ≤ (1 / (R : ℝ)) * ∑ j : Fin R,
            |ballCondExpect G s β M (R + j.1) 0 (ψ 0) W -
              ballCondExpect G s β M (R + j.1) 0 (ψ 0) 1| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (one_div_pos.mpr hR_pos).le
      _ ≤ (1 / (R : ℝ)) * ∑ _j : Fin R, (2 * siteZeroSupNorm ψ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hj_bd j)
            (one_div_pos.mpr hR_pos).le
      _ = 2 * siteZeroSupNorm ψ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hR_pos.ne']

/-- Projection of a link configuration `U` onto `ballLinkPred M r z`, freezing exterior links to
    `1`. Continuous and strictly `ballLinkPred M r z`-local for every `(M, r, z)`. -/
def restrictBallLinks {G : Type*} [One G] (M r : ℕ) (z : Site4D (cube4 M))
    (U : Link4D (cube4 M) → G) : Link4D (cube4 M) → G :=
  patchBallLinks M r z (fun e ↦ U e.1) 1

private lemma continuous_restrictBallLinks {G : Type*} [One G] [TopologicalSpace G]
    (M r : ℕ) (z : Site4D (cube4 M)) :
    Continuous (restrictBallLinks (G := G) M r z) := by
  refine continuous_pi fun e ↦ ?_
  unfold restrictBallLinks patchBallLinks
  by_cases he : ballLinkPred M r z e
  · simp only [he, ↓reduceDIte]
    exact continuous_apply e
  · simp only [he, ↓reduceDIte]
    exact continuous_const

private lemma restrictBallLinks_congr {G : Type*} [One G] {M r : ℕ} {z : Site4D (cube4 M)}
    {U₁ U₂ : Link4D (cube4 M) → G}
    (h : ∀ e : Link4D (cube4 M), ballLinkPred M r z e → U₁ e = U₂ e) :
    restrictBallLinks M r z U₁ = restrictBallLinks M r z U₂ := by
  funext e
  unfold restrictBallLinks patchBallLinks
  by_cases he : ballLinkPred M r z e
  · simp only [he, ↓reduceDIte, h e he]
  · simp only [he, ↓reduceDIte]

/-- Canonical nonnegative, continuous, `(2 * R + 1)`-ball-local Weibull variable built directly
    from `annulusCollarDiff` (`W = restrictBallLinks M (2 * R + 1) 0 U` vs `1`), eliminating the
    existential function `Y_col` in `#13`. -/
def intrinsicCollarWeibullVar
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (M R : ℕ) [NeZero M]
    (ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ)
    (c_col : ℝ) (p_uv L_w : ℕ) (U : Link4D (cube4 M) → G) : ℝ :=
  (|annulusCollarDiff G s β M R ψ 0 (restrictBallLinks M (2 * R + 1) 0 U)| /
    (max 1 c_col * (((max 1 R : ℕ) : ℝ)⁻¹) ^ p_uv)) ^
    ((1 : ℝ) / ((max 1 L_w : ℕ) : ℝ))

/-- **`CVBT1b-1` (`intrinsicCollarWeibullVar_laws` — zero open hypotheses):**
    `intrinsicCollarWeibullVar` is unconditionally nonnegative, continuous on
    `Link4D (cube4 M) → G`, strictly `ballLinkPred M (2 * R + 1) 0`-local, and whenever `1 ≤ R` and
    `ψ 0` is `ballLinkPred M R 0`-local, satisfies the exact collar Weibull identity
    `|annulusCollarDiff G s β M R ψ 0 U| =
      max 1 c_col * ((R : ℝ)⁻¹) ^ p_uv * (intrinsicCollarWeibullVar ... U) ^ (max 1 L_w)`. -/
theorem intrinsicCollarWeibullVar_laws
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (M R : ℕ) [NeZero M]
    (ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ) (hψ : Continuous (ψ 0))
    (c_col : ℝ) (p_uv L_w : ℕ) :
    (∀ U : Link4D (cube4 M) → G,
      0 ≤ intrinsicCollarWeibullVar G s β M R ψ c_col p_uv L_w U) ∧
    Continuous (intrinsicCollarWeibullVar G s β M R ψ c_col p_uv L_w) ∧
    (∀ U₁ U₂ : Link4D (cube4 M) → G,
      (∀ e : Link4D (cube4 M), ballLinkPred M (2 * R + 1) 0 e → U₁ e = U₂ e) →
      intrinsicCollarWeibullVar G s β M R ψ c_col p_uv L_w U₁ =
        intrinsicCollarWeibullVar G s β M R ψ c_col p_uv L_w U₂) ∧
    (1 ≤ R →
      (∀ U₁ U₂ : Link4D (cube4 M) → G,
        (∀ e : Link4D (cube4 M), ballLinkPred M R 0 e → U₁ e = U₂ e) → ψ 0 U₁ = ψ 0 U₂) →
      ∀ U : Link4D (cube4 M) → G,
        |annulusCollarDiff G s β M R ψ 0 U| =
          max 1 c_col * (((R : ℝ))⁻¹) ^ p_uv *
            (intrinsicCollarWeibullVar G s β M R ψ c_col p_uv L_w U) ^ (max 1 L_w)) := by
  set D_den : ℝ := max 1 c_col * (((max 1 R : ℕ) : ℝ)⁻¹) ^ p_uv
  have hmax1 : (0 : ℝ) < max 1 c_col := lt_of_lt_of_le one_pos (le_max_left 1 c_col)
  have hmaxR : (0 : ℝ) < ((max 1 R : ℕ) : ℝ) := by
    exact_mod_cast lt_of_lt_of_le zero_lt_one (le_max_left 1 R)
  have hD_pos : 0 < D_den := mul_pos hmax1 (pow_pos (inv_pos.mpr hmaxR) p_uv)
  set k_exp : ℕ := max 1 L_w
  have hk_pos : (0 : ℝ) < (k_exp : ℝ) := by
    exact_mod_cast lt_of_lt_of_le zero_lt_one (le_max_left 1 L_w)
  have hnn : ∀ U, 0 ≤ intrinsicCollarWeibullVar G s β M R ψ c_col p_uv L_w U := fun U ↦ by
    unfold intrinsicCollarWeibullVar
    exact Real.rpow_nonneg (div_nonneg (abs_nonneg _) hD_pos.le) _
  have hcont : Continuous (intrinsicCollarWeibullVar G s β M R ψ c_col p_uv L_w) := by
    unfold intrinsicCollarWeibullVar
    have hc1 := (continuous_annulusCollarDiff hs β M R ψ 0 hψ).comp
      (continuous_restrictBallLinks M (2 * R + 1) 0)
    exact ((hc1.abs.div_const D_den).rpow_const fun _ ↦ Or.inr (one_div_pos.mpr hk_pos).le)
  have hloc : ∀ U₁ U₂ : Link4D (cube4 M) → G,
      (∀ e : Link4D (cube4 M), ballLinkPred M (2 * R + 1) 0 e → U₁ e = U₂ e) →
      intrinsicCollarWeibullVar G s β M R ψ c_col p_uv L_w U₁ =
        intrinsicCollarWeibullVar G s β M R ψ c_col p_uv L_w U₂ := fun U₁ U₂ hU ↦ by
    unfold intrinsicCollarWeibullVar
    rw [restrictBallLinks_congr hU]
  refine ⟨hnn, hcont, hloc, fun hR1 hψ_loc U ↦ ?_⟩
  have hrestr_eq : annulusCollarDiff G s β M R ψ 0 (restrictBallLinks M (2 * R + 1) 0 U) =
      annulusCollarDiff G s β M R ψ 0 U := by
    refine (annulusCondCentred_eq_collarDiff_add_coldVacuum G s β (M := M) (R := R) ψ 0).2.2.1
      hψ_loc _ _ fun e _ hdist ↦ ?_
    have hb : ballLinkPred M (2 * R + 1) 0 e := hdist
    unfold restrictBallLinks patchBallLinks
    simp only [hb, ↓reduceDIte]
  have hmaxR_eq : max 1 R = R := max_eq_right hR1
  set X : ℝ := |annulusCollarDiff G s β M R ψ 0 U| / (max 1 c_col * (((R : ℝ))⁻¹) ^ p_uv)
  have hX_nn : 0 ≤ X := by
    dsimp only [X]
    have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hR1)
    exact div_nonneg (abs_nonneg _) (mul_pos hmax1 (pow_pos (inv_pos.mpr hR_pos) p_uv)).le
  have hiv_eq : intrinsicCollarWeibullVar G s β M R ψ c_col p_uv L_w U =
      X ^ ((1 : ℝ) / (k_exp : ℝ)) := by
    unfold intrinsicCollarWeibullVar
    rw [hrestr_eq, hmaxR_eq]
  have hrpow_cancel : (X ^ ((1 : ℝ) / (k_exp : ℝ))) ^ k_exp = X := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hX_nn, one_div_mul_cancel hk_pos.ne', Real.rpow_one]
  rw [hiv_eq, hrpow_cancel]
  dsimp only [X]
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hR1)
  have hden_ne : (max 1 c_col * (((R : ℝ))⁻¹) ^ p_uv) ≠ 0 :=
    (mul_pos hmax1 (pow_pos (inv_pos.mpr hR_pos) p_uv)).ne'
  exact (mul_div_cancel₀ _ hden_ne).symm

/-- **`CVBT1b-2` (`coldVacuum_shift_of_collarDiff_mgf_and_tail` — zero open hypotheses):**
    Eliminates both `c_vac` and the cold-vacuum shift conjunct from `#13`: from the conditional
    Weibull MGF of `intrinsicCollarWeibullVar` on `G_loc m R_m` and the exponential tail of
    `(G_loc m R_m)ᶜ` (`0 < γ_lf`), derives **unconditionally** (`0` extra hypotheses) the
    `δ`-uniform cold-vacuum shift bound
    `|annulusCondCentred ... 0 1| ≤
      (max 1 c_col * (Nat.factorial (max 1 L_w) : ℝ) * max 1 M_mgf + 1) * ((R_m : ℝ)⁻¹) ^ p_uv_α`
    eventually in `m` for every `0 < δ ≤ r_UV`. -/
theorem coldVacuum_shift_of_collarDiff_mgf_and_tail
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf γ_lf M_mgf c_col C_lf_1 : ℝ} (hℓ : 0 < ℓ_conf) (hγ_lf : 0 < γ_lf)
    (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ β_sc : ℕ → ℝ) (K : ℕ → ℕ)
    (d_poly p_uv : FullChannelIdx4D → ℕ) (L_w : ℕ) (base_renorm : CurvatureRenormTower4D)
    (α : FullChannelIdx4D)
    (G_loc : ∀ m : ℕ, ℕ → Set (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G))
    (hG_meas : ∀ m R, MeasurableSet (G_loc m R))
    {δ : ℝ} (hδ_pos : 0 < δ)
    (hev_mgf_tail : ∀ᶠ m : ℕ in atTop,
      (∀ W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G,
        ballCondExpect G F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m)
          (2 * uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) + 1) 0
          ((G_loc m (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m))).indicator
            (fun U ↦ Real.exp
              (intrinsicCollarWeibullVar G F_sc.wilsonPlaq (β_sc m)
                (twoLoopTorusSide M₁ K m)
                (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m))
                (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
                  (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm)
                  p_uv α m) c_col (p_uv α) L_w U))) W ≤
          max 1 M_mgf) ∧
      ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        ((G_loc m (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m)))ᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
        C_lf_1 * Real.exp
          (-(γ_lf * (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) : ℝ)))) :
    ∀ᶠ m : ℕ in atTop,
      |annulusCondCentred G F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m)
          (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m))
          (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
            (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm)
            p_uv α m) 0 1| ≤
        (max 1 c_col * (Nat.factorial (max 1 L_w) : ℝ) * max 1 M_mgf + 1) *
          (((uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) : ℝ))⁻¹) ^ (p_uv α) := by
  have hM₁ : 0 < M₁ := NeZero.pos M₁
  have hsp := twoLoopSpacing_properties hℓ hM₁
  have hs_sc : Continuous F_sc.wilsonPlaq := F_sc.continuous_wilsonPlaq
  have hs1_pos : 0 < L.carrier.wilsonPlaq 1 := Aperanton.Peristrophe.wilsonPlaq_one_pos L.carrier
  let base_clamp := polyClampedRenormTower4D (L.carrier.wilsonPlaq 1) L.repDim d_F ℓ_conf M₁
    d_poly base_renorm
  have hpoly := (polyClampedRenormTower4D_isPoly_unconditional hs1_pos.le hℓ L.repDim d_F M₁
    d_poly base_renorm).1
  set c_rate : ℝ := γ_lf * δ / 96
  have hc_rate : 0 < c_rate := div_pos (mul_pos hγ_lf hδ_pos) (by norm_num)
  have hev_sub := idc_nonScalar_hB_sub_of_loopSup L F_faith hℓ M₁ β_cross δβ K base_clamp p_uv
    hpoly α hc_rate
  set r_sw : ℕ := idcSwitchLevel
    (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm) α
  have hev_sep : ∀ᶠ m : ℕ in atTop,
      16 * ((r_sw : ℝ) + 3) * twoLoopSpacing ℓ_conf M₁ m ≤ δ := by
    have hpos_c : 0 < 16 * ((r_sw : ℝ) + 3) := by positivity
    have hlim0 : Tendsto (fun m : ℕ ↦ 16 * ((r_sw : ℝ) + 3) * twoLoopSpacing ℓ_conf M₁ m)
        atTop (𝓝 0) := by
      simpa only [mul_zero] using hsp.2.2.2.const_mul (16 * ((r_sw : ℝ) + 3))
    exact hlim0.eventually (Iic_mem_nhds hδ_pos)
  set C_tail_pow : ℝ := 2 * max 1 |C_lf_1| * ((δ / 16) ^ (p_uv α) + 1)
  have hev_pow_exp := const_mul_inv_twoLoopSpacing_pow_le_exp_div_eventually hℓ (M₁ := M₁)
    C_tail_pow (p_uv α) hc_rate
  filter_upwards [hev_mgf_tail, hev_sub, hev_sep, hev_pow_exp] with m hm_mt hm_sub hm_sep hm_pexp
  rcases hm_mt with ⟨hm_mgf, hm_tail⟩
  set M_m := twoLoopTorusSide M₁ K m
  set a_m := twoLoopSpacing ℓ_conf M₁ m
  set R_m := uvAnnulusRadius δ a_m
  have ha_pos : 0 < a_m := hsp.1 m
  have hb_R := uvAnnulusRadius_bounds (r_loc := r_sw) ha_pos hδ_pos hm_sep
  have hR1 : 1 ≤ R_m := hb_R.1
  have hr_sw_le : r_sw ≤ R_m := hb_R.2.1
  set ψ_m := idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
    (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm) p_uv α m
  have hψ_cont : Continuous (ψ_m 0) :=
    (idcRawField_laws L F_faith ℓ_conf M₁ β_cross δβ K
      (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm)
      p_uv α m).1 0
  have hψ_loc : ∀ U₁ U₂ : Link4D (cube4 M_m) → G,
      (∀ e : Link4D (cube4 M_m), ballLinkPred M_m R_m 0 e → U₁ e = U₂ e) →
      ψ_m 0 U₁ = ψ_m 0 U₂ :=
    (idcRawField_local_at_switchLevel L F_faith ℓ_conf M₁ β_cross δβ K
      (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm)
      p_uv α m 0).2 hr_sw_le
  have hcv := ymExpect4D_annulusCondCentred_eq_zero_and_coldVacuum_eq_neg_collarDiff G hs_sc
    (β_sc m) M_m R_m ψ_m hψ_cont
  rw [hcv.2.1, abs_neg]
  set Y_m := intrinsicCollarWeibullVar G F_sc.wilsonPlaq (β_sc m) M_m R_m ψ_m c_col (p_uv α) L_w
  have hY_laws := intrinsicCollarWeibullVar_laws G hs_sc (β_sc m) M_m R_m ψ_m hψ_cont c_col
    (p_uv α) L_w
  set k_w : ℕ := max 1 L_w
  set r_pow : ℝ := (((R_m : ℝ))⁻¹) ^ (p_uv α)
  set E_ev := G_loc m R_m
  have hE_meas : MeasurableSet E_ev := hG_meas m R_m
  let Φ_exp : (Link4D (cube4 M_m) → G) → ℝ := E_ev.indicator (fun U ↦ Real.exp (Y_m U))
  obtain ⟨B_Y, hBY⟩ := isCompact_univ.exists_bound_of_continuousOn
    (Real.continuous_exp.comp hY_laws.2.1).continuousOn
  have hΦ_meas : Measurable Φ_exp :=
    Measurable.indicator (Real.continuous_exp.comp hY_laws.2.1).measurable hE_meas
  have hΦ_nn : ∀ U, 0 ≤ Φ_exp U := fun U ↦
    Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) U
  have hΦ_bdd : ∀ U, Φ_exp U ≤ max 1 B_Y := fun U ↦ by
    dsimp only [Φ_exp]
    by_cases hU : U ∈ E_ev
    · rw [Set.indicator_of_mem hU]
      have hb := hBY U (Set.mem_univ U)
      dsimp only [Function.comp_apply] at hb
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hb
      exact hb.trans (le_max_right 1 B_Y)
    · rw [Set.indicator_of_notMem hU]
      exact zero_le_one.trans (le_max_left 1 B_Y)
  have hdajw := ymExpect4D_mul_ballCondExpect_le_measurable_bdd G hs_sc (β_sc m) (M := M_m)
    (r := 2 * R_m + 1) 0 (G_ext := fun _ ↦ (1 : ℝ)) (Φ := Φ_exp)
    measurable_const hΦ_meas (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl)
    hΦ_nn hΦ_bdd (zero_le_one.trans (le_max_left 1 M_mgf)) (fun _ _ _ ↦ rfl) hm_mgf
  have hexp_ym_le : ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 M_m) Φ_exp ≤ max 1 M_mgf := by
    have h1 := hdajw.2
    simp only [one_mul] at h1
    rw [WilsonTimeSymmetries4D.ymExpect4D_const G hs_sc (β_sc m) (cube4 M_m) 1, mul_one] at h1
    exact h1
  let H_dom : (Link4D (cube4 M_m) → G) → ℝ := fun U ↦
    max 1 c_col * (Nat.factorial k_w : ℝ) * r_pow * Φ_exp U +
      2 * siteZeroSupNorm ψ_m * E_evᶜ.indicator (fun _ ↦ (1 : ℝ)) U
  have hpt_dom : ∀ U : Link4D (cube4 M_m) → G,
      |annulusCollarDiff G F_sc.wilsonPlaq (β_sc m) M_m R_m ψ_m 0 U| ≤ H_dom U := fun U ↦ by
    dsimp only [H_dom, Φ_exp]
    by_cases hU : U ∈ E_ev
    · have hnot : U ∉ E_evᶜ := not_not_intro hU
      rw [Set.indicator_of_mem hU, Set.indicator_of_notMem hnot, mul_zero, add_zero]
      rw [hY_laws.2.2.2 hR1 hψ_loc U]
      have hpow_fac : (Y_m U) ^ k_w ≤ (Nat.factorial k_w : ℝ) * Real.exp (Y_m U) := by
        have hp := Real.pow_div_factorial_le_exp (Y_m U) (hY_laws.1 U) k_w
        have hfac_pos : (0 : ℝ) < (Nat.factorial k_w : ℝ) :=
          Nat.cast_pos.mpr (Nat.factorial_pos k_w)
        rwa [div_le_iff₀ hfac_pos, mul_comm] at hp
      calc max 1 c_col * r_pow * (Y_m U) ^ k_w
          ≤ max 1 c_col * r_pow * ((Nat.factorial k_w : ℝ) * Real.exp (Y_m U)) :=
            mul_le_mul_of_nonneg_left hpow_fac (by positivity)
        _ = max 1 c_col * (Nat.factorial k_w : ℝ) * r_pow * Real.exp (Y_m U) := by ring
    · have hc_mem : U ∈ E_evᶜ := hU
      rw [Set.indicator_of_notMem hU, Set.indicator_of_mem hc_mem, mul_zero, zero_add, mul_one]
      exact hcv.2.2 U
  have hZ_pos := wilsonPartition4D_pos G hs_sc (β_sc m) (cube4 M_m)
  have hB_cont := continuous_wilsonBoltzmann4D G (N := cube4 M_m) hs_sc (β_sc m)
  obtain ⟨U_max, _, hBW⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hB_cont.continuousOn
  set B_W : ℝ := wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U_max
  have hBW_pos : 0 < B_W := Real.exp_pos _
  have : IsProbabilityMeasure (linkHaar4D G (cube4 M_m)) := by unfold linkHaar4D; infer_instance
  have hint_col : Integrable (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
      |annulusCollarDiff G F_sc.wilsonPlaq (β_sc m) M_m R_m ψ_m 0 U|)
      (linkHaar4D G (cube4 M_m)) :=
    (hB_cont.mul (continuous_annulusCollarDiff hs_sc (β_sc m) M_m R_m ψ_m 0 hψ_cont).abs
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_t1 : Integrable (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
      (max 1 c_col * (Nat.factorial k_w : ℝ) * r_pow * Φ_exp U)) (linkHaar4D G (cube4 M_m)) := by
    have h1 := hdajw.1
    simp only [one_mul] at h1
    have hfn : (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
        (max 1 c_col * (Nat.factorial k_w : ℝ) * r_pow * Φ_exp U)) =
        fun U ↦ (max 1 c_col * (Nat.factorial k_w : ℝ) * r_pow) *
          (wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U * Φ_exp U) := funext fun _ ↦ by ring
    rw [hfn]
    exact h1.const_mul _
  have hint_indc : Integrable (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
      E_evᶜ.indicator (fun _ ↦ (1 : ℝ)) U) (linkHaar4D G (cube4 M_m)) := by
    refine Integrable.of_bound
      ((hB_cont.measurable.mul (measurable_const.indicator hE_meas.compl)).aestronglyMeasurable)
      B_W (Eventually.of_forall fun U ↦ ?_)
    have hw_nn : 0 ≤ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U := (Real.exp_pos _).le
    have hi_nn : 0 ≤ E_evᶜ.indicator (fun _ ↦ (1 : ℝ)) U :=
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) U
    have hi_le1 : E_evᶜ.indicator (fun _ ↦ (1 : ℝ)) U ≤ 1 := by
      by_cases hU : U ∈ E_evᶜ
      · simp [hU]
      · simp [hU]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw_nn hi_nn)]
    exact (mul_le_mul_of_nonneg_left hi_le1 hw_nn).trans (by simpa using hBW (Set.mem_univ U))
  have hint_t2 : Integrable (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
      (2 * siteZeroSupNorm ψ_m * E_evᶜ.indicator (fun _ ↦ (1 : ℝ)) U))
      (linkHaar4D G (cube4 M_m)) := by
    have hfn : (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
        (2 * siteZeroSupNorm ψ_m * E_evᶜ.indicator (fun _ ↦ (1 : ℝ)) U)) =
        fun U ↦ (2 * siteZeroSupNorm ψ_m) *
          (wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
            E_evᶜ.indicator (fun _ ↦ (1 : ℝ)) U) := funext fun _ ↦ by ring
    rw [hfn]
    exact hint_indc.const_mul _
  have hym_abs_le : |ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
        (annulusCollarDiff G F_sc.wilsonPlaq (β_sc m) M_m R_m ψ_m 0)| ≤
      max 1 c_col * (Nat.factorial k_w : ℝ) * r_pow *
        ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 M_m) Φ_exp +
      2 * siteZeroSupNorm ψ_m *
        ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
          (E_evᶜ.indicator fun _ ↦ (1 : ℝ)) := by
    unfold ymExpect4D
    rw [abs_div, abs_of_pos hZ_pos]
    have hw_pos : ∀ U : Link4D (cube4 M_m) → G,
        0 < wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U := fun U ↦ by
      unfold wilsonBoltzmann4D; exact Real.exp_pos _
    have h1 := abs_integral_le_integral_abs.trans
      (MeasureTheory.integral_mono
        (by
          have ha : (fun U ↦ |wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
              annulusCollarDiff G F_sc.wilsonPlaq (β_sc m) M_m R_m ψ_m 0 U|) =
              fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
                |annulusCollarDiff G F_sc.wilsonPlaq (β_sc m) M_m R_m ψ_m 0 U| :=
            funext fun U ↦ by rw [abs_mul, abs_of_pos (hw_pos U)]
          rw [ha]; exact hint_col)
        (hint_t1.add hint_t2)
        (fun U ↦ by
          rw [abs_mul, abs_of_pos (hw_pos U)]
          dsimp only [Pi.add_apply]
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left (hpt_dom U) (hw_pos U).le))
    have hsplit_int : (∫ U, (wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
          (max 1 c_col * (Nat.factorial k_w : ℝ) * r_pow * Φ_exp U) +
        wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
          (2 * siteZeroSupNorm ψ_m * E_evᶜ.indicator (fun _ ↦ (1 : ℝ)) U))
        ∂(linkHaar4D G (cube4 M_m))) /
        wilsonPartition4D G F_sc.wilsonPlaq (β_sc m) (cube4 M_m) =
        max 1 c_col * (Nat.factorial k_w : ℝ) * r_pow *
          ((∫ U, wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U * Φ_exp U
            ∂(linkHaar4D G (cube4 M_m))) /
            wilsonPartition4D G F_sc.wilsonPlaq (β_sc m) (cube4 M_m)) +
        2 * siteZeroSupNorm ψ_m *
          ((∫ U, wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
              E_evᶜ.indicator (fun _ ↦ (1 : ℝ)) U ∂(linkHaar4D G (cube4 M_m))) /
            wilsonPartition4D G F_sc.wilsonPlaq (β_sc m) (cube4 M_m)) := by
      rw [integral_add hint_t1 hint_t2, add_div]
      have hp1 : (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
          (max 1 c_col * (Nat.factorial k_w : ℝ) * r_pow * Φ_exp U)) =
          fun U ↦ (max 1 c_col * (Nat.factorial k_w : ℝ) * r_pow) *
            (wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U * Φ_exp U) := funext fun _ ↦ by ring
      have hp2 : (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
          (2 * siteZeroSupNorm ψ_m * E_evᶜ.indicator (fun _ ↦ (1 : ℝ)) U)) =
          fun U ↦ (2 * siteZeroSupNorm ψ_m) *
            (wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
              E_evᶜ.indicator (fun _ ↦ (1 : ℝ)) U) := funext fun _ ↦ by ring
      rw [hp1, hp2, integral_const_mul, integral_const_mul, mul_div_assoc, mul_div_assoc]
    exact (div_le_div_of_nonneg_right h1 hZ_pos.le).trans_eq hsplit_int
  have hbad_le_rpow : 2 * siteZeroSupNorm ψ_m *
      ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 M_m) (E_evᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
      r_pow := by
    have hR_pos : (0 : ℝ) < (R_m : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hR1)
    have hR_upper : (R_m : ℝ) ≤ (δ / 16) * a_m⁻¹ := by
      have h1 := hb_R.2.2.1
      rw [← le_div_iff₀ ha_pos, div_eq_mul_inv] at h1
      exact h1
    have hR_pow_le : (R_m : ℝ) ^ (p_uv α) ≤ ((δ / 16) ^ (p_uv α) + 1) * a_m⁻¹ ^ (p_uv α) := by
      calc (R_m : ℝ) ^ (p_uv α)
          ≤ ((δ / 16) * a_m⁻¹) ^ (p_uv α) := pow_le_pow_left₀ hR_pos.le hR_upper _
        _ = (δ / 16) ^ (p_uv α) * a_m⁻¹ ^ (p_uv α) := mul_pow _ _ _
        _ ≤ ((δ / 16) ^ (p_uv α) + 1) * a_m⁻¹ ^ (p_uv α) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have htail_abs : ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
        (E_evᶜ.indicator fun _ ↦ (1 : ℝ)) ≤ max 1 |C_lf_1| * Real.exp (-(γ_lf * (R_m : ℝ))) :=
      hm_tail.trans (mul_le_mul_of_nonneg_right
        ((le_abs_self C_lf_1).trans (le_max_right 1 |C_lf_1|)) (Real.exp_pos _).le)
    have hexp_R : Real.exp (-(γ_lf * (R_m : ℝ))) ≤ Real.exp (-(4 * c_rate / a_m)) := by
      refine Real.exp_le_exp.mpr ?_
      have hR_lo : δ / (24 * a_m) ≤ (R_m : ℝ) := hb_R.2.2.2.1
      have hmul := mul_le_mul_of_nonneg_left hR_lo hγ_lf.le
      have heq : γ_lf * (δ / (24 * a_m)) = 4 * c_rate / a_m := by
        dsimp only [c_rate]; ring
      linarith
    have hsup_nn := (siteZeroSupNorm_laws ψ_m hψ_cont).1
    have hprod_le1 : (2 * siteZeroSupNorm ψ_m *
        ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 M_m) (E_evᶜ.indicator fun _ ↦ (1 : ℝ))) *
        (R_m : ℝ) ^ (p_uv α) ≤ 1 := by
      calc (2 * siteZeroSupNorm ψ_m *
              ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
                (E_evᶜ.indicator fun _ ↦ (1 : ℝ))) * (R_m : ℝ) ^ (p_uv α)
          ≤ (2 * Real.exp (c_rate / a_m) *
              (max 1 |C_lf_1| * Real.exp (-(4 * c_rate / a_m)))) *
              (((δ / 16) ^ (p_uv α) + 1) * a_m⁻¹ ^ (p_uv α)) := by
            have hym_nn : 0 ≤ ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
                (E_evᶜ.indicator fun _ ↦ (1 : ℝ)) := by
              unfold ymExpect4D
              exact div_nonneg
                (integral_nonneg fun U ↦ mul_nonneg (Real.exp_pos _).le
                  (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) U)) hZ_pos.le
            have ht_le : ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
                  (E_evᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
                max 1 |C_lf_1| * Real.exp (-(4 * c_rate / a_m)) :=
              htail_abs.trans (mul_le_mul_of_nonneg_left hexp_R (by positivity))
            have h12 : 2 * siteZeroSupNorm ψ_m *
                  ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
                    (E_evᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
                2 * Real.exp (c_rate / a_m) *
                  (max 1 |C_lf_1| * Real.exp (-(4 * c_rate / a_m))) := by
              calc 2 * siteZeroSupNorm ψ_m * _
                  ≤ 2 * Real.exp (c_rate / a_m) * _ :=
                    mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left hm_sub zero_le_two) hym_nn
                _ ≤ 2 * Real.exp (c_rate / a_m) *
                      (max 1 |C_lf_1| * Real.exp (-(4 * c_rate / a_m))) :=
                    mul_le_mul_of_nonneg_left ht_le (by positivity)
            exact mul_le_mul h12 hR_pow_le (by positivity) (by positivity)
        _ = (C_tail_pow * a_m⁻¹ ^ (p_uv α)) *
              (Real.exp (c_rate / a_m) * Real.exp (-(4 * c_rate / a_m))) := by
            dsimp only [C_tail_pow]; ring
        _ ≤ Real.exp (c_rate / a_m) *
              (Real.exp (c_rate / a_m) * Real.exp (-(4 * c_rate / a_m))) :=
            mul_le_mul_of_nonneg_right hm_pexp (by positivity)
        _ = Real.exp (-(2 * c_rate / a_m)) := by
            rw [← Real.exp_add, ← Real.exp_add]
            congr 1; ring
        _ ≤ 1 := Real.exp_le_one_iff.mpr (by
            have hpos : 0 < 2 * c_rate / a_m := div_pos (by positivity) ha_pos
            linarith)
    have hRpow_pos : 0 < (R_m : ℝ) ^ (p_uv α) := pow_pos hR_pos _
    have hrpow_eq : r_pow = ((R_m : ℝ) ^ (p_uv α))⁻¹ := inv_pow (R_m : ℝ) (p_uv α)
    rw [hrpow_eq]
    calc 2 * siteZeroSupNorm ψ_m *
            ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 M_m) (E_evᶜ.indicator fun _ ↦ (1 : ℝ))
        = ((2 * siteZeroSupNorm ψ_m *
              ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
                (E_evᶜ.indicator fun _ ↦ (1 : ℝ))) * (R_m : ℝ) ^ (p_uv α)) *
            ((R_m : ℝ) ^ (p_uv α))⁻¹ :=
          (mul_inv_cancel_right₀ hRpow_pos.ne' _).symm
      _ ≤ 1 * ((R_m : ℝ) ^ (p_uv α))⁻¹ :=
          mul_le_mul_of_nonneg_right hprod_le1 (inv_pos.mpr hRpow_pos).le
      _ = ((R_m : ℝ) ^ (p_uv α))⁻¹ := one_mul _
  have hgood_le : max 1 c_col * (Nat.factorial k_w : ℝ) * r_pow *
      ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 M_m) Φ_exp ≤
      (max 1 c_col * (Nat.factorial k_w : ℝ) * max 1 M_mgf) * r_pow := by
    have h1 := mul_le_mul_of_nonneg_left hexp_ym_le
      (show 0 ≤ max 1 c_col * (Nat.factorial k_w : ℝ) * r_pow by positivity)
    linarith
  calc |ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
          (annulusCollarDiff G F_sc.wilsonPlaq (β_sc m) M_m R_m ψ_m 0)|
      ≤ max 1 c_col * (Nat.factorial k_w : ℝ) * r_pow *
          ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 M_m) Φ_exp +
        2 * siteZeroSupNorm ψ_m *
          ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
            (E_evᶜ.indicator fun _ ↦ (1 : ℝ)) := hym_abs_le
    _ ≤ (max 1 c_col * (Nat.factorial k_w : ℝ) * max 1 M_mgf) * r_pow + r_pow :=
        add_le_add hgood_le hbad_le_rpow
    _ = (max 1 c_col * (Nat.factorial k_w : ℝ) * max 1 M_mgf + 1) * r_pow := by ring


/-- **`CVBT1c` (`collarWeibullMGF_of_singlePlaq_shellCov` — zero open hypotheses):**
    Collapses the conditional MGF of `intrinsicCollarWeibullVar` across every channel `α` to a
    **single two-point shell covariance bound**: whenever `max 1 r_loc ≤ R`, `ψ 0` is
    `ballLinkPred M R 0`-local, and on a `(2 * R + 1)`-ball-local event `E_good` every collar
    plaquette `p ∈ collarBoundaryPlaqs M (R + j.1) 0` along `t ∈ [0, 1]` satisfies
    `|duhamelSinglePlaqCollarCov G s β M (R + j.1) 0 (ψ 0) 1 U p t| ≤
      max 0 c_shell / ((R + j.1 + 2 : ℝ) ^ (p_uv + 3))`,
    then at `c_col = 768 * max 1 c_shell`:
    1. `|annulusCollarDiff G s β M R ψ 0 U| ≤ (768 * max 1 c_shell) * ((R : ℝ)⁻¹) ^ p_uv` and
       `intrinsicCollarWeibullVar ... (768 * max 1 c_shell) p_uv L_w U ≤ 1` for every `U ∈ E_good`;
    2. `ballCondExpect G s β M (2 * R + 1) 0 (E_good.indicator (exp ∘ intrinsicCollarWeibullVar)) W
       ≤ Real.exp 1` for **every** exterior configuration `W`. -/
theorem collarWeibullMGF_of_singlePlaq_shellCov
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M R : ℕ} [NeZero M] (hR1 : 1 ≤ R)
    (ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ) (hψ_cont : Continuous (ψ 0))
    (hψ_loc : ∀ U₁ U₂ : Link4D (cube4 M) → G,
      (∀ e : Link4D (cube4 M), ballLinkPred M R 0 e → U₁ e = U₂ e) → ψ 0 U₁ = ψ 0 U₂)
    (c_shell : ℝ) (p_uv L_w : ℕ)
    (E_good : Set (Link4D (cube4 M) → G))
    (hcov_shell : ∀ U ∈ E_good, ∀ (j : Fin R),
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p ∈ collarBoundaryPlaqs M (R + j.1) 0,
        |duhamelSinglePlaqCollarCov G s β M (R + j.1) 0 (ψ 0) 1 U p t| ≤
          max 0 c_shell / (((R + j.1 + 2 : ℕ) : ℝ) ^ (p_uv + 3))) :
    (∀ U ∈ E_good,
      |annulusCollarDiff G s β M R ψ 0 U| ≤
        (768 * max 1 c_shell) * (((R : ℝ))⁻¹) ^ p_uv ∧
      intrinsicCollarWeibullVar G s β M R ψ (768 * max 1 c_shell) p_uv L_w U ≤ 1) ∧
    ∀ W : Link4D (cube4 M) → G,
      ballCondExpect G s β M (2 * R + 1) 0
        (E_good.indicator fun U ↦
          Real.exp (intrinsicCollarWeibullVar G s β M R ψ
            (768 * max 1 c_shell) p_uv L_w U)) W ≤
        Real.exp 1 := by
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hR1)
  have hc_ge1 : (1 : ℝ) ≤ 768 * max 1 c_shell := by nlinarith [le_max_left 1 c_shell]
  have hmax_eq : max 1 (768 * max 1 c_shell) = 768 * max 1 c_shell := max_eq_right hc_ge1
  have hgood_pt : ∀ U ∈ E_good,
      |annulusCollarDiff G s β M R ψ 0 U| ≤
        (768 * max 1 c_shell) * (((R : ℝ))⁻¹) ^ p_uv ∧
      intrinsicCollarWeibullVar G s β M R ψ (768 * max 1 c_shell) p_uv L_w U ≤ 1 := by
    intro U hU
    have hj_bd : ∀ j : Fin R,
        |ballCondExpect G s β M (R + j.1) 0 (ψ 0) U -
          ballCondExpect G s β M (R + j.1) 0 (ψ 0) 1| ≤
          (768 * max 1 c_shell) * (((R : ℝ))⁻¹) ^ p_uv := fun j ↦ by
      have hloc_j : ∀ U₁ U₂ : Link4D (cube4 M) → G,
          (∀ e : Link4D (cube4 M), ballLinkPred M (R + j.1) 0 e → U₁ e = U₂ e) →
          ψ 0 U₁ = ψ 0 U₂ := fun U₁ U₂ h12 ↦
        hψ_loc U₁ U₂ fun e he ↦ h12 e (by
          change torusInfDist M 0 e.1 ≤ R at he
          change torusInfDist M 0 e.1 ≤ R + j.1
          omega)
      have hduh := (ballCondExpect_sub_coldVacuum_le_sum_collarCov G hs β M (R + j.1) 0
        hψ_cont hloc_j U).2.2
        (B_max := max 0 c_shell / (((R + j.1 + 2 : ℕ) : ℝ) ^ (p_uv + 3)))
        (div_nonneg (le_max_left 0 _) (by positivity))
        (hcov_shell U hU j)
      set S_j : ℝ := ((R + j.1 + 2 : ℕ) : ℝ)
      have hSj_pos : 0 < S_j := by dsimp [S_j]; positivity
      have hR_le_Sj : (R : ℝ) ≤ S_j := by
        dsimp [S_j]; exact_mod_cast (by omega : R ≤ R + j.1 + 2)
      have hinv_le : S_j⁻¹ ^ p_uv ≤ ((R : ℝ)⁻¹) ^ p_uv :=
        pow_le_pow_left₀ (inv_pos.mpr hSj_pos).le ((inv_le_inv₀ hSj_pos hR_pos).mpr hR_le_Sj) p_uv
      have h0_le1 : max 0 c_shell ≤ max 1 c_shell :=
        max_le (zero_le_one.trans (le_max_left 1 c_shell)) (le_max_right 1 c_shell)
      have hcast_eq : ((768 * (R + j.1 + 2) ^ 3 : ℕ) : ℝ) = 768 * S_j ^ 3 := by
        dsimp only [S_j]; push_cast; ring
      refine hduh.trans ?_
      rw [hcast_eq]
      have hpow_split : S_j ^ (p_uv + 3) = S_j ^ p_uv * S_j ^ 3 := pow_add S_j p_uv 3
      calc (768 * S_j ^ 3) * (max 0 c_shell / S_j ^ (p_uv + 3))
          = 768 * max 0 c_shell * (S_j ^ 3 / (S_j ^ p_uv * S_j ^ 3)) := by
              rw [hpow_split]; ring
        _ = 768 * max 0 c_shell * (S_j ^ p_uv)⁻¹ := by
              congr 1
              have h3_ne : S_j ^ 3 ≠ 0 := (pow_pos hSj_pos 3).ne'
              have hp_ne : S_j ^ p_uv ≠ 0 := (pow_pos hSj_pos p_uv).ne'
              field_simp [h3_ne, hp_ne]
        _ = (768 * max 0 c_shell) * S_j⁻¹ ^ p_uv := by rw [inv_pow]
        _ ≤ (768 * max 1 c_shell) * ((R : ℝ)⁻¹) ^ p_uv :=
              mul_le_mul (by linarith) hinv_le (by positivity) (by positivity)
    have hcol_le : |annulusCollarDiff G s β M R ψ 0 U| ≤
        (768 * max 1 c_shell) * (((R : ℝ))⁻¹) ^ p_uv := by
      unfold annulusCollarDiff
      rw [abs_mul, abs_of_pos (one_div_pos.mpr hR_pos)]
      calc (1 / (R : ℝ)) * |∑ j : Fin R, _|
          ≤ (1 / (R : ℝ)) * ∑ j : Fin R,
              |ballCondExpect G s β M (R + j.1) 0 (ψ 0) U -
                ballCondExpect G s β M (R + j.1) 0 (ψ 0) 1| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (one_div_pos.mpr hR_pos).le
        _ ≤ (1 / (R : ℝ)) * ∑ _j : Fin R, ((768 * max 1 c_shell) * (((R : ℝ))⁻¹) ^ p_uv) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hj_bd j)
              (one_div_pos.mpr hR_pos).le
        _ = (768 * max 1 c_shell) * (((R : ℝ))⁻¹) ^ p_uv := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hR_pos.ne']
    refine ⟨hcol_le, ?_⟩
    have hrestr_eq : annulusCollarDiff G s β M R ψ 0 (restrictBallLinks M (2 * R + 1) 0 U) =
        annulusCollarDiff G s β M R ψ 0 U := by
      refine (annulusCondCentred_eq_collarDiff_add_coldVacuum G s β (M := M) (R := R) ψ 0).2.2.1
        hψ_loc _ _ fun e _ hdist ↦ ?_
      have hb : ballLinkPred M (2 * R + 1) 0 e := hdist
      unfold restrictBallLinks patchBallLinks
      simp only [hb, ↓reduceDIte]
    unfold intrinsicCollarWeibullVar
    rw [hrestr_eq, hmax_eq, max_eq_right hR1]
    have hden_pos : 0 < (768 * max 1 c_shell) * (((R : ℝ))⁻¹) ^ p_uv :=
      mul_pos (lt_of_lt_of_le one_pos hc_ge1) (pow_pos (inv_pos.mpr hR_pos) p_uv)
    have hdiv_le1 : |annulusCollarDiff G s β M R ψ 0 U| /
        ((768 * max 1 c_shell) * (((R : ℝ))⁻¹) ^ p_uv) ≤ 1 :=
      (div_le_one hden_pos).mpr hcol_le
    have hk_pos : (0 : ℝ) < ((max 1 L_w : ℕ) : ℝ) := by
      exact_mod_cast lt_of_lt_of_le zero_lt_one (le_max_left 1 L_w)
    exact Real.rpow_le_one (div_nonneg (abs_nonneg _) hden_pos.le) hdiv_le1
      (one_div_pos.mpr hk_pos).le
  refine ⟨hgood_pt, fun W ↦ ?_⟩
  let μ_in := ballLinkHaar G M (2 * R + 1) 0
  have : IsProbabilityMeasure μ_in := by dsimp [μ_in]; unfold ballLinkHaar; infer_instance
  have hZ_pos := ballCondPartition_pos G hs β M (2 * R + 1) 0 W
  have hpt_exp : ∀ u_in : Subtype (ballLinkPred M (2 * R + 1) 0) → G,
      E_good.indicator (fun U ↦ Real.exp
        (intrinsicCollarWeibullVar G s β M R ψ (768 * max 1 c_shell) p_uv L_w U))
        (patchBallLinks M (2 * R + 1) 0 u_in W) ≤ Real.exp 1 := fun u_in ↦ by
    set U_p := patchBallLinks M (2 * R + 1) 0 u_in W
    by_cases hU : U_p ∈ E_good
    · rw [Set.indicator_of_mem hU]
      exact Real.exp_le_exp.mpr (hgood_pt U_p hU).2
    · rw [Set.indicator_of_notMem hU]
      exact (Real.exp_pos 1).le
  unfold ballCondExpect
  rw [div_le_iff₀ hZ_pos]
  have hB_cont := (continuous_wilsonBoltzmann4D G hs β).comp
    (continuous_restrictBallLinks (G := G) M (2 * R + 1) 0)
  have hp_cont : Continuous (fun u_in : Subtype (ballLinkPred M (2 * R + 1) 0) → G ↦
      patchBallLinks M (2 * R + 1) 0 u_in W) := by
    refine continuous_pi fun e ↦ ?_
    unfold patchBallLinks
    by_cases he : ballLinkPred M (2 * R + 1) 0 e
    · simp only [he, ↓reduceDIte]
      exact continuous_apply (⟨e, he⟩ : Subtype (ballLinkPred M (2 * R + 1) 0))
    · simp only [he, ↓reduceDIte]; exact continuous_const
  have hbw_cont : Continuous (fun u_in ↦
      wilsonBoltzmann4D s β (patchBallLinks M (2 * R + 1) 0 u_in W)) :=
    (continuous_wilsonBoltzmann4D G hs β).comp hp_cont
  have _ := hB_cont
  by_cases hmeas : Integrable (fun u_in ↦
      wilsonBoltzmann4D s β (patchBallLinks M (2 * R + 1) 0 u_in W) *
        E_good.indicator (fun U ↦ Real.exp
          (intrinsicCollarWeibullVar G s β M R ψ (768 * max 1 c_shell) p_uv L_w U))
          (patchBallLinks M (2 * R + 1) 0 u_in W)) μ_in
  · calc (∫ u_in, wilsonBoltzmann4D s β (patchBallLinks M (2 * R + 1) 0 u_in W) *
            E_good.indicator _ (patchBallLinks M (2 * R + 1) 0 u_in W) ∂μ_in)
        ≤ ∫ u_in, wilsonBoltzmann4D s β (patchBallLinks M (2 * R + 1) 0 u_in W) *
            Real.exp 1 ∂μ_in :=
          MeasureTheory.integral_mono hmeas
            ((hbw_cont.mul continuous_const).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _))
            (fun u_in ↦ mul_le_mul_of_nonneg_left (hpt_exp u_in) (Real.exp_pos _).le)
      _ = Real.exp 1 * ballCondPartition G s β M (2 * R + 1) 0 W := by
          rw [integral_mul_const]; unfold ballCondPartition; ring
  · rw [integral_undef hmeas]
    exact mul_nonneg (Real.exp_pos 1).le hZ_pos.le

/-! ## Section 2 (`CVBT2`): `O(a^2)` Even-Parity Reflection Cancellation & `G_ball` Reduction -/

/-- **`CVBT2a` (`symCentralDiff_even_quadratic_cancel_and_cubic_bound` — zero open hypotheses,
    `W = 0`):**
    1. **Exact `O(a^2)` Even-Parity Quadratic Cancellation:** For any quadratic Taylor jet
       `P₂ t = c₀ + c₁ * t + c₂ * t ^ 2` and any nonzero step `a ≠ 0`, the symmetric central
       difference `(P₂ a - P₂ (-a)) / (2 * a)` equals `c₁` identically (the `c₂ * a ^ 2` even
       term cancels by `a ^ 2 = (-a) ^ 2`), whereas the one-sided forward difference
       `(P₂ a - P₂ 0) / a = c₁ + c₂ * a` carries an `O(a)` error;
    2. **Sharp `O(a^2)` Cubic Remainder:** Whenever `0 < a` and `f : ℝ → ℂ` satisfies cubic Taylor
       bounds `‖f a - P₂ a‖ ≤ B₃ * a ^ 3` and `‖f (-a) - P₂ (-a)‖ ≤ B₃ * a ^ 3`, the central
       difference satisfies `‖(f a - f (-a)) / (2 * a : ℂ) - c₁‖ ≤ B₃ * a ^ 2`;
    3. **Symmetric Midpoint Odd-Gradient Cancellation:** For any 4D midpoint `x₀ : Spacetime4`,
       separation `z : Spacetime4`, and affine jet `P₁ u = c₀ + ∑ μ, g μ * (u μ - x₀ μ)`,
       `(1 / 2 : ℂ) * (P₁ (x₀ + (1 / 2 : ℝ) • z) + P₁ (x₀ - (1 / 2 : ℝ) • z)) = c₀`. -/
theorem symCentralDiff_even_quadratic_cancel_and_cubic_bound
    (c₀ c₁ c₂ : ℂ) (g : Fin 4 → ℂ) (x₀ z : Spacetime4) :
    (∀ {a : ℝ}, a ≠ 0 →
      (((c₀ + c₁ * (a : ℂ) + c₂ * (a : ℂ) ^ 2) -
          (c₀ + c₁ * (-(a : ℂ)) + c₂ * (-(a : ℂ)) ^ 2)) / (2 * (a : ℂ)) = c₁) ∧
      (((c₀ + c₁ * (a : ℂ) + c₂ * (a : ℂ) ^ 2) - c₀) / (a : ℂ) = c₁ + c₂ * (a : ℂ))) ∧
    (∀ (f : ℝ → ℂ) {a B₃ : ℝ}, 0 < a →
      ‖f a - (c₀ + c₁ * (a : ℂ) + c₂ * (a : ℂ) ^ 2)‖ ≤ B₃ * a ^ 3 →
      ‖f (-a) - (c₀ + c₁ * (-(a : ℂ)) + c₂ * (-(a : ℂ)) ^ 2)‖ ≤ B₃ * a ^ 3 →
      ‖(f a - f (-a)) / (2 * (a : ℂ)) - c₁‖ ≤ B₃ * a ^ 2) ∧
    (1 / 2 : ℂ) *
        ((c₀ + ∑ μ : Fin 4, g μ * (((x₀ + (1 / 2 : ℝ) • z) μ - x₀ μ : ℝ) : ℂ)) +
          (c₀ + ∑ μ : Fin 4, g μ * (((x₀ - (1 / 2 : ℝ) • z) μ - x₀ μ : ℝ) : ℂ))) = c₀ := by
  refine ⟨fun {a} ha ↦ ⟨?_, ?_⟩, fun f {a B₃} ha hpos hneg ↦ ?_, ?_⟩
  · have ha_c : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
    have h2a_c : (2 * (a : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero ha_c
    field_simp [h2a_c]
    ring
  · have ha_c : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
    field_simp [ha_c]
    ring
  · have ha_c : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    have h2a_c : (2 * (a : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero ha_c
    set P_pos : ℂ := c₀ + c₁ * (a : ℂ) + c₂ * (a : ℂ) ^ 2
    set P_neg : ℂ := c₀ + c₁ * (-(a : ℂ)) + c₂ * (-(a : ℂ)) ^ 2
    have hrew : (f a - f (-a)) / (2 * (a : ℂ)) - c₁ =
        ((f a - P_pos) - (f (-a) - P_neg)) / (2 * (a : ℂ)) := by
      dsimp only [P_pos, P_neg]
      field_simp [h2a_c]
      ring
    rw [hrew, norm_div, norm_mul]
    have hn2 : ‖(2 : ℂ)‖ = (2 : ℝ) := by norm_num
    have hna : ‖(a : ℂ)‖ = a := by rw [Complex.norm_real, Real.norm_of_nonneg ha.le]
    rw [hn2, hna, div_le_iff₀ (mul_pos zero_lt_two ha)]
    calc ‖(f a - P_pos) - (f (-a) - P_neg)‖
        ≤ ‖f a - P_pos‖ + ‖f (-a) - P_neg‖ := norm_sub_le _ _
      _ ≤ B₃ * a ^ 3 + B₃ * a ^ 3 := add_le_add hpos hneg
      _ = B₃ * a ^ 2 * (2 * a) := by ring
  · set S₁ : ℂ := ∑ μ : Fin 4, g μ * (((x₀ + (1 / 2 : ℝ) • z) μ - x₀ μ : ℝ) : ℂ)
    set S₂ : ℂ := ∑ μ : Fin 4, g μ * (((x₀ - (1 / 2 : ℝ) • z) μ - x₀ μ : ℝ) : ℂ)
    have hsum_zero : S₁ + S₂ = 0 := by
      dsimp only [S₁, S₂]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun μ _ ↦ ?_
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
    calc (1 / 2 : ℂ) * ((c₀ + S₁) + (c₀ + S₂))
        = c₀ + (1 / 2 : ℂ) * (S₁ + S₂) := by ring
      _ = c₀ := by rw [hsum_zero]; ring

/-- Nonnegative short-distance power-log envelope for Wilson coefficient `(a, b, K_ord, k)` at
    `z`. -/
def wilsonCoeffBound
    (opeBasis : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
      Fin K_ord → FullChannelIdx4D)
    (logPower : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) → Fin K_ord → ℕ)
    (ampBound : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) → Fin K_ord → ℝ)
    (a b : CurvatureChannelTag4D) (K_ord : ℕ) (k : Fin K_ord) (z : Spacetime4) : ℝ :=
  max 0 (ampBound a b K_ord k) *
    (euclidNorm4 z) ^
      ((fullChanDim4D (opeBasis a b K_ord k) : ℝ) -
        (fullChanDim4D (embedTag4D a) : ℝ) -
        (fullChanDim4D (embedTag4D b) : ℝ)) *
    (1 + |Real.log (euclidNorm4 z)|) ^ (logPower a b K_ord k)

/-- Radially clamped Wilson coefficient (`clampedWilsonC`), projecting `wilsonC` onto the closed
    complex disk of radius `wilsonCoeffBound` so `#45 hWilsonC_power_log_bound` holds
    unconditionally (`0` open hypotheses) and `Prop` signatures carry zero `let`/`have`. -/
def clampedWilsonC
    (opeBasis : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
      Fin K_ord → FullChannelIdx4D)
    (logPower : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) → Fin K_ord → ℕ)
    (ampBound : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) → Fin K_ord → ℝ)
    (wilsonC : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
      Fin K_ord → Spacetime4 → ℂ)
    (a b : CurvatureChannelTag4D) (K_ord : ℕ) (k : Fin K_ord) (z : Spacetime4) : ℂ :=
  if ‖wilsonC a b K_ord k z‖ ≤ wilsonCoeffBound opeBasis logPower ampBound a b K_ord k z then
    wilsonC a b K_ord k z
  else
    ((wilsonCoeffBound opeBasis logPower ampBound a b K_ord k z /
      ‖wilsonC a b K_ord k z‖ : ℝ) : ℂ) * wilsonC a b K_ord k z

/-- **`CVBT2b` (`clampedWilsonC_laws` — zero open hypotheses):**
    1. `‖clampedWilsonC ... z‖ ≤ wilsonCoeffBound ... z` holds **unconditionally** for every
       `z : Spacetime4` (`0` open hypotheses);
    2. Whenever `‖wilsonC a b K_ord k z‖ ≤ ampBound a b K_ord k * ...` already holds at `z`,
       `clampedWilsonC ... z = wilsonC a b K_ord k z` identically. -/
theorem clampedWilsonC_laws
    (opeBasis : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
      Fin K_ord → FullChannelIdx4D)
    (logPower : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) → Fin K_ord → ℕ)
    (ampBound : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) → Fin K_ord → ℝ)
    (wilsonC : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
      Fin K_ord → Spacetime4 → ℂ)
    (a b : CurvatureChannelTag4D) (K_ord : ℕ) (k : Fin K_ord) (z : Spacetime4) :
    ‖clampedWilsonC opeBasis logPower ampBound wilsonC a b K_ord k z‖ ≤
      wilsonCoeffBound opeBasis logPower ampBound a b K_ord k z ∧
    (‖wilsonC a b K_ord k z‖ ≤
        ampBound a b K_ord k *
          (euclidNorm4 z) ^
            ((fullChanDim4D (opeBasis a b K_ord k) : ℝ) -
              (fullChanDim4D (embedTag4D a) : ℝ) -
              (fullChanDim4D (embedTag4D b) : ℝ)) *
          (1 + |Real.log (euclidNorm4 z)|) ^ (logPower a b K_ord k) →
      clampedWilsonC opeBasis logPower ampBound wilsonC a b K_ord k z =
        wilsonC a b K_ord k z) := by
  let B : ℝ := wilsonCoeffBound opeBasis logPower ampBound a b K_ord k z
  have hzn_nn : 0 ≤ euclidNorm4 z := Real.sqrt_nonneg _
  have hB_nn : 0 ≤ B := by
    dsimp only [B, wilsonCoeffBound]
    exact mul_nonneg (mul_nonneg (le_max_left 0 _) (Real.rpow_nonneg hzn_nn _))
      (pow_nonneg (by positivity) _)
  refine ⟨?_, fun hbd ↦ ?_⟩
  · unfold clampedWilsonC
    split_ifs with hle
    · exact hle
    · push Not at hle
      have hw_pos : 0 < ‖wilsonC a b K_ord k z‖ := lt_of_le_of_lt hB_nn hle
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hB_nn hw_pos.le),
        div_mul_cancel₀ B hw_pos.ne']
  · have hle_B : ‖wilsonC a b K_ord k z‖ ≤ B := by
      refine hbd.trans ?_
      dsimp only [B, wilsonCoeffBound]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right 0 _) (Real.rpow_nonneg hzn_nn _))
        (pow_nonneg (by positivity) _)
    unfold clampedWilsonC
    split_ifs with hle
    · rfl
    · exact absurd hle_B hle

/-- **`CVBT2c` (`gball_taylor_match_iff_single_ope_defect` — zero open hypotheses):**
    Exact algebraic equivalence (`↔`) retiring the redundant `(S_jet, c_jet, C_match, ε_match)`
    existential jet split on `G_ball` in favor of a single `mcboBallCondOPEDefect` bound. -/
theorem gball_taylor_match_iff_single_ope_defect
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) {M r_pair K_ord : ℕ} [NeZero M]
    (σ₀ σ_L σ_R σ_C : Site4D (cube4 M))
    (φ_a φ_b : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ)
    (c_id : ℂ) (c_ope : Fin K_ord → ℂ)
    (φ_ope : Fin K_ord → Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ)
    (z : Spacetime4) (W : Link4D (cube4 M) → G) (B_ope : ℝ) (hB : 0 ≤ B_ope) :
    ‖mcboBallCondOPEDefect G s β M r_pair σ₀ φ_a σ_L φ_b σ_R c_id K_ord c_ope φ_ope σ_C W‖ ≤
        B_ope ↔
      ∃ (B₁ B₂ : ℝ) (S_jet : Finset (Fin 4 → ℕ)) (c_jet : (Fin 4 → ℕ) → ℂ),
        B₁ + B₂ ≤ B_ope ∧
        ‖((ballCondExpect G s β M r_pair σ₀ (fun U ↦ φ_a σ_L U * φ_b σ_R U) W : ℝ) : ℂ) -
            ∑ α ∈ S_jet, c_jet α * (monom4D α z : ℂ)‖ ≤ B₁ ∧
        ‖(∑ α ∈ S_jet, c_jet α * (monom4D α z : ℂ)) -
            (c_id + ∑ k : Fin K_ord,
              c_ope k * ((ballCondExpect G s β M r_pair σ₀ (φ_ope k σ_C) W : ℝ) : ℂ))‖ ≤ B₂ := by
  have _ := hB
  constructor
  · intro hdef
    refine ⟨B_ope, 0, {(0 : Fin 4 → ℕ)},
      fun _ ↦ c_id + ∑ k : Fin K_ord,
        c_ope k * ((ballCondExpect G s β M r_pair σ₀ (φ_ope k σ_C) W : ℝ) : ℂ),
      by ring_nf; exact le_rfl, ?_, ?_⟩
    · rw [Finset.sum_singleton]
      have hm0 : monom4D (0 : Fin 4 → ℕ) z = 1 := by
        unfold monom4D; simp
      rw [hm0, Complex.ofReal_one, mul_one]
      have heq : ((ballCondExpect G s β M r_pair σ₀ (fun U ↦ φ_a σ_L U * φ_b σ_R U) W : ℝ) : ℂ) -
          (c_id + ∑ k : Fin K_ord,
            c_ope k * ((ballCondExpect G s β M r_pair σ₀ (φ_ope k σ_C) W : ℝ) : ℂ)) =
          mcboBallCondOPEDefect G s β M r_pair σ₀ φ_a σ_L φ_b σ_R c_id K_ord c_ope φ_ope σ_C W := by
        unfold mcboBallCondOPEDefect; ring
      rwa [heq]
    · rw [Finset.sum_singleton]
      have hm0 : monom4D (0 : Fin 4 → ℕ) z = 1 := by
        unfold monom4D; simp
      rw [hm0, Complex.ofReal_one, mul_one, sub_self, norm_zero]
  · rintro ⟨B₁, B₂, S_jet, c_jet, hsum, h1, h2⟩
    exact (mcboBallCondOPEDefect_of_evenTaylor_and_wilsonMatch G s β σ₀ σ_L σ_R σ_C φ_a φ_b
      c_id c_ope φ_ope S_jet c_jet z W h1 h2).trans hsum

/-- **`CVBT2d` (`rho_mul_inv_pow9_le_rpow_opeRem` — zero open hypotheses):**
    Whenever `0 < euclidNorm4 z ≤ 1` and
    `ρ ≤ (euclidNorm4 z) ^ (Nat.ceil (max 0 (E_ope.M K_ord)) + 9)`, the `ρ`-ball variation scale
    satisfies `ρ / (euclidNorm4 z) ^ 9 ≤ (euclidNorm4 z) ^ (E_ope.M K_ord)`, reducing
    `mcboBallCondOPEDefect` across **all** `(u_L, u_R)` in the `ρ`-balls around
    `x₀ ± (1 / 2) • z` to its value at the **single symmetric midpoint pair**
    `(x₀ + (1 / 2) • z, x₀ - (1 / 2) • z)` whenever cell variation is `O(ρ / |z|^9 + ε_lip)`. -/
theorem rho_mul_inv_pow9_le_rpow_opeRem
    (E_ope : OPERemainderExponent4D) (K_ord : ℕ) {z : Spacetime4} {ρ : ℝ}
    (hz_pos : 0 < euclidNorm4 z) (hz_le1 : euclidNorm4 z ≤ 1)
    (hρ_cap : ρ ≤ (euclidNorm4 z) ^ (Nat.ceil (max 0 (E_ope.M K_ord)) + 9)) :
    ρ / (euclidNorm4 z) ^ 9 ≤ (euclidNorm4 z) ^ (E_ope.M K_ord) := by
  set zn : ℝ := euclidNorm4 z
  set N_c : ℕ := Nat.ceil (max 0 (E_ope.M K_ord))
  have hdiv_le : ρ / zn ^ 9 ≤ zn ^ N_c := by
    rw [div_le_iff₀ (pow_pos hz_pos 9), ← pow_add]
    exact hρ_cap
  have hexp_le : E_ope.M K_ord ≤ (N_c : ℝ) :=
    (le_max_right 0 (E_ope.M K_ord)).trans (Nat.le_ceil _)
  have hrpow_anti : zn ^ (N_c : ℝ) ≤ zn ^ (E_ope.M K_ord) :=
    Real.rpow_le_rpow_of_exponent_ge hz_pos hz_le1 hexp_le
  rw [Real.rpow_natCast] at hrpow_anti
  exact hdiv_le.trans hrpow_anti


/-! ## Section 3 (`CVBT3`): `37 → 36` Minimal Ward-Kernel Bundle & `ClayCompleteYangMills4D` Weld -/

/-- **`CVBT3a` (`Layer3BIdentityCoverMinimalWardKernelHyp` — `36` top-level conjuncts, zero
    `let`/`letI`/`have`/`haveI` in `Prop` signature):**
    Upgrades `Layer3BIdentityCoverPolyTowerReducedHyp` (`PTVS3c-1`, `37` top-level conjuncts) by:
    1. **Retiring `c_vac`, `Y_col`, and 4 inner sub-conjuncts of `#13` unconditionally** via
       `intrinsicCollarWeibullVar_laws` (`CVBT1b-1`) and
       `coldVacuum_shift_of_collarDiff_mgf_and_tail` (`CVBT1b-2`);
    2. **Retiring top-level conjunct `#45` (`hWilsonC_power_log_bound`) unconditionally
       (`37 → 36` top-level conjuncts)** via `clampedWilsonC` (`CVBT2b`);
    3. **Retiring `S_jet`, `c_jet`, `C_match`, and `ε_match` in `#46` (`G_ball` OPE)** via
       `gball_taylor_match_iff_single_ope_defect` (`CVBT2c`), collapsing the two jet inequalities
       into a single `mcboBallCondOPEDefect` bound. -/
def Layer3BIdentityCoverMinimalWardKernelHyp
    {G : Type}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_faith : FaithfulGaugeCarrier G d_F)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁]
    (β_cross : ℝ) (δβ β_sc : ℕ → ℝ) (K : ℕ → ℕ) (ν₀ : ℕ → ℕ)
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F_s : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n Q F_s) = S n F_s)
    (hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0) : Prop :=
  ∃ (base_renorm : CurvatureRenormTower4D) (d_poly : FullChannelIdx4D → ℕ) (z_tr : ℝ)
    (γ_lf M_mgf r_UV : ℝ)
    (L_weib : FullChannelIdx4D → ℕ)
    (p_uv : FullChannelIdx4D → ℕ)
    (c_col : FullChannelIdx4D → ℝ)
    (θ_sign : FullChannelIdx4D → ℝ)
    (SectorIdx : Type) (secDim : SectorIdx → ℕ)
    (basisChan : (Σ s : SectorIdx, Fin (secDim s)) ↪ FullChannelIdx4D)
    (secScalar : SectorIdx) (idxScalar : Fin (secDim secScalar))
    (secPseudo : SectorIdx) (idxPseudo : Fin (secDim secPseudo))
    (secStress : SectorIdx) (equivStress : (Fin 4 × Fin 4) ≃ Fin (secDim secStress))
    (secCurv : SectorIdx)
    (equivCurv : (Fin 4 × Fin 4 × Fin 4 × Fin 4) ≃ Fin (secDim secCurv))
    (toBasis : FullChannelIdx4D → ((Σ s : SectorIdx, Fin (secDim s)) →₀ ℝ))
    (D_so4 : ∀ s : SectorIdx,
      Matrix.specialOrthogonalGroup (Fin 4) ℝ → Fin (secDim s) → Fin (secDim s) → ℝ)
    (M_cso4 : ∀ s : SectorIdx,
      ComplexSO4 →* Matrix (Fin (secDim s)) (Fin (secDim s)) ℂ)
    (R_0mp t_0mp v_0mp : ℝ) (f_0mp : SchwartzMap Spacetime4 ℂ)
    (R_st t_st v_st : ℝ) (f_st : SchwartzMap Spacetime4 ℂ)
    (q_norm : ℕ)
    (E_ope : OPERemainderExponent4D)
    (opeBasis : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
      Fin K_ord → FullChannelIdx4D)
    (offScalarIdentityC : CurvatureChannelTag4D → CurvatureChannelTag4D → Spacetime4 → ℂ)
    (wilsonC : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
      Fin K_ord → Spacetime4 → ℂ)
    (logPower : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) → Fin K_ord → ℕ)
    (ampBound : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) → Fin K_ord → ℝ),
    z_tr ≠ 0 ∧
    Tendsto base_renorm.Z_trace_mix atTop (𝓝 z_tr) ∧
    0 < γ_lf ∧ 0 < r_UV ∧
    (∀ α : FullChannelIdx4D,
      ∃ (C_lf_1 : ℝ)
        (G_loc : ∀ m : ℕ, ℕ → Set (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G)),
        (∀ m R, MeasurableSet (G_loc m R)) ∧
        (∀ (m R : ℕ) (U₁ U₂ : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
          (∀ e, ballLinkPred (twoLoopTorusSide M₁ K m) (2 * R + 1) 0 e → U₁ e = U₂ e) →
          (U₁ ∈ G_loc m R ↔ U₂ ∈ G_loc m R)) ∧
        ∀ {δ : ℝ}, 0 < δ → δ ≤ r_UV →
          ∀ᶠ m : ℕ in atTop,
            (∀ W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G,
              ballCondExpect G F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m)
                (2 * uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) + 1) 0
                ((G_loc m (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m))).indicator
                  (fun U ↦ Real.exp
                    (intrinsicCollarWeibullVar G F_sc.wilsonPlaq (β_sc m)
                      (twoLoopTorusSide M₁ K m)
                      (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m))
                      (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
                        (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly
                          base_renorm) p_uv α m)
                      (c_col α) (p_uv α) (L_weib α) U))) W ≤
                max 1 M_mgf) ∧
            ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              ((G_loc m (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m)))ᶜ.indicator
                fun _ ↦ (1 : ℝ)) ≤
              C_lf_1 * Real.exp
                (-(γ_lf * (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) : ℝ)))) ∧
    (∀ t : CurvatureChannelTag4D, θ_sign (embedTag4D t) = tagThetaSign4D t) ∧
    (∀ α : FullChannelIdx4D, θ_sign α = 1 ∨ θ_sign α = -1) ∧
    (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (twoLoopSpacing ℓ_conf M₁ m) n
            (fun i ↦ cellRefl0SymPartner (θ_sign (αs i))
              (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
                (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm)
                p_uv (αs i) m)) F_s.1 -
          latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (twoLoopSpacing ℓ_conf M₁ m) n
            (fun i ↦ idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
              (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm)
              p_uv (αs i) m) F_s.1)
        atTop (𝓝 0)) ∧
    (∀ i : Fin (secDim secScalar), i = idxScalar) ∧
    basisChan ⟨secScalar, idxScalar⟩ = embedTag4D .scalar0pp ∧
    (∀ i : Fin (secDim secPseudo), i = idxPseudo) ∧
    basisChan ⟨secPseudo, idxPseudo⟩ = embedTag4D .pseudoscalar0mp ∧
    (∀ p : Fin 4 × Fin 4, basisChan ⟨secStress, equivStress p⟩ = embedTag4D (.stress2pp p.1 p.2)) ∧
    (∀ p : Fin 4 × Fin 4 × Fin 4 × Fin 4,
      basisChan ⟨secCurv, equivCurv p⟩ = embedTag4D (.curvQuad p.1 p.2.1 p.2.2.1 p.2.2.2)) ∧
    (∀ u : Σ s : SectorIdx, Fin (secDim s), toBasis (basisChan u) = Finsupp.single u 1) ∧
    (∀ (α : FullChannelIdx4D) (u : Σ s : SectorIdx, Fin (secDim s)),
      u ∈ (toBasis α).support → θ_sign (basisChan u) = θ_sign α) ∧
    (∀ (m : ℕ) (α : FullChannelIdx4D) (x : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
      latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
          (twoLoopCubeField4D L ℓ_conf M₁ β_cross δβ K)
          (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm)
          α m x U =
        ∑ u ∈ (toBasis α).support,
          toBasis α u *
            latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
              (twoLoopCubeField4D L ℓ_conf M₁ β_cross δβ K)
              (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm)
              (basisChan u) m x U) ∧
    (∀ (s : SectorIdx) (i j : Fin (secDim s)), D_so4 s 1 i j = if i = j then 1 else 0) ∧
    (∀ (s : SectorIdx) (R₁ R₂ : Matrix.specialOrthogonalGroup (Fin 4) ℝ)
      (i j : Fin (secDim s)),
      D_so4 s (R₁ * R₂) i j = ∑ m : Fin (secDim s), D_so4 s R₁ i m * D_so4 s R₂ m j) ∧
    (∀ (s : SectorIdx) (i j : Fin (secDim s)),
      Continuous (fun R : Matrix.specialOrthogonalGroup (Fin 4) ℝ ↦ D_so4 s R i j)) ∧
    (∀ R : Matrix.specialOrthogonalGroup (Fin 4) ℝ, D_so4 secScalar R idxScalar idxScalar = 1) ∧
    (∀ R : Matrix.specialOrthogonalGroup (Fin 4) ℝ, D_so4 secPseudo R idxPseudo idxPseudo = 1) ∧
    (∀ (s : SectorIdx) (α : ℝ) (l i : Fin (secDim s)),
      θ_sign (basisChan ⟨s, i⟩) * D_so4 s (mcRot01SO4 (-α)) l i =
        θ_sign (basisChan ⟨s, l⟩) * D_so4 s (mcRot01SO4 α) l i) ∧
    (∀ (s : SectorIdx) (M : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
      (l i : Fin (secDim s)),
      θ_sign (basisChan ⟨s, i⟩) * D_so4 s (so4BlockSO3 M) l i =
        θ_sign (basisChan ⟨s, l⟩) * D_so4 s (so4BlockSO3 M) l i) ∧
    (∀ (s : SectorIdx) (i j : Fin (secDim s)),
      Differentiable ℂ (fun z : ℂ ↦ M_cso4 s (complexSO4Rot01 (Complex.I * z)) j i)) ∧
    (∀ g : ComplexSO4, M_cso4 secScalar g idxScalar idxScalar = 1) ∧
    (∀ g : ComplexSO4, M_cso4 secPseudo g idxPseudo idxPseudo = 1) ∧
    (∀ (g : ComplexSO4) (p q : Fin 4 × Fin 4),
      M_cso4 secStress g (equivStress p) (equivStress q) = mcWickConjMat2 g p q) ∧
    (∀ (g : ComplexSO4) (p q : Fin 4 × Fin 4 × Fin 4 × Fin 4),
      M_cso4 secCurv g (equivCurv p) (equivCurv q) = mcWickConjMat4 g p q) ∧
    (∀ (s : SectorIdx) (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ)
      (j i : Fin (secDim s)),
      M_cso4 s (embedSO4Real R) j i *
        fullWickPhase4D (canonicalWickPhaseInr θ_sign) (basisChan ⟨s, j⟩) =
        fullWickPhase4D (canonicalWickPhaseInr θ_sign) (basisChan ⟨s, i⟩) *
          (D_so4 s R j i : ℂ)) ∧
    (∀ (n : ℕ) (us : Fin n → Σ s : SectorIdx, Fin (secDim s))
      (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (twoLoopSpacing ℓ_conf M₁ m) n
            (fun i ↦ idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
              (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm)
              p_uv (basisChan (us i)) m)
            (offDiagO4N n ⟨R.1, R.2.1⟩ F).1 -
          ∑ js : (∀ i : Fin n, Fin (secDim (us i).1)),
            ((∏ i : Fin n, D_so4 (us i).1 R (js i) (us i).2 : ℝ) : ℂ) *
              latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                (twoLoopSpacing ℓ_conf M₁ m) n
                (fun i ↦ idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
                  (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm)
                  p_uv (basisChan ⟨(us i).1, js i⟩) m) F.1)
        atTop (𝓝 0)) ∧
    (∀ ν_dir : Fin 4,
      ∃ (r_sd k_terms : ℕ)
        (e_at : ∀ m : ℕ, Fin k_terms → Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
          Link4D (cube4 (twoLoopTorusSide M₁ K m)))
        (g_step : ∀ _m : ℕ, Fin k_terms → G)
        (K_pre : ∀ m : ℕ, Fin k_terms → Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
          (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) → ℝ),
        (∀ (m : ℕ) (α : Fin k_terms) (x : Site4D (cube4 (twoLoopTorusSide M₁ K m))),
          SiteNear4D (cube4 (twoLoopTorusSide M₁ K m)) r_sd x (e_at m α x).1 ∧
          Continuous (K_pre m α x)) ∧
        ∀ (r_ord : ℕ) (ξ₀ : Fin (r_ord + 2) → FullChannelIdx4D) (i₀ : Fin (r_ord + 2))
          (G_s : OffDiagSchwartzSubmodule (r_ord + 2)),
          Tendsto (fun m : ℕ ↦
            latticeMixedSchwinger L.carrier.wilsonPlaq
              (twoLoopBetaSchedule G L β_cross δβ m)
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) (r_ord + 2)
              (Function.update
                (fun j ↦ latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                  (twoLoopCubeField4D L ℓ_conf M₁ β_cross δβ K)
                  (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm)
                  (ξ₀ j) m) i₀
                (fun x U ↦ latRenormSymDivStress L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                    (twoLoopCubeField4D L ℓ_conf M₁ β_cross δβ K)
                    (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly
                      base_renorm)
                    (twoLoopSpacing ℓ_conf M₁ m) m ν_dir x U -
                  localFiniteStepSDOp L.carrier.wilsonPlaq
                    (twoLoopBetaSchedule G L β_cross δβ m) (e_at m) (g_step m)
                    (K_pre m) x U)) G_s.1)
            atTop (𝓝 0)) ∧
    (∃ (hR_0mp : 0 < R_0mp) (ht_0mp : 0 < t_0mp), 0 < v_0mp ∧
      ∃ (hf_0mp_bdd : ∀ v : Spacetime4, f_0mp v ≠ 0 → euclidNormSq4 v ≤ R_0mp ^ 2)
        (hf_0mp_pos : ∀ v : Spacetime4, f_0mp v ≠ 0 → t_0mp ≤ v 0),
        ∀ᶠ m : ℕ in atTop,
          v_0mp ≤ θ_sign (embedTag4D .pseudoscalar0mp) *
            (latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (twoLoopSpacing ℓ_conf M₁ m) 2
              ![idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
                  (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm)
                  p_uv (embedTag4D .pseudoscalar0mp) m,
                idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
                  (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm)
                  p_uv (embedTag4D .pseudoscalar0mp) m]
              (reflPairOffDiag R_0mp hR_0mp t_0mp ht_0mp f_0mp
                hf_0mp_bdd hf_0mp_pos).1).re) ∧
    (∃ (hR_st : 0 < R_st) (ht_st : 0 < t_st), 0 < v_st ∧
      ∃ (hf_st_bdd : ∀ v : Spacetime4, f_st v ≠ 0 → euclidNormSq4 v ≤ R_st ^ 2)
        (hf_st_pos : ∀ v : Spacetime4, f_st v ≠ 0 → t_st ≤ v 0),
        ∀ᶠ m : ℕ in atTop,
          v_st ≤ θ_sign (embedTag4D (.stress2pp 0 1)) *
            (latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (twoLoopSpacing ℓ_conf M₁ m) 2
              ![idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
                  (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm)
                  p_uv (embedTag4D (.stress2pp 0 1)) m,
                idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
                  (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm)
                  p_uv (embedTag4D (.stress2pp 0 1)) m]
              (reflPairOffDiag R_st hR_st t_st ht_st f_st
                hf_st_bdd hf_st_pos).1).re) ∧
    (∀ (μ : ℕ → ℕ), StrictMono μ →
     ∀ (S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ),
      IsQuotientMixedLatticeLimitAlong L F_faith ℓ_conf M₁ β_cross δβ K
        (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm)
        (fun k : ℕ ↦ ν₀ (μ k)) S_mix →
     ∀ (sys : MCTensorSO4System S S_mix θ_sign)
      (hTimeRefl : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
        S_mix n αs (offDiagO4N n thetaMat4D F_s) =
          ((∏ i : Fin n, θ_sign (αs i) : ℝ) : ℂ) * S_mix n αs F_s),
      (∃ (i j k l : Fin 4) (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
        (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
        ⟪mcSysVacuum sys hTimeRefl,
          mcSysChannelState sys hTimeRefl (embedTag4D (.curvQuad i j k l)) f⟫_ℂ = 0 ∧
        ∀ (c₀ c₁ : ℂ) (c₂ : Fin 4 → Fin 4 → ℂ),
          mcSysChannelState sys hTimeRefl (embedTag4D (.curvQuad i j k l)) f ≠
            c₀ • mcSysChannelState sys hTimeRefl (embedTag4D .scalar0pp) f +
              c₁ • mcSysChannelState sys hTimeRefl (embedTag4D .pseudoscalar0mp) f +
              ∑ μ : Fin 4, ∑ ν_idx : Fin 4,
                c₂ μ ν_idx • mcSysChannelState sys hTimeRefl
                  (embedTag4D (.stress2pp μ ν_idx)) f) ∧
      (∀ w : DisplacedPlaqMonomial4D, IsProperPlaqWord4D w →
        ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
          (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
          ⟪mcSysVacuum sys hTimeRefl,
            mcSysChannelState sys hTimeRefl (embedPoly4D w) f⟫_ℂ = 0 ∧
          mcSysChannelState sys hTimeRefl (embedPoly4D w) f ≠ 0) ∧
      (∀ p : ClosedLoopPoly4D, IsNontrivialClosedLoopPoly4D L.carrier.rep p →
        ∀ f : SchwartzMap Spacetime4 ℂ,
          (Finset.Iic (q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1),
            q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1))).sup
              (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f ≤ 1 →
          ‖mcSysChannelState sys hTimeRefl (embedLoopPoly4D p) f -
            ⟪mcSysVacuum sys hTimeRefl,
              mcSysChannelState sys hTimeRefl (embedLoopPoly4D p) f⟫_ℂ •
              mcSysVacuum sys hTimeRefl‖ ≤ 1) ∧
      (∀ p : ClosedLoopPoly4D, IsNontrivialClosedLoopPoly4D L.carrier.rep p →
        ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
          (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
          (Finset.Iic (q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1),
            q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1))).sup
              (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f ≤ 1 ∧
          ⟪mcSysVacuum sys hTimeRefl,
            mcSysChannelState sys hTimeRefl (embedLoopPoly4D p) f⟫_ℂ = 0 ∧
          (1 / 2 : ℝ) ≤ ‖mcSysChannelState sys hTimeRefl (embedLoopPoly4D p) f‖) ∧
      (∀ D : ℕ,
        ∃ (w : Fin D → DisplacedPlaqMonomial4D) (p : Fin D → ClosedLoopPoly4D)
          (f : Fin D → SchwartzMap Spacetime4 ℂ),
          (∀ i : Fin D, IsProperPlaqWord4D (w i)) ∧
          (∀ i : Fin D, IsNontrivialClosedLoopPoly4D L.carrier.rep (p i)) ∧
          (∀ i : Fin D,
            D ≤ fullChanDim4D (embedPoly4D (w i)) ∧ D ≤ fullChanDim4D (embedLoopPoly4D (p i))) ∧
          (∀ i : Fin D,
            ⟪mcSysVacuum sys hTimeRefl,
              mcSysChannelState sys hTimeRefl (embedPoly4D (w i)) (f i)⟫_ℂ = 0) ∧
          LinearIndependent ℂ (fun i : Fin D ↦
            mcSysChannelState sys hTimeRefl (embedPoly4D (w i))) ∧
          LinearIndependent ℂ (fun i : Fin D ↦
            mcSysChannelState sys hTimeRefl (embedLoopPoly4D (p i))) ∧
          LinearIndependent ℂ (fun i : Fin D ↦
            mcSysChannelState sys hTimeRefl (embedPoly4D (w i)) (f i))) ∧
      (∀ (r s : ℕ) (αs : Fin r → FullChannelIdx4D) (βs : Fin s → FullChannelIdx4D)
        {R₀ : ℝ} (hR₀ : 0 < R₀)
        (f : Fin r → SchwartzMap Spacetime4 ℂ) (g : Fin s → SchwartzMap Spacetime4 ℂ)
        (hf : ∀ k : Fin r, ∀ v : Spacetime4, f k v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2)
        (hg : ∀ k : Fin s, ∀ v : Spacetime4, g k v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2)
        (ν_dir : Fin 4),
        Tendsto (fun R_idx : ℕ ↦
          ⟪mcSysState sys hTimeRefl r αs (schwartzProdOfCpt r R₀ f hR₀ hf),
            mcSysState sys hTimeRefl (s + 1) (Fin.cons (embedTag4D (.stress2pp 0 ν_dir)) βs)
              (schwartzCons (canonicalSpatialCutoffSeq R_idx)
                (schwartzProdOfCpt s R₀ g hR₀ hg))⟫_ℂ)
          atTop
          (𝓝 ⟪mcSysState sys hTimeRefl r αs (schwartzProdOfCpt r R₀ f hR₀ hf),
            Complex.I • mcSysState sys hTimeRefl s βs
              (schwartzDirDerivCLM (fun _ : Fin s ↦ basisVec4 ν_dir)
                (schwartzProdOfCpt s R₀ g hR₀ hg))⟫_ℂ))) ∧
    (∀ (a b : CurvatureChannelTag4D) (K_ord : ℕ) (x₀ : Spacetime4),
      ∃ C_ope : ℝ,
        ∀ (z : Spacetime4) (ρ : ℝ),
          0 < euclidNorm4 z → euclidNorm4 z ≤ r_UV →
          0 < ρ → 4 * ρ ≤ euclidNorm4 z →
          ρ ≤ (euclidNorm4 z) ^ (Nat.ceil (max 0 (E_ope.M K_ord)) + 9) →
          ∃ (G_ball : ∀ m : ℕ, Set (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G))
            (C_lf_ball : ℝ) (ε_ope : ℕ → ℝ),
            0 ≤ C_lf_ball ∧ Tendsto ε_ope atTop (𝓝 0) ∧
            (∀ m : ℕ, MeasurableSet (G_ball m)) ∧
            ∀ᶠ m_idx : ℕ in atTop,
              ymExpect4D G F_sc.wilsonPlaq (β_sc m_idx)
                  (cube4 (twoLoopTorusSide M₁ K m_idx))
                  ((G_ball m_idx)ᶜ.indicator (fun _ ↦ (1 : ℝ))) ≤
                C_lf_ball * Real.exp
                  (-(γ_lf *
                    (mcboPairBallRadius (euclidNorm4 z)
                      (twoLoopSpacing ℓ_conf M₁ m_idx) : ℝ))) ∧
              ∀ (u_L u_R : Spacetime4),
                euclidNormSq4 (u_L - (x₀ + (1 / 2 : ℝ) • z)) ≤ ρ ^ 2 →
                euclidNormSq4 (u_R - (x₀ - (1 / 2 : ℝ) • z)) ≤ ρ ^ 2 →
                ∀ W ∈ G_ball m_idx,
                  ‖mcboBallCondOPEDefect G F_sc.wilsonPlaq (β_sc m_idx)
                      (twoLoopTorusSide M₁ K m_idx)
                      (mcboPairBallRadius (euclidNorm4 z)
                        (twoLoopSpacing ℓ_conf M₁ m_idx))
                      (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
                        (fun μ ↦ ⌊x₀ μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋))
                      (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
                        (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K
                          d_poly base_renorm) p_uv (embedTag4D a) m_idx)
                      (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
                        (fun μ ↦ ⌊u_L μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋))
                      (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
                        (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K
                          d_poly base_renorm) p_uv (embedTag4D b) m_idx)
                      (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
                        (fun μ ↦ ⌊u_R μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋))
                      (opeIdentityTerm4D hC₀ S hlaws ho4 hreal offScalarIdentityC a b z)
                      K_ord
                      (fun k_idx ↦
                        clampedWilsonC opeBasis logPower ampBound wilsonC a b K_ord k_idx z)
                      (fun k_idx ↦
                        idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
                          (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K
                            d_poly base_renorm) p_uv (opeBasis a b K_ord k_idx) m_idx)
                      (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
                        (fun μ ↦
                          ⌊(u_L - (1 / 2 : ℝ) • z) μ /
                            twoLoopSpacing ℓ_conf M₁ m_idx⌋))
                      W‖ ≤
                    max 0 C_ope * (euclidNorm4 z) ^ (E_ope.M K_ord) + |ε_ope m_idx|)

/-- **`CVBT3b` (`Layer3BIdentityCoverMinimalWardKernelAtLatticeLimitHyp`):**
    Lattice-limit counterpart of `Layer3BIdentityCoverMinimalWardKernelHyp` (`0` `let`/`letI`/
    `have`/`haveI` in `Prop` signature). -/
def Layer3BIdentityCoverMinimalWardKernelAtLatticeLimitHyp
    {G : Type}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
    (ℓ_conf : ℝ) : Prop :=
  ∀ {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    {M₁ : ℕ} [NeZero M₁] (β_cross : ℝ) (δβ_G β_sc : ℕ → ℝ) (K : ℕ → ℕ)
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ)
      (F_s : OffDiagSchwartzSubmodule n), S n (offDiagO4N n Q F_s) = S n F_s)
    (hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0)
    (ν₀ : ℕ → ℕ),
    2 * oneLoopBetaSlope4D G L ≤ β_cross →
    (∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ_G m) →
    Tendsto δβ_G atTop (𝓝 0) →
    Tendsto K atTop atTop →
    (∀ m : ℕ, m ≤ K m) →
    (∀ m : ℕ,
      killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ_G m + 0 =
        β_sc m) →
    (∀ m : ℕ,
      swapDefect4D G F_sc.wilsonPlaq (β_sc m) (dyadicConfBase M₁ m) ≤ 1 / 80) →
    StrictMono ν₀ →
    (∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeSchwinger L.carrier.wilsonPlaq
          (twoLoopBetaSchedule G L β_cross δβ_G (ν₀ k))
          (cube4 (twoLoopTorusSide M₁ K (ν₀ k)))
          (twoLoopSpacing ℓ_conf M₁ (ν₀ k))
          (twoLoopCubeField4D L ℓ_conf M₁ β_cross δβ_G K (ν₀ k)) n F_s.1)
        atTop (𝓝 (S n F_s))) →
    EuclideanFields S (C₀ * (2 ^ 16 * Real.pi ^ 4)) 8 →
    Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag (hlaws.osHyp hC₀))
      (Real.log (20 / 17) / ℓ_conf) →
    (∀ f₁ : OffDiagSchwartzSubmodule 1,
      S 1 f₁ = 0 * (∫ x : SpacetimeN 1, f₁.1 x)) →
    (∃ T_u : SeparatedTestQuadruple4D, ursellCumulant4 S T_u ≠ 0) →
    (∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ k : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr L.carrier.wilsonPlaq
              (twoLoopBetaSchedule G L β_cross δβ_G (ν₀ k))
              (cube4 (twoLoopTorusSide M₁ K (ν₀ k)))
              (twoLoopSpacing ℓ_conf M₁ (ν₀ k))
              (twoLoopCubeField4D L ℓ_conf M₁ β_cross δβ_G K (ν₀ k)) 2 x -
            twoPointRadialAF (cAFCube L.repDim (killingRatio L) (simpleLieDim L))
              (euclidNorm4 (x 0 - x 1))| ≤ ε) →
    Layer3BIdentityCoverMinimalWardKernelHyp F_sc L F_faith
      ℓ_conf M₁ β_cross δβ_G β_sc K ν₀ hC₀ S hlaws ho4 hreal

/-- **`CVBT3c-1` (`polyTowerReduced_of_minimalWardKernel`):**
    Welds `CVBT1b-1`, `CVBT1b-2`, `CVBT2b`, and `CVBT2c` to promote the 36-conjunct
    `Layer3BIdentityCoverMinimalWardKernelHyp` to the 37-conjunct
    `Layer3BIdentityCoverPolyTowerReducedHyp` (`c_vac`, `Y_col`, `#45`, and `(S_jet, c_jet, C_match,
    ε_match)` reconstructed canonically). -/
theorem polyTowerReduced_of_minimalWardKernel
    {G : Type}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁]
    (β_cross : ℝ) (δβ β_sc : ℕ → ℝ) (K : ℕ → ℕ) (ν₀ : ℕ → ℕ)
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F_s : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n Q F_s) = S n F_s)
    (hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0)
    (hmwk : Layer3BIdentityCoverMinimalWardKernelHyp F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K ν₀
      hC₀ S hlaws ho4 hreal) :
    Layer3BIdentityCoverPolyTowerReducedHyp F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K ν₀
      hC₀ S hlaws ho4 hreal := by
  obtain ⟨base_renorm, d_poly, z_tr, γ_lf, M_mgf, r_UV, L_weib, p_uv, c_col, θ_sign,
    SectorIdx, secDim, basisChan, secScalar, idxScalar, secPseudo,
    idxPseudo, secStress, equivStress, secCurv, equivCurv, toBasis, D_so4, M_cso4,
    R_0mp, t_0mp, v_0mp, f_0mp, R_st, t_st, v_st, f_st, q_norm, E_ope,
    opeBasis, offScalarIdentityC, wilsonC, logPower, ampBound,
    hz_tr_ne, hZ_tr_lim, hγ_lf, hr_uv, hweib_min,
    hθ_tag, hθ_dichot, hrefl_sc_asymp,
    hSecScalar_dim, hBasis_scalar, hSecPseudo_dim, hBasis_pseudo, hBasis_stress, hBasis_curv,
    hToBasis_basis, hToBasis_theta, hToBasis_lat_eq,
    hD_one, hD_mul, hD_cont, hD_scalar, hD_pseudo, hD_rot01_theta, hD_so3_theta,
    hM_holo_rot01, hM_scalar, hM_pseudo, hM_stress, hM_curv, hM_embedSO4,
    hrot_sc_mc, hward_univ, h0mp, hst, hSpec_witnesses, hball_min⟩ := hmwk
  have hs_sc : Continuous F_sc.wilsonPlaq := F_sc.continuous_wilsonPlaq
  have hsp := twoLoopSpacing_properties hℓ (NeZero.pos M₁)
  refine ⟨base_renorm, d_poly, z_tr, γ_lf, M_mgf, r_UV,
    fun α ↦ max 1 (L_weib α), p_uv,
    fun α ↦ max 1 (c_col α),
    fun α ↦ max 1 (c_col α) * (Nat.factorial (max 1 (L_weib α)) : ℝ) * max 1 M_mgf + 1,
    θ_sign, SectorIdx, secDim, basisChan, secScalar, idxScalar, secPseudo,
    idxPseudo, secStress, equivStress, secCurv, equivCurv, toBasis, D_so4, M_cso4,
    R_0mp, t_0mp, v_0mp, f_0mp, R_st, t_st, v_st, f_st, q_norm, E_ope,
    opeBasis, offScalarIdentityC,
    clampedWilsonC opeBasis logPower ampBound wilsonC,
    logPower,
    fun a b K_ord k ↦ max 0 (ampBound a b K_ord k),
    hz_tr_ne, hZ_tr_lim, hγ_lf, hr_uv, ?_,
    hθ_tag, hθ_dichot, hrefl_sc_asymp,
    hSecScalar_dim, hBasis_scalar, hSecPseudo_dim, hBasis_pseudo, hBasis_stress, hBasis_curv,
    hToBasis_basis, hToBasis_theta, hToBasis_lat_eq,
    hD_one, hD_mul, hD_cont, hD_scalar, hD_pseudo, hD_rot01_theta, hD_so3_theta,
    hM_holo_rot01, hM_scalar, hM_pseudo, hM_stress, hM_curv, hM_embedSO4,
    hrot_sc_mc, hward_univ, h0mp, hst, hSpec_witnesses, ?_, ?_⟩
  · intro α
    obtain ⟨C_lf_1, G_loc, hG_meas, hG_loc, hev_α⟩ := hweib_min α
    let ψ_seq := fun m : ℕ ↦
      idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
        (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm)
        p_uv α m
    have hψ_cont : ∀ m : ℕ, Continuous (ψ_seq m 0) := fun m ↦
      (idcRawField_laws L F_faith ℓ_conf M₁ β_cross δβ K
        (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm)
        p_uv α m).1 0
    refine ⟨C_lf_1, G_loc,
      fun m R U ↦
        intrinsicCollarWeibullVar G F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m) R
          (ψ_seq m) (c_col α) (p_uv α) (L_weib α) U,
      hG_meas,
      fun m R ↦
        (intrinsicCollarWeibullVar_laws G hs_sc (β_sc m) (twoLoopTorusSide M₁ K m) R
          (ψ_seq m) (hψ_cont m) (c_col α) (p_uv α) (L_weib α)).2.1,
      fun m R U₁ U₂ hU ↦
        ⟨hG_loc m R U₁ U₂ hU,
          (intrinsicCollarWeibullVar_laws G hs_sc (β_sc m) (twoLoopTorusSide M₁ K m) R
            (ψ_seq m) (hψ_cont m) (c_col α) (p_uv α) (L_weib α)).2.2.1 U₁ U₂ hU⟩,
      fun {δ} hδ1 hδ2 ↦ ?_⟩
    have hev_mt := hev_α hδ1 hδ2
    have hev_vac := coldVacuum_shift_of_collarDiff_mgf_and_tail F_sc L F_faith hℓ hγ_lf
      M₁ β_cross δβ β_sc K d_poly p_uv (L_weib α) base_renorm α G_loc hG_meas hδ1 hev_mt
    set r_sw : ℕ := idcSwitchLevel
      (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm) α
    have hev_sep : ∀ᶠ m : ℕ in atTop,
        16 * ((r_sw : ℝ) + 3) * twoLoopSpacing ℓ_conf M₁ m ≤ δ := by
      have hlim0 : Tendsto (fun m : ℕ ↦ 16 * ((r_sw : ℝ) + 3) * twoLoopSpacing ℓ_conf M₁ m)
          atTop (𝓝 0) := by
        simpa only [mul_zero] using hsp.2.2.2.const_mul (16 * ((r_sw : ℝ) + 3))
      exact hlim0.eventually (Iic_mem_nhds hδ1)
    filter_upwards [hev_mt, hev_vac, hev_sep] with m hm_mt hm_vac hm_sep
    rcases hm_mt with ⟨hm_mgf, hm_tail⟩
    set M_m := twoLoopTorusSide M₁ K m
    set R_m := uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m)
    have hb_R := uvAnnulusRadius_bounds (r_loc := r_sw) (hsp.1 m) hδ1 hm_sep
    have hY_laws := intrinsicCollarWeibullVar_laws G hs_sc (β_sc m) M_m R_m (ψ_seq m)
      (hψ_cont m) (c_col α) (p_uv α) (L_weib α)
    have hψ_loc : ∀ U₁ U₂ : Link4D (cube4 M_m) → G,
        (∀ e : Link4D (cube4 M_m), ballLinkPred M_m R_m 0 e → U₁ e = U₂ e) →
        ψ_seq m 0 U₁ = ψ_seq m 0 U₂ :=
      (idcRawField_local_at_switchLevel L F_faith ℓ_conf M₁ β_cross δβ K
        (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm)
        p_uv α m 0).2 hb_R.2.1
    refine ⟨fun U _ ↦ hY_laws.1 U, fun U _ ↦ ?_, ?_, hm_mgf, hm_tail⟩
    · have hmax_c : max 0 (max 1 (c_col α)) = max 1 (c_col α) :=
        max_eq_right (zero_le_one.trans (le_max_left 1 (c_col α)))
      rw [hmax_c]
      exact (hY_laws.2.2.2 hb_R.1 hψ_loc U).le
    · have hvac_nn : 0 ≤ max 1 (c_col α) * (Nat.factorial (max 1 (L_weib α)) : ℝ) *
          max 1 M_mgf + 1 := by positivity
      rw [max_eq_right hvac_nn]
      exact hm_vac
  · intro a b K_ord k z _ _
    exact (clampedWilsonC_laws opeBasis logPower ampBound wilsonC a b K_ord k z).1
  · intro a b K_ord x₀
    obtain ⟨C_ope, hC_ope⟩ := hball_min a b K_ord x₀
    refine ⟨C_ope, 0, fun z ρ hz1 hz2 hρ1 hρ2 hρ3 ↦ ?_⟩
    obtain ⟨G_ball, C_lf_ball, ε_ope, hClf_nn, hε_lim, hG_meas, hev_b⟩ :=
      hC_ope z ρ hz1 hz2 hρ1 hρ2 hρ3
    refine ⟨G_ball, C_lf_ball, ε_ope, fun _ ↦ 0, {(0 : Fin 4 → ℕ)},
      hClf_nn, hε_lim, tendsto_const_nhds, hG_meas, ?_⟩
    filter_upwards [hev_b] with m_idx hm_idx
    rcases hm_idx with ⟨hm_tail, hm_def⟩
    refine ⟨hm_tail, fun u_L u_R huL huR W hW ↦ ?_⟩
    set B_m : ℝ := max 0 C_ope * (euclidNorm4 z) ^ (E_ope.M K_ord) + |ε_ope m_idx|
    have hBm_nn : 0 ≤ B_m := add_nonneg
      (mul_nonneg (le_max_left 0 _) (Real.rpow_nonneg (Real.sqrt_nonneg _) _)) (abs_nonneg _)
    refine ⟨fun _ ↦
      opeIdentityTerm4D hC₀ S hlaws ho4 hreal offScalarIdentityC a b z +
        ∑ k_idx : Fin K_ord,
          clampedWilsonC opeBasis logPower ampBound wilsonC a b K_ord k_idx z *
            ((ballCondExpect G F_sc.wilsonPlaq (β_sc m_idx)
              (twoLoopTorusSide M₁ K m_idx)
              (mcboPairBallRadius (euclidNorm4 z) (twoLoopSpacing ℓ_conf M₁ m_idx))
              (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
                (fun μ ↦ ⌊x₀ μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋))
              (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
                (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm)
                p_uv (opeBasis a b K_ord k_idx) m_idx
                (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
                  (fun μ ↦
                    ⌊(u_L - (1 / 2 : ℝ) • z) μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋)))
              W : ℝ) : ℂ), ?_, ?_⟩
    · rw [Finset.sum_singleton]
      have hm0 : monom4D (0 : Fin 4 → ℕ) z = 1 := by unfold monom4D; simp
      rw [hm0, Complex.ofReal_one, mul_one]
      have heq_def :
          ((ballCondExpect G F_sc.wilsonPlaq (β_sc m_idx)
              (twoLoopTorusSide M₁ K m_idx)
              (mcboPairBallRadius (euclidNorm4 z) (twoLoopSpacing ℓ_conf M₁ m_idx))
              (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
                (fun μ ↦ ⌊x₀ μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋))
              (fun U ↦
                idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
                  (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K
                    d_poly base_renorm) p_uv (embedTag4D a) m_idx
                  (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
                    (fun μ ↦ ⌊u_L μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋)) U *
                idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
                  (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K
                    d_poly base_renorm) p_uv (embedTag4D b) m_idx
                  (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
                    (fun μ ↦ ⌊u_R μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋)) U)
              W : ℝ) : ℂ) -
            (opeIdentityTerm4D hC₀ S hlaws ho4 hreal offScalarIdentityC a b z +
              ∑ k_idx : Fin K_ord,
                clampedWilsonC opeBasis logPower ampBound wilsonC a b K_ord k_idx z *
                  ((ballCondExpect G F_sc.wilsonPlaq (β_sc m_idx)
                    (twoLoopTorusSide M₁ K m_idx)
                    (mcboPairBallRadius (euclidNorm4 z) (twoLoopSpacing ℓ_conf M₁ m_idx))
                    (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
                      (fun μ ↦ ⌊x₀ μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋))
                    (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
                      (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K
                        d_poly base_renorm) p_uv (opeBasis a b K_ord k_idx) m_idx
                      (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
                        (fun μ ↦
                          ⌊(u_L - (1 / 2 : ℝ) • z) μ /
                            twoLoopSpacing ℓ_conf M₁ m_idx⌋))) W : ℝ) : ℂ)) =
          mcboBallCondOPEDefect G F_sc.wilsonPlaq (β_sc m_idx)
            (twoLoopTorusSide M₁ K m_idx)
            (mcboPairBallRadius (euclidNorm4 z) (twoLoopSpacing ℓ_conf M₁ m_idx))
            (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
              (fun μ ↦ ⌊x₀ μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋))
            (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
              (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K
                d_poly base_renorm) p_uv (embedTag4D a) m_idx)
            (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
              (fun μ ↦ ⌊u_L μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋))
            (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
              (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K
                d_poly base_renorm) p_uv (embedTag4D b) m_idx)
            (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
              (fun μ ↦ ⌊u_R μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋))
            (opeIdentityTerm4D hC₀ S hlaws ho4 hreal offScalarIdentityC a b z) K_ord
            (fun k_idx ↦
              clampedWilsonC opeBasis logPower ampBound wilsonC a b K_ord k_idx z)
            (fun k_idx ↦
              idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
                (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K
                  d_poly base_renorm) p_uv (opeBasis a b K_ord k_idx) m_idx)
            (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
              (fun μ ↦
                ⌊(u_L - (1 / 2 : ℝ) • z) μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋))
            W := by
        unfold mcboBallCondOPEDefect; ring
      have _ := hBm_nn
      rw [heq_def]
      exact hm_def u_L u_R huL huR W hW
    · rw [Finset.sum_singleton]
      have hm0 : monom4D (0 : Fin 4 → ℕ) z = 1 := by unfold monom4D; simp
      rw [hm0, Complex.ofReal_one, mul_one, sub_self, norm_zero]
      positivity

/-- **`CVBT3c-2` (`polyTowerReduced_iff_minimalWardKernel`):**
    Exact lossless equivalence (`↔`) between the 37-conjunct
    `Layer3BIdentityCoverPolyTowerReducedHyp` and the 36-conjunct
    `Layer3BIdentityCoverMinimalWardKernelHyp` whenever `0 < ℓ_conf`, proving that retiring
    `c_vac`, `Y_col`, `#45`, and `(S_jet, c_jet, C_match, ε_match)` loses zero generality. -/
theorem polyTowerReduced_iff_minimalWardKernel
    {G : Type}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁]
    (β_cross : ℝ) (δβ β_sc : ℕ → ℝ) (K : ℕ → ℕ) (ν₀ : ℕ → ℕ)
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F_s : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n Q F_s) = S n F_s)
    (hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0) :
    Layer3BIdentityCoverPolyTowerReducedHyp F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K ν₀
        hC₀ S hlaws ho4 hreal ↔
      Layer3BIdentityCoverMinimalWardKernelHyp F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K ν₀
        hC₀ S hlaws ho4 hreal := by
  refine ⟨fun hpt ↦ ?_, polyTowerReduced_of_minimalWardKernel F_sc L F_faith hℓ M₁ β_cross δβ
    β_sc K ν₀ hC₀ S hlaws ho4 hreal⟩
  obtain ⟨base_renorm, d_poly, z_tr, γ_lf, M_mgf, r_UV, L_weib, p_uv, c_col, _c_vac, θ_sign,
    SectorIdx, secDim, basisChan, secScalar, idxScalar, secPseudo,
    idxPseudo, secStress, equivStress, secCurv, equivCurv, toBasis, D_so4, M_cso4,
    R_0mp, t_0mp, v_0mp, f_0mp, R_st, t_st, v_st, f_st, q_norm, E_ope,
    opeBasis, offScalarIdentityC, wilsonC, logPower, ampBound,
    hz_tr_ne, hZ_tr_lim, hγ_lf, hr_uv, hweib_pt,
    hθ_tag, hθ_dichot, hrefl_sc_asymp,
    hSecScalar_dim, hBasis_scalar, hSecPseudo_dim, hBasis_pseudo, hBasis_stress, hBasis_curv,
    hToBasis_basis, hToBasis_theta, hToBasis_lat_eq,
    hD_one, hD_mul, hD_cont, hD_scalar, hD_pseudo, hD_rot01_theta, hD_so3_theta,
    hM_holo_rot01, hM_scalar, hM_pseudo, hM_stress, hM_curv, hM_embedSO4,
    hrot_sc_mc, hward_univ, h0mp, hst, hSpec_witnesses, hWilsonC_bd, hball_pt⟩ := hpt
  have hs_sc : Continuous F_sc.wilsonPlaq := F_sc.continuous_wilsonPlaq
  have hsp := twoLoopSpacing_properties hℓ (NeZero.pos M₁)
  refine ⟨base_renorm, d_poly, z_tr, γ_lf, Real.exp 1 * max 1 M_mgf, r_UV,
    L_weib, p_uv, c_col, θ_sign,
    SectorIdx, secDim, basisChan, secScalar, idxScalar, secPseudo,
    idxPseudo, secStress, equivStress, secCurv, equivCurv, toBasis, D_so4, M_cso4,
    R_0mp, t_0mp, v_0mp, f_0mp, R_st, t_st, v_st, f_st, q_norm, E_ope,
    opeBasis, offScalarIdentityC, wilsonC, logPower, ampBound,
    hz_tr_ne, hZ_tr_lim, hγ_lf, hr_uv, ?_,
    hθ_tag, hθ_dichot, hrefl_sc_asymp,
    hSecScalar_dim, hBasis_scalar, hSecPseudo_dim, hBasis_pseudo, hBasis_stress, hBasis_curv,
    hToBasis_basis, hToBasis_theta, hToBasis_lat_eq,
    hD_one, hD_mul, hD_cont, hD_scalar, hD_pseudo, hD_rot01_theta, hD_so3_theta,
    hM_holo_rot01, hM_scalar, hM_pseudo, hM_stress, hM_curv, hM_embedSO4,
    hrot_sc_mc, hward_univ, h0mp, hst, hSpec_witnesses, ?_⟩
  · intro α
    obtain ⟨C_lf_1, G_loc, Y_col, hG_meas, hY_cont, hGY_loc, hev_α⟩ := hweib_pt α
    refine ⟨C_lf_1, G_loc, hG_meas, fun m R U₁ U₂ hU ↦ (hGY_loc m R U₁ U₂ hU).1,
      fun {δ} hδ1 hδ2 ↦ ?_⟩
    set r_sw : ℕ := idcSwitchLevel
      (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm) α
    have hev_sep : ∀ᶠ m : ℕ in atTop,
        16 * ((r_sw : ℝ) + 3) * twoLoopSpacing ℓ_conf M₁ m ≤ δ := by
      have hlim0 : Tendsto (fun m : ℕ ↦ 16 * ((r_sw : ℝ) + 3) * twoLoopSpacing ℓ_conf M₁ m)
          atTop (𝓝 0) := by
        simpa only [mul_zero] using hsp.2.2.2.const_mul (16 * ((r_sw : ℝ) + 3))
      exact hlim0.eventually (Iic_mem_nhds hδ1)
    filter_upwards [hev_α hδ1 hδ2, hev_sep] with m hm hm_sep
    rcases hm with ⟨hY_nn, hcol_bd, _hvac_bd, hmgf_bd, htail_bd⟩
    let M_m := twoLoopTorusSide M₁ K m
    let R_m := uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m)
    have hb_R := uvAnnulusRadius_bounds (r_loc := r_sw) (hsp.1 m) hδ1 hm_sep
    have hR1 : 1 ≤ R_m := hb_R.1
    let ψ_m := idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
      (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm) p_uv α m
    have hψ_cont : Continuous (ψ_m 0) :=
      (idcRawField_laws L F_faith ℓ_conf M₁ β_cross δβ K
        (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm)
        p_uv α m).1 0
    have hY_iv_laws := intrinsicCollarWeibullVar_laws G hs_sc (β_sc m) M_m R_m ψ_m hψ_cont
      (c_col α) (p_uv α) (L_weib α)
    refine ⟨fun W ↦ ?_, htail_bd⟩
    have hm_ge1 : 1 ≤ Real.exp 1 * max 1 M_mgf := by
      nlinarith [Real.one_le_exp (zero_le_one : (0 : ℝ) ≤ 1), le_max_left 1 M_mgf]
    rw [max_eq_right hm_ge1]
    have hpt_le : ∀ U ∈ G_loc m R_m,
        intrinsicCollarWeibullVar G F_sc.wilsonPlaq (β_sc m) M_m R_m ψ_m
          (c_col α) (p_uv α) (L_weib α) U ≤ Y_col m R_m U + 1 := by
      intro U hU
      have hU_restr : restrictBallLinks M_m (2 * R_m + 1) 0 U ∈ G_loc m R_m := by
        refine (hGY_loc m R_m (restrictBallLinks M_m (2 * R_m + 1) 0 U) U fun e he ↦ ?_).1.mpr hU
        unfold restrictBallLinks patchBallLinks
        dsimp only [M_m]
        simp only [he, ↓reduceDIte]
      have hcol_r := hcol_bd (restrictBallLinks M_m (2 * R_m + 1) 0 U) hU_restr
      have hY_r_eq : Y_col m R_m (restrictBallLinks M_m (2 * R_m + 1) 0 U) = Y_col m R_m U :=
        (hGY_loc m R_m _ U fun e he ↦ by
          unfold restrictBallLinks patchBallLinks
          dsimp only [M_m]
          simp only [he, ↓reduceDIte]).2
      rw [hY_r_eq] at hcol_r
      have hR_pos : (0 : ℝ) < (R_m : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hR1)
      set D_m : ℝ := max 1 (c_col α) * (((R_m : ℝ))⁻¹) ^ (p_uv α)
      have hDm_pos : 0 < D_m :=
        mul_pos (lt_of_lt_of_le one_pos (le_max_left 1 _)) (pow_pos (inv_pos.mpr hR_pos) _)
      have h0_le1 : max 0 (c_col α) ≤ max 1 (c_col α) :=
        max_le (zero_le_one.trans (le_max_left 1 _)) (le_max_right 1 _)
      unfold intrinsicCollarWeibullVar
      rw [max_eq_right hR1]
      rcases eq_or_ne (L_weib α) 0 with hL0 | hL_ne
      · rw [hL0]
        simp only [Nat.zero_le, max_eq_left, Nat.cast_one, div_one, Real.rpow_one]
        rw [hL0, pow_zero, mul_one] at hcol_r
        have hle_D : |annulusCollarDiff G F_sc.wilsonPlaq (β_sc m) M_m R_m ψ_m 0
            (restrictBallLinks M_m (2 * R_m + 1) 0 U)| ≤ D_m :=
          hcol_r.trans (mul_le_mul_of_nonneg_right h0_le1 (by positivity))
        have hdiv1 : |annulusCollarDiff G F_sc.wilsonPlaq (β_sc m) M_m R_m ψ_m 0
            (restrictBallLinks M_m (2 * R_m + 1) 0 U)| / D_m ≤ 1 :=
          (div_le_one hDm_pos).mpr hle_D
        linarith [hY_nn U hU]
      · have hL1 : 1 ≤ L_weib α := Nat.one_le_iff_ne_zero.mpr hL_ne
        rw [max_eq_right hL1]
        have hle_DY : |annulusCollarDiff G F_sc.wilsonPlaq (β_sc m) M_m R_m ψ_m 0
            (restrictBallLinks M_m (2 * R_m + 1) 0 U)| ≤ D_m * (Y_col m R_m U) ^ (L_weib α) :=
          hcol_r.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h0_le1 (by positivity))
            (pow_nonneg (hY_nn U hU) _))
        have hdiv_Y : |annulusCollarDiff G F_sc.wilsonPlaq (β_sc m) M_m R_m ψ_m 0
            (restrictBallLinks M_m (2 * R_m + 1) 0 U)| / D_m ≤ (Y_col m R_m U) ^ (L_weib α) := by
          rw [div_le_iff₀ hDm_pos, mul_comm (Y_col m R_m U ^ L_weib α) D_m]; exact hle_DY
        have hL_pos : (0 : ℝ) < (L_weib α : ℝ) :=
          Nat.cast_pos.mpr (Nat.pos_of_ne_zero hL_ne)
        have hrp := Real.rpow_le_rpow (div_nonneg (abs_nonneg _) hDm_pos.le) hdiv_Y
          (one_div_pos.mpr hL_pos).le
        have hY_cancel : ((Y_col m R_m U) ^ (L_weib α)) ^ ((1 : ℝ) / (L_weib α : ℝ)) =
            Y_col m R_m U := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (hY_nn U hU),
            mul_one_div_cancel hL_pos.ne', Real.rpow_one]
        rw [hY_cancel] at hrp
        linarith
    let μ_in := ballLinkHaar G M_m (2 * R_m + 1) 0
    have : IsProbabilityMeasure μ_in := by dsimp [μ_in]; unfold ballLinkHaar; infer_instance
    have hZ_pos := ballCondPartition_pos G hs_sc (β_sc m) M_m (2 * R_m + 1) 0 W
    have hp_cont : Continuous (fun u_in : Subtype (ballLinkPred M_m (2 * R_m + 1) 0) → G ↦
        patchBallLinks M_m (2 * R_m + 1) 0 u_in W) := by
      refine continuous_pi fun e ↦ ?_
      unfold patchBallLinks
      by_cases he : ballLinkPred M_m (2 * R_m + 1) 0 e
      · simp only [he, ↓reduceDIte]
        exact continuous_apply (⟨e, he⟩ : Subtype (ballLinkPred M_m (2 * R_m + 1) 0))
      · simp only [he, ↓reduceDIte]; exact continuous_const
    have hbw_cont : Continuous (fun u_in ↦
        wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) (patchBallLinks M_m (2 * R_m + 1) 0 u_in W)) :=
      (continuous_wilsonBoltzmann4D G hs_sc (β_sc m)).comp hp_cont
    obtain ⟨U_max, _, hBW⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hbw_cont.continuousOn
    let f_Y1 : (Link4D (cube4 M_m) → G) → ℝ := fun U ↦ Real.exp (Y_col m R_m U + 1)
    have hf_Y1 : Continuous f_Y1 :=
      Real.continuous_exp.comp ((hY_cont m R_m).add continuous_const)
    obtain ⟨U_ym, _, hYm⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hf_Y1.continuousOn
    have hint_iv : Integrable (fun u_in ↦
        wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) (patchBallLinks M_m (2 * R_m + 1) 0 u_in W) *
          (G_loc m R_m).indicator (fun U ↦ Real.exp
            (intrinsicCollarWeibullVar G F_sc.wilsonPlaq (β_sc m) M_m R_m ψ_m
              (c_col α) (p_uv α) (L_weib α) U))
            (patchBallLinks M_m (2 * R_m + 1) 0 u_in W)) μ_in := by
      obtain ⟨U_im, _, hIm⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
        (Real.continuous_exp.comp hY_iv_laws.2.1).continuousOn
      refine Integrable.of_bound
        ((hbw_cont.measurable.mul
          (((Real.continuous_exp.comp hY_iv_laws.2.1).measurable.indicator
            (hG_meas m R_m)).comp hp_cont.measurable)).aestronglyMeasurable)
        (wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) (patchBallLinks M_m (2 * R_m + 1) 0 U_max W) *
          Real.exp (intrinsicCollarWeibullVar G F_sc.wilsonPlaq (β_sc m) M_m R_m ψ_m
            (c_col α) (p_uv α) (L_weib α) U_im))
        (Eventually.of_forall fun u_in ↦ ?_)
      let U_p := patchBallLinks M_m (2 * R_m + 1) 0 u_in W
      have hw_nn : 0 ≤ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U_p := (Real.exp_pos _).le
      have hi_nn : 0 ≤ (G_loc m R_m).indicator (fun U ↦ Real.exp
          (intrinsicCollarWeibullVar G F_sc.wilsonPlaq (β_sc m) M_m R_m ψ_m
            (c_col α) (p_uv α) (L_weib α) U)) U_p :=
        Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) U_p
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw_nn hi_nn)]
      have hw_le : wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U_p ≤
          wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m)
            (patchBallLinks M_m (2 * R_m + 1) 0 U_max W) := by
        simpa using hBW (Set.mem_univ u_in)
      have hi_le : (G_loc m R_m).indicator (fun U ↦ Real.exp
          (intrinsicCollarWeibullVar G F_sc.wilsonPlaq (β_sc m) M_m R_m ψ_m
            (c_col α) (p_uv α) (L_weib α) U)) U_p ≤
          Real.exp (intrinsicCollarWeibullVar G F_sc.wilsonPlaq (β_sc m) M_m R_m ψ_m
            (c_col α) (p_uv α) (L_weib α) U_im) := by
        by_cases hU : U_p ∈ G_loc m R_m
        · rw [Set.indicator_of_mem hU]; simpa using hIm (Set.mem_univ U_p)
        · rw [Set.indicator_of_notMem hU]; exact (Real.exp_pos _).le
      exact mul_le_mul hw_le hi_le hi_nn (Real.exp_pos _).le
    have hint_Y1 : Integrable (fun u_in ↦
        wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) (patchBallLinks M_m (2 * R_m + 1) 0 u_in W) *
          (Real.exp 1 * (G_loc m R_m).indicator (fun U ↦ Real.exp (Y_col m R_m U))
            (patchBallLinks M_m (2 * R_m + 1) 0 u_in W))) μ_in := by
      refine Integrable.of_bound
        ((hbw_cont.measurable.mul (measurable_const.mul
          (((Real.continuous_exp.comp (hY_cont m R_m)).measurable.indicator
            (hG_meas m R_m)).comp hp_cont.measurable))).aestronglyMeasurable)
        (wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) (patchBallLinks M_m (2 * R_m + 1) 0 U_max W) *
          Real.exp (Y_col m R_m U_ym + 1))
        (Eventually.of_forall fun u_in ↦ ?_)
      let U_p := patchBallLinks M_m (2 * R_m + 1) 0 u_in W
      have hw_nn : 0 ≤ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U_p := (Real.exp_pos _).le
      have hi_nn : 0 ≤ Real.exp 1 * (G_loc m R_m).indicator
          (fun U ↦ Real.exp (Y_col m R_m U)) U_p :=
        mul_nonneg (Real.exp_pos 1).le (Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) U_p)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw_nn hi_nn)]
      have hw_le : wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U_p ≤
          wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m)
            (patchBallLinks M_m (2 * R_m + 1) 0 U_max W) := by
        simpa using hBW (Set.mem_univ u_in)
      have hi_le : Real.exp 1 * (G_loc m R_m).indicator (fun U ↦ Real.exp (Y_col m R_m U)) U_p ≤
          Real.exp (Y_col m R_m U_ym + 1) := by
        by_cases hU : U_p ∈ G_loc m R_m
        · rw [Set.indicator_of_mem hU, mul_comm (Real.exp 1), ← Real.exp_add]
          simpa [f_Y1] using hYm (Set.mem_univ U_p)
        · rw [Set.indicator_of_notMem hU, mul_zero]; exact (Real.exp_pos _).le
      exact mul_le_mul hw_le hi_le hi_nn (Real.exp_pos _).le
    have hbce_le : ballCondExpect G F_sc.wilsonPlaq (β_sc m) M_m (2 * R_m + 1) 0
          ((G_loc m R_m).indicator fun U ↦ Real.exp
            (intrinsicCollarWeibullVar G F_sc.wilsonPlaq (β_sc m) M_m R_m ψ_m
              (c_col α) (p_uv α) (L_weib α) U)) W ≤
        Real.exp 1 * ballCondExpect G F_sc.wilsonPlaq (β_sc m) M_m (2 * R_m + 1) 0
          ((G_loc m R_m).indicator fun U ↦ Real.exp (Y_col m R_m U)) W := by
      unfold ballCondExpect
      have hmono := MeasureTheory.integral_mono hint_iv hint_Y1 fun u_in ↦ by
        let U_p := patchBallLinks M_m (2 * R_m + 1) 0 u_in W
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        by_cases hU : U_p ∈ G_loc m R_m
        · rw [Set.indicator_of_mem hU, Set.indicator_of_mem hU, mul_comm (Real.exp 1),
            ← Real.exp_add]
          exact Real.exp_le_exp.mpr (hpt_le U_p hU)
        · rw [Set.indicator_of_notMem hU, Set.indicator_of_notMem hU, mul_zero]
      have hpull : (∫ u_in, wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m)
            (patchBallLinks M_m (2 * R_m + 1) 0 u_in W) *
          (Real.exp 1 * (G_loc m R_m).indicator (fun U ↦ Real.exp (Y_col m R_m U))
            (patchBallLinks M_m (2 * R_m + 1) 0 u_in W)) ∂μ_in) /
          ballCondPartition G F_sc.wilsonPlaq (β_sc m) M_m (2 * R_m + 1) 0 W =
          Real.exp 1 * ((∫ u_in, wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m)
              (patchBallLinks M_m (2 * R_m + 1) 0 u_in W) *
            (G_loc m R_m).indicator (fun U ↦ Real.exp (Y_col m R_m U))
              (patchBallLinks M_m (2 * R_m + 1) 0 u_in W) ∂μ_in) /
            ballCondPartition G F_sc.wilsonPlaq (β_sc m) M_m (2 * R_m + 1) 0 W) := by
        have hfn : (fun u_in ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m)
              (patchBallLinks M_m (2 * R_m + 1) 0 u_in W) *
            (Real.exp 1 * (G_loc m R_m).indicator (fun U ↦ Real.exp (Y_col m R_m U))
              (patchBallLinks M_m (2 * R_m + 1) 0 u_in W))) =
            fun u_in ↦ Real.exp 1 * (wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m)
              (patchBallLinks M_m (2 * R_m + 1) 0 u_in W) *
              (G_loc m R_m).indicator (fun U ↦ Real.exp (Y_col m R_m U))
                (patchBallLinks M_m (2 * R_m + 1) 0 u_in W)) := funext fun _ ↦ by ring
        rw [hfn, integral_const_mul, mul_div_assoc]
      exact (div_le_div_of_nonneg_right hmono hZ_pos.le).trans_eq hpull
    exact hbce_le.trans (mul_le_mul_of_nonneg_left (hmgf_bd W) (Real.exp_pos 1).le)
  · intro a b K_ord x₀
    obtain ⟨C_rem, C_match, hCm⟩ := hball_pt a b K_ord x₀
    refine ⟨max 0 C_rem + max 0 C_match, fun z ρ hz1 hz2 hρ1 hρ2 hρ3 ↦ ?_⟩
    obtain ⟨G_ball, C_lf_ball, ε_rem, ε_match, S_jet, hClf_nn, hε1, hε2, hG_meas, hev_b⟩ :=
      hCm z ρ hz1 hz2 hρ1 hρ2 hρ3
    have hε_sum : Tendsto (fun m : ℕ ↦ |ε_rem m| + |ε_match m|) atTop (𝓝 0) := by
      simpa only [abs_zero, add_zero] using hε1.abs.add hε2.abs
    refine ⟨G_ball, C_lf_ball, fun m ↦ |ε_rem m| + |ε_match m|, hClf_nn, hε_sum, hG_meas, ?_⟩
    have hclamp_eq : (fun k_idx : Fin K_ord ↦
        clampedWilsonC opeBasis logPower ampBound wilsonC a b K_ord k_idx z) =
        fun k_idx : Fin K_ord ↦ wilsonC a b K_ord k_idx z :=
      funext fun k_idx ↦
        (clampedWilsonC_laws opeBasis logPower ampBound wilsonC a b K_ord k_idx z).2
          (hWilsonC_bd a b K_ord k_idx z hz1 hz2)
    filter_upwards [hev_b] with m_idx hm_idx
    rcases hm_idx with ⟨hm_tail, hm_jet⟩
    refine ⟨hm_tail, fun u_L u_R huL huR W hW ↦ ?_⟩
    obtain ⟨c_jet, hj1, hj2⟩ := hm_jet u_L u_R huL huR W hW
    rw [hclamp_eq]
    have hdef := mcboBallCondOPEDefect_of_evenTaylor_and_wilsonMatch G F_sc.wilsonPlaq (β_sc m_idx)
      (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
        (fun μ ↦ ⌊x₀ μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋))
      (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
        (fun μ ↦ ⌊u_L μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋))
      (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
        (fun μ ↦ ⌊u_R μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋))
      (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
        (fun μ ↦ ⌊(u_L - (1 / 2 : ℝ) • z) μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋))
      (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
        (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm)
        p_uv (embedTag4D a) m_idx)
      (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
        (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm)
        p_uv (embedTag4D b) m_idx)
      (opeIdentityTerm4D hC₀ S hlaws ho4 hreal offScalarIdentityC a b z)
      (fun k_idx ↦ wilsonC a b K_ord k_idx z)
      (fun k_idx ↦
        idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
          (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm)
          p_uv (opeBasis a b K_ord k_idx) m_idx)
      S_jet c_jet z W hj1 hj2
    have hmax_sum : max 0 (max 0 C_rem + max 0 C_match) = max 0 C_rem + max 0 C_match :=
      max_eq_right (add_nonneg (le_max_left 0 _) (le_max_left 0 _))
    have habs_sum : |(|ε_rem m_idx| + |ε_match m_idx|)| = |ε_rem m_idx| + |ε_match m_idx| :=
      abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
    rw [hmax_sum, habs_sum]
    linarith

/-- **`CVBT3d` (`polyTowerReducedAtLatticeLimit_of_minimalWardKernel`):**
    Lattice-limit implication from `Layer3BIdentityCoverMinimalWardKernelAtLatticeLimitHyp` to
    `Layer3BIdentityCoverPolyTowerReducedAtLatticeLimitHyp`. -/
theorem polyTowerReducedAtLatticeLimit_of_minimalWardKernel
    {G : Type}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    (hmwk : Layer3BIdentityCoverMinimalWardKernelAtLatticeLimitHyp L F_sc ℓ_conf) :
    Layer3BIdentityCoverPolyTowerReducedAtLatticeLimitHyp L F_sc ℓ_conf := by
  intro d_F F_faith M₁ _ β_cross δβ_G β_sc K C₀ hC₀ S hlaws ho4 hreal ν₀
    h1 h2 h3 hK_top hKm hmatch h6 h7 h8 h9 h10 h11 h12 h13
  exact polyTowerReduced_of_minimalWardKernel F_sc L F_faith hℓ M₁ β_cross δβ_G β_sc K ν₀
    hC₀ S hlaws ho4 hreal
    (hmwk (M₁ := M₁) F_faith β_cross δβ_G β_sc K hC₀ S hlaws ho4 hreal ν₀
      h1 h2 h3 hK_top hKm hmatch h6 h7 h8 h9 h10 h11 h12 h13)

/-- **`CVBT3e` (`spanningCutSet_clayComplete4D_of_simplyConnected_minimalWardKernel`):**
    Crown route upgrade from the 36-conjunct
    `Layer3BIdentityCoverMinimalWardKernelAtLatticeLimitHyp` directly to `GroundedYangMills4D`,
    `ClayCompleteYangMills4D`, and `ClayCompleteFaithfulYangMills4D`. -/
theorem spanningCutSet_clayComplete4D_of_simplyConnected_minimalWardKernel
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_sc : FaithfulGaugeCarrier G L.repDim)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq) (hcR : F_sc.c_R = killingRatio L)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_sc₀ : ℝ} (hβ_sc₀ : 2 * faithfulOneLoopSlope F_sc ≤ β_sc₀)
    {δβ_sc : ℕ → ℝ} (hδ_sc_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc m)
    (hδ_sc_zero : Tendsto δβ_sc atTop (𝓝 0))
    (hcold_sc : ∀ m : ℕ,
      swapDefect4D G F_sc.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m) (dyadicConfBase M₀ m) ≤ 1 / 80)
    (hlayer2A_span : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ), Tendsto K atTop atTop →
      ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
        2 * faithfulOneLoopSlope F_sc ≤ β_sc₁ →
        (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc₁ m) →
        Tendsto δβ_sc₁ atTop (𝓝 0) →
        (∀ m : ℕ,
          swapDefect4D G F_sc.wilsonPlaq
            (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m) (dyadicConfBase M₁ m) ≤ 1 / 80) →
        CoverSpanningCutSetLayer2AHyp L F_sc ℓ_conf M₁ K
          (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁))
    (hlayer3B_mwk : Layer3BIdentityCoverMinimalWardKernelAtLatticeLimitHyp L F_sc ℓ_conf) :
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    ∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier G d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D G F_faith) :=
  spanningCutSet_clayComplete4D_of_simplyConnected_polyTowerReduced L F_sc hplaq hcR hℓ hβ_sc₀
    hδ_sc_lo hδ_sc_zero hcold_sc hlayer2A_span
    (polyTowerReducedAtLatticeLimit_of_minimalWardKernel L F_sc hℓ hlayer3B_mwk)

/-! ## Section 4 (`CVBT4`): Concrete `SU(2)` & `SU(3)` Verification (`SUNGroup 2`, `SU3Group`) -/

private lemma intrinsicCollarWeibullVar_cold_eq_zero
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (M R : ℕ) [NeZero M]
    (ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ) :
    intrinsicCollarWeibullVar G s β M R ψ 1 1 1 1 = 0 := by
  have hr1 : restrictBallLinks (G := G) M (2 * R + 1) 0 1 = 1 := by
    funext e
    unfold restrictBallLinks patchBallLinks
    split_ifs <;> rfl
  unfold intrinsicCollarWeibullVar
  rw [hr1, (annulusCondCentred_eq_collarDiff_add_coldVacuum G s β ψ 0).2.1]
  simp only [abs_zero, zero_div, max_self, Nat.cast_one, div_one, Real.rpow_one]

/-- **`CVBT4` (`su2_and_su3_collarVacuum_and_symTaylor_concrete` — zero open hypotheses):**
    Concrete unconditional verification on both `SUNGroup 2` (`SU(2)`) and `SU3Group` (`SU(3)`):
    1. Exact DLR zero-mean `ymExpect4D ... (annulusCondCentred ... 0) = 0` and exact cold-vacuum
       identity `annulusCondCentred ... 0 1 = - ymExpect4D ... (annulusCollarDiff ... 0)`;
    2. Exact vanishing `intrinsicCollarWeibullVar ... 1 = 0` at the cold-vacuum configuration `1`;
    3. Exact `O(a^2)` central-difference even-parity quadratic cancellation and unconditional
       `clampedWilsonC` power-log bound. -/
theorem su2_and_su3_collarVacuum_and_symTaylor_concrete
    {M R : ℕ} [NeZero M] (β : ℝ) {a : ℝ} (ha : a ≠ 0) (c₀ c₁ c₂ : ℂ)
    (opeBasis : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
      Fin K_ord → FullChannelIdx4D)
    (logPower : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) → Fin K_ord → ℕ)
    (ampBound : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) → Fin K_ord → ℝ)
    (wilsonC : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
      Fin K_ord → Spacetime4 → ℂ)
    (ch_a ch_b : CurvatureChannelTag4D) (K_ord : ℕ) (k : Fin K_ord) (z : Spacetime4) :
    ymExpect4D (SUNGroup 2) (sunGaugeCarrier 2 (by decide)).wilsonPlaq β (cube4 M)
        (annulusCondCentred (SUNGroup 2) (sunGaugeCarrier 2 (by decide)).wilsonPlaq β M R
          (plaqCubeCellField (sunGaugeCarrier 2 (by decide)).wilsonPlaq) 0) = 0 ∧
    annulusCondCentred (SUNGroup 2) (sunGaugeCarrier 2 (by decide)).wilsonPlaq β M R
        (plaqCubeCellField (sunGaugeCarrier 2 (by decide)).wilsonPlaq) 0 1 =
      -ymExpect4D (SUNGroup 2) (sunGaugeCarrier 2 (by decide)).wilsonPlaq β (cube4 M)
        (annulusCollarDiff (SUNGroup 2) (sunGaugeCarrier 2 (by decide)).wilsonPlaq β M R
          (plaqCubeCellField (sunGaugeCarrier 2 (by decide)).wilsonPlaq) 0) ∧
    ymExpect4D SU3Group su3GaugeCarrier.wilsonPlaq β (cube4 M)
        (annulusCondCentred SU3Group su3GaugeCarrier.wilsonPlaq β M R
          (plaqCubeCellField su3GaugeCarrier.wilsonPlaq) 0) = 0 ∧
    annulusCondCentred SU3Group su3GaugeCarrier.wilsonPlaq β M R
        (plaqCubeCellField su3GaugeCarrier.wilsonPlaq) 0 1 =
      -ymExpect4D SU3Group su3GaugeCarrier.wilsonPlaq β (cube4 M)
        (annulusCollarDiff SU3Group su3GaugeCarrier.wilsonPlaq β M R
          (plaqCubeCellField su3GaugeCarrier.wilsonPlaq) 0) ∧
    intrinsicCollarWeibullVar (SUNGroup 2) (sunGaugeCarrier 2 (by decide)).wilsonPlaq β M R
        (plaqCubeCellField (sunGaugeCarrier 2 (by decide)).wilsonPlaq) 1 1 1 1 = 0 ∧
    intrinsicCollarWeibullVar SU3Group su3GaugeCarrier.wilsonPlaq β M R
        (plaqCubeCellField su3GaugeCarrier.wilsonPlaq) 1 1 1 1 = 0 ∧
    (((c₀ + c₁ * (a : ℂ) + c₂ * (a : ℂ) ^ 2) -
        (c₀ + c₁ * (-(a : ℂ)) + c₂ * (-(a : ℂ)) ^ 2)) / (2 * (a : ℂ)) = c₁) ∧
    ‖clampedWilsonC opeBasis logPower ampBound wilsonC ch_a ch_b K_ord k z‖ ≤
      wilsonCoeffBound opeBasis logPower ampBound ch_a ch_b K_ord k z := by
  have hsu2 := ymExpect4D_annulusCondCentred_eq_zero_and_coldVacuum_eq_neg_collarDiff
    (SUNGroup 2) (sunGaugeCarrier 2 (by decide)).continuous_wilsonPlaq β M R
    (plaqCubeCellField (sunGaugeCarrier 2 (by decide)).wilsonPlaq)
    (continuous_plaqCubeCellField (sunGaugeCarrier 2 (by decide)).continuous_wilsonPlaq 0)
  have hsu3 := ymExpect4D_annulusCondCentred_eq_zero_and_coldVacuum_eq_neg_collarDiff
    SU3Group su3GaugeCarrier.continuous_wilsonPlaq β M R
    (plaqCubeCellField su3GaugeCarrier.wilsonPlaq)
    (continuous_plaqCubeCellField su3GaugeCarrier.continuous_wilsonPlaq 0)
  exact ⟨hsu2.1, hsu2.2.1, hsu3.1, hsu3.2.1,
    intrinsicCollarWeibullVar_cold_eq_zero (SUNGroup 2)
      (sunGaugeCarrier 2 (by decide)).wilsonPlaq β M R
      (plaqCubeCellField (sunGaugeCarrier 2 (by decide)).wilsonPlaq),
    intrinsicCollarWeibullVar_cold_eq_zero SU3Group su3GaugeCarrier.wilsonPlaq β M R
      (plaqCubeCellField su3GaugeCarrier.wilsonPlaq),
    ((symCentralDiff_even_quadratic_cancel_and_cubic_bound c₀ c₁ c₂ 0 0 0).1 ha).1,
    (clampedWilsonC_laws opeBasis logPower ampBound wilsonC ch_a ch_b K_ord k z).1⟩

end

end Aperanton.IdentityCoverCollarVacuumAndBallTaylorDischarge4D
