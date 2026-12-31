/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IdentityCoverWardOPEAndCenteringDischarge4D

/-!
# Symmetric-Shell Ball OPE Taylor Cancellation, Multi-Point Ward Contact Disjointness,
# and Non-Scalar Loop Sup-Norm Reduction (`BCOW1`–`BCOW4`)

Builds directly on `Aperanton.IdentityCoverWardOPEAndCenteringDischarge4D` (`WC1`–`WC5`) to
discharge and localize the remaining Wall-3B.1 obligations in
`Layer3BIdentityCoverWardOPEReducedHyp`:

1. **`BCOW1` (`deg4D`, `monom4D`, `monom4D_neg_and_symShell_odd_vanish`,
   `ballCondExpect_diagPair_even_and_oddShell_eq_zero`,
   `even_kernel_odd_taylor_drop_preserves_bound`,
   `mcboBallCondOPEDefect_of_evenTaylor_and_wilsonMatch`):**
   - Proves unconditionally that every odd-degree (`deg = 1` dipole, `deg = 3` octupole, and all
     `Odd (deg4D α)`) 4D Taylor monomial vanishes on negation-symmetric lattice shells (`W = 0`).
   - Proves that for every diagonal channel pair (`φ_a = φ_b`, including `.scalar0pp × .scalar0pp`
     at `p_uv = 4`), `ballCondExpect G s β M r_pair σ₀ (fun U ↦ φ(σ₀ + k) U * φ(σ₀ - k) U) W` is
     strictly inversion-even (`k ↦ -k`) for **every** exterior link configuration `W`, forcing all
     odd-degree shell Taylor moments to vanish identically.
   - Proves with constant `1` (zero factor loss) that for any inversion-even kernel `F (-v) = F v`,
     dropping all odd-degree Taylor terms preserves `‖F v - P_even v‖ ≤ B_rem`, reducing
     `mcboBallCondOPEDefect` on `G_ball` to even-order Taylor remainder + Wilson matching.
2. **`BCOW2` (`spectatorLinkContactOp`,
   `ymExpect4D_multipoint_sd_plus_spectatorContact_eq_zero`,
   `spectatorLinkContactOp_eq_zero_of_offDiag_sep`, `ymExpect4D_cauchy_schwarz_sq`,
   `idc_ward_anomaly_jacobian_cancellation_m_ge_1`):**
   - Splits the exact all-configuration `(r_ord + 2)`-point Haar link-variation identity into
     `localFiniteStepSDOp(z_{i₀}) * ∏_{j ≠ i₀} Φ_j(z_j)` plus `spectatorLinkContactOp` (`W = 0`).
   - Proves that on `offDiagShell4D (r_ord + 2) δ ∩ ballN (r_ord + 2) (M * a / 4)` with
     `2 * (r_sd + r_chan + 2) * a ≤ δ` (`a < δ / 8` at unit locality), `spectatorLinkContactOp`
     vanishes pointwise on `U`, and provides both a universal `ν_dir`-indexed operator reduction
     and a shift-invariant origin `L²` Cauchy–Schwarz discretization bridge into `WC5`.
3. **`BCOW3` (`norm_unitary_entry_and_char_le`, `raw_observables_uniform_sup_bounds`,
   `towerRawEnvelope`, `siteZeroSupNorm_idcRawField_le_towerRawEnvelope`, `towerCoeffNorm`,
   `IsPolyRenormTower4D`, `idc_nonScalar_hB_sub_of_loopSup`):**
   - Proves unconditional unitary matrix entry (`≤ 1`), character (`≤ d`), pseudoscalar (`≤ 1`),
     stress (`≤ 8`), curvature (`≤ 4 d²`), plaquette-word (`≤ s(1)^|w|`), and loop-monomial
     (`≤ d^|p|`) bounds, reducing `siteZeroSupNorm (idcRawField ... α m)` across all
     `FullChannelIdx4D` to configuration-free scalar weights (`0` open hypotheses) and discharging
     non-scalar `#11 hB_sub` under `IsPolyRenormTower4D` (plus `O(1)` boundedness when
     `d_Z ≤ p_uv α`).
4. **`BCOW4` (`Layer3BIdentityCoverMinimalCoreHyp`,
   `Layer3BIdentityCoverMinimalCoreAtLatticeLimitHyp`, `wardOPEReduced_of_minimalCore`,
   `wardOPEReducedAtLatticeLimit_of_minimalCore`,
   `spanningCutSet_clayComplete4D_of_simplyConnected_minimalCore`):**
   - Packages `BCOW1`–`BCOW3` onto `WC5`, replacing link-space sup-norm `#11` by scalar
     `IsPolyRenormTower4D`, merging downward-monotone UV/OPE radii (`r_base := r_UV`, `39 → 38`
     conjuncts, zero hidden structure fields), universalizing the `m_ord ≥ 1` Ward discretization
     operator to depend only on `ν_dir : Fin 4`, reducing `mcboBallCondOPEDefect` via `BCOW1d`,
     and keeping all `29` Wall-3B.2 conjuncts `#14–#39, #41–#43` byte-identical.

## What this file does not prove (`Law 51` candor)
- `(UNB)` (`swapDefect4D ≤ 1 / 80` along `faithfulTwoLoopBetaSchedule`) is not proved.
- `hoffB`, `hseq`, and `hmgf` are not proved; cold boxes are not proved.
- Scalar polynomial renormalization growth `IsPolyRenormTower4D` (necessary when `base_renorm` is
  unconstrained, as witnessed by `Z_0mp m = exp(4^m)` on `su2DualWitnessConfig` in `Forged3`),
  single-origin collar-uniform Weibull MGF, the `O(a_m)` continuum Ward discretization limit per
  direction `ν_dir`, Wilson coefficient bounds, `0`-spectator conditional Taylor/Wilson matching on
  `G_ball`, and Wall-3B.2's spectral/`SO(4)` hypotheses remain explicit premises of
  `Layer3BIdentityCoverMinimalCoreAtLatticeLimitHyp`.
- The four-dimensional continuum Yang–Mills mass gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.IdentityCoverBallCondOPETaylorAndWardAnomaly4D

open Aperanton.LatticeStressFieldDiagonalSignChanged4D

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
open Aperanton.IdentityCoverWardOPEAndCenteringDischarge4D

noncomputable section

/-! ## Section 1 (`BCOW1`): Symmetric-Shell Odd-Degree Taylor Vanishing & Even-Order OPE Bound -/

/-- Total multi-index degree `α 0 + α 1 + α 2 + α 3` on `ℝ⁴`. -/
def deg4D (α : Fin 4 → ℕ) : ℕ :=
  ∑ μ : Fin 4, α μ

/-- Four-dimensional coordinate Taylor monomial `∏_μ (v μ) ^ (α μ)`. -/
def monom4D (α : Fin 4 → ℕ) (v : Spacetime4) : ℝ :=
  ∏ μ : Fin 4, (v μ) ^ (α μ)

/-- Exact inversion parity `monom4D α (-v) = (-1)^(deg4D α) * monom4D α v` (`W = 0`). -/
theorem monom4D_neg (α : Fin 4 → ℕ) (v : Spacetime4) :
    monom4D α (-v) = (-1 : ℝ) ^ (deg4D α) * monom4D α v := by
  unfold monom4D deg4D
  have hpt : ∀ μ : Fin 4, ((-v) μ) ^ (α μ) = (-1 : ℝ) ^ (α μ) * (v μ) ^ (α μ) := fun μ ↦ by
    simp only [Pi.neg_apply]
    rw [neg_eq_neg_one_mul, mul_pow]
  simp only [Fin.prod_univ_four, Fin.sum_univ_four, hpt, pow_add]
  ring

lemma monom4D_neg_of_odd {α : Fin 4 → ℕ} (hodd : Odd (deg4D α)) (v : Spacetime4) :
    monom4D α (-v) = -monom4D α v := by
  rcases hodd with ⟨k, hk⟩
  rw [monom4D_neg, hk, pow_add, pow_mul]
  norm_num

lemma monom4D_neg_of_even {α : Fin 4 → ℕ} (heven : Even (deg4D α)) (v : Spacetime4) :
    monom4D α (-v) = monom4D α v := by
  rcases heven with ⟨k, hk⟩
  rw [monom4D_neg, hk, ← two_mul, pow_mul]
  norm_num

/-- **`BCOW1a` (`monom4D_neg_and_symShell_odd_vanish` — zero open hypotheses):**
    On any negation-symmetric finite lattice shell `S : Finset (Fin 4 → ℤ)` (`∀ k ∈ S, -k ∈ S`)
    and any inversion-even shell kernel `K_sh` (`∀ k ∈ S, K_sh (-k) = K_sh k`), every odd-degree
    Taylor moment (`Odd (deg4D α)`, including dipole `deg4D α = 1` and octupole `deg4D α = 3`)
    vanishes identically (`= 0`) for every grid spacing `a : ℝ`. -/
theorem monom4D_neg_and_symShell_odd_vanish
    (S : Finset (Fin 4 → ℤ)) (hS_sym : ∀ k ∈ S, -k ∈ S)
    (K_sh : (Fin 4 → ℤ) → ℝ) (hK_even : ∀ k ∈ S, K_sh (-k) = K_sh k)
    (a : ℝ) :
    (∀ (α : Fin 4 → ℕ), Odd (deg4D α) →
      ∑ k ∈ S, K_sh k * monom4D α (fun μ ↦ (k μ : ℝ) * a) = 0) ∧
    (∀ (α : Fin 4 → ℕ), deg4D α = 1 →
      ∑ k ∈ S, K_sh k * monom4D α (fun μ ↦ (k μ : ℝ) * a) = 0) ∧
    (∀ (α : Fin 4 → ℕ), deg4D α = 3 →
      ∑ k ∈ S, K_sh k * monom4D α (fun μ ↦ (k μ : ℝ) * a) = 0) := by
  have hgen : ∀ (α : Fin 4 → ℕ), Odd (deg4D α) →
      ∑ k ∈ S, K_sh k * monom4D α (fun μ ↦ (k μ : ℝ) * a) = 0 := by
    intro α hodd
    set I : ℝ := ∑ k ∈ S, K_sh k * monom4D α (fun μ ↦ (k μ : ℝ) * a)
    have hbij : I = ∑ k ∈ S, K_sh (-k) * monom4D α (fun μ ↦ ((-k) μ : ℝ) * a) := by
      symm
      refine Finset.sum_bij (fun k _ ↦ -k) (fun k hk ↦ hS_sym k hk)
        (fun k₁ _ k₂ _ h ↦ neg_inj.mp h)
        (fun k hk ↦ ⟨-k, hS_sym k hk, neg_neg k⟩)
        (fun _ _ ↦ rfl)
    have hneg_sum : (∑ k ∈ S, K_sh (-k) * monom4D α (fun μ ↦ ((-k) μ : ℝ) * a)) = -I := by
      dsimp only [I]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hv : (fun μ : Fin 4 ↦ ((-k) μ : ℝ) * a) = -(fun μ : Fin 4 ↦ (k μ : ℝ) * a) := by
        funext μ; simp [Pi.neg_apply, neg_mul]
      rw [hK_even k hk, hv, monom4D_neg_of_odd hodd, mul_neg]
    linarith [hbij.trans hneg_sum]
  exact ⟨hgen,
    fun α h1 ↦ hgen α ⟨0, by omega⟩,
    fun α h3 ↦ hgen α ⟨1, by omega⟩⟩

/-- **`BCOW1b` (`ballCondExpect_diagPair_even_and_oddShell_eq_zero` — zero open hypotheses):**
    For any single-channel lattice observable `φ`, midpoint `σ₀`, ball radius `r_pair`, and
    **every** exterior link configuration `W : Link4D (cube4 M) → G`, the symmetric two-point
    conditional expectation
    `k ↦ ballCondExpect G s β M r_pair σ₀ (fun U ↦ φ(σ₀ + k) U * φ(σ₀ - k) U) W`
    is strictly even under `k ↦ -k`, so all odd-degree (`deg = 1`, `deg = 3`, `Odd (deg4D α)`)
    Taylor moments over any negation-symmetric shell `S` vanish identically for every `W`. -/
theorem ballCondExpect_diagPair_even_and_oddShell_eq_zero
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) {M r_pair : ℕ} [NeZero M]
    (σ₀ : Site4D (cube4 M))
    (φ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ)
    (W : Link4D (cube4 M) → G) :
    (∀ k : Fin 4 → ℤ,
      ballCondExpect G s β M r_pair σ₀
          (fun U ↦ φ (σ₀ + idxSite (cube4 M) (-k)) U * φ (σ₀ - idxSite (cube4 M) (-k)) U) W =
        ballCondExpect G s β M r_pair σ₀
          (fun U ↦ φ (σ₀ + idxSite (cube4 M) k) U * φ (σ₀ - idxSite (cube4 M) k) U) W) ∧
    (∀ (S : Finset (Fin 4 → ℤ)), (∀ k ∈ S, -k ∈ S) →
      ∀ (a : ℝ) (α : Fin 4 → ℕ), Odd (deg4D α) →
        ∑ k ∈ S,
          ballCondExpect G s β M r_pair σ₀
            (fun U ↦ φ (σ₀ + idxSite (cube4 M) k) U * φ (σ₀ - idxSite (cube4 M) k) U) W *
            monom4D α (fun μ ↦ (k μ : ℝ) * a) = 0) := by
  have heven : ∀ k : Fin 4 → ℤ,
      ballCondExpect G s β M r_pair σ₀
          (fun U ↦ φ (σ₀ + idxSite (cube4 M) (-k)) U * φ (σ₀ - idxSite (cube4 M) (-k)) U) W =
        ballCondExpect G s β M r_pair σ₀
          (fun U ↦ φ (σ₀ + idxSite (cube4 M) k) U * φ (σ₀ - idxSite (cube4 M) k) U) W := by
    intro k
    have hidx : idxSite (cube4 M) (-k) = -idxSite (cube4 M) k := by
      funext μ; simp [idxSite]
    have hfn : (fun U : Link4D (cube4 M) → G ↦
          φ (σ₀ + idxSite (cube4 M) (-k)) U * φ (σ₀ - idxSite (cube4 M) (-k)) U) =
        fun U ↦ φ (σ₀ + idxSite (cube4 M) k) U * φ (σ₀ - idxSite (cube4 M) k) U := by
      funext U
      rw [hidx, ← sub_eq_add_neg, sub_neg_eq_add, mul_comm]
    rw [hfn]
  refine ⟨heven, fun S hS_sym a α hodd ↦ ?_⟩
  exact (monom4D_neg_and_symShell_odd_vanish S hS_sym
    (fun k ↦ ballCondExpect G s β M r_pair σ₀
      (fun U ↦ φ (σ₀ + idxSite (cube4 M) k) U * φ (σ₀ - idxSite (cube4 M) k) U) W)
    (fun k _ ↦ heven k) a).1 α hodd

/-- **`BCOW1c` (`even_kernel_odd_taylor_drop_preserves_bound` — zero open hypotheses):**
    If `F : Spacetime4 → ℂ` satisfies `F (-v) = F v` at a separation vector `v`, and a finite
    Taylor jet `∑ α ∈ S_jet, c α * monom4D α` approximates `F` at both `v` and `-v` within
    `B_rem`, then **dropping all odd-degree Taylor terms** (`deg4D α % 2 ≠ 0`, including `deg = 1`
    dipole and `deg = 3` octupole terms) preserves the **exact same bound `≤ B_rem`** with
    constant `1` (no factor-of-2 loss). -/
theorem even_kernel_odd_taylor_drop_preserves_bound
    (F : Spacetime4 → ℂ) (S_jet : Finset (Fin 4 → ℕ)) (c : (Fin 4 → ℕ) → ℂ)
    {v : Spacetime4} {B_rem : ℝ}
    (hEven : F (-v) = F v)
    (h_pos : ‖F v - ∑ α ∈ S_jet, c α * (monom4D α v : ℂ)‖ ≤ B_rem)
    (h_neg : ‖F (-v) - ∑ α ∈ S_jet, c α * (monom4D α (-v) : ℂ)‖ ≤ B_rem) :
    ‖F v - ∑ α ∈ S_jet.filter (fun α ↦ deg4D α % 2 = 0), c α * (monom4D α v : ℂ)‖ ≤ B_rem := by
  let P_full : Spacetime4 → ℂ := fun w ↦ ∑ α ∈ S_jet, c α * (monom4D α w : ℂ)
  let P_even : ℂ := ∑ α ∈ S_jet.filter (fun α ↦ deg4D α % 2 = 0), c α * (monom4D α v : ℂ)
  have hjet_sym : P_full v + P_full (-v) = 2 * P_even := by
    dsimp only [P_full, P_even]
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    by_cases hev : deg4D α % 2 = 0
    · have heven : Even (deg4D α) := Nat.even_iff.mpr hev
      rw [ite_eq_left hev, monom4D_neg_of_even heven v]
      ring
    · have hmod1 : deg4D α % 2 = 1 := by omega
      have hodd : Odd (deg4D α) := Nat.odd_iff.mpr hmod1
      rw [ite_eq_right hev, monom4D_neg_of_odd hodd v, Complex.ofReal_neg]
      ring
  have hsplit : F v - P_even =
      (1 / 2 : ℂ) * ((F v - P_full v) + (F (-v) - P_full (-v))) := by
    have h2 : (2 : ℂ) * (F v - P_even) = (F v - P_full v) + (F (-v) - P_full (-v)) := by
      calc (2 : ℂ) * (F v - P_even)
          = (F v + F (-v)) - (P_full v + P_full (-v)) := by
              rw [hEven, hjet_sym]; ring
        _ = (F v - P_full v) + (F (-v) - P_full (-v)) := by ring
    rw [← h2]
    ring
  rw [hsplit, norm_mul]
  have hn_half : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
  rw [hn_half]
  calc (1 / 2 : ℝ) * ‖(F v - P_full v) + (F (-v) - P_full (-v))‖
      ≤ (1 / 2 : ℝ) * (‖F v - P_full v‖ + ‖F (-v) - P_full (-v)‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
    _ ≤ (1 / 2 : ℝ) * (B_rem + B_rem) :=
        mul_le_mul_of_nonneg_left (add_le_add h_pos h_neg) (by norm_num)
    _ = B_rem := by ring

/-- **`BCOW1d` (`mcboBallCondOPEDefect_of_evenTaylor_and_wilsonMatch` — zero open hypotheses):**
    Decomposes the `0`-spectator conditional ball OPE defect `mcboBallCondOPEDefect` at any
    configuration `W ∈ G_ball` into:
    1. a lattice Taylor remainder of `ballCondExpect ... (φ_a σ_L * φ_b σ_R) W` against an
       even-filtered (or general) Taylor polynomial `∑ α ∈ S_jet, c_jet α W * monom4D α z`, plus
    2. tree/loop Wilson coefficient matching between `∑ α ∈ S_jet, c_jet α W * monom4D α z` and
       `c_id + ∑ k, c_ope k * ballCondExpect ... (φ_ope k σ_C) W`. -/
theorem mcboBallCondOPEDefect_of_evenTaylor_and_wilsonMatch
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) {M r_pair K_ord : ℕ} [NeZero M]
    (σ₀ σ_L σ_R σ_C : Site4D (cube4 M))
    (φ_a φ_b : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ)
    (c_id : ℂ) (c_ope : Fin K_ord → ℂ)
    (φ_ope : Fin K_ord → Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ)
    (S_jet : Finset (Fin 4 → ℕ)) (c_jet : (Fin 4 → ℕ) → ℂ)
    (z : Spacetime4) (W : Link4D (cube4 M) → G)
    {B_taylor B_match : ℝ}
    (h_taylor :
      ‖((ballCondExpect G s β M r_pair σ₀ (fun U ↦ φ_a σ_L U * φ_b σ_R U) W : ℝ) : ℂ) -
          ∑ α ∈ S_jet, c_jet α * (monom4D α z : ℂ)‖ ≤ B_taylor)
    (h_match :
      ‖(∑ α ∈ S_jet, c_jet α * (monom4D α z : ℂ)) -
          (c_id + ∑ k : Fin K_ord,
            c_ope k * ((ballCondExpect G s β M r_pair σ₀ (φ_ope k σ_C) W : ℝ) : ℂ))‖ ≤
        B_match) :
    ‖mcboBallCondOPEDefect G s β M r_pair σ₀ φ_a σ_L φ_b σ_R c_id K_ord c_ope φ_ope σ_C W‖ ≤
      B_taylor + B_match := by
  unfold mcboBallCondOPEDefect
  set A : ℂ := ((ballCondExpect G s β M r_pair σ₀ (fun U ↦ φ_a σ_L U * φ_b σ_R U) W : ℝ) : ℂ)
  set P : ℂ := ∑ α ∈ S_jet, c_jet α * (monom4D α z : ℂ)
  set O : ℂ := ∑ k : Fin K_ord,
    c_ope k * ((ballCondExpect G s β M r_pair σ₀ (φ_ope k σ_C) W : ℝ) : ℂ)
  have hrew : A - c_id - O = (A - P) + (P - (c_id + O)) := by ring
  rw [hrew]
  exact (norm_add_le _ _).trans (add_le_add h_taylor h_match)

/-! ## Section 2 (`BCOW2`): Multi-Point Spectator Contact Vanishing & Ward Discretization -/

/-- Explicit multi-point spectator contact operator measuring the change of the `(n - 1)`
    spectator observables `∏_{j ≠ i₀} Φ j (z j)` when links `e_at α (z i₀)` near slot `i₀` are
    multiplied by `g_step α`. -/
def spectatorLinkContactOp
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {G : Type*} [Group G]
    (s : G → ℝ) (β : ℝ) {ι : Type*} [Fintype ι] {n : ℕ} (i₀ : Fin n)
    (Φ : Fin n → Site4D N → (Link4D N → G) → ℝ)
    (e_at : ι → Site4D N → Link4D N)
    (g_step : ι → G)
    (K_pre : ι → Site4D N → (Link4D N → G) → ℝ)
    (z : Fin n → Site4D N) (U : Link4D N → G) : ℝ :=
  ∑ α : ι,
    K_pre α (z i₀) (linkMul (e_at α (z i₀)) (g_step α) U) *
      Real.exp (linkMulDeltaAction s β (e_at α (z i₀)) (g_step α) U) *
      ((∏ j ∈ Finset.univ.erase i₀, Φ j (z j) (linkMul (e_at α (z i₀)) (g_step α) U)) -
        ∏ j ∈ Finset.univ.erase i₀, Φ j (z j) U)

/-- **`BCOW2a` (`ymExpect4D_multipoint_sd_plus_spectatorContact_eq_zero` — zero open
    hypotheses):**
    Exact all-configuration `(n)`-point Haar Schwinger–Dyson identity: for **every** tuple of
    sites `z : Fin n → Site4D N` (even when spectator sites coincide with `z i₀`), the Wilson
    expectation of `localFiniteStepSDOp(z i₀) * ∏_{j ≠ i₀} Φ j (z j) + spectatorLinkContactOp`
    vanishes identically (`= 0`). -/
theorem ymExpect4D_multipoint_sd_plus_spectatorContact_eq_zero
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {ι : Type*} [Fintype ι] {n : ℕ} (i₀ : Fin n)
    (Φ : Fin n → Site4D N → (Link4D N → G) → ℝ)
    (hΦ_cont : ∀ (j : Fin n) (x : Site4D N), Continuous (Φ j x))
    (e_at : ι → Site4D N → Link4D N)
    (g_step : ι → G)
    (K_pre : ι → Site4D N → (Link4D N → G) → ℝ)
    (hK_cont : ∀ (α : ι) (x : Site4D N), Continuous (K_pre α x))
    (z : Fin n → Site4D N) :
    ymExpect4D G s β N
      (fun U ↦
        localFiniteStepSDOp s β e_at g_step K_pre (z i₀) U *
          (∏ j ∈ Finset.univ.erase i₀, Φ j (z j) U) +
        spectatorLinkContactOp s β i₀ Φ e_at g_step K_pre z U) = 0 := by
  let O_spec : (Link4D N → G) → ℝ := fun U ↦ ∏ j ∈ Finset.univ.erase i₀, Φ j (z j) U
  have hO_cont : Continuous O_spec :=
    continuous_finsetProd _ fun j _ ↦ hΦ_cont j (z j)
  let term : ι → (Link4D N → G) → ℝ := fun α U ↦
    (K_pre α (z i₀) * O_spec) (linkMul (e_at α (z i₀)) (g_step α) U) *
        (Real.exp (linkMulDeltaAction s β (e_at α (z i₀)) (g_step α) U) - 1) +
      ((K_pre α (z i₀) * O_spec) (linkMul (e_at α (z i₀)) (g_step α) U) -
        (K_pre α (z i₀) * O_spec) U)
  have hpt : (fun U : Link4D N → G ↦
        localFiniteStepSDOp s β e_at g_step K_pre (z i₀) U * O_spec U +
          spectatorLinkContactOp s β i₀ Φ e_at g_step K_pre z U) =
      fun U ↦ ∑ α : ι, term α U := by
    funext U
    unfold localFiniteStepSDOp spectatorLinkContactOp
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    dsimp only [term, Pi.mul_apply, O_spec]
    ring
  have hterm_cont : ∀ α : ι, Continuous (term α) := fun α ↦ by
    have hKO : Continuous (K_pre α (z i₀) * O_spec) := (hK_cont α (z i₀)).mul hO_cont
    have hKO_m := hKO.comp (continuous_linkMul_config (e_at α (z i₀)) (g_step α))
    have hd_c := continuous_linkMulDeltaAction_config hs β (e_at α (z i₀)) (g_step α)
    exact (hKO_m.mul ((Real.continuous_exp.comp hd_c).sub continuous_const)).add (hKO_m.sub hKO)
  change ymExpect4D G s β N (fun U ↦
    localFiniteStepSDOp s β e_at g_step K_pre (z i₀) U * O_spec U +
      spectatorLinkContactOp s β i₀ Φ e_at g_step K_pre z U) = 0
  rw [hpt, Peristrophe.ymExpect4D_sum hs β Finset.univ term (fun α _ ↦ hterm_cont α)]
  exact Finset.sum_eq_zero fun α _ ↦
    (ymExpect4D_linkMul_schwingerDyson G (N := N) hs β (e_at α (z i₀)) (g_step α)
      ((hK_cont α (z i₀)).mul hO_cont)).2.1

private lemma zmod_val_natCast_le_bcow {M : ℕ} [NeZero M] (k : ℕ) :
    ((k : ZMod M).val) ≤ k := by
  cases M with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m => rw [ZMod.val_natCast]; exact Nat.mod_le k (m + 1)

private lemma torusCoordDist_natCast_zero_of_pos_lt_bcow
    {M : ℕ} [NeZero M] {k : ℕ} (hk0 : 0 < k) (hkM : k < M) :
    torusCoordDist M (k : ZMod M) 0 = min k (M - k) := by
  unfold torusCoordDist
  rw [sub_zero, zero_sub]
  have hv1 : (k : ZMod M).val = k := ZMod.val_natCast_of_lt hkM
  have h0 : ((k + (M - k) : ℕ) : ZMod M) = 0 := by
    rw [Nat.add_sub_of_le hkM.le, ZMod.natCast_self]
  push_cast at h0
  have hneg_eq : (-(k : ZMod M)) = ((M - k : ℕ) : ZMod M) := by
    calc -(k : ZMod M) = -(k : ZMod M) + 0 := (add_zero _).symm
      _ = -(k : ZMod M) + ((k : ZMod M) + ((M - k : ℕ) : ZMod M)) := by rw [← h0]
      _ = ((M - k : ℕ) : ZMod M) := by ring
  have hv2 : (-(k : ZMod M)).val = M - k := by
    rw [hneg_eq]
    exact ZMod.val_natCast_of_lt (Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne M)) hk0)
  rw [hv1, hv2]

private lemma torusCoordDist_intCast_eq_min_bcow
    {M : ℕ} [NeZero M] {c₁ c₂ : ℤ}
    (hpos : 0 < |c₁ - c₂|) (hlt : |c₁ - c₂| < (M : ℤ)) :
    torusCoordDist M (c₁ : ZMod M) (c₂ : ZMod M) =
      min (c₁ - c₂).natAbs (M - (c₁ - c₂).natAbs) := by
  set k : ℕ := (c₁ - c₂).natAbs
  have hcast : (k : ℤ) = |c₁ - c₂| := Int.natCast_natAbs (c₁ - c₂)
  have hk0 : 0 < k := by exact_mod_cast (hpos.trans_eq hcast.symm)
  have hkM : k < M := by exact_mod_cast (hcast.trans_lt hlt)
  by_cases hge : 0 ≤ c₁ - c₂
  · have hsub : c₁ - c₂ = (k : ℤ) := (abs_of_nonneg hge).symm.trans hcast.symm
    have hz : (c₁ : ZMod M) - (c₂ : ZMod M) = (k : ZMod M) := by
      rw [← Int.cast_sub, hsub, Int.cast_natCast]
    have hnz : (c₂ : ZMod M) - (c₁ : ZMod M) = -(k : ZMod M) := by rw [← neg_sub, hz]
    unfold torusCoordDist; rw [hz, hnz]
    have hbase := torusCoordDist_natCast_zero_of_pos_lt_bcow (M := M) hk0 hkM
    unfold torusCoordDist at hbase; rwa [sub_zero, zero_sub] at hbase
  · push Not at hge
    have hsub : c₂ - c₁ = (k : ℤ) := by rw [hcast, abs_of_neg hge, neg_sub]
    have hz : (c₂ : ZMod M) - (c₁ : ZMod M) = (k : ZMod M) := by
      rw [← Int.cast_sub, hsub, Int.cast_natCast]
    have hnz : (c₁ : ZMod M) - (c₂ : ZMod M) = -(k : ZMod M) := by rw [← neg_sub, hz]
    rw [torusCoordDist_symm]; unfold torusCoordDist; rw [hz, hnz]
    have hbase := torusCoordDist_natCast_zero_of_pos_lt_bcow (M := M) hk0 hkM
    unfold torusCoordDist at hbase; rwa [sub_zero, zero_sub] at hbase

private lemma coord_abs_le_of_euclidNormSq4_le_bcow
    {v : Spacetime4} {B : ℝ} (hB : 0 ≤ B) (hv : euclidNormSq4 v ≤ B ^ 2) (μ : Fin 4) :
    |v μ| ≤ B := by
  have hsq : (v μ) ^ 2 ≤ B ^ 2 := by
    rw [euclidNormSq4_eq] at hv
    match μ with
    | 0 | 1 | 2 | 3 =>
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
  have habs := sq_le_sq.mp hsq
  rwa [abs_of_nonneg hB] at habs

private lemma torusInfDist_lb_of_euclid_sep_bcow
    {M : ℕ} [NeZero M] {a d : ℝ} {u v : Spacetime4}
    (ha : 0 < a) (hd : 0 < d) (ha_d : 4 * a ≤ d)
    (hsep : d ^ 2 ≤ euclidNormSq4 (u - v))
    (hub : ∀ μ : Fin 4, |u μ - v μ| ≤ (M : ℝ) * a - d / 2 - a) :
    d / 2 - a <
      a * (torusInfDist M (idxSite (cube4 M) (fun μ ↦ ⌊u μ / a⌋))
        (idxSite (cube4 M) (fun μ ↦ ⌊v μ / a⌋)) : ℝ) := by
  obtain ⟨μ, hμ_sq⟩ : ∃ μ : Fin 4, (d / 2) ^ 2 ≤ (u μ - v μ) ^ 2 := by
    by_contra hall
    push Not at hall
    rw [euclidNormSq4_eq] at hsep
    simp only [Pi.sub_apply] at hsep
    linarith [hall 0, hall 1, hall 2, hall 3]
  have hμ_abs : d / 2 ≤ |u μ - v μ| := by
    have h1 := sq_le_sq.mp hμ_sq
    rwa [abs_of_pos (half_pos hd)] at h1
  set c₁ : ℤ := ⌊u μ / a⌋
  set c₂ : ℤ := ⌊v μ / a⌋
  set ks : ℕ := (c₁ - c₂).natAbs
  have hks_z : (ks : ℤ) = |c₁ - c₂| := Int.natCast_natAbs (c₁ - c₂)
  have hks_r : (ks : ℝ) = |(⌊u μ / a⌋ : ℝ) - (⌊v μ / a⌋ : ℝ)| := by
    have hc : ((|c₁ - c₂| : ℤ) : ℝ) = |(⌊u μ / a⌋ : ℝ) - (⌊v μ / a⌋ : ℝ)| := by
      dsimp only [c₁, c₂]; push_cast; rfl
    rw [← Int.cast_natCast ks, hks_z, hc]
  have hu1 : (⌊u μ / a⌋ : ℝ) ≤ u μ / a := Int.floor_le _
  have hu2 : u μ / a < (⌊u μ / a⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have hv1 : (⌊v μ / a⌋ : ℝ) ≤ v μ / a := Int.floor_le _
  have hv2 : v μ / a < (⌊v μ / a⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have hdiff_div : |u μ - v μ| / a < (ks : ℝ) + 1 := by
    rw [hks_r]
    have habs_div : |u μ - v μ| / a = |u μ / a - v μ / a| := by
      rw [← sub_div, abs_div, abs_of_pos ha]
    rw [habs_div]
    have hab : (⌊u μ / a⌋ : ℝ) - (⌊v μ / a⌋ : ℝ) ≤ |(⌊u μ / a⌋ : ℝ) - (⌊v μ / a⌋ : ℝ)| :=
      le_abs_self _
    have hba : (⌊v μ / a⌋ : ℝ) - (⌊u μ / a⌋ : ℝ) ≤ |(⌊u μ / a⌋ : ℝ) - (⌊v μ / a⌋ : ℝ)| := by
      rw [abs_sub_comm]; exact le_abs_self _
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hmul_lb : d / 2 < a * (ks : ℝ) + a := by
    have hm := (div_lt_iff₀ ha).mp hdiff_div
    linarith
  have hks_pos_r : (0 : ℝ) < (ks : ℝ) := by
    by_contra hle; push Not at hle
    have hnp : a * (ks : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha.le hle
    linarith
  have hks_pos : 0 < ks := Nat.cast_pos.mp hks_pos_r
  have hpos_abs : 0 < |c₁ - c₂| := by rw [← hks_z]; exact_mod_cast hks_pos
  have hks_ub_div : (ks : ℝ) < |u μ - v μ| / a + 1 := by
    have habs_div : |u μ / a - v μ / a| = |u μ - v μ| / a := by
      rw [← sub_div, abs_div, abs_of_pos ha]
    rw [hks_r]
    exact abs_lt.mpr ⟨by linarith [neg_abs_le (u μ / a - v μ / a), habs_div],
      by linarith [le_abs_self (u μ / a - v μ / a), habs_div]⟩
  have hmul_ub : a * (ks : ℝ) < (M : ℝ) * a - d / 2 := by
    have h1 := mul_lt_mul_of_pos_right hks_ub_div ha
    have h2 : (|u μ - v μ| / a + 1) * a = |u μ - v μ| + a := by field_simp [ha.ne']
    linarith [hub μ]
  have hkM : ks < M := by
    have hma : (ks : ℝ) * a < (M : ℝ) * a := by linarith
    exact_mod_cast (lt_of_mul_lt_mul_right hma ha.le)
  have hlt_abs : |c₁ - c₂| < (M : ℤ) := by rw [← hks_z]; exact_mod_cast hkM
  set σ_u := idxSite (cube4 M) (fun ν ↦ ⌊u ν / a⌋)
  set σ_v := idxSite (cube4 M) (fun ν ↦ ⌊v ν / a⌋)
  have hcd_eq : torusCoordDist M (σ_u μ) (σ_v μ) = min ks (M - ks) :=
    torusCoordDist_intCast_eq_min_bcow hpos_abs hlt_abs
  have hmin_lb : d / 2 - a < a * ((min ks (M - ks) : ℕ) : ℝ) := by
    rcases min_cases ks (M - ks) with ⟨heq, _⟩ | ⟨heq, _⟩ <;> rw [heq]
    · linarith
    · rw [Nat.cast_sub hkM.le]; linarith
  have hsup_ge : min ks (M - ks) ≤ torusInfDist M σ_u σ_v := by
    rw [← hcd_eq]
    exact Finset.le_sup
      (f := fun ν : Fin 4 ↦ torusCoordDist M (σ_u ν) (σ_v ν)) (Finset.mem_univ μ)
  have hcast : ((min ks (M - ks) : ℕ) : ℝ) ≤ (torusInfDist M σ_u σ_v : ℝ) := by
    exact_mod_cast hsup_ge
  exact hmin_lb.trans_le (mul_le_mul_of_nonneg_left hcast ha.le)

/-- **`BCOW2b` (`spectatorLinkContactOp_eq_zero_of_offDiag_sep` — zero open hypotheses):**
    Whenever `y ∈ offDiagShell4D (r_ord + 2) δ ∩ ballN (r_ord + 2) (M * a / 4)` with
    `((2 * (r_sd + r_chan + 2) : ℕ) : ℝ) * a ≤ δ` (in particular `8 * a ≤ δ`, i.e. `a ≤ δ / 8`,
    at `r_sd = 1, r_chan = 1`) and `2 * δ ≤ M * a`, the link supports of `e_at α (z i₀)` and every
    spectator observable `Φ j (z j)` (`j ≠ i₀`) are disjoint, so `spectatorLinkContactOp` vanishes
    pointwise on `U` (`= 0` for every configuration `U`). -/
theorem spectatorLinkContactOp_eq_zero_of_offDiag_sep
    {G : Type*} [Group G]
    (s : G → ℝ) (β : ℝ)
    {M r_sd r_chan r_ord : ℕ} [NeZero M] {a δ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ)
    (ha_small : ((2 * (r_sd + r_chan + 2) : ℕ) : ℝ) * a ≤ δ)
    (hbox : 2 * δ ≤ (M : ℝ) * a)
    (i₀ : Fin (r_ord + 2))
    (Φ : Fin (r_ord + 2) → Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ)
    (hΦ_loc : ∀ (j : Fin (r_ord + 2)) (z : Site4D (cube4 M))
      (U₁ U₂ : Link4D (cube4 M) → G),
      (∀ e : Link4D (cube4 M), SiteNear4D (cube4 M) r_chan z e.1 → U₁ e = U₂ e) →
      Φ j z U₁ = Φ j z U₂)
    {ι : Type*} [Fintype ι]
    (e_at : ι → Site4D (cube4 M) → Link4D (cube4 M))
    (he_near : ∀ (α : ι) (x : Site4D (cube4 M)), SiteNear4D (cube4 M) r_sd x (e_at α x).1)
    (g_step : ι → G)
    (K_pre : ι → Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ)
    {y : SpacetimeN (r_ord + 2)}
    (hy_sh : y ∈ offDiagShell4D (r_ord + 2) δ)
    (hy_bl : y ∈ ballN (r_ord + 2) ((M : ℝ) * a / 4))
    (U : Link4D (cube4 M) → G) :
    spectatorLinkContactOp s β i₀ Φ e_at g_step K_pre
      (fun j ↦ idxSite (cube4 M) (cellIdx a (r_ord + 2) y j)) U = 0 := by
  let z : Fin (r_ord + 2) → Site4D (cube4 M) :=
    fun j ↦ idxSite (cube4 M) (cellIdx a (r_ord + 2) y j)
  have ha_4 : 4 * a ≤ δ := by
    have h1 : (4 : ℝ) ≤ ((2 * (r_sd + r_chan + 2) : ℕ) : ℝ) := by exact_mod_cast (by omega)
    nlinarith
  have hR_nn : 0 ≤ (M : ℝ) * a / 4 := by
    have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    positivity
  unfold spectatorLinkContactOp
  refine Finset.sum_eq_zero fun α _ ↦ ?_
  have hprod_eq : (∏ j ∈ Finset.univ.erase i₀,
        Φ j (z j) (linkMul (e_at α (z i₀)) (g_step α) U)) =
      ∏ j ∈ Finset.univ.erase i₀, Φ j (z j) U := by
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hji₀ : j ≠ i₀ := Finset.ne_of_mem_erase hj
    have hub : ∀ μ : Fin 4, |y j μ - y i₀ μ| ≤ (M : ℝ) * a - δ / 2 - a := fun μ ↦ by
      have h1 := coord_abs_le_of_euclidNormSq4_le_bcow hR_nn (hy_bl j) μ
      have h2 := coord_abs_le_of_euclidNormSq4_le_bcow hR_nn (hy_bl i₀) μ
      have h3 := abs_sub (y j μ) (y i₀ μ)
      linarith
    have hinf := torusInfDist_lb_of_euclid_sep_bcow (M := M) ha hδ ha_4 (hy_sh j i₀ hji₀) hub
    change δ / 2 - a < a * (torusInfDist M (z j) (z i₀) : ℝ) at hinf
    have hgt : r_sd + r_chan < torusInfDist M (z j) (z i₀) := by
      have hmul : ((r_sd + r_chan : ℕ) : ℝ) * a < (torusInfDist M (z j) (z i₀) : ℝ) * a := by
        push_cast at ha_small ⊢
        linarith
      exact_mod_cast (lt_of_mul_lt_mul_right hmul ha.le)
    refine hΦ_loc j (z j) _ _ fun e he_ch ↦ ?_
    have hne : e ≠ e_at α (z i₀) := by
      intro heq
      rw [heq] at he_ch
      have hd1 := siteNear4D_imp_torusInfDist_le he_ch
      have hd2 := siteNear4D_imp_torusInfDist_le (he_near α (z i₀))
      have htr := torusInfDist_triangle (z j) (e_at α (z i₀)).1 (z i₀)
      rw [torusInfDist_symm M (e_at α (z i₀)).1 (z i₀)] at htr
      omega
    simp only [linkMul, hne, ↓reduceIte]
  rw [hprod_eq, sub_self, mul_zero]

/-- Elementary finite-torus Wilson Cauchy–Schwarz inequality `(E[A * B])^2 ≤ E[A^2] * E[B^2]`
    proved directly from quadratic nonnegativity `0 ≤ E[(t * B - A)^2]` (`W = 0`). -/
theorem ymExpect4D_cauchy_schwarz_sq
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {A B : (Link4D N → G) → ℝ} (hA : Continuous A) (hB : Continuous B) :
    (ymExpect4D G s β N (fun U ↦ A U * B U)) ^ 2 ≤
      ymExpect4D G s β N (fun U ↦ (A U) ^ 2) *
        ymExpect4D G s β N (fun U ↦ (B U) ^ 2) := by
  set ea2 : ℝ := ymExpect4D G s β N (fun U ↦ (A U) ^ 2)
  set eb2 : ℝ := ymExpect4D G s β N (fun U ↦ (B U) ^ 2)
  set eab : ℝ := ymExpect4D G s β N (fun U ↦ A U * B U)
  have hnn_sq : ∀ F : (Link4D N → G) → ℝ, Continuous F →
      0 ≤ ymExpect4D G s β N (fun U ↦ (F U) ^ 2) := by
    intro F _
    have : IsProbabilityMeasure (linkHaar4D G N) := by unfold linkHaar4D; infer_instance
    unfold ymExpect4D
    exact div_nonneg
      (integral_nonneg fun U ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg (F U)))
      (wilsonPartition4D_pos G hs β N).le
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * eb2 - 2 * t * eab + ea2 := by
    intro t
    have h0 := hnn_sq (fun U ↦ t * B U - A U) ((continuous_const.mul hB).sub hA)
    have hpt : (fun U : Link4D N → G ↦ (t * B U - A U) ^ 2) =
        fun U ↦ (t ^ 2 * (B U) ^ 2 - (2 * t) * (A U * B U)) + (A U) ^ 2 :=
      funext fun _ ↦ by ring
    rw [hpt] at h0
    have hc1 : Continuous (fun U : Link4D N → G ↦ t ^ 2 * (B U) ^ 2) :=
      continuous_const.mul (hB.pow 2)
    have hc2 : Continuous (fun U : Link4D N → G ↦ (2 * t) * (A U * B U)) :=
      continuous_const.mul (hA.mul hB)
    have hc12 : Continuous
        (fun U : Link4D N → G ↦ t ^ 2 * (B U) ^ 2 - (2 * t) * (A U * B U)) :=
      hc1.sub hc2
    have hc3 : Continuous (fun U : Link4D N → G ↦ (A U) ^ 2) := hA.pow 2
    rw [WilsonTimeSymmetries4D.ymExpect4D_add G hs β N hc12 hc3,
      WilsonTimeSymmetries4D.ymExpect4D_sub G hs β N hc1 hc2,
      WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β N,
      WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β N] at h0
    dsimp only [ea2, eb2, eab]
    linarith
  have heb2_nn : 0 ≤ eb2 := hnn_sq B hB
  rcases lt_or_eq_of_le heb2_nn with heb2_pos | heb2_zero
  · have hq := hquad (eab / eb2)
    have hsimpl : (eab / eb2) ^ 2 * eb2 - 2 * (eab / eb2) * eab + ea2 =
        (ea2 * eb2 - eab ^ 2) / eb2 := by
      field_simp [heb2_pos.ne']
      ring
    rw [hsimpl, div_nonneg_iff] at hq
    rcases hq with ⟨hnum, _⟩ | ⟨_, hden⟩
    · linarith
    · linarith
  · have heb0 : eb2 = 0 := heb2_zero.symm
    have heab0 : eab = 0 := by
      by_contra hne
      have hq := hquad ((ea2 + 1) / (2 * eab))
      rw [heb0, mul_zero, zero_sub] at hq
      have h2ne : 2 * eab ≠ 0 := mul_ne_zero two_ne_zero hne
      have hcanc : 2 * ((ea2 + 1) / (2 * eab)) * eab = ea2 + 1 := by
        field_simp [h2ne]
      linarith
    rw [heb0, heab0]
    norm_num

/-- **`BCOW2c` (`idc_ward_anomaly_jacobian_cancellation_m_ge_1`):**
    1. Universalizes `WC5`'s `m_ord ≥ 1` Ward remainder so a single direction-indexed local SD
       operator `(r_sd, k_terms, e_at, g_step, K_pre)` per `ν_dir : Fin 4` (independent of `r_ord`,
       `ξ₀`, `i₀`, and `G_s`) discharges the full `WC5` `hward_anom` obligation;
    2. Proves via `ymExpect4D_cauchy_schwarz_sq` and shift invariance that if the single-site `L²`
       continuum-discretization remainder `ymExpect4D ((Δ_disc ν_dir m 0)^2)` times the off-diagonal
       spectator `L²` envelope tends to `0`, then the Schwinger Ward remainder tends to `0` for
       every `G_s : OffDiagSchwartzSubmodule (r_ord + 2)`. -/
theorem idc_ward_anomaly_jacobian_cancellation_m_ge_1
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d_F : ℕ}
    (F_faith : FaithfulGaugeCarrier G d_F) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ)
    (P_ctr : CurvatureRenormTower4D) :
    have : ∀ r : ℕ, NeZero (twoLoopTorusSide M₁ K r) := fun r ↦
      ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K r).ne'⟩
    let φ_0pp := fun r : ℕ ↦ rescaledCubeField L.carrier
      (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) r)
      (twoLoopBetaSchedule G L β_cross δβ r) (cube4 (twoLoopTorusSide M₁ K r))
    ((∀ ν_dir : Fin 4,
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
              let M_m := twoLoopTorusSide M₁ K m
              let a_m := twoLoopSpacing ℓ_conf M₁ m
              let β_m := twoLoopBetaSchedule G L β_cross δβ m
              latticeMixedSchwinger L.carrier.wilsonPlaq β_m (cube4 M_m) a_m (r_ord + 2)
                (Function.update
                  (fun j ↦ latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                    φ_0pp P_ctr (ξ₀ j) m) i₀
                  (fun x U ↦ latRenormSymDivStress L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                      φ_0pp P_ctr a_m m ν_dir x U -
                    localFiniteStepSDOp L.carrier.wilsonPlaq β_m (e_at m) (g_step m)
                      (K_pre m) x U)) G_s.1)
              atTop (𝓝 0)) →
      ∀ (r_ord : ℕ) (ξ₀ : Fin (r_ord + 2) → FullChannelIdx4D) (i₀ : Fin (r_ord + 2))
        (ν_dir : Fin 4) (G_s : OffDiagSchwartzSubmodule (r_ord + 2)),
        ∃ (r_sd k_terms : ℕ)
          (e_at : ∀ m : ℕ, Fin k_terms → Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
            Link4D (cube4 (twoLoopTorusSide M₁ K m)))
          (g_step : ∀ _m : ℕ, Fin k_terms → G)
          (K_pre : ∀ m : ℕ, Fin k_terms → Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
            (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) → ℝ),
          (∀ (m : ℕ) (α : Fin k_terms) (x : Site4D (cube4 (twoLoopTorusSide M₁ K m))),
            SiteNear4D (cube4 (twoLoopTorusSide M₁ K m)) r_sd x (e_at m α x).1 ∧
            Continuous (K_pre m α x)) ∧
          Tendsto (fun m : ℕ ↦
            let M_m := twoLoopTorusSide M₁ K m
            let a_m := twoLoopSpacing ℓ_conf M₁ m
            let β_m := twoLoopBetaSchedule G L β_cross δβ m
            latticeMixedSchwinger L.carrier.wilsonPlaq β_m (cube4 M_m) a_m (r_ord + 2)
              (Function.update
                (fun j ↦ latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                  φ_0pp P_ctr (ξ₀ j) m) i₀
                (fun x U ↦ latRenormSymDivStress L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                    φ_0pp P_ctr a_m m ν_dir x U -
                  localFiniteStepSDOp L.carrier.wilsonPlaq β_m (e_at m) (g_step m)
                    (K_pre m) x U)) G_s.1)
            atTop (𝓝 0)) ∧
    (∀ (r_ord : ℕ) (ξ₀ : Fin (r_ord + 2) → FullChannelIdx4D) (i₀ : Fin (r_ord + 2))
      (G_s : OffDiagSchwartzSubmodule (r_ord + 2))
      (Δ_disc : ∀ m : ℕ, Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
        (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) → ℝ),
      (∀ (m : ℕ) (x : Site4D (cube4 (twoLoopTorusSide M₁ K m))), Continuous (Δ_disc m x)) →
      (∀ (m : ℕ) (x v : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
        (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
        Δ_disc m (x + v) (shiftConfig v U) = Δ_disc m x U) →
      ∀ (B_spec2 : ℕ → ℝ), (∀ m : ℕ, 0 ≤ B_spec2 m) →
      (∀ᶠ m : ℕ in atTop,
        let M_m := twoLoopTorusSide M₁ K m
        let a_m := twoLoopSpacing ℓ_conf M₁ m
        let β_m := twoLoopBetaSchedule G L β_cross δβ m
        ∀ y : SpacetimeN (r_ord + 2), G_s.1 y ≠ 0 →
          ymExpect4D G L.carrier.wilsonPlaq β_m (cube4 M_m)
            (fun U ↦ (∏ j ∈ Finset.univ.erase i₀,
              latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K) φ_0pp P_ctr
                (ξ₀ j) m (idxSite (cube4 M_m) (cellIdx a_m (r_ord + 2) y j)) U) ^ 2) ≤
            B_spec2 m) →
      Tendsto (fun m : ℕ ↦
        ymExpect4D G L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
          (cube4 (twoLoopTorusSide M₁ K m)) (fun U ↦ (Δ_disc m 0 U) ^ 2) * B_spec2 m)
        atTop (𝓝 0) →
      Tendsto (fun m : ℕ ↦
        let M_m := twoLoopTorusSide M₁ K m
        let a_m := twoLoopSpacing ℓ_conf M₁ m
        let β_m := twoLoopBetaSchedule G L β_cross δβ m
        latticeMixedSchwinger L.carrier.wilsonPlaq β_m (cube4 M_m) a_m (r_ord + 2)
          (Function.update
            (fun j ↦ latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K) φ_0pp
              P_ctr (ξ₀ j) m) i₀ (Δ_disc m)) G_s.1)
        atTop (𝓝 0)) := by
  have : ∀ r : ℕ, NeZero (twoLoopTorusSide M₁ K r) := fun r ↦
    ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K r).ne'⟩
  have _ := hℓ
  intro _ φ_0pp
  refine ⟨?_, ?_⟩
  · intro huniv r_ord ξ₀ i₀ ν_dir G_s
    obtain ⟨r_sd, k_terms, e_at, g_step, K_pre, hEK, hlim⟩ := huniv ν_dir
    exact ⟨r_sd, k_terms, e_at, g_step, K_pre, hEK, hlim r_ord ξ₀ i₀ G_s⟩
  · intro r_ord ξ₀ i₀ G_s Δ_disc hΔ_cont hΔ_shift B_spec2 hB_nn hev_spec hprod_zero
    have hφ_cont : ∀ (m : ℕ) (x : Site4D (cube4 (twoLoopTorusSide M₁ K m))),
        Continuous (φ_0pp m x) :=
      fun m x ↦ (rescaledCubeField_cont_and_mean_zero L.carrier _ _ _ x).1
    have hφ_sh : ∀ (m : ℕ) (x v : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
        (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
        φ_0pp m (x + v) (shiftConfig v U) = φ_0pp m x U :=
      fun m ↦ cov_aff _ _ (plaqCubeCellField_shift L.carrier.wilsonPlaq)
    have hlaws := fun (j : Fin (r_ord + 2)) (m : ℕ) ↦
      latticeChannelObs4D_laws L.carrier F_faith.rep (twoLoopTorusSide M₁ K) φ_0pp
        (fun _ ↦ 1)
        (fun k x g U ↦ by
          dsimp only [φ_0pp, rescaledCubeField, aff]
          rw [plaqCubeCellField_gauge_inv L.carrier])
        hφ_sh
        (fun k x U V hUV ↦ by
          dsimp only [φ_0pp, rescaledCubeField, aff]
          rw [plaqCubeCellField_local L.carrier.wilsonPlaq x U V hUV])
        hφ_cont P_ctr (ξ₀ j) m
    let I_G : ℝ := ∫ y : SpacetimeN (r_ord + 2), ‖G_s.1 y‖
    have hG_int : Integrable (fun y : SpacetimeN (r_ord + 2) ↦ ‖G_s.1 y‖) volume :=
      G_s.1.integrable.norm
    let err_m : ℕ → ℝ := fun m ↦
      Real.sqrt (ymExpect4D G L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
        (cube4 (twoLoopTorusSide M₁ K m)) (fun U ↦ (Δ_disc m 0 U) ^ 2) * B_spec2 m)
    have herr_zero : Tendsto (fun m : ℕ ↦ I_G * err_m m) atTop (𝓝 0) := by
      have hc0 : Tendsto Real.sqrt (𝓝 0) (𝓝 (Real.sqrt 0)) :=
        (Real.continuous_sqrt.continuousAt (x := 0)).tendsto
      rw [Real.sqrt_zero] at hc0
      have hsq0 : Tendsto err_m atTop (𝓝 0) := hc0.comp hprod_zero
      simpa only [mul_zero] using hsq0.const_mul I_G
    rw [Metric.tendsto_nhds] at herr_zero ⊢
    intro ε hε
    filter_upwards [hev_spec, herr_zero ε hε] with m hm_spec hm_lt
    rw [dist_zero_right] at hm_lt ⊢
    have hbound :
        ‖latticeMixedSchwinger L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
            (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) (r_ord + 2)
            (Function.update
              (fun j ↦ latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K) φ_0pp
                P_ctr (ξ₀ j) m) i₀ (Δ_disc m)) G_s.1‖ ≤
          I_G * err_m m := by
      rw [latticeMixedSchwinger_apply_siteCorr]
      refine (norm_integral_le_integral_norm _).trans ?_
      have herr_nn : 0 ≤ err_m m := Real.sqrt_nonneg _
      have hpt : ∀ y : SpacetimeN (r_ord + 2),
          ‖G_s.1 y * ((latticeMixedSiteCorr L.carrier.wilsonPlaq
              (twoLoopBetaSchedule G L β_cross δβ m) (cube4 (twoLoopTorusSide M₁ K m))
              (twoLoopSpacing ℓ_conf M₁ m) (r_ord + 2)
              (Function.update
                (fun j ↦ latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                  φ_0pp P_ctr (ξ₀ j) m) i₀ (Δ_disc m)) y : ℝ) : ℂ)‖ ≤
            ‖G_s.1 y‖ * err_m m := by
        intro y
        by_cases hy0 : G_s.1 y = 0
        · simp [hy0]
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          set M_m := twoLoopTorusSide M₁ K m
          set a_m := twoLoopSpacing ℓ_conf M₁ m
          set β_m := twoLoopBetaSchedule G L β_cross δβ m
          let z := fun j ↦ idxSite (cube4 M_m) (cellIdx a_m (r_ord + 2) y j)
          let O_rest : (Link4D (cube4 M_m) → G) → ℝ := fun U ↦
            ∏ j ∈ Finset.univ.erase i₀,
              latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K) φ_0pp P_ctr
                (ξ₀ j) m (z j) U
          have hO_cont : Continuous O_rest :=
            continuous_finsetProd _ fun j _ ↦ (hlaws j m).2.2.2 (z j)
          unfold latticeMixedSiteCorr latticeMixedSiteCorrSites
          have hprod : (fun U : Link4D (cube4 M_m) → G ↦
              ∏ j : Fin (r_ord + 2),
                Function.update
                  (fun k ↦ latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                    φ_0pp P_ctr (ξ₀ k) m) i₀ (Δ_disc m) j (z j) U) =
              fun U ↦ Δ_disc m (z i₀) U * O_rest U := by
            funext U
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
            have h0 : Function.update
                (fun k ↦ latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                  φ_0pp P_ctr (ξ₀ k) m) i₀ (Δ_disc m) i₀ (z i₀) U = Δ_disc m (z i₀) U := by simp
            have hr : (∏ j ∈ Finset.univ.erase i₀,
                Function.update
                  (fun k ↦ latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                    φ_0pp P_ctr (ξ₀ k) m) i₀ (Δ_disc m) j (z j) U) = O_rest U :=
              Finset.prod_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
            rw [h0, hr]
          rw [hprod]
          have hcs := ymExpect4D_cauchy_schwarz_sq L.carrier.continuous_wilsonPlaq β_m
            (hΔ_cont m (z i₀)) hO_cont
          have hsh_Δ : ymExpect4D G L.carrier.wilsonPlaq β_m (cube4 M_m)
                (fun U ↦ (Δ_disc m (z i₀) U) ^ 2) =
              ymExpect4D G L.carrier.wilsonPlaq β_m (cube4 M_m)
                (fun U ↦ (Δ_disc m 0 U) ^ 2) := by
            have hfn : (fun U : Link4D (cube4 M_m) → G ↦ (Δ_disc m (z i₀) U) ^ 2) =
                fun U ↦ (Δ_disc m 0 (shiftConfig (-(z i₀)) U)) ^ 2 := by
              funext U
              have h1 := hΔ_shift m (z i₀) (-(z i₀)) U
              rw [add_neg_cancel] at h1
              rw [← h1]
            rw [hfn]
            exact Peristrophe.ymExpect4D_shiftConfig (G := G) L.carrier.wilsonPlaq β_m (-(z i₀))
              (fun W : Link4D (cube4 M_m) → G ↦ (Δ_disc m 0 W) ^ 2)
          have hΔ2_nn : 0 ≤ ymExpect4D G L.carrier.wilsonPlaq β_m (cube4 M_m)
              (fun U ↦ (Δ_disc m 0 U) ^ 2) := by
            have : IsProbabilityMeasure (linkHaar4D G (cube4 M_m)) := by
              unfold linkHaar4D; infer_instance
            unfold ymExpect4D
            exact div_nonneg
              (integral_nonneg fun U ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
              (wilsonPartition4D_pos G L.carrier.continuous_wilsonPlaq β_m (cube4 M_m)).le
          have hsq_le : (ymExpect4D G L.carrier.wilsonPlaq β_m (cube4 M_m)
                (fun U ↦ Δ_disc m (z i₀) U * O_rest U)) ^ 2 ≤
              ymExpect4D G L.carrier.wilsonPlaq β_m (cube4 M_m) (fun U ↦ (Δ_disc m 0 U) ^ 2) *
                B_spec2 m := by
            rw [hsh_Δ] at hcs
            exact hcs.trans (mul_le_mul_of_nonneg_left (hm_spec y hy0) hΔ2_nn)
          rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt hsq_le
      have hint_norm : Integrable (fun y : SpacetimeN (r_ord + 2) ↦
          ‖G_s.1 y * ((latticeMixedSiteCorr L.carrier.wilsonPlaq
            (twoLoopBetaSchedule G L β_cross δβ m) (cube4 (twoLoopTorusSide M₁ K m))
            (twoLoopSpacing ℓ_conf M₁ m) (r_ord + 2)
            (Function.update
              (fun j ↦ latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K) φ_0pp
                P_ctr (ξ₀ j) m) i₀ (Δ_disc m)) y : ℝ) : ℂ)‖) volume := by
        refine (hG_int.mul_const (err_m m)).mono' ?_ (Eventually.of_forall fun y ↦ ?_)
        · exact (G_s.1.continuous.aestronglyMeasurable.mul
            (memLp_latticeMixedSiteCorr L.carrier.wilsonPlaq
              (twoLoopBetaSchedule G L β_cross δβ m)
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
              (r_ord + 2) _).aestronglyMeasurable).norm
        · rw [Real.norm_of_nonneg (norm_nonneg _)]
          exact hpt y
      calc ∫ y, ‖G_s.1 y * ((latticeMixedSiteCorr L.carrier.wilsonPlaq
              (twoLoopBetaSchedule G L β_cross δβ m) (cube4 (twoLoopTorusSide M₁ K m))
              (twoLoopSpacing ℓ_conf M₁ m) (r_ord + 2)
              (Function.update
                (fun j ↦ latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                  φ_0pp P_ctr (ξ₀ j) m) i₀ (Δ_disc m)) y : ℝ) : ℂ)‖
          ≤ ∫ y, ‖G_s.1 y‖ * err_m m :=
            integral_mono hint_norm (hG_int.mul_const (err_m m)) hpt
        _ = I_G * err_m m := integral_mul_const (err_m m) _
    exact (hbound.trans (le_abs_self _)).trans_lt hm_lt

/-! ## Section 3 (`BCOW3`): Unitary Loop/Curvature Sup-Norms & Non-Scalar `hB_sub` Discharge -/

/-- **`BCOW3a-1` (`norm_unitary_entry_and_char_le` — zero open hypotheses):**
    For any `d`-dimensional continuous unitary representation `R : ContUnitaryRep G d` and any
    group element `g : G`, every matrix entry satisfies `‖R.ρ g i j‖ ≤ 1` and the character
    satisfies `‖R.char g‖ ≤ (d : ℝ)`. -/
theorem norm_unitary_entry_and_char_le
    {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (g : G) :
    (∀ i j : Fin d, ‖R.ρ g i j‖ ≤ 1) ∧ ‖R.char g‖ ≤ (d : ℝ) := by
  have hentry : ∀ i j : Fin d, ‖R.ρ g i j‖ ≤ 1 := fun i j ↦ by
    have hle : ‖R.ρ g i j‖ ^ 2 ≤ (1 : ℝ) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, one_pow]
      exact entry_normSq_le_one R g i j
    have habs := sq_le_sq.mp hle
    rwa [abs_of_nonneg (norm_nonneg _), abs_one] at habs
  refine ⟨hentry, ?_⟩
  unfold ContUnitaryRep.char Matrix.trace Matrix.diag
  calc ‖∑ i : Fin d, R.ρ g i i‖
      ≤ ∑ i : Fin d, ‖R.ρ g i i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hentry i i
    _ = (d : ℝ) := by simp

private lemma list_prod_abs_le_pow {l : List ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hl : ∀ x ∈ l, |x| ≤ B) : |l.prod| ≤ B ^ l.length := by
  induction l with
  | nil => simp
  | cons a rest ih =>
      simp only [List.mem_cons, forall_eq_or_imp] at hl
      simp only [List.prod_cons, List.length_cons, pow_succ', abs_mul]
      exact mul_le_mul hl.1 (ih hl.2) (abs_nonneg _) hB

private lemma list_sum_abs_le_map_abs (l : List ℝ) :
    |l.sum| ≤ (l.map fun x ↦ |x|).sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
      simp only [List.sum_cons, List.map_cons]
      exact (abs_add_le a rest.sum).trans (add_le_add le_rfl ih)

/-- **`BCOW3a-2` (`raw_observables_uniform_sup_bounds` — zero open hypotheses):**
    Uniform `N`-independent and `U`-independent pointwise bounds on every raw lattice building
    block across `FullChannelIdx4D`:
    1. `|plaqDualPseudoscalarField C.wilsonPlaq x U| ≤ 1`,
    2. `|plaqStressTensorField C.wilsonPlaq μ ν x U| ≤ 8`,
    3. `|latticeCurvQuadRaw R_u i j k l x U| ≤ 4 * (d_u : ℝ) ^ 2`,
    4. `|displacedPlaqMonomial C.wilsonPlaq w x U| ≤ (C.wilsonPlaq 1) ^ w.length`,
    5. `|closedLoopTraceObs R_u δ steps useIm x U| ≤ (d_u : ℝ)` and
       `|closedLoopMonomial R_u p x U| ≤ (d_u : ℝ) ^ p.length`. -/
theorem raw_observables_uniform_sup_bounds
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d d_u : ℕ} (C : CompactNonAbelianGaugeCarrier G d) (R_u : ContUnitaryRep G d_u)
    {N : Fin 4 → ℕ} (x : Site4D N) (U : Link4D N → G) :
    |plaqDualPseudoscalarField C.wilsonPlaq x U| ≤ 1 ∧
    (∀ μ ν : Fin 4, |plaqStressTensorField C.wilsonPlaq μ ν x U| ≤ 8) ∧
    (∀ i j k l : Fin 4, |latticeCurvQuadRaw R_u i j k l x U| ≤ 4 * (d_u : ℝ) ^ 2) ∧
    (∀ w : DisplacedPlaqMonomial4D,
      |displacedPlaqMonomial C.wilsonPlaq w x U| ≤ (C.wilsonPlaq 1) ^ w.length) ∧
    (∀ (δ : Fin 4 → ℤ) (steps : List (Fin 4 × Bool)) (useIm : Bool),
      |closedLoopTraceObs R_u δ steps useIm x U| ≤ (d_u : ℝ)) ∧
    (∀ p : ClosedLoopPoly4D,
      |closedLoopMonomial R_u p x U| ≤ (d_u : ℝ) ^ p.length) := by
  have hs1 : 0 < C.wilsonPlaq 1 := Aperanton.Peristrophe.wilsonPlaq_one_pos C
  have habs_s : ∀ u : G, |C.wilsonPlaq u| ≤ C.wilsonPlaq 1 :=
    Aperanton.Peristrophe.abs_wilsonPlaq_le C
  have hdual : |plaqDualPseudoscalarField C.wilsonPlaq x U| ≤ 1 :=
    abs_plaqDualPseudoscalarField_le C.wilsonPlaq habs_s hs1 x U
  have hstress : ∀ μ ν : Fin 4, |plaqStressTensorField C.wilsonPlaq μ ν x U| ≤ 8 := by
    intro μ ν
    have havg : ∀ α β : Fin 4, |cubePlanePlaqAvg C.wilsonPlaq x U α β| ≤ 1 := by
      intro α β
      unfold cubePlanePlaqAvg
      by_cases hab : α = β
      · simp [hab]
      · simp only [hab, ↓reduceIte]
        have hpos16 : 0 < 16 * C.wilsonPlaq 1 := by positivity
        rw [abs_div, abs_of_pos hpos16, div_le_one hpos16]
        calc |∑ ε : Fin 4 → Bool, C.wilsonPlaq (orientedCornerPlaq U x ε α β)|
            ≤ ∑ ε : Fin 4 → Bool, |C.wilsonPlaq (orientedCornerPlaq U x ε α β)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _ε : Fin 4 → Bool, C.wilsonPlaq 1 :=
              Finset.sum_le_sum fun ε _ ↦ habs_s _
          _ = 16 * C.wilsonPlaq 1 := by
              have hc16 : Fintype.card (Fin 4 → Bool) = 16 := by decide
              rw [Finset.sum_const, Finset.card_univ, hc16]; ring
    unfold plaqStressTensorField
    by_cases hμν : μ = ν
    · simp only [hμν, ↓reduceIte]
      have h1 : |∑ α : Fin 4, cubePlanePlaqAvg C.wilsonPlaq x U ν α| ≤ 4 := by
        calc |∑ α : Fin 4, cubePlanePlaqAvg C.wilsonPlaq x U ν α|
            ≤ ∑ α : Fin 4, |cubePlanePlaqAvg C.wilsonPlaq x U ν α| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _α : Fin 4, (1 : ℝ) := Finset.sum_le_sum fun α _ ↦ havg ν α
          _ = 4 := by norm_num
      have h2 : |∑ α : Fin 4, ∑ β : Fin 4, cubePlanePlaqAvg C.wilsonPlaq x U α β| ≤ 16 := by
        calc |∑ α : Fin 4, ∑ β : Fin 4, cubePlanePlaqAvg C.wilsonPlaq x U α β|
            ≤ ∑ α : Fin 4, ∑ β : Fin 4, |cubePlanePlaqAvg C.wilsonPlaq x U α β| :=
              (Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
          _ ≤ ∑ _α : Fin 4, ∑ _β : Fin 4, (1 : ℝ) :=
              Finset.sum_le_sum fun α _ ↦ Finset.sum_le_sum fun β _ ↦ havg α β
          _ = 16 := by norm_num
      have hsub := abs_sub (∑ α : Fin 4, cubePlanePlaqAvg C.wilsonPlaq x U ν α)
        ((1 / 4 : ℝ) * ∑ α : Fin 4, ∑ β : Fin 4, cubePlanePlaqAvg C.wilsonPlaq x U α β)
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] at hsub
      linarith
    · simp only [hμν, ↓reduceIte]
      have hpos64 : 0 < 64 * C.wilsonPlaq 1 := by positivity
      rw [abs_div, abs_of_pos hpos64]
      have hnum : |∑ ε : Fin 4 → Bool, ∑ α : Fin 4,
            curvBilinear C.wilsonPlaq (orientedCornerPlaq U x ε μ α)
              (orientedCornerPlaq U x ε ν α)| ≤ 128 * C.wilsonPlaq 1 := by
        calc |∑ ε : Fin 4 → Bool, ∑ α : Fin 4,
              curvBilinear C.wilsonPlaq (orientedCornerPlaq U x ε μ α)
                (orientedCornerPlaq U x ε ν α)|
            ≤ ∑ ε : Fin 4 → Bool, ∑ α : Fin 4,
                |curvBilinear C.wilsonPlaq (orientedCornerPlaq U x ε μ α)
                  (orientedCornerPlaq U x ε ν α)| :=
              (Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
          _ ≤ ∑ _ε : Fin 4 → Bool, ∑ _α : Fin 4, (2 * C.wilsonPlaq 1) :=
              Finset.sum_le_sum fun ε _ ↦ Finset.sum_le_sum fun α _ ↦
                abs_curvBilinear_le C.wilsonPlaq habs_s _ _
          _ = 128 * C.wilsonPlaq 1 := by
              have hc16 : Fintype.card (Fin 4 → Bool) = 16 := by decide
              simp only [Finset.sum_const, Finset.card_univ, hc16, Fintype.card_fin]
              ring
      rw [div_le_iff₀ hpos64]
      linarith
  have hcurv : ∀ i j k l : Fin 4, |latticeCurvQuadRaw R_u i j k l x U| ≤ 4 * (d_u : ℝ) ^ 2 := by
    intro i j k l
    unfold latticeCurvQuadRaw
    rw [abs_neg]
    set A := R_u.ρ (orientedPlaqHolonomy4D U x i j) - R_u.ρ (orientedPlaqHolonomy4D U x j i)
    set B := R_u.ρ (orientedPlaqHolonomy4D U x k l) - R_u.ρ (orientedPlaqHolonomy4D U x l k)
    have hA : ∀ p r : Fin d_u, ‖A p r‖ ≤ 2 := fun p r ↦ by
      dsimp only [A, Matrix.sub_apply]
      have h1 := (norm_unitary_entry_and_char_le R_u (orientedPlaqHolonomy4D U x i j)).1 p r
      have h2 := (norm_unitary_entry_and_char_le R_u (orientedPlaqHolonomy4D U x j i)).1 p r
      exact (norm_sub_le _ _).trans (by linarith)
    have hB : ∀ r p : Fin d_u, ‖B r p‖ ≤ 2 := fun r p ↦ by
      dsimp only [B, Matrix.sub_apply]
      have h1 := (norm_unitary_entry_and_char_le R_u (orientedPlaqHolonomy4D U x k l)).1 r p
      have h2 := (norm_unitary_entry_and_char_le R_u (orientedPlaqHolonomy4D U x l k)).1 r p
      exact (norm_sub_le _ _).trans (by linarith)
    calc |((A * B).trace).re|
        ≤ ‖(A * B).trace‖ := Complex.abs_re_le_norm _
      _ = ‖∑ p : Fin d_u, ∑ r : Fin d_u, A p r * B r p‖ := by
          unfold Matrix.trace Matrix.diag
          simp only [Matrix.mul_apply]
      _ ≤ ∑ p : Fin d_u, ∑ r : Fin d_u, ‖A p r * B r p‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)
      _ ≤ ∑ _p : Fin d_u, ∑ _r : Fin d_u, (4 : ℝ) := by
          refine Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun r _ ↦ ?_
          rw [norm_mul]
          exact (mul_le_mul (hA p r) (hB r p) (norm_nonneg _) zero_le_two).trans_eq (by norm_num)
      _ = 4 * (d_u : ℝ) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hplaq_mon : ∀ w : DisplacedPlaqMonomial4D,
      |displacedPlaqMonomial C.wilsonPlaq w x U| ≤ (C.wilsonPlaq 1) ^ w.length := by
    intro w
    unfold displacedPlaqMonomial
    have hlen : (w.map fun item ↦
        C.wilsonPlaq (orientedPlaqHolonomy4D U (x + idxSite N item.1) item.2.1 item.2.2)).length =
        w.length := by simp
    rw [← hlen]
    refine list_prod_abs_le_pow hs1.le ?_
    rintro y hy
    rcases List.mem_map.mp hy with ⟨item, _, rfl⟩
    exact habs_s _
  have htrace_obs : ∀ (δ : Fin 4 → ℤ) (steps : List (Fin 4 × Bool)) (useIm : Bool),
      |closedLoopTraceObs R_u δ steps useIm x U| ≤ (d_u : ℝ) := by
    intro δ steps useIm
    unfold closedLoopTraceObs
    by_cases hdisp : netLoopDisp4D steps = 0
    · simp only [hdisp, ↓reduceIte]
      have hch := (norm_unitary_entry_and_char_le R_u
        (pathHolonomy4D U (x + idxSite N δ) steps)).2
      cases useIm
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact (Complex.abs_re_le_norm _).trans hch
      · simp only [↓reduceIte]
        exact (Complex.abs_im_le_norm _).trans hch
    · simp only [hdisp, ↓reduceIte, abs_zero]
      exact Nat.cast_nonneg d_u
  have hloop_mon : ∀ p : ClosedLoopPoly4D,
      |closedLoopMonomial R_u p x U| ≤ (d_u : ℝ) ^ p.length := by
    intro p
    unfold closedLoopMonomial
    have hlen : (p.map fun item ↦
        closedLoopTraceObs R_u item.1 item.2.1 item.2.2 x U).length = p.length := by simp
    rw [← hlen]
    refine list_prod_abs_le_pow (Nat.cast_nonneg d_u) ?_
    rintro y hy
    rcases List.mem_map.mp hy with ⟨item, _, rfl⟩
    exact htrace_obs item.1 item.2.1 item.2.2
  exact ⟨hdual, hstress, hcurv, hplaq_mon, htrace_obs, hloop_mon⟩

/-- Configuration-free and torus-volume-free scalar envelope bounding `latticeChannelObs4D` under
    `riemLoopCenteredRenormTower4D` at every channel `α : FullChannelIdx4D` and level `m : ℕ`. -/
def towerRawEnvelope (s₁ d_L d_aux c_R a_m : ℝ) (base : CurvatureRenormTower4D) :
    FullChannelIdx4D → ℕ → ℝ
  | Sum.inl .scalar0pp, _ => 2 * c_R⁻¹ * a_m⁻¹ ^ 4
  | Sum.inl .pseudoscalar0mp, m => |base.Z_0mp m|
  | Sum.inl (.stress2pp μ ν), m =>
      8 * (if μ = ν then |base.Z_2pp_diag m| else |base.Z_2pp_off m|) +
        (if μ = ν then (1 / 2 : ℝ) * |base.Z_trace_mix m| * c_R⁻¹ * a_m⁻¹ ^ 4 else 0)
  | Sum.inl (.curvQuad i j k l), m =>
      8 * d_L ^ 2 *
        (|(riemSymRenormTower4D base).Z_curvQuad i j k l m| +
          ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d' : Fin 4,
            |(riemSymRenormTower4D base).curvQuadMix i j k l m a b c d'|)
  | Sum.inr (Sum.inl w), m =>
      2 * |base.Z_poly w m| *
        (s₁ ^ w.length + ((base.polyMix w m).map fun q ↦ |q.1| * s₁ ^ q.2.length).sum)
  | Sum.inr (Sum.inr (Sum.inl p)), m =>
      2 * |base.Z_loopPoly p m| *
        (d_L ^ p.length + ((base.loopPolyMix p m).map fun q ↦ |q.1| * d_L ^ q.2.length).sum)
  | Sum.inr (Sum.inr (Sum.inr p)), m =>
      2 * |base.Z_auxLoop p m| *
        (d_aux ^ p.length + ((base.auxLoopMix p m).map fun q ↦ |q.1| * d_aux ^ q.2.length).sum)

private lemma list_weighted_abs_le {α : Type*} (mix : List (ℝ × α))
    (f : α → ℝ) (B : α → ℝ) (hf : ∀ x : α, |f x| ≤ B x) :
    |(mix.map fun q ↦ q.1 * f q.2).sum| ≤ (mix.map fun q ↦ |q.1| * B q.2).sum := by
  induction mix with
  | nil => simp
  | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons]
      refine (abs_add_le _ _).trans (add_le_add ?_ ih)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hf hd.2) (abs_nonneg hd.1)

private lemma list_nonneg_sum {α : Type*} (mix : List (ℝ × α))
    (B : α → ℝ) (hB : ∀ x : α, 0 ≤ B x) :
    0 ≤ (mix.map fun q ↦ |q.1| * B q.2).sum := by
  induction mix with
  | nil => simp
  | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons]
      exact add_nonneg (mul_nonneg (abs_nonneg hd.1) (hB hd.2)) ih

/-- **`BCOW3a-3` (`siteZeroSupNorm_idcRawField_le_towerRawEnvelope` — zero open hypotheses):**
    Bounds `siteZeroSupNorm (idcRawField ... (riemLoopCenteredRenormTower4D ... base) p_uv α m)`
    for **every** `α : FullChannelIdx4D` and **every** `m : ℕ` explicitly by
    `a_m ^ (p_uv α) * towerRawEnvelope ...`, eliminating all dependence on link configurations
    `U : Link4D (cube4 M_m) → G`, torus volume `M_m^4`, and bare coupling `β_m`. -/
theorem siteZeroSupNorm_idcRawField_le_towerRawEnvelope
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d_F : ℕ}
    (F_faith : FaithfulGaugeCarrier G d_F) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ)
    (base : CurvatureRenormTower4D) (p_uv : FullChannelIdx4D → ℕ)
    (α : FullChannelIdx4D) (m : ℕ) :
    have : NeZero (twoLoopTorusSide M₁ K m) :=
      ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
    have : ∀ r : ℕ, NeZero (twoLoopTorusSide M₁ K r) := fun r ↦
      ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K r).ne'⟩
    let base_rl := riemLoopCenteredRenormTower4D L.carrier F_faith.rep
      (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ) base
    let a_m := twoLoopSpacing ℓ_conf M₁ m
    siteZeroSupNorm (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base_rl p_uv α m) ≤
      a_m ^ (p_uv α) *
        towerRawEnvelope (L.carrier.wilsonPlaq 1) (L.repDim : ℝ) (d_F : ℝ)
          (killingRatio L) a_m base α m := by
  have hM₁ : 0 < M₁ := NeZero.pos M₁
  have hN : ∀ r : ℕ, NeZero (twoLoopTorusSide M₁ K r) := fun r ↦
    ⟨(twoLoopTorusSide_pos hM₁ K r).ne'⟩
  have : NeZero (twoLoopTorusSide M₁ K m) := hN m
  intro _ _ base_rl a_m
  have ha_pos : 0 < a_m := (twoLoopSpacing_properties hℓ hM₁).1 m
  have hcR_pos : 0 < killingRatio L := killingRatio_pos L
  have hs1_pos : 0 < L.carrier.wilsonPlaq 1 := Aperanton.Peristrophe.wilsonPlaq_one_pos L.carrier
  have habs_s : ∀ u : G, |L.carrier.wilsonPlaq u| ≤ L.carrier.wilsonPlaq 1 :=
    Aperanton.Peristrophe.abs_wilsonPlaq_le L.carrier
  have hcont0 := (idcRawField_laws L F_faith ℓ_conf M₁ β_cross δβ K base_rl p_uv α m).1 0
  rw [← (siteZeroSupNorm_laws _ hcont0).2.2]
  intro U
  let φ_0pp := fun j : ℕ ↦ rescaledCubeField L.carrier
    (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) j)
    (twoLoopBetaSchedule G L β_cross δβ j) (cube4 (twoLoopTorusSide M₁ K j))
  have hrl_fix : mcMixCenteredRenormTower4D L.carrier (twoLoopTorusSide M₁ K)
      (twoLoopBetaSchedule G L β_cross δβ) base_rl = base_rl := rfl
  have hφ_abs : ∀ W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G,
      |φ_0pp m 0 W| ≤ 2 * (killingRatio L)⁻¹ * a_m⁻¹ ^ 4 := by
    intro W
    have hp_le : ∀ W' : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G,
        |plaqCubeCellField L.carrier.wilsonPlaq 0 W'| ≤ 1 :=
      fun W' ↦ abs_plaqCubeCellField_le L.carrier.wilsonPlaq habs_s hs1_pos 0 W'
    have hm_le : |fieldMean L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
        (cube4 (twoLoopTorusSide M₁ K m)) (plaqCubeCellField L.carrier.wilsonPlaq)| ≤ 1 :=
      WilsonTimeSymmetries4D.abs_ymExpect4D_le G L.carrier.continuous_wilsonPlaq _ _
        (continuous_plaqCubeCellField L.carrier.continuous_wilsonPlaq 0) hp_le
    dsimp only [φ_0pp, rescaledCubeField, aff, canonicalCubeScale]
    rw [abs_mul]
    have hsc_pos : 0 < (killingRatio L)⁻¹ * a_m⁻¹ ^ 4 := by positivity
    change |(killingRatio L)⁻¹ * a_m⁻¹ ^ 4| * _ ≤ _
    rw [abs_of_pos hsc_pos]
    have hdiff : |plaqCubeCellField L.carrier.wilsonPlaq 0 W -
        fieldMean L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
          (cube4 (twoLoopTorusSide M₁ K m)) (plaqCubeCellField L.carrier.wilsonPlaq)| ≤ 2 :=
      (abs_sub _ _).trans (by linarith [hp_le W])
    calc ((killingRatio L)⁻¹ * a_m⁻¹ ^ 4) * _
        ≤ ((killingRatio L)⁻¹ * a_m⁻¹ ^ 4) * 2 :=
          mul_le_mul_of_nonneg_left hdiff hsc_pos.le
      _ = 2 * (killingRatio L)⁻¹ * a_m⁻¹ ^ 4 := by ring
  have henv_nn : 0 ≤ towerRawEnvelope (L.carrier.wilsonPlaq 1) (L.repDim : ℝ) (d_F : ℝ)
      (killingRatio L) a_m base α m := by
    rcases α with t | (w | (p | p))
    · cases t with
      | scalar0pp => unfold towerRawEnvelope; positivity
      | pseudoscalar0mp => unfold towerRawEnvelope; exact abs_nonneg _
      | stress2pp μ ν =>
          unfold towerRawEnvelope
          refine add_nonneg (mul_nonneg (by norm_num) ?_) ?_
          · split_ifs <;> exact abs_nonneg _
          · split_ifs
            · positivity
            · exact le_rfl
      | curvQuad i j k l =>
          unfold towerRawEnvelope
          refine mul_nonneg (by positivity) (add_nonneg (abs_nonneg _) ?_)
          exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    · unfold towerRawEnvelope
      exact mul_nonneg (mul_nonneg zero_le_two (abs_nonneg _))
        (add_nonneg (pow_nonneg hs1_pos.le _)
          (list_nonneg_sum _ _ fun _ ↦ pow_nonneg hs1_pos.le _))
    · unfold towerRawEnvelope
      exact mul_nonneg (mul_nonneg zero_le_two (abs_nonneg _))
        (add_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
          (list_nonneg_sum _ _ fun _ ↦ pow_nonneg (Nat.cast_nonneg _) _))
    · unfold towerRawEnvelope
      exact mul_nonneg (mul_nonneg zero_le_two (abs_nonneg _))
        (add_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
          (list_nonneg_sum _ _ fun _ ↦ pow_nonneg (Nat.cast_nonneg _) _))
  unfold idcRawField
  by_cases hsw : idcSwitchLevel base_rl α ≤ m
  · rw [ite_eq_left hsw, hrl_fix, abs_mul, abs_of_pos (pow_pos ha_pos (p_uv α))]
    refine mul_le_mul_of_nonneg_left ?_ (pow_pos ha_pos (p_uv α)).le
    change |latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K) φ_0pp base_rl
      α m 0 U| ≤ _
    have hraw_L := raw_observables_uniform_sup_bounds L.carrier L.carrier.rep
      (0 : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
    have hraw_F := raw_observables_uniform_sup_bounds L.carrier F_faith.rep
      (0 : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
    have hlaws_obs :=
      latticeChannelObs4D_laws L.carrier F_faith.rep (twoLoopTorusSide M₁ K) φ_0pp
        (fun _ ↦ 1)
        (fun k x g W ↦ by
          dsimp only [φ_0pp, rescaledCubeField, aff]; rw [plaqCubeCellField_gauge_inv L.carrier])
        (fun k ↦ cov_aff _ _ (plaqCubeCellField_shift L.carrier.wilsonPlaq))
        (fun k x W V hWV ↦ by
          dsimp only [φ_0pp, rescaledCubeField, aff]
          rw [plaqCubeCellField_local L.carrier.wilsonPlaq x W V hWV])
        (fun k x ↦ (rescaledCubeField_cont_and_mean_zero L.carrier _ _ _ x).1)
    rcases α with t | (w | (p | p))
    · cases t with
      | scalar0pp =>
          dsimp only [latticeChannelObs4D, towerRawEnvelope]
          exact hφ_abs U
      | pseudoscalar0mp =>
          dsimp only [latticeChannelObs4D, towerRawEnvelope, base_rl,
            riemLoopCenteredRenormTower4D, mcLoopCenteredRenormTower4D,
            mcMixCenteredRenormTower4D, mcFullyCenteredRenormTower4D, riemSymRenormTower4D]
          rw [abs_mul]
          exact (mul_le_mul_of_nonneg_left (hraw_L U).1 (abs_nonneg _)).trans_eq (mul_one _)
      | stress2pp μ ν =>
          dsimp only [latticeChannelObs4D, towerRawEnvelope, base_rl,
            riemLoopCenteredRenormTower4D, mcLoopCenteredRenormTower4D,
            mcMixCenteredRenormTower4D, mcFullyCenteredRenormTower4D, riemSymRenormTower4D]
          by_cases hμν : μ = ν
          · subst hμν
            simp only [↓reduceIte, sub_zero]
            refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [abs_mul, abs_plaqStressTensorFieldCov, mul_comm 8 |base.Z_2pp_diag m|]
              exact mul_le_mul_of_nonneg_left ((hraw_L U).2.1 μ μ) (abs_nonneg _)
            · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
              calc (1 / 4 : ℝ) * (|base.Z_trace_mix m| * |φ_0pp m 0 U|)
                  ≤ (1 / 4 : ℝ) *
                      (|base.Z_trace_mix m| * (2 * (killingRatio L)⁻¹ * a_m⁻¹ ^ 4)) :=
                    mul_le_mul_of_nonneg_left
                      (mul_le_mul_of_nonneg_left (hφ_abs U) (abs_nonneg _)) (by norm_num)
                _ = (1 / 2 : ℝ) * |base.Z_trace_mix m| * (killingRatio L)⁻¹ * a_m⁻¹ ^ 4 := by
                    ring
          · simp only [hμν, ↓reduceIte, add_zero]
            rw [abs_mul, abs_plaqStressTensorFieldCov, mul_comm 8 |base.Z_2pp_off m|]
            exact mul_le_mul_of_nonneg_left ((hraw_L U).2.1 μ ν) (abs_nonneg _)
      | curvQuad i j k l =>
          dsimp only [towerRawEnvelope]
          let Z_s := (riemSymRenormTower4D base).Z_curvQuad
          let M_s := (riemSymRenormTower4D base).curvQuadMix
          let β_m := twoLoopBetaSchedule G L β_cross δβ m
          let M_m := twoLoopTorusSide M₁ K m
          have hcq_cont : ∀ a b c d' : Fin 4,
              Continuous (latticeCurvQuadRaw L.carrier.rep a b c d' (0 : Site4D (cube4 M_m))) := by
            intro a b c d'
            let unit_T : CurvatureRenormTower4D :=
              { base with
                Z_curvQuad := fun _ _ _ _ _ ↦ 1
                hZ_curvQuad_pos := fun _ _ _ _ _ ↦ one_pos
                curvQuadMix := fun _ _ _ _ _ _ _ _ _ ↦ 0
                c_curvQuad_trace := fun _ _ _ _ _ ↦ 0
                c_curvQuad_sub := fun _ _ _ _ _ ↦ 0 }
            have hc_u := (hlaws_obs unit_T (embedTag4D (.curvQuad a b c d')) m).2.2.2 0
            have hfn : latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K) φ_0pp
                unit_T (embedTag4D (.curvQuad a b c d')) m 0 =
                latticeCurvQuadRaw L.carrier.rep a b c d' 0 := by
              funext W; simp [latticeChannelObs4D, embedTag4D, unit_T]
            rwa [hfn] at hc_u
          have hcq_diff : ∀ a b c d' : Fin 4,
              |latticeCurvQuadRaw L.carrier.rep a b c d' 0 U -
                fieldMean L.carrier.wilsonPlaq β_m (cube4 M_m)
                  (latticeCurvQuadRaw L.carrier.rep a b c d')| ≤
                8 * (L.repDim : ℝ) ^ 2 := by
            intro a b c d'
            have h1 := (hraw_L U).2.2.1 a b c d'
            have h2 : |fieldMean L.carrier.wilsonPlaq β_m (cube4 M_m)
                (latticeCurvQuadRaw L.carrier.rep a b c d')| ≤ 4 * (L.repDim : ℝ) ^ 2 :=
              WilsonTimeSymmetries4D.abs_ymExpect4D_le G L.carrier.continuous_wilsonPlaq _ _
                (hcq_cont a b c d') (fun W ↦ (hraw_L W).2.2.1 a b c d')
            linarith [abs_sub (latticeCurvQuadRaw L.carrier.rep a b c d' 0 U)
              (fieldMean L.carrier.wilsonPlaq β_m (cube4 M_m)
                (latticeCurvQuadRaw L.carrier.rep a b c d'))]
          have hobs_rew :
              latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K) φ_0pp base_rl
                (Sum.inl (.curvQuad i j k l)) m 0 U =
              Z_s i j k l m *
                (latticeCurvQuadRaw L.carrier.rep i j k l 0 U -
                  fieldMean L.carrier.wilsonPlaq β_m (cube4 M_m)
                    (latticeCurvQuadRaw L.carrier.rep i j k l)) +
              ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d' : Fin 4,
                M_s i j k l m a b c d' *
                  (latticeCurvQuadRaw L.carrier.rep a b c d' 0 U -
                    fieldMean L.carrier.wilsonPlaq β_m (cube4 M_m)
                      (latticeCurvQuadRaw L.carrier.rep a b c d')) := by
            change Z_s i j k l m * latticeCurvQuadRaw L.carrier.rep i j k l 0 U +
              (∑ a, ∑ b, ∑ c, ∑ d',
                M_s i j k l m a b c d' * latticeCurvQuadRaw L.carrier.rep a b c d' 0 U) +
              (0 : ℝ) * φ_0pp m 0 U -
              (Z_s i j k l m *
                  fieldMean L.carrier.wilsonPlaq β_m (cube4 M_m)
                    (latticeCurvQuadRaw L.carrier.rep i j k l) +
                ∑ a, ∑ b, ∑ c, ∑ d',
                  M_s i j k l m a b c d' *
                    fieldMean L.carrier.wilsonPlaq β_m (cube4 M_m)
                      (latticeCurvQuadRaw L.carrier.rep a b c d')) = _
            simp only [zero_mul, add_zero]
            have hsum_sub : ∀ (f g : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ),
                (∑ a, ∑ b, ∑ c, ∑ d', f a b c d') - (∑ a, ∑ b, ∑ c, ∑ d', g a b c d') =
                  ∑ a, ∑ b, ∑ c, ∑ d', (f a b c d' - g a b c d') := fun f g ↦ by
              simp only [← Finset.sum_sub_distrib]
            calc Z_s i j k l m * latticeCurvQuadRaw L.carrier.rep i j k l 0 U +
                  (∑ a, ∑ b, ∑ c, ∑ d',
                    M_s i j k l m a b c d' * latticeCurvQuadRaw L.carrier.rep a b c d' 0 U) -
                  (Z_s i j k l m *
                      fieldMean L.carrier.wilsonPlaq β_m (cube4 M_m)
                        (latticeCurvQuadRaw L.carrier.rep i j k l) +
                    ∑ a, ∑ b, ∑ c, ∑ d',
                      M_s i j k l m a b c d' *
                        fieldMean L.carrier.wilsonPlaq β_m (cube4 M_m)
                          (latticeCurvQuadRaw L.carrier.rep a b c d'))
                = Z_s i j k l m *
                    (latticeCurvQuadRaw L.carrier.rep i j k l 0 U -
                      fieldMean L.carrier.wilsonPlaq β_m (cube4 M_m)
                        (latticeCurvQuadRaw L.carrier.rep i j k l)) +
                  ((∑ a, ∑ b, ∑ c, ∑ d',
                      M_s i j k l m a b c d' * latticeCurvQuadRaw L.carrier.rep a b c d' 0 U) -
                    (∑ a, ∑ b, ∑ c, ∑ d',
                      M_s i j k l m a b c d' *
                        fieldMean L.carrier.wilsonPlaq β_m (cube4 M_m)
                          (latticeCurvQuadRaw L.carrier.rep a b c d'))) := by ring
              _ = _ := by
                  rw [hsum_sub]
                  congr 1
                  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
                    Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d' _ ↦ by ring
          rw [hobs_rew]
          have ht1 : |Z_s i j k l m *
              (latticeCurvQuadRaw L.carrier.rep i j k l 0 U -
                fieldMean L.carrier.wilsonPlaq β_m (cube4 M_m)
                  (latticeCurvQuadRaw L.carrier.rep i j k l))| ≤
              |Z_s i j k l m| * (8 * (L.repDim : ℝ) ^ 2) := by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hcq_diff i j k l) (abs_nonneg _)
          have ht2 : |∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d' : Fin 4,
              M_s i j k l m a b c d' *
                (latticeCurvQuadRaw L.carrier.rep a b c d' 0 U -
                  fieldMean L.carrier.wilsonPlaq β_m (cube4 M_m)
                    (latticeCurvQuadRaw L.carrier.rep a b c d'))| ≤
              (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d' : Fin 4,
                |M_s i j k l m a b c d'|) * (8 * (L.repDim : ℝ) ^ 2) := by
            rw [Finset.sum_mul]
            refine ((Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun a _ ↦ ?_))
            rw [Finset.sum_mul]
            refine ((Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun b _ ↦ ?_))
            rw [Finset.sum_mul]
            refine ((Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun c _ ↦ ?_))
            rw [Finset.sum_mul]
            refine ((Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun d' _ ↦ ?_))
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hcq_diff a b c d') (abs_nonneg _)
          calc |Z_s i j k l m * _ + ∑ a, ∑ b, ∑ c, ∑ d', M_s i j k l m a b c d' * _|
              ≤ |Z_s i j k l m| * (8 * (L.repDim : ℝ) ^ 2) +
                  (∑ a, ∑ b, ∑ c, ∑ d', |M_s i j k l m a b c d'|) *
                    (8 * (L.repDim : ℝ) ^ 2) :=
                (abs_add_le _ _).trans (add_le_add ht1 ht2)
            _ = 8 * (L.repDim : ℝ) ^ 2 *
                  (|Z_s i j k l m| + ∑ a, ∑ b, ∑ c, ∑ d', |M_s i j k l m a b c d'|) := by ring
    · unfold towerRawEnvelope
      let B_w : ℝ := (L.carrier.wilsonPlaq 1) ^ w.length +
        ((base.polyMix w m).map fun q ↦ |q.1| * (L.carrier.wilsonPlaq 1) ^ q.2.length).sum
      have hcombo_le : ∀ W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G,
          |displacedPlaqCombo L.carrier.wilsonPlaq w (base.polyMix w m) 0 W| ≤ B_w := by
        intro W
        unfold displacedPlaqCombo
        exact (abs_add_le _ _).trans (add_le_add ((hraw_L W).2.2.2.1 w)
          (list_weighted_abs_le (base.polyMix w m) _ _ fun v ↦ (hraw_L W).2.2.2.1 v))
      have hcombo_cont : Continuous
          (displacedPlaqCombo L.carrier.wilsonPlaq w (base.polyMix w m)
            (0 : Site4D (cube4 (twoLoopTorusSide M₁ K m)))) := by
        let unit_T : CurvatureRenormTower4D :=
          { base with
            Z_poly := fun _ _ ↦ 1
            hZ_poly_pos := fun _ _ ↦ one_pos
            c_poly := fun _ _ ↦ 0 }
        have hu := (hlaws_obs unit_T (embedPoly4D w) m).2.2.2 0
        change Continuous (fun W ↦ (1 : ℝ) *
          (displacedPlaqCombo L.carrier.wilsonPlaq w (base.polyMix w m) 0 W - 0)) at hu
        simpa only [one_mul, sub_zero] using hu
      have hm_le : |fieldMean L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
          (cube4 (twoLoopTorusSide M₁ K m))
          (displacedPlaqCombo L.carrier.wilsonPlaq w (base.polyMix w m))| ≤ B_w :=
        WilsonTimeSymmetries4D.abs_ymExpect4D_le G L.carrier.continuous_wilsonPlaq _ _
          hcombo_cont hcombo_le
      change |base.Z_poly w m *
        (displacedPlaqCombo L.carrier.wilsonPlaq w (base.polyMix w m) 0 U -
          fieldMean L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
            (cube4 (twoLoopTorusSide M₁ K m))
            (displacedPlaqCombo L.carrier.wilsonPlaq w (base.polyMix w m)))| ≤
        2 * |base.Z_poly w m| * B_w
      rw [abs_mul]
      calc |base.Z_poly w m| * _
          ≤ |base.Z_poly w m| * (2 * B_w) :=
            mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith [hcombo_le U]))
              (abs_nonneg _)
        _ = 2 * |base.Z_poly w m| * B_w := by ring
    · unfold towerRawEnvelope
      let B_p : ℝ := (L.repDim : ℝ) ^ p.length +
        ((base.loopPolyMix p m).map fun q ↦ |q.1| * (L.repDim : ℝ) ^ q.2.length).sum
      have hcombo_le : ∀ W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G,
          |closedLoopPolyCombo L.carrier.rep p (base.loopPolyMix p m) 0 W| ≤ B_p := by
        intro W
        unfold closedLoopPolyCombo
        exact (abs_add_le _ _).trans (add_le_add ((hraw_L W).2.2.2.2.2 p)
          (list_weighted_abs_le (base.loopPolyMix p m) _ _ fun v ↦ (hraw_L W).2.2.2.2.2 v))
      have hcombo_cont : Continuous
          (closedLoopPolyCombo L.carrier.rep p (base.loopPolyMix p m)
            (0 : Site4D (cube4 (twoLoopTorusSide M₁ K m)))) := by
        let unit_T : CurvatureRenormTower4D :=
          { base with
            Z_loopPoly := fun _ _ ↦ 1
            hZ_loopPoly_pos := fun _ _ ↦ one_pos
            c_loopPoly := fun _ _ ↦ 0 }
        have hu := (hlaws_obs unit_T (embedLoopPoly4D p) m).2.2.2 0
        change Continuous (fun W ↦ (1 : ℝ) *
          (closedLoopPolyCombo L.carrier.rep p (base.loopPolyMix p m) 0 W - 0)) at hu
        simpa only [one_mul, sub_zero] using hu
      have hm_le : |fieldMean L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
          (cube4 (twoLoopTorusSide M₁ K m))
          (closedLoopPolyCombo L.carrier.rep p (base.loopPolyMix p m))| ≤ B_p :=
        WilsonTimeSymmetries4D.abs_ymExpect4D_le G L.carrier.continuous_wilsonPlaq _ _
          hcombo_cont hcombo_le
      change |base.Z_loopPoly p m *
        (closedLoopPolyCombo L.carrier.rep p (base.loopPolyMix p m) 0 U -
          fieldMean L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
            (cube4 (twoLoopTorusSide M₁ K m))
            (closedLoopPolyCombo L.carrier.rep p (base.loopPolyMix p m)))| ≤
        2 * |base.Z_loopPoly p m| * B_p
      rw [abs_mul]
      calc |base.Z_loopPoly p m| * _
          ≤ |base.Z_loopPoly p m| * (2 * B_p) :=
            mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith [hcombo_le U]))
              (abs_nonneg _)
        _ = 2 * |base.Z_loopPoly p m| * B_p := by ring
    · unfold towerRawEnvelope
      let B_p : ℝ := (d_F : ℝ) ^ p.length +
        ((base.auxLoopMix p m).map fun q ↦ |q.1| * (d_F : ℝ) ^ q.2.length).sum
      have hcombo_le : ∀ W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G,
          |closedLoopPolyCombo F_faith.rep p (base.auxLoopMix p m) 0 W| ≤ B_p := by
        intro W
        unfold closedLoopPolyCombo
        exact (abs_add_le _ _).trans (add_le_add ((hraw_F W).2.2.2.2.2 p)
          (list_weighted_abs_le (base.auxLoopMix p m) _ _ fun v ↦ (hraw_F W).2.2.2.2.2 v))
      have hcombo_cont : Continuous
          (closedLoopPolyCombo F_faith.rep p (base.auxLoopMix p m)
            (0 : Site4D (cube4 (twoLoopTorusSide M₁ K m)))) := by
        let unit_T : CurvatureRenormTower4D :=
          { base with
            Z_auxLoop := fun _ _ ↦ 1
            hZ_auxLoop_pos := fun _ _ ↦ one_pos
            c_auxLoop := fun _ _ ↦ 0 }
        have hu := (hlaws_obs unit_T (embedAuxLoopPoly4D p) m).2.2.2 0
        change Continuous (fun W ↦ (1 : ℝ) *
          (closedLoopPolyCombo F_faith.rep p (base.auxLoopMix p m) 0 W - 0)) at hu
        simpa only [one_mul, sub_zero] using hu
      have hm_le : |fieldMean L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
          (cube4 (twoLoopTorusSide M₁ K m))
          (closedLoopPolyCombo F_faith.rep p (base.auxLoopMix p m))| ≤ B_p :=
        WilsonTimeSymmetries4D.abs_ymExpect4D_le G L.carrier.continuous_wilsonPlaq _ _
          hcombo_cont hcombo_le
      change |base.Z_auxLoop p m *
        (closedLoopPolyCombo F_faith.rep p (base.auxLoopMix p m) 0 U -
          fieldMean L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
            (cube4 (twoLoopTorusSide M₁ K m))
            (closedLoopPolyCombo F_faith.rep p (base.auxLoopMix p m)))| ≤
        2 * |base.Z_auxLoop p m| * B_p
      rw [abs_mul]
      calc |base.Z_auxLoop p m| * _
          ≤ |base.Z_auxLoop p m| * (2 * B_p) :=
            mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith [hcombo_le U]))
              (abs_nonneg _)
        _ = 2 * |base.Z_auxLoop p m| * B_p := by ring
  · rw [ite_eq_right hsw, abs_zero]
    exact mul_nonneg (pow_pos ha_pos (p_uv α)).le henv_nn

/-- Pure numerical renormalization weight of `base : CurvatureRenormTower4D` at `(α, m)`. -/
def towerCoeffNorm (s₁ d_L d_aux : ℝ) (base : CurvatureRenormTower4D) :
    FullChannelIdx4D → ℕ → ℝ
  | Sum.inl .scalar0pp, _ => 1
  | Sum.inl .pseudoscalar0mp, m => |base.Z_0mp m|
  | Sum.inl (.stress2pp μ ν), m =>
      if μ = ν then |base.Z_2pp_diag m| + |base.Z_trace_mix m| else |base.Z_2pp_off m|
  | Sum.inl (.curvQuad i j k l), m =>
      |(riemSymRenormTower4D base).Z_curvQuad i j k l m| +
        ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d' : Fin 4,
          |(riemSymRenormTower4D base).curvQuadMix i j k l m a b c d'|
  | Sum.inr (Sum.inl w), m =>
      |base.Z_poly w m| *
        (s₁ ^ w.length + ((base.polyMix w m).map fun q ↦ |q.1| * s₁ ^ q.2.length).sum)
  | Sum.inr (Sum.inr (Sum.inl p)), m =>
      |base.Z_loopPoly p m| *
        (d_L ^ p.length + ((base.loopPolyMix p m).map fun q ↦ |q.1| * d_L ^ q.2.length).sum)
  | Sum.inr (Sum.inr (Sum.inr p)), m =>
      |base.Z_auxLoop p m| *
        (d_aux ^ p.length + ((base.auxLoopMix p m).map fun q ↦ |q.1| * d_aux ^ q.2.length).sum)

/-- Polynomial inverse-spacing growth predicate on the scalar renormalization weights of `base`. -/
def IsPolyRenormTower4D (s₁ d_L d_aux ℓ_conf : ℝ) (M₁ : ℕ) (base : CurvatureRenormTower4D) :
    Prop :=
  ∀ α : FullChannelIdx4D, α ≠ embedTag4D .scalar0pp →
    ∃ (C_Z : ℝ) (d_Z : ℕ), ∀ᶠ m : ℕ in atTop,
      towerCoeffNorm s₁ d_L d_aux base α m ≤
        C_Z * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ d_Z

/-- **`BCOW3b` (`idc_nonScalar_hB_sub_of_loopSup`):**
    1. Under `IsPolyRenormTower4D`, `#11 hB_sub` (`siteZeroSupNorm (ψ_sc α m) ≤ exp(c / a_m)`
       eventually for every `c > 0`) holds across **all** channels `α : FullChannelIdx4D`;
    2. Moreover, for any non-scalar channel outside diagonal `.stress2pp μ μ` whose `p_uv α`
       dominates `d_Z`, `siteZeroSupNorm (ψ_sc α m)` is bounded by an `m`-independent `O(1)`
       constant eventually. -/
theorem idc_nonScalar_hB_sub_of_loopSup
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d_F : ℕ}
    (F_faith : FaithfulGaugeCarrier G d_F) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ)
    (base : CurvatureRenormTower4D) (p_uv : FullChannelIdx4D → ℕ)
    (hpoly : IsPolyRenormTower4D (L.carrier.wilsonPlaq 1) (L.repDim : ℝ) (d_F : ℝ)
      ℓ_conf M₁ base) :
    have : ∀ r : ℕ, NeZero (twoLoopTorusSide M₁ K r) := fun r ↦
      ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K r).ne'⟩
    let base_rl := riemLoopCenteredRenormTower4D L.carrier F_faith.rep
      (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ) base
    ∀ (α : FullChannelIdx4D) {c : ℝ}, 0 < c →
      ∀ᶠ m : ℕ in atTop,
        siteZeroSupNorm (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base_rl p_uv α m) ≤
          Real.exp (c / twoLoopSpacing ℓ_conf M₁ m) := by
  have hM₁ : 0 < M₁ := NeZero.pos M₁
  have : ∀ r : ℕ, NeZero (twoLoopTorusSide M₁ K r) := fun r ↦
    ⟨(twoLoopTorusSide_pos hM₁ K r).ne'⟩
  intro _ base_rl α c hc
  by_cases hsc : α = embedTag4D .scalar0pp
  · subst hsc
    exact idcRawField_scalar0pp_subExp_unconditional L F_faith hℓ M₁ β_cross δβ K base_rl p_uv hc
  · obtain ⟨C_Z, d_Z, hev_Z⟩ := hpoly α hsc
    have hsp := twoLoopSpacing_properties hℓ hM₁
    have hcR_pos : 0 < killingRatio L := killingRatio_pos L
    have hs1_pos : 0 < L.carrier.wilsonPlaq 1 := Aperanton.Peristrophe.wilsonPlaq_one_pos L.carrier
    have hev_a1 : ∀ᶠ m : ℕ in atTop, twoLoopSpacing ℓ_conf M₁ m ≤ 1 :=
      hsp.2.2.2.eventually (Iic_mem_nhds zero_lt_one)
    let C_struct : ℝ := max 8 (max ((killingRatio L)⁻¹) (8 * (L.repDim : ℝ) ^ 2))
    let C_tot : ℝ := 2 * C_struct * max C_Z 0
    have hev_exp := const_mul_inv_twoLoopSpacing_pow_le_exp_div_eventually hℓ (M₁ := M₁)
      C_tot (d_Z + 4) hc
    filter_upwards [hev_Z, hev_a1, hev_exp] with m hm_Z hm_a1 hm_exp
    set a_m := twoLoopSpacing ℓ_conf M₁ m
    have ha_pos : 0 < a_m := hsp.1 m
    have hsup_le := siteZeroSupNorm_idcRawField_le_towerRawEnvelope L F_faith hℓ M₁ β_cross δβ K
      base p_uv α m
    have hapow_le1 : a_m ^ (p_uv α) ≤ 1 := pow_le_one₀ ha_pos.le hm_a1
    have ha_inv_ge1 : (1 : ℝ) ≤ a_m⁻¹ := (one_le_inv₀ ha_pos).mpr hm_a1
    have ha4_ge1 : (1 : ℝ) ≤ a_m⁻¹ ^ 4 := one_le_pow₀ ha_inv_ge1
    have hcoeff_nn : 0 ≤ towerCoeffNorm (L.carrier.wilsonPlaq 1) (L.repDim : ℝ) (d_F : ℝ)
        base α m := by
      rcases α with t | (w | (p | p))
      · cases t with
        | scalar0pp => exact zero_le_one
        | pseudoscalar0mp => unfold towerCoeffNorm; exact abs_nonneg _
        | stress2pp μ ν =>
            dsimp only [towerCoeffNorm]
            split_ifs
            · exact add_nonneg (abs_nonneg _) (abs_nonneg _)
            · exact abs_nonneg _
        | curvQuad i j k l =>
            unfold towerCoeffNorm
            exact add_nonneg (abs_nonneg _)
              (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
                Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      · unfold towerCoeffNorm
        exact mul_nonneg (abs_nonneg _)
          (add_nonneg (pow_nonneg hs1_pos.le _)
            (list_nonneg_sum _ _ fun _ ↦ pow_nonneg hs1_pos.le _))
      · unfold towerCoeffNorm
        exact mul_nonneg (abs_nonneg _)
          (add_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
            (list_nonneg_sum _ _ fun _ ↦ pow_nonneg (Nat.cast_nonneg _) _))
      · unfold towerCoeffNorm
        exact mul_nonneg (abs_nonneg _)
          (add_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
            (list_nonneg_sum _ _ fun _ ↦ pow_nonneg (Nat.cast_nonneg _) _))
    have henv_le : towerRawEnvelope (L.carrier.wilsonPlaq 1) (L.repDim : ℝ) (d_F : ℝ)
          (killingRatio L) a_m base α m ≤
        2 * C_struct * a_m⁻¹ ^ 4 *
          towerCoeffNorm (L.carrier.wilsonPlaq 1) (L.repDim : ℝ) (d_F : ℝ) base α m := by
      have h8 : (8 : ℝ) ≤ C_struct := le_max_left _ _
      have hcR_le : (killingRatio L)⁻¹ ≤ C_struct :=
        (le_max_left _ _).trans (le_max_right _ _)
      have h8d_le : 8 * (L.repDim : ℝ) ^ 2 ≤ C_struct :=
        (le_max_right _ _).trans (le_max_right _ _)
      have hCs_nn : 0 ≤ C_struct := by linarith
      rcases α with t | (w | (p | p))
      · cases t with
        | scalar0pp => exact absurd rfl hsc
        | pseudoscalar0mp =>
            unfold towerRawEnvelope towerCoeffNorm
            have h1 : (1 : ℝ) ≤ 2 * C_struct * a_m⁻¹ ^ 4 := by nlinarith [ha4_ge1]
            calc |base.Z_0mp m| = 1 * |base.Z_0mp m| := (one_mul _).symm
              _ ≤ (2 * C_struct * a_m⁻¹ ^ 4) * |base.Z_0mp m| :=
                  mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
        | stress2pp μ ν =>
            unfold towerRawEnvelope towerCoeffNorm
            by_cases hμν : μ = ν
            · simp only [hμν, ↓reduceIte]
              have ht1 : 8 * |base.Z_2pp_diag m| ≤
                  (2 * C_struct * a_m⁻¹ ^ 4) * |base.Z_2pp_diag m| := by
                refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
                nlinarith [ha4_ge1]
              have ht2 : (1 / 2 : ℝ) * |base.Z_trace_mix m| * (killingRatio L)⁻¹ * a_m⁻¹ ^ 4 ≤
                  (2 * C_struct * a_m⁻¹ ^ 4) * |base.Z_trace_mix m| := by
                have hc_prod : (1 / 2 : ℝ) * (killingRatio L)⁻¹ ≤ 2 * C_struct := by linarith
                calc (1 / 2 : ℝ) * |base.Z_trace_mix m| * (killingRatio L)⁻¹ * a_m⁻¹ ^ 4
                    = ((1 / 2 : ℝ) * (killingRatio L)⁻¹) * (a_m⁻¹ ^ 4 * |base.Z_trace_mix m|) := by
                        ring
                  _ ≤ (2 * C_struct) * (a_m⁻¹ ^ 4 * |base.Z_trace_mix m|) :=
                      mul_le_mul_of_nonneg_right hc_prod (by positivity)
                  _ = (2 * C_struct * a_m⁻¹ ^ 4) * |base.Z_trace_mix m| := by ring
              linarith
            · simp only [hμν, ↓reduceIte, add_zero]
              refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
              nlinarith [ha4_ge1]
        | curvQuad i j k l =>
            unfold towerRawEnvelope towerCoeffNorm
            refine mul_le_mul_of_nonneg_right ?_ hcoeff_nn
            nlinarith [ha4_ge1]
      · dsimp only [towerRawEnvelope, towerCoeffNorm]
        set S_w : ℝ := (L.carrier.wilsonPlaq 1) ^ w.length +
          ((base.polyMix w m).map fun q ↦ |q.1| * (L.carrier.wilsonPlaq 1) ^ q.2.length).sum
        calc 2 * |base.Z_poly w m| * S_w
            = 2 * (|base.Z_poly w m| * S_w) := by ring
          _ ≤ (2 * C_struct * a_m⁻¹ ^ 4) * (|base.Z_poly w m| * S_w) := by
              refine mul_le_mul_of_nonneg_right ?_ hcoeff_nn
              nlinarith [ha4_ge1]
      · dsimp only [towerRawEnvelope, towerCoeffNorm]
        set S_p : ℝ := (L.repDim : ℝ) ^ p.length +
          ((base.loopPolyMix p m).map fun q ↦ |q.1| * (L.repDim : ℝ) ^ q.2.length).sum
        calc 2 * |base.Z_loopPoly p m| * S_p
            = 2 * (|base.Z_loopPoly p m| * S_p) := by ring
          _ ≤ (2 * C_struct * a_m⁻¹ ^ 4) * (|base.Z_loopPoly p m| * S_p) := by
              refine mul_le_mul_of_nonneg_right ?_ hcoeff_nn
              nlinarith [ha4_ge1]
      · dsimp only [towerRawEnvelope, towerCoeffNorm]
        set S_p : ℝ := (d_F : ℝ) ^ p.length +
          ((base.auxLoopMix p m).map fun q ↦ |q.1| * (d_F : ℝ) ^ q.2.length).sum
        calc 2 * |base.Z_auxLoop p m| * S_p
            = 2 * (|base.Z_auxLoop p m| * S_p) := by ring
          _ ≤ (2 * C_struct * a_m⁻¹ ^ 4) * (|base.Z_auxLoop p m| * S_p) := by
              refine mul_le_mul_of_nonneg_right ?_ hcoeff_nn
              nlinarith [ha4_ge1]
    have henv_nn : 0 ≤ towerRawEnvelope (L.carrier.wilsonPlaq 1) (L.repDim : ℝ) (d_F : ℝ)
        (killingRatio L) a_m base α m :=
      (siteZeroSupNorm_laws _
        ((idcRawField_laws L F_faith ℓ_conf M₁ β_cross δβ K base_rl p_uv α m).1 0)).1.trans hsup_le
      |>.trans_eq (by ring) |> fun h ↦ nonneg_of_mul_nonneg_right h (pow_pos ha_pos (p_uv α))
    have hZ_max : towerCoeffNorm (L.carrier.wilsonPlaq 1) (L.repDim : ℝ) (d_F : ℝ) base α m ≤
        max C_Z 0 * a_m⁻¹ ^ d_Z :=
      hm_Z.trans (mul_le_mul_of_nonneg_right (le_max_left C_Z 0) (by positivity))
    have hCs_nn : 0 ≤ C_struct := (by norm_num : (0 : ℝ) ≤ 8).trans (le_max_left _ _)
    calc siteZeroSupNorm (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base_rl p_uv α m)
        ≤ a_m ^ (p_uv α) * towerRawEnvelope (L.carrier.wilsonPlaq 1) (L.repDim : ℝ) (d_F : ℝ)
            (killingRatio L) a_m base α m := hsup_le
      _ ≤ 1 * towerRawEnvelope (L.carrier.wilsonPlaq 1) (L.repDim : ℝ) (d_F : ℝ)
            (killingRatio L) a_m base α m :=
          mul_le_mul_of_nonneg_right hapow_le1 henv_nn
      _ ≤ 2 * C_struct * a_m⁻¹ ^ 4 * (max C_Z 0 * a_m⁻¹ ^ d_Z) := by
          rw [one_mul]
          exact henv_le.trans (mul_le_mul_of_nonneg_left hZ_max (by positivity))
      _ = C_tot * a_m⁻¹ ^ (d_Z + 4) := by
          dsimp only [C_tot]; rw [pow_add]; ring
      _ ≤ Real.exp (c / a_m) := hm_exp

/-! ## Section 4 (`BCOW4`): Minimal Wall-3B.1 Core Bundle (`39 → 38` Conjuncts) & `IC-C4` Weld -/

/-- **`BCOW4a` (`Layer3BIdentityCoverMinimalCoreHyp` — `38` conjuncts):**
    Upgrades `Layer3BIdentityCoverWardOPEReducedHyp` (`WC5a`, `39` conjuncts) by:
    1. Replacing the link-space sup-norm obligation `#11 hB_sub` by scalar `IsPolyRenormTower4D`
       (`BCOW3b`);
    2. Merging the downward-monotone UV/OPE cutoffs (`r_base := r_UV`, retiring `r_base` and
       `0 < r_base` with zero loss of generality, `39 → 38` conjuncts);
    3. Universalizing the `m_ord ≥ 1` lattice Ward operator so
       `(r_sd, k_terms, e_at, g_step, K_pre)` depends only on `ν_dir : Fin 4` (`BCOW2c`);
    4. Splitting `0`-spectator `mcboBallCondOPEDefect` on `G_ball` into Taylor-jet remainder +
       Wilson coefficient matching (`BCOW1d`, where odd degrees vanish on diagonal pairs by
       `BCOW1b`–`BCOW1c`);
    5. Keeping all `29` Wall-3B.2 conjuncts (`#14–#39, #41–#43`) byte-identical. -/
def Layer3BIdentityCoverMinimalCoreHyp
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
  ∃ (base_renorm : CurvatureRenormTower4D) (z_tr : ℝ)
    (γ_lf M_mgf r_UV : ℝ)
    (L_weib : FullChannelIdx4D → ℕ)
    (p_uv : FullChannelIdx4D → ℕ)
    (c_weib : FullChannelIdx4D → ℝ)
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
    have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
      ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
    let base_rl := riemLoopCenteredRenormTower4D L.carrier F_faith.rep
      (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ) base_renorm
    let P_ctr := mcMixCenteredRenormTower4D L.carrier (twoLoopTorusSide M₁ K)
      (twoLoopBetaSchedule G L β_cross δβ) base_rl
    let c_amp : FullChannelIdx4D → ℝ := fun _ ↦ 1
    let ψ_sc : FullChannelIdx4D → ∀ m : ℕ, Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
        (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) → ℝ :=
      idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base_rl p_uv
    z_tr ≠ 0 ∧
    Tendsto base_renorm.Z_trace_mix atTop (𝓝 z_tr) ∧
    0 < γ_lf ∧ 0 < r_UV ∧
    IsPolyRenormTower4D (L.carrier.wilsonPlaq 1) (L.repDim : ℝ) (d_F : ℝ)
      ℓ_conf M₁ base_renorm ∧
    (∀ α : FullChannelIdx4D,
      ∃ (C_lf_1 : ℝ)
        (G_loc : ∀ m : ℕ, ℕ → Set (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G))
        (Y_loc : ∀ m : ℕ, ℕ → (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) → ℝ),
        (∀ m R, MeasurableSet (G_loc m R)) ∧
        (∀ m R, Continuous (Y_loc m R)) ∧
        (∀ (m R : ℕ) (U₁ U₂ : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
          (∀ e, ballLinkPred (twoLoopTorusSide M₁ K m) (2 * R + 1) 0 e → U₁ e = U₂ e) →
          (U₁ ∈ G_loc m R ↔ U₂ ∈ G_loc m R) ∧ Y_loc m R U₁ = Y_loc m R U₂) ∧
        ∀ {δ : ℝ}, 0 < δ → δ ≤ r_UV →
          ∀ᶠ m : ℕ in atTop,
            let M_m := twoLoopTorusSide M₁ K m
            let R_m := uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m)
            (∀ U ∈ G_loc m R_m, 0 ≤ Y_loc m R_m U) ∧
            (∀ U ∈ G_loc m R_m,
              |annulusCondCentred G F_sc.wilsonPlaq (β_sc m) M_m R_m (ψ_sc α m) 0 U| ≤
                max 0 (c_weib α) * ((R_m : ℝ)⁻¹) ^ (p_uv α) *
                  (Y_loc m R_m U) ^ (L_weib α)) ∧
            (∀ W : Link4D (cube4 M_m) → G,
              ballCondExpect G F_sc.wilsonPlaq (β_sc m) M_m (2 * R_m + 1) 0
                ((G_loc m R_m).indicator (fun U ↦ Real.exp (Y_loc m R_m U))) W ≤
                max 1 M_mgf) ∧
            ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
              ((G_loc m R_m)ᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
              C_lf_1 * Real.exp (-(γ_lf * (R_m : ℝ)))) ∧
    (∀ t : CurvatureChannelTag4D, θ_sign (embedTag4D t) = tagThetaSign4D t) ∧
    (∀ α : FullChannelIdx4D, θ_sign α = 1 ∨ θ_sign α = -1) ∧
    (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        let M_m := twoLoopTorusSide M₁ K m
        let a_m := twoLoopSpacing ℓ_conf M₁ m
        latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
            (fun i ↦ cellRefl0SymPartner (θ_sign (αs i))
              (centredShiftScale F_sc.wilsonPlaq
                (c_amp (αs i) * a_m⁻¹ ^ (p_uv (αs i)))
                (β_sc m) (cube4 M_m) (ψ_sc (αs i) m))) F_s.1 -
          latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
            (fun i ↦ centredShiftScale F_sc.wilsonPlaq
              (c_amp (αs i) * a_m⁻¹ ^ (p_uv (αs i)))
              (β_sc m) (cube4 M_m) (ψ_sc (αs i) m)) F_s.1)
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
          (fun j ↦ rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) j)
            (twoLoopBetaSchedule G L β_cross δβ j)
            (cube4 (twoLoopTorusSide M₁ K j))) P_ctr α m x U =
        ∑ u ∈ (toBasis α).support,
          toBasis α u *
            latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
              (fun j ↦ rescaledCubeField L.carrier
                (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) j)
                (twoLoopBetaSchedule G L β_cross δβ j)
                (cube4 (twoLoopTorusSide M₁ K j))) P_ctr (basisChan u) m x U) ∧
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
        let M_m := twoLoopTorusSide M₁ K m
        let a_m := twoLoopSpacing ℓ_conf M₁ m
        latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
            (fun i ↦ centredShiftScale F_sc.wilsonPlaq
              (c_amp (basisChan (us i)) * a_m⁻¹ ^ (p_uv (basisChan (us i))))
              (β_sc m) (cube4 M_m) (ψ_sc (basisChan (us i)) m))
            (offDiagO4N n ⟨R.1, R.2.1⟩ F).1 -
          ∑ js : (∀ i : Fin n, Fin (secDim (us i).1)),
            ((∏ i : Fin n, D_so4 (us i).1 R (js i) (us i).2 : ℝ) : ℂ) *
              latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
                (fun i ↦ centredShiftScale F_sc.wilsonPlaq
                  (c_amp (basisChan ⟨(us i).1, js i⟩) *
                    a_m⁻¹ ^ (p_uv (basisChan ⟨(us i).1, js i⟩)))
                  (β_sc m) (cube4 M_m) (ψ_sc (basisChan ⟨(us i).1, js i⟩) m)) F.1)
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
            let M_m := twoLoopTorusSide M₁ K m
            let a_m := twoLoopSpacing ℓ_conf M₁ m
            let β_m := twoLoopBetaSchedule G L β_cross δβ m
            let φ_0pp := fun r : ℕ ↦ rescaledCubeField L.carrier
              (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) r)
              (twoLoopBetaSchedule G L β_cross δβ r) (cube4 (twoLoopTorusSide M₁ K r))
            latticeMixedSchwinger L.carrier.wilsonPlaq β_m (cube4 M_m) a_m (r_ord + 2)
              (Function.update
                (fun j ↦ latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K) φ_0pp
                  P_ctr (ξ₀ j) m) i₀
                (fun x U ↦ latRenormSymDivStress L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                    φ_0pp P_ctr a_m m ν_dir x U -
                  localFiniteStepSDOp L.carrier.wilsonPlaq β_m (e_at m) (g_step m)
                    (K_pre m) x U)) G_s.1)
            atTop (𝓝 0)) ∧
    (∃ (hR_0mp : 0 < R_0mp) (ht_0mp : 0 < t_0mp), 0 < v_0mp ∧
      ∃ (hf_0mp_bdd : ∀ v : Spacetime4, f_0mp v ≠ 0 → euclidNormSq4 v ≤ R_0mp ^ 2)
        (hf_0mp_pos : ∀ v : Spacetime4, f_0mp v ≠ 0 → t_0mp ≤ v 0),
        ∀ᶠ m : ℕ in atTop,
          let M_m := twoLoopTorusSide M₁ K m
          let a_m := twoLoopSpacing ℓ_conf M₁ m
          let φ_m := centredShiftScale F_sc.wilsonPlaq
            (c_amp (embedTag4D .pseudoscalar0mp) *
              a_m⁻¹ ^ (p_uv (embedTag4D .pseudoscalar0mp)))
            (β_sc m) (cube4 M_m) (ψ_sc (embedTag4D .pseudoscalar0mp) m)
          v_0mp ≤ θ_sign (embedTag4D .pseudoscalar0mp) *
            (latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m 2 ![φ_m, φ_m]
              (reflPairOffDiag R_0mp hR_0mp t_0mp ht_0mp f_0mp
                hf_0mp_bdd hf_0mp_pos).1).re) ∧
    (∃ (hR_st : 0 < R_st) (ht_st : 0 < t_st), 0 < v_st ∧
      ∃ (hf_st_bdd : ∀ v : Spacetime4, f_st v ≠ 0 → euclidNormSq4 v ≤ R_st ^ 2)
        (hf_st_pos : ∀ v : Spacetime4, f_st v ≠ 0 → t_st ≤ v 0),
        ∀ᶠ m : ℕ in atTop,
          let M_m := twoLoopTorusSide M₁ K m
          let a_m := twoLoopSpacing ℓ_conf M₁ m
          let φ_m := centredShiftScale F_sc.wilsonPlaq
            (c_amp (embedTag4D (.stress2pp 0 1)) *
              a_m⁻¹ ^ (p_uv (embedTag4D (.stress2pp 0 1))))
            (β_sc m) (cube4 M_m) (ψ_sc (embedTag4D (.stress2pp 0 1)) m)
          v_st ≤ θ_sign (embedTag4D (.stress2pp 0 1)) *
            (latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m 2 ![φ_m, φ_m]
              (reflPairOffDiag R_st hR_st t_st ht_st f_st
                hf_st_bdd hf_st_pos).1).re) ∧
    (∀ (μ : ℕ → ℕ), StrictMono μ →
     ∀ (S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ),
      IsQuotientMixedLatticeLimitAlong L F_faith ℓ_conf M₁ β_cross δβ K P_ctr
        (fun k : ℕ ↦ ν₀ (μ k)) S_mix →
     ∀ (sys : MCTensorSO4System S S_mix θ_sign)
      (hTimeRefl : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
        S_mix n αs (offDiagO4N n thetaMat4D F_s) =
          ((∏ i : Fin n, θ_sign (αs i) : ℝ) : ℂ) * S_mix n αs F_s),
      let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
        (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
        (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
      let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
      let ch := mcGNSChannelState W_sys hpos_sys
      let Ω_f := mcGNSVacuum W_sys hpos_sys
      let ms := mcGNSState W_sys hpos_sys
      (∃ (i j k l : Fin 4) (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
        (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
        ⟪Ω_f, ch (embedTag4D (.curvQuad i j k l)) f⟫_ℂ = 0 ∧
        ∀ (c₀ c₁ : ℂ) (c₂ : Fin 4 → Fin 4 → ℂ),
          ch (embedTag4D (.curvQuad i j k l)) f ≠
            c₀ • ch (embedTag4D .scalar0pp) f +
              c₁ • ch (embedTag4D .pseudoscalar0mp) f +
              ∑ μ : Fin 4, ∑ ν_idx : Fin 4,
                c₂ μ ν_idx • ch (embedTag4D (.stress2pp μ ν_idx)) f) ∧
      (∀ w : DisplacedPlaqMonomial4D, IsProperPlaqWord4D w →
        ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
          (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
          ⟪Ω_f, ch (embedPoly4D w) f⟫_ℂ = 0 ∧ ch (embedPoly4D w) f ≠ 0) ∧
      (∀ p : ClosedLoopPoly4D, IsNontrivialClosedLoopPoly4D L.carrier.rep p →
        ∀ f : SchwartzMap Spacetime4 ℂ,
          (Finset.Iic (q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1),
            q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1))).sup
              (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f ≤ 1 →
          ‖ch (embedLoopPoly4D p) f - ⟪Ω_f, ch (embedLoopPoly4D p) f⟫_ℂ • Ω_f‖ ≤ 1) ∧
      (∀ p : ClosedLoopPoly4D, IsNontrivialClosedLoopPoly4D L.carrier.rep p →
        ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
          (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
          (Finset.Iic (q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1),
            q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1))).sup
              (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f ≤ 1 ∧
          ⟪Ω_f, ch (embedLoopPoly4D p) f⟫_ℂ = 0 ∧
          (1 / 2 : ℝ) ≤ ‖ch (embedLoopPoly4D p) f‖) ∧
      (∀ D : ℕ,
        ∃ (w : Fin D → DisplacedPlaqMonomial4D) (p : Fin D → ClosedLoopPoly4D)
          (f : Fin D → SchwartzMap Spacetime4 ℂ),
          (∀ i : Fin D, IsProperPlaqWord4D (w i)) ∧
          (∀ i : Fin D, IsNontrivialClosedLoopPoly4D L.carrier.rep (p i)) ∧
          (∀ i : Fin D,
            D ≤ fullChanDim4D (embedPoly4D (w i)) ∧ D ≤ fullChanDim4D (embedLoopPoly4D (p i))) ∧
          (∀ i : Fin D, ⟪Ω_f, ch (embedPoly4D (w i)) (f i)⟫_ℂ = 0) ∧
          LinearIndependent ℂ (fun i : Fin D ↦ ch (embedPoly4D (w i))) ∧
          LinearIndependent ℂ (fun i : Fin D ↦ ch (embedLoopPoly4D (p i))) ∧
          LinearIndependent ℂ (fun i : Fin D ↦ ch (embedPoly4D (w i)) (f i))) ∧
      (∀ (r s : ℕ) (αs : Fin r → FullChannelIdx4D) (βs : Fin s → FullChannelIdx4D)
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
            (schwartzDirDerivCLM (fun _ : Fin s ↦ basisVec4 ν_dir) G_s)⟫_ℂ))) ∧
    (∀ (a b : CurvatureChannelTag4D) (K_ord : ℕ) (k : Fin K_ord) (z : Spacetime4),
      0 < euclidNorm4 z → euclidNorm4 z ≤ r_UV →
      ‖wilsonC a b K_ord k z‖ ≤
        ampBound a b K_ord k *
          (euclidNorm4 z) ^
            ((fullChanDim4D (opeBasis a b K_ord k) : ℝ) -
              (fullChanDim4D (embedTag4D a) : ℝ) -
              (fullChanDim4D (embedTag4D b) : ℝ)) *
          (1 + |Real.log (euclidNorm4 z)|) ^ (logPower a b K_ord k)) ∧
    (∀ (a b : CurvatureChannelTag4D) (K_ord : ℕ) (x₀ : Spacetime4),
      ∃ C_rem C_match : ℝ,
        ∀ (z : Spacetime4) (ρ : ℝ),
          0 < euclidNorm4 z → euclidNorm4 z ≤ r_UV →
          0 < ρ → 4 * ρ ≤ euclidNorm4 z →
          ρ ≤ (euclidNorm4 z) ^ (Nat.ceil (max 0 (E_ope.M K_ord)) + 9) →
          ∃ (G_ball : ∀ m : ℕ, Set (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G))
            (C_lf_ball : ℝ) (ε_rem ε_match : ℕ → ℝ)
            (S_jet : Finset (Fin 4 → ℕ)),
            0 ≤ C_lf_ball ∧ Tendsto ε_rem atTop (𝓝 0) ∧ Tendsto ε_match atTop (𝓝 0) ∧
            (∀ m : ℕ, MeasurableSet (G_ball m)) ∧
            ∀ᶠ m_idx : ℕ in atTop,
              let M_m := twoLoopTorusSide M₁ K m_idx
              let a_m := twoLoopSpacing ℓ_conf M₁ m_idx
              let r_pair := mcboPairBallRadius (euclidNorm4 z) a_m
              let σ₀ := idxSite (cube4 M_m) (fun μ ↦ ⌊x₀ μ / a_m⌋)
              let φ_m : FullChannelIdx4D → Site4D (cube4 M_m) →
                  (Link4D (cube4 M_m) → G) → ℝ :=
                fun α ↦ centredShiftScale F_sc.wilsonPlaq
                  (c_amp α * a_m⁻¹ ^ (p_uv α)) (β_sc m_idx) (cube4 M_m) (ψ_sc α m_idx)
              let cid_m : Spacetime4 → ℂ :=
                if a = .scalar0pp ∧ b = .scalar0pp then
                  fun w ↦ (twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal (euclidNorm4 w) : ℂ)
                else offScalarIdentityC a b
              ymExpect4D G F_sc.wilsonPlaq (β_sc m_idx) (cube4 M_m)
                  ((G_ball m_idx)ᶜ.indicator (fun _ ↦ (1 : ℝ))) ≤
                C_lf_ball * Real.exp (-(γ_lf * (r_pair : ℝ))) ∧
              ∀ (u_L u_R : Spacetime4),
                euclidNormSq4 (u_L - (x₀ + (1 / 2 : ℝ) • z)) ≤ ρ ^ 2 →
                euclidNormSq4 (u_R - (x₀ - (1 / 2 : ℝ) • z)) ≤ ρ ^ 2 →
                ∀ W ∈ G_ball m_idx,
                  ∃ c_jet : (Fin 4 → ℕ) → ℂ,
                    ‖((ballCondExpect G F_sc.wilsonPlaq (β_sc m_idx) M_m r_pair σ₀
                          (fun U ↦ φ_m (embedTag4D a)
                            (idxSite (cube4 M_m) (fun μ ↦ ⌊u_L μ / a_m⌋)) U *
                            φ_m (embedTag4D b)
                              (idxSite (cube4 M_m) (fun μ ↦ ⌊u_R μ / a_m⌋)) U) W : ℝ) : ℂ) -
                        ∑ α ∈ S_jet, c_jet α * (monom4D α z : ℂ)‖ ≤
                      max 0 C_rem * (euclidNorm4 z) ^ (E_ope.M K_ord) + |ε_rem m_idx| ∧
                    ‖(∑ α ∈ S_jet, c_jet α * (monom4D α z : ℂ)) -
                        (cid_m z + ∑ k_idx : Fin K_ord,
                          wilsonC a b K_ord k_idx z *
                            ((ballCondExpect G F_sc.wilsonPlaq (β_sc m_idx) M_m r_pair σ₀
                              (φ_m (opeBasis a b K_ord k_idx)
                                (idxSite (cube4 M_m) (fun μ ↦ ⌊(u_L - (1 / 2 : ℝ) • z) μ / a_m⌋)))
                              W : ℝ) : ℂ))‖ ≤
                      max 0 C_match * (euclidNorm4 z) ^ (E_ope.M K_ord) + |ε_match m_idx|)

/-- **`BCOW4b` (`Layer3BIdentityCoverMinimalCoreAtLatticeLimitHyp`):**
    Lattice-limit counterpart of `Layer3BIdentityCoverMinimalCoreHyp`. -/
def Layer3BIdentityCoverMinimalCoreAtLatticeLimitHyp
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
          (rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) (ν₀ k))
            (twoLoopBetaSchedule G L β_cross δβ_G (ν₀ k))
            (cube4 (twoLoopTorusSide M₁ K (ν₀ k)))) n F_s.1)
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
              (rescaledCubeField L.carrier
                (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) (ν₀ k))
                (twoLoopBetaSchedule G L β_cross δβ_G (ν₀ k))
                (cube4 (twoLoopTorusSide M₁ K (ν₀ k)))) 2 x -
            twoPointRadialAF (cAFCube L.repDim (killingRatio L) (simpleLieDim L))
              (euclidNorm4 (x 0 - x 1))| ≤ ε) →
    Layer3BIdentityCoverMinimalCoreHyp F_sc L F_faith
      ℓ_conf M₁ β_cross δβ_G β_sc K ν₀ hC₀ S hlaws ho4 hreal

/-- **`BCOW4c` (`wardOPEReduced_of_minimalCore`):**
    Welds `BCOW1d`, `BCOW2c`, and `BCOW3b` to turn the 38-conjunct
    `Layer3BIdentityCoverMinimalCoreHyp` into `Layer3BIdentityCoverWardOPEReducedHyp`. -/
theorem wardOPEReduced_of_minimalCore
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
    (hmc : Layer3BIdentityCoverMinimalCoreHyp F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K ν₀
      hC₀ S hlaws ho4 hreal) :
    Layer3BIdentityCoverWardOPEReducedHyp F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K ν₀
      hC₀ S hlaws ho4 hreal := by
  obtain ⟨base_renorm, z_tr, γ_lf, M_mgf, r_UV, L_weib, p_uv, c_weib, θ_sign,
    SectorIdx, secDim, basisChan, secScalar, idxScalar, secPseudo,
    idxPseudo, secStress, equivStress, secCurv, equivCurv, toBasis, D_so4, M_cso4,
    R_0mp, t_0mp, v_0mp, f_0mp, R_st, t_st, v_st, f_st, q_norm, E_ope,
    opeBasis, offScalarIdentityC, wilsonC, logPower, ampBound,
    hz_tr_ne, hZ_tr_lim, hγ_lf, hr_uv, hpoly, hweib_origin,
    hθ_tag, hθ_dichot, hrefl_sc_asymp,
    hSecScalar_dim, hBasis_scalar, hSecPseudo_dim, hBasis_pseudo, hBasis_stress, hBasis_curv,
    hToBasis_basis, hToBasis_theta, hToBasis_lat_eq,
    hD_one, hD_mul, hD_cont, hD_scalar, hD_pseudo, hD_rot01_theta, hD_so3_theta,
    hM_holo_rot01, hM_scalar, hM_pseudo, hM_stress, hM_curv, hM_embedSO4,
    hrot_sc_mc, hward_univ, h0mp, hst, hSpec_witnesses, hWilsonC_power_log_bound,
    hball_split⟩ := hmc
  have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
    ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
  let base_rl := riemLoopCenteredRenormTower4D L.carrier F_faith.rep
    (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ) base_renorm
  let P_ctr := mcMixCenteredRenormTower4D L.carrier (twoLoopTorusSide M₁ K)
    (twoLoopBetaSchedule G L β_cross δβ) base_rl
  have hB_sub_all := idc_nonScalar_hB_sub_of_loopSup L F_faith hℓ M₁ β_cross δβ K base_renorm
    p_uv hpoly
  have hward_anom := (idc_ward_anomaly_jacobian_cancellation_m_ge_1 L F_faith hℓ M₁ β_cross δβ K
    P_ctr).1 hward_univ
  refine ⟨base_renorm, z_tr, γ_lf, M_mgf, r_UV, L_weib, p_uv, c_weib, θ_sign,
    SectorIdx, secDim, basisChan, secScalar, idxScalar, secPseudo,
    idxPseudo, secStress, equivStress, secCurv, equivCurv, toBasis, D_so4, M_cso4,
    R_0mp, t_0mp, v_0mp, f_0mp, R_st, t_st, v_st, f_st, q_norm, r_UV, E_ope,
    opeBasis, offScalarIdentityC, wilsonC, logPower, ampBound,
    hz_tr_ne, hZ_tr_lim, hγ_lf, hr_uv,
    fun α _ {_} hc ↦ hB_sub_all α hc,
    hweib_origin, hθ_tag, hθ_dichot, hrefl_sc_asymp,
    hSecScalar_dim, hBasis_scalar, hSecPseudo_dim, hBasis_pseudo, hBasis_stress, hBasis_curv,
    hToBasis_basis, hToBasis_theta, hToBasis_lat_eq,
    hD_one, hD_mul, hD_cont, hD_scalar, hD_pseudo, hD_rot01_theta, hD_so3_theta,
    hM_holo_rot01, hM_scalar, hM_pseudo, hM_stress, hM_curv, hM_embedSO4,
    hrot_sc_mc, hward_anom, h0mp, hst, hSpec_witnesses, hr_uv, hWilsonC_power_log_bound, ?_⟩
  intro a b K_ord x₀
  obtain ⟨C_rem, C_match, hsplit⟩ := hball_split a b K_ord x₀
  refine ⟨max 0 C_rem + max 0 C_match, fun z ρ hz1 hz2 hρ1 hρ2 hρ3 ↦ ?_⟩
  obtain ⟨G_ball, C_lf_ball, ε_rem, ε_match, S_jet,
    hClf, hε_r, hε_m, hG_meas, hev⟩ := hsplit z ρ hz1 hz2 hρ1 hρ2 hρ3
  have hε_sum : Tendsto (fun m : ℕ ↦ |ε_rem m| + |ε_match m|) atTop (𝓝 0) := by
    have hr0 : Tendsto (fun m : ℕ ↦ |ε_rem m|) atTop (𝓝 0) := by
      simpa using hε_r.abs
    have hm0 : Tendsto (fun m : ℕ ↦ |ε_match m|) atTop (𝓝 0) := by
      simpa using hε_m.abs
    simpa using hr0.add hm0
  refine ⟨G_ball, C_lf_ball, fun m ↦ |ε_rem m| + |ε_match m|, hClf, hε_sum, hG_meas, ?_⟩
  filter_upwards [hev] with m_idx hm_idx
  refine ⟨hm_idx.1, fun u_L u_R huL huR W hW ↦ ?_⟩
  obtain ⟨c_jet, h_tay, h_mat⟩ := hm_idx.2 u_L u_R huL huR W hW
  let M_m := twoLoopTorusSide M₁ K m_idx
  let a_m := twoLoopSpacing ℓ_conf M₁ m_idx
  let r_pair := mcboPairBallRadius (euclidNorm4 z) a_m
  let σ₀ := idxSite (cube4 M_m) (fun μ ↦ ⌊x₀ μ / a_m⌋)
  let σ_L := idxSite (cube4 M_m) (fun μ ↦ ⌊u_L μ / a_m⌋)
  let σ_R := idxSite (cube4 M_m) (fun μ ↦ ⌊u_R μ / a_m⌋)
  let σ_C := idxSite (cube4 M_m) (fun μ ↦ ⌊(u_L - (1 / 2 : ℝ) • z) μ / a_m⌋)
  let φ_m : FullChannelIdx4D → Site4D (cube4 M_m) → (Link4D (cube4 M_m) → G) → ℝ :=
    fun α ↦ centredShiftScale F_sc.wilsonPlaq
      ((1 : ℝ) * a_m⁻¹ ^ (p_uv α)) (β_sc m_idx) (cube4 M_m)
      (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base_rl p_uv α m_idx)
  let cid_z : ℂ :=
    (if a = .scalar0pp ∧ b = .scalar0pp then
      fun w ↦ (twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal (euclidNorm4 w) : ℂ)
    else offScalarIdentityC a b) z
  have hsum_bd := mcboBallCondOPEDefect_of_evenTaylor_and_wilsonMatch G F_sc.wilsonPlaq
    (β_sc m_idx) (M := M_m) (r_pair := r_pair) (K_ord := K_ord)
    σ₀ σ_L σ_R σ_C (φ_m (embedTag4D a)) (φ_m (embedTag4D b)) cid_z
    (fun k_idx ↦ wilsonC a b K_ord k_idx z)
    (fun k_idx ↦ φ_m (opeBasis a b K_ord k_idx))
    S_jet c_jet z W h_tay h_mat
  have hmax_eq : max 0 (max 0 C_rem + max 0 C_match) = max 0 C_rem + max 0 C_match :=
    max_eq_right (add_nonneg (le_max_left 0 C_rem) (le_max_left 0 C_match))
  have habs_eq : |(|ε_rem m_idx| + |ε_match m_idx|)| = |ε_rem m_idx| + |ε_match m_idx| :=
    abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
  rw [hmax_eq, habs_eq]
  exact hsum_bd.trans_eq (by ring)

/-- **`BCOW4d` (`wardOPEReducedAtLatticeLimit_of_minimalCore`):**
    Lattice-limit implication from `Layer3BIdentityCoverMinimalCoreAtLatticeLimitHyp` to
    `Layer3BIdentityCoverWardOPEReducedAtLatticeLimitHyp`. -/
theorem wardOPEReducedAtLatticeLimit_of_minimalCore
    {G : Type}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    (hmc : Layer3BIdentityCoverMinimalCoreAtLatticeLimitHyp L F_sc ℓ_conf) :
    Layer3BIdentityCoverWardOPEReducedAtLatticeLimitHyp L F_sc ℓ_conf := by
  intro d_F F_faith M₁ _ β_cross δβ_G β_sc K C₀ hC₀ S hlaws ho4 hreal ν₀
    h1 h2 h3 hK_top hKm hmatch h6 h7 h8 h9 h10 h11 h12 h13
  exact wardOPEReduced_of_minimalCore F_sc L F_faith hℓ M₁ β_cross δβ_G β_sc K ν₀
    hC₀ S hlaws ho4 hreal
    (hmc (M₁ := M₁) F_faith β_cross δβ_G β_sc K hC₀ S hlaws ho4 hreal ν₀
      h1 h2 h3 hK_top hKm hmatch h6 h7 h8 h9 h10 h11 h12 h13)

/-- **`BCOW4e` (`spanningCutSet_clayComplete4D_of_simplyConnected_minimalCore`):**
    Crown route upgrade from the 38-conjunct `Layer3BIdentityCoverMinimalCoreAtLatticeLimitHyp`
    directly to `GroundedYangMills4D`, `ClayCompleteYangMills4D`, and
    `ClayCompleteFaithfulYangMills4D`. -/
theorem spanningCutSet_clayComplete4D_of_simplyConnected_minimalCore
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
    (hlayer3B_mc : Layer3BIdentityCoverMinimalCoreAtLatticeLimitHyp L F_sc ℓ_conf) :
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    ∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier G d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D G F_faith) :=
  spanningCutSet_clayComplete4D_of_simplyConnected_wardOPEReduced L F_sc hplaq hcR hℓ hβ_sc₀
    hδ_sc_lo hδ_sc_zero hcold_sc hlayer2A_span
    (wardOPEReducedAtLatticeLimit_of_minimalCore L F_sc hℓ hlayer3B_mc)

end

end Aperanton.IdentityCoverBallCondOPETaylorAndWardAnomaly4D
