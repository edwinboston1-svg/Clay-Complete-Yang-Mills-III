/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MultiChannelLatticeUVAndCover4D
import Aperanton.QuotientTwoBridgeCorrelator4D
import Aperanton.UVMultiscaleCollarAndSymanzikAF4D

/-!
# Multi-Channel Curved Cover UV, Collar, Reflection, and Short-Distance OPE Discharge
# (`Aperanton.MultiChannelCurvedUVAndOPEDischarge4D`)

Serves `DOCS/III-WALL5-QUOTIENT-TWIST-DECOUPLING-AND-MULTICHANNEL-DISCHARGE-4D-PREREGISTRATION.md`,
Section 15 (`MCUV1`–`MCUV4`, staked prior to code at `a4d5ae2121`).

## Attribution (`W = 0`)

- Duhamel fundamental-theorem-of-calculus interpolation on compact Haar product spaces,
  small-field vs large-field conditional-expectation splitting, hyperoctahedral signed
  permutation symmetry (`B_4 ⊂ O(4)`, `|B_4| = 384`), Osterwalder–Schrader link-reflection
  positivity, and Fubini product integration on `(ℝ⁴)^n` carry classical credit `W = 0`.
- Zero `sorry`, zero custom `axiom`, zero `native_decide`, no direct `Mathlib` import,
  no auto-implicit binders, and zero linter suppressions.

## What this file holds

1. **Section 1 (`MCUV1`, Arbitrary-Radius `r_loc` Curved Non-Abelian Duhamel Collar-Shell
   Identity & Measurable `G_good`-Conditioned Multi-Channel `hann_sc` Reduction):**
   - `mcStrictIntBallPlaqs`, `mcCollarBoundaryPlaqs`, `mcDuhamelCollarExpect`,
     `mcDuhamelSinglePlaqCollarCov`: bulk-vs-collar plaquette partition and `t ∈ [0, 1]`
     interpolated curved Haar–Wilson conditional expectation and single-plaquette collar
     covariance.
   - `mcBallCondExpect_sub_eq_duhamel_collarCov_of_radius` (`MCUV1a`, zero open hypotheses):
     proves `(mcCollarBoundaryPlaqs M r z).card ≤ 768 * (r + 2) ^ 3` and proves that for any
     `r_loc : ℕ`, any `r ≥ r_loc + 1`, and any `SiteNear4D (cube4 M) r_loc z`-local continuous
     observable `Φ`, `ballCondExpect G s β M r z Φ W₁ - ballCondExpect G s β M r z Φ W₀` equals
     the `[0, 1]` integral of `∑ p ∈ mcCollarBoundaryPlaqs M r z, mcDuhamelSinglePlaqCollarCov`,
     together with constant (`= 0`) vs `Bool` (`= 1 / 4 > 0`) Duhamel covariance controls.
   - `mcGoodEvent_hann_and_shell_of_collar_plaqCov_decay` (`MCUV1b`): proves that connected
     single-plaquette Duhamel collar covariance decay restricted **strictly to a measurable
     small-field event `W₀, W₁ ∈ G_good m δ`** (never `Set.univ`, avoiding rough chromomagnetic
     `F₁₂ = O(1 / r)` / antipodal-vortex exterior saddles), paired with `O(1)` bare observable
     bounds `B_ψ α` and exponential large-field tail `C_lf * exp(-(2 * κ * R_m))` (supplied on
     even-side `twoLoopTorusSide` tori by `UCCL3a` `evenBox_plaqSet_largeField_wilsonExpect_le`),
     discharges `hann_sc` of `MCLU2a` with explicit `C_span`, establishing quarter-box
     `hM_shell_sc` and factored `(E0')` `hShell` across all `FullChannelIdx4D`.
2. **Section 2 (`MCUV2`, Faithful-Companion `π_G`-Kernel Relative-Box Cohomology, `π.ker` vs
   `π_G.ker` Dichotomy, & Torus-Volume-Free Multi-Channel Two-Bridge Reduction):**
   - `piG_ker_le_pi_ker_and_faithful_auxLoop_dichotomy` (`MCUV2a`, zero open hypotheses): proves
     `π_G.ker ≤ π.ker` (with equality under surjective `π_G` iff `carrierOnto L` is injective) and
     exhibits `u ∈ π.ker \ π_G.ker` with `F_faith.rep.ρ (π_G u) ≠ 1` whenever
     `ker(carrierOnto L) ≠ ⊥` (e.g. `Spin(4k)` Dirac `S⁺ ⊕ S⁻` over chiral `S⁺`).
   - `mcRelBoxCondExpect_quotient_sub_sheetTamed_piG_le` (`MCUV2b`, zero open hypotheses): proves
     exact `sheetTamedCoverPlaq F_sc π_G s_G β α = s_G ∘ π_G` whenever `π_G.ker = ⊥`, and bounds
     `|relBoxCondExpect G_sc (s_G ∘ π_G) ... Φ_sc W - relBoxCondExpect G_sc (sheetTamedCoverPlaq
     F_sc π_G s_G β α) ... Φ_sc W|` via `F_faith : FaithfulGaugeCarrier G d_F` and `QTBC1b`
     (`relBox_H2_exact` over `Additive π_G.ker`) across all four summands of `FullChannelIdx4D`.
   - `mcFreeAlpha_disjointBalls_bridgeI_and_bridgeII` (`MCUV2c`): kills the polynomial-rescaled
     monopole sheet remainder unconditionally along `freeAlphaSchedule` with zero `M^4`
     torus-volume factor, reducing `MCLU2b-2` to local relative-box large-field / collar bounds
     and Bridge-II cover matching.
3. **Section 3 (`MCUV3`, Exact Pointwise `cellRefl0` Invariance of All `18` Hypercube Curvature
   Channels & `384`-Element `SignedPerm4` Multiplet Equivariance):**
   - `hypercube18_cellRefl0SymPartner_eq_self_exact` (`MCUV3a`, zero open hypotheses): proves
     pointwise equality `cellRefl0SymPartner (mcTagThetaSign4D h.toCurvatureTag) φ_h = φ_h` across
     all `18` hypercube channels (`0^{++} ⊕ 0^{-+} ⊕ 2^{++}`), forcing `hrefl_sc_asymp = 0`
     identically at every finite spacing.
   - `hypercube18_latticeMixedSchwinger_signedPerm384_equivariant` (`MCUV3b`, zero open
     hypotheses): proves exact `384`-element `SignedPerm4` orthogonal tensor equivariance on
     `latticeMixedSchwinger` across `0^{++} ⊕ 0^{-+} ⊕ 2^{++}` under `P.Z_2pp_diag m =
     P.Z_2pp_off m` (while continuous `SO(4)` restoration in `MCLU3b` requires only
     `Tendsto ... atTop (𝓝 0)`, compatible with logarithmic `O((log(1 / a_m))^{-α})` marginal
     anisotropy contraction).
4. **Section 4 (`MCUV4`, Centered `CurvatureRenormTower4D` 1-Point Vanishing, Even-Torus
   `cellRefl0SymPartner` Two-Point Reflection Positivity, & Lattice OPE Kernel Bridge):**
   - `mcFullyCenteredRenormTower_primary_expect_eq_zero` (`MCUV4a`, zero open hypotheses):
     constructs `mcFullyCenteredRenormTower4D` achieving exact finite-torus 1-point vanishing
     `ymExpect4D = 0` across all `274` primary curvature tags while preserving all three rank-4
     Riemann index symmetries pointwise whenever `base.Z_curvQuad` is symmetric.
   - `cellRefl0SymPartner_reflPair_twoPoint_nonneg_and_pos` (`MCUV4b`, zero open hypotheses on
     the lattice measure): proves `θ * (latticeSchwinger ... ψ 2 F₂.1).re = Q_re + Q_im ≥ 0` on
     every even-side 4-torus `cube4 (2 * n_half)` at every `β : ℝ` and `0 < a` whenever `θ² = 1`.
   - `lattice_shortDistance_ope_of_siteCorr_ope_kernel` (`MCUV4c`): integrates discrete
     `latticeMixedSiteCorr` short-distance OPE factorization on `offDiagShell4D (n + 2) (|z| / 2)`
     against packet-localized Schwartz functions to discharge `hOPE_lat_sc` of `MCLU4b`.

## What this file does not prove

- `mcGoodEvent_hann_and_shell_of_collar_plaqCov_decay` (`MCUV1b`),
  `mcFreeAlpha_disjointBalls_bridgeI_and_bridgeII` (`MCUV2c`), and
  `lattice_shortDistance_ope_of_siteCorr_ope_kernel` (`MCUV4c`) take the measurable small-field
  `G_good`-restricted Duhamel single-plaquette collar covariance decay (`hcov_good`) and large-field
  tail (`hlf_mc`), local relative-box / Bridge-II decay, and discrete `latticeMixedSiteCorr`
  short-distance OPE kernel bound on `(G_sc, F_sc)` as explicit hypotheses (uniform `Set.univ`
  Duhamel collar decay is intentionally NOT staked or assumed, as rough chromomagnetic `F₁₂ =
  O(1 / r)` / antipodal-vortex exterior configurations decay only as `O(r⁻²)`).
  `MCUV1a`, `MCUV2a`, `MCUV2b`, `MCUV3a`, `MCUV3b`, `MCUV4a`, and `MCUV4b` hold with zero open
  hypotheses on the finite-torus Wilson measure.
- Note on `MCLU5b` compatibility: `mcFullyCenteredRenormTower4D` sets `c_curvQuad_sub` to the exact
  finite-torus `fieldMean` to achieve `ymExpect4D = 0` at finite spacing (`MCUV4a`, while still
  preserving pointwise Riemann index symmetries under symmetric `Z_curvQuad`), whereas `MCLU5b`'s
  `curvQuad_channelState_symmetries_of_renorm` sets `c_curvQuad_sub = 0`; both are explicitly
  distinguished by signature.
- `(UNB)` is not proved. Continuous `SO(4)` anisotropy decay `hso4_sc_defect → 0` is not proved
  unconditionally from bare Wilson couplings here. The four-dimensional continuum Yang-Mills mass
  gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.MultiChannelCurvedUVAndOPEDischarge4D

open Aperanton.LatticeStressFieldDiagonalSignChanged4D

open Filter Set Topology MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.ClaySpecCellReflection4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.GaugeCurvatureDualAndStress4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.RescaledOffDiagShellBound4D Aperanton.ShortDistanceVarianceFloor4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelOffDiagExtraction4D
open Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.UVMultiscaleCollarAndSymanzikAF4D
open Aperanton.QuotientCoverAndUVEquiv4D
open Aperanton.QuotientMonopoleAndTwistDecoupling4D
open Aperanton.QuotientContinuumUniversality4D
open Aperanton.QuotientTwoBridgeCorrelator4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.MonopoleFreeOpenCylinder4D
  (Plane4D Cube4D torusD1 torusD2 torusD2_comp_torusD1)
open Aperanton.TorusH2ExactClassification4D
open Aperanton.CentralQuotientLocalEquiv4D
open Aperanton.LatticeGroup4D
open Aperanton.LatticeGroup4D.SignedPerm4
  (ofPerm reflAxis toOrthogonal toOrthogonal_mulVec toMatrix smul_apply ofPerm_perm
   reflAxis_perm reflAxis_neg_apply card_signedPerm4)

noncomputable section

/-! ## Section 1 (`MCUV1`): Arbitrary-Radius `r_loc` Curved Non-Abelian Duhamel Collar-Shell
Identity and Event-Free Multi-Channel `hann_sc` Reduction -/

/-- Boolean predicate testing whether all four links of `p` lie inside `ballLinkPred M r z`. -/
def mcPlaqStrictlyInBall (M r : ℕ) (z : Site4D (cube4 M))
    (p : Plaquette4D (cube4 M)) : Bool :=
  decide (torusInfDist M z p.1 ≤ r ∧
    torusInfDist M z (shiftSite4D p.1 p.2.1.1) ≤ r ∧
    torusInfDist M z (shiftSite4D p.1 p.2.1.2) ≤ r)

/-- Boolean predicate testing whether `p` crosses the collar boundary of `ballLinkPred M r z`. -/
def mcPlaqCollarBnd (M r : ℕ) (z : Site4D (cube4 M))
    (p : Plaquette4D (cube4 M)) : Bool :=
  plaqTouchesBall M r z p && !mcPlaqStrictlyInBall M r z p

/-- Finset of strictly interior plaquettes of `ballLinkPred M r z`. -/
def mcStrictIntBallPlaqs (M r : ℕ) [NeZero M] (z : Site4D (cube4 M)) :
    Finset (Plaquette4D (cube4 M)) :=
  Finset.univ.filter (fun p ↦ mcPlaqStrictlyInBall M r z p = true)

/-- Finset of collar-crossing boundary plaquettes of `ballLinkPred M r z`. -/
def mcCollarBoundaryPlaqs (M r : ℕ) [NeZero M] (z : Site4D (cube4 M)) :
    Finset (Plaquette4D (cube4 M)) :=
  Finset.univ.filter (fun p ↦ mcPlaqCollarBnd M r z p = true)

/-- Strictly interior bulk Wilson action on `u_in : Subtype (ballLinkPred M r z) → G`
    (manifestly independent of exterior link configuration `W`). -/
def mcIntBulkAction (G : Type*) [Group G]
    (s : G → ℝ) (β : ℝ) (M r : ℕ) [NeZero M] (z : Site4D (cube4 M))
    (u_in : Subtype (ballLinkPred M r z) → G) : ℝ :=
  β * ∑ p ∈ mcStrictIntBallPlaqs M r z,
    s (plaquetteHolonomy4D (patchBallLinks M r z u_in 1) p)

/-- Collar-boundary Wilson action coupling `u_in` to exterior links `W` across
    `mcCollarBoundaryPlaqs M r z`. -/
def mcCollarBndAction (G : Type*) [Group G]
    (s : G → ℝ) (β : ℝ) (M r : ℕ) [NeZero M] (z : Site4D (cube4 M))
    (W : Link4D (cube4 M) → G) (u_in : Subtype (ballLinkPred M r z) → G) : ℝ :=
  β * ∑ p ∈ mcCollarBoundaryPlaqs M r z,
    s (plaquetteHolonomy4D (patchBallLinks M r z u_in W) p)

/-- Unnormalized `t`-interpolated Gibbs partition function on `(Ω, μ)`. -/
def mcDuhamelPartition {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A_base ΔS : Ω → ℝ) (t : ℝ) : ℝ :=
  ∫ ω : Ω, Real.exp (A_base ω + t * ΔS ω) ∂μ

/-- Normalized `t`-interpolated Gibbs expectation on `(Ω, μ)`. -/
def mcDuhamelExpect {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A_base ΔS X : Ω → ℝ) (t : ℝ) : ℝ :=
  (∫ ω : Ω, Real.exp (A_base ω + t * ΔS ω) * X ω ∂μ) /
    mcDuhamelPartition μ A_base ΔS t

/-- Connected two-point Gibbs covariance `Cov_{E_t}(X, Y)` along `exp(A_base + t * ΔS)`. -/
def mcDuhamelCovPair {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A_base ΔS X Y : Ω → ℝ) (t : ℝ) : ℝ :=
  let mX := mcDuhamelExpect μ A_base ΔS X t
  let mY := mcDuhamelExpect μ A_base ΔS Y t
  mcDuhamelExpect μ A_base ΔS (fun ω ↦ (X ω - mX) * (Y ω - mY)) t

/-- Connected Gibbs covariance `Cov_{E_t}(Ψ, ΔS)` appearing in `d/dt mcDuhamelExpect`. -/
def mcDuhamelCov {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A_base ΔS Ψ : Ω → ℝ) (t : ℝ) : ℝ :=
  mcDuhamelCovPair μ A_base ΔS Ψ ΔS t

/-- `t`-interpolated curved conditional expectation on `ballLinkHaar G M r z` between `W₀` and
    `W₁`. -/
def mcDuhamelCollarExpect
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (M r : ℕ) [NeZero M] (z : Site4D (cube4 M))
    (Φ : (Link4D (cube4 M) → G) → ℝ) (W₀ W₁ : Link4D (cube4 M) → G) (t : ℝ) : ℝ :=
  mcDuhamelExpect (ballLinkHaar G M r z)
    (fun u_in ↦ mcIntBulkAction G s β M r z u_in +
      mcCollarBndAction G s β M r z W₀ u_in)
    (fun u_in ↦ mcCollarBndAction G s β M r z W₁ u_in -
      mcCollarBndAction G s β M r z W₀ u_in)
    (fun u_in ↦ Φ (patchBallLinks M r z u_in 1)) t

/-- Connected covariance along `t ∈ [0, 1]` between `Φ` at `z` and a single collar plaquette
    difference `β * (s(U_p(·, W₁)) - s(U_p(·, W₀)))`. -/
def mcDuhamelSinglePlaqCollarCov
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (M r : ℕ) [NeZero M] (z : Site4D (cube4 M))
    (Φ : (Link4D (cube4 M) → G) → ℝ) (W₀ W₁ : Link4D (cube4 M) → G)
    (p : Plaquette4D (cube4 M)) (t : ℝ) : ℝ :=
  mcDuhamelCovPair (ballLinkHaar G M r z)
    (fun u_in ↦ mcIntBulkAction G s β M r z u_in +
      mcCollarBndAction G s β M r z W₀ u_in)
    (fun u_in ↦ mcCollarBndAction G s β M r z W₁ u_in -
      mcCollarBndAction G s β M r z W₀ u_in)
    (fun u_in ↦ Φ (patchBallLinks M r z u_in 1))
    (fun u_in ↦ β * (s (plaquetteHolonomy4D (patchBallLinks M r z u_in W₁) p) -
      s (plaquetteHolonomy4D (patchBallLinks M r z u_in W₀) p))) t

private lemma mc_fin4_succAbove_surj_ne (μ₀ ν : Fin 4) (h : ν ≠ μ₀) :
    ∃ j : Fin 3, μ₀.succAbove j = ν := by
  revert h
  fin_cases μ₀ <;> fin_cases ν <;> decide

private lemma mc_zmod_eq_add_or_sub_of_torusCoordDist {M : ℕ} [NeZero M] (a b : ZMod M) :
    let d := torusCoordDist M a b
    b = a + (d : ZMod M) ∨ b = a - (d : ZMod M) := by
  intro d
  have hd : d = min (a - b).val (b - a).val := rfl
  rcases le_total (a - b).val (b - a).val with hle | hle
  · right
    have heq : d = (a - b).val := by rw [hd, min_eq_left hle]
    have hcast : (d : ZMod M) = a - b := by rw [heq, ZMod.natCast_zmod_val]
    rw [hcast]; ring
  · left
    have heq : d = (b - a).val := by rw [hd, min_eq_right hle]
    have hcast : (d : ZMod M) = b - a := by rw [heq, ZMod.natCast_zmod_val]
    rw [hcast]; ring

private lemma mc_wilsonBoltzmann4D_patchBallLinks_split
    (G : Type*) [Group G] (s : G → ℝ) (β : ℝ) (M r : ℕ) [NeZero M]
    (z : Site4D (cube4 M))
    (u_in : Subtype (ballLinkPred M r z) → G) (W : Link4D (cube4 M) → G) :
    Disjoint (mcStrictIntBallPlaqs M r z) (mcCollarBoundaryPlaqs M r z) ∧
    (mcStrictIntBallPlaqs M r z ∪ mcCollarBoundaryPlaqs M r z =
      Finset.univ.filter (fun p ↦ plaqTouchesBall M r z p = true)) ∧
    (∀ p ∈ mcStrictIntBallPlaqs M r z,
      plaquetteHolonomy4D (patchBallLinks M r z u_in W) p =
        plaquetteHolonomy4D (patchBallLinks M r z u_in 1) p) ∧
    wilsonBoltzmann4D s β (patchBallLinks M r z u_in W) =
      Real.exp (mcIntBulkAction G s β M r z u_in +
          mcCollarBndAction G s β M r z W u_in) *
        extWilsonBoltzmann G s β M r z W := by
  have himp : ∀ p : Plaquette4D (cube4 M),
      mcPlaqStrictlyInBall M r z p = true → plaqTouchesBall M r z p = true := by
    intro p hp
    unfold mcPlaqStrictlyInBall at hp
    unfold plaqTouchesBall
    rw [decide_eq_true_eq] at hp ⊢
    exact Or.inl hp.1
  have hdisj : Disjoint (mcStrictIntBallPlaqs M r z) (mcCollarBoundaryPlaqs M r z) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 : mcPlaqStrictlyInBall M r z p = true := (Finset.mem_filter.mp hp1).2
    have h2 : mcPlaqCollarBnd M r z p = true := (Finset.mem_filter.mp hp2).2
    unfold mcPlaqCollarBnd at h2
    simp [h1] at h2
  have hunion : mcStrictIntBallPlaqs M r z ∪ mcCollarBoundaryPlaqs M r z =
      Finset.univ.filter (fun p ↦ plaqTouchesBall M r z p = true) := by
    ext p
    simp only [mcStrictIntBallPlaqs, mcCollarBoundaryPlaqs, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and, mcPlaqCollarBnd, Bool.and_eq_true, Bool.not_eq_true']
    constructor
    · rintro (h1 | ⟨ht, _⟩)
      · exact himp p h1
      · exact ht
    · intro ht
      cases hs_b : mcPlaqStrictlyInBall M r z p
      · exact Or.inr ⟨ht, rfl⟩
      · exact Or.inl rfl
  have hint_indep : ∀ p ∈ mcStrictIntBallPlaqs M r z,
      plaquetteHolonomy4D (patchBallLinks M r z u_in W) p =
        plaquetteHolonomy4D (patchBallLinks M r z u_in 1) p := by
    intro p hp
    have hin : mcPlaqStrictlyInBall M r z p = true := (Finset.mem_filter.mp hp).2
    unfold mcPlaqStrictlyInBall at hin
    rw [decide_eq_true_eq] at hin
    rcases hin with ⟨h0, h1, h2⟩
    have hb0 : ballLinkPred M r z (p.1, p.2.1.1) := h0
    have hb0' : ballLinkPred M r z (p.1, p.2.1.2) := h0
    have hb1 : ballLinkPred M r z (shiftSite4D p.1 p.2.1.1, p.2.1.2) := h1
    have hb2 : ballLinkPred M r z (shiftSite4D p.1 p.2.1.2, p.2.1.1) := h2
    unfold plaquetteHolonomy4D patchBallLinks
    simp only [hb0, hb0', hb1, hb2, ↓reduceDIte]
  refine ⟨hdisj, hunion, hint_indep, ?_⟩
  have hext_eq : extWilsonBoltzmann G s β M r z (patchBallLinks M r z u_in W) =
      extWilsonBoltzmann G s β M r z W := by
    unfold extWilsonBoltzmann
    congr 2
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hnot : ¬ (plaqTouchesBall M r z p = true) := (Finset.mem_filter.mp hp).2
    unfold plaqTouchesBall at hnot
    rw [decide_eq_true_eq] at hnot
    push Not at hnot
    rcases hnot with ⟨h0, h1, h2⟩
    have hn0 : ¬ ballLinkPred M r z (p.1, p.2.1.1) := not_le.mpr h0
    have hn0' : ¬ ballLinkPred M r z (p.1, p.2.1.2) := not_le.mpr h0
    have hn1 : ¬ ballLinkPred M r z (shiftSite4D p.1 p.2.1.1, p.2.1.2) := not_le.mpr h1
    have hn2 : ¬ ballLinkPred M r z (shiftSite4D p.1 p.2.1.2, p.2.1.1) := not_le.mpr h2
    congr 1
    unfold plaquetteHolonomy4D patchBallLinks
    simp only [hn0, hn0', hn1, hn2, ↓reduceDIte]
  unfold wilsonBoltzmann4D wilsonAction4D
  rw [← hext_eq]
  unfold extWilsonBoltzmann
  rw [← Real.exp_add]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun p ↦ plaqTouchesBall M r z p = true), ← hunion, Finset.sum_union hdisj]
  unfold mcIntBulkAction mcCollarBndAction
  have hsum_in : (∑ p ∈ mcStrictIntBallPlaqs M r z,
        s (plaquetteHolonomy4D (patchBallLinks M r z u_in W) p)) =
      ∑ p ∈ mcStrictIntBallPlaqs M r z,
        s (plaquetteHolonomy4D (patchBallLinks M r z u_in 1) p) :=
    Finset.sum_congr rfl fun p hp ↦ by rw [hint_indep p hp]
  rw [hsum_in]
  ring

private lemma mc_collarBoundaryPlaqs_shell_and_card_cubic_le
    (M r : ℕ) [NeZero M] (z : Site4D (cube4 M)) :
    (∀ p ∈ mcCollarBoundaryPlaqs M r z,
      r ≤ torusInfDist M z p.1 ∧ torusInfDist M z p.1 ≤ r + 1) ∧
    (mcCollarBoundaryPlaqs M r z).card ≤ 768 * (r + 2) ^ 3 := by
  have hshell : ∀ p ∈ mcCollarBoundaryPlaqs M r z,
      r ≤ torusInfDist M z p.1 ∧ torusInfDist M z p.1 ≤ r + 1 := by
    intro p hp
    have hcb : mcPlaqCollarBnd M r z p = true := (Finset.mem_filter.mp hp).2
    unfold mcPlaqCollarBnd at hcb
    rw [Bool.and_eq_true, Bool.not_eq_true'] at hcb
    rcases hcb with ⟨htouch, hnot_in⟩
    unfold plaqTouchesBall at htouch
    rw [decide_eq_true_eq] at htouch
    have hle_r1 : torusInfDist M z p.1 ≤ r + 1 := by
      rcases htouch with h0 | h1 | h2
      · omega
      · have hs := torusInfDist_shiftSite4D_le_one p.1 p.2.1.1
        rw [torusInfDist_symm] at hs
        have htr := torusInfDist_triangle z (shiftSite4D p.1 p.2.1.1) p.1
        omega
      · have hs := torusInfDist_shiftSite4D_le_one p.1 p.2.1.2
        rw [torusInfDist_symm] at hs
        have htr := torusInfDist_triangle z (shiftSite4D p.1 p.2.1.2) p.1
        omega
    have hge_r : r ≤ torusInfDist M z p.1 := by
      by_contra hlt
      have hr1 : torusInfDist M z p.1 + 1 ≤ r := by omega
      have hs1 : torusInfDist M z (shiftSite4D p.1 p.2.1.1) ≤ r :=
        (torusInfDist_triangle z p.1 _).trans
          ((Nat.add_le_add_left (torusInfDist_shiftSite4D_le_one p.1 p.2.1.1) _).trans hr1)
      have hs2 : torusInfDist M z (shiftSite4D p.1 p.2.1.2) ≤ r :=
        (torusInfDist_triangle z p.1 _).trans
          ((Nat.add_le_add_left (torusInfDist_shiftSite4D_le_one p.1 p.2.1.2) _).trans hr1)
      have hin : mcPlaqStrictlyInBall M r z p = true := by
        unfold mcPlaqStrictlyInBall
        rw [decide_eq_true_eq]
        exact ⟨by omega, hs1, hs2⟩
      rw [hin] at hnot_in
      exact Bool.false_ne_true hnot_in.symm
    exact ⟨hge_r, hle_r1⟩
  refine ⟨hshell, ?_⟩
  let Param :=
    {pq : Fin 4 × Fin 4 // pq.1 < pq.2} × Fin 4 × Bool × Bool ×
      (Fin 3 → Bool × Fin (r + 2))
  let z_c (ν : Fin 4) : ZMod M := z ν
  let decodeCoord (zμ : ZMod M) (sgn : Bool) (d : ℕ) : ZMod M :=
    if sgn then zμ + (d : ZMod M) else zμ - (d : ZMod M)
  let mkPlaq (q : Param) : Plaquette4D (cube4 M) :=
    let pq := q.1
    let μ₀ := q.2.1
    let d_bit := q.2.2.1
    let sgn₀ := q.2.2.2.1
    let rest := q.2.2.2.2
    let base : Site4D (cube4 M) := fun ν ↦
      if h : ν = μ₀ then
        decodeCoord (z_c μ₀) sgn₀ (if d_bit then r + 1 else r)
      else
        let j := Classical.choose (mc_fin4_succAbove_surj_ne μ₀ ν h)
        decodeCoord (z_c ν) (rest j).1 (rest j).2.1
    (base, pq)
  have hsub : mcCollarBoundaryPlaqs M r z ⊆ Finset.univ.image mkPlaq := by
    intro p hp
    obtain ⟨hge_r, hle_r1⟩ := hshell p hp
    rcases p with ⟨x, pq⟩
    let x_c (ν : Fin 4) : ZMod M := x ν
    have hex_sup : ∃ μ₀ ∈ (Finset.univ : Finset (Fin 4)),
        Finset.univ.sup (fun ν : Fin 4 ↦ torusCoordDist M (z ν) (x ν)) =
          torusCoordDist M (z μ₀) (x μ₀) :=
      Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        (fun ν : Fin 4 ↦ torusCoordDist M (z ν) (x ν))
    obtain ⟨μ₀, _, hμ₀_eq⟩ := hex_sup
    have hd₀_bounds : r ≤ torusCoordDist M (z μ₀) (x μ₀) ∧
        torusCoordDist M (z μ₀) (x μ₀) ≤ r + 1 := by
      change r ≤ torusInfDist M z x at hge_r
      change torusInfDist M z x ≤ r + 1 at hle_r1
      unfold torusInfDist at hge_r hle_r1
      rw [hμ₀_eq] at hge_r hle_r1
      exact ⟨hge_r, hle_r1⟩
    have hd_all : ∀ ν : Fin 4, torusCoordDist M (z ν) (x ν) < r + 2 := by
      intro ν
      have hle_sup : torusCoordDist M (z ν) (x ν) ≤ torusInfDist M z x :=
        Finset.le_sup (f := fun α : Fin 4 ↦ torusCoordDist M (z α) (x α)) (Finset.mem_univ ν)
      change torusInfDist M z x ≤ r + 1 at hle_r1
      omega
    let d_bit : Bool := decide (torusCoordDist M (z μ₀) (x μ₀) = r + 1)
    have hd₀_eq : (if d_bit then r + 1 else r) = torusCoordDist M (z μ₀) (x μ₀) := by
      by_cases h : torusCoordDist M (z μ₀) (x μ₀) = r + 1
      · simp only [d_bit, decide_eq_true h, ↓reduceIte, h]
      · simp only [d_bit, decide_eq_false h, Bool.false_eq_true, ↓reduceIte]
        omega
    let sgnOf (ν : Fin 4) : Bool :=
      decide (x_c ν = z_c ν + (torusCoordDist M (z ν) (x ν) : ZMod M))
    have hdec_eq : ∀ ν : Fin 4,
        decodeCoord (z_c ν) (sgnOf ν) (torusCoordDist M (z ν) (x ν)) = x_c ν := by
      intro ν
      by_cases h : x_c ν = z_c ν + (torusCoordDist M (z ν) (x ν) : ZMod M)
      · simp only [decodeCoord, sgnOf, decide_eq_true h, ↓reduceIte, h]
      · simp only [decodeCoord, sgnOf, decide_eq_false h, Bool.false_eq_true, ↓reduceIte]
        rcases mc_zmod_eq_add_or_sub_of_torusCoordDist (z_c ν) (x_c ν) with hp_eq | hm_eq
        · exact absurd hp_eq h
        · exact hm_eq.symm
    let rest : Fin 3 → Bool × Fin (r + 2) := fun j ↦
      let ν := μ₀.succAbove j
      (sgnOf ν, ⟨torusCoordDist M (z ν) (x ν), hd_all ν⟩)
    refine Finset.mem_image.mpr ⟨(pq, μ₀, d_bit, sgnOf μ₀, rest), Finset.mem_univ _, ?_⟩
    dsimp only [mkPlaq]
    congr 1
    funext ν
    by_cases hν : ν = μ₀
    · subst hν
      simp only [↓reduceDIte, hd₀_eq]
      exact hdec_eq ν
    · simp only [hν, ↓reduceDIte]
      set j := Classical.choose (mc_fin4_succAbove_surj_ne μ₀ ν hν)
      have hj : μ₀.succAbove j = ν := Classical.choose_spec (mc_fin4_succAbove_surj_ne μ₀ ν hν)
      dsimp only [rest]
      rw [hj]
      exact hdec_eq ν
  have hcard_pl : Fintype.card {pq : Fin 4 × Fin 4 // pq.1 < pq.2} = 6 := by decide
  have hcard_param : Fintype.card Param = 768 * (r + 2) ^ 3 := by
    dsimp [Param]
    simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, Fintype.card_bool, hcard_pl,
      Finset.prod_const, Finset.card_univ]
    ring
  calc (mcCollarBoundaryPlaqs M r z).card
      ≤ (Finset.univ.image mkPlaq).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset Param).card := Finset.card_image_le
    _ = 768 * (r + 2) ^ 3 := by rw [Finset.card_univ, hcard_param]

private lemma mc_hasDerivAt_duhamel_weighted_integral {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {A_base ΔS X : Ω → ℝ}
    (hA_m : AEStronglyMeasurable A_base μ)
    (hΔ_m : AEStronglyMeasurable ΔS μ)
    (hX_m : AEStronglyMeasurable X μ)
    {B_A B_Δ B_X : ℝ}
    (hA_b : ∀ ω, |A_base ω| ≤ B_A)
    (hΔ_b : ∀ ω, |ΔS ω| ≤ B_Δ)
    (hX_b : ∀ ω, |X ω| ≤ B_X)
    (t₀ : ℝ) :
    Integrable (fun ω : Ω ↦ Real.exp (A_base ω + t₀ * ΔS ω) * X ω) μ ∧
    HasDerivAt (fun t : ℝ ↦ ∫ ω : Ω, Real.exp (A_base ω + t * ΔS ω) * X ω ∂μ)
      (∫ ω : Ω, Real.exp (A_base ω + t₀ * ΔS ω) * X ω * ΔS ω ∂μ) t₀ := by
  obtain ⟨ω₀, -⟩ := MeasureTheory.nonempty_of_measure_ne_zero
    (μ := μ) (s := Set.univ) (by simp)
  have hBA_nn : 0 ≤ B_A := (abs_nonneg (A_base ω₀)).trans (hA_b ω₀)
  have hBΔ_nn : 0 ≤ B_Δ := (abs_nonneg (ΔS ω₀)).trans (hΔ_b ω₀)
  have hBX_nn : 0 ≤ B_X := (abs_nonneg (X ω₀)).trans (hX_b ω₀)
  have hint_t : ∀ t : ℝ, Integrable (fun ω : Ω ↦ Real.exp (A_base ω + t * ΔS ω) * X ω) μ := by
    intro t
    set C_t : ℝ := Real.exp (B_A + |t| * B_Δ) * B_X
    have hm_t : AEStronglyMeasurable (fun ω : Ω ↦ Real.exp (A_base ω + t * ΔS ω) * X ω) μ :=
      (Real.continuous_exp.comp_aestronglyMeasurable
        (hA_m.add (hΔ_m.const_mul t))).mul hX_m
    refine (integrable_const C_t).mono' hm_t (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have harg : A_base ω + t * ΔS ω ≤ B_A + |t| * B_Δ := by
      have h1 : A_base ω ≤ B_A := (le_abs_self _).trans (hA_b ω)
      have h2 : t * ΔS ω ≤ |t| * B_Δ :=
        (le_abs_self _).trans ((abs_mul t (ΔS ω)).le.trans
          (mul_le_mul_of_nonneg_left (hΔ_b ω) (abs_nonneg t)))
      linarith
    exact mul_le_mul (Real.exp_le_exp.mpr harg) (hX_b ω) (abs_nonneg _) (Real.exp_pos _).le
  refine ⟨hint_t t₀, ?_⟩
  set C_dom : ℝ := Real.exp (B_A + (|t₀| + 1) * B_Δ) * B_X * B_Δ
  have hF_meas : ∀ᶠ t : ℝ in 𝓝 t₀,
      AEStronglyMeasurable (fun ω : Ω ↦ Real.exp (A_base ω + t * ΔS ω) * X ω) μ :=
    Eventually.of_forall fun t ↦ (hint_t t).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable
      (fun ω : Ω ↦ Real.exp (A_base ω + t₀ * ΔS ω) * X ω * ΔS ω) μ :=
    (hint_t t₀).aestronglyMeasurable.mul hΔ_m
  have h_bound : ∀ᵐ ω : Ω ∂μ, ∀ t ∈ Metric.ball t₀ 1,
      ‖Real.exp (A_base ω + t * ΔS ω) * X ω * ΔS ω‖ ≤ C_dom := by
    refine Eventually.of_forall fun ω t ht ↦ ?_
    rw [Metric.mem_ball, Real.dist_eq] at ht
    have ht_abs : |t| ≤ |t₀| + 1 := by
      have h1 := abs_sub_abs_le_abs_sub t t₀
      linarith
    have harg : A_base ω + t * ΔS ω ≤ B_A + (|t₀| + 1) * B_Δ := by
      have h1 : A_base ω ≤ B_A := (le_abs_self _).trans (hA_b ω)
      have h2 : t * ΔS ω ≤ (|t₀| + 1) * B_Δ :=
        (le_abs_self _).trans ((abs_mul t (ΔS ω)).le.trans
          (mul_le_mul ht_abs (hΔ_b ω) (abs_nonneg _) (by positivity)))
      linarith
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul
      (mul_le_mul (Real.exp_le_exp.mpr harg) (hX_b ω) (abs_nonneg _) (Real.exp_pos _).le)
      (hΔ_b ω) (abs_nonneg _) (by positivity)
  have h_diff : ∀ᵐ ω : Ω ∂μ, ∀ t ∈ Metric.ball t₀ 1,
      HasDerivAt (fun s : ℝ ↦ Real.exp (A_base ω + s * ΔS ω) * X ω)
        (Real.exp (A_base ω + t * ΔS ω) * X ω * ΔS ω) t := by
    refine Eventually.of_forall fun ω t _ ↦ ?_
    have hlin : HasDerivAt (fun s : ℝ ↦ A_base ω + s * ΔS ω) (ΔS ω) t := by
      have hm : HasDerivAt (fun s : ℝ ↦ s * ΔS ω) (1 * ΔS ω) t :=
        (hasDerivAt_id t).mul_const (ΔS ω)
      exact (hm.const_add (A_base ω)).congr_deriv (one_mul _)
    exact (hlin.exp.mul_const (X ω)).congr_deriv (by ring)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := fun (t : ℝ) (ω : Ω) ↦ Real.exp (A_base ω + t * ΔS ω) * X ω)
    (F' := fun (t : ℝ) (ω : Ω) ↦ Real.exp (A_base ω + t * ΔS ω) * X ω * ΔS ω)
    (x₀ := t₀) (bound := fun _ ↦ C_dom)
    (Metric.ball_mem_nhds t₀ one_pos)
    hF_meas (hint_t t₀) hF'_meas h_bound (integrable_const C_dom) h_diff).2

private lemma mc_hasDerivAt_duhamelExpect_eq_cov {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {A_base ΔS Ψ : Ω → ℝ}
    (hA_m : AEStronglyMeasurable A_base μ)
    (hΔ_m : AEStronglyMeasurable ΔS μ)
    (hΨ_m : AEStronglyMeasurable Ψ μ)
    {B_A B_Δ B_Ψ : ℝ}
    (hA_b : ∀ ω, |A_base ω| ≤ B_A)
    (hΔ_b : ∀ ω, |ΔS ω| ≤ B_Δ)
    (hΨ_b : ∀ ω, |Ψ ω| ≤ B_Ψ) :
    (∀ t : ℝ, 0 < mcDuhamelPartition μ A_base ΔS t) ∧
    (∀ t : ℝ, HasDerivAt (mcDuhamelExpect μ A_base ΔS Ψ)
      (mcDuhamelCov μ A_base ΔS Ψ t) t) ∧
    Continuous (mcDuhamelCov μ A_base ΔS Ψ) ∧
    mcDuhamelExpect μ A_base ΔS Ψ 1 - mcDuhamelExpect μ A_base ΔS Ψ 0 =
      ∫ t in (0 : ℝ)..1, mcDuhamelCov μ A_base ΔS Ψ t := by
  obtain ⟨ω₀, -⟩ := MeasureTheory.nonempty_of_measure_ne_zero
    (μ := μ) (s := Set.univ) (by simp)
  have hZ_pos : ∀ t : ℝ, 0 < mcDuhamelPartition μ A_base ΔS t := by
    intro t
    have hint1 := (mc_hasDerivAt_duhamel_weighted_integral μ (X := fun _ ↦ (1 : ℝ))
      hA_m hΔ_m aestronglyMeasurable_const hA_b hΔ_b (B_X := 1) (fun _ ↦ by norm_num) t).1
    have hint : Integrable (fun ω : Ω ↦ Real.exp (A_base ω + t * ΔS ω)) μ := by
      simpa using hint1
    set c_lo : ℝ := Real.exp (-(B_A + |t| * B_Δ))
    have hpt_ge : ∀ ω : Ω, c_lo ≤ Real.exp (A_base ω + t * ΔS ω) := fun ω ↦ by
      refine Real.exp_le_exp.mpr ?_
      have h1 : -B_A ≤ A_base ω := neg_le_of_abs_le (hA_b ω)
      have ha : |t * ΔS ω| ≤ |t| * B_Δ := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hΔ_b ω) (abs_nonneg t)
      have h2 : -(|t| * B_Δ) ≤ t * ΔS ω := neg_le_of_abs_le ha
      linarith
    have hle := integral_mono (integrable_const c_lo) hint hpt_ge
    rw [integral_const, probReal_univ, one_smul] at hle
    exact lt_of_lt_of_le (Real.exp_pos _) hle
  let N_fn : ℝ → ℝ := fun t ↦ ∫ ω : Ω, Real.exp (A_base ω + t * ΔS ω) * Ψ ω ∂μ
  let Z_fn : ℝ → ℝ := mcDuhamelPartition μ A_base ΔS
  let N'_fn : ℝ → ℝ := fun t ↦ ∫ ω : Ω, Real.exp (A_base ω + t * ΔS ω) * (Ψ * ΔS) ω ∂μ
  let Z'_fn : ℝ → ℝ := fun t ↦ ∫ ω : Ω, Real.exp (A_base ω + t * ΔS ω) * ΔS ω ∂μ
  have hdN : ∀ t : ℝ, HasDerivAt N_fn (N'_fn t) t := by
    intro t
    have h1 := (mc_hasDerivAt_duhamel_weighted_integral μ hA_m hΔ_m hΨ_m
      hA_b hΔ_b hΨ_b t).2
    refine h1.congr_deriv ?_
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [Pi.mul_apply]; ring
  have hdZ : ∀ t : ℝ, HasDerivAt Z_fn (Z'_fn t) t := by
    intro t
    have h1 := (mc_hasDerivAt_duhamel_weighted_integral μ (X := fun _ ↦ (1 : ℝ))
      hA_m hΔ_m aestronglyMeasurable_const hA_b hΔ_b (B_X := 1) (fun _ ↦ by norm_num) t).2
    unfold Z_fn mcDuhamelPartition
    simpa only [mul_one, Z'_fn] using h1
  have hΨΔ_b : ∀ ω, |(Ψ * ΔS) ω| ≤ B_Ψ * B_Δ := fun ω ↦ by
    dsimp only [Pi.mul_apply]
    rw [abs_mul]
    exact mul_le_mul (hΨ_b ω) (hΔ_b ω) (abs_nonneg _)
      ((abs_nonneg (Ψ ω₀)).trans (hΨ_b ω₀))
  have hdN' : ∀ t : ℝ, DifferentiableAt ℝ N'_fn t := fun t ↦
    ((mc_hasDerivAt_duhamel_weighted_integral μ hA_m hΔ_m (hΨ_m.mul hΔ_m)
      hA_b hΔ_b hΨΔ_b t).2).differentiableAt
  have hdZ' : ∀ t : ℝ, DifferentiableAt ℝ Z'_fn t := fun t ↦
    ((mc_hasDerivAt_duhamel_weighted_integral μ hA_m hΔ_m hΔ_m
      hA_b hΔ_b hΔ_b t).2).differentiableAt
  have hcov_eq_quot : ∀ t : ℝ,
      mcDuhamelCov μ A_base ΔS Ψ t =
        (N'_fn t * Z_fn t - N_fn t * Z'_fn t) / (Z_fn t) ^ 2 := by
    intro t
    have hZt_pos : 0 < Z_fn t := hZ_pos t
    set mΨ := mcDuhamelExpect μ A_base ΔS Ψ t
    set mΔ := mcDuhamelExpect μ A_base ΔS ΔS t
    unfold mcDuhamelCov mcDuhamelCovPair
    rw [mcDuhamelExpect]
    have hi_ΨΔ : Integrable
        (fun ω : Ω ↦ Real.exp (A_base ω + t * ΔS ω) * (Ψ * ΔS) ω) μ :=
      (mc_hasDerivAt_duhamel_weighted_integral μ hA_m hΔ_m (hΨ_m.mul hΔ_m)
        hA_b hΔ_b hΨΔ_b t).1
    have hi_Ψ : Integrable (fun ω : Ω ↦ Real.exp (A_base ω + t * ΔS ω) * Ψ ω) μ :=
      (mc_hasDerivAt_duhamel_weighted_integral μ hA_m hΔ_m hΨ_m hA_b hΔ_b hΨ_b t).1
    have hi_Δ : Integrable (fun ω : Ω ↦ Real.exp (A_base ω + t * ΔS ω) * ΔS ω) μ :=
      (mc_hasDerivAt_duhamel_weighted_integral μ hA_m hΔ_m hΔ_m hA_b hΔ_b hΔ_b t).1
    have hi_1 : Integrable (fun ω : Ω ↦ Real.exp (A_base ω + t * ΔS ω)) μ := by
      have h := (mc_hasDerivAt_duhamel_weighted_integral μ (X := fun _ ↦ (1 : ℝ))
        hA_m hΔ_m aestronglyMeasurable_const hA_b hΔ_b (B_X := 1) (fun _ ↦ by norm_num) t).1
      simpa using h
    let f1 : Ω → ℝ := fun ω ↦ Real.exp (A_base ω + t * ΔS ω) * (Ψ * ΔS) ω
    let f2 : Ω → ℝ := fun ω ↦ mΔ * (Real.exp (A_base ω + t * ΔS ω) * Ψ ω)
    let f3 : Ω → ℝ := fun ω ↦ mΨ * (Real.exp (A_base ω + t * ΔS ω) * ΔS ω)
    let f4 : Ω → ℝ := fun ω ↦ (mΨ * mΔ) * Real.exp (A_base ω + t * ΔS ω)
    have hf1 : Integrable f1 μ := hi_ΨΔ
    have hf2 : Integrable f2 μ := hi_Ψ.const_mul mΔ
    have hf3 : Integrable f3 μ := hi_Δ.const_mul mΨ
    have hf4 : Integrable f4 μ := hi_1.const_mul (mΨ * mΔ)
    have hint_eq : (∫ ω : Ω, Real.exp (A_base ω + t * ΔS ω) * ((Ψ ω - mΨ) * (ΔS ω - mΔ)) ∂μ) =
        N'_fn t - mΔ * N_fn t - mΨ * Z'_fn t + (mΨ * mΔ) * Z_fn t := by
      have hpt : (fun ω : Ω ↦ Real.exp (A_base ω + t * ΔS ω) * ((Ψ ω - mΨ) * (ΔS ω - mΔ))) =
          fun ω : Ω ↦ ((f1 ω - f2 ω) - f3 ω) + f4 ω := by
        funext ω
        dsimp only [f1, f2, f3, f4, Pi.mul_apply]
        ring
      have h12 : Integrable (fun ω : Ω ↦ f1 ω - f2 ω) μ := hf1.sub hf2
      have h123 : Integrable (fun ω : Ω ↦ (f1 ω - f2 ω) - f3 ω) μ := h12.sub hf3
      rw [hpt, integral_add h123 hf4, integral_sub h12 hf3, integral_sub hf1 hf2]
      dsimp only [f1, f2, f3, f4]
      rw [integral_const_mul, integral_const_mul, integral_const_mul]
      rfl
    change (∫ ω : Ω, Real.exp (A_base ω + t * ΔS ω) * ((Ψ ω - mΨ) * (ΔS ω - mΔ)) ∂μ) /
        Z_fn t = _
    rw [hint_eq]
    have hmΨ_eq : mΨ = N_fn t / Z_fn t := rfl
    have hmΔ_eq : mΔ = Z'_fn t / Z_fn t := rfl
    rw [hmΨ_eq, hmΔ_eq]
    field_simp [hZt_pos.ne']
    ring
  have hd_exp : ∀ t : ℝ, HasDerivAt (mcDuhamelExpect μ A_base ΔS Ψ)
      (mcDuhamelCov μ A_base ΔS Ψ t) t := by
    intro t
    rw [hcov_eq_quot t]
    exact (hdN t).div (hdZ t) (hZ_pos t).ne'
  have hcont_cov : Continuous (mcDuhamelCov μ A_base ΔS Ψ) := by
    have hfun : mcDuhamelCov μ A_base ΔS Ψ =
        fun t ↦ (N'_fn t * Z_fn t - N_fn t * Z'_fn t) / (Z_fn t) ^ 2 :=
      funext hcov_eq_quot
    rw [hfun]
    have hcN : Continuous N_fn :=
      Differentiable.continuous (fun t ↦ (hdN t).differentiableAt)
    have hcZ : Continuous Z_fn :=
      Differentiable.continuous (fun t ↦ (hdZ t).differentiableAt)
    have hcN' : Continuous N'_fn := Differentiable.continuous hdN'
    have hcZ' : Continuous Z'_fn := Differentiable.continuous hdZ'
    exact ((hcN'.mul hcZ).sub (hcN.mul hcZ')).div (hcZ.pow 2)
      fun t ↦ pow_ne_zero 2 (hZ_pos t).ne'
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hd_exp t) (hcont_cov.intervalIntegrable 0 1)
  exact ⟨hZ_pos, hd_exp, hcont_cov, hftc.symm⟩

private lemma mc_duhamelExpect_finset_sum
    {Ω ι : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {A_base ΔS : Ω → ℝ} (hc_A : Continuous A_base) (hc_Δ : Continuous ΔS)
    (S : Finset ι) {F : ι → Ω → ℝ} (hc_F : ∀ i ∈ S, Continuous (F i)) (t : ℝ) :
    mcDuhamelExpect μ A_base ΔS (fun ω ↦ ∑ i ∈ S, F i ω) t =
      ∑ i ∈ S, mcDuhamelExpect μ A_base ΔS (F i) t := by
  unfold mcDuhamelExpect
  have hc_w : Continuous (fun ω ↦ Real.exp (A_base ω + t * ΔS ω)) :=
    Real.continuous_exp.comp (hc_A.add (continuous_const.mul hc_Δ))
  have hpt : (fun ω ↦ Real.exp (A_base ω + t * ΔS ω) * ∑ i ∈ S, F i ω) =
      fun ω ↦ ∑ i ∈ S, Real.exp (A_base ω + t * ΔS ω) * F i ω :=
    funext fun ω ↦ Finset.mul_sum S (fun i ↦ F i ω) _
  have hint : ∀ i ∈ S, Integrable (fun ω ↦ Real.exp (A_base ω + t * ΔS ω) * F i ω) μ :=
    fun i hi ↦ (hc_w.mul (hc_F i hi)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [hpt, integral_finsetSum S hint, Finset.sum_div]

private lemma mc_duhamelCovPair_finset_sum_right
    {Ω ι : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {A_base ΔS X : Ω → ℝ} (hc_A : Continuous A_base) (hc_Δ : Continuous ΔS)
    (hc_X : Continuous X) (S : Finset ι) {Y : ι → Ω → ℝ}
    (hc_Y : ∀ i ∈ S, Continuous (Y i)) (t : ℝ) :
    mcDuhamelCovPair μ A_base ΔS X (fun ω ↦ ∑ i ∈ S, Y i ω) t =
      ∑ i ∈ S, mcDuhamelCovPair μ A_base ΔS X (Y i) t := by
  have hmY := mc_duhamelExpect_finset_sum μ hc_A hc_Δ S hc_Y t
  unfold mcDuhamelCovPair
  dsimp only
  rw [hmY]
  have hpt : (fun ω ↦ (X ω - mcDuhamelExpect μ A_base ΔS X t) *
        ((∑ i ∈ S, Y i ω) - ∑ i ∈ S, mcDuhamelExpect μ A_base ΔS (Y i) t)) =
      fun ω ↦ ∑ i ∈ S,
        (X ω - mcDuhamelExpect μ A_base ΔS X t) *
          (Y i ω - mcDuhamelExpect μ A_base ΔS (Y i) t) := by
    funext ω
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  rw [hpt]
  exact mc_duhamelExpect_finset_sum μ hc_A hc_Δ S
    (fun i hi ↦ (hc_X.sub continuous_const).mul ((hc_Y i hi).sub continuous_const)) t

/-- Uniform `1 / 2` probability measure on `Bool` for the positive Duhamel covariance control. -/
def mcBoolUniformMeasure : Measure Bool :=
  ENNReal.ofReal (1 / 2) • (Measure.dirac false + Measure.dirac true)

/-- Positive Duhamel covariance control on `Bool`: while constant observables have
    `mcDuhamelCov = 0`, the indicator `b ↦ if b then 1 else 0` has exact covariance `1 / 4 > 0`
    at `t = 0`. -/
theorem mcDuhamelCov_bool_half_eq_quarter :
    mcDuhamelCov mcBoolUniformMeasure (fun _ ↦ 0)
        (fun b : Bool ↦ if b then (1 : ℝ) else 0)
        (fun b : Bool ↦ if b then (1 : ℝ) else 0) 0 = 1 / 4 ∧
    0 < mcDuhamelCov mcBoolUniformMeasure (fun _ ↦ 0)
        (fun b : Bool ↦ if b then (1 : ℝ) else 0)
        (fun b : Bool ↦ if b then (1 : ℝ) else 0) 0 := by
  have hint_eval : ∀ g : Bool → ℝ,
      (∫ b : Bool, g b ∂mcBoolUniformMeasure) = (1 / 2 : ℝ) * (g false + g true) := by
    intro g
    unfold mcBoolUniformMeasure
    have hd_f : Integrable g (Measure.dirac false) := integrable_dirac (by simp)
    have hd_t : Integrable g (Measure.dirac true) := integrable_dirac (by simp)
    rw [integral_smul_measure, integral_add_measure hd_f hd_t,
      integral_dirac, integral_dirac, smul_eq_mul,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hval : mcDuhamelCov mcBoolUniformMeasure (fun _ ↦ 0)
      (fun b : Bool ↦ if b then (1 : ℝ) else 0)
      (fun b : Bool ↦ if b then (1 : ℝ) else 0) 0 = 1 / 4 := by
    unfold mcDuhamelCov mcDuhamelCovPair mcDuhamelExpect mcDuhamelPartition
    simp only [zero_mul, add_zero, Real.exp_zero, one_mul]
    rw [hint_eval, hint_eval, hint_eval]
    norm_num
  exact And.intro hval (by rw [hval]; norm_num)

private lemma mc_continuous_patchBallLinks_in {G : Type*} [TopologicalSpace G]
    (M r : ℕ) (z : Site4D (cube4 M)) (W : Link4D (cube4 M) → G) :
    Continuous (fun u_in : Subtype (ballLinkPred M r z) → G ↦ patchBallLinks M r z u_in W) := by
  refine continuous_pi fun e ↦ ?_
  unfold patchBallLinks
  by_cases he : ballLinkPred M r z e
  · simp only [he, ↓reduceDIte]
    exact continuous_apply (⟨e, he⟩ : Subtype (ballLinkPred M r z))
  · simp only [he, ↓reduceDIte]
    exact continuous_const

/-- **`MCUV1a` (`mcBallCondExpect_sub_eq_duhamel_collarCov_of_radius` — zero open hypotheses):**
    Arbitrary-radius curved non-abelian 4D Haar–Wilson Duhamel collar covariance identity:
    1. `(mcCollarBoundaryPlaqs M r z).card ≤ 768 * (r + 2) ^ 3` (`O(r³)` surface area) and every
       collar plaquette lies in `r ≤ torusInfDist M z p.1 ≤ r + 1`;
    2. For **any** locality radius `r_loc : ℕ`, **any** ball radius `r` with `r_loc + 1 ≤ r`, and
       **any** `SiteNear4D (cube4 M) r_loc z`-local continuous observable `Φ` (covering all four
       summands of `FullChannelIdx4D` at `r_loc = channelLocalityRadius4D r_0pp P.r_mix α m`),
       `ballCondExpect G s β M r z Φ W₁ - ballCondExpect G s β M r z Φ W₀ =
       ∫ t in (0 : ℝ)..1, ∑ p ∈ mcCollarBoundaryPlaqs M r z,
         mcDuhamelSinglePlaqCollarCov G s β M r z Φ W₀ W₁ p t`
       (cancelling all `O(r⁴)` strictly interior bulk plaquettes identically!);
    3. Two-sided Duhamel control: constant observables have `mcDuhamelCov = 0`, paired with
       `mcDuhamelCov_bool_half_eq_quarter` (`= 1 / 4 > 0`). -/
theorem mcBallCondExpect_sub_eq_duhamel_collarCov_of_radius
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (M r_loc r : ℕ) [NeZero M]
    (hr : r_loc + 1 ≤ r)
    (z : Site4D (cube4 M))
    {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ_cont : Continuous Φ)
    (hΦ_loc : ∀ U V : Link4D (cube4 M) → G,
      (∀ e : Link4D (cube4 M), SiteNear4D (cube4 M) r_loc z e.1 → U e = V e) → Φ U = Φ V)
    (W₀ W₁ : Link4D (cube4 M) → G) :
    (mcCollarBoundaryPlaqs M r z).card ≤ 768 * (r + 2) ^ 3 ∧
    mcDuhamelCollarExpect G s β M r z Φ W₀ W₁ 0 = ballCondExpect G s β M r z Φ W₀ ∧
    mcDuhamelCollarExpect G s β M r z Φ W₀ W₁ 1 = ballCondExpect G s β M r z Φ W₁ ∧
    ballCondExpect G s β M r z Φ W₁ - ballCondExpect G s β M r z Φ W₀ =
      (∫ t in (0 : ℝ)..1, ∑ p ∈ mcCollarBoundaryPlaqs M r z,
        mcDuhamelSinglePlaqCollarCov G s β M r z Φ W₀ W₁ p t) ∧
    (∀ (c₀ t : ℝ),
      mcDuhamelCov (ballLinkHaar G M r z) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ c₀) t = 0) := by
  have hcard := (mc_collarBoundaryPlaqs_shell_and_card_cubic_le M r z).2
  let μ := ballLinkHaar G M r z
  have _ : IsProbabilityMeasure μ := by dsimp [μ, ballLinkHaar]; infer_instance
  have hΦ_indep : ∀ (u_in : Subtype (ballLinkPred M r z) → G) (W : Link4D (cube4 M) → G),
      Φ (patchBallLinks M r z u_in W) = Φ (patchBallLinks M r z u_in 1) := by
    intro u_in W
    refine hΦ_loc _ _ fun e he_near ↦ ?_
    have hd_le : torusInfDist M z e.1 ≤ r :=
      (siteNear4D_imp_torusInfDist_le he_near).trans (by omega)
    have hb : ballLinkPred M r z e := hd_le
    unfold patchBallLinks
    simp only [hb, ↓reduceDIte]
  let A_base : (Subtype (ballLinkPred M r z) → G) → ℝ := fun u_in ↦
    mcIntBulkAction G s β M r z u_in + mcCollarBndAction G s β M r z W₀ u_in
  let ΔS : (Subtype (ballLinkPred M r z) → G) → ℝ := fun u_in ↦
    mcCollarBndAction G s β M r z W₁ u_in - mcCollarBndAction G s β M r z W₀ u_in
  let Ψ : (Subtype (ballLinkPred M r z) → G) → ℝ := fun u_in ↦ Φ (patchBallLinks M r z u_in 1)
  have hc_int : Continuous (mcIntBulkAction G s β M r z) := by
    unfold mcIntBulkAction
    exact continuous_const.mul (continuous_finsetSum _ fun p _ ↦
      hs.comp ((continuous_plaquetteHolonomy4D G p).comp (mc_continuous_patchBallLinks_in M r z 1)))
  have hc_col : ∀ W, Continuous (mcCollarBndAction G s β M r z W) := fun W ↦ by
    unfold mcCollarBndAction
    exact continuous_const.mul (continuous_finsetSum _ fun p _ ↦
      hs.comp ((continuous_plaquetteHolonomy4D G p).comp (mc_continuous_patchBallLinks_in M r z W)))
  have hc_A : Continuous A_base := hc_int.add (hc_col W₀)
  have hc_Δ : Continuous ΔS := (hc_col W₁).sub (hc_col W₀)
  have hc_Ψ : Continuous Ψ := hΦ_cont.comp (mc_continuous_patchBallLinks_in M r z 1)
  obtain ⟨B_A, hBA⟩ := isCompact_univ.exists_bound_of_continuousOn hc_A.continuousOn
  obtain ⟨B_Δ, hBΔ⟩ := isCompact_univ.exists_bound_of_continuousOn hc_Δ.continuousOn
  obtain ⟨B_Ψ, hBΨ⟩ := isCompact_univ.exists_bound_of_continuousOn hc_Ψ.continuousOn
  have hduh := mc_hasDerivAt_duhamelExpect_eq_cov μ
    hc_A.aestronglyMeasurable hc_Δ.aestronglyMeasurable hc_Ψ.aestronglyMeasurable
    (fun u ↦ by simpa [Real.norm_eq_abs] using hBA u (Set.mem_univ u))
    (fun u ↦ by simpa [Real.norm_eq_abs] using hBΔ u (Set.mem_univ u))
    (fun u ↦ by simpa [Real.norm_eq_abs] using hBΨ u (Set.mem_univ u))
  have hend_eq : ∀ (b : Bool),
      mcDuhamelCollarExpect G s β M r z Φ W₀ W₁ (if b then 1 else 0) =
        ballCondExpect G s β M r z Φ (if b then W₁ else W₀) := by
    intro b
    set W_b := if b then W₁ else W₀
    set E_ext := extWilsonBoltzmann G s β M r z W_b
    have hE_pos : 0 < E_ext := by dsimp [E_ext]; exact Real.exp_pos _
    have hexp_eq : ∀ u_in : Subtype (ballLinkPred M r z) → G,
        wilsonBoltzmann4D s β (patchBallLinks M r z u_in W_b) =
          Real.exp (A_base u_in + (if b then (1 : ℝ) else 0) * ΔS u_in) * E_ext := by
      intro u_in
      rw [(mc_wilsonBoltzmann4D_patchBallLinks_split G s β M r z u_in W_b).2.2.2]
      dsimp only [E_ext]
      congr 1
      cases b <;> { dsimp [A_base, ΔS, W_b]; congr 1; ring }
    unfold mcDuhamelCollarExpect mcDuhamelExpect mcDuhamelPartition
      ballCondExpect ballCondPartition
    have hnum : (∫ u_in, wilsonBoltzmann4D s β (patchBallLinks M r z u_in W_b) *
          Φ (patchBallLinks M r z u_in W_b) ∂μ) =
        (∫ u_in, Real.exp (A_base u_in + (if b then (1 : ℝ) else 0) * ΔS u_in) * Ψ u_in ∂μ) *
          E_ext := by
      have h1 : (fun u_in ↦ wilsonBoltzmann4D s β (patchBallLinks M r z u_in W_b) *
            Φ (patchBallLinks M r z u_in W_b)) =
          fun u_in ↦ (Real.exp (A_base u_in + (if b then (1 : ℝ) else 0) * ΔS u_in) * Ψ u_in) *
            E_ext := by
        funext u_in
        rw [hexp_eq u_in, hΦ_indep u_in W_b]
        dsimp [Ψ]; ring
      rw [h1, integral_mul_const]
    have hden : (∫ u_in, wilsonBoltzmann4D s β (patchBallLinks M r z u_in W_b) ∂μ) =
        (∫ u_in, Real.exp (A_base u_in + (if b then (1 : ℝ) else 0) * ΔS u_in) ∂μ) * E_ext := by
      simp_rw [hexp_eq]
      exact integral_mul_const _ _
    dsimp only [μ, A_base, ΔS, Ψ] at hnum hden
    rw [hnum, hden]
    exact (mul_div_mul_right _ _ hE_pos.ne').symm
  have he0 := hend_eq false
  simp only [Bool.false_eq_true, ↓reduceIte] at he0
  have he1 := hend_eq true
  simp only [↓reduceIte] at he1
  have hconst0 : ∀ (c₀ t : ℝ),
      mcDuhamelCov (ballLinkHaar G M r z) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ c₀) t = 0 := by
    intro c₀ t
    unfold mcDuhamelCov mcDuhamelCovPair mcDuhamelExpect mcDuhamelPartition
    simp
  refine ⟨hcard, he0, he1, ?_, hconst0⟩
  rw [← he0, ← he1]
  change mcDuhamelExpect μ A_base ΔS Ψ 1 - mcDuhamelExpect μ A_base ΔS Ψ 0 = _
  rw [hduh.2.2.2]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  let δp (p : Plaquette4D (cube4 M)) (u_in : Subtype (ballLinkPred M r z) → G) : ℝ :=
    β * (s (plaquetteHolonomy4D (patchBallLinks M r z u_in W₁) p) -
      s (plaquetteHolonomy4D (patchBallLinks M r z u_in W₀) p))
  have hΔ_eq : ΔS = fun u_in ↦ ∑ p ∈ mcCollarBoundaryPlaqs M r z, δp p u_in := by
    funext u_in
    dsimp only [ΔS, mcCollarBndAction, δp]
    rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
  have hc_δp : ∀ p ∈ mcCollarBoundaryPlaqs M r z, Continuous (δp p) := fun p _ ↦
    continuous_const.mul
      ((hs.comp ((continuous_plaquetteHolonomy4D G p).comp
          (mc_continuous_patchBallLinks_in M r z W₁))).sub
        (hs.comp ((continuous_plaquetteHolonomy4D G p).comp
          (mc_continuous_patchBallLinks_in M r z W₀))))
  calc mcDuhamelCov μ A_base ΔS Ψ t
      = mcDuhamelCovPair μ A_base ΔS Ψ
          (fun u_in ↦ ∑ p ∈ mcCollarBoundaryPlaqs M r z, δp p u_in) t :=
        congrArg (fun Y ↦ mcDuhamelCovPair μ A_base ΔS Ψ Y t) hΔ_eq
    _ = ∑ p ∈ mcCollarBoundaryPlaqs M r z, mcDuhamelCovPair μ A_base ΔS Ψ (δp p) t :=
        mc_duhamelCovPair_finset_sum_right μ hc_A hc_Δ hc_Ψ
          (mcCollarBoundaryPlaqs M r z) hc_δp t
    _ = ∑ p ∈ mcCollarBoundaryPlaqs M r z,
          mcDuhamelSinglePlaqCollarCov G s β M r z Φ W₀ W₁ p t := rfl

private lemma pow_mul_exp_neg_le_mcuv (p : ℕ) {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) :
    x ^ p * Real.exp (-(c * x)) ≤ (((p : ℝ) + 1) / c) ^ p := by
  by_cases hp0 : p = 0
  · subst hp0
    simp only [pow_zero, one_mul]
    exact Real.exp_le_one_iff.mpr (by nlinarith)
  · have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp0)
    set z : ℝ := c * x / (p : ℝ)
    have hz_nn : 0 ≤ z := div_nonneg (mul_nonneg hc.le hx) hp_pos.le
    have h1 : z ^ p ≤ Real.exp (c * x) := by
      have hz_le : z ≤ Real.exp z := by linarith [Real.add_one_le_exp z]
      calc z ^ p ≤ (Real.exp z) ^ p := pow_le_pow_left₀ hz_nn hz_le p
        _ = Real.exp ((p : ℝ) * z) := (Real.exp_nat_mul z p).symm
        _ = Real.exp (c * x) := by
            congr 1
            dsimp [z]
            field_simp [hp_pos.ne']
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(c * x))).le
    have hexp_can : Real.exp (c * x) * Real.exp (-(c * x)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [hexp_can] at hmul
    have hz_pow : ((c / (p : ℝ)) ^ p) * (x ^ p * Real.exp (-(c * x))) =
        z ^ p * Real.exp (-(c * x)) := by
      dsimp [z]
      rw [mul_div_right_comm, mul_pow, div_pow]
      ring
    have h2 : x ^ p * Real.exp (-(c * x)) ≤ ((p : ℝ) / c) ^ p := by
      have hm2 := mul_le_mul_of_nonneg_left (hz_pow.le.trans hmul)
        (pow_nonneg (div_pos hp_pos hc).le p)
      have hcan2 : ((p : ℝ) / c) ^ p * ((c / (p : ℝ)) ^ p * (x ^ p * Real.exp (-(c * x)))) =
          x ^ p * Real.exp (-(c * x)) := by
        rw [← mul_assoc, ← mul_pow]
        have hd : ((p : ℝ) / c) * (c / (p : ℝ)) = 1 := by field_simp [hp_pos.ne', hc.ne']
        rw [hd, one_pow, one_mul]
      rw [hcan2, mul_one] at hm2
      exact hm2
    exact h2.trans (pow_le_pow_left₀ (div_pos hp_pos hc).le
      (div_le_div_of_nonneg_right (by linarith) hc.le) p)

private lemma abs_ymExpect4D_le_ymExpect4D_abs_mcuv
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M : ℕ} [NeZero M]
    {g : (Link4D (cube4 M) → G) → ℝ} (hg : Continuous g) :
    |ymExpect4D G s β (cube4 M) g| ≤ ymExpect4D G s β (cube4 M) (fun U ↦ |g U|) := by
  have h1 := Aperanton.WilsonTimeSymmetries4D.ymExpect4D_mono G hs β (cube4 M) hg hg.abs
    fun U ↦ le_abs_self (g U)
  have h2 := Aperanton.WilsonTimeSymmetries4D.ymExpect4D_mono G hs β (cube4 M)
    (F := fun U ↦ -g U) (F' := fun U ↦ |g U|) (Continuous.neg hg) hg.abs
    fun U ↦ neg_le_abs (g U)
  rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_neg G s β (cube4 M) g] at h2
  exact abs_le.mpr ⟨by linarith, h1⟩

private lemma ymExpect4D_le_const_add_mul_compl_mcuv
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M : ℕ} [NeZero M]
    {f : (Link4D (cube4 M) → G) → ℝ} (hf_cont : Continuous f)
    {E : Set (Link4D (cube4 M) → G)} (hE : MeasurableSet E)
    {A B : ℝ} (hA : 0 ≤ A)
    (hf_good : ∀ U ∈ E, f U ≤ A) (hf_all : ∀ U, f U ≤ B) :
    ymExpect4D G s β (cube4 M) f ≤
      A + B * ymExpect4D G s β (cube4 M) (Eᶜ.indicator fun _ ↦ (1 : ℝ)) := by
  unfold ymExpect4D
  have hZ_pos := wilsonPartition4D_pos G hs β (cube4 M)
  set μ := linkHaar4D G (cube4 M)
  have hB_cont := continuous_wilsonBoltzmann4D G (N := cube4 M) hs β
  have hint_f : Integrable (fun U ↦ wilsonBoltzmann4D s β U * f U) μ :=
    (hB_cont.mul hf_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_A : Integrable (fun U ↦ wilsonBoltzmann4D s β U * A) μ :=
    (hB_cont.mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_1 : Integrable (fun U ↦ wilsonBoltzmann4D s β U * (1 : ℝ)) μ :=
    (hB_cont.mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hind_eq : (fun U ↦ wilsonBoltzmann4D s β U *
        (B * Eᶜ.indicator (fun _ ↦ (1 : ℝ)) U)) =
      fun U ↦ B * Eᶜ.indicator (fun V ↦ wilsonBoltzmann4D s β V * (1 : ℝ)) U := by
    funext U
    by_cases hU : U ∈ Eᶜ
    · simp only [Set.indicator_of_mem hU, mul_one]; ring
    · simp only [Set.indicator_of_notMem hU, mul_zero]
  have hint_B : Integrable (fun U ↦ wilsonBoltzmann4D s β U *
      (B * Eᶜ.indicator (fun _ ↦ (1 : ℝ)) U)) μ := by
    rw [hind_eq]
    exact (hint_1.indicator hE.compl).const_mul B
  have hpt : ∀ U, wilsonBoltzmann4D s β U * f U ≤
      wilsonBoltzmann4D s β U * A +
        wilsonBoltzmann4D s β U * (B * Eᶜ.indicator (fun _ ↦ (1 : ℝ)) U) := by
    intro U
    have hw : 0 ≤ wilsonBoltzmann4D s β U := (Real.exp_pos _).le
    by_cases hU : U ∈ E
    · have hcompl : U ∉ Eᶜ := fun hc ↦ hc hU
      rw [Set.indicator_of_notMem hcompl, mul_zero, mul_zero, add_zero]
      exact mul_le_mul_of_nonneg_left (hf_good U hU) hw
    · have hcompl : U ∈ Eᶜ := hU
      rw [Set.indicator_of_mem hcompl, mul_one]
      calc wilsonBoltzmann4D s β U * f U
          ≤ wilsonBoltzmann4D s β U * B := mul_le_mul_of_nonneg_left (hf_all U) hw
        _ ≤ wilsonBoltzmann4D s β U * A + wilsonBoltzmann4D s β U * B :=
            le_add_of_nonneg_left (mul_nonneg hw hA)
  have hint_le := integral_mono hint_f (hint_A.add hint_B) hpt
  have hrhs_int : (∫ U, (wilsonBoltzmann4D s β U * A +
        wilsonBoltzmann4D s β U * (B * Eᶜ.indicator (fun _ ↦ (1 : ℝ)) U)) ∂μ) =
      wilsonPartition4D G s β (cube4 M) * A +
        B * ∫ U, wilsonBoltzmann4D s β U * Eᶜ.indicator (fun _ ↦ (1 : ℝ)) U ∂μ := by
    calc (∫ U, (wilsonBoltzmann4D s β U * A +
            wilsonBoltzmann4D s β U * (B * Eᶜ.indicator (fun _ ↦ (1 : ℝ)) U)) ∂μ)
        = (∫ U, wilsonBoltzmann4D s β U * A ∂μ) +
            ∫ U, wilsonBoltzmann4D s β U * (B * Eᶜ.indicator (fun _ ↦ (1 : ℝ)) U) ∂μ :=
          integral_add hint_A hint_B
      _ = wilsonPartition4D G s β (cube4 M) * A +
            B * ∫ U, wilsonBoltzmann4D s β U * Eᶜ.indicator (fun _ ↦ (1 : ℝ)) U ∂μ := by
          congr 1
          · rw [integral_mul_const]; rfl
          · have hmul_B : (fun U ↦ wilsonBoltzmann4D s β U *
                (B * Eᶜ.indicator (fun _ ↦ (1 : ℝ)) U)) =
                fun U ↦ B * (wilsonBoltzmann4D s β U * Eᶜ.indicator (fun _ ↦ (1 : ℝ)) U) := by
              funext U; ring
            rw [hmul_B, integral_const_mul]
  rw [div_le_iff₀ hZ_pos]
  calc (∫ U, wilsonBoltzmann4D s β U * f U ∂μ)
      ≤ wilsonPartition4D G s β (cube4 M) * A +
          B * ∫ U, wilsonBoltzmann4D s β U * Eᶜ.indicator (fun _ ↦ (1 : ℝ)) U ∂μ :=
        hint_le.trans_eq hrhs_int
    _ = (A + B * ((∫ U, wilsonBoltzmann4D s β U * Eᶜ.indicator (fun _ ↦ (1 : ℝ)) U ∂μ) /
          wilsonPartition4D G s β (cube4 M))) *
          wilsonPartition4D G s β (cube4 M) := by
        field_simp [hZ_pos.ne']

/-- **`MCUV1b` (`mcGoodEvent_hann_and_shell_of_collar_plaqCov_decay`):**
    Small-field `G_good`-conditioned multi-channel discharge of `hann_sc` in `MCLU2a`
    (`cover_multichannel_annulus_linear_factorial_and_e0prime`): requires single-plaquette Duhamel
    collar covariance decay `≤ C_dip α / ((r : ℝ) + 2) ^ (3 + fullChanDim4D α)` **strictly on
    `W₀, W₁ ∈ G_good m δ`** (never on rough `Set.univ` exterior boundaries, where chromomagnetic
    `F₁₂ = O(1/r)` saddles decay only as `r⁻²`), paired with `O(1)` bare observable bounds `B_ψ α`
    and large-field tail `ymExpect4D ... ((G_good m δ)ᶜ.indicator 1) ≤ C_lf * exp(-(2 * κ * R_m))`
    (supplied on even-side `twoLoopTorusSide` tori by `UCCL3a`
    `evenBox_plaqSet_largeField_wilsonExpect_le`), proving
    `|annulusCondCentred ... U| ≤ max 1 (768 * C_dip α + 1) * (R_m : ℝ)⁻¹ ^ d_α` on
    `G_good m δ`, `hann_sc` with explicit `C_span`, quarter-box `hM_shell_sc`, and factored
    `(E0')` `hShell`. -/
theorem mcGoodEvent_hann_and_shell_of_collar_plaqCov_decay
    {G_sc : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc] [SimplyConnectedSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop)
    (β_sc : ℕ → ℝ) (r_loc : FullChannelIdx4D → ℕ) (r_max : ℕ → ℕ)
    (hr_le_max : ∀ (α : FullChannelIdx4D) (m : ℕ), r_loc α ≤ r_max m)
    (hr_zero : Tendsto (fun m : ℕ ↦ (r_max m : ℝ) * twoLoopSpacing ℓ_conf M₁ m) atTop (𝓝 0))
    {κ : ℝ} (hκ : 0 < κ)
    (c_amp C_dip B_ψ : FullChannelIdx4D → ℝ)
    (hCdip : ∀ α : FullChannelIdx4D, 0 ≤ C_dip α)
    (hBψ : ∀ α : FullChannelIdx4D, 0 ≤ B_ψ α)
    (ψ_sc : FullChannelIdx4D → ∀ m : ℕ, Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
      (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc) → ℝ)
    (hψ_cont : ∀ (α : FullChannelIdx4D) (m : ℕ) (z : Site4D (cube4 (twoLoopTorusSide M₁ K m))),
      Continuous (ψ_sc α m z))
    (hψ_shift : ∀ (α : FullChannelIdx4D) (m : ℕ)
      (x v : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc),
      ψ_sc α m (x + v) (shiftConfig v U) = ψ_sc α m x U)
    (hψ_loc : ∀ (α : FullChannelIdx4D) (m : ℕ) (z : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U₁ U₂ : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc),
      (∀ e : Link4D (cube4 (twoLoopTorusSide M₁ K m)),
        SiteNear4D (cube4 (twoLoopTorusSide M₁ K m)) (r_loc α) z e.1 → U₁ e = U₂ e) →
      ψ_sc α m z U₁ = ψ_sc α m z U₂)
    (hψ_bdd : ∀ (α : FullChannelIdx4D) (m : ℕ) (z : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc),
      |ψ_sc α m z U| ≤ B_ψ α)
    (G_good : ∀ m : ℕ, ℝ → Set (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc))
    (hG_meas : ∀ (m : ℕ) {δ : ℝ}, 0 < δ → MeasurableSet (G_good m δ))
    {C_lf : ℝ} (hClf : 0 ≤ C_lf)
    (hlf_mc : ∀ {δ : ℝ}, 0 < δ → ∀ᶠ m : ℕ in atTop,
      let M_m := twoLoopTorusSide M₁ K m
      let R_m := uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m)
      ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
        ((G_good m δ)ᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
          C_lf * Real.exp (-(2 * κ * (R_m : ℝ))))
    (hcov_good : ∀ (α : FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop,
        let M_m := twoLoopTorusSide M₁ K m
        let R_m := uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m)
        ∀ r : ℕ, R_m ≤ r → r < 2 * R_m →
          ∀ W₀ ∈ G_good m δ, ∀ W₁ ∈ G_good m δ,
            ∀ p ∈ mcCollarBoundaryPlaqs M_m r 0,
              ∀ t ∈ Set.Icc (0 : ℝ) 1,
                |mcDuhamelSinglePlaqCollarCov G_sc F_sc.wilsonPlaq (β_sc m) M_m r 0
                  (ψ_sc α m 0) W₀ W₁ p t| ≤
                  C_dip α / ((r : ℝ) + 2) ^ (3 + fullChanDim4D α)) :
    let c_loc : FullChannelIdx4D → ℝ := fun α ↦ max 1 (768 * C_dip α + 1)
    let A_chan : FullChannelIdx4D → ℝ := fun α ↦
      max 1 (|c_amp α| * c_loc α * (24 : ℝ) ^ (fullChanDim4D α))
    let C_chan : FullChannelIdx4D → ℝ := fun α ↦ 3 * A_chan α
    let M_shell_sc : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → ℝ → ℝ := fun n αs δ ↦
      (∏ i : Fin n, A_chan (αs i)) * (Nat.factorial n : ℝ) *
        δ ^ (-(∑ i : Fin n, (fullChanDim4D (αs i) : ℤ))) + 1
    (∀ (α : FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop,
        let M_m := twoLoopTorusSide M₁ K m
        let R_m := uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m)
        ∀ U ∈ G_good m δ,
          |annulusCondCentred G_sc F_sc.wilsonPlaq (β_sc m) M_m R_m (ψ_sc α m) 0 U| ≤
            c_loc α * ((R_m : ℝ)⁻¹) ^ (fullChanDim4D α)) ∧
    (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
        y ∈ ballN n ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
        |latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          (twoLoopSpacing ℓ_conf M₁ m) n
          (fun i ↦ centredShiftScale F_sc.wilsonPlaq
            (c_amp (αs i) * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (fullChanDim4D (αs i)))
            (β_sc m) (cube4 (twoLoopTorusSide M₁ K m)) (ψ_sc (αs i) m)) y| ≤
          M_shell_sc n αs δ) ∧
    (∀ (S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ),
      (∀ (αs : Fin 0 → FullChannelIdx4D) (F : OffDiagSchwartzSubmodule 0), S_mix 0 αs F = F.1 0) →
      (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
        ∀ F : OffDiagSchwartzSubmodule n,
          (∀ x : SpacetimeN n, F.1 x ≠ 0 → x ∈ offDiagShell4D n δ) →
          ‖S_mix n αs F‖ ≤ max 0 (max 0 (M_shell_sc n αs δ) + 1) * ∫ x : SpacetimeN n, ‖F.1 x‖) →
      ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
        ∀ F : OffDiagSchwartzSubmodule n,
          (∀ x : SpacetimeN n, F.1 x ≠ 0 → x ∈ offDiagShell4D n δ) →
          ‖S_mix n αs F‖ ≤
            (∏ i : Fin n, C_chan (αs i)) * (Nat.factorial n : ℝ) ^ 2 *
              (1 + δ ^ (-(∑ i : Fin n, (fullChanDim4D (αs i) : ℤ)))) *
              ∫ x : SpacetimeN n, ‖F.1 x‖) := by
  intro c_loc A_chan C_chan M_shell_sc
  have hM₁_pos : 0 < M₁ := Nat.pos_of_ne_zero (NeZero.ne M₁)
  have hs_cont : Continuous F_sc.wilsonPlaq := F_sc.continuous_wilsonPlaq
  have hc_loc_pos : ∀ α : FullChannelIdx4D, 0 < c_loc α :=
    fun α ↦ lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have ha_props := twoLoopSpacing_properties hℓ hM₁_pos
  have hsite_mono : ∀ {N : Fin 4 → ℕ} {r₁ r₂ : ℕ}, r₁ ≤ r₂ →
      ∀ {x y : Site4D N}, SiteNear4D N r₁ x y → SiteNear4D N r₂ x y := by
    intro N r₁ r₂ hle x y ⟨k, hk, hy⟩
    exact ⟨k, fun μ ↦ (hk μ).trans (by exact_mod_cast hle), hy⟩
  have hdiv_top_of : ∀ {δ : ℝ}, 0 < δ →
      Tendsto (fun m : ℕ ↦ δ / (16 * twoLoopSpacing ℓ_conf M₁ m)) atTop atTop := by
    intro δ hδ
    have hpos : 0 < δ / 16 := by linarith
    have h1 : Tendsto (fun m : ℕ ↦ (δ / 16) * (twoLoopSpacing ℓ_conf M₁ m)⁻¹) atTop atTop :=
      Tendsto.const_mul_atTop hpos
        (tendsto_inv_nhdsGT_zero.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            ha_props.2.2.2 (Eventually.of_forall fun m ↦ ha_props.1 m)))
    refine h1.congr fun m ↦ ?_
    rw [← div_eq_mul_inv, div_div]
  have hann_all_le : ∀ (α : FullChannelIdx4D) (m R : ℕ)
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc),
      |annulusCondCentred G_sc F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m) R
        (ψ_sc α m) 0 U| ≤ 2 * B_ψ α := by
    intro α m R U
    let M_m := twoLoopTorusSide M₁ K m
    have _ : NeZero M_m := ⟨(twoLoopTorusSide_pos hM₁_pos K m).ne'⟩
    change |annulusCondCentred G_sc F_sc.wilsonPlaq (β_sc m) M_m R (ψ_sc α m) 0 U| ≤ 2 * B_ψ α
    have hB_nn := hBψ α
    rcases eq_or_ne R 0 with rfl | hR_ne
    · unfold annulusCondCentred
      simp only [Nat.cast_zero, div_zero, zero_mul, abs_zero]
      positivity
    · have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hR_ne)
      have hmean_le : |fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 M_m) (ψ_sc α m)| ≤ B_ψ α :=
        Aperanton.WilsonTimeSymmetries4D.abs_ymExpect4D_le G_sc hs_cont (β_sc m) (cube4 M_m)
          (hψ_cont α m 0) (hψ_bdd α m 0)
      unfold annulusCondCentred
      rw [abs_mul, abs_of_pos (one_div_pos.mpr hR_pos)]
      have hterm_le : ∀ j : Fin R,
          |ballCondExpect G_sc F_sc.wilsonPlaq (β_sc m) M_m (R + j.1) 0 (ψ_sc α m 0) U -
            fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 M_m) (ψ_sc α m)| ≤ 2 * B_ψ α := fun j ↦ by
        have hb := abs_ballCondExpect_le G_sc hs_cont (β_sc m) M_m (R + j.1) 0
          (hψ_cont α m 0) (hψ_bdd α m 0) U
        exact (abs_sub _ _).trans (by linarith)
      calc (1 / (R : ℝ)) * |∑ j : Fin R,
              (ballCondExpect G_sc F_sc.wilsonPlaq (β_sc m) M_m (R + j.1) 0 (ψ_sc α m 0) U -
                fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 M_m) (ψ_sc α m))|
          ≤ (1 / (R : ℝ)) * ∑ _j : Fin R, (2 * B_ψ α) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ hterm_le j)
        _ = 2 * B_ψ α := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hR_pos.ne']
  have hann_good : ∀ (α : FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop,
        let M_m := twoLoopTorusSide M₁ K m
        let R_m := uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m)
        ∀ U ∈ G_good m δ,
          |annulusCondCentred G_sc F_sc.wilsonPlaq (β_sc m) M_m R_m (ψ_sc α m) 0 U| ≤
            c_loc α * ((R_m : ℝ)⁻¹) ^ (fullChanDim4D α) := by
    intro α δ hδ
    set d_α := fullChanDim4D α
    set K_α : ℝ := 2 * B_ψ α * C_lf * (((d_α : ℝ) + 1) / κ) ^ d_α
    have hR_thresh : ∀ᶠ m : ℕ in atTop,
        Nat.ceil (K_α / κ) + r_loc α + 1 ≤ uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) := by
      filter_upwards [(hdiv_top_of hδ).eventually
        (eventually_ge_atTop ((Nat.ceil (K_α / κ) + r_loc α + 1 : ℕ) : ℝ))] with m hm
      exact Nat.le_floor hm
    filter_upwards [hR_thresh, hlf_mc hδ, hcov_good α hδ] with m hRm_th hm_lf hm_cov
    intro M_m R_m U hU_good
    have _ : NeZero M_m := ⟨(twoLoopTorusSide_pos hM₁_pos K m).ne'⟩
    have hRm_ge_loc : r_loc α + 1 ≤ R_m := by dsimp [R_m]; omega
    have hRm_pos : 0 < R_m := by omega
    have hRm_rpos : (0 : ℝ) < (R_m : ℝ) := Nat.cast_pos.mpr hRm_pos
    have hB_nn := hBψ α
    have hCd := hCdip α
    have htail_le : 2 * B_ψ α *
        ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
          ((G_good m δ)ᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
        ((R_m : ℝ)⁻¹) ^ d_α := by
      have hK_le_κR : K_α ≤ κ * (R_m : ℝ) := by
        have h1 : K_α / κ ≤ (Nat.ceil (K_α / κ) : ℝ) := Nat.le_ceil _
        have h2 : (Nat.ceil (K_α / κ) : ℝ) ≤ (R_m : ℝ) := by
          exact_mod_cast (le_trans (Nat.le_add_right _ _)
            (le_trans (Nat.le_add_right _ _) hRm_th))
        linarith [(div_le_iff₀ hκ).mp (h1.trans h2)]
      have hK_exp : K_α * Real.exp (-(κ * (R_m : ℝ))) ≤ 1 := by
        have hle_exp : K_α ≤ Real.exp (κ * (R_m : ℝ)) :=
          (hK_le_κR.trans (by linarith : κ * (R_m : ℝ) ≤ 1 + κ * (R_m : ℝ))).trans
            (by linarith [Real.add_one_le_exp (κ * (R_m : ℝ))])
        calc K_α * Real.exp (-(κ * (R_m : ℝ)))
            ≤ Real.exp (κ * (R_m : ℝ)) * Real.exp (-(κ * (R_m : ℝ))) :=
              mul_le_mul_of_nonneg_right hle_exp (Real.exp_pos _).le
          _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hexp_split : Real.exp (-(2 * κ * (R_m : ℝ))) =
          Real.exp (-(κ * (R_m : ℝ))) * Real.exp (-(κ * (R_m : ℝ))) := by
        rw [← Real.exp_add]; congr 1; ring
      have hpow_prod : (R_m : ℝ) ^ d_α *
          (2 * B_ψ α * (C_lf * Real.exp (-(2 * κ * (R_m : ℝ))))) ≤ 1 := by
        have hp_bd := pow_mul_exp_neg_le_mcuv d_α hκ hRm_rpos.le
        calc (R_m : ℝ) ^ d_α * (2 * B_ψ α * (C_lf * Real.exp (-(2 * κ * (R_m : ℝ)))))
            = (2 * B_ψ α * C_lf * ((R_m : ℝ) ^ d_α * Real.exp (-(κ * (R_m : ℝ))))) *
                Real.exp (-(κ * (R_m : ℝ))) := by rw [hexp_split]; ring
          _ ≤ (2 * B_ψ α * C_lf * (((d_α : ℝ) + 1) / κ) ^ d_α) *
                Real.exp (-(κ * (R_m : ℝ))) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hp_bd (by positivity))
                (Real.exp_pos _).le
          _ = K_α * Real.exp (-(κ * (R_m : ℝ))) := rfl
          _ ≤ 1 := hK_exp
      have hm1 := mul_le_mul_of_nonneg_left hm_lf (by positivity : 0 ≤ 2 * B_ψ α)
      have hm2 := (mul_le_mul_of_nonneg_left hm1 (pow_pos hRm_rpos d_α).le).trans hpow_prod
      have hm3 := mul_le_mul_of_nonneg_left hm2 (pow_pos (inv_pos.mpr hRm_rpos) d_α).le
      have hcan : ((R_m : ℝ)⁻¹) ^ d_α * ((R_m : ℝ) ^ d_α *
            (2 * B_ψ α * ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
              ((G_good m δ)ᶜ.indicator fun _ ↦ (1 : ℝ)))) =
          2 * B_ψ α * ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
            ((G_good m δ)ᶜ.indicator fun _ ↦ (1 : ℝ)) := by
        rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hRm_rpos.ne', one_pow, one_mul]
      rwa [hcan, mul_one] at hm3
    have hrad_j : ∀ j : Fin R_m,
        |ballCondExpect G_sc F_sc.wilsonPlaq (β_sc m) M_m (R_m + j.1) 0 (ψ_sc α m 0) U -
          fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 M_m) (ψ_sc α m)| ≤
          c_loc α * ((R_m : ℝ)⁻¹) ^ d_α := by
      intro j
      set r := R_m + j.1
      have hr_loc : r_loc α + 1 ≤ r := le_trans hRm_ge_loc (Nat.le_add_right R_m j.1)
      have hr_ge : R_m ≤ r := Nat.le_add_right R_m j.1
      have hr_lt : r < 2 * R_m := by have := j.2; omega
      have hmean_z : fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 M_m) (ψ_sc α m) =
          ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m) (ψ_sc α m 0) :=
        (mean_site (G := G_sc) (β_sc m) (hψ_shift α m) 0).symm
      have htower : ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m) (ψ_sc α m 0) =
          ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
            (ballCondExpect G_sc F_sc.wilsonPlaq (β_sc m) M_m r 0 (ψ_sc α m 0)) := by
        have hm := ymExpect4D_mul_ballCondExpect_eq G_sc hs_cont (β_sc m) (r := r) 0
          (G_ext := fun _ ↦ (1 : ℝ)) continuous_const (hψ_cont α m 0) (fun _ _ _ ↦ rfl)
        simpa only [one_mul] using hm
      set C_U := ballCondExpect G_sc F_sc.wilsonPlaq (β_sc m) M_m r 0 (ψ_sc α m 0) U
      set E_r := ballCondExpect G_sc F_sc.wilsonPlaq (β_sc m) M_m r 0 (ψ_sc α m 0)
      have hE_cont := (continuous_ballCondExpect G_sc hs_cont (β_sc m) M_m r 0 (hψ_cont α m 0)).2
      have hrewrite : C_U - ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m) E_r =
          ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m) (fun W' ↦ C_U - E_r W') := by
        rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub G_sc hs_cont (β_sc m) (cube4 M_m)
          (F := fun _ ↦ C_U) (F' := E_r) continuous_const hE_cont,
          Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G_sc hs_cont (β_sc m) (cube4 M_m) C_U]
      have hgood_diff : ∀ W' ∈ G_good m δ,
          |C_U - E_r W'| ≤ (768 * C_dip α) * ((R_m : ℝ)⁻¹) ^ d_α := by
        intro W' hW'
        have hduh := mcBallCondExpect_sub_eq_duhamel_collarCov_of_radius
          G_sc hs_cont (β_sc m) M_m (r_loc α) r hr_loc 0 (hψ_cont α m 0)
          (hψ_loc α m 0) W' U
        dsimp only [C_U, E_r]
        rw [hduh.2.2.2.1]
        have hcard := hduh.1
        have hr2_pos : (0 : ℝ) < (r : ℝ) + 2 := by positivity
        have hsum_t : ∀ t ∈ Set.Icc (0 : ℝ) 1,
            |∑ p ∈ mcCollarBoundaryPlaqs M_m r 0,
                mcDuhamelSinglePlaqCollarCov G_sc F_sc.wilsonPlaq (β_sc m) M_m r 0
                  (ψ_sc α m 0) W' U p t| ≤
              (768 * C_dip α) / ((r : ℝ) + 2) ^ d_α := by
          intro t ht
          calc |∑ p ∈ mcCollarBoundaryPlaqs M_m r 0,
                  mcDuhamelSinglePlaqCollarCov G_sc F_sc.wilsonPlaq (β_sc m) M_m r 0
                    (ψ_sc α m 0) W' U p t|
              ≤ ∑ p ∈ mcCollarBoundaryPlaqs M_m r 0,
                  |mcDuhamelSinglePlaqCollarCov G_sc F_sc.wilsonPlaq (β_sc m) M_m r 0
                    (ψ_sc α m 0) W' U p t| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _p ∈ mcCollarBoundaryPlaqs M_m r 0,
                  (C_dip α / ((r : ℝ) + 2) ^ (3 + d_α)) :=
                Finset.sum_le_sum fun p hp ↦ hm_cov r hr_ge hr_lt W' hW' U hU_good p hp t ht
            _ = ((mcCollarBoundaryPlaqs M_m r 0).card : ℝ) *
                  (C_dip α / ((r : ℝ) + 2) ^ (3 + d_α)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (768 * ((r : ℝ) + 2) ^ 3) * (C_dip α / ((r : ℝ) + 2) ^ (3 + d_α)) := by
                have hcr : ((mcCollarBoundaryPlaqs M_m r 0).card : ℝ) ≤
                    768 * ((r : ℝ) + 2) ^ 3 := by exact_mod_cast hcard
                exact mul_le_mul_of_nonneg_right hcr (by positivity)
            _ = (768 * C_dip α) / ((r : ℝ) + 2) ^ d_α := by
                rw [pow_add]
                field_simp [hr2_pos.ne']
        have hint_abs : |∫ t in (0 : ℝ)..1, ∑ p ∈ mcCollarBoundaryPlaqs M_m r 0,
              mcDuhamelSinglePlaqCollarCov G_sc F_sc.wilsonPlaq (β_sc m) M_m r 0
                (ψ_sc α m 0) W' U p t| ≤
            (768 * C_dip α) / ((r : ℝ) + 2) ^ d_α := by
          have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
            (C := (768 * C_dip α) / ((r : ℝ) + 2) ^ d_α)
            (f := fun t ↦ ∑ p ∈ mcCollarBoundaryPlaqs M_m r 0,
              mcDuhamelSinglePlaqCollarCov G_sc F_sc.wilsonPlaq (β_sc m) M_m r 0
                (ψ_sc α m 0) W' U p t)
            (a := 0) (b := 1) fun t ht ↦ by
              rw [Set.uIoc_of_le zero_le_one] at ht
              rw [Real.norm_eq_abs]
              exact hsum_t t ⟨ht.1.le, ht.2⟩
          simpa [Real.norm_eq_abs] using h1
        have hpow_ge : (R_m : ℝ) ^ d_α ≤ ((r : ℝ) + 2) ^ d_α :=
          pow_le_pow_left₀ hRm_rpos.le (by dsimp [r]; push_cast; linarith) d_α
        calc |∫ t in (0 : ℝ)..1, ∑ p ∈ mcCollarBoundaryPlaqs M_m r 0,
                mcDuhamelSinglePlaqCollarCov G_sc F_sc.wilsonPlaq (β_sc m) M_m r 0
                  (ψ_sc α m 0) W' U p t|
            ≤ (768 * C_dip α) / ((r : ℝ) + 2) ^ d_α := hint_abs
          _ ≤ (768 * C_dip α) / (R_m : ℝ) ^ d_α :=
              div_le_div_of_nonneg_left (by positivity) (pow_pos hRm_rpos d_α) hpow_ge
          _ = (768 * C_dip α) * ((R_m : ℝ)⁻¹) ^ d_α := by rw [inv_pow, div_eq_mul_inv]
      have hall_diff : ∀ W', |C_U - E_r W'| ≤ 2 * B_ψ α := fun W' ↦ by
        have hb1 := abs_ballCondExpect_le G_sc hs_cont (β_sc m) M_m r 0
          (hψ_cont α m 0) (hψ_bdd α m 0) U
        have hb2 := abs_ballCondExpect_le G_sc hs_cont (β_sc m) M_m r 0
          (hψ_cont α m 0) (hψ_bdd α m 0) W'
        exact (abs_sub _ _).trans (by linarith)
      have hsplit_j := ymExpect4D_le_const_add_mul_compl_mcuv hs_cont (β_sc m)
        ((continuous_const : Continuous fun _ : Link4D (cube4 M_m) → G_sc ↦ C_U).sub hE_cont).abs
        (hG_meas m hδ) (by positivity) hgood_diff hall_diff
      have hcl_ge : 768 * C_dip α + 1 ≤ c_loc α := le_max_right 1 _
      rw [hmean_z, htower]
      change |C_U - ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m) E_r| ≤ _
      rw [hrewrite]
      calc |ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m) (fun W' ↦ C_U - E_r W')|
          ≤ ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m) (fun W' ↦ |C_U - E_r W'|) :=
            abs_ymExpect4D_le_ymExpect4D_abs_mcuv hs_cont (β_sc m)
              ((continuous_const : Continuous fun _ ↦ C_U).sub hE_cont)
        _ ≤ (768 * C_dip α) * ((R_m : ℝ)⁻¹) ^ d_α +
              2 * B_ψ α * ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
                ((G_good m δ)ᶜ.indicator fun _ ↦ (1 : ℝ)) := hsplit_j
        _ ≤ (768 * C_dip α) * ((R_m : ℝ)⁻¹) ^ d_α + ((R_m : ℝ)⁻¹) ^ d_α := by
            linarith [htail_le]
        _ = (768 * C_dip α + 1) * ((R_m : ℝ)⁻¹) ^ d_α := by ring
        _ ≤ c_loc α * ((R_m : ℝ)⁻¹) ^ d_α :=
            mul_le_mul_of_nonneg_right hcl_ge (pow_pos (inv_pos.mpr hRm_rpos) d_α).le
    unfold annulusCondCentred
    rw [abs_mul, abs_of_pos (one_div_pos.mpr hRm_rpos)]
    calc (1 / (R_m : ℝ)) * |∑ j : Fin R_m,
            (ballCondExpect G_sc F_sc.wilsonPlaq (β_sc m) M_m (R_m + j.1) 0 (ψ_sc α m 0) U -
              fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 M_m) (ψ_sc α m))|
        ≤ (1 / (R_m : ℝ)) * ∑ _j : Fin R_m, (c_loc α * ((R_m : ℝ)⁻¹) ^ d_α) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ hrad_j j)
      _ = c_loc α * ((R_m : ℝ)⁻¹) ^ d_α := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hRm_rpos.ne']
  have hψ_loc_max : ∀ (α : FullChannelIdx4D) (m : ℕ)
      (z : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U₁ U₂ : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc),
      (∀ e : Link4D (cube4 (twoLoopTorusSide M₁ K m)),
        SiteNear4D (cube4 (twoLoopTorusSide M₁ K m)) (r_max m) z e.1 → U₁ e = U₂ e) →
      ψ_sc α m z U₁ = ψ_sc α m z U₂ :=
    fun α m z U₁ U₂ hUV ↦ hψ_loc α m z U₁ U₂ fun e he ↦
      hUV e (hsite_mono (hr_le_max α m) he)
  have hann_sc : ∀ (n : ℕ), 1 ≤ n → ∀ (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∃ C_span : ℝ, ∀ᶠ m : ℕ in atTop, ∀ i : Fin n,
        let R_m := uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m)
        (c_loc (αs i) * ((R_m : ℝ)⁻¹) ^ (fullChanDim4D (αs i)))⁻¹ ^ n *
          ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (fun U ↦ |annulusCondCentred G_sc F_sc.wilsonPlaq (β_sc m)
              (twoLoopTorusSide M₁ K m) R_m (ψ_sc (αs i) m) 0 U| ^ n) ≤
          (Nat.factorial n : ℝ) + C_span * Real.exp (-(κ * (R_m : ℝ))) := by
    intro n hn αs δ hδ
    let spanTerm : Fin n → ℝ := fun i ↦
      (c_loc (αs i))⁻¹ ^ n * (2 * B_ψ (αs i)) ^ n * C_lf *
        ((((fullChanDim4D (αs i) * n : ℕ) : ℝ) + 1) / κ) ^ (fullChanDim4D (αs i) * n)
    refine ⟨∑ j : Fin n, spanTerm j, ?_⟩
    have hall : ∀ᶠ m : ℕ in atTop, ∀ i : Fin n,
        let M_m := twoLoopTorusSide M₁ K m
        let R_m := uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m)
        ∀ U ∈ G_good m δ,
          |annulusCondCentred G_sc F_sc.wilsonPlaq (β_sc m) M_m R_m (ψ_sc (αs i) m) 0 U| ≤
            c_loc (αs i) * ((R_m : ℝ)⁻¹) ^ (fullChanDim4D (αs i)) :=
      Filter.eventually_all.mpr fun i ↦ hann_good (αs i) hδ
    have hev1 : ∀ᶠ m : ℕ in atTop,
        1 ≤ uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) := by
      filter_upwards [(hdiv_top_of hδ).eventually (eventually_ge_atTop ((1 : ℕ) : ℝ))] with m hm
      exact Nat.le_floor hm
    filter_upwards [hall, hev1, hlf_mc hδ] with m hm hm1 hm_lf i
    intro R_m
    set M_m := twoLoopTorusSide M₁ K m
    have _ : NeZero M_m := ⟨(twoLoopTorusSide_pos hM₁_pos K m).ne'⟩
    have hRm_pos : (0 : ℝ) < (R_m : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hm1)
    set d_i := fullChanDim4D (αs i)
    set B_i : ℝ := c_loc (αs i) * ((R_m : ℝ)⁻¹) ^ d_i
    have hcl_pos := hc_loc_pos (αs i)
    have hBψ_nn := hBψ (αs i)
    have hBi_pos : 0 < B_i := mul_pos hcl_pos (pow_pos (inv_pos.mpr hRm_pos) d_i)
    have hX_cont := continuous_annulusCondCentred G_sc hs_cont (β_sc m) (M := M_m) (R := R_m)
      (ψ := ψ_sc (αs i) m) (hψ_cont (αs i) m) 0
    have hmom_split := ymExpect4D_le_const_add_mul_compl_mcuv hs_cont (β_sc m)
      (hX_cont.abs.pow n) (hG_meas m hδ) (pow_nonneg hBi_pos.le n)
      (fun U hU ↦ pow_le_pow_left₀ (abs_nonneg _) (hm i U hU) n)
      (fun U ↦ pow_le_pow_left₀ (abs_nonneg _) (hann_all_le (αs i) m R_m U) n)
    have hfac_ge1 : (1 : ℝ) ≤ (Nat.factorial n : ℝ) := by
      exact_mod_cast Nat.factorial_pos n
    have _ := hn
    have hBi_inv_eq : B_i⁻¹ ^ n = (c_loc (αs i))⁻¹ ^ n * (R_m : ℝ) ^ (d_i * n) := by
      dsimp only [B_i]
      rw [mul_inv, inv_pow, inv_inv, mul_pow, ← pow_mul]
    have hexp_split : Real.exp (-(2 * κ * (R_m : ℝ))) =
        Real.exp (-(κ * (R_m : ℝ))) * Real.exp (-(κ * (R_m : ℝ))) := by
      rw [← Real.exp_add]; congr 1; ring
    have hspan_i : B_i⁻¹ ^ n *
        ((2 * B_ψ (αs i)) ^ n *
          ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
            ((G_good m δ)ᶜ.indicator fun _ ↦ (1 : ℝ))) ≤
        (∑ j : Fin n, spanTerm j) * Real.exp (-(κ * (R_m : ℝ))) := by
      have hp_bd := pow_mul_exp_neg_le_mcuv (d_i * n) hκ hRm_pos.le
      have hle_sum : spanTerm i ≤ ∑ j : Fin n, spanTerm j :=
        Finset.single_le_sum (fun j _ ↦ by
          dsimp only [spanTerm]
          have := hc_loc_pos (αs j)
          have := hBψ (αs j)
          positivity) (Finset.mem_univ i)
      calc B_i⁻¹ ^ n * ((2 * B_ψ (αs i)) ^ n *
              ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
                ((G_good m δ)ᶜ.indicator fun _ ↦ (1 : ℝ)))
          ≤ B_i⁻¹ ^ n * ((2 * B_ψ (αs i)) ^ n * (C_lf * Real.exp (-(2 * κ * (R_m : ℝ))))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hm_lf (by positivity)) (by positivity)
        _ = ((c_loc (αs i))⁻¹ ^ n * (2 * B_ψ (αs i)) ^ n * C_lf *
              ((R_m : ℝ) ^ (d_i * n) * Real.exp (-(κ * (R_m : ℝ))))) *
              Real.exp (-(κ * (R_m : ℝ))) := by
            rw [hBi_inv_eq, hexp_split]; ring
        _ ≤ spanTerm i * Real.exp (-(κ * (R_m : ℝ))) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hp_bd (by positivity))
              (Real.exp_pos _).le
        _ ≤ (∑ j : Fin n, spanTerm j) * Real.exp (-(κ * (R_m : ℝ))) :=
            mul_le_mul_of_nonneg_right hle_sum (Real.exp_pos _).le
    calc B_i⁻¹ ^ n * ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
            (fun U ↦ |annulusCondCentred G_sc F_sc.wilsonPlaq (β_sc m) M_m R_m
              (ψ_sc (αs i) m) 0 U| ^ n)
        ≤ B_i⁻¹ ^ n * (B_i ^ n +
            (2 * B_ψ (αs i)) ^ n *
              ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
                ((G_good m δ)ᶜ.indicator fun _ ↦ (1 : ℝ))) :=
          mul_le_mul_of_nonneg_left hmom_split (by positivity)
      _ = B_i⁻¹ ^ n * B_i ^ n +
            B_i⁻¹ ^ n * ((2 * B_ψ (αs i)) ^ n *
              ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
                ((G_good m δ)ᶜ.indicator fun _ ↦ (1 : ℝ))) := mul_add _ _ _
      _ ≤ (Nat.factorial n : ℝ) +
            (∑ j : Fin n, spanTerm j) * Real.exp (-(κ * (R_m : ℝ))) := by
          refine add_le_add ?_ hspan_i
          rw [← mul_pow, inv_mul_cancel₀ hBi_pos.ne', one_pow]
          exact hfac_ge1
  have hmclu2 := cover_multichannel_annulus_linear_factorial_and_e0prime F_sc hℓ K hK_top
    β_sc r_max hr_zero hκ c_amp c_loc hc_loc_pos ψ_sc hψ_cont hψ_shift hψ_loc_max hann_sc
  exact ⟨hann_good, hmclu2.2.2.1, hmclu2.2.2.2⟩


/-! ## Section 2 (`MCUV2`): Faithful-Companion `π_G`-Kernel Relative-Box Cohomology, `π.ker` vs
`π_G.ker` Dichotomy, and Torus-Volume-Free Multi-Channel Two-Bridge Reduction -/

/-- **`MCUV2a` (`piG_ker_le_pi_ker_and_faithful_auxLoop_dichotomy` — zero open hypotheses):**
    Under `∀ u : G_sc, π u = carrierOnto L (π_G u)`:
    1. `π_G.ker ≤ π.ker`, and when `π_G` is surjective,
       `π_G.ker = π.ker ↔ Function.Injective (carrierOnto L)`;
    2. Whenever `∃ g : G, g ≠ 1 ∧ carrierOnto L g = 1` (e.g. `Spin(4k)` where chiral `L.carrier`
       has non-trivial kernel in `G`, while `F_faith : FaithfulGaugeCarrier G d_F` is faithful on
       `G`), under surjective `π_G` there exists `u ∈ π.ker` with `u ∉ π_G.ker` and
       `F_faith.rep.ρ (π_G u) ≠ 1` (showing why `embedAuxLoopPoly4D` requires `sheetTamedCoverPlaq`
       keyed on `π_G`, never `π`). -/
theorem piG_ker_le_pi_ker_and_faithful_auxLoop_dichotomy
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    (π_G : G_sc →* G) (π : G_sc →* carrierRange L)
    (hcompat : ∀ u : G_sc, π u = carrierOnto L (π_G u)) :
    π_G.ker ≤ π.ker ∧
    (Function.Surjective π_G → (π_G.ker = π.ker ↔ Function.Injective (carrierOnto L))) ∧
    (Function.Surjective π_G →
      (∃ g : G, g ≠ 1 ∧ carrierOnto L g = 1) →
      ∃ u : G_sc, u ∈ π.ker ∧ u ∉ π_G.ker ∧ F_faith.rep.ρ (π_G u) ≠ 1) := by
  have hle : π_G.ker ≤ π.ker := by
    intro u hu
    rw [MonoidHom.mem_ker] at hu ⊢
    rw [hcompat u, hu, map_one]
  refine ⟨hle, fun hsurj ↦ ⟨?_, ?_⟩, fun hsurj ⟨g, hg_ne, hg_ker⟩ ↦ ?_⟩
  · intro heq
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro g hg
    rw [MonoidHom.mem_ker] at hg
    obtain ⟨u, rfl⟩ := hsurj g
    have hu_pi : u ∈ π.ker := by
      rw [MonoidHom.mem_ker, hcompat u, hg]
    have hu_piG : u ∈ π_G.ker := heq.symm ▸ hu_pi
    exact Subgroup.mem_bot.mpr (MonoidHom.mem_ker.mp hu_piG)
  · intro hinj
    refine le_antisymm hle fun u hu ↦ ?_
    rw [MonoidHom.mem_ker] at hu ⊢
    rw [hcompat u] at hu
    exact hinj (hu.trans (map_one (carrierOnto L)).symm)
  · obtain ⟨u, rfl⟩ := hsurj g
    have hu_pi : u ∈ π.ker := by rw [MonoidHom.mem_ker, hcompat u, hg_ker]
    have hu_npiG : u ∉ π_G.ker := fun h ↦ hg_ne (MonoidHom.mem_ker.mp h)
    have hρ_ne : F_faith.rep.ρ (π_G u) ≠ 1 :=
      fun h1 ↦ hg_ne (F_faith.faithful (h1.trans F_faith.rep.ρ_one.symm))
    exact ⟨u, hu_pi, hu_npiG, hρ_ne⟩

/-- Conditional `π_G`-kernel large-field set on `relBoxLinkPred M L_box z₀` using
    `F_faith.wilsonPlaq` on `G` to separate `1 : G` from `G \ {1}`. -/
def mcRelBoxLargeFieldSetPiG
    {G_sc G : Type*} [Group G_sc] [TopologicalSpace G_sc]
    [Group G] [TopologicalSpace G]
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (F_faith : FaithfulGaugeCarrier G d_F)
    (π_G : G_sc →* G)
    (δ_sc δ_lift : ℝ) (M L_box : ℕ) [NeZero M] (z₀ : Site4D (cube4 M))
    (W : Link4D (cube4 M) → G_sc) :
    Set (Subtype (relBoxLinkPred M L_box z₀) → G_sc) :=
  {u_in |
    (∃ c ∈ Finset.univ.filter (relBoxCubePred M L_box z₀), ∃ i : Fin 6,
      ¬ relBoxPlaqPred M L_box z₀ (cubeFacePlaq c i) ∧
        δ_sc ≤ (d_sc : ℝ) -
          F_sc.wilsonPlaq
            (plaquetteHolonomy4D (patchRelBoxLinks M L_box z₀ u_in W) (cubeFacePlaq c i))) ∨
    (∃ p ∈ Finset.univ.filter (relBoxPlaqPred M L_box z₀),
      δ_lift ≤ (d_F : ℝ) -
        F_faith.wilsonPlaq
          (π_G (plaquetteHolonomy4D (patchRelBoxLinks M L_box z₀ u_in W) p)))}

/-- Conditional Wilson probability of `mcRelBoxLargeFieldSetPiG` under `s_G ∘ π_G`. -/
def mcRelBoxCondProbLFPiG
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G]
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (F_faith : FaithfulGaugeCarrier G d_F)
    (s_G : G → ℝ) (π_G : G_sc →* G)
    (δ_sc δ_lift β : ℝ) (M L_box : ℕ) [NeZero M] (z₀ : Site4D (cube4 M))
    (W : Link4D (cube4 M) → G_sc) : ℝ :=
  (∫ u_in in mcRelBoxLargeFieldSetPiG F_sc F_faith π_G δ_sc δ_lift M L_box z₀ W,
      wilsonBoltzmann4D (s_G ∘ π_G) β
        (patchRelBoxLinks M L_box z₀ u_in W) ∂(relBoxHaar G_sc M L_box z₀)) /
    relBoxCondPartition G_sc (s_G ∘ π_G) β M L_box z₀ W

private lemma mc_exists_faithful_nhds_threshold
    {H : Type*} [Group H] [TopologicalSpace H] [CompactSpace H]
    {d : ℕ} (F : FaithfulGaugeCarrier H d)
    {V : Set H} (hV_open : IsOpen V) (h1V : (1 : H) ∈ V) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ u : H, (d : ℝ) - F.wilsonPlaq u < δ₀ → u ∈ V := by
  have hlaws := faithful_wilsonPlaq_laws F
  have hcont : Continuous (fun u : H ↦ (d : ℝ) - F.wilsonPlaq u) :=
    continuous_const.sub hlaws.2.1
  have hK : IsCompact Vᶜ := hV_open.isClosed_compl.isCompact
  by_cases hne : Vᶜ.Nonempty
  · obtain ⟨u₀, hu₀V, hu₀_min⟩ := hK.exists_isMinOn hne hcont.continuousOn
    have hu₀_ne1 : u₀ ≠ 1 := fun h1 ↦ hu₀V (h1 ▸ h1V)
    have hle_d : F.wilsonPlaq u₀ ≤ (d : ℝ) :=
      (le_abs_self _).trans (hlaws.2.2.2.2.2.1 u₀)
    have hne_d : F.wilsonPlaq u₀ ≠ (d : ℝ) :=
      fun heq ↦ hu₀_ne1 ((hlaws.2.2.2.2.2.2.2 u₀).mp heq)
    have hpos : 0 < (d : ℝ) - F.wilsonPlaq u₀ :=
      sub_pos.mpr (lt_of_le_of_ne hle_d hne_d)
    refine ⟨(d : ℝ) - F.wilsonPlaq u₀, hpos, fun u hu ↦ ?_⟩
    by_contra hu_not
    have hmin := isMinOn_iff.mp hu₀_min u hu_not
    linarith
  · rw [Set.not_nonempty_iff_eq_empty, compl_empty_iff] at hne
    exact ⟨1, one_pos, fun u _ ↦ hne ▸ Set.mem_univ u⟩

private lemma mc_continuous_patchRelBoxLinks {G : Type*} [TopologicalSpace G]
    (M L : ℕ) (z₀ : Site4D (cube4 M)) (W : Link4D (cube4 M) → G) :
    Continuous (fun u_in : Subtype (relBoxLinkPred M L z₀) → G ↦
      patchRelBoxLinks M L z₀ u_in W) := by
  refine continuous_pi fun e ↦ ?_
  unfold patchRelBoxLinks
  by_cases he : relBoxLinkPred M L z₀ e
  · simp only [he, ↓reduceDIte]
    exact continuous_apply (⟨e, he⟩ : Subtype (relBoxLinkPred M L z₀))
  · simp only [he, ↓reduceDIte]
    exact continuous_const

private lemma mc_relBoxBianchi_cocycle {G_sc G : Type*} [Group G_sc] [Group G]
    (π_G : G_sc →* G) (hcent : π_G.ker ≤ Subgroup.center G_sc)
    [Fact (π_G.ker ≤ Subgroup.center G_sc)]
    {M : ℕ} [NeZero M]
    {V₁ V₆ : Set G_sc}
    (hV₁_symm : ∀ x ∈ V₁, x⁻¹ ∈ V₁)
    (hV₁_conj : ∀ (g : G_sc) {x : G_sc}, x ∈ V₁ → g * x * g⁻¹ ∈ V₁)
    (hprod6 : ∀ x₁ ∈ V₁, ∀ x₂ ∈ V₁, ∀ x₃ ∈ V₁, ∀ x₄ ∈ V₁, ∀ x₅ ∈ V₁, ∀ x₆ ∈ V₁,
      x₁ * x₂ * x₃ * x₄ * x₅ * x₆ ∈ V₆)
    (hV₆_ker : V₆ ∩ (π_G.ker : Set G_sc) = {1})
    (U : Link4D (cube4 M) → G_sc)
    (w_f : Plaquette4D (cube4 M) → G_sc)
    (z_loc : Plaquette4D (cube4 M) → π_G.ker)
    (c : Cube4D (cube4 M))
    (hfaces : ∀ i : Fin 6, w_f (cubeFacePlaq c i) ∈ V₁ ∧
      plaquetteHolonomy4D U (cubeFacePlaq c i) =
        (z_loc (cubeFacePlaq c i)).1 * w_f (cubeFacePlaq c i)) :
    torusD2 (cube4 M) (Additive π_G.ker) (fun p ↦ Additive.ofMul (z_loc p)) c = 0 := by
  rcases c with ⟨x, ⟨⟨p_ax, q_ax, r_ax⟩, ⟨hpq, hqr⟩⟩⟩
  let c₀ : Cube4D (cube4 M) := (x, ⟨(p_ax, q_ax, r_ax), ⟨hpq, hqr⟩⟩)
  have hbianchi := cube3BianchiProd_eq_one U x p_ax q_ax r_ax
  unfold cube3BianchiProd cube4DTransportedFace at hbianchi
  have ho0 : orientedPlaqHolonomy4D U x p_ax q_ax =
    plaquetteHolonomy4D U (cubeFacePlaq c₀ 0) := rfl
  have ho1 : orientedPlaqHolonomy4D U (shiftSite4D x q_ax) p_ax r_ax =
    plaquetteHolonomy4D U (cubeFacePlaq c₀ 1) := rfl
  have ho2 : orientedPlaqHolonomy4D U x q_ax r_ax =
    plaquetteHolonomy4D U (cubeFacePlaq c₀ 2) := rfl
  have ho3 : orientedPlaqHolonomy4D U (shiftSite4D x r_ax) p_ax q_ax =
    plaquetteHolonomy4D U (cubeFacePlaq c₀ 3) := rfl
  have ho4 : orientedPlaqHolonomy4D U x p_ax r_ax =
    plaquetteHolonomy4D U (cubeFacePlaq c₀ 4) := rfl
  have ho5 : orientedPlaqHolonomy4D U (shiftSite4D x p_ax) q_ax r_ax =
    plaquetteHolonomy4D U (cubeFacePlaq c₀ 5) := rfl
  rw [ho0, ho1, ho2, ho3, ho4, ho5] at hbianchi
  let z0 : G_sc := (z_loc (cubeFacePlaq c₀ 0)).1
  let z1 : G_sc := (z_loc (cubeFacePlaq c₀ 1)).1
  let z2 : G_sc := (z_loc (cubeFacePlaq c₀ 2)).1
  let z3 : G_sc := (z_loc (cubeFacePlaq c₀ 3)).1
  let z4 : G_sc := (z_loc (cubeFacePlaq c₀ 4)).1
  let z5 : G_sc := (z_loc (cubeFacePlaq c₀ 5)).1
  let v0 : G_sc := w_f (cubeFacePlaq c₀ 0)
  let v1 : G_sc := U (x, q_ax) * w_f (cubeFacePlaq c₀ 1) * (U (x, q_ax))⁻¹
  let v2 : G_sc := w_f (cubeFacePlaq c₀ 2)
  let v3 : G_sc := U (x, r_ax) * (w_f (cubeFacePlaq c₀ 3))⁻¹ * (U (x, r_ax))⁻¹
  let v4 : G_sc := (w_f (cubeFacePlaq c₀ 4))⁻¹
  let v5 : G_sc := U (x, p_ax) * (w_f (cubeFacePlaq c₀ 5))⁻¹ * (U (x, p_ax))⁻¹
  have hc_comm : ∀ {z : G_sc}, z ∈ Subgroup.center G_sc → ∀ g : G_sc, g * z = z * g :=
    fun hz g ↦ Subgroup.mem_center_iff.mp hz g
  have hz1c : z1 ∈ Subgroup.center G_sc := hcent (z_loc (cubeFacePlaq c₀ 1)).2
  have hz2c : z2 ∈ Subgroup.center G_sc := hcent (z_loc (cubeFacePlaq c₀ 2)).2
  have hz3c : z3 ∈ Subgroup.center G_sc := hcent (z_loc (cubeFacePlaq c₀ 3)).2
  have hz4c : z4 ∈ Subgroup.center G_sc := hcent (z_loc (cubeFacePlaq c₀ 4)).2
  have hz5c : z5 ∈ Subgroup.center G_sc := hcent (z_loc (cubeFacePlaq c₀ 5)).2
  have hf0 : plaquetteHolonomy4D U (cubeFacePlaq c₀ 0) = z0 * v0 := (hfaces 0).2
  have hf1 : U (x, q_ax) * plaquetteHolonomy4D U (cubeFacePlaq c₀ 1) * (U (x, q_ax))⁻¹ =
      z1 * v1 := by
    rw [(hfaces 1).2]
    change U (x, q_ax) * (z1 * w_f (cubeFacePlaq c₀ 1)) * (U (x, q_ax))⁻¹ =
      z1 * (U (x, q_ax) * w_f (cubeFacePlaq c₀ 1) * (U (x, q_ax))⁻¹)
    calc U (x, q_ax) * (z1 * w_f (cubeFacePlaq c₀ 1)) * (U (x, q_ax))⁻¹
        = (U (x, q_ax) * z1) * w_f (cubeFacePlaq c₀ 1) * (U (x, q_ax))⁻¹ := by simp only [mul_assoc]
      _ = z1 * (U (x, q_ax) * w_f (cubeFacePlaq c₀ 1) * (U (x, q_ax))⁻¹) := by
            rw [hc_comm hz1c (U (x, q_ax))]; simp only [mul_assoc]
  have hf2 : plaquetteHolonomy4D U (cubeFacePlaq c₀ 2) = z2 * v2 := (hfaces 2).2
  have hf3 : U (x, r_ax) * (plaquetteHolonomy4D U (cubeFacePlaq c₀ 3))⁻¹ * (U (x, r_ax))⁻¹ =
      z3⁻¹ * v3 := by
    rw [(hfaces 3).2]
    have hinv : (z3 * w_f (cubeFacePlaq c₀ 3))⁻¹ = z3⁻¹ * (w_f (cubeFacePlaq c₀ 3))⁻¹ := by
      rw [_root_.mul_inv_rev, hc_comm (Subgroup.inv_mem _ hz3c) (w_f (cubeFacePlaq c₀ 3))⁻¹]
    rw [hinv]
    change U (x, r_ax) * (z3⁻¹ * (w_f (cubeFacePlaq c₀ 3))⁻¹) * (U (x, r_ax))⁻¹ =
      z3⁻¹ * (U (x, r_ax) * (w_f (cubeFacePlaq c₀ 3))⁻¹ * (U (x, r_ax))⁻¹)
    calc U (x, r_ax) * (z3⁻¹ * (w_f (cubeFacePlaq c₀ 3))⁻¹) * (U (x, r_ax))⁻¹
        = (U (x, r_ax) * z3⁻¹) * (w_f (cubeFacePlaq c₀ 3))⁻¹ * (U (x, r_ax))⁻¹ := by
            simp only [mul_assoc]
      _ = z3⁻¹ * (U (x, r_ax) * (w_f (cubeFacePlaq c₀ 3))⁻¹ * (U (x, r_ax))⁻¹) := by
            rw [hc_comm (Subgroup.inv_mem _ hz3c) (U (x, r_ax))]; simp only [mul_assoc]
  have hf4 : (plaquetteHolonomy4D U (cubeFacePlaq c₀ 4))⁻¹ = z4⁻¹ * v4 := by
    rw [(hfaces 4).2, _root_.mul_inv_rev, hc_comm (Subgroup.inv_mem _ hz4c) v4]
  have hf5 : U (x, p_ax) * (plaquetteHolonomy4D U (cubeFacePlaq c₀ 5))⁻¹ * (U (x, p_ax))⁻¹ =
      z5⁻¹ * v5 := by
    rw [(hfaces 5).2]
    have hinv : (z5 * w_f (cubeFacePlaq c₀ 5))⁻¹ = z5⁻¹ * (w_f (cubeFacePlaq c₀ 5))⁻¹ := by
      rw [_root_.mul_inv_rev, hc_comm (Subgroup.inv_mem _ hz5c) (w_f (cubeFacePlaq c₀ 5))⁻¹]
    rw [hinv]
    change U (x, p_ax) * (z5⁻¹ * (w_f (cubeFacePlaq c₀ 5))⁻¹) * (U (x, p_ax))⁻¹ =
      z5⁻¹ * (U (x, p_ax) * (w_f (cubeFacePlaq c₀ 5))⁻¹ * (U (x, p_ax))⁻¹)
    calc U (x, p_ax) * (z5⁻¹ * (w_f (cubeFacePlaq c₀ 5))⁻¹) * (U (x, p_ax))⁻¹
        = (U (x, p_ax) * z5⁻¹) * (w_f (cubeFacePlaq c₀ 5))⁻¹ * (U (x, p_ax))⁻¹ := by
            simp only [mul_assoc]
      _ = z5⁻¹ * (U (x, p_ax) * (w_f (cubeFacePlaq c₀ 5))⁻¹ * (U (x, p_ax))⁻¹) := by
            rw [hc_comm (Subgroup.inv_mem _ hz5c) (U (x, p_ax))]; simp only [mul_assoc]
  rw [hf0, hf1, hf2, hf3, hf4, hf5] at hbianchi
  have hfactor_z : z0 * v0 * (z1 * v1) * (z2 * v2) * (z3⁻¹ * v3) * (z4⁻¹ * v4) *
        (z5⁻¹ * v5) =
      (z0 * z1 * z2 * z3⁻¹ * z4⁻¹ * z5⁻¹) * (v0 * v1 * v2 * v3 * v4 * v5) := by
    calc z0 * v0 * (z1 * v1) * (z2 * v2) * (z3⁻¹ * v3) * (z4⁻¹ * v4) * (z5⁻¹ * v5)
        = z0 * (v0 * z1) * v1 * (z2 * v2) * (z3⁻¹ * v3) * (z4⁻¹ * v4) * (z5⁻¹ * v5) := by
            simp only [mul_assoc]
      _ = z0 * z1 * ((v0 * v1) * z2) * v2 * (z3⁻¹ * v3) * (z4⁻¹ * v4) * (z5⁻¹ * v5) := by
            rw [hc_comm hz1c v0]; simp only [mul_assoc]
      _ = z0 * z1 * z2 * ((v0 * v1 * v2) * z3⁻¹) * v3 * (z4⁻¹ * v4) * (z5⁻¹ * v5) := by
            rw [hc_comm hz2c (v0 * v1)]; simp only [mul_assoc]
      _ = z0 * z1 * z2 * z3⁻¹ * ((v0 * v1 * v2 * v3) * z4⁻¹) * v4 * (z5⁻¹ * v5) := by
            rw [hc_comm (Subgroup.inv_mem _ hz3c) (v0 * v1 * v2)]; simp only [mul_assoc]
      _ = z0 * z1 * z2 * z3⁻¹ * z4⁻¹ * ((v0 * v1 * v2 * v3 * v4) * z5⁻¹) * v5 := by
            rw [hc_comm (Subgroup.inv_mem _ hz4c) (v0 * v1 * v2 * v3)]; simp only [mul_assoc]
      _ = (z0 * z1 * z2 * z3⁻¹ * z4⁻¹ * z5⁻¹) * (v0 * v1 * v2 * v3 * v4 * v5) := by
            rw [hc_comm (Subgroup.inv_mem _ hz5c) (v0 * v1 * v2 * v3 * v4)]; simp only [mul_assoc]
  rw [hfactor_z] at hbianchi
  have hd2_add : torusD2 (cube4 M) (Additive π_G.ker) (fun p ↦ Additive.ofMul (z_loc p)) c₀ =
      -(Additive.ofMul (z_loc (cubeFacePlaq c₀ 0)) +
        Additive.ofMul (z_loc (cubeFacePlaq c₀ 1)) +
        Additive.ofMul (z_loc (cubeFacePlaq c₀ 2)) -
        Additive.ofMul (z_loc (cubeFacePlaq c₀ 3)) -
        Additive.ofMul (z_loc (cubeFacePlaq c₀ 4)) -
        Additive.ofMul (z_loc (cubeFacePlaq c₀ 5))) := by
    unfold torusD2
    dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, cubeFacePlaq, c₀]
    abel
  have hd2_val : (Additive.toMul
      (torusD2 (cube4 M) (Additive π_G.ker) (fun p ↦ Additive.ofMul (z_loc p)) c₀)).1 =
      v0 * v1 * v2 * v3 * v4 * v5 := by
    rw [hd2_add]
    have hto : (Additive.toMul
        (-(Additive.ofMul (z_loc (cubeFacePlaq c₀ 0)) +
          Additive.ofMul (z_loc (cubeFacePlaq c₀ 1)) +
          Additive.ofMul (z_loc (cubeFacePlaq c₀ 2)) -
          Additive.ofMul (z_loc (cubeFacePlaq c₀ 3)) -
          Additive.ofMul (z_loc (cubeFacePlaq c₀ 4)) -
          Additive.ofMul (z_loc (cubeFacePlaq c₀ 5))))).1 =
        (z0 * z1 * z2 * z3⁻¹ * z4⁻¹ * z5⁻¹)⁻¹ := by
      simp only [toMul_neg, toMul_sub, toMul_add, toMul_ofMul, div_eq_mul_inv,
        Subgroup.coe_mul, Subgroup.coe_inv]
      rfl
    rw [hto]
    exact inv_eq_of_mul_eq_one_right hbianchi
  have hv_V₆ : v0 * v1 * v2 * v3 * v4 * v5 ∈ V₆ :=
    hprod6 v0 (hfaces 0).1
      v1 (hV₁_conj (U (x, q_ax)) (hfaces 1).1)
      v2 (hfaces 2).1
      v3 (hV₁_conj (U (x, r_ax)) (hV₁_symm _ (hfaces 3).1))
      v4 (hV₁_symm _ (hfaces 4).1)
      v5 (hV₁_conj (U (x, p_ax)) (hV₁_symm _ (hfaces 5).1))
  have hmV₆ : (Additive.toMul
      (torusD2 (cube4 M) (Additive π_G.ker) (fun p ↦ Additive.ofMul (z_loc p)) c₀)).1 ∈ V₆ := by
    rw [hd2_val]; exact hv_V₆
  have hker_mem := (Additive.toMul
    (torusD2 (cube4 M) (Additive π_G.ker) (fun p ↦ Additive.ofMul (z_loc p)) c₀)).2
  have hm1 : (Additive.toMul
      (torusD2 (cube4 M) (Additive π_G.ker) (fun p ↦ Additive.ofMul (z_loc p)) c₀)).1 ∈
      ({1} : Set G_sc) := by
    rw [← hV₆_ker]
    exact ⟨hmV₆, hker_mem⟩
  exact Additive.toMul.injective (Subtype.ext (Set.mem_singleton_iff.mp hm1))

/-- **`MCUV2b` (`mcRelBoxCondExpect_quotient_sub_sheetTamed_piG_le` — zero open hypotheses):**
    Faithful-companion `π_G`-kernel relative-box conditional expectation bound:
    1. When `π_G.ker = ⊥` (every simply connected group, including `Spin(4k)`!),
       `sheetTamedCoverPlaq F_sc π_G s_G β α = s_G ∘ π_G` identically for all `β ≠ 0` and `α : ℝ`;
    2. Across **every** central cover `π_G : G_sc →* G` equipped with
       `F_faith : FaithfulGaugeCarrier G d_F`,
       for every `2 ≤ L_box`, `L_box + 2 ≤ M`, `0 < β`, `0 ≤ α`, every `π_G.ker`-1-cochain-invariant
       continuous observable `Φ_sc` (covering **all four summands of `FullChannelIdx4D`, including
       `embedAuxLoopPoly4D` for `F_faith.rep`** via `MCLU1a`!), and every exterior `W`:
       `|relBoxCondExpect G_sc (s_G ∘ π_G) β M L_box z₀ Φ_sc W -
         relBoxCondExpect G_sc (sheetTamedCoverPlaq F_sc π_G s_G β α) β M L_box z₀ Φ_sc W| ≤
         4 * B_Φ * (mcRelBoxCondProbLFPiG F_sc F_faith s_G π_G δ_sc δ_lift β M L_box z₀ W +
           6 * (L_box : ℝ) ^ 4 * |π_G.ker| * exp(-α * (δ_Z / 2)))`. -/
theorem mcRelBoxCondExpect_quotient_sub_sheetTamed_piG_le
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (F_faith : FaithfulGaugeCarrier G d_F)
    {s_G : G → ℝ} (hs_G : Continuous s_G)
    (π_G : G_sc →* G) (hπG_cont : Continuous π_G) (hπG_surj : Function.Surjective π_G)
    (hcent : π_G.ker ≤ Subgroup.center G_sc)
    [Fintype π_G.ker] :
    (π_G.ker = ⊥ → ∀ (β α : ℝ) (u : G_sc),
      sheetTamedCoverPlaq F_sc π_G s_G β α u = s_G (π_G u)) ∧
    ∃ (δ_sc δ_lift δ_Z : ℝ),
      0 < δ_sc ∧ 0 < δ_lift ∧ 0 < δ_Z ∧
      ∀ {M L_box : ℕ} [NeZero M], 2 ≤ L_box → L_box + 2 ≤ M →
        ∀ (z₀ : Site4D (cube4 M)) {β α : ℝ}, 0 < β → 0 ≤ α →
        ∀ {Φ_sc : (Link4D (cube4 M) → G_sc) → ℝ}, Continuous Φ_sc →
          (∀ (η : Link4D (cube4 M) → π_G.ker) (U : Link4D (cube4 M) → G_sc),
            Φ_sc (fun e ↦ (η e).1 * U e) = Φ_sc U) →
          ∀ {B_Φ : ℝ}, 0 ≤ B_Φ → (∀ U, |Φ_sc U| ≤ B_Φ) →
          ∀ (W : Link4D (cube4 M) → G_sc),
            |relBoxCondExpect G_sc (s_G ∘ π_G) β M L_box z₀ Φ_sc W -
              relBoxCondExpect G_sc
                (sheetTamedCoverPlaq F_sc π_G s_G β α) β M L_box z₀ Φ_sc W| ≤
              4 * B_Φ *
                (mcRelBoxCondProbLFPiG F_sc F_faith s_G π_G δ_sc δ_lift β M L_box z₀ W +
                  6 * (L_box : ℝ) ^ 4 * (Fintype.card π_G.ker : ℝ) *
                    Real.exp (-(α * (δ_Z / 2)))) := by
  have hbot_eq : π_G.ker = ⊥ → ∀ (β α : ℝ) (u : G_sc),
      sheetTamedCoverPlaq F_sc π_G s_G β α u = s_G (π_G u) := by
    intro hbot β α u
    have hcard1 : (Finset.univ : Finset π_G.ker) = {1} := by
      ext z
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      have hz : z.1 ∈ (⊥ : Subgroup G_sc) := hbot ▸ z.2
      exact Subtype.ext (Subgroup.mem_bot.mp hz)
    have hsw1 : sheetWeight F_sc π_G α u = 1 := by
      unfold sheetWeight
      rw [hcard1, Finset.sum_singleton, Subgroup.coe_one, inv_one, one_mul,
        div_self (Real.exp_pos _).ne']
    unfold sheetTamedCoverPlaq
    rw [hsw1, Real.log_one, mul_zero, add_zero]
  refine ⟨hbot_eq, ?_⟩
  have hs_pull_cont : Continuous (s_G ∘ π_G) := hs_G.comp hπG_cont
  have htomb := tomboulis_sheet_partition_of_unity_and_cochain_invariance
    F_sc π_G hcent s_G hs_pull_cont (cube4 1)
  have hsw_pos := htomb.1
  have hsw_pou := htomb.2.1
  obtain ⟨δ_Z, hδ_Z_pos, hsupp_Z⟩ := htomb.2.2.1
  obtain ⟨V₁, V₆, locLift, hV₁_open, h1V₁, hV₁_symm, hV₁_conj,
    _, _, _, hprod6, hV₆_ker, _, _, _, _, _, hloc_props⟩ :=
    exists_finite_ker_small_field_neighborhoods π_G hπG_cont hπG_surj (Set.toFinite _)
  have hlaws_sc := faithful_wilsonPlaq_laws F_sc
  have hlaws_F := faithful_wilsonPlaq_laws F_faith
  let V₁' : Set G_sc := V₁ ∩ {w : G_sc | (d_sc : ℝ) - F_sc.wilsonPlaq w < δ_Z / 4}
  have hV₁'_open : IsOpen V₁' :=
    hV₁_open.inter (isOpen_lt (continuous_const.sub hlaws_sc.2.1) continuous_const)
  have h1V₁' : (1 : G_sc) ∈ V₁' := by
    refine ⟨h1V₁, ?_⟩
    change (d_sc : ℝ) - F_sc.wilsonPlaq 1 < δ_Z / 4
    rw [hlaws_sc.2.2.2.2.1, sub_self]; linarith
  obtain ⟨δ_sc, hδ_sc_pos, hδ_sc_in_V₁'⟩ :=
    mc_exists_faithful_nhds_threshold F_sc hV₁'_open h1V₁'
  have hopen_map : IsOpenMap π_G := isOpenMap_of_continuous_surjective_hom π_G hπG_cont hπG_surj
  have hW'_open : IsOpen (π_G '' V₁') := hopen_map V₁' hV₁'_open
  have h1W' : (1 : G) ∈ π_G '' V₁' := ⟨1, h1V₁', map_one π_G⟩
  obtain ⟨δ_lift, hδ_lift_pos, hW'_of_def⟩ :=
    mc_exists_faithful_nhds_threshold F_faith hW'_open h1W'
  refine ⟨δ_sc, δ_lift, δ_Z, hδ_sc_pos, hδ_lift_pos, hδ_Z_pos, ?_⟩
  intro M L_box iM hL hM z₀ β α hβ hα Φ_sc hΦ_cont hΦ_inv B_Φ hB_Φ hΦ_le W
  classical
  have : NeZero M := iM
  have : Fact (π_G.ker ≤ Subgroup.center G_sc) := ⟨hcent⟩
  have : IsProbabilityMeasure (relBoxHaar G_sc M L_box z₀) := by
    unfold relBoxHaar; infer_instance
  let P_in := Subtype (relBoxPlaqPred M L_box z₀)
  let E_in := Subtype (relBoxLinkPred M L_box z₀)
  let s_pull : G_sc → ℝ := s_G ∘ π_G
  let s_tamed : G_sc → ℝ := sheetTamedCoverPlaq F_sc π_G s_G β α
  have hplaq_patch_out : ∀ (u_in : E_in → G_sc) {p : Plaquette4D (cube4 M)},
      ¬ relBoxPlaqPred M L_box z₀ p →
      plaquetteHolonomy4D (patchRelBoxLinks M L_box z₀ u_in W) p =
        plaquetteHolonomy4D W p := by
    intro u_in p hnot
    have hno_edge : ∀ i : Fin 4, ¬ relBoxLinkPred M L_box z₀ (plaqEdgeLink p i) :=
      fun i hi ↦ hnot ((plaq_touches_relBoxLink_iff_relBoxPlaq hL hM z₀ p).mp ⟨i, hi⟩)
    have h0 := hno_edge 0; have h1 := hno_edge 1
    have h2 := hno_edge 2; have h3 := hno_edge 3
    dsimp only [plaqEdgeLink] at h0 h1 h2 h3
    unfold plaquetteHolonomy4D patchRelBoxLinks
    simp only [h0, h1, h2, h3, ↓reduceDIte]
  let intBoltz (s : G_sc → ℝ) (U : Link4D (cube4 M) → G_sc) : ℝ :=
    Real.exp (β * ∑ p ∈ Finset.univ.filter (relBoxPlaqPred M L_box z₀),
      s (plaquetteHolonomy4D U p))
  let extBoltz (s : G_sc → ℝ) (U : Link4D (cube4 M) → G_sc) : ℝ :=
    Real.exp (β * ∑ p ∈ Finset.univ.filter (fun p ↦ ¬ relBoxPlaqPred M L_box z₀ p),
      s (plaquetteHolonomy4D U p))
  have hboltz_split : ∀ (s : G_sc → ℝ) (u_in : E_in → G_sc),
      wilsonBoltzmann4D s β (patchRelBoxLinks M L_box z₀ u_in W) =
        extBoltz s W * intBoltz s (patchRelBoxLinks M L_box z₀ u_in W) := by
    intro s u_in
    have hext : extBoltz s (patchRelBoxLinks M L_box z₀ u_in W) = extBoltz s W := by
      dsimp only [extBoltz]
      congr 2
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [hplaq_patch_out u_in (Finset.mem_filter.mp hp).2]
    unfold wilsonBoltzmann4D wilsonAction4D
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (relBoxPlaqPred M L_box z₀),
      mul_add, Real.exp_add, mul_comm]
    dsimp only [intBoltz]
    rw [← hext]
  have hcond_eq : ∀ s : G_sc → ℝ,
      relBoxCondExpect G_sc s β M L_box z₀ Φ_sc W =
        (∫ u_in : E_in → G_sc,
            intBoltz s (patchRelBoxLinks M L_box z₀ u_in W) *
              Φ_sc (patchRelBoxLinks M L_box z₀ u_in W) ∂(relBoxHaar G_sc M L_box z₀)) /
          (∫ u_in : E_in → G_sc,
            intBoltz s (patchRelBoxLinks M L_box z₀ u_in W) ∂(relBoxHaar G_sc M L_box z₀)) := by
    intro s
    unfold relBoxCondExpect relBoxCondPartition
    have hn : ∀ u_in : E_in → G_sc,
        wilsonBoltzmann4D s β (patchRelBoxLinks M L_box z₀ u_in W) *
            Φ_sc (patchRelBoxLinks M L_box z₀ u_in W) =
          extBoltz s W * (intBoltz s (patchRelBoxLinks M L_box z₀ u_in W) *
            Φ_sc (patchRelBoxLinks M L_box z₀ u_in W)) :=
      fun u_in ↦ by rw [hboltz_split s u_in, mul_assoc]
    simp_rw [hn, hboltz_split s, integral_const_mul]
    exact mul_div_mul_left _ _ (Real.exp_pos _).ne'
  let LF := mcRelBoxLargeFieldSetPiG F_sc F_faith π_G δ_sc δ_lift M L_box z₀ W
  have hLF_meas : MeasurableSet LF := by
    have hpatch_c := mc_continuous_patchRelBoxLinks M L_box z₀ W
    have hc1 : IsClosed {u_in : E_in → G_sc |
        ∃ c ∈ Finset.univ.filter (relBoxCubePred M L_box z₀), ∃ i : Fin 6,
          ¬ relBoxPlaqPred M L_box z₀ (cubeFacePlaq c i) ∧
            δ_sc ≤ (d_sc : ℝ) -
              F_sc.wilsonPlaq
                (plaquetteHolonomy4D (patchRelBoxLinks M L_box z₀ u_in W) (cubeFacePlaq c i))} := by
      have heq_u : {u_in : E_in → G_sc |
          ∃ c ∈ Finset.univ.filter (relBoxCubePred M L_box z₀), ∃ i : Fin 6,
            ¬ relBoxPlaqPred M L_box z₀ (cubeFacePlaq c i) ∧
              δ_sc ≤ (d_sc : ℝ) -
                F_sc.wilsonPlaq
                  (plaquetteHolonomy4D (patchRelBoxLinks M L_box z₀ u_in W)
                    (cubeFacePlaq c i))} =
          ⋃ (c : Cube4D (cube4 M)), ⋃ (i : Fin 6),
            if c ∈ Finset.univ.filter (relBoxCubePred M L_box z₀) ∧
                ¬ relBoxPlaqPred M L_box z₀ (cubeFacePlaq c i) then
              {u_in | δ_sc ≤ (d_sc : ℝ) -
                F_sc.wilsonPlaq
                  (plaquetteHolonomy4D (patchRelBoxLinks M L_box z₀ u_in W) (cubeFacePlaq c i))}
            else ∅ := by
        ext u_in; simp only [Set.mem_iUnion]
        constructor
        · rintro ⟨c, hc, i, hnp, hdef⟩
          refine ⟨c, i, ?_⟩; split_ifs with hcond
          · exact hdef
          · exact absurd ⟨hc, hnp⟩ hcond
        · rintro ⟨c, i, hmem⟩; split_ifs at hmem with hcond
          · exact ⟨c, hcond.1, i, hcond.2, hmem⟩
          · cases hmem
      rw [heq_u]
      refine isClosed_iUnion_of_finite fun c ↦ isClosed_iUnion_of_finite fun i ↦ ?_
      split_ifs
      · exact isClosed_le continuous_const (continuous_const.sub
          (hlaws_sc.2.1.comp ((continuous_plaquetteHolonomy4D G_sc _).comp hpatch_c)))
      · exact isClosed_empty
    have hc2 : IsClosed {u_in : E_in → G_sc |
        ∃ p ∈ Finset.univ.filter (relBoxPlaqPred M L_box z₀),
          δ_lift ≤ (d_F : ℝ) -
            F_faith.wilsonPlaq
              (π_G (plaquetteHolonomy4D (patchRelBoxLinks M L_box z₀ u_in W) p))} := by
      have heq_u2 : {u_in : E_in → G_sc |
          ∃ p ∈ Finset.univ.filter (relBoxPlaqPred M L_box z₀),
            δ_lift ≤ (d_F : ℝ) -
              F_faith.wilsonPlaq
                (π_G (plaquetteHolonomy4D (patchRelBoxLinks M L_box z₀ u_in W) p))} =
          ⋃ (p : Plaquette4D (cube4 M)),
            if p ∈ Finset.univ.filter (relBoxPlaqPred M L_box z₀) then
              {u_in | δ_lift ≤ (d_F : ℝ) -
                F_faith.wilsonPlaq
                  (π_G (plaquetteHolonomy4D (patchRelBoxLinks M L_box z₀ u_in W) p))}
            else ∅ := by
        ext u_in; simp only [Set.mem_iUnion]
        constructor
        · rintro ⟨p, hp, hdef⟩; refine ⟨p, ?_⟩; split_ifs; exact hdef
        · rintro ⟨p, hmem⟩; split_ifs at hmem with hcond
          · exact ⟨p, hcond, hmem⟩
          · cases hmem
      rw [heq_u2]
      refine isClosed_iUnion_of_finite fun p ↦ ?_
      split_ifs
      · exact isClosed_le continuous_const (continuous_const.sub
          ((hlaws_F.2.1.comp hπG_cont).comp
            ((continuous_plaquetteHolonomy4D G_sc p).comp hpatch_c)))
      · exact isClosed_empty
    exact (hc1.union hc2).measurableSet
  have hLF_prob_eq : mcRelBoxCondProbLFPiG F_sc F_faith s_G π_G δ_sc δ_lift β M L_box z₀ W =
      (∫ u_in in LF, intBoltz s_pull (patchRelBoxLinks M L_box z₀ u_in W)
          ∂(relBoxHaar G_sc M L_box z₀)) /
        (∫ u_in : E_in → G_sc, intBoltz s_pull (patchRelBoxLinks M L_box z₀ u_in W)
          ∂(relBoxHaar G_sc M L_box z₀)) := by
    unfold mcRelBoxCondProbLFPiG relBoxCondPartition
    change (∫ u_in in LF, wilsonBoltzmann4D s_pull β (patchRelBoxLinks M L_box z₀ u_in W)
          ∂(relBoxHaar G_sc M L_box z₀)) /
        (∫ u_in : E_in → G_sc, wilsonBoltzmann4D s_pull β (patchRelBoxLinks M L_box z₀ u_in W)
          ∂(relBoxHaar G_sc M L_box z₀)) = _
    simp_rw [hboltz_split s_pull]
    rw [integral_const_mul, integral_const_mul]
    have hext_ne : extBoltz s_pull W ≠ 0 := by
      dsimp only [extBoltz]; exact (Real.exp_pos _).ne'
    exact mul_div_mul_left _ _ hext_ne
  let extEta : (E_in → π_G.ker) → (Link4D (cube4 M) → π_G.ker) :=
    fun η_in e ↦ if he : relBoxLinkPred M L_box z₀ e then η_in ⟨e, he⟩ else 1
  let d1_in : (E_in → π_G.ker) → (P_in → π_G.ker) :=
    fun η_in p ↦
      Additive.toMul
        (torusD1 (cube4 M) (Additive π_G.ker) (fun e ↦ Additive.ofMul (extEta η_in e)) p.1)
  let B_in : Finset (P_in → π_G.ker) := Finset.univ.image d1_in
  have h1_mem_Bin : (fun _ : P_in ↦ (1 : π_G.ker)) ∈ B_in := by
    refine Finset.mem_image.mpr ⟨fun _ ↦ 1, Finset.mem_univ _, ?_⟩
    funext p; dsimp only [d1_in, extEta]
    have h0 : (fun e : Link4D (cube4 M) ↦
        Additive.ofMul (if he : relBoxLinkPred M L_box z₀ e then (1 : π_G.ker) else 1)) = 0 := by
      funext e; split_ifs <;> rfl
    rw [h0, map_zero]; rfl
  have hBin_pos : (0 : ℝ) < (B_in.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_, h1_mem_Bin⟩)
  have htamed_int_eq : ∀ U : Link4D (cube4 M) → G_sc,
      intBoltz s_tamed U =
        intBoltz s_pull U * ∏ p : P_in, sheetWeight F_sc π_G α (plaquetteHolonomy4D U p.1) := by
    intro U
    dsimp only [intBoltz]
    have hprod_sub : (∏ p : P_in, sheetWeight F_sc π_G α (plaquetteHolonomy4D U p.1)) =
        ∏ p ∈ Finset.univ.filter (relBoxPlaqPred M L_box z₀),
          sheetWeight F_sc π_G α (plaquetteHolonomy4D U p) :=
      (Finset.prod_subtype (Finset.univ.filter (relBoxPlaqPred M L_box z₀))
        (fun _ ↦ Finset.mem_filter_univ _)
        (fun p ↦ sheetWeight F_sc π_G α (plaquetteHolonomy4D U p))).symm
    rw [hprod_sub]
    have hfac : ∀ p ∈ Finset.univ.filter (relBoxPlaqPred M L_box z₀),
        Real.exp (β * s_tamed (plaquetteHolonomy4D U p)) =
          Real.exp (β * s_pull (plaquetteHolonomy4D U p)) *
            sheetWeight F_sc π_G α (plaquetteHolonomy4D U p) := fun p _ ↦ by
      dsimp only [s_tamed, sheetTamedCoverPlaq, s_pull, Function.comp_def]
      rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hβ.ne', one_mul, Real.exp_add,
        Real.exp_log (hsw_pos α _).1]
    rw [Finset.mul_sum, Real.exp_sum, Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl hfac
  let W_sheet : (P_in → π_G.ker) → (Link4D (cube4 M) → G_sc) → ℝ :=
    fun ω_in U ↦ ∏ p : P_in, sheetWeight F_sc π_G α ((ω_in p).1⁻¹ * plaquetteHolonomy4D U p.1)
  have hsw_u_cont : ∀ (z : G_sc) (p : Plaquette4D (cube4 M)),
      Continuous (fun u_in : E_in → G_sc ↦
        sheetWeight F_sc π_G α
          (z * plaquetteHolonomy4D (patchRelBoxLinks M L_box z₀ u_in W) p)) := by
    intro z p
    have hp_c := (continuous_plaquetteHolonomy4D G_sc p).comp
      (mc_continuous_patchRelBoxLinks M L_box z₀ W)
    unfold sheetWeight
    refine Continuous.div ?_ ?_ (fun _ ↦ (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _)
      ⟨1, Finset.mem_univ 1⟩).ne')
    · exact Real.continuous_exp.comp
        (continuous_const.mul (hlaws_sc.2.1.comp (continuous_const.mul hp_c)))
    · exact continuous_finsetSum Finset.univ fun w _ ↦
        Real.continuous_exp.comp (continuous_const.mul
          (hlaws_sc.2.1.comp (continuous_const.mul (continuous_const.mul hp_c))))
  have hintB_cont : Continuous (fun u_in : E_in → G_sc ↦
      intBoltz s_pull (patchRelBoxLinks M L_box z₀ u_in W)) :=
    Real.continuous_exp.comp (continuous_const.mul
      (continuous_finsetSum _ fun p _ ↦ hs_pull_cont.comp
        ((continuous_plaquetteHolonomy4D G_sc p).comp
          (mc_continuous_patchRelBoxLinks M L_box z₀ W))))
  have hBin_haar : ∀ ω_in ∈ B_in, ∀ (Ψ : (Link4D (cube4 M) → G_sc) → ℝ),
      Continuous Ψ →
      (∀ (η : Link4D (cube4 M) → π_G.ker) (U : Link4D (cube4 M) → G_sc),
        Ψ (fun e ↦ (η e).1 * U e) = Ψ U) →
      (∫ u_in : E_in → G_sc,
          intBoltz s_pull (patchRelBoxLinks M L_box z₀ u_in W) *
            W_sheet ω_in (patchRelBoxLinks M L_box z₀ u_in W) *
            Ψ (patchRelBoxLinks M L_box z₀ u_in W) ∂(relBoxHaar G_sc M L_box z₀)) =
        ∫ u_in : E_in → G_sc,
          intBoltz s_pull (patchRelBoxLinks M L_box z₀ u_in W) *
            (∏ p : P_in,
              sheetWeight F_sc π_G α
                (plaquetteHolonomy4D (patchRelBoxLinks M L_box z₀ u_in W) p.1)) *
            Ψ (patchRelBoxLinks M L_box z₀ u_in W) ∂(relBoxHaar G_sc M L_box z₀) := by
    intro ω_in hω Ψ hΨ_cont hΨ_inv
    obtain ⟨η_in, _, rfl⟩ := Finset.mem_image.mp hω
    let m_in : E_in → G_sc := fun e ↦ (η_in e).1
    have hm_mp : MeasurePreserving (fun u_in : E_in → G_sc ↦ m_in * u_in)
        (relBoxHaar G_sc M L_box z₀) (relBoxHaar G_sc M L_box z₀) := by
      unfold relBoxHaar
      exact MeasureTheory.measurePreserving_pi
        (fun _ : E_in ↦ probHaar G_sc) (fun _ : E_in ↦ probHaar G_sc)
        (fun e ↦ ⟨measurable_const_mul (m_in e), probHaar_mul_left G_sc (m_in e)⟩)
    let LHS_fn : (E_in → G_sc) → ℝ := fun u_in ↦
      intBoltz s_pull (patchRelBoxLinks M L_box z₀ u_in W) *
        W_sheet (d1_in η_in) (patchRelBoxLinks M L_box z₀ u_in W) *
        Ψ (patchRelBoxLinks M L_box z₀ u_in W)
    have hLHS_cont : Continuous LHS_fn :=
      (hintB_cont.mul (continuous_finsetProd Finset.univ fun p _ ↦
        hsw_u_cont (d1_in η_in p).1⁻¹ p.1)).mul
        (hΨ_cont.comp (mc_continuous_patchRelBoxLinks M L_box z₀ W))
    have hmap := integral_map (μ := relBoxHaar G_sc M L_box z₀) hm_mp.measurable.aemeasurable
      (f := LHS_fn) (by rw [hm_mp.map_eq]; exact hLHS_cont.aestronglyMeasurable)
    rw [hm_mp.map_eq] at hmap
    change (∫ u_in : E_in → G_sc, LHS_fn u_in ∂(relBoxHaar G_sc M L_box z₀)) = _
    rw [hmap]
    refine integral_congr_ae (Eventually.of_forall fun u_in ↦ ?_)
    dsimp only [LHS_fn]
    let U₀ := patchRelBoxLinks M L_box z₀ u_in W
    have hpatch_mul : patchRelBoxLinks M L_box z₀ (m_in * u_in) W =
        fun e ↦ (extEta η_in e).1 * U₀ e := by
      funext e; dsimp only [U₀, patchRelBoxLinks, extEta]
      by_cases he : relBoxLinkPred M L_box z₀ e
      · simp only [he, ↓reduceDIte, Pi.mul_apply, m_in]
      · simp only [he, ↓reduceDIte, Subgroup.coe_one, one_mul]
    have hΨ_eq : Ψ (patchRelBoxLinks M L_box z₀ (m_in * u_in) W) = Ψ U₀ := by
      rw [hpatch_mul]; exact hΨ_inv (extEta η_in) U₀
    have hboltz_eq : intBoltz s_pull (patchRelBoxLinks M L_box z₀ (m_in * u_in) W) =
        intBoltz s_pull U₀ := by
      rw [hpatch_mul]; dsimp only [intBoltz]
      congr 2; refine Finset.sum_congr rfl fun p _ ↦ ?_
      dsimp only [s_pull, Function.comp_def]
      congr 1; unfold plaquetteHolonomy4D
      simp only [map_mul, map_inv, MonoidHom.mem_ker.mp (extEta η_in _).2, one_mul]
    have hhol_mul : ∀ p : P_in,
        plaquetteHolonomy4D (patchRelBoxLinks M L_box z₀ (m_in * u_in) W) p.1 =
          (d1_in η_in p).1 * plaquetteHolonomy4D U₀ p.1 := by
      rintro ⟨⟨x, ⟨⟨a, b_ax⟩, hab⟩⟩, hp_in⟩
      rw [hpatch_mul]
      let u1 := extEta η_in (x, a)
      let u2 := extEta η_in (shiftSite4D x a, b_ax)
      let u3 := extEta η_in (shiftSite4D x b_ax, a)
      let u4 := extEta η_in (x, b_ax)
      have hc2 : ∀ g : G_sc, g * u2.1 = u2.1 * g := Subgroup.mem_center_iff.mp (hcent u2.2)
      have hc3 : ∀ g : G_sc, g * (u3.1)⁻¹ = (u3.1)⁻¹ * g :=
        Subgroup.mem_center_iff.mp (Subgroup.inv_mem _ (hcent u3.2))
      have hc4 : ∀ g : G_sc, g * (u4.1)⁻¹ = (u4.1)⁻¹ * g :=
        Subgroup.mem_center_iff.mp (Subgroup.inv_mem _ (hcent u4.2))
      have hfactor : plaquetteHolonomy4D (fun e ↦ (extEta η_in e).1 * U₀ e)
            (x, ⟨(a, b_ax), hab⟩) =
          (u1 * u2 * u3⁻¹ * u4⁻¹).1 * plaquetteHolonomy4D U₀ (x, ⟨(a, b_ax), hab⟩) := by
        unfold plaquetteHolonomy4D
        dsimp only
        have h3 : (u3.1 * U₀ (shiftSite4D x b_ax, a))⁻¹ =
            (u3.1)⁻¹ * (U₀ (shiftSite4D x b_ax, a))⁻¹ := by
          rw [_root_.mul_inv_rev, hc3 (U₀ (shiftSite4D x b_ax, a))⁻¹]
        have h4 : (u4.1 * U₀ (x, b_ax))⁻¹ = (u4.1)⁻¹ * (U₀ (x, b_ax))⁻¹ := by
          rw [_root_.mul_inv_rev, hc4 (U₀ (x, b_ax))⁻¹]
        rw [h3, h4]
        simp only [Subgroup.coe_mul, Subgroup.coe_inv]
        calc (u1.1 * U₀ (x, a)) * (u2.1 * U₀ (shiftSite4D x a, b_ax)) *
              ((u3.1)⁻¹ * (U₀ (shiftSite4D x b_ax, a))⁻¹) *
              ((u4.1)⁻¹ * (U₀ (x, b_ax))⁻¹)
            = u1.1 * (U₀ (x, a) * u2.1) * U₀ (shiftSite4D x a, b_ax) *
                ((u3.1)⁻¹ * (U₀ (shiftSite4D x b_ax, a))⁻¹) *
                ((u4.1)⁻¹ * (U₀ (x, b_ax))⁻¹) := by group
          _ = u1.1 * u2.1 * ((U₀ (x, a) * U₀ (shiftSite4D x a, b_ax)) * (u3.1)⁻¹) *
                (U₀ (shiftSite4D x b_ax, a))⁻¹ * ((u4.1)⁻¹ * (U₀ (x, b_ax))⁻¹) := by
                rw [hc2 (U₀ (x, a))]; group
          _ = u1.1 * u2.1 * (u3.1)⁻¹ *
                ((U₀ (x, a) * U₀ (shiftSite4D x a, b_ax) *
                  (U₀ (shiftSite4D x b_ax, a))⁻¹) * (u4.1)⁻¹) *
                (U₀ (x, b_ax))⁻¹ := by rw [hc3 _]; group
          _ = (u1.1 * u2.1 * (u3.1)⁻¹ * (u4.1)⁻¹) *
                (U₀ (x, a) * U₀ (shiftSite4D x a, b_ax) *
                  (U₀ (shiftSite4D x b_ax, a))⁻¹ * (U₀ (x, b_ax))⁻¹) := by
                rw [hc4 _]; group
      have hd1_eq : d1_in η_in ⟨⟨x, ⟨⟨a, b_ax⟩, hab⟩⟩, hp_in⟩ = u1 * u2 * u3⁻¹ * u4⁻¹ := by
        change Additive.toMul ((Additive.ofMul u2 - Additive.ofMul u4) -
          (Additive.ofMul u3 - Additive.ofMul u1)) = u1 * u2 * u3⁻¹ * u4⁻¹
        rw [toMul_sub, toMul_sub, toMul_sub, toMul_ofMul, toMul_ofMul,
          toMul_ofMul, toMul_ofMul, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
        calc u2 * u4⁻¹ * (u3 * u1⁻¹)⁻¹
            = u2 * u4⁻¹ * (u1 * u3⁻¹) := by group
          _ = u2 * (u4⁻¹ * u1) * u3⁻¹ := by group
          _ = u2 * (u1 * u4⁻¹) * u3⁻¹ := by rw [mul_comm u4⁻¹ u1]
          _ = (u2 * u1) * (u4⁻¹ * u3⁻¹) := by group
          _ = (u1 * u2) * (u3⁻¹ * u4⁻¹) := by rw [mul_comm u2 u1, mul_comm u4⁻¹ u3⁻¹]
          _ = u1 * u2 * u3⁻¹ * u4⁻¹ := by group
      rw [hfactor, hd1_eq]
    have hW_eq : W_sheet (d1_in η_in) (patchRelBoxLinks M L_box z₀ (m_in * u_in) W) =
        ∏ p : P_in, sheetWeight F_sc π_G α (plaquetteHolonomy4D U₀ p.1) := by
      dsimp only [W_sheet]
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      rw [hhol_mul p, inv_mul_cancel_left]
    rw [hboltz_eq, hW_eq, hΨ_eq]
  let w_B : (E_in → G_sc) → ℝ :=
    fun u_in ↦ ∑ ω_in ∈ B_in, W_sheet ω_in (patchRelBoxLinks M L_box z₀ u_in W)
  have hwB_cont : Continuous w_B :=
    continuous_finsetSum B_in fun ω_in _ ↦
      continuous_finsetProd Finset.univ fun p _ ↦ hsw_u_cont (ω_in p).1⁻¹ p.1
  have hwB_bounds : ∀ u_in : E_in → G_sc, 0 ≤ w_B u_in ∧ w_B u_in ≤ 1 := by
    intro u_in
    set U := patchRelBoxLinks M L_box z₀ u_in W
    have hnn : 0 ≤ w_B u_in :=
      Finset.sum_nonneg fun ω_in _ ↦ Finset.prod_nonneg fun p _ ↦ (hsw_pos α _).1.le
    have htot : (∑ ω_in : P_in → π_G.ker, W_sheet ω_in U) = 1 :=
      (Fintype.prod_sum (fun (p : P_in) (z : π_G.ker) ↦
        sheetWeight F_sc π_G α (z.1⁻¹ * plaquetteHolonomy4D U p.1))).symm.trans
        (Finset.prod_eq_one fun p _ ↦ hsw_pou α (plaquetteHolonomy4D U p.1))
    have hle1 : w_B u_in ≤ 1 :=
      (Finset.sum_le_univ_sum_of_nonneg fun ω_in ↦
        Finset.prod_nonneg fun p _ ↦ (hsw_pos α _).1.le).trans_eq htot
    exact ⟨hnn, hle1⟩
  let ε_mon : ℝ :=
    6 * (L_box : ℝ) ^ 4 * (Fintype.card π_G.ker : ℝ) * Real.exp (-(α * (δ_Z / 2)))
  have hε_mon_nn : 0 ≤ ε_mon := by dsimp only [ε_mon]; positivity
  have hcard_P_le : (Fintype.card P_in : ℝ) ≤ 6 * (L_box : ℝ) ^ 4 := by
    have hlt_all : ∀ (p : P_in) (μ : Fin 4), relCoord z₀ p.1.1 μ < L_box := by
      intro ⟨p, hp⟩ μ
      by_cases h1 : μ = p.2.1.1
      · subst h1; exact hp.1
      · by_cases h2 : μ = p.2.1.2
        · subst h2; exact hp.2.1
        · exact (hp.2.2 μ h1 h2).2
    let emb : P_in → Plane4D × (Fin 4 → Fin L_box) :=
      fun p ↦ (p.1.2, fun μ ↦ ⟨relCoord z₀ p.1.1 μ, hlt_all p μ⟩)
    have hinj : Function.Injective emb := by
      intro ⟨⟨x₁, pl₁⟩, _⟩ ⟨⟨x₂, pl₂⟩, _⟩ heq
      have hpl : pl₁ = pl₂ := (Prod.mk.inj heq).1
      have hfn := (Prod.mk.inj heq).2
      have hx : x₁ = x₂ := by
        ext μ
        have hμ := congrArg Fin.val (congrFun hfn μ)
        dsimp only [relCoord] at hμ
        have hcast : ((x₁ μ - z₀ μ).val : ZMod (cube4 M μ)) =
            ((x₂ μ - z₀ μ).val : ZMod (cube4 M μ)) := congrArg Nat.cast hμ
        rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hcast
        exact sub_left_injective hcast
      exact Subtype.ext (Prod.ext hx hpl)
    have hle_nat : Fintype.card P_in ≤ 6 * L_box ^ 4 := by
      have h1 := Fintype.card_le_of_injective emb hinj
      have hpl : Fintype.card Plane4D = 6 := by decide
      rw [Fintype.card_prod, hpl, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h1
      exact h1
    exact_mod_cast hle_nat
  have hwB_smallField : ∀ u_in : E_in → G_sc, u_in ∉ LF → 1 - w_B u_in ≤ ε_mon := by
    intro u_in hnotLF
    dsimp only [LF, mcRelBoxLargeFieldSetPiG] at hnotLF
    set U := patchRelBoxLinks M L_box z₀ u_in W
    have hno_bdry : ∀ c ∈ Finset.univ.filter (relBoxCubePred M L_box z₀), ∀ i : Fin 6,
        ¬ relBoxPlaqPred M L_box z₀ (cubeFacePlaq c i) →
        (d_sc : ℝ) - F_sc.wilsonPlaq (plaquetteHolonomy4D U (cubeFacePlaq c i)) < δ_sc := by
      intro c hc i hnotp; by_contra hge
      exact hnotLF (Or.inl ⟨c, hc, i, hnotp, le_of_not_gt hge⟩)
    have hno_int : ∀ p : P_in,
        (d_F : ℝ) - F_faith.wilsonPlaq (π_G (plaquetteHolonomy4D U p.1)) < δ_lift := by
      intro ⟨p, hp⟩; by_contra hge
      exact hnotLF (Or.inr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩, le_of_not_gt hge⟩)
    have hex_lift : ∃ (w_f : Plaquette4D (cube4 M) → G_sc)
        (z_loc : Plaquette4D (cube4 M) → π_G.ker),
        (∀ p : Plaquette4D (cube4 M), ¬ relBoxPlaqPred M L_box z₀ p → z_loc p = 1) ∧
        (∀ p : P_in, w_f p.1 ∈ V₁ ∧ (d_sc : ℝ) - F_sc.wilsonPlaq (w_f p.1) ≤ δ_Z / 4 ∧
          plaquetteHolonomy4D U p.1 = (z_loc p.1).1 * w_f p.1) ∧
        (∀ c : Cube4D (cube4 M), relBoxCubePred M L_box z₀ c → ∀ i : Fin 6,
          w_f (cubeFacePlaq c i) ∈ V₁ ∧
            plaquetteHolonomy4D U (cubeFacePlaq c i) =
              (z_loc (cubeFacePlaq c i)).1 * w_f (cubeFacePlaq c i)) := by
      let w_loc : Plaquette4D (cube4 M) → G_sc := fun p ↦ locLift (π_G (plaquetteHolonomy4D U p))
      have hz_in_ker : ∀ p : P_in, plaquetteHolonomy4D U p.1 * (w_loc p.1)⁻¹ ∈ π_G.ker := by
        intro p
        rcases hW'_of_def _ (hno_int p) with ⟨w', hw', hw'π⟩
        have hmem₁ : π_G (plaquetteHolonomy4D U p.1) ∈ π_G '' V₁ := ⟨w', hw'.1, hw'π⟩
        have hπ_loc : π_G (w_loc p.1) = π_G (plaquetteHolonomy4D U p.1) :=
          (hloc_props _ hmem₁).2.1
        rw [MonoidHom.mem_ker, map_mul, map_inv, hπ_loc, mul_inv_cancel]
      let z_fn : Plaquette4D (cube4 M) → π_G.ker := fun p ↦
        if hp : relBoxPlaqPred M L_box z₀ p then
          ⟨plaquetteHolonomy4D U p * (w_loc p)⁻¹, hz_in_ker ⟨p, hp⟩⟩
        else 1
      let w_fn : Plaquette4D (cube4 M) → G_sc := fun p ↦
        if relBoxPlaqPred M L_box z₀ p then w_loc p else plaquetteHolonomy4D U p
      have hz_out : ∀ p : Plaquette4D (cube4 M), ¬ relBoxPlaqPred M L_box z₀ p → z_fn p = 1 :=
        fun p hp ↦ by dsimp only [z_fn]; simp only [hp, ↓reduceDIte]
      have hint_d : ∀ p : P_in,
          w_fn p.1 ∈ V₁ ∧ (d_sc : ℝ) - F_sc.wilsonPlaq (w_fn p.1) ≤ δ_Z / 4 ∧
            plaquetteHolonomy4D U p.1 = (z_fn p.1).1 * w_fn p.1 := by
        intro p
        rcases hW'_of_def _ (hno_int p) with ⟨w', ⟨hw'V₁, hw'def⟩, hw'π⟩
        have hmem₁ : π_G (plaquetteHolonomy4D U p.1) ∈ π_G '' V₁ := ⟨w', hw'V₁, hw'π⟩
        have hw_eq : w' = w_loc p.1 := ((hloc_props _ hmem₁).2.2.1 w' hw'V₁).mp hw'π
        have hw_val : w_fn p.1 = w_loc p.1 := by dsimp only [w_fn]; simp only [p.2, ↓reduceIte]
        have hz_val : (z_fn p.1).1 = plaquetteHolonomy4D U p.1 * (w_loc p.1)⁻¹ := by
          dsimp only [z_fn]; simp only [p.2, ↓reduceDIte]
        exact ⟨by rw [hw_val, ← hw_eq]; exact hw'V₁,
          by rw [hw_val, ← hw_eq]; exact hw'def.le,
          by rw [hz_val, hw_val, inv_mul_cancel_right]⟩
      have hface_d : ∀ c : Cube4D (cube4 M), relBoxCubePred M L_box z₀ c → ∀ i : Fin 6,
          w_fn (cubeFacePlaq c i) ∈ V₁ ∧
            plaquetteHolonomy4D U (cubeFacePlaq c i) =
              (z_fn (cubeFacePlaq c i)).1 * w_fn (cubeFacePlaq c i) := by
        intro c hc i
        by_cases hp : relBoxPlaqPred M L_box z₀ (cubeFacePlaq c i)
        · have hd := hint_d ⟨cubeFacePlaq c i, hp⟩; exact ⟨hd.1, hd.2.2⟩
        · have hc_mem : c ∈ Finset.univ.filter (relBoxCubePred M L_box z₀) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩
          have hv1' := hδ_sc_in_V₁' _ (hno_bdry c hc_mem i hp)
          have hw_val : w_fn (cubeFacePlaq c i) = plaquetteHolonomy4D U (cubeFacePlaq c i) := by
            dsimp only [w_fn]; simp only [hp, ↓reduceIte]
          have hz_val : z_fn (cubeFacePlaq c i) = 1 := hz_out _ hp
          exact ⟨by rw [hw_val]; exact hv1'.1,
            by rw [hz_val, hw_val, Subgroup.coe_one, one_mul]⟩
      exact ⟨w_fn, z_fn, hz_out, hint_d, hface_d⟩
    obtain ⟨w_f, z_loc, hz_out_one, hint_decomp, hface_decomp⟩ := hex_lift
    have hz_closed : ∀ c : Cube4D (cube4 M), relBoxCubePred M L_box z₀ c →
        torusD2 (cube4 M) (Additive π_G.ker) (fun p ↦ Additive.ofMul (z_loc p)) c = 0 :=
      fun c hc ↦ mc_relBoxBianchi_cocycle π_G hcent hV₁_symm hV₁_conj hprod6 hV₆_ker
        U w_f z_loc c (hface_decomp c hc)
    have hz_supp : ∀ p : Plaquette4D (cube4 M), ¬ relBoxPlaqPred M L_box z₀ p →
        Additive.ofMul (z_loc p) = 0 := fun p hp ↦ by rw [hz_out_one p hp]; rfl
    obtain ⟨η_add, hη_supp, hη_d1⟩ := relBox_H2_exact hL hM z₀
      (fun p ↦ Additive.ofMul (z_loc p)) hz_supp hz_closed
    let η_in0 : E_in → π_G.ker := fun e ↦ Additive.toMul (η_add e.1)
    have hext_eq : (fun e ↦ Additive.ofMul (extEta η_in0 e)) = η_add := by
      funext e; dsimp only [extEta, η_in0]
      by_cases he : relBoxLinkPred M L_box z₀ e
      · simp only [he, ↓reduceDIte, ofMul_toMul]
      · simp only [he, ↓reduceDIte, hη_supp e he]; rfl
    have hz_in_Bin : (fun p : P_in ↦ z_loc p.1) ∈ B_in := by
      refine Finset.mem_image.mpr ⟨η_in0, Finset.mem_univ _, ?_⟩
      funext p; dsimp only [d1_in]
      rw [hext_eq, hη_d1]; exact toMul_ofMul (z_loc p.1)
    have htele := telescopic_prod_sum_mismatch_le
      (fun (p : P_in) (z : π_G.ker) ↦
        sheetWeight F_sc π_G α (z.1⁻¹ * plaquetteHolonomy4D U p.1))
      (fun _ _ ↦ (hsw_pos α _).1.le)
      (fun p ↦ hsw_pou α (plaquetteHolonomy4D U p.1))
      (Finset.univ : Finset P_in)
      (fun p ↦ z_loc p.1)
      (Real.exp_pos (-(α * (δ_Z / 2)))).le
      (fun p _ z hz_ne ↦ by
        obtain ⟨_, hw_def, hu_eq⟩ := hint_decomp p
        let z_diff : π_G.ker := (z_loc p.1)⁻¹ * z
        have hzd_ne : z_diff ≠ 1 := fun h1 ↦ hz_ne (inv_mul_eq_one.mp h1).symm
        have hmul_eq : z.1⁻¹ * plaquetteHolonomy4D U p.1 =
            (z_diff : G_sc)⁻¹ * w_f p.1 := by
          rw [hu_eq]
          dsimp only [z_diff]
          simp only [Subgroup.coe_mul, Subgroup.coe_inv, _root_.mul_inv_rev, inv_inv, mul_assoc]
        rw [hmul_eq]
        exact hsupp_Z hα (w_f p.1) hw_def z_diff hzd_ne)
    have htot : (∑ ω_in : P_in → π_G.ker, W_sheet ω_in U) = 1 :=
      (Fintype.prod_sum (fun (p : P_in) (z : π_G.ker) ↦
        sheetWeight F_sc π_G α (z.1⁻¹ * plaquetteHolonomy4D U p.1))).symm.trans
        (Finset.prod_eq_one fun p _ ↦ hsw_pou α (plaquetteHolonomy4D U p.1))
    have hcompl : 1 - w_B u_in = ∑ ω_in ∈ Finset.univ \ B_in, W_sheet ω_in U := by
      have hp := Finset.sum_sdiff (s₁ := B_in) (s₂ := Finset.univ)
        (Finset.subset_univ B_in) (f := fun ω_in ↦ W_sheet ω_in U)
      dsimp only [w_B, U] at hp ⊢
      linarith
    have hsub_mis : (Finset.univ \ B_in) ⊆
        Finset.univ.filter (fun ω_in : P_in → π_G.ker ↦
          ∃ p ∈ (Finset.univ : Finset P_in), ω_in p ≠ z_loc p.1) := by
      intro ω_in hω
      have hnotB := (Finset.mem_sdiff.mp hω).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_contra hall; push Not at hall
      exact hnotB ((funext fun p ↦ hall p (Finset.mem_univ p)) ▸ hz_in_Bin)
    rw [hcompl]
    have hsum_le := (Finset.sum_le_sum_of_subset_of_nonneg hsub_mis fun ω_in _ _ ↦
      Finset.prod_nonneg fun p _ ↦ (hsw_pos α _).1.le).trans htele
    rw [Finset.card_univ] at hsum_le
    calc (∑ ω_in ∈ Finset.univ \ B_in, W_sheet ω_in U)
        ≤ (Fintype.card P_in : ℝ) * (Fintype.card π_G.ker : ℝ) *
            Real.exp (-(α * (δ_Z / 2))) := hsum_le
      _ ≤ (6 * (L_box : ℝ) ^ 4) * (Fintype.card π_G.ker : ℝ) *
            Real.exp (-(α * (δ_Z / 2))) := by
          gcongr
      _ = ε_mon := by dsimp only [ε_mon]
  -- Conclude the weighted ratio bound
  let μ_box := relBoxHaar G_sc M L_box z₀
  have _ : IsProbabilityMeasure μ_box := by dsimp [μ_box, relBoxHaar]; infer_instance
  let b_G : (E_in → G_sc) → ℝ := fun u_in ↦ intBoltz s_pull (patchRelBoxLinks M L_box z₀ u_in W)
  let b_T : (E_in → G_sc) → ℝ := fun u_in ↦ intBoltz s_tamed (patchRelBoxLinks M L_box z₀ u_in W)
  let φ_in : (E_in → G_sc) → ℝ := fun u_in ↦ Φ_sc (patchRelBoxLinks M L_box z₀ u_in W)
  have hbG_cont : Continuous b_G := hintB_cont
  have hbT_cont : Continuous b_T := by
    have hpt : b_T = fun u_in ↦ b_G u_in *
        ∏ p : P_in, sheetWeight F_sc π_G α
          (plaquetteHolonomy4D (patchRelBoxLinks M L_box z₀ u_in W) p.1) :=
      funext fun u_in ↦ htamed_int_eq _
    rw [hpt]
    exact hbG_cont.mul (continuous_finsetProd Finset.univ fun p _ ↦ by
      simpa using hsw_u_cont 1 p.1)
  have hφ_in_cont : Continuous φ_in :=
    hΦ_cont.comp (mc_continuous_patchRelBoxLinks M L_box z₀ W)
  have hDB_eq : (∫ u_in, b_G u_in * w_B u_in ∂μ_box) =
      (B_in.card : ℝ) * ∫ u_in, b_T u_in ∂μ_box := by
    have hpt : (fun u_in ↦ b_G u_in * w_B u_in) =
        fun u_in ↦ ∑ ω_in ∈ B_in,
          b_G u_in * W_sheet ω_in (patchRelBoxLinks M L_box z₀ u_in W) * 1 := by
      funext u_in; dsimp only [w_B]; rw [Finset.mul_sum]; simp only [mul_one]
    have hint_i : ∀ ω_in ∈ B_in,
        Integrable (fun u_in ↦
          b_G u_in * W_sheet ω_in (patchRelBoxLinks M L_box z₀ u_in W) * 1) μ_box := by
      intro ω_in _
      have hc : Continuous (fun u_in ↦
          b_G u_in * W_sheet ω_in (patchRelBoxLinks M L_box z₀ u_in W) * 1) :=
        (hbG_cont.mul (continuous_finsetProd Finset.univ fun p _ ↦
          hsw_u_cont (ω_in p).1⁻¹ p.1)).mul continuous_const
      exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [hpt, MeasureTheory.integral_finsetSum B_in hint_i]
    have hsh : ∀ ω_in ∈ B_in,
        (∫ u_in, b_G u_in * W_sheet ω_in (patchRelBoxLinks M L_box z₀ u_in W) * 1 ∂μ_box) =
          ∫ u_in, b_T u_in ∂μ_box := fun ω_in hω ↦ by
      have h := hBin_haar ω_in hω (fun _ ↦ 1) continuous_const (fun _ _ ↦ rfl)
      refine h.trans (integral_congr_ae (Eventually.of_forall fun u_in ↦ ?_))
      dsimp only [b_T, b_G]; rw [mul_one, ← htamed_int_eq]
    rw [Finset.sum_congr rfl hsh, Finset.sum_const, nsmul_eq_mul]
  have hNB_eq : (∫ u_in, b_G u_in * w_B u_in * φ_in u_in ∂μ_box) =
      (B_in.card : ℝ) * ∫ u_in, b_T u_in * φ_in u_in ∂μ_box := by
    have hpt : (fun u_in ↦ b_G u_in * w_B u_in * φ_in u_in) =
        fun u_in ↦ ∑ ω_in ∈ B_in,
          b_G u_in * W_sheet ω_in (patchRelBoxLinks M L_box z₀ u_in W) * φ_in u_in := by
      funext u_in; dsimp only [w_B]; rw [Finset.mul_sum, Finset.sum_mul]
    have hint_i : ∀ ω_in ∈ B_in,
        Integrable (fun u_in ↦
          b_G u_in * W_sheet ω_in (patchRelBoxLinks M L_box z₀ u_in W) * φ_in u_in) μ_box := by
      intro ω_in _
      have hc : Continuous (fun u_in ↦
          b_G u_in * W_sheet ω_in (patchRelBoxLinks M L_box z₀ u_in W) * φ_in u_in) :=
        (hbG_cont.mul (continuous_finsetProd Finset.univ fun p _ ↦
          hsw_u_cont (ω_in p).1⁻¹ p.1)).mul hφ_in_cont
      exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [hpt, MeasureTheory.integral_finsetSum B_in hint_i]
    have hsh : ∀ ω_in ∈ B_in,
        (∫ u_in, b_G u_in * W_sheet ω_in (patchRelBoxLinks M L_box z₀ u_in W) *
          φ_in u_in ∂μ_box) = ∫ u_in, b_T u_in * φ_in u_in ∂μ_box := fun ω_in hω ↦ by
      have h := hBin_haar ω_in hω Φ_sc hΦ_cont hΦ_inv
      refine h.trans (integral_congr_ae (Eventually.of_forall fun u_in ↦ ?_))
      dsimp only [b_T, b_G, φ_in]; rw [← htamed_int_eq]
    rw [Finset.sum_congr rfl hsh, Finset.sum_const, nsmul_eq_mul]
  set D_G : ℝ := ∫ u_in, b_G u_in ∂μ_box
  set N_G : ℝ := ∫ u_in, b_G u_in * φ_in u_in ∂μ_box
  set D_T : ℝ := ∫ u_in, b_T u_in ∂μ_box
  set N_T : ℝ := ∫ u_in, b_T u_in * φ_in u_in ∂μ_box
  set D_B : ℝ := ∫ u_in, b_G u_in * w_B u_in ∂μ_box
  set N_B : ℝ := ∫ u_in, b_G u_in * w_B u_in * φ_in u_in ∂μ_box
  have hDG_pos : 0 < D_G := by
    obtain ⟨u₀, _, hu₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hbG_cont.continuousOn
    have hm := integral_mono (μ := μ_box) (integrable_const (b_G u₀))
      (hbG_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (fun u ↦ hu₀ (Set.mem_univ u))
    rw [integral_const, probReal_univ, one_smul] at hm
    exact lt_of_lt_of_le (Real.exp_pos _) hm
  have hDT_pos : 0 < D_T := by
    obtain ⟨u₀, _, hu₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hbT_cont.continuousOn
    have hm := integral_mono (μ := μ_box) (integrable_const (b_T u₀))
      (hbT_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (fun u ↦ hu₀ (Set.mem_univ u))
    rw [integral_const, probReal_univ, one_smul] at hm
    exact lt_of_lt_of_le (by dsimp [b_T, intBoltz]; exact Real.exp_pos _) hm
  have hDB_pos : 0 < D_B := by rw [hDB_eq]; exact mul_pos hBin_pos hDT_pos
  have hratio_T : N_T / D_T = N_B / D_B := by
    rw [hNB_eq, hDB_eq, mul_div_mul_left _ _ hBin_pos.ne']
  set p_LF := mcRelBoxCondProbLFPiG F_sc F_faith s_G π_G δ_sc δ_lift β M L_box z₀ W
  let δ_tot : ℝ := p_LF + ε_mon
  have h1_sub_wB : ∀ u : E_in → G_sc, 1 - w_B u ≤ LF.indicator (fun _ ↦ (1 : ℝ)) u + ε_mon := by
    intro u; by_cases hm : u ∈ LF
    · rw [Set.indicator_of_mem hm]; linarith [(hwB_bounds u).1]
    · rw [Set.indicator_of_notMem hm, zero_add]; exact hwB_smallField u hm
  have hint_ind : Integrable (fun u ↦ b_G u * LF.indicator (fun _ ↦ (1 : ℝ)) u) μ_box := by
    have heq_i : (fun u ↦ b_G u * LF.indicator (fun _ ↦ (1 : ℝ)) u) = LF.indicator b_G := by
      funext u; by_cases h : u ∈ LF <;> simp [h]
    rw [heq_i]
    exact (hbG_cont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).indicator hLF_meas
  have hdiff_int_le : (∫ u, b_G u * (1 - w_B u) ∂μ_box) ≤ δ_tot * D_G := by
    have hc_eps : Continuous (fun u ↦ b_G u * ε_mon) := hbG_cont.mul continuous_const
    have hint_eps : Integrable (fun u ↦ b_G u * ε_mon) μ_box :=
      hc_eps.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hc_sub : Continuous (fun u ↦ b_G u * (1 - w_B u)) :=
      hbG_cont.mul (continuous_const.sub hwB_cont)
    have hm := integral_mono
      (hc_sub.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hint_ind.add hint_eps)
      fun u ↦ by
        dsimp only [Pi.add_apply]
        calc b_G u * (1 - w_B u)
            ≤ b_G u * (LF.indicator (fun _ ↦ (1 : ℝ)) u + ε_mon) :=
              mul_le_mul_of_nonneg_left (h1_sub_wB u) (Real.exp_pos _).le
          _ = b_G u * LF.indicator (fun _ ↦ (1 : ℝ)) u + b_G u * ε_mon := by ring
    change (∫ u, b_G u * (1 - w_B u) ∂μ_box) ≤
      ∫ u, (b_G u * LF.indicator (fun _ ↦ (1 : ℝ)) u + b_G u * ε_mon) ∂μ_box at hm
    rw [integral_add hint_ind hint_eps, integral_mul_const] at hm
    have hind_eq : (∫ u, b_G u * LF.indicator (fun _ ↦ (1 : ℝ)) u ∂μ_box) = p_LF * D_G := by
      have heq_i : (fun u ↦ b_G u * LF.indicator (fun _ ↦ (1 : ℝ)) u) = LF.indicator b_G := by
        funext u; by_cases h : u ∈ LF <;> simp [h]
      rw [heq_i, integral_indicator hLF_meas, hLF_prob_eq, div_mul_cancel₀ _ hDG_pos.ne']
    rw [hind_eq] at hm
    exact hm.trans_eq (by dsimp only [δ_tot, D_G]; ring)
  have hD_diff : |D_B - D_G| ≤ δ_tot * D_G := by
    have hi1 : Integrable b_G μ_box :=
      hbG_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hi2 : Integrable (fun u ↦ b_G u * w_B u) μ_box :=
      (hbG_cont.mul hwB_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hsub : D_G - D_B = ∫ u, b_G u * (1 - w_B u) ∂μ_box :=
      (integral_sub hi1 hi2).symm.trans
        (integral_congr_ae (Eventually.of_forall fun u ↦ by dsimp only [Pi.sub_apply]; ring))
    rw [abs_sub_comm, hsub, abs_of_nonneg (integral_nonneg fun u ↦
      mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (hwB_bounds u).2))]
    exact hdiff_int_le
  have hN_diff : |N_G - N_B| ≤ B_Φ * δ_tot * D_G := by
    have hi1 : Integrable (fun u ↦ b_G u * φ_in u) μ_box :=
      (hbG_cont.mul hφ_in_cont).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hi2 : Integrable (fun u ↦ b_G u * w_B u * φ_in u) μ_box :=
      ((hbG_cont.mul hwB_cont).mul hφ_in_cont).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hsub : N_G - N_B = ∫ u, b_G u * (1 - w_B u) * φ_in u ∂μ_box :=
      (integral_sub hi1 hi2).symm.trans
        (integral_congr_ae (Eventually.of_forall fun u ↦ by dsimp only [Pi.sub_apply]; ring))
    rw [hsub]
    have hc_n1 : Continuous (fun u ↦ ‖b_G u * (1 - w_B u) * φ_in u‖) :=
      ((hbG_cont.mul (continuous_const.sub hwB_cont)).mul hφ_in_cont).norm
    have hc_b1 : Continuous (fun u ↦ (b_G u * (1 - w_B u)) * B_Φ) :=
      (hbG_cont.mul (continuous_const.sub hwB_cont)).mul continuous_const
    calc |∫ u, b_G u * (1 - w_B u) * φ_in u ∂μ_box|
        ≤ ∫ u, ‖b_G u * (1 - w_B u) * φ_in u‖ ∂μ_box :=
          (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
      _ ≤ ∫ u, (b_G u * (1 - w_B u)) * B_Φ ∂μ_box := by
          refine integral_mono
            (hc_n1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            (hc_b1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            fun u ↦ ?_
          have hnn : 0 ≤ b_G u * (1 - w_B u) :=
            mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (hwB_bounds u).2)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
          exact mul_le_mul_of_nonneg_left (hΦ_le _) hnn
      _ = B_Φ * (∫ u, b_G u * (1 - w_B u) ∂μ_box) := by rw [integral_mul_const, mul_comm]
      _ ≤ B_Φ * (δ_tot * D_G) := mul_le_mul_of_nonneg_left hdiff_int_le hB_Φ
      _ = B_Φ * δ_tot * D_G := by ring
  have hNB_le : |N_B| ≤ B_Φ * D_B := by
    have hc_n2 : Continuous (fun u ↦ ‖b_G u * w_B u * φ_in u‖) :=
      ((hbG_cont.mul hwB_cont).mul hφ_in_cont).norm
    have hc_b2 : Continuous (fun u ↦ (b_G u * w_B u) * B_Φ) :=
      (hbG_cont.mul hwB_cont).mul continuous_const
    calc |N_B|
        ≤ ∫ u, ‖b_G u * w_B u * φ_in u‖ ∂μ_box :=
          (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
      _ ≤ ∫ u, (b_G u * w_B u) * B_Φ ∂μ_box := by
          refine integral_mono
            (hc_n2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            (hc_b2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            fun u ↦ ?_
          have hnn : 0 ≤ b_G u * w_B u := mul_nonneg (Real.exp_pos _).le (hwB_bounds u).1
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
          exact mul_le_mul_of_nonneg_left (hΦ_le _) hnn
      _ = B_Φ * D_B := by rw [integral_mul_const, mul_comm]
  rw [hcond_eq s_pull, hcond_eq s_tamed]
  change |N_G / D_G - N_T / D_T| ≤ 4 * B_Φ * δ_tot
  rw [hratio_T]
  have hid : N_G / D_G - N_B / D_B = (N_G - N_B) / D_G + (N_B / D_B) * ((D_B - D_G) / D_G) := by
    field_simp [hDG_pos.ne', hDB_pos.ne']; ring
  have hδ_nn : 0 ≤ δ_tot := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hD_diff) hDG_pos
  have ht1 : |(N_G - N_B) / D_G| ≤ B_Φ * δ_tot := by
    rw [abs_div, abs_of_pos hDG_pos, div_le_iff₀ hDG_pos]; exact hN_diff
  have hq2 : |N_B / D_B| ≤ B_Φ := by
    rw [abs_div, abs_of_pos hDB_pos, div_le_iff₀ hDB_pos]; exact hNB_le
  have hqd : |(D_B - D_G) / D_G| ≤ δ_tot := by
    rw [abs_div, abs_of_pos hDG_pos, div_le_iff₀ hDG_pos]; exact hD_diff
  have ht2 : |(N_B / D_B) * ((D_B - D_G) / D_G)| ≤ B_Φ * δ_tot := by
    rw [abs_mul]; exact mul_le_mul hq2 hqd (abs_nonneg _) hB_Φ
  rw [hid]
  calc |(N_G - N_B) / D_G + (N_B / D_B) * ((D_B - D_G) / D_G)|
      ≤ |(N_G - N_B) / D_G| + |(N_B / D_B) * ((D_B - D_G) / D_G)| := abs_add_le _ _
    _ ≤ B_Φ * δ_tot + B_Φ * δ_tot := add_le_add ht1 ht2
    _ ≤ 4 * B_Φ * δ_tot := by nlinarith

/-- **`MCUV2c` (`mcFreeAlpha_disjointBalls_bridgeI_and_bridgeII`):**
    Combines `QTBC2b` (`free_alpha_schedule_beats_all_polynomial_scales`) with `MCLU2b-2`
    (`twoBridge_multichannel_quotient_shell_and_schwinger_transfer`) to kill the polynomial-rescaled
    monopole sheet remainder `(a_lat m) ^ (-(q : ℤ)) * 6 * L_box^4 * |π_G.ker| * exp(-α_m * δ_Z/2)`
    unconditionally with **zero `M^4` torus-volume factor**, welding local Bridge-I small-field /
    collar decay (`ε_loc₁ → 0`) and Bridge-II action-universality decay (`ε₂ → 0`) into both
    quarter-box `hM_shell` and full off-diagonal `latticeMixedSchwinger` convergence! -/
theorem mcFreeAlpha_disjointBalls_bridgeI_and_bridgeII
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (π_G : G_sc →* G) [Fintype π_G.ker]
    (s_G : G → ℝ)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (a_lat : ℕ → ℝ) (ha_pos : ∀ m : ℕ, 0 < a_lat m)
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    (β_G β_sc : ℕ → ℝ)
    {δ_Z : ℝ} (hδ_Z : 0 < δ_Z) (L_box : ℕ)
    (q_ord : ℕ → ℕ) (C_mon : ℕ → ℝ)
    (φ_G : FullChannelIdx4D → ∀ m : ℕ, Site4D (cube4 (N_lat m)) →
      (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (φ_tamed φ_sc : FullChannelIdx4D → ∀ m : ℕ,
      Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G_sc) → ℝ)
    (M_shell_sc : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → ℝ → ℝ)
    (hM_shell_sc : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
        y ∈ ballN n ((N_lat m : ℝ) * a_lat m / 4) →
        |latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (N_lat m)) (a_lat m) n
          (fun i ↦ φ_sc (αs i) m) y| ≤ M_shell_sc n αs δ)
    (hbridge1_loc : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∃ ε_loc₁ : ℕ → ℝ, Tendsto ε_loc₁ atTop (𝓝 0) ∧
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
          y ∈ ballN n ((N_lat m : ℝ) * a_lat m / 4) →
          |latticeMixedSiteCorr s_G (β_G m) (cube4 (N_lat m)) (a_lat m) n
              (fun i ↦ φ_G (αs i) m) y -
            latticeMixedSiteCorr
              (sheetTamedCoverPlaq F_sc π_G s_G (β_G m)
                (freeAlphaSchedule δ_Z a_lat (q_ord n) m))
              (β_G m) (cube4 (N_lat m)) (a_lat m) n
              (fun i ↦ φ_tamed (αs i) m) y| ≤
            ε_loc₁ m +
              |C_mon n| * (a_lat m) ^ (-(q_ord n : ℤ)) *
                (6 * (L_box : ℝ) ^ 4 * (Fintype.card π_G.ker : ℝ) *
                  Real.exp (-(freeAlphaSchedule δ_Z a_lat (q_ord n) m * (δ_Z / 2)))))
    (hbridge2 : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∃ ε₂ : ℕ → ℝ, Tendsto ε₂ atTop (𝓝 0) ∧
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
          y ∈ ballN n ((N_lat m : ℝ) * a_lat m / 4) →
          |latticeMixedSiteCorr
              (sheetTamedCoverPlaq F_sc π_G s_G (β_G m)
                (freeAlphaSchedule δ_Z a_lat (q_ord n) m))
              (β_G m) (cube4 (N_lat m)) (a_lat m) n
              (fun i ↦ φ_tamed (αs i) m) y -
            latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (N_lat m)) (a_lat m) n
              (fun i ↦ φ_sc (αs i) m) y| ≤ ε₂ m)
    {ν₀ : ℕ → ℕ} (hν₀ : StrictMono ν₀) :
    (∀ (n m : ℕ), 0 ≤ freeAlphaSchedule δ_Z a_lat (q_ord n) m) ∧
    (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∀ᶠ k : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
        y ∈ ballN n ((N_lat (ν₀ k) : ℝ) * a_lat (ν₀ k) / 4) →
        |latticeMixedSiteCorr s_G (β_G (ν₀ k)) (cube4 (N_lat (ν₀ k))) (a_lat (ν₀ k)) n
          (fun i ↦ φ_G (αs i) (ν₀ k)) y| ≤ max 0 (M_shell_sc n αs δ) + 1) ∧
    (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeMixedSchwinger s_G (β_G (ν₀ k)) (cube4 (N_lat (ν₀ k))) (a_lat (ν₀ k)) n
            (fun i ↦ φ_G (αs i) (ν₀ k)) F_s.1 -
          latticeMixedSchwinger F_sc.wilsonPlaq (β_sc (ν₀ k)) (cube4 (N_lat (ν₀ k)))
            (a_lat (ν₀ k)) n (fun i ↦ φ_sc (αs i) (ν₀ k)) F_s.1)
        atTop (𝓝 0)) := by
  have hα_nn : ∀ (n m : ℕ), 0 ≤ freeAlphaSchedule δ_Z a_lat (q_ord n) m :=
    fun n m ↦ (free_alpha_schedule_beats_all_polynomial_scales hδ_Z a_lat ha_pos (q_ord n)).1 m
  have hmixed_diff : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
          y ∈ ballN n ((N_lat m : ℝ) * a_lat m / 4) →
          |latticeMixedSiteCorr s_G (β_G m) (cube4 (N_lat m)) (a_lat m) n
              (fun i ↦ φ_G (αs i) m) y -
            latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (N_lat m)) (a_lat m) n
              (fun i ↦ φ_sc (αs i) m) y| ≤ ε_seq m := by
    intro n αs δ hδ
    obtain ⟨ε₁, hε₁, hev₁⟩ := hbridge1_loc n αs hδ
    obtain ⟨ε₂, hε₂, hev₂⟩ := hbridge2 n αs hδ
    have hmon0 := (free_alpha_schedule_beats_all_polynomial_scales hδ_Z a_lat ha_pos (q_ord n)).2
    let c_const : ℝ := |C_mon n| * (6 * (L_box : ℝ) ^ 4 * (Fintype.card π_G.ker : ℝ))
    have hm_scaled : Tendsto
        (fun m : ℕ ↦ c_const *
          ((a_lat m) ^ (-(q_ord n : ℤ)) *
            Real.exp (-(freeAlphaSchedule δ_Z a_lat (q_ord n) m * (δ_Z / 2)))))
        atTop (𝓝 0) := by
      have h := hmon0.const_mul c_const
      rwa [mul_zero] at h
    refine ⟨fun m ↦ ε₁ m +
        c_const * ((a_lat m) ^ (-(q_ord n : ℤ)) *
          Real.exp (-(freeAlphaSchedule δ_Z a_lat (q_ord n) m * (δ_Z / 2)))) + ε₂ m,
      by simpa using (hε₁.add hm_scaled).add hε₂, ?_⟩
    filter_upwards [hev₁, hev₂] with m hm₁ hm₂ y hy_sh hy_bl
    have hb1 := hm₁ y hy_sh hy_bl
    have hb2 := hm₂ y hy_sh hy_bl
    set A := latticeMixedSiteCorr s_G (β_G m) (cube4 (N_lat m)) (a_lat m) n
      (fun i ↦ φ_G (αs i) m) y
    set B := latticeMixedSiteCorr
      (sheetTamedCoverPlaq F_sc π_G s_G (β_G m) (freeAlphaSchedule δ_Z a_lat (q_ord n) m))
      (β_G m) (cube4 (N_lat m)) (a_lat m) n (fun i ↦ φ_tamed (αs i) m) y
    set C := latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (N_lat m)) (a_lat m) n
      (fun i ↦ φ_sc (αs i) m) y
    have htri : |A - C| ≤ |A - B| + |B - C| := by
      have hid : A - C = (A - B) + (B - C) := by ring
      rw [hid]; exact abs_add_le _ _
    have hrew : |C_mon n| * (a_lat m) ^ (-(q_ord n : ℤ)) *
        (6 * (L_box : ℝ) ^ 4 * (Fintype.card π_G.ker : ℝ) *
          Real.exp (-(freeAlphaSchedule δ_Z a_lat (q_ord n) m * (δ_Z / 2)))) =
        c_const * ((a_lat m) ^ (-(q_ord n : ℤ)) *
          Real.exp (-(freeAlphaSchedule δ_Z a_lat (q_ord n) m * (δ_Z / 2)))) := by
      dsimp only [c_const]; ring
    rw [hrew] at hb1
    linarith
  have hqcu := quotient_latticeMixed_shell_and_schwinger_transfer s_G F_sc.wilsonPlaq
    N_lat a_lat hIR β_G β_sc φ_G φ_sc M_shell_sc hM_shell_sc hmixed_diff
  exact ⟨hα_nn,
    fun n αs {δ} hδ ↦ hν₀.tendsto_atTop.eventually (hqcu.1 n αs hδ),
    fun n αs F_s ↦ (hqcu.2 n αs F_s).comp hν₀.tendsto_atTop⟩


/-! ## Section 3 (`MCUV3`): Exact Pointwise `cellRefl0` Invariance of All `18` Hypercube Curvature
Channels and `384`-Element `SignedPerm4` Multiplet Equivariance -/

/-- Enumeration of the `1 + 1 + 16 = 18` primary hypercube curvature channels
    (`0^{++} ⊕ 0^{-+} ⊕ 2^{++}`). -/
inductive HypercubeCurv18Tag4D : Type
  | scalar0pp : HypercubeCurv18Tag4D
  | pseudoscalar0mp : HypercubeCurv18Tag4D
  | stress2pp : Fin 4 → Fin 4 → HypercubeCurv18Tag4D
  deriving DecidableEq

/-- Embedding of `HypercubeCurv18Tag4D` into `CurvatureChannelTag4D`. -/
def HypercubeCurv18Tag4D.toCurvatureTag : HypercubeCurv18Tag4D → CurvatureChannelTag4D
  | .scalar0pp => .scalar0pp
  | .pseudoscalar0mp => .pseudoscalar0mp
  | .stress2pp μ ν => .stress2pp μ ν

/-- Explicit equivalence enumerating all `1 + 1 + 16 = 18` hypercube curvature tags. -/
def hypercubeCurv18Equiv :
    HypercubeCurv18Tag4D ≃ Unit ⊕ Unit ⊕ (Fin 4 × Fin 4) where
  toFun
    | .scalar0pp => Sum.inl ()
    | .pseudoscalar0mp => Sum.inr (Sum.inl ())
    | .stress2pp μ ν => Sum.inr (Sum.inr (μ, ν))
  invFun
    | Sum.inl () => .scalar0pp
    | Sum.inr (Sum.inl ()) => .pseudoscalar0mp
    | Sum.inr (Sum.inr (μ, ν)) => .stress2pp μ ν
  left_inv h := by cases h <;> rfl
  right_inv s := by rcases s with ⟨⟩ | ⟨⟩ | ⟨μ, ν⟩ <;> rfl

/-- Finite enumeration instance on `HypercubeCurv18Tag4D`. -/
instance instFintypeHypercubeCurv18Tag4D : Fintype HypercubeCurv18Tag4D :=
  Fintype.ofEquiv _ hypercubeCurv18Equiv.symm

/-- Exact cardinality `18 = 1 + 1 + 16` of `HypercubeCurv18Tag4D`. -/
theorem card_hypercubeCurv18Tag4D : Fintype.card HypercubeCurv18Tag4D = 18 := by
  rw [Fintype.card_congr hypercubeCurv18Equiv]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_fin]

/-- Canonical Euclidean time-reflection parity `θ ∈ {-1, 1}` on `CurvatureChannelTag4D`
    (judgmentally `rfl`-equal to `canonicalTagThetaSign4D`). -/
def mcTagThetaSign4D : CurvatureChannelTag4D → ℝ
  | .scalar0pp => 1
  | .pseudoscalar0mp => -1
  | .stress2pp μ ν =>
      (if μ = 0 then -1 else 1) * (if ν = 0 then -1 else 1)
  | .curvQuad i j k l =>
      (if i = 0 then -1 else 1) * (if j = 0 then -1 else 1) *
        (if k = 0 then -1 else 1) * (if l = 0 then -1 else 1)

/-- Every primary Euclidean time-reflection parity `mcTagThetaSign4D t` squares to `1`. -/
theorem mcTagThetaSign4D_sq_eq_one (t : CurvatureChannelTag4D) :
    mcTagThetaSign4D t * mcTagThetaSign4D t = 1 := by
  have hfac : ∀ a : Fin 4, (if a = 0 then (-1 : ℝ) else 1) * (if a = 0 then -1 else 1) = 1 := by
    intro a; by_cases ha : a = 0 <;> simp [ha]
  cases t with
  | scalar0pp => norm_num [mcTagThetaSign4D]
  | pseudoscalar0mp => norm_num [mcTagThetaSign4D]
  | stress2pp μ ν =>
      dsimp only [mcTagThetaSign4D]
      calc ((if μ = 0 then (-1 : ℝ) else 1) * (if ν = 0 then -1 else 1)) *
            ((if μ = 0 then -1 else 1) * (if ν = 0 then -1 else 1))
          = ((if μ = 0 then -1 else 1) * (if μ = 0 then -1 else 1)) *
            ((if ν = 0 then -1 else 1) * (if ν = 0 then -1 else 1)) := by ring
        _ = 1 := by rw [hfac μ, hfac ν, mul_one]
  | curvQuad i j k l =>
      dsimp only [mcTagThetaSign4D]
      calc ((if i = 0 then (-1 : ℝ) else 1) * (if j = 0 then -1 else 1) *
              (if k = 0 then -1 else 1) * (if l = 0 then -1 else 1)) *
            ((if i = 0 then -1 else 1) * (if j = 0 then -1 else 1) *
              (if k = 0 then -1 else 1) * (if l = 0 then -1 else 1))
          = ((if i = 0 then -1 else 1) * (if i = 0 then -1 else 1)) *
            ((if j = 0 then -1 else 1) * (if j = 0 then -1 else 1)) *
            ((if k = 0 then -1 else 1) * (if k = 0 then -1 else 1)) *
            ((if l = 0 then -1 else 1) * (if l = 0 then -1 else 1)) := by ring
        _ = 1 := by rw [hfac i, hfac j, hfac k, hfac l]; ring

/-- Action of `g : SignedPerm4` on `HypercubeCurv18Tag4D` channel labels. -/
def mcHypercubeSignedPermTag (g : SignedPerm4) : HypercubeCurv18Tag4D → HypercubeCurv18Tag4D
  | .scalar0pp => .scalar0pp
  | .pseudoscalar0mp => .pseudoscalar0mp
  | .stress2pp μ ν => .stress2pp (g.perm μ) (g.perm ν)

/-- Orthogonal tensor sign factor (`1`, `signedPermDet g`, or `axisSign g μ * axisSign g ν`)
    carried by `g : SignedPerm4` on `HypercubeCurv18Tag4D`. -/
def mcHypercubeSignedPermSign (g : SignedPerm4) : HypercubeCurv18Tag4D → ℝ
  | .scalar0pp => 1
  | .pseudoscalar0mp => signedPermDet g
  | .stress2pp μ ν => axisSign g μ * axisSign g ν

private lemma actCellIso_reflAxis0_eq_cellRefl0 {L : ℕ} (x : Site4D (cube4 L)) :
    actCellIso (reflAxis 0) x = cellRefl0 x :=
  (actCellIso_reflAxis 0 x).trans (cellReflAxis_zero x)

private lemma actConfIso_reflAxis0_eq_reflLinkConfig0
    {G : Type*} [Group G] {L : ℕ} (U : Link4D (cube4 L) → G) :
    actConfIso G (reflAxis 0) U = reflLinkConfig0 U :=
  actConf_reflAxis0 _ U

/-- **`MCUV3a` (`hypercube18_cellRefl0SymPartner_eq_self_exact` — zero open hypotheses):**
    Across all `18` hypercube curvature channels `h : HypercubeCurv18Tag4D` (`scalar0pp`,
    `pseudoscalar0mp`, and all `16` `stress2pp μ ν`), whenever `φ_0pp` is `cellRefl0`-even
    (which holds unconditionally for every affine image `aff c d (plaqCubeCellField C.wilsonPlaq)`
    and `rescaledCubeField`), `cellRefl0SymPartner (mcTagThetaSign4D h.toCurvatureTag)` equals
    `latticeChannelObs4D` **pointwise identically** across all `(m, x, U)`, forcing the
    `MCLU2c` asymptotic symmetrization defect `hrefl_sc_asymp` to vanish identically (`= 0`) at
    every finite lattice spacing. -/
theorem hypercube18_cellRefl0SymPartner_eq_self_exact
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d d_aux : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (R_aux : ContUnitaryRep G d_aux)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (φ_0pp : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (hφ_cell : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m))) (U : Link4D (cube4 (N_lat m)) → G),
      φ_0pp m (cellRefl0 x) U = φ_0pp m x (reflLinkConfig0 U))
    (P : CurvatureRenormTower4D) :
    Fintype.card HypercubeCurv18Tag4D = 18 ∧
    (∀ (m : ℕ) (z β : ℝ) (x : Site4D (cube4 (N_lat m))) (U : Link4D (cube4 (N_lat m)) → G),
      rescaledCubeField C z β (cube4 (N_lat m)) (cellRefl0 x) U =
        rescaledCubeField C z β (cube4 (N_lat m)) x (reflLinkConfig0 U)) ∧
    (∀ (h : HypercubeCurv18Tag4D) (m : ℕ)
      (x : Site4D (cube4 (N_lat m))) (U : Link4D (cube4 (N_lat m)) → G),
      cellRefl0SymPartner (mcTagThetaSign4D h.toCurvatureTag)
        (latticeChannelObs4D C R_aux N_lat φ_0pp P (embedTag4D h.toCurvatureTag) m) x U =
      latticeChannelObs4D C R_aux N_lat φ_0pp P (embedTag4D h.toCurvatureTag) m x U) ∧
    (∀ (m n : ℕ) (β a : ℝ) (hs : Fin n → HypercubeCurv18Tag4D)
      (F : SchwartzMap (SpacetimeN n) ℂ),
      latticeMixedSchwinger C.wilsonPlaq β (cube4 (N_lat m)) a n
          (fun i ↦ cellRefl0SymPartner (mcTagThetaSign4D (hs i).toCurvatureTag)
            (latticeChannelObs4D C R_aux N_lat φ_0pp P
              (embedTag4D (hs i).toCurvatureTag) m)) F -
        latticeMixedSchwinger C.wilsonPlaq β (cube4 (N_lat m)) a n
          (fun i ↦ latticeChannelObs4D C R_aux N_lat φ_0pp P
            (embedTag4D (hs i).toCurvatureTag) m) F = 0) := by
  have hresc_cell : ∀ (m : ℕ) (z β : ℝ) (x : Site4D (cube4 (N_lat m)))
      (U : Link4D (cube4 (N_lat m)) → G),
      rescaledCubeField C z β (cube4 (N_lat m)) (cellRefl0 x) U =
        rescaledCubeField C z β (cube4 (N_lat m)) x (reflLinkConfig0 U) := by
    intro m z β x U
    unfold rescaledCubeField aff
    rw [plaqCubeCellField_cellRefl0 C.wilsonPlaq C.wilsonPlaq_conj C.wilsonPlaq_inv x U]
  have hφ_refl_inv : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m)))
      (U : Link4D (cube4 (N_lat m)) → G),
      φ_0pp m (cellRefl0 x) (reflLinkConfig0 U) = φ_0pp m x U := by
    intro m x U
    rw [hφ_cell m x (reflLinkConfig0 U), reflLinkConfig0_involutive]
  have hpt : ∀ (h : HypercubeCurv18Tag4D) (m : ℕ)
      (x : Site4D (cube4 (N_lat m))) (U : Link4D (cube4 (N_lat m)) → G),
      cellRefl0SymPartner (mcTagThetaSign4D h.toCurvatureTag)
        (latticeChannelObs4D C R_aux N_lat φ_0pp P (embedTag4D h.toCurvatureTag) m) x U =
      latticeChannelObs4D C R_aux N_lat φ_0pp P (embedTag4D h.toCurvatureTag) m x U := by
    intro h m x U
    cases h with
    | scalar0pp =>
        change (1 / 2 : ℝ) * (φ_0pp m x U + 1 * φ_0pp m (cellRefl0 x) (reflLinkConfig0 U)) =
          φ_0pp m x U
        rw [hφ_refl_inv m x U]
        ring
    | pseudoscalar0mp =>
        change (1 / 2 : ℝ) * (P.Z_0mp m * plaqDualPseudoscalarField C.wilsonPlaq x U +
            (-1 : ℝ) * (P.Z_0mp m *
              plaqDualPseudoscalarField C.wilsonPlaq (cellRefl0 x) (reflLinkConfig0 U))) =
          P.Z_0mp m * plaqDualPseudoscalarField C.wilsonPlaq x U
        have hp : plaqDualPseudoscalarField C.wilsonPlaq (cellRefl0 x) (reflLinkConfig0 U) =
            -plaqDualPseudoscalarField C.wilsonPlaq x U := by
          rw [← actCellIso_reflAxis0_eq_cellRefl0 x, ← actConfIso_reflAxis0_eq_reflLinkConfig0 U,
            plaqDualPseudoscalarField_actConfIso (reflAxis 0) C.wilsonPlaq
              C.wilsonPlaq_conj C.wilsonPlaq_inv x U,
            signedPermDet_reflAxis 0, neg_one_mul]
        rw [hp]
        ring
    | stress2pp μ ν =>
        change (1 / 2 : ℝ) *
            (((if μ = ν then P.Z_2pp_diag m else P.Z_2pp_off m) *
                plaqStressTensorFieldCov C.wilsonPlaq μ ν x U +
              if μ = ν then
                (1 / 4 : ℝ) * (P.Z_trace_mix m * φ_0pp m x U - P.c_trace_sub m)
              else 0) +
            ((if μ = 0 then -1 else 1) * (if ν = 0 then -1 else 1)) *
              ((if μ = ν then P.Z_2pp_diag m else P.Z_2pp_off m) *
                  plaqStressTensorFieldCov C.wilsonPlaq μ ν (cellRefl0 x) (reflLinkConfig0 U) +
                if μ = ν then
                  (1 / 4 : ℝ) *
                    (P.Z_trace_mix m * φ_0pp m (cellRefl0 x) (reflLinkConfig0 U) -
                      P.c_trace_sub m)
                else 0)) =
          (if μ = ν then P.Z_2pp_diag m else P.Z_2pp_off m) *
              plaqStressTensorFieldCov C.wilsonPlaq μ ν x U +
            if μ = ν then
              (1 / 4 : ℝ) * (P.Z_trace_mix m * φ_0pp m x U - P.c_trace_sub m)
            else 0
        have hT : plaqStressTensorFieldCov C.wilsonPlaq μ ν (cellRefl0 x) (reflLinkConfig0 U) =
            (if μ = 0 then -1 else 1) * (if ν = 0 then -1 else 1) *
              plaqStressTensorFieldCov C.wilsonPlaq μ ν x U := by
          rw [← actCellIso_reflAxis0_eq_cellRefl0 x, ← actConfIso_reflAxis0_eq_reflLinkConfig0 U,
            plaqStressTensorFieldCov_actConfIso (reflAxis 0) C.wilsonPlaq
              C.wilsonPlaq_conj C.wilsonPlaq_inv μ ν x U,
            axisSign_reflAxis 0 μ, axisSign_reflAxis 0 ν]
          simp only [reflAxis_perm, Equiv.Perm.one_apply]
        rw [hT, hφ_refl_inv m x U]
        have hsq_μ : (if μ = 0 then (-1 : ℝ) else 1) * (if μ = 0 then -1 else 1) = 1 := by
          by_cases h0 : μ = 0 <;> simp [h0]
        have hsq_ν : (if ν = 0 then (-1 : ℝ) else 1) * (if ν = 0 then -1 else 1) = 1 := by
          by_cases h0 : ν = 0 <;> simp [h0]
        by_cases hμν : μ = ν
        · subst hμν
          simp only [↓reduceIte]
          rw [hsq_μ]
          ring
        · simp only [hμν, ↓reduceIte, add_zero]
          set sμ : ℝ := if μ = 0 then -1 else 1
          set sν : ℝ := if ν = 0 then -1 else 1
          have hprod_sq : (sμ * sν) * (sμ * sν) = 1 := by
            calc (sμ * sν) * (sμ * sν) = (sμ * sμ) * (sν * sν) := by ring
              _ = 1 := by rw [hsq_μ, hsq_ν, mul_one]
          linear_combination
            (1 / 2 : ℝ) * P.Z_2pp_off m * plaqStressTensorFieldCov C.wilsonPlaq μ ν x U * hprod_sq
  refine ⟨card_hypercubeCurv18Tag4D, hresc_cell, hpt, fun m n β a hs F ↦ ?_⟩
  have hfun : (fun i : Fin n ↦ cellRefl0SymPartner (mcTagThetaSign4D (hs i).toCurvatureTag)
      (latticeChannelObs4D C R_aux N_lat φ_0pp P (embedTag4D (hs i).toCurvatureTag) m)) =
      fun i ↦ latticeChannelObs4D C R_aux N_lat φ_0pp P
        (embedTag4D (hs i).toCurvatureTag) m :=
    funext fun i ↦ funext fun x ↦ funext fun U ↦ hpt (hs i) m x U
  rw [hfun, sub_self]

private lemma o4EquivN_inv_left_mcuv (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ)
    (x : SpacetimeN n) :
    o4EquivN n Q⁻¹ (o4EquivN n Q x) = x := by
  funext i
  change (Q⁻¹.1.mulVec (Q.1.mulVec (x i))) = x i
  have hinv : Q⁻¹.1 * Q.1 = 1 := congrArg Subtype.val (inv_mul_cancel Q)
  rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]

private lemma ae_not_lattice_wall_spacetimeN (n : ℕ) (a : ℝ) :
    ∀ᵐ x : SpacetimeN n ∂volume, ∀ (i : Fin n) (μ : Fin 4) (j : ℤ), x i μ ≠ (j : ℝ) * a := by
  rw [ae_all_iff]
  intro i
  rw [ae_all_iff]
  intro μ
  rw [ae_all_iff]
  intro j
  exact (Measure.quasiMeasurePreserving_eval
    (fun _ : Fin n ↦ (volume : Measure Spacetime4)) i).ae
    (Measure.ae_eval_ne (fun _ : Fin 4 ↦ (volume : Measure ℝ)) μ ((j : ℝ) * a))

private lemma idxSite_cellIdx_o4EquivN_signedPerm {L : ℕ} (g : SignedPerm4)
    {a : ℝ} (ha : 0 < a) (n : ℕ) {x : SpacetimeN n}
    (hoff : ∀ (i : Fin n) (μ : Fin 4) (j : ℤ), x i μ ≠ (j : ℝ) * a) (i : Fin n) :
    idxSite (cube4 L) (cellIdx a n (o4EquivN n (toOrthogonal g) x) i) =
      actCellIso g (idxSite (cube4 L) (cellIdx a n x i)) := by
  funext μ
  have ho4 : o4EquivN n (toOrthogonal g) x i μ =
      (if g.neg μ then (-1 : ℝ) else 1) * x i (g.perm μ) := by
    change (toOrthogonal g).1.mulVec (x i) μ = _
    rw [toOrthogonal_mulVec, smul_apply]
  unfold actCellIso
  rw [actCell_apply]
  change ((⌊o4EquivN n (toOrthogonal g) x i μ / a⌋ : ℤ) : ZMod L) =
    if g.neg μ then -((⌊x i (g.perm μ) / a⌋ : ℤ) : ZMod L) - 1
    else ((⌊x i (g.perm μ) / a⌋ : ℤ) : ZMod L)
  rw [ho4]
  cases hg : g.neg μ
  · simp
  · simp only [↓reduceIte, neg_one_mul]
    rw [floor_neg_div_of_not_int ha (hoff i (g.perm μ))]
    push_cast
    ring

/-- **`MCUV3b` (`hypercube18_latticeMixedSchwinger_signedPerm384_equivariant` — zero open
    hypotheses):**
    At every finite `(M, a > 0, β)` and every `g : SignedPerm4` (`384` hyperoctahedral elements),
    under isotropic `2^{++}` renormalization `P.Z_2pp_diag m = P.Z_2pp_off m` (with arbitrary
    `Z_trace_mix` and `c_trace_sub`) and `SignedPerm4`-invariant `φ_0pp` (which holds
    unconditionally for `rescaledCubeField`), all `18` hypercube channels transform pointwise on
    `(actCellIso g x, actConfIso G g U)` and in `latticeMixedSchwinger` by exact orthogonal tensor
    signs (`1`, `signedPermDet g`, and `axisSign g μ * axisSign g ν`). -/
theorem hypercube18_latticeMixedSchwinger_signedPerm384_equivariant
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d d_aux : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (R_aux : ContUnitaryRep G d_aux)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (φ_0pp : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (m : ℕ)
    (hφ_b4 : ∀ (g : SignedPerm4) (x : Site4D (cube4 (N_lat m)))
      (U : Link4D (cube4 (N_lat m)) → G),
      φ_0pp m (actCellIso g x) (actConfIso G g U) = φ_0pp m x U)
    (P : CurvatureRenormTower4D)
    (hZ_iso : P.Z_2pp_diag m = P.Z_2pp_off m)
    {a : ℝ} (ha : 0 < a) (β : ℝ) :
    Fintype.card SignedPerm4 = 384 ∧
    (∀ (g : SignedPerm4) (z : ℝ) (x : Site4D (cube4 (N_lat m)))
      (U : Link4D (cube4 (N_lat m)) → G),
      rescaledCubeField C z β (cube4 (N_lat m)) (actCellIso g x) (actConfIso G g U) =
        rescaledCubeField C z β (cube4 (N_lat m)) x U) ∧
    (∀ (g : SignedPerm4) (h : HypercubeCurv18Tag4D)
      (x : Site4D (cube4 (N_lat m))) (U : Link4D (cube4 (N_lat m)) → G),
      latticeChannelObs4D C R_aux N_lat φ_0pp P (embedTag4D h.toCurvatureTag) m
          (actCellIso g x) (actConfIso G g U) =
        mcHypercubeSignedPermSign g h *
          latticeChannelObs4D C R_aux N_lat φ_0pp P
            (embedTag4D (mcHypercubeSignedPermTag g h).toCurvatureTag) m x U) ∧
    (∀ (n : ℕ) (hs : Fin n → HypercubeCurv18Tag4D) (g : SignedPerm4)
      (F : SchwartzMap (SpacetimeN n) ℂ),
      latticeMixedSchwinger C.wilsonPlaq β (cube4 (N_lat m)) a n
          (fun i ↦ latticeChannelObs4D C R_aux N_lat φ_0pp P
            (embedTag4D (hs i).toCurvatureTag) m)
          (schwartzO4N n (toOrthogonal g⁻¹) F) =
        ((∏ i : Fin n, mcHypercubeSignedPermSign g (hs i) : ℝ) : ℂ) *
          latticeMixedSchwinger C.wilsonPlaq β (cube4 (N_lat m)) a n
            (fun i ↦ latticeChannelObs4D C R_aux N_lat φ_0pp P
              (embedTag4D (mcHypercubeSignedPermTag g (hs i)).toCurvatureTag) m) F ∧
      latticeMixedSchwinger C.wilsonPlaq β (cube4 (N_lat m)) a n
          (fun i ↦ latticeChannelObs4D C R_aux N_lat φ_0pp P
            (embedTag4D (hs i).toCurvatureTag) m)
          (schwartzO4N n (toOrthogonal g) F) =
        ((∏ i : Fin n, mcHypercubeSignedPermSign g⁻¹ (hs i) : ℝ) : ℂ) *
          latticeMixedSchwinger C.wilsonPlaq β (cube4 (N_lat m)) a n
            (fun i ↦ latticeChannelObs4D C R_aux N_lat φ_0pp P
              (embedTag4D (mcHypercubeSignedPermTag g⁻¹ (hs i)).toCurvatureTag) m) F) := by
  have hresc_b4 : ∀ (g : SignedPerm4) (z : ℝ) (x : Site4D (cube4 (N_lat m)))
      (U : Link4D (cube4 (N_lat m)) → G),
      rescaledCubeField C z β (cube4 (N_lat m)) (actCellIso g x) (actConfIso G g U) =
        rescaledCubeField C z β (cube4 (N_lat m)) x U := by
    intro g z x U
    unfold rescaledCubeField aff
    rw [plaqCubeCellField_actConfIso g C.wilsonPlaq C.wilsonPlaq_conj C.wilsonPlaq_inv x U]
  have hobs_b4 : ∀ (g : SignedPerm4) (h : HypercubeCurv18Tag4D)
      (x : Site4D (cube4 (N_lat m))) (U : Link4D (cube4 (N_lat m)) → G),
      latticeChannelObs4D C R_aux N_lat φ_0pp P (embedTag4D h.toCurvatureTag) m
          (actCellIso g x) (actConfIso G g U) =
        mcHypercubeSignedPermSign g h *
          latticeChannelObs4D C R_aux N_lat φ_0pp P
            (embedTag4D (mcHypercubeSignedPermTag g h).toCurvatureTag) m x U := by
    intro g h x U
    cases h with
    | scalar0pp =>
        change φ_0pp m (actCellIso g x) (actConfIso G g U) = (1 : ℝ) * φ_0pp m x U
        rw [one_mul]
        exact hφ_b4 g x U
    | pseudoscalar0mp =>
        change P.Z_0mp m *
            plaqDualPseudoscalarField C.wilsonPlaq (actCellIso g x) (actConfIso G g U) =
          signedPermDet g * (P.Z_0mp m * plaqDualPseudoscalarField C.wilsonPlaq x U)
        rw [plaqDualPseudoscalarField_actConfIso g C.wilsonPlaq
          C.wilsonPlaq_conj C.wilsonPlaq_inv x U]
        ring
    | stress2pp μ ν =>
        change (if μ = ν then P.Z_2pp_diag m else P.Z_2pp_off m) *
              plaqStressTensorFieldCov C.wilsonPlaq μ ν (actCellIso g x) (actConfIso G g U) +
            (if μ = ν then
              (1 / 4 : ℝ) *
                (P.Z_trace_mix m * φ_0pp m (actCellIso g x) (actConfIso G g U) - P.c_trace_sub m)
            else 0) =
          (axisSign g μ * axisSign g ν) *
            ((if g.perm μ = g.perm ν then P.Z_2pp_diag m else P.Z_2pp_off m) *
                plaqStressTensorFieldCov C.wilsonPlaq (g.perm μ) (g.perm ν) x U +
              if g.perm μ = g.perm ν then
                (1 / 4 : ℝ) * (P.Z_trace_mix m * φ_0pp m x U - P.c_trace_sub m)
              else 0)
        rw [hZ_iso, plaqStressTensorFieldCov_actConfIso g C.wilsonPlaq
            C.wilsonPlaq_conj C.wilsonPlaq_inv μ ν x U,
          hφ_b4 g x U]
        by_cases hμν : μ = ν
        · subst hμν
          simp only [↓reduceIte]
          rw [axisSign_mul_self g μ, one_mul, one_mul]
        · have hp : g.perm μ ≠ g.perm ν := fun e ↦ hμν (g.perm.injective e)
          simp only [hμν, hp, ↓reduceIte, add_zero]
          ring
  have hschw_inv : ∀ (n : ℕ) (hs : Fin n → HypercubeCurv18Tag4D) (g : SignedPerm4)
      (F : SchwartzMap (SpacetimeN n) ℂ),
      latticeMixedSchwinger C.wilsonPlaq β (cube4 (N_lat m)) a n
          (fun i ↦ latticeChannelObs4D C R_aux N_lat φ_0pp P
            (embedTag4D (hs i).toCurvatureTag) m)
          (schwartzO4N n (toOrthogonal g⁻¹) F) =
        ((∏ i : Fin n, mcHypercubeSignedPermSign g (hs i) : ℝ) : ℂ) *
          latticeMixedSchwinger C.wilsonPlaq β (cube4 (N_lat m)) a n
            (fun i ↦ latticeChannelObs4D C R_aux N_lat φ_0pp P
              (embedTag4D (mcHypercubeSignedPermTag g (hs i)).toCurvatureTag) m) F := by
    intro n hs g F
    let φ_lhs : Fin n → Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ :=
      fun i ↦ latticeChannelObs4D C R_aux N_lat φ_0pp P (embedTag4D (hs i).toCurvatureTag) m
    let φ_rhs : Fin n → Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ :=
      fun i ↦ latticeChannelObs4D C R_aux N_lat φ_0pp P
        (embedTag4D (mcHypercubeSignedPermTag g (hs i)).toCurvatureTag) m
    let Q : Matrix.orthogonalGroup (Fin 4) ℝ := toOrthogonal g⁻¹
    have hQ_inv : Q⁻¹ = toOrthogonal g := by
      dsimp only [Q]
      rw [← map_inv, inv_inv]
    rw [latticeMixedSchwinger_apply_siteCorr, latticeMixedSchwinger_apply_siteCorr,
      ← integral_const_mul]
    have hpt1 : ∀ x : SpacetimeN n,
        schwartzO4N n Q F x *
            ((latticeMixedSiteCorr C.wilsonPlaq β (cube4 (N_lat m)) a n φ_lhs x : ℝ) : ℂ) =
          F (o4EquivN n Q x) *
            ((latticeMixedSiteCorr C.wilsonPlaq β (cube4 (N_lat m)) a n φ_lhs
              (o4EquivN n (toOrthogonal g) (o4EquivN n Q x)) : ℝ) : ℂ) := by
      intro x
      change F (o4EquivN n Q x) * _ = F (o4EquivN n Q x) * _
      rw [← hQ_inv, o4EquivN_inv_left_mcuv n Q x]
    have hchg : (∫ x : SpacetimeN n,
          schwartzO4N n Q F x *
            ((latticeMixedSiteCorr C.wilsonPlaq β (cube4 (N_lat m)) a n φ_lhs x : ℝ) : ℂ)) =
        ∫ y : SpacetimeN n,
          F y * ((latticeMixedSiteCorr C.wilsonPlaq β (cube4 (N_lat m)) a n φ_lhs
            (o4EquivN n (toOrthogonal g) y) : ℝ) : ℂ) := by
      simp_rw [hpt1]
      exact MeasurePreserving.integral_comp'
        (f := (o4EquivN n Q).toHomeomorph.toMeasurableEquiv)
        (measurePreserving_o4EquivN n Q)
        (fun y : SpacetimeN n ↦
          F y * ((latticeMixedSiteCorr C.wilsonPlaq β (cube4 (N_lat m)) a n φ_lhs
            (o4EquivN n (toOrthogonal g) y) : ℝ) : ℂ))
    rw [hchg]
    refine integral_congr_ae ?_
    filter_upwards [ae_not_lattice_wall_spacetimeN n a] with y hy
    have hcorr : latticeMixedSiteCorr C.wilsonPlaq β (cube4 (N_lat m)) a n φ_lhs
        (o4EquivN n (toOrthogonal g) y) =
        (∏ i : Fin n, mcHypercubeSignedPermSign g (hs i)) *
          latticeMixedSiteCorr C.wilsonPlaq β (cube4 (N_lat m)) a n φ_rhs y := by
      unfold latticeMixedSiteCorr latticeMixedSiteCorrSites
      simp only [idxSite_cellIdx_o4EquivN_signedPerm g ha n hy]
      refine (ymExpect4D_actConfIso G g C.wilsonPlaq_conj C.wilsonPlaq_inv β
        (fun U ↦ ∏ i : Fin n,
          φ_lhs i (actCellIso g (idxSite (cube4 (N_lat m)) (cellIdx a n y i))) U)).symm.trans ?_
      change ymExpect4D G C.wilsonPlaq β (cube4 (N_lat m))
          (fun U : Link4D (cube4 (N_lat m)) → G ↦
            ∏ i : Fin n, φ_lhs i
              (actCellIso g (idxSite (cube4 (N_lat m)) (cellIdx a n y i)))
              (actConfIso G g U)) =
        (∏ i : Fin n, mcHypercubeSignedPermSign g (hs i)) *
          ymExpect4D G C.wilsonPlaq β (cube4 (N_lat m))
            (fun U : Link4D (cube4 (N_lat m)) → G ↦
              ∏ i : Fin n, φ_rhs i (idxSite (cube4 (N_lat m)) (cellIdx a n y i)) U)
      have hprod_eq : (fun U : Link4D (cube4 (N_lat m)) → G ↦
          ∏ i : Fin n, φ_lhs i
            (actCellIso g (idxSite (cube4 (N_lat m)) (cellIdx a n y i)))
            (actConfIso G g U)) =
          fun U ↦ (∏ i : Fin n, mcHypercubeSignedPermSign g (hs i)) *
            ∏ i : Fin n, φ_rhs i (idxSite (cube4 (N_lat m)) (cellIdx a n y i)) U := by
        funext U
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        exact hobs_b4 g (hs i) (idxSite (cube4 (N_lat m)) (cellIdx a n y i)) U
      rw [hprod_eq, Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul]
    rw [hcorr, Complex.ofReal_mul]
    ring
  refine ⟨card_signedPerm4, hresc_b4, hobs_b4, fun n hs g F ↦ ⟨hschw_inv n hs g F, ?_⟩⟩
  have hfwd := hschw_inv n hs g⁻¹ F
  rwa [inv_inv] at hfwd

/-! ## Section 4 (`MCUV4`): Centered `CurvatureRenormTower4D` 1-Point Vanishing `hcenter1 = 0`,
Even-Torus `cellRefl0SymPartner` Two-Point Reflection Positivity, and Lattice OPE Kernel Bridge -/

/-- Fully centered `CurvatureRenormTower4D` with `c_trace_sub = 0`, `curvQuadMix = 0`,
    `c_curvQuad_trace = 0`, and `c_curvQuad_sub` equal to `Z_curvQuad * fieldMean(curvQuadRaw)`,
    guaranteeing exact finite-torus 1-point vanishing `ymExpect4D = 0` across all `274` primary
    tags while preserving exact pointwise rank-4 Riemann index symmetries. -/
def mcFullyCenteredRenormTower4D
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (β_lat : ℕ → ℝ) (base : CurvatureRenormTower4D) : CurvatureRenormTower4D where
  r_mix := base.r_mix
  Z_0mp := base.Z_0mp
  hZ_0mp_pos := base.hZ_0mp_pos
  Z_2pp_diag := base.Z_2pp_diag
  hZ_2pp_diag_pos := base.hZ_2pp_diag_pos
  Z_2pp_off := base.Z_2pp_off
  hZ_2pp_off_pos := base.hZ_2pp_off_pos
  Z_trace_mix := base.Z_trace_mix
  c_trace_sub := fun _ ↦ 0
  Z_curvQuad := base.Z_curvQuad
  hZ_curvQuad_pos := base.hZ_curvQuad_pos
  curvQuadMix := fun _ _ _ _ _ _ _ _ _ ↦ 0
  c_curvQuad_trace := fun _ _ _ _ _ ↦ 0
  c_curvQuad_sub := fun i j k l m ↦
    base.Z_curvQuad i j k l m *
      fieldMean C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (latticeCurvQuadRaw C.rep i j k l)
  Z_poly := base.Z_poly
  hZ_poly_pos := base.hZ_poly_pos
  polyMix := base.polyMix
  hPolyMix_len := base.hPolyMix_len
  hPolyMix_rad := base.hPolyMix_rad
  c_poly := base.c_poly
  Z_loopPoly := base.Z_loopPoly
  hZ_loopPoly_pos := base.hZ_loopPoly_pos
  loopPolyMix := base.loopPolyMix
  hLoopPolyMix_rad := base.hLoopPolyMix_rad
  c_loopPoly := base.c_loopPoly
  Z_auxLoop := base.Z_auxLoop
  hZ_auxLoop_pos := base.hZ_auxLoop_pos
  auxLoopMix := base.auxLoopMix
  hAuxLoopMix_rad := base.hAuxLoopMix_rad
  c_auxLoop := base.c_auxLoop

private lemma continuous_latticeCurvQuadRaw_mcuv
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} (R : ContUnitaryRep G d) {N : Fin 4 → ℕ}
    (i j k l : Fin 4) (x : Site4D N) :
    Continuous (latticeCurvQuadRaw R i j k l x) := by
  have hop : ∀ μ ν : Fin 4,
      Continuous (fun U : Link4D N → G ↦ orientedPlaqHolonomy4D U x μ ν) := fun μ ν ↦ by
    unfold orientedPlaqHolonomy4D
    exact (((continuous_apply (x, μ)).mul (continuous_apply (shiftSite4D x μ, ν))).mul
      (continuous_apply (shiftSite4D x ν, μ)).inv).mul (continuous_apply (x, ν)).inv
  have hmat : ∀ μ ν : Fin 4,
      Continuous (fun U : Link4D N → G ↦ R.ρ (orientedPlaqHolonomy4D U x μ ν)) :=
    fun μ ν ↦ continuous_matrix fun a b ↦ (R.ρ_cont a b).comp (hop μ ν)
  have hprod := ((hmat i j).sub (hmat j i)).mul ((hmat k l).sub (hmat l k))
  have htr : Continuous (fun M : Matrix (Fin d) (Fin d) ℂ ↦ (M.trace).re) :=
    Complex.continuous_re.comp (continuous_finsetSum _ fun a _ ↦ continuous_apply_apply a a)
  unfold latticeCurvQuadRaw
  exact (htr.comp hprod).neg

private lemma latticeCurvQuadRaw_shift_mcuv
    {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) {N : Fin 4 → ℕ}
    (i j k l : Fin 4) (x v : Site4D N) (U : Link4D N → G) :
    latticeCurvQuadRaw R i j k l (x + v) (shiftConfig v U) = latticeCurvQuadRaw R i j k l x U := by
  have hop : ∀ μ ν : Fin 4,
      orientedPlaqHolonomy4D (shiftConfig v U) (x + v) μ ν = orientedPlaqHolonomy4D U x μ ν := by
    intro μ ν
    have hsh : ∀ α : Fin 4, shiftSite4D (x + v) α = shiftSite4D x α + v := fun α ↦ by
      rw [shiftSite4D_eq_add_single, shiftSite4D_eq_add_single, add_right_comm]
    unfold orientedPlaqHolonomy4D
    rw [hsh μ, hsh ν, shiftConfig_apply, shiftConfig_apply, shiftConfig_apply, shiftConfig_apply]
  unfold latticeCurvQuadRaw
  rw [hop i j, hop j i, hop k l, hop l k]

/-- **`MCUV4a` (`mcFullyCenteredRenormTower_primary_expect_eq_zero` — zero open hypotheses):**
    For `P_ctr := mcFullyCenteredRenormTower4D C N_lat β_lat base` and any centered continuous
    `0^{++}` scalar field `φ_0pp` (`ymExpect4D ... (φ_0pp m x) = 0`, which holds unconditionally
    for `rescaledCubeField`), **all `274` primary curvature tags** `t : CurvatureChannelTag4D`
    (`scalar0pp`, `pseudoscalar0mp`, `16` `stress2pp μ ν`, and `256` `curvQuad i j k l`) have
    exact finite-torus 1-point expectation `ymExpect4D = 0` at every `(m, x)`, while symmetric
    `Z_curvQuad` preserves all three rank-4 Riemann index symmetries **pointwise**. -/
theorem mcFullyCenteredRenormTower_primary_expect_eq_zero
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d d_aux : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (R_aux : ContUnitaryRep G d_aux)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (β_lat : ℕ → ℝ) (base : CurvatureRenormTower4D)
    (φ_0pp : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (hφ_cont : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m))), Continuous (φ_0pp m x))
    (hφ_mean0 : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m))),
      ymExpect4D G C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (φ_0pp m x) = 0) :
    let P_ctr := mcFullyCenteredRenormTower4D C N_lat β_lat base
    Fintype.card CurvatureChannelTag4D = 274 ∧
    (∀ (m : ℕ) (z : ℝ) (x : Site4D (cube4 (N_lat m))),
      ymExpect4D G C.wilsonPlaq (β_lat m) (cube4 (N_lat m))
        (rescaledCubeField C z (β_lat m) (cube4 (N_lat m)) x) = 0) ∧
    (∀ (t : CurvatureChannelTag4D) (m : ℕ) (x : Site4D (cube4 (N_lat m))),
      ymExpect4D G C.wilsonPlaq (β_lat m) (cube4 (N_lat m))
        (latticeChannelObs4D C R_aux N_lat φ_0pp P_ctr (embedTag4D t) m x) = 0) ∧
    (∀ (m : ℕ) (x : Site4D (cube4 (N_lat m))) (U : Link4D (cube4 (N_lat m)) → G),
      (∑ μ : Fin 4, latticeChannelObs4D C R_aux N_lat φ_0pp P_ctr
          (embedTag4D (.stress2pp μ μ)) m x U) =
        base.Z_trace_mix m * φ_0pp m x U) ∧
    ((∀ (i j k l : Fin 4) (m : ℕ),
        base.Z_curvQuad j i k l m = base.Z_curvQuad i j k l m ∧
        base.Z_curvQuad i j l k m = base.Z_curvQuad i j k l m ∧
        base.Z_curvQuad k l i j m = base.Z_curvQuad i j k l m) →
      ∀ (i j k l : Fin 4) (m : ℕ) (x : Site4D (cube4 (N_lat m)))
        (U : Link4D (cube4 (N_lat m)) → G),
        latticeChannelObs4D C R_aux N_lat φ_0pp P_ctr
            (embedTag4D (.curvQuad j i k l)) m x U =
          -latticeChannelObs4D C R_aux N_lat φ_0pp P_ctr
            (embedTag4D (.curvQuad i j k l)) m x U ∧
        latticeChannelObs4D C R_aux N_lat φ_0pp P_ctr
            (embedTag4D (.curvQuad i j l k)) m x U =
          -latticeChannelObs4D C R_aux N_lat φ_0pp P_ctr
            (embedTag4D (.curvQuad i j k l)) m x U ∧
        latticeChannelObs4D C R_aux N_lat φ_0pp P_ctr
            (embedTag4D (.curvQuad k l i j)) m x U =
          latticeChannelObs4D C R_aux N_lat φ_0pp P_ctr
            (embedTag4D (.curvQuad i j k l)) m x U) := by
  intro P_ctr
  have hresc0 : ∀ (m : ℕ) (z : ℝ) (x : Site4D (cube4 (N_lat m))),
      ymExpect4D G C.wilsonPlaq (β_lat m) (cube4 (N_lat m))
        (rescaledCubeField C z (β_lat m) (cube4 (N_lat m)) x) = 0 := by
    intro m z x
    unfold rescaledCubeField aff fieldMean
    rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul,
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub G C.continuous_wilsonPlaq (β_lat m)
        (cube4 (N_lat m)) (continuous_plaqCubeCellField C.continuous_wilsonPlaq x)
        continuous_const,
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G C.continuous_wilsonPlaq (β_lat m)
        (cube4 (N_lat m))]
    have hsh := ymExpect4D_site_const (G := G) (N := cube4 (N_lat m)) C.wilsonPlaq (β_lat m)
      (plaqCubeCellField C.wilsonPlaq) (plaqCubeCellField_shift C.wilsonPlaq)
    rw [hsh x, sub_self, mul_zero]
  have hexp0 : ∀ (t : CurvatureChannelTag4D) (m : ℕ) (x : Site4D (cube4 (N_lat m))),
      ymExpect4D G C.wilsonPlaq (β_lat m) (cube4 (N_lat m))
        (latticeChannelObs4D C R_aux N_lat φ_0pp P_ctr (embedTag4D t) m x) = 0 := by
    intro t m x
    cases t with
    | scalar0pp =>
        exact hφ_mean0 m x
    | pseudoscalar0mp =>
        change ymExpect4D G C.wilsonPlaq (β_lat m) (cube4 (N_lat m))
            (fun U ↦ base.Z_0mp m * plaqDualPseudoscalarField C.wilsonPlaq x U) = 0
        rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul,
          ymExpect4D_pseudoscalar_eq_zero C (β_lat m) (N_lat m) x, mul_zero]
    | stress2pp μ ν =>
        change ymExpect4D G C.wilsonPlaq (β_lat m) (cube4 (N_lat m))
            (fun U ↦ (if μ = ν then base.Z_2pp_diag m else base.Z_2pp_off m) *
                plaqStressTensorFieldCov C.wilsonPlaq μ ν x U +
              if μ = ν then
                (1 / 4 : ℝ) * (base.Z_trace_mix m * φ_0pp m x U - 0)
              else 0) = 0
        by_cases hμν : μ = ν
        · subst hμν
          simp only [↓reduceIte, sub_zero]
          have hadd := Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add G C.continuous_wilsonPlaq
            (β_lat m) (cube4 (N_lat m))
            (F := fun U ↦ base.Z_2pp_diag m * plaqStressTensorFieldCov C.wilsonPlaq μ μ x U)
            (F' := fun U ↦ (1 / 4 : ℝ) * (base.Z_trace_mix m * φ_0pp m x U))
            (continuous_const.mul
              (continuous_plaqStressTensorFieldCov C.continuous_wilsonPlaq μ μ x))
            (continuous_const.mul (continuous_const.mul (hφ_cont m x)))
          rw [hadd,
            Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul,
            ymExpect4D_stressCov_eq_zero C (β_lat m) (N_lat m) x μ μ, mul_zero, zero_add,
            Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul,
            Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul,
            hφ_mean0 m x, mul_zero, mul_zero]
        · simp only [hμν, ↓reduceIte, add_zero]
          rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul,
            ymExpect4D_stressCov_eq_zero C (β_lat m) (N_lat m) x μ ν, mul_zero]
    | curvQuad i j k l =>
        have hfn : latticeChannelObs4D C R_aux N_lat φ_0pp P_ctr
            (embedTag4D (.curvQuad i j k l)) m x =
            fun U ↦ base.Z_curvQuad i j k l m * latticeCurvQuadRaw C.rep i j k l x U -
              base.Z_curvQuad i j k l m *
                fieldMean C.wilsonPlaq (β_lat m) (cube4 (N_lat m))
                  (latticeCurvQuadRaw C.rep i j k l) := by
          funext U
          simp [latticeChannelObs4D, embedTag4D, P_ctr, mcFullyCenteredRenormTower4D]
        rw [hfn,
          Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub G C.continuous_wilsonPlaq (β_lat m)
            (cube4 (N_lat m))
            (F := fun U ↦ base.Z_curvQuad i j k l m * latticeCurvQuadRaw C.rep i j k l x U)
            (F' := fun _ ↦ base.Z_curvQuad i j k l m *
              fieldMean C.wilsonPlaq (β_lat m) (cube4 (N_lat m))
                (latticeCurvQuadRaw C.rep i j k l))
            (continuous_const.mul (continuous_latticeCurvQuadRaw_mcuv C.rep i j k l x))
            continuous_const,
          Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul,
          Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G C.continuous_wilsonPlaq (β_lat m)
            (cube4 (N_lat m))]
        unfold fieldMean
        have hsh := ymExpect4D_site_const (G := G) (N := cube4 (N_lat m)) C.wilsonPlaq (β_lat m)
          (latticeCurvQuadRaw C.rep i j k l) (latticeCurvQuadRaw_shift_mcuv C.rep i j k l)
        rw [hsh x, sub_self]
  have htr : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m))) (U : Link4D (cube4 (N_lat m)) → G),
      (∑ μ : Fin 4, latticeChannelObs4D C R_aux N_lat φ_0pp P_ctr
          (embedTag4D (.stress2pp μ μ)) m x U) =
        base.Z_trace_mix m * φ_0pp m x U :=
    fun m x U ↦ lattice_stress_trace_eq_scalar C R_aux N_lat φ_0pp P_ctr m rfl x U
  refine ⟨card_curvatureChannelTag4D, hresc0, hexp0, htr, fun hZ i j k l m x U ↦ ?_⟩
  have hc_val : ∀ (a b c d₀ : Fin 4),
      latticeChannelObs4D C R_aux N_lat φ_0pp P_ctr
        (embedTag4D (.curvQuad a b c d₀)) m x U =
      base.Z_curvQuad a b c d₀ m * latticeCurvQuadRaw C.rep a b c d₀ x U -
        base.Z_curvQuad a b c d₀ m *
          ymExpect4D G C.wilsonPlaq (β_lat m) (cube4 (N_lat m))
            (latticeCurvQuadRaw C.rep a b c d₀ 0) := by
    intro a b c d₀
    simp [latticeChannelObs4D, embedTag4D, P_ctr, mcFullyCenteredRenormTower4D, fieldMean]
  have hraw_pt := fun (y : Site4D (cube4 (N_lat m))) (V : Link4D (cube4 (N_lat m)) → G) ↦
    latticeCurvQuadRaw_gauge_inv_and_symm C.rep i j k l y (fun _ ↦ 1) V
  have hm_ji : ymExpect4D G C.wilsonPlaq (β_lat m) (cube4 (N_lat m))
      (latticeCurvQuadRaw C.rep j i k l 0) =
      -ymExpect4D G C.wilsonPlaq (β_lat m) (cube4 (N_lat m))
        (latticeCurvQuadRaw C.rep i j k l 0) := by
    have hpt0 : latticeCurvQuadRaw C.rep j i k l (0 : Site4D (cube4 (N_lat m))) =
        fun V ↦ -latticeCurvQuadRaw C.rep i j k l 0 V :=
      funext fun V ↦ (hraw_pt 0 V).2.1
    rw [hpt0, ymExpect4D_neg]
  have hm_lk : ymExpect4D G C.wilsonPlaq (β_lat m) (cube4 (N_lat m))
      (latticeCurvQuadRaw C.rep i j l k 0) =
      -ymExpect4D G C.wilsonPlaq (β_lat m) (cube4 (N_lat m))
        (latticeCurvQuadRaw C.rep i j k l 0) := by
    have hpt0 : latticeCurvQuadRaw C.rep i j l k (0 : Site4D (cube4 (N_lat m))) =
        fun V ↦ -latticeCurvQuadRaw C.rep i j k l 0 V :=
      funext fun V ↦ (hraw_pt 0 V).2.2.1
    rw [hpt0, ymExpect4D_neg]
  have hm_pair : ymExpect4D G C.wilsonPlaq (β_lat m) (cube4 (N_lat m))
      (latticeCurvQuadRaw C.rep k l i j 0) =
      ymExpect4D G C.wilsonPlaq (β_lat m) (cube4 (N_lat m))
        (latticeCurvQuadRaw C.rep i j k l 0) := by
    have hpt0 : latticeCurvQuadRaw C.rep k l i j (0 : Site4D (cube4 (N_lat m))) =
        latticeCurvQuadRaw C.rep i j k l 0 :=
      funext fun V ↦ (hraw_pt 0 V).2.2.2
    rw [hpt0]
  obtain ⟨hZ1, hZ2, hZ3⟩ := hZ i j k l m
  refine ⟨?_, ?_, ?_⟩
  · rw [hc_val j i k l, hc_val i j k l, hZ1, (hraw_pt x U).2.1, hm_ji]
    ring
  · rw [hc_val i j l k, hc_val i j k l, hZ2, (hraw_pt x U).2.2.1, hm_lk]
    ring
  · rw [hc_val k l i j, hc_val i j k l, hZ3, (hraw_pt x U).2.2.2, hm_pair]

/-- **`MCUV4b` (`cellRefl0SymPartner_reflPair_twoPoint_nonneg_and_pos` — zero open hypotheses on
    the lattice measure):**
    On any even-side 4-torus `cube4 (2 * n_half)` (`[NeZero n_half]`) at **every** coupling
    `β : ℝ` and spacing `0 < a`, whenever `θ * θ = 1` (`θ ∈ {+1, -1}`), the `θ`-signed reflected
    pair 2-point Schwinger distribution of `ψ := cellRefl0SymPartner θ φ` equals the sum of the
    real and imaginary positive-half reflected quadratic forms, is unconditionally `≥ 0`, and
    inherits any positive lower bound `v₀` from those reflected positive-half quadratic forms. -/
theorem cellRefl0SymPartner_reflPair_twoPoint_nonneg_and_pos
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (n_half : ℕ) [NeZero n_half]
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) {a : ℝ} (ha : 0 < a)
    {θ : ℝ} (hθ : θ * θ = 1)
    (φ : Site4D (cube4 (2 * n_half)) → (Link4D (cube4 (2 * n_half)) → G) → ℝ)
    (hφ_cont : ∀ x : Site4D (cube4 (2 * n_half)), Continuous (φ x))
    (r_loc : ℕ)
    (hφ_local : ∀ (x : Site4D (cube4 (2 * n_half))) (U V : Link4D (cube4 (2 * n_half)) → G),
      (∀ e : Link4D (cube4 (2 * n_half)),
        SiteNear4D (cube4 (2 * n_half)) r_loc x e.1 → U e = V e) →
      φ x U = φ x V)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0)
    (hlow : ((r_loc + 1 : ℕ) : ℝ) * a ≤ t₀)
    (hhigh : R + ((r_loc + 1 : ℕ) : ℝ) * a < (n_half : ℝ) * a) :
    haveI : NeZero (2 * n_half) := ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne n_half)⟩
    let N := cube4 (2 * n_half)
    let ψ := cellRefl0SymPartner θ φ
    let F₂ := reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos
    let Q_re : ℝ :=
      ∑ σ : Site4D N, ∑ τ : Site4D N,
        ymExpect4D G s β N (fun U ↦ ψ σ (reflLinkConfig0 U) * ψ τ U) *
          ((cellCoeff N a f σ).re * (cellCoeff N a f τ).re)
    let Q_im : ℝ :=
      ∑ σ : Site4D N, ∑ τ : Site4D N,
        ymExpect4D G s β N (fun U ↦ ψ σ (reflLinkConfig0 U) * ψ τ U) *
          ((cellCoeff N a f σ).im * (cellCoeff N a f τ).im)
    θ * (latticeSchwinger s β N a ψ 2 F₂.1).re = Q_re + Q_im ∧
    0 ≤ θ * (latticeSchwinger s β N a ψ 2 F₂.1).re ∧
    (∀ {v₀ : ℝ}, v₀ ≤ Q_re + Q_im →
      v₀ ≤ θ * (latticeSchwinger s β N a ψ 2 F₂.1).re ∧
        v₀ ≤ θ * (latticeMixedSchwinger s β N a 2 ![ψ, ψ] F₂.1).re) := by
  have hn_pos : 0 < n_half := Nat.pos_of_ne_zero (NeZero.ne n_half)
  have : NeZero (2 * n_half) := ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne n_half)⟩
  intro N ψ F₂ Q_re Q_im
  have hN0 : N 0 = 2 * n_half := rfl
  have hψ_cell : ∀ (x : Site4D N) (U : Link4D N → G),
      ψ (cellRefl0 x) U = θ * ψ x (reflLinkConfig0 U) := by
    intro x U
    dsimp only [ψ, cellRefl0SymPartner]
    rw [cellRefl0_involutive, reflLinkConfig0_involutive]
    calc (1 / 2 : ℝ) * (φ (cellRefl0 x) U + θ * φ x (reflLinkConfig0 U))
        = (1 / 2 : ℝ) * ((θ * θ) * φ (cellRefl0 x) U + θ * φ x (reflLinkConfig0 U)) := by
            rw [hθ, one_mul]
      _ = θ * ((1 / 2 : ℝ) * (φ x (reflLinkConfig0 U) + θ * φ (cellRefl0 x) U)) := by ring
  have hψ_cont : ∀ x : Site4D N, Continuous (ψ x) := by
    intro x
    have hrefl_cont : Continuous (reflLinkConfig0 : (Link4D N → G) → (Link4D N → G)) :=
      continuous_reflLinkConfig0 G
    dsimp only [ψ, cellRefl0SymPartner]
    exact continuous_const.mul
      ((hφ_cont x).add (continuous_const.mul ((hφ_cont (cellRefl0 x)).comp hrefl_cont)))
  have hψ_local : ∀ (x : Site4D N) (U V : Link4D N → G),
      (∀ e : Link4D N, SiteNear4D N (r_loc + 1) x e.1 → U e = V e) → ψ x U = ψ x V := by
    intro x U V hUV
    dsimp only [ψ, cellRefl0SymPartner]
    have h1 : φ x U = φ x V :=
      hφ_local x U V fun e ⟨d, hd, he⟩ ↦ hUV e ⟨d, fun μ ↦ (hd μ).trans (by omega), he⟩
    have h2 : φ (cellRefl0 x) (reflLinkConfig0 U) = φ (cellRefl0 x) (reflLinkConfig0 V) := by
      refine hφ_local (cellRefl0 x) (reflLinkConfig0 U) (reflLinkConfig0 V) fun e he ↦ ?_
      rcases he with ⟨d, hd, he_eq⟩
      have hnear_perm : SiteNear4D N (r_loc + 1) x (reflLinkPerm0 e).1 := by
        refine ⟨Function.update d 0 (if e.2 = 0 then -d 0 else 1 - d 0), fun ν ↦ ?_, fun ν ↦ ?_⟩
        · by_cases hν : ν = 0
          · subst hν
            simp only [Function.update_self]
            have h0 := abs_le.mp (hd 0)
            by_cases hm : e.2 = 0 <;> simp only [hm, ↓reduceIte] <;>
              (rw [abs_le]; push_cast; omega)
          · simp only [Function.update_of_ne hν]
            exact (hd ν).trans (by push_cast; omega)
        · by_cases hm : e.2 = 0
          · simp only [reflLinkPerm0_apply, hm, ↓reduceIte]
            by_cases hν : ν = 0
            · subst hν
              have he0 := he_eq 0
              simp only [cellRefl0, Function.update_self] at he0 ⊢
              rw [he0, Int.cast_neg]
              ring
            · have heν := he_eq ν
              simp only [cellRefl0, Function.update_of_ne hν] at heν ⊢
              exact heν
          · simp only [reflLinkPerm0_apply, hm, ↓reduceIte]
            by_cases hν : ν = 0
            · subst hν
              have he0 := he_eq 0
              simp only [reflSite0, cellRefl0, Function.update_self] at he0 ⊢
              rw [he0, Int.cast_sub, Int.cast_one]
              ring
            · have heν := he_eq ν
              simp only [reflSite0, cellRefl0, Function.update_of_ne hν] at heν ⊢
              exact heν
      have hperm := hUV (reflLinkPerm0 e) hnear_perm
      unfold reflLinkConfig0
      by_cases hm : e.2 = 0 <;> simp [hm, hperm]
    rw [h1, h2]
  have hsum := latticeSchwinger_two_pair s β N a ψ F₂.1 (reflConj4 f) f
    (fun x ↦ reflPair_apply R hR t₀ ht₀ f hf_bdd hf_pos x)
  have hsum2 : latticeSchwinger s β N a ψ 2 F₂.1 =
      ∑ σ : Site4D N, ∑ τ : Site4D N,
        ((θ * ymExpect4D G s β N (fun U ↦ ψ σ (reflLinkConfig0 U) * ψ τ U) : ℝ) : ℂ) *
          ((starRingEnd ℂ) (cellCoeff N a f σ) * cellCoeff N a f τ) := by
    rw [hsum, ← Equiv.sum_comp cellRefl0Equiv]
    refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
    change ((pairKernel s β N ψ (cellRefl0 σ) τ : ℝ) : ℂ) *
        (cellCoeff N a (reflConj4 f) (cellRefl0 σ) * cellCoeff N a f τ) = _
    rw [cellCoeff_reflConj4 ha, cellRefl0_involutive]
    have hK : pairKernel s β N ψ (cellRefl0 σ) τ =
        θ * ymExpect4D G s β N (fun U ↦ ψ σ (reflLinkConfig0 U) * ψ τ U) := by
      unfold pairKernel
      have hfn : (fun U : Link4D N → G ↦ ψ (cellRefl0 σ) U * ψ τ U) =
          fun U ↦ θ * (ψ σ (reflLinkConfig0 U) * ψ τ U) := by
        funext U; rw [hψ_cell σ U, mul_assoc]
      rw [hfn, Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul]
    rw [hK]
  have hsupp : ∀ σ : Site4D N, cellCoeff N a f σ ≠ 0 → ∀ U V : Link4D N → G,
      (∀ e : Link4D N, ¬ isNegHalfLink n_half e → U e = V e) → ψ σ U = ψ σ V := by
    intro σ hσ U V hUV
    obtain ⟨k, hk_low, hk_high, hk⟩ :=
      cellCoeff_ne_zero_time ha hf_bdd hR hf_pos hlow hhigh hσ
    exact hψ_local σ U V fun e he ↦
      hUV e (not_isNegHalfLink_of_near hN0 hk_low hk_high hk he)
  have hre : 0 ≤ Q_re := reflected_form_nonneg hN0 hn_pos hs hs_conj hs_inv β ψ hψ_cont
    (fun σ ↦ (cellCoeff N a f σ).re)
    (fun σ hσ ↦ hsupp σ fun h0 ↦ hσ (by rw [h0, Complex.zero_re]))
  have him : 0 ≤ Q_im := reflected_form_nonneg hN0 hn_pos hs hs_conj hs_inv β ψ hψ_cont
    (fun σ ↦ (cellCoeff N a f σ).im)
    (fun σ hσ ↦ hsupp σ fun h0 ↦ hσ (by rw [h0, Complex.zero_im]))
  have heq_Q : θ * (latticeSchwinger s β N a ψ 2 F₂.1).re = Q_re + Q_im := by
    dsimp only [Q_re, Q_im]
    rw [hsum2, Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [Complex.re_ofReal_mul, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    calc θ * ((θ * ymExpect4D G s β N (fun U ↦ ψ σ (reflLinkConfig0 U) * ψ τ U)) *
          ((cellCoeff N a f σ).re * (cellCoeff N a f τ).re -
            -(cellCoeff N a f σ).im * (cellCoeff N a f τ).im))
        = (θ * θ) *
            (ymExpect4D G s β N (fun U ↦ ψ σ (reflLinkConfig0 U) * ψ τ U) *
              ((cellCoeff N a f σ).re * (cellCoeff N a f τ).re) +
            ymExpect4D G s β N (fun U ↦ ψ σ (reflLinkConfig0 U) * ψ τ U) *
              ((cellCoeff N a f σ).im * (cellCoeff N a f τ).im)) := by ring
      _ = ymExpect4D G s β N (fun U ↦ ψ σ (reflLinkConfig0 U) * ψ τ U) *
            ((cellCoeff N a f σ).re * (cellCoeff N a f τ).re) +
          ymExpect4D G s β N (fun U ↦ ψ σ (reflLinkConfig0 U) * ψ τ U) *
            ((cellCoeff N a f σ).im * (cellCoeff N a f τ).im) := by rw [hθ, one_mul]
  have hmix_eq : latticeMixedSchwinger s β N a 2 ![ψ, ψ] F₂.1 =
      latticeSchwinger s β N a ψ 2 F₂.1 := by
    have hpair : (![ψ, ψ] : Fin 2 → Site4D N → (Link4D N → G) → ℝ) = fun _ ↦ ψ := by
      funext i; fin_cases i <;> rfl
    rw [hpair, latticeMixedSchwinger_const_eq]
  refine ⟨heq_Q, ?_, fun {v₀} hv₀ ↦ ?_⟩
  · rw [heq_Q]; exact add_nonneg hre him
  · rw [hmix_eq, heq_Q]
    exact ⟨hv₀, hv₀⟩

private lemma integral_spacetimeN_cons0_mul {m : ℕ}
    (h : Spacetime4 → ℂ) (H : SpacetimeN m → ℂ) :
    (∫ x : SpacetimeN (m + 1), h (x 0) * H (fun j ↦ x j.succ)) =
      (∫ u : Spacetime4, h u) * (∫ y : SpacetimeN m, H y) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ Spacetime4) 0
  rw [← (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ Spacetime4) 0).symm.integral_comp'
    (fun x : SpacetimeN (m + 1) ↦ h (x 0) * H (fun j ↦ x j.succ))]
  have hpt : (fun p : Spacetime4 × SpacetimeN m ↦
      h (e.symm p 0) * H (fun j ↦ e.symm p j.succ)) =
      fun p ↦ h p.1 * H p.2 := by
    funext ⟨u, y⟩
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
  rw [hpt]
  exact MeasureTheory.integral_prod_mul h H

private lemma integral_spacetimeN_cons0_mul_real {m : ℕ}
    (h : Spacetime4 → ℝ) (H : SpacetimeN m → ℝ) :
    (∫ x : SpacetimeN (m + 1), h (x 0) * H (fun j ↦ x j.succ)) =
      (∫ u : Spacetime4, h u) * (∫ y : SpacetimeN m, H y) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ Spacetime4) 0
  rw [← (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ Spacetime4) 0).symm.integral_comp'
    (fun x : SpacetimeN (m + 1) ↦ h (x 0) * H (fun j ↦ x j.succ))]
  have hpt : (fun p : Spacetime4 × SpacetimeN m ↦
      h (e.symm p 0) * H (fun j ↦ e.symm p j.succ)) =
      fun p ↦ h p.1 * H p.2 := by
    funext ⟨u, y⟩
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
  rw [hpt]
  exact MeasureTheory.integral_prod_mul h H

private lemma integral_spacetimeN_cons1_mul {n : ℕ}
    (h : Spacetime4 → ℂ) (H : SpacetimeN (n + 1) → ℂ) :
    (∫ x : SpacetimeN (n + 2),
        h (x 1) * H (Fin.cons (x 0) (fun j ↦ x j.succ.succ))) =
      (∫ v : Spacetime4, h v) * (∫ y : SpacetimeN (n + 1), H y) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) ↦ Spacetime4) 1
  rw [← (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 2) ↦ Spacetime4) 1).symm.integral_comp'
    (fun x : SpacetimeN (n + 2) ↦ h (x 1) * H (Fin.cons (x 0) (fun j ↦ x j.succ.succ)))]
  have hpt : (fun p : Spacetime4 × SpacetimeN (n + 1) ↦
      h (e.symm p 1) * H (Fin.cons (e.symm p 0) (fun j ↦ e.symm p j.succ.succ))) =
      fun p ↦ h p.1 * H p.2 := by
    funext ⟨v, y⟩
    have hcons : y = Fin.cons (y 0) (fun j : Fin n ↦ y j.succ) := by
      funext i; refine Fin.cases rfl (fun _ ↦ rfl) i
    have hesymm : (e.symm (v, y) : SpacetimeN (n + 2)) =
        Fin.cons (y 0) (Fin.cons v (fun j : Fin n ↦ y j.succ)) :=
      calc (e.symm (v, y) : SpacetimeN (n + 2))
          = @Fin.insertNth (n + 1) (fun _ ↦ Spacetime4) (0 : Fin (n + 1)).succ v
              (Fin.cons (y 0) (fun j : Fin n ↦ y j.succ)) := by
            change @Fin.insertNth (n + 1) (fun _ ↦ Spacetime4) (0 : Fin (n + 1)).succ v y = _
            rw [← hcons]
        _ = Fin.cons (y 0) (Fin.cons v (fun j : Fin n ↦ y j.succ)) := by
            rw [Fin.insertNth_succ_cons, Fin.insertNth_zero']
    rw [hesymm]
    have h1 : (Fin.cons (y 0) (Fin.cons v (fun j : Fin n ↦ y j.succ)) : SpacetimeN (n + 2)) 1 =
        v := by
      change (Fin.cons (y 0) (Fin.cons v (fun j : Fin n ↦ y j.succ)) : SpacetimeN (n + 2))
          (0 : Fin (n + 1)).succ = v
      simp
    simp only [h1, Fin.cons_zero, Fin.cons_succ, ← hcons]
  rw [hpt]
  exact MeasureTheory.integral_prod_mul h H

/-- **`MCUV4c` (`lattice_shortDistance_ope_of_siteCorr_ope_kernel`):**
    Integrates discrete `latticeMixedSiteCorr` short-distance OPE factorization on
    `offDiagShell4D (n + 2) (euclidNorm4 z / 2) ∩ ballN (n + 2) (N_lat m * a_lat m / 4)` against
    packet-localized `F_ab`, `F_spec`, and `F_center` (`4 * ρ ≤ |z| ≤ min r_base (δ_spec / 2)`,
    `ρ ≤ |z| ^ (⌈max(0, K - 5)⌉ + 9)`), discharging `hOPE_lat_sc` of `MCLU4b` and transferring
    the Wilson OPE remainder bound to `S_mix` on `(G, L)`. -/
theorem lattice_shortDistance_ope_of_siteCorr_ope_kernel
    {E_ope : OPERemainderExponent4D}
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (a_lat β_G β_sc : ℕ → ℝ)
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    (φ_G : FullChannelIdx4D → ∀ m : ℕ,
      Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (φ_sc : FullChannelIdx4D → ∀ m : ℕ,
      Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G_sc) → ℝ)
    (S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hLat_mix : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        latticeMixedSchwinger L.carrier.wilsonPlaq (β_G m) (cube4 (N_lat m)) (a_lat m) n
          (fun i ↦ φ_G (αs i) m) F_s.1) atTop (𝓝 (S_mix n αs F_s)))
    (hmixed_schwinger_diff : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D)
      (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        latticeMixedSchwinger L.carrier.wilsonPlaq (β_G m) (cube4 (N_lat m)) (a_lat m) n
            (fun i ↦ φ_G (αs i) m) F_s.1 -
          latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 (N_lat m)) (a_lat m) n
            (fun i ↦ φ_sc (αs i) m) F_s.1) atTop (𝓝 0))
    (r_base : ℝ)
    (opeBasis : CurvatureChannelTag4D → CurvatureChannelTag4D → (K : ℕ) → Fin K → FullChannelIdx4D)
    (cid_G : CurvatureChannelTag4D → CurvatureChannelTag4D → Spacetime4 → ℂ)
    (wilsonC : CurvatureChannelTag4D → CurvatureChannelTag4D → (K : ℕ) → Fin K → Spacetime4 → ℂ)
    (C_ope : CurvatureChannelTag4D → CurvatureChannelTag4D → ℕ → (n : ℕ) →
      (Fin n → FullChannelIdx4D) → Spacetime4 → ℝ → ℝ)
    (hsite_ope_sc :
      ∀ (a b : CurvatureChannelTag4D) (K n : ℕ) (γs : Fin n → FullChannelIdx4D)
        (x₀ z : Spacetime4) (δ_spec ρ R_pkt : ℝ),
        0 < δ_spec → 0 < R_pkt →
        0 < euclidNorm4 z → euclidNorm4 z ≤ min r_base (δ_spec / 2) →
        0 < ρ → 4 * ρ ≤ euclidNorm4 z →
        ρ ≤ (euclidNorm4 z) ^ (Nat.ceil (max 0 (E_ope.M K)) + 9) →
        ∃ ε_ope : ℕ → ℝ, Tendsto ε_ope atTop (𝓝 0) ∧ ∀ᶠ m_idx : ℕ in atTop,
          ∀ x : SpacetimeN (n + 2),
            x ∈ offDiagShell4D (n + 2) (euclidNorm4 z / 2) →
            x ∈ ballN (n + 2) R_pkt →
            x ∈ ballN (n + 2) ((N_lat m_idx : ℝ) * a_lat m_idx / 4) →
            euclidNormSq4 (x 0 - (x₀ + (1 / 2 : ℝ) • z)) ≤ ρ ^ 2 →
            euclidNormSq4 (x 1 - (x₀ - (1 / 2 : ℝ) • z)) ≤ ρ ^ 2 →
            (∀ j : Fin n, δ_spec ^ 2 ≤ euclidNormSq4 (x j.succ.succ - x₀)) →
            (∀ i j : Fin n, i ≠ j →
              δ_spec ^ 2 ≤ euclidNormSq4 (x i.succ.succ - x j.succ.succ)) →
            ‖((latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m_idx) (cube4 (N_lat m_idx))
                  (a_lat m_idx) (n + 2)
                  (fun i ↦ φ_sc ((Fin.cons (embedTag4D a)
                    (Fin.cons (embedTag4D b) γs) : Fin (n + 2) → FullChannelIdx4D) i) m_idx)
                  x : ℝ) : ℂ) -
              (cid_G a b z *
                  ((latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m_idx) (cube4 (N_lat m_idx))
                    (a_lat m_idx) n (fun j ↦ φ_sc (γs j) m_idx)
                    (fun j ↦ x j.succ.succ) : ℝ) : ℂ) +
                ∑ k_idx : Fin K, wilsonC a b K k_idx z *
                  ((latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m_idx) (cube4 (N_lat m_idx))
                    (a_lat m_idx) (n + 1)
                    (fun i ↦ φ_sc ((Fin.cons (opeBasis a b K k_idx) γs :
                      Fin (n + 1) → FullChannelIdx4D) i) m_idx)
                    (Fin.cons (x 0 - (1 / 2 : ℝ) • z)
                      (fun j ↦ x j.succ.succ)) : ℝ) : ℂ))‖ ≤
              max 0 (C_ope a b K n γs x₀ δ_spec) * (euclidNorm4 z) ^ (E_ope.M K) +
                |ε_ope m_idx|) :
    let remConst : CurvatureChannelTag4D → CurvatureChannelTag4D → ℕ → (n : ℕ) →
        (Fin n → FullChannelIdx4D) → Spacetime4 → ℝ → (Fin n → SchwartzMap Spacetime4 ℂ) → ℝ :=
      fun a b K n γs x₀ δ_spec g ↦
        max 0 (C_ope a b K n γs x₀ δ_spec) *
          ∏ j : Fin n, ∫ y : Spacetime4, ‖g j y‖
    ∀ (a b : CurvatureChannelTag4D) (K n : ℕ) (γs : Fin n → FullChannelIdx4D)
      (x₀ z : Spacetime4) (δ_spec ρ : ℝ)
      (f_left f_right : SchwartzMap Spacetime4 ℂ)
      (g : Fin n → SchwartzMap Spacetime4 ℂ)
      (F_ab : OffDiagSchwartzSubmodule (n + 2))
      (F_spec : OffDiagSchwartzSubmodule n)
      (F_center : OffDiagSchwartzSubmodule (n + 1)),
      0 < δ_spec →
      0 < euclidNorm4 z → euclidNorm4 z ≤ min r_base (δ_spec / 2) →
      0 < ρ → 4 * ρ ≤ euclidNorm4 z →
      ρ ≤ (euclidNorm4 z) ^ (Nat.ceil (max 0 (E_ope.M K)) + 9) →
      (∀ u : Spacetime4, f_left u ≠ 0 →
        euclidNormSq4 (u - (x₀ + (1 / 2 : ℝ) • z)) ≤ ρ ^ 2) →
      (∀ v : Spacetime4, f_right v ≠ 0 →
        euclidNormSq4 (v - (x₀ - (1 / 2 : ℝ) • z)) ≤ ρ ^ 2) →
      (∀ (j : Fin n) (y : Spacetime4), g j y ≠ 0 → δ_spec ^ 2 ≤ euclidNormSq4 (y - x₀)) →
      (∀ (i j : Fin n), i ≠ j → ∀ y₁ y₂ : Spacetime4,
        g i y₁ ≠ 0 → g j y₂ ≠ 0 → δ_spec ^ 2 ≤ euclidNormSq4 (y₁ - y₂)) →
      (∀ x : SpacetimeN (n + 2),
        F_ab.1 x = f_left (x 0) * f_right (x 1) * ∏ j : Fin n, g j (x j.succ.succ)) →
      (∀ y : SpacetimeN n, F_spec.1 y = ∏ j : Fin n, g j (y j)) →
      (∀ y : SpacetimeN (n + 1),
        F_center.1 y = f_left (y 0 + (1 / 2 : ℝ) • z) * ∏ j : Fin n, g j (y j.succ)) →
      ‖S_mix (n + 2) (Fin.cons (embedTag4D a) (Fin.cons (embedTag4D b) γs)) F_ab -
        (cid_G a b z * (∫ u : Spacetime4, f_left u) * (∫ v : Spacetime4, f_right v) *
            S_mix n γs F_spec +
          ∑ k_idx : Fin K, wilsonC a b K k_idx z * (∫ v : Spacetime4, f_right v) *
            S_mix (n + 1) (Fin.cons (opeBasis a b K k_idx) γs) F_center)‖ ≤
        remConst a b K n γs x₀ δ_spec g *
          ((∫ u : Spacetime4, ‖f_left u‖) * (∫ v : Spacetime4, ‖f_right v‖)) *
            (euclidNorm4 z) ^ (E_ope.M K) := by
  intro remConst
  have hshell_helper : ∀ (n : ℕ) (x₀ z : Spacetime4) (δ_spec ρ : ℝ)
      (f_left f_right : SchwartzMap Spacetime4 ℂ)
      (g : Fin n → SchwartzMap Spacetime4 ℂ)
      (F_ab : SchwartzMap (SpacetimeN (n + 2)) ℂ),
      0 < δ_spec → 0 < euclidNorm4 z → euclidNorm4 z ≤ δ_spec / 2 →
      0 < ρ → 4 * ρ ≤ euclidNorm4 z →
      (∀ u : Spacetime4, f_left u ≠ 0 →
        euclidNormSq4 (u - (x₀ + (1 / 2 : ℝ) • z)) ≤ ρ ^ 2) →
      (∀ v : Spacetime4, f_right v ≠ 0 →
        euclidNormSq4 (v - (x₀ - (1 / 2 : ℝ) • z)) ≤ ρ ^ 2) →
      (∀ (j : Fin n) (y : Spacetime4), g j y ≠ 0 → δ_spec ^ 2 ≤ euclidNormSq4 (y - x₀)) →
      (∀ (i j : Fin n), i ≠ j → ∀ y₁ y₂ : Spacetime4,
        g i y₁ ≠ 0 → g j y₂ ≠ 0 → δ_spec ^ 2 ≤ euclidNormSq4 (y₁ - y₂)) →
      (∀ x : SpacetimeN (n + 2),
        F_ab x = f_left (x 0) * f_right (x 1) * ∏ j : Fin n, g j (x j.succ.succ)) →
      ∀ x : SpacetimeN (n + 2), F_ab x ≠ 0 →
        x ∈ offDiagShell4D (n + 2) (euclidNorm4 z / 2) := by
    exact (continuum_wilson_ope_from_cover_and_lattice_ope (E_ope := E_ope)
      F_sc L N_lat a_lat β_G β_sc
      φ_G φ_sc S_mix hLat_mix hmixed_schwinger_diff 0 opeBasis
      (fun _ _ _ ↦ 0) (fun _ _ _ _ _ ↦ 0) (fun _ _ _ _ _ _ _ _ ↦ 0)
      (fun _ _ _ _ _ _ z _ _ _ _ _ _ _ _ _ hz0 hz_le ↦
        (not_lt_of_ge (hz_le.trans (min_le_left 0 _)) hz0).elim)).1
  refine (continuum_wilson_ope_from_cover_and_lattice_ope (E_ope := E_ope)
    F_sc L N_lat a_lat β_G β_sc
    φ_G φ_sc S_mix hLat_mix hmixed_schwinger_diff r_base opeBasis cid_G wilsonC remConst ?_).2.2
  intro a b K n γs x₀ z δ_spec ρ f_left f_right g F_ab F_spec F_center
    hδ_pos hz_pos hz_le hρ_pos h4ρ hρ_pow hfl hfr hg_ctr hg_sep hFab hFsp hFctr
  obtain ⟨δ_pkt, R_pkt, _hδ_pkt, hR_pkt, hsep_pkt⟩ := F_ab.2
  obtain ⟨ε_ope, hε_zero, hev_ope⟩ := hsite_ope_sc a b K n γs x₀ z δ_spec ρ R_pkt
    hδ_pos hR_pkt hz_pos hz_le hρ_pos h4ρ hρ_pow
  have hnorm_Fab : (∫ x : SpacetimeN (n + 2), ‖F_ab.1 x‖) =
      ((∫ u : Spacetime4, ‖f_left u‖) * (∫ v : Spacetime4, ‖f_right v‖)) *
        ∏ j : Fin n, ∫ y : Spacetime4, ‖g j y‖ := by
    have hpt_n : (fun x : SpacetimeN (n + 2) ↦ ‖F_ab.1 x‖) =
        fun x ↦ ‖f_left (x 0)‖ *
          (‖f_right (x 1)‖ * ∏ j : Fin n, ‖g j (x j.succ.succ)‖) := by
      funext x
      rw [hFab x, norm_mul, norm_mul, norm_prod, mul_assoc]
    have hc1 : (∫ x : SpacetimeN (n + 2),
          ‖f_left (x 0)‖ * (‖f_right (x 1)‖ * ∏ j : Fin n, ‖g j (x j.succ.succ)‖)) =
        (∫ u : Spacetime4, ‖f_left u‖) *
          (∫ y : SpacetimeN (n + 1), ‖f_right (y 0)‖ * ∏ j : Fin n, ‖g j (y j.succ)‖) :=
      integral_spacetimeN_cons0_mul_real (m := n + 1) (fun u ↦ ‖f_left u‖)
        (fun y : SpacetimeN (n + 1) ↦ ‖f_right (y 0)‖ * ∏ j : Fin n, ‖g j (y j.succ)‖)
    have hc2 : (∫ y : SpacetimeN (n + 1),
          ‖f_right (y 0)‖ * ∏ j : Fin n, ‖g j (y j.succ)‖) =
        (∫ v : Spacetime4, ‖f_right v‖) *
          (∫ w : SpacetimeN n, ∏ j : Fin n, ‖g j (w j)‖) :=
      integral_spacetimeN_cons0_mul_real (m := n) (fun v ↦ ‖f_right v‖)
        (fun w : SpacetimeN n ↦ ∏ j : Fin n, ‖g j (w j)‖)
    rw [hpt_n, hc1, hc2,
      MeasureTheory.integral_fintype_prod_volume_eq_prod
        (f := fun (j : Fin n) (y : Spacetime4) ↦ ‖g j y‖),
      mul_assoc]
  let L_ab : ℝ := ∫ x : SpacetimeN (n + 2), ‖F_ab.1 x‖
  have he_lim : Tendsto (fun m_idx : ℕ ↦ |ε_ope m_idx| * L_ab) atTop (𝓝 0) := by
    simpa using (hε_zero.abs).mul_const L_ab
  refine ⟨fun m_idx ↦ |ε_ope m_idx| * L_ab, he_lim, ?_⟩
  have hev_IR : ∀ᶠ m_idx : ℕ in atTop, 4 * R_pkt ≤ (N_lat m_idx : ℝ) * a_lat m_idx :=
    hIR.eventually (eventually_ge_atTop (4 * R_pkt))
  filter_upwards [hev_ope, hev_IR] with m_idx hm_ope hm_IR
  let α_ab : Fin (n + 2) → FullChannelIdx4D :=
    Fin.cons (embedTag4D a) (Fin.cons (embedTag4D b) γs)
  let α_ctr : Fin K → Fin (n + 1) → FullChannelIdx4D := fun k_idx ↦
    Fin.cons (opeBasis a b K k_idx) γs
  let K_ab : SpacetimeN (n + 2) → ℂ := fun x ↦
    ((latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m_idx) (cube4 (N_lat m_idx))
      (a_lat m_idx) (n + 2) (fun i ↦ φ_sc (α_ab i) m_idx) x : ℝ) : ℂ)
  let K_sp : SpacetimeN n → ℂ := fun w ↦
    ((latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m_idx) (cube4 (N_lat m_idx))
      (a_lat m_idx) n (fun j ↦ φ_sc (γs j) m_idx) w : ℝ) : ℂ)
  let K_ctr : Fin K → SpacetimeN (n + 1) → ℂ := fun k_idx y ↦
    ((latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m_idx) (cube4 (N_lat m_idx))
      (a_lat m_idx) (n + 1) (fun i ↦ φ_sc (α_ctr k_idx i) m_idx) y : ℝ) : ℂ)
  have hid_int : cid_G a b z * (∫ u : Spacetime4, f_left u) * (∫ v : Spacetime4, f_right v) *
        latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m_idx) (cube4 (N_lat m_idx))
          (a_lat m_idx) n (fun j ↦ φ_sc (γs j) m_idx) F_spec.1 =
      ∫ x : SpacetimeN (n + 2), F_ab.1 x * (cid_G a b z * K_sp (fun j ↦ x j.succ.succ)) := by
    have hsp_eq : latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m_idx) (cube4 (N_lat m_idx))
          (a_lat m_idx) n (fun j ↦ φ_sc (γs j) m_idx) F_spec.1 =
        ∫ w : SpacetimeN n, (∏ j : Fin n, g j (w j)) * K_sp w := by
      rw [latticeMixedSchwinger_apply_siteCorr]
      refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
      dsimp only [K_sp]
      rw [hFsp w]
    have hpt_id : (fun x : SpacetimeN (n + 2) ↦
          F_ab.1 x * (cid_G a b z * K_sp (fun j ↦ x j.succ.succ))) =
        fun x ↦ cid_G a b z *
          (f_left (x 0) * (f_right (x 1) *
            ((∏ j : Fin n, g j (x j.succ.succ)) * K_sp (fun j ↦ x j.succ.succ)))) := by
      funext x; rw [hFab x]; ring
    have hc1 : (∫ x : SpacetimeN (n + 2),
          f_left (x 0) * (f_right (x 1) *
            ((∏ j : Fin n, g j (x j.succ.succ)) * K_sp (fun j ↦ x j.succ.succ)))) =
        (∫ u : Spacetime4, f_left u) *
          (∫ y : SpacetimeN (n + 1),
            f_right (y 0) * ((∏ j : Fin n, g j (y j.succ)) * K_sp (fun j ↦ y j.succ))) :=
      integral_spacetimeN_cons0_mul (m := n + 1) f_left
        (fun y : SpacetimeN (n + 1) ↦
          f_right (y 0) * ((∏ j : Fin n, g j (y j.succ)) * K_sp (fun j ↦ y j.succ)))
    have hc2 : (∫ y : SpacetimeN (n + 1),
          f_right (y 0) * ((∏ j : Fin n, g j (y j.succ)) * K_sp (fun j ↦ y j.succ))) =
        (∫ v : Spacetime4, f_right v) *
          (∫ w : SpacetimeN n, (∏ j : Fin n, g j (w j)) * K_sp w) :=
      integral_spacetimeN_cons0_mul (m := n) f_right
        (fun w : SpacetimeN n ↦ (∏ j : Fin n, g j (w j)) * K_sp w)
    rw [hsp_eq, hpt_id, integral_const_mul, hc1, hc2]
    ring
  have hctr_int : ∀ k_idx : Fin K,
      wilsonC a b K k_idx z * (∫ v : Spacetime4, f_right v) *
        latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m_idx) (cube4 (N_lat m_idx))
          (a_lat m_idx) (n + 1) (fun i ↦ φ_sc (α_ctr k_idx i) m_idx) F_center.1 =
      ∫ x : SpacetimeN (n + 2), F_ab.1 x *
        (wilsonC a b K k_idx z *
          K_ctr k_idx (Fin.cons (x 0 - (1 / 2 : ℝ) • z) (fun j ↦ x j.succ.succ))) := by
    intro k_idx
    let sh : SpacetimeN (n + 1) := Function.update 0 0 ((1 / 2 : ℝ) • z)
    have hshift_y : (∫ y : SpacetimeN (n + 1),
          (f_left (y 0) * ∏ j : Fin n, g j (y j.succ)) *
            K_ctr k_idx (Fin.cons (y 0 - (1 / 2 : ℝ) • z) (fun j ↦ y j.succ))) =
        latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m_idx) (cube4 (N_lat m_idx))
          (a_lat m_idx) (n + 1) (fun i ↦ φ_sc (α_ctr k_idx i) m_idx) F_center.1 := by
      rw [latticeMixedSchwinger_apply_siteCorr,
        ← integral_add_right_eq_self
          (μ := (volume : Measure (SpacetimeN (n + 1))))
          (fun y : SpacetimeN (n + 1) ↦
            (f_left (y 0) * ∏ j : Fin n, g j (y j.succ)) *
              K_ctr k_idx (Fin.cons (y 0 - (1 / 2 : ℝ) • z) (fun j ↦ y j.succ))) sh]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only [K_ctr]
      have hy0 : (y + sh) 0 = y 0 + (1 / 2 : ℝ) • z := by simp [sh]
      have hysucc : ∀ j : Fin n, (y + sh) j.succ = y j.succ := fun j ↦ by
        simp [sh, Fin.succ_ne_zero]
      have hcons_y : Fin.cons ((y + sh) 0 - (1 / 2 : ℝ) • z)
          (fun j : Fin n ↦ (y + sh) j.succ) = y := by
        rw [hy0, add_sub_cancel_right]
        funext i
        refine Fin.cases rfl (fun j ↦ hysucc j) i
      have hFc : f_left ((y + sh) 0) * (∏ j : Fin n, g j ((y + sh) j.succ)) = F_center.1 y := by
        rw [hy0, hFctr y]
        congr 1
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [hysucc j]
      rw [hFc, hcons_y]
    have hpt_c : (fun x : SpacetimeN (n + 2) ↦ F_ab.1 x *
          (wilsonC a b K k_idx z *
            K_ctr k_idx (Fin.cons (x 0 - (1 / 2 : ℝ) • z) (fun j ↦ x j.succ.succ)))) =
        fun x ↦ wilsonC a b K k_idx z *
          (f_right (x 1) *
            ((fun w : SpacetimeN (n + 1) ↦
              (f_left (w 0) * ∏ j : Fin n, g j (w j.succ)) *
                K_ctr k_idx (Fin.cons (w 0 - (1 / 2 : ℝ) • z) (fun j ↦ w j.succ)))
              (Fin.cons (x 0) (fun j ↦ x j.succ.succ)))) := by
      funext x
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [hFab x]
      ring
    have hc1 : (∫ x : SpacetimeN (n + 2),
          f_right (x 1) *
            ((fun w : SpacetimeN (n + 1) ↦
              (f_left (w 0) * ∏ j : Fin n, g j (w j.succ)) *
                K_ctr k_idx (Fin.cons (w 0 - (1 / 2 : ℝ) • z) (fun j ↦ w j.succ)))
              (Fin.cons (x 0) (fun j ↦ x j.succ.succ)))) =
        (∫ v : Spacetime4, f_right v) *
          (∫ y : SpacetimeN (n + 1),
            (f_left (y 0) * ∏ j : Fin n, g j (y j.succ)) *
              K_ctr k_idx (Fin.cons (y 0 - (1 / 2 : ℝ) • z) (fun j ↦ y j.succ))) :=
      integral_spacetimeN_cons1_mul (n := n) f_right
        (fun w : SpacetimeN (n + 1) ↦
          (f_left (w 0) * ∏ j : Fin n, g j (w j.succ)) *
            K_ctr k_idx (Fin.cons (w 0 - (1 / 2 : ℝ) • z) (fun j ↦ w j.succ)))
    rw [hpt_c, integral_const_mul, hc1, hshift_y]
    ring
  have hint_id : Integrable (fun x : SpacetimeN (n + 2) ↦
      F_ab.1 x * (cid_G a b z * K_sp (fun j ↦ x j.succ.succ))) volume := by
    have hm_sp : AEStronglyMeasurable (fun x : SpacetimeN (n + 2) ↦
        cid_G a b z * K_sp (fun j ↦ x j.succ.succ)) volume := by
      have hm_proj : Measurable (fun x : SpacetimeN (n + 2) ↦ (fun j : Fin n ↦ x j.succ.succ)) :=
        measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.succ.succ
      exact ((Complex.measurable_ofReal.comp
        (measurable_latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m_idx) (cube4 (N_lat m_idx))
          (a_lat m_idx) n (fun j ↦ φ_sc (γs j) m_idx))).comp hm_proj
        |>.const_mul (cid_G a b z)).aestronglyMeasurable
    refine (F_ab.1.integrable.bdd_mul
      (c := ‖cid_G a b z‖ *
        latticeMixedSiteCorrBound F_sc.wilsonPlaq (β_sc m_idx) (cube4 (N_lat m_idx)) n
          (fun j ↦ φ_sc (γs j) m_idx)) hm_sp
      (Eventually.of_forall fun x ↦ ?_)).congr (Eventually.of_forall fun x ↦ mul_comm _ _)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      (abs_latticeMixedSiteCorr_le F_sc.wilsonPlaq (β_sc m_idx) (cube4 (N_lat m_idx))
        (a_lat m_idx) n (fun j ↦ φ_sc (γs j) m_idx) _) (norm_nonneg _)
  have hint_ctr : ∀ k_idx : Fin K, Integrable (fun x : SpacetimeN (n + 2) ↦
      F_ab.1 x * (wilsonC a b K k_idx z *
        K_ctr k_idx (Fin.cons (x 0 - (1 / 2 : ℝ) • z) (fun j ↦ x j.succ.succ)))) volume := by
    intro k_idx
    have hm_map : Measurable (fun x : SpacetimeN (n + 2) ↦
        (Fin.cons (x 0 - (1 / 2 : ℝ) • z) (fun j ↦ x j.succ.succ) : SpacetimeN (n + 1))) := by
      refine (continuous_pi fun i : Fin (n + 1) ↦ ?_).measurable
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · exact (continuous_apply (0 : Fin (n + 2))).sub continuous_const
      · exact continuous_apply j.succ.succ
    have hm_c : AEStronglyMeasurable (fun x : SpacetimeN (n + 2) ↦
        wilsonC a b K k_idx z *
          K_ctr k_idx (Fin.cons (x 0 - (1 / 2 : ℝ) • z) (fun j ↦ x j.succ.succ))) volume :=
      ((Complex.measurable_ofReal.comp
        (measurable_latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m_idx) (cube4 (N_lat m_idx))
          (a_lat m_idx) (n + 1) (fun i ↦ φ_sc (α_ctr k_idx i) m_idx))).comp hm_map
        |>.const_mul (wilsonC a b K k_idx z)).aestronglyMeasurable
    refine (F_ab.1.integrable.bdd_mul
      (c := ‖wilsonC a b K k_idx z‖ *
        latticeMixedSiteCorrBound F_sc.wilsonPlaq (β_sc m_idx) (cube4 (N_lat m_idx)) (n + 1)
          (fun i ↦ φ_sc (α_ctr k_idx i) m_idx)) hm_c
      (Eventually.of_forall fun x ↦ ?_)).congr (Eventually.of_forall fun x ↦ mul_comm _ _)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      (abs_latticeMixedSiteCorr_le F_sc.wilsonPlaq (β_sc m_idx) (cube4 (N_lat m_idx))
        (a_lat m_idx) (n + 1) (fun i ↦ φ_sc (α_ctr k_idx i) m_idx) _) (norm_nonneg _)
  have hint_ab : Integrable (fun x : SpacetimeN (n + 2) ↦ F_ab.1 x * K_ab x) volume := by
    have hm_ab : AEStronglyMeasurable K_ab volume :=
      (memLp_latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m_idx) (cube4 (N_lat m_idx))
        (a_lat m_idx) (n + 2) (fun i ↦ φ_sc (α_ab i) m_idx)).aestronglyMeasurable
    refine (F_ab.1.integrable.bdd_mul
      (c := latticeMixedSiteCorrBound F_sc.wilsonPlaq (β_sc m_idx) (cube4 (N_lat m_idx))
        (n + 2) (fun i ↦ φ_sc (α_ab i) m_idx)) hm_ab
      (Eventually.of_forall fun x ↦ ?_)).congr (Eventually.of_forall fun x ↦ mul_comm _ _)
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_latticeMixedSiteCorr_le F_sc.wilsonPlaq (β_sc m_idx) (cube4 (N_lat m_idx))
      (a_lat m_idx) (n + 2) (fun i ↦ φ_sc (α_ab i) m_idx) x
  have hint_sum : Integrable (fun x : SpacetimeN (n + 2) ↦
      ∑ k_idx : Fin K, F_ab.1 x * (wilsonC a b K k_idx z *
        K_ctr k_idx (Fin.cons (x 0 - (1 / 2 : ℝ) • z) (fun j ↦ x j.succ.succ)))) volume :=
    integrable_finsetSum Finset.univ fun k_idx _ ↦ hint_ctr k_idx
  have hint_rhs : Integrable (fun x : SpacetimeN (n + 2) ↦
      F_ab.1 x * (cid_G a b z * K_sp (fun j ↦ x j.succ.succ)) +
        ∑ k_idx : Fin K, F_ab.1 x * (wilsonC a b K k_idx z *
          K_ctr k_idx (Fin.cons (x 0 - (1 / 2 : ℝ) • z) (fun j ↦ x j.succ.succ)))) volume :=
    hint_id.add hint_sum
  have hLHS_int : latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m_idx) (cube4 (N_lat m_idx))
        (a_lat m_idx) (n + 2) (fun i ↦ φ_sc (α_ab i) m_idx) F_ab.1 -
      (cid_G a b z * (∫ u : Spacetime4, f_left u) * (∫ v : Spacetime4, f_right v) *
          latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m_idx) (cube4 (N_lat m_idx))
            (a_lat m_idx) n (fun j ↦ φ_sc (γs j) m_idx) F_spec.1 +
        ∑ k_idx : Fin K, wilsonC a b K k_idx z * (∫ v : Spacetime4, f_right v) *
          latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m_idx) (cube4 (N_lat m_idx))
            (a_lat m_idx) (n + 1) (fun i ↦ φ_sc (α_ctr k_idx i) m_idx) F_center.1) =
      ∫ x : SpacetimeN (n + 2), F_ab.1 x *
        (K_ab x - (cid_G a b z * K_sp (fun j ↦ x j.succ.succ) +
          ∑ k_idx : Fin K, wilsonC a b K k_idx z *
            K_ctr k_idx (Fin.cons (x 0 - (1 / 2 : ℝ) • z) (fun j ↦ x j.succ.succ)))) :=
    calc latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m_idx) (cube4 (N_lat m_idx))
            (a_lat m_idx) (n + 2) (fun i ↦ φ_sc (α_ab i) m_idx) F_ab.1 -
          (cid_G a b z * (∫ u : Spacetime4, f_left u) * (∫ v : Spacetime4, f_right v) *
              latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m_idx) (cube4 (N_lat m_idx))
                (a_lat m_idx) n (fun j ↦ φ_sc (γs j) m_idx) F_spec.1 +
            ∑ k_idx : Fin K, wilsonC a b K k_idx z * (∫ v : Spacetime4, f_right v) *
              latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m_idx) (cube4 (N_lat m_idx))
                (a_lat m_idx) (n + 1) (fun i ↦ φ_sc (α_ctr k_idx i) m_idx) F_center.1)
        = (∫ x : SpacetimeN (n + 2), F_ab.1 x * K_ab x) -
            ((∫ x : SpacetimeN (n + 2),
                F_ab.1 x * (cid_G a b z * K_sp (fun j ↦ x j.succ.succ))) +
              ∑ k_idx : Fin K, ∫ x : SpacetimeN (n + 2),
                F_ab.1 x * (wilsonC a b K k_idx z *
                  K_ctr k_idx (Fin.cons (x 0 - (1 / 2 : ℝ) • z) (fun j ↦ x j.succ.succ)))) := by
            rw [latticeMixedSchwinger_apply_siteCorr, hid_int]
            simp_rw [hctr_int]
            rfl
      _ = (∫ x : SpacetimeN (n + 2), F_ab.1 x * K_ab x) -
            ∫ x : SpacetimeN (n + 2),
              (F_ab.1 x * (cid_G a b z * K_sp (fun j ↦ x j.succ.succ)) +
                ∑ k_idx : Fin K, F_ab.1 x * (wilsonC a b K k_idx z *
                  K_ctr k_idx (Fin.cons (x 0 - (1 / 2 : ℝ) • z) (fun j ↦ x j.succ.succ)))) := by
            rw [← integral_finsetSum Finset.univ fun k_idx _ ↦ hint_ctr k_idx,
              ← integral_add hint_id hint_sum]
      _ = ∫ x : SpacetimeN (n + 2),
            (F_ab.1 x * K_ab x -
              (F_ab.1 x * (cid_G a b z * K_sp (fun j ↦ x j.succ.succ)) +
                ∑ k_idx : Fin K, F_ab.1 x * (wilsonC a b K k_idx z *
                  K_ctr k_idx (Fin.cons (x 0 - (1 / 2 : ℝ) • z) (fun j ↦ x j.succ.succ))))) :=
            (integral_sub hint_ab hint_rhs).symm
      _ = ∫ x : SpacetimeN (n + 2), F_ab.1 x *
            (K_ab x - (cid_G a b z * K_sp (fun j ↦ x j.succ.succ) +
              ∑ k_idx : Fin K, wilsonC a b K k_idx z *
                K_ctr k_idx (Fin.cons (x 0 - (1 / 2 : ℝ) • z) (fun j ↦ x j.succ.succ)))) := by
            refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
            dsimp only
            rw [← Finset.mul_sum]
            ring
  rw [hLHS_int]
  let B_ker : ℝ := max 0 (C_ope a b K n γs x₀ δ_spec) * (euclidNorm4 z) ^ (E_ope.M K) +
    |ε_ope m_idx|
  have hpt_bd : ∀ x : SpacetimeN (n + 2),
      ‖F_ab.1 x * (K_ab x - (cid_G a b z * K_sp (fun j ↦ x j.succ.succ) +
        ∑ k_idx : Fin K, wilsonC a b K k_idx z *
          K_ctr k_idx (Fin.cons (x 0 - (1 / 2 : ℝ) • z) (fun j ↦ x j.succ.succ))))‖ ≤
        B_ker * ‖F_ab.1 x‖ := by
    intro x
    by_cases hx0 : F_ab.1 x = 0
    · simp [hx0]
    · have hx_sh : x ∈ offDiagShell4D (n + 2) (euclidNorm4 z / 2) :=
        hshell_helper n x₀ z δ_spec ρ f_left f_right g F_ab.1
          hδ_pos hz_pos (hz_le.trans (min_le_right _ _)) hρ_pos h4ρ
          hfl hfr hg_ctr hg_sep hFab x hx0
      have hx_pkt : x ∈ ballN (n + 2) R_pkt := (hsep_pkt x hx0).1
      have hx_qball : x ∈ ballN (n + 2) ((N_lat m_idx : ℝ) * a_lat m_idx / 4) := fun i ↦
        (hx_pkt i).trans (pow_le_pow_left₀ hR_pkt.le (by linarith) 2)
      have hx_prod := hx0
      rw [hFab x] at hx_prod
      have hfl_ne : f_left (x 0) ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hx_prod)
      have hfr_ne : f_right (x 1) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hx_prod)
      have hp_ne : (∏ j : Fin n, g j (x j.succ.succ)) ≠ 0 := right_ne_zero_of_mul hx_prod
      have hg_ne : ∀ j : Fin n, g j (x j.succ.succ) ≠ 0 := fun j h0 ↦
        hp_ne (Finset.prod_eq_zero (Finset.mem_univ j) h0)
      have hker := hm_ope x hx_sh hx_pkt hx_qball (hfl _ hfl_ne) (hfr _ hfr_ne)
        (fun j ↦ hg_ctr j _ (hg_ne j))
        (fun i j hij ↦ hg_sep i j hij _ _ (hg_ne i) (hg_ne j))
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right hker (norm_nonneg _)
  have hdom : Integrable (fun x : SpacetimeN (n + 2) ↦ B_ker * ‖F_ab.1 x‖) volume :=
    F_ab.1.integrable.norm.const_mul B_ker
  calc ‖∫ x : SpacetimeN (n + 2), F_ab.1 x *
          (K_ab x - (cid_G a b z * K_sp (fun j ↦ x j.succ.succ) +
            ∑ k_idx : Fin K, wilsonC a b K k_idx z *
              K_ctr k_idx (Fin.cons (x 0 - (1 / 2 : ℝ) • z) (fun j ↦ x j.succ.succ))))‖
      ≤ ∫ x : SpacetimeN (n + 2), B_ker * ‖F_ab.1 x‖ :=
        norm_integral_le_of_norm_le hdom (Eventually.of_forall hpt_bd)
    _ = B_ker * L_ab := integral_const_mul B_ker _
    _ = remConst a b K n γs x₀ δ_spec g *
          ((∫ u : Spacetime4, ‖f_left u‖) * (∫ v : Spacetime4, ‖f_right v‖)) *
            (euclidNorm4 z) ^ (E_ope.M K) + |ε_ope m_idx| * L_ab := by
        dsimp only [B_ker, L_ab, remConst]
        rw [hnorm_Fab]
        ring


end
end Aperanton.MultiChannelCurvedUVAndOPEDischarge4D
