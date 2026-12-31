/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.StoppingDomainSmallFieldDuhamelAndShellMGF4D
import Aperanton.RoughSpanGoodEventAll20FamiliesTailAndSDSMHoffB4D

/-!
# Gauge-Covariant Signed Boundary-Action Duhamel FTC, `t <-> 1 - t` Pure-Gauge Frame-Inversion
# Oddness, Gauge-Fixed `3 * beta ^ 2` Remainder, and `§9CR`-Reconciled `hlf_span`-Free `hoffB`
# (`Aperanton.SignedBoundaryActionDuhamelAndGaussCancelHoffB4D`, `SBAG1`--`SBAG4`, Wave 90)

## Reconciliation with `§9BZ.1`--`§9BZ.3` and `§9CR.5`--`§9CR.10`

1. **Why unsigned plaquette sums fail (`§9BZ.2`--`§9BZ.3`):** splitting `SDSD2a` via
   `Finset.abs_sum_le_sum_abs` discards signed harmonic/dipole cancellation across `∂D`, losing
   one
   power of `R` on a ball (`R ^ 3 * beta ^ (-2) * R ^ (-6) = beta ^ (-2) * R ^ (-3)` vs canonical
   `beta ^ (-2) * R ^ (-4)`).
2. **Why raw-`W` sup envelopes fail (`§9CR.5`--`§9CR.7`):** comparing raw exterior `W` against `1`
   inside `patchDomLinks M D u_in W` is **not** gauge-invariant in `W`. Under a gauge-invariant
   outer measure (or even on a flat pure gauge `W = gaugeTransform4D g 1`!), boundary holonomies
   `K_q W := plaquetteHolonomy4D (patchDomLinks M D 1 W) q` carry Haar-distributed gauge frames, so
   `domBdryActionDiff4D s M D 1 W 1 = ∑_{q ∈ ∂D} (s(K_q W) - s 1)` has `O(card(∂D))`
   magnitude and
   raw-`W` sup envelopes (`SDMQ3`) hold only vacuously at large `beta`.
3. **The two exact `§9CR.9`--`§9CR.10` repairs compiled in this module (`0` open hypotheses on all
   identities):**
   - **Exterior Gauge Invariance + Collar Frame Fixing (`SBAG1c`, `SBAG2c`, `SBAG3`):** for every
     gauge-invariant `Phi` and **any** frame `gamma : Site4D (cube4 M) -> G`,
     `domCondExpect G s beta M D Phi (gaugeTransform4D gamma W) = domCondExpect G s beta M D Phi W`
     (`SBAG1c`). Replacing `W` by `W_gf := gaugeTransform4D (gamma_fix m R W) W` (e.g., comb/radial
     tree gauge on the collar around `∂D`) **before** Duhamel interpolation leaves
     `domCondExpect ... W - domCondExpect ... 1` unchanged while killing pure-gauge Haar frames
     (`W = gaugeTransform4D g 1` -> `W_gf = 1` -> `domBdryActionDiff4D = 0` and `3 * beta ^ 2`
     remainder `= 0` identically, `SBAG4`!).
   - **Per-Plaquette Swap Antisymmetry & Pure-Gauge Frame-Inversion Oddness (`SBAG1d`, `SBAG2a`,
     `§9CR.9`):** `plaqBdryDuhamelInt ... W₀ W₁ Phi p = -plaqBdryDuhamelInt ... W₁ W₀ Phi
     p`, and
     simultaneous gauge covariance gives `plaqBdryDuhamelInt ... 1 (gaugeTransform4D gamma 1) Phi p
     = -plaqBdryDuhamelInt ... 1 (gaugeTransform4D gamma⁻¹ 1) Phi p` — exact oddness under
     inversion of a pure-gauge frame!

## What this file does not prove (`Law 51`)
`(UNB)` is not proved; `hoffB` is not proved; `hcold_sc` is not proved; `hmgf_shell`, the
gauge-fixed signed boundary-action covariance bound `hsigned_gf`, `hzero_gf`, `hext_mgf`,
`hcw_shift`, and the four-dimensional continuum Yang--Mills mass gap (`CLAY_STATEMENT_4D`) are not
proved.
-/

set_option autoImplicit false

namespace Aperanton.SignedBoundaryActionDuhamelAndGaussCancelHoffB4D

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.WilsonTimeSymmetries4D Aperanton.ContinuumRungBridge4D
open Aperanton.ContinuumO4Restoration4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.UVCompositeOperatorLocalization4D Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.CarrierSmallBallRate4D (charPlaq_one_dim)
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.FaithfulRescaledCubeField4D
open Aperanton.OffDiagOSDatum (ballN)
open Aperanton.RoughStoppingDomainStrongMarkov4D
open Aperanton.StoppingDomainSmallFieldDuhamelAndShellMGF4D
open Aperanton.RoughSpanGoodEventAll20FamiliesTailAndSDSMHoffB4D

noncomputable section

/-! ## Section 1 (`SBAG1`). Signed FTC, Exterior Gauge Invariance, & Duhamel Gauge Covariance -/

private instance sbag_isProbabilityMeasure_domLinkHaar4D
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (M : ℕ) [NeZero M] (D : Finset (Site4D (cube4 M))) :
    IsProbabilityMeasure (domLinkHaar4D G M D) := by
  unfold domLinkHaar4D; infer_instance

private lemma sbag_integrable_domLinkHaar4D
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (M : ℕ) [NeZero M] (D : Finset (Site4D (cube4 M)))
    (f : (Subtype (domIntLinkPred M D) → G) → ℝ) (hf : Continuous f) :
    Integrable f (domLinkHaar4D G M D) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private def duhamelIntMean
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (M : ℕ) [NeZero M] (D : Finset (Site4D (cube4 M)))
    (W₀ W₁ : Link4D (cube4 M) → G) (t : ℝ)
    (g : (Subtype (domIntLinkPred M D) → G) → ℝ) : ℝ :=
  (∫ u_in : Subtype (domIntLinkPred M D) → G,
      duhamelDomBoltzmann s β M D W₀ W₁ t u_in * g u_in ∂(domLinkHaar4D G M D)) /
    (∫ u_in : Subtype (domIntLinkPred M D) → G,
      duhamelDomBoltzmann s β M D W₀ W₁ t u_in ∂(domLinkHaar4D G M D))

private lemma sbag_continuous_patch_uin {G : Type*} [TopologicalSpace G]
    (M : ℕ) [NeZero M] (D : Finset (Site4D (cube4 M))) (W : Link4D (cube4 M) → G) :
    Continuous (fun u_in : Subtype (domIntLinkPred M D) → G ↦ patchDomLinks M D u_in W) := by
  refine continuous_pi fun e ↦ ?_
  unfold patchDomLinks
  by_cases he : domIntLinkPred M D e
  · simp only [he, ↓reduceDIte]
    exact continuous_apply (⟨e, he⟩ : Subtype (domIntLinkPred M D))
  · simp only [he, ↓reduceDIte]
    exact continuous_const

private lemma sbag_continuous_domBdryActionDiff4D
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {s : G → ℝ} (hs : Continuous s) (M : ℕ) [NeZero M]
    (D : Finset (Site4D (cube4 M))) (W₀ W₁ : Link4D (cube4 M) → G) :
    Continuous (domBdryActionDiff4D s M D W₀ W₁) := by
  unfold domBdryActionDiff4D
  refine continuous_finsetSum _ fun p _ ↦ ?_
  exact (hs.comp ((continuous_plaquetteHolonomy4D G p).comp
      (sbag_continuous_patch_uin M D W₁))).sub
    (hs.comp ((continuous_plaquetteHolonomy4D G p).comp
      (sbag_continuous_patch_uin M D W₀)))

private lemma sbag_duhamelBoltzmann_cont_pos
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (M : ℕ) [NeZero M]
    (D : Finset (Site4D (cube4 M))) (W₀ W₁ : Link4D (cube4 M) → G) (t : ℝ) :
    Continuous (duhamelDomBoltzmann s β M D W₀ W₁ t) ∧
    0 < ∫ u_in, duhamelDomBoltzmann s β M D W₀ W₁ t u_in ∂(domLinkHaar4D G M D) := by
  have : IsProbabilityMeasure (domLinkHaar4D G M D) := by unfold domLinkHaar4D; infer_instance
  have hwt_c : Continuous (duhamelDomBoltzmann s β M D W₀ W₁ t) := by
    unfold duhamelDomBoltzmann
    exact ((continuous_wilsonBoltzmann4D G hs β).comp (sbag_continuous_patch_uin M D W₀)).mul
      (Real.continuous_exp.comp (continuous_const.mul
        (continuous_const.mul (sbag_continuous_domBdryActionDiff4D hs M D W₀ W₁))))
  obtain ⟨u_min, _, hmin⟩ :=
    isCompact_univ.exists_isMinOn Set.univ_nonempty hwt_c.continuousOn
  have hpos : 0 < duhamelDomBoltzmann s β M D W₀ W₁ t u_min := by
    unfold duhamelDomBoltzmann wilsonBoltzmann4D
    exact mul_pos (Real.exp_pos _) (Real.exp_pos _)
  have hle := MeasureTheory.integral_mono
    (MeasureTheory.integrable_const (μ := domLinkHaar4D G M D)
      (duhamelDomBoltzmann s β M D W₀ W₁ t u_min))
    (hwt_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun u ↦ hmin (Set.mem_univ u))
  rw [MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul] at hle
  exact ⟨hwt_c, lt_of_lt_of_le hpos hle⟩

private lemma sbag_duhamelDomCov_finsetSum
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M : ℕ} [NeZero M]
    (D : Finset (Site4D (cube4 M))) (W₀ W₁ : Link4D (cube4 M) → G) (t : ℝ)
    {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ)
    {ι : Type*} (S : Finset ι) (ψ : ι → (Subtype (domIntLinkPred M D) → G) → ℝ)
    (hψ : ∀ i ∈ S, Continuous (ψ i)) :
    duhamelDomCov G s β M D W₀ W₁ t Φ (fun u_in ↦ ∑ i ∈ S, ψ i u_in) =
      ∑ i ∈ S, duhamelDomCov G s β M D W₀ W₁ t Φ (ψ i) := by
  obtain ⟨hw_c, _⟩ := sbag_duhamelBoltzmann_cont_pos G hs β M D W₀ W₁ t
  have hφ_c : Continuous (fun u_in ↦ Φ (patchDomLinks M D u_in W₀)) :=
    hΦ.comp (sbag_continuous_patch_uin M D W₀)
  have hint1 : ∀ i ∈ S, Integrable (fun u_in ↦
      duhamelDomBoltzmann s β M D W₀ W₁ t u_in *
        (Φ (patchDomLinks M D u_in W₀) * ψ i u_in)) (domLinkHaar4D G M D) := fun i hi ↦
    (hw_c.mul (hφ_c.mul (hψ i hi))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint2 : ∀ i ∈ S, Integrable (fun u_in ↦
      duhamelDomBoltzmann s β M D W₀ W₁ t u_in * ψ i u_in) (domLinkHaar4D G M D) :=
        fun i hi ↦
    (hw_c.mul (hψ i hi)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsum1 : (∫ u_in, duhamelDomBoltzmann s β M D W₀ W₁ t u_in *
        (Φ (patchDomLinks M D u_in W₀) * ∑ i ∈ S, ψ i u_in) ∂(domLinkHaar4D G M D)) =
      ∑ i ∈ S, ∫ u_in, duhamelDomBoltzmann s β M D W₀ W₁ t u_in *
        (Φ (patchDomLinks M D u_in W₀) * ψ i u_in) ∂(domLinkHaar4D G M D) := by
    have heq : (fun u_in ↦ duhamelDomBoltzmann s β M D W₀ W₁ t u_in *
          (Φ (patchDomLinks M D u_in W₀) * ∑ i ∈ S, ψ i u_in)) =
        fun u_in ↦ ∑ i ∈ S, duhamelDomBoltzmann s β M D W₀ W₁ t u_in *
          (Φ (patchDomLinks M D u_in W₀) * ψ i u_in) := by
      funext u_in; simp_rw [Finset.mul_sum]
    rw [heq, MeasureTheory.integral_finsetSum S hint1]
  have hsum2 : (∫ u_in, duhamelDomBoltzmann s β M D W₀ W₁ t u_in *
        (∑ i ∈ S, ψ i u_in) ∂(domLinkHaar4D G M D)) =
      ∑ i ∈ S, ∫ u_in, duhamelDomBoltzmann s β M D W₀ W₁ t u_in *
        ψ i u_in ∂(domLinkHaar4D G M D) := by
    have heq : (fun u_in ↦
      duhamelDomBoltzmann s β M D W₀ W₁ t u_in * ∑ i ∈ S, ψ i u_in) =
        fun u_in ↦ ∑ i ∈ S, duhamelDomBoltzmann s β M D W₀ W₁ t u_in * ψ i u_in := by
      funext u_in; simp_rw [Finset.mul_sum]
    rw [heq, MeasureTheory.integral_finsetSum S hint2]
  unfold duhamelDomCov duhamelDomExpect
  rw [hsum1, hsum2, Finset.sum_div, Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]

private lemma sbag_continuous_duhamelDomCov
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M : ℕ} [NeZero M]
    (D : Finset (Site4D (cube4 M))) (W₀ W₁ : Link4D (cube4 M) → G)
    {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ)
    {ψ : (Subtype (domIntLinkPred M D) → G) → ℝ} (hψ : Continuous ψ) :
    Continuous (fun t : ℝ ↦ duhamelDomCov G s β M D W₀ W₁ t Φ ψ) := by
  have : IsProbabilityMeasure (domLinkHaar4D G M D) := by unfold domLinkHaar4D; infer_instance
  have hwt_joint : Continuous (fun q : ℝ × (Subtype (domIntLinkPred M D) → G) ↦
      duhamelDomBoltzmann s β M D W₀ W₁ q.1 q.2) := by
    unfold duhamelDomBoltzmann
    exact ((continuous_wilsonBoltzmann4D G hs β).comp
      ((sbag_continuous_patch_uin M D W₀).comp continuous_snd)).mul
      (Real.continuous_exp.comp (continuous_fst.mul (continuous_const.mul
        ((sbag_continuous_domBdryActionDiff4D hs M D W₀ W₁).comp continuous_snd))))
  have hφ_j : Continuous (fun q : ℝ × (Subtype (domIntLinkPred M D) → G) ↦
      Φ (patchDomLinks M D q.2 W₀)) :=
    (hΦ.comp (sbag_continuous_patch_uin M D W₀)).comp continuous_snd
  have hψ_j : Continuous (fun q : ℝ × (Subtype (domIntLinkPred M D) → G) ↦ ψ q.2) :=
    hψ.comp continuous_snd
  have hZ_c := continuous_parametric_integral_of_continuous (μ := domLinkHaar4D G M D)
    (f := fun (t : ℝ) (u_in : Subtype (domIntLinkPred M D) → G) ↦
      duhamelDomBoltzmann s β M D W₀ W₁ t u_in) hwt_joint isCompact_univ
  simp only [Measure.restrict_univ] at hZ_c
  have hN1_c := continuous_parametric_integral_of_continuous (μ := domLinkHaar4D G M D)
    (f := fun (t : ℝ) (u_in : Subtype (domIntLinkPred M D) → G) ↦
      duhamelDomBoltzmann s β M D W₀ W₁ t u_in *
        (Φ (patchDomLinks M D u_in W₀) * ψ u_in))
    (hwt_joint.mul (hφ_j.mul hψ_j)) isCompact_univ
  simp only [Measure.restrict_univ] at hN1_c
  have hN2_c := continuous_parametric_integral_of_continuous (μ := domLinkHaar4D G M D)
    (f := fun (t : ℝ) (u_in : Subtype (domIntLinkPred M D) → G) ↦
      duhamelDomBoltzmann s β M D W₀ W₁ t u_in * Φ (patchDomLinks M D u_in W₀))
    (hwt_joint.mul hφ_j) isCompact_univ
  simp only [Measure.restrict_univ] at hN2_c
  have hN3_c := continuous_parametric_integral_of_continuous (μ := domLinkHaar4D G M D)
    (f := fun (t : ℝ) (u_in : Subtype (domIntLinkPred M D) → G) ↦
      duhamelDomBoltzmann s β M D W₀ W₁ t u_in * ψ u_in)
    (hwt_joint.mul hψ_j) isCompact_univ
  simp only [Measure.restrict_univ] at hN3_c
  have hZ_ne : ∀ t : ℝ,
      (∫ u_in, duhamelDomBoltzmann s β M D W₀ W₁ t u_in ∂(domLinkHaar4D G M D)) ≠ 0 :=
    fun t ↦ (sbag_duhamelBoltzmann_cont_pos G hs β M D W₀ W₁ t).2.ne'
  unfold duhamelDomCov duhamelDomExpect
  exact (hN1_c.div hZ_c hZ_ne).sub ((hN2_c.div hZ_c hZ_ne).mul (hN3_c.div hZ_c hZ_ne))

/-- **`SBAG1a` (`duhamelDomExpect_ftc_signed_bdryAction`):**
    **Exact Signed Boundary-Action Duhamel FTC (`0` open hypotheses, `0` seam-count factor!):**
    keeps `domBdryActionDiff4D s M D W₀ W₁` **inside** `duhamelDomCov`, preserving `100%` of the
    signed dipole/harmonic cancellation across `domBdryPlaqs M D`. -/
theorem duhamelDomExpect_ftc_signed_bdryAction
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {M : ℕ} [NeZero M] (D : Finset (Site4D (cube4 M)))
    (W₀ W₁ : Link4D (cube4 M) → G)
    {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ)
    (hΦ_int : ∀ u_in : Subtype (domIntLinkPred M D) → G,
      Φ (patchDomLinks M D u_in W₁) = Φ (patchDomLinks M D u_in W₀)) :
    domCondExpect G s β M D Φ W₁ - domCondExpect G s β M D Φ W₀ =
      β * ∫ t in (0 : ℝ)..1,
        duhamelDomCov G s β M D W₀ W₁ t Φ (domBdryActionDiff4D s M D W₀ W₁) := by
  have hftc := (duhamelDomExpect_endpoints_and_ftc hs β D W₀ W₁ hΦ).2.2.2 hΦ_int
  rw [hftc, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  congr 1
  have hsum := sbag_duhamelDomCov_finsetSum hs β D W₀ W₁ t hΦ (domBdryPlaqs M D)
    (fun p u_in ↦ s (plaquetteHolonomy4D (patchDomLinks M D u_in W₁) p) -
      s (plaquetteHolonomy4D (patchDomLinks M D u_in W₀) p))
    (fun p _ ↦ (hs.comp ((continuous_plaquetteHolonomy4D G p).comp
      (sbag_continuous_patch_uin M D W₁))).sub
      (hs.comp ((continuous_plaquetteHolonomy4D G p).comp
        (sbag_continuous_patch_uin M D W₀))))
  exact hsum.symm

/-- **`SBAG1b` (`domCondExpect_sub_coldWall_le_signed_bdryCov`):**
    **Signed Seam-Sum Cold-Wall Bound (`§9BZ.2` S1, `0` `card(domBdryPlaqs)` factor!):**
    a uniform bound `B_signed` on `|duhamelDomCov G s beta M D 1 W t Phi (domBdryActionDiff4D ...)|`
    over `t in [0, 1]` directly yields `|domCondExpect ... W - domCondExpect ... 1| <= |beta| *
    B_signed`. -/
theorem domCondExpect_sub_coldWall_le_signed_bdryCov
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {M : ℕ} [NeZero M] (D : Finset (Site4D (cube4 M)))
    {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ)
    (W : Link4D (cube4 M) → G)
    (hΦ_int : ∀ u_in : Subtype (domIntLinkPred M D) → G,
      Φ (patchDomLinks M D u_in W) = Φ (patchDomLinks M D u_in 1))
    {B_signed : ℝ}
    (hsigned : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |duhamelDomCov G s β M D 1 W t Φ (domBdryActionDiff4D s M D 1 W)| ≤ B_signed) :
    |domCondExpect G s β M D Φ W - domCondExpect G s β M D Φ 1| ≤ |β| * B_signed := by
  rw [duhamelDomExpect_ftc_signed_bdryAction hs β D 1 W hΦ hΦ_int, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg β)
  have hpt : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
      ‖duhamelDomCov G s β M D 1 W t Φ (domBdryActionDiff4D s M D 1 W)‖ ≤ B_signed := by
    intro t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    rw [Real.norm_eq_abs]
    exact hsigned t ⟨ht.1.le, ht.2⟩
  have hn := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [Real.norm_eq_abs] at hn
  have h10 : |(1 : ℝ) - 0| = 1 := by norm_num
  rwa [h10, mul_one] at hn

private def domIntGauge {G : Type*} [Group G] (M : ℕ) [NeZero M]
    (D : Finset (Site4D (cube4 M))) (γ : Site4D (cube4 M) → G)
    (u_in : Subtype (domIntLinkPred M D) → G) : Subtype (domIntLinkPred M D) → G :=
  fun e ↦ γ e.1.1 * u_in e * (γ (shiftSite4D e.1.1 e.1.2))⁻¹

private lemma sbag_patchDomLinks_gaugeTransform4D {G : Type*} [Group G]
    (M : ℕ) [NeZero M] (D : Finset (Site4D (cube4 M))) (γ : Site4D (cube4 M) → G)
    (u_in : Subtype (domIntLinkPred M D) → G) (W : Link4D (cube4 M) → G) :
    patchDomLinks M D (domIntGauge M D γ u_in) (gaugeTransform4D γ W) =
      gaugeTransform4D γ (patchDomLinks M D u_in W) := by
  funext e
  unfold patchDomLinks domIntGauge gaugeTransform4D
  by_cases he : domIntLinkPred M D e <;> simp [he]

private lemma sbag_measurePreserving_domIntGauge
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (M : ℕ) [NeZero M] (D : Finset (Site4D (cube4 M))) (γ : Site4D (cube4 M) → G) :
    MeasurePreserving (domIntGauge M D γ) (domLinkHaar4D G M D) (domLinkHaar4D G M D) := by
  have hcont : Continuous (domIntGauge M D γ) :=
    continuous_pi fun e ↦
      ((continuous_const.mul (continuous_apply e)).mul continuous_const)
  have hmeas := hcont.measurable
  refine ⟨hmeas, ?_⟩
  unfold domLinkHaar4D
  symm
  refine Measure.pi_eq fun t ht ↦ ?_
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi ht)]
  have hpre : (domIntGauge M D γ) ⁻¹' (Set.univ.pi t) =
      Set.univ.pi (fun e : Subtype (domIntLinkPred M D) ↦
        (fun u : G ↦ γ e.1.1 * u * (γ (shiftSite4D e.1.1 e.1.2))⁻¹) ⁻¹' (t e)) := by
    ext u; simp [domIntGauge]
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  exact (measurePreserving_bilateral_mul G (γ e.1.1)
    (γ (shiftSite4D e.1.1 e.1.2))⁻¹).measure_preimage (ht e).nullMeasurableSet

/-- **`SBAG1c` (`domCondExpect_gaugeTransform4D`):**
    **Exact Exterior Gauge Invariance of `domCondExpect` (`§9CR.10(a)`--`(c)`, `0` open
    hypotheses!):**
    for every `γ : Site4D (cube4 M) -> G`, `domCondExpect ... Φ (gaugeTransform4D γ W) =
    domCondExpect ... (Φ ∘ gaugeTransform4D γ) W`; in particular, for gauge-invariant `Φ`,
    `domCondExpect` is **100% invariant** under arbitrary gauge transformations of `W`! -/
theorem domCondExpect_gaugeTransform4D
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (β : ℝ) {M : ℕ} [NeZero M] (D : Finset (Site4D (cube4 M)))
    {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ)
    (γ : Site4D (cube4 M) → G) (W : Link4D (cube4 M) → G) :
    domCondExpect G s β M D Φ (gaugeTransform4D γ W) =
      domCondExpect G s β M D (fun U ↦ Φ (gaugeTransform4D γ U)) W ∧
    ((∀ U, Φ (gaugeTransform4D γ U) = Φ U) →
      domCondExpect G s β M D Φ (gaugeTransform4D γ W) = domCondExpect G s β M D Φ W) := by
  have hmp := sbag_measurePreserving_domIntGauge G M D γ
  have hcov_int : ∀ F : (Subtype (domIntLinkPred M D) → G) → ℝ, Continuous F →
      ∫ u_in, F u_in ∂(domLinkHaar4D G M D) =
        ∫ u_in, F (domIntGauge M D γ u_in) ∂(domLinkHaar4D G M D) := by
    intro F hF
    have h := integral_map (μ := domLinkHaar4D G M D) (φ := domIntGauge M D γ)
      hmp.measurable.aemeasurable (f := F)
      (by rw [hmp.map_eq]; exact hF.aestronglyMeasurable)
    rwa [hmp.map_eq] at h
  have hwc : Continuous (fun u_in : Subtype (domIntLinkPred M D) → G ↦
      wilsonBoltzmann4D s β (patchDomLinks M D u_in (gaugeTransform4D γ W))) :=
    (continuous_wilsonBoltzmann4D G hs β).comp (sbag_continuous_patch_uin M D _)
  have hφc : Continuous (fun u_in : Subtype (domIntLinkPred M D) → G ↦
      Φ (patchDomLinks M D u_in (gaugeTransform4D γ W))) :=
    hΦ.comp (sbag_continuous_patch_uin M D _)
  have hratio : ∀ V (Ψ : (Link4D (cube4 M) → G) → ℝ),
      domCondExpect G s β M D Ψ V =
        (∫ u_in, wilsonBoltzmann4D s β (patchDomLinks M D u_in V) *
            Ψ (patchDomLinks M D u_in V) ∂(domLinkHaar4D G M D)) /
          (∫ u_in, wilsonBoltzmann4D s β (patchDomLinks M D u_in V)
            ∂(domLinkHaar4D G M D)) := fun _ _ ↦ rfl
  have hmain : domCondExpect G s β M D Φ (gaugeTransform4D γ W) =
      domCondExpect G s β M D (fun U ↦ Φ (gaugeTransform4D γ U)) W := by
    rw [hratio, hratio,
      hcov_int (fun u_in ↦
        wilsonBoltzmann4D s β (patchDomLinks M D u_in (gaugeTransform4D γ W)) *
        Φ (patchDomLinks M D u_in (gaugeTransform4D γ W))) (hwc.mul hφc),
      hcov_int (fun u_in ↦
        wilsonBoltzmann4D s β (patchDomLinks M D u_in (gaugeTransform4D γ W)))
        hwc]
    congr 1
    · refine integral_congr_ae (Eventually.of_forall fun u_in ↦ ?_)
      dsimp only
      rw [sbag_patchDomLinks_gaugeTransform4D M D γ u_in W,
        wilsonBoltzmann4D_gauge_invariant s hs_conj β γ]
    · refine integral_congr_ae (Eventually.of_forall fun u_in ↦ ?_)
      dsimp only
      rw [sbag_patchDomLinks_gaugeTransform4D M D γ u_in W,
        wilsonBoltzmann4D_gauge_invariant s hs_conj β γ]
  refine ⟨hmain, fun hinv ↦ ?_⟩
  rw [hmain]
  have heq : (fun U ↦ Φ (gaugeTransform4D γ U)) = Φ := funext hinv
  rw [heq]

/-- **`SBAG1d` (`duhamelDomCov_gaugeTransform4D`):**
    **Simultaneous Gauge Covariance of `duhamelDomCov` (`§9CR.9`, `0` open hypotheses!):**
    for every `γ : Site4D (cube4 M) -> G`, gauge-invariant `Φ`, and gauge-invariant `ψ`
    (`∀ u_in, ψ_gf (domIntGauge M D γ u_in) = ψ u_in`), `duhamelDomCov` at
    `(gaugeTransform4D γ W₀, gaugeTransform4D γ W₁)` equals `duhamelDomCov` at `(W₀,
    W₁)`. -/
theorem duhamelDomCov_gaugeTransform4D
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (β : ℝ) {M : ℕ} [NeZero M] (D : Finset (Site4D (cube4 M)))
    (W₀ W₁ : Link4D (cube4 M) → G) (t : ℝ)
    {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ)
    {γ : Site4D (cube4 M) → G}
    (hΦ_gi : ∀ U, Φ (gaugeTransform4D γ U) = Φ U)
    {ψ ψ_gf : (Subtype (domIntLinkPred M D) → G) → ℝ}
    (hψ_gf : Continuous ψ_gf)
    (hψ_rel : ∀ u_in, ψ_gf (domIntGauge M D γ u_in) = ψ u_in) :
    duhamelDomCov G s β M D (gaugeTransform4D γ W₀) (gaugeTransform4D γ W₁) t Φ ψ_gf =
      duhamelDomCov G s β M D W₀ W₁ t Φ ψ := by
  have hmp := sbag_measurePreserving_domIntGauge G M D γ
  have hcov_int : ∀ F : (Subtype (domIntLinkPred M D) → G) → ℝ, Continuous F →
      ∫ u_in, F u_in ∂(domLinkHaar4D G M D) =
        ∫ u_in, F (domIntGauge M D γ u_in) ∂(domLinkHaar4D G M D) := by
    intro F hF
    have h := integral_map (μ := domLinkHaar4D G M D) (φ := domIntGauge M D γ)
      hmp.measurable.aemeasurable (f := F)
      (by rw [hmp.map_eq]; exact hF.aestronglyMeasurable)
    rwa [hmp.map_eq] at h
  have hbd_rel : ∀ u_in,
      domBdryActionDiff4D s M D (gaugeTransform4D γ W₀) (gaugeTransform4D γ W₁)
        (domIntGauge M D γ u_in) =
      domBdryActionDiff4D s M D W₀ W₁ u_in := fun u_in ↦ by
    unfold domBdryActionDiff4D
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [sbag_patchDomLinks_gaugeTransform4D, sbag_patchDomLinks_gaugeTransform4D,
      plaquetteHolonomy4D_gaugeTransform, plaquetteHolonomy4D_gaugeTransform, hs_conj, hs_conj]
  have hwt_rel : ∀ u_in,
      duhamelDomBoltzmann s β M D (gaugeTransform4D γ W₀) (gaugeTransform4D γ W₁) t
        (domIntGauge M D γ u_in) =
      duhamelDomBoltzmann s β M D W₀ W₁ t u_in := fun u_in ↦ by
    unfold duhamelDomBoltzmann
    rw [sbag_patchDomLinks_gaugeTransform4D, wilsonBoltzmann4D_gauge_invariant s hs_conj β γ,
      hbd_rel u_in]
  obtain ⟨hwt_gf_c, _⟩ := sbag_duhamelBoltzmann_cont_pos G hs β M D
    (gaugeTransform4D γ W₀) (gaugeTransform4D γ W₁) t
  have hφ_gf_c : Continuous (fun u_in ↦
    Φ (patchDomLinks M D u_in (gaugeTransform4D γ W₀))) :=
    hΦ.comp (sbag_continuous_patch_uin M D (gaugeTransform4D γ W₀))
  unfold duhamelDomCov duhamelDomExpect
  rw [hcov_int (fun u_in ↦ duhamelDomBoltzmann s β M D (gaugeTransform4D γ W₀)
        (gaugeTransform4D γ W₁) t u_in *
        (Φ (patchDomLinks M D u_in (gaugeTransform4D γ W₀)) * ψ_gf u_in))
      (hwt_gf_c.mul (hφ_gf_c.mul hψ_gf)),
    hcov_int (fun u_in ↦ duhamelDomBoltzmann s β M D (gaugeTransform4D γ W₀)
        (gaugeTransform4D γ W₁) t u_in) hwt_gf_c,
    hcov_int (fun u_in ↦ duhamelDomBoltzmann s β M D (gaugeTransform4D γ W₀)
        (gaugeTransform4D γ W₁) t u_in * Φ (patchDomLinks M D u_in (gaugeTransform4D γ W₀)))
      (hwt_gf_c.mul hφ_gf_c),
    hcov_int (fun u_in ↦ duhamelDomBoltzmann s β M D (gaugeTransform4D γ W₀)
        (gaugeTransform4D γ W₁) t u_in * ψ_gf u_in)
      (hwt_gf_c.mul hψ_gf)]
  have heq_Z : (∫ u_in, duhamelDomBoltzmann s β M D (gaugeTransform4D γ W₀)
        (gaugeTransform4D γ W₁) t (domIntGauge M D γ u_in) ∂(domLinkHaar4D G M D)) =
      ∫ u_in, duhamelDomBoltzmann s β M D W₀ W₁ t u_in ∂(domLinkHaar4D G M D) :=
    integral_congr_ae (Eventually.of_forall hwt_rel)
  have heq_φ : (∫ u_in, duhamelDomBoltzmann s β M D (gaugeTransform4D γ W₀)
        (gaugeTransform4D γ W₁) t (domIntGauge M D γ u_in) *
        Φ (patchDomLinks M D (domIntGauge M D γ u_in) (gaugeTransform4D γ W₀))
        ∂(domLinkHaar4D G M D)) =
      ∫ u_in, duhamelDomBoltzmann s β M D W₀ W₁ t u_in *
        Φ (patchDomLinks M D u_in W₀) ∂(domLinkHaar4D G M D) :=
    integral_congr_ae (Eventually.of_forall fun u_in ↦ by
      dsimp only
      rw [hwt_rel u_in, sbag_patchDomLinks_gaugeTransform4D, hΦ_gi])
  have heq_ψ : (∫ u_in, duhamelDomBoltzmann s β M D (gaugeTransform4D γ W₀)
        (gaugeTransform4D γ W₁) t (domIntGauge M D γ u_in) *
        ψ_gf (domIntGauge M D γ u_in) ∂(domLinkHaar4D G M D)) =
      ∫ u_in, duhamelDomBoltzmann s β M D W₀ W₁ t u_in * ψ u_in ∂(domLinkHaar4D G M D) :=
    integral_congr_ae (Eventually.of_forall fun u_in ↦ by
      dsimp only; rw [hwt_rel u_in, hψ_rel u_in])
  have heq_φψ : (∫ u_in, duhamelDomBoltzmann s β M D (gaugeTransform4D γ W₀)
        (gaugeTransform4D γ W₁) t (domIntGauge M D γ u_in) *
        (Φ (patchDomLinks M D (domIntGauge M D γ u_in) (gaugeTransform4D γ W₀)) *
          ψ_gf (domIntGauge M D γ u_in)) ∂(domLinkHaar4D G M D)) =
      ∫ u_in, duhamelDomBoltzmann s β M D W₀ W₁ t u_in *
        (Φ (patchDomLinks M D u_in W₀) * ψ u_in) ∂(domLinkHaar4D G M D) :=
    integral_congr_ae (Eventually.of_forall fun u_in ↦ by
      dsimp only
      rw [hwt_rel u_in, sbag_patchDomLinks_gaugeTransform4D, hΦ_gi, hψ_rel u_in])
  rw [heq_Z, heq_φ, heq_ψ, heq_φψ]

/-- Open `l_∞` torus ball `{u | torusInfDist M z u < r}` as a library-native `Finset`. -/
def torusInfBall4D (M : ℕ) [NeZero M] (z : Site4D (cube4 M)) (r : ℕ) : Finset (Site4D (cube4
  M)) :=
  Finset.univ.filter fun u ↦ torusInfDist M z u < r

/-- Antipodal-cut signed integer representative of `a : ZMod M` in `[-⌊M/2⌋, ⌊(M-1)/2⌋]`:
    agrees with `a.val` for `2 * a.val < M` and `a.val - M` otherwise, placing the branch cut at
    antipodal distance `≈ M / 2` from `0` (completely outside `B_{2R}(0)` when `4 * R + 4 ≤
    M`). -/
def signedCoordOfZMod (M : ℕ) (a : ZMod M) : ℤ :=
  if 2 * a.val < M then (a.val : ℤ) else (a.val : ℤ) - (M : ℤ)

private lemma sbag_zmodCast_signedCoordOfZMod (M : ℕ) [NeZero M] (a : ZMod M) :
    ((signedCoordOfZMod M a : ℤ) : ZMod M) = a := by
  unfold signedCoordOfZMod
  split_ifs
  · simp
  · push_cast
    simp

private def sbagSiteAtAxis (M : ℕ) (x : Site4D (cube4 M)) (μ : Fin 4) (d : ℤ) :
    Site4D (cube4 M) :=
  Function.update x μ (d : ZMod (cube4 M μ))

private lemma sbag_shift_siteAtAxis (M : ℕ) (x : Site4D (cube4 M)) (μ : Fin 4) (d : ℤ) :
    shiftSite4D (sbagSiteAtAxis M x μ d) μ = sbagSiteAtAxis M x μ (d + 1) := by
  unfold shiftSite4D sbagSiteAtAxis
  rw [Function.update_self, Function.update_idem]
  push_cast
  rfl

private def sbagAxisCombPos {G : Type*} [Group G] (M : ℕ)
    (W : Link4D (cube4 M) → G) (x : Site4D (cube4 M)) (μ : Fin 4) : ℕ → G
  | 0 => 1
  | k + 1 => sbagAxisCombPos M W x μ k * W (sbagSiteAtAxis M x μ (k : ℤ), μ)

private def sbagAxisCombNeg {G : Type*} [Group G] (M : ℕ)
    (W : Link4D (cube4 M) → G) (x : Site4D (cube4 M)) (μ : Fin 4) : ℕ → G
  | 0 => (W (sbagSiteAtAxis M x μ (-1), μ))⁻¹
  | k + 1 =>
      sbagAxisCombNeg M W x μ k * (W (sbagSiteAtAxis M x μ (Int.negSucc (k + 1)), μ))⁻¹

private def sbagAxisCombFromZero {G : Type*} [Group G] (M : ℕ)
    (W : Link4D (cube4 M) → G) (x : Site4D (cube4 M)) (μ : Fin 4) : ℤ → G
  | Int.ofNat k => sbagAxisCombPos M W x μ k
  | Int.negSucc k => sbagAxisCombNeg M W x μ k

private lemma sbag_continuous_axisCombFromZero {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (M : ℕ)
    (x : Site4D (cube4 M)) (μ : Fin 4) (d : ℤ) :
    Continuous (fun W : Link4D (cube4 M) → G ↦ sbagAxisCombFromZero M W x μ d) := by
  cases d with
  | ofNat k =>
    change Continuous (fun W ↦ sbagAxisCombPos M W x μ k)
    induction k with
    | zero => exact continuous_const
    | succ n ih => exact ih.mul (continuous_apply _)
  | negSucc k =>
    change Continuous (fun W ↦ sbagAxisCombNeg M W x μ k)
    induction k with
    | zero => exact (continuous_apply _).inv
    | succ n ih => exact ih.mul (continuous_apply _).inv

private lemma sbag_axisCombFromZero_one {G : Type*} [Group G] (M : ℕ)
    (x : Site4D (cube4 M)) (μ : Fin 4) (d : ℤ) :
    sbagAxisCombFromZero M (1 : Link4D (cube4 M) → G) x μ d = 1 := by
  cases d with
  | ofNat k =>
    change sbagAxisCombPos M 1 x μ k = 1
    induction k with
    | zero => rfl
    | succ n ih => simp [sbagAxisCombPos, ih]
  | negSucc k =>
    change sbagAxisCombNeg M 1 x μ k = 1
    induction k with
    | zero => simp [sbagAxisCombNeg]
    | succ n ih => simp [sbagAxisCombNeg, ih]

private lemma sbag_axisCombFromZero_gaugeTransform4D {G : Type*} [Group G] (M : ℕ)
    (h : Site4D (cube4 M) → G) (W : Link4D (cube4 M) → G)
    (x : Site4D (cube4 M)) (μ : Fin 4) (d : ℤ) :
    sbagAxisCombFromZero M (gaugeTransform4D h W) x μ d =
      h (sbagSiteAtAxis M x μ 0) * sbagAxisCombFromZero M W x μ d *
        (h (sbagSiteAtAxis M x μ d))⁻¹ := by
  cases d with
  | ofNat k =>
    change sbagAxisCombPos M (gaugeTransform4D h W) x μ k =
      h (sbagSiteAtAxis M x μ 0) * sbagAxisCombPos M W x μ k *
        (h (sbagSiteAtAxis M x μ (k : ℤ)))⁻¹
    induction k with
    | zero => simp [sbagAxisCombPos]
    | succ n ih =>
      simp only [sbagAxisCombPos, gaugeTransform4D, sbag_shift_siteAtAxis]
      rw [ih]
      have hcast : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; rfl
      rw [hcast]
      group
  | negSucc k =>
    change sbagAxisCombNeg M (gaugeTransform4D h W) x μ k =
      h (sbagSiteAtAxis M x μ 0) * sbagAxisCombNeg M W x μ k *
        (h (sbagSiteAtAxis M x μ (Int.negSucc k)))⁻¹
    induction k with
    | zero =>
      have h0 : Int.negSucc 0 = (-1 : ℤ) := rfl
      have hs0 : shiftSite4D (sbagSiteAtAxis M x μ (-1)) μ = sbagSiteAtAxis M x μ 0 := by
        simpa using sbag_shift_siteAtAxis M x μ (-1)
      simp only [sbagAxisCombNeg, gaugeTransform4D, h0, hs0]
      group
    | succ n ih =>
      have hs_n : shiftSite4D (sbagSiteAtAxis M x μ (Int.negSucc (n + 1))) μ =
          sbagSiteAtAxis M x μ (Int.negSucc n) := by
        have hstep : Int.negSucc (n + 1) + 1 = Int.negSucc n := by omega
        simpa [hstep] using sbag_shift_siteAtAxis M x μ (Int.negSucc (n + 1))
      simp only [sbagAxisCombNeg, gaugeTransform4D, hs_n]
      rw [ih]
      group

private def sbagCombPfx (M : ℕ) (k : ℕ) (x : Site4D (cube4 M)) : Site4D (cube4 M) :=
  fun ρ ↦ if ρ.val < k then x ρ else 0

private lemma sbag_combPfx_zero (M : ℕ) (x : Site4D (cube4 M)) :
    sbagCombPfx M 0 x = 0 := by
  funext ρ; simp [sbagCombPfx]

private lemma sbag_combPfx_four (M : ℕ) (x : Site4D (cube4 M)) :
    sbagCombPfx M 4 x = x := by
  funext ρ; simp [sbagCombPfx, ρ.isLt]

private lemma sbag_siteAtAxis_combPfx_zero (M : ℕ) (x : Site4D (cube4 M)) (μ : Fin 4) :
    sbagSiteAtAxis M (sbagCombPfx M μ.val x) μ 0 = sbagCombPfx M μ.val x := by
  funext ρ
  unfold sbagSiteAtAxis sbagCombPfx
  by_cases h : ρ = μ
  · subst h; simp
  · simp [h]

private lemma sbag_siteAtAxis_combPfx_step (M : ℕ) [NeZero M]
    (x : Site4D (cube4 M)) (μ : Fin 4) :
    sbagSiteAtAxis M (sbagCombPfx M μ.val x) μ
      (signedCoordOfZMod (cube4 M μ) (x μ)) = sbagCombPfx M (μ.val + 1) x := by
  have : NeZero (cube4 M μ) := inferInstance
  funext ρ
  unfold sbagSiteAtAxis sbagCombPfx
  by_cases h : ρ = μ
  · subst h
    simp [sbag_zmodCast_signedCoordOfZMod (cube4 M ρ) (x ρ)]
  · simp only [Function.update_of_ne h]
    by_cases hlt : ρ.val < μ.val
    · have hlt2 : ρ.val < μ.val + 1 := by omega
      simp [hlt, hlt2]
    · have hlt2 : ¬ (ρ.val < μ.val + 1) := by
        have hval : ρ.val ≠ μ.val := fun hv ↦ h (Fin.ext hv)
        omega
      simp [hlt, hlt2]

/-- Explicit 4-axis antipodal-cut spanning-tree holonomy `γ_comb(W)(x)` from `0` to `x` on
    `Site4D (cube4 M)` (`§9CR.10(c)` & `§9CS` item 5): transforms as `h 0 * γ_comb(W)(x) * (h
    x)⁻¹`
    under **every** local gauge transformation `W ↦ gaugeTransform4D h W` on the whole torus. -/
def torusSignedCombHolonomy4D {G : Type*} [Group G] (M : ℕ)
    (W : Link4D (cube4 M) → G) (x : Site4D (cube4 M)) : G :=
  sbagAxisCombFromZero M W (sbagCombPfx M 0 x) 0 (signedCoordOfZMod (cube4 M 0) (x 0)) *
    sbagAxisCombFromZero M W (sbagCombPfx M 1 x) 1 (signedCoordOfZMod (cube4 M 1) (x 1)) *
    sbagAxisCombFromZero M W (sbagCombPfx M 2 x) 2 (signedCoordOfZMod (cube4 M 2) (x 2)) *
    sbagAxisCombFromZero M W (sbagCombPfx M 3 x) 3 (signedCoordOfZMod (cube4 M 3) (x 3))

/-- Explicit comb-gauge-fixed link configuration `τ(W) := gaugeTransform4D
    (torusSignedCombHolonomy4D M W) W` (`§9CR.10(c)` & `§9CS` item 5): continuous in `W`,
    identically `1` on **every** pure gauge `gaugeTransform4D g 1`, and globally conjugated by the
    single constant `h 0` under any local gauge transformation `W ↦ gaugeTransform4D h W`. -/
def combFixedConfig4D {G : Type*} [Group G] (M : ℕ)
    (W : Link4D (cube4 M) → G) : Link4D (cube4 M) → G :=
  gaugeTransform4D (torusSignedCombHolonomy4D M W) W

/-- **`SBAG1e` (`combFixedConfig4D_continuous_pureGauge_one_and_gauge_invariance`):**
    **Exact Properties of the Antipodal-Cut Comb Gauge Fixer `combFixedConfig4D` (`§9CR.10(c)` &
    `§9CS` item 5, `0` open hypotheses!):**
    1. `Continuous (combFixedConfig4D M)` on `(Link4D (cube4 M) → G)`;
    2. `combFixedConfig4D M (gaugeTransform4D h W) e = h 0 * combFixedConfig4D M W e * (h 0)⁻¹`
       for **every** site gauge function `h : Site4D (cube4 M) → G`;
    3. `combFixedConfig4D M (gaugeTransform4D g 1) = 1` on **every** pure gauge `1^g` (and `1` at
       `W = 1`);
    4. Every boundary plaquette character `s(hol(patch D 1 (combFixedConfig4D M W), q))` AND every
       `duhamelDomCov ... 1 (combFixedConfig4D M W) t Φ (domBdryActionDiff4D ...)` are **100%
       invariant** under arbitrary local gauge transformations `W ↦ gaugeTransform4D h W`! -/
theorem combFixedConfig4D_continuous_pureGauge_one_and_gauge_invariance
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (β : ℝ) {M : ℕ} [NeZero M] (D : Finset (Site4D (cube4 M)))
    {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ)
    (hΦ_gi : ∀ (γ : Site4D (cube4 M) → G) (U : Link4D (cube4 M) → G),
      Φ (gaugeTransform4D γ U) = Φ U) :
    Continuous (combFixedConfig4D (G := G) M) ∧
    combFixedConfig4D M (1 : Link4D (cube4 M) → G) = 1 ∧
    (∀ (h : Site4D (cube4 M) → G) (W : Link4D (cube4 M) → G) (e : Link4D (cube4 M)),
      combFixedConfig4D M (gaugeTransform4D h W) e =
        h 0 * combFixedConfig4D M W e * (h 0)⁻¹) ∧
    (∀ g : Site4D (cube4 M) → G,
      combFixedConfig4D M (gaugeTransform4D g (1 : Link4D (cube4 M) → G)) = 1) ∧
    (∀ (h : Site4D (cube4 M) → G) (W : Link4D (cube4 M) → G) (q : Plaquette4D (cube4 M)),
      s (plaquetteHolonomy4D (patchDomLinks M D 1
          (combFixedConfig4D M (gaugeTransform4D h W))) q) =
        s (plaquetteHolonomy4D (patchDomLinks M D 1 (combFixedConfig4D M W)) q)) ∧
    (∀ (h : Site4D (cube4 M) → G) (W : Link4D (cube4 M) → G) (t : ℝ),
      duhamelDomCov G s β M D 1 (combFixedConfig4D M (gaugeTransform4D h W)) t Φ
          (domBdryActionDiff4D s M D 1 (combFixedConfig4D M (gaugeTransform4D h W))) =
        duhamelDomCov G s β M D 1 (combFixedConfig4D M W) t Φ
          (domBdryActionDiff4D s M D 1 (combFixedConfig4D M W))) := by
  have hc_hol : ∀ x : Site4D (cube4 M),
      Continuous (fun W : Link4D (cube4 M) → G ↦ torusSignedCombHolonomy4D M W x) :=
        fun x ↦ by
    unfold torusSignedCombHolonomy4D
    exact (((sbag_continuous_axisCombFromZero M (sbagCombPfx M 0 x) 0 _).mul
      (sbag_continuous_axisCombFromZero M (sbagCombPfx M 1 x) 1 _)).mul
      (sbag_continuous_axisCombFromZero M (sbagCombPfx M 2 x) 2 _)).mul
      (sbag_continuous_axisCombFromZero M (sbagCombPfx M 3 x) 3 _)
  have hc_cfg : Continuous (combFixedConfig4D (G := G) M) :=
    continuous_pi fun e ↦
      ((hc_hol e.1).mul (continuous_apply e)).mul (hc_hol (shiftSite4D e.1 e.2)).inv
  have h1_hol : ∀ x : Site4D (cube4 M),
      torusSignedCombHolonomy4D M (1 : Link4D (cube4 M) → G) x = 1 := fun x ↦ by
    unfold torusSignedCombHolonomy4D
    simp [sbag_axisCombFromZero_one]
  have h1_cfg : combFixedConfig4D M (1 : Link4D (cube4 M) → G) = 1 := by
    funext e; unfold combFixedConfig4D gaugeTransform4D; simp [h1_hol]
  have hhol_gt : ∀ (h : Site4D (cube4 M) → G) (W : Link4D (cube4 M) → G)
      (x : Site4D (cube4 M)),
      torusSignedCombHolonomy4D M (gaugeTransform4D h W) x =
        h 0 * torusSignedCombHolonomy4D M W x * (h x)⁻¹ := fun h W x ↦ by
    have hp0_0 : sbagSiteAtAxis M (sbagCombPfx M 0 x) 0 0 = (0 : Site4D (cube4 M)) :=
      (sbag_siteAtAxis_combPfx_zero M x 0).trans (sbag_combPfx_zero M x)
    have hp0_1 : sbagSiteAtAxis M (sbagCombPfx M 0 x) 0
        (signedCoordOfZMod (cube4 M 0) (x 0)) = sbagCombPfx M 1 x :=
      sbag_siteAtAxis_combPfx_step M x 0
    have hp1_0 : sbagSiteAtAxis M (sbagCombPfx M 1 x) 1 0 = sbagCombPfx M 1 x :=
      sbag_siteAtAxis_combPfx_zero M x 1
    have hp1_1 : sbagSiteAtAxis M (sbagCombPfx M 1 x) 1
        (signedCoordOfZMod (cube4 M 1) (x 1)) = sbagCombPfx M 2 x :=
      sbag_siteAtAxis_combPfx_step M x 1
    have hp2_0 : sbagSiteAtAxis M (sbagCombPfx M 2 x) 2 0 = sbagCombPfx M 2 x :=
      sbag_siteAtAxis_combPfx_zero M x 2
    have hp2_1 : sbagSiteAtAxis M (sbagCombPfx M 2 x) 2
        (signedCoordOfZMod (cube4 M 2) (x 2)) = sbagCombPfx M 3 x :=
      sbag_siteAtAxis_combPfx_step M x 2
    have hp3_0 : sbagSiteAtAxis M (sbagCombPfx M 3 x) 3 0 = sbagCombPfx M 3 x :=
      sbag_siteAtAxis_combPfx_zero M x 3
    have hp3_1 : sbagSiteAtAxis M (sbagCombPfx M 3 x) 3
        (signedCoordOfZMod (cube4 M 3) (x 3)) = x :=
      (sbag_siteAtAxis_combPfx_step M x 3).trans (sbag_combPfx_four M x)
    unfold torusSignedCombHolonomy4D
    rw [sbag_axisCombFromZero_gaugeTransform4D, sbag_axisCombFromZero_gaugeTransform4D,
      sbag_axisCombFromZero_gaugeTransform4D, sbag_axisCombFromZero_gaugeTransform4D,
      hp0_0, hp0_1, hp1_0, hp1_1, hp2_0, hp2_1, hp3_0, hp3_1]
    group
  have hcfg_gt : ∀ (h : Site4D (cube4 M) → G) (W : Link4D (cube4 M) → G)
      (e : Link4D (cube4 M)),
      combFixedConfig4D M (gaugeTransform4D h W) e =
        h 0 * combFixedConfig4D M W e * (h 0)⁻¹ := fun h W e ↦ by
    change torusSignedCombHolonomy4D M (gaugeTransform4D h W) e.1 *
        (h e.1 * W e * (h (shiftSite4D e.1 e.2))⁻¹) *
        (torusSignedCombHolonomy4D M (gaugeTransform4D h W) (shiftSite4D e.1 e.2))⁻¹ =
      h 0 * (torusSignedCombHolonomy4D M W e.1 * W e *
        (torusSignedCombHolonomy4D M W (shiftSite4D e.1 e.2))⁻¹) * (h 0)⁻¹
    rw [hhol_gt h W e.1, hhol_gt h W (shiftSite4D e.1 e.2)]
    group
  have hpure : ∀ g : Site4D (cube4 M) → G,
      combFixedConfig4D M (gaugeTransform4D g (1 : Link4D (cube4 M) → G)) = 1 := fun g ↦ by
    funext e
    rw [hcfg_gt g 1 e, h1_cfg]
    simp
  have hplaq_inv : ∀ (h : Site4D (cube4 M) → G) (W : Link4D (cube4 M) → G)
      (q : Plaquette4D (cube4 M)),
      s (plaquetteHolonomy4D (patchDomLinks M D 1
          (combFixedConfig4D M (gaugeTransform4D h W))) q) =
        s (plaquetteHolonomy4D (patchDomLinks M D 1 (combFixedConfig4D M W)) q) :=
    fun h W q ↦ by
      let c_h : Site4D (cube4 M) → G := fun _ ↦ h 0
      have hc_w : combFixedConfig4D M (gaugeTransform4D h W) =
          gaugeTransform4D c_h (combFixedConfig4D M W) :=
        funext fun e ↦ hcfg_gt h W e
      have hc_1 : domIntGauge M D c_h (1 : Subtype (domIntLinkPred M D) → G) = 1 := by
        funext e; simp [domIntGauge, c_h]
      have hlhs : patchDomLinks M D (1 : Subtype (domIntLinkPred M D) → G)
            (combFixedConfig4D M (gaugeTransform4D h W)) =
          gaugeTransform4D c_h (patchDomLinks M D 1 (combFixedConfig4D M W)) := by
        rw [hc_w, ← sbag_patchDomLinks_gaugeTransform4D M D c_h 1 (combFixedConfig4D M W), hc_1]
      rw [hlhs, plaquetteHolonomy4D_gaugeTransform, hs_conj]
  have hcov_inv : ∀ (h : Site4D (cube4 M) → G) (W : Link4D (cube4 M) → G) (t : ℝ),
      duhamelDomCov G s β M D 1 (combFixedConfig4D M (gaugeTransform4D h W)) t Φ
          (domBdryActionDiff4D s M D 1 (combFixedConfig4D M (gaugeTransform4D h W))) =
        duhamelDomCov G s β M D 1 (combFixedConfig4D M W) t Φ
          (domBdryActionDiff4D s M D 1 (combFixedConfig4D M W)) := fun h W t ↦ by
    let c_h : Site4D (cube4 M) → G := fun _ ↦ h 0
    have hc_w : combFixedConfig4D M (gaugeTransform4D h W) =
        gaugeTransform4D c_h (combFixedConfig4D M W) :=
      funext fun e ↦ hcfg_gt h W e
    have hc_1 : gaugeTransform4D c_h (1 : Link4D (cube4 M) → G) = 1 := by
      funext e; simp [gaugeTransform4D, c_h]
    have hgc := duhamelDomCov_gaugeTransform4D hs hs_conj β D
      1 (combFixedConfig4D M W) t hΦ (hΦ_gi c_h)
      (ψ := domBdryActionDiff4D s M D 1 (combFixedConfig4D M W))
      (ψ_gf := domBdryActionDiff4D s M D (gaugeTransform4D c_h 1)
        (gaugeTransform4D c_h (combFixedConfig4D M W)))
      (sbag_continuous_domBdryActionDiff4D hs M D _ _)
      (fun u_in ↦ by
        unfold domBdryActionDiff4D
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [sbag_patchDomLinks_gaugeTransform4D, sbag_patchDomLinks_gaugeTransform4D,
          plaquetteHolonomy4D_gaugeTransform, plaquetteHolonomy4D_gaugeTransform, hs_conj, hs_conj])
    simpa only [hc_1, ← hc_w] using hgc
  exact ⟨hc_cfg, h1_cfg, hcfg_gt, hpure, hplaq_inv, hcov_inv⟩

/-! ## Section 2 (`SBAG2`). `t <-> 1 - t` Pure-Gauge Oddness & Gauge-Fixed `3 * beta ^ 2` Split -/

/-- Single-plaquette boundary Duhamel integral `f_p(W₀, W₁)` (`§9CR.9`). -/
def plaqBdryDuhamelInt
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (M : ℕ) [NeZero M] (D : Finset (Site4D (cube4 M)))
    (W₀ W₁ : Link4D (cube4 M) → G) (Φ : (Link4D (cube4 M) → G) → ℝ)
    (p : Plaquette4D (cube4 M)) : ℝ :=
  ∫ t in (0 : ℝ)..1,
    duhamelDomCov G s β M D W₀ W₁ t Φ
      (fun u_in ↦ s (plaquetteHolonomy4D (patchDomLinks M D u_in W₁) p) -
        s (plaquetteHolonomy4D (patchDomLinks M D u_in W₀) p))

/-- **`SBAG2a` (`plaqBdryDuhamelInt_swap_and_pureGauge_inv_odd`):**
    **Exact `t <-> 1 - t` Swap Antisymmetry (`S1`) & Pure-Gauge Frame-Inversion Oddness (`§9CR.9`,
    `0` open hypotheses!):**
    1. `plaqBdryDuhamelInt ... W₀ W₁ Φ p = -plaqBdryDuhamelInt ... W₁ W₀ Φ p` for
    interior `Φ`;
    2. For gauge-invariant interior `Φ` and **every** site frame `γ : Site4D (cube4 M) -> G`,
       `plaqBdryDuhamelInt ... 1 (gaugeTransform4D γ 1) Φ p =
         -plaqBdryDuhamelInt ... 1 (gaugeTransform4D γ⁻¹ 1) Φ p`! -/
theorem plaqBdryDuhamelInt_swap_and_pureGauge_inv_odd
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (β : ℝ) {M : ℕ} [NeZero M] (D : Finset (Site4D (cube4 M)))
    {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ)
    (p : Plaquette4D (cube4 M)) :
    (∀ (W₀ W₁ : Link4D (cube4 M) → G),
      (∀ u_in : Subtype (domIntLinkPred M D) → G,
        Φ (patchDomLinks M D u_in W₁) = Φ (patchDomLinks M D u_in W₀)) →
      plaqBdryDuhamelInt G s β M D W₀ W₁ Φ p =
        -plaqBdryDuhamelInt G s β M D W₁ W₀ Φ p) ∧
    ((∀ (g : Site4D (cube4 M) → G) (U : Link4D (cube4 M) → G),
          Φ (gaugeTransform4D g U) = Φ U) →
      ∀ (γ : Site4D (cube4 M) → G),
        (∀ (W₀ W₁ : Link4D (cube4 M) → G) (u_in : Subtype (domIntLinkPred M D) → G),
          Φ (patchDomLinks M D u_in W₁) = Φ (patchDomLinks M D u_in W₀)) →
        plaqBdryDuhamelInt G s β M D 1 (gaugeTransform4D γ 1) Φ p =
          -plaqBdryDuhamelInt G s β M D 1 (gaugeTransform4D γ⁻¹ 1) Φ p) := by
  have hswap_cov : ∀ (W₀ W₁ : Link4D (cube4 M) → G),
      (∀ u_in : Subtype (domIntLinkPred M D) → G,
        Φ (patchDomLinks M D u_in W₁) = Φ (patchDomLinks M D u_in W₀)) →
      ∀ t : ℝ,
        duhamelDomCov G s β M D W₁ W₀ (1 - t) Φ
          (fun u_in ↦ s (plaquetteHolonomy4D (patchDomLinks M D u_in W₀) p) -
            s (plaquetteHolonomy4D (patchDomLinks M D u_in W₁) p)) =
        -duhamelDomCov G s β M D W₀ W₁ t Φ
          (fun u_in ↦ s (plaquetteHolonomy4D (patchDomLinks M D u_in W₁) p) -
            s (plaquetteHolonomy4D (patchDomLinks M D u_in W₀) p)) := by
    intro W₀ W₁ hΦ_int t
    set C_ext : ℝ := Real.exp (β * domExtActionDiff4D s M D W₁ W₀)
    have hC_ne : C_ext ≠ 0 := Real.exp_ne_zero _
    have hwt_rel : ∀ u_in : Subtype (domIntLinkPred M D) → G,
        duhamelDomBoltzmann s β M D W₁ W₀ (1 - t) u_in =
          C_ext * duhamelDomBoltzmann s β M D W₀ W₁ t u_in := fun u_in ↦ by
      have hbd_neg : domBdryActionDiff4D s M D W₁ W₀ u_in =
          -domBdryActionDiff4D s M D W₀ W₁ u_in := by
        unfold domBdryActionDiff4D
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun q _ ↦ ?_; ring
      unfold duhamelDomBoltzmann wilsonBoltzmann4D wilsonAction4D
      dsimp only [C_ext]
      rw [hbd_neg, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      have hdiff := domAction_diff_eq_ext_add_bdry s M D W₁ W₀ u_in
      unfold domBdryActionDiff4D
      linear_combination β * hdiff
    obtain ⟨hw_c, hZ_pos⟩ := sbag_duhamelBoltzmann_cont_pos G hs β M D W₀ W₁ t
    have hφ_c := hΦ.comp (sbag_continuous_patch_uin M D W₀)
    let ψ₀₁ := fun u_in : Subtype (domIntLinkPred M D) → G ↦
      s (plaquetteHolonomy4D (patchDomLinks M D u_in W₁) p) -
        s (plaquetteHolonomy4D (patchDomLinks M D u_in W₀) p)
    have hψ_c : Continuous ψ₀₁ :=
      (hs.comp ((continuous_plaquetteHolonomy4D G p).comp
        (sbag_continuous_patch_uin M D W₁))).sub
        (hs.comp ((continuous_plaquetteHolonomy4D G p).comp
          (sbag_continuous_patch_uin M D W₀)))
    have hZ : (∫ u_in, duhamelDomBoltzmann s β M D W₁ W₀ (1 -
      t) u_in ∂(domLinkHaar4D G M D)) =
        C_ext * ∫ u_in, duhamelDomBoltzmann s β M D W₀ W₁ t u_in ∂(domLinkHaar4D G M D)
          := by
      simp_rw [hwt_rel]; exact MeasureTheory.integral_const_mul _ _
    have hNφ : (∫ u_in, duhamelDomBoltzmann s β M D W₁ W₀ (1 - t) u_in *
          Φ (patchDomLinks M D u_in W₁) ∂(domLinkHaar4D G M D)) =
        C_ext * ∫ u_in, duhamelDomBoltzmann s β M D W₀ W₁ t u_in *
          Φ (patchDomLinks M D u_in W₀) ∂(domLinkHaar4D G M D) := by
      have hp : (fun u_in ↦ duhamelDomBoltzmann s β M D W₁ W₀ (1 - t) u_in *
            Φ (patchDomLinks M D u_in W₁)) =
          fun u_in ↦ C_ext * (duhamelDomBoltzmann s β M D W₀ W₁ t u_in *
            Φ (patchDomLinks M D u_in W₀)) := by
        funext u_in; rw [hwt_rel u_in, hΦ_int u_in]; ring
      rw [hp, MeasureTheory.integral_const_mul]
    have hNψ : (∫ u_in, duhamelDomBoltzmann s β M D W₁ W₀ (1 - t) u_in *
          (s (plaquetteHolonomy4D (patchDomLinks M D u_in W₀) p) -
            s (plaquetteHolonomy4D (patchDomLinks M D u_in W₁) p)) ∂(domLinkHaar4D G M D)) =
        (-C_ext) * ∫ u_in, duhamelDomBoltzmann s β M D W₀ W₁ t u_in * ψ₀₁ u_in
          ∂(domLinkHaar4D G M D) := by
      have hp : (fun u_in ↦ duhamelDomBoltzmann s β M D W₁ W₀ (1 - t) u_in *
            (s (plaquetteHolonomy4D (patchDomLinks M D u_in W₀) p) -
              s (plaquetteHolonomy4D (patchDomLinks M D u_in W₁) p))) =
          fun u_in ↦
            (-C_ext) * (duhamelDomBoltzmann s β M D W₀ W₁ t u_in * ψ₀₁ u_in) := by
        funext u_in; dsimp [ψ₀₁]; rw [hwt_rel u_in]; ring
      rw [hp, MeasureTheory.integral_const_mul]
    have hNφψ : (∫ u_in, duhamelDomBoltzmann s β M D W₁ W₀ (1 - t) u_in *
          (Φ (patchDomLinks M D u_in W₁) *
            (s (plaquetteHolonomy4D (patchDomLinks M D u_in W₀) p) -
              s (plaquetteHolonomy4D (patchDomLinks M D u_in W₁) p))) ∂(domLinkHaar4D G M D)) =
        (-C_ext) * ∫ u_in, duhamelDomBoltzmann s β M D W₀ W₁ t u_in *
          (Φ (patchDomLinks M D u_in W₀) * ψ₀₁ u_in) ∂(domLinkHaar4D G M D) := by
      have hp : (fun u_in ↦ duhamelDomBoltzmann s β M D W₁ W₀ (1 - t) u_in *
            (Φ (patchDomLinks M D u_in W₁) *
              (s (plaquetteHolonomy4D (patchDomLinks M D u_in W₀) p) -
                s (plaquetteHolonomy4D (patchDomLinks M D u_in W₁) p)))) =
          fun u_in ↦ (-C_ext) * (duhamelDomBoltzmann s β M D W₀ W₁ t u_in *
            (Φ (patchDomLinks M D u_in W₀) * ψ₀₁ u_in)) := by
        funext u_in; dsimp [ψ₀₁]; rw [hwt_rel u_in, hΦ_int u_in]; ring
      rw [hp, MeasureTheory.integral_const_mul]
    have _ := hw_c; have _ := hφ_c; have _ := hψ_c
    unfold duhamelDomCov duhamelDomExpect
    rw [hZ, hNφ, hNψ, hNφψ]
    dsimp [ψ₀₁]
    field_simp [hC_ne, hZ_pos.ne']
    ring
  have hswap_int : ∀ (W₀ W₁ : Link4D (cube4 M) → G),
      (∀ u_in : Subtype (domIntLinkPred M D) → G,
        Φ (patchDomLinks M D u_in W₁) = Φ (patchDomLinks M D u_in W₀)) →
      plaqBdryDuhamelInt G s β M D W₀ W₁ Φ p =
        -plaqBdryDuhamelInt G s β M D W₁ W₀ Φ p := by
    intro W₀ W₁ hΦ_int
    unfold plaqBdryDuhamelInt
    let f₁₀ := fun r : ℝ ↦ duhamelDomCov G s β M D W₁ W₀ r Φ
      (fun u_in ↦ s (plaquetteHolonomy4D (patchDomLinks M D u_in W₀) p) -
        s (plaquetteHolonomy4D (patchDomLinks M D u_in W₁) p))
    have hsub1 : (∫ t in (0 : ℝ)..1, f₁₀ (1 - t)) = ∫ t in (0 : ℝ)..1, f₁₀ t := by
      simp
    have hpt : (fun t : ℝ ↦ duhamelDomCov G s β M D W₀ W₁ t Φ
          (fun u_in ↦ s (plaquetteHolonomy4D (patchDomLinks M D u_in W₁) p) -
            s (plaquetteHolonomy4D (patchDomLinks M D u_in W₀) p))) =
        fun t : ℝ ↦ -f₁₀ (1 - t) := by
      funext t; dsimp [f₁₀]; linarith [hswap_cov W₀ W₁ hΦ_int t]
    rw [hpt, intervalIntegral.integral_neg, hsub1]
  refine ⟨hswap_int, fun hΦ_gi γ hΦ_all ↦ ?_⟩
  have hg1 : gaugeTransform4D γ (gaugeTransform4D γ⁻¹ (1 : Link4D (cube4 M) → G)) = 1 := by
    rw [← gaugeTransform4D_mul, mul_inv_cancel, gaugeTransform4D_one]
  have hcov_gf : ∀ t : ℝ,
      duhamelDomCov G s β M D 1 (gaugeTransform4D γ 1) t Φ
        (fun u_in ↦ s (plaquetteHolonomy4D (patchDomLinks M D u_in (gaugeTransform4D γ 1)) p) -
          s (plaquetteHolonomy4D (patchDomLinks M D u_in 1) p)) =
      duhamelDomCov G s β M D (gaugeTransform4D γ⁻¹ 1) 1 t Φ
        (fun u_in ↦ s (plaquetteHolonomy4D (patchDomLinks M D u_in 1) p) -
          s (plaquetteHolonomy4D (patchDomLinks M D u_in (gaugeTransform4D γ⁻¹ 1)) p)) := by
    intro t
    have hgc := duhamelDomCov_gaugeTransform4D hs hs_conj β D
      (gaugeTransform4D γ⁻¹ 1) 1 t hΦ (hΦ_gi γ)
      (ψ := fun u_in ↦ s (plaquetteHolonomy4D (patchDomLinks M D u_in 1) p) -
        s (plaquetteHolonomy4D (patchDomLinks M D u_in (gaugeTransform4D γ⁻¹ 1)) p))
      (ψ_gf := fun u_in ↦
        s (plaquetteHolonomy4D (patchDomLinks M D u_in (gaugeTransform4D γ 1)) p) -
          s (plaquetteHolonomy4D (patchDomLinks M D u_in
            (gaugeTransform4D γ (gaugeTransform4D γ⁻¹ 1))) p))
      ((hs.comp ((continuous_plaquetteHolonomy4D G p).comp
        (sbag_continuous_patch_uin M D _))).sub
        (hs.comp ((continuous_plaquetteHolonomy4D G p).comp
          (sbag_continuous_patch_uin M D _))))
      (fun u_in ↦ by
        rw [sbag_patchDomLinks_gaugeTransform4D, sbag_patchDomLinks_gaugeTransform4D,
          plaquetteHolonomy4D_gaugeTransform, plaquetteHolonomy4D_gaugeTransform, hs_conj, hs_conj])
    simpa only [hg1] using hgc
  have hint_eq : plaqBdryDuhamelInt G s β M D 1 (gaugeTransform4D γ 1) Φ p =
      plaqBdryDuhamelInt G s β M D (gaugeTransform4D γ⁻¹ 1) 1 Φ p := by
    unfold plaqBdryDuhamelInt
    exact intervalIntegral.integral_congr fun t _ ↦ hcov_gf t
  rw [hint_eq, hswap_int (gaugeTransform4D γ⁻¹ 1) 1 (hΦ_all _ _)]

/-- Bilinear interior-exterior boundary action cross-difference on `domBdryPlaqs M D`: subtracts
    the `u_in`-independent cold-interior boundary offset `s (hol(patch D 1 W, p)) - s 1` on each
    boundary plaquette, vanishing identically **both** at `W = 1` and at `u_in = 1`. -/
def domBdryActionCenteredDiff4D {G : Type*} [Group G] (s : G → ℝ)
    (M : ℕ) [NeZero M] (D : Finset (Site4D (cube4 M)))
    (W : Link4D (cube4 M) → G) (u_in : Subtype (domIntLinkPred M D) → G) : ℝ :=
  ∑ p ∈ domBdryPlaqs M D,
    ((s (plaquetteHolonomy4D (patchDomLinks M D u_in W) p) -
        s (plaquetteHolonomy4D (patchDomLinks M D 1 W) p)) -
      (s (plaquetteHolonomy4D (patchDomLinks M D u_in 1) p) - s 1))

private lemma sbag_continuous_domBdryActionCenteredDiff4D
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {s : G → ℝ} (hs : Continuous s) (M : ℕ) [NeZero M]
    (D : Finset (Site4D (cube4 M))) (W : Link4D (cube4 M) → G) :
    Continuous (domBdryActionCenteredDiff4D s M D W) := by
  unfold domBdryActionCenteredDiff4D
  refine continuous_finsetSum _ fun p _ ↦ ?_
  exact ((hs.comp ((continuous_plaquetteHolonomy4D G p).comp
      (sbag_continuous_patch_uin M D W))).sub continuous_const).sub
    ((hs.comp ((continuous_plaquetteHolonomy4D G p).comp
      (sbag_continuous_patch_uin M D 1))).sub continuous_const)

/-- **`SBAG2b` (`duhamelDomCov_bdryAction_eq_centered`):**
    **Exact Bilinear `(u_in - 1) x (W_ext - 1)` Cross-Difference Identity (`0` open hypotheses!):**
    `duhamelDomCov` with `domBdryActionDiff4D s M D 1 W` equals `duhamelDomCov` with
    `domBdryActionCenteredDiff4D s M D W` identically at every `t : ℝ`, and
    `domBdryActionCenteredDiff4D` vanishes both at `W = 1` and at `u_in = 1`. -/
theorem duhamelDomCov_bdryAction_eq_centered
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M : ℕ} [NeZero M]
    (D : Finset (Site4D (cube4 M))) (W : Link4D (cube4 M) → G) (t : ℝ)
    {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ) :
    duhamelDomCov G s β M D 1 W t Φ (domBdryActionDiff4D s M D 1 W) =
      duhamelDomCov G s β M D 1 W t Φ (domBdryActionCenteredDiff4D s M D W) ∧
    (∀ u_in, domBdryActionCenteredDiff4D s M D 1 u_in = 0) ∧
    domBdryActionCenteredDiff4D s M D W 1 = 0 := by
  obtain ⟨hw_c, hZ_pos⟩ := sbag_duhamelBoltzmann_cont_pos G hs β M D 1 W t
  set c_ext : ℝ := ∑ p ∈ domBdryPlaqs M D,
    (s (plaquetteHolonomy4D (patchDomLinks M D 1 W) p) - s 1)
  have hrel : ∀ u_in,
      domBdryActionDiff4D s M D 1 W u_in =
        domBdryActionCenteredDiff4D s M D W u_in + c_ext := fun u_in ↦ by
    dsimp [c_ext]
    unfold domBdryActionDiff4D domBdryActionCenteredDiff4D
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_; ring
  have hφ_c : Continuous (fun u_in ↦ Φ (patchDomLinks M D u_in 1)) :=
    hΦ.comp (sbag_continuous_patch_uin M D 1)
  have hψ_c := sbag_continuous_domBdryActionCenteredDiff4D hs M D W
  have hi_w := sbag_integrable_domLinkHaar4D M D
    (fun u_in ↦ duhamelDomBoltzmann s β M D 1 W t u_in) hw_c
  have hi_wφ := sbag_integrable_domLinkHaar4D M D
    (fun u_in ↦ duhamelDomBoltzmann s β M D 1 W t u_in * Φ (patchDomLinks M D u_in 1))
    (hw_c.mul hφ_c)
  have hi_wψ := sbag_integrable_domLinkHaar4D M D
    (fun u_in ↦
      duhamelDomBoltzmann s β M D 1 W t u_in * domBdryActionCenteredDiff4D s M D W u_in)
    (hw_c.mul hψ_c)
  have hi_wφψ := sbag_integrable_domLinkHaar4D M D
    (fun u_in ↦ duhamelDomBoltzmann s β M D 1 W t u_in *
      (Φ (patchDomLinks M D u_in 1) * domBdryActionCenteredDiff4D s M D W u_in))
    (hw_c.mul (hφ_c.mul hψ_c))
  have hcov_eq : duhamelDomCov G s β M D 1 W t Φ (domBdryActionDiff4D s M D 1 W) =
      duhamelDomCov G s β M D 1 W t Φ (domBdryActionCenteredDiff4D s M D W) := by
    unfold duhamelDomCov duhamelDomExpect
    have hp1 : (fun u_in ↦ duhamelDomBoltzmann s β M D 1 W t u_in *
          (Φ (patchDomLinks M D u_in 1) * domBdryActionDiff4D s M D 1 W u_in)) =
        fun u_in ↦ duhamelDomBoltzmann s β M D 1 W t u_in *
            (Φ (patchDomLinks M D u_in 1) * domBdryActionCenteredDiff4D s M D W u_in) +
          c_ext * (duhamelDomBoltzmann s β M D 1 W t u_in * Φ (patchDomLinks M D u_in 1)) := by
      funext u_in; rw [hrel u_in]; ring
    have hp2 : (fun u_in ↦ duhamelDomBoltzmann s β M D 1 W t u_in *
          domBdryActionDiff4D s M D 1 W u_in) =
        fun u_in ↦ duhamelDomBoltzmann s β M D 1 W t u_in *
            domBdryActionCenteredDiff4D s M D W u_in +
          c_ext * duhamelDomBoltzmann s β M D 1 W t u_in := by
      funext u_in; rw [hrel u_in]; ring
    rw [hp1, hp2, MeasureTheory.integral_add hi_wφψ (hi_wφ.const_mul c_ext),
      MeasureTheory.integral_add hi_wψ (hi_w.const_mul c_ext),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    field_simp [hZ_pos.ne']
    ring
  have hpatch11 : patchDomLinks M D (1 : Subtype (domIntLinkPred M D) → G)
      (1 : Link4D (cube4 M) → G) = 1 := by
    funext e; unfold patchDomLinks
    by_cases he : domIntLinkPred M D e <;> simp [he]
  have hhol1 : ∀ p, plaquetteHolonomy4D (1 : Link4D (cube4 M) → G) p = 1 := fun p ↦ by
    unfold plaquetteHolonomy4D; simp
  have hone1 : ∀ u_in, domBdryActionCenteredDiff4D s M D 1 u_in = 0 := fun u_in ↦ by
    unfold domBdryActionCenteredDiff4D
    rw [hpatch11]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    rw [hhol1 p]; ring
  have hone2 : domBdryActionCenteredDiff4D s M D W 1 = 0 := by
    unfold domBdryActionCenteredDiff4D
    rw [hpatch11]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    rw [hhol1 p]; ring
  exact ⟨hcov_eq, hone1, hone2⟩

private lemma sbag_abs_one_sub_exp_neg_le (x : ℝ) :
    |1 - Real.exp (-x)| ≤ |x| * Real.exp |x| := by
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx]
    have hexp_le1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hlo : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
    have h1_le_exp : 1 ≤ Real.exp x := Real.one_le_exp hx
    rw [abs_of_nonneg (by linarith)]
    calc 1 - Real.exp (-x)
        ≤ x * 1 := by linarith
      _ ≤ x * Real.exp x := mul_le_mul_of_nonneg_left h1_le_exp hx
  · have hx_lt : x < 0 := not_le.mp hx
    set y : ℝ := -x
    have hy_pos : 0 < y := by dsimp [y]; linarith
    have habs_x : |x| = y := abs_of_neg hx_lt
    rw [habs_x]
    have hexp_ge1 : 1 ≤ Real.exp y := Real.one_le_exp hy_pos.le
    rw [abs_of_nonpos (by linarith), neg_sub]
    have h1 : 1 - y ≤ Real.exp (-y) := by linarith [Real.add_one_le_exp (-y)]
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos y).le
    have hprod : Real.exp (-y) * Real.exp y = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [hprod] at hmul
    linarith

private lemma sbag_duhamelIntMean_abs_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (M : ℕ) [NeZero M]
    (D : Finset (Site4D (cube4 M))) (W₀ W₁ : Link4D (cube4 M) → G) (t : ℝ)
    {g : (Subtype (domIntLinkPred M D) → G) → ℝ} (hg : Continuous g)
    {Mg : ℝ} (hMg0 : 0 ≤ Mg) (hg_bd : ∀ u_in, |g u_in| ≤ Mg) :
    |duhamelIntMean G s β M D W₀ W₁ t g| ≤ Mg := by
  obtain ⟨hw_c, hZ_pos⟩ := sbag_duhamelBoltzmann_cont_pos G hs β M D W₀ W₁ t
  have _ := hMg0
  have hw_nn : ∀ u_in, 0 ≤ duhamelDomBoltzmann s β M D W₀ W₁ t u_in := fun _ ↦ by
    unfold duhamelDomBoltzmann wilsonBoltzmann4D
    exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have hi_w := sbag_integrable_domLinkHaar4D M D
    (fun u_in ↦ duhamelDomBoltzmann s β M D W₀ W₁ t u_in) hw_c
  have hi_wg := sbag_integrable_domLinkHaar4D M D
    (fun u_in ↦ duhamelDomBoltzmann s β M D W₀ W₁ t u_in * g u_in) (hw_c.mul hg)
  unfold duhamelIntMean
  rw [abs_div, abs_of_pos hZ_pos, div_le_iff₀ hZ_pos, mul_comm Mg _]
  calc |∫ u_in, duhamelDomBoltzmann s β M D W₀ W₁ t u_in * g u_in ∂(domLinkHaar4D G M D)|
      ≤ ∫ u_in, |duhamelDomBoltzmann s β M D W₀ W₁ t u_in * g u_in|
          ∂(domLinkHaar4D G M D) := MeasureTheory.abs_integral_le_integral_abs
    _ ≤ ∫ u_in, duhamelDomBoltzmann s β M D W₀ W₁ t u_in * Mg
          ∂(domLinkHaar4D G M D) := by
        refine MeasureTheory.integral_mono hi_wg.abs (hi_w.mul_const Mg) fun u_in ↦ ?_
        rw [abs_mul, abs_of_nonneg (hw_nn u_in)]
        exact mul_le_mul_of_nonneg_left (hg_bd u_in) (hw_nn u_in)
    _ = (∫ u_in, duhamelDomBoltzmann s β M D W₀ W₁ t u_in ∂(domLinkHaar4D G M D)) * Mg :=
        MeasureTheory.integral_mul_const Mg _

private lemma sbag_duhamelIntMean_step_abs_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (M : ℕ) [NeZero M]
    (D : Finset (Site4D (cube4 M))) (W₀ W₁ : Link4D (cube4 M) → G) (t₁ δ : ℝ)
    {g : (Subtype (domIntLinkPred M D) → G) → ℝ} (hg : Continuous g)
    {Mg M_bdry : ℝ} (hMg0 : 0 ≤ Mg) (hMb0 : 0 ≤ M_bdry)
    (hg_bd : ∀ u_in, |g u_in| ≤ Mg)
    (hbd_bd : ∀ u_in, |domBdryActionDiff4D s M D W₀ W₁ u_in| ≤ M_bdry) :
    |duhamelIntMean G s β M D W₀ W₁ (t₁ + δ) g -
      duhamelIntMean G s β M D W₀ W₁ t₁ g| ≤
      2 * |δ| * |β| * Mg * M_bdry * Real.exp (|δ| * |β| * M_bdry) := by
  set μD := domLinkHaar4D G M D
  set w₁ := duhamelDomBoltzmann s β M D W₀ W₁ t₁
  set w₂ := duhamelDomBoltzmann s β M D W₀ W₁ (t₁ + δ)
  set c₁ := duhamelIntMean G s β M D W₀ W₁ t₁ g
  obtain ⟨hw₁_c, hZ₁_pos⟩ := sbag_duhamelBoltzmann_cont_pos G hs β M D W₀ W₁ t₁
  obtain ⟨hw₂_c, hZ₂_pos⟩ :=
    sbag_duhamelBoltzmann_cont_pos G hs β M D W₀ W₁ (t₁ + δ)
  have hc₁_bd : |c₁| ≤ Mg :=
    sbag_duhamelIntMean_abs_le G hs β M D W₀ W₁ t₁ hg hMg0 hg_bd
  have hw₂_nn : ∀ u_in, 0 ≤ w₂ u_in := fun _ ↦ by
    dsimp [w₂]; unfold duhamelDomBoltzmann wilsonBoltzmann4D
    exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have hw₁_rel : ∀ u_in, w₁ u_in =
      w₂ u_in * Real.exp (-(δ * β * domBdryActionDiff4D s M D W₀ W₁ u_in)) := by
    intro u_in
    dsimp [w₁, w₂]
    unfold duhamelDomBoltzmann
    rw [mul_assoc, ← Real.exp_add]
    congr 2; ring
  have hi_w₁ : Integrable w₁ μD := sbag_integrable_domLinkHaar4D M D w₁ hw₁_c
  have hi_w₂ : Integrable w₂ μD := sbag_integrable_domLinkHaar4D M D w₂ hw₂_c
  have hi_w₁g : Integrable (fun u_in ↦ w₁ u_in * g u_in) μD :=
    sbag_integrable_domLinkHaar4D M D (fun u_in ↦ w₁ u_in * g u_in) (hw₁_c.mul hg)
  have hi_w₂g : Integrable (fun u_in ↦ w₂ u_in * g u_in) μD :=
    sbag_integrable_domLinkHaar4D M D (fun u_in ↦ w₂ u_in * g u_in) (hw₂_c.mul hg)
  have hdiff_c : Continuous (fun u_in ↦ (w₂ u_in - w₁ u_in) * (g u_in - c₁)) :=
    (hw₂_c.sub hw₁_c).mul (hg.sub continuous_const)
  have hi_diff : Integrable (fun u_in ↦ (w₂ u_in - w₁ u_in) * (g u_in - c₁)) μD :=
    sbag_integrable_domLinkHaar4D M D _ hdiff_c
  have hzero₁ : ∫ u_in, w₁ u_in * (g u_in - c₁) ∂μD = 0 := by
    have hpt : (fun u_in ↦ w₁ u_in * (g u_in - c₁)) =
        fun u_in ↦ w₁ u_in * g u_in - w₁ u_in * c₁ := by funext u_in; ring
    rw [hpt, MeasureTheory.integral_sub hi_w₁g (hi_w₁.mul_const c₁),
      MeasureTheory.integral_mul_const]
    dsimp [c₁, duhamelIntMean, w₁, μD]
    rw [mul_div_cancel₀ _ hZ₁_pos.ne', sub_self]
  have hident : duhamelIntMean G s β M D W₀ W₁ (t₁ + δ) g - c₁ =
      (∫ u_in, (w₂ u_in - w₁ u_in) * (g u_in - c₁) ∂μD) /
        (∫ u_in, w₂ u_in ∂μD) := by
    have hpt : (fun u_in ↦ (w₂ u_in - w₁ u_in) * (g u_in - c₁)) =
        fun u_in ↦ (w₂ u_in * g u_in - w₂ u_in * c₁) - w₁ u_in * (g u_in - c₁) := by
      funext u_in; ring
    have hi_sub2 : Integrable (fun u_in ↦ w₂ u_in * g u_in - w₂ u_in * c₁) μD :=
      hi_w₂g.sub (hi_w₂.mul_const c₁)
    have hi_sub1 : Integrable (fun u_in ↦ w₁ u_in * (g u_in - c₁)) μD := by
      have hp1 : (fun u_in ↦ w₁ u_in * (g u_in - c₁)) =
          fun u_in ↦ w₁ u_in * g u_in - w₁ u_in * c₁ := by funext u_in; ring
      rw [hp1]; exact hi_w₁g.sub (hi_w₁.mul_const c₁)
    rw [hpt, MeasureTheory.integral_sub hi_sub2 hi_sub1, hzero₁, sub_zero,
      MeasureTheory.integral_sub hi_w₂g (hi_w₂.mul_const c₁),
      MeasureTheory.integral_mul_const]
    dsimp [duhamelIntMean, w₂, μD]
    field_simp [hZ₂_pos.ne']
  set K : ℝ := 2 * |δ| * |β| * Mg * M_bdry * Real.exp (|δ| * |β| * M_bdry)
  rw [hident, abs_div, abs_of_pos hZ₂_pos, div_le_iff₀ hZ₂_pos]
  calc |∫ u_in, (w₂ u_in - w₁ u_in) * (g u_in - c₁) ∂μD|
      ≤ ∫ u_in, |(w₂ u_in - w₁ u_in) * (g u_in - c₁)| ∂μD :=
        MeasureTheory.abs_integral_le_integral_abs
    _ ≤ ∫ u_in, w₂ u_in * K ∂μD := by
        refine MeasureTheory.integral_mono hi_diff.abs (hi_w₂.mul_const K) fun u_in ↦ ?_
        have hrew : w₂ u_in - w₁ u_in =
            w₂ u_in * (1 - Real.exp (-(δ * β * domBdryActionDiff4D s M D W₀ W₁ u_in))) := by
          rw [hw₁_rel u_in]; ring
        rw [hrew, abs_mul, abs_mul, abs_of_nonneg (hw₂_nn u_in)]
        have hx_le : |δ * β * domBdryActionDiff4D s M D W₀ W₁ u_in| ≤
            |δ| * |β| * M_bdry := by
          rw [abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_left (hbd_bd u_in) (mul_nonneg (abs_nonneg δ) (abs_nonneg β))
        have hexp_step : |1 - Real.exp (-(δ * β * domBdryActionDiff4D s M D W₀ W₁ u_in))| ≤
            (|δ| * |β| * M_bdry) * Real.exp (|δ| * |β| * M_bdry) :=
          (sbag_abs_one_sub_exp_neg_le _).trans
            (mul_le_mul hx_le (Real.exp_le_exp.mpr hx_le) (Real.exp_pos _).le (by positivity))
        have hg_step : |g u_in - c₁| ≤ 2 * Mg :=
          (abs_sub _ _).trans (by linarith [hg_bd u_in, hc₁_bd])
        have hprod : |1 - Real.exp (-(δ * β * domBdryActionDiff4D s M D W₀ W₁ u_in))| *
            |g u_in - c₁| ≤ K := by
          calc _ ≤ ((|δ| * |β| * M_bdry) * Real.exp (|δ| * |β| * M_bdry)) * (2 * Mg) :=
                mul_le_mul hexp_step hg_step (abs_nonneg _) (by positivity)
            _ = K := by dsimp [K]; ring
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hprod (hw₂_nn u_in)
    _ = K * ∫ u_in, w₂ u_in ∂μD := by rw [MeasureTheory.integral_mul_const, mul_comm]

private lemma sbag_duhamelIntMean_sub_zero_abs_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (M : ℕ) [NeZero M]
    (D : Finset (Site4D (cube4 M))) (W₀ W₁ : Link4D (cube4 M) → G) (t : ℝ)
    {g : (Subtype (domIntLinkPred M D) → G) → ℝ} (hg : Continuous g)
    {Mg M_bdry : ℝ} (hMg0 : 0 ≤ Mg) (hMb0 : 0 ≤ M_bdry)
    (hg_bd : ∀ u_in, |g u_in| ≤ Mg)
    (hbd_bd : ∀ u_in, |domBdryActionDiff4D s M D W₀ W₁ u_in| ≤ M_bdry) :
    |duhamelIntMean G s β M D W₀ W₁ t g -
      duhamelIntMean G s β M D W₀ W₁ 0 g| ≤
      2 * |t| * |β| * Mg * M_bdry := by
  have hn_bound : ∀ n : ℕ,
      |duhamelIntMean G s β M D W₀ W₁ t g -
        duhamelIntMean G s β M D W₀ W₁ 0 g| ≤
      2 * |t| * |β| * Mg * M_bdry *
        Real.exp (|t| * |β| * M_bdry / ((n : ℝ) + 1)) := by
    intro n
    set N_r : ℝ := (n : ℝ) + 1
    have hNr_pos : 0 < N_r := by dsimp [N_r]; positivity
    let f : ℕ → ℝ := fun k ↦
      duhamelIntMean G s β M D W₀ W₁ (((k : ℝ) / N_r) * t) g
    have hf0 : f 0 = duhamelIntMean G s β M D W₀ W₁ 0 g := by simp [f]
    have hfn : f (n + 1) = duhamelIntMean G s β M D W₀ W₁ t g := by
      dsimp [f]
      have h1 : ((n + 1 : ℕ) : ℝ) / N_r * t = t := by
        dsimp [N_r]; push_cast; field_simp [hNr_pos.ne']
      rw [h1]
    have htele : f (n + 1) - f 0 = ∑ k ∈ Finset.range (n + 1), (f (k + 1) - f k) :=
      (Finset.sum_range_sub f (n + 1)).symm
    rw [← hfn, ← hf0, htele]
    have hstep_k : ∀ k : ℕ,
        |f (k + 1) - f k| ≤
          (2 * |t| * |β| * Mg * M_bdry * Real.exp (|t| * |β| * M_bdry / N_r)) / N_r := by
      intro k
      have harg : (((k + 1 : ℕ) : ℝ) / N_r) * t =
          (((k : ℝ) / N_r) * t) + (t / N_r) := by push_cast; ring
      dsimp [f]
      rw [harg]
      have hs_k := sbag_duhamelIntMean_step_abs_le G hs β M D W₀ W₁
        (((k : ℝ) / N_r) * t) (t / N_r) hg hMg0 hMb0 hg_bd hbd_bd
      have habs_d : |t / N_r| = |t| / N_r := by rw [abs_div, abs_of_pos hNr_pos]
      rw [habs_d] at hs_k
      have heq1 : |t| / N_r * |β| * M_bdry = |t| * |β| * M_bdry / N_r := by ring
      have heq2 : 2 * (|t| / N_r) * |β| * Mg * M_bdry *
          Real.exp (|t| * |β| * M_bdry / N_r) =
          (2 * |t| * |β| * Mg * M_bdry *
            Real.exp (|t| * |β| * M_bdry / N_r)) / N_r := by ring
      rw [heq1, heq2] at hs_k
      exact hs_k
    calc |∑ k ∈ Finset.range (n + 1), (f (k + 1) - f k)|
        ≤ ∑ k ∈ Finset.range (n + 1), |f (k + 1) - f k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.range (n + 1),
            ((2 * |t| * |β| * Mg * M_bdry *
              Real.exp (|t| * |β| * M_bdry / N_r)) / N_r) :=
          Finset.sum_le_sum fun k _ ↦ hstep_k k
      _ = 2 * |t| * |β| * Mg * M_bdry * Real.exp (|t| * |β| * M_bdry / N_r) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          dsimp [N_r]; push_cast; field_simp [hNr_pos.ne']
  have hdiv_zero :
      Tendsto (fun n : ℕ ↦ (|t| * |β| * M_bdry) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hexp_one : Tendsto
      (fun n : ℕ ↦ 2 * |t| * |β| * Mg * M_bdry *
        Real.exp ((|t| * |β| * M_bdry) / ((n : ℝ) + 1)))
      atTop (𝓝 (2 * |t| * |β| * Mg * M_bdry * Real.exp 0)) :=
    ((Real.continuous_exp.tendsto 0).comp hdiv_zero).const_mul _
  rw [Real.exp_zero, mul_one] at hexp_one
  exact ge_of_tendsto hexp_one (Eventually.of_forall hn_bound)

/-- **`SBAG2c` (`duhamelDomCov_sub_zero_abs_le_sbag`):**
    **Exponential-Free Duhamel Covariance Variation Bound (`0` open hypotheses!):**
    `|duhamelDomCov ... t Phi psi - duhamelDomCov ... 0 Phi psi| <=
      6 * |t| * |beta| * M_Phi * M_psi * M_bdry`! -/
theorem duhamelDomCov_sub_zero_abs_le_sbag
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (M : ℕ) [NeZero M]
    (D : Finset (Site4D (cube4 M))) (W₀ W₁ : Link4D (cube4 M) → G) (t : ℝ)
    {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ)
    {ψ : (Subtype (domIntLinkPred M D) → G) → ℝ} (hψ : Continuous ψ)
    {M_Φ M_ψ M_bdry : ℝ} (hMΦ0 : 0 ≤ M_Φ) (hMψ0 : 0 ≤ M_ψ) (hMb0 : 0 ≤ M_bdry)
    (hΦ_bd : ∀ u_in, |Φ (patchDomLinks M D u_in W₀)| ≤ M_Φ)
    (hψ_bd : ∀ u_in, |ψ u_in| ≤ M_ψ)
    (hbd_bd : ∀ u_in, |domBdryActionDiff4D s M D W₀ W₁ u_in| ≤ M_bdry) :
    |duhamelDomCov G s β M D W₀ W₁ t Φ ψ -
      duhamelDomCov G s β M D W₀ W₁ 0 Φ ψ| ≤
      6 * |t| * |β| * M_Φ * M_ψ * M_bdry := by
  set φ₀ : (Subtype (domIntLinkPred M D) → G) → ℝ :=
    fun u_in ↦ Φ (patchDomLinks M D u_in W₀)
  have hφ₀_c : Continuous φ₀ := hΦ.comp (sbag_continuous_patch_uin M D W₀)
  set m₀ : ℝ := duhamelIntMean G s β M D W₀ W₁ 0 φ₀
  have hm₀_bd : |m₀| ≤ M_Φ :=
    sbag_duhamelIntMean_abs_le G hs β M D W₀ W₁ 0 hφ₀_c hMΦ0 hΦ_bd
  set g_prod : (Subtype (domIntLinkPred M D) → G) → ℝ :=
    fun u_in ↦ (φ₀ u_in - m₀) * ψ u_in
  have hg_c : Continuous g_prod := (hφ₀_c.sub continuous_const).mul hψ
  have hg_bd : ∀ u_in, |g_prod u_in| ≤ 2 * M_Φ * M_ψ := fun u_in ↦ by
    dsimp [g_prod]; rw [abs_mul]
    have h1 : |φ₀ u_in - m₀| ≤ 2 * M_Φ :=
      (abs_sub _ _).trans (by linarith [hΦ_bd u_in, hm₀_bd])
    calc |φ₀ u_in - m₀| * |ψ u_in|
        ≤ (2 * M_Φ) * M_ψ := mul_le_mul h1 (hψ_bd u_in) (abs_nonneg _) (by positivity)
      _ = 2 * M_Φ * M_ψ := by ring
  have hcov_eq : ∀ s_t : ℝ,
      duhamelDomCov G s β M D W₀ W₁ s_t Φ ψ =
        duhamelIntMean G s β M D W₀ W₁ s_t g_prod -
          (duhamelIntMean G s β M D W₀ W₁ s_t φ₀ - m₀) *
            duhamelIntMean G s β M D W₀ W₁ s_t ψ := by
    intro s_t
    obtain ⟨hw_c, hZ_pos⟩ := sbag_duhamelBoltzmann_cont_pos G hs β M D W₀ W₁ s_t
    have hi_fψ := sbag_integrable_domLinkHaar4D M D
      (fun u_in ↦ duhamelDomBoltzmann s β M D W₀ W₁ s_t u_in * (φ₀ u_in * ψ u_in))
      (hw_c.mul (hφ₀_c.mul hψ))
    have hi_ψ := sbag_integrable_domLinkHaar4D M D
      (fun u_in ↦ duhamelDomBoltzmann s β M D W₀ W₁ s_t u_in * ψ u_in)
      (hw_c.mul hψ)
    unfold duhamelDomCov duhamelDomExpect duhamelIntMean
    have hp : (fun u_in ↦ duhamelDomBoltzmann s β M D W₀ W₁ s_t u_in * g_prod u_in) =
        fun u_in ↦ duhamelDomBoltzmann s β M D W₀ W₁ s_t u_in * (φ₀ u_in * ψ u_in) -
          m₀ * (duhamelDomBoltzmann s β M D W₀ W₁ s_t u_in * ψ u_in) := by
      funext u_in; dsimp [g_prod]; ring
    rw [hp, MeasureTheory.integral_sub hi_fψ (hi_ψ.const_mul m₀),
      MeasureTheory.integral_const_mul]
    dsimp [φ₀]
    field_simp [hZ_pos.ne']
    ring
  have hdiff_id : duhamelDomCov G s β M D W₀ W₁ t Φ ψ -
      duhamelDomCov G s β M D W₀ W₁ 0 Φ ψ =
      (duhamelIntMean G s β M D W₀ W₁ t g_prod -
        duhamelIntMean G s β M D W₀ W₁ 0 g_prod) -
      (duhamelIntMean G s β M D W₀ W₁ t φ₀ - m₀) *
        duhamelIntMean G s β M D W₀ W₁ t ψ := by
    rw [hcov_eq t, hcov_eq 0]
    have hm0_def : duhamelIntMean G s β M D W₀ W₁ 0 φ₀ = m₀ := rfl
    rw [hm0_def]
    ring
  have hb1 := sbag_duhamelIntMean_sub_zero_abs_le G hs β M D W₀ W₁ t hg_c
    (by positivity : 0 ≤ 2 * M_Φ * M_ψ) hMb0 hg_bd hbd_bd
  have hb2 :=
    sbag_duhamelIntMean_sub_zero_abs_le G hs β M D W₀ W₁ t hφ₀_c hMΦ0 hMb0 hΦ_bd hbd_bd
  have hb3 := sbag_duhamelIntMean_abs_le G hs β M D W₀ W₁ t hψ hMψ0 hψ_bd
  rw [hdiff_id]
  calc |_ - _ * _|
      ≤ |duhamelIntMean G s β M D W₀ W₁ t g_prod -
          duhamelIntMean G s β M D W₀ W₁ 0 g_prod| +
        |(duhamelIntMean G s β M D W₀ W₁ t φ₀ - m₀) *
          duhamelIntMean G s β M D W₀ W₁ t ψ| := abs_sub _ _
    _ ≤ (2 * |t| * |β| * (2 * M_Φ * M_ψ) * M_bdry) +
        (2 * |t| * |β| * M_Φ * M_bdry) * M_ψ := by
        rw [abs_mul]
        exact add_le_add hb1 (mul_le_mul hb2 hb3 (abs_nonneg _) (by positivity))
    _ = 6 * |t| * |β| * M_Φ * M_ψ * M_bdry := by ring

/-- **`SBAG2d` (`domCondExpect_gaugeFixed_zeroEndpoint_and_three_betaSq_rem`):**
    **Gauge-Frame-Fixed `t = 0` Harmonic Endpoint + Sharp `3 * beta ^ 2` Quadratic Remainder
    (`§9CR.10(c)`, `0` open hypotheses, `0` seam-count factor!):**
    fixes the exterior gauge frame `W_gf := gaugeTransform4D γ W` **before** Duhamel interpolation
    (eliminating the `§9CR.6`--`§9CR.7` Haar-frame obstruction!), so `domCondExpect ... W -
    domCondExpect ... 1` deviates from `beta * duhamelDomCov ... 1 W_gf 0 Φ
    (domBdryActionCenteredDiff4D s M D W_gf)` by at most **`3 * beta ^ 2 * M_Φ * M_int_gf *
    M_bdry_gf`**! -/
theorem domCondExpect_gaugeFixed_zeroEndpoint_and_three_betaSq_rem
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (β : ℝ) {M : ℕ} [NeZero M] (D : Finset (Site4D (cube4 M)))
    {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ)
    (γ : Site4D (cube4 M) → G) (W : Link4D (cube4 M) → G)
    (hΦ_gi : ∀ U, Φ (gaugeTransform4D γ U) = Φ U)
    (hΦ_int : ∀ u_in : Subtype (domIntLinkPred M D) → G,
      Φ (patchDomLinks M D u_in (gaugeTransform4D γ W)) = Φ (patchDomLinks M D u_in 1))
    {M_Φ M_int_gf M_bdry_gf : ℝ}
    (hMΦ0 : 0 ≤ M_Φ) (hMint0 : 0 ≤ M_int_gf) (hMb0 : 0 ≤ M_bdry_gf)
    (hΦ_bd : ∀ u_in, |Φ (patchDomLinks M D u_in 1)| ≤ M_Φ)
    (hint_bd : ∀ u_in,
      |domBdryActionCenteredDiff4D s M D (gaugeTransform4D γ W) u_in| ≤ M_int_gf)
    (hbd_bd : ∀ u_in,
      |domBdryActionDiff4D s M D 1 (gaugeTransform4D γ W) u_in| ≤ M_bdry_gf) :
    |(domCondExpect G s β M D Φ W - domCondExpect G s β M D Φ 1) -
        β * duhamelDomCov G s β M D 1 (gaugeTransform4D γ W) 0 Φ
          (domBdryActionCenteredDiff4D s M D (gaugeTransform4D γ W))| ≤
      3 * β ^ 2 * M_Φ * M_int_gf * M_bdry_gf := by
  set W_gf := gaugeTransform4D γ W
  have hgf_eq := (domCondExpect_gaugeTransform4D hs hs_conj β D hΦ γ W).2 hΦ_gi
  rw [← hgf_eq]
  have hψ_c := sbag_continuous_domBdryActionCenteredDiff4D hs M D W_gf
  let g_cov : ℝ → ℝ := fun t ↦
    duhamelDomCov G s β M D 1 W_gf t Φ (domBdryActionCenteredDiff4D s M D W_gf)
  have hg_cont : Continuous g_cov := sbag_continuous_duhamelDomCov hs β D 1 W_gf hΦ hψ_c
  have hftc := duhamelDomExpect_ftc_signed_bdryAction hs β D 1 W_gf hΦ hΦ_int
  have hcent_int : (∫ t in (0 : ℝ)..1,
        duhamelDomCov G s β M D 1 W_gf t Φ (domBdryActionDiff4D s M D 1 W_gf)) =
      ∫ t in (0 : ℝ)..1, g_cov t :=
    intervalIntegral.integral_congr fun t _ ↦
      (duhamelDomCov_bdryAction_eq_centered hs β D W_gf t hΦ).1
  have hsub_int : (∫ t in (0 : ℝ)..1, g_cov t) - g_cov 0 =
      ∫ t in (0 : ℝ)..1, (g_cov t - g_cov 0) := by
    rw [intervalIntegral.integral_sub (hg_cont.intervalIntegrable 0 1)
      (intervalIntegrable_const (c := g_cov 0)), intervalIntegral.integral_const]
    simp
  have hrew : (domCondExpect G s β M D Φ W_gf - domCondExpect G s β M D Φ 1) -
      β * g_cov 0 = β * ∫ t in (0 : ℝ)..1, (g_cov t - g_cov 0) := by
    rw [hftc, hcent_int, ← mul_sub, hsub_int]
  change |(domCondExpect G s β M D Φ W_gf - domCondExpect G s β M D Φ 1) - β * g_cov 0| ≤ _
  rw [hrew, abs_mul]
  set C_lip : ℝ := 6 * |β| * M_Φ * M_int_gf * M_bdry_gf
  have hint_diff : IntervalIntegrable (fun t : ℝ ↦ |g_cov t - g_cov 0|) volume 0 1 :=
    (hg_cont.sub continuous_const).abs.intervalIntegrable 0 1
  have hint_lin : IntervalIntegrable (fun t : ℝ ↦ C_lip * t) volume 0 1 :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 1
  have hmono : (∫ t in (0 : ℝ)..1, |g_cov t - g_cov 0|) ≤
      ∫ t in (0 : ℝ)..1, C_lip * t := by
    refine intervalIntegral.integral_mono_on zero_le_one hint_diff hint_lin fun t ht ↦ ?_
    have ht0 : 0 ≤ t := ht.1
    have hcov := duhamelDomCov_sub_zero_abs_le_sbag G hs β M D 1 W_gf t hΦ hψ_c
      hMΦ0 hMint0 hMb0 hΦ_bd hint_bd hbd_bd
    rw [abs_of_nonneg ht0] at hcov
    calc |g_cov t - g_cov 0|
        ≤ 6 * t * |β| * M_Φ * M_int_gf * M_bdry_gf := hcov
      _ = C_lip * t := by dsimp [C_lip]; ring
  have habs_int : |∫ t in (0 : ℝ)..1, (g_cov t - g_cov 0)| ≤
      ∫ t in (0 : ℝ)..1, |g_cov t - g_cov 0| :=
    intervalIntegral.abs_integral_le_integral_abs zero_le_one
  have hlin_eval : (∫ t in (0 : ℝ)..1, C_lip * t) = C_lip * (1 / 2) := by
    rw [intervalIntegral.integral_const_mul, integral_id]
    ring
  have hint_le : |∫ t in (0 : ℝ)..1, (g_cov t - g_cov 0)| ≤ C_lip * (1 / 2) :=
    (habs_int.trans hmono).trans_eq hlin_eval
  calc |β| * |∫ t in (0 : ℝ)..1, (g_cov t - g_cov 0)|
      ≤ |β| * (C_lip * (1 / 2)) := mul_le_mul_of_nonneg_left hint_le (abs_nonneg β)
    _ = 3 * |β| ^ 2 * M_Φ * M_int_gf * M_bdry_gf := by dsimp [C_lip]; ring
    _ = 3 * β ^ 2 * M_Φ * M_int_gf * M_bdry_gf := by rw [sq_abs]

/-! ## Section 3 (`SBAG3`). Gauge-Frame-Fixed Seam-Count-Free & `hlf_span`-Free `hoffB` Welds -/

private lemma sbag_continuous_domCondExpect
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {M : ℕ} [NeZero M] (D : Finset (Site4D (cube4 M)))
    {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ) :
    Continuous (domCondExpect G s β M D Φ) := by
  have : IsProbabilityMeasure (domLinkHaar4D G M D) := by unfold domLinkHaar4D; infer_instance
  have hpatch : Continuous (fun p : (Link4D (cube4 M) → G) × (Subtype (domIntLinkPred M D) →
    G) ↦
      patchDomLinks M D p.2 p.1) := by
    refine continuous_pi fun e ↦ ?_
    unfold patchDomLinks
    by_cases he : domIntLinkPred M D e
    · simp only [he, ↓reduceDIte]
      exact (continuous_apply (⟨e, he⟩ : Subtype (domIntLinkPred M D))).comp continuous_snd
    · simp only [he, ↓reduceDIte]
      exact (continuous_apply e).comp continuous_fst
  have hB : Continuous (fun p : (Link4D (cube4 M) → G) × (Subtype (domIntLinkPred M D) → G) ↦
      wilsonBoltzmann4D s β (patchDomLinks M D p.2 p.1)) :=
    (continuous_wilsonBoltzmann4D G hs β).comp hpatch
  have hpart := continuous_parametric_integral_of_continuous (μ := domLinkHaar4D G M D)
    (f := fun (W : Link4D (cube4 M) → G) (u_in : Subtype (domIntLinkPred M D) → G) ↦
      wilsonBoltzmann4D s β (patchDomLinks M D u_in W)) hB isCompact_univ
  simp only [Measure.restrict_univ] at hpart
  have hnum := continuous_parametric_integral_of_continuous (μ := domLinkHaar4D G M D)
    (f := fun (W : Link4D (cube4 M) → G) (u_in : Subtype (domIntLinkPred M D) → G) ↦
      wilsonBoltzmann4D s β (patchDomLinks M D u_in W) * Φ (patchDomLinks M D u_in W))
    (hB.mul (hΦ.comp hpatch)) isCompact_univ
  simp only [Measure.restrict_univ] at hnum
  have hZ_ne : ∀ W : Link4D (cube4 M) → G,
      (∫ u_in, wilsonBoltzmann4D s β (patchDomLinks M D u_in W) ∂(domLinkHaar4D G M D)) ≠ 0
        := by
    intro W
    have h0 := (sbag_duhamelBoltzmann_cont_pos G hs β M D W W 0).2
    unfold duhamelDomBoltzmann at h0
    simpa only [zero_mul, Real.exp_zero, mul_one] using h0.ne'
  have heq : domCondExpect G s β M D Φ =
      fun W ↦ (∫ u_in, wilsonBoltzmann4D s β (patchDomLinks M D u_in W) *
          Φ (patchDomLinks M D u_in W) ∂(domLinkHaar4D G M D)) /
        (∫ u_in, wilsonBoltzmann4D s β (patchDomLinks M D u_in W) ∂(domLinkHaar4D G M D)) :=
    funext fun _ ↦ rfl
  rw [heq]
  exact hnum.div hpart hZ_ne

private lemma sbag_measurable_stopCondCentred
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β δ₀ : ℝ)
    {M R : ℕ} [NeZero M] (hR : 1 ≤ R) (hM : 4 * R + 4 ≤ M)
    (z : Site4D (cube4 M))
    (ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ)
    (hψ_cont : Continuous (ψ z)) :
    Measurable (stopCondCentred G s β δ₀ M z R ψ) := by
  classical
  have h1 : (fun U ↦ domCondExpect G s β M (roughStopDom s δ₀ M z R U) (ψ z) U) =
      fun U ↦ ∑ D : Finset (Site4D (cube4 M)),
        ({V | roughStopDom s δ₀ M z R V = D}).indicator
          (domCondExpect G s β M D (ψ z)) U := funext fun U ↦ by
    rw [Finset.sum_eq_single (roughStopDom s δ₀ M z R U)]
    · have hmem : U ∈ {V : Link4D (cube4 M) → G |
          roughStopDom s δ₀ M z R V = roughStopDom s δ₀ M z R U} := rfl
      rw [Set.indicator_of_mem hmem]
    · intro D _ hne
      have hnot : U ∉ {V : Link4D (cube4 M) → G | roughStopDom s δ₀ M z R V = D} :=
        fun h ↦ hne (Eq.symm h)
      rw [Set.indicator_of_notMem hnot]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hm : Measurable (fun U ↦
    domCondExpect G s β M (roughStopDom s δ₀ M z R U) (ψ z) U) := by
    rw [h1]
    exact Finset.measurable_sum Finset.univ fun D _ ↦
      (sbag_continuous_domCondExpect hs β D hψ_cont).measurable.indicator
        ((roughStopDom_stopping_and_shell_smallField hs δ₀ hR hM z).2.2.2.2.2.1 D)
  unfold stopCondCentred
  exact hm.sub measurable_const

private lemma sbag_ymExpect4D_indicator_le_const
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M : ℕ} [NeZero M]
    {E : Set (Link4D (cube4 M) → G)} (hE : MeasurableSet E)
    {f : (Link4D (cube4 M) → G) → ℝ} (hf_meas : Measurable f)
    {B : ℝ} (hB_nn : 0 ≤ B)
    (hf_nn : ∀ U ∈ E, 0 ≤ f U) (hf_le : ∀ U ∈ E, f U ≤ B) :
    ymExpect4D G s β (cube4 M) (E.indicator f) ≤ B := by
  have hBoltz_cont := continuous_wilsonBoltzmann4D G (N := cube4 M) hs β
  have hZ_pos := wilsonPartition4D_pos G hs β (cube4 M)
  have hint_R : Integrable (fun U : Link4D (cube4 M) → G ↦ wilsonBoltzmann4D s β U * B)
      (linkHaar4D G (cube4 M)) :=
    (hBoltz_cont.mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_L : Integrable (fun U : Link4D (cube4 M) → G ↦
      wilsonBoltzmann4D s β U * E.indicator f U) (linkHaar4D G (cube4 M)) := by
    refine hint_R.mono'
      (hBoltz_cont.aestronglyMeasurable.mul (hf_meas.indicator hE).aestronglyMeasurable)
      (Eventually.of_forall fun U ↦ ?_)
    have hw_pos := wilsonBoltzmann4D_pos s β U
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hw_pos]
    by_cases hU : U ∈ E
    · rw [Set.indicator_of_mem hU, abs_of_nonneg (hf_nn U hU)]
      exact mul_le_mul_of_nonneg_left (hf_le U hU) hw_pos.le
    · rw [Set.indicator_of_notMem hU, abs_zero, mul_zero]
      exact mul_nonneg hw_pos.le hB_nn
  have hmono : ymExpect4D G s β (cube4 M) (E.indicator f) ≤
      ymExpect4D G s β (cube4 M) (fun _ ↦ B) := by
    unfold ymExpect4D
    refine div_le_div_of_nonneg_right ?_ hZ_pos.le
    refine MeasureTheory.integral_mono hint_L hint_R fun U ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (wilsonBoltzmann4D_pos s β U).le
    by_cases hU : U ∈ E
    · rw [Set.indicator_of_mem hU]; exact hf_le U hU
    · rw [Set.indicator_of_notMem hU]; exact hB_nn
  exact hmono.trans_eq (WilsonTimeSymmetries4D.ymExpect4D_const G hs β (cube4 M) B)

private lemma sbag_ymExpect4D_indicator_le_const_mul_indicator
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M : ℕ} [NeZero M]
    {E : Set (Link4D (cube4 M) → G)} (hE : MeasurableSet E)
    {f g : (Link4D (cube4 M) → G) → ℝ} (hf_meas : Measurable f) (hg_meas : Measurable g)
    {K B_g : ℝ} (hK_nn : 0 ≤ K) (hBg_nn : 0 ≤ B_g)
    (hf_nn : ∀ U ∈ E, 0 ≤ f U) (hg_nn : ∀ U ∈ E, 0 ≤ g U)
    (hg_le : ∀ U ∈ E, g U ≤ B_g) (hfg : ∀ U ∈ E, f U ≤ K * g U) :
    ymExpect4D G s β (cube4 M) (E.indicator f) ≤
      K * ymExpect4D G s β (cube4 M) (E.indicator g) := by
  have hBoltz_cont := continuous_wilsonBoltzmann4D G (N := cube4 M) hs β
  have hZ_pos := wilsonPartition4D_pos G hs β (cube4 M)
  have hint_cap_g : Integrable (fun U : Link4D (cube4 M) → G ↦ wilsonBoltzmann4D s β U * B_g)
      (linkHaar4D G (cube4 M)) :=
    (hBoltz_cont.mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_cap_f : Integrable (fun U : Link4D (cube4 M) → G ↦
      wilsonBoltzmann4D s β U * (K * B_g)) (linkHaar4D G (cube4 M)) :=
    (hBoltz_cont.mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_g : Integrable (fun U : Link4D (cube4 M) → G ↦
      wilsonBoltzmann4D s β U * E.indicator g U) (linkHaar4D G (cube4 M)) := by
    refine hint_cap_g.mono'
      (hBoltz_cont.aestronglyMeasurable.mul (hg_meas.indicator hE).aestronglyMeasurable)
      (Eventually.of_forall fun U ↦ ?_)
    have hw_pos := wilsonBoltzmann4D_pos s β U
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hw_pos]
    by_cases hU : U ∈ E
    · rw [Set.indicator_of_mem hU, abs_of_nonneg (hg_nn U hU)]
      exact mul_le_mul_of_nonneg_left (hg_le U hU) hw_pos.le
    · rw [Set.indicator_of_notMem hU, abs_zero, mul_zero]
      exact mul_nonneg hw_pos.le hBg_nn
  have hint_f : Integrable (fun U : Link4D (cube4 M) → G ↦
      wilsonBoltzmann4D s β U * E.indicator f U) (linkHaar4D G (cube4 M)) := by
    refine hint_cap_f.mono'
      (hBoltz_cont.aestronglyMeasurable.mul (hf_meas.indicator hE).aestronglyMeasurable)
      (Eventually.of_forall fun U ↦ ?_)
    have hw_pos := wilsonBoltzmann4D_pos s β U
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hw_pos]
    by_cases hU : U ∈ E
    · rw [Set.indicator_of_mem hU, abs_of_nonneg (hf_nn U hU)]
      exact mul_le_mul_of_nonneg_left
        ((hfg U hU).trans (mul_le_mul_of_nonneg_left (hg_le U hU) hK_nn)) hw_pos.le
    · rw [Set.indicator_of_notMem hU, abs_zero, mul_zero]
      exact mul_nonneg hw_pos.le (mul_nonneg hK_nn hBg_nn)
  unfold ymExpect4D
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ hZ_pos.le
  rw [← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_mono hint_f (hint_g.const_mul K) fun U ↦ ?_
  have hw_nn := (wilsonBoltzmann4D_pos s β U).le
  by_cases hU : U ∈ E
  · simp only [Set.indicator_of_mem hU]
    have hm := mul_le_mul_of_nonneg_left (hfg U hU) hw_nn
    linarith
  · simp only [Set.indicator_of_notMem hU, mul_zero]; exact le_rfl

private lemma sbag_plaqCubeCellField_gaugeTransform4D
    {G : Type*} [Group G] {s : G → ℝ} (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    {M : ℕ} (x : Site4D (cube4 M)) (γ : Site4D (cube4 M) → G) (U : Link4D (cube4 M) → G) :
    plaqCubeCellField s x (gaugeTransform4D γ U) = plaqCubeCellField s x U := by
  unfold plaqCubeCellField
  congr 1
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [plaquetteHolonomy4D_gaugeTransform, hs_conj]

/-- **`SBAG3a` (`hmgf_shell_of_gaugeFixed_signedBdryAction_cov_and_coldWallShift`):**
    **`§9CR.10(c)`-Reconciled Gauge-Frame-Fixed Signed Boundary-Action `hmgf_shell` Discharge:**
    fixes an arbitrary exterior collar frame `γ_fix m R W` (`W_gf := gaugeTransform4D (γ_fix m R
    W)
    W`) **before** Duhamel interpolation (`domCondExpect ... D Φ_0 W = domCondExpect ... D Φ_0
    W_gf` by `SBAG1c`, requiring **no** measurability on `γ_fix`!), eliminating both the `3750`
    seam-count factor (`§9BZ.2`) and the Haar-frame obstruction (`§9CR.6`--`§9CR.7`). -/
theorem hmgf_shell_of_gaugeFixed_signedBdryAction_cov_and_coldWallShift
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf C_mgf C_dip C_lin C_cw M_ext δ₀ δ_uv : ℝ} (R₀ : ℕ)
    (hℓ : 0 < ℓ_conf) (hC_mgf : 1 ≤ C_mgf)
    (hC_lin : 0 ≤ C_lin) (hM_ext : 1 ≤ M_ext)
    (huv_le1 : δ_uv ≤ 1)
    {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop)
    {β_sc : ℕ → ℝ} (hβ_top : Tendsto β_sc atTop atTop)
    (γ_fix : ∀ m : ℕ, ℕ → (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc) →
      (Site4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc))
    (Φ_ext : ∀ m : ℕ, ℕ → (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc) → ℝ)
    (hΦ_ext_meas : ∀ (m R : ℕ), Measurable (Φ_ext m R))
    (hΦ_ext_bdd : ∀ (m R : ℕ), ∃ B_ext : ℝ,
      ∀ W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc, Φ_ext m R W ≤ B_ext)
    (hsigned_gf : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      max R₀ 1 < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ∀ W ∈ roughSpanGoodEvent F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R,
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |duhamelDomCov G_sc F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m)
          (roughStopDom F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W) 1
          (gaugeTransform4D (γ_fix m R W) W) t
          (plaqCubeCellField F_sc.wilsonPlaq 0)
          (domBdryActionDiff4D F_sc.wilsonPlaq (twoLoopTorusSide M₁ K m)
            (roughStopDom F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W) 1
            (gaugeTransform4D (γ_fix m R W) W))| ≤
          C_dip / ((β_sc m) ^ 2 * (R : ℝ) ^ 4) +
            (C_lin / (β_sc m * (R : ℝ) ^ 4)) * Φ_ext m R W)
    (hext_mgf : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      max R₀ 1 < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (Set.indicator (roughSpanGoodEvent F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R)
          (fun W ↦ Real.exp (((F_sc.c_R * C_mgf)⁻¹ * C_lin) * Φ_ext m R W))) ≤ M_ext)
    (hcw_shift : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      max R₀ 1 < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ∀ W ∈ roughSpanGoodEvent F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R,
        |domCondExpect G_sc F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m)
            (roughStopDom F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W)
            (plaqCubeCellField F_sc.wilsonPlaq 0) 1 -
          fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (plaqCubeCellField F_sc.wilsonPlaq)| ≤
          C_cw / (β_sc m * (R : ℝ) ^ 4)) :
    ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (Set.indicator (roughSpanGoodEvent F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R)
          (fun U ↦ Real.exp (((F_sc.c_R * C_mgf)⁻¹ * (R : ℝ) ^ 4) *
            |stopCondCentred G_sc F_sc.wilsonPlaq (β_sc m) δ₀ (twoLoopTorusSide M₁ K m) 0 R
              (plaqCubeCellField F_sc.wilsonPlaq) U|))) ≤
        max (2 * M_ext) (Real.exp (2 * (F_sc.c_R * C_mgf)⁻¹ *
          ((max R₀ 1 : ℕ) : ℝ) ^ 4)) := by
  have hM₁_pos : 0 < M₁ := Nat.pos_of_ne_zero (NeZero.ne M₁)
  have hcR : 0 < F_sc.c_R := F_sc.hc_R_pos
  have hs_cont : Continuous F_sc.wilsonPlaq := continuous_charPlaq G_sc F_sc.rep
  have hs_conj : ∀ h u : G_sc, F_sc.wilsonPlaq (h * u * h⁻¹) = F_sc.wilsonPlaq u :=
    fun h u ↦ charPlaq_conj G_sc F_sc.rep h u
  have ha_props := twoLoopSpacing_properties hℓ hM₁_pos
  have hIR := (twoLoopTorusSide_physical_ir hℓ hM₁_pos hK_top).2
  have hev_box : ∀ᶠ m : ℕ in atTop,
      (1 : ℝ) / 4 + 4 * twoLoopSpacing ℓ_conf M₁ m ≤
        (twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m := by
    have h4a : Tendsto (fun m ↦ (1 : ℝ) / 4 + 4 * twoLoopSpacing ℓ_conf M₁ m)
        atTop (𝓝 ((1 : ℝ) / 4)) := by
      have ht := (tendsto_const_nhds (x := (1 : ℝ) / 4)).add (ha_props.2.2.2.const_mul 4)
      rwa [mul_zero, add_zero] at ht
    filter_upwards [h4a.eventually (eventually_le_nhds (by norm_num : (1 : ℝ) / 4 < 1)),
      hIR.eventually (eventually_ge_atTop (1 : ℝ))] with m h1 h2
    linarith
  set K_num : ℝ := (F_sc.c_R * C_mgf)⁻¹ * (C_dip + C_cw)
  set c_tilt : ℝ := (F_sc.c_R * C_mgf)⁻¹ * C_lin
  have hinv_pos : 0 < (F_sc.c_R * C_mgf)⁻¹ := inv_pos.mpr (mul_pos hcR (by linarith))
  have hct_nn : 0 ≤ c_tilt := mul_nonneg hinv_pos.le hC_lin
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hev_rate : ∀ᶠ m : ℕ in atTop, K_num * (β_sc m)⁻¹ ≤ Real.log 2 := by
    have ht0 : Tendsto (fun m : ℕ ↦ K_num * (β_sc m)⁻¹) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using
        (tendsto_inv_atTop_zero.comp hβ_top).const_mul K_num
    exact ht0.eventually (eventually_le_nhds hlog2)
  set R_cut : ℕ := max R₀ 1
  set M_mgf : ℝ := max (2 * M_ext) (Real.exp (2 * (F_sc.c_R * C_mgf)⁻¹ * (R_cut : ℝ) ^ 4))
  have hM_nn : 0 ≤ M_mgf := (by linarith : (0 : ℝ) ≤ 2 * M_ext).trans (le_max_left _ _)
  filter_upwards [hβ_top.eventually_ge_atTop (1 : ℝ), hev_rate, hev_box,
    hsigned_gf, hext_mgf, hcw_shift]
    with m hβ1 hrate hbox hm_dip hm_ext hm_cw R hR1 hRa
  set M_m := twoLoopTorusSide M₁ K m
  have hβ_pos : 0 < β_sc m := by linarith
  have hRa16 : (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ 1 / 16 := hRa.trans (by linarith)
  have h4R4 : 4 * R + 4 ≤ M_m := by
    have hmul : ((4 * R + 4 : ℕ) : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤
        (M_m : ℝ) * twoLoopSpacing ℓ_conf M₁ m := by
      push_cast; linarith
    exact_mod_cast le_of_mul_le_mul_right hmul (ha_props.1 m)
  have hsdsm := roughStopDom_stopping_and_shell_smallField hs_cont δ₀ hR1 h4R4
    (0 : Site4D (cube4 M_m))
  have hG_meas : MeasurableSet (roughSpanGoodEvent F_sc.wilsonPlaq δ₀ M_m 0 R) :=
    hsdsm.2.2.2.2.1
  have hsc_meas : Measurable (stopCondCentred G_sc F_sc.wilsonPlaq (β_sc m) δ₀ M_m 0 R
      (plaqCubeCellField F_sc.wilsonPlaq)) :=
    sbag_measurable_stopCondCentred hs_cont (β_sc m) δ₀ hR1 h4R4 0
      (plaqCubeCellField F_sc.wilsonPlaq) (continuous_plaqCubeCellField hs_cont 0)
  have hf_meas : Measurable (fun U : Link4D (cube4 M_m) → G_sc ↦
      Real.exp (((F_sc.c_R * C_mgf)⁻¹ * (R : ℝ) ^ 4) *
        |stopCondCentred G_sc F_sc.wilsonPlaq (β_sc m) δ₀ M_m 0 R
          (plaqCubeCellField F_sc.wilsonPlaq) U|)) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul hsc_meas.abs)
  rcases le_or_gt R R_cut with hR_le | hR_gt
  · refine sbag_ymExpect4D_indicator_le_const hs_cont (β_sc m) hG_meas hf_meas hM_nn
      (fun U _ ↦ (Real.exp_pos _).le) fun W _ ↦ ?_
    have h2 := abs_stopCondCentred_le_two F_sc (β_sc m) δ₀ (0 : Site4D (cube4 M_m)) R W
    have hR4 : (R : ℝ) ^ 4 ≤ (R_cut : ℝ) ^ 4 :=
      pow_le_pow_left₀ (Nat.cast_nonneg R) (Nat.cast_le.mpr hR_le) 4
    have hexp_arg : ((F_sc.c_R * C_mgf)⁻¹ * (R : ℝ) ^ 4) *
          |stopCondCentred G_sc F_sc.wilsonPlaq (β_sc m) δ₀ M_m 0 R
            (plaqCubeCellField F_sc.wilsonPlaq) W| ≤
        2 * (F_sc.c_R * C_mgf)⁻¹ * (R_cut : ℝ) ^ 4 := by
      have h1 : ((F_sc.c_R * C_mgf)⁻¹ * (R : ℝ) ^ 4) *
            |stopCondCentred G_sc F_sc.wilsonPlaq (β_sc m) δ₀ M_m 0 R
              (plaqCubeCellField F_sc.wilsonPlaq) W| ≤
          ((F_sc.c_R * C_mgf)⁻¹ * (R_cut : ℝ) ^ 4) * 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hR4 hinv_pos.le) h2
          (abs_nonneg _) (mul_nonneg hinv_pos.le (pow_nonneg (Nat.cast_nonneg R_cut) 4))
      linarith
    exact (Real.exp_le_exp.mpr hexp_arg).trans (le_max_right _ _)
  · have hR2 : 2 ≤ R := by dsimp [R_cut] at hR_gt; omega
    have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
    obtain ⟨B_ext, hB_ext⟩ := hΦ_ext_bdd m R
    have hg_meas : Measurable (fun W : Link4D (cube4 M_m) → G_sc ↦
        Real.exp (c_tilt * Φ_ext m R W)) :=
      Real.continuous_exp.measurable.comp (measurable_const.mul (hΦ_ext_meas m R))
    have hpt_fg : ∀ W ∈ roughSpanGoodEvent F_sc.wilsonPlaq δ₀ M_m 0 R,
        Real.exp (((F_sc.c_R * C_mgf)⁻¹ * (R : ℝ) ^ 4) *
          |stopCondCentred G_sc F_sc.wilsonPlaq (β_sc m) δ₀ M_m 0 R
            (plaqCubeCellField F_sc.wilsonPlaq) W|) ≤
          2 * Real.exp (c_tilt * Φ_ext m R W) := fun W hW ↦ by
      set D := roughStopDom F_sc.wilsonPlaq δ₀ M_m 0 R W
      set W_gf := gaugeTransform4D (γ_fix m R W) W
      obtain ⟨hinner, _, _, _⟩ := hsdsm.2.2.2.1 W hW
      have hbdry := card_domBdryPlaqs_le_of_subset_ball hR1 h4R4 D
      have hΦ_int_gf : ∀ u_in : Subtype (domIntLinkPred M_m D) → G_sc,
          plaqCubeCellField F_sc.wilsonPlaq 0 (patchDomLinks M_m D u_in W_gf) =
            plaqCubeCellField F_sc.wilsonPlaq 0 (patchDomLinks M_m D u_in 1) := fun u_in ↦
        (hbdry.2 hR2 hinner).2 F_sc.wilsonPlaq u_in W_gf 1
      have hgf_eq := (domCondExpect_gaugeTransform4D hs_cont hs_conj (β_sc m) D
        (continuous_plaqCubeCellField hs_cont 0) (γ_fix m R W) W).2
        (sbag_plaqCubeCellField_gaugeTransform4D hs_conj 0 (γ_fix m R W))
      have hduh := domCondExpect_sub_coldWall_le_signed_bdryCov hs_cont (β_sc m) D
        (continuous_plaqCubeCellField hs_cont 0) W_gf hΦ_int_gf
        (hm_dip R hR_gt hRa W hW)
      rw [hgf_eq, abs_of_pos hβ_pos] at hduh
      have hduh_r : |domCondExpect G_sc F_sc.wilsonPlaq (β_sc m) M_m D
            (plaqCubeCellField F_sc.wilsonPlaq 0) W -
          domCondExpect G_sc F_sc.wilsonPlaq (β_sc m) M_m D
            (plaqCubeCellField F_sc.wilsonPlaq 0) 1| ≤
          C_dip / (β_sc m * (R : ℝ) ^ 4) +
            (C_lin / (R : ℝ) ^ 4) * Φ_ext m R W := by
        calc |domCondExpect G_sc F_sc.wilsonPlaq (β_sc m) M_m D
                (plaqCubeCellField F_sc.wilsonPlaq 0) W -
              domCondExpect G_sc F_sc.wilsonPlaq (β_sc m) M_m D
                (plaqCubeCellField F_sc.wilsonPlaq 0) 1|
            ≤ β_sc m * (C_dip / ((β_sc m) ^ 2 * (R : ℝ) ^ 4) +
                (C_lin / (β_sc m * (R : ℝ) ^ 4)) * Φ_ext m R W) := hduh
          _ = C_dip / (β_sc m * (R : ℝ) ^ 4) +
                (C_lin / (R : ℝ) ^ 4) * Φ_ext m R W := by
              field_simp [hβ_pos.ne', hR_pos.ne']
      have hcw_r := hm_cw R hR_gt hRa W hW
      have htot : |stopCondCentred G_sc F_sc.wilsonPlaq (β_sc m) δ₀ M_m 0 R
            (plaqCubeCellField F_sc.wilsonPlaq) W| ≤
          (C_dip + C_cw) / (β_sc m * (R : ℝ) ^ 4) +
            (C_lin / (R : ℝ) ^ 4) * Φ_ext m R W := by
        unfold stopCondCentred
        have hsplit : domCondExpect G_sc F_sc.wilsonPlaq (β_sc m) M_m D
              (plaqCubeCellField F_sc.wilsonPlaq 0) W -
            fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 M_m) (plaqCubeCellField F_sc.wilsonPlaq) =
          (domCondExpect G_sc F_sc.wilsonPlaq (β_sc m) M_m D
              (plaqCubeCellField F_sc.wilsonPlaq 0) W -
            domCondExpect G_sc F_sc.wilsonPlaq (β_sc m) M_m D
              (plaqCubeCellField F_sc.wilsonPlaq 0) 1) +
          (domCondExpect G_sc F_sc.wilsonPlaq (β_sc m) M_m D
              (plaqCubeCellField F_sc.wilsonPlaq 0) 1 -
            fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
              (plaqCubeCellField F_sc.wilsonPlaq)) := by ring
        change |domCondExpect G_sc F_sc.wilsonPlaq (β_sc m) M_m D
            (plaqCubeCellField F_sc.wilsonPlaq 0) W -
          fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
            (plaqCubeCellField F_sc.wilsonPlaq)| ≤ _
        rw [hsplit]
        have habs := abs_add_le
          (domCondExpect G_sc F_sc.wilsonPlaq (β_sc m) M_m D
            (plaqCubeCellField F_sc.wilsonPlaq 0) W -
            domCondExpect G_sc F_sc.wilsonPlaq (β_sc m) M_m D
              (plaqCubeCellField F_sc.wilsonPlaq 0) 1)
          (domCondExpect G_sc F_sc.wilsonPlaq (β_sc m) M_m D
            (plaqCubeCellField F_sc.wilsonPlaq 0) 1 -
            fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
              (plaqCubeCellField F_sc.wilsonPlaq))
        have hsum := add_le_add hduh_r hcw_r
        have hcomb : C_dip / (β_sc m * (R : ℝ) ^ 4) +
              (C_lin / (R : ℝ) ^ 4) * Φ_ext m R W +
              C_cw / (β_sc m * (R : ℝ) ^ 4) =
            (C_dip + C_cw) / (β_sc m * (R : ℝ) ^ 4) +
              (C_lin / (R : ℝ) ^ 4) * Φ_ext m R W := by
          field_simp [hβ_pos.ne', hR_pos.ne']; ring
        linarith
      have hprod_le : ((F_sc.c_R * C_mgf)⁻¹ * (R : ℝ) ^ 4) *
            |stopCondCentred G_sc F_sc.wilsonPlaq (β_sc m) δ₀ M_m 0 R
              (plaqCubeCellField F_sc.wilsonPlaq) W| ≤
          Real.log 2 + c_tilt * Φ_ext m R W := by
        calc ((F_sc.c_R * C_mgf)⁻¹ * (R : ℝ) ^ 4) *
              |stopCondCentred G_sc F_sc.wilsonPlaq (β_sc m) δ₀ M_m 0 R
                (plaqCubeCellField F_sc.wilsonPlaq) W|
            ≤ ((F_sc.c_R * C_mgf)⁻¹ * (R : ℝ) ^ 4) *
                ((C_dip + C_cw) / (β_sc m * (R : ℝ) ^ 4) +
                  (C_lin / (R : ℝ) ^ 4) * Φ_ext m R W) :=
              mul_le_mul_of_nonneg_left htot
                (mul_nonneg hinv_pos.le (pow_nonneg hR_pos.le 4))
          _ = K_num * (β_sc m)⁻¹ + c_tilt * Φ_ext m R W := by
              dsimp only [K_num, c_tilt]
              field_simp [hβ_pos.ne', hR_pos.ne']
          _ ≤ Real.log 2 + c_tilt * Φ_ext m R W := by linarith
      calc Real.exp (((F_sc.c_R * C_mgf)⁻¹ * (R : ℝ) ^ 4) *
              |stopCondCentred G_sc F_sc.wilsonPlaq (β_sc m) δ₀ M_m 0 R
                (plaqCubeCellField F_sc.wilsonPlaq) W|)
          ≤ Real.exp (Real.log 2 + c_tilt * Φ_ext m R W) := Real.exp_le_exp.mpr hprod_le
        _ = 2 * Real.exp (c_tilt * Φ_ext m R W) := by
            rw [Real.exp_add, Real.exp_log zero_lt_two]
    have hdom := sbag_ymExpect4D_indicator_le_const_mul_indicator hs_cont (β_sc m)
      hG_meas hf_meas hg_meas (by norm_num : (0 : ℝ) ≤ 2)
      (Real.exp_pos (c_tilt * max B_ext 0)).le
      (fun U _ ↦ (Real.exp_pos _).le) (fun U _ ↦ (Real.exp_pos _).le)
      (fun U _ ↦ Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left ((hB_ext U).trans (le_max_left _ _)) hct_nn))
      hpt_fg
    calc ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
            (Set.indicator (roughSpanGoodEvent F_sc.wilsonPlaq δ₀ M_m 0 R)
              (fun U ↦ Real.exp (((F_sc.c_R * C_mgf)⁻¹ * (R : ℝ) ^ 4) *
                |stopCondCentred G_sc F_sc.wilsonPlaq (β_sc m) δ₀ M_m 0 R
                  (plaqCubeCellField F_sc.wilsonPlaq) U|)))
        ≤ 2 * ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
            (Set.indicator (roughSpanGoodEvent F_sc.wilsonPlaq δ₀ M_m 0 R)
              (fun W ↦ Real.exp (c_tilt * Φ_ext m R W))) := hdom
      _ ≤ 2 * M_ext := mul_le_mul_of_nonneg_left (hm_ext R hR_gt hRa) (by norm_num)
      _ ≤ M_mgf := le_max_left _ _

/-- **`SBAG3b` (`hoffB_hlfFree_of_gaugeFixed_signedBdryAction_cov_and_coldWallShift`):**
    **`§9CR.10(c)`-Reconciled Seam-Count-Free & `hlf_span`-Free All-20-Families `hoffB` Weld:**
    welds `SBAG3a` directly into `RSGT3d` (`faithful_hoffB_hlfFree_of_stoppingDom_subexp_mgf`),
    concluding both linear-`k!` and `(k!)^2` quarter-box `hoffB` bounds with zero `hlf_span`
    premise, zero `3750` factor, zero raw-`W` Haar-frame obstruction, and zero unused binders. -/
theorem hoffB_hlfFree_of_gaugeFixed_signedBdryAction_cov_and_coldWallShift
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf C_mgf C_dip C_lin C_cw M_ext δ₀ δ_uv : ℝ} (R₀ : ℕ)
    (hℓ : 0 < ℓ_conf) (hC_mgf : 1 ≤ C_mgf)
    (hC_lin : 0 ≤ C_lin) (hM_ext : 1 ≤ M_ext)
    (hδ₀ : 0 < δ₀) (huv_pos : 0 < δ_uv) (huv_le1 : δ_uv ≤ 1)
    {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop)
    {β_sc : ℕ → ℝ} (hβ_top : Tendsto β_sc atTop atTop)
    (γ_fix : ∀ m : ℕ, ℕ → (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc) →
      (Site4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc))
    (Φ_ext : ∀ m : ℕ, ℕ → (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc) → ℝ)
    (hΦ_ext_meas : ∀ (m R : ℕ), Measurable (Φ_ext m R))
    (hΦ_ext_bdd : ∀ (m R : ℕ), ∃ B_ext : ℝ,
      ∀ W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc, Φ_ext m R W ≤ B_ext)
    (hsigned_gf : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      max R₀ 1 < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ∀ W ∈ roughSpanGoodEvent F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R,
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |duhamelDomCov G_sc F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m)
          (roughStopDom F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W) 1
          (gaugeTransform4D (γ_fix m R W) W) t
          (plaqCubeCellField F_sc.wilsonPlaq 0)
          (domBdryActionDiff4D F_sc.wilsonPlaq (twoLoopTorusSide M₁ K m)
            (roughStopDom F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W) 1
            (gaugeTransform4D (γ_fix m R W) W))| ≤
          C_dip / ((β_sc m) ^ 2 * (R : ℝ) ^ 4) +
            (C_lin / (β_sc m * (R : ℝ) ^ 4)) * Φ_ext m R W)
    (hext_mgf : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      max R₀ 1 < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (Set.indicator (roughSpanGoodEvent F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R)
          (fun W ↦ Real.exp (((F_sc.c_R * C_mgf)⁻¹ * C_lin) * Φ_ext m R W))) ≤ M_ext)
    (hcw_shift : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      max R₀ 1 < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ∀ W ∈ roughSpanGoodEvent F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R,
        |domCondExpect G_sc F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m)
            (roughStopDom F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W)
            (plaqCubeCellField F_sc.wilsonPlaq 0) 1 -
          fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (plaqCubeCellField F_sc.wilsonPlaq)| ≤
          C_cw / (β_sc m * (R : ℝ) ^ 4)) :
    ∃ C₀_F : ℝ, 1 ≤ C₀_F ∧
      (∀ (k : ℕ) {δ : ℝ}, 0 < δ →
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
          y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
          |siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (twoLoopSpacing ℓ_conf M₁ m)
            (faithfulRescaledCubeField F_sc
              (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
              (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤
            C₀_F ^ k * (Nat.factorial k : ℝ) * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) ∧
      (∀ (k : ℕ) {δ : ℝ}, 0 < δ →
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
          y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
          |siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (twoLoopSpacing ℓ_conf M₁ m)
            (faithfulRescaledCubeField F_sc
              (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
              (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤
            C₀_F ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) := by
  have hM_mgf : 1 ≤ max (2 * M_ext)
      (Real.exp (2 * (F_sc.c_R * C_mgf)⁻¹ * ((max R₀ 1 : ℕ) : ℝ) ^ 4)) :=
    (by linarith : (1 : ℝ) ≤ 2 * M_ext).trans (le_max_left _ _)
  have hmgf := hmgf_shell_of_gaugeFixed_signedBdryAction_cov_and_coldWallShift
    F_sc R₀ hℓ hC_mgf hC_lin hM_ext huv_le1 hK_top hβ_top
    γ_fix Φ_ext hΦ_ext_meas hΦ_ext_bdd hsigned_gf hext_mgf hcw_shift
  exact faithful_hoffB_hlfFree_of_stoppingDom_subexp_mgf
    F_sc hℓ hC_mgf hM_mgf hδ₀ huv_pos huv_le1 hK_top hβ_top hmgf

/-- **`SBAG3c` (`hoffB_hlfFree_of_combFixed_zeroEndpoint_and_covVariation`):**
    **`§9CR.10(c)` & `§9CS.5`-Reconciled Comb-Gauge-Fixed `t = 0` Harmonic Endpoint + Connected
    Cumulant Variation `hoffB` Weld (`0` `sup_{u_in}` envelopes!):**
    splits `domCondExpect ... D Φ_0 W - domCondExpect ... D Φ_0 1` at the explicit
    comb-gauge-fixed
    configuration `combFixedConfig4D M_m W` into:
    1. the `t = 0` cold-interior harmonic endpoint `duhamelDomCov ... 1 (combFixedConfig4D M_m W)
       0 Φ_0 (domBdryActionCenteredDiff4D ... (combFixedConfig4D M_m W))`, plus
    2. the Duhamel covariance variation `duhamelDomCov ... t - duhamelDomCov ... 0` (the integral of
       the connected 3-point cumulant between `0` and `∂D`, preserving **both** interior Boltzmann
       concentration `u_in ≈ 1` and `0 <-> ∂D` spatial cluster decay instead of taking
       `sup_{u_in}`
       envelopes!). -/
theorem hoffB_hlfFree_of_combFixed_zeroEndpoint_and_covVariation
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf C_mgf C_dip C_rem C_lin C_quad C_cw M_ext δ₀ δ_uv : ℝ} (R₀ : ℕ)
    (hℓ : 0 < ℓ_conf) (hC_mgf : 1 ≤ C_mgf)
    (hC_lin : 0 ≤ C_lin) (hC_quad : 0 ≤ C_quad) (hM_ext : 1 ≤ M_ext)
    (hδ₀ : 0 < δ₀) (huv_pos : 0 < δ_uv) (huv_le1 : δ_uv ≤ 1)
    {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop)
    {β_sc : ℕ → ℝ} (hβ_top : Tendsto β_sc atTop atTop)
    (Φ_lin Φ_quad : ∀ m : ℕ, ℕ → (Link4D (cube4 (twoLoopTorusSide M₁ K m)) →
      G_sc) → ℝ)
    (hΦ_lin_meas : ∀ (m R : ℕ), Measurable (Φ_lin m R))
    (hΦ_quad_meas : ∀ (m R : ℕ), Measurable (Φ_quad m R))
    (hΦ_lin_bdd : ∀ (m R : ℕ), ∃ B₁ : ℝ, ∀ W, Φ_lin m R W ≤ B₁)
    (hΦ_quad_bdd : ∀ (m R : ℕ), ∃ B₂ : ℝ, ∀ W, Φ_quad m R W ≤ B₂)
    (hzero_gf : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      max R₀ 1 < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ∀ W ∈ roughSpanGoodEvent F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R,
        |duhamelDomCov G_sc F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m)
          (roughStopDom F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W) 1
          (combFixedConfig4D (twoLoopTorusSide M₁ K m) W) 0
          (plaqCubeCellField F_sc.wilsonPlaq 0)
          (domBdryActionCenteredDiff4D F_sc.wilsonPlaq (twoLoopTorusSide M₁ K m)
            (roughStopDom F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W)
            (combFixedConfig4D (twoLoopTorusSide M₁ K m) W))| ≤
          C_dip / ((β_sc m) ^ 2 * (R : ℝ) ^ 4) +
            (C_lin / (β_sc m * (R : ℝ) ^ 4)) * Φ_lin m R W)
    (hvar_gf : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      max R₀ 1 < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ∀ W ∈ roughSpanGoodEvent F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R,
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |duhamelDomCov G_sc F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m)
            (roughStopDom F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W) 1
            (combFixedConfig4D (twoLoopTorusSide M₁ K m) W) t
            (plaqCubeCellField F_sc.wilsonPlaq 0)
            (domBdryActionCenteredDiff4D F_sc.wilsonPlaq (twoLoopTorusSide M₁ K m)
              (roughStopDom F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W)
              (combFixedConfig4D (twoLoopTorusSide M₁ K m) W)) -
          duhamelDomCov G_sc F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m)
            (roughStopDom F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W) 1
            (combFixedConfig4D (twoLoopTorusSide M₁ K m) W) 0
            (plaqCubeCellField F_sc.wilsonPlaq 0)
            (domBdryActionCenteredDiff4D F_sc.wilsonPlaq (twoLoopTorusSide M₁ K m)
              (roughStopDom F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W)
              (combFixedConfig4D (twoLoopTorusSide M₁ K m) W))| ≤
          C_rem / ((β_sc m) ^ 2 * (R : ℝ) ^ 4) +
            (C_quad / (β_sc m * (R : ℝ) ^ 4)) * Φ_quad m R W)
    (hext_mgf : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      max R₀ 1 < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (Set.indicator (roughSpanGoodEvent F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R)
          (fun W ↦ Real.exp ((F_sc.c_R * C_mgf)⁻¹ *
            (C_lin * Φ_lin m R W + C_quad * Φ_quad m R W)))) ≤
        M_ext)
    (hcw_shift : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      max R₀ 1 < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ∀ W ∈ roughSpanGoodEvent F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R,
        |domCondExpect G_sc F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m)
            (roughStopDom F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W)
            (plaqCubeCellField F_sc.wilsonPlaq 0) 1 -
          fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (plaqCubeCellField F_sc.wilsonPlaq)| ≤
          C_cw / (β_sc m * (R : ℝ) ^ 4)) :
    ∃ C₀_F : ℝ, 1 ≤ C₀_F ∧
      (∀ (k : ℕ) {δ : ℝ}, 0 < δ →
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
          y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
          |siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (twoLoopSpacing ℓ_conf M₁ m)
            (faithfulRescaledCubeField F_sc
              (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
              (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤
            C₀_F ^ k * (Nat.factorial k : ℝ) * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) ∧
      (∀ (k : ℕ) {δ : ℝ}, 0 < δ →
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
          y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
          |siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (twoLoopSpacing ℓ_conf M₁ m)
            (faithfulRescaledCubeField F_sc
              (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
              (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤
            C₀_F ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) := by
  have hs_cont : Continuous F_sc.wilsonPlaq := continuous_charPlaq G_sc F_sc.rep
  let Φ_tot : ∀ m : ℕ, ℕ → (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc) → ℝ :=
    fun m R W ↦ C_lin * Φ_lin m R W + C_quad * Φ_quad m R W
  have hΦ_tot_meas : ∀ (m R : ℕ), Measurable (Φ_tot m R) := fun m R ↦
    (measurable_const.mul (hΦ_lin_meas m R)).add (measurable_const.mul (hΦ_quad_meas m R))
  have hΦ_tot_bdd : ∀ (m R : ℕ), ∃ B_ext : ℝ, ∀ W, Φ_tot m R W ≤ B_ext :=
    fun m R ↦ by
    obtain ⟨B₁, hB₁⟩ := hΦ_lin_bdd m R
    obtain ⟨B₂, hB₂⟩ := hΦ_quad_bdd m R
    refine ⟨C_lin * max B₁ 0 + C_quad * max B₂ 0, fun W ↦ add_le_add
      (mul_le_mul_of_nonneg_left ((hB₁ W).trans (le_max_left _ _)) hC_lin)
      (mul_le_mul_of_nonneg_left ((hB₂ W).trans (le_max_left _ _)) hC_quad)⟩
  have hsigned : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      max R₀ 1 < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ∀ W ∈ roughSpanGoodEvent F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R,
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |duhamelDomCov G_sc F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m)
          (roughStopDom F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W) 1
          (gaugeTransform4D (torusSignedCombHolonomy4D (twoLoopTorusSide M₁ K m) W) W) t
          (plaqCubeCellField F_sc.wilsonPlaq 0)
          (domBdryActionDiff4D F_sc.wilsonPlaq (twoLoopTorusSide M₁ K m)
            (roughStopDom F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W) 1
            (gaugeTransform4D (torusSignedCombHolonomy4D (twoLoopTorusSide M₁ K m) W) W))| ≤
          (C_dip + C_rem) / ((β_sc m) ^ 2 * (R : ℝ) ^ 4) +
            (1 / (β_sc m * (R : ℝ) ^ 4)) * Φ_tot m R W := by
    filter_upwards [hβ_top.eventually_gt_atTop 0, hzero_gf, hvar_gf]
      with m hβ_pos hz hv R hR_gt hRa W hW t ht
    have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcf_def :
        gaugeTransform4D (torusSignedCombHolonomy4D (twoLoopTorusSide M₁ K m) W) W =
          combFixedConfig4D (twoLoopTorusSide M₁ K m) W := rfl
    rw [hcf_def]
    have hcent := (duhamelDomCov_bdryAction_eq_centered hs_cont (β_sc m)
      (roughStopDom F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W)
      (combFixedConfig4D (twoLoopTorusSide M₁ K m) W) t
      (continuous_plaqCubeCellField hs_cont 0)).1
    rw [hcent]
    set ct := duhamelDomCov G_sc F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m)
      (roughStopDom F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W) 1
      (combFixedConfig4D (twoLoopTorusSide M₁ K m) W) t
      (plaqCubeCellField F_sc.wilsonPlaq 0)
      (domBdryActionCenteredDiff4D F_sc.wilsonPlaq (twoLoopTorusSide M₁ K m)
        (roughStopDom F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W)
        (combFixedConfig4D (twoLoopTorusSide M₁ K m) W))
    set c0 := duhamelDomCov G_sc F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m)
      (roughStopDom F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W) 1
      (combFixedConfig4D (twoLoopTorusSide M₁ K m) W) 0
      (plaqCubeCellField F_sc.wilsonPlaq 0)
      (domBdryActionCenteredDiff4D F_sc.wilsonPlaq (twoLoopTorusSide M₁ K m)
        (roughStopDom F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W)
        (combFixedConfig4D (twoLoopTorusSide M₁ K m) W))
    have hsplit : ct = (ct - c0) + c0 := by ring
    rw [hsplit]
    have habs := abs_add_le (ct - c0) c0
    have h1 := hv R hR_gt hRa W hW t ht
    have h0 := hz R hR_gt hRa W hW
    have halg : C_rem / ((β_sc m) ^ 2 * (R : ℝ) ^ 4) +
          (C_quad / (β_sc m * (R : ℝ) ^ 4)) * Φ_quad m R W +
          (C_dip / ((β_sc m) ^ 2 * (R : ℝ) ^ 4) +
            (C_lin / (β_sc m * (R : ℝ) ^ 4)) * Φ_lin m R W) =
        (C_dip + C_rem) / ((β_sc m) ^ 2 * (R : ℝ) ^ 4) +
          (1 / (β_sc m * (R : ℝ) ^ 4)) * Φ_tot m R W := by
      dsimp only [Φ_tot]
      field_simp [hβ_pos.ne', hR_pos.ne']
      ring
    linarith
  have hext_one : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      max R₀ 1 < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (Set.indicator (roughSpanGoodEvent F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R)
          (fun W ↦ Real.exp (((F_sc.c_R * C_mgf)⁻¹ * 1) * Φ_tot m R W))) ≤ M_ext := by
    filter_upwards [hext_mgf] with m hm R hR1 hRa
    have hfun : (fun W ↦ Real.exp (((F_sc.c_R * C_mgf)⁻¹ * 1) * Φ_tot m R W)) =
        fun W ↦ Real.exp ((F_sc.c_R * C_mgf)⁻¹ *
          (C_lin * Φ_lin m R W + C_quad * Φ_quad m R W)) := by
      funext W; rw [mul_one]
    rw [hfun]
    exact hm R hR1 hRa
  exact hoffB_hlfFree_of_gaugeFixed_signedBdryAction_cov_and_coldWallShift
    F_sc R₀ hℓ hC_mgf zero_le_one hM_ext hδ₀ huv_pos huv_le1 hK_top hβ_top
    (fun m _ W ↦ torusSignedCombHolonomy4D (twoLoopTorusSide M₁ K m) W)
    Φ_tot hΦ_tot_meas hΦ_tot_bdd hsigned hext_one hcw_shift

/-! ## Section 4 (`SBAG4`). `SU(2)` / `SU(3)` Pure-Gauge Frame Vanishing & Oddness Checks -/

/-- Canonical `SU(2)` Wilson plaquette character `su2FaithfulCarrierRSGT.wilsonPlaq`. -/
abbrev sbagSu2Plaq : SU2Group → ℝ := su2FaithfulCarrierRSGT.wilsonPlaq

/-- Canonical `SU(3)` faithful gauge carrier `sunFaithfulGaugeCarrier 3`. -/
abbrev sbagSu3Carrier : FaithfulGaugeCarrier (SUNGroup 3) 3 :=
  sunFaithfulGaugeCarrier 3 (by decide)

/-- **`SBAG4` (`sbag_su2_su3_pureGauge_vanishing_and_oddness_checks`):**
    Concrete `Rule 15.6` verification on `SU2Group` and `SUNGroup 3` (`SU3Group`):
    1. Exact `domCondExpect` gauge invariance on `SU2Group` (`M = 16`, `torusInfBall4D 16 0 2`);
    2. Exact `§9CR.9` pure-gauge frame-inversion oddness
       `plaqBdryDuhamelInt ... 1 (gaugeTransform4D γ 1) ... p =
         -plaqBdryDuhamelInt ... 1 (gaugeTransform4D γ⁻¹ 1) ... p` on `SU2Group`;
    3. **Explicit `§9CR.10(c)` & `§9CS.5` Comb-Gauge Pure-Gauge Verification:** for **every** site
       function `g : Site4D (cube4 16) → SU2Group`, `combFixedConfig4D 16 (gaugeTransform4D g 1) =
       1`, collapsing `domBdryActionDiff4D` and `domBdryActionCenteredDiff4D` to **exact zero (`=
       0`)** without needing `g⁻¹` as an external oracle, plus `beta = 0` shift vanishing on
       `SUNGroup 3`! -/
theorem sbag_su2_su3_pureGauge_vanishing_and_oddness_checks
    (β : ℝ) (g γ : Site4D (cube4 16) → SU2Group)
    (W₂ : Link4D (cube4 16) → SU2Group)
    (W₃ : Link4D (cube4 16) → SUNGroup 3)
    (p : Plaquette4D (cube4 16))
    (u_in : Subtype (domIntLinkPred 16 (torusInfBall4D 16 0 2)) → SU2Group) :
    domCondExpect SU2Group sbagSu2Plaq β 16 (torusInfBall4D 16 0 2)
        (plaqCubeCellField sbagSu2Plaq 0) (gaugeTransform4D γ W₂) =
      domCondExpect SU2Group sbagSu2Plaq β 16 (torusInfBall4D 16 0 2)
        (plaqCubeCellField sbagSu2Plaq 0) W₂ ∧
    plaqBdryDuhamelInt SU2Group sbagSu2Plaq β 16 (torusInfBall4D 16 0 2) 1 (gaugeTransform4D γ 1)
        (plaqCubeCellField sbagSu2Plaq 0) p =
      -plaqBdryDuhamelInt SU2Group sbagSu2Plaq β 16 (torusInfBall4D 16 0 2) 1
        (gaugeTransform4D γ⁻¹ 1) (plaqCubeCellField sbagSu2Plaq 0) p ∧
    combFixedConfig4D 16 (gaugeTransform4D g (1 : Link4D (cube4 16) → SU2Group)) = 1 ∧
    domBdryActionDiff4D sbagSu2Plaq 16 (torusInfBall4D 16 0 2) 1
        (combFixedConfig4D 16 (gaugeTransform4D g 1)) u_in = 0 ∧
    domBdryActionCenteredDiff4D sbagSu2Plaq 16 (torusInfBall4D 16 0 2)
        (combFixedConfig4D 16 (gaugeTransform4D g 1)) u_in = 0 ∧
    domCondExpect (SUNGroup 3) sbagSu3Carrier.wilsonPlaq 0 16 (torusInfBall4D 16 0 2)
        (plaqCubeCellField sbagSu3Carrier.wilsonPlaq 0) W₃ -
      domCondExpect (SUNGroup 3) sbagSu3Carrier.wilsonPlaq 0 16 (torusInfBall4D 16 0 2)
        (plaqCubeCellField sbagSu3Carrier.wilsonPlaq 0) 1 = 0 := by
  have hs2_c : Continuous sbagSu2Plaq :=
    continuous_charPlaq SU2Group su2FaithfulCarrierRSGT.rep
  have hs2_conj : ∀ h u : SU2Group, sbagSu2Plaq (h * u * h⁻¹) = sbagSu2Plaq u :=
    fun h u ↦ charPlaq_conj SU2Group su2FaithfulCarrierRSGT.rep h u
  have hs3_c : Continuous sbagSu3Carrier.wilsonPlaq :=
    continuous_charPlaq (SUNGroup 3) sbagSu3Carrier.rep
  have hbdry := card_domBdryPlaqs_le_of_subset_ball (M := 16) (R := 2) (by decide) (by decide)
    (torusInfBall4D 16 0 2)
  have hinner : ∀ u : Site4D (cube4 16), torusInfDist 16 0 u < 2 →
      u ∈ torusInfBall4D 16 0 2 :=
    fun u hu ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩
  have hΦ2_gi : ∀ (h : Site4D (cube4 16) → SU2Group) (U : Link4D (cube4 16) → SU2Group),
      plaqCubeCellField sbagSu2Plaq 0 (gaugeTransform4D h U) =
        plaqCubeCellField sbagSu2Plaq 0 U :=
    fun h U ↦ sbag_plaqCubeCellField_gaugeTransform4D hs2_conj 0 h U
  have hgi_cond := (domCondExpect_gaugeTransform4D hs2_c hs2_conj β (torusInfBall4D 16 0 2)
    (continuous_plaqCubeCellField hs2_c 0) γ W₂).2 (hΦ2_gi γ)
  have hodd := (plaqBdryDuhamelInt_swap_and_pureGauge_inv_odd hs2_c hs2_conj β
    (torusInfBall4D 16 0 2) (continuous_plaqCubeCellField hs2_c 0) p).2 hΦ2_gi γ
    (fun V₀ V₁ u ↦ (hbdry.2 (by decide) hinner).2 sbagSu2Plaq u V₁ V₀)
  have hcomb_pure := (combFixedConfig4D_continuous_pureGauge_one_and_gauge_invariance
    hs2_c hs2_conj β (torusInfBall4D 16 0 2) (continuous_plaqCubeCellField hs2_c 0)
    hΦ2_gi).2.2.2.1 g
  have hbd0 : domBdryActionDiff4D sbagSu2Plaq 16 (torusInfBall4D 16 0 2) 1
      (combFixedConfig4D 16 (gaugeTransform4D g 1)) u_in = 0 := by
    rw [hcomb_pure]; unfold domBdryActionDiff4D
    exact Finset.sum_eq_zero fun _ _ ↦ sub_self _
  have hcent0 : domBdryActionCenteredDiff4D sbagSu2Plaq 16 (torusInfBall4D 16 0 2)
      (combFixedConfig4D 16 (gaugeTransform4D g 1)) u_in = 0 := by
    rw [hcomb_pure]
    exact (duhamelDomCov_bdryAction_eq_centered hs2_c β (torusInfBall4D 16 0 2) 1 0
      (continuous_plaqCubeCellField hs2_c 0)).2.1 u_in
  have hz3 := duhamelDomExpect_ftc_signed_bdryAction hs3_c 0 (torusInfBall4D 16 0 2) 1 W₃
    (continuous_plaqCubeCellField hs3_c 0)
    (fun u ↦ (hbdry.2 (by decide) hinner).2 sbagSu3Carrier.wilsonPlaq u W₃ 1)
  rw [zero_mul] at hz3
  exact ⟨hgi_cond, hodd, hcomb_pure, hbd0, hcent0, hz3⟩

end

end Aperanton.SignedBoundaryActionDuhamelAndGaussCancelHoffB4D
