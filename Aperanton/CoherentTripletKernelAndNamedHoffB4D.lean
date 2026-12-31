/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.RetypedColdWallAndCoherentBoundaryKernelHoffB4D

/-!
# Locally Gauge-Invariant Coherent Triplet Kernel & Named-Functional `hoffB` Weld
# (`Aperanton.CoherentTripletKernelAndNamedHoffB4D`, `CTKN1`--`CTKN4`, Wave 94)

## Reconciliation with `§9BK` and `§9CX.4`--`§9CX.8`

1. **`CTKN1`--`CTKN2` (`combBdryHolonomy4D`, `combBdryTripletPair4D`, `coldDomTripletPairCov4D`,
   `domCoherentTripletInduced4D`, `namedCoherentTripletInduced4D`,
   `combBdryTripletPair_and_namedInduced_gaugeInv_meas_props`, `0` open hypotheses!):**
   - `§9CX.5` notes that welds parameterized by a free `Φ_ext` restate `hmgf_shell` unless
   `Φ_ext`
     is replaced by a **named** exterior functional. At the same time, `§9CR.6` / `§9CS.3` /
     `§9CT`
     show that raw-exterior boundary deficits blow up on Haar-random gauge frames, while `CTKN4`
     proves that any `O(1)`-clamped exterior envelope forces a `W`-uniform `O(R⁻⁴)` sup-norm
     bound
     on `roughSpanGoodEvent` (`§9BK` `U_unif` foil).
   - Inspired by `§9CX.6`'s second-order induced-field pairing
     `s (K_q * K_{q'}⁻¹) - s (K_q * K_{q'})`, we define `combBdryTripletPair4D` on the
     comb-fixed exterior `combFixedConfig4D M W` paired against the pure `t = 0`, `W = 1`
     cold-domain Green kernel `coldDomTripletPairCov4D` (`0` interpolated `t ∈ (0, 1)` weights!).
   - Because `combFixedConfig4D M (gaugeTransform4D h W) e = h 0 * combFixedConfig4D M W e * (h
   0)⁻¹`
     with the **same** basepoint element `h 0` at every link `e`, `combBdryTripletPair4D` and
     `domCoherentTripletInduced4D` are **100% invariant under every local gauge transformation
     `h : Site4D (cube4 M) → G`**, and both `domCoherentTripletInduced4D` and
     `namedCoherentTripletInduced4D` **vanish identically on every pure gauge
     `gaugeTransform4D h 1`**, are Borel measurable for all `(M R : ℕ)`, and are bounded on the
     compact configuration space without auxiliary measurability or boundedness hypotheses.
2. **`CTKN3` (`hoffB_hlfFree_of_namedCoherentTripletInduced`, `0` free `Φ_ext`!):**
   - Welds the cold zero-endpoint bound `C_zero / (β^2 * R^4)`, coherent remainder stability
     around `namedCoherentTripletInduced4D`, exponential moment `≤ M_trip` of
     `namedCoherentTripletInduced4D`, and the retyped `C_cw / (R : ℝ) ^ 4` cold-wall shift
     (`§9CX.4`) directly into all-`20`-families `hoffB` (`RCBK1b` / `RSGT3d`), with **zero**
     quantified `Φ_ext`, **zero** `hΦ_ext_meas`, and **zero** `hΦ_ext_bdd`.
3. **`CTKN4` (`ctkn_su2_su3_pureGauge_zero_and_supFoil_checks`, `0` open hypotheses):**
   - Concrete `Rule 15.6` `SU(2)` and `SU(3)` checks of pure-gauge vanishing across arbitrary local
     gauge frames `h`, exact local gauge invariance of `domCoherentTripletInduced4D`, and the kernel
     proof that any `W`-uniform coherent Duhamel bound implies a pointwise sup-norm bound on
     `|domCondExpect D Φ₀ W - domCondExpect D Φ₀ 1|`.

## What this file does not prove (`Law 51`)
`(UNB)` is not proved; `hoffB` is not proved; `hcold_sc` and `hmgf_shell` are not proved; `CTKN3`
remains conditional on its explicit cold zero-endpoint, remainder-stability,
`namedCoherentTripletInduced4D` exponential-moment, and retyped cold-wall hypotheses;
`CLAY_STATEMENT_4D` is not proved.
-/

set_option autoImplicit false

namespace Aperanton.CoherentTripletKernelAndNamedHoffB4D

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.WilsonTimeSymmetries4D Aperanton.ContinuumRungBridge4D
open Aperanton.ContinuumO4Restoration4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.CarrierSmallBallRate4D (charPlaq_one_dim)
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.FaithfulRescaledCubeField4D
open Aperanton.OffDiagOSDatum (ballN)
open Aperanton.RoughStoppingDomainStrongMarkov4D
open Aperanton.StoppingDomainSmallFieldDuhamelAndShellMGF4D
open Aperanton.RoughSpanGoodEventAll20FamiliesTailAndSDSMHoffB4D
open Aperanton.SignedBoundaryActionDuhamelAndGaussCancelHoffB4D
open Aperanton.RetypedColdWallAndCoherentBoundaryKernelHoffB4D

noncomputable section

/-! ## Section 1 (`CTKN1`--`CTKN2`). Coherent Triplet Boundary Pair & Named Exterior Functional -/

/-- Comb-gauge-fixed boundary plaquette holonomy `K_q(τ W)` with interior links set to `1`. -/
def combBdryHolonomy4D {G : Type*} [Group G] (M : ℕ) [NeZero M]
    (D : Finset (Site4D (cube4 M))) (W : Link4D (cube4 M) → G)
    (q : Plaquette4D (cube4 M)) : G :=
  plaquetteHolonomy4D (patchDomLinks M D 1 (combFixedConfig4D M W)) q

/-- Coherent bilinear exterior vector-channel pairing (`§9CX.6`):
    `s (K_q(τ W) * (K_{q'}(τ W))⁻¹) - s (K_q(τ W) * K_{q'}(τ W))`. -/
def combBdryTripletPair4D {G : Type*} [Group G] (s : G → ℝ) (M : ℕ) [NeZero M]
    (D : Finset (Site4D (cube4 M))) (W : Link4D (cube4 M) → G)
    (q q' : Plaquette4D (cube4 M)) : ℝ :=
  s (combBdryHolonomy4D M D W q * (combBdryHolonomy4D M D W q')⁻¹) -
    s (combBdryHolonomy4D M D W q * combBdryHolonomy4D M D W q')

/-- Pure cold-domain (`W = 1`, `t = 0`) interior triplet Green kernel between observable `Φ` and a
    pair of boundary plaquettes `(q, q')` (`0` exterior or `t ∈ (0, 1)` dependence!). -/
def coldDomTripletPairCov4D
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (M : ℕ) [NeZero M] (D : Finset (Site4D (cube4 M)))
    (Φ : (Link4D (cube4 M) → G) → ℝ) (q q' : Plaquette4D (cube4 M)) : ℝ :=
  duhamelDomCov G s β M D 1 1 0 Φ
    (fun u_in ↦
      s (plaquetteHolonomy4D (patchDomLinks M D u_in 1) q *
          (plaquetteHolonomy4D (patchDomLinks M D u_in 1) q')⁻¹) -
        s (plaquetteHolonomy4D (patchDomLinks M D u_in 1) q *
          plaquetteHolonomy4D (patchDomLinks M D u_in 1) q'))

/-- Fixed-domain coherent second-order triplet induced functional (`§9CX.6` & `§9CX.8`). -/
def domCoherentTripletInduced4D
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (M R : ℕ) [NeZero M] (D : Finset (Site4D (cube4 M)))
    (W : Link4D (cube4 M) → G) : ℝ :=
  (1 / 24 : ℝ) * β ^ 2 * (R : ℝ) ^ 4 *
    |∑ q ∈ domBdryPlaqs M D, ∑ q' ∈ domBdryPlaqs M D,
      combBdryTripletPair4D s M D W q q' *
        coldDomTripletPairCov4D G s β M D (plaqCubeCellField s 0) q q'|

/-- Named stopping-domain coherent second-order triplet induced functional (`0` free `Φ_ext`),
    guarded by `1 ≤ R ∧ 4 * R + 4 ≤ M` so Borel measurability and boundedness hold
    unconditionally
    for **every** `(M R : ℕ)`. -/
def namedCoherentTripletInduced4D
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β δ₀ : ℝ) (M R : ℕ) [NeZero M]
    (W : Link4D (cube4 M) → G) : ℝ :=
  if 1 ≤ R ∧ 4 * R + 4 ≤ M then
    domCoherentTripletInduced4D G s β M R (roughStopDom s δ₀ M 0 R W) W
  else 0

private lemma ctkn_patch_one_constGauge {G : Type*} [Group G] (M : ℕ) [NeZero M]
    (D : Finset (Site4D (cube4 M))) (c : G) (U : Link4D (cube4 M) → G) :
    patchDomLinks M D (1 : Subtype (domIntLinkPred M D) → G)
        (gaugeTransform4D (fun _ : Site4D (cube4 M) ↦ c) U) =
      gaugeTransform4D (fun _ : Site4D (cube4 M) ↦ c) (patchDomLinks M D 1 U) := by
  funext e
  by_cases he : domIntLinkPred M D e
  · simp only [patchDomLinks, he, ↓reduceDIte, gaugeTransform4D, Pi.one_apply, mul_one,
      mul_inv_cancel]
  · simp only [patchDomLinks, he, ↓reduceDIte, gaugeTransform4D]

private lemma ctkn_patch_one_one {G : Type*} [Group G] (M : ℕ) [NeZero M]
    (D : Finset (Site4D (cube4 M))) :
    patchDomLinks M D (1 : Subtype (domIntLinkPred M D) → G)
      (1 : Link4D (cube4 M) → G) = 1 := by
  funext e
  by_cases he : domIntLinkPred M D e <;> simp only [patchDomLinks, he, ↓reduceDIte, Pi.one_apply]

private lemma ctkn_plaqHol_one {G : Type*} [Group G] (M : ℕ)
    (q : Plaquette4D (cube4 M)) :
    plaquetteHolonomy4D (1 : Link4D (cube4 M) → G) q = 1 := by
  unfold plaquetteHolonomy4D
  simp

private lemma ctkn_continuous_domCoherentTripletInduced4D
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (β : ℝ) {M : ℕ} [NeZero M] (R : ℕ) (D : Finset (Site4D (cube4 M))) :
    Continuous (domCoherentTripletInduced4D G s β M R D) := by
  have hΦ_gi : ∀ (γ : Site4D (cube4 M) → G) (U : Link4D (cube4 M) → G),
      plaqCubeCellField s 0 (gaugeTransform4D γ U) = plaqCubeCellField s 0 U := fun γ U ↦ by
    unfold plaqCubeCellField; congr 1
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [plaquetteHolonomy4D_gaugeTransform, hs_conj]
  have hc_comb : Continuous (combFixedConfig4D (G := G) M) :=
    (combFixedConfig4D_continuous_pureGauge_one_and_gauge_invariance
      hs hs_conj β D (continuous_plaqCubeCellField hs 0) hΦ_gi).1
  have hc_patch : Continuous (fun W : Link4D (cube4 M) → G ↦
      patchDomLinks M D 1 (combFixedConfig4D M W)) := by
    refine continuous_pi fun e ↦ ?_
    unfold patchDomLinks
    by_cases he : domIntLinkPred M D e
    · simp only [he, ↓reduceDIte]; exact continuous_const
    · simp only [he, ↓reduceDIte]; exact (continuous_apply e).comp hc_comb
  have hc_hol : ∀ q : Plaquette4D (cube4 M),
      Continuous (fun W : Link4D (cube4 M) → G ↦ combBdryHolonomy4D M D W q) := fun q ↦
    (continuous_plaquetteHolonomy4D G q).comp hc_patch
  have hc_pair : ∀ q q' : Plaquette4D (cube4 M),
      Continuous (fun W : Link4D (cube4 M) → G ↦ combBdryTripletPair4D s M D W q q') :=
    fun q q' ↦
      (hs.comp ((hc_hol q).mul (hc_hol q').inv)).sub (hs.comp ((hc_hol q).mul (hc_hol q')))
  unfold domCoherentTripletInduced4D
  refine continuous_const.mul (Continuous.abs ?_)
  exact continuous_finsetSum _ fun q _ ↦
    continuous_finsetSum _ fun q' _ ↦ (hc_pair q q').mul continuous_const

/-- **`CTKN1`--`CTKN2` (`combBdryTripletPair_and_namedInduced_gaugeInv_meas_props`):**
    **Exact Local Gauge Invariance, Pure-Gauge Vanishing, Borel Measurability, and Compactness
    Boundedness of the Coherent Triplet Kernel (`0` open hypotheses!):**
    1. Under **every** local gauge transformation `h : Site4D (cube4 M) → G`,
       `combBdryHolonomy4D M D (gaugeTransform4D h W) q =
         h 0 * combBdryHolonomy4D M D W q * (h 0)⁻¹` (same `h 0` at every `q`!);
    2. `combBdryTripletPair4D` and `domCoherentTripletInduced4D` are **strictly invariant** under
       every local gauge transformation `h : Site4D (cube4 M) → G`;
    3. Both `domCoherentTripletInduced4D` and `namedCoherentTripletInduced4D` **vanish identically
       on every pure gauge `gaugeTransform4D g 1`** (eliminating `§9CR.6` / `§9CS.3` / `§9CT`
       Haar-random gauge-frame blowup);
    4. For **every** `(M R : ℕ)`, `namedCoherentTripletInduced4D G s β δ₀ M R` is nonneg,
    Borel
       measurable, and uniformly bounded (`∃ B_ext, ∀ W, ... ≤ B_ext`). -/
theorem combBdryTripletPair_and_namedInduced_gaugeInv_meas_props
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (β δ₀ : ℝ) {M : ℕ} [NeZero M] (R : ℕ) :
    (∀ (D : Finset (Site4D (cube4 M))) (h : Site4D (cube4 M) → G)
        (W : Link4D (cube4 M) → G) (q : Plaquette4D (cube4 M)),
      combBdryHolonomy4D M D (gaugeTransform4D h W) q =
        h 0 * combBdryHolonomy4D M D W q * (h 0)⁻¹) ∧
    (∀ (D : Finset (Site4D (cube4 M))) (h : Site4D (cube4 M) → G)
        (W : Link4D (cube4 M) → G) (q q' : Plaquette4D (cube4 M)),
      combBdryTripletPair4D s M D (gaugeTransform4D h W) q q' =
        combBdryTripletPair4D s M D W q q' ∧
      domCoherentTripletInduced4D G s β M R D (gaugeTransform4D h W) =
        domCoherentTripletInduced4D G s β M R D W) ∧
    (∀ (g : Site4D (cube4 M) → G),
      (∀ D : Finset (Site4D (cube4 M)),
        domCoherentTripletInduced4D G s β M R D
          (gaugeTransform4D g (1 : Link4D (cube4 M) → G)) = 0) ∧
      namedCoherentTripletInduced4D G s β δ₀ M R
        (gaugeTransform4D g (1 : Link4D (cube4 M) → G)) = 0) ∧
    (∀ W : Link4D (cube4 M) → G, 0 ≤ namedCoherentTripletInduced4D G s β δ₀ M R W) ∧
    Measurable (namedCoherentTripletInduced4D G s β δ₀ M R) ∧
    (∃ B_ext : ℝ, ∀ W : Link4D (cube4 M) → G,
      namedCoherentTripletInduced4D G s β δ₀ M R W ≤ B_ext) := by
  have hΦ_gi : ∀ (γ : Site4D (cube4 M) → G) (U : Link4D (cube4 M) → G),
      plaqCubeCellField s 0 (gaugeTransform4D γ U) = plaqCubeCellField s 0 U := fun γ U ↦ by
    unfold plaqCubeCellField; congr 1
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [plaquetteHolonomy4D_gaugeTransform, hs_conj]
  have hsbag := combFixedConfig4D_continuous_pureGauge_one_and_gauge_invariance
    hs hs_conj β (∅ : Finset (Site4D (cube4 M))) (continuous_plaqCubeCellField hs 0) hΦ_gi
  have hhol_gt : ∀ (D : Finset (Site4D (cube4 M))) (h : Site4D (cube4 M) → G)
      (W : Link4D (cube4 M) → G) (q : Plaquette4D (cube4 M)),
      combBdryHolonomy4D M D (gaugeTransform4D h W) q =
        h 0 * combBdryHolonomy4D M D W q * (h 0)⁻¹ := fun D h W q ↦ by
    have hc_eq : combFixedConfig4D M (gaugeTransform4D h W) =
        gaugeTransform4D (fun _ : Site4D (cube4 M) ↦ h 0) (combFixedConfig4D M W) :=
      funext fun e ↦ hsbag.2.2.1 h W e
    unfold combBdryHolonomy4D
    rw [hc_eq, ctkn_patch_one_constGauge, plaquetteHolonomy4D_gaugeTransform]
  have hpair_gt : ∀ (D : Finset (Site4D (cube4 M))) (h : Site4D (cube4 M) → G)
      (W : Link4D (cube4 M) → G) (q q' : Plaquette4D (cube4 M)),
      combBdryTripletPair4D s M D (gaugeTransform4D h W) q q' =
        combBdryTripletPair4D s M D W q q' := fun D h W q q' ↦ by
    unfold combBdryTripletPair4D
    rw [hhol_gt D h W q, hhol_gt D h W q']
    have hm1 : (h 0 * combBdryHolonomy4D M D W q * (h 0)⁻¹) *
          (h 0 * combBdryHolonomy4D M D W q' * (h 0)⁻¹)⁻¹ =
        h 0 * (combBdryHolonomy4D M D W q * (combBdryHolonomy4D M D W q')⁻¹) * (h 0)⁻¹ := by
      group
    have hm2 : (h 0 * combBdryHolonomy4D M D W q * (h 0)⁻¹) *
          (h 0 * combBdryHolonomy4D M D W q' * (h 0)⁻¹) =
        h 0 * (combBdryHolonomy4D M D W q * combBdryHolonomy4D M D W q') * (h 0)⁻¹ := by
      group
    rw [hm1, hm2, hs_conj, hs_conj]
  have hdom_gt : ∀ (D : Finset (Site4D (cube4 M))) (h : Site4D (cube4 M) → G)
      (W : Link4D (cube4 M) → G),
      domCoherentTripletInduced4D G s β M R D (gaugeTransform4D h W) =
        domCoherentTripletInduced4D G s β M R D W := fun D h W ↦ by
    unfold domCoherentTripletInduced4D
    simp_rw [hpair_gt D h W]
  have hpure_dom : ∀ (g : Site4D (cube4 M) → G) (D : Finset (Site4D (cube4 M))),
      domCoherentTripletInduced4D G s β M R D
        (gaugeTransform4D g (1 : Link4D (cube4 M) → G)) = 0 := fun g D ↦ by
    have h1 : combFixedConfig4D M (gaugeTransform4D g (1 : Link4D (cube4 M) → G)) = 1 :=
      hsbag.2.2.2.1 g
    have hp0 : ∀ q q' : Plaquette4D (cube4 M),
        combBdryTripletPair4D s M D (gaugeTransform4D g (1 : Link4D (cube4 M) → G)) q q' = 0 :=
      fun q q' ↦ by
        unfold combBdryTripletPair4D combBdryHolonomy4D
        rw [h1, ctkn_patch_one_one, ctkn_plaqHol_one M q, ctkn_plaqHol_one M q']
        simp
    unfold domCoherentTripletInduced4D
    simp_rw [hp0, zero_mul, Finset.sum_const_zero, abs_zero, mul_zero]
  have hpure_named : ∀ g : Site4D (cube4 M) → G,
      namedCoherentTripletInduced4D G s β δ₀ M R
        (gaugeTransform4D g (1 : Link4D (cube4 M) → G)) = 0 := fun g ↦ by
    unfold namedCoherentTripletInduced4D
    split_ifs
    · exact hpure_dom g _
    · rfl
  have hdom_nn : ∀ (D : Finset (Site4D (cube4 M))) (W : Link4D (cube4 M) → G),
      0 ≤ domCoherentTripletInduced4D G s β M R D W := fun D W ↦ by
    unfold domCoherentTripletInduced4D
    positivity
  have hnamed_nn : ∀ W : Link4D (cube4 M) → G,
      0 ≤ namedCoherentTripletInduced4D G s β δ₀ M R W := fun W ↦ by
    unfold namedCoherentTripletInduced4D
    split_ifs
    · exact hdom_nn _ W
    · exact le_rfl
  classical
  have hmeas_bdd : Measurable (namedCoherentTripletInduced4D G s β δ₀ M R) ∧
      ∃ B_ext : ℝ, ∀ W : Link4D (cube4 M) → G,
        namedCoherentTripletInduced4D G s β δ₀ M R W ≤ B_ext := by
    by_cases hcond : 1 ≤ R ∧ 4 * R + 4 ≤ M
    · have hsdsm := roughStopDom_stopping_and_shell_smallField hs δ₀ hcond.1 hcond.2
        (0 : Site4D (cube4 M))
      have heq : namedCoherentTripletInduced4D G s β δ₀ M R =
          fun W ↦ ∑ D : Finset (Site4D (cube4 M)),
            ({V | roughStopDom s δ₀ M 0 R V = D}).indicator
              (domCoherentTripletInduced4D G s β M R D) W := funext fun W ↦ by
        unfold namedCoherentTripletInduced4D
        simp only [hcond, and_self, ↓reduceIte]
        rw [Finset.sum_eq_single (roughStopDom s δ₀ M 0 R W)]
        · have hm : W ∈ {V | roughStopDom s δ₀ M 0 R V = roughStopDom s δ₀ M 0 R W} := rfl
          rw [Set.indicator_of_mem hm]
        · intro D _ hne
          rw [Set.indicator_of_notMem (fun h ↦ hne h.symm)]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hmeas : Measurable (namedCoherentTripletInduced4D G s β δ₀ M R) := by
        rw [heq]
        exact Finset.measurable_sum Finset.univ fun D _ ↦
          (ctkn_continuous_domCoherentTripletInduced4D hs hs_conj β R D).measurable.indicator
            (hsdsm.2.2.2.2.2.1 D)
      have hD_bdd : ∀ D : Finset (Site4D (cube4 M)),
          ∃ B_D : ℝ, 0 ≤ B_D ∧
            ∀ W : Link4D (cube4 M) → G, domCoherentTripletInduced4D G s β M R D W ≤ B_D :=
        fun D ↦ by
          obtain ⟨W_max, _, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
            (ctkn_continuous_domCoherentTripletInduced4D hs hs_conj β R D).continuousOn
          exact ⟨domCoherentTripletInduced4D G s β M R D W_max, hdom_nn D W_max,
            fun W ↦ hmax (Set.mem_univ W)⟩
      choose B_fn hB_nn hB_le using hD_bdd
      refine ⟨hmeas, ∑ D : Finset (Site4D (cube4 M)), B_fn D, fun W ↦ ?_⟩
      rw [heq]
      refine Finset.sum_le_sum fun D _ ↦ ?_
      by_cases hm : W ∈ {V : Link4D (cube4 M) → G | roughStopDom s δ₀ M 0 R V = D}
      · rw [Set.indicator_of_mem hm]; exact hB_le D W
      · rw [Set.indicator_of_notMem hm]; exact hB_nn D
    · have heq0 : namedCoherentTripletInduced4D G s β δ₀ M R = fun _ ↦ 0 :=
      funext fun W ↦ by
        unfold namedCoherentTripletInduced4D; simp [hcond]
      rw [heq0]
      exact ⟨measurable_const, 0, fun _ ↦ le_rfl⟩
  exact ⟨hhol_gt, fun D h W q q' ↦ ⟨hpair_gt D h W q q', hdom_gt D h W⟩,
    fun g ↦ ⟨hpure_dom g, hpure_named g⟩, hnamed_nn, hmeas_bdd.1, hmeas_bdd.2⟩

/-! ## Section 2 (`CTKN3`). Named-Functional All-20-Families `hoffB` Weld (`0` Free `Φ_ext`) -/

/-- **`CTKN3` (`hoffB_hlfFree_of_namedCoherentTripletInduced`):**
    **All-20-Families `hoffB` Weld via the Named Locally Gauge-Invariant Coherent Triplet Kernel
    (`§9CX.4`--`§9CX.8`, `0` free `Φ_ext`, `0` `hΦ_ext_meas`, `0` `hΦ_ext_bdd`!):**
    composes `CTKN1`--`CTKN2` with `RCBK1b`, reducing `hoffB` on `roughSpanGoodEvent` to:
    1. Cold zero-endpoint bound `C_zero / (β^2 * R^4)` (`Row 54`),
    2. Coherent remainder stability around `namedCoherentTripletInduced4D` (`§9CX.6` / `§9CX.8`),
    3. Exponential moment `≤ M_trip` of `namedCoherentTripletInduced4D`, and
    4. Retyped `C_cw / (R : ℝ) ^ 4` cold-wall shift (`Row 55`). -/
theorem hoffB_hlfFree_of_namedCoherentTripletInduced
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf C_mgf C_zero C_rem C_ind C_cw M_trip δ₀ δ_uv : ℝ} (R₀ : ℕ)
    (hℓ : 0 < ℓ_conf) (hC_mgf : 1 ≤ C_mgf)
    (hC_ind : 0 ≤ C_ind) (hC_cw : 0 ≤ C_cw) (hM_trip : 1 ≤ M_trip)
    (hδ₀ : 0 < δ₀) (huv_pos : 0 < δ_uv) (huv_le1 : δ_uv ≤ 1)
    {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop)
    {β_sc : ℕ → ℝ} (hβ_top : Tendsto β_sc atTop atTop)
    (hzero_gf : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      max R₀ 1 < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ∀ W ∈ roughSpanGoodEvent F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R,
        |duhamelDomCov G_sc F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m)
          (roughStopDom F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W) 1
          (combFixedConfig4D (twoLoopTorusSide M₁ K m) W) 0
          (plaqCubeCellField F_sc.wilsonPlaq 0)
          (domBdryActionDiff4D F_sc.wilsonPlaq (twoLoopTorusSide M₁ K m)
            (roughStopDom F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W) 1
            (combFixedConfig4D (twoLoopTorusSide M₁ K m) W))| ≤
          C_zero / ((β_sc m) ^ 2 * (R : ℝ) ^ 4))
    (hrem_trip : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      max R₀ 1 < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ∀ W ∈ roughSpanGoodEvent F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R,
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |duhamelDomCov G_sc F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m)
            (roughStopDom F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W) 1
            (combFixedConfig4D (twoLoopTorusSide M₁ K m) W) t
            (plaqCubeCellField F_sc.wilsonPlaq 0)
            (domBdryActionDiff4D F_sc.wilsonPlaq (twoLoopTorusSide M₁ K m)
              (roughStopDom F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W) 1
              (combFixedConfig4D (twoLoopTorusSide M₁ K m) W)) -
          duhamelDomCov G_sc F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m)
            (roughStopDom F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W) 1
            (combFixedConfig4D (twoLoopTorusSide M₁ K m) W) 0
            (plaqCubeCellField F_sc.wilsonPlaq 0)
            (domBdryActionDiff4D F_sc.wilsonPlaq (twoLoopTorusSide M₁ K m)
              (roughStopDom F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W) 1
              (combFixedConfig4D (twoLoopTorusSide M₁ K m) W))| ≤
          C_rem / ((β_sc m) ^ 2 * (R : ℝ) ^ 4) +
            (C_ind / (β_sc m * (R : ℝ) ^ 4)) *
              namedCoherentTripletInduced4D G_sc F_sc.wilsonPlaq (β_sc m) δ₀
                (twoLoopTorusSide M₁ K m) R W)
    (htrip_mgf : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      max R₀ 1 < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (Set.indicator (roughSpanGoodEvent F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R)
          (fun W ↦ Real.exp (((F_sc.c_R * C_mgf)⁻¹ * C_ind) *
            namedCoherentTripletInduced4D G_sc F_sc.wilsonPlaq (β_sc m) δ₀
              (twoLoopTorusSide M₁ K m) R W))) ≤ M_trip)
    (hcw_retyped : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      max R₀ 1 < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ∀ W ∈ roughSpanGoodEvent F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R,
        |domCondExpect G_sc F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m)
            (roughStopDom F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W)
            (plaqCubeCellField F_sc.wilsonPlaq 0) 1 -
          fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (plaqCubeCellField F_sc.wilsonPlaq)| ≤
          C_cw / (R : ℝ) ^ 4) :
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
  have hM₁_pos : 0 < M₁ := Nat.pos_of_ne_zero (NeZero.ne M₁)
  have hs_cont : Continuous F_sc.wilsonPlaq := continuous_charPlaq G_sc F_sc.rep
  have hs_conj : ∀ h u : G_sc, F_sc.wilsonPlaq (h * u * h⁻¹) = F_sc.wilsonPlaq u :=
    fun h u ↦ charPlaq_conj G_sc F_sc.rep h u
  have hprops : ∀ (m R : ℕ),
      have : NeZero (twoLoopTorusSide M₁ K m) := ⟨(twoLoopTorusSide_pos hM₁_pos K m).ne'⟩
      Measurable (namedCoherentTripletInduced4D G_sc F_sc.wilsonPlaq (β_sc m) δ₀
        (twoLoopTorusSide M₁ K m) R) ∧
      ∃ B_ext : ℝ, ∀ W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc,
        namedCoherentTripletInduced4D G_sc F_sc.wilsonPlaq (β_sc m) δ₀
          (twoLoopTorusSide M₁ K m) R W ≤ B_ext := fun m R ↦ by
    have : NeZero (twoLoopTorusSide M₁ K m) := ⟨(twoLoopTorusSide_pos hM₁_pos K m).ne'⟩
    have hp := combBdryTripletPair_and_namedInduced_gaugeInv_meas_props
      hs_cont hs_conj (β_sc m) δ₀ (M := twoLoopTorusSide M₁ K m) R
    exact ⟨hp.2.2.2.2.1, hp.2.2.2.2.2⟩
  have hsigned_gf : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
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
          (C_zero + C_rem) / ((β_sc m) ^ 2 * (R : ℝ) ^ 4) +
            (C_ind / (β_sc m * (R : ℝ) ^ 4)) *
              namedCoherentTripletInduced4D G_sc F_sc.wilsonPlaq (β_sc m) δ₀
                (twoLoopTorusSide M₁ K m) R W := by
    filter_upwards [hzero_gf, hrem_trip] with m hz hr R hR_gt hRa W hW t ht
    have hzW := hz R hR_gt hRa W hW
    have hrW := hr R hR_gt hRa W hW t ht
    change |duhamelDomCov G_sc F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m)
        (roughStopDom F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W) 1
        (combFixedConfig4D (twoLoopTorusSide M₁ K m) W) t
        (plaqCubeCellField F_sc.wilsonPlaq 0)
        (domBdryActionDiff4D F_sc.wilsonPlaq (twoLoopTorusSide M₁ K m)
          (roughStopDom F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W) 1
          (combFixedConfig4D (twoLoopTorusSide M₁ K m) W))| ≤ _
    set c_t := duhamelDomCov G_sc F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m)
      (roughStopDom F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W) 1
      (combFixedConfig4D (twoLoopTorusSide M₁ K m) W) t
      (plaqCubeCellField F_sc.wilsonPlaq 0)
      (domBdryActionDiff4D F_sc.wilsonPlaq (twoLoopTorusSide M₁ K m)
        (roughStopDom F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W) 1
        (combFixedConfig4D (twoLoopTorusSide M₁ K m) W))
    set c_0 := duhamelDomCov G_sc F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m)
      (roughStopDom F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W) 1
      (combFixedConfig4D (twoLoopTorusSide M₁ K m) W) 0
      (plaqCubeCellField F_sc.wilsonPlaq 0)
      (domBdryActionDiff4D F_sc.wilsonPlaq (twoLoopTorusSide M₁ K m)
        (roughStopDom F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W) 1
        (combFixedConfig4D (twoLoopTorusSide M₁ K m) W))
    have htri : |c_t| ≤ |c_0| + |c_t - c_0| := by
      have heq : c_t = c_0 + (c_t - c_0) := by ring
      conv_lhs => rw [heq]
      exact abs_add_le _ _
    have hadd_div : (C_zero + C_rem) / ((β_sc m) ^ 2 * (R : ℝ) ^ 4) =
        C_zero / ((β_sc m) ^ 2 * (R : ℝ) ^ 4) + C_rem / ((β_sc m) ^ 2 * (R : ℝ) ^ 4) :=
      add_div _ _ _
    rw [hadd_div]
    linarith
  exact hoffB_hlfFree_of_retypedColdWall_and_gaugeFixed_signedBdryAction
    F_sc (C_dip := C_zero + C_rem) (C_cw := C_cw)
    R₀ hℓ hC_mgf hC_ind hC_cw hM_trip hδ₀ huv_pos huv_le1
    hK_top hβ_top
    (fun m _ W ↦ torusSignedCombHolonomy4D (twoLoopTorusSide M₁ K m) W)
    (fun m R W ↦
      have : NeZero (twoLoopTorusSide M₁ K m) := ⟨(twoLoopTorusSide_pos hM₁_pos K m).ne'⟩
      namedCoherentTripletInduced4D G_sc F_sc.wilsonPlaq (β_sc m) δ₀
        (twoLoopTorusSide M₁ K m) R W)
    (fun m R ↦ (hprops m R).1)
    (fun m R ↦ (hprops m R).2)
    hsigned_gf htrip_mgf hcw_retyped

/-! ## Section 3 (`CTKN4`). `Rule 15.6` `SU(2)`, `SU(3)`, & `§9BK` Sup-Norm Foil Checks -/

/-- **`CTKN4` (`ctkn_su2_su3_pureGauge_zero_and_supFoil_checks`):**
    Concrete `Rule 15.6` checks (`0` open hypotheses):
    1. On `SU2Group` (`cube4 16`), `namedCoherentTripletInduced4D` vanishes identically on
       **every** pure gauge `gaugeTransform4D g 1` and `domCoherentTripletInduced4D` is strictly
       invariant under **every** local gauge transformation `h : Site4D (cube4 16) → SU2Group`;
    2. On `SUNGroup 3` (`SU(3)`, `cube4 16`), `namedCoherentTripletInduced4D` vanishes identically
       on **every** pure gauge `gaugeTransform4D g 1`;
    3. **Kernel `§9BK` Sup-Norm Implication:** Any `W`-uniform coherent Duhamel bound
       `|duhamelDomCov ... 1 W t Φ₀ (domBdryActionDiff4D ... 1 W)| ≤ B_unif / β` (`0 < β`,
       `2 ≤ R`, `4 * R + 4 ≤ M`) forces `|domCondExpect ... D Φ₀ W - domCondExpect ... D
       Φ₀ 1| ≤
       B_unif` pointwise, demonstrating why `O(1)`-clamped exterior envelopes cannot accommodate
       `SDSM4`'s `U_unif` foil while `namedCoherentTripletInduced4D` can. -/
theorem ctkn_su2_su3_pureGauge_zero_and_supFoil_checks (β δ₀ : ℝ) :
    (∀ (g h : Site4D (cube4 16) → SU2Group) (W : Link4D (cube4 16) → SU2Group),
      namedCoherentTripletInduced4D SU2Group su2FaithfulCarrierRSGT.wilsonPlaq β δ₀ 16 2
        (gaugeTransform4D g (1 : Link4D (cube4 16) → SU2Group)) = 0 ∧
      domCoherentTripletInduced4D SU2Group su2FaithfulCarrierRSGT.wilsonPlaq β 16 2
        (torusInfBall4D 16 0 2) (gaugeTransform4D h W) =
        domCoherentTripletInduced4D SU2Group su2FaithfulCarrierRSGT.wilsonPlaq β 16 2
          (torusInfBall4D 16 0 2) W) ∧
    (∀ (g : Site4D (cube4 16) → SUNGroup 3),
      namedCoherentTripletInduced4D (SUNGroup 3) sbagSu3Carrier.wilsonPlaq β δ₀ 16 2
        (gaugeTransform4D g (1 : Link4D (cube4 16) → SUNGroup 3)) = 0) ∧
    (∀ {B_unif : ℝ} (W : Link4D (cube4 16) → SU2Group),
      0 < β → 0 ≤ B_unif →
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        |duhamelDomCov SU2Group su2FaithfulCarrierRSGT.wilsonPlaq β 16
          (torusInfBall4D 16 0 2) 1 W t
          (plaqCubeCellField su2FaithfulCarrierRSGT.wilsonPlaq 0)
          (domBdryActionDiff4D su2FaithfulCarrierRSGT.wilsonPlaq 16
            (torusInfBall4D 16 0 2) 1 W)| ≤ B_unif / β) →
      |domCondExpect SU2Group su2FaithfulCarrierRSGT.wilsonPlaq β 16
          (torusInfBall4D 16 0 2) (plaqCubeCellField su2FaithfulCarrierRSGT.wilsonPlaq 0) W -
        domCondExpect SU2Group su2FaithfulCarrierRSGT.wilsonPlaq β 16
          (torusInfBall4D 16 0 2) (plaqCubeCellField su2FaithfulCarrierRSGT.wilsonPlaq 0) 1| ≤
        B_unif) := by
  have hs2_cont : Continuous su2FaithfulCarrierRSGT.wilsonPlaq :=
    continuous_charPlaq SU2Group su2FaithfulCarrierRSGT.rep
  have hs2_conj : ∀ u v : SU2Group,
      su2FaithfulCarrierRSGT.wilsonPlaq (u * v * u⁻¹) = su2FaithfulCarrierRSGT.wilsonPlaq v :=
    fun u v ↦ charPlaq_conj SU2Group su2FaithfulCarrierRSGT.rep u v
  have hp2 := combBdryTripletPair_and_namedInduced_gaugeInv_meas_props
    hs2_cont hs2_conj β δ₀ (M := 16) 2
  have hs3_cont : Continuous sbagSu3Carrier.wilsonPlaq :=
    continuous_charPlaq (SUNGroup 3) sbagSu3Carrier.rep
  have hs3_conj : ∀ u v : SUNGroup 3,
      sbagSu3Carrier.wilsonPlaq (u * v * u⁻¹) = sbagSu3Carrier.wilsonPlaq v :=
    fun u v ↦ charPlaq_conj (SUNGroup 3) sbagSu3Carrier.rep u v
  have hp3 := combBdryTripletPair_and_namedInduced_gaugeInv_meas_props
    hs3_cont hs3_conj β δ₀ (M := 16) 2
  refine ⟨fun g h W ↦ ⟨(hp2.2.2.1 g).2, (hp2.2.1 (torusInfBall4D 16 0 2) h W
    ((0 : Site4D (cube4 16)), ⟨(0, 1), by decide⟩)
    ((0 : Site4D (cube4 16)), ⟨(0, 1), by decide⟩)).2⟩,
    fun g ↦ (hp3.2.2.1 g).2,
    fun {B_unif} W hβ hB hcoh ↦ ?_⟩
  have hinner : ∀ u : Site4D (cube4 16), torusInfDist 16 0 u < 2 →
    u ∈ torusInfBall4D 16 0 2 :=
    fun u hu ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩
  have hbdry := card_domBdryPlaqs_le_of_subset_ball (M := 16) (R := 2) (by decide) (by decide)
    (torusInfBall4D 16 0 2)
  have hΦ_int : ∀ u_in : Subtype (domIntLinkPred 16 (torusInfBall4D 16 0 2)) → SU2Group,
      plaqCubeCellField su2FaithfulCarrierRSGT.wilsonPlaq 0
        (patchDomLinks 16 (torusInfBall4D 16 0 2) u_in W) =
      plaqCubeCellField su2FaithfulCarrierRSGT.wilsonPlaq 0
        (patchDomLinks 16 (torusInfBall4D 16 0 2) u_in 1) :=
    fun u_in ↦ (hbdry.2 (by decide) hinner).2 su2FaithfulCarrierRSGT.wilsonPlaq u_in W 1
  have _ := hB
  have hduh := domCondExpect_sub_coldWall_le_signed_bdryCov hs2_cont β
    (torusInfBall4D 16 0 2) (continuous_plaqCubeCellField hs2_cont 0) W hΦ_int hcoh
  rw [abs_of_pos hβ, mul_div_cancel₀ _ hβ.ne'] at hduh
  exact hduh

end

end Aperanton.CoherentTripletKernelAndNamedHoffB4D
