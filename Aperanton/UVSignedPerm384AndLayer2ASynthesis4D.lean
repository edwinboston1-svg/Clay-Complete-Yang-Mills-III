/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CentreFluxSU2Sectors4D
import Aperanton.UVCurvedDuhamelCollarAndContinuumAF4D

/-!
# Exact Finite-Rung `384`-Element `SignedPerm4` Hyperoctahedral Invariance of `latticeSchwinger`,
Cell-Midpoint `B_4` Equivariance, Hyperoctahedral Symanzik Selection Rules, and Small-Field
Good-Event Layer-2A Synthesis (`Aperanton.UVSignedPerm384AndLayer2ASynthesis4D`)

Serves `DOCS/III-COVARIANT-STAPLED-HESSIAN-AND-CONTINUUM-WALLS-4D-PREREGISTRATION.md`, Section 22,
rows `UCSB1`–`UCSB4` (staked strictly prior to placing this file in `LEAN/`, commit `a3825669f1`).

`W = 0` on classical hyperoctahedral (`B_4`, order `384`) invariant theory, Reynolds group
averaging, almost-everywhere Euclidean coordinate reflection across lattice cell walls, and
composition of `UCDC2c` + `UCCL2` + `UCDC3`. Zero `sorry`, zero custom `axiom`, zero
`native_decide`.

## What this file holds

* **`UCSB1` (`latticeWall1D`, `offCoordGridN`, `floor_neg_div_and_offCoordGridN_ae`,
  `siteCorr_and_latticeSchwinger_reflAxis0_eq`,
  `siteCorr_offGrid_and_latticeSchwinger_signedPerm4_eq`):**
  Upgrades finite-rung `24`-element `ofPerm` axis-permutation invariance of `latticeSchwinger`
  (`ContinuumO4Restoration4D.latticeSchwinger_ofPerm_eq`) to **exact finite-rung `384`-element
  `SignedPerm4` (`B_4`) hyperoctahedral invariance** (including all improper coordinate reflections
  `reflAxis μ`, parity, and hypercubic signed permutations) at every finite spacing `0 < a`, every
  `β : ℝ`, every isotropic 4-torus `cube4 L`, and every arity `n : ℕ` for `plaqCubeCellField`,
  `rescaledCubeField`, and `faithfulRescaledCubeField`. On the full-measure off-wall locus
  `offCoordGridN a n`, `⌊-u / a⌋ = -⌊u / a⌋ - 1` bridges continuum reflection `reflAxis 0` to
  lattice cell reflection `cellRefl0` and `reflLinkConfig0`.
* **`UCSB2` (`actCellInt`, `hypercubicQuartic4`, `signedPerm4Avg`,
  `gridMidpointN_signedPerm4_equivariant_and_siteCorr_eq`,
  `signedPerm4_polynomial_selection_rules_deg3_and_deg4`):**
  Proves that cell midpoints `gridMidpointN a k m` never intersect `latticeWall1D a` and satisfy
  exact `SignedPerm4` equivariance `o4EquivN k (toOrthogonal g) (gridMidpointN a k m) =
  gridMidpointN a k (fun i ↦ actCellInt g (m i))` with **zero `O(a)` shift** (unlike cell corners
  `m * a`, which shift by `-a` on negated axes), yielding exact `384`-element invariance of
  discrete midpoint correlations `siteCorrSites`. Via the `384`-element Reynolds projector
  `signedPerm4Avg`, proves that every `SignedPerm4`-invariant polynomial of degree `≤ 3` on `ℝ⁴`
  collapses to `c₀ + c₂ 0 0 * euclidNormSq4 v` (strictly `O(4)`-isotropic, with exact vanishing of
  all linear `O(a)`, off-diagonal quadratic, and cubic `O(a³)` terms), while every degree-`4`
  `SignedPerm4`-invariant homogeneous polynomial decomposes into `(euclidNormSq4 v) ^ 2` and
  `hypercubicQuartic4 v := ∑ μ, (v μ) ^ 4` (the lowest-order dimension-6 `O(a²)` rotational defect).
* **`UCSB3` (`faithful_rescaled_hrot_of_o4Haar_tendsto_zero`,
  `faithful_layer2A_bundle_of_tendsto_uv_inputs`,
  `midpoint_siteCorrSites_tendsto_implies_o4Haar_and_hrot`,
  `faithful_layer2A_of_goodEvent_collarCov_midpointSymanzik_and_coarseAF`,
  `faithful_layer2A_of_goodEvent_collarCov_midpointTendsto_and_coarseAF`):**
  Proves both power-law Symanzik (`O(a_m² |log a_m|^{p_k})`) and arbitrary-rate / logarithmic
  (`Tendsto ε_mid atTop (𝓝 0)`, covering 4D marginal Weyl contraction `(m + 1)^{-7/11} → 0` from
  `USCW2`!) `o4HaarIsoSchwinger` & `hrot` continuum rotation bridges, a direct three-input
  `Tendsto`-rate Layer-2A bundle upgrade of `USAA4a`, and turnkey small-field good-event
  (`G_good m R`) Layer-2A syntheses on `(L_sc, F_sc)` discharging `(2A.1)` `hann_uv` + linear-`k!`
  `hoffB` (which simultaneously discharges quarter-box `hoff_shell` with zero extra binder!),
  `(2A.2)` `o4HaarIsoSchwinger` convergence + `hrot`, `(2A.3)` `hLat_af` + `hv_floor`, and
  finite-rung `384`-element `SignedPerm4` invariance of `latticeSchwinger`.
* **`UCSB4` (`corner_cellRefl0_breaks_vs_cubeCell_signedPerm384_and_quartic_anisotropy_foils`):**
  Two-sided controls certifying that `plaqSiteField` breaks `cellRefl0` on `SU2Group` when `2 ≤ L`
  (whereas `plaqCubeCellField` satisfies all `384` `SignedPerm4` symmetries), and that
  `hypercubicQuartic4` is `SignedPerm4`-invariant yet breaks `rot01Orthogonal (3 / 5) (4 / 5) _`
  (`337 / 625 ≠ 1`).

## What this file does not prove

* `UCSB3` reduces all scalar Layer-2A continuum obligations on `(G_sc, F_sc)` to the curved
  non-abelian inputs `(hG_meas, hcov_good, hlf_good, hmid_sym / hmid_tendsto, hcoarse_af)` with
  zero `hoff_shell` or `huv_prop` binders (`UCCL2a` supplies `hlf_good` on `plaqSetSmallField4D`);
  `hcov_good`, `hmid_sym` / `hmid_tendsto`, and `hcoarse_af` are explicit hypotheses here and are
  not discharged unconditionally in this file.
* Exact finite-rung `384`-element `SignedPerm4` symmetry is discrete hyperoctahedral symmetry, not
  continuous `O(4)` invariance (`hypercubicQuartic4` satisfies all `384` symmetries while breaking
  `rot01Orthogonal (3 / 5) (4 / 5) _`).
* `(UNB)`, `(2B)` `hUrsell4`, and the four-dimensional continuum Yang-Mills mass gap are not
  proved.
-/

set_option autoImplicit false

namespace Aperanton.UVSignedPerm384AndLayer2ASynthesis4D

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecFieldChecks4D Aperanton.ClaySpecCellReflection4D
open Aperanton.ClaySpecLatticeVariance4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.AnisotropyDim6Suppression4D
open Aperanton.RescaledPythagoreanRotLimit4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.CentreFluxSU2Sectors4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.ShortDistanceVarianceFloor4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.LatticeGroup4D
open SignedPerm4
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVPropagatorAndAnisotropySymanzik4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.UVMultiscaleCollarAndSymanzikAF4D
open Aperanton.UVCurvedCollarAndLatticeAF4D
open Aperanton.UVCurvedDuhamelCollarAndContinuumAF4D

noncomputable section

/-!
## Section 1 (`UCSB1`): Off-Wall Floor Reflection Identity and Exact Finite-Rung `384`-Element
`SignedPerm4` Invariance of `latticeSchwinger`
-/

section SignedPerm384SchwingerInvariance

/-- Countable 1D lattice cell-wall grid `{m * a | m : ℤ}`. -/
def latticeWall1D (a : ℝ) : Set ℝ :=
  Set.range fun m : ℤ ↦ (m : ℝ) * a

/-- Full-measure open complement in `SpacetimeN n` where every spacetime coordinate avoids
    `latticeWall1D a`. -/
def offCoordGridN (a : ℝ) (n : ℕ) : Set (SpacetimeN n) :=
  {x : SpacetimeN n | ∀ (i : Fin n) (μ : Fin 4), x i μ ∉ latticeWall1D a}

/-- **UCSB1a (`floor_neg_div_and_offCoordGridN_ae`):**
    For every spacing `0 < a` and arity `n : ℕ`:
    1. Every `u ∉ latticeWall1D a` satisfies `-u ∉ latticeWall1D a` and
       `⌊-u / a⌋ = -⌊u / a⌋ - 1`;
    2. `∀ᵐ x : SpacetimeN n ∂volume, x ∈ offCoordGridN a n`;
    3. `offCoordGridN a n` is strictly invariant under `o4EquivN n (toOrthogonal g)` for all
       `384` elements `g : SignedPerm4`. -/
theorem floor_neg_div_and_offCoordGridN_ae {a : ℝ} (ha : 0 < a) (n : ℕ) :
    (∀ u : ℝ, u ∉ latticeWall1D a →
      -u ∉ latticeWall1D a ∧ ⌊-u / a⌋ = -⌊u / a⌋ - 1) ∧
    (∀ᵐ x : SpacetimeN n ∂volume, x ∈ offCoordGridN a n) ∧
    (∀ (g : SignedPerm4) {x : SpacetimeN n},
      x ∈ offCoordGridN a n → o4EquivN n (toOrthogonal g) x ∈ offCoordGridN a n) := by
  have hneg_fl : ∀ u : ℝ, u ∉ latticeWall1D a →
      -u ∉ latticeWall1D a ∧ ⌊-u / a⌋ = -⌊u / a⌋ - 1 := by
    intro u hu
    have hneg_not : -u ∉ latticeWall1D a := by
      rintro ⟨m, hm⟩
      apply hu
      refine ⟨-m, ?_⟩
      push_cast
      linarith
    set m : ℤ := ⌊u / a⌋
    have hlo_le : (m : ℝ) ≤ u / a := Int.floor_le (u / a)
    have hlo_ne : (m : ℝ) ≠ u / a := by
      intro heq
      apply hu
      refine ⟨m, ?_⟩
      dsimp only
      rw [heq, div_mul_cancel₀ u ha.ne']
    have hlo_lt : (m : ℝ) < u / a := lt_of_le_of_ne hlo_le hlo_ne
    have hhi_lt : u / a < (m : ℝ) + 1 := Int.lt_floor_add_one (u / a)
    have hdiv_neg : -u / a = -(u / a) := neg_div a u
    refine ⟨hneg_not, Int.floor_eq_iff.mpr ⟨?_, ?_⟩⟩
    · rw [hdiv_neg]
      push_cast
      linarith
    · rw [hdiv_neg]
      push_cast
      linarith
  have hwall_null : (volume : Measure ℝ) (latticeWall1D a) = 0 :=
    (Set.countable_range (fun m : ℤ ↦ (m : ℝ) * a)).measure_zero volume
  have hcoord_ae : ∀ (i : Fin n) (μ : Fin 4),
      ∀ᵐ x : SpacetimeN n ∂volume, x i μ ∉ latticeWall1D a := by
    intro i μ
    rw [ae_iff]
    have hset : {x : SpacetimeN n | ¬ x i μ ∉ latticeWall1D a} =
        Set.univ.pi (fun j : Fin n ↦
          if j = i then
            Set.univ.pi (fun ν : Fin 4 ↦ if ν = μ then latticeWall1D a else Set.univ)
          else Set.univ) := by
      ext x
      simp only [Set.mem_ofPred_eq, Classical.not_not, Set.mem_pi, Set.mem_univ, forall_true_left]
      constructor
      · intro hx j
        by_cases hj : j = i
        · subst hj
          simp only [↓reduceIte, Set.mem_pi, Set.mem_univ, forall_true_left]
          intro ν
          by_cases hν : ν = μ
          · subst hν; simp [hx]
          · simp [hν]
        · simp [hj]
      · intro hx
        have h1 := hx i
        simp only [↓reduceIte, Set.mem_pi, Set.mem_univ, forall_true_left] at h1
        simpa using h1 μ
    rw [hset]
    change (Measure.pi fun _ : Fin n ↦ (volume : Measure Spacetime4)) _ = 0
    rw [Measure.pi_pi]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp only [↓reduceIte]
    change (Measure.pi fun _ : Fin 4 ↦ (volume : Measure ℝ)) _ = 0
    rw [Measure.pi_pi]
    refine Finset.prod_eq_zero (Finset.mem_univ μ) ?_
    simp only [↓reduceIte]
    exact hwall_null
  have hae : ∀ᵐ x : SpacetimeN n ∂volume, x ∈ offCoordGridN a n := by
    unfold offCoordGridN
    simp only [Set.mem_ofPred_eq]
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    exact hcoord_ae i
  refine ⟨hneg_fl, hae, fun g {x} hx i μ ↦ ?_⟩
  have hact : o4EquivN n (toOrthogonal g) x i μ = (g • x i) μ := by
    change ((toOrthogonal g).1.mulVec (x i)) μ = (g • x i) μ
    rw [toOrthogonal_mulVec]
  rw [hact, SignedPerm4.smul_apply]
  cases g.neg μ
  · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
    exact hx i (g.perm μ)
  · simp only [↓reduceIte, neg_one_mul]
    exact (hneg_fl _ (hx i (g.perm μ))).1

/-- Unitary character conjugation invariance `charPlaq G R (g * u * g⁻¹) = charPlaq G R u` and
    inversion symmetry `charPlaq G R u⁻¹ = charPlaq G R u`. -/
lemma charPlaq_conj_and_inv {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) :
    (∀ g u : G, charPlaq G R (g * u * g⁻¹) = charPlaq G R u) ∧
    (∀ u : G, charPlaq G R u⁻¹ = charPlaq G R u) := by
  refine ⟨fun g u ↦ ?_, fun u ↦ ?_⟩
  · change ((R.ρ (g * u * g⁻¹)).trace).re = ((R.ρ u).trace).re
    rw [R.ρ_mul, R.ρ_mul, Matrix.trace_mul_comm (R.ρ g * R.ρ u) (R.ρ g⁻¹),
      ← Matrix.mul_assoc, ← R.ρ_mul, inv_mul_cancel, R.ρ_one, Matrix.one_mul]
  · change ((R.ρ u⁻¹).trace).re = ((R.ρ u).trace).re
    rw [R.ρ_inv, Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]

/-- **UCSB1b (`siteCorr_and_latticeSchwinger_reflAxis0_eq`):**
    On any isotropic 4-torus `cube4 L` (`[NeZero L]`), for every class function `s : G → ℝ`
    (`hs_conj`, `hs_inv`), `β : ℝ`, `0 < a`, and cell-reading observable `φ`
    (`∀ y U, φ (cellRefl0 y) U = φ y (reflLinkConfig0 U)`):
    1. Pointwise off-wall reflection invariance of `siteCorr` under `reflAxis 0`;
    2. Exact finite-rung invariance of `latticeSchwinger` under `reflAxis 0`. -/
theorem siteCorr_and_latticeSchwinger_reflAxis0_eq
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : ℕ} [NeZero L]
    {s : G → ℝ} (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (β : ℝ) {a : ℝ} (ha : 0 < a)
    (φ : Site4D (cube4 L) → (Link4D (cube4 L) → G) → ℝ)
    (hφ_refl : ∀ (y : Site4D (cube4 L)) (U : Link4D (cube4 L) → G),
      φ (cellRefl0 y) U = φ y (reflLinkConfig0 U)) :
    (∀ (n : ℕ) {x : SpacetimeN n}, x ∈ offCoordGridN a n →
      siteCorr s β (cube4 L) a φ n (o4EquivN n (toOrthogonal (reflAxis 0)) x) =
        siteCorr s β (cube4 L) a φ n x) ∧
    (∀ (n : ℕ) (F : SchwartzMap (SpacetimeN n) ℂ),
      latticeSchwinger s β (cube4 L) a φ n (schwartzO4N n (toOrthogonal (reflAxis 0)) F) =
        latticeSchwinger s β (cube4 L) a φ n F) := by
  have hsc : ∀ (n : ℕ) {x : SpacetimeN n}, x ∈ offCoordGridN a n →
      siteCorr s β (cube4 L) a φ n (o4EquivN n (toOrthogonal (reflAxis 0)) x) =
        siteCorr s β (cube4 L) a φ n x := by
    intro n x hx
    obtain ⟨hfl_neg, -, -⟩ := floor_neg_div_and_offCoordGridN_ae ha n
    have hidx : ∀ i : Fin n,
        idxSite (cube4 L) (cellIdx a n (o4EquivN n (toOrthogonal (reflAxis 0)) x) i) =
          cellRefl0 (idxSite (cube4 L) (cellIdx a n x i)) := by
      intro i
      funext μ
      have ho4 : o4EquivN n (toOrthogonal (reflAxis 0)) x i μ =
          if μ = 0 then -x i 0 else x i μ := by
        change ((toOrthogonal (reflAxis 0)).1.mulVec (x i)) μ = _
        rw [toOrthogonal_mulVec, reflAxis_smul]
        by_cases h0 : μ = 0 <;> simp [h0]
      by_cases hμ : μ = 0
      · subst hμ
        change ((⌊o4EquivN n (toOrthogonal (reflAxis 0)) x i 0 / a⌋ : ℤ) : ZMod L) =
          -((⌊x i 0 / a⌋ : ℤ) : ZMod L) - 1
        rw [ho4]
        simp only [↓reduceIte]
        rw [(hfl_neg _ (hx i 0)).2]
        push_cast
        ring
      · change ((⌊o4EquivN n (toOrthogonal (reflAxis 0)) x i μ / a⌋ : ℤ) : ZMod L) =
          cellRefl0 (idxSite (cube4 L) (cellIdx a n x i)) μ
        rw [ho4]
        simp only [hμ, ↓reduceIte]
        unfold cellRefl0
        rw [Function.update_of_ne hμ]
        rfl
    unfold siteCorr siteCorrSites
    simp only [hidx]
    unfold cube4 at φ hφ_refl ⊢
    have hact_eq : ∀ U : Link4D (fun _ ↦ L) → G,
        actConfIso G (reflAxis 0) U = reflLinkConfig0 U :=
      fun U ↦ actConf_reflAxis0 (isoCompat L (reflAxis 0)) U
    rw [← ymExpect4D_actConfIso (G := G) (L := L) (reflAxis 0) hs_conj hs_inv β
      (fun U ↦ ∏ i : Fin n, φ (idxSite (fun _ ↦ L) (cellIdx a n x i)) U)]
    congr 1
    funext U
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [hφ_refl, hact_eq]
  refine ⟨hsc, fun n F ↦ ?_⟩
  rw [latticeSchwinger_apply_siteCorr, latticeSchwinger_apply_siteCorr]
  set Q := toOrthogonal (reflAxis 0)
  have hae := (floor_neg_div_and_offCoordGridN_ae ha n).2.1
  have hpoint : ∀ᵐ x : SpacetimeN n ∂volume,
      schwartzO4N n Q F x * ((siteCorr s β (cube4 L) a φ n x : ℝ) : ℂ) =
        F (o4EquivN n Q x) * ((siteCorr s β (cube4 L) a φ n (o4EquivN n Q x) : ℝ) : ℂ) := by
    filter_upwards [hae] with x hx
    rw [hsc n hx]
    rfl
  rw [integral_congr_ae hpoint]
  exact MeasurePreserving.integral_comp'
    (f := (o4EquivN n Q).toHomeomorph.toMeasurableEquiv)
    (measurePreserving_o4EquivN n Q)
    (fun y : SpacetimeN n ↦ F y * ((siteCorr s β (cube4 L) a φ n y : ℝ) : ℂ))

/-- **UCSB1c (`siteCorr_offGrid_and_latticeSchwinger_signedPerm4_eq`):**
    Exact finite-rung `384`-element `SignedPerm4` (`B_4`) hyperoctahedral invariance of `siteCorr`
    (pointwise on `offCoordGridN a n`) and of `latticeSchwinger` (identically for every Schwartz
    test function `F`) at every spacing `0 < a`, coupling `β : ℝ`, isotropic 4-torus `cube4 L`,
    and arity `n : ℕ` for every observable reading the cell and invariant under `ofPerm` — and in
    particular unconditionally for `plaqCubeCellField`, `rescaledCubeField`, and
    `faithfulRescaledCubeField`. -/
theorem siteCorr_offGrid_and_latticeSchwinger_signedPerm4_eq
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : ℕ} [NeZero L]
    {s : G → ℝ} (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (β : ℝ) {a : ℝ} (ha : 0 < a)
    (φ : Site4D (cube4 L) → (Link4D (cube4 L) → G) → ℝ)
    (hφ_refl : ∀ (y : Site4D (cube4 L)) (U : Link4D (cube4 L) → G),
      φ (cellRefl0 y) U = φ y (reflLinkConfig0 U))
    (hφ_perm : ∀ (σ : Equiv.Perm (Fin 4)) (y : Site4D (cube4 L)) (U : Link4D (cube4 L) → G),
      φ (actSite (ofPerm σ) (isoCompat L (ofPerm σ)) y) (actConfIso G (ofPerm σ) U) = φ y U) :
    Fintype.card SignedPerm4 = 384 ∧
    (∀ (g : SignedPerm4) (n : ℕ) {x : SpacetimeN n}, x ∈ offCoordGridN a n →
      siteCorr s β (cube4 L) a φ n (o4EquivN n (toOrthogonal g) x) =
        siteCorr s β (cube4 L) a φ n x) ∧
    (∀ (g : SignedPerm4) (n : ℕ) (F : SchwartzMap (SpacetimeN n) ℂ),
      latticeSchwinger s β (cube4 L) a φ n (schwartzO4N n (toOrthogonal g) F) =
        latticeSchwinger s β (cube4 L) a φ n F) ∧
    (∀ {d : ℕ} (F_c : FaithfulGaugeCarrier G d) (Z : ℝ) (g : SignedPerm4) (n : ℕ)
      (F : SchwartzMap (SpacetimeN n) ℂ),
      latticeSchwinger F_c.wilsonPlaq β (cube4 L) a
          (faithfulRescaledCubeField F_c Z β (cube4 L)) n (schwartzO4N n (toOrthogonal g) F) =
        latticeSchwinger F_c.wilsonPlaq β (cube4 L) a
          (faithfulRescaledCubeField F_c Z β (cube4 L)) n F) := by
  have ho4_one : ∀ (n : ℕ) (x : SpacetimeN n), o4EquivN n 1 x = x := fun n x ↦ by
    funext i μ
    change ((1 : Matrix (Fin 4) (Fin 4) ℝ).mulVec (x i)) μ = x i μ
    rw [Matrix.one_mulVec]
  have ho4_mul : ∀ (n : ℕ) (Q₁ Q₂ : Matrix.orthogonalGroup (Fin 4) ℝ) (x : SpacetimeN n),
      o4EquivN n (Q₁ * Q₂) x = o4EquivN n Q₁ (o4EquivN n Q₂ x) := fun n Q₁ Q₂ x ↦ by
    funext i μ
    change ((Q₁.1 * Q₂.1).mulVec (x i)) μ = (Q₁.1.mulVec (Q₂.1.mulVec (x i))) μ
    rw [Matrix.mulVec_mulVec]
  have hgen_submonoid :
      ∀ {s₀ : G → ℝ} (hs_c : ∀ g u : G, s₀ (g * u * g⁻¹) = s₀ u)
        (hs_i : ∀ u : G, s₀ u⁻¹ = s₀ u)
        (ψ : Site4D (cube4 L) → (Link4D (cube4 L) → G) → ℝ)
        (hψ_r : ∀ y U, ψ (cellRefl0 y) U = ψ y (reflLinkConfig0 U))
        (hψ_p : ∀ σ y U,
          ψ (actSite (ofPerm σ) (isoCompat L (ofPerm σ)) y) (actConfIso G (ofPerm σ) U) = ψ y U)
        (g : SignedPerm4) (n : ℕ),
        (∀ {x : SpacetimeN n}, x ∈ offCoordGridN a n →
          siteCorr s₀ β (cube4 L) a ψ n (o4EquivN n (toOrthogonal g) x) =
            siteCorr s₀ β (cube4 L) a ψ n x) ∧
        (∀ F : SchwartzMap (SpacetimeN n) ℂ,
          latticeSchwinger s₀ β (cube4 L) a ψ n (schwartzO4N n (toOrthogonal g) F) =
            latticeSchwinger s₀ β (cube4 L) a ψ n F) := by
    intro s₀ hs_c hs_i ψ hψ_r hψ_p g n
    obtain ⟨-, hae, hpres⟩ := floor_neg_div_and_offCoordGridN_ae ha n
    have hr0 := siteCorr_and_latticeSchwinger_reflAxis0_eq hs_c hs_i β ha ψ hψ_r
    let stab (k : SignedPerm4) : Prop :=
      ∀ (x : SpacetimeN n), x ∈ offCoordGridN a n →
        siteCorr s₀ β (cube4 L) a ψ n (o4EquivN n (toOrthogonal k) x) =
          siteCorr s₀ β (cube4 L) a ψ n x
    have hstab_one : stab 1 := fun x _ ↦ by rw [map_one, ho4_one]
    have hstab_mul : ∀ {k₁ k₂ : SignedPerm4}, stab k₁ → stab k₂ → stab (k₁ * k₂) :=
      fun {k₁ k₂} h₁ h₂ x hx ↦ by rw [map_mul, ho4_mul, h₁ _ (hpres k₂ hx), h₂ x hx]
    have hperm_mem : ∀ σ : Equiv.Perm (Fin 4), stab (ofPerm σ) := fun σ x _ ↦ by
      have hidx : ∀ i : Fin n,
          idxSite (cube4 L) (cellIdx a n (o4EquivN n (toOrthogonal (ofPerm σ)) x) i) =
            actSite (ofPerm σ) (isoCompat L (ofPerm σ))
              (idxSite (cube4 L) (cellIdx a n x i)) := fun i ↦ by
        funext μ
        have ho4 : o4EquivN n (toOrthogonal (ofPerm σ)) x i μ = x i (σ μ) := by
          change ((toOrthogonal (ofPerm σ)).1.mulVec (x i)) μ = x i (σ μ)
          rw [toOrthogonal_mulVec, ofPerm_smul]
        change ((⌊o4EquivN n (toOrthogonal (ofPerm σ)) x i μ / a⌋ : ℤ) : ZMod L) =
          ((⌊x i (σ μ) / a⌋ : ℤ) : ZMod L)
        rw [ho4]
      unfold siteCorr siteCorrSites
      simp only [hidx]
      unfold cube4 at ψ hψ_p ⊢
      rw [← ymExpect4D_actConfIso (G := G) (L := L) (ofPerm σ) hs_c hs_i β
        (fun U ↦ ∏ i : Fin n,
          ψ (actSite (ofPerm σ) (isoCompat L (ofPerm σ))
            (idxSite (fun _ ↦ L) (cellIdx a n x i))) U)]
      congr 1
      funext U
      exact Finset.prod_congr rfl fun i _ ↦ hψ_p σ _ U
    have hrefl0_mem : stab (reflAxis 0) := fun _ hx ↦ hr0.1 n hx
    have hrefl_mem : ∀ μ : Fin 4, stab (reflAxis μ) := fun μ ↦ by
      have hconj := ofPerm_conj_reflAxis (Equiv.swap 0 μ) 0
      rw [← ofPerm_inv, Equiv.swap_inv, Equiv.swap_apply_left] at hconj
      rw [← hconj]
      exact hstab_mul
        (hstab_mul (hperm_mem (Equiv.swap 0 μ)) hrefl0_mem)
        (hperm_mem (Equiv.swap 0 μ))
    have hfac_mem : ∀ μ : Fin 4, stab (if g.neg μ then reflAxis μ else 1) := fun μ ↦ by
      cases g.neg μ
      · exact hstab_one
      · exact hrefl_mem μ
    have hg_mem : stab g := by
      rw [signedPerm4_eq_signElem_mul_ofPerm g, signElem_eq_prod_reflAxis g.neg]
      exact hstab_mul
        (hstab_mul (hstab_mul (hstab_mul (hfac_mem 0) (hfac_mem 1)) (hfac_mem 2))
          (hfac_mem 3))
        (hperm_mem g.perm)
    refine ⟨fun {x} hx ↦ hg_mem x hx, fun F ↦ ?_⟩
    rw [latticeSchwinger_apply_siteCorr, latticeSchwinger_apply_siteCorr]
    set Q := toOrthogonal g
    have hpt : ∀ᵐ x : SpacetimeN n ∂volume,
        schwartzO4N n Q F x * ((siteCorr s₀ β (cube4 L) a ψ n x : ℝ) : ℂ) =
          F (o4EquivN n Q x) * ((siteCorr s₀ β (cube4 L) a ψ n (o4EquivN n Q x) : ℝ) : ℂ) := by
      filter_upwards [hae] with x hx
      rw [hg_mem x hx]
      rfl
    rw [integral_congr_ae hpt]
    exact MeasurePreserving.integral_comp'
      (f := (o4EquivN n Q).toHomeomorph.toMeasurableEquiv)
      (measurePreserving_o4EquivN n Q)
      (fun y : SpacetimeN n ↦ F y * ((siteCorr s₀ β (cube4 L) a ψ n y : ℝ) : ℂ))
  refine ⟨card_signedPerm4,
    fun g n {x} hx ↦ (hgen_submonoid hs_conj hs_inv φ hφ_refl hφ_perm g n).1 hx,
    fun g n F ↦ (hgen_submonoid hs_conj hs_inv φ hφ_refl hφ_perm g n).2 F,
    fun {d} F_c Z g n F ↦ ?_⟩
  obtain ⟨hc_conj, hc_inv⟩ := charPlaq_conj_and_inv F_c.rep
  refine (hgen_submonoid hc_conj hc_inv (faithfulRescaledCubeField F_c Z β (cube4 L))
    (fun y U ↦ ?_) (fun σ y U ↦ ?_) g n).2 F
  · unfold faithfulRescaledCubeField aff
    rw [plaqCubeCellField_cellRefl0 F_c.wilsonPlaq hc_conj hc_inv y U]
  · unfold faithfulRescaledCubeField
    exact aff_ofPerm_invariant σ Z _ _
      (fun x₀ U₀ ↦ plaqCubeCellField_ofPerm σ F_c.wilsonPlaq hc_inv x₀ U₀) y U

end SignedPerm384SchwingerInvariance


/-!
## Section 2 (`UCSB2`): Cell-Midpoint `SignedPerm4` Equivariance and Hyperoctahedral Symanzik
Polynomial Selection Rules
-/

section MidpointEquivarianceAndSelectionRules

/-- Exact integer-cell action of `g : SignedPerm4` on `ℤ⁴` carrying cell `(m_0, m_1, m_2, m_3)` to
    `(-m_{g.perm μ} - 1)` on negated axes and `m_{g.perm μ}` on unnegated axes. -/
def actCellInt (g : SignedPerm4) (m : Fin 4 → ℤ) : Fin 4 → ℤ :=
  fun μ ↦ if g.neg μ then -m (g.perm μ) - 1 else m (g.perm μ)

/-- Normalized `384`-element Hyperoctahedral (`SignedPerm4`) Reynolds group average on `ℝ⁴`. -/
def signedPerm4Avg (f : Spacetime4 → ℝ) (v : Spacetime4) : ℝ :=
  ((1 : ℝ) / 384) * ∑ g : SignedPerm4, f (g • v)

private lemma cellIdx_gridMidpointN_uspl {a : ℝ} (ha : 0 < a) (k : ℕ)
    (n : Fin k → Fin 4 → ℤ) : cellIdx a k (gridMidpointN a k n) = n := by
  funext i μ
  change ⌊(((n i μ : ℝ) + 1 / 2) * a) / a⌋ = n i μ
  rw [mul_div_cancel_right₀ _ ha.ne']
  exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩

/-- **UCSB2a (`gridMidpointN_signedPerm4_equivariant_and_siteCorr_eq`):**
    For every `0 < a`, arity `k : ℕ`, `g : SignedPerm4`, and integer grid tuple
    `m : Fin k → Fin 4 → ℤ`:
    1. `gridMidpointN a k m ∈ offCoordGridN a k` (cell midpoints never intersect `latticeWall1D a`);
    2. Exact `SignedPerm4` equivariance with **zero `O(a)` shift**:
       `o4EquivN k (toOrthogonal g) (gridMidpointN a k m) =
       gridMidpointN a k (fun i ↦ actCellInt g (m i))`;
    3. Exact `384`-element `SignedPerm4` invariance of discrete cell-midpoint correlations
       `siteCorrSites` for `faithfulRescaledCubeField`. -/
theorem gridMidpointN_signedPerm4_equivariant_and_siteCorr_eq
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L d : ℕ} [NeZero L] (F_c : FaithfulGaugeCarrier G d) (Z β : ℝ)
    {a : ℝ} (ha : 0 < a) (k : ℕ) (g : SignedPerm4) (m : Fin k → Fin 4 → ℤ) :
    gridMidpointN a k m ∈ offCoordGridN a k ∧
    o4EquivN k (toOrthogonal g) (gridMidpointN a k m) =
      gridMidpointN a k (fun i ↦ actCellInt g (m i)) ∧
    siteCorrSites F_c.wilsonPlaq β (cube4 L) (faithfulRescaledCubeField F_c Z β (cube4 L)) k
        (fun i ↦ idxSite (cube4 L) (actCellInt g (m i))) =
      siteCorrSites F_c.wilsonPlaq β (cube4 L) (faithfulRescaledCubeField F_c Z β (cube4 L)) k
        (fun i ↦ idxSite (cube4 L) (m i)) := by
  have hoff : gridMidpointN a k m ∈ offCoordGridN a k := by
    rintro i μ ⟨q, hq⟩
    have h1 : (q : ℝ) = (m i μ : ℝ) + 1 / 2 :=
      mul_right_cancel₀ ha.ne' (hq.trans (rfl : gridMidpointN a k m i μ = _))
    have h2 : ((2 * q - 2 * m i μ : ℤ) : ℝ) = 1 := by
      push_cast
      linarith
    have h3 : 2 * q - 2 * m i μ = 1 := by exact_mod_cast h2
    omega
  have hequiv : o4EquivN k (toOrthogonal g) (gridMidpointN a k m) =
      gridMidpointN a k (fun i ↦ actCellInt g (m i)) := by
    funext i μ
    change ((toOrthogonal g).1.mulVec (gridMidpointN a k m i)) μ =
      (((actCellInt g (m i) μ : ℝ) + 1 / 2) * a)
    rw [toOrthogonal_mulVec, SignedPerm4.smul_apply]
    unfold gridMidpointN actCellInt
    cases g.neg μ
    · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
    · simp only [↓reduceIte]
      push_cast
      ring
  have hcell_id : ∀ n₀ : Fin k → Fin 4 → ℤ,
      cellIdx a k (gridMidpointN a k n₀) = n₀ := fun n₀ ↦ by
    funext i μ
    change ⌊(((n₀ i μ : ℝ) + 1 / 2) * a) / a⌋ = n₀ i μ
    rw [mul_div_cancel_right₀ _ ha.ne']
    exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  obtain ⟨hc_conj, hc_inv⟩ := charPlaq_conj_and_inv F_c.rep
  have hsc := (siteCorr_offGrid_and_latticeSchwinger_signedPerm4_eq (L := L) hc_conj hc_inv β ha
    (faithfulRescaledCubeField F_c Z β (cube4 L))
    (fun y U ↦ by
      unfold faithfulRescaledCubeField aff
      rw [plaqCubeCellField_cellRefl0 F_c.wilsonPlaq hc_conj hc_inv y U])
    (fun σ y U ↦ aff_ofPerm_invariant σ Z _ _
      (fun x₀ U₀ ↦ plaqCubeCellField_ofPerm σ F_c.wilsonPlaq hc_inv x₀ U₀) y U)).2.1 g k hoff
  rw [hequiv] at hsc
  unfold siteCorr at hsc
  rw [hcell_id (fun i ↦ actCellInt g (m i)), hcell_id m] at hsc
  exact ⟨hoff, hequiv, hsc⟩

private lemma signedPerm4Avg_eq_self {f : Spacetime4 → ℝ}
    (hf : ∀ (g : SignedPerm4) (v : Spacetime4), f (g • v) = f v) (v : Spacetime4) :
    signedPerm4Avg f v = f v := by
  unfold signedPerm4Avg
  simp_rw [hf]
  rw [Finset.sum_const, Finset.card_univ, card_signedPerm4, nsmul_eq_mul]
  ring

private lemma signedPerm4Avg_smul_eq (f : Spacetime4 → ℝ) (h : SignedPerm4) (v : Spacetime4) :
    signedPerm4Avg f (h • v) = signedPerm4Avg f v := by
  unfold signedPerm4Avg
  congr 1
  simp_rw [← mul_smul]
  exact Equiv.sum_comp (Equiv.mulRight h) (fun g ↦ f (g • v))

private lemma mulLeft_sp4 (h g : SignedPerm4) : (Equiv.mulLeft h) g = h * g := rfl

private lemma signedPerm4Avg_neg_cancel {f : Spacetime4 → ℝ} (h : SignedPerm4)
    (hneg : ∀ w : Spacetime4, f (h • w) = -f w) (v : Spacetime4) :
    signedPerm4Avg f v = 0 := by
  have hsum : (∑ g : SignedPerm4, f (g • v)) = -(∑ g : SignedPerm4, f (g • v)) := by
    conv_lhs => rw [← Equiv.sum_comp (Equiv.mulLeft h) (fun g ↦ f (g • v))]
    simp_rw [mulLeft_sp4, mul_smul, hneg]
    rw [Finset.sum_neg_distrib]
  unfold signedPerm4Avg
  linarith

private lemma euclidNormSq4_and_quartic_signedPerm4_inv (g : SignedPerm4) (v : Spacetime4) :
    euclidNormSq4 (g • v) = euclidNormSq4 v ∧
    hypercubicQuartic4 (g • v) = hypercubicQuartic4 v := by
  refine ⟨?_, ?_⟩
  · have hmv : g • v = o4Equiv4 (toOrthogonal g) v := (toOrthogonal_mulVec g v).symm
    rw [hmv, euclidNormSq4_o4Equiv4]
  · unfold hypercubicQuartic4
    have hterm : ∀ μ : Fin 4, ((g • v) μ) ^ 4 = (v (g.perm μ)) ^ 4 := fun μ ↦ by
      rw [SignedPerm4.smul_apply]
      cases g.neg μ
      · simp
      · simp; ring
    simp_rw [hterm]
    exact Equiv.sum_comp g.perm (fun ν ↦ (v ν) ^ 4)

private lemma signedPerm4Avg_pow_two_and_four (α : Fin 4) (v : Spacetime4) :
    signedPerm4Avg (fun w : Spacetime4 ↦ (w α) ^ 2) v = (1 / 4 : ℝ) * euclidNormSq4 v ∧
    signedPerm4Avg (fun w : Spacetime4 ↦ (w α) ^ 4) v = (1 / 4 : ℝ) * hypercubicQuartic4 v := by
  have hswap_pow : ∀ (p : ℕ) (κ : Fin 4),
      signedPerm4Avg (fun w : Spacetime4 ↦ (w α) ^ p) v =
        signedPerm4Avg (fun w : Spacetime4 ↦ (w κ) ^ p) v := fun p κ ↦ by
    unfold signedPerm4Avg
    congr 1
    conv_lhs => rw [← Equiv.sum_comp (Equiv.mulLeft (ofPerm (Equiv.swap α κ)))
      (fun g ↦ ((g • v) α) ^ p)]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [mulLeft_sp4, mul_smul, ofPerm_smul, Equiv.swap_apply_left]
  refine ⟨?_, ?_⟩
  · have hsum4 : 4 * signedPerm4Avg (fun w : Spacetime4 ↦ (w α) ^ 2) v = euclidNormSq4 v := by
      have hc : (∑ κ : Fin 4, signedPerm4Avg (fun w : Spacetime4 ↦ (w κ) ^ 2) v) =
          4 * signedPerm4Avg (fun w : Spacetime4 ↦ (w α) ^ 2) v := by
        simp_rw [← hswap_pow 2]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      rw [← hc]
      unfold signedPerm4Avg
      rw [← Finset.mul_sum, ← Finset.sum_comm]
      change ((1 : ℝ) / 384) * (∑ g : SignedPerm4, euclidNormSq4 (g • v)) = euclidNormSq4 v
      exact signedPerm4Avg_eq_self (fun g w ↦ (euclidNormSq4_and_quartic_signedPerm4_inv g w).1) v
    linarith
  · have hsum4 : 4 * signedPerm4Avg (fun w : Spacetime4 ↦ (w α) ^ 4) v =
        hypercubicQuartic4 v := by
      have hc : (∑ κ : Fin 4, signedPerm4Avg (fun w : Spacetime4 ↦ (w κ) ^ 4) v) =
          4 * signedPerm4Avg (fun w : Spacetime4 ↦ (w α) ^ 4) v := by
        simp_rw [← hswap_pow 4]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      rw [← hc]
      unfold signedPerm4Avg
      rw [← Finset.mul_sum, ← Finset.sum_comm]
      change ((1 : ℝ) / 384) * (∑ g : SignedPerm4, hypercubicQuartic4 (g • v)) =
        hypercubicQuartic4 v
      exact signedPerm4Avg_eq_self (fun g w ↦ (euclidNormSq4_and_quartic_signedPerm4_inv g w).2) v
    linarith

private lemma signedPerm4Avg_sq_mul_sq {α β : Fin 4} (hαβ : α ≠ β) (v : Spacetime4) :
    signedPerm4Avg (fun w : Spacetime4 ↦ (w α) ^ 2 * (w β) ^ 2) v =
      (1 / 12 : ℝ) * ((euclidNormSq4 v) ^ 2 - hypercubicQuartic4 v) := by
  have heq01 : ∀ {i j : Fin 4}, i ≠ j →
      signedPerm4Avg (fun w : Spacetime4 ↦ (w 0) ^ 2 * (w 1) ^ 2) v =
        signedPerm4Avg (fun w : Spacetime4 ↦ (w i) ^ 2 * (w j) ^ 2) v := by
    intro i j hij
    set τ := perm01To i j
    unfold signedPerm4Avg
    congr 1
    conv_lhs => rw [← Equiv.sum_comp (Equiv.mulLeft (ofPerm τ))
      (fun g ↦ ((g • v) 0) ^ 2 * ((g • v) 1) ^ 2)]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [mulLeft_sp4, mul_smul, ofPerm_smul, ofPerm_smul, perm01To_zero hij, perm01To_one hij]
  set A01 := signedPerm4Avg (fun w : Spacetime4 ↦ (w 0) ^ 2 * (w 1) ^ 2) v
  have hsq_expand : ∀ w : Spacetime4,
      (euclidNormSq4 w) ^ 2 =
        hypercubicQuartic4 w +
          ∑ i : Fin 4, ∑ j ∈ Finset.univ.erase i, (w i) ^ 2 * (w j) ^ 2 := by
    intro w
    rw [euclidNormSq4_eq]
    unfold hypercubicQuartic4
    rw [Fin.sum_univ_four]
    have her : ∀ i : Fin 4,
        (∑ j ∈ Finset.univ.erase i, (w i) ^ 2 * (w j) ^ 2) =
          (∑ j : Fin 4, (w i) ^ 2 * (w j) ^ 2) - (w i) ^ 4 := fun i ↦ by
      have h1 := Finset.add_sum_erase Finset.univ (fun j : Fin 4 ↦ (w i) ^ 2 * (w j) ^ 2)
        (Finset.mem_univ i)
      have hp : (w i) ^ 2 * (w i) ^ 2 = (w i) ^ 4 := by ring
      linarith
    rw [Fin.sum_univ_four (fun i ↦ ∑ j ∈ Finset.univ.erase i, (w i) ^ 2 * (w j) ^ 2),
      her 0, her 1, her 2, her 3]
    simp only [Fin.sum_univ_four]
    ring
  have havg_sq : signedPerm4Avg (fun w : Spacetime4 ↦ (euclidNormSq4 w) ^ 2) v =
      (euclidNormSq4 v) ^ 2 :=
    signedPerm4Avg_eq_self (fun g w ↦ by
      rw [(euclidNormSq4_and_quartic_signedPerm4_inv g w).1]) v
  have havg_q4 : signedPerm4Avg hypercubicQuartic4 v = hypercubicQuartic4 v :=
    signedPerm4Avg_eq_self (fun g w ↦ (euclidNormSq4_and_quartic_signedPerm4_inv g w).2) v
  have havg_sum : signedPerm4Avg (fun w : Spacetime4 ↦ (euclidNormSq4 w) ^ 2) v =
      signedPerm4Avg hypercubicQuartic4 v +
        ∑ i : Fin 4, ∑ j ∈ Finset.univ.erase i,
          signedPerm4Avg (fun w : Spacetime4 ↦ (w i) ^ 2 * (w j) ^ 2) v := by
    unfold signedPerm4Avg
    simp_rw [hsq_expand]
    rw [Finset.sum_add_distrib, mul_add]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
  have h12 : (∑ i : Fin 4, ∑ j ∈ Finset.univ.erase i,
        signedPerm4Avg (fun w : Spacetime4 ↦ (w i) ^ 2 * (w j) ^ 2) v) = 12 * A01 := by
    have hinner : ∀ i : Fin 4,
        (∑ j ∈ Finset.univ.erase i,
          signedPerm4Avg (fun w : Spacetime4 ↦ (w i) ^ 2 * (w j) ^ 2) v) = 3 * A01 := by
      intro i
      have hcongr : ∀ j ∈ Finset.univ.erase i,
          signedPerm4Avg (fun w : Spacetime4 ↦ (w i) ^ 2 * (w j) ^ 2) v = A01 := by
        intro j hj
        exact (heq01 (Finset.ne_of_mem_erase hj).symm).symm
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      norm_num
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [havg_sq, havg_q4, h12] at havg_sum
  rw [← heq01 hαβ]
  dsimp [A01] at havg_sum ⊢
  linarith

private lemma signedPerm4Avg_monomial4_in_span (μ ν ρ σ : Fin 4) :
    ∃ a_m b_m : ℝ, ∀ v : Spacetime4,
      signedPerm4Avg (fun w : Spacetime4 ↦ w μ * w ν * w ρ * w σ) v =
        a_m * (euclidNormSq4 v) ^ 2 + b_m * hypercubicQuartic4 v := by
  let cnt : Fin 4 → ℕ := fun κ ↦
    (if κ = μ then 1 else 0) + (if κ = ν then 1 else 0) +
      (if κ = ρ then 1 else 0) + (if κ = σ then 1 else 0)
  by_cases hodd : ∃ κ : Fin 4, cnt κ % 2 = 1
  · obtain ⟨κ, hκ⟩ := hodd
    refine ⟨0, 0, fun v ↦ ?_⟩
    rw [zero_mul, zero_mul, add_zero]
    refine signedPerm4Avg_neg_cancel (reflAxis κ) (fun w ↦ ?_) v
    have hfac : ∀ α : Fin 4, (reflAxis κ • w) α =
        (if κ = α then (-1 : ℝ) else 1) * w α := fun α ↦ by
      rw [reflAxis_smul]
      by_cases h : α = κ
      · subst h; simp
      · have h' : κ ≠ α := Ne.symm h
        simp [h, h']
    rw [hfac μ, hfac ν, hfac ρ, hfac σ]
    have hprod_sgn : (if κ = μ then (-1 : ℝ) else 1) * (if κ = ν then (-1 : ℝ) else 1) *
        (if κ = ρ then (-1 : ℝ) else 1) * (if κ = σ then (-1 : ℝ) else 1) = -1 := by
      have hs : ∀ α : Fin 4,
          (if κ = α then (-1 : ℝ) else 1) = (-1 : ℝ) ^ (if κ = α then 1 else 0) := fun α ↦ by
        by_cases h : κ = α <;> simp [h]
      rw [hs μ, hs ν, hs ρ, hs σ, ← pow_add, ← pow_add, ← pow_add]
      change (-1 : ℝ) ^ (cnt κ) = -1
      exact Odd.neg_one_pow (Nat.odd_iff.mpr hκ)
    calc ((if κ = μ then (-1 : ℝ) else 1) * w μ) * ((if κ = ν then (-1 : ℝ) else 1) * w ν) *
            ((if κ = ρ then (-1 : ℝ) else 1) * w ρ) *
            ((if κ = σ then (-1 : ℝ) else 1) * w σ)
        = ((if κ = μ then (-1 : ℝ) else 1) * (if κ = ν then (-1 : ℝ) else 1) *
            (if κ = ρ then (-1 : ℝ) else 1) * (if κ = σ then (-1 : ℝ) else 1)) *
            (w μ * w ν * w ρ * w σ) := by ring
      _ = -(w μ * w ν * w ρ * w σ) := by rw [hprod_sgn]; ring
  · push Not at hodd
    by_cases hall : ν = μ ∧ ρ = μ ∧ σ = μ
    · obtain ⟨hν, hρ, hσ⟩ := hall
      refine ⟨0, 1 / 4, fun v ↦ ?_⟩
      rw [zero_mul, zero_add]
      have hfn : (fun w : Spacetime4 ↦ w μ * w ν * w ρ * w σ) = fun w ↦ (w μ) ^ 4 := by
        funext w; rw [hν, hρ, hσ]; ring
      rw [hfn]
      exact (signedPerm4Avg_pow_two_and_four μ v).2
    · have hex_ne : ∃ β : Fin 4, β ≠ μ ∧ (β = ν ∨ β = ρ ∨ β = σ) := by
        by_contra hnone
        push Not at hnone
        exact hall ⟨by by_contra h; exact (hnone ν h).1 rfl,
          by by_contra h; exact (hnone ρ h).2.1 rfl,
          by by_contra h; exact (hnone σ h).2.2 rfl⟩
      obtain ⟨β, hβμ, hβ_in⟩ := hex_ne
      have hcμ_pos : 1 ≤ cnt μ := by dsimp only [cnt]; simp only [↓reduceIte]; omega
      have hcβ_pos : 1 ≤ cnt β := by
        dsimp only [cnt]
        rcases hβ_in with rfl | rfl | rfl <;> (simp only [↓reduceIte]; omega)
      have hsum_cnt : ∑ κ : Fin 4, cnt κ = 4 := by
        dsimp [cnt]
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hcμ_even : cnt μ % 2 = 0 := by have := hodd μ; omega
      have hcβ_even : cnt β % 2 = 0 := by have := hodd β; omega
      have hcμ_ge2 : 2 ≤ cnt μ := by omega
      have hcβ_ge2 : 2 ≤ cnt β := by omega
      have hpair_le : cnt μ + cnt β ≤ 4 := by
        have hsub : ({μ, β} : Finset (Fin 4)) ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := cnt) hsub fun _ _ _ ↦ Nat.zero_le _
        rw [Finset.sum_pair hβμ.symm, hsum_cnt] at hle
        exact hle
      have hcμ_eq2 : cnt μ = 2 := by omega
      have hcβ_eq2 : cnt β = 2 := by omega
      have hother_zero : ∀ κ : Fin 4, κ ≠ μ → κ ≠ β → cnt κ = 0 := by
        intro κ hκμ hκβ
        have hsub : ({μ, β, κ} : Finset (Fin 4)) ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := cnt) hsub fun _ _ _ ↦ Nat.zero_le _
        have hmem1 : μ ∉ ({β, κ} : Finset (Fin 4)) := by simp [hβμ.symm, hκμ.symm]
        have hmem2 : β ∉ ({κ} : Finset (Fin 4)) := by simp [hκβ.symm]
        rw [Finset.sum_insert hmem1, Finset.sum_insert hmem2, Finset.sum_singleton,
          hsum_cnt, hcμ_eq2, hcβ_eq2] at hle
        omega
      have hin_two : ∀ α ∈ ([μ, ν, ρ, σ] : List (Fin 4)), α = μ ∨ α = β := by
        intro α hα
        by_contra hnot
        push Not at hnot
        have hc0 := hother_zero α hnot.1 hnot.2
        dsimp only [cnt] at hc0
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hα
        rcases hα with rfl | rfl | rfl | rfl <;> (simp only [↓reduceIte] at hc0; omega)
      have hν_two := hin_two ν (by simp)
      have hρ_two := hin_two ρ (by simp)
      have hσ_two := hin_two σ (by simp)
      have hmon_eq : (fun w : Spacetime4 ↦ w μ * w ν * w ρ * w σ) =
          fun w : Spacetime4 ↦ (w μ) ^ 2 * (w β) ^ 2 := by
        funext w
        rcases hν_two with rfl | rfl <;> rcases hρ_two with rfl | rfl <;>
          rcases hσ_two with rfl | rfl
        · exfalso; dsimp [cnt] at hcμ_eq2; simp at hcμ_eq2
        · exfalso; dsimp [cnt] at hcμ_eq2; simp [hβμ.symm] at hcμ_eq2
        · exfalso; dsimp [cnt] at hcμ_eq2; simp [hβμ.symm] at hcμ_eq2
        · ring
        · exfalso; dsimp [cnt] at hcμ_eq2; simp [hβμ.symm] at hcμ_eq2
        · ring
        · ring
        · exfalso; dsimp [cnt] at hcμ_eq2; simp [hβμ.symm] at hcμ_eq2
      refine ⟨1 / 12, -(1 / 12), fun v ↦ ?_⟩
      rw [hmon_eq, signedPerm4Avg_sq_mul_sq hβμ.symm v]
      ring

/-- **UCSB2b (`signedPerm4_polynomial_selection_rules_deg3_and_deg4`):**
    Hyperoctahedral (`SignedPerm4`, order `384`) Symanzik polynomial selection rules on `ℝ⁴`:
    1. **Degree `≤ 3` complete `O(4)` isotropy:** Every polynomial `P` of degree `≤ 3` invariant
       under `SignedPerm4` equals `c₀ + ((∑ μ, c₂ μ μ) / 4) * euclidNormSq4 v` identically on
       `ℝ⁴` (all linear `O(a)`, off-diagonal quadratic, and cubic `O(a³)` terms cancel identically,
       and `P` is automatically invariant under all of `O(4)`);
    2. **Degree `4` two-invariant Symanzik basis:** Every degree-`4` homogeneous polynomial `P₄`
       invariant under `SignedPerm4` decomposes uniquely into `(euclidNormSq4 v) ^ 2` and
       `hypercubicQuartic4 v`:
       `P₄ v = ((P₄ ![1, 1, 0, 0] - 2 * P₄ ![1, 0, 0, 0]) / 2) * (euclidNormSq4 v) ^ 2 +
       ((4 * P₄ ![1, 0, 0, 0] - P₄ ![1, 1, 0, 0]) / 2) * hypercubicQuartic4 v`,
       and is `O(4)`-invariant iff `P₄ ![1, 1, 0, 0] = 4 * P₄ ![1, 0, 0, 0]`. -/
theorem signedPerm4_polynomial_selection_rules_deg3_and_deg4 :
    (∀ (c₀ : ℝ) (c₁ : Fin 4 → ℝ) (c₂ : Fin 4 → Fin 4 → ℝ)
       (c₃ : Fin 4 → Fin 4 → Fin 4 → ℝ),
      let P : Spacetime4 → ℝ := fun v ↦
        c₀ + (∑ μ : Fin 4, c₁ μ * v μ) +
          (∑ μ : Fin 4, ∑ ν : Fin 4, c₂ μ ν * (v μ * v ν)) +
          (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, c₃ μ ν ρ * (v μ * v ν * v ρ))
      (∀ (g : SignedPerm4) (v : Spacetime4), P (g • v) = P v) →
      (∀ v : Spacetime4, P v = c₀ + ((∑ μ : Fin 4, c₂ μ μ) / 4) * euclidNormSq4 v) ∧
      (∀ (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (v : Spacetime4), P (o4Equiv4 Q v) = P v)) ∧
    (∀ (c₄ : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ),
      let P₄ : Spacetime4 → ℝ := fun v ↦
        ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
          c₄ μ ν ρ σ * (v μ * v ν * v ρ * v σ)
      (∀ (g : SignedPerm4) (v : Spacetime4), P₄ (g • v) = P₄ v) →
      let α_iso := (P₄ ![1, 1, 0, 0] - 2 * P₄ ![1, 0, 0, 0]) / 2
      let γ_aniso := (4 * P₄ ![1, 0, 0, 0] - P₄ ![1, 1, 0, 0]) / 2
      (∀ v : Spacetime4, P₄ v = α_iso * (euclidNormSq4 v) ^ 2 + γ_aniso * hypercubicQuartic4 v) ∧
      ((∀ (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (v : Spacetime4),
          P₄ (o4Equiv4 Q v) = P₄ v) ↔
        P₄ ![1, 1, 0, 0] = 4 * P₄ ![1, 0, 0, 0])) := by
  let negAll : SignedPerm4 := signElem (fun _ ↦ true)
  have hnegAll_smul : ∀ w : Spacetime4, negAll • w = -w := fun w ↦ by
    funext μ
    rw [SignedPerm4.smul_apply]
    simp [negAll, signElem]
  have havg_add : ∀ (f₁ f₂ : Spacetime4 → ℝ) (v : Spacetime4),
      signedPerm4Avg (fun w ↦ f₁ w + f₂ w) v = signedPerm4Avg f₁ v + signedPerm4Avg f₂ v := by
    intro f₁ f₂ v
    unfold signedPerm4Avg
    rw [Finset.sum_add_distrib, mul_add]
  have havg_sum : ∀ {ι : Type} (s : Finset ι) (F : ι → Spacetime4 → ℝ) (v : Spacetime4),
      signedPerm4Avg (fun w ↦ ∑ i ∈ s, F i w) v = ∑ i ∈ s, signedPerm4Avg (F i) v := by
    intro ι s F v
    unfold signedPerm4Avg
    rw [Finset.sum_comm, Finset.mul_sum]
  have havg_const_mul : ∀ (c : ℝ) (f : Spacetime4 → ℝ) (v : Spacetime4),
      signedPerm4Avg (fun w ↦ c * f w) v = c * signedPerm4Avg f v := by
    intro c f v
    unfold signedPerm4Avg
    rw [← Finset.mul_sum]
    ring
  refine ⟨fun c₀ c₁ c₂ c₃ ↦ ?_, fun c₄ ↦ ?_⟩
  · intro P hP_inv
    have hP_eq : ∀ v : Spacetime4, P v = c₀ + ((∑ μ : Fin 4, c₂ μ μ) / 4) * euclidNormSq4 v := by
      intro v
      rw [← signedPerm4Avg_eq_self hP_inv v]
      dsimp only [P]
      rw [havg_add, havg_add, havg_add]
      have h0 : signedPerm4Avg (fun _ ↦ c₀) v = c₀ :=
        signedPerm4Avg_eq_self (fun _ _ ↦ rfl) v
      have h1 : signedPerm4Avg (fun w ↦ ∑ μ : Fin 4, c₁ μ * w μ) v = 0 := by
        refine signedPerm4Avg_neg_cancel negAll (fun w ↦ ?_) v
        rw [hnegAll_smul]
        simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
      have h3 : signedPerm4Avg
          (fun w ↦ ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, c₃ μ ν ρ * (w μ * w ν * w ρ)) v = 0 := by
        refine signedPerm4Avg_neg_cancel negAll (fun w ↦ ?_) v
        rw [hnegAll_smul]
        have ht : ∀ μ ν ρ : Fin 4,
            c₃ μ ν ρ * ((-w) μ * (-w) ν * (-w) ρ) = -(c₃ μ ν ρ * (w μ * w ν * w ρ)) :=
          fun μ ν ρ ↦ by simp only [Pi.neg_apply]; ring
        simp_rw [ht, Finset.sum_neg_distrib]
      have h2 : signedPerm4Avg (fun w ↦ ∑ μ : Fin 4, ∑ ν : Fin 4, c₂ μ ν * (w μ * w ν)) v =
          ((∑ μ : Fin 4, c₂ μ μ) / 4) * euclidNormSq4 v := by
        rw [havg_sum]
        have hrow : ∀ μ : Fin 4,
            signedPerm4Avg (fun w ↦ ∑ ν : Fin 4, c₂ μ ν * (w μ * w ν)) v =
              c₂ μ μ * ((1 / 4 : ℝ) * euclidNormSq4 v) := by
          intro μ
          rw [havg_sum]
          have hcol : ∀ ν : Fin 4,
              signedPerm4Avg (fun w ↦ c₂ μ ν * (w μ * w ν)) v =
                if ν = μ then c₂ μ μ * ((1 / 4 : ℝ) * euclidNormSq4 v) else 0 := by
            intro ν
            rw [havg_const_mul]
            by_cases hνμ : ν = μ
            · subst hνμ
              simp only [↓reduceIte]
              congr 1
              have hsq : (fun w : Spacetime4 ↦ w ν * w ν) = fun w ↦ (w ν) ^ 2 := by
                funext w; ring
              rw [hsq]
              exact (signedPerm4Avg_pow_two_and_four ν v).1
            · simp only [hνμ, ↓reduceIte]
              have hz : signedPerm4Avg (fun w : Spacetime4 ↦ w μ * w ν) v = 0 := by
                refine signedPerm4Avg_neg_cancel (reflAxis μ) (fun w ↦ ?_) v
                rw [reflAxis_smul, reflAxis_smul]
                simp [hνμ]
              rw [hz, mul_zero]
          simp_rw [hcol]
          simp
        simp_rw [hrow, ← Finset.sum_mul]
        ring
      rw [h0, h1, h2, h3]
      ring
    refine ⟨hP_eq, fun Q v ↦ ?_⟩
    rw [hP_eq, hP_eq, euclidNormSq4_o4Equiv4]
  · intro P₄ hP₄_inv α_iso γ_aniso
    choose a_m b_m hab_m using signedPerm4Avg_monomial4_in_span
    set α₀ : ℝ :=
      ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4, c₄ μ ν ρ σ * a_m μ ν ρ σ
    set γ₀ : ℝ :=
      ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4, c₄ μ ν ρ σ * b_m μ ν ρ σ
    have hP₄_span : ∀ v : Spacetime4,
        P₄ v = α₀ * (euclidNormSq4 v) ^ 2 + γ₀ * hypercubicQuartic4 v := by
      intro v
      rw [← signedPerm4Avg_eq_self hP₄_inv v]
      dsimp only [P₄]
      simp_rw [havg_sum, havg_const_mul, hab_m]
      dsimp only [α₀, γ₀]
      simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc]
      simp_rw [← Finset.sum_mul]
    have he10 : euclidNormSq4 (![1, 0, 0, 0] : Spacetime4) = 1 ∧
        hypercubicQuartic4 (![1, 0, 0, 0] : Spacetime4) = 1 := by
      rw [euclidNormSq4_eq]
      unfold hypercubicQuartic4
      rw [Fin.sum_univ_four]
      norm_num
    have he11 : euclidNormSq4 (![1, 1, 0, 0] : Spacetime4) = 2 ∧
        hypercubicQuartic4 (![1, 1, 0, 0] : Spacetime4) = 2 := by
      rw [euclidNormSq4_eq]
      unfold hypercubicQuartic4
      rw [Fin.sum_univ_four]
      norm_num
    have hv10 := hP₄_span ![1, 0, 0, 0]
    rw [he10.1, he10.2] at hv10
    have hv11 := hP₄_span ![1, 1, 0, 0]
    rw [he11.1, he11.2] at hv11
    have hα_eq : α₀ = α_iso := by dsimp [α_iso]; linarith
    have hγ_eq : γ₀ = γ_aniso := by dsimp [γ_aniso]; linarith
    have hP₄_form : ∀ v : Spacetime4,
        P₄ v = α_iso * (euclidNormSq4 v) ^ 2 + γ_aniso * hypercubicQuartic4 v := fun v ↦ by
      rw [hP₄_span v, hα_eq, hγ_eq]
    refine ⟨hP₄_form, ⟨fun ho4 ↦ ?_, fun hrel Q v ↦ ?_⟩⟩
    · set R₃₅ := rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)
      have hrot_eq := ho4 R₃₅ ![1, 0, 0, 0]
      rw [hP₄_form, hP₄_form, euclidNormSq4_o4Equiv4, he10.1, he10.2] at hrot_eq
      have hq_rot : hypercubicQuartic4 (o4Equiv4 R₃₅ ![1, 0, 0, 0]) = 337 / 625 := by
        unfold hypercubicQuartic4
        have hv_rot : ∀ μ : Fin 4,
            (o4Equiv4 R₃₅ ![1, 0, 0, 0]) μ =
              if μ = 0 then (3 / 5 : ℝ) else if μ = 1 then (4 / 5 : ℝ) else 0 := by
          intro μ
          change (rot01Matrix (3 / 5) (4 / 5)).mulVec (![1, 0, 0, 0] : Spacetime4) μ = _
          fin_cases μ <;>
            simp [rot01Matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
        rw [Fin.sum_univ_four, hv_rot 0, hv_rot 1, hv_rot 2, hv_rot 3]
        norm_num
      rw [hq_rot] at hrot_eq
      have hγ0 : γ_aniso = 0 := by linarith
      dsimp [γ_aniso] at hγ0
      linarith
    · have hγ0 : γ_aniso = 0 := by dsimp [γ_aniso]; linarith
      rw [hP₄_form, hP₄_form, hγ0, euclidNormSq4_o4Equiv4]
      ring

end MidpointEquivarianceAndSelectionRules


/-!
## Section 3 (`UCSB3`): Logarithmic / `Tendsto`-Rate `o4HaarIsoSchwinger` & `hrot` Bridges and
Turnkey Small-Field Good-Event Layer-2A Syntheses
-/

section TurnkeyLayer2ASynthesis

/-- **UCSB3a (`faithful_rescaled_hrot_of_o4Haar_tendsto_zero`):**
    Arbitrary-rate / logarithmic-rate upgrade of `faithful_rescaled_hrot_of_schedule`:
    for **any** `F : FaithfulGaugeCarrier G d` and **any** coupling sequence `β_sc : ℕ → ℝ`,
    plain convergence `‖latticeSchwinger - o4HaarIsoSchwinger‖ → 0` for `2 ≤ k` (including the 4D
    marginal Weyl anomalous-dimension rate `O((log(1 / a_m))^{-7/11}) ≍ (m + 1)^{-7/11} → 0` from
    `USCW2`, with **zero `O(a_m²)` power-law hypothesis**!) implies `hrot` across all `k : ℕ`. -/
theorem faithful_rescaled_hrot_of_o4Haar_tendsto_zero
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {ℓ_conf : ℝ} (_hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    (β_sc : ℕ → ℝ) (K : ℕ → ℕ)
    (ho4_zero : ∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ (F_s : OffDiagSchwartzSubmodule k),
      Tendsto (fun m : ℕ ↦
        let a_m := twoLoopSpacing ℓ_conf M₀ m
        let φ_m := faithfulRescaledCubeField F
          (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₀) m)
          (β_sc m) (cube4 (twoLoopTorusSide M₀ K m))
        ‖latticeSchwinger F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m k F_s.1 -
          o4HaarIsoSchwinger F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m k
            F_s.1‖)
        atTop (𝓝 0)) :
    ∀ (k : ℕ) (F_s : OffDiagSchwartzSubmodule k),
      Tendsto (fun m : ℕ ↦
        latticeSchwinger F.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
            (faithfulRescaledCubeField F
              (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₀) m)
              (β_sc m) (cube4 (twoLoopTorusSide M₀ K m))) k
            (schwartzO4N k (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F_s.1) -
          latticeSchwinger F.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
            (faithfulRescaledCubeField F
              (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₀) m)
              (β_sc m) (cube4 (twoLoopTorusSide M₀ K m))) k F_s.1)
        atTop (𝓝 0) := by
  set R₃₅ := rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)
  intro k F_s
  rcases k with _ | k₁
  · refine tendsto_const_nhds.congr fun m ↦ ?_
    exact (faithfulRescaledCubeField_zero_and_one_pythagorean_rot_eq_zero F
      (twoLoopTorusSide M₀ K) (twoLoopSpacing ℓ_conf M₀) β_sc
      (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₀)) m R₃₅ F_s 0).2.2.2.1.symm
  · rcases k₁ with _ | k₂
    · refine tendsto_const_nhds.congr fun m ↦ ?_
      exact (faithfulRescaledCubeField_zero_and_one_pythagorean_rot_eq_zero F
        (twoLoopTorusSide M₀ K) (twoLoopSpacing ℓ_conf M₀) β_sc
        (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₀)) m R₃₅ 0 F_s).2.2.2.2.2.2.2.symm
    · have hk2 : 2 ≤ k₂ + 2 := Nat.le_add_left 2 k₂
      have h₁ := ho4_zero hk2 (offDiagO4N (k₂ + 2) R₃₅ F_s)
      have h₂ := ho4_zero hk2 F_s
      have hsum : Tendsto (fun m : ℕ ↦
          let a_m := twoLoopSpacing ℓ_conf M₀ m
          let φ_m := faithfulRescaledCubeField F
            (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₀) m)
            (β_sc m) (cube4 (twoLoopTorusSide M₀ K m))
          ‖latticeSchwinger F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m
              (k₂ + 2) (offDiagO4N (k₂ + 2) R₃₅ F_s).1 -
            o4HaarIsoSchwinger F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m
              (k₂ + 2) (offDiagO4N (k₂ + 2) R₃₅ F_s).1‖ +
          ‖latticeSchwinger F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m
              (k₂ + 2) F_s.1 -
            o4HaarIsoSchwinger F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m
              (k₂ + 2) F_s.1‖) atTop (𝓝 0) := by
        simpa only [add_zero] using h₁.add h₂
      refine tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hsum)
      exact (o4HaarIsoSchwinger_invariant_and_defect_le F.wilsonPlaq (β_sc m)
        (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
        (faithfulRescaledCubeField F
          (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₀) m)
          (β_sc m) (cube4 (twoLoopTorusSide M₀ K m))) (k₂ + 2) R₃₅ F_s.1).2

/-- **UCSB3b (`faithful_layer2A_bundle_of_tendsto_uv_inputs`):**
    Logarithmic / `Tendsto`-rate upgrade of `USAA4a` (`faithful_layer2A_bundle_of_three_uv_inputs`):
    replaces power-law `hsym_ge2` (`O(a_m² |log a_m|^{p_k})`) by plain `Tendsto ... atTop (𝓝 0)`
    convergence of `‖latticeSchwinger - o4HaarIsoSchwinger‖` (`2 ≤ k`), delivering the identical
    Layer-2A output tuple (`c_AF_sc > 0`, `1 ≤ C₀_F`, `hoffB`, `hrot`, `deepUVAfAlignedBump4D`,
    `c_uv > 0`, `v₀ > 0`) for `Layer2ScalarUVContract` with zero `O(a_m²)` demand on 4D marginal
    Weyl modes. -/
theorem faithful_layer2A_bundle_of_tendsto_uv_inputs
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf C_ann δ_uv : ℝ} (hℓ : 0 < ℓ_conf) (hC_ann : 1 ≤ C_ann)
    (huv_pos : 0 < δ_uv) (huv_le1 : δ_uv ≤ 1)
    {M₁ : ℕ} [NeZero M₁]
    {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop)
    (β_sc : ℕ → ℝ)
    (hann_uv : ∀ (k : ℕ), 2 ≤ k → ∃ C_span : ℝ,
      ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
        1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
        ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (fun U ↦ |annulusCondCentred G_sc F_sc.wilsonPlaq (β_sc m)
              (twoLoopTorusSide M₁ K m) R
              (plaqCubeCellField F_sc.wilsonPlaq) 0 U| ^ k) ≤
          (F_sc.c_R * C_ann) ^ k * (Nat.factorial k : ℝ) * ((R : ℝ)⁻¹) ^ (4 * k) +
            C_span * Real.exp (-(kappaBanachUV * (R : ℝ))))
    (ho4_zero : ∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ (F_s : OffDiagSchwartzSubmodule k),
      Tendsto (fun m : ℕ ↦
        let a_m := twoLoopSpacing ℓ_conf M₁ m
        let φ_m := faithfulRescaledCubeField F_sc
          (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
          (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        ‖latticeSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m)) a_m φ_m k
            F_s.1 -
          o4HaarIsoSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m)) a_m φ_m k
            F_s.1‖)
        atTop (𝓝 0))
    (hLat_af : ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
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
            twoPointRadialAF (cAFCube d_sc F_sc.c_R (simpleLieDim L_sc))
              (euclidNorm4 (x 0 - x 1))| ≤ ε) :
    let c_AF_sc := cAFCube d_sc F_sc.c_R (simpleLieDim L_sc)
    let C₀_F := 2 * ((24 : ℝ) ^ 4 * C_ann) * (1 + δ_uv ^ (-7 : ℤ))
    0 < c_AF_sc ∧
    1 ≤ C₀_F ∧
    (∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
        |siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          (twoLoopSpacing ℓ_conf M₁ m)
          (faithfulRescaledCubeField F_sc
            (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
            (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤
          C₀_F ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) ∧
    (∀ (k : ℕ) (F_s : OffDiagSchwartzSubmodule k),
      Tendsto (fun m : ℕ ↦
        latticeSchwinger F_sc.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
            (faithfulRescaledCubeField F_sc
              (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
              (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))) k
            (schwartzO4N k (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F_s.1) -
          latticeSchwinger F_sc.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
            (faithfulRescaledCubeField F_sc
              (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
              (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))) k F_s.1)
        atTop (𝓝 0)) ∧
    ∃ (s₀ : ℕ) (c_uv v₀ : ℝ),
      0 < c_uv ∧ 0 < v₀ ∧
      let B := deepUVAfAlignedBump4D ℓ_conf hℓ s₀
      (∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
        (reflPairOffDiag B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos).1 x ≠ 0 →
        c_uv ≤ (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) ^ 2 *
          siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (twoLoopSpacing ℓ_conf M₁ m)
            (centred F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (plaqCubeCellField F_sc.wilsonPlaq)) 2 x) ∧
      (∀ᶠ m : ℕ in atTop,
        v₀ ≤ (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) ^ 2 *
          latVar F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (twoLoopSpacing ℓ_conf M₁ m)
            (plaqCubeCellField F_sc.wilsonPlaq) B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos) := by
  have hdim_pos : 0 < simpleLieDim L_sc := by
    have h3 : 3 ≤ simpleLieDim L_sc := three_le_finrank_lieTangent L_sc
    omega
  have hc_AF_sc : 0 < cAFCube d_sc F_sc.c_R (simpleLieDim L_sc) :=
    (cAFCube_and_twoPointRadialAF_laws F_sc L_sc hdim_pos one_pos).2.1
  have hlin := faithful_rescaled_hoffB_linear_factorial_of_simple F_sc hℓ hC_ann huv_pos huv_le1
    hK_top β_sc hann_uv
  have hoffB_sq : ∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
        |siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          (twoLoopSpacing ℓ_conf M₁ m)
          (faithfulRescaledCubeField F_sc
            (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
            (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤
          (2 * ((24 : ℝ) ^ 4 * C_ann) * (1 + δ_uv ^ (-7 : ℤ))) ^ k *
            (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3))) := by
    intro k δ hδ
    filter_upwards [hlin.2 k hδ] with m hm y hy_sh hy_bl
    have h1 := hm y hy_sh hy_bl
    have hfac_sq : (Nat.factorial k : ℝ) ≤ (Nat.factorial k : ℝ) ^ 2 := by
      rw [sq]; exact_mod_cast Nat.le_mul_self k.factorial
    have hC_nn : 0 ≤ (2 * ((24 : ℝ) ^ 4 * C_ann) * (1 + δ_uv ^ (-7 : ℤ))) ^ k :=
      pow_nonneg (by linarith [hlin.1]) k
    have hsh_nn : 0 ≤ 1 + δ ^ (-(4 * (k : ℤ) + 3)) := by
      linarith [zpow_nonneg hδ.le (-(4 * (k : ℤ) + 3))]
    exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac_sq hC_nn) hsh_nn)
  exact ⟨hc_AF_sc, hlin.1, hoffB_sq,
    faithful_rescaled_hrot_of_o4Haar_tendsto_zero F_sc hℓ β_sc K ho4_zero,
    faithful_hv_floor_of_offDiag_hLat_af F_sc hℓ hc_AF_sc K β_sc hLat_af⟩

private lemma continuous_latticeSchwinger_o4_inv_uspl
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℝ)
    (φ : Site4D N → (Link4D N → G) → ℝ) (k : ℕ) (F_s : OffDiagSchwartzSubmodule k) :
    Continuous (fun Q : Matrix.orthogonalGroup (Fin 4) ℝ ↦
      latticeSchwinger s β N a φ k (schwartzO4N k Q⁻¹ F_s.1)) := by
  set B_k : ℝ := max 0 (siteCorrBound s β N φ k)
  have hB0 : 0 ≤ B_k := le_max_left 0 _
  have hB_pt : ∀ x : SpacetimeN k, |siteCorr s β N a φ k x| ≤ B_k := fun x ↦
    (abs_siteCorr_le s β N a φ k x).trans (le_max_right 0 _)
  let S_lin : OffDiagSchwartzSubmodule k →ₗ[ℂ] ℂ :=
    (latticeSchwinger s β N a φ k).toLinearMap.comp (OffDiagSchwartzSubmodule k).subtype
  have hcont_id := continuous_offDiagO4_eval k S_lin
    (fun {δ} _ ↦ ⟨B_k, hB0, fun G hG ↦
      norm_latticeSchwinger_le_of_shell_bound s β N a φ k hB0
        (fun x _ ↦ hB_pt x) G.1 hG⟩) F_s
  exact hcont_id.comp continuous_inv

private lemma o4LinearCLM_norm_le_two_uspl (k : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) :
    ∃ L_Q : SpacetimeN k →L[ℝ] SpacetimeN k,
      (∀ x : SpacetimeN k, L_Q x = o4EquivN k Q x) ∧ ‖L_Q‖ ≤ 2 := by
  let L_lin : SpacetimeN k →ₗ[ℝ] SpacetimeN k :=
    { toFun := o4EquivN k Q
      map_add' := fun x y ↦ by
        funext i μ
        change (Q.1.mulVec (x i + y i)) μ = (Q.1.mulVec (x i)) μ + (Q.1.mulVec (y i)) μ
        rw [Matrix.mulVec_add, Pi.add_apply]
      map_smul' := fun c x ↦ by
        funext i μ
        change (Q.1.mulVec (c • x i)) μ = c * (Q.1.mulVec (x i)) μ
        rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] }
  have hbound : ∀ x : SpacetimeN k, ‖L_lin x‖ ≤ 2 * ‖x‖ := by
    intro x
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg zero_le_two (norm_nonneg x))]
    intro i
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg zero_le_two (norm_nonneg x))]
    intro μ
    rw [Real.norm_eq_abs]
    have hxi_sq : ∀ ν : Fin 4, (x i ν) ^ 2 ≤ ‖x‖ ^ 2 := fun ν ↦ by
      have h1 : |x i ν| ≤ ‖x‖ := by
        have ha : ‖x i ν‖ ≤ ‖x i‖ := norm_le_pi_norm (x i) ν
        have hb : ‖x i‖ ≤ ‖x‖ := norm_le_pi_norm x i
        rw [Real.norm_eq_abs] at ha
        exact ha.trans hb
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hns : euclidNormSq4 (o4EquivN k Q x i) ≤ (2 * ‖x‖) ^ 2 := by
      change euclidNormSq4 (o4Equiv4 Q (x i)) ≤ (2 * ‖x‖) ^ 2
      rw [euclidNormSq4_o4Equiv4, euclidNormSq4_eq]
      nlinarith [hxi_sq 0, hxi_sq 1, hxi_sq 2, hxi_sq 3]
    have hμ_sq : (o4EquivN k Q x i μ) ^ 2 ≤ (2 * ‖x‖) ^ 2 :=
      (Finset.single_le_sum (fun ν _ ↦ sq_nonneg (o4EquivN k Q x i ν))
        (Finset.mem_univ μ)).trans hns
    exact abs_le.mpr (abs_le_of_sq_le_sq' hμ_sq (mul_nonneg zero_le_two (norm_nonneg x)))
  exact ⟨L_lin.mkContinuous 2 hbound, fun _ ↦ rfl,
    LinearMap.mkContinuous_norm_le L_lin zero_le_two hbound⟩

private lemma symm_second_order_line_bound_uspl
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E → ℂ} (hG : ContDiff ℝ (2 : ℕ) G) {c h : E} {M₂ : ℝ} (hM₂ : 0 ≤ M₂)
    (hbnd : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ‖fderiv ℝ (fderiv ℝ G) (c + t • h)‖ ≤ M₂) :
    ‖(G (c + h) + G (c - h)) / 2 - G c‖ ≤ M₂ * ‖h‖ ^ 2 := by
  let ψ : ℝ → ℂ := fun t ↦ G (c + t • h) + G (c - t • h) - 2 * G c
  let dG_h : E → ℂ := fun z ↦ fderiv ℝ G z h
  let d2G_h : E → ℂ := fun z ↦ fderiv ℝ dG_h z h
  have hdG_diff : Differentiable ℝ G := hG.differentiable two_ne_zero
  have hd1_contDiff : ContDiff ℝ (1 : ℕ) (fderiv ℝ G) :=
    hG.fderiv_right (show (1 : WithTop ℕ∞) + 1 ≤ (2 : ℕ) by norm_num)
  have hd1_diff : Differentiable ℝ (fderiv ℝ G) := hd1_contDiff.differentiable one_ne_zero
  let ev_h : (E →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ h
  have hdGh_fderiv : ∀ z : E, fderiv ℝ dG_h z = ev_h.comp (fderiv ℝ (fderiv ℝ G) z) := fun z ↦
    ((ContinuousLinearMap.hasFDerivAt ev_h).comp z (hd1_diff z).hasFDerivAt).fderiv
  let ψ' : ℝ → ℂ := fun t ↦ dG_h (c + t • h) - dG_h (c - t • h)
  have hdψ : ∀ t : ℝ, HasDerivAt ψ (ψ' t) t := by
    intro t
    have hsm : HasDerivAt (fun s : ℝ ↦ s • h) h t :=
      ((hasDerivAt_id t).smul_const h).congr_deriv (one_smul ℝ h)
    have hc_pos : HasDerivAt (fun s : ℝ ↦ c + s • h) h t := hsm.const_add c
    have hc_neg : HasDerivAt (fun s : ℝ ↦ c - s • h) (-h) t :=
      ((hasDerivAt_const t c).sub hsm).congr_deriv (zero_sub h)
    have h1 : HasDerivAt (fun s : ℝ ↦ G (c + s • h)) (dG_h (c + t • h)) t :=
      (hdG_diff (c + t • h)).hasFDerivAt.comp_hasDerivAt t hc_pos
    have h2 : HasDerivAt (fun s : ℝ ↦ G (c - s • h)) (-dG_h (c - t • h)) t :=
      ((hdG_diff (c - t • h)).hasFDerivAt.comp_hasDerivAt t hc_neg).congr_deriv
        (map_neg (fderiv ℝ G (c - t • h)) h)
    exact ((h1.add h2).sub_const (2 * G c)).congr_deriv (sub_eq_add_neg _ _).symm
  have hdψ' : ∀ t : ℝ, HasDerivAt ψ' (d2G_h (c + t • h) + d2G_h (c - t • h)) t := by
    intro t
    have hsm : HasDerivAt (fun s : ℝ ↦ s • h) h t :=
      ((hasDerivAt_id t).smul_const h).congr_deriv (one_smul ℝ h)
    have hc_pos : HasDerivAt (fun s : ℝ ↦ c + s • h) h t := hsm.const_add c
    have hc_neg : HasDerivAt (fun s : ℝ ↦ c - s • h) (-h) t :=
      ((hasDerivAt_const t c).sub hsm).congr_deriv (zero_sub h)
    have hdGh_at : ∀ z : E, DifferentiableAt ℝ dG_h z := fun z ↦
      show DifferentiableAt ℝ dG_h z from ev_h.differentiableAt.comp z (hd1_diff z)
    have h1_raw := (hdGh_at (c + t • h)).hasFDerivAt.comp_hasDerivAt t hc_pos
    have h1 : HasDerivAt (fun s : ℝ ↦ dG_h (c + s • h)) (d2G_h (c + t • h)) t := h1_raw
    have h2 : HasDerivAt (fun s : ℝ ↦ dG_h (c - s • h)) (-d2G_h (c - t • h)) t :=
      ((hdGh_at (c - t • h)).hasFDerivAt.comp_hasDerivAt t hc_neg).congr_deriv
        (map_neg (fderiv ℝ dG_h (c - t • h)) h)
    exact (h1.sub h2).congr_deriv (sub_neg_eq_add _ _)
  have hd2_norm : ∀ z : E, ‖d2G_h z‖ ≤ ‖fderiv ℝ (fderiv ℝ G) z‖ * ‖h‖ ^ 2 := by
    intro z
    dsimp [d2G_h]
    rw [hdGh_fderiv z]
    change ‖fderiv ℝ (fderiv ℝ G) z h h‖ ≤ ‖fderiv ℝ (fderiv ℝ G) z‖ * ‖h‖ ^ 2
    calc ‖fderiv ℝ (fderiv ℝ G) z h h‖
        ≤ ‖fderiv ℝ (fderiv ℝ G) z h‖ * ‖h‖ := ContinuousLinearMap.le_opNorm _ h
      _ ≤ (‖fderiv ℝ (fderiv ℝ G) z‖ * ‖h‖) * ‖h‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ h) (norm_nonneg h)
      _ = ‖fderiv ℝ (fderiv ℝ G) z‖ * ‖h‖ ^ 2 := by ring
  have hψ'_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖ψ' t‖ ≤ 2 * M₂ * ‖h‖ ^ 2 * t := by
    intro t ht
    have h0 : ψ' 0 = 0 := by simp [ψ']
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := ψ') (f' := fun s ↦ d2G_h (c + s • h) + d2G_h (c - s • h))
      (s := Set.Icc 0 t)
      (fun s _ ↦ (hdψ' s).hasDerivWithinAt)
      (fun s hs ↦ by
        have hs1 : s ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hs.1], hs.2.trans ht.2⟩
        have hms1 : -s ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hs.2, ht.2], by linarith [hs.1]⟩
        have hb1 := (hd2_norm (c + s • h)).trans
          (mul_le_mul_of_nonneg_right (hbnd s hs1) (sq_nonneg ‖h‖))
        have hb2 : ‖d2G_h (c - s • h)‖ ≤ M₂ * ‖h‖ ^ 2 := by
          have heq : c - s • h = c + (-s) • h := by rw [neg_smul, sub_eq_add_neg]
          rw [heq]
          exact (hd2_norm (c + (-s) • h)).trans
            (mul_le_mul_of_nonneg_right (hbnd (-s) hms1) (sq_nonneg ‖h‖))
        calc ‖d2G_h (c + s • h) + d2G_h (c - s • h)‖
            ≤ ‖d2G_h (c + s • h)‖ + ‖d2G_h (c - s • h)‖ := norm_add_le _ _
          _ ≤ 2 * M₂ * ‖h‖ ^ 2 := by linarith)
      (convex_Icc 0 t) (Set.left_mem_Icc.mpr ht.1) (Set.right_mem_Icc.mpr ht.1)
    rw [h0, sub_zero, sub_zero, Real.norm_of_nonneg ht.1] at hmv
    exact hmv
  have hψ1_le : ‖ψ 1‖ ≤ 2 * M₂ * ‖h‖ ^ 2 := by
    have h0 : ψ 0 = 0 := by simp [ψ]; ring
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := ψ) (f' := ψ') (s := Set.Icc (0 : ℝ) 1) (C := 2 * M₂ * ‖h‖ ^ 2)
      (fun t _ ↦ (hdψ t).hasDerivWithinAt)
      (fun t ht ↦ (hψ'_le t ht).trans (mul_le_of_le_one_right (by positivity) ht.2))
      (convex_Icc 0 1) (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    rw [h0, sub_zero, sub_zero, Real.norm_of_nonneg zero_le_one, mul_one] at hmv
    exact hmv
  have hrel : (G (c + h) + G (c - h)) / 2 - G c = ψ 1 / 2 := by
    dsimp [ψ]
    simp only [one_smul]
    ring
  rw [hrel, norm_div, Complex.norm_ofNat]
  linarith [hψ1_le]

private lemma integral_cellIdx_mul_sub_midpoint_le_uspl
    {k : ℕ} {a R M₂ B_H : ℝ} (ha : 0 < a) (_ha1 : a ≤ 1)
    {G : SpacetimeN k → ℂ} (hG : ContDiff ℝ (2 : ℕ) G)
    (hG_supp : ∀ x : SpacetimeN k, G x ≠ 0 → ‖x‖ ≤ R)
    (hM₂ : 0 ≤ M₂) (hG_d2 : ∀ x : SpacetimeN k, ‖fderiv ℝ (fderiv ℝ G) x‖ ≤ M₂)
    (_hBH : 0 ≤ B_H) {H : (Fin k → Fin 4 → ℤ) → ℂ} (hH_bdd : ∀ n, ‖H n‖ ≤ B_H) :
    ‖(∫ x : SpacetimeN k, G x * H (cellIdx a k x)) -
        (∫ x : SpacetimeN k, G (cellMidpointN a k x) * H (cellIdx a k x))‖ ≤
      ((M₂ / 4) * Measure.real (volume : Measure (SpacetimeN k))
        {x : SpacetimeN k | ‖x‖ ≤ R + 2}) * B_H * a ^ 2 := by
  let dom_s : Set (SpacetimeN k) := {x : SpacetimeN k | ‖x‖ ≤ R + 2}
  have hdom_eq : dom_s = Metric.closedBall (0 : SpacetimeN k) (R + 2) := by
    ext x; simp [dom_s, Metric.mem_closedBall, dist_zero_right]
  have hdom_meas : MeasurableSet dom_s :=
    (isClosed_le continuous_norm continuous_const).measurableSet
  have hdom_cpt : IsCompact dom_s := hdom_eq ▸ isCompact_closedBall (0 : SpacetimeN k) (R + 2)
  have hdom_fin : volume dom_s < ⊤ := hdom_cpt.measure_lt_top
  obtain ⟨M_G₀, hMG₀⟩ := hdom_cpt.exists_bound_of_continuousOn hG.continuous.continuousOn
  set M_G : ℝ := max M_G₀ 0
  have hMG_nn : 0 ≤ M_G := le_max_right M_G₀ 0
  obtain ⟨hmpN, hnorm_mid, hae_refl⟩ := measurePreserving_cellReflectN ha k
  have hidx_m : Measurable (cellIdx a k) := measurable_cellIdx a k
  have hH_meas : Measurable (fun x : SpacetimeN k ↦ H (cellIdx a k x)) :=
    (measurable_of_countable H).comp hidx_m
  have hcm_meas : Measurable (cellMidpointN a k) := by
    refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun μ ↦ ?_
    have hcast : Measurable (fun z : ℤ ↦ (z : ℝ)) := measurable_of_countable _
    exact ((hcast.comp ((measurable_pi_apply μ).comp
      ((measurable_pi_apply i).comp hidx_m))).add measurable_const).mul measurable_const
  have hdom_cap : Integrable (dom_s.indicator fun _ ↦ M_G * B_H) volume :=
    (integrableOn_const hdom_fin.ne).integrable_indicator hdom_meas
  have hG_bdd : ∀ y : SpacetimeN k, ‖G y‖ ≤ M_G := fun y ↦ by
    by_cases hy : y ∈ dom_s
    · exact (hMG₀ y hy).trans (le_max_left M_G₀ 0)
    · have hy_gt : R + 2 < ‖y‖ := not_le.mp hy
      have h0 : G y = 0 := Classical.not_not.mp fun hne ↦ by linarith [hG_supp y hne]
      rw [h0, norm_zero]; exact hMG_nn
  have hint : Integrable (fun x : SpacetimeN k ↦ G x * H (cellIdx a k x)) volume := by
    refine hdom_cap.mono' (hG.continuous.measurable.mul hH_meas).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ dom_s
    · rw [Set.indicator_of_mem hx, norm_mul]
      exact mul_le_mul (hG_bdd x) (hH_bdd _) (norm_nonneg _) hMG_nn
    · rw [Set.indicator_of_notMem hx]
      have hx_gt : R + 2 < ‖x‖ := not_le.mp hx
      have h0 : G x = 0 := Classical.not_not.mp fun hne ↦ by linarith [hG_supp x hne]
      rw [h0, zero_mul, norm_zero]
  have hrefl_int : Integrable
      (fun x : SpacetimeN k ↦ G (cellReflectN a k x) * H (cellIdx a k x)) volume :=
    (hmpN.integrable_comp hint.aestronglyMeasurable |>.mpr hint).congr
      (hae_refl.mono fun x hx ↦ by dsimp only [Function.comp_apply]; rw [hx.1])
  have hrefl_eq : (∫ x : SpacetimeN k, G (cellReflectN a k x) * H (cellIdx a k x)) =
      ∫ x : SpacetimeN k, G x * H (cellIdx a k x) := by
    have h1 : (∫ x : SpacetimeN k, G (cellReflectN a k x) * H (cellIdx a k x)) =
        ∫ x : SpacetimeN k, G (cellReflectN a k x) * H (cellIdx a k (cellReflectN a k x)) :=
      integral_congr_ae (hae_refl.mono fun x hx ↦ by dsimp only; rw [hx.1])
    have hmap_m : AEStronglyMeasurable (fun x : SpacetimeN k ↦ G x * H (cellIdx a k x))
        (Measure.map (cellReflectN a k) volume) := by
      rw [hmpN.map_eq]; exact hint.aestronglyMeasurable
    rw [h1, ← integral_map hmpN.measurable.aemeasurable hmap_m, hmpN.map_eq]
  have havg_eq : (∫ x : SpacetimeN k, G x * H (cellIdx a k x)) =
      ∫ x : SpacetimeN k, ((G x + G (cellReflectN a k x)) / 2) * H (cellIdx a k x) := by
    have hpt : ∀ x : SpacetimeN k,
        ((G x + G (cellReflectN a k x)) / 2) * H (cellIdx a k x) =
        (1 / 2 : ℂ) * (G x * H (cellIdx a k x) + G (cellReflectN a k x) * H (cellIdx a k x)) :=
      fun x ↦ by ring
    simp_rw [hpt]
    rw [integral_const_mul, integral_add hint hrefl_int, hrefl_eq]
    ring
  have hmid_int : Integrable
      (fun x : SpacetimeN k ↦ G (cellMidpointN a k x) * H (cellIdx a k x)) volume := by
    refine hdom_cap.mono'
      ((hG.continuous.measurable.comp hcm_meas).mul hH_meas).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ dom_s
    · rw [Set.indicator_of_mem hx, norm_mul]
      exact mul_le_mul (hG_bdd _) (hH_bdd _) (norm_nonneg _) hMG_nn
    · rw [Set.indicator_of_notMem hx]
      have hx_gt : R + 2 < ‖x‖ := not_le.mp hx
      have hd := hnorm_mid x
      have hcm_gt : R < ‖cellMidpointN a k x‖ := by
        have ht := norm_sub_norm_le x (x - cellMidpointN a k x)
        rw [sub_sub_cancel] at ht
        linarith
      have h0 : G (cellMidpointN a k x) = 0 :=
        Classical.not_not.mp fun hne ↦ by linarith [hG_supp _ hne]
      rw [h0, zero_mul, norm_zero]
  have havg_int : Integrable
      (fun x : SpacetimeN k ↦ ((G x + G (cellReflectN a k x)) / 2) * H (cellIdx a k x)) volume := by
    have hpt : (fun x : SpacetimeN k ↦
        ((G x + G (cellReflectN a k x)) / 2) * H (cellIdx a k x)) =
        fun x ↦ (1 / 2 : ℂ) *
          (G x * H (cellIdx a k x) + G (cellReflectN a k x) * H (cellIdx a k x)) := by
      funext x; ring
    rw [hpt]
    exact (hint.add hrefl_int).const_mul _
  rw [havg_eq, ← integral_sub havg_int hmid_int]
  have hdom_int2 : Integrable
      (dom_s.indicator fun _ : SpacetimeN k ↦ ((M₂ / 4) * a ^ 2) * B_H) volume :=
    (integrableOn_const hdom_fin.ne).integrable_indicator hdom_meas
  calc ‖∫ x : SpacetimeN k,
          (((G x + G (cellReflectN a k x)) / 2) * H (cellIdx a k x) -
            G (cellMidpointN a k x) * H (cellIdx a k x))‖
      ≤ ∫ x : SpacetimeN k,
          dom_s.indicator (fun _ ↦ ((M₂ / 4) * a ^ 2) * B_H) x := by
        refine norm_integral_le_of_norm_le hdom_int2 (hae_refl.mono fun x hx_ae ↦ ?_)
        by_cases hx_in : x ∈ dom_s
        · rw [Set.indicator_of_mem hx_in]
          set c := cellMidpointN a k x
          set h := x - c
          have hplus : c + h = x := add_sub_cancel c x
          have hminus : c - h = cellReflectN a k x := by
            have hr : cellReflectN a k x - c = -h := hx_ae.2.2
            calc c - h = c + -h := sub_eq_add_neg c h
              _ = c + (cellReflectN a k x - c) := by rw [hr]
              _ = cellReflectN a k x := add_sub_cancel c _
          have hh_le : ‖h‖ ≤ a / 2 := hnorm_mid x
          have hsymm := symm_second_order_line_bound_uspl hG hM₂ fun t _ ↦ hG_d2 (c + t • h)
          rw [hplus, hminus] at hsymm
          have hsymm_a2 : ‖(G x + G (cellReflectN a k x)) / 2 - G c‖ ≤ (M₂ / 4) * a ^ 2 := by
            have hsq : ‖h‖ ^ 2 ≤ (a / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg h) hh_le 2
            calc ‖(G x + G (cellReflectN a k x)) / 2 - G c‖
                ≤ M₂ * ‖h‖ ^ 2 := hsymm
              _ ≤ M₂ * (a / 2) ^ 2 := mul_le_mul_of_nonneg_left hsq hM₂
              _ = (M₂ / 4) * a ^ 2 := by ring
          have hfac : ((G x + G (cellReflectN a k x)) / 2) * H (cellIdx a k x) -
              G c * H (cellIdx a k x) =
              ((G x + G (cellReflectN a k x)) / 2 - G c) * H (cellIdx a k x) := by ring
          rw [hfac, norm_mul]
          exact mul_le_mul hsymm_a2 (hH_bdd _) (norm_nonneg _) (by positivity)
        · rw [Set.indicator_of_notMem hx_in]
          have hx_gt : R + 2 < ‖x‖ := not_le.mp hx_in
          have hd := hnorm_mid x
          have hcm_gt : R < ‖cellMidpointN a k x‖ := by
            have ht := norm_sub_norm_le x (x - cellMidpointN a k x)
            rw [sub_sub_cancel] at ht
            linarith
          have hr_gt : R < ‖cellReflectN a k x‖ := by
            have heq_r : cellReflectN a k x =
                cellMidpointN a k x - (x - cellMidpointN a k x) := by
              rw [sub_eq_add_neg, ← hx_ae.2.2, add_sub_cancel]
            have ht1 := norm_sub_norm_le x (x - cellMidpointN a k x)
            rw [sub_sub_cancel] at ht1
            have ht2 := norm_sub_norm_le (cellMidpointN a k x) (x - cellMidpointN a k x)
            rw [← heq_r] at ht2
            linarith
          have h0_x : G x = 0 := Classical.not_not.mp fun hne ↦ by linarith [hG_supp x hne]
          have h0_r : G (cellReflectN a k x) = 0 :=
            Classical.not_not.mp fun hne ↦ by linarith [hG_supp _ hne]
          have h0_c : G (cellMidpointN a k x) = 0 :=
            Classical.not_not.mp fun hne ↦ by linarith [hG_supp _ hne]
          rw [h0_x, h0_r, h0_c]
          simp
    _ = ((M₂ / 4) * Measure.real (volume : Measure (SpacetimeN k)) dom_s) * B_H * a ^ 2 := by
        rw [integral_indicator_const _ hdom_meas, smul_eq_mul]
        dsimp [Measure.real]
        ring

private lemma schwartz_o4_d2_global_bound_uspl {k : ℕ} {δ R_s : ℝ}
    (F_s : OffDiagSchwartzSubmodule k) (hsep : IsOffDiagWithSep k δ R_s F_s.1) :
    ∃ M_F : ℝ, 0 ≤ M_F ∧
      ∀ Q : Matrix.orthogonalGroup (Fin 4) ℝ,
        ContDiff ℝ (2 : ℕ) (fun x : SpacetimeN k ↦ schwartzO4N k Q⁻¹ F_s.1 x) ∧
        (∀ x : SpacetimeN k, schwartzO4N k Q⁻¹ F_s.1 x ≠ 0 →
          ‖x‖ ≤ R_s ∧ x ∈ offDiagShell4D k δ ∧
            ∀ i : Fin k, euclidNormSq4 (x i) ≤ R_s ^ 2) ∧
        (∀ x : SpacetimeN k,
          ‖fderiv ℝ (fderiv ℝ
            (fun z : SpacetimeN k ↦ schwartzO4N k Q⁻¹ F_s.1 z)) x‖ ≤ 4 * M_F) := by
  have hRs_pos : 0 < R_s := hsep.2.1
  have hF_cd2 : ContDiff ℝ (2 : ℕ) (fun x : SpacetimeN k ↦ F_s.1 x) :=
    F_s.1.smooth'.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  have hF_d1_cd1 : ContDiff ℝ (1 : ℕ) (fderiv ℝ (fun x : SpacetimeN k ↦ F_s.1 x)) :=
    hF_cd2.fderiv_right (show (1 : WithTop ℕ∞) + 1 ≤ (2 : ℕ) by norm_num)
  have hF_d2_cont : Continuous
      (fun x : SpacetimeN k ↦ ‖fderiv ℝ (fderiv ℝ (fun z : SpacetimeN k ↦ F_s.1 z)) x‖) :=
    (hF_d1_cd1.continuous_fderiv one_ne_zero).norm
  obtain ⟨M_F₀, hMF₀⟩ :=
    (isCompact_closedBall (0 : SpacetimeN k) (R_s + 1)).exists_bound_of_continuousOn
      hF_d2_cont.continuousOn
  set M_F : ℝ := max M_F₀ 0
  have hMF_nn : 0 ≤ M_F := le_max_right M_F₀ 0
  have hF_d2_bdd : ∀ y : SpacetimeN k,
      ‖fderiv ℝ (fderiv ℝ (fun z : SpacetimeN k ↦ F_s.1 z)) y‖ ≤ M_F := by
    intro y
    by_cases hy : y ∈ Metric.closedBall (0 : SpacetimeN k) (R_s + 1)
    · have hb := hMF₀ y hy
      rw [Real.norm_of_nonneg (norm_nonneg _)] at hb
      exact hb.trans (le_max_left M_F₀ 0)
    · have hzero_nhd : ∀ᶠ z : SpacetimeN k in 𝓝 y, F_s.1 z = 0 := by
        rw [Metric.mem_closedBall, dist_zero_right] at hy
        have hgt : R_s + 1 < ‖y‖ := not_le.mp hy
        have hopen : IsOpen {z : SpacetimeN k | R_s < ‖z‖} :=
          isOpen_lt continuous_const continuous_norm
        filter_upwards [hopen.mem_nhds (by linarith : R_s < ‖y‖)] with z hz
        by_contra hne
        have hle_R : ‖z‖ ≤ R_s := by
          rw [pi_norm_le_iff_of_nonneg hRs_pos.le]
          intro i
          rw [pi_norm_le_iff_of_nonneg hRs_pos.le]
          intro μ
          rw [Real.norm_eq_abs]
          have hi := (hsep.2.2 z hne).1 i
          have hμ : (z i μ) ^ 2 ≤ R_s ^ 2 :=
            (Finset.single_le_sum (fun ν _ ↦ sq_nonneg (z i ν)) (Finset.mem_univ μ)).trans hi
          exact abs_le.mpr (abs_le_of_sq_le_sq' hμ hRs_pos.le)
        linarith [show R_s < ‖z‖ from hz]
      have hf1_zero : ∀ᶠ w : SpacetimeN k in 𝓝 y,
          fderiv ℝ (fun z : SpacetimeN k ↦ F_s.1 z) w = 0 := by
        obtain ⟨U, hU_sub, hU_open, hyU⟩ := mem_nhds_iff.mp hzero_nhd
        filter_upwards [hU_open.mem_nhds hyU] with w hw
        have hw_z : (fun z : SpacetimeN k ↦ F_s.1 z) =ᶠ[𝓝 w] (fun _ ↦ (0 : ℂ)) :=
          Filter.mem_of_superset (hU_open.mem_nhds hw) hU_sub
        rw [hw_z.fderiv_eq, fderiv_const_apply]
      have heq : fderiv ℝ (fun z : SpacetimeN k ↦ F_s.1 z) =ᶠ[𝓝 y]
          (fun _ ↦ (0 : SpacetimeN k →L[ℝ] ℂ)) := hf1_zero
      rw [heq.fderiv_eq, fderiv_const_apply, norm_zero]
      exact hMF_nn
  refine ⟨M_F, hMF_nn, fun Q ↦ ?_⟩
  set G_Q : SpacetimeN k → ℂ := fun x ↦ schwartzO4N k Q⁻¹ F_s.1 x
  have hGQ_supp : ∀ x : SpacetimeN k, G_Q x ≠ 0 →
      ‖x‖ ≤ R_s ∧ x ∈ offDiagShell4D k δ ∧
        (∀ i : Fin k, euclidNormSq4 (x i) ≤ R_s ^ 2) := by
    intro x hx
    have hF_ne : F_s.1 (o4EquivN k Q⁻¹ x) ≠ 0 := hx
    have hb := (hsep.2.2 _ hF_ne).1
    have hs := (hsep.2.2 _ hF_ne).2
    have hxi_sq : ∀ i : Fin k, euclidNormSq4 (x i) ≤ R_s ^ 2 := fun i ↦ by
      rw [← euclidNormSq4_o4Equiv4 Q⁻¹ (x i)]
      exact hb i
    have hnorm : ‖x‖ ≤ R_s := by
      rw [pi_norm_le_iff_of_nonneg hRs_pos.le]
      intro i
      rw [pi_norm_le_iff_of_nonneg hRs_pos.le]
      intro μ
      rw [Real.norm_eq_abs]
      have hμ : (x i μ) ^ 2 ≤ R_s ^ 2 :=
        (Finset.single_le_sum (fun ν _ ↦ sq_nonneg (x i ν)) (Finset.mem_univ μ)).trans (hxi_sq i)
      exact abs_le.mpr (abs_le_of_sq_le_sq' hμ hRs_pos.le)
    have hsh : x ∈ offDiagShell4D k δ := by
      intro i j hij
      have hsub : o4EquivN k Q⁻¹ x i - o4EquivN k Q⁻¹ x j = o4Equiv4 Q⁻¹ (x i - x j) := by
        funext μ
        change (Q⁻¹.1.mulVec (x i)) μ - (Q⁻¹.1.mulVec (x j)) μ = (Q⁻¹.1.mulVec (x i - x j)) μ
        rw [Matrix.mulVec_sub, Pi.sub_apply]
      have hij_s := hs i j hij
      rwa [hsub, euclidNormSq4_o4Equiv4] at hij_s
    exact ⟨hnorm, hsh, hxi_sq⟩
  obtain ⟨L_Q, hLQ_apply, hLQ_norm⟩ := o4LinearCLM_norm_le_two_uspl k Q⁻¹
  have hGQ_eq : G_Q = (fun z : SpacetimeN k ↦ F_s.1 z) ∘ L_Q := by
    funext x
    change F_s.1 (o4EquivN k Q⁻¹ x) = F_s.1 (L_Q x)
    rw [hLQ_apply x]
  have hGQ_cd2 : ContDiff ℝ (2 : ℕ) G_Q := by
    rw [hGQ_eq]
    exact hF_cd2.comp L_Q.contDiff
  refine ⟨hGQ_cd2, hGQ_supp, fun x ↦ ?_⟩
  have hf1 : fderiv ℝ G_Q = fun z : SpacetimeN k ↦
      (fderiv ℝ (fun w : SpacetimeN k ↦ F_s.1 w) (L_Q z)).comp L_Q := by
    funext z
    rw [hGQ_eq]
    exact ((hF_cd2.differentiable two_ne_zero (L_Q z)).hasFDerivAt.comp z L_Q.hasFDerivAt).fderiv
  let postL_lin : (SpacetimeN k →L[ℝ] ℂ) →ₗ[ℝ] (SpacetimeN k →L[ℝ] ℂ) :=
    { toFun := fun T ↦ T.comp L_Q
      map_add' := fun T₁ T₂ ↦ ContinuousLinearMap.add_comp T₁ T₂ L_Q
      map_smul' := fun c T ↦ ContinuousLinearMap.smul_comp c T L_Q }
  have hpost_bdd : ∀ T : SpacetimeN k →L[ℝ] ℂ, ‖postL_lin T‖ ≤ 2 * ‖T‖ := fun T ↦
    (ContinuousLinearMap.opNorm_comp_le T L_Q).trans
      (by nlinarith [norm_nonneg T, hLQ_norm])
  let postL : (SpacetimeN k →L[ℝ] ℂ) →L[ℝ] (SpacetimeN k →L[ℝ] ℂ) :=
    postL_lin.mkContinuous 2 hpost_bdd
  have hpost_norm : ∀ T : SpacetimeN k →L[ℝ] ℂ, ‖postL T‖ ≤ 2 * ‖T‖ := hpost_bdd
  have hf1' : fderiv ℝ G_Q = postL ∘ (fderiv ℝ (fun w : SpacetimeN k ↦ F_s.1 w) ∘ L_Q) := hf1
  have hf2 : fderiv ℝ (fderiv ℝ G_Q) x =
      postL.comp ((fderiv ℝ (fderiv ℝ (fun w : SpacetimeN k ↦ F_s.1 w)) (L_Q x)).comp L_Q) := by
    rw [hf1']
    have hd_in := ((hF_d1_cd1.differentiable one_ne_zero (L_Q x)).hasFDerivAt.comp x
      L_Q.hasFDerivAt)
    exact (postL.hasFDerivAt.comp x hd_in).fderiv
  rw [hf2]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  change ‖postL (fderiv ℝ (fderiv ℝ (fun w : SpacetimeN k ↦ F_s.1 w)) (L_Q x) (L_Q v))‖ ≤ _
  calc ‖postL (fderiv ℝ (fderiv ℝ (fun w : SpacetimeN k ↦ F_s.1 w)) (L_Q x) (L_Q v))‖
      ≤ 2 * ‖fderiv ℝ (fderiv ℝ (fun w : SpacetimeN k ↦ F_s.1 w)) (L_Q x) (L_Q v)‖ :=
        hpost_norm _
    _ ≤ 2 * (‖fderiv ℝ (fderiv ℝ (fun w : SpacetimeN k ↦ F_s.1 w)) (L_Q x)‖ * ‖L_Q v‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) zero_le_two
    _ ≤ 2 * (M_F * (2 * ‖v‖)) := by
        refine mul_le_mul_of_nonneg_left ?_ zero_le_two
        exact mul_le_mul (hF_d2_bdd (L_Q x))
          ((L_Q.le_opNorm v).trans (mul_le_mul_of_nonneg_right hLQ_norm (norm_nonneg v)))
          (norm_nonneg _) hMF_nn
    _ = 4 * M_F * ‖v‖ := by ring

private lemma cellMidpointN_shell_and_ball_uspl {k : ℕ} {a_m δ R_s R_q : ℝ}
    (ha_pos : 0 < a_m) (ha_le1 : a_m ≤ 1) (ha_leδ : a_m ≤ δ / 8)
    (hRs_pos : 0 < R_s) (hRq_ge : 2 * R_s + 2 ≤ R_q) :
    (∀ x : SpacetimeN k, (∀ i : Fin k, euclidNormSq4 (x i) ≤ R_s ^ 2) →
      cellMidpointN a_m k x ∈ ballN k R_q) ∧
    (∀ x : SpacetimeN k, x ∈ offDiagShell4D k δ →
      cellMidpointN a_m k x ∈ offDiagShell4D k (δ / 2)) := by
  refine ⟨fun x hx_sq i ↦ ?_, fun x hx i j hij ↦ ?_⟩
  · set c := cellMidpointN a_m k x
    have hdiff_coord : ∀ μ : Fin 4, |c i μ - x i μ| ≤ a_m / 2 := fun μ ↦ by
      rw [abs_sub_comm]
      have hnorm := (measurePreserving_cellReflectN ha_pos k).2.1 x
      have hp := (pi_norm_le_iff_of_nonneg (half_pos ha_pos).le).mp hnorm i
      have hμ := (pi_norm_le_iff_of_nonneg (half_pos ha_pos).le).mp hp μ
      rwa [Real.norm_eq_abs] at hμ
    have herr_sq : euclidNormSq4 (c i - x i) ≤ a_m ^ 2 := by
      have hcoord : ∀ μ : Fin 4, ((c i - x i) μ) ^ 2 ≤ (a_m / 2) ^ 2 := fun μ ↦ by
        rw [Pi.sub_apply, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hdiff_coord μ) 2
      rw [euclidNormSq4_eq]
      linarith [hcoord 0, hcoord 1, hcoord 2, hcoord 3]
    have hsplit : c i = x i + (c i - x i) := by
      funext μ; simp only [Pi.add_apply, Pi.sub_apply]; ring
    have h2 := euclidNormSq4_add_le_two_mul (x i) (c i - x i)
    rw [← hsplit] at h2
    have hxi := hx_sq i
    have ha_sq1 : a_m ^ 2 ≤ 1 := by nlinarith [ha_pos, ha_le1]
    have hle_2R : euclidNormSq4 (c i) ≤ (2 * R_s + 2) ^ 2 := by nlinarith [hRs_pos]
    exact hle_2R.trans (pow_le_pow_left₀ (by positivity) hRq_ge 2)
  · set c := cellMidpointN a_m k x
    have hdiff_coord : ∀ (p : Fin k) (μ : Fin 4), |x p μ - c p μ| ≤ a_m / 2 := by
      intro p μ
      have hnorm := (measurePreserving_cellReflectN ha_pos k).2.1 x
      have hp := (pi_norm_le_iff_of_nonneg (half_pos ha_pos).le).mp hnorm p
      have hμ := (pi_norm_le_iff_of_nonneg (half_pos ha_pos).le).mp hp μ
      rwa [Real.norm_eq_abs] at hμ
    have herr_sq : euclidNormSq4 ((x i - x j) - (c i - c j)) ≤ 4 * a_m ^ 2 := by
      have hcoord : ∀ μ : Fin 4, (((x i - x j) - (c i - c j)) μ) ^ 2 ≤ a_m ^ 2 := fun μ ↦ by
        have heq : ((x i - x j) - (c i - c j)) μ = (x i μ - c i μ) - (x j μ - c j μ) := by
          simp only [Pi.sub_apply]; ring
        rw [heq]
        have habs : |(x i μ - c i μ) - (x j μ - c j μ)| ≤ a_m :=
          (abs_sub _ _).trans (by linarith [hdiff_coord i μ, hdiff_coord j μ])
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      rw [euclidNormSq4_eq]
      linarith [hcoord 0, hcoord 1, hcoord 2, hcoord 3]
    have hsplit : x i - x j = (c i - c j) + ((x i - x j) - (c i - c j)) := by
      funext μ; simp only [Pi.add_apply, Pi.sub_apply]; ring
    have h2 := euclidNormSq4_add_le_two_mul (c i - c j) ((x i - x j) - (c i - c j))
    rw [← hsplit] at h2
    have hx_ij : δ ^ 2 ≤ euclidNormSq4 (x i - x j) := hx i j hij
    have ha_sq : a_m ^ 2 ≤ (δ / 8) ^ 2 := pow_le_pow_left₀ ha_pos.le ha_leδ 2
    nlinarith

/-- **UCSB3c (`midpoint_siteCorrSites_tendsto_implies_o4Haar_and_hrot`):**
    Arbitrary-rate / logarithmic-rate upgrade of `UCCL2`
    (`midpoint_siteCorrSites_symanzik_implies_hsym_and_hrot`):
    given quarter-box `hoff_shell` and discrete cell-midpoint `siteCorrSites` convergence to an
    `O(4)`-invariant `C²` continuum kernel `K_iso m` at **any** vanishing rate `ε_mid : ℕ → ℝ`
    (`0 ≤ ε_mid m`, `Tendsto ε_mid atTop (𝓝 0)` — in particular the 4D marginal Weyl contraction
    rate `C_weyl * ((m : ℝ) + 1) ^ (-(7 / 11 : ℝ)) → 0` from `USCW2`!), proves BOTH
    `‖latticeSchwinger - o4HaarIsoSchwinger‖ → 0` (`2 ≤ k`) AND `hrot` across all `k : ℕ`. -/
theorem midpoint_siteCorrSites_tendsto_implies_o4Haar_and_hrot
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    (β_sc : ℕ → ℝ) (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop)
    (hoff_shell : ∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ {δ : ℝ}, 0 < δ →
      ∃ B_shell : ℝ, 0 ≤ B_shell ∧ ∀ᶠ m : ℕ in atTop,
        ∀ x ∈ offDiagShell4D k δ,
          x ∈ ballN k ((twoLoopTorusSide M₀ K m : ℝ) * twoLoopSpacing ℓ_conf M₀ m / 4) →
          |siteCorr F_sc.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
            (faithfulRescaledCubeField F_sc
              (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m) (β_sc m)
              (cube4 (twoLoopTorusSide M₀ K m))) k x| ≤ B_shell)
    (hmid_tendsto : ∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ {δ R_s : ℝ} (F_s : OffDiagSchwartzSubmodule k),
      IsOffDiagWithSep k δ R_s F_s.1 →
      ∃ (K_iso : ℕ → SpacetimeN k → ℝ) (ε_mid : ℕ → ℝ) (C_reg : ℝ) (p_k : ℕ),
        (∀ m : ℕ, 0 ≤ ε_mid m) ∧
        Tendsto ε_mid atTop (𝓝 0) ∧
        0 ≤ C_reg ∧
        (∀ (m : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (x : SpacetimeN k),
          K_iso m (o4EquivN k Q x) = K_iso m x) ∧
        (∀ (m : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ),
          ContDiff ℝ (2 : ℕ)
            (fun x : SpacetimeN k ↦ schwartzO4N k Q⁻¹ F_s.1 x * ((K_iso m x : ℝ) : ℂ))) ∧
        ∀ᶠ m : ℕ in atTop,
          let a_m := twoLoopSpacing ℓ_conf M₀ m
          let N_m := twoLoopTorusSide M₀ K m
          let φ_m := faithfulRescaledCubeField F_sc
            (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m) (β_sc m) (cube4 N_m)
          (∀ (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (x : SpacetimeN k),
            ‖fderiv ℝ (fderiv ℝ
              (fun z : SpacetimeN k ↦ schwartzO4N k Q⁻¹ F_s.1 z * ((K_iso m z : ℝ) : ℂ))) x‖ ≤
              C_reg * (1 + |Real.log a_m|) ^ p_k) ∧
          (∀ n : Fin k → Fin 4 → ℤ,
            gridMidpointN a_m k n ∈ offDiagShell4D k δ →
            (∀ i : Fin k, euclidNormSq4 (gridMidpointN a_m k n i) ≤ R_s ^ 2) →
            |siteCorrSites F_sc.wilsonPlaq (β_sc m) (cube4 N_m) φ_m k
                (fun i ↦ idxSite (cube4 N_m) (n i)) -
              K_iso m (gridMidpointN a_m k n)| ≤
              ε_mid m)) :
    (∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ (F_s : OffDiagSchwartzSubmodule k),
      Tendsto (fun m : ℕ ↦
        let a_m := twoLoopSpacing ℓ_conf M₀ m
        let φ_m := faithfulRescaledCubeField F_sc
          (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m) (β_sc m)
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
            (faithfulRescaledCubeField F_sc
              (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m) (β_sc m)
              (cube4 (twoLoopTorusSide M₀ K m))) k
            (schwartzO4N k (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F_s.1) -
          latticeSchwinger F_sc.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
            (faithfulRescaledCubeField F_sc
              (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m) (β_sc m)
              (cube4 (twoLoopTorusSide M₀ K m))) k F_s.1)
        atTop (𝓝 0)) := by
  have ho4_zero : ∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ (F_s : OffDiagSchwartzSubmodule k),
      Tendsto (fun m : ℕ ↦
        let a_m := twoLoopSpacing ℓ_conf M₀ m
        let φ_m := faithfulRescaledCubeField F_sc
          (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m) (β_sc m)
          (cube4 (twoLoopTorusSide M₀ K m))
        ‖latticeSchwinger F_sc.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m k F_s.1 -
          o4HaarIsoSchwinger F_sc.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m k F_s.1‖)
        atTop (𝓝 0) := by
    intro k hk F_s
    obtain ⟨δ, R_s, hsep⟩ := F_s.2
    have hδ_pos : 0 < δ := hsep.1
    have hRs_pos : 0 < R_s := hsep.2.1
    have hM₀_pos : 0 < M₀ := Nat.pos_of_ne_zero (NeZero.ne M₀)
    obtain ⟨ha_pos, -, -, ha_zero⟩ := twoLoopSpacing_properties hℓ hM₀_pos
    obtain ⟨B_shell, hB_nn, hev_shell⟩ := hoff_shell hk (half_pos hδ_pos)
    obtain ⟨K_iso, ε_mid, C_reg, p_k, hε_nn, hε_zero, hCreg_nn, hK_inv, hPK_cd2, hev_mid⟩ :=
      hmid_tendsto hk F_s hsep
    obtain ⟨M_F, hMF_nn, hGQ_props⟩ := schwartz_o4_d2_global_bound_uspl F_s hsep
    let I_iso : ℕ → SchwartzMap (SpacetimeN k) ℂ → ℂ := fun m G ↦
      ∫ x : SpacetimeN k, G x * ((K_iso m x : ℝ) : ℂ)
    have hI_inv : ∀ (m : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ),
        I_iso m (schwartzO4N k Q⁻¹ F_s.1) = I_iso m F_s.1 := by
      intro m Q
      dsimp [I_iso]
      have hpt : ∀ x : SpacetimeN k,
          schwartzO4N k Q⁻¹ F_s.1 x * ((K_iso m x : ℝ) : ℂ) =
            F_s.1 (o4EquivN k Q⁻¹ x) * ((K_iso m (o4EquivN k Q⁻¹ x) : ℝ) : ℂ) := fun x ↦ by
        rw [hK_inv m Q⁻¹ x]; rfl
      rw [integral_congr_ae (Eventually.of_forall hpt)]
      exact MeasurePreserving.integral_comp'
        (f := (o4EquivN k Q⁻¹).toHomeomorph.toMeasurableEquiv)
        (measurePreserving_o4EquivN k Q⁻¹)
        (fun y : SpacetimeN k ↦ F_s.1 y * ((K_iso m y : ℝ) : ℂ))
    set V_ball : ℝ := Measure.real (volume : Measure (SpacetimeN k))
      {x : SpacetimeN k | ‖x‖ ≤ R_s + 2}
    have hV_nn : 0 ≤ V_ball := ENNReal.toReal_nonneg
    set M_sup_F : ℝ := max ((SchwartzMap.seminorm ℂ 0 0) F_s.1) 0
    have hMsup_nn : 0 ≤ M_sup_F := le_max_right _ 0
    have hF_pt_bdd : ∀ y : SpacetimeN k, ‖F_s.1 y‖ ≤ M_sup_F := fun y ↦
      (SchwartzMap.norm_le_seminorm ℂ F_s.1 y).trans (le_max_left _ 0)
    set C_quad : ℝ := ((4 * M_F / 4) * V_ball) * B_shell + (C_reg / 4) * V_ball
    let E_quad : ℕ → ℝ := fun m ↦
      C_quad * (twoLoopSpacing ℓ_conf M₀ m) ^ 2 *
        (1 + |Real.log (twoLoopSpacing ℓ_conf M₀ m)|) ^ p_k +
      (V_ball * M_sup_F) * ε_mid m
    have hev_a1 : ∀ᶠ m : ℕ in atTop, twoLoopSpacing ℓ_conf M₀ m ≤ 1 :=
      ha_zero.eventually (ge_mem_nhds one_pos)
    have hev_aδ : ∀ᶠ m : ℕ in atTop, twoLoopSpacing ℓ_conf M₀ m ≤ δ / 8 :=
      ha_zero.eventually (ge_mem_nhds (by positivity : 0 < δ / 8))
    have hIR := (twoLoopTorusSide_physical_ir hℓ hM₀_pos hK_top).2
    have hev_ir : ∀ᶠ m : ℕ in atTop,
        4 * (2 * R_s + 2) ≤ (twoLoopTorusSide M₀ K m : ℝ) * twoLoopSpacing ℓ_conf M₀ m :=
      hIR.eventually (eventually_ge_atTop (4 * (2 * R_s + 2)))
    have hev_Q : ∀ᶠ m : ℕ in atTop, ∀ Q : Matrix.orthogonalGroup (Fin 4) ℝ,
        let a_m := twoLoopSpacing ℓ_conf M₀ m
        let φ_m := faithfulRescaledCubeField F_sc
          (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m) (β_sc m)
          (cube4 (twoLoopTorusSide M₀ K m))
        ‖latticeSchwinger F_sc.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m k (schwartzO4N k Q⁻¹ F_s.1) -
          I_iso m (schwartzO4N k Q⁻¹ F_s.1)‖ ≤ E_quad m := by
      filter_upwards [hev_shell, hev_mid, hev_a1, hev_aδ, hev_ir] with
        m hm_shell hm_mid ha_le1 ha_leδ hm_ir Q
      set a_m := twoLoopSpacing ℓ_conf M₀ m
      set N_m := twoLoopTorusSide M₀ K m
      set φ_m := faithfulRescaledCubeField F_sc
        (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m) (β_sc m) (cube4 N_m)
      have ha_pos_m : 0 < a_m := ha_pos m
      have hε_m : 0 ≤ ε_mid m := hε_nn m
      set G_Q : SpacetimeN k → ℂ := fun x ↦ schwartzO4N k Q⁻¹ F_s.1 x
      obtain ⟨hGQ_cd2, hGQ_supp, hGQ_d2_bdd⟩ := hGQ_props Q
      set R_q : ℝ := (N_m : ℝ) * a_m / 4
      have hRq_ge : 2 * R_s + 2 ≤ R_q := by dsimp [R_q, N_m, a_m]; linarith [hm_ir]
      let H_trunc : (Fin k → Fin 4 → ℤ) → ℂ := fun n ↦
        open Classical in
        if gridMidpointN a_m k n ∈ offDiagShell4D k (δ / 2) ∧
            gridMidpointN a_m k n ∈ ballN k R_q then
          ((siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 N_m) a_m φ_m k
            (gridMidpointN a_m k n) : ℝ) : ℂ)
        else 0
      have hH_bdd : ∀ n : Fin k → Fin 4 → ℤ, ‖H_trunc n‖ ≤ B_shell := by
        intro n
        dsimp only [H_trunc]
        split_ifs with hn
        · rw [Complex.norm_real, Real.norm_eq_abs]
          exact hm_shell _ hn.1 hn.2
        · rw [norm_zero]; exact hB_nn
      obtain ⟨hmid_in_ball, hmid_in_half⟩ :=
        cellMidpointN_shell_and_ball_uspl ha_pos_m ha_le1 ha_leδ hRs_pos hRq_ge
      have hlat_eq_H :
          latticeSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 N_m) a_m φ_m k
            (schwartzO4N k Q⁻¹ F_s.1) =
          ∫ x : SpacetimeN k, G_Q x * H_trunc (cellIdx a_m k x) := by
        rw [latticeSchwinger_apply_siteCorr]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        change G_Q x * ((siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 N_m) a_m φ_m k x : ℝ) : ℂ) =
          G_Q x * H_trunc (cellIdx a_m k x)
        by_cases h0 : G_Q x = 0
        · rw [h0, zero_mul, zero_mul]
        · obtain ⟨-, hx_sh, hx_sq⟩ := hGQ_supp x h0
          have hc_sh : gridMidpointN a_m k (cellIdx a_m k x) ∈ offDiagShell4D k (δ / 2) :=
            hmid_in_half x hx_sh
          have hc_bl : gridMidpointN a_m k (cellIdx a_m k x) ∈ ballN k R_q :=
            hmid_in_ball x hx_sq
          have hH_eq : H_trunc (cellIdx a_m k x) =
              ((siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 N_m) a_m φ_m k x : ℝ) : ℂ) := by
            dsimp only [H_trunc]
            split_ifs with hcond
            · congr 1
              unfold siteCorr
              rw [cellIdx_gridMidpointN_uspl ha_pos_m k (cellIdx a_m k x)]
            · exact (hcond ⟨hc_sh, hc_bl⟩).elim
          rw [hH_eq]
      have hstep1 := integral_cellIdx_mul_sub_midpoint_le_uspl ha_pos_m ha_le1 hGQ_cd2
        (fun x hx ↦ (hGQ_supp x hx).1) (by positivity : 0 ≤ 4 * M_F) hGQ_d2_bdd hB_nn hH_bdd
      set P_Q : SpacetimeN k → ℂ := fun x ↦ G_Q x * ((K_iso m x : ℝ) : ℂ)
      have hPQ_supp : ∀ x : SpacetimeN k, P_Q x ≠ 0 → ‖x‖ ≤ R_s := fun x hx ↦
        (hGQ_supp x fun h0 ↦ hx (by dsimp only [P_Q, G_Q]; rw [h0, zero_mul])).1
      have hlog_ge1 : (1 : ℝ) ≤ (1 + |Real.log a_m|) ^ p_k :=
        one_le_pow₀ (by linarith [abs_nonneg (Real.log a_m)])
      set M₂_P : ℝ := C_reg * (1 + |Real.log a_m|) ^ p_k
      have hM₂P_nn : 0 ≤ M₂_P := by dsimp [M₂_P]; positivity
      have hstep3_raw := integral_cellIdx_mul_sub_midpoint_le_uspl ha_pos_m ha_le1
        (hPK_cd2 m Q) hPQ_supp hM₂P_nn (hm_mid.1 Q) zero_le_one
        (H := fun _ ↦ (1 : ℂ)) (fun _ ↦ by simp)
      simp only [mul_one] at hstep3_raw
      have hdom_meas : MeasurableSet {x : SpacetimeN k | ‖x‖ ≤ R_s + 2} :=
        (isClosed_le continuous_norm continuous_const).measurableSet
      have hdom_fin : volume {x : SpacetimeN k | ‖x‖ ≤ R_s + 2} < ⊤ := by
        have heq : {x : SpacetimeN k | ‖x‖ ≤ R_s + 2} =
            Metric.closedBall (0 : SpacetimeN k) (R_s + 2) := by
          ext x; simp [Metric.mem_closedBall, dist_zero_right]
        rw [heq]
        exact (isCompact_closedBall (0 : SpacetimeN k) (R_s + 2)).measure_lt_top
      have hidx_m : Measurable (cellIdx a_m k) := measurable_cellIdx a_m k
      have hcm_meas : Measurable (cellMidpointN a_m k) := by
        refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun μ ↦ ?_
        have hcast : Measurable (fun z : ℤ ↦ (z : ℝ)) := measurable_of_countable _
        exact ((hcast.comp ((measurable_pi_apply μ).comp
          ((measurable_pi_apply i).comp hidx_m))).add measurable_const).mul measurable_const
      have hmid1_int : Integrable
          (fun x : SpacetimeN k ↦ G_Q (cellMidpointN a_m k x) * H_trunc (cellIdx a_m k x))
          volume := by
        have hdom_int : Integrable
            ({x : SpacetimeN k | ‖x‖ ≤ R_s + 2}.indicator fun _ ↦ M_sup_F * B_shell) volume :=
          (integrableOn_const hdom_fin.ne).integrable_indicator hdom_meas
        have hm_fn : AEStronglyMeasurable
            (fun x : SpacetimeN k ↦ G_Q (cellMidpointN a_m k x) * H_trunc (cellIdx a_m k x))
            volume := by
          have h1 : Measurable (fun x : SpacetimeN k ↦ G_Q (cellMidpointN a_m k x)) :=
            hGQ_cd2.continuous.measurable.comp hcm_meas
          have h2 : Measurable (fun x : SpacetimeN k ↦ H_trunc (cellIdx a_m k x)) :=
            (measurable_of_countable H_trunc).comp hidx_m
          exact (h1.mul h2).aestronglyMeasurable
        refine hdom_int.mono' hm_fn (Eventually.of_forall fun x ↦ ?_)
        by_cases hx : x ∈ {z : SpacetimeN k | ‖z‖ ≤ R_s + 2}
        · rw [Set.indicator_of_mem hx, norm_mul]
          exact mul_le_mul (hF_pt_bdd (o4EquivN k Q⁻¹ (cellMidpointN a_m k x)))
            (hH_bdd _) (norm_nonneg _) hMsup_nn
        · rw [Set.indicator_of_notMem hx]
          have hgt : R_s + 2 < ‖x‖ := not_le.mp hx
          have hnorm_d := (measurePreserving_cellReflectN ha_pos_m k).2.1 x
          have hcm_gt : R_s < ‖cellMidpointN a_m k x‖ := by
            have ht := norm_sub_norm_le x (x - cellMidpointN a_m k x)
            rw [sub_sub_cancel] at ht
            linarith
          have h0 : G_Q (cellMidpointN a_m k x) = 0 :=
            Classical.not_not.mp fun hne ↦ by linarith [(hGQ_supp _ hne).1]
          rw [h0, zero_mul, norm_zero]
      have hmid2_int : Integrable
          (fun x : SpacetimeN k ↦ P_Q (cellMidpointN a_m k x)) volume := by
        set B_K : ℝ := ε_mid m + B_shell
        have hBK_nn : 0 ≤ B_K := by dsimp [B_K]; positivity
        have hdom_int : Integrable
            ({x : SpacetimeN k | ‖x‖ ≤ R_s + 2}.indicator fun _ ↦ M_sup_F * B_K) volume :=
          (integrableOn_const hdom_fin.ne).integrable_indicator hdom_meas
        have hm_fn : AEStronglyMeasurable
            (fun x : SpacetimeN k ↦ P_Q (cellMidpointN a_m k x)) volume :=
          ((hPK_cd2 m Q).continuous.measurable.comp hcm_meas).aestronglyMeasurable
        refine hdom_int.mono' hm_fn (Eventually.of_forall fun x ↦ ?_)
        by_cases hx : x ∈ {z : SpacetimeN k | ‖z‖ ≤ R_s + 2}
        · rw [Set.indicator_of_mem hx]
          by_cases h0 : G_Q (cellMidpointN a_m k x) = 0
          · dsimp [P_Q]; rw [h0, zero_mul, norm_zero]; positivity
          · obtain ⟨-, hcm_sh, hcm_sq⟩ := hGQ_supp _ h0
            have hsym_pt := hm_mid.2 (cellIdx a_m k x) hcm_sh hcm_sq
            have hsc_eq : siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 N_m) a_m φ_m k
                (gridMidpointN a_m k (cellIdx a_m k x)) =
                siteCorrSites F_sc.wilsonPlaq (β_sc m) (cube4 N_m) φ_m k
                  (fun i ↦ idxSite (cube4 N_m) (cellIdx a_m k x i)) := by
              unfold siteCorr
              rw [cellIdx_gridMidpointN_uspl ha_pos_m k (cellIdx a_m k x)]
            have hc_half : gridMidpointN a_m k (cellIdx a_m k x) ∈ offDiagShell4D k (δ / 2) :=
              offDiagShell4D_anti k (half_pos hδ_pos).le (by linarith) hcm_sh
            have hc_bl : gridMidpointN a_m k (cellIdx a_m k x) ∈ ballN k R_q := fun i ↦
              (hcm_sq i).trans (pow_le_pow_left₀ hRs_pos.le (by linarith [hRs_pos, hRq_ge]) 2)
            have hsc_le : |siteCorrSites F_sc.wilsonPlaq (β_sc m) (cube4 N_m) φ_m k
                (fun i ↦ idxSite (cube4 N_m) (cellIdx a_m k x i))| ≤ B_shell := by
              rw [← hsc_eq]
              exact hm_shell _ hc_half hc_bl
            have hK_le : |K_iso m (cellMidpointN a_m k x)| ≤ B_K := by
              have ht := abs_sub_abs_le_abs_sub (K_iso m (gridMidpointN a_m k (cellIdx a_m k x)))
                (siteCorrSites F_sc.wilsonPlaq (β_sc m) (cube4 N_m) φ_m k
                  (fun i ↦ idxSite (cube4 N_m) (cellIdx a_m k x i)))
              rw [abs_sub_comm] at ht
              dsimp [B_K]
              change |K_iso m (gridMidpointN a_m k (cellIdx a_m k x))| ≤ _
              linarith
            dsimp [P_Q]
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul (hF_pt_bdd (o4EquivN k Q⁻¹ (cellMidpointN a_m k x))) hK_le
              (abs_nonneg _) hMsup_nn
        · rw [Set.indicator_of_notMem hx]
          have hgt : R_s + 2 < ‖x‖ := not_le.mp hx
          have hnorm_d := (measurePreserving_cellReflectN ha_pos_m k).2.1 x
          have hcm_gt : R_s < ‖cellMidpointN a_m k x‖ := by
            have ht := norm_sub_norm_le x (x - cellMidpointN a_m k x)
            rw [sub_sub_cancel] at ht
            linarith
          have h0 : P_Q (cellMidpointN a_m k x) = 0 :=
            Classical.not_not.mp fun hne ↦ by linarith [hPQ_supp _ hne]
          rw [h0, norm_zero]
      have hstep2 : ‖(∫ x : SpacetimeN k,
            G_Q (cellMidpointN a_m k x) * H_trunc (cellIdx a_m k x)) -
          (∫ x : SpacetimeN k, P_Q (cellMidpointN a_m k x))‖ ≤
          (V_ball * M_sup_F) * ε_mid m := by
        rw [← integral_sub hmid1_int hmid2_int]
        set err_c : ℝ := M_sup_F * ε_mid m
        have hdom_err : Integrable
            ({x : SpacetimeN k | ‖x‖ ≤ R_s + 2}.indicator fun _ ↦ err_c) volume :=
          (integrableOn_const hdom_fin.ne).integrable_indicator hdom_meas
        calc ‖∫ x : SpacetimeN k,
                (G_Q (cellMidpointN a_m k x) * H_trunc (cellIdx a_m k x) -
                  P_Q (cellMidpointN a_m k x))‖
            ≤ ∫ x : SpacetimeN k,
                {z : SpacetimeN k | ‖z‖ ≤ R_s + 2}.indicator (fun _ ↦ err_c) x := by
              refine norm_integral_le_of_norm_le hdom_err (Eventually.of_forall fun x ↦ ?_)
              by_cases hx : x ∈ {z : SpacetimeN k | ‖z‖ ≤ R_s + 2}
              · rw [Set.indicator_of_mem hx]
                by_cases h0 : G_Q (cellMidpointN a_m k x) = 0
                · dsimp [P_Q]; rw [h0, zero_mul, zero_mul, sub_zero, norm_zero]
                  dsimp [err_c]; positivity
                · obtain ⟨-, hcm_sh, hcm_sq⟩ := hGQ_supp _ h0
                  have hc_half : gridMidpointN a_m k (cellIdx a_m k x) ∈
                      offDiagShell4D k (δ / 2) :=
                    offDiagShell4D_anti k (half_pos hδ_pos).le (by linarith) hcm_sh
                  have hc_bl : gridMidpointN a_m k (cellIdx a_m k x) ∈ ballN k R_q := fun i ↦
                    (hcm_sq i).trans (pow_le_pow_left₀ hRs_pos.le (by linarith [hRs_pos, hRq_ge]) 2)
                  have hH_eq : H_trunc (cellIdx a_m k x) =
                      ((siteCorrSites F_sc.wilsonPlaq (β_sc m) (cube4 N_m) φ_m k
                        (fun i ↦ idxSite (cube4 N_m) (cellIdx a_m k x i)) : ℝ) : ℂ) := by
                    dsimp only [H_trunc]
                    split_ifs with hcond
                    · congr 1
                      unfold siteCorr
                      rw [cellIdx_gridMidpointN_uspl ha_pos_m k (cellIdx a_m k x)]
                    · exact (hcond ⟨hc_half, hc_bl⟩).elim
                  dsimp only [P_Q]
                  rw [hH_eq, ← mul_sub, norm_mul, ← Complex.ofReal_sub, Complex.norm_real,
                    Real.norm_eq_abs]
                  exact mul_le_mul (hF_pt_bdd (o4EquivN k Q⁻¹ (cellMidpointN a_m k x)))
                    (hm_mid.2 (cellIdx a_m k x) hcm_sh hcm_sq) (abs_nonneg _) hMsup_nn
              · rw [Set.indicator_of_notMem hx]
                have hgt : R_s + 2 < ‖x‖ := not_le.mp hx
                have hnorm_d := (measurePreserving_cellReflectN ha_pos_m k).2.1 x
                have hcm_gt : R_s < ‖cellMidpointN a_m k x‖ := by
                  have ht := norm_sub_norm_le x (x - cellMidpointN a_m k x)
                  rw [sub_sub_cancel] at ht
                  linarith
                have h0 : G_Q (cellMidpointN a_m k x) = 0 :=
                  Classical.not_not.mp fun hne ↦ by linarith [(hGQ_supp _ hne).1]
                dsimp [P_Q]; rw [h0, zero_mul, zero_mul, sub_zero, norm_zero]
          _ = (V_ball * M_sup_F) * ε_mid m := by
              rw [integral_indicator_const _ hdom_meas, smul_eq_mul]
              dsimp [V_ball, err_c, Measure.real]
              ring
      set I1 := ∫ x : SpacetimeN k, G_Q x * H_trunc (cellIdx a_m k x)
      set I2 := ∫ x : SpacetimeN k, G_Q (cellMidpointN a_m k x) * H_trunc (cellIdx a_m k x)
      set I3 := ∫ x : SpacetimeN k, P_Q (cellMidpointN a_m k x)
      set I4 := ∫ x : SpacetimeN k, P_Q x
      change ‖latticeSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 N_m) a_m φ_m k
          (schwartzO4N k Q⁻¹ F_s.1) - I4‖ ≤ _
      rw [hlat_eq_H]
      have hsplit3 : I1 - I4 = (I1 - I2) + (I2 - I3) - (I4 - I3) := by ring
      rw [hsplit3]
      have htri3 : ‖(I1 - I2) + (I2 - I3) - (I4 - I3)‖ ≤
          ‖I1 - I2‖ + ‖I2 - I3‖ + ‖I4 - I3‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      have hs1_log : ((4 * M_F / 4) * V_ball) * B_shell * a_m ^ 2 ≤
          ((4 * M_F / 4) * V_ball) * B_shell * a_m ^ 2 * (1 + |Real.log a_m|) ^ p_k := by
        have hnn : 0 ≤ ((4 * M_F / 4) * V_ball) * B_shell * a_m ^ 2 := by positivity
        nlinarith
      have hs3_eq : (M₂_P / 4) * V_ball * a_m ^ 2 =
          (C_reg / 4) * V_ball * a_m ^ 2 * (1 + |Real.log a_m|) ^ p_k := by
        dsimp [M₂_P]; ring
      calc ‖(I1 - I2) + (I2 - I3) - (I4 - I3)‖
          ≤ ‖I1 - I2‖ + ‖I2 - I3‖ + ‖I4 - I3‖ := htri3
        _ ≤ ((4 * M_F / 4) * V_ball) * B_shell * a_m ^ 2 * (1 + |Real.log a_m|) ^ p_k +
              (V_ball * M_sup_F) * ε_mid m +
              (C_reg / 4) * V_ball * a_m ^ 2 * (1 + |Real.log a_m|) ^ p_k := by
            linarith [hstep1, hstep2, hstep3_raw, hs1_log, hs3_eq]
        _ = E_quad m := by
            dsimp [E_quad, C_quad, a_m]; ring
    have hev_two : ∀ᶠ m : ℕ in atTop,
        let a_m := twoLoopSpacing ℓ_conf M₀ m
        let φ_m := faithfulRescaledCubeField F_sc
          (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m) (β_sc m)
          (cube4 (twoLoopTorusSide M₀ K m))
        ‖latticeSchwinger F_sc.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m k F_s.1 -
          o4HaarIsoSchwinger F_sc.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m k F_s.1‖ ≤ 2 * E_quad m := by
      filter_upwards [hev_Q] with m hm
      set a_m := twoLoopSpacing ℓ_conf M₀ m
      set φ_m := faithfulRescaledCubeField F_sc
        (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m) (β_sc m)
        (cube4 (twoLoopTorusSide M₀ K m))
      let μ_O4 := probHaar (Matrix.orthogonalGroup (Fin 4) ℝ)
      have h1 := hm 1
      have hsch_one : schwartzO4N k (1 : Matrix.orthogonalGroup (Fin 4) ℝ)⁻¹ F_s.1 = F_s.1 := by
        ext x
        change F_s.1 (o4EquivN k (1 : Matrix.orthogonalGroup (Fin 4) ℝ)⁻¹ x) = F_s.1 x
        have ho1 : o4EquivN k (1 : Matrix.orthogonalGroup (Fin 4) ℝ)⁻¹ x = x := by
          funext i μ
          simp [o4EquivN, o4Equiv4]
        rw [ho1]
      rw [hsch_one] at h1
      dsimp only at h1
      have hI_int :
          (∫ _Q : Matrix.orthogonalGroup (Fin 4) ℝ, I_iso m F_s.1 ∂μ_O4) = I_iso m F_s.1 := by
        rw [integral_const, probReal_univ, one_smul]
      have hL_int : Integrable (fun Q : Matrix.orthogonalGroup (Fin 4) ℝ ↦
          latticeSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m k
            (schwartzO4N k Q⁻¹ F_s.1)) μ_O4 :=
        (continuous_latticeSchwinger_o4_inv_uspl _ _ _ _ _ k F_s).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hiso_sub :
          o4HaarIsoSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m k
            F_s.1 - I_iso m F_s.1 =
          ∫ Q : Matrix.orthogonalGroup (Fin 4) ℝ,
            (latticeSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m k
                (schwartzO4N k Q⁻¹ F_s.1) -
              I_iso m (schwartzO4N k Q⁻¹ F_s.1)) ∂μ_O4 := by
        unfold o4HaarIsoSchwinger
        change (∫ Q, latticeSchwinger F_sc.wilsonPlaq (β_sc m)
              (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m k (schwartzO4N k Q⁻¹ F_s.1) ∂μ_O4) -
            I_iso m F_s.1 = _
        conv_lhs => rw [← hI_int, ← integral_sub hL_int (integrable_const (I_iso m F_s.1))]
        exact integral_congr_ae (Eventually.of_forall fun Q ↦ by dsimp only; rw [hI_inv m Q])
      have h2 :
          ‖o4HaarIsoSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m k
              F_s.1 - I_iso m F_s.1‖ ≤ E_quad m := by
        rw [hiso_sub]
        calc ‖∫ Q, _ ∂μ_O4‖
            ≤ ∫ _Q : Matrix.orthogonalGroup (Fin 4) ℝ, E_quad m ∂μ_O4 :=
              norm_integral_le_of_norm_le (integrable_const _) (Eventually.of_forall fun Q ↦ by
                have hQ := hm Q
                dsimp only at hQ
                exact hQ)
          _ = E_quad m := by
              rw [integral_const, probReal_univ, one_smul]
      set L0 := latticeSchwinger F_sc.wilsonPlaq (β_sc m)
        (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m k F_s.1
      set H0 := o4HaarIsoSchwinger F_sc.wilsonPlaq (β_sc m)
        (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m k F_s.1
      have hsplit : L0 - H0 = (L0 - I_iso m F_s.1) - (H0 - I_iso m F_s.1) := by ring
      dsimp only
      change ‖L0 - H0‖ ≤ _
      rw [hsplit]
      calc ‖(L0 - I_iso m F_s.1) - (H0 - I_iso m F_s.1)‖
          ≤ ‖L0 - I_iso m F_s.1‖ + ‖H0 - I_iso m F_s.1‖ := norm_sub_le _ _
        _ ≤ 2 * E_quad m := by linarith
    have hE_zero : Tendsto (fun m : ℕ ↦ 2 * E_quad m) atTop (𝓝 0) := by
      have hq1 := (dim6_canonicalScale_and_log_suppression F_sc.c_R ha_pos ha_zero C_quad p_k).2
      have hq2 : Tendsto (fun m : ℕ ↦ (V_ball * M_sup_F) * ε_mid m) atTop (𝓝 0) := by
        simpa only [mul_zero] using hε_zero.const_mul (V_ball * M_sup_F)
      have hsum : Tendsto E_quad atTop (𝓝 0) := by
        simpa only [add_zero] using hq1.add hq2
      simpa only [mul_zero] using hsum.const_mul (2 : ℝ)
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hev_two hE_zero
  exact ⟨ho4_zero, faithful_rescaled_hrot_of_o4Haar_tendsto_zero F_sc hℓ β_sc K ho4_zero⟩

/-- **UCSB3d (`faithful_layer2A_of_goodEvent_collarCov_midpointSymanzik_and_coarseAF`):**
    Turnkey small-field good-event (`G_good m R`) Layer-2A synthesis on
    `(L_sc : IsCompactConnectedSimpleLieGroup G_sc)`, `(F_sc : FaithfulGaugeCarrier G_sc d_sc)`
    under power-law Symanzik midpoint approximation `hmid_sym`:
    from `(hG_meas, hcov_good, hlf_good, hmid_sym, hcoarse_af)` simultaneously discharges
    `(2A.1)` `hann_uv` + linear-`k!` `hoffB`, `(2A.2)` `hsym_ge2` + `hrot`, `(2A.3)` `hLat_af` +
    `hv_floor`, and exact finite-rung `384`-element `SignedPerm4` invariance of `latticeSchwinger`
    with zero `hoff_shell` or `huv_prop` binders. -/
theorem faithful_layer2A_of_goodEvent_collarCov_midpointSymanzik_and_coarseAF
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf C_dip C_lf δ_uv : ℝ}
    (hℓ : 0 < ℓ_conf) (hCdip : 0 ≤ C_dip) (hClf : 0 ≤ C_lf)
    (huv_pos : 0 < δ_uv) (huv_le1 : δ_uv ≤ 1)
    {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop)
    (β_sc : ℕ → ℝ) (aSeq : ℕ → ℕ → ℝ) (s₁ : ℕ)
    (G_good : ∀ m : ℕ, ℕ → Set (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc))
    (hG_meas : ∀ (m R : ℕ), MeasurableSet (G_good m R))
    (hcov_good : ∀ᶠ m : ℕ in atTop,
      let M_m := twoLoopTorusSide M₁ K m
      ∀ R : ℕ, 1 ≤ R →
        (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
        ∀ (W₀ W₁ : Link4D (cube4 M_m) → G_sc),
          W₀ ∈ G_good m R → W₁ ∈ G_good m R →
          ∀ (j : Fin R) (p : Plaquette4D (cube4 M_m)),
            p ∈ collarBoundaryPlaqs M_m (R + j.1) 0 →
            ∀ t ∈ Set.Icc (0 : ℝ) 1,
              |duhamelSinglePlaqCollarCov G_sc F_sc.wilsonPlaq (β_sc m) M_m (R + j.1) 0
                (plaqCubeCellField F_sc.wilsonPlaq 0) W₀ W₁ p t| ≤
                C_dip * F_sc.c_R / (((R + j.1 : ℕ) : ℝ) + 2) ^ 7)
    (hlf_good : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (Set.indicator (G_good m R)ᶜ (fun _ ↦ (1 : ℝ))) ≤
        C_lf * Real.exp (-(kappaBanachUV * (R : ℝ))))
    (hmid_sym : ∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ {δ R_s : ℝ} (F_s : OffDiagSchwartzSubmodule k),
      IsOffDiagWithSep k δ R_s F_s.1 →
      ∃ (K_iso : ℕ → SpacetimeN k → ℝ) (C_sym C_reg : ℝ) (p_k : ℕ),
        0 ≤ C_sym ∧ 0 ≤ C_reg ∧
        (∀ (m : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (x : SpacetimeN k),
          K_iso m (o4EquivN k Q x) = K_iso m x) ∧
        (∀ (m : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ),
          ContDiff ℝ (2 : ℕ)
            (fun x : SpacetimeN k ↦ schwartzO4N k Q⁻¹ F_s.1 x * ((K_iso m x : ℝ) : ℂ))) ∧
        ∀ᶠ m : ℕ in atTop,
          let a_m := twoLoopSpacing ℓ_conf M₁ m
          let N_m := twoLoopTorusSide M₁ K m
          let φ_m := faithfulRescaledCubeField F_sc
            (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) (β_sc m) (cube4 N_m)
          (∀ (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (x : SpacetimeN k),
            ‖fderiv ℝ (fderiv ℝ
              (fun z : SpacetimeN k ↦ schwartzO4N k Q⁻¹ F_s.1 z * ((K_iso m z : ℝ) : ℂ))) x‖ ≤
              C_reg * (1 + |Real.log a_m|) ^ p_k) ∧
          (∀ n : Fin k → Fin 4 → ℤ,
            gridMidpointN a_m k n ∈ offDiagShell4D k δ →
            (∀ i : Fin k, euclidNormSq4 (gridMidpointN a_m k n i) ≤ R_s ^ 2) →
            |siteCorrSites F_sc.wilsonPlaq (β_sc m) (cube4 N_m) φ_m k
                (fun i ↦ idxSite (cube4 N_m) (n i)) -
              K_iso m (gridMidpointN a_m k n)| ≤
              C_sym * a_m ^ 2 * (1 + |Real.log a_m|) ^ p_k))
    (hcoarse_af : ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ m : ℕ in atTop, ∀ (_hsm : s₁ ≤ m) (x : SpacetimeN 2),
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        let Nc_m := cube4 (uvCoarseSide M₁ K s₁ m)
        let φ_coarse : Site4D (scaleBox4D (m - s₁) Nc_m) →
            (Link4D (scaleBox4D (m - s₁) Nc_m) → G_sc) → ℝ :=
          faithfulRescaledCubeField F_sc
            (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) (β_sc m)
            (scaleBox4D (m - s₁) Nc_m)
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |iterCoarseSiteCorr G_sc F_sc.wilsonPlaq (aSeq m) (β_sc m) Nc_m (m - s₁)
              (twoLoopSpacing ℓ_conf M₁ m) φ_coarse 2 x -
            twoPointRadialAF (cAFCube d_sc F_sc.c_R (simpleLieDim L_sc))
              (euclidNorm4 (x 0 - x 1))| ≤ ε) :
    let C_ann₀ := max (768 * C_dip + 48 * C_lf / (F_sc.c_R * kappaBanachUV ^ 4)) 1
    let C_ann := Real.exp 1 * C_ann₀
    let C_lin := 2 * ((24 : ℝ) ^ 4 * (Real.exp 1 * C_ann₀)) * (1 + δ_uv ^ (-7 : ℤ))
    let c_AF_sc := cAFCube d_sc F_sc.c_R (simpleLieDim L_sc)
    let Z_F := canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁)
    1 ≤ C_ann₀ ∧ 1 ≤ C_lin ∧ 0 < c_AF_sc ∧
    -- (2A.1) Thick-annulus conditional moment bound `hann_uv`:
    (∀ (k : ℕ), 2 ≤ k → ∃ C_span : ℝ,
      ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
        1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
        ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (fun U ↦ |annulusCondCentred G_sc F_sc.wilsonPlaq (β_sc m)
              (twoLoopTorusSide M₁ K m) R
              (plaqCubeCellField F_sc.wilsonPlaq) 0 U| ^ k) ≤
          (F_sc.c_R * C_ann) ^ k * (Nat.factorial k : ℝ) * ((R : ℝ)⁻¹) ^ (4 * k) +
            C_span * Real.exp (-(kappaBanachUV * (R : ℝ)))) ∧
    -- Linear-`k!` `hoffB`:
    (∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
        |siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          (twoLoopSpacing ℓ_conf M₁ m)
          (faithfulRescaledCubeField F_sc (Z_F m) (β_sc m)
            (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤
          C_lin ^ k * (Nat.factorial k : ℝ) * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) ∧
    -- (2A.2) Symanzik `O(a^2 log^p)` rotation restoration `hsym_ge2` and `hrot`:
    (∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ (F_s : OffDiagSchwartzSubmodule k),
      ∃ (C_out : ℝ) (p_k : ℕ), ∀ᶠ m : ℕ in atTop,
        let a_m := twoLoopSpacing ℓ_conf M₁ m
        let φ_m := faithfulRescaledCubeField F_sc (Z_F m) (β_sc m)
          (cube4 (twoLoopTorusSide M₁ K m))
        ‖latticeSchwinger F_sc.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₁ K m)) a_m φ_m k F_s.1 -
          o4HaarIsoSchwinger F_sc.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₁ K m)) a_m φ_m k F_s.1‖ ≤
          C_out * a_m ^ 2 * (1 + |Real.log a_m|) ^ p_k) ∧
    (∀ (k : ℕ) (F_s : OffDiagSchwartzSubmodule k),
      Tendsto (fun m : ℕ ↦
        latticeSchwinger F_sc.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
            (faithfulRescaledCubeField F_sc (Z_F m) (β_sc m)
              (cube4 (twoLoopTorusSide M₁ K m))) k
            (schwartzO4N k (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F_s.1) -
          latticeSchwinger F_sc.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
            (faithfulRescaledCubeField F_sc (Z_F m) (β_sc m)
              (cube4 (twoLoopTorusSide M₁ K m))) k F_s.1)
        atTop (𝓝 0)) ∧
    -- (2A.3) Off-diagonal `cAFCube` short-distance AF `hLat_af` and variance floor `hv_floor`:
    (∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (twoLoopSpacing ℓ_conf M₁ m)
              (faithfulRescaledCubeField F_sc (Z_F m) (β_sc m)
                (cube4 (twoLoopTorusSide M₁ K m))) 2 x -
            twoPointRadialAF c_AF_sc (euclidNorm4 (x 0 - x 1))| ≤ ε) ∧
    (∃ (s₀ : ℕ) (c_uv v₀ : ℝ),
      0 < c_uv ∧ 0 < v₀ ∧
      let B := deepUVAfAlignedBump4D ℓ_conf hℓ s₀
      (∀ᶠ m : ℕ in atTop,
        v₀ ≤ (Z_F m) ^ 2 *
          latVar F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (twoLoopSpacing ℓ_conf M₁ m) (plaqCubeCellField F_sc.wilsonPlaq)
            B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos)) ∧
    -- Exact finite-rung `384`-element `SignedPerm4` invariance at every rung `m`:
    (∀ (m : ℕ) (g : SignedPerm4) (k : ℕ) (F : SchwartzMap (SpacetimeN k) ℂ),
      latticeSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          (twoLoopSpacing ℓ_conf M₁ m)
          (faithfulRescaledCubeField F_sc (Z_F m) (β_sc m)
            (cube4 (twoLoopTorusSide M₁ K m))) k (schwartzO4N k (toOrthogonal g) F) =
        latticeSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          (twoLoopSpacing ℓ_conf M₁ m)
          (faithfulRescaledCubeField F_sc (Z_F m) (β_sc m)
            (cube4 (twoLoopTorusSide M₁ K m))) k F) := by
  intro C_ann₀ C_ann C_lin c_AF_sc Z_F
  have hM₁_pos : 0 < M₁ := Nat.pos_of_ne_zero (NeZero.ne M₁)
  have ha_pos := (twoLoopSpacing_properties hℓ hM₁_pos).1
  obtain ⟨hC₀, hC_lin, _hann_good, hann_uv, hoff_lin, _hoff_sq⟩ :=
    faithful_hann_and_hoffB_of_goodEvent_collar_cov_decay F_sc hℓ hCdip hClf huv_pos huv_le1
      hK_top β_sc G_good hG_meas hcov_good hlf_good
  have hoff_shell : ∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ {δ : ℝ}, 0 < δ →
      ∃ B_shell : ℝ, 0 ≤ B_shell ∧ ∀ᶠ m : ℕ in atTop,
        ∀ x ∈ offDiagShell4D k δ,
          x ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
          |siteCorr F_sc.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
            (faithfulRescaledCubeField F_sc (Z_F m) (β_sc m)
              (cube4 (twoLoopTorusSide M₁ K m))) k x| ≤ B_shell := by
    intro k _hk δ hδ
    refine ⟨C_lin ^ k * (Nat.factorial k : ℝ) * (1 + δ ^ (-(4 * (k : ℤ) + 3))), ?_, hoff_lin k hδ⟩
    have h1 : 0 ≤ C_lin ^ k := pow_nonneg (by linarith [hC_lin]) k
    have h2 : (0 : ℝ) ≤ (Nat.factorial k : ℝ) := Nat.cast_nonneg _
    have h3 : 0 ≤ 1 + δ ^ (-(4 * (k : ℤ) + 3)) := by
      linarith [zpow_nonneg hδ.le (-(4 * (k : ℤ) + 3))]
    positivity
  obtain ⟨hsym_ge2, hrot⟩ :=
    midpoint_siteCorrSites_symanzik_implies_hsym_and_hrot F_sc hℓ β_sc K hK_top hoff_shell hmid_sym
  obtain ⟨hc_AF_pos, hLat_af, s₀, c_uv, v₀, hc_uv, hv₀, _huv_prop, hv_floor⟩ :=
    iterCoarseSiteCorr_radialAF_implies_hv_floor_and_jw2 L_sc F_sc hℓ K β_sc aSeq s₁ hcoarse_af
  refine ⟨hC₀, hC_lin, hc_AF_pos, hann_uv, hoff_lin, hsym_ge2, hrot, hLat_af,
    ⟨s₀, c_uv, v₀, hc_uv, hv₀, hv_floor⟩, fun m g k F ↦ ?_⟩
  obtain ⟨hc_conj, hc_inv⟩ := charPlaq_conj_and_inv F_sc.rep
  exact (siteCorr_offGrid_and_latticeSchwinger_signedPerm4_eq
    (L := twoLoopTorusSide M₁ K m) hc_conj hc_inv (β_sc m) (ha_pos m)
    (plaqCubeCellField F_sc.wilsonPlaq)
    (fun y U ↦ plaqCubeCellField_cellRefl0 F_sc.wilsonPlaq hc_conj hc_inv y U)
    (fun σ y U ↦ plaqCubeCellField_ofPerm σ F_sc.wilsonPlaq hc_inv y U)).2.2.2 F_sc (Z_F m) g k F

/-- **UCSB3e (`faithful_layer2A_of_goodEvent_collarCov_midpointTendsto_and_coarseAF`):**
    Logarithmic / `Tendsto`-rate small-field good-event (`G_good m R`) Layer-2A synthesis on
    `(L_sc : IsCompactConnectedSimpleLieGroup G_sc)`, `(F_sc : FaithfulGaugeCarrier G_sc d_sc)`:
    replaces `hmid_sym` by `hmid_tendsto` (`ε_mid : ℕ → ℝ`, `0 ≤ ε_mid m`,
    `Tendsto ε_mid atTop (𝓝 0)` — covering 4D marginal Weyl contraction `(m + 1)^{-7/11} → 0` from
    `USCW2`!), simultaneously discharging `(2A.1)` `hann_uv` + linear-`k!` `hoffB`, `(2A.2)`
    `‖latticeSchwinger - o4HaarIsoSchwinger‖ → 0` + `hrot`, `(2A.3)` `hLat_af` + `hv_floor`, and
    exact finite-rung `384`-element `SignedPerm4` invariance of `latticeSchwinger` with zero
    `hoff_shell` or `huv_prop` binders. -/
theorem faithful_layer2A_of_goodEvent_collarCov_midpointTendsto_and_coarseAF
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf C_dip C_lf δ_uv : ℝ}
    (hℓ : 0 < ℓ_conf) (hCdip : 0 ≤ C_dip) (hClf : 0 ≤ C_lf)
    (huv_pos : 0 < δ_uv) (huv_le1 : δ_uv ≤ 1)
    {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop)
    (β_sc : ℕ → ℝ) (aSeq : ℕ → ℕ → ℝ) (s₁ : ℕ)
    (G_good : ∀ m : ℕ, ℕ → Set (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc))
    (hG_meas : ∀ (m R : ℕ), MeasurableSet (G_good m R))
    (hcov_good : ∀ᶠ m : ℕ in atTop,
      let M_m := twoLoopTorusSide M₁ K m
      ∀ R : ℕ, 1 ≤ R →
        (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
        ∀ (W₀ W₁ : Link4D (cube4 M_m) → G_sc),
          W₀ ∈ G_good m R → W₁ ∈ G_good m R →
          ∀ (j : Fin R) (p : Plaquette4D (cube4 M_m)),
            p ∈ collarBoundaryPlaqs M_m (R + j.1) 0 →
            ∀ t ∈ Set.Icc (0 : ℝ) 1,
              |duhamelSinglePlaqCollarCov G_sc F_sc.wilsonPlaq (β_sc m) M_m (R + j.1) 0
                (plaqCubeCellField F_sc.wilsonPlaq 0) W₀ W₁ p t| ≤
                C_dip * F_sc.c_R / (((R + j.1 : ℕ) : ℝ) + 2) ^ 7)
    (hlf_good : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (Set.indicator (G_good m R)ᶜ (fun _ ↦ (1 : ℝ))) ≤
        C_lf * Real.exp (-(kappaBanachUV * (R : ℝ))))
    (hmid_tendsto : ∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ {δ R_s : ℝ} (F_s : OffDiagSchwartzSubmodule k),
      IsOffDiagWithSep k δ R_s F_s.1 →
      ∃ (K_iso : ℕ → SpacetimeN k → ℝ) (ε_mid : ℕ → ℝ) (C_reg : ℝ) (p_k : ℕ),
        (∀ m : ℕ, 0 ≤ ε_mid m) ∧
        Tendsto ε_mid atTop (𝓝 0) ∧
        0 ≤ C_reg ∧
        (∀ (m : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (x : SpacetimeN k),
          K_iso m (o4EquivN k Q x) = K_iso m x) ∧
        (∀ (m : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ),
          ContDiff ℝ (2 : ℕ)
            (fun x : SpacetimeN k ↦ schwartzO4N k Q⁻¹ F_s.1 x * ((K_iso m x : ℝ) : ℂ))) ∧
        ∀ᶠ m : ℕ in atTop,
          let a_m := twoLoopSpacing ℓ_conf M₁ m
          let N_m := twoLoopTorusSide M₁ K m
          let φ_m := faithfulRescaledCubeField F_sc
            (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) (β_sc m) (cube4 N_m)
          (∀ (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (x : SpacetimeN k),
            ‖fderiv ℝ (fderiv ℝ
              (fun z : SpacetimeN k ↦ schwartzO4N k Q⁻¹ F_s.1 z * ((K_iso m z : ℝ) : ℂ))) x‖ ≤
              C_reg * (1 + |Real.log a_m|) ^ p_k) ∧
          (∀ n : Fin k → Fin 4 → ℤ,
            gridMidpointN a_m k n ∈ offDiagShell4D k δ →
            (∀ i : Fin k, euclidNormSq4 (gridMidpointN a_m k n i) ≤ R_s ^ 2) →
            |siteCorrSites F_sc.wilsonPlaq (β_sc m) (cube4 N_m) φ_m k
                (fun i ↦ idxSite (cube4 N_m) (n i)) -
              K_iso m (gridMidpointN a_m k n)| ≤
              ε_mid m))
    (hcoarse_af : ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ m : ℕ in atTop, ∀ (_hsm : s₁ ≤ m) (x : SpacetimeN 2),
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        let Nc_m := cube4 (uvCoarseSide M₁ K s₁ m)
        let φ_coarse : Site4D (scaleBox4D (m - s₁) Nc_m) →
            (Link4D (scaleBox4D (m - s₁) Nc_m) → G_sc) → ℝ :=
          faithfulRescaledCubeField F_sc
            (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) (β_sc m)
            (scaleBox4D (m - s₁) Nc_m)
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |iterCoarseSiteCorr G_sc F_sc.wilsonPlaq (aSeq m) (β_sc m) Nc_m (m - s₁)
              (twoLoopSpacing ℓ_conf M₁ m) φ_coarse 2 x -
            twoPointRadialAF (cAFCube d_sc F_sc.c_R (simpleLieDim L_sc))
              (euclidNorm4 (x 0 - x 1))| ≤ ε) :
    let C_ann₀ := max (768 * C_dip + 48 * C_lf / (F_sc.c_R * kappaBanachUV ^ 4)) 1
    let C_ann := Real.exp 1 * C_ann₀
    let C_lin := 2 * ((24 : ℝ) ^ 4 * (Real.exp 1 * C_ann₀)) * (1 + δ_uv ^ (-7 : ℤ))
    let c_AF_sc := cAFCube d_sc F_sc.c_R (simpleLieDim L_sc)
    let Z_F := canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁)
    1 ≤ C_ann₀ ∧ 1 ≤ C_lin ∧ 0 < c_AF_sc ∧
    (∀ (k : ℕ), 2 ≤ k → ∃ C_span : ℝ,
      ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
        1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
        ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (fun U ↦ |annulusCondCentred G_sc F_sc.wilsonPlaq (β_sc m)
              (twoLoopTorusSide M₁ K m) R
              (plaqCubeCellField F_sc.wilsonPlaq) 0 U| ^ k) ≤
          (F_sc.c_R * C_ann) ^ k * (Nat.factorial k : ℝ) * ((R : ℝ)⁻¹) ^ (4 * k) +
            C_span * Real.exp (-(kappaBanachUV * (R : ℝ)))) ∧
    (∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
        |siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          (twoLoopSpacing ℓ_conf M₁ m)
          (faithfulRescaledCubeField F_sc (Z_F m) (β_sc m)
            (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤
          C_lin ^ k * (Nat.factorial k : ℝ) * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) ∧
    (∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ (F_s : OffDiagSchwartzSubmodule k),
      Tendsto (fun m : ℕ ↦
        let a_m := twoLoopSpacing ℓ_conf M₁ m
        let φ_m := faithfulRescaledCubeField F_sc (Z_F m) (β_sc m)
          (cube4 (twoLoopTorusSide M₁ K m))
        ‖latticeSchwinger F_sc.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₁ K m)) a_m φ_m k F_s.1 -
          o4HaarIsoSchwinger F_sc.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₁ K m)) a_m φ_m k F_s.1‖)
        atTop (𝓝 0)) ∧
    (∀ (k : ℕ) (F_s : OffDiagSchwartzSubmodule k),
      Tendsto (fun m : ℕ ↦
        latticeSchwinger F_sc.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
            (faithfulRescaledCubeField F_sc (Z_F m) (β_sc m)
              (cube4 (twoLoopTorusSide M₁ K m))) k
            (schwartzO4N k (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F_s.1) -
          latticeSchwinger F_sc.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
            (faithfulRescaledCubeField F_sc (Z_F m) (β_sc m)
              (cube4 (twoLoopTorusSide M₁ K m))) k F_s.1)
        atTop (𝓝 0)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (twoLoopSpacing ℓ_conf M₁ m)
              (faithfulRescaledCubeField F_sc (Z_F m) (β_sc m)
                (cube4 (twoLoopTorusSide M₁ K m))) 2 x -
            twoPointRadialAF c_AF_sc (euclidNorm4 (x 0 - x 1))| ≤ ε) ∧
    (∃ (s₀ : ℕ) (c_uv v₀ : ℝ),
      0 < c_uv ∧ 0 < v₀ ∧
      let B := deepUVAfAlignedBump4D ℓ_conf hℓ s₀
      (∀ᶠ m : ℕ in atTop,
        v₀ ≤ (Z_F m) ^ 2 *
          latVar F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (twoLoopSpacing ℓ_conf M₁ m) (plaqCubeCellField F_sc.wilsonPlaq)
            B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos)) ∧
    (∀ (m : ℕ) (g : SignedPerm4) (k : ℕ) (F : SchwartzMap (SpacetimeN k) ℂ),
      latticeSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          (twoLoopSpacing ℓ_conf M₁ m)
          (faithfulRescaledCubeField F_sc (Z_F m) (β_sc m)
            (cube4 (twoLoopTorusSide M₁ K m))) k (schwartzO4N k (toOrthogonal g) F) =
        latticeSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          (twoLoopSpacing ℓ_conf M₁ m)
          (faithfulRescaledCubeField F_sc (Z_F m) (β_sc m)
            (cube4 (twoLoopTorusSide M₁ K m))) k F) := by
  intro C_ann₀ C_ann C_lin c_AF_sc Z_F
  have hM₁_pos : 0 < M₁ := Nat.pos_of_ne_zero (NeZero.ne M₁)
  have ha_pos := (twoLoopSpacing_properties hℓ hM₁_pos).1
  obtain ⟨hC₀, hC_lin, _hann_good, hann_uv, hoff_lin, _hoff_sq⟩ :=
    faithful_hann_and_hoffB_of_goodEvent_collar_cov_decay F_sc hℓ hCdip hClf huv_pos huv_le1
      hK_top β_sc G_good hG_meas hcov_good hlf_good
  have hoff_shell : ∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ {δ : ℝ}, 0 < δ →
      ∃ B_shell : ℝ, 0 ≤ B_shell ∧ ∀ᶠ m : ℕ in atTop,
        ∀ x ∈ offDiagShell4D k δ,
          x ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
          |siteCorr F_sc.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
            (faithfulRescaledCubeField F_sc (Z_F m) (β_sc m)
              (cube4 (twoLoopTorusSide M₁ K m))) k x| ≤ B_shell := by
    intro k _hk δ hδ
    refine ⟨C_lin ^ k * (Nat.factorial k : ℝ) * (1 + δ ^ (-(4 * (k : ℤ) + 3))), ?_, hoff_lin k hδ⟩
    have h1 : 0 ≤ C_lin ^ k := pow_nonneg (by linarith [hC_lin]) k
    have h2 : (0 : ℝ) ≤ (Nat.factorial k : ℝ) := Nat.cast_nonneg _
    have h3 : 0 ≤ 1 + δ ^ (-(4 * (k : ℤ) + 3)) := by
      linarith [zpow_nonneg hδ.le (-(4 * (k : ℤ) + 3))]
    positivity
  obtain ⟨ho4_zero, hrot⟩ :=
    midpoint_siteCorrSites_tendsto_implies_o4Haar_and_hrot F_sc hℓ β_sc K hK_top hoff_shell
      hmid_tendsto
  obtain ⟨hc_AF_pos, hLat_af, s₀, c_uv, v₀, hc_uv, hv₀, _huv_prop, hv_floor⟩ :=
    iterCoarseSiteCorr_radialAF_implies_hv_floor_and_jw2 L_sc F_sc hℓ K β_sc aSeq s₁ hcoarse_af
  refine ⟨hC₀, hC_lin, hc_AF_pos, hann_uv, hoff_lin, ho4_zero, hrot, hLat_af,
    ⟨s₀, c_uv, v₀, hc_uv, hv₀, hv_floor⟩, fun m g k F ↦ ?_⟩
  obtain ⟨hc_conj, hc_inv⟩ := charPlaq_conj_and_inv F_sc.rep
  exact (siteCorr_offGrid_and_latticeSchwinger_signedPerm4_eq
    (L := twoLoopTorusSide M₁ K m) hc_conj hc_inv (β_sc m) (ha_pos m)
    (plaqCubeCellField F_sc.wilsonPlaq)
    (fun y U ↦ plaqCubeCellField_cellRefl0 F_sc.wilsonPlaq hc_conj hc_inv y U)
    (fun σ y U ↦ plaqCubeCellField_ofPerm σ F_sc.wilsonPlaq hc_inv y U)).2.2.2 F_sc (Z_F m) g k F

end TurnkeyLayer2ASynthesis


/-!
## Section 4 (`UCSB4`): Two-Sided Corner-Field Reflection-Breaking and Degree-`4` Hypercubic
Anisotropy Controls
-/

section SignedPerm384Foils

/-- **UCSB4 (`corner_cellRefl0_breaks_vs_cubeCell_signedPerm384_and_quartic_anisotropy_foils`):**
    Two-sided controls certifying `UCSB1` and `UCSB2`:
    1. **Corner `plaqSiteField` breaks `cellRefl0` on `SU2Group` (`2 ≤ L`):**
       Whereas `plaqCubeCellField` reads the cell and satisfies all `384` `SignedPerm4` symmetries
       on `cube4 L`, the corner field `plaqSiteField` fails `cellRefl0` at every site `x : Site4D
       (cube4 L)` whenever `2 ≤ L` (`∃ U, plaqSiteField ... (cellRefl0 x) U ≠ plaqSiteField ... x
       (reflLinkConfig0 U)`);
    2. **`hypercubicQuartic4` satisfies all `384` `SignedPerm4` symmetries yet breaks `O(4)`:**
       `∀ g v, hypercubicQuartic4 (g • v) = hypercubicQuartic4 v`, yet under the single Pythagorean
       rotation `rot01Orthogonal (3 / 5) (4 / 5) _`,
       `hypercubicQuartic4 (o4Equiv4 (rot01Orthogonal (3 / 5) (4 / 5) _) ![1, 0, 0, 0]) =
       337 / 625 ≠ 1 = hypercubicQuartic4 ![1, 0, 0, 0]`. -/
theorem corner_cellRefl0_breaks_vs_cubeCell_signedPerm384_and_quartic_anisotropy_foils :
    (∀ {L : ℕ}, 2 ≤ L → ∀ x : Site4D (cube4 L),
      let s_su2 := su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
      ∃ U : Link4D (cube4 L) → SU2Group,
        plaqSiteField s_su2 (cellRefl0 x) U ≠ plaqSiteField s_su2 x (reflLinkConfig0 U)) ∧
    (∀ (g : SignedPerm4) (v : Spacetime4),
      hypercubicQuartic4 (g • v) = hypercubicQuartic4 v) ∧
    hypercubicQuartic4 (![1, 0, 0, 0] : Spacetime4) = 1 ∧
    hypercubicQuartic4
        (o4Equiv4 (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) (![1, 0, 0, 0] : Spacetime4)) =
      337 / 625 ∧
    (337 / 625 : ℝ) ≠ 1 := by
  refine ⟨fun {L} hL x ↦ ?_,
    fun g v ↦ (euclidNormSq4_and_quartic_signedPerm4_inv g v).2,
    ?_, ?_, by norm_num⟩
  · set C_su2 := su2IsCompactConnectedSimpleLieGroup.carrier
    have hs_eq : C_su2.wilsonPlaq = charPlaq SU2Group su2FundRep := rfl
    have hs1 : C_su2.wilsonPlaq 1 = 2 := by rw [hs_eq, charPlaq_one]
    have hsg : C_su2.wilsonPlaq su2NegOne ≠ C_su2.wilsonPlaq 1 := by
      have hneg : C_su2.wilsonPlaq su2NegOne = -2 := by
        rw [hs_eq]
        have h := charPlaq_negOne_mul 1
        rwa [mul_one, charPlaq_one] at h
      rw [hneg, hs1]
      norm_num
    exact plaqSiteField_not_readsCell C_su2.wilsonPlaq C_su2.wilsonPlaq_conj C_su2.wilsonPlaq_inv
      (fun _ ↦ hL) su2NegOne hsg (by rw [hs1]; norm_num) x
  · unfold hypercubicQuartic4
    rw [Fin.sum_univ_four]
    norm_num
  · unfold hypercubicQuartic4
    set R₃₅ := rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)
    have hv_rot : ∀ μ : Fin 4,
        (o4Equiv4 R₃₅ ![1, 0, 0, 0]) μ =
          if μ = 0 then (3 / 5 : ℝ) else if μ = 1 then (4 / 5 : ℝ) else 0 := by
      intro μ
      change (rot01Matrix (3 / 5) (4 / 5)).mulVec (![1, 0, 0, 0] : Spacetime4) μ = _
      fin_cases μ <;>
        simp [rot01Matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    rw [Fin.sum_univ_four, hv_rot 0, hv_rot 1, hv_rot 2, hv_rot 3]
    norm_num

end SignedPerm384Foils

end

end Aperanton.UVSignedPerm384AndLayer2ASynthesis4D
