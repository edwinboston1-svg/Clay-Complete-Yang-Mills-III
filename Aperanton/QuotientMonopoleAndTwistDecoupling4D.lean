/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TorusH2ExactClassification4D
import Aperanton.RescaledOffDiagShellBound4D

/-!
# Telescopic Monopole Suppression, Antipodal Twist Decoupling, and Quotient `hoffB` Transfer
(`Aperanton.QuotientMonopoleAndTwistDecoupling4D`)

Serves `DOCS/III-WALL5-QUOTIENT-TWIST-DECOUPLING-AND-MULTICHANNEL-DISCHARGE-4D-PREREGISTRATION.md`,
section 8 (`QMTD2`, `QMTD3`, `QMTD4`).

## What this file proves

1. **Section 1 (`QMTD2`, `W = 0` Mack–Petkova 1979):**
   - `centralKerCommGroup`, `cubeFacePlaq`, `cochainD2`: equips any central kernel
     `π.ker ≤ Subgroup.center G_sc` with `CommGroup π.ker`, enumerates the 6 boundary plaquettes
     of `c : Cube4D N`, and evaluates the `Additive π.ker`-valued 3-cube coboundary `torusD2`.
   - `telescopic_prod_sum_mismatch_le` (`QMTD2a`, zero open hypotheses): for finite `P, Z` with
     `0 ≤ w p z` and `∑ z : Z, w p z = 1`, `S : Finset P`, `z₀ : P → Z`, and `0 ≤ ε` with
     `∀ p ∈ S, ∀ z ≠ z₀ p, w p z ≤ ε`, summing `∏ p : P, w p (ω p)` over all `ω : P → Z` that
     deviate from `z₀` on `S` is bounded by `(S.card : ℝ) * (Fintype.card Z : ℝ) * ε` (with zero
     `|Z|^{|P|}` cochain-entropy factor).
   - `cube_monopole_sheetWeight_sum_le` (`QMTD2b`, zero open hypotheses): on any compact faithful
     central cover `(G_sc, F_sc)` over `(G, L)`, uses `cube3BianchiProd_eq_one` and `QMTD2a` to
     bound the `cochainD2 ≠ 0` `sheetWeight` sum on any small-deficit 3-cube `c` by
     `6 * (Fintype.card π.ker : ℝ) * Real.exp (-(α * (δ_Z / 2)))`.
   - `monopole_cochain_expect_peierls_suppression` (`QMTD2c`, zero open hypotheses): combines
     `QMTD2b`, `CQL6a`, `CQL6b`, and `simple_lie_plaquette_largeField_evenBox` on `cube4 (2 * n)`
     (`1 ≤ β`, `0 ≤ α`) to bound single-cube, global-torus (`24 * (2 * n)^4 * ...`), and fixed
     sub-box (`24 * M^4 * ... → 0` along `twoLoopBetaSchedule`) normalized monopole weights.

2. **Section 2 (`QMTD3`, `W = 0` Tomboulis–Yaffe 1985):**
   - `closed_cochain_sum_eq_card_im_mul_antipodal_flux_sum` (`QMTD3a`, zero open hypotheses):
     uses `TorusH2ExactClassification4D.torus4D_closed_eq_torusD1_add_shiftedFluxSheet`, exact
     coset fibration over `(torusD1 ...).range × (Plane4D → Additive π_G.ker)`, and `1`-coboundary
     Haar invariance (`CQL6b`) to rewrite the monopole-free cochain sum as
     `Fintype.card (torusD1 ...).range` times the sum over the `Fintype.card π_G.ker ^ 6`
     antipodal boundary-twist representatives `antipodalTwistCochain n π_G hcent f`.
   - `monopoleFree_expect_eq_antipodal_twist_convex_sum` &
     `ymExpect4D_quotient_sub_untwistedSheet_le` (`QMTD3b`, zero open hypotheses): cancels
     `Fintype.card (torusD1 ...).range` to express the monopole-free expectation as an exact
     convex combination of `|π_G.ker|^6` antipodal twist expectations, and bounds the deviation
     of `ymExpect4D G L.carrier.wilsonPlaq` from the untwisted (`f = 0`) sheet expectation for all
     monopole fractions in `[0, 1)`.
   - `boundary_twist_convex_decoupling_and_cov_collapse` (`QMTD3c`, GIVEN `hsec_F`, `hsec_H`):
     bounds convex-mixture drift and between-sector covariance under exponential twist-sector
     decay, contrasted with `between_sector_var_pos_of_two_distinct_sectors` (`Foil F4`).

3. **Section 3 (`QMTD4`):**
   - `siteCorr_quotient_eq_cover_at_zero_and_one` (`QMTD4a`, zero open hypotheses): proves
     `siteCorr` equality between `rescaledCubeField` on `(G, L)` and `faithfulRescaledCubeField`
     on `(G_sc, F_sc)` at `k = 0` (`= 1`) and `k = 1` (`= 0`).
   - `hasenfratz_reindex_faithfulTwoLoop_to_quotient` (`QMTD4b`, zero open hypotheses): absorbs
     any finite Hasenfratz–Hasenfratz 1-loop shift `Δβ_1loop : ℝ` by a dyadic rung shift `m₁ : ℕ`
     so `r_K * twoLoopBetaSchedule G L β_cross δβ_G m + Δβ_1loop` equals
     `faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc (m + m₁)` identically for all `m : ℕ`.
   - `quotient_hoffB_and_schwinger_of_cover_and_siteCorr_diff`,
     `quotient_unpacked_continuum_tuple_of_cover_hoffB_and_siteCorr_diff_general`, and
     `groundedYangMills4D_of_cover_hoffB_and_siteCorr_diff` (`QMTD4c`): transfers `hoffB` from
     `(G_sc, F_sc)` to `(G, L)` with `C₀_G := C₀_sc + 1` given `hsite_diff_ge2` (`2 ≤ k`),
     eliminating the standalone `hoffB`-on-`G` hypothesis of `CQL3`.

## What this file does not prove

- `QMTD3c` takes the sector-mean twist decay bounds `hsec_F` and `hsec_H` as explicit hypotheses.
- `QMTD4c` takes the simply-connected cover inputs (`hcold_sc`, `hdecay_sc`, `hv_floor_sc`,
  `hoffB_sc`, `hrot_sc`, `hUrsell4_lb_sc`) and `hsite_diff_ge2` (`2 ≤ k` separated quarter-box
  shell `siteCorr` convergence between `(G, L)` and `(G_sc, F_sc)`) as explicit hypotheses.
- On `twoLoopTorusSide` (where `(2 * n_m)^4` grows faster than polynomial `β_m`), `QMTD2c` proves
  unconditional monopole decay on fixed-radius local sub-boxes, not polymer cluster cancellation
  of disconnected bulk monopoles.
- `(UNB)` is not proved. The four-dimensional continuum gap is not proved.

## Attribution (`W = 0`)

Center-sheet partition-of-unity expansions and monopole/vortex Peierls bounds are classical
(Mack–Petkova 1979; Tomboulis 1981; Tomboulis–Yaffe 1985), as is the Hasenfratz–Hasenfratz 1-loop
coupling shift between lattice gauge actions (Hasenfratz–Hasenfratz 1980). What is built here is
their exact kernel formalization on `Link4D` / `Plaquette4D` / `Cube4D` and the `C₀_sc + 1`
off-diagonal shell transfer to `GroundedYangMills4D G L`.
-/

set_option autoImplicit false

namespace Aperanton.QuotientMonopoleAndTwistDecoupling4D

open Filter Set Topology MeasureTheory Matrix Finset
open scoped Matrix InnerProductSpace
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.QuotientCoverAndUVEquiv4D
open Aperanton.CentralQuotientLocalEquiv4D
open Aperanton.TorusH2ExactClassification4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecLatticeVariance4D Aperanton.ClaySpecCompactness4D
open Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.OffDiagGapMesh
open Aperanton.ContinuumUrsell4NonVanishing4D
open Aperanton.ClaySpecEuclideanModel4D (EuclideanFields)
open Aperanton.LatticeGroup4D
open Aperanton.MonopoleFreeOpenCylinder4D
  (Plane4D CubeDir4D Cube4D torusD1 torusD2 TorusH2 torusPlaneSite torusFluxPeriod
    torusFluxSheet torusD2_comp_torusD1 torusFluxPeriod_torusD1 wilsonProb4D
    between_sector_var_pos_of_two_distinct_sectors)

noncomputable section

/-!
## Section 1 (`QMTD2`): Telescopic Partition-of-Unity `Z'`-Monopole 3-Cube Coboundary Suppression
-/

section TelescopicMonopoleSuppression

private instance instNeZeroCube4Even (n : ℕ) [NeZero n] (μ : Fin 4) :
    NeZero (cube4 (2 * n) μ) :=
  ⟨Nat.mul_ne_zero (by norm_num) (NeZero.ne n)⟩

/-- Equips any central kernel `π.ker ≤ Subgroup.center G_sc` with its canonical `CommGroup`
    structure extending `Subgroup.toGroup`. -/
@[instance_reducible]
def centralKerCommGroup {G_sc H : Type*} [Group G_sc] [Group H]
    (π : G_sc →* H) (hcent : π.ker ≤ Subgroup.center G_sc) : CommGroup π.ker :=
  { (inferInstance : Group π.ker) with
    mul_comm := fun a b ↦ Subtype.ext ((Subgroup.mem_center_iff.mp (hcent a.2) b.1).symm) }

@[instance_reducible]
private instance instCentralKerCommGroup {G_sc H : Type*} [Group G_sc] [Group H]
    {π : G_sc →* H} [h : Fact (π.ker ≤ Subgroup.center G_sc)] : CommGroup π.ker :=
  centralKerCommGroup π h.out

private lemma pull_six_central {Gc : Type*} [Group Gc]
    {z0 z1 z2 z3 z4 z5 v0 v1 v2 v3 v4 v5 : Gc}
    (hc1 : ∀ g : Gc, g * z1 = z1 * g)
    (hc2 : ∀ g : Gc, g * z2 = z2 * g)
    (hc3 : ∀ g : Gc, g * z3⁻¹ = z3⁻¹ * g)
    (hc4 : ∀ g : Gc, g * z4⁻¹ = z4⁻¹ * g)
    (hc5 : ∀ g : Gc, g * z5⁻¹ = z5⁻¹ * g) :
    (z0 * v0) * (z1 * v1) * (z2 * v2) * (z3⁻¹ * v3) * (z4⁻¹ * v4) * (z5⁻¹ * v5) =
      (z0 * z1 * z2 * z3⁻¹ * z4⁻¹ * z5⁻¹) * (v0 * v1 * v2 * v3 * v4 * v5) := by
  calc (z0 * v0) * (z1 * v1) * (z2 * v2) * (z3⁻¹ * v3) * (z4⁻¹ * v4) * (z5⁻¹ * v5)
      = z0 * (v0 * z1) * v1 * (z2 * v2) * (z3⁻¹ * v3) * (z4⁻¹ * v4) * (z5⁻¹ * v5) := by
          simp only [mul_assoc]
    _ = z0 * z1 * ((v0 * v1) * z2) * v2 * (z3⁻¹ * v3) * (z4⁻¹ * v4) * (z5⁻¹ * v5) := by
          rw [hc1 v0]; simp only [mul_assoc]
    _ = z0 * z1 * z2 * ((v0 * v1 * v2) * z3⁻¹) * v3 * (z4⁻¹ * v4) * (z5⁻¹ * v5) := by
          rw [hc2 (v0 * v1)]; simp only [mul_assoc]
    _ = z0 * z1 * z2 * z3⁻¹ * ((v0 * v1 * v2 * v3) * z4⁻¹) * v4 * (z5⁻¹ * v5) := by
          rw [hc3 (v0 * v1 * v2)]; simp only [mul_assoc]
    _ = z0 * z1 * z2 * z3⁻¹ * z4⁻¹ * ((v0 * v1 * v2 * v3 * v4) * z5⁻¹) * v5 := by
          rw [hc4 (v0 * v1 * v2 * v3)]; simp only [mul_assoc]
    _ = (z0 * z1 * z2 * z3⁻¹ * z4⁻¹ * z5⁻¹) * (v0 * v1 * v2 * v3 * v4 * v5) := by
          rw [hc5 (v0 * v1 * v2 * v3 * v4)]; simp only [mul_assoc]

/-- The 6 boundary plaquettes of an elementary 3-cube `c : Cube4D N`, ordered to match the 6
    faces of `cube3BianchiProd`. -/
def cubeFacePlaq {N : Fin 4 → ℕ} (c : Cube4D N) : Fin 6 → Plaquette4D N :=
  let x := c.1
  let p := c.2.1.1
  let q := c.2.1.2.1
  let r := c.2.1.2.2
  let hpq := c.2.2.1
  let hqr := c.2.2.2
  let hpr := hpq.trans hqr
  fun i ↦ match i with
  | 0 => (x, ⟨(p, q), hpq⟩)
  | 1 => (shiftSite4D x q, ⟨(p, r), hpr⟩)
  | 2 => (x, ⟨(q, r), hqr⟩)
  | 3 => (shiftSite4D x r, ⟨(p, q), hpq⟩)
  | 4 => (x, ⟨(p, r), hpr⟩)
  | 5 => (shiftSite4D x p, ⟨(q, r), hqr⟩)

/-- Evaluates the `Additive π.ker`-valued 3-cube coboundary `torusD2` of a multiplicative
    `π.ker`-valued 2-cochain `ω : Plaquette4D N → π.ker`. -/
def cochainD2 {N : Fin 4 → ℕ} {G_sc H : Type*} [Group G_sc] [Group H]
    (π : G_sc →* H) (hcent : π.ker ≤ Subgroup.center G_sc)
    (ω : Plaquette4D N → π.ker) : Cube4D N → Additive π.ker :=
  have _ : Fact (π.ker ≤ Subgroup.center G_sc) := ⟨hcent⟩
  torusD2 N (Additive π.ker) (fun p ↦ Additive.ofMul (ω p))

private lemma cochainD2_congr_faces {N : Fin 4 → ℕ} {G_sc H : Type*} [Group G_sc] [Group H]
    (π : G_sc →* H) (hcent : π.ker ≤ Subgroup.center G_sc)
    {ω₁ ω₂ : Plaquette4D N → π.ker} {c : Cube4D N}
    (h : ∀ i : Fin 6, ω₁ (cubeFacePlaq c i) = ω₂ (cubeFacePlaq c i)) :
    cochainD2 π hcent ω₁ c = cochainD2 π hcent ω₂ c := by
  have _ : Fact (π.ker ≤ Subgroup.center G_sc) := ⟨hcent⟩
  rcases c with ⟨x, ⟨⟨p, q, r⟩, ⟨hpq, hqr⟩⟩⟩
  have h0 := congrArg Additive.ofMul (h 0)
  have h1 := congrArg Additive.ofMul (h 1)
  have h2 := congrArg Additive.ofMul (h 2)
  have h3 := congrArg Additive.ofMul (h 3)
  have h4 := congrArg Additive.ofMul (h 4)
  have h5 := congrArg Additive.ofMul (h 5)
  dsimp only [cubeFacePlaq] at h0 h1 h2 h3 h4 h5
  unfold cochainD2 torusD2
  dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [h0, h1, h2, h3, h4, h5]

/-- **`QMTD2a` (`telescopic_prod_sum_mismatch_le` — zero open hypotheses):**
    Partition-of-unity marginalization bound: when `0 ≤ w p z` and `∑ z : Z, w p z = 1` for every
    `p : P`, summing `∏ p : P, w p (ω p)` over all configurations `ω : P → Z` that deviate from
    `z₀` on `S : Finset P` is bounded by `(S.card : ℝ) * (Fintype.card Z : ℝ) * ε`, completely
    independent of `Fintype.card P` (eliminating any `|Z|^{|P|}` entropy factor). -/
theorem telescopic_prod_sum_mismatch_le
    {P Z : Type*} [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z]
    (w : P → Z → ℝ)
    (hw_nn : ∀ (p : P) (z : Z), 0 ≤ w p z)
    (hw_sum : ∀ p : P, ∑ z : Z, w p z = 1)
    (S : Finset P) (z₀ : P → Z) {ε : ℝ} (hε : 0 ≤ ε)
    (hw_off : ∀ p ∈ S, ∀ z : Z, z ≠ z₀ p → w p z ≤ ε) :
    (∑ ω ∈ Finset.univ.filter (fun ω : P → Z ↦ ∃ p ∈ S, ω p ≠ z₀ p),
      ∏ p : P, w p (ω p)) ≤
      (S.card : ℝ) * (Fintype.card Z : ℝ) * ε := by
  have hprod_nn : ∀ ω : P → Z, 0 ≤ ∏ p : P, w p (ω p) :=
    fun ω ↦ Finset.prod_nonneg fun p _ ↦ hw_nn p (ω p)
  have hpt : ∀ ω : P → Z,
      (if ∃ p ∈ S, ω p ≠ z₀ p then ∏ p : P, w p (ω p) else 0) ≤
        ∑ q ∈ S, (if ω q ≠ z₀ q then ∏ p : P, w p (ω p) else 0) := by
    intro ω
    by_cases hex : ∃ p ∈ S, ω p ≠ z₀ p
    · simp only [hex, ↓reduceIte]
      obtain ⟨q₀, hq₀S, hq₀_ne⟩ := hex
      have hsingle := Finset.single_le_sum
        (f := fun q ↦ if ω q ≠ z₀ q then ∏ p : P, w p (ω p) else 0)
        (fun q _ ↦ by by_cases h : ω q ≠ z₀ q <;> simp [h, hprod_nn ω]) hq₀S
      simpa [hq₀_ne] using hsingle
    · simp only [hex, ↓reduceIte]
      exact Finset.sum_nonneg fun q _ ↦ by
        by_cases h : ω q ≠ z₀ q <;> simp [h, hprod_nn ω]
  have hmarg : ∀ q ∈ S,
      (∑ ω : P → Z, (if ω q ≠ z₀ q then ∏ p : P, w p (ω p) else 0)) ≤
        (Fintype.card Z : ℝ) * ε := by
    intro q hqS
    let g : P → Z → ℝ := fun p z ↦
      if p = q then (if z ≠ z₀ q then w q z else 0) else w p z
    have hg_prod : ∀ ω : P → Z,
        (if ω q ≠ z₀ q then ∏ p : P, w p (ω p) else 0) = ∏ p : P, g p (ω p) := by
      intro ω
      by_cases hne : ω q = z₀ q
      · simp only [ne_eq, hne, not_true_eq_false, ↓reduceIte]
        symm
        refine Finset.prod_eq_zero (Finset.mem_univ q) ?_
        dsimp only [g]
        simp [hne]
      · have hne' : ω q ≠ z₀ q := hne
        simp only [ne_eq, hne, not_false_eq_true, ↓reduceIte]
        refine Finset.prod_congr rfl fun p _ ↦ ?_
        dsimp only [g]
        by_cases hpq : p = q
        · subst hpq; simp [hne']
        · simp [hpq]
    simp_rw [hg_prod, ← Fintype.prod_sum]
    rw [← Finset.mul_prod_erase Finset.univ (fun p ↦ ∑ z : Z, g p z) (Finset.mem_univ q)]
    have herase : (∏ p ∈ Finset.univ.erase q, ∑ z : Z, g p z) = 1 := by
      refine Finset.prod_eq_one fun p hp ↦ ?_
      have hpq : p ≠ q := (Finset.mem_erase.mp hp).1
      simp only [g, hpq, ↓reduceIte]
      exact hw_sum p
    rw [herase, mul_one]
    have hq_sum : (∑ z : Z, g q z) ≤ ∑ _z : Z, ε := by
      refine Finset.sum_le_sum fun z _ ↦ ?_
      dsimp only [g]
      simp only [↓reduceIte]
      by_cases hz : z = z₀ q
      · simp [hz, hε]
      · have hz' : z ≠ z₀ q := hz
        simp only [ne_eq, hz, not_false_eq_true, ↓reduceIte]
        exact hw_off q hqS z hz'
    refine hq_sum.trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  calc (∑ ω ∈ Finset.univ.filter (fun ω : P → Z ↦ ∃ p ∈ S, ω p ≠ z₀ p),
          ∏ p : P, w p (ω p))
      = ∑ ω : P → Z, (if ∃ p ∈ S, ω p ≠ z₀ p then ∏ p : P, w p (ω p) else 0) := by
          rw [Finset.sum_filter]
    _ ≤ ∑ ω : P → Z, ∑ q ∈ S, (if ω q ≠ z₀ q then ∏ p : P, w p (ω p) else 0) :=
          Finset.sum_le_sum fun ω _ ↦ hpt ω
    _ = ∑ q ∈ S, ∑ ω : P → Z, (if ω q ≠ z₀ q then ∏ p : P, w p (ω p) else 0) :=
          Finset.sum_comm
    _ ≤ ∑ _q ∈ S, ((Fintype.card Z : ℝ) * ε) :=
          Finset.sum_le_sum hmarg
    _ = (S.card : ℝ) * (Fintype.card Z : ℝ) * ε := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-- **`QMTD2b` (`cube_monopole_sheetWeight_sum_le` — zero open hypotheses):**
    For any compact faithful central cover `(G_sc, F_sc)` over `(G, L)`, there exist uniform
    constants `δ_lift > 0` and `δ_Z > 0` (independent of lattice dimensions `N` and stiffness `α`)
    such that on any 3-cube `c : Cube4D N` whose 6 boundary faces have `matrixPlaq L` deficit
    `< δ_lift`, summing `∏ p, sheetWeight F_sc π α ((ω p).1⁻¹ * plaquetteHolonomy4D U p)` over
    `{ω : Plaquette4D N → π.ker | cochainD2 π hcent ω c ≠ 0}` is bounded by
    `6 * (Fintype.card π.ker : ℝ) * Real.exp (-(α * (δ_Z / 2)))`. -/
theorem cube_monopole_sheetWeight_sum_le
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (π : G_sc →* carrierRange L) (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π)
    (hcent : π.ker ≤ Subgroup.center G_sc) [Fintype π.ker] :
    ∃ (δ_lift δ_Z : ℝ),
      0 < δ_lift ∧ 0 < δ_Z ∧
      ∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (U : Link4D N → G_sc) {α : ℝ},
        0 ≤ α → ∀ (c : Cube4D N),
        (∀ i : Fin 6,
          (L.repDim : ℝ) - matrixPlaq L (π (plaquetteHolonomy4D U (cubeFacePlaq c i))) <
            δ_lift) →
        ∀ [DecidableEq (Additive π.ker)],
          (∑ ω ∈ Finset.univ.filter (fun ω : Plaquette4D N → π.ker ↦ cochainD2 π hcent ω c ≠ 0),
            ∏ p : Plaquette4D N, sheetWeight F_sc π α ((ω p).1⁻¹ * plaquetteHolonomy4D U p)) ≤
            6 * (Fintype.card π.ker : ℝ) * Real.exp (-(α * (δ_Z / 2))) := by
  have hmat_cont : Continuous (matrixPlaq L ∘ π) := by
    have heq : matrixPlaq L = (carrierRangeGaugeCarrier L).wilsonPlaq :=
      (carrierRangeGaugeCarrier_wilsonPlaq_eq_matrixPlaq L).symm
    rw [heq]
    exact (carrierRangeGaugeCarrier L).continuous_wilsonPlaq.comp hπ_cont
  have htomb := tomboulis_sheet_partition_of_unity_and_cochain_invariance
    F_sc π hcent (matrixPlaq L) hmat_cont (cube4 1)
  have hsw_pos := htomb.1
  have hsw_pou := htomb.2.1
  obtain ⟨δ_Z, hδ_Z_pos, hsupp⟩ := htomb.2.2.1
  obtain ⟨V₁, V₆, locLift, hV₁_open, h1V₁, hV₁_symm, hV₁_conj,
    _, _, _, hprod6, hV₆_ker, _, _, _, _, _, hloc_props⟩ :=
    exists_finite_ker_small_field_neighborhoods π hπ_cont hπ_surj (Set.toFinite _)
  have hlaws := faithful_wilsonPlaq_laws F_sc
  let V₁' : Set G_sc := V₁ ∩ {w : G_sc | (d_sc : ℝ) - F_sc.wilsonPlaq w < δ_Z / 4}
  have hV₁'_open : IsOpen V₁' :=
    hV₁_open.inter (isOpen_lt (continuous_const.sub hlaws.2.1) continuous_const)
  have h1V₁' : (1 : G_sc) ∈ V₁' := by
    refine ⟨h1V₁, ?_⟩
    change (d_sc : ℝ) - F_sc.wilsonPlaq 1 < δ_Z / 4
    rw [hlaws.2.2.2.2.1, sub_self]
    linarith
  have hopen_map : IsOpenMap π := isOpenMap_of_continuous_surjective_hom π hπ_cont hπ_surj
  have hW'_open : IsOpen (π '' V₁') := hopen_map V₁' hV₁'_open
  have h1W' : (1 : carrierRange L) ∈ π '' V₁' := ⟨1, h1V₁', map_one π⟩
  obtain ⟨δ_lift, hδ_lift_pos, hδ_in_W'⟩ :=
    exists_plaquette_deficit_threshold_for_open_nhds L hW'_open h1W'
  have honto_surj : Function.Surjective (carrierOnto L) :=
    (repToUnitaryHom L.carrier.rep).rangeRestrict_surjective
  have hW'_of_def : ∀ v : carrierRange L,
      (L.repDim : ℝ) - matrixPlaq L v < δ_lift → v ∈ π '' V₁' := by
    intro v hv
    obtain ⟨g, rfl⟩ := honto_surj v
    exact hδ_in_W' g hv
  refine ⟨δ_lift, δ_Z, hδ_lift_pos, hδ_Z_pos, ?_⟩
  intro N _ U α hα c hfaces _
  classical
  have _ : Fact (π.ker ≤ Subgroup.center G_sc) := ⟨hcent⟩
  let S : Finset (Plaquette4D N) := Finset.univ.image (cubeFacePlaq c)
  have hS_card : S.card ≤ 6 := by
    calc S.card ≤ (Finset.univ : Finset (Fin 6)).card := Finset.card_image_le
      _ = 6 := Fintype.card_fin 6
  have hface_mem : ∀ i : Fin 6, cubeFacePlaq c i ∈ S :=
    fun i ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i)
  -- Hide `locLift` behind plain existentially-eliminated functions `w_f` and `z₀`
  -- so `whnf` and `abel` never unfold `Classical.choose`:
  have hex_lift : ∃ (w_f : Plaquette4D N → G_sc) (z₀ : Plaquette4D N → π.ker),
      ∀ i : Fin 6,
        let p := cubeFacePlaq c i
        w_f p ∈ V₁ ∧ (d_sc : ℝ) - F_sc.wilsonPlaq (w_f p) ≤ δ_Z / 4 ∧
        plaquetteHolonomy4D U p = (z₀ p).1 * w_f p := by
    let w_loc : Plaquette4D N → G_sc := fun p ↦ locLift (π (plaquetteHolonomy4D U p))
    have hz_ker : ∀ p ∈ S, plaquetteHolonomy4D U p * (w_loc p)⁻¹ ∈ π.ker := by
      intro p hpS
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hpS
      have hmem' : π (plaquetteHolonomy4D U (cubeFacePlaq c i)) ∈ π '' V₁' :=
        hW'_of_def _ (hfaces i)
      have hmem₁ : π (plaquetteHolonomy4D U (cubeFacePlaq c i)) ∈ π '' V₁ := by
        rcases hmem' with ⟨w, hw, hwπ⟩
        exact ⟨w, hw.1, hwπ⟩
      have hπ_loc : π (w_loc (cubeFacePlaq c i)) =
          π (plaquetteHolonomy4D U (cubeFacePlaq c i)) := (hloc_props _ hmem₁).2.1
      rw [MonoidHom.mem_ker, map_mul, map_inv, hπ_loc, mul_inv_cancel]
    let z_fn : Plaquette4D N → π.ker := fun p ↦
      if hp : p ∈ S then ⟨plaquetteHolonomy4D U p * (w_loc p)⁻¹, hz_ker p hp⟩ else 1
    refine ⟨w_loc, z_fn, fun i ↦ ?_⟩
    let p := cubeFacePlaq c i
    have hmem' : π (plaquetteHolonomy4D U p) ∈ π '' V₁' := hW'_of_def _ (hfaces i)
    rcases hmem' with ⟨w', ⟨hw'V₁, hw'def⟩, hw'π⟩
    have hmem₁ : π (plaquetteHolonomy4D U p) ∈ π '' V₁ := ⟨w', hw'V₁, hw'π⟩
    have hw_eq : w' = w_loc p := ((hloc_props _ hmem₁).2.2.1 w' hw'V₁).mp hw'π
    have hpS : p ∈ S := hface_mem i
    have hz_val : (z_fn p).1 = plaquetteHolonomy4D U p * (w_loc p)⁻¹ := by simp [z_fn, hpS]
    refine ⟨hw_eq ▸ hw'V₁, ?_, ?_⟩
    · have hlt : (d_sc : ℝ) - F_sc.wilsonPlaq (w_loc p) < δ_Z / 4 := hw_eq ▸ hw'def
      exact hlt.le
    · rw [hz_val, inv_mul_cancel_right]
  obtain ⟨w_f, z₀, hface_props⟩ := hex_lift
  -- Prove cochainD2 π hcent z₀ c = 0 via the 6-face non-abelian 3-cube Bianchi identity
  have hz₀_closed_c : cochainD2 π hcent z₀ c = 0 := by
    rcases c with ⟨x, ⟨⟨p, q, r⟩, ⟨hpq, hqr⟩⟩⟩
    let c₀ : Cube4D N := (x, ⟨(p, q, r), ⟨hpq, hqr⟩⟩)
    have hbianchi := cube3BianchiProd_eq_one U x p q r
    unfold cube3BianchiProd cube4DTransportedFace at hbianchi
    have ho0 : orientedPlaqHolonomy4D U x p q = plaquetteHolonomy4D U (cubeFacePlaq c₀ 0) := rfl
    have ho1 : orientedPlaqHolonomy4D U (shiftSite4D x q) p r =
      plaquetteHolonomy4D U (cubeFacePlaq c₀ 1) := rfl
    have ho2 : orientedPlaqHolonomy4D U x q r = plaquetteHolonomy4D U (cubeFacePlaq c₀ 2) := rfl
    have ho3 : orientedPlaqHolonomy4D U (shiftSite4D x r) p q =
      plaquetteHolonomy4D U (cubeFacePlaq c₀ 3) := rfl
    have ho4 : orientedPlaqHolonomy4D U x p r = plaquetteHolonomy4D U (cubeFacePlaq c₀ 4) := rfl
    have ho5 : orientedPlaqHolonomy4D U (shiftSite4D x p) q r =
      plaquetteHolonomy4D U (cubeFacePlaq c₀ 5) := rfl
    rw [ho0, ho1, ho2, ho3, ho4, ho5] at hbianchi
    let z_0 : G_sc := (z₀ (cubeFacePlaq c₀ 0)).1
    let z_1 : G_sc := (z₀ (cubeFacePlaq c₀ 1)).1
    let z_2 : G_sc := (z₀ (cubeFacePlaq c₀ 2)).1
    let z_3 : G_sc := (z₀ (cubeFacePlaq c₀ 3)).1
    let z_4 : G_sc := (z₀ (cubeFacePlaq c₀ 4)).1
    let z_5 : G_sc := (z₀ (cubeFacePlaq c₀ 5)).1
    let v0 : G_sc := w_f (cubeFacePlaq c₀ 0)
    let v1 : G_sc := U (x, q) * w_f (cubeFacePlaq c₀ 1) * (U (x, q))⁻¹
    let v2 : G_sc := w_f (cubeFacePlaq c₀ 2)
    let v3 : G_sc := U (x, r) * (w_f (cubeFacePlaq c₀ 3))⁻¹ * (U (x, r))⁻¹
    let v4 : G_sc := (w_f (cubeFacePlaq c₀ 4))⁻¹
    let v5 : G_sc := U (x, p) * (w_f (cubeFacePlaq c₀ 5))⁻¹ * (U (x, p))⁻¹
    have hc_comm : ∀ {z : G_sc}, z ∈ Subgroup.center G_sc → ∀ g : G_sc, g * z = z * g :=
      fun hz g ↦ Subgroup.mem_center_iff.mp hz g
    have hz1c : z_1 ∈ Subgroup.center G_sc := hcent (z₀ (cubeFacePlaq c₀ 1)).2
    have hz2c : z_2 ∈ Subgroup.center G_sc := hcent (z₀ (cubeFacePlaq c₀ 2)).2
    have hz3c : z_3 ∈ Subgroup.center G_sc := hcent (z₀ (cubeFacePlaq c₀ 3)).2
    have hz4c : z_4 ∈ Subgroup.center G_sc := hcent (z₀ (cubeFacePlaq c₀ 4)).2
    have hz5c : z_5 ∈ Subgroup.center G_sc := hcent (z₀ (cubeFacePlaq c₀ 5)).2
    have hf0 : plaquetteHolonomy4D U (cubeFacePlaq c₀ 0) = z_0 * v0 := (hface_props 0).2.2
    have hf1 : U (x, q) * plaquetteHolonomy4D U (cubeFacePlaq c₀ 1) * (U (x, q))⁻¹ = z_1 * v1 := by
      rw [(hface_props 1).2.2]
      change U (x, q) * (z_1 * w_f (cubeFacePlaq c₀ 1)) * (U (x, q))⁻¹ =
        z_1 * (U (x, q) * w_f (cubeFacePlaq c₀ 1) * (U (x, q))⁻¹)
      calc U (x, q) * (z_1 * w_f (cubeFacePlaq c₀ 1)) * (U (x, q))⁻¹
          = (U (x, q) * z_1) * w_f (cubeFacePlaq c₀ 1) * (U (x, q))⁻¹ := by
              simp only [mul_assoc]
        _ = z_1 * (U (x, q) * w_f (cubeFacePlaq c₀ 1) * (U (x, q))⁻¹) := by
              rw [hc_comm hz1c (U (x, q))]; simp only [mul_assoc]
    have hf2 : plaquetteHolonomy4D U (cubeFacePlaq c₀ 2) = z_2 * v2 := (hface_props 2).2.2
    have hf3 : U (x, r) * (plaquetteHolonomy4D U (cubeFacePlaq c₀ 3))⁻¹ * (U (x, r))⁻¹ =
        z_3⁻¹ * v3 := by
      rw [(hface_props 3).2.2]
      have hinv : (z_3 * w_f (cubeFacePlaq c₀ 3))⁻¹ = z_3⁻¹ * (w_f (cubeFacePlaq c₀ 3))⁻¹ := by
        rw [_root_.mul_inv_rev, hc_comm (Subgroup.inv_mem _ hz3c) (w_f (cubeFacePlaq c₀ 3))⁻¹]
      rw [hinv]
      change U (x, r) * (z_3⁻¹ * (w_f (cubeFacePlaq c₀ 3))⁻¹) * (U (x, r))⁻¹ =
        z_3⁻¹ * (U (x, r) * (w_f (cubeFacePlaq c₀ 3))⁻¹ * (U (x, r))⁻¹)
      calc U (x, r) * (z_3⁻¹ * (w_f (cubeFacePlaq c₀ 3))⁻¹) * (U (x, r))⁻¹
          = (U (x, r) * z_3⁻¹) * (w_f (cubeFacePlaq c₀ 3))⁻¹ * (U (x, r))⁻¹ := by
              simp only [mul_assoc]
        _ = z_3⁻¹ * (U (x, r) * (w_f (cubeFacePlaq c₀ 3))⁻¹ * (U (x, r))⁻¹) := by
              rw [hc_comm (Subgroup.inv_mem _ hz3c) (U (x, r))]; simp only [mul_assoc]
    have hf4 : (plaquetteHolonomy4D U (cubeFacePlaq c₀ 4))⁻¹ = z_4⁻¹ * v4 := by
      rw [(hface_props 4).2.2, _root_.mul_inv_rev, hc_comm (Subgroup.inv_mem _ hz4c) v4]
    have hf5 : U (x, p) * (plaquetteHolonomy4D U (cubeFacePlaq c₀ 5))⁻¹ * (U (x, p))⁻¹ =
        z_5⁻¹ * v5 := by
      rw [(hface_props 5).2.2]
      have hinv : (z_5 * w_f (cubeFacePlaq c₀ 5))⁻¹ = z_5⁻¹ * (w_f (cubeFacePlaq c₀ 5))⁻¹ := by
        rw [_root_.mul_inv_rev, hc_comm (Subgroup.inv_mem _ hz5c) (w_f (cubeFacePlaq c₀ 5))⁻¹]
      rw [hinv]
      change U (x, p) * (z_5⁻¹ * (w_f (cubeFacePlaq c₀ 5))⁻¹) * (U (x, p))⁻¹ =
        z_5⁻¹ * (U (x, p) * (w_f (cubeFacePlaq c₀ 5))⁻¹ * (U (x, p))⁻¹)
      calc U (x, p) * (z_5⁻¹ * (w_f (cubeFacePlaq c₀ 5))⁻¹) * (U (x, p))⁻¹
          = (U (x, p) * z_5⁻¹) * (w_f (cubeFacePlaq c₀ 5))⁻¹ * (U (x, p))⁻¹ := by
              simp only [mul_assoc]
        _ = z_5⁻¹ * (U (x, p) * (w_f (cubeFacePlaq c₀ 5))⁻¹ * (U (x, p))⁻¹) := by
              rw [hc_comm (Subgroup.inv_mem _ hz5c) (U (x, p))]; simp only [mul_assoc]
    rw [hf0, hf1, hf2, hf3, hf4, hf5] at hbianchi
    have hpull := pull_six_central (z0 := z_0) (v0 := v0) (v1 := v1) (v2 := v2)
      (v3 := v3) (v4 := v4) (v5 := v5)
      (hc_comm hz1c) (hc_comm hz2c) (hc_comm (Subgroup.inv_mem _ hz3c))
      (hc_comm (Subgroup.inv_mem _ hz4c)) (hc_comm (Subgroup.inv_mem _ hz5c))
    rw [hpull] at hbianchi
    have hd2_add : cochainD2 π hcent z₀ c₀ =
        -(Additive.ofMul (z₀ (cubeFacePlaq c₀ 0)) +
          Additive.ofMul (z₀ (cubeFacePlaq c₀ 1)) +
          Additive.ofMul (z₀ (cubeFacePlaq c₀ 2)) -
          Additive.ofMul (z₀ (cubeFacePlaq c₀ 3)) -
          Additive.ofMul (z₀ (cubeFacePlaq c₀ 4)) -
          Additive.ofMul (z₀ (cubeFacePlaq c₀ 5))) := by
      unfold cochainD2 torusD2
      dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, cubeFacePlaq, c₀]
      abel
    have hd2_val : (Additive.toMul (cochainD2 π hcent z₀ c₀)).1 =
        v0 * v1 * v2 * v3 * v4 * v5 := by
      rw [hd2_add]
      have hto : (Additive.toMul
          (-(Additive.ofMul (z₀ (cubeFacePlaq c₀ 0)) +
            Additive.ofMul (z₀ (cubeFacePlaq c₀ 1)) +
            Additive.ofMul (z₀ (cubeFacePlaq c₀ 2)) -
            Additive.ofMul (z₀ (cubeFacePlaq c₀ 3)) -
            Additive.ofMul (z₀ (cubeFacePlaq c₀ 4)) -
            Additive.ofMul (z₀ (cubeFacePlaq c₀ 5))))).1 =
          (z_0 * z_1 * z_2 * z_3⁻¹ * z_4⁻¹ * z_5⁻¹)⁻¹ := by
        simp only [toMul_neg, toMul_sub, toMul_add, toMul_ofMul, div_eq_mul_inv,
          Subgroup.coe_mul, Subgroup.coe_inv]
        rfl
      rw [hto]
      exact inv_eq_of_mul_eq_one_right hbianchi
    have hv_V₆ : v0 * v1 * v2 * v3 * v4 * v5 ∈ V₆ :=
      hprod6 v0 (hface_props 0).1
        v1 (hV₁_conj (U (x, q)) (hface_props 1).1)
        v2 (hface_props 2).1
        v3 (hV₁_conj (U (x, r)) (hV₁_symm _ (hface_props 3).1))
        v4 (hV₁_symm _ (hface_props 4).1)
        v5 (hV₁_conj (U (x, p)) (hV₁_symm _ (hface_props 5).1))
    have hker_mem := (Additive.toMul (cochainD2 π hcent z₀ c₀)).2
    have hval1 : (Additive.toMul (cochainD2 π hcent z₀ c₀)).1 = 1 :=
      Set.mem_singleton_iff.mp (hV₆_ker ▸ ⟨hd2_val ▸ hv_V₆, hker_mem⟩)
    exact Additive.toMul.injective (Subtype.ext hval1)
  -- Any ω with cochainD2 ≠ 0 must deviate from z₀ on S
  let w_p : Plaquette4D N → π.ker → ℝ :=
    fun p z ↦ sheetWeight F_sc π α (z.1⁻¹ * plaquetteHolonomy4D U p)
  have hsub_filter : Finset.univ.filter (fun ω : Plaquette4D N → π.ker ↦ cochainD2 π hcent ω c ≠ 0)
      ⊆ Finset.univ.filter (fun ω : Plaquette4D N → π.ker ↦ ∃ p ∈ S, ω p ≠ z₀ p) := by
    intro ω hω
    rw [Finset.mem_filter] at hω ⊢
    refine ⟨Finset.mem_univ ω, ?_⟩
    by_contra hall
    push Not at hall
    have heq_c : cochainD2 π hcent ω c = cochainD2 π hcent z₀ c :=
      cochainD2_congr_faces π hcent fun i ↦ hall _ (hface_mem i)
    exact hω.2 (heq_c.trans hz₀_closed_c)
  have hw_off : ∀ p ∈ S, ∀ z : π.ker, z ≠ z₀ p →
      w_p p z ≤ Real.exp (-(α * (δ_Z / 2))) := by
    intro p hpS z hz_ne
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hpS
    have hfp := hface_props i
    let z_rel : π.ker := (z₀ (cubeFacePlaq c i))⁻¹ * z
    have hz_rel_ne : z_rel ≠ 1 := by
      intro h1
      have h1' : (z₀ (cubeFacePlaq c i))⁻¹ * z = 1 := h1
      exact hz_ne (inv_mul_eq_one.mp h1').symm
    have harg : z.1⁻¹ * plaquetteHolonomy4D U (cubeFacePlaq c i) =
        z_rel.1⁻¹ * w_f (cubeFacePlaq c i) := by
      rw [hfp.2.2]
      have hzr : z_rel.1 = (z₀ (cubeFacePlaq c i)).1⁻¹ * z.1 := rfl
      rw [hzr]
      simp only [_root_.mul_inv_rev, inv_inv, mul_assoc]
    dsimp only [w_p]
    rw [harg]
    exact hsupp hα (w_f (cubeFacePlaq c i)) hfp.2.1 z_rel hz_rel_ne
  have htele := telescopic_prod_sum_mismatch_le w_p
    (fun p z ↦ (hsw_pos α (z.1⁻¹ * plaquetteHolonomy4D U p)).1.le)
    (fun p ↦ hsw_pou α (plaquetteHolonomy4D U p))
    S z₀ (Real.exp_pos _).le hw_off
  have hsum_le :
      (∑ ω ∈ Finset.univ.filter (fun ω : Plaquette4D N → π.ker ↦ cochainD2 π hcent ω c ≠ 0),
        ∏ p : Plaquette4D N, w_p p (ω p)) ≤
      ∑ ω ∈ Finset.univ.filter (fun ω : Plaquette4D N → π.ker ↦ ∃ p ∈ S, ω p ≠ z₀ p),
        ∏ p : Plaquette4D N, w_p p (ω p) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub_filter fun ω _ _ ↦
      Finset.prod_nonneg fun p _ ↦ (hsw_pos α _).1.le
  have hS_r : (S.card : ℝ) ≤ 6 := by exact_mod_cast hS_card
  have hcard_nn : (0 : ℝ) ≤ (Fintype.card π.ker : ℝ) * Real.exp (-(α * (δ_Z / 2))) := by
    positivity
  calc (∑ ω ∈ Finset.univ.filter (fun ω : Plaquette4D N → π.ker ↦ cochainD2 π hcent ω c ≠ 0),
          ∏ p : Plaquette4D N, w_p p (ω p))
      ≤ (S.card : ℝ) * (Fintype.card π.ker : ℝ) * Real.exp (-(α * (δ_Z / 2))) :=
        hsum_le.trans htele
    _ = (S.card : ℝ) * ((Fintype.card π.ker : ℝ) * Real.exp (-(α * (δ_Z / 2)))) := by ring
    _ ≤ 6 * ((Fintype.card π.ker : ℝ) * Real.exp (-(α * (δ_Z / 2)))) :=
        mul_le_mul_of_nonneg_right hS_r hcard_nn
    _ = 6 * (Fintype.card π.ker : ℝ) * Real.exp (-(α * (δ_Z / 2))) := by ring

/-- **`QMTD2c` (`monopole_cochain_expect_peierls_suppression` — zero open hypotheses):**
    Non-perturbative Peierls suppression of `cochainD2 ≠ 0` `Z'`-monopole cochain weights under
    `ymExpect4D G_sc (L.carrier.wilsonPlaq ∘ π_G) β (cube4 (2 * n))` on every four-even torus
    (`1 ≤ β`, `0 ≤ α`):
    1. Single 3-cube bound
       `≤ 6 * (C_rate * β^(8 dim 𝔤) * exp(-β δ_lift) + |π.ker| * exp(-α δ_Z / 2))`;
    2. Global torus bound across all `4 * (2 * n)^4` 3-cubes `≤ 24 * (2 * n)^4 * (...)` (`→ 0` on
       every sub-exponential torus schedule at `α_m = (2 * δ_lift / δ_Z) * β_m`);
    3. Fixed-radius sub-box bound across any `S_cubes : Finset (Cube4D (cube4 (2 * n)))` with
       `S_cubes.card ≤ 4 * M^4`, tending to `0` unconditionally along `twoLoopBetaSchedule G L`. -/
theorem monopole_cochain_expect_peierls_suppression
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (π_G : G_sc →* G) (hπG_cont : Continuous π_G) (hπG_surj : Function.Surjective π_G)
    (π : G_sc →* carrierRange L) (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π)
    (hcent : π.ker ≤ Subgroup.center G_sc)
    (hcompat : ∀ u : G_sc, π u = carrierOnto L (π_G u))
    [Fintype π.ker] [DecidableEq (Additive π.ker)] :
    ∃ (δ_lift δ_Z C_rate : ℝ),
      0 < δ_lift ∧ 0 < δ_Z ∧ 0 < C_rate ∧
      (∀ {n : ℕ} [NeZero n] {β α : ℝ}, 1 ≤ β → 0 ≤ α →
        ∀ (c : Cube4D (cube4 (2 * n))),
          ymExpect4D G_sc (L.carrier.wilsonPlaq ∘ π_G) β (cube4 (2 * n))
            (fun U ↦ ∑ ω ∈ Finset.univ.filter
              (fun ω : Plaquette4D (cube4 (2 * n)) → π.ker ↦ cochainD2 π hcent ω c ≠ 0),
              ∏ p : Plaquette4D (cube4 (2 * n)),
                sheetWeight F_sc π α ((ω p).1⁻¹ * plaquetteHolonomy4D U p)) ≤
          6 * (C_rate * β ^ (8 * simpleLieDim L) * Real.exp (-(β * δ_lift)) +
            (Fintype.card π.ker : ℝ) * Real.exp (-(α * (δ_Z / 2))))) ∧
      (∀ {n : ℕ} [NeZero n] {β α : ℝ}, 1 ≤ β → 0 ≤ α →
        ymExpect4D G_sc (L.carrier.wilsonPlaq ∘ π_G) β (cube4 (2 * n))
          (fun U ↦ ∑ ω ∈ Finset.univ.filter
            (fun ω : Plaquette4D (cube4 (2 * n)) → π.ker ↦ cochainD2 π hcent ω ≠ 0),
            ∏ p : Plaquette4D (cube4 (2 * n)),
              sheetWeight F_sc π α ((ω p).1⁻¹ * plaquetteHolonomy4D U p)) ≤
        24 * ((2 * n : ℕ) : ℝ) ^ 4 *
          (C_rate * β ^ (8 * simpleLieDim L) * Real.exp (-(β * δ_lift)) +
            (Fintype.card π.ker : ℝ) * Real.exp (-(α * (δ_Z / 2))))) ∧
      (∀ {n M : ℕ} [NeZero n] {β α : ℝ}, 1 ≤ β → 0 ≤ α →
        ∀ (S_cubes : Finset (Cube4D (cube4 (2 * n)))),
          S_cubes.card ≤ 4 * M ^ 4 →
          ymExpect4D G_sc (L.carrier.wilsonPlaq ∘ π_G) β (cube4 (2 * n))
            (fun U ↦ ∑ ω ∈ Finset.univ.filter
              (fun ω : Plaquette4D (cube4 (2 * n)) → π.ker ↦ ∃ c ∈ S_cubes,
                cochainD2 π hcent ω c ≠ 0),
              ∏ p : Plaquette4D (cube4 (2 * n)),
                sheetWeight F_sc π α ((ω p).1⁻¹ * plaquetteHolonomy4D U p)) ≤
          24 * (M : ℝ) ^ 4 *
            (C_rate * β ^ (8 * simpleLieDim L) * Real.exp (-(β * δ_lift)) +
              (Fintype.card π.ker : ℝ) * Real.exp (-(α * (δ_Z / 2))))) ∧
      (∀ (M : ℕ) {β_cross : ℝ} (_hβc : 2 * oneLoopBetaSlope4D G L ≤ β_cross)
        {δβ : ℕ → ℝ} (_hδ_lo : ∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m),
        let β_seq := fun m : ℕ ↦ twoLoopBetaSchedule G L β_cross δβ m
        let α_seq := fun m : ℕ ↦ (2 * δ_lift / δ_Z) * β_seq m
        Tendsto
          (fun m : ℕ ↦
            24 * (M : ℝ) ^ 4 *
              (C_rate * (β_seq m) ^ (8 * simpleLieDim L) * Real.exp (-(β_seq m * δ_lift)) +
                (Fintype.card π.ker : ℝ) * Real.exp (-(α_seq m * (δ_Z / 2)))))
          atTop (𝓝 0)) := by
  obtain ⟨δ_lift, δ_Z, hδ_lift, hδ_Z, hcube⟩ :=
    cube_monopole_sheetWeight_sum_le L F_sc π hπ_cont hπ_surj hcent
  obtain ⟨C_rate, hC_rate, hpeierls⟩ := simple_lie_plaquette_largeField_evenBox L
  have hmat_cont : Continuous (matrixPlaq L ∘ π) := by
    have heq : matrixPlaq L = (carrierRangeGaugeCarrier L).wilsonPlaq :=
      (carrierRangeGaugeCarrier_wilsonPlaq_eq_matrixPlaq L).symm
    rw [heq]
    exact (carrierRangeGaugeCarrier L).continuous_wilsonPlaq.comp hπ_cont
  have htomb_1 := tomboulis_sheet_partition_of_unity_and_cochain_invariance
    F_sc π hcent (matrixPlaq L) hmat_cont (cube4 1)
  have hsw_pos := htomb_1.1
  have hsw_pou := htomb_1.2.1
  have hsw_cont : ∀ {N : Fin 4 → ℕ} (α : ℝ) (z : G_sc) (p : Plaquette4D N),
      Continuous (fun U : Link4D N → G_sc ↦
        sheetWeight F_sc π α (z * plaquetteHolonomy4D U p)) := by
    intro N α z p
    have hlaws := faithful_wilsonPlaq_laws F_sc
    have hp_cont : Continuous (fun U : Link4D N → G_sc ↦ plaquetteHolonomy4D U p) :=
      continuous_plaquetteHolonomy4D G_sc p
    unfold sheetWeight
    refine Continuous.div ?_ ?_ (fun U ↦ (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _)
      ⟨1, Finset.mem_univ 1⟩).ne')
    · exact Real.continuous_exp.comp
        (continuous_const.mul (hlaws.2.1.comp (continuous_const.mul hp_cont)))
    · exact continuous_finsetSum Finset.univ fun w _ ↦
        Real.continuous_exp.comp (continuous_const.mul
          (hlaws.2.1.comp (continuous_const.mul (continuous_const.mul hp_cont))))
  have hpull_cont : Continuous (L.carrier.wilsonPlaq ∘ π_G) :=
    L.carrier.continuous_wilsonPlaq.comp hπG_cont
  -- Helper proving the single-cube bound on cube4 (2 * n)
  have hsingle : ∀ {n : ℕ} [NeZero n] {β α : ℝ}, 1 ≤ β → 0 ≤ α →
      ∀ (c : Cube4D (cube4 (2 * n))),
        ymExpect4D G_sc (L.carrier.wilsonPlaq ∘ π_G) β (cube4 (2 * n))
          (fun U ↦ ∑ ω ∈ Finset.univ.filter
            (fun ω : Plaquette4D (cube4 (2 * n)) → π.ker ↦ cochainD2 π hcent ω c ≠ 0),
            ∏ p : Plaquette4D (cube4 (2 * n)),
              sheetWeight F_sc π α ((ω p).1⁻¹ * plaquetteHolonomy4D U p)) ≤
        6 * (C_rate * β ^ (8 * simpleLieDim L) * Real.exp (-(β * δ_lift)) +
          (Fintype.card π.ker : ℝ) * Real.exp (-(α * (δ_Z / 2)))) := by
    intro n _ β α hβ hα c
    let N := cube4 (2 * n)
    let F_c : (Link4D N → G_sc) → ℝ := fun U ↦
      ∑ ω ∈ Finset.univ.filter (fun ω : Plaquette4D N → π.ker ↦ cochainD2 π hcent ω c ≠ 0),
        ∏ p : Plaquette4D N, sheetWeight F_sc π α ((ω p).1⁻¹ * plaquetteHolonomy4D U p)
    have hFc_cont : Continuous F_c :=
      continuous_finsetSum _ fun ω _ ↦
        continuous_finsetProd _ fun p _ ↦ hsw_cont α (ω p).1⁻¹ p
    have hFc_le1 : ∀ U : Link4D N → G_sc, F_c U ≤ 1 := by
      intro U
      have htot : (∑ ω : Plaquette4D N → π.ker,
          ∏ p : Plaquette4D N, sheetWeight F_sc π α ((ω p).1⁻¹ * plaquetteHolonomy4D U p)) = 1 :=
        (Fintype.prod_sum (fun (p : Plaquette4D N) (z : π.ker) ↦
          sheetWeight F_sc π α (z.1⁻¹ * plaquetteHolonomy4D U p))).symm.trans
          (Finset.prod_eq_one fun p _ ↦ hsw_pou α (plaquetteHolonomy4D U p))
      calc F_c U ≤ ∑ ω : Plaquette4D N → π.ker,
            ∏ p : Plaquette4D N, sheetWeight F_sc π α ((ω p).1⁻¹ * plaquetteHolonomy4D U p) :=
            Finset.sum_le_univ_sum_of_nonneg fun ω ↦
              Finset.prod_nonneg fun p _ ↦ (hsw_pos α _).1.le
        _ = 1 := htot
    -- Smooth/measurable indicator upper bound on each face plaquette
    let badFace_G : Fin 6 → Set (Link4D N → G) := fun i ↦
      {V | δ_lift ≤ (L.repDim : ℝ) -
        L.carrier.wilsonPlaq (plaquetteHolonomy4D V (cubeFacePlaq c i))}
    have hmeas_G : ∀ i : Fin 6, MeasurableSet (badFace_G i) := fun i ↦
      (isClosed_le continuous_const (continuous_const.sub
        (L.carrier.continuous_wilsonPlaq.comp
          (continuous_plaquetteHolonomy4D G (cubeFacePlaq c i))))).measurableSet
    let mapLink : (Link4D N → G_sc) → (Link4D N → G) := fun U e ↦ π_G (U e)
    have hmap_cont : Continuous mapLink :=
      continuous_pi fun e ↦ hπG_cont.comp (continuous_apply e)
    have hlink_map := linkHaar4D_map_of_continuous_surjective π_G hπG_cont hπG_surj N
    have hZ_eq := (ymExpect4D_pullback_of_continuous_surjective
      π_G hπG_cont hπG_surj L.carrier.continuous_wilsonPlaq β N).1
    have hboltz_eq : ∀ U : Link4D N → G_sc,
        wilsonBoltzmann4D L.carrier.wilsonPlaq β (mapLink U) =
          wilsonBoltzmann4D (L.carrier.wilsonPlaq ∘ π_G) β U := by
      intro U
      unfold wilsonBoltzmann4D wilsonAction4D
      congr 2
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      unfold plaquetteHolonomy4D
      simp only [Function.comp_apply, mapLink, map_mul, map_inv]
    -- Pointwise bound: F_c U ≤ B_sheet + ∑ i : Fin 6, 1_{badFace_G i}(mapLink U)
    let B_sheet : ℝ := 6 * (Fintype.card π.ker : ℝ) * Real.exp (-(α * (δ_Z / 2)))
    have hpt_Fc : ∀ U : Link4D N → G_sc,
        F_c U ≤ B_sheet + ∑ i : Fin 6, (badFace_G i).indicator (fun _ ↦ (1 : ℝ)) (mapLink U) := by
      intro U
      by_cases hgood : ∀ i : Fin 6,
          (L.repDim : ℝ) - matrixPlaq L (π (plaquetteHolonomy4D U (cubeFacePlaq c i))) < δ_lift
      · have h1 := hcube U hα c hgood
        have hind_nn : 0 ≤ ∑ i : Fin 6, (badFace_G i).indicator (fun _ ↦ (1 : ℝ)) (mapLink U) :=
          Finset.sum_nonneg fun i _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
        linarith
      · push Not at hgood
        obtain ⟨i₀, hi₀⟩ := hgood
        have hmem_bad : mapLink U ∈ badFace_G i₀ := by
          change δ_lift ≤ (L.repDim : ℝ) -
            L.carrier.wilsonPlaq (plaquetteHolonomy4D (mapLink U) (cubeFacePlaq c i₀))
          have hhol : plaquetteHolonomy4D (mapLink U) (cubeFacePlaq c i₀) =
              π_G (plaquetteHolonomy4D U (cubeFacePlaq c i₀)) := by
            unfold plaquetteHolonomy4D
            simp only [mapLink, map_mul, map_inv]
          have hmat : matrixPlaq L (π (plaquetteHolonomy4D U (cubeFacePlaq c i₀))) =
              L.carrier.wilsonPlaq (π_G (plaquetteHolonomy4D U (cubeFacePlaq c i₀))) := by
            rw [hcompat]
            rfl
          rw [hhol, ← hmat]
          exact hi₀
        have hind_ge1 : 1 ≤ ∑ i : Fin 6, (badFace_G i).indicator (fun _ ↦ (1 : ℝ)) (mapLink U) := by
          have hs := Finset.single_le_sum
            (f := fun i : Fin 6 ↦ (badFace_G i).indicator (fun _ ↦ (1 : ℝ)) (mapLink U))
            (fun i _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
            (Finset.mem_univ i₀)
          simpa [Set.indicator_of_mem hmem_bad] using hs
        have hB_nn : 0 ≤ B_sheet := by dsimp [B_sheet]; positivity
        linarith [hFc_le1 U]
    -- Integrate against wilsonBoltzmann4D / wilsonPartition4D
    have hZ_pos : 0 < wilsonPartition4D G_sc (L.carrier.wilsonPlaq ∘ π_G) β N :=
      wilsonPartition4D_pos G_sc hpull_cont β N
    have hW_int : Integrable (wilsonBoltzmann4D (L.carrier.wilsonPlaq ∘ π_G) β)
        (linkHaar4D G_sc N) :=
      integrable_continuous_linkHaar4D G_sc (continuous_wilsonBoltzmann4D G_sc hpull_cont β)
    have hFc_int : Integrable
        (fun U ↦ wilsonBoltzmann4D (L.carrier.wilsonPlaq ∘ π_G) β U * F_c U)
        (linkHaar4D G_sc N) :=
      integrable_continuous_linkHaar4D G_sc
        ((continuous_wilsonBoltzmann4D G_sc hpull_cont β).mul hFc_cont)
    have hind_int : ∀ i : Fin 6, Integrable
        (fun U ↦ wilsonBoltzmann4D (L.carrier.wilsonPlaq ∘ π_G) β U *
          (badFace_G i).indicator (fun _ ↦ (1 : ℝ)) (mapLink U))
        (linkHaar4D G_sc N) := by
      intro i
      have heq_fn : (fun U ↦ wilsonBoltzmann4D (L.carrier.wilsonPlaq ∘ π_G) β U *
            (badFace_G i).indicator (fun _ ↦ (1 : ℝ)) (mapLink U)) =
          (mapLink ⁻¹' badFace_G i).indicator
            (wilsonBoltzmann4D (L.carrier.wilsonPlaq ∘ π_G) β) := by
        funext U
        by_cases hU : mapLink U ∈ badFace_G i
        · simp [hU]
        · simp [hU]
      rw [heq_fn]
      exact hW_int.indicator ((hmeas_G i).preimage hmap_cont.measurable)
    have hrhs_int : Integrable
        (fun U ↦ wilsonBoltzmann4D (L.carrier.wilsonPlaq ∘ π_G) β U * B_sheet +
          ∑ i : Fin 6, wilsonBoltzmann4D (L.carrier.wilsonPlaq ∘ π_G) β U *
            (badFace_G i).indicator (fun _ ↦ (1 : ℝ)) (mapLink U))
        (linkHaar4D G_sc N) :=
      (hW_int.mul_const B_sheet).add
        (integrable_finsetSum Finset.univ fun i _ ↦ hind_int i)
    have hint_le :
        (∫ U, wilsonBoltzmann4D (L.carrier.wilsonPlaq ∘ π_G) β U * F_c U ∂(linkHaar4D G_sc N)) ≤
        (∫ U, wilsonBoltzmann4D (L.carrier.wilsonPlaq ∘ π_G) β U * B_sheet ∂(linkHaar4D G_sc N)) +
          ∑ i : Fin 6, ∫ U, wilsonBoltzmann4D (L.carrier.wilsonPlaq ∘ π_G) β U *
            (badFace_G i).indicator (fun _ ↦ (1 : ℝ)) (mapLink U) ∂(linkHaar4D G_sc N) := by
      calc (∫ U, wilsonBoltzmann4D (L.carrier.wilsonPlaq ∘ π_G) β U * F_c U ∂(linkHaar4D G_sc N))
          ≤ ∫ U, (wilsonBoltzmann4D (L.carrier.wilsonPlaq ∘ π_G) β U * B_sheet +
              ∑ i : Fin 6, wilsonBoltzmann4D (L.carrier.wilsonPlaq ∘ π_G) β U *
                (badFace_G i).indicator (fun _ ↦ (1 : ℝ)) (mapLink U)) ∂(linkHaar4D G_sc N) := by
              refine integral_mono hFc_int hrhs_int fun U ↦ ?_
              have hW_nn := (wilsonBoltzmann4D_pos (L.carrier.wilsonPlaq ∘ π_G) β U).le
              calc wilsonBoltzmann4D (L.carrier.wilsonPlaq ∘ π_G) β U * F_c U
                  ≤ wilsonBoltzmann4D (L.carrier.wilsonPlaq ∘ π_G) β U *
                      (B_sheet + ∑ i : Fin 6, (badFace_G i).indicator (fun _ ↦ (1 : ℝ))
                        (mapLink U)) :=
                      mul_le_mul_of_nonneg_left (hpt_Fc U) hW_nn
                _ = wilsonBoltzmann4D (L.carrier.wilsonPlaq ∘ π_G) β U * B_sheet +
                      ∑ i : Fin 6, wilsonBoltzmann4D (L.carrier.wilsonPlaq ∘ π_G) β U *
                        (badFace_G i).indicator (fun _ ↦ (1 : ℝ)) (mapLink U) := by
                      rw [mul_add, Finset.mul_sum]
        _ = _ := by
              rw [integral_add (hW_int.mul_const B_sheet)
                (integrable_finsetSum Finset.univ fun i _ ↦ hind_int i),
                integral_finsetSum Finset.univ fun i _ ↦ hind_int i]
    -- Identify each face integral divided by wilsonPartition4D with wilsonProb4D on G
    have hprob_eq : ∀ i : Fin 6,
        (∫ U, wilsonBoltzmann4D (L.carrier.wilsonPlaq ∘ π_G) β U *
            (badFace_G i).indicator (fun _ ↦ (1 : ℝ)) (mapLink U) ∂(linkHaar4D G_sc N)) /
          wilsonPartition4D G_sc (L.carrier.wilsonPlaq ∘ π_G) β N =
        wilsonProb4D G L.carrier.wilsonPlaq β N (badFace_G i) := by
      intro i
      unfold wilsonProb4D
      rw [hZ_eq]
      congr 1
      have hWG_int : Integrable (wilsonBoltzmann4D L.carrier.wilsonPlaq β) (linkHaar4D G N) :=
        integrable_continuous_linkHaar4D G
          (continuous_wilsonBoltzmann4D G L.carrier.continuous_wilsonPlaq β)
      have hmeas_fn : AEStronglyMeasurable
          ((badFace_G i).indicator (wilsonBoltzmann4D L.carrier.wilsonPlaq β))
          (Measure.map mapLink (linkHaar4D G_sc N)) := by
        rw [hlink_map]
        exact (hWG_int.indicator (hmeas_G i)).aestronglyMeasurable
      symm
      rw [← hlink_map, MeasureTheory.integral_map hmap_cont.measurable.aemeasurable hmeas_fn]
      refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
      by_cases hU : mapLink U ∈ badFace_G i
      · simp [hU, hboltz_eq U]
      · simp [hU]
    have hconst_div :
        (∫ U, wilsonBoltzmann4D (L.carrier.wilsonPlaq ∘ π_G) β U * B_sheet ∂(linkHaar4D G_sc N)) /
          wilsonPartition4D G_sc (L.carrier.wilsonPlaq ∘ π_G) β N = B_sheet := by
      rw [integral_mul_const]
      change wilsonPartition4D G_sc (L.carrier.wilsonPlaq ∘ π_G) β N * B_sheet /
        wilsonPartition4D G_sc (L.carrier.wilsonPlaq ∘ π_G) β N = B_sheet
      exact mul_div_cancel_left₀ B_sheet hZ_pos.ne'
    have hdiv_le := div_le_div_of_nonneg_right hint_le hZ_pos.le
    rw [add_div, Finset.sum_div, hconst_div] at hdiv_le
    simp_rw [hprob_eq] at hdiv_le
    have hface_peierls : ∀ i : Fin 6,
        wilsonProb4D G L.carrier.wilsonPlaq β N (badFace_G i) ≤
          C_rate * β ^ (8 * simpleLieDim L) * Real.exp (-(β * δ_lift)) :=
      fun i ↦ hpeierls (fun _ ↦ n) (fun _ ↦ rfl) hβ (cubeFacePlaq c i) δ_lift
    have hsum_faces : (∑ i : Fin 6, wilsonProb4D G L.carrier.wilsonPlaq β N (badFace_G i)) ≤
        6 * (C_rate * β ^ (8 * simpleLieDim L) * Real.exp (-(β * δ_lift))) := by
      calc (∑ i : Fin 6, wilsonProb4D G L.carrier.wilsonPlaq β N (badFace_G i))
          ≤ ∑ _i : Fin 6, (C_rate * β ^ (8 * simpleLieDim L) * Real.exp (-(β * δ_lift))) :=
            Finset.sum_le_sum fun i _ ↦ hface_peierls i
        _ = 6 * (C_rate * β ^ (8 * simpleLieDim L) * Real.exp (-(β * δ_lift))) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            norm_num
    unfold ymExpect4D
    have htot := hdiv_le.trans (add_le_add_right hsum_faces B_sheet)
    dsimp only [B_sheet] at htot
    linarith
  -- Helper summing single-cube bounds over any S_cubes : Finset (Cube4D (cube4 (2 * n)))
  have hfinset_cubes : ∀ {n : ℕ} [NeZero n] {β α : ℝ}, 1 ≤ β → 0 ≤ α →
      ∀ (S_cubes : Finset (Cube4D (cube4 (2 * n)))),
        ymExpect4D G_sc (L.carrier.wilsonPlaq ∘ π_G) β (cube4 (2 * n))
          (fun U ↦ ∑ ω ∈ Finset.univ.filter
            (fun ω : Plaquette4D (cube4 (2 * n)) → π.ker ↦ ∃ c ∈ S_cubes,
              cochainD2 π hcent ω c ≠ 0),
            ∏ p : Plaquette4D (cube4 (2 * n)),
              sheetWeight F_sc π α ((ω p).1⁻¹ * plaquetteHolonomy4D U p)) ≤
        (S_cubes.card : ℝ) *
          (6 * (C_rate * β ^ (8 * simpleLieDim L) * Real.exp (-(β * δ_lift)) +
            (Fintype.card π.ker : ℝ) * Real.exp (-(α * (δ_Z / 2))))) := by
    intro n _ β α hβ hα S_cubes
    let F_sub : (Link4D (cube4 (2 * n)) → G_sc) → ℝ := fun U ↦
      ∑ ω ∈ Finset.univ.filter
          (fun ω : Plaquette4D (cube4 (2 * n)) → π.ker ↦ ∃ c ∈ S_cubes,
            cochainD2 π hcent ω c ≠ 0),
        ∏ p : Plaquette4D (cube4 (2 * n)),
          sheetWeight F_sc π α ((ω p).1⁻¹ * plaquetteHolonomy4D U p)
    let F_c : Cube4D (cube4 (2 * n)) → (Link4D (cube4 (2 * n)) → G_sc) → ℝ := fun c U ↦
      ∑ ω ∈ Finset.univ.filter
          (fun ω : Plaquette4D (cube4 (2 * n)) → π.ker ↦ cochainD2 π hcent ω c ≠ 0),
        ∏ p : Plaquette4D (cube4 (2 * n)),
          sheetWeight F_sc π α ((ω p).1⁻¹ * plaquetteHolonomy4D U p)
    have hFsub_cont : Continuous F_sub :=
      continuous_finsetSum _ fun ω _ ↦
        continuous_finsetProd _ fun p _ ↦ hsw_cont α (ω p).1⁻¹ p
    have hFc_cont : ∀ c : Cube4D (cube4 (2 * n)), Continuous (F_c c) := fun c ↦
      continuous_finsetSum _ fun ω _ ↦
        continuous_finsetProd _ fun p _ ↦ hsw_cont α (ω p).1⁻¹ p
    have hpt : ∀ U : Link4D (cube4 (2 * n)) → G_sc,
        F_sub U ≤ ∑ c ∈ S_cubes, F_c c U := by
      intro U
      have hprod_nn : ∀ ω : Plaquette4D (cube4 (2 * n)) → π.ker,
          0 ≤ ∏ p : Plaquette4D (cube4 (2 * n)),
            sheetWeight F_sc π α ((ω p).1⁻¹ * plaquetteHolonomy4D U p) :=
        fun ω ↦ Finset.prod_nonneg fun p _ ↦ (hsw_pos α _).1.le
      dsimp only [F_sub, F_c]
      rw [Finset.sum_filter]
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun ω _ ↦ ?_
      by_cases hex : ∃ c ∈ S_cubes, cochainD2 π hcent ω c ≠ 0
      · simp only [hex, ↓reduceIte]
        obtain ⟨c₀, hc₀S, hc₀_ne⟩ := hex
        have hs := Finset.single_le_sum
          (f := fun c ↦ if cochainD2 π hcent ω c ≠ 0 then
            ∏ p : Plaquette4D (cube4 (2 * n)),
              sheetWeight F_sc π α ((ω p).1⁻¹ * plaquetteHolonomy4D U p) else 0)
          (fun c _ ↦ by
            by_cases h : cochainD2 π hcent ω c ≠ 0 <;> simp [h, hprod_nn ω]) hc₀S
        simpa [hc₀_ne] using hs
      · simp only [hex, ↓reduceIte]
        exact Finset.sum_nonneg fun c _ ↦ by
          by_cases h : cochainD2 π hcent ω c ≠ 0 <;> simp [h, hprod_nn ω]
    have hZ_pos : 0 < wilsonPartition4D G_sc (L.carrier.wilsonPlaq ∘ π_G) β (cube4 (2 * n)) :=
      wilsonPartition4D_pos G_sc hpull_cont β (cube4 (2 * n))
    have hsub_int : Integrable
        (fun U ↦ wilsonBoltzmann4D (L.carrier.wilsonPlaq ∘ π_G) β U * F_sub U)
        (linkHaar4D G_sc (cube4 (2 * n))) :=
      integrable_continuous_linkHaar4D G_sc
        ((continuous_wilsonBoltzmann4D G_sc hpull_cont β).mul hFsub_cont)
    have hsum_int : ∀ c : Cube4D (cube4 (2 * n)), Integrable
        (fun U ↦ wilsonBoltzmann4D (L.carrier.wilsonPlaq ∘ π_G) β U * F_c c U)
        (linkHaar4D G_sc (cube4 (2 * n))) := fun c ↦
      integrable_continuous_linkHaar4D G_sc
        ((continuous_wilsonBoltzmann4D G_sc hpull_cont β).mul (hFc_cont c))
    have hexp_le : ymExpect4D G_sc (L.carrier.wilsonPlaq ∘ π_G) β (cube4 (2 * n)) F_sub ≤
        ∑ c ∈ S_cubes, ymExpect4D G_sc (L.carrier.wilsonPlaq ∘ π_G) β (cube4 (2 * n))
          (F_c c) := by
      unfold ymExpect4D
      rw [← Finset.sum_div, ← integral_finsetSum S_cubes fun c _ ↦ hsum_int c]
      refine div_le_div_of_nonneg_right ?_ hZ_pos.le
      refine integral_mono hsub_int (integrable_finsetSum S_cubes fun c _ ↦ hsum_int c)
        fun U ↦ ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hpt U)
        (wilsonBoltzmann4D_pos (L.carrier.wilsonPlaq ∘ π_G) β U).le
    calc ymExpect4D G_sc (L.carrier.wilsonPlaq ∘ π_G) β (cube4 (2 * n)) F_sub
        ≤ ∑ c ∈ S_cubes, ymExpect4D G_sc (L.carrier.wilsonPlaq ∘ π_G) β (cube4 (2 * n))
            (F_c c) := hexp_le
      _ ≤ ∑ _c ∈ S_cubes,
            (6 * (C_rate * β ^ (8 * simpleLieDim L) * Real.exp (-(β * δ_lift)) +
              (Fintype.card π.ker : ℝ) * Real.exp (-(α * (δ_Z / 2))))) :=
          Finset.sum_le_sum fun c _ ↦ hsingle hβ hα c
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  refine ⟨δ_lift, δ_Z, C_rate, hδ_lift, hδ_Z, hC_rate, hsingle, ?_, ?_, ?_⟩
  · -- Global torus bound across all 4 * (2 * n)^4 3-cubes
    intro n _ β α hβ hα
    have hfilt_eq : Finset.univ.filter
        (fun ω : Plaquette4D (cube4 (2 * n)) → π.ker ↦ cochainD2 π hcent ω ≠ 0) =
        Finset.univ.filter (fun ω : Plaquette4D (cube4 (2 * n)) → π.ker ↦
          ∃ c ∈ (Finset.univ : Finset (Cube4D (cube4 (2 * n)))),
            cochainD2 π hcent ω c ≠ 0) := by
      ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hne
        by_contra hall
        push Not at hall
        exact hne (funext hall)
      · rintro ⟨c, hc⟩ heq
        exact hc (congrFun heq c)
    rw [hfilt_eq]
    have hcard_cubeDir : Fintype.card CubeDir4D = 4 := by decide
    have hcard_site : Fintype.card (Site4D (cube4 (2 * n))) = (2 * n) ^ 4 := by
      unfold Site4D cube4
      simp [Fintype.card_pi, ZMod.card]
    have hcard_univ : (Finset.univ : Finset (Cube4D (cube4 (2 * n)))).card =
        4 * (2 * n) ^ 4 := by
      rw [Finset.card_univ]
      unfold Cube4D
      rw [Fintype.card_prod, hcard_site, hcard_cubeDir, mul_comm]
    have hb := hfinset_cubes (n := n) hβ hα
      (Finset.univ : Finset (Cube4D (cube4 (2 * n))))
    rw [hcard_univ] at hb
    push_cast at hb ⊢
    linarith
  · -- Sub-box bound across any S_cubes with S_cubes.card ≤ 4 * M^4
    intro n M _ β α hβ hα S_cubes hcard_le
    have hb := hfinset_cubes hβ hα S_cubes
    have hcard_r : (S_cubes.card : ℝ) ≤ 4 * (M : ℝ) ^ 4 := by exact_mod_cast hcard_le
    have hB_nn : 0 ≤ 6 * (C_rate * β ^ (8 * simpleLieDim L) * Real.exp (-(β * δ_lift)) +
        (Fintype.card π.ker : ℝ) * Real.exp (-(α * (δ_Z / 2)))) := by positivity
    have hm := mul_le_mul_of_nonneg_right hcard_r hB_nn
    linarith
  · -- Unconditional decay → 0 along twoLoopBetaSchedule G L β_cross δβ
    intro M β_cross hβc δβ hδ_lo β_seq α_seq
    have hβ_top : Tendsto β_seq atTop atTop :=
      (twoLoopBetaSchedule_pos_and_tendsto_atTop G L hβc hδ_lo).2.2
    have hscaled : Tendsto (fun m : ℕ ↦ β_seq m * δ_lift) atTop atTop :=
      hβ_top.atTop_mul_const hδ_lift
    have hpow_exp : Tendsto
        (fun u : ℝ ↦ u ^ (8 * simpleLieDim L) * Real.exp (-u)) atTop (𝓝 0) :=
      Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (8 * simpleLieDim L)
    let K₁ : ℝ := C_rate / δ_lift ^ (8 * simpleLieDim L)
    have ht1 : Tendsto
        (fun m : ℕ ↦ C_rate * (β_seq m) ^ (8 * simpleLieDim L) * Real.exp (-(β_seq m * δ_lift)))
        atTop (𝓝 0) := by
      have hm := (hpow_exp.comp hscaled).const_mul K₁
      rw [mul_zero] at hm
      refine hm.congr fun m ↦ ?_
      dsimp only [Function.comp_def, K₁]
      rw [mul_pow]
      have hne : δ_lift ^ (8 * simpleLieDim L) ≠ 0 := pow_ne_zero _ hδ_lift.ne'
      field_simp [hne]
    have ht2 : Tendsto
        (fun m : ℕ ↦ (Fintype.card π.ker : ℝ) * Real.exp (-(α_seq m * (δ_Z / 2))))
        atTop (𝓝 0) := by
      have hexp0 : Tendsto (fun m : ℕ ↦ Real.exp (-(β_seq m * δ_lift))) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp hscaled
      have hm := hexp0.const_mul (Fintype.card π.ker : ℝ)
      rw [mul_zero] at hm
      refine hm.congr fun m ↦ ?_
      congr 2
      dsimp only [α_seq]
      have hZ_ne : δ_Z ≠ 0 := hδ_Z.ne'
      field_simp [hZ_ne]
    have hsum := (ht1.add ht2).const_mul (24 * (M : ℝ) ^ 4)
    rwa [add_zero, mul_zero] at hsum

end TelescopicMonopoleSuppression

/-!
## Section 2 (`QMTD3`): Uniform Cohomology Fibers, `|Z'|^6` Antipodal Boundary-Twist Convex
Combination, & Twist-Sector Covariance Decoupling
-/

section AntipodalTwistConvexSumAndDecoupling

/-- Multiplicative `π_G.ker`-valued 2-cochain on `cube4 (2 * n)` representing the 6 flux periods
    `f : Plane4D → Additive π_G.ker` localized on the antipodal sheets `(p.1 a = n ∧ p.1 b = n)`
    at `antipodalSite4D n`. -/
def antipodalTwistCochain {G_sc G : Type*} [Group G_sc] [Group G]
    (n : ℕ) [NeZero n] (π_G : G_sc →* G) (hcent : π_G.ker ≤ Subgroup.center G_sc)
    (f : Plane4D → Additive π_G.ker) : Plaquette4D (cube4 (2 * n)) → π_G.ker :=
  have _ : Fact (π_G.ker ≤ Subgroup.center G_sc) := ⟨hcent⟩
  fun p ↦ Additive.toMul (shiftedFluxSheet (cube4 (2 * n)) (antipodalSite4D n) f p)

/-- Every `antipodalTwistCochain` is closed (`cochainD2 = 0`), equals `1` identically at `f = 0`,
    and equals `1` at every plaquette inside the origin sub-cube `(p.1 μ).val < n`. -/
theorem antipodalTwistCochain_closed_and_local_one
    {G_sc G : Type*} [Group G_sc] [Group G]
    (n : ℕ) [NeZero n] (π_G : G_sc →* G) (hcent : π_G.ker ≤ Subgroup.center G_sc)
    (f : Plane4D → Additive π_G.ker) :
    cochainD2 π_G hcent (antipodalTwistCochain n π_G hcent f) = 0 ∧
    (∀ p : Plaquette4D (cube4 (2 * n)), antipodalTwistCochain n π_G hcent 0 p = 1) ∧
    (∀ p : Plaquette4D (cube4 (2 * n)),
      (∀ μ : Fin 4, (p.1 μ).val < n) → antipodalTwistCochain n π_G hcent f p = 1) := by
  have _ : Fact (π_G.ker ≤ Subgroup.center G_sc) := ⟨hcent⟩
  refine ⟨?_, ?_, ?_⟩
  · exact torusD2_shiftedFluxSheet (antipodalSite4D n) f
  · intro p
    unfold antipodalTwistCochain
    dsimp only [shiftedFluxSheet, Pi.zero_apply]
    rw [ite_self]
    rfl
  · intro p hp
    change Additive.toMul (shiftedFluxSheet (cube4 (2 * n)) (antipodalSite4D n) f p) = 1
    rw [shiftedFluxSheet_antipodal_eq_zero_of_lt n f p hp]
    rfl

/-- Unnormalized integral of a continuous observable `Φ` in the antipodal boundary-twist sector
    `f : Plane4D → Additive π_G.ker` at stiffness `(β, α)`. -/
def antipodalTwistIntegral
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc] [Group G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (π_G : G_sc →* G) (hcent : π_G.ker ≤ Subgroup.center G_sc) [Fintype π_G.ker]
    (s : G → ℝ) (β α : ℝ) (n : ℕ) [NeZero n]
    (f : Plane4D → Additive π_G.ker)
    (Φ : (Link4D (cube4 (2 * n)) → G_sc) → ℝ) : ℝ :=
  ∫ U : Link4D (cube4 (2 * n)) → G_sc,
    wilsonBoltzmann4D (s ∘ π_G) β U *
      (∏ p : Plaquette4D (cube4 (2 * n)),
        sheetWeight F_sc π_G α
          ((antipodalTwistCochain n π_G hcent f p).1⁻¹ * plaquetteHolonomy4D U p)) *
      Φ U ∂(linkHaar4D G_sc (cube4 (2 * n)))

/-- Normalized probability weight of the antipodal boundary-twist sector `f` within the
    monopole-free (`cochainD2 = 0`) ensemble on `cube4 (2 * n)`. -/
def antipodalTwistProb
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc] [Group G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (π_G : G_sc →* G) (hcent : π_G.ker ≤ Subgroup.center G_sc) [Fintype π_G.ker]
    (s : G → ℝ) (β α : ℝ) (n : ℕ) [NeZero n]
    (f : Plane4D → Additive π_G.ker) : ℝ :=
  antipodalTwistIntegral F_sc π_G hcent s β α n f (fun _ ↦ 1) /
    ∑ g : Plane4D → Additive π_G.ker,
      antipodalTwistIntegral F_sc π_G hcent s β α n g (fun _ ↦ 1)

/-- Conditional expectation of `Φ` in the antipodal boundary-twist sector `f` on `cube4 (2 * n)`. -/
def antipodalTwistExpect
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc] [Group G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (π_G : G_sc →* G) (hcent : π_G.ker ≤ Subgroup.center G_sc) [Fintype π_G.ker]
    (s : G → ℝ) (β α : ℝ) (n : ℕ) [NeZero n]
    (f : Plane4D → Additive π_G.ker)
    (Φ : (Link4D (cube4 (2 * n)) → G_sc) → ℝ) : ℝ :=
  antipodalTwistIntegral F_sc π_G hcent s β α n f Φ /
    antipodalTwistIntegral F_sc π_G hcent s β α n f (fun _ ↦ 1)

/-- **`QMTD3a` (`closed_cochain_sum_eq_card_im_mul_antipodal_flux_sum` — zero open hypotheses):**
    Every monopole-free (`cochainD2 = 0`) 2-cochain on `cube4 (2 * n)` decomposes uniquely into
    a `1`-coboundary `b ∈ (torusD1 ...).range` plus `antipodalTwistCochain n π_G hcent f`, and
    `1`-coboundary Haar invariance (`CQL6b`) collapses the closed-cochain sum of `linkHaar4D`
    integrals of any continuous `π_G.ker`-blind `Φ` to the uniform coset cardinality times the
    sum over the `Fintype.card π_G.ker ^ 6` antipodal boundary-twist sectors `f`. -/
theorem closed_cochain_sum_eq_card_im_mul_antipodal_flux_sum
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (π_G : G_sc →* G) (hcent : π_G.ker ≤ Subgroup.center G_sc)
    [Fintype π_G.ker] [DecidableEq (Additive π_G.ker)]
    (s : G → ℝ) (hs_cont : Continuous (s ∘ π_G))
    (β α : ℝ) (n : ℕ) [NeZero n] :
    ∃ card_B1 : ℕ, 0 < card_B1 ∧
      Fintype.card (Plane4D → Additive π_G.ker) = Fintype.card π_G.ker ^ 6 ∧
      ∀ {Φ : (Link4D (cube4 (2 * n)) → G_sc) → ℝ},
        Continuous Φ →
        (∀ (η : Link4D (cube4 (2 * n)) → π_G.ker) (U : Link4D (cube4 (2 * n)) → G_sc),
          Φ (fun e ↦ (η e).1 * U e) = Φ U) →
        (∑ ω ∈ Finset.univ.filter
            (fun ω : Plaquette4D (cube4 (2 * n)) → π_G.ker ↦ cochainD2 π_G hcent ω = 0),
          ∫ U : Link4D (cube4 (2 * n)) → G_sc,
            wilsonBoltzmann4D (s ∘ π_G) β U *
              (∏ p : Plaquette4D (cube4 (2 * n)),
                sheetWeight F_sc π_G α ((ω p).1⁻¹ * plaquetteHolonomy4D U p)) *
              Φ U ∂(linkHaar4D G_sc (cube4 (2 * n)))) =
        (card_B1 : ℝ) *
          ∑ f : Plane4D → Additive π_G.ker,
            antipodalTwistIntegral F_sc π_G hcent s β α n f Φ := by
  classical
  have _ : Fact (π_G.ker ≤ Subgroup.center G_sc) := ⟨hcent⟩
  let N := cube4 (2 * n)
  let B1 : Type _ := Set.range (torusD1 N (Additive π_G.ker))
  have hB1_pos : 0 < Fintype.card B1 := Fintype.card_pos_iff.mpr ⟨⟨0, 0, map_zero _⟩⟩
  have hcard_pl : Fintype.card Plane4D = 6 := by decide
  have hcard_Z : Fintype.card (Additive π_G.ker) = Fintype.card π_G.ker :=
    Fintype.card_congr Additive.toMul
  have hcard_f : Fintype.card (Plane4D → Additive π_G.ker) = Fintype.card π_G.ker ^ 6 := by
    rw [Fintype.card_fun, hcard_pl, hcard_Z]
  -- Exact bijection between B1 × (Plane4D → Additive π_G.ker) and Closed
  let Closed := {ω : Plaquette4D N → π_G.ker // cochainD2 π_G hcent ω = 0}
  let toClosed : B1 × (Plane4D → Additive π_G.ker) → Closed := fun bf ↦
    ⟨fun p ↦ Additive.toMul (bf.1.1 p + shiftedFluxSheet N (antipodalSite4D n) bf.2 p), by
      obtain ⟨η, hη⟩ := bf.1.2
      change torusD2 N (Additive π_G.ker)
        (fun p ↦ Additive.ofMul (Additive.toMul
          (bf.1.1 p + shiftedFluxSheet N (antipodalSite4D n) bf.2 p))) = 0
      have hid : (fun p : Plaquette4D N ↦
          Additive.ofMul (Additive.toMul
            (bf.1.1 p + shiftedFluxSheet N (antipodalSite4D n) bf.2 p))) =
          bf.1.1 + shiftedFluxSheet N (antipodalSite4D n) bf.2 := rfl
      rw [hid, map_add, ← hη, torusD2_comp_torusD1, torusD2_shiftedFluxSheet, add_zero]⟩
  let fromClosed : Closed → B1 × (Plane4D → Additive π_G.ker) := fun ω ↦
    let α_c : Plaquette4D N → Additive π_G.ker := fun p ↦ Additive.ofMul (ω.1 p)
    let f_ω : Plane4D → Additive π_G.ker :=
      fun pl ↦ torusFluxPeriod N (Additive π_G.ker) pl α_c
    ⟨⟨α_c - shiftedFluxSheet N (antipodalSite4D n) f_ω, by
      have hcl : torusD2 N (Additive π_G.ker) α_c = 0 := ω.2
      obtain ⟨η, hη⟩ := torus4D_closed_eq_torusD1_add_shiftedFluxSheet (antipodalSite4D n) α_c hcl
      refine ⟨η, ?_⟩
      rw [hη]
      abel⟩, f_ω⟩
  have hleft_inv : Function.LeftInverse fromClosed toClosed := by
    rintro ⟨⟨b, ⟨η, rfl⟩⟩, f⟩
    have hf_eq : (fun pl ↦ torusFluxPeriod N (Additive π_G.ker) pl
        (torusD1 N (Additive π_G.ker) η + shiftedFluxSheet N (antipodalSite4D n) f)) = f := by
      funext pl
      rw [map_add, torusFluxPeriod_torusD1, zero_add, torusFluxPeriod_shiftedFluxSheet]
    ext1
    · apply Subtype.ext
      dsimp only [fromClosed, toClosed]
      change (torusD1 N (Additive π_G.ker) η + shiftedFluxSheet N (antipodalSite4D n) f) -
        shiftedFluxSheet N (antipodalSite4D n)
          (fun pl ↦ torusFluxPeriod N (Additive π_G.ker) pl
            (torusD1 N (Additive π_G.ker) η + shiftedFluxSheet N (antipodalSite4D n) f)) =
        torusD1 N (Additive π_G.ker) η
      rw [hf_eq]
      abel
    · exact hf_eq
  have hright_inv : Function.RightInverse fromClosed toClosed := by
    rintro ⟨ω, hω⟩
    apply Subtype.ext
    funext p
    dsimp only [toClosed, fromClosed]
    have hsum : ((fun q ↦ Additive.ofMul (ω q)) -
        shiftedFluxSheet N (antipodalSite4D n)
          (fun pl ↦ torusFluxPeriod N (Additive π_G.ker) pl (fun q ↦ Additive.ofMul (ω q)))) p +
        shiftedFluxSheet N (antipodalSite4D n)
          (fun pl ↦ torusFluxPeriod N (Additive π_G.ker) pl (fun q ↦ Additive.ofMul (ω q))) p =
        Additive.ofMul (ω p) := by
      simp only [Pi.sub_apply, sub_add_cancel]
    rw [hsum, toMul_ofMul]
  let equivClosed : (B1 × (Plane4D → Additive π_G.ker)) ≃ Closed :=
    ⟨toClosed, fromClosed, hleft_inv, hright_inv⟩
  have htomb := tomboulis_sheet_partition_of_unity_and_cochain_invariance
    F_sc π_G hcent s hs_cont N
  have hcochain_inv := htomb.2.2.2.2
  refine ⟨Fintype.card B1, hB1_pos, hcard_f, fun {Φ} hΦ_cont hΦ_inv ↦ ?_⟩
  -- Check that 1-coboundary shifts leave the integral invariant
  have hinv_bf : ∀ (b : B1) (f : Plane4D → Additive π_G.ker),
      (∫ U : Link4D N → G_sc,
        wilsonBoltzmann4D (s ∘ π_G) β U *
          (∏ p : Plaquette4D N,
            sheetWeight F_sc π_G α (((toClosed (b, f)).1 p).1⁻¹ * plaquetteHolonomy4D U p)) *
          Φ U ∂(linkHaar4D G_sc N)) =
      antipodalTwistIntegral F_sc π_G hcent s β α n f Φ := by
    rintro ⟨b, ⟨η, rfl⟩⟩ f
    let η_mul : Link4D N → π_G.ker := fun e ↦ Additive.toMul (η e)
    have hhol_d1 : ∀ p : Plaquette4D N,
        plaquetteHolonomy4D (fun e ↦ (η_mul e).1) p =
          (Additive.toMul (torusD1 N (Additive π_G.ker) η p)).1 := by
      intro ⟨x, ⟨⟨a, b_ax⟩, hab⟩⟩
      let u1 : π_G.ker := Additive.toMul (η (x, a))
      let u2 : π_G.ker := Additive.toMul (η (shiftSite4D x a, b_ax))
      let u3 : π_G.ker := Additive.toMul (η (shiftSite4D x b_ax, a))
      let u4 : π_G.ker := Additive.toMul (η (x, b_ax))
      have heq_ker : u1 * u2 * u3⁻¹ * u4⁻¹ = u2 * u4⁻¹ * (u3 * u1⁻¹)⁻¹ := by
        calc u1 * u2 * u3⁻¹ * u4⁻¹
            = u2 * u1 * (u3⁻¹ * u4⁻¹) := by rw [mul_comm u1 u2, mul_assoc]
          _ = u2 * u1 * (u4⁻¹ * u3⁻¹) := by rw [mul_comm u3⁻¹ u4⁻¹]
          _ = u2 * (u1 * u4⁻¹) * u3⁻¹ := by group
          _ = u2 * (u4⁻¹ * u1) * u3⁻¹ := by rw [mul_comm u1 u4⁻¹]
          _ = u2 * u4⁻¹ * (u3 * u1⁻¹)⁻¹ := by group
      have hrhs : Additive.toMul (torusD1 N (Additive π_G.ker) η ⟨x, ⟨⟨a, b_ax⟩, hab⟩⟩) =
          u2 * u4⁻¹ * (u3 * u1⁻¹)⁻¹ := by
        change Additive.toMul ((η (shiftSite4D x a, b_ax) - η (x, b_ax)) -
          (η (shiftSite4D x b_ax, a) - η (x, a))) = u2 * u4⁻¹ * (u3 * u1⁻¹)⁻¹
        rw [toMul_sub, toMul_sub, toMul_sub, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
      have hlhs : plaquetteHolonomy4D (fun e ↦ (η_mul e).1) ⟨x, ⟨⟨a, b_ax⟩, hab⟩⟩ =
          (u1 * u2 * u3⁻¹ * u4⁻¹).1 := by
        simp only [plaquetteHolonomy4D, η_mul, u1, u2, u3, u4, Subgroup.coe_mul, Subgroup.coe_inv]
      rw [hlhs, hrhs, heq_ker]
    have heq_inv := hcochain_inv β α (antipodalTwistCochain n π_G hcent f) η_mul
      hΦ_cont (hΦ_inv η_mul)
    unfold antipodalTwistIntegral
    rw [heq_inv]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    dsimp only
    congr 2
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    congr 1
    rw [hhol_d1 p]
    have hto_eq : ((toClosed (⟨torusD1 N (Additive π_G.ker) η, ⟨η, rfl⟩⟩, f)).1 p).1 =
        (Additive.toMul (torusD1 N (Additive π_G.ker) η p)).1 *
          (antipodalTwistCochain n π_G hcent f p).1 := by
      change (Additive.toMul (torusD1 N (Additive π_G.ker) η p +
          shiftedFluxSheet N (antipodalSite4D n) f p)).1 =
        (Additive.toMul (torusD1 N (Additive π_G.ker) η p)).1 *
          (Additive.toMul (shiftedFluxSheet N (antipodalSite4D n) f p)).1
      rw [toMul_add, Subgroup.coe_mul]
    rw [hto_eq]
    have hc : (Additive.toMul (torusD1 N (Additive π_G.ker) η p)).1⁻¹ *
        (antipodalTwistCochain n π_G hcent f p).1⁻¹ =
        ((Additive.toMul (torusD1 N (Additive π_G.ker) η p)).1 *
          (antipodalTwistCochain n π_G hcent f p).1)⁻¹ := by
      have hkc : Additive.toMul (torusD1 N (Additive π_G.ker) η p) *
            antipodalTwistCochain n π_G hcent f p =
          antipodalTwistCochain n π_G hcent f p *
            Additive.toMul (torusD1 N (Additive π_G.ker) η p) :=
        mul_comm _ _
      have hv := congrArg Subtype.val hkc
      simp only [Subgroup.coe_mul] at hv
      rw [hv, _root_.mul_inv_rev]
    rw [hc]
  -- Reindex the filtered sum over Closed via equivClosed
  let g_int : (Plaquette4D N → π_G.ker) → ℝ := fun ω ↦
    ∫ U : Link4D N → G_sc,
      wilsonBoltzmann4D (s ∘ π_G) β U *
        (∏ p : Plaquette4D N, sheetWeight F_sc π_G α ((ω p).1⁻¹ * plaquetteHolonomy4D U p)) *
        Φ U ∂(linkHaar4D G_sc N)
  have hsum_sub : (∑ ω ∈ Finset.univ.filter
        (fun ω : Plaquette4D N → π_G.ker ↦ cochainD2 π_G hcent ω = 0), g_int ω) =
      ∑ ω : Closed, g_int ω.1 :=
    Finset.sum_subtype _ (fun _ ↦ by simp) g_int
  rw [hsum_sub, ← Equiv.sum_comp equivClosed (fun ω ↦ g_int ω.1), Fintype.sum_prod_type]
  simp_rw [equivClosed, Equiv.coe_fn_mk, g_int, hinv_bf]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **`QMTD3b` (`monopoleFree_expect_eq_antipodal_twist_convex_sum` — zero open hypotheses):**
    Cancels the uniform `1`-coboundary fiber factor `card_B1 > 0` in numerator and denominator so
    that the monopole-free (`cochainD2 = 0`) conditional expectation equals the exact convex
    combination `∑ f, antipodalTwistProb ... f * antipodalTwistExpect ... f Φ` with strictly
    positive sector probabilities `0 < antipodalTwistProb ... f` summing to `1`. -/
theorem monopoleFree_expect_eq_antipodal_twist_convex_sum
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (π_G : G_sc →* G) (hcent : π_G.ker ≤ Subgroup.center G_sc)
    [Fintype π_G.ker] [DecidableEq (Additive π_G.ker)]
    (s : G → ℝ) (hs_cont : Continuous (s ∘ π_G))
    (β α : ℝ) (n : ℕ) [NeZero n] :
    (∀ f : Plane4D → Additive π_G.ker,
      0 < antipodalTwistIntegral F_sc π_G hcent s β α n f (fun _ ↦ 1)) ∧
    (∀ f : Plane4D → Additive π_G.ker,
      0 < antipodalTwistProb F_sc π_G hcent s β α n f) ∧
    (∑ f : Plane4D → Additive π_G.ker,
      antipodalTwistProb F_sc π_G hcent s β α n f = 1) ∧
    (∀ {Φ : (Link4D (cube4 (2 * n)) → G_sc) → ℝ},
      Continuous Φ →
      (∀ (η : Link4D (cube4 (2 * n)) → π_G.ker) (U : Link4D (cube4 (2 * n)) → G_sc),
        Φ (fun e ↦ (η e).1 * U e) = Φ U) →
      (∑ ω ∈ Finset.univ.filter
          (fun ω : Plaquette4D (cube4 (2 * n)) → π_G.ker ↦ cochainD2 π_G hcent ω = 0),
        ∫ U : Link4D (cube4 (2 * n)) → G_sc,
          wilsonBoltzmann4D (s ∘ π_G) β U *
            (∏ p : Plaquette4D (cube4 (2 * n)),
              sheetWeight F_sc π_G α ((ω p).1⁻¹ * plaquetteHolonomy4D U p)) *
            Φ U ∂(linkHaar4D G_sc (cube4 (2 * n)))) /
      (∑ ω ∈ Finset.univ.filter
          (fun ω : Plaquette4D (cube4 (2 * n)) → π_G.ker ↦ cochainD2 π_G hcent ω = 0),
        ∫ U : Link4D (cube4 (2 * n)) → G_sc,
          wilsonBoltzmann4D (s ∘ π_G) β U *
            (∏ p : Plaquette4D (cube4 (2 * n)),
              sheetWeight F_sc π_G α ((ω p).1⁻¹ * plaquetteHolonomy4D U p)) *
            1 ∂(linkHaar4D G_sc (cube4 (2 * n)))) =
      ∑ f : Plane4D → Additive π_G.ker,
        antipodalTwistProb F_sc π_G hcent s β α n f *
          antipodalTwistExpect F_sc π_G hcent s β α n f Φ) := by
  have : ∀ μ : Fin 4, NeZero (cube4 (2 * n) μ) :=
    fun _ ↦ ⟨Nat.mul_ne_zero (by norm_num) (NeZero.ne n)⟩
  set N := cube4 (2 * n)
  have htomb := tomboulis_sheet_partition_of_unity_and_cochain_invariance
    F_sc π_G hcent s hs_cont N
  have hsw_pos := htomb.1
  have hsw_cont : ∀ (z : G_sc) (p : Plaquette4D N),
      Continuous (fun U : Link4D N → G_sc ↦
        sheetWeight F_sc π_G α (z * plaquetteHolonomy4D U p)) := by
    intro z p
    have hlaws := faithful_wilsonPlaq_laws F_sc
    have hp_cont : Continuous (fun U : Link4D N → G_sc ↦ plaquetteHolonomy4D U p) :=
      continuous_plaquetteHolonomy4D G_sc p
    unfold sheetWeight
    refine Continuous.div ?_ ?_ (fun U ↦ (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _)
      ⟨1, Finset.mem_univ 1⟩).ne')
    · exact Real.continuous_exp.comp
        (continuous_const.mul (hlaws.2.1.comp (continuous_const.mul hp_cont)))
    · exact continuous_finsetSum Finset.univ fun w _ ↦
        Real.continuous_exp.comp (continuous_const.mul
          (hlaws.2.1.comp (continuous_const.mul (continuous_const.mul hp_cont))))
  -- Strict positivity of antipodalTwistIntegral ... (fun _ ↦ 1) on compact Link4D N → G_sc
  have hint1_pos : ∀ f : Plane4D → Additive π_G.ker,
      0 < antipodalTwistIntegral F_sc π_G hcent s β α n f (fun _ ↦ 1) := by
    intro f
    let g_f : (Link4D N → G_sc) → ℝ := fun U ↦
      wilsonBoltzmann4D (s ∘ π_G) β U *
        (∏ p : Plaquette4D N,
          sheetWeight F_sc π_G α
            ((antipodalTwistCochain n π_G hcent f p).1⁻¹ * plaquetteHolonomy4D U p)) * 1
    have hg_cont : Continuous g_f :=
      ((continuous_wilsonBoltzmann4D G_sc hs_cont β).mul
        (continuous_finsetProd _ fun p _ ↦
          hsw_cont (antipodalTwistCochain n π_G hcent f p).1⁻¹ p)).mul continuous_const
    have hg_pos : ∀ U : Link4D N → G_sc, 0 < g_f U := fun U ↦
      mul_pos (mul_pos (wilsonBoltzmann4D_pos (s ∘ π_G) β U)
        (Finset.prod_pos fun p _ ↦ (hsw_pos α _).1)) one_pos
    obtain ⟨U₀, _, hU₀_min⟩ :=
      isCompact_univ.exists_isMinOn ⟨1, Set.mem_univ 1⟩ hg_cont.continuousOn
    have hprob : IsProbabilityMeasure (linkHaar4D G_sc N) :=
      Aperanton.LatticeGaugeModel4D.linkHaar4D_isProbabilityMeasure G_sc N
    have hle : ∫ _U : Link4D N → G_sc, g_f U₀ ∂(linkHaar4D G_sc N) ≤
        ∫ U : Link4D N → G_sc, g_f U ∂(linkHaar4D G_sc N) :=
      integral_mono (integrable_const _) (integrable_continuous_linkHaar4D G_sc hg_cont)
        fun U ↦ isMinOn_iff.mp hU₀_min U (Set.mem_univ U)
    rw [integral_const, probReal_univ, one_smul] at hle
    exact lt_of_lt_of_le (hg_pos U₀) hle
  have hden_pos : 0 < ∑ g : Plane4D → Additive π_G.ker,
      antipodalTwistIntegral F_sc π_G hcent s β α n g (fun _ ↦ 1) :=
    Finset.sum_pos (fun g _ ↦ hint1_pos g) ⟨0, Finset.mem_univ 0⟩
  have hprob_pos : ∀ f : Plane4D → Additive π_G.ker,
      0 < antipodalTwistProb F_sc π_G hcent s β α n f :=
    fun f ↦ div_pos (hint1_pos f) hden_pos
  have hprob_sum : (∑ f : Plane4D → Additive π_G.ker,
      antipodalTwistProb F_sc π_G hcent s β α n f) = 1 := by
    unfold antipodalTwistProb
    rw [← Finset.sum_div]
    exact div_self hden_pos.ne'
  obtain ⟨card_B1, hB1_pos, _, hfib⟩ :=
    closed_cochain_sum_eq_card_im_mul_antipodal_flux_sum F_sc π_G hcent s hs_cont β α n
  refine ⟨hint1_pos, hprob_pos, hprob_sum, fun {Φ} hΦ_cont hΦ_inv ↦ ?_⟩
  rw [hfib hΦ_cont hΦ_inv, hfib continuous_const (fun _ _ ↦ rfl)]
  have hB1_ne : (card_B1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB1_pos.ne'
  rw [mul_div_mul_left _ _ hB1_ne]
  have hterm_eq : ∀ f : Plane4D → Additive π_G.ker,
      antipodalTwistProb F_sc π_G hcent s β α n f *
        antipodalTwistExpect F_sc π_G hcent s β α n f Φ =
      antipodalTwistIntegral F_sc π_G hcent s β α n f Φ /
        ∑ g : Plane4D → Additive π_G.ker,
          antipodalTwistIntegral F_sc π_G hcent s β α n g (fun _ ↦ 1) := by
    intro f
    unfold antipodalTwistProb antipodalTwistExpect
    have hz_ne := (hint1_pos f).ne'
    field_simp [hz_ne, hden_pos.ne']
  simp_rw [hterm_eq]
  rw [Finset.sum_div]

/-- **`QMTD3b-cor` (`ymExpect4D_quotient_sub_untwistedSheet_le` — zero open hypotheses):**
    Bounds `|ymExpect4D G s β (cube4 (2 * n)) Φ_G - antipodalTwistExpect ... 0 (Φ_G ∘ mapLink)|`
    for ANY bounded continuous observable `|Φ_G V| ≤ B_Φ` unconditionally across ALL monopole
    cochain fractions in `[0, 1)` (with zero `p_mono < 1 / 2` side condition). -/
theorem ymExpect4D_quotient_sub_untwistedSheet_le
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (π_G : G_sc →* G) (hπG_cont : Continuous π_G) (hπG_surj : Function.Surjective π_G)
    (hcent : π_G.ker ≤ Subgroup.center G_sc)
    [Fintype π_G.ker] [DecidableEq (Additive π_G.ker)]
    {s : G → ℝ} (hs_cont : Continuous s)
    (β α : ℝ) (n : ℕ) [NeZero n]
    {Φ_G : (Link4D (cube4 (2 * n)) → G) → ℝ} (hΦ_cont : Continuous Φ_G)
    {B_Φ : ℝ} (hΦ_bdd : ∀ V : Link4D (cube4 (2 * n)) → G, |Φ_G V| ≤ B_Φ) :
    let Φ_pull : (Link4D (cube4 (2 * n)) → G_sc) → ℝ := fun U ↦ Φ_G (fun e ↦ π_G (U e))
    let p_mono : ℝ := ymExpect4D G_sc (s ∘ π_G) β (cube4 (2 * n))
      (fun U ↦ ∑ ω ∈ Finset.univ.filter
        (fun ω : Plaquette4D (cube4 (2 * n)) → π_G.ker ↦ cochainD2 π_G hcent ω ≠ 0),
        ∏ p : Plaquette4D (cube4 (2 * n)),
          sheetWeight F_sc π_G α ((ω p).1⁻¹ * plaquetteHolonomy4D U p))
    |ymExpect4D G s β (cube4 (2 * n)) Φ_G -
        antipodalTwistExpect F_sc π_G hcent s β α n 0 Φ_pull| ≤
      2 * B_Φ * p_mono +
        ∑ f : Plane4D → Additive π_G.ker,
          antipodalTwistProb F_sc π_G hcent s β α n f *
            |antipodalTwistExpect F_sc π_G hcent s β α n f Φ_pull -
              antipodalTwistExpect F_sc π_G hcent s β α n 0 Φ_pull| := by
  classical
  intro Φ_pull p_mono
  have _ : Fact (π_G.ker ≤ Subgroup.center G_sc) := ⟨hcent⟩
  let N := cube4 (2 * n)
  have hB_nn : 0 ≤ B_Φ := (abs_nonneg _).trans (hΦ_bdd 1)
  have hpull_cont : Continuous (s ∘ π_G) := hs_cont.comp hπG_cont
  have hmap_cont : Continuous (fun (U : Link4D N → G_sc) (e : Link4D N) ↦ π_G (U e)) :=
    continuous_pi fun e ↦ hπG_cont.comp (continuous_apply e)
  have hΦp_cont : Continuous Φ_pull := hΦ_cont.comp hmap_cont
  have hΦp_inv : ∀ (η : Link4D N → π_G.ker) (U : Link4D N → G_sc),
      Φ_pull (fun e ↦ (η e).1 * U e) = Φ_pull U := by
    intro η U
    dsimp only [Φ_pull]
    congr 1
    funext e
    rw [map_mul, MonoidHom.mem_ker.mp (η e).2, one_mul]
  -- Exact pullback of ymExpect4D from G to G_sc
  have hexp_pull := (ymExpect4D_pullback_of_continuous_surjective
    π_G hπG_cont hπG_surj hs_cont β N).2 Φ_G hΦ_cont
  rw [hexp_pull]
  -- Split numerator and partition function into closed (cochainD2 = 0) + monopole (cochainD2 ≠ 0)
  have htomb := tomboulis_sheet_partition_of_unity_and_cochain_invariance
    F_sc π_G hcent s hpull_cont N
  have hsw_pos := htomb.1
  have hsw_pou := htomb.2.1
  have hsw_cont : ∀ (z : G_sc) (p : Plaquette4D N),
      Continuous (fun U : Link4D N → G_sc ↦
        sheetWeight F_sc π_G α (z * plaquetteHolonomy4D U p)) := by
    intro z p
    have hlaws := faithful_wilsonPlaq_laws F_sc
    have hp_cont : Continuous (fun U : Link4D N → G_sc ↦ plaquetteHolonomy4D U p) :=
      continuous_plaquetteHolonomy4D G_sc p
    unfold sheetWeight
    refine Continuous.div ?_ ?_ (fun U ↦ (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _)
      ⟨1, Finset.mem_univ 1⟩).ne')
    · exact Real.continuous_exp.comp
        (continuous_const.mul (hlaws.2.1.comp (continuous_const.mul hp_cont)))
    · exact continuous_finsetSum Finset.univ fun w _ ↦
        Real.continuous_exp.comp (continuous_const.mul
          (hlaws.2.1.comp (continuous_const.mul (continuous_const.mul hp_cont))))
  let S_cl : Finset (Plaquette4D N → π_G.ker) :=
    Finset.univ.filter (fun ω ↦ cochainD2 π_G hcent ω = 0)
  let S_mo : Finset (Plaquette4D N → π_G.ker) :=
    Finset.univ.filter (fun ω ↦ cochainD2 π_G hcent ω ≠ 0)
  let w_cl : (Link4D N → G_sc) → ℝ := fun U ↦
    ∑ ω ∈ S_cl, ∏ p : Plaquette4D N, sheetWeight F_sc π_G α ((ω p).1⁻¹ * plaquetteHolonomy4D U p)
  let w_mo : (Link4D N → G_sc) → ℝ := fun U ↦
    ∑ ω ∈ S_mo, ∏ p : Plaquette4D N, sheetWeight F_sc π_G α ((ω p).1⁻¹ * plaquetteHolonomy4D U p)
  have hw_cl_cont : Continuous w_cl :=
    continuous_finsetSum _ fun ω _ ↦ continuous_finsetProd _ fun p _ ↦ hsw_cont (ω p).1⁻¹ p
  have hw_mo_cont : Continuous w_mo :=
    continuous_finsetSum _ fun ω _ ↦ continuous_finsetProd _ fun p _ ↦ hsw_cont (ω p).1⁻¹ p
  have hw_cl_nn : ∀ U, 0 ≤ w_cl U := fun U ↦
    Finset.sum_nonneg fun ω _ ↦ Finset.prod_nonneg fun p _ ↦ (hsw_pos α _).1.le
  have hw_mo_nn : ∀ U, 0 ≤ w_mo U := fun U ↦
    Finset.sum_nonneg fun ω _ ↦ Finset.prod_nonneg fun p _ ↦ (hsw_pos α _).1.le
  have hw_sum1 : ∀ U : Link4D N → G_sc, w_cl U + w_mo U = 1 := by
    intro U
    dsimp only [w_cl, w_mo, S_cl, S_mo]
    rw [Finset.sum_filter_add_sum_filter_not]
    exact (Fintype.prod_sum (fun (p : Plaquette4D N) (z : π_G.ker) ↦
      sheetWeight F_sc π_G α (z.1⁻¹ * plaquetteHolonomy4D U p))).symm.trans
      (Finset.prod_eq_one fun p _ ↦ hsw_pou α (plaquetteHolonomy4D U p))
  -- Identify closed-sector ratio with convex sum of antipodalTwistExpect
  have hconv := monopoleFree_expect_eq_antipodal_twist_convex_sum
    F_sc π_G hcent s hpull_cont β α n
  have hprob_pos := hconv.2.1
  have hprob_sum := hconv.2.2.1
  have hcl_ratio := hconv.2.2.2 hΦp_cont hΦp_inv
  -- Express closed integrals via w_cl
  let Z_tot : ℝ := wilsonPartition4D G_sc (s ∘ π_G) β N
  have hZ_tot_pos : 0 < Z_tot := wilsonPartition4D_pos G_sc hpull_cont β N
  let I_cl : ((Link4D N → G_sc) → ℝ) → ℝ := fun Ψ ↦
    ∫ U : Link4D N → G_sc, wilsonBoltzmann4D (s ∘ π_G) β U * w_cl U * Ψ U ∂(linkHaar4D G_sc N)
  let I_mo : ((Link4D N → G_sc) → ℝ) → ℝ := fun Ψ ↦
    ∫ U : Link4D N → G_sc, wilsonBoltzmann4D (s ∘ π_G) β U * w_mo U * Ψ U ∂(linkHaar4D G_sc N)
  have hI_cl_eq : ∀ {Ψ : (Link4D N → G_sc) → ℝ}, Continuous Ψ →
      I_cl Ψ = ∑ ω ∈ S_cl, ∫ U : Link4D N → G_sc,
        wilsonBoltzmann4D (s ∘ π_G) β U *
          (∏ p : Plaquette4D N, sheetWeight F_sc π_G α ((ω p).1⁻¹ * plaquetteHolonomy4D U p)) *
          Ψ U ∂(linkHaar4D G_sc N) := by
    intro Ψ hΨ
    have hint : ∀ ω ∈ S_cl, Integrable
        (fun U : Link4D N → G_sc ↦ wilsonBoltzmann4D (s ∘ π_G) β U *
          (∏ p : Plaquette4D N, sheetWeight F_sc π_G α ((ω p).1⁻¹ * plaquetteHolonomy4D U p)) *
          Ψ U) (linkHaar4D G_sc N) := fun ω _ ↦
      integrable_continuous_linkHaar4D G_sc
        (((continuous_wilsonBoltzmann4D G_sc hpull_cont β).mul
          (continuous_finsetProd _ fun p _ ↦ hsw_cont (ω p).1⁻¹ p)).mul hΨ)
    rw [← integral_finsetSum S_cl hint]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    dsimp only [w_cl]
    rw [Finset.mul_sum, Finset.sum_mul]
  have hZ_cl_pos : 0 < I_cl (fun _ ↦ 1) := by
    rw [hI_cl_eq continuous_const]
    obtain ⟨card_B1, hB1_pos, _, hfib⟩ :=
      closed_cochain_sum_eq_card_im_mul_antipodal_flux_sum F_sc π_G hcent s hpull_cont β α n
    rw [hfib continuous_const (fun _ _ ↦ rfl)]
    exact mul_pos (Nat.cast_pos.mpr hB1_pos)
      (Finset.sum_pos (fun g _ ↦ hconv.1 g) ⟨0, Finset.mem_univ 0⟩)
  let E_cl : ℝ := I_cl Φ_pull / I_cl (fun _ ↦ 1)
  have hE_cl_eq : E_cl = ∑ f : Plane4D → Additive π_G.ker,
      antipodalTwistProb F_sc π_G hcent s β α n f *
        antipodalTwistExpect F_sc π_G hcent s β α n f Φ_pull := by
    dsimp only [E_cl]
    rw [hI_cl_eq hΦp_cont, hI_cl_eq continuous_const]
    exact hcl_ratio
  have hE_cl_bdd : |E_cl| ≤ B_Φ := by
    dsimp only [E_cl]
    rw [abs_div, abs_of_pos hZ_cl_pos, div_le_iff₀ hZ_cl_pos]
    have hint1 : Integrable
        (fun U ↦ wilsonBoltzmann4D (s ∘ π_G) β U * w_cl U * 1) (linkHaar4D G_sc N) :=
      integrable_continuous_linkHaar4D G_sc
        (((continuous_wilsonBoltzmann4D G_sc hpull_cont β).mul hw_cl_cont).mul continuous_const)
    calc |I_cl Φ_pull|
        ≤ ∫ U, |wilsonBoltzmann4D (s ∘ π_G) β U * w_cl U * Φ_pull U| ∂(linkHaar4D G_sc N) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ U, B_Φ * (wilsonBoltzmann4D (s ∘ π_G) β U * w_cl U * 1) ∂(linkHaar4D G_sc N) := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
            (hint1.const_mul B_Φ) (Filter.Eventually.of_forall fun U ↦ ?_)
          dsimp only [Φ_pull]
          have hw_nn : 0 ≤ wilsonBoltzmann4D (s ∘ π_G) β U * w_cl U :=
            mul_nonneg (wilsonBoltzmann4D_pos (s ∘ π_G) β U).le (hw_cl_nn U)
          rw [abs_mul, abs_of_nonneg hw_nn, mul_one, mul_comm B_Φ]
          exact mul_le_mul_of_nonneg_left (hΦ_bdd (fun e ↦ π_G (U e))) hw_nn
      _ = B_Φ * I_cl (fun _ ↦ 1) := integral_const_mul B_Φ _
  have hI_mo_bdd : |I_mo Φ_pull| ≤ B_Φ * I_mo (fun _ ↦ 1) := by
    have hint1 : Integrable
        (fun U ↦ wilsonBoltzmann4D (s ∘ π_G) β U * w_mo U * 1) (linkHaar4D G_sc N) :=
      integrable_continuous_linkHaar4D G_sc
        (((continuous_wilsonBoltzmann4D G_sc hpull_cont β).mul hw_mo_cont).mul continuous_const)
    calc |I_mo Φ_pull|
        ≤ ∫ U, |wilsonBoltzmann4D (s ∘ π_G) β U * w_mo U * Φ_pull U| ∂(linkHaar4D G_sc N) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ U, B_Φ * (wilsonBoltzmann4D (s ∘ π_G) β U * w_mo U * 1) ∂(linkHaar4D G_sc N) := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
            (hint1.const_mul B_Φ) (Filter.Eventually.of_forall fun U ↦ ?_)
          dsimp only [Φ_pull]
          have hw_nn : 0 ≤ wilsonBoltzmann4D (s ∘ π_G) β U * w_mo U :=
            mul_nonneg (wilsonBoltzmann4D_pos (s ∘ π_G) β U).le (hw_mo_nn U)
          rw [abs_mul, abs_of_nonneg hw_nn, mul_one, mul_comm B_Φ]
          exact mul_le_mul_of_nonneg_left (hΦ_bdd (fun e ↦ π_G (U e))) hw_nn
      _ = B_Φ * I_mo (fun _ ↦ 1) := integral_const_mul B_Φ _
  have hsplit_num : (∫ U, wilsonBoltzmann4D (s ∘ π_G) β U * Φ_pull U ∂(linkHaar4D G_sc N)) =
      I_cl Φ_pull + I_mo Φ_pull := by
    have hc1 : Integrable
        (fun U ↦ wilsonBoltzmann4D (s ∘ π_G) β U * w_cl U * Φ_pull U) (linkHaar4D G_sc N) :=
      integrable_continuous_linkHaar4D G_sc
        (((continuous_wilsonBoltzmann4D G_sc hpull_cont β).mul hw_cl_cont).mul hΦp_cont)
    have hc2 : Integrable
        (fun U ↦ wilsonBoltzmann4D (s ∘ π_G) β U * w_mo U * Φ_pull U) (linkHaar4D G_sc N) :=
      integrable_continuous_linkHaar4D G_sc
        (((continuous_wilsonBoltzmann4D G_sc hpull_cont β).mul hw_mo_cont).mul hΦp_cont)
    dsimp only [I_cl, I_mo]
    rw [← integral_add hc1 hc2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    have h1 := hw_sum1 U
    dsimp only
    calc wilsonBoltzmann4D (s ∘ π_G) β U * Φ_pull U
        = wilsonBoltzmann4D (s ∘ π_G) β U * (w_cl U + w_mo U) * Φ_pull U := by rw [h1, mul_one]
      _ = wilsonBoltzmann4D (s ∘ π_G) β U * w_cl U * Φ_pull U +
            wilsonBoltzmann4D (s ∘ π_G) β U * w_mo U * Φ_pull U := by ring
  have hsplit_Z : Z_tot = I_cl (fun _ ↦ 1) + I_mo (fun _ ↦ 1) := by
    have hc1 : Integrable
        (fun U ↦ wilsonBoltzmann4D (s ∘ π_G) β U * w_cl U * 1) (linkHaar4D G_sc N) :=
      integrable_continuous_linkHaar4D G_sc
        (((continuous_wilsonBoltzmann4D G_sc hpull_cont β).mul hw_cl_cont).mul continuous_const)
    have hc2 : Integrable
        (fun U ↦ wilsonBoltzmann4D (s ∘ π_G) β U * w_mo U * 1) (linkHaar4D G_sc N) :=
      integrable_continuous_linkHaar4D G_sc
        (((continuous_wilsonBoltzmann4D G_sc hpull_cont β).mul hw_mo_cont).mul continuous_const)
    dsimp only [Z_tot, I_cl, I_mo]
    unfold wilsonPartition4D
    rw [← integral_add hc1 hc2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    have h1 := hw_sum1 U
    dsimp only
    calc wilsonBoltzmann4D (s ∘ π_G) β U
        = wilsonBoltzmann4D (s ∘ π_G) β U * (w_cl U + w_mo U) := by rw [h1, mul_one]
      _ = wilsonBoltzmann4D (s ∘ π_G) β U * w_cl U * 1 +
            wilsonBoltzmann4D (s ∘ π_G) β U * w_mo U * 1 := by ring
  have hp_mono_eq : p_mono = I_mo (fun _ ↦ 1) / Z_tot := by
    dsimp only [p_mono, ymExpect4D, I_mo, w_mo, S_mo, Z_tot]
    congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
  have hI_mo1_nn : 0 ≤ I_mo (fun _ ↦ 1) :=
    integral_nonneg fun U ↦ mul_nonneg
      (mul_nonneg (wilsonBoltzmann4D_pos (s ∘ π_G) β U).le (hw_mo_nn U)) zero_le_one
  have hp_mono_nn : 0 ≤ p_mono := by rw [hp_mono_eq]; exact div_nonneg hI_mo1_nn hZ_tot_pos.le
  -- Exact algebraic identity: ymExpect - E_cl = I_mo Φ / Z_tot - p_mono * E_cl
  have halg_diff : ymExpect4D G_sc (s ∘ π_G) β N Φ_pull - E_cl =
      I_mo Φ_pull / Z_tot - p_mono * E_cl := by
    unfold ymExpect4D
    change (∫ U, wilsonBoltzmann4D (s ∘ π_G) β U * Φ_pull U ∂(linkHaar4D G_sc N)) / Z_tot -
      I_cl Φ_pull / I_cl (fun _ ↦ 1) = _
    rw [hsplit_num, hp_mono_eq]
    dsimp only [E_cl]
    have hZ_ne := hZ_tot_pos.ne'
    have hZc_ne := hZ_cl_pos.ne'
    rw [hsplit_Z] at hZ_ne ⊢
    field_simp [hZ_ne, hZc_ne]
    ring
  have hstep1 : |ymExpect4D G_sc (s ∘ π_G) β N Φ_pull - E_cl| ≤ 2 * B_Φ * p_mono := by
    rw [halg_diff]
    have h1 : |I_mo Φ_pull / Z_tot| ≤ B_Φ * p_mono := by
      rw [abs_div, abs_of_pos hZ_tot_pos, hp_mono_eq, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right hI_mo_bdd hZ_tot_pos.le
    have h2 : |p_mono * E_cl| ≤ B_Φ * p_mono := by
      rw [abs_mul, abs_of_nonneg hp_mono_nn, mul_comm]
      exact mul_le_mul_of_nonneg_right hE_cl_bdd hp_mono_nn
    have htri : |I_mo Φ_pull / Z_tot - p_mono * E_cl| ≤
        |I_mo Φ_pull / Z_tot| + |p_mono * E_cl| := abs_sub _ _
    linarith
  -- Convex combination difference |E_cl - E_0|
  let E_0 := antipodalTwistExpect F_sc π_G hcent s β α n 0 Φ_pull
  have hstep2 : |E_cl - E_0| ≤
      ∑ f : Plane4D → Additive π_G.ker,
        antipodalTwistProb F_sc π_G hcent s β α n f *
          |antipodalTwistExpect F_sc π_G hcent s β α n f Φ_pull - E_0| := by
    have hid : E_cl - E_0 =
        ∑ f : Plane4D → Additive π_G.ker,
          antipodalTwistProb F_sc π_G hcent s β α n f *
            (antipodalTwistExpect F_sc π_G hcent s β α n f Φ_pull - E_0) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hprob_sum, one_mul, hE_cl_eq]
    rw [hid]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun f _ ↦ ?_)
    rw [abs_mul, abs_of_pos (hprob_pos f)]
  have htri_tot : |ymExpect4D G_sc (s ∘ π_G) β N Φ_pull - E_0| ≤
      |ymExpect4D G_sc (s ∘ π_G) β N Φ_pull - E_cl| + |E_cl - E_0| := by
    have hid : ymExpect4D G_sc (s ∘ π_G) β N Φ_pull - E_0 =
        (ymExpect4D G_sc (s ∘ π_G) β N Φ_pull - E_cl) + (E_cl - E_0) := by ring
    rw [hid]
    exact abs_add_le _ _
  exact htri_tot.trans (add_le_add hstep1 hstep2)

/-- **`QMTD3c` (`boundary_twist_convex_decoupling_and_cov_collapse` — GIVEN `hsec_F`, `hsec_H`):**
    Under sector-mean twist bounds `|mF m f - mF m f₀| ≤ C_F * exp(-Δ * (N_lat m * a_lat m / 4))`
    and `|mH m f - mH m f₀| ≤ C_H * exp(-Δ * (N_lat m * a_lat m / 4))` across any finite sector
    type `ι`, proves uniform exponential decay of BOTH the convex-mixture drift from the untwisted
    sector `f₀` AND the between-sector covariance as `N_lat m * a_lat m → +∞`, contrasted with
    `between_sector_var_pos_of_two_distinct_sectors` (`Foil F4`). -/
theorem boundary_twist_convex_decoupling_and_cov_collapse
    {ι : Type*} [Fintype ι] (f₀ : ι)
    (N_lat : ℕ → ℕ) (a_lat : ℕ → ℝ)
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    {Δ : ℝ} (hΔ : 0 < Δ)
    (p mF mH : ℕ → ι → ℝ)
    (hp_nn : ∀ (m : ℕ) (f : ι), 0 ≤ p m f)
    (hp_sum : ∀ m : ℕ, ∑ f : ι, p m f = 1)
    {C_F C_H : ℝ} (hCF : 0 ≤ C_F) (hCH : 0 ≤ C_H)
    (hsec_F : ∀ (m : ℕ) (f : ι),
      |mF m f - mF m f₀| ≤ C_F * Real.exp (-Δ * ((N_lat m : ℝ) * a_lat m / 4)))
    (hsec_H : ∀ (m : ℕ) (f : ι),
      |mH m f - mH m f₀| ≤ C_H * Real.exp (-Δ * ((N_lat m : ℝ) * a_lat m / 4))) :
    (∀ m : ℕ,
      |(∑ f : ι, p m f * mF m f) - mF m f₀| ≤
        C_F * Real.exp (-Δ * ((N_lat m : ℝ) * a_lat m / 4))) ∧
    (∀ m : ℕ,
      |∑ f : ι, p m f *
          ((mF m f - ∑ g : ι, p m g * mF m g) * (mH m f - ∑ g : ι, p m g * mH m g))| ≤
        4 * C_F * C_H * Real.exp (-2 * Δ * ((N_lat m : ℝ) * a_lat m / 4))) ∧
    Tendsto (fun m : ℕ ↦ |(∑ f : ι, p m f * mF m f) - mF m f₀|) atTop (𝓝 0) ∧
    Tendsto
      (fun m : ℕ ↦
        |∑ f : ι, p m f *
          ((mF m f - ∑ g : ι, p m g * mF m g) * (mH m f - ∑ g : ι, p m g * mH m g))|)
      atTop (𝓝 0) ∧
    (∀ (p₀ μ₀ : ι → ℝ), (∀ f, 0 ≤ p₀ f) →
      ∀ {f₁ f₂ : ι}, 0 < p₀ f₁ → 0 < p₀ f₂ → μ₀ f₁ ≠ μ₀ f₂ →
        0 < ∑ f : ι, p₀ f * (μ₀ f - ∑ g : ι, p₀ g * μ₀ g) ^ 2) := by
  have hdrift : ∀ (μ : ℕ → ι → ℝ) {C : ℝ}, 0 ≤ C →
      (∀ (m : ℕ) (f : ι),
        |μ m f - μ m f₀| ≤ C * Real.exp (-Δ * ((N_lat m : ℝ) * a_lat m / 4))) →
      ∀ m : ℕ,
        |(∑ f : ι, p m f * μ m f) - μ m f₀| ≤
          C * Real.exp (-Δ * ((N_lat m : ℝ) * a_lat m / 4)) := by
    intro μ C _ hsec m
    have hid : (∑ f : ι, p m f * μ m f) - μ m f₀ =
        ∑ f : ι, p m f * (μ m f - μ m f₀) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp_sum m, one_mul]
    rw [hid]
    calc |∑ f : ι, p m f * (μ m f - μ m f₀)|
        ≤ ∑ f : ι, |p m f * (μ m f - μ m f₀)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ f : ι, p m f * (C * Real.exp (-Δ * ((N_lat m : ℝ) * a_lat m / 4))) := by
          refine Finset.sum_le_sum fun f _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (hp_nn m f)]
          exact mul_le_mul_of_nonneg_left (hsec m f) (hp_nn m f)
      _ = C * Real.exp (-Δ * ((N_lat m : ℝ) * a_lat m / 4)) := by
          rw [← Finset.sum_mul, hp_sum m, one_mul]
  have hdrift_F := hdrift mF hCF hsec_F
  have hdrift_H := hdrift mH hCH hsec_H
  have hcov : ∀ m : ℕ,
      |∑ f : ι, p m f *
          ((mF m f - ∑ g : ι, p m g * mF m g) * (mH m f - ∑ g : ι, p m g * mH m g))| ≤
        4 * C_F * C_H * Real.exp (-2 * Δ * ((N_lat m : ℝ) * a_lat m / 4)) := by
    intro m
    let E_m := Real.exp (-Δ * ((N_lat m : ℝ) * a_lat m / 4))
    let barF := ∑ g : ι, p m g * mF m g
    let barH := ∑ g : ι, p m g * mH m g
    have hfF : ∀ f : ι, |mF m f - barF| ≤ 2 * C_F * E_m := fun f ↦ by
      have hid : mF m f - barF = (mF m f - mF m f₀) - (barF - mF m f₀) := by ring
      calc |mF m f - barF|
          = |(mF m f - mF m f₀) - (barF - mF m f₀)| := congrArg abs hid
        _ ≤ |mF m f - mF m f₀| + |barF - mF m f₀| := abs_sub _ _
        _ ≤ C_F * E_m + C_F * E_m := add_le_add (hsec_F m f) (hdrift_F m)
        _ = 2 * C_F * E_m := by ring
    have hfH : ∀ f : ι, |mH m f - barH| ≤ 2 * C_H * E_m := fun f ↦ by
      have hid : mH m f - barH = (mH m f - mH m f₀) - (barH - mH m f₀) := by ring
      calc |mH m f - barH|
          = |(mH m f - mH m f₀) - (barH - mH m f₀)| := congrArg abs hid
        _ ≤ |mH m f - mH m f₀| + |barH - mH m f₀| := abs_sub _ _
        _ ≤ C_H * E_m + C_H * E_m := add_le_add (hsec_H m f) (hdrift_H m)
        _ = 2 * C_H * E_m := by ring
    have hE2 : E_m * E_m = Real.exp (-2 * Δ * ((N_lat m : ℝ) * a_lat m / 4)) := by
      dsimp only [E_m]
      rw [← Real.exp_add]
      congr 1
      ring
    calc |∑ f : ι, p m f * ((mF m f - barF) * (mH m f - barH))|
        ≤ ∑ f : ι, |p m f * ((mF m f - barF) * (mH m f - barH))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ f : ι, p m f * ((2 * C_F * E_m) * (2 * C_H * E_m)) := by
          refine Finset.sum_le_sum fun f _ ↦ ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (hp_nn m f)]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul (hfF f) (hfH f) (abs_nonneg _) (by dsimp [E_m]; positivity))
            (hp_nn m f)
      _ = 4 * C_F * C_H * Real.exp (-2 * Δ * ((N_lat m : ℝ) * a_lat m / 4)) := by
          rw [← Finset.sum_mul, hp_sum m, one_mul]
          calc (2 * C_F * E_m) * (2 * C_H * E_m) = 4 * C_F * C_H * (E_m * E_m) := by ring
            _ = _ := by rw [hE2]
  have harg1 : Tendsto (fun m : ℕ ↦ Δ * ((N_lat m : ℝ) * a_lat m / 4)) atTop atTop :=
    (hIR.atTop_div_const (by norm_num : (0 : ℝ) < 4)).const_mul_atTop hΔ
  have hexp1 : Tendsto
      (fun m : ℕ ↦ C_F * Real.exp (-Δ * ((N_lat m : ℝ) * a_lat m / 4))) atTop (𝓝 0) := by
    have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp harg1).const_mul C_F
    rw [mul_zero] at h
    exact h.congr fun m ↦ by dsimp only [Function.comp_def]; ring_nf
  have harg2 : Tendsto (fun m : ℕ ↦ 2 * Δ * ((N_lat m : ℝ) * a_lat m / 4)) atTop atTop :=
    (hIR.atTop_div_const (by norm_num : (0 : ℝ) < 4)).const_mul_atTop (by positivity)
  have hexp2 : Tendsto
      (fun m : ℕ ↦ 4 * C_F * C_H * Real.exp (-2 * Δ * ((N_lat m : ℝ) * a_lat m / 4)))
      atTop (𝓝 0) := by
    have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp harg2).const_mul (4 * C_F * C_H)
    rw [mul_zero] at h
    exact h.congr fun m ↦ by dsimp only [Function.comp_def]; ring_nf
  exact ⟨hdrift_F, hcov,
    squeeze_zero (fun _ ↦ abs_nonneg _) hdrift_F hexp1,
    squeeze_zero (fun _ ↦ abs_nonneg _) hcov hexp2,
    fun p₀ μ₀ hp₀ _ _ hp1 hp2 hne ↦
      between_sector_var_pos_of_two_distinct_sectors p₀ μ₀ hp₀ hp1 hp2 hne⟩

end AntipodalTwistConvexSumAndDecoupling

/-!
## Section 3 (`QMTD4`): Exact `k = 0, 1` `siteCorr` Equality, Hasenfratz–Hasenfratz
`faithfulTwoLoopBetaSchedule` Reindexing, & Quotient `hoffB` Transfer
-/

section HasenfratzReindexingAndQuotientHoffB

/-- **`QMTD4a` (`siteCorr_quotient_eq_cover_at_zero_and_one` — zero open hypotheses):**
    At correlation orders `k = 0` (`= 1`) and `k = 1` (`= 0`), `siteCorr` of `rescaledCubeField`
    on `(G, L)` equals `siteCorr` of `faithfulRescaledCubeField` on `(G_sc, F_sc)` identically at
    every `(N, a, β₁, β₂, Z₁, Z₂)`. -/
theorem siteCorr_quotient_eq_cover_at_zero_and_one
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (Z₁ β₁ Z₂ β₂ a : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (x₀ : SpacetimeN 0) (x₁ : SpacetimeN 1) :
    siteCorr L.carrier.wilsonPlaq β₁ N a (rescaledCubeField L.carrier Z₁ β₁ N) 0 x₀ = 1 ∧
    siteCorr F_sc.wilsonPlaq β₂ N a (faithfulRescaledCubeField F_sc Z₂ β₂ N) 0 x₀ = 1 ∧
    siteCorr L.carrier.wilsonPlaq β₁ N a (rescaledCubeField L.carrier Z₁ β₁ N) 1 x₁ = 0 ∧
    siteCorr F_sc.wilsonPlaq β₂ N a (faithfulRescaledCubeField F_sc Z₂ β₂ N) 1 x₁ = 0 ∧
    siteCorr L.carrier.wilsonPlaq β₁ N a (rescaledCubeField L.carrier Z₁ β₁ N) 0 x₀ =
      siteCorr F_sc.wilsonPlaq β₂ N a (faithfulRescaledCubeField F_sc Z₂ β₂ N) 0 x₀ ∧
    siteCorr L.carrier.wilsonPlaq β₁ N a (rescaledCubeField L.carrier Z₁ β₁ N) 1 x₁ =
      siteCorr F_sc.wilsonPlaq β₂ N a (faithfulRescaledCubeField F_sc Z₂ β₂ N) 1 x₁ := by
  have hG := siteCorr_rescaledCubeField_zero_and_one L.carrier Z₁ β₁ a N x₀ x₁
  have hsc := siteCorr_faithfulRescaledCubeField_zero_and_one F_sc Z₂ β₂ a N x₀ x₁
  exact ⟨hG.1, hsc.1, hG.2, hsc.2, hG.1.trans hsc.1.symm, hG.2.trans hsc.2.symm⟩

/-- **`QMTD4b` (`hasenfratz_reindex_faithfulTwoLoop_to_quotient` — zero open hypotheses):**
    Given any `faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc` on `(G_sc, F_sc)` (`δβ_sc → 0`) and
    ANY real Hasenfratz–Hasenfratz 1-loop action shift `Δβ_1loop : ℝ`, produces a dyadic rung
    offset `m₁ : ℕ` and valid quotient schedule parameters `(M₁ := dyadicConfBase M₀ m₁, β_cross,
    δβ_G)` with `δβ_G → 0` such that `twoLoopSpacing ℓ_conf M₁ m` equals
    `twoLoopSpacing ℓ_conf M₀ (m + m₁)` AND
    `killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ_G m + Δβ_1loop` equals
    `faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc (m + m₁)` **identically at every rung `m`**. -/
theorem hasenfratz_reindex_faithfulTwoLoop_to_quotient
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (ℓ_conf : ℝ) (M₀ : ℕ) [NeZero M₀]
    {β_sc₀ : ℝ} (hβ_sc₀ : 2 * faithfulOneLoopSlope F_sc ≤ β_sc₀)
    {δβ_sc : ℕ → ℝ} (hδ_sc_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc m)
    (hδ_sc_zero : Tendsto δβ_sc atTop (𝓝 0))
    (Δβ_1loop : ℝ) :
    ∃ (m₁ : ℕ) (β_cross : ℝ) (δβ_G : ℕ → ℝ),
      let M₁ : ℕ := dyadicConfBase M₀ m₁
      0 < M₁ ∧
      2 * oneLoopBetaSlope4D G L ≤ β_cross ∧
      (∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ_G m) ∧
      Tendsto δβ_G atTop (𝓝 0) ∧
      (∀ m : ℕ, dyadicConfBase M₁ m = dyadicConfBase M₀ (m + m₁)) ∧
      (∀ m : ℕ, twoLoopSpacing ℓ_conf M₁ m = twoLoopSpacing ℓ_conf M₀ (m + m₁)) ∧
      (∀ m : ℕ, 0 < faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc (m + m₁)) ∧
      (∀ m : ℕ,
        killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ_G m + Δβ_1loop =
          faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc (m + m₁)) := by
  let r_K : ℝ := killingCouplingRatio F_sc L
  let c₁_G : ℝ := oneLoopBetaSlope4D G L
  let c₁_F : ℝ := faithfulOneLoopSlope F_sc
  have hcR : 0 < F_sc.c_R := F_sc.hc_R_pos
  have hkL : 0 < killingRatio L := killingRatio_pos L
  have hrK_pos : 0 < r_K := div_pos hcR hkL
  have hrK_ne : r_K ≠ 0 := hrK_pos.ne'
  have hc1G_pos : 0 < c₁_G := (oneLoopSlope_and_dyadicStep_pos G L).1
  have hc1G_eq : c₁_G = (11 / (24 * Real.pi ^ 2)) * killingRatio L :=
    (oneLoopSlope_and_dyadicStep_pos G L).2.2.1
  have hsl_eq : c₁_F = r_K * c₁_G := by
    dsimp only [c₁_F, c₁_G, r_K, killingCouplingRatio]
    unfold faithfulOneLoopSlope
    change (11 / (24 * Real.pi ^ 2)) * F_sc.c_R =
      (F_sc.c_R / killingRatio L) * oneLoopBetaSlope4D G L
    have hc1G_eq' : oneLoopBetaSlope4D G L = (11 / (24 * Real.pi ^ 2)) * killingRatio L :=
      hc1G_eq
    rw [hc1G_eq']
    field_simp [hkL.ne']
  have hc1F_pos : 0 < c₁_F := hsl_eq ▸ mul_pos hrK_pos hc1G_pos
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- Rung-indexed two-loop log difference seq k → 0
  let A_F : ℕ → ℝ := fun k ↦ β_sc₀ / c₁_F + (k : ℝ) * Real.log 2
  let A_G : ℕ → ℝ := fun k ↦ (β_sc₀ - Δβ_1loop) / c₁_F + (k : ℝ) * Real.log 2
  let seq : ℕ → ℝ := fun k ↦
    δβ_sc k / r_K + c₁_G * (51 / 121 : ℝ) * (Real.log (A_F k) - Real.log (A_G k))
  have hAG_top : Tendsto A_G atTop atTop :=
    tendsto_const_nhds.add_atTop (Tendsto.atTop_mul_const hlog2 tendsto_natCast_atTop_atTop)
  have hseq_zero : Tendsto seq atTop (𝓝 0) := by
    have ht1 : Tendsto (fun k : ℕ ↦ δβ_sc k / r_K) atTop (𝓝 0) := by
      have h := hδ_sc_zero.div_const r_K
      rwa [zero_div] at h
    let Δc : ℝ := Δβ_1loop / c₁_F
    have hdiv0 : Tendsto (fun k : ℕ ↦ Δc / A_G k) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hAG_top
    have h1_tend : Tendsto (fun k : ℕ ↦ 1 + Δc / A_G k) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add hdiv0
    have hlog_tend : Tendsto (fun k : ℕ ↦ Real.log (1 + Δc / A_G k)) atTop (𝓝 0) := by
      have h := (Real.continuousAt_log one_ne_zero).tendsto.comp h1_tend
      rwa [Real.log_one] at h
    have ht2 := hlog_tend.const_mul (c₁_G * (51 / 121 : ℝ))
    rw [mul_zero] at ht2
    have ht2' : Tendsto
        (fun k : ℕ ↦ c₁_G * (51 / 121 : ℝ) * (Real.log (A_F k) - Real.log (A_G k)))
        atTop (𝓝 0) := by
      refine ht2.congr' ?_
      filter_upwards [hAG_top.eventually (eventually_gt_atTop 0),
        hAG_top.eventually (eventually_gt_atTop (-Δc))] with k hk_pos hk_sum
      have hAF_eq : A_F k = A_G k + Δc := by
        dsimp only [A_F, A_G, Δc]
        rw [sub_div]
        ring
      have hAF_pos : 0 < A_F k := by rw [hAF_eq]; linarith
      have hk_ne : A_G k ≠ 0 := hk_pos.ne'
      have hrat : A_F k / A_G k = 1 + Δc / A_G k := by
        rw [hAF_eq]
        field_simp [hk_ne]
      rw [← Real.log_div hAF_pos.ne' hk_ne, hrat]
    have hsum := ht1.add ht2'
    rwa [add_zero] at hsum
  -- Choose m₁ large enough that 2 * c₁_G ≤ β_cross AND ∀ k ≥ m₁, -c₁_G ≤ seq k
  let β_cand : ℕ → ℝ := fun k ↦ (β_sc₀ - Δβ_1loop) / r_K + (k : ℝ) * (c₁_G * Real.log 2)
  have hβ_cand_top : Tendsto β_cand atTop atTop :=
    tendsto_const_nhds.add_atTop
      (Tendsto.atTop_mul_const (mul_pos hc1G_pos hlog2) tendsto_natCast_atTop_atTop)
  have hev_β : ∀ᶠ k : ℕ in atTop, 2 * c₁_G ≤ β_cand k :=
    hβ_cand_top.eventually_ge_atTop (2 * c₁_G)
  have hev_seq : ∀ᶠ k : ℕ in atTop, -c₁_G ≤ seq k :=
    hseq_zero.eventually (eventually_ge_nhds (neg_lt_zero.mpr hc1G_pos))
  obtain ⟨m₁, hm₁_spec⟩ := Filter.eventually_atTop.mp (hev_β.and hev_seq)
  let β_cross : ℝ := β_cand m₁
  let δβ_G : ℕ → ℝ := fun m ↦ seq (m + m₁)
  have hM₁_pos : 0 < dyadicConfBase M₀ m₁ :=
    dyadicConfBase_pos (Nat.pos_of_ne_zero (NeZero.ne M₀)) m₁
  have hdyad_eq : ∀ m : ℕ, dyadicConfBase (dyadicConfBase M₀ m₁) m =
      dyadicConfBase M₀ (m + m₁) := by
    intro m
    unfold dyadicConfBase
    rw [pow_add]
    ring
  have hsp_eq : ∀ m : ℕ, twoLoopSpacing ℓ_conf (dyadicConfBase M₀ m₁) m =
      twoLoopSpacing ℓ_conf M₀ (m + m₁) := by
    intro m
    unfold twoLoopSpacing
    rw [hdyad_eq m]
  have hsc_pos : ∀ m : ℕ, 0 < faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc (m + m₁) := by
    intro m
    unfold faithfulTwoLoopBetaSchedule
    have hdiv_ge2 : 2 ≤ β_sc₀ / c₁_F := (le_div_iff₀ hc1F_pos).mpr hβ_sc₀
    have harg_ge2 : 2 ≤ β_sc₀ / c₁_F + ((m + m₁ : ℕ) : ℝ) * Real.log 2 := by
      have hm_nn : 0 ≤ ((m + m₁ : ℕ) : ℝ) * Real.log 2 :=
        mul_nonneg (Nat.cast_nonneg _) hlog2.le
      linarith
    have hlog_nn : 0 ≤ Real.log (β_sc₀ / c₁_F + ((m + m₁ : ℕ) : ℝ) * Real.log 2) :=
      Real.log_nonneg (by linarith)
    have h2l_nn : 0 ≤ c₁_F * (51 / 121 : ℝ) *
        Real.log (β_sc₀ / c₁_F + ((m + m₁ : ℕ) : ℝ) * Real.log 2) := by
      have hc := hc1F_pos.le
      positivity
    have hm_nn : 0 ≤ ((m + m₁ : ℕ) : ℝ) * (c₁_F * Real.log 2) :=
      mul_nonneg (Nat.cast_nonneg _) (mul_pos hc1F_pos hlog2).le
    have hδ := hδ_sc_lo (m + m₁)
    dsimp only [c₁_F] at h2l_nn hm_nn
    linarith
  refine ⟨m₁, β_cross, δβ_G, hM₁_pos, (hm₁_spec m₁ le_rfl).1,
    fun m ↦ (hm₁_spec (m + m₁) (Nat.le_add_left m₁ m)).2,
    hseq_zero.comp (tendsto_add_atTop_nat m₁), hdyad_eq, hsp_eq, hsc_pos, fun m ↦ ?_⟩
  have hAG_eq : β_cross / c₁_G + (m : ℝ) * Real.log 2 = A_G (m + m₁) := by
    dsimp only [β_cross, β_cand, A_G]
    rw [hsl_eq, Nat.cast_add]
    have hc1G_ne := hc1G_pos.ne'
    field_simp [hc1G_ne, hrK_ne]
    ring
  unfold twoLoopBetaSchedule faithfulTwoLoopBetaSchedule
  dsimp only [δβ_G, seq, A_F]
  have hlhs : r_K * (β_cross + (m : ℝ) * (oneLoopBetaSlope4D G L * Real.log 2) +
      oneLoopBetaSlope4D G L * (51 / 121 : ℝ) *
        Real.log (β_cross / oneLoopBetaSlope4D G L + (m : ℝ) * Real.log 2) +
      (δβ_sc (m + m₁) / r_K + c₁_G * (51 / 121 : ℝ) *
        (Real.log (β_sc₀ / c₁_F + ((m + m₁ : ℕ) : ℝ) * Real.log 2) -
          Real.log (A_G (m + m₁))))) + Δβ_1loop =
      β_sc₀ + ((m + m₁ : ℕ) : ℝ) * (faithfulOneLoopSlope F_sc * Real.log 2) +
        faithfulOneLoopSlope F_sc * (51 / 121 : ℝ) *
          Real.log (β_sc₀ / faithfulOneLoopSlope F_sc + ((m + m₁ : ℕ) : ℝ) * Real.log 2) +
        δβ_sc (m + m₁) := by
    change r_K * (β_cross + (m : ℝ) * (c₁_G * Real.log 2) +
        c₁_G * (51 / 121 : ℝ) * Real.log (β_cross / c₁_G + (m : ℝ) * Real.log 2) +
        (δβ_sc (m + m₁) / r_K + c₁_G * (51 / 121 : ℝ) *
          (Real.log (β_sc₀ / c₁_F + ((m + m₁ : ℕ) : ℝ) * Real.log 2) -
            Real.log (A_G (m + m₁))))) + Δβ_1loop =
        β_sc₀ + ((m + m₁ : ℕ) : ℝ) * (c₁_F * Real.log 2) +
          c₁_F * (51 / 121 : ℝ) *
            Real.log (β_sc₀ / c₁_F + ((m + m₁ : ℕ) : ℝ) * Real.log 2) +
          δβ_sc (m + m₁)
    rw [hAG_eq]
    dsimp only [β_cross, β_cand]
    rw [hsl_eq, Nat.cast_add]
    field_simp [hrK_ne]
    ring
  exact hlhs

private lemma pow_add_one_ge_pow_add_one {c : ℝ} (hc : 0 ≤ c) :
    ∀ {k : ℕ}, 1 ≤ k → c ^ k + 1 ≤ (c + 1) ^ k
  | 0, hk => absurd hk (by norm_num)
  | 1, _ => by ring_nf; exact le_rfl
  | j + 2, _ => by
      have ih := pow_add_one_ge_pow_add_one hc (Nat.succ_pos j)
      calc c ^ (j + 2) + 1
          ≤ c ^ (j + 2) + c ^ (j + 1) + c + 1 := by
            have h1 : 0 ≤ c ^ (j + 1) := pow_nonneg hc _
            linarith
        _ = (c ^ (j + 1) + 1) * (c + 1) := by ring
        _ ≤ (c + 1) ^ (j + 1) * (c + 1) :=
            mul_le_mul_of_nonneg_right ih (by linarith)
        _ = (c + 1) ^ (j + 2) := by ring

/-- **`QMTD4c-1` (`quotient_hoffB_and_schwinger_of_cover_and_siteCorr_diff`):**
    Given `hoffB_sc` on `(G_sc, F_sc)` with `1 ≤ C₀_sc` and `hsite_diff_ge2` ONLY for `2 ≤ k` on
    separated quarter-box shells, proves BOTH `hoffB` on `(G, L.carrier.wilsonPlaq)` with
    `C₀_G := C₀_sc + 1` AND full off-diagonal `latticeSchwinger` convergence `hschw_diff` across
    all `n : ℕ` (`k = 0, 1` hold identically with zero remainder by `QMTD4a`). -/
theorem quotient_hoffB_and_schwinger_of_cover_and_siteCorr_diff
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
    (a_lat : ℕ → ℝ) (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    (β_G Z_G β_sc Z_sc : ℕ → ℝ)
    {C₀_sc : ℝ} (hC₀_sc : 1 ≤ C₀_sc)
    (hoffB_sc : ∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((N_lat m : ℝ) * a_lat m / 4) →
        |siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (N_lat m)) (a_lat m)
          (faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m) (cube4 (N_lat m))) k y| ≤
          C₀_sc ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3))))
    (hsite_diff_ge2 : ∀ {k : ℕ}, 2 ≤ k → ∀ {δ : ℝ}, 0 < δ →
      ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
          y ∈ ballN k ((N_lat m : ℝ) * a_lat m / 4) →
          |siteCorr L.carrier.wilsonPlaq (β_G m) (cube4 (N_lat m)) (a_lat m)
              (rescaledCubeField L.carrier (Z_G m) (β_G m) (cube4 (N_lat m))) k y -
            siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (N_lat m)) (a_lat m)
              (faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m) (cube4 (N_lat m))) k y| ≤
            ε_seq m) :
    1 ≤ C₀_sc + 1 ∧
    (∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((N_lat m : ℝ) * a_lat m / 4) →
        |siteCorr L.carrier.wilsonPlaq (β_G m) (cube4 (N_lat m)) (a_lat m)
          (rescaledCubeField L.carrier (Z_G m) (β_G m) (cube4 (N_lat m))) k y| ≤
          (C₀_sc + 1) ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) ∧
    (∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        latticeSchwinger L.carrier.wilsonPlaq (β_G m) (cube4 (N_lat m)) (a_lat m)
            (rescaledCubeField L.carrier (Z_G m) (β_G m) (cube4 (N_lat m))) n F_s.1 -
          latticeSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 (N_lat m)) (a_lat m)
            (faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m) (cube4 (N_lat m))) n F_s.1)
        atTop (𝓝 0)) := by
  have hC₀_G : 1 ≤ C₀_sc + 1 := by linarith
  -- Full hsite_diff across ALL k : ℕ (using QMTD4a for k = 0, 1)
  have hsite_all : ∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
          (∀ i : Fin k, euclidNormSq4 (y i) ≤ ((N_lat m : ℝ) * a_lat m / 4) ^ 2) →
          |siteCorr L.carrier.wilsonPlaq (β_G m) (cube4 (N_lat m)) (a_lat m)
              (rescaledCubeField L.carrier (Z_G m) (β_G m) (cube4 (N_lat m))) k y -
            siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (N_lat m)) (a_lat m)
              (faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m) (cube4 (N_lat m))) k y| ≤
            ε_seq m := by
    intro k δ hδ
    match k with
    | 0 =>
        refine ⟨fun _ ↦ 0, tendsto_const_nhds, Filter.Eventually.of_forall fun m y _ _ ↦ ?_⟩
        have heq := (siteCorr_quotient_eq_cover_at_zero_and_one F_sc L
          (Z_G m) (β_G m) (Z_sc m) (β_sc m) (a_lat m) (cube4 (N_lat m)) y (fun _ ↦ 0)).2.2.2.2.1
        rw [heq, sub_self, abs_zero]
    | 1 =>
        refine ⟨fun _ ↦ 0, tendsto_const_nhds, Filter.Eventually.of_forall fun m y _ _ ↦ ?_⟩
        have heq := (siteCorr_quotient_eq_cover_at_zero_and_one F_sc L
          (Z_G m) (β_G m) (Z_sc m) (β_sc m) (a_lat m) (cube4 (N_lat m))
          (fun i ↦ Fin.elim0 i) y).2.2.2.2.2
        rw [heq, sub_self, abs_zero]
    | j + 2 =>
        exact hsite_diff_ge2 (by omega) hδ
  -- Prove hoffB on G with C₀_G = C₀_sc + 1
  have hoffB_G : ∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((N_lat m : ℝ) * a_lat m / 4) →
        |siteCorr L.carrier.wilsonPlaq (β_G m) (cube4 (N_lat m)) (a_lat m)
          (rescaledCubeField L.carrier (Z_G m) (β_G m) (cube4 (N_lat m))) k y| ≤
          (C₀_sc + 1) ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3))) := by
    intro k δ hδ
    match k with
    | 0 =>
        refine Filter.Eventually.of_forall fun m y _ _ ↦ ?_
        have h0 := (siteCorr_rescaledCubeField_zero_and_one L.carrier
          (Z_G m) (β_G m) (a_lat m) (cube4 (N_lat m)) y (fun _ ↦ 0)).1
        rw [h0, abs_one]
        simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, one_pow, one_mul, Int.ofNat_zero,
          mul_zero, zero_add]
        have hz_nn : (0 : ℝ) ≤ δ ^ (-(3 : ℤ)) := zpow_nonneg hδ.le _
        linarith
    | 1 =>
        refine Filter.Eventually.of_forall fun m y _ _ ↦ ?_
        have h1 := (siteCorr_rescaledCubeField_zero_and_one L.carrier
          (Z_G m) (β_G m) (a_lat m) (cube4 (N_lat m)) (fun i ↦ Fin.elim0 i) y).2
        rw [h1, abs_zero]
        have hz_nn : (0 : ℝ) ≤ δ ^ (-(4 * ((1 : ℕ) : ℤ) + 3)) := zpow_nonneg hδ.le _
        positivity
    | j + 2 =>
        set k' : ℕ := j + 2
        obtain ⟨ε_seq, hε_zero, hev_diff⟩ := hsite_diff_ge2 (k := k') (by omega) hδ
        have hev_le1 : ∀ᶠ m : ℕ in atTop, ε_seq m ≤ 1 :=
          hε_zero.eventually (eventually_le_nhds one_pos)
        filter_upwards [hoffB_sc k' hδ, hev_diff, hev_le1] with m hm_sc hm_diff hm_le1 y hy_sh hy_bl
        have hfac_ge1 : (1 : ℝ) ≤ (Nat.factorial k' : ℝ) ^ 2 := by
          have hfp : (1 : ℝ) ≤ (Nat.factorial k' : ℝ) := by
            exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos k')
          nlinarith
        have hsh_ge1 : (1 : ℝ) ≤ 1 + δ ^ (-(4 * (k' : ℤ) + 3)) := by
          have hz_nn : (0 : ℝ) ≤ δ ^ (-(4 * (k' : ℤ) + 3)) := zpow_nonneg hδ.le _
          linarith
        let F_k : ℝ := (Nat.factorial k' : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k' : ℤ) + 3)))
        have hFk_ge1 : 1 ≤ F_k := by dsimp [F_k]; nlinarith
        have hpow_ge : C₀_sc ^ k' + 1 ≤ (C₀_sc + 1) ^ k' :=
          pow_add_one_ge_pow_add_one (by linarith) (by omega)
        set cG := siteCorr L.carrier.wilsonPlaq (β_G m) (cube4 (N_lat m)) (a_lat m)
          (rescaledCubeField L.carrier (Z_G m) (β_G m) (cube4 (N_lat m))) k' y
        set cSc := siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (N_lat m)) (a_lat m)
          (faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m) (cube4 (N_lat m))) k' y
        have htri : |cG| ≤ |cSc| + |cG - cSc| := by
          have hid : cG = cSc + (cG - cSc) := by ring
          calc |cG| = |cSc + (cG - cSc)| := congrArg abs hid
            _ ≤ |cSc| + |cG - cSc| := abs_add_le _ _
        have hsc_le : |cSc| ≤ C₀_sc ^ k' * F_k :=
          (hm_sc y hy_sh hy_bl).trans_eq (by dsimp [F_k]; ring)
        have hdiff_le : |cG - cSc| ≤ 1 := (hm_diff y hy_sh hy_bl).trans hm_le1
        calc |cG| ≤ C₀_sc ^ k' * F_k + 1 := htri.trans (add_le_add hsc_le hdiff_le)
          _ ≤ C₀_sc ^ k' * F_k + 1 * F_k := by linarith
          _ = (C₀_sc ^ k' + 1) * F_k := by ring
          _ ≤ (C₀_sc + 1) ^ k' * F_k := mul_le_mul_of_nonneg_right hpow_ge (by linarith)
          _ = (C₀_sc + 1) ^ k' * (Nat.factorial k' : ℝ) ^ 2 *
                (1 + δ ^ (-(4 * (k' : ℤ) + 3))) := by dsimp [F_k]; ring
  exact ⟨hC₀_G, hoffB_G,
    schwinger_diff_tendsto_zero_of_shell_siteCorr_diff
      L.carrier.wilsonPlaq F_sc.wilsonPlaq N_lat a_lat hIR β_G β_sc
      (fun m ↦ rescaledCubeField L.carrier (Z_G m) (β_G m) (cube4 (N_lat m)))
      (fun m ↦ faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m) (cube4 (N_lat m)))
      hsite_all⟩

/-- **`QMTD4c-2` (`quotient_unpacked_continuum_tuple_of_cover_hoffB_and_siteCorr_diff_general`):**
    Upgrades `quotient_unpacked_continuum_tuple_of_general_cover_schedule` (`CQL3-gen`) so that
    `hoffB` is required **only on the cover `(G_sc, F_sc)`** (`hoffB_sc` with `1 ≤ C₀_sc`,
    producing `OffDiagLimitLaws (C₀_sc + 1) S` on `(G, L)`) and `hschw_diff` is replaced by
    `hsite_diff_ge2` for `2 ≤ k` along any positive cover schedule `β_sc : ℕ → ℝ`. -/
theorem quotient_unpacked_continuum_tuple_of_cover_hoffB_and_siteCorr_diff_general
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_cross : ℝ} (hβc : 2 * oneLoopBetaSlope4D G L ≤ β_cross)
    {δβ : ℕ → ℝ} (hδ_lo : ∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m)
    (hδ_zero : Tendsto δβ atTop (𝓝 0))
    (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop)
    (β_sc : ℕ → ℝ) (hβ_sc_pos : ∀ m : ℕ, 0 < β_sc m)
    (Z_sc : ℕ → ℝ)
    (hcold_sc : ∀ m : ℕ,
      swapDefect4D G_sc F_sc.wilsonPlaq (β_sc m) (dyadicConfBase M₀ m) ≤ 1 / 80)
    (hdecay_sc : ∀ p : ℕ, Tendsto
      (fun m : ℕ ↦ (17 / 20 : ℝ) ^ (2 ^ K m) * (1 + |Z_sc m|) ^ p)
      atTop (𝓝 0))
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0)
    {v₀ : ℝ} (hv₀ : 0 < v₀)
    (hv_floor_sc : ∀ᶠ m : ℕ in atTop,
      v₀ ≤ (Z_sc m) ^ 2 *
        latVar F_sc.wilsonPlaq (β_sc m)
          (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
          (plaqCubeCellField F_sc.wilsonPlaq) R hR t₀ ht₀ f hf_bdd hf_pos)
    (C₀_sc : ℝ) (hC₀_sc : 1 ≤ C₀_sc)
    (hoffB_sc : ∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((twoLoopTorusSide M₀ K m : ℝ) * twoLoopSpacing ℓ_conf M₀ m / 4) →
        |siteCorr F_sc.wilsonPlaq (β_sc m)
          (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
          (faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m)
            (cube4 (twoLoopTorusSide M₀ K m))) k y| ≤
          C₀_sc ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3))))
    (hrot_sc : ∀ (k : ℕ) (F_s : OffDiagSchwartzSubmodule k),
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
        atTop (𝓝 0))
    (T₀ : SeparatedTestQuadruple4D) {δ4 : ℝ} (hδ4 : 0 < δ4)
    (hUrsell4_lb_sc : ∀ᶠ m : ℕ in atTop,
      δ4 ≤ ‖ursellCumulant4
        (faithfulRescaledCubeFam F_sc (twoLoopTorusSide M₀ K) (twoLoopSpacing ℓ_conf M₀)
          β_sc Z_sc m) T₀‖)
    (hsite_diff_ge2 : ∀ {k : ℕ}, 2 ≤ k → ∀ {δ : ℝ}, 0 < δ →
      ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
          y ∈ ballN k ((twoLoopTorusSide M₀ K m : ℝ) * twoLoopSpacing ℓ_conf M₀ m / 4) →
          |siteCorr L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
              (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
              (rescaledCubeField L.carrier
                (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
                (twoLoopBetaSchedule G L β_cross δβ m)
                (cube4 (twoLoopTorusSide M₀ K m))) k y -
            siteCorr F_sc.wilsonPlaq (β_sc m)
              (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
              (faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m)
                (cube4 (twoLoopTorusSide M₀ K m))) k y| ≤ ε_seq m) :
    let Λ_YM := transmutedLambdaYM G L ℓ_conf M₀ β_cross
    0 < Λ_YM ∧
    ∃ (ν : ℕ → ℕ), StrictMono ν ∧
      let N'_lat := fun k : ℕ ↦ twoLoopTorusSide M₀ K (ν k)
      let a'_lat := fun k : ℕ ↦ twoLoopSpacing ℓ_conf M₀ (ν k)
      let β'_lat := fun k : ℕ ↦ twoLoopBetaSchedule G L β_cross δβ (ν k)
      let Z'_lat := fun k : ℕ ↦
        canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) (ν k)
      ∃ (_hN'_pos : ∀ k : ℕ, 0 < N'_lat k),
        let φ_res : ∀ k : ℕ,
            Site4D (cube4 (N'_lat k)) → (Link4D (cube4 (N'_lat k)) → G) → ℝ :=
          fun k ↦ rescaledCubeField L.carrier (Z'_lat k) (β'_lat k) (cube4 (N'_lat k))
        (∀ k : ℕ, 0 < a'_lat k) ∧
        Tendsto a'_lat atTop (𝓝 0) ∧
        Tendsto (fun k : ℕ ↦ (N'_lat k : ℝ) * a'_lat k) atTop atTop ∧
        (∀ k : ℕ, 0 < β'_lat k) ∧
        Tendsto β'_lat atTop atTop ∧
        (∀ (k : ℕ) (x : Site4D (cube4 (N'_lat k)))
          (g : Site4D (cube4 (N'_lat k)) → G) (U : Link4D (cube4 (N'_lat k)) → G),
          φ_res k x (fun e ↦ g e.1 * U e * (g (e.1 + Pi.single e.2 1))⁻¹) = φ_res k x U) ∧
        (∀ (k : ℕ) (x v : Site4D (cube4 (N'_lat k))) (U : Link4D (cube4 (N'_lat k)) → G),
          φ_res k (x + v) (shiftConfig v U) = φ_res k x U) ∧
        Tendsto (fun k : ℕ ↦ ((1 : ℕ) : ℝ) * a'_lat k) atTop (𝓝 0) ∧
        (∀ (k : ℕ) (x : Site4D (cube4 (N'_lat k))) (U V : Link4D (cube4 (N'_lat k)) → G),
          (∀ e : Link4D (cube4 (N'_lat k)), SiteNear4D (cube4 (N'_lat k)) 1 x e.1 → U e = V e) →
          φ_res k x U = φ_res k x V) ∧
        (∀ (k : ℕ) (x : Site4D (cube4 (N'_lat k))), Continuous (φ_res k x)) ∧
        Tendsto
          (fun k : ℕ ↦
            β'_lat k -
              oneLoopBetaSlope4D G L * Real.log (1 / (Λ_YM * a'_lat k)) -
              oneLoopBetaSlope4D G L *
                (Hyperbaino.ymBeta1 (L.quotientDatum.root.dualCoxeter : ℝ) /
                  (2 * Hyperbaino.ymBeta0 (L.quotientDatum.root.dualCoxeter : ℝ) ^ 2)) *
                Real.log (Real.log (1 / (Λ_YM * a'_lat k))))
          atTop (𝓝 0) ∧
        Tendsto (fun k : ℕ ↦ β'_lat k / Real.log (1 / a'_lat k))
          atTop (𝓝 (oneLoopBetaSlope4D G L)) ∧
        ∃ (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
          (hlaws : OffDiagLimitLaws (C₀_sc + 1) S),
          (∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
            Tendsto (fun k : ℕ ↦
              latticeSchwinger L.carrier.wilsonPlaq (β'_lat k)
                (cube4 (N'_lat k)) (a'_lat k) (φ_res k) n F_s.1)
              atTop (𝓝 (S n F_s))) ∧
          (∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
            Tendsto (fun k : ℕ ↦
              latticeSchwinger F_sc.wilsonPlaq (β_sc (ν k))
                (cube4 (N'_lat k)) (a'_lat k)
                (faithfulRescaledCubeField F_sc (Z_sc (ν k)) (β_sc (ν k))
                  (cube4 (N'_lat k))) n F_s.1)
              atTop (𝓝 (S n F_s))) ∧
          (∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F_s : OffDiagSchwartzSubmodule n),
            S n (offDiagO4N n Q F_s) = S n F_s) ∧
          (∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
            (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0) ∧
          EuclideanFields S ((C₀_sc + 1) * (2 ^ 16 * Real.pi ^ 4)) 8 ∧
          Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag (hlaws.osHyp (by linarith)))
            (Real.log (20 / 17) / ℓ_conf) ∧
          (∀ f₁ : OffDiagSchwartzSubmodule 1, S 1 f₁ = 0 * (∫ x : SpacetimeN 1, f₁.1 x)) ∧
          (∃ T_u : SeparatedTestQuadruple4D, ursellCumulant4 S T_u ≠ 0) ∧
          Nonempty (GroundedYangMills4D G L) := by
  have hM₀_pos : 0 < M₀ := Nat.pos_of_ne_zero (NeZero.ne M₀)
  have hIR := (twoLoopTorusSide_physical_ir hℓ hM₀_pos hK_top).2
  obtain ⟨hC₀_G, hoffB_G, hschw_diff⟩ :=
    quotient_hoffB_and_schwinger_of_cover_and_siteCorr_diff F_sc L
      (twoLoopTorusSide M₀ K) (twoLoopSpacing ℓ_conf M₀) hIR
      (fun m ↦ twoLoopBetaSchedule G L β_cross δβ m)
      (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀))
      β_sc Z_sc hC₀_sc hoffB_sc hsite_diff_ge2
  exact quotient_unpacked_continuum_tuple_of_general_cover_schedule F_sc L hℓ hβc hδ_lo hδ_zero
    K hK_top β_sc hβ_sc_pos Z_sc hcold_sc hdecay_sc R hR t₀ ht₀ f hf_bdd hf_pos hv₀ hv_floor_sc
    (C₀_sc + 1) hC₀_G hoffB_G hrot_sc T₀ hδ4 hUrsell4_lb_sc hschw_diff

/-- **`QMTD4c-3` (`groundedYangMills4D_of_cover_hoffB_and_siteCorr_diff`):**
    Projection onto `0 < transmutedLambdaYM G L ℓ_conf M₀ β_cross` and
    `Nonempty (GroundedYangMills4D G L)` under cover-only `hoffB_sc` (`1 ≤ C₀_sc`) and `2 ≤ k`
    shell `siteCorr` convergence `hsite_diff_ge2` along any positive cover schedule `β_sc`. -/
theorem groundedYangMills4D_of_cover_hoffB_and_siteCorr_diff
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_cross : ℝ} (hβc : 2 * oneLoopBetaSlope4D G L ≤ β_cross)
    {δβ : ℕ → ℝ} (hδ_lo : ∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m)
    (hδ_zero : Tendsto δβ atTop (𝓝 0))
    (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop)
    (β_sc : ℕ → ℝ) (hβ_sc_pos : ∀ m : ℕ, 0 < β_sc m)
    (Z_sc : ℕ → ℝ)
    (hcold_sc : ∀ m : ℕ,
      swapDefect4D G_sc F_sc.wilsonPlaq (β_sc m) (dyadicConfBase M₀ m) ≤ 1 / 80)
    (hdecay_sc : ∀ p : ℕ, Tendsto
      (fun m : ℕ ↦ (17 / 20 : ℝ) ^ (2 ^ K m) * (1 + |Z_sc m|) ^ p)
      atTop (𝓝 0))
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0)
    {v₀ : ℝ} (hv₀ : 0 < v₀)
    (hv_floor_sc : ∀ᶠ m : ℕ in atTop,
      v₀ ≤ (Z_sc m) ^ 2 *
        latVar F_sc.wilsonPlaq (β_sc m)
          (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
          (plaqCubeCellField F_sc.wilsonPlaq) R hR t₀ ht₀ f hf_bdd hf_pos)
    (C₀_sc : ℝ) (hC₀_sc : 1 ≤ C₀_sc)
    (hoffB_sc : ∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((twoLoopTorusSide M₀ K m : ℝ) * twoLoopSpacing ℓ_conf M₀ m / 4) →
        |siteCorr F_sc.wilsonPlaq (β_sc m)
          (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
          (faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m)
            (cube4 (twoLoopTorusSide M₀ K m))) k y| ≤
          C₀_sc ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3))))
    (hrot_sc : ∀ (k : ℕ) (F_s : OffDiagSchwartzSubmodule k),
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
        atTop (𝓝 0))
    (T₀ : SeparatedTestQuadruple4D) {δ4 : ℝ} (hδ4 : 0 < δ4)
    (hUrsell4_lb_sc : ∀ᶠ m : ℕ in atTop,
      δ4 ≤ ‖ursellCumulant4
        (faithfulRescaledCubeFam F_sc (twoLoopTorusSide M₀ K) (twoLoopSpacing ℓ_conf M₀)
          β_sc Z_sc m) T₀‖)
    (hsite_diff_ge2 : ∀ {k : ℕ}, 2 ≤ k → ∀ {δ : ℝ}, 0 < δ →
      ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
          y ∈ ballN k ((twoLoopTorusSide M₀ K m : ℝ) * twoLoopSpacing ℓ_conf M₀ m / 4) →
          |siteCorr L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
              (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
              (rescaledCubeField L.carrier
                (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
                (twoLoopBetaSchedule G L β_cross δβ m)
                (cube4 (twoLoopTorusSide M₀ K m))) k y -
            siteCorr F_sc.wilsonPlaq (β_sc m)
              (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
              (faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m)
                (cube4 (twoLoopTorusSide M₀ K m))) k y| ≤ ε_seq m) :
    0 < transmutedLambdaYM G L ℓ_conf M₀ β_cross ∧
    Nonempty (GroundedYangMills4D G L) := by
  obtain ⟨hΛ, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hG⟩ :=
    quotient_unpacked_continuum_tuple_of_cover_hoffB_and_siteCorr_diff_general F_sc L
      hℓ hβc hδ_lo hδ_zero K hK_top β_sc hβ_sc_pos Z_sc hcold_sc hdecay_sc R hR t₀ ht₀ f
      hf_bdd hf_pos hv₀ hv_floor_sc C₀_sc hC₀_sc hoffB_sc hrot_sc T₀ hδ4 hUrsell4_lb_sc
      hsite_diff_ge2
  exact ⟨hΛ, hG.2⟩

end HasenfratzReindexingAndQuotientHoffB

end

end Aperanton.QuotientMonopoleAndTwistDecoupling4D
