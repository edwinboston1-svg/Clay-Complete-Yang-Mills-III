/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.QuotientContinuumUniversality4D

/-!
# Relative 4-Cube Cohomology `H^2(I^4, ∂I^4; A) = 0`, `SO(3)` Physical-Volume Peierls Foil,
# Makeenko–Polikarpov Quartic Vertex, and Two-Bridge Quotient `siteCorr` Transfer in 4D
(`Aperanton.QuotientTwoBridgeCorrelator4D`)

Serves `DOCS/III-WALL5-QUOTIENT-TWIST-DECOUPLING-AND-MULTICHANNEL-DISCHARGE-4D-PREREGISTRATION.md`,
Section 10 (staked at `7c3fdb2d85`, strictly before any line of this file or its probes).

## What this file proves

1. **Section 1 (`QTBC1`, Relative Cellular Cohomology `H^2(I^4, ∂I^4; A) = 0` & Relative Box
   Conditional Haar Invariance):**
   - `relBoxLinkPred`, `relBoxPlaqPred`, `relBoxCubePred`, `plaqEdgeLink`: defines the relative
     interior 1-cells, 2-cells, and 3-cells of the shifted 4-cube `z₀ + [0, L]^4` inside `cube4 M`
     for `2 ≤ L` and `L + 2 ≤ M`.
   - `QTBC1a` (`plaq_touches_relBoxLink_iff_relBoxPlaq`): proves for `2 ≤ L` and `L + 2 ≤ M` that a
     plaquette `p : Plaquette4D (cube4 M)` has at least one boundary link in
     `relBoxLinkPred M L z₀` if and only if `relBoxPlaqPred M L z₀ p` holds (zero half-boundary
     collar plaquettes).
   - `QTBC1b` (`relBox_H2_exact`): proves over any `AddCommGroup A` via an explicit two-stage
     Finset telescoping homotopy that whenever `2 ≤ L`, `L + 2 ≤ M`, `ω` vanishes outside
     `relBoxPlaqPred M L z₀`, and `torusD2 (cube4 M) A ω` vanishes on `relBoxCubePred M L z₀`,
     there exists `η : Link4D (cube4 M) → A` vanishing outside `relBoxLinkPred M L z₀` with
     `torusD1 (cube4 M) A η = ω` across all `Plaquette4D (cube4 M)`.
   - `QTBC1c` (`relBoxCondExpect_quotient_sub_sheetTamed_le`): combines `QTBC1a`, `QTBC1b`,
     `QMTD2a`, `QMTD2b`, and interior `1`-cochain Haar invariance on `relBoxLinkPred M L z₀` to
     bound `|relBoxCondExpect (L.carrier.wilsonPlaq ∘ π_G) ... W - relBoxCondExpect
     (sheetTamedCoverPlaq ...) ... W|` by `4 * B_Φ * (relBoxCondProbLF ... W + 6 * (L : ℝ)^4 *
     |π.ker| * exp(-α * (δ_Z / 2)))` for every `0 < β`, `0 ≤ α`, and every boundary configuration
     `W` (with zero center-sheet assumption on `W`).
2. **Section 2 (`QTBC2`, `SO(3)` Physical-Volume Peierls Divergence Foil & Free `α` Schedule):**
   - `QTBC2a` (`so3_twoLoop_physical_volume_peierls_diverges_foil`): proves on
     `so3IsCompactConnectedSimpleLieGroup` (`killingRatio = 1`, `oneLoopDyadicStep4D =
     11 * log 2 / (24 * π²)`) that `(twoLoopSpacing ℓ_conf M₀ m)⁻⁴ * exp(-24 * β_G(m)) → +∞` as
     `m → ∞`, refuting unsubtracted physical-volume union bounds over lattice defects on `SO(3)`.
   - `QTBC2b` (`free_alpha_schedule_beats_all_polynomial_scales`): proves that setting
     `α_m := (2 / δ_Z) * ((q : ℝ) * |log(a_lat m)| + m)` drives
     `(a_lat m) ^ (-(q : ℤ)) * exp(-(α_m * (δ_Z / 2))) → 0` for all `q : ℕ`.
3. **Section 3 (`QTBC3`, Makeenko–Polikarpov Quartic Lie-Algebra Vertex & 4D Curl Trace Identity):**
   - `QTBC3a` (`matched_wilsonAction_quartic_vertex_and_sixth_order_rem`): refines `QCU5` using
     skew-Hermitian odd-power trace vanishing (`Re Tr(X^3) = Re Tr(X^5) = 0`) to isolate the exact
     `(1 / 24) * (r_K * Re Tr(X^4) - Re Tr((Φ X)^4))` Makeenko–Polikarpov / Hasenfratz–Hasenfratz
     quartic action vertex up to an explicit `O(frobNorm X.1 ^ 6)` remainder for `frobNorm X.1 ≤ 1`.
   - `QTBC3b` (`hyperoctahedral_plaquette_curl_trace_sum_eq_three`): proves that for every
     `k : Fin 4 → ℝ` with `∑ ρ : Fin 4, (k ρ) ^ 2 ≠ 0`, summing
     `((k p.1.1) ^ 2 + (k p.1.2) ^ 2) / ∑ ρ : Fin 4, (k ρ) ^ 2` over all `6` planes `p : Plane4D`
     equals `3` identically (`3 / 6 = 1 / 2` per plaquette).
4. **Section 4 (`QTBC4`, Thick-Annulus Collar-Oscillation Bound, Faithful Self-Consistency, &
   Two-Bridge `siteCorr` Weld):**
   - `QTBC4a` (`annulusCondCentred_add_const_and_collar_oscillation_le`): proves `centred` and
     `annulusCondCentred` invariance under `ψ' z U := ψ z U + c₀`, and bounds
     `|annulusCondCentred ... W| ≤ ω_col` under pairwise boundary oscillation `≤ ω_col`.
   - `QTBC4b` (`faithful_carrier_self_quotient_transfer_exact` &
     `twoBridge_quotient_shell_transfer`): proves exact zero-defect transfer (`Δβ_1loop = 0`,
     `ε_seq = 0`) for any faithful carrier moved across a Haar-preserving topological-group
     isomorphism, and welds Bridge I (`(G, L.carrier, β_G) ↔ (G_sc, sheetTamedCoverPlaq, β_G)`) +
     Bridge II (`(G_sc, sheetTamedCoverPlaq, β_G) ↔ (G_sc, F_sc.wilsonPlaq, r_K * β_G + Δβ_1loop)`)
     into the `2 ≤ n` quarter-box shell `siteCorr` convergence for general central covers.

## What this file does not prove

* For non-trivial central quotients (`pi1Order ≥ 2`) or distinct representation pairs
  `(F_sc, L.carrier)`, `twoBridge_quotient_shell_transfer` takes the non-abelian curved-background
  Bridge-I and Bridge-II shell-difference bounds as explicit hypotheses; only
  `faithful_carrier_self_quotient_transfer_exact` (`Δβ_1loop = 0`, `ρ = 1`) is unconditional on the
  `siteCorr` shell difference.
* `(UNB)` is not proved. The four-dimensional continuum gap is not proved.

## Attribution (W = 0)

Relative cellular cohomology `H^2(I^4, ∂I^4) = 0`, Mack–Petkova / Tomboulis–Yaffe center-sheet
bounds, and Makeenko–Polikarpov (1982) / Hasenfratz–Hasenfratz (1980) 1-loop representation shifts
carry `W = 0` as classical techniques; the explicit Finset relative homotopy, boundary-sheet-blind
coset bound, quantitative `SO(3)` two-loop union-bound foil, and Lean 4 kernel proofs are earned
here.
-/

set_option autoImplicit false

namespace Aperanton.QuotientTwoBridgeCorrelator4D

open Filter Set Topology MeasureTheory Matrix Finset
open scoped Matrix InnerProductSpace
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.ClaySpecLatticeVariance4D Aperanton.OffDiagOSDatum
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.ClaySpecCompactness4D
open Aperanton.RescaledOffDiagShellBound4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.RescaledScheduleGroundedBridge4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.ShortDistanceVarianceFloor4D Aperanton.UVOctaveScales4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.FaithfulRescaledCubeField4D
open Aperanton.MonopoleFreeOpenCylinder4D
  (Plane4D Cube4D torusD1 torusD2 torusD2_comp_torusD1)
open Aperanton.TorusH2ExactClassification4D
open Aperanton.QuotientCoverAndUVEquiv4D Aperanton.CentralQuotientLocalEquiv4D
open Aperanton.QuotientMonopoleAndTwistDecoupling4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.QuotientContinuumUniversality4D
open Aperanton.ClayCompleteJaffeWittenTarget4D

noncomputable section

/-!
## Section 1 (`QTBC1`): Relative Cellular Cohomology `H^2(I^4, ∂I^4; A) = 0` & Relative Box
Conditional Haar Invariance
-/

section RelativeBoxH2AndConditionalMonopoleBound

@[instance_reducible]
private instance instCentralKerCommGroup {G_sc H : Type*} [Group G_sc] [Group H]
    {π : G_sc →* H} [h : Fact (π.ker ≤ Subgroup.center G_sc)] : CommGroup π.ker :=
  centralKerCommGroup π h.out

/-- Relative coordinate `(x μ - z₀ μ).val : ℕ` of site `x` relative to basepoint `z₀` on
    `cube4 M`. -/
def relCoord {M : ℕ} (z₀ x : Site4D (cube4 M)) (μ : Fin 4) : ℕ :=
  (x μ - z₀ μ).val

/-- Relative interior 1-cells of `z₀ + [0, L]^4`: `relCoord < L` along the link axis `e.2` and
    `0 < relCoord < L` along all three transverse axes `ρ ≠ e.2`. -/
def relBoxLinkPred (M L : ℕ) (z₀ : Site4D (cube4 M)) (e : Link4D (cube4 M)) : Prop :=
  relCoord z₀ e.1 e.2 < L ∧
    ∀ ρ : Fin 4, ρ ≠ e.2 → 0 < relCoord z₀ e.1 ρ ∧ relCoord z₀ e.1 ρ < L

/-- Relative interior 2-cells of `z₀ + [0, L]^4`: `relCoord < L` along both plaquette axes and
    `0 < relCoord < L` along both transverse axes. -/
def relBoxPlaqPred (M L : ℕ) (z₀ : Site4D (cube4 M)) (p : Plaquette4D (cube4 M)) : Prop :=
  relCoord z₀ p.1 p.2.1.1 < L ∧
    relCoord z₀ p.1 p.2.1.2 < L ∧
    ∀ ρ : Fin 4, ρ ≠ p.2.1.1 → ρ ≠ p.2.1.2 →
      0 < relCoord z₀ p.1 ρ ∧ relCoord z₀ p.1 ρ < L

/-- Relative interior 3-cells of `z₀ + [0, L]^4`: `relCoord < L` along the three cube axes and
    `0 < relCoord < L` along the fourth transverse axis. -/
def relBoxCubePred (M L : ℕ) (z₀ : Site4D (cube4 M)) (c : Cube4D (cube4 M)) : Prop :=
  relCoord z₀ c.1 c.2.1.1 < L ∧
    relCoord z₀ c.1 c.2.1.2.1 < L ∧
    relCoord z₀ c.1 c.2.1.2.2 < L ∧
    ∀ ρ : Fin 4, ρ ≠ c.2.1.1 → ρ ≠ c.2.1.2.1 → ρ ≠ c.2.1.2.2 →
      0 < relCoord z₀ c.1 ρ ∧ relCoord z₀ c.1 ρ < L

/-- The four boundary links of an elementary plaquette `p = (x, a < b)`. -/
def plaqEdgeLink {N : Fin 4 → ℕ} (p : Plaquette4D N) : Fin 4 → Link4D N
  | 0 => (p.1, p.2.1.1)
  | 1 => (shiftSite4D p.1 p.2.1.1, p.2.1.2)
  | 2 => (shiftSite4D p.1 p.2.1.2, p.2.1.1)
  | 3 => (p.1, p.2.1.2)

private lemma zmod_val_add_one_lt_iff {M L : ℕ} (hM : L + 2 ≤ M) (u : ZMod M) :
    (0 < (u + 1).val ∧ (u + 1).val < L) ↔ u.val + 1 < L := by
  have hM_pos : 0 < M := by omega
  have : NeZero M := ⟨hM_pos.ne'⟩
  have hu_lt : u.val < M := ZMod.val_lt u
  by_cases hw : u.val + 1 = M
  · have hu1_zero : u + 1 = 0 := by
      calc u + 1 = (u.val : ZMod M) + 1 := by rw [ZMod.natCast_zmod_val]
        _ = ((u.val + 1 : ℕ) : ZMod M) := by push_cast; rfl
        _ = (M : ZMod M) := by rw [hw]
        _ = 0 := ZMod.natCast_self M
    rw [hu1_zero, ZMod.val_zero]
    omega
  · have hltM : u.val + 1 < M := by omega
    have hval1 : (u + 1).val = u.val + 1 := by
      have hc : u + 1 = ((u.val + 1 : ℕ) : ZMod M) := by
        rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
      rw [hc, ZMod.val_cast_of_lt hltM]
    rw [hval1]
    omega

private lemma cube4_val_cast_of_lt {M : ℕ} (μ : Fin 4) {k : ℕ} (hk : k < M) :
    ((k : ZMod (cube4 M μ)).val) = k :=
  ZMod.val_cast_of_lt hk

private lemma shiftSite4D_val_eq_add_one {M : ℕ} (x : Site4D (cube4 M)) (μ : Fin 4)
    (hlt : (x μ).val + 1 < M) :
    ((shiftSite4D x μ) μ).val = (x μ).val + 1 := by
  have hM_pos : 0 < M := by omega
  have : NeZero M := ⟨hM_pos.ne'⟩
  unfold shiftSite4D
  rw [Function.update_self]
  have hc : x μ + 1 = (((x μ).val + 1 : ℕ) : ZMod (cube4 M μ)) := by
    rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
  rw [hc, cube4_val_cast_of_lt μ hlt]

private lemma relCoord_shiftSite4D_same_lt_iff {M L : ℕ} (hM : L + 2 ≤ M)
    (z₀ x : Site4D (cube4 M)) (μ : Fin 4) :
    (0 < relCoord z₀ (shiftSite4D x μ) μ ∧ relCoord z₀ (shiftSite4D x μ) μ < L) ↔
      relCoord z₀ x μ + 1 < L := by
  unfold relCoord shiftSite4D
  rw [Function.update_self]
  have heq : x μ + 1 - z₀ μ = (x μ - z₀ μ) + 1 := by ring
  rw [heq]
  exact zmod_val_add_one_lt_iff (M := cube4 M μ) hM (x μ - z₀ μ)

private lemma relCoord_shiftSite4D_ne {M : ℕ} (z₀ x : Site4D (cube4 M)) {μ ρ : Fin 4}
    (hne : ρ ≠ μ) :
    relCoord z₀ (shiftSite4D x μ) ρ = relCoord z₀ x ρ := by
  unfold relCoord shiftSite4D
  rw [Function.update_of_ne hne]

/-- **`QTBC1a` (`plaq_touches_relBoxLink_iff_relBoxPlaq` — zero open hypotheses):**
    For `2 ≤ L` and `L + 2 ≤ M`, a plaquette `p : Plaquette4D (cube4 M)` has at least one of its 4
    boundary links in `relBoxLinkPred M L z₀` **if and only if** `relBoxPlaqPred M L z₀ p` holds
    (zero half-boundary collar plaquettes). -/
theorem plaq_touches_relBoxLink_iff_relBoxPlaq
    {M L : ℕ} (hL : 2 ≤ L) (hM : L + 2 ≤ M)
    (z₀ : Site4D (cube4 M)) (p : Plaquette4D (cube4 M)) :
    (∃ i : Fin 4, relBoxLinkPred M L z₀ (plaqEdgeLink p i)) ↔
      relBoxPlaqPred M L z₀ p := by
  rcases p with ⟨x, ⟨⟨a, b⟩, hab⟩⟩
  dsimp only at hab
  have hab_ne : a ≠ b := ne_of_lt hab
  dsimp only [relBoxPlaqPred]
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · -- edge 0: `(x, a)`
      dsimp only [plaqEdgeLink, relBoxLinkPred] at hi
      have hb_in := hi.2 b hab_ne.symm
      refine ⟨hi.1, hb_in.2, fun ρ hρa hρb ↦ hi.2 ρ hρa⟩
    · -- edge 1: `(shiftSite4D x a, b)`
      dsimp only [plaqEdgeLink, relBoxLinkPred] at hi
      rw [relCoord_shiftSite4D_ne z₀ x hab_ne.symm] at hi
      have ha_sh := hi.2 a hab_ne
      rw [relCoord_shiftSite4D_same_lt_iff hM z₀ x a] at ha_sh
      refine ⟨by omega, hi.1, fun ρ hρa hρb ↦ ?_⟩
      have hρ := hi.2 ρ hρb
      rwa [relCoord_shiftSite4D_ne z₀ x hρa] at hρ
    · -- edge 2: `(shiftSite4D x b, a)`
      dsimp only [plaqEdgeLink, relBoxLinkPred] at hi
      rw [relCoord_shiftSite4D_ne z₀ x hab_ne] at hi
      have hb_sh := hi.2 b hab_ne.symm
      rw [relCoord_shiftSite4D_same_lt_iff hM z₀ x b] at hb_sh
      refine ⟨hi.1, by omega, fun ρ hρa hρb ↦ ?_⟩
      have hρ := hi.2 ρ hρa
      rwa [relCoord_shiftSite4D_ne z₀ x hρb] at hρ
    · -- edge 3: `(x, b)`
      dsimp only [plaqEdgeLink, relBoxLinkPred] at hi
      have ha_in := hi.2 a hab_ne
      refine ⟨ha_in.2, hi.1, fun ρ hρa hρb ↦ hi.2 ρ hρb⟩
  · rintro ⟨ha_lt, hb_lt, htrans⟩
    by_cases ha_pos : 0 < relCoord z₀ x a
    · -- `(x, b)` (edge 3) is in `relBoxLinkPred`
      refine ⟨3, ?_⟩
      dsimp only [plaqEdgeLink, relBoxLinkPred]
      refine ⟨hb_lt, fun ρ hρb ↦ ?_⟩
      by_cases hρa : ρ = a
      · subst hρa
        exact ⟨ha_pos, ha_lt⟩
      · exact htrans ρ hρa hρb
    · -- `relCoord z₀ x a = 0 < L - 1`, so `(shiftSite4D x a, b)` (edge 1) is in `relBoxLinkPred`
      have ha0 : relCoord z₀ x a = 0 := by omega
      refine ⟨1, ?_⟩
      dsimp only [plaqEdgeLink, relBoxLinkPred]
      rw [relCoord_shiftSite4D_ne z₀ x hab_ne.symm]
      refine ⟨hb_lt, fun ρ hρb ↦ ?_⟩
      by_cases hρa : ρ = a
      · subst hρa
        rw [relCoord_shiftSite4D_same_lt_iff hM z₀ x ρ]
        omega
      · rw [relCoord_shiftSite4D_ne z₀ x hρa]
        exact htrans ρ hρa hρb

instance instDecidablePredRelBoxLinkPred (M L : ℕ) (z₀ : Site4D (cube4 M)) :
    DecidablePred (relBoxLinkPred M L z₀) := by
  unfold relBoxLinkPred
  infer_instance

instance instDecidablePredRelBoxPlaqPred (M L : ℕ) (z₀ : Site4D (cube4 M)) :
    DecidablePred (relBoxPlaqPred M L z₀) := by
  unfold relBoxPlaqPred
  infer_instance

instance instDecidablePredRelBoxCubePred (M L : ℕ) (z₀ : Site4D (cube4 M)) :
    DecidablePred (relBoxCubePred M L z₀) := by
  unfold relBoxCubePred
  infer_instance

private lemma shiftSite4D_add_right {M : ℕ} (x v : Site4D (cube4 M)) (μ : Fin 4) :
    shiftSite4D (x + v) μ = shiftSite4D x μ + v := by
  ext ρ
  unfold shiftSite4D
  by_cases h : ρ = μ
  · subst h
    simp only [Pi.add_apply, Function.update_self]
    ring
  · simp only [Pi.add_apply, Function.update_of_ne h]

private lemma shiftSite4D_sub_right {M : ℕ} (x v : Site4D (cube4 M)) (μ : Fin 4) :
    shiftSite4D (x - v) μ = shiftSite4D x μ - v := by
  ext ρ
  unfold shiftSite4D
  by_cases h : ρ = μ
  · subst h
    simp only [Pi.sub_apply, Function.update_self]
    ring
  · simp only [Pi.sub_apply, Function.update_of_ne h]

private lemma relCoord_zero_eq_val {M : ℕ} (x : Site4D (cube4 M)) (μ : Fin 4) :
    relCoord 0 x μ = (x μ).val := by
  unfold relCoord
  rw [Pi.zero_apply, sub_zero]

private lemma relCoord_add_base {M : ℕ} (z₀ x : Site4D (cube4 M)) (μ : Fin 4) :
    relCoord z₀ (x + z₀) μ = relCoord 0 x μ := by
  unfold relCoord
  rw [Pi.add_apply, Pi.zero_apply, add_sub_cancel_right, sub_zero]

private lemma relCoord_sub_base {M : ℕ} (z₀ x : Site4D (cube4 M)) (μ : Fin 4) :
    relCoord 0 (x - z₀) μ = relCoord z₀ x μ := by
  unfold relCoord
  rw [Pi.sub_apply, Pi.zero_apply, sub_zero]

private lemma relBoxPlaq_cubeFace_imp_relBoxCube
    {M L : ℕ} (hM : L + 2 ≤ M) (c : Cube4D (cube4 M)) (i : Fin 6)
    (hf : relBoxPlaqPred M L 0 (cubeFacePlaq c i)) :
    relBoxCubePred M L 0 c := by
  rcases c with ⟨x, ⟨⟨p, q, r⟩, ⟨hpq, hqr⟩⟩⟩
  dsimp only at hpq hqr
  have hpr : p < r := hpq.trans hqr
  have hpq_ne : p ≠ q := ne_of_lt hpq
  have hqr_ne : q ≠ r := ne_of_lt hqr
  have hpr_ne : p ≠ r := ne_of_lt hpr
  dsimp only [relBoxCubePred]
  fin_cases i
  · -- face 0: `(x, (p, q))`
    dsimp only [cubeFacePlaq, relBoxPlaqPred] at hf
    have hr := hf.2.2 r hpr_ne.symm hqr_ne.symm
    exact ⟨hf.1, hf.2.1, hr.2, fun ρ hρp hρq _hρr ↦ hf.2.2 ρ hρp hρq⟩
  · -- face 1: `(shiftSite4D x q, (p, r))`
    dsimp only [cubeFacePlaq, relBoxPlaqPred] at hf
    rw [relCoord_shiftSite4D_ne 0 x hpq_ne, relCoord_shiftSite4D_ne 0 x hqr_ne.symm] at hf
    have hq := hf.2.2 q hpq_ne.symm hqr_ne
    rw [relCoord_shiftSite4D_same_lt_iff hM 0 x q] at hq
    refine ⟨hf.1, by omega, hf.2.1, fun ρ hρp hρq hρr ↦ ?_⟩
    have hρ := hf.2.2 ρ hρp hρr
    rwa [relCoord_shiftSite4D_ne 0 x hρq] at hρ
  · -- face 2: `(x, (q, r))`
    dsimp only [cubeFacePlaq, relBoxPlaqPred] at hf
    have hp := hf.2.2 p hpq_ne hpr_ne
    exact ⟨hp.2, hf.1, hf.2.1, fun ρ _hρp hρq hρr ↦ hf.2.2 ρ hρq hρr⟩
  · -- face 3: `(shiftSite4D x r, (p, q))`
    dsimp only [cubeFacePlaq, relBoxPlaqPred] at hf
    rw [relCoord_shiftSite4D_ne 0 x hpr_ne, relCoord_shiftSite4D_ne 0 x hqr_ne] at hf
    have hr := hf.2.2 r hpr_ne.symm hqr_ne.symm
    rw [relCoord_shiftSite4D_same_lt_iff hM 0 x r] at hr
    refine ⟨hf.1, hf.2.1, by omega, fun ρ hρp hρq hρr ↦ ?_⟩
    have hρ := hf.2.2 ρ hρp hρq
    rwa [relCoord_shiftSite4D_ne 0 x hρr] at hρ
  · -- face 4: `(x, (p, r))`
    dsimp only [cubeFacePlaq, relBoxPlaqPred] at hf
    have hq := hf.2.2 q hpq_ne.symm hqr_ne
    exact ⟨hf.1, hq.2, hf.2.1, fun ρ hρp _hρq hρr ↦ hf.2.2 ρ hρp hρr⟩
  · -- face 5: `(shiftSite4D x p, (q, r))`
    dsimp only [cubeFacePlaq, relBoxPlaqPred] at hf
    rw [relCoord_shiftSite4D_ne 0 x hpq_ne.symm, relCoord_shiftSite4D_ne 0 x hpr_ne.symm] at hf
    have hp := hf.2.2 p hpq_ne hpr_ne
    rw [relCoord_shiftSite4D_same_lt_iff hM 0 x p] at hp
    refine ⟨by omega, hf.1, hf.2.1, fun ρ hρp hρq hρr ↦ ?_⟩
    have hρ := hf.2.2 ρ hρq hρr
    rwa [relCoord_shiftSite4D_ne 0 x hρp] at hρ

private lemma relBox_torusD2_global_zero
    {M L : ℕ} (hM : L + 2 ≤ M) {A : Type*} [AddCommGroup A]
    (ω₀ : Plaquette4D (cube4 M) → A)
    (hsupp : ∀ p : Plaquette4D (cube4 M), ¬ relBoxPlaqPred M L 0 p → ω₀ p = 0)
    (hcl : ∀ c : Cube4D (cube4 M), relBoxCubePred M L 0 c → torusD2 (cube4 M) A ω₀ c = 0) :
    ∀ c : Cube4D (cube4 M), torusD2 (cube4 M) A ω₀ c = 0 := by
  intro c
  by_cases hc_in : relBoxCubePred M L 0 c
  · exact hcl c hc_in
  · have hface0 : ∀ i : Fin 6, ω₀ (cubeFacePlaq c i) = 0 := fun i ↦
      hsupp (cubeFacePlaq c i) (fun hf ↦ hc_in (relBoxPlaq_cubeFace_imp_relBoxCube hM c i hf))
    rcases c with ⟨x, ⟨⟨p, q, r⟩, ⟨hpq, hqr⟩⟩⟩
    have f0 := hface0 0
    have f1 := hface0 1
    have f2 := hface0 2
    have f3 := hface0 3
    have f4 := hface0 4
    have f5 := hface0 5
    dsimp only [cubeFacePlaq] at f0 f1 f2 f3 f4 f5
    unfold torusD2
    dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [f0, f1, f2, f3, f4, f5]
    abel

private def relSliceSum0 (M L : ℕ) {A : Type*} [AddCommGroup A]
    (ω₀ : Plaquette4D (cube4 M) → A) (x : Site4D (cube4 M))
    (ν : Fin 4) (hν : (0 : Fin 4) < ν) : A :=
  ∑ k ∈ Finset.range L, ω₀ (Function.update x 0 (k : ZMod (cube4 M 0)), ⟨(0, ν), hν⟩)

private lemma update_shiftSite4D_comm_rel {M : ℕ} (x : Site4D (cube4 M))
    {μ ν : Fin 4} (hne : μ ≠ ν) (s : ZMod (cube4 M μ)) :
    Function.update (shiftSite4D x ν) μ s = shiftSite4D (Function.update x μ s) ν := by
  unfold shiftSite4D
  rw [Function.update_comm hne.symm, Function.update_of_ne hne.symm]

private lemma relSliceSum0_eq_zero_of_ge
    {M L : ℕ} {A : Type*} [AddCommGroup A]
    {ω₀ : Plaquette4D (cube4 M) → A}
    (hsupp : ∀ p : Plaquette4D (cube4 M), ¬ relBoxPlaqPred M L 0 p → ω₀ p = 0)
    (x : Site4D (cube4 M)) (ν : Fin 4) (hν : (0 : Fin 4) < ν)
    (hge : L ≤ (x ν).val) :
    relSliceSum0 M L ω₀ x ν hν = 0 := by
  unfold relSliceSum0
  refine Finset.sum_eq_zero fun k _ ↦ hsupp _ fun hp ↦ ?_
  have hlt := hp.2.1
  dsimp only at hlt
  rw [relCoord_zero_eq_val, Function.update_of_ne (ne_of_lt hν).symm] at hlt
  omega

private lemma relSliceSum0_eq_zero_of_trans
    {M L : ℕ} {A : Type*} [AddCommGroup A]
    {ω₀ : Plaquette4D (cube4 M) → A}
    (hsupp : ∀ p : Plaquette4D (cube4 M), ¬ relBoxPlaqPred M L 0 p → ω₀ p = 0)
    (x : Site4D (cube4 M)) (ν : Fin 4) (hν : (0 : Fin 4) < ν)
    {ρ : Fin 4} (hρ0 : ρ ≠ 0) (hρν : ρ ≠ ν)
    (hbad : ¬ (0 < (x ρ).val ∧ (x ρ).val < L)) :
    relSliceSum0 M L ω₀ x ν hν = 0 := by
  unfold relSliceSum0
  refine Finset.sum_eq_zero fun k _ ↦ hsupp _ fun hp ↦ ?_
  have htr := hp.2.2 ρ hρ0 hρν
  dsimp only at htr
  rw [relCoord_zero_eq_val, Function.update_of_ne hρ0] at htr
  exact hbad htr

private lemma relSliceSum0_curl
    {M L : ℕ} (hM : L + 2 ≤ M) {A : Type*} [AddCommGroup A]
    {ω₀ : Plaquette4D (cube4 M) → A}
    (hsupp : ∀ p : Plaquette4D (cube4 M), ¬ relBoxPlaqPred M L 0 p → ω₀ p = 0)
    (hcl_glob : ∀ c : Cube4D (cube4 M), torusD2 (cube4 M) A ω₀ c = 0)
    (x : Site4D (cube4 M)) (a b : Fin 4) (ha : (0 : Fin 4) < a) (hab : a < b) :
    relSliceSum0 M L ω₀ (shiftSite4D x a) b (ha.trans hab) -
        relSliceSum0 M L ω₀ x b (ha.trans hab) =
      relSliceSum0 M L ω₀ (shiftSite4D x b) a ha -
        relSliceSum0 M L ω₀ x a ha := by
  have hM_pos : 0 < M := by omega
  have : NeZero M := ⟨hM_pos.ne'⟩
  have hb : (0 : Fin 4) < b := ha.trans hab
  apply sub_eq_zero.mp
  unfold relSliceSum0
  simp only [← Finset.sum_sub_distrib]
  let f : ℕ → A := fun k ↦ ω₀ (Function.update x 0 (k : ZMod (cube4 M 0)), ⟨(a, b), hab⟩)
  have hterm : ∀ k ∈ Finset.range L,
      ((ω₀ (Function.update (shiftSite4D x a) 0 (k : ZMod (cube4 M 0)), ⟨(0, b), hb⟩) -
          ω₀ (Function.update x 0 (k : ZMod (cube4 M 0)), ⟨(0, b), hb⟩)) -
        (ω₀ (Function.update (shiftSite4D x b) 0 (k : ZMod (cube4 M 0)), ⟨(0, a), ha⟩) -
          ω₀ (Function.update x 0 (k : ZMod (cube4 M 0)), ⟨(0, a), ha⟩))) =
        f (k + 1) - f k := fun k _ ↦ by
    rw [update_shiftSite4D_comm_rel x (ne_of_lt ha) (k : ZMod (cube4 M 0)),
      update_shiftSite4D_comm_rel x (ne_of_lt hb) (k : ZMod (cube4 M 0))]
    have hc := hcl_glob (Function.update x 0 (k : ZMod (cube4 M 0)), ⟨(0, a, b), ⟨ha, hab⟩⟩)
    dsimp only [torusD2, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at hc
    have hsh0 : shiftSite4D (Function.update x 0 (k : ZMod (cube4 M 0))) 0 =
        Function.update x 0 ((k + 1 : ℕ) : ZMod (cube4 M 0)) := by
      unfold shiftSite4D
      rw [Function.update_idem, Function.update_self]
      push_cast
      rfl
    rw [hsh0] at hc
    dsimp only [f]
    exact eq_of_sub_eq_zero (by rw [← neg_eq_zero, ← hc]; abel)
  rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub f L]
  have hfL : f L = 0 := hsupp _ fun hp ↦ by
    have htr := hp.2.2 0 (ne_of_lt ha) (ne_of_lt hb)
    dsimp only at htr
    rw [relCoord_zero_eq_val, Function.update_self, cube4_val_cast_of_lt 0 (by omega)] at htr
    omega
  have hf0 : f 0 = 0 := hsupp _ fun hp ↦ by
    have htr := hp.2.2 0 (ne_of_lt ha) (ne_of_lt hb)
    dsimp only at htr
    rw [relCoord_zero_eq_val, Function.update_self, Nat.cast_zero, ZMod.val_zero] at htr
    omega
  rw [hfL, hf0, sub_zero]

private lemma relSliceSum0_line1_sum_zero
    {M L : ℕ} (hM : L + 2 ≤ M) {A : Type*} [AddCommGroup A]
    {ω₀ : Plaquette4D (cube4 M) → A}
    (hsupp : ∀ p : Plaquette4D (cube4 M), ¬ relBoxPlaqPred M L 0 p → ω₀ p = 0)
    (hcl_glob : ∀ c : Cube4D (cube4 M), torusD2 (cube4 M) A ω₀ c = 0)
    (x : Site4D (cube4 M)) :
    (∑ j ∈ Finset.range L,
      relSliceSum0 M L ω₀ (Function.update x 1 (j : ZMod (cube4 M 1))) 1 (by decide)) = 0 := by
  have hM_pos : 0 < M := by omega
  have : NeZero M := ⟨hM_pos.ne'⟩
  let F : ℕ → A := fun n ↦
    ∑ j ∈ Finset.range L,
      relSliceSum0 M L ω₀
        (Function.update (Function.update x 2 (n : ZMod (cube4 M 2)))
          1 (j : ZMod (cube4 M 1))) 1 (by decide)
  have hF0 : F 0 = 0 := by
    dsimp only [F]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    refine relSliceSum0_eq_zero_of_trans hsupp _ 1 (by decide)
      (by decide : (2 : Fin 4) ≠ 0) (by decide : (2 : Fin 4) ≠ 1) ?_
    rw [Function.update_of_ne (by decide : (2 : Fin 4) ≠ 1), Function.update_self,
      Nat.cast_zero, ZMod.val_zero]
    omega
  have hF_step : ∀ n : ℕ, F (n + 1) = F n := fun n ↦ by
    apply sub_eq_zero.mp
    dsimp only [F]
    rw [← Finset.sum_sub_distrib]
    set y := Function.update x 2 (n : ZMod (cube4 M 2))
    have hy_sh : Function.update x 2 ((n + 1 : ℕ) : ZMod (cube4 M 2)) = shiftSite4D y 2 := by
      dsimp only [y]
      unfold shiftSite4D
      rw [Function.update_idem, Function.update_self]
      push_cast
      rfl
    let g : ℕ → A := fun j ↦
      relSliceSum0 M L ω₀ (Function.update y 1 (j : ZMod (cube4 M 1))) 2 (by decide)
    have hterm : ∀ j ∈ Finset.range L,
        relSliceSum0 M L ω₀
            (Function.update (Function.update x 2 ((n + 1 : ℕ) : ZMod (cube4 M 2)))
              1 (j : ZMod (cube4 M 1)))
            1 (by decide) -
          relSliceSum0 M L ω₀ (Function.update y 1 (j : ZMod (cube4 M 1))) 1 (by decide) =
        g (j + 1) - g j := fun j _ ↦ by
      rw [hy_sh, update_shiftSite4D_comm_rel y (by decide : (1 : Fin 4) ≠ 2)
        (j : ZMod (cube4 M 1))]
      have hc := (relSliceSum0_curl hM hsupp hcl_glob (Function.update y 1 (j : ZMod (cube4 M 1)))
        1 2 (by decide) (by decide)).symm
      have hsh1 : shiftSite4D (Function.update y 1 (j : ZMod (cube4 M 1))) 1 =
          Function.update y 1 ((j + 1 : ℕ) : ZMod (cube4 M 1)) := by
        unfold shiftSite4D
        rw [Function.update_idem, Function.update_self]
        push_cast
        rfl
      rw [hsh1] at hc
      exact hc
    rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub g L]
    have hgL : g L = 0 := by
      dsimp only [g]
      refine relSliceSum0_eq_zero_of_trans hsupp _ 2 (by decide)
        (by decide : (1 : Fin 4) ≠ 0) (by decide : (1 : Fin 4) ≠ 2) ?_
      rw [Function.update_self, cube4_val_cast_of_lt 1 (by omega)]
      omega
    have hg0 : g 0 = 0 := by
      dsimp only [g]
      refine relSliceSum0_eq_zero_of_trans hsupp _ 2 (by decide)
        (by decide : (1 : Fin 4) ≠ 0) (by decide : (1 : Fin 4) ≠ 2) ?_
      rw [Function.update_self, Nat.cast_zero, ZMod.val_zero]
      omega
    rw [hgL, hg0, sub_zero]
  have hF_all : ∀ n : ℕ, F n = 0 := fun n ↦ by
    induction n with
    | zero => exact hF0
    | succ n ih => exact (hF_step n).trans ih
  have hx2 := hF_all (x 2).val
  dsimp only [F] at hx2
  rwa [ZMod.natCast_zmod_val, Function.update_eq_self] at hx2

private def relCapPot3 (M L : ℕ) {A : Type*} [AddCommGroup A]
    (ω₀ : Plaquette4D (cube4 M) → A) (x : Site4D (cube4 M)) : A :=
  ∑ j ∈ Finset.range (min (x 1).val L),
    relSliceSum0 M L ω₀ (Function.update x 1 (j : ZMod (cube4 M 1))) 1 (by decide)

private lemma relCapPot3_support
    {M L : ℕ} (hM : L + 2 ≤ M) {A : Type*} [AddCommGroup A]
    {ω₀ : Plaquette4D (cube4 M) → A}
    (hsupp : ∀ p : Plaquette4D (cube4 M), ¬ relBoxPlaqPred M L 0 p → ω₀ p = 0)
    (hcl_glob : ∀ c : Cube4D (cube4 M), torusD2 (cube4 M) A ω₀ c = 0)
    (x : Site4D (cube4 M))
    (hbad : ¬ (∀ ρ : Fin 4, ρ ≠ 0 → 0 < (x ρ).val ∧ (x ρ).val < L)) :
    relCapPot3 M L ω₀ x = 0 := by
  by_cases h1 : 0 < (x 1).val ∧ (x 1).val < L
  · by_cases h2 : 0 < (x 2).val ∧ (x 2).val < L
    · have h3 : ¬ (0 < (x 3).val ∧ (x 3).val < L) := fun h3 ↦ hbad fun ρ hρ0 ↦ by
        fin_cases ρ
        · exact absurd rfl hρ0
        · exact h1
        · exact h2
        · exact h3
      unfold relCapPot3
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      refine relSliceSum0_eq_zero_of_trans hsupp _ 1 (by decide)
        (by decide : (3 : Fin 4) ≠ 0) (by decide : (3 : Fin 4) ≠ 1) ?_
      rwa [Function.update_of_ne (by decide : (3 : Fin 4) ≠ 1)]
    · unfold relCapPot3
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      refine relSliceSum0_eq_zero_of_trans hsupp _ 1 (by decide)
        (by decide : (2 : Fin 4) ≠ 0) (by decide : (2 : Fin 4) ≠ 1) ?_
      rwa [Function.update_of_ne (by decide : (2 : Fin 4) ≠ 1)]
  · unfold relCapPot3
    rcases Nat.eq_zero_or_pos (x 1).val with h0 | hpos
    · rw [h0, Nat.zero_min, Finset.range_zero, Finset.sum_empty]
    · have hge : L ≤ (x 1).val := by omega
      rw [Nat.min_eq_right hge]
      exact relSliceSum0_line1_sum_zero hM hsupp hcl_glob x

private lemma relCapPot3_diff_eq_relSliceSum0
    {M L : ℕ} (hM : L + 2 ≤ M) {A : Type*} [AddCommGroup A]
    {ω₀ : Plaquette4D (cube4 M) → A}
    (hsupp : ∀ p : Plaquette4D (cube4 M), ¬ relBoxPlaqPred M L 0 p → ω₀ p = 0)
    (hcl_glob : ∀ c : Cube4D (cube4 M), torusD2 (cube4 M) A ω₀ c = 0)
    (x : Site4D (cube4 M)) (ν : Fin 4) (hν : (0 : Fin 4) < ν) :
    relCapPot3 M L ω₀ (shiftSite4D x ν) - relCapPot3 M L ω₀ x =
      relSliceSum0 M L ω₀ x ν hν := by
  have hM_pos : 0 < M := by omega
  have : NeZero M := ⟨hM_pos.ne'⟩
  by_cases hν1 : ν = 1
  · subst hν1
    by_cases hlt : (x 1).val < L
    · have hltM : (x 1).val + 1 < M := by omega
      have hsh_val : ((shiftSite4D x 1) 1).val = (x 1).val + 1 :=
        shiftSite4D_val_eq_add_one x 1 hltM
      have hmin1 : min ((shiftSite4D x 1) 1).val L = (x 1).val + 1 := by
        rw [hsh_val]; exact Nat.min_eq_left (by omega)
      have hmin0 : min (x 1).val L = (x 1).val := Nat.min_eq_left hlt.le
      have hupd_sh : ∀ j : ℕ,
          Function.update (shiftSite4D x 1) 1 (j : ZMod (cube4 M 1)) =
            Function.update x 1 (j : ZMod (cube4 M 1)) := fun _ ↦ by
        unfold shiftSite4D; exact Function.update_idem _ _ x
      unfold relCapPot3
      rw [hmin1, hmin0]
      simp only [hupd_sh]
      rw [Finset.sum_range_succ, ZMod.natCast_zmod_val, Function.update_eq_self]
      abel
    · have hge : L ≤ (x 1).val := by omega
      have hg_x : relCapPot3 M L ω₀ x = 0 :=
        relCapPot3_support hM hsupp hcl_glob x (fun hall ↦ by have := (hall 1 (by decide)).2; omega)
      have hg_sh : relCapPot3 M L ω₀ (shiftSite4D x 1) = 0 := by
        refine relCapPot3_support hM hsupp hcl_glob (shiftSite4D x 1) fun hall ↦ ?_
        have hsh_in := hall 1 (by decide)
        rw [← relCoord_zero_eq_val,
          relCoord_shiftSite4D_same_lt_iff hM 0 x 1, relCoord_zero_eq_val] at hsh_in
        omega
      rw [hg_sh, hg_x, sub_zero, relSliceSum0_eq_zero_of_ge hsupp x 1 hν hge]
  · -- `1 < ν` (`ν = 2` or `ν = 3`)
    have h1ν : (1 : Fin 4) < ν := by
      fin_cases ν
      · exact absurd hν (lt_irrefl 0)
      · exact absurd rfl hν1
      · decide
      · decide
    have hsh1 : (shiftSite4D x ν) 1 = x 1 := Function.update_of_ne (ne_of_lt h1ν) _ _
    set m₁ : ℕ := min (x 1).val L
    unfold relCapPot3
    rw [hsh1, ← Finset.sum_sub_distrib]
    let g : ℕ → A := fun j ↦
      relSliceSum0 M L ω₀ (Function.update x 1 (j : ZMod (cube4 M 1))) ν hν
    have hterm : ∀ j ∈ Finset.range m₁,
        relSliceSum0 M L ω₀
            (Function.update (shiftSite4D x ν) 1 (j : ZMod (cube4 M 1))) 1 (by decide) -
          relSliceSum0 M L ω₀ (Function.update x 1 (j : ZMod (cube4 M 1))) 1 (by decide) =
        g (j + 1) - g j := fun j _ ↦ by
      rw [update_shiftSite4D_comm_rel x (ne_of_lt h1ν) (j : ZMod (cube4 M 1))]
      have hc := (relSliceSum0_curl hM hsupp hcl_glob
        (Function.update x 1 (j : ZMod (cube4 M 1))) 1 ν (by decide) h1ν).symm
      have hsh_j : shiftSite4D (Function.update x 1 (j : ZMod (cube4 M 1))) 1 =
          Function.update x 1 ((j + 1 : ℕ) : ZMod (cube4 M 1)) := by
        unfold shiftSite4D
        rw [Function.update_idem, Function.update_self]
        push_cast
        rfl
      rw [hsh_j] at hc
      exact hc
    rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub g m₁]
    have hg0 : g 0 = 0 := by
      dsimp only [g]
      refine relSliceSum0_eq_zero_of_trans hsupp _ ν hν
        (by decide : (1 : Fin 4) ≠ 0) (ne_of_lt h1ν) ?_
      rw [Function.update_self, Nat.cast_zero, ZMod.val_zero]
      omega
    rw [hg0, sub_zero]
    by_cases hlt : (x 1).val < L
    · have hm₁ : m₁ = (x 1).val := Nat.min_eq_left hlt.le
      dsimp only [g]
      rw [hm₁, ZMod.natCast_zmod_val, Function.update_eq_self]
    · have hge : L ≤ (x 1).val := by omega
      have hm₁ : m₁ = L := Nat.min_eq_right hge
      have hgL : g L = 0 := by
        dsimp only [g]
        refine relSliceSum0_eq_zero_of_trans hsupp _ ν hν
          (by decide : (1 : Fin 4) ≠ 0) (ne_of_lt h1ν) ?_
        rw [Function.update_self, cube4_val_cast_of_lt 1 (by omega)]
        omega
      have hrhs0 : relSliceSum0 M L ω₀ x ν hν = 0 :=
        relSliceSum0_eq_zero_of_trans hsupp x ν hν
          (by decide : (1 : Fin 4) ≠ 0) (ne_of_lt h1ν) (by omega)
      rw [hm₁, hgL, hrhs0]

private lemma relBox_H2_exact_zero
    {M L : ℕ} (hL : 2 ≤ L) (hM : L + 2 ≤ M)
    {A : Type*} [AddCommGroup A]
    (ω₀ : Plaquette4D (cube4 M) → A)
    (hsupp : ∀ p : Plaquette4D (cube4 M), ¬ relBoxPlaqPred M L 0 p → ω₀ p = 0)
    (hcl : ∀ c : Cube4D (cube4 M), relBoxCubePred M L 0 c → torusD2 (cube4 M) A ω₀ c = 0) :
    ∃ η₀ : Link4D (cube4 M) → A,
      (∀ e : Link4D (cube4 M), ¬ relBoxLinkPred M L 0 e → η₀ e = 0) ∧
      torusD1 (cube4 M) A η₀ = ω₀ := by
  have hM_pos : 0 < M := by omega
  have : NeZero M := ⟨hM_pos.ne'⟩
  have hcl_glob := relBox_torusD2_global_zero hM ω₀ hsupp hcl
  let η₀ : Link4D (cube4 M) → A := fun e ↦
    if hν : (0 : Fin 4) < e.2 then
      if (e.1 0).val < L then
        ∑ k ∈ Finset.range (e.1 0).val,
          ω₀ (Function.update e.1 0 (k : ZMod (cube4 M 0)), ⟨(0, e.2), hν⟩)
      else 0
    else
      if (e.1 0).val = L - 1 then -relCapPot3 M L ω₀ e.1 else 0
  refine ⟨η₀, ?_, ?_⟩
  · -- Support inside `relBoxLinkPred M L 0`
    intro ⟨x, μ⟩ hout
    by_cases hμ : (0 : Fin 4) < μ
    · dsimp only [η₀]
      simp only [hμ, ↓reduceDIte]
      by_cases hx0 : (x 0).val < L
      · simp only [hx0, ↓reduceIte]
        rcases Nat.eq_zero_or_pos (x 0).val with h0 | hpos0
        · rw [h0, Finset.range_zero, Finset.sum_empty]
        · refine Finset.sum_eq_zero fun k hk ↦ hsupp _ fun hp ↦ hout ?_
          have hk_lt : k < (x 0).val := Finset.mem_range.mp hk
          have hxμ_lt : (x μ).val < L := by
            have h := hp.2.1
            dsimp only at h
            rwa [relCoord_zero_eq_val, Function.update_of_ne (ne_of_lt hμ).symm] at h
          refine ⟨by dsimp only; rw [relCoord_zero_eq_val]; exact hxμ_lt, fun ρ hρμ ↦ ?_⟩
          dsimp only
          rw [relCoord_zero_eq_val]
          by_cases hρ0 : ρ = 0
          · subst hρ0; exact ⟨hpos0, hx0⟩
          · have htr := hp.2.2 ρ hρ0 hρμ
            dsimp only at htr
            rwa [relCoord_zero_eq_val, Function.update_of_ne hρ0] at htr
      · simp only [hx0, ↓reduceIte]
    · have hμ0 : μ = 0 := Fin.ext (by omega)
      subst hμ0
      dsimp only [η₀]
      have h00 : ¬ ((0 : Fin 4) < 0) := lt_irrefl 0
      simp only [h00, ↓reduceDIte]
      by_cases hxL1 : (x 0).val = L - 1
      · simp only [hxL1, ↓reduceIte, neg_eq_zero]
        refine relCapPot3_support hM hsupp hcl_glob x fun hall ↦ hout ?_
        refine ⟨by dsimp only; rw [relCoord_zero_eq_val]; omega, fun ρ hρ0 ↦ ?_⟩
        dsimp only
        rw [relCoord_zero_eq_val]
        exact hall ρ hρ0
      · simp only [hxL1, ↓reduceIte]
  · -- `torusD1 (cube4 M) A η₀ = ω₀`
    funext ⟨x, ⟨⟨a, b⟩, hab⟩⟩
    by_cases ha0 : a = 0
    · subst ha0
      have hb : (0 : Fin 4) < b := hab
      have h00 : ¬ ((0 : Fin 4) < 0) := lt_irrefl 0
      have hshb0 : (shiftSite4D x b) 0 = x 0 := Function.update_of_ne (ne_of_lt hb) _ _
      have hupd_sh0 : ∀ k : ℕ,
          Function.update (shiftSite4D x 0) 0 (k : ZMod (cube4 M 0)) =
            Function.update x 0 (k : ZMod (cube4 M 0)) := fun _ ↦ by
        unfold shiftSite4D; exact Function.update_idem _ _ x
      change (η₀ (shiftSite4D x 0, b) - η₀ (x, b)) -
        (η₀ (shiftSite4D x b, 0) - η₀ (x, 0)) = ω₀ (x, ⟨(0, b), hb⟩)
      dsimp only [η₀]
      simp only [hb, h00, ↓reduceDIte, hshb0, hupd_sh0]
      by_cases hx_lt1 : (x 0).val < L - 1
      · have hx_ltL : (x 0).val < L := by omega
        have hx_neL1 : (x 0).val ≠ L - 1 := by omega
        have hltM : (x 0).val + 1 < M := by omega
        have hsh0_val : ((shiftSite4D x 0) 0).val = (x 0).val + 1 :=
          shiftSite4D_val_eq_add_one x 0 hltM
        have hsh_ltL : ((shiftSite4D x 0) 0).val < L := by omega
        simp only [hsh_ltL, hx_ltL, hx_neL1, ↓reduceIte, sub_self, sub_zero]
        rw [hsh0_val, Finset.sum_range_succ, ZMod.natCast_zmod_val, Function.update_eq_self]
        abel
      · by_cases hx_eqL1 : (x 0).val = L - 1
        · have hx_ltL : (x 0).val < L := by omega
          have hltM : (x 0).val + 1 < M := by omega
          have hsh0_val : ((shiftSite4D x 0) 0).val = L := by
            rw [shiftSite4D_val_eq_add_one x 0 hltM]; omega
          have hsh_not_lt : ¬ (((shiftSite4D x 0) 0).val < L) := by omega
          have hxb_eq : (if (x 0).val < L then
                ∑ k ∈ Finset.range (x 0).val,
                  ω₀ (Function.update x 0 (k : ZMod (cube4 M 0)), ⟨(0, b), hb⟩)
              else 0) =
              ∑ k ∈ Finset.range (x 0).val,
                ω₀ (Function.update x 0 (k : ZMod (cube4 M 0)), ⟨(0, b), hb⟩) := by
            simp only [hx_ltL, ↓reduceIte]
          simp only [hsh_not_lt, ↓reduceIte]
          rw [hxb_eq]
          simp only [hx_eqL1, ↓reduceIte]
          have hS_split : relSliceSum0 M L ω₀ x b hb =
              (∑ k ∈ Finset.range (L - 1),
                ω₀ (Function.update x 0 (k : ZMod (cube4 M 0)), ⟨(0, b), hb⟩)) +
              ω₀ (x, ⟨(0, b), hb⟩) := by
            unfold relSliceSum0
            have hL_succ : L = (L - 1) + 1 := by omega
            conv_lhs => rw [hL_succ]
            rw [Finset.sum_range_succ, ← hx_eqL1, ZMod.natCast_zmod_val, Function.update_eq_self]
          have hcap_diff := relCapPot3_diff_eq_relSliceSum0 hM hsupp hcl_glob x b hb
          have hneg_diff : -relCapPot3 M L ω₀ (shiftSite4D x b) - -relCapPot3 M L ω₀ x =
              -relSliceSum0 M L ω₀ x b hb := by
            rw [← hcap_diff]; abel
          rw [hneg_diff, hS_split]
          abel
        · -- `L ≤ (x 0).val`
          have hx_not_lt : ¬ ((x 0).val < L) := by omega
          simp only [hx_not_lt, hx_eqL1, ↓reduceIte, sub_self, sub_zero]
          have hω0 : ω₀ (x, ⟨(0, b), hb⟩) = 0 := hsupp _ fun hp ↦ by
            have h := hp.1
            dsimp only at h
            rw [relCoord_zero_eq_val] at h
            omega
          rw [hω0]
          by_cases hsh_lt : ((shiftSite4D x 0) 0).val < L
          · simp only [hsh_lt, ↓reduceIte]
            have hval0 : ((shiftSite4D x 0) 0).val = 0 := by
              by_contra hpos_sh
              have hpos' : 0 < relCoord 0 (shiftSite4D x 0) 0 := by
                rw [relCoord_zero_eq_val]; exact Nat.pos_of_ne_zero hpos_sh
              have hlt' : relCoord 0 (shiftSite4D x 0) 0 < L := by
                rwa [relCoord_zero_eq_val]
              have hlt1 := (relCoord_shiftSite4D_same_lt_iff hM 0 x 0).mp ⟨hpos', hlt'⟩
              rw [relCoord_zero_eq_val] at hlt1
              omega
            rw [hval0, Finset.range_zero, Finset.sum_empty]
          · simp only [hsh_lt, ↓reduceIte]
    · -- `0 < a < b`
      have ha : (0 : Fin 4) < a := Nat.pos_of_ne_zero (Fin.val_ne_of_ne ha0)
      have hb : (0 : Fin 4) < b := ha.trans hab
      have hsha0 : (shiftSite4D x a) 0 = x 0 := Function.update_of_ne (ne_of_lt ha) _ _
      have hshb0 : (shiftSite4D x b) 0 = x 0 := Function.update_of_ne (ne_of_lt hb) _ _
      change (η₀ (shiftSite4D x a, b) - η₀ (x, b)) -
        (η₀ (shiftSite4D x b, a) - η₀ (x, a)) = ω₀ (x, ⟨(a, b), hab⟩)
      dsimp only [η₀]
      simp only [ha, hb, ↓reduceDIte, hsha0, hshb0]
      by_cases hx0_lt : (x 0).val < L
      · simp only [hx0_lt, ↓reduceIte]
        simp only [← Finset.sum_sub_distrib]
        let f : ℕ → A := fun k ↦ ω₀ (Function.update x 0 (k : ZMod (cube4 M 0)), ⟨(a, b), hab⟩)
        have hterm : ∀ k ∈ Finset.range (x 0).val,
            ((ω₀ (Function.update (shiftSite4D x a) 0 (k : ZMod (cube4 M 0)), ⟨(0, b), hb⟩) -
                ω₀ (Function.update x 0 (k : ZMod (cube4 M 0)), ⟨(0, b), hb⟩)) -
              (ω₀ (Function.update (shiftSite4D x b) 0 (k : ZMod (cube4 M 0)), ⟨(0, a), ha⟩) -
                ω₀ (Function.update x 0 (k : ZMod (cube4 M 0)), ⟨(0, a), ha⟩))) =
            f (k + 1) - f k := fun k _ ↦ by
          rw [update_shiftSite4D_comm_rel x (ne_of_lt ha) (k : ZMod (cube4 M 0)),
            update_shiftSite4D_comm_rel x (ne_of_lt hb) (k : ZMod (cube4 M 0))]
          have hc := hcl_glob (Function.update x 0 (k : ZMod (cube4 M 0)), ⟨(0, a, b), ⟨ha, hab⟩⟩)
          dsimp only [torusD2, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at hc
          have hsh0 : shiftSite4D (Function.update x 0 (k : ZMod (cube4 M 0))) 0 =
              Function.update x 0 ((k + 1 : ℕ) : ZMod (cube4 M 0)) := by
            unfold shiftSite4D
            rw [Function.update_idem, Function.update_self]
            push_cast
            rfl
          rw [hsh0] at hc
          dsimp only [f]
          exact eq_of_sub_eq_zero (by rw [← neg_eq_zero, ← hc]; abel)
        rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub f (x 0).val]
        have hf0 : f 0 = 0 := hsupp _ fun hp ↦ by
          have htr := hp.2.2 0 (ne_of_lt ha) (ne_of_lt hb)
          dsimp only at htr
          rw [relCoord_zero_eq_val, Function.update_self, Nat.cast_zero, ZMod.val_zero] at htr
          omega
        dsimp only [f] at hf0 ⊢
        rw [hf0, sub_zero, ZMod.natCast_zmod_val, Function.update_eq_self]
      · simp only [hx0_lt, ↓reduceIte, sub_self]
        symm
        refine hsupp _ fun hp ↦ hx0_lt ?_
        have htr := hp.2.2 0 (ne_of_lt ha) (ne_of_lt hb)
        dsimp only at htr
        rw [relCoord_zero_eq_val] at htr
        exact htr.2

/-- **`QTBC1b` (`relBox_H2_exact` — zero open hypotheses):**
    Relative cellular cohomology `H^2(I^4, ∂I^4; A) = 0` on `z₀ + [0, L]^4 ⊂ cube4 M`
    (`2 ≤ L`, `L + 2 ≤ M`) over every `AddCommGroup A`: whenever `ω` vanishes outside
    `relBoxPlaqPred M L z₀` and `torusD2 (cube4 M) A ω` vanishes on `relBoxCubePred M L z₀`,
    there exists `η : Link4D (cube4 M) → A` vanishing outside `relBoxLinkPred M L z₀` with
    `torusD1 (cube4 M) A η = ω` identically across all `Plaquette4D (cube4 M)`. -/
theorem relBox_H2_exact
    {M L : ℕ} (hL : 2 ≤ L) (hM : L + 2 ≤ M)
    (z₀ : Site4D (cube4 M))
    {A : Type*} [AddCommGroup A]
    (ω : Plaquette4D (cube4 M) → A)
    (hsupp : ∀ p : Plaquette4D (cube4 M), ¬ relBoxPlaqPred M L z₀ p → ω p = 0)
    (hcl : ∀ c : Cube4D (cube4 M), relBoxCubePred M L z₀ c → torusD2 (cube4 M) A ω c = 0) :
    ∃ η : Link4D (cube4 M) → A,
      (∀ e : Link4D (cube4 M), ¬ relBoxLinkPred M L z₀ e → η e = 0) ∧
      torusD1 (cube4 M) A η = ω := by
  let ω₀ : Plaquette4D (cube4 M) → A := fun p ↦ ω (p.1 + z₀, p.2)
  have hsupp₀ : ∀ p : Plaquette4D (cube4 M), ¬ relBoxPlaqPred M L 0 p → ω₀ p = 0 := by
    intro ⟨x, pl⟩ hout
    refine hsupp (x + z₀, pl) fun hp ↦ hout ?_
    rcases hp with ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    rw [relCoord_add_base] at h1 h2
    refine ⟨h1, h2, fun ρ hρ1 hρ2 ↦ ?_⟩
    have hρ := h3 ρ hρ1 hρ2
    rwa [relCoord_add_base] at hρ
  have hcl₀ : ∀ c : Cube4D (cube4 M), relBoxCubePred M L 0 c →
      torusD2 (cube4 M) A ω₀ c = 0 := by
    rintro ⟨x, ⟨⟨p, q, r⟩, ⟨hpq, hqr⟩⟩⟩ hc0
    have hcz : relBoxCubePred M L z₀ (x + z₀, ⟨(p, q, r), ⟨hpq, hqr⟩⟩) := by
      rcases hc0 with ⟨h1, h2, h3, h4⟩
      dsimp only [relBoxCubePred] at h1 h2 h3 h4 ⊢
      rw [relCoord_add_base, relCoord_add_base, relCoord_add_base]
      refine ⟨h1, h2, h3, fun ρ hρp hρq hρr ↦ ?_⟩
      rw [relCoord_add_base]
      exact h4 ρ hρp hρq hρr
    have hd2_eq : torusD2 (cube4 M) A ω₀ (x, ⟨(p, q, r), ⟨hpq, hqr⟩⟩) =
        torusD2 (cube4 M) A ω (x + z₀, ⟨(p, q, r), ⟨hpq, hqr⟩⟩) := by
      unfold torusD2
      dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, ω₀]
      rw [shiftSite4D_add_right x z₀ p, shiftSite4D_add_right x z₀ q,
        shiftSite4D_add_right x z₀ r]
    exact hd2_eq.trans (hcl _ hcz)
  obtain ⟨η₀, hη₀_supp, hη₀_d1⟩ := relBox_H2_exact_zero hL hM ω₀ hsupp₀ hcl₀
  refine ⟨fun e ↦ η₀ (e.1 - z₀, e.2), ?_, ?_⟩
  · intro ⟨x, μ⟩ hout
    refine hη₀_supp (x - z₀, μ) fun hin ↦ hout ?_
    rcases hin with ⟨h1, h2⟩
    dsimp only [relBoxLinkPred] at h1 h2 ⊢
    rw [relCoord_sub_base] at h1
    refine ⟨h1, fun ρ hρμ ↦ ?_⟩
    have hρ := h2 ρ hρμ
    rwa [relCoord_sub_base] at hρ
  · funext ⟨x, ⟨⟨a, b⟩, hab⟩⟩
    have hd1_eq : torusD1 (cube4 M) A (fun e ↦ η₀ (e.1 - z₀, e.2)) (x, ⟨(a, b), hab⟩) =
        torusD1 (cube4 M) A η₀ (x - z₀, ⟨(a, b), hab⟩) := by
      unfold torusD1
      dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rw [shiftSite4D_sub_right x z₀ a, shiftSite4D_sub_right x z₀ b]
    rw [hd1_eq, hη₀_d1]
    dsimp only [ω₀]
    rw [sub_add_cancel]

/-- Patches interior relative-box links `u_in : Subtype (relBoxLinkPred M L z₀) → G` onto exterior
    links `W : Link4D (cube4 M) → G`. -/
def patchRelBoxLinks {G : Type*} (M L : ℕ) (z₀ : Site4D (cube4 M))
    (u_in : Subtype (relBoxLinkPred M L z₀) → G) (W : Link4D (cube4 M) → G) :
    Link4D (cube4 M) → G :=
  fun e ↦ if he : relBoxLinkPred M L z₀ e then u_in ⟨e, he⟩ else W e

/-- Normalized product Haar probability measure on `Subtype (relBoxLinkPred M L z₀) → G`. -/
def relBoxHaar (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (M L : ℕ) [NeZero M] (z₀ : Site4D (cube4 M)) :
    Measure (Subtype (relBoxLinkPred M L z₀) → G) :=
  Measure.pi (fun _ : Subtype (relBoxLinkPred M L z₀) ↦ probHaar G)

/-- Conditional partition integral over `relBoxLinkPred M L z₀` holding exterior links of `W`
    fixed. -/
def relBoxCondPartition (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (M L : ℕ) [NeZero M] (z₀ : Site4D (cube4 M))
    (W : Link4D (cube4 M) → G) : ℝ :=
  ∫ u_in : Subtype (relBoxLinkPred M L z₀) → G,
    wilsonBoltzmann4D s β (patchRelBoxLinks M L z₀ u_in W) ∂(relBoxHaar G M L z₀)

/-- Conditional Wilson expectation of `Φ` over `relBoxLinkPred M L z₀` holding exterior links of
    `W` fixed. -/
def relBoxCondExpect (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (M L : ℕ) [NeZero M] (z₀ : Site4D (cube4 M))
    (Φ : (Link4D (cube4 M) → G) → ℝ) (W : Link4D (cube4 M) → G) : ℝ :=
  (∫ u_in : Subtype (relBoxLinkPred M L z₀) → G,
      wilsonBoltzmann4D s β (patchRelBoxLinks M L z₀ u_in W) *
        Φ (patchRelBoxLinks M L z₀ u_in W) ∂(relBoxHaar G M L z₀)) /
    relBoxCondPartition G s β M L z₀ W

/-- Conditional large-field set on `relBoxLinkPred M L z₀` given `W`: flags boundary 3-cube faces
    with `F_sc.wilsonPlaq` deficit `≥ δ_sc` or interior plaquettes in `relBoxPlaqPred M L z₀` with
    `matrixPlaq L_grp` deficit `≥ δ_lift`. -/
def relBoxLargeFieldSet
    {G_sc G : Type*} [Group G_sc] [TopologicalSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L_grp : IsCompactConnectedSimpleLieGroup G)
    (π : G_sc →* carrierRange L_grp)
    (δ_sc δ_lift : ℝ) (M L : ℕ) [NeZero M] (z₀ : Site4D (cube4 M))
    (W : Link4D (cube4 M) → G_sc) :
    Set (Subtype (relBoxLinkPred M L z₀) → G_sc) :=
  {u_in |
    (∃ c ∈ Finset.univ.filter (relBoxCubePred M L z₀), ∃ i : Fin 6,
      ¬ relBoxPlaqPred M L z₀ (cubeFacePlaq c i) ∧
        δ_sc ≤ (d_sc : ℝ) -
          F_sc.wilsonPlaq
            (plaquetteHolonomy4D (patchRelBoxLinks M L z₀ u_in W) (cubeFacePlaq c i))) ∨
    (∃ p ∈ Finset.univ.filter (relBoxPlaqPred M L z₀),
      δ_lift ≤ (L_grp.repDim : ℝ) -
        matrixPlaq L_grp
          (π (plaquetteHolonomy4D (patchRelBoxLinks M L z₀ u_in W) p)))}

/-- Conditional Wilson probability of `relBoxLargeFieldSet` under `L_grp.carrier.wilsonPlaq ∘ π_G`
    given exterior links `W`. -/
def relBoxCondProbLF
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L_grp : IsCompactConnectedSimpleLieGroup G)
    (π_G : G_sc →* G) (π : G_sc →* carrierRange L_grp)
    (δ_sc δ_lift β : ℝ) (M L : ℕ) [NeZero M] (z₀ : Site4D (cube4 M))
    (W : Link4D (cube4 M) → G_sc) : ℝ :=
  (∫ u_in in relBoxLargeFieldSet F_sc L_grp π δ_sc δ_lift M L z₀ W,
      wilsonBoltzmann4D (L_grp.carrier.wilsonPlaq ∘ π_G) β
        (patchRelBoxLinks M L z₀ u_in W) ∂(relBoxHaar G_sc M L z₀)) /
    relBoxCondPartition G_sc (L_grp.carrier.wilsonPlaq ∘ π_G) β M L z₀ W

private lemma continuous_patchRelBoxLinks {G : Type*} [TopologicalSpace G]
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

private lemma relBoxCondPartition_pos (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (M L : ℕ) [NeZero M]
    (z₀ : Site4D (cube4 M)) (W : Link4D (cube4 M) → G) :
    0 < relBoxCondPartition G s β M L z₀ W := by
  have : IsProbabilityMeasure (relBoxHaar G M L z₀) := by
    unfold relBoxHaar; infer_instance
  let f : (Subtype (relBoxLinkPred M L z₀) → G) → ℝ :=
    fun u_in ↦ wilsonBoltzmann4D s β (patchRelBoxLinks M L z₀ u_in W)
  have hf_cont : Continuous f :=
    (continuous_wilsonBoltzmann4D G hs β).comp (continuous_patchRelBoxLinks M L z₀ W)
  obtain ⟨u₀, _, hu₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hf_cont.continuousOn
  have hu₀_pos : 0 < f u₀ := Real.exp_pos _
  have hmono : (∫ _u : Subtype (relBoxLinkPred M L z₀) → G, f u₀ ∂(relBoxHaar G M L z₀)) ≤
      relBoxCondPartition G s β M L z₀ W :=
    integral_mono (integrable_const _)
      (hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (fun u ↦ hu₀ (Set.mem_univ u))
  rw [integral_const, probReal_univ, one_smul] at hmono
  exact lt_of_lt_of_le hu₀_pos hmono

private def relBoxIntBoltzmann {G : Type*} [Group G]
    (s : G → ℝ) (β : ℝ) (M L : ℕ) [NeZero M] (z₀ : Site4D (cube4 M))
    (U : Link4D (cube4 M) → G) : ℝ :=
  Real.exp (β * ∑ p ∈ Finset.univ.filter (relBoxPlaqPred M L z₀),
    s (plaquetteHolonomy4D U p))

private def relBoxExtBoltzmann {G : Type*} [Group G]
    (s : G → ℝ) (β : ℝ) (M L : ℕ) [NeZero M] (z₀ : Site4D (cube4 M))
    (U : Link4D (cube4 M) → G) : ℝ :=
  Real.exp (β * ∑ p ∈ Finset.univ.filter (fun p ↦ ¬ relBoxPlaqPred M L z₀ p),
    s (plaquetteHolonomy4D U p))

private lemma wilsonBoltzmann4D_eq_relBox_mul {G : Type*} [Group G]
    (s : G → ℝ) (β : ℝ) (M L : ℕ) [NeZero M]
    (z₀ : Site4D (cube4 M)) (U : Link4D (cube4 M) → G) :
    wilsonBoltzmann4D s β U =
      relBoxIntBoltzmann s β M L z₀ U * relBoxExtBoltzmann s β M L z₀ U := by
  unfold wilsonBoltzmann4D wilsonAction4D relBoxIntBoltzmann relBoxExtBoltzmann
  rw [← Real.exp_add, ← mul_add, Finset.sum_filter_add_sum_filter_not]

private lemma plaquetteHolonomy4D_patchRelBox_of_not_plaq {G : Type*} [Group G]
    {M L : ℕ} (hL : 2 ≤ L) (hM : L + 2 ≤ M)
    (z₀ : Site4D (cube4 M)) (u_in : Subtype (relBoxLinkPred M L z₀) → G)
    (W : Link4D (cube4 M) → G) {p : Plaquette4D (cube4 M)}
    (hnot : ¬ relBoxPlaqPred M L z₀ p) :
    plaquetteHolonomy4D (patchRelBoxLinks M L z₀ u_in W) p =
      plaquetteHolonomy4D W p := by
  have hno_edge : ∀ i : Fin 4, ¬ relBoxLinkPred M L z₀ (plaqEdgeLink p i) :=
    fun i hi ↦ hnot ((plaq_touches_relBoxLink_iff_relBoxPlaq hL hM z₀ p).mp ⟨i, hi⟩)
  have h0 := hno_edge 0
  have h1 := hno_edge 1
  have h2 := hno_edge 2
  have h3 := hno_edge 3
  dsimp only [plaqEdgeLink] at h0 h1 h2 h3
  unfold plaquetteHolonomy4D patchRelBoxLinks
  simp only [h0, h1, h2, h3, ↓reduceDIte]

private lemma relBoxExtBoltzmann_patchRelBox {G : Type*} [Group G]
    (s : G → ℝ) (β : ℝ) {M L : ℕ} [NeZero M] (hL : 2 ≤ L) (hM : L + 2 ≤ M)
    (z₀ : Site4D (cube4 M)) (u_in : Subtype (relBoxLinkPred M L z₀) → G)
    (W : Link4D (cube4 M) → G) :
    relBoxExtBoltzmann s β M L z₀ (patchRelBoxLinks M L z₀ u_in W) =
      relBoxExtBoltzmann s β M L z₀ W := by
  unfold relBoxExtBoltzmann
  congr 2
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hnot : ¬ relBoxPlaqPred M L z₀ p := (Finset.mem_filter.mp hp).2
  rw [plaquetteHolonomy4D_patchRelBox_of_not_plaq hL hM z₀ u_in W hnot]

private lemma card_relBoxPlaq_le {M L : ℕ} [NeZero M] (hL : 2 ≤ L) (hM : L + 2 ≤ M)
    (z₀ : Site4D (cube4 M)) :
    (Finset.univ.filter (relBoxPlaqPred M L z₀)).card ≤ 6 * L ^ 4 := by
  have _ := hL
  have _ := hM
  have hlt_all : ∀ (p : Subtype (relBoxPlaqPred M L z₀)) (μ : Fin 4),
      relCoord z₀ p.1.1 μ < L := by
    intro ⟨p, hp⟩ μ
    by_cases h1 : μ = p.2.1.1
    · subst h1; exact hp.1
    · by_cases h2 : μ = p.2.1.2
      · subst h2; exact hp.2.1
      · exact (hp.2.2 μ h1 h2).2
  let emb : Subtype (relBoxPlaqPred M L z₀) → Plane4D × (Fin 4 → Fin L) :=
    fun p ↦ (p.1.2, fun μ ↦ ⟨relCoord z₀ p.1.1 μ, hlt_all p μ⟩)
  have hinj : Function.Injective emb := by
    intro ⟨⟨x₁, pl₁⟩, hp₁⟩ ⟨⟨x₂, pl₂⟩, hp₂⟩ heq
    have hpl : pl₁ = pl₂ := (Prod.mk.inj heq).1
    have hfn := (Prod.mk.inj heq).2
    have hx : x₁ = x₂ := by
      ext μ
      have hμ := congrArg Fin.val (congrFun hfn μ)
      dsimp only [relCoord] at hμ
      have hcast : ((x₁ μ - z₀ μ).val : ZMod (cube4 M μ)) =
          ((x₂ μ - z₀ μ).val : ZMod (cube4 M μ)) :=
        congrArg Nat.cast hμ
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hcast
      exact sub_left_injective hcast
    exact Subtype.ext (Prod.ext hx hpl)
  have hcard_le : Fintype.card (Subtype (relBoxPlaqPred M L z₀)) ≤
      Fintype.card (Plane4D × (Fin 4 → Fin L)) :=
    Fintype.card_le_of_injective emb hinj
  have hcard_sub : (Finset.univ.filter (relBoxPlaqPred M L z₀)).card =
      Fintype.card (Subtype (relBoxPlaqPred M L z₀)) :=
    (Fintype.card_of_subtype (Finset.univ.filter (relBoxPlaqPred M L z₀))
      (fun _ ↦ Finset.mem_filter_univ _)).symm
  have hcard_pl : Fintype.card Plane4D = 6 := by decide
  have hcard_prod : Fintype.card (Plane4D × (Fin 4 → Fin L)) = 6 * L ^ 4 := by
    rw [Fintype.card_prod, hcard_pl, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  exact hcard_sub.trans_le (hcard_le.trans_eq hcard_prod)

private lemma exists_faithful_nhds_threshold
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [CompactSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {V : Set G_sc} (hV_open : IsOpen V) (h1V : (1 : G_sc) ∈ V) :
    ∃ δ_sc : ℝ, 0 < δ_sc ∧ ∀ u : G_sc, (d_sc : ℝ) - F_sc.wilsonPlaq u < δ_sc → u ∈ V := by
  have hlaws := faithful_wilsonPlaq_laws F_sc
  have hcont : Continuous (fun u : G_sc ↦ (d_sc : ℝ) - F_sc.wilsonPlaq u) :=
    continuous_const.sub hlaws.2.1
  have hK : IsCompact Vᶜ := hV_open.isClosed_compl.isCompact
  by_cases hne : Vᶜ.Nonempty
  · obtain ⟨u₀, hu₀V, hu₀_min⟩ := hK.exists_isMinOn hne hcont.continuousOn
    have hu₀_ne1 : u₀ ≠ 1 := fun h1 ↦ hu₀V (h1 ▸ h1V)
    have hle_d : F_sc.wilsonPlaq u₀ ≤ (d_sc : ℝ) :=
      (le_abs_self _).trans (hlaws.2.2.2.2.2.1 u₀)
    have hne_d : F_sc.wilsonPlaq u₀ ≠ (d_sc : ℝ) :=
      fun heq ↦ hu₀_ne1 ((hlaws.2.2.2.2.2.2.2 u₀).mp heq)
    have hpos : 0 < (d_sc : ℝ) - F_sc.wilsonPlaq u₀ :=
      sub_pos.mpr (lt_of_le_of_ne hle_d hne_d)
    refine ⟨(d_sc : ℝ) - F_sc.wilsonPlaq u₀, hpos, fun u hu ↦ ?_⟩
    by_contra hu_not
    have hmin : (d_sc : ℝ) - F_sc.wilsonPlaq u₀ ≤ (d_sc : ℝ) - F_sc.wilsonPlaq u :=
      isMinOn_iff.mp hu₀_min u hu_not
    linarith
  · rw [Set.not_nonempty_iff_eq_empty, compl_empty_iff] at hne
    exact ⟨1, one_pos, fun u _ ↦ hne ▸ Set.mem_univ u⟩

private lemma ratio_diff_le_two_mul
    {N₁ D₁ N₂ D₂ B δ : ℝ}
    (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (hB : 0 ≤ B)
    (hN₂_le : |N₂| ≤ B * D₂)
    (hD_diff : |D₂ - D₁| ≤ δ * D₁)
    (hN_diff : |N₁ - N₂| ≤ B * δ * D₁) :
    |N₁ / D₁ - N₂ / D₂| ≤ 4 * B * δ := by
  have hδ_nn : 0 ≤ δ := by
    have h0 : 0 ≤ δ * D₁ := (abs_nonneg _).trans hD_diff
    exact nonneg_of_mul_nonneg_left h0 hD₁
  have hid : N₁ / D₁ - N₂ / D₂ = (N₁ - N₂) / D₁ + (N₂ / D₂) * ((D₂ - D₁) / D₁) := by
    have h1 : D₁ ≠ 0 := hD₁.ne'
    have h2 : D₂ ≠ 0 := hD₂.ne'
    field_simp [h1, h2]
    ring
  have ht1 : |(N₁ - N₂) / D₁| ≤ B * δ := by
    rw [abs_div, abs_of_pos hD₁, div_le_iff₀ hD₁]
    exact hN_diff
  have hq2 : |N₂ / D₂| ≤ B := by
    rw [abs_div, abs_of_pos hD₂, div_le_iff₀ hD₂]
    exact hN₂_le
  have hqd : |(D₂ - D₁) / D₁| ≤ δ := by
    rw [abs_div, abs_of_pos hD₁, div_le_iff₀ hD₁]
    exact hD_diff
  have ht2 : |(N₂ / D₂) * ((D₂ - D₁) / D₁)| ≤ B * δ := by
    rw [abs_mul]
    exact mul_le_mul hq2 hqd (abs_nonneg _) hB
  rw [hid]
  calc |(N₁ - N₂) / D₁ + (N₂ / D₂) * ((D₂ - D₁) / D₁)|
      ≤ |(N₁ - N₂) / D₁| + |(N₂ / D₂) * ((D₂ - D₁) / D₁)| := abs_add_le _ _
    _ ≤ B * δ + B * δ := add_le_add ht1 ht2
    _ ≤ 4 * B * δ := by nlinarith

private lemma pull_four_central {G_sc : Type*} [Group G_sc]
    (z1 z2 z3 z4 w1 w2 w3 w4 : G_sc)
    (hc2 : ∀ g : G_sc, g * z2 = z2 * g)
    (hc3 : ∀ g : G_sc, g * z3⁻¹ = z3⁻¹ * g)
    (hc4 : ∀ g : G_sc, g * z4⁻¹ = z4⁻¹ * g) :
    (z1 * w1) * (z2 * w2) * (z3 * w3)⁻¹ * (z4 * w4)⁻¹ =
      (z1 * z2 * z3⁻¹ * z4⁻¹) * (w1 * w2 * w3⁻¹ * w4⁻¹) := by
  have h3 : (z3 * w3)⁻¹ = z3⁻¹ * w3⁻¹ := by rw [_root_.mul_inv_rev, hc3 w3⁻¹]
  have h4 : (z4 * w4)⁻¹ = z4⁻¹ * w4⁻¹ := by rw [_root_.mul_inv_rev, hc4 w4⁻¹]
  rw [h3, h4]
  calc (z1 * w1) * (z2 * w2) * (z3⁻¹ * w3⁻¹) * (z4⁻¹ * w4⁻¹)
      = z1 * (w1 * z2) * w2 * (z3⁻¹ * w3⁻¹) * (z4⁻¹ * w4⁻¹) := by group
    _ = z1 * z2 * ((w1 * w2) * z3⁻¹) * w3⁻¹ * (z4⁻¹ * w4⁻¹) := by rw [hc2 w1]; group
    _ = z1 * z2 * z3⁻¹ * ((w1 * w2 * w3⁻¹) * z4⁻¹) * w4⁻¹ := by rw [hc3 (w1 * w2)]; group
    _ = (z1 * z2 * z3⁻¹ * z4⁻¹) * (w1 * w2 * w3⁻¹ * w4⁻¹) := by
          rw [hc4 (w1 * w2 * w3⁻¹)]; group

private lemma prob_weighted_ratio_diff_le
    {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [Nonempty Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {b_G b_T w_B φ : Ω → ℝ}
    (hbG_cont : Continuous b_G) (hbG_pos : ∀ u : Ω, 0 < b_G u)
    (hbT_cont : Continuous b_T) (hbT_pos : ∀ u : Ω, 0 < b_T u)
    (hwB_cont : Continuous w_B) (hwB_bounds : ∀ u : Ω, 0 ≤ w_B u ∧ w_B u ≤ 1)
    (hφ_cont : Continuous φ) {B_Φ : ℝ} (hB_Φ : 0 ≤ B_Φ) (hφ_le : ∀ u : Ω, |φ u| ≤ B_Φ)
    {LF : Set Ω} (hLF_meas : MeasurableSet LF)
    {p_LF ε_mon : ℝ} (hε_mon : 0 ≤ ε_mon)
    (hpLF_eq : p_LF = (∫ u in LF, b_G u ∂μ) / (∫ u : Ω, b_G u ∂μ))
    (hwB_sf : ∀ u : Ω, u ∉ LF → 1 - w_B u ≤ ε_mon)
    {K_card : ℝ} (hK_pos : 0 < K_card)
    (hDB_eq : (∫ u : Ω, b_G u * w_B u ∂μ) = K_card * ∫ u : Ω, b_T u ∂μ)
    (hNB_eq : (∫ u : Ω, b_G u * w_B u * φ u ∂μ) = K_card * ∫ u : Ω, b_T u * φ u ∂μ) :
    |(∫ u : Ω, b_G u * φ u ∂μ) / (∫ u : Ω, b_G u ∂μ) -
      (∫ u : Ω, b_T u * φ u ∂μ) / (∫ u : Ω, b_T u ∂μ)| ≤
      4 * B_Φ * (p_LF + ε_mon) := by
  classical
  set D_G : ℝ := ∫ u : Ω, b_G u ∂μ
  set N_G : ℝ := ∫ u : Ω, b_G u * φ u ∂μ
  set D_T : ℝ := ∫ u : Ω, b_T u ∂μ
  set N_T : ℝ := ∫ u : Ω, b_T u * φ u ∂μ
  set D_B : ℝ := ∫ u : Ω, b_G u * w_B u ∂μ
  set N_B : ℝ := ∫ u : Ω, b_G u * w_B u * φ u ∂μ
  have hDG_pos : 0 < D_G := by
    obtain ⟨u₀, _, hu₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hbG_cont.continuousOn
    have hm := integral_mono (integrable_const (b_G u₀) : Integrable (fun _ : Ω ↦ b_G u₀) μ)
      (hbG_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (fun u ↦ hu₀ (Set.mem_univ u))
    rw [integral_const, probReal_univ, one_smul] at hm
    exact lt_of_lt_of_le (hbG_pos u₀) hm
  have hDT_pos : 0 < D_T := by
    obtain ⟨u₀, _, hu₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hbT_cont.continuousOn
    have hm := integral_mono (integrable_const (b_T u₀) : Integrable (fun _ : Ω ↦ b_T u₀) μ)
      (hbT_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (fun u ↦ hu₀ (Set.mem_univ u))
    rw [integral_const, probReal_univ, one_smul] at hm
    exact lt_of_lt_of_le (hbT_pos u₀) hm
  have hDB_pos : 0 < D_B := by rw [hDB_eq]; exact mul_pos hK_pos hDT_pos
  have hratio_T : N_T / D_T = N_B / D_B := by
    rw [hNB_eq, hDB_eq, mul_div_mul_left _ _ hK_pos.ne']
  have hNB_le : |N_B| ≤ B_Φ * D_B := by
    calc |N_B|
        ≤ ∫ u : Ω, ‖b_G u * w_B u * φ u‖ ∂μ :=
          (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
      _ ≤ ∫ u : Ω, (b_G u * w_B u) * B_Φ ∂μ := by
          refine integral_mono
            (((hbG_cont.mul hwB_cont).mul hφ_cont).norm.integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _))
            (((hbG_cont.mul hwB_cont).mul continuous_const).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _))
            fun u ↦ ?_
          have hnn : 0 ≤ b_G u * w_B u := mul_nonneg (hbG_pos u).le (hwB_bounds u).1
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
          exact mul_le_mul_of_nonneg_left (hφ_le u) hnn
      _ = B_Φ * D_B := by rw [integral_mul_const, mul_comm]
  have h1_sub_wB : ∀ u : Ω, 1 - w_B u ≤ LF.indicator (fun _ ↦ (1 : ℝ)) u + ε_mon := by
    intro u
    by_cases hmem : u ∈ LF
    · rw [Set.indicator_of_mem hmem]
      have h0 : 0 ≤ w_B u := (hwB_bounds u).1
      linarith
    · rw [Set.indicator_of_notMem hmem, zero_add]
      exact hwB_sf u hmem
  let δ_tot : ℝ := p_LF + ε_mon
  have hint_ind : Integrable (fun u : Ω ↦ b_G u * LF.indicator (fun _ ↦ (1 : ℝ)) u) μ := by
    have heq_ind : (fun u : Ω ↦ b_G u * LF.indicator (fun _ ↦ (1 : ℝ)) u) =
        LF.indicator b_G := by
      funext u; by_cases hm : u ∈ LF <;> simp [hm]
    rw [heq_ind]
    exact (hbG_cont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).indicator hLF_meas
  have hdiff_int_le : (∫ u : Ω, b_G u * (1 - w_B u) ∂μ) ≤ δ_tot * D_G := by
    have hc_eps : Continuous (fun u : Ω ↦ b_G u * ε_mon) := hbG_cont.mul continuous_const
    have hint_eps : Integrable (fun u : Ω ↦ b_G u * ε_mon) μ :=
      hc_eps.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hm := integral_mono
      ((hbG_cont.mul (continuous_const.sub hwB_cont)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      (hint_ind.add hint_eps)
      fun u ↦ by
        dsimp only [Pi.add_apply]
        calc b_G u * (1 - w_B u)
            ≤ b_G u * (LF.indicator (fun _ ↦ (1 : ℝ)) u + ε_mon) :=
              mul_le_mul_of_nonneg_left (h1_sub_wB u) (hbG_pos u).le
          _ = b_G u * LF.indicator (fun _ ↦ (1 : ℝ)) u + b_G u * ε_mon := by ring
    change (∫ u : Ω, b_G u * (1 - w_B u) ∂μ) ≤
      ∫ u : Ω, (b_G u * LF.indicator (fun _ ↦ (1 : ℝ)) u + b_G u * ε_mon) ∂μ at hm
    rw [integral_add hint_ind hint_eps, integral_mul_const] at hm
    have hind_eq : (∫ u : Ω, b_G u * LF.indicator (fun _ ↦ (1 : ℝ)) u ∂μ) = p_LF * D_G := by
      have heq_i : (fun u : Ω ↦ b_G u * LF.indicator (fun _ ↦ (1 : ℝ)) u) =
          LF.indicator b_G := by
        funext u; by_cases h : u ∈ LF <;> simp [h]
      rw [heq_i, integral_indicator hLF_meas, hpLF_eq, div_mul_cancel₀ _ hDG_pos.ne']
    rw [hind_eq] at hm
    exact hm.trans_eq (by dsimp only [δ_tot, D_G]; ring)
  have hDG_sub_DB : D_G - D_B = ∫ u : Ω, b_G u * (1 - w_B u) ∂μ := by
    have hi1 : Integrable b_G μ :=
      hbG_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hi2 : Integrable (fun u : Ω ↦ b_G u * w_B u) μ :=
      (hbG_cont.mul hwB_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hsub := integral_sub hi1 hi2
    refine hsub.symm.trans (integral_congr_ae (Eventually.of_forall fun u ↦ ?_))
    dsimp only [Pi.sub_apply]
    ring
  have hD_diff_abs : |D_B - D_G| ≤ δ_tot * D_G := by
    rw [abs_sub_comm, hDG_sub_DB, abs_of_nonneg (integral_nonneg fun u ↦
      mul_nonneg (hbG_pos u).le (sub_nonneg.mpr (hwB_bounds u).2))]
    exact hdiff_int_le
  have hNG_sub_NB : N_G - N_B = ∫ u : Ω, b_G u * (1 - w_B u) * φ u ∂μ := by
    have hi1 : Integrable (fun u : Ω ↦ b_G u * φ u) μ :=
      (hbG_cont.mul hφ_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hi2 : Integrable (fun u : Ω ↦ b_G u * w_B u * φ u) μ :=
      ((hbG_cont.mul hwB_cont).mul hφ_cont).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hsub := integral_sub hi1 hi2
    refine hsub.symm.trans (integral_congr_ae (Eventually.of_forall fun u ↦ ?_))
    dsimp only [Pi.sub_apply]
    ring
  have hN_diff_abs : |N_G - N_B| ≤ B_Φ * δ_tot * D_G := by
    rw [hNG_sub_NB]
    have hi_norm : Integrable (fun u : Ω ↦ ‖b_G u * (1 - w_B u) * φ u‖) μ :=
      (((hbG_cont.mul (continuous_const.sub hwB_cont)).mul
        hφ_cont).norm).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hi_B : Integrable (fun u : Ω ↦ (b_G u * (1 - w_B u)) * B_Φ) μ :=
      (((hbG_cont.mul (continuous_const.sub hwB_cont)).mul
        continuous_const)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    calc |∫ u : Ω, b_G u * (1 - w_B u) * φ u ∂μ|
        ≤ ∫ u : Ω, ‖b_G u * (1 - w_B u) * φ u‖ ∂μ :=
          (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
      _ ≤ ∫ u : Ω, (b_G u * (1 - w_B u)) * B_Φ ∂μ := by
          refine integral_mono hi_norm hi_B fun u ↦ ?_
          have hnn : 0 ≤ b_G u * (1 - w_B u) :=
            mul_nonneg (hbG_pos u).le (sub_nonneg.mpr (hwB_bounds u).2)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
          exact mul_le_mul_of_nonneg_left (hφ_le u) hnn
      _ = B_Φ * (∫ u : Ω, b_G u * (1 - w_B u) ∂μ) := by
          rw [integral_mul_const, mul_comm]
      _ ≤ B_Φ * (δ_tot * D_G) := mul_le_mul_of_nonneg_left hdiff_int_le hB_Φ
      _ = B_Φ * δ_tot * D_G := by ring
  change |N_G / D_G - N_T / D_T| ≤ 4 * B_Φ * δ_tot
  rw [hratio_T]
  exact ratio_diff_le_two_mul hDG_pos hDB_pos hB_Φ hNB_le hD_diff_abs hN_diff_abs

private lemma coboundary_finset_pou_complement_le
    {P Z : Type*} [Fintype P] [Fintype Z]
    (w : P → Z → ℝ)
    (hw_nn : ∀ (p : P) (z : Z), 0 ≤ w p z)
    (hw_sum : ∀ p : P, ∑ z : Z, w p z = 1)
    (B_in : Finset (P → Z))
    (z₀_in : P → Z) (hz_in_B : z₀_in ∈ B_in)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hw_off : ∀ (p : P) (z : Z), z ≠ z₀_in p → w p z ≤ ε)
    {C_P : ℝ} (hcard_P : (Fintype.card P : ℝ) ≤ C_P) :
    1 - (∑ ω_in ∈ B_in, ∏ p : P, w p (ω_in p)) ≤ C_P * (Fintype.card Z : ℝ) * ε := by
  classical
  have htot : (∑ ω_in : P → Z, ∏ p : P, w p (ω_in p)) = 1 :=
    (Fintype.prod_sum w).symm.trans (Finset.prod_eq_one fun p _ ↦ hw_sum p)
  have hcompl_eq : 1 - (∑ ω_in ∈ B_in, ∏ p : P, w p (ω_in p)) =
      ∑ ω_in ∈ Finset.univ \ B_in, ∏ p : P, w p (ω_in p) := by
    have hpart := Finset.sum_sdiff (s₁ := B_in) (s₂ := Finset.univ)
      (Finset.subset_univ B_in) (f := fun ω_in ↦ ∏ p : P, w p (ω_in p))
    linarith
  have hsub_mis : (Finset.univ \ B_in) ⊆
      Finset.univ.filter (fun ω_in : P → Z ↦ ∃ p ∈ (Finset.univ : Finset P),
        ω_in p ≠ z₀_in p) := by
    intro ω_in hω
    have hnotB : ω_in ∉ B_in := (Finset.mem_sdiff.mp hω).2
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ ω_in, ?_⟩
    by_contra hall
    push Not at hall
    have heq_z : ω_in = z₀_in := funext fun p ↦ hall p (Finset.mem_univ p)
    exact hnotB (heq_z ▸ hz_in_B)
  have htele := telescopic_prod_sum_mismatch_le w hw_nn hw_sum
    (Finset.univ : Finset P) z₀_in hε (fun p _ z hz ↦ hw_off p z hz)
  have hsum_le : (∑ ω_in ∈ Finset.univ \ B_in, ∏ p : P, w p (ω_in p)) ≤
      ((Finset.univ : Finset P).card : ℝ) * (Fintype.card Z : ℝ) * ε :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub_mis fun ω_in _ _ ↦
      Finset.prod_nonneg fun p _ ↦ hw_nn p (ω_in p)).trans htele
  rw [Finset.card_univ] at hsum_le
  rw [hcompl_eq]
  calc (∑ ω_in ∈ Finset.univ \ B_in, ∏ p : P, w p (ω_in p))
      ≤ (Fintype.card P : ℝ) * ((Fintype.card Z : ℝ) * ε) := by
          linarith [hsum_le]
    _ ≤ C_P * ((Fintype.card Z : ℝ) * ε) :=
          mul_le_mul_of_nonneg_right hcard_P (by positivity)
    _ = C_P * (Fintype.card Z : ℝ) * ε := by ring

private lemma integral_mul_finsetSum_eq_card_mul
    {Ω Idx : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (B_in : Finset Idx)
    (b_G b_T ψ : Ω → ℝ) (W_sh : Idx → Ω → ℝ)
    (hbG_cont : Continuous b_G) (hψ_cont : Continuous ψ)
    (hW_cont : ∀ i : Idx, Continuous (W_sh i))
    (hshift : ∀ i ∈ B_in, (∫ u : Ω, b_G u * W_sh i u * ψ u ∂μ) = ∫ u : Ω, b_T u * ψ u ∂μ) :
    (∫ u : Ω, b_G u * (∑ i ∈ B_in, W_sh i u) * ψ u ∂μ) =
      (B_in.card : ℝ) * ∫ u : Ω, b_T u * ψ u ∂μ := by
  have hpt : (fun u : Ω ↦ b_G u * (∑ i ∈ B_in, W_sh i u) * ψ u) =
      fun u : Ω ↦ ∑ i ∈ B_in, (b_G u * W_sh i u * ψ u) := by
    funext u; rw [Finset.mul_sum, Finset.sum_mul]
  have hint_i : ∀ i ∈ B_in, Integrable (fun u : Ω ↦ b_G u * W_sh i u * ψ u) μ := fun i _ ↦ by
    have hc : Continuous (fun u : Ω ↦ b_G u * W_sh i u * ψ u) :=
      (hbG_cont.mul (hW_cont i)).mul hψ_cont
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [hpt, MeasureTheory.integral_finsetSum B_in hint_i,
    Finset.sum_congr rfl hshift, Finset.sum_const, nsmul_eq_mul]

private lemma integral_finsetSum_eq_card_mul
    {Ω Idx : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (B_in : Finset Idx)
    (b_G b_T : Ω → ℝ) (W_sh : Idx → Ω → ℝ)
    (hbG_cont : Continuous b_G)
    (hW_cont : ∀ i : Idx, Continuous (W_sh i))
    (hshift : ∀ i ∈ B_in, (∫ u : Ω, b_G u * W_sh i u ∂μ) = ∫ u : Ω, b_T u ∂μ) :
    (∫ u : Ω, b_G u * (∑ i ∈ B_in, W_sh i u) ∂μ) =
      (B_in.card : ℝ) * ∫ u : Ω, b_T u ∂μ := by
  have h := integral_mul_finsetSum_eq_card_mul μ B_in b_G b_T (fun _ ↦ 1) W_sh
    hbG_cont continuous_const hW_cont
    (fun i hi ↦ by simp only [mul_one]; exact hshift i hi)
  simpa only [mul_one] using h

private lemma relBox_bianchi_cocycle {G_sc H : Type*} [Group G_sc] [Group H]
    (π : G_sc →* H) (hcent : π.ker ≤ Subgroup.center G_sc)
    [Fact (π.ker ≤ Subgroup.center G_sc)]
    {M : ℕ} [NeZero M]
    {V₁ V₆ : Set G_sc}
    (hV₁_symm : ∀ x ∈ V₁, x⁻¹ ∈ V₁)
    (hV₁_conj : ∀ (g : G_sc) {x : G_sc}, x ∈ V₁ → g * x * g⁻¹ ∈ V₁)
    (hprod6 : ∀ x₁ ∈ V₁, ∀ x₂ ∈ V₁, ∀ x₃ ∈ V₁, ∀ x₄ ∈ V₁, ∀ x₅ ∈ V₁, ∀ x₆ ∈ V₁,
      x₁ * x₂ * x₃ * x₄ * x₅ * x₆ ∈ V₆)
    (hV₆_ker : V₆ ∩ (π.ker : Set G_sc) = {1})
    (U : Link4D (cube4 M) → G_sc)
    (w_f : Plaquette4D (cube4 M) → G_sc)
    (z_loc : Plaquette4D (cube4 M) → π.ker)
    (c : Cube4D (cube4 M))
    (hfaces : ∀ i : Fin 6, w_f (cubeFacePlaq c i) ∈ V₁ ∧
      plaquetteHolonomy4D U (cubeFacePlaq c i) =
        (z_loc (cubeFacePlaq c i)).1 * w_f (cubeFacePlaq c i)) :
    torusD2 (cube4 M) (Additive π.ker) (fun p ↦ Additive.ofMul (z_loc p)) c = 0 := by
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
        = (U (x, q_ax) * z1) * w_f (cubeFacePlaq c₀ 1) * (U (x, q_ax))⁻¹ := by
            simp only [mul_assoc]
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
  have hd2_add : torusD2 (cube4 M) (Additive π.ker) (fun p ↦ Additive.ofMul (z_loc p)) c₀ =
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
      (torusD2 (cube4 M) (Additive π.ker) (fun p ↦ Additive.ofMul (z_loc p)) c₀)).1 =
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
      (torusD2 (cube4 M) (Additive π.ker) (fun p ↦ Additive.ofMul (z_loc p)) c₀)).1 ∈ V₆ := by
    rw [hd2_val]; exact hv_V₆
  have hker_mem := (Additive.toMul
    (torusD2 (cube4 M) (Additive π.ker) (fun p ↦ Additive.ofMul (z_loc p)) c₀)).2
  have hm1 : (Additive.toMul
      (torusD2 (cube4 M) (Additive π.ker) (fun p ↦ Additive.ofMul (z_loc p)) c₀)).1 ∈
      ({1} : Set G_sc) := by
    rw [← hV₆_ker]
    exact ⟨hmV₆, hker_mem⟩
  exact Additive.toMul.injective (Subtype.ext (Set.mem_singleton_iff.mp hm1))

private lemma relBoxLargeFieldSet_measurable
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [SecondCountableTopology G_sc] [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L_grp : IsCompactConnectedSimpleLieGroup G)
    (π : G_sc →* carrierRange L_grp)
    (hmat_cont : Continuous (matrixPlaq L_grp ∘ π))
    (δ_sc δ_lift : ℝ) (M L : ℕ) [NeZero M] (z₀ : Site4D (cube4 M))
    (W : Link4D (cube4 M) → G_sc) :
    MeasurableSet (relBoxLargeFieldSet F_sc L_grp π δ_sc δ_lift M L z₀ W) := by
  classical
  let E_in := Subtype (relBoxLinkPred M L z₀)
  have hlaws := faithful_wilsonPlaq_laws F_sc
  have hpatch_c := continuous_patchRelBoxLinks M L z₀ W
  have hLF_union : relBoxLargeFieldSet F_sc L_grp π δ_sc δ_lift M L z₀ W =
      {u_in : E_in → G_sc |
        ∃ c ∈ Finset.univ.filter (relBoxCubePred M L z₀), ∃ i : Fin 6,
          ¬ relBoxPlaqPred M L z₀ (cubeFacePlaq c i) ∧
            δ_sc ≤ (d_sc : ℝ) -
              F_sc.wilsonPlaq
                (plaquetteHolonomy4D (patchRelBoxLinks M L z₀ u_in W) (cubeFacePlaq c i))} ∪
      {u_in : E_in → G_sc |
        ∃ p ∈ Finset.univ.filter (relBoxPlaqPred M L z₀),
          δ_lift ≤ (L_grp.repDim : ℝ) -
            matrixPlaq L_grp
              (π (plaquetteHolonomy4D (patchRelBoxLinks M L z₀ u_in W) p))} := by
    ext u_in; rfl
  rw [hLF_union]
  have hc1 : IsClosed {u_in : E_in → G_sc |
      ∃ c ∈ Finset.univ.filter (relBoxCubePred M L z₀), ∃ i : Fin 6,
        ¬ relBoxPlaqPred M L z₀ (cubeFacePlaq c i) ∧
          δ_sc ≤ (d_sc : ℝ) -
            F_sc.wilsonPlaq
              (plaquetteHolonomy4D (patchRelBoxLinks M L z₀ u_in W) (cubeFacePlaq c i))} := by
    have heq_u : {u_in : E_in → G_sc |
        ∃ c ∈ Finset.univ.filter (relBoxCubePred M L z₀), ∃ i : Fin 6,
          ¬ relBoxPlaqPred M L z₀ (cubeFacePlaq c i) ∧
            δ_sc ≤ (d_sc : ℝ) -
              F_sc.wilsonPlaq
                (plaquetteHolonomy4D (patchRelBoxLinks M L z₀ u_in W) (cubeFacePlaq c i))} =
        ⋃ (c : Cube4D (cube4 M)), ⋃ (i : Fin 6),
          if c ∈ Finset.univ.filter (relBoxCubePred M L z₀) ∧
              ¬ relBoxPlaqPred M L z₀ (cubeFacePlaq c i) then
            {u_in | δ_sc ≤ (d_sc : ℝ) -
              F_sc.wilsonPlaq
                (plaquetteHolonomy4D (patchRelBoxLinks M L z₀ u_in W) (cubeFacePlaq c i))}
          else ∅ := by
      ext u_in
      simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨c, hc, i, hnp, hdef⟩
        refine ⟨c, i, ?_⟩
        split_ifs with hcond
        · exact hdef
        · exact absurd ⟨hc, hnp⟩ hcond
      · rintro ⟨c, i, hmem⟩
        split_ifs at hmem with hcond
        · exact ⟨c, hcond.1, i, hcond.2, hmem⟩
        · cases hmem
    rw [heq_u]
    refine isClosed_iUnion_of_finite fun c ↦ isClosed_iUnion_of_finite fun i ↦ ?_
    split_ifs
    · exact isClosed_le continuous_const (continuous_const.sub
        (hlaws.2.1.comp ((continuous_plaquetteHolonomy4D G_sc _).comp hpatch_c)))
    · exact isClosed_empty
  have hc2 : IsClosed {u_in : E_in → G_sc |
      ∃ p ∈ Finset.univ.filter (relBoxPlaqPred M L z₀),
        δ_lift ≤ (L_grp.repDim : ℝ) -
          matrixPlaq L_grp
            (π (plaquetteHolonomy4D (patchRelBoxLinks M L z₀ u_in W) p))} := by
    have heq_u2 : {u_in : E_in → G_sc |
        ∃ p ∈ Finset.univ.filter (relBoxPlaqPred M L z₀),
          δ_lift ≤ (L_grp.repDim : ℝ) -
            matrixPlaq L_grp
              (π (plaquetteHolonomy4D (patchRelBoxLinks M L z₀ u_in W) p))} =
        ⋃ (p : Plaquette4D (cube4 M)),
          if p ∈ Finset.univ.filter (relBoxPlaqPred M L z₀) then
            {u_in | δ_lift ≤ (L_grp.repDim : ℝ) -
              matrixPlaq L_grp
                (π (plaquetteHolonomy4D (patchRelBoxLinks M L z₀ u_in W) p))}
          else ∅ := by
      ext u_in
      simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨p, hp, hdef⟩
        refine ⟨p, ?_⟩
        split_ifs
        exact hdef
      · rintro ⟨p, hmem⟩
        split_ifs at hmem with hcond
        · exact ⟨p, hcond, hmem⟩
        · cases hmem
    rw [heq_u2]
    refine isClosed_iUnion_of_finite fun p ↦ ?_
    split_ifs
    · exact isClosed_le continuous_const (continuous_const.sub
        (hmat_cont.comp ((continuous_plaquetteHolonomy4D G_sc p).comp hpatch_c)))
    · exact isClosed_empty
  exact (hc1.union hc2).measurableSet

/-- **`QTBC1c` (`relBoxCondExpect_quotient_sub_sheetTamed_le` — zero open hypotheses):**
    Combines `QTBC1a`, `QTBC1b` (`H^2(I^4, ∂I^4; π.ker) = 0`), `QMTD2a`, the 3-cube Bianchi
    identity, and interior `1`-coboundary Haar invariance on `relBoxLinkPred M L z₀` to bound the
    conditional expectation difference between `L_grp.carrier.wilsonPlaq ∘ π_G` and
    `sheetTamedCoverPlaq F_sc π (matrixPlaq L_grp) β α` across **every** `2 ≤ L`, `L + 2 ≤ M`,
    `0 < β`, `0 ≤ α`, and **every** exterior link configuration `W` (with zero assumption on `W`):
    `|relBoxCondExpect (L_grp.carrier.wilsonPlaq ∘ π_G) ... W -
      relBoxCondExpect (sheetTamedCoverPlaq ...) ... W| ≤
      4 * B_Φ * (relBoxCondProbLF ... W + 6 * (L : ℝ)^4 * |π.ker| * exp(-α * (δ_Z / 2)))`. -/
theorem relBoxCondExpect_quotient_sub_sheetTamed_le
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L_grp : IsCompactConnectedSimpleLieGroup G)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (π_G : G_sc →* G) (hπG_cont : Continuous π_G)
    (π : G_sc →* carrierRange L_grp) (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π)
    (hcent : π.ker ≤ Subgroup.center G_sc)
    (hcompat : ∀ u : G_sc, π u = carrierOnto L_grp (π_G u))
    [Fintype π.ker] :
    ∃ (δ_sc δ_lift δ_Z : ℝ),
      0 < δ_sc ∧ 0 < δ_lift ∧ 0 < δ_Z ∧
      ∀ {M L : ℕ} [NeZero M], 2 ≤ L → L + 2 ≤ M →
        ∀ (z₀ : Site4D (cube4 M)) {β α : ℝ}, 0 < β → 0 ≤ α →
        ∀ {Φ_sc : (Link4D (cube4 M) → G_sc) → ℝ}, Continuous Φ_sc →
          (∀ (η : Link4D (cube4 M) → π.ker) (U : Link4D (cube4 M) → G_sc),
            Φ_sc (fun e ↦ (η e).1 * U e) = Φ_sc U) →
          ∀ {B_Φ : ℝ}, 0 ≤ B_Φ → (∀ U, |Φ_sc U| ≤ B_Φ) →
          ∀ (W : Link4D (cube4 M) → G_sc),
            |relBoxCondExpect G_sc (L_grp.carrier.wilsonPlaq ∘ π_G) β M L z₀ Φ_sc W -
              relBoxCondExpect G_sc
                (sheetTamedCoverPlaq F_sc π (matrixPlaq L_grp) β α) β M L z₀ Φ_sc W| ≤
              4 * B_Φ *
                (relBoxCondProbLF F_sc L_grp π_G π δ_sc δ_lift β M L z₀ W +
                  6 * (L : ℝ) ^ 4 * (Fintype.card π.ker : ℝ) *
                    Real.exp (-(α * (δ_Z / 2)))) := by
  have _ := hπG_cont
  have hmat_eq : (L_grp.carrier.wilsonPlaq ∘ π_G) = (matrixPlaq L_grp ∘ π) := by
    funext u
    dsimp only [Function.comp_def]
    rw [hcompat u, ← carrierRangeGaugeCarrier_wilsonPlaq_eq_matrixPlaq, wilsonPlaq_carrierOnto]
  have hmat_cont : Continuous (matrixPlaq L_grp ∘ π) := by
    have heq : matrixPlaq L_grp = (carrierRangeGaugeCarrier L_grp).wilsonPlaq :=
      (carrierRangeGaugeCarrier_wilsonPlaq_eq_matrixPlaq L_grp).symm
    rw [heq]
    exact (carrierRangeGaugeCarrier L_grp).continuous_wilsonPlaq.comp hπ_cont
  have htomb := tomboulis_sheet_partition_of_unity_and_cochain_invariance
    F_sc π hcent (matrixPlaq L_grp) hmat_cont (cube4 1)
  have hsw_pos := htomb.1
  have hsw_pou := htomb.2.1
  obtain ⟨δ_Z, hδ_Z_pos, hsupp_Z⟩ := htomb.2.2.1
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
  obtain ⟨δ_sc, hδ_sc_pos, hδ_sc_in_V₁'⟩ :=
    exists_faithful_nhds_threshold F_sc hV₁'_open h1V₁'
  have hopen_map : IsOpenMap π := isOpenMap_of_continuous_surjective_hom π hπ_cont hπ_surj
  have hW'_open : IsOpen (π '' V₁') := hopen_map V₁' hV₁'_open
  have h1W' : (1 : carrierRange L_grp) ∈ π '' V₁' := ⟨1, h1V₁', map_one π⟩
  obtain ⟨δ_lift, hδ_lift_pos, hδ_in_W'⟩ :=
    exists_plaquette_deficit_threshold_for_open_nhds L_grp hW'_open h1W'
  have honto_surj : Function.Surjective (carrierOnto L_grp) :=
    (repToUnitaryHom L_grp.carrier.rep).rangeRestrict_surjective
  have hW'_of_def : ∀ v : carrierRange L_grp,
      (L_grp.repDim : ℝ) - matrixPlaq L_grp v < δ_lift → v ∈ π '' V₁' := by
    intro v hv
    obtain ⟨g, rfl⟩ := honto_surj v
    exact hδ_in_W' g hv
  refine ⟨δ_sc, δ_lift, δ_Z, hδ_sc_pos, hδ_lift_pos, hδ_Z_pos, ?_⟩
  intro M L iM hL hM z₀ β α hβ hα Φ_sc hΦ_cont hΦ_inv B_Φ hB_Φ hΦ_le W
  classical
  have : NeZero M := iM
  have : Fact (π.ker ≤ Subgroup.center G_sc) := ⟨hcent⟩
  have : IsProbabilityMeasure (relBoxHaar G_sc M L z₀) := by
    unfold relBoxHaar; infer_instance
  let P_in := Subtype (relBoxPlaqPred M L z₀)
  let E_in := Subtype (relBoxLinkPred M L z₀)
  let s_pull : G_sc → ℝ := L_grp.carrier.wilsonPlaq ∘ π_G
  have hs_pull_cont : Continuous s_pull := by
    dsimp only [s_pull]
    rw [hmat_eq]
    exact hmat_cont
  let s_tamed : G_sc → ℝ := sheetTamedCoverPlaq F_sc π (matrixPlaq L_grp) β α
  have hs_tamed_cont : Continuous s_tamed := by
    dsimp only [s_tamed]
    unfold sheetTamedCoverPlaq
    have hsw_c : Continuous (sheetWeight F_sc π α) := by
      unfold sheetWeight
      refine Continuous.div
        (Real.continuous_exp.comp (continuous_const.mul hlaws.2.1))
        (continuous_finsetSum Finset.univ fun w _ ↦
          Real.continuous_exp.comp
            (continuous_const.mul (hlaws.2.1.comp (continuous_const.mul continuous_id))))
        fun _ ↦ (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨1, Finset.mem_univ 1⟩).ne'
    have hlog_c : Continuous (fun u : G_sc ↦ Real.log (sheetWeight F_sc π α u)) :=
      Real.continuousOn_log.comp_continuous hsw_c fun u ↦ (hsw_pos α u).1.ne'
    exact hmat_cont.add (continuous_const.mul hlog_c)
  -- Step 1: Factor out `relBoxExtBoltzmann` via `QTBC1a`
  have hcond_eq : ∀ (s : G_sc → ℝ) (_hs : Continuous s),
      relBoxCondExpect G_sc s β M L z₀ Φ_sc W =
        (∫ u_in : E_in → G_sc,
            relBoxIntBoltzmann s β M L z₀ (patchRelBoxLinks M L z₀ u_in W) *
              Φ_sc (patchRelBoxLinks M L z₀ u_in W) ∂(relBoxHaar G_sc M L z₀)) /
          (∫ u_in : E_in → G_sc,
            relBoxIntBoltzmann s β M L z₀ (patchRelBoxLinks M L z₀ u_in W)
              ∂(relBoxHaar G_sc M L z₀)) := by
    intro s _
    unfold relBoxCondExpect relBoxCondPartition
    have hnum_pt : ∀ u_in : E_in → G_sc,
        wilsonBoltzmann4D s β (patchRelBoxLinks M L z₀ u_in W) *
            Φ_sc (patchRelBoxLinks M L z₀ u_in W) =
          relBoxExtBoltzmann s β M L z₀ W *
            (relBoxIntBoltzmann s β M L z₀ (patchRelBoxLinks M L z₀ u_in W) *
              Φ_sc (patchRelBoxLinks M L z₀ u_in W)) := fun u_in ↦ by
      rw [wilsonBoltzmann4D_eq_relBox_mul s β M L z₀,
        relBoxExtBoltzmann_patchRelBox s β hL hM z₀ u_in W]
      ring
    have hden_pt : ∀ u_in : E_in → G_sc,
        wilsonBoltzmann4D s β (patchRelBoxLinks M L z₀ u_in W) =
          relBoxExtBoltzmann s β M L z₀ W *
            relBoxIntBoltzmann s β M L z₀ (patchRelBoxLinks M L z₀ u_in W) := fun u_in ↦ by
      rw [wilsonBoltzmann4D_eq_relBox_mul s β M L z₀,
        relBoxExtBoltzmann_patchRelBox s β hL hM z₀ u_in W]
      ring
    simp_rw [hnum_pt, hden_pt, integral_const_mul]
    exact mul_div_mul_left _ _ (Real.exp_pos _).ne'
  -- Also rewrite `relBoxCondProbLF` in terms of `relBoxIntBoltzmann`
  let LF := relBoxLargeFieldSet F_sc L_grp π δ_sc δ_lift M L z₀ W
  have hLF_meas : MeasurableSet LF :=
    relBoxLargeFieldSet_measurable F_sc L_grp π hmat_cont δ_sc δ_lift M L z₀ W
  have hLF_prob_eq : relBoxCondProbLF F_sc L_grp π_G π δ_sc δ_lift β M L z₀ W =
      (∫ u_in in LF,
          relBoxIntBoltzmann s_pull β M L z₀ (patchRelBoxLinks M L z₀ u_in W)
            ∂(relBoxHaar G_sc M L z₀)) /
        (∫ u_in : E_in → G_sc,
          relBoxIntBoltzmann s_pull β M L z₀ (patchRelBoxLinks M L z₀ u_in W)
            ∂(relBoxHaar G_sc M L z₀)) := by
    unfold relBoxCondProbLF relBoxCondPartition
    have hpt : ∀ u_in : E_in → G_sc,
        wilsonBoltzmann4D (L_grp.carrier.wilsonPlaq ∘ π_G) β
            (patchRelBoxLinks M L z₀ u_in W) =
          relBoxExtBoltzmann s_pull β M L z₀ W *
            relBoxIntBoltzmann s_pull β M L z₀ (patchRelBoxLinks M L z₀ u_in W) := fun u_in ↦ by
      change wilsonBoltzmann4D s_pull β (patchRelBoxLinks M L z₀ u_in W) = _
      rw [wilsonBoltzmann4D_eq_relBox_mul s_pull β M L z₀,
        relBoxExtBoltzmann_patchRelBox s_pull β hL hM z₀ u_in W]
      ring
    change (∫ u_in in LF,
          wilsonBoltzmann4D (L_grp.carrier.wilsonPlaq ∘ π_G) β
            (patchRelBoxLinks M L z₀ u_in W) ∂(relBoxHaar G_sc M L z₀)) /
        (∫ u_in : Subtype (relBoxLinkPred M L z₀) → G_sc,
          wilsonBoltzmann4D (L_grp.carrier.wilsonPlaq ∘ π_G) β
            (patchRelBoxLinks M L z₀ u_in W) ∂(relBoxHaar G_sc M L z₀)) = _
    simp_rw [hpt]
    rw [integral_const_mul, integral_const_mul]
    have hext_ne : relBoxExtBoltzmann s_pull β M L z₀ W ≠ 0 := by
      unfold relBoxExtBoltzmann
      exact (Real.exp_pos _).ne'
    exact mul_div_mul_left _ _ hext_ne
  -- Step 2: Interior `1`-coboundary subgroup `B_in : Finset (P_in → π.ker)`
  let extEta : (E_in → π.ker) → (Link4D (cube4 M) → π.ker) :=
    fun η_in e ↦ if he : relBoxLinkPred M L z₀ e then η_in ⟨e, he⟩ else 1
  let d1_in : (E_in → π.ker) → (P_in → π.ker) :=
    fun η_in p ↦
      Additive.toMul
        (torusD1 (cube4 M) (Additive π.ker) (fun e ↦ Additive.ofMul (extEta η_in e)) p.1)
  let B_in : Finset (P_in → π.ker) := Finset.univ.image d1_in
  have h1_mem_Bin : (fun _ : P_in ↦ (1 : π.ker)) ∈ B_in := by
    refine Finset.mem_image.mpr ⟨fun _ ↦ 1, Finset.mem_univ _, ?_⟩
    funext p
    dsimp only [d1_in, extEta]
    have h0 : (fun e : Link4D (cube4 M) ↦
        Additive.ofMul (if he : relBoxLinkPred M L z₀ e then (1 : π.ker) else 1)) = 0 := by
      funext e
      split_ifs <;> rfl
    rw [h0, map_zero]
    rfl
  have hBin_pos : (0 : ℝ) < (B_in.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_, h1_mem_Bin⟩)
  -- Express `relBoxIntBoltzmann s_tamed` via `s_pull` * `∏ p : P_in, sheetWeight`
  have htamed_int_eq : ∀ U : Link4D (cube4 M) → G_sc,
      relBoxIntBoltzmann s_tamed β M L z₀ U =
        relBoxIntBoltzmann s_pull β M L z₀ U *
          ∏ p : P_in, sheetWeight F_sc π α (plaquetteHolonomy4D U p.1) := by
    intro U
    unfold relBoxIntBoltzmann
    have hprod_sub : (∏ p : P_in, sheetWeight F_sc π α (plaquetteHolonomy4D U p.1)) =
        ∏ p ∈ Finset.univ.filter (relBoxPlaqPred M L z₀),
          sheetWeight F_sc π α (plaquetteHolonomy4D U p) :=
      (Finset.prod_subtype (Finset.univ.filter (relBoxPlaqPred M L z₀))
        (fun _ ↦ Finset.mem_filter_univ _)
        (fun p ↦ sheetWeight F_sc π α (plaquetteHolonomy4D U p))).symm
    rw [hprod_sub]
    have hfac : ∀ p ∈ Finset.univ.filter (relBoxPlaqPred M L z₀),
        Real.exp (β * s_tamed (plaquetteHolonomy4D U p)) =
          Real.exp (β * s_pull (plaquetteHolonomy4D U p)) *
            sheetWeight F_sc π α (plaquetteHolonomy4D U p) := fun p _ ↦ by
      dsimp only [s_tamed, sheetTamedCoverPlaq, s_pull]
      rw [hmat_eq]
      dsimp only [Function.comp_def]
      rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hβ.ne', one_mul, Real.exp_add,
        Real.exp_log (hsw_pos α _).1]
    rw [Finset.mul_sum, Real.exp_sum, Finset.mul_sum, Real.exp_sum,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl hfac
  -- Step 3: Every `ω_in ∈ B_in` has the same `relBoxHaar` integral as `ω_in = 1`
  let W_sheet : (P_in → π.ker) → (Link4D (cube4 M) → G_sc) → ℝ :=
    fun ω_in U ↦ ∏ p : P_in, sheetWeight F_sc π α ((ω_in p).1⁻¹ * plaquetteHolonomy4D U p.1)
  have hsw_u_cont : ∀ (z : G_sc) (p : Plaquette4D (cube4 M)),
      Continuous (fun u_in : E_in → G_sc ↦
        sheetWeight F_sc π α (z * plaquetteHolonomy4D (patchRelBoxLinks M L z₀ u_in W) p)) := by
    intro z p
    have hp_c := (continuous_plaquetteHolonomy4D G_sc p).comp
      (continuous_patchRelBoxLinks M L z₀ W)
    unfold sheetWeight
    refine Continuous.div ?_ ?_ (fun _ ↦ (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _)
      ⟨1, Finset.mem_univ 1⟩).ne')
    · exact Real.continuous_exp.comp
        (continuous_const.mul (hlaws.2.1.comp (continuous_const.mul hp_c)))
    · exact continuous_finsetSum Finset.univ fun w _ ↦
        Real.continuous_exp.comp (continuous_const.mul
          (hlaws.2.1.comp (continuous_const.mul (continuous_const.mul hp_c))))
  have hintB_cont : Continuous (fun u_in : E_in → G_sc ↦
      relBoxIntBoltzmann s_pull β M L z₀ (patchRelBoxLinks M L z₀ u_in W)) := by
    unfold relBoxIntBoltzmann
    exact Real.continuous_exp.comp (continuous_const.mul
      (continuous_finsetSum _ fun p _ ↦ hs_pull_cont.comp
        ((continuous_plaquetteHolonomy4D G_sc p).comp (continuous_patchRelBoxLinks M L z₀ W))))
  have hBin_haar : ∀ ω_in ∈ B_in, ∀ (Ψ : (Link4D (cube4 M) → G_sc) → ℝ),
      Continuous Ψ →
      (∀ (η : Link4D (cube4 M) → π.ker) (U : Link4D (cube4 M) → G_sc),
        Ψ (fun e ↦ (η e).1 * U e) = Ψ U) →
      (∫ u_in : E_in → G_sc,
          relBoxIntBoltzmann s_pull β M L z₀ (patchRelBoxLinks M L z₀ u_in W) *
            W_sheet ω_in (patchRelBoxLinks M L z₀ u_in W) *
            Ψ (patchRelBoxLinks M L z₀ u_in W) ∂(relBoxHaar G_sc M L z₀)) =
        ∫ u_in : E_in → G_sc,
          relBoxIntBoltzmann s_pull β M L z₀ (patchRelBoxLinks M L z₀ u_in W) *
            (∏ p : P_in,
              sheetWeight F_sc π α
                (plaquetteHolonomy4D (patchRelBoxLinks M L z₀ u_in W) p.1)) *
            Ψ (patchRelBoxLinks M L z₀ u_in W) ∂(relBoxHaar G_sc M L z₀) := by
    intro ω_in hω Ψ hΨ_cont hΨ_inv
    obtain ⟨η_in, _, rfl⟩ := Finset.mem_image.mp hω
    let m_in : E_in → G_sc := fun d ↦ (η_in d).1
    have hmp : MeasurePreserving (fun u_in : E_in → G_sc ↦ m_in * u_in)
        (relBoxHaar G_sc M L z₀) (relBoxHaar G_sc M L z₀) := by
      unfold relBoxHaar
      exact MeasureTheory.measurePreserving_pi
        (fun _ : E_in ↦ probHaar G_sc) (fun _ : E_in ↦ probHaar G_sc)
        (fun d ↦ ⟨measurable_const_mul (m_in d), probHaar_mul_left G_sc (m_in d)⟩)
    let LHS_fn : (E_in → G_sc) → ℝ := fun u_in ↦
      relBoxIntBoltzmann s_pull β M L z₀ (patchRelBoxLinks M L z₀ u_in W) *
        W_sheet (d1_in η_in) (patchRelBoxLinks M L z₀ u_in W) *
        Ψ (patchRelBoxLinks M L z₀ u_in W)
    have hLHS_cont : Continuous LHS_fn :=
      (hintB_cont.mul (continuous_finsetProd Finset.univ fun p _ ↦
        hsw_u_cont (d1_in η_in p).1⁻¹ p.1)).mul
        (hΨ_cont.comp (continuous_patchRelBoxLinks M L z₀ W))
    have hmap := integral_map (μ := relBoxHaar G_sc M L z₀) hmp.measurable.aemeasurable
      (f := LHS_fn) (by rw [hmp.map_eq]; exact hLHS_cont.aestronglyMeasurable)
    rw [hmp.map_eq] at hmap
    change (∫ u_in : E_in → G_sc, LHS_fn u_in ∂(relBoxHaar G_sc M L z₀)) = _
    rw [hmap]
    refine integral_congr_ae (Eventually.of_forall fun u_in ↦ ?_)
    dsimp only [LHS_fn]
    have hpatch_mul : patchRelBoxLinks M L z₀ (m_in * u_in) W =
        fun e ↦ (extEta η_in e).1 * patchRelBoxLinks M L z₀ u_in W e := by
      funext e
      unfold patchRelBoxLinks extEta
      by_cases he : relBoxLinkPred M L z₀ e
      · simp only [he, ↓reduceDIte, Pi.mul_apply, m_in]
      · simp only [he, ↓reduceDIte, Subgroup.coe_one, one_mul]
    set U₀ := patchRelBoxLinks M L z₀ u_in W
    have hΨ_eq : Ψ (patchRelBoxLinks M L z₀ (m_in * u_in) W) = Ψ U₀ := by
      rw [hpatch_mul]
      exact hΨ_inv (extEta η_in) U₀
    have hboltz_eq : relBoxIntBoltzmann s_pull β M L z₀
          (patchRelBoxLinks M L z₀ (m_in * u_in) W) =
        relBoxIntBoltzmann s_pull β M L z₀ U₀ := by
      rw [hpatch_mul]
      unfold relBoxIntBoltzmann
      congr 2
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      dsimp only [s_pull]
      rw [hmat_eq]
      dsimp only [Function.comp_def]
      congr 1
      unfold plaquetteHolonomy4D
      simp only [map_mul, map_inv]
      have hk1 : ∀ e : Link4D (cube4 M), π ((extEta η_in e).1) = 1 :=
        fun e ↦ MonoidHom.mem_ker.mp (extEta η_in e).2
      simp only [hk1, one_mul]
    have hhol_mul : ∀ p : P_in,
        plaquetteHolonomy4D (patchRelBoxLinks M L z₀ (m_in * u_in) W) p.1 =
          (d1_in η_in p).1 * plaquetteHolonomy4D U₀ p.1 := by
      intro p
      rw [hpatch_mul]
      rcases p with ⟨⟨x, ⟨⟨a, b_ax⟩, hab⟩⟩, hp_in⟩
      let u1 : π.ker := extEta η_in (x, a)
      let u2 : π.ker := extEta η_in (shiftSite4D x a, b_ax)
      let u3 : π.ker := extEta η_in (shiftSite4D x b_ax, a)
      let u4 : π.ker := extEta η_in (x, b_ax)
      have hc2 := Subgroup.mem_center_iff.mp (hcent u2.2)
      have hc3 := Subgroup.mem_center_iff.mp
        (Subgroup.inv_mem (Subgroup.center G_sc) (hcent u3.2))
      have hc4 := Subgroup.mem_center_iff.mp
        (Subgroup.inv_mem (Subgroup.center G_sc) (hcent u4.2))
      have hfactor : plaquetteHolonomy4D (fun e ↦ (extEta η_in e).1 * U₀ e)
            ⟨x, ⟨⟨a, b_ax⟩, hab⟩⟩ =
          (u1 * u2 * u3⁻¹ * u4⁻¹).1 *
            plaquetteHolonomy4D U₀ ⟨x, ⟨⟨a, b_ax⟩, hab⟩⟩ := by
        unfold plaquetteHolonomy4D
        dsimp only
        change (u1.1 * U₀ (x, a)) * (u2.1 * U₀ (shiftSite4D x a, b_ax)) *
            (u3.1 * U₀ (shiftSite4D x b_ax, a))⁻¹ * (u4.1 * U₀ (x, b_ax))⁻¹ = _
        have hstep := pull_four_central u1.1 u2.1 u3.1 u4.1
          (U₀ (x, a)) (U₀ (shiftSite4D x a, b_ax))
          (U₀ (shiftSite4D x b_ax, a)) (U₀ (x, b_ax))
          hc2 hc3 hc4
        rw [hstep]
        simp only [Subgroup.coe_mul, Subgroup.coe_inv]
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
    have hW_eq : W_sheet (d1_in η_in) (patchRelBoxLinks M L z₀ (m_in * u_in) W) =
        ∏ p : P_in, sheetWeight F_sc π α (plaquetteHolonomy4D U₀ p.1) := by
      dsimp only [W_sheet]
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      rw [hhol_mul p, inv_mul_cancel_left]
    rw [hboltz_eq, hW_eq, hΨ_eq]
  -- Step 4: Pointwise bound on `w_B(u_in) := ∑ ω_in ∈ B_in, W_sheet ω_in (patch u_in W)`
  let w_B : (E_in → G_sc) → ℝ :=
    fun u_in ↦ ∑ ω_in ∈ B_in, W_sheet ω_in (patchRelBoxLinks M L z₀ u_in W)
  have hwB_cont : Continuous w_B :=
    continuous_finsetSum B_in fun ω_in _ ↦
      continuous_finsetProd Finset.univ fun p _ ↦ hsw_u_cont (ω_in p).1⁻¹ p.1
  have hwB_bounds : ∀ u_in : E_in → G_sc, 0 ≤ w_B u_in ∧ w_B u_in ≤ 1 := by
    intro u_in
    set U := patchRelBoxLinks M L z₀ u_in W
    have hnn : 0 ≤ w_B u_in :=
      Finset.sum_nonneg fun ω_in _ ↦ Finset.prod_nonneg fun p _ ↦ (hsw_pos α _).1.le
    have htot : (∑ ω_in : P_in → π.ker, W_sheet ω_in U) = 1 :=
      (Fintype.prod_sum (fun (p : P_in) (z : π.ker) ↦
        sheetWeight F_sc π α (z.1⁻¹ * plaquetteHolonomy4D U p.1))).symm.trans
        (Finset.prod_eq_one fun p _ ↦ hsw_pou α (plaquetteHolonomy4D U p.1))
    have hle1 : w_B u_in ≤ 1 :=
      (Finset.sum_le_univ_sum_of_nonneg fun ω_in ↦
        Finset.prod_nonneg fun p _ ↦ (hsw_pos α _).1.le).trans_eq htot
    exact ⟨hnn, hle1⟩
  let ε_mon : ℝ := 6 * (L : ℝ) ^ 4 * (Fintype.card π.ker : ℝ) * Real.exp (-(α * (δ_Z / 2)))
  have hε_mon_nn : 0 ≤ ε_mon := by dsimp only [ε_mon]; positivity
  -- On `u_in ∉ LF`, `1 - w_B u_in ≤ ε_mon` via `QTBC1b` + `QMTD2a`
  have hwB_smallField : ∀ u_in : E_in → G_sc, u_in ∉ LF → 1 - w_B u_in ≤ ε_mon := by
    intro u_in hnotLF
    dsimp only [LF, relBoxLargeFieldSet] at hnotLF
    set U := patchRelBoxLinks M L z₀ u_in W
    have hno_bdry : ∀ c ∈ Finset.univ.filter (relBoxCubePred M L z₀), ∀ i : Fin 6,
        ¬ relBoxPlaqPred M L z₀ (cubeFacePlaq c i) →
        (d_sc : ℝ) - F_sc.wilsonPlaq (plaquetteHolonomy4D U (cubeFacePlaq c i)) < δ_sc := by
      intro c hc i hnotp
      by_contra hge
      exact hnotLF (Or.inl ⟨c, hc, i, hnotp, le_of_not_gt hge⟩)
    have hno_int : ∀ p : P_in,
        (L_grp.repDim : ℝ) - matrixPlaq L_grp (π (plaquetteHolonomy4D U p.1)) < δ_lift := by
      intro ⟨p, hp⟩
      by_contra hge
      exact hnotLF (Or.inr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩, le_of_not_gt hge⟩)
    -- Hide `locLift` behind existentially-eliminated `w_f` and `z_loc`
    have hex_lift : ∃ (w_f : Plaquette4D (cube4 M) → G_sc)
        (z_loc : Plaquette4D (cube4 M) → π.ker),
        (∀ p : Plaquette4D (cube4 M), ¬ relBoxPlaqPred M L z₀ p → z_loc p = 1) ∧
        (∀ p : P_in, w_f p.1 ∈ V₁ ∧ (d_sc : ℝ) - F_sc.wilsonPlaq (w_f p.1) ≤ δ_Z / 4 ∧
          plaquetteHolonomy4D U p.1 = (z_loc p.1).1 * w_f p.1) ∧
        (∀ c : Cube4D (cube4 M), relBoxCubePred M L z₀ c → ∀ i : Fin 6,
          w_f (cubeFacePlaq c i) ∈ V₁ ∧
            plaquetteHolonomy4D U (cubeFacePlaq c i) =
              (z_loc (cubeFacePlaq c i)).1 * w_f (cubeFacePlaq c i)) := by
      let w_loc : Plaquette4D (cube4 M) → G_sc := fun p ↦ locLift (π (plaquetteHolonomy4D U p))
      have hz_in_ker : ∀ p : P_in, plaquetteHolonomy4D U p.1 * (w_loc p.1)⁻¹ ∈ π.ker := by
        intro p
        have hmem' : π (plaquetteHolonomy4D U p.1) ∈ π '' V₁' := hW'_of_def _ (hno_int p)
        rcases hmem' with ⟨w', hw', hw'π⟩
        have hmem₁ : π (plaquetteHolonomy4D U p.1) ∈ π '' V₁ := ⟨w', hw'.1, hw'π⟩
        have hπ_loc : π (w_loc p.1) = π (plaquetteHolonomy4D U p.1) :=
          (hloc_props _ hmem₁).2.1
        rw [MonoidHom.mem_ker, map_mul, map_inv, hπ_loc, mul_inv_cancel]
      let z_fn : Plaquette4D (cube4 M) → π.ker := fun p ↦
        if hp : relBoxPlaqPred M L z₀ p then
          ⟨plaquetteHolonomy4D U p * (w_loc p)⁻¹, hz_in_ker ⟨p, hp⟩⟩
        else 1
      let w_fn : Plaquette4D (cube4 M) → G_sc := fun p ↦
        if relBoxPlaqPred M L z₀ p then w_loc p else plaquetteHolonomy4D U p
      have hz_out : ∀ p : Plaquette4D (cube4 M), ¬ relBoxPlaqPred M L z₀ p → z_fn p = 1 := by
        intro p hp
        dsimp only [z_fn]
        simp only [hp, ↓reduceDIte]
      have hint_d : ∀ p : P_in,
          w_fn p.1 ∈ V₁ ∧ (d_sc : ℝ) - F_sc.wilsonPlaq (w_fn p.1) ≤ δ_Z / 4 ∧
            plaquetteHolonomy4D U p.1 = (z_fn p.1).1 * w_fn p.1 := by
        intro p
        have hp := p.2
        have hmem' : π (plaquetteHolonomy4D U p.1) ∈ π '' V₁' := hW'_of_def _ (hno_int p)
        rcases hmem' with ⟨w', ⟨hw'V₁, hw'def⟩, hw'π⟩
        have hmem₁ : π (plaquetteHolonomy4D U p.1) ∈ π '' V₁ := ⟨w', hw'V₁, hw'π⟩
        have hw_eq : w' = w_loc p.1 := ((hloc_props _ hmem₁).2.2.1 w' hw'V₁).mp hw'π
        have hw_val : w_fn p.1 = w_loc p.1 := by
          dsimp only [w_fn]; simp only [hp, ↓reduceIte]
        have hz_val : (z_fn p.1).1 = plaquetteHolonomy4D U p.1 * (w_loc p.1)⁻¹ := by
          dsimp only [z_fn]; simp only [hp, ↓reduceDIte]
        refine ⟨?_, ?_, ?_⟩
        · rw [hw_val, ← hw_eq]; exact hw'V₁
        · rw [hw_val, ← hw_eq]; exact hw'def.le
        · rw [hz_val, hw_val, inv_mul_cancel_right]
      have hface_d : ∀ c : Cube4D (cube4 M), relBoxCubePred M L z₀ c → ∀ i : Fin 6,
          w_fn (cubeFacePlaq c i) ∈ V₁ ∧
            plaquetteHolonomy4D U (cubeFacePlaq c i) =
              (z_fn (cubeFacePlaq c i)).1 * w_fn (cubeFacePlaq c i) := by
        intro c hc i
        by_cases hp : relBoxPlaqPred M L z₀ (cubeFacePlaq c i)
        · have hd := hint_d ⟨cubeFacePlaq c i, hp⟩
          exact ⟨hd.1, hd.2.2⟩
        · have hc_mem : c ∈ Finset.univ.filter (relBoxCubePred M L z₀) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩
          have hv1' : plaquetteHolonomy4D U (cubeFacePlaq c i) ∈ V₁' :=
            hδ_sc_in_V₁' _ (hno_bdry c hc_mem i hp)
          have hw_val : w_fn (cubeFacePlaq c i) = plaquetteHolonomy4D U (cubeFacePlaq c i) := by
            dsimp only [w_fn]; simp only [hp, ↓reduceIte]
          have hz_val : z_fn (cubeFacePlaq c i) = 1 := hz_out _ hp
          refine ⟨?_, ?_⟩
          · rw [hw_val]; exact hv1'.1
          · rw [hz_val, hw_val, Subgroup.coe_one, one_mul]
      exact ⟨w_fn, z_fn, hz_out, hint_d, hface_d⟩
    obtain ⟨w_f, z_loc, hz_out_one, hint_decomp, hface_decomp⟩ := hex_lift
    have hz_closed : ∀ c : Cube4D (cube4 M), relBoxCubePred M L z₀ c →
        torusD2 (cube4 M) (Additive π.ker) (fun p ↦ Additive.ofMul (z_loc p)) c = 0 :=
      fun c hc ↦ relBox_bianchi_cocycle π hcent hV₁_symm hV₁_conj hprod6 hV₆_ker
        U w_f z_loc c (hface_decomp c hc)
    -- Apply `QTBC1b` (`relBox_H2_exact`) to `Additive.ofMul ∘ z_loc`
    have hz_supp : ∀ p : Plaquette4D (cube4 M), ¬ relBoxPlaqPred M L z₀ p →
        Additive.ofMul (z_loc p) = 0 := by
      intro p hp
      rw [hz_out_one p hp]
      rfl
    obtain ⟨η_add, hη_supp, hη_d1⟩ := relBox_H2_exact hL hM z₀
      (fun p ↦ Additive.ofMul (z_loc p)) hz_supp hz_closed
    let η_in0 : E_in → π.ker := fun e ↦ Additive.toMul (η_add e.1)
    have hext_eq : (fun e ↦ Additive.ofMul (extEta η_in0 e)) = η_add := by
      funext e
      dsimp only [extEta, η_in0]
      by_cases he : relBoxLinkPred M L z₀ e
      · simp only [he, ↓reduceDIte, ofMul_toMul]
      · simp only [he, ↓reduceDIte]
        exact (hη_supp e he).symm
    have hz_in_Bin : (fun p : P_in ↦ z_loc p.1) ∈ B_in := by
      refine Finset.mem_image.mpr ⟨η_in0, Finset.mem_univ η_in0, ?_⟩
      funext p
      dsimp only [d1_in]
      rw [hext_eq, hη_d1, toMul_ofMul]
    -- Apply `QMTD2a` via `coboundary_finset_pou_complement_le` on `P_in`
    let z₀_in : P_in → π.ker := fun p ↦ z_loc p.1
    have hw_off : ∀ (p : P_in) (z : π.ker), z ≠ z₀_in p →
        sheetWeight F_sc π α (z.1⁻¹ * plaquetteHolonomy4D U p.1) ≤
          Real.exp (-(α * (δ_Z / 2))) := by
      intro p z hzne
      have hd := hint_decomp p
      let z_rel : π.ker := (z₀_in p)⁻¹ * z
      have hzr_ne : z_rel ≠ 1 := fun h1 ↦ hzne (inv_mul_eq_one.mp h1).symm
      have harg : z.1⁻¹ * plaquetteHolonomy4D U p.1 = z_rel.1⁻¹ * w_f p.1 := by
        rw [hd.2.2]
        have hzr : z_rel.1 = (z_loc p.1).1⁻¹ * z.1 := rfl
        rw [hzr]
        simp only [_root_.mul_inv_rev, inv_inv, mul_assoc]
      rw [harg]
      exact hsupp_Z hα (w_f p.1) hd.2.1 z_rel hzr_ne
    have hcard_P : (Fintype.card P_in : ℝ) ≤ 6 * (L : ℝ) ^ 4 := by
      have hsub_c : Fintype.card P_in =
          (Finset.univ.filter (relBoxPlaqPred M L z₀)).card :=
        Fintype.card_of_subtype (Finset.univ.filter (relBoxPlaqPred M L z₀))
          (fun _ ↦ Finset.mem_filter_univ _)
      rw [hsub_c]
      exact_mod_cast card_relBoxPlaq_le hL hM z₀
    exact coboundary_finset_pou_complement_le
      (fun (p : P_in) (z : π.ker) ↦ sheetWeight F_sc π α (z.1⁻¹ * plaquetteHolonomy4D U p.1))
      (fun _ _ ↦ (hsw_pos α _).1.le)
      (fun p ↦ hsw_pou α (plaquetteHolonomy4D U p.1))
      B_in z₀_in hz_in_Bin (Real.exp_pos _).le hw_off hcard_P
  -- Step 5: Combine `B_in` Haar invariance + `prob_weighted_ratio_diff_le`
  have hintT_cont : Continuous (fun u_in : E_in → G_sc ↦
      relBoxIntBoltzmann s_tamed β M L z₀ (patchRelBoxLinks M L z₀ u_in W)) := by
    unfold relBoxIntBoltzmann
    exact Real.continuous_exp.comp (continuous_const.mul
      (continuous_finsetSum _ fun p _ ↦ hs_tamed_cont.comp
        ((continuous_plaquetteHolonomy4D G_sc p).comp (continuous_patchRelBoxLinks M L z₀ W))))
  have hW_u_cont : ∀ ω_in : P_in → π.ker,
      Continuous (fun u_in : E_in → G_sc ↦
        W_sheet ω_in (patchRelBoxLinks M L z₀ u_in W)) := fun ω_in ↦
    continuous_finsetProd Finset.univ fun p _ ↦ hsw_u_cont (ω_in p).1⁻¹ p.1
  let constOne : (Link4D (cube4 M) → G_sc) → ℝ := fun _ ↦ 1
  have hDB_raw := integral_finsetSum_eq_card_mul (relBoxHaar G_sc M L z₀) B_in
    (fun u_in ↦ relBoxIntBoltzmann s_pull β M L z₀ (patchRelBoxLinks M L z₀ u_in W))
    (fun u_in ↦ relBoxIntBoltzmann s_tamed β M L z₀ (patchRelBoxLinks M L z₀ u_in W))
    (fun ω_in u_in ↦ W_sheet ω_in (patchRelBoxLinks M L z₀ u_in W))
    hintB_cont hW_u_cont
    (fun ω_in hω ↦ by
      have h1 : (∫ u_in : E_in → G_sc,
            relBoxIntBoltzmann s_pull β M L z₀ (patchRelBoxLinks M L z₀ u_in W) *
              W_sheet ω_in (patchRelBoxLinks M L z₀ u_in W) ∂(relBoxHaar G_sc M L z₀)) =
          ∫ u_in : E_in → G_sc,
            relBoxIntBoltzmann s_pull β M L z₀ (patchRelBoxLinks M L z₀ u_in W) *
              W_sheet ω_in (patchRelBoxLinks M L z₀ u_in W) *
              constOne (patchRelBoxLinks M L z₀ u_in W) ∂(relBoxHaar G_sc M L z₀) :=
        integral_congr_ae (Eventually.of_forall fun _ ↦ (mul_one _).symm)
      exact h1.trans ((hBin_haar ω_in hω constOne continuous_const (fun _ _ ↦ rfl)).trans
        (integral_congr_ae (Eventually.of_forall fun u_in ↦ by
          dsimp only [constOne]
          rw [mul_one, ← htamed_int_eq]))))
  have hNB_eq := integral_mul_finsetSum_eq_card_mul (relBoxHaar G_sc M L z₀) B_in
    (fun u_in ↦ relBoxIntBoltzmann s_pull β M L z₀ (patchRelBoxLinks M L z₀ u_in W))
    (fun u_in ↦ relBoxIntBoltzmann s_tamed β M L z₀ (patchRelBoxLinks M L z₀ u_in W))
    (fun u_in ↦ Φ_sc (patchRelBoxLinks M L z₀ u_in W))
    (fun ω_in u_in ↦ W_sheet ω_in (patchRelBoxLinks M L z₀ u_in W))
    hintB_cont (hΦ_cont.comp (continuous_patchRelBoxLinks M L z₀ W)) hW_u_cont
    (fun ω_in hω ↦
      (hBin_haar ω_in hω Φ_sc hΦ_cont hΦ_inv).trans
        (integral_congr_ae (Eventually.of_forall fun u_in ↦ by
          dsimp only
          rw [← htamed_int_eq])))
  rw [hcond_eq s_pull hs_pull_cont, hcond_eq s_tamed hs_tamed_cont]
  exact prob_weighted_ratio_diff_le (relBoxHaar G_sc M L z₀)
    hintB_cont (fun _ ↦ Real.exp_pos _)
    hintT_cont (fun _ ↦ Real.exp_pos _)
    hwB_cont hwB_bounds
    (hΦ_cont.comp (continuous_patchRelBoxLinks M L z₀ W)) hB_Φ (fun _ ↦ hΦ_le _)
    hLF_meas hε_mon_nn hLF_prob_eq hwB_smallField hBin_pos hDB_raw hNB_eq

end RelativeBoxH2AndConditionalMonopoleBound

/-!
## Section 2 (`QTBC2`): `SO(3)` Physical-Volume Peierls Divergence Foil & Free `α` Schedule
-/

section SO3PhysicalVolumeFoilAndFreeAlpha

/-- **`QTBC2a` (`so3_twoLoop_physical_volume_peierls_diverges_foil` — zero open hypotheses):**
    Along `twoLoopBetaSchedule` on `so3IsCompactConnectedSimpleLieGroup` (`killingRatio = 1`,
    `oneLoopBetaSlope4D = 11 / (24 * π²)`), even at the maximal single-3-cube action span
    `24 * β_G(m)` (`6` faces times span `4`), the physical-volume defect union factor
    `(twoLoopSpacing ℓ_conf M₀ m) ^ (-(4 : ℤ)) * Real.exp (-24 * β_G(m))` diverges to `+∞` as
    `m → ∞` (`24 * c₁ * log 2 ≈ 0.773 < 4 * log 2 ≈ 2.773`), refuting unsubtracted union bounds
    over lattice defects in a fixed physical 4-volume on `SO(3)`. -/
theorem so3_twoLoop_physical_volume_peierls_diverges_foil
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀] (β_cross : ℝ) :
    Tendsto
      (fun m : ℕ ↦
        (twoLoopSpacing ℓ_conf M₀ m) ^ (-(4 : ℤ)) *
          Real.exp (-24 * twoLoopBetaSchedule (SONGroup 3)
            so3IsCompactConnectedSimpleLieGroup β_cross (fun _ ↦ 0) m))
      atTop atTop := by
  let L₃ := so3IsCompactConnectedSimpleLieGroup
  have hM₀_pos : 0 < M₀ := Nat.pos_of_ne_zero (NeZero.ne M₀)
  have hM₀_real : (0 : ℝ) < (M₀ : ℝ) := Nat.cast_pos.mpr hM₀_pos
  have hkr : killingRatio L₃ = 1 :=
    so3_killingRatio_eq_one_and_amplitudeRatio_eq_32_div_3.1
  have hsl := oneLoopSlope_and_dyadicStep_pos (SONGroup 3) L₃
  set c₁ : ℝ := oneLoopBetaSlope4D (SONGroup 3) L₃
  have hc₁_pos : 0 < c₁ := hsl.1
  have hc₁_val : c₁ = 11 / (24 * Real.pi ^ 2) := by
    rw [hsl.2.2.1, hkr, mul_one]
  -- `π > 3` implies `24 * c₁ = 11 / π² < 11 / 9`, so `24 * c₁ * (1 + 51 / 121) < 2`
  have hpi_gt3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_sq : (9 : ℝ) < Real.pi ^ 2 := by nlinarith
  have h24c₁_lt : 24 * c₁ < 11 / 9 := by
    rw [hc₁_val]
    have hdiv24 : (24 : ℝ) * (11 / (24 * Real.pi ^ 2)) = 11 / Real.pi ^ 2 := by
      field_simp
    rw [hdiv24]
    exact (div_lt_div_iff₀ (by positivity : (0 : ℝ) < Real.pi ^ 2) (by norm_num)).mpr
      (by nlinarith)
  have hcoef_lt2 : 24 * c₁ * (1 + 51 / 121 : ℝ) < 2 := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- For large `m`, `1 ≤ β_cross / c₁ + m * log 2`, so `log(...) ≤ β_cross / c₁ + m * log 2`
  have harg_top : Tendsto (fun m : ℕ ↦ β_cross / c₁ + (m : ℝ) * Real.log 2) atTop atTop :=
    tendsto_atTop_add_const_left atTop (β_cross / c₁)
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hlog2)
  have hev_ge1 : ∀ᶠ m : ℕ in atTop, 1 ≤ β_cross / c₁ + (m : ℝ) * Real.log 2 :=
    harg_top.eventually (eventually_ge_atTop 1)
  let A₀ : ℝ := ((M₀ : ℝ) / ℓ_conf) ^ 4 *
    Real.exp (-(24 * β_cross + 24 * c₁ * (51 / 121 : ℝ) * (|β_cross / c₁| + 1)))
  have hA₀_pos : 0 < A₀ := by dsimp only [A₀]; positivity
  have hexp_top : Tendsto (fun m : ℕ ↦ A₀ * Real.exp ((2 * Real.log 2) * (m : ℝ)))
      atTop atTop := by
    have hlin : Tendsto (fun m : ℕ ↦ (2 * Real.log 2) * (m : ℝ)) atTop atTop := by
      have hm := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const
        (by linarith : 0 < 2 * Real.log 2)
      exact hm.congr fun m ↦ mul_comm _ _
    exact (Real.tendsto_exp_atTop.comp hlin).const_mul_atTop hA₀_pos
  refine tendsto_atTop_mono' atTop ?_ hexp_top
  refine hev_ge1.mono fun m hm1 ↦ ?_
  dsimp only
  have harg_pos : 0 < β_cross / c₁ + (m : ℝ) * Real.log 2 := by linarith
  have hlog_le : Real.log (β_cross / c₁ + (m : ℝ) * Real.log 2) ≤
      |β_cross / c₁| + 1 + (m : ℝ) * Real.log 2 := by
    have h1 := Real.log_le_sub_one_of_pos harg_pos
    have h2 : β_cross / c₁ ≤ |β_cross / c₁| := le_abs_self _
    linarith
  have h24β_le : 24 * twoLoopBetaSchedule (SONGroup 3) L₃ β_cross (fun _ ↦ 0) m ≤
      (24 * β_cross + 24 * c₁ * (51 / 121 : ℝ) * (|β_cross / c₁| + 1)) +
        2 * ((m : ℝ) * Real.log 2) := by
    unfold twoLoopBetaSchedule
    dsimp only
    change 24 * (β_cross + (m : ℝ) * (c₁ * Real.log 2) +
        c₁ * (51 / 121 : ℝ) * Real.log (β_cross / c₁ + (m : ℝ) * Real.log 2) + 0) ≤ _
    have hm_nn : 0 ≤ (m : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg m) hlog2.le
    have hmul_log : (24 * c₁ * (51 / 121 : ℝ)) *
        Real.log (β_cross / c₁ + (m : ℝ) * Real.log 2) ≤
        (24 * c₁ * (51 / 121 : ℝ)) * (|β_cross / c₁| + 1 + (m : ℝ) * Real.log 2) :=
      mul_le_mul_of_nonneg_left hlog_le (by positivity)
    have hmul_slope : (24 * c₁ * (1 + 51 / 121 : ℝ)) * ((m : ℝ) * Real.log 2) ≤
        2 * ((m : ℝ) * Real.log 2) :=
      mul_le_mul_of_nonneg_right hcoef_lt2.le hm_nn
    linarith
  -- Express `(twoLoopSpacing ℓ_conf M₀ m) ^ (-4 : ℤ)` as `((M₀ / ℓ_conf) ^ 4) * exp(4 * m * log 2)`
  have hsp_zpow : (twoLoopSpacing ℓ_conf M₀ m) ^ (-(4 : ℤ)) =
      ((M₀ : ℝ) / ℓ_conf) ^ 4 * Real.exp (4 * ((m : ℝ) * Real.log 2)) := by
    unfold twoLoopSpacing dyadicConfBase
    rw [_root_.zpow_neg, zpow_ofNat, ← inv_pow, inv_div]
    push_cast
    have h2pow : ((2 : ℝ) ^ m) ^ 4 = Real.exp (4 * ((m : ℝ) * Real.log 2)) := by
      have h2e : (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      conv_lhs => rw [h2e, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
      congr 1
    calc ((2 : ℝ) ^ m * (M₀ : ℝ) / ℓ_conf) ^ 4
        = ((M₀ : ℝ) / ℓ_conf) ^ 4 * ((2 : ℝ) ^ m) ^ 4 := by ring
      _ = ((M₀ : ℝ) / ℓ_conf) ^ 4 * Real.exp (4 * ((m : ℝ) * Real.log 2)) := by rw [h2pow]
  rw [hsp_zpow]
  dsimp only [A₀]
  calc ((M₀ : ℝ) / ℓ_conf) ^ 4 *
          Real.exp (-(24 * β_cross + 24 * c₁ * (51 / 121 : ℝ) * (|β_cross / c₁| + 1))) *
          Real.exp ((2 * Real.log 2) * (m : ℝ))
      = ((M₀ : ℝ) / ℓ_conf) ^ 4 *
          Real.exp (-(24 * β_cross + 24 * c₁ * (51 / 121 : ℝ) * (|β_cross / c₁| + 1)) +
            (2 * Real.log 2) * (m : ℝ)) := by
          rw [mul_assoc, ← Real.exp_add]
    _ ≤ ((M₀ : ℝ) / ℓ_conf) ^ 4 *
          Real.exp (4 * ((m : ℝ) * Real.log 2) +
            (-24 * twoLoopBetaSchedule (SONGroup 3) L₃ β_cross (fun _ ↦ 0) m)) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          linarith
    _ = ((M₀ : ℝ) / ℓ_conf) ^ 4 * Real.exp (4 * ((m : ℝ) * Real.log 2)) *
          Real.exp (-24 * twoLoopBetaSchedule (SONGroup 3) L₃ β_cross (fun _ ↦ 0) m) := by
          rw [Real.exp_add, ← mul_assoc]

/-- Explicit center-sheet stiffness schedule `α_m := (2 / δ_Z) * (q * |log(a_lat m)| + m)`. -/
def freeAlphaSchedule (δ_Z : ℝ) (a_lat : ℕ → ℝ) (q m : ℕ) : ℝ :=
  (2 / δ_Z) * ((q : ℝ) * |Real.log (a_lat m)| + (m : ℝ))

/-- **`QTBC2b` (`free_alpha_schedule_beats_all_polynomial_scales` — zero open hypotheses):**
    Because the sheet stiffness `α` in `sheetTamedCoverPlaq` is a free variational parameter,
    setting `α_m := freeAlphaSchedule δ_Z a_lat q m` satisfies `0 ≤ α_m` and drives
    `(a_lat m) ^ (-(q : ℤ)) * Real.exp (-(α_m * (δ_Z / 2))) → 0` for every positive spacing
    sequence `a_lat` and every inverse polynomial power `q : ℕ`. -/
theorem free_alpha_schedule_beats_all_polynomial_scales
    {δ_Z : ℝ} (hδ_Z : 0 < δ_Z)
    (a_lat : ℕ → ℝ) (ha_pos : ∀ m : ℕ, 0 < a_lat m) (q : ℕ) :
    (∀ m : ℕ, 0 ≤ freeAlphaSchedule δ_Z a_lat q m) ∧
    Tendsto
      (fun m : ℕ ↦
        (a_lat m) ^ (-(q : ℤ)) *
          Real.exp (-(freeAlphaSchedule δ_Z a_lat q m * (δ_Z / 2))))
      atTop (𝓝 0) := by
  have hnn : ∀ m : ℕ, 0 ≤ freeAlphaSchedule δ_Z a_lat q m := fun m ↦ by
    unfold freeAlphaSchedule
    positivity
  refine ⟨hnn, ?_⟩
  have hexp_zero : Tendsto (fun m : ℕ ↦ Real.exp (-(m : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  refine squeeze_zero
    (fun m ↦ mul_nonneg (zpow_nonneg (ha_pos m).le _) (Real.exp_pos _).le)
    (fun m ↦ ?_) hexp_zero
  have ha_zpow : (a_lat m) ^ (-(q : ℤ)) = Real.exp (-((q : ℝ) * Real.log (a_lat m))) := by
    rw [_root_.zpow_neg, zpow_natCast]
    have ha_eq : a_lat m = Real.exp (Real.log (a_lat m)) := (Real.exp_log (ha_pos m)).symm
    conv_lhs => rw [ha_eq, ← Real.exp_nat_mul, ← Real.exp_neg]
  have hα_prod : freeAlphaSchedule δ_Z a_lat q m * (δ_Z / 2) =
      (q : ℝ) * |Real.log (a_lat m)| + (m : ℝ) := by
    unfold freeAlphaSchedule
    have hne : δ_Z ≠ 0 := hδ_Z.ne'
    field_simp [hne]
  rw [ha_zpow, hα_prod, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have habs : -Real.log (a_lat m) ≤ |Real.log (a_lat m)| := neg_le_abs _
  have hmul : (q : ℝ) * (-Real.log (a_lat m)) ≤ (q : ℝ) * |Real.log (a_lat m)| :=
    mul_le_mul_of_nonneg_left habs (Nat.cast_nonneg q)
  linarith

end SO3PhysicalVolumeFoilAndFreeAlpha

/-!
## Section 3 (`QTBC3`): Makeenko–Polikarpov Quartic Lie-Algebra Vertex & 4D Curl Trace Identity
-/

section MakeenkoPolikarpovQuarticAndCurlTrace

private lemma re_trace_zero_of_skew_mat {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : Aᴴ = -A) :
    (Matrix.trace A).re = 0 := by
  have h1 : (Matrix.trace (Aᴴ)).re = (Matrix.trace A).re := by
    unfold Matrix.trace Matrix.diag
    simp only [Matrix.conjTranspose_apply, Complex.re_sum, Complex.star_def, Complex.conj_re]
  have h2 : (Matrix.trace (Aᴴ)).re = -(Matrix.trace A).re := by
    rw [hA, Matrix.trace_neg, Complex.neg_re]
  linarith

private lemma re_trace_sq_of_skew_mat {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : Aᴴ = -A) :
    (Matrix.trace (A ^ 2)).re = -frobNorm A ^ 2 := by
  have hsq : A ^ 2 = -(Aᴴ * A) := by
    rw [pow_two, hA, Matrix.neg_mul, neg_neg]
  rw [hsq, Matrix.trace_neg, Complex.neg_re]
  change -frobInner A A = -frobNorm A ^ 2
  rw [frobInner_self_eq_frobNorm_sq]

private lemma skew_pow_three_mat {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : Aᴴ = -A) :
    (A ^ 3)ᴴ = -(A ^ 3) := by
  have h3 : A ^ 3 = A * A * A := by rw [pow_succ, pow_two]
  rw [h3, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hA]
  noncomm_ring

private lemma skew_pow_five_mat {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : Aᴴ = -A) :
    (A ^ 5)ᴴ = -(A ^ 5) := by
  have h5 : A ^ 5 = A ^ 3 * A * A := by
    have h5eq : (5 : ℕ) = 3 + 1 + 1 := rfl
    rw [h5eq, pow_succ, pow_succ]
  rw [h5, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, skew_pow_three_mat hA, hA]
  noncomm_ring

private lemma abs_re_trace_le_dim_frob_mat {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) :
    |(Matrix.trace M).re| ≤ (d : ℝ) * frobNorm M := by
  unfold Matrix.trace Matrix.diag
  rw [Complex.re_sum]
  calc |∑ i : Fin d, (M i i).re|
      ≤ ∑ i : Fin d, |(M i i).re| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin d, frobNorm M := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact (Complex.abs_re_le_norm (M i i)).trans (matrix_entry_norm_le_frobNorm M i i)
    _ = (d : ℝ) * frobNorm M := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma factorial_mul_720_le (k : ℕ) : 720 * Nat.factorial k ≤ Nat.factorial (k + 6) := by
  rw [Nat.factorial_succ (k + 5), Nat.factorial_succ (k + 4), Nat.factorial_succ (k + 3),
    Nat.factorial_succ (k + 2), Nat.factorial_succ (k + 1), Nat.factorial_succ k]
  have h720 : 720 ≤ (k + 5 + 1) * ((k + 4 + 1) *
      ((k + 3 + 1) * ((k + 2 + 1) * ((k + 1 + 1) * (k + 1))))) := by
    calc 720 = 6 * (5 * (4 * (3 * (2 * 1)))) := by norm_num
      _ ≤ (k + 5 + 1) * ((k + 4 + 1) *
            ((k + 3 + 1) * ((k + 2 + 1) * ((k + 1 + 1) * (k + 1))))) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega)
            (Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega)
              (Nat.mul_le_mul (by omega) (by omega)))))
  calc 720 * Nat.factorial k
      ≤ ((k + 5 + 1) * ((k + 4 + 1) *
          ((k + 3 + 1) * ((k + 2 + 1) * ((k + 1 + 1) * (k + 1)))))) * Nat.factorial k :=
        Nat.mul_le_mul_right _ h720
    _ = (k + 5 + 1) * ((k + 4 + 1) * ((k + 3 + 1) * ((k + 2 + 1) *
          ((k + 1 + 1) * ((k + 1) * Nat.factorial k))))) := by ring

private lemma rat_inv_factorial_smul_real_mat {d : ℕ} (n : ℕ) (M : Matrix (Fin d) (Fin d) ℂ) :
    ((Nat.factorial n : ℚ)⁻¹) • M = (((Nat.factorial n : ℝ))⁻¹) • M := by
  ext i j
  simp [Rat.smul_def, Complex.real_smul]

private lemma frobNorm_exp_sub_quintic_le {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (NormedSpace.exp A -
      (1 + A + (1 / 2 : ℝ) • A ^ 2 + (1 / 6 : ℝ) • A ^ 3 +
        (1 / 24 : ℝ) • A ^ 4 + (1 / 120 : ℝ) • A ^ 5)) ≤
      (1 / 720 : ℝ) * Real.exp (frobNorm A) * frobNorm A ^ 6 := by
  have hshift := (hasSum_nat_add_iff' 6).mpr (matrix_exp_hasSum A)
  have hfirst6 : (∑ i ∈ Finset.range 6, ((Nat.factorial i : ℚ)⁻¹) • A ^ i) =
      1 + A + (1 / 2 : ℝ) • A ^ 2 + (1 / 6 : ℝ) • A ^ 3 +
        (1 / 24 : ℝ) • A ^ 4 + (1 / 120 : ℝ) • A ^ 5 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    rw [rat_inv_factorial_smul_real_mat 0, rat_inv_factorial_smul_real_mat 1,
      rat_inv_factorial_smul_real_mat 2, rat_inv_factorial_smul_real_mat 3,
      rat_inv_factorial_smul_real_mat 4, rat_inv_factorial_smul_real_mat 5]
    norm_num [Nat.factorial]
  rw [hfirst6] at hshift
  let b : ℕ → ℝ := fun k ↦
    ((Nat.factorial k : ℝ)⁻¹ * frobNorm A ^ k) * ((1 / 720 : ℝ) * frobNorm A ^ 6)
  have hb_has : HasSum b (Real.exp (frobNorm A) * ((1 / 720 : ℝ) * frobNorm A ^ 6)) :=
    (real_exp_hasSum (frobNorm A)).mul_right ((1 / 720 : ℝ) * frobNorm A ^ 6)
  have hterm : ∀ k : ℕ, frobNorm (((Nat.factorial (k + 6) : ℚ)⁻¹) • A ^ (k + 6)) ≤ b k := by
    intro k
    rw [rat_inv_factorial_smul_real_mat, frobNorm_smul,
      abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    have hpow : frobNorm (A ^ (k + 6)) ≤ frobNorm A ^ (k + 6) :=
      frobNorm_pow_le_of_pos (by omega) A
    have hfac_pos : (0 : ℝ) < 720 * (Nat.factorial k : ℝ) := by
      have hk : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
      linarith
    have hfac_inv : (((Nat.factorial (k + 6) : ℝ))⁻¹) ≤ (720 * (Nat.factorial k : ℝ))⁻¹ :=
      inv_anti₀ hfac_pos (by exact_mod_cast factorial_mul_720_le k)
    calc (((Nat.factorial (k + 6) : ℝ))⁻¹) * frobNorm (A ^ (k + 6))
        ≤ ((720 * (Nat.factorial k : ℝ))⁻¹) * frobNorm A ^ (k + 6) :=
          mul_le_mul hfac_inv hpow (frobNorm_nonneg _) (by positivity)
      _ = b k := by
          dsimp only [b]
          rw [mul_inv, pow_add]
          ring
  have htsum := (hasSum_matrix_and_frobNorm_le hb_has.summable hterm).2
  rw [hshift.tsum_eq, hb_has.tsum_eq] at htsum
  calc frobNorm (NormedSpace.exp A -
          (1 + A + (1 / 2 : ℝ) • A ^ 2 + (1 / 6 : ℝ) • A ^ 3 +
            (1 / 24 : ℝ) • A ^ 4 + (1 / 120 : ℝ) • A ^ 5))
      ≤ Real.exp (frobNorm A) * ((1 / 720 : ℝ) * frobNorm A ^ 6) := htsum
    _ = (1 / 720 : ℝ) * Real.exp (frobNorm A) * frobNorm A ^ 6 := by ring

private lemma re_trace_exp_deficit_sixth {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : Aᴴ = -A) :
    |((d : ℝ) - (Matrix.trace (NormedSpace.exp A)).re) -
        ((1 / 2 : ℝ) * frobNorm A ^ 2 - (1 / 24 : ℝ) * (Matrix.trace (A ^ 4)).re)| ≤
      ((d : ℝ) / 720) * Real.exp (frobNorm A) * frobNorm A ^ 6 := by
  set P : Matrix (Fin d) (Fin d) ℂ :=
    1 + A + (1 / 2 : ℝ) • A ^ 2 + (1 / 6 : ℝ) • A ^ 3 +
      (1 / 24 : ℝ) • A ^ 4 + (1 / 120 : ℝ) • A ^ 5
  set R : Matrix (Fin d) (Fin d) ℂ := NormedSpace.exp A - P
  have hexp_eq : NormedSpace.exp A = P + R := by dsimp only [R]; abel
  have htr_one : (Matrix.trace (1 : Matrix (Fin d) (Fin d) ℂ)).re = (d : ℝ) := by
    simp [Matrix.trace_one]
  have htr_smul : ∀ (c : ℝ) (M : Matrix (Fin d) (Fin d) ℂ),
      (Matrix.trace (c • M)).re = c * (Matrix.trace M).re := fun c M ↦ by
    rw [Matrix.trace_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  have htr_P : (Matrix.trace P).re =
      (d : ℝ) - (1 / 2 : ℝ) * frobNorm A ^ 2 + (1 / 24 : ℝ) * (Matrix.trace (A ^ 4)).re := by
    dsimp only [P]
    rw [Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
      Matrix.trace_add, Matrix.trace_add,
      Complex.add_re, Complex.add_re, Complex.add_re, Complex.add_re, Complex.add_re,
      htr_one, re_trace_zero_of_skew_mat hA, htr_smul, re_trace_sq_of_skew_mat hA,
      htr_smul, re_trace_zero_of_skew_mat (skew_pow_three_mat hA),
      htr_smul, htr_smul, re_trace_zero_of_skew_mat (skew_pow_five_mat hA)]
    ring
  have hdiff_eq : ((d : ℝ) - (Matrix.trace (NormedSpace.exp A)).re) -
      ((1 / 2 : ℝ) * frobNorm A ^ 2 - (1 / 24 : ℝ) * (Matrix.trace (A ^ 4)).re) =
      -(Matrix.trace R).re := by
    rw [hexp_eq, Matrix.trace_add, Complex.add_re, htr_P]
    ring
  rw [hdiff_eq, abs_neg]
  calc |(Matrix.trace R).re|
      ≤ (d : ℝ) * frobNorm R := abs_re_trace_le_dim_frob_mat R
    _ ≤ (d : ℝ) * ((1 / 720 : ℝ) * Real.exp (frobNorm A) * frobNorm A ^ 6) :=
        mul_le_mul_of_nonneg_left (frobNorm_exp_sub_quintic_le A) (Nat.cast_nonneg d)
    _ = ((d : ℝ) / 720) * Real.exp (frobNorm A) * frobNorm A ^ 6 := by ring

/-- **`QTBC3a` (`matched_wilsonAction_quartic_vertex_and_sixth_order_rem` — zero open hypotheses):**
    Refines `QCU5` using skew-Hermitian odd-power trace vanishing (`Re Tr(X^3) = Re Tr(X^5) = 0`)
    to isolate the exact Makeenko–Polikarpov / Hasenfratz–Hasenfratz quartic Lie-algebra vertex
    `(1 / 24) * (r_K * Re Tr(X^4) - Re Tr((Φ X)^4))` between `L.repDim - matrixPlaq L u` and
    `r_K * (d_sc - F_sc.wilsonPlaq g_sc)` up to an explicit `O(frobNorm X.1 ^ 6)` remainder for
    `frobNorm X.1 ≤ 1`. -/
theorem matched_wilsonAction_quartic_vertex_and_sixth_order_rem
    {G_sc G : Type*} [Group G_sc] [TopologicalSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (Φ : F_sc.lieAlg ≃ₗ[ℝ] lieTangent (carrierRange L) (isClosed_carrierRange L))
    (hΦ_brack : ∀ A B : F_sc.lieAlg,
      (Φ ⟨A.1 * B.1 - B.1 * A.1, F_sc.hLie_brack A.1 A.2 B.1 B.2⟩).1 =
        (Φ A).1 * (Φ B).1 - (Φ B).1 * (Φ A).1) :
    let r_K : ℝ := killingCouplingRatio F_sc L
    let C_6 : ℝ :=
      r_K * ((d_sc : ℝ) / 720) * Real.exp 1 +
        ((L.repDim : ℝ) / 720) * Real.exp (Real.sqrt r_K) * r_K ^ 3
    0 < C_6 ∧
    ∀ (X : F_sc.lieAlg), frobNorm X.1 ≤ 1 →
      ∀ {g_sc : G_sc}, F_sc.rep.ρ g_sc = NormedSpace.exp X.1 →
      ∀ {u : carrierRange L},
        ((u.1 : Matrix.unitaryGroup (Fin L.repDim) ℂ) :
          Matrix (Fin L.repDim) (Fin L.repDim) ℂ) = NormedSpace.exp (Φ X).1 →
      |(((L.repDim : ℝ) - matrixPlaq L u) - r_K * ((d_sc : ℝ) - F_sc.wilsonPlaq g_sc)) -
          (1 / 24 : ℝ) * (r_K * (Matrix.trace (X.1 ^ 4)).re -
            (Matrix.trace ((Φ X).1 ^ 4)).re)| ≤
        C_6 * frobNorm X.1 ^ 6 := by
  intro r_K C_6
  have hcR : 0 < F_sc.c_R := F_sc.hc_R_pos
  have hkL : 0 < killingRatio L := killingRatio_pos L
  have hrK_pos : 0 < r_K := div_pos hcR hkL
  have hd_sc : (0 : ℝ) < (d_sc : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) F_sc.two_le_dim)
  have hd_G : (0 : ℝ) < (L.repDim : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) L.hrepDim)
  have hC6_pos : 0 < C_6 := by dsimp only [C_6]; positivity
  refine ⟨hC6_pos, fun X hX1 {g_sc} hg_sc {u} hu ↦ ?_⟩
  have hX_sk : X.1ᴴ = -X.1 := F_sc.hLie_skew X.1 X.2
  have hΦ_sk : (Φ X).1ᴴ = -(Φ X).1 := (Φ X).2.1
  have hsq_match := killingMatched_frobNorm_sq_eq F_sc L Φ hΦ_brack X
  -- `frobNorm (Φ X).1 ^ 2 = r_K * frobNorm X.1 ^ 2`
  have hnorm_Φ_sq : frobNorm (Φ X).1 ^ 2 = r_K * frobNorm X.1 ^ 2 := by
    have hkL_ne : killingRatio L ≠ 0 := hkL.ne'
    dsimp only [r_K, killingCouplingRatio]
    exact eq_of_sub_eq_zero (by
      have h : killingRatio L * frobNorm (Φ X).1 ^ 2 - F_sc.c_R * frobNorm X.1 ^ 2 = 0 :=
        sub_eq_zero.mpr hsq_match.symm
      field_simp [hkL_ne]
      linarith)
  have hnorm_Φ_le : frobNorm (Φ X).1 ≤ Real.sqrt r_K := by
    have hsq_le : frobNorm (Φ X).1 ^ 2 ≤ (Real.sqrt r_K) ^ 2 := by
      rw [hnorm_Φ_sq, Real.sq_sqrt hrK_pos.le]
      have hX_sq : frobNorm X.1 ^ 2 ≤ 1 := by
        have h := pow_le_pow_left₀ (frobNorm_nonneg X.1) hX1 2
        simpa using h
      nlinarith
    have h1 := Real.sqrt_le_sqrt hsq_le
    rwa [Real.sqrt_sq (frobNorm_nonneg _), Real.sqrt_sq (Real.sqrt_nonneg _)] at h1
  have hnorm_Φ_pow6 : frobNorm (Φ X).1 ^ 6 = r_K ^ 3 * frobNorm X.1 ^ 6 := by
    calc frobNorm (Φ X).1 ^ 6 = (frobNorm (Φ X).1 ^ 2) ^ 3 := by ring
      _ = (r_K * frobNorm X.1 ^ 2) ^ 3 := by rw [hnorm_Φ_sq]
      _ = r_K ^ 3 * frobNorm X.1 ^ 6 := by ring
  -- Evaluate `F_sc.wilsonPlaq g_sc` and `matrixPlaq L u`
  have hw_sc : F_sc.wilsonPlaq g_sc = (Matrix.trace (NormedSpace.exp X.1)).re := by
    unfold FaithfulGaugeCarrier.wilsonPlaq ContUnitaryRep.char
    rw [hg_sc]
  have hw_G : matrixPlaq L u = (Matrix.trace (NormedSpace.exp (Φ X).1)).re := by
    unfold matrixPlaq charPlaq carrierRangeRep ContUnitaryRep.char
    rw [← hu]
  have hb_sc := re_trace_exp_deficit_sixth hX_sk
  rw [← hw_sc] at hb_sc
  have hb_G := re_trace_exp_deficit_sixth hΦ_sk
  rw [← hw_G] at hb_G
  set E_sc : ℝ := ((d_sc : ℝ) - F_sc.wilsonPlaq g_sc) -
    ((1 / 2 : ℝ) * frobNorm X.1 ^ 2 - (1 / 24 : ℝ) * (Matrix.trace (X.1 ^ 4)).re)
  set E_G : ℝ := ((L.repDim : ℝ) - matrixPlaq L u) -
    ((1 / 2 : ℝ) * frobNorm (Φ X).1 ^ 2 - (1 / 24 : ℝ) * (Matrix.trace ((Φ X).1 ^ 4)).re)
  have hid : (((L.repDim : ℝ) - matrixPlaq L u) - r_K * ((d_sc : ℝ) - F_sc.wilsonPlaq g_sc)) -
      (1 / 24 : ℝ) * (r_K * (Matrix.trace (X.1 ^ 4)).re - (Matrix.trace ((Φ X).1 ^ 4)).re) =
      E_G - r_K * E_sc := by
    dsimp only [E_G, E_sc]
    rw [hnorm_Φ_sq]
    ring
  rw [hid]
  have hb_sc' : |r_K * E_sc| ≤ r_K * ((d_sc : ℝ) / 720) * Real.exp 1 * frobNorm X.1 ^ 6 := by
    rw [abs_mul, abs_of_pos hrK_pos]
    calc r_K * |E_sc|
        ≤ r_K * (((d_sc : ℝ) / 720) * Real.exp (frobNorm X.1) * frobNorm X.1 ^ 6) :=
          mul_le_mul_of_nonneg_left hb_sc hrK_pos.le
      _ ≤ r_K * (((d_sc : ℝ) / 720) * Real.exp 1 * frobNorm X.1 ^ 6) := by
          refine mul_le_mul_of_nonneg_left ?_ hrK_pos.le
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (frobNorm_nonneg _) 6)
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hX1) (by positivity)
      _ = r_K * ((d_sc : ℝ) / 720) * Real.exp 1 * frobNorm X.1 ^ 6 := by ring
  have hb_G' : |E_G| ≤
      ((L.repDim : ℝ) / 720) * Real.exp (Real.sqrt r_K) * r_K ^ 3 * frobNorm X.1 ^ 6 := by
    calc |E_G|
        ≤ ((L.repDim : ℝ) / 720) * Real.exp (frobNorm (Φ X).1) * frobNorm (Φ X).1 ^ 6 := hb_G
      _ ≤ ((L.repDim : ℝ) / 720) * Real.exp (Real.sqrt r_K) * (r_K ^ 3 * frobNorm X.1 ^ 6) := by
          rw [hnorm_Φ_pow6]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hnorm_Φ_le) (by positivity)
      _ = ((L.repDim : ℝ) / 720) * Real.exp (Real.sqrt r_K) * r_K ^ 3 * frobNorm X.1 ^ 6 := by
          ring
  calc |E_G - r_K * E_sc|
      ≤ |E_G| + |r_K * E_sc| := abs_sub _ _
    _ ≤ ((L.repDim : ℝ) / 720) * Real.exp (Real.sqrt r_K) * r_K ^ 3 * frobNorm X.1 ^ 6 +
          r_K * ((d_sc : ℝ) / 720) * Real.exp 1 * frobNorm X.1 ^ 6 :=
        add_le_add hb_G' hb_sc'
    _ = C_6 * frobNorm X.1 ^ 6 := by dsimp only [C_6]; ring

/-- **`QTBC3b` (`hyperoctahedral_plaquette_curl_trace_sum_eq_three` — zero open hypotheses):**
    In `d = 4` Euclidean dimensions, for every nonzero wavevector `k : Fin 4 → ℝ`
    (`∑ ρ : Fin 4, (k ρ) ^ 2 ≠ 0`), summing the Feynman-gauge plaquette curl trace
    `((k p.1.1) ^ 2 + (k p.1.2) ^ 2) / ∑ ρ : Fin 4, (k ρ) ^ 2` over all `6` oriented coordinate
    planes `p : Plane4D` equals `3` identically (`3 / 6 = 1 / 2` per plaquette, the universal
    1-loop tadpole weight entering Hasenfratz–Hasenfratz `Δβ_1loop`). -/
theorem hyperoctahedral_plaquette_curl_trace_sum_eq_three
    (k : Fin 4 → ℝ) (hk : ∑ ρ : Fin 4, (k ρ) ^ 2 ≠ 0) :
    (∑ p : Plane4D, ((k p.1.1) ^ 2 + (k p.1.2) ^ 2) / ∑ ρ : Fin 4, (k ρ) ^ 2) = 3 := by
  rw [← Finset.sum_div]
  have hnum : (∑ p : Plane4D, ((k p.1.1) ^ 2 + (k p.1.2) ^ 2)) =
      3 * ∑ ρ : Fin 4, (k ρ) ^ 2 := by
    have hsub : (∑ p : Plane4D, ((k p.1.1) ^ 2 + (k p.1.2) ^ 2)) =
        ∑ pq : Fin 4 × Fin 4, if pq.1 < pq.2 then (k pq.1) ^ 2 + (k pq.2) ^ 2 else 0 := by
      rw [← Finset.sum_filter]
      exact (Finset.sum_subtype
        (Finset.univ.filter (fun pq : Fin 4 × Fin 4 ↦ pq.1 < pq.2))
        (fun pq ↦ Finset.mem_filter_univ pq)
        (fun pq : Fin 4 × Fin 4 ↦ (k pq.1) ^ 2 + (k pq.2) ^ 2)).symm
    rw [hsub, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_four]
    norm_num [Fin.lt_def]
    ring
  rw [hnum, mul_div_cancel_right₀ 3 hk]

end MakeenkoPolikarpovQuarticAndCurlTrace

/-!
## Section 4 (`QTBC4`): Thick-Annulus Collar-Oscillation Bound, Faithful Self-Consistency, &
Two-Bridge `siteCorr` Weld
-/

section ThickAnnulusAndTwoBridgeWeld

private lemma ymExpect4D_add_const_eq
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    {Φ : (Link4D N → G) → ℝ} (hΦ : Continuous Φ) (c₀ : ℝ) :
    ymExpect4D G s β N (fun U ↦ Φ U + c₀) = ymExpect4D G s β N Φ + c₀ := by
  have hadd := Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add G hs β N
    (F := Φ) (F' := fun _ ↦ c₀) hΦ
    (continuous_const : Continuous fun _ : Link4D N → G ↦ c₀)
  have hconst := Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs β N c₀
  exact hadd.trans (congrArg (ymExpect4D G s β N Φ + ·) hconst)

private lemma ballCondExpect_add_const_eq
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (M r : ℕ) [NeZero M]
    (z : Site4D (cube4 M))
    {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ) (c₀ : ℝ)
    (W : Link4D (cube4 M) → G) :
    ballCondExpect G s β M r z (fun U ↦ Φ U + c₀) W =
      ballCondExpect G s β M r z Φ W + c₀ := by
  have : IsProbabilityMeasure (ballLinkHaar G M r z) := by
    unfold ballLinkHaar; infer_instance
  have hZ_pos := ballCondPartition_pos G hs β M r z W
  have hpatch : Continuous (fun u_in ↦ patchBallLinks M r z u_in W) :=
    continuous_pi fun e ↦ by
      unfold patchBallLinks
      by_cases he : ballLinkPred M r z e
      · simp only [he, ↓reduceDIte]
        exact continuous_apply (⟨e, he⟩ : Subtype (ballLinkPred M r z))
      · simp only [he, ↓reduceDIte]
        exact continuous_const
  have hw_cont : Continuous (fun u_in ↦ wilsonBoltzmann4D s β (patchBallLinks M r z u_in W)) :=
    (continuous_wilsonBoltzmann4D G hs β).comp hpatch
  have hf1_int : Integrable
      (fun u_in ↦ wilsonBoltzmann4D s β (patchBallLinks M r z u_in W) *
        Φ (patchBallLinks M r z u_in W))
      (ballLinkHaar G M r z) :=
    (hw_cont.mul (hΦ.comp hpatch)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hf2_int : Integrable
      (fun u_in ↦ wilsonBoltzmann4D s β (patchBallLinks M r z u_in W) * c₀)
      (ballLinkHaar G M r z) :=
    (hw_cont.mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  unfold ballCondExpect
  have hpt : (fun u_in ↦ wilsonBoltzmann4D s β (patchBallLinks M r z u_in W) *
        (Φ (patchBallLinks M r z u_in W) + c₀)) =
      fun u_in ↦ wilsonBoltzmann4D s β (patchBallLinks M r z u_in W) *
          Φ (patchBallLinks M r z u_in W) +
        wilsonBoltzmann4D s β (patchBallLinks M r z u_in W) * c₀ := by
    funext u_in; ring
  rw [hpt, integral_add hf1_int hf2_int, integral_mul_const]
  change ((∫ u_in, wilsonBoltzmann4D s β (patchBallLinks M r z u_in W) *
        Φ (patchBallLinks M r z u_in W) ∂(ballLinkHaar G M r z)) +
      ballCondPartition G s β M r z W * c₀) /
    ballCondPartition G s β M r z W = _
  rw [add_div, mul_div_cancel_left₀ c₀ hZ_pos.ne']

/-- **`QTBC4a` (`annulusCondCentred_add_const_and_collar_oscillation_le` — zero open hypotheses):**
    1. Adding any configuration-independent constant `c₀ : ℝ` (`ψ' z U := ψ z U + c₀`, such as a
       uniform tadpole / free-energy counterterm) cancels identically out of BOTH `centred` AND
       `annulusCondCentred`;
    2. Whenever `1 ≤ R`, `ψ` is shift-covariant, and pairwise boundary oscillation of
       `ballCondExpect G s β M (R + j.1) z (ψ z)` across `W₁, W₂` is bounded by `ω_col`
       (`0 ≤ ω_col`), `|annulusCondCentred G s β M R ψ z W| ≤ ω_col` uniformly in `W`. -/
theorem annulusCondCentred_add_const_and_collar_oscillation_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M : ℕ} [NeZero M]
    {ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ}
    (hψ_cont : ∀ z : Site4D (cube4 M), Continuous (ψ z)) :
    (∀ (c₀ : ℝ) (z : Site4D (cube4 M)) (U : Link4D (cube4 M) → G),
      centred s β (cube4 M) (fun x V ↦ ψ x V + c₀) z U = centred s β (cube4 M) ψ z U) ∧
    (∀ (R : ℕ) (c₀ : ℝ) (z : Site4D (cube4 M)) (W : Link4D (cube4 M) → G),
      annulusCondCentred G s β M R (fun x V ↦ ψ x V + c₀) z W =
        annulusCondCentred G s β M R ψ z W) ∧
    (∀ {R : ℕ}, 1 ≤ R →
      (∀ (x v : Site4D (cube4 M)) (U : Link4D (cube4 M) → G),
        ψ (x + v) (shiftConfig v U) = ψ x U) →
      ∀ (z : Site4D (cube4 M)) {ω_col : ℝ}, 0 ≤ ω_col →
      (∀ (j : Fin R) (W₁ W₂ : Link4D (cube4 M) → G),
        |ballCondExpect G s β M (R + j.1) z (ψ z) W₁ -
          ballCondExpect G s β M (R + j.1) z (ψ z) W₂| ≤ ω_col) →
      ∀ W : Link4D (cube4 M) → G,
        |annulusCondCentred G s β M R ψ z W| ≤ ω_col) := by
  have hfm_add : ∀ c₀ : ℝ,
      fieldMean s β (cube4 M) (fun x V ↦ ψ x V + c₀) = fieldMean s β (cube4 M) ψ + c₀ :=
    fun c₀ ↦ ymExpect4D_add_const_eq G hs β (cube4 M) (hψ_cont 0) c₀
  refine ⟨?_, ?_, ?_⟩
  · intro c₀ z U
    unfold centred
    rw [hfm_add c₀]
    ring
  · intro R c₀ z W
    unfold annulusCondCentred
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ballCondExpect_add_const_eq G hs β M (R + j.1) z (hψ_cont z) c₀ W, hfm_add c₀]
    ring
  · intro R hR hψ_shift z ω_col hω_nn hosc W
    have _ := hω_nn
    -- Shift invariance gives `fieldMean s β (cube4 M) ψ = ymExpect4D G s β (cube4 M) (ψ z)`
    have hfm_z : fieldMean s β (cube4 M) ψ = ymExpect4D G s β (cube4 M) (ψ z) :=
      (Aperanton.Peristrophe.ymExpect4D_site_const (G := G) s β ψ hψ_shift z).symm
    have hterm_le : ∀ j : Fin R,
        |ballCondExpect G s β M (R + j.1) z (ψ z) W - fieldMean s β (cube4 M) ψ| ≤ ω_col := by
      intro j
      set f_j := ballCondExpect G s β M (R + j.1) z (ψ z)
      have hfj_cont : Continuous f_j :=
        (continuous_ballCondExpect G hs β M (R + j.1) z (hψ_cont z)).2
      have htower : ymExpect4D G s β (cube4 M) (ψ z) = ymExpect4D G s β (cube4 M) f_j := by
        have ht := ymExpect4D_mul_ballCondExpect_eq G hs β z (r := R + j.1)
          (G_ext := fun _ ↦ 1) continuous_const (hψ_cont z) (fun _ _ _ ↦ rfl)
        simpa only [one_mul] using ht
      have hdiff_exp : f_j W - fieldMean s β (cube4 M) ψ =
          ymExpect4D G s β (cube4 M) (fun W' ↦ f_j W - f_j W') := by
        rw [hfm_z, htower]
        have hsub := Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub G hs β (cube4 M)
          (F := fun _ ↦ f_j W) (F' := f_j) continuous_const hfj_cont
        have hc := Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs β (cube4 M) (f_j W)
        linarith
      rw [hdiff_exp]
      exact Aperanton.WilsonTimeSymmetries4D.abs_ymExpect4D_le G hs β (cube4 M)
        (continuous_const.sub hfj_cont) (fun W' ↦ hosc j W W')
    have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
    unfold annulusCondCentred
    rw [abs_mul, abs_of_pos (one_div_pos.mpr hR_pos)]
    calc (1 / (R : ℝ)) * |∑ j : Fin R,
            (ballCondExpect G s β M (R + j.1) z (ψ z) W - fieldMean s β (cube4 M) ψ)|
        ≤ (1 / (R : ℝ)) * ∑ j : Fin R,
            |ballCondExpect G s β M (R + j.1) z (ψ z) W - fieldMean s β (cube4 M) ψ| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (1 / (R : ℝ)) * ∑ _j : Fin R, ω_col :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hterm_le j) (by positivity)
      _ = ω_col := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hR_pos.ne']

/-- **`QTBC4b-1` (`faithful_carrier_self_quotient_transfer_exact` — zero open hypotheses):**
    Whenever `π_G : G_sc →* G` is continuous and surjective and `F_sc` is a faithful pullback of
    `L.carrier` (`d_sc = L.repDim`, `F_sc.wilsonPlaq = L.carrier.wilsonPlaq ∘ π_G`,
    `F_sc.c_R = killingRatio L`, which holds identically for any faithful simple Lie group
    `FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith`), `killingCouplingRatio F_sc L = 1`,
    `killingAmplitudeRatio F_sc L = 1`, and at `Δβ_1loop = 0` every `n`-point `siteCorr` coincides
    **identically** (`ε_seq = fun _ ↦ 0`) across all rungs `m`, arities `n`, and configurations
    `y`. -/
theorem faithful_carrier_self_quotient_transfer_exact
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_sc : FaithfulGaugeCarrier G_sc L.repDim)
    (π_G : G_sc →* G) (hπG_cont : Continuous π_G) (hπG_surj : Function.Surjective π_G)
    (hwilson : F_sc.wilsonPlaq = L.carrier.wilsonPlaq ∘ π_G)
    (hcR : F_sc.c_R = killingRatio L) :
    killingCouplingRatio F_sc L = 1 ∧
    killingAmplitudeRatio F_sc L = 1 ∧
    ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (Z β a : ℝ) (n : ℕ) (y : SpacetimeN n),
      siteCorr L.carrier.wilsonPlaq β N a (rescaledCubeField L.carrier Z β N) n y =
        siteCorr F_sc.wilsonPlaq (killingCouplingRatio F_sc L * β + 0) N a
          (faithfulRescaledCubeField F_sc (killingAmplitudeRatio F_sc L * Z)
            (killingCouplingRatio F_sc L * β + 0) N) n y := by
  have hkL : 0 < killingRatio L := killingRatio_pos L
  have hd_G : (0 : ℝ) < (L.repDim : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) L.hrepDim)
  have hrK : killingCouplingRatio F_sc L = 1 := by
    unfold killingCouplingRatio
    rw [hcR]
    exact div_self hkL.ne'
  have hamp : killingAmplitudeRatio F_sc L = 1 := by
    unfold killingAmplitudeRatio
    rw [hcR]
    exact div_self (mul_pos hd_G (sq_pos_of_pos hkL)).ne'
  refine ⟨hrK, hamp, fun N _ Z β a n y ↦ ?_⟩
  rw [hrK, hamp, one_mul, add_zero, one_mul]
  have hpull := (cover_pullback_rescaledCubeField_and_schwinger_eq
    π_G hπG_cont hπG_surj N L.carrier.wilsonPlaq L.carrier.continuous_wilsonPlaq Z β a).2.2.1 n y
  unfold rescaledCubeField faithfulRescaledCubeField
  rw [hwilson]
  exact hpull.symm

/-- **`QTBC4b-2` (`twoBridge_quotient_shell_transfer`):**
    Welds **Bridge I** (center-sheet-tamed universal-cover comparison between
    `(G, L.carrier.wilsonPlaq, β_G)` and `(G_sc, sheetTamedCoverPlaq ..., β_G)` at free stiffness
    `α_seq m`) with **Bridge II** (single-plaquette universality on `[SimplyConnectedSpace G_sc]`
    between `(G_sc, sheetTamedCoverPlaq ..., β_G)` and
    `(G_sc, F_sc.wilsonPlaq, r_K * β_G + Δβ_1loop)`
    at amplitude-matched scale `killingAmplitudeRatio F_sc L * Z_sc₀`) into the exact `2 ≤ n`
    quarter-box `siteCorr` shell convergence consumed by `QCUv4a` and
    `Layer3AQuotientTransferContract`. -/
theorem twoBridge_quotient_shell_transfer
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc] [SimplyConnectedSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (π_G : G_sc →* G) [Fintype π_G.ker]
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (a_lat β_G α_seq : ℕ → ℝ) (Δβ_1loop : ℝ)
    (hBridgeI : ∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ {δ : ℝ}, 0 < δ →
      ∃ ε₁ : ℕ → ℝ, Tendsto ε₁ atTop (𝓝 0) ∧
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
          y ∈ ballN n ((N_lat m : ℝ) * a_lat m / 4) →
          let s_tamed := sheetTamedCoverPlaq F_sc π_G L.carrier.wilsonPlaq (β_G m) (α_seq m)
          let Z_G := canonicalCubeScale (killingRatio L) a_lat m
          |siteCorr L.carrier.wilsonPlaq (β_G m) (cube4 (N_lat m)) (a_lat m)
              (rescaledCubeField L.carrier Z_G (β_G m) (cube4 (N_lat m))) n y -
            siteCorr s_tamed (β_G m) (cube4 (N_lat m)) (a_lat m)
              (aff Z_G (fieldMean s_tamed (β_G m) (cube4 (N_lat m))
                (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
                (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))) n y| ≤ ε₁ m)
    (hBridgeII : ∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ {δ : ℝ}, 0 < δ →
      ∃ ε₂ : ℕ → ℝ, Tendsto ε₂ atTop (𝓝 0) ∧
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
          y ∈ ballN n ((N_lat m : ℝ) * a_lat m / 4) →
          let s_tamed := sheetTamedCoverPlaq F_sc π_G L.carrier.wilsonPlaq (β_G m) (α_seq m)
          let Z_G := canonicalCubeScale (killingRatio L) a_lat m
          let β_sc := killingCouplingRatio F_sc L * β_G m + Δβ_1loop
          let Z_sc := killingAmplitudeRatio F_sc L * canonicalCubeScale F_sc.c_R a_lat m
          |siteCorr s_tamed (β_G m) (cube4 (N_lat m)) (a_lat m)
              (aff Z_G (fieldMean s_tamed (β_G m) (cube4 (N_lat m))
                (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
                (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))) n y -
            siteCorr F_sc.wilsonPlaq β_sc (cube4 (N_lat m)) (a_lat m)
              (faithfulRescaledCubeField F_sc Z_sc β_sc (cube4 (N_lat m))) n y| ≤ ε₂ m) :
    ∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ {δ : ℝ}, 0 < δ →
      ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
          (∀ i : Fin n,
            euclidNormSq4 (y i) ≤ ((N_lat m : ℝ) * a_lat m / 4) ^ 2) →
          let β_sc := killingCouplingRatio F_sc L * β_G m + Δβ_1loop
          let Z_sc := killingAmplitudeRatio F_sc L * canonicalCubeScale F_sc.c_R a_lat m
          |siteCorr L.carrier.wilsonPlaq (β_G m) (cube4 (N_lat m)) (a_lat m)
              (rescaledCubeField L.carrier (canonicalCubeScale (killingRatio L) a_lat m)
                (β_G m) (cube4 (N_lat m))) n y -
            siteCorr F_sc.wilsonPlaq β_sc (cube4 (N_lat m)) (a_lat m)
              (faithfulRescaledCubeField F_sc Z_sc β_sc (cube4 (N_lat m))) n y| ≤ ε_seq m := by
  intro n hn δ hδ
  obtain ⟨ε₁, hε₁_zero, hev₁⟩ := hBridgeI hn hδ
  obtain ⟨ε₂, hε₂_zero, hev₂⟩ := hBridgeII hn hδ
  refine ⟨fun m ↦ ε₁ m + ε₂ m, by simpa using hε₁_zero.add hε₂_zero, ?_⟩
  filter_upwards [hev₁, hev₂] with m hm₁ hm₂ y hy_sh hy_bl
  have hb₁ := hm₁ y hy_sh hy_bl
  have hb₂ := hm₂ y hy_sh hy_bl
  exact (abs_sub_le _ _ _).trans (add_le_add hb₁ hb₂)

end ThickAnnulusAndTwoBridgeWeld

end

end Aperanton.QuotientTwoBridgeCorrelator4D
