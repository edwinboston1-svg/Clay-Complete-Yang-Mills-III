/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.KantorovichDobrushinAndS3Hessian4D
import Aperanton.S3MeridianW1AndKeptDobrushinRow4D
import Aperanton.FluxSurfaceGasStarTableAndColdWindowStatement4D
import Aperanton.InverseSquareKnabeAndPinnedBoxBismutWard4D
import Aperanton.FreeLandingColdCrossoverAndBulkCoexistenceFoil4D

/-!
# Crossover Cold-Window Kantorovich–Rubinstein Metric Gateway, Zero-Computer Piece-Discharging &
# 4D Loomis–Whitney Contact-Graph Exponent (`2229 / 5000 < 1 / 2`), and Exit-Window Compression

Namespace `Aperanton.CrossoverColdWindowKantorovichEngine4D`.

## What it proves
* **`CCWK1` (Kantorovich–Rubinstein metric cold-window gateway on 4D `SU(2)`):**
  - `su2ChordDist_biinvariant_and_inv`: the chordal distance `su2ChordDist u v = √(qn (ρ u - ρ v))`
    on `SU2Group ≅ S³` is left-invariant, right-invariant, and inversion-invariant.
  - `charPlaq_su2_lip_su2ChordDist`: `|χ u - χ v| ≤ 2 * su2ChordDist u v` for all `u, v : SU2Group`.
  - `decimated_plaq_condExp_lip_su2ChordDist`: unconditional chordal Lipschitz bound on the
    decimated single-plaquette conditional mean `F u₀ = condExp W a (χ ∘ plaq_p) (merge 1 u₀)` at
    every `0 ≤ t`, with `LipBound su2ChordDist F` supported strictly on kept links sharing a
    plaquette with the cover link `a` and constant `8 + 64 t exp (32 t)` independent of the side.
  - `decimated_cov_le_kantorovich`, `swapDefect4D_le_of_su2_krInterdep`,
    `su2ColdWindowUpTo_of_krInterdep`: from ANY metric interdependence family `C` on
    `decimatedWeight χ t` (`0 ≤ t ≤ β_max`) obeying `KrInterdep (probHaar SU2Group) su2ChordDist`,
    `RangeOne C (fun x ↦ lev k x.1 / 2)`, and row sum `≤ α < 1`, proves the exponential covariance
    decay bound, the polynomial × `α^j / (1 - α)` swap-defect bound, and `SU2ColdWindowUpTo β_max`.
  - `su2_discrete_krInterdep_at_241_and_chord_w1_ceiling`: proves that `su2_decimated_interdep`
    instantiates `KrInterdep` on the discrete bounded metric with row sum `≤ 9973 / 10000` on
    `[0, 241 / 2000]`, and certifies the `S³` chordal `W₁` polynomial ceiling
    `(64 / (105 π)) * (150 * (37 / 200)²) < 999 / 1000 < 1` at `t = 37 / 200` (`2 t = 0.370`).
* **`CCWK2` (Zero-computer piece-discharging `Lemma E6`, 4D Loomis–Whitney `Lemma LW4`,
  contact-graph cycle exponent `2229 / 5000 < 1 / 2`, and `SU(2)` slope clearance):**
  - `plaq_discharging_netCharge_nonpos` and `lemmaE6_component_degree_bound`: zero-computer
    conceptual discharging proof of `4 n₄ + 6 n₆ ≤ 12 v + 4`.
  - `loomisWhitney4D_card_cube_le_prod` and `lemmaLW4_lattice4D_edge_bound`: exact 4D
    Loomis–Whitney inequality `|V|³ ≤ ∏_μ |π_μ(V)|` and `|E(V)| ≤ 4 |V| - 4 |V|^(3/4)`.
  - `contactComponent_ratio_le_6687_div_10000` and `contactCycle_total_exponent_2229_div_5000`:
    three explicit polynomial duals on `u = v^(1/4)` certifying
    `∑ ((n₄ + n₆ - v + 1) + α₆ n₆) ≤ (2229 / 5000) F + 2229 / 2500 < (2229 / 5000) F + 1`.
  - `su2_coupling_convention_and_oneLoopSlope_clearance`: pins `β_III = β_std / 2` on
    `sunFaithfulGaugeCarrier 2` (`0.3786 / 2 = 1893 / 10000`, `0.3778 / 2 = 1889 / 10000`) and
    proves `recordThreshold < faithfulOneLoopSlope F < 1889 / 10000 < 1893 / 10000` for every
    `SU(2)` faithful carrier with Killing ratio `4`, plus `all_sun_haar_contact_exponent_weld`
    on `linkHaar4D (SUNGroup n) N` (`2 ≤ n`).
* **`CCWK3` (Crossover anchor weld, inverse-square Knabe `O(ξ)` exit compression, & pinned twist):**
  - `su2_anchor_of_krInterdep_window`: joins `su2ColdWindowUpTo_of_krInterdep` to
    `FluxSurfaceGasTable.anchor_of_window` to produce the root-1283 anchor
    `β_uv ≤ dyadicLastColdSchedule SU2Group su2IsCompactConnectedSimpleLieGroup N 0`.
  - `exitWindow_inverseSquareKnabe_and_pinnedTwist_bridge`: packages `O(ξ)` box-side compression
    (`heatBath4D_inverseSquare_threshold (⌈91 ξ / √c⌉ + 1) < (1/2) (c / ξ²)`), the sharp `SU(2)`
    pinned-box twist bound `1 - Z(π)/Z(0) ≤ 2 κ`, and free-landing bulk-coexistence jump tolerance.
* **`CCWK4` (Four-way control separation):**
  - `crossover_engine_four_way_control_separation`: separates 4D `SU(2)` (`W₁` chordal/geodesic
    ceilings `< 1`) from `U(1)` (`> 2`), `ℤ₂` (`> 3`), `5D SU(2)` Creutz deconfinement (`> 8 > 1`),
    massless Gaussian Dirichlet gaps (`< heatBath4D_inverseSquare_threshold n`), `SO(3)` even-spin
    vanishing twist, and `SU(N ≥ 5)` positive secondary center-trace wells.

## From which hypotheses
Each statement takes the hypotheses it names and no other. `decimated_cov_le_kantorovich`,
`swapDefect4D_le_of_su2_krInterdep`, `su2ColdWindowUpTo_of_krInterdep`, and
`su2_anchor_of_krInterdep_window` take a `KrInterdep` family on `[0, β_max]` with `RangeOne` and
row sum `≤ α < 1` as hypotheses; `su2ChordDist_biinvariant_and_inv`,
`charPlaq_su2_lip_su2ChordDist`, `decimated_plaq_condExp_lip_su2ChordDist`,
`su2_discrete_krInterdep_at_241_and_chord_w1_ceiling`, `CCWK2`,
`exitWindow_inverseSquareKnabe_and_pinnedTwist_bridge`, and `CCWK4` take no extra hypothesis beyond
their explicit arguments.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace Aperanton.CrossoverColdWindowKantorovichEngine4D

open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.SimpleLieKillingCasimir4D
open Aperanton.OneLinkDobrushinColdWindow4D Aperanton.PerfectCoverDecimation4D
open Aperanton.Su2SharpEquipartition4D (QShape qShape_of_unitary_det_one qShape_sum)
open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.LinkForceSchwingerDyson4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.WilsonTimeSymmetries4D Aperanton.SliceInsertionTrace4D
open Aperanton.BondMoveDecimation4D Aperanton.LayerBlockSplit4D
open Aperanton.LocalShiftUnwrapping4D Aperanton.DefectSlopeLocalShift4D
open Aperanton.SwapDefectEnlargement Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.KantorovichDobrushinAndS3Hessian4D
open Aperanton.S3MeridianW1AndKeptDobrushinRow4D
open Aperanton.FluxSurfaceGasTable
open Aperanton.InverseSquareKnabeAndPinnedBoxBismutWard4D
open Aperanton.FreeLandingColdCrossoverAndBulkCoexistenceFoil4D

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep

/-! ## Section 1 (`CCWK1`). Kantorovich–Rubinstein Metric Cold-Window Gateway on 4D `SU(2)` -/

section CCWK1MetricGateway

/-- **`CCWK1a` (`su2ChordDist_biinvariant_and_inv`):**
    The chordal distance `su2ChordDist` on `SU2Group ≅ S³` is left-invariant, right-invariant,
    and inversion-invariant. -/
theorem su2ChordDist_biinvariant_and_inv (h u v : SU2Group) :
    su2ChordDist (h * u) (h * v) = su2ChordDist u v ∧
    su2ChordDist (u * h) (v * h) = su2ChordDist u v ∧
    su2ChordDist u⁻¹ v⁻¹ = su2ChordDist u v := by
  have hleft : ∀ a x y : SU2Group, su2ChordDist (a * x) (a * y) = su2ChordDist x y := fun a x y ↦ by
    unfold su2ChordDist
    rw [su2FundRep.ρ_mul, su2FundRep.ρ_mul, ← Matrix.mul_sub,
      qn_mul (qShape_rho a) (qShape_sub (qShape_rho x) (qShape_rho y)), qn_rho a, one_mul]
  have hright : ∀ a x y : SU2Group, su2ChordDist (x * a) (y * a) = su2ChordDist x y := fun a x y ↦ by
    unfold su2ChordDist
    rw [su2FundRep.ρ_mul, su2FundRep.ρ_mul, ← Matrix.sub_mul,
      qn_mul (qShape_sub (qShape_rho x) (qShape_rho y)) (qShape_rho a), qn_rho a, mul_one]
  refine ⟨hleft h u v, hright h u v, ?_⟩
  calc su2ChordDist u⁻¹ v⁻¹
      = su2ChordDist (u * u⁻¹) (u * v⁻¹) := (hleft u u⁻¹ v⁻¹).symm
    _ = su2ChordDist 1 (u * v⁻¹) := by rw [mul_inv_cancel]
    _ = su2ChordDist (1 * v) (u * v⁻¹ * v) := (hright v 1 (u * v⁻¹)).symm
    _ = su2ChordDist v u := by rw [one_mul, inv_mul_cancel_right]
    _ = su2ChordDist u v := su2ChordDist_isBoundedPseudometric.2.1 v u

/-- **`CCWK1b` (`charPlaq_su2_lip_su2ChordDist`):**
    The fundamental `SU(2)` character `χ = Re Tr(ρ ·)` is `2`-Lipschitz with respect to
    `su2ChordDist`. -/
theorem charPlaq_su2_lip_su2ChordDist (u v : SU2Group) :
    |χ u - χ v| ≤ 2 * su2ChordDist u v := by
  rw [chi_eq u, chi_eq v, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hsub : (su2FundRep.ρ u 0 0).re - (su2FundRep.ρ v 0 0).re =
      ((su2FundRep.ρ u - su2FundRep.ρ v) 0 0).re := by simp
  rw [hsub]
  unfold su2ChordDist qn
  have hsq : (((su2FundRep.ρ u - su2FundRep.ρ v) 0 0).re) ^ 2 ≤
      Complex.normSq ((su2FundRep.ρ u - su2FundRep.ρ v) 0 0) +
        Complex.normSq ((su2FundRep.ρ u - su2FundRep.ρ v) 1 0) := by
    have h1 : (((su2FundRep.ρ u - su2FundRep.ρ v) 0 0).re) ^ 2 ≤
        Complex.normSq ((su2FundRep.ρ u - su2FundRep.ρ v) 0 0) := by
      rw [Complex.normSq_apply]
      nlinarith [sq_nonneg ((su2FundRep.ρ u - su2FundRep.ρ v) 0 0).im]
    linarith [Complex.normSq_nonneg ((su2FundRep.ρ u - su2FundRep.ρ v) 1 0)]
  exact Real.abs_le_sqrt hsq

private lemma su2ChordDist_mul_le (a₁ b₁ a₂ b₂ : SU2Group) :
    su2ChordDist (a₁ * b₁) (a₂ * b₂) ≤ su2ChordDist a₁ a₂ + su2ChordDist b₁ b₂ := by
  have htri := su2ChordDist_isBoundedPseudometric.2.2.1 (a₁ * b₁) (a₂ * b₁) (a₂ * b₂)
  rw [(su2ChordDist_biinvariant_and_inv b₁ a₁ a₂).2.1,
    (su2ChordDist_biinvariant_and_inv a₂ b₁ b₂).1] at htri
  exact htri

private lemma su2ChordDist_plaqHol_update_le {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (U : Link4D N → SU2Group) (p : Plaquette4D N) (e : Link4D N) (v v' : SU2Group) :
    su2ChordDist (plaquetteHolonomy4D (Function.update U e v) p)
      (plaquetteHolonomy4D (Function.update U e v') p) ≤ 4 * su2ChordDist v v' := by
  have hlink : ∀ ℓ : Link4D N,
      su2ChordDist (Function.update U e v ℓ) (Function.update U e v' ℓ) ≤ su2ChordDist v v' := by
    intro ℓ
    by_cases h : ℓ = e
    · subst h; rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne h, Function.update_of_ne h,
        su2ChordDist_isBoundedPseudometric.1]
      exact su2ChordDist_isBoundedPseudometric.2.2.2.1 v v'
  unfold plaquetteHolonomy4D
  have h1 := su2ChordDist_mul_le
    (Function.update U e v (p.1, p.2.1.1) *
      Function.update U e v (shiftSite4D p.1 p.2.1.1, p.2.1.2) *
      (Function.update U e v (shiftSite4D p.1 p.2.1.2, p.2.1.1))⁻¹)
    (Function.update U e v (p.1, p.2.1.2))⁻¹
    (Function.update U e v' (p.1, p.2.1.1) *
      Function.update U e v' (shiftSite4D p.1 p.2.1.1, p.2.1.2) *
      (Function.update U e v' (shiftSite4D p.1 p.2.1.2, p.2.1.1))⁻¹)
    (Function.update U e v' (p.1, p.2.1.2))⁻¹
  have h2 := su2ChordDist_mul_le
    (Function.update U e v (p.1, p.2.1.1) *
      Function.update U e v (shiftSite4D p.1 p.2.1.1, p.2.1.2))
    (Function.update U e v (shiftSite4D p.1 p.2.1.2, p.2.1.1))⁻¹
    (Function.update U e v' (p.1, p.2.1.1) *
      Function.update U e v' (shiftSite4D p.1 p.2.1.1, p.2.1.2))
    (Function.update U e v' (shiftSite4D p.1 p.2.1.2, p.2.1.1))⁻¹
  have h3 := su2ChordDist_mul_le
    (Function.update U e v (p.1, p.2.1.1))
    (Function.update U e v (shiftSite4D p.1 p.2.1.1, p.2.1.2))
    (Function.update U e v' (p.1, p.2.1.1))
    (Function.update U e v' (shiftSite4D p.1 p.2.1.1, p.2.1.2))
  rw [(su2ChordDist_biinvariant_and_inv 1 _ _).2.2] at h1 h2
  linarith [hlink (p.1, p.2.1.1), hlink (shiftSite4D p.1 p.2.1.1, p.2.1.2),
    hlink (shiftSite4D p.1 p.2.1.2, p.2.1.1), hlink (p.1, p.2.1.2)]

private lemma abs_exp_ratio_mean_sub_le {G : Type*} [MeasurableSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ]
    {w₁ w₂ h₁ h₂ : G → ℝ} {δ δ_max Δ : ℝ}
    (hw₁_int : Integrable w₁ μ) (hw₂_int : Integrable w₂ μ)
    (hwh₁_int : Integrable (fun g ↦ w₁ g * h₁ g) μ)
    (hwh₂_int : Integrable (fun g ↦ w₂ g * h₂ g) μ)
    (hw₁h₂_int : Integrable (fun g ↦ w₁ g * h₂ g) μ)
    (hw₁_pos : ∀ g, 0 < w₁ g) (hw₂_pos : ∀ g, 0 < w₂ g)
    (hZ₁_pos : 0 < ∫ g, w₁ g ∂μ) (hZ₂_pos : 0 < ∫ g, w₂ g ∂μ)
    (hh₂_bd : ∀ g, |h₂ g| ≤ 2) (hdiff_h : ∀ g, |h₁ g - h₂ g| ≤ Δ)
    (hδ_nn : 0 ≤ δ) (hδ_le : δ ≤ δ_max)
    (hw_lo : ∀ g, Real.exp (-δ) * w₂ g ≤ w₁ g)
    (hw_hi : ∀ g, w₁ g ≤ Real.exp δ * w₂ g) :
    |(∫ g, w₁ g * h₁ g ∂μ) / (∫ g, w₁ g ∂μ) - (∫ g, w₂ g * h₂ g ∂μ) / (∫ g, w₂ g ∂μ)| ≤
      Δ + 8 * Real.exp (2 * δ_max) * δ := by
  have hpart1 : |(∫ g, w₁ g * h₁ g ∂μ) / (∫ g, w₁ g ∂μ) -
      (∫ g, w₁ g * h₂ g ∂μ) / (∫ g, w₁ g ∂μ)| ≤ Δ := by
    rw [← sub_div, abs_div, abs_of_pos hZ₁_pos, div_le_iff₀ hZ₁_pos,
      ← integral_sub hwh₁_int hw₁h₂_int]
    calc |∫ g, (w₁ g * h₁ g - w₁ g * h₂ g) ∂μ|
        ≤ ∫ g, |w₁ g * h₁ g - w₁ g * h₂ g| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ g, w₁ g * Δ ∂μ := by
            refine integral_mono (hwh₁_int.sub hw₁h₂_int).abs (hw₁_int.mul_const Δ) fun g ↦ ?_
            dsimp only
            rw [← mul_sub, abs_mul, abs_of_pos (hw₁_pos g)]
            exact mul_le_mul_of_nonneg_left (hdiff_h g) (hw₁_pos g).le
      _ = Δ * ∫ g, w₁ g ∂μ := by rw [integral_mul_const, mul_comm]
  let A₁ : ℝ := (∫ g, w₁ g * (h₂ g + 2) ∂μ) / (∫ g, w₁ g ∂μ)
  let A₂ : ℝ := (∫ g, w₂ g * (h₂ g + 2) ∂μ) / (∫ g, w₂ g ∂μ)
  have hsh_eq : (∫ g, w₁ g * h₂ g ∂μ) / (∫ g, w₁ g ∂μ) -
      (∫ g, w₂ g * h₂ g ∂μ) / (∫ g, w₂ g ∂μ) = A₁ - A₂ := by
    dsimp only [A₁, A₂]
    have h1 : ∫ g, w₁ g * (h₂ g + 2) ∂μ = (∫ g, w₁ g * h₂ g ∂μ) + 2 * ∫ g, w₁ g ∂μ := by
      have heq : (fun g ↦ w₁ g * (h₂ g + 2)) = fun g ↦ w₁ g * h₂ g + 2 * w₁ g :=
        funext fun g ↦ by ring
      rw [heq, integral_add hw₁h₂_int (hw₁_int.const_mul 2), integral_const_mul]
    have h2 : ∫ g, w₂ g * (h₂ g + 2) ∂μ = (∫ g, w₂ g * h₂ g ∂μ) + 2 * ∫ g, w₂ g ∂μ := by
      have heq : (fun g ↦ w₂ g * (h₂ g + 2)) = fun g ↦ w₂ g * h₂ g + 2 * w₂ g :=
        funext fun g ↦ by ring
      rw [heq, integral_add hwh₂_int (hw₂_int.const_mul 2), integral_const_mul]
    rw [h1, h2, add_div, add_div, mul_div_cancel_right₀ _ hZ₁_pos.ne',
      mul_div_cancel_right₀ _ hZ₂_pos.ne']
    ring
  have h2_nn : ∀ g, 0 ≤ h₂ g + 2 := fun g ↦ by linarith [(abs_le.mp (hh₂_bd g)).1]
  have h2_le4 : ∀ g, h₂ g + 2 ≤ 4 := fun g ↦ by linarith [(abs_le.mp (hh₂_bd g)).2]
  have hi₁ : Integrable (fun g ↦ w₁ g * (h₂ g + 2)) μ :=
    (hw₁h₂_int.add (hw₁_int.const_mul 2)).congr (Eventually.of_forall fun g ↦ by
      simp only [Pi.add_apply]; ring)
  have hi₂ : Integrable (fun g ↦ w₂ g * (h₂ g + 2)) μ :=
    (hwh₂_int.add (hw₂_int.const_mul 2)).congr (Eventually.of_forall fun g ↦ by
      simp only [Pi.add_apply]; ring)
  have hA₂_nn : 0 ≤ A₂ := div_nonneg
    (integral_nonneg fun g ↦ mul_nonneg (hw₂_pos g).le (h2_nn g)) hZ₂_pos.le
  have hA₂_le4 : A₂ ≤ 4 := by
    dsimp only [A₂]
    rw [div_le_iff₀ hZ₂_pos]
    calc ∫ g, w₂ g * (h₂ g + 2) ∂μ
        ≤ ∫ g, w₂ g * 4 ∂μ := integral_mono hi₂ (hw₂_int.mul_const 4) fun g ↦
            mul_le_mul_of_nonneg_left (h2_le4 g) (hw₂_pos g).le
      _ = 4 * ∫ g, w₂ g ∂μ := by rw [integral_mul_const, mul_comm]
  have hZ_lo : Real.exp (-δ) * ∫ g, w₂ g ∂μ ≤ ∫ g, w₁ g ∂μ := by
    rw [← integral_const_mul]
    exact integral_mono (hw₂_int.const_mul _) hw₁_int hw_lo
  have hZ_hi : ∫ g, w₁ g ∂μ ≤ Real.exp δ * ∫ g, w₂ g ∂μ := by
    rw [← integral_const_mul]
    exact integral_mono hw₁_int (hw₂_int.const_mul _) hw_hi
  have hN_lo : Real.exp (-δ) * ∫ g, w₂ g * (h₂ g + 2) ∂μ ≤ ∫ g, w₁ g * (h₂ g + 2) ∂μ := by
    rw [← integral_const_mul]
    exact integral_mono (hi₂.const_mul _) hi₁ fun g ↦ by
      have hm := mul_le_mul_of_nonneg_right (hw_lo g) (h2_nn g)
      linarith [show Real.exp (-δ) * (w₂ g * (h₂ g + 2)) =
        Real.exp (-δ) * w₂ g * (h₂ g + 2) by ring]
  have hN_hi : ∫ g, w₁ g * (h₂ g + 2) ∂μ ≤ Real.exp δ * ∫ g, w₂ g * (h₂ g + 2) ∂μ := by
    rw [← integral_const_mul]
    exact integral_mono hi₁ (hi₂.const_mul _) fun g ↦ by
      have hm := mul_le_mul_of_nonneg_right (hw_hi g) (h2_nn g)
      linarith [show Real.exp δ * (w₂ g * (h₂ g + 2)) =
        Real.exp δ * w₂ g * (h₂ g + 2) by ring]
  have hA₁_hi : A₁ ≤ Real.exp (2 * δ) * A₂ := by
    dsimp only [A₁, A₂]
    have h1 : (∫ g, w₁ g * (h₂ g + 2) ∂μ) / (∫ g, w₁ g ∂μ) ≤
        (Real.exp δ * ∫ g, w₂ g * (h₂ g + 2) ∂μ) / (Real.exp (-δ) * ∫ g, w₂ g ∂μ) :=
      div_le_div₀ (mul_nonneg (Real.exp_pos δ).le (integral_nonneg fun g ↦
        mul_nonneg (hw₂_pos g).le (h2_nn g))) hN_hi (mul_pos (Real.exp_pos (-δ)) hZ₂_pos) hZ_lo
    have heq : (Real.exp δ * ∫ g, w₂ g * (h₂ g + 2) ∂μ) / (Real.exp (-δ) * ∫ g, w₂ g ∂μ) =
        Real.exp (2 * δ) * ((∫ g, w₂ g * (h₂ g + 2) ∂μ) / (∫ g, w₂ g ∂μ)) := by
      rw [mul_div_mul_comm, ← Real.exp_sub, show δ - (-δ) = 2 * δ by ring]
    rwa [heq] at h1
  have hA₁_lo : Real.exp (-(2 * δ)) * A₂ ≤ A₁ := by
    dsimp only [A₁, A₂]
    have h1 : (Real.exp (-δ) * ∫ g, w₂ g * (h₂ g + 2) ∂μ) / (Real.exp δ * ∫ g, w₂ g ∂μ) ≤
        (∫ g, w₁ g * (h₂ g + 2) ∂μ) / (∫ g, w₁ g ∂μ) :=
      div_le_div₀ (integral_nonneg fun g ↦ mul_nonneg (hw₁_pos g).le (h2_nn g)) hN_lo hZ₁_pos hZ_hi
    have heq : (Real.exp (-δ) * ∫ g, w₂ g * (h₂ g + 2) ∂μ) / (Real.exp δ * ∫ g, w₂ g ∂μ) =
        Real.exp (-(2 * δ)) * ((∫ g, w₂ g * (h₂ g + 2) ∂μ) / (∫ g, w₂ g ∂μ)) := by
      rw [mul_div_mul_comm, ← Real.exp_sub, show -δ - δ = -(2 * δ) by ring]
    rwa [heq] at h1
  have hexp_sub_hi : Real.exp (2 * δ) - 1 ≤ 2 * Real.exp (2 * δ_max) * δ := by
    have h1 : 1 - 2 * δ ≤ Real.exp (-(2 * δ)) := by
      linarith [Real.add_one_le_exp (-(2 * δ))]
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (2 * δ)).le
    rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos (2 * δ)).ne'] at hmul
    have h2 : Real.exp (2 * δ) - 1 ≤ 2 * Real.exp (2 * δ) * δ := by linarith
    have hmono : Real.exp (2 * δ) ≤ Real.exp (2 * δ_max) :=
      Real.exp_le_exp.mpr (by linarith)
    nlinarith
  have hexp_sub_lo : 1 - Real.exp (-(2 * δ)) ≤ 2 * Real.exp (2 * δ_max) * δ := by
    have h1 : 1 - Real.exp (-(2 * δ)) ≤ 2 * δ := by
      linarith [Real.add_one_le_exp (-(2 * δ))]
    have hge1 : 1 ≤ Real.exp (2 * δ_max) := Real.one_le_exp (by linarith)
    nlinarith
  have hpart2 : |A₁ - A₂| ≤ 8 * Real.exp (2 * δ_max) * δ := by
    rw [abs_le]
    constructor
    · have h1 : -(A₂ * (1 - Real.exp (-(2 * δ)))) ≤ A₁ - A₂ := by linarith
      have h2 : A₂ * (1 - Real.exp (-(2 * δ))) ≤ 4 * (2 * Real.exp (2 * δ_max) * δ) :=
        mul_le_mul hA₂_le4 hexp_sub_lo
          (by linarith [Real.exp_le_one_iff.mpr (by linarith : -(2 * δ) ≤ 0)]) (by norm_num)
      linarith
    · have h1 : A₁ - A₂ ≤ A₂ * (Real.exp (2 * δ) - 1) := by linarith
      have h2 : A₂ * (Real.exp (2 * δ) - 1) ≤ 4 * (2 * Real.exp (2 * δ_max) * δ) :=
        mul_le_mul hA₂_le4 hexp_sub_hi
          (by linarith [Real.one_le_exp (by linarith : (0 : ℝ) ≤ 2 * δ)]) (by norm_num)
      linarith
  have htri := abs_add_le
    ((∫ g, w₁ g * h₁ g ∂μ) / (∫ g, w₁ g ∂μ) - (∫ g, w₁ g * h₂ g ∂μ) / (∫ g, w₁ g ∂μ))
    ((∫ g, w₁ g * h₂ g ∂μ) / (∫ g, w₁ g ∂μ) - (∫ g, w₂ g * h₂ g ∂μ) / (∫ g, w₂ g ∂μ))
  rw [sub_add_sub_cancel, hsh_eq] at htri
  linarith

/-- **`CCWK1c` (`decimated_plaq_condExp_lip_su2ChordDist`):**
    Unconditional chordal `su2ChordDist`-Lipschitz bound on the decimated single-plaquette
    conditional expectation `F u₀ = condExp W a (χ ∘ plaq_p) (merge 1 u₀)` on any even 4D torus
    with sides `≥ 3` and any coupling `0 ≤ t`: `F` satisfies `LipBound su2ChordDist F d` with
    `d x = 0` whenever `commonPlaq a x.1 = 0` and `d x = 8 + 64 t exp (32 t)` otherwise
    (completely independent of the box side `N`). -/
theorem decimated_plaq_condExp_lip_su2ChordDist {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (h3 : ∀ μ : Fin 4, 3 ≤ N μ)
    {t : ℝ} (ht : 0 ≤ t) (p : Plaquette4D N) (a : Link4D N) (ha : IsCover a) (hap : a ∈ plaqBoundary p) :
    let W : (Link4D N → SU2Group) → ℝ := wilsonBoltzmann4D χ t
    let F : (KeptLink N → SU2Group) → ℝ := fun u₀ ↦
      Measure.condExp (probHaar SU2Group) W a (fun U ↦ χ (plaquetteHolonomy4D U p))
        (merge (fun _ ↦ 1) u₀)
    LipBound su2ChordDist F (fun x ↦ if commonPlaq a x.1 = 0 then 0 else 8 + 64 * t * Real.exp (32 * t)) := by
  have hχ : Continuous (charPlaq SU2Group su2FundRep) := continuous_chi
  let L_c : ℝ := 8 + 64 * t * Real.exp (32 * t)
  have hL_nn : 0 ≤ L_c := by dsimp [L_c]; positivity
  refine ⟨fun x ↦ by dsimp only; split_ifs <;> linarith, fun x u₀ v v' ↦ ?_⟩
  have hxa : x.1 ≠ a := fun h ↦ x.2 (h ▸ ha)
  dsimp only
  by_cases hc : commonPlaq a x.1 = 0
  · simp only [hc, ↓reduceIte, zero_mul]
    have hno : ∀ q : Plaquette4D N, a ∈ plaqBoundary q → x.1 ∉ plaqBoundary q := by
      intro q haq hxq
      have hpos : 0 < commonPlaq a x.1 :=
        Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, haq, hxq⟩⟩
      omega
    have hcf : Measure.CondFree (probHaar SU2Group) (wilsonBoltzmann4D χ t) a x.1 :=
      wilson_condFree χ t hno
    have hff : Measure.Free (fun U : Link4D N → SU2Group ↦ χ (plaquetteHolonomy4D U p)) x.1 :=
      fun ω g ↦ congrArg χ (plaquetteHolonomy4D_update_of_not_mem ω (hno p hap) g)
    have hfr := Measure.free_condExp hxa hcf hff
    rw [merge_update_kept, merge_update_kept]
    have heq := (hfr (merge (fun _ ↦ 1) u₀) v).trans (hfr (merge (fun _ ↦ 1) u₀) v').symm
    rw [heq, sub_self, abs_zero]
  · simp only [hc, ↓reduceIte]
    rw [merge_update_kept, merge_update_kept]
    let U₀ : Link4D N → SU2Group := merge (fun _ ↦ 1) u₀
    let U₁ : Link4D N → SU2Group := Function.update U₀ x.1 v
    let U₂ : Link4D N → SU2Group := Function.update U₀ x.1 v'
    have hstar_eq : ∀ (U_cfg : Link4D N → SU2Group),
        Measure.condExp (probHaar SU2Group) (wilsonBoltzmann4D χ t) a
          (fun U ↦ χ (plaquetteHolonomy4D U p)) U_cfg =
        (∫ g, Real.exp (t * stapleEnergy χ U_cfg a g) *
            χ (plaquetteHolonomy4D (Function.update U_cfg a g) p) ∂(probHaar SU2Group)) /
        (∫ g, Real.exp (t * stapleEnergy χ U_cfg a g) ∂(probHaar SU2Group)) := by
      intro U_cfg
      unfold Measure.condExp
      simp_rw [cond_eq, div_mul_eq_mul_div]
      rw [integral_div]
    rw [hstar_eq U₁, hstar_eq U₂]
    let w₁ : SU2Group → ℝ := fun g ↦ Real.exp (t * stapleEnergy χ U₁ a g)
    let w₂ : SU2Group → ℝ := fun g ↦ Real.exp (t * stapleEnergy χ U₂ a g)
    let h₁ : SU2Group → ℝ := fun g ↦ χ (plaquetteHolonomy4D (Function.update U₁ a g) p)
    let h₂ : SU2Group → ℝ := fun g ↦ χ (plaquetteHolonomy4D (Function.update U₂ a g) p)
    have hcont_st : ∀ U_cfg : Link4D N → SU2Group, Continuous (fun g ↦ stapleEnergy χ U_cfg a g) := by
      intro U_cfg
      unfold stapleEnergy
      refine continuous_finsetSum _ fun q _ ↦ hχ.comp ?_
      have hupd : Continuous (fun g : SU2Group ↦ Function.update U_cfg a g) :=
        continuous_pi fun ℓ ↦ by
          by_cases h : ℓ = a
          · subst h; simp only [Function.update_self]; exact continuous_id
          · simp only [Function.update_of_ne h]; exact continuous_const
      exact (continuous_plaquetteHolonomy4D SU2Group q).comp hupd
    have hw₁_cont : Continuous w₁ := Real.continuous_exp.comp (continuous_const.mul (hcont_st U₁))
    have hw₂_cont : Continuous w₂ := Real.continuous_exp.comp (continuous_const.mul (hcont_st U₂))
    have hh₁_cont : Continuous h₁ := hχ.comp ((continuous_plaquetteHolonomy4D SU2Group p).comp
      (continuous_pi fun ℓ ↦ by
        by_cases h : ℓ = a
        · subst h; simp only [Function.update_self]; exact continuous_id
        · simp only [Function.update_of_ne h]; exact continuous_const))
    have hh₂_cont : Continuous h₂ := hχ.comp ((continuous_plaquetteHolonomy4D SU2Group p).comp
      (continuous_pi fun ℓ ↦ by
        by_cases h : ℓ = a
        · subst h; simp only [Function.update_self]; exact continuous_id
        · simp only [Function.update_of_ne h]; exact continuous_const))
    have hw₁_int : Integrable w₁ (probHaar SU2Group) :=
      hw₁_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hw₂_int : Integrable w₂ (probHaar SU2Group) :=
      hw₂_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hwh₁_int : Integrable (fun g ↦ w₁ g * h₁ g) (probHaar SU2Group) :=
      (hw₁_cont.mul hh₁_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hwh₂_int : Integrable (fun g ↦ w₂ g * h₂ g) (probHaar SU2Group) :=
      (hw₂_cont.mul hh₂_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hw₁h₂_int : Integrable (fun g ↦ w₁ g * h₂ g) (probHaar SU2Group) :=
      (hw₁_cont.mul hh₂_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hZ₁_pos : 0 < ∫ g, w₁ g ∂(probHaar SU2Group) := by
      obtain ⟨m_st, _, hm_st⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hw₁_cont.continuousOn
      have hm_pos : 0 < w₁ m_st := Real.exp_pos _
      calc 0 < w₁ m_st := hm_pos
        _ = ∫ _, w₁ m_st ∂(probHaar SU2Group) := by rw [integral_const, probReal_univ, one_smul]
        _ ≤ ∫ g, w₁ g ∂(probHaar SU2Group) :=
            integral_mono (integrable_const _) hw₁_int fun g ↦ hm_st (Set.mem_univ g)
    have hZ₂_pos : 0 < ∫ g, w₂ g ∂(probHaar SU2Group) := by
      obtain ⟨m_st, _, hm_st⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hw₂_cont.continuousOn
      have hm_pos : 0 < w₂ m_st := Real.exp_pos _
      calc 0 < w₂ m_st := hm_pos
        _ = ∫ _, w₂ m_st ∂(probHaar SU2Group) := by rw [integral_const, probReal_univ, one_smul]
        _ ≤ ∫ g, w₂ g ∂(probHaar SU2Group) :=
            integral_mono (integrable_const _) hw₂_int fun g ↦ hm_st (Set.mem_univ g)
    have hdiff_h : ∀ g : SU2Group, |h₁ g - h₂ g| ≤ 8 * su2ChordDist v v' := fun g ↦ by
      dsimp only [h₁, h₂, U₁, U₂]
      rw [Function.update_comm hxa, Function.update_comm hxa]
      have h1 := charPlaq_su2_lip_su2ChordDist
        (plaquetteHolonomy4D (Function.update (Function.update U₀ a g) x.1 v) p)
        (plaquetteHolonomy4D (Function.update (Function.update U₀ a g) x.1 v') p)
      have h2 := su2ChordDist_plaqHol_update_le (Function.update U₀ a g) p x.1 v v'
      linarith
    have hdiff_st : ∀ g : SU2Group,
        |stapleEnergy χ U₁ a g - stapleEnergy χ U₂ a g| ≤ 8 * su2ChordDist v v' := fun g ↦ by
      have hpos_cp : 0 < commonPlaq a x.1 := Nat.pos_of_ne_zero hc
      obtain ⟨q₀, hq₀⟩ := Finset.card_pos.mp hpos_cp
      have hq₀a : a ∈ plaqBoundary q₀ := (Finset.mem_filter.mp hq₀).2.1
      have hq₀x : x.1 ∈ plaqBoundary q₀ := (Finset.mem_filter.mp hq₀).2.2
      unfold stapleEnergy
      rw [← Finset.sum_sub_distrib]
      have hzero_other : ∀ q ∈ Finset.univ.filter (fun q : Plaquette4D N ↦ a ∈ plaqBoundary q),
          q ≠ q₀ → χ (plaquetteHolonomy4D (Function.update U₁ a g) q) -
            χ (plaquetteHolonomy4D (Function.update U₂ a g) q) = 0 := by
        intro q hq hne
        have hqa : a ∈ plaqBoundary q := (Finset.mem_filter.mp hq).2
        have hqx : x.1 ∉ plaqBoundary q := fun hx_in ↦
          hne (plaq_unique_of_two_links h3 hxa.symm hqa hx_in hq₀a hq₀x)
        dsimp only [U₁, U₂]
        rw [Function.update_comm hxa, Function.update_comm hxa,
          plaquetteHolonomy4D_update_of_not_mem _ hqx,
          plaquetteHolonomy4D_update_of_not_mem _ hqx, sub_self]
      rw [Finset.sum_eq_single q₀ hzero_other (fun hnot ↦
        absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ q₀, hq₀a⟩) hnot)]
      dsimp only [U₁, U₂]
      rw [Function.update_comm hxa, Function.update_comm hxa]
      have h1 := charPlaq_su2_lip_su2ChordDist
        (plaquetteHolonomy4D (Function.update (Function.update U₀ a g) x.1 v) q₀)
        (plaquetteHolonomy4D (Function.update (Function.update U₀ a g) x.1 v') q₀)
      have h2 := su2ChordDist_plaqHol_update_le (Function.update U₀ a g) q₀ x.1 v v'
      linarith
    set δ : ℝ := 8 * t * su2ChordDist v v'
    have hd_nn : 0 ≤ su2ChordDist v v' := su2ChordDist_isBoundedPseudometric.2.2.2.1 v v'
    have hd_le2 : su2ChordDist v v' ≤ 2 := su2ChordDist_isBoundedPseudometric.2.2.2.2 v v'
    have hδ_nn : 0 ≤ δ := by dsimp [δ]; positivity
    have hδ_le : δ ≤ 16 * t := by dsimp [δ]; nlinarith
    have hw_lo : ∀ g, Real.exp (-δ) * w₂ g ≤ w₁ g := fun g ↦ by
      dsimp only [w₁, w₂]
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h1 := (abs_le.mp (hdiff_st g)).1
      have h2 : t * (stapleEnergy χ U₁ a g - stapleEnergy χ U₂ a g) ≥ -δ := by
        dsimp [δ]; nlinarith
      linarith
    have hw_hi : ∀ g, w₁ g ≤ Real.exp δ * w₂ g := fun g ↦ by
      dsimp only [w₁, w₂]
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h1 := (abs_le.mp (hdiff_st g)).2
      have h2 : t * (stapleEnergy χ U₁ a g - stapleEnergy χ U₂ a g) ≤ δ := by
        dsimp [δ]; nlinarith
      linarith
    have hmain := abs_exp_ratio_mean_sub_le (probHaar SU2Group) hw₁_int hw₂_int hwh₁_int hwh₂_int
      hw₁h₂_int (fun _ ↦ Real.exp_pos _) (fun _ ↦ Real.exp_pos _) hZ₁_pos hZ₂_pos
      (fun g ↦ su2_abs_charPlaq_le _) hdiff_h hδ_nn hδ_le hw_lo hw_hi
    have hrew : 8 * su2ChordDist v v' + 8 * Real.exp (2 * (16 * t)) * δ =
        (8 + 64 * t * Real.exp (32 * t)) * su2ChordDist v v' := by
      dsimp [δ]; rw [show 2 * (16 * t) = 32 * t by ring]; ring
    linarith

/-- **`CCWK1d` (`decimated_cov_le_kantorovich`):**
    Metric Kantorovich–Rubinstein upgrade of `PerfectCoverDecimation4D.decimated_cov_le`:
    for ANY `0 ≤ t`, ANY nonnegative matrix `C` satisfying `KrInterdep (probHaar SU2Group)
    su2ChordDist (decimatedWeight χ t) C` with `RangeOne C (fun x ↦ lev k x.1 / 2)` and uniform
    row sum `≤ α < 1`, proves exponential decay of the plaquette-to-cut covariance. -/
theorem decimated_cov_le_kantorovich {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (h3 : ∀ μ : Fin 4, 3 ≤ N μ) (hE : ∀ μ : Fin 4, Even (N μ)) {k j : ℕ}
    (hN0 : N 0 = 2 * k + 2) (hkj : k = 2 * j + 3) {t α : ℝ}
    (ht : 0 ≤ t) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (C : KeptLink N → KeptLink N → ℝ) (hC0 : ∀ x y, 0 ≤ C x y)
    (hCW : KrInterdep (probHaar SU2Group) su2ChordDist
      (decimatedWeight χ t : (KeptLink N → SU2Group) → ℝ) C)
    (hrow : ∀ x, ∑ y, C x y ≤ α)
    (hφ : RangeOne C (fun x : KeptLink N ↦ lev k x.1 / 2))
    (p : Plaquette4D N) (hp : (p.1 0).val = k)
    {g : (Link4D N → SU2Group) → ℝ} {mg Mg : ℝ} (hg : Measure.Weight g mg Mg)
    (hgfree : ∀ e : Link4D N, linkTime e ≠ 0 → linkTime e ≠ 2 * k + 1 → Measure.Free g e) :
    |Measure.gibbs (probHaar SU2Group) (wilsonBoltzmann4D χ t : (Link4D N → SU2Group) → ℝ)
          (fun U ↦ χ (plaquetteHolonomy4D U p) * g U) -
        Measure.gibbs (probHaar SU2Group) (wilsonBoltzmann4D χ t : (Link4D N → SU2Group) → ℝ)
            (fun U ↦ χ (plaquetteHolonomy4D U p)) *
          Measure.gibbs (probHaar SU2Group)
            (wilsonBoltzmann4D χ t : (Link4D N → SU2Group) → ℝ) g| ≤
      Measure.gibbs (probHaar SU2Group) (wilsonBoltzmann4D χ t : (Link4D N → SU2Group) → ℝ) g *
        ((2 * (Fintype.card (KeptLink N) : ℝ)) *
          ((8 + 64 * t * Real.exp (32 * t)) * (Fintype.card (KeptLink N) : ℝ)) *
          α ^ j / (1 - α)) := by
  have h2 : ∀ μ : Fin 4, 2 ≤ N μ := fun μ ↦ le_trans (by norm_num) (h3 μ)
  have hχ : Continuous (charPlaq SU2Group su2FundRep) := continuous_chi
  obtain ⟨W, hWdef⟩ : ∃ W : (Link4D N → SU2Group) → ℝ, W = wilsonBoltzmann4D χ t := ⟨_, rfl⟩
  rw [← hWdef]
  obtain ⟨mW, MW, hW⟩ : ∃ mW MW : ℝ, Measure.Weight W mW MW := by
    rw [hWdef]; exact ⟨_, _, wilson_weight (N := N) hχ su2_abs_charPlaq_le t⟩
  have hcf : ∀ {a e : Link4D N},
      (∀ q : Plaquette4D N, a ∈ plaqBoundary q → e ∉ plaqBoundary q) →
      Measure.CondFree (probHaar SU2Group) W a e := fun hno ↦ by
    rw [hWdef]; exact wilson_condFree χ t hno
  obtain ⟨a, ⟨hap, hac⟩, -⟩ := existsUnique_cover h2 hE p
  obtain ⟨f, hfdef⟩ : ∃ f : (Link4D N → SU2Group) → ℝ,
      f = fun U ↦ χ (plaquetteHolonomy4D U p) := ⟨_, rfl⟩
  have hf : Measure.Obs f 2 := by rw [hfdef]; exact plaq_obs hχ su2_abs_charPlaq_le p
  have hffree : ∀ e : Link4D N, e ∉ plaqBoundary p → Measure.Free f e := fun e he ω x ↦ by
    rw [hfdef]; exact congrArg χ (plaquetteHolonomy4D_update_of_not_mem ω he x)
  obtain ⟨f', hf'def⟩ : ∃ f' : (Link4D N → SU2Group) → ℝ,
      f' = Measure.condExp (probHaar SU2Group) W a f := ⟨_, rfl⟩
  have hf' : Measure.Obs f' 2 := by rw [hf'def]; exact Measure.condExp_obs hW a hf
  have hf'free : ∀ e : Link4D N,
      (e ≠ a → ∀ q : Plaquette4D N, a ∈ plaqBoundary q → e ∉ plaqBoundary q) →
      Measure.Free f' e := fun e he ↦ by
    rw [hf'def]
    by_cases hea : e = a
    · rw [hea]; exact Measure.free_condExp_self W a f
    · exact Measure.free_condExp hea (hcf (he hea)) (hffree e (he hea p hap))
  have hf'cov : ∀ e : Link4D N, IsCover e → Measure.Free f' e := fun e hec ↦
    hf'free e fun hea q haq ↦ not_mem_plaqBoundary_of_cover h2 hE hac hec (Ne.symm hea) haq
  have hgobs : Measure.Obs g Mg := ⟨hg.meas, fun ω ↦ hg.abs_le ω⟩
  obtain ⟨L, hLdef⟩ : ∃ L : List (Link4D N), L = (Finset.univ.filter (fun e : Link4D N ↦
      IsCover e ∧ (linkTime e = 0 ∨ linkTime e = 2 * k + 1))).toList := ⟨_, rfl⟩
  have hLmem : ∀ s : Link4D N, s ∈ L ↔
      IsCover s ∧ (linkTime s = 0 ∨ linkTime s = 2 * k + 1) := fun s ↦ by
    rw [hLdef, Finset.mem_toList, Finset.mem_filter]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ _, h⟩⟩
  obtain ⟨g', hg'def⟩ : ∃ g' : (Link4D N → SU2Group) → ℝ,
      g' = Measure.sweep (probHaar SU2Group) W L g := ⟨_, rfl⟩
  have hg'obs : Measure.Obs g' Mg := by rw [hg'def]; exact Measure.sweep_obs hW L hgobs
  have hg'lo : ∀ ω, mg ≤ g' ω := fun ω ↦ by rw [hg'def]; exact Measure.le_sweep hW L hgobs hg.lo ω
  have hLcf : ∀ s ∈ L, ∀ e : Link4D N, IsCover e → s ≠ e →
      Measure.CondFree (probHaar SU2Group) W s e := fun s hs e hec hse ↦
    hcf fun q hsq ↦ not_mem_plaqBoundary_of_cover h2 hE ((hLmem s).mp hs).1 hec hse hsq
  have hg'cov : ∀ e : Link4D N, IsCover e → Measure.Free g' e := fun e hec ↦ by
    rw [hg'def]
    by_cases heL : e ∈ L
    · exact Measure.free_sweep_mem L
        (fun s hs s' hs' hss ↦ hLcf s hs s' ((hLmem s').mp hs').1 hss) g e heL
    · have hne : ¬(linkTime e = 0 ∨ linkTime e = 2 * k + 1) :=
        fun h ↦ heL ((hLmem e).mpr ⟨hec, h⟩)
      exact Measure.free_sweep L (fun s hs hse ↦ hLcf s hs e hec hse)
        (hgfree e (fun h ↦ hne (Or.inl h)) (fun h ↦ hne (Or.inr h)))
  have hg'far : ∀ e : Link4D N,
      ¬(linkTime e = 2 * k ∨ linkTime e = 2 * k + 1 ∨ linkTime e = 0 ∨ linkTime e = 1) →
      Measure.Free g' e := fun e he ↦ by
    rw [hg'def]
    exact Measure.free_sweep L
      (fun s hs _ ↦ hcf (no_common_of_cut hN0 ((hLmem s).mp hs).2 he))
      (hgfree e (fun h ↦ he (Or.inr (Or.inr (Or.inl h)))) (fun h ↦ he (Or.inr (Or.inl h))))
  have hta := linkTime_of_mem hN0 hp hap
  have hga : Measure.Free g a := hgfree a (by omega) (by omega)
  have hfg : Measure.Obs (fun U ↦ g U * f U) (Mg * 2) :=
    ⟨hgobs.meas.mul hf.meas, fun ω ↦ by
      rw [abs_mul]; exact mul_le_mul (hgobs.bd ω) (hf.bd ω) (abs_nonneg _) hgobs.nonneg_K⟩
  have hE1a : Measure.gibbs (probHaar SU2Group) W (fun U ↦ f U * g U) =
      Measure.gibbs (probHaar SU2Group) W (fun U ↦ f' U * g U) := by
    have e1 : (fun U ↦ f U * g U) = fun U ↦ g U * f U := funext fun U ↦ mul_comm _ _
    have e3 : (fun U ↦ f' U * g U) = fun U ↦ g U * f' U := funext fun U ↦ mul_comm _ _
    have e2 := Measure.gibbs_condExp (μ := probHaar SU2Group) hW a hfg
    rw [Measure.condExp_mul_of_free hga f, ← hf'def] at e2
    rw [e1, e3]; exact e2.symm
  have hE1b : Measure.gibbs (probHaar SU2Group) W (fun U ↦ f' U * g' U) =
      Measure.gibbs (probHaar SU2Group) W (fun U ↦ f' U * g U) := by
    rw [hg'def]
    exact Measure.gibbs_mul_sweep hW hf' L (fun s hs ↦ hf'cov s ((hLmem s).mp hs).1) hgobs
  have hE3a : Measure.gibbs (probHaar SU2Group) W g' =
      Measure.gibbs (probHaar SU2Group) W g := by
    rw [hg'def]; exact Measure.gibbs_sweep hW L hgobs
  have hE2a : Measure.gibbs (probHaar SU2Group) W f' =
      Measure.gibbs (probHaar SU2Group) W f := by
    rw [hf'def]; exact Measure.gibbs_condExp hW a hf
  have htr : ∀ {Φ : (Link4D N → SU2Group) → ℝ} {K : ℝ}, Measure.Obs Φ K →
      (∀ e : Link4D N, IsCover e → Measure.Free Φ e) →
      Measure.gibbs (probHaar SU2Group) W Φ =
        Measure.gibbs (probHaar SU2Group)
          (decimatedWeight χ t : (KeptLink N → SU2Group) → ℝ)
          (fun u₀ ↦ Φ (merge (fun _ ↦ 1) u₀)) := fun hΦ hfree ↦ by
    rw [hWdef]; exact gibbs_wilson_eq_gibbs_decimated hχ su2_abs_charPlaq_le t hΦ hfree
  let F : (KeptLink N → SU2Group) → ℝ := fun u₀ ↦ f' (merge (fun _ ↦ 1) u₀)
  let Γ : (KeptLink N → SU2Group) → ℝ := fun u₀ ↦ g' (merge (fun _ ↦ 1) u₀)
  have hmm : Measurable fun u₀ : KeptLink N → SU2Group ↦
      merge (fun _ : CoverLink N ↦ (1 : SU2Group)) u₀ := measurable_merge_kept _
  have hFobs : Measure.Obs F 2 := ⟨hf'.meas.comp hmm, fun u₀ ↦ hf'.bd _⟩
  have hΓw : Measure.Weight Γ mg Mg :=
    ⟨hg'obs.meas.comp hmm, hg.mpos, fun u₀ ↦ hg'lo _,
      fun u₀ ↦ le_trans (le_abs_self _) (hg'obs.bd _)⟩
  have hD2 : Measure.gibbs (probHaar SU2Group) W f =
      Measure.gibbs (probHaar SU2Group) (decimatedWeight χ t : (KeptLink N → SU2Group) → ℝ) F := by
    rw [← hE2a, htr hf' hf'cov]
  have hD3 : Measure.gibbs (probHaar SU2Group) W g =
      Measure.gibbs (probHaar SU2Group) (decimatedWeight χ t : (KeptLink N → SU2Group) → ℝ) Γ := by
    rw [← hE3a, htr hg'obs hg'cov]
  have hfg' : Measure.Obs (fun U ↦ f' U * g' U) (2 * Mg) :=
    ⟨hf'.meas.mul hg'obs.meas, fun ω ↦ by
      rw [abs_mul]; exact mul_le_mul (hf'.bd ω) (hg'obs.bd ω) (abs_nonneg _) hf'.nonneg_K⟩
  have hfg'cov : ∀ e : Link4D N, IsCover e → Measure.Free (fun U ↦ f' U * g' U) e :=
    fun e hec ω x ↦ by
      change f' (Function.update ω e x) * g' (Function.update ω e x) = f' ω * g' ω
      rw [hf'cov e hec ω x, hg'cov e hec ω x]
  have hD1 : Measure.gibbs (probHaar SU2Group) W (fun U ↦ f U * g U) =
      Measure.gibbs (probHaar SU2Group) (decimatedWeight χ t : (KeptLink N → SU2Group) → ℝ)
        (fun u₀ ↦ F u₀ * Γ u₀) := by
    rw [hE1a, ← hE1b, htr hfg' hfg'cov]
  have hla : lev k a ≤ 1 := by unfold lev Nat.dist; omega
  let L_c : ℝ := 8 + 64 * t * Real.exp (32 * t)
  have hL_nn : 0 ≤ L_c := by dsimp [L_c]; positivity
  let d : KeptLink N → ℝ := fun x ↦ if commonPlaq a x.1 = 0 then 0 else L_c
  have hF_lip : LipBound su2ChordDist F d := by
    have h := decimated_plaq_condExp_lip_su2ChordDist h3 ht p a hac hap
    simpa [F, d, L_c, hf'def, hfdef, hWdef] using h
  have hdsum : ∑ x : KeptLink N, d x ≤ L_c * (Fintype.card (KeptLink N) : ℝ) := by
    have k1 : ∑ x : KeptLink N, d x ≤ ∑ _x : KeptLink N, L_c :=
      Finset.sum_le_sum fun x _ ↦ by dsimp [d]; split_ifs <;> linarith
    have k2 : (∑ _x : KeptLink N, L_c) = L_c * (Fintype.card (KeptLink N) : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    linarith
  have hdlev : ∀ x : KeptLink N, 1 < lev k x.1 / 2 → d x = 0 := fun x hx ↦ by
    have hc : commonPlaq a x.1 = 0 := by
      unfold commonPlaq
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro q _ hq
      have k1 := lev_le_of_common_even hN0 hq.1 hq.2
      omega
    dsimp [d]; rw [ite_eq_left hc]
  have hΓfree : ∀ x : KeptLink N,
      ¬(linkTime x.1 = 2 * k ∨ linkTime x.1 = 2 * k + 1 ∨ linkTime x.1 = 0 ∨
        linkTime x.1 = 1) →
      ∀ ω v, Γ (Function.update ω x v) = Γ ω := fun x hx ω v ↦ by
    dsimp [Γ]; rw [merge_update_kept]; exact hg'far x.1 hx _ v
  have hreads : ∀ x : KeptLink N, lev k x.1 / 2 < 1 + j →
      ¬(linkTime x.1 = 2 * k ∨ linkTime x.1 = 2 * k + 1 ∨ linkTime x.1 = 0 ∨
        linkTime x.1 = 1) := by
    intro x hx h; unfold lev Nat.dist at hx; omega
  obtain ⟨mD, MD, hWD⟩ : ∃ mD MD : ℝ, Measure.Weight
      (decimatedWeight χ t : (KeptLink N → SU2Group) → ℝ) mD MD :=
    ⟨_, _, decimated_weight hχ su2_abs_charPlaq_le t⟩
  have hcov := cov_le_kantorovich (μ := probHaar SU2Group) su2ChordDist_isBoundedPseudometric
    hWD C hC0 hCW α hα0 hα1 hrow (fun x : KeptLink N ↦ lev k x.1 / 2) hφ hFobs d hF_lip 1 j
    hdlev hΓw
    (fun x : KeptLink N ↦
      linkTime x.1 = 2 * k ∨ linkTime x.1 = 2 * k + 1 ∨ linkTime x.1 = 0 ∨ linkTime x.1 = 1)
    hΓfree hreads
  rw [← hD1, ← hD2, ← hD3] at hcov
  have h1α : 0 < 1 - α := by linarith
  have hsr : (∑ x : KeptLink N,
      if (linkTime x.1 = 2 * k ∨ linkTime x.1 = 2 * k + 1 ∨ linkTime x.1 = 0 ∨
        linkTime x.1 = 1) then (2 : ℝ) else 0) ≤ 2 * (Fintype.card (KeptLink N) : ℝ) := by
    have hle : (∑ x : KeptLink N,
        if (linkTime x.1 = 2 * k ∨ linkTime x.1 = 2 * k + 1 ∨ linkTime x.1 = 0 ∨
          linkTime x.1 = 1) then (2 : ℝ) else 0) ≤ ∑ _x : KeptLink N, (2 : ℝ) :=
      Finset.sum_le_sum fun x _ ↦ by split_ifs <;> norm_num
    have heq : (∑ _x : KeptLink N, (2 : ℝ)) = 2 * (Fintype.card (KeptLink N) : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    linarith
  have hd0 : 0 ≤ ∑ x : KeptLink N, d x := Finset.sum_nonneg fun x _ ↦ hF_lip.1 x
  have hB : (∑ x : KeptLink N,
        if (linkTime x.1 = 2 * k ∨ linkTime x.1 = 2 * k + 1 ∨ linkTime x.1 = 0 ∨
          linkTime x.1 = 1) then (2 : ℝ) else 0) * (∑ x : KeptLink N, d x) *
        α ^ j / (1 - α) ≤
      (2 * (Fintype.card (KeptLink N) : ℝ)) * (L_c * (Fintype.card (KeptLink N) : ℝ)) *
        α ^ j / (1 - α) := by
    rw [div_le_div_iff_of_pos_right h1α]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hsr hdsum hd0 (by positivity))
      (pow_nonneg hα0 _)
  have hgpos : 0 ≤ Measure.gibbs (probHaar SU2Group) W g :=
    le_trans hg.mpos.le (Measure.le_gibbs_of_le hW hgobs mg hg.lo)
  subst hfdef
  exact le_trans hcov (mul_le_mul_of_nonneg_left hB hgpos)

private lemma abs_le_of_mul_cov_ccwk {x y z B B' S : ℝ} (hS : 0 < S)
    (hUW : (x - y) * S = x * S - z) (hcov : |z - x * S| ≤ S * B') (hB : B' ≤ B) :
    |x - y| ≤ B := by
  have e1 : |x - y| * S = |(x - y) * S| := by rw [abs_mul, abs_of_pos hS]
  have h2 : |x - y| * S ≤ B * S := by
    rw [e1, hUW, abs_sub_comm]
    refine le_trans hcov ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hB hS.le
  exact le_of_mul_le_mul_right h2 hS

/-- **`CCWK1e` (`swapDefect4D_le_of_su2_krInterdep` & `su2ColdWindowUpTo_of_krInterdep`):**
    Complete Kantorovich–Rubinstein metric cold-window gateway for 4D `SU(2)`:
    1. Any uniform metric `KrInterdep` family on `[0, β]` with `RangeOne` and row sum `≤ α < 1`
       gives `swapDefect4D SU2Group χ β (4 j + 8) ≤ β * (196608 * (8 + 64 β exp(32 β)) *
       (4 j + 8)^12 * (α^j / (1 - α)))`.
    2. Consequently, any uniform `α < 1` metric `KrInterdep` family on `[0, β_max]` across the
       even sides `4 j + 8` implies `SU2ColdWindowUpTo β_max`. -/
theorem swapDefect4D_le_of_su2_krInterdep (j : ℕ) {β α : ℝ}
    (hβ : 0 ≤ β) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hkr : ∀ t ∈ Set.Icc (0 : ℝ) β,
      let N := cons4 (4 * j + 7 + 1) (spaceSides (4 * j + 7))
      ∃ C : KeptLink N → KeptLink N → ℝ,
        (∀ x y, 0 ≤ C x y) ∧
        KrInterdep (probHaar SU2Group) su2ChordDist
          (decimatedWeight χ t : (KeptLink N → SU2Group) → ℝ) C ∧
        (∀ x, ∑ y, C x y ≤ α) ∧
        RangeOne C (fun x : KeptLink N ↦ lev (2 * j + 3) x.1 / 2)) :
    swapDefect4D SU2Group χ β (4 * j + 7 + 1) ≤
      β * (196608 * (8 + 64 * β * Real.exp (32 * β)) * ((4 * j + 8 : ℕ) : ℝ) ^ 12 *
        (α ^ j / (1 - α))) := by
  have hχ : Continuous (charPlaq SU2Group su2FundRep) := continuous_chi
  let Ms := spaceSides (4 * j + 7)
  let N := cons4 (4 * j + 7 + 1) Ms
  have hMs : ∀ a : Fin 3, 3 ≤ Ms a := fun _ ↦ by change 3 ≤ 2 * (4 * j + 7 + 1); omega
  have hMsE : ∀ a : Fin 3, Even (Ms a) := fun _ ↦ by change Even (2 * (4 * j + 7 + 1)); exact even_two_mul _
  have hN0 : N 0 = 2 * (2 * j + 3) + 2 := by dsimp [N]; omega
  have h3 : ∀ μ : Fin 4, 3 ≤ N μ := fun μ ↦
    Fin.cases (by dsimp [N]; omega) (fun a ↦ hMs a) μ
  have hE : ∀ μ : Fin 4, Even (N μ) := fun μ ↦
    Fin.cases (by dsimp [N]; exact ⟨2 * j + 4, by omega⟩) (fun a ↦ hMsE a) μ
  have hcSN : Fintype.card (Site4D N) = 8 * (4 * j + 8) ^ 4 := by
    dsimp [N, Ms]; rw [card_site4D_cons4]
    simp only [spaceSides, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; ring
  have hcLN : Fintype.card (Link4D N) = 32 * (4 * j + 8) ^ 4 := by
    rw [card_link4D, ← card_site4D, hcSN]; ring
  have hcS : (Fintype.card (Site4D N) : ℝ) = 8 * ((4 * j + 8 : ℕ) : ℝ) ^ 4 := by
    rw [hcSN]; push_cast; ring
  have hcL : (Fintype.card (Link4D N) : ℝ) = 32 * ((4 * j + 8 : ℕ) : ℝ) ^ 4 := by
    rw [hcLN]; push_cast; ring
  have h1α : 0 < 1 - α := by linarith
  have hslope : ∀ t ∈ Set.Icc (0 : ℝ) β,
      |2 * ymExpect4D SU2Group χ t N (plaqSum χ) -
          ymExpect4D SU2Group χ t (cons4 (2 * (4 * j + 7 + 1)) Ms) (plaqSum χ)| ≤
        196608 * (8 + 64 * β * Real.exp (32 * β)) * ((4 * j + 8 : ℕ) : ℝ) ^ 12 *
          (α ^ j / (1 - α)) := by
    intro t ht
    obtain ⟨C, hC0, hCW, hrow, hφ⟩ := hkr t ht
    obtain ⟨jj, hjj⟩ : ∃ jj : Fin (4 * j + 7), jj.val = 2 * j + 3 := ⟨⟨2 * j + 3, by omega⟩, rfl⟩
    have hL_mono : 8 + 64 * t * Real.exp (32 * t) ≤ 8 + 64 * β * Real.exp (32 * β) := by
      have hexp : Real.exp (32 * t) ≤ Real.exp (32 * β) := Real.exp_le_exp.mpr (by linarith [ht.2])
      have hm := mul_le_mul ht.2 hexp (Real.exp_pos _).le hβ
      linarith
    have hshift : ∀ p : Plaquette4D N, (p.1 0).val = 2 * j + 3 →
        |ymExpect4D SU2Group χ t N (fun U ↦ χ (plaquetteHolonomy4D U p)) -
          ymExpect4D SU2Group χ t (cons4 (2 * (4 * j + 7 + 1)) Ms)
            (fun V ↦ χ (plaquetteHolonomy4D (firstBlock SU2Group Ms (4 * j + 7) V) p))| ≤
          (2 * (Fintype.card (Link4D N) : ℝ)) *
            ((8 + 64 * β * Real.exp (32 * β)) * (Fintype.card (Link4D N) : ℝ)) *
            α ^ j / (1 - α) := by
      intro p hp
      obtain ⟨mg, Mg, hg⟩ := swapInner_weight (Ms := Ms) (m := 4 * j + 7) hχ t
      have hgfree : ∀ e : Link4D N, linkTime e ≠ 0 → linkTime e ≠ 2 * (2 * j + 3) + 1 →
          Measure.Free (swapInner χ t Ms (4 * j + 7)) e := fun e h0 hm ω x ↦
        swapInner_update_of_inner χ t ω h0 (fun h ↦ hm (by omega)) x
      have hcov := decimated_cov_le_kantorovich h3 hE hN0 rfl ht.1 hα0 hα1 C hC0 hCW hrow hφ
        p hp hg hgfree
      have hUW := unwrap_covariance hχ t Ms (4 * j + 7)
        (φ := fun U ↦ χ (plaquetteHolonomy4D U p))
        (hχ.comp (continuous_plaquetteHolonomy4D SU2Group p))
      have hpos := swapMean_pos hχ t Ms (4 * j + 7)
      have hcard : (Fintype.card (KeptLink N) : ℝ) ≤ (Fintype.card (Link4D N) : ℝ) := by
        exact_mod_cast Fintype.card_subtype_le _
      have hLt_nn : 0 ≤ 8 + 64 * t * Real.exp (32 * t) := by
        have := ht.1; positivity
      have hB : (2 * (Fintype.card (KeptLink N) : ℝ)) *
            ((8 + 64 * t * Real.exp (32 * t)) * (Fintype.card (KeptLink N) : ℝ)) *
            α ^ j / (1 - α) ≤
          (2 * (Fintype.card (Link4D N) : ℝ)) *
            ((8 + 64 * β * Real.exp (32 * β)) * (Fintype.card (Link4D N) : ℝ)) *
            α ^ j / (1 - α) := by
        rw [div_le_div_iff_of_pos_right h1α]
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hα0 _)
        refine mul_le_mul (by linarith) ?_ (mul_nonneg hLt_nn (Nat.cast_nonneg _)) (by positivity)
        exact mul_le_mul hL_mono hcard (Nat.cast_nonneg _) (by linarith)
      exact abs_le_of_mul_cov_ccwk hpos hUW hcov hB
    have h1 := ymExpect4D_plaqSum_eq_card_mul (G := SU2Group) hχ t
      (consSite4D (timeOf (4 * j + 7) jj.castSucc) (0 : Site3D Ms))
    have h2 := ymExpect4D_plaqSum_eq_card_mul (G := SU2Group) hχ t
      (consSite4D (timeLo (4 * j + 7) jj.castSucc) (0 : Site3D Ms))
    have hcardN : Fintype.card (Site4D (cons4 (2 * (4 * j + 7 + 1)) Ms)) =
        2 * Fintype.card (Site4D N) := by
      dsimp [N]; rw [card_site4D_cons4, card_site4D_cons4]; ring
    have hcard : (Fintype.card (Site4D (cons4 (2 * (4 * j + 7 + 1)) Ms)) : ℝ) =
        2 * (Fintype.card (Site4D N) : ℝ) := by exact_mod_cast hcardN
    have hterm : ∀ pq : {pq : Fin 4 × Fin 4 // pq.1 < pq.2},
        |ymExpect4D SU2Group χ t N
            (fun U ↦ χ (plaquetteHolonomy4D U
              (consSite4D (timeOf (4 * j + 7) jj.castSucc) (0 : Site3D Ms), pq))) -
          ymExpect4D SU2Group χ t (cons4 (2 * (4 * j + 7 + 1)) Ms)
            (fun V ↦ χ (plaquetteHolonomy4D V
              (consSite4D (timeLo (4 * j + 7) jj.castSucc) (0 : Site3D Ms), pq)))| ≤
        (2 * (Fintype.card (Link4D N) : ℝ)) *
          ((8 + 64 * β * Real.exp (32 * β)) * (Fintype.card (Link4D N) : ℝ)) *
          α ^ j / (1 - α) := by
      intro pq
      have hfb : (fun V : Link4D (cons4 (2 * (4 * j + 7 + 1)) Ms) → SU2Group ↦
          χ (plaquetteHolonomy4D V
            (consSite4D (timeLo (4 * j + 7) jj.castSucc) (0 : Site3D Ms), pq))) =
          fun V ↦ χ (plaquetteHolonomy4D (firstBlock SU2Group Ms (4 * j + 7) V)
            (consSite4D (timeOf (4 * j + 7) jj.castSucc) (0 : Site3D Ms), pq)) :=
        funext fun V ↦ by rw [plaquetteHolonomy4D_firstBlock]
      rw [hfb]
      refine hshift _ ?_
      change (timeOf (4 * j + 7) jj.castSucc).val = 2 * j + 3
      rw [timeOf_val, Fin.val_castSucc, hjj]
    rw [h1, h2, hcard]
    have hsum : |∑ pq : {pq : Fin 4 × Fin 4 // pq.1 < pq.2},
        (ymExpect4D SU2Group χ t N
            (fun U ↦ χ (plaquetteHolonomy4D U
              (consSite4D (timeOf (4 * j + 7) jj.castSucc) (0 : Site3D Ms), pq))) -
          ymExpect4D SU2Group χ t (cons4 (2 * (4 * j + 7 + 1)) Ms)
            (fun V ↦ χ (plaquetteHolonomy4D V
              (consSite4D (timeLo (4 * j + 7) jj.castSucc) (0 : Site3D Ms), pq))))| ≤
        6 * ((2 * (Fintype.card (Link4D N) : ℝ)) *
          ((8 + 64 * β * Real.exp (32 * β)) * (Fintype.card (Link4D N) : ℝ)) *
          α ^ j / (1 - α)) := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      refine le_trans (Finset.sum_le_sum fun pq _ ↦ hterm pq) (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_orientedPlanes4D]
      norm_num
    rw [Finset.sum_sub_distrib] at hsum
    have heq : ∀ a A B : ℝ, 2 * (a * A) - 2 * a * B = 2 * a * (A - B) := fun a A B ↦ by ring
    have h2c : (0 : ℝ) ≤ 2 * (Fintype.card (Site4D N) : ℝ) := by positivity
    rw [heq, abs_mul, abs_of_nonneg h2c]
    have hstep := mul_le_mul_of_nonneg_left hsum h2c
    rw [hcS, hcL] at hstep
    rw [hcS]
    exact hstep.trans_eq (by ring)
  exact swapDefect4D_le_of_slope_bound hχ hβ (4 * j + 7) hslope

/-- Complete metric cold-window theorem: any uniform `α < 1` Kantorovich–Rubinstein `KrInterdep`
    family on `[0, β_max]` yields `SU2ColdWindowUpTo β_max`. -/
theorem su2ColdWindowUpTo_of_krInterdep {β_max α : ℝ}
    (hβ : 0 ≤ β_max) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hkr : ∀ (j : ℕ) (t : ℝ), 0 ≤ t → t ≤ β_max →
      let N := cons4 (4 * j + 7 + 1) (spaceSides (4 * j + 7))
      ∃ C : KeptLink N → KeptLink N → ℝ,
        (∀ x y, 0 ≤ C x y) ∧
        KrInterdep (probHaar SU2Group) su2ChordDist
          (decimatedWeight χ t : (KeptLink N → SU2Group) → ℝ) C ∧
        (∀ x, ∑ y, C x y ≤ α) ∧
        RangeOne C (fun x : KeptLink N ↦ lev (2 * j + 3) x.1 / 2)) :
    SU2ColdWindowUpTo β_max := by
  let A_c : ℝ := β_max * (196608 * (8 + 64 * β_max * Real.exp (32 * β_max)))
  have hA_nn : 0 ≤ A_c := by dsimp [A_c]; positivity
  obtain ⟨j, hj⟩ := exists_decBound_le hA_nn hα0 hα1
  refine ⟨32 * (4 * j + 7 + 1), fun N hN β hβ0 hβ_le ↦ ?_⟩
  have hside : swapDefect4D SU2Group χ β (4 * j + 7 + 1) ≤ 1 / 80 := by
    have h := swapDefect4D_le_of_su2_krInterdep j hβ0 hα0 hα1
      (fun t ht ↦ hkr j t ht.1 (ht.2.trans hβ_le))
    have hL_mono : 8 + 64 * β * Real.exp (32 * β) ≤ 8 + 64 * β_max * Real.exp (32 * β_max) := by
      have hexp : Real.exp (32 * β) ≤ Real.exp (32 * β_max) := Real.exp_le_exp.mpr (by linarith)
      have hm := mul_le_mul hβ_le hexp (Real.exp_pos _).le hβ
      linarith
    have hprod_le : β * (196608 * (8 + 64 * β * Real.exp (32 * β))) ≤ A_c := by
      dsimp [A_c]
      have h1 : 196608 * (8 + 64 * β * Real.exp (32 * β)) ≤
          196608 * (8 + 64 * β_max * Real.exp (32 * β_max)) := by linarith
      exact mul_le_mul hβ_le h1 (by positivity) hβ
    have hfac_nn : 0 ≤ ((4 * j + 8 : ℕ) : ℝ) ^ 12 * (α ^ j / (1 - α)) := by
      have h1α : 0 < 1 - α := by linarith
      exact mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 12) (div_nonneg (pow_nonneg hα0 j) h1α.le)
    have hmul := mul_le_mul_of_nonneg_right hprod_le hfac_nn
    have hrew1 : β * (196608 * (8 + 64 * β * Real.exp (32 * β))) *
        (((4 * j + 8 : ℕ) : ℝ) ^ 12 * (α ^ j / (1 - α))) =
        β * (196608 * (8 + 64 * β * Real.exp (32 * β)) * ((4 * j + 8 : ℕ) : ℝ) ^ 12 *
          (α ^ j / (1 - α))) := by ring
    have hrew2 : A_c * (((4 * j + 8 : ℕ) : ℝ) ^ 12 * (α ^ j / (1 - α))) =
        A_c * ((4 * j + 8 : ℕ) : ℝ) ^ 12 * (α ^ j / (1 - α)) := by ring
    linarith
  have hfar := carrier_far su2GaugeCarrier β (N := 4 * j + 7 + 1) (by omega) hside (M := N) hN
  exact hfar.1.trans hside

/-- Discrete `0-1` metric on `G` (diameter `1`), under which `Measure.Interdep` (total variation)
    is an exact special case of `KrInterdep`. -/
def discreteDist {G : Type*} [DecidableEq G] (u v : G) : ℝ := if u = v then 0 else 1

/-- **`CCWK1f` (`su2_discrete_krInterdep_at_241_and_chord_w1_ceiling`):**
    1. Every total-variation `su2_decimated_interdep` at `0 ≤ t ≤ 241 / 2000` is an exact instance
       of `KrInterdep` on `discreteDist` with row sum `≤ 9973 / 10000 < 1`;
    2. At `t = 37 / 200` (`2 t = 37 / 100 = 0.370`), the `S³` chordal `W₁` polynomial row ceiling
       satisfies `(64 / (105 π)) * (150 * t²) < 999 / 1000 < 1`, strictly below the geodesic
       `8 / (9 π)` ceiling. -/
theorem su2_discrete_krInterdep_at_241_and_chord_w1_ceiling :
    (∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)],
      (∀ μ : Fin 4, 3 ≤ N μ) → (∀ μ : Fin 4, Even (N μ)) →
      ∀ {t : ℝ}, 0 ≤ t → t ≤ 241 / 2000 →
        KrInterdep (probHaar SU2Group) (@discreteDist SU2Group (Classical.decEq _))
          (decimatedWeight χ t : (KeptLink N → SU2Group) → ℝ) (decimC t) ∧
        (∀ x : KeptLink N, ∑ y : KeptLink N, decimC t x y ≤ 9973 / 10000)) ∧
    (let t : ℝ := 37 / 200
     2 * t = 37 / 100 ∧
     (64 / (105 * Real.pi)) * (150 * t ^ 2) < 999 / 1000 ∧
     (999 / 1000 : ℝ) < 1) := by
  constructor
  · intro N _ h3 hE t ht ht1
    classical
    have h2 : ∀ μ : Fin 4, 2 ≤ N μ := fun μ ↦ le_trans (by norm_num) (h3 μ)
    have hρ : IsBoundedPseudometric (@discreteDist SU2Group (Classical.decEq _)) 1 := by
      refine ⟨fun x ↦ by simp [discreteDist], fun x y ↦ ?_, fun x y z ↦ ?_,
        fun x y ↦ by dsimp [discreteDist]; split_ifs <;> norm_num,
        fun x y ↦ by dsimp [discreteDist]; split_ifs <;> norm_num⟩
      · dsimp [discreteDist]
        by_cases h : x = y
        · subst h; simp
        · have h' : y ≠ x := fun hy ↦ h hy.symm
          simp [h, h']
      · dsimp [discreteDist]
        by_cases hxz : x = z
        · subst hxz; simp only [↓reduceIte]; split_ifs <;> norm_num
        · by_cases hxy : x = y
          · subst hxy; simp [hxz]
          · simp [hxz, hxy]; split_ifs <;> norm_num
    have hWD := decimated_weight (N := N) continuous_chi su2_abs_charPlaq_le t
    have htv := su2_decimated_interdep h3 hE ht
    refine ⟨fun x y hxy ω h ↦ ?_, fun x ↦
      le_trans (decimC_row_le h2 hE ht x) (le_trans (alphaD_mono ht ht1) alphaD_le)⟩
    by_cases heq : ω y = h
    · rw [← heq, Function.update_eq_self]
      refine ⟨by simp [discreteDist], fun ψ _ _ ↦ by simp [discreteDist]⟩
    · have hd1 : @discreteDist SU2Group (Classical.decEq _) (ω y) h = 1 := by
        dsimp [discreteDist]; simp only [heq, ↓reduceIte]
      rw [hd1, mul_one]
      have hkr := krBounded_of_tv (probHaar SU2Group) hρ
        (Measure.cond_integrable hWD x ω)
        (Measure.cond_integrable hWD x (Function.update ω y h))
        (by rw [Measure.cond_integral hWD x ω, Measure.cond_integral hWD x (Function.update ω y h)])
      rw [mul_one] at hkr
      exact ⟨decimC_nonneg ht x y, fun ψ hψ hlip ↦ le_trans (hkr.2 ψ hψ hlip) (htv x y hxy ω h)⟩
  · dsimp only
    have hlo := Real.pi_gt_d4
    have hpos := Real.pi_pos
    refine ⟨by norm_num, ?_, by norm_num⟩
    have heq : (64 / (105 * Real.pi)) * (150 * (37 / 200 : ℝ) ^ 2) =
        2738 / (875 * Real.pi) := by
      field_simp; ring
    rw [heq, div_lt_iff₀ (by positivity)]
    linarith

end CCWK1MetricGateway

/-! ## Section 2 (`CCWK2`). Zero-Computer Piece-Discharging (`Lemma E6`), Exact 4D Loomis–Whitney
    (`Lemma LW4`), Contact-Graph Cycle Exponent `2229 / 5000 < 1 / 2`, and `SU(2)` `c₁` Clearance -/

section CCWK2PieceDischargingAndLoomisWhitney

/-- Four possible states of an edge on a 4-cycle plaquette `p` relative to a connected component
    `C` of the contact graph `G = G₄ ∪ G₆` and the 2-link set `L₂`. -/
inductive PlaqEdgeState4
  | inC
  | inGOut
  | l2Donor
  | l2Other
  deriving DecidableEq, Repr

private def plaqEdgeU (i : Fin 4) : Fin 4 := i

private def plaqEdgeV : Fin 4 → Fin 4
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 => 0

/-- Admissibility of a 4-cycle plaquette edge-state assignment `es` and vertex mask `vm`. -/
def isAdmissiblePlaqState4 (es : Fin 4 → PlaqEdgeState4) (vm : Fin 4 → Bool) : Prop :=
  ∀ i : Fin 4, match es i with
    | .inC => vm (plaqEdgeU i) = true ∧ vm (plaqEdgeV i) = true
    | .inGOut => vm (plaqEdgeU i) = false ∧ vm (plaqEdgeV i) = false
    | .l2Donor => vm (plaqEdgeU i) = true ∧ vm (plaqEdgeV i) = true
    | .l2Other => True

/-- Net discharging charge `n_C(p) - inc₂(p, V(C)) + recv(p)` on a 4-cycle plaquette `p`. -/
def plaqDischargingNetCharge (es : Fin 4 → PlaqEdgeState4) (vm : Fin 4 → Bool) : ℤ :=
  (∑ i : Fin 4, if es i = .inC then (1 : ℤ) else 0) -
  (∑ i : Fin 4, if es i = .l2Donor ∨ es i = .l2Other then
      (if vm (plaqEdgeU i) then (1 : ℤ) else 0) +
      (if vm (plaqEdgeV i) then (1 : ℤ) else 0)
    else 0) +
  (∑ i : Fin 4, if es i = .l2Donor then (1 : ℤ) else 0)

private def plaqEdgeNetContrib (s : PlaqEdgeState4) (bu bv : Bool) : ℤ :=
  match s with
  | .inC => 1
  | .inGOut => 0
  | .l2Donor => 1 - ((if bu then 1 else 0) + (if bv then 1 else 0))
  | .l2Other => -((if bu then 1 else 0) + (if bv then 1 else 0))

private lemma plaqDischargingNetCharge_eq_sum (es : Fin 4 → PlaqEdgeState4) (vm : Fin 4 → Bool) :
    plaqDischargingNetCharge es vm =
      ∑ i : Fin 4, plaqEdgeNetContrib (es i) (vm (plaqEdgeU i)) (vm (plaqEdgeV i)) := by
  unfold plaqDischargingNetCharge
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases es i <;> simp only [plaqEdgeNetContrib, reduceCtorEq, false_or, or_false, or_self,
    ↓reduceIte] <;> ring

private lemma plaqEdgeNetContrib_le_zero {es : Fin 4 → PlaqEdgeState4} {vm : Fin 4 → Bool}
    (hadm : isAdmissiblePlaqState4 es vm) {i : Fin 4} (hne : es i ≠ .inC) :
    plaqEdgeNetContrib (es i) (vm (plaqEdgeU i)) (vm (plaqEdgeV i)) ≤ 0 := by
  have hi := hadm i
  cases h : es i with
  | inC => exact absurd h hne
  | inGOut => simp only [plaqEdgeNetContrib]; omega
  | l2Donor => rw [h] at hi; simp only [plaqEdgeNetContrib, hi.1, hi.2, ↓reduceIte]; omega
  | l2Other =>
    simp only [plaqEdgeNetContrib]
    cases vm (plaqEdgeU i) <;> cases vm (plaqEdgeV i) <;> simp only [Bool.false_eq_true, ↓reduceIte]
      <;> omega

private lemma plaqEdgeNetContrib_le_neg_one {es : Fin 4 → PlaqEdgeState4} {vm : Fin 4 → Bool}
    (hadm : isAdmissiblePlaqState4 es vm) {i : Fin 4} (hne : es i ≠ .inC)
    (hv : vm (plaqEdgeU i) = true ∨ vm (plaqEdgeV i) = true) :
    plaqEdgeNetContrib (es i) (vm (plaqEdgeU i)) (vm (plaqEdgeV i)) ≤ -1 := by
  have hi := hadm i
  cases h : es i with
  | inC => exact absurd h hne
  | inGOut =>
    rw [h] at hi
    rcases hv with hu | hv'
    · rw [hi.1] at hu; exact absurd hu (by decide)
    · rw [hi.2] at hv'; exact absurd hv' (by decide)
  | l2Donor => rw [h] at hi; simp only [plaqEdgeNetContrib, hi.1, hi.2, ↓reduceIte]; omega
  | l2Other =>
    simp only [plaqEdgeNetContrib]
    rcases hv with hu | hv'
    · rw [hu]; cases vm (plaqEdgeV i) <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    · rw [hv']; cases vm (plaqEdgeU i) <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

/-- **`CCWK2a` (`plaq_discharging_netCharge_nonpos`):**
    Zero-computer conceptual proof: every admissible 4-cycle plaquette state `(es, vm)` with at
    most 2 edges in `C` has net discharging charge `≤ 0`. -/
theorem plaq_discharging_netCharge_nonpos
    (es : Fin 4 → PlaqEdgeState4) (vm : Fin 4 → Bool)
    (hadm : isAdmissiblePlaqState4 es vm)
    (hnC : (∑ i : Fin 4, if es i = .inC then (1 : ℕ) else 0) ≤ 2) :
    plaqDischargingNetCharge es vm ≤ 0 := by
  rw [plaqDischargingNetCharge_eq_sum, Fin.sum_univ_four]
  rw [Fin.sum_univ_four] at hnC
  have ha_in : ∀ i : Fin 4, es i = .inC →
      plaqEdgeNetContrib (es i) (vm (plaqEdgeU i)) (vm (plaqEdgeV i)) = 1 ∧
      vm (plaqEdgeU i) = true ∧ vm (plaqEdgeV i) = true := fun i hi ↦ by
    have h := hadm i; rw [hi] at h
    exact ⟨by simp only [hi, plaqEdgeNetContrib], h.1, h.2⟩
  by_cases h0 : es 0 = .inC <;> by_cases h1 : es 1 = .inC <;>
    by_cases h2 : es 2 = .inC <;> by_cases h3 : es 3 = .inC
  · simp only [h0, h1, h2, h3, ↓reduceIte] at hnC; omega
  · simp only [h0, h1, h2, h3, ↓reduceIte] at hnC; omega
  · simp only [h0, h1, h2, h3, ↓reduceIte] at hnC; omega
  · have c0 := ha_in 0 h0; have c1 := ha_in 1 h1
    have c2 := plaqEdgeNetContrib_le_neg_one hadm h2 (Or.inl c1.2.2)
    have c3 := plaqEdgeNetContrib_le_neg_one hadm h3 (Or.inr c0.2.1); omega
  · simp only [h0, h1, h2, h3, ↓reduceIte] at hnC; omega
  · have c0 := ha_in 0 h0; have c2 := ha_in 2 h2
    have c1 := plaqEdgeNetContrib_le_neg_one hadm h1 (Or.inl c0.2.2)
    have c3 := plaqEdgeNetContrib_le_neg_one hadm h3 (Or.inr c0.2.1); omega
  · have c0 := ha_in 0 h0; have c3 := ha_in 3 h3
    have c1 := plaqEdgeNetContrib_le_neg_one hadm h1 (Or.inl c0.2.2)
    have c2 := plaqEdgeNetContrib_le_neg_one hadm h2 (Or.inr c3.2.1); omega
  · have c0 := ha_in 0 h0
    have c1 := plaqEdgeNetContrib_le_neg_one hadm h1 (Or.inl c0.2.2)
    have c2 := plaqEdgeNetContrib_le_zero hadm h2
    have c3 := plaqEdgeNetContrib_le_neg_one hadm h3 (Or.inr c0.2.1); omega
  · simp only [h0, h1, h2, h3, ↓reduceIte] at hnC; omega
  · have c1 := ha_in 1 h1; have c2 := ha_in 2 h2
    have c0 := plaqEdgeNetContrib_le_neg_one hadm h0 (Or.inr c1.2.1)
    have c3 := plaqEdgeNetContrib_le_neg_one hadm h3 (Or.inl c2.2.2); omega
  · have c1 := ha_in 1 h1; have c3 := ha_in 3 h3
    have c0 := plaqEdgeNetContrib_le_neg_one hadm h0 (Or.inr c1.2.1)
    have c2 := plaqEdgeNetContrib_le_neg_one hadm h2 (Or.inl c1.2.2); omega
  · have c1 := ha_in 1 h1
    have c0 := plaqEdgeNetContrib_le_neg_one hadm h0 (Or.inr c1.2.1)
    have c2 := plaqEdgeNetContrib_le_neg_one hadm h2 (Or.inl c1.2.2)
    have c3 := plaqEdgeNetContrib_le_zero hadm h3; omega
  · have c2 := ha_in 2 h2; have c3 := ha_in 3 h3
    have c0 := plaqEdgeNetContrib_le_neg_one hadm h0 (Or.inl c3.2.2)
    have c1 := plaqEdgeNetContrib_le_neg_one hadm h1 (Or.inr c2.2.1); omega
  · have c2 := ha_in 2 h2
    have c0 := plaqEdgeNetContrib_le_zero hadm h0
    have c1 := plaqEdgeNetContrib_le_neg_one hadm h1 (Or.inr c2.2.1)
    have c3 := plaqEdgeNetContrib_le_neg_one hadm h3 (Or.inl c2.2.2); omega
  · have c3 := ha_in 3 h3
    have c0 := plaqEdgeNetContrib_le_neg_one hadm h0 (Or.inl c3.2.2)
    have c1 := plaqEdgeNetContrib_le_zero hadm h1
    have c2 := plaqEdgeNetContrib_le_neg_one hadm h2 (Or.inr c3.2.1); omega
  · have c0 := plaqEdgeNetContrib_le_zero hadm h0
    have c1 := plaqEdgeNetContrib_le_zero hadm h1
    have c2 := plaqEdgeNetContrib_le_zero hadm h2
    have c3 := plaqEdgeNetContrib_le_zero hadm h3; omega

/-- **`CCWK2b` (`lemmaE6_component_degree_bound`):**
    Piece-discharging aggregation (`Lemma E6`): `4 * n₄ + 6 * n₆ ≤ 12 * v + 4`. -/
theorem lemmaE6_component_degree_bound {v n₄ n₆ D₂ fIn p33 : ℕ}
    (hdeg : 2 * (n₄ + n₆) + D₂ ≤ 8 * v)
    (hbal : (4 * n₄ + 6 * n₆ : ℤ) - 2 * (D₂ : ℤ) ≤ 4 * (fIn : ℤ) + 2 * (p33 : ℤ))
    (hcase :
      ((fIn + p33 : ℤ) ≤ (n₄ : ℤ) + (n₆ : ℤ) - (v : ℤ) + 1) ∨
      ((fIn + p33 : ℤ) ≤ (n₄ : ℤ) + (n₆ : ℤ) - (v : ℤ) + 2 ∧ 2 * p33 = D₂ ∧ 4 ≤ v)) :
    4 * n₄ + 6 * n₆ ≤ 12 * v + 4 := by
  rcases hcase with hnondeg | ⟨hdeg1, hp33, hv4⟩ <;> omega

/-- 3D coordinate projection of a 4D integer lattice site deleting coordinate `μ : Fin 4`. -/
def axisProj4D (μ : Fin 4) (x : Fin 4 → ℤ) : Fin 3 → ℤ :=
  fun k ↦ x (μ.succAbove k)

/-- Undirected nearest-neighbor edge count `|E(V)|` induced by a finite set `V ⊆ ℤ^4`. -/
def lat4DEdgeCount (V : Finset (Fin 4 → ℤ)) : ℕ :=
  ∑ μ : Fin 4, (V.filter fun x ↦ Function.update x μ (x μ + 1) ∈ V).card

private lemma card_le_mul_proj_2d_ccwk (S : Finset (ℤ × ℤ)) :
    S.card ≤ (S.image Prod.fst).card * (S.image Prod.snd).card := by
  have hsub : S ⊆ (S.image Prod.fst) ×ˢ (S.image Prod.snd) := fun _ hp ↦
    Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_product _ _).le

private lemma amgm_three_real_ccwk {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    3 * (u * v * w) ≤ u ^ 3 + v ^ 3 + w ^ 3 := by
  have hid : u ^ 3 + v ^ 3 + w ^ 3 - 3 * (u * v * w) =
      (1 / 2 : ℝ) * (u + v + w) * ((u - v) ^ 2 + (v - w) ^ 2 + (w - u) ^ 2) := by ring
  have hnn : 0 ≤ (1 / 2 : ℝ) * (u + v + w) * ((u - v) ^ 2 + (v - w) ^ 2 + (w - u) ^ 2) :=
    mul_nonneg (mul_nonneg (by norm_num) (by linarith))
      (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
  linarith

private lemma sum_cube_le_prod3_amgm_ccwk {α : Type*} (s : Finset α)
    (f g h k : α → ℝ) (P : ℝ) (hP : 0 ≤ P)
    (hf : ∀ a ∈ s, 0 ≤ f a) (hg : ∀ a ∈ s, 0 ≤ g a)
    (hh : ∀ a ∈ s, 0 ≤ h a) (hk : ∀ a ∈ s, 0 ≤ k a)
    (hpt : ∀ a ∈ s, f a ^ 3 ≤ P * (g a * h a * k a)) :
    (∑ a ∈ s, f a) ^ 3 ≤ P * (∑ a ∈ s, g a) * (∑ a ∈ s, h a) * (∑ a ∈ s, k a) := by
  set G : ℝ := ∑ a ∈ s, g a
  set H : ℝ := ∑ a ∈ s, h a
  set K : ℝ := ∑ a ∈ s, k a
  have hG : 0 ≤ G := Finset.sum_nonneg hg
  have hH : 0 ≤ H := Finset.sum_nonneg hh
  have hK : 0 ≤ K := Finset.sum_nonneg hk
  by_cases hzero : P = 0 ∨ G = 0 ∨ H = 0 ∨ K = 0
  · have hfa0 : ∀ a ∈ s, f a = 0 := fun a ha ↦ by
      have hprod0 : P * (g a * h a * k a) = 0 := by
        rcases hzero with hP0 | hG0 | hH0 | hK0
        · rw [hP0, zero_mul]
        · have hga : g a = 0 := (Finset.sum_eq_zero_iff_of_nonneg hg).mp hG0 a ha
          rw [hga, zero_mul, zero_mul, mul_zero]
        · have hha : h a = 0 := (Finset.sum_eq_zero_iff_of_nonneg hh).mp hH0 a ha
          rw [hha, mul_zero, zero_mul, mul_zero]
        · have hka : k a = 0 := (Finset.sum_eq_zero_iff_of_nonneg hk).mp hK0 a ha
          rw [hka, mul_zero, mul_zero]
      exact eq_zero_of_pow_eq_zero (le_antisymm (hprod0 ▸ hpt a ha) (pow_nonneg (hf a ha) 3))
    rw [Finset.sum_eq_zero hfa0]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity
  · rw [not_or, not_or, not_or] at hzero
    rcases hzero with ⟨hPne, hGne, hHne, hKne⟩
    have hPpos : 0 < P := lt_of_le_of_ne hP (Ne.symm hPne)
    have hGpos : 0 < G := lt_of_le_of_ne hG (Ne.symm hGne)
    have hHpos : 0 < H := lt_of_le_of_ne hH (Ne.symm hHne)
    have hKpos : 0 < K := lt_of_le_of_ne hK (Ne.symm hKne)
    set M : ℝ := P * G * H * K
    have hMpos : 0 < M := mul_pos (mul_pos (mul_pos hPpos hGpos) hHpos) hKpos
    set R : ℝ := M ^ ((1 : ℝ) / 3)
    have hRpos : 0 < R := Real.rpow_pos_of_pos hMpos _
    have hR3 : R ^ 3 = M := by
      dsimp only [R]; rw [← Real.rpow_natCast, ← Real.rpow_mul hMpos.le]; norm_num
    have hterm : ∀ a ∈ s, f a / R ≤ (g a / G + h a / H + k a / K) / 3 := fun a ha ↦ by
      set u : ℝ := (g a / G) ^ ((1 : ℝ) / 3)
      set v : ℝ := (h a / H) ^ ((1 : ℝ) / 3)
      set w : ℝ := (k a / K) ^ ((1 : ℝ) / 3)
      have hu : 0 ≤ u := Real.rpow_nonneg (div_nonneg (hg a ha) hGpos.le) _
      have hv : 0 ≤ v := Real.rpow_nonneg (div_nonneg (hh a ha) hHpos.le) _
      have hw : 0 ≤ w := Real.rpow_nonneg (div_nonneg (hk a ha) hKpos.le) _
      have hu3 : u ^ 3 = g a / G := by
        dsimp only [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg (hg a ha) hGpos.le)]; norm_num
      have hv3 : v ^ 3 = h a / H := by
        dsimp only [v]; rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg (hh a ha) hHpos.le)]; norm_num
      have hw3 : w ^ 3 = k a / K := by
        dsimp only [w]; rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg (hk a ha) hKpos.le)]; norm_num
      have hcube_le : (f a / R) ^ 3 ≤ (u * v * w) ^ 3 := by
        rw [div_pow, hR3, mul_pow, mul_pow, hu3, hv3, hw3]
        have heq : g a / G * (h a / H) * (k a / K) = (P * (g a * h a * k a)) / M := by
          dsimp only [M]; field_simp [hPpos.ne', hGpos.ne', hHpos.ne', hKpos.ne']
        rw [heq]; exact div_le_div_of_nonneg_right (hpt a ha) hMpos.le
      have hle_uvw : f a / R ≤ u * v * w := by
        by_contra hgt
        have hpow_lt : (u * v * w) ^ 3 < (f a / R) ^ 3 :=
          pow_lt_pow_left₀ (lt_of_not_ge hgt) (mul_nonneg (mul_nonneg hu hv) hw) (by decide)
        linarith
      have hamgm := amgm_three_real_ccwk hu hv hw
      rw [hu3, hv3, hw3] at hamgm; linarith
    have hsum_le : (∑ a ∈ s, f a) / R ≤ 1 := by
      rw [Finset.sum_div]
      calc (∑ a ∈ s, f a / R)
          ≤ ∑ a ∈ s, (g a / G + h a / H + k a / K) / 3 := Finset.sum_le_sum hterm
        _ = ((∑ a ∈ s, g a) / G + (∑ a ∈ s, h a) / H + (∑ a ∈ s, k a) / K) / 3 := by
              rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib,
                Finset.sum_div, Finset.sum_div, Finset.sum_div]
        _ = 1 := by
              change (G / G + H / H + K / K) / 3 = 1
              rw [div_self hGpos.ne', div_self hHpos.ne', div_self hKpos.ne']; norm_num
    calc (∑ a ∈ s, f a) ^ 3
        ≤ R ^ 3 := pow_le_pow_left₀ (Finset.sum_nonneg hf) ((div_le_one hRpos).mp hsum_le) 3
      _ = M := hR3

private lemma card_sq_le_prod_3d_ccwk (S : Finset (Fin 3 → ℤ)) :
    ((S.card : ℝ) ^ 2) ≤
      ((S.image fun x ↦ (x 1, x 2)).card : ℝ) *
      ((S.image fun x ↦ (x 0, x 2)).card : ℝ) *
      ((S.image fun x ↦ (x 0, x 1)).card : ℝ) := by
  let A : Finset ℤ := S.image fun x ↦ x 0
  let slice : ℤ → Finset (Fin 3 → ℤ) := fun a ↦ S.filter fun x ↦ x 0 = a
  have hpart : S.card = ∑ a ∈ A, (slice a).card :=
    Finset.card_eq_sum_card_fiberwise (f := fun x : Fin 3 → ℤ ↦ x 0)
      (fun x hx ↦ Finset.mem_image_of_mem _ hx)
  set P₀ : ℝ := ((S.image fun x ↦ (x 1, x 2)).card : ℝ)
  let b : ℤ → ℝ := fun a ↦ (((slice a).image fun x ↦ x 1).card : ℝ)
  let c : ℤ → ℝ := fun a ↦ (((slice a).image fun x ↦ x 2).card : ℝ)
  have hslice_le : ∀ a ∈ A, ((slice a).card : ℝ) ≤
      Real.sqrt P₀ * (Real.sqrt (b a) * Real.sqrt (c a)) := fun a _ ↦ by
    have hinj0 : Set.InjOn (fun x : Fin 3 → ℤ ↦ (x 1, x 2)) (slice a : Set (Fin 3 → ℤ)) := by
      intro x hx y hy hxy
      funext k; fin_cases k
      · exact (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
      · exact congrArg Prod.fst hxy
      · exact congrArg Prod.snd hxy
    have hcard_eq : (slice a).card = ((slice a).image fun x ↦ (x 1, x 2)).card :=
      (Finset.card_image_of_injOn hinj0).symm
    have hle_P0 : ((slice a).card : ℝ) ≤ P₀ := by
      rw [hcard_eq]; dsimp only [P₀]
      exact_mod_cast Finset.card_le_card (Finset.image_subset_image (Finset.filter_subset _ _))
    have hle_bc : ((slice a).card : ℝ) ≤ b a * c a := by
      have h2d := card_le_mul_proj_2d_ccwk ((slice a).image fun x ↦ (x 1, x 2))
      have hf1 : (((slice a).image fun x ↦ (x 1, x 2)).image Prod.fst) = (slice a).image fun x ↦ x 1 := by
        rw [Finset.image_image]; rfl
      have hf2 : (((slice a).image fun x ↦ (x 1, x 2)).image Prod.snd) = (slice a).image fun x ↦ x 2 := by
        rw [Finset.image_image]; rfl
      rw [← hcard_eq, hf1, hf2] at h2d; dsimp only [b, c]; exact_mod_cast h2d
    have hsq : ((slice a).card : ℝ) ^ 2 ≤ P₀ * (b a * c a) := by
      rw [sq]; exact mul_le_mul hle_P0 hle_bc (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hrhs_sq : (Real.sqrt P₀ * (Real.sqrt (b a) * Real.sqrt (c a))) ^ 2 = P₀ * (b a * c a) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _),
        Real.sq_sqrt (Nat.cast_nonneg _)]
    have hsq' : ((slice a).card : ℝ) ^ 2 ≤
        (Real.sqrt P₀ * (Real.sqrt (b a) * Real.sqrt (c a))) ^ 2 := hrhs_sq.symm ▸ hsq
    nlinarith [Nat.cast_nonneg (α := ℝ) (slice a).card,
      mul_nonneg (Real.sqrt_nonneg P₀) (mul_nonneg (Real.sqrt_nonneg (b a)) (Real.sqrt_nonneg (c a)))]
  have hsum_le : (S.card : ℝ) ≤ Real.sqrt P₀ * ∑ a ∈ A, Real.sqrt (b a) * Real.sqrt (c a) := by
    rw [hpart, Nat.cast_sum, Finset.mul_sum]; exact Finset.sum_le_sum hslice_le
  have hcs : (∑ a ∈ A, Real.sqrt (b a) * Real.sqrt (c a)) ^ 2 ≤ (∑ a ∈ A, b a) * (∑ a ∈ A, c a) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq A (fun a ↦ Real.sqrt (b a)) (fun a ↦ Real.sqrt (c a))
    have hb_eq : (∑ a ∈ A, Real.sqrt (b a) ^ 2) = ∑ a ∈ A, b a :=
      Finset.sum_congr rfl fun _ _ ↦ Real.sq_sqrt (Nat.cast_nonneg _)
    have hc_eq : (∑ a ∈ A, Real.sqrt (c a) ^ 2) = ∑ a ∈ A, c a :=
      Finset.sum_congr rfl fun _ _ ↦ Real.sq_sqrt (Nat.cast_nonneg _)
    rwa [hb_eq, hc_eq] at h
  have hsum_b : (∑ a ∈ A, b a) ≤ ((S.image fun x ↦ (x 0, x 1)).card : ℝ) := by
    have hpart1 : (S.image fun x ↦ (x 0, x 1)).card =
        ∑ a ∈ A, ((S.image fun x ↦ (x 0, x 1)).filter fun p ↦ p.1 = a).card :=
      Finset.card_eq_sum_card_fiberwise fun p hp ↦ by
        rcases Finset.mem_image.mp hp with ⟨x, hx, rfl⟩; exact Finset.mem_image_of_mem _ hx
    rw [hpart1, Nat.cast_sum]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    have hinj : Set.InjOn (fun y : ℤ ↦ (a, y)) (((slice a).image fun x ↦ x 1) : Set ℤ) :=
      fun _ _ _ _ h ↦ congrArg Prod.snd h
    dsimp only [b]
    exact_mod_cast (by
      rw [← Finset.card_image_of_injOn hinj]
      refine Finset.card_le_card fun p hp ↦ ?_
      rcases Finset.mem_image.mp hp with ⟨y, hy, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      rcases Finset.mem_filter.mp hx with ⟨hxS, hx0⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨x, hxS, by rw [hx0]⟩, rfl⟩)
  have hsum_c : (∑ a ∈ A, c a) ≤ ((S.image fun x ↦ (x 0, x 2)).card : ℝ) := by
    have hpart2 : (S.image fun x ↦ (x 0, x 2)).card =
        ∑ a ∈ A, ((S.image fun x ↦ (x 0, x 2)).filter fun p ↦ p.1 = a).card :=
      Finset.card_eq_sum_card_fiberwise fun p hp ↦ by
        rcases Finset.mem_image.mp hp with ⟨x, hx, rfl⟩; exact Finset.mem_image_of_mem _ hx
    rw [hpart2, Nat.cast_sum]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    have hinj : Set.InjOn (fun y : ℤ ↦ (a, y)) (((slice a).image fun x ↦ x 2) : Set ℤ) :=
      fun _ _ _ _ h ↦ congrArg Prod.snd h
    dsimp only [c]
    exact_mod_cast (by
      rw [← Finset.card_image_of_injOn hinj]
      refine Finset.card_le_card fun p hp ↦ ?_
      rcases Finset.mem_image.mp hp with ⟨y, hy, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      rcases Finset.mem_filter.mp hx with ⟨hxS, hx0⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨x, hxS, by rw [hx0]⟩, rfl⟩)
  have hsq_sum : (S.card : ℝ) ^ 2 ≤ P₀ * (∑ a ∈ A, Real.sqrt (b a) * Real.sqrt (c a)) ^ 2 := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg _) hsum_le 2
    rwa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at h
  have hbc_prod : (∑ a ∈ A, b a) * (∑ a ∈ A, c a) ≤
      ((S.image fun x ↦ (x 0, x 2)).card : ℝ) * ((S.image fun x ↦ (x 0, x 1)).card : ℝ) := by
    rw [mul_comm ((S.image fun x ↦ (x 0, x 2)).card : ℝ)]
    exact mul_le_mul hsum_b hsum_c (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (Nat.cast_nonneg _)
  calc (S.card : ℝ) ^ 2
      ≤ P₀ * (∑ a ∈ A, Real.sqrt (b a) * Real.sqrt (c a)) ^ 2 := hsq_sum
    _ ≤ P₀ * ((∑ a ∈ A, b a) * (∑ a ∈ A, c a)) := mul_le_mul_of_nonneg_left hcs (Nat.cast_nonneg _)
    _ ≤ P₀ * (((S.image fun x ↦ (x 0, x 2)).card : ℝ) * ((S.image fun x ↦ (x 0, x 1)).card : ℝ)) :=
          mul_le_mul_of_nonneg_left hbc_prod (Nat.cast_nonneg _)
    _ = P₀ * ((S.image fun x ↦ (x 0, x 2)).card : ℝ) * ((S.image fun x ↦ (x 0, x 1)).card : ℝ) := by ring

/-- **`CCWK2c` (`loomisWhitney4D_card_cube_le_prod`):**
    Exact 4D Loomis–Whitney projection inequality on `Finset (Fin 4 → ℤ)`:
    `(|V| : ℝ) ^ 3 ≤ ∏ μ : Fin 4, (|V.image (axisProj4D μ)| : ℝ)`. -/
theorem loomisWhitney4D_card_cube_le_prod (V : Finset (Fin 4 → ℤ)) :
    ((V.card : ℝ) ^ 3) ≤ ∏ μ : Fin 4, ((V.image (axisProj4D μ)).card : ℝ) := by
  let A : Finset ℤ := V.image fun x ↦ x 0
  let slice : ℤ → Finset (Fin 4 → ℤ) := fun a ↦ V.filter fun x ↦ x 0 = a
  let S : ℤ → Finset (Fin 3 → ℤ) := fun a ↦ (slice a).image (axisProj4D 0)
  have hpart : V.card = ∑ a ∈ A, (slice a).card :=
    Finset.card_eq_sum_card_fiberwise (f := fun x : Fin 4 → ℤ ↦ x 0)
      (fun x hx ↦ Finset.mem_image_of_mem _ hx)
  set P₀ : ℝ := ((V.image (axisProj4D 0)).card : ℝ)
  let g₁ : ℤ → ℝ := fun a ↦ (((S a).image fun y ↦ (y 1, y 2)).card : ℝ)
  let g₂ : ℤ → ℝ := fun a ↦ (((S a).image fun y ↦ (y 0, y 2)).card : ℝ)
  let g₃ : ℤ → ℝ := fun a ↦ (((S a).image fun y ↦ (y 0, y 1)).card : ℝ)
  have hpt : ∀ a ∈ A, ((slice a).card : ℝ) ^ 3 ≤ P₀ * (g₁ a * g₂ a * g₃ a) := fun a _ ↦ by
    have hinj0 : Set.InjOn (axisProj4D 0) (slice a : Set (Fin 4 → ℤ)) := by
      intro x hx y hy hxy
      funext μ; fin_cases μ
      · exact (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
      · exact congrFun hxy 0
      · exact congrFun hxy 1
      · exact congrFun hxy 2
    have hcard_eq : (slice a).card = (S a).card := (Finset.card_image_of_injOn hinj0).symm
    have hle_P0 : ((slice a).card : ℝ) ≤ P₀ := by
      rw [hcard_eq]; dsimp only [P₀, S]
      exact_mod_cast Finset.card_le_card (Finset.image_subset_image (Finset.filter_subset _ _))
    have h3d := card_sq_le_prod_3d_ccwk (S a)
    rw [← hcard_eq] at h3d
    have hcube : ((slice a).card : ℝ) ^ 3 = ((slice a).card : ℝ) * ((slice a).card : ℝ) ^ 2 := by ring
    rw [hcube]; exact mul_le_mul hle_P0 h3d (sq_nonneg _) (Nat.cast_nonneg _)
  have hholder := sum_cube_le_prod3_amgm_ccwk A (fun a ↦ ((slice a).card : ℝ)) g₁ g₂ g₃ P₀
    (Nat.cast_nonneg _) (fun _ _ ↦ Nat.cast_nonneg _) (fun _ _ ↦ Nat.cast_nonneg _)
    (fun _ _ ↦ Nat.cast_nonneg _) (fun _ _ ↦ Nat.cast_nonneg _) hpt
  have hsum_g1 : (∑ a ∈ A, g₁ a) ≤ ((V.image (axisProj4D 1)).card : ℝ) := by
    have hpart1 : (V.image (axisProj4D 1)).card =
        ∑ a ∈ A, ((V.image (axisProj4D 1)).filter fun z ↦ z 0 = a).card :=
      Finset.card_eq_sum_card_fiberwise fun z hz ↦ by
        rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩; exact Finset.mem_image_of_mem _ hx
    rw [hpart1, Nat.cast_sum]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    let emb : ℤ × ℤ → (Fin 3 → ℤ) := fun p ↦ ![a, p.1, p.2]
    have hinj : Set.InjOn emb (((S a).image fun y ↦ (y 1, y 2)) : Set (ℤ × ℤ)) :=
      fun _ _ _ _ h ↦ Prod.ext (congrFun h 1) (congrFun h 2)
    dsimp only [g₁]
    exact_mod_cast (by
      rw [← Finset.card_image_of_injOn hinj]
      refine Finset.card_le_card fun z hz ↦ ?_
      rcases Finset.mem_image.mp hz with ⟨p, hp, rfl⟩
      rcases Finset.mem_image.mp hp with ⟨y, hy, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      rcases Finset.mem_filter.mp hx with ⟨hxV, hx0⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨x, hxV, ?_⟩, rfl⟩
      funext k; fin_cases k <;> first | exact hx0 | rfl)
  have hsum_g2 : (∑ a ∈ A, g₂ a) ≤ ((V.image (axisProj4D 2)).card : ℝ) := by
    have hpart2 : (V.image (axisProj4D 2)).card =
        ∑ a ∈ A, ((V.image (axisProj4D 2)).filter fun z ↦ z 0 = a).card :=
      Finset.card_eq_sum_card_fiberwise fun z hz ↦ by
        rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩; exact Finset.mem_image_of_mem _ hx
    rw [hpart2, Nat.cast_sum]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    let emb : ℤ × ℤ → (Fin 3 → ℤ) := fun p ↦ ![a, p.1, p.2]
    have hinj : Set.InjOn emb (((S a).image fun y ↦ (y 0, y 2)) : Set (ℤ × ℤ)) :=
      fun _ _ _ _ h ↦ Prod.ext (congrFun h 1) (congrFun h 2)
    dsimp only [g₂]
    exact_mod_cast (by
      rw [← Finset.card_image_of_injOn hinj]
      refine Finset.card_le_card fun z hz ↦ ?_
      rcases Finset.mem_image.mp hz with ⟨p, hp, rfl⟩
      rcases Finset.mem_image.mp hp with ⟨y, hy, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      rcases Finset.mem_filter.mp hx with ⟨hxV, hx0⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨x, hxV, ?_⟩, rfl⟩
      funext k; fin_cases k <;> first | exact hx0 | rfl)
  have hsum_g3 : (∑ a ∈ A, g₃ a) ≤ ((V.image (axisProj4D 3)).card : ℝ) := by
    have hpart3 : (V.image (axisProj4D 3)).card =
        ∑ a ∈ A, ((V.image (axisProj4D 3)).filter fun z ↦ z 0 = a).card :=
      Finset.card_eq_sum_card_fiberwise fun z hz ↦ by
        rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩; exact Finset.mem_image_of_mem _ hx
    rw [hpart3, Nat.cast_sum]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    let emb : ℤ × ℤ → (Fin 3 → ℤ) := fun p ↦ ![a, p.1, p.2]
    have hinj : Set.InjOn emb (((S a).image fun y ↦ (y 0, y 1)) : Set (ℤ × ℤ)) :=
      fun _ _ _ _ h ↦ Prod.ext (congrFun h 1) (congrFun h 2)
    dsimp only [g₃]
    exact_mod_cast (by
      rw [← Finset.card_image_of_injOn hinj]
      refine Finset.card_le_card fun z hz ↦ ?_
      rcases Finset.mem_image.mp hz with ⟨p, hp, rfl⟩
      rcases Finset.mem_image.mp hp with ⟨y, hy, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      rcases Finset.mem_filter.mp hx with ⟨hxV, hx0⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨x, hxV, ?_⟩, rfl⟩
      funext k; fin_cases k <;> first | exact hx0 | rfl)
  rw [hpart, Nat.cast_sum, Fin.prod_univ_four]
  have hnn2 : 0 ≤ ∑ a ∈ A, g₂ a := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hnn3 : 0 ≤ ∑ a ∈ A, g₃ a := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hmul1 : P₀ * (∑ a ∈ A, g₁ a) ≤ P₀ * ((V.image (axisProj4D 1)).card : ℝ) :=
    mul_le_mul_of_nonneg_left hsum_g1 (Nat.cast_nonneg _)
  have hmul2 : P₀ * (∑ a ∈ A, g₁ a) * (∑ a ∈ A, g₂ a) ≤
      P₀ * ((V.image (axisProj4D 1)).card : ℝ) * ((V.image (axisProj4D 2)).card : ℝ) :=
    mul_le_mul hmul1 hsum_g2 hnn2 (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hmul3 : P₀ * (∑ a ∈ A, g₁ a) * (∑ a ∈ A, g₂ a) * (∑ a ∈ A, g₃ a) ≤
      P₀ * ((V.image (axisProj4D 1)).card : ℝ) * ((V.image (axisProj4D 2)).card : ℝ) *
        ((V.image (axisProj4D 3)).card : ℝ) :=
    mul_le_mul hmul2 hsum_g3 hnn3
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
  exact hholder.trans hmul3

/-- **`CCWK2d` (`lemmaLW4_lattice4D_edge_bound`):**
    Exact 4D Loomis–Whitney edge bound (`Lemma LW4`): `256 |V|³ ≤ (4 |V| - |E(V)|)⁴` and
    `|E(V)| ≤ 4 |V| - 4 |V|^(3/4)`. -/
theorem lemmaLW4_lattice4D_edge_bound (V : Finset (Fin 4 → ℤ)) :
    256 * (V.card : ℝ) ^ 3 ≤ (4 * (V.card : ℝ) - (lat4DEdgeCount V : ℝ)) ^ 4 ∧
    (lat4DEdgeCount V : ℝ) ≤ 4 * (V.card : ℝ) - 4 * (V.card : ℝ) ^ ((3 : ℝ) / 4) := by
  have hdir : ∀ μ : Fin 4,
      (V.filter fun x ↦ Function.update x μ (x μ + 1) ∈ V).card +
        (V.image (axisProj4D μ)).card ≤ V.card := fun μ ↦ by
    let Eμ := V.filter fun x ↦ Function.update x μ (x μ + 1) ∈ V
    let Bμ := V.filter fun x ↦ Function.update x μ (x μ + 1) ∉ V
    have hdisj : Disjoint Eμ Bμ := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
    have hunion : Eμ ∪ Bμ = V := by ext z; simp only [Eμ, Bμ, Finset.mem_union, Finset.mem_filter]; tauto
    have hsplit : Eμ.card + Bμ.card = V.card := by rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hsub : V.image (axisProj4D μ) ⊆ Bμ.image (axisProj4D μ) := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      let F := V.filter fun z ↦ axisProj4D μ z = axisProj4D μ x
      obtain ⟨x₀, hx₀F, hx₀_max⟩ := Finset.exists_max_image F (fun z ↦ z μ)
        ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
      rcases Finset.mem_filter.mp hx₀F with ⟨hx₀V, hx₀_proj⟩
      have hx₀B : x₀ ∈ Bμ := Finset.mem_filter.mpr ⟨hx₀V, fun hupd ↦ by
        have hupdF : Function.update x₀ μ (x₀ μ + 1) ∈ F :=
          Finset.mem_filter.mpr ⟨hupd, by
            rw [← hx₀_proj]; funext k; unfold axisProj4D
            exact Function.update_of_ne (Fin.succAbove_ne μ k) _ _⟩
        have hle := hx₀_max _ hupdF; rw [Function.update_self] at hle; omega⟩
      exact Finset.mem_image.mpr ⟨x₀, hx₀B, hx₀_proj⟩
    have hproj_le : (V.image (axisProj4D μ)).card ≤ Bμ.card :=
      (Finset.card_le_card hsub).trans Finset.card_image_le
    dsimp only [Eμ] at hsplit
    omega
  have hsum_dir : lat4DEdgeCount V + ∑ μ : Fin 4, (V.image (axisProj4D μ)).card ≤ 4 * V.card := by
    unfold lat4DEdgeCount; rw [← Finset.sum_add_distrib]
    calc ∑ μ : Fin 4, ((V.filter fun x ↦ Function.update x μ (x μ + 1) ∈ V).card +
            (V.image (axisProj4D μ)).card)
        ≤ ∑ _μ : Fin 4, V.card := Finset.sum_le_sum fun μ _ ↦ hdir μ
      _ = 4 * V.card := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hsum_real : (∑ μ : Fin 4, ((V.image (axisProj4D μ)).card : ℝ)) ≤
      4 * (V.card : ℝ) - (lat4DEdgeCount V : ℝ) := by
    have h : (lat4DEdgeCount V : ℝ) + ∑ μ : Fin 4, ((V.image (axisProj4D μ)).card : ℝ) ≤
        4 * (V.card : ℝ) := by exact_mod_cast hsum_dir
    linarith
  have hrem_nn : 0 ≤ 4 * (V.card : ℝ) - (lat4DEdgeCount V : ℝ) :=
    le_trans (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) hsum_real
  have hlw := loomisWhitney4D_card_cube_le_prod V
  rw [Fin.prod_univ_four] at hlw; rw [Fin.sum_univ_four] at hsum_real
  set p0 : ℝ := ((V.image (axisProj4D 0)).card : ℝ)
  set p1 : ℝ := ((V.image (axisProj4D 1)).card : ℝ)
  set p2 : ℝ := ((V.image (axisProj4D 2)).card : ℝ)
  set p3 : ℝ := ((V.image (axisProj4D 3)).card : ℝ)
  have hamgm4 : 256 * (p0 * p1 * p2 * p3) ≤ (p0 + p1 + p2 + p3) ^ 4 := by
    have h01 : 4 * (p0 * p1) ≤ (p0 + p1) ^ 2 := by nlinarith [sq_nonneg (p0 - p1)]
    have h23 : 4 * (p2 * p3) ≤ (p2 + p3) ^ 2 := by nlinarith [sq_nonneg (p2 - p3)]
    have hmul : 16 * (p0 * p1 * p2 * p3) ≤ ((p0 + p1) * (p2 + p3)) ^ 2 := by
      have h := mul_le_mul h01 h23 (mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _)
        (Nat.cast_nonneg _))) (sq_nonneg _)
      linarith
    have hmid : 4 * ((p0 + p1) * (p2 + p3)) ≤ (p0 + p1 + p2 + p3) ^ 2 := by
      nlinarith [sq_nonneg ((p0 + p1) - (p2 + p3))]
    have hsq := pow_le_pow_left₀ (mul_nonneg (by norm_num)
      (mul_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))) hmid 2
    have hsq1 : (4 * ((p0 + p1) * (p2 + p3))) ^ 2 = 16 * ((p0 + p1) * (p2 + p3)) ^ 2 := by ring
    have hsq2 : ((p0 + p1 + p2 + p3) ^ 2) ^ 2 = (p0 + p1 + p2 + p3) ^ 4 := by ring
    linarith
  have hpoly : 256 * (V.card : ℝ) ^ 3 ≤ (4 * (V.card : ℝ) - (lat4DEdgeCount V : ℝ)) ^ 4 := by
    have hpow := pow_le_pow_left₀
      (add_nonneg (add_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) hsum_real 4
    linarith
  refine ⟨hpoly, ?_⟩
  have h4th_eq : (4 * (V.card : ℝ) ^ ((3 : ℝ) / 4)) ^ 4 = 256 * (V.card : ℝ) ^ 3 := by
    rw [mul_pow, ← Real.rpow_natCast ((V.card : ℝ) ^ ((3 : ℝ) / 4)),
      ← Real.rpow_mul (Nat.cast_nonneg _),
      show ((3 : ℝ) / 4 * ((4 : ℕ) : ℝ)) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hle_rem : 4 * (V.card : ℝ) ^ ((3 : ℝ) / 4) ≤ 4 * (V.card : ℝ) - (lat4DEdgeCount V : ℝ) := by
    by_contra hgt
    have hpow_lt : (4 * (V.card : ℝ) - (lat4DEdgeCount V : ℝ)) ^ 4 <
        (4 * (V.card : ℝ) ^ ((3 : ℝ) / 4)) ^ 4 :=
      pow_lt_pow_left₀ (lt_of_not_ge hgt) hrem_nn (by decide)
    linarith
  linarith

/-- **`CCWK2e` (`contactComponent_ratio_le_6687_div_10000` &
    `contactCycle_total_exponent_2229_div_5000`):**
    Three explicit polynomial duals on `u = v^(1/4)` certifying
    `(n₄ + n₆ - v + 1) + α₆ n₆ ≤ (6687 / 10000) * (n₄ + 2 n₆)` and total contact-graph cycle
    exponent `∑ ((n₄ + n₆ - v + 1) + α₆ n₆) ≤ (2229 / 5000) F + 2229 / 2500 < (2229 / 5000) F + 1`. -/
theorem contactComponent_ratio_le_6687_div_10000
    {v n₄ n₆ α₆ : ℝ}
    (hv : 2 ≤ v) (hn₄ : 0 ≤ n₄) (hn₆ : 0 ≤ n₆) (hα : α₆ ≤ 3 / 4)
    (hE6 : 4 * n₄ + 6 * n₆ ≤ 12 * v + 4)
    (hLW4 : n₄ + n₆ ≤ 4 * v - 4 * v ^ ((3 : ℝ) / 4)) :
    (n₄ + n₆ - v + 1) + α₆ * n₆ ≤ (6687 / 10000 : ℝ) * (n₄ + 2 * n₆) := by
  have hv_pos : 0 < v := by linarith
  set u : ℝ := v ^ ((1 : ℝ) / 4)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hv_pos _
  have hu4 : u ^ 4 = v := by dsimp [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul hv_pos.le]; norm_num
  have hu3 : u ^ 3 = v ^ ((3 : ℝ) / 4) := by dsimp [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul hv_pos.le]; norm_num
  have hu_gt1 : 1 ≤ u := by
    by_contra hlt
    have hpow : u ^ 4 < 1 ^ 4 := pow_lt_pow_left₀ (lt_of_not_ge hlt) hu_pos.le (by decide)
    rw [hu4, one_pow] at hpow; linarith
  have hmain : (3313 / 10000 : ℝ) * n₄ + (4126 / 10000 : ℝ) * n₆ ≤ v - 1 := by
    by_cases hle2 : u ≤ 2
    · have hfac : (6504 : ℝ) * u ^ 4 - 16504 * u ^ 3 + 10000 =
          (u - 1) * (u ^ 2 * (6504 * u - 10000) - 10000 * u - 10000) := by ring
      have hquad : u ^ 2 * (6504 * u - 10000) - 10000 * u - 10000 ≤ 0 := by
        have h2 : u ^ 2 * (6504 * u - 10000) ≤ u ^ 2 * 3008 :=
          mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg u)
        have h3 : u ^ 2 ≤ 2 * u := by nlinarith
        linarith
      have hpoly : (6504 : ℝ) * u ^ 4 - 16504 * u ^ 3 + 10000 ≤ 0 := by
        rw [hfac]; exact mul_nonpos_of_nonneg_of_nonpos (by linarith) hquad
      rw [← hu3, ← hu4] at hLW4; rw [← hu4]; linarith
    · have hgt2 : 2 < u := lt_of_not_ge hle2
      by_cases hle4 : u ≤ 4
      · have hrew : (1626 : ℝ) * u ^ 4 - 6748 * u ^ 3 + 11626 =
            u ^ 3 * (1626 * u - 6748) + 11626 := by ring
        have hpoly : (1626 : ℝ) * u ^ 4 - 6748 * u ^ 3 + 11626 ≤ 0 := by
          rw [hrew]
          by_cases hle3 : u ≤ 3
          · have hu3_ge : (8 : ℝ) ≤ u ^ 3 := by
              have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hgt2.le 3; norm_num at h; exact h
            nlinarith
          · have hgt3 : 3 < u := lt_of_not_ge hle3
            by_cases hle38 : u ≤ 38 / 10
            · have hu3_ge : (27 : ℝ) ≤ u ^ 3 := by
                have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) hgt3.le 3; norm_num at h; exact h
              nlinarith
            · have hu3_ge : (54872 / 1000 : ℝ) ≤ u ^ 3 := by
                have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 38 / 10) (lt_of_not_ge hle38).le 3
                norm_num at h; linarith
              nlinarith
        rw [← hu3, ← hu4] at hLW4; rw [← hu4] at hE6; rw [← hu4]; linarith
      · have hv256 : 256 ≤ v := by
          have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) (lt_of_not_ge hle4).le 4
          rw [hu4] at h; linarith [show (4 : ℝ) ^ 4 = 256 by norm_num]
        linarith
  nlinarith

theorem contactCycle_total_exponent_2229_div_5000 {ι : Type*} (K : Finset ι)
    (v n₄ n₆ : ι → ℝ) {α₆ F : ℝ} (hα : α₆ ≤ 3 / 4)
    (hv : ∀ k ∈ K, 2 ≤ v k) (hn₄ : ∀ k ∈ K, 0 ≤ n₄ k) (hn₆ : ∀ k ∈ K, 0 ≤ n₆ k)
    (hE6 : ∀ k ∈ K, 4 * n₄ k + 6 * n₆ k ≤ 12 * v k + 4)
    (hLW4 : ∀ k ∈ K, n₄ k + n₆ k ≤ 4 * v k - 4 * (v k) ^ ((3 : ℝ) / 4))
    (hE2 : (∑ k ∈ K, (n₄ k + 2 * n₆ k)) ≤ (2 / 3 : ℝ) * F + 4 / 3) :
    (∑ k ∈ K, ((n₄ k + n₆ k - v k + 1) + α₆ * n₆ k)) ≤ (2229 / 5000 : ℝ) * F + 2229 / 2500 ∧
    (∑ k ∈ K, ((n₄ k + n₆ k - v k + 1) + α₆ * n₆ k)) < (2229 / 5000 : ℝ) * F + 1 ∧
    (0 < F → (2229 / 5000 : ℝ) * F + 1 + (271 / 5000 : ℝ) * F = (1 / 2 : ℝ) * F + 1) := by
  have hsum : (∑ k ∈ K, ((n₄ k + n₆ k - v k + 1) + α₆ * n₆ k)) ≤
      (6687 / 10000 : ℝ) * (∑ k ∈ K, (n₄ k + 2 * n₆ k)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k hk ↦
      contactComponent_ratio_le_6687_div_10000 (hv k hk) (hn₄ k hk) (hn₆ k hk) hα
        (hE6 k hk) (hLW4 k hk)
  exact ⟨by nlinarith, by nlinarith, fun _ ↦ by ring⟩

/-- Exact map from standard `SU(2)` Wilson coupling `β_std = 4 / g²` to III's kernel coupling
    `β_III = β_std / 2`. -/
def betaIIIOfStandard (β_std : ℝ) : ℝ := β_std / 2

/-- **`CCWK2f` (`su2_coupling_convention_and_oneLoopSlope_clearance` &
    `all_sun_haar_contact_exponent_weld`):**
    1. Pins `β_III * wilsonPlaq = β_std * ((1/2) * wilsonPlaq)` on `sunFaithfulGaugeCarrier 2`
       with `betaIIIOfStandard (3786 / 10000) = 1893 / 10000` and
       `betaIIIOfStandard (3778 / 10000) = 1889 / 10000`;
    2. Proves that BOTH `1889 / 10000` and `1893 / 10000` strictly clear the `SU(2)` one-loop slope
       `11 / (6 π²) = faithfulOneLoopSlope F` for every faithful `SU(2)` carrier with Killing ratio `4`,
       while `recordThreshold = 73 / 400` lies strictly below it. -/
theorem su2_coupling_convention_and_oneLoopSlope_clearance
    (β_std : ℝ) (g : SUNGroup 2)
    {d : ℕ} (F_su2 : FaithfulGaugeCarrier SU2Group d)
    (hcR : F_su2.c_R = killingRatio su2IsCompactConnectedSimpleLieGroup) :
    betaIIIOfStandard β_std * (sunFaithfulGaugeCarrier 2 (le_refl 2)).wilsonPlaq g =
      β_std * ((1 / 2 : ℝ) * (sunFaithfulGaugeCarrier 2 (le_refl 2)).wilsonPlaq g) ∧
    betaIIIOfStandard (3786 / 10000 : ℝ) = (1893 / 10000 : ℝ) ∧
    betaIIIOfStandard (3778 / 10000 : ℝ) = (1889 / 10000 : ℝ) ∧
    recordThreshold < faithfulOneLoopSlope F_su2 ∧
    faithfulOneLoopSlope F_su2 < 1889 / 10000 ∧
    (1889 / 10000 : ℝ) < 1893 / 10000 := by
  have hc4 : F_su2.c_R = 4 := by
    rw [hcR, Aperanton.CompactSimpleGaugeData4D.killingRatio_su2_eq_kappaFund.1]
  have hpi_lo := Real.pi_gt_d4
  have hpi_pos := Real.pi_pos
  have hslope_eq : faithfulOneLoopSlope F_su2 = 11 / (6 * Real.pi ^ 2) := by
    unfold faithfulOneLoopSlope; rw [hc4]; ring
  have hslope_lt : faithfulOneLoopSlope F_su2 < 1889 / 10000 := by
    rw [hslope_eq, div_lt_iff₀ (by positivity)]
    nlinarith
  refine ⟨by unfold betaIIIOfStandard; ring, by norm_num [betaIIIOfStandard],
    by norm_num [betaIIIOfStandard], recordThreshold_lt_faithfulOneLoopSlope F_su2 hc4.ge,
    hslope_lt, by norm_num⟩

theorem all_sun_haar_contact_exponent_weld
    (n : ℕ) (hn : 2 ≤ n) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    {ι : Type*} (K : Finset ι) (v n₄ n₆ : ι → ℝ)
    {α₆ c_cyc F : ℝ} (hα : α₆ ≤ 3 / 4) (hc_gt : 1 < c_cyc) (hF_pos : 0 < F)
    (hv : ∀ k ∈ K, 2 ≤ v k) (hn₄ : ∀ k ∈ K, 0 ≤ n₄ k) (hn₆ : ∀ k ∈ K, 0 ≤ n₆ k)
    (hE6 : ∀ k ∈ K, 4 * n₄ k + 6 * n₆ k ≤ 12 * v k + 4)
    (hLW4 : ∀ k ∈ K, n₄ k + n₆ k ≤ 4 * v k - 4 * (v k) ^ ((3 : ℝ) / 4))
    (hE2 : (∑ k ∈ K, (n₄ k + 2 * n₆ k)) ≤ (2 / 3 : ℝ) * F + 4 / 3) :
    0 < (sunFaithfulGaugeCarrier n hn).c_R ∧
    (∫ _U : Link4D N → SUNGroup n, (1 : ℝ) ∂(linkHaar4D (SUNGroup n) N)) = 1 ∧
    (∑ k ∈ K, ((n₄ k + n₆ k - v k + 1) + α₆ * n₆ k)) < (2229 / 5000 : ℝ) * F + 1 ∧
    c_cyc ^ ((2229 / 5000 : ℝ) * F + 1) < c_cyc ^ ((1 / 2 : ℝ) * F + 1) := by
  have hhaar1 : (∫ _U : Link4D N → SUNGroup n, (1 : ℝ) ∂(linkHaar4D (SUNGroup n) N)) = 1 := by
    rw [integral_const, probReal_univ, one_smul]
  obtain ⟨_, hlt_exp, _⟩ :=
    contactCycle_total_exponent_2229_div_5000 K v n₄ n₆ hα hv hn₄ hn₆ hE6 hLW4 hE2
  exact ⟨(sunFaithfulGaugeCarrier n hn).hc_R_pos, hhaar1, hlt_exp,
    Real.rpow_lt_rpow_of_exponent_lt hc_gt (by linarith)⟩

end CCWK2PieceDischargingAndLoomisWhitney

/-! ## Section 3 (`CCWK3`). Crossover Anchor Weld, Inverse-Square Knabe `O(ξ)` Exit Compression,
    & Pinned-Box Stiffness Bridge -/

section CCWK3AnchorAndExitWindow

/-- **`CCWK3a` (`su2_anchor_of_krInterdep_window`):**
    Any uniform `α < 1` Kantorovich–Rubinstein `KrInterdep` family on `[0, β_max]` produces,
    for every `β_uv ≤ β_max`, a positive side `N` satisfying root 1283's anchor inequality
    `β_uv ≤ dyadicLastColdSchedule SU2Group su2IsCompactConnectedSimpleLieGroup N 0`. -/
theorem su2_anchor_of_krInterdep_window {β_max β_uv α : ℝ}
    (hβ : 0 ≤ β_max) (hle : β_uv ≤ β_max) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hkr : ∀ (j : ℕ) (t : ℝ), 0 ≤ t → t ≤ β_max →
      let N := cons4 (4 * j + 7 + 1) (spaceSides (4 * j + 7))
      ∃ C : KeptLink N → KeptLink N → ℝ,
        (∀ x y, 0 ≤ C x y) ∧
        KrInterdep (probHaar SU2Group) su2ChordDist
          (decimatedWeight χ t : (KeptLink N → SU2Group) → ℝ) C ∧
        (∀ x, ∑ y, C x y ≤ α) ∧
        RangeOne C (fun x : KeptLink N ↦ lev (2 * j + 3) x.1 / 2)) :
    ∃ N : ℕ, 0 < N ∧
      β_uv ≤ dyadicLastColdSchedule SU2Group su2IsCompactConnectedSimpleLieGroup N 0 :=
  anchor_of_window hβ hle (su2ColdWindowUpTo_of_krInterdep hβ hα0 hα1 hkr)

/-- **`CCWK3b` (`exitWindow_inverseSquareKnabe_and_pinnedTwist_bridge`):**
    Bundles the three quantitative crossover exit-window tools:
    1. Inverse-square `O(ξ)` box-side compression: `n = ⌈91 ξ / √c⌉ + 1` clears
       `heatBath4D_inverseSquare_threshold n` with margin `(81 / 512) (c / ξ²)` whenever
       `γ_box ≥ c / ξ²`;
    2. Sharp `SU(2)` pinned-box spin-character twist bound `1 - Z(π) / Z(0) ≤ 2 κ`;
    3. Free-landing bulk-coexistence jump tolerance across `β_bulk` (where exact-landing hits
       `log 2 > 1 / 80` while free-landing carries depth-4 coldness across `[β_dob, β_uv)`). -/
theorem exitWindow_inverseSquareKnabe_and_pinnedTwist_bridge :
    (∀ {c ξ : ℝ}, 0 < c → 0 < ξ →
      let n : ℕ := Nat.ceil (91 * ξ / Real.sqrt c) + 1
      1 ≤ n ∧
      heatBath4D_inverseSquare_threshold n < (1 / 2 : ℝ) * (c / ξ ^ 2) ∧
      ∀ {γ_box : ℝ}, c / ξ ^ 2 ≤ γ_box →
        (81 / 512 : ℝ) * (c / ξ ^ 2) <
          (81 / 256 : ℝ) * (γ_box - heatBath4D_inverseSquare_threshold n)) ∧
    (∀ (s : Finset ℕ) (c : ℕ → ℝ), (∀ m ∈ s, 0 ≤ c m) →
      (0 < ∑ m ∈ s, c m * ((m : ℝ) + 1)) →
      let Z : ℝ → ℝ := fun θ ↦
        ∑ m ∈ s, c m * (∑ r ∈ Finset.range (m + 1), Real.cos (((m : ℝ) - 2 * (r : ℝ)) * θ))
      1 - Z Real.pi / Z 0 ≤ 2 * (-(deriv (deriv Z) 0 / Z 0))) ∧
    (∀ {β_dob β_bulk β_uv α : ℝ}, 0 < α → β_dob < β_bulk → β_bulk < β_uv →
      let A := twoPhaseCoexistenceDefect β_bulk α
      (∀ N : ℕ, A β_bulk N = Real.log 2 ∧ (1 / 80 : ℝ) < A β_bulk N) ∧
      (∀ {δ_cross : ℝ}, 0 < δ_cross →
        ∀ b : ℝ, β_dob ≤ b → b < β_uv →
          ∃ b' : ℝ, b + δ_cross ≤ b' ∧ b' ≤ b + 2 * δ_cross ∧
            ∃ N' : ℕ, 0 < N' ∧ A b' N' ≤ W9Walk.aW 4)) := by
  refine ⟨heatBath4D_inverseSquare_box_criterion.{0}.2.1, fun s c hc hZ0 ↦ ?_,
    fun hα hdob hbulk ↦ ?_⟩
  · exact (su2_pinnedBox_twist_le_two_kappa s c hc hZ0).2.2.2.2.2.1
  · refine ⟨fun N ↦ twoPhaseCoexistenceDefect_at_bulk_eq_log_two_gt_bar80 _ _ N, ?_⟩
    exact (twoPhaseCoexistence_unboundedCold_coldGainOn_and_refutes_exactLanding hα hdob hbulk).2.2.2.2

end CCWK3AnchorAndExitWindow

/-! ## Section 4 (`CCWK4`). Four-Way Control Separation (`SU(2)` vs `U(1)`, `ℤ₂`, `SO(3)`,
    Massless Gaussian, and `5D SU(2)`) -/

section CCWK4ControlSeparation

/-- **`CCWK4` (`crossover_engine_four_way_control_separation`):**
    Separates 4D `SU(2)` from every standard counterexample family:
    1. 4D `SU(2)` chordal `W₁` polynomial ceiling at `t = 37 / 200` (`< 999 / 1000 < 1`) and
       geodesic `8 / (9 π)` ceiling at `t = 61 / 400` (`< 99 / 100 < 1`);
    2. `U(1)` (`> 2`), `ℤ₂` (`> 3`), and `5D SU(2)` Creutz deconfinement (`> 8 > 1`);
    3. Massless Gaussian Dirichlet gap strictly below `heatBath4D_inverseSquare_threshold n`
       for every `n ≥ 1`;
    4. `SO(3)` even-spin vanishing twist and `SU(N ≥ 5)` positive secondary center-trace well. -/
theorem crossover_engine_four_way_control_separation :
    ((64 / (105 * Real.pi)) * (150 * (37 / 200 : ℝ) ^ 2) < 999 / 1000 ∧
     (8 / (9 * Real.pi)) * (150 * (61 / 400 : ℝ) ^ 2) < 99 / 100) ∧
    (2 < (2 / Real.pi) * (150 * (61 / 400 : ℝ) ^ 2) ∧
     3 < 1 * (150 * (61 / 400 : ℝ) ^ 2) ∧
     8 < 18 * (164 / 100 : ℝ) * (8 / (9 * Real.pi))) ∧
    (∀ {n : ℕ}, 1 ≤ n →
      2 - 2 * Real.cos (Real.pi / (2 * (n : ℝ) + 2)) < heatBath4D_inverseSquare_threshold n) ∧
    ((∀ (s : Finset ℕ) (c : ℕ → ℝ), (∀ m ∈ s, Even m) →
        (∑ m ∈ s, c m * (∑ r ∈ Finset.range (m + 1), Real.cos (((m : ℝ) - 2 * (r : ℝ)) * Real.pi))) =
        ∑ m ∈ s, c m * ((m : ℝ) + 1)) ∧
     (2 : ℝ) * Real.cos (2 * Real.pi / 2) = -2 ∧
     (∀ N : ℕ, 5 ≤ N → 0 < (N : ℝ) * Real.cos (2 * Real.pi / (N : ℝ)))) := by
  have h37 := su2_discrete_krInterdep_at_241_and_chord_w1_ceiling.2
  have h305 := keptLink_w1_polynomial_row_lt_one_at_0305
  have h5d := su2_partition_pos_and_5d_creutz_foil.2
  have hdic := sun_center_trace_sign_dichotomy
  refine ⟨⟨h37.2.1, h305.2.1⟩, ⟨h305.2.2.2.1, h305.2.2.2.2, h5d⟩, fun hn ↦ ?_,
    ⟨pinnedBox_so3_u1_foils_50_7.1, hdic.1, hdic.2.2.2⟩⟩
  obtain ⟨_, hle, hlt⟩ := gaussianDirichlet_inverseSquare_marginality_foil hn
  exact lt_of_le_of_lt hle hlt

end CCWK4ControlSeparation

end

end Aperanton.CrossoverColdWindowKantorovichEngine4D
