/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.QuotientSheetInvariantAndCurvedBridge4D
import Aperanton.EvenBoxPlaquetteChessboard4D
import Aperanton.CarrierSmallBallRate4D

/-!
# Simply-Connected Bridge-I Identity, Unconditional `s_tamed` Chessboard Large-Field Decay, and
Torus-Volume-Free Bridge-II Duhamel Shell Closure
(`Aperanton.QuotientCurvedCollarAndDuhamelClosure4D`)

Serves `DOCS/III-WALL5-QUOTIENT-TWIST-DECOUPLING-AND-MULTICHANNEL-DISCHARGE-4D-PREREGISTRATION.md`,
Section 17 (`QCCD1`–`QCCD4`, staked at `f117b0380d` strictly before code).

## What this file proves

- **`QCCD1a` (`piG_trivial_ker_sheetTamed_and_bridgeI_eq_zero` — zero open hypotheses):**
  Proves that whenever `∀ z : π_G.ker, z = 1` (covering all `10` simply-connected simple Lie group
  families `pi1Order = 1`, including `Spin(4k)` reducible Dirac `F_sc = S⁺ ⊕ S⁻` over chiral
  `L.carrier = S⁺` where `π.ker ≠ ⊥` while `π_G.ker = ⊥`), `sheetWeight F_sc π_G α u = 1` and
  `sheetTamedCoverPlaq F_sc π_G s β α = s ∘ π_G` across all `(β, α)`, so the finite-lattice
  Bridge-I `siteCorr` difference vanishes identically (`0 = 0`) across all
  `(β, α, Z_G, M, a, n, y)`.
- **`QCCD2a` (`quotient_plaq_deficit_le_mul_cover_deficit` — zero open hypotheses):**
  Proves via `exists_ball_subset_exp_lieTangent`, `coverLieEquiv_exp_and_commutator` (`QHBD1a`), and
  `carrierRange_exp_plaq_deficit_quartic_bound` (`CQ4b`) that for every `F_sc`, `L_grp`, and
  continuous surjective finite-kernel `π : G_sc →* carrierRange L_grp`, there exists `0 < C_lip`
  with `(L_grp.repDim : ℝ) - matrixPlaq L_grp (π u) ≤ C_lip * ((d_sc : ℝ) - F_sc.wilsonPlaq u)`
  globally across all `u : G_sc`.
- **`QCCD2b` (`relBoxTamedCondProbLF`, `evenTorus_sheetTamed_relBoxTamedCondProbLF_expect_le` —
  zero open hypotheses):**
  Proves via 4D even-side chessboard reflection positivity (`ymExpect4D_chessboard_plaquette_even`,
  `ymExpect4D_plaquette_le_of_evenBase`, `chess_arith`, `wilsonPartition4D_ge_smallBall`, and
  `faithful_ball_mass_ge F_sc`) across **all** `20` Cartan–quotient simple Lie group families
  (including chiral `Spin(4k)` where `π.ker ≠ ⊥` while `π_G.ker = ⊥`) that on every even-side
  4-torus `cube4 (2 * n_half)`,
  `ymExpect4D G_sc (sheetTamedCoverPlaq F_sc π (matrixPlaq L_grp) β α) β (cube4 (2 * n_half))
    (relBoxTamedCondProbLF F_sc L_grp π δ_sc δ_lift β α (2 * n_half) L z₀)`
  equals the global `s_tamed` indicator expectation of `relBoxGlobalLargeFieldSet` and decays
  exponentially as `(β → +∞, α → +∞)` — directly contrasting `QSIB1a`'s `≥ 1 / 2` `s_pull` floor on
  the exact same `relBoxGlobalLargeFieldSet`!
- **`QCCD3a` (`plaqMinSiteDist`, `plaqDistShell`, `plaqDistShell_card_le_and_duhamelCov_sum_le` —
  zero open hypotheses):**
  Partitions `Plaquette4D (cube4 M)` around `n` insertion sites by `ℓ^∞` distance shells of
  `M`-independent size `≤ 6 * n * (2 * d + 1) ^ 4`, proving `M^4`-free Bridge-II Duhamel covariance
  convergence from `(d + 1) ^ (-6)` shell decay.
- **`QCCD3b` & `QCCD3c` (`goodEvent_relBox_condExpect_mul_le`,
  `goodEvent_duhamelActionCovPair_split_le` — zero open hypotheses):**
  Localizes relative-box collar conditioning (`QCCD3b`) and connected Duhamel action-interpolation
  covariances (`QCCD3c`) onto a measurable small-field / Hanson–Wright good event `G_good` with
  explicit `G_goodᶜ` tail bounds, avoiding the false `Set.univ` uniform collar-decay assumption on
  rough chromomagnetic boundaries.
- **`QCCD4a` (`quotient_layer3A_of_s_tamed_collar_and_shell_plaqCov`):**
  Welds `QCCD1a` + `QCCD2b` + `QCCD3a` + `QSIB4a` into the quarter-box `offDiagShell4D n δ`
  `siteCorr` conclusion of `Layer3AQuotientTransferContract`.

## What this file does not prove

- Note on `QCCD2b` (`relBoxTamedCondProbLF` vs hybrid `relBoxCondProbLF`): pure-`s_tamed`
  `relBoxTamedCondProbLF` (`= relBoxGlobalLargeFieldSet.indicator 1` in `s_tamed` expectation)
  enjoys full 4D chessboard reflection positivity and is proved unconditionally here; the hybrid
  expectation `ymExpect4D ... s_tamed ... (relBoxCondProbLF ...)` (`s_tamed` outside the box,
  `s_pull` inside) breaks reflection positivity across the box boundary unless `W` is restricted to
  its boundary-aligned complement `E_bdryᶜ` (`QSIB2a-2`).
- `quotient_layer3A_of_s_tamed_collar_and_shell_plaqCov` (`QCCD4a`) discharges Bridge I
  unconditionally when `π_G.ker = ⊥` (`QCCD1a`), while taking non-trivial-kernel Bridge-I collar
  decay and `(d + 1) ^ (-6)`-weighted 1-loop-cancelled Bridge-II Duhamel plaquette covariance decay
  (`ε_cov → 0` + `ε_op → 0`) on `(G_sc, F_sc)` as explicit hypotheses.
- `(UNB)` is not proved. The four-dimensional continuum gap is not proved.

## Attribution (W = 0)

4D chessboard reflection-positivity inequalities and `p`-series comparison tests carry `W = 0` as
classical techniques; the `s_tamed` vs `s_pull` two-sided chessboard resolution of `QSIB1a`,
`Spin(4k)` `π_G.ker = ⊥` Bridge-I identity, `M^4`-free Duhamel shell partition, and Lean 4 kernel
proofs are earned here.
-/

set_option autoImplicit false

namespace Aperanton.QuotientCurvedCollarAndDuhamelClosure4D

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.RescaledScheduleGroundedBridge4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.UVOctaveScales4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.FaithfulRescaledCubeField4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MonopoleFreeOpenCylinder4D (Plane4D Cube4D torusD1 torusD2 wilsonProb4D mkSite4D)
open Aperanton.WeakCouplingFloor4D (wilsonPartition4D_ge_smallBall)
open Aperanton.CarrierSmallBallRate4D (carrier_plaquette_floor)
open Aperanton.PlaquetteChessboard4D (chess_arith plaqVal lt01)
open Aperanton.EvenBoxPlaquetteChessboard4D
  (evenOrbitProd evenOrbit_sum_le continuous_evenOrbitProd
    ymExpect4D_chessboard_plaquette_even ymExpect4D_plaquette_le_of_evenBase half_side_pos)
open Aperanton.QuotientCoverAndUVEquiv4D Aperanton.CentralQuotientLocalEquiv4D
open Aperanton.QuotientMonopoleAndTwistDecoupling4D
open Aperanton.QuotientContinuumUniversality4D
open Aperanton.QuotientTwoBridgeCorrelator4D
open Aperanton.QuotientHasenfratzAndBridgeDischarge4D
open Aperanton.QuotientDuhamelAndTwoBridgeDischarge4D
open Aperanton.QuotientSheetInvariantAndCurvedBridge4D

noncomputable section

/-!
## Section 1 (`QCCD1`): Simply-Connected `π_G.ker = ⊥` Exact `s_tamed` & Bridge-I Identity
-/

section SimplyConnectedZeroBridgeI

/-- **`QCCD1a` (`piG_trivial_ker_sheetTamed_and_bridgeI_eq_zero` — zero open hypotheses):**
    Whenever `∀ z : π_G.ker, z = 1` (holding for every simply-connected `G`, including `Spin(4k)`
    where `F_sc = S⁺ ⊕ S⁻` is reducible faithful while `L.carrier = S⁺` is chiral):
    1. `sheetWeight F_sc π_G α u = 1` identically across all `(α, u)`;
    2. `sheetTamedCoverPlaq F_sc π_G s β α = s ∘ π_G` identically across all `(β, α)`;
    3. Under `Measure.map π_G (probHaar G_sc) = probHaar G`, the finite-lattice Bridge-I `siteCorr`
       difference vanishes identically (`0 = 0`) at every `(β, α, Z_G, M, a, n, y)`. -/
theorem piG_trivial_ker_sheetTamed_and_bridgeI_eq_zero
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (π_G : G_sc →* G) (hπG_cont : Continuous π_G)
    (hπG_haar : Measure.map π_G (probHaar G_sc) = probHaar G)
    [Fintype π_G.ker]
    (hker_triv : ∀ z : π_G.ker, z = 1) :
    (∀ (α : ℝ) (u : G_sc), sheetWeight F_sc π_G α u = 1) ∧
    (∀ (s : G → ℝ) (β α : ℝ), sheetTamedCoverPlaq F_sc π_G s β α = s ∘ π_G) ∧
    (∀ (β α Z_G : ℝ) (M : ℕ) [NeZero M] (a : ℝ) (n : ℕ) (y : SpacetimeN n),
      let s_tamed := sheetTamedCoverPlaq F_sc π_G L.carrier.wilsonPlaq β α
      let φ_tamed : Site4D (cube4 M) → (Link4D (cube4 M) → G_sc) → ℝ :=
        aff Z_G (fieldMean s_tamed β (cube4 M) (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
          (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))
      siteCorr L.carrier.wilsonPlaq β (cube4 M) a
          (rescaledCubeField L.carrier Z_G β (cube4 M)) n y =
        siteCorr s_tamed β (cube4 M) a φ_tamed n y) := by
  have hsw1 : ∀ (α : ℝ) (u : G_sc), sheetWeight F_sc π_G α u = 1 := fun α u ↦ by
    unfold sheetWeight
    have huniv : (Finset.univ : Finset π_G.ker) = {1} := by
      ext z
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact hker_triv z
    rw [huniv, Finset.sum_singleton, Subgroup.coe_one, inv_one, one_mul,
      div_self (Real.exp_pos _).ne']
  have hst_eq : ∀ (s : G → ℝ) (β α : ℝ), sheetTamedCoverPlaq F_sc π_G s β α = s ∘ π_G :=
    fun s β α ↦ funext fun u ↦ by
      unfold sheetTamedCoverPlaq
      rw [hsw1 α u, Real.log_one, mul_zero, add_zero]
      rfl
  refine ⟨hsw1, hst_eq, fun β α Z_G M iM a n y ↦ ?_⟩
  have : NeZero M := iM
  intro s_tamed φ_tamed
  have hs_eq : s_tamed = L.carrier.wilsonPlaq ∘ π_G := hst_eq L.carrier.wilsonPlaq β α
  let mapG : (Link4D (cube4 M) → G_sc) → (Link4D (cube4 M) → G) := fun U e ↦ π_G (U e)
  have hmpG : MeasurePreserving mapG
      (linkHaar4D G_sc (cube4 M)) (linkHaar4D G (cube4 M)) := by
    unfold linkHaar4D
    exact MeasureTheory.measurePreserving_pi
      (fun _ : Link4D (cube4 M) ↦ probHaar G_sc)
      (fun _ : Link4D (cube4 M) ↦ probHaar G)
      (fun _ ↦ ⟨hπG_cont.measurable, hπG_haar⟩)
  have hexp_pull : ∀ {Ψ_G : (Link4D (cube4 M) → G) → ℝ}, Continuous Ψ_G →
      ymExpect4D G L.carrier.wilsonPlaq β (cube4 M) Ψ_G =
        ymExpect4D G_sc (L.carrier.wilsonPlaq ∘ π_G) β (cube4 M) (Ψ_G ∘ mapG) := by
    intro Ψ_G hΨ_cont
    have hBG := continuous_wilsonBoltzmann4D G (N := cube4 M) L.carrier.continuous_wilsonPlaq β
    have hboltz : ∀ U, wilsonBoltzmann4D (L.carrier.wilsonPlaq ∘ π_G) β U =
        wilsonBoltzmann4D L.carrier.wilsonPlaq β (mapG U) := fun U ↦ by
      unfold wilsonBoltzmann4D wilsonAction4D
      congr 2; refine Finset.sum_congr rfl fun p _ ↦ ?_
      dsimp only [Function.comp_apply, mapG]
      congr 1; unfold plaquetteHolonomy4D; simp only [map_mul, map_inv]
    have hnum := integral_map hmpG.measurable.aemeasurable
      (f := fun V ↦ wilsonBoltzmann4D L.carrier.wilsonPlaq β V * Ψ_G V)
      (by rw [hmpG.map_eq]; exact (hBG.mul hΨ_cont).aestronglyMeasurable)
    rw [hmpG.map_eq] at hnum
    have hden := integral_map hmpG.measurable.aemeasurable
      (f := wilsonBoltzmann4D L.carrier.wilsonPlaq β)
      (by rw [hmpG.map_eq]; exact hBG.aestronglyMeasurable)
    rw [hmpG.map_eq] at hden
    unfold ymExpect4D wilsonPartition4D
    rw [hnum, hden]
    congr 1
    · exact integral_congr_ae (Eventually.of_forall fun U ↦ by
        dsimp only [Function.comp_apply]; rw [hboltz U])
    · exact integral_congr_ae (Eventually.of_forall fun U ↦ (hboltz U).symm)
  have hcell_pull : ∀ (z : Site4D (cube4 M)) (U : Link4D (cube4 M) → G_sc),
      plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G) z U =
        plaqCubeCellField L.carrier.wilsonPlaq z (mapG U) := fun z U ↦ by
    unfold plaqCubeCellField
    congr 1
    · refine Finset.sum_congr rfl fun pq _ ↦ ?_
      dsimp only [Function.comp_apply, mapG]
      congr 1; unfold plaquetteHolonomy4D; simp only [map_mul, map_inv]
    · simp only [Function.comp_apply, map_one]
  have hcell_cont : ∀ z : Site4D (cube4 M),
      Continuous (plaqCubeCellField L.carrier.wilsonPlaq z) :=
    fun z ↦ continuous_plaqCubeCellField L.carrier.continuous_wilsonPlaq z
  have hmean_eq : fieldMean L.carrier.wilsonPlaq β (cube4 M)
        (plaqCubeCellField L.carrier.wilsonPlaq) =
      fieldMean s_tamed β (cube4 M)
        (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)) := by
    unfold fieldMean
    rw [hs_eq, hexp_pull (hcell_cont 0)]
    congr 1; funext U; exact (hcell_pull 0 U).symm
  have hφ_pull : ∀ (z : Site4D (cube4 M)) (U : Link4D (cube4 M) → G_sc),
      φ_tamed z U = rescaledCubeField L.carrier Z_G β (cube4 M) z (mapG U) := fun z U ↦ by
    dsimp only [φ_tamed]
    unfold rescaledCubeField aff
    rw [← hmean_eq, hcell_pull z U]
  let Ψ_G : (Link4D (cube4 M) → G) → ℝ :=
    fun V ↦ ∏ i : Fin n,
      rescaledCubeField L.carrier Z_G β (cube4 M) (idxSite (cube4 M) (cellIdx a n y i)) V
  have hΨG_cont : Continuous Ψ_G := by
    dsimp only [Ψ_G]
    exact continuous_finsetProd _ fun i _ ↦
      continuous_const.mul ((hcell_cont _).sub continuous_const)
  unfold siteCorr siteCorrSites
  rw [hs_eq, hexp_pull hΨG_cont]
  congr 1; funext U
  dsimp only [Ψ_G, Function.comp_apply]
  refine Finset.prod_congr rfl fun i _ ↦ (hφ_pull _ U).symm

end SimplyConnectedZeroBridgeI

/-!
## Section 2 (`QCCD2`): Global Plaquette-Deficit Lipschitz Bound & Unconditional Even-Torus
`s_tamed` Chessboard Suppression of `relBoxTamedCondProbLF`
-/

section ChessboardSheetTamedSuppression

/-- **`QCCD2a` (`quotient_plaq_deficit_le_mul_cover_deficit` — zero open hypotheses):**
    For any `F_sc : FaithfulGaugeCarrier G_sc d_sc`, `L_grp : IsCompactConnectedSimpleLieGroup G`,
    and continuous surjective finite-kernel `π : G_sc →* carrierRange L_grp`, there exists
    `0 < C_lip` such that for **every** `u : G_sc`,
    `(L_grp.repDim : ℝ) - matrixPlaq L_grp (π u) ≤ C_lip * ((d_sc : ℝ) - F_sc.wilsonPlaq u)`. -/
theorem quotient_plaq_deficit_le_mul_cover_deficit
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc] [CompactSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L_grp : IsCompactConnectedSimpleLieGroup G)
    (π : G_sc →* carrierRange L_grp) (hπ_cont : Continuous π)
    (hπ_surj : Function.Surjective π) (hker_fin : (π.ker : Set G_sc).Finite) :
    ∃ C_lip : ℝ, 0 < C_lip ∧
      ∀ u : G_sc,
        (L_grp.repDim : ℝ) - matrixPlaq L_grp (π u) ≤
          C_lip * ((d_sc : ℝ) - F_sc.wilsonPlaq u) := by
  have hlaws := faithful_wilsonPlaq_laws F_sc
  have hdef_sq := hlaws.2.2.2.2.2.2.1
  let H_F : Subgroup (Matrix.unitaryGroup (Fin d_sc) ℂ) := faithfulCarrierRange F_sc
  have hClosed_F : IsClosed (H_F : Set (Matrix.unitaryGroup (Fin d_sc) ℂ)) :=
    (isCompact_range (continuous_repToUnitaryHom F_sc.rep)).isClosed
  have hlie_eq : F_sc.lieAlg = lieTangent H_F hClosed_F := by
    ext X
    constructor
    · intro hX
      refine ⟨F_sc.hLie_skew X hX, fun t ↦ ?_⟩
      obtain ⟨g, hg⟩ := F_sc.hLie_exp X hX t
      exact ⟨g, Subtype.ext hg⟩
    · rintro ⟨hskew, hexp⟩
      refine F_sc.hLie_maximal X hskew fun t ↦ ?_
      obtain ⟨g, hg⟩ := hexp t
      exact ⟨g, congrArg Subtype.val hg⟩
  obtain ⟨δ₀, hδ₀_pos, hsurj_exp⟩ := exists_ball_subset_exp_lieTangent H_F hClosed_F
  set r₀ : ℝ := min (δ₀ / 2) (1 / 4)
  have hr₀_pos : 0 < r₀ := lt_min (half_pos hδ₀_pos) (by norm_num)
  have hr₀_lt_δ : r₀ < δ₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀_pos)
  have h2r₀_le1 : 2 * r₀ ≤ 1 := by
    have hle : r₀ ≤ 1 / 4 := min_le_right _ _
    linarith
  have hΦ_props := coverLieEquiv_exp_and_commutator F_sc L_grp π hπ_cont hπ_surj hker_fin
  let r_K : ℝ := killingCouplingRatio F_sc L_grp
  have hrK_pos : 0 < r_K := div_pos F_sc.hc_R_pos (killingRatio_pos L_grp)
  let C_near : ℝ :=
    4 * r_K + 8 * ((L_grp.repDim : ℝ) / 24) * Real.exp (Real.sqrt r_K) * r_K ^ 2 + 1
  let C_far : ℝ := (4 * (L_grp.repDim : ℝ)) / (r₀ ^ 2) + 1
  let C_lip : ℝ := max C_near C_far
  have hC_pos : 0 < C_lip := lt_of_lt_of_le (by dsimp only [C_near]; positivity) (le_max_left _ _)
  refine ⟨C_lip, hC_pos, fun u ↦ ?_⟩
  have hsc_nn : 0 ≤ (d_sc : ℝ) - F_sc.wilsonPlaq u := by
    have hd := hdef_sq u
    nlinarith [sq_nonneg (frobNorm (F_sc.rep.ρ u - 1))]
  by_cases hball : frobNorm (F_sc.rep.ρ u - 1) < r₀
  · have hu_mem : repToUnitaryHom F_sc.rep u ∈ H_F := ⟨u, rfl⟩
    have hval_u : ((repToUnitaryHom F_sc.rep u : Matrix.unitaryGroup (Fin d_sc) ℂ) :
        Matrix (Fin d_sc) (Fin d_sc) ℂ) = F_sc.rep.ρ u := rfl
    obtain ⟨P, hP_tan, hP_le, hP_exp⟩ :=
      hsurj_exp (repToUnitaryHom F_sc.rep u) hu_mem (by rw [hval_u]; exact hball.trans hr₀_lt_δ)
    have hP_lie : P ∈ F_sc.lieAlg := hlie_eq.symm ▸ hP_tan
    let X : F_sc.lieAlg := ⟨P, hP_lie⟩
    have hρ_exp : F_sc.rep.ρ u = NormedSpace.exp ((1 : ℝ) • X.1) := by
      rw [one_smul]
      exact congrArg Subtype.val hP_exp
    have hπ_exp : (((π u).1 : Matrix.unitaryGroup (Fin L_grp.repDim) ℂ) :
        Matrix (Fin L_grp.repDim) (Fin L_grp.repDim) ℂ) =
        NormedSpace.exp (coverLieEquiv F_sc L_grp π hπ_cont hπ_surj hker_fin X).1 := by
      have h1 := hΦ_props.1 X u 1 hρ_exp
      simpa only [one_smul] using h1
    let Y := coverLieEquiv F_sc L_grp π hπ_cont hπ_surj hker_fin X
    have hq_rem := carrierRange_exp_plaq_deficit_quartic_bound L_grp Y.2 hπ_exp
    have hY_sq : frobNorm Y.1 ^ 2 = r_K * frobNorm X.1 ^ 2 := by
      have hm := hΦ_props.2.2 X X
      change F_sc.c_R * frobInner X.1 X.1 = killingRatio L_grp * frobInner Y.1 Y.1 at hm
      rw [frobInner_self_eq_frobNorm_sq, frobInner_self_eq_frobNorm_sq] at hm
      dsimp only [r_K, killingCouplingRatio]
      have hk_ne := (killingRatio_pos L_grp).ne'
      field_simp [hk_ne]
      linarith
    have hX_le1 : frobNorm X.1 ≤ 1 := by
      change frobNorm P ≤ 1
      rw [hval_u] at hP_le
      linarith
    have hX_sq_le : frobNorm X.1 ^ 2 ≤ 8 * ((d_sc : ℝ) - F_sc.wilsonPlaq u) := by
      change frobNorm P ^ 2 ≤ _
      rw [hval_u] at hP_le
      have hsq : frobNorm P ^ 2 ≤ (2 * frobNorm (F_sc.rep.ρ u - 1)) ^ 2 :=
        pow_le_pow_left₀ (frobNorm_nonneg _) hP_le 2
      have h2 := hdef_sq u
      nlinarith
    have hY_le_sqrt : frobNorm Y.1 ≤ Real.sqrt r_K := by
      rw [← Real.sqrt_sq (frobNorm_nonneg Y.1), hY_sq]
      refine Real.sqrt_le_sqrt ?_
      have hX2_le1 : frobNorm X.1 ^ 2 ≤ 1 := by nlinarith [frobNorm_nonneg X.1]
      nlinarith
    have hY4_le : frobNorm Y.1 ^ 4 ≤ r_K ^ 2 * frobNorm X.1 ^ 2 := by
      have h4 : frobNorm Y.1 ^ 4 = (frobNorm Y.1 ^ 2) ^ 2 := by ring
      rw [h4, hY_sq]
      have hX4_le : frobNorm X.1 ^ 4 ≤ frobNorm X.1 ^ 2 := by
        have hX2_le1 : frobNorm X.1 ^ 2 ≤ 1 := by nlinarith [frobNorm_nonneg X.1]
        nlinarith [sq_nonneg (frobNorm X.1)]
      calc (r_K * frobNorm X.1 ^ 2) ^ 2
          = r_K ^ 2 * frobNorm X.1 ^ 4 := by ring
        _ ≤ r_K ^ 2 * frobNorm X.1 ^ 2 :=
            mul_le_mul_of_nonneg_left hX4_le (sq_nonneg r_K)
    have hexp_Y : Real.exp (frobNorm Y.1) ≤ Real.exp (Real.sqrt r_K) :=
      Real.exp_le_exp.mpr hY_le_sqrt
    have hdef_G_le : (L_grp.repDim : ℝ) - matrixPlaq L_grp (π u) ≤
        (1 / 2 : ℝ) * (r_K * frobNorm X.1 ^ 2) +
          ((L_grp.repDim : ℝ) / 24) * Real.exp (Real.sqrt r_K) *
            (r_K ^ 2 * frobNorm X.1 ^ 2) := by
      have habs := (le_abs_self _).trans hq_rem
      have hprod_le : ((L_grp.repDim : ℝ) / 24) * Real.exp (frobNorm Y.1) * frobNorm Y.1 ^ 4 ≤
          ((L_grp.repDim : ℝ) / 24) * Real.exp (Real.sqrt r_K) *
            (r_K ^ 2 * frobNorm X.1 ^ 2) := by
        have h1 : ((L_grp.repDim : ℝ) / 24) * Real.exp (frobNorm Y.1) ≤
            ((L_grp.repDim : ℝ) / 24) * Real.exp (Real.sqrt r_K) :=
          mul_le_mul_of_nonneg_left hexp_Y (by positivity)
        exact mul_le_mul h1 hY4_le (by positivity) (by positivity)
      rw [← hY_sq]
      linarith
    calc (L_grp.repDim : ℝ) - matrixPlaq L_grp (π u)
        ≤ ((1 / 2 : ℝ) * r_K +
            ((L_grp.repDim : ℝ) / 24) * Real.exp (Real.sqrt r_K) * r_K ^ 2) *
            frobNorm X.1 ^ 2 := by linarith
      _ ≤ ((1 / 2 : ℝ) * r_K +
            ((L_grp.repDim : ℝ) / 24) * Real.exp (Real.sqrt r_K) * r_K ^ 2) *
            (8 * ((d_sc : ℝ) - F_sc.wilsonPlaq u)) :=
          mul_le_mul_of_nonneg_left hX_sq_le (by positivity)
      _ ≤ C_near * ((d_sc : ℝ) - F_sc.wilsonPlaq u) := by
          dsimp only [C_near]; nlinarith
      _ ≤ C_lip * ((d_sc : ℝ) - F_sc.wilsonPlaq u) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hsc_nn
  · have hge_r₀ : r₀ ≤ frobNorm (F_sc.rep.ρ u - 1) := not_lt.mp hball
    have hsc_ge : r₀ ^ 2 / 2 ≤ (d_sc : ℝ) - F_sc.wilsonPlaq u := by
      have hsq : r₀ ^ 2 ≤ frobNorm (F_sc.rep.ρ u - 1) ^ 2 :=
        pow_le_pow_left₀ hr₀_pos.le hge_r₀ 2
      have h2 := hdef_sq u
      linarith
    have hG_le : (L_grp.repDim : ℝ) - matrixPlaq L_grp (π u) ≤ 2 * (L_grp.repDim : ℝ) := by
      rw [← carrierRangeGaugeCarrier_wilsonPlaq_eq_matrixPlaq]
      have habs := abs_charPlaq_le_dim (carrierRange L_grp) (carrierRangeRep L_grp) (π u)
      have hge : -(L_grp.repDim : ℝ) ≤ (carrierRangeGaugeCarrier L_grp).wilsonPlaq (π u) :=
        neg_le_of_abs_le habs
      linarith
    have hr₀2_pos : 0 < r₀ ^ 2 := sq_pos_of_pos hr₀_pos
    calc (L_grp.repDim : ℝ) - matrixPlaq L_grp (π u)
        ≤ 2 * (L_grp.repDim : ℝ) := hG_le
      _ = ((4 * (L_grp.repDim : ℝ)) / (r₀ ^ 2)) * (r₀ ^ 2 / 2) := by
          field_simp [hr₀2_pos.ne']; ring
      _ ≤ C_far * (r₀ ^ 2 / 2) := by
          dsimp only [C_far]; nlinarith
      _ ≤ C_far * ((d_sc : ℝ) - F_sc.wilsonPlaq u) :=
          mul_le_mul_of_nonneg_left hsc_ge (by dsimp only [C_far]; positivity)
      _ ≤ C_lip * ((d_sc : ℝ) - F_sc.wilsonPlaq u) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hsc_nn

/-- Pure-`s_tamed` relative-box conditional probability of `relBoxLargeFieldSet` on
    `relBoxHaar G_sc M L z₀` (preserving full 4D chessboard reflection positivity). -/
def relBoxTamedCondProbLF
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L_grp : IsCompactConnectedSimpleLieGroup G)
    (π : G_sc →* carrierRange L_grp) [Fintype π.ker]
    (δ_sc δ_lift β α : ℝ)
    (M L : ℕ) [NeZero M] (z₀ : Site4D (cube4 M))
    (W : Link4D (cube4 M) → G_sc) : ℝ :=
  let s_tamed := sheetTamedCoverPlaq F_sc π (matrixPlaq L_grp) β α
  (∫ u_in in relBoxLargeFieldSet F_sc L_grp π δ_sc δ_lift M L z₀ W,
      wilsonBoltzmann4D s_tamed β (patchRelBoxLinks M L z₀ u_in W)
        ∂(relBoxHaar G_sc M L z₀)) /
    relBoxCondPartition G_sc s_tamed β M L z₀ W

private lemma isClosed_relBoxGlobalLargeFieldSet
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L_grp : IsCompactConnectedSimpleLieGroup G)
    (π : G_sc →* carrierRange L_grp) (hπ_cont : Continuous π)
    (δ_sc δ_lift : ℝ) (M L : ℕ) [NeZero M] (z₀ : Site4D (cube4 M)) :
    IsClosed (relBoxGlobalLargeFieldSet F_sc L_grp π δ_sc δ_lift M L z₀) := by
  classical
  have hlaws := faithful_wilsonPlaq_laws F_sc
  have hmat_cont : Continuous (matrixPlaq L_grp ∘ π) := by
    have heq : matrixPlaq L_grp = (carrierRangeGaugeCarrier L_grp).wilsonPlaq :=
      (carrierRangeGaugeCarrier_wilsonPlaq_eq_matrixPlaq L_grp).symm
    rw [heq]
    exact (carrierRangeGaugeCarrier L_grp).continuous_wilsonPlaq.comp hπ_cont
  have hunion : relBoxGlobalLargeFieldSet F_sc L_grp π δ_sc δ_lift M L z₀ =
      (⋃ (c : Cube4D (cube4 M)), ⋃ (i : Fin 6),
        if c ∈ Finset.univ.filter (relBoxCubePred M L z₀) ∧
            ¬ relBoxPlaqPred M L z₀ (cubeFacePlaq c i) then
          {U | δ_sc ≤ (d_sc : ℝ) - F_sc.wilsonPlaq (plaquetteHolonomy4D U (cubeFacePlaq c i))}
        else ∅) ∪
      (⋃ (p : Plaquette4D (cube4 M)),
        if p ∈ Finset.univ.filter (relBoxPlaqPred M L z₀) then
          {U | δ_lift ≤ (L_grp.repDim : ℝ) - matrixPlaq L_grp (π (plaquetteHolonomy4D U p))}
        else ∅) := by
    ext U
    simp only [Set.mem_union, Set.mem_iUnion]
    constructor
    · rintro (⟨c, hc, i, hnp, hdef⟩ | ⟨p, hp, hdef⟩)
      · refine Or.inl ⟨c, i, ?_⟩
        split_ifs with hcond
        · exact hdef
        · exact absurd ⟨hc, hnp⟩ hcond
      · refine Or.inr ⟨p, ?_⟩
        split_ifs
        exact hdef
    · rintro (⟨c, i, hmem⟩ | ⟨p, hmem⟩)
      · split_ifs at hmem with hcond
        · exact Or.inl ⟨c, hcond.1, i, hcond.2, hmem⟩
        · cases hmem
      · split_ifs at hmem with hcond
        · exact Or.inr ⟨p, hcond, hmem⟩
        · cases hmem
  rw [hunion]
  refine IsClosed.union ?_ ?_
  · refine isClosed_iUnion_of_finite fun c ↦ isClosed_iUnion_of_finite fun i ↦ ?_
    split_ifs
    · exact isClosed_le continuous_const (continuous_const.sub
        (hlaws.2.1.comp (continuous_plaquetteHolonomy4D G_sc _)))
    · exact isClosed_empty
  · refine isClosed_iUnion_of_finite fun p ↦ ?_
    split_ifs
    · exact isClosed_le continuous_const (continuous_const.sub
        (hmat_cont.comp (continuous_plaquetteHolonomy4D G_sc p)))
    · exact isClosed_empty

private lemma twoSheet_plaq_diff_qccd
    {G_sc H : Type*} [Group G_sc] [TopologicalSpace G_sc]
    [IsTopologicalGroup G_sc] [CompactSpace G_sc] [Group H]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (π : G_sc →* H) [Fintype π.ker]
    {w : G_sc} (hw : (d_sc : ℝ) - F_sc.wilsonPlaq w ≤ centralKernelPlaqGap F_sc π / 4)
    {z : π.ker} (hz_ne1 : z ≠ 1) :
    F_sc.wilsonPlaq (z.1 * w) - F_sc.wilsonPlaq w ≤ -(centralKernelPlaqGap F_sc π / 2) := by
  classical
  set δ_Z := centralKernelPlaqGap F_sc π
  have hlog_bd := log_sheetWeight_smallField_neg_exp_bound F_sc π
  have hδZ_pos : 0 < δ_Z := hlog_bd.1
  let u := z.1 * w
  by_contra hnot_le
  have hgt : 0 < (F_sc.wilsonPlaq u - F_sc.wilsonPlaq w) + δ_Z / 2 := by
    linarith [not_le.mp hnot_le]
  set Δ : ℝ := F_sc.wilsonPlaq u - F_sc.wilsonPlaq w
  set C_k : ℝ := ((Fintype.card π.ker - 1 : ℕ) : ℝ)
  have hCk_nn : 0 ≤ C_k := Nat.cast_nonneg _
  have h2C_pos : 0 < 2 * C_k + 1 := by positivity
  set L_c : ℝ := Real.log (2 * C_k + 1)
  set α₀ : ℝ := max 0 (max (L_c / (δ_Z / 2)) ((L_c + 1) / (Δ + δ_Z / 2)))
  have hα₀_nn : 0 ≤ α₀ := le_max_left _ _
  have hα₀_1 : L_c / (δ_Z / 2) ≤ α₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hα₀_2 : (L_c + 1) / (Δ + δ_Z / 2) ≤ α₀ := (le_max_right _ _).trans (le_max_right _ _)
  have h1_ne_zinv : (1 : π.ker) ≠ z⁻¹ := fun h1 ↦ hz_ne1 (inv_eq_one.mp h1.symm)
  let E₀ : ℝ := Real.exp (α₀ * F_sc.wilsonPlaq w)
  have hE₀_pos : 0 < E₀ := Real.exp_pos _
  have hpair_le : E₀ * (1 + Real.exp (α₀ * Δ)) ≤
      ∑ z' : π.ker, Real.exp (α₀ * F_sc.wilsonPlaq (z'.1⁻¹ * w)) := by
    let s2 : Finset π.ker := {1, z⁻¹}
    have hs2_le : ∑ z' ∈ s2, Real.exp (α₀ * F_sc.wilsonPlaq (z'.1⁻¹ * w)) ≤
        ∑ z' : π.ker, Real.exp (α₀ * F_sc.wilsonPlaq (z'.1⁻¹ * w)) :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ (Real.exp_pos _).le
    have hs2_eq : ∑ z' ∈ s2, Real.exp (α₀ * F_sc.wilsonPlaq (z'.1⁻¹ * w)) =
        E₀ + Real.exp (α₀ * F_sc.wilsonPlaq u) := by
      dsimp only [s2, E₀, u]
      rw [Finset.sum_pair h1_ne_zinv, Subgroup.coe_one, inv_one, one_mul,
        Subgroup.coe_inv, inv_inv]
    have hmul_eq : E₀ * (1 + Real.exp (α₀ * Δ)) =
        E₀ + Real.exp (α₀ * F_sc.wilsonPlaq u) := by
      dsimp only [E₀, Δ]; rw [mul_add, mul_one, ← Real.exp_add]; congr 2; ring
    linarith
  have hden0_pos : 0 < ∑ z' : π.ker, Real.exp (α₀ * F_sc.wilsonPlaq (z'.1⁻¹ * w)) :=
    lt_of_lt_of_le (mul_pos hE₀_pos (by positivity)) hpair_le
  have hsw0_pos : 0 < sheetWeight F_sc π α₀ w := div_pos hE₀_pos hden0_pos
  have hsw0_le : sheetWeight F_sc π α₀ w ≤ (1 + Real.exp (α₀ * Δ))⁻¹ := by
    have h1 : sheetWeight F_sc π α₀ w ≤ E₀ / (E₀ * (1 + Real.exp (α₀ * Δ))) :=
      div_le_div_of_nonneg_left hE₀_pos.le (mul_pos hE₀_pos (by positivity)) hpair_le
    exact h1.trans_eq (by field_simp [hE₀_pos.ne'])
  have hlog_lo := (hlog_bd.2.1 hα₀_nn w hw).1
  have hlog_hi : Real.log (sheetWeight F_sc π α₀ w) ≤ -Real.log (1 + Real.exp (α₀ * Δ)) :=
    (Real.log_le_log hsw0_pos hsw0_le).trans_eq (Real.log_inv _)
  have hlog_le_t : Real.log (1 + Real.exp (α₀ * Δ)) ≤
      C_k * Real.exp (-(α₀ * (δ_Z / 2))) := by linarith
  set t₀ : ℝ := C_k * Real.exp (-(α₀ * (δ_Z / 2)))
  have hexp_t₀ : 1 + Real.exp (α₀ * Δ) ≤ Real.exp t₀ := by
    have h := Real.exp_le_exp.mpr hlog_le_t
    rwa [Real.exp_log (by positivity)] at h
  have hLc_le : L_c ≤ α₀ * (δ_Z / 2) := (div_le_iff₀ (half_pos hδZ_pos)).mp hα₀_1
  have h2C_le : 2 * C_k + 1 ≤ Real.exp (α₀ * (δ_Z / 2)) :=
    (Real.exp_log h2C_pos).symm.le.trans (Real.exp_le_exp.mpr hLc_le)
  have ht₀_half : t₀ ≤ 1 / 2 := by
    have hm := mul_le_mul_of_nonneg_right h2C_le (Real.exp_pos (-(α₀ * (δ_Z / 2)))).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hm
    have hnonneg_e : 0 ≤ Real.exp (-(α₀ * (δ_Z / 2))) := (Real.exp_pos _).le
    dsimp only [t₀]; linarith
  have hexp_2t : Real.exp t₀ ≤ 1 + 2 * t₀ := by
    have h1mt : 1 - t₀ ≤ Real.exp (-t₀) := by linarith [Real.add_one_le_exp (-t₀)]
    have hm1 := mul_le_mul_of_nonneg_right h1mt (Real.exp_pos t₀).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hm1
    have ht₀_nn : 0 ≤ t₀ := mul_nonneg hCk_nn (Real.exp_pos _).le
    nlinarith
  have hΔ_2t : Real.exp (α₀ * Δ) ≤ 2 * C_k * Real.exp (-(α₀ * (δ_Z / 2))) := by
    dsimp only [t₀] at hexp_t₀ hexp_2t; linarith
  have hsum_2C : Real.exp (α₀ * (Δ + δ_Z / 2)) ≤ 2 * C_k := by
    have hm2 := mul_le_mul_of_nonneg_right hΔ_2t (Real.exp_pos (α₀ * (δ_Z / 2))).le
    have lhs_eq : Real.exp (α₀ * Δ) * Real.exp (α₀ * (δ_Z / 2)) =
        Real.exp (α₀ * (Δ + δ_Z / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    have rhs_eq : 2 * C_k * Real.exp (-(α₀ * (δ_Z / 2))) *
          Real.exp (α₀ * (δ_Z / 2)) = 2 * C_k := by
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    linarith
  have hLc1_le : L_c + 1 ≤ α₀ * (Δ + δ_Z / 2) := (div_le_iff₀ hgt).mp hα₀_2
  have hgt_2C : 2 * C_k + 1 < Real.exp (α₀ * (Δ + δ_Z / 2)) := by
    calc 2 * C_k + 1 = Real.exp L_c := (Real.exp_log h2C_pos).symm
      _ < Real.exp (L_c + 1) := Real.exp_lt_exp.mpr (by linarith)
      _ ≤ Real.exp (α₀ * (Δ + δ_Z / 2)) := Real.exp_le_exp.mpr hLc1_le
  linarith

private lemma ymExpect4D_relBoxTamedCondProbLF_eq_indicator_qccd
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L_grp : IsCompactConnectedSimpleLieGroup G)
    (π : G_sc →* carrierRange L_grp) (hπ_cont : Continuous π)
    (hπ_cent : π.ker ≤ Subgroup.center G_sc) [Fintype π.ker]
    (δ_sc δ_lift β α : ℝ) (M L : ℕ) [NeZero M] (z₀ : Site4D (cube4 M)) :
    let s_tamed := sheetTamedCoverPlaq F_sc π (matrixPlaq L_grp) β α
    ymExpect4D G_sc s_tamed β (cube4 M)
      (relBoxTamedCondProbLF F_sc L_grp π δ_sc δ_lift β α M L z₀) =
      ymExpect4D G_sc s_tamed β (cube4 M)
        ((relBoxGlobalLargeFieldSet F_sc L_grp π δ_sc δ_lift M L z₀).indicator (fun _ ↦ 1)) := by
  intro s_tamed
  classical
  have hmat_cont : Continuous (matrixPlaq L_grp ∘ π) := by
    rw [← carrierRangeGaugeCarrier_wilsonPlaq_eq_matrixPlaq]
    exact (carrierRangeGaugeCarrier L_grp).continuous_wilsonPlaq.comp hπ_cont
  have hs_tamed_cont : Continuous s_tamed :=
    (sheetTamedCoverPlaq_laws F_sc π hπ_cent hmat_cont
      (fun g h ↦ by
        rw [← carrierRangeGaugeCarrier_wilsonPlaq_eq_matrixPlaq]
        exact charPlaq_conj (carrierRange L_grp) (carrierRangeRep L_grp) h g)
      (fun g ↦ by
        rw [← carrierRangeGaugeCarrier_wilsonPlaq_eq_matrixPlaq]
        exact charPlaq_inv (carrierRange L_grp) (carrierRangeRep L_grp) g)).1 β α
  let S_glob := relBoxGlobalLargeFieldSet F_sc L_grp π δ_sc δ_lift M L z₀
  have hS_cl : IsClosed S_glob :=
    isClosed_relBoxGlobalLargeFieldSet F_sc L_grp π hπ_cont δ_sc δ_lift M L z₀
  let P := relBoxLinkPred M L z₀
  let me := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Link4D (cube4 M) ↦ G_sc) P
  let μ_in : Measure (Subtype P → G_sc) := relBoxHaar G_sc M L z₀
  let μ_out : Measure ({e // ¬ P e} → G_sc) := Measure.pi (fun _ ↦ probHaar G_sc)
  have : IsProbabilityMeasure μ_in := by unfold μ_in relBoxHaar; infer_instance
  have : IsProbabilityMeasure μ_out := by unfold μ_out; infer_instance
  have hmp : MeasurePreserving me.symm (μ_in.prod μ_out) (linkHaar4D G_sc (cube4 M)) := by
    have h := MeasureTheory.measurePreserving_piEquivPiSubtypeProd
      (fun _ : Link4D (cube4 M) ↦ probHaar G_sc) P
    simpa only [linkHaar4D, μ_in, relBoxHaar, μ_out, me] using h.symm
  let liftOut : ({e // ¬ P e} → G_sc) → (Link4D (cube4 M) → G_sc) :=
    fun w_out ↦ me.symm (fun _ ↦ 1, w_out)
  have hme_patch : ∀ (u_in : Subtype P → G_sc) (w_out : {e // ¬ P e} → G_sc),
      me.symm (u_in, w_out) = patchRelBoxLinks M L z₀ u_in (liftOut w_out) := by
    intro u_in w_out; funext e
    by_cases he : P e <;>
      simp [me, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd,
        patchRelBoxLinks, liftOut, P, he]
  have hsymm_c : Continuous me.symm :=
    continuous_pi fun e ↦ by
      by_cases he : P e
      · have h1 : (fun p : (Subtype P → G_sc) × ({e // ¬ P e} → G_sc) ↦ me.symm p e) =
            fun p ↦ p.1 ⟨e, he⟩ := funext fun p ↦ by
          simp [me, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, he]
        rw [h1]; exact (continuous_apply (⟨e, he⟩ : Subtype P)).comp continuous_fst
      · have h2 : (fun p : (Subtype P → G_sc) × ({e // ¬ P e} → G_sc) ↦ me.symm p e) =
            fun p ↦ p.2 ⟨e, he⟩ := funext fun p ↦ by
          simp [me, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, he]
        rw [h2]; exact (continuous_apply (⟨e, he⟩ : {e // ¬ P e})).comp continuous_snd
  have hB_c := continuous_wilsonBoltzmann4D G_sc (N := cube4 M) hs_tamed_cont β
  obtain ⟨p_max, _, hp_max⟩ :=
    isCompact_univ.exists_isMaxOn Set.univ_nonempty (hB_c.comp hsymm_c).continuousOn
  set B_max := wilsonBoltzmann4D s_tamed β (me.symm p_max)
  have hden_pos : ∀ W : Link4D (cube4 M) → G_sc,
      0 < relBoxCondPartition G_sc s_tamed β M L z₀ W := fun W ↦ by
    have hp_c : Continuous (fun u_in : Subtype P → G_sc ↦
        wilsonBoltzmann4D s_tamed β (patchRelBoxLinks M L z₀ u_in W)) :=
      hB_c.comp (continuous_pi fun e ↦ by
        unfold patchRelBoxLinks
        by_cases he : relBoxLinkPred M L z₀ e
        · simp only [he, ↓reduceDIte]
          exact continuous_apply (⟨e, he⟩ : Subtype (relBoxLinkPred M L z₀))
        · simp only [he, ↓reduceDIte]; exact continuous_const)
    obtain ⟨u_min, _, hu_min⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hp_c.continuousOn
    obtain ⟨u_top, _, hu_top⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hp_c.continuousOn
    have hint : Integrable
        (fun u_in ↦ wilsonBoltzmann4D s_tamed β (patchRelBoxLinks M L z₀ u_in W)) μ_in :=
      Integrable.of_bound hp_c.aestronglyMeasurable
        (wilsonBoltzmann4D s_tamed β (patchRelBoxLinks M L z₀ u_top W))
        (Eventually.of_forall fun u ↦ by
          have hw_pos : 0 < wilsonBoltzmann4D s_tamed β (patchRelBoxLinks M L z₀ u W) :=
            Real.exp_pos _
          rw [Real.norm_eq_abs, abs_of_pos hw_pos]
          exact hu_top (Set.mem_univ u))
    have hle := integral_mono (integrable_const
      (wilsonBoltzmann4D s_tamed β (patchRelBoxLinks M L z₀ u_min W))) hint
      (fun u ↦ hu_min (Set.mem_univ u))
    rw [integral_const, probReal_univ, one_smul] at hle
    exact lt_of_lt_of_le (Real.exp_pos _) hle
  have hprob_bds : ∀ W,
      0 ≤ relBoxTamedCondProbLF F_sc L_grp π δ_sc δ_lift β α M L z₀ W ∧
        relBoxTamedCondProbLF F_sc L_grp π δ_sc δ_lift β α M L z₀ W ≤ 1 := fun W ↦ by
    have hp_c : Continuous (fun u_in : Subtype P → G_sc ↦
        wilsonBoltzmann4D s_tamed β (patchRelBoxLinks M L z₀ u_in W)) :=
      hB_c.comp (continuous_pi fun e ↦ by
        unfold patchRelBoxLinks
        by_cases he : relBoxLinkPred M L z₀ e
        · simp only [he, ↓reduceDIte]
          exact continuous_apply (⟨e, he⟩ : Subtype (relBoxLinkPred M L z₀))
        · simp only [he, ↓reduceDIte]; exact continuous_const)
    obtain ⟨u_top, _, hu_top⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hp_c.continuousOn
    have hint : Integrable
        (fun u_in ↦ wilsonBoltzmann4D s_tamed β (patchRelBoxLinks M L z₀ u_in W)) μ_in :=
      Integrable.of_bound hp_c.aestronglyMeasurable
        (wilsonBoltzmann4D s_tamed β (patchRelBoxLinks M L z₀ u_top W))
        (Eventually.of_forall fun u ↦ by
          have hw_pos : 0 < wilsonBoltzmann4D s_tamed β (patchRelBoxLinks M L z₀ u W) :=
            Real.exp_pos _
          rw [Real.norm_eq_abs, abs_of_pos hw_pos]
          exact hu_top (Set.mem_univ u))
    unfold relBoxTamedCondProbLF
    refine ⟨div_nonneg (integral_nonneg fun _ ↦ (Real.exp_pos _).le) (hden_pos W).le, ?_⟩
    rw [div_le_one (hden_pos W)]
    exact setIntegral_le_integral hint (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
  have hP_indep : ∀ (u_in : Subtype P → G_sc) (w_out : {e // ¬ P e} → G_sc),
      relBoxTamedCondProbLF F_sc L_grp π δ_sc δ_lift β α M L z₀ (me.symm (u_in, w_out)) =
        relBoxTamedCondProbLF F_sc L_grp π δ_sc δ_lift β α M L z₀ (liftOut w_out) := by
    intro u_in w_out
    have hpt : ∀ v_in : Subtype P → G_sc,
        patchRelBoxLinks M L z₀ v_in (me.symm (u_in, w_out)) =
          patchRelBoxLinks M L z₀ v_in (liftOut w_out) := fun v_in ↦ by
      funext e; unfold patchRelBoxLinks
      by_cases he : relBoxLinkPred M L z₀ e
      · simp only [he, ↓reduceDIte]
      · simp only [he, ↓reduceDIte, hme_patch u_in w_out, patchRelBoxLinks]
    have hset : relBoxLargeFieldSet F_sc L_grp π δ_sc δ_lift M L z₀ (me.symm (u_in, w_out)) =
        relBoxLargeFieldSet F_sc L_grp π δ_sc δ_lift M L z₀ (liftOut w_out) := by
      ext v_in
      have hmem_iff : ∀ W : Link4D (cube4 M) → G_sc,
          v_in ∈ relBoxLargeFieldSet F_sc L_grp π δ_sc δ_lift M L z₀ W ↔
            patchRelBoxLinks M L z₀ v_in W ∈ S_glob := fun _ ↦ Iff.rfl
      rw [hmem_iff, hmem_iff, hpt v_in]
    unfold relBoxTamedCondProbLF relBoxCondPartition
    rw [hset]; simp_rw [hpt]
  let jointInd : (Subtype P → G_sc) × ({e // ¬ P e} → G_sc) → ℝ :=
    fun p ↦ wilsonBoltzmann4D s_tamed β (me.symm p) *
      S_glob.indicator (fun _ ↦ (1 : ℝ)) (me.symm p)
  have hj_sm : StronglyMeasurable jointInd :=
    (hB_c.comp hsymm_c).stronglyMeasurable.mul
      (stronglyMeasurable_const.indicator (hS_cl.preimage hsymm_c).measurableSet)
  have hj_int : Integrable jointInd (μ_in.prod μ_out) :=
    Integrable.of_bound hj_sm.aestronglyMeasurable B_max
      (Eventually.of_forall fun p ↦ by
        dsimp only [jointInd]
        have hw_pos : 0 < wilsonBoltzmann4D s_tamed β (me.symm p) := Real.exp_pos _
        by_cases hp : me.symm p ∈ S_glob
        · simp only [Set.indicator_of_mem hp, mul_one, Real.norm_eq_abs, abs_of_pos hw_pos]
          exact hp_max (Set.mem_univ p)
        · simp only [Set.indicator_of_notMem hp, mul_zero, norm_zero]
          exact hw_pos.le.trans (hp_max (Set.mem_univ p)))
  have hnum_w_sm : StronglyMeasurable (fun w_out ↦ ∫ u_in, jointInd (u_in, w_out) ∂μ_in) :=
    hj_sm.integral_prod_left
  have hden_w_sm : StronglyMeasurable
      (fun w_out ↦ ∫ u_in, wilsonBoltzmann4D s_tamed β (me.symm (u_in, w_out)) ∂μ_in) := by
    have hB_sm : StronglyMeasurable
        (fun p : (Subtype P → G_sc) × ({e // ¬ P e} → G_sc) ↦
          wilsonBoltzmann4D s_tamed β (me.symm p)) :=
      (hB_c.comp hsymm_c).stronglyMeasurable
    exact hB_sm.integral_prod_left
  have hset_eq_slice : ∀ w_out : {e // ¬ P e} → G_sc,
      (∫ u_in, jointInd (u_in, w_out) ∂μ_in) =
        ∫ u_in in relBoxLargeFieldSet F_sc L_grp π δ_sc δ_lift M L z₀ (liftOut w_out),
          wilsonBoltzmann4D s_tamed β (patchRelBoxLinks M L z₀ u_in (liftOut w_out)) ∂μ_in := by
    intro w_out
    have hind : (fun u_in : Subtype P → G_sc ↦ jointInd (u_in, w_out)) =
        Set.indicator (relBoxLargeFieldSet F_sc L_grp π δ_sc δ_lift M L z₀ (liftOut w_out))
          (fun u_in ↦
            wilsonBoltzmann4D s_tamed β (patchRelBoxLinks M L z₀ u_in (liftOut w_out))) := by
      funext u_in; dsimp only [jointInd]; rw [hme_patch u_in w_out]
      by_cases hu : u_in ∈ relBoxLargeFieldSet F_sc L_grp π δ_sc δ_lift M L z₀ (liftOut w_out)
      · have hu' : patchRelBoxLinks M L z₀ u_in (liftOut w_out) ∈ S_glob := hu
        simp only [Set.indicator_of_mem hu', Set.indicator_of_mem hu, mul_one]
      · have hu' : patchRelBoxLinks M L z₀ u_in (liftOut w_out) ∉ S_glob := hu
        simp only [Set.indicator_of_notMem hu', Set.indicator_of_notMem hu, mul_zero]
    rw [hind]
    exact MeasureTheory.integral_indicator
      (hS_cl.preimage (continuous_pi fun e ↦ by
        unfold patchRelBoxLinks
        by_cases he : relBoxLinkPred M L z₀ e
        · simp only [he, ↓reduceDIte]
          exact continuous_apply (⟨e, he⟩ : Subtype (relBoxLinkPred M L z₀))
        · simp only [he, ↓reduceDIte]; exact continuous_const)).measurableSet
  have hP_joint_sm : StronglyMeasurable
      (fun p : (Subtype P → G_sc) × ({e // ¬ P e} → G_sc) ↦
        wilsonBoltzmann4D s_tamed β (me.symm p) *
          relBoxTamedCondProbLF F_sc L_grp π δ_sc δ_lift β α M L z₀ (me.symm p)) := by
    have hquo_sm : StronglyMeasurable
        (fun w_out : {e // ¬ P e} → G_sc ↦
          relBoxTamedCondProbLF F_sc L_grp π δ_sc δ_lift β α M L z₀ (liftOut w_out)) := by
      have heq : (fun w_out : {e // ¬ P e} → G_sc ↦
            relBoxTamedCondProbLF F_sc L_grp π δ_sc δ_lift β α M L z₀ (liftOut w_out)) =
          fun w_out ↦ (∫ u_in, jointInd (u_in, w_out) ∂μ_in) /
            (∫ u_in, wilsonBoltzmann4D s_tamed β (me.symm (u_in, w_out)) ∂μ_in) := by
        funext w_out; rw [hset_eq_slice w_out]
        unfold relBoxTamedCondProbLF relBoxCondPartition
        dsimp only
        congr 1
        refine integral_congr_ae (Eventually.of_forall fun u_in ↦ ?_)
        exact congrArg (wilsonBoltzmann4D s_tamed β) (hme_patch u_in w_out).symm
      rw [heq]; exact hnum_w_sm.div hden_w_sm
    have hcomp_eq : (fun p : (Subtype P → G_sc) × ({e // ¬ P e} → G_sc) ↦
          relBoxTamedCondProbLF F_sc L_grp π δ_sc δ_lift β α M L z₀ (me.symm p)) =
        fun p ↦ relBoxTamedCondProbLF F_sc L_grp π δ_sc δ_lift β α M L z₀ (liftOut p.2) :=
      funext fun ⟨u_in, w_out⟩ ↦ hP_indep u_in w_out
    refine (hB_c.comp hsymm_c).stronglyMeasurable.mul ?_
    rw [hcomp_eq]; exact hquo_sm.comp_measurable measurable_snd
  have hP_joint_int : Integrable
      (fun p : (Subtype P → G_sc) × ({e // ¬ P e} → G_sc) ↦
        wilsonBoltzmann4D s_tamed β (me.symm p) *
          relBoxTamedCondProbLF F_sc L_grp π δ_sc δ_lift β α M L z₀ (me.symm p))
      (μ_in.prod μ_out) :=
    Integrable.of_bound hP_joint_sm.aestronglyMeasurable B_max
      (Eventually.of_forall fun p ↦ by
        have hw_pos : 0 < wilsonBoltzmann4D s_tamed β (me.symm p) := Real.exp_pos _
        have hb := hprob_bds (me.symm p)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos hw_pos, abs_of_nonneg hb.1]
        exact (mul_le_of_le_one_right hw_pos.le hb.2).trans (hp_max (Set.mem_univ p)))
  unfold ymExpect4D
  congr 1
  have h1 := (hmp.integral_comp'
    (g := fun U ↦ wilsonBoltzmann4D s_tamed β U *
      relBoxTamedCondProbLF F_sc L_grp π δ_sc δ_lift β α M L z₀ U)).symm
  have h2 := (hmp.integral_comp'
    (g := fun U ↦ wilsonBoltzmann4D s_tamed β U *
      S_glob.indicator (fun _ ↦ (1 : ℝ)) U)).symm
  rw [h1, h2, integral_prod_symm _ hP_joint_int, integral_prod_symm _ hj_int]
  refine integral_congr_ae (Eventually.of_forall fun w_out ↦ ?_)
  dsimp only
  rw [hset_eq_slice w_out]
  have hpt : ∀ u_in,
      wilsonBoltzmann4D s_tamed β (me.symm (u_in, w_out)) *
          relBoxTamedCondProbLF F_sc L_grp π δ_sc δ_lift β α M L z₀ (me.symm (u_in, w_out)) =
        relBoxTamedCondProbLF F_sc L_grp π δ_sc δ_lift β α M L z₀ (liftOut w_out) *
          wilsonBoltzmann4D s_tamed β (patchRelBoxLinks M L z₀ u_in (liftOut w_out)) :=
    fun u_in ↦ by rw [hP_indep u_in w_out, hme_patch u_in w_out, mul_comm]
  simp_rw [hpt, integral_const_mul]
  unfold relBoxTamedCondProbLF
  exact div_mul_cancel₀ _ (hden_pos (liftOut w_out)).ne'

private lemma sheetTamed_evenTorus_decay_tendsto_zero_qccd
    {G : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L_grp : IsCompactConnectedSimpleLieGroup G)
    {δ_Z C_tamed δ_eff : ℝ} (hδZ_pos : 0 < δ_Z) (hδeff_pos : 0 < δ_eff) (k_dim L : ℕ)
    {β_cross : ℝ} (hβc : 2 * oneLoopBetaSlope4D G L_grp ≤ β_cross)
    {δβ : ℕ → ℝ} (hδ_lo : ∀ m : ℕ, -oneLoopBetaSlope4D G L_grp ≤ δβ m)
    (hδ_zero : Tendsto δβ atTop (𝓝 0))
    (a_lat : ℕ → ℝ) (q : ℕ) :
    Tendsto (fun m : ℕ ↦
      let β_m := twoLoopBetaSchedule G L_grp β_cross δβ m
      let α_m := freeAlphaSchedule δ_Z a_lat q m + (m : ℝ)
      ((24 * (L + 1) ^ 4 : ℕ) : ℝ) * C_tamed *
        β_m ^ (8 * k_dim) *
        (Real.exp (-(β_m * δ_eff)) + Real.exp (-(α_m * (δ_Z / 2)))))
      atTop (𝓝 0) := by
  let β_seq := twoLoopBetaSchedule G L_grp β_cross δβ
  let α_seq := fun m : ℕ ↦ freeAlphaSchedule δ_Z a_lat q m + (m : ℝ)
  have hβ_top : Tendsto β_seq atTop atTop :=
    (twoLoopBetaSchedule_pos_and_tendsto_atTop G L_grp hβc hδ_lo).2.2
  have h1_zero : Tendsto (fun m : ℕ ↦
      (β_seq m) ^ (8 * k_dim) * Real.exp (-(β_seq m * δ_eff))) atTop (𝓝 0) := by
    let f_lin : ℝ → ℝ := fun x ↦ x * δ_eff
    have hp_zero :=
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (8 * k_dim)).comp
        (Tendsto.atTop_mul_const hδeff_pos hβ_top)
    have hscale : Tendsto (fun m : ℕ ↦
        (δ_eff ^ (8 * k_dim))⁻¹ *
          ((f_lin (β_seq m)) ^ (8 * k_dim) * Real.exp (-f_lin (β_seq m))))
        atTop (𝓝 0) := by
      have hm := hp_zero.const_mul (δ_eff ^ (8 * k_dim))⁻¹
      rwa [mul_zero] at hm
    refine hscale.congr' ?_
    filter_upwards [hβ_top.eventually_ge_atTop 1] with m _
    dsimp only [f_lin]
    have hne : δ_eff ^ (8 * k_dim) ≠ 0 := (pow_pos hδeff_pos (8 * k_dim)).ne'
    rw [mul_pow]
    field_simp [hne]
  have h2_zero : Tendsto (fun m : ℕ ↦
      (β_seq m) ^ (8 * k_dim) * Real.exp (-(α_seq m * (δ_Z / 2)))) atTop (𝓝 0) := by
    set c₁ : ℝ := oneLoopBetaSlope4D G L_grp
    have hc1_pos : 0 < c₁ := (oneLoopSlope_and_dyadicStep_pos G L_grp).1
    have hlg2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hβc_pos : 0 < β_cross := by linarith
    have hδ_le1 : ∀ᶠ m : ℕ in atTop, δβ m ≤ 1 :=
      hδ_zero.eventually (Iic_mem_nhds one_pos)
    let C_lin : ℝ := 2 * β_cross + 2 * (c₁ * Real.log 2) + 1
    have hC_lin_pos : 0 < C_lin := by dsimp only [C_lin]; positivity
    have hβ_lin : ∀ᶠ m : ℕ in atTop, β_seq m ≤ C_lin * ((m : ℝ) + 1) := by
      filter_upwards [hδ_le1] with m hδm
      dsimp only [β_seq, C_lin]
      unfold twoLoopBetaSchedule
      have harg_pos : 0 < β_cross / c₁ + (m : ℝ) * Real.log 2 := by positivity
      have hlog_le : Real.log (β_cross / c₁ + (m : ℝ) * Real.log 2) ≤
          β_cross / c₁ + (m : ℝ) * Real.log 2 := by
        have h1 := Real.log_le_sub_one_of_pos harg_pos
        linarith
      have h2loop_mul :
          c₁ * (51 / 121 : ℝ) * Real.log (β_cross / c₁ + (m : ℝ) * Real.log 2) ≤
            (51 / 121 : ℝ) * β_cross + (51 / 121 : ℝ) * ((m : ℝ) * (c₁ * Real.log 2)) := by
        have hstep := mul_le_mul_of_nonneg_left hlog_le (by positivity : 0 ≤ c₁ * (51 / 121 : ℝ))
        have hrhs : c₁ * (51 / 121 : ℝ) * (β_cross / c₁ + (m : ℝ) * Real.log 2) =
            (51 / 121 : ℝ) * β_cross + (51 / 121 : ℝ) * ((m : ℝ) * (c₁ * Real.log 2)) := by
          field_simp [hc1_pos.ne']
        linarith
      have hprod_nn : 0 ≤ (m : ℝ) * (c₁ * Real.log 2) := by positivity
      have hextra1 : 0 ≤ (2 * β_cross + 1) * (m : ℝ) := by positivity
      have hextra2 : 0 ≤ 2 * (c₁ * Real.log 2) := by positivity
      have hlin_sum : β_cross + (m : ℝ) * (c₁ * Real.log 2) +
            c₁ * (51 / 121 : ℝ) * Real.log (β_cross / c₁ + (m : ℝ) * Real.log 2) + δβ m ≤
          (2 * β_cross + 2 * (c₁ * Real.log 2) + 1) * ((m : ℝ) + 1) := by
        linarith
      exact hlin_sum
    have hα_ge_m : ∀ m : ℕ, (m : ℝ) ≤ α_seq m := fun m ↦ by
      dsimp only [α_seq]
      unfold freeAlphaSchedule
      have hnn : 0 ≤ (2 / δ_Z) * ((q : ℝ) * |Real.log (a_lat m)| + (m : ℝ)) := by positivity
      linarith
    let γ : ℝ := δ_Z / 2
    have hγ_pos : 0 < γ := half_pos hδZ_pos
    have hm_top : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) * γ) atTop atTop := by
      have h1 : Tendsto (fun m : ℕ ↦ (m : ℝ) + 1) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      exact Tendsto.atTop_mul_const hγ_pos h1
    have hp_m := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (8 * k_dim)).comp hm_top
    let K_const : ℝ := (C_lin / γ) ^ (8 * k_dim) * Real.exp γ
    have hmaj_zero : Tendsto (fun m : ℕ ↦
        K_const * ((((m : ℝ) + 1) * γ) ^ (8 * k_dim) * Real.exp (-(((m : ℝ) + 1) * γ))))
        atTop (𝓝 0) := by
      have hm := hp_m.const_mul K_const
      rwa [mul_zero] at hm
    refine squeeze_zero' ?_ ?_ hmaj_zero
    · filter_upwards [hβ_top.eventually_ge_atTop 1] with m hm1
      exact mul_nonneg (pow_nonneg (by linarith) _) (Real.exp_pos _).le
    · filter_upwards [hβ_top.eventually_ge_atTop 1, hβ_lin] with m hm1 hlin
      have hpow_le : (β_seq m) ^ (8 * k_dim) ≤
          (C_lin / γ) ^ (8 * k_dim) * (((m : ℝ) + 1) * γ) ^ (8 * k_dim) := by
        rw [← mul_pow]
        have heq : (C_lin / γ) * (((m : ℝ) + 1) * γ) = C_lin * ((m : ℝ) + 1) := by
          field_simp [hγ_pos.ne']
        rw [heq]
        exact pow_le_pow_left₀ (by linarith) hlin (8 * k_dim)
      have hexp_le : Real.exp (-(α_seq m * γ)) ≤
          Real.exp γ * Real.exp (-(((m : ℝ) + 1) * γ)) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hm_le := mul_le_mul_of_nonneg_right (hα_ge_m m) hγ_pos.le
        linarith
      calc (β_seq m) ^ (8 * k_dim) * Real.exp (-(α_seq m * γ))
          ≤ ((C_lin / γ) ^ (8 * k_dim) * (((m : ℝ) + 1) * γ) ^ (8 * k_dim)) *
              (Real.exp γ * Real.exp (-(((m : ℝ) + 1) * γ))) :=
            mul_le_mul hpow_le hexp_le (Real.exp_pos _).le (by positivity)
        _ = K_const *
              ((((m : ℝ) + 1) * γ) ^ (8 * k_dim) * Real.exp (-(((m : ℝ) + 1) * γ))) := by
            dsimp only [K_const]; ring
  have hsum_zero : Tendsto (fun m : ℕ ↦
      ((24 * (L + 1) ^ 4 : ℕ) : ℝ) * C_tamed *
        ((β_seq m) ^ (8 * k_dim) * Real.exp (-(β_seq m * δ_eff)) +
          (β_seq m) ^ (8 * k_dim) * Real.exp (-(α_seq m * (δ_Z / 2)))))
      atTop (𝓝 0) := by
    have hadd := h1_zero.add h2_zero
    rw [add_zero] at hadd
    have hm := hadd.const_mul (((24 * (L + 1) ^ 4 : ℕ) : ℝ) * C_tamed)
    rwa [mul_zero] at hm
  exact hsum_zero.congr fun m ↦ by dsimp only [β_seq, α_seq]; ring

private lemma sheetTamed_plaq_moment_le_qccd
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L_grp : IsCompactConnectedSimpleLieGroup G)
    (π : G_sc →* carrierRange L_grp)
    [Fintype π.ker]
    {C_lip C_ball κ_rad : ℝ}
    (hClip_pos : 0 < C_lip)
    (hlip : ∀ u : G_sc, (L_grp.repDim : ℝ) - matrixPlaq L_grp (π u) ≤
      C_lip * ((d_sc : ℝ) - F_sc.wilsonPlaq u))
    (hCball_pos : 0 < C_ball)
    (hball : ∀ r : ℝ, 0 < r → r ≤ 1 →
      C_ball * r ^ Module.finrank ℝ F_sc.lieAlg ≤
        ((probHaar G_sc) {g : G_sc | (d_sc : ℝ) - F_sc.wilsonPlaq g < r ^ 2}).toReal)
    (hκ_pos : 0 < κ_rad) (hκ_le1 : κ_rad ≤ 1)
    (hκ_sq : 16 * κ_rad ^ 2 ≤ centralKernelPlaqGap F_sc π / 4)
    {n_half : ℕ} [NeZero n_half] {β α : ℝ} (hβ : 1 ≤ β) (hα : 0 ≤ α)
    (hs_tamed_cont : Continuous (sheetTamedCoverPlaq F_sc π (matrixPlaq L_grp) β α))
    (hs_tamed_conj : ∀ h u : G_sc,
      sheetTamedCoverPlaq F_sc π (matrixPlaq L_grp) β α (h * u * h⁻¹) =
        sheetTamedCoverPlaq F_sc π (matrixPlaq L_grp) β α u)
    (hs_tamed_inv : ∀ u : G_sc,
      sheetTamedCoverPlaq F_sc π (matrixPlaq L_grp) β α u⁻¹ =
        sheetTamedCoverPlaq F_sc π (matrixPlaq L_grp) β α u)
    (hs_tamed_le_dG : ∀ u : G_sc,
      sheetTamedCoverPlaq F_sc π (matrixPlaq L_grp) β α u ≤ (L_grp.repDim : ℝ))
    (p : Plaquette4D (cube4 (2 * n_half))) :
    have : NeZero (2 * n_half) := ⟨mul_ne_zero two_ne_zero (NeZero.ne n_half)⟩
    let s_tamed := sheetTamedCoverPlaq F_sc π (matrixPlaq L_grp) β α
    let k_dim := Module.finrank ℝ F_sc.lieAlg
    let C_tamed : ℝ :=
      (C_ball * κ_rad ^ k_dim)⁻¹ ^ 16 *
        Real.exp (24 * (16 * C_lip + (Fintype.card π.ker : ℝ)))
    ymExpect4D G_sc s_tamed β (cube4 (2 * n_half))
      (fun U ↦ Real.exp (β * ((L_grp.repDim : ℝ) - s_tamed (plaquetteHolonomy4D U p)))) ≤
      C_tamed * β ^ (8 * k_dim) := by
  have : NeZero (2 * n_half) := ⟨mul_ne_zero two_ne_zero (NeZero.ne n_half)⟩
  let s_tamed := sheetTamedCoverPlaq F_sc π (matrixPlaq L_grp) β α
  let d_G : ℝ := (L_grp.repDim : ℝ)
  let δ_Z := centralKernelPlaqGap F_sc π
  let k_dim := Module.finrank ℝ F_sc.lieAlg
  let C_tamed : ℝ :=
    (C_ball * κ_rad ^ k_dim)⁻¹ ^ 16 *
      Real.exp (24 * (16 * C_lip + (Fintype.card π.ker : ℝ)))
  have hlog_bd := log_sheetWeight_smallField_neg_exp_bound F_sc π
  have hδZ_pos : 0 < δ_Z := hlog_bd.1
  have hβ0 : 0 < β := lt_of_lt_of_le one_pos hβ
  refine ymExpect4D_plaquette_le_of_evenBase hs_tamed_inv β
    (fun x ↦ Real.exp (β * (d_G - x))) ?_ (fun _ ↦ n_half) (fun _ ↦ rfl) p
  intro N' _ n' hN'
  have hsqrt_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ0
  have hsqrt_ge1 : 1 ≤ Real.sqrt β := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hβ
  let r : ℝ := κ_rad / Real.sqrt β
  have hr0 : 0 < r := div_pos hκ_pos hsqrt_pos
  have hr1 : r ≤ 1 := (div_le_one hsqrt_pos).mpr (hκ_le1.trans hsqrt_ge1)
  have hr2 : r ^ 2 = κ_rad ^ 2 / β := by
    dsimp only [r]; rw [div_pow, Real.sq_sqrt hβ0.le]
  let W_ball : Set G_sc := {g : G_sc | (d_sc : ℝ) - F_sc.wilsonPlaq g < r ^ 2}
  have hW_open : IsOpen W_ball :=
    isOpen_lt (continuous_const.sub (faithful_wilsonPlaq_laws F_sc).2.1) continuous_const
  let m_fl : ℝ := d_G - (16 * C_lip * r ^ 2 + β⁻¹ * (Fintype.card π.ker : ℝ))
  have hm_floor : ∀ a ∈ W_ball, ∀ b ∈ W_ball, ∀ c ∈ W_ball, ∀ e ∈ W_ball,
      m_fl ≤ s_tamed (a * b * c⁻¹ * e⁻¹) := by
    intro a ha b hb c hc e he
    let u := a * b * c⁻¹ * e⁻¹
    have hsc_16 : (d_sc : ℝ) - F_sc.wilsonPlaq u ≤ 16 * r ^ 2 := by
      have hfl := carrier_plaquette_floor F_sc.rep ha hb hc he
      change (d_sc : ℝ) - F_sc.wilsonPlaq u ≤ 16 * r ^ 2
      have hp : F_sc.wilsonPlaq u = charPlaq G_sc F_sc.rep u := rfl
      linarith
    have hsc_δZ : (d_sc : ℝ) - F_sc.wilsonPlaq u ≤ δ_Z / 4 := by
      have hr2_le : r ^ 2 ≤ κ_rad ^ 2 := by
        rw [hr2]; exact div_le_self (sq_nonneg κ_rad) hβ
      linarith [hκ_sq]
    have hG_def : d_G - matrixPlaq L_grp (π u) ≤ C_lip * (16 * r ^ 2) :=
      (hlip u).trans (mul_le_mul_of_nonneg_left hsc_16 hClip_pos.le)
    have hlog_ge := (hlog_bd.2.1 hα u hsc_δZ).1
    have hcard_le : ((Fintype.card π.ker - 1 : ℕ) : ℝ) *
        Real.exp (-(α * (δ_Z / 2))) ≤ (Fintype.card π.ker : ℝ) := by
      have hexp_le1 : Real.exp (-(α * (δ_Z / 2))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hα (half_pos hδZ_pos).le))
      have hsub_le : ((Fintype.card π.ker - 1 : ℕ) : ℝ) ≤ (Fintype.card π.ker : ℝ) := by
        exact_mod_cast Nat.sub_le (Fintype.card π.ker) 1
      exact (mul_le_of_le_one_right (Nat.cast_nonneg _) hexp_le1).trans hsub_le
    have hsw_drop : matrixPlaq L_grp (π u) - s_tamed u ≤ β⁻¹ * (Fintype.card π.ker : ℝ) := by
      have h1 : matrixPlaq L_grp (π u) - s_tamed u =
          -β⁻¹ * Real.log (sheetWeight F_sc π α u) := by
        dsimp only [s_tamed]; unfold sheetTamedCoverPlaq; ring
      rw [h1]
      have h2 : -Real.log (sheetWeight F_sc π α u) ≤ (Fintype.card π.ker : ℝ) := by linarith
      have hm := mul_le_mul_of_nonneg_left h2 (inv_pos.mpr hβ0).le
      linarith
    dsimp only [m_fl]
    linarith
  let V : ℕ := 2 * n' 0 * (2 * n' 1) * n' 2 * n' 3
  have hVpos : 0 < V :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
      (Nat.mul_pos Nat.two_pos (half_side_pos hN' 0))
      (Nat.mul_pos Nat.two_pos (half_side_pos hN' 1)))
      (half_side_pos hN' 2)) (half_side_pos hN' 3)
  have hcardL : Fintype.card (Link4D N') = 16 * V := by
    rw [card_link4D, Fin.prod_univ_four, hN' 0, hN' 1, hN' 2, hN' 3]; dsimp only [V]; ring
  have hcardP : (Fintype.card (Plaquette4D N') : ℝ) = 24 * (V : ℝ) := by
    have hnat : Fintype.card (Plaquette4D N') = 24 * V := by
      rw [card_plaquette4D, Fin.prod_univ_four, hN' 0, hN' 1, hN' 2, hN' 3]
      dsimp only [V]; ring
    rw [hnat]; push_cast; rfl
  let h_exp : ℝ → ℝ := fun x ↦ Real.exp (β * (d_G - x))
  have hh_cont : Continuous h_exp :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
  have hX0 : 0 ≤ ymExpect4D G_sc s_tamed β N'
      (fun U ↦ h_exp (plaqVal s_tamed 0 1 lt01 U (mkSite4D (N := N') 0 0 1 1))) := by
    unfold ymExpect4D
    exact div_nonneg
      (integral_nonneg fun _ ↦ mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      (wilsonPartition4D_pos G_sc hs_tamed_cont β N').le
  have hch := ymExpect4D_chessboard_plaquette_even n' hN'
    hs_tamed_cont hs_tamed_conj hs_tamed_inv β hh_cont (fun _ ↦ (Real.exp_pos _).le)
  have hZ_pos := wilsonPartition4D_pos G_sc hs_tamed_cont β N'
  have horb_cont : Continuous (fun U : Link4D N' → G_sc ↦ evenOrbitProd h_exp s_tamed n' U) :=
    continuous_evenOrbitProd hh_cont hs_tamed_cont n'
  have hA_pt : ∀ U : Link4D N' → G_sc,
      wilsonBoltzmann4D s_tamed β U * evenOrbitProd h_exp s_tamed n' U ≤
        Real.exp (β * (d_G * (24 * (V : ℝ)))) := by
    intro U
    have horb_sum := evenOrbit_sum_le n' hN'
      (fun q : Plaquette4D N' ↦ β * (d_G - s_tamed (plaquetteHolonomy4D U q)))
      (fun _ ↦ mul_nonneg hβ0.le (sub_nonneg.mpr (hs_tamed_le_dG _)))
    have horb_prod_eq : evenOrbitProd h_exp s_tamed n' U =
        Real.exp (∑ j₃ ∈ Finset.range (n' 3), ∑ j₂ ∈ Finset.range (n' 2),
          ∑ t₁ : ZMod (N' 1), ∑ t₀ : ZMod (N' 0),
            β * (d_G - s_tamed (plaquetteHolonomy4D U
              (mkSite4D (N := N') t₀ t₁ ((2 * j₂ + 1 : ℕ) : ZMod (N' 2))
                ((2 * j₃ + 1 : ℕ) : ZMod (N' 3)), ⟨(0, 1), lt01⟩)))) := by
      unfold evenOrbitProd h_exp plaqVal; simp only [Real.exp_sum]
    unfold wilsonBoltzmann4D wilsonAction4D
    rw [horb_prod_eq, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have htot : β * (∑ q : Plaquette4D N', s_tamed (plaquetteHolonomy4D U q)) +
        ∑ q : Plaquette4D N', β * (d_G - s_tamed (plaquetteHolonomy4D U q)) =
        β * (d_G * (24 * (V : ℝ))) := by
      rw [← Finset.mul_sum, ← mul_add, ← Finset.sum_add_distrib]
      have hsum_dG : (∑ q : Plaquette4D N',
          (s_tamed (plaquetteHolonomy4D U q) +
            (d_G - s_tamed (plaquetteHolonomy4D U q)))) =
          (Fintype.card (Plaquette4D N') : ℝ) * d_G := by
        simp only [add_sub_cancel, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [hsum_dG, hcardP]; ring
    linarith
  have hB_cont := continuous_wilsonBoltzmann4D G_sc (N := N') hs_tamed_cont β
  obtain ⟨u_max, _, hu_max⟩ :=
    isCompact_univ.exists_isMaxOn Set.univ_nonempty (hB_cont.mul horb_cont).abs.continuousOn
  have hint_orb : Integrable
      (fun U ↦ wilsonBoltzmann4D s_tamed β U * evenOrbitProd h_exp s_tamed n' U)
      (linkHaar4D G_sc N') :=
    Integrable.of_bound (hB_cont.mul horb_cont).aestronglyMeasurable
      |wilsonBoltzmann4D s_tamed β u_max * evenOrbitProd h_exp s_tamed n' u_max|
      (Eventually.of_forall fun U ↦ hu_max (Set.mem_univ U))
  have hA_int := integral_mono hint_orb (integrable_const _) hA_pt
  rw [integral_const, probReal_univ, one_smul] at hA_int
  have hA : ymExpect4D G_sc s_tamed β N'
        (fun U ↦ evenOrbitProd h_exp s_tamed n' U) *
      wilsonPartition4D G_sc s_tamed β N' ≤
      Real.exp (β * (d_G * (24 * (V : ℝ)))) := by
    unfold ymExpect4D; rwa [div_mul_cancel₀ _ hZ_pos.ne']
  have hlow := wilsonPartition4D_ge_smallBall hs_tamed_cont hW_open hm_floor hβ0.le N'
  rw [hcardL, hcardP] at hlow
  have hv_ball := hball r hr0 hr1
  have hv_pos : 0 < C_ball * r ^ k_dim := mul_pos hCball_pos (pow_pos hr0 k_dim)
  have hv_meas_pos : 0 < ((probHaar G_sc) W_ball).toReal := lt_of_lt_of_le hv_pos hv_ball
  have hca := chess_arith hVpos.ne' hX0 hv_meas_pos hch hA hlow
  have hinv16 : (((probHaar G_sc) W_ball).toReal)⁻¹ ^ 16 ≤
      (C_ball * r ^ k_dim)⁻¹ ^ 16 :=
    pow_le_pow_left₀ (inv_nonneg.mpr hv_meas_pos.le) (inv_anti₀ hv_pos hv_ball) 16
  have hexp_le : 24 * β * (d_G - m_fl) ≤
      24 * (16 * C_lip + (Fintype.card π.ker : ℝ)) := by
    have hsub_eq : d_G - m_fl = 16 * C_lip * r ^ 2 + β⁻¹ * (Fintype.card π.ker : ℝ) := by
      dsimp only [m_fl]; ring
    rw [hsub_eq, hr2]
    have hκ_le1_sq : κ_rad ^ 2 ≤ 1 := by nlinarith
    have h1 : β * (16 * C_lip * (κ_rad ^ 2 / β) + β⁻¹ * (Fintype.card π.ker : ℝ)) =
        16 * C_lip * κ_rad ^ 2 + (Fintype.card π.ker : ℝ) := by field_simp [hβ0.ne']
    have h2 : 24 * β * (16 * C_lip * (κ_rad ^ 2 / β) + β⁻¹ * (Fintype.card π.ker : ℝ)) =
        24 * (β * (16 * C_lip * (κ_rad ^ 2 / β) + β⁻¹ * (Fintype.card π.ker : ℝ))) := by
      ring
    have h3 : 16 * C_lip * κ_rad ^ 2 ≤ 16 * C_lip :=
      mul_le_of_le_one_right (by positivity) hκ_le1_sq
    rw [h2, h1]; linarith
  have hr_pow : ((C_ball * r ^ k_dim)⁻¹) ^ 16 =
      (C_ball * κ_rad ^ k_dim)⁻¹ ^ 16 * β ^ (8 * k_dim) := by
    have hr_eq : r ^ k_dim = κ_rad ^ k_dim / (Real.sqrt β) ^ k_dim := by
      dsimp only [r]; rw [div_pow]
    have hsq_pow : ((Real.sqrt β) ^ k_dim) ^ 16 = β ^ (8 * k_dim) := by
      rw [← pow_mul]
      have hm16 : k_dim * 16 = 2 * (8 * k_dim) := by ring
      rw [hm16, pow_mul, Real.sq_sqrt hβ0.le]
    rw [hr_eq, mul_div_assoc', inv_div, div_pow, hsq_pow, div_eq_mul_inv, mul_comm, inv_pow]
  calc ymExpect4D G_sc s_tamed β N'
        (fun U ↦ h_exp (plaqVal s_tamed 0 1 lt01 U (mkSite4D (N := N') 0 0 1 1)))
      ≤ (((probHaar G_sc) W_ball).toReal)⁻¹ ^ 16 * Real.exp (24 * β * (d_G - m_fl)) := hca
    _ ≤ (C_ball * r ^ k_dim)⁻¹ ^ 16 *
          Real.exp (24 * (16 * C_lip + (Fintype.card π.ker : ℝ))) :=
        mul_le_mul hinv16 (Real.exp_le_exp.mpr hexp_le)
          (Real.exp_pos _).le (by positivity)
    _ = C_tamed * β ^ (8 * k_dim) := by rw [hr_pow]; dsimp only [C_tamed]; ring

/-- **`QCCD2b` (`evenTorus_sheetTamed_relBoxTamedCondProbLF_expect_le` — zero open hypotheses):**
    **Unconditional 4D Chessboard Exponential Suppression of `relBoxGlobalLargeFieldSet` and
    `relBoxTamedCondProbLF` Under `s_tamed`:**
    Across **all** `20` Cartan–quotient simple Lie group families `(G, L_grp)` (including chiral
    `Spin(4k)` where `π.ker ≠ ⊥` while `π_G.ker = ⊥`), there exists `0 < C_tamed` such that for
    every `0 < δ_sc` and `0 < δ_lift`, there exists `0 < δ_eff` with:
    1. Exact Fubini identity `ymExpect4D G_sc s_tamed β (cube4 (2 * n_half)) (relBoxTamedCondProbLF
       ...) = ymExpect4D G_sc s_tamed β (cube4 (2 * n_half)) (S_glob.indicator 1)`;
    2. For every `n_half ≥ 1`, `L : ℕ`, `z₀ : Site4D (cube4 (2 * n_half))`, `1 ≤ β`, and `0 ≤ α`:
       `ymExpect4D G_sc (sheetTamedCoverPlaq F_sc π (matrixPlaq L_grp) β α) β (cube4 (2 * n_half))
         (relBoxTamedCondProbLF F_sc L_grp π δ_sc δ_lift β α (2 * n_half) L z₀) ≤
         ((24 * (L + 1) ^ 4 : ℕ) : ℝ) * C_tamed *
           β ^ (8 * Module.finrank ℝ F_sc.lieAlg) *
           (Real.exp (-(β * δ_eff)) +
             Real.exp (-(α * (centralKernelPlaqGap F_sc π / 2))))`,
       tending to **`0` unconditionally** along `(twoLoopBetaSchedule, freeAlphaSchedule)`
       (directly contrasting `QSIB1a`'s `≥ 1 / 2` `s_pull` floor on `S_glob`!). -/
theorem evenTorus_sheetTamed_relBoxTamedCondProbLF_expect_le
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L_grp : IsCompactConnectedSimpleLieGroup G)
    (π : G_sc →* carrierRange L_grp) (hπ_cont : Continuous π)
    (hπ_surj : Function.Surjective π) (hπ_cent : π.ker ≤ Subgroup.center G_sc)
    [Fintype π.ker] :
    let δ_Z := centralKernelPlaqGap F_sc π
    ∃ C_tamed : ℝ, 0 < C_tamed ∧
      ∀ {δ_sc δ_lift : ℝ}, 0 < δ_sc → 0 < δ_lift →
      ∃ δ_eff : ℝ, 0 < δ_eff ∧
        (∀ (n_half : ℕ) [NeZero n_half] (L : ℕ)
          (z₀ : Site4D (cube4 (2 * n_half))) {β α : ℝ}, 1 ≤ β → 0 ≤ α →
          have : NeZero (2 * n_half) := ⟨mul_ne_zero two_ne_zero (NeZero.ne n_half)⟩
          let s_tamed := sheetTamedCoverPlaq F_sc π (matrixPlaq L_grp) β α
          ymExpect4D G_sc s_tamed β (cube4 (2 * n_half))
              (relBoxTamedCondProbLF F_sc L_grp π δ_sc δ_lift β α (2 * n_half) L z₀) =
            ymExpect4D G_sc s_tamed β (cube4 (2 * n_half))
              ((relBoxGlobalLargeFieldSet F_sc L_grp π δ_sc δ_lift (2 * n_half) L z₀).indicator
                (fun _ ↦ 1)) ∧
          ymExpect4D G_sc s_tamed β (cube4 (2 * n_half))
              (relBoxTamedCondProbLF F_sc L_grp π δ_sc δ_lift β α (2 * n_half) L z₀) ≤
            ((24 * (L + 1) ^ 4 : ℕ) : ℝ) * C_tamed *
              β ^ (8 * Module.finrank ℝ F_sc.lieAlg) *
              (Real.exp (-(β * δ_eff)) + Real.exp (-(α * (δ_Z / 2))))) ∧
        (∀ (L : ℕ) {β_cross : ℝ}, 2 * oneLoopBetaSlope4D G L_grp ≤ β_cross →
          ∀ {δβ : ℕ → ℝ}, (∀ m : ℕ, -oneLoopBetaSlope4D G L_grp ≤ δβ m) →
          Tendsto δβ atTop (𝓝 0) →
          ∀ {a_lat : ℕ → ℝ}, (∀ m : ℕ, 0 < a_lat m) → Tendsto a_lat atTop (𝓝 0) →
          ∀ (q : ℕ),
          Tendsto (fun m : ℕ ↦
            let β_m := twoLoopBetaSchedule G L_grp β_cross δβ m
            let α_m := freeAlphaSchedule δ_Z a_lat q m + (m : ℝ)
            ((24 * (L + 1) ^ 4 : ℕ) : ℝ) * C_tamed *
              β_m ^ (8 * Module.finrank ℝ F_sc.lieAlg) *
              (Real.exp (-(β_m * δ_eff)) + Real.exp (-(α_m * (δ_Z / 2)))))
            atTop (𝓝 0)) := by
  intro δ_Z
  have hπ_ker_fin : (π.ker : Set G_sc).Finite := Set.toFinite _
  have hlog_bd := log_sheetWeight_smallField_neg_exp_bound F_sc π
  have hδZ_pos : 0 < δ_Z := hlog_bd.1
  have hmat_cont : Continuous (matrixPlaq L_grp ∘ π) := by
    rw [← carrierRangeGaugeCarrier_wilsonPlaq_eq_matrixPlaq]
    exact (carrierRangeGaugeCarrier L_grp).continuous_wilsonPlaq.comp hπ_cont
  have hst_laws := sheetTamedCoverPlaq_laws F_sc π hπ_cent hmat_cont
    (fun g h ↦ by
      rw [← carrierRangeGaugeCarrier_wilsonPlaq_eq_matrixPlaq]
      exact charPlaq_conj (carrierRange L_grp) (carrierRangeRep L_grp) h g)
    (fun g ↦ by
      rw [← carrierRangeGaugeCarrier_wilsonPlaq_eq_matrixPlaq]
      exact charPlaq_inv (carrierRange L_grp) (carrierRangeRep L_grp) g)
  obtain ⟨C_lip, hClip_pos, hlip⟩ :=
    quotient_plaq_deficit_le_mul_cover_deficit F_sc L_grp π hπ_cont hπ_surj hπ_ker_fin
  obtain ⟨C_ball, hCball_pos, hball⟩ := faithful_ball_mass_ge F_sc
  set k_dim : ℕ := Module.finrank ℝ F_sc.lieAlg
  set κ_rad : ℝ := min 1 (Real.sqrt (δ_Z / 64))
  have hκ_pos : 0 < κ_rad := lt_min one_pos (Real.sqrt_pos.mpr (by positivity))
  have hκ_le1 : κ_rad ≤ 1 := min_le_left _ _
  have hκ_sq : 16 * κ_rad ^ 2 ≤ δ_Z / 4 := by
    have hle : κ_rad ≤ Real.sqrt (δ_Z / 64) := min_le_right _ _
    have hsq : κ_rad ^ 2 ≤ (Real.sqrt (δ_Z / 64)) ^ 2 := pow_le_pow_left₀ hκ_pos.le hle 2
    rw [Real.sq_sqrt (by positivity)] at hsq
    linarith
  let C_tamed : ℝ :=
    (C_ball * κ_rad ^ k_dim)⁻¹ ^ 16 *
      Real.exp (24 * (16 * C_lip + (Fintype.card π.ker : ℝ)))
  have hCtamed_pos : 0 < C_tamed := by dsimp only [C_tamed]; positivity
  refine ⟨C_tamed, hCtamed_pos, fun {δ_sc δ_lift} hδ_sc hδ_lift ↦ ?_⟩
  -- Open-map threshold `δ_0 > 0` separating `d_sc - F_sc.wilsonPlaq ≥ δ_sc` into
  -- either quotient deficit `≥ δ_0` or non-trivial `z ∈ π.ker \ {1}` sheet!
  let V_sm : Set G_sc :=
    {w : G_sc | (d_sc : ℝ) - F_sc.wilsonPlaq w < min δ_sc (δ_Z / 4)}
  have hVsm_open : IsOpen V_sm :=
    isOpen_lt (continuous_const.sub (faithful_wilsonPlaq_laws F_sc).2.1) continuous_const
  have h1_Vsm : (1 : G_sc) ∈ V_sm := by
    change (d_sc : ℝ) - F_sc.wilsonPlaq 1 < min δ_sc (δ_Z / 4)
    rw [(faithful_wilsonPlaq_laws F_sc).2.2.2.2.1, sub_self]
    exact lt_min hδ_sc (by positivity)
  have hopen_π : IsOpenMap π := isOpenMap_of_continuous_surjective_hom π hπ_cont hπ_surj
  obtain ⟨δ_0, hδ0_pos, hδ0_in⟩ :=
    exists_plaquette_deficit_threshold_for_open_nhds L_grp
      (hopen_π V_sm hVsm_open) ⟨1, h1_Vsm, map_one π⟩
  have honto_surj : Function.Surjective (carrierOnto L_grp) :=
    (repToUnitaryHom L_grp.carrier.rep).rangeRestrict_surjective
  have hVsm_of_def : ∀ v : carrierRange L_grp,
      (L_grp.repDim : ℝ) - matrixPlaq L_grp v < δ_0 → v ∈ π '' V_sm := by
    intro v hv; obtain ⟨g, rfl⟩ := honto_surj v; exact hδ0_in g hv
  let δ_eff : ℝ := min δ_lift δ_0
  have hδeff_pos : 0 < δ_eff := lt_min hδ_lift hδ0_pos
  refine ⟨δ_eff, hδeff_pos, ?_, ?_⟩
  · intro n_half iNh L z₀ β α hβ hα _h2n
    classical
    let M := 2 * n_half
    have : NeZero M := ⟨mul_ne_zero two_ne_zero (NeZero.ne n_half)⟩
    have hβ0 : 0 < β := lt_of_lt_of_le one_pos hβ
    let s_tamed : G_sc → ℝ := sheetTamedCoverPlaq F_sc π (matrixPlaq L_grp) β α
    have hs_tamed_cont : Continuous s_tamed := hst_laws.1 β α
    have hs_tamed_conj : ∀ h u : G_sc, s_tamed (h * u * h⁻¹) = s_tamed u :=
      fun h u ↦ hst_laws.2.1 β α u h
    have hs_tamed_inv : ∀ u : G_sc, s_tamed u⁻¹ = s_tamed u := hst_laws.2.2.1 β α
    let d_G : ℝ := (L_grp.repDim : ℝ)
    have hsw_bounds : ∀ u : G_sc, 0 < sheetWeight F_sc π α u ∧ sheetWeight F_sc π α u ≤ 1 :=
      fun u ↦ by
        unfold sheetWeight
        have h1 : 0 < Real.exp (α * F_sc.wilsonPlaq u) := Real.exp_pos _
        have hle : Real.exp (α * F_sc.wilsonPlaq u) ≤
            ∑ z : π.ker, Real.exp (α * F_sc.wilsonPlaq (z.1⁻¹ * u)) := by
          have heq : Real.exp (α * F_sc.wilsonPlaq u) =
              Real.exp (α * F_sc.wilsonPlaq ((1 : π.ker).1⁻¹ * u)) := by simp
          rw [heq]
          exact Finset.single_le_sum
            (f := fun z : π.ker ↦ Real.exp (α * F_sc.wilsonPlaq (z.1⁻¹ * u)))
            (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ (1 : π.ker))
        exact ⟨div_pos h1 (lt_of_lt_of_le h1 hle), (div_le_one (lt_of_lt_of_le h1 hle)).mpr hle⟩
    have hs_tamed_le_mat : ∀ u : G_sc, s_tamed u ≤ matrixPlaq L_grp (π u) := fun u ↦ by
      dsimp only [s_tamed]; unfold sheetTamedCoverPlaq
      have hlog_le0 : Real.log (sheetWeight F_sc π α u) ≤ 0 :=
        Real.log_nonpos (hsw_bounds u).1.le (hsw_bounds u).2
      have hm := mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hβ0).le hlog_le0
      linarith
    have hmat_le_dG : ∀ u : G_sc, matrixPlaq L_grp (π u) ≤ d_G := fun u ↦ by
      rw [← carrierRangeGaugeCarrier_wilsonPlaq_eq_matrixPlaq]
      exact (le_abs_self _).trans
        (abs_charPlaq_le_dim (carrierRange L_grp) (carrierRangeRep L_grp) (π u))
    have hs_tamed_le_dG : ∀ u : G_sc, s_tamed u ≤ d_G :=
      fun u ↦ (hs_tamed_le_mat u).trans (hmat_le_dG u)
    -- Step A: Fubini conditional tower equating `relBoxTamedCondProbLF` to `S_glob.indicator 1`
    let S_glob := relBoxGlobalLargeFieldSet F_sc L_grp π δ_sc δ_lift M L z₀
    have hS_cl : IsClosed S_glob :=
      isClosed_relBoxGlobalLargeFieldSet F_sc L_grp π hπ_cont δ_sc δ_lift M L z₀
    have hFub_eq : ymExpect4D G_sc s_tamed β (cube4 M)
          (relBoxTamedCondProbLF F_sc L_grp π δ_sc δ_lift β α M L z₀) =
        ymExpect4D G_sc s_tamed β (cube4 M) (S_glob.indicator (fun _ ↦ 1)) :=
      ymExpect4D_relBoxTamedCondProbLF_eq_indicator_qccd F_sc L_grp π hπ_cont hπ_cent
        δ_sc δ_lift β α M L z₀
    -- Step B: Single-plaquette chessboard moment `E_{s_tamed}[exp(β * (d_G - s_tamed(U_p)))]`
    have hmom_plaq : ∀ p : Plaquette4D (cube4 M),
        ymExpect4D G_sc s_tamed β (cube4 M)
          (fun U ↦ Real.exp (β * (d_G - s_tamed (plaquetteHolonomy4D U p)))) ≤
          C_tamed * β ^ (8 * k_dim) := fun p ↦
      sheetTamed_plaq_moment_le_qccd F_sc L_grp π hClip_pos hlip hCball_pos hball
        hκ_pos hκ_le1 hκ_sq hβ hα hs_tamed_cont hs_tamed_conj hs_tamed_inv hs_tamed_le_dG p
    -- Step C: Pointwise Chernoff bound on `S_glob.indicator 1` over `relBoxClosurePlaqPred`!
    let P_cl := Finset.univ.filter (relBoxClosurePlaqPred M L z₀)
    have hcard_cl : P_cl.card ≤ 24 * (L + 1) ^ 4 := by
      let BoxParam := {pq : Fin 4 × Fin 4 // pq.1 < pq.2} × (Fin 4 → Fin (L + 1))
      let mkBox : BoxParam → Plaquette4D (cube4 M) := fun ⟨pq, c_fn⟩ ↦
        (fun ν ↦ z₀ ν + ((c_fn ν).1 : ZMod (cube4 M ν)), pq)
      have hsub_b : P_cl ⊆ Finset.univ.image mkBox := by
        intro p hp
        have hcl : relBoxClosurePlaqPred M L z₀ p := (Finset.mem_filter.mp hp).2
        rcases p with ⟨x, ⟨⟨a, b⟩, hab⟩⟩
        have hall_le : ∀ ν : Fin 4, relCoord z₀ x ν < L + 1 := by
          rcases hcl with hin | ⟨c, hc, i, hci⟩
          · intro ν; refine Nat.lt_succ_of_lt ?_
            by_cases hva : ν = a
            · rw [hva]; exact hin.1
            · by_cases hvb : ν = b
              · rw [hvb]; exact hin.2.1
              · exact (hin.2.2 ν hva hvb).2
          · intro ν
            by_cases hLM : M ≤ L
            · have hv := ZMod.val_lt (x ν - z₀ ν)
              have hcm : cube4 M ν = M := rfl
              unfold relCoord; omega
            · have hltM_c : ∀ ρ : Fin 4, relCoord z₀ c.1 ρ < L := fun ρ ↦ by
                by_cases h0 : ρ = c.2.1.1
                · rw [h0]; exact hc.1
                · by_cases h1 : ρ = c.2.1.2.1
                  · rw [h1]; exact hc.2.1
                  · by_cases h2 : ρ = c.2.1.2.2
                    · rw [h2]; exact hc.2.2.1
                    · exact (hc.2.2.2 ρ h0 h1 h2).2
              have hx_eq : x = c.1 ∨ ∃ μ : Fin 4, x = shiftSite4D c.1 μ := by
                have hfst := (congrArg Prod.fst hci).symm
                fin_cases i <;> dsimp only [cubeFacePlaq] at hfst
                · exact Or.inl hfst
                · exact Or.inr ⟨c.2.1.2.1, hfst⟩
                · exact Or.inl hfst
                · exact Or.inr ⟨c.2.1.2.2, hfst⟩
                · exact Or.inl hfst
                · exact Or.inr ⟨c.2.1.1, hfst⟩
              rcases hx_eq with rfl | ⟨μ, rfl⟩
              · exact Nat.lt_succ_of_lt (hltM_c ν)
              · by_cases hνμ : ν = μ
                · rw [hνμ]
                  have hc_lt := hltM_c μ
                  unfold relCoord at hc_lt ⊢
                  unfold shiftSite4D
                  rw [Function.update_self]
                  have heq : c.1 μ + 1 - z₀ μ = (c.1 μ - z₀ μ) + 1 := by ring
                  rw [heq]
                  have hcm : cube4 M μ = M := rfl
                  have hltM1 : (c.1 μ - z₀ μ).val + 1 < cube4 M μ := by omega
                  have hcast : (c.1 μ - z₀ μ) + 1 =
                      ((((c.1 μ - z₀ μ).val + 1 : ℕ)) : ZMod (cube4 M μ)) := by
                    rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
                  rw [hcast, ZMod.val_natCast_of_lt hltM1]
                  omega
                · unfold relCoord shiftSite4D
                  rw [Function.update_of_ne hνμ]
                  exact Nat.lt_succ_of_lt (hltM_c ν)
        refine Finset.mem_image.mpr
          ⟨(⟨(a, b), hab⟩, fun ν ↦ ⟨relCoord z₀ x ν, hall_le ν⟩), Finset.mem_univ _, ?_⟩
        dsimp only [mkBox]
        congr 1; funext ν; dsimp only [relCoord]
        rw [ZMod.natCast_zmod_val, add_sub_cancel]
      have hcard_bp : Fintype.card BoxParam = 6 * (L + 1) ^ 4 := by
        have hpl : Fintype.card {pq : Fin 4 × Fin 4 // pq.1 < pq.2} = 6 := by decide
        dsimp only [BoxParam]
        simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, hpl,
          Finset.prod_const, Finset.card_univ]
      have h6 : P_cl.card ≤ 6 * (L + 1) ^ 4 :=
        (Finset.card_le_card hsub_b).trans (Finset.card_image_le.trans (by simp [hcard_bp]))
      omega
    -- On `U ∈ S_glob`, some `p ∈ P_cl` has `β * (d_G - s_tamed(U_p)) ≥ min(β * δ_eff, α * δ_Z / 2)`
    let E_wt : ℝ := Real.exp (-(β * δ_eff)) + Real.exp (-(α * (δ_Z / 2)))
    have hpt_ind : ∀ U : Link4D (cube4 M) → G_sc,
        S_glob.indicator (fun _ ↦ (1 : ℝ)) U ≤
          ∑ p ∈ P_cl, E_wt * Real.exp (β * (d_G - s_tamed (plaquetteHolonomy4D U p))) := by
      intro U
      have hsum_nn : 0 ≤ ∑ p ∈ P_cl,
          E_wt * Real.exp (β * (d_G - s_tamed (plaquetteHolonomy4D U p))) :=
        Finset.sum_nonneg fun _ _ ↦
          mul_nonneg (by dsimp only [E_wt]; positivity) (Real.exp_pos _).le
      by_cases hU : U ∈ S_glob
      · rw [Set.indicator_of_mem hU]
        -- Extract `p₀ ∈ P_cl` with `1 ≤ E_wt * exp(β * (d_G - s_tamed(U_{p₀})))`
        have hex_p : ∃ p₀ ∈ P_cl,
            1 ≤ E_wt * Real.exp (β * (d_G - s_tamed (plaquetteHolonomy4D U p₀))) := by
          rcases hU with ⟨c, hc, i, _, hsc_ge⟩ | ⟨p₀, hp₀, hmat_ge⟩
          · let p₀ := cubeFacePlaq c i
            have hp₀_cl : p₀ ∈ P_cl :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ p₀,
                Or.inr ⟨c, (Finset.mem_filter.mp hc).2, i, rfl⟩⟩
            refine ⟨p₀, hp₀_cl, ?_⟩
            set u := plaquetteHolonomy4D U p₀
            by_cases hq_ge : δ_0 ≤ d_G - matrixPlaq L_grp (π u)
            · have h1 : β * δ_eff ≤ β * (d_G - s_tamed u) := by
                have h2 : δ_eff ≤ d_G - s_tamed u :=
                  (min_le_right _ _).trans (hq_ge.trans (by linarith [hs_tamed_le_mat u]))
                exact mul_le_mul_of_nonneg_left h2 hβ0.le
              have hprod : 1 ≤ Real.exp (-(β * δ_eff)) * Real.exp (β * (d_G - s_tamed u)) := by
                rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
              have hE_ge : Real.exp (-(β * δ_eff)) ≤ E_wt :=
                le_add_of_nonneg_right (Real.exp_pos _).le
              exact hprod.trans (mul_le_mul_of_nonneg_right hE_ge (Real.exp_pos _).le)
            · have hq_lt : d_G - matrixPlaq L_grp (π u) < δ_0 := not_le.mp hq_ge
              obtain ⟨w, hw_sm, hw_π⟩ := hVsm_of_def (π u) hq_lt
              have hz_ker : u * w⁻¹ ∈ π.ker := by
                rw [MonoidHom.mem_ker, map_mul, map_inv, hw_π, mul_inv_cancel]
              let z : π.ker := ⟨u * w⁻¹, hz_ker⟩
              have hu_eq : u = z.1 * w := by dsimp only [z]; group
              have hz_ne1 : z ≠ 1 := by
                intro hz1
                have huw : u = w := by rw [hu_eq, hz1, Subgroup.coe_one, one_mul]
                have hlt : (d_sc : ℝ) - F_sc.wilsonPlaq w < δ_sc :=
                  lt_of_lt_of_le hw_sm (min_le_left _ _)
                rw [← huw] at hlt
                linarith
              have hw_δZ : (d_sc : ℝ) - F_sc.wilsonPlaq w ≤ δ_Z / 4 :=
                (lt_of_lt_of_le hw_sm (min_le_right _ _)).le
              -- Bound `sheetWeight F_sc π α u ≤ exp(-(α * (δ_Z / 2)))`
              have hsw_le : sheetWeight F_sc π α u ≤ Real.exp (-(α * (δ_Z / 2))) := by
                unfold sheetWeight
                have hden_ge : Real.exp (α * F_sc.wilsonPlaq w) ≤
                    ∑ z' : π.ker, Real.exp (α * F_sc.wilsonPlaq (z'.1⁻¹ * u)) := by
                  have hterm : Real.exp (α * F_sc.wilsonPlaq w) =
                      Real.exp (α * F_sc.wilsonPlaq (z.1⁻¹ * u)) := by
                    rw [hu_eq, inv_mul_cancel_left]
                  rw [hterm]
                  exact Finset.single_le_sum
                    (f := fun z' : π.ker ↦ Real.exp (α * F_sc.wilsonPlaq (z'.1⁻¹ * u)))
                    (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ z)
                have hdiff : F_sc.wilsonPlaq u - F_sc.wilsonPlaq w ≤ -(δ_Z / 2) := by
                  rw [hu_eq]
                  exact twoSheet_plaq_diff_qccd F_sc π hw_δZ hz_ne1
                have hexp_diff : Real.exp (α * F_sc.wilsonPlaq u) /
                      Real.exp (α * F_sc.wilsonPlaq w) ≤
                    Real.exp (-(α * (δ_Z / 2))) := by
                  rw [← Real.exp_sub, ← mul_sub]
                  exact Real.exp_le_exp.mpr (by nlinarith)
                exact (div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) hden_ge).trans
                  hexp_diff
              have hlog_le : Real.log (sheetWeight F_sc π α u) ≤ -(α * (δ_Z / 2)) :=
                (Real.log_le_log (hsw_bounds u).1 hsw_le).trans_eq (Real.log_exp _)
              have hβ_def : α * (δ_Z / 2) ≤ β * (d_G - s_tamed u) := by
                have h1 : β * (d_G - s_tamed u) =
                    β * (d_G - matrixPlaq L_grp (π u)) - Real.log (sheetWeight F_sc π α u) := by
                  dsimp only [s_tamed]; unfold sheetTamedCoverPlaq
                  field_simp [hβ0.ne']; ring
                have hnn : 0 ≤ β * (d_G - matrixPlaq L_grp (π u)) :=
                  mul_nonneg hβ0.le (sub_nonneg.mpr (hmat_le_dG u))
                linarith
              have hprod : 1 ≤ Real.exp (-(α * (δ_Z / 2))) * Real.exp (β * (d_G - s_tamed u)) := by
                rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
              have hE_ge : Real.exp (-(α * (δ_Z / 2))) ≤ E_wt :=
                le_add_of_nonneg_left (Real.exp_pos _).le
              exact hprod.trans (mul_le_mul_of_nonneg_right hE_ge (Real.exp_pos _).le)
          · have hp₀_cl : p₀ ∈ P_cl :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ p₀, Or.inl (Finset.mem_filter.mp hp₀).2⟩
            refine ⟨p₀, hp₀_cl, ?_⟩
            set u := plaquetteHolonomy4D U p₀
            have h1 : β * δ_eff ≤ β * (d_G - s_tamed u) := by
              have h2 : δ_eff ≤ d_G - s_tamed u :=
                (min_le_left _ _).trans (hmat_ge.trans (by linarith [hs_tamed_le_mat u]))
              exact mul_le_mul_of_nonneg_left h2 hβ0.le
            have hprod : 1 ≤ Real.exp (-(β * δ_eff)) * Real.exp (β * (d_G - s_tamed u)) := by
              rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
            have hE_ge : Real.exp (-(β * δ_eff)) ≤ E_wt :=
              le_add_of_nonneg_right (Real.exp_pos _).le
            exact hprod.trans (mul_le_mul_of_nonneg_right hE_ge (Real.exp_pos _).le)
        obtain ⟨p₀, hp₀, hp₀_ge⟩ := hex_p
        have hE_nn : 0 ≤ E_wt := add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
        exact hp₀_ge.trans (Finset.single_le_sum
          (f := fun p ↦ E_wt * Real.exp (β * (d_G - s_tamed (plaquetteHolonomy4D U p))))
          (fun _ _ ↦ mul_nonneg hE_nn (Real.exp_pos _).le) hp₀)
      · rw [Set.indicator_of_notMem hU]; exact hsum_nn
    refine ⟨hFub_eq, ?_⟩
    rw [hFub_eq]
    -- Integrate `hpt_ind` against `wilsonBoltzmann4D s_tamed β`
    have hB_c := continuous_wilsonBoltzmann4D G_sc (N := cube4 M) hs_tamed_cont β
    obtain ⟨u_max, _, hu_max⟩ :=
      isCompact_univ.exists_isMaxOn Set.univ_nonempty hB_c.continuousOn
    have hint_ind : Integrable
        (fun U ↦ wilsonBoltzmann4D s_tamed β U * S_glob.indicator (fun _ ↦ (1 : ℝ)) U)
        (linkHaar4D G_sc (cube4 M)) :=
      Integrable.of_bound
        ((hB_c.stronglyMeasurable.mul
          (stronglyMeasurable_const.indicator hS_cl.measurableSet)).aestronglyMeasurable)
        (wilsonBoltzmann4D s_tamed β u_max)
        (Eventually.of_forall fun U ↦ by
          have hw_pos : 0 < wilsonBoltzmann4D s_tamed β U := Real.exp_pos _
          by_cases hU : U ∈ S_glob
          · simp only [Set.indicator_of_mem hU, mul_one, Real.norm_eq_abs, abs_of_pos hw_pos]
            exact hu_max (Set.mem_univ U)
          · simp only [Set.indicator_of_notMem hU, mul_zero, norm_zero]
            exact hw_pos.le.trans (hu_max (Set.mem_univ U)))
    have hrhs_c : Continuous
        (fun U : Link4D (cube4 M) → G_sc ↦
          ∑ p ∈ P_cl, E_wt * Real.exp (β * (d_G - s_tamed (plaquetteHolonomy4D U p)))) :=
      continuous_finsetSum P_cl fun p _ ↦
        continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul (continuous_const.sub
            (hs_tamed_cont.comp (continuous_plaquetteHolonomy4D G_sc p)))))
    obtain ⟨u_rmax, _, hu_rmax⟩ :=
      isCompact_univ.exists_isMaxOn Set.univ_nonempty (hB_c.mul hrhs_c).abs.continuousOn
    have hint_rhs : Integrable
        (fun U ↦ wilsonBoltzmann4D s_tamed β U *
          ∑ p ∈ P_cl, E_wt * Real.exp (β * (d_G - s_tamed (plaquetteHolonomy4D U p))))
        (linkHaar4D G_sc (cube4 M)) :=
      Integrable.of_bound (hB_c.mul hrhs_c).aestronglyMeasurable
        |wilsonBoltzmann4D s_tamed β u_rmax *
          ∑ p ∈ P_cl, E_wt * Real.exp (β * (d_G - s_tamed (plaquetteHolonomy4D u_rmax p)))|
        (Eventually.of_forall fun U ↦ hu_rmax (Set.mem_univ U))
    have hZ_pos := wilsonPartition4D_pos G_sc hs_tamed_cont β (cube4 M)
    have hmono : ymExpect4D G_sc s_tamed β (cube4 M) (S_glob.indicator (fun _ ↦ (1 : ℝ))) ≤
        ymExpect4D G_sc s_tamed β (cube4 M)
          (fun U ↦ ∑ p ∈ P_cl,
            E_wt * Real.exp (β * (d_G - s_tamed (plaquetteHolonomy4D U p)))) := by
      unfold ymExpect4D
      exact div_le_div_of_nonneg_right
        (integral_mono hint_ind hint_rhs fun U ↦
          mul_le_mul_of_nonneg_left (hpt_ind U) (Real.exp_pos _).le) hZ_pos.le
    have hsum_ym : ymExpect4D G_sc s_tamed β (cube4 M)
          (fun U ↦ ∑ p ∈ P_cl,
            E_wt * Real.exp (β * (d_G - s_tamed (plaquetteHolonomy4D U p)))) =
        ∑ p ∈ P_cl, E_wt * ymExpect4D G_sc s_tamed β (cube4 M)
          (fun U ↦ Real.exp (β * (d_G - s_tamed (plaquetteHolonomy4D U p)))) := by
      unfold ymExpect4D
      have hpt : (fun U : Link4D (cube4 M) → G_sc ↦
            wilsonBoltzmann4D s_tamed β U *
              ∑ p ∈ P_cl, E_wt * Real.exp (β * (d_G - s_tamed (plaquetteHolonomy4D U p)))) =
          fun U ↦ ∑ p ∈ P_cl, E_wt *
            (wilsonBoltzmann4D s_tamed β U *
              Real.exp (β * (d_G - s_tamed (plaquetteHolonomy4D U p)))) := by
        funext U; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ by ring
      have hint_p : ∀ p ∈ P_cl, Integrable
          (fun U ↦ E_wt * (wilsonBoltzmann4D s_tamed β U *
            Real.exp (β * (d_G - s_tamed (plaquetteHolonomy4D U p)))))
          (linkHaar4D G_sc (cube4 M)) := fun p _ ↦ by
        have hc : Continuous (fun U : Link4D (cube4 M) → G_sc ↦
            E_wt * (wilsonBoltzmann4D s_tamed β U *
              Real.exp (β * (d_G - s_tamed (plaquetteHolonomy4D U p))))) :=
          continuous_const.mul (hB_c.mul (Real.continuous_exp.comp
            (continuous_const.mul (continuous_const.sub
              (hs_tamed_cont.comp (continuous_plaquetteHolonomy4D G_sc p))))))
        obtain ⟨up, _, hup⟩ :=
          isCompact_univ.exists_isMaxOn Set.univ_nonempty hc.abs.continuousOn
        exact Integrable.of_bound hc.aestronglyMeasurable
          |E_wt * (wilsonBoltzmann4D s_tamed β up *
            Real.exp (β * (d_G - s_tamed (plaquetteHolonomy4D up p))))|
          (Eventually.of_forall fun U ↦ hup (Set.mem_univ U))
      rw [hpt, MeasureTheory.integral_finsetSum P_cl hint_p, Finset.sum_div]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [integral_const_mul, mul_div_assoc]
    have hcard_cast : (P_cl.card : ℝ) ≤ ((24 * (L + 1) ^ 4 : ℕ) : ℝ) := by
      exact_mod_cast hcard_cl
    calc ymExpect4D G_sc s_tamed β (cube4 M) (S_glob.indicator (fun _ ↦ (1 : ℝ)))
        ≤ ∑ p ∈ P_cl, E_wt * ymExpect4D G_sc s_tamed β (cube4 M)
            (fun U ↦ Real.exp (β * (d_G - s_tamed (plaquetteHolonomy4D U p)))) :=
          hmono.trans_eq hsum_ym
      _ ≤ ∑ _p ∈ P_cl, E_wt * (C_tamed * β ^ (8 * k_dim)) :=
          Finset.sum_le_sum fun p _ ↦
            mul_le_mul_of_nonneg_left (hmom_plaq p) (by dsimp only [E_wt]; positivity)
      _ = (P_cl.card : ℝ) * (E_wt * (C_tamed * β ^ (8 * k_dim))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((24 * (L + 1) ^ 4 : ℕ) : ℝ) * (E_wt * (C_tamed * β ^ (8 * k_dim))) :=
          mul_le_mul_of_nonneg_right hcard_cast (by dsimp only [E_wt]; positivity)
      _ = ((24 * (L + 1) ^ 4 : ℕ) : ℝ) * C_tamed * β ^ (8 * k_dim) * E_wt := by ring
  · -- Part 2: Asymptotic convergence `→ 0` along `(twoLoopBetaSchedule, freeAlphaSchedule)`
    intro L β_cross hβc δβ hδ_lo hδ_zero a_lat _ha_pos _ha_zero q
    exact sheetTamed_evenTorus_decay_tendsto_zero_qccd L_grp hδZ_pos hδeff_pos
      k_dim L hβc hδ_lo hδ_zero a_lat q

end ChessboardSheetTamedSuppression

/-!
## Section 3 (`QCCD3`): Torus-Volume-Free `ℓ^∞` Plaquette-Shell Cardinality & Summable Bridge-II
Duhamel Plaquette Covariance Bound
-/

section PlaqDistShellAndSummableDuhamelCov

/-- Predicate that plaquette `p` lies within `ℓ^∞` torus distance `≤ d` of at least one site
    `x i` (`i : Fin n`). -/
def plaqDistLePred {n : ℕ} (M : ℕ) (x : Fin n → Site4D (cube4 M)) (d : ℕ)
    (p : Plaquette4D (cube4 M)) : Prop :=
  ∃ i : Fin n, torusInfDist M (x i) p.1 ≤ d

/-- Minimum `ℓ^∞` torus site distance from `p.1` to `{x i | i : Fin n}` (`0` when `n = 0`). -/
def plaqMinSiteDist {n : ℕ} (M : ℕ) (x : Fin n → Site4D (cube4 M))
    (p : Plaquette4D (cube4 M)) : ℕ :=
  if hn : 0 < n then
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    Finset.univ.inf' Finset.univ_nonempty (fun i : Fin n ↦ torusInfDist M (x i) p.1)
  else 0

/-- Shell of plaquettes at exact minimum `ℓ^∞` site distance `d` from `x : Fin n → Site4D (cube4 M)`
    (empty when `n = 0`). -/
def plaqDistShell {n : ℕ} (M : ℕ) [NeZero M] (x : Fin n → Site4D (cube4 M)) (d : ℕ) :
    Finset (Plaquette4D (cube4 M)) := by
  classical
  exact if 0 < n then
    Finset.univ.filter (fun p ↦ plaqMinSiteDist M x p = d)
  else ∅

/-- **`QCCD3a` (`plaqDistShell_card_le_and_duhamelCov_sum_le` — zero open hypotheses):**
    1. **Torus-volume-free shell cardinality:** For every `M` (`[NeZero M]`), `n : ℕ`,
       `x : Fin n → Site4D (cube4 M)`, and `d : ℕ`,
       `(plaqDistShell M x d).card ≤ 6 * n * (2 * d + 1) ^ 4` (**strictly independent of `M`**!);
    2. **Universal shell summability:**
       `Summable (fun d : ℕ ↦ ((2 * d + 1 : ℕ) : ℝ) ^ 4 / ((d + 1 : ℕ) : ℝ) ^ 6)`;
    3. **`M^4`-free Duhamel plaquette covariance bound:** Whenever `0 < n` and
       `|duhamelActionCovPair μ A₀ A₁ Ψ (Y_p p) t| ≤
         ε_cov / ((plaqMinSiteDist M x p + 1 : ℕ) : ℝ) ^ 6` for `t ∈ Set.Icc 0 1` (`0 ≤ ε_cov`),
       `|∫ t in (0 : ℝ)..1, ∑ p : Plaquette4D (cube4 M), duhamelActionCovPair μ A₀ A₁ Ψ (Y_p p) t|
         ≤ 6 * (n : ℝ) *
           (∑' d : ℕ, ((2 * d + 1 : ℕ) : ℝ) ^ 4 / ((d + 1 : ℕ) : ℝ) ^ 6) * ε_cov`. -/
theorem plaqDistShell_card_le_and_duhamelCov_sum_le :
    (∀ {n M : ℕ} [NeZero M] (x : Fin n → Site4D (cube4 M)) (d : ℕ),
      (plaqDistShell M x d).card ≤ 6 * n * (2 * d + 1) ^ 4) ∧
    Summable (fun d : ℕ ↦ ((2 * d + 1 : ℕ) : ℝ) ^ 4 / ((d + 1 : ℕ) : ℝ) ^ 6) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
      (A₀ A₁ Ψ : Ω → ℝ)
      {n M : ℕ} [NeZero M] (_hn : 0 < n) (x : Fin n → Site4D (cube4 M))
      (Y_p : Plaquette4D (cube4 M) → Ω → ℝ)
      {ε_cov : ℝ} (_hε_nn : 0 ≤ ε_cov),
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p : Plaquette4D (cube4 M),
        |duhamelActionCovPair μ A₀ A₁ Ψ (Y_p p) t| ≤
          ε_cov / ((plaqMinSiteDist M x p + 1 : ℕ) : ℝ) ^ 6) →
      |∫ t in (0 : ℝ)..1, ∑ p : Plaquette4D (cube4 M),
          duhamelActionCovPair μ A₀ A₁ Ψ (Y_p p) t| ≤
        6 * (n : ℝ) *
          (∑' d : ℕ, ((2 * d + 1 : ℕ) : ℝ) ^ 4 / ((d + 1 : ℕ) : ℝ) ^ 6) * ε_cov) := by
  -- Part 1: `(plaqDistShell M x d).card ≤ 6 * n * (2 * d + 1) ^ 4`
  have hshell_card : ∀ {n M : ℕ} [NeZero M] (x : Fin n → Site4D (cube4 M)) (d : ℕ),
      (plaqDistShell M x d).card ≤ 6 * n * (2 * d + 1) ^ 4 := by
    intro n M _ x d
    classical
    unfold plaqDistShell
    split_ifs with hn
    · let stepCoord : ∀ {N_μ : ℕ}, ZMod N_μ → Fin (2 * d + 1) → ZMod N_μ := fun {N_μ} z₀ t ↦
        if t.1 ≤ d then z₀ + (t.1 : ZMod N_μ) else z₀ - ((t.1 - d : ℕ) : ZMod N_μ)
      let ShellParam :=
        {pq : Fin 4 × Fin 4 // pq.1 < pq.2} × Fin n × (Fin 4 → Fin (2 * d + 1))
      let mkShell : ShellParam → Plaquette4D (cube4 M) := fun ⟨pq, i, c_fn⟩ ↦
        (fun μ ↦ stepCoord (x i μ) (c_fn μ), pq)
      have hsub : Finset.univ.filter (fun p ↦ plaqMinSiteDist M x p = d) ⊆
          Finset.univ.image mkShell := by
        intro p hp
        have hmin_eq : plaqMinSiteDist M x p = d := (Finset.mem_filter.mp hp).2
        unfold plaqMinSiteDist at hmin_eq
        simp only [hn, ↓reduceDIte] at hmin_eq
        have hne_fin : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        obtain ⟨i₀, _, hi₀_eq⟩ :=
          Finset.exists_mem_eq_inf' hne_fin (fun i : Fin n ↦ torusInfDist M (x i) p.1)
        rw [hmin_eq] at hi₀_eq
        have hcoord_le : ∀ μ : Fin 4,
            min ((x i₀ μ - p.1 μ).val) ((p.1 μ - x i₀ μ).val) ≤ d := fun μ ↦ by
          have hle : Finset.univ.sup
              (fun ν : Fin 4 ↦ min ((x i₀ ν - p.1 ν).val) ((p.1 ν - x i₀ ν).val)) ≤ d := by
            change torusInfDist M (x i₀) p.1 ≤ d
            omega
          exact (Finset.le_sup (f := fun ν : Fin 4 ↦
            min ((x i₀ ν - p.1 ν).val) ((p.1 ν - x i₀ ν).val)) (Finset.mem_univ μ)).trans hle
        have hex_t : ∀ μ : Fin 4, ∃ t : Fin (2 * d + 1), stepCoord (x i₀ μ) t = p.1 μ := fun μ ↦ by
          have hm := hcoord_le μ
          by_cases hpos : (p.1 μ - x i₀ μ).val ≤ d
          · refine ⟨⟨(p.1 μ - x i₀ μ).val, by omega⟩, ?_⟩
            dsimp only [stepCoord]
            simp only [hpos, ↓reduceIte, ZMod.natCast_zmod_val, add_sub_cancel]
          · have hneg : (x i₀ μ - p.1 μ).val ≤ d := by omega
            have hne0 : (x i₀ μ - p.1 μ).val ≠ 0 := by
              intro h0
              have heq_z : x i₀ μ = p.1 μ := sub_eq_zero.mp (by
                rw [← ZMod.natCast_zmod_val (x i₀ μ - p.1 μ), h0, Nat.cast_zero])
              rw [heq_z, sub_self, ZMod.val_zero] at hpos
              exact hpos (Nat.zero_le d)
            refine ⟨⟨d + (x i₀ μ - p.1 μ).val, by omega⟩, ?_⟩
            dsimp only [stepCoord]
            have hnot_le : ¬ d + (x i₀ μ - p.1 μ).val ≤ d := by omega
            have hsub_d : d + (x i₀ μ - p.1 μ).val - d = (x i₀ μ - p.1 μ).val := by omega
            simp only [hnot_le, ↓reduceIte, hsub_d, ZMod.natCast_zmod_val, sub_sub_cancel]
        choose c_fn hc_fn using hex_t
        refine Finset.mem_image.mpr ⟨(p.2, i₀, c_fn), Finset.mem_univ _, ?_⟩
        rcases p with ⟨y, pq⟩
        dsimp only [mkShell]
        congr 1; funext μ; exact hc_fn μ
      have hcard_sp : Fintype.card ShellParam = 6 * n * (2 * d + 1) ^ 4 := by
        have hpl : Fintype.card {pq : Fin 4 × Fin 4 // pq.1 < pq.2} = 6 := by decide
        dsimp only [ShellParam]
        simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, hpl,
          Finset.prod_const, Finset.card_univ]
        ring
      calc (Finset.univ.filter (fun p ↦ plaqMinSiteDist M x p = d)).card
          ≤ (Finset.univ.image mkShell).card := Finset.card_le_card hsub
        _ ≤ (Finset.univ : Finset ShellParam).card := Finset.card_image_le
        _ = 6 * n * (2 * d + 1) ^ 4 := by rw [Finset.card_univ, hcard_sp]
    · simp
  -- Part 2: `Summable (fun d : ℕ ↦ (2 * d + 1)^4 / (d + 1)^6)`
  have hsum_shell : Summable (fun d : ℕ ↦ ((2 * d + 1 : ℕ) : ℝ) ^ 4 / ((d + 1 : ℕ) : ℝ) ^ 6) := by
    have hp2 : Summable (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ 2) := by
      simpa only [one_div] using Real.summable_nat_pow_inv.mpr one_lt_two
    have hp2_shift : Summable (fun d : ℕ ↦ (1 : ℝ) / ((d + 1 : ℕ) : ℝ) ^ 2) :=
      hp2.comp_injective (add_left_injective 1)
    refine Summable.of_nonneg_of_le (fun d ↦ by positivity) (fun d ↦ ?_) (hp2_shift.mul_left 16)
    have hd_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
    have h2d : ((2 * d + 1 : ℕ) : ℝ) ≤ 2 * ((d + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hpow4 : ((2 * d + 1 : ℕ) : ℝ) ^ 4 ≤ 16 * ((d + 1 : ℕ) : ℝ) ^ 4 := by
      calc ((2 * d + 1 : ℕ) : ℝ) ^ 4
          ≤ (2 * ((d + 1 : ℕ) : ℝ)) ^ 4 := pow_le_pow_left₀ (by positivity) h2d 4
        _ = 16 * ((d + 1 : ℕ) : ℝ) ^ 4 := by ring
    calc ((2 * d + 1 : ℕ) : ℝ) ^ 4 / ((d + 1 : ℕ) : ℝ) ^ 6
        ≤ (16 * ((d + 1 : ℕ) : ℝ) ^ 4) / ((d + 1 : ℕ) : ℝ) ^ 6 :=
          div_le_div_of_nonneg_right hpow4 (by positivity)
      _ = 16 * ((1 : ℝ) / ((d + 1 : ℕ) : ℝ) ^ 2) := by
          field_simp [hd_pos.ne']
  refine ⟨hshell_card, hsum_shell, ?_⟩
  -- Part 3: Bound `|∫_0^1 ∑_p duhamelActionCovPair|` with zero `M^4` factor
  intro Ω _ μ A₀ A₁ Ψ n M _ hn x Y_p ε_cov hε_nn hcov_bd
  classical
  -- Pointwise bound at each `t ∈ [0, 1]`: `∑_p |Cov(p, t)| ≤ 6 * n * tsum * ε_cov`
  let S_inf : ℝ := ∑' d : ℕ, ((2 * d + 1 : ℕ) : ℝ) ^ 4 / ((d + 1 : ℕ) : ℝ) ^ 6
  have hpt_sum : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |∑ p : Plaquette4D (cube4 M), duhamelActionCovPair μ A₀ A₁ Ψ (Y_p p) t| ≤
        6 * (n : ℝ) * S_inf * ε_cov := by
    intro t ht
    have hmin_lt : ∀ p : Plaquette4D (cube4 M), plaqMinSiteDist M x p < M + 1 := fun p ↦ by
      unfold plaqMinSiteDist
      simp only [hn, ↓reduceDIte]
      have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      have h0 : Finset.univ.inf' Finset.univ_nonempty (fun i : Fin n ↦ torusInfDist M (x i) p.1) ≤
          torusInfDist M (x ⟨0, hn⟩) p.1 :=
        Finset.inf'_le _ (Finset.mem_univ (⟨0, hn⟩ : Fin n))
      have hM : torusInfDist M (x ⟨0, hn⟩) p.1 ≤ M := by
        unfold torusInfDist
        refine Finset.sup_le fun μ _ ↦ ?_
        have hlt : (x ⟨0, hn⟩ μ - p.1 μ).val < M := ZMod.val_lt (x ⟨0, hn⟩ μ - p.1 μ)
        exact (min_le_left _ _).trans hlt.le
      omega
    -- Partition `Finset.univ : Finset (Plaquette4D (cube4 M))` by `d ∈ Finset.range (M + 1)`
    have hbiU : (Finset.univ : Finset (Plaquette4D (cube4 M))) =
        (Finset.range (M + 1)).biUnion (plaqDistShell M x) := by
      ext p
      simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, true_iff]
      refine ⟨plaqMinSiteDist M x p, hmin_lt p, ?_⟩
      unfold plaqDistShell
      simp only [hn, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
    have hdisj : (Finset.range (M + 1) : Set ℕ).PairwiseDisjoint (plaqDistShell M x) := by
      intro d₁ _ d₂ _ hne
      change Disjoint (plaqDistShell M x d₁) (plaqDistShell M x d₂)
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      unfold plaqDistShell at hp₁ hp₂
      simp only [hn, ↓reduceIte, Finset.mem_filter] at hp₁ hp₂
      exact hne (hp₁.2.symm.trans hp₂.2)
    have h1 : |∑ p : Plaquette4D (cube4 M), duhamelActionCovPair μ A₀ A₁ Ψ (Y_p p) t| ≤
        ∑ p : Plaquette4D (cube4 M), |duhamelActionCovPair μ A₀ A₁ Ψ (Y_p p) t| :=
      Finset.abs_sum_le_sum_abs _ _
    have h2 : (∑ p : Plaquette4D (cube4 M), |duhamelActionCovPair μ A₀ A₁ Ψ (Y_p p) t|) ≤
        ∑ p ∈ Finset.univ, (ε_cov / ((plaqMinSiteDist M x p + 1 : ℕ) : ℝ) ^ 6) :=
      Finset.sum_le_sum fun p _ ↦ hcov_bd t ht p
    have h3 : (∑ p ∈ Finset.univ, (ε_cov / ((plaqMinSiteDist M x p + 1 : ℕ) : ℝ) ^ 6)) =
        ∑ d ∈ Finset.range (M + 1),
          ((plaqDistShell M x d).card : ℝ) * (ε_cov / ((d + 1 : ℕ) : ℝ) ^ 6) := by
      conv_lhs => rw [hbiU]
      rw [Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      have hcongr : ∀ p ∈ plaqDistShell M x d,
          ε_cov / ((plaqMinSiteDist M x p + 1 : ℕ) : ℝ) ^ 6 =
            ε_cov / ((d + 1 : ℕ) : ℝ) ^ 6 := by
        intro p hp
        unfold plaqDistShell at hp
        simp only [hn, ↓reduceIte, Finset.mem_filter] at hp
        rw [hp.2]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
    have h4 : (∑ d ∈ Finset.range (M + 1),
          ((plaqDistShell M x d).card : ℝ) * (ε_cov / ((d + 1 : ℕ) : ℝ) ^ 6)) ≤
        ∑ d ∈ Finset.range (M + 1),
          6 * (n : ℝ) * (((2 * d + 1 : ℕ) : ℝ) ^ 4 / ((d + 1 : ℕ) : ℝ) ^ 6) * ε_cov := by
      refine Finset.sum_le_sum fun d _ ↦ ?_
      have hc : ((plaqDistShell M x d).card : ℝ) ≤ 6 * (n : ℝ) * ((2 * d + 1 : ℕ) : ℝ) ^ 4 := by
        exact_mod_cast hshell_card x d
      have hpos : 0 ≤ ε_cov / ((d + 1 : ℕ) : ℝ) ^ 6 := div_nonneg hε_nn (by positivity)
      calc ((plaqDistShell M x d).card : ℝ) * (ε_cov / ((d + 1 : ℕ) : ℝ) ^ 6)
          ≤ (6 * (n : ℝ) * ((2 * d + 1 : ℕ) : ℝ) ^ 4) * (ε_cov / ((d + 1 : ℕ) : ℝ) ^ 6) :=
            mul_le_mul_of_nonneg_right hc hpos
        _ = 6 * (n : ℝ) * (((2 * d + 1 : ℕ) : ℝ) ^ 4 / ((d + 1 : ℕ) : ℝ) ^ 6) * ε_cov := by
            ring
    have h5 : (∑ d ∈ Finset.range (M + 1),
          (((2 * d + 1 : ℕ) : ℝ) ^ 4 / ((d + 1 : ℕ) : ℝ) ^ 6)) ≤ S_inf :=
      hsum_shell.sum_le_tsum (Finset.range (M + 1)) (fun _ _ ↦ by positivity)
    calc |∑ p : Plaquette4D (cube4 M), duhamelActionCovPair μ A₀ A₁ Ψ (Y_p p) t|
        ≤ ∑ d ∈ Finset.range (M + 1),
            6 * (n : ℝ) * (((2 * d + 1 : ℕ) : ℝ) ^ 4 / ((d + 1 : ℕ) : ℝ) ^ 6) * ε_cov :=
          (h1.trans h2).trans (h3.le.trans h4)
      _ = 6 * (n : ℝ) *
            (∑ d ∈ Finset.range (M + 1),
              ((2 * d + 1 : ℕ) : ℝ) ^ 4 / ((d + 1 : ℕ) : ℝ) ^ 6) * ε_cov := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ 6 * (n : ℝ) * S_inf * ε_cov :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h5 (by positivity)) hε_nn
  calc |∫ t in (0 : ℝ)..1, ∑ p : Plaquette4D (cube4 M), duhamelActionCovPair μ A₀ A₁ Ψ (Y_p p) t|
      = ‖∫ t in (0 : ℝ)..1,
          ∑ p : Plaquette4D (cube4 M), duhamelActionCovPair μ A₀ A₁ Ψ (Y_p p) t‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ (6 * (n : ℝ) * S_inf * ε_cov) * |(1 : ℝ) - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ by
          rw [Set.uIoc_of_le zero_le_one] at ht
          rw [Real.norm_eq_abs]
          exact hpt_sum t ⟨ht.1.le, ht.2⟩
    _ = 6 * (n : ℝ) * S_inf * ε_cov := by norm_num

/-- **`QCCD3b` (`goodEvent_relBox_condExpect_mul_le` — zero open hypotheses):**
    **`G_good`-Conditioned Relative-Box Collar Factorization (Eliminating `Set.univ` Collar
    Bounds):**
    Whenever `G_good` and `F_ext` depend only on exterior links `¬ relBoxLinkPred M L z₀ e`,
    `|relBoxCondExpect G s β M L z₀ Φ W| ≤ B_good` **only for `W ∈ G_good`** (`0 ≤ B_good`), and
    `|F_ext U * Φ U| ≤ M_sup` (`0 ≤ M_sup`):
    `|ymExpect4D G s β (cube4 M) (fun U ↦ F_ext U * Φ U)| ≤
      B_good * ymExpect4D G s β (cube4 M) (fun U ↦ |F_ext U|) +
        M_sup * ymExpect4D G s β (cube4 M) (G_goodᶜ.indicator (fun _ ↦ 1))`. -/
theorem goodEvent_relBox_condExpect_mul_le
    {G : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs_cont : Continuous s) (β : ℝ)
    {M L : ℕ} [NeZero M] (z₀ : Site4D (cube4 M))
    {G_good : Set (Link4D (cube4 M) → G)} (hG_meas : MeasurableSet G_good)
    (hG_ext : ∀ U₁ U₂ : Link4D (cube4 M) → G,
      (∀ e : Link4D (cube4 M), ¬ relBoxLinkPred M L z₀ e → U₁ e = U₂ e) →
        (U₁ ∈ G_good ↔ U₂ ∈ G_good))
    {F_ext Φ : (Link4D (cube4 M) → G) → ℝ}
    (hF_cont : Continuous F_ext) (hΦ_cont : Continuous Φ)
    (hF_ext : ∀ U₁ U₂ : Link4D (cube4 M) → G,
      (∀ e : Link4D (cube4 M), ¬ relBoxLinkPred M L z₀ e → U₁ e = U₂ e) →
        F_ext U₁ = F_ext U₂)
    {B_good M_sup : ℝ} (hB_nn : 0 ≤ B_good) (hM_nn : 0 ≤ M_sup)
    (hcond_good : ∀ W ∈ G_good, |relBoxCondExpect G s β M L z₀ Φ W| ≤ B_good)
    (hsup_le : ∀ U : Link4D (cube4 M) → G, |F_ext U * Φ U| ≤ M_sup) :
    |ymExpect4D G s β (cube4 M) (fun U ↦ F_ext U * Φ U)| ≤
      B_good * ymExpect4D G s β (cube4 M) (fun U ↦ |F_ext U|) +
        M_sup * ymExpect4D G s β (cube4 M) (G_goodᶜ.indicator (fun _ ↦ 1)) := by
  classical
  let P := relBoxLinkPred M L z₀
  let me := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Link4D (cube4 M) ↦ G) P
  let μ_in : Measure (Subtype P → G) := relBoxHaar G M L z₀
  let μ_out : Measure ({e // ¬ P e} → G) := Measure.pi (fun _ ↦ probHaar G)
  have : IsProbabilityMeasure μ_in := by unfold μ_in relBoxHaar; infer_instance
  have : IsProbabilityMeasure μ_out := by unfold μ_out; infer_instance
  have hmp : MeasurePreserving me.symm (μ_in.prod μ_out) (linkHaar4D G (cube4 M)) := by
    have h := MeasureTheory.measurePreserving_piEquivPiSubtypeProd
      (fun _ : Link4D (cube4 M) ↦ probHaar G) P
    simpa only [linkHaar4D, μ_in, relBoxHaar, μ_out, me] using h.symm
  let liftOut : ({e // ¬ P e} → G) → (Link4D (cube4 M) → G) :=
    fun w_out ↦ me.symm (fun _ ↦ 1, w_out)
  have hsymm_c : Continuous me.symm :=
    continuous_pi fun e ↦ by
      by_cases he : P e
      · have h1 : (fun p : (Subtype P → G) × ({e // ¬ P e} → G) ↦ me.symm p e) =
            fun p ↦ p.1 ⟨e, he⟩ := funext fun p ↦ by
          simp [me, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, he]
        rw [h1]; exact (continuous_apply (⟨e, he⟩ : Subtype P)).comp continuous_fst
      · have h2 : (fun p : (Subtype P → G) × ({e // ¬ P e} → G) ↦ me.symm p e) =
            fun p ↦ p.2 ⟨e, he⟩ := funext fun p ↦ by
          simp [me, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, he]
        rw [h2]; exact (continuous_apply (⟨e, he⟩ : {e // ¬ P e})).comp continuous_snd
  have hme_patch : ∀ (u_in : Subtype P → G) (w_out : {e // ¬ P e} → G),
      me.symm (u_in, w_out) = patchRelBoxLinks M L z₀ u_in (liftOut w_out) := by
    intro u_in w_out; funext e
    by_cases he : P e <;>
      simp [me, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd,
        patchRelBoxLinks, liftOut, P, he]
  have hme_out : ∀ (u_in : Subtype P → G) (w_out : {e // ¬ P e} → G)
      (e : Link4D (cube4 M)), ¬ relBoxLinkPred M L z₀ e →
      me.symm (u_in, w_out) e = liftOut w_out e := by
    intro u_in w_out e he
    rw [hme_patch u_in w_out]
    simp only [patchRelBoxLinks, he, ↓reduceDIte]
  have hB_c := continuous_wilsonBoltzmann4D G (N := cube4 M) hs_cont β
  have hZ_pos := wilsonPartition4D_pos G hs_cont β (cube4 M)
  obtain ⟨u_bmax, _, hu_bmax⟩ :=
    isCompact_univ.exists_isMaxOn Set.univ_nonempty hB_c.continuousOn
  set B_w := wilsonBoltzmann4D s β u_bmax
  have hw_pos : ∀ U : Link4D (cube4 M) → G, 0 < wilsonBoltzmann4D s β U := fun _ ↦ Real.exp_pos _
  -- Integrability helper on `linkHaar4D G (cube4 M)`
  let g_good : (Link4D (cube4 M) → G) → ℝ :=
    fun U ↦ wilsonBoltzmann4D s β U * G_good.indicator (fun V ↦ F_ext V * Φ V) U
  let g_bad : (Link4D (cube4 M) → G) → ℝ :=
    fun U ↦ wilsonBoltzmann4D s β U * G_goodᶜ.indicator (fun V ↦ F_ext V * Φ V) U
  have hg_good_sm : StronglyMeasurable g_good :=
    hB_c.stronglyMeasurable.mul ((hF_cont.mul hΦ_cont).stronglyMeasurable.indicator hG_meas)
  have hg_bad_sm : StronglyMeasurable g_bad :=
    hB_c.stronglyMeasurable.mul ((hF_cont.mul hΦ_cont).stronglyMeasurable.indicator hG_meas.compl)
  have hg_good_int : Integrable g_good (linkHaar4D G (cube4 M)) :=
    Integrable.of_bound hg_good_sm.aestronglyMeasurable (B_w * M_sup)
      (Eventually.of_forall fun U ↦ by
        dsimp only [g_good]; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hw_pos U)]
        by_cases hU : U ∈ G_good
        · rw [Set.indicator_of_mem hU]
          exact mul_le_mul (hu_bmax (Set.mem_univ U)) (hsup_le U) (abs_nonneg _) (hw_pos _).le
        · rw [Set.indicator_of_notMem hU, abs_zero, mul_zero]
          exact mul_nonneg (hw_pos _).le hM_nn)
  have hg_bad_int : Integrable g_bad (linkHaar4D G (cube4 M)) :=
    Integrable.of_bound hg_bad_sm.aestronglyMeasurable (B_w * M_sup)
      (Eventually.of_forall fun U ↦ by
        dsimp only [g_bad]; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hw_pos U)]
        by_cases hU : U ∈ G_goodᶜ
        · rw [Set.indicator_of_mem hU]
          exact mul_le_mul (hu_bmax (Set.mem_univ U)) (hsup_le U) (abs_nonneg _) (hw_pos _).le
        · rw [Set.indicator_of_notMem hU, abs_zero, mul_zero]
          exact mul_nonneg (hw_pos _).le hM_nn)
  have hsplit_int :
      (∫ U, wilsonBoltzmann4D s β U * (F_ext U * Φ U) ∂(linkHaar4D G (cube4 M))) =
        (∫ U, g_good U ∂(linkHaar4D G (cube4 M))) +
          ∫ U, g_bad U ∂(linkHaar4D G (cube4 M)) := by
    rw [← integral_add hg_good_int hg_bad_int]
    refine integral_congr_ae (Eventually.of_forall fun U ↦ ?_)
    dsimp only [g_good, g_bad]
    by_cases hU : U ∈ G_good
    · have hUc : U ∉ G_goodᶜ := fun hc ↦ hc hU
      rw [Set.indicator_of_mem hU, Set.indicator_of_notMem hUc, mul_zero, add_zero]
    · rw [Set.indicator_of_notMem hU, Set.indicator_of_mem hU, mul_zero, zero_add]
  -- Bound the bad-event piece `|∫ g_bad| ≤ M_sup * ∫ wilsonBoltzmann4D * G_goodᶜ.indicator 1`
  have hind1_int : Integrable
      (fun U ↦ wilsonBoltzmann4D s β U * (M_sup * G_goodᶜ.indicator (fun _ ↦ (1 : ℝ)) U))
      (linkHaar4D G (cube4 M)) :=
    Integrable.of_bound
      (hB_c.stronglyMeasurable.mul
        (stronglyMeasurable_const.mul
          (stronglyMeasurable_const.indicator hG_meas.compl))).aestronglyMeasurable
      (B_w * M_sup)
      (Eventually.of_forall fun U ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hw_pos U)]
        by_cases hU : U ∈ G_goodᶜ
        · rw [Set.indicator_of_mem hU, mul_one, abs_of_nonneg hM_nn]
          exact mul_le_mul_of_nonneg_right (hu_bmax (Set.mem_univ U)) hM_nn
        · rw [Set.indicator_of_notMem hU, mul_zero, abs_zero, mul_zero]
          exact mul_nonneg (hw_pos _).le hM_nn)
  have hbad_le : |∫ U, g_bad U ∂(linkHaar4D G (cube4 M))| ≤
      M_sup * ∫ U, wilsonBoltzmann4D s β U * G_goodᶜ.indicator (fun _ ↦ (1 : ℝ)) U
        ∂(linkHaar4D G (cube4 M)) := by
    calc |∫ U, g_bad U ∂(linkHaar4D G (cube4 M))|
        ≤ ∫ U, |g_bad U| ∂(linkHaar4D G (cube4 M)) := by
            simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm g_bad
      _ ≤ ∫ U, wilsonBoltzmann4D s β U * (M_sup * G_goodᶜ.indicator (fun _ ↦ (1 : ℝ)) U)
            ∂(linkHaar4D G (cube4 M)) := by
          refine integral_mono hg_bad_int.abs hind1_int fun U ↦ ?_
          dsimp only [g_bad]; rw [abs_mul, abs_of_pos (hw_pos U)]
          by_cases hU : U ∈ G_goodᶜ
          · rw [Set.indicator_of_mem hU, Set.indicator_of_mem hU, mul_one]
            exact mul_le_mul_of_nonneg_left (hsup_le U) (hw_pos U).le
          · rw [Set.indicator_of_notMem hU, Set.indicator_of_notMem hU, abs_zero, mul_zero,
              mul_zero, mul_zero]
      _ = M_sup * ∫ U, wilsonBoltzmann4D s β U * G_goodᶜ.indicator (fun _ ↦ (1 : ℝ)) U
            ∂(linkHaar4D G (cube4 M)) := by
          have hpt : (fun U ↦ wilsonBoltzmann4D s β U *
                (M_sup * G_goodᶜ.indicator (fun _ ↦ (1 : ℝ)) U)) =
              fun U ↦ M_sup * (wilsonBoltzmann4D s β U * G_goodᶜ.indicator (fun _ ↦ (1 : ℝ)) U) :=
            funext fun _ ↦ by ring
          rw [hpt, integral_const_mul]
  -- Bound the good-event piece via `piEquivPiSubtypeProd` Fubini!
  have hden_pos : ∀ W : Link4D (cube4 M) → G,
      0 < relBoxCondPartition G s β M L z₀ W := fun W ↦ by
    have hp_c : Continuous (fun u_in : Subtype P → G ↦
        wilsonBoltzmann4D s β (patchRelBoxLinks M L z₀ u_in W)) :=
      hB_c.comp (continuous_pi fun e ↦ by
        unfold patchRelBoxLinks
        by_cases he : relBoxLinkPred M L z₀ e
        · simp only [he, ↓reduceDIte]
          exact continuous_apply (⟨e, he⟩ : Subtype (relBoxLinkPred M L z₀))
        · simp only [he, ↓reduceDIte]; exact continuous_const)
    obtain ⟨u_min, _, hu_min⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hp_c.continuousOn
    obtain ⟨u_top, _, hu_top⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hp_c.continuousOn
    have hint : Integrable
        (fun u_in ↦ wilsonBoltzmann4D s β (patchRelBoxLinks M L z₀ u_in W)) μ_in :=
      Integrable.of_bound hp_c.aestronglyMeasurable
        (wilsonBoltzmann4D s β (patchRelBoxLinks M L z₀ u_top W))
        (Eventually.of_forall fun u ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (hw_pos _)]; exact hu_top (Set.mem_univ u))
    have hle := integral_mono (integrable_const
      (wilsonBoltzmann4D s β (patchRelBoxLinks M L z₀ u_min W))) hint
      (fun u ↦ hu_min (Set.mem_univ u))
    rw [integral_const, probReal_univ, one_smul] at hle
    exact lt_of_lt_of_le (Real.exp_pos _) hle
  have hgood_le : |∫ U, g_good U ∂(linkHaar4D G (cube4 M))| ≤
      B_good * ∫ U, wilsonBoltzmann4D s β U * |F_ext U| ∂(linkHaar4D G (cube4 M)) := by
    have h1 := (hmp.integral_comp' (g := g_good)).symm
    have hg_prod_int : Integrable (fun p ↦ g_good (me.symm p)) (μ_in.prod μ_out) :=
      (hmp.integrable_comp_emb me.symm.measurableEmbedding).mpr hg_good_int
    have habs_F_c : Continuous (fun U ↦ wilsonBoltzmann4D s β U * |F_ext U|) :=
      hB_c.mul hF_cont.abs
    obtain ⟨u_fmax, _, hu_fmax⟩ :=
      isCompact_univ.exists_isMaxOn Set.univ_nonempty habs_F_c.continuousOn
    have habs_F_int : Integrable (fun U ↦ wilsonBoltzmann4D s β U * |F_ext U|)
        (linkHaar4D G (cube4 M)) :=
      Integrable.of_bound habs_F_c.aestronglyMeasurable
        (wilsonBoltzmann4D s β u_fmax * |F_ext u_fmax|)
        (Eventually.of_forall fun U ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw_pos U).le (abs_nonneg _))]
          exact hu_fmax (Set.mem_univ U))
    have habs_prod_int : Integrable
        (fun p ↦ wilsonBoltzmann4D s β (me.symm p) * |F_ext (me.symm p)|) (μ_in.prod μ_out) :=
      (hmp.integrable_comp_emb me.symm.measurableEmbedding).mpr habs_F_int
    have h2 := (hmp.integral_comp' (g := fun U ↦ wilsonBoltzmann4D s β U * |F_ext U|)).symm
    rw [h1, integral_prod_symm _ hg_prod_int, h2, integral_prod_symm _ habs_prod_int]
    -- Slice identity on `w_out`
    have hslice_eq : ∀ w_out : {e // ¬ P e} → G,
        (∫ u_in, g_good (me.symm (u_in, w_out)) ∂μ_in) =
          G_good.indicator F_ext (liftOut w_out) *
            (relBoxCondExpect G s β M L z₀ Φ (liftOut w_out) *
              relBoxCondPartition G s β M L z₀ (liftOut w_out)) := by
      intro w_out
      have hpt : ∀ u_in : Subtype P → G,
          g_good (me.symm (u_in, w_out)) =
            G_good.indicator F_ext (liftOut w_out) *
              (wilsonBoltzmann4D s β (patchRelBoxLinks M L z₀ u_in (liftOut w_out)) *
                Φ (patchRelBoxLinks M L z₀ u_in (liftOut w_out))) := by
        intro u_in
        dsimp only [g_good]
        have hmem := hG_ext (me.symm (u_in, w_out)) (liftOut w_out) (hme_out u_in w_out)
        have hFeq := hF_ext (me.symm (u_in, w_out)) (liftOut w_out) (hme_out u_in w_out)
        by_cases hw : liftOut w_out ∈ G_good
        · have hm : me.symm (u_in, w_out) ∈ G_good := hmem.mpr hw
          rw [Set.indicator_of_mem hm, Set.indicator_of_mem hw, hFeq, hme_patch u_in w_out]
          ring
        · have hm : me.symm (u_in, w_out) ∉ G_good := fun hc ↦ hw (hmem.mp hc)
          rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hw, mul_zero, zero_mul]
      simp_rw [hpt, integral_const_mul]
      congr 1
      unfold relBoxCondExpect
      exact (div_mul_cancel₀ _ (hden_pos (liftOut w_out)).ne').symm
    have hslice_rhs : ∀ w_out : {e // ¬ P e} → G,
        (∫ u_in, wilsonBoltzmann4D s β (me.symm (u_in, w_out)) *
            |F_ext (me.symm (u_in, w_out))| ∂μ_in) =
          |F_ext (liftOut w_out)| * relBoxCondPartition G s β M L z₀ (liftOut w_out) := by
      intro w_out
      have hpt : ∀ u_in : Subtype P → G,
          wilsonBoltzmann4D s β (me.symm (u_in, w_out)) * |F_ext (me.symm (u_in, w_out))| =
            |F_ext (liftOut w_out)| *
              wilsonBoltzmann4D s β (patchRelBoxLinks M L z₀ u_in (liftOut w_out)) := by
        intro u_in
        rw [hF_ext (me.symm (u_in, w_out)) (liftOut w_out) (hme_out u_in w_out),
          hme_patch u_in w_out, mul_comm]
      simp_rw [hpt, integral_const_mul]
      rfl
    have hint_lhs_w : Integrable
        (fun w_out ↦ |∫ u_in, g_good (me.symm (u_in, w_out)) ∂μ_in|) μ_out :=
      hg_prod_int.integral_prod_right.abs
    have hint_rhs_w : Integrable
        (fun w_out ↦ B_good * ∫ u_in, wilsonBoltzmann4D s β (me.symm (u_in, w_out)) *
          |F_ext (me.symm (u_in, w_out))| ∂μ_in) μ_out :=
      habs_prod_int.integral_prod_right.const_mul B_good
    calc |∫ w_out, (∫ u_in, g_good (me.symm (u_in, w_out)) ∂μ_in) ∂μ_out|
        ≤ ∫ w_out, |∫ u_in, g_good (me.symm (u_in, w_out)) ∂μ_in| ∂μ_out := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm
                (fun w_out ↦ ∫ u_in, g_good (me.symm (u_in, w_out)) ∂μ_in)
      _ ≤ ∫ w_out, B_good * (∫ u_in, wilsonBoltzmann4D s β (me.symm (u_in, w_out)) *
            |F_ext (me.symm (u_in, w_out))| ∂μ_in) ∂μ_out := by
          refine integral_mono hint_lhs_w hint_rhs_w fun w_out ↦ ?_
          change |∫ u_in, g_good (me.symm (u_in, w_out)) ∂μ_in| ≤
            B_good * ∫ u_in, wilsonBoltzmann4D s β (me.symm (u_in, w_out)) *
              |F_ext (me.symm (u_in, w_out))| ∂μ_in
          rw [hslice_eq w_out, hslice_rhs w_out]
          have hpart_pos := (hden_pos (liftOut w_out)).le
          by_cases hw : liftOut w_out ∈ G_good
          · rw [Set.indicator_of_mem hw, abs_mul, abs_mul, abs_of_nonneg hpart_pos]
            have hc_le := hcond_good (liftOut w_out) hw
            calc |F_ext (liftOut w_out)| *
                  (|relBoxCondExpect G s β M L z₀ Φ (liftOut w_out)| *
                    relBoxCondPartition G s β M L z₀ (liftOut w_out))
                = (|F_ext (liftOut w_out)| * relBoxCondPartition G s β M L z₀ (liftOut w_out)) *
                    |relBoxCondExpect G s β M L z₀ Φ (liftOut w_out)| := by ring
              _ ≤ (|F_ext (liftOut w_out)| * relBoxCondPartition G s β M L z₀ (liftOut w_out)) *
                    B_good :=
                  mul_le_mul_of_nonneg_left hc_le (mul_nonneg (abs_nonneg _) hpart_pos)
              _ = B_good * (|F_ext (liftOut w_out)| *
                    relBoxCondPartition G s β M L z₀ (liftOut w_out)) := by ring
          · rw [Set.indicator_of_notMem hw, zero_mul, abs_zero]
            exact mul_nonneg hB_nn (mul_nonneg (abs_nonneg _) hpart_pos)
      _ = B_good * ∫ w_out, (∫ u_in, wilsonBoltzmann4D s β (me.symm (u_in, w_out)) *
            |F_ext (me.symm (u_in, w_out))| ∂μ_in) ∂μ_out :=
          integral_const_mul B_good _
  unfold ymExpect4D
  rw [abs_div, abs_of_pos hZ_pos, hsplit_int]
  have hnum_le : |(∫ U, g_good U ∂(linkHaar4D G (cube4 M))) +
        ∫ U, g_bad U ∂(linkHaar4D G (cube4 M))| ≤
      B_good * (∫ U, wilsonBoltzmann4D s β U * |F_ext U| ∂(linkHaar4D G (cube4 M))) +
        M_sup * ∫ U, wilsonBoltzmann4D s β U * G_goodᶜ.indicator (fun _ ↦ (1 : ℝ)) U
          ∂(linkHaar4D G (cube4 M)) :=
    (abs_add_le _ _).trans (add_le_add hgood_le hbad_le)
  calc |(∫ U, g_good U ∂(linkHaar4D G (cube4 M))) + ∫ U, g_bad U ∂(linkHaar4D G (cube4 M))| /
        wilsonPartition4D G s β (cube4 M)
      ≤ (B_good * (∫ U, wilsonBoltzmann4D s β U * |F_ext U| ∂(linkHaar4D G (cube4 M))) +
          M_sup * ∫ U, wilsonBoltzmann4D s β U * G_goodᶜ.indicator (fun _ ↦ (1 : ℝ)) U
            ∂(linkHaar4D G (cube4 M))) /
          wilsonPartition4D G s β (cube4 M) :=
        div_le_div_of_nonneg_right hnum_le hZ_pos.le
    _ = B_good * ((∫ U, wilsonBoltzmann4D s β U * |F_ext U| ∂(linkHaar4D G (cube4 M))) /
          wilsonPartition4D G s β (cube4 M)) +
        M_sup * ((∫ U, wilsonBoltzmann4D s β U * G_goodᶜ.indicator (fun _ ↦ (1 : ℝ)) U
          ∂(linkHaar4D G (cube4 M))) /
          wilsonPartition4D G s β (cube4 M)) := by
        rw [add_div, mul_div_assoc, mul_div_assoc]

/-- **`QCCD3c` (`goodEvent_duhamelActionCovPair_split_le` — zero open hypotheses):**
    **`G_good`-Localized Connected Duhamel Action-Interpolation Covariance Split:**
    On any probability space `(Ω, μ)` with bounded measurable `A₀, A₁, X, Y` (`|X| ≤ B_X`,
    `|Y| ≤ B_Y`) and measurable good event `G_good : Set Ω`:
    `|duhamelActionCovPair μ A₀ A₁ X Y t| ≤
      |duhamelActionExpect μ A₀ A₁
        (G_good.indicator (fun ω ↦
          (X ω - duhamelActionExpect μ A₀ A₁ X t) *
            (Y ω - duhamelActionExpect μ A₀ A₁ Y t))) t| +
        4 * B_X * B_Y * duhamelActionExpect μ A₀ A₁ (G_goodᶜ.indicator (fun _ ↦ 1)) t`. -/
theorem goodEvent_duhamelActionCovPair_split_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {A₀ A₁ X Y : Ω → ℝ}
    (hA₀_m : AEStronglyMeasurable A₀ μ) (hA₁_m : AEStronglyMeasurable A₁ μ)
    (hX_m : AEStronglyMeasurable X μ) (hY_m : AEStronglyMeasurable Y μ)
    {B₀ B₁ B_X B_Y : ℝ}
    (hA₀_b : ∀ ω, |A₀ ω| ≤ B₀) (hA₁_b : ∀ ω, |A₁ ω| ≤ B₁)
    (hX_b : ∀ ω, |X ω| ≤ B_X) (hY_b : ∀ ω, |Y ω| ≤ B_Y)
    {G_good : Set Ω} (hG_meas : MeasurableSet G_good) (t : ℝ) :
    |duhamelActionCovPair μ A₀ A₁ X Y t| ≤
      |duhamelActionExpect μ A₀ A₁
        (G_good.indicator (fun ω ↦
          (X ω - duhamelActionExpect μ A₀ A₁ X t) *
            (Y ω - duhamelActionExpect μ A₀ A₁ Y t))) t| +
        4 * B_X * B_Y * duhamelActionExpect μ A₀ A₁ (G_goodᶜ.indicator (fun _ ↦ 1)) t := by
  obtain ⟨ω₀, -⟩ := MeasureTheory.nonempty_of_measure_ne_zero (μ := μ) (s := Set.univ)
    (by rw [measure_univ]; exact one_ne_zero)
  have hB₀_nn : 0 ≤ B₀ := (abs_nonneg (A₀ ω₀)).trans (hA₀_b ω₀)
  have hB₁_nn : 0 ≤ B₁ := (abs_nonneg (A₁ ω₀)).trans (hA₁_b ω₀)
  have hBX_nn : 0 ≤ B_X := (abs_nonneg (X ω₀)).trans (hX_b ω₀)
  have hBY_nn : 0 ≤ B_Y := (abs_nonneg (Y ω₀)).trans (hY_b ω₀)
  have hZ_pos :=
    (hasDerivAt_duhamelActionExpect_and_ftc μ hA₀_m hA₁_m hX_m hA₀_b hA₁_b hX_b).1 t
  let wt : Ω → ℝ := fun ω ↦ Real.exp ((1 - t) * A₀ ω + t * A₁ ω)
  have hwt_pos : ∀ ω, 0 < wt ω := fun _ ↦ Real.exp_pos _
  have hwt_m : AEStronglyMeasurable wt μ :=
    Real.continuous_exp.comp_aestronglyMeasurable
      ((hA₀_m.const_mul (1 - t)).add (hA₁_m.const_mul t))
  set C_wt : ℝ := Real.exp (B₀ + |t| * (B₁ + B₀))
  have hwt_le : ∀ ω, wt ω ≤ C_wt := fun ω ↦ by
    dsimp only [wt, C_wt]
    refine Real.exp_le_exp.mpr ?_
    have heq : (1 - t) * A₀ ω + t * A₁ ω = A₀ ω + t * (A₁ ω - A₀ ω) := by ring
    rw [heq]
    have h1 : A₀ ω ≤ B₀ := (le_abs_self _).trans (hA₀_b ω)
    have hΔ : |A₁ ω - A₀ ω| ≤ B₁ + B₀ := (abs_sub _ _).trans (add_le_add (hA₁_b ω) (hA₀_b ω))
    have h2 : t * (A₁ ω - A₀ ω) ≤ |t| * (B₁ + B₀) :=
      (le_abs_self _).trans ((abs_mul t _).trans_le (mul_le_mul_of_nonneg_left hΔ (abs_nonneg t)))
    linarith
  have hint_wt : ∀ {f : Ω → ℝ} {Bf : ℝ}, AEStronglyMeasurable f μ → 0 ≤ Bf →
      (∀ ω, |f ω| ≤ Bf) → Integrable (fun ω ↦ wt ω * f ω) μ := by
    intro f Bf hf_m hBf_nn hf_b
    refine (integrable_const (C_wt * Bf)).mono' (hwt_m.mul hf_m) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hwt_pos ω)]
    exact mul_le_mul (hwt_le ω) (hf_b ω) (abs_nonneg _) ((hwt_pos ω).le.trans (hwt_le ω))
  -- Bound `|mX| ≤ B_X` and `|mY| ≤ B_Y`
  have hexp_le : ∀ {f : Ω → ℝ} {Bf : ℝ}, AEStronglyMeasurable f μ → 0 ≤ Bf →
      (∀ ω, |f ω| ≤ Bf) → |duhamelActionExpect μ A₀ A₁ f t| ≤ Bf := by
    intro f Bf hf_m hBf_nn hf_b
    unfold duhamelActionExpect
    rw [abs_div, abs_of_pos hZ_pos, div_le_iff₀ hZ_pos]
    have h1 : |∫ ω, wt ω * f ω ∂μ| ≤ ∫ ω, |wt ω * f ω| ∂μ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun ω ↦ wt ω * f ω)
    have h2 : (∫ ω, |wt ω * f ω| ∂μ) ≤ ∫ ω, wt ω * Bf ∂μ := by
      refine integral_mono (hint_wt hf_m hBf_nn hf_b).abs
        (hint_wt aestronglyMeasurable_const hBf_nn fun _ ↦ by rw [abs_of_nonneg hBf_nn])
        fun ω ↦ ?_
      change |wt ω * f ω| ≤ wt ω * Bf
      rw [abs_mul, abs_of_pos (hwt_pos ω)]
      exact mul_le_mul_of_nonneg_left (hf_b ω) (hwt_pos ω).le
    have h3 : (∫ ω, wt ω * Bf ∂μ) = Bf * duhamelActionPartition μ A₀ A₁ t := by
      have hpt : (fun ω ↦ wt ω * Bf) = fun ω ↦ Bf * wt ω := funext fun _ ↦ mul_comm _ _
      rw [hpt, integral_const_mul]; rfl
    exact (h1.trans h2).trans_eq h3
  set mX := duhamelActionExpect μ A₀ A₁ X t
  set mY := duhamelActionExpect μ A₀ A₁ Y t
  have hmX_le : |mX| ≤ B_X := hexp_le hX_m hBX_nn hX_b
  have hmY_le : |mY| ≤ B_Y := hexp_le hY_m hBY_nn hY_b
  let H_prod : Ω → ℝ := fun ω ↦ (X ω - mX) * (Y ω - mY)
  have hH_m : AEStronglyMeasurable H_prod μ :=
    (hX_m.sub aestronglyMeasurable_const).mul (hY_m.sub aestronglyMeasurable_const)
  have hH_le : ∀ ω, |H_prod ω| ≤ 4 * B_X * B_Y := fun ω ↦ by
    dsimp only [H_prod]; rw [abs_mul]
    have hx : |X ω - mX| ≤ 2 * B_X := by
      have h := abs_sub (X ω) mX; linarith [hX_b ω]
    have hy : |Y ω - mY| ≤ 2 * B_Y := by
      have h := abs_sub (Y ω) mY; linarith [hY_b ω]
    calc |X ω - mX| * |Y ω - mY|
        ≤ (2 * B_X) * (2 * B_Y) := mul_le_mul hx hy (abs_nonneg _) (by positivity)
      _ = 4 * B_X * B_Y := by ring
  have h4_nn : 0 ≤ 4 * B_X * B_Y := by positivity
  have hi_good := hint_wt (f := G_good.indicator H_prod) (hH_m.indicator hG_meas) h4_nn fun ω ↦ by
    by_cases hω : ω ∈ G_good
    · rw [Set.indicator_of_mem hω]; exact hH_le ω
    · rw [Set.indicator_of_notMem hω, abs_zero]; exact h4_nn
  have hi_bad := hint_wt (f := G_goodᶜ.indicator H_prod) (hH_m.indicator hG_meas.compl)
      h4_nn fun ω ↦ by
    by_cases hω : ω ∈ G_goodᶜ
    · rw [Set.indicator_of_mem hω]; exact hH_le ω
    · rw [Set.indicator_of_notMem hω, abs_zero]; exact h4_nn
  have hi_ind1 := hint_wt (f := fun ω ↦ 4 * B_X * B_Y * G_goodᶜ.indicator (fun _ ↦ (1 : ℝ)) ω)
      (aestronglyMeasurable_const.mul
        ((aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : Ω ↦ (1 : ℝ)) μ).indicator
          hG_meas.compl))
      h4_nn fun ω ↦ by
    by_cases hω : ω ∈ G_goodᶜ
    · rw [Set.indicator_of_mem hω, mul_one, abs_of_nonneg h4_nn]
    · rw [Set.indicator_of_notMem hω, mul_zero, abs_zero]; exact h4_nn
  have hsplit : (∫ ω, wt ω * H_prod ω ∂μ) =
      (∫ ω, wt ω * G_good.indicator H_prod ω ∂μ) +
        ∫ ω, wt ω * G_goodᶜ.indicator H_prod ω ∂μ := by
    rw [← integral_add hi_good hi_bad]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    change wt ω * H_prod ω =
      wt ω * G_good.indicator H_prod ω + wt ω * G_goodᶜ.indicator H_prod ω
    by_cases hω : ω ∈ G_good
    · have hωc : ω ∉ G_goodᶜ := fun hc ↦ hc hω
      rw [Set.indicator_of_mem hω, Set.indicator_of_notMem hωc, mul_zero, add_zero]
    · rw [Set.indicator_of_notMem hω, Set.indicator_of_mem hω, mul_zero, zero_add]
  have hbad_le : |∫ ω, wt ω * G_goodᶜ.indicator H_prod ω ∂μ| ≤
      4 * B_X * B_Y * ∫ ω, wt ω * G_goodᶜ.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ := by
    calc |∫ ω, wt ω * G_goodᶜ.indicator H_prod ω ∂μ|
        ≤ ∫ ω, |wt ω * G_goodᶜ.indicator H_prod ω| ∂μ := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun ω ↦ wt ω * G_goodᶜ.indicator H_prod ω)
      _ ≤ ∫ ω, wt ω * (4 * B_X * B_Y * G_goodᶜ.indicator (fun _ ↦ (1 : ℝ)) ω) ∂μ := by
          refine integral_mono hi_bad.abs hi_ind1 fun ω ↦ ?_
          dsimp only; rw [abs_mul, abs_of_pos (hwt_pos ω)]
          by_cases hω : ω ∈ G_goodᶜ
          · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, mul_one]
            exact mul_le_mul_of_nonneg_left (hH_le ω) (hwt_pos ω).le
          · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω, abs_zero, mul_zero,
              mul_zero, mul_zero]
      _ = 4 * B_X * B_Y * ∫ ω, wt ω * G_goodᶜ.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ := by
          have hpt : (fun ω ↦ wt ω * (4 * B_X * B_Y * G_goodᶜ.indicator (fun _ ↦ (1 : ℝ)) ω)) =
              fun ω ↦ 4 * B_X * B_Y * (wt ω * G_goodᶜ.indicator (fun _ ↦ (1 : ℝ)) ω) :=
            funext fun _ ↦ by ring
          rw [hpt, integral_const_mul]
  unfold duhamelActionCovPair duhamelActionExpect
  change |(∫ ω, wt ω * H_prod ω ∂μ) / duhamelActionPartition μ A₀ A₁ t| ≤
    |(∫ ω, wt ω * G_good.indicator H_prod ω ∂μ) / duhamelActionPartition μ A₀ A₁ t| +
      4 * B_X * B_Y *
        ((∫ ω, wt ω * G_goodᶜ.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ) /
          duhamelActionPartition μ A₀ A₁ t)
  rw [abs_div, abs_div, abs_of_pos hZ_pos, hsplit]
  have hnum_le := (abs_add_le
    (∫ ω, wt ω * G_good.indicator H_prod ω ∂μ)
    (∫ ω, wt ω * G_goodᶜ.indicator H_prod ω ∂μ)).trans (add_le_add le_rfl hbad_le)
  calc |(∫ ω, wt ω * G_good.indicator H_prod ω ∂μ) +
        ∫ ω, wt ω * G_goodᶜ.indicator H_prod ω ∂μ| / duhamelActionPartition μ A₀ A₁ t
      ≤ (|∫ ω, wt ω * G_good.indicator H_prod ω ∂μ| +
          4 * B_X * B_Y * ∫ ω, wt ω * G_goodᶜ.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ) /
          duhamelActionPartition μ A₀ A₁ t :=
        div_le_div_of_nonneg_right hnum_le hZ_pos.le
    _ = |∫ ω, wt ω * G_good.indicator H_prod ω ∂μ| / duhamelActionPartition μ A₀ A₁ t +
          4 * B_X * B_Y *
            ((∫ ω, wt ω * G_goodᶜ.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ) /
              duhamelActionPartition μ A₀ A₁ t) := by
        rw [add_div, mul_div_assoc]

end PlaqDistShellAndSummableDuhamelCov

/-!
## Section 4 (`QCCD4`): Unified Stage-G Synthesis Weld into `Layer3AQuotientTransferContract`
-/

section UnifiedStageGLayer3AWeld

/-- **`QCCD4a` (`quotient_layer3A_of_s_tamed_collar_and_shell_plaqCov`):**
    Combines `QCCD1a` (discharging Bridge I identically with `0 = 0` whenever
    `∀ z : π_G.ker, z = 1`, covering all `10` simply-connected families including chiral
    `Spin(4k)`), `QCCD3a` (`M^4`-free `(d + 1) ^ (-6)` shell-summable Bridge-II Duhamel plaquette
    covariance), and `QSIB4a` into the exact `Layer3AQuotientTransferContract` conclusion at
    `Δβ_1loop = hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin`. -/
theorem quotient_layer3A_of_s_tamed_collar_and_shell_plaqCov
    {G_sc G : Type}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc] [SimplyConnectedSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (π_G : G_sc →* G) (π : G_sc →* carrierRange L)
    (hπG_cont : Continuous π_G) (hπG_surj : Function.Surjective π_G)
    (hπG_cent : π_G.ker ≤ Subgroup.center G_sc) (hπG_ker_fin : (π_G.ker : Set G_sc).Finite)
    (hπG_haar : Measure.map π_G (probHaar G_sc) = probHaar G)
    (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π)
    (hπ_cent : π.ker ≤ Subgroup.center G_sc) (hπ_ker_fin : (π.ker : Set G_sc).Finite)
    (hπ_haar : Measure.map π (probHaar G_sc) = probHaar (carrierRange L))
    (hcompat : ∀ u : G_sc, π u = carrierOnto L (π_G u))
    (hshell_twoBridge :
      let Δβ_1loop := hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin
      let iFinKerG : Fintype π_G.ker := hπG_ker_fin.fintype
      let δ_Z := @centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G iFinKerG
      ∀ {ℓ_conf : ℝ}, 0 < ℓ_conf → ∀ {M₁ : ℕ} [NeZero M₁]
        {β_cross : ℝ}, 2 * oneLoopBetaSlope4D G L ≤ β_cross →
        ∀ {δβ : ℕ → ℝ}, (∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m) →
        Tendsto δβ atTop (𝓝 0) →
        ∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
        (∀ m : ℕ,
          swapDefect4D G_sc F_sc.wilsonPlaq
            (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m + Δβ_1loop)
            (dyadicConfBase M₁ m) ≤ 1 / 80) →
        ∃ (L_box : ℕ) (α_seq : ℕ → ℝ),
          ((∃ z : π_G.ker, z ≠ 1) →
            ∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ {δ : ℝ}, 0 < δ →
              ∃ ε_col : ℕ → ℝ, Tendsto ε_col atTop (𝓝 0) ∧
                ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
                  y ∈ ballN n
                    ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
                  let β_G := twoLoopBetaSchedule G L β_cross δβ
                  let a_m := twoLoopSpacing ℓ_conf M₁ m
                  let N_m := twoLoopTorusSide M₁ K m
                  let s_tamed :=
                    @sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G iFinKerG
                      L.carrier.wilsonPlaq (β_G m) (α_seq m)
                  let Z_G := canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m
                  |siteCorr L.carrier.wilsonPlaq (β_G m) (cube4 N_m) a_m
                      (rescaledCubeField L.carrier Z_G (β_G m) (cube4 N_m)) n y -
                    siteCorr s_tamed (β_G m) (cube4 N_m) a_m
                      (aff Z_G (fieldMean s_tamed (β_G m) (cube4 N_m)
                        (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
                        (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))) n y| ≤
                    48 * ((L_box + 1 : ℕ) : ℝ) ^ 3 * ε_col m +
                      |Z_G| ^ n * (6 * (L_box : ℝ) ^ 4 * (@Fintype.card π_G.ker iFinKerG : ℝ) *
                        Real.exp (-(freeAlphaSchedule δ_Z (twoLoopSpacing ℓ_conf M₁)
                          (4 * n) m * (δ_Z / 2))))) ∧
          (∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ {δ : ℝ}, 0 < δ →
            ∃ (ε_cov ε_op : ℕ → ℝ),
              (∀ m : ℕ, 0 ≤ ε_cov m) ∧
              Tendsto ε_cov atTop (𝓝 0) ∧ Tendsto ε_op atTop (𝓝 0) ∧
              (∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
                y ∈ ballN n
                  ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
                let β_G := twoLoopBetaSchedule G L β_cross δβ
                let β_sc := killingCouplingRatio F_sc L * β_G m + Δβ_1loop
                let N_m := twoLoopTorusSide M₁ K m
                let a_m := twoLoopSpacing ℓ_conf M₁ m
                let s_tamed :=
                  @sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G iFinKerG
                    L.carrier.wilsonPlaq (β_G m) (α_seq m)
                let Z_G := canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m
                let φ_tamed : Site4D (cube4 N_m) → (Link4D (cube4 N_m) → G_sc) → ℝ :=
                  aff Z_G (fieldMean s_tamed (β_G m) (cube4 N_m)
                    (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
                    (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))
                let x_y : Fin n → Site4D (cube4 N_m) :=
                  fun i ↦ idxSite (cube4 N_m) (cellIdx a_m n y i)
                have : NeZero N_m := ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
                ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p : Plaquette4D (cube4 N_m),
                  |duhamelActionCovPair (linkHaar4D G_sc (cube4 N_m))
                    (wilsonAction4D F_sc.wilsonPlaq β_sc)
                    (wilsonAction4D s_tamed (β_G m))
                    (fun U ↦ ∏ i : Fin n, φ_tamed (x_y i) U)
                    (fun U ↦ @bridgeIIPlaqActionDiff G_sc G _ _ _ d_sc F_sc π_G iFinKerG
                      L.carrier.wilsonPlaq (β_G m) (α_seq m) β_sc
                      (plaquetteHolonomy4D U p)) t| ≤
                    ε_cov m / ((plaqMinSiteDist N_m x_y p + 1 : ℕ) : ℝ) ^ 6) ∧
              (∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
                y ∈ ballN n
                  ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
                let β_G := twoLoopBetaSchedule G L β_cross δβ
                let β_sc := killingCouplingRatio F_sc L * β_G m + Δβ_1loop
                let N_m := twoLoopTorusSide M₁ K m
                let a_m := twoLoopSpacing ℓ_conf M₁ m
                let s_tamed :=
                  @sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G iFinKerG
                    L.carrier.wilsonPlaq (β_G m) (α_seq m)
                let Z_G := canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m
                let Z_sc :=
                  killingAmplitudeRatio F_sc L *
                    canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m
                |siteCorr F_sc.wilsonPlaq β_sc (cube4 N_m) a_m
                    (aff Z_G (fieldMean s_tamed (β_G m) (cube4 N_m)
                      (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
                      (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))) n y -
                  siteCorr F_sc.wilsonPlaq β_sc (cube4 N_m) a_m
                    (faithfulRescaledCubeField F_sc Z_sc β_sc (cube4 N_m)) n y| ≤ ε_op m))) :
    ∃ Δβ_1loop : ℝ,
      ∀ {ℓ_conf : ℝ} (_hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
        {β_cross : ℝ} (_hβc : 2 * oneLoopBetaSlope4D G L ≤ β_cross)
        {δβ : ℕ → ℝ} (_hδ_lo : ∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m)
        (_hδ_zero : Tendsto δβ atTop (𝓝 0))
        (K : ℕ → ℕ) (_hK_top : Tendsto K atTop atTop)
        (_hcold_sc : ∀ m : ℕ,
          swapDefect4D G_sc F_sc.wilsonPlaq
            (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m + Δβ_1loop)
            (dyadicConfBase M₁ m) ≤ 1 / 80),
        let β_G := twoLoopBetaSchedule G L β_cross δβ
        let β_sc := fun m : ℕ ↦ killingCouplingRatio F_sc L * β_G m + Δβ_1loop
        let Z_sc := fun m : ℕ ↦
          killingAmplitudeRatio F_sc L *
            canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m
        ∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ {δ : ℝ}, 0 < δ →
          ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
            ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
              (∀ i : Fin n,
                euclidNormSq4 (y i) ≤
                  ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) ^ 2) →
              |siteCorr L.carrier.wilsonPlaq (β_G m)
                  (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
                  (rescaledCubeField L.carrier
                    (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
                    (β_G m) (cube4 (twoLoopTorusSide M₁ K m))) n y -
                siteCorr F_sc.wilsonPlaq (β_sc m)
                  (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
                  (faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m)
                    (cube4 (twoLoopTorusSide M₁ K m))) n y| ≤ ε_seq m := by
  refine quotient_layer3A_of_collar_multipole_and_duhamel_plaqCov L_sc F_sc L π_G π
    hπG_cont hπG_surj hπG_cent hπG_ker_fin hπG_haar
    hπ_cont hπ_surj hπ_cent hπ_ker_fin hπ_haar hcompat ?_
  intro _Δβ_let iFinKerG _δZ_let ℓ_conf hℓ M₁ iM₁ β_cross hβc δβ hδ_lo hδ_zero K hK_top hcold_sc
  have : NeZero M₁ := iM₁
  obtain ⟨L_box, α_seq, hbI_cond, hbII_shell⟩ :=
    hshell_twoBridge hℓ hβc hδ_lo hδ_zero K hK_top hcold_sc
  refine ⟨L_box, α_seq, fun ⦃n⦄ hn {δ} hδ ↦ ?_, fun ⦃n⦄ hn {δ} hδ ↦ ?_⟩
  · -- Bridge I: either `∃ z : π_G.ker, z ≠ 1` (`hbI_cond`) or `∀ z, z = 1` (`QCCD1a` gives `0`!)
    by_cases hnon : ∃ z : π_G.ker, z ≠ 1
    · exact hbI_cond hnon hn hδ
    · have htriv : ∀ z : π_G.ker, z = 1 := fun z ↦ by
        by_contra hzne; exact hnon ⟨z, hzne⟩
      have hzero_bI := (@piG_trivial_ker_sheetTamed_and_bridgeI_eq_zero G_sc G
        _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ d_sc F_sc L π_G hπG_cont hπG_haar iFinKerG htriv).2.2
      refine ⟨fun _ ↦ 0, tendsto_const_nhds, Eventually.of_forall fun m y _ _ ↦ ?_⟩
      have hN_nz : NeZero (twoLoopTorusSide M₁ K m) :=
        ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
      have heq := @hzero_bI (twoLoopBetaSchedule G L β_cross δβ m) (α_seq m)
        (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
        (twoLoopTorusSide M₁ K m) hN_nz (twoLoopSpacing ℓ_conf M₁ m) n y
      dsimp only at heq ⊢
      rw [heq, sub_self, abs_zero, mul_zero, zero_add]
      positivity
  · -- Bridge II: apply `QCCD3a` (`plaqDistShell_card_le_and_duhamelCov_sum_le`)!
    obtain ⟨ε_cov, ε_op, hε_cov_nn, hε_cov0, hε_op0, hcov_ev, hop_ev⟩ := hbII_shell hn hδ
    let S_inf : ℝ := ∑' d : ℕ, ((2 * d + 1 : ℕ) : ℝ) ^ 4 / ((d + 1 : ℕ) : ℝ) ^ 6
    let ε_duh : ℕ → ℝ := fun m ↦ 6 * (n : ℝ) * S_inf * ε_cov m
    have hε_duh0 : Tendsto ε_duh atTop (𝓝 0) := by
      have hm := hε_cov0.const_mul (6 * (n : ℝ) * S_inf)
      rwa [mul_zero] at hm
    refine ⟨ε_duh, ε_op, hε_duh0, hε_op0, ?_, hop_ev⟩
    have hn_pos : 0 < n := by omega
    filter_upwards [hcov_ev] with m hm_cov y hy_sh hy_bl
    let N_m := twoLoopTorusSide M₁ K m
    have hNm_nz : NeZero N_m := ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
    let a_m := twoLoopSpacing ℓ_conf M₁ m
    let β_Gm := twoLoopBetaSchedule G L β_cross δβ m
    let β_scm := killingCouplingRatio F_sc L * β_Gm +
      hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin
    let s_tamed := @sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G iFinKerG
      L.carrier.wilsonPlaq β_Gm (α_seq m)
    let Z_Gm := canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m
    let φ_tamed : Site4D (cube4 N_m) → (Link4D (cube4 N_m) → G_sc) → ℝ :=
      aff Z_Gm (fieldMean s_tamed β_Gm (cube4 N_m)
        (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
        (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))
    let x_y : Fin n → Site4D (cube4 N_m) := fun i ↦ idxSite (cube4 N_m) (cellIdx a_m n y i)
    exact plaqDistShell_card_le_and_duhamelCov_sum_le.2.2
      (Ω := Link4D (cube4 N_m) → G_sc)
      (linkHaar4D G_sc (cube4 N_m))
      (wilsonAction4D F_sc.wilsonPlaq β_scm)
      (wilsonAction4D s_tamed β_Gm)
      (fun U ↦ ∏ i : Fin n, φ_tamed (x_y i) U)
      hn_pos x_y
      (fun p U ↦ @bridgeIIPlaqActionDiff G_sc G _ _ _ d_sc F_sc π_G iFinKerG
        L.carrier.wilsonPlaq β_Gm (α_seq m) β_scm (plaquetteHolonomy4D U p))
      (hε_cov_nn m) (hm_cov y hy_sh hy_bl)

end UnifiedStageGLayer3AWeld

end

end Aperanton.QuotientCurvedCollarAndDuhamelClosure4D
