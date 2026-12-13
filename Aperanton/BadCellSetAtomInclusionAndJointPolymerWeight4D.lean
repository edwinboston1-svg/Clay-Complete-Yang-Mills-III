/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
import Aperanton.PlaquetteSetJointLargeFieldBound4D
import Aperanton.PlaquetteSetLargeFieldPerPlaquetteWeight4D

/-!
# Root 852 Bad-Cell Set 100-Atom Inclusion, Conditional Product Coupler Factorization,
# and Joint Exponential Bad-Cell Polymer Weight (`BadCellSetAtomInclusionAndJointPolymerWeight4D`)

## What this file proves

This module formalizes the bad-cell decomposition and multi-cell joint expectation bridge on the
`hoffB` proof line (`c4b82c19fd` Open Item 2), proved **with zero open analytic premises**:

1. **`BCSW1` (`CellPlaqSlot4D`, `CellBadAtom4D`, `card_cellPlaqSlot4D_and_atom4D`,
   `cellPlaqOfSlot`, `cellPlaqOfSlot_injective_and_mem_iff`, `cellSmoothWireBadEvent`,
   `cellAtomEvent`, `measurableSet_cellAtomEvent`,
   `cellBadStepEvent_eq_iUnion_and_badCellSet_indicator_le`):**
   - Decomposes Root 852's per-cell bad-step event `cellBadStepEvent L hNf δ_f δ_w z` at every
     coarse cell `z : Site4D Nc` as the **exact** union over `CellBadAtom4D := CellPlaqSlot4D ⊕
     Fin 4` (`Fintype.card CellBadAtom4D = 96 + 4 = 100`) of:
     - `96` fine-plaquette deficit events `{ (V, U) | δ_f ≤ d - s(U_{cellPlaqOfSlot z slot}) }`,
       where `(z, slot) ↦ cellPlaqOfSlot z slot` is **globally injective** across all coarse
       cells;
     - `4` cell-smooth block-coupler misalignment events `cellSmoothWireBadEvent L hNf δ_f δ_w z
       μ`
       (`(∀ q ∈ cellPlaqFinset z, d - s(U_q) < δ_f) ∧ δ_w ≤ d - s(L_0(z, μ)⁻¹ * V(z,
       μ))`), where
       `(z, μ) ↦ (z, μ) : Link4D Nc` is **globally injective** across all coarse cells.
   - Proves the `100 ^ B.card` choice-map indicator bound for any set `B : Finset (Site4D Nc)` of
     bad cells (`(⋂ z ∈ B, cellBadStepEvent z).indicator 1 ≤ ∑ c : B → CellBadAtom4D, ∏
     z : B,
     (cellAtomEvent z.1 (c z)).indicator 1`).

2. **`BCSW2` (`stapledBlockKer_linkSet_wire_misalignment_le`):**
   - **Exact conditional product factorization of `stapledBlockKer` across ANY set
     `K : Finset (Link4D Nc)` of coarse links (`PoC-24` `K2`)**: conditioned on any fine field `U`
     smooth (`< δ_f`) on the cells `ℓ.1` (`ℓ ∈ K`), `stapledBlockKer G s (a_ker * β₀) U`
     is an
     exact product measure over `Link4D Nc`, so the conditional `V`-integral of
     `∏ ℓ ∈ K, 1_{δ_w ≤ d - s(L_0(ℓ)⁻¹ * V ℓ)}` is bounded by
     `(C_wire * Real.exp (-((1 / 16 : ℝ) * a_ker * δ_w) * β₀)) ^ K.card` uniformly in `U`
     (with
     zero chessboard needed on the coupler variables!).

3. **`BCSW3` (`selectedPlaqFinset`, `selectedWireLinkFinset`,
   `card_selectedPlaqFinset_add_wire_eq`,
   `iterTowerExpect4D_badCellSet_reduction_and_joint_weight`):**
   - **Master Fubini reduction**: bounds `iterTowerExpect4D` of `(⋂ z ∈ B, cellBadStepEvent z)`
     for any `B : Finset (Site4D Nc)` by the `100 ^ B.card` choice sum of
     `p_wire ^ |K(c)| * wilsonProb4D { ∀ q ∈ S_plaq(c), δ_f ≤ d - s(U_q) }` with
     `|S_plaq(c)| + |K(c)| = |B|`.
   - **Exact `(96 * p_plaq + 4 * p_wire) ^ B.card` distributive collapse (`PoC-24` `K3`)**:
     whenever bare `wilsonProb4D` satisfies `wilsonProb4D {∀ q ∈ S, δ_f ≤ d - s(U_q)} ≤
     p_plaq ^ S.card` across all `S : Finset (Plaquette4D Nf)`, the `100 ^ B.card` choice sum
     collapses **with zero extra combinatorial factor** to
     `(96 * p_plaq + 4 * C_wire * Real.exp (-((1 / 16 : ℝ) * a_ker * δ_w) * β₀)) ^ B.card`!

4. **`BCSW4` (`cellOrbit01AndWireBadEvent`,
   `iterTowerExpect4D_orbit01AndWireBadCellSet_joint_weight_le`):**
   - **Direct unconditional Root-858 (`orbit_plaquetteSet_largeField_bound`) weld**: binds Root 858
     directly on boxes `Nc` with `Nc 2, Nc 3` even (`Nf = scaleBox4D 1 Nc`), proving with **zero**
     unproved premise that for every set `B : Finset (Site4D Nc)` of cells, the joint
     `iterTowerExpect4D` weight of the plane-`(0,1)` odd-`(2,3)` sub-plaquette (`4` per cell) +
     `4`-coupler cell-smooth bad event is at most
     `((4 * C_858 + 4 * C_wire) * Real.exp (-min (δ_f / 4) ((1 / 16 : ℝ) * a_ker * δ_w) *
     β₀)) ^
       B.card`.

5. **`BCSW5` (`iterTowerExpect4D_badCellSet_joint_weight_allClasses_le`):**
   - **Direct unconditional Root-863 (`simpleLie_plaquetteSet_largeField_perPlaquette_bound`) weld
     across ALL `24` plaquette classes + `4` couplers**: binds Root 863 directly into `BCSW3` on
     every even-side coarse box `Nc μ = 2 * n' μ` (`Nf = scaleBox4D 1 Nc`), proving with zero
     analytic premise that for every `1 ≤ β₀` and **every set `B : Finset (Site4D Nc)` of full
     `100`-atom Root-852 bad cells (`cellBadStepEvent`)**:
     `iterTowerExpect4D G L.carrier.wilsonPlaq (fun _ ↦ a_ker * β₀) β₀ Nc 1
       ((⋂ z ∈ B, cellBadStepEvent L (fun _ ↦ rfl) δ_f δ_w z).indicator 1) ≤
       (C_bad * Real.exp (-c_bad * β₀)) ^ B.card`!

## Domain of the theorems

Every theorem of this module acts on the one-step tower measure `iterTowerExpect4D G s
(fun _ ↦ a_ker * β₀) β₀ Nc 1` over `(Link4D Nc → G) × (Link4D Nf → G)`
(`Nf = scaleBox4D 1 Nc`) for a compact connected simple Lie group `(G, L)`:
`BCSW4` on boxes with `Nc 2, Nc 3` even, and `BCSW5` on boxes with all four coarse
sides `Nc μ = 2 * n' μ` even, bounding the joint expectation of any fixed finite set
`B : Finset (Site4D Nc)` of Root-852 bad cells.
GRADE AT ENTRY (2026-12-07, the desk; root 869).

WHAT IT PROVES, WITH NO ANALYTIC PREMISE, FOR ONE BLOCK STEP OF THE TOWER. It binds
iterTowerExpect4D and the tower's kernel stapledBlockKer.
(1) BCSW1 (card_cellPlaqSlot4D_and_atom4D, cellPlaqOfSlot_injective_and_mem_iff,
    cellBadStepEvent_eq_iUnion_and_badCellSet_indicator_le): a bad cell of root 852 has 100
    atoms: 96 fine plaquettes of its block with a deficit at least delta_f, and 4 coarse links
    whose kernel value is misaligned by at least delta_w while the cell's plaquettes are
    smooth. Plaquettes of different cells are different. The indicator of "every cell of B is
    bad" is at most the sum over the choices of one atom in each cell.
(2) BCSW2 (stapledBlockKer_linkSet_wire_misalignment_le): for a fine field that is smooth on
    the cells of a set K of coarse links, the integral over the coarse field of the kernel times
    the indicator that every link of K is misaligned is at most
    (C_wire exp(-(1/16) a_ker delta_w beta_0))^(card K), uniformly in the fine field. The
    kernel factorizes over the coarse links.
(3) BCSW3 (iterTowerExpect4D_badCellSet_reduction_and_joint_weight): the tower expectation of
    "every cell of B is bad" is at most the sum over the choices c of
    p_wire^(number of links chosen) times wilsonProb4D {the plaquettes chosen are rough}; and
    if every finite set S of plaquettes has the weight at most p_plaq^(card S), it is at most
    (96 p_plaq + 4 p_wire)^(card B).
(4) BCSW4 (iterTowerExpect4D_orbit01AndWireBadCellSet_joint_weight_le): with root 858, the
    bound for the 4 plaquettes of one reflection orbit in each cell and the 4 links.
(5) BCSW5 (iterTowerExpect4D_badCellSet_joint_weight_allClasses_le): with root 863, for ALL
    100 atoms: on every coarse box with even sides, at every beta_0 >= 1 and for every set B of
    cells, iterTowerExpect4D (one step) of the indicator that every cell of B is bad is at most
    (C_bad exp(-c_bad beta_0))^(card B), with C_bad = 96 C_863 + 4 C_wire and
    c_bad = min (delta_f / 96, a_ker delta_w / 16), both free of the box, of B and of beta_0.

THE DOMAIN OF ITS THEOREMS. One block step (the tower with one level) at the coupling beta_0
and the kernel sharpness a_ker beta_0, with 512 delta_f <= delta_w, on coarse boxes with even
sides. The bound is the weight of ONE given set of bad cells of that step; the sum over the
connected sets of cells and the steps below the top are the subject of the modules that
follow.

THE FORGED CONTROL ends LEAN_RC=1 at omega on the claim card CellBadAtom4D <= 50 (the module
proves 100). A twin with the bound 100 and the same script is compiled after the entry; its
record stands beside the probe.
-/

set_option autoImplicit false

namespace Aperanton.BadCellSetAtomInclusionAndJointPolymerWeight4D

open MeasureTheory Set Filter Topology Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SUNCompactSimpleLieGroup4D Aperanton.HotOrbitAndSoftBlock4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.CarrierSmallBallRate4D Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
open Aperanton.MonopoleFreeOpenCylinder4D Aperanton.PlaquetteChessboard4D
open Aperanton.EvenSideChessboard4D Aperanton.EvenBoxPlaquetteChessboard4D
open Aperanton.PlaquetteArrangementChessboardJointBound4D
open Aperanton.PlaquetteSetJointLargeFieldBound4D
open Aperanton.PlaquetteSetLargeFieldBoundAllClasses4D
open Aperanton.PlaquetteSetLargeFieldPerPlaquetteWeight4D
open Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D

noncomputable section

/-!
## Section 1 (`BCSW1`): 100-Atom Per-Cell Decomposition and `100 ^ |B|` Choice-Map Bound
-/

/-- The `96 = 16 × 6` intra-cell fine-plaquette slots `(ξ, pq)` of one `2^4` block cell. -/
abbrev CellPlaqSlot4D : Type :=
  (Fin 4 → Bool) × { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }

/-- The `100 = 96 + 4` elementary bad atoms of one coarse cell: either one of its `96` fine
    plaquettes or one of its `4` outgoing coarse block couplers. -/
abbrev CellBadAtom4D : Type :=
  CellPlaqSlot4D ⊕ Fin 4

/-- Exact cardinalities `|CellPlaqSlot4D| = 96` and `|CellBadAtom4D| = 100` (`PoC-24` `K1`). -/
theorem card_cellPlaqSlot4D_and_atom4D :
    Fintype.card CellPlaqSlot4D = 96 ∧ Fintype.card CellBadAtom4D = 100 := by
  decide

/-- Maps `(z, (ξ, pq))` to the fine plaquette `(blockSite4D z ξ, pq) : Plaquette4D Nf`. -/
def cellPlaqOfSlot {Nc Nf : Fin 4 → ℕ} (z : Site4D Nc) (slot : CellPlaqSlot4D) :
    Plaquette4D Nf :=
  (blockSite4D (Nf := Nf) z slot.1, slot.2)

/-- **`BCSW1a` (`cellPlaqOfSlot_injective` & `mem_cellPlaqFinset_iff_exists_slot`).**
    1. `(z, slot) ↦ cellPlaqOfSlot z slot` is **globally injective** on `Site4D Nc ×
       CellPlaqSlot4D`
       (distinct coarse cells own strictly disjoint `96`-plaquette stencils);
    2. `q ∈ cellPlaqFinset z ↔ ∃ slot, cellPlaqOfSlot z slot = q`. -/
theorem cellPlaqOfSlot_injective_and_mem_iff
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) :
    Function.Injective (fun p : Site4D Nc × CellPlaqSlot4D ↦
      cellPlaqOfSlot (Nf := Nf) p.1 p.2) ∧
    ∀ (z : Site4D Nc) (q : Plaquette4D Nf),
      q ∈ cellPlaqFinset (Nf := Nf) z ↔
        ∃ slot : CellPlaqSlot4D, cellPlaqOfSlot (Nf := Nf) z slot = q := by
  refine ⟨fun ⟨z₁, ξ₁, pq₁⟩ ⟨z₂, ξ₂, pq₂⟩ h ↦ ?_, fun z q ↦ ?_⟩
  · have h1 : blockSiteEquiv hNf (z₁, ξ₁) = blockSiteEquiv hNf (z₂, ξ₂) := (Prod.mk.inj
    h).1
    have h2 : pq₁ = pq₂ := (Prod.mk.inj h).2
    have hzx := (blockSiteEquiv hNf).injective h1
    exact Prod.ext (Prod.mk.inj hzx).1 (Prod.ext (Prod.mk.inj hzx).2 h2)
  · unfold cellPlaqFinset cellPlaqOfSlot
    simp only [Finset.mem_image, Finset.mem_univ, true_and]

/-- Cell-smooth coupler misalignment event on `(Link4D Nc → G) × (Link4D Nf → G)` at `(z, μ)`:
    all `96` fine plaquettes in `cellPlaqFinset z` have deficit `< δ_f`, while coarse coupler
    `V (z, μ)` has misalignment deficit `≥ δ_w` from `longTwoStep U (dblSite4D z) μ`. -/
def cellSmoothWireBadEvent
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (_hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (δ_f δ_w : ℝ) (z : Site4D Nc) (μ : Fin 4) :
    Set ((Link4D Nc → G) × (Link4D Nf → G)) :=
  { p |
    (∀ q ∈ cellPlaqFinset (Nf := Nf) z,
      (L.repDim : ℝ) - L.carrier.wilsonPlaq (plaquetteHolonomy4D p.2 q) < δ_f) ∧
    δ_w ≤ (L.repDim : ℝ) - L.carrier.wilsonPlaq
      ((longTwoStep p.2 (dblSite4D z) μ)⁻¹ * p.1 (z, μ)) }

/-- The `100` elementary atom events of coarse cell `z : Site4D Nc`. -/
def cellAtomEvent
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (δ_f δ_w : ℝ) (z : Site4D Nc) :
    CellBadAtom4D → Set ((Link4D Nc → G) × (Link4D Nf → G))
  | Sum.inl slot =>
      { p | δ_f ≤ (L.repDim : ℝ) -
        L.carrier.wilsonPlaq (plaquetteHolonomy4D p.2 (cellPlaqOfSlot (Nf := Nf) z slot)) }
  | Sum.inr μ =>
      cellSmoothWireBadEvent L hNf δ_f δ_w z μ

theorem measurableSet_cellAtomEvent
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (δ_f δ_w : ℝ) (z : Site4D Nc) (a : CellBadAtom4D) :
    MeasurableSet (cellAtomEvent L hNf δ_f δ_w z a) := by
  let s := L.carrier.wilsonPlaq
  have hs_c : Continuous s := L.carrier.continuous_wilsonPlaq
  cases a with
  | inl slot =>
      dsimp only [cellAtomEvent]
      have hc : Continuous (fun p : (Link4D Nc → G) × (Link4D Nf → G) ↦
          (L.repDim : ℝ) -
            s (plaquetteHolonomy4D p.2 (cellPlaqOfSlot (Nf := Nf) z slot))) :=
        continuous_const.sub
          (hs_c.comp ((continuous_plaquetteHolonomy4D G _).comp continuous_snd))
      exact isClosed_Ici.measurableSet.preimage hc.measurable
  | inr μ =>
      dsimp only [cellAtomEvent, cellSmoothWireBadEvent]
      have hsf_eq : { p : (Link4D Nc → G) × (Link4D Nf → G) |
            ∀ q ∈ cellPlaqFinset (Nf := Nf) z,
              (L.repDim : ℝ) - s (plaquetteHolonomy4D p.2 q) < δ_f } =
          ⋂ q ∈ cellPlaqFinset (Nf := Nf) z,
            { p : (Link4D Nc → G) × (Link4D Nf → G) |
              (L.repDim : ℝ) - s (plaquetteHolonomy4D p.2 q) < δ_f } := by
        ext p; simp
      have hsf_m : MeasurableSet { p : (Link4D Nc → G) × (Link4D Nf → G) |
          ∀ q ∈ cellPlaqFinset (Nf := Nf) z,
            (L.repDim : ℝ) - s (plaquetteHolonomy4D p.2 q) < δ_f } := by
        rw [hsf_eq]
        refine Finset.measurableSet_biInter _ fun q _ ↦ ?_
        have hc : Continuous (fun p : (Link4D Nc → G) × (Link4D Nf → G) ↦
            (L.repDim : ℝ) - s (plaquetteHolonomy4D p.2 q)) :=
          continuous_const.sub
            (hs_c.comp ((continuous_plaquetteHolonomy4D G q).comp continuous_snd))
        exact (isOpen_lt hc continuous_const).measurableSet
      unfold longTwoStep
      let e1 : Link4D Nf := (dblSite4D (Nf := Nf) z, μ)
      let e2 : Link4D Nf := (shiftSite4D (dblSite4D (Nf := Nf) z) μ, μ)
      have hwc : Continuous (fun p : (Link4D Nc → G) × (Link4D Nf → G) ↦
          (L.repDim : ℝ) - s (((p.2 e1 * p.2 e2)⁻¹) * p.1 (z, μ))) :=
        continuous_const.sub (hs_c.comp
          ((((continuous_apply e1).comp continuous_snd).mul
            ((continuous_apply e2).comp continuous_snd)).inv.mul
            ((continuous_apply (z, μ)).comp continuous_fst)))
      exact hsf_m.inter (isClosed_Ici.measurableSet.preimage hwc.measurable)

/-- **`BCSW1b` (`cellBadStepEvent_eq_iUnion_atoms` & `badCellSet_indicator_le_sum_atomChoices`).**
    1. Root 852's `cellBadStepEvent L hNf δ_f δ_w z` equals the **exact** union over the `100`
       atoms `a : CellBadAtom4D` of `cellAtomEvent L hNf δ_f δ_w z a`;
    2. For **every** set `B : Finset (Site4D Nc)` of bad cells, the joint indicator of
       `⋂ z ∈ B, cellBadStepEvent L hNf δ_f δ_w z` is bounded pointwise by the sum over all
       `100 ^ B.card` choice maps `c : B → CellBadAtom4D` of the product of atom indicators! -/
theorem cellBadStepEvent_eq_iUnion_and_badCellSet_indicator_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (δ_f δ_w : ℝ) :
    (∀ z : Site4D Nc,
      cellBadStepEvent L hNf δ_f δ_w z =
        ⋃ a : CellBadAtom4D, cellAtomEvent L hNf δ_f δ_w z a) ∧
    (∀ (B : Finset (Site4D Nc)) (p : (Link4D Nc → G) × (Link4D Nf → G)),
      (⋂ z ∈ B, cellBadStepEvent L hNf δ_f δ_w z).indicator (fun _ ↦ (1 : ℝ)) p ≤
        ∑ c : (B → CellBadAtom4D),
          ∏ z : B,
            (cellAtomEvent L hNf δ_f δ_w z.1 (c z)).indicator (fun _ ↦ (1 : ℝ)) p) := by
  have hmem_iff := (cellPlaqOfSlot_injective_and_mem_iff (Nc := Nc) (Nf := Nf) hNf).2
  have hunion : ∀ z : Site4D Nc,
      cellBadStepEvent L hNf δ_f δ_w z =
        ⋃ a : CellBadAtom4D, cellAtomEvent L hNf δ_f δ_w z a := fun z ↦ by
    ext p
    simp only [Set.mem_iUnion]
    constructor
    · intro hp
      by_cases hsf : ∀ q ∈ cellPlaqFinset (Nf := Nf) z,
          (L.repDim : ℝ) - L.carrier.wilsonPlaq (plaquetteHolonomy4D p.2 q) < δ_f
      · rcases hp with ⟨q, hq, hge⟩ | ⟨μ, hμ⟩
        · exact absurd hge (not_le.mpr (hsf q hq))
        · exact ⟨Sum.inr μ, hsf, hμ⟩
      · push Not at hsf
        obtain ⟨q, hq, hge⟩ := hsf
        obtain ⟨slot, rfl⟩ := (hmem_iff z q).mp hq
        exact ⟨Sum.inl slot, hge⟩
    · rintro ⟨slot | μ, ha⟩
      · exact Or.inl ⟨cellPlaqOfSlot z slot, (hmem_iff z _).mpr ⟨slot, rfl⟩, ha⟩
      · exact Or.inr ⟨μ, ha.2⟩
  refine ⟨hunion, fun B p ↦ ?_⟩
  rw [← Fintype.prod_sum (fun (z : B) (a : CellBadAtom4D) ↦
    (cellAtomEvent L hNf δ_f δ_w z.1 a).indicator (fun _ ↦ (1 : ℝ)) p)]
  have hind_nn : ∀ (z : Site4D Nc) (a : CellBadAtom4D),
      0 ≤ (cellAtomEvent L hNf δ_f δ_w z a).indicator (fun _ ↦ (1 : ℝ)) p := fun z a ↦ by
    by_cases h : p ∈ cellAtomEvent L hNf δ_f δ_w z a
    · rw [Set.indicator_of_mem h]; exact zero_le_one
    · rw [Set.indicator_of_notMem h]
  by_cases hp : p ∈ ⋂ z ∈ B, cellBadStepEvent L hNf δ_f δ_w z
  · rw [Set.indicator_of_mem hp]
    refine Finset.prod_induction _ (fun x : ℝ ↦ 1 ≤ x)
      (fun u v hu hv ↦ one_le_mul_of_one_le_of_one_le hu hv) le_rfl fun z _ ↦ ?_
    have hz_bad : p ∈ cellBadStepEvent L hNf δ_f δ_w z.1 := by
      simp only [Set.mem_iInter] at hp; exact hp z.1 z.2
    rw [hunion z.1, Set.mem_iUnion] at hz_bad
    obtain ⟨a₀, ha₀⟩ := hz_bad
    have hs0 := Finset.single_le_sum
      (f := fun a : CellBadAtom4D ↦
        (cellAtomEvent L hNf δ_f δ_w z.1 a).indicator (fun _ ↦ (1 : ℝ)) p)
      (fun a _ ↦ hind_nn z.1 a) (Finset.mem_univ a₀)
    rwa [Set.indicator_of_mem ha₀] at hs0
  · rw [Set.indicator_of_notMem hp]
    exact Finset.prod_nonneg fun z _ ↦ Finset.sum_nonneg fun a _ ↦ hind_nn z.1 a

/-!
## Section 2 (`BCSW2`): Exact Conditional Product Factorization of `stapledBlockKer` Across Any
   Coarse-Link Set `K : Finset (Link4D Nc)`
-/

section SingleLinkStapledHelpers

private lemma deficit_conj_eq_bcsw {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) (h u : G) :
    (d : ℝ) - charPlaq G R (h * u * h⁻¹) = (d : ℝ) - charPlaq G R u := by
  rw [charPlaq_conj G R h u]

private lemma deficit_conj_inv_eq_bcsw {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) (h u : G) :
    (d : ℝ) - charPlaq G R (h⁻¹ * u * h) = (d : ℝ) - charPlaq G R u := by
  have heq : h⁻¹ * u * h = h⁻¹ * u * (h⁻¹)⁻¹ := by group
  rw [heq, charPlaq_conj G R h⁻¹ u]

private lemma orientedPlaqHol4D_localCell_deficit_le_bcsw
    {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (R : ContUnitaryRep G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    {U : Link4D Nf → G} {z : Site4D Nc} {δ_f : ℝ}
    (hU_cell : ∀ q ∈ cellPlaqFinset (Nf := Nf) z,
      (d : ℝ) - charPlaq G R (plaquetteHolonomy4D U q) ≤ δ_f)
    (ξ : Fin 4 → Bool) {μ ν : Fin 4} (hne : μ ≠ ν) :
    (d : ℝ) -
      charPlaq G R (orientedPlaqHol4D U (blockSite4D (Nf := Nf) z ξ) μ ν) ≤ δ_f := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · let q₀ : Plaquette4D Nf := (blockSite4D (Nf := Nf) z ξ, ⟨(μ, ν), hlt⟩)
    have hmem : q₀ ∈ cellPlaqFinset (Nf := Nf) z :=
      Finset.mem_image.mpr ⟨(ξ, ⟨(μ, ν), hlt⟩), Finset.mem_univ _, rfl⟩
    exact hU_cell q₀ hmem
  · let q₁ : Plaquette4D Nf := (blockSite4D (Nf := Nf) z ξ, ⟨(ν, μ), hgt⟩)
    have hinv : orientedPlaqHol4D U (blockSite4D (Nf := Nf) z ξ) μ ν =
        (plaquetteHolonomy4D U q₁)⁻¹ := by
      unfold orientedPlaqHol4D plaquetteHolonomy4D; dsimp only [q₁]; group
    rw [hinv, charPlaq_inv G R]
    exact hU_cell q₁ (Finset.mem_image.mpr ⟨(ξ, ⟨(ν, μ), hgt⟩), Finset.mem_univ _,
      rfl⟩)

private lemma shiftSite4D_blockSite4D_false_bcsw {Nc Nf : Fin 4 → ℕ}
    (z : Site4D Nc) {ξ : Fin 4 → Bool} {ν : Fin 4} (hξ : ξ ν = false) :
    shiftSite4D (blockSite4D (Nf := Nf) z ξ) ν =
      blockSite4D (Nf := Nf) z (Function.update ξ ν true) := by
  funext ρ
  by_cases h : ρ = ν
  · subst h; simp [shiftSite4D, blockSite4D, fineOffset, boolStep, hξ]
  · simp [shiftSite4D, blockSite4D, fineOffset, h]

private lemma condStepSite_blockSite4D_false_bcsw {Nc Nf : Fin 4 → ℕ}
    (z : Site4D Nc) {ζ : Fin 4 → Bool} {ν : Fin 4} (b : Bool)
    (hb : b = true → ζ ν = false) :
    condStepSite (blockSite4D (Nf := Nf) z ζ) ν b =
      blockSite4D (Nf := Nf) z (Function.update ζ ν (b || ζ ν)) := by
  cases b
  · simp only [condStepSite, Bool.cond_false, Bool.false_or]
    have hupd : Function.update ζ ν (ζ ν) = ζ := Function.update_eq_self ν ζ
    rw [hupd]
  · dsimp only [condStepSite, Bool.cond_true, Bool.true_or]
    exact shiftSite4D_blockSite4D_false_bcsw z (hb rfl)

private lemma condStepSite_shift_shift_comm_bcsw {Nf : Fin 4 → ℕ}
    (y : Site4D Nf) (μ ν : Fin 4) (b : Bool) :
    condStepSite (shiftSite4D (shiftSite4D y μ) μ) ν b =
      shiftSite4D (shiftSite4D (condStepSite y ν b) μ) μ := by
  cases b
  · rfl
  · dsimp only [condStepSite, Bool.cond_true]
    funext α
    by_cases hμ : α = μ <;> by_cases hν : α = ν
    · subst hμ; subst hν; simp [shiftSite4D]
    · subst hμ; simp [shiftSite4D, hν]
    · subst hν; simp [shiftSite4D, hμ]
    · simp [shiftSite4D, hμ, hν]

private lemma shift2_dblSite4D_bcsw
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z : Site4D Nc) (μ : Fin 4) :
    shiftSite4D (shiftSite4D (dblSite4D (Nf := Nf) z) μ) μ =
      dblSite4D (Nf := Nf) (shiftSite4D z μ) := by
  funext ρ
  by_cases h : ρ = μ
  · subst h
    simp only [shiftSite4D, dblSite4D, Function.update_self]
    set s : ℕ := (z ρ).val + 1
    have hval_add : (z ρ + 1).val = s % Nc ρ := by
      rcases eq_or_ne (Nc ρ) 1 with h1 | hne1
      · have hz0 : (z ρ + 1).val = 0 := by have := ZMod.val_lt (z ρ + 1); omega
        rw [hz0, h1, Nat.mod_one]
      · have hpos : 0 < Nc ρ := Nat.pos_of_ne_zero (NeZero.ne (Nc ρ))
        have : Fact (1 < Nc ρ) := ⟨by omega⟩
        rw [ZMod.val_add, ZMod.val_one]
    rw [hval_add]
    have hdiv : s % Nc ρ + Nc ρ * (s / Nc ρ) = s := Nat.mod_add_div s (Nc ρ)
    have hmul : 2 * (s % Nc ρ) + Nf ρ * (s / Nc ρ) = 2 * (z ρ).val + 1 + 1 := by
      rw [hNf ρ]
      have h2 : 2 * (s % Nc ρ) + 2 * Nc ρ * (s / Nc ρ) =
          2 * (s % Nc ρ + Nc ρ * (s / Nc ρ)) := by ring
      rw [h2, hdiv]; dsimp [s]; ring
    have hcast := congrArg (fun k : ℕ ↦ (k : ZMod (Nf ρ))) hmul
    push_cast at hcast ⊢
    rw [ZMod.natCast_self, zero_mul, add_zero] at hcast
    linear_combination -hcast
  · simp [shiftSite4D, dblSite4D, h]

private lemma condStepSite_four_from_dbl_bcsw {Nc Nf : Fin 4 → ℕ}
    (z : Site4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    condStepSite (condStepSite (condStepSite
      (condStepSite (dblSite4D (Nf := Nf) z) (σ 0) (η (σ 0)))
      (σ 1) (η (σ 1))) (σ 2) (η (σ 2))) (σ 3) (η (σ 3)) =
      blockSite4D (Nf := Nf) z η := by
  have hcs : ∀ (y : Site4D Nf) (ν : Fin 4) (b : Bool),
      condStepSite y ν b = y + Pi.single ν (boolStep b : ZMod (Nf ν)) := fun y ν b ↦ by
    cases b
    · simp [condStepSite, boolStep]
    · funext ρ
      by_cases h : ρ = ν
      · subst h; simp [condStepSite, shiftSite4D, boolStep]
      · unfold condStepSite shiftSite4D
        rw [Bool.cond_true, Function.update_of_ne h, Pi.add_apply, Pi.single_eq_of_ne h, add_zero]
  simp only [hcs]
  have hsum : (∑ i : Fin 4,
      Pi.single (σ i) (boolStep (η (σ i)) : ZMod (Nf (σ i)))) =
      fineOffset (Nf := Nf) η := by
    rw [Equiv.sum_comp σ (fun ν : Fin 4 ↦ Pi.single ν (boolStep (η ν) : ZMod (Nf ν)))]
    funext ρ; simp only [Finset.sum_apply, fineOffset]
    rw [Finset.sum_eq_single ρ]
    · simp
    · intro ν _ hν; exact Pi.single_eq_of_ne (Ne.symm hν) _
    · intro h; exact absurd (Finset.mem_univ ρ) h
  unfold blockSite4D; rw [← hsum, Fin.sum_univ_four]; abel

private lemma stapledPathHolonomy_localCell_corner_deficit_le_bcsw
    {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (R : ContUnitaryRep G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {U : Link4D Nf → G} {δ_f : ℝ} (hδf : 0 ≤ δ_f)
    (ℓ : Link4D Nc)
    (hU_cell : ∀ q ∈ cellPlaqFinset (Nf := Nf) ℓ.1,
      (d : ℝ) - charPlaq G R (plaquetteHolonomy4D U q) ≤ δ_f)
    {η : Fin 4 → Bool} (hη : η ∈ faceOffsets4D ℓ.2)
    (σ : Equiv.Perm (Fin 4)) :
    (d : ℝ) - charPlaq G R
      ((stapledPathHolonomy U ℓ η σ)⁻¹ * longTwoStep U (dblSite4D ℓ.1) ℓ.2) ≤
      64 * δ_f := by
  have hημ : η ℓ.2 = false := (Finset.mem_filter.mp hη).2
  have hstep_lasso : ∀ (ζ : Fin 4 → Bool) (_hζμ : ζ ℓ.2 = false)
      (P Q : G) (ν : Fin 4) (b : Bool),
      (b = true → ν ≠ ℓ.2) →
      let y := blockSite4D (Nf := Nf) ℓ.1 ζ
      let z := shiftSite4D (shiftSite4D y ℓ.2) ℓ.2
      let Γ_a := P * longTwoStep U y ℓ.2 * Q⁻¹
      let Γ_b := (P * condStepHol U y ν b) * longTwoStep U (condStepSite y ν b) ℓ.2 *
        (Q * condStepHol U z ν b)⁻¹
      (d : ℝ) - charPlaq G R (Γ_b⁻¹ * Γ_a) ≤ 4 * δ_f := by
    intro ζ hζμ P Q ν b hb_ne y z Γ_a Γ_b
    let W_A := longTwoStep U y ℓ.2
    let W_B := condStepHol U y ν b * longTwoStep U (condStepSite y ν b) ℓ.2 *
      (condStepHol U z ν b)⁻¹
    have hconj : Γ_b⁻¹ * Γ_a = Q * (W_B⁻¹ * W_A) * Q⁻¹ := by
      dsimp only [Γ_a, Γ_b, W_A, W_B]; group
    rw [hconj, deficit_conj_eq_bcsw R Q]
    have hlasso := lasso_two_step_wire_ratio_eq U y (μ := ℓ.2) (ν := ν) b hb_ne
    dsimp only at hlasso; rw [hlasso]
    cases hb : b
    · simp only [Bool.false_eq_true, ↓reduceIte, charPlaq_one_dim, sub_self]
      linarith only [hδf]
    · simp only [↓reduceIte]
      have hne : ℓ.2 ≠ ν := (hb_ne hb).symm
      have hm := deficit_mul_le R
        ((U (shiftSite4D y ℓ.2, ℓ.2))⁻¹ *
          orientedPlaqHol4D U (shiftSite4D y ℓ.2) ℓ.2 ν *
          U (shiftSite4D y ℓ.2, ℓ.2))
        (W_A⁻¹ * orientedPlaqHol4D U y ℓ.2 ν * W_A)
      rw [deficit_conj_inv_eq_bcsw R, deficit_conj_inv_eq_bcsw R] at hm
      have hsh_y : shiftSite4D y ℓ.2 =
          blockSite4D (Nf := Nf) ℓ.1 (Function.update ζ ℓ.2 true) :=
        shiftSite4D_blockSite4D_false_bcsw ℓ.1 hζμ
      have hp1 : (d : ℝ) -
          charPlaq G R (orientedPlaqHol4D U (shiftSite4D y ℓ.2) ℓ.2 ν) ≤ δ_f := by
        rw [hsh_y]; exact orientedPlaqHol4D_localCell_deficit_le_bcsw R hU_cell _ hne
      have hp2 := orientedPlaqHol4D_localCell_deficit_le_bcsw R hU_cell ζ hne
      linarith only [hm, hp1, hp2]
  let ζ0 : Fin 4 → Bool := fun _ ↦ false
  let ζ1 : Fin 4 → Bool := Function.update ζ0 (σ 0) (η (σ 0) || ζ0 (σ 0))
  let ζ2 : Fin 4 → Bool := Function.update ζ1 (σ 1) (η (σ 1) || ζ1 (σ 1))
  let ζ3 : Fin 4 → Bool := Function.update ζ2 (σ 2) (η (σ 2) || ζ2 (σ 2))
  have h1_ν : η (σ 1) = true → ζ1 (σ 1) = false := fun _ ↦ by
    have hne : σ 1 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
    simp [ζ1, ζ0, hne]
  have h2_ν : η (σ 2) = true → ζ2 (σ 2) = false := fun _ ↦ by
    have hne21 : σ 2 ≠ σ 1 := fun h ↦ absurd (σ.injective h) (by decide)
    have hne20 : σ 2 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
    simp [ζ2, ζ1, ζ0, hne21, hne20]
  have hζ0_μ : ζ0 ℓ.2 = false := rfl
  have hζ1_μ : ζ1 ℓ.2 = false := by
    dsimp only [ζ1]
    by_cases h : σ 0 = ℓ.2
    · rw [h, Function.update_self, hημ, hζ0_μ]; rfl
    · rw [Function.update_of_ne (Ne.symm h)]
  have hζ2_μ : ζ2 ℓ.2 = false := by
    dsimp only [ζ2]
    by_cases h : σ 1 = ℓ.2
    · rw [h, Function.update_self, hημ, hζ1_μ]; rfl
    · rw [Function.update_of_ne (Ne.symm h)]; exact hζ1_μ
  have hζ3_μ : ζ3 ℓ.2 = false := by
    dsimp only [ζ3]
    by_cases h : σ 2 = ℓ.2
    · rw [h, Function.update_self, hημ, hζ2_μ]; rfl
    · rw [Function.update_of_ne (Ne.symm h)]; exact hζ2_μ
  let y0 := dblSite4D (Nf := Nf) ℓ.1
  let y1 := condStepSite y0 (σ 0) (η (σ 0))
  let y2 := condStepSite y1 (σ 1) (η (σ 1))
  let y3 := condStepSite y2 (σ 2) (η (σ 2))
  let y4 := condStepSite y3 (σ 3) (η (σ 3))
  have hy0 : y0 = blockSite4D (Nf := Nf) ℓ.1 ζ0 := (blockSite4D_zeroParity ℓ.1).symm
  have hy1 : y1 = blockSite4D (Nf := Nf) ℓ.1 ζ1 := by
    dsimp only [y1]; rw [hy0]; exact condStepSite_blockSite4D_false_bcsw ℓ.1 _ (fun _ ↦ rfl)
  have hy2 : y2 = blockSite4D (Nf := Nf) ℓ.1 ζ2 := by
    dsimp only [y2]; rw [hy1]; exact condStepSite_blockSite4D_false_bcsw ℓ.1 _ h1_ν
  have hy3 : y3 = blockSite4D (Nf := Nf) ℓ.1 ζ3 := by
    dsimp only [y3]; rw [hy2]; exact condStepSite_blockSite4D_false_bcsw ℓ.1 _ h2_ν
  have hy4 : y4 = blockSite4D (Nf := Nf) ℓ.1 η := condStepSite_four_from_dbl_bcsw ℓ.1 η σ
  let z0 := dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2)
  let z1 := condStepSite z0 (σ 0) (η (σ 0))
  let z2 := condStepSite z1 (σ 1) (η (σ 1))
  let z3 := condStepSite z2 (σ 2) (η (σ 2))
  have hz0 : z0 = shiftSite4D (shiftSite4D y0 ℓ.2) ℓ.2 :=
    (shift2_dblSite4D_bcsw hNf ℓ.1 ℓ.2).symm
  have hz1 : z1 = shiftSite4D (shiftSite4D y1 ℓ.2) ℓ.2 := by
    dsimp only [z1, y1]; rw [hz0, condStepSite_shift_shift_comm_bcsw]
  have hz2 : z2 = shiftSite4D (shiftSite4D y2 ℓ.2) ℓ.2 := by
    dsimp only [z2, y2]; rw [hz1, condStepSite_shift_shift_comm_bcsw]
  have hz3 : z3 = shiftSite4D (shiftSite4D y3 ℓ.2) ℓ.2 := by
    dsimp only [z3, y3]; rw [hz2, condStepSite_shift_shift_comm_bcsw]
  let c0 := condStepHol U y0 (σ 0) (η (σ 0))
  let c1 := condStepHol U y1 (σ 1) (η (σ 1))
  let c2 := condStepHol U y2 (σ 2) (η (σ 2))
  let c3 := condStepHol U y3 (σ 3) (η (σ 3))
  let d0 := condStepHol U z0 (σ 0) (η (σ 0))
  let d1 := condStepHol U z1 (σ 1) (η (σ 1))
  let d2 := condStepHol U z2 (σ 2) (η (σ 2))
  let d3 := condStepHol U z3 (σ 3) (η (σ 3))
  let Γ0 := (1 : G) * longTwoStep U y0 ℓ.2 * (1 : G)⁻¹
  let Γ1 := ((1 : G) * c0) * longTwoStep U y1 ℓ.2 * ((1 : G) * d0)⁻¹
  let Γ2 := (((1 : G) * c0) * c1) * longTwoStep U y2 ℓ.2 * (((1 : G) * d0) * d1)⁻¹
  let Γ3 := ((((1 : G) * c0) * c1) * c2) * longTwoStep U y3 ℓ.2 *
    ((((1 : G) * d0) * d1) * d2)⁻¹
  let Γ4 := (((((1 : G) * c0) * c1) * c2) * c3) * longTwoStep U y4 ℓ.2 *
    (((((1 : G) * d0) * d1) * d2) * d3)⁻¹
  have hne_of_true : ∀ i : Fin 4, η (σ i) = true → σ i ≠ ℓ.2 := fun i hi heq ↦ by
    rw [heq, hημ] at hi; cases hi
  have hs0 : (d : ℝ) - charPlaq G R (Γ1⁻¹ * Γ0) ≤ 4 * δ_f := by
    have h := hstep_lasso ζ0 hζ0_μ 1 1 (σ 0) (η (σ 0)) (hne_of_true 0)
    dsimp only at h; rw [← hy0, ← hz0] at h; exact h
  have hs1 : (d : ℝ) - charPlaq G R (Γ2⁻¹ * Γ1) ≤ 4 * δ_f := by
    have h := hstep_lasso ζ1 hζ1_μ (1 * c0) (1 * d0) (σ 1) (η (σ 1)) (hne_of_true 1)
    dsimp only at h; rw [← hy1, ← hz1] at h; exact h
  have hs2 : (d : ℝ) - charPlaq G R (Γ3⁻¹ * Γ2) ≤ 4 * δ_f := by
    have h := hstep_lasso ζ2 hζ2_μ (1 * c0 * c1) (1 * d0 * d1) (σ 2) (η (σ 2)) (hne_of_true 2)
    dsimp only at h; rw [← hy2, ← hz2] at h; exact h
  have hs3 : (d : ℝ) - charPlaq G R (Γ4⁻¹ * Γ3) ≤ 4 * δ_f := by
    have h := hstep_lasso ζ3 hζ3_μ (1 * c0 * c1 * c2) (1 * d0 * d1 * d2)
      (σ 3) (η (σ 3)) (hne_of_true 3)
    dsimp only at h; rw [← hy3, ← hz3] at h; exact h
  have hΓ4_eq : Γ4 = stapledPathHolonomy U ℓ η σ := by
    dsimp only [Γ4, c0, c1, c2, c3, d0, d1, d2, d3]
    rw [hy4]; unfold stapledPathHolonomy fwdTransPath
    dsimp only [y0, y1, y2, y3, z0, z1, z2, z3]; group
  have htel : (stapledPathHolonomy U ℓ η σ)⁻¹ * longTwoStep U y0 ℓ.2 =
      ((Γ4⁻¹ * Γ3) * (Γ3⁻¹ * Γ2)) * ((Γ2⁻¹ * Γ1) * (Γ1⁻¹ * Γ0)) := by
    rw [← hΓ4_eq]; dsimp only [Γ0]; group
  rw [htel]
  have hm1 := deficit_mul_le R ((Γ4⁻¹ * Γ3) * (Γ3⁻¹ * Γ2)) ((Γ2⁻¹ * Γ1) * (Γ1⁻¹ *
    Γ0))
  have hm2 := deficit_mul_le R (Γ4⁻¹ * Γ3) (Γ3⁻¹ * Γ2)
  have hm3 := deficit_mul_le R (Γ2⁻¹ * Γ1) (Γ1⁻¹ * Γ0)
  linarith only [hm1, hm2, hm3, hs0, hs1, hs2, hs3]

/-- Single-link Haar Chernoff bound for `stapledLinkKer` on `probHaar G` when `ℓ.1`'s `96` fine
    plaquettes have deficit `< δ_f`. -/
private lemma stapledLinkKer_localCell_chernoff_le_bcsw
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker δ_f δ_w : ℝ} (ha : 0 < a_ker) (hδf : 0 < δ_f) (hδw : 0 < δ_w)
    (h512 : 512 * δ_f ≤ δ_w) :
    ∃ C_wire : ℝ, 0 < C_wire ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (_hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {β₀ : ℝ},
        1 ≤ β₀ →
        ∀ (ℓ : Link4D Nc) {U : Link4D Nf → G},
          (∀ q ∈ cellPlaqFinset (Nf := Nf) ℓ.1,
            (L.repDim : ℝ) - L.carrier.wilsonPlaq (plaquetteHolonomy4D U q) < δ_f) →
          (∫ v : G,
            stapledLinkKer G L.carrier.wilsonPlaq (a_ker * β₀) U ℓ v *
              Real.exp (((a_ker * β₀) / 2) *
                (((L.repDim : ℝ) - L.carrier.wilsonPlaq
                  ((longTwoStep U (dblSite4D ℓ.1) ℓ.2)⁻¹ * v)) - δ_w))
            ∂(probHaar G)) ≤
            C_wire * Real.exp (-((1 / 16 : ℝ) * a_ker * δ_w) * β₀) := by
  obtain ⟨C_ball, hCb_pos, hball⟩ := simple_lie_ball_mass_ge L
  let m_L : ℕ := simpleLieDim L
  let c_w : ℝ := (1 / 8 : ℝ) * a_ker * δ_w
  have hcw_pos : 0 < c_w := by dsimp [c_w]; positivity
  let C_poly : ℝ := (m_L.factorial : ℝ) * (2 / c_w) ^ m_L
  have hCpoly_pos : 0 < C_poly := by
    dsimp [C_poly]
    have hf : (0 : ℝ) < (m_L.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m_L)
    positivity
  let C_wire : ℝ := (Real.exp 2 / C_ball) * (1 + a_ker) ^ m_L * C_poly
  have hCwire_pos : 0 < C_wire := by dsimp [C_wire]; positivity
  refine ⟨C_wire, hCwire_pos, fun {Nc Nf} _ _ hNf {β₀} hβ1 ℓ {U} hU_cell ↦ ?_⟩
  let s := L.carrier.wilsonPlaq
  let R := L.carrier.rep
  let d := L.repDim
  let a : ℝ := a_ker * β₀
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have hs_cont : Continuous s := L.carrier.continuous_wilsonPlaq
  let L0 : G := longTwoStep U (dblSite4D (Nf := Nf) ℓ.1) ℓ.2
  let defU : G → ℝ := fun v ↦ (d : ℝ) - s (L0⁻¹ * v)
  have hdefU_c : Continuous defU :=
    continuous_const.sub (hs_cont.comp (continuous_const.mul continuous_id))
  let h_ch : G → ℝ := fun v ↦ Real.exp ((a / 2) * (defU v - δ_w))
  have hh_ch_c : Continuous h_ch :=
    Real.continuous_exp.comp (continuous_const.mul (hdefU_c.sub continuous_const))
  have hU_le : ∀ q ∈ cellPlaqFinset (Nf := Nf) ℓ.1,
      (d : ℝ) - charPlaq G R (plaquetteHolonomy4D U q) ≤ δ_f :=
    fun q hq ↦ (hU_cell q hq).le
  have hact_bds : ∀ v : G,
      a * (d : ℝ) - 128 * a * δ_f - 2 * a * defU v ≤ stapledLinkAct s a U ℓ v ∧
      stapledLinkAct s a U ℓ v ≤
        a * (d : ℝ) - (a / 2) * defU v + 64 * a * δ_f := fun v ↦ by
    rw [stapledLinkAct_def]
    have hcard_η : ((faceOffsets4D ℓ.2).card : ℝ) = 8 := by
      exact_mod_cast card_faceOffsets4D ℓ.2
    have hcard_σ : (Fintype.card (Equiv.Perm (Fin 4)) : ℝ) = 24 := by
      have hc : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
      exact_mod_cast hc
    have hlo_term : ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
        (d : ℝ) - 128 * δ_f - 2 * defU v ≤
          s ((stapledPathHolonomy U ℓ η σ)⁻¹ * v) := fun η hη σ ↦ by
      let Γ := stapledPathHolonomy U ℓ η σ
      have hl := stapledPathHolonomy_localCell_corner_deficit_le_bcsw R hNf hδf.le ℓ hU_le hη σ
      have hm := deficit_mul_le R (Γ⁻¹ * L0) (L0⁻¹ * v)
      have hprod : (Γ⁻¹ * L0) * (L0⁻¹ * v) = Γ⁻¹ * v := by group
      rw [hprod] at hm
      change (d : ℝ) - s (Γ⁻¹ * v) ≤ 2 * ((d : ℝ) - s (Γ⁻¹ * L0)) + 2 * defU v at hm
      change (d : ℝ) - s (Γ⁻¹ * L0) ≤ 64 * δ_f at hl
      linarith only [hm, hl]
    have hhi_term : ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
        s ((stapledPathHolonomy U ℓ η σ)⁻¹ * v) ≤
          (d : ℝ) - (1 / 2 : ℝ) * defU v + 64 * δ_f := fun η hη σ ↦ by
      let Γ := stapledPathHolonomy U ℓ η σ
      have hl := stapledPathHolonomy_localCell_corner_deficit_le_bcsw R hNf hδf.le ℓ hU_le hη σ
      have hinv : L0⁻¹ * Γ = (Γ⁻¹ * L0)⁻¹ := by group
      have hl' : (d : ℝ) - charPlaq G R (L0⁻¹ * Γ) ≤ 64 * δ_f := by
        rw [hinv, charPlaq_inv G R]; exact hl
      have hm := deficit_mul_le R (L0⁻¹ * Γ) (Γ⁻¹ * v)
      have hprod : (L0⁻¹ * Γ) * (Γ⁻¹ * v) = L0⁻¹ * v := by group
      rw [hprod] at hm
      change defU v ≤ 2 * ((d : ℝ) - charPlaq G R (L0⁻¹ * Γ)) +
        2 * ((d : ℝ) - s (Γ⁻¹ * v)) at hm
      linarith only [hm, hl']
    have hsum_lo : 192 * ((d : ℝ) - 128 * δ_f - 2 * defU v) ≤
        ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
          s ((stapledPathHolonomy U ℓ η σ)⁻¹ * v) := by
      calc 192 * ((d : ℝ) - 128 * δ_f - 2 * defU v)
          = ∑ _η ∈ faceOffsets4D ℓ.2, ∑ _σ : Equiv.Perm (Fin 4),
              ((d : ℝ) - 128 * δ_f - 2 * defU v) := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_η, hcard_σ]; ring
        _ ≤ _ := Finset.sum_le_sum fun η hη ↦
            Finset.sum_le_sum fun σ _ ↦ hlo_term η hη σ
    have hsum_hi : (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
          s ((stapledPathHolonomy U ℓ η σ)⁻¹ * v)) ≤
        192 * ((d : ℝ) - (1 / 2 : ℝ) * defU v + 64 * δ_f) := by
      calc (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
            s ((stapledPathHolonomy U ℓ η σ)⁻¹ * v))
          ≤ ∑ _η ∈ faceOffsets4D ℓ.2, ∑ _σ : Equiv.Perm (Fin 4),
              ((d : ℝ) - (1 / 2 : ℝ) * defU v + 64 * δ_f) :=
            Finset.sum_le_sum fun η hη ↦ Finset.sum_le_sum fun σ _ ↦ hhi_term η hη σ
        _ = 192 * ((d : ℝ) - (1 / 2 : ℝ) * defU v + 64 * δ_f) := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_η, hcard_σ]; ring
    have ha192 : 0 ≤ a / 192 := by positivity
    exact ⟨by linarith [mul_le_mul_of_nonneg_left hsum_lo ha192],
      by linarith [mul_le_mul_of_nonneg_left hsum_hi ha192]⟩
  let r_b : ℝ := (1 + a)⁻¹
  have hrb_pos : 0 < r_b := inv_pos.mpr (by linarith)
  have hrb_le1 : r_b ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hnorm_ge : C_ball * r_b ^ m_L * Real.exp (a * (d : ℝ) - 128 * a * δ_f - 2) ≤
      stapledLinkNorm G s a U ℓ := by
    unfold stapledLinkNorm
    have hmp : MeasurePreserving (fun g : G ↦ L0 * g) (probHaar G) (probHaar G) := by
      simpa only [mul_one] using measurePreserving_bilateral_mul G L0 1
    have hact_c : Continuous (fun v : G ↦ Real.exp (stapledLinkAct s a U ℓ v)) := by
      refine Real.continuous_exp.comp ?_
      have heq_a : stapledLinkAct s a U ℓ =
          fun v ↦ (a / 192) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
            s ((stapledPathHolonomy U ℓ η σ)⁻¹ * v) := funext (stapledLinkAct_def s a U ℓ)
      rw [heq_a]
      exact continuous_const.mul (continuous_finsetSum _ fun η _ ↦
        continuous_finsetSum _ fun σ _ ↦ hs_cont.comp (continuous_const.mul continuous_id))
    have hshift_int : (∫ v : G, Real.exp (stapledLinkAct s a U ℓ v) ∂(probHaar G)) =
        ∫ g : G, Real.exp (stapledLinkAct s a U ℓ (L0 * g)) ∂(probHaar G) := by
      have hsm : AEStronglyMeasurable (fun v : G ↦ Real.exp (stapledLinkAct s a U ℓ v))
          (Measure.map (fun g : G ↦ L0 * g) (probHaar G)) := by
        rw [hmp.map_eq]; exact hact_c.aestronglyMeasurable
      have hm := integral_map (μ := probHaar G) hmp.measurable.aemeasurable hsm
      rwa [hmp.map_eq] at hm
    rw [hshift_int]
    let B_b : Set G := { g : G | (d : ℝ) - s g < r_b ^ 2 }
    have hBb_m : MeasurableSet B_b :=
      (isOpen_lt (continuous_const.sub hs_cont) continuous_const).measurableSet
    have : IsProbabilityMeasure (probHaar G) := ⟨probHaar_univ G⟩
    have hint_g : Integrable (fun g : G ↦ Real.exp (stapledLinkAct s a U ℓ (L0 * g)))
        (probHaar G) :=
      (hact_c.comp (continuous_const.mul continuous_id)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint_ind : Integrable
        (B_b.indicator fun _ : G ↦ Real.exp (a * (d : ℝ) - 128 * a * δ_f - 2))
        (probHaar G) := (integrable_const _).indicator hBb_m
    have hpt_ge : ∀ g : G,
        B_b.indicator (fun _ : G ↦ Real.exp (a * (d : ℝ) - 128 * a * δ_f - 2)) g ≤
          Real.exp (stapledLinkAct s a U ℓ (L0 * g)) := fun g ↦ by
      by_cases hg : g ∈ B_b
      · rw [Set.indicator_of_mem hg]
        refine Real.exp_le_exp.mpr ?_
        have hlo := (hact_bds (L0 * g)).1
        have hdef_eq : defU (L0 * g) = (d : ℝ) - s g := by
          dsimp only [defU]; rw [inv_mul_cancel_left]
        rw [hdef_eq] at hlo
        have hsq_le : r_b ^ 2 ≤ r_b := by nlinarith only [hrb_pos, hrb_le1]
        have hdef_lt : (d : ℝ) - s g < r_b := lt_of_lt_of_le hg hsq_le
        have har_le : a * r_b ≤ 1 := by
          dsimp only [r_b]; rw [← div_eq_mul_inv]
          exact div_le_one_of_le₀ (by linarith) (by linarith)
        have h2a : 2 * a * ((d : ℝ) - s g) ≤ 2 := by
          nlinarith only [ha_pos, hdef_lt, har_le]
        linarith only [hlo, h2a]
      · rw [Set.indicator_of_notMem hg]; exact (Real.exp_pos _).le
    have hmono := integral_mono hint_ind hint_g hpt_ge
    rw [MeasureTheory.integral_indicator_const _ hBb_m, smul_eq_mul,
      MeasureTheory.measureReal_def] at hmono
    exact (mul_le_mul_of_nonneg_right (hball r_b hrb_pos hrb_le1)
      (Real.exp_pos (a * (d : ℝ) - 128 * a * δ_f - 2)).le).trans hmono
  have hnum_le : (∫ v : G,
        Real.exp (stapledLinkAct s a U ℓ v) * h_ch v ∂(probHaar G)) ≤
      Real.exp (a * (d : ℝ) + 64 * a * δ_f - (a / 2) * δ_w) := by
    have : IsProbabilityMeasure (probHaar G) := ⟨probHaar_univ G⟩
    have hact_c : Continuous (fun v : G ↦ Real.exp (stapledLinkAct s a U ℓ v) * h_ch v) := by
      refine (Real.continuous_exp.comp ?_).mul hh_ch_c
      have heq_a : stapledLinkAct s a U ℓ =
          fun v ↦ (a / 192) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
            s ((stapledPathHolonomy U ℓ η σ)⁻¹ * v) := funext (stapledLinkAct_def s a U ℓ)
      rw [heq_a]
      exact continuous_const.mul (continuous_finsetSum _ fun η _ ↦
        continuous_finsetSum _ fun σ _ ↦ hs_cont.comp (continuous_const.mul continuous_id))
    have hint_n : Integrable
        (fun v : G ↦ Real.exp (stapledLinkAct s a U ℓ v) * h_ch v) (probHaar G) :=
      hact_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hpt_n : ∀ v : G,
        Real.exp (stapledLinkAct s a U ℓ v) * h_ch v ≤
          Real.exp (a * (d : ℝ) + 64 * a * δ_f - (a / 2) * δ_w) := fun v ↦ by
      dsimp only [h_ch]; rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [(hact_bds v).2])
    have hm := integral_mono hint_n (integrable_const _) hpt_n
    rwa [integral_const, probReal_univ, one_smul] at hm
  have hrew_k : (fun v : G ↦ stapledLinkKer G s a U ℓ v * h_ch v) =
      fun v ↦ (Real.exp (stapledLinkAct s a U ℓ v) * h_ch v) /
        stapledLinkNorm G s a U ℓ := by funext v; unfold stapledLinkKer; ring
  change (∫ v : G, stapledLinkKer G s a U ℓ v * h_ch v ∂(probHaar G)) ≤ _
  rw [hrew_k, integral_div]
  have hden_lb_pos : 0 < C_ball * r_b ^ m_L *
      Real.exp (a * (d : ℝ) - 128 * a * δ_f - 2) := by positivity
  have hdiv1 : (∫ v : G, Real.exp (stapledLinkAct s a U ℓ v) * h_ch v ∂(probHaar G)) /
        stapledLinkNorm G s a U ℓ ≤
      Real.exp (a * (d : ℝ) + 64 * a * δ_f - (a / 2) * δ_w) /
        (C_ball * r_b ^ m_L * Real.exp (a * (d : ℝ) - 128 * a * δ_f - 2)) :=
    (div_le_div_of_nonneg_right hnum_le (stapledLinkNorm_pos G hs_cont a U ℓ).le).trans
      (div_le_div_of_nonneg_left (Real.exp_pos _).le hden_lb_pos hnorm_ge)
  have hdiv_simp : Real.exp (a * (d : ℝ) + 64 * a * δ_f - (a / 2) * δ_w) /
        (C_ball * r_b ^ m_L * Real.exp (a * (d : ℝ) - 128 * a * δ_f - 2)) =
      (Real.exp 2 / C_ball) * (1 + a) ^ m_L *
        Real.exp (192 * a * δ_f - (a / 2) * δ_w) := by
    dsimp only [r_b]; rw [inv_pow]
    have hexp_split : Real.exp (a * (d : ℝ) + 64 * a * δ_f - (a / 2) * δ_w) =
        Real.exp (a * (d : ℝ) - 128 * a * δ_f - 2) * Real.exp 2 *
          Real.exp (192 * a * δ_f - (a / 2) * δ_w) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [hexp_split]
    have hne_e : Real.exp (a * (d : ℝ) - 128 * a * δ_f - 2) ≠ 0 := (Real.exp_pos _).ne'
    have hne_p : (1 + a) ^ m_L ≠ 0 := pow_ne_zero m_L (by linarith)
    field_simp [hCb_pos.ne', hne_e, hne_p]
  rw [hdiv_simp] at hdiv1
  have hexp_rate : Real.exp (192 * a * δ_f - (a / 2) * δ_w) ≤ Real.exp (-(β₀ * c_w)) := by
    refine Real.exp_le_exp.mpr ?_
    dsimp only [a, c_w]
    have hm : 0 ≤ a_ker * β₀ := by positivity
    have h1 : (a_ker * β₀) * (512 * δ_f) ≤ (a_ker * β₀) * δ_w :=
      mul_le_mul_of_nonneg_left h512 hm
    have h2 : 0 ≤ (a_ker * β₀) * δ_w := mul_nonneg hm hδw.le
    have hr1 : 192 * (a_ker * β₀) * δ_f = (3 / 8) * ((a_ker * β₀) * (512 * δ_f)) := by ring
    have hr2 : (a_ker * β₀) / 2 * δ_w = (1 / 2) * ((a_ker * β₀) * δ_w) := by ring
    have hr3 : -(β₀ * (1 / 8 * a_ker * δ_w)) = -(1 / 8) * ((a_ker * β₀) * δ_w) := by ring
    rw [hr1, hr2, hr3]
    linarith only [h1, h2]
  have h1a_le : (1 + a) ^ m_L ≤ (1 + a_ker) ^ m_L * β₀ ^ m_L := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith) (by dsimp only [a]; nlinarith only [ha, hβ1]) m_L
  have hpow_exp : β₀ ^ m_L * Real.exp (-(β₀ * c_w)) ≤
      C_poly * Real.exp (-((1 / 16 : ℝ) * a_ker * δ_w) * β₀) := by
    have hx_nn : 0 ≤ (c_w / 2) * β₀ := by positivity
    have hterm : ((c_w / 2) * β₀) ^ m_L / (m_L.factorial : ℝ) ≤
        Real.exp ((c_w / 2) * β₀) := by
      have hsum := Real.sum_le_exp_of_nonneg hx_nn (m_L + 1)
      have hmem : m_L ∈ Finset.range (m_L + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_self m_L)
      have hle := Finset.single_le_sum (fun i _ ↦ by positivity :
        ∀ i ∈ Finset.range (m_L + 1),
          0 ≤ ((c_w / 2) * β₀) ^ i / (i.factorial : ℝ)) hmem
      linarith only [hsum, hle]
    have hfac_pos : (0 : ℝ) < (m_L.factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos m_L)
    have hpow_le : (c_w / 2) ^ m_L * β₀ ^ m_L ≤
        (m_L.factorial : ℝ) * Real.exp ((c_w / 2) * β₀) := by
      rw [← mul_pow]; linarith [(div_le_iff₀ hfac_pos).mp hterm]
    have hcw2_pos : 0 < (c_w / 2) ^ m_L := pow_pos (by linarith) m_L
    have hβ_pow : β₀ ^ m_L ≤ C_poly * Real.exp ((c_w / 2) * β₀) := by
      have hinv : ((c_w / 2) ^ m_L)⁻¹ = (2 / c_w) ^ m_L := by rw [← inv_pow, inv_div]
      have hm := mul_le_mul_of_nonneg_left hpow_le (inv_nonneg.mpr hcw2_pos.le)
      rw [← mul_assoc, inv_mul_cancel₀ hcw2_pos.ne', one_mul, hinv] at hm
      dsimp only [C_poly]; linarith only [hm]
    calc β₀ ^ m_L * Real.exp (-(β₀ * c_w))
        ≤ (C_poly * Real.exp ((c_w / 2) * β₀)) * Real.exp (-(β₀ * c_w)) :=
          mul_le_mul_of_nonneg_right hβ_pow (Real.exp_pos _).le
      _ = C_poly * (Real.exp ((c_w / 2) * β₀) * Real.exp (-(β₀ * c_w))) := by ring
      _ = C_poly * Real.exp (-((1 / 16 : ℝ) * a_ker * δ_w) * β₀) := by
          rw [← Real.exp_add]; congr 2; dsimp only [c_w]; ring
  have hstep1 : (Real.exp 2 / C_ball) * (1 + a) ^ m_L *
        Real.exp (192 * a * δ_f - (a / 2) * δ_w) ≤
      (Real.exp 2 / C_ball) * ((1 + a_ker) ^ m_L * β₀ ^ m_L) *
        Real.exp (-(β₀ * c_w)) := by
    have hm1 := mul_le_mul h1a_le hexp_rate (Real.exp_pos _).le (by positivity)
    have hm2 := mul_le_mul_of_nonneg_left hm1
      (div_nonneg (Real.exp_pos 2).le hCb_pos.le)
    linarith only [hm2]
  have hstep2 : (Real.exp 2 / C_ball) * ((1 + a_ker) ^ m_L * β₀ ^ m_L) *
        Real.exp (-(β₀ * c_w)) ≤
      C_wire * Real.exp (-((1 / 16 : ℝ) * a_ker * δ_w) * β₀) := by
    have hm := mul_le_mul_of_nonneg_left hpow_exp
      (by positivity : 0 ≤ (Real.exp 2 / C_ball) * (1 + a_ker) ^ m_L)
    dsimp only [C_wire]; linarith only [hm]
  exact hdiv1.trans (hstep1.trans hstep2)

end SingleLinkStapledHelpers

/-- **`BCSW2` (`stapledBlockKer_linkSet_wire_misalignment_le` — `PoC-24` `K2`).**
    **Exact conditional product factorization of `stapledBlockKer` across ANY finite set
    `K : Finset (Link4D Nc)` of coarse links**: conditioned on any fine field `U` whose cells
    `ℓ.1` (`ℓ ∈ K`) have all `96` fine plaquettes `< δ_f`, the `V`-integral under
    `stapledBlockKer G s (a_ker * β₀) U V` of the joint misalignment event
    `{ V | ∀ ℓ ∈ K, δ_w ≤ d - s((longTwoStep U (dblSite4D ℓ.1) ℓ.2)⁻¹ * V ℓ) }` is
    at most
    `(C_wire * Real.exp (-((1 / 16 : ℝ) * a_ker * δ_w) * β₀)) ^ K.card` uniformly in `U`! -/
theorem stapledBlockKer_linkSet_wire_misalignment_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker δ_f δ_w : ℝ} (ha : 0 < a_ker) (hδf : 0 < δ_f) (hδw : 0 < δ_w)
    (h512 : 512 * δ_f ≤ δ_w) :
    ∃ C_wire : ℝ, 0 < C_wire ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (_hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {β₀ : ℝ},
        1 ≤ β₀ →
        ∀ (K : Finset (Link4D Nc)) {U : Link4D Nf → G},
          (∀ ℓ ∈ K, ∀ q ∈ cellPlaqFinset (Nf := Nf) ℓ.1,
            (L.repDim : ℝ) - L.carrier.wilsonPlaq (plaquetteHolonomy4D U q) < δ_f) →
          (∫ V : Link4D Nc → G,
            stapledBlockKer G (Nf := Nf) (Nc := Nc)
              L.carrier.wilsonPlaq (a_ker * β₀) U V *
            { V' : Link4D Nc → G |
              ∀ ℓ ∈ K, δ_w ≤ (L.repDim : ℝ) - L.carrier.wilsonPlaq
                ((longTwoStep U (dblSite4D ℓ.1) ℓ.2)⁻¹ * V' ℓ) }.indicator
              (fun _ ↦ (1 : ℝ)) V
            ∂(linkHaar4D G Nc)) ≤
            (C_wire * Real.exp (-((1 / 16 : ℝ) * a_ker * δ_w) * β₀)) ^ K.card := by
  obtain ⟨C_wire, hCw_pos, hsingle⟩ :=
    stapledLinkKer_localCell_chernoff_le_bcsw L ha hδf hδw h512
  refine ⟨C_wire, hCw_pos, fun {Nc Nf} _ _ hNf {β₀} hβ1 K {U} hU_K ↦ ?_⟩
  let s := L.carrier.wilsonPlaq
  let d := L.repDim
  let a : ℝ := a_ker * β₀
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have hs_cont : Continuous s := L.carrier.continuous_wilsonPlaq
  let h_ch : Link4D Nc → G → ℝ := fun ℓ v ↦
    Real.exp ((a / 2) * (((d : ℝ) - s ((longTwoStep U (dblSite4D ℓ.1) ℓ.2)⁻¹ * v)) - δ_w))
  have hh_ch_c : ∀ ℓ : Link4D Nc, Continuous (h_ch ℓ) := fun ℓ ↦
    Real.continuous_exp.comp (continuous_const.mul
      ((continuous_const.sub (hs_cont.comp (continuous_const.mul continuous_id))).sub
        continuous_const))
  let E_K : Set (Link4D Nc → G) :=
    { V' | ∀ ℓ ∈ K, δ_w ≤ (d : ℝ) - s ((longTwoStep U (dblSite4D ℓ.1) ℓ.2)⁻¹ * V'
      ℓ) }
  have hEK_m : MeasurableSet E_K := by
    have heq : E_K = ⋂ ℓ ∈ K,
        { V' : Link4D Nc → G |
          δ_w ≤ (d : ℝ) - s ((longTwoStep U (dblSite4D ℓ.1) ℓ.2)⁻¹ * V' ℓ) } := by
      ext V'; simp [E_K]
    rw [heq]
    refine Finset.measurableSet_biInter _ fun ℓ _ ↦ ?_
    have hc : Continuous (fun V' : Link4D Nc → G ↦
        (d : ℝ) - s ((longTwoStep U (dblSite4D ℓ.1) ℓ.2)⁻¹ * V' ℓ)) :=
      continuous_const.sub (hs_cont.comp (continuous_const.mul (continuous_apply ℓ)))
    exact isClosed_Ici.measurableSet.preimage hc.measurable
  have hK_c : Continuous (fun V : Link4D Nc → G ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V) :=
    (CovariantStapledBlockGauge4D.continuous_stapledBlockKer G
      (Nf := Nf) (Nc := Nc) hs_cont a).comp
      ((continuous_const : Continuous fun _ : Link4D Nc → G ↦ U).prodMk continuous_id)
  have : IsProbabilityMeasure (linkHaar4D G Nc) := linkHaar4D_isProbabilityMeasure G Nc
  have hint_lhs : Integrable
      (fun V : Link4D Nc → G ↦
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V *
          E_K.indicator (fun _ ↦ (1 : ℝ)) V)
      (linkHaar4D G Nc) := by
    have heq : (fun V : Link4D Nc → G ↦
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V *
            E_K.indicator (fun _ ↦ (1 : ℝ)) V) =
        E_K.indicator (fun V ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V) := by
      funext V
      by_cases h : V ∈ E_K
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, mul_one]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]
    rw [heq]
    exact (hK_c.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).indicator hEK_m
  have hprod_c : Continuous (fun V : Link4D Nc → G ↦ ∏ ℓ ∈ K, h_ch ℓ (V ℓ)) :=
    continuous_finsetProd _ fun ℓ _ ↦ (hh_ch_c ℓ).comp (continuous_apply ℓ)
  have hint_rhs : Integrable
      (fun V : Link4D Nc → G ↦
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V * ∏ ℓ ∈ K, h_ch ℓ (V ℓ))
      (linkHaar4D G Nc) :=
    (hK_c.mul hprod_c).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hchern_le : (∫ V : Link4D Nc → G,
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V *
          E_K.indicator (fun _ ↦ (1 : ℝ)) V ∂(linkHaar4D G Nc)) ≤
      ∫ V : Link4D Nc → G,
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V * (∏ ℓ ∈ K, h_ch ℓ (V ℓ))
        ∂(linkHaar4D G Nc) := by
    refine integral_mono hint_lhs hint_rhs fun V ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (stapledBlockKer_pos G hs_cont a U V).le
    by_cases hV : V ∈ E_K
    · rw [Set.indicator_of_mem hV]
      refine Finset.prod_induction _ (fun x : ℝ ↦ 1 ≤ x)
        (fun x y hx hy ↦ one_le_mul_of_one_le_of_one_le hx hy) le_rfl fun ℓ hℓ ↦ ?_
      exact Real.one_le_exp (mul_nonneg (by linarith) (sub_nonneg.mpr (hV ℓ hℓ)))
    · rw [Set.indicator_of_notMem hV]
      exact Finset.prod_nonneg fun ℓ _ ↦ (Real.exp_pos _).le
  let f_fac : Link4D Nc → G → ℝ := fun ℓ' v ↦
    if ℓ' ∈ K then stapledLinkKer G s a U ℓ' v * h_ch ℓ' v
    else stapledLinkKer G s a U ℓ' v
  have hfac_c : ∀ ℓ' : Link4D Nc, Continuous (f_fac ℓ') := fun ℓ' ↦ by
    have hact_c : Continuous (fun v : G ↦ stapledLinkAct s a U ℓ' v) := by
      have heq_a : (fun v : G ↦ stapledLinkAct s a U ℓ' v) =
          fun v ↦ (a / 192) * ∑ η ∈ faceOffsets4D ℓ'.2, ∑ σ : Equiv.Perm (Fin 4),
            s ((stapledPathHolonomy U ℓ' η σ)⁻¹ * v) :=
        funext (stapledLinkAct_def s a U ℓ')
      rw [heq_a]
      exact continuous_const.mul (continuous_finsetSum _ fun η _ ↦
        continuous_finsetSum _ fun σ _ ↦ hs_cont.comp (continuous_const.mul continuous_id))
    have hker_c : Continuous (fun v : G ↦ stapledLinkKer G s a U ℓ' v) :=
      (Real.continuous_exp.comp hact_c).div_const _
    dsimp only [f_fac]; split_ifs
    · exact hker_c.mul (hh_ch_c ℓ')
    · exact hker_c
  have hfilt_K : Finset.univ.filter (fun ℓ' : Link4D Nc ↦ ℓ' ∈ K) = K := by
    ext ℓ'; simp
  have hpi_eq : (∫ V : Link4D Nc → G,
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V * (∏ ℓ ∈ K, h_ch ℓ (V ℓ))
        ∂(linkHaar4D G Nc)) =
      ∏ ℓ ∈ K, ∫ v : G, stapledLinkKer G s a U ℓ v * h_ch ℓ v ∂(probHaar G) := by
    have hprod_pt : ∀ V : Link4D Nc → G,
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V * (∏ ℓ ∈ K, h_ch ℓ (V ℓ)) =
          ∏ ℓ' : Link4D Nc, f_fac ℓ' (V ℓ') := fun V ↦ by
      unfold stapledBlockKer
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun ℓ' : Link4D Nc ↦ ℓ' ∈
        K)
            (fun ℓ' ↦ stapledLinkKer G s a U ℓ' (V ℓ')),
        ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun ℓ' : Link4D Nc ↦ ℓ' ∈ K)
            (fun ℓ' ↦ f_fac ℓ' (V ℓ')),
        hfilt_K]
      have h_in : (∏ ℓ ∈ K, f_fac ℓ (V ℓ)) =
          (∏ ℓ ∈ K, stapledLinkKer G s a U ℓ (V ℓ)) * (∏ ℓ ∈ K, h_ch ℓ (V ℓ)) :=
            by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun ℓ hℓ ↦ by simp [f_fac, hℓ]
      have h_out : (∏ ℓ' ∈ Finset.univ.filter (fun ℓ' : Link4D Nc ↦ ℓ' ∉ K),
            f_fac ℓ' (V ℓ')) =
          ∏ ℓ' ∈ Finset.univ.filter (fun ℓ' : Link4D Nc ↦ ℓ' ∉ K),
            stapledLinkKer G s a U ℓ' (V ℓ') :=
        Finset.prod_congr rfl fun ℓ' hℓ' ↦ by
          simp [f_fac, (Finset.mem_filter.mp hℓ').2]
      rw [h_in, h_out]; ring
    simp_rw [hprod_pt]
    unfold linkHaar4D
    have : IsProbabilityMeasure (probHaar G) := ⟨probHaar_univ G⟩
    rw [integral_fintype_pi_prod (probHaar G) f_fac hfac_c,
      ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun ℓ' : Link4D Nc ↦ ℓ' ∈ K),
      hfilt_K]
    have hout1 : (∏ ℓ' ∈ Finset.univ.filter (fun ℓ' : Link4D Nc ↦ ℓ' ∉ K),
        ∫ v : G, f_fac ℓ' v ∂(probHaar G)) = 1 :=
      Finset.prod_eq_one fun ℓ' hℓ' ↦ by
        have hnot : ℓ' ∉ K := (Finset.mem_filter.mp hℓ').2
        have hfeq : f_fac ℓ' = fun v ↦ stapledLinkKer G s a U ℓ' v := by
          funext v; simp [f_fac, hnot]
        rw [hfeq]; exact integral_stapledLinkKer G hs_cont a U ℓ'
    rw [hout1, mul_one]
    exact Finset.prod_congr rfl fun ℓ hℓ ↦ by
      congr 1; funext v; simp [f_fac, hℓ]
  rw [hpi_eq] at hchern_le
  refine hchern_le.trans ?_
  have hnn_int : ∀ ℓ ∈ K,
      0 ≤ ∫ v : G, stapledLinkKer G s a U ℓ v * h_ch ℓ v ∂(probHaar G) :=
    fun ℓ _ ↦ integral_nonneg fun v ↦
      mul_nonneg (stapledLinkKer_pos G hs_cont a U ℓ v).le (Real.exp_pos _).le
  have hprod_le : ∀ S : Finset (Link4D Nc),
      (∀ ℓ ∈ S, ℓ ∈ K) →
      (∏ ℓ ∈ S, ∫ v : G, stapledLinkKer G s a U ℓ v * h_ch ℓ v ∂(probHaar G)) ≤
        ∏ _ℓ ∈ S, (C_wire * Real.exp (-((1 / 16 : ℝ) * a_ker * δ_w) * β₀)) := by
    intro S
    refine Finset.induction_on S (fun _ ↦ by simp) fun ℓ S hnot ih hsub ↦ ?_
    rw [Finset.prod_insert hnot, Finset.prod_insert hnot]
    exact mul_le_mul
      (hsingle hNf hβ1 ℓ (hU_K ℓ (hsub ℓ (Finset.mem_insert_self ℓ S))))
      (ih fun ℓ' hℓ' ↦ hsub ℓ' (Finset.mem_insert_of_mem hℓ'))
      (Finset.prod_nonneg fun ℓ' hℓ' ↦
        hnn_int ℓ' (hsub ℓ' (Finset.mem_insert_of_mem hℓ')))
      (by positivity)
  calc (∏ ℓ ∈ K, ∫ v : G, stapledLinkKer G s a U ℓ v * h_ch ℓ v ∂(probHaar G))
      ≤ ∏ _ℓ ∈ K, (C_wire * Real.exp (-((1 / 16 : ℝ) * a_ker * δ_w) * β₀)) :=
        hprod_le K fun _ h ↦ h
    _ = (C_wire * Real.exp (-((1 / 16 : ℝ) * a_ker * δ_w) * β₀)) ^ K.card := by
        rw [Finset.prod_const]

/-!
## Section 3 (`BCSW3`): Master Fubini Reduction & Exact `(96 * p_plaq + 4 * p_wire) ^ |B|` Collapse
-/

/-- The set of fine plaquettes selected by a choice map `c : B → CellBadAtom4D`. -/
def selectedPlaqFinset {Nc Nf : Fin 4 → ℕ} [DecidableEq (Plaquette4D Nf)]
    (B : Finset (Site4D Nc)) (c : B → CellBadAtom4D) : Finset (Plaquette4D Nf) :=
  (Finset.univ : Finset B).biUnion fun z ↦
    match c z with
    | Sum.inl slot => {cellPlaqOfSlot (Nf := Nf) z.1 slot}
    | Sum.inr _ => ∅

/-- The set of coarse links selected by a choice map `c : B → CellBadAtom4D`. -/
def selectedWireLinkFinset {Nc : Fin 4 → ℕ} [DecidableEq (Link4D Nc)]
    (B : Finset (Site4D Nc)) (c : B → CellBadAtom4D) : Finset (Link4D Nc) :=
  (Finset.univ : Finset B).biUnion fun z ↦
    match c z with
    | Sum.inl _ => ∅
    | Sum.inr μ => {(z.1, μ)}

/-- **`BCSW3a` (`card_selectedPlaqFinset_add_wire_eq`).**
    Because `cellPlaqOfSlot` and `(z, μ)` are injective across cells `z ∈ B`, for **every**
    choice
    map `c : B → CellBadAtom4D`:
    1. `(selectedPlaqFinset B c).card = (Finset.univ.filter (fun z : B ↦ Sum.isLeft (c z))).card`;
    2. `(selectedWireLinkFinset B c).card =
        (Finset.univ.filter (fun z : B ↦ Sum.isRight (c z))).card`;
    3. `(selectedPlaqFinset B c).card + (selectedWireLinkFinset B c).card = B.card`! -/
theorem card_selectedPlaqFinset_add_wire_eq
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (B : Finset (Site4D Nc)) (c : B → CellBadAtom4D) :
    (selectedPlaqFinset (Nf := Nf) B c).card =
      (Finset.univ.filter (fun z : B ↦ Sum.isLeft (c z))).card ∧
    (selectedWireLinkFinset B c).card =
      (Finset.univ.filter (fun z : B ↦ Sum.isRight (c z))).card ∧
    (selectedPlaqFinset (Nf := Nf) B c).card +
      (selectedWireLinkFinset B c).card = B.card := by
  have hinj_p := (cellPlaqOfSlot_injective_and_mem_iff (Nc := Nc) (Nf := Nf) hNf).1
  have hcard_p : (selectedPlaqFinset (Nf := Nf) B c).card =
      (Finset.univ.filter (fun z : B ↦ Sum.isLeft (c z))).card := by
    unfold selectedPlaqFinset
    rw [Finset.card_biUnion]
    · trans (∑ z : B, if Sum.isLeft (c z) = true then 1 else 0)
      · refine Finset.sum_congr rfl fun z _ ↦ ?_
        cases c z <;> simp
      · rw [Finset.sum_boole, Nat.cast_id]
    · intro z₁ _ z₂ _ hne
      dsimp only [Function.onFun]
      cases hc1 : c z₁ with
      | inl s₁ =>
          cases hc2 : c z₂ with
          | inl s₂ =>
              dsimp only
              rw [Finset.disjoint_singleton]
              intro heq
              have hpair := @hinj_p (z₁.1, s₁) (z₂.1, s₂) heq
              exact hne (Subtype.ext (Prod.mk.inj hpair).1)
          | inr _ =>
              dsimp only
              exact Finset.disjoint_empty_right _
      | inr _ =>
          dsimp only
          exact Finset.disjoint_empty_left _
  have hcard_w : (selectedWireLinkFinset B c).card =
      (Finset.univ.filter (fun z : B ↦ Sum.isRight (c z))).card := by
    unfold selectedWireLinkFinset
    rw [Finset.card_biUnion]
    · trans (∑ z : B, if Sum.isRight (c z) = true then 1 else 0)
      · refine Finset.sum_congr rfl fun z _ ↦ ?_
        cases c z <;> simp
      · rw [Finset.sum_boole, Nat.cast_id]
    · intro z₁ _ z₂ _ hne
      dsimp only [Function.onFun]
      cases hc1 : c z₁ with
      | inl _ =>
          dsimp only
          exact Finset.disjoint_empty_left _
      | inr μ₁ =>
          cases hc2 : c z₂ with
          | inl _ =>
              dsimp only
              exact Finset.disjoint_empty_right _
          | inr μ₂ =>
              dsimp only
              rw [Finset.disjoint_singleton]
              intro heq
              exact hne (Subtype.ext (Prod.mk.inj heq).1)
  have hsum : (Finset.univ.filter (fun z : B ↦ Sum.isLeft (c z))).card +
      (Finset.univ.filter (fun z : B ↦ Sum.isRight (c z))).card = B.card := by
    have hL : (Finset.univ.filter (fun z : B ↦ Sum.isLeft (c z))).card =
        ∑ z : B, if Sum.isLeft (c z) = true then 1 else 0 := by
      rw [Finset.sum_boole, Nat.cast_id]
    have hR : (Finset.univ.filter (fun z : B ↦ Sum.isRight (c z))).card =
        ∑ z : B, if Sum.isRight (c z) = true then 1 else 0 := by
      rw [Finset.sum_boole, Nat.cast_id]
    rw [hL, hR, ← Finset.sum_add_distrib]
    trans (∑ _z : B, 1)
    · refine Finset.sum_congr rfl fun z _ ↦ ?_
      cases c z <;> rfl
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul, mul_one]
  exact ⟨hcard_p, hcard_w, by omega⟩

/-- **`BCSW3b` (`iterTowerExpect4D_badCellSet_le_sum_wilsonProb4D` &
    `iterTowerExpect4D_badCellSet_joint_weight_of_plaqSetBound` — `PoC-24` `K3`).**
    For every compact connected simple Lie group `(G, L)`, `0 < a_ker`, `0 < δ_f, δ_w` with
    `512 * δ_f ≤ δ_w`, there exists `C_wire > 0` (free of `Nc`, `B`, `β₀`) such that for
    every
    `Nc`, `1 ≤ β₀`, and **every set `B : Finset (Site4D Nc)` of bad cells**:
    1. **Master Fubini reduction**: `iterTowerExpect4D` of `(⋂ z ∈ B, cellBadStepEvent z)` is at
       most `∑ c : B → CellBadAtom4D, p_wire ^ |K(c)| * wilsonProb4D { ∀ q ∈ S_plaq(c), δ_f
       ≤ ... }`;
    2. **Exact `(96 * p_plaq + 4 * p_wire) ^ B.card` collapse**: whenever bare `wilsonProb4D` on
       `Nf = scaleBox4D 1 Nc` satisfies `∀ S, wilsonProb4D {∀ q ∈ S, δ_f ≤ ...} ≤ p_plaq
       ^ S.card`
       (`0 ≤ p_plaq`), the joint weight of `B` is at most
       `(96 * p_plaq + 4 * C_wire * Real.exp (-((1 / 16 : ℝ) * a_ker * δ_w) * β₀)) ^ B.card`!
-/
theorem iterTowerExpect4D_badCellSet_reduction_and_joint_weight
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker δ_f δ_w : ℝ} (ha : 0 < a_ker) (hδf : 0 < δ_f) (hδw : 0 < δ_w)
    (h512 : 512 * δ_f ≤ δ_w) :
    ∃ C_wire : ℝ, 0 < C_wire ∧
      ∀ (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] {β₀ : ℝ},
        1 ≤ β₀ →
        ∀ (B : Finset (Site4D Nc)),
          let Nf := scaleBox4D 1 Nc
          let hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ := fun _ ↦ rfl
          let s := L.carrier.wilsonPlaq
          let p_wire := C_wire * Real.exp (-((1 / 16 : ℝ) * a_ker * δ_w) * β₀)
          iterTowerExpect4D G s (fun _ ↦ a_ker * β₀) β₀ Nc 1
              ((⋂ z ∈ B, cellBadStepEvent L hNf δ_f δ_w z).indicator fun _ ↦ (1 : ℝ)) ≤
            (∑ c : (B → CellBadAtom4D),
              p_wire ^ (selectedWireLinkFinset B c).card *
                wilsonProb4D G s β₀ Nf
                  { U | ∀ q ∈ selectedPlaqFinset (Nf := Nf) B c,
                    δ_f ≤ (L.repDim : ℝ) - s (plaquetteHolonomy4D U q) }) ∧
          (∀ {p_plaq : ℝ}, 0 ≤ p_plaq →
            (∀ S : Finset (Plaquette4D Nf),
              wilsonProb4D G s β₀ Nf
                { U | ∀ q ∈ S, δ_f ≤ (L.repDim : ℝ) - s (plaquetteHolonomy4D U q) } ≤
                  p_plaq ^ S.card) →
            iterTowerExpect4D G s (fun _ ↦ a_ker * β₀) β₀ Nc 1
                ((⋂ z ∈ B, cellBadStepEvent L hNf δ_f δ_w z).indicator fun _ ↦ (1 : ℝ))
                  ≤
              (96 * p_plaq + 4 * p_wire) ^ B.card) := by
  obtain ⟨C_wire, hCw_pos, hlinkSet⟩ :=
    stapledBlockKer_linkSet_wire_misalignment_le L ha hδf hδw h512
  refine ⟨C_wire, hCw_pos, fun Nc _ {β₀} hβ1 B ↦ ?_⟩
  intro Nf hNf s p_wire
  let d := L.repDim
  let aSeq : ℕ → ℝ := fun _ ↦ a_ker * β₀
  have hs_cont : Continuous s := L.carrier.continuous_wilsonPlaq
  have hp_wire_nn : 0 ≤ p_wire := by dsimp [p_wire]; positivity
  let E_B : Set (ScaleTower4D G Nc 1) := ⋂ z ∈ B, cellBadStepEvent L hNf δ_f δ_w z
  have hEB_m : MeasurableSet E_B :=
    Finset.measurableSet_biInter _ fun z _ ↦ measurableSet_cellBadStepEvent L hNf δ_f δ_w z
  have hB_c : Continuous (iterTowerBoltzmann4D G s aSeq β₀ Nc 1) :=
    (continuous_iterTowerKerProd G hs_cont aSeq Nc 1).mul
      ((continuous_wilsonBoltzmann4D G hs_cont β₀).comp (continuous_towerTopConfig 1))
  have : IsProbabilityMeasure (towerHaar4D G Nc 1) := instIsProbTowerHaar4D G Nc 1
  have hZ_pos : 0 < wilsonPartition4D G s β₀ Nf := wilsonPartition4D_pos G hs_cont β₀ Nf
  have hZ_eq := iterTowerBoltzmann4D_partition_eq G hs_cont aSeq β₀ Nc 1
  let branchFn : (B → CellBadAtom4D) → ScaleTower4D G Nc 1 → ℝ := fun c p ↦
    ∏ z : B, (cellAtomEvent L hNf δ_f δ_w z.1 (c z)).indicator (fun _ ↦ (1 : ℝ)) p
  have hbranch_m : ∀ c : (B → CellBadAtom4D),
      MeasurableSet (⋂ z : B, cellAtomEvent L hNf δ_f δ_w z.1 (c z)) :=
    fun c ↦ MeasurableSet.iInter fun z ↦ measurableSet_cellAtomEvent L hNf δ_f δ_w z.1 (c z)
  have hbranch_eq_ind : ∀ (c : B → CellBadAtom4D) (p : ScaleTower4D G Nc 1),
      branchFn c p =
        (⋂ z : B, cellAtomEvent L hNf δ_f δ_w z.1 (c z)).indicator (fun _ ↦ (1 : ℝ)) p :=
    fun c p ↦ by
      dsimp only [branchFn]
      by_cases h : p ∈ ⋂ z : B, cellAtomEvent L hNf δ_f δ_w z.1 (c z)
      · rw [Set.indicator_of_mem h]
        simp only [Set.mem_iInter] at h
        exact Finset.prod_eq_one fun z _ ↦ Set.indicator_of_mem (h z) _
      · rw [Set.indicator_of_notMem h]
        simp only [Set.mem_iInter, not_forall] at h
        obtain ⟨z₀, hz₀⟩ := h
        exact Finset.prod_eq_zero (Finset.mem_univ z₀) (Set.indicator_of_notMem hz₀ _)
  have hint_ind : ∀ {A : Set (ScaleTower4D G Nc 1)}, MeasurableSet A →
      Integrable (fun p : ScaleTower4D G Nc 1 ↦
        iterTowerBoltzmann4D G s aSeq β₀ Nc 1 p * A.indicator (fun _ ↦ (1 : ℝ)) p)
        (towerHaar4D G Nc 1) := fun {A} hA ↦ by
    have heq : (fun p : ScaleTower4D G Nc 1 ↦
          iterTowerBoltzmann4D G s aSeq β₀ Nc 1 p * A.indicator (fun _ ↦ (1 : ℝ)) p) =
        A.indicator (iterTowerBoltzmann4D G s aSeq β₀ Nc 1) := by
      funext p
      by_cases h : p ∈ A
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, mul_one]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]
    rw [heq]
    exact (hB_c.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).indicator hA
  have hbranch_le : ∀ c : (B → CellBadAtom4D),
      (∫ p : ScaleTower4D G Nc 1,
        iterTowerBoltzmann4D G s aSeq β₀ Nc 1 p * branchFn c p ∂(towerHaar4D G Nc 1)) ≤
      p_wire ^ (selectedWireLinkFinset B c).card *
        wilsonProb4D G s β₀ Nf
          { U | ∀ q ∈ selectedPlaqFinset (Nf := Nf) B c,
            δ_f ≤ (d : ℝ) - s (plaquetteHolonomy4D U q) } *
        wilsonPartition4D G s β₀ Nf := fun c ↦ by
    set S_p := selectedPlaqFinset (Nf := Nf) B c
    set K_w := selectedWireLinkFinset B c
    let P_set : Set (Link4D Nf → G) :=
      { U | ∀ q ∈ S_p, δ_f ≤ (d : ℝ) - s (plaquetteHolonomy4D U q) }
    have hPset_m : MeasurableSet P_set := by
      have heq : P_set = ⋂ q ∈ S_p,
          { U : Link4D Nf → G | δ_f ≤ (d : ℝ) - s (plaquetteHolonomy4D U q) } := by
        ext U; simp [P_set]
      rw [heq]
      exact Finset.measurableSet_biInter _ fun q _ ↦
        isClosed_Ici.measurableSet.preimage
          (continuous_const.sub (hs_cont.comp (continuous_plaquetteHolonomy4D G q))).measurable
    have hint_c : Integrable (fun p : (Link4D Nc → G) × (Link4D Nf → G) ↦
        iterTowerBoltzmann4D G s aSeq β₀ Nc 1 p * branchFn c p)
        ((linkHaar4D G Nc).prod (linkHaar4D G Nf)) := by
      simp_rw [hbranch_eq_ind c]
      exact hint_ind (hbranch_m c)
    change (∫ p : (Link4D Nc → G) × (Link4D Nf → G),
        iterTowerBoltzmann4D G s aSeq β₀ Nc 1 p * branchFn c p
        ∂((linkHaar4D G Nc).prod (linkHaar4D G Nf))) ≤ _
    rw [MeasureTheory.integral_prod_symm _ hint_c]
    have hU_slice : ∀ U : Link4D Nf → G,
        (∫ V : Link4D Nc → G,
          iterTowerBoltzmann4D G s aSeq β₀ Nc 1 (V, U) * branchFn c (V, U)
          ∂(linkHaar4D G Nc)) ≤
        p_wire ^ K_w.card *
          (P_set.indicator (fun _ ↦ (1 : ℝ)) U * wilsonBoltzmann4D s β₀ U) := fun U ↦ by
      by_cases hU_good : U ∈ P_set ∧
          (∀ ℓ ∈ K_w, ∀ q ∈ cellPlaqFinset (Nf := Nf) ℓ.1,
            (d : ℝ) - s (plaquetteHolonomy4D U q) < δ_f)
      · rw [Set.indicator_of_mem hU_good.1, one_mul]
        let E_Kw : Set (Link4D Nc → G) :=
          { V' | ∀ ℓ ∈ K_w, δ_w ≤ (d : ℝ) - s ((longTwoStep U (dblSite4D ℓ.1)
            ℓ.2)⁻¹ * V' ℓ) }
        have hpt_V : ∀ V : Link4D Nc → G,
            iterTowerBoltzmann4D G s aSeq β₀ Nc 1 (V, U) * branchFn c (V, U) =
              wilsonBoltzmann4D s β₀ U *
                (stapledBlockKer G (Nf := Nf) (Nc := Nc) s (a_ker * β₀) U V *
                  E_Kw.indicator (fun _ ↦ (1 : ℝ)) V) := fun V ↦ by
          rw [hbranch_eq_ind c (V, U)]
          change (1 * stapledBlockKer G s (a_ker * β₀) U V) *
              wilsonBoltzmann4D s β₀ U * _ = _
          rw [one_mul]
          have hiff : (V, U) ∈ (⋂ z : B, cellAtomEvent L hNf δ_f δ_w z.1 (c z)) ↔ V ∈ E_Kw
            := by
            simp only [Set.mem_iInter, E_Kw, Set.mem_ofPred]
            constructor
            · intro h ℓ hℓ
              obtain ⟨z, _, hmem⟩ := Finset.mem_biUnion.mp hℓ
              cases hcz : c z with
              | inl _ => simp [hcz] at hmem
              | inr μ =>
                  simp only [hcz, Finset.mem_singleton] at hmem
                  subst hmem
                  have hz := h z
                  rw [hcz] at hz
                  exact hz.2
            · intro hV z
              cases hcz : c z with
              | inl slot =>
                  have hq_mem : cellPlaqOfSlot (Nf := Nf) z.1 slot ∈ S_p :=
                    Finset.mem_biUnion.mpr ⟨z, Finset.mem_univ z, by simp [hcz]⟩
                  exact hU_good.1 _ hq_mem
              | inr μ =>
                  have hℓ_mem : (z.1, μ) ∈ K_w :=
                    Finset.mem_biUnion.mpr ⟨z, Finset.mem_univ z, by simp [hcz]⟩
                  exact ⟨hU_good.2 (z.1, μ) hℓ_mem, hV (z.1, μ) hℓ_mem⟩
          by_cases hV : V ∈ E_Kw
          · rw [Set.indicator_of_mem (hiff.mpr hV), Set.indicator_of_mem hV]; ring
          · rw [Set.indicator_of_notMem (fun h ↦ hV (hiff.mp h)), Set.indicator_of_notMem hV]
            ring
        simp_rw [hpt_V, integral_const_mul]
        have hw := hlinkSet hNf hβ1 K_w hU_good.2
        exact (mul_le_mul_of_nonneg_left hw (Real.exp_pos _).le).trans_eq (mul_comm _ _)
      · have hzero : (fun V : Link4D Nc → G ↦
            iterTowerBoltzmann4D G s aSeq β₀ Nc 1 (V, U) * branchFn c (V, U)) =
            fun _ ↦ 0 := by
          funext V
          rw [hbranch_eq_ind c (V, U)]
          have hnot : (V, U) ∉ ⋂ z : B, cellAtomEvent L hNf δ_f δ_w z.1 (c z) := by
            intro hall
            simp only [Set.mem_iInter] at hall
            refine hU_good ⟨fun q hq ↦ ?_, fun ℓ hℓ q hq ↦ ?_⟩
            · obtain ⟨z, _, hmem⟩ := Finset.mem_biUnion.mp hq
              cases hcz : c z with
              | inl slot =>
                  simp only [hcz, Finset.mem_singleton] at hmem
                  subst hmem
                  have hz := hall z; rw [hcz] at hz; exact hz
              | inr _ => simp [hcz] at hmem
            · obtain ⟨z, _, hmem⟩ := Finset.mem_biUnion.mp hℓ
              cases hcz : c z with
              | inl _ => simp [hcz] at hmem
              | inr μ =>
                  simp only [hcz, Finset.mem_singleton] at hmem
                  subst hmem
                  have hz := hall z; rw [hcz] at hz; exact hz.1 q hq
          rw [Set.indicator_of_notMem hnot, mul_zero]
        rw [hzero, integral_zero]
        have hP_nn : 0 ≤ P_set.indicator (fun _ ↦ (1 : ℝ)) U := by
          by_cases h : U ∈ P_set
          · rw [Set.indicator_of_mem h]; exact zero_le_one
          · rw [Set.indicator_of_notMem h]
        exact mul_nonneg (pow_nonneg hp_wire_nn _) (mul_nonneg hP_nn (Real.exp_pos _).le)
    have : IsProbabilityMeasure (linkHaar4D G Nf) := linkHaar4D_isProbabilityMeasure G Nf
    have hint_P : Integrable
        (fun U : Link4D Nf → G ↦
          p_wire ^ K_w.card * (P_set.indicator (fun _ ↦ (1 : ℝ)) U * wilsonBoltzmann4D s β₀
            U))
        (linkHaar4D G Nf) := by
      have heq : (fun U : Link4D Nf → G ↦
            P_set.indicator (fun _ ↦ (1 : ℝ)) U * wilsonBoltzmann4D s β₀ U) =
          P_set.indicator (wilsonBoltzmann4D s β₀) := by
        funext U
        by_cases h : U ∈ P_set
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, one_mul]
        · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, zero_mul]
      refine Integrable.const_mul ?_ _
      rw [heq]
      exact ((continuous_wilsonBoltzmann4D G hs_cont β₀).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).indicator hPset_m
    have hmono := integral_mono hint_c.swap.integral_prod_left hint_P hU_slice
    rw [integral_const_mul] at hmono
    have hprob_eq : (∫ U : Link4D Nf → G,
          P_set.indicator (fun _ ↦ (1 : ℝ)) U * wilsonBoltzmann4D s β₀ U ∂(linkHaar4D G
            Nf)) =
        wilsonProb4D G s β₀ Nf P_set * wilsonPartition4D G s β₀ Nf := by
      unfold wilsonProb4D
      rw [div_mul_cancel₀ _ hZ_pos.ne']
      refine integral_congr_ae (Eventually.of_forall fun U ↦ ?_)
      dsimp only
      by_cases h : U ∈ P_set
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, one_mul]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, zero_mul]
    rw [hprob_eq, ← mul_assoc] at hmono
    dsimp only [Function.comp_apply, Prod.swap] at hmono
    exact hmono
  have hred : iterTowerExpect4D G s aSeq β₀ Nc 1 (E_B.indicator fun _ ↦ (1 : ℝ)) ≤
      ∑ c : (B → CellBadAtom4D),
        p_wire ^ (selectedWireLinkFinset B c).card *
          wilsonProb4D G s β₀ Nf
            { U | ∀ q ∈ selectedPlaqFinset (Nf := Nf) B c,
              δ_f ≤ (d : ℝ) - s (plaquetteHolonomy4D U q) } := by
    unfold iterTowerExpect4D
    rw [hZ_eq, div_le_iff₀ hZ_pos, Finset.sum_mul]
    have hint_sum_br : Integrable
        (fun p : ScaleTower4D G Nc 1 ↦
          ∑ c : (B → CellBadAtom4D), iterTowerBoltzmann4D G s aSeq β₀ Nc 1 p * branchFn c p)
        (towerHaar4D G Nc 1) :=
      MeasureTheory.integrable_finsetSum _ fun c _ ↦ by
        simp_rw [hbranch_eq_ind c]; exact hint_ind (hbranch_m c)
    have hsum_int := MeasureTheory.integral_finsetSum (Finset.univ : Finset (B → CellBadAtom4D))
      (f := fun c (p : ScaleTower4D G Nc 1) ↦
        iterTowerBoltzmann4D G s aSeq β₀ Nc 1 p * branchFn c p)
      (fun c _ ↦ by simp_rw [hbranch_eq_ind c]; exact hint_ind (hbranch_m c))
    have hmono1 : (∫ p : ScaleTower4D G Nc 1,
          iterTowerBoltzmann4D G s aSeq β₀ Nc 1 p * E_B.indicator (fun _ ↦ (1 : ℝ)) p
          ∂(towerHaar4D G Nc 1)) ≤
        ∑ c : (B → CellBadAtom4D),
          ∫ p : ScaleTower4D G Nc 1,
            iterTowerBoltzmann4D G s aSeq β₀ Nc 1 p * branchFn c p ∂(towerHaar4D G Nc 1) := by
      rw [← hsum_int]
      refine integral_mono (hint_ind hEB_m) hint_sum_br fun p ↦ ?_
      dsimp only
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        ((cellBadStepEvent_eq_iUnion_and_badCellSet_indicator_le L hNf δ_f δ_w).2 B p)
        (mul_pos (iterTowerKerProd_pos G hs_cont aSeq Nc 1 p) (Real.exp_pos _)).le
    exact hmono1.trans (Finset.sum_le_sum fun c _ ↦ hbranch_le c)
  refine ⟨hred, fun {p_plaq} hp_nn hplaq_bd ↦ hred.trans ?_⟩
  let atomWt : CellBadAtom4D → ℝ
    | Sum.inl _ => p_plaq
    | Sum.inr _ => p_wire
  have hterm_eq : ∀ c : (B → CellBadAtom4D),
      p_wire ^ (selectedWireLinkFinset B c).card *
          p_plaq ^ (selectedPlaqFinset (Nf := Nf) B c).card =
        ∏ z : B, atomWt (c z) := fun c ↦ by
    obtain ⟨hcp, hcw, _⟩ := card_selectedPlaqFinset_add_wire_eq (Nc := Nc) (Nf := Nf) hNf B c
    rw [hcp, hcw, ← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun z : B ↦ Sum.isLeft (c z)) (fun z ↦ atomWt (c z))]
    have hL : (∏ z ∈ Finset.univ.filter (fun z : B ↦ Sum.isLeft (c z)), atomWt (c z)) =
        p_plaq ^ (Finset.univ.filter (fun z : B ↦ Sum.isLeft (c z))).card := by
      rw [← Finset.prod_const]
      refine Finset.prod_congr rfl fun z hz ↦ ?_
      have hl : Sum.isLeft (c z) = true := (Finset.mem_filter.mp hz).2
      cases hcz : c z <;> simp [hcz, atomWt] at hl ⊢
    have hR : (∏ z ∈ Finset.univ.filter (fun z : B ↦ ¬(Sum.isLeft (c z) = true)),
          atomWt (c z)) =
        p_wire ^ (Finset.univ.filter (fun z : B ↦ Sum.isRight (c z))).card := by
      have hfeq : Finset.univ.filter (fun z : B ↦ ¬(Sum.isLeft (c z) = true)) =
          Finset.univ.filter (fun z : B ↦ Sum.isRight (c z)) := by
        ext z; cases c z <;> simp
      rw [hfeq, ← Finset.prod_const]
      refine Finset.prod_congr rfl fun z hz ↦ ?_
      have hr : Sum.isRight (c z) = true := (Finset.mem_filter.mp hz).2
      cases hcz : c z <;> simp [hcz, atomWt] at hr ⊢
    rw [hL, hR, mul_comm]
  calc (∑ c : (B → CellBadAtom4D),
          p_wire ^ (selectedWireLinkFinset B c).card *
            wilsonProb4D G s β₀ Nf
              { U | ∀ q ∈ selectedPlaqFinset (Nf := Nf) B c,
                δ_f ≤ (d : ℝ) - s (plaquetteHolonomy4D U q) })
      ≤ ∑ c : (B → CellBadAtom4D),
          p_wire ^ (selectedWireLinkFinset B c).card *
            p_plaq ^ (selectedPlaqFinset (Nf := Nf) B c).card :=
        Finset.sum_le_sum fun c _ ↦
          mul_le_mul_of_nonneg_left (hplaq_bd _) (pow_nonneg hp_wire_nn _)
    _ = ∑ c : (B → CellBadAtom4D), ∏ z : B, atomWt (c z) :=
        Finset.sum_congr rfl fun c _ ↦ hterm_eq c
    _ = ∏ _z : B, ∑ a : CellBadAtom4D, atomWt a :=
        (Fintype.prod_sum (fun (_ : B) (a : CellBadAtom4D) ↦ atomWt a)).symm
    _ = (96 * p_plaq + 4 * p_wire) ^ B.card := by
        have hatom_sum : (∑ a : CellBadAtom4D, atomWt a) = 96 * p_plaq + 4 * p_wire := by
          rw [Fintype.sum_sum_type]
          dsimp only [atomWt]
          have hc96 := card_cellPlaqSlot4D_and_atom4D.1
          have hc4 : Fintype.card (Fin 4) = 4 := by decide
          simp only [Finset.sum_const, Finset.card_univ, hc96, hc4, nsmul_eq_mul]
          norm_num
        rw [hatom_sum, Finset.prod_const, Finset.card_univ, Fintype.card_coe]

/-!
## Section 4 (`BCSW4`): Direct Unconditional Root-858 (`orbit_plaquetteSet_largeField_bound`) Weld
-/

/-- The `4` odd-`(2, 3)` parity masks `(b₀, b₁) ↦ ![b₀, b₁, true, true]` in one coarse
    cell. -/
def orbit01CellMask (b : Bool × Bool) : Fin 4 → Bool
  | ⟨0, _⟩ => b.1
  | ⟨1, _⟩ => b.2
  | ⟨2, _⟩ => true
  | ⟨3, _⟩ => true

/-- Single-orbit (`plane (0, 1)` at odd `(2 k₂ + 1, 2 k₃ + 1)`, `4` fine plaquettes per cell) +
    `4`-coupler cell-smooth bad event at coarse cell `z : Site4D Nc`. -/
def cellOrbit01AndWireBadEvent
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (δ_f δ_w : ℝ) (z : Site4D Nc) :
    Set ((Link4D Nc → G) × (Link4D Nf → G)) :=
  { p |
    (∃ b : Bool × Bool,
      δ_f ≤ (L.repDim : ℝ) - L.carrier.wilsonPlaq
        (plaquetteHolonomy4D p.2
          (blockSite4D (Nf := Nf) z (orbit01CellMask b), ⟨(0, 1), lt01⟩))) ∨
    (∃ μ : Fin 4, p ∈ cellSmoothWireBadEvent L hNf δ_f δ_w z μ) }

/-- **`BCSW4` (`iterTowerExpect4D_orbit01AndWireBadCellSet_joint_weight_le`).**
    **Unconditional Root-858 + `BCSW2` joint multi-cell bad-event theorem** (zero unproved
    premises!): for every compact connected simple Lie group `(G, L)`, `0 < a_ker`, `0 < δ_f, δ_w`
    with `512 * δ_f ≤ δ_w`, there exist `C_joint > 0` and `c_joint > 0` (strictly free of `Nc`,
    `B`, and `β₀`) such that on every box `Nc` with `Nc 2 = 2 * n₂'` and `Nc 3 = 2 * n₃'`,
    for
    every `1 ≤ β₀` and **every set `B : Finset (Site4D Nc)` of coarse cells**:
    `iterTowerExpect4D G L.carrier.wilsonPlaq (fun _ ↦ a_ker * β₀) β₀ Nc 1
      ((⋂ z ∈ B, cellOrbit01AndWireBadEvent L (fun _ ↦ rfl) δ_f δ_w z).indicator 1) ≤
      (C_joint * Real.exp (-c_joint * β₀)) ^ B.card`! -/
theorem iterTowerExpect4D_orbit01AndWireBadCellSet_joint_weight_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker δ_f δ_w : ℝ} (ha : 0 < a_ker) (hδf : 0 < δ_f) (hδw : 0 < δ_w)
    (h512 : 512 * δ_f ≤ δ_w) :
    ∃ C_joint c_joint : ℝ, 0 < C_joint ∧ 0 < c_joint ∧
      ∀ (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (n₂' n₃' : ℕ),
        Nc 2 = 2 * n₂' → Nc 3 = 2 * n₃' →
        ∀ {β₀ : ℝ}, 1 ≤ β₀ →
        ∀ (B : Finset (Site4D Nc)),
          iterTowerExpect4D G L.carrier.wilsonPlaq (fun _ ↦ a_ker * β₀) β₀ Nc 1
              ((⋂ z ∈ B,
                cellOrbit01AndWireBadEvent L (Nf := scaleBox4D 1 Nc) (fun _ ↦ rfl)
                  δ_f δ_w z).indicator fun _ ↦ (1 : ℝ)) ≤
            (C_joint * Real.exp (-c_joint * β₀)) ^ B.card := by
  let s := L.carrier.wilsonPlaq
  have hs_cont : Continuous s := L.carrier.continuous_wilsonPlaq
  have hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u := L.carrier.wilsonPlaq_conj
  have hs_inv : ∀ u : G, s u⁻¹ = s u := L.carrier.wilsonPlaq_inv
  have hs1 : s 1 = (L.repDim : ℝ) :=
    Aperanton.CarrierSmallBallRate4D.charPlaq_one_dim L.carrier.rep
  have hs_max : ∀ g : G, s g ≤ s 1 := fun g ↦ by
    rw [hs1]; exact (le_abs_self _).trans (abs_charPlaq_le_dim G L.carrier.rep g)
  obtain ⟨C_858, hC858_pos, h858⟩ :=
    orbit_plaquetteSet_largeField_bound (G := G) hs_cont hs_conj hs_inv hs_max hδf
  obtain ⟨C_wire, hCw_pos, hlinkSet⟩ :=
    stapledBlockKer_linkSet_wire_misalignment_le L ha hδf hδw h512
  let C_joint : ℝ := 4 * C_858 + 4 * C_wire
  let c_joint : ℝ := min (δ_f / 4) ((1 / 16 : ℝ) * a_ker * δ_w)
  have hCj_pos : 0 < C_joint := by dsimp [C_joint]; positivity
  have hcj_pos : 0 < c_joint := lt_min (by positivity) (by positivity)
  refine ⟨C_joint, c_joint, hCj_pos, hcj_pos, fun Nc _ n₂' n₃' h2 h3 {β₀} hβ1 B ↦ ?_⟩
  let Nf := scaleBox4D 1 Nc
  have hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ := fun _ ↦ rfl
  let d := L.repDim
  let aSeq : ℕ → ℝ := fun _ ↦ a_ker * β₀
  let p_plaq : ℝ := C_858 * Real.exp (-(β₀ * δ_f / 4))
  let p_wire : ℝ := C_wire * Real.exp (-((1 / 16 : ℝ) * a_ker * δ_w) * β₀)
  have hp_plaq_nn : 0 ≤ p_plaq := by dsimp [p_plaq]; positivity
  have hp_wire_nn : 0 ≤ p_wire := by dsimp [p_wire]; positivity
  let Atom8 := (Bool × Bool) ⊕ Fin 4
  let orbitIdxOf : Site4D Nc → Bool × Bool →
      ZMod (Nf 0) × ZMod (Nf 1) × ZMod (Nc 2) × ZMod (Nc 3) :=
    fun z b ↦
      let y := blockSite4D (Nf := Nf) z (orbit01CellMask b)
      (y 0, y 1, z 2, z 3)
  have horbit_site : ∀ (z : Site4D Nc) (b : Bool × Bool),
      blockSite4D (Nf := Nf) z (orbit01CellMask b) =
        mkSite4D (N := Nf) (blockSite4D (Nf := Nf) z (orbit01CellMask b) 0)
          (blockSite4D (Nf := Nf) z (orbit01CellMask b) 1)
          ((2 * (z 2).val + 1 : ℕ) : ZMod (Nf 2))
          ((2 * (z 3).val + 1 : ℕ) : ZMod (Nf 3)) := fun z b ↦ by
    funext μ
    fin_cases μ
    · rfl
    · rfl
    · change (dblSite4D (Nf := Nf) z + fineOffset (Nf := Nf) (orbit01CellMask b)) 2 = _
      simp [dblSite4D, fineOffset, orbit01CellMask, boolStep, mkSite4D]
    · change (dblSite4D (Nf := Nf) z + fineOffset (Nf := Nf) (orbit01CellMask b)) 3 = _
      simp [dblSite4D, fineOffset, orbit01CellMask, boolStep, mkSite4D]
  have horbit_inj : Function.Injective
      (fun p : Site4D Nc × (Bool × Bool) ↦ orbitIdxOf p.1 p.2) := by
    rintro ⟨z₁, b₁⟩ ⟨z₂, b₂⟩ h
    have hy0 : blockSite4D (Nf := Nf) z₁ (orbit01CellMask b₁) 0 =
        blockSite4D (Nf := Nf) z₂ (orbit01CellMask b₂) 0 := (Prod.mk.inj h).1
    have hrest := (Prod.mk.inj h).2
    have hy1 : blockSite4D (Nf := Nf) z₁ (orbit01CellMask b₁) 1 =
        blockSite4D (Nf := Nf) z₂ (orbit01CellMask b₂) 1 := (Prod.mk.inj hrest).1
    have hz2 : z₁ 2 = z₂ 2 := (Prod.mk.inj (Prod.mk.inj hrest).2).1
    have hz3 : z₁ 3 = z₂ 3 := (Prod.mk.inj (Prod.mk.inj hrest).2).2
    have hsite : blockSiteEquiv hNf (z₁, orbit01CellMask b₁) =
        blockSiteEquiv hNf (z₂, orbit01CellMask b₂) := by
      change blockSite4D (Nf := Nf) z₁ (orbit01CellMask b₁) =
        blockSite4D (Nf := Nf) z₂ (orbit01CellMask b₂)
      rw [horbit_site z₁ b₁, horbit_site z₂ b₂, hy0, hy1, hz2, hz3]
    have hpair := (blockSiteEquiv hNf).injective hsite
    have hm := (Prod.mk.inj hpair).2
    have hb0 : b₁.1 = b₂.1 := congrFun hm 0
    have hb1 : b₁.2 = b₂.2 := congrFun hm 1
    exact Prod.ext (Prod.mk.inj hpair).1 (Prod.ext hb0 hb1)
  let atom8Event : Site4D Nc → Atom8 → Set ((Link4D Nc → G) × (Link4D Nf → G))
    | z, Sum.inl b =>
        cellAtomEvent L hNf δ_f δ_w z (Sum.inl (orbit01CellMask b, ⟨(0, 1), lt01⟩))
    | z, Sum.inr μ =>
        cellAtomEvent L hNf δ_f δ_w z (Sum.inr μ)
  have hatom8_m : ∀ (z : Site4D Nc) (a : Atom8), MeasurableSet (atom8Event z a) := fun z a ↦ by
    cases a <;> exact measurableSet_cellAtomEvent L hNf δ_f δ_w z _
  let E_B : Set (ScaleTower4D G Nc 1) := ⋂ z ∈ B, cellOrbit01AndWireBadEvent L hNf δ_f δ_w z
  have hcell_eq : ∀ z : Site4D Nc,
      cellOrbit01AndWireBadEvent L hNf δ_f δ_w z = ⋃ a : Atom8, atom8Event z a := fun z ↦ by
    ext p; simp only [cellOrbit01AndWireBadEvent, Set.mem_ofPred, Set.mem_iUnion]
    constructor
    · rintro (⟨b, hb⟩ | ⟨μ, hμ⟩)
      · exact ⟨Sum.inl b, hb⟩
      · exact ⟨Sum.inr μ, hμ⟩
    · rintro ⟨b | μ, ha⟩
      · exact Or.inl ⟨b, ha⟩
      · exact Or.inr ⟨μ, ha⟩
  have hEB_m : MeasurableSet E_B :=
    Finset.measurableSet_biInter _ fun z _ ↦ by
      rw [hcell_eq z]; exact MeasurableSet.iUnion fun a ↦ hatom8_m z a
  have hpt_ind : ∀ p : ScaleTower4D G Nc 1,
      E_B.indicator (fun _ ↦ (1 : ℝ)) p ≤
        ∑ c : (B → Atom8),
          ∏ z : B, (atom8Event z.1 (c z)).indicator (fun _ ↦ (1 : ℝ)) p := fun p ↦ by
    rw [← Fintype.prod_sum (fun (z : B) (a : Atom8) ↦
      (atom8Event z.1 a).indicator (fun _ ↦ (1 : ℝ)) p)]
    have hnn : ∀ (z : Site4D Nc) (a : Atom8),
        0 ≤ (atom8Event z a).indicator (fun _ ↦ (1 : ℝ)) p := fun z a ↦ by
      by_cases h : p ∈ atom8Event z a
      · rw [Set.indicator_of_mem h]; exact zero_le_one
      · rw [Set.indicator_of_notMem h]
    by_cases hp : p ∈ E_B
    · rw [Set.indicator_of_mem hp]
      refine Finset.prod_induction _ (fun x : ℝ ↦ 1 ≤ x)
        (fun u v hu hv ↦ one_le_mul_of_one_le_of_one_le hu hv) le_rfl fun z _ ↦ ?_
      have hz : p ∈ cellOrbit01AndWireBadEvent L hNf δ_f δ_w z.1 := by
        simp only [E_B, Set.mem_iInter] at hp; exact hp z.1 z.2
      rw [hcell_eq z.1, Set.mem_iUnion] at hz
      obtain ⟨a₀, ha₀⟩ := hz
      have hs0 := Finset.single_le_sum
        (f := fun a : Atom8 ↦ (atom8Event z.1 a).indicator (fun _ ↦ (1 : ℝ)) p)
        (fun a _ ↦ hnn z.1 a) (Finset.mem_univ a₀)
      rwa [Set.indicator_of_mem ha₀] at hs0
    · rw [Set.indicator_of_notMem hp]
      exact Finset.prod_nonneg fun z _ ↦ Finset.sum_nonneg fun a _ ↦ hnn z.1 a
  let selOrb : (B → Atom8) →
      Finset (ZMod (Nf 0) × ZMod (Nf 1) × ZMod (Nc 2) × ZMod (Nc 3)) :=
    fun c ↦ (Finset.univ : Finset B).biUnion fun z ↦
      match c z with
      | Sum.inl b => {orbitIdxOf z.1 b}
      | Sum.inr _ => ∅
  let selWire : (B → Atom8) → Finset (Link4D Nc) :=
    fun c ↦ (Finset.univ : Finset B).biUnion fun z ↦
      match c z with
      | Sum.inl _ => ∅
      | Sum.inr μ => {(z.1, μ)}
  have hcards8 : ∀ c : (B → Atom8),
      (selOrb c).card = (Finset.univ.filter (fun z : B ↦ Sum.isLeft (c z))).card ∧
      (selWire c).card = (Finset.univ.filter (fun z : B ↦ Sum.isRight (c z))).card := fun c ↦ by
    refine ⟨?_, ?_⟩
    · dsimp only [selOrb]
      rw [Finset.card_biUnion]
      · trans (∑ z : B, if Sum.isLeft (c z) = true then 1 else 0)
        · refine Finset.sum_congr rfl fun z _ ↦ ?_; cases c z <;> simp
        · rw [Finset.sum_boole, Nat.cast_id]
      · intro z₁ _ z₂ _ hne
        dsimp only [Function.onFun]
        cases hc1 : c z₁ with
        | inl b₁ =>
            cases hc2 : c z₂ with
            | inl b₂ =>
                dsimp only
                rw [Finset.disjoint_singleton]
                intro heq
                exact hne (Subtype.ext (Prod.mk.inj (horbit_inj heq)).1)
            | inr _ =>
                dsimp only
                exact Finset.disjoint_empty_right _
        | inr _ =>
            dsimp only
            exact Finset.disjoint_empty_left _
    · dsimp only [selWire]
      rw [Finset.card_biUnion]
      · trans (∑ z : B, if Sum.isRight (c z) = true then 1 else 0)
        · refine Finset.sum_congr rfl fun z _ ↦ ?_; cases c z <;> simp
        · rw [Finset.sum_boole, Nat.cast_id]
      · intro z₁ _ z₂ _ hne
        dsimp only [Function.onFun]
        cases hc1 : c z₁ with
        | inl _ =>
            dsimp only
            exact Finset.disjoint_empty_left _
        | inr μ₁ =>
            cases hc2 : c z₂ with
            | inl _ =>
                dsimp only
                exact Finset.disjoint_empty_right _
            | inr μ₂ =>
                dsimp only
                rw [Finset.disjoint_singleton]
                intro heq; exact hne (Subtype.ext (Prod.mk.inj heq).1)
  have hB_c : Continuous (iterTowerBoltzmann4D G s aSeq β₀ Nc 1) :=
    (continuous_iterTowerKerProd G hs_cont aSeq Nc 1).mul
      ((continuous_wilsonBoltzmann4D G hs_cont β₀).comp (continuous_towerTopConfig 1))
  have : IsProbabilityMeasure (towerHaar4D G Nc 1) := instIsProbTowerHaar4D G Nc 1
  have hZ_pos : 0 < wilsonPartition4D G s β₀ Nf := wilsonPartition4D_pos G hs_cont β₀ Nf
  have hZ_eq := iterTowerBoltzmann4D_partition_eq G hs_cont aSeq β₀ Nc 1
  let br8 : (B → Atom8) → ScaleTower4D G Nc 1 → ℝ := fun c p ↦
    ∏ z : B, (atom8Event z.1 (c z)).indicator (fun _ ↦ (1 : ℝ)) p
  have hbr8_eq : ∀ (c : B → Atom8) (p : ScaleTower4D G Nc 1),
      br8 c p = (⋂ z : B, atom8Event z.1 (c z)).indicator (fun _ ↦ (1 : ℝ)) p := fun c p ↦
        by
    dsimp only [br8]
    by_cases h : p ∈ ⋂ z : B, atom8Event z.1 (c z)
    · rw [Set.indicator_of_mem h]; simp only [Set.mem_iInter] at h
      exact Finset.prod_eq_one fun z _ ↦ Set.indicator_of_mem (h z) _
    · rw [Set.indicator_of_notMem h]; simp only [Set.mem_iInter, not_forall] at h
      obtain ⟨z₀, hz₀⟩ := h
      exact Finset.prod_eq_zero (Finset.mem_univ z₀) (Set.indicator_of_notMem hz₀ _)
  have hint_ind : ∀ {A : Set (ScaleTower4D G Nc 1)}, MeasurableSet A →
      Integrable (fun p : ScaleTower4D G Nc 1 ↦
        iterTowerBoltzmann4D G s aSeq β₀ Nc 1 p * A.indicator (fun _ ↦ (1 : ℝ)) p)
        (towerHaar4D G Nc 1) := fun {A} hA ↦ by
    have heq : (fun p : ScaleTower4D G Nc 1 ↦
          iterTowerBoltzmann4D G s aSeq β₀ Nc 1 p * A.indicator (fun _ ↦ (1 : ℝ)) p) =
        A.indicator (iterTowerBoltzmann4D G s aSeq β₀ Nc 1) := by
      funext p
      by_cases h : p ∈ A
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, mul_one]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]
    rw [heq]
    exact (hB_c.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).indicator hA
  have hbr8_le : ∀ c : (B → Atom8),
      (∫ p : ScaleTower4D G Nc 1,
        iterTowerBoltzmann4D G s aSeq β₀ Nc 1 p * br8 c p ∂(towerHaar4D G Nc 1)) ≤
      p_wire ^ (selWire c).card * p_plaq ^ (selOrb c).card *
        wilsonPartition4D G s β₀ Nf := fun c ↦ by
    let O_set : Set (Link4D Nf → G) :=
      { U | ∀ i ∈ selOrb c, δ_f ≤ s 1 - orbitPlaqVal s Nc U i.1 i.2.1 i.2.2.1 i.2.2.2 }
    have hOset_m : MeasurableSet O_set := by
      have heq : O_set = ⋂ i ∈ selOrb c,
          { U : Link4D Nf → G |
            δ_f ≤ s 1 - orbitPlaqVal s Nc U i.1 i.2.1 i.2.2.1 i.2.2.2 } := by
        ext U; simp [O_set]
      rw [heq]
      exact Finset.measurableSet_biInter _ fun i _ ↦
        isClosed_Ici.measurableSet.preimage
          (continuous_const.sub (continuous_plaqVal hs_cont 0 1 lt01 _)).measurable
    have horb_val : ∀ (U : Link4D Nf → G) (z : Site4D Nc) (b : Bool × Bool),
        s 1 - orbitPlaqVal s Nc U (orbitIdxOf z b).1 (orbitIdxOf z b).2.1
            (orbitIdxOf z b).2.2.1 (orbitIdxOf z b).2.2.2 =
          (d : ℝ) - s (plaquetteHolonomy4D U
            (blockSite4D (Nf := Nf) z (orbit01CellMask b), ⟨(0, 1), lt01⟩)) := fun U z b ↦ by
      rw [hs1]; congr 1
      unfold orbitPlaqVal plaqVal
      dsimp only [orbitIdxOf]
      rw [← horbit_site z b]
    have hint_c : Integrable (fun p : (Link4D Nc → G) × (Link4D Nf → G) ↦
        iterTowerBoltzmann4D G s aSeq β₀ Nc 1 p * br8 c p)
        ((linkHaar4D G Nc).prod (linkHaar4D G Nf)) := by
      simp_rw [hbr8_eq c]
      exact hint_ind (MeasurableSet.iInter fun z ↦ hatom8_m z.1 (c z))
    change (∫ p : (Link4D Nc → G) × (Link4D Nf → G),
        iterTowerBoltzmann4D G s aSeq β₀ Nc 1 p * br8 c p
        ∂((linkHaar4D G Nc).prod (linkHaar4D G Nf))) ≤ _
    rw [MeasureTheory.integral_prod_symm _ hint_c]
    have hU_slice : ∀ U : Link4D Nf → G,
        (∫ V : Link4D Nc → G,
          iterTowerBoltzmann4D G s aSeq β₀ Nc 1 (V, U) * br8 c (V, U)
          ∂(linkHaar4D G Nc)) ≤
        p_wire ^ (selWire c).card *
          (O_set.indicator (fun _ ↦ (1 : ℝ)) U * wilsonBoltzmann4D s β₀ U) := fun U ↦ by
      by_cases hU_good : U ∈ O_set ∧
          (∀ ℓ ∈ selWire c, ∀ q ∈ cellPlaqFinset (Nf := Nf) ℓ.1,
            (d : ℝ) - s (plaquetteHolonomy4D U q) < δ_f)
      · rw [Set.indicator_of_mem hU_good.1, one_mul]
        let E_Kw : Set (Link4D Nc → G) :=
          { V' | ∀ ℓ ∈ selWire c,
            δ_w ≤ (d : ℝ) - s ((longTwoStep U (dblSite4D ℓ.1) ℓ.2)⁻¹ * V' ℓ) }
        have hpt_V : ∀ V : Link4D Nc → G,
            iterTowerBoltzmann4D G s aSeq β₀ Nc 1 (V, U) * br8 c (V, U) =
              wilsonBoltzmann4D s β₀ U *
                (stapledBlockKer G (Nf := Nf) (Nc := Nc) s (a_ker * β₀) U V *
                  E_Kw.indicator (fun _ ↦ (1 : ℝ)) V) := fun V ↦ by
          rw [hbr8_eq c (V, U)]
          change (1 * stapledBlockKer G s (a_ker * β₀) U V) *
              wilsonBoltzmann4D s β₀ U * _ = _
          rw [one_mul]
          have hiff : (V, U) ∈ (⋂ z : B, atom8Event z.1 (c z)) ↔ V ∈ E_Kw := by
            simp only [Set.mem_iInter, E_Kw, Set.mem_ofPred]
            constructor
            · intro h ℓ hℓ
              obtain ⟨z, _, hmem⟩ := Finset.mem_biUnion.mp hℓ
              cases hcz : c z with
              | inl _ => simp [hcz] at hmem
              | inr μ =>
                  simp only [hcz, Finset.mem_singleton] at hmem
                  subst hmem
                  have hz := h z; rw [hcz] at hz; exact hz.2
            · intro hV z
              cases hcz : c z with
              | inl b =>
                  have hi : orbitIdxOf z.1 b ∈ selOrb c :=
                    Finset.mem_biUnion.mpr ⟨z, Finset.mem_univ z, by simp [hcz]⟩
                  have ho := hU_good.1 _ hi
                  rw [horb_val U z.1 b] at ho
                  exact ho
              | inr μ =>
                  have hℓ : (z.1, μ) ∈ selWire c :=
                    Finset.mem_biUnion.mpr ⟨z, Finset.mem_univ z, by simp [hcz]⟩
                  exact ⟨hU_good.2 (z.1, μ) hℓ, hV (z.1, μ) hℓ⟩
          by_cases hV : V ∈ E_Kw
          · rw [Set.indicator_of_mem (hiff.mpr hV), Set.indicator_of_mem hV]; ring
          · rw [Set.indicator_of_notMem (fun h ↦ hV (hiff.mp h)), Set.indicator_of_notMem hV]
            ring
        simp_rw [hpt_V, integral_const_mul]
        have hw := hlinkSet hNf hβ1 (selWire c) hU_good.2
        exact (mul_le_mul_of_nonneg_left hw (Real.exp_pos _).le).trans_eq (mul_comm _ _)
      · have hzero : (fun V : Link4D Nc → G ↦
            iterTowerBoltzmann4D G s aSeq β₀ Nc 1 (V, U) * br8 c (V, U)) = fun _ ↦ 0 := by
          funext V; rw [hbr8_eq c (V, U)]
          have hnot : (V, U) ∉ ⋂ z : B, atom8Event z.1 (c z) := by
            intro hall; simp only [Set.mem_iInter] at hall
            refine hU_good ⟨fun i hi ↦ ?_, fun ℓ hℓ q hq ↦ ?_⟩
            · obtain ⟨z, _, hmem⟩ := Finset.mem_biUnion.mp hi
              cases hcz : c z with
              | inl b =>
                  simp only [hcz, Finset.mem_singleton] at hmem
                  subst hmem
                  have hz := hall z; rw [hcz] at hz
                  rw [horb_val U z.1 b]; exact hz
              | inr _ => simp [hcz] at hmem
            · obtain ⟨z, _, hmem⟩ := Finset.mem_biUnion.mp hℓ
              cases hcz : c z with
              | inl _ => simp [hcz] at hmem
              | inr μ =>
                  simp only [hcz, Finset.mem_singleton] at hmem
                  subst hmem
                  have hz := hall z; rw [hcz] at hz; exact hz.1 q hq
          rw [Set.indicator_of_notMem hnot, mul_zero]
        rw [hzero, integral_zero]
        have hO_nn : 0 ≤ O_set.indicator (fun _ ↦ (1 : ℝ)) U := by
          by_cases h : U ∈ O_set
          · rw [Set.indicator_of_mem h]; exact zero_le_one
          · rw [Set.indicator_of_notMem h]
        exact mul_nonneg (pow_nonneg hp_wire_nn _) (mul_nonneg hO_nn (Real.exp_pos _).le)
    have : IsProbabilityMeasure (linkHaar4D G Nf) := linkHaar4D_isProbabilityMeasure G Nf
    have hint_O : Integrable
        (fun U : Link4D Nf → G ↦
          p_wire ^ (selWire c).card *
            (O_set.indicator (fun _ ↦ (1 : ℝ)) U * wilsonBoltzmann4D s β₀ U))
        (linkHaar4D G Nf) := by
      have heq : (fun U : Link4D Nf → G ↦
            O_set.indicator (fun _ ↦ (1 : ℝ)) U * wilsonBoltzmann4D s β₀ U) =
          O_set.indicator (wilsonBoltzmann4D s β₀) := by
        funext U
        by_cases h : U ∈ O_set
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, one_mul]
        · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, zero_mul]
      refine Integrable.const_mul ?_ _
      rw [heq]
      exact ((continuous_wilsonBoltzmann4D G hs_cont β₀).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).indicator hOset_m
    have hmono := integral_mono hint_c.swap.integral_prod_left hint_O hU_slice
    rw [integral_const_mul] at hmono
    have hprob_eq : (∫ U : Link4D Nf → G,
          O_set.indicator (fun _ ↦ (1 : ℝ)) U * wilsonBoltzmann4D s β₀ U ∂(linkHaar4D G
            Nf)) =
        wilsonProb4D G s β₀ Nf O_set * wilsonPartition4D G s β₀ Nf := by
      unfold wilsonProb4D
      rw [div_mul_cancel₀ _ hZ_pos.ne']
      refine integral_congr_ae (Eventually.of_forall fun U ↦ ?_)
      dsimp only
      by_cases h : U ∈ O_set
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, one_mul]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, zero_mul]
    rw [hprob_eq, ← mul_assoc] at hmono
    dsimp only [Function.comp_apply, Prod.swap] at hmono
    have h858_c : wilsonProb4D G s β₀ Nf O_set ≤ p_plaq ^ (selOrb c).card :=
      h858 β₀ (by linarith only [hβ1]) Nf Nc n₂' n₃' hNf h2 h3 (selOrb c)
    have hm_858 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h858_c (pow_nonneg hp_wire_nn (selWire c).card)) hZ_pos.le
    exact hmono.trans hm_858
  unfold iterTowerExpect4D
  rw [hZ_eq, div_le_iff₀ hZ_pos]
  have hint_sum8 : Integrable
      (fun p : ScaleTower4D G Nc 1 ↦
        ∑ c : (B → Atom8), iterTowerBoltzmann4D G s aSeq β₀ Nc 1 p * br8 c p)
      (towerHaar4D G Nc 1) :=
    MeasureTheory.integrable_finsetSum _ fun c _ ↦ by
      simp_rw [hbr8_eq c]; exact hint_ind (MeasurableSet.iInter fun z ↦ hatom8_m z.1 (c z))
  have hsum_int8 := MeasureTheory.integral_finsetSum (Finset.univ : Finset (B → Atom8))
    (f := fun c (p : ScaleTower4D G Nc 1) ↦
      iterTowerBoltzmann4D G s aSeq β₀ Nc 1 p * br8 c p)
    (fun c _ ↦ by
      simp_rw [hbr8_eq c]; exact hint_ind (MeasurableSet.iInter fun z ↦ hatom8_m z.1 (c z)))
  have hmono_all : (∫ p : ScaleTower4D G Nc 1,
        iterTowerBoltzmann4D G s aSeq β₀ Nc 1 p * E_B.indicator (fun _ ↦ (1 : ℝ)) p
        ∂(towerHaar4D G Nc 1)) ≤
      (∑ c : (B → Atom8), p_wire ^ (selWire c).card * p_plaq ^ (selOrb c).card) *
        wilsonPartition4D G s β₀ Nf := by
    rw [Finset.sum_mul]
    refine (?_ : _ ≤ ∑ c : (B → Atom8),
      ∫ p, iterTowerBoltzmann4D G s aSeq β₀ Nc 1 p * br8 c p ∂(towerHaar4D G Nc 1)).trans
      (Finset.sum_le_sum fun c _ ↦ hbr8_le c)
    rw [← hsum_int8]
    refine integral_mono (hint_ind hEB_m) hint_sum8 fun p ↦ ?_
    dsimp only; rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hpt_ind p)
      (mul_pos (iterTowerKerProd_pos G hs_cont aSeq Nc 1 p) (Real.exp_pos _)).le
  refine hmono_all.trans (mul_le_mul_of_nonneg_right ?_ hZ_pos.le)
  let wt8 : Atom8 → ℝ
    | Sum.inl _ => p_plaq
    | Sum.inr _ => p_wire
  have hcollapse8 : (∑ c : (B → Atom8),
        p_wire ^ (selWire c).card * p_plaq ^ (selOrb c).card) =
      (4 * p_plaq + 4 * p_wire) ^ B.card := by
    have hpt : ∀ c : (B → Atom8),
        p_wire ^ (selWire c).card * p_plaq ^ (selOrb c).card = ∏ z : B, wt8 (c z) := fun c ↦ by
      obtain ⟨hco, hcw⟩ := hcards8 c
      rw [hco, hcw, ← Finset.prod_filter_mul_prod_filter_not Finset.univ
        (fun z : B ↦ Sum.isLeft (c z)) (fun z ↦ wt8 (c z))]
      have hL : (∏ z ∈ Finset.univ.filter (fun z : B ↦ Sum.isLeft (c z)), wt8 (c z)) =
          p_plaq ^ (Finset.univ.filter (fun z : B ↦ Sum.isLeft (c z))).card := by
        rw [← Finset.prod_const]
        refine Finset.prod_congr rfl fun z hz ↦ ?_
        have hl : Sum.isLeft (c z) = true := (Finset.mem_filter.mp hz).2
        cases hcz : c z <;> simp [hcz, wt8] at hl ⊢
      have hR : (∏ z ∈ Finset.univ.filter (fun z : B ↦ ¬(Sum.isLeft (c z) = true)),
            wt8 (c z)) =
          p_wire ^ (Finset.univ.filter (fun z : B ↦ Sum.isRight (c z))).card := by
        have hfeq : Finset.univ.filter (fun z : B ↦ ¬(Sum.isLeft (c z) = true)) =
            Finset.univ.filter (fun z : B ↦ Sum.isRight (c z)) := by
          ext z; cases c z <;> simp
        rw [hfeq, ← Finset.prod_const]
        refine Finset.prod_congr rfl fun z hz ↦ ?_
        have hr : Sum.isRight (c z) = true := (Finset.mem_filter.mp hz).2
        cases hcz : c z <;> simp [hcz, wt8] at hr ⊢
      rw [hL, hR, mul_comm]
    rw [Finset.sum_congr rfl fun c _ ↦ hpt c,
      (Fintype.prod_sum (fun (_ : B) (a : Atom8) ↦ wt8 a)).symm]
    have hsum8 : (∑ a : Atom8, wt8 a) = 4 * p_plaq + 4 * p_wire := by
      rw [Fintype.sum_sum_type]; dsimp only [wt8]
      have hc4a : Fintype.card (Bool × Bool) = 4 := by decide
      have hc4b : Fintype.card (Fin 4) = 4 := by decide
      simp only [Finset.sum_const, Finset.card_univ, hc4a, hc4b, nsmul_eq_mul]
      norm_num
    rw [hsum8, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
  rw [hcollapse8]
  refine pow_le_pow_left₀ (by positivity) ?_ B.card
  have he1 : Real.exp (-(β₀ * δ_f / 4)) ≤ Real.exp (-c_joint * β₀) := by
    refine Real.exp_le_exp.mpr ?_
    have hm := mul_le_mul_of_nonneg_right (min_le_left (δ_f / 4) ((1 / 16 : ℝ) * a_ker * δ_w))
      (by linarith only [hβ1] : 0 ≤ β₀)
    dsimp only [c_joint]; linarith only [hm]
  have he2 : Real.exp (-((1 / 16 : ℝ) * a_ker * δ_w) * β₀) ≤ Real.exp (-c_joint * β₀) :=
    by
    refine Real.exp_le_exp.mpr ?_
    have hm := mul_le_mul_of_nonneg_right (min_le_right (δ_f / 4) ((1 / 16 : ℝ) * a_ker * δ_w))
      (by linarith only [hβ1] : 0 ≤ β₀)
    dsimp only [c_joint]; linarith only [hm]
  have hm1 := mul_le_mul_of_nonneg_left he1 (by positivity : 0 ≤ 4 * C_858)
  have hm2 := mul_le_mul_of_nonneg_left he2 (by positivity : 0 ≤ 4 * C_wire)
  dsimp only [p_plaq, p_wire, C_joint]
  linarith only [hm1, hm2]

/-!
## Section 5 (`BCSW5`): Direct Unconditional Root-860 Full 100-Atom All-Classes Bad-Cell Set Weld
-/

/-- **`BCSW5` (`iterTowerExpect4D_badCellSet_joint_weight_allClasses_le`).**
    **Unconditional Root-860 + `BCSW3` joint multi-cell bad-event theorem for ALL `100` atoms**
    (all `24` plaquette classes across the `96` cell sub-plaquettes plus all `4` couplers, with
    **zero unproved premises**!): for every compact connected simple Lie group `(G, L)`,
    `0 < a_ker`, `0 < δ_f, δ_w` with `512 * δ_f ≤ δ_w`, there exist `C_bad > 0` and
    `c_bad > 0`
    (strictly free of `Nc`, `B`, and `β₀`) such that on every even-side coarse box
    `Nc μ = 2 * n' μ` (`∀ μ : Fin 4`), for every `1 ≤ β₀` and **every set
    `B : Finset (Site4D Nc)` of full Root-852 bad cells (`cellBadStepEvent`)**:
    `iterTowerExpect4D G L.carrier.wilsonPlaq (fun _ ↦ a_ker * β₀) β₀ Nc 1
      ((⋂ z ∈ B, cellBadStepEvent L (fun _ ↦ rfl) δ_f δ_w z).indicator 1) ≤
      (C_bad * Real.exp (-c_bad * β₀)) ^ B.card`! -/
theorem iterTowerExpect4D_badCellSet_joint_weight_allClasses_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker δ_f δ_w : ℝ} (ha : 0 < a_ker) (hδf : 0 < δ_f) (hδw : 0 < δ_w)
    (h512 : 512 * δ_f ≤ δ_w) :
    ∃ C_bad c_bad : ℝ, 0 < C_bad ∧ 0 < c_bad ∧
      ∀ (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (n' : Fin 4 → ℕ),
        (∀ μ, Nc μ = 2 * n' μ) →
        ∀ {β₀ : ℝ}, 1 ≤ β₀ →
        ∀ (B : Finset (Site4D Nc)),
          iterTowerExpect4D G L.carrier.wilsonPlaq (fun _ ↦ a_ker * β₀) β₀ Nc 1
              ((⋂ z ∈ B,
                cellBadStepEvent L (Nf := scaleBox4D 1 Nc) (fun _ ↦ rfl)
                  δ_f δ_w z).indicator fun _ ↦ (1 : ℝ)) ≤
            (C_bad * Real.exp (-c_bad * β₀)) ^ B.card := by
  obtain ⟨C_863, hC863_pos, h863⟩ :=
    simpleLie_plaquetteSet_largeField_perPlaquette_bound L hδf
  obtain ⟨C_wire, hCw_pos, hred⟩ :=
    iterTowerExpect4D_badCellSet_reduction_and_joint_weight L ha hδf hδw h512
  let C_bad : ℝ := 96 * C_863 + 4 * C_wire
  let c_bad : ℝ := min (δ_f / 96) ((1 / 16 : ℝ) * a_ker * δ_w)
  have hCb_pos : 0 < C_bad := by dsimp [C_bad]; positivity
  have hcb_pos : 0 < c_bad := lt_min (by positivity) (by positivity)
  refine ⟨C_bad, c_bad, hCb_pos, hcb_pos, fun Nc _ n' hn' {β₀} hβ1 B ↦ ?_⟩
  let Nf := scaleBox4D 1 Nc
  let p_plaq : ℝ := C_863 * Real.exp (-(β₀ * δ_f / 96))
  let p_wire : ℝ := C_wire * Real.exp (-((1 / 16 : ℝ) * a_ker * δ_w) * β₀)
  have hp_plaq_nn : 0 ≤ p_plaq := by dsimp [p_plaq]; positivity
  have hβ_nn : 0 ≤ β₀ := by linarith only [hβ1]
  have hS_bd : ∀ S : Finset (Plaquette4D Nf),
      wilsonProb4D G L.carrier.wilsonPlaq β₀ Nf
        { U | ∀ q ∈ S,
          δ_f ≤ (L.repDim : ℝ) - L.carrier.wilsonPlaq (plaquetteHolonomy4D U q) } ≤
          p_plaq ^ S.card := fun S ↦
    h863 β₀ hβ_nn Nf Nc n' (fun _ ↦ rfl) hn' S
  have hstep := (hred Nc hβ1 B).2 hp_plaq_nn hS_bd
  refine hstep.trans (pow_le_pow_left₀ (by positivity) ?_ B.card)
  have he1 : Real.exp (-(β₀ * δ_f / 96)) ≤ Real.exp (-c_bad * β₀) := by
    refine Real.exp_le_exp.mpr ?_
    have hm := mul_le_mul_of_nonneg_right (min_le_left (δ_f / 96) ((1 / 16 : ℝ) * a_ker * δ_w))
      hβ_nn
    dsimp only [c_bad]; linarith only [hm]
  have he2 : Real.exp (-((1 / 16 : ℝ) * a_ker * δ_w) * β₀) ≤ Real.exp (-c_bad * β₀) := by
    refine Real.exp_le_exp.mpr ?_
    have hm := mul_le_mul_of_nonneg_right (min_le_right (δ_f / 96) ((1 / 16 : ℝ) * a_ker * δ_w))
      hβ_nn
    dsimp only [c_bad]; linarith only [hm]
  have hm1 := mul_le_mul_of_nonneg_left he1 (by positivity : 0 ≤ 96 * C_863)
  have hm2 := mul_le_mul_of_nonneg_left he2 (by positivity : 0 ≤ 4 * C_wire)
  dsimp only [p_plaq, p_wire, C_bad]
  linarith only [hm1, hm2]

end

end Aperanton.BadCellSetAtomInclusionAndJointPolymerWeight4D
