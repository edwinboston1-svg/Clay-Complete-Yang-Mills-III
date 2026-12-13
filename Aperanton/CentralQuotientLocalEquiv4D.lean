/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.QuotientCoverAndUVEquiv4D
import Aperanton.PathHomotopyUniversalCover4D
import Aperanton.PeterWeylFiniteCenterCore
import Aperanton.GroundedYangMillsSimplyConnected4D
import Aperanton.MonopoleFreeOpenCylinder4D
import Aperanton.FaithfulRescaledCubeField4D
import Aperanton.UVOctaveScales4D

/-!
# Central Quotient Local Equivalence, Sub-Cube Bianchi Monopole-Free Lifting,
Sheet-Exact Universal-Cover Plaquette Potential, Mack–Petkova–Tomboulis Cochain
Decomposition, and Continuum Mass-Gap Transfer (`Aperanton.CentralQuotientLocalEquiv4D`)

Serves `DOCS/III-WALL5-QUOTIENT-TWIST-DECOUPLING-AND-MULTICHANNEL-DISCHARGE-4D-PREREGISTRATION.md`,
§1.1 (`CQ4`, `CQL1`–`CQL5`) and §5 (`CQL6a`–`CQL6c`).

## Overview

1. **Universal Covering Lift, Bianchi Monopole Vanishing, and Peierls Suppression (`CQL1`):**
   Every compact connected simple Lie group `(G, L)` admits a `[SimplyConnectedSpace]` compact
   simple universal covering group `(G_sc, L_sc)` (`L_sc.quotientDatum.pi1Order = 1`), an
   injective unitary representation `F_sc : FaithfulGaugeCarrier G_sc d_sc` (a carrier of its own;
   nothing is stated about the structure's carrier `L_sc.carrier`), and continuous
   surjective central covering homomorphisms `π_G : G_sc →* G` and `π : G_sc →* carrierRange L`
   with finite central kernels pushing `probHaar G_sc` onto `probHaar G` and
   `probHaar (carrierRange L)`. When every plaquette inside a contractible sub-cube
   `Q = [0, M]^4 ⊂ T^4` (`M < N`) has deficit `< δ_lift`, its `ker π`-valued 3-cube coboundary
   lands in `V_6 ∩ ker π = {1}` — forbidding discrete `Z'` monopoles — and `H^2(Q; ker π) = 0`
   lifts the gauge field to `G_sc`, while non-liftable configurations decay as
   `O(β^(8 d_𝔤) exp(-β δ_lift))` on every four-even torus.

2. **Killing-Ratio Schedule Matching and Invariance of `Λ_YM` (`CQL2`):**
   Pushing one-parameter unitary subgroups along `π` induces a commutator-preserving isomorphism
   `F_sc.lieAlg ≃ₗ[ℝ] lieTangent (carrierRange L)`, proving identical gluon dimension
   `simpleLieDim L ≥ 3`, while `β_sc = (F_sc.c_R / killingRatio L) * β` matches the quadratic
   Yang–Mills action identically and leaves `Λ_YM` strictly invariant.

3. **Continuum Correlator, Mass-Gap, and Unpacked Tuple Transfer (`CQL3`):**
   Without assuming `swapDefect4D ≤ 1 / 80` on the quotient `(G, L)` itself (refuting Foil `F4`),
   transfers `MeshContraction` (`Δ = log(20 / 17) / ℓ_conf > 0`), `O(4)` rotational invariance,
   positive variance, `EuclideanFields`, `ursellCumulant4 ≠ 0`, `vac1 = 0`, Caswell–Jones `51 / 121`
   two-loop scaling, and `Nonempty (GroundedYangMills4D G L)` from `(G_sc, F_sc)` to `(G, L)`.

4. **Twenty-Family Quotient Census and Two-Sided Controls (`CQL4`):**
   Certifies all `20` Cartan quotient families, contractible `H^2 = 0` vs periodic
   `|H^2(T^4; ℤ_2)| ≥ 64`, `SO(3)` monopole action minimum `(23 - 5√5) / 8`, and abelian/semisimple
   refusals (`SO(2)` and `SU(2) × SU(2)`).

5. **Sheet-Exact Universal-Cover Plaquette Potential (`tameSheetPlaq`, `CQL5`):**
   Smooth conjugation-and-inversion-invariant class function `tameSheetPlaq` on `G_sc` matching
   `matrixPlaq L (π u) = L.carrier.wilsonPlaq g` identically to all orders (`ΔS = 0`) on `U_exact`
   while penalizing every non-trivial `z ∈ ker π \ {1}` by at least `δ_V > 0`.

6. **Exact Cover Pullback, Global Mack–Petkova–Tomboulis Sheet Partition of Unity, 1-Coboundary
   Haar Invariance, and Shell-to-Schwinger Transfer (`CQL6`):**
   Proves finite-torus `siteCorr` and `latticeSchwinger` pullback equality on `UnivCover L`,
   global `π_G.ker` sheet partition of unity `∑ z, sheetWeight (z⁻¹ * u) = 1` with exponential
   non-identity center suppression, exact 4D cochain Boltzmann expansion and 1-coboundary Haar
   invariance, and off-diagonal shell-to-Schwinger convergence transfer (`CQL6a`–`CQL6c`).

## Attribution (`W = 0`) vs III-Original Formalization

Classical covering theory (Weyl 1925–1926, Peter–Weyl 1927), Haar uniqueness, Hasenfratz–Hasenfratz
1-loop matching (1980), and Mack–Petkova (1979) / Tomboulis–Yaffe (1985) central-quotient
universality carry `W = 0`; the 4D Lean 4 formalization is proved here with zero `sorry` and zero
custom axioms.

## What this file does not prove

- The three theorems of `CQL3` take as hypotheses the cold box on the cover at every rung
  (`hcold_sc`), the variance floor (`hv_floor_sc`), the off-diagonal shell bound (`hoffB`), the
  rotation limit (`hrot_sc`), the lower bound of the fourth cumulant (`hUrsell4_lb_sc`) and
  `hschw_diff` (that the lattice Schwinger functions of `G` and of the cover differ by a quantity
  that tends to zero).
- The file proves none of them.
- Where a statement says `pi1Order = 1`, that is a label of the datum; the topological fact is the
  instance `SimplyConnectedSpace`.
- `(UNB)` is not proved.
- The four-dimensional continuum gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.CentralQuotientLocalEquiv4D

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
open Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecLatticeVariance4D Aperanton.ClaySpecCompactness4D
open Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.OffDiagGapMesh
open Aperanton.ContinuumUrsell4NonVanishing4D
open Aperanton.ClaySpecEuclideanModel4D (EuclideanFields)
open Aperanton.LatticeGroup4D
open SignedPerm4

noncomputable section

/-!
## Section 1 (`CQL1`): Universal Cover Plaquette-Deficit Threshold, Sub-Cube Bianchi Lifting, and
Exponential Peierls Suppression
-/

section SubCubeBianchiLiftingAndPeierls

private lemma matrixPlaq_eq_dim_iff_one
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (h : carrierRange L) :
    matrixPlaq L h = (L.repDim : ℝ) ↔ h = 1 := by
  constructor
  · intro htr
    have hchar : charPlaq (carrierRange L) (carrierRangeRep L) h = (L.repDim : ℝ) := htr
    have hdef := Aperanton.CarrierSmallBallRate4D.two_deficit_eq (carrierRangeRep L) 1 h
    rw [inv_one, one_mul, hchar, sub_self, mul_zero] at hdef
    have houter := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ Complex.normSq_nonneg _).mp hdef.symm
    apply Subtype.ext; apply Subtype.ext
    ext i j
    have hinner := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      Complex.normSq_nonneg _).mp (houter i (Finset.mem_univ i))
    have hij := sub_eq_zero.mp (Complex.normSq_eq_zero.mp (hinner j (Finset.mem_univ j)))
    exact hij
  · rintro rfl
    exact Aperanton.Peristrophe.wilsonPlaq_one (carrierRangeGaugeCarrier L)

private lemma matrixPlaq_deficit_pos_of_ne_one
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {h : carrierRange L} (hne : h ≠ 1) :
    0 < (L.repDim : ℝ) - matrixPlaq L h := by
  have hle : matrixPlaq L h ≤ (L.repDim : ℝ) :=
    (le_abs_self _).trans (abs_charPlaq_le_dim (carrierRange L) (carrierRangeRep L) h)
  have hlt : matrixPlaq L h < (L.repDim : ℝ) :=
    lt_of_le_of_ne hle (fun heq ↦ hne ((matrixPlaq_eq_dim_iff_one L h).mp heq))
  linarith

/-- **Compactness Plaquette-Deficit Threshold
(`exists_plaquette_deficit_threshold_for_open_nhds`):**
    For any compact connected simple Lie group `(G, L)` and any open set `W ⊆ carrierRange L`
    containing `1`, there exists `δ_lift > 0` such that every `g : G` satisfying
    `(L.repDim : ℝ) - L.carrier.wilsonPlaq g < δ_lift` projects into `W`
    (`carrierOnto L g ∈ W`). -/
theorem exists_plaquette_deficit_threshold_for_open_nhds
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {W : Set (carrierRange L)} (hW_open : IsOpen W) (h1W : (1 : carrierRange L) ∈ W) :
    ∃ δ_lift : ℝ, 0 < δ_lift ∧
      ∀ g : G, (L.repDim : ℝ) - L.carrier.wilsonPlaq g < δ_lift → carrierOnto L g ∈ W := by
  let deficitH : carrierRange L → ℝ := fun h ↦ (L.repDim : ℝ) - matrixPlaq L h
  have hcont_def : Continuous deficitH := by
    have heq : deficitH = fun h ↦ (L.repDim : ℝ) - (carrierRangeGaugeCarrier L).wilsonPlaq h := by
      funext h; simp [deficitH, carrierRangeGaugeCarrier_wilsonPlaq_eq_matrixPlaq]
    rw [heq]
    exact continuous_const.sub (carrierRangeGaugeCarrier L).continuous_wilsonPlaq
  let K : Set (carrierRange L) := Wᶜ
  have hK_closed : IsClosed K := isClosed_compl_iff.mpr hW_open
  by_cases hKne : K.Nonempty
  · obtain ⟨h₀, hh₀K, hh₀_min⟩ :=
      hK_closed.isCompact.exists_isMinOn hKne hcont_def.continuousOn
    have hh₀_ne1 : h₀ ≠ 1 := fun h1 ↦ hh₀K (h1 ▸ h1W)
    have hδ_pos : 0 < deficitH h₀ := matrixPlaq_deficit_pos_of_ne_one L hh₀_ne1
    refine ⟨deficitH h₀, hδ_pos, fun g hg ↦ ?_⟩
    have hg' : deficitH (carrierOnto L g) < deficitH h₀ := hg
    by_contra hnotW
    have hmemK : carrierOnto L g ∈ K := hnotW
    have hmin_le : deficitH h₀ ≤ deficitH (carrierOnto L g) := isMinOn_iff.mp hh₀_min _ hmemK
    linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    refine ⟨1, one_pos, fun g _ ↦ ?_⟩
    by_contra hnotW
    have hmemK : carrierOnto L g ∈ K := hnotW
    rw [hKne] at hmemK
    exact hmemK

/-- Centre membership in `ULift X` is centre membership of the underlying element. -/
private lemma ulift_mem_center_iff.{v, w} {X : Type w} [Group X] (z : ULift.{v} X) :
    z ∈ Subgroup.center (ULift.{v} X) ↔ z.down ∈ Subgroup.center X := by
  rw [Subgroup.mem_center_iff, Subgroup.mem_center_iff]
  constructor
  · intro h g
    exact congrArg ULift.down (h (ULift.up g))
  · intro h g
    exact congrArg ULift.up (h g.down)

/-- A compact connected simple Lie group structure transported to `ULift X`. -/
private def uliftSimpleLieGroup.{v, w} {X : Type w} [Group X] [TopologicalSpace X]
    [IsTopologicalGroup X] [CompactSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology (ULift.{v} X)]
    (LX : IsCompactConnectedSimpleLieGroup X) :
    IsCompactConnectedSimpleLieGroup (ULift.{v} X) where
  connected := by
    have := LX.connected
    exact ULift.up_surjective.connectedSpace continuous_uliftUp
  repDim := LX.repDim
  hrepDim := LX.hrepDim
  carrier :=
    { rep :=
        { ρ := fun g ↦ LX.carrier.rep.ρ g.down
          ρ_one := LX.carrier.rep.ρ_one
          ρ_mul := fun g h ↦ LX.carrier.rep.ρ_mul g.down h.down
          ρ_unitary := fun g ↦ LX.carrier.rep.ρ_unitary g.down
          ρ_cont := fun i j ↦ (LX.carrier.rep.ρ_cont i j).comp continuous_uliftDown }
      two_le_dim := LX.carrier.two_le_dim
      subspace_irred := ⟨LX.carrier.subspace_irred.1, fun W hW ↦
        LX.carrier.subspace_irred.2 W fun g v hv ↦ hW (ULift.up g) v hv⟩ }
  quotientDatum := LX.quotientDatum
  hCenter_finite :=
    (LX.hCenter_finite.preimage ULift.down_injective.injOn).subset fun z hz ↦
      (ulift_mem_center_iff z).mp hz
  hCenter_card :=
    (Nat.card_congr (Equiv.subtypeEquiv Equiv.ulift fun z ↦ ulift_mem_center_iff z)).trans
      LX.hCenter_card
  hClosedNormal_dichotomy := by
    intro N hN hNc
    let N' : Subgroup X := N.comap (MulEquiv.ulift.symm : X ≃* ULift.{v} X).toMonoidHom
    have hN' : N'.Normal := hN.comap _
    have hN'c : IsClosed (N' : Set X) := hNc.preimage continuous_uliftUp
    rcases LX.hClosedNormal_dichotomy N' hN' hN'c with htop | hcen
    · left
      rw [eq_top_iff]
      intro z _
      have hz : z.down ∈ N' := by
        rw [htop]
        exact Subgroup.mem_top _
      exact hz
    · right
      intro z hz
      exact (ulift_mem_center_iff z).mpr (hcen (show z.down ∈ N' from hz))
  hAdjointSimple := by
    have := LX.hAdjointSimple
    refine (QuotientGroup.congr (Subgroup.center (ULift.{v} X)) (Subgroup.center X)
      MulEquiv.ulift ?_).isSimpleGroup
    ext x
    rw [Subgroup.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (ulift_mem_center_iff y).mp hy
    · intro hx
      exact ⟨ULift.up x, (ulift_mem_center_iff (ULift.up x)).mpr hx, rfl⟩

/-- The universal cover of `(G, L)`, lifted to an arbitrary universe, with a faithful gauge carrier
    and its central covering maps onto `G` and onto `carrierRange L`. -/
private theorem exists_ulift_univCover_faithful.{v, w}
    (G : Type w) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ (G_sc : Type v) (_ : Group G_sc) (_ : TopologicalSpace G_sc) (_ : IsTopologicalGroup G_sc)
      (_ : CompactSpace G_sc) (_ : T2Space G_sc) (_ : SecondCountableTopology G_sc)
      (_ : MeasurableSpace G_sc) (_ : BorelSpace G_sc) (_ : SimplyConnectedSpace G_sc)
      (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
      (d_sc : ℕ) (_ : FaithfulGaugeCarrier G_sc d_sc)
      (π_G : G_sc →* G) (π : G_sc →* carrierRange L),
      L_sc.quotientDatum.pi1Order = 1 ∧
      Continuous π_G ∧ Function.Surjective π_G ∧
      π_G.ker ≤ Subgroup.center G_sc ∧ (π_G.ker : Set G_sc).Finite ∧
      Measure.map π_G (probHaar G_sc) = probHaar G ∧
      Continuous π ∧ Function.Surjective π ∧
      π.ker ≤ Subgroup.center G_sc ∧ (π.ker : Set G_sc).Finite ∧
      Measure.map π (probHaar G_sc) = probHaar (carrierRange L) ∧
      (∀ u : G_sc, π u = carrierOnto L (π_G u)) := by
  have hscX : SecondCountableTopology (ULift.{v} (PathHomotopyUniversalCover4D.UnivCover L)) :=
    (Homeomorph.ulift : ULift.{v} (PathHomotopyUniversalCover4D.UnivCover L) ≃ₜ
      PathHomotopyUniversalCover4D.UnivCover L).isInducing.secondCountableTopology
  have hsimp : SimplyConnectedSpace (ULift.{v} (PathHomotopyUniversalCover4D.UnivCover L)) :=
    (Homeomorph.ulift : ULift.{v} (PathHomotopyUniversalCover4D.UnivCover L) ≃ₜ
      PathHomotopyUniversalCover4D.UnivCover L).toHomotopyEquiv.simplyConnectedSpace
  let L_H :
      IsCompactConnectedSimpleLieGroup (ULift.{v} (PathHomotopyUniversalCover4D.UnivCover L)) :=
    uliftSimpleLieGroup (PathHomotopyUniversalCover4D.univCoverIsCompactConnectedSimpleLieGroup L)
  obtain ⟨d_sc, ⟨F_sc⟩⟩ := PeterWeylFiniteCenterCore.exists_faithfulGaugeCarrier_of_simple
    (ULift.{v} (PathHomotopyUniversalCover4D.UnivCover L)) L_H
  let π_G : ULift.{v} (PathHomotopyUniversalCover4D.UnivCover L) →* G :=
    (PathHomotopyUniversalCover4D.univProjOntoGroup L).comp MulEquiv.ulift.toMonoidHom
  let π : ULift.{v} (PathHomotopyUniversalCover4D.UnivCover L) →* carrierRange L :=
    (PathHomotopyUniversalCover4D.univProj L).comp MulEquiv.ulift.toMonoidHom
  have hcont_G : Continuous π_G :=
    (PathHomotopyUniversalCover4D.continuous_univProjOntoGroup L).comp continuous_uliftDown
  have hsurj_G : Function.Surjective π_G :=
    (PathHomotopyUniversalCover4D.surjective_univProjOntoGroup L).comp ULift.down_surjective
  have hker_mem_G : ∀ z : ULift.{v} (PathHomotopyUniversalCover4D.UnivCover L), z ∈ π_G.ker →
      z.down ∈ (PathHomotopyUniversalCover4D.univProjOntoGroup L).ker :=
    fun z hz ↦ MonoidHom.mem_ker.mpr (MonoidHom.mem_ker.mp hz)
  have hcont : Continuous π :=
    (PathHomotopyUniversalCover4D.continuous_univProj L).comp continuous_uliftDown
  have hsurj : Function.Surjective π :=
    (PathHomotopyUniversalCover4D.surjective_univProj L).comp ULift.down_surjective
  have hker_mem : ∀ z : ULift.{v} (PathHomotopyUniversalCover4D.UnivCover L), z ∈ π.ker →
      z.down ∈ (PathHomotopyUniversalCover4D.univProj L).ker :=
    fun z hz ↦ MonoidHom.mem_ker.mpr (MonoidHom.mem_ker.mp hz)
  exact ⟨ULift.{v} (PathHomotopyUniversalCover4D.UnivCover L), inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, L_H, d_sc, F_sc, π_G, π,
    PathHomotopyUniversalCover4D.univCover_quotientDatum_pi1Order L, hcont_G, hsurj_G,
    fun z hz ↦ (ulift_mem_center_iff z).mpr
      (PathHomotopyUniversalCover4D.univProjOntoGroup_ker_le_center L (hker_mem_G z hz)),
    ((PathHomotopyUniversalCover4D.finite_univProjOntoGroup_ker L).preimage
      ULift.down_injective.injOn).subset fun z hz ↦ hker_mem_G z hz,
    probHaar_map_of_continuous_surjective π_G hcont_G hsurj_G, hcont, hsurj,
    fun z hz ↦ (ulift_mem_center_iff z).mpr
      (PathHomotopyUniversalCover4D.univProj_ker_le_center L (hker_mem z hz)),
    ((PathHomotopyUniversalCover4D.finite_univProj_ker L).preimage
      ULift.down_injective.injOn).subset fun z hz ↦ hker_mem z hz,
    probHaar_map_of_continuous_surjective π hcont hsurj,
    fun u ↦ (DFunLike.congr_fun (PathHomotopyUniversalCover4D.carrierOnto_comp_univProjOntoGroup L)
      u.down).symm⟩

/-- **CQL1a (`exists_simplyConnected_universalCover_faithful_of_simple`, `W = 0`):**
    Combines `PathHomotopyUniversalCover4D` (`UnivCover L`, `univProjOntoGroup L`, `univProj L`)
    with `PeterWeylFiniteCenterCore` (`exists_faithfulGaugeCarrier_of_simple`) to equip every
    compact connected simple Lie group `(G, L)` with a `[SimplyConnectedSpace]` universal covering
    Lie group `(G_sc, L_sc)` (the datum label `L_sc.quotientDatum.pi1Order = 1`), a faithful
    unitary gauge carrier `F_sc : FaithfulGaugeCarrier G_sc d_sc` (a carrier of its own; nothing is
    stated about the structure's carrier `L_sc.carrier`), and compatible central covers
    `π_G : G_sc →* G` and `π : G_sc →* carrierRange L` with `π u = carrierOnto L (π_G u)`. -/
theorem exists_simplyConnected_universalCover_faithful_of_simple
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ (G_sc : Type _) (_ : Group G_sc) (_ : TopologicalSpace G_sc) (_ : IsTopologicalGroup G_sc)
      (_ : CompactSpace G_sc) (_ : T2Space G_sc) (_ : SecondCountableTopology G_sc)
      (_ : MeasurableSpace G_sc) (_ : BorelSpace G_sc) (_ : SimplyConnectedSpace G_sc)
      (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
      (d_sc : ℕ) (_ : FaithfulGaugeCarrier G_sc d_sc)
      (π_G : G_sc →* G) (π : G_sc →* carrierRange L),
      L_sc.quotientDatum.pi1Order = 1 ∧
      Continuous π_G ∧ Function.Surjective π_G ∧
      π_G.ker ≤ Subgroup.center G_sc ∧ (π_G.ker : Set G_sc).Finite ∧
      Measure.map π_G (probHaar G_sc) = probHaar G ∧
      Continuous π ∧ Function.Surjective π ∧
      π.ker ≤ Subgroup.center G_sc ∧ (π.ker : Set G_sc).Finite ∧
      Measure.map π (probHaar G_sc) = probHaar (carrierRange L) ∧
      (∀ u : G_sc, π u = carrierOnto L (π_G u)) := by
  exact exists_ulift_univCover_faithful G L

/-- Monotonicity of `wilsonProb4D` in the event, the larger event being measurable. -/
private lemma wilsonProb4D_mono_aux
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {E F : Set (Link4D N → G)} (hF : MeasurableSet F) (hEF : E ⊆ F) :
    wilsonProb4D G s β N E ≤ wilsonProb4D G s β N F := by
  unfold wilsonProb4D
  refine div_le_div_of_nonneg_right ?_ (wilsonPartition4D_pos G hs β N).le
  have hW_int := integrable_continuous_linkHaar4D G (continuous_wilsonBoltzmann4D G (N := N) hs β)
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun U ↦ ?_) (hW_int.indicator hF)
    (Filter.Eventually.of_forall fun U ↦ ?_)
  · exact Set.indicator_nonneg (fun V _ ↦ (wilsonBoltzmann4D_pos s β V).le) U
  · exact Set.indicator_le_indicator_of_subset hEF (fun V ↦ (wilsonBoltzmann4D_pos s β V).le) U

/-- **CQL1 (`universalCover_subCube_bianchi_lift_and_peierls_suppression`):**
    For EVERY compact connected simple Lie group `(G, L)`, proves genuine monopole-free `G_sc`
    lifting on every proper contractible sub-cube `[0, M)^4 ⊂ cube4 N` (`M < N`) together with
    explicit `wilsonProb4D` exponential Peierls decay on every four-even torus `cube4 (2 * n)`. -/
theorem universalCover_subCube_bianchi_lift_and_peierls_suppression
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ (G_sc : Type _) (_ : Group G_sc) (_ : TopologicalSpace G_sc) (_ : IsTopologicalGroup G_sc)
      (_ : CompactSpace G_sc) (_ : T2Space G_sc) (_ : SecondCountableTopology G_sc)
      (_ : MeasurableSpace G_sc) (_ : BorelSpace G_sc)
      (_ : SimplyConnectedSpace G_sc)
      (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
      (d_sc : ℕ) (_ : FaithfulGaugeCarrier G_sc d_sc)
      (π : G_sc →* carrierRange L)
      (V₁ : Set G_sc) (locLift : carrierRange L → G_sc)
      (δ_lift C_rate : ℝ),
      L_sc.quotientDatum.pi1Order = 1 ∧
      Continuous π ∧
      Function.Surjective π ∧
      π.ker ≤ Subgroup.center G_sc ∧
      (π.ker : Set G_sc).Finite ∧
      Measure.map π (probHaar G_sc) = probHaar (carrierRange L) ∧
      IsOpen V₁ ∧ (1 : G_sc) ∈ V₁ ∧ locLift 1 = 1 ∧
      0 < δ_lift ∧ 0 < C_rate ∧
      (∀ {M N : ℕ} [NeZero N], M < N → ∀ (x₀ : Site4D (cube4 N)) (U : Link4D (cube4 N) → G),
        (∀ (y : BoxSite (fun _ : Fin 4 ↦ M)) (μ ν : Fin 4),
          (y μ).val < M → (y ν).val < M →
          (L.repDim : ℝ) - L.carrier.wilsonPlaq (orientedPlaqHolonomy4D U (subBoxSite x₀ y) μ ν) <
              δ_lift) →
        ∃ U_sc : Link4D (cube4 N) → G_sc,
          (∀ e : Link4D (cube4 N), π (U_sc e) = carrierOnto L (U e)) ∧
          ∀ (y : Fin 4 → Fin M) (μ ν : Fin 4),
            orientedPlaqHolonomy4D U_sc (fun κ ↦ x₀ κ + ((y κ).val : ZMod (cube4 N κ))) μ ν ∈ V₁ ∧
            orientedPlaqHolonomy4D U_sc (fun κ ↦ x₀ κ + ((y κ).val : ZMod (cube4 N κ))) μ ν =
              locLift (orientedPlaqHolonomy4D (fun e ↦ carrierOnto L (U e))
                (fun κ ↦ x₀ κ + ((y κ).val : ZMod (cube4 N κ))) μ ν)) ∧
      (∀ {M n : ℕ} [NeZero n], M < 2 * n → ∀ {β : ℝ}, 1 ≤ β →
        ∀ x₀ : Site4D (cube4 (2 * n)),
          wilsonProb4D G L.carrier.wilsonPlaq β (cube4 (2 * n))
            {U : Link4D (cube4 (2 * n)) → G |
              ∃ (y : BoxSite (fun _ : Fin 4 ↦ M)) (μ ν : Fin 4),
                (y μ).val < M ∧ (y ν).val < M ∧
                δ_lift ≤ (L.repDim : ℝ) -
                  L.carrier.wilsonPlaq (orientedPlaqHolonomy4D U (subBoxSite x₀ y) μ ν)} ≤
            ((Fintype.card (BoxSite (fun _ : Fin 4 ↦ M)) * 16 : ℕ) : ℝ) *
              C_rate * β ^ (8 * simpleLieDim L) * Real.exp (-(β * δ_lift))) ∧
      (∀ (M : ℕ) {β_seq : ℕ → ℝ}, Tendsto β_seq atTop atTop →
        Tendsto
          (fun m : ℕ ↦
            ((Fintype.card (BoxSite (fun _ : Fin 4 ↦ M)) * 16 : ℕ) : ℝ) *
              C_rate * (β_seq m) ^ (8 * simpleLieDim L) * Real.exp (-(β_seq m * δ_lift)))
          atTop (𝓝 0)) := by
  obtain ⟨G_sc, _, _, _, _, _, _, _, _, _, L_sc, d_sc, F_sc, _π_G, π,
    hpi1, _, _, _, _, _, hcont, hsurj, hcent, hfin, hhaar, _⟩ :=
    exists_simplyConnected_universalCover_faithful_of_simple G L
  obtain ⟨V₁, V₆, locLift, hV₁_open, h1V₁, hV₁_symm, hV₁_conj,
    _, _, _, hprod6, hV₆_ker, _, hW_open, h1W, _, hloc_1, hloc_props⟩ :=
    exists_finite_ker_small_field_neighborhoods π hcont hsurj hfin
  have hker1 : ∀ z ∈ π.ker, z ∈ V₆ → z = 1 :=
    fun z hzK hzV ↦ Set.mem_singleton_iff.mp (hV₆_ker ▸ ⟨hzV, hzK⟩)
  obtain ⟨δ_lift, hδ_pos, hδ_in_W⟩ :=
    exists_plaquette_deficit_threshold_for_open_nhds L hW_open h1W
  obtain ⟨C_rate, hC_pos, hpeierls⟩ := simple_lie_plaquette_largeField_evenBox L
  refine ⟨G_sc, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    L_sc, d_sc, F_sc, π, V₁, locLift, δ_lift, C_rate,
    hpi1, hcont, hsurj, hcent, hfin, hhaar,
    hV₁_open, h1V₁, hloc_1, hδ_pos, hC_pos, ?_, ?_, ?_⟩
  · intro M N _ hMN x₀ U hsmall_def
    let U_H : Link4D (cube4 N) → carrierRange L := fun e ↦ carrierOnto L (U e)
    have hsmall_H : ∀ (y : BoxSite (fun _ : Fin 4 ↦ M)) (μ ν : Fin 4),
        (y μ).val < M → (y ν).val < M →
        orientedPlaqHolonomy4D U_H (subBoxSite x₀ y) μ ν ∈ π '' V₁ := by
      intro y μ ν hyμ hyν
      have hmap : orientedPlaqHolonomy4D U_H (subBoxSite x₀ y) μ ν =
          carrierOnto L (orientedPlaqHolonomy4D U (subBoxSite x₀ y) μ ν) :=
        orientedPlaqHolonomy4D_map_hom (carrierOnto L) U (subBoxSite x₀ y) μ ν
      rw [hmap]
      exact hδ_in_W _ (hsmall_def y μ ν hyμ hyν)
    exact cq2_cube_subBox_small_plaquette_lift π hsurj hcent
      h1V₁ hV₁_symm hV₁_conj hprod6 hker1 hloc_1 (fun u hu ↦ (hloc_props u hu).2.2.1)
      hMN x₀ U_H hsmall_H
  · intro M n _ _ β hβ x₀
    let Idx := BoxSite (fun _ : Fin 4 ↦ M) × Fin 4 × Fin 4
    let badIdx : Idx → Set (Link4D (cube4 (2 * n)) → G) := fun q ↦
      if q.2.1 = q.2.2 then ∅
      else {U | δ_lift ≤ (L.repDim : ℝ) -
        L.carrier.wilsonPlaq (orientedPlaqHolonomy4D U (subBoxSite x₀ q.1) q.2.1 q.2.2)}
    let B_single : ℝ := C_rate * β ^ (8 * simpleLieDim L) * Real.exp (-(β * δ_lift))
    have hB_nn : 0 ≤ B_single := by dsimp [B_single]; positivity
    have hsub : {U : Link4D (cube4 (2 * n)) → G |
        ∃ (y : BoxSite (fun _ : Fin 4 ↦ M)) (μ ν : Fin 4),
          (y μ).val < M ∧ (y ν).val < M ∧
          δ_lift ≤ (L.repDim : ℝ) -
            L.carrier.wilsonPlaq (orientedPlaqHolonomy4D U (subBoxSite x₀ y) μ ν)} ⊆
        {U | ∃ q ∈ (Finset.univ : Finset Idx), U ∈ badIdx q} := by
      intro U ⟨y, μ, ν, _, _, hge⟩
      refine ⟨(y, μ, ν), Finset.mem_univ _, ?_⟩
      by_cases hne : μ = ν
      · subst hne
        have h1 : orientedPlaqHolonomy4D U (subBoxSite x₀ y) μ μ = 1 := by
          unfold orientedPlaqHolonomy4D; group
        rw [h1, Aperanton.Peristrophe.wilsonPlaq_one L.carrier, sub_self] at hge
        linarith
      · simp only [badIdx, hne, ↓reduceIte, Set.mem_ofPred_eq]
        exact hge
    have hmeas : ∀ q ∈ (Finset.univ : Finset Idx), MeasurableSet (badIdx q) := by
      intro q _
      by_cases hq : q.2.1 = q.2.2
      · simp only [badIdx, hq, ↓reduceIte]
        exact MeasurableSet.empty
      · simp only [badIdx, hq, ↓reduceIte]
        exact (isClosed_le continuous_const (continuous_const.sub
          (L.carrier.continuous_wilsonPlaq.comp
            (continuous_orientedPlaqHolonomy4D (subBoxSite x₀ q.1) q.2.1 q.2.2)))).measurableSet
    have hmeas_union : MeasurableSet {U : Link4D (cube4 (2 * n)) → G |
        ∃ q ∈ (Finset.univ : Finset Idx), U ∈ badIdx q} := by
      have heq : {U : Link4D (cube4 (2 * n)) → G |
          ∃ q ∈ (Finset.univ : Finset Idx), U ∈ badIdx q} =
          ⋃ q ∈ (Finset.univ : Finset Idx), badIdx q := by
        ext U; simp
      rw [heq]
      exact Finset.univ.measurableSet_biUnion hmeas
    have hterm_le : ∀ q : Idx, wilsonProb4D G L.carrier.wilsonPlaq β (cube4 (2 * n)) (badIdx q) ≤
        B_single := by
      intro ⟨y, μ, ν⟩
      by_cases hne : μ = ν
      · simp only [badIdx, hne, ↓reduceIte, wilsonProb4D, Set.indicator_empty, integral_zero,
          zero_div]
        exact hB_nn
      · rcases lt_or_gt_of_ne hne with hlt | hgt
        · let p₀ : Plaquette4D (cube4 (2 * n)) := ⟨subBoxSite x₀ y, ⟨(μ, ν), hlt⟩⟩
          have hset_eq : badIdx (y, μ, ν) =
              {U | δ_lift ≤ (L.repDim : ℝ) - L.carrier.wilsonPlaq (plaquetteHolonomy4D U p₀)} := by
            simp only [badIdx, hne, ↓reduceIte]; rfl
          rw [hset_eq]
          exact hpeierls (fun _ ↦ n) (fun _ ↦ rfl) hβ p₀ δ_lift
        · let p₀ : Plaquette4D (cube4 (2 * n)) := ⟨subBoxSite x₀ y, ⟨(ν, μ), hgt⟩⟩
          have hset_eq : badIdx (y, μ, ν) =
              {U | δ_lift ≤ (L.repDim : ℝ) - L.carrier.wilsonPlaq (plaquetteHolonomy4D U p₀)} := by
            ext U
            simp only [badIdx, hne, ↓reduceIte, Set.mem_ofPred_eq]
            rw [orientedPlaqHolonomy4D_swap_inv U (subBoxSite x₀ y) ν μ, L.carrier.wilsonPlaq_inv]
            rfl
          rw [hset_eq]
          exact hpeierls (fun _ ↦ n) (fun _ ↦ rfl) hβ p₀ δ_lift
    have hreal_le : wilsonProb4D G L.carrier.wilsonPlaq β (cube4 (2 * n))
        {U | ∃ (y : BoxSite (fun _ : Fin 4 ↦ M)) (μ ν : Fin 4),
          (y μ).val < M ∧ (y ν).val < M ∧
          δ_lift ≤ (L.repDim : ℝ) -
            L.carrier.wilsonPlaq (orientedPlaqHolonomy4D U (subBoxSite x₀ y) μ ν)} ≤
        ∑ q : Idx, wilsonProb4D G L.carrier.wilsonPlaq β (cube4 (2 * n)) (badIdx q) :=
      (wilsonProb4D_mono_aux L.carrier.continuous_wilsonPlaq β hmeas_union hsub).trans
        (Aperanton.PolymerSoftBlockAndCovariantWalsh4D.wilsonProb4D_biUnion_le
          L.carrier.continuous_wilsonPlaq β (Finset.univ : Finset Idx) badIdx hmeas)
    have hcard_idx : Fintype.card Idx = Fintype.card (BoxSite (fun _ : Fin 4 ↦ M)) * 16 := by
      dsimp [Idx]
      simp only [Fintype.card_prod, Fintype.card_fin]
    calc wilsonProb4D G L.carrier.wilsonPlaq β (cube4 (2 * n)) _
        ≤ ∑ q : Idx, wilsonProb4D G L.carrier.wilsonPlaq β (cube4 (2 * n)) (badIdx q) := hreal_le
      _ ≤ ∑ _q : Idx, B_single := Finset.sum_le_sum fun q _ ↦ hterm_le q
      _ = (Fintype.card Idx : ℝ) * B_single := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = ((Fintype.card (BoxSite (fun _ : Fin 4 ↦ M)) * 16 : ℕ) : ℝ) *
            C_rate * β ^ (8 * simpleLieDim L) * Real.exp (-(β * δ_lift)) := by
          rw [hcard_idx]; dsimp [B_single]; ring
  · intro M β_seq hβ_top
    let K_const : ℝ := ((Fintype.card (BoxSite (fun _ : Fin 4 ↦ M)) * 16 : ℕ) : ℝ) *
      C_rate / δ_lift ^ (8 * simpleLieDim L)
    have hscaled : Tendsto (fun m : ℕ ↦ β_seq m * δ_lift) atTop atTop :=
      hβ_top.atTop_mul_const hδ_pos
    have hpow_exp : Tendsto
        (fun u : ℝ ↦ u ^ (8 * simpleLieDim L) * Real.exp (-u)) atTop (𝓝 0) :=
      Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (8 * simpleLieDim L)
    have hmul0 := (hpow_exp.comp hscaled).const_mul K_const
    rw [mul_zero] at hmul0
    refine hmul0.congr fun m ↦ ?_
    dsimp only [Function.comp_def, K_const]
    rw [mul_pow]
    have hδ_pow_ne : δ_lift ^ (8 * simpleLieDim L) ≠ 0 := pow_ne_zero _ hδ_pos.ne'
    field_simp [hδ_pow_ne]

end SubCubeBianchiLiftingAndPeierls

/-!
## Section 2 (`CQL2`): Killing-Matched Two-Loop Schedule Identity, Invariance of `Λ_YM`, and Gluon
Dimension Universality
-/

section KillingMatchedScheduleAndLambdaYM

export Aperanton.UVOctaveScales4D (killingCouplingRatio)

/-- **CQL2 (`killingMatched_schedule_and_lambdaYM_identities`):**
    Exact algebraic matching between `(G, L)` and ANY faithful central cover `(G_sc, F_sc)`
    projecting continuously and surjectively onto `carrierRange L` with finite kernel. -/
theorem killingMatched_schedule_and_lambdaYM_identities
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc] [CompactSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (π : G_sc →* carrierRange L) (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π)
    (hker_fin : (π.ker : Set G_sc).Finite)
    (ℓ_conf : ℝ) (M₀ : ℕ) (β_cross : ℝ) (δβ a_lat : ℕ → ℝ) (m : ℕ) :
    let r_K := killingCouplingRatio F_sc L
    0 < r_K ∧
    Module.finrank ℝ F_sc.lieAlg = simpleLieDim L ∧
    3 ≤ Module.finrank ℝ F_sc.lieAlg ∧
    faithfulOneLoopSlope F_sc = r_K * oneLoopBetaSlope4D G L ∧
    faithfulTransmutedLambdaYM F_sc ℓ_conf M₀ (r_K * β_cross) =
      transmutedLambdaYM G L ℓ_conf M₀ β_cross ∧
    faithfulTwoLoopBetaSchedule F_sc (r_K * β_cross) (fun k ↦ r_K * δβ k) m =
      r_K * twoLoopBetaSchedule G L β_cross δβ m ∧
    canonicalCubeScale F_sc.c_R a_lat m =
      r_K⁻¹ * canonicalCubeScale (killingRatio L) a_lat m := by
  intro r_K
  have hcR : 0 < F_sc.c_R := F_sc.hc_R_pos
  have hkL : 0 < killingRatio L := killingRatio_pos L
  have hrK_pos : 0 < r_K := div_pos hcR hkL
  have hrK_ne : r_K ≠ 0 := hrK_pos.ne'
  let ontoF : G_sc →* faithfulRange F_sc := (repToUnitaryHom F_sc.rep).rangeRestrict
  have hontoF_cont : Continuous ontoF := (continuous_repToUnitaryHom F_sc.rep).subtype_mk _
  have hontoF_bij : Function.Bijective ontoF :=
    ⟨fun g₁ g₂ h ↦ F_sc.faithful
        (congrArg (fun u : faithfulRange F_sc ↦ (u.1 : Matrix (Fin d_sc) (Fin d_sc) ℂ)) h),
     (repToUnitaryHom F_sc.rep).rangeRestrict_surjective⟩
  let eF : G_sc ≃* faithfulRange F_sc := MulEquiv.ofBijective ontoF hontoF_bij
  have heF_symm_cont : Continuous (eF.symm : faithfulRange F_sc → G_sc) := by
    rw [continuous_iff_isClosed]
    intro C hC
    have heq : (eF.symm : faithfulRange F_sc → G_sc) ⁻¹' C = eF '' C := by
      ext u
      constructor
      · intro hu
        exact ⟨eF.symm u, hu, eF.apply_symm_apply u⟩
      · rintro ⟨x, hx, rfl⟩
        change eF.symm (eF x) ∈ C
        rw [MulEquiv.symm_apply_apply]
        exact hx
    rw [heq]
    exact (hC.isCompact.image hontoF_cont).isClosed
  let π_mat : faithfulRange F_sc →* carrierRange L := π.comp eF.symm.toMonoidHom
  have hπm_cont : Continuous π_mat := hπ_cont.comp heF_symm_cont
  have hπm_surj : Function.Surjective π_mat := hπ_surj.comp eF.symm.surjective
  have hπm_fin : (π_mat.ker : Set (faithfulRange F_sc)).Finite := by
    have hsub : (π_mat.ker : Set (faithfulRange F_sc)) ⊆ eF '' (π.ker : Set G_sc) :=
      fun u hu ↦ ⟨eF.symm u, hu, eF.apply_symm_apply u⟩
    exact (hker_fin.image eF).subset hsub
  have hdim_eq : Module.finrank ℝ F_sc.lieAlg = simpleLieDim L := by
    unfold simpleLieDim
    exact (LinearEquiv.ofEq F_sc.lieAlg
        (lieTangent (faithfulRange F_sc) (isClosed_faithfulRange F_sc))
        (faithfulGaugeCarrier_lieAlg_eq_lieTangent F_sc)).finrank_eq.trans
      (lieTangent_finrank_eq_of_finite_ker_surjective
        (faithfulRange F_sc) (isClosed_faithfulRange F_sc)
        (carrierRange L) (isClosed_carrierRange L)
        π_mat hπm_cont hπm_surj hπm_fin)
  have h3 : 3 ≤ Module.finrank ℝ F_sc.lieAlg := hdim_eq ▸ three_le_finrank_lieTangent L
  have hc1_eq : oneLoopBetaSlope4D G L = (11 / (24 * Real.pi ^ 2)) * killingRatio L :=
    (oneLoopSlope_and_dyadicStep_pos G L).2.2.1
  have hsl_eq : faithfulOneLoopSlope F_sc = r_K * oneLoopBetaSlope4D G L := by
    unfold faithfulOneLoopSlope
    rw [hc1_eq]
    dsimp [r_K, killingCouplingRatio]
    field_simp [hkL.ne']
  have hrat_eq : (r_K * β_cross) / faithfulOneLoopSlope F_sc =
      β_cross / oneLoopBetaSlope4D G L := by
    rw [hsl_eq]
    exact mul_div_mul_left β_cross _ hrK_ne
  have hΛ_eq : faithfulTransmutedLambdaYM F_sc ℓ_conf M₀ (r_K * β_cross) =
      transmutedLambdaYM G L ℓ_conf M₀ β_cross := by
    unfold faithfulTransmutedLambdaYM transmutedLambdaYM
    rw [hrat_eq, neg_div]
  have hsched_eq : faithfulTwoLoopBetaSchedule F_sc (r_K * β_cross) (fun k ↦ r_K * δβ k) m =
      r_K * twoLoopBetaSchedule G L β_cross δβ m := by
    unfold faithfulTwoLoopBetaSchedule twoLoopBetaSchedule
    dsimp only
    rw [hrat_eq, hsl_eq]
    ring
  have hscale_eq : canonicalCubeScale F_sc.c_R a_lat m =
      r_K⁻¹ * canonicalCubeScale (killingRatio L) a_lat m := by
    unfold canonicalCubeScale
    dsimp [r_K, killingCouplingRatio]
    field_simp [hcR.ne', hkL.ne']
  exact ⟨hrK_pos, hdim_eq, h3, hsl_eq, hΛ_eq, hsched_eq, hscale_eq⟩

/-- **CQL2b (`hasenfratz_shifted_lambdaYM_and_schedule`, `W = 0` Hasenfratz–Hasenfratz 1980):**
    Relates `faithfulTransmutedLambdaYM` and `faithfulTwoLoopBetaSchedule` across any finite
    1-loop coupling shift `Δβ_1loop` on the identical `twoLoopSpacing ℓ_conf M₀` lattice. -/
theorem hasenfratz_shifted_lambdaYM_and_schedule
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (ℓ_conf : ℝ) (M₀ : ℕ) (β_cross Δβ_1loop : ℝ) (δβ : ℕ → ℝ) :
    let r_K := killingCouplingRatio F_sc L
    let c₁_F := faithfulOneLoopSlope F_sc
    faithfulTransmutedLambdaYM F_sc ℓ_conf M₀ (r_K * β_cross + Δβ_1loop) =
      Real.exp (-(Δβ_1loop / c₁_F)) * transmutedLambdaYM G L ℓ_conf M₀ β_cross ∧
    Tendsto
      (fun m : ℕ ↦
        faithfulTwoLoopBetaSchedule F_sc (r_K * β_cross + Δβ_1loop) (fun k ↦ r_K * δβ k) m -
          (r_K * twoLoopBetaSchedule G L β_cross δβ m + Δβ_1loop))
      atTop (𝓝 0) := by
  intro r_K c₁_F
  have hcR : 0 < F_sc.c_R := F_sc.hc_R_pos
  have hkL : 0 < killingRatio L := killingRatio_pos L
  have hrK_pos : 0 < r_K := div_pos hcR hkL
  have hrK_ne : r_K ≠ 0 := hrK_pos.ne'
  have hc1_eq : oneLoopBetaSlope4D G L = (11 / (24 * Real.pi ^ 2)) * killingRatio L :=
    (oneLoopSlope_and_dyadicStep_pos G L).2.2.1
  have hsl_eq : c₁_F = r_K * oneLoopBetaSlope4D G L := by
    unfold c₁_F faithfulOneLoopSlope
    rw [hc1_eq]
    dsimp [r_K, killingCouplingRatio]
    field_simp [hkL.ne']
  have hrat_eq : (r_K * β_cross) / c₁_F = β_cross / oneLoopBetaSlope4D G L := by
    rw [hsl_eq]
    exact mul_div_mul_left β_cross _ hrK_ne
  refine ⟨?_, ?_⟩
  · unfold faithfulTransmutedLambdaYM transmutedLambdaYM
    have hsplit : -((r_K * β_cross + Δβ_1loop) / c₁_F) =
        -(Δβ_1loop / c₁_F) + -(β_cross / oneLoopBetaSlope4D G L) := by
      rw [add_div, hrat_eq]
      ring
    change ((M₀ : ℝ) / ℓ_conf) * Real.exp (-((r_K * β_cross + Δβ_1loop) / c₁_F)) = _
    rw [hsplit, Real.exp_add]
    ring_nf
  · have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    let B : ℕ → ℝ := fun m ↦ (r_K * β_cross) / c₁_F + (m : ℝ) * Real.log 2
    let Δc : ℝ := Δβ_1loop / c₁_F
    have hB_top : Tendsto B atTop atTop :=
      tendsto_const_nhds.add_atTop
        (Tendsto.atTop_mul_const hlog2 tendsto_natCast_atTop_atTop)
    have hdiv0 : Tendsto (fun m : ℕ ↦ Δc / B m) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hB_top
    have h1_tend : Tendsto (fun m : ℕ ↦ 1 + Δc / B m) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add hdiv0
    have hlog_tend : Tendsto (fun m : ℕ ↦ Real.log (1 + Δc / B m)) atTop (𝓝 0) := by
      have h := (Real.continuousAt_log one_ne_zero).tendsto.comp h1_tend
      rwa [Real.log_one] at h
    have hmul_tend := hlog_tend.const_mul (c₁_F * (51 / 121 : ℝ))
    rw [mul_zero] at hmul_tend
    refine hmul_tend.congr' ?_
    filter_upwards [hB_top.eventually (eventually_gt_atTop 0),
      hB_top.eventually (eventually_gt_atTop (-Δc))] with m hBm hBΔ
    have hsum_pos : 0 < B m + Δc := by linarith
    have hBm_ne : B m ≠ 0 := hBm.ne'
    have hratio : (B m + Δc) / B m = 1 + Δc / B m := by field_simp [hBm_ne]
    have hlog_sub : Real.log ((r_K * β_cross + Δβ_1loop) / c₁_F + (m : ℝ) * Real.log 2) -
        Real.log (B m) = Real.log (1 + Δc / B m) := by
      have harg : (r_K * β_cross + Δβ_1loop) / c₁_F + (m : ℝ) * Real.log 2 = B m + Δc := by
        dsimp [B, Δc]; rw [add_div]; ring
      rw [harg, ← Real.log_div hsum_pos.ne' hBm_ne, hratio]
    unfold faithfulTwoLoopBetaSchedule twoLoopBetaSchedule
    dsimp only
    change c₁_F * (51 / 121 : ℝ) * Real.log (1 + Δc / B m) =
      (r_K * β_cross + Δβ_1loop + (m : ℝ) * (c₁_F * Real.log 2) +
        c₁_F * (51 / 121 : ℝ) *
          Real.log ((r_K * β_cross + Δβ_1loop) / c₁_F + (m : ℝ) * Real.log 2) +
        r_K * δβ m) -
      (r_K * (β_cross + (m : ℝ) * (oneLoopBetaSlope4D G L * Real.log 2) +
        oneLoopBetaSlope4D G L * (51 / 121 : ℝ) *
          Real.log (β_cross / oneLoopBetaSlope4D G L + (m : ℝ) * Real.log 2) + δβ m) +
        Δβ_1loop)
    have hB_eq : β_cross / oneLoopBetaSlope4D G L + (m : ℝ) * Real.log 2 = B m := by
      dsimp [B]; rw [hrat_eq]
    rw [hB_eq, ← hlog_sub, hsl_eq]
    ring

end KillingMatchedScheduleAndLambdaYM

/-!
## Section 3 (`CQL3`): Universal-Cover-to-Quotient Continuum Limit, Mass-Gap, and Unpacked Tuple
Transfer
-/

section UniversalCoverToQuotientTransfer

/-- **CQL3-gen (`quotient_unpacked_continuum_tuple_of_general_cover_schedule`):**
    Transfers the complete unpacked Caswell–Jones two-loop continuum tuple from ANY positive
    cover coupling schedule `β_sc : ℕ → ℝ` and wave-function scale `Z_sc : ℕ → ℝ` on the identical
    lattice `(cube4 (twoLoopTorusSide M₀ K m), twoLoopSpacing ℓ_conf M₀ m)` to `(G, L)` without
    assuming `swapDefect4D ≤ 1 / 80` on `(G, L)` itself. -/
theorem quotient_unpacked_continuum_tuple_of_general_cover_schedule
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
    (C₀ : ℝ) (hC₀ : 1 ≤ C₀)
    (hoffB : ∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((twoLoopTorusSide M₀ K m : ℝ) * twoLoopSpacing ℓ_conf M₀ m / 4) →
        |siteCorr L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
          (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
          (rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
            (twoLoopBetaSchedule G L β_cross δβ m) (cube4 (twoLoopTorusSide M₀ K m))) k y| ≤
          C₀ ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3))))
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
    (hschw_diff : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        latticeSchwinger L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
            (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
            (rescaledCubeField L.carrier
              (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
              (twoLoopBetaSchedule G L β_cross δβ m)
              (cube4 (twoLoopTorusSide M₀ K m))) n F_s.1 -
          latticeSchwinger F_sc.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
            (faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m)
              (cube4 (twoLoopTorusSide M₀ K m))) n F_s.1)
        atTop (𝓝 0)) :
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
          (hlaws : OffDiagLimitLaws C₀ S),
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
          EuclideanFields S (C₀ * (2 ^ 16 * Real.pi ^ 4)) 8 ∧
          Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag (hlaws.osHyp hC₀))
            (Real.log (20 / 17) / ℓ_conf) ∧
          (∀ f₁ : OffDiagSchwartzSubmodule 1, S 1 f₁ = 0 * (∫ x : SpacetimeN 1, f₁.1 x)) ∧
          (∃ T_u : SeparatedTestQuadruple4D, ursellCumulant4 S T_u ≠ 0) ∧
          Nonempty (GroundedYangMills4D G L) := by
  intro Λ_YM
  have hM₀ : 0 < M₀ := Nat.pos_of_ne_zero (NeZero.ne M₀)
  let N_lat := twoLoopTorusSide M₀ K
  have hN_pos : ∀ m : ℕ, 0 < N_lat m := twoLoopTorusSide_pos hM₀ K
  have hN_even : ∀ m : ℕ, Even (N_lat m) := twoLoopTorusSide_even M₀ K
  let a_lat := twoLoopSpacing ℓ_conf M₀
  have ha_props := twoLoopSpacing_properties hℓ hM₀
  have hIR := (twoLoopTorusSide_physical_ir hℓ hM₀ hK_top).2
  let β_lat := twoLoopBetaSchedule G L β_cross δβ
  have hβ_props := twoLoopBetaSchedule_pos_and_tendsto_atTop G L hβc hδ_lo
  let Z_lat := canonicalCubeScale (killingRatio L) a_lat
  have hdecay_abs : ∀ p : ℕ, Tendsto
      (fun m : ℕ ↦ (17 / 20 : ℝ) ^ (2 ^ K m) * |Z_sc m| ^ p) atTop (𝓝 0) := fun p ↦ by
    refine squeeze_zero (fun m ↦ by positivity) (fun m ↦ ?_) (hdecay_sc p)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact pow_le_pow_left₀ (abs_nonneg _) (by linarith [abs_nonneg (Z_sc m)]) p
  have hside : ∀ m : ℕ, (dyadicConfBase M₀ m : ℝ) * a_lat m ≤ ℓ_conf :=
    fun m ↦ (ha_props.2.1 m).le
  have hmesh_q : ∀ m : ℕ, ∃ q : ℕ, ℓ_conf = a_lat m * (q : ℝ) :=
    fun m ↦ ⟨dyadicConfBase M₀ m, by rw [mul_comm]; exact (ha_props.2.1 m).symm⟩
  have hmesh_sc : MeshContraction (faithfulRescaledCubeFam F_sc N_lat a_lat β_sc Z_sc)
      (Real.log (20 / 17) / ℓ_conf) ℓ_conf :=
    faithful_rescaled_cube_meshContraction_of_cold F_sc N_lat a_lat ha_props.1 ha_props.2.2.2 hIR
      β_sc hβ_sc_pos Z_sc K (dyadicConfBase M₀) (dyadicConfBase_pos hM₀) (fun _ ↦ rfl)
      hcold_sc hside hmesh_q hdecay_abs
  have hΔ_pos : 0 < Real.log (20 / 17) / ℓ_conf := div_pos (Real.log_pos (by norm_num)) hℓ
  have hmesh_G : MeshContraction (rescaledCubeFam L.carrier N_lat a_lat β_lat Z_lat)
      (Real.log (20 / 17) / ℓ_conf) ℓ_conf := by
    have hdiff_sc : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
        Tendsto (fun m : ℕ ↦ faithfulRescaledCubeFam F_sc N_lat a_lat β_sc Z_sc m n F_s -
          rescaledCubeFam L.carrier N_lat a_lat β_lat Z_lat m n F_s) atTop (𝓝 0) := by
      intro n F_s
      have hneg := (hschw_diff n F_s).neg
      rw [neg_zero] at hneg
      exact hneg.congr fun m ↦ (neg_sub _ _).trans rfl
    have hnorm_sc : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
        ∃ B : ℝ, ∀ᶠ m : ℕ in atTop,
          ‖faithfulRescaledCubeFam F_sc N_lat a_lat β_sc Z_sc m n F_s‖ ≤ B := by
      intro n F_s
      obtain ⟨B, hB⟩ := eventually_norm_bdd_latS_of_hoffB N_lat a_lat β_lat hIR
        (fun m ↦ rescaledCubeField L.carrier (Z_lat m) (β_lat m) (cube4 (N_lat m))) hoffB n F_s
      have hnear : ∀ᶠ m : ℕ in atTop,
          ‖faithfulRescaledCubeFam F_sc N_lat a_lat β_sc Z_sc m n F_s -
            rescaledCubeFam L.carrier N_lat a_lat β_lat Z_lat m n F_s‖ < 1 :=
        (hdiff_sc n F_s).norm.eventually_lt_const (by simp)
      refine ⟨1 + B, ?_⟩
      filter_upwards [hB, hnear] with m hm hm'
      calc ‖faithfulRescaledCubeFam F_sc N_lat a_lat β_sc Z_sc m n F_s‖
          = ‖(faithfulRescaledCubeFam F_sc N_lat a_lat β_sc Z_sc m n F_s -
              rescaledCubeFam L.carrier N_lat a_lat β_lat Z_lat m n F_s) +
              rescaledCubeFam L.carrier N_lat a_lat β_lat Z_lat m n F_s‖ := by
            rw [sub_add_cancel]
        _ ≤ ‖faithfulRescaledCubeFam F_sc N_lat a_lat β_sc Z_sc m n F_s -
              rescaledCubeFam L.carrier N_lat a_lat β_lat Z_lat m n F_s‖ +
            ‖rescaledCubeFam L.carrier N_lat a_lat β_lat Z_lat m n F_s‖ := norm_add_le _ _
        _ ≤ 1 + B := add_le_add hm'.le hm
    exact meshContraction_of_asymptotic_schwinger_diff_of_norm_bdd hdiff_sc hnorm_sc hmesh_sc
  have hrot_G : ∀ (k : ℕ) (F_s : OffDiagSchwartzSubmodule k),
      Tendsto (fun m : ℕ ↦
        latticeSchwinger L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (rescaledCubeField L.carrier (Z_lat m) (β_lat m) (cube4 (N_lat m))) k
            (schwartzO4N k (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F_s.1) -
          latticeSchwinger L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (rescaledCubeField L.carrier (Z_lat m) (β_lat m) (cube4 (N_lat m))) k F_s.1)
        atTop (𝓝 0) := by
    intro k F_s
    let Q_pyth := rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)
    let F_rot : OffDiagSchwartzSubmodule k := offDiagO4N k Q_pyth F_s
    have hd_rot := hschw_diff k F_rot
    have hd_id := hschw_diff k F_s
    have hcomb := (hd_rot.add (hrot_sc k F_s)).sub hd_id
    rw [add_zero, sub_zero] at hcomb
    exact hcomb.congr fun m ↦ by dsimp [F_rot, offDiagO4N]; ring
  have hlaws_G_m := fun m ↦ carrier_cube_rescaled_laws_and_variance L.carrier (Z_lat m) (β_lat m)
    (a_lat m) (N_lat m) R hR t₀ ht₀ f hf_bdd hf_pos
  have hr_loc :
      Tendsto (fun m : ℕ ↦ (((fun _ : ℕ ↦ (1 : ℕ)) m : ℕ) : ℝ) * a_lat m) atTop (𝓝 0) := by
    simpa using ha_props.2.2.2
  obtain ⟨ν, hν, S, hconv_G, hlaws⟩ :=
    exists_subseq_offDiag_laws_ball N_lat hN_even a_lat ha_props.1
      ha_props.2.2.2 hIR β_lat L.carrier.continuous_wilsonPlaq L.carrier.wilsonPlaq_conj
      L.carrier.wilsonPlaq_inv
      (fun m ↦ rescaledCubeField L.carrier (Z_lat m) (β_lat m) (cube4 (N_lat m)))
      (fun _ ↦ 1) hr_loc
      (fun m y U V h ↦ (hlaws_G_m m).2.2.1 y U V h)
      (fun m y ↦ (hlaws_G_m m).2.2.2.1 y)
      (fun m y v U ↦ (hlaws_G_m m).2.1 y v U)
      (fun m y U ↦ (hlaws_G_m m).2.2.2.2.1 y U)
      (fun m ↦ (N_lat m : ℝ) * a_lat m / 4) (hIR.atTop_div_const (by norm_num)) C₀ hC₀ hoffB
  have hconv_sc : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeSchwinger F_sc.wilsonPlaq (β_sc (ν k)) (cube4 (N_lat (ν k))) (a_lat (ν k))
          (faithfulRescaledCubeField F_sc (Z_sc (ν k)) (β_sc (ν k))
            (cube4 (N_lat (ν k)))) n F_s.1)
        atTop (𝓝 (S n F_s)) := by
    intro n F_s
    have hdiff_sub : Tendsto (fun k : ℕ ↦
        latticeSchwinger F_sc.wilsonPlaq (β_sc (ν k)) (cube4 (N_lat (ν k))) (a_lat (ν k))
            (faithfulRescaledCubeField F_sc (Z_sc (ν k)) (β_sc (ν k))
              (cube4 (N_lat (ν k)))) n F_s.1 -
          latticeSchwinger L.carrier.wilsonPlaq (β_lat (ν k)) (cube4 (N_lat (ν k))) (a_lat (ν k))
            (rescaledCubeField L.carrier (Z_lat (ν k)) (β_lat (ν k)) (cube4 (N_lat (ν k)))) n F_s.1)
        atTop (𝓝 0) := by
      have hneg := ((hschw_diff n F_s).comp hν.tendsto_atTop).neg
      rw [neg_zero] at hneg
      exact hneg.congr fun k ↦ by dsimp [Function.comp_def]; ring
    have hadd := hdiff_sub.add (hconv_G n F_s)
    rw [zero_add] at hadd
    exact hadd.congr fun k ↦ by ring
  let hS : OffDiagOSHyp S := hlaws.osHyp hC₀
  have ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F_s : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n Q F_s) = S n F_s :=
    continuum_o4_of_lattice_perm_and_asymptotic_rot01
      N_lat a_lat β_lat L.carrier.wilsonPlaq_conj L.carrier.wilsonPlaq_inv
      (fun m ↦ rescaledCubeField L.carrier (Z_lat m) (β_lat m) (cube4 (N_lat m)))
      (fun m σ y U ↦ (hlaws_G_m m).2.2.2.2.2.1 σ y U)
      ν S hconv_G hS.l1 (fun n F_s ↦ (hrot_G n F_s).comp hν.tendsto_atTop)
  obtain ⟨hS1_zero_raw, _, hpv⟩ := faithful_rescaled_limit_variance_floor F_sc N_lat a_lat β_sc Z_sc
    R hR t₀ ht₀ f hf_bdd hf_pos hv₀ hv_floor_sc hν S hconv_sc
  have hEuc : EuclideanFields S (C₀ * (2 ^ 16 * Real.pi ^ 4)) 8 :=
    hlaws.euclideanFields hC₀ ho4 ⟨R, t₀, hR, ht₀, f, hf_bdd, hf_pos, hpv⟩
  have hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0 := fun n F_s hF ↦
    im_eq_zero_of_lattice_limit N_lat a_lat β_lat
      (fun m ↦ rescaledCubeField L.carrier (Z_lat m) (β_lat m) (cube4 (N_lat m)))
      ν S hconv_G n F_s hF
  have hgap : Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag (hlaws.osHyp hC₀))
      (Real.log (20 / 17) / ℓ_conf) :=
    offDiag_hasMassGap_of_meshContraction (hlaws.osHyp hC₀)
      (Sk := fun k ↦ rescaledCubeFam L.carrier N_lat a_lat β_lat Z_lat (ν k))
      (fun n F_s ↦ hconv_G n F_s) hΔ_pos hℓ (hmesh_G.comp hν)
  have hUrs_ev : ∀ᶠ k : ℕ in atTop,
      δ4 ≤ ‖ursellCumulant4 (faithfulRescaledCubeFam F_sc N_lat a_lat β_sc Z_sc (ν k)) T₀‖ :=
    hν.tendsto_atTop.eventually hUrsell4_lb_sc
  have hUrs : ursellCumulant4 S T₀ ≠ 0 :=
    (Aperanton.SchwingerCauchyAndComputedMask4D.ursellCumulant4_limit_nonzero_of_cauchy
      (fun k ↦ faithfulRescaledCubeFam F_sc N_lat a_lat β_sc Z_sc (ν k))
      S T₀ hconv_sc hδ4 hUrs_ev).2.2
  have hS1_zero : ∀ f₁ : OffDiagSchwartzSubmodule 1, S 1 f₁ = 0 * (∫ x : SpacetimeN 1, f₁.1 x) :=
    fun f₁ ↦ by rw [hS1_zero_raw f₁, zero_mul]
  have h2loop := twoLoopBetaSchedule_subseq_asymptotics G L hℓ hM₀ β_cross hδ_zero hν
  have hΛ_pos : 0 < Λ_YM := transmutedLambdaYM_pos G L hℓ hM₀ β_cross
  have hN'_pos : ∀ k : ℕ, 0 < N_lat (ν k) := fun k ↦ hN_pos (ν k)
  let core := Aperanton.OSBorchersPositivityAndWightmanTarget4D.groundedCore_of_offDiagLimit
    (L := L)
    (fun k ↦ N_lat (ν k)) hN'_pos
    (fun k ↦ a_lat (ν k)) (fun k ↦ ha_props.1 (ν k))
    (ha_props.2.2.2.comp hν.tendsto_atTop)
    (hIR.comp hν.tendsto_atTop)
    (fun k ↦ β_lat (ν k)) (fun k ↦ hβ_props.2.1 (ν k))
    (hβ_props.2.2.comp hν.tendsto_atTop)
    (fun k ↦ rescaledCubeField L.carrier (Z_lat (ν k)) (β_lat (ν k)) (cube4 (N_lat (ν k))))
    (fun k ↦ (hlaws_G_m (ν k)).1)
    (fun k ↦ (hlaws_G_m (ν k)).2.1)
    (fun _ ↦ 1)
    (by simpa [Function.comp_def] using ha_props.2.2.2.comp hν.tendsto_atTop)
    (fun k ↦ (hlaws_G_m (ν k)).2.2.1)
    (fun k ↦ (hlaws_G_m (ν k)).2.2.2.1)
    S hconv_G hC₀ hlaws ho4 hreal hEuc hgap
  have hgrounded : Nonempty (GroundedYangMills4D G L) :=
    ⟨{ core with
       hPos_variance := hEuc.2.2.2.2.2.2.2
       hExcited_nonempty :=
         Aperanton.OSBorchersPositivityAndWightmanTarget4D.onePoint_laplace_schwartz_excited
           hC₀ hlaws ho4 hreal hEuc.2.2.2.2.2.2.2
       hUrsell4_ne_zero := ⟨T₀, hUrs⟩ }⟩
  exact ⟨hΛ_pos, ν, hν, hN'_pos,
    fun k ↦ ha_props.1 (ν k),
    ha_props.2.2.2.comp hν.tendsto_atTop,
    hIR.comp hν.tendsto_atTop,
    fun k ↦ hβ_props.2.1 (ν k),
    hβ_props.2.2.comp hν.tendsto_atTop,
    fun k ↦ (hlaws_G_m (ν k)).1,
    fun k ↦ (hlaws_G_m (ν k)).2.1,
    by simpa [Function.comp_def] using ha_props.2.2.2.comp hν.tendsto_atTop,
    fun k ↦ (hlaws_G_m (ν k)).2.2.1,
    fun k ↦ (hlaws_G_m (ν k)).2.2.2.1,
    h2loop.1, h2loop.2,
    S, hlaws, hconv_G, hconv_sc, ho4, hreal, hEuc, hgap, hS1_zero, ⟨T₀, hUrs⟩, hgrounded⟩

/-- **CQL3a (`quotient_unpacked_continuum_tuple_of_cover_transfer`):**
    Specializes `quotient_unpacked_continuum_tuple_of_general_cover_schedule` to the Killing-matched
    cover schedule `killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m`. -/
theorem quotient_unpacked_continuum_tuple_of_cover_transfer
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
    (hcold_sc : ∀ m : ℕ,
      swapDefect4D G_sc F_sc.wilsonPlaq
        (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m)
        (dyadicConfBase M₀ m) ≤ 1 / 80)
    (hdecay_sc : ∀ p : ℕ, Tendsto
      (fun m : ℕ ↦ (17 / 20 : ℝ) ^ (2 ^ K m) *
        (1 + |canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m|) ^ p)
      atTop (𝓝 0))
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0)
    {v₀ : ℝ} (hv₀ : 0 < v₀)
    (hv_floor_sc : ∀ᶠ m : ℕ in atTop,
      v₀ ≤ (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m) ^ 2 *
        latVar F_sc.wilsonPlaq
          (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m)
          (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
          (plaqCubeCellField F_sc.wilsonPlaq) R hR t₀ ht₀ f hf_bdd hf_pos)
    (C₀ : ℝ) (hC₀ : 1 ≤ C₀)
    (hoffB : ∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((twoLoopTorusSide M₀ K m : ℝ) * twoLoopSpacing ℓ_conf M₀ m / 4) →
        |siteCorr L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
          (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
          (rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
            (twoLoopBetaSchedule G L β_cross δβ m) (cube4 (twoLoopTorusSide M₀ K m))) k y| ≤
          C₀ ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3))))
    (hrot_sc : ∀ (k : ℕ) (F_s : OffDiagSchwartzSubmodule k),
      Tendsto (fun m : ℕ ↦
        latticeSchwinger F_sc.wilsonPlaq
            (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m)
            (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
            (faithfulRescaledCubeField F_sc
              (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m)
              (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m)
              (cube4 (twoLoopTorusSide M₀ K m))) k
            (schwartzO4N k (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F_s.1) -
          latticeSchwinger F_sc.wilsonPlaq
            (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m)
            (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
            (faithfulRescaledCubeField F_sc
              (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m)
              (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m)
              (cube4 (twoLoopTorusSide M₀ K m))) k F_s.1)
        atTop (𝓝 0))
    (T₀ : SeparatedTestQuadruple4D) {δ4 : ℝ} (hδ4 : 0 < δ4)
    (hUrsell4_lb_sc : ∀ᶠ m : ℕ in atTop,
      δ4 ≤ ‖ursellCumulant4
        (faithfulRescaledCubeFam F_sc (twoLoopTorusSide M₀ K) (twoLoopSpacing ℓ_conf M₀)
          (fun j ↦ killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ j)
          (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀)) m) T₀‖)
    (hschw_diff : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        latticeSchwinger L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
            (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
            (rescaledCubeField L.carrier
              (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
              (twoLoopBetaSchedule G L β_cross δβ m)
              (cube4 (twoLoopTorusSide M₀ K m))) n F_s.1 -
          latticeSchwinger F_sc.wilsonPlaq
            (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m)
            (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
            (faithfulRescaledCubeField F_sc
              (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m)
              (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m)
              (cube4 (twoLoopTorusSide M₀ K m))) n F_s.1)
        atTop (𝓝 0)) :
    let Λ_YM := transmutedLambdaYM G L ℓ_conf M₀ β_cross
    0 < Λ_YM ∧
    ∃ (ν : ℕ → ℕ), StrictMono ν ∧
      let N'_lat := fun k : ℕ ↦ twoLoopTorusSide M₀ K (ν k)
      let a'_lat := fun k : ℕ ↦ twoLoopSpacing ℓ_conf M₀ (ν k)
      let β'_lat := fun k : ℕ ↦ twoLoopBetaSchedule G L β_cross δβ (ν k)
      let Z'_lat := fun k : ℕ ↦ canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) (ν k)
      ∃ (_hN'_pos : ∀ k : ℕ, 0 < N'_lat k),
        let φ_res : ∀ k : ℕ, Site4D (cube4 (N'_lat k)) → (Link4D (cube4 (N'_lat k)) → G) → ℝ :=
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
          (hlaws : OffDiagLimitLaws C₀ S),
          (∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
            Tendsto (fun k : ℕ ↦
              latticeSchwinger L.carrier.wilsonPlaq (β'_lat k)
                (cube4 (N'_lat k)) (a'_lat k) (φ_res k) n F_s.1)
              atTop (𝓝 (S n F_s))) ∧
          (∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
            Tendsto (fun k : ℕ ↦
              latticeSchwinger F_sc.wilsonPlaq (killingCouplingRatio F_sc L * β'_lat k)
                (cube4 (N'_lat k)) (a'_lat k)
                (faithfulRescaledCubeField F_sc
                  (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) (ν k))
                  (killingCouplingRatio F_sc L * β'_lat k) (cube4 (N'_lat k))) n F_s.1)
              atTop (𝓝 (S n F_s))) ∧
          (∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F_s : OffDiagSchwartzSubmodule n),
            S n (offDiagO4N n Q F_s) = S n F_s) ∧
          (∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
            (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0) ∧
          EuclideanFields S (C₀ * (2 ^ 16 * Real.pi ^ 4)) 8 ∧
          Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag (hlaws.osHyp hC₀))
            (Real.log (20 / 17) / ℓ_conf) ∧
          (∀ f₁ : OffDiagSchwartzSubmodule 1, S 1 f₁ = 0 * (∫ x : SpacetimeN 1, f₁.1 x)) ∧
          (∃ T_u : SeparatedTestQuadruple4D, ursellCumulant4 S T_u ≠ 0) ∧
          Nonempty (GroundedYangMills4D G L) := by
  have hβ_props := twoLoopBetaSchedule_pos_and_tendsto_atTop G L hβc hδ_lo
  have hrK_pos : 0 < killingCouplingRatio F_sc L :=
    div_pos F_sc.hc_R_pos (killingRatio_pos L)
  exact quotient_unpacked_continuum_tuple_of_general_cover_schedule F_sc L hℓ hβc hδ_lo hδ_zero
    K hK_top
    (fun m ↦ killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m)
    (fun m ↦ mul_pos hrK_pos (hβ_props.2.1 m))
    (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀))
    hcold_sc hdecay_sc R hR t₀ ht₀ f hf_bdd hf_pos hv₀ hv_floor_sc C₀ hC₀ hoffB
    hrot_sc T₀ hδ4 hUrsell4_lb_sc hschw_diff

/-- **CQL3b (`groundedYangMills4D_of_universalCover_transfer`):**
    Projection onto `0 < transmutedLambdaYM G L ℓ_conf M₀ β_cross ∧ Nonempty (GroundedYangMills4D G
    L)` for any compact connected simple Lie group `(G, L)` (`pi1Order ≥ 1`). -/
theorem groundedYangMills4D_of_universalCover_transfer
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
    (hcold_sc : ∀ m : ℕ,
      swapDefect4D G_sc F_sc.wilsonPlaq
        (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m)
        (dyadicConfBase M₀ m) ≤ 1 / 80)
    (hdecay_sc : ∀ p : ℕ, Tendsto
      (fun m : ℕ ↦ (17 / 20 : ℝ) ^ (2 ^ K m) *
        (1 + |canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m|) ^ p)
      atTop (𝓝 0))
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0)
    {v₀ : ℝ} (hv₀ : 0 < v₀)
    (hv_floor_sc : ∀ᶠ m : ℕ in atTop,
      v₀ ≤ (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m) ^ 2 *
        latVar F_sc.wilsonPlaq
          (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m)
          (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
          (plaqCubeCellField F_sc.wilsonPlaq) R hR t₀ ht₀ f hf_bdd hf_pos)
    (C₀ : ℝ) (hC₀ : 1 ≤ C₀)
    (hoffB : ∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((twoLoopTorusSide M₀ K m : ℝ) * twoLoopSpacing ℓ_conf M₀ m / 4) →
        |siteCorr L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
          (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
          (rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
            (twoLoopBetaSchedule G L β_cross δβ m) (cube4 (twoLoopTorusSide M₀ K m))) k y| ≤
          C₀ ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3))))
    (hrot_sc : ∀ (k : ℕ) (F_s : OffDiagSchwartzSubmodule k),
      Tendsto (fun m : ℕ ↦
        latticeSchwinger F_sc.wilsonPlaq
            (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m)
            (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
            (faithfulRescaledCubeField F_sc
              (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m)
              (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m)
              (cube4 (twoLoopTorusSide M₀ K m))) k
            (schwartzO4N k (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F_s.1) -
          latticeSchwinger F_sc.wilsonPlaq
            (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m)
            (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
            (faithfulRescaledCubeField F_sc
              (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m)
              (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m)
              (cube4 (twoLoopTorusSide M₀ K m))) k F_s.1)
        atTop (𝓝 0))
    (T₀ : SeparatedTestQuadruple4D) {δ4 : ℝ} (hδ4 : 0 < δ4)
    (hUrsell4_lb_sc : ∀ᶠ m : ℕ in atTop,
      δ4 ≤ ‖ursellCumulant4
        (faithfulRescaledCubeFam F_sc (twoLoopTorusSide M₀ K) (twoLoopSpacing ℓ_conf M₀)
          (fun j ↦ killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ j)
          (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀)) m) T₀‖)
    (hschw_diff : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        latticeSchwinger L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
            (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
            (rescaledCubeField L.carrier
              (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
              (twoLoopBetaSchedule G L β_cross δβ m)
              (cube4 (twoLoopTorusSide M₀ K m))) n F_s.1 -
          latticeSchwinger F_sc.wilsonPlaq
            (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m)
            (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
            (faithfulRescaledCubeField F_sc
              (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m)
              (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m)
              (cube4 (twoLoopTorusSide M₀ K m))) n F_s.1)
        atTop (𝓝 0)) :
    0 < transmutedLambdaYM G L ℓ_conf M₀ β_cross ∧
    Nonempty (GroundedYangMills4D G L) := by
  obtain ⟨hΛ, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hG⟩ :=
    quotient_unpacked_continuum_tuple_of_cover_transfer F_sc L hℓ hβc hδ_lo hδ_zero K hK_top
      hcold_sc hdecay_sc R hR t₀ ht₀ f hf_bdd hf_pos hv₀ hv_floor_sc C₀ hC₀ hoffB
      hrot_sc T₀ hδ4 hUrsell4_lb_sc hschw_diff
  exact ⟨hΛ, hG.2⟩

end UniversalCoverToQuotientTransfer

/-!
## Section 4 (`CQL4`): Hypothesis-Free Twenty-Family Quotient Census, Cohomological Dichotomy, &
Two-Sided Refusals
-/

section TwentyFamilyQuotientAndCohomologySynthesis

/-- **CQL4 (`twenty_family_quotient_cohomology_and_monopole_synthesis`):**
    Hypothesis-free structural synthesis across all `20` Cartan quotient tags, Lagrange duality
    across `CompactSimpleGaugeFamily`, open-cube vs periodic-torus `H^2` dichotomy, `SO(3)`
    monopole action bounds, abelian/semisimple refusals, and universal-cover lifting for every
    compact connected simple Lie group `(G, L)`: a `[SimplyConnectedSpace]` cover `(G_sc, L_sc)`
    with the datum label `pi1Order = 1`, a faithful carrier `F_sc` of its own (nothing is stated
    about the structure's carrier `L_sc.carrier`), and central covers onto `G` and
    `carrierRange L`. -/
theorem twenty_family_quotient_cohomology_and_monopole_synthesis :
    Fintype.card CompactSimpleFamilyTag20 = 20 ∧
    (∀ F : CompactSimpleGaugeFamily,
      0 < F.toCentralQuotientDatum.pi1Order ∧
      F.toCentralQuotientDatum.pi1Order * F.toCentralQuotientDatum.centerOrder =
        F.toCentralQuotientDatum.root.centerOrderSimplyConnected) ∧
    Subsingleton (BoxH2 (openCylinderDims 2 2) (ZMod 2)) ∧
    64 ≤ Nat.card (TorusH2 (boxFull4D 1) (ZMod 2)) ∧
    (1477457 : ℝ) / 1000000 < so3MonopoleMin ∧
    so3MonopoleMin < 3 / 2 ∧
    IsEmpty (IsCompactConnectedSimpleLieGroup (SONGroup 2)) ∧
    IsEmpty (IsCompactConnectedSimpleLieGroup (SU2Group × SU2Group)) ∧
    (∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [T2Space G] [SecondCountableTopology G]
      [MeasurableSpace G] [BorelSpace G]
      (L : IsCompactConnectedSimpleLieGroup G),
      ∃ (G_sc : Type) (_ : Group G_sc) (_ : TopologicalSpace G_sc) (_ : IsTopologicalGroup G_sc)
        (_ : CompactSpace G_sc) (_ : T2Space G_sc) (_ : SecondCountableTopology G_sc)
        (_ : MeasurableSpace G_sc) (_ : BorelSpace G_sc) (_ : SimplyConnectedSpace G_sc)
        (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
        (d_sc : ℕ) (_ : FaithfulGaugeCarrier G_sc d_sc)
        (π_G : G_sc →* G) (π : G_sc →* carrierRange L),
        L_sc.quotientDatum.pi1Order = 1 ∧
        Continuous π_G ∧ Function.Surjective π_G ∧
        π_G.ker ≤ Subgroup.center G_sc ∧ (π_G.ker : Set G_sc).Finite ∧
        Measure.map π_G (probHaar G_sc) = probHaar G ∧
        Continuous π ∧ Function.Surjective π ∧
        π.ker ≤ Subgroup.center G_sc ∧ (π.ker : Set G_sc).Finite ∧
        Measure.map π (probHaar G_sc) = probHaar (carrierRange L)) := by
  have htor64 : 64 ≤ Nat.card (TorusH2 (boxFull4D 1) (ZMod 2)) := by
    have h := torus4D_H2_card_ge (boxFull4D 1) (ZMod 2)
    have hc2 : Fintype.card (ZMod 2) = 2 := ZMod.card 2
    rw [hc2] at h
    norm_num at h
    exact h
  have hdual := fun F : CompactSimpleGaugeFamily ↦
    Aperanton.AllCompactSimpleLieGroups.central_quotient_lagrange_duality F.toCentralQuotientDatum
  refine ⟨card_compactSimpleFamilyTag20,
    fun F ↦ ⟨Nat.lt_of_lt_of_le Nat.zero_lt_one (hdual F).1, F.toCentralQuotientDatum.hquot⟩,
    box_H2_subsingleton (openCylinderDims 2 2) (ZMod 2),
    htor64,
    so3MonopoleMin_bounds.1,
    so3MonopoleMin_bounds.2.2.1,
    so2_not_compactConnectedSimpleLieGroup,
    su2Prod_not_compactConnectedSimpleLieGroup,
    fun G _ _ _ _ _ _ _ _ L ↦ ?_⟩
  obtain ⟨G_sc, _, _, _, _, _, _, _, _, _, L_sc, d_sc, F_sc, π_G, π,
    hpi1, hπG_c, hπG_s, hπG_k, hπG_f, hπG_h,
    hπ_c, hπ_s, hπ_k, hπ_f, hπ_h, _⟩ :=
    exists_simplyConnected_universalCover_faithful_of_simple G L
  exact ⟨G_sc, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    L_sc, d_sc, F_sc, π_G, π,
    hpi1, hπG_c, hπG_s, hπG_k, hπG_f, hπG_h, hπ_c, hπ_s, hπ_k, hπ_f, hπ_h⟩

end TwentyFamilyQuotientAndCohomologySynthesis

/-!
## Section 5 (`CQL5`): Sheet-Exact Universal-Cover Plaquette Potential (`tameSheetPlaq`)
-/

section TameSheetExactCoverPotential

/-- Smooth conjugation-and-inversion-invariant plaquette potential on a faithful central cover
    `(G_sc, F_sc)` that equals `matrixPlaq L (π u)` identically on the small-field ball
    `(d_sc : ℝ) - F_sc.wilsonPlaq u ≤ δ_V / 4` while strictly penalizing all non-identity center
    sheets via `F_sc.wilsonPlaq`. -/
def tameSheetPlaq
    {G_sc G : Type*} [Group G_sc] [TopologicalSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d_sc : ℕ}
    (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (π : G_sc →* carrierRange L) (δ_V : ℝ) (u : G_sc) : ℝ :=
  let χ := Real.smoothTransition (2 - 4 * ((d_sc : ℝ) - F_sc.wilsonPlaq u) / δ_V)
  χ * matrixPlaq L (π u) + (1 - χ) * ((L.repDim : ℝ) - ((d_sc : ℝ) - F_sc.wilsonPlaq u))

/-- **CQL5 (`exists_tameSheetPlaq_universalCover_exact_and_penalized`):**
    Proves existence of `V₁`, `U_exact ⊆ V₁`, and `δ_V > 0` such that `s_tame := tameSheetPlaq L
    F_sc π δ_V` equals `matrixPlaq L (π u) = L.carrier.wilsonPlaq g` identically on `U_exact`
    (`ΔS = 0`), attains `L.repDim` uniquely at `1 ∈ G_sc`, and penalizes every `z ∈ π.ker \ {1}`
    by at least `δ_V > 0`. -/
theorem exists_tameSheetPlaq_universalCover_exact_and_penalized
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (π : G_sc →* carrierRange L) (hπ_cont : Continuous π)
    (hπ_surj : Function.Surjective π) (hker_fin : (π.ker : Set G_sc).Finite) :
    ∃ (V₁ U_exact : Set G_sc) (δ_V : ℝ),
      let s_tame := tameSheetPlaq L F_sc π δ_V
      IsOpen V₁ ∧ (1 : G_sc) ∈ V₁ ∧ V₁ ∩ (π.ker : Set G_sc) = {(1 : G_sc)} ∧
      IsOpen U_exact ∧ (1 : G_sc) ∈ U_exact ∧ U_exact ⊆ V₁ ∧
      0 < δ_V ∧
      Continuous s_tame ∧
      (∀ h u : G_sc, s_tame (h * u * h⁻¹) = s_tame u) ∧
      (∀ u : G_sc, s_tame u⁻¹ = s_tame u) ∧
      s_tame 1 = (L.repDim : ℝ) ∧
      (∀ u : G_sc, s_tame u ≤ (L.repDim : ℝ)) ∧
      (∀ u : G_sc, s_tame u = (L.repDim : ℝ) ↔ u = 1) ∧
      (∀ u ∈ U_exact, s_tame u = matrixPlaq L (π u)) ∧
      (∀ (u : G_sc) (g : G), u ∈ U_exact → π u = carrierOnto L g →
        s_tame u = L.carrier.wilsonPlaq g) ∧
      (∀ z ∈ π.ker, z ≠ 1 → s_tame z ≤ (L.repDim : ℝ) - δ_V) := by
  obtain ⟨V₁, V₆, _, hV₁_open, h1V₁, _, _,
    _, _, _, hprod6, hV₆_ker, _, _, _, _, _, _⟩ :=
    exists_finite_ker_small_field_neighborhoods π hπ_cont hπ_surj hker_fin
  have hV₁_sub_V₆ : V₁ ⊆ V₆ := fun u hu ↦ by
    simpa using hprod6 u hu 1 h1V₁ 1 h1V₁ 1 h1V₁ 1 h1V₁ 1 h1V₁
  have hV₁_ker : V₁ ∩ (π.ker : Set G_sc) = {(1 : G_sc)} := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hzV₁, hzK⟩ ↦ Set.mem_singleton_iff.mp (hV₆_ker ▸ ⟨hV₁_sub_V₆ hzV₁, hzK⟩), ?_⟩
    rintro rfl
    exact ⟨h1V₁, π.ker.one_mem⟩
  have hlaws := faithful_wilsonPlaq_laws F_sc
  have hcont_F : Continuous F_sc.wilsonPlaq := hlaws.2.1
  have hconj_F := hlaws.2.2.1
  have hinv_F := hlaws.2.2.2.1
  have hone_F := hlaws.2.2.2.2.1
  have habs_F := hlaws.2.2.2.2.2.1
  have hiff_F := hlaws.2.2.2.2.2.2.2
  let defSc : G_sc → ℝ := fun u ↦ (d_sc : ℝ) - F_sc.wilsonPlaq u
  have hdef_cont : Continuous defSc := continuous_const.sub hcont_F
  have hdef_nn : ∀ u : G_sc, 0 ≤ defSc u := fun u ↦ by
    have hle : F_sc.wilsonPlaq u ≤ (d_sc : ℝ) := (le_abs_self _).trans (habs_F u)
    dsimp [defSc]; linarith
  have hdef_pos : ∀ {u : G_sc}, u ≠ 1 → 0 < defSc u := fun {u} hne ↦ by
    have hle : F_sc.wilsonPlaq u ≤ (d_sc : ℝ) := (le_abs_self _).trans (habs_F u)
    have hlt : F_sc.wilsonPlaq u < (d_sc : ℝ) :=
      lt_of_le_of_ne hle (fun heq ↦ hne ((hiff_F u).mp heq))
    dsimp [defSc]; linarith
  have hδ_ex : ∃ δ_V : ℝ, 0 < δ_V ∧ ∀ u : G_sc, defSc u < δ_V → u ∈ V₁ := by
    let K : Set G_sc := V₁ᶜ
    have hK_closed : IsClosed K := isClosed_compl_iff.mpr hV₁_open
    by_cases hKne : K.Nonempty
    · obtain ⟨u₀, hu₀K, hu₀_min⟩ :=
        hK_closed.isCompact.exists_isMinOn hKne hdef_cont.continuousOn
      have hu₀_ne : u₀ ≠ 1 := fun h1 ↦ hu₀K (h1 ▸ h1V₁)
      refine ⟨defSc u₀, hdef_pos hu₀_ne, fun u hu ↦ ?_⟩
      by_contra hnotV
      have hmin_le : defSc u₀ ≤ defSc u := isMinOn_iff.mp hu₀_min u hnotV
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hKne
      refine ⟨1, one_pos, fun u _ ↦ ?_⟩
      by_contra hnotV
      have hm : u ∈ K := hnotV
      rw [hKne] at hm
      exact hm
  obtain ⟨δ_V, hδ_pos, hδ_in_V₁⟩ := hδ_ex
  let U_exact : Set G_sc := {u : G_sc | defSc u < δ_V / 4}
  have hU_open : IsOpen U_exact := isOpen_lt hdef_cont continuous_const
  have h1U : (1 : G_sc) ∈ U_exact := by
    change (d_sc : ℝ) - F_sc.wilsonPlaq 1 < δ_V / 4
    rw [hone_F, sub_self]
    linarith
  have hU_sub_V₁ : U_exact ⊆ V₁ :=
    fun u hu ↦ hδ_in_V₁ u (by change defSc u < δ_V / 4 at hu; linarith)
  have hmat_eq : matrixPlaq L = (carrierRangeGaugeCarrier L).wilsonPlaq :=
    (carrierRangeGaugeCarrier_wilsonPlaq_eq_matrixPlaq L).symm
  have hmat_cont : Continuous (fun u : G_sc ↦ matrixPlaq L (π u)) := by
    rw [hmat_eq]
    exact (carrierRangeGaugeCarrier L).continuous_wilsonPlaq.comp hπ_cont
  have hmat_le : ∀ w : carrierRange L, matrixPlaq L w ≤ (L.repDim : ℝ) := fun w ↦
    (le_abs_self _).trans (abs_charPlaq_le_dim (carrierRange L) (carrierRangeRep L) w)
  let s_tame := tameSheetPlaq L F_sc π δ_V
  have hs_cont : Continuous s_tame := by
    let χ_fn : G_sc → ℝ := fun u ↦
      Real.smoothTransition (2 - 4 * ((d_sc : ℝ) - F_sc.wilsonPlaq u) / δ_V)
    have hχ_cont : Continuous χ_fn :=
      Real.smoothTransition.continuous.comp
        (continuous_const.sub ((continuous_const.mul hdef_cont).div_const δ_V))
    exact (hχ_cont.mul hmat_cont).add
      ((continuous_const.sub hχ_cont).mul (continuous_const.sub hdef_cont))
  have hs_conj : ∀ h u : G_sc, s_tame (h * u * h⁻¹) = s_tame u := fun h u ↦ by
    have hm : matrixPlaq L (π (h * u * h⁻¹)) = matrixPlaq L (π u) := by
      rw [map_mul, map_mul, map_inv, hmat_eq]
      exact (carrierRangeGaugeCarrier L).wilsonPlaq_conj (π h) (π u)
    dsimp only [s_tame, tameSheetPlaq]
    rw [hconj_F h u, hm]
  have hs_inv : ∀ u : G_sc, s_tame u⁻¹ = s_tame u := fun u ↦ by
    have hm : matrixPlaq L (π u⁻¹) = matrixPlaq L (π u) := by
      rw [map_inv, hmat_eq]
      exact (carrierRangeGaugeCarrier L).wilsonPlaq_inv (π u)
    dsimp only [s_tame, tameSheetPlaq]
    rw [hinv_F u, hm]
  have hs_exact : ∀ u ∈ U_exact, s_tame u = matrixPlaq L (π u) := fun u hu ↦ by
    change defSc u < δ_V / 4 at hu
    have hdiv : 4 * defSc u / δ_V < 1 := (div_lt_one hδ_pos).mpr (by linarith)
    have hchi1 : Real.smoothTransition (2 - 4 * defSc u / δ_V) = 1 :=
      Real.smoothTransition.one_of_one_le (by linarith)
    dsimp only [s_tame, tameSheetPlaq]
    change Real.smoothTransition (2 - 4 * defSc u / δ_V) * matrixPlaq L (π u) +
      (1 - Real.smoothTransition (2 - 4 * defSc u / δ_V)) * ((L.repDim : ℝ) - defSc u) = _
    rw [hchi1]
    ring
  have hs_one : s_tame 1 = (L.repDim : ℝ) := by
    rw [hs_exact 1 h1U, map_one]
    exact (matrixPlaq_eq_dim_iff_one L 1).mpr rfl
  have hs_le : ∀ u : G_sc, s_tame u ≤ (L.repDim : ℝ) := fun u ↦ by
    set χ := Real.smoothTransition (2 - 4 * defSc u / δ_V)
    have hχ0 : 0 ≤ χ := Real.smoothTransition.nonneg _
    have hχ1 : χ ≤ 1 := Real.smoothTransition.le_one _
    have hm := hmat_le (π u)
    have hd := hdef_nn u
    dsimp only [s_tame, tameSheetPlaq]
    change χ * matrixPlaq L (π u) + (1 - χ) * ((L.repDim : ℝ) - defSc u) ≤ (L.repDim : ℝ)
    nlinarith
  have hs_iff : ∀ u : G_sc, s_tame u = (L.repDim : ℝ) ↔ u = 1 := fun u ↦ by
    refine ⟨fun heq ↦ ?_, fun h1 ↦ h1 ▸ hs_one⟩
    by_contra hne
    set χ := Real.smoothTransition (2 - 4 * defSc u / δ_V)
    have hχ0 : 0 ≤ χ := Real.smoothTransition.nonneg _
    have hχ1 : χ ≤ 1 := Real.smoothTransition.le_one _
    have hm : 0 ≤ (L.repDim : ℝ) - matrixPlaq L (π u) := sub_nonneg.mpr (hmat_le (π u))
    have hd_pos : 0 < defSc u := hdef_pos hne
    have hsum0 : χ * ((L.repDim : ℝ) - matrixPlaq L (π u)) + (1 - χ) * defSc u = 0 := by
      dsimp only [s_tame, tameSheetPlaq] at heq
      change χ * matrixPlaq L (π u) +
        (1 - χ) * ((L.repDim : ℝ) - defSc u) = (L.repDim : ℝ) at heq
      linarith
    have h1_chi_zero : 1 - χ = 0 := by
      have hterm1 : 0 ≤ χ * ((L.repDim : ℝ) - matrixPlaq L (π u)) := mul_nonneg hχ0 hm
      have hterm2 : (1 - χ) * defSc u ≤ 0 := by linarith
      have hterm2_nn : 0 ≤ (1 - χ) * defSc u := mul_nonneg (by linarith) hd_pos.le
      exact (mul_eq_zero.mp (le_antisymm hterm2 hterm2_nn)).resolve_right hd_pos.ne'
    have hχ_eq1 : χ = 1 := by linarith
    have harg_pos : 0 < 2 - 4 * defSc u / δ_V := by
      by_contra hle
      have h0 : χ = 0 := Real.smoothTransition.zero_of_nonpos (le_of_not_gt hle)
      linarith
    have hdef_lt : defSc u < δ_V := by
      have hdiv : 4 * defSc u / δ_V < 2 := by linarith
      have hm4 : 4 * defSc u < 2 * δ_V := (div_lt_iff₀ hδ_pos).mp hdiv
      linarith
    have hu_V₁ : u ∈ V₁ := hδ_in_V₁ u hdef_lt
    have hmat_dim : matrixPlaq L (π u) = (L.repDim : ℝ) := by
      rw [hχ_eq1, one_mul, sub_self, zero_mul, add_zero] at hsum0
      linarith
    have hu_ker : u ∈ (π.ker : Set G_sc) :=
      MonoidHom.mem_ker.mpr ((matrixPlaq_eq_dim_iff_one L (π u)).mp hmat_dim)
    exact hne (Set.mem_singleton_iff.mp (hV₁_ker ▸ ⟨hu_V₁, hu_ker⟩))
  have hs_pen : ∀ z ∈ π.ker, z ≠ 1 → s_tame z ≤ (L.repDim : ℝ) - δ_V := fun z hzK hne ↦ by
    have hz_not_V₁ : z ∉ V₁ := fun hzV₁ ↦
      hne (Set.mem_singleton_iff.mp (hV₁_ker ▸ ⟨hzV₁, hzK⟩))
    have hdef_ge : δ_V ≤ defSc z := le_of_not_gt (fun hlt ↦ hz_not_V₁ (hδ_in_V₁ z hlt))
    have hdiv_ge : 4 ≤ 4 * defSc z / δ_V := by
      rw [le_div_iff₀ hδ_pos]
      linarith
    have hchi0 : Real.smoothTransition (2 - 4 * defSc z / δ_V) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    dsimp only [s_tame, tameSheetPlaq]
    change Real.smoothTransition (2 - 4 * defSc z / δ_V) * matrixPlaq L (π z) +
      (1 - Real.smoothTransition (2 - 4 * defSc z / δ_V)) * ((L.repDim : ℝ) - defSc z) ≤ _
    rw [hchi0]
    linarith
  refine ⟨V₁, U_exact, δ_V, hV₁_open, h1V₁, hV₁_ker, hU_open, h1U, hU_sub_V₁, hδ_pos,
    hs_cont, hs_conj, hs_inv, hs_one, hs_le, hs_iff, hs_exact, ?_, hs_pen⟩
  intro u g hu hπg
  have h := hs_exact u hu
  rw [hπg] at h
  exact h

end TameSheetExactCoverPotential

/-!
## Section 6 (`CQL6`): Exact Universal-Cover Pullback, Mack–Petkova–Tomboulis Sheet Partition of
Unity, 1-Coboundary Haar Invariance, and Off-Diagonal Shell-to-Schwinger Transfer (`CQL6a`–`CQL6c`)
-/

section CoverPullbackAndTomboulisSheetDecomposition

/-- **CQL6a (`cover_pullback_rescaledCubeField_and_schwinger_eq`):**
    For ANY continuous surjective group homomorphism `π : G_sc →* G` between compact Hausdorff
    second-countable Borel groups and ANY continuous plaquette action `s : G → ℝ` on a 4D torus
    `Site4D N`, pulling `s` back to `s ∘ π` on `G_sc` preserves `wilsonPartition4D`, `fieldMean`,
    `siteCorrSites`, `siteCorr`, and `latticeSchwinger` **identically** at every finite `(N, a, β,
    Z)`. -/
theorem cover_pullback_rescaledCubeField_and_schwinger_eq
    {G_sc G : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (π : G_sc →* G) (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (s : G → ℝ) (hs_cont : Continuous s) (Z β a : ℝ) :
    let s_pull : G_sc → ℝ := s ∘ π
    let φ_G : Site4D N → (Link4D N → G) → ℝ :=
      aff Z (fieldMean s β N (plaqCubeCellField s)) (plaqCubeCellField s)
    let φ_pull : Site4D N → (Link4D N → G_sc) → ℝ :=
      aff Z (fieldMean s_pull β N (plaqCubeCellField s_pull)) (plaqCubeCellField s_pull)
    wilsonPartition4D G_sc s_pull β N = wilsonPartition4D G s β N ∧
    fieldMean s_pull β N (plaqCubeCellField s_pull) =
      fieldMean s β N (plaqCubeCellField s) ∧
    (∀ (k : ℕ) (y : SpacetimeN k),
      siteCorr s_pull β N a φ_pull k y = siteCorr s β N a φ_G k y) ∧
    (∀ (n : ℕ) (F_s : SchwartzMap (SpacetimeN n) ℂ),
      latticeSchwinger s_pull β N a φ_pull n F_s =
        latticeSchwinger s β N a φ_G n F_s) := by
  intro s_pull φ_G φ_pull
  have hcov :=
    Aperanton.PathHomotopyUniversalCover4D.cover_pullback_wilsonAction4D_and_ymExpect4D_local
      π hπ_cont hπ_surj N s hs_cont β
  have hplaq_cell : ∀ (x : Site4D N) (U : Link4D N → G_sc),
      plaqCubeCellField s_pull x U = plaqCubeCellField s x (fun e ↦ π (U e)) := by
    intro x U
    unfold plaqCubeCellField
    have hs1 : s_pull 1 = s 1 := by dsimp [s_pull]; rw [map_one]
    rw [hs1]
    congr 1
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    dsimp [s_pull]
    congr 1
    unfold plaquetteHolonomy4D
    simp only [map_mul, map_inv]
  have hmean : fieldMean s_pull β N (plaqCubeCellField s_pull) =
      fieldMean s β N (plaqCubeCellField s) := by
    unfold fieldMean
    have hfun : plaqCubeCellField s_pull 0 =
        fun U : Link4D N → G_sc ↦ plaqCubeCellField s 0 (fun e ↦ π (U e)) :=
      funext (hplaq_cell 0)
    rw [hfun]
    exact hcov.2.2.2.2 (plaqCubeCellField s 0) (continuous_plaqCubeCellField hs_cont 0)
  have hφ_pull_eq : ∀ (x : Site4D N) (U : Link4D N → G_sc),
      φ_pull x U = φ_G x (fun e ↦ π (U e)) := by
    intro x U
    dsimp [φ_pull, φ_G, aff]
    rw [hmean, hplaq_cell x U]
  have hφ_G_cont : ∀ x : Site4D N, Continuous (φ_G x) :=
    fun x ↦ cont_aff Z _ (fun z ↦ continuous_plaqCubeCellField hs_cont z) x
  have hcorr : ∀ (k : ℕ) (y : SpacetimeN k),
      siteCorr s_pull β N a φ_pull k y = siteCorr s β N a φ_G k y := by
    intro k y
    unfold siteCorr siteCorrSites
    let σ := fun i : Fin k ↦ idxSite N (cellIdx a k y i)
    have hprod_eq : (fun U : Link4D N → G_sc ↦ ∏ i : Fin k, φ_pull (σ i) U) =
        fun U : Link4D N → G_sc ↦ ∏ i : Fin k, φ_G (σ i) (fun e ↦ π (U e)) := by
      funext U
      exact Finset.prod_congr rfl fun i _ ↦ hφ_pull_eq (σ i) U
    rw [hprod_eq]
    exact hcov.2.2.2.2 (fun V : Link4D N → G ↦ ∏ i : Fin k, φ_G (σ i) V)
      (continuous_finsetProd Finset.univ fun i _ ↦ hφ_G_cont (σ i))
  refine ⟨hcov.2.2.2.1, hmean, hcorr, fun n F_s ↦ ?_⟩
  rw [latticeSchwinger_apply_siteCorr, latticeSchwinger_apply_siteCorr]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [hcorr n x]

/-- Direct instantiation of `cover_pullback_rescaledCubeField_and_schwinger_eq` onto `UnivCover L`
    for `rescaledCubeField L.carrier Z β (cube4 N)` (`CQL6a`). -/
theorem univCover_pullback_rescaledCubeField_and_schwinger_eq
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (N : ℕ) [NeZero N] (Z β a : ℝ) :
    let π_G := Aperanton.PathHomotopyUniversalCover4D.univProjOntoGroup L
    let s_pull : Aperanton.PathHomotopyUniversalCover4D.UnivCover L → ℝ :=
      L.carrier.wilsonPlaq ∘ π_G
    let φ_pull :=
      aff Z (fieldMean s_pull β (cube4 N) (plaqCubeCellField s_pull)) (plaqCubeCellField s_pull)
    wilsonPartition4D (Aperanton.PathHomotopyUniversalCover4D.UnivCover L) s_pull β (cube4 N) =
      wilsonPartition4D G L.carrier.wilsonPlaq β (cube4 N) ∧
    (∀ (k : ℕ) (y : SpacetimeN k),
      siteCorr s_pull β (cube4 N) a φ_pull k y =
        siteCorr L.carrier.wilsonPlaq β (cube4 N) a
          (rescaledCubeField L.carrier Z β (cube4 N)) k y) ∧
    (∀ (n : ℕ) (F_s : SchwartzMap (SpacetimeN n) ℂ),
      latticeSchwinger s_pull β (cube4 N) a φ_pull n F_s =
        latticeSchwinger L.carrier.wilsonPlaq β (cube4 N) a
          (rescaledCubeField L.carrier Z β (cube4 N)) n F_s) := by
  have h := cover_pullback_rescaledCubeField_and_schwinger_eq
    (Aperanton.PathHomotopyUniversalCover4D.univProjOntoGroup L)
    (Aperanton.PathHomotopyUniversalCover4D.continuous_univProjOntoGroup L)
    (Aperanton.PathHomotopyUniversalCover4D.surjective_univProjOntoGroup L)
    (cube4 N) L.carrier.wilsonPlaq L.carrier.continuous_wilsonPlaq Z β a
  exact ⟨h.1, h.2.2.1, h.2.2.2⟩

/-- Global Mack–Petkova–Tomboulis center-sheet weight `ρ_α(u)` on a faithful cover `(G_sc, F_sc)`
    over a finite central kernel `π_G.ker`. -/
def sheetWeight
    {G_sc G : Type*} [Group G_sc] [TopologicalSpace G_sc] [Group G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (π_G : G_sc →* G) [Fintype π_G.ker] (α : ℝ) (u : G_sc) : ℝ :=
  Real.exp (α * F_sc.wilsonPlaq u) /
    ∑ z : π_G.ker, Real.exp (α * F_sc.wilsonPlaq (z.1⁻¹ * u))

/-- **CQL6b (`tomboulis_sheet_partition_of_unity_and_cochain_invariance`, `W = 0` Mack–Petkova 1979
    / Tomboulis–Yaffe 1985):**
    Establishes on ANY compact faithful central cover `(G_sc, F_sc)` with `π_G : G_sc →* G`,
    `π_G.ker ≤ Subgroup.center G_sc`, and `[Fintype π_G.ker]`:
    1. Strict positivity `0 < sheetWeight F_sc π_G α u ≤ 1` globally on `G_sc`;
    2. Exact global sheet partition of unity `∑ z : π_G.ker, sheetWeight F_sc π_G α (z.1⁻¹ * u) = 1`
       on ALL of `G_sc` (with zero small-field restriction);
    3. Strict center-sheet exponential suppression `≤ exp(-(α * (δ_Z / 2)))` for all `z ≠ 1`
       whenever `(d_sc : ℝ) - F_sc.wilsonPlaq u ≤ δ_Z / 4`;
    4. Exact 4D `2`-cochain expansion of `wilsonBoltzmann4D (s ∘ π_G) β U` on `Site4D N`;
    5. Exact `1`-coboundary Haar invariance of every `2`-cochain expectation against any continuous
       `π_G.ker`-blind observable `Φ`. -/
theorem tomboulis_sheet_partition_of_unity_and_cochain_invariance
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (π_G : G_sc →* G) (hker_cent : π_G.ker ≤ Subgroup.center G_sc) [Fintype π_G.ker]
    (s : G → ℝ) (hs_cont : Continuous (s ∘ π_G))
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    (∀ (α : ℝ) (u : G_sc),
      0 < sheetWeight F_sc π_G α u ∧ sheetWeight F_sc π_G α u ≤ 1) ∧
    (∀ (α : ℝ) (u : G_sc),
      ∑ z : π_G.ker, sheetWeight F_sc π_G α (z.1⁻¹ * u) = 1) ∧
    (∃ δ_Z : ℝ, 0 < δ_Z ∧
      ∀ {α : ℝ}, 0 ≤ α → ∀ (u : G_sc),
        (d_sc : ℝ) - F_sc.wilsonPlaq u ≤ δ_Z / 4 →
        ∀ z : π_G.ker, z ≠ 1 →
          sheetWeight F_sc π_G α (z.1⁻¹ * u) ≤ Real.exp (-(α * (δ_Z / 2)))) ∧
    (∀ (β α : ℝ) (U : Link4D N → G_sc),
      wilsonBoltzmann4D (s ∘ π_G) β U =
        ∑ ω : Plaquette4D N → π_G.ker,
          wilsonBoltzmann4D (s ∘ π_G) β U *
            ∏ p : Plaquette4D N, sheetWeight F_sc π_G α ((ω p).1⁻¹ * plaquetteHolonomy4D U p)) ∧
    (∀ (β α : ℝ) (ω : Plaquette4D N → π_G.ker) (η : Link4D N → π_G.ker)
      {Φ : (Link4D N → G_sc) → ℝ},
      Continuous Φ →
      (∀ U : Link4D N → G_sc, Φ (fun e ↦ (η e).1 * U e) = Φ U) →
      (∫ U : Link4D N → G_sc,
          wilsonBoltzmann4D (s ∘ π_G) β U *
            (∏ p : Plaquette4D N, sheetWeight F_sc π_G α ((ω p).1⁻¹ * plaquetteHolonomy4D U p)) *
            Φ U ∂(linkHaar4D G_sc N)) =
        ∫ U : Link4D N → G_sc,
          wilsonBoltzmann4D (s ∘ π_G) β U *
            (∏ p : Plaquette4D N,
              sheetWeight F_sc π_G α
                ((plaquetteHolonomy4D (fun e ↦ (η e).1) p)⁻¹ *
                  (ω p).1⁻¹ * plaquetteHolonomy4D U p)) *
            Φ U ∂(linkHaar4D G_sc N)) := by
  have hlaws := faithful_wilsonPlaq_laws F_sc
  have hcont_F : Continuous F_sc.wilsonPlaq := hlaws.2.1
  have habs_F := hlaws.2.2.2.2.2.1
  have hiff_F := hlaws.2.2.2.2.2.2.2
  have hden_pos : ∀ (α : ℝ) (u : G_sc),
      0 < ∑ z : π_G.ker, Real.exp (α * F_sc.wilsonPlaq (z.1⁻¹ * u)) := fun α u ↦
    Finset.sum_pos (fun z _ ↦ Real.exp_pos _) ⟨1, Finset.mem_univ 1⟩
  have h1_le_den : ∀ (α : ℝ) (u : G_sc),
      Real.exp (α * F_sc.wilsonPlaq u) ≤
        ∑ z : π_G.ker, Real.exp (α * F_sc.wilsonPlaq (z.1⁻¹ * u)) := fun α u ↦ by
    have h := Finset.single_le_sum
      (f := fun z : π_G.ker ↦ Real.exp (α * F_sc.wilsonPlaq (z.1⁻¹ * u)))
      (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ (1 : π_G.ker))
    simpa using h
  have hbounds : ∀ (α : ℝ) (u : G_sc),
      0 < sheetWeight F_sc π_G α u ∧ sheetWeight F_sc π_G α u ≤ 1 := fun α u ↦
    ⟨div_pos (Real.exp_pos _) (hden_pos α u),
      (div_le_one (hden_pos α u)).mpr (h1_le_den α u)⟩
  have hden_shift : ∀ (α : ℝ) (z : π_G.ker) (u : G_sc),
      (∑ w : π_G.ker, Real.exp (α * F_sc.wilsonPlaq (w.1⁻¹ * (z.1⁻¹ * u)))) =
        ∑ w : π_G.ker, Real.exp (α * F_sc.wilsonPlaq (w.1⁻¹ * u)) := fun α z u ↦ by
    have hinv_comm : ∀ w : π_G.ker, w.1⁻¹ * (z.1⁻¹ * u) = (z * w).1⁻¹ * u := fun w ↦ by
      change w.1⁻¹ * (z.1⁻¹ * u) = (z.1 * w.1)⁻¹ * u
      rw [_root_.mul_inv_rev, mul_assoc]
    simp_rw [hinv_comm]
    exact Fintype.sum_equiv (Equiv.mulLeft z)
      (fun w ↦ Real.exp (α * F_sc.wilsonPlaq ((z * w).1⁻¹ * u)))
      (fun w ↦ Real.exp (α * F_sc.wilsonPlaq (w.1⁻¹ * u)))
      (fun _ ↦ rfl)
  have hpou : ∀ (α : ℝ) (u : G_sc),
      ∑ z : π_G.ker, sheetWeight F_sc π_G α (z.1⁻¹ * u) = 1 := fun α u ↦ by
    unfold sheetWeight
    simp_rw [hden_shift α _ u, ← Finset.sum_div]
    exact div_self (hden_pos α u).ne'
  -- Compactness positivity of the two-sheet deficit sum `(d_sc - s(u)) + (d_sc - s(z⁻¹ * u))`
  have hsupp : ∃ δ_Z : ℝ, 0 < δ_Z ∧
      ∀ {α : ℝ}, 0 ≤ α → ∀ (u : G_sc),
        (d_sc : ℝ) - F_sc.wilsonPlaq u ≤ δ_Z / 4 →
        ∀ z : π_G.ker, z ≠ 1 →
          sheetWeight F_sc π_G α (z.1⁻¹ * u) ≤ Real.exp (-(α * (δ_Z / 2))) := by
    classical
    let K_ker : Finset π_G.ker := Finset.univ.erase 1
    let defSc : G_sc → ℝ := fun u ↦ (d_sc : ℝ) - F_sc.wilsonPlaq u
    have hdef_cont : Continuous defSc := continuous_const.sub hcont_F
    have hdef_nn : ∀ u : G_sc, 0 ≤ defSc u := fun u ↦ by
      have hle : F_sc.wilsonPlaq u ≤ (d_sc : ℝ) := (le_abs_self _).trans (habs_F u)
      dsimp [defSc]; linarith
    by_cases hKne : K_ker.Nonempty
    · have hex_z : ∀ z ∈ K_ker, ∃ δ_z : ℝ, 0 < δ_z ∧
          ∀ u : G_sc, δ_z ≤ defSc u + defSc (z.1⁻¹ * u) := by
        intro z hz
        have hz_ne1 : z ≠ 1 := (Finset.mem_erase.mp hz).1
        let gz : G_sc → ℝ := fun u ↦ defSc u + defSc (z.1⁻¹ * u)
        have hgz_cont : Continuous gz :=
          hdef_cont.add (hdef_cont.comp (continuous_const.mul continuous_id))
        obtain ⟨u₀, _, hu₀_min⟩ :=
          isCompact_univ.exists_isMinOn ⟨(1 : G_sc), Set.mem_univ 1⟩ hgz_cont.continuousOn
        have hgz_pos : 0 < gz u₀ := by
          by_contra hle
          have h1_nn := hdef_nn u₀
          have h2_nn := hdef_nn (z.1⁻¹ * u₀)
          have h1_eq : defSc u₀ = 0 := by dsimp [gz] at hle; linarith
          have h2_eq : defSc (z.1⁻¹ * u₀) = 0 := by dsimp [gz] at hle; linarith
          have hu₀_1 : u₀ = 1 :=
            (hiff_F u₀).mp (by dsimp [defSc] at h1_eq; linarith)
          have hzu₀_1 : z.1⁻¹ * u₀ = 1 :=
            (hiff_F (z.1⁻¹ * u₀)).mp (by dsimp [defSc] at h2_eq; linarith)
          rw [hu₀_1, mul_one, inv_eq_one] at hzu₀_1
          exact hz_ne1 (Subtype.ext hzu₀_1)
        exact ⟨gz u₀, hgz_pos, fun u ↦ isMinOn_iff.mp hu₀_min u (Set.mem_univ u)⟩
      choose δ_fn hδ_fn using hex_z
      let δ_Z : ℝ := K_ker.inf' hKne (fun z ↦ if hz : z ∈ K_ker then δ_fn z hz else 1)
      have hδZ_pos : 0 < δ_Z := by
        rw [Finset.lt_inf'_iff]
        intro z hz
        simp only [hz, ↓reduceDIte]
        exact (hδ_fn z hz).1
      refine ⟨δ_Z, hδZ_pos, fun {α} hα u hu z hz_ne ↦ ?_⟩
      have hzK : z ∈ K_ker := Finset.mem_erase.mpr ⟨hz_ne, Finset.mem_univ z⟩
      have hmin_le : δ_Z ≤ δ_fn z hzK := by
        have h := Finset.inf'_le (f := fun w ↦ if hw : w ∈ K_ker then δ_fn w hw else 1) hzK
        simpa [hzK] using h
      have hsum_ge : δ_Z ≤ defSc u + defSc (z.1⁻¹ * u) :=
        hmin_le.trans ((hδ_fn z hzK).2 u)
      have hdiff_ge : δ_Z / 2 ≤ F_sc.wilsonPlaq u - F_sc.wilsonPlaq (z.1⁻¹ * u) := by
        dsimp [defSc] at hsum_ge
        linarith
      have hden_ge : Real.exp (α * F_sc.wilsonPlaq u) ≤
          ∑ w : π_G.ker, Real.exp (α * F_sc.wilsonPlaq (w.1⁻¹ * (z.1⁻¹ * u))) := by
        rw [hden_shift α z u]
        exact h1_le_den α u
      calc sheetWeight F_sc π_G α (z.1⁻¹ * u)
          ≤ Real.exp (α * F_sc.wilsonPlaq (z.1⁻¹ * u)) / Real.exp (α * F_sc.wilsonPlaq u) :=
            div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) hden_ge
        _ = Real.exp (α * F_sc.wilsonPlaq (z.1⁻¹ * u) - α * F_sc.wilsonPlaq u) :=
            (Real.exp_sub _ _).symm
        _ ≤ Real.exp (-(α * (δ_Z / 2))) := by
            apply Real.exp_le_exp.mpr
            nlinarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hKne
      refine ⟨1, one_pos, fun {α} _ _ _ z hz_ne ↦ ?_⟩
      have hzK : z ∈ K_ker := Finset.mem_erase.mpr ⟨hz_ne, Finset.mem_univ z⟩
      rw [hKne] at hzK
      exact (Finset.notMem_empty z hzK).elim
  have hcochain : ∀ (β α : ℝ) (U : Link4D N → G_sc),
      wilsonBoltzmann4D (s ∘ π_G) β U =
        ∑ ω : Plaquette4D N → π_G.ker,
          wilsonBoltzmann4D (s ∘ π_G) β U *
            ∏ p : Plaquette4D N,
              sheetWeight F_sc π_G α ((ω p).1⁻¹ * plaquetteHolonomy4D U p) := by
    intro β α U
    have hsum : (∑ ω : Plaquette4D N → π_G.ker, ∏ p : Plaquette4D N,
        sheetWeight F_sc π_G α ((ω p).1⁻¹ * plaquetteHolonomy4D U p)) = 1 :=
      (Fintype.prod_sum (fun (p : Plaquette4D N) (z : π_G.ker) ↦
        sheetWeight F_sc π_G α (z.1⁻¹ * plaquetteHolonomy4D U p))).symm.trans
        (Finset.prod_eq_one fun p _ ↦ hpou α (plaquetteHolonomy4D U p))
    rw [← Finset.mul_sum, hsum, mul_one]
  have hsw_cont : ∀ (α : ℝ) (z : G_sc) (p : Plaquette4D N),
      Continuous (fun U : Link4D N → G_sc ↦ sheetWeight F_sc π_G α (z * plaquetteHolonomy4D U p)) :=
      by
    intro α z p
    have hp_cont : Continuous (fun U : Link4D N → G_sc ↦ plaquetteHolonomy4D U p) :=
      continuous_plaquetteHolonomy4D G_sc p
    have hnum_c : Continuous (fun U : Link4D N → G_sc ↦
        Real.exp (α * F_sc.wilsonPlaq (z * plaquetteHolonomy4D U p))) :=
      Real.continuous_exp.comp
        (continuous_const.mul (hcont_F.comp (continuous_const.mul hp_cont)))
    have hden_c : Continuous (fun U : Link4D N → G_sc ↦
        ∑ w : π_G.ker, Real.exp (α * F_sc.wilsonPlaq (w.1⁻¹ * (z * plaquetteHolonomy4D U p)))) :=
      continuous_finsetSum Finset.univ fun w _ ↦
        Real.continuous_exp.comp
          (continuous_const.mul
            (hcont_F.comp (continuous_const.mul (continuous_const.mul hp_cont))))
    exact hnum_c.div hden_c fun U ↦ (hden_pos α (z * plaquetteHolonomy4D U p)).ne'
  refine ⟨hbounds, hpou, hsupp, hcochain, ?_⟩
  intro β α ω η Φ hΦ_cont hΦ_inv
  let m_link : Link4D N → G_sc := fun e ↦ (η e).1
  have hm_cent : ∀ e : Link4D N, m_link e ∈ Subgroup.center G_sc :=
    fun e ↦ hker_cent (η e).2
  have hm_ker : ∀ e : Link4D N, m_link e ∈ π_G.ker := fun e ↦ (η e).2
  have hmp := Aperanton.CentreFluxSwapSplit4D.measurePreserving_link_mul G_sc (N := N) m_link
  let RHS_fn : (Link4D N → G_sc) → ℝ := fun U ↦
    wilsonBoltzmann4D (s ∘ π_G) β U *
      (∏ p : Plaquette4D N,
        sheetWeight F_sc π_G α
          ((plaquetteHolonomy4D m_link p)⁻¹ * (ω p).1⁻¹ * plaquetteHolonomy4D U p)) *
      Φ U
  have hRHS_cont : Continuous RHS_fn :=
    ((continuous_wilsonBoltzmann4D G_sc hs_cont β).mul
      (continuous_finsetProd Finset.univ fun p _ ↦
        hsw_cont α ((plaquetteHolonomy4D m_link p)⁻¹ * (ω p).1⁻¹) p)).mul hΦ_cont
  have hmap := integral_map (μ := linkHaar4D G_sc N) hmp.measurable.aemeasurable
    (f := RHS_fn) (by rw [hmp.map_eq]; exact hRHS_cont.aestronglyMeasurable)
  rw [hmp.map_eq] at hmap
  refine (integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)).trans hmap.symm
  dsimp only [RHS_fn]
  have hboltz : wilsonBoltzmann4D (s ∘ π_G) β (m_link * U) = wilsonBoltzmann4D (s ∘ π_G) β U := by
    unfold wilsonBoltzmann4D wilsonAction4D
    congr 2
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    dsimp only [Function.comp_def]
    congr 1
    unfold plaquetteHolonomy4D
    simp only [Pi.mul_apply, map_mul, map_inv]
    have h1 : ∀ e : Link4D N, π_G (m_link e) = 1 := fun e ↦ MonoidHom.mem_ker.mp (hm_ker e)
    simp only [h1, one_mul]
  have hhol_mul : ∀ p : Plaquette4D N,
      plaquetteHolonomy4D (m_link * U) p =
        plaquetteHolonomy4D m_link p * plaquetteHolonomy4D U p := by
    intro p
    unfold plaquetteHolonomy4D
    simp only [Pi.mul_apply]
    let e1 : Link4D N := (p.1, p.2.1.1)
    let e2 : Link4D N := (shiftSite4D p.1 p.2.1.1, p.2.1.2)
    let e3 : Link4D N := (shiftSite4D p.1 p.2.1.2, p.2.1.1)
    let e4 : Link4D N := (p.1, p.2.1.2)
    have hc2 := Subgroup.mem_center_iff.mp (hm_cent e2)
    have hc3 := Subgroup.mem_center_iff.mp (Subgroup.inv_mem (Subgroup.center G_sc) (hm_cent e3))
    have hc4 := Subgroup.mem_center_iff.mp (Subgroup.inv_mem (Subgroup.center G_sc) (hm_cent e4))
    calc m_link e1 * U e1 * (m_link e2 * U e2) * (m_link e3 * U e3)⁻¹ * (m_link e4 * U e4)⁻¹
        = m_link e1 * (U e1 * m_link e2) * U e2 *
            ((U e3)⁻¹ * (m_link e3)⁻¹) * ((U e4)⁻¹ * (m_link e4)⁻¹) := by
            simp only [_root_.mul_inv_rev, mul_assoc]
      _ = m_link e1 * m_link e2 * (U e1 * U e2 * (U e3)⁻¹ * (m_link e3)⁻¹) *
            (U e4)⁻¹ * (m_link e4)⁻¹ := by
            rw [hc2 (U e1)]; simp only [mul_assoc]
      _ = m_link e1 * m_link e2 * (m_link e3)⁻¹ *
            ((U e1 * U e2 * (U e3)⁻¹ * (U e4)⁻¹) * (m_link e4)⁻¹) := by
            rw [hc3 (U e1 * U e2 * (U e3)⁻¹)]; simp only [mul_assoc]
      _ = (m_link e1 * m_link e2 * (m_link e3)⁻¹ * (m_link e4)⁻¹) *
            (U e1 * U e2 * (U e3)⁻¹ * (U e4)⁻¹) := by
            rw [hc4 (U e1 * U e2 * (U e3)⁻¹ * (U e4)⁻¹)]; simp only [mul_assoc]
  have hprod_eq :
      (∏ p : Plaquette4D N,
        sheetWeight F_sc π_G α
          ((plaquetteHolonomy4D m_link p)⁻¹ * (ω p).1⁻¹ *
            plaquetteHolonomy4D (m_link * U) p)) =
      ∏ p : Plaquette4D N,
        sheetWeight F_sc π_G α ((ω p).1⁻¹ * plaquetteHolonomy4D U p) := by
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [hhol_mul p]
    have harg : (plaquetteHolonomy4D m_link p)⁻¹ * (ω p).1⁻¹ *
        (plaquetteHolonomy4D m_link p * plaquetteHolonomy4D U p) =
        (ω p).1⁻¹ * plaquetteHolonomy4D U p := by
      have hc : (ω p).1⁻¹ * plaquetteHolonomy4D m_link p =
          plaquetteHolonomy4D m_link p * (ω p).1⁻¹ := by
        have h := Subgroup.mem_center_iff.mp
          (Subgroup.inv_mem (Subgroup.center G_sc) (hker_cent (ω p).2))
          (plaquetteHolonomy4D m_link p)
        exact h.symm
      calc (plaquetteHolonomy4D m_link p)⁻¹ * (ω p).1⁻¹ *
              (plaquetteHolonomy4D m_link p * plaquetteHolonomy4D U p)
          = (plaquetteHolonomy4D m_link p)⁻¹ *
              ((ω p).1⁻¹ * plaquetteHolonomy4D m_link p) * plaquetteHolonomy4D U p := by
              simp only [mul_assoc]
        _ = (plaquetteHolonomy4D m_link p)⁻¹ *
              (plaquetteHolonomy4D m_link p * (ω p).1⁻¹) * plaquetteHolonomy4D U p := by
              rw [hc]
        _ = (ω p).1⁻¹ * plaquetteHolonomy4D U p := by group
    rw [harg]
  have hΦ_eq : Φ (m_link * U) = Φ U := hΦ_inv U
  rw [hboltz, hprod_eq, hΦ_eq]

/-- **CQL6c (`schwinger_diff_tendsto_zero_of_shell_siteCorr_diff`):**
    Quantitative off-diagonal shell-to-Schwinger convergence transfer: because every
    `F : OffDiagSchwartzSubmodule n` satisfies `IsOffDiagWithSep n δ R F.1` (`0 < δ`, `0 < R`),
    uniform vanishing of `|siteCorr₁ - siteCorr₂| ≤ ε_seq m → 0` on each separated quarter-box
    shell `offDiagShell4D n δ ∩ ballN n (N_lat m * a_lat m / 4)` immediately implies asymptotic
    off-diagonal Schwinger agreement `hschw_diff` across all correlation orders `n : ℕ`. -/
theorem schwinger_diff_tendsto_zero_of_shell_siteCorr_diff
    {G₁ G₂ : Type*}
    [Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁]
    [CompactSpace G₁] [T2Space G₁] [SecondCountableTopology G₁]
    [MeasurableSpace G₁] [BorelSpace G₁]
    [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂]
    [CompactSpace G₂] [T2Space G₂] [SecondCountableTopology G₂]
    [MeasurableSpace G₂] [BorelSpace G₂]
    (s₁ : G₁ → ℝ) (s₂ : G₂ → ℝ)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (a_lat : ℕ → ℝ) (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    (β₁ β₂ : ℕ → ℝ)
    (φ₁ : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G₁) → ℝ)
    (φ₂ : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G₂) → ℝ)
    (hsite_diff : ∀ (n : ℕ) {δ : ℝ}, 0 < δ →
      ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
          (∀ i : Fin n, euclidNormSq4 (y i) ≤ ((N_lat m : ℝ) * a_lat m / 4) ^ 2) →
          |siteCorr s₁ (β₁ m) (cube4 (N_lat m)) (a_lat m) (φ₁ m) n y -
            siteCorr s₂ (β₂ m) (cube4 (N_lat m)) (a_lat m) (φ₂ m) n y| ≤ ε_seq m) :
    ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        latticeSchwinger s₁ (β₁ m) (cube4 (N_lat m)) (a_lat m) (φ₁ m) n F.1 -
          latticeSchwinger s₂ (β₂ m) (cube4 (N_lat m)) (a_lat m) (φ₂ m) n F.1)
        atTop (𝓝 0) := by
  intro n F
  obtain ⟨δ, R, hsep⟩ := F.2
  have hδ : 0 < δ := hsep.1
  have hR : 0 < R := hsep.2.1
  obtain ⟨ε_seq, hε_zero, hev_diff⟩ := hsite_diff n hδ
  have hball_ev : ∀ᶠ m : ℕ in atTop, 4 * R < (N_lat m : ℝ) * a_lat m :=
    hIR.eventually (eventually_gt_atTop (4 * R))
  let I_F : ℝ := ∫ y : SpacetimeN n, ‖F.1 y‖
  have hmaj_zero : Tendsto (fun m : ℕ ↦ max (ε_seq m) 0 * I_F) atTop (𝓝 0) := by
    have hmax0 : Tendsto (fun m : ℕ ↦ max (ε_seq m) 0) atTop (𝓝 0) := by
      have h := hε_zero.max (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0))
      rwa [max_self] at h
    simpa using hmax0.mul_const I_F
  refine squeeze_zero_norm' ?_ hmaj_zero
  filter_upwards [hev_diff, hball_ev] with m hm_diff hm_ball
  rw [latticeSchwinger_apply_siteCorr, latticeSchwinger_apply_siteCorr]
  have hF_int : Integrable (fun y : SpacetimeN n ↦ F.1 y) volume := F.1.integrable
  have hint₁ : Integrable
      (fun y : SpacetimeN n ↦
        F.1 y * ((siteCorr s₁ (β₁ m) (cube4 (N_lat m)) (a_lat m) (φ₁ m) n y : ℝ) : ℂ))
      volume := by
    have hm : AEStronglyMeasurable
        (fun y : SpacetimeN n ↦
          ((siteCorr s₁ (β₁ m) (cube4 (N_lat m)) (a_lat m) (φ₁ m) n y : ℝ) : ℂ)) volume :=
      (memLp_siteCorr s₁ (β₁ m) (cube4 (N_lat m)) (a_lat m) (φ₁ m) n).aestronglyMeasurable
    refine (hF_int.bdd_mul (c := siteCorrBound s₁ (β₁ m) (cube4 (N_lat m)) (φ₁ m) n) hm
      (Filter.Eventually.of_forall fun y ↦ ?_)).congr
      (Filter.Eventually.of_forall fun y ↦ mul_comm _ _)
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_siteCorr_le s₁ (β₁ m) (cube4 (N_lat m)) (a_lat m) (φ₁ m) n y
  have hint₂ : Integrable
      (fun y : SpacetimeN n ↦
        F.1 y * ((siteCorr s₂ (β₂ m) (cube4 (N_lat m)) (a_lat m) (φ₂ m) n y : ℝ) : ℂ))
      volume := by
    have hm : AEStronglyMeasurable
        (fun y : SpacetimeN n ↦
          ((siteCorr s₂ (β₂ m) (cube4 (N_lat m)) (a_lat m) (φ₂ m) n y : ℝ) : ℂ)) volume :=
      (memLp_siteCorr s₂ (β₂ m) (cube4 (N_lat m)) (a_lat m) (φ₂ m) n).aestronglyMeasurable
    refine (hF_int.bdd_mul (c := siteCorrBound s₂ (β₂ m) (cube4 (N_lat m)) (φ₂ m) n) hm
      (Filter.Eventually.of_forall fun y ↦ ?_)).congr
      (Filter.Eventually.of_forall fun y ↦ mul_comm _ _)
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_siteCorr_le s₂ (β₂ m) (cube4 (N_lat m)) (a_lat m) (φ₂ m) n y
  have hsub : (∫ y : SpacetimeN n,
        F.1 y * ((siteCorr s₁ (β₁ m) (cube4 (N_lat m)) (a_lat m) (φ₁ m) n y : ℝ) : ℂ)) -
      ∫ y : SpacetimeN n,
        F.1 y * ((siteCorr s₂ (β₂ m) (cube4 (N_lat m)) (a_lat m) (φ₂ m) n y : ℝ) : ℂ) =
      ∫ y : SpacetimeN n, F.1 y *
        (((siteCorr s₁ (β₁ m) (cube4 (N_lat m)) (a_lat m) (φ₁ m) n y -
            siteCorr s₂ (β₂ m) (cube4 (N_lat m)) (a_lat m) (φ₂ m) n y : ℝ)) : ℂ) := by
    rw [← integral_sub hint₁ hint₂]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    push_cast
    ring
  rw [hsub]
  calc ‖∫ y : SpacetimeN n, F.1 y *
          (((siteCorr s₁ (β₁ m) (cube4 (N_lat m)) (a_lat m) (φ₁ m) n y -
              siteCorr s₂ (β₂ m) (cube4 (N_lat m)) (a_lat m) (φ₂ m) n y : ℝ)) : ℂ)‖
      ≤ ∫ y : SpacetimeN n, max (ε_seq m) 0 * ‖F.1 y‖ := by
          refine norm_integral_le_of_norm_le (hF_int.norm.const_mul (max (ε_seq m) 0))
            (Filter.Eventually.of_forall fun y ↦ ?_)
          by_cases hFy : F.1 y = 0
          · simp [hFy]
          · have hy_bdd : ∀ i : Fin n, euclidNormSq4 (y i) ≤ R ^ 2 := (hsep.2.2 y hFy).1
            have hy_sh : y ∈ offDiagShell4D n δ := (hsep.2.2 y hFy).2
            have hy_qb : ∀ i : Fin n,
                euclidNormSq4 (y i) ≤ ((N_lat m : ℝ) * a_lat m / 4) ^ 2 := fun i ↦ by
              have hR_lt : R ≤ (N_lat m : ℝ) * a_lat m / 4 := by linarith
              exact (hy_bdd i).trans (pow_le_pow_left₀ hR.le hR_lt 2)
            have hd := (hm_diff y hy_sh hy_qb).trans (le_max_left (ε_seq m) 0)
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
            exact mul_le_mul_of_nonneg_right hd (norm_nonneg _)
    _ = max (ε_seq m) 0 * I_F := integral_const_mul (max (ε_seq m) 0) _

end CoverPullbackAndTomboulisSheetDecomposition

end

end Aperanton.CentralQuotientLocalEquiv4D
