/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D

/-!
# The two open predicates of the grounded statement at `SU(2)`, and that statement
  (`Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D`)

Staked before the first compile in
`DOCS/III-UNB-AND-SPANNING-CUT-SET-LAYER2A-JOIN-GROUNDED-WELD-4D-PREREGISTRATION.md`, section 11
(commit `b73af1ac64`), rows `N1` to `N5`. It is the items 0.2 and 0.8 of the staged plan of
2026-11-26.

## What this file proves

- `N1` (`NeutralColdFluxSeqHyp`, a definition): the hypothesis `hseq` of `PTFB1b`
  (`unboundedCold_of_neutralCold_and_fluxSum_tendsto_zero`) as a named predicate of `(G, R, T)`:
  above every bound there are a coupling `β` and sides `L_seq k` on which the neutral sector is
  cold at `1 / 160` and the flux sum of the half box tends to `0`.
- `N2` (`unboundedCold_of_neutralColdFluxSeqHyp`): `N1` gives `(UNB)` for `charPlaq G R`.
- `N3` (`Layer2AAlongLastColdHyp`, a definition): the Layer-2A bundle `J0`
  (`CoverSpanningCutSetLayer2AHyp`) along the last cold coupling at the dyadic sides, for every
  divergent `K`, for `L` with a faithful carrier.
- `N4` (`groundedYangMills4D_of_neutralColdFluxSeqHyp_and_layer2AAlongLastCold`): `N1` on the
  representation of the carrier of `L` and `N3` give `Nonempty (GroundedYangMills4D G L)`.
- `N5` (`su2_grounded_of_fluxSeq_and_layer2A`): at `SU2Group`, with the sign twists
  `su2SignTwists` and the faithfulness of the defining representation
  (`su2_carrier_faithful`): `N1` and `N3` give
  `Nonempty (GroundedYangMills4D SU2Group su2IsCompactConnectedSimpleLieGroup)`.

## What this file does not prove

`N1` and `N3` are definitions of hypotheses. No theorem of this file, and none it imports,
concludes either of them:

- `N1` is the plan's `T1` (the neutral sector cold along the sides) and `T2` (the flux sum
  tending to `0`), for one and the same coupling and sequence of sides;
- `N3` holds, inside `J0`, the plan's `T3` (`hmgf`), `T4` (`hmid_tendsto`), `T5`
  (`hcoarse_af`) and `T6` (the four-point lower bound), along the last-cold schedule.

`N5` is therefore a conditional statement with exactly two hypotheses. It reaches
`GroundedYangMills4D` only, not `ClayCompleteYangMills4D`.

`(UNB)` is not proved. `hoffB` is not proved. `hseq` and `hmgf` are not proved. The
four-dimensional continuum Yang-Mills mass gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D

open Filter Topology MeasureTheory
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.LatticeGaugeModel4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.CentreFluxSwapSplit4D Aperanton.CentreFluxSU2Sectors4D
open Aperanton.ColdBoxCompanionSpecs4D Aperanton.SectorPurity
open Aperanton.UnboundedCold
open Aperanton.PeriodicTwistFluxColdAndSUNFrustratedBarrier4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D

noncomputable section

/-! ## Section 1 (`N1`, `N2`). The flux hypothesis as a predicate -/

/-- **`N1` (`NeutralColdFluxSeqHyp`).** The hypothesis `hseq` of `PTFB1b`: above every bound `B`
    there are a coupling `β ≥ B` and sides `L_seq k` such that the sector of the trivial
    character is cold at `1 / 160` on every side and the flux sum of the half box tends to `0`
    along the sides. -/
def NeutralColdFluxSeqHyp (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {A : Type*} [AddCommGroup A] [Fintype A]
    {d : ℕ} (R : ContUnitaryRep G d) (T : SignTwists G R A) : Prop :=
  ∀ B : ℝ, ∃ (β : ℝ) (L_seq : ℕ → ℕ)
    (hL_nz : ∀ k : ℕ, NeZero (L_seq k)),
    B ≤ β ∧ 0 ≤ β ∧
    (∀ k : ℕ,
      letI := hL_nz k
      SectorCold (secH G R β (L_seq k) T.τ) (secF G R β (L_seq k) T.τ) 0 (1 / 160)) ∧
    Tendsto (fun k : ℕ ↦
      letI := hL_nz k
      fluxSum G (charPlaq G R) β (boxHalf4D (L_seq k)) T.τ) atTop (𝓝 0)

/-- **`N2` (`unboundedCold_of_neutralColdFluxSeqHyp`).** `N1` gives `(UNB)`: this is `PTFB1b`
    with its hypothesis named. -/
theorem unboundedCold_of_neutralColdFluxSeqHyp
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {A : Type*} [AddCommGroup A] [Fintype A]
    {d : ℕ} (R : ContUnitaryRep G d) (T : SignTwists G R A)
    (hseq : NeutralColdFluxSeqHyp G R T) :
    UnboundedCold (swapDefect4D G (charPlaq G R)) :=
  unboundedCold_of_neutralCold_and_fluxSum_tendsto_zero G R T hseq

/-! ## Section 2 (`N3`, `N4`). The Layer-2A bundle along the last-cold schedule -/

/-- **`N3` (`Layer2AAlongLastColdHyp`).** The Layer-2A bundle on the spanning-cut-set event
    along the last cold coupling at the sides `dyadicConfBase M₀ m`, asked for every divergent
    doubling sequence `K`. -/
def Layer2AAlongLastColdHyp
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ)
    (ℓ_conf : ℝ) (M₀ : ℕ) [NeZero M₀] : Prop :=
  ∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
    CoverSpanningCutSetLayer2AHyp L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
      ℓ_conf M₀ K (dyadicLastColdSchedule G L M₀)

/-- **`N4` (`groundedYangMills4D_of_neutralColdFluxSeqHyp_and_layer2AAlongLastCold`).** For `L`
    with a faithful carrier and sign twists `T` on its representation: `N1` and `N3` give the
    grounded statement. This is `U2` with its two hypotheses named. -/
theorem groundedYangMills4D_of_neutralColdFluxSeqHyp_and_layer2AAlongLastCold
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {A : Type*} [AddCommGroup A] [Fintype A] (T : SignTwists G L.carrier.rep A)
    (hseq : NeutralColdFluxSeqHyp G L.carrier.rep T)
    (hlayer2A : Layer2AAlongLastColdHyp L hfaith ℓ_conf M₀) :
    Nonempty (GroundedYangMills4D G L) :=
  groundedYangMills4D_of_fluxSeq_and_spanningCutSet_layer2A L hfaith hℓ T hseq hlayer2A

/-! ## Section 3 (`N5`). The statement at `SU(2)` -/

/-- The defining representation of `SU2Group` is injective. -/
theorem su2_carrier_faithful :
    Function.Injective su2IsCompactConnectedSimpleLieGroup.carrier.rep.ρ :=
  fun _ _ h ↦ su2_ext_iff.mpr h

/-- **`N5` (`su2_grounded_of_fluxSeq_and_layer2A`).** The grounded statement at `SU(2)` from its
    two open predicates: `N1` for the sign twists `su2SignTwists` on the defining
    representation, and `N3` for `su2IsCompactConnectedSimpleLieGroup`. Both are hypotheses. -/
theorem su2_grounded_of_fluxSeq_and_layer2A
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    (hseq : NeutralColdFluxSeqHyp SU2Group su2FundRep su2SignTwists)
    (hlayer2A : Layer2AAlongLastColdHyp su2IsCompactConnectedSimpleLieGroup
      su2_carrier_faithful ℓ_conf M₀) :
    Nonempty (GroundedYangMills4D SU2Group su2IsCompactConnectedSimpleLieGroup) :=
  groundedYangMills4D_of_fluxSeq_and_spanningCutSet_layer2A
    su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful hℓ su2SignTwists hseq hlayer2A

end

end Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D
