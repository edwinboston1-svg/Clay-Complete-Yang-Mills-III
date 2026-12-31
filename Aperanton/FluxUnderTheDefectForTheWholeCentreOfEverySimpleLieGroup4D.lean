/-
  Aperanton.FluxUnderTheDefectForTheWholeCentreOfEverySimpleLieGroup4D
  The flux sum of the twists by the whole centre is under the swap defect, for every compact
  group with a finite centre and for every compact connected simple Lie group of the library at
  its own plaquette function: SU(3) with its 27 twists is one instance.
-/
import Aperanton.FluxUnderTheDefectForEveryGroupOfCentralTwists4D
import Aperanton.SUNCompactSimpleLieGroup4D

set_option linter.style.header false

/-!
# The flux under the defect for the whole centre of every simple Lie group

`FluxUnderTheDefectForEveryGroupOfCentralTwists4D` proves the flux bound for every finite
commutative group of central twists. Here the group is the whole centre on each of the three
spatial directions.

* `CenterTwists`, `centerTwist`, `centerTwist_zero`, `centerTwist_mem_center`,
  `centerTwist_add`, `natCard_centerTwists`: the twists by the whole centre; they are
  `|Z(G)| ^ 3` in number.
* `log_one_add_centerFlux_le_swapDefect4D`, `centerFlux_le_of_cold`: the flux bound for a compact
  group with a finite centre and any continuous unitary carrier.
* `log_one_add_centerFlux_le_swapDefect4D_of_simpleLieGroup`,
  `centerFlux_le_of_cold_of_simpleLieGroup`: the same for every compact connected simple Lie group
  of the library, at the plaquette function of its own carrier.
* `natCard_centerTwists_su3`, `su3_log_one_add_centerFlux_le_swapDefect4D`,
  `su3_centerFlux_le_of_cold`: SU(3), 27 twists.
-/

namespace Aperanton.FluxUnderTheDefectForTheWholeCentreOfEverySimpleLieGroup4D

open Filter Topology MeasureTheory Matrix
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CentreFluxSwapSplit4D Aperanton.CentreFluxBounds4D
open Aperanton.CentreFluxSectorTrace4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.FluxUnderTheDefectForEveryGroupOfCentralTwists4D

noncomputable section

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- The group of the twists by the whole centre: one central element on each of the three
spatial directions. -/
def CenterTwists : Type _ := Additive (Fin 3 → Subgroup.center G)

open scoped IsMulCommutative in
instance instAddCommGroupCenterTwists : AddCommGroup (CenterTwists G) :=
  inferInstanceAs (AddCommGroup (Additive (Fin 3 → Subgroup.center G)))

instance instFintypeCenterTwists [Fintype (Subgroup.center G)] : Fintype (CenterTwists G) :=
  inferInstanceAs (Fintype (Additive (Fin 3 → Subgroup.center G)))

/-- The twist by a triple of central elements. -/
def centerTwist (a : CenterTwists G) : Fin 4 → G :=
  Fin.cases 1 (fun b ↦ ((Additive.toMul a) b : G))

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
lemma centerTwist_zero : centerTwist G (0 : CenterTwists G) = 1 := by
  funext μ
  refine Fin.cases ?_ (fun b ↦ ?_) μ
  · rfl
  · rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
lemma centerTwist_mem_center (a : CenterTwists G) (b : Fin 3) :
    centerTwist G a (Fin.succ b) ∈ Subgroup.center G :=
  ((Additive.toMul a) b).2

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
lemma centerTwist_add (a a' : CenterTwists G) (b : Fin 3) :
    centerTwist G (a + a') (Fin.succ b) =
      centerTwist G a (Fin.succ b) * centerTwist G a' (Fin.succ b) :=
  rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- The twists by the whole centre are `|Z(G)| ^ 3` in number. -/
lemma natCard_centerTwists [Finite (Subgroup.center G)] :
    Nat.card (CenterTwists G) = Nat.card (Subgroup.center G) ^ 3 := by
  change Nat.card (Fin 3 → Subgroup.center G) = _
  rw [Nat.card_fun, Nat.card_fin]

/-- **The flux of the whole centre is under the defect**, for a compact group with a finite
centre and any continuous unitary carrier. -/
theorem log_one_add_centerFlux_le_swapDefect4D [Fintype (Subgroup.center G)] {d : ℕ}
    (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (L : ℕ) [NeZero L] :
    Real.log (1 + fluxSum G (charPlaq G R) β (boxHalf4D L) (centerTwist G)) ≤
      swapDefect4D G (charPlaq G R) β L :=
  log_one_add_fluxSum_le_swapDefect4D_of_centralTwists G R hβ L (centerTwist_zero G)
    (centerTwist_mem_center G) (centerTwist_add G)

/-- In a cold box the flux sum of the whole centre is at most `exp (1/80) - 1`. -/
theorem centerFlux_le_of_cold [Fintype (Subgroup.center G)] {d : ℕ}
    (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (L : ℕ) [NeZero L]
    (hcold : swapDefect4D G (charPlaq G R) β L ≤ 1 / 80) :
    fluxSum G (charPlaq G R) β (boxHalf4D L) (centerTwist G) ≤ Real.exp (1 / 80) - 1 :=
  fluxSum_le_of_cold_of_centralTwists G R hβ L (centerTwist_zero G)
    (centerTwist_mem_center G) (centerTwist_add G) hcold

/-- **The flux of the whole centre is under the defect, for every compact connected simple Lie
group of the library**, at the plaquette function of its own carrier. -/
theorem log_one_add_centerFlux_le_swapDefect4D_of_simpleLieGroup
    (Lg : IsCompactConnectedSimpleLieGroup G) {β : ℝ} (hβ : 0 ≤ β) (L : ℕ) [NeZero L] :
    letI : Fintype (Subgroup.center G) := Lg.hCenter_finite.fintype
    Real.log (1 + fluxSum G Lg.carrier.wilsonPlaq β (boxHalf4D L) (centerTwist G)) ≤
      swapDefect4D G Lg.carrier.wilsonPlaq β L := by
  let _ : Fintype (Subgroup.center G) := Lg.hCenter_finite.fintype
  exact log_one_add_centerFlux_le_swapDefect4D G Lg.carrier.rep hβ L

/-- In a cold box of a compact connected simple Lie group the flux sum of the whole centre is at
most `exp (1/80) - 1`. -/
theorem centerFlux_le_of_cold_of_simpleLieGroup
    (Lg : IsCompactConnectedSimpleLieGroup G) {β : ℝ} (hβ : 0 ≤ β) (L : ℕ) [NeZero L]
    (hcold : swapDefect4D G Lg.carrier.wilsonPlaq β L ≤ 1 / 80) :
    letI : Fintype (Subgroup.center G) := Lg.hCenter_finite.fintype
    fluxSum G Lg.carrier.wilsonPlaq β (boxHalf4D L) (centerTwist G) ≤ Real.exp (1 / 80) - 1 := by
  let _ : Fintype (Subgroup.center G) := Lg.hCenter_finite.fintype
  exact centerFlux_le_of_cold G Lg.carrier.rep hβ L hcold

/-- SU(3) has 27 twists by its centre. -/
theorem natCard_centerTwists_su3 : Nat.card (CenterTwists SU3Group) = 27 := by
  have : Finite (Subgroup.center SU3Group) :=
    (sun_center_finite (N := 3) (by decide)).to_subtype
  rw [natCard_centerTwists, sun_center_card (N := 3) (by decide)]
  norm_num

/-- **SU(3): the flux of the 27 twists by the centre is under the swap defect**, at every
coupling `β ≥ 0` and every side. -/
theorem su3_log_one_add_centerFlux_le_swapDefect4D {β : ℝ} (hβ : 0 ≤ β) (L : ℕ) [NeZero L] :
    letI : Fintype (Subgroup.center SU3Group) :=
      su3IsCompactConnectedSimpleLieGroup.hCenter_finite.fintype
    Real.log (1 + fluxSum SU3Group su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
        (boxHalf4D L) (centerTwist SU3Group)) ≤
      swapDefect4D SU3Group su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β L :=
  log_one_add_centerFlux_le_swapDefect4D_of_simpleLieGroup SU3Group
    su3IsCompactConnectedSimpleLieGroup hβ L

/-- **SU(3): in a cold box the flux sum of the 27 twists is at most `exp (1/80) - 1`.** -/
theorem su3_centerFlux_le_of_cold {β : ℝ} (hβ : 0 ≤ β) (L : ℕ) [NeZero L]
    (hcold : swapDefect4D SU3Group su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β L ≤
      1 / 80) :
    letI : Fintype (Subgroup.center SU3Group) :=
      su3IsCompactConnectedSimpleLieGroup.hCenter_finite.fintype
    fluxSum SU3Group su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (boxHalf4D L)
      (centerTwist SU3Group) ≤ Real.exp (1 / 80) - 1 :=
  centerFlux_le_of_cold_of_simpleLieGroup SU3Group su3IsCompactConnectedSimpleLieGroup hβ L hcold

end

end Aperanton.FluxUnderTheDefectForTheWholeCentreOfEverySimpleLieGroup4D
