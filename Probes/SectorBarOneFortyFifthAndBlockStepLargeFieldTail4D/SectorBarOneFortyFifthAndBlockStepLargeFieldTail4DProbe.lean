import Aperanton.SectorBarOneFortyFifthAndBlockStepLargeFieldTail4D

/-!
# Probe of `SectorBarOneFortyFifthAndBlockStepLargeFieldTail4D` (written 2026-12-01)

Known answers and consumers of the rows `S2` to `S5`:

* the numbers of the library's one-side flux hypothesis (`1/160`, `1/325`) are under the bar;
* numbers that the bars `1/80` and `1/70` do not take (`1/90 + 2/200 = 19/900`) are under it;
* `(UNB)` stated with the library's `UnboundedCold`;
* the large-field bound at `θ = β` on the lattice of side `4`, for the blocked weight over the
  coarse lattice of side `2` and for Wilson's measure alone.

Nothing here proves a cold box at any coupling.
-/

set_option autoImplicit false

namespace Aperanton.Probes.SectorBarOneFortyFifthAndBlockStepLargeFieldTail4D

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CentreFluxSwapSplit4D Aperanton.CentreFluxSU2Sectors4D
open Aperanton.ColdBoxCompanionSpecs4D
open Aperanton.UnboundedCold (UnboundedCold)
open Aperanton.NeutralColdFluxEquivUnboundedColdAndWindowForwardStep4D
open Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.NonlinearL3KLineLinkHaarBlockStep4D
open Aperanton.SectorBarOneFortyFifthAndBlockStepLargeFieldTail4D

/-- Known answer: the numbers of the library's one-side form are under the bar `1/45`
(`1/160 + 2/325 = 129/10400`). -/
theorem sbt_probe_pointHyp_numbers {β : ℝ} (hβ : 0 ≤ β) (L : ℕ) [NeZero L]
    (hn : su2NeutralDefect β L ≤ 1 / 160)
    (hf0 : 0 ≤ su2FluxHalf β L) (hf : su2FluxHalf β L ≤ 1 / 325) :
    swapDefect4D SU2Group (charPlaq SU2Group su2FundRep) β (16 * L) ≤ 1 / 80 := by
  have hlog : Real.log (1 + su2FluxHalf β L) ≤ su2FluxHalf β L := by
    have h1 := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + su2FluxHalf β L)
    linarith
  exact su2_cold_sixteen_of_neutralFlux_le_one_fortyfifth hβ L (by linarith)

/-- Known answer above the older bars: `1/90 + 2/200 = 19/900` is above `1/80` and `1/70` and
under `1/45`. A bar of `1/70` in the module would refuse this statement. -/
theorem sbt_probe_above_the_older_bars {β : ℝ} (hβ : 0 ≤ β) (L : ℕ) [NeZero L]
    (hn : su2NeutralDefect β L ≤ 1 / 90)
    (hf0 : 0 ≤ su2FluxHalf β L) (hf : su2FluxHalf β L ≤ 1 / 200) :
    swapDefect4D SU2Group (charPlaq SU2Group su2FundRep) β (16 * L) ≤ 1 / 80 := by
  have hlog : Real.log (1 + su2FluxHalf β L) ≤ su2FluxHalf β L := by
    have h1 := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + su2FluxHalf β L)
    linarith
  exact su2_cold_sixteen_of_neutralFlux_le_one_fortyfifth hβ L (by linarith)

/-- `(UNB)`, stated with the library's definition, from the sector form at the bar `1/45`. -/
theorem sbt_probe_unb
    (hhot : ∀ B : ℝ, ∃ (β : ℝ) (L : ℕ) (hL : NeZero L),
      B ≤ β ∧ 0 ≤ β ∧
      (letI := hL
       su2NeutralDefect β L + 2 * Real.log (1 + su2FluxHalf β L) ≤ 1 / 45)) :
    UnboundedCold (swapDefect4D SU2Group (charPlaq SU2Group su2FundRep)) :=
  (su2_unboundedCold_of_neutralFlux_le_one_fortyfifth hhot).2

/-- The large-field bound of the blocked weight at `θ = β`: fine lattice of side `4`, coarse
lattice of side `2`, every `β > 0`. -/
theorem sbt_probe_tail_side_four {β : ℝ} (hβ : 0 < β) (a ε : ℝ) :
    (∫ V' : Link4D (fun _ : Fin 4 ↦ 2) → SU2Group,
        klineLargeFieldEffBoltzmann4D SU2Group su2FundRep (N := fun _ : Fin 4 ↦ 4) β a ε V'
          ∂(linkHaar4D SU2Group (fun _ : Fin 4 ↦ 2))) /
        wilsonPartition4D SU2Group (charPlaq SU2Group su2FundRep) β (fun _ : Fin 4 ↦ 4) ≤
      (Fintype.card (Plaquette4D (fun _ : Fin 4 ↦ 4)) : ℝ) * Real.exp 50 *
        Real.exp (-(β * ε)) :=
  su2_klineLargeField_coarseAverage_le_exp50 (fun _ ↦ ⟨2, rfl, le_rfl⟩) hβ hβ.le le_rfl a ε

/-- The same on Wilson's measure alone: the probability that some plaquette of the lattice of
side `4` has `2 − Re Tr U_p > ε`. -/
theorem sbt_probe_prob_side_four {β : ℝ} (hβ : 0 < β) (ε : ℝ) :
    wilsonProb4D SU2Group (charPlaq SU2Group su2FundRep) β (fun _ : Fin 4 ↦ 4)
        (klineSmallFieldEvent4D SU2Group su2FundRep (N := fun _ : Fin 4 ↦ 4) ε)ᶜ ≤
      (Fintype.card (Plaquette4D (fun _ : Fin 4 ↦ 4)) : ℝ) * Real.exp 50 *
        Real.exp (-(β * ε)) :=
  su2_wilsonProb4D_someLargePlaquette_le_exp50 (fun _ ↦ ⟨2, rfl, le_rfl⟩) hβ hβ.le le_rfl ε

end Aperanton.Probes.SectorBarOneFortyFifthAndBlockStepLargeFieldTail4D
