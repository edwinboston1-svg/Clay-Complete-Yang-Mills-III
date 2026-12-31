/-
Probe of the module SectorTimeExchangeAndNeutralSlabAntitone4D
(the Clay-synthesis page, section 9AG). 2026-11-29.
Rows at SU(2) with the kernel's twists, on the kernel's own sectors and its neutral defect. Each row
is at one coupling and over one slice: no row compares two slices, and no row gives a cold box.
-/
import Aperanton.SectorTimeExchangeAndNeutralSlabAntitone4D

set_option autoImplicit false

namespace Aperanton.SectorTimeExchangeAndNeutralSlabAntitone4DProbe

open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CentreFluxSwapSplit4D Aperanton.CentreFluxBounds4D
open Aperanton.CentreFluxSectorTrace4D Aperanton.CentreFluxSlab4D
open Aperanton.CentreFluxSU2Sectors4D
open Aperanton.SectorTimeExchangeAndNeutralSlabAntitone4D

/-- P1: STX3 at SU(2), every character: the exchange law of a sector in the time. -/
theorem p1_su2_sector_exchange {β : ℝ} (hβ : 0 ≤ β) (L : ℕ) [NeZero L] (p r : ℕ)
    [NeZero (L + p)] [NeZero (L + r)] [NeZero (L + p + r)]
    (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] (ψ : AddChar SU2Twists ℂ) :
    sector SU2Group (charPlaq SU2Group su2FundRep) β (cons4 (L + p) Ms) su2Twist ψ *
        sector SU2Group (charPlaq SU2Group su2FundRep) β (cons4 (L + r) Ms) su2Twist ψ ≤
      sector SU2Group (charPlaq SU2Group su2FundRep) β (cons4 L Ms) su2Twist ψ *
        sector SU2Group (charPlaq SU2Group su2FundRep) β (cons4 (L + p + r) Ms) su2Twist ψ :=
  sector_exchange SU2Group su2FundRep hβ L p r rfl rfl rfl Ms
    (fun a _ ↦ su2Twist_mem_center a _) su2Twist_ρ su2Eta_pm su2Eta_add ψ

/-- P2: STX4 at SU(2), any slice: the neutral defect of a slab at every later time. -/
theorem p2_su2_slab_antitone {β : ℝ} (hβ : 0 ≤ β) (L L' : ℕ) [NeZero L] [NeZero L']
    (hLL' : L ≤ L') (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] :
    slabNeutralDefect SU2Group su2FundRep β L' Ms su2Twist ≤
      slabNeutralDefect SU2Group su2FundRep β L Ms su2Twist :=
  slabNeutralDefect_antitone SU2Group su2FundRep hβ L L' hLL' Ms
    (fun a _ ↦ su2Twist_mem_center a _) su2Twist_ρ su2Eta_pm su2Eta_add

/-- P3: the doubled time, the form of the kernel's D38 for the neutral sector, with no bar. -/
theorem p3_su2_slab_double {β : ℝ} (hβ : 0 ≤ β) (L : ℕ) [NeZero L] [NeZero (2 * L)]
    (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] :
    slabNeutralDefect SU2Group su2FundRep β (2 * L) Ms su2Twist ≤
      slabNeutralDefect SU2Group su2FundRep β L Ms su2Twist :=
  slabNeutralDefect_antitone SU2Group su2FundRep hβ L (2 * L) (Nat.le_mul_of_pos_left L two_pos) Ms
    (fun a _ ↦ su2Twist_mem_center a _) su2Twist_ρ su2Eta_pm su2Eta_add

/-- P4: STX5 with the kernel's lower bound: over the slice of the box `L`, the neutral defect of
the slab at a later time lies between `0` and the neutral defect of the box. -/
theorem p4_su2_between {β : ℝ} (hβ : 0 ≤ β) (L L' : ℕ) [NeZero L] [NeZero L'] (hLL' : L ≤ L') :
    letI : ∀ a : Fin 3, NeZero ((fun _ : Fin 3 ↦ 2 * L) a) :=
      fun _ ↦ ⟨mul_ne_zero two_ne_zero (NeZero.ne L)⟩
    0 ≤ slabNeutralDefect SU2Group su2FundRep β L' (fun _ ↦ 2 * L) su2Twist ∧
      slabNeutralDefect SU2Group su2FundRep β L' (fun _ ↦ 2 * L) su2Twist ≤
        su2NeutralDefect β L := by
  have iM : ∀ a : Fin 3, NeZero ((fun _ : Fin 3 ↦ 2 * L) a) :=
    fun _ ↦ ⟨mul_ne_zero two_ne_zero (NeZero.ne L)⟩
  exact ⟨slabNeutralDefect_nonneg SU2Group su2FundRep hβ L' (fun _ ↦ 2 * L)
      (fun a _ ↦ su2Twist_mem_center a _) su2Twist_ρ su2Eta_pm su2Eta_add,
    su2_slabNeutralDefect_le hβ L L' hLL'⟩

end Aperanton.SectorTimeExchangeAndNeutralSlabAntitone4DProbe
