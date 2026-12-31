import Aperanton.ElectricLatticeChainFormEverySliceRates4D

/-! Known answers of `ElectricLatticeChainFormEverySliceRates4D` (the pair-tensor page, section 33):
the degenerate instances staked there, and the rows at their statements. -/

open Aperanton.AmosBoundsAllOrdersAndOneLinkRate4D
open Aperanton.ElectricLatticeChainFormEverySliceRates4D

/-- The trivial representation: the number of the level is one. -/
example (β : ℝ) : linkLevel 0 β = 1 := by
  simp [linkLevel, linkEnergy_zero]

/-- The trivial representation: the rate is zero. -/
example (β : ℝ) : linkRate 0 β = 0 := by
  unfold linkRate
  simp

/-- The empty family: its number is one and its level is zero. -/
example (β : ℝ) : sliceLevel (fun _ : Fin 0 ↦ 0) β = 1 := by
  simp [sliceLevel]

example (β : ℝ) : sliceEnergy (fun _ : Fin 0 ↦ 0) β = 0 := by
  simp [sliceEnergy]

/-- One link: the family's number is the link's. -/
example (N : ℕ) (β : ℝ) : sliceLevel (fun _ : Fin 1 ↦ N) β = linkLevel N β := by
  simp [sliceLevel]

/-- The constant at the coupling zero is one half. -/
example : kappaB 0 = 1 / 2 := by
  unfold kappaB
  norm_num

/-- EL1 at its statement. -/
example (N : ℕ) {β : ℝ} (hβ : 0 < β) :
    deriv (linkLevel N) β ≤ kappaB β * (1 - linkLevel N β) := deriv_linkLevel_le N hβ

/-- EL2 at its statement, on a family of three links. -/
example (n : Fin 3 → ℕ) {β : ℝ} (hβ : 0 < β) :
    -(deriv (sliceEnergy n) β) ≤ kappaA β * sliceEnergy n β := neg_deriv_sliceEnergy_le n hβ

/-- EL3 at its statement, on a family of any finite size: the constant does not see the family. -/
example {ι : Type} [Fintype ι] (n : ι → ℕ) {β : ℝ} (hβ : 0 < β) :
    deriv (sliceLevel n) β ≤ kappaB β * (1 - sliceLevel n β) := deriv_sliceLevel_le n hβ

