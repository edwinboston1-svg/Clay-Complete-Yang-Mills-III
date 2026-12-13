/-
  Aperanton.FluxUnderTheDefectFromTwoSectorFactsForAnyTwistGroup4D
  The flux is under the defect for any finite commutative group of twists and any plaquette
  function, from two facts on the sectors: a sector of the half box is not negative, and a sector
  of the full box is at most the square of the sector of the half box.
-/
import Aperanton.CentreFluxSectorTrace4D

set_option linter.style.header false

/-!
# The flux under the defect from two sector facts

`CentreFluxSectorTrace4D` proves `log (1 + fluxSum) ≤ swapDefect4D` for twists that the carrier
sends to the signs `±1`. The library's `sector` and `fluxSum` are defined for every finite
commutative group `A` of twists and every character `ψ : AddChar A ℂ`, through the real part of
`ψ`; `sum_sector`, `sector_zero_pos` and `abs_sector_le_sector_zero` hold for every family of
twists. The signs enter that proof at two places only.

* `wilsonPartition4D_boxFull_le_of_sector_facts`: if every sector of the full box is at most the
  square of the sector of the half box, and every sector of the half box is not negative, then
  `Z_full ≤ Z₀_half · Z_half`.
* `log_one_add_fluxSum_le_swapDefect4D_of_sector_facts`: under the same two facts,
  `log (1 + fluxSum) ≤ swapDefect4D` at every `β ≥ 0` and every side, for every continuous
  plaquette function and every finite commutative group of twists with `τ 0 = 1`.
* `fluxSum_le_of_cold_of_sector_facts`: in a cold box the flux sum is then at most
  `exp (1/80) − 1`.

For a centre of odd order (`SU(3)`) the characters are complex; the theorem asks the two facts for
that family of twists and nothing else.
-/

namespace Aperanton.FluxUnderTheDefectFromTwoSectorFactsForAnyTwistGroup4D

open Filter Topology MeasureTheory Matrix
open Aperanton.LatticeGaugeModel4D Aperanton.ContinuumRungBridge4D
open Aperanton.WilsonTimeSymmetries4D Aperanton.SliceInsertionTrace4D
open Aperanton.CentreFluxSwapSplit4D Aperanton.CentreFluxBounds4D
open Aperanton.CentreFluxSectorTrace4D

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {A : Type*} [AddCommGroup A] [Fintype A]

/-- **The full box under the trivial sector of the half box.** -/
theorem wilsonPartition4D_boxFull_le_of_sector_facts {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (L : ℕ) [NeZero L] {τ : A → Fin 4 → G} (hτ0 : τ 0 = 1)
    (hsq : ∀ ψ : AddChar A ℂ, sector G s β (boxFull4D L) τ ψ ≤
      (sector G s β (boxHalf4D L) τ ψ) ^ 2)
    (hnn : ∀ ψ : AddChar A ℂ, 0 ≤ sector G s β (boxHalf4D L) τ ψ) :
    wilsonPartition4D G s β (boxFull4D L) ≤
      sector G s β (boxHalf4D L) τ 0 * wilsonPartition4D G s β (boxHalf4D L) := by
  rw [← sum_sector G s β (boxFull4D L) τ hτ0, ← sum_sector G s β (boxHalf4D L) τ hτ0,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun ψ _ ↦ ?_
  have h3 := (abs_le.mp (abs_sector_le_sector_zero G hs β (boxHalf4D L) τ ψ)).2
  calc sector G s β (boxFull4D L) τ ψ
      ≤ (sector G s β (boxHalf4D L) τ ψ) ^ 2 := hsq ψ
    _ = sector G s β (boxHalf4D L) τ ψ * sector G s β (boxHalf4D L) τ ψ := sq _
    _ ≤ sector G s β (boxHalf4D L) τ 0 * sector G s β (boxHalf4D L) τ ψ :=
        mul_le_mul_of_nonneg_right h3 (hnn ψ)

/-- **The flux is under the defect, for any finite commutative group of twists.** -/
theorem log_one_add_fluxSum_le_swapDefect4D_of_sector_facts {s : G → ℝ} (hs : Continuous s)
    {β : ℝ} (hβ : 0 ≤ β) (L : ℕ) [NeZero L] {τ : A → Fin 4 → G} (hτ0 : τ 0 = 1)
    (hsq : ∀ ψ : AddChar A ℂ, sector G s β (boxFull4D L) τ ψ ≤
      (sector G s β (boxHalf4D L) τ ψ) ^ 2)
    (hnn : ∀ ψ : AddChar A ℂ, 0 ≤ sector G s β (boxHalf4D L) τ ψ) :
    Real.log (1 + fluxSum G s β (boxHalf4D L) τ) ≤ swapDefect4D G s β L := by
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hdef : swapDefect4D G s β L =
      2 * Real.log (wilsonPartition4D G s β (boxHalf4D L)) -
        Real.log (wilsonPartition4D G s β (boxFull4D L)) :=
    swapDefect4D_of_nonneg G s hβ hL
  have hZh := wilsonPartition4D_eq_sector_mul G hs β (boxHalf4D L) τ hτ0
  have hs0 := sector_zero_pos G hs β (boxHalf4D L) τ
  have hF := one_add_fluxSum_pos G hs β (boxHalf4D L) τ hτ0
  have hZf_pos := wilsonPartition4D_pos G hs β (boxFull4D L)
  have hZh_pos := wilsonPartition4D_pos G hs β (boxHalf4D L)
  have hZf_le := wilsonPartition4D_boxFull_le_of_sector_facts G hs β L hτ0 hsq hnn
  have hlogf : Real.log (wilsonPartition4D G s β (boxFull4D L)) ≤
      Real.log (sector G s β (boxHalf4D L) τ 0) +
        Real.log (wilsonPartition4D G s β (boxHalf4D L)) := by
    rw [← Real.log_mul hs0.ne' hZh_pos.ne']
    exact Real.log_le_log hZf_pos hZf_le
  have hlogh : Real.log (wilsonPartition4D G s β (boxHalf4D L)) =
      Real.log (sector G s β (boxHalf4D L) τ 0) +
        Real.log (1 + fluxSum G s β (boxHalf4D L) τ) := by
    conv_lhs => rw [hZh]
    exact Real.log_mul hs0.ne' hF.ne'
  rw [hdef]
  linarith

/-- **The flux sum of a cold box.** -/
theorem fluxSum_le_of_cold_of_sector_facts {s : G → ℝ} (hs : Continuous s)
    {β : ℝ} (hβ : 0 ≤ β) (L : ℕ) [NeZero L] {τ : A → Fin 4 → G} (hτ0 : τ 0 = 1)
    (hsq : ∀ ψ : AddChar A ℂ, sector G s β (boxFull4D L) τ ψ ≤
      (sector G s β (boxHalf4D L) τ ψ) ^ 2)
    (hnn : ∀ ψ : AddChar A ℂ, 0 ≤ sector G s β (boxHalf4D L) τ ψ)
    (hcold : swapDefect4D G s β L ≤ 1 / 80) :
    fluxSum G s β (boxHalf4D L) τ ≤ Real.exp (1 / 80) - 1 := by
  have h := log_one_add_fluxSum_le_swapDefect4D_of_sector_facts G hs hβ L hτ0 hsq hnn
  have hF := one_add_fluxSum_pos G hs β (boxHalf4D L) τ hτ0
  have h2 := (Real.log_le_iff_le_exp hF).mp (le_trans h hcold)
  linarith

end Aperanton.FluxUnderTheDefectFromTwoSectorFactsForAnyTwistGroup4D
