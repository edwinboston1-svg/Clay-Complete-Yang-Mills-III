/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.NumberOfTheExponentOfTheSpinOneHalfTraceOnTheSliceOfSideFourAtTheWindowOfTheFirstRung4D
import Aperanton.EveryClosedTrailOfFourStepsOnTheTorusOfSideFourIsASquareOrALine4D

/-!
# The spin one half part of the trace of one step on the slice of side four, at the window of
the first rung, is at most a number

Namespace `Aperanton.SpinOneHalfTraceNumberOnTheSliceOfSideFour4D`.

For SU(2) with Wilson's weight at `0.32956 ≤ β ≤ 0.32957`, on the slice `fun _ ↦ 2 * 2`:

    ∫ halfLayer (spinLevel 1 β) V · spatW V dV   ≤   1.32257 · ∫ spatW V dV,

with no hypothesis beyond the window (`halfLayer_side_four_window_le`). The statement with
hypotheses is `halfLayer_side_four_le_of_family` of the module of the number; here its
hypotheses are met by the family of the cycles of four and six steps:

* the ceiling `1.0747` of every closed trail of four steps (`su2_closed_trail_four_sq_le`);
* the 2560 cycles of six steps cover the length six (`mem_orbit_six`), two of them with one set
  of links are one walk (`walkD_eq_of_linkSet_eq`), and every list of a member has the ceiling
  `1 + 3 (0.2035) ^ k` with `k` the number of its free links (`su2_orbit_member_sq_le`);
* `ceilSix`, the ceiling as a function of the walk, and `sum_ceilSix_le`: the sum of the 2560
  ceilings is at most `2715.52`.
-/

set_option autoImplicit false

open MeasureTheory

namespace Aperanton.SpinOneHalfTraceNumberOnTheSliceOfSideFour4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.SpinOneHalfPartOfTheTraceOfOneStepOnTheSlice4D
open Aperanton.ClosedWalksOnTheTorus4D
open Aperanton.ClosedTrailsOnTheSlice4D
open Aperanton.RootedClosedTrailsAndTheExponentOfTheTrace4D
open Aperanton.NumberOfTheExponentOnTheSliceOfSideFour4D
open Aperanton.CharactersOfClosedWalksAreEigenfunctionsOfTheLayerOfSU2OnTheSlice4D (Chained)
open Aperanton.BondMoveDecimation4D (Plane4 spatW)
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.SpinsOfSU2OnTheLattice4D (spinLevel)
open Aperanton.CyclesFourSixOnTheTorus4D
open Aperanton.ClosedTrailsOfFourSteps4D

noncomputable section

/-- An even number of sites on a side is not zero. -/
local instance instNeZeroTwoMulSTN (L : ℕ) [NeZero L] : NeZero (2 * L) :=
  ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

local notation "χ" => charPlaq SU2Group su2FundRep
local notation "M4" => (fun _ : Fin 3 ↦ 2 * 2)

/-! ## Section 1. The ceiling of a cycle of six steps as a function of its walk -/

/-- Two members of the family with one walk are one member. -/
theorem eq_of_walkD_eq {d d' : Desc} (hd : d ∈ descs) (hd' : d' ∈ descs)
    (h : walkD d = walkD d') : d = d' :=
  List.inj_on_of_nodup_map fam_nodup hd hd' h

theorem nodup_map_walkD_descsH : (descsH.map walkD).Nodup :=
  descsH_nodup.map_on fun _ hx _ hy h ↦
    eq_of_walkD_eq (mem_descs_of_mem_descsH hx) (mem_descs_of_mem_descsH hy) h

open Classical in
/-- The ceiling of a walk of the family of the cycles of six steps: `1 + 3 (0.2035) ^ k` with
`k` the number of the free links of its descriptor; zero for a walk that is not of the
family. -/
def ceilSix (s : List (Step M4)) : ℝ :=
  if h : ∃ d ∈ descsH, walkD d = s then
    1 + 3 * (2035 / 10000) ^ (Classical.choose h).fr.length
  else 0

theorem ceilSix_walkD {d : Desc} (hd : d ∈ descsH) :
    ceilSix (walkD d) = 1 + 3 * (2035 / 10000) ^ d.fr.length := by
  have h : ∃ d' ∈ descsH, walkD d' = walkD d := ⟨d, hd, rfl⟩
  have hc := Classical.choose_spec h
  have e : Classical.choose h = d :=
    eq_of_walkD_eq (mem_descs_of_mem_descsH hc.1) (mem_descs_of_mem_descsH hd) hc.2
  unfold ceilSix
  simp only [h, ↓reduceDIte]
  rw [e]

/-- **The sum of the ceilings of the 2560 cycles of six steps** is at most `2715.52`. -/
theorem sum_ceilSix_le : ∑ s ∈ (descsH.map walkD).toFinset, ceilSix s ≤ 271552 / 100 := by
  have e : descsH.map (ceilSix ∘ walkD) =
      descsH.map fun d ↦ 1 + 3 * (2035 / 10000 : ℝ) ^ d.fr.length :=
    List.map_congr_left fun d hd ↦ ceilSix_walkD hd
  have h2 : (descsH.map fun d ↦ 1 + 3 * (2035 / 10000 : ℝ) ^ d.fr.length).sum =
      1152 * (1 + 3 * (2035 / 10000 : ℝ) ^ 2) + 256 * (1 + 3 * (2035 / 10000 : ℝ) ^ 3) +
        1152 * (1 + 3 * (2035 / 10000 : ℝ) ^ 4) :=
    sum_descsH_by_free fun k ↦ 1 + 3 * (2035 / 10000 : ℝ) ^ k
  rw [List.sum_toFinset _ nodup_map_walkD_descsH, List.map_map, e, h2]
  norm_num

/-! ## Section 2. The statement -/

/-- **The spin one half part of the trace of one step on the slice of side four, at the
window of the first rung.** -/
theorem halfLayer_side_four_window_le {β : ℝ} (hβ1 : 32956 / 100000 ≤ β)
    (hβ2 : β ≤ 32957 / 100000) :
    ∫ V, halfLayer (spinLevel 1 β) V * spatW SU2Group (wilsonP χ β) V
        ∂(sliceHaar3D SU2Group M4) ≤
      132257 / 100000 * ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) := by
  have h4 : ∀ p : List (Step M4), IsClosedTrail p → p.length = 4 →
      MomentCeiling (wilsonP χ β) p (10747 / 10000) := by
    intro p hp hlen
    obtain ⟨⟨a, ha⟩, hnd, -⟩ := hp
    unfold MomentCeiling
    intro Ψ hΨc hΨ0 hΨf
    exact su2_closed_trail_four_sq_le hβ1 hβ2 hlen ha hnd hΨc hΨ0 hΨf
  have hcov : ∀ x : List (Step M4), x.length = 6 → ClosedNB x →
      ∃ s ∈ (descsH.map walkD).toFinset, x ∈ orbit s := by
    intro x hlen hnb
    obtain ⟨d, hd, ho⟩ := mem_orbit_six hlen hnb
    exact ⟨walkD d, List.mem_toFinset.mpr (List.mem_map_of_mem hd), ho⟩
  have hSd : ∀ s ∈ (descsH.map walkD).toFinset, ∀ s' ∈ (descsH.map walkD).toFinset,
      linkSet s = linkSet s' → s = s' := by
    intro s hs s' hs' h
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs)
    obtain ⟨d', hd', rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs')
    exact walkD_eq_of_linkSet_eq (mem_descs_of_mem_descsH hd) (mem_descs_of_mem_descsH hd') h
  have hc0 : ∀ s ∈ (descsH.map walkD).toFinset, 0 ≤ ceilSix s := by
    intro s hs
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs)
    rw [ceilSix_walkD hd]
    positivity
  have hc : ∀ s ∈ (descsH.map walkD).toFinset, ∀ x ∈ orbit s,
      MomentCeiling (wilsonP χ β) x (ceilSix s) := by
    intro s hs x hx
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs)
    rw [ceilSix_walkD hd]
    unfold MomentCeiling
    intro Ψ hΨc hΨ0 hΨf
    exact su2_orbit_member_sq_le hβ1 hβ2 (mem_descs_of_mem_descsH hd) hx hΨc hΨ0 hΨf
  exact halfLayer_side_four_le_of_family hβ1 hβ2 h4 _ ceilSix hcov hSd hc0 hc sum_ceilSix_le

end

end Aperanton.SpinOneHalfTraceNumberOnTheSliceOfSideFour4D
