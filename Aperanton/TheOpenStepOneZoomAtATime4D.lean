/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ChainsOfTheHierarchyByFactorsAndTheBridgeOfOneMoveFromItsShift4D
import Aperanton.EachZoomOfTheBoxStandsAlone4D
import Aperanton.EndOfTheHierarchyOfEveryCompactConnectedGroupIsTheConstantWeight4D

/-!
# The open step, one zoom at a time
(`Aperanton.TheOpenStepOneZoomAtATime4D`)

`EachZoomOfTheBoxStandsAlone4D` shows, for any row of weights of positive type, that each step may
lose anything under a tenth by itself. This module puts the levels of the hierarchy into the row:
`levelDefect s β k N`, what the box of side `N` keeps at the level `k`, from the setting `β`. The
end of the row is that of `EndOfTheHierarchyOfEveryCompactConnectedGroupIsTheConstantWeight4D`:
after enough zooms every box is cold.

## What it proves

* `levelDefect_double_le`: the doubling law holds at every level of the hierarchy.
* `levels_end_cold`, `wilson_levels_end_cold`: the levels end cold, for a compact connected group
  with a faithful representation, and for every compact simple group with any carrier.
* `LevelLosesLessThanATenth`: what one zoom may lose. In boxes as large as we like, the box of twice
  the side keeps at the level `k` at most a fixed multiple of what the box keeps at the level
  `k + 1`, and a number under `21/200` besides.
* `cold_levels_iff_each_zoom`, `wilson_cold_levels_iff_each_zoom`: all levels have cold boxes if and
  only if each zoom loses less than a tenth.
* `exists_count_coldCoupling_of_each_zoom`: at one setting only finitely many zooms are asked.
* `unboundedCold_of_each_zoom`: the premise `UnboundedCold` for every compact simple group, if at
  settings beyond every bound each zoom loses less than a tenth by itself.
* Three ways to bound what one zoom loses, each with a number of its own and in boxes of its own:
  `levelLoses_of_curvature` (the curvature along the move is at least `-w`, for a `w < 21/100`),
  `levelLoses_of_relative_curvature` (at least `-w²` times the comparison, for any `w` under a
  quarter turn), `levelLoses_of_shift` (the shift is at least `-κ` times the comparison, for any
  `κ` whatever). `ColdChainAt` and `ColdFactorChainAt` ask for one sum or one product over the whole
  chain; here nothing is added up and nothing is multiplied.
* `cold_box_of_factors_at_most_eight`: with every box named, each zoom may multiply by eight.
* `one_zoom_undoes_the_cold`: the control. Where no box is cold, as for light at a high setting, one
  single zoom undoes the cold, and it does not lose less than a tenth.

## What it does not prove

No bound of the curvature or of the shift is proved here. That each zoom of colour loses less than a
tenth is the open step, and `UnboundedCold` stays open with it.

The module was entered before its probe and its forged claim were run; the list of the roots that
owe them is `hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology

namespace Aperanton.EachZoom4D

open Aperanton.LatticeGaugeModel4D
open Aperanton.ClayYangMillsDefs (IsCompactConnectedSimpleLieGroup)
open Aperanton.BondMoveDecimation4D (hconv continuous_hconv)
open Aperanton.SimpleLieMatrixReduction4D (carrierRange carrierOnto carrierRangeRep matrixPlaq
  continuous_carrierOnto continuous_matrixPlaq probHaar_map_carrierOnto)
open Aperanton.UnboundedCold (UnboundedCold)
open Aperanton.ColdGainOneTargetWeakCoupling4D (ColdCoupling)
open Aperanton.FineSquaresOfTheCoarsePlanesUnderTheBlockFieldAndTheCoarseWeightTheyCarry4D
  (convLog conv4)
open Aperanton.QuarterOfTheSlopeOnTheSquaresOfTheCoarsePlanesAndTheMoveOfTheSettingOntoThem4D
  (moveDefect moveShift moveCurv swapDefect4D_le_convLog_of_le_moveCurv)
open Aperanton.ColdBoxesAtUnboundedCouplingsFromTheHierarchyWithAFreeNumberOfZooms4D
  (levelSet levelSet_zero levelSet_succ levelSet_nonneg levelFun levelFun_zero levelFun_succ
    continuous_levelFun levelFun_conj levelDefect levelDefect_zero levelDefect_two_mul_le)
open Aperanton.ChainsOfTheHierarchyByFactorsAndTheBridgeOfOneMoveFromItsShift4D
  (levelDefect_two_mul_le_exp_mul)
open Aperanton.EndOfTheHierarchyOfACompactConnectedGroup4D
  (zoomLog continuous_zoomLog convLog_four_mul exists_forall_zoomLog_cold)

noncomputable section

/-! ## The levels of the hierarchy are a row of weights that are reached -/

section Levels

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- from the first zoom on, the level of the one module is the zoom of the other -/
lemma levelFun_succ_eq_zoomLog (s : G → ℝ) (β : ℝ) :
    ∀ k, levelFun s β (k + 1) = zoomLog (fun u ↦ β * s u) (k + 1)
  | 0 => by
    rw [levelFun_succ, levelFun_zero, levelSet_zero]
    exact convLog_four_mul s β
  | k + 1 => by
    rw [levelFun_succ, levelFun_succ_eq_zoomLog s β k, levelSet_succ, mul_one]
    rfl

/-- what a box keeps at the level `k`, with the setting written into the energy -/
lemma levelDefect_eq (s : G → ℝ) {β : ℝ} (hβ : 0 ≤ β) (k N : ℕ) :
    levelDefect s β k N = swapDefect4D G (zoomLog (fun u ↦ β * s u) k) 1 N := by
  cases k with
  | zero => rw [levelDefect_zero]; exact (defect_setting s hβ N).symm
  | succ k => unfold levelDefect; rw [levelSet_succ, levelFun_succ_eq_zoomLog]

omit [T2Space G] in
/-- **EVERY LEVEL OF THE HIERARCHY IS REACHED**, if the first is. -/
theorem reached_zoomLog {V : G → ℝ} (h : Reached fun u ↦ Real.exp (V u)) :
    ∀ k, Reached fun u ↦ Real.exp (zoomLog V k u)
  | 0 => h
  | k + 1 => by
    have h1 := (reached_zoomLog h k).zoom
    refine (funext fun u ↦ ?_ : _ = fun u ↦ Real.exp (zoomLog V (k + 1) u)) ▸ h1
    simp only [zoomLog, convLog, conv4, zero_mul, add_zero]

/-- **THE DOUBLING LAW AT EVERY LEVEL OF THE HIERARCHY.** -/
theorem levelDefect_double_le {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (k N : ℕ)
    (h : levelDefect (charPlaq G R) β k N < 21 / 200) :
    levelDefect (charPlaq G R) β k (2 * N) ≤ 19 / 2 * levelDefect (charPlaq G R) β k N ^ 2 := by
  rw [levelDefect_eq _ hβ] at h ⊢
  rw [levelDefect_eq _ hβ]
  exact defect_double_le (reached_zoomLog (reached_wilson R hβ) k) N h

/-! ## The levels end cold -/

/-- For a compact connected group with a faithful representation the levels are cold from some place
on. -/
theorem levels_end_cold [ConnectedSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    (hR : Function.Injective R.ρ) {β : ℝ} (hβ : 0 ≤ β) :
    ∃ n, ∀ k ≥ n, Cold (zoomLog (fun u ↦ β * charPlaq G R u) k) := by
  obtain ⟨n, hn⟩ := exists_forall_zoomLog_cold R hR hβ
  exact ⟨n, fun k hk ↦ ⟨1, one_pos, lt_of_le_of_lt (hn k hk β hβ le_rfl 1) (by norm_num)⟩⟩

/-- the zooms of a group and those of its matrices are the same -/
lemma zoomLog_pull (L : IsCompactConnectedSimpleLieGroup G) {V : carrierRange L → ℝ}
    (hV : Continuous V) :
    ∀ k, zoomLog (fun u ↦ V (carrierOnto L u)) k = fun u ↦ zoomLog V k (carrierOnto L u)
  | 0 => rfl
  | k + 1 => by
    have hc := continuous_zoomLog hV k
    have q : Continuous fun x ↦ Real.exp (4 * zoomLog V k x) :=
      Real.continuous_exp.comp (continuous_const.mul hc)
    have q2 := continuous_hconv (carrierRange L) q q
    have p := fun x ↦ hconv_pull (carrierOnto L) (continuous_carrierOnto L)
      (probHaar_map_carrierOnto L) q q x
    funext u
    simp only [zoomLog, zoomLog_pull L hV k, convLog, conv4, zero_mul, add_zero]
    rw [funext p]
    congr 1
    exact hconv_pull (carrierOnto L) (continuous_carrierOnto L) (probHaar_map_carrierOnto L) q2 q2 u

/-- **THE LEVELS END COLD, FOR EVERY COMPACT SIMPLE GROUP**, whether its carrier is faithful or
not. -/
theorem wilson_levels_end_cold (L : IsCompactConnectedSimpleLieGroup G) {β : ℝ} (hβ : 0 ≤ β) :
    ∃ n, ∀ k ≥ n, Cold (zoomLog (fun u ↦ β * L.carrier.wilsonPlaq u) k) := by
  obtain ⟨n, hn⟩ := levels_end_cold (carrierRangeRep L)
    (fun _ _ h ↦ Subtype.ext (Subtype.ext h)) hβ
  have hV : Continuous fun u ↦ β * matrixPlaq L u := continuous_const.mul (continuous_matrixPlaq L)
  refine ⟨n, fun k hk ↦ ?_⟩
  obtain ⟨N, hN, h⟩ := hn k hk
  refine ⟨N, hN, ?_⟩
  have e : zoomLog (fun u ↦ β * L.carrier.wilsonPlaq u) k
      = fun u ↦ zoomLog (fun u ↦ β * matrixPlaq L u) k (carrierOnto L u) := zoomLog_pull L hV k
  rw [e, defect_pull (carrierOnto L) (continuous_carrierOnto L) (probHaar_map_carrierOnto L)
    (continuous_zoomLog hV k)]
  exact h

/-! ## Each zoom alone -/

/-- **WHAT ONE ZOOM MAY LOSE.** In boxes as large as we like, the box of twice the side keeps at the
level `k` at most a fixed multiple of what the box keeps at the level `k + 1`, and a number under
`21/200` besides. The multiple `c` may be as large as one likes; it may not grow with the box. -/
def LevelLosesLessThanATenth (s : G → ℝ) (β : ℝ) (k : ℕ) : Prop :=
  ∃ c ℓ : ℝ, ℓ < 21 / 200 ∧ ∃ᶠ N : ℕ in atTop,
    levelDefect s β k (2 * N) ≤ c * levelDefect s β (k + 1) N + ℓ

lemma levelLoses_iff (s : G → ℝ) {β : ℝ} (hβ : 0 ≤ β) (k : ℕ) :
    LevelLosesLessThanATenth s β k ↔ LosesLessThanATenth (zoomLog (fun u ↦ β * s u) k)
      (zoomLog (fun u ↦ β * s u) (k + 1)) := by
  unfold LevelLosesLessThanATenth LosesLessThanATenth
  simp only [levelDefect_eq s hβ]

/-- a level is cold exactly if one of its boxes is under the bar of the library -/
lemma cold_level_iff {s : G → ℝ} {β : ℝ} (hβ : 0 ≤ β) (hs : Reached fun u ↦ Real.exp (β * s u))
    (k : ℕ) : Cold (zoomLog (fun u ↦ β * s u) k) ↔
      ∃ N : ℕ, 0 < N ∧ levelDefect s β k N ≤ 1 / 80 := by
  simp only [levelDefect_eq s hβ]
  refine ⟨fun h ↦ ?_, fun ⟨N, hN, h⟩ ↦ ⟨N, hN, lt_of_le_of_lt h (by norm_num)⟩⟩
  obtain ⟨N, h1, h2⟩ := (((h.dies (reached_zoomLog hs k)).eventually_le_const
    (show (0 : ℝ) < 1 / 80 by norm_num)).and (eventually_gt_atTop 0)).exists
  exact ⟨N, h2, h1⟩

/-- **ALL LEVELS ARE COLD EXACTLY IF EACH ZOOM LOSES LESS THAN A TENTH**, for a compact connected
group with a faithful representation. -/
theorem cold_levels_iff_each_zoom [ConnectedSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    (hR : Function.Injective R.ρ) {β : ℝ} (hβ : 0 ≤ β) :
    (∀ k, ∃ N : ℕ, 0 < N ∧ levelDefect (charPlaq G R) β k N ≤ 1 / 80) ↔
      ∀ k, LevelLosesLessThanATenth (charPlaq G R) β k := by
  have hs := reached_wilson R hβ
  simp only [← cold_level_iff hβ hs, levelLoses_iff _ hβ]
  exact cold_iff_each_step (reached_zoomLog hs) (levels_end_cold R hR hβ)

/-- **THE SAME FOR EVERY COMPACT SIMPLE GROUP.** -/
theorem wilson_cold_levels_iff_each_zoom (L : IsCompactConnectedSimpleLieGroup G) {β : ℝ}
    (hβ : 0 ≤ β) : (∀ k, ∃ N : ℕ, 0 < N ∧ levelDefect L.carrier.wilsonPlaq β k N ≤ 1 / 80) ↔
      ∀ k, LevelLosesLessThanATenth L.carrier.wilsonPlaq β k := by
  have hs : Reached fun u ↦ Real.exp (β * L.carrier.wilsonPlaq u) := reached_wilson L.carrier.rep hβ
  simp only [← cold_level_iff hβ hs, levelLoses_iff _ hβ]
  exact cold_iff_each_step (reached_zoomLog hs) (wilson_levels_end_cold L hβ)

/-- **AT ONE SETTING ONLY FINITELY MANY ZOOMS ARE ASKED.** For every compact simple group and every
setting `β ≥ 0` there is a count `n`: if each of the first `n` zooms loses less than a tenth by
itself, there is a cold box at `β`. -/
theorem exists_count_coldCoupling_of_each_zoom (L : IsCompactConnectedSimpleLieGroup G) {β : ℝ}
    (hβ : 0 ≤ β) : ∃ n, (∀ k < n, LevelLosesLessThanATenth L.carrier.wilsonPlaq β k) →
      ColdCoupling (swapDefect4D G L.carrier.wilsonPlaq) β := by
  have hs : Reached fun u ↦ Real.exp (β * L.carrier.wilsonPlaq u) := reached_wilson L.carrier.rep hβ
  obtain ⟨n, hn⟩ := wilson_levels_end_cold L hβ
  refine ⟨n, fun h ↦ ?_⟩
  obtain ⟨N, hN, h1⟩ := (cold_level_iff hβ hs 0).mp (cold_of_each_step (reached_zoomLog hs)
    (hn n le_rfl) (fun k hk ↦ (levelLoses_iff _ hβ k).mp (h k hk)) 0 (Nat.zero_le n))
  exact ⟨N, hN, by rwa [levelDefect_zero] at h1⟩

/-- **THE OPEN STEP, ONE ZOOM AT A TIME.** For every compact simple group: if at settings beyond
every bound each zoom loses less than a tenth by itself, in boxes as large as we like, there are
cold boxes at settings beyond every bound. -/
theorem unboundedCold_of_each_zoom (L : IsCompactConnectedSimpleLieGroup G)
    (h : ∀ B : ℝ, ∃ β, B ≤ β ∧ 0 ≤ β ∧ ∀ k, LevelLosesLessThanATenth L.carrier.wilsonPlaq β k) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) := fun B ↦ by
  obtain ⟨β, hB, hβ, hk⟩ := h B
  obtain ⟨n, hn⟩ := exists_count_coldCoupling_of_each_zoom L hβ
  obtain ⟨N, hN, h1⟩ := hn fun k _ ↦ hk k
  exact ⟨β, hB, N, hN, h1⟩

/-! ## Three ways to bound what one zoom loses -/

/-- **FROM THE CURVATURE ALONG THE MOVE.** One `w < 21/100` for this zoom, in boxes as large as we
like. -/
theorem levelLoses_of_curvature {s : G → ℝ} (hs : Continuous s)
    (hsc : ∀ g u : G, s (g * u * g⁻¹) = s u) {β : ℝ} (hβ : 0 ≤ β) (k : ℕ) {w : ℝ}
    (hw : w < 21 / 100)
    (h : ∃ᶠ N : ℕ in atTop, ∃ _ : NeZero N, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      -w ≤ moveCurv G (levelFun s β k) (levelSet β k) N t) : LevelLosesLessThanATenth s β k := by
  refine ⟨1, w / 2, by linarith, h.mono fun N ⟨_, hN⟩ ↦ ?_⟩
  have h1 := swapDefect4D_le_convLog_of_le_moveCurv G (continuous_levelFun hs β k)
    (levelFun_conj hsc β k) (levelSet_nonneg hβ k) N hN
  unfold levelDefect
  rw [levelFun_succ, levelSet_succ, one_mul]
  exact h1

/-- **FROM THE CURVATURE MEASURED AGAINST THE COMPARISON.** Any `w` under a quarter turn, for this
zoom alone. Its square is not added to that of any other zoom. -/
theorem levelLoses_of_relative_curvature {s : G → ℝ} (hs : Continuous s)
    (hsc : ∀ g u : G, s (g * u * g⁻¹) = s u) {β : ℝ} (hβ : 0 ≤ β) (k : ℕ) {w : ℝ} (hw0 : 0 < w)
    (hw2 : w < Real.pi / 2)
    (h : ∃ᶠ N : ℕ in atTop, ∃ _ : NeZero N, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      -(w ^ 2) * moveDefect G (levelFun s β k) (levelSet β k) N t ≤
        moveCurv G (levelFun s β k) (levelSet β k) N t) : LevelLosesLessThanATenth s β k :=
  ⟨(Real.cos w)⁻¹, 0, by norm_num, h.mono fun N ⟨_, hN⟩ ↦ by
    rw [add_zero]; exact levelDefect_two_mul_le hs hsc hβ k N hw0 hw2 hN⟩

/-- **FROM THE SHIFT ALONG THE MOVE.** Any number `κ` whatever, as long as it does not grow with the
box. -/
theorem levelLoses_of_shift {s : G → ℝ} (hs : Continuous s)
    (hsc : ∀ g u : G, s (g * u * g⁻¹) = s u) {β : ℝ} (hβ : 0 ≤ β) (k : ℕ) {κ : ℝ}
    (h : ∃ᶠ N : ℕ in atTop, ∃ _ : NeZero N, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      -κ * moveDefect G (levelFun s β k) (levelSet β k) N t ≤
        moveShift G (levelFun s β k) (levelSet β k) N t) : LevelLosesLessThanATenth s β k :=
  ⟨Real.exp κ, 0, by norm_num, h.mono fun N ⟨_, hN⟩ ↦ by
    rw [add_zero]; exact levelDefect_two_mul_le_exp_mul hs hsc hβ k N hN⟩

/-! ## Every box named, and the control -/

/-- **EACH ZOOM MAY MULTIPLY BY EIGHT.** Let the box of side `N` be at the bar `1/80` at the level
`n`. Let the zoom at each level `k` multiply by at most eight what the one box of side
`2 * (4 ^ m * N)` keeps, where `k + m + 1 = n`. Then the box of side `4 ^ n * N` is at the bar at
the setting `β`. `ColdFactorChainAt` asks that the product of all the factors, times what the last
box keeps, be under the bar. Here the factors are not multiplied with each other. -/
theorem cold_box_of_factors_at_most_eight {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    {N n : ℕ} (hn : levelDefect (charPlaq G R) β n N ≤ 1 / 80)
    (h : ∀ k m, k + m + 1 = n → levelDefect (charPlaq G R) β k (2 * (2 * (4 ^ m * N))) ≤
      8 * levelDefect (charPlaq G R) β (k + 1) (2 * (4 ^ m * N))) :
    swapDefect4D G (charPlaq G R) β (4 ^ n * N) ≤ 1 / 80 := by
  rw [← levelDefect_zero]
  simp only [levelDefect_eq _ hβ] at hn h ⊢
  exact cold_of_each_factor_at_one_box (reached_zoomLog (reached_wilson R hβ)) hn h

/-- **THE CONTROL: ONE ZOOM UNDOES THE COLD.** Let no box be cold at the setting `β`, as for light
at a high setting. The levels end cold all the same. So there is one zoom with every box keeping at
least `21/200` before it, and large boxes keeping as little as we like after it, and this zoom does
not lose less than a tenth. A proof of the open step has to use what light has not: that two turns
of colour need not commute. -/
theorem one_zoom_undoes_the_cold [ConnectedSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    (hR : Function.Injective R.ρ) {β : ℝ} (hβ : 0 ≤ β)
    (h : ¬ ColdCoupling (swapDefect4D G (charPlaq G R)) β) :
    ∃ k, (∀ M : ℕ, 0 < M → 21 / 200 ≤ levelDefect (charPlaq G R) β k M) ∧
      Tendsto (fun M : ℕ ↦ levelDefect (charPlaq G R) β (k + 1) M) atTop (𝓝 0) ∧
      ¬ LevelLosesLessThanATenth (charPlaq G R) β k := by
  have hs := reached_wilson R hβ
  have h0 : ¬ Cold (zoomLog (fun u ↦ β * charPlaq G R u) 0) := fun hc ↦ h <| by
    obtain ⟨N, hN, h1⟩ := (cold_level_iff hβ hs 0).mp hc
    exact ⟨N, hN, by rwa [levelDefect_zero] at h1⟩
  simp only [levelLoses_iff _ hβ, levelDefect_eq _ hβ]
  exact one_step_undoes_the_cold (reached_zoomLog hs) (levels_end_cold R hR hβ) h0

end Levels

end

end Aperanton.EachZoom4D
