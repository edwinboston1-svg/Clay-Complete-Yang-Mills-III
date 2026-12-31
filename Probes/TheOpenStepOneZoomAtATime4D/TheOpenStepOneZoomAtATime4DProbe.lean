/-
  Known answers of the module TheOpenStepOneZoomAtATime4D.
  KA1: SU(2), the premise `UnboundedCold` from each zoom alone.
  KA2: at the level 0 the number is that of Wilson's own box.
  KA3: the same `w = 1` at every zoom, in every box: the sum of the squares of a chain grows without
       bound, and every level is cold all the same.
  KA4: the shift bounded by a million times the comparison at one zoom: that zoom loses less than a
       tenth.
  KA5: the doubling law at the level 3, at the bar `1/10`.
-/
import Aperanton.TheOpenStepOneZoomAtATime4D

set_option linter.style.header false

set_option autoImplicit false

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.EachZoom4D
open Aperanton.ClayYangMillsDefs
open Aperanton.UnboundedCold (UnboundedCold)
open Aperanton.QuarterOfTheSlopeOnTheSquaresOfTheCoarsePlanesAndTheMoveOfTheSettingOntoThem4D
  (moveDefect moveShift moveCurv)
open Aperanton.ColdBoxesAtUnboundedCouplingsFromTheHierarchyWithAFreeNumberOfZooms4D
  (levelFun levelSet levelDefect levelDefect_zero)

/-- KA1 -/
example (h : ∀ B : ℝ, ∃ β, B ≤ β ∧ 0 ≤ β ∧ ∀ k,
      LevelLosesLessThanATenth su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β k) :
    UnboundedCold
      (swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq) :=
  unboundedCold_of_each_zoom su2IsCompactConnectedSimpleLieGroup h

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- KA2 -/
example (s : G → ℝ) (β : ℝ) : LevelLosesLessThanATenth s β 0 ↔
    ∃ c ℓ : ℝ, ℓ < 21 / 200 ∧ ∃ᶠ N : ℕ in atTop,
      swapDefect4D G s β (2 * N) ≤ c * levelDefect s β 1 N + ℓ := by
  unfold LevelLosesLessThanATenth
  simp only [levelDefect_zero, zero_add]

/-- KA3 -/
example (L : IsCompactConnectedSimpleLieGroup G) {β : ℝ} (hβ : 0 ≤ β)
    (h : ∀ k N : ℕ, ∀ _ : NeZero N, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      -((1 : ℝ) ^ 2) * moveDefect G (levelFun L.carrier.wilsonPlaq β k) (levelSet β k) N t ≤
        moveCurv G (levelFun L.carrier.wilsonPlaq β k) (levelSet β k) N t) :
    ∀ k, ∃ N : ℕ, 0 < N ∧ levelDefect L.carrier.wilsonPlaq β k N ≤ 1 / 80 :=
  (wilson_cold_levels_iff_each_zoom L hβ).mpr fun k ↦
    levelLoses_of_relative_curvature L.carrier.continuous_wilsonPlaq L.carrier.wilsonPlaq_conj hβ k
      one_pos (by linarith [Real.pi_gt_three])
      ((eventually_gt_atTop 0).mono fun N hN ↦ ⟨⟨hN.ne'⟩, h k N ⟨hN.ne'⟩⟩).frequently

/-- KA4 -/
example (L : IsCompactConnectedSimpleLieGroup G) {β : ℝ} (hβ : 0 ≤ β) (k : ℕ)
    (h : ∃ᶠ N : ℕ in atTop, ∃ _ : NeZero N, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      -1000000 * moveDefect G (levelFun L.carrier.wilsonPlaq β k) (levelSet β k) N t ≤
        moveShift G (levelFun L.carrier.wilsonPlaq β k) (levelSet β k) N t) :
    LevelLosesLessThanATenth L.carrier.wilsonPlaq β k :=
  levelLoses_of_shift L.carrier.continuous_wilsonPlaq L.carrier.wilsonPlaq_conj hβ k h

/-- KA5 -/
example {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (N : ℕ)
    (h0 : 0 ≤ levelDefect (charPlaq G R) β 3 N) (h : levelDefect (charPlaq G R) β 3 N ≤ 1 / 10) :
    levelDefect (charPlaq G R) β 3 (2 * N) ≤ 19 / 200 := by
  have h1 := levelDefect_double_le R hβ 3 N (lt_of_le_of_lt h (by norm_num))
  nlinarith
