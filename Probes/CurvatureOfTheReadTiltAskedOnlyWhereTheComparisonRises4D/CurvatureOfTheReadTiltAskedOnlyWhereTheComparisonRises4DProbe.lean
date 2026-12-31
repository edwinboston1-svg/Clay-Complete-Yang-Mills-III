import Aperanton.CurvatureOfTheReadTiltAskedOnlyWhereTheComparisonRises4D

/-!
# Known answers of `CurvatureOfTheReadTiltAskedOnlyWhereTheComparisonRises4D`

K1: a slope that is nowhere positive needs no bound of its derivative. For `g t = -5 (1 - t)²`
(`g' = 10 (1 - t)`, which is `5` at `t = 1/2`) the statement with `s₀ = 0`, `c = 0`, `T = 1`
gives `g 1 ≤ 0`, and `g 1 = 0`: its premise holds, no point of `(0, 1)` having `0 < g`.
K2: the same derivative is not at most `0` on `(0, 1)`: a bound asked at every point fails for
that `g`.
K3: at the colder setting `0`, where the curvature of the read tilt is at most `0` at the tilts
at which the comparison of the tilted boxes is at most a bar `B` above the reading of the coarse
box and rises, the box of the side `2N` at `β` reads at most the box of the side `N` at `0`.
K4: at the colder setting `0`, with the curvature at most `0` at the tilts where the tilted
boxes read at most `1/44` and their comparison rises, the statement `ReadCurvStepWhereRising`
holds at every depth (`deepBar (j + 1) ≤ 1/700 ≤ 1/45`).
K5: a bound `w ≥ 0` of the curvature at every tilt of `[0, 1]`, within the budget, gives the
statement `ReadCurvStepWhereRising` (through the statement asked at the cold tilts).
-/

set_option autoImplicit false

open MeasureTheory

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.SwapDefectEnlargement Aperanton.OptimalFourDimSymBoxContraction4D
open Aperanton.TraceRung
open Aperanton.WalkAtADepthThatIsAFunctionOfTheSideAndTheSliceTermStep4D
open Aperanton.StepAlongTheTiltFromTheCoarseWeightReadOnTheFineBoxToTheFineWeight4D
open Aperanton.FineSquaresUnderTheBlockFieldAndTheSlopeOfTheReadTiltAtTiltZero4D
open Aperanton.CurvatureOfTheReadTiltAskedOnlyAtTheColdTilts4D
open Aperanton.CurvatureOfTheReadTiltAskedOnlyWhereTheComparisonRises4D

example : -(5 * (((1 : ℝ) - 1) * (1 - 1))) ≤ 0 + 0 * 1 := by
  have hg : ∀ t : ℝ, HasDerivAt (fun y : ℝ ↦ -(5 * ((1 - y) * (1 - y)))) (10 * (1 - t)) t :=
    fun t ↦ by
      have h1 : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) t := (hasDerivAt_id' t).const_sub 1
      have h2 : HasDerivAt (fun y : ℝ ↦ (1 - y) * (1 - y)) (-1 * (1 - t) + (1 - t) * -1) t :=
        h1.mul h1
      have h3 := (h2.const_mul (5 : ℝ)).neg
      refine h3.congr_deriv ?_
      ring
  exact slope_le_of_second_deriv_le_where_pos (g := fun y : ℝ ↦ -(5 * ((1 - y) * (1 - y))))
    (h := fun y : ℝ ↦ 10 * (1 - y)) (s₀ := 0) (c := 0) (T := 1) zero_le_one hg (by norm_num)
    le_rfl le_rfl (fun t _ hpos ↦ absurd hpos (not_lt.mpr (by
      have := mul_self_nonneg (1 - t)
      linarith)))

example : ¬ ∀ t ∈ Set.Ioo (0 : ℝ) 1, 10 * (1 - t) ≤ 0 := fun h ↦ by
  have h1 := h (1 / 2) ⟨by norm_num, by norm_num⟩
  norm_num at h1

example {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) {β B : ℝ} (hβ : 0 ≤ β)
    (N : ℕ) [NeZero N] (hB : swapDefect4D G s 0 N < B)
    (hw : ∀ t ∈ Set.Icc (0 : ℝ) 1, readDefect G s 0 β N t ≤ B → 0 < readShift G s 0 β N t →
      readCurv G s 0 β N t ≤ 0) :
    swapDefect4D G s β (2 * N) ≤ swapDefect4D G s 0 N := by
  have h := swapDefect4D_le_of_readCurv_where_cold_and_rising G hs le_rfl hβ N (s₀ := 0)
    (w := 0) (B := B) (by simp) le_rfl le_rfl (by linarith) hw
  linarith

example {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (j N : ℕ)
    [NeZero N] [NeZero (2 * N)]
    (hw : ∀ t ∈ Set.Icc (0 : ℝ) 1, readDefect G (charPlaq G R) 0 β (2 * N) t ≤ 1 / 44 →
      0 < readShift G (charPlaq G R) 0 β (2 * N) t →
      readCurv G (charPlaq G R) 0 β (2 * N) t ≤ 0) :
    ReadCurvStepWhereRising G R 0 β j N := by
  refine ⟨0, le_rfl, ?_, hw⟩
  have h1 := deepBar_le (j + 1)
  rw [zero_mul, zero_div, add_zero, add_zero]
  linarith

example {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d) (b β : ℝ) (j N : ℕ)
    [NeZero N] [NeZero (2 * N)] {w : ℝ} (hw0 : 0 ≤ w)
    (hbud : deepBar (j + 1) + b * (4 * (N : ℝ) * (2 * (d : ℝ) + 1) *
        (Fintype.card (Link3D (slice4 N) ⊕ Plaquette3D (slice4 N)) : ℝ) *
        (Real.exp (deepBar (j + 1)) - 1)) + w / 2 ≤ 1 / 45)
    (hw : ∀ t ∈ Set.Icc (0 : ℝ) 1, readCurv G (charPlaq G R) b β (2 * N) t ≤ w) :
    ReadCurvStepWhereRising G R b β j N :=
  readCurvStepWhereRising_of_whereCold G R b β j N
    (readCurvStepWhereCold_of_forall G R b β j N hw0 hbud hw)
