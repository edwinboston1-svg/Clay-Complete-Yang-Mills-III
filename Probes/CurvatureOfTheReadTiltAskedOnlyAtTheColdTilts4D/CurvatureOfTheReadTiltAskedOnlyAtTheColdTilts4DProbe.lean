import Aperanton.CurvatureOfTheReadTiltAskedOnlyAtTheColdTilts4D

/-!
# Known answers of `CurvatureOfTheReadTiltAskedOnlyAtTheColdTilts4D`

K1: the bound of the second order is attained by the square: for `f t = t · t` (`f' = 2t`,
`f'' = 2`) with `a = 0`, `s₀ = 0`, `w = 2` and `T = 3` the bound reads `9`, and `f 3 = 9`.
K2: the budget of the statement with the second derivative asked under a bar is strict, and the
statement with `≤` in its place is false: the cube `f t = t · t · t` with `a = s₀ = w = B = 0`
meets every hypothesis (its second derivative `6t` is asked only at `t = 0`, the one point of
`[0, 1]` with `f t ≤ 0`) and has `f 1 = 1`.
K3: the budget `1/45` of the step is below its bar `1/44`, by `1/1980`.
K4: at the colder setting `0`, where the curvature of the read tilt is at most `0` at the tilts
at which the comparison of the tilted boxes is at most a bar `B` above the reading of the coarse
box, the box of the side `2N` at `β` reads at most the box of the side `N` at `0`.
K5: at the colder setting `0`, where the curvature of the read tilt is at most `0` at the tilts
at which the comparison of the tilted boxes is at most `1/44`, the statement
`ReadCurvStepWhereCold` holds at every depth (`deepBar (j + 1) ≤ 1/700 ≤ 1/45`).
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

example : (3 : ℝ) * 3 ≤ 0 + 0 * 3 + 2 / 2 * (3 * 3) := by
  have hf : ∀ t : ℝ, HasDerivAt (fun y : ℝ ↦ y * y) (2 * t) t := fun t ↦
    ((hasDerivAt_id' t).mul (hasDerivAt_id' t)).congr_deriv (by ring)
  have hg : ∀ t : ℝ, HasDerivAt (fun y : ℝ ↦ 2 * y) (2 : ℝ) t := fun t ↦
    ((hasDerivAt_id' t).const_mul (2 : ℝ)).congr_deriv (by ring)
  exact le_second_order_of_second_deriv_le (f := fun y : ℝ ↦ y * y) (g := fun y : ℝ ↦ 2 * y)
    (h := fun _ : ℝ ↦ 2) (a := 0) (s₀ := 0) (w := 2) (T := 3) (by norm_num) hf hg
    (by norm_num) (by norm_num) (fun _ _ ↦ le_rfl)

example : (3 : ℝ) * 3 = 0 + 0 * 3 + 2 / 2 * (3 * 3) := by norm_num

example : ¬ ∀ (f g h : ℝ → ℝ) (a s₀ w B : ℝ), (∀ t : ℝ, HasDerivAt f (g t) t) →
    (∀ t : ℝ, HasDerivAt g (h t) t) → f 0 ≤ a → g 0 ≤ s₀ → 0 ≤ s₀ → 0 ≤ w →
    a + s₀ + w / 2 ≤ B → (∀ t ∈ Set.Icc (0 : ℝ) 1, f t ≤ B → h t ≤ w) →
    f 1 ≤ a + s₀ + w / 2 := by
  intro H
  have hf : ∀ t : ℝ, HasDerivAt (fun y : ℝ ↦ y * y * y) (3 * (t * t)) t := fun t ↦
    (((hasDerivAt_id' t).mul (hasDerivAt_id' t)).mul (hasDerivAt_id' t)).congr_deriv
      (by simp only [Pi.mul_apply]; ring)
  have hg : ∀ t : ℝ, HasDerivAt (fun y : ℝ ↦ 3 * (y * y)) (6 * t) t := fun t ↦
    (((hasDerivAt_id' t).mul (hasDerivAt_id' t)).const_mul (3 : ℝ)).congr_deriv (by ring)
  have hprem : ∀ t ∈ Set.Icc (0 : ℝ) 1, t * t * t ≤ 0 → 6 * t ≤ 0 := by
    intro t ht hle
    have h0 : t = 0 := by
      by_contra hne
      have hpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm hne)
      have := mul_pos (mul_pos hpos hpos) hpos
      linarith
    rw [h0]
    norm_num
  have h1 := H (fun y : ℝ ↦ y * y * y) (fun y : ℝ ↦ 3 * (y * y)) (fun y : ℝ ↦ 6 * y) 0 0 0 0
    hf hg (by norm_num) (by norm_num) le_rfl le_rfl (by norm_num) hprem
  norm_num at h1

example : (1 / 45 : ℝ) < 1 / 44 ∧ (1 / 44 - 1 / 45 : ℝ) = 1 / 1980 := by norm_num

example {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) {β B : ℝ} (hβ : 0 ≤ β)
    (N : ℕ) [NeZero N] (hB : swapDefect4D G s 0 N < B)
    (hw : ∀ t ∈ Set.Icc (0 : ℝ) 1, readDefect G s 0 β N t ≤ B → readCurv G s 0 β N t ≤ 0) :
    swapDefect4D G s β (2 * N) ≤ swapDefect4D G s 0 N := by
  have h := swapDefect4D_le_of_readCurv_where_cold G hs le_rfl hβ N (s₀ := 0) (w := 0) (B := B)
    (by simp) le_rfl le_rfl (by linarith) hw
  linarith

example {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (j N : ℕ)
    [NeZero N] [NeZero (2 * N)]
    (hw : ∀ t ∈ Set.Icc (0 : ℝ) 1, readDefect G (charPlaq G R) 0 β (2 * N) t ≤ 1 / 44 →
      readCurv G (charPlaq G R) 0 β (2 * N) t ≤ 0) :
    ReadCurvStepWhereCold G R 0 β j N := by
  refine ⟨0, le_rfl, ?_, hw⟩
  have h1 := deepBar_le (j + 1)
  rw [zero_mul, zero_div, add_zero, add_zero]
  linarith
