/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.DialIdentityOfTheMeansAndTheCovariancesOfWilsonsMeasureAndOfTheCubeField4D
import Aperanton.FourthCumulantOfAReflectedPairFromItsThirdCumulantByReflectionPositivity4D

/-!
# The third cumulant of a reflected pair with a half of the action from the slope in the coupling

Namespace
`Aperanton.ThirdCumulantOfAReflectedPairWithAHalfOfTheActionFromTheSlopeInTheCoupling4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed. PROBE AND FORGED CLAIM OWED
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).

## What it binds

The Wilson mean `ymExpect4D G s β N` as a function of the coupling `β`; the action at the
coupling one, `plaqSum s`; the time reflection `reflLinkConfig0` of the configurations; the
covariance `wCov` of root 2212; the third and the fourth cumulant of a reflected pair,
`reflCumulant3` and `reflCumulant4`, and the pairing `reflPairing` of root 2209.

## What it proves

`ActionSplit s c D P`: at every configuration the action is `c (D U + D (θ U) + P U)`: `c`
times a function, its reflection and a remainder.

* `wCov_mul_reflected_eq_reflCumulant3`: the covariance of `A B` with the reflection of `D` is
  the third cumulant of the reflected pair `A`, `B` with `D`.
* `wCov_split_right`: the covariance with `c (X + Y + W)` in the second place.
* `hasDerivAt_expect_mul_of_actionSplit`: THE SLOPE OF A MEAN OF A PRODUCT ACROSS A SPLIT OF
  THE ACTION. For continuous `A`, `B`, `D`, `P` and a split of the action, the mean of `A B`
  has in the coupling the derivative
  `c (wCov (A B) D + reflCumulant3 A B D + wCov (A B) P)`.
* `reflCumulant3_eq_of_slope`: for `c ≠ 0`, the third cumulant of the reflected pair with `D`
  is the slope of the mean of `A B` divided by `c`, less the covariance of `A B` with `D` and
  less the covariance of `A B` with the remainder.
* `reflCumulant4_ge_of_slope`: THE FOURTH CUMULANT OF A REFLECTED PAIR FROM THE SLOPE. For
  `A`, `B`, `D` continuous functions of the upper half with `⟨D, D⟩ > 0`: if
  `(δ + ⟨A, A⟩ ⟨B, B⟩ + ⟨A, B⟩ ⟨B, A⟩) ⟨D, D⟩` is at most the square of
  `slope / c - wCov (A B) D - wCov (A B) P`, then `δ ≤ reflCumulant4 A B`.
* `exists_coupling_slope_eq`: BETWEEN TWO COUPLINGS. For `β₁ < β₂` there is a coupling `β`
  strictly between them at which `c (wCov (A B) D + reflCumulant3 A B D + wCov (A B) P)` is the
  difference of the means of `A B` at `β₂` and at `β₁` divided by `β₂ - β₁`.
* `midCells`, `halfAction`, `planeAction`, `actionSplit_halfAction`: THE SPLIT AT THE CUBE
  CELLS. On a lattice of time side `2 n`, where `s 1 ≠ 0`: the action is `6 s 1` times the sum
  of the cube field over the cells of time coordinate `1, …, n - 2` (`halfAction`), of the same
  sum at the reflected configuration, and of the cube field over the remaining cells
  (`planeAction`: the cells of time coordinate `0`, `n - 1`, `n`, `2 n - 1`).
  `readsUpperHalf_halfAction`, `continuous_halfAction`, `continuous_planeAction`: the first
  sum is a continuous function of the upper half; `val_neg_sub_one`, `cellRefl0_time_val`,
  `disjoint_midCells_image`: the reflection of the cells sends the time coordinate `t` to
  `2 n - 1 - t`, and the cells of the first sum to cells outside it.
* `reflCumulant4_ge_of_slope_halfAction`: `reflCumulant4_ge_of_slope` at this split.

## The domain of the theorems

Every compact group, every continuous class function invariant under the inverse, every
coupling, every periodic lattice; for `reflCumulant4_ge_of_slope` the time side is even.

## Its place

THE FIELD IT WORKS TOWARDS: `ReflectedThreePointFloorAt` of root 2219, the hypothesis from which
that root concludes the four-point lower bound of `CoverSpanningCutSetLayer2AHyp` (root 626):
with `D` the part of the action above the plane, the third cumulant in that hypothesis is the
slope in the coupling of the mean of the product of the two smeared fields, less two covariances
on one side of the plane.
-/

open MeasureTheory

namespace Aperanton.ThirdCumulantOfAReflectedPairWithAHalfOfTheActionFromTheSlopeInTheCoupling4D

open Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.ContinuumRungBridge4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ContinuumO4Restoration4D
open Aperanton.DialIdentityOfTheMeansAndTheCovariancesOfWilsonsMeasureAndOfTheCubeField4D
open Aperanton.FourthCumulantOfAReflectedPairFromItsThirdCumulantByReflectionPositivity4D

noncomputable section

/-! ## Section 1. The slope of a mean of a product across a split of the action -/

/-- **A split of the action**: at every configuration the action at the coupling one is `c`
    times the sum of a function, of its time reflection and of a remainder. -/
def ActionSplit {G : Type*} [Group G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (s : G → ℝ) (c : ℝ) (D P : (Link4D N → G) → ℝ) : Prop :=
  ∀ U : Link4D N → G, plaqSum s U = c * (D U + D (reflLinkConfig0 U) + P U)

/-- The covariance of `A B` with the reflection of `D` is the third cumulant of the reflected
    pair `A`, `B` with `D`. -/
theorem wCov_mul_reflected_eq_reflCumulant3 {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ}
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (A B D : (Link4D N → G) → ℝ) :
    wCov s β N (fun U ↦ A U * B U) (fun U ↦ D (reflLinkConfig0 U)) =
      reflCumulant3 s β N A B D := by
  have h1 : ymExpect4D G s β N (fun U ↦ A U * B U * D (reflLinkConfig0 U)) =
      ymExpect4D G s β N
        (fun U ↦ A (reflLinkConfig0 U) * B (reflLinkConfig0 U) * D U) := by
    have h := ymExpect4D_reflLinkConfig0 G hs_conj hs_inv β N
      (fun U ↦ A (reflLinkConfig0 U) * B (reflLinkConfig0 U) * D U)
    refine Eq.trans (congrArg (ymExpect4D G s β N) (funext fun U ↦ ?_)) h
    simp only [reflLinkConfig0_involutive]
  have h2 : ymExpect4D G s β N (fun U ↦ D (reflLinkConfig0 U)) = ymExpect4D G s β N D :=
    ymExpect4D_reflLinkConfig0 G hs_conj hs_inv β N D
  unfold wCov reflCumulant3
  rw [h1, h2]

/-- The covariance with `c (X + Y + W)` in the second place. -/
theorem wCov_split_right {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] {F X Y W : (Link4D N → G) → ℝ}
    (hF : Continuous F) (hX : Continuous X) (hY : Continuous Y) (hW : Continuous W) (c : ℝ) :
    wCov s β N F (fun U ↦ c * (X U + Y U + W U)) =
      c * (wCov s β N F X + wCov s β N F Y + wCov s β N F W) := by
  have e : (fun U : Link4D N → G ↦ c * (X U + Y U + W U)) =
      fun U ↦ c * ∑ i : Fin 3, (![X, Y, W] : Fin 3 → (Link4D N → G) → ℝ) i U := by
    funext U
    simp [Fin.sum_univ_three]
  have hK : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
      Continuous ((![X, Y, W] : Fin 3 → (Link4D N → G) → ℝ) i) := by
    intro i _
    fin_cases i
    · exact hX
    · exact hY
    · exact hW
  have h := wCov_const_mul_sum_right hs β N hF c Finset.univ ![X, Y, W] hK
  rw [Fin.sum_univ_three] at h
  rw [e]
  exact h

/-- **The slope of a mean of a product across a split of the action.** For continuous `A`, `B`,
    `D`, `P` and a split of the action, the mean of `A B` has, in the coupling, the derivative
    `c` times the sum of the covariance of `A B` with `D`, of the third cumulant of the reflected
    pair `A`, `B` with `D`, and of the covariance of `A B` with the remainder. -/
theorem hasDerivAt_expect_mul_of_actionSplit {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] {A B D P : (Link4D N → G) → ℝ}
    (hA : Continuous A) (hB : Continuous B) (hD : Continuous D) (hP : Continuous P)
    {c : ℝ} (hS : ActionSplit s c D P) :
    HasDerivAt (fun b : ℝ ↦ ymExpect4D G s b N (fun U ↦ A U * B U))
      (c * (wCov s β N (fun U ↦ A U * B U) D + reflCumulant3 s β N A B D +
        wCov s β N (fun U ↦ A U * B U) P)) β := by
  have hAB : Continuous fun U : Link4D N → G ↦ A U * B U := hA.mul hB
  have h := hasDerivAt_ymExpect4D hs β N hAB
  have hSf : (plaqSum s : (Link4D N → G) → ℝ) =
      fun U ↦ c * (D U + D (reflLinkConfig0 U) + P U) := funext fun U ↦ hS U
  have hDθ : Continuous fun U : Link4D N → G ↦ D (reflLinkConfig0 U) :=
    hD.comp (continuous_reflLinkConfig0 G)
  rw [hSf, wCov_split_right hs β N hAB hD hDθ hP c,
    wCov_mul_reflected_eq_reflCumulant3 hs_conj hs_inv β N A B D] at h
  exact h

/-- For `c ≠ 0`, the third cumulant of the reflected pair `A`, `B` with `D` is the slope of the
    mean of `A B` in the coupling divided by `c`, less the covariance of `A B` with `D` and less
    the covariance of `A B` with the remainder. -/
theorem reflCumulant3_eq_of_slope {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] {A B D P : (Link4D N → G) → ℝ}
    (hA : Continuous A) (hB : Continuous B) (hD : Continuous D) (hP : Continuous P)
    {c : ℝ} (hc : c ≠ 0) (hS : ActionSplit s c D P) {g' : ℝ}
    (hg : HasDerivAt (fun b : ℝ ↦ ymExpect4D G s b N (fun U ↦ A U * B U)) g' β) :
    reflCumulant3 s β N A B D =
      g' / c - wCov s β N (fun U ↦ A U * B U) D - wCov s β N (fun U ↦ A U * B U) P := by
  have h := (hasDerivAt_expect_mul_of_actionSplit hs hs_conj hs_inv β N hA hB hD hP hS).unique
    hg
  rw [← h, mul_div_cancel_left₀ _ hc]
  ring

/-- **The fourth cumulant of a reflected pair from the slope.** On a lattice of even time side,
    for `A`, `B`, `D` continuous functions of the upper half with `⟨D, D⟩ > 0`, a continuous
    remainder `P`, a split of the action with `c ≠ 0` and the slope `g'` of the mean of `A B` in
    the coupling: if `(δ + ⟨A, A⟩ ⟨B, B⟩ + ⟨A, B⟩ ⟨B, A⟩) ⟨D, D⟩` is at most the square of
    `g' / c - wCov (A B) D - wCov (A B) P`, then `δ ≤ reflCumulant4 A B`. -/
theorem reflCumulant4_ge_of_slope {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {n : ℕ} (hN0 : N 0 = 2 * n) (hn : 0 < n)
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    {A B D P : (Link4D N → G) → ℝ}
    (hA : Continuous A) (hB : Continuous B) (hD : Continuous D) (hP : Continuous P)
    (hAs : ReadsUpperHalf n A) (hBs : ReadsUpperHalf n B) (hDs : ReadsUpperHalf n D)
    {c : ℝ} (hc : c ≠ 0) (hS : ActionSplit s c D P) {g' : ℝ}
    (hg : HasDerivAt (fun b : ℝ ↦ ymExpect4D G s b N (fun U ↦ A U * B U)) g' β)
    (hDpos : 0 < reflPairing s β N D D) {δ : ℝ}
    (h3 : (δ + reflPairing s β N A A * reflPairing s β N B B +
        reflPairing s β N A B * reflPairing s β N B A) * reflPairing s β N D D ≤
      (g' / c - wCov s β N (fun U ↦ A U * B U) D - wCov s β N (fun U ↦ A U * B U) P) ^ 2) :
    δ ≤ reflCumulant4 s β N A B := by
  rw [← reflCumulant3_eq_of_slope hs hs_conj hs_inv β N hA hB hD hP hc hS hg] at h3
  exact reflCumulant4_ge_of_three hN0 hn hs hs_conj hs_inv β hA hB hD hAs hBs hDs hDpos h3

/-- **Between two couplings.** For `β₁ < β₂` there is a coupling strictly between them at which
    `c (wCov (A B) D + reflCumulant3 A B D + wCov (A B) P)` is the difference of the means of
    `A B` at `β₂` and at `β₁` divided by `β₂ - β₁`. -/
theorem exists_coupling_slope_eq {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] {A B D P : (Link4D N → G) → ℝ}
    (hA : Continuous A) (hB : Continuous B) (hD : Continuous D) (hP : Continuous P)
    {c : ℝ} (hS : ActionSplit s c D P) {β₁ β₂ : ℝ} (h12 : β₁ < β₂) :
    ∃ β ∈ Set.Ioo β₁ β₂,
      c * (wCov s β N (fun U ↦ A U * B U) D + reflCumulant3 s β N A B D +
          wCov s β N (fun U ↦ A U * B U) P) =
        (ymExpect4D G s β₂ N (fun U ↦ A U * B U) -
          ymExpect4D G s β₁ N (fun U ↦ A U * B U)) / (β₂ - β₁) := by
  have hd : ∀ x : ℝ, HasDerivAt (fun b : ℝ ↦ ymExpect4D G s b N (fun U ↦ A U * B U))
      (c * (wCov s x N (fun U ↦ A U * B U) D + reflCumulant3 s x N A B D +
        wCov s x N (fun U ↦ A U * B U) P)) x :=
    fun x ↦ hasDerivAt_expect_mul_of_actionSplit hs hs_conj hs_inv x N hA hB hD hP hS
  exact exists_hasDerivAt_eq_slope
    (fun b : ℝ ↦ ymExpect4D G s b N (fun U ↦ A U * B U))
    (fun x : ℝ ↦ c * (wCov s x N (fun U ↦ A U * B U) D + reflCumulant3 s x N A B D +
      wCov s x N (fun U ↦ A U * B U) P)) h12
    (fun x _ ↦ (hd x).continuousAt.continuousWithinAt) (fun x _ ↦ hd x)

/-! ## Section 2. The split of the action at the cube cells -/

/-- In `ZMod M` the value of `-a - 1` is `M - 1 - a.val`. -/
theorem val_neg_sub_one {M : ℕ} [NeZero M] (a : ZMod M) : (-a - 1).val = M - 1 - a.val := by
  have hlt : a.val < M := ZMod.val_lt a
  have h : (-a - 1 : ZMod M) = ((M - 1 - a.val : ℕ) : ZMod M) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), ZMod.natCast_self,
      ZMod.natCast_zmod_val, Nat.cast_one]
    ring
  rw [h, ZMod.val_natCast_of_lt (by omega)]

/-- The reflection of the cells sends the time coordinate `t` to `2 n - 1 - t`. -/
theorem cellRefl0_time_val {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {n : ℕ} (hN0 : N 0 = 2 * n)
    (x : Site4D N) : ((cellRefl0 x) 0).val = 2 * n - 1 - (x 0).val := by
  have h : (cellRefl0 x) 0 = -x 0 - 1 := by simp [cellRefl0]
  rw [h, val_neg_sub_one]
  omega

/-- The cells of time coordinate `1, …, n - 2`. -/
def midCells {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : ℕ) : Finset (Site4D N) :=
  Finset.univ.filter fun x ↦ 1 ≤ (x 0).val ∧ (x 0).val + 1 < n

/-- The reflection sends the cells of time coordinate `1, …, n - 2` to cells outside them. -/
theorem disjoint_midCells_image {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {n : ℕ}
    (hN0 : N 0 = 2 * n) :
    Disjoint (midCells (N := N) n) ((midCells (N := N) n).image cellRefl0) := by
  refine Finset.disjoint_left.mpr fun y hy hy' ↦ ?_
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy'
  have hx' : 1 ≤ (x 0).val ∧ (x 0).val + 1 < n := by simpa [midCells] using hx
  have hy'' : 1 ≤ ((cellRefl0 x) 0).val ∧ ((cellRefl0 x) 0).val + 1 < n := by
    simpa [midCells] using hy
  rw [cellRefl0_time_val hN0 x] at hy''
  omega

/-- The sum of the cube field over the cells of time coordinate `1, …, n - 2`. -/
def halfAction {G : Type*} [Group G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (s : G → ℝ) (n : ℕ) (U : Link4D N → G) : ℝ :=
  ∑ x ∈ midCells n, plaqCubeCellField s x U

/-- The sum of the cube field over the cells that are neither of time coordinate
    `1, …, n - 2` nor reflections of such cells. -/
def planeAction {G : Type*} [Group G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (s : G → ℝ) (n : ℕ) (U : Link4D N → G) : ℝ :=
  ∑ x ∈ (midCells n ∪ (midCells n).image cellRefl0)ᶜ, plaqCubeCellField s x U

/-- The sum over the cells of time coordinate `1, …, n - 2` is continuous. -/
theorem continuous_halfAction {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s)
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : ℕ) :
    Continuous (halfAction (N := N) s n) :=
  continuous_finsetSum _ fun x _ ↦ continuous_plaqCubeCellField hs x

/-- The sum over the remaining cells is continuous. -/
theorem continuous_planeAction {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s)
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : ℕ) :
    Continuous (planeAction (N := N) s n) :=
  continuous_finsetSum _ fun x _ ↦ continuous_plaqCubeCellField hs x

/-- The sum over the cells of time coordinate `1, …, n - 2` reads the upper half. -/
theorem readsUpperHalf_halfAction {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (s : G → ℝ)
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {n : ℕ} (hN0 : N 0 = 2 * n) :
    ReadsUpperHalf n (halfAction (N := N) s n) := by
  intro U V hUV
  unfold halfAction
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hx' : 1 ≤ (x 0).val ∧ (x 0).val + 1 < n := by simpa [midCells] using hx
  refine plaqCubeCellField_local s x U V fun e he ↦ hUV e ?_
  exact not_isNegHalfLink_of_near (r := 1) hN0 (k := ((x 0).val : ℤ))
    (by exact_mod_cast hx'.1) (by exact_mod_cast hx'.2)
    (by rw [Int.cast_natCast, ZMod.natCast_zmod_val]) he

/-- **The split of the action at the cube cells.** On a lattice of time side `2 n`, where
    `s 1 ≠ 0`: the action is `6 s 1` times the sum of the cube field over the cells of time
    coordinate `1, …, n - 2`, of the same sum at the reflected configuration, and of the cube
    field over the remaining cells. -/
theorem actionSplit_halfAction {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ}
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (hs1 : s 1 ≠ 0) {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {n : ℕ} (hN0 : N 0 = 2 * n) :
    ActionSplit (N := N) s (6 * s 1) (halfAction s n) (planeAction s n) := by
  intro U
  have hinj : ∀ a ∈ midCells (N := N) n, ∀ b ∈ midCells (N := N) n,
      cellRefl0 a = cellRefl0 b → a = b := by
    intro a _ b _ h
    have h' := congrArg cellRefl0 h
    rwa [cellRefl0_involutive, cellRefl0_involutive] at h'
  have h1 : ∑ x ∈ (midCells (N := N) n).image cellRefl0, plaqCubeCellField s x U =
      halfAction s n (reflLinkConfig0 U) := by
    unfold halfAction
    rw [Finset.sum_image hinj]
    exact Finset.sum_congr rfl fun x _ ↦ plaqCubeCellField_cellRefl0 s hs_conj hs_inv x U
  have h2 : ∑ x : Site4D N, plaqCubeCellField s x U =
      halfAction s n U + halfAction s n (reflLinkConfig0 U) + planeAction s n U := by
    rw [← h1]
    unfold halfAction planeAction
    rw [← Finset.sum_union (disjoint_midCells_image hN0), Finset.sum_add_sum_compl]
  rw [plaqSum_eq_const_mul_sum_cube s hs1 U, h2]

/-- **The fourth cumulant of a reflected pair from the slope, at the split at the cube cells.**
    On a lattice of time side `2 n`, for `A`, `B` continuous functions of the upper half and
    the slope `g'` of the mean of `A B` in the coupling, with `D` the sum of the cube field over
    the cells of time coordinate `1, …, n - 2` and `P` the sum over the remaining cells: if
    `⟨D, D⟩ > 0` and `(δ + ⟨A, A⟩ ⟨B, B⟩ + ⟨A, B⟩ ⟨B, A⟩) ⟨D, D⟩` is at most the square of
    `g' / (6 s 1) - wCov (A B) D - wCov (A B) P`, then `δ ≤ reflCumulant4 A B`. -/
theorem reflCumulant4_ge_of_slope_halfAction {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {n : ℕ} (hN0 : N 0 = 2 * n) (hn : 0 < n)
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (hs1 : s 1 ≠ 0) (β : ℝ) {A B : (Link4D N → G) → ℝ}
    (hA : Continuous A) (hB : Continuous B)
    (hAs : ReadsUpperHalf n A) (hBs : ReadsUpperHalf n B) {g' : ℝ}
    (hg : HasDerivAt (fun b : ℝ ↦ ymExpect4D G s b N (fun U ↦ A U * B U)) g' β)
    (hDpos : 0 < reflPairing s β N (halfAction s n) (halfAction s n)) {δ : ℝ}
    (h3 : (δ + reflPairing s β N A A * reflPairing s β N B B +
          reflPairing s β N A B * reflPairing s β N B A) *
        reflPairing s β N (halfAction s n) (halfAction s n) ≤
      (g' / (6 * s 1) - wCov s β N (fun U ↦ A U * B U) (halfAction s n) -
        wCov s β N (fun U ↦ A U * B U) (planeAction s n)) ^ 2) :
    δ ≤ reflCumulant4 s β N A B :=
  reflCumulant4_ge_of_slope hN0 hn hs hs_conj hs_inv β hA hB (continuous_halfAction hs n)
    (continuous_planeAction hs n) hAs hBs (readsUpperHalf_halfAction s hN0)
    (mul_ne_zero (by norm_num) hs1) (actionSplit_halfAction hs_conj hs_inv hs1 hN0) hg hDpos h3

end

end Aperanton.ThirdCumulantOfAReflectedPairWithAHalfOfTheActionFromTheSlopeInTheCoupling4D
