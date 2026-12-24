/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.BoundOfAWalkOfSU2InTheCharacterOfEverySpinAndTheSecondMomentOfAWalk4D
import Aperanton.MeanOverTheFourLinksOfASquareOfTheSliceTheLinksOffItGiven4D

/-!
# The mean square of the mean of a walk of SU(2) over free links, from the mean of a square

Namespace `Aperanton.MeanSquareOfTheMeanOfAWalkOverFreeLinks4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file, without its probe and its forged claim for now. PROBE AND FORGED
CLAIM OWED: the probe (`#print axioms`) and the forged claim of this module were not run.

## What it binds

The law of the slice of SU(2) at Wilson's weight: `spatW SU2Group (wilsonP χ β)` against
`sliceHaar3D`; `starSet`, `starW`, `condLink`, `integral_condLink` of root 1978; `linkMean`,
`meanProd`, `ScaledUnitary`, `integral_wordProd_eq_integral_meanProd` of root 1979;
`condList`, `integral_condList` of root 1997; `stapleSum`, `su2_link_tilt_staples`,
`su2_linkMean_staples` of root 1998; `spinLevel`, `spinLevel_one_eq` of roots 1989 and 1999;
`walkVal`, `walkMat`, `splitPre`, `splitSlots` of root 2016.

## What it proves

1. `stapleSize`, `linkLev`, `su2_linkMean_eq_linkLev`: the mean of the matrix of a link, the
   other links given, is `linkLev β e V` times the matrix of a member, where `linkLev β e V` is
   the level of the spin one half at `β` times the size `stapleSize e V` of the sum of the
   staples at the link: the level of the link AT THE FIELD, in the place of its ceiling on
   `[0, 4 β]`.
2. `su2_norm_integral_walk_le_levels`, `su2_abs_integral_walk_le_levels`: THE LEVELS UNDER THE
   INTEGRAL. For a walk `g` with different links, a set `T` of links of the walk of which no
   square holds two, and a continuous `Φ` that does not see the links of `T`:
   `|∫ χ(walk) Φ W| ≤ ∫ (2 ∏ e ∈ T, linkLev β e V) |Φ V| W`.
3. `condLink_stars`, `integral_stars_eq`: THE EXACT IDENTITY OF ONE LINK. The mean over the link
   `e`, the other links given, of the sum of the characters of the squares at `e` is
   `2 * stapleSize e V * linkLev β e V`; so
   `∫ (∑ p ∈ starSet e, χ(hol p)) W = ∫ 2 (stapleSize e V * linkLev β e V) W`.
4. `integral_prod_linkLev_sq_le`: THE PRODUCT OF THE SQUARES OF THE LEVELS IN THE MEAN. For a
   non-empty set `T` of links and numbers `a`, `b` with the line
   `spinLevel 1 κ ^ (2 card T) ≤ a + b (κ spinLevel 1 κ)` on `0 ≤ κ ≤ 4 β`:
   `∫ (∏ e ∈ T, linkLev β e V)² W ≤ a ∫ W + b β / (2 card T) ∑ e ∈ T, ∫ (∑ p ∈ starSet e, χ) W`,
   `χ` the character at the holonomy of the square `p`.
5. `su2_integral_condList_walk_sq_le`, `su2_integral_condList_walk_sq_le_of_line`,
   `su2_integral_condList_walk_sq_le_of_square_mean`: THE MEAN SQUARE OF THE MEAN OF A WALK. For
   a list `l` of links that holds `T`: `∫ (condList l χ(walk))² W ≤ 4 ∫ (∏ e ∈ T, linkLev)² W`,
   at most `4 (a ∫ W + b β / (2 card T) ∑ ∑ ∫ χ(hol p) W)` under the line, and at most
   `4 (a + 2 b β π) ∫ W` when `∫ χ(hol p) W ≤ π ∫ W` for every square `p`, `b ≥ 0`, `π ≥ 0`.

## The row

Lemma F (b) (roots 1979 to 2016) bounds the mean of a word over mutually free links by the
ceiling of the level on `[0, 4 β]` for every link, the value at the field where the four staples
of the link are aligned. Statement 3 reads the law of the slice in the mean: the mean of
`stapleSize * linkLev` under the law of the slice is half the sum of the means of the squares at
the link. With statement 2 the levels stay under the integral, and a line turns the mean of a
power of the level into the mean of a square.

## The constants at the values the hypotheses force

At `β = 0.48891` the level at the end `4 β` is `0.6514`. With the ceiling `π = 0.6353` of the
mean of a square (`su2_square_mean_bounds_second`): for two links the line with `a = 0`,
`b = 0.1413` (the largest value of `spinLevel 1 κ ^ 3 / κ` on `[0, 4 β]`, at the end) gives
`4 (2 b β π) = 0.351` against `4 * 0.6514 ^ 4 = 0.720`; for three links `b = 0.0600` gives
`0.149` against `0.306`. For one link the line `a = 0`,
`b = 1 / 2` gives `4 β π = 1.242`, above the second moment of a walk: one link gives nothing.
The factor `4` is the square of the ceiling `2` of a trace. A line is a hypothesis of the
statements 4 and 5: NONE of the three lines named here is proved in this module.

## The controls

With `b = 0` and `a` the ceiling of `spinLevel 1 κ ^ (2 card T)` on `[0, 4 β]` statement 5 is
the square of Lemma F (b). In statement 3 at `β = 0` both sides are `0`.

## The field it works towards

The variances of the conditional means of the functions of an expansion of the layer in the
statement of roots 2430 and 2436 (`cenForm_slice_le_near_add_condList`), for the hypothesis
`hrest` of root 2405: the second rung of SU(2) in the first premise `ColdSchedule` of the
end theorem (root 1594).

## The proofs

Statement 2: the equality `integral_wordProd_eq_integral_meanProd` of root 1979 and, at every
field, the word of means as a scalar of size at most the product of the levels times a unitary
matrix. Statement 3: the sum of the characters of the squares at a link is `r χ(x u)` in the
value `x` of the link, the weight of the link is `exp (β r χ(x u))`, and the Haar measure is
invariant. Statement 4: the product of non-negative numbers is at most the mean of their
powers; the line at `κ = β * stapleSize`; statement 3. Statement 5: with `y` the mean over the
list, `∫ y² W = ∫ χ(walk) y W ≤ ∫ 2 P |y| W ≤ ∫ (y² / 2 + 2 P²) W`.
-/

set_option autoImplicit false

open MeasureTheory
open scoped Matrix

namespace Aperanton.MeanSquareOfTheMeanOfAWalkOverFreeLinks4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.BondMoveDecimation4D (Plane4 spatPlane spatW continuous_spatW)
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.FourColouringOfTheLinksOfTheSlice4D
open Aperanton.ProductFormOfTheSliceWeightOnFreeLinks4D
open Aperanton.WordOfMutuallyFreeLinks4D
open Aperanton.LinkOfSU2OnTheSlice4D (linkMean_conjTranspose class_comm')
open Aperanton.FourSquaresOfALink4D (card_starSet_le)
open Aperanton.FactorForEveryLinkOfSU2OnTheSlice4D (stapleAt stapleAt_spec incid mem_incid
  sum_starSet_eq stapleSum su2_link_tilt_staples su2_linkMean_staples matCont_stapleSum
  wilsonP_cont wilsonP_pos)
open Aperanton.WalksOfEverySpinOfSU2OnTheSlice4D
open Aperanton.SquareOfTheSlice4D (condList condList_update_of_mem continuous_condList
  integral_condList)
open Aperanton.SpinsOfSU2OnTheLattice4D (spinLevel)
open Aperanton.BallotMomentsOfSU2 (spinLevel_one_eq spinLevel_one_nonneg)
open Aperanton.LevelOfSU2Rises4D (tiltZ tiltN su2_char_eq su2Level_eq)
open Aperanton.Su2OneLinkSharpRow4D (pr pr_rho pr_sum pr_smul qn qn_rho qn_smul)
open Aperanton.SpinCharactersOfASquare4D (continuous_plaquetteHolonomy3D)

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep

/-! ## Section 0. Three statements on real numbers and integrals -/

/-- A list of different members that holds every member of `T`: the product of `f` over its
members in `T` is the product over `T`. -/
theorem prod_map_filter_mem_eq {α : Type*} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    {T : Finset α} (hT : ∀ e ∈ T, e ∈ l) (f : α → ℝ) :
    ((l.filter (· ∈ T)).map f).prod = ∏ e ∈ T, f e := by
  have hset : (l.filter (· ∈ T)).toFinset = T := by
    ext e
    rw [List.mem_toFinset, List.mem_filter]
    constructor
    · rintro ⟨_, h⟩
      simpa using h
    · intro h
      exact ⟨hT e h, by simpa using h⟩
  calc ((l.filter (· ∈ T)).map f).prod = ∏ e ∈ (l.filter (· ∈ T)).toFinset, f e :=
        (List.prod_toFinset f (hnd.filter _)).symm
    _ = ∏ e ∈ T, f e := by rw [hset]

/-- The product over a list of pairs of a function of the first component is the product over
the list of the first components. -/
theorem prod_map_fst_eq {α β : Type*} (f : α → ℝ) (l : List (α × β)) :
    (l.map fun s ↦ f s.1).prod = ((l.map Prod.fst).map f).prod := by
  induction l with
  | nil => rfl
  | cons s l ih => simp only [List.map_cons, List.prod_cons, ih]

/-- **A product of non-negative numbers is at most the mean of their powers** of the number of
the factors. -/
theorem prod_le_inv_card_mul_sum_pow {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (y : ι → ℝ)
    (hy : ∀ i ∈ s, 0 ≤ y i) :
    ∏ i ∈ s, y i ≤ (s.card : ℝ)⁻¹ * ∑ i ∈ s, y i ^ s.card := by
  have hn : s.card ≠ 0 := Finset.card_ne_zero.mpr hs
  have hn0 : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hw1 : ∑ _i ∈ s, (s.card : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀ hn0
  have h : ∏ i ∈ s, (y i ^ s.card) ^ ((s.card : ℝ)⁻¹) ≤
      ∑ i ∈ s, (s.card : ℝ)⁻¹ * y i ^ s.card :=
    Real.geom_mean_le_arith_mean_weighted s (fun _ ↦ (s.card : ℝ)⁻¹) (fun i ↦ y i ^ s.card)
      (fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)) hw1 (fun i hi ↦ pow_nonneg (hy i hi) _)
  have h1 : ∏ i ∈ s, (y i ^ s.card) ^ ((s.card : ℝ)⁻¹) = ∏ i ∈ s, y i :=
    Finset.prod_congr rfl fun i hi ↦ Real.pow_rpow_inv_natCast (hy i hi) hn
  rw [h1] at h
  rw [Finset.mul_sum]
  exact h

/-- From `∫ y y W ≤ ∫ 2 P |y| W`: `∫ y² W ≤ 4 ∫ P² W`, for continuous functions on a compact
space and a weight `W ≥ 0`. -/
theorem integral_sq_le_of_abs_le {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] {W y P : X → ℝ}
    (hW : Continuous W) (hW0 : ∀ x, 0 ≤ W x) (hy : Continuous y) (hP : Continuous P)
    (h : ∫ x, y x * y x * W x ∂μ ≤ ∫ x, 2 * P x * |y x| * W x ∂μ) :
    ∫ x, y x ^ 2 * W x ∂μ ≤ 4 * ∫ x, P x ^ 2 * W x ∂μ := by
  have i0 : Integrable (fun x ↦ 2 * P x * |y x| * W x) μ :=
    (((continuous_const.mul hP).mul hy.abs).mul hW).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have i1 : Integrable (fun x ↦ 1 / 2 * (y x ^ 2 * W x)) μ :=
    (continuous_const.mul ((hy.pow 2).mul hW)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have i2 : Integrable (fun x ↦ 2 * (P x ^ 2 * W x)) μ :=
    (continuous_const.mul ((hP.pow 2).mul hW)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h3 : ∫ x, 2 * P x * |y x| * W x ∂μ ≤
      ∫ x, (1 / 2 * (y x ^ 2 * W x) + 2 * (P x ^ 2 * W x)) ∂μ :=
    integral_mono i0 (i1.add i2) fun x ↦ by
      have h0 : 2 * P x * |y x| ≤ 1 / 2 * y x ^ 2 + 2 * P x ^ 2 := by
        nlinarith [sq_nonneg (|y x| - 2 * P x), sq_abs (y x)]
      have h1 := mul_le_mul_of_nonneg_right h0 (hW0 x)
      calc 2 * P x * |y x| * W x ≤ (1 / 2 * y x ^ 2 + 2 * P x ^ 2) * W x := h1
        _ = 1 / 2 * (y x ^ 2 * W x) + 2 * (P x ^ 2 * W x) := by ring
  rw [integral_add i1 i2, integral_const_mul, integral_const_mul] at h3
  have e2 : ∫ x, y x ^ 2 * W x ∂μ = ∫ x, y x * y x * W x ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      change y x ^ 2 * W x = y x * y x * W x
      rw [sq])
  linarith

/-! ## Section 1. The size of the staples of a link and the level of the link at a field -/

section Level

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

/-- The size of the sum of the matrices of the staples at the link `e`. -/
def stapleSize (e : Link3D M) (V : Link3D M → SU2Group) : ℝ :=
  Real.sqrt (qn (stapleSum e V))

theorem stapleSize_nonneg (e : Link3D M) (V : Link3D M → SU2Group) : 0 ≤ stapleSize e V :=
  Real.sqrt_nonneg _

/-- If the sum of the staples is `r` times the matrix of a member, `r ≥ 0`, its size is `r`. -/
theorem stapleSize_eq_of_polar {e : Link3D M} {V : Link3D M → SU2Group} {r : ℝ} {u : SU2Group}
    (hr : 0 ≤ r) (h : stapleSum e V = (r : ℂ) • su2FundRep.ρ u) : stapleSize e V = r := by
  unfold stapleSize
  rw [h, qn_smul, qn_rho, mul_one]
  exact Real.sqrt_sq hr

/-- The size of the sum of the staples at a link is at most four. -/
theorem stapleSize_le_four (hM : ∀ a, 2 ∣ M a) (e : Link3D M) (V : Link3D M → SU2Group) :
    stapleSize e V ≤ 4 := by
  obtain ⟨r, u, hr, hr4, hMu, -⟩ := su2_link_tilt_staples hM 0 e V
  rw [stapleSize_eq_of_polar hr hMu]
  exact hr4

theorem continuous_stapleSize (e : Link3D M) :
    Continuous fun V : Link3D M → SU2Group ↦ stapleSize e V := by
  have hmc := matCont_stapleSum e
  have hq : Continuous fun V : Link3D M → SU2Group ↦ qn (stapleSum e V) := by
    unfold qn
    exact (Complex.continuous_normSq.comp (hmc 0 0)).add
      (Complex.continuous_normSq.comp (hmc 1 0))
  exact Real.continuous_sqrt.comp hq

/-- The level of the link `e` at the field `V`: the level of the spin one half at `β` times the
size of the sum of the staples at the link. -/
def linkLev (β : ℝ) (e : Link3D M) (V : Link3D M → SU2Group) : ℝ :=
  spinLevel 1 (β * stapleSize e V)

theorem linkLev_nonneg {β : ℝ} (hβ : 0 ≤ β) (e : Link3D M) (V : Link3D M → SU2Group) :
    0 ≤ linkLev β e V :=
  spinLevel_one_nonneg (mul_nonneg hβ (stapleSize_nonneg e V))

/-- **The mean of the matrix of a link of SU(2) is its level at the field times the matrix of a
member.** -/
theorem su2_linkMean_eq_linkLev (hM : ∀ a, 2 ∣ M a) (β : ℝ) (e : Link3D M)
    (V : Link3D M → SU2Group) :
    ∃ u : SU2Group, linkMean SU2Group (wilsonP χ β) su2FundRep.ρ e V =
      ((linkLev β e V : ℝ) : ℂ) • su2FundRep.ρ u⁻¹ := by
  obtain ⟨r, u, hr, -, hMu, hmean⟩ := su2_linkMean_staples hM β e V
  refine ⟨u, ?_⟩
  have hl : linkLev β e V = spinLevel 1 (β * r) := by
    unfold linkLev
    rw [stapleSize_eq_of_polar hr hMu]
  rw [hmean, hl, su2Level_eq, spinLevel_one_eq]

/-- The level of a link at a field is the size of the mean of the matrix of the link. -/
theorem linkLev_eq_sqrt (hM : ∀ a, 2 ∣ M a) {β : ℝ} (hβ : 0 ≤ β) (e : Link3D M)
    (V : Link3D M → SU2Group) :
    linkLev β e V = Real.sqrt (qn (linkMean SU2Group (wilsonP χ β) su2FundRep.ρ e V)) := by
  obtain ⟨u, hmean⟩ := su2_linkMean_eq_linkLev hM β e V
  rw [hmean, qn_smul, qn_rho, mul_one, Real.sqrt_sq (linkLev_nonneg hβ e V)]

theorem continuous_linkLev (hM : ∀ a, 2 ∣ M a) {β : ℝ} (hβ : 0 ≤ β) (e : Link3D M) :
    Continuous fun V : Link3D M → SU2Group ↦ linkLev β e V := by
  have hmc := matCont_linkMean SU2Group (wilsonP_cont β) (wilsonP_pos β) su2FundRep.ρ_cont e
  have hq : Continuous fun V : Link3D M → SU2Group ↦
      qn (linkMean SU2Group (wilsonP χ β) su2FundRep.ρ e V) := by
    unfold qn
    exact (Complex.continuous_normSq.comp (hmc 0 0)).add
      (Complex.continuous_normSq.comp (hmc 1 0))
  have he : (fun V : Link3D M → SU2Group ↦ linkLev β e V) = fun V ↦
      Real.sqrt (qn (linkMean SU2Group (wilsonP χ β) su2FundRep.ρ e V)) :=
    funext fun V ↦ linkLev_eq_sqrt hM hβ e V
  rw [he]
  exact Real.continuous_sqrt.comp hq

/-- The one-link means in the two directions are scalars of the size of the level of the link
at the field times unitary matrices. -/
theorem su2_scaledUnitary_linkMean_lev (hM : ∀ a, 2 ∣ M a) {β : ℝ} (hβ : 0 ≤ β) (e : Link3D M)
    (V : Link3D M → SU2Group) :
    ScaledUnitary (linkLev β e V) (linkMean SU2Group (wilsonP χ β) su2FundRep.ρ e V) ∧
      ScaledUnitary (linkLev β e V)
        (linkMean SU2Group (wilsonP χ β) (fun g ↦ (su2FundRep.ρ g)ᴴ) e V) := by
  obtain ⟨u, hmean⟩ := su2_linkMean_eq_linkLev hM β e V
  have hc : ‖((linkLev β e V : ℝ) : ℂ)‖ ≤ linkLev β e V := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (linkLev_nonneg hβ e V)]
  refine ⟨⟨_, su2FundRep.ρ u⁻¹, su2FundRep.ρ_unitary u⁻¹, hc, hmean⟩,
    ⟨star ((linkLev β e V : ℝ) : ℂ), (su2FundRep.ρ u⁻¹)ᴴ, ?_, ?_, ?_⟩⟩
  · rw [Matrix.conjTranspose_conjTranspose]
    exact su2FundRep.ρ_conjTranspose_mul u⁻¹
  · rw [norm_star]
    exact hc
  · rw [linkMean_conjTranspose, hmean, Matrix.conjTranspose_smul]

/-- The weight of the slice is non-negative. -/
theorem spatW_wilsonP_nonneg (β : ℝ) (V : Link3D M → SU2Group) :
    0 ≤ spatW SU2Group (wilsonP χ β) V := by
  unfold spatW
  exact Finset.prod_nonneg fun p _ ↦ (wilsonP_pos β _ _).le

/-- A continuous function times the weight of the slice is integrable. -/
theorem integrable_mul_spatW (β : ℝ) {f : (Link3D M → SU2Group) → ℝ} (hf : Continuous f) :
    Integrable (fun V ↦ f V * spatW SU2Group (wilsonP χ β) V) (sliceHaar3D SU2Group M) :=
  (hf.mul (continuous_spatW SU2Group (wilsonP_cont β))).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

end Level

/-! ## Section 2. The levels of the links under the integral -/

section Word

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

/-- The word of means is a scalar of size at most the product of the scales of its links times
a unitary matrix. -/
theorem scaledUnitary_meanProd_scales {d : ℕ} (w : Plane4 → SU2Group → ℝ) (f : Link3D M → ℝ)
    (l : List (Slot SU2Group M d)) (V : Link3D M → SU2Group)
    (hmean : ∀ s ∈ l, ScaledUnitary (f s.1) (linkMean SU2Group w s.2.1 s.1 V))
    (hW : ∀ s ∈ l, s.2.2 V * (s.2.2 V)ᴴ = 1) :
    ScaledUnitary (l.map fun s ↦ f s.1).prod (meanProd SU2Group w l V) := by
  induction l with
  | nil =>
      have h := scaledUnitary_of_unitary (d := d)
        (U := (1 : Matrix (Fin d) (Fin d) ℂ)) (by simp)
      simpa [meanProd] using h
  | cons s l ih =>
      have h1 := hmean s (List.mem_cons.mpr (Or.inl rfl))
      have h2 := scaledUnitary_of_unitary (hW s (List.mem_cons.mpr (Or.inl rfl)))
      have h3 := ih (fun t ht ↦ hmean t (List.mem_cons.mpr (Or.inr ht)))
        (fun t ht ↦ hW t (List.mem_cons.mpr (Or.inr ht)))
      have h4 := scaledUnitary_mul (scaledUnitary_mul h1 h2) h3
      have he : f s.1 * 1 * (l.map fun s ↦ f s.1).prod =
          ((s :: l).map fun s ↦ f s.1).prod := by
        simp only [List.map_cons, List.prod_cons, mul_one]
      rw [he] at h4
      exact h4

omit [∀ a, NeZero (M a)] in
/-- The trace of the matrix of a walk in the defining representation is the character at the
member along the walk. -/
theorem trace_walkMat_fund (g : List (Link3D M × Bool)) (V : Link3D M → SU2Group) :
    (walkMat su2FundRep g V).trace = ((χ (walkVal g V) : ℝ) : ℂ) := by
  rw [walkMat_eq_rho]
  exact su2_char_eq (walkVal g V)

/-- **THE LEVELS UNDER THE INTEGRAL.** On a slice of even sides at Wilson's weight with
`β ≥ 0`: for a walk with different links, a mutually free set `T` of links of the walk and a
continuous `Φ` free of the links of `T`, the integral of the trace of the walk times `Φ` against
the weight of the slice is at most the integral of twice the product of the levels of the links
of `T` at the field times `‖Φ‖` against the weight. -/
theorem su2_norm_integral_walk_le_levels (hM : ∀ a, 2 ∣ M a) {β : ℝ} (hβ : 0 ≤ β)
    {T : Finset (Link3D M)} (hT : MutuallyFree T) {g : List (Link3D M × Bool)}
    (hnd : (g.map Prod.fst).Nodup) (hTg : ∀ e ∈ T, e ∈ g.map Prod.fst)
    {Φ : (Link3D M → SU2Group) → ℂ} (hΦc : Continuous Φ)
    (hΦ : ∀ e ∈ T, ∀ (V : Link3D M → SU2Group) (x : SU2Group),
      Φ (Function.update V e x) = Φ V) :
    ‖∫ V, (walkMat su2FundRep g V).trace * Φ V *
        ((spatW SU2Group (wilsonP χ β) V : ℝ) : ℂ) ∂(sliceHaar3D SU2Group M)‖ ≤
      ∫ V, (2 * ∏ e ∈ T, linkLev β e V) * ‖Φ V‖ * spatW SU2Group (wilsonP χ β) V
        ∂(sliceHaar3D SU2Group M) := by
  have hw : ∀ q, Continuous (wilsonP χ β q) := wilsonP_cont β
  have hpos : ∀ q g, 0 < wilsonP χ β q g := wilsonP_pos β
  have hnd' : ((splitSlots su2FundRep T g).map Prod.fst).Nodup := by
    rw [splitSlots_links]
    exact hnd.filter _
  have heq := integral_wordProd_eq_integral_meanProd SU2Group hM hw hpos hT hΦc hΦ
    (splitSlots su2FundRep T g) hnd' (slotsOver_splitSlots su2FundRep T g)
    (A := splitPre su2FundRep T g) (matCont_splitPre su2FundRep T g)
    (matFree_splitPre su2FundRep T g)
  simp only [← walkMat_eq_split] at heq
  rw [heq]
  -- at every field the trace of the word of means is at most twice the product of the levels
  have hpt : ∀ V : Link3D M → SU2Group,
      ‖(splitPre su2FundRep T g V * meanProd SU2Group (wilsonP χ β)
        (splitSlots su2FundRep T g) V).trace‖ ≤ 2 * ∏ e ∈ T, linkLev β e V := by
    intro V
    have hsu := scaledUnitary_meanProd_scales (wilsonP χ β) (fun e ↦ linkLev β e V)
      (splitSlots su2FundRep T g) V
      (fun s hs ↦ by
        rcases splitSlots_rho su2FundRep T g s hs with h | h
        · rw [h]
          exact (su2_scaledUnitary_linkMean_lev hM hβ s.1 V).1
        · rw [h]
          exact (su2_scaledUnitary_linkMean_lev hM hβ s.1 V).2)
      (fun s hs ↦ splitSlots_unitary su2FundRep T g s hs V)
    have h1 := norm_trace_mul_le_of_scaledUnitary (splitPre_unitary su2FundRep T g V) hsu
    have hprod : ((splitSlots su2FundRep T g).map fun s ↦ linkLev β s.1 V).prod =
        ∏ e ∈ T, linkLev β e V := by
      rw [prod_map_fst_eq (fun e ↦ linkLev β e V) (splitSlots su2FundRep T g), splitSlots_links]
      exact prod_map_filter_mem_eq hnd hTg fun e ↦ linkLev β e V
    rw [hprod] at h1
    calc ‖(splitPre su2FundRep T g V * meanProd SU2Group (wilsonP χ β)
          (splitSlots su2FundRep T g) V).trace‖
        ≤ (∏ e ∈ T, linkLev β e V) * ((2 : ℕ) : ℝ) := h1
      _ = 2 * ∏ e ∈ T, linkLev β e V := by
          push_cast
          ring
  have hs0 : ∀ V : Link3D M → SU2Group, 0 ≤ spatW SU2Group (wilsonP χ β) V :=
    spatW_wilsonP_nonneg β
  have hLc : Continuous fun V : Link3D M → SU2Group ↦ ∏ e ∈ T, linkLev β e V :=
    continuous_finsetProd T fun e _ ↦ continuous_linkLev hM hβ e
  have hcR : Continuous fun V : Link3D M → SU2Group ↦
      (2 * ∏ e ∈ T, linkLev β e V) * ‖Φ V‖ * spatW SU2Group (wilsonP χ β) V :=
    ((continuous_const.mul hLc).mul hΦc.norm).mul (continuous_spatW SU2Group hw)
  calc ‖∫ V, (splitPre su2FundRep T g V * meanProd SU2Group (wilsonP χ β)
          (splitSlots su2FundRep T g) V).trace * Φ V *
          ((spatW SU2Group (wilsonP χ β) V : ℝ) : ℂ) ∂(sliceHaar3D SU2Group M)‖
      ≤ ∫ V, ‖(splitPre su2FundRep T g V * meanProd SU2Group (wilsonP χ β)
          (splitSlots su2FundRep T g) V).trace * Φ V *
          ((spatW SU2Group (wilsonP χ β) V : ℝ) : ℂ)‖ ∂(sliceHaar3D SU2Group M) :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ V, (2 * ∏ e ∈ T, linkLev β e V) * ‖Φ V‖ * spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group M) := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun V ↦ norm_nonneg _)
          (hcR.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (Filter.Eventually.of_forall fun V ↦ ?_)
        change ‖(splitPre su2FundRep T g V * meanProd SU2Group (wilsonP χ β)
            (splitSlots su2FundRep T g) V).trace * Φ V *
            ((spatW SU2Group (wilsonP χ β) V : ℝ) : ℂ)‖ ≤
          (2 * ∏ e ∈ T, linkLev β e V) * ‖Φ V‖ * spatW SU2Group (wilsonP χ β) V
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hs0 V)]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hpt V) (norm_nonneg _)) (hs0 V)

/-- **The levels under the integral, for the character of a walk and a real `Φ`.** -/
theorem su2_abs_integral_walk_le_levels (hM : ∀ a, 2 ∣ M a) {β : ℝ} (hβ : 0 ≤ β)
    {T : Finset (Link3D M)} (hT : MutuallyFree T) {g : List (Link3D M × Bool)}
    (hnd : (g.map Prod.fst).Nodup) (hTg : ∀ e ∈ T, e ∈ g.map Prod.fst)
    {Φ : (Link3D M → SU2Group) → ℝ} (hΦc : Continuous Φ)
    (hΦ : ∀ e ∈ T, ∀ (V : Link3D M → SU2Group) (x : SU2Group),
      Φ (Function.update V e x) = Φ V) :
    |∫ V, χ (walkVal g V) * Φ V * spatW SU2Group (wilsonP χ β) V
        ∂(sliceHaar3D SU2Group M)| ≤
      ∫ V, (2 * ∏ e ∈ T, linkLev β e V) * |Φ V| * spatW SU2Group (wilsonP χ β) V
        ∂(sliceHaar3D SU2Group M) := by
  have h : ‖∫ V, (walkMat su2FundRep g V).trace * ((Φ V : ℝ) : ℂ) *
        ((spatW SU2Group (wilsonP χ β) V : ℝ) : ℂ) ∂(sliceHaar3D SU2Group M)‖ ≤
      ∫ V, (2 * ∏ e ∈ T, linkLev β e V) * ‖((Φ V : ℝ) : ℂ)‖ *
        spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) :=
    su2_norm_integral_walk_le_levels hM hβ hT hnd hTg
      (Φ := fun V ↦ ((Φ V : ℝ) : ℂ)) (Complex.continuous_ofReal.comp hΦc)
      (fun e he V x ↦ by simp only [hΦ e he V x])
  have e1 : ∫ V, (walkMat su2FundRep g V).trace * ((Φ V : ℝ) : ℂ) *
        ((spatW SU2Group (wilsonP χ β) V : ℝ) : ℂ) ∂(sliceHaar3D SU2Group M) =
      ((∫ V, χ (walkVal g V) * Φ V * spatW SU2Group (wilsonP χ β) V
        ∂(sliceHaar3D SU2Group M) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
    change (walkMat su2FundRep g V).trace * ((Φ V : ℝ) : ℂ) *
        ((spatW SU2Group (wilsonP χ β) V : ℝ) : ℂ) =
      ((χ (walkVal g V) * Φ V * spatW SU2Group (wilsonP χ β) V : ℝ) : ℂ)
    rw [trace_walkMat_fund, Complex.ofReal_mul, Complex.ofReal_mul]
  rw [e1, Complex.norm_real, Real.norm_eq_abs] at h
  simp only [Complex.norm_real, Real.norm_eq_abs] at h
  exact h

end Word

/-! ## Section 3. The exact identity of one link -/

section Identity

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

/-- **THE MEAN OVER A LINK OF THE CHARACTERS OF THE SQUARES AT IT**, the other links given, is
twice the size of the sum of its staples times its level at the field. -/
theorem condLink_stars (hM : ∀ a, 2 ∣ M a) (β : ℝ) (e : Link3D M) (V : Link3D M → SU2Group) :
    condLink SU2Group (wilsonP χ β) e
        (fun V ↦ ((∑ p ∈ starSet e, χ (plaquetteHolonomy3D V p) : ℝ) : ℂ)) V =
      ((2 * (stapleSize e V * linkLev β e V) : ℝ) : ℂ) := by
  obtain ⟨r, u, hr, -, hMu, hstar⟩ := su2_link_tilt_staples hM β e V
  have hsize : stapleSize e V = r := stapleSize_eq_of_polar hr hMu
  have hconj : ∀ h v : SU2Group, χ (h * v * h⁻¹) = χ v := fun h v ↦
    charPlaq_conj SU2Group su2FundRep h v
  have hinv : ∀ v : SU2Group, χ v⁻¹ = χ v := fun v ↦ charPlaq_inv SU2Group su2FundRep v
  -- the sum of the characters of the squares at the link, as a function of the link
  have hsum : ∀ x : SU2Group,
      ∑ p ∈ starSet e, χ (plaquetteHolonomy3D (Function.update V e x) p) = r * χ (x * u) := by
    intro x
    rw [sum_starSet_eq hM e fun p ↦ χ (plaquetteHolonomy3D (Function.update V e x) p)]
    calc ∑ q ∈ incid e, χ (plaquetteHolonomy3D (Function.update V e x) q.1)
        = ∑ q ∈ incid e, χ (stapleAt q.1 q.2 V * x) :=
          Finset.sum_congr rfl fun q hq ↦ by
            have h := stapleAt_spec hM hconj hinv V q.1 q.2 x
            rw [mem_incid.mp hq] at h
            exact h
      _ = ∑ q ∈ incid e, pr (su2FundRep.ρ (stapleAt q.1 q.2 V)) x :=
          Finset.sum_congr rfl fun q _ ↦ by rw [pr_rho]
      _ = pr (stapleSum e V) x := (pr_sum _ _ x).symm
      _ = r * χ (u * x) := by rw [hMu, pr_smul, pr_rho]
      _ = r * χ (x * u) := by rw [class_comm' hconj u x]
  have hden : ∫ x, Real.exp (β * r * χ (x * u)) ∂(probHaar SU2Group) = tiltZ χ (β * r) :=
    integral_mul_right_eq_self (μ := probHaar SU2Group)
      (fun g : SU2Group ↦ Real.exp (β * r * χ g)) u
  have hnum : ∫ x, r * χ (x * u) * Real.exp (β * r * χ (x * u)) ∂(probHaar SU2Group) =
      r * tiltN χ (β * r) := by
    have h1 : ∫ x, r * χ (x * u) * Real.exp (β * r * χ (x * u)) ∂(probHaar SU2Group) =
        ∫ x, r * χ x * Real.exp (β * r * χ x) ∂(probHaar SU2Group) :=
      integral_mul_right_eq_self (μ := probHaar SU2Group)
        (fun g : SU2Group ↦ r * χ g * Real.exp (β * r * χ g)) u
    rw [h1]
    unfold tiltN
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    change r * χ x * Real.exp (β * r * χ x) = r * (χ x * Real.exp (β * r * χ x))
    ring
  have hint : ∫ x, ((r * χ (x * u) : ℝ) : ℂ) * ((Real.exp (β * r * χ (x * u)) : ℝ) : ℂ)
        ∂(probHaar SU2Group) = ((r * tiltN χ (β * r) : ℝ) : ℂ) := by
    rw [← hnum, ← integral_complex_ofReal]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    exact (Complex.ofReal_mul _ _).symm
  unfold condLink linkTotal
  simp only [hsum, hstar]
  rw [hden, hint, ← Complex.ofReal_div]
  unfold linkLev
  rw [hsize, spinLevel_one_eq]
  congr 1
  ring

/-- **THE EXACT IDENTITY OF ONE LINK.** The integral against the weight of the slice of the sum
of the characters of the squares at a link is the integral of twice the size of the sum of the
staples at the link times the level of the link at the field. -/
theorem integral_stars_eq (hM : ∀ a, 2 ∣ M a) (β : ℝ) (e : Link3D M) :
    ∫ V, (∑ p ∈ starSet e, χ (plaquetteHolonomy3D V p)) * spatW SU2Group (wilsonP χ β) V
        ∂(sliceHaar3D SU2Group M) =
      ∫ V, 2 * (stapleSize e V * linkLev β e V) * spatW SU2Group (wilsonP χ β) V
        ∂(sliceHaar3D SU2Group M) := by
  have hXr : Continuous fun V : Link3D M → SU2Group ↦
      ∑ p ∈ starSet e, χ (plaquetteHolonomy3D V p) :=
    continuous_finsetSum _ fun p _ ↦
      (continuous_charPlaq SU2Group su2FundRep).comp (continuous_plaquetteHolonomy3D SU2Group p)
  have hX : Continuous fun V : Link3D M → SU2Group ↦
      ((∑ p ∈ starSet e, χ (plaquetteHolonomy3D V p) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp hXr
  have h := integral_condLink SU2Group hM (wilsonP_cont β) (wilsonP_pos β) e hX
    (continuous_const : Continuous fun _ : Link3D M → SU2Group ↦ (1 : ℂ)) (fun _ _ ↦ rfl)
  simp only [condLink_stars hM β e, mul_one] at h
  have c1 : ∀ f : (Link3D M → SU2Group) → ℝ,
      ∫ V, ((f V : ℝ) : ℂ) * ((spatW SU2Group (wilsonP χ β) V : ℝ) : ℂ)
          ∂(sliceHaar3D SU2Group M) =
        ((∫ V, f V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) : ℝ) : ℂ) := by
    intro f
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
    exact (Complex.ofReal_mul _ _).symm
  rw [c1 (fun V ↦ ∑ p ∈ starSet e, χ (plaquetteHolonomy3D V p)),
    c1 (fun V ↦ 2 * (stapleSize e V * linkLev β e V))] at h
  exact Complex.ofReal_injective h

end Identity

/-! ## Section 4. The levels in the mean, and the mean square of the mean of a walk -/

section Mean

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

/-- **THE PRODUCT OF THE SQUARES OF THE LEVELS IN THE MEAN.** For a non-empty set `T` of links
and a line `spinLevel 1 κ ^ (2 card T) ≤ a + b (κ spinLevel 1 κ)` on `0 ≤ κ ≤ 4 β`: the
integral of the square of the product of the levels of the links of `T` against the weight of
the slice is at most `a` times the integral of the weight plus `b β / (2 card T)` times the sum
over the links of `T` of the integrals of the sums of the characters of the squares at the
link. -/
theorem integral_prod_linkLev_sq_le (hM : ∀ a, 2 ∣ M a) {β : ℝ} (hβ : 0 ≤ β)
    {T : Finset (Link3D M)} (hTne : T.Nonempty) {a b : ℝ}
    (hline : ∀ κ : ℝ, 0 ≤ κ → κ ≤ 4 * β →
      spinLevel 1 κ ^ (2 * T.card) ≤ a + b * (κ * spinLevel 1 κ)) :
    ∫ V, (∏ e ∈ T, linkLev β e V) ^ 2 * spatW SU2Group (wilsonP χ β) V
        ∂(sliceHaar3D SU2Group M) ≤
      a * ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) +
        b * β / (2 * T.card) * ∑ e ∈ T,
          ∫ V, (∑ p ∈ starSet e, χ (plaquetteHolonomy3D V p)) *
            spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) := by
  have hn : T.card ≠ 0 := Finset.card_ne_zero.mpr hTne
  have hn0 : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hW : Continuous fun V : Link3D M → SU2Group ↦ spatW SU2Group (wilsonP χ β) V :=
    continuous_spatW SU2Group (wilsonP_cont β)
  -- at every field
  have hpt : ∀ V : Link3D M → SU2Group, (∏ e ∈ T, linkLev β e V) ^ 2 ≤
      a + b * β / (2 * T.card) * ∑ e ∈ T, 2 * (stapleSize e V * linkLev β e V) := by
    intro V
    have h1 : (∏ e ∈ T, linkLev β e V) ^ 2 = ∏ e ∈ T, linkLev β e V ^ 2 :=
      (Finset.prod_pow T 2 fun e ↦ linkLev β e V).symm
    have h2 : ∏ e ∈ T, linkLev β e V ^ 2 ≤
        (T.card : ℝ)⁻¹ * ∑ e ∈ T, (linkLev β e V ^ 2) ^ T.card :=
      prod_le_inv_card_mul_sum_pow T hTne (fun e ↦ linkLev β e V ^ 2) fun e _ ↦ sq_nonneg _
    have h3 : ∀ e ∈ T, (linkLev β e V ^ 2) ^ T.card ≤
        a + b * (β * (stapleSize e V * linkLev β e V)) := by
      intro e _
      have hk0 : 0 ≤ β * stapleSize e V := mul_nonneg hβ (stapleSize_nonneg e V)
      have hk4 : β * stapleSize e V ≤ 4 * β := by
        have h4 := mul_le_mul_of_nonneg_left (stapleSize_le_four hM e V) hβ
        linarith
      have h := hline (β * stapleSize e V) hk0 hk4
      have e1 : β * stapleSize e V * spinLevel 1 (β * stapleSize e V) =
          β * (stapleSize e V * linkLev β e V) := by
        unfold linkLev
        ring
      rw [e1] at h
      rw [← pow_mul]
      exact h
    have hS : ∑ e ∈ T, (a + b * (β * (stapleSize e V * linkLev β e V))) =
        T.card * a + b * β * ∑ e ∈ T, stapleSize e V * linkLev β e V := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun e _ ↦ by ring
    have h2S : ∑ e ∈ T, 2 * (stapleSize e V * linkLev β e V) =
        2 * ∑ e ∈ T, stapleSize e V * linkLev β e V := by
      rw [Finset.mul_sum]
    have hcancel : (T.card : ℝ)⁻¹ *
        (T.card * a + b * β * ∑ e ∈ T, stapleSize e V * linkLev β e V) =
        a + (T.card : ℝ)⁻¹ * (b * β * ∑ e ∈ T, stapleSize e V * linkLev β e V) := by
      rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hn0.ne', one_mul]
    calc (∏ e ∈ T, linkLev β e V) ^ 2 = ∏ e ∈ T, linkLev β e V ^ 2 := h1
      _ ≤ (T.card : ℝ)⁻¹ * ∑ e ∈ T, (linkLev β e V ^ 2) ^ T.card := h2
      _ ≤ (T.card : ℝ)⁻¹ * ∑ e ∈ T, (a + b * (β * (stapleSize e V * linkLev β e V))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum h3) (inv_nonneg.mpr hn0.le)
      _ = a + b * β / (2 * T.card) * ∑ e ∈ T, 2 * (stapleSize e V * linkLev β e V) := by
          rw [hS, h2S, hcancel]
          ring
  -- the continuous functions
  have hLc : Continuous fun V : Link3D M → SU2Group ↦ (∏ e ∈ T, linkLev β e V) ^ 2 :=
    (continuous_finsetProd T fun e _ ↦ continuous_linkLev hM hβ e).pow 2
  have hRc : ∀ e : Link3D M, Continuous fun V : Link3D M → SU2Group ↦
      2 * (stapleSize e V * linkLev β e V) := fun e ↦
    continuous_const.mul ((continuous_stapleSize e).mul (continuous_linkLev hM hβ e))
  have hUc : Continuous fun V : Link3D M → SU2Group ↦
      a + b * β / (2 * T.card) * ∑ e ∈ T, 2 * (stapleSize e V * linkLev β e V) :=
    continuous_const.add (continuous_const.mul (continuous_finsetSum T fun e _ ↦ hRc e))
  have hmono : ∫ V, (∏ e ∈ T, linkLev β e V) ^ 2 * spatW SU2Group (wilsonP χ β) V
        ∂(sliceHaar3D SU2Group M) ≤
      ∫ V, (a + b * β / (2 * T.card) * ∑ e ∈ T, 2 * (stapleSize e V * linkLev β e V)) *
        spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) :=
    integral_mono (integrable_mul_spatW β hLc) (integrable_mul_spatW β hUc) fun V ↦
      mul_le_mul_of_nonneg_right (hpt V) (spatW_wilsonP_nonneg β V)
  refine hmono.trans (le_of_eq ?_)
  -- the integral of the upper function
  have e1 : (fun V : Link3D M → SU2Group ↦
      (a + b * β / (2 * T.card) * ∑ e ∈ T, 2 * (stapleSize e V * linkLev β e V)) *
        spatW SU2Group (wilsonP χ β) V) = fun V ↦
      a * spatW SU2Group (wilsonP χ β) V + b * β / (2 * T.card) *
        ∑ e ∈ T, 2 * (stapleSize e V * linkLev β e V) * spatW SU2Group (wilsonP χ β) V := by
    funext V
    rw [add_mul, mul_assoc, Finset.sum_mul]
  have hI1 : Integrable (fun V : Link3D M → SU2Group ↦ a * spatW SU2Group (wilsonP χ β) V)
      (sliceHaar3D SU2Group M) :=
    (continuous_const.mul hW).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hI2 : Integrable (fun V : Link3D M → SU2Group ↦ b * β / (2 * T.card) *
      ∑ e ∈ T, 2 * (stapleSize e V * linkLev β e V) * spatW SU2Group (wilsonP χ β) V)
      (sliceHaar3D SU2Group M) :=
    (continuous_const.mul (continuous_finsetSum T fun e _ ↦
      (hRc e).mul hW)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hI3 : ∀ e ∈ T, Integrable (fun V : Link3D M → SU2Group ↦
      2 * (stapleSize e V * linkLev β e V) * spatW SU2Group (wilsonP χ β) V)
      (sliceHaar3D SU2Group M) := fun e _ ↦ integrable_mul_spatW β (hRc e)
  have hsum : ∑ e ∈ T, ∫ V, 2 * (stapleSize e V * linkLev β e V) *
        spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) =
      ∑ e ∈ T, ∫ V, (∑ p ∈ starSet e, χ (plaquetteHolonomy3D V p)) *
        spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) :=
    Finset.sum_congr rfl fun e _ ↦ (integral_stars_eq hM β e).symm
  rw [e1, integral_add hI1 hI2, integral_const_mul, integral_const_mul,
    integral_finsetSum T hI3, hsum]

/-- **THE MEAN SQUARE OF THE MEAN OF A WALK OVER A LIST OF LINKS THAT HOLDS A MUTUALLY FREE
SET.** For a walk with different links, a mutually free set `T` of links of the walk and a list
`l` of links that holds `T`: the integral against the weight of the slice of the square of the
mean of the character of the walk over the links of `l`, the other links given, is at most
four times the integral of the square of the product of the levels of the links of `T`. -/
theorem su2_integral_condList_walk_sq_le (hM : ∀ a, 2 ∣ M a) {β : ℝ} (hβ : 0 ≤ β)
    {T : Finset (Link3D M)} (hT : MutuallyFree T) {g : List (Link3D M × Bool)}
    (hnd : (g.map Prod.fst).Nodup) (hTg : ∀ e ∈ T, e ∈ g.map Prod.fst)
    (l : List (Link3D M)) (hTl : ∀ e ∈ T, e ∈ l) :
    ∫ V, condList SU2Group (wilsonP χ β) l (fun V ↦ χ (walkVal g V)) V ^ 2 *
        spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) ≤
      4 * ∫ V, (∏ e ∈ T, linkLev β e V) ^ 2 * spatW SU2Group (wilsonP χ β) V
        ∂(sliceHaar3D SU2Group M) := by
  have hw : ∀ q, Continuous (wilsonP χ β q) := wilsonP_cont β
  have hpos : ∀ q g, 0 < wilsonP χ β q g := wilsonP_pos β
  have hF : Continuous fun V : Link3D M → SU2Group ↦ χ (walkVal g V) :=
    (continuous_charPlaq SU2Group su2FundRep).comp (continuous_walkVal g)
  have hy : Continuous fun V : Link3D M → SU2Group ↦
      condList SU2Group (wilsonP χ β) l (fun V ↦ χ (walkVal g V)) V :=
    continuous_condList SU2Group hw hpos l hF
  have hyfree : ∀ e ∈ l, ∀ (V : Link3D M → SU2Group) (x : SU2Group),
      condList SU2Group (wilsonP χ β) l (fun V ↦ χ (walkVal g V)) (Function.update V e x) =
        condList SU2Group (wilsonP χ β) l (fun V ↦ χ (walkVal g V)) V :=
    fun e he V x ↦ condList_update_of_mem SU2Group (wilsonP χ β) l _ he V x
  have h1 : ∫ V, χ (walkVal g V) *
        condList SU2Group (wilsonP χ β) l (fun V ↦ χ (walkVal g V)) V *
        spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) =
      ∫ V, condList SU2Group (wilsonP χ β) l (fun V ↦ χ (walkVal g V)) V *
        condList SU2Group (wilsonP χ β) l (fun V ↦ χ (walkVal g V)) V *
        spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) :=
    integral_condList SU2Group hw hpos l hF hy hyfree
  have h2 : |∫ V, χ (walkVal g V) *
        condList SU2Group (wilsonP χ β) l (fun V ↦ χ (walkVal g V)) V *
        spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)| ≤
      ∫ V, (2 * ∏ e ∈ T, linkLev β e V) *
        |condList SU2Group (wilsonP χ β) l (fun V ↦ χ (walkVal g V)) V| *
        spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) :=
    su2_abs_integral_walk_le_levels hM hβ hT hnd hTg hy
      fun e he V x ↦ hyfree e (hTl e he) V x
  have hkey : ∫ V, condList SU2Group (wilsonP χ β) l (fun V ↦ χ (walkVal g V)) V *
        condList SU2Group (wilsonP χ β) l (fun V ↦ χ (walkVal g V)) V *
        spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) ≤
      ∫ V, 2 * (∏ e ∈ T, linkLev β e V) *
        |condList SU2Group (wilsonP χ β) l (fun V ↦ χ (walkVal g V)) V| *
        spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) := by
    rw [← h1]
    exact (le_abs_self _).trans h2
  exact integral_sq_le_of_abs_le (sliceHaar3D SU2Group M)
    (continuous_spatW SU2Group hw) (spatW_wilsonP_nonneg β) hy
    (continuous_finsetProd T fun e _ ↦ continuous_linkLev hM hβ e) hkey

/-- **The mean square of the mean of a walk from a line of the level.** With the hypotheses of
`su2_integral_condList_walk_sq_le`, a non-empty `T` and a line
`spinLevel 1 κ ^ (2 card T) ≤ a + b (κ spinLevel 1 κ)` on `0 ≤ κ ≤ 4 β`. -/
theorem su2_integral_condList_walk_sq_le_of_line (hM : ∀ a, 2 ∣ M a) {β : ℝ} (hβ : 0 ≤ β)
    {T : Finset (Link3D M)} (hT : MutuallyFree T) (hTne : T.Nonempty)
    {g : List (Link3D M × Bool)} (hnd : (g.map Prod.fst).Nodup)
    (hTg : ∀ e ∈ T, e ∈ g.map Prod.fst) (l : List (Link3D M)) (hTl : ∀ e ∈ T, e ∈ l)
    {a b : ℝ} (hline : ∀ κ : ℝ, 0 ≤ κ → κ ≤ 4 * β →
      spinLevel 1 κ ^ (2 * T.card) ≤ a + b * (κ * spinLevel 1 κ)) :
    ∫ V, condList SU2Group (wilsonP χ β) l (fun V ↦ χ (walkVal g V)) V ^ 2 *
        spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) ≤
      4 * (a * ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) +
        b * β / (2 * T.card) * ∑ e ∈ T,
          ∫ V, (∑ p ∈ starSet e, χ (plaquetteHolonomy3D V p)) *
            spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) :=
  (su2_integral_condList_walk_sq_le hM hβ hT hnd hTg l hTl).trans
    (mul_le_mul_of_nonneg_left (integral_prod_linkLev_sq_le hM hβ hTne hline)
      (by norm_num))

/-- **The mean square of the mean of a walk from a line of the level and a ceiling of the mean
of a square.** With the hypotheses of `su2_integral_condList_walk_sq_le_of_line`, `b ≥ 0`, and
a number `π ≥ 0` with `∫ χ(hol p) W ≤ π ∫ W` for every square `p`: the integral is at most
`4 (a + 2 b β π) ∫ W`. -/
theorem su2_integral_condList_walk_sq_le_of_square_mean (hM : ∀ a, 2 ∣ M a) {β : ℝ}
    (hβ : 0 ≤ β) {T : Finset (Link3D M)} (hT : MutuallyFree T) (hTne : T.Nonempty)
    {g : List (Link3D M × Bool)} (hnd : (g.map Prod.fst).Nodup)
    (hTg : ∀ e ∈ T, e ∈ g.map Prod.fst) (l : List (Link3D M)) (hTl : ∀ e ∈ T, e ∈ l)
    {a b π : ℝ} (hb : 0 ≤ b) (hπ0 : 0 ≤ π)
    (hline : ∀ κ : ℝ, 0 ≤ κ → κ ≤ 4 * β →
      spinLevel 1 κ ^ (2 * T.card) ≤ a + b * (κ * spinLevel 1 κ))
    (hπ : ∀ p : Plaquette3D M,
      ∫ V, χ (plaquetteHolonomy3D V p) * spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group M) ≤
        π * ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) :
    ∫ V, condList SU2Group (wilsonP χ β) l (fun V ↦ χ (walkVal g V)) V ^ 2 *
        spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) ≤
      4 * (a + 2 * b * β * π) *
        ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) := by
  have hn : T.card ≠ 0 := Finset.card_ne_zero.mpr hTne
  have hn0 : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hZ0 : 0 ≤ ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) :=
    integral_nonneg fun V ↦ spatW_wilsonP_nonneg β V
  have hχp : ∀ p : Plaquette3D M, Continuous fun V : Link3D M → SU2Group ↦
      χ (plaquetteHolonomy3D V p) := fun p ↦
    (continuous_charPlaq SU2Group su2FundRep).comp (continuous_plaquetteHolonomy3D SU2Group p)
  -- the squares at one link
  have hsq : ∀ e ∈ T, ∫ V, (∑ p ∈ starSet e, χ (plaquetteHolonomy3D V p)) *
        spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) ≤
      4 * (π * ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) := by
    intro e _
    have e1 : (fun V : Link3D M → SU2Group ↦ (∑ p ∈ starSet e, χ (plaquetteHolonomy3D V p)) *
        spatW SU2Group (wilsonP χ β) V) = fun V ↦
        ∑ p ∈ starSet e, χ (plaquetteHolonomy3D V p) * spatW SU2Group (wilsonP χ β) V :=
      funext fun V ↦ Finset.sum_mul _ _ _
    have hI : ∀ p ∈ starSet e, Integrable (fun V : Link3D M → SU2Group ↦
        χ (plaquetteHolonomy3D V p) * spatW SU2Group (wilsonP χ β) V)
        (sliceHaar3D SU2Group M) := fun p _ ↦ integrable_mul_spatW β (hχp p)
    have hc : ((starSet e).card : ℝ) ≤ 4 := by exact_mod_cast card_starSet_le e
    rw [e1, integral_finsetSum (starSet e) hI]
    calc ∑ p ∈ starSet e, ∫ V, χ (plaquetteHolonomy3D V p) * spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group M)
        ≤ ∑ _p ∈ starSet e,
            π * ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) :=
          Finset.sum_le_sum fun p _ ↦ hπ p
      _ = (starSet e).card *
            (π * ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 4 * (π * ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) :=
          mul_le_mul_of_nonneg_right hc (mul_nonneg hπ0 hZ0)
  have hall : ∑ e ∈ T, ∫ V, (∑ p ∈ starSet e, χ (plaquetteHolonomy3D V p)) *
        spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) ≤
      T.card * (4 * (π * ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M))) := by
    calc ∑ e ∈ T, ∫ V, (∑ p ∈ starSet e, χ (plaquetteHolonomy3D V p)) *
          spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)
        ≤ ∑ _e ∈ T,
            4 * (π * ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) :=
          Finset.sum_le_sum hsq
      _ = T.card *
            (4 * (π * ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hcoef : 0 ≤ b * β / (2 * T.card) :=
    div_nonneg (mul_nonneg hb hβ) (by linarith)
  have h := su2_integral_condList_walk_sq_le_of_line hM hβ hT hTne hnd hTg l hTl hline
  have h5 := mul_le_mul_of_nonneg_left hall hcoef
  have e5 : b * β / (2 * T.card) * (T.card *
      (4 * (π * ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)))) =
      2 * b * β * π * ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) := by
    have e6 : b * β / (2 * T.card) * (T.card *
        (4 * (π * ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)))) =
        (T.card : ℝ) * (T.card : ℝ)⁻¹ *
          (2 * b * β * π * ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) := by
      ring
    rw [e6, mul_inv_cancel₀ hn0.ne', one_mul]
  rw [e5] at h5
  calc ∫ V, condList SU2Group (wilsonP χ β) l (fun V ↦ χ (walkVal g V)) V ^ 2 *
        spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)
      ≤ 4 * (a * ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) +
        b * β / (2 * T.card) * ∑ e ∈ T,
          ∫ V, (∑ p ∈ starSet e, χ (plaquetteHolonomy3D V p)) *
            spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) := h
    _ ≤ 4 * (a * ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) +
        2 * b * β * π * ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) := by
        linarith
    _ = 4 * (a + 2 * b * β * π) *
        ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) := by ring

end Mean

end

end Aperanton.MeanSquareOfTheMeanOfAWalkOverFreeLinks4D
