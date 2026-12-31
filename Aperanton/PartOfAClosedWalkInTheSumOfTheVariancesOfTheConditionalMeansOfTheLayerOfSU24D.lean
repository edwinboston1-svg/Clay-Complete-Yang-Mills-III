/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SectorOfAnyClosedWalkThroughDifferentSitesInTheSpinExpansionOfTheLayerOfSU24D
import Aperanton.SecondRungOfSU2FromTheNearPairsOfTheOtherChoicesAndTheirConditionalMeans4D

/-!
# The part of a closed walk in the sum of the variances of the conditional means of the layer of
# SU(2): the functions of a choice of spins with a sector of rank one are multiples of one function

WHAT IT BINDS. The index set `Idx`, the coefficients `cf` and the functions `ft` of the spin
expansion of the cut layer of SU(2) (root 2261); `restCoef`, the coefficients of the rest (root
2473); `suppList`, the links of an index with a spin above zero, and the sum of the variances
of the conditional means of root 2476; `wcov`, the covariance form under a weight (root 2430);
`condList`, the mean over the links of a list, the other links given (root 1997); the sector of
a closed walk of any length (`sector_closed_walk`).

WHAT IT PROVES.
* `exists_coef_of_rank_one`: THE FUNCTIONS OF A KERNEL OF RANK ONE. If
  `∑ k, φ k x * φ k y = s * (ψ x * ψ y)` at every `x`, `y`, with `0 ≤ s`, there are numbers
  `c k` with `φ k = c k * ψ` and `∑ k, c k ^ 2 ≤ s`.
* `wcov_const_mul_self`, `wcov_self_le_of_abs_le`: the covariance form of `c f` with itself is
  `c²` times that of `f`; for `|f| ≤ c₀` at every point it is at most `c₀² q²`, `q` the
  integral of the weight.
* `condList_const_mul`: the mean over the links of a list of `c X` is `c` times that of `X`.
* `sum_ft_fibre`, `exists_coef_ft_of_sector`: for a choice `J` of spins, the sum over the
  entries and the two parts of `ft V * ft W` is the sector of `J`; if the sector is
  `s ψ(V) ψ(W)` every function of the choice is a multiple of `ψ`, the squares of the
  multipliers summing to at most `s`.
* `sum_fibre_wcov_condList_le`: THE PART OF A CHOICE. If the sector of `J` is `s ψ(V) ψ(W)` and
  the mean of `ψ` over a list `l` is at most `c₀` in absolute value at every field, the sum over
  the functions of the choice of the covariance forms of their means over `l` is at most
  `s c₀² q²`.
* `mem_filter_toList_univ`, `prod_eq_pow_length_of_nodup`: on a finite type, a member is in
  the list of the members where a function to the booleans is true exactly when the function
  is true at it; the product of a function that is `c` at the members of a list with no
  repetition and one at every other member is `c` to the length of the list.
* On the slice of side four: `suppOf`, `suppList_mk`, `nodup_suppOf`, `mem_suppOf`;
  `restCoef_le_cf`; `sum_fibre_restCoef_le`: the part of a choice in the sum of root 2476 is at
  most the product of the coefficients of its spins times `s c₀² q²`.
* `walkChoice`, `prod_cutCoef_walkChoice`, `mem_suppOf_walkChoice`,
  `walk_part_of_variances_le`: THE PART OF A CLOSED WALK. For a closed walk `g` of `n` steps
  through different sites and with no link twice, if the mean of its character over its links
  is at most `c₀` in absolute value at every field, the part of its choice in the sum of root
  2476 is at most `t ^ n c₀² q²`, `t` the level of the spin one half.

THE PROOF. For the kernel of rank one: at a point `x₀` with `ψ x₀ ≠ 0` the sum over `k` of the
squares of `φ k y * ψ x₀ - φ k x₀ * ψ y` is `s (ψ x₀² ψ y² - 2 ψ x₀² ψ y² + ψ y² ψ x₀²) = 0`.
The mean over a list and the covariance form are linear in the function, so the part of the
choice is `∑ c k ^ 2` times the covariance form of the mean of `ψ` with itself. For a walk the
sector is `2 ^ (-n)` times the product of the characters and the product of the coefficients of
the spins is `(2 t) ^ n`.

THE CONSTANT AT THE VALUES ITS HYPOTHESES FORCE: `t ^ n c₀²`. At `t = 0.235263` and six steps
`t ^ 6 = 1.6956e-4`; with the ceiling `c₀ = 0.2888` of a walk round two squares of one plane
the part of one walk is `1.414e-5` and that of the 384 such walks of the slice of side four
`0.00543`, of the `0.078` that root 2476 admits for the whole sum.

THE CONTROLS. A choice of a walk of four links is one of the 240 of root 2473: its coefficient
in the rest is zero and the statement reads `0 ≤ t ^ 4 c₀² q²`. With `c₀` the ceiling two of
the character the statement is `t ^ n 4 q²`, the bound with no mean taken. `ψ = 0`: every
function of the choice is zero and the multipliers are zero.

THE FIELD IT WORKS TOWARDS. The second rung of SU(2) from the start `1/10`
(`su2_second_rung_from_tenth_of_near_and_means`, root 2476): its second sum, over the choices of
spins, of the coefficient times the covariance form of the mean of the function over the links
of its spins above zero. For every closed walk through different sites a ceiling of the mean of
the character of the walk over its links now bounds the part of its choice.

Entered on the fast path (the order of 2026-12-22): the probe and its forged claim are owed.
-/

set_option autoImplicit false

open MeasureTheory

namespace Aperanton.ChoiceWithASectorOfRankOne4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.BondMoveDecimation4D (Plane4 spatW continuous_spatW)
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.CentredTotalsOfASliceAreASumOfSquaresOverAnExpansionOfTheLayer4D (wint
  wint_const_mul wint_mono)
open Aperanton.CentredFormFromNearPairsAndConditionalMeans4D (wcov)
open Aperanton.PairsWithNoCommonLinkPaidByConditionalMeans4D (wcov_self_nonneg)
open Aperanton.SquareOfTheSlice4D (condList listInt listInt_const_mul continuous_condList)
open Aperanton.SquareMeanOfSU2OnTheSlice4D (continuous_wilsonP)
open Aperanton.SpinsOfSU2OnTheLattice4D (spinChar spinLevel)
open Aperanton.LayerOfSU2WithItsWeightCutAtASpin4D (cutCoef cutCoef_zero linkArg)
open Aperanton.SpinExpansionOfTheCutLayerOfSU2
open Aperanton.CentredQuantityAtARaisedTimeCoupling4D (cf_nonneg cutCoef_nonneg)
open Aperanton.CutLayerLessTheFourLinkWalks4D (walkJ restCoef restCoef_of_walk
  restCoef_of_not_walk)
open Aperanton.SecondRungFromNearPairsAndMeans4D (suppList)
open Aperanton.SectorOfAClosedWalkOfAnyLength4D (sector_closed_walk)
open Aperanton.CharactersOfClosedWalksAreEigenfunctionsOfTheLayerOfSU2OnTheSlice4D (stepSrc
  Chained)
open Aperanton.WalksOfEverySpinOfSU2OnTheSlice4D (walkVal continuous_walkVal)

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep

/-! ## Section 1. The functions of a kernel of rank one -/

/-- **The functions of a kernel of rank one are multiples of one function.** -/
theorem exists_coef_of_rank_one {κ X : Type*} [Fintype κ] (φ : κ → X → ℝ) (ψ : X → ℝ) {s : ℝ}
    (hs : 0 ≤ s) (h : ∀ x y, ∑ k, φ k x * φ k y = s * (ψ x * ψ y)) :
    ∃ c : κ → ℝ, (∀ k x, φ k x = c k * ψ x) ∧ ∑ k, c k ^ 2 ≤ s := by
  by_cases hψ : ∀ x, ψ x = 0
  · refine ⟨fun _ ↦ 0, fun k x ↦ ?_, ?_⟩
    · have h0 : ∑ j, φ j x * φ j x = 0 := by rw [h x x, hψ x, mul_zero, mul_zero]
      have hk := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (φ j x)).mp h0 k
        (Finset.mem_univ k)
      have hz : φ k x = 0 := mul_self_eq_zero.mp hk
      simpa using hz
    · have hz : ∑ _k : κ, (0 : ℝ) ^ 2 ≤ s := by simpa using hs
      exact hz
  · obtain ⟨x₀, hx₀⟩ := not_forall.mp hψ
    refine ⟨fun k ↦ φ k x₀ / ψ x₀, fun k y ↦ ?_, ?_⟩
    · have e : ∀ j, (φ j y * ψ x₀ - φ j x₀ * ψ y) ^ 2 =
          ψ x₀ ^ 2 * (φ j y * φ j y) - 2 * (ψ x₀ * ψ y) * (φ j y * φ j x₀) +
            ψ y ^ 2 * (φ j x₀ * φ j x₀) := fun j ↦ by ring
      have hsum : ∑ j, (φ j y * ψ x₀ - φ j x₀ * ψ y) ^ 2 = 0 := by
        simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h y y,
          h y x₀, h x₀ x₀]
        ring
      have hk := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        sq_nonneg (φ j y * ψ x₀ - φ j x₀ * ψ y)).mp hsum k (Finset.mem_univ k)
      have hk' : φ k y * ψ x₀ = φ k x₀ * ψ y :=
        sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp hk)
      have hfin : φ k y = φ k x₀ / ψ x₀ * ψ y := by
        rw [div_mul_eq_mul_div, eq_div_iff hx₀]
        exact hk'
      exact hfin
    · have e : ∀ k, (φ k x₀ / ψ x₀) ^ 2 = φ k x₀ * φ k x₀ / ψ x₀ ^ 2 := fun k ↦ by
        rw [div_pow, sq (φ k x₀)]
      have hsum : ∑ k, (φ k x₀ / ψ x₀) ^ 2 = s := by
        simp only [e]
        rw [← Finset.sum_div, h x₀ x₀, sq, mul_div_assoc, div_self (mul_ne_zero hx₀ hx₀),
          mul_one]
      exact hsum.le

/-! ## Section 2. The covariance form under a weight -/

/-- The covariance form of a multiple of a function with itself. -/
theorem wcov_const_mul_self {X : Type*} [MeasurableSpace X] (μ : Measure X) (ρ f : X → ℝ)
    (c : ℝ) :
    wcov μ ρ (fun x ↦ c * f x) (fun x ↦ c * f x) = c ^ 2 * wcov μ ρ f f := by
  have e : (fun x ↦ c * f x * (c * f x)) = fun x ↦ c ^ 2 * (f x * f x) := by
    funext x
    ring
  simp only [wcov]
  rw [e, wint_const_mul μ ρ (c ^ 2), wint_const_mul μ ρ c]
  ring

section Weight

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsFiniteMeasure μ]

/-- The covariance form of a continuous function with itself under a weight `ρ ≥ 0` is at most
the square of a ceiling of the function times the square of the integral of the weight. -/
theorem wcov_self_le_of_abs_le {ρ : X → ℝ} (hρ : Continuous ρ) (hρ0 : ∀ x, 0 ≤ ρ x)
    {f : X → ℝ} (hf : Continuous f) {c : ℝ} (hc : ∀ x, |f x| ≤ c) :
    wcov μ ρ f f ≤ c ^ 2 * (∫ x, ρ x ∂μ) ^ 2 := by
  have hq : 0 ≤ ∫ x, ρ x ∂μ := integral_nonneg hρ0
  have h1 : wint μ ρ (fun x ↦ f x * f x) ≤ wint μ ρ (fun _ ↦ c ^ 2) :=
    wint_mono μ hρ hρ0 (hf.mul hf) continuous_const fun x ↦ by
      rw [← abs_mul_abs_self (f x), ← sq]
      exact pow_le_pow_left₀ (abs_nonneg _) (hc x) 2
  have h2 : wint μ ρ (fun _ ↦ c ^ 2) = c ^ 2 * ∫ x, ρ x ∂μ := by
    unfold wint
    rw [integral_mul_const, mul_comm]
  rw [h2] at h1
  have h3 := mul_le_mul_of_nonneg_left h1 hq
  have h4 := mul_self_nonneg (wint μ ρ f)
  simp only [wcov]
  nlinarith [h3, h4]

end Weight

/-! ## Section 3. The functions of a choice of spins -/

section Slice

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

/-- The mean over the links of a list of a multiple of a function. -/
theorem condList_const_mul (w : Plane4 → SU2Group → ℝ) (l : List (Link3D M)) (c : ℝ)
    (X : (Link3D M → SU2Group) → ℝ) (V : Link3D M → SU2Group) :
    condList SU2Group w l (fun U ↦ c * X U) V = c * condList SU2Group w l X V := by
  have e : (fun U : Link3D M → SU2Group ↦ c * X U * spatW SU2Group w U) =
      fun U ↦ c * (X U * spatW SU2Group w U) := by
    funext U
    ring
  unfold condList
  rw [e, listInt_const_mul SU2Group l c (fun U ↦ X U * spatW SU2Group w U) V, mul_div_assoc]

/-- The sum over the entries and the two parts of the products of the functions of a choice of
spins is the sector of the choice. -/
theorem sum_ft_fibre {N : ℕ} (J : Link3D M → Fin (N + 1)) (V W : Link3D M → SU2Group) :
    ∑ k : (∀ e : Link3D M, Fin ((J e : ℕ) + 1) × Fin ((J e : ℕ) + 1)) × Bool,
        ft (⟨J, k⟩ : Idx M N) V * ft (⟨J, k⟩ : Idx M N) W =
      ∫ τ, ∏ e : Link3D M, spinChar (J e) (linkArg τ V W e) ∂(siteHaar3D SU2Group M) := by
  rw [integral_prod_spinChar_eq_sum (fun e ↦ ((J e : Fin (N + 1)) : ℕ)) V W,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Fintype.sum_bool, ft_mk_true, ft_mk_true, ft_mk_false, ft_mk_false]
  ring

/-- **The functions of a choice whose sector has rank one** are multiples of one function. -/
theorem exists_coef_ft_of_sector {N : ℕ} (J : Link3D M → Fin (N + 1))
    (ψ : (Link3D M → SU2Group) → ℝ) {s : ℝ} (hs : 0 ≤ s)
    (hsec : ∀ V W : Link3D M → SU2Group,
      ∫ τ, ∏ e : Link3D M, spinChar (J e) (linkArg τ V W e) ∂(siteHaar3D SU2Group M) =
        s * (ψ V * ψ W)) :
    ∃ c : ((∀ e : Link3D M, Fin ((J e : ℕ) + 1) × Fin ((J e : ℕ) + 1)) × Bool) → ℝ,
      (∀ k V, ft (⟨J, k⟩ : Idx M N) V = c k * ψ V) ∧ ∑ k, c k ^ 2 ≤ s :=
  exists_coef_of_rank_one (fun k V ↦ ft (⟨J, k⟩ : Idx M N) V) ψ hs fun V W ↦
    (sum_ft_fibre J V W).trans (hsec V W)

/-- **The part of a choice whose sector has rank one** in the sum of the covariance forms of
the means over a list. -/
theorem sum_fibre_wcov_condList_le {w : Plane4 → SU2Group → ℝ} (hw : ∀ p, Continuous (w p))
    (hpos : ∀ p g, 0 < w p g) {N : ℕ} (J : Link3D M → Fin (N + 1))
    {ψ : (Link3D M → SU2Group) → ℝ} (hψ : Continuous ψ) {s c₀ : ℝ} (hs : 0 ≤ s)
    (hsec : ∀ V W : Link3D M → SU2Group,
      ∫ τ, ∏ e : Link3D M, spinChar (J e) (linkArg τ V W e) ∂(siteHaar3D SU2Group M) =
        s * (ψ V * ψ W))
    (l : List (Link3D M)) (hc : ∀ V, |condList SU2Group w l ψ V| ≤ c₀) :
    ∑ k : (∀ e : Link3D M, Fin ((J e : ℕ) + 1) × Fin ((J e : ℕ) + 1)) × Bool,
        wcov (sliceHaar3D SU2Group M) (spatW SU2Group w)
          (condList SU2Group w l (ft (⟨J, k⟩ : Idx M N)))
          (condList SU2Group w l (ft (⟨J, k⟩ : Idx M N))) ≤
      s * c₀ ^ 2 * (∫ V, spatW SU2Group w V ∂(sliceHaar3D SU2Group M)) ^ 2 := by
  obtain ⟨c, hft, hc2⟩ := exists_coef_ft_of_sector J ψ hs hsec
  have hρ : Continuous (spatW SU2Group w : (Link3D M → SU2Group) → ℝ) :=
    continuous_spatW SU2Group hw
  have hρ0 : ∀ V : Link3D M → SU2Group, 0 ≤ spatW SU2Group w V := fun V ↦ by
    unfold spatW
    exact Finset.prod_nonneg fun _ _ ↦ (hpos _ _).le
  have hcont : Continuous fun V : Link3D M → SU2Group ↦ condList SU2Group w l ψ V :=
    continuous_condList SU2Group hw hpos l hψ
  have hbase := wcov_self_le_of_abs_le (sliceHaar3D SU2Group M) hρ hρ0 hcont hc
  have hbase0 := wcov_self_nonneg (sliceHaar3D SU2Group M) hρ hρ0 hcont
  have hk : ∀ k : (∀ e : Link3D M, Fin ((J e : ℕ) + 1) × Fin ((J e : ℕ) + 1)) × Bool,
      wcov (sliceHaar3D SU2Group M) (spatW SU2Group w)
          (condList SU2Group w l (ft (⟨J, k⟩ : Idx M N)))
          (condList SU2Group w l (ft (⟨J, k⟩ : Idx M N))) =
        c k ^ 2 * wcov (sliceHaar3D SU2Group M) (spatW SU2Group w)
          (fun V ↦ condList SU2Group w l ψ V) (fun V ↦ condList SU2Group w l ψ V) := fun k ↦ by
    have e1 : ft (⟨J, k⟩ : Idx M N) = fun V ↦ c k * ψ V := funext (hft k)
    have e2 : condList SU2Group w l (ft (⟨J, k⟩ : Idx M N)) =
        fun V ↦ c k * condList SU2Group w l ψ V := by
      funext V
      rw [e1]
      exact condList_const_mul w l (c k) ψ V
    rw [e2]
    exact wcov_const_mul_self (sliceHaar3D SU2Group M) (spatW SU2Group w)
      (fun V ↦ condList SU2Group w l ψ V) (c k)
  simp only [hk]
  rw [← Finset.sum_mul]
  exact (mul_le_mul_of_nonneg_right hc2 hbase0).trans
    ((mul_le_mul_of_nonneg_left hbase hs).trans (le_of_eq (by ring)))

end Slice

/-! ## Section 4. Two statements on a finite type -/

/-- A member of a finite type is in the list of the members where a function to the booleans is
true exactly when the function is true at it. -/
theorem mem_filter_toList_univ {α : Type*} [Fintype α] (p : α → Bool) (a : α) :
    a ∈ (Finset.univ : Finset α).toList.filter p ↔ p a = true := by
  rw [List.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_toList.mpr (Finset.mem_univ a), h⟩⟩

/-- The product over a finite type of a function that is `c` at the members of a list with no
repetition and one at every other member is the power of `c` at the length of the list. -/
theorem prod_eq_pow_length_of_nodup {α : Type*} [Fintype α] {l : List α}
    (hl : l.Nodup) (f : α → ℝ) (c : ℝ) (h1 : ∀ a ∈ l, f a = c) (h0 : ∀ a, a ∉ l → f a = 1) :
    ∏ a : α, f a = c ^ l.length := by
  classical
  have hsub : ∏ a ∈ l.toFinset, f a = ∏ a : α, f a :=
    Finset.prod_subset (Finset.subset_univ _) fun a _ ha ↦
      h0 a fun hm ↦ ha (List.mem_toFinset.mpr hm)
  have hone : ∏ a ∈ l.toFinset, f a = ∏ _a ∈ l.toFinset, c :=
    Finset.prod_congr rfl fun a ha ↦ h1 a (List.mem_toFinset.mp ha)
  rw [← hsub, hone, Finset.prod_const, List.toFinset_card_of_nodup hl]

/-! ## Section 5. The slice of side four: the part of a choice and of a closed walk in the sum
of root 2476 -/

local notation "M4" => (fun _ : Fin 3 ↦ 2 * 2)

/-- The links where a choice of spins is above zero. -/
def suppOf {N : ℕ} (J : Link3D M4 → Fin (N + 1 + 1)) : List (Link3D M4) :=
  (Finset.univ : Finset (Link3D M4)).toList.filter fun e ↦ decide ((J e : ℕ) ≠ 0)

theorem suppList_mk {N : ℕ} (J : Link3D M4 → Fin (N + 1 + 1))
    (k : (∀ e : Link3D M4, Fin ((J e : ℕ) + 1) × Fin ((J e : ℕ) + 1)) × Bool) :
    suppList (⟨J, k⟩ : Idx M4 (N + 1)) = suppOf J := rfl

theorem nodup_suppOf {N : ℕ} (J : Link3D M4 → Fin (N + 1 + 1)) : (suppOf J).Nodup :=
  (Finset.nodup_toList _).filter _

theorem mem_suppOf {N : ℕ} {J : Link3D M4 → Fin (N + 1 + 1)} {e : Link3D M4} :
    e ∈ suppOf J ↔ (J e : ℕ) ≠ 0 :=
  (mem_filter_toList_univ (fun e : Link3D M4 ↦ decide ((J e : ℕ) ≠ 0)) e).trans
    ⟨of_decide_eq_true, decide_eq_true⟩

/-- The coefficient of the rest is at most the coefficient of the expansion. -/
theorem restCoef_le_cf {κ : ℝ} (hκ : 0 ≤ κ) (N : ℕ) (i : Idx M4 (N + 1)) :
    restCoef κ N i ≤ cf κ i := by
  by_cases h : i.1 ∈ Set.range (walkJ N)
  · rw [restCoef_of_walk h]
    exact cf_nonneg hκ i
  · exact (restCoef_of_not_walk h).le

/-- **The part of a choice whose sector has rank one in the sum of root 2476.** -/
theorem sum_fibre_restCoef_le {β : ℝ} (hβ : 0 ≤ β) {N : ℕ} (J : Link3D M4 → Fin (N + 1 + 1))
    {ψ : (Link3D M4 → SU2Group) → ℝ} (hψ : Continuous ψ) {s c₀ : ℝ} (hs : 0 ≤ s)
    (hsec : ∀ V W : Link3D M4 → SU2Group,
      ∫ τ, ∏ e : Link3D M4, spinChar (J e) (linkArg τ V W e) ∂(siteHaar3D SU2Group M4) =
        s * (ψ V * ψ W))
    (hc : ∀ V, |condList SU2Group (wilsonP χ β) (suppOf J) ψ V| ≤ c₀) :
    ∑ k : (∀ e : Link3D M4, Fin ((J e : ℕ) + 1) × Fin ((J e : ℕ) + 1)) × Bool,
        restCoef β N (⟨J, k⟩ : Idx M4 (N + 1)) *
          wcov (sliceHaar3D SU2Group M4) (spatW SU2Group (wilsonP χ β))
            (condList SU2Group (wilsonP χ β) (suppList (⟨J, k⟩ : Idx M4 (N + 1)))
              (ft (⟨J, k⟩ : Idx M4 (N + 1))))
            (condList SU2Group (wilsonP χ β) (suppList (⟨J, k⟩ : Idx M4 (N + 1)))
              (ft (⟨J, k⟩ : Idx M4 (N + 1)))) ≤
      (∏ e : Link3D M4, cutCoef (J e) β) *
        (s * c₀ ^ 2 *
          (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)) ^ 2) := by
  have hw : ∀ p, Continuous (wilsonP χ β p) := fun p ↦ continuous_wilsonP β p
  have hpos : ∀ p g, 0 < wilsonP χ β p g := fun _ _ ↦ Real.exp_pos _
  have hρ : Continuous (spatW SU2Group (wilsonP χ β) : (Link3D M4 → SU2Group) → ℝ) :=
    continuous_spatW SU2Group hw
  have hρ0 : ∀ V : Link3D M4 → SU2Group, 0 ≤ spatW SU2Group (wilsonP χ β) V := fun V ↦ by
    unfold spatW
    exact Finset.prod_nonneg fun _ _ ↦ (hpos _ _).le
  have hC : 0 ≤ ∏ e : Link3D M4, cutCoef (J e) β :=
    Finset.prod_nonneg fun e _ ↦ cutCoef_nonneg (J e) hβ
  have hsum := sum_fibre_wcov_condList_le hw hpos J hψ hs hsec (suppOf J) hc
  have hterm : ∀ k : (∀ e : Link3D M4, Fin ((J e : ℕ) + 1) × Fin ((J e : ℕ) + 1)) × Bool,
      restCoef β N (⟨J, k⟩ : Idx M4 (N + 1)) *
          wcov (sliceHaar3D SU2Group M4) (spatW SU2Group (wilsonP χ β))
            (condList SU2Group (wilsonP χ β) (suppList (⟨J, k⟩ : Idx M4 (N + 1)))
              (ft (⟨J, k⟩ : Idx M4 (N + 1))))
            (condList SU2Group (wilsonP χ β) (suppList (⟨J, k⟩ : Idx M4 (N + 1)))
              (ft (⟨J, k⟩ : Idx M4 (N + 1)))) ≤
        (∏ e : Link3D M4, cutCoef (J e) β) *
          wcov (sliceHaar3D SU2Group M4) (spatW SU2Group (wilsonP χ β))
            (condList SU2Group (wilsonP χ β) (suppOf J) (ft (⟨J, k⟩ : Idx M4 (N + 1))))
            (condList SU2Group (wilsonP χ β) (suppOf J) (ft (⟨J, k⟩ : Idx M4 (N + 1)))) :=
    fun k ↦ by
      rw [suppList_mk J k]
      exact mul_le_mul_of_nonneg_right (restCoef_le_cf hβ N (⟨J, k⟩ : Idx M4 (N + 1)))
        (wcov_self_nonneg (sliceHaar3D SU2Group M4) hρ hρ0
          (continuous_condList SU2Group hw hpos (suppOf J)
            (continuous_ft (⟨J, k⟩ : Idx M4 (N + 1)))))
  refine (Finset.sum_le_sum fun k _ ↦ hterm k).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left hsum hC

open Classical in
/-- The choice of spins of a walk: the spin one half on its links and the spin zero on every
other link. -/
def walkChoice (N : ℕ) (g : List (Link3D M4 × Bool)) (e : Link3D M4) : Fin (N + 1 + 1) :=
  if e ∈ g.map Prod.fst then ⟨1, by omega⟩ else ⟨0, by omega⟩

theorem walkChoice_val_of_mem {N : ℕ} {g : List (Link3D M4 × Bool)} {e : Link3D M4}
    (h : e ∈ g.map Prod.fst) : ((walkChoice N g e : Fin (N + 1 + 1)) : ℕ) = 1 := by
  have e1 : walkChoice N g e = (⟨1, by omega⟩ : Fin (N + 1 + 1)) := by
    unfold walkChoice
    exact ite_eq_left h
  exact congrArg Fin.val e1

theorem walkChoice_val_of_not_mem {N : ℕ} {g : List (Link3D M4 × Bool)} {e : Link3D M4}
    (h : e ∉ g.map Prod.fst) : ((walkChoice N g e : Fin (N + 1 + 1)) : ℕ) = 0 := by
  have e1 : walkChoice N g e = (⟨0, by omega⟩ : Fin (N + 1 + 1)) := by
    unfold walkChoice
    exact ite_eq_right h
  exact congrArg Fin.val e1

/-- The links where the choice of a walk is above zero are the links of the walk. -/
theorem mem_suppOf_walkChoice {N : ℕ} {g : List (Link3D M4 × Bool)} {e : Link3D M4} :
    e ∈ suppOf (walkChoice N g) ↔ e ∈ g.map Prod.fst := by
  rw [mem_suppOf]
  constructor
  · intro h
    by_contra hn
    exact h (walkChoice_val_of_not_mem hn)
  · intro h
    rw [walkChoice_val_of_mem h]
    exact one_ne_zero

/-- The coefficient of the choice of a walk with no link twice: the power of twice the level of
the spin one half at the number of its steps. -/
theorem prod_cutCoef_walkChoice (N : ℕ) (κ : ℝ) {g : List (Link3D M4 × Bool)}
    (hl : (g.map Prod.fst).Nodup) :
    ∏ e : Link3D M4, cutCoef (walkChoice N g e) κ = (2 * spinLevel 1 κ) ^ g.length := by
  have hcc : cutCoef 1 κ = 2 * spinLevel 1 κ := by
    unfold cutCoef
    norm_num
  have h := prod_eq_pow_length_of_nodup hl
    (fun e : Link3D M4 ↦ cutCoef (walkChoice N g e) κ) (2 * spinLevel 1 κ)
    (fun e he ↦ by
      show cutCoef (walkChoice N g e) κ = 2 * spinLevel 1 κ
      rw [walkChoice_val_of_mem he, hcc])
    (fun e he ↦ by
      show cutCoef (walkChoice N g e) κ = 1
      rw [walkChoice_val_of_not_mem he, cutCoef_zero])
  rw [List.length_map] at h
  exact h

/-- **The part of a closed walk through different sites in the sum of root 2476.** -/
theorem walk_part_of_variances_le {β : ℝ} (hβ : 0 ≤ β) (N : ℕ) {a : Site3D M4}
    {g : List (Link3D M4 × Bool)} (hne : g ≠ []) (h : Chained a g a)
    (hs : (g.map stepSrc).Nodup) (hl : (g.map Prod.fst).Nodup) {c₀ : ℝ}
    (hc : ∀ V, |condList SU2Group (wilsonP χ β) (suppOf (walkChoice N g))
      (fun U ↦ χ (walkVal g U)) V| ≤ c₀) :
    ∑ k : (∀ e : Link3D M4, Fin ((walkChoice N g e : ℕ) + 1) ×
          Fin ((walkChoice N g e : ℕ) + 1)) × Bool,
        restCoef β N (⟨walkChoice N g, k⟩ : Idx M4 (N + 1)) *
          wcov (sliceHaar3D SU2Group M4) (spatW SU2Group (wilsonP χ β))
            (condList SU2Group (wilsonP χ β)
              (suppList (⟨walkChoice N g, k⟩ : Idx M4 (N + 1)))
              (ft (⟨walkChoice N g, k⟩ : Idx M4 (N + 1))))
            (condList SU2Group (wilsonP χ β)
              (suppList (⟨walkChoice N g, k⟩ : Idx M4 (N + 1)))
              (ft (⟨walkChoice N g, k⟩ : Idx M4 (N + 1)))) ≤
      spinLevel 1 β ^ g.length * c₀ ^ 2 *
        (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)) ^ 2 := by
  have hψ : Continuous fun U : Link3D M4 → SU2Group ↦ χ (walkVal g U) :=
    (continuous_charPlaq SU2Group su2FundRep).comp (continuous_walkVal g)
  have h2 : (2 : ℝ) ^ g.length ≠ 0 := pow_ne_zero _ two_ne_zero
  have hs0 : (0 : ℝ) ≤ 1 / 2 ^ g.length := by positivity
  have hsec : ∀ V W : Link3D M4 → SU2Group,
      ∫ τ, ∏ e : Link3D M4, spinChar (walkChoice N g e) (linkArg τ V W e)
          ∂(siteHaar3D SU2Group M4) =
        1 / 2 ^ g.length * (χ (walkVal g V) * χ (walkVal g W)) := fun V W ↦ by
    rw [sector_closed_walk hne h hs hl (fun e ↦ ((walkChoice N g e : Fin (N + 1 + 1)) : ℕ))
      (fun e he ↦ walkChoice_val_of_mem he) (fun e he ↦ walkChoice_val_of_not_mem he) V W]
    ring
  have h1 := sum_fibre_restCoef_le hβ (walkChoice N g) hψ hs0 hsec hc
  rw [prod_cutCoef_walkChoice N β hl] at h1
  refine h1.trans (le_of_eq ?_)
  rw [mul_pow]
  calc (2 : ℝ) ^ g.length * spinLevel 1 β ^ g.length *
        (1 / 2 ^ g.length * c₀ ^ 2 *
          (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)) ^ 2) =
      (2 : ℝ) ^ g.length * (1 / 2 ^ g.length) * (spinLevel 1 β ^ g.length * c₀ ^ 2 *
        (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)) ^ 2) := by ring
    _ = spinLevel 1 β ^ g.length * c₀ ^ 2 *
        (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)) ^ 2 := by
      rw [mul_one_div_cancel h2, one_mul]

end

end Aperanton.ChoiceWithASectorOfRankOne4D
