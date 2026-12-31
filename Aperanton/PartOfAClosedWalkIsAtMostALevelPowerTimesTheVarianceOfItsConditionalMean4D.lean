/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.PartOfAClosedWalkInTheSumOfTheVariancesOfTheConditionalMeansOfTheLayerOfSU24D

/-!
# The part of a closed walk in the sum of the conditional means is at most a power of the level
# times the covariance form of the mean of its character over its own links

WHAT IT BINDS. The index set `Idx`, the functions `ft` of the spin expansion of the cut layer of
SU(2) (root 2261); `restCoef` (root 2473); `suppList` and the sum of the conditional means of
root 2476; `wcov`, the covariance form under a weight (root 2430); `wint`, the integral under a
weight; `condList`, the mean over the links of a list, the other links given (root 1997); the
statements of root 2633 on a choice whose sector has rank one and on the choice of a walk.

WHAT IT PROVES.
* `wcov_self_le_mul_wint_sq`: the covariance form of a function with itself is at most the
  integral of the weight times the integral under the weight of the square of the function.
* `sum_idx_eq_sum_fibre`: a sum over the indices of the expansion is the sum over the choices of
  spins of the sums over the indices of each choice.
* `sum_fibre_wcov_condList_le_wcov`: THE PART OF A CHOICE, IN THE MEAN. If the sector of a
  choice is `s ψ(V) ψ(W)`, the sum over the functions of the choice of the covariance forms of
  their means over a list `l` is at most `s` times the covariance form of the mean of `ψ` over
  `l` with itself. No ceiling of that mean is taken.
* On the slice of side four: `choicePart β N J`, the part of the choice `J` in the sum of the
  conditional means of root 2476; `sum_restCoef_wcov_eq_sum_choicePart`: that sum is the sum
  over the choices of their parts; `choicePart_nonneg`; `choicePart_of_walkJ`: the part of the
  choice of a walk of four links of root 2473 is zero; `choicePart_le_of_sector`: the part of a
  choice with a sector of rank one is at most the product of the coefficients of its spins
  times `s` times the covariance form of the mean of `ψ` over the links where the choice is
  above zero.
* `two_mul_pow_mul_one_div`, `choicePart_walkChoice_le_wcov`,
  `choicePart_walkChoice_le_second_moment`, `choicePart_walkChoice_le`: THE PART OF A CLOSED
  WALK, IN THE MEAN. For a closed walk `g` of `n ≥ 1` steps through different sites and with no
  link twice, with `m_g` the mean of the character of `g` over the links of `g`, the other
  links given: the part of the choice of `g` is at most `t ^ n wcov(m_g, m_g)`, at most
  `t ^ n q ∫ ρ m_g²`, and, where `|m_g| ≤ c₀` at every field, at most `t ^ n c₀² q²` (the
  statement of root 2633, on `choicePart`); `t` the level of the spin one half, `ρ` the weight
  of the slice and `q` its integral.

THE PROOF. The functions of a choice with the sector `s ψ ψ` are `c k ψ` with `∑ c k ² ≤ s`
(root 2633); the mean over a list and the covariance form are linear and quadratic in the
multiplier, so the part is `∑ c k ²` times the covariance form of the mean of `ψ`. The
coefficient of the rest is at most the product of the coefficients of the spins. For a walk the
sector is `2 ^ (-n)` times the product of the characters (root 2491) and the product of the
coefficients is `(2 t) ^ n`.

THE CONSTANT AT THE VALUES ITS HYPOTHESES FORCE: `t ^ n`, with no further factor. At
`t = 0.235263` (`β = 0.48891`) and six steps it is `1.6956e-4`. The readings of
`proofplan_1219/ro/hex/READINGS.md`, section 12 (sampling under the law of the slice; no
statement of the library): the second moment of the mean of a walk of six links over its six
links reads `0.0128 q`, with which the sum over the 2560 walks of six links of `t ^ 6 q ∫ ρ m²`
reads `0.0056 q²`, of the `0.078 q²` that root 2476 admits for the whole sum.

THE CONTROLS. With `|m_g| ≤ c₀` at every field the covariance form is at most `c₀² q²` and the
bound is that of root 2633. For a walk of four links the part is zero and the bound reads
`0 ≤ t ^ 4 wcov(m_g, m_g)`. For `ψ = 0` both sides are zero.

THE FIELD IT WORKS TOWARDS. The second rung of SU(2) from the start `1/10`
(`su2_second_rung_from_tenth_of_near_and_means`, root 2476): its hypothesis on the sum of the
conditional means. That sum is here the sum over the choices of spins of their parts, and the
part of every closed walk through different sites is bounded by the second moment, under the
law of the slice, of one function: the mean of the character of the walk over its own links.

Entered on the fast path (the order of 2026-12-22): the probe and its forged claim are owed.
-/

set_option autoImplicit false

open MeasureTheory

namespace Aperanton.PartOfAWalkInTheMean4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.BondMoveDecimation4D (Plane4 spatW continuous_spatW)
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.CentredTotalsOfASliceAreASumOfSquaresOverAnExpansionOfTheLayer4D (wint)
open Aperanton.CentredFormFromNearPairsAndConditionalMeans4D (wcov)
open Aperanton.PairsWithNoCommonLinkPaidByConditionalMeans4D (wcov_self_nonneg)
open Aperanton.SquareOfTheSlice4D (condList continuous_condList)
open Aperanton.SquareMeanOfSU2OnTheSlice4D (continuous_wilsonP)
open Aperanton.SpinsOfSU2OnTheLattice4D (spinChar spinLevel)
open Aperanton.TelescopedSplitOfTheCutLayer4D (spinLevel_nonneg)
open Aperanton.LayerOfSU2WithItsWeightCutAtASpin4D (cutCoef linkArg)
open Aperanton.SpinExpansionOfTheCutLayerOfSU2
open Aperanton.CentredQuantityAtARaisedTimeCoupling4D (cutCoef_nonneg)
open Aperanton.CutLayerLessTheFourLinkWalks4D (walkJ restCoef restCoef_of_walk restCoef_nonneg)
open Aperanton.SecondRungFromNearPairsAndMeans4D (suppList)
open Aperanton.SectorOfAClosedWalkOfAnyLength4D (sector_closed_walk)
open Aperanton.CharactersOfClosedWalksAreEigenfunctionsOfTheLayerOfSU2OnTheSlice4D (stepSrc
  Chained)
open Aperanton.WalksOfEverySpinOfSU2OnTheSlice4D (walkVal continuous_walkVal)
open Aperanton.ChoiceWithASectorOfRankOne4D

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep

/-! ## Section 1. The covariance form of a function with itself and its second moment -/

/-- The covariance form of a function with itself under a weight is at most the integral of the
weight times the integral under the weight of the square of the function. -/
theorem wcov_self_le_mul_wint_sq {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (ρ f : X → ℝ) : wcov μ ρ f f ≤ (∫ x, ρ x ∂μ) * wint μ ρ (fun x ↦ f x * f x) := by
  have h := mul_self_nonneg (wint μ ρ f)
  simp only [wcov]
  linarith

/-- A power of twice a number times a multiple of the inverse power of two. -/
theorem two_mul_pow_mul_one_div (n : ℕ) (t W : ℝ) :
    (2 * t) ^ n * (1 / 2 ^ n * W) = t ^ n * W := by
  have h2 : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero _ two_ne_zero
  calc (2 * t) ^ n * (1 / 2 ^ n * W) = 2 ^ n * (1 / 2 ^ n) * (t ^ n * W) := by
        rw [mul_pow]
        ring
    _ = t ^ n * W := by rw [mul_one_div_cancel h2, one_mul]

/-! ## Section 2. The part of a choice whose sector has rank one, in the mean -/

section Slice

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

/-- A sum over the indices of the expansion is the sum over the choices of spins of the sums
over the indices of each choice. -/
theorem sum_idx_eq_sum_fibre {N : ℕ} (F : Idx M N → ℝ) :
    ∑ i : Idx M N, F i = ∑ J : Link3D M → Fin (N + 1),
      ∑ k : (∀ e : Link3D M, Fin ((J e : ℕ) + 1) × Fin ((J e : ℕ) + 1)) × Bool,
        F (⟨J, k⟩ : Idx M N) :=
  Fintype.sum_sigma F

/-- **The part of a choice whose sector has rank one, by the covariance form of the mean of its
one function.** -/
theorem sum_fibre_wcov_condList_le_wcov {w : Plane4 → SU2Group → ℝ}
    (hw : ∀ p, Continuous (w p)) (hpos : ∀ p g, 0 < w p g) {N : ℕ}
    (J : Link3D M → Fin (N + 1)) {ψ : (Link3D M → SU2Group) → ℝ} (hψ : Continuous ψ) {s : ℝ}
    (hs : 0 ≤ s)
    (hsec : ∀ V W : Link3D M → SU2Group,
      ∫ τ, ∏ e : Link3D M, spinChar (J e) (linkArg τ V W e) ∂(siteHaar3D SU2Group M) =
        s * (ψ V * ψ W))
    (l : List (Link3D M)) :
    ∑ k : (∀ e : Link3D M, Fin ((J e : ℕ) + 1) × Fin ((J e : ℕ) + 1)) × Bool,
        wcov (sliceHaar3D SU2Group M) (spatW SU2Group w)
          (condList SU2Group w l (ft (⟨J, k⟩ : Idx M N)))
          (condList SU2Group w l (ft (⟨J, k⟩ : Idx M N))) ≤
      s * wcov (sliceHaar3D SU2Group M) (spatW SU2Group w)
        (fun V ↦ condList SU2Group w l ψ V) (fun V ↦ condList SU2Group w l ψ V) := by
  obtain ⟨c, hft, hc2⟩ := exists_coef_ft_of_sector J ψ hs hsec
  have hρ : Continuous (spatW SU2Group w : (Link3D M → SU2Group) → ℝ) :=
    continuous_spatW SU2Group hw
  have hρ0 : ∀ V : Link3D M → SU2Group, 0 ≤ spatW SU2Group w V := fun V ↦ by
    unfold spatW
    exact Finset.prod_nonneg fun _ _ ↦ (hpos _ _).le
  have hcont : Continuous fun V : Link3D M → SU2Group ↦ condList SU2Group w l ψ V :=
    continuous_condList SU2Group hw hpos l hψ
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
  exact mul_le_mul_of_nonneg_right hc2 hbase0

end Slice

/-! ## Section 3. The slice of side four: the parts of the choices -/

local notation "M4" => (fun _ : Fin 3 ↦ 2 * 2)

/-- The part of a choice of spins in the sum of the conditional means of root 2476: the sum over
the indices of the choice of the coefficient of the rest times the covariance form of the mean
of the function over the links where the choice is above zero. -/
def choicePart (β : ℝ) (N : ℕ) (J : Link3D M4 → Fin (N + 1 + 1)) : ℝ :=
  ∑ k : (∀ e : Link3D M4, Fin ((J e : ℕ) + 1) × Fin ((J e : ℕ) + 1)) × Bool,
    restCoef β N (⟨J, k⟩ : Idx M4 (N + 1)) *
      wcov (sliceHaar3D SU2Group M4) (spatW SU2Group (wilsonP χ β))
        (condList SU2Group (wilsonP χ β) (suppList (⟨J, k⟩ : Idx M4 (N + 1)))
          (ft (⟨J, k⟩ : Idx M4 (N + 1))))
        (condList SU2Group (wilsonP χ β) (suppList (⟨J, k⟩ : Idx M4 (N + 1)))
          (ft (⟨J, k⟩ : Idx M4 (N + 1))))

/-- **The sum of the conditional means of root 2476 is the sum over the choices of spins of
their parts.** -/
theorem sum_restCoef_wcov_eq_sum_choicePart (β : ℝ) (N : ℕ) :
    ∑ i : Idx M4 (N + 1), restCoef β N i *
        wcov (sliceHaar3D SU2Group M4) (spatW SU2Group (wilsonP χ β))
          (condList SU2Group (wilsonP χ β) (suppList i) (ft i))
          (condList SU2Group (wilsonP χ β) (suppList i) (ft i)) =
      ∑ J : Link3D M4 → Fin (N + 1 + 1), choicePart β N J :=
  sum_idx_eq_sum_fibre (M := M4) fun i : Idx M4 (N + 1) ↦ restCoef β N i *
    wcov (sliceHaar3D SU2Group M4) (spatW SU2Group (wilsonP χ β))
      (condList SU2Group (wilsonP χ β) (suppList i) (ft i))
      (condList SU2Group (wilsonP χ β) (suppList i) (ft i))

/-- The part of a choice is not negative. -/
theorem choicePart_nonneg {β : ℝ} (hβ : 0 ≤ β) (N : ℕ) (J : Link3D M4 → Fin (N + 1 + 1)) :
    0 ≤ choicePart β N J := by
  have hw : ∀ p, Continuous (wilsonP χ β p) := fun p ↦ continuous_wilsonP β p
  have hpos : ∀ p g, 0 < wilsonP χ β p g := fun _ _ ↦ Real.exp_pos _
  have hρ : Continuous (spatW SU2Group (wilsonP χ β) : (Link3D M4 → SU2Group) → ℝ) :=
    continuous_spatW SU2Group hw
  have hρ0 : ∀ V : Link3D M4 → SU2Group, 0 ≤ spatW SU2Group (wilsonP χ β) V := fun V ↦ by
    unfold spatW
    exact Finset.prod_nonneg fun _ _ ↦ (hpos _ _).le
  unfold choicePart
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (restCoef_nonneg hβ N _)
    (wcov_self_nonneg (sliceHaar3D SU2Group M4) hρ hρ0
      (continuous_condList SU2Group hw hpos _ (continuous_ft (⟨J, k⟩ : Idx M4 (N + 1)))))

/-- The part of the choice of a walk of four links of root 2473 is zero. -/
theorem choicePart_of_walkJ (β : ℝ) (N : ℕ) {J : Link3D M4 → Fin (N + 1 + 1)}
    (hJ : J ∈ Set.range (walkJ N)) : choicePart β N J = 0 := by
  unfold choicePart
  exact Finset.sum_eq_zero fun k _ ↦ by
    rw [restCoef_of_walk (i := (⟨J, k⟩ : Idx M4 (N + 1))) hJ, zero_mul]

/-- **The part of a choice whose sector has rank one, in the mean.** -/
theorem choicePart_le_of_sector {β : ℝ} (hβ : 0 ≤ β) {N : ℕ}
    (J : Link3D M4 → Fin (N + 1 + 1)) {ψ : (Link3D M4 → SU2Group) → ℝ} (hψ : Continuous ψ)
    {s : ℝ} (hs : 0 ≤ s)
    (hsec : ∀ V W : Link3D M4 → SU2Group,
      ∫ τ, ∏ e : Link3D M4, spinChar (J e) (linkArg τ V W e) ∂(siteHaar3D SU2Group M4) =
        s * (ψ V * ψ W)) :
    choicePart β N J ≤ (∏ e : Link3D M4, cutCoef (J e) β) *
      (s * wcov (sliceHaar3D SU2Group M4) (spatW SU2Group (wilsonP χ β))
        (fun V ↦ condList SU2Group (wilsonP χ β) (suppOf J) ψ V)
        (fun V ↦ condList SU2Group (wilsonP χ β) (suppOf J) ψ V)) := by
  have hw : ∀ p, Continuous (wilsonP χ β p) := fun p ↦ continuous_wilsonP β p
  have hpos : ∀ p g, 0 < wilsonP χ β p g := fun _ _ ↦ Real.exp_pos _
  have hρ : Continuous (spatW SU2Group (wilsonP χ β) : (Link3D M4 → SU2Group) → ℝ) :=
    continuous_spatW SU2Group hw
  have hρ0 : ∀ V : Link3D M4 → SU2Group, 0 ≤ spatW SU2Group (wilsonP χ β) V := fun V ↦ by
    unfold spatW
    exact Finset.prod_nonneg fun _ _ ↦ (hpos _ _).le
  have hC : 0 ≤ ∏ e : Link3D M4, cutCoef (J e) β :=
    Finset.prod_nonneg fun e _ ↦ cutCoef_nonneg (J e) hβ
  have hsum := sum_fibre_wcov_condList_le_wcov hw hpos J hψ hs hsec (suppOf J)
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
  unfold choicePart
  refine (Finset.sum_le_sum fun k _ ↦ hterm k).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left hsum hC

/-! ## Section 4. The part of a closed walk -/

/-- **The part of a closed walk through different sites, by the covariance form of the mean of
its character over its own links.** -/
theorem choicePart_walkChoice_le_wcov {β : ℝ} (hβ : 0 ≤ β) (N : ℕ) {a : Site3D M4}
    {g : List (Link3D M4 × Bool)} (hne : g ≠ []) (h : Chained a g a)
    (hs : (g.map stepSrc).Nodup) (hl : (g.map Prod.fst).Nodup) :
    choicePart β N (walkChoice N g) ≤ spinLevel 1 β ^ g.length *
      wcov (sliceHaar3D SU2Group M4) (spatW SU2Group (wilsonP χ β))
        (fun V ↦ condList SU2Group (wilsonP χ β) (suppOf (walkChoice N g))
          (fun U ↦ χ (walkVal g U)) V)
        (fun V ↦ condList SU2Group (wilsonP χ β) (suppOf (walkChoice N g))
          (fun U ↦ χ (walkVal g U)) V) := by
  have hψ : Continuous fun U : Link3D M4 → SU2Group ↦ χ (walkVal g U) :=
    (continuous_charPlaq SU2Group su2FundRep).comp (continuous_walkVal g)
  have hs0 : (0 : ℝ) ≤ 1 / 2 ^ g.length := by positivity
  have hsec : ∀ V W : Link3D M4 → SU2Group,
      ∫ τ, ∏ e : Link3D M4, spinChar (walkChoice N g e) (linkArg τ V W e)
          ∂(siteHaar3D SU2Group M4) =
        1 / 2 ^ g.length * (χ (walkVal g V) * χ (walkVal g W)) := fun V W ↦ by
    rw [sector_closed_walk hne h hs hl (fun e ↦ ((walkChoice N g e : Fin (N + 1 + 1)) : ℕ))
      (fun e he ↦ walkChoice_val_of_mem he) (fun e he ↦ walkChoice_val_of_not_mem he) V W]
    ring
  have h1 := choicePart_le_of_sector hβ (walkChoice N g) hψ hs0 hsec
  rw [prod_cutCoef_walkChoice N β hl] at h1
  exact h1.trans (le_of_eq (two_mul_pow_mul_one_div g.length (spinLevel 1 β) _))

/-- **The part of a closed walk through different sites, by the second moment under the law of
the slice of the mean of its character over its own links.** -/
theorem choicePart_walkChoice_le_second_moment {β : ℝ} (hβ : 0 ≤ β) (N : ℕ) {a : Site3D M4}
    {g : List (Link3D M4 × Bool)} (hne : g ≠ []) (h : Chained a g a)
    (hs : (g.map stepSrc).Nodup) (hl : (g.map Prod.fst).Nodup) :
    choicePart β N (walkChoice N g) ≤ spinLevel 1 β ^ g.length *
      ((∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)) *
        wint (sliceHaar3D SU2Group M4) (spatW SU2Group (wilsonP χ β))
          (fun V ↦ condList SU2Group (wilsonP χ β) (suppOf (walkChoice N g))
              (fun U ↦ χ (walkVal g U)) V *
            condList SU2Group (wilsonP χ β) (suppOf (walkChoice N g))
              (fun U ↦ χ (walkVal g U)) V)) :=
  (choicePart_walkChoice_le_wcov hβ N hne h hs hl).trans
    (mul_le_mul_of_nonneg_left
      (wcov_self_le_mul_wint_sq (sliceHaar3D SU2Group M4) (spatW SU2Group (wilsonP χ β))
        (fun V ↦ condList SU2Group (wilsonP χ β) (suppOf (walkChoice N g))
          (fun U ↦ χ (walkVal g U)) V))
      (pow_nonneg (spinLevel_nonneg 1 hβ) _))

/-- **The part of a closed walk through different sites, from a ceiling of the mean of its
character over its own links at every field** (the statement of root 2633 on `choicePart`). -/
theorem choicePart_walkChoice_le {β : ℝ} (hβ : 0 ≤ β) (N : ℕ) {a : Site3D M4}
    {g : List (Link3D M4 × Bool)} (hne : g ≠ []) (h : Chained a g a)
    (hs : (g.map stepSrc).Nodup) (hl : (g.map Prod.fst).Nodup) {c₀ : ℝ}
    (hc : ∀ V, |condList SU2Group (wilsonP χ β) (suppOf (walkChoice N g))
      (fun U ↦ χ (walkVal g U)) V| ≤ c₀) :
    choicePart β N (walkChoice N g) ≤ spinLevel 1 β ^ g.length * c₀ ^ 2 *
      (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)) ^ 2 :=
  walk_part_of_variances_le hβ N hne h hs hl hc

end

end Aperanton.PartOfAWalkInTheMean4D
