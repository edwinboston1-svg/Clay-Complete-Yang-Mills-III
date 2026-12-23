/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.FunctionsOfTheSpinExpansionOfTheLayerOfSU2VanishAtASiteWithOneLinkOfASpinAboveZero4D
import Aperanton.CentredFormsOfTwoExpansionsOverTheSameFunctionsWithComparedCoefficients4D
import Aperanton.RatioOfTheLevelsOfTwoSpinsOfSU2DoesNotFallWhenTheCouplingRises4D
import Aperanton.LayerOfSU2CutAtTheSpinThreeSplitByTheFirstTwoLinksInARank4D

/-!
# The centred quantity of the layer of SU(2) at a time coupling from a raised time coupling

WHAT IT BINDS. `layerOf`, `vacLevel`, `kernelSq`, `halfImageSq`, `kernelForm`, `halfTotal`,
`spatW`, Wilson's weight `wilsonP χ κ`; `cenForm`, the centred form of two kernels, with
`centred_eq_cenForm`; `spinLevel`; the expansion of the cut layer over the choices of a spin on
every link (`cutL_eq_sum`), its distance from the layer (`abs_layer_sub_cutL_le`), the vanishing
at a pendant site (`ft_eq_zero_of_pendant`), the comparison of two expansions over the same
functions (`cenForm_rankOne_sum_le`, `cenForm_le_of_approx`), the ratio inequality of the spin
levels (`spinLevel_le_ratio_mul`).

WHAT IT PROVES. For couplings `x`, `y ≥ 0`, a number `0 ≤ q ≤ 1` with
`spinLevel m x ≤ q spinLevel m y` for every spin above zero, and a number `k` such that every
choice of spins on the links of the slice with a spin above zero somewhere and no pendant site
has at least `k` links of a spin above zero:
* `cenForm_layer_le_of_support`: THE CENTRED FORM OF THE LAYER OVER ITS LEVEL AT THE TIME
  COUPLING `x` IS AT MOST `q^(2k)` TIMES THAT AT THE TIME COUPLING `y`, under every continuous
  weight `ρ ≥ 0` of the slice.
* `mixP x y`: Wilson's weight with the coupling `y` on the time-like planes and `x` on the planes
  of the slice. `centred_mul_le_of_support`: in the totals of the slice, with
  `c(w) = kernelSq w q² - 2 halfImageSq w q + t²`:
  `c(wilsonP χ x) vacLevel(mixP x y)² ≤ q^(2k) c(mixP x y) vacLevel(wilsonP χ x)²`.
* `centred_lt_of_raised_time_coupling`: if `c(mixP x y) ≤ ν (vacLevel(mixP x y) Q²)²` and
  `q^(2k) ν < ε`, then `c(wilsonP χ x) < ε (vacLevel(wilsonP χ x) Q²)²`, the centred condition
  at the bar `ε`. `centred_lt_of_raised_of_half`: the same from `0 ≤ x ≤ y`,
  `spinLevel 1 y > 0` and `spinLevel 1 x ≤ q spinLevel 1 y` alone.

THE PROOF. The layer of the weight cut at a spin is, at both couplings, a sum over the same
functions of one slice, with the coefficients `∏_e cutCoef (J e) κ`. A choice of spins with a
pendant site has functions zero, the choice of the spin zero everywhere has constant functions;
for every other choice the coefficient at `x` is at most `q^k` times the coefficient at `y`,
one factor `q` for each link of a spin above zero. The centred form of such a sum is a sum of
squares with the coefficients outside, and the cut layers converge to the layers uniformly.

THE FIELD IT WORKS TOWARDS. The second rung of the cold schedule of SU(2): the field `h` of
`su2_second_rung_from_tenth_of_centred`, the centred condition at the second point of the orbit
of `1/10`, from the centred quantity at a raised time coupling.

Entered on the fast path (the order of 2026-12-22): the probe and its forged claim are owed.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology

namespace Aperanton.CentredQuantityAtARaisedTimeCoupling4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.ThreeTotalsOfTheWilsonSliceAtTheTimeTwoCarriedToEveryLargeTruncation4D
open Aperanton.ExactLayerBoundOfTheWilsonSliceCarriedToEveryLargeTruncation4D
open Aperanton.VacuumOfTheWilsonLayerAndTheFirstRungInTheUnitsOfTheLawOfTheSlice4D
open Aperanton.TrialWaveProjectedOutOfTheWilsonSliceAtTheTimeTwo4D
open Aperanton.CentredTotalsOfASliceAreASumOfSquaresOverAnExpansionOfTheLayer4D
open Aperanton.CentredFormsOfTwoExpansionsOverTheSameFunctions4D
open Aperanton.BondMoveDecimation4D (Plane4 Plane3 tempW spatW continuous_spatW tempPlane
  spatPlane)
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.SpinsOfSU2OnTheLattice4D
open Aperanton.TelescopedSplitOfTheCutLayer4D (spinLevel_nonneg)
open Aperanton.RatioOfTheLevelsOfTwoSpinsOfSU2DoesNotFallWhenTheCouplingRises4D
  (spinLevel_le_ratio_mul)
open Aperanton.CharactersOfClosedWalksAreOrthonormalAndTheLayerLessTheirTermsIsOfPositiveType4D
  (layerOf_wilsonP_comm)
open Aperanton.LayerOfSU2WithItsWeightCutAtASpin4D
open Aperanton.SpinExpansionOfTheCutLayerOfSU2
open Aperanton.VanishingInTheSpinExpansionOfTheLayerOfSU2

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep

/-! ## Section 1. The coefficients of the choices of spins at two couplings -/

theorem cutCoef_nonneg (m : ℕ) {κ : ℝ} (hκ : 0 ≤ κ) : 0 ≤ cutCoef m κ := by
  unfold cutCoef
  exact mul_nonneg (by positivity) (spinLevel_nonneg m hκ)

section Slice

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

local notation "μS" => sliceHaar3D SU2Group M

theorem cf_nonneg {κ : ℝ} (hκ : 0 ≤ κ) {N : ℕ} (i : Idx M N) : 0 ≤ cf κ i :=
  Finset.prod_nonneg fun _ _ ↦ cutCoef_nonneg _ hκ

/-- **The coefficient of a choice of spins at the lower coupling** is at most `q^k` times its
coefficient at the higher coupling, `k` at most the number of the links of a spin above zero. -/
theorem cf_le_of_support {x y q : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hq : ∀ m : ℕ, m ≠ 0 → spinLevel m x ≤ q * spinLevel m y) {N k : ℕ} (i : Idx M N)
    (hk : k ≤ (Finset.univ.filter fun e : Link3D M ↦ (i.1 e : ℕ) ≠ 0).card) :
    cf x i ≤ q ^ k * cf y i := by
  have hlink : ∀ e : Link3D M, cutCoef (i.1 e) x ≤
      (if (i.1 e : ℕ) = 0 then 1 else q) * cutCoef (i.1 e) y := by
    intro e
    by_cases h0 : (i.1 e : ℕ) = 0
    · have e1 : (if (i.1 e : ℕ) = 0 then (1 : ℝ) else q) = 1 := by simp [h0]
      rw [e1, h0, cutCoef_zero, cutCoef_zero, one_mul]
    · have e2 : (if (i.1 e : ℕ) = 0 then (1 : ℝ) else q) = q := by simp [h0]
      rw [e2]
      have h := hq _ h0
      have hm : (0 : ℝ) ≤ ((i.1 e : ℕ) : ℝ) + 1 := by positivity
      unfold cutCoef
      calc (((i.1 e : ℕ) : ℝ) + 1) * spinLevel (i.1 e) x
          ≤ (((i.1 e : ℕ) : ℝ) + 1) * (q * spinLevel (i.1 e) y) :=
            mul_le_mul_of_nonneg_left h hm
        _ = q * ((((i.1 e : ℕ) : ℝ) + 1) * spinLevel (i.1 e) y) := by ring
  have hprod : ∏ e : Link3D M, (if (i.1 e : ℕ) = 0 then (1 : ℝ) else q) =
      q ^ (Finset.univ.filter fun e : Link3D M ↦ (i.1 e : ℕ) ≠ 0).card := by
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  have h1 : cf x i ≤ ∏ e : Link3D M,
      ((if (i.1 e : ℕ) = 0 then (1 : ℝ) else q) * cutCoef (i.1 e) y) :=
    Finset.prod_le_prod₀ (fun e _ ↦ cutCoef_nonneg _ hx) fun e _ ↦ hlink e
  have h2 : ∏ e : Link3D M, ((if (i.1 e : ℕ) = 0 then (1 : ℝ) else q) * cutCoef (i.1 e) y) =
      q ^ (Finset.univ.filter fun e : Link3D M ↦ (i.1 e : ℕ) ≠ 0).card * cf y i := by
    rw [Finset.prod_mul_distrib, hprod]
    rfl
  rw [h2] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hq0 hq1 hk) (cf_nonneg hy i))

/-! ## Section 2. The centred form of the layer at two time couplings -/

/-- **The centred form of the layer over its level at the time coupling `x` is at most
`q^(2k)` times that at the time coupling `y`**, under every continuous weight `ρ ≥ 0` of the
slice: `q` bounds the ratio of the levels of every spin above zero, and every choice of spins
that is not zero everywhere and has no pendant site has at least `k` links of a spin above
zero. -/
theorem cenForm_layer_le_of_support {ρ : (Link3D M → SU2Group) → ℝ} (hρ : Continuous ρ)
    (hρ0 : ∀ V, 0 ≤ ρ V) {x y q : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hq : ∀ m : ℕ, m ≠ 0 → spinLevel m x ≤ q * spinLevel m y) {k : ℕ}
    (hsupp : ∀ J : Link3D M → ℕ, (∃ e, J e ≠ 0) → ¬ Pendant J →
      k ≤ (Finset.univ.filter fun e : Link3D M ↦ J e ≠ 0).card) :
    cenForm μS ρ
        (fun V W ↦ layerOf SU2Group M (wilsonP χ x) V W / vacLevel SU2Group M (wilsonP χ x))
        (fun V W ↦ layerOf SU2Group M (wilsonP χ x) V W / vacLevel SU2Group M (wilsonP χ x)) ≤
      (q ^ k) ^ 2 * cenForm μS ρ
        (fun V W ↦ layerOf SU2Group M (wilsonP χ y) V W / vacLevel SU2Group M (wilsonP χ y))
        (fun V W ↦ layerOf SU2Group M (wilsonP χ y) V W / vacLevel SU2Group M (wilsonP χ y)) := by
  have hw : ∀ (κ : ℝ) (p : Plane4), Continuous (wilsonP χ κ p) := fun κ _ ↦
    Real.continuous_exp.comp (continuous_const.mul (continuous_charPlaq SU2Group su2FundRep))
  refine cenForm_le_of_approx μS hρ hρ0 (pow_nonneg hq0 k) _ _
    ((continuous_layerOf SU2Group (hw x)).div_const _)
    (fun V W ↦ by rw [layerOf_wilsonP_comm x V W])
    ((continuous_layerOf SU2Group (hw y)).div_const _)
    (fun V W ↦ by rw [layerOf_wilsonP_comm y V W])
    (fun N ↦ cutL N x) (fun N ↦ cutL N y)
    (fun N ↦ continuous_cutL N x) (fun N V W ↦ cutL_comm N x V W)
    (fun N ↦ continuous_cutL N y) (fun N V W ↦ cutL_comm N y V W)
    (fun N ↦ (Real.exp (2 * |x|) + cutErr (N + 1) x) ^
        (Finset.univ : Finset (Link3D M)).card -
      Real.exp (2 * |x|) ^ (Finset.univ : Finset (Link3D M)).card)
    (fun N ↦ (Real.exp (2 * |y|) + cutErr (N + 1) y) ^
        (Finset.univ : Finset (Link3D M)).card -
      Real.exp (2 * |y|) ^ (Finset.univ : Finset (Link3D M)).card)
    (tendsto_layerErr x _) (tendsto_layerErr y _) ?_ ?_ ?_
  · filter_upwards [eventually_cut x] with N hN V W
    exact abs_layer_sub_cutL_le hN V W
  · filter_upwards [eventually_cut y] with N hN V W
    rw [abs_sub_comm]
    exact abs_layer_sub_cutL_le hN V W
  · intro N
    have ex : (cutL N x : (Link3D M → SU2Group) → (Link3D M → SU2Group) → ℝ) =
        fun V W ↦ ∑ i : Idx M N, cf x i * (ft i V * ft i W) := by
      funext V W
      exact cutL_eq_sum N x V W
    have ey : (cutL N y : (Link3D M → SU2Group) → (Link3D M → SU2Group) → ℝ) =
        fun V W ↦ ∑ i : Idx M N, cf y i * (ft i V * ft i W) := by
      funext V W
      exact cutL_eq_sum N y V W
    rw [ex, ey]
    refine cenForm_rankOne_sum_le μS hρ (cf x) (cf y) ft continuous_ft
      (fun i ↦ cf_nonneg hx i) fun i ↦ ?_
    by_cases h0 : ∀ e : Link3D M, (i.1 e : ℕ) = 0
    · exact Or.inr (ft_const_of_spins_zero i h0)
    · by_cases hp : Pendant fun e : Link3D M ↦ (i.1 e : ℕ)
      · exact Or.inr ⟨0, fun V ↦ ft_eq_zero_of_pendant i hp V⟩
      · exact Or.inl (cf_le_of_support hx hy hq0 hq1 hq i (hsupp _ (not_forall.mp h0) hp))

end Slice

/-! ## Section 3. Wilson's weight with a raised coupling on the time-like planes -/

/-- The coupling of a plane: `y` on the time-like planes, `x` on the planes of the slice. -/
def planeCoupling (x y : ℝ) (p : Plane4) : ℝ :=
  Sum.elim (fun _ : Fin 3 ↦ y) (fun _ : Plane3 ↦ x) (planeSplitEquiv.symm p)

theorem planeCoupling_temp (x y : ℝ) (a : Fin 3) : planeCoupling x y (tempPlane a) = y := by
  unfold planeCoupling tempPlane
  rw [Equiv.symm_apply_apply]
  rfl

theorem planeCoupling_spat (x y : ℝ) (ab : Plane3) : planeCoupling x y (spatPlane ab) = x := by
  unfold planeCoupling spatPlane
  rw [Equiv.symm_apply_apply]
  rfl

/-- Wilson's weight with the coupling `y` on the time-like planes and `x` on the planes of the
slice. -/
def mixP (x y : ℝ) (p : Plane4) (g : SU2Group) : ℝ := Real.exp (planeCoupling x y p * χ g)

theorem continuous_mixP (x y : ℝ) (p : Plane4) : Continuous (mixP x y p) := by
  have h : Continuous fun g : SU2Group ↦ Real.exp (planeCoupling x y p * χ g) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_charPlaq SU2Group su2FundRep))
  exact h

theorem mixP_pos (x y : ℝ) (p : Plane4) (g : SU2Group) : 0 < mixP x y p g := Real.exp_pos _

section Slice2

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

local notation "μS" => sliceHaar3D SU2Group M

theorem layerOf_mixP (x y : ℝ) :
    layerOf SU2Group M (mixP x y) = layerOf SU2Group M (wilsonP χ y) := by
  funext V W
  simp only [layerOf, tempW, mixP, planeCoupling_temp]

theorem spatW_mixP (x y : ℝ) :
    (spatW SU2Group (mixP x y) : (Link3D M → SU2Group) → ℝ) = spatW SU2Group (wilsonP χ x) := by
  funext V
  simp only [spatW, mixP, planeCoupling_spat]

theorem vacLevel_mixP (x y : ℝ) :
    vacLevel SU2Group M (mixP x y) = vacLevel SU2Group M (wilsonP χ y) := by
  simp only [vacLevel, mixP, planeCoupling_temp]

theorem halfTotal_mixP (x y : ℝ) :
    halfTotal SU2Group M (mixP x y) = halfTotal SU2Group M (wilsonP χ x) := by
  rw [halfTotal_eq_integral_spatW SU2Group fun p g ↦ (mixP_pos x y p g).le,
    halfTotal_eq_integral_spatW SU2Group fun _ _ ↦ (Real.exp_pos _).le, spatW_mixP]

/-- **The centred quantity at the time coupling `x` from the centred quantity at the raised
time coupling `y`**, in the totals of the slice. -/
theorem centred_mul_le_of_support {x y q : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (hq : ∀ m : ℕ, m ≠ 0 → spinLevel m x ≤ q * spinLevel m y) {k : ℕ}
    (hsupp : ∀ J : Link3D M → ℕ, (∃ e, J e ≠ 0) → ¬ Pendant J →
      k ≤ (Finset.univ.filter fun e : Link3D M ↦ J e ≠ 0).card) :
    (kernelSq SU2Group M (wilsonP χ x) * halfTotal SU2Group M (wilsonP χ x) ^ 2 -
        2 * (halfImageSq SU2Group M (wilsonP χ x) * halfTotal SU2Group M (wilsonP χ x)) +
        kernelForm SU2Group M (wilsonP χ x) (halfOf SU2Group (wilsonP χ x)) ^ 2) *
        vacLevel SU2Group M (mixP x y) ^ 2 ≤
      (q ^ k) ^ 2 *
        (kernelSq SU2Group M (mixP x y) * halfTotal SU2Group M (mixP x y) ^ 2 -
          2 * (halfImageSq SU2Group M (mixP x y) * halfTotal SU2Group M (mixP x y)) +
          kernelForm SU2Group M (mixP x y) (halfOf SU2Group (mixP x y)) ^ 2) *
        vacLevel SU2Group M (wilsonP χ x) ^ 2 := by
  have hwx : ∀ p : Plane4, Continuous (wilsonP χ x p) := fun _ ↦
    Real.continuous_exp.comp (continuous_const.mul (continuous_charPlaq SU2Group su2FundRep))
  have hwx0 : ∀ (p : Plane4) (g : SU2Group), 0 ≤ wilsonP χ x p g := fun _ _ ↦
    (Real.exp_pos _).le
  have hwy : ∀ p : Plane4, Continuous (wilsonP χ y p) := fun _ ↦
    Real.continuous_exp.comp (continuous_const.mul (continuous_charPlaq SU2Group su2FundRep))
  have hCx : 0 < vacLevel SU2Group M (wilsonP χ x) :=
    vacLevel_pos SU2Group hwx fun _ _ ↦ Real.exp_pos _
  have hCy : 0 < vacLevel SU2Group M (wilsonP χ y) :=
    vacLevel_pos SU2Group hwy fun _ _ ↦ Real.exp_pos _
  have hρ : Continuous (spatW SU2Group (wilsonP χ x) : (Link3D M → SU2Group) → ℝ) :=
    continuous_spatW SU2Group hwx
  have hρ0 : ∀ V : Link3D M → SU2Group, 0 ≤ spatW SU2Group (wilsonP χ x) V := fun V ↦
    spatW_nonneg SU2Group hwx0 V
  have hmain := cenForm_layer_le_of_support (M := M) hρ hρ0 hx hy hq0 hq1 hq hsupp
  -- the layers over their levels
  have ex : (fun V W : Link3D M → SU2Group ↦
      layerOf SU2Group M (wilsonP χ x) V W / vacLevel SU2Group M (wilsonP χ x)) =
      fun V W ↦ (vacLevel SU2Group M (wilsonP χ x))⁻¹ * layerOf SU2Group M (wilsonP χ x) V W := by
    funext V W
    rw [div_eq_inv_mul]
  have ey : (fun V W : Link3D M → SU2Group ↦
      layerOf SU2Group M (wilsonP χ y) V W / vacLevel SU2Group M (wilsonP χ y)) =
      fun V W ↦ (vacLevel SU2Group M (wilsonP χ y))⁻¹ * layerOf SU2Group M (wilsonP χ y) V W := by
    funext V W
    rw [div_eq_inv_mul]
  rw [ex, ey, cenForm_const_mul_self, cenForm_const_mul_self] at hmain
  rw [centred_eq_cenForm SU2Group hwx0,
    centred_eq_cenForm SU2Group fun p g ↦ (mixP_pos x y p g).le, spatW_mixP, layerOf_mixP,
    vacLevel_mixP]
  have hCx0 : vacLevel SU2Group M (wilsonP χ x) ≠ 0 := hCx.ne'
  have hCy0 : vacLevel SU2Group M (wilsonP χ y) ≠ 0 := hCy.ne'
  have h2 := mul_le_mul_of_nonneg_right hmain
    (mul_nonneg (sq_nonneg (vacLevel SU2Group M (wilsonP χ x)))
      (sq_nonneg (vacLevel SU2Group M (wilsonP χ y))))
  refine le_trans (le_of_eq ?_) (h2.trans (le_of_eq ?_))
  · field_simp
  · field_simp

/-- **The centred condition at the time coupling `x` from the centred quantity at the raised
time coupling `y`.** If the centred quantity of the weight with the time coupling `y` is at
most `ν (vacLevel Q²)²` and `q^(2k) ν < ε`, the centred condition of Wilson's weight at `x`
holds at the bar `ε`. -/
theorem centred_lt_of_raised_time_coupling {x y q ν ε : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hq : ∀ m : ℕ, m ≠ 0 → spinLevel m x ≤ q * spinLevel m y)
    {k : ℕ}
    (hsupp : ∀ J : Link3D M → ℕ, (∃ e, J e ≠ 0) → ¬ Pendant J →
      k ≤ (Finset.univ.filter fun e : Link3D M ↦ J e ≠ 0).card)
    (hν : kernelSq SU2Group M (mixP x y) * halfTotal SU2Group M (mixP x y) ^ 2 -
        2 * (halfImageSq SU2Group M (mixP x y) * halfTotal SU2Group M (mixP x y)) +
        kernelForm SU2Group M (mixP x y) (halfOf SU2Group (mixP x y)) ^ 2 ≤
      ν * (vacLevel SU2Group M (mixP x y) * halfTotal SU2Group M (mixP x y) ^ 2) ^ 2)
    (hε : (q ^ k) ^ 2 * ν < ε) :
    kernelSq SU2Group M (wilsonP χ x) * halfTotal SU2Group M (wilsonP χ x) ^ 2 -
        2 * (halfImageSq SU2Group M (wilsonP χ x) * halfTotal SU2Group M (wilsonP χ x)) +
        kernelForm SU2Group M (wilsonP χ x) (halfOf SU2Group (wilsonP χ x)) ^ 2 <
      ε * (vacLevel SU2Group M (wilsonP χ x) * halfTotal SU2Group M (wilsonP χ x) ^ 2) ^ 2 := by
  have hwx : ∀ p : Plane4, Continuous (wilsonP χ x p) := fun _ ↦
    Real.continuous_exp.comp (continuous_const.mul (continuous_charPlaq SU2Group su2FundRep))
  have hCx : 0 < vacLevel SU2Group M (wilsonP χ x) :=
    vacLevel_pos SU2Group hwx fun _ _ ↦ Real.exp_pos _
  have hQ : 0 < halfTotal SU2Group M (wilsonP χ x) :=
    halfTotal_pos SU2Group hwx fun _ _ ↦ Real.exp_pos _
  have hCm : 0 < vacLevel SU2Group M (mixP x y) :=
    vacLevel_pos SU2Group (continuous_mixP x y) (mixP_pos x y)
  have hmain := centred_mul_le_of_support (M := M) hx hy hq0 hq1 hq hsupp
  rw [halfTotal_mixP] at hν hmain
  have h1 := mul_le_mul_of_nonneg_left hν (sq_nonneg (q ^ k))
  have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (vacLevel SU2Group M (wilsonP χ x)))
  have h3 := hmain.trans h2
  -- divide by the square of the level of the raised weight
  have hpos : 0 < (vacLevel SU2Group M (wilsonP χ x) *
      halfTotal SU2Group M (wilsonP χ x) ^ 2) ^ 2 := by positivity
  have h4 : kernelSq SU2Group M (wilsonP χ x) * halfTotal SU2Group M (wilsonP χ x) ^ 2 -
      2 * (halfImageSq SU2Group M (wilsonP χ x) * halfTotal SU2Group M (wilsonP χ x)) +
      kernelForm SU2Group M (wilsonP χ x) (halfOf SU2Group (wilsonP χ x)) ^ 2 ≤
      (q ^ k) ^ 2 * ν * (vacLevel SU2Group M (wilsonP χ x) *
        halfTotal SU2Group M (wilsonP χ x) ^ 2) ^ 2 := by
    refine le_of_mul_le_mul_right (h3.trans (le_of_eq ?_)) (pow_pos hCm 2)
    ring
  exact h4.trans_lt (mul_lt_mul_of_pos_right hε hpos)

/-- **The centred condition from the raised time coupling and the level of the spin one half
alone.** For `0 ≤ x ≤ y` with `spinLevel 1 y > 0` and `spinLevel 1 x ≤ q spinLevel 1 y`,
`q ≤ 1`. -/
theorem centred_lt_of_raised_of_half {x y q ν ε : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (hq1 : q ≤ 1) (hpos : 0 < spinLevel 1 y) (hq : spinLevel 1 x ≤ q * spinLevel 1 y) {k : ℕ}
    (hsupp : ∀ J : Link3D M → ℕ, (∃ e, J e ≠ 0) → ¬ Pendant J →
      k ≤ (Finset.univ.filter fun e : Link3D M ↦ J e ≠ 0).card)
    (hν : kernelSq SU2Group M (mixP x y) * halfTotal SU2Group M (mixP x y) ^ 2 -
        2 * (halfImageSq SU2Group M (mixP x y) * halfTotal SU2Group M (mixP x y)) +
        kernelForm SU2Group M (mixP x y) (halfOf SU2Group (mixP x y)) ^ 2 ≤
      ν * (vacLevel SU2Group M (mixP x y) * halfTotal SU2Group M (mixP x y) ^ 2) ^ 2)
    (hε : (q ^ k) ^ 2 * ν < ε) :
    kernelSq SU2Group M (wilsonP χ x) * halfTotal SU2Group M (wilsonP χ x) ^ 2 -
        2 * (halfImageSq SU2Group M (wilsonP χ x) * halfTotal SU2Group M (wilsonP χ x)) +
        kernelForm SU2Group M (wilsonP χ x) (halfOf SU2Group (wilsonP χ x)) ^ 2 <
      ε * (vacLevel SU2Group M (wilsonP χ x) * halfTotal SU2Group M (wilsonP χ x) ^ 2) ^ 2 := by
  have hy : 0 ≤ y := hx.trans hxy
  have hratio : spinLevel 1 x / spinLevel 1 y ≤ q := (div_le_iff₀ hpos).mpr hq
  have hq0 : 0 ≤ q := (div_nonneg (spinLevel_nonneg 1 hx) hpos.le).trans hratio
  have hall : ∀ m : ℕ, m ≠ 0 → spinLevel m x ≤ q * spinLevel m y := fun m hm ↦
    (spinLevel_le_ratio_mul (Nat.one_le_iff_ne_zero.mpr hm) hx hxy hpos).trans
      (mul_le_mul_of_nonneg_right hratio (spinLevel_nonneg m hy))
  exact centred_lt_of_raised_time_coupling hx hy hq0 hq1 hall hsupp hν hε

end Slice2

end

end Aperanton.CentredQuantityAtARaisedTimeCoupling4D
