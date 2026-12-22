/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SpinOneHalfPartOfTheTraceOfOneStepOnTheSliceOfSideFourAtTheWindowIsAtMostANumber4D

/-!
# The trace of one step of the layer of SU(2), split into the spin one half part and the part
with a spin from one on a link

Namespace `Aperanton.SplitOfTheTraceOfOneStep4D`.

Wilson's weight of a plaquette over its Haar mean `tiltZ χ β` is
`1 + 2 t x + rW β x` at the character `x`, with `t = spinLevel 1 β` the level of the spin one
half: `rW β x = exp (β x) / tiltZ χ β - 1 - 2 t x` holds the spins from one.

* `exp_eq_tiltZ_mul`: `exp (β x) = tiltZ χ β · (1 + 2 t x + rW β x)`.
* `integral_chi`, `integral_chi_sq`: the Haar means of `χ` and of `χ²` are `0` and `1`.
* `integral_rW`, `integral_rW_mul_chi`: the Haar integrals of `rW β (χ g)` and of
  `rW β (χ g) · χ g` are zero: `rW` holds no part of the spins zero and one half.
* `hiLayer β V`: the integral over the gauge members of the sites of the product over the links
  of `1 + 2 t · linkF + rW β (linkF)` less the product of `1 + 2 t · linkF`.
* `layerOf_diag_eq`: THE SPLIT. On every slice,
  `layerOf V V = vacLevel · (halfLayer t V + hiLayer β V)` at Wilson's weight.
* `hiTerm β V B`, `hiLayer_eq_sum`: `hiLayer β V` is the sum over the sets `B` of links that are
  not empty of the integral of the product over `B` of `rW β (linkF)` times the product over the
  other links of `1 + 2 t · linkF`.
* `integral_spatW_mul_layerOf_diag`: the trace of one step against the weight of the slice is
  `vacLevel` times the sum of the integrals of `halfLayer` and of `hiLayer` against the weight.
* `trace_le_of_parts`: if the integral of `halfLayer` is at most `(1 + Uh)` times the total of
  the weight and the integral of `hiLayer` at most `Uhi` times the total, the trace of one step
  is at most `(1 + (Uh + Uhi)) · (vacLevel · halfTotal)`.
* `trace_side_four_window_le`: on the slice `fun _ ↦ 2 * 2` with `0.32956 ≤ β ≤ 0.32957`: if the
  integral of `hiLayer β V` against the weight of the slice is at most `Uhi` times the total, the
  trace of one step is at most `(1 + (0.32257 + Uhi)) · (vacLevel · halfTotal)`.
-/

set_option autoImplicit false

open MeasureTheory

namespace Aperanton.SplitOfTheTraceOfOneStep4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.ExactLayerBoundOfTheWilsonSliceCarriedToEveryLargeTruncation4D (layerOf halfTotal)
open Aperanton.VacuumOfTheWilsonLayerAndTheFirstRungInTheUnitsOfTheLawOfTheSlice4D (vacLevel)
open Aperanton.CharactersOfClosedWalksAreEigenfunctionsOfTheLayerOfSU2OnTheSlice4D
  (vacLevel_wilsonP continuous_weight)
open Aperanton.CentredTotalsOfASliceAreASumOfSquaresOverAnExpansionOfTheLayer4D
  (halfTotal_eq_integral_spatW)
open Aperanton.BondThroughTheGaugeMembersOfTheSlice4D
open Aperanton.SpinOneHalfPartOfTheTraceOfOneStepOnTheSlice4D
open Aperanton.SpinOneHalfTraceNumberOnTheSliceOfSideFour4D (halfLayer_side_four_window_le)
open Aperanton.BondMoveDecimation4D (Plane4 tempW spatW continuous_spatW)
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.LevelOfSU2Rises4D (tiltZ tiltN tiltZ_pos)
open Aperanton.SpinsOfSU2OnTheLattice4D (spinLevel spinChar_zero)
open Aperanton.BallotMomentsOfSU2 (ballot integral_charPlaq_pow_mul_spinChar spinLevel_one_eq)

noncomputable section

/-- An even number of sites on a side is not zero. -/
local instance instNeZeroTwoMulSTS (L : ℕ) [NeZero L] : NeZero (2 * L) :=
  ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

local notation "χ" => charPlaq SU2Group su2FundRep
local notation "M4" => (fun _ : Fin 3 ↦ 2 * 2)

/-! ## Section 1. The part of Wilson's weight with the spins from one -/

section Weight

/-- The part of Wilson's weight of a plaquette with the spins from one, over the Haar mean of
the weight: the weight over its mean, less the parts of the spins zero and one half. -/
def rW (β x : ℝ) : ℝ := Real.exp (β * x) / tiltZ χ β - 1 - 2 * spinLevel 1 β * x

theorem tiltZ_ne_zero (β : ℝ) : tiltZ χ β ≠ 0 :=
  (tiltZ_pos (continuous_charPlaq SU2Group su2FundRep) β).ne'

/-- Wilson's weight is its Haar mean times the parts of the spins zero, one half and from one. -/
theorem exp_eq_tiltZ_mul (β x : ℝ) :
    Real.exp (β * x) = tiltZ χ β * (1 + 2 * spinLevel 1 β * x + rW β x) := by
  unfold rW
  have e : tiltZ χ β * (1 + 2 * spinLevel 1 β * x +
      (Real.exp (β * x) / tiltZ χ β - 1 - 2 * spinLevel 1 β * x)) =
      Real.exp (β * x) * (tiltZ χ β * (tiltZ χ β)⁻¹) := by
    rw [div_eq_mul_inv]
    ring
  rw [e, mul_inv_cancel₀ (tiltZ_ne_zero β), mul_one]

theorem continuous_rW (β : ℝ) : Continuous (rW β) := by
  have h1 : Continuous fun x : ℝ ↦ Real.exp (β * x) / tiltZ χ β :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).div_const _
  exact (h1.sub continuous_const).sub (continuous_const.mul continuous_id)

/-- The Haar mean of the character of SU(2) is zero. -/
theorem integral_chi : ∫ g, χ g ∂(probHaar SU2Group) = 0 := by
  have h := integral_charPlaq_pow_mul_spinChar 1 0
  simp only [pow_one, spinChar_zero, mul_one] at h
  have e : ballot 1 0 = 0 := by decide
  rw [h, e, Nat.cast_zero]

/-- The Haar mean of the square of the character of SU(2) is one. -/
theorem integral_chi_sq : ∫ g, χ g ^ 2 ∂(probHaar SU2Group) = 1 := by
  have h := integral_charPlaq_pow_mul_spinChar 2 0
  simp only [spinChar_zero, mul_one] at h
  have e : ballot 2 0 = 1 := by decide
  rw [h, e, Nat.cast_one]

/-- **The part with the spins from one holds no part of the spin zero.** -/
theorem integral_rW (β : ℝ) : ∫ g, rW β (χ g) ∂(probHaar SU2Group) = 0 := by
  have hχ : Continuous fun g : SU2Group ↦ χ g := continuous_charPlaq SU2Group su2FundRep
  have hE : Integrable (fun g : SU2Group ↦ Real.exp (β * χ g) / tiltZ χ β)
      (probHaar SU2Group) :=
    ((continuous_weight β).div_const _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h1 : Integrable (fun _ : SU2Group ↦ (1 : ℝ)) (probHaar SU2Group) := integrable_const 1
  have hX : Integrable (fun g : SU2Group ↦ 2 * spinLevel 1 β * χ g) (probHaar SU2Group) :=
    (continuous_const.mul hχ).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hE1 : Integrable (fun g : SU2Group ↦ Real.exp (β * χ g) / tiltZ χ β - 1)
      (probHaar SU2Group) := hE.sub h1
  have e : ∫ g, rW β (χ g) ∂(probHaar SU2Group) =
      (∫ g, Real.exp (β * χ g) / tiltZ χ β ∂(probHaar SU2Group) -
          ∫ _g : SU2Group, (1 : ℝ) ∂(probHaar SU2Group)) -
        ∫ g, 2 * spinLevel 1 β * χ g ∂(probHaar SU2Group) := by
    rw [← integral_sub hE h1, ← integral_sub hE1 hX]
    rfl
  have hZ : ∫ g, Real.exp (β * χ g) ∂(probHaar SU2Group) = tiltZ χ β := rfl
  have h_one : ∫ _g : SU2Group, (1 : ℝ) ∂(probHaar SU2Group) = 1 := by simp
  rw [e, integral_div, hZ, div_self (tiltZ_ne_zero β), h_one, integral_const_mul, integral_chi,
    mul_zero]
  norm_num

/-- **The part with the spins from one holds no part of the spin one half.** -/
theorem integral_rW_mul_chi (β : ℝ) : ∫ g, rW β (χ g) * χ g ∂(probHaar SU2Group) = 0 := by
  have hχ : Continuous fun g : SU2Group ↦ χ g := continuous_charPlaq SU2Group su2FundRep
  have hE : Integrable (fun g : SU2Group ↦ χ g * Real.exp (β * χ g) / tiltZ χ β)
      (probHaar SU2Group) :=
    ((hχ.mul (continuous_weight β)).div_const _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h1 : Integrable (fun g : SU2Group ↦ χ g) (probHaar SU2Group) :=
    hχ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hX : Integrable (fun g : SU2Group ↦ 2 * spinLevel 1 β * χ g ^ 2) (probHaar SU2Group) :=
    (continuous_const.mul (hχ.pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hE1 : Integrable (fun g : SU2Group ↦ χ g * Real.exp (β * χ g) / tiltZ χ β - χ g)
      (probHaar SU2Group) := hE.sub h1
  have e : ∫ g, rW β (χ g) * χ g ∂(probHaar SU2Group) =
      (∫ g, χ g * Real.exp (β * χ g) / tiltZ χ β ∂(probHaar SU2Group) -
          ∫ g, χ g ∂(probHaar SU2Group)) -
        ∫ g, 2 * spinLevel 1 β * χ g ^ 2 ∂(probHaar SU2Group) := by
    rw [← integral_sub hE h1, ← integral_sub hE1 hX]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
    change rW β (χ g) * χ g =
      χ g * Real.exp (β * χ g) / tiltZ χ β - χ g - 2 * spinLevel 1 β * χ g ^ 2
    unfold rW
    ring
  have hN : ∫ g, χ g * Real.exp (β * χ g) ∂(probHaar SU2Group) = tiltN χ β := rfl
  rw [e, integral_div, hN, integral_chi, integral_const_mul, integral_chi_sq, spinLevel_one_eq]
  ring

end Weight

/-! ## Section 2. The layer on the diagonal -/

section Layer

/-- The part of the layer on the diagonal with a spin from one on a link, over the level of the
vacuum: the integral over the gauge members of the sites of the product over the links of the
whole weight over its mean, less the product of its parts of the spins zero and one half. -/
def hiLayer {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (β : ℝ) (V : Link3D M → SU2Group) : ℝ :=
  ∫ τ, (∏ e : Link3D M, (1 + 2 * spinLevel 1 β * linkF V τ e + rW β (linkF V τ e)) -
      ∏ e : Link3D M, (1 + 2 * spinLevel 1 β * linkF V τ e)) ∂(siteHaar3D SU2Group M)

/-- The term of a set `B` of links: the part with the spins from one on the links of `B`, the
parts of the spins zero and one half on the other links. -/
def hiTerm {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (β : ℝ) (V : Link3D M → SU2Group)
    (B : Finset (Link3D M)) : ℝ :=
  ∫ τ, (∏ e ∈ B, rW β (linkF V τ e)) *
    ∏ e ∈ Finset.univ \ B, (1 + 2 * spinLevel 1 β * linkF V τ e) ∂(siteHaar3D SU2Group M)

/-- The layer of Wilson's weight on the diagonal is the product over the links of the weight at
the factor of the link. -/
theorem tempW_diag {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (β : ℝ)
    (τ : Site3D M → SU2Group) (V : Link3D M → SU2Group) :
    tempW SU2Group (wilsonP χ β) τ V V = ∏ e : Link3D M, Real.exp (β * linkF V τ e) := by
  unfold tempW
  exact Finset.prod_congr rfl fun e _ ↦ rfl

theorem continuous_linkF_site {M : Fin 3 → ℕ} (V : Link3D M → SU2Group) (e : Link3D M) :
    Continuous fun τ : Site3D M → SU2Group ↦ linkF V τ e :=
  continuous_bondF e.1 (far e) (V e)

/-- The product over a set `B` of the part with the spins from one times the product over a set
`A` of the parts of the spins zero and one half, as a function of the gauge members. -/
theorem continuous_term_site {M : Fin 3 → ℕ} (β : ℝ) (V : Link3D M → SU2Group)
    (B A : Finset (Link3D M)) :
    Continuous fun τ : Site3D M → SU2Group ↦
      (∏ e ∈ B, rW β (linkF V τ e)) * ∏ e ∈ A, (1 + 2 * spinLevel 1 β * linkF V τ e) :=
  (continuous_finsetProd B fun e _ ↦ (continuous_rW β).comp (continuous_linkF_site V e)).mul
    (continuous_finsetProd A fun e _ ↦
      continuous_const.add (continuous_const.mul (continuous_linkF_site V e)))

theorem continuous_fullProd_site {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (β : ℝ)
    (V : Link3D M → SU2Group) :
    Continuous fun τ : Site3D M → SU2Group ↦
      ∏ e : Link3D M, (1 + 2 * spinLevel 1 β * linkF V τ e + rW β (linkF V τ e)) :=
  continuous_finsetProd _ fun e _ ↦
    (continuous_const.add (continuous_const.mul (continuous_linkF_site V e))).add
      ((continuous_rW β).comp (continuous_linkF_site V e))

theorem continuous_halfProd_site {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (t : ℝ)
    (V : Link3D M → SU2Group) :
    Continuous fun τ : Site3D M → SU2Group ↦ ∏ e : Link3D M, (1 + 2 * t * linkF V τ e) :=
  continuous_finsetProd _ fun e _ ↦
    continuous_const.add (continuous_const.mul (continuous_linkF_site V e))

theorem continuous_fullProd_joint {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (β : ℝ) :
    Continuous fun q : (Link3D M → SU2Group) × (Site3D M → SU2Group) ↦
      ∏ e : Link3D M, (1 + 2 * spinLevel 1 β * linkF q.1 q.2 e + rW β (linkF q.1 q.2 e)) :=
  continuous_finsetProd _ fun e _ ↦
    (continuous_const.add (continuous_const.mul (continuous_linkF_joint e))).add
      ((continuous_rW β).comp (continuous_linkF_joint e))

theorem continuous_halfProd_joint {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (t : ℝ) :
    Continuous fun q : (Link3D M → SU2Group) × (Site3D M → SU2Group) ↦
      ∏ e : Link3D M, (1 + 2 * t * linkF q.1 q.2 e) :=
  continuous_finsetProd _ fun e _ ↦
    continuous_const.add (continuous_const.mul (continuous_linkF_joint e))

/-- The integral of `a` plus the integral of `b - a` is the integral of `b`. -/
theorem integral_add_sub_site {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    {a b : (Site3D M → SU2Group) → ℝ} (ha : Continuous a) (hb : Continuous b) :
    ∫ τ, a τ ∂(siteHaar3D SU2Group M) + ∫ τ, (b τ - a τ) ∂(siteHaar3D SU2Group M) =
      ∫ τ, b τ ∂(siteHaar3D SU2Group M) := by
  have h2 : Integrable (fun τ : Site3D M → SU2Group ↦ b τ - a τ) (siteHaar3D SU2Group M) :=
    integrable_of_continuous_site (hb.sub ha)
  rw [← integral_add (integrable_of_continuous_site ha) h2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
  change a τ + (b τ - a τ) = b τ
  ring

/-- The spin one half part and the part with a spin from one are together the integral of the
product over the links of the whole weight over its mean. -/
theorem half_add_hi {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (β : ℝ)
    (V : Link3D M → SU2Group) :
    halfLayer (spinLevel 1 β) V + hiLayer β V =
      ∫ τ, ∏ e : Link3D M, (1 + 2 * spinLevel 1 β * linkF V τ e + rW β (linkF V τ e))
        ∂(siteHaar3D SU2Group M) := by
  unfold halfLayer hiLayer
  exact integral_add_sub_site (continuous_halfProd_site (spinLevel 1 β) V)
    (continuous_fullProd_site β V)

/-- **The split of the layer on the diagonal.** At Wilson's weight, on every slice: the layer at
`V`, `V` is the level of the vacuum times the sum of the spin one half part and the part with a
spin from one on a link. -/
theorem layerOf_diag_eq {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (β : ℝ)
    (V : Link3D M → SU2Group) :
    layerOf SU2Group M (wilsonP χ β) V V =
      vacLevel SU2Group M (wilsonP χ β) * (halfLayer (spinLevel 1 β) V + hiLayer β V) := by
  rw [half_add_hi, vacLevel_wilsonP, ← integral_const_mul]
  unfold layerOf
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
  change tempW SU2Group (wilsonP χ β) τ V V =
    tiltZ χ β ^ (Finset.univ : Finset (Link3D M)).card *
      ∏ e : Link3D M, (1 + 2 * spinLevel 1 β * linkF V τ e + rW β (linkF V τ e))
  rw [tempW_diag, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun e _ ↦ exp_eq_tiltZ_mul β (linkF V τ e)

/-- **The part with a spin from one, set by set.** It is the sum over the sets `B` of links
that are not empty of the term of `B`. -/
theorem hiLayer_eq_sum {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (β : ℝ)
    (V : Link3D M → SU2Group) :
    hiLayer β V = ∑ B ∈ (Finset.univ : Finset (Link3D M)).powerset.erase ∅, hiTerm β V B := by
  unfold hiLayer hiTerm
  rw [← integral_finsetSum _ fun B _ ↦
    integrable_of_continuous_site (continuous_term_site β V B (Finset.univ \ B))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
  change ∏ e : Link3D M, (1 + 2 * spinLevel 1 β * linkF V τ e + rW β (linkF V τ e)) -
      ∏ e : Link3D M, (1 + 2 * spinLevel 1 β * linkF V τ e) =
    ∑ B ∈ (Finset.univ : Finset (Link3D M)).powerset.erase ∅,
      (∏ e ∈ B, rW β (linkF V τ e)) *
        ∏ e ∈ Finset.univ \ B, (1 + 2 * spinLevel 1 β * linkF V τ e)
  have h1 : ∏ e : Link3D M, (1 + 2 * spinLevel 1 β * linkF V τ e + rW β (linkF V τ e)) =
      ∑ B ∈ (Finset.univ : Finset (Link3D M)).powerset,
        (∏ e ∈ B, rW β (linkF V τ e)) *
          ∏ e ∈ Finset.univ \ B, (1 + 2 * spinLevel 1 β * linkF V τ e) :=
    (Finset.prod_congr rfl fun e _ ↦ add_comm _ _).trans (Finset.prod_add _ _ _)
  rw [h1, ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset _), Finset.prod_empty, one_mul,
    Finset.sdiff_empty]
  ring

theorem continuous_halfLayer_slice {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (t : ℝ) :
    Continuous fun V : Link3D M → SU2Group ↦ halfLayer t V := by
  change Continuous fun V : Link3D M → SU2Group ↦
    ∫ τ, ∏ e : Link3D M, (1 + 2 * t * linkF V τ e) ∂(siteHaar3D SU2Group M)
  exact continuous_integral_compact (siteHaar3D SU2Group M)
    (fun V τ ↦ ∏ e : Link3D M, (1 + 2 * t * linkF V τ e)) (continuous_halfProd_joint t)

theorem continuous_hiLayer {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (β : ℝ) :
    Continuous fun V : Link3D M → SU2Group ↦ hiLayer β V := by
  change Continuous fun V : Link3D M → SU2Group ↦
    ∫ τ, (∏ e : Link3D M, (1 + 2 * spinLevel 1 β * linkF V τ e + rW β (linkF V τ e)) -
      ∏ e : Link3D M, (1 + 2 * spinLevel 1 β * linkF V τ e)) ∂(siteHaar3D SU2Group M)
  exact continuous_integral_compact (siteHaar3D SU2Group M)
    (fun V τ ↦ ∏ e : Link3D M, (1 + 2 * spinLevel 1 β * linkF V τ e + rW β (linkF V τ e)) -
      ∏ e : Link3D M, (1 + 2 * spinLevel 1 β * linkF V τ e))
    ((continuous_fullProd_joint β).sub (continuous_halfProd_joint (spinLevel 1 β)))

end Layer

/-! ## Section 3. The trace of one step against the weight of the slice -/

section Trace

theorem vacLevel_wilsonP_nonneg {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (β : ℝ) :
    0 ≤ vacLevel SU2Group M (wilsonP χ β) := by
  rw [vacLevel_wilsonP]
  exact pow_nonneg (tiltZ_pos (continuous_charPlaq SU2Group su2FundRep) β).le _

/-- **The trace of one step is the level of the vacuum times the sum of the two parts.** -/
theorem integral_spatW_mul_layerOf_diag {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (β : ℝ) :
    ∫ V, spatW SU2Group (wilsonP χ β) V * layerOf SU2Group M (wilsonP χ β) V V
        ∂(sliceHaar3D SU2Group M) =
      vacLevel SU2Group M (wilsonP χ β) *
        (∫ V, halfLayer (spinLevel 1 β) V * spatW SU2Group (wilsonP χ β) V
            ∂(sliceHaar3D SU2Group M) +
          ∫ V, hiLayer β V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) := by
  have hw : ∀ q : Plane4, Continuous (wilsonP χ β q) := fun _ ↦ continuous_weight β
  have hS : Continuous fun V : Link3D M → SU2Group ↦ spatW SU2Group (wilsonP χ β) V :=
    continuous_spatW SU2Group hw
  have h1 : Integrable (fun V : Link3D M → SU2Group ↦
      halfLayer (spinLevel 1 β) V * spatW SU2Group (wilsonP χ β) V)
      (sliceHaar3D SU2Group M) :=
    integrable_of_continuous_slice ((continuous_halfLayer_slice (spinLevel 1 β)).mul hS)
  have h2 : Integrable (fun V : Link3D M → SU2Group ↦
      hiLayer β V * spatW SU2Group (wilsonP χ β) V) (sliceHaar3D SU2Group M) :=
    integrable_of_continuous_slice ((continuous_hiLayer β).mul hS)
  rw [← integral_add h1 h2, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
  change spatW SU2Group (wilsonP χ β) V * layerOf SU2Group M (wilsonP χ β) V V =
    vacLevel SU2Group M (wilsonP χ β) *
      (halfLayer (spinLevel 1 β) V * spatW SU2Group (wilsonP χ β) V +
        hiLayer β V * spatW SU2Group (wilsonP χ β) V)
  rw [layerOf_diag_eq]
  ring

/-- **The trace of one step from its two parts.** If the integral of the spin one half part
against the weight of the slice is at most `1 + Uh` times the total of the weight, and the
integral of the part with a spin from one at most `Uhi` times the total, the trace of one step
is at most `(1 + (Uh + Uhi)) · (vacLevel · halfTotal)`. -/
theorem trace_le_of_parts {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {β Uh Uhi : ℝ}
    (hh : ∫ V, halfLayer (spinLevel 1 β) V * spatW SU2Group (wilsonP χ β) V
        ∂(sliceHaar3D SU2Group M) ≤
      (1 + Uh) * ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M))
    (hi : ∫ V, hiLayer β V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) ≤
      Uhi * ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) :
    ∫ V, spatW SU2Group (wilsonP χ β) V * layerOf SU2Group M (wilsonP χ β) V V
        ∂(sliceHaar3D SU2Group M) ≤
      (1 + (Uh + Uhi)) *
        (vacLevel SU2Group M (wilsonP χ β) * halfTotal SU2Group M (wilsonP χ β)) := by
  have hw0 : ∀ (q : Plane4) (g : SU2Group), 0 ≤ wilsonP χ β q g := fun _ _ ↦
    (Real.exp_pos _).le
  rw [integral_spatW_mul_layerOf_diag, halfTotal_eq_integral_spatW SU2Group hw0]
  refine (mul_le_mul_of_nonneg_left (add_le_add hh hi) (vacLevel_wilsonP_nonneg β)).trans
    (le_of_eq ?_)
  ring

/-- **The trace of one step on the slice of side four at the window of the first rung, from
the part with a spin from one.** -/
theorem trace_side_four_window_le {β : ℝ} (hβ1 : 32956 / 100000 ≤ β)
    (hβ2 : β ≤ 32957 / 100000) {Uhi : ℝ}
    (hi : ∫ V, hiLayer β V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) ≤
      Uhi * ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)) :
    ∫ V, spatW SU2Group (wilsonP χ β) V * layerOf SU2Group M4 (wilsonP χ β) V V
        ∂(sliceHaar3D SU2Group M4) ≤
      (1 + (32257 / 100000 + Uhi)) *
        (vacLevel SU2Group M4 (wilsonP χ β) * halfTotal SU2Group M4 (wilsonP χ β)) := by
  refine trace_le_of_parts ?_ hi
  have h := halfLayer_side_four_window_le hβ1 hβ2
  have e : (1 + 32257 / 100000 : ℝ) = 132257 / 100000 := by norm_num
  rw [e]
  exact h

end Trace

end

end Aperanton.SplitOfTheTraceOfOneStep4D
