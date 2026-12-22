/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.BoundOfAWalkOfSU2InTheCharacterOfEverySpinAndTheSecondMomentOfAWalk4D
import Aperanton.CentredTotalsOfASliceAreASumOfSquaresOverAnExpansionOfTheLayer4D

/-!
# The characters of the closed walks are eigenfunctions of the layer of SU(2)

Namespace `Aperanton.CharactersOfClosedWalksAreEigenfunctionsOfTheLayerOfSU2OnTheSlice4D`.

A walk is a list of links of the slice with directions (`walkVal` of root 2016 is the member of
the group along it). `Chained a g b` says that the walk `g` goes from the site `a` to the site
`b`: every step starts at the site where the step before it ends.

* `walkVal_gauge3D`, `charPlaq_walkVal_gauge3D`: under a change of gauge `τ` the member along a
  walk from `a` to `b` is multiplied by `τ a` on the left and by `(τ b)⁻¹` on the right, so
  the character of a closed walk does not change.
* `integral_weight_rho`, `integral_weight_dirRho`: THE LINK. For SU(2) and the weight
  `exp (β χ)`: the Haar integral over `y` of `exp (β χ (y v⁻¹))` times the matrix of `y` in a
  direction, between two fixed matrices, is `tiltZ χ β` times `su2Level β` times the matrix of
  `v` in that direction.
* `integral_wprod`, `integral_wprod_mul_walkMat`, `integral_wprod_mul_charPlaq_walk`: THE
  PRODUCT OVER THE LINKS. With `wprod β V S U` the product over the links `e` of a set `S` of
  `exp (β χ (U e (V e)⁻¹))`: for a walk `g` with different links, all in `S`, the integral
  over the slice of `wprod β V S U` times the character of the walk at `U` is
  `tiltZ χ β ^ S.card * spinLevel 1 β ^ g.length` times the character of the walk at `V`.
* `integral_layerOf_mul_charPlaq_walk_right`, `integral_layerOf_mul_charPlaq_walk_left`: THE
  LAYER. For Wilson's weight `exp (β χ)` on every slice and every closed walk `g` with
  different links: the integral over the second slice of the layer times the character of the
  walk is `vacLevel` times `spinLevel 1 β ^ g.length` times the character of the walk at the
  first slice, and the same with the two slices exchanged. No sign of `β` and no parity of the
  sides is asked.

The proof of the product over the links integrates one link at a time
(`integral_slice_resample` of root 1978) with the mean of a tilted link (`tilted_link_mean` of
root 1974); the layer is the mean over the gauge members at the sites of such a product at a
slice moved by the gauge, and the character of a closed walk does not see the gauge.
-/

set_option autoImplicit false

open MeasureTheory
open scoped Matrix

namespace Aperanton.CharactersOfClosedWalksAreEigenfunctionsOfTheLayerOfSU2OnTheSlice4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.ExactLayerBoundOfTheWilsonSliceCarriedToEveryLargeTruncation4D
open Aperanton.VacuumOfTheWilsonLayerAndTheFirstRungInTheUnitsOfTheLawOfTheSlice4D
open Aperanton.BondMoveDecimation4D (Plane4 tempPlane tempW continuous_tempW_comp)
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.WalksOfEverySpinOfSU2OnTheSlice4D
open Aperanton.LinkOfSU2OnTheSlice4D (su2Level)
open Aperanton.MeanOfATiltedLink4D (tiltLevel tilted_link_mean)
open Aperanton.ProductFormOfTheSliceWeightOnFreeLinks4D (integral_slice_resample)
open Aperanton.LevelOfSU2Rises4D (tiltZ tiltZ_pos su2Level_eq su2_char_eq)
open Aperanton.SpinsOfSU2OnTheLattice4D (spinLevel)
open Aperanton.BallotMomentsOfSU2 (spinLevel_one_eq)

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep

/-! ## Section 1. Walks between two sites, and the gauge -/

section Walks

variable {G : Type*} [Group G] {M : Fin 3 → ℕ}

/-- The site where a step starts. -/
def stepSrc (x : Link3D M × Bool) : Site3D M :=
  if x.2 then shiftSite3D x.1.1 x.1.2 else x.1.1

/-- The site where a step ends. -/
def stepDst (x : Link3D M × Bool) : Site3D M :=
  if x.2 then x.1.1 else shiftSite3D x.1.1 x.1.2

/-- A walk from the site `a` to the site `b`: every step starts where the step before it
ends. -/
def Chained : Site3D M → List (Link3D M × Bool) → Site3D M → Prop
  | a, [], b => a = b
  | a, x :: g, b => stepSrc x = a ∧ Chained (stepDst x) g b

theorem dirVal_gauge3D (τ : Site3D M → G) (V : Link3D M → G) (x : Link3D M × Bool) :
    dirVal x.2 (gauge3D τ V x.1) =
      τ (stepSrc x) * dirVal x.2 (V x.1) * (τ (stepDst x))⁻¹ := by
  obtain ⟨e, b⟩ := x
  cases b
  · simp [stepSrc, stepDst, dirVal, gauge3D]
  · simp [stepSrc, stepDst, dirVal, gauge3D, mul_assoc]

/-- **The member along a walk under a change of gauge.** -/
theorem walkVal_gauge3D (τ : Site3D M → G) (V : Link3D M → G) :
    ∀ (g : List (Link3D M × Bool)) (a b : Site3D M), Chained a g b →
      walkVal g (gauge3D τ V) = τ a * walkVal g V * (τ b)⁻¹
  | [], a, b, h => by
      have hab : a = b := h
      subst hab
      simp [walkVal]
  | x :: g, a, b, h => by
      obtain ⟨h1, h2⟩ := h
      rw [walkVal_cons, walkVal_cons, dirVal_gauge3D, walkVal_gauge3D τ V g _ b h2, h1]
      group

end Walks

section Closed

variable {M : Fin 3 → ℕ}

/-- The character of a closed walk does not change under a change of gauge. -/
theorem charPlaq_walkVal_gauge3D (τ : Site3D M → SU2Group) (V : Link3D M → SU2Group)
    {g : List (Link3D M × Bool)} {a : Site3D M} (hg : Chained a g a) :
    χ (walkVal g (gauge3D τ V)) = χ (walkVal g V) := by
  rw [walkVal_gauge3D τ V g a a hg]
  exact charPlaq_conj SU2Group su2FundRep (τ a) (walkVal g V)

end Closed

/-! ## Section 2. One link at Wilson's weight -/

section LinkIntegral

theorem continuous_weight (β : ℝ) : Continuous fun g : SU2Group ↦ Real.exp (β * χ g) :=
  Real.continuous_exp.comp (continuous_const.mul (continuous_charPlaq SU2Group su2FundRep))

theorem integral_weight_mul_right (β : ℝ) (v : SU2Group) :
    ∫ y, Real.exp (β * χ (y * v)) ∂(probHaar SU2Group) = tiltZ χ β :=
  integral_mul_right_eq_self (μ := probHaar SU2Group)
    (fun g : SU2Group ↦ Real.exp (β * χ g)) v

/-- **The mean of the matrix of a link under the weight `exp (β χ (x S))`**, not normalised. -/
theorem integral_weight_rho (β : ℝ) (S : SU2Group) (A B : Matrix (Fin 2) (Fin 2) ℂ)
    (i j : Fin 2) :
    ∫ x, ((Real.exp (β * χ (x * S)) : ℝ) : ℂ) * (A * su2FundRep.ρ x * B) i j
        ∂(probHaar SU2Group) =
      ((tiltZ χ β : ℝ) : ℂ) * su2Level β * (A * su2FundRep.ρ S⁻¹ * B) i j := by
  have hfclass : ∀ h g : SU2Group,
      Real.exp (β * χ (h * g * h⁻¹)) = Real.exp (β * χ g) := fun h g ↦ by
    rw [charPlaq_conj SU2Group su2FundRep h g]
  have hpos : 0 < tiltZ χ β := tiltZ_pos (continuous_charPlaq SU2Group su2FundRep) β
  have hne : ∫ g, Real.exp (β * χ g) ∂(probHaar SU2Group) ≠ 0 := hpos.ne'
  have key : (∫ x, ((Real.exp (β * χ (x * S)) : ℝ) : ℂ) * (A * su2FundRep.ρ x * B) i j
        ∂(probHaar SU2Group)) /
        ((∫ x, Real.exp (β * χ (x * S)) ∂(probHaar SU2Group) : ℝ) : ℂ) =
      tiltLevel su2FundRep (fun g : SU2Group ↦ Real.exp (β * χ g)) *
        (A * su2FundRep.ρ S⁻¹ * B) i j :=
    tilted_link_mean (by norm_num : 0 < 2) su2FundRep
      su2FundRep_isSubspaceIrreducible.toIsSchurIrreducible (continuous_weight β) hfclass hne
      S A B i j
  rw [integral_weight_mul_right β S] at key
  have hZ : ((tiltZ χ β : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  rw [div_eq_iff hZ] at key
  rw [key]
  unfold su2Level
  ring

/-- **The same in a direction**: the matrix of the link, or of its inverse. -/
theorem integral_weight_dirRho (β : ℝ) (b : Bool) (v : SU2Group)
    (A B : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    ∫ y, ((Real.exp (β * χ (y * v⁻¹)) : ℝ) : ℂ) * (A * dirRho su2FundRep b y * B) i j
        ∂(probHaar SU2Group) =
      ((tiltZ χ β : ℝ) : ℂ) * su2Level β * (A * dirRho su2FundRep b v * B) i j := by
  cases b
  · have h := integral_weight_rho β v⁻¹ A B i j
    rw [inv_inv] at h
    exact h
  · have hd : ∀ y : SU2Group, dirRho su2FundRep true y = su2FundRep.ρ y⁻¹ := fun y ↦
      dirRho_eq_rho_dirVal su2FundRep true y
    simp only [hd]
    have hinv := integral_inv_eq_self
      (fun x : SU2Group ↦ ((Real.exp (β * χ (x⁻¹ * v⁻¹)) : ℝ) : ℂ) *
        (A * su2FundRep.ρ x * B) i j) (probHaar SU2Group)
    simp only [inv_inv] at hinv
    rw [hinv]
    have hw : ∀ x : SU2Group, Real.exp (β * χ (x⁻¹ * v⁻¹)) = Real.exp (β * χ (x * v)) := by
      intro x
      have h1 : x⁻¹ * v⁻¹ = (v * x)⁻¹ := by group
      have h2 : v * x = v * (x * v) * v⁻¹ := by group
      rw [h1, charPlaq_inv SU2Group su2FundRep, h2, charPlaq_conj SU2Group su2FundRep]
    simp only [hw]
    exact integral_weight_rho β v A B i j

end LinkIntegral

/-! ## Section 3. The product of the weights over a set of links -/

section Weights

variable {M : Fin 3 → ℕ}

/-- The product over the links `e` of a set of the weight `exp (β χ (U e (V e)⁻¹))`. -/
def wprod (β : ℝ) (V : Link3D M → SU2Group) (S : Finset (Link3D M))
    (U : Link3D M → SU2Group) : ℝ :=
  ∏ e ∈ S, Real.exp (β * χ (U e * (V e)⁻¹))

theorem continuous_wprod (β : ℝ) (V : Link3D M → SU2Group) (S : Finset (Link3D M)) :
    Continuous fun U : Link3D M → SU2Group ↦ wprod β V S U := by
  unfold wprod
  exact continuous_finsetProd _ fun e _ ↦ Real.continuous_exp.comp
    (continuous_const.mul ((continuous_charPlaq SU2Group su2FundRep).comp
      ((continuous_apply e).mul continuous_const)))

theorem wprod_update_of_mem (β : ℝ) (V : Link3D M → SU2Group) {S : Finset (Link3D M)}
    {e : Link3D M} (he : e ∈ S) (U : Link3D M → SU2Group) (y : SU2Group) :
    wprod β V S (Function.update U e y) =
      Real.exp (β * χ (y * (V e)⁻¹)) * wprod β V (S.erase e) U := by
  unfold wprod
  rw [← Finset.mul_prod_erase S _ he, Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun x hx ↦ ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]

theorem walkMat_update_of_not_mem (g : List (Link3D M × Bool)) {e : Link3D M}
    (he : e ∉ g.map Prod.fst) (U : Link3D M → SU2Group) (y : SU2Group) :
    walkMat su2FundRep g (Function.update U e y) = walkMat su2FundRep g U := by
  induction g with
  | nil => rfl
  | cons x g ih =>
      have hx : x.1 ≠ e := fun h ↦ he (List.mem_cons.mpr (Or.inl h.symm))
      have hg : e ∉ g.map Prod.fst := fun h ↦ he (List.mem_cons.mpr (Or.inr h))
      rw [walkMat_cons, walkMat_cons, ih hg, Function.update_of_ne hx]

theorem continuous_mul_walkMat_apply (P : Matrix (Fin 2) (Fin 2) ℂ)
    (g : List (Link3D M × Bool)) (i j : Fin 2) :
    Continuous fun U : Link3D M → SU2Group ↦ (P * walkMat su2FundRep g U) i j := by
  have h : ∀ U : Link3D M → SU2Group, (P * walkMat su2FundRep g U) i j =
      ∑ k : Fin 2, P i k * su2FundRep.ρ (walkVal g U) k j := fun U ↦ by
    rw [Matrix.mul_apply, walkMat_eq_rho]
  simp only [h]
  exact continuous_finsetSum _ fun k _ ↦
    continuous_const.mul ((su2FundRep.ρ_cont k j).comp (continuous_walkVal g))

end Weights

/-! ## Section 4. The integral over the slice of the product times a walk -/

section Product

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

local notation "μS" => sliceHaar3D SU2Group M

/-- The integral over the slice of the product of the weights over a set of links. -/
theorem integral_wprod (β : ℝ) (V : Link3D M → SU2Group) (S : Finset (Link3D M)) :
    ∫ U, ((wprod β V S U : ℝ) : ℂ) ∂μS = ((tiltZ χ β : ℝ) : ℂ) ^ S.card := by
  refine Finset.induction_on S ?_ ?_
  · have h : ∀ U : Link3D M → SU2Group, ((wprod β V ∅ U : ℝ) : ℂ) = 1 := fun U ↦ by
      simp [wprod]
    simp only [h, Finset.card_empty, pow_zero]
    rw [integral_const, probReal_univ, one_smul]
  · intro e S he ih
    have hF : Continuous fun U : Link3D M → SU2Group ↦
        ((wprod β V (insert e S) U : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (continuous_wprod β V (insert e S))
    rw [integral_slice_resample SU2Group e hF, Finset.card_insert_of_notMem he, pow_succ]
    have h : ∀ U : Link3D M → SU2Group,
        ∫ y, ((wprod β V (insert e S) (Function.update U e y) : ℝ) : ℂ)
            ∂(probHaar SU2Group) =
          ((wprod β V S U : ℝ) : ℂ) * ((tiltZ χ β : ℝ) : ℂ) := by
      intro U
      have h1 : ∀ y : SU2Group,
          ((wprod β V (insert e S) (Function.update U e y) : ℝ) : ℂ) =
            ((wprod β V S U : ℝ) : ℂ) * ((Real.exp (β * χ (y * (V e)⁻¹)) : ℝ) : ℂ) := by
        intro y
        rw [wprod_update_of_mem β V (Finset.mem_insert_self e S) U y, Finset.erase_insert he,
          Complex.ofReal_mul]
        ring
      simp only [h1]
      rw [integral_const_mul, integral_complex_ofReal, integral_weight_mul_right β (V e)⁻¹]
    simp only [h]
    rw [integral_mul_const, ih]

/-- **The product over the links times the matrix of a walk.** For a walk with different
links, all in the set `S`, and a fixed matrix `P`. -/
theorem integral_wprod_mul_walkMat (β : ℝ) (V : Link3D M → SU2Group) :
    ∀ (g : List (Link3D M × Bool)) (S : Finset (Link3D M)), (g.map Prod.fst).Nodup →
      (∀ e ∈ g.map Prod.fst, e ∈ S) → ∀ (P : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2),
      ∫ U, ((wprod β V S U : ℝ) : ℂ) * (P * walkMat su2FundRep g U) i j ∂μS =
        ((tiltZ χ β : ℝ) : ℂ) ^ S.card * su2Level β ^ g.length *
          (P * walkMat su2FundRep g V) i j
  | [], S, _, _, P, i, j => by
      have h : ∀ U : Link3D M → SU2Group,
          walkMat su2FundRep ([] : List (Link3D M × Bool)) U = 1 := fun U ↦ rfl
      simp only [h, List.length_nil, pow_zero, mul_one]
      rw [integral_mul_const, integral_wprod]
  | x :: g, S, hnd, hS, P, i, j => by
      have he : x.1 ∈ S := hS x.1 (List.mem_cons.mpr (Or.inl rfl))
      have hnd2 : x.1 ∉ g.map Prod.fst ∧ (g.map Prod.fst).Nodup := List.nodup_cons.mp hnd
      have hS' : ∀ e' ∈ g.map Prod.fst, e' ∈ S.erase x.1 := fun e' he' ↦
        Finset.mem_erase.mpr
          ⟨fun h ↦ hnd2.1 (h ▸ he'), hS e' (List.mem_cons.mpr (Or.inr he'))⟩
      have hF : Continuous fun U : Link3D M → SU2Group ↦
          ((wprod β V S U : ℝ) : ℂ) * (P * walkMat su2FundRep (x :: g) U) i j :=
        (Complex.continuous_ofReal.comp (continuous_wprod β V S)).mul
          (continuous_mul_walkMat_apply P _ i j)
      rw [integral_slice_resample SU2Group x.1 hF]
      have h : ∀ U : Link3D M → SU2Group,
          ∫ y, ((wprod β V S (Function.update U x.1 y) : ℝ) : ℂ) *
              (P * walkMat su2FundRep (x :: g) (Function.update U x.1 y)) i j
              ∂(probHaar SU2Group) =
            ((tiltZ χ β : ℝ) : ℂ) * su2Level β *
              (((wprod β V (S.erase x.1) U : ℝ) : ℂ) *
                (P * dirRho su2FundRep x.2 (V x.1) * walkMat su2FundRep g U) i j) := by
        intro U
        have h1 : ∀ y : SU2Group, ((wprod β V S (Function.update U x.1 y) : ℝ) : ℂ) *
              (P * walkMat su2FundRep (x :: g) (Function.update U x.1 y)) i j =
            ((wprod β V (S.erase x.1) U : ℝ) : ℂ) *
              (((Real.exp (β * χ (y * (V x.1)⁻¹)) : ℝ) : ℂ) *
                (P * dirRho su2FundRep x.2 y * walkMat su2FundRep g U) i j) := by
          intro y
          rw [wprod_update_of_mem β V he U y, walkMat_cons,
            walkMat_update_of_not_mem g hnd2.1 U y, Function.update_self, Complex.ofReal_mul,
            Matrix.mul_assoc]
          ring
        simp only [h1]
        rw [integral_const_mul,
          integral_weight_dirRho β x.2 (V x.1) P (walkMat su2FundRep g U) i j]
        ring
      simp only [h]
      have hpow : ((tiltZ χ β : ℝ) : ℂ) ^ S.card =
          ((tiltZ χ β : ℝ) : ℂ) ^ (S.erase x.1).card * ((tiltZ χ β : ℝ) : ℂ) := by
        rw [← pow_succ, Finset.card_erase_add_one he]
      rw [integral_const_mul,
        integral_wprod_mul_walkMat β V g (S.erase x.1) hnd2.2 hS'
          (P * dirRho su2FundRep x.2 (V x.1)) i j,
        hpow, walkMat_cons, List.length_cons, pow_succ, Matrix.mul_assoc]
      ring

/-- **The product over the links times the character of a walk.** -/
theorem integral_wprod_mul_charPlaq_walk (β : ℝ) (V : Link3D M → SU2Group)
    (g : List (Link3D M × Bool)) (S : Finset (Link3D M)) (hnd : (g.map Prod.fst).Nodup)
    (hS : ∀ e ∈ g.map Prod.fst, e ∈ S) :
    ∫ U, wprod β V S U * χ (walkVal g U) ∂μS =
      tiltZ χ β ^ S.card * spinLevel 1 β ^ g.length * χ (walkVal g V) := by
  have hchar : ∀ U : Link3D M → SU2Group, ((χ (walkVal g U) : ℝ) : ℂ) =
      ∑ i : Fin 2, ((1 : Matrix (Fin 2) (Fin 2) ℂ) * walkMat su2FundRep g U) i i := by
    intro U
    rw [← su2_char_eq, Matrix.one_mul, walkMat_eq_rho]
    rfl
  have hL : su2Level β = ((spinLevel 1 β : ℝ) : ℂ) := by
    rw [su2Level_eq, spinLevel_one_eq]
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  have h1 : ∀ U : Link3D M → SU2Group, ((wprod β V S U * χ (walkVal g U) : ℝ) : ℂ) =
      ∑ i : Fin 2, ((wprod β V S U : ℝ) : ℂ) *
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) * walkMat su2FundRep g U) i i := by
    intro U
    rw [Complex.ofReal_mul, hchar U, Finset.mul_sum]
  simp only [h1]
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin 2)),
      Integrable (fun U : Link3D M → SU2Group ↦ ((wprod β V S U : ℝ) : ℂ) *
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) * walkMat su2FundRep g U) i i) μS := fun i _ ↦
    ((Complex.continuous_ofReal.comp (continuous_wprod β V S)).mul
      (continuous_mul_walkMat_apply 1 g i i)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum _ hint]
  simp only [integral_wprod_mul_walkMat β V g S hnd hS 1]
  rw [← Finset.mul_sum, ← hchar V, hL, Complex.ofReal_mul, Complex.ofReal_mul,
    Complex.ofReal_pow, Complex.ofReal_pow]

end Product

/-! ## Section 5. The layer at Wilson's weight -/

section Layer

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

local notation "μS" => sliceHaar3D SU2Group M

/-- The time-like squares of one layer as a product of link weights of the second slice. -/
theorem tempW_eq_wprod_right (β : ℝ) (τ : Site3D M → SU2Group)
    (V W : Link3D M → SU2Group) :
    tempW SU2Group (wilsonP χ β) τ V W = wprod β (gauge3D τ⁻¹ V) Finset.univ W := by
  unfold tempW wprod
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  have h : τ e.1 * W e * (τ (shiftSite3D e.1 e.2))⁻¹ * (V e)⁻¹ =
      τ e.1 * (W e * (gauge3D τ⁻¹ V e)⁻¹) * (τ e.1)⁻¹ := by
    simp only [gauge3D, Pi.inv_apply]
    group
  change Real.exp (β * χ (τ e.1 * W e * (τ (shiftSite3D e.1 e.2))⁻¹ * (V e)⁻¹)) = _
  rw [h, charPlaq_conj SU2Group su2FundRep]

/-- The time-like squares of one layer as a product of link weights of the first slice. -/
theorem tempW_eq_wprod_left (β : ℝ) (τ : Site3D M → SU2Group)
    (V W : Link3D M → SU2Group) :
    tempW SU2Group (wilsonP χ β) τ V W = wprod β (gauge3D τ W) Finset.univ V := by
  unfold tempW wprod
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  have h : V e * (gauge3D τ W e)⁻¹ =
      (τ e.1 * W e * (τ (shiftSite3D e.1 e.2))⁻¹ * (V e)⁻¹)⁻¹ := by
    simp only [gauge3D]
    group
  change Real.exp (β * χ (τ e.1 * W e * (τ (shiftSite3D e.1 e.2))⁻¹ * (V e)⁻¹)) = _
  rw [h, charPlaq_inv SU2Group su2FundRep]

/-- The level of the constant function at Wilson's weight is a power of the total of the
weight. -/
theorem vacLevel_wilsonP (β : ℝ) :
    vacLevel SU2Group M (wilsonP χ β) =
      tiltZ χ β ^ (Finset.univ : Finset (Link3D M)).card := by
  have h : ∀ e : Link3D M,
      ∫ u, wilsonP χ β (tempPlane e.2) u ∂(probHaar SU2Group) = tiltZ χ β := fun _ ↦ rfl
  unfold vacLevel
  simp only [h, Finset.prod_const]

/-- **The character of a closed walk is an eigenfunction of the layer**, the second slice
integrated. -/
theorem integral_layerOf_mul_charPlaq_walk_right (β : ℝ) {g : List (Link3D M × Bool)}
    {a : Site3D M} (hg : Chained a g a) (hnd : (g.map Prod.fst).Nodup)
    (V : Link3D M → SU2Group) :
    ∫ W, layerOf SU2Group M (wilsonP χ β) V W * χ (walkVal g W) ∂μS =
      vacLevel SU2Group M (wilsonP χ β) * spinLevel 1 β ^ g.length * χ (walkVal g V) := by
  have hw : ∀ p, Continuous (wilsonP χ β p) := fun _ ↦ continuous_weight β
  have hc : Continuous fun q : (Link3D M → SU2Group) × (Site3D M → SU2Group) ↦
      tempW SU2Group (wilsonP χ β) q.2 V q.1 * χ (walkVal g q.1) :=
    (continuous_tempW_comp SU2Group hw continuous_snd continuous_const continuous_fst).mul
      ((continuous_charPlaq SU2Group su2FundRep).comp
        ((continuous_walkVal g).comp continuous_fst))
  have h1 : ∀ W : Link3D M → SU2Group,
      layerOf SU2Group M (wilsonP χ β) V W * χ (walkVal g W) =
        ∫ τ, tempW SU2Group (wilsonP χ β) τ V W * χ (walkVal g W)
          ∂(siteHaar3D SU2Group M) := by
    intro W
    unfold layerOf
    rw [integral_mul_const]
  simp only [h1]
  rw [integral_integral_swap
    (f := fun (W : Link3D M → SU2Group) (τ : Site3D M → SU2Group) ↦
      tempW SU2Group (wilsonP χ β) τ V W * χ (walkVal g W))
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  have h2 : ∀ τ : Site3D M → SU2Group,
      ∫ W, tempW SU2Group (wilsonP χ β) τ V W * χ (walkVal g W) ∂μS =
        vacLevel SU2Group M (wilsonP χ β) * spinLevel 1 β ^ g.length *
          χ (walkVal g V) := by
    intro τ
    simp only [tempW_eq_wprod_right β τ V]
    rw [integral_wprod_mul_charPlaq_walk β (gauge3D τ⁻¹ V) g Finset.univ hnd
      (fun e _ ↦ Finset.mem_univ e), charPlaq_walkVal_gauge3D τ⁻¹ V hg, vacLevel_wilsonP]
  simp only [h2]
  rw [integral_const, probReal_univ, one_smul]

/-- **The character of a closed walk is an eigenfunction of the layer**, the first slice
integrated. -/
theorem integral_layerOf_mul_charPlaq_walk_left (β : ℝ) {g : List (Link3D M × Bool)}
    {a : Site3D M} (hg : Chained a g a) (hnd : (g.map Prod.fst).Nodup)
    (W : Link3D M → SU2Group) :
    ∫ V, layerOf SU2Group M (wilsonP χ β) V W * χ (walkVal g V) ∂μS =
      vacLevel SU2Group M (wilsonP χ β) * spinLevel 1 β ^ g.length * χ (walkVal g W) := by
  have hw : ∀ p, Continuous (wilsonP χ β p) := fun _ ↦ continuous_weight β
  have hc : Continuous fun q : (Link3D M → SU2Group) × (Site3D M → SU2Group) ↦
      tempW SU2Group (wilsonP χ β) q.2 q.1 W * χ (walkVal g q.1) :=
    (continuous_tempW_comp SU2Group hw continuous_snd continuous_fst continuous_const).mul
      ((continuous_charPlaq SU2Group su2FundRep).comp
        ((continuous_walkVal g).comp continuous_fst))
  have h1 : ∀ V : Link3D M → SU2Group,
      layerOf SU2Group M (wilsonP χ β) V W * χ (walkVal g V) =
        ∫ τ, tempW SU2Group (wilsonP χ β) τ V W * χ (walkVal g V)
          ∂(siteHaar3D SU2Group M) := by
    intro V
    unfold layerOf
    rw [integral_mul_const]
  simp only [h1]
  rw [integral_integral_swap
    (f := fun (V : Link3D M → SU2Group) (τ : Site3D M → SU2Group) ↦
      tempW SU2Group (wilsonP χ β) τ V W * χ (walkVal g V))
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  have h2 : ∀ τ : Site3D M → SU2Group,
      ∫ V, tempW SU2Group (wilsonP χ β) τ V W * χ (walkVal g V) ∂μS =
        vacLevel SU2Group M (wilsonP χ β) * spinLevel 1 β ^ g.length *
          χ (walkVal g W) := by
    intro τ
    simp only [fun V : Link3D M → SU2Group ↦ tempW_eq_wprod_left β τ V W]
    rw [integral_wprod_mul_charPlaq_walk β (gauge3D τ W) g Finset.univ hnd
      (fun e _ ↦ Finset.mem_univ e), charPlaq_walkVal_gauge3D τ W hg, vacLevel_wilsonP]
  simp only [h2]
  rw [integral_const, probReal_univ, one_smul]

end Layer

end

end Aperanton.CharactersOfClosedWalksAreEigenfunctionsOfTheLayerOfSU2OnTheSlice4D
