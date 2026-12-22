/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FamilyOfBondsOfSU2FollowedThroughTheGaugeMembersOfTheSitesOfTheSliceAtEveryNumberOfEnds4D
import Aperanton.CharactersOfEverySpinOfSU2OnTheLatticeAndTheirOrthonormality4D

/-!
# The mean over the gauge members of a product of characters of every spin of bonds of SU(2)
is not negative

Namespace `Aperanton.PositivityOfTheSpinCharactersOfBonds4D`.

A bond is two sites `a`, `c` of the slice and a member `W` of SU(2); its member under the
gauge members `τ` of the sites is `τ a · W · (τ c)⁻¹ · W⁻¹`. For a finite family of bonds, each
with a spin `m i / 2`:

    0 ≤ ∫ dτ ∏_i χ_{m i} (τ (a i) · W i · (τ (c i))⁻¹ · (W i)⁻¹),

the integral over the gauge members of all the sites, with `χ_m = spinChar m` the character of
the spin `m / 2`. No condition is asked of the sites, the members or the spins.

* `IsGram H`: the kernel `H σ τ` is a finite sum of products `U j τ · conj (U j σ)` of
  continuous functions. `isGram_one`, `IsGram.mul`, `IsGram.prod`: the constant one, products.
  `IsGram.integral_site`: the double integral of such a kernel over the gauge members is a
  real number that is not negative.
* `char_mul_inv`: the character of `g h⁻¹` in a unitary representation is the sum over the
  entries of `ρ(g)` times the conjugate of `ρ(h)`.
* `spinChar_translate`: the character of a bond at the gauge members `σ⁻¹ τ` is the character
  of `gB τ · (gB σ)⁻¹`, with `gB τ = τ a · W · (τ c)⁻¹`. `isGram_bond`: it is a kernel of the
  kind above.
* `integral_prod_spinChar_nonneg`: THE STATEMENT.
* `spinChar_two`: `χ_2 = χ² − 1`.
* `integral_spinChars_mul_prodF_nonneg`: the same with a family of single bonds with
  coefficients that are not negative (`prodF` of the module of the family of bonds).
* `integral_sq_sub_one_mul_prodF_nonneg`: the same with the factors `bondF² − 1` of the spin
  one.
* `integral_bond_mul_spinChars_mul_prodF_nonneg`: the same with one more bond as a factor.

The proof: the integrand `F` at `σ⁻¹ τ` is a product of kernels `U τ · conj (U σ)` (the
entries of the representations at `gB τ`, by the invariance of a character under conjugation),
the Haar measure of the gauge members is invariant under `τ ↦ σ⁻¹ τ`, so `∫ F` is the double
integral of `F (σ⁻¹ τ)`, a sum of squares of absolute values.
-/

set_option autoImplicit false

open MeasureTheory
open scoped Matrix ComplexConjugate

namespace Aperanton.PositivityOfTheSpinCharactersOfBonds4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.BondThroughTheGaugeMembersOfTheSlice4D
open Aperanton.FamilyOfBondsThroughTheGaugeMembersOfTheSlice4D
open Aperanton.SpinsOfSU2OnTheLattice4D

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep

/-! ## Section 1. Kernels that are finite sums of products of a function and its conjugate -/

/-- The kernel `H σ τ` is a finite sum of products `U j τ * conj (U j σ)` of continuous
functions. -/
def IsGram {X : Type*} [TopologicalSpace X] (H : X → X → ℂ) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (U : κ → X → ℂ), (∀ j, Continuous (U j)) ∧
    ∀ σ τ, H σ τ = ∑ j, U j τ * conj (U j σ)

theorem isGram_one {X : Type*} [TopologicalSpace X] : IsGram fun _ _ : X ↦ (1 : ℂ) :=
  ⟨Unit, inferInstance, fun _ _ ↦ 1, fun _ ↦ continuous_const, fun _ _ ↦ by simp⟩

theorem IsGram.mul {X : Type*} [TopologicalSpace X] {H K : X → X → ℂ} (hH : IsGram H)
    (hK : IsGram K) : IsGram fun σ τ ↦ H σ τ * K σ τ := by
  obtain ⟨κ₁, _, U, hU, eH⟩ := hH
  obtain ⟨κ₂, _, V, hV, eK⟩ := hK
  refine ⟨κ₁ × κ₂, inferInstance, fun p x ↦ U p.1 x * V p.2 x,
    fun p ↦ (hU p.1).mul (hV p.2), fun σ τ ↦ ?_⟩
  change H σ τ * K σ τ =
    ∑ p : κ₁ × κ₂, U p.1 τ * V p.2 τ * conj (U p.1 σ * V p.2 σ)
  rw [eH, eK, Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul]
  ring

theorem IsGram.prod {X : Type*} [TopologicalSpace X] {ι : Type*} (B : Finset ι)
    (H : ι → X → X → ℂ) (h : ∀ i ∈ B, IsGram (H i)) :
    IsGram fun σ τ ↦ ∏ i ∈ B, H i σ τ := by
  classical
  induction B using Finset.induction_on with
  | empty =>
    have e : (fun σ τ : X ↦ ∏ i ∈ (∅ : Finset ι), H i σ τ) =
        fun _ _ ↦ (1 : ℂ) := by
      funext σ τ
      exact Finset.prod_empty
    rw [e]
    exact isGram_one
  | insert i B hi ih =>
    have e : (fun σ τ : X ↦ ∏ j ∈ insert i B, H j σ τ) =
        fun σ τ ↦ H i σ τ * ∏ j ∈ B, H j σ τ := by
      funext σ τ
      exact Finset.prod_insert hi
    rw [e]
    exact (h i (Finset.mem_insert_self i B)).mul
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- The double integral over the gauge members of a kernel that is a finite sum of products of
a function and its conjugate is a real number that is not negative. -/
theorem IsGram.integral_site {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    {H : (Site3D M → SU2Group) → (Site3D M → SU2Group) → ℂ} (hH : IsGram H) :
    ∃ r : ℝ, 0 ≤ r ∧
      ∫ σ, ∫ τ, H σ τ ∂(siteHaar3D SU2Group M) ∂(siteHaar3D SU2Group M) = (r : ℂ) := by
  obtain ⟨κ, _, U, hU, eH⟩ := hH
  have hi : ∀ j, Integrable (U j) (siteHaar3D SU2Group M) := fun j ↦
    (hU j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hic : ∀ j, Integrable (fun σ ↦ conj (U j σ)) (siteHaar3D SU2Group M) := fun j ↦
    (Complex.continuous_conj.comp (hU j)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine ⟨∑ j, Complex.normSq (∫ τ, U j τ ∂(siteHaar3D SU2Group M)),
    Finset.sum_nonneg fun j _ ↦ Complex.normSq_nonneg _, ?_⟩
  have h1 : ∀ σ : Site3D M → SU2Group, ∫ τ, H σ τ ∂(siteHaar3D SU2Group M) =
      ∑ j, (∫ τ, U j τ ∂(siteHaar3D SU2Group M)) * conj (U j σ) := by
    intro σ
    simp only [eH]
    rw [integral_finsetSum _ fun j _ ↦ (hi j).mul_const _]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact integral_mul_const _ _
  simp only [h1]
  rw [integral_finsetSum _ fun j _ ↦ (hic j).const_mul _]
  push_cast
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, integral_conj, Complex.mul_conj]

/-! ## Section 2. The character of `g h⁻¹` in a unitary representation -/

/-- The character of `g h⁻¹` is the sum over the entries of `ρ(g)` times the conjugate of
`ρ(h)`. -/
theorem char_mul_inv {d : ℕ} (R : ContUnitaryRep SU2Group d) (g h : SU2Group) :
    R.char (g * h⁻¹) = ∑ p : Fin d × Fin d, R.ρ g p.1 p.2 * conj (R.ρ h p.1 p.2) := by
  unfold ContUnitaryRep.char
  rw [R.ρ_mul, R.ρ_inv, Matrix.trace, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.conjTranspose_apply]
  rfl

/-! ## Section 3. The character of a bond as a kernel in two families of gauge members -/

/-- The member of the group between the two gauge members of a bond. -/
def gB {M : Fin 3 → ℕ} (τ : Site3D M → SU2Group) (a c : Site3D M) (W : SU2Group) :
    SU2Group :=
  τ a * W * (τ c)⁻¹

theorem continuous_gB {M : Fin 3 → ℕ} (a c : Site3D M) (W : SU2Group) :
    Continuous fun τ : Site3D M → SU2Group ↦ gB τ a c W := by
  unfold gB
  exact ((continuous_apply a).mul continuous_const).mul (continuous_apply c).inv

/-- The character of a bond at the gauge members `σ⁻¹ τ`. -/
theorem spinChar_translate {M : Fin 3 → ℕ} (m : ℕ) (σ τ : Site3D M → SU2Group)
    (a c : Site3D M) (W : SU2Group) :
    spinChar m ((σ⁻¹ * τ) a * W * ((σ⁻¹ * τ) c)⁻¹ * W⁻¹) =
      spinChar m (gB τ a c W * (gB σ a c W)⁻¹) := by
  have e : (σ⁻¹ * τ) a * W * ((σ⁻¹ * τ) c)⁻¹ * W⁻¹ =
      (σ a)⁻¹ * (gB τ a c W * (gB σ a c W)⁻¹) * ((σ a)⁻¹)⁻¹ := by
    simp only [Pi.mul_apply, Pi.inv_apply, gB]
    group
  rw [e, spinChar_conj]

theorem isGram_bond {M : Fin 3 → ℕ} (m : ℕ) (a c : Site3D M) (W : SU2Group) :
    IsGram fun σ τ : Site3D M → SU2Group ↦
      ((spinChar m ((σ⁻¹ * τ) a * W * ((σ⁻¹ * τ) c)⁻¹ * W⁻¹) : ℝ) : ℂ) := by
  refine ⟨Fin (m + 1) × Fin (m + 1), inferInstance,
    fun p τ ↦ (spinRep m).ρ (gB τ a c W) p.1 p.2,
    fun p ↦ ((spinRep m).ρ_cont p.1 p.2).comp (continuous_gB a c W), fun σ τ ↦ ?_⟩
  change ((spinChar m ((σ⁻¹ * τ) a * W * ((σ⁻¹ * τ) c)⁻¹ * W⁻¹) : ℝ) : ℂ) =
    ∑ p : Fin (m + 1) × Fin (m + 1),
      (spinRep m).ρ (gB τ a c W) p.1 p.2 * conj ((spinRep m).ρ (gB σ a c W) p.1 p.2)
  rw [spinChar_translate, ← spinRep_char, char_mul_inv]

/-! ## Section 4. The statement -/

/-- The product over a family of bonds of the characters of their spins. -/
def spinProd {M : Fin 3 → ℕ} {ι : Type*} (B : Finset ι) (m : ι → ℕ) (a c : ι → Site3D M)
    (W : ι → SU2Group) (τ : Site3D M → SU2Group) : ℝ :=
  ∏ i ∈ B, spinChar (m i) (τ (a i) * W i * (τ (c i))⁻¹ * (W i)⁻¹)

/-- **The mean over the gauge members of a product of characters of every spin of bonds is not
negative.** -/
theorem integral_prod_spinChar_nonneg {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*}
    (B : Finset ι) (m : ι → ℕ) (a c : ι → Site3D M) (W : ι → SU2Group) :
    0 ≤ ∫ τ, ∏ i ∈ B, spinChar (m i) (τ (a i) * W i * (τ (c i))⁻¹ * (W i)⁻¹)
      ∂(siteHaar3D SU2Group M) := by
  let _inst : Measure.IsMulLeftInvariant (siteHaar3D SU2Group M) := by
    unfold siteHaar3D; infer_instance
  have hG : IsGram fun σ τ : Site3D M → SU2Group ↦
      ((spinProd B m a c W (σ⁻¹ * τ) : ℝ) : ℂ) := by
    have e : (fun σ τ : Site3D M → SU2Group ↦ ((spinProd B m a c W (σ⁻¹ * τ) : ℝ) : ℂ)) =
        fun σ τ ↦ ∏ i ∈ B, ((spinChar (m i)
          ((σ⁻¹ * τ) (a i) * W i * ((σ⁻¹ * τ) (c i))⁻¹ * (W i)⁻¹) : ℝ) : ℂ) := by
      funext σ τ
      unfold spinProd
      exact Complex.ofReal_prod _ _
    rw [e]
    exact IsGram.prod B _ fun i _ ↦ isGram_bond (m i) (a i) (c i) (W i)
  obtain ⟨r, hr0, hr⟩ := hG.integral_site
  have h1 : ∀ σ : Site3D M → SU2Group,
      ∫ τ, ((spinProd B m a c W (σ⁻¹ * τ) : ℝ) : ℂ) ∂(siteHaar3D SU2Group M) =
        ((∫ τ, spinProd B m a c W τ ∂(siteHaar3D SU2Group M) : ℝ) : ℂ) := by
    intro σ
    rw [integral_mul_left_eq_self
      (fun τ : Site3D M → SU2Group ↦ ((spinProd B m a c W τ : ℝ) : ℂ)) σ⁻¹]
    exact integral_ofReal
  simp only [h1] at hr
  have h2 : ((∫ τ, spinProd B m a c W τ ∂(siteHaar3D SU2Group M) : ℝ) : ℂ) = (r : ℂ) := by
    rw [← hr]
    simp
  have h3 : ∫ τ, spinProd B m a c W τ ∂(siteHaar3D SU2Group M) = r :=
    Complex.ofReal_injective h2
  change 0 ≤ ∫ τ, spinProd B m a c W τ ∂(siteHaar3D SU2Group M)
  rw [h3]
  exact hr0

/-! ## Section 5. The spin one, and families of single bonds -/

theorem spinChar_two (g : SU2Group) : spinChar 2 g = χ g ^ 2 - 1 := by
  have h : spinChar 2 g = χ g * spinChar 1 g - spinChar 0 g := spinChar_add_two 0 g
  rw [h, spinChar_one, spinChar_zero]
  ring

/-- **The same with a family of single bonds.** A product of characters of spins of bonds times
the product of a family of single bonds with coefficients that are not negative. -/
theorem integral_spinChars_mul_prodF_nonneg {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    {ι κ : Type*} (R : Finset κ) (n : κ → ℕ) (a₁ c₁ : κ → Site3D M) (W₁ : κ → SU2Group)
    (t : ι → ℝ) (src dst : ι → Site3D M) (W : ι → SU2Group) (B : Finset ι)
    (ht : ∀ i ∈ B, 0 ≤ t i) :
    0 ≤ ∫ τ, (∏ j ∈ R, spinChar (n j) (τ (a₁ j) * W₁ j * (τ (c₁ j))⁻¹ * (W₁ j)⁻¹)) *
        prodF t src dst W B τ ∂(siteHaar3D SU2Group M) := by
  have e : ∀ τ : Site3D M → SU2Group,
      (∏ j ∈ R, spinChar (n j) (τ (a₁ j) * W₁ j * (τ (c₁ j))⁻¹ * (W₁ j)⁻¹)) *
          prodF t src dst W B τ =
        (∏ i ∈ B, (2 * t i)) *
          ∏ x ∈ R.disjSum B, spinChar (Sum.elim n (fun _ ↦ 1) x)
            (τ (Sum.elim a₁ src x) * Sum.elim W₁ W x * (τ (Sum.elim c₁ dst x))⁻¹ *
              (Sum.elim W₁ W x)⁻¹) := by
    intro τ
    rw [Finset.prod_disjSum]
    unfold prodF bondF
    simp only [Sum.elim_inl, Sum.elim_inr, spinChar_one]
    rw [Finset.prod_mul_distrib]
    ring
  simp only [e]
  rw [integral_const_mul]
  exact mul_nonneg (Finset.prod_nonneg fun i hi ↦ mul_nonneg (by norm_num) (ht i hi))
    (integral_prod_spinChar_nonneg _ _ _ _ _)

/-- **The same with factors of the spin one.** A product of factors `bondF² − 1` times the
product of a family of single bonds with coefficients that are not negative. -/
theorem integral_sq_sub_one_mul_prodF_nonneg {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    {ι κ : Type*} (R : Finset κ) (a₁ c₁ : κ → Site3D M) (W₁ : κ → SU2Group)
    (t : ι → ℝ) (src dst : ι → Site3D M) (W : ι → SU2Group) (B : Finset ι)
    (ht : ∀ i ∈ B, 0 ≤ t i) :
    0 ≤ ∫ τ, (∏ j ∈ R, (bondF τ (a₁ j) (c₁ j) (W₁ j) ^ 2 - 1)) *
        prodF t src dst W B τ ∂(siteHaar3D SU2Group M) := by
  have h := integral_spinChars_mul_prodF_nonneg R (fun _ ↦ 2) a₁ c₁ W₁ t src dst W B ht
  simp only [spinChar_two] at h
  exact h

/-- **The same with one more bond.** -/
theorem integral_bond_mul_spinChars_mul_prodF_nonneg {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    {ι κ : Type*} (a₀ c₀ : Site3D M) (W₀ : SU2Group)
    (R : Finset κ) (n : κ → ℕ) (a₁ c₁ : κ → Site3D M) (W₁ : κ → SU2Group)
    (t : ι → ℝ) (src dst : ι → Site3D M) (W : ι → SU2Group) (B : Finset ι)
    (ht : ∀ i ∈ B, 0 ≤ t i) :
    0 ≤ ∫ τ, bondF τ a₀ c₀ W₀ *
        ((∏ j ∈ R, spinChar (n j) (τ (a₁ j) * W₁ j * (τ (c₁ j))⁻¹ * (W₁ j)⁻¹)) *
          prodF t src dst W B τ) ∂(siteHaar3D SU2Group M) := by
  have h := integral_spinChars_mul_prodF_nonneg
    ((Finset.univ : Finset Unit).disjSum R) (Sum.elim (fun _ ↦ 1) n)
    (Sum.elim (fun _ ↦ a₀) a₁) (Sum.elim (fun _ ↦ c₀) c₁) (Sum.elim (fun _ ↦ W₀) W₁)
    t src dst W B ht
  have e : ∀ τ : Site3D M → SU2Group,
      (∏ x ∈ (Finset.univ : Finset Unit).disjSum R,
          spinChar (Sum.elim (fun _ ↦ 1) n x)
            (τ (Sum.elim (fun _ ↦ a₀) a₁ x) * Sum.elim (fun _ ↦ W₀) W₁ x *
              (τ (Sum.elim (fun _ ↦ c₀) c₁ x))⁻¹ * (Sum.elim (fun _ ↦ W₀) W₁ x)⁻¹)) *
          prodF t src dst W B τ =
        bondF τ a₀ c₀ W₀ *
          ((∏ j ∈ R, spinChar (n j) (τ (a₁ j) * W₁ j * (τ (c₁ j))⁻¹ * (W₁ j)⁻¹)) *
            prodF t src dst W B τ) := by
    intro τ
    rw [Finset.prod_disjSum]
    simp only [Sum.elim_inl, Sum.elim_inr, Finset.univ_unique, Finset.prod_singleton,
      spinChar_one]
    unfold bondF
    ring
  simp only [e] at h
  exact h

end

end Aperanton.PositivityOfTheSpinCharactersOfBonds4D
