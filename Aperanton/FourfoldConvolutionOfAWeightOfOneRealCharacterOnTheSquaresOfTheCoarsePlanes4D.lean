/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FineSquaresOfTheCoarsePlanesUnderTheBlockFieldAndTheCoarseWeightTheyCarry4D
import Aperanton.EnarmogeWeingartenCumulantGap

/-!
# The fourfold convolution of a weight of one character, in closed form

Namespace
`Aperanton.FourfoldConvolutionOfAWeightOfOneRealCharacterOnTheSquaresOfTheCoarsePlanes4D`.

The fine squares of the coarse planes carry to each coarse square the fourfold convolution of
their weight (`integral_prod_univ_fineQuad_mul_comp_pathBlockConf`). Here that convolution is
computed for the weights `a + b s`, where `s` is a function with `s ⋆ s = κ s` and mean zero:
the real character of an irreducible representation of dimension `d ≥ 2` is one, with
`κ = 1/d`.

* `hconv_affine`: for a continuous `s` with `hconv G s s x = κ * s x` at every `x` and
  `∫ s = 0`, `(a + b s) ⋆ (a' + b' s) = a a' + b b' κ s`.
* `conv4_affine`: under the same hypotheses, `conv4 (a + b s) = a ^ 4 + b ^ 4 κ ^ 3 s`.
* `integral_prod_fineQuad_affine_mul_comp_pathBlockConf`: on a fine box of the doubled sides,
  for such an `s` that is a class function and a continuous `F` of the coarse configurations,
  the integral over the fine box of the product of `a + b s` over the four fine squares of
  every coarse square, times `F` of the block field, is the integral over the coarse box of
  the product of `a ^ 4 + b ^ 4 κ ^ 3 s` over the coarse squares, times `F`.
* `hconv_charPlaq_self`: for a representation `R` of dimension `d > 0` that is irreducible in
  the sense of Schur and has a real character, `charPlaq ⋆ charPlaq = (1/d) charPlaq`.
* `conv4_affine_charPlaq`, `integral_prod_fineQuad_affine_charPlaq_mul_comp_pathBlockConf`: for
  an irreducible representation of dimension `d ≥ 2` with a real character, the two statements
  above with `κ = 1/d`: the weight `a + b χ` on the fine squares of the coarse planes is the
  weight `a ^ 4 + (b ^ 4 / d ^ 3) χ` on the coarse squares.
-/

set_option autoImplicit false

open Filter MeasureTheory

namespace Aperanton.FourfoldConvolutionOfAWeightOfOneRealCharacterOnTheSquaresOfTheCoarsePlanes4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.FineSquaresOfTheCoarsePlanesUnderTheBlockFieldAndTheCoarseWeightTheyCarry4D
open Aperanton.BondMoveDecimation4D (hconv continuous_hconv hconv_conj)
open Aperanton.EnarmogeWeingarten (schur_real_character_convolution)
open Aperanton.Psychrotes (integral_charPlaq_eq_zero)

noncomputable section

/-! ## Part 1. The convolution of two weights `a + b s` -/

section Algebra

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

omit [T2Space G] [SecondCountableTopology G] in
/-- The integral of a function at `x y⁻¹` over `y` is its integral. -/
private lemma integral_mul_inv (φ : G → ℝ) (x : G) :
    ∫ y : G, φ (x * y⁻¹) ∂(probHaar G) = ∫ y : G, φ y ∂(probHaar G) :=
  calc ∫ y : G, φ (x * y⁻¹) ∂(probHaar G)
      = ∫ y : G, φ (x * y) ∂(probHaar G) :=
        integral_inv_eq_self (fun y : G ↦ φ (x * y)) (probHaar G)
    _ = ∫ y : G, φ y ∂(probHaar G) := integral_mul_left_eq_self (μ := probHaar G) φ x

omit [T2Space G] [SecondCountableTopology G] in
/-- **The convolution of two weights `a + b s`.** For a continuous `s` with `s ⋆ s = κ s` and
    mean zero, `(a + b s) ⋆ (a' + b' s) = a a' + b b' κ s`. -/
theorem hconv_affine {s : G → ℝ} (hs : Continuous s) {κ : ℝ}
    (hss : ∀ x : G, hconv G s s x = κ * s x) (hmean : ∫ g : G, s g ∂(probHaar G) = 0)
    (a b a' b' : ℝ) (x : G) :
    hconv G (fun g : G ↦ a + b * s g) (fun g : G ↦ a' + b' * s g) x =
      a * a' + b * b' * κ * s x := by
  have hI1 : Integrable (fun y : G ↦ s (x * y⁻¹)) (probHaar G) :=
    continuous_integrable_probHaar (hs.comp (continuous_const.mul continuous_inv))
  have hI2 : Integrable (fun y : G ↦ s y) (probHaar G) := continuous_integrable_probHaar hs
  have hI3 : Integrable (fun y : G ↦ s (x * y⁻¹) * s y) (probHaar G) :=
    continuous_integrable_probHaar ((hs.comp (continuous_const.mul continuous_inv)).mul hs)
  have h1 : ∫ y : G, s (x * y⁻¹) ∂(probHaar G) = 0 := (integral_mul_inv s x).trans hmean
  have h3 : ∫ y : G, s (x * y⁻¹) * s y ∂(probHaar G) = κ * s x := hss x
  have iA : Integrable (fun _ : G ↦ a * a') (probHaar G) := integrable_const _
  have iB : Integrable (fun y : G ↦ a * b' * s y) (probHaar G) := hI2.const_mul _
  have iC : Integrable (fun y : G ↦ b * a' * s (x * y⁻¹)) (probHaar G) := hI1.const_mul _
  have iD : Integrable (fun y : G ↦ b * b' * (s (x * y⁻¹) * s y)) (probHaar G) :=
    hI3.const_mul _
  have iAB : Integrable (fun y : G ↦ a * a' + a * b' * s y) (probHaar G) := iA.add iB
  have iABC : Integrable (fun y : G ↦ a * a' + a * b' * s y + b * a' * s (x * y⁻¹))
      (probHaar G) := iAB.add iC
  have hsum : ∫ y : G, (a * a' + a * b' * s y + b * a' * s (x * y⁻¹) +
        b * b' * (s (x * y⁻¹) * s y)) ∂(probHaar G) =
      a * a' + a * b' * 0 + b * a' * 0 + b * b' * (κ * s x) := by
    rw [integral_add iABC iD, integral_add iAB iC, integral_add iA iB, integral_const,
      integral_const_mul, integral_const_mul, integral_const_mul, hmean, h1, h3,
      probReal_univ, one_smul]
  calc hconv G (fun g : G ↦ a + b * s g) (fun g : G ↦ a' + b' * s g) x
      = ∫ y : G, (a * a' + a * b' * s y + b * a' * s (x * y⁻¹) +
          b * b' * (s (x * y⁻¹) * s y)) ∂(probHaar G) := by
        unfold hconv
        refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
        dsimp only
        ring
    _ = a * a' + a * b' * 0 + b * a' * 0 + b * b' * (κ * s x) := hsum
    _ = a * a' + b * b' * κ * s x := by ring

omit [T2Space G] [SecondCountableTopology G] in
/-- **The fourfold convolution of a weight `a + b s`.** For a continuous `s` with
    `s ⋆ s = κ s` and mean zero, `conv4 (a + b s) = a ^ 4 + b ^ 4 κ ^ 3 s`. -/
theorem conv4_affine {s : G → ℝ} (hs : Continuous s) {κ : ℝ}
    (hss : ∀ x : G, hconv G s s x = κ * s x) (hmean : ∫ g : G, s g ∂(probHaar G) = 0)
    (a b : ℝ) (x : G) :
    conv4 (fun g : G ↦ a + b * s g) x = a ^ 4 + b ^ 4 * κ ^ 3 * s x := by
  have h2 : hconv G (fun g : G ↦ a + b * s g) (fun g : G ↦ a + b * s g) =
      fun g : G ↦ a * a + b * b * κ * s g := by
    funext y
    exact hconv_affine hs hss hmean a b a b y
  unfold conv4
  rw [h2, hconv_affine hs hss hmean (a * a) (b * b * κ) (a * a) (b * b * κ) x]
  ring

end Algebra

/-! ## Part 2. The weight `a + b s` on the fine squares of the coarse planes -/

section Planes

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]

/-- **The weight `a + b s` on the fine squares of the coarse planes is the weight
    `a ^ 4 + b ^ 4 κ ^ 3 s` on the coarse squares.** On a fine box of the doubled sides, for a
    continuous class function `s` with `s ⋆ s = κ s` and mean zero, reals `a`, `b` and a
    continuous `F` of the coarse configurations: the integral over the fine box of the product
    of `a + b s` over the four fine squares of every coarse square, times `F` of the block
    field, is the integral over the coarse box of the product of `a ^ 4 + b ^ 4 κ ^ 3 s` over
    the coarse squares, times `F`. -/
theorem integral_prod_fineQuad_affine_mul_comp_pathBlockConf [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ} (hs : Continuous s)
    (hsc : ∀ g u : G, s (g * u * g⁻¹) = s u) {κ : ℝ}
    (hss : ∀ x : G, hconv G s s x = κ * s x) (hmean : ∫ g : G, s g ∂(probHaar G) = 0)
    (a b : ℝ) {F : (Link4D Nc → G) → ℝ} (hF : Continuous F) :
    ∫ U : Link4D Nf → G,
        (∏ P : Plaquette4D Nc, fineQuad (Nf := Nf) (fun g : G ↦ a + b * s g) P U) *
          F (pathBlockConf G (Nc := Nc) U) ∂(linkHaar4D G Nf) =
      ∫ V : Link4D Nc → G,
        (∏ P : Plaquette4D Nc, (a ^ 4 + b ^ 4 * κ ^ 3 * s (plaquetteHolonomy4D V P))) * F V
          ∂(linkHaar4D G Nc) := by
  have hf : Continuous (fun g : G ↦ a + b * s g) :=
    continuous_const.add (continuous_const.mul hs)
  have hfc : ∀ g u : G, (fun x : G ↦ a + b * s x) (g * u * g⁻¹) =
      (fun x : G ↦ a + b * s x) u := fun g u ↦ by
    change a + b * s (g * u * g⁻¹) = a + b * s u
    rw [hsc g u]
  have h := integral_prod_univ_fineQuad_mul_comp_pathBlockConf (Nf := Nf) hNf hf hfc hF
  have e : ∀ V : Link4D Nc → G,
      (∏ P : Plaquette4D Nc, conv4 (fun g : G ↦ a + b * s g) (plaquetteHolonomy4D V P)) *
          F V =
        (∏ P : Plaquette4D Nc, (a ^ 4 + b ^ 4 * κ ^ 3 * s (plaquetteHolonomy4D V P))) *
          F V := fun V ↦ by
    congr 1
    exact Finset.prod_congr rfl fun P _ ↦ conv4_affine hs hss hmean a b _
  exact h.trans (integral_congr_ae (Filter.Eventually.of_forall e))

end Planes

/-! ## Part 3. The real character of an irreducible representation -/

section Character

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

omit [T2Space G] [SecondCountableTopology G] in
/-- **The convolution of a real irreducible character with itself.** For a representation of
    dimension `d > 0` that is irreducible in the sense of Schur and has a real character,
    `charPlaq ⋆ charPlaq = (1/d) charPlaq`. -/
theorem hconv_charPlaq_self {d : ℕ} (hd : 0 < d) (R : ContUnitaryRep G d)
    (hirr : R.IsSchurIrreducible) (hreal : ∀ g : G, (R.char g).im = 0) (x : G) :
    hconv G (charPlaq G R) (charPlaq G R) x = 1 / (d : ℝ) * charPlaq G R x := by
  have h : ∫ g : G, charPlaq G R g * charPlaq G R (g * x⁻¹) ∂(probHaar G) =
      charPlaq G R x⁻¹ / (d : ℝ) := schur_real_character_convolution hd R hirr hreal x⁻¹
  unfold hconv
  calc ∫ y : G, charPlaq G R (x * y⁻¹) * charPlaq G R y ∂(probHaar G)
      = ∫ y : G, (fun g : G ↦ charPlaq G R g * charPlaq G R (g * x⁻¹)) (x * y⁻¹)
          ∂(probHaar G) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
        dsimp only
        have e : charPlaq G R (x * y⁻¹ * x⁻¹) = charPlaq G R y := by
          rw [charPlaq_conj G R x y⁻¹, charPlaq_inv G R y]
        rw [e]
    _ = ∫ g : G, charPlaq G R g * charPlaq G R (g * x⁻¹) ∂(probHaar G) :=
        integral_mul_inv (fun g : G ↦ charPlaq G R g * charPlaq G R (g * x⁻¹)) x
    _ = 1 / (d : ℝ) * charPlaq G R x := by
        rw [h, charPlaq_inv G R x]
        ring

/-- **The fourfold convolution of a weight of one real irreducible character.** For an
    irreducible representation of dimension `d ≥ 2` with a real character,
    `conv4 (a + b χ) = a ^ 4 + (b ^ 4 / d ^ 3) χ`. -/
theorem conv4_affine_charPlaq {d : ℕ} (hd2 : 2 ≤ d) (R : ContUnitaryRep G d)
    (hR : IsSubspaceIrreducible R) (hreal : ∀ g : G, (R.char g).im = 0) (a b : ℝ) (x : G) :
    conv4 (fun g : G ↦ a + b * charPlaq G R g) x =
      a ^ 4 + b ^ 4 / (d : ℝ) ^ 3 * charPlaq G R x := by
  have hd : 0 < d := by omega
  rw [conv4_affine (continuous_charPlaq G R)
    (fun y ↦ hconv_charPlaq_self hd R hR.toIsSchurIrreducible hreal y)
    (integral_charPlaq_eq_zero hd2 R hR) a b x]
  ring

variable {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]

/-- **The weight `a + b χ` on the fine squares of the coarse planes is the weight
    `a ^ 4 + (b ^ 4 / d ^ 3) χ` on the coarse squares.** On a fine box of the doubled sides,
    for an irreducible representation of dimension `d ≥ 2` with a real character `χ`, reals
    `a`, `b` and a continuous `F` of the coarse configurations: the integral over the fine box
    of the product of `a + b χ` over the four fine squares of every coarse square, times `F`
    of the block field, is the integral over the coarse box of the product of
    `a ^ 4 + (b ^ 4 / d ^ 3) χ` over the coarse squares, times `F`. -/
theorem integral_prod_fineQuad_affine_charPlaq_mul_comp_pathBlockConf [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {d : ℕ} (hd2 : 2 ≤ d) (R : ContUnitaryRep G d)
    (hR : IsSubspaceIrreducible R) (hreal : ∀ g : G, (R.char g).im = 0) (a b : ℝ)
    {F : (Link4D Nc → G) → ℝ} (hF : Continuous F) :
    ∫ U : Link4D Nf → G,
        (∏ P : Plaquette4D Nc,
            fineQuad (Nf := Nf) (fun g : G ↦ a + b * charPlaq G R g) P U) *
          F (pathBlockConf G (Nc := Nc) U) ∂(linkHaar4D G Nf) =
      ∫ V : Link4D Nc → G,
        (∏ P : Plaquette4D Nc,
            (a ^ 4 + b ^ 4 / (d : ℝ) ^ 3 * charPlaq G R (plaquetteHolonomy4D V P))) * F V
          ∂(linkHaar4D G Nc) := by
  have hd : 0 < d := by omega
  have h := integral_prod_fineQuad_affine_mul_comp_pathBlockConf (Nf := Nf) hNf
    (continuous_charPlaq G R) (charPlaq_conj G R)
    (fun y ↦ hconv_charPlaq_self hd R hR.toIsSchurIrreducible hreal y)
    (integral_charPlaq_eq_zero hd2 R hR) a b hF
  have e : ∀ V : Link4D Nc → G,
      (∏ P : Plaquette4D Nc,
          (a ^ 4 + b ^ 4 * (1 / (d : ℝ)) ^ 3 * charPlaq G R (plaquetteHolonomy4D V P))) *
          F V =
        (∏ P : Plaquette4D Nc,
            (a ^ 4 + b ^ 4 / (d : ℝ) ^ 3 * charPlaq G R (plaquetteHolonomy4D V P))) *
          F V := fun V ↦ by
    congr 1
    refine Finset.prod_congr rfl fun P _ ↦ ?_
    ring
  exact h.trans (integral_congr_ae (Filter.Eventually.of_forall e))

end Character

end

end Aperanton.FourfoldConvolutionOfAWeightOfOneRealCharacterOnTheSquaresOfTheCoarsePlanes4D
