import Aperanton.FourfoldConvolutionOfAWeightOfOneRealCharacterOnTheSquaresOfTheCoarsePlanes4D

/-!
# Known answers of
`FourfoldConvolutionOfAWeightOfOneRealCharacterOnTheSquaresOfTheCoarsePlanes4D`

K1: with the function `s = 0` the closed form is the fourth power of the constant: the fourfold
convolution of the constant `a` is `a ^ 4`, the weight `a` on four squares.
K2: at the unit of the group, where the character is the dimension `d`, the fourfold
convolution of `a + b χ` is `a ^ 4 + b ^ 4 / d ^ 2`.
K3: the integral of a convolution is the product of the integrals, so the integral of the
fourfold convolution of `a + b s` is the fourth power of the integral of `a + b s`; with the
closed form both are `a ^ 4`.
-/

set_option autoImplicit false

open MeasureTheory

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.BondMoveDecimation4D (hconv)
open Aperanton.FineSquaresOfTheCoarsePlanesUnderTheBlockFieldAndTheCoarseWeightTheyCarry4D
open Aperanton.FourfoldConvolutionOfAWeightOfOneRealCharacterOnTheSquaresOfTheCoarsePlanes4D

-- K1
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (a : ℝ) (x : G) :
    conv4 (fun _ : G ↦ a) x = a ^ 4 := by
  have hss : ∀ y : G, hconv G (fun _ : G ↦ (0 : ℝ)) (fun _ : G ↦ (0 : ℝ)) y =
      0 * (fun _ : G ↦ (0 : ℝ)) y := by
    intro y
    simp [hconv]
  have hmean : ∫ g : G, (fun _ : G ↦ (0 : ℝ)) g ∂(probHaar G) = 0 := by simp
  have h := conv4_affine (s := fun _ : G ↦ (0 : ℝ)) continuous_const hss hmean a 0 x
  simpa using h

-- K2
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (hd2 : 2 ≤ d) (R : ContUnitaryRep G d)
    (hR : IsSubspaceIrreducible R) (hreal : ∀ g : G, (R.char g).im = 0) (a b : ℝ) :
    conv4 (fun g : G ↦ a + b * charPlaq G R g) 1 = a ^ 4 + b ^ 4 / (d : ℝ) ^ 2 := by
  have hone : charPlaq G R 1 = (d : ℝ) := by
    unfold charPlaq ContUnitaryRep.char
    rw [R.ρ_one, Matrix.trace_one]
    simp
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have e : b ^ 4 / (d : ℝ) ^ 3 * (d : ℝ) = b ^ 4 / (d : ℝ) ^ 2 := by
    rw [div_mul_eq_mul_div, div_eq_div_iff (pow_ne_zero 3 hd0) (pow_ne_zero 2 hd0)]
    ring
  rw [conv4_affine_charPlaq hd2 R hR hreal a b 1, hone, e]

-- K3
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) {κ : ℝ}
    (hss : ∀ x : G, hconv G s s x = κ * s x) (hmean : ∫ g : G, s g ∂(probHaar G) = 0)
    (a b : ℝ) :
    ∫ x : G, conv4 (fun g : G ↦ a + b * s g) x ∂(probHaar G) =
      (∫ x : G, (a + b * s x) ∂(probHaar G)) ^ 4 := by
  have h1 : ∀ x : G, conv4 (fun g : G ↦ a + b * s g) x = a ^ 4 + b ^ 4 * κ ^ 3 * s x :=
    fun x ↦ conv4_affine hs hss hmean a b x
  have hI : Integrable (fun x : G ↦ s x) (probHaar G) := continuous_integrable_probHaar hs
  have iA : Integrable (fun _ : G ↦ a ^ 4) (probHaar G) := integrable_const _
  have iB : Integrable (fun x : G ↦ b ^ 4 * κ ^ 3 * s x) (probHaar G) := hI.const_mul _
  have iA' : Integrable (fun _ : G ↦ a) (probHaar G) := integrable_const _
  have iB' : Integrable (fun x : G ↦ b * s x) (probHaar G) := hI.const_mul _
  have e1 : ∫ x : G, conv4 (fun g : G ↦ a + b * s g) x ∂(probHaar G) = a ^ 4 := by
    simp only [h1]
    rw [integral_add iA iB, integral_const, integral_const_mul, hmean, probReal_univ,
      one_smul, mul_zero, add_zero]
  have e2 : ∫ x : G, (a + b * s x) ∂(probHaar G) = a := by
    rw [integral_add iA' iB', integral_const, integral_const_mul, hmean, probReal_univ,
      one_smul, mul_zero, add_zero]
  rw [e1, e2]
