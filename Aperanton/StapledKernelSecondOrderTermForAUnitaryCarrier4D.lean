/-
  Aperanton.StapledKernelSecondOrderTermForAUnitaryCarrier4D
  The two bounding functions of the kernel's bracket, for the character of a unitary
  representation: the character at a right factor moves by at most the Frobenius distance of
  the factor from the unit, a commutator is within twice the product of the two distances, and
  the second difference of the character along a turn at a commutator is at most four times
  the square of the turn's distance times the loop's distance. With them the second difference
  of the integrated slice along any coarse field has a kernel term written in the Frobenius
  distances of the turn and of the loops of the far cell.
-/
import Aperanton.StapledKernelBracketToSecondOrderUnderTheTransportedMove4D
import Aperanton.SimpleLieMatrixReduction4D
import Aperanton.PlaquetteBCHSymanzikExpansion4D

set_option linter.style.header false

/-!
# The kernel's second-order term for a unitary carrier

## What it binds

The second difference of the integrated slice with a kernel term of the second order FROM
two functions `d₁`, `d₂` (root 1015); the character `charPlaq` of a continuous unitary
representation `ContUnitaryRep`; the Frobenius norm `frobNorm` with its product, adjoint and
unitary-factor laws and its Cauchy-Schwarz inequality; the transported co-moving move
`transMove` and the loop of the far cell `farLoop` (root 1014).

## What it proves

* `UC0` (`abs_re_trace_mul_le_frobNorm`, `frobNorm_rho_eq`, `frobNorm_mul_rho`). The real
  part of the trace of a product is at most the product of the Frobenius norms; the matrix of
  a group element has the Frobenius norm of the unit matrix; a right factor that is the matrix
  of a group element does not change the Frobenius norm.
* `UC1` (`abs_charPlaq_mul_sub_le_frobNorm`). THE FIRST FUNCTION:
  `|χ(h c) − χ(h)| ≤ ‖1‖ ‖ρ(c) − 1‖`.
* `UC2` (`frobNorm_rho_commutator_sub_one_le`). A COMMUTATOR IS CLOSE TO THE UNIT TO THE
  PRODUCT OF THE TWO DISTANCES: `‖ρ(w g w⁻¹ g⁻¹) − 1‖ ≤ 2 ‖ρ(w) − 1‖ ‖ρ(g) − 1‖`.
* `UC3` (`abs_charPlaq_pair_le_frobNorm`). THE SECOND FUNCTION:
  `|χ(h (w g w⁻¹ g⁻¹)) + χ(h (w⁻¹ g w g⁻¹)) − 2 χ(h)| ≤ ‖1‖ · 4 ‖ρ(w) − 1‖² ‖ρ(g) − 1‖`.
* `UC4` (`charPlaq_mul_comm`,
  `stapled_integratedSlice_secondDifference_le_wilson_add_carrierTerm`). For the character
  of a continuous unitary representation of a compact group, `0 ≤ a`, every coupling and
  every coarse fields `W`, `V`: `F(V W) + F(V W⁻¹) − 2 F(V)` is at most the fibre mean at `V`
  of the second difference of Wilson's action under the transported move plus the sum over
  the coarse links of `2 (a / 192) Σ ‖1‖ 4 ‖ρ(W ℓ) − 1‖² ‖ρ(g) − 1‖` and of the square of
  `(a / 192) Σ ‖1‖ ‖ρ((W ℓ) g (W ℓ)⁻¹ g⁻¹) − 1‖`, the inner sums over the wires, `g` the loop
  of the far cell.

## How it meets the other roots

Root 1015 holds the second difference FROM two functions `d₁`, `d₂`; here the two functions
are built for every unitary character, so the statement has no hypothesis beyond the carrier.
With `UC2` the squared term is at most the square of
`(a / 192) Σ ‖1‖ 2 ‖ρ(W ℓ) − 1‖ ‖ρ(g) − 1‖`: the whole kernel term is of the second order in
the turn, with the distance of the loops of the far cell from the unit as its small factor.
This is act (2c) of the list under root 1004's entry in the plan of the seven statements
(Task B1, the upper side of part (d1)). The count read from root 961 stays seven.

## Its strength

Matrix identities and norm inequalities; no hypothesis beyond a continuous unitary
representation. No statement bounds a loop of the far cell: the right side of `UC4` reads the
loops as they are, inside the fibre mean.

## The domain of the theorems

`UC0` to `UC3` for every group with a unitary representation in every dimension; `UC4` for
every compact second countable Hausdorff group with its Haar probability and a continuous
unitary representation, every doubled four-dimensional torus, every order `σ₀`, every coarse
fields, every coupling and every sharpness `0 ≤ a`.
-/

set_option autoImplicit false

namespace Aperanton.StapledKernelSecondOrderTermForAUnitaryCarrier4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators Matrix
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.FineFibreGaussianShift4D
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.PlaquetteBCHSymanzikExpansion4D
open Aperanton.StapledKernelUnderTheCoMovingMoveOfTheExitLinks4D
open Aperanton.StapledKernelUnderTheTransportedCoMovingMove4D
open Aperanton.StapledKernelBracketToSecondOrderUnderTheTransportedMove4D

noncomputable section

/-! ## Section 0 (`UC0`). Traces, norms and the matrices of group elements -/

/-- **`UC0` (`abs_re_trace_mul_le_frobNorm`).** The real part of the trace of a product is at
    most the product of the Frobenius norms. -/
theorem abs_re_trace_mul_le_frobNorm {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    |(Matrix.trace (A * B)).re| ≤ frobNorm A * frobNorm B := by
  have heq : (Matrix.trace (A * B)).re = frobInner Aᴴ B := by
    unfold frobInner
    rw [Matrix.conjTranspose_conjTranspose]
  rw [heq]
  calc |frobInner Aᴴ B| ≤ frobNorm Aᴴ * frobNorm B := abs_frobInner_le_frobNorm_mul _ _
    _ = frobNorm A * frobNorm B := by rw [frobNorm_conjTranspose]

/-- The matrix of a group element as a member of the unitary group. -/
def rhoUnitary {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    (g : G) : Matrix.unitaryGroup (Fin d) ℂ :=
  ⟨R.ρ g, Matrix.mem_unitaryGroup_iff.mpr (R.ρ_unitary g)⟩

/-- **`UC0` (`frobNorm_rho_eq`).** The matrix of a group element has the Frobenius norm of the
    unit matrix. -/
theorem frobNorm_rho_eq {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (g : G) :
    frobNorm (R.ρ g) = frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) := by
  have h := frobNorm_unitary_mul_left (rhoUnitary R g) (1 : Matrix (Fin d) (Fin d) ℂ)
  rw [Matrix.mul_one] at h
  exact h

/-- **`UC0` (`frobNorm_mul_rho`).** A right factor that is the matrix of a group element does
    not change the Frobenius norm. -/
theorem frobNorm_mul_rho {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (A : Matrix (Fin d) (Fin d) ℂ) (g : G) :
    frobNorm (A * R.ρ g) = frobNorm A :=
  frobNorm_unitary_mul_right A (rhoUnitary R g)

/-! ## Section 1 (`UC1`). The character at a right factor -/

/-- **`UC1` (`abs_charPlaq_mul_sub_le_frobNorm`).** THE FIRST FUNCTION: a right factor moves
    the character by at most the norm of the unit matrix times the Frobenius distance of the
    factor from the unit. -/
theorem abs_charPlaq_mul_sub_le_frobNorm {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (h c : G) :
    |charPlaq G R (h * c) - charPlaq G R h| ≤
      frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) * frobNorm (R.ρ c - 1) := by
  have hcp : ∀ x : G, charPlaq G R x = (Matrix.trace (R.ρ x)).re := fun _ ↦ rfl
  have heq : charPlaq G R (h * c) - charPlaq G R h =
      (Matrix.trace (R.ρ h * (R.ρ c - 1))).re := by
    rw [hcp, hcp, R.ρ_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, Complex.sub_re]
  rw [heq]
  calc |(Matrix.trace (R.ρ h * (R.ρ c - 1))).re|
      ≤ frobNorm (R.ρ h) * frobNorm (R.ρ c - 1) := abs_re_trace_mul_le_frobNorm _ _
    _ = frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) * frobNorm (R.ρ c - 1) := by
        rw [frobNorm_rho_eq R h]

/-! ## Section 2 (`UC2`). A commutator -/

/-- **`UC2` (`frobNorm_rho_commutator_sub_one_le`).** A COMMUTATOR IS CLOSE TO THE UNIT TO THE
    PRODUCT OF THE TWO DISTANCES. -/
theorem frobNorm_rho_commutator_sub_one_le {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) (w g : G) :
    frobNorm (R.ρ (w * g * w⁻¹ * g⁻¹) - 1) ≤
      2 * frobNorm (R.ρ w - 1) * frobNorm (R.ρ g - 1) := by
  have e1 : w * g * (w⁻¹ * g⁻¹) = w * g * w⁻¹ * g⁻¹ := by group
  have e2 : g * w * (w⁻¹ * g⁻¹) = 1 := by group
  have h1 : (R.ρ w * R.ρ g - R.ρ g * R.ρ w) * R.ρ (w⁻¹ * g⁻¹) =
      R.ρ (w * g * w⁻¹ * g⁻¹) - 1 := by
    rw [Matrix.sub_mul, ← R.ρ_mul w g, ← R.ρ_mul (w * g) (w⁻¹ * g⁻¹), ← R.ρ_mul g w,
      ← R.ρ_mul (g * w) (w⁻¹ * g⁻¹), e1, e2, R.ρ_one]
  have h2 : R.ρ w * R.ρ g - R.ρ g * R.ρ w =
      (R.ρ w - 1) * (R.ρ g - 1) - (R.ρ g - 1) * (R.ρ w - 1) := by
    noncomm_ring
  rw [← h1, frobNorm_mul_rho R _ (w⁻¹ * g⁻¹), h2]
  calc frobNorm ((R.ρ w - 1) * (R.ρ g - 1) - (R.ρ g - 1) * (R.ρ w - 1))
      ≤ frobNorm ((R.ρ w - 1) * (R.ρ g - 1)) + frobNorm ((R.ρ g - 1) * (R.ρ w - 1)) :=
        frobNorm_sub_le _ _
    _ ≤ frobNorm (R.ρ w - 1) * frobNorm (R.ρ g - 1) +
          frobNorm (R.ρ g - 1) * frobNorm (R.ρ w - 1) :=
        add_le_add (frobNorm_mul_le _ _) (frobNorm_mul_le _ _)
    _ = 2 * frobNorm (R.ρ w - 1) * frobNorm (R.ρ g - 1) := by ring

/-! ## Section 3 (`UC3`). The second difference of the character along a turn -/

/-- **`UC3` (`abs_charPlaq_pair_le_frobNorm`).** THE SECOND FUNCTION: the second difference of
    the character along the turn `w` at the commutators with `g` is at most the norm of the
    unit matrix times four times the square of the distance of `w` from the unit times the
    distance of `g` from the unit. -/
theorem abs_charPlaq_pair_le_frobNorm {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (h w g : G) :
    |charPlaq G R (h * (w * g * w⁻¹ * g⁻¹)) + charPlaq G R (h * (w⁻¹ * g * w * g⁻¹)) -
      2 * charPlaq G R h| ≤
      frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) *
        (4 * frobNorm (R.ρ w - 1) ^ 2 * frobNorm (R.ρ g - 1)) := by
  have hcp : ∀ x : G, charPlaq G R x = (Matrix.trace (R.ρ x)).re := fun _ ↦ rfl
  obtain ⟨A, hA⟩ : ∃ A : Matrix (Fin d) (Fin d) ℂ, A = R.ρ w := ⟨_, rfl⟩
  obtain ⟨A', hA'⟩ : ∃ A' : Matrix (Fin d) (Fin d) ℂ, A' = R.ρ w⁻¹ := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin d) (Fin d) ℂ, B = R.ρ g := ⟨_, rfl⟩
  obtain ⟨B', hB'⟩ : ∃ B' : Matrix (Fin d) (Fin d) ℂ, B' = R.ρ g⁻¹ := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : Matrix (Fin d) (Fin d) ℂ, H = R.ρ h := ⟨_, rfl⟩
  have hAA' : A * A' = 1 := by rw [hA, hA', ← R.ρ_mul, mul_inv_cancel, R.ρ_one]
  have hA'A : A' * A = 1 := by rw [hA, hA', ← R.ρ_mul, inv_mul_cancel, R.ρ_one]
  have hBB' : B * B' = 1 := by rw [hB, hB', ← R.ρ_mul, mul_inv_cancel, R.ρ_one]
  have hρp : R.ρ (h * (w * g * w⁻¹ * g⁻¹)) = H * (A * B * A' * B') := by
    rw [hH, hA, hA', hB, hB']
    simp only [R.ρ_mul]
  have hρm : R.ρ (h * (w⁻¹ * g * w * g⁻¹)) = H * (A' * B * A * B') := by
    rw [hH, hA, hA', hB, hB']
    simp only [R.ρ_mul]
  obtain ⟨X1, hX1⟩ : ∃ X : Matrix (Fin d) (Fin d) ℂ, X = (A - 1) * (B - 1) * (A' - 1) :=
    ⟨_, rfl⟩
  obtain ⟨X2, hX2⟩ : ∃ X : Matrix (Fin d) (Fin d) ℂ, X = (A' - 1) * (B - 1) * (A - 1) :=
    ⟨_, rfl⟩
  obtain ⟨X3, hX3⟩ : ∃ X : Matrix (Fin d) (Fin d) ℂ, X = (A - 1) * (A' - 1) * (B - 1) :=
    ⟨_, rfl⟩
  obtain ⟨X4, hX4⟩ : ∃ X : Matrix (Fin d) (Fin d) ℂ, X = (B - 1) * ((A - 1) * (A' - 1)) :=
    ⟨_, rfl⟩
  -- the four words add up to `A B A' + A' B A − 2 B`
  have hT : X1 + X2 - X3 - X4 =
      A * B * A' + A' * B * A - A' * A + A * A' - A * A' * B - B * (A * A') := by
    rw [hX1, hX2, hX3, hX4]
    noncomm_ring
  have hT' : X1 + X2 - X3 - X4 = A * B * A' + A' * B * A - (B + B) := by
    rw [hT, hA'A, hAA', Matrix.one_mul, Matrix.mul_one]
    abel
  have hTB : (X1 + X2 - X3 - X4) * B' = A * B * A' * B' + A' * B * A * B' - (1 + 1) := by
    rw [hT', sub_mul, add_mul, add_mul, hBB']
  have hHT : H * ((X1 + X2 - X3 - X4) * B') =
      H * (A * B * A' * B') + H * (A' * B * A * B') - (H + H) := by
    rw [hTB, mul_sub, mul_add, mul_add, mul_one]
  have htr : charPlaq G R (h * (w * g * w⁻¹ * g⁻¹)) +
        charPlaq G R (h * (w⁻¹ * g * w * g⁻¹)) - 2 * charPlaq G R h =
      (Matrix.trace (H * ((X1 + X2 - X3 - X4) * B'))).re := by
    rw [hcp, hcp, hcp, hρp, hρm, hHT, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_add,
      Complex.sub_re, Complex.add_re, Complex.add_re, ← hH]
    ring
  -- the norms of the four words
  have ha' : frobNorm (A' - 1) = frobNorm (A - 1) := by
    have hadj : A' - 1 = (A - 1)ᴴ := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hA, hA', R.ρ_inv]
    rw [hadj, frobNorm_conjTranspose]
  have hα : 0 ≤ frobNorm (A - 1) := frobNorm_nonneg _
  have hβ : 0 ≤ frobNorm (B - 1) := frobNorm_nonneg _
  have b1 : frobNorm X1 ≤ frobNorm (A - 1) * frobNorm (B - 1) * frobNorm (A - 1) := by
    rw [hX1]
    calc frobNorm ((A - 1) * (B - 1) * (A' - 1))
        ≤ frobNorm ((A - 1) * (B - 1)) * frobNorm (A' - 1) := frobNorm_mul_le _ _
      _ ≤ frobNorm (A - 1) * frobNorm (B - 1) * frobNorm (A' - 1) :=
          mul_le_mul_of_nonneg_right (frobNorm_mul_le _ _) (frobNorm_nonneg _)
      _ = frobNorm (A - 1) * frobNorm (B - 1) * frobNorm (A - 1) := by rw [ha']
  have b2 : frobNorm X2 ≤ frobNorm (A - 1) * frobNorm (B - 1) * frobNorm (A - 1) := by
    rw [hX2]
    calc frobNorm ((A' - 1) * (B - 1) * (A - 1))
        ≤ frobNorm ((A' - 1) * (B - 1)) * frobNorm (A - 1) := frobNorm_mul_le _ _
      _ ≤ frobNorm (A' - 1) * frobNorm (B - 1) * frobNorm (A - 1) :=
          mul_le_mul_of_nonneg_right (frobNorm_mul_le _ _) (frobNorm_nonneg _)
      _ = frobNorm (A - 1) * frobNorm (B - 1) * frobNorm (A - 1) := by rw [ha']
  have b3 : frobNorm X3 ≤ frobNorm (A - 1) * frobNorm (A - 1) * frobNorm (B - 1) := by
    rw [hX3]
    calc frobNorm ((A - 1) * (A' - 1) * (B - 1))
        ≤ frobNorm ((A - 1) * (A' - 1)) * frobNorm (B - 1) := frobNorm_mul_le _ _
      _ ≤ frobNorm (A - 1) * frobNorm (A' - 1) * frobNorm (B - 1) :=
          mul_le_mul_of_nonneg_right (frobNorm_mul_le _ _) (frobNorm_nonneg _)
      _ = frobNorm (A - 1) * frobNorm (A - 1) * frobNorm (B - 1) := by rw [ha']
  have b4 : frobNorm X4 ≤ frobNorm (B - 1) * (frobNorm (A - 1) * frobNorm (A - 1)) := by
    rw [hX4]
    calc frobNorm ((B - 1) * ((A - 1) * (A' - 1)))
        ≤ frobNorm (B - 1) * frobNorm ((A - 1) * (A' - 1)) := frobNorm_mul_le _ _
      _ ≤ frobNorm (B - 1) * (frobNorm (A - 1) * frobNorm (A' - 1)) :=
          mul_le_mul_of_nonneg_left (frobNorm_mul_le _ _) (frobNorm_nonneg _)
      _ = frobNorm (B - 1) * (frobNorm (A - 1) * frobNorm (A - 1)) := by rw [ha']
  have hnT : frobNorm (X1 + X2 - X3 - X4) ≤
      4 * frobNorm (A - 1) ^ 2 * frobNorm (B - 1) := by
    have s1 := frobNorm_sub_le (X1 + X2 - X3) X4
    have s2 := frobNorm_sub_le (X1 + X2) X3
    have s3 := frobNorm_add_le X1 X2
    calc frobNorm (X1 + X2 - X3 - X4)
        ≤ frobNorm (A - 1) * frobNorm (B - 1) * frobNorm (A - 1) +
            frobNorm (A - 1) * frobNorm (B - 1) * frobNorm (A - 1) +
            frobNorm (A - 1) * frobNorm (A - 1) * frobNorm (B - 1) +
            frobNorm (B - 1) * (frobNorm (A - 1) * frobNorm (A - 1)) := by linarith
      _ = 4 * frobNorm (A - 1) ^ 2 * frobNorm (B - 1) := by ring
  rw [htr]
  calc |(Matrix.trace (H * ((X1 + X2 - X3 - X4) * B'))).re|
      ≤ frobNorm H * frobNorm ((X1 + X2 - X3 - X4) * B') :=
        abs_re_trace_mul_le_frobNorm _ _
    _ = frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) * frobNorm (X1 + X2 - X3 - X4) := by
        rw [hH, frobNorm_rho_eq R h, hB', frobNorm_mul_rho R _ g⁻¹]
    _ ≤ frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) *
          (4 * frobNorm (A - 1) ^ 2 * frobNorm (B - 1)) :=
        mul_le_mul_of_nonneg_left hnT (frobNorm_nonneg _)
    _ = frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) *
          (4 * frobNorm (R.ρ w - 1) ^ 2 * frobNorm (R.ρ g - 1)) := by rw [hA, hB]

/-! ## Section 4 (`UC4`). The second difference for the character of a unitary carrier -/

/-- **`UC4` (`charPlaq_mul_comm`).** The character is a class function. -/
theorem charPlaq_mul_comm {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (x y : G) :
    charPlaq G R (x * y) = charPlaq G R (y * x) := by
  have hcp : ∀ z : G, charPlaq G R z = (Matrix.trace (R.ρ z)).re := fun _ ↦ rfl
  rw [hcp, hcp, R.ρ_mul, R.ρ_mul, Matrix.trace_mul_comm]

/-- **`UC4` (`stapled_integratedSlice_secondDifference_le_wilson_add_carrierTerm`).** THE SECOND
    DIFFERENCE OF THE INTEGRATED SLICE FOR A UNITARY CHARACTER, WITH THE KERNEL TERM IN THE
    FROBENIUS DISTANCES: for the character of a continuous unitary representation, `0 ≤ a`,
    every coupling and every coarse fields, the second difference along `W` is at most the
    fibre mean at `V` of the second difference of Wilson's action under the transported move
    plus the sum over the coarse links of `2 (a / 192) Σ ‖1‖ 4 ‖ρ(W ℓ) − 1‖² ‖ρ(g) − 1‖` and of
    the square of `(a / 192) Σ ‖1‖ ‖ρ((W ℓ) g (W ℓ)⁻¹ g⁻¹) − 1‖`, `g` the loop of the far
    cell. -/
theorem stapled_integratedSlice_secondDifference_le_wilson_add_carrierTerm (G : Type*)
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {a : ℝ} (ha : 0 ≤ a) (β : ℝ)
    (σ₀ : Equiv.Perm (Fin 4)) (W V : Link4D Nc → G) :
    -Real.log (ymExpect4D G (charPlaq G R) β Nf
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U (V * W))) +
        -Real.log (ymExpect4D G (charPlaq G R) β Nf
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U (V * W⁻¹))) -
        2 * -Real.log (ymExpect4D G (charPlaq G R) β Nf
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V)) ≤
      softFibreMean G (charPlaq G R) β
        (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V)
        (fun U ↦
          (2 * wilsonAction4D (charPlaq G R) β U -
            wilsonAction4D (charPlaq G R) β (transMove hNf σ₀ W U) -
            wilsonAction4D (charPlaq G R) β (transMove hNf σ₀ W⁻¹ U)) +
          ∑ ℓ : Link4D Nc,
            (2 * ((a / 192) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
                frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) *
                  (4 * frobNorm (R.ρ (W ℓ) - 1) ^ 2 *
                    frobNorm (R.ρ (farLoop σ₀ U ℓ η σ) - 1))) +
              ((a / 192) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
                frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) *
                  frobNorm (R.ρ (W ℓ * farLoop σ₀ U ℓ η σ * (W ℓ)⁻¹ *
                    (farLoop σ₀ U ℓ η σ)⁻¹) - 1)) ^ 2)) := by
  have hρc : Continuous R.ρ := continuous_matrix fun i j ↦ R.ρ_cont i j
  have hdist : Continuous fun c : G ↦ frobNorm (R.ρ c - 1) :=
    continuous_frobNorm.comp (hρc.sub continuous_const)
  exact stapled_integratedSlice_secondDifference_le_wilson_add_secondOrder G hNf
    (continuous_charPlaq G R) (charPlaq_mul_comm R) ha β
    (d₁ := fun c ↦ frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) * frobNorm (R.ρ c - 1))
    (continuous_const.mul hdist)
    (fun h c ↦ abs_charPlaq_mul_sub_le_frobNorm R h c)
    (d₂ := fun w g ↦ frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) *
      (4 * frobNorm (R.ρ w - 1) ^ 2 * frobNorm (R.ρ g - 1)))
    (fun w ↦ continuous_const.mul (continuous_const.mul hdist))
    (fun h w g ↦ abs_charPlaq_pair_le_frobNorm R h w g) σ₀ W V

end

end Aperanton.StapledKernelSecondOrderTermForAUnitaryCarrier4D
