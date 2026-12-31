import Aperanton.TwoThirteenVertexTriangulationsFirstDifferAtSevenLetters
import Mathlib.LinearAlgebra.Matrix.MvPolynomial
import Mathlib.Tactic.Ring

/-!
# Determinant identity for all linear pencils on the two thirteen-vertex graphs

The certificate has three integer matrices U, V, W. The polynomial
b^2 U + b c V + c^2 W intertwines the two pencils and has nonzero determinant
as a polynomial since at (0,1) it is a permutation. Cancellation takes place
before specialization. There is no assumption on the target coefficients.
-/

set_option autoImplicit false
set_option maxRecDepth 8192

namespace ThirteenVertexTwins

private def stepSquare : Square ℤ :=
  Matrix.of ![![3,0,0,0,0,0,0,0,0,0,0,0,0],
              ![0,3,0,0,0,0,0,0,0,0,0,0,0],
              ![0,0,3,0,0,0,0,0,0,0,0,0,0],
              ![0,0,0,3,0,0,0,0,0,0,0,0,0],
              ![0,0,0,0,3,0,0,0,0,0,0,0,0],
              ![0,0,0,0,0,3,0,0,0,0,0,0,0],
              ![0,0,0,0,0,0,1,1,1,1,0,1,-2],
              ![0,0,0,0,0,0,1,1,1,-2,0,1,1],
              ![0,0,0,0,0,0,1,1,1,1,0,-2,1],
              ![0,0,0,0,0,0,0,0,0,0,3,0,0],
              ![0,0,0,0,0,0,1,1,-2,1,0,1,1],
              ![0,0,0,0,0,0,-2,1,1,1,0,1,1],
              ![0,0,0,0,0,0,1,-2,1,1,0,1,1]]

private def mixed : Square ℤ :=
  Matrix.of ![![0,0,0,0,0,0,0,0,0,0,0,0,0],
              ![0,0,0,0,0,0,0,0,0,0,0,0,0],
              ![0,0,0,0,0,0,0,0,0,0,0,0,0],
              ![0,0,0,0,0,0,0,0,0,0,0,0,0],
              ![0,0,0,0,0,0,0,0,0,0,0,0,0],
              ![0,0,0,0,0,0,0,0,0,0,0,0,0],
              ![0,0,0,0,0,0,0,1,-1,1,0,-1,0],
              ![0,0,0,0,0,0,-1,0,1,0,0,1,-1],
              ![0,0,0,0,0,0,1,-1,0,-1,0,0,1],
              ![0,0,0,0,0,0,0,0,0,0,0,0,0],
              ![0,0,0,0,0,0,1,-1,0,-1,0,0,1],
              ![0,0,0,0,0,0,0,1,-1,1,0,-1,0],
              ![0,0,0,0,0,0,-1,0,1,0,0,1,-1]]

private def degreeSquare : Square ℤ :=
  Matrix.of ![![1,0,0,0,0,0,0,0,0,0,0,0,0],
              ![0,1,0,0,0,0,0,0,0,0,0,0,0],
              ![0,0,1,0,0,0,0,0,0,0,0,0,0],
              ![0,0,0,1,0,0,0,0,0,0,0,0,0],
              ![0,0,0,0,1,0,0,0,0,0,0,0,0],
              ![0,0,0,0,0,1,0,0,0,0,0,0,0],
              ![0,0,0,0,0,0,1,0,0,0,0,0,0],
              ![0,0,0,0,0,0,0,1,0,0,0,0,0],
              ![0,0,0,0,0,0,0,0,1,0,0,0,0],
              ![0,0,0,0,0,0,0,0,0,0,1,0,0],
              ![0,0,0,0,0,0,0,0,0,0,0,1,0],
              ![0,0,0,0,0,0,0,0,0,0,0,0,1],
              ![0,0,0,0,0,0,0,0,0,1,0,0,0]]

private def sameEntries (M N : Square ℤ) :=
  (List.finRange 13).all fun i => (List.finRange 13).all fun j => M i j == N i j

private theorem checked {M N : Square ℤ} (h : sameEntries M N = true) : M = N := by
  apply Matrix.ext
  simpa [sameEntries, List.all_eq_true] using h

set_option maxHeartbeats 5000000 in
-- The kernel computes the entries of the finite walk or matrix certificate.
private theorem firstCoefficient :
    liftEntries ℤ (adjacency firstFaces) * stepSquare =
      stepSquare * liftEntries ℤ (adjacency secondFaces) := by
  apply checked
  decide +kernel

set_option maxHeartbeats 5000000 in
-- The kernel computes the entries of the finite walk or matrix certificate.
private theorem secondCoefficient :
    liftEntries ℤ (adjacency firstFaces) * mixed +
        liftEntries ℤ (degreeMatrix firstFaces) * stepSquare =
      mixed * liftEntries ℤ (adjacency secondFaces) +
        stepSquare * liftEntries ℤ (degreeMatrix secondFaces) := by
  apply checked
  decide +kernel

set_option maxHeartbeats 5000000 in
-- The kernel computes the entries of the finite walk or matrix certificate.
private theorem thirdCoefficient :
    liftEntries ℤ (adjacency firstFaces) * degreeSquare +
        liftEntries ℤ (degreeMatrix firstFaces) * mixed =
      degreeSquare * liftEntries ℤ (adjacency secondFaces) +
        mixed * liftEntries ℤ (degreeMatrix secondFaces) := by
  apply checked
  decide +kernel

set_option maxHeartbeats 5000000 in
-- The kernel computes the entries of the finite walk or matrix certificate.
private theorem fourthCoefficient :
    liftEntries ℤ (degreeMatrix firstFaces) * degreeSquare =
      degreeSquare * liftEntries ℤ (degreeMatrix secondFaces) := by
  apply checked
  decide +kernel

set_option maxHeartbeats 5000000 in
-- The kernel computes the entries of the finite walk or matrix certificate.
private theorem degreeSquareOrthogonal : degreeSquare.transpose * degreeSquare = 1 := by
  apply checked
  decide +kernel

variable {R S : Type*} [CommRing R] [CommRing S]

private def coefficients (R : Type*) [CommRing R] : Square ℤ →+* Square R :=
  (Int.castRingHom R).mapMatrix

private theorem mapLift (f : R →+* S) (M : Square ℕ) :
    f.mapMatrix (liftEntries R M) = liftEntries S M := by
  ext
  simp [liftEntries]

private theorem mapCoefficients (f : R →+* S) (M : Square ℤ) :
    f.mapMatrix (coefficients R M) = coefficients S M := by
  ext
  simp [coefficients]

private theorem mapScaled (f : R →+* S) (r : R) (M : Square R) :
    f.mapMatrix (r • M) = f r • f.mapMatrix M := by
  ext
  simp [Matrix.smul_apply]

def pencil (f : Faces) (a b c : R) : Square R :=
  a • (1 : Square R) + (b • liftEntries R (adjacency f) + c • liftEntries R (degreeMatrix f))

def movingMatrix (b c : R) : Square R :=
  (b^2) • coefficients R stepSquare + (b*c) • coefficients R mixed +
    (c^2) • coefficients R degreeSquare

private theorem expandLeft (b c : R) (A D U V W : Square R) :
    (b • A + c • D) * ((b^2) • U + (b*c) • V + (c^2) • W) =
      (b^3) • (A*U) + (b^2*c) • (A*V + D*U) +
      (b*c^2) • (A*W + D*V) + (c^3) • (D*W) := by
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_add]
  rw [show b^2 * b = b^3 by ring, show b*c*b = b^2*c by ring,
      show c^2*b = b*c^2 by ring, show b*c*c = b*c^2 by ring, show c^2*c = c^3 by ring]
  simp only [add_comm, add_left_comm, add_assoc]

private theorem expandRight (b c : R) (A D U V W : Square R) :
    ((b^2) • U + (b*c) • V + (c^2) • W) * (b • A + c • D) =
      (b^3) • (U*A) + (b^2*c) • (V*A + U*D) +
      (b*c^2) • (W*A + V*D) + (c^3) • (W*D) := by
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_add]
  rw [show b * b^2 = b^3 by ring, show b * (b*c) = b^2*c by ring,
      show c * b^2 = b^2*c by ring, show c * (b*c) = b*c^2 by ring, show c * c^2 = c^3 by ring]
  simp only [add_comm, add_left_comm, add_assoc]

/-- The transport matrix varies with the chosen pencil. -/
theorem movingMatrixIntertwines (a b c : R) :
    pencil firstFaces a b c * movingMatrix b c =
    movingMatrix b c * pencil secondFaces a b c := by
  have h1 := congrArg (Int.castRingHom R).mapMatrix firstCoefficient
  have h2 := congrArg (Int.castRingHom R).mapMatrix secondCoefficient
  have h3 := congrArg (Int.castRingHom R).mapMatrix thirdCoefficient
  have h4 := congrArg (Int.castRingHom R).mapMatrix fourthCoefficient
  simp only [map_add, map_mul, mapLift] at h1 h2 h3 h4
  unfold pencil
  rw [Matrix.add_mul, Matrix.mul_add (movingMatrix b c), Matrix.smul_mul, Matrix.mul_smul,
      one_mul, mul_one]
  unfold movingMatrix
  rw [expandLeft, expandRight]
  unfold coefficients
  rw [h1, h2, h3, h4]

private theorem mapPencil (f : R →+* S) (faces : Faces) (a b c : R) :
    f.mapMatrix (pencil faces a b c) = pencil faces (f a) (f b) (f c) := by
  simp only [pencil, map_add, mapScaled, map_one, mapLift]

private theorem mapMoving (f : R →+* S) (b c : R) :
    f.mapMatrix (movingMatrix b c) = movingMatrix (f b) (f c) := by
  simp only [movingMatrix, map_add, mapScaled, mapCoefficients, map_pow, map_mul]

private abbrev Parameters := MvPolynomial (Fin 3) ℤ

private def assign (a b c : R) : Parameters →+* R :=
  MvPolynomial.eval₂Hom (Int.castRingHom R) ![a,b,c]

open MvPolynomial in
private theorem assignFirst (a b c : R) : assign a b c (X 0) = a := by
  rw [assign, eval₂Hom_X']
  rfl

open MvPolynomial in
private theorem assignSecond (a b c : R) : assign a b c (X 1) = b := by
  rw [assign, eval₂Hom_X']
  rfl

open MvPolynomial in
private theorem assignThird (a b c : R) : assign a b c (X 2) = c := by
  rw [assign, eval₂Hom_X']
  rfl

private theorem degreeSquareNonsingular : degreeSquare.det ≠ 0 := by
  have h := congrArg Matrix.det degreeSquareOrthogonal
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  intro bad
  rw [bad, mul_zero] at h
  exact zero_ne_one h

open MvPolynomial in
private theorem movingDeterminantNonzero :
    (movingMatrix (X 1 : Parameters) (X 2)).det ≠ 0 := by
  intro h
  have atPermutation := congrArg (assign (0 : ℤ) 0 1) h
  rw [RingHom.map_det, mapMoving, assignSecond, assignThird, map_zero] at atPermutation
  have hcoeff : coefficients ℤ degreeSquare = degreeSquare := by
    ext
    simp [coefficients]
  simp [movingMatrix, hcoeff, degreeSquareNonsingular] at atPermutation

open MvPolynomial in
/-- Polynomial identity over three independent variables. -/
theorem universalPencilIdentity :
    (pencil firstFaces (X 0 : Parameters) (X 1) (X 2)).det =
    (pencil secondFaces (X 0 : Parameters) (X 1) (X 2)).det := by
  have eq := congrArg Matrix.det
    (movingMatrixIntertwines (X 0 : Parameters) (X 1) (X 2))
  rw [Matrix.det_mul, Matrix.det_mul, mul_comm (movingMatrix _ _).det] at eq
  exact mul_right_cancel₀ movingDeterminantNonzero eq

/-- All specializations, including singular pencils, over any commutative ring. -/
theorem allLinearPencilsAgree (a b c : R) :
    (pencil firstFaces a b c).det = (pencil secondFaces a b c).det := by
  have e := congrArg (assign a b c) universalPencilIdentity
  simpa only [RingHom.map_det, mapPencil, assignFirst, assignSecond, assignThird] using e

end ThirteenVertexTwins
