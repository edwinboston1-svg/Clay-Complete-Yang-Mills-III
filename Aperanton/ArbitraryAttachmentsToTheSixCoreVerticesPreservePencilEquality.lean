import Aperanton.AllLinearPencilsOfTheThirteenVertexTwinsHaveEqualDeterminants
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Arbitrary attachments along the six original vertices preserve pencil equality

The two displayed matrices are enlarged by the same finite set of new indices.
One arbitrary matrix may then change every entry whose two indices belong to
the added set or the old vertices 0 to 5. This includes new edges, changing
old core edges, and arbitrary corrections to degrees on the attachment set.
The only untouched entries are those incident to the seven cap vertices.
-/

set_option autoImplicit false
set_option maxRecDepth 8192

namespace ThirteenVertexTwins

variable {R S I : Type*} [CommRing R] [CommRing S]

private theorem movingMap (b c : R) (f : R →+* S) :
    f.mapMatrix (movingMatrix b c) = movingMatrix (f b) (f c) := by
  ext
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, movingMatrix, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, map_add, map_mul, map_pow]
  change _ * f (↑(_ : ℤ)) + _ * f (↑(_ : ℤ)) + _ * f (↑(_ : ℤ)) = _
  simp only [map_intCast]
  rfl

private def scale (b c : R) : R := 3*b^2+c^2

set_option maxHeartbeats 4000000 in
-- The kernel computes the entries of the finite walk or matrix certificate.
private theorem threeChecks : ∀ i j : Vertex, i.val < 6 ∨ j.val < 6 →
    movingMatrix (1 : ℤ) 0 i j = (if i = j then 3 else 0) ∧
    movingMatrix (1 : ℤ) 1 i j = (if i = j then 4 else 0) ∧
    movingMatrix (0 : ℤ) 1 i j = (if i = j then 1 else 0) := by
  intro i j h
  have test : (List.finRange 13).all (fun i => (List.finRange 13).all fun j =>
      if i.val < 6 ∨ j.val < 6 then
      movingMatrix (1 : ℤ) 0 i j == (if i = j then 3 else 0) &&
      movingMatrix (1 : ℤ) 1 i j == (if i = j then 4 else 0) &&
      movingMatrix (0 : ℤ) 1 i j == (if i = j then 1 else 0) else true) = true := by decide +kernel
  simpa [h, and_assoc] using List.all_eq_true.mp (List.all_eq_true.mp test i (by simp)) j (by simp)

theorem movingMatrixOnCore (b c : R) (i j : Vertex) (h : i.val < 6 ∨ j.val < 6) :
    movingMatrix b c i j = if i = j then scale b c else 0 := by
  have interp : movingMatrix b c i j =
      b^2 * movingMatrix (1 : R) 0 i j +
      b*c * (movingMatrix (1 : R) 1 i j - movingMatrix (1 : R) 0 i j - movingMatrix (0 : R) 1 i j) +
      c^2 * movingMatrix (0 : R) 1 i j := by
    simp only [movingMatrix, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have cast (u v : ℤ) :
      movingMatrix (u : R) (v : R) i j = (Int.cast (movingMatrix u v i j) : R) := by
    have t := congrArg (fun M : Square R => M i j) (movingMap u v (Int.castRingHom R)).symm
    simpa using t
  have h1 := cast 1 0
  have h2 := cast 1 1
  have h3 := cast 0 1
  obtain ⟨e1,e2,e3⟩ := threeChecks i j h
  simp only [Int.cast_one, Int.cast_zero, e1, e2, e3] at h1 h2 h3
  rw [interp, h1, h2, h3]
  by_cases eq : i = j <;> simp [eq, scale]
  ring

abbrev Enlarged (I R : Type*) := Matrix (I ⊕ Vertex) (I ⊕ Vertex) R

variable (I) [Fintype I] [DecidableEq I]

def inCore : I ⊕ Vertex → Bool
  | .inl _ => true
  | .inr i => decide (i.val < 6)

private def projection (R : Type*) [CommRing R] : Enlarged I R :=
  Matrix.diagonal fun i => if inCore I i then 1 else 0

private def transport (b c : R) : Enlarged I R :=
  Matrix.fromBlocks (scale b c • (1 : Matrix I I R)) 0 0 (movingMatrix b c)

omit [Fintype I] in
private theorem transportEntry (b c : R) (i j : I ⊕ Vertex)
    (h : inCore I i = true ∨ inCore I j = true) :
    transport I b c i j = if i = j then scale b c else 0 := by
  cases i <;> cases j
  · simp [transport, Matrix.one_apply]
  · simp [transport]
  · simp [transport]
  · simp only [inCore, transport, Matrix.fromBlocks_apply₂₂, Sum.inr.injEq,
      decide_eq_true_eq] at h ⊢
    exact movingMatrixOnCore b c _ _ h

private theorem leftScale (b c : R) :
    projection I R * transport I b c = scale b c • projection I R := by
  ext i j
  simp only [projection, Matrix.diagonal_mul, Matrix.smul_apply, Matrix.diagonal_apply]
  by_cases h : inCore I i = true
  · rw [transportEntry I b c i j (Or.inl h)]
    split_ifs <;> simp_all
  · simp [h]

private theorem rightScale (b c : R) :
    transport I b c * projection I R = scale b c • projection I R := by
  ext i j
  simp only [projection, Matrix.mul_diagonal, Matrix.smul_apply, Matrix.diagonal_apply]
  by_cases h : inCore I j = true
  · rw [transportEntry I b c i j (Or.inr h)]
    split_ifs <;> simp_all
  · by_cases e : i = j <;> simp_all

/-- An arbitrary common alteration supported on the enlarged core. -/
def attachedPencil (faces : Faces) (a b c : R) (M : Enlarged I R) : Enlarged I R :=
  Matrix.fromBlocks (0 : Matrix I I R) 0 0 (pencil faces a b c) +
    projection I R * M * projection I R

theorem attachedPencilEntry (faces : Faces) (a b c : R) (M : Enlarged I R)
    (i j : I ⊕ Vertex) :
    attachedPencil I faces a b c M i j =
      (Matrix.fromBlocks (0 : Matrix I I R) 0 0 (pencil faces a b c)) i j +
      (if inCore I i && inCore I j then M i j else 0) := by
  simp only [attachedPencil, Matrix.add_apply, projection, Matrix.mul_diagonal,
    Matrix.diagonal_mul]
  cases inCore I i <;> cases inCore I j <;> simp

private theorem attachedTransport (a b c : R) (M : Enlarged I R) :
    attachedPencil I firstFaces a b c M * transport I b c =
    transport I b c * attachedPencil I secondFaces a b c M := by
  have base :
      Matrix.fromBlocks (0 : Matrix I I R) 0 0 (pencil firstFaces a b c) * transport I b c =
      transport I b c * Matrix.fromBlocks (0 : Matrix I I R) 0 0 (pencil secondFaces a b c) := by
    simp [transport, Matrix.fromBlocks_multiply, movingMatrixIntertwines]
  unfold attachedPencil
  rw [Matrix.add_mul, Matrix.mul_add, base]
  congr 1
  rw [Matrix.mul_assoc, leftScale, Matrix.mul_smul, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, rightScale, Matrix.smul_mul, Matrix.smul_mul]

private theorem appliedProjection (f : R →+* S) :
    f.mapMatrix (projection I R) = projection I S := by
  ext
  simp [projection, Matrix.diagonal_apply, apply_ite f]

private theorem appliedBase (f : R →+* S) (faces : Faces) (a b c : R) :
    f.mapMatrix (Matrix.fromBlocks (0 : Matrix I I R) 0 0 (pencil faces a b c)) =
    Matrix.fromBlocks (0 : Matrix I I S) 0 0 (pencil faces (f a) (f b) (f c)) := by
  have hp : f.mapMatrix (pencil faces a b c) = pencil faces (f a) (f b) (f c) := by
    ext
    simp [pencil, Matrix.smul_apply, liftEntries, Matrix.one_apply, apply_ite f]
  ext i j
  cases i <;> cases j
  · simp
  · simp
  · simp
  · simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.fromBlocks_apply₂₂]
    exact congrArg (fun M : Square S => M _ _) hp

private theorem appliedAttachment (f : R →+* S) (faces : Faces) (a b c : R)
    (M : Enlarged I R) :
    f.mapMatrix (attachedPencil I faces a b c M) =
    attachedPencil I faces (f a) (f b) (f c) (f.mapMatrix M) := by
  simp only [attachedPencil, map_add, map_mul, appliedBase, appliedProjection]

set_option maxHeartbeats 4000000 in
-- The kernel computes the entries of the finite walk or matrix certificate.
private theorem specialTransport : (movingMatrix (0 : ℤ) 1).det ≠ 0 := by
  let T := movingMatrix (0 : ℤ) 1
  have orth : T.transpose * T = 1 := by
    have check : (List.finRange 13).all (fun i => (List.finRange 13).all fun j =>
      (T.transpose * T) i j == (1 : Square ℤ) i j) = true := by
      unfold T
      decide +kernel
    apply Matrix.ext
    simpa [List.all_eq_true] using check
  have h := congrArg Matrix.det orth
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  intro hx
  change T.det = 0 at hx
  rw [hx, mul_zero] at h
  exact zero_ne_one h

open MvPolynomial

private abbrev Coordinates := Fin 3 ⊕ ((I ⊕ Vertex) × (I ⊕ Vertex))
private abbrev Symbols := MvPolynomial (Coordinates I) ℤ

private noncomputable def param (i : Fin 3) : Symbols I := X (.inl i)
private noncomputable def symbolsMatrix : Enlarged I (Symbols I) :=
  Matrix.of fun i j => X (.inr (i,j))

private def values (a b c : R) (M : Enlarged I R) : Symbols I →+* R :=
  eval₂Hom (Int.castRingHom R) (Sum.elim ![a,b,c] (fun p => M p.1 p.2))

omit [Fintype I] [DecidableEq I] in
private theorem evalFirst (a b c : R) (M : Enlarged I R) :
    values I a b c M (param I 0) = a := by
  rw [values, param, eval₂Hom_X']
  rfl

omit [Fintype I] [DecidableEq I] in
private theorem evalSecond (a b c : R) (M : Enlarged I R) :
    values I a b c M (param I 1) = b := by
  rw [values, param, eval₂Hom_X']
  rfl

omit [Fintype I] [DecidableEq I] in
private theorem evalThird (a b c : R) (M : Enlarged I R) :
    values I a b c M (param I 2) = c := by
  rw [values, param, eval₂Hom_X']
  rfl

private theorem evalMatrix (a b c : R) (M : Enlarged I R) :
    (values I a b c M).mapMatrix (symbolsMatrix I) = M := by
  ext
  simp [values, symbolsMatrix]

private theorem nonzeroDetBeforeSpecializing :
    (transport I (param I 1) (param I 2)).det ≠ 0 := by
  rw [transport, Matrix.det_fromBlocks_zero₂₁, Matrix.det_smul, Matrix.det_one, mul_one]
  apply mul_ne_zero
  · apply pow_ne_zero
    intro h
    have e := congrArg (values I (0 : ℤ) 0 1 0) h
    simp [scale, evalSecond, evalThird] at e
  · intro h
    have e := congrArg (values I (0 : ℤ) 0 1 0) h
    rw [RingHom.map_det, movingMap, evalSecond, evalThird, map_zero] at e
    exact specialTransport e

/-- The same determinant after every common core change, over any commutative ring. -/
theorem arbitraryCoreDeterminant (a b c : R) (M : Enlarged I R) :
    (attachedPencil I firstFaces a b c M).det =
    (attachedPencil I secondFaces a b c M).det := by
  have eq := congrArg Matrix.det
    (attachedTransport I (param I 0) (param I 1) (param I 2) (symbolsMatrix I))
  rw [Matrix.det_mul, Matrix.det_mul, mul_comm (transport _ _ _).det] at eq
  have polynomial := mul_right_cancel₀ (nonzeroDetBeforeSpecializing I) eq
  have e := congrArg (values I a b c M) polynomial
  simpa only [RingHom.map_det, appliedAttachment, evalFirst, evalSecond, evalThird, evalMatrix]
    using e

end ThirteenVertexTwins
