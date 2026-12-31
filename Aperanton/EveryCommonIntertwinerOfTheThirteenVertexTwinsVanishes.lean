import Aperanton.TwoThirteenVertexTriangulationsFirstDifferAtSevenLetters

/-!
# The common intertwiner space is zero

The graph with label 35538 admits a return from degree five visiting
degrees 7, 3, 4, 8, 5. The graph with label 35630 does not. In each graph
only vertex 2 has degree five. Starting there, further degree-selective
walks on the second graph generate every coordinate vector.
-/

set_option autoImplicit false
set_option maxRecDepth 8192

namespace ThirteenVertexTwins

def degreeFilter (f : Faces) (d : ℕ) : Square ℕ :=
  Matrix.diagonal fun i => if degreeMatrix f i i = d then 1 else 0

/-- Start at degree five. The most recently visited degree is at the head. -/
def filteredWalk (f : Faces) : List ℕ → Square ℕ
  | [] => degreeFilter f 5
  | d :: tail => degreeFilter f d * adjacency f * filteredWalk f tail

private def agrees (M N : Square ℕ) :=
  (List.finRange 13).all fun i => (List.finRange 13).all fun j => M i j == N i j

private theorem fromCheck {M N : Square ℕ} (h : agrees M N = true) : M = N := by
  apply Matrix.ext
  simpa [agrees, List.all_eq_true] using h

set_option maxHeartbeats 12000000 in
-- The kernel computes the entries of the finite walk or matrix certificate.
theorem returnInFirst :
    filteredWalk firstFaces [5,8,4,3,7] = degreeFilter firstFaces 5 := by
  apply fromCheck
  decide +kernel

set_option maxHeartbeats 12000000 in
-- The kernel computes the entries of the finite walk or matrix certificate.
theorem noReturnInSecond :
    filteredWalk secondFaces [5,8,4,3,7] = 0 := by
  apply fromCheck
  decide +kernel

private def paths : Vertex → List ℕ :=
  ![[3], [4], [], [9], [8], [7], [4,3,9], [4,3,8], [4,3,7],
    [3,9], [9,9], [3,8], [3,7]]

private def extra (i : Vertex) : Square ℕ :=
  if i = 6 then filteredWalk secondFaces [4]
  else if i = 9 then filteredWalk secondFaces [3]
  else 0

set_option maxHeartbeats 12000000 in
-- The kernel computes the entries of the finite walk or matrix certificate.
private theorem basisCertificate (i : Vertex) :
    filteredWalk secondFaces (paths i) = Matrix.single i 2 1 + extra i := by
  have test : (List.finRange 13).all (fun j =>
      agrees (filteredWalk secondFaces (paths j)) (Matrix.single j 2 1 + extra j)) = true := by
    decide +kernel
  exact fromCheck (List.all_eq_true.mp test i (by simp))

variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R]

omit [IsDomain R] [CharZero R] in
private theorem liftDiagonal (v : Vertex → ℕ) :
    liftEntries R (Matrix.diagonal v) = Matrix.diagonal (fun i => (v i : R)) := by
  ext
  simp [liftEntries, Matrix.diagonal_apply]

private theorem filterIntertwines (S : Square R)
    (d : liftEntries R (degreeMatrix firstFaces) * S =
         S * liftEntries R (degreeMatrix secondFaces)) (degree : ℕ) :
    liftEntries R (degreeFilter firstFaces degree) * S =
    S * liftEntries R (degreeFilter secondFaces degree) := by
  ext i j
  have h := congrArg (fun M : Square R => M i j) d
  simp only [degreeMatrix, liftDiagonal, Matrix.diagonal_mul, Matrix.mul_diagonal] at h
  simp only [degreeFilter, degreeMatrix, Matrix.diagonal_apply_eq, liftDiagonal,
      Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases hs : S i j = 0
  · simp [hs]
  · rw [mul_comm (S i j)] at h
    have same := Nat.cast_injective (mul_right_cancel₀ hs h)
    rw [same, mul_comm]

private theorem walkIntertwines (S : Square R)
    (a : liftEntries R (adjacency firstFaces) * S =
         S * liftEntries R (adjacency secondFaces))
    (d : liftEntries R (degreeMatrix firstFaces) * S =
         S * liftEntries R (degreeMatrix secondFaces)) (path : List ℕ) :
    liftEntries R (filteredWalk firstFaces path) * S =
    S * liftEntries R (filteredWalk secondFaces path) := by
  induction path with
  | nil => exact filterIntertwines S d 5
  | cons t path ih =>
    simp only [filteredWalk, map_mul]
    rw [mul_assoc, ih, ← mul_assoc, mul_assoc _ _ S, a, ← mul_assoc,
      filterIntertwines S d t, mul_assoc, mul_assoc, mul_assoc]

/-- A joint intertwiner must vanish even without an invertibility assumption. -/
theorem everyCommonIntertwinerVanishes (S : Square R)
    (a : liftEntries R (adjacency firstFaces) * S =
         S * liftEntries R (adjacency secondFaces))
    (d : liftEntries R (degreeMatrix firstFaces) * S =
         S * liftEntries R (degreeMatrix secondFaces)) : S = 0 := by
  have anchor := walkIntertwines S a d [5,8,4,3,7]
  rw [returnInFirst, noReturnInSecond, map_zero, mul_zero] at anchor
  have killed (path : List ℕ) : S * liftEntries R (filteredWalk secondFaces path) = 0 := by
    rw [← walkIntertwines S a d]
    induction path with
    | nil => exact anchor
    | cons t path ih =>
      simp only [filteredWalk, map_mul]
      rw [mul_assoc, ih, mul_zero]
  ext i j
  have noExtra : S * liftEntries R (extra j) = 0 := by
    unfold extra
    split
    · exact killed _
    · split
      · exact killed _
      · simp
  have col := killed (paths j)
  rw [basisCertificate, map_add, Matrix.mul_add, noExtra, add_zero] at col
  have entry := congrArg (fun M : Square R => M i 2) col
  simpa only [liftEntries, RingHom.mapMatrix_apply, Matrix.map_single, map_one,
    Matrix.mul_single_apply_same, mul_one, Matrix.zero_apply] using entry

end ThirteenVertexTwins
