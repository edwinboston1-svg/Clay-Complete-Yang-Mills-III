import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Ordered trace tests on the two thirteen-vertex graphs

The input consists of the two 22-face lists in the III repository at
beb73b709b5385f133e6d0223728818fc8977e0a, under EXPORT/dioskouroi.
Vertices retain their original labels. The only special property used
to build adjacency is that two distinct vertices share a listed face.
-/
set_option autoImplicit false
set_option maxRecDepth 8192

namespace ThirteenVertexTwins

abbrev Vertex := Fin 13
abbrev Square (R : Type*) := Matrix Vertex Vertex R
abbrev Faces := List (List Vertex)

def firstFaces : Faces :=
  [[0,1,2], [0,1,3], [0,2,3], [1,2,4], [1,3,4], [2,3,5],
   [2,4,5], [3,4,6], [3,5,8], [3,6,9], [3,8,12], [3,9,12],
   [4,5,7], [4,6,10], [4,7,9], [4,9,10], [5,7,11], [5,8,9],
   [5,9,11], [6,9,10], [7,9,11], [8,9,12]]

def secondFaces : Faces :=
  [[0,1,2], [0,1,3], [0,2,3], [1,2,4], [1,3,4], [2,3,5],
   [2,4,5], [3,4,6], [3,5,8], [3,6,9], [3,8,10], [3,9,10],
   [4,5,7], [4,6,10], [4,7,11], [4,10,11], [5,7,10], [5,8,12],
   [5,10,12], [6,9,10], [7,10,11], [8,10,12]]

def adjacency (f : Faces) : Square ℕ :=
  Matrix.of fun i j =>
    if i != j && f.any (fun s => s.contains i && s.contains j) then 1 else 0

def degreeMatrix (f : Faces) : Square ℕ :=
  Matrix.diagonal fun i => ∑ j, adjacency f i j

inductive Letter where
  | step
  | degree
  deriving DecidableEq

open Letter

def orderedProduct (f : Faces) : List Letter → Square ℕ
  | [] => 1
  | step :: w => adjacency f * orderedProduct f w
  | degree :: w => degreeMatrix f * orderedProduct f w

def orderedTrace (f : Faces) (w : List Letter) := Matrix.trace (orderedProduct f w)

def forward : List Letter := [step,step,step,step,degree,step,degree]
def backward : List Letter := [step,step,step,degree,step,step,degree]

private def total (v : Vertex → ℕ) : ℕ :=
  v 0 + v 1 + v 2 + v 3 + v 4 + v 5 + v 6 + v 7 + v 8 + v 9 + v 10 + v 11 + v 12

private theorem total_eq (v : Vertex → ℕ) : (∑ i, v i) = total v := by
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  unfold total
  simp only [add_assoc]
  rfl

private def entries (f : Faces) : List Letter → Vertex → Vertex → ℕ
  | [], i, j => if i == j then 1 else 0
  | step :: w, i, j => total (fun k => adjacency f i k * entries f w k j)
  | degree :: w, i, j => total (fun k => adjacency f i k) * entries f w i j

private def readTrace (f : Faces) (w : List Letter) : ℕ := total fun i => entries f w i i

private theorem entries_eq (f : Faces) (w : List Letter) (i j : Vertex) :
    orderedProduct f w i j = entries f w i j := by
  induction w generalizing i with
  | nil => simp [orderedProduct, entries, Matrix.one_apply]
  | cons x w ih =>
    cases x with
    | step => simp only [orderedProduct, Matrix.mul_apply, ih, total_eq, entries]
    | degree => simp only [orderedProduct, degreeMatrix, Matrix.diagonal_mul, ih, total_eq, entries]

private theorem readTrace_eq (f : Faces) (w : List Letter) :
    orderedTrace f w = readTrace f w := by
  simp only [orderedTrace, Matrix.trace, Matrix.diag_apply, entries_eq, total_eq, readTrace]

private def through : ℕ → List (List Letter)
  | 0 => [[]]
  | n+1 => [] :: ((through n).flatMap fun w => [step :: w, degree :: w])

private theorem mem_through {w : List Letter} {n : ℕ} (h : w.length ≤ n) :
    w ∈ through n := by
  induction n generalizing w with
  | zero =>
    have : w = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
    simp [this, through]
  | succ n ih =>
    cases w with
    | nil => simp [through]
    | cons x w =>
      refine List.mem_cons.mpr (.inr (List.mem_flatMap.mpr ⟨w, ih (by simpa using h), ?_⟩))
      cases x <;> simp

def rotations (w : List Letter) := (List.range w.length).map fun n => w.rotate n

private def checkWord (w : List Letter) : Bool :=
  let x := readTrace firstFaces w
  let y := readTrace secondFaces w
  if w ∈ rotations forward then x == 287672 && y == 287670
  else if w ∈ rotations backward then x == 300312 && y == 300314
  else x == y

set_option maxHeartbeats 5000000 in
-- The kernel computes the entries of the finite walk or matrix certificate.
private theorem allChecks : (through 7).all checkWord = true := by decide +kernel

private theorem rotate_length {w t : List Letter} (h : w ∈ rotations t) :
    w.length = t.length := by
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
  simp

set_option maxHeartbeats 5000000 in
-- The kernel computes the entries of the finite walk or matrix certificate.
theorem forwardValues : orderedTrace firstFaces forward = 287672 ∧
    orderedTrace secondFaces forward = 287670 := by
  simp only [readTrace_eq]
  decide +kernel

set_option maxHeartbeats 5000000 in
-- The kernel computes the entries of the finite walk or matrix certificate.
theorem backwardValues : orderedTrace firstFaces backward = 300312 ∧
    orderedTrace secondFaces backward = 300314 := by
  simp only [readTrace_eq]
  decide +kernel

theorem shortWordsAgree (w : List Letter) (h : w.length ≤ 6) :
    orderedTrace firstFaces w = orderedTrace secondFaces w := by
  have nf : w ∉ rotations forward := fun p =>
    absurd (rotate_length p ▸ h : forward.length ≤ 6) (by decide)
  have nb : w ∉ rotations backward := fun p =>
    absurd (rotate_length p ▸ h : backward.length ≤ 6) (by decide)
  have test := List.all_eq_true.mp allChecks w (mem_through (h.trans (by decide)))
  simpa [checkWord, nf, nb, readTrace_eq] using test

theorem sevenLetterClassification (w : List Letter) (h : w.length = 7) :
    (orderedTrace firstFaces w ≠ orderedTrace secondFaces w) ↔
      w ∈ rotations forward ∨ w ∈ rotations backward := by
  have test := List.all_eq_true.mp allChecks w (mem_through h.le)
  simp only [checkWord] at test
  simp only [readTrace_eq]
  split at test
  · rename_i hf
    simp only [Bool.and_eq_true, beq_iff_eq] at test
    simp [hf, test.1, test.2]
  · rename_i hf
    split at test
    · rename_i hb
      simp only [Bool.and_eq_true, beq_iff_eq] at test
      simp [hb, test.1, test.2]
    · rename_i hb
      simpa [hf, hb] using test

set_option maxHeartbeats 5000000 in
-- The kernel computes the entries of the finite walk or matrix certificate.
theorem distinctRotations :
    ((rotations forward) ++ (rotations backward)).Nodup ∧
    ((rotations forward) ++ (rotations backward)).length = 14 := by decide +kernel

/-- Record how many adjacency and degree factors occur, then compare traces. -/
def traceRecord (w : List Letter) : ℕ × ℕ × ℕ × ℕ :=
  (w.count step, w.count degree, orderedTrace firstFaces w, orderedTrace secondFaces w)

set_option maxHeartbeats 5000000 in
-- Evaluate the two ordered products on all fourteen exceptional words.
theorem exceptionalRecords :
    (rotations forward ++ rotations backward).map traceRecord =
      List.replicate 7 (5, 2, 287672, 287670) ++ List.replicate 7 (5, 2, 300312, 300314) := by
  unfold traceRecord
  simp only [readTrace_eq]
  decide +kernel

section Similarity

variable {R : Type*} [CommSemiring R]

/-- Entrywise change of scalars, specializing the natural walk counts. -/
def liftEntries (R : Type*) [CommSemiring R] : Square ℕ →+* Square R :=
  (Nat.castRingHom R).mapMatrix

theorem traceLift (M : Square ℕ) :
    Matrix.trace (liftEntries R M) = (M.trace : R) := by
  simp [liftEntries, Matrix.trace]

theorem productIntertwines (S : Square R)
    (a : liftEntries R (adjacency firstFaces) * S =
         S * liftEntries R (adjacency secondFaces))
    (d : liftEntries R (degreeMatrix firstFaces) * S =
         S * liftEntries R (degreeMatrix secondFaces)) (w : List Letter) :
    liftEntries R (orderedProduct firstFaces w) * S =
    S * liftEntries R (orderedProduct secondFaces w) := by
  induction w with
  | nil => simp [orderedProduct]
  | cons x w ih =>
    cases x with
    | step =>
      simp only [orderedProduct, map_mul]
      rw [mul_assoc, ih, ← mul_assoc, a, mul_assoc]
    | degree =>
      simp only [orderedProduct, map_mul]
      rw [mul_assoc, ih, ← mul_assoc, d, mul_assoc]

/-- The argument works over any characteristic-zero commutative semiring. -/
theorem noSimultaneousSimilarity [CharZero R] (S T : Square R)
    (st : S * T = 1) (ts : T * S = 1)
    (a : liftEntries R (adjacency firstFaces) * S =
         S * liftEntries R (adjacency secondFaces))
    (d : liftEntries R (degreeMatrix firstFaces) * S =
         S * liftEntries R (degreeMatrix secondFaces)) : False := by
  have equal : orderedTrace firstFaces forward = orderedTrace secondFaces forward := by
    apply (Nat.cast_injective (R := R))
    unfold orderedTrace
    rw [← traceLift, ← traceLift]
    calc
      _ = Matrix.trace (liftEntries R (orderedProduct firstFaces forward) * S * T) := by
        rw [mul_assoc, st, mul_one]
      _ = _ := by
        rw [productIntertwines S a d forward, Matrix.trace_mul_cycle, ts, one_mul]
  rw [forwardValues.1, forwardValues.2] at equal
  exact absurd equal (by decide)

end Similarity

end ThirteenVertexTwins
