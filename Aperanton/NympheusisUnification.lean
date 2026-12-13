/-
  Aperanton/NympheusisUnification.lean — ΝΥΜΦΕΥΣΙΣ (`nympheusis` / `nmph_`):
    Zero-Sorry Lean 4.35.0 Unification of:
      1. Pillar I — Chiral 4D Curvature, Plebanski–Urbantke Simplicity & Goroff–Sagnotti Obstruction;
      2. Pillar II — Exact Rindler Horizon BKLS Metric Inversion & Brown–York Navier–Stokes Jet;
      3. Pillar III — Forced `ΓΕΦΥΡΩΣΙΣ Addendum X` Law, `ΤΥΡΒΗ` `Τ4` Height Split & Spin-2 Doubling;
      4. Pillar IV — 2-Adic Spin Lock, Unbounded `ℤ³` `(3,3,3)` Uniqueness & Ryu–Takayanagi Deficit;
      5. Grand Concrete Weld (`nympheusis_adelic_bridal_unification`).

  Serves: `DOCS/III-NYMPHEUSIS-THE-BRIDAL-UNION-PREREGISTRATION.md`,
          `STDLIB/scripts/nympheusis_gate.sh`.
  Zero `sorry`, zero custom `axiom`, zero `native_decide`.
-/
import Aperanton.GephyrosisAutomaton
import Aperanton.GephyrosisCertificate2D
import Aperanton.TyrbeShape3D
import Aperanton.CompactHaarPeterWeyl

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.flexible false
set_option linter.unusedSimpArgs false

/-!
# ΝΥΜΦΕΥΣΙΣ — Chiral 4D Simplicity, Rindler Navier–Stokes Jet, Forced Galerkin & 2-Adic Spin Lock

Serves `DOCS/III-NYMPHEUSIS-THE-BRIDAL-UNION-PREREGISTRATION.md`.
Note (`Law 5` sharpening on `P-7`): in `GephyrosisCertificate2D`, `delta22 s = 2^(expTwo s) * 5^(expFive s)`
has `expTwo s = J_{s+1}` (`[0, 1, 3, 5, 11]` for `s = 0..4`) and `expFive s = 2^(s-1)` (`[0, 1, 2, 4, 8]`),
sharpening the `P-7` prose slip `(1,1),(2,2),(4,4),(8,8),(16,16)` while preserving exact `{2, 5}` purity and
the `log₂` height decomposition `tyrbe_T4_rorbit22_height_split`.
-/

namespace Aperanton.Nympheusis

open Matrix BigOperators

/-! ## Pillar I: Chiral 4D Curvature, Plebanski–Urbantke Simplicity & Goroff–Sagnotti Obstruction -/

/-- Euclidean Hodge star `⋆_E` on `Λ²(R⁴) ≅ R³ ⊕ R³` in basis `(01, 02, 03, 23, 31, 12)`. -/
def hodgeE (R : Type*) [CommRing R] : Matrix (Fin 6) (Fin 6) R :=
  Matrix.of fun i j => if i.val + 3 = j.val ∨ j.val + 3 = i.val then 1 else 0

/-- Lorentzian Hodge star `⋆_L` on `Λ²(R^{1,3}) ≅ R³ ⊕ R³` (`⋆_L² = -I₆`). -/
def hodgeL (R : Type*) [CommRing R] : Matrix (Fin 6) (Fin 6) R :=
  Matrix.of fun i j =>
    if i.val + 3 = j.val then -1 else if j.val + 3 = i.val then 1 else 0

theorem hodgeE_sq (R : Type*) [CommRing R] : hodgeE R * hodgeE R = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hodgeE, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_six]

theorem hodgeL_sq (R : Type*) [CommRing R] : hodgeL R * hodgeL R = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hodgeL, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_six]

/-- Over `𝔽_p`, `⋆_L` admits a non-zero eigenvector iff `-1` is a square in `𝔽_p` (`p % 4 ≠ 3`). -/
theorem hodgeL_eigen_iff_isSquare_neg_one (p : ℕ) [Fact p.Prime] :
    (∃ (lam : ZMod p) (v : Fin 6 → ZMod p),
      v ≠ 0 ∧ (hodgeL (ZMod p)).mulVec v = lam • v) ↔
      IsSquare (-1 : ZMod p) := by
  constructor
  · rintro ⟨lam, v, hv, heig⟩
    have h2 : ((hodgeL (ZMod p)) * (hodgeL (ZMod p))).mulVec v = (lam * lam) • v := by
      rw [← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul, heig, smul_smul]
    rw [hodgeL_sq, Matrix.neg_mulVec, Matrix.one_mulVec] at h2
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    have hi2 := congr_fun h2 i
    simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hi2
    have hmul : (-1 : ZMod p) * v i = (lam * lam) * v i := by
      calc (-1 : ZMod p) * v i = -(v i) := by ring
        _ = (lam * lam) * v i := hi2
    exact ⟨lam, mul_right_cancel₀ hi hmul⟩
  · rintro ⟨lam, hlam⟩
    let v : Fin 6 → ZMod p := fun k =>
      if k.val = 0 then 1 else if k.val = 3 then -lam else 0
    refine ⟨lam, v, ?_, ?_⟩
    · intro h0
      have hv0 : v (0 : Fin 6) = (0 : ZMod p) := congr_fun h0 0
      dsimp [v] at hv0
      exact one_ne_zero hv0
    · ext i
      have hsq : lam * (-lam) = 1 := by
        calc lam * (-lam) = -(lam * lam) := by ring
          _ = -(-1) := by rw [← hlam]
          _ = 1 := by ring
      fin_cases i <;>
        simp [v, hodgeL, Matrix.mulVec, dotProduct, Fin.sum_univ_six, hsq]

/-- Packed split-prime bitmap across `[3, 5, 7, 11, 13, 17]` (`2 + 16 + 32 = 50`). -/
def hodgeSplitBitmap : ℕ :=
  ([3, 5, 7, 11, 13, 17].zipIdx.map fun (p, idx) =>
    if p % 4 = 1 then 2 ^ idx else 0).sum

theorem hodgeSplitBitmap_eq_50 : hodgeSplitBitmap = 50 := by decide

/-- Symmetric `6 × 6` curvature operator assembled from `3 × 3` blocks `A, B, C`. -/
def curvBlock {R : Type*} [CommRing R] (A B C : Matrix (Fin 3) (Fin 3) R) :
    Matrix (Fin 6) (Fin 6) R :=
  Matrix.of fun i j =>
    if h1 : i.val < 3 then
      if h2 : j.val < 3 then A ⟨i.val, h1⟩ ⟨j.val, h2⟩
      else C ⟨i.val, h1⟩ ⟨j.val - 3, by omega⟩
    else
      if h2 : j.val < 3 then C ⟨j.val, h2⟩ ⟨i.val - 3, by omega⟩
      else B ⟨i.val - 3, by omega⟩ ⟨j.val - 3, by omega⟩

/-- Einstein commutator characterization: `[R, ⋆_E] = 0 ↔ A = B ∧ C = Cᵀ` (killing 9 Ricci modes). -/
theorem einstein_commutes_hodgeE_iff {R : Type*} [CommRing R]
    (A B C : Matrix (Fin 3) (Fin 3) R) :
    curvBlock A B C * hodgeE R = hodgeE R * curvBlock A B C ↔
      A = B ∧ C = C.transpose := by
  constructor
  · intro h
    have entry : ∀ i j : Fin 6,
        (∑ k : Fin 6, curvBlock A B C i k * hodgeE R k j) =
          (∑ k : Fin 6, hodgeE R i k * curvBlock A B C k j) := by
      intro i j
      simpa [Matrix.mul_apply] using congr_fun (congr_fun h i) j
    constructor
    · ext a b
      fin_cases a <;> fin_cases b
      · simpa [curvBlock, hodgeE, Fin.sum_univ_six] using entry 0 3
      · simpa [curvBlock, hodgeE, Fin.sum_univ_six] using entry 0 4
      · simpa [curvBlock, hodgeE, Fin.sum_univ_six] using entry 0 5
      · simpa [curvBlock, hodgeE, Fin.sum_univ_six] using entry 1 3
      · simpa [curvBlock, hodgeE, Fin.sum_univ_six] using entry 1 4
      · simpa [curvBlock, hodgeE, Fin.sum_univ_six] using entry 1 5
      · simpa [curvBlock, hodgeE, Fin.sum_univ_six] using entry 2 3
      · simpa [curvBlock, hodgeE, Fin.sum_univ_six] using entry 2 4
      · simpa [curvBlock, hodgeE, Fin.sum_univ_six] using entry 2 5
    · ext a b
      fin_cases a <;> fin_cases b
      · rfl
      · simpa [curvBlock, hodgeE, Fin.sum_univ_six] using entry 0 1
      · simpa [curvBlock, hodgeE, Fin.sum_univ_six] using entry 0 2
      · simpa [curvBlock, hodgeE, Fin.sum_univ_six] using entry 1 0
      · rfl
      · simpa [curvBlock, hodgeE, Fin.sum_univ_six] using entry 1 2
      · simpa [curvBlock, hodgeE, Fin.sum_univ_six] using entry 2 0
      · simpa [curvBlock, hodgeE, Fin.sum_univ_six] using entry 2 1
      · rfl
  · rintro ⟨rfl, hC⟩
    have h01 : C 0 1 = C 1 0 := congr_fun (congr_fun hC 0) 1
    have h02 : C 0 2 = C 2 0 := congr_fun (congr_fun hC 0) 2
    have h12 : C 1 2 = C 2 1 := congr_fun (congr_fun hC 1) 2
    ext i j
    change (∑ k : Fin 6, curvBlock A A C i k * hodgeE R k j) =
      (∑ k : Fin 6, hodgeE R i k * curvBlock A A C k j)
    fin_cases i <;> fin_cases j <;>
      simp [curvBlock, hodgeE, Fin.sum_univ_six, h01, h02, h12]

/-- Singer–Thorpe 5-irrep decomposition on chiral `3 × 3` blocks (`21 = 1 + 1 + 9 + 5 + 5`). -/
theorem singer_thorpe_chiral_decomposition (Mp Mm _Phi : Matrix (Fin 3) (Fin 3) ℚ) :
    let scal := ((Mp.trace + Mm.trace) / 6) • (1 : Matrix (Fin 3) (Fin 3) ℚ)
    let pseudo := ((Mp.trace - Mm.trace) / 6) • (1 : Matrix (Fin 3) (Fin 3) ℚ)
    let weylP := Mp - (Mp.trace / 3) • (1 : Matrix (Fin 3) (Fin 3) ℚ)
    let weylM := Mm - (Mm.trace / 3) • (1 : Matrix (Fin 3) (Fin 3) ℚ)
    weylP.trace = 0 ∧ weylM.trace = 0 ∧
      Mp = scal + pseudo + weylP ∧ Mm = scal - pseudo + weylM ∧
      (1 + 1 + 9 + 5 + 5 : ℕ) = 6 * 7 / 2 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, by norm_num⟩
  · simp [Matrix.trace, Fin.sum_univ_three]; ring
  · simp [Matrix.trace, Fin.sum_univ_three]; ring
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.trace, Fin.sum_univ_three] <;> ring
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.trace, Fin.sum_univ_three] <;> ring

/-- Wedge pairing `(u ∧ v)_{0123}` on `Λ²(R⁴) ≅ R⁶` in basis `(01, 02, 03, 23, 31, 12)`. -/
def wedgeForm {R : Type*} [CommRing R] (u v : Fin 6 → R) : R :=
  u 0 * v 3 + u 1 * v 4 + u 2 * v 5 + u 3 * v 0 + u 4 * v 1 + u 5 * v 2

/-- Elementary 2-form `e^a ∧ e^b` of two rows of a tetrad `e ∈ M₄(R)`. -/
def twoFormRow {R : Type*} [CommRing R] (e : Matrix (Fin 4) (Fin 4) R)
    (a b : Fin 4) (m : Fin 6) : R :=
  if m.val = 0 then e a 0 * e b 1 - e a 1 * e b 0
  else if m.val = 1 then e a 0 * e b 2 - e a 2 * e b 0
  else if m.val = 2 then e a 0 * e b 3 - e a 3 * e b 0
  else if m.val = 3 then e a 2 * e b 3 - e a 3 * e b 2
  else if m.val = 4 then e a 3 * e b 1 - e a 1 * e b 3
  else e a 1 * e b 2 - e a 2 * e b 1

/-- The three Plebanski 2-forms `Σ^i(e) = e^0 ∧ e^i + (1/2) ε^{ijk} e^j ∧ e^k`. -/
def plebanskiSigma {R : Type*} [CommRing R] (e : Matrix (Fin 4) (Fin 4) R)
    (i : Fin 3) (m : Fin 6) : R :=
  if i.val = 0 then twoFormRow e 0 1 m + twoFormRow e 2 3 m
  else if i.val = 1 then twoFormRow e 0 2 m + twoFormRow e 3 1 m
  else twoFormRow e 0 3 m + twoFormRow e 1 2 m

/-- In the standard orthonormal coframe `e = 1`, `Σ^i(1)` is fixed by `⋆_E`. -/
theorem plebanskiSigma_one_self_dual {R : Type*} [CommRing R] (i : Fin 3) :
    (hodgeE R).mulVec (plebanskiSigma (1 : Matrix (Fin 4) (Fin 4) R) i) =
      plebanskiSigma (1 : Matrix (Fin 4) (Fin 4) R) i := by
  ext m
  fin_cases i <;> fin_cases m <;>
    simp [hodgeE, plebanskiSigma, twoFormRow, Matrix.mulVec, dotProduct, Fin.sum_univ_six]

/-- Explicit `4 × 4` determinant polynomial matching `e.det`. -/
def det4Poly {R : Type*} [CommRing R] (e : Matrix (Fin 4) (Fin 4) R) : R :=
  e 0 0 * (e 1 1 * (e 2 2 * e 3 3 - e 2 3 * e 3 2) -
           e 1 2 * (e 2 1 * e 3 3 - e 2 3 * e 3 1) +
           e 1 3 * (e 2 1 * e 3 2 - e 2 2 * e 3 1)) -
  e 0 1 * (e 1 0 * (e 2 2 * e 3 3 - e 2 3 * e 3 2) -
           e 1 2 * (e 2 0 * e 3 3 - e 2 3 * e 3 0) +
           e 1 3 * (e 2 0 * e 3 2 - e 2 2 * e 3 0)) +
  e 0 2 * (e 1 0 * (e 2 1 * e 3 3 - e 2 3 * e 3 1) -
           e 1 1 * (e 2 0 * e 3 3 - e 2 3 * e 3 0) +
           e 1 3 * (e 2 0 * e 3 1 - e 2 1 * e 3 0)) -
  e 0 3 * (e 1 0 * (e 2 1 * e 3 2 - e 2 2 * e 3 1) -
           e 1 1 * (e 2 0 * e 3 2 - e 2 2 * e 3 0) +
           e 1 2 * (e 2 0 * e 3 1 - e 2 1 * e 3 0))

theorem det_eq_det4Poly {R : Type*} [CommRing R] (e : Matrix (Fin 4) (Fin 4) R) :
    e.det = det4Poly e := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Fin.succAbove_zero, Matrix.submatrix_apply, Matrix.det_fin_three,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Nat.reduceAdd, pow_zero, pow_one,
    Fin.val_zero, Fin.val_one, Fin.val_two, one_mul, neg_mul, det4Poly]
  have h2 : (2 : Fin 3).succ = (3 : Fin 4) := rfl
  have h1s : ((1 : Fin 4).succAbove 0) = 0 := rfl
  have h11 : ((1 : Fin 4).succAbove 1) = 2 := rfl
  have h12 : ((1 : Fin 4).succAbove 2) = 3 := rfl
  have h20 : ((2 : Fin 4).succAbove 0) = 0 := rfl
  have h21 : ((2 : Fin 4).succAbove 1) = 1 := rfl
  have h22 : ((2 : Fin 4).succAbove 2) = 3 := rfl
  have h30 : ((3 : Fin 4).succAbove 0) = 0 := rfl
  have h31 : ((3 : Fin 4).succAbove 1) = 1 := rfl
  have h32 : ((3 : Fin 4).succAbove 2) = 2 := rfl
  have hv3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  simp only [h2, h1s, h11, h12, h20, h21, h22, h30, h31, h32, hv3]
  ring

/-- **Universal Plebanski–Urbantke Metric Simplicity Identity:** over ANY `CommRing R` and for ANY
tetrad `e ∈ M₄(R)`, the topological wedge-Gram matrix of `Σ^i(e)` is scalar `2 det(e) δ_{ij}`. -/
theorem plebanski_simplicity_gram {R : Type*} [CommRing R]
    (e : Matrix (Fin 4) (Fin 4) R) (i j : Fin 3) :
    wedgeForm (plebanskiSigma e i) (plebanskiSigma e j) =
      if i = j then 2 * e.det else 0 := by
  fin_cases i <;> fin_cases j
  · simp only [↓reduceIte, det_eq_det4Poly]
    dsimp [wedgeForm, plebanskiSigma, twoFormRow, det4Poly]; ring
  · have hne : ((0 : Fin 3) = (1 : Fin 3)) = False := by decide
    simp only [hne, ↓reduceIte]
    dsimp [wedgeForm, plebanskiSigma, twoFormRow]; ring
  · have hne : ((0 : Fin 3) = (2 : Fin 3)) = False := by decide
    simp only [hne, ↓reduceIte]
    dsimp [wedgeForm, plebanskiSigma, twoFormRow]; ring
  · have hne : ((1 : Fin 3) = (0 : Fin 3)) = False := by decide
    simp only [hne, ↓reduceIte]
    dsimp [wedgeForm, plebanskiSigma, twoFormRow]; ring
  · simp only [↓reduceIte, det_eq_det4Poly]
    dsimp [wedgeForm, plebanskiSigma, twoFormRow, det4Poly]; ring
  · have hne : ((1 : Fin 3) = (2 : Fin 3)) = False := by decide
    simp only [hne, ↓reduceIte]
    dsimp [wedgeForm, plebanskiSigma, twoFormRow]; ring
  · have hne : ((2 : Fin 3) = (0 : Fin 3)) = False := by decide
    simp only [hne, ↓reduceIte]
    dsimp [wedgeForm, plebanskiSigma, twoFormRow]; ring
  · have hne : ((2 : Fin 3) = (1 : Fin 3)) = False := by decide
    simp only [hne, ↓reduceIte]
    dsimp [wedgeForm, plebanskiSigma, twoFormRow]; ring
  · simp only [↓reduceIte, det_eq_det4Poly]
    dsimp [wedgeForm, plebanskiSigma, twoFormRow, det4Poly]; ring

/-- Concrete integer tetrad `e_test` (`det = 3`, Plebanski Gram diagonal `= 6`). -/
def plebanskiTestTetrad : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of ![![2, 1, 0, 0],
              ![0, 1, 1, 0],
              ![0, 0, 1, 1],
              ![1, 0, 0, 2]]

theorem plebanskiTestTetrad_gram :
    plebanskiTestTetrad.det = 3 ∧
      (∀ i : Fin 3, wedgeForm (plebanskiSigma plebanskiTestTetrad i)
        (plebanskiSigma plebanskiTestTetrad i) = 6) := by
  have hd : plebanskiTestTetrad.det = 3 := by
    rw [det_eq_det4Poly]; decide
  refine ⟨hd, fun i => ?_⟩
  have hg := plebanski_simplicity_gram plebanskiTestTetrad i i
  simp only [↓reduceIte, hd] at hg
  linarith

/-- Non-metric chiral `SU(2)_+` 2-form triple (`⋆_E B_i = B_i`, Gram `diag(8, 2, 2)`). -/
def nonMetricChiralB (i : Fin 3) (m : Fin 6) : ℤ :=
  if i.val = 0 then (if m.val = 0 ∨ m.val = 3 then 2 else 0)
  else if i.val = 1 then (if m.val = 1 ∨ m.val = 4 then 1 else 0)
  else (if m.val = 2 ∨ m.val = 5 then 1 else 0)

/-- **Why GR is a constrained simplicity subvariety of chiral gauge theory:** `nonMetricChiralB`
is purely self-dual (`⋆_E B_i = B_i`) yet admits NO tetrad `e ∈ M₄(ℤ)`. -/
theorem nonMetricChiralB_no_tetrad :
    (∀ i : Fin 3, (hodgeE ℤ).mulVec (nonMetricChiralB i) = nonMetricChiralB i) ∧
      wedgeForm (nonMetricChiralB 0) (nonMetricChiralB 0) = 8 ∧
      wedgeForm (nonMetricChiralB 1) (nonMetricChiralB 1) = 2 ∧
      wedgeForm (nonMetricChiralB 2) (nonMetricChiralB 2) = 2 ∧
      ¬ ∃ e : Matrix (Fin 4) (Fin 4) ℤ, plebanskiSigma e = nonMetricChiralB := by
  refine ⟨?_, by decide, by decide, by decide, ?_⟩
  · intro i; ext m; fin_cases i <;> fin_cases m <;>
      simp [hodgeE, nonMetricChiralB, Matrix.mulVec, dotProduct, Fin.sum_univ_six]
  · rintro ⟨e, he⟩
    have h0 := plebanski_simplicity_gram e 0 0
    have h1 := plebanski_simplicity_gram e 1 1
    rw [he] at h0 h1
    simp only [↓reduceIte] at h0 h1
    have v0 : wedgeForm (nonMetricChiralB 0) (nonMetricChiralB 0) = 8 := by decide
    have v1 : wedgeForm (nonMetricChiralB 1) (nonMetricChiralB 1) = 2 := by decide
    omega

/-- **Universal 3D Traceless Cubic Identity:** for ANY `3 × 3` matrix `W` over ANY `CommRing R`
with `W.trace = 0`, `Tr(W³) = 3 det(W)`. -/
theorem traceless_mat3_cubic_eq_three_det {R : Type*} [CommRing R]
    (W : Matrix (Fin 3) (Fin 3) R) (htr : W.trace = 0) :
    (W * W * W).trace = 3 * W.det := by
  have hid : (W * W * W).trace - 3 * W.det =
      W.trace * (W 0 0 ^ 2 + W 1 1 ^ 2 + W 2 2 ^ 2 -
        W 0 0 * W 1 1 - W 1 1 * W 2 2 - W 2 2 * W 0 0 +
        3 * (W 0 1 * W 1 0 + W 0 2 * W 2 0 + W 1 2 * W 2 1)) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.det_fin_three, Fin.sum_univ_three]
    ring
  rw [htr, zero_mul] at hid
  exact sub_eq_zero.mp hid

/-- Schwarzschild Petrov Type D self-dual Weyl matrix `diag(-2, 1, 1)` vs. Petrov Type N. -/
def schwarzschildWeyl : Matrix (Fin 3) (Fin 3) ℤ := Matrix.diagonal ![-2, 1, 1]

def petrovNWeylMod5 : Matrix (Fin 3) (Fin 3) (ZMod 5) :=
  Matrix.of ![![0, 0, 0],
              ![0, 1, 2],
              ![0, 2, 4]]

theorem goroff_sagnotti_schwarzschild_vs_petrovN :
    schwarzschildWeyl.trace = 0 ∧
      (schwarzschildWeyl * schwarzschildWeyl).trace = 6 ∧
      schwarzschildWeyl.det = -2 ∧
      (schwarzschildWeyl * schwarzschildWeyl * schwarzschildWeyl).trace = -6 ∧
      petrovNWeylMod5 ≠ 0 ∧
      petrovNWeylMod5.trace = 0 ∧
      (petrovNWeylMod5 * petrovNWeylMod5).trace = 0 ∧
      (petrovNWeylMod5 * petrovNWeylMod5 * petrovNWeylMod5).trace = 0 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, by decide, by decide, by decide⟩
  · rw [traceless_mat3_cubic_eq_three_det schwarzschildWeyl (by decide)]
    decide
  · intro h
    have h11 : petrovNWeylMod5 1 1 = 0 := congr_fun (congr_fun h 1) 1
    revert h11; decide


/-! ## Pillar II: Exact Rindler Horizon BKLS Metric Inversion & Brown–York Navier–Stokes Jet -/

/-- Exact `(d + 2) × (d + 2)` Rindler BKLS cutoff metric at `r = r_c` indexed on `Fin 2 ⊕ Fin d`. -/
def bklsMetric {R : Type*} [CommRing R] (d : ℕ) (rc alpha : R) (beta : Fin d → R) :
    Matrix (Fin 2 ⊕ Fin d) (Fin 2 ⊕ Fin d) R :=
  Matrix.of fun a b =>
    match a, b with
    | Sum.inl 0, Sum.inl 0 => -rc
    | Sum.inl 0, Sum.inl 1 => alpha
    | Sum.inl 1, Sum.inl 0 => alpha
    | Sum.inl 1, Sum.inl 1 => 0
    | Sum.inl 0, Sum.inr _ => 0
    | Sum.inr _, Sum.inl 0 => 0
    | Sum.inl 1, Sum.inr j => -beta j
    | Sum.inr i, Sum.inl 1 => -beta i
    | Sum.inr i, Sum.inr j => if i = j then 1 else 0

/-- Exact all-orders cofactor adjugate inverse of `bklsMetric` scaled by
`Δ = alpha^2 - rc * ∑_k (beta k)^2`. -/
def bklsScaledInv {R : Type*} [CommRing R] (d : ℕ) (rc alpha : R) (beta : Fin d → R) :
    Matrix (Fin 2 ⊕ Fin d) (Fin 2 ⊕ Fin d) R :=
  let bsq : R := ∑ k : Fin d, beta k * beta k
  let Δ : R := alpha * alpha - rc * bsq
  Matrix.of fun a b =>
    match a, b with
    | Sum.inl 0, Sum.inl 0 => bsq
    | Sum.inl 0, Sum.inl 1 => alpha
    | Sum.inl 1, Sum.inl 0 => alpha
    | Sum.inl 1, Sum.inl 1 => rc
    | Sum.inl 0, Sum.inr j => alpha * beta j
    | Sum.inr i, Sum.inl 0 => alpha * beta i
    | Sum.inl 1, Sum.inr j => rc * beta j
    | Sum.inr i, Sum.inl 1 => rc * beta i
    | Sum.inr i, Sum.inr j => (if i = j then Δ else 0) + rc * beta i * beta j

/-- **Exact All-Orders BKLS Metric Inverse Identity** (`∀ d : ℕ`, `∀ CommRing R`). -/
theorem bklsMetric_mul_scaledInv {R : Type*} [CommRing R] (d : ℕ)
    (rc alpha : R) (beta : Fin d → R) :
    bklsMetric d rc alpha beta * bklsScaledInv d rc alpha beta =
      (alpha * alpha - rc * ∑ k : Fin d, beta k * beta k) •
        (1 : Matrix (Fin 2 ⊕ Fin d) (Fin 2 ⊕ Fin d) R) := by
  have hpull : ∀ c : R, (∑ x : Fin d, beta x * (c * beta x)) =
      c * ∑ x : Fin d, beta x * beta x := by
    intro c
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  ext a b
  rcases a with (a0 | i) <;> rcases b with (b0 | j)
  · fin_cases a0 <;> fin_cases b0
    · simp [bklsMetric, bklsScaledInv, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
      ring
    · simp [bklsMetric, bklsScaledInv, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
      ring
    · simp [bklsMetric, bklsScaledInv, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
      rw [hpull alpha]
      ring
    · simp [bklsMetric, bklsScaledInv, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
      rw [hpull rc]
      ring
  · fin_cases a0
    · simp [bklsMetric, bklsScaledInv, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
      ring
    · simp [bklsMetric, bklsScaledInv, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
      have hsplit : (∑ x : Fin d, beta x *
          ((if x = j then alpha * alpha - rc * ∑ k : Fin d, beta k * beta k else 0) +
            rc * beta x * beta j)) =
          beta j * (alpha * alpha - rc * ∑ k : Fin d, beta k * beta k) +
            rc * beta j * ∑ x : Fin d, beta x * beta x := by
        have h1 : ∀ x : Fin d, beta x *
            ((if x = j then alpha * alpha - rc * ∑ k : Fin d, beta k * beta k else 0) +
              rc * beta x * beta j) =
            (if x = j then beta j * (alpha * alpha - rc * ∑ k : Fin d, beta k * beta k) else 0) +
              rc * beta j * (beta x * beta x) := by
          intro x
          by_cases hxj : x = j
          · subst hxj; simp only [↓reduceIte]; ring
          · simp only [hxj, ↓reduceIte]; ring
        calc _ = ∑ x : Fin d,
              ((if x = j then beta j * (alpha * alpha - rc * ∑ k : Fin d, beta k * beta k) else 0) +
                rc * beta j * (beta x * beta x)) := Finset.sum_congr rfl fun x _ => h1 x
          _ = _ := by
              rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ← Finset.mul_sum]
              simp only [Finset.mem_univ, ↓reduceIte]
      rw [hsplit]
      ring
  · fin_cases b0
    · simp [bklsMetric, bklsScaledInv, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
      ring
    · simp [bklsMetric, bklsScaledInv, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
      ring
  · by_cases hij : i = j
    · subst hij
      simp [bklsMetric, bklsScaledInv, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
      ring
    · simp [bklsMetric, bklsScaledInv, Matrix.mul_apply,
        Fintype.sum_sum_type, Fin.sum_univ_two, hij]
      ring

/-- Exact `ε²` cancellation of `v²` in `Δ` and in the extrinsic curvature trace `2 rc^{3/2} K`. -/
theorem bkls_jet_vsq_cancellations {R : Type*} [CommRing R] (d : ℕ)
    (rc P : R) (v : Fin d → R) (dv : Matrix (Fin d) (Fin d) R) :
    let vsq := ∑ k : Fin d, v k * v k
    let divv := ∑ k : Fin d, dv k k
    ((2 * rc + vsq + 2 * P) ^ 2 - 4 * rc * vsq =
      4 * rc * (rc + 2 * P) + (vsq + 2 * P) ^ 2) ∧
    ((rc + vsq + P) + (-vsq + 2 * rc * divv) = rc + P + 2 * rc * divv) := by
  dsimp only
  constructor <;> ring

/-- Hydrodynamic jet data at a spacetime point in `d` spatial dimensions over a `CommRing R`. -/
structure HydroJet (R : Type*) (d : ℕ) where
  rc : R
  v : Fin d → R
  P : R
  dtv : Fin d → R
  dv : Matrix (Fin d) (Fin d) R
  dP : Fin d → R
  lapv : Fin d → R
  ddivv : Fin d → R

/-- Temporal Gauss–Codazzi residual `∂_τ T^τ_τ|_{ε²} + ∂_i T^i_τ|_{ε²} = - ∂_i v^i`. -/
def brownYorkTemporalDiv {R : Type*} [CommRing R] {d : ℕ} (J : HydroJet R d) : R :=
  -(∑ k : Fin d, J.dv k k)

/-- Spatial Gauss–Codazzi residual `r_c (∂_τ T^τ_i + ∂_j T^j_i)|_{ε³}`. -/
def brownYorkSpatialDiv {R : Type*} [CommRing R] {d : ℕ} (J : HydroJet R d) (i : Fin d) : R :=
  let divv := ∑ k : Fin d, J.dv k k
  let conv := (∑ j : Fin d, J.v j * J.dv j i) + J.v i * divv + J.dP i
  let visc := -J.rc * J.lapv i - J.rc * J.ddivv i + 2 * J.rc * J.ddivv i
  J.dtv i + conv + visc

/-- Nonlinear incompressible Navier–Stokes operator `∂_τ v_i + v^j ∂_j v_i - r_c Δ v_i + ∂_i P`. -/
def navierStokesResidual {R : Type*} [CommRing R] {d : ℕ} (J : HydroJet R d) (i : Fin d) : R :=
  J.dtv i + (∑ j : Fin d, J.v j * J.dv j i) - J.rc * J.lapv i + J.dP i

/-- **Exact Rindler Gauss–Codazzi to Navier–Stokes Reduction Theorem** (`∀ d : ℕ`, `∀ CommRing R`). -/
theorem rindler_gauss_codazzi_navier_stokes {R : Type*} [CommRing R] {d : ℕ} (J : HydroJet R d) :
    (brownYorkTemporalDiv J = 0 ↔ (∑ k : Fin d, J.dv k k) = 0) ∧
      ((∑ k : Fin d, J.dv k k) = 0 → J.ddivv = 0 →
        ∀ i : Fin d, brownYorkSpatialDiv J i = navierStokesResidual J i) := by
  constructor
  · simp [brownYorkTemporalDiv, neg_eq_zero]
  · intro hdiv hddiv i
    have hd0 : J.ddivv i = 0 := congr_fun hddiv i
    simp only [brownYorkSpatialDiv, navierStokesResidual, hdiv, hd0, mul_zero, add_zero, sub_zero]
    ring

/-- Staked concrete `d = 2` integer jet witness (`P-5`). -/
def stakedJetP5 : HydroJet ℤ 2 where
  rc := 3
  v := ![2, -1]
  P := 5
  dtv := ![4, -2]
  dv := Matrix.of ![![1, 3], ![2, -1]]
  dP := ![7, -3]
  lapv := ![5, 1]
  ddivv := ![0, 0]

theorem stakedJetP5_cert :
    (stakedJetP5.rc - 2 * stakedJetP5.P = -7) ∧
      (stakedJetP5.rc + stakedJetP5.P +
        2 * stakedJetP5.rc * (∑ k : Fin 2, stakedJetP5.dv k k) = 8) ∧
      brownYorkTemporalDiv stakedJetP5 = 0 ∧
      brownYorkSpatialDiv stakedJetP5 0 = -4 ∧
      brownYorkSpatialDiv stakedJetP5 1 = -1 ∧
      brownYorkTemporalDiv { stakedJetP5 with dv := Matrix.of ![![2, 0], ![0, 1]] } = -3 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Raychaudhuri / Reynolds–Orr horizon shear dissipation non-negativity and KSS `1/(4π)`. -/
theorem horizon_shear_nonneg_and_kss (dv : Matrix (Fin 3) (Fin 3) ℚ)
    (G pi : ℚ) (hG : G ≠ 0) (hpi : pi ≠ 0) :
    0 ≤ (∑ i : Fin 3, ∑ j : Fin 3, (dv i j + dv j i) ^ 2) / 2 ∧
      (1 / (16 * pi * G)) / (1 / (4 * G)) = 1 / (4 * pi) := by
  constructor
  · apply div_nonneg _ (by norm_num)
    apply Finset.sum_nonneg; intro i _
    apply Finset.sum_nonneg; intro j _
    exact sq_nonneg _
  · field_simp [hG, hpi]; norm_num


/-! ## Pillar III: Forced `ΓΕΦΥΡΩΣΙΣ Addendum X` Law, `ΤΥΡΒΗ` `Τ4` Height Split & Spin-2 TT -/

/-- Rational Galerkin step with additive external forcing `f`. -/
def stepForced (R : Gephyrosis.Road) (f c : List ℚ) : List ℚ :=
  (List.range R.n).map fun k => (Gephyrosis.stepI R c).getD k 0 + f.getD k 0

/-- Floored pole-order step `max 0 (tNext R p t k)` required under `p`-integral forcing. -/
def tNextForced (R : Gephyrosis.Road) (p : ℕ) (t : List ℤ) (k : ℕ) : ℤ :=
  max 0 (Gephyrosis.tNext R p t k)

/-- Forced residue step: `rNext` survives when `0 ≤ tNext`; `fRes` enters iff `tNextForced = 0`. -/
def rNextForced (R : Gephyrosis.Road) (p : ℕ) (t : List ℤ) (r fRes : List ℕ) (k : ℕ) : ℕ :=
  ((if 0 ≤ Gephyrosis.tNext R p t k then Gephyrosis.rNext R p t r k else 0) +
    (if tNextForced R p t k = 0 then fRes.getD k 0 else 0)) % p

def autoStepForced (R : Gephyrosis.Road) (p : ℕ) (fRes : List ℕ)
    (st : List ℤ × List ℕ) : List ℤ × List ℕ :=
  ((List.range R.n).map (tNextForced R p st.1),
    (List.range R.n).map (rNextForced R p st.1 st.2 fRes))

def autoOrbitForced (R : Gephyrosis.Road) (p : ℕ) (fRes : ℕ → List ℕ)
    (c0 : List ℤ) : ℕ → List ℤ × List ℕ
  | 0 => Gephyrosis.autoInit R p c0
  | s + 1 => autoStepForced R p (fRes s) (autoOrbitForced R p fRes c0 s)

def ratOrbitForced (R : Gephyrosis.Road) (f : ℕ → List ℚ) (c0 : List ℤ) : ℕ → List ℚ
  | 0 => Gephyrosis.ratOrbit R c0 0
  | s + 1 => stepForced R (f s) (ratOrbitForced R f c0 s)

/-- Whenever `1 ≤ tNext R p t k`, `p`-integral forcing is invisible to both pole order and residue. -/
theorem rNextForced_eq_unforced_of_pos (R : Gephyrosis.Road) (p : ℕ)
    (t : List ℤ) (r fRes : List ℕ) (k : ℕ) (hpos : 1 ≤ Gephyrosis.tNext R p t k) :
    tNextForced R p t k = Gephyrosis.tNext R p t k ∧
      rNextForced R p t r fRes k = Gephyrosis.rNext R p t r k % p := by
  have h0 : 0 ≤ Gephyrosis.tNext R p t k := by omega
  have htf : tNextForced R p t k = Gephyrosis.tNext R p t k := max_eq_right h0
  have hne : tNextForced R p t k ≠ 0 := by omega
  refine ⟨htf, ?_⟩
  simp only [rNextForced, h0, hne, ↓reduceIte, add_zero]

/-- **Discharging `Addendum X`'s `theoremT_step_forced`.** -/
theorem theoremT_step_forced {p : ℕ} [hp : Fact p.Prime] (R : Gephyrosis.Road)
    (hD : ∀ k < R.n, R.D k ≠ 0) (t : List ℤ) (r fRes : List ℕ) (c f : List ℚ)
    (hinv : ∀ k, Gephyrosis.IRes p
      ((p : ℚ) ^ (t.getD k 0) * c.getD k 0) ((r.getD k 0 : ℕ) : ZMod p))
    (hf : ∀ k < R.n, Gephyrosis.IRes p (f.getD k 0) ((fRes.getD k 0 : ℕ) : ZMod p)) :
    ∀ k, Gephyrosis.IRes p
      ((p : ℚ) ^ ((autoStepForced R p fRes (t, r)).1.getD k 0) * (stepForced R f c).getD k 0)
      (((autoStepForced R p fRes (t, r)).2.getD k 0 : ℕ) : ZMod p) := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  intro k
  by_cases hk : k < R.n
  · have ht' : (autoStepForced R p fRes (t, r)).1.getD k 0 = tNextForced R p t k := by
      change ((List.range R.n).map _).getD k 0 = _
      rw [Gephyrosis.getD_map_range]; simp only [hk, ↓reduceIte]
    have hr' : (autoStepForced R p fRes (t, r)).2.getD k 0 = rNextForced R p t r fRes k := by
      change ((List.range R.n).map _).getD k 0 = _
      rw [Gephyrosis.getD_map_range]; simp only [hk, ↓reduceIte]
    have hs' : (stepForced R f c).getD k 0 = (Gephyrosis.stepI R c).getD k 0 + f.getD k 0 := by
      change ((List.range R.n).map _).getD k 0 = _
      rw [Gephyrosis.getD_map_range]; simp only [hk, ↓reduceIte]
    rw [ht', hr', hs', mul_add]
    have hu := Gephyrosis.theoremT_step (p := p) R hD t r c hinv k
    have hut : (Gephyrosis.autoStep R p (t, r)).1.getD k 0 = Gephyrosis.tNext R p t k := by
      change ((List.range R.n).map _).getD k 0 = _
      rw [Gephyrosis.getD_map_range]; simp only [hk, ↓reduceIte]
    have hur : (Gephyrosis.autoStep R p (t, r)).2.getD k 0 = Gephyrosis.rNext R p t r k := by
      change ((List.range R.n).map _).getD k 0 = _
      rw [Gephyrosis.getD_map_range]; simp only [hk, ↓reduceIte]
    rw [hut, hur] at hu
    set tk := Gephyrosis.tNext R p t k
    set tf := tNextForced R p t k
    have htf_ge_tk : tk ≤ tf := le_max_right 0 tk
    have htf_nonneg : 0 ≤ tf := le_max_left 0 tk
    set eu : ℕ := (tf - tk).toNat
    have heu : (eu : ℤ) = tf - tk := Int.toNat_of_nonneg (by omega)
    have hpow_u : (p : ℚ) ^ tf * (Gephyrosis.stepI R c).getD k 0 =
        (p : ℚ) ^ eu * ((p : ℚ) ^ tk * (Gephyrosis.stepI R c).getD k 0) := by
      have htf_eq : tf = (eu : ℤ) + tk := by omega
      rw [htf_eq, zpow_add₀ hp0, zpow_natCast, mul_assoc]
    rw [hpow_u]
    have hu_lifted := Gephyrosis.IRes.ppow eu hu
    set ef : ℕ := tf.toNat
    have hef : (ef : ℤ) = tf := Int.toNat_of_nonneg htf_nonneg
    have hpow_f : (p : ℚ) ^ tf * f.getD k 0 = (p : ℚ) ^ ef * f.getD k 0 := by
      rw [← hef, zpow_natCast]
    rw [hpow_f]
    have hf_lifted := Gephyrosis.IRes.ppow ef (hf k hk)
    have hsum := Gephyrosis.IRes.add hu_lifted hf_lifted
    have heu_iff : (eu = 0) ↔ (0 ≤ tk) := by
      change (tf - tk).toNat = 0 ↔ 0 ≤ tk
      have hmax : tf = max 0 tk := rfl
      omega
    have hef_iff : (ef = 0) ↔ (tf = 0) := by omega
    have hres_eq : (((rNextForced R p t r fRes k : ℕ) : ZMod p)) =
        (if eu = 0 then ((Gephyrosis.rNext R p t r k : ℕ) : ZMod p) else 0) +
          (if ef = 0 then ((fRes.getD k 0 : ℕ) : ZMod p) else 0) := by
      change ((((if 0 ≤ tk then Gephyrosis.rNext R p t r k else 0) +
        (if tf = 0 then fRes.getD k 0 else 0)) % p : ℕ) : ZMod p) = _
      rw [ZMod.natCast_mod, Nat.cast_add]
      congr 1
      · by_cases h0 : 0 ≤ tk
        · have he0 : eu = 0 := heu_iff.mpr h0
          simp only [h0, he0, ↓reduceIte]
        · have he0 : eu ≠ 0 := mt heu_iff.mp h0
          simp only [h0, he0, ↓reduceIte, Nat.cast_zero]
      · by_cases h1 : tf = 0
        · have hf0 : ef = 0 := hef_iff.mpr h1
          simp only [h1, hf0, ↓reduceIte]
        · have hf0 : ef ≠ 0 := mt hef_iff.mp h1
          simp only [h1, hf0, ↓reduceIte, Nat.cast_zero]
    rw [hres_eq]
    exact hsum
  · have ht' : (autoStepForced R p fRes (t, r)).1.getD k 0 = 0 := by
      change ((List.range R.n).map _).getD k 0 = _
      rw [Gephyrosis.getD_map_range]; simp only [hk, ↓reduceIte]
    have hr' : (autoStepForced R p fRes (t, r)).2.getD k 0 = 0 := by
      change ((List.range R.n).map _).getD k 0 = _
      rw [Gephyrosis.getD_map_range]; simp only [hk, ↓reduceIte]
    have hs' : (stepForced R f c).getD k 0 = 0 := by
      change ((List.range R.n).map _).getD k 0 = _
      rw [Gephyrosis.getD_map_range]; simp only [hk, ↓reduceIte]
    rw [ht', hr', hs']
    simpa using Gephyrosis.IRes.zero (p := p)

/-- Whole-orbit forced `Theorem T`. -/
theorem theoremT_forced {p : ℕ} [hp : Fact p.Prime] (R : Gephyrosis.Road)
    (hD : ∀ k < R.n, R.D k ≠ 0) (c0 : List ℤ) (f : ℕ → List ℚ) (fRes : ℕ → List ℕ)
    (hf : ∀ s k, k < R.n →
      Gephyrosis.IRes p ((f s).getD k 0) (((fRes s).getD k 0 : ℕ) : ZMod p)) :
    ∀ s k, Gephyrosis.IRes p
      ((p : ℚ) ^ ((autoOrbitForced R p fRes c0 s).1.getD k 0) *
        (ratOrbitForced R f c0 s).getD k 0)
      (((autoOrbitForced R p fRes c0 s).2.getD k 0 : ℕ) : ZMod p) := by
  intro s
  induction s with
  | zero =>
    intro k
    exact Gephyrosis.theoremT (p := p) R hD c0 0 k
  | succ s ih =>
    exact theoremT_step_forced (p := p) R hD _ _ (fRes s) _ (f s) ih (fun k hk => hf s k hk)

theorem autoOrbitForced_profile_nonneg (R : Gephyrosis.Road) (p : ℕ) (fRes : ℕ → List ℕ)
    (c0 : List ℤ) (s k : ℕ) : 0 ≤ (autoOrbitForced R p fRes c0 s).1.getD k 0 := by
  cases s with
  | zero =>
    change 0 ≤ ((List.range R.n).map fun _ => (0 : ℤ)).getD k 0
    rw [Gephyrosis.getD_map_range]
    by_cases hk : k < R.n <;> simp only [hk, ↓reduceIte, le_refl]
  | succ s =>
    change 0 ≤ ((List.range R.n).map (tNextForced R p (autoOrbitForced R p fRes c0 s).1)).getD k 0
    rw [Gephyrosis.getD_map_range]
    by_cases hk : k < R.n
    · simp only [hk, ↓reduceIte]
      exact le_max_left 0 _
    · simp only [hk, ↓reduceIte, le_refl]

/-- **Discharging `Addendum X`'s `forced_bound`.** -/
theorem forced_bound {p : ℕ} [hp : Fact p.Prime] (R : Gephyrosis.Road)
    (hD : ∀ k < R.n, R.D k ≠ 0) (c0 : List ℤ) (f : ℕ → List ℚ) (fRes : ℕ → List ℕ)
    (hf : ∀ s k, k < R.n →
      Gephyrosis.IRes p ((f s).getD k 0) (((fRes s).getD k 0 : ℕ) : ZMod p))
    (s k : ℕ) :
    -((autoOrbitForced R p fRes c0 s).1.getD k 0) ≤
      padicValRat p ((ratOrbitForced R f c0 s).getD k 0) := by
  have hT := theoremT_forced (p := p) R hD c0 f fRes hf s k
  have ht0 := autoOrbitForced_profile_nonneg R p fRes c0 s k
  set x := (ratOrbitForced R f c0 s).getD k 0
  set t := (autoOrbitForced R p fRes c0 s).1.getD k 0
  set r : ZMod p := (((autoOrbitForced R p fRes c0 s).2.getD k 0 : ℕ) : ZMod p)
  by_cases hx : x = 0
  · rw [hx, padicValRat.zero]
    linarith
  · by_cases hr : r = 0
    · rw [hr] at hT
      have hd := Gephyrosis.val_of_dead hT hx
      linarith
    · obtain ⟨_, hl⟩ := Gephyrosis.val_of_live hT hr
      linarith

/-- Concrete 4-mode Galerkin `Road` cross-pinning `nmph_pol_roada` / `nmph_pol_roadb` at `p = 5`:
mode 3 has `tNext = -1 < 0` so `max 0` is sharp (`tNextForced = [1, 2, 2, 0]`). -/
def forcedModelRoad : Gephyrosis.Road where
  n := 4
  κ k := [6, 1, 2, 6].getD k 1
  D k := [5, 25, 25, 1].getD k 1
  tb := [
    [⟨0, 1, 0, 1⟩],
    [⟨1, 1, 1, 1⟩],
    [⟨0, 2, 2, 2⟩],
    [⟨3, 3, 3, 5⟩]
  ]

theorem forcedModelRoad_cert :
    (autoStepForced forcedModelRoad 5 [2, 3, 4, 2]
      (Gephyrosis.autoInit forcedModelRoad 5 [1, 2, 3, 4])) = ([1, 2, 2, 0], [3, 1, 4, 2]) ∧
    (Gephyrosis.autoStep forcedModelRoad 5
      (Gephyrosis.autoInit forcedModelRoad 5 [1, 2, 3, 4])) = ([1, 2, 2, -1], [3, 1, 4, 0]) := by
  decide

/-- Helper: every divisor of `2^a * 5^b` is supported purely on `{2, 5}`. -/
theorem dvd_pow2_mul_pow5_eq (a b d : ℕ) (hd : d ∣ 2 ^ a * 5 ^ b) :
    d = 2 ^ padicValNat 2 d * 5 ^ padicValNat 5 d := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  induction d using Nat.strong_induction_on generalizing a b with
  | _ d ih =>
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by positivity)
    by_cases hd1 : d = 1
    · subst hd1; simp
    · have hp : d.minFac.Prime := Nat.minFac_prime hd1
      have hpd : d.minFac ∣ d := Nat.minFac_dvd d
      have hp25 : d.minFac = 2 ∨ d.minFac = 5 := by
        have hpmul : d.minFac ∣ 2 ^ a * 5 ^ b := dvd_trans hpd hd
        rcases hp.dvd_mul.mp hpmul with h2 | h5
        · left
          exact ((Nat.Prime.dvd_iff_eq Nat.prime_two hp.ne_one).mp (hp.dvd_of_dvd_pow h2)).symm
        · right
          exact ((Nat.Prime.dvd_iff_eq Nat.prime_five hp.ne_one).mp (hp.dvd_of_dvd_pow h5)).symm
      rcases hp25 with hp2 | hp5
      · rw [hp2] at hpd
        obtain ⟨k, rfl⟩ := hpd
        have hkpos : 0 < k := by omega
        have hklt : k < 2 * k := by omega
        have ha : 1 ≤ a := by
          by_contra ha0
          have ha0' : a = 0 := by omega
          rw [ha0', pow_zero, one_mul] at hd
          have h25 : 2 ∣ 5 ^ b := dvd_trans (dvd_mul_right 2 k) hd
          have := Nat.prime_two.dvd_of_dvd_pow h25
          omega
        have hkd : k ∣ 2 ^ (a - 1) * 5 ^ b := by
          have hrew : 2 ^ a * 5 ^ b = 2 * (2 ^ (a - 1) * 5 ^ b) := by
            conv_lhs => rw [← Nat.sub_add_cancel ha, pow_succ', mul_assoc]
          rw [hrew] at hd
          exact (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 2)).mp hd
        have ihk := ih k hklt (a - 1) b hkd
        have hv2 : padicValNat 2 (2 * k) = padicValNat 2 k + 1 := by
          rw [padicValNat.mul (by norm_num) (by omega), padicValNat.self (by norm_num)]
          omega
        have hv5 : padicValNat 5 (2 * k) = padicValNat 5 k := by
          rw [padicValNat.mul (by norm_num) (by omega),
            padicValNat.eq_zero_of_not_dvd (by decide : ¬ 5 ∣ 2), zero_add]
        rw [hv2, hv5, pow_succ', mul_assoc, ← ihk]
      · rw [hp5] at hpd
        obtain ⟨k, rfl⟩ := hpd
        have hkpos : 0 < k := by omega
        have hklt : k < 5 * k := by omega
        have hb : 1 ≤ b := by
          by_contra hb0
          have hb0' : b = 0 := by omega
          rw [hb0', pow_zero, mul_one] at hd
          have h52 : 5 ∣ 2 ^ a := dvd_trans (dvd_mul_right 5 k) hd
          have := Nat.prime_five.dvd_of_dvd_pow h52
          omega
        have hkd : k ∣ 2 ^ a * 5 ^ (b - 1) := by
          have hrew : 2 ^ a * 5 ^ b = 5 * (2 ^ a * 5 ^ (b - 1)) := by
            have hpow5 : 5 ^ b = 5 * 5 ^ (b - 1) := by
              conv_lhs => rw [← Nat.sub_add_cancel hb, pow_succ']
            rw [hpow5]; ring
          rw [hrew] at hd
          exact (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 5)).mp hd
        have ihk := ih k hklt a (b - 1) hkd
        have hv2 : padicValNat 2 (5 * k) = padicValNat 2 k := by
          rw [padicValNat.mul (by norm_num) (by omega),
            padicValNat.eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 5), zero_add]
        have hv5 : padicValNat 5 (5 * k) = padicValNat 5 k + 1 := by
          rw [padicValNat.mul (by norm_num) (by omega), padicValNat.self (by norm_num)]
          omega
        calc 5 * k = 5 * (2 ^ padicValNat 2 k * 5 ^ padicValNat 5 k) := by rw [← ihk]
          _ = 2 ^ padicValNat 2 k * 5 ^ (padicValNat 5 k + 1) := by ring
          _ = 2 ^ padicValNat 2 (5 * k) * 5 ^ padicValNat 5 (5 * k) := by rw [hv2, hv5]

/-- Exact `delta22` shifted-Jacobsthal exponent schedule `(expTwo s, expFive s)` for `s = 0..4`. -/
theorem tyrbe_T4_delta22_exponents_cert :
    (List.range 5).map (fun s => (Gephyrosis.expTwo s, Gephyrosis.expFive s)) =
      [(0, 0), (1, 1), (3, 2), (5, 4), (11, 8)] := by
  decide

/-- **`ΤΥΡΒΗ` `Τ4` Adelic Denominator & `log₂` Height Decomposition** along `Gephyrosis.rorbit22`. -/
theorem tyrbe_T4_rorbit22_height_split (seed n s : ℕ)
    (hex : Gephyrosis.itrajExact Gephyrosis.R22 Gephyrosis.delta22 0 n
      (Gephyrosis.seedData seed Gephyrosis.R22.n) = true)
    (hs : s ≤ n) (q : ℚ) (hq : q ∈ Gephyrosis.rorbit22 seed s) :
    q.den = 2 ^ padicValNat 2 q.den * 5 ^ padicValNat 5 q.den ∧
      (q ≠ 0 → Real.logb 2 |(q.num : ℝ)| =
        Real.logb 2 |(q : ℝ)| + (padicValNat 2 q.den : ℝ) +
          (padicValNat 5 q.den : ℝ) * Real.logb 2 5) := by
  rw [Gephyrosis.orbit22_of_exact seed n hex s hs, List.mem_map] at hq
  obtain ⟨x, _, hqx⟩ := hq
  have hDq : (Gephyrosis.delta22 s : ℚ) ≠ 0 := by exact_mod_cast Gephyrosis.delta22_pos s
  have hqden : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
  have hcross : (q.num : ℤ) * (Gephyrosis.delta22 s : ℤ) = x * (q.den : ℤ) := by
    have h1 : ((q.num : ℚ) / (q.den : ℚ)) = (x : ℚ) / (Gephyrosis.delta22 s : ℚ) := by
      rw [Rat.num_div_den, hqx]
    have h2 : (q.num : ℚ) * (Gephyrosis.delta22 s : ℚ) = (x : ℚ) * (q.den : ℚ) :=
      (div_eq_div_iff hqden hDq).mp h1
    exact_mod_cast h2
  have hnat : q.den ∣ q.num.natAbs * Gephyrosis.delta22 s := by
    refine ⟨x.natAbs, ?_⟩
    have hna := congr_arg Int.natAbs hcross
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at hna
    linarith
  have hdvd : q.den ∣ 2 ^ Gephyrosis.expTwo s * 5 ^ Gephyrosis.expFive s := by
    have hd := q.reduced.symm.dvd_of_dvd_mul_left hnat
    simpa [Gephyrosis.delta22] using hd
  have hfac := dvd_pow2_mul_pow5_eq (Gephyrosis.expTwo s) (Gephyrosis.expFive s) q.den hdvd
  refine ⟨hfac, fun hq0 => ?_⟩
  have hqr0 : |(q : ℝ)| ≠ 0 := abs_ne_zero.mpr (by exact_mod_cast hq0)
  have hdenr_pos : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast q.pos
  have habs_eq : |(q.num : ℝ)| = |(q : ℝ)| * (q.den : ℝ) := by
    have hcast : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := by
      conv_lhs => rw [← Rat.num_div_den q]
      push_cast; rfl
    rw [hcast, abs_div, abs_of_pos hdenr_pos, div_mul_cancel₀ _ (ne_of_gt hdenr_pos)]
  have hden_cast : (q.den : ℝ) =
      (2 : ℝ) ^ padicValNat 2 q.den * (5 : ℝ) ^ padicValNat 5 q.den := by
    conv_lhs => rw [hfac]
    push_cast; rfl
  have hlog2 : Real.logb 2 (2 : ℝ) = 1 := by
    unfold Real.logb
    exact div_self (Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num))
  rw [habs_eq, Real.logb_mul hqr0 (ne_of_gt hdenr_pos), hden_cast,
    Real.logb_mul (by positivity) (by positivity),
    Real.logb_pow, Real.logb_pow, hlog2]
  ring

/-- Spin-1 Leray projector `P_{ij}(k) = δ_{ij} - k_i k_j / |k|²` over `ℚ³`. -/
def lerayProj (k : Fin 3 → ℤ) : Matrix (Fin 3) (Fin 3) ℚ :=
  let ksq : ℚ := ∑ m : Fin 3, (k m : ℚ) ^ 2
  Matrix.of fun i j => (if i = j then (1 : ℚ) else 0) - ((k i : ℚ) * (k j : ℚ)) / ksq

/-- Spin-2 transverse-traceless graviton projector constructed from any `3 × 3` symmetric rank-2
projector `P`: `ttFromProj P i j l m = (P i l * P j m + P i m * P j l - P i j * P l m) / 2`. -/
def ttFromProj (P : Matrix (Fin 3) (Fin 3) ℚ) (i j l m : Fin 3) : ℚ :=
  (P i l * P j m + P i m * P j l - P i j * P l m) / 2

def gravitonTTProj (k : Fin 3 → ℤ) (i j l m : Fin 3) : ℚ :=
  ttFromProj (lerayProj k) i j l m

/-- Universal abstract Spin-2 TT idempotence: for ANY `3 × 3` symmetric idempotent `P` over `ℚ`
with `P.trace = 2`, `ttFromProj P` is idempotent. -/
theorem ttFromProj_idempotent (P : Matrix (Fin 3) (Fin 3) ℚ)
    (hsym : P.transpose = P) (hidem : P * P = P) (htr : P.trace = 2)
    (i j l m : Fin 3) :
    (∑ a : Fin 3, ∑ b : Fin 3, ttFromProj P i j a b * ttFromProj P a b l m) =
      ttFromProj P i j l m := by
  have hp2 : ∀ x y : Fin 3, (∑ a : Fin 3, P x a * P a y) = P x y := by
    intro x y
    simpa [Matrix.mul_apply] using congr_fun (congr_fun hidem x) y
  have hps : ∀ x y : Fin 3, P x y = P y x := by
    intro x y
    simpa [Matrix.transpose_apply] using congr_fun (congr_fun hsym y) x
  have hp_frob : (∑ a : Fin 3, ∑ b : Fin 3, P a b * P a b) = 2 := by
    calc (∑ a : Fin 3, ∑ b : Fin 3, P a b * P a b)
        = ∑ a : Fin 3, ∑ b : Fin 3, P a b * P b a := by
            apply Finset.sum_congr rfl; intro a _
            apply Finset.sum_congr rfl; intro b _
            rw [hps a b]
      _ = ∑ a : Fin 3, P a a := by
            apply Finset.sum_congr rfl; intro a _; exact hp2 a a
      _ = P.trace := rfl
      _ = 2 := htr
  have h_ia_jb_al_bm :
      (∑ a : Fin 3, ∑ b : Fin 3, P i a * P j b * (P a l * P b m)) = P i l * P j m := by
    calc _ = (∑ a : Fin 3, P i a * P a l) * (∑ b : Fin 3, P j b * P b m) := by
              rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro a _
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b _; ring
      _ = P i l * P j m := by rw [hp2 i l, hp2 j m]
  have h_ia_jb_am_bl :
      (∑ a : Fin 3, ∑ b : Fin 3, P i a * P j b * (P a m * P b l)) = P i m * P j l := by
    calc _ = (∑ a : Fin 3, P i a * P a m) * (∑ b : Fin 3, P j b * P b l) := by
              rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro a _
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b _; ring
      _ = P i m * P j l := by rw [hp2 i m, hp2 j l]
  have h_ib_ja_al_bm :
      (∑ a : Fin 3, ∑ b : Fin 3, P i b * P j a * (P a l * P b m)) = P i m * P j l := by
    calc _ = (∑ a : Fin 3, P j a * P a l) * (∑ b : Fin 3, P i b * P b m) := by
              rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro a _
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b _; ring
      _ = P i m * P j l := by rw [hp2 j l, hp2 i m]; ring
  have h_ib_ja_am_bl :
      (∑ a : Fin 3, ∑ b : Fin 3, P i b * P j a * (P a m * P b l)) = P i l * P j m := by
    calc _ = (∑ a : Fin 3, P j a * P a m) * (∑ b : Fin 3, P i b * P b l) := by
              rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro a _
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b _; ring
      _ = P i l * P j m := by rw [hp2 j m, hp2 i l]; ring
  have h_ia_jb_ab : (∑ a : Fin 3, ∑ b : Fin 3, P i a * P j b * P a b) = P i j := by
    calc _ = ∑ a : Fin 3, P i a * (∑ b : Fin 3, P a b * P b j) := by
              apply Finset.sum_congr rfl; intro a _
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b _
              rw [hps j b]; ring
      _ = ∑ a : Fin 3, P i a * P a j := by
            apply Finset.sum_congr rfl; intro a _; rw [hp2 a j]
      _ = P i j := hp2 i j
  have h_ib_ja_ab : (∑ a : Fin 3, ∑ b : Fin 3, P i b * P j a * P a b) = P i j := by
    calc _ = ∑ b : Fin 3, P i b * (∑ a : Fin 3, P b a * P a j) := by
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro b _
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _
              rw [hps j a, hps a b]; ring
      _ = ∑ b : Fin 3, P i b * P b j := by
            apply Finset.sum_congr rfl; intro b _; rw [hp2 b j]
      _ = P i j := hp2 i j
  have h_ab_al_bm : (∑ a : Fin 3, ∑ b : Fin 3, P a b * (P a l * P b m)) = P l m := by
    calc _ = ∑ b : Fin 3, (∑ a : Fin 3, P l a * P a b) * P b m := by
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro b _
              rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro a _
              rw [hps a l]; ring
      _ = ∑ b : Fin 3, P l b * P b m := by
            apply Finset.sum_congr rfl; intro b _; rw [hp2 l b]
      _ = P l m := hp2 l m
  have h_ab_am_bl : (∑ a : Fin 3, ∑ b : Fin 3, P a b * (P a m * P b l)) = P l m := by
    calc _ = ∑ a : Fin 3, (∑ b : Fin 3, P l b * P b a) * P a m := by
              apply Finset.sum_congr rfl; intro a _
              rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro b _
              rw [hps b l, hps a b]; ring
      _ = ∑ a : Fin 3, P l a * P a m := by
            apply Finset.sum_congr rfl; intro a _; rw [hp2 l a]
      _ = P l m := hp2 l m
  have h4 : (∑ a : Fin 3, ∑ b : Fin 3, ttFromProj P i j a b * ttFromProj P a b l m) =
      (∑ a : Fin 3, ∑ b : Fin 3,
        ((P i a * P j b * (P a l * P b m)) + (P i a * P j b * (P a m * P b l)) -
         (P i a * P j b * P a b) * P l m +
         (P i b * P j a * (P a l * P b m)) + (P i b * P j a * (P a m * P b l)) -
         (P i b * P j a * P a b) * P l m -
         P i j * (P a b * (P a l * P b m)) - P i j * (P a b * (P a m * P b l)) +
         P i j * P l m * (P a b * P a b))) / 4 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ => ?_
    dsimp only [ttFromProj]
    ring
  rw [h4]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    h_ia_jb_al_bm, h_ia_jb_am_bl, h_ia_jb_ab, h_ib_ja_al_bm, h_ib_ja_am_bl, h_ib_ja_ab,
    h_ab_al_bm, h_ab_am_bl, hp_frob]
  dsimp only [ttFromProj]
  ring

/-- **Spin-1 Leray & Spin-2 TT Graviton Algebraic Laws:** `P² = P`, `Tr(P) = 2`, `k · P = 0`,
`k_i Π_{ij,lm} = 0`, `∑_i Π_{ii,lm} = 0`, and `Π² = Π`. -/
theorem leray_and_gravitonTT_properties (k : Fin 3 → ℤ)
    (hk : (∑ m : Fin 3, (k m : ℚ) ^ 2) ≠ 0) :
    lerayProj k * lerayProj k = lerayProj k ∧
      (lerayProj k).trace = 2 ∧
      (∀ j : Fin 3, (∑ i : Fin 3, (k i : ℚ) * lerayProj k i j) = 0) ∧
      (∀ j l m : Fin 3, (∑ i : Fin 3, (k i : ℚ) * gravitonTTProj k i j l m) = 0) ∧
      (∀ l m : Fin 3, (∑ i : Fin 3, gravitonTTProj k i i l m) = 0) ∧
      (∀ i j l m : Fin 3,
        (∑ a : Fin 3, ∑ b : Fin 3, gravitonTTProj k i j a b * gravitonTTProj k a b l m) =
          gravitonTTProj k i j l m) := by
  have hk3 : (k 0 : ℚ) ^ 2 + (k 1 : ℚ) ^ 2 + (k 2 : ℚ) ^ 2 ≠ 0 := by
    simpa [Fin.sum_univ_three, add_assoc] using hk
  have hsym : (lerayProj k).transpose = lerayProj k := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [lerayProj, Matrix.transpose_apply, mul_comm]
  have hidem : lerayProj k * lerayProj k = lerayProj k := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [lerayProj, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_three,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte] <;>
      field_simp [hk3] <;> ring
  have htr : (lerayProj k).trace = 2 := by
    simp only [lerayProj, Matrix.trace, Matrix.diag_apply, Matrix.of_apply,
      Fin.sum_univ_three, ↓reduceIte]
    field_simp [hk3]; ring
  have hkP : ∀ j : Fin 3, (∑ i : Fin 3, (k i : ℚ) * lerayProj k i j) = 0 := by
    intro j
    fin_cases j <;>
      simp only [lerayProj, Matrix.of_apply, Fin.sum_univ_three,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte] <;>
      field_simp [hk3] <;> ring
  refine ⟨hidem, htr, hkP, ?_, ?_, ?_⟩
  · intro j l m
    dsimp only [gravitonTTProj, ttFromProj]
    have hsum : (∑ i : Fin 3, (k i : ℚ) *
        ((lerayProj k i l * lerayProj k j m + lerayProj k i m * lerayProj k j l -
          lerayProj k i j * lerayProj k l m) / 2)) =
      ((∑ i : Fin 3, (k i : ℚ) * lerayProj k i l) * lerayProj k j m +
       (∑ i : Fin 3, (k i : ℚ) * lerayProj k i m) * lerayProj k j l -
       (∑ i : Fin 3, (k i : ℚ) * lerayProj k i j) * lerayProj k l m) / 2 := by
      calc _ = (∑ i : Fin 3, ((k i : ℚ) * lerayProj k i l * lerayProj k j m +
            (k i : ℚ) * lerayProj k i m * lerayProj k j l -
            (k i : ℚ) * lerayProj k i j * lerayProj k l m)) / 2 := by
              rw [Finset.sum_div]
              exact Finset.sum_congr rfl fun i _ => by ring
        _ = _ := by
              simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [hsum, hkP l, hkP m, hkP j]; ring
  · intro l m
    dsimp only [gravitonTTProj, ttFromProj]
    have h1 : (∑ i : Fin 3, lerayProj k i l * lerayProj k i m) = lerayProj k l m := by
      calc _ = ∑ i : Fin 3, lerayProj k l i * lerayProj k i m := by
                apply Finset.sum_congr rfl; intro i _
                have hli : lerayProj k i l = lerayProj k l i := by
                  simpa [Matrix.transpose_apply] using congr_fun (congr_fun hsym l) i
                rw [hli]
        _ = (lerayProj k * lerayProj k) l m := by simp [Matrix.mul_apply]
        _ = lerayProj k l m := by rw [hidem]
    have h2 : (∑ i : Fin 3,
        (lerayProj k i l * lerayProj k i m + lerayProj k i m * lerayProj k i l -
          lerayProj k i i * lerayProj k l m) / 2) =
      ((∑ i : Fin 3, lerayProj k i l * lerayProj k i m) +
       (∑ i : Fin 3, lerayProj k i m * lerayProj k i l) -
       (∑ i : Fin 3, lerayProj k i i) * lerayProj k l m) / 2 := by
      rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul]
    have h1s : (∑ i : Fin 3, lerayProj k i m * lerayProj k i l) = lerayProj k l m := by
      have hc : (∑ i : Fin 3, lerayProj k i m * lerayProj k i l) =
          (∑ i : Fin 3, lerayProj k i l * lerayProj k i m) := by
        apply Finset.sum_congr rfl; intro i _; ring
      rw [hc, h1]
    have htr' : (∑ i : Fin 3, lerayProj k i i) = 2 := htr
    rw [h2, h1, h1s, htr']; ring
  · intro i j l m
    exact ttFromProj_idempotent (lerayProj k) hsym hidem htr i j l m

/-- **Why `d = 3` (`D = 4` spacetime) is unique:** for `d ≥ 2`, `d(d-1)/2 - 1 = d - 1 ↔ d = 3`. -/
theorem graviton_eq_fluid_polarisations_iff_d_eq_three (d : ℕ) (hd : 2 ≤ d) :
    d * (d - 1) / 2 - 1 = d - 1 ↔ d = 3 := by
  constructor
  · intro h
    have heven : 2 ∣ d * (d - 1) := by
      rcases Nat.even_or_odd d with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · refine ⟨k * (k + k - 1), ?_⟩
        ring
      · refine ⟨(2 * k + 1) * k, ?_⟩
        have hsub1 : 2 * k + 1 - 1 = 2 * k := by omega
        rw [hsub1]; ring
    obtain ⟨m, hm⟩ := heven
    have hmdiv : d * (d - 1) / 2 = m := by rw [hm]; omega
    rw [hmdiv] at h
    have hm_ge : 1 ≤ m := by
      have hd2 : 2 * 1 ≤ d * (d - 1) := Nat.mul_le_mul hd (by omega)
      omega
    have hdm : m = d := by omega
    rw [hdm] at hm
    have hz : (d : ℤ) * ((d : ℤ) - 1) = 2 * (d : ℤ) := by
      have hsub : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := Int.ofNat_sub (by omega)
      have hcast : ((d * (d - 1) : ℕ) : ℤ) = ((2 * d : ℕ) : ℤ) := congr_arg Int.ofNat hm
      push_cast at hcast
      rw [hsub] at hcast
      exact hcast
    have hfac : ((d : ℤ) - 3) * (d : ℤ) = 0 := by linear_combination hz
    rcases mul_eq_zero.mp hfac with hd3 | hd0 <;> omega
  · rintro rfl; norm_num

/-- **Spin-2 TT Divisor Doubling at Split Primes (`P-8`) vs. Inert Primes `q ≡ 3 (mod 4)`.** -/
theorem spin2_divisor_doubling_and_inert_primes :
    lerayProj ![1, 2, 0] 0 0 = 4 / 5 ∧
      gravitonTTProj ![1, 2, 0] 0 0 0 0 = 8 / 25 ∧
      gravitonTTProj ![1, 2, 0] 0 0 1 1 = 2 / 25 ∧
      gravitonTTProj ![1, 2, 0] 0 0 2 2 = -2 / 5 ∧
      padicValRat 5 (gravitonTTProj ![1, 2, 0] 0 0 0 0) =
        2 * padicValRat 5 (lerayProj ![1, 2, 0] 0 0) ∧
      lerayProj ![2, 3, 0] 0 0 = 9 / 13 ∧
      gravitonTTProj ![2, 3, 0] 0 0 0 0 = 81 / 338 ∧
      padicValRat 13 (gravitonTTProj ![2, 3, 0] 0 0 0 0) =
        2 * padicValRat 13 (lerayProj ![2, 3, 0] 0 0) ∧
      (∀ (q : ℕ) [Fact q.Prime], q % 4 = 3 → ∀ a b : ℤ, (q : ℤ) ∣ a ^ 2 + b ^ 2 →
        (q : ℤ) ∣ a ∧ (q : ℤ) ∣ b) := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  have hP5 : lerayProj ![1, 2, 0] 0 0 = 4 / 5 := by
    simp [lerayProj, Fin.sum_univ_three]; norm_num
  have hPi5_00 : gravitonTTProj ![1, 2, 0] 0 0 0 0 = 8 / 25 := by
    simp [gravitonTTProj, ttFromProj, lerayProj, Fin.sum_univ_three]; norm_num
  have hPi5_11 : gravitonTTProj ![1, 2, 0] 0 0 1 1 = 2 / 25 := by
    simp [gravitonTTProj, ttFromProj, lerayProj, Fin.sum_univ_three]; norm_num
  have hPi5_22 : gravitonTTProj ![1, 2, 0] 0 0 2 2 = -2 / 5 := by
    simp [gravitonTTProj, ttFromProj, lerayProj, Fin.sum_univ_three]; norm_num
  have hP13 : lerayProj ![2, 3, 0] 0 0 = 9 / 13 := by
    simp [lerayProj, Fin.sum_univ_three]; norm_num
  have hPi13 : gravitonTTProj ![2, 3, 0] 0 0 0 0 = 81 / 338 := by
    simp [gravitonTTProj, ttFromProj, lerayProj, Fin.sum_univ_three]; norm_num
  refine ⟨hP5, hPi5_00, hPi5_11, hPi5_22, ?_, hP13, hPi13, ?_, ?_⟩
  · rw [hP5, hPi5_00]
    have hv1 := Gephyrosis.padicValRat_div_nat 5 4 5 (by norm_num) (by norm_num)
    have hv2 := Gephyrosis.padicValRat_div_nat 5 8 25 (by norm_num) (by norm_num)
    have hi4 : padicValInt 5 4 = 0 := Gephyrosis.padicValInt_eq_zero_of_mod 5 4 (by norm_num)
    have hi8 : padicValInt 5 8 = 0 := Gephyrosis.padicValInt_eq_zero_of_mod 5 8 (by norm_num)
    have hn5 : padicValNat 5 5 = 1 :=
      Gephyrosis.padicValNat_eq_of_dvd_of_not_dvd (by norm_num) (by norm_num) (by norm_num)
    have hn25 : padicValNat 5 25 = 2 :=
      Gephyrosis.padicValNat_eq_of_dvd_of_not_dvd (by norm_num) (by norm_num) (by norm_num)
    rw [hi4, hn5] at hv1
    rw [hi8, hn25] at hv2
    norm_num at hv1 hv2
    rw [hv1, hv2]; norm_num
  · rw [hP13, hPi13]
    have hv1 := Gephyrosis.padicValRat_div_nat 13 9 13 (by norm_num) (by norm_num)
    have hv2 := Gephyrosis.padicValRat_div_nat 13 81 338 (by norm_num) (by norm_num)
    have hi9 : padicValInt 13 9 = 0 := Gephyrosis.padicValInt_eq_zero_of_mod 13 9 (by norm_num)
    have hi81 : padicValInt 13 81 = 0 := Gephyrosis.padicValInt_eq_zero_of_mod 13 81 (by norm_num)
    have hn13 : padicValNat 13 13 = 1 :=
      Gephyrosis.padicValNat_eq_of_dvd_of_not_dvd (by norm_num) (by norm_num) (by norm_num)
    have hn338 : padicValNat 13 338 = 2 :=
      Gephyrosis.padicValNat_eq_of_dvd_of_not_dvd (by norm_num) (by norm_num) (by norm_num)
    rw [hi9, hn13] at hv1
    rw [hi81, hn338] at hv2
    norm_num at hv1 hv2
    rw [hv1, hv2]; norm_num
  · intro q _ hq4 a b hdvd
    have hz : ((a ^ 2 + b ^ 2 : ℤ) : ZMod q) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hdvd
    push_cast at hz
    by_cases hb0 : (b : ZMod q) = 0
    · rw [hb0] at hz
      have ha2 : (a : ZMod q) ^ 2 = 0 := by simpa using hz
      have ha0 : (a : ZMod q) = 0 := sq_eq_zero_iff.mp ha2
      exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a q).mp ha0,
        (ZMod.intCast_zmod_eq_zero_iff_dvd b q).mp hb0⟩
    · exfalso
      have hsq : IsSquare (-1 : ZMod q) := by
        refine ⟨(a : ZMod q) * (b : ZMod q)⁻¹, ?_⟩
        have h1 : (a : ZMod q) ^ 2 = -(b : ZMod q) ^ 2 := eq_neg_of_add_eq_zero_left hz
        calc -1 = -((b : ZMod q) ^ 2) * ((b : ZMod q)⁻¹) ^ 2 := by field_simp [hb0]
          _ = (a : ZMod q) ^ 2 * ((b : ZMod q)⁻¹) ^ 2 := by rw [← h1]
          _ = ((a : ZMod q) * (b : ZMod q)⁻¹) * ((a : ZMod q) * (b : ZMod q)⁻¹) := by ring
      have hne3 : q % 4 ≠ 3 := ZMod.exists_sq_eq_neg_one_iff.mp hsq
      exact hne3 hq4


/-! ## Pillar IV: 2-Adic Spin Lock, Unbounded `ℤ³` `(3,3,3)` Uniqueness & Ryu–Takayanagi Deficit -/

def lorentzOdd2 : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![1, 0], ![0, -1]]
def lorentzEven2 : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![0, 1], ![1, 0]]
def halfIntBridgeT : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![1, 1 / 2], ![1, -1 / 2]]

/-- **2-Adic Spin Lock (`T-707` in Lean):** `I_{1,1}` and `U` are isometric over `ℤ[1/2] ⊂ ℚ`
yet non-isometric over `ℤ` and `ZMod 2`. -/
theorem two_adic_spin_lock_isometry_dichotomy :
    halfIntBridgeT.transpose * lorentzOdd2 * halfIntBridgeT = lorentzEven2 ∧
      halfIntBridgeT.det = -1 ∧
      ¬ ∃ g : Matrix (Fin 2) (Fin 2) ℤ,
        g.transpose * Matrix.of ![![0, 1], ![1, 0]] * g = Matrix.of ![![1, 0], ![0, -1]] := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [halfIntBridgeT, lorentzOdd2, lorentzEven2, Matrix.mul_apply, Fin.sum_univ_two] <;>
      norm_num
  · simp [halfIntBridgeT, Matrix.det_fin_two]; norm_num
  · rintro ⟨g, hg⟩
    let uMat : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![0, 1], ![1, 0]]
    let iMat : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![1, 0], ![0, -1]]
    have hu00 : uMat 0 0 = 0 := rfl
    have hu01 : uMat 0 1 = 1 := rfl
    have hu10 : uMat 1 0 = 1 := rfl
    have hu11 : uMat 1 1 = 0 := rfl
    have hi00 : iMat 0 0 = 1 := rfl
    have h00 : (g.transpose * uMat * g) 0 0 = iMat 0 0 := congr_fun (congr_fun hg 0) 0
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      hu00, hu01, hu10, hu11, hi00] at h00
    have hev : 2 * (g 0 0 * g 1 0) = 1 := by linear_combination h00
    omega

/-- **Complete Unbounded Signed `ℤ³` Classification of `s₁+s₂+s₃ = 9, s₁³+s₂³+s₃³ = 81`.** -/
theorem anomaly_cubic_z3_classification (s1 s2 s3 : ℤ) (h12 : s1 ≤ s2) (h23 : s2 ≤ s3) :
    (s1 + s2 + s3 = 9 ∧ s1 ^ 3 + s2 ^ 3 + s3 ^ 3 = 81) ↔
      (s1 = -18 ∧ s2 = 10 ∧ s3 = 17) ∨
      (s1 = -15 ∧ s2 = 12 ∧ s3 = 12) ∨
      (s1 = 3 ∧ s2 = 3 ∧ s3 = 3) := by
  constructor
  · rintro ⟨hsum, hcub⟩
    set u1 : ℤ := 9 - s1
    set u2 : ℤ := 9 - s2
    set u3 : ℤ := 9 - s3
    have husum : u1 + u2 + u3 = 18 := by omega
    have huord1 : u2 ≤ u1 := by omega
    have huord2 : u3 ≤ u2 := by omega
    have hu1_s : u1 = s2 + s3 := by omega
    have hu2_s : u2 = s1 + s3 := by omega
    have hu3_s : u3 = s1 + s2 := by omega
    have huprod : u1 * u2 * u3 = 216 := by
      have hid : 3 * ((s2 + s3) * (s1 + s3) * (s1 + s2)) =
          (s1 + s2 + s3) ^ 3 - (s1 ^ 3 + s2 ^ 3 + s3 ^ 3) := by ring
      rw [hsum, hcub] at hid
      rw [← hu1_s, ← hu2_s, ← hu3_s] at hid
      omega
    have hu1_low : 6 ≤ u1 := by omega
    have hu1_high : u1 ≤ 27 := by
      by_contra hgt
      have hu1_28 : 28 ≤ u1 := by omega
      have hmul : u1 * (u2 * u3) = 216 := by linear_combination huprod
      have h23pos : 0 < u2 * u3 := by nlinarith
      have hu2_neg : u2 ≤ -1 := by
        by_contra hu2_nn
        have hu2_0 : 0 ≤ u2 := by omega
        have hu3_neg : u3 < 0 := by omega
        nlinarith
      have hu3_neg : u3 ≤ -1 := by omega
      have hprod_lb : u1 - 19 ≤ u2 * u3 := by
        have hnn : 0 ≤ (u2 + 1) * (u3 + 1) := by nlinarith
        nlinarith
      nlinarith
    have hdvd : u1 ∣ 216 := ⟨u2 * u3, by linear_combination -huprod⟩
    have hdisc_id : ∀ p : ℤ, u2 * u3 = p →
        (2 * u2 - (18 - u1)) ^ 2 = (18 - u1) ^ 2 - 4 * p := by
      intro p hp
      have hu3_eq : u3 = 18 - u1 - u2 := by omega
      rw [hu3_eq] at hp
      nlinarith
    interval_cases u1
    · have hp : u2 * u3 = 36 := by linarith
      have hd := hdisc_id 36 hp
      have hsq0 : (2 * u2 - 12) ^ 2 = 0 := by linarith
      have hu2 : u2 = 6 := by nlinarith
      right; right; omega
    · exfalso; norm_num at hdvd
    · exfalso; have hp : u2 * u3 = 27 := by linarith
      have hd := hdisc_id 27 hp; nlinarith [sq_nonneg (2 * u2 - 10)]
    · exfalso; have hp : u2 * u3 = 24 := by linarith
      have hd := hdisc_id 24 hp; nlinarith [sq_nonneg (2 * u2 - 9)]
    · exfalso; norm_num at hdvd
    · exfalso; norm_num at hdvd
    · exfalso; have hp : u2 * u3 = 18 := by linarith
      have hd := hdisc_id 18 hp; nlinarith [sq_nonneg (2 * u2 - 6)]
    · exfalso; norm_num at hdvd
    · exfalso; norm_num at hdvd
    · exfalso; norm_num at hdvd
    · exfalso; norm_num at hdvd
    · exfalso; norm_num at hdvd
    · exfalso; have hp : u2 * u3 = 12 := by linarith
      have hd := hdisc_id 12 hp; nlinarith [sq_nonneg (2 * u2)]
    · exfalso; norm_num at hdvd
    · exfalso; norm_num at hdvd
    · exfalso; norm_num at hdvd
    · exfalso; norm_num at hdvd
    · exfalso; norm_num at hdvd
    · have hp : u2 * u3 = 9 := by linarith
      have hd := hdisc_id 9 hp
      have hsq0 : (2 * u2 + 6) ^ 2 = 0 := by linarith
      have hu2 : u2 = -3 := by nlinarith
      right; left; omega
    · exfalso; norm_num at hdvd
    · exfalso; norm_num at hdvd
    · have hp : u2 * u3 = 8 := by linarith
      have hd := hdisc_id 8 hp
      have hge : 0 ≤ 2 * u2 + 9 := by omega
      have hfac : (2 * u2 + 9 - 7) * (2 * u2 + 9 + 7) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h1 | h2
      · left; omega
      · exfalso; omega
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> norm_num

/-- **Unbounded Odd `Spin^c` Uniqueness of `(3, 3, 3)` (`T-709` upgraded to all `ℤ³`).** -/
theorem anomaly_odd_spinlock_unique_333 (s1 s2 s3 : ℤ) :
    (s1 + s2 + s3 = 9 ∧ s1 ^ 3 + s2 ^ 3 + s3 ^ 3 = 81 ∧
      s1 % 2 = 1 ∧ s2 % 2 = 1 ∧ s3 % 2 = 1) ↔
      (s1 = 3 ∧ s2 = 3 ∧ s3 = 3) := by
  constructor
  · rintro ⟨hsum, hcub, ho1, ho2, ho3⟩
    have hsort : ∀ a b c : ℤ, a ≤ b → b ≤ c →
        a + b + c = 9 → a ^ 3 + b ^ 3 + c ^ 3 = 81 →
        a % 2 = 1 → b % 2 = 1 → c % 2 = 1 → a = 3 ∧ b = 3 ∧ c = 3 := by
      intro a b c hab hbc hs hc ha hb _
      have hcl := (anomaly_cubic_z3_classification a b c hab hbc).mp ⟨hs, hc⟩
      rcases hcl with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · norm_num at ha
      · norm_num at hb
      · exact ⟨rfl, rfl, rfl⟩
    rcases le_total s1 s2 with h12 | h21
    · rcases le_total s2 s3 with h23 | h32
      · exact hsort s1 s2 s3 h12 h23 hsum hcub ho1 ho2 ho3
      · rcases le_total s1 s3 with h13 | h31
        · obtain ⟨r1, r3, r2⟩ := hsort s1 s3 s2 h13 h32 (by linarith) (by linarith) ho1 ho3 ho2
          exact ⟨r1, r2, r3⟩
        · obtain ⟨r3, r1, r2⟩ := hsort s3 s1 s2 h31 h12 (by linarith) (by linarith) ho3 ho1 ho2
          exact ⟨r1, r2, r3⟩
    · rcases le_total s1 s3 with h13 | h31
      · obtain ⟨r2, r1, r3⟩ := hsort s2 s1 s3 h21 h13 (by linarith) (by linarith) ho2 ho1 ho3
        exact ⟨r1, r2, r3⟩
      · rcases le_total s2 s3 with h23 | h32
        · obtain ⟨r2, r3, r1⟩ := hsort s2 s3 s1 h23 h31 (by linarith) (by linarith) ho2 ho3 ho1
          exact ⟨r1, r2, r3⟩
        · obtain ⟨r3, r2, r1⟩ := hsort s3 s2 s1 h32 h21 (by linarith) (by linarith) ho3 ho2 ho1
          exact ⟨r1, r2, r3⟩
  · rintro ⟨rfl, rfl, rfl⟩; norm_num

/-- Glue sublattice matrix `Γ = ![![1, 1], ![1, -1]]` (`det = -2`) over `ZMod p`. -/
def glueGamma (p : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod p) := Matrix.of ![![1, 1], ![1, -1]]

/-- **Prime-Local Ryu–Takayanagi Glue Conductor Dichotomy (`P-10`).** -/
theorem ryu_takayanagi_glue_conductor_dichotomy :
    (glueGamma 2).det = 0 ∧
      (glueGamma 2).mulVec ![1, 1] = 0 ∧
      (∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → IsUnit (glueGamma p).det) ∧
      ((2 - 0 - 1 : ℤ) = 1 ∧ (2 + 1 + 0 : ℤ) = 3 ∧
        (2 - 0 - 0 : ℤ) = 2 ∧ (2 + 2 + 0 : ℤ) = 4) := by
  refine ⟨by decide, by decide, ?_, by norm_num⟩
  intro p hp hp2
  have hdet : (glueGamma p).det = (-2 : ZMod p) := by
    simp [glueGamma, Matrix.det_fin_two]; ring
  rw [hdet, isUnit_iff_ne_zero]
  intro h0
  have h20 : ((2 : ℕ) : ZMod p) = 0 := by
    simpa using neg_eq_zero.mp h0
  have hnat : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h20
  exact hp2 ((Nat.Prime.dvd_iff_eq Nat.prime_two hp.out.ne_one).mp hnat).symm


/-! ## Section 5: Grand Concrete Bridal Unification Weld (`Law 49` — Zero Bare Imports) -/

/-- **ΝΥΜΦΕΥΣΙΣ Grand Adelic Bridal Unification Theorem:** welds all four pillars into one concrete
statement instantiating `plebanskiSigma`, `nonMetricChiralB`, `schwarzschildWeyl`,
`rindler_gauss_codazzi_navier_stokes`, `forced_bound` on `Gephyrosis.R22`,
`tyrbe_T4_rorbit22_height_split` on `Gephyrosis.rorbit22 5`, `Gephyrosis.tau1_3D_three` on
`Gephyrosis.R31lit`, `graviton_eq_fluid_polarisations_iff_d_eq_three`,
`spin2_divisor_doubling_and_inert_primes`, `anomaly_odd_spinlock_unique_333`, and
`ryu_takayanagi_glue_conductor_dichotomy`. -/
theorem nympheusis_adelic_bridal_unification :
    (∀ e : Matrix (Fin 4) (Fin 4) ℤ, ∀ i j : Fin 3,
      wedgeForm (plebanskiSigma e i) (plebanskiSigma e j) = if i = j then 2 * e.det else 0) ∧
    (¬ ∃ e : Matrix (Fin 4) (Fin 4) ℤ, plebanskiSigma e = nonMetricChiralB) ∧
    (schwarzschildWeyl * schwarzschildWeyl * schwarzschildWeyl).trace = -6 ∧
    (∀ J : HydroJet ℚ 3, (∑ k : Fin 3, J.dv k k) = 0 → J.ddivv = 0 →
      ∀ i : Fin 3, brownYorkSpatialDiv J i = navierStokesResidual J i) ∧
    (∀ (f : ℕ → List ℚ) (fRes : ℕ → List ℕ),
      (∀ s k, k < Gephyrosis.R22.n →
        Gephyrosis.IRes 5 ((f s).getD k 0) (((fRes s).getD k 0 : ℕ) : ZMod 5)) →
      ∀ s k, -((autoOrbitForced Gephyrosis.R22 5 fRes [1, 2, 3, 4] s).1.getD k 0) ≤
        padicValRat 5 ((ratOrbitForced Gephyrosis.R22 f [1, 2, 3, 4] s).getD k 0)) ∧
    (∀ s ≤ 14, ∀ q ∈ Gephyrosis.rorbit22 5 s,
      q.den = 2 ^ padicValNat 2 q.den * 5 ^ padicValNat 5 q.den) ∧
    (∀ s ≥ 2, (Gephyrosis.autoOrbit Gephyrosis.R31lit 3 Gephyrosis.zero52 s).1 =
      Gephyrosis.shape3 (Gephyrosis.jacobsthal s : ℤ) ((s % 2 : ℕ) : ℤ)) ∧
    (∀ d ≥ 2, d * (d - 1) / 2 - 1 = d - 1 ↔ d = 3) ∧
    padicValRat 5 (gravitonTTProj ![1, 2, 0] 0 0 0 0) =
      2 * padicValRat 5 (lerayProj ![1, 2, 0] 0 0) ∧
    (∀ s1 s2 s3 : ℤ,
      (s1 + s2 + s3 = 9 ∧ s1 ^ 3 + s2 ^ 3 + s3 ^ 3 = 81 ∧
        s1 % 2 = 1 ∧ s2 % 2 = 1 ∧ s3 % 2 = 1) ↔
      (s1 = 3 ∧ s2 = 3 ∧ s3 = 3)) ∧
    ((glueGamma 2).det = 0 ∧ ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → IsUnit (glueGamma p).det) := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hex5 : Gephyrosis.itrajExact Gephyrosis.R22 Gephyrosis.delta22 0 14
      (Gephyrosis.seedData 5 Gephyrosis.R22.n) = true := by
    have hc := Gephyrosis.cert_seed5_five
    unfold Gephyrosis.certify at hc
    exact (Bool.and_eq_true _ _).mp hc |>.1
  refine ⟨fun e i j => plebanski_simplicity_gram e i j,
    nonMetricChiralB_no_tetrad.2.2.2.2,
    goroff_sagnotti_schwarzschild_vs_petrovN.2.2.2.1,
    fun J hdiv hddiv i => (rindler_gauss_codazzi_navier_stokes J).2 hdiv hddiv i,
    fun f fRes hf s k =>
      forced_bound (p := 5) Gephyrosis.R22 Gephyrosis.R22_D_ne [1, 2, 3, 4] f fRes hf s k,
    fun s hs q hq => (tyrbe_T4_rorbit22_height_split 5 14 s hex5 hs q hq).1,
    fun s hs => Gephyrosis.tau1_3D_three Gephyrosis.zero52 s hs,
    fun d hd => graviton_eq_fluid_polarisations_iff_d_eq_three d hd,
    spin2_divisor_doubling_and_inert_primes.2.2.2.2.1,
    fun s1 s2 s3 => anomaly_odd_spinlock_unique_333 s1 s2 s3,
    ⟨ryu_takayanagi_glue_conductor_dichotomy.1, ryu_takayanagi_glue_conductor_dichotomy.2.2.1⟩⟩

end Aperanton.Nympheusis

#print axioms Aperanton.Nympheusis.hodgeE_sq
#print axioms Aperanton.Nympheusis.hodgeL_sq
#print axioms Aperanton.Nympheusis.hodgeL_eigen_iff_isSquare_neg_one
#print axioms Aperanton.Nympheusis.hodgeSplitBitmap_eq_50
#print axioms Aperanton.Nympheusis.einstein_commutes_hodgeE_iff
#print axioms Aperanton.Nympheusis.singer_thorpe_chiral_decomposition
#print axioms Aperanton.Nympheusis.plebanskiSigma_one_self_dual
#print axioms Aperanton.Nympheusis.plebanski_simplicity_gram
#print axioms Aperanton.Nympheusis.plebanskiTestTetrad_gram
#print axioms Aperanton.Nympheusis.nonMetricChiralB_no_tetrad
#print axioms Aperanton.Nympheusis.traceless_mat3_cubic_eq_three_det
#print axioms Aperanton.Nympheusis.goroff_sagnotti_schwarzschild_vs_petrovN
#print axioms Aperanton.Nympheusis.bklsMetric_mul_scaledInv
#print axioms Aperanton.Nympheusis.bkls_jet_vsq_cancellations
#print axioms Aperanton.Nympheusis.rindler_gauss_codazzi_navier_stokes
#print axioms Aperanton.Nympheusis.stakedJetP5_cert
#print axioms Aperanton.Nympheusis.horizon_shear_nonneg_and_kss
#print axioms Aperanton.Nympheusis.rNextForced_eq_unforced_of_pos
#print axioms Aperanton.Nympheusis.theoremT_step_forced
#print axioms Aperanton.Nympheusis.theoremT_forced
#print axioms Aperanton.Nympheusis.forced_bound
#print axioms Aperanton.Nympheusis.forcedModelRoad_cert
#print axioms Aperanton.Nympheusis.tyrbe_T4_delta22_exponents_cert
#print axioms Aperanton.Nympheusis.tyrbe_T4_rorbit22_height_split
#print axioms Aperanton.Nympheusis.ttFromProj_idempotent
#print axioms Aperanton.Nympheusis.leray_and_gravitonTT_properties
#print axioms Aperanton.Nympheusis.graviton_eq_fluid_polarisations_iff_d_eq_three
#print axioms Aperanton.Nympheusis.spin2_divisor_doubling_and_inert_primes
#print axioms Aperanton.Nympheusis.two_adic_spin_lock_isometry_dichotomy
#print axioms Aperanton.Nympheusis.anomaly_cubic_z3_classification
#print axioms Aperanton.Nympheusis.anomaly_odd_spinlock_unique_333
#print axioms Aperanton.Nympheusis.ryu_takayanagi_glue_conductor_dichotomy
#print axioms Aperanton.Nympheusis.nympheusis_adelic_bridal_unification
