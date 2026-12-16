/-
  Aperanton/PopaZagierCones.lean

  POPA–ZAGIER EXPLICIT RATIONAL CONES AT LEVEL ONE (LEMMA 5 AND THEOREM 4 OF ARXIV:1711.00327V2),
  HURWITZ CLASS NUMBERS ON THE FUNDAMENTAL DOMAIN `ℱ(N)`, AND THE KRONECKER–HURWITZ RELATION AT EVERY PRIME.

  Page: DOCS/III-THE-LANGLANDS-KERNEL-THE-HECKE-ALGEBRA-AT-A-PRIME-THE-SATAKE-TRANSFORM-IN-RANK-ONE-AND-THE-CENTRE-DUALITY.md,
  section 21.2, module 2 (items PZ1 to PZ3), staked at 190584fb7c before this file existed.
  Concurrent desk agy-r2, 2026-11-17.

  WHAT THIS FILE PROVES.
    PZ1  `Mat2Z`, `CanonMat`, `MpPlus`, `Rp := CanonMat →₀ ℚ`, left and right `PSL₂(ℤ)` actions
         (`lS, lU, lU2, lT, lTp, rS, rU, rU2, rT, rTp`), and the explicit boundary-weighted cones
         `pzE, pzH, pzX, pzY, pzZ, pzT1..pzT4, pzF, pzG, pzCorner, pzTtilde` of Popa–Zagier (12)–(14).
    PZ2  `pz_lemma5_eq12_eq13` ((12) = (13) at every `n ≥ 1`), `pz_eq14a`, `pz_eq14b`, `pz_thm4a_propB`
         (property (B) at every `n ≥ 1`), `pz_thm4b_cosetK0` (`⟨pzTtilde p, K₀⟩ = -1`), and
         `pz_totalSum_prime` (total coefficient sum `-(p + 1)` across the `p + 1` right coset slices at prime `p`).
    PZ3  `pzFormSum_eq_hurwitzH` (`ℱ(N) = DeltaLaw.hurwitzH N` for all `N ≥ 1`), `pzH_trace_and_sum_prime` and
         `pzE_trace_sum`, and `kroneckerHurwitz_of_prime` (`∑_{t² < 4p} hurwitzH(4p - t²) = 2p`
         at every prime `p`, `p = 2, 3` included).

  Textbook mathematics (Kronecker 1860, Hurwitz 1885, Popa–Zagier 2017), W = 0: the claim is the build.
-/
module

public import Aperanton.DeltaLaw

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false

@[expose] public section

namespace Aperanton.PopaZagierCones

open Aperanton.HeckeSatake Aperanton.DeltaLaw

/-! ### PZ1: `2 × 2` integer matrices, canonical `PSL₂`-sign representatives, `Rp`, and `PSL₂(ℤ)` actions -/

/-- Integer `2 × 2` matrices `[[a, b], [c, d]]`. -/
@[ext]
structure Mat2Z where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  deriving DecidableEq, Repr

/-- Determinant `a d - b c`. -/
def Mat2Z.det (M : Mat2Z) : ℤ := M.a * M.d - M.b * M.c

/-- Trace `a + d`. -/
def Mat2Z.tr (M : Mat2Z) : ℤ := M.a + M.d

/-- Matrix product. -/
def Mat2Z.mul (A B : Mat2Z) : Mat2Z :=
  ⟨A.a * B.a + A.b * B.c, A.a * B.b + A.b * B.d,
   A.c * B.a + A.d * B.c, A.c * B.b + A.d * B.d⟩

/-- Matrix negation `-M`. -/
def Mat2Z.neg (M : Mat2Z) : Mat2Z := ⟨-M.a, -M.b, -M.c, -M.d⟩

/-- Canonical `±I`-sign representative predicate `0 < c ∨ (c = 0 ∧ 0 < a)`. -/
def Mat2Z.isCanon (M : Mat2Z) : Prop := 0 < M.c ∨ (M.c = 0 ∧ 0 < M.a)

instance (M : Mat2Z) : Decidable M.isCanon :=
  inferInstanceAs (Decidable (0 < M.c ∨ (M.c = 0 ∧ 0 < M.a)))

/-- Normalize sign to the canonical representative when `(a, c) ≠ (0, 0)`. -/
def Mat2Z.norm (M : Mat2Z) : Mat2Z := if M.isCanon then M else M.neg

/-- Canonical determinant-`n` predicate `M_n^+`. -/
def MpPlus (n : ℕ) (M : Mat2Z) : Prop := M.det = (n : ℤ) ∧ M.isCanon

instance (n : ℕ) (M : Mat2Z) : Decidable (MpPlus n M) :=
  inferInstanceAs (Decidable (M.det = (n : ℤ) ∧ M.isCanon))

/-- All positive-determinant canonical integer matrices `⨆_{n ≥ 1} M_n^+`. -/
abbrev CanonMat := {M : Mat2Z // 0 < M.det ∧ M.isCanon}

/-- Rational group/Hecke module `ℚ[M^+] = CanonMat →₀ ℚ`. -/
abbrev Rp := CanonMat →₀ ℚ

theorem Mat2Z.det_mul (A B : Mat2Z) : (A.mul B).det = A.det * B.det := by
  unfold Mat2Z.mul Mat2Z.det; ring

theorem Mat2Z.mul_assoc (A B C : Mat2Z) : (A.mul B).mul C = A.mul (B.mul C) := by
  ext <;> simp [Mat2Z.mul] <;> ring

theorem Mat2Z.det_neg (M : Mat2Z) : M.neg.det = M.det := by
  unfold Mat2Z.neg Mat2Z.det; ring

theorem Mat2Z.neg_neg (M : Mat2Z) : M.neg.neg = M := by
  ext <;> simp [Mat2Z.neg]

theorem Mat2Z.neg_mul (A B : Mat2Z) : (A.neg).mul B = (A.mul B).neg := by
  ext <;> simp [Mat2Z.neg, Mat2Z.mul] <;> ring

theorem Mat2Z.mul_neg (A B : Mat2Z) : A.mul (B.neg) = (A.mul B).neg := by
  ext <;> simp [Mat2Z.neg, Mat2Z.mul] <;> ring

theorem Mat2Z.det_norm (M : Mat2Z) : M.norm.det = M.det := by
  unfold Mat2Z.norm
  split_ifs
  · rfl
  · exact M.det_neg

theorem Mat2Z.isCanon_norm_of_det_pos {M : Mat2Z} (h : 0 < M.det) : M.norm.isCanon := by
  unfold Mat2Z.norm
  split_ifs with hc
  · exact hc
  · unfold Mat2Z.isCanon at hc
    unfold Mat2Z.isCanon Mat2Z.neg
    dsimp
    push Not at hc
    rcases lt_or_eq_of_le hc.1 with hlt | heq
    · left; omega
    · right
      refine ⟨by omega, ?_⟩
      have hdet : M.a * M.d = M.det := by unfold Mat2Z.det; rw [heq]; ring
      have ha0 : M.a ≠ 0 := by intro ha; rw [ha, zero_mul] at hdet; omega
      have hle : M.a ≤ 0 := hc.2 heq
      omega

theorem Mat2Z.norm_neg_of_det_pos {M : Mat2Z} (h : 0 < M.det) : M.neg.norm = M.norm := by
  have hnot_both : ¬ (M.isCanon ∧ M.neg.isCanon) := by
    rintro ⟨h1, h2⟩
    unfold Mat2Z.isCanon at h1
    unfold Mat2Z.isCanon Mat2Z.neg at h2
    dsimp at h2
    omega
  by_cases hc : M.isCanon
  · have hnc : ¬ M.neg.isCanon := fun h2 ↦ hnot_both ⟨hc, h2⟩
    simp [Mat2Z.norm, hc, hnc, Mat2Z.neg_neg]
  · have hc2 : M.neg.isCanon := by
      have hn := M.isCanon_norm_of_det_pos h
      simpa [Mat2Z.norm, hc] using hn
    simp [Mat2Z.norm, hc, hc2]

theorem Mat2Z.norm_eq_self_of_isCanon {M : Mat2Z} (hc : M.isCanon) : M.norm = M := by
  simp [Mat2Z.norm, hc]

/-- Standard generators in `SL₂(ℤ)`: `I, S, U, U², T = U S, T' = U² S` and their inverses. -/
def matI : Mat2Z := ⟨1, 0, 0, 1⟩
def matS : Mat2Z := ⟨0, -1, 1, 0⟩
def matSinv : Mat2Z := ⟨0, 1, -1, 0⟩
def matU : Mat2Z := ⟨1, -1, 1, 0⟩
def matU2 : Mat2Z := ⟨0, -1, 1, -1⟩
def matT : Mat2Z := ⟨1, 1, 0, 1⟩
def matTinv : Mat2Z := ⟨1, -1, 0, 1⟩
def matTp : Mat2Z := ⟨1, 0, 1, 1⟩
def matTpinv : Mat2Z := ⟨1, 0, -1, 1⟩

def isPM1 (G : Mat2Z) : Prop := G = matI ∨ G = matI.neg

theorem mul_isPM1_norm {M G : Mat2Z} (hM : 0 < M.det) (hG : isPM1 G) :
    (G.mul M).norm = M.norm ∧ (M.mul G).norm = M.norm := by
  rcases hG with rfl | rfl
  · have h1 : matI.mul M = M := by ext <;> simp [matI, Mat2Z.mul]
    have h2 : M.mul matI = M := by ext <;> simp [matI, Mat2Z.mul]
    rw [h1, h2]; exact ⟨rfl, rfl⟩
  · have h1 : matI.neg.mul M = M.neg := by ext <;> simp [matI, Mat2Z.neg, Mat2Z.mul]
    have h2 : M.mul matI.neg = M.neg := by ext <;> simp [matI, Mat2Z.neg, Mat2Z.mul]
    rw [h1, h2]; exact ⟨M.norm_neg_of_det_pos hM, M.norm_neg_of_det_pos hM⟩

def mkLeftEquiv (G Ginv : Mat2Z) (hdG : G.det = 1) (hdGi : Ginv.det = 1)
    (h1 : isPM1 (Ginv.mul G)) (h2 : isPM1 (G.mul Ginv)) : CanonMat ≃ CanonMat where
  toFun M := ⟨(G.mul M.1).norm, by
    rw [Mat2Z.det_norm, Mat2Z.det_mul, hdG, one_mul]; exact M.2.1,
    Mat2Z.isCanon_norm_of_det_pos (by rw [Mat2Z.det_mul, hdG, one_mul]; exact M.2.1)⟩
  invFun M := ⟨(Ginv.mul M.1).norm, by
    rw [Mat2Z.det_norm, Mat2Z.det_mul, hdGi, one_mul]; exact M.2.1,
    Mat2Z.isCanon_norm_of_det_pos (by rw [Mat2Z.det_mul, hdGi, one_mul]; exact M.2.1)⟩
  left_inv M := by
    apply Subtype.ext; dsimp
    have hnorm : (Ginv.mul (G.mul M.1).norm).norm = (Ginv.mul (G.mul M.1)).norm := by
      unfold Mat2Z.norm at *
      by_cases hc : (G.mul M.1).isCanon
      · simp [hc]
      · simp only [hc, ↓reduceIte, Mat2Z.mul_neg]
        exact Mat2Z.norm_neg_of_det_pos (by rw [Mat2Z.det_mul, Mat2Z.det_mul, hdGi, hdG]; linarith [M.2.1])
    rw [hnorm, ← Mat2Z.mul_assoc, (mul_isPM1_norm M.2.1 h1).1, Mat2Z.norm_eq_self_of_isCanon M.2.2]
  right_inv M := by
    apply Subtype.ext; dsimp
    have hnorm : (G.mul (Ginv.mul M.1).norm).norm = (G.mul (Ginv.mul M.1)).norm := by
      unfold Mat2Z.norm at *
      by_cases hc : (Ginv.mul M.1).isCanon
      · simp [hc]
      · simp only [hc, ↓reduceIte, Mat2Z.mul_neg]
        exact Mat2Z.norm_neg_of_det_pos (by rw [Mat2Z.det_mul, Mat2Z.det_mul, hdG, hdGi]; linarith [M.2.1])
    rw [hnorm, ← Mat2Z.mul_assoc, (mul_isPM1_norm M.2.1 h2).1, Mat2Z.norm_eq_self_of_isCanon M.2.2]

def mkRightEquiv (G Ginv : Mat2Z) (hdG : G.det = 1) (hdGi : Ginv.det = 1)
    (h1 : isPM1 (G.mul Ginv)) (h2 : isPM1 (Ginv.mul G)) : CanonMat ≃ CanonMat where
  toFun M := ⟨(M.1.mul G).norm, by
    rw [Mat2Z.det_norm, Mat2Z.det_mul, hdG, mul_one]; exact M.2.1,
    Mat2Z.isCanon_norm_of_det_pos (by rw [Mat2Z.det_mul, hdG, mul_one]; exact M.2.1)⟩
  invFun M := ⟨(M.1.mul Ginv).norm, by
    rw [Mat2Z.det_norm, Mat2Z.det_mul, hdGi, mul_one]; exact M.2.1,
    Mat2Z.isCanon_norm_of_det_pos (by rw [Mat2Z.det_mul, hdGi, mul_one]; exact M.2.1)⟩
  left_inv M := by
    apply Subtype.ext; dsimp
    have hnorm : ((M.1.mul G).norm.mul Ginv).norm = ((M.1.mul G).mul Ginv).norm := by
      unfold Mat2Z.norm at *
      by_cases hc : (M.1.mul G).isCanon
      · simp [hc]
      · simp only [hc, ↓reduceIte, Mat2Z.neg_mul]
        exact Mat2Z.norm_neg_of_det_pos (by rw [Mat2Z.det_mul, Mat2Z.det_mul, hdG, hdGi]; linarith [M.2.1])
    rw [hnorm, Mat2Z.mul_assoc, (mul_isPM1_norm M.2.1 h1).2, Mat2Z.norm_eq_self_of_isCanon M.2.2]
  right_inv M := by
    apply Subtype.ext; dsimp
    have hnorm : ((M.1.mul Ginv).norm.mul G).norm = ((M.1.mul Ginv).mul G).norm := by
      unfold Mat2Z.norm at *
      by_cases hc : (M.1.mul Ginv).isCanon
      · simp [hc]
      · simp only [hc, ↓reduceIte, Mat2Z.neg_mul]
        exact Mat2Z.norm_neg_of_det_pos (by rw [Mat2Z.det_mul, Mat2Z.det_mul, hdGi, hdG]; linarith [M.2.1])
    rw [hnorm, Mat2Z.mul_assoc, (mul_isPM1_norm M.2.1 h2).2, Mat2Z.norm_eq_self_of_isCanon M.2.2]

def equivLeftS : CanonMat ≃ CanonMat :=
  mkLeftEquiv matS matS (by decide) (by decide) (Or.inr (by decide)) (Or.inr (by decide))

def equivLeftU : CanonMat ≃ CanonMat :=
  mkLeftEquiv matU matU2 (by decide) (by decide) (Or.inr (by decide)) (Or.inr (by decide))

def equivLeftU2 : CanonMat ≃ CanonMat :=
  mkLeftEquiv matU2 matU (by decide) (by decide) (Or.inr (by decide)) (Or.inr (by decide))

def equivLeftT : CanonMat ≃ CanonMat :=
  mkLeftEquiv matT matTinv (by decide) (by decide) (Or.inl (by decide)) (Or.inl (by decide))

def equivLeftTp : CanonMat ≃ CanonMat :=
  mkLeftEquiv matTp matTpinv (by decide) (by decide) (Or.inl (by decide)) (Or.inl (by decide))

def equivRightS : CanonMat ≃ CanonMat :=
  mkRightEquiv matS matS (by decide) (by decide) (Or.inr (by decide)) (Or.inr (by decide))

def equivRightU : CanonMat ≃ CanonMat :=
  mkRightEquiv matU matU2 (by decide) (by decide) (Or.inr (by decide)) (Or.inr (by decide))

def equivRightU2 : CanonMat ≃ CanonMat :=
  mkRightEquiv matU2 matU (by decide) (by decide) (Or.inr (by decide)) (Or.inr (by decide))

def equivRightT : CanonMat ≃ CanonMat :=
  mkRightEquiv matT matTinv (by decide) (by decide) (Or.inl (by decide)) (Or.inl (by decide))

def equivRightTp : CanonMat ≃ CanonMat :=
  mkRightEquiv matTp matTpinv (by decide) (by decide) (Or.inl (by decide)) (Or.inl (by decide))

noncomputable def actEquiv (e : CanonMat ≃ CanonMat) : Rp →ₗ[ℚ] Rp :=
  Finsupp.lmapDomain ℚ ℚ e

@[simp]
theorem actEquiv_apply (e : CanonMat ≃ CanonMat) (ξ : Rp) (M : CanonMat) :
    actEquiv e ξ M = ξ (e.symm M) := by
  change (Finsupp.mapDomain e ξ) M = ξ (e.symm M)
  exact Finsupp.mapDomain_equiv_apply ξ M

noncomputable def lS : Rp →ₗ[ℚ] Rp := actEquiv equivLeftS
noncomputable def lU : Rp →ₗ[ℚ] Rp := actEquiv equivLeftU
noncomputable def lU2 : Rp →ₗ[ℚ] Rp := actEquiv equivLeftU2
noncomputable def lT : Rp →ₗ[ℚ] Rp := actEquiv equivLeftT
noncomputable def lTp : Rp →ₗ[ℚ] Rp := actEquiv equivLeftTp
noncomputable def rS : Rp →ₗ[ℚ] Rp := actEquiv equivRightS
noncomputable def rU : Rp →ₗ[ℚ] Rp := actEquiv equivRightU
noncomputable def rU2 : Rp →ₗ[ℚ] Rp := actEquiv equivRightU2
noncomputable def rT : Rp →ₗ[ℚ] Rp := actEquiv equivRightT
noncomputable def rTp : Rp →ₗ[ℚ] Rp := actEquiv equivRightTp

theorem norm_mul_norm_left (G H M : Mat2Z) (hdG : G.det = 1) (hdH : H.det = 1) (hM : 0 < M.det) :
    (G.mul (H.mul M).norm).norm = ((G.mul H).mul M).norm := by
  unfold Mat2Z.norm at *
  by_cases hc : (H.mul M).isCanon
  · simp [hc, Mat2Z.mul_assoc]
  · simp only [hc, ↓reduceIte, Mat2Z.mul_neg, ← Mat2Z.mul_assoc]
    exact Mat2Z.norm_neg_of_det_pos (by rw [Mat2Z.det_mul, Mat2Z.det_mul, hdG, hdH]; linarith)

theorem norm_mul_norm_right (M G H : Mat2Z) (hdG : G.det = 1) (hdH : H.det = 1) (hM : 0 < M.det) :
    ((M.mul G).norm.mul H).norm = (M.mul (G.mul H)).norm := by
  unfold Mat2Z.norm at *
  by_cases hc : (M.mul G).isCanon
  · simp [hc, Mat2Z.mul_assoc]
  · simp only [hc, ↓reduceIte, Mat2Z.neg_mul, Mat2Z.mul_assoc]
    exact Mat2Z.norm_neg_of_det_pos (by rw [Mat2Z.det_mul, Mat2Z.det_mul, hdG, hdH]; linarith)

theorem norm_mul_comm_lr (G H M : Mat2Z) (hdG : G.det = 1) (hdH : H.det = 1) (hM : 0 < M.det) :
    ((G.mul M).norm.mul H).norm = (G.mul (M.mul H).norm).norm := by
  have h1 : ((G.mul M).norm.mul H).norm = ((G.mul M).mul H).norm := by
    unfold Mat2Z.norm at *
    by_cases hc : (G.mul M).isCanon
    · simp [hc]
    · simp only [hc, ↓reduceIte, Mat2Z.neg_mul]
      exact Mat2Z.norm_neg_of_det_pos (by rw [Mat2Z.det_mul, Mat2Z.det_mul, hdG, hdH]; linarith)
  have h2 : (G.mul (M.mul H).norm).norm = (G.mul (M.mul H)).norm := by
    unfold Mat2Z.norm at *
    by_cases hc : (M.mul H).isCanon
    · simp [hc]
    · simp only [hc, ↓reduceIte, Mat2Z.mul_neg]
      exact Mat2Z.norm_neg_of_det_pos (by rw [Mat2Z.det_mul, Mat2Z.det_mul, hdG, hdH]; linarith)
  rw [h1, h2, Mat2Z.mul_assoc]

@[simp] theorem lS_lS (ξ : Rp) : lS (lS ξ) = ξ := by
  ext M; simp only [lS, actEquiv_apply]; congr 1
  exact equivLeftS.left_inv M

@[simp] theorem rS_rS (ξ : Rp) : rS (rS ξ) = ξ := by
  ext M; simp only [rS, actEquiv_apply]; congr 1
  exact equivRightS.left_inv M

@[simp] theorem lU_lU2 (ξ : Rp) : lU (lU2 ξ) = ξ := by
  ext M; simp only [lU, lU2, actEquiv_apply]; congr 1
  exact equivLeftU.right_inv M

@[simp] theorem lU2_lU (ξ : Rp) : lU2 (lU ξ) = ξ := by
  ext M; simp only [lU, lU2, actEquiv_apply]; congr 1
  exact equivLeftU.left_inv M

@[simp] theorem lU_lU (ξ : Rp) : lU (lU ξ) = lU2 ξ := by
  ext M; simp only [lU, lU2, actEquiv_apply]; congr 1; apply Subtype.ext
  change (matU2.mul (matU2.mul M.1).norm).norm = (matU.mul M.1).norm
  rw [norm_mul_norm_left matU2 matU2 M.1 (by decide) (by decide) M.2.1]
  have h : matU2.mul matU2 = matU.neg := by decide
  have hd : 0 < (matU.mul M.1).det := by
    have : matU.det = 1 := by decide
    rw [Mat2Z.det_mul, this, one_mul]; exact M.2.1
  rw [h, Mat2Z.neg_mul, Mat2Z.norm_neg_of_det_pos hd]

@[simp] theorem lU2_lU2 (ξ : Rp) : lU2 (lU2 ξ) = lU ξ := by
  ext M; simp only [lU, lU2, actEquiv_apply]; congr 1; apply Subtype.ext
  change (matU.mul (matU.mul M.1).norm).norm = (matU2.mul M.1).norm
  rw [norm_mul_norm_left matU matU M.1 (by decide) (by decide) M.2.1]
  have h : matU.mul matU = matU2 := by decide
  rw [h]

@[simp] theorem rU_rU2 (ξ : Rp) : rU (rU2 ξ) = ξ := by
  ext M; simp only [rU, rU2, actEquiv_apply]; congr 1
  exact equivRightU.right_inv M

@[simp] theorem rU2_rU (ξ : Rp) : rU2 (rU ξ) = ξ := by
  ext M; simp only [rU, rU2, actEquiv_apply]; congr 1
  exact equivRightU.left_inv M

@[simp] theorem rU_rU (ξ : Rp) : rU (rU ξ) = rU2 ξ := by
  ext M; simp only [rU, rU2, actEquiv_apply]; congr 1; apply Subtype.ext
  change ((M.1.mul matU2).norm.mul matU2).norm = (M.1.mul matU).norm
  rw [norm_mul_norm_right M.1 matU2 matU2 (by decide) (by decide) M.2.1]
  have h : matU2.mul matU2 = matU.neg := by decide
  have hd : 0 < (M.1.mul matU).det := by
    have : matU.det = 1 := by decide
    rw [Mat2Z.det_mul, this, mul_one]; exact M.2.1
  rw [h, Mat2Z.mul_neg, Mat2Z.norm_neg_of_det_pos hd]

@[simp] theorem rU2_rU2 (ξ : Rp) : rU2 (rU2 ξ) = rU ξ := by
  ext M; simp only [rU, rU2, actEquiv_apply]; congr 1; apply Subtype.ext
  change ((M.1.mul matU).norm.mul matU).norm = (M.1.mul matU2).norm
  rw [norm_mul_norm_right M.1 matU matU (by decide) (by decide) M.2.1]
  have h : matU.mul matU = matU2 := by decide
  rw [h]

theorem lT_eq_lU_lS (ξ : Rp) : lT ξ = lU (lS ξ) := by
  ext M; simp only [lT, lU, lS, actEquiv_apply]; congr 1; apply Subtype.ext
  change (matTinv.mul M.1).norm = (matS.mul (matU2.mul M.1).norm).norm
  rw [norm_mul_norm_left matS matU2 M.1 (by decide) (by decide) M.2.1]
  have h : matS.mul matU2 = matTinv.neg := by decide
  have hd : 0 < (matTinv.mul M.1).det := by
    have : matTinv.det = 1 := by decide
    rw [Mat2Z.det_mul, this, one_mul]; exact M.2.1
  rw [h, Mat2Z.neg_mul, Mat2Z.norm_neg_of_det_pos hd]

theorem lTp_eq_lU2_lS (ξ : Rp) : lTp ξ = lU2 (lS ξ) := by
  ext M; simp only [lTp, lU2, lS, actEquiv_apply]; congr 1; apply Subtype.ext
  change (matTpinv.mul M.1).norm = (matS.mul (matU.mul M.1).norm).norm
  rw [norm_mul_norm_left matS matU M.1 (by decide) (by decide) M.2.1]
  have h : matS.mul matU = matTpinv.neg := by decide
  have hd : 0 < (matTpinv.mul M.1).det := by
    have : matTpinv.det = 1 := by decide
    rw [Mat2Z.det_mul, this, one_mul]; exact M.2.1
  rw [h, Mat2Z.neg_mul, Mat2Z.norm_neg_of_det_pos hd]

theorem rT_eq_rU_rS (ξ : Rp) : rT ξ = rS (rU ξ) := by
  ext M; simp only [rT, rU, rS, actEquiv_apply]; congr 1; apply Subtype.ext
  change (M.1.mul matTinv).norm = ((M.1.mul matS).norm.mul matU2).norm
  rw [norm_mul_norm_right M.1 matS matU2 (by decide) (by decide) M.2.1]
  have h : matS.mul matU2 = matTinv.neg := by decide
  have hd : 0 < (M.1.mul matTinv).det := by
    have : matTinv.det = 1 := by decide
    rw [Mat2Z.det_mul, this, mul_one]; exact M.2.1
  rw [h, Mat2Z.mul_neg, Mat2Z.norm_neg_of_det_pos hd]

theorem rTp_eq_rU2_rS (ξ : Rp) : rTp ξ = rS (rU2 ξ) := by
  ext M; simp only [rTp, rU2, rS, actEquiv_apply]; congr 1; apply Subtype.ext
  change (M.1.mul matTpinv).norm = ((M.1.mul matS).norm.mul matU).norm
  rw [norm_mul_norm_right M.1 matS matU (by decide) (by decide) M.2.1]
  have h : matS.mul matU = matTpinv.neg := by decide
  have hd : 0 < (M.1.mul matTpinv).det := by
    have : matTpinv.det = 1 := by decide
    rw [Mat2Z.det_mul, this, mul_one]; exact M.2.1
  rw [h, Mat2Z.mul_neg, Mat2Z.norm_neg_of_det_pos hd]

theorem lAct_comm_rAct_S_S (ξ : Rp) : lS (rS ξ) = rS (lS ξ) := by
  ext M; simp only [lS, rS, actEquiv_apply]; congr 1; apply Subtype.ext
  exact norm_mul_comm_lr matS matS M.1 (by decide) (by decide) M.2.1

theorem lU_comm_rS (ξ : Rp) : lU (rS ξ) = rS (lU ξ) := by
  ext M; simp only [lU, rS, actEquiv_apply]; congr 1; apply Subtype.ext
  exact norm_mul_comm_lr matU2 matS M.1 (by decide) (by decide) M.2.1

theorem lU2_comm_rS (ξ : Rp) : lU2 (rS ξ) = rS (lU2 ξ) := by
  ext M; simp only [lU2, rS, actEquiv_apply]; congr 1; apply Subtype.ext
  exact norm_mul_comm_lr matU matS M.1 (by decide) (by decide) M.2.1

theorem lS_comm_rU (ξ : Rp) : lS (rU ξ) = rU (lS ξ) := by
  ext M; simp only [lS, rU, actEquiv_apply]; congr 1; apply Subtype.ext
  exact norm_mul_comm_lr matS matU2 M.1 (by decide) (by decide) M.2.1

theorem lS_comm_rU2 (ξ : Rp) : lS (rU2 ξ) = rU2 (lS ξ) := by
  ext M; simp only [lS, rU2, actEquiv_apply]; congr 1; apply Subtype.ext
  exact norm_mul_comm_lr matS matU M.1 (by decide) (by decide) M.2.1

/-! ### Explicit integer weights `12 · w(M)` for Popa–Zagier cones `(12)`, `(13)`, `(14)` -/

def w12Chain (x y z : ℤ) : ℤ :=
  if x ≤ y ∧ y ≤ z then
    if x = y ∧ y = z then 2 else if x = y ∨ y = z then 6 else 12
  else 0

def w12Indep (x₁ y₁ x₂ y₂ : ℤ) : ℤ :=
  if x₁ ≤ y₁ ∧ x₂ ≤ y₂ then
    if x₁ = y₁ ∧ x₂ = y₂ then 3 else if x₁ = y₁ ∨ x₂ = y₂ then 6 else 12
  else 0

def w12E (M : Mat2Z) : ℤ :=
  if M.b < 0 ∧ 0 < M.c ∧ 0 ≤ M.a - M.d ∧ M.a - M.d ≤ -M.b ∧ M.a - M.d ≤ M.c then
    if M.a - M.d = -M.b ∧ M.a - M.d = M.c then 4
    else if 0 = M.a - M.d ∨ M.a - M.d = -M.b ∨ M.a - M.d = M.c then 6
    else 12
  else 0

def w12H (M : Mat2Z) : ℤ :=
  if M.c = 0 ∧ 0 < M.a then w12Chain (M.a - M.d) (-M.b) M.c else 0

def w12X (M : Mat2Z) : ℤ :=
  if M.b < 0 ∧ 0 < M.d then w12Indep 0 (M.a - M.d) (-M.b) M.c else 0

def w12Y (M : Mat2Z) : ℤ :=
  if 0 < M.c ∧ M.c < M.a then w12Chain (M.a - M.d) (-M.b) M.c else 0

def w12Z (M : Mat2Z) : ℤ :=
  if 0 < M.a ∧ 0 < M.c then w12Chain (M.a - M.d) M.c (-M.b) else 0

def w12T1 (M : Mat2Z) : ℤ :=
  if 0 ≤ M.c ∧ M.c < M.a then w12Chain (M.a - M.d) (-M.b) M.c else 0

def w12T2 (M : Mat2Z) : ℤ :=
  if M.b < M.d ∧ M.d ≤ 0 then w12Chain (-M.b) (M.a - M.d) M.c else 0

def w12T3 (M : Mat2Z) : ℤ :=
  if M.a ≤ 0 ∧ 0 < M.c ∧ 0 ≤ M.a - M.d ∧ M.a - M.d ≤ M.c ∧ M.c ≤ -M.b then
    if M.a - M.d = M.c ∧ M.c = -M.b then 2
    else if 0 = M.a - M.d ∧ M.c = -M.b then 3
    else if 0 = M.a - M.d ∨ M.a - M.d = M.c ∨ M.c = -M.b then 6
    else 12
  else 0

def w12T4 (M : Mat2Z) : ℤ :=
  if M.d ≤ 0 ∧ 0 < -M.b ∧ 0 ≤ M.a - M.d ∧ M.a - M.d ≤ -M.b ∧ -M.b ≤ M.c then
    if M.a - M.d = -M.b ∧ -M.b = M.c then 2
    else if 0 = M.a - M.d ∧ -M.b = M.c then 3
    else if 0 = M.a - M.d ∨ M.a - M.d = -M.b ∨ -M.b = M.c then 6
    else 12
  else 0

def w12F (M : Mat2Z) : ℤ :=
  if M.d ≤ M.b ∧ M.b < 0 ∧ 0 < M.c ∧ 0 ≤ M.a - M.d ∧ M.a - M.d ≤ M.c ∧ M.a - M.d ≤ -M.b then
    if M.a - M.d = M.c ∧ M.a - M.d = -M.b then 4
    else if 0 = M.a - M.d ∨ M.a - M.d = M.c ∨ M.a - M.d = -M.b then 6
    else 12
  else 0

def w12G (M : Mat2Z) : ℤ :=
  if M.a ≤ 0 ∧ M.b < 0 ∧ 0 < M.c ∧ 0 ≤ M.a - M.d ∧ M.a - M.d ≤ M.c ∧ M.a - M.d ≤ -M.b ∧
      M.a ≤ -M.b - M.c then
    if (M.a - M.d = M.c ∧ M.c = -M.b) ∨ (M.a = M.d ∧ M.d = -M.b - M.c) then 3
    else if 0 = M.a - M.d ∨ M.a - M.d = M.c ∨ M.a - M.d = -M.b ∨ M.a = -M.b - M.c then 6
    else 12
  else 0

def w12Corner (M : Mat2Z) : ℤ :=
  if M.d ≤ 0 ∧ 0 < M.a ∧ M.a - M.d = M.c ∧ M.c = -M.b then 1 else 0

/-- Unweighted `12 · T̃` (all boundary equalities given full weight `1` instead of `1/2, 1/4, 1/6`, for G31). -/
def w12TtildeUnweighted (M : Mat2Z) : ℤ :=
  (if 0 ≤ M.c ∧ M.c < M.a ∧ M.a - M.d ≤ -M.b ∧ -M.b ≤ M.c then 12 else 0) -
  (if M.b < M.d ∧ M.d ≤ 0 ∧ -M.b ≤ M.a - M.d ∧ M.a - M.d ≤ M.c then 12 else 0) -
  (if M.a ≤ 0 ∧ 0 < M.c ∧ 0 ≤ M.a - M.d ∧ M.a - M.d ≤ M.c ∧ M.c ≤ -M.b then 12 else 0) -
  (if M.d ≤ 0 ∧ 0 < -M.b ∧ 0 ≤ M.a - M.d ∧ M.a - M.d ≤ -M.b ∧ -M.b ≤ M.c then 12 else 0)

private theorem ite_ne_zero_imp {P : Prop} [Decidable P] {x : ℤ} (h : (if P then x else 0) ≠ 0) : P := by
  by_contra hn
  rw [ifNeg hn] at h
  exact h rfl

/-- Finite box `|a|, |b|, |c|, |d| ≤ 2n` of canonical determinant-`n` matrices (`n ≥ 1`). -/
def canonBox (n : ℕ) : Finset CanonMat :=
  if hn : 0 < n then
    let I := Finset.Icc (-(2 * (n : ℤ))) (2 * (n : ℤ))
    ((I ×ˢ I ×ˢ I ×ˢ I).filter (fun q : ℤ × ℤ × ℤ × ℤ ↦
      let M : Mat2Z := ⟨q.1, q.2.1, q.2.2.1, q.2.2.2⟩
      M.det = (n : ℤ) ∧ M.isCanon)).attach.map
      ⟨fun x ↦ ⟨⟨x.1.1, x.1.2.1, x.1.2.2.1, x.1.2.2.2⟩, by
          have hx := (Finset.mem_filter.mp x.2).2
          exact ⟨by rw [hx.1]; exact_mod_cast hn, hx.2⟩⟩,
       fun x y h ↦ by
          rcases x with ⟨⟨a1, b1, c1, d1⟩, hx⟩
          rcases y with ⟨⟨a2, b2, c2, d2⟩, hy⟩
          have hm := congrArg Subtype.val h
          dsimp at hm
          cases hm
          rfl⟩
  else ∅

theorem mem_canonBox_iff {n : ℕ} (hn : 0 < n) (M : CanonMat) :
    M ∈ canonBox n ↔
      M.1.det = (n : ℤ) ∧
      |M.1.a| ≤ 2 * (n : ℤ) ∧ |M.1.b| ≤ 2 * (n : ℤ) ∧
      |M.1.c| ≤ 2 * (n : ℤ) ∧ |M.1.d| ≤ 2 * (n : ℤ) := by
  unfold canonBox
  simp only [hn, ↓reduceDIte]
  constructor
  · intro hM
    rcases Finset.mem_map.mp hM with ⟨⟨⟨a, b, c, d⟩, hx⟩, _, hEq⟩
    have hm : M.1 = ⟨a, b, c, d⟩ := (congrArg Subtype.val hEq).symm
    rw [hm]
    rcases Finset.mem_filter.mp hx with ⟨hI, hdet, _⟩
    simp only [Finset.mem_product, Finset.mem_Icc] at hI
    refine ⟨hdet, ?_, ?_, ?_, ?_⟩ <;> dsimp <;> rw [abs_le] <;> omega
  · rintro ⟨hdet, ha, hb, hc, hd⟩
    rw [abs_le] at ha hb hc hd
    have hmem : (M.1.a, M.1.b, M.1.c, M.1.d) ∈
        ((Finset.Icc (-(2 * (n : ℤ))) (2 * (n : ℤ)) ×ˢ
          Finset.Icc (-(2 * (n : ℤ))) (2 * (n : ℤ)) ×ˢ
          Finset.Icc (-(2 * (n : ℤ))) (2 * (n : ℤ)) ×ˢ
          Finset.Icc (-(2 * (n : ℤ))) (2 * (n : ℤ))).filter (fun q : ℤ × ℤ × ℤ × ℤ ↦
            (⟨q.1, q.2.1, q.2.2.1, q.2.2.2⟩ : Mat2Z).det = (n : ℤ) ∧
            (⟨q.1, q.2.1, q.2.2.1, q.2.2.2⟩ : Mat2Z).isCanon)) := by
      rw [Finset.mem_filter]
      refine ⟨?_, hdet, M.2.2⟩
      simp only [Finset.mem_product, Finset.mem_Icc]
      omega
    refine Finset.mem_map.mpr ⟨⟨(M.1.a, M.1.b, M.1.c, M.1.d), hmem⟩, Finset.mem_attach _ _, ?_⟩
    ext <;> rfl

/-- Build an element of `Rp` supported on `canonBox n` from a `12×`-scaled integer weight. -/
noncomputable def mkCone (w12 : Mat2Z → ℤ) (n : ℕ) : Rp :=
  ∑ M ∈ canonBox n, Finsupp.single M ((w12 M.1 : ℚ) / 12)

theorem mkCone_apply_raw (w12 : Mat2Z → ℤ) (n : ℕ) (M : CanonMat) :
    mkCone w12 n M = if M ∈ canonBox n then (w12 M.1 : ℚ) / 12 else 0 := by
  unfold mkCone
  rw [Finsupp.finsetSum_apply]
  by_cases hM : M ∈ canonBox n
  · rw [ifPos hM, Finset.sum_eq_single M]
    · simp
    · intro B _ hBM; simp [Finsupp.single_eq_of_ne (Ne.symm hBM)]
    · intro hnot; exact False.elim (hnot hM)
  · rw [ifNeg hM]
    refine Finset.sum_eq_zero fun B hB ↦ ?_
    have hne : B ≠ M := fun h ↦ hM (h ▸ hB)
    simp [Finsupp.single_eq_of_ne (Ne.symm hne)]

private def inBox (n : ℕ) (M : Mat2Z) : Prop :=
  |M.a| ≤ 2 * (n : ℤ) ∧ |M.b| ≤ 2 * (n : ℤ) ∧ |M.c| ≤ 2 * (n : ℤ) ∧ |M.d| ≤ 2 * (n : ℤ)

private theorem mkCone_apply {w12 : Mat2Z → ℤ} {n : ℕ} (hn : 0 < n)
    (hbox : ∀ M : CanonMat, M.1.det = (n : ℤ) → w12 M.1 ≠ 0 → inBox n M.1) (M : CanonMat) :
    mkCone w12 n M = if M.1.det = (n : ℤ) then (w12 M.1 : ℚ) / 12 else 0 := by
  rw [mkCone_apply_raw]
  by_cases hM : M ∈ canonBox n
  · have hdet := ((mem_canonBox_iff hn M).mp hM).1
    rw [ifPos hM, ifPos hdet]
  · rw [ifNeg hM]
    by_cases hdet : M.1.det = (n : ℤ)
    · rw [ifPos hdet]
      have hw : w12 M.1 = 0 := by
        by_contra hnz
        have hb := hbox M hdet hnz
        unfold inBox at hb
        exact hM ((mem_canonBox_iff hn M).mpr ⟨hdet, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2⟩)
      simp [hw]
    · rw [ifNeg hdet]

/-! ### Finite-support box bounds `|a|, |b|, |c|, |d| ≤ 2n` for every cone -/

private theorem box_of_E {n : ℕ} (M : CanonMat) (hd : M.1.det = (n : ℤ)) (hw : w12E M.1 ≠ 0) :
    inBox n M.1 := by
  have hn : 0 < (n : ℤ) := by rw [← hd]; exact M.2.1
  unfold w12E at hw
  rcases ite_ne_zero_imp hw with ⟨hb, hc, had0, hadb, hadc⟩
  have hdet : M.1.a * M.1.d - M.1.b * M.1.c = (n : ℤ) := hd
  have hsq : (M.1.a - M.1.d) ^ 2 ≤ (-M.1.b) * M.1.c := by nlinarith
  have htr : (M.1.a + M.1.d) ^ 2 + 3 * ((-M.1.b) * M.1.c) ≤ 4 * (n : ℤ) := by nlinarith
  have hbc : (-M.1.b) * M.1.c ≤ 2 * (n : ℤ) := by nlinarith
  have hb_le : -M.1.b ≤ 2 * (n : ℤ) := by nlinarith
  have hc_le : M.1.c ≤ 2 * (n : ℤ) := by nlinarith
  have htr_le : |M.1.a + M.1.d| ≤ 2 * (n : ℤ) := by
    rw [abs_le]; constructor <;> nlinarith
  rw [abs_le] at htr_le
  unfold inBox
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [abs_le] <;> omega

private theorem box_of_T1 {n : ℕ} (M : CanonMat) (hd : M.1.det = (n : ℤ)) (hw : w12T1 M.1 ≠ 0) :
    inBox n M.1 := by
  have hn : 0 < (n : ℤ) := by rw [← hd]; exact M.2.1
  unfold w12T1 at hw
  have h1 := ite_ne_zero_imp hw
  rw [ifPos h1] at hw
  unfold w12Chain at hw
  rcases h1 with ⟨hc0, hca⟩
  rcases ite_ne_zero_imp hw with ⟨hadb, hbc⟩
  have hdet : M.1.a * M.1.d - M.1.b * M.1.c = (n : ℤ) := hd
  rcases eq_or_lt_of_le hc0 with hc_eq | hc_pos
  · have had : M.1.a * M.1.d = (n : ℤ) := by nlinarith
    have hd_pos : 1 ≤ M.1.d := by nlinarith
    have ha_le : M.1.a ≤ (n : ℤ) := by nlinarith
    have hd_le : M.1.d ≤ (n : ℤ) := by nlinarith
    unfold inBox; refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [abs_le] <;> omega
  · have hid : (M.1.a - M.1.c) * M.1.d + M.1.c * (M.1.d - M.1.b) = (n : ℤ) := by nlinarith
    have hd_pos : 1 ≤ M.1.d := by omega
    have hdb_pos : 2 ≤ M.1.d - M.1.b := by omega
    have hd_le : M.1.d ≤ (n : ℤ) := by nlinarith
    have hdb_le : M.1.d - M.1.b ≤ (n : ℤ) := by nlinarith
    have hc_le : M.1.c ≤ (n : ℤ) := by nlinarith
    unfold inBox; refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [abs_le] <;> omega

private theorem box_of_H {n : ℕ} (M : CanonMat) (hd : M.1.det = (n : ℤ)) (hw : w12H M.1 ≠ 0) :
    inBox n M.1 := by
  refine box_of_T1 M hd ?_
  unfold w12H at hw
  have h := ite_ne_zero_imp hw
  rw [ifPos h] at hw
  unfold w12T1
  rw [ifPos ⟨by omega, by omega⟩]
  exact hw

private theorem box_of_Y {n : ℕ} (M : CanonMat) (hd : M.1.det = (n : ℤ)) (hw : w12Y M.1 ≠ 0) :
    inBox n M.1 := by
  refine box_of_T1 M hd ?_
  unfold w12Y at hw
  have h := ite_ne_zero_imp hw
  rw [ifPos h] at hw
  unfold w12T1
  rw [ifPos ⟨by omega, h.2⟩]
  exact hw

private theorem box_of_X {n : ℕ} (M : CanonMat) (hd : M.1.det = (n : ℤ)) (hw : w12X M.1 ≠ 0) :
    inBox n M.1 := by
  have hn : 0 < (n : ℤ) := by rw [← hd]; exact M.2.1
  unfold w12X at hw
  have h1 := ite_ne_zero_imp hw
  rw [ifPos h1] at hw
  unfold w12Indep at hw
  rcases h1 with ⟨hb0, hd0⟩
  rcases ite_ne_zero_imp hw with ⟨had0, hbc⟩
  have hdet0 : M.1.a * M.1.d - M.1.b * M.1.c = (n : ℤ) := hd
  have hdet : M.1.a * M.1.d + (-M.1.b) * M.1.c = (n : ℤ) := by nlinarith
  have ha_le : M.1.a ≤ (n : ℤ) := by nlinarith
  have hc_le : M.1.c ≤ (n : ℤ) := by nlinarith
  unfold inBox; refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [abs_le] <;> omega

private theorem box_of_Z {n : ℕ} (M : CanonMat) (hd : M.1.det = (n : ℤ)) (hw : w12Z M.1 ≠ 0) :
    inBox n M.1 := by
  have hn : 0 < (n : ℤ) := by rw [← hd]; exact M.2.1
  unfold w12Z at hw
  have h1 := ite_ne_zero_imp hw
  rw [ifPos h1] at hw
  unfold w12Chain at hw
  rcases h1 with ⟨ha0, hc0⟩
  rcases ite_ne_zero_imp hw with ⟨hadc, hcb⟩
  have hdet : M.1.a * M.1.d - M.1.b * M.1.c = (n : ℤ) := hd
  have hid : 4 * M.1.a * (M.1.d - M.1.a + M.1.c) + 4 * M.1.c * (-M.1.b - M.1.c) +
      (2 * M.1.a - M.1.c) ^ 2 + 3 * M.1.c ^ 2 = 4 * (n : ℤ) := by nlinarith
  have hid2 : 4 * M.1.a * (M.1.d - M.1.a + M.1.c) + 4 * M.1.c * (-M.1.b - M.1.c) +
      (M.1.a - 2 * M.1.c) ^ 2 + 3 * M.1.a ^ 2 = 4 * (n : ℤ) := by nlinarith
  have h1_nn : 0 ≤ M.1.a * (M.1.d - M.1.a + M.1.c) := by nlinarith
  have h2_nn : 0 ≤ M.1.c * (-M.1.b - M.1.c) := by nlinarith
  have hc_le : M.1.c ≤ (n : ℤ) := by nlinarith
  have ha_le : M.1.a ≤ (n : ℤ) := by nlinarith
  have hb_le : -M.1.b - M.1.c ≤ (n : ℤ) := by nlinarith
  have hd_le : M.1.d - M.1.a + M.1.c ≤ (n : ℤ) := by nlinarith
  unfold inBox; refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [abs_le] <;> omega

private theorem box_of_T2 {n : ℕ} (M : CanonMat) (hd : M.1.det = (n : ℤ)) (hw : w12T2 M.1 ≠ 0) :
    inBox n M.1 := by
  have hn : 0 < (n : ℤ) := by rw [← hd]; exact M.2.1
  unfold w12T2 at hw
  have h1 := ite_ne_zero_imp hw
  rw [ifPos h1] at hw
  unfold w12Chain at hw
  rcases h1 with ⟨hbd, hd0⟩
  rcases ite_ne_zero_imp hw with ⟨hbad, hadc⟩
  have hdet : M.1.a * M.1.d - M.1.b * M.1.c = (n : ℤ) := hd
  have hid : (-M.1.b + M.1.d) * M.1.c + (-M.1.d) * (M.1.c - M.1.a) = (n : ℤ) := by nlinarith
  have hnn1 : 0 ≤ (-M.1.d) * (M.1.c - M.1.a) := by nlinarith
  have hc_le : M.1.c ≤ (n : ℤ) := by nlinarith
  have hbd_le : -M.1.b + M.1.d ≤ (n : ℤ) := by nlinarith
  have hd_sq : (-M.1.d) ^ 2 ≤ (n : ℤ) := by nlinarith
  have hd_le : -M.1.d ≤ (n : ℤ) := by nlinarith
  unfold inBox; refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [abs_le] <;> omega

private theorem box_of_T3 {n : ℕ} (M : CanonMat) (hd : M.1.det = (n : ℤ)) (hw : w12T3 M.1 ≠ 0) :
    inBox n M.1 := by
  have hn : 0 < (n : ℤ) := by rw [← hd]; exact M.2.1
  unfold w12T3 at hw
  rcases ite_ne_zero_imp hw with ⟨ha0, hc0, had0, hadc, hcb⟩
  have hdet0 : M.1.a * M.1.d - M.1.b * M.1.c = (n : ℤ) := hd
  have hdet : (-M.1.a) * (-M.1.d) + (-M.1.b) * M.1.c = (n : ℤ) := by nlinarith
  have hnn : 0 ≤ (-M.1.a) * (-M.1.d) := by nlinarith
  have hb_le : -M.1.b ≤ (n : ℤ) := by nlinarith
  have hd_le : -M.1.d ≤ 2 * (n : ℤ) := by
    rcases eq_or_lt_of_le ha0 with ha_eq | ha_neg
    · omega
    · nlinarith
  unfold inBox; refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [abs_le] <;> omega

private theorem box_of_T4 {n : ℕ} (M : CanonMat) (hd : M.1.det = (n : ℤ)) (hw : w12T4 M.1 ≠ 0) :
    inBox n M.1 := by
  have hn : 0 < (n : ℤ) := by rw [← hd]; exact M.2.1
  unfold w12T4 at hw
  rcases ite_ne_zero_imp hw with ⟨hd0, hb0, had0, hadb, hbc⟩
  have hdet0 : M.1.a * M.1.d - M.1.b * M.1.c = (n : ℤ) := hd
  have hdet : M.1.a * M.1.d + (-M.1.b) * M.1.c = (n : ℤ) := by nlinarith
  rcases le_or_gt M.1.a 0 with ha_nonpos | ha_pos
  · have hnn : 0 ≤ M.1.a * M.1.d := by nlinarith
    have hb_le : -M.1.b ≤ (n : ℤ) := by nlinarith
    have hc_le : M.1.c ≤ (n : ℤ) := by nlinarith
    have hd_le : -M.1.d ≤ 2 * (n : ℤ) := by
      rcases eq_or_lt_of_le ha_nonpos with ha_eq | ha_neg
      · omega
      · nlinarith
    unfold inBox; refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [abs_le] <;> omega
  · have hsum : M.1.a + (-M.1.d) ≤ -M.1.b := by omega
    have hsq1 : 4 * M.1.a * (-M.1.d) ≤ (M.1.a + (-M.1.d)) ^ 2 := by
      nlinarith [sq_nonneg (M.1.a - (-M.1.d))]
    have h4 : 4 * M.1.a * (-M.1.d) ≤ (-M.1.b) ^ 2 := by nlinarith
    have hbc_ge : (-M.1.b) ^ 2 ≤ (-M.1.b) * M.1.c := by nlinarith
    have h3 : 3 * ((-M.1.b) * M.1.c) ≤ 4 * (n : ℤ) := by nlinarith
    have hc_le : M.1.c ≤ 2 * (n : ℤ) := by nlinarith
    unfold inBox; refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [abs_le] <;> omega

private theorem box_of_F {n : ℕ} (M : CanonMat) (hd : M.1.det = (n : ℤ)) (hw : w12F M.1 ≠ 0) :
    inBox n M.1 := by
  refine box_of_E M hd ?_
  unfold w12F at hw
  rcases ite_ne_zero_imp hw with ⟨_, hb0, hc0, had0, hadc, hadb⟩
  unfold w12E
  rw [ifPos ⟨hb0, hc0, had0, hadb, hadc⟩]
  split_ifs <;> omega

private theorem box_of_G {n : ℕ} (M : CanonMat) (hd : M.1.det = (n : ℤ)) (hw : w12G M.1 ≠ 0) :
    inBox n M.1 := by
  have hn : 0 < (n : ℤ) := by rw [← hd]; exact M.2.1
  unfold w12G at hw
  rcases ite_ne_zero_imp hw with ⟨ha0, hb0, hc0, had0, hadc, _, _⟩
  have hdet0 : M.1.a * M.1.d - M.1.b * M.1.c = (n : ℤ) := hd
  have hdet : (-M.1.a) * (-M.1.d) + (-M.1.b) * M.1.c = (n : ℤ) := by nlinarith
  have hnn : 0 ≤ (-M.1.a) * (-M.1.d) := by nlinarith
  have hb_le : -M.1.b ≤ (n : ℤ) := by nlinarith
  have hc_le : M.1.c ≤ (n : ℤ) := by nlinarith
  have hd_le : -M.1.d ≤ 2 * (n : ℤ) := by
    rcases eq_or_lt_of_le ha0 with ha_eq | ha_neg
    · omega
    · nlinarith
  unfold inBox; refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [abs_le] <;> omega

private theorem box_of_Corner {n : ℕ} (M : CanonMat) (hd : M.1.det = (n : ℤ)) (hw : w12Corner M.1 ≠ 0) :
    inBox n M.1 := by
  have hn : 0 < (n : ℤ) := by rw [← hd]; exact M.2.1
  unfold w12Corner at hw
  rcases ite_ne_zero_imp hw with ⟨hd0, ha0, hadc, hcb⟩
  have hdet0 : M.1.a * M.1.d - M.1.b * M.1.c = (n : ℤ) := hd
  have hdet : M.1.a ^ 2 + (-M.1.a) * M.1.d + M.1.d ^ 2 = (n : ℤ) := by nlinarith
  have hnn : 0 ≤ (-M.1.a) * M.1.d := by nlinarith
  have ha_le : M.1.a ≤ (n : ℤ) := by nlinarith
  have hd_le : -M.1.d ≤ (n : ℤ) := by nlinarith
  unfold inBox; refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [abs_le] <;> omega

/-- **PZ1.** Popa–Zagier boundary-weighted cones `E_n, H_n, X_n, Y_n, Z_n, T_{1..4,n}, F_n, G_n, corner_n` and `pzTtilde n`. -/
noncomputable def pzE (n : ℕ) : Rp := mkCone w12E n
noncomputable def pzH (n : ℕ) : Rp := mkCone w12H n
noncomputable def pzX (n : ℕ) : Rp := mkCone w12X n
noncomputable def pzY (n : ℕ) : Rp := mkCone w12Y n
noncomputable def pzZ (n : ℕ) : Rp := mkCone w12Z n
noncomputable def pzT1 (n : ℕ) : Rp := mkCone w12T1 n
noncomputable def pzT2 (n : ℕ) : Rp := mkCone w12T2 n
noncomputable def pzT3 (n : ℕ) : Rp := mkCone w12T3 n
noncomputable def pzT4 (n : ℕ) : Rp := mkCone w12T4 n
noncomputable def pzF (n : ℕ) : Rp := mkCone w12F n
noncomputable def pzG (n : ℕ) : Rp := mkCone w12G n
noncomputable def pzCorner (n : ℕ) : Rp := mkCone w12Corner n
noncomputable def pzTtilde (n : ℕ) : Rp := pzT1 n - pzT2 n - pzT3 n - pzT4 n
noncomputable def pzTtildeUnweighted (n : ℕ) : Rp := mkCone w12TtildeUnweighted n

theorem pzE_apply {n : ℕ} (hn : 0 < n) (M : CanonMat) :
    pzE n M = if M.1.det = (n : ℤ) then (w12E M.1 : ℚ) / 12 else 0 := mkCone_apply hn box_of_E M
theorem pzH_apply {n : ℕ} (hn : 0 < n) (M : CanonMat) :
    pzH n M = if M.1.det = (n : ℤ) then (w12H M.1 : ℚ) / 12 else 0 := mkCone_apply hn box_of_H M
theorem pzX_apply {n : ℕ} (hn : 0 < n) (M : CanonMat) :
    pzX n M = if M.1.det = (n : ℤ) then (w12X M.1 : ℚ) / 12 else 0 := mkCone_apply hn box_of_X M
theorem pzY_apply {n : ℕ} (hn : 0 < n) (M : CanonMat) :
    pzY n M = if M.1.det = (n : ℤ) then (w12Y M.1 : ℚ) / 12 else 0 := mkCone_apply hn box_of_Y M
theorem pzZ_apply {n : ℕ} (hn : 0 < n) (M : CanonMat) :
    pzZ n M = if M.1.det = (n : ℤ) then (w12Z M.1 : ℚ) / 12 else 0 := mkCone_apply hn box_of_Z M
theorem pzT1_apply {n : ℕ} (hn : 0 < n) (M : CanonMat) :
    pzT1 n M = if M.1.det = (n : ℤ) then (w12T1 M.1 : ℚ) / 12 else 0 := mkCone_apply hn box_of_T1 M
theorem pzT2_apply {n : ℕ} (hn : 0 < n) (M : CanonMat) :
    pzT2 n M = if M.1.det = (n : ℤ) then (w12T2 M.1 : ℚ) / 12 else 0 := mkCone_apply hn box_of_T2 M
theorem pzT3_apply {n : ℕ} (hn : 0 < n) (M : CanonMat) :
    pzT3 n M = if M.1.det = (n : ℤ) then (w12T3 M.1 : ℚ) / 12 else 0 := mkCone_apply hn box_of_T3 M
theorem pzT4_apply {n : ℕ} (hn : 0 < n) (M : CanonMat) :
    pzT4 n M = if M.1.det = (n : ℤ) then (w12T4 M.1 : ℚ) / 12 else 0 := mkCone_apply hn box_of_T4 M
theorem pzF_apply {n : ℕ} (hn : 0 < n) (M : CanonMat) :
    pzF n M = if M.1.det = (n : ℤ) then (w12F M.1 : ℚ) / 12 else 0 := mkCone_apply hn box_of_F M
theorem pzG_apply {n : ℕ} (hn : 0 < n) (M : CanonMat) :
    pzG n M = if M.1.det = (n : ℤ) then (w12G M.1 : ℚ) / 12 else 0 := mkCone_apply hn box_of_G M
theorem pzCorner_apply {n : ℕ} (hn : 0 < n) (M : CanonMat) :
    pzCorner n M = if M.1.det = (n : ℤ) then (w12Corner M.1 : ℚ) / 12 else 0 := mkCone_apply hn box_of_Corner M

/-! ### PZ2: Nine 1-vs-1 cone transforms, Lemma 5 (`(12) = (13)`), and Theorem 4(a),(b) -/

private def rhsSXS (M : Mat2Z) : ℤ :=
  if 0 < M.a ∧ 0 < M.c then w12Indep (M.a - M.d) 0 M.c (-M.b) else 0

private def rhsU2YU (M : Mat2Z) : ℤ :=
  if M.b < 0 ∧ 0 < M.d then w12Chain (-M.b) M.c (M.a - M.d) else 0

private def rhsU2ZU (M : Mat2Z) : ℤ :=
  if M.b < 0 ∧ M.b < M.d then w12Chain (-M.b) (M.a - M.d) M.c else 0

private def rhsT1S (M : Mat2Z) : ℤ :=
  if M.b < M.d ∧ M.d ≤ 0 then w12Chain M.d M.a (M.b + M.c) else 0

private def rhsUFS (M : Mat2Z) : ℤ :=
  if M.a ≤ 0 ∧ 0 < M.c ∧ M.b < M.d ∧ M.d ≤ M.a ∧ M.a ≤ M.c + M.d ∧ M.b + M.c ≤ M.a then
    if M.d = M.a ∧ M.b + M.c = M.a then 4
    else if M.d = M.a ∨ M.a = M.c + M.d ∨ M.b + M.c = M.a then 6
    else 12
  else 0

private def rhsU2F (M : Mat2Z) : ℤ :=
  if M.b < M.d ∧ M.d ≤ 0 ∧ 0 < M.a ∧ M.a - M.d ≤ M.c ∧ -M.b ≤ M.c ∧ M.c ≤ M.a - M.b then
    if M.a - M.d = M.c ∧ -M.b = M.c then 4
    else if M.a - M.d = M.c ∨ -M.b = M.c ∨ M.c = M.a - M.b then 6
    else 12
  else 0

private def rhsSGU (M : Mat2Z) : ℤ :=
  if -M.c < M.d ∧ M.d ≤ 0 ∧ 0 < -M.b ∧ 0 ≤ M.a - M.d ∧ M.a - M.d ≤ -M.b ∧ -M.b ≤ M.c ∧
      -M.b - M.c ≤ M.a then
    if (M.a - M.d = -M.b ∧ -M.b = M.c) ∨ (M.a = M.d ∧ -M.b - M.c = M.a) then 3
    else if 0 = M.a - M.d ∨ M.a - M.d = -M.b ∨ -M.b = M.c ∨ -M.b - M.c = M.a then 6
    else 12
  else 0

private def rhsCornerU (M : Mat2Z) : ℤ :=
  if M.a ≤ 0 ∧ 0 < M.c ∧ M.a - M.d = M.c ∧ M.c = -M.b then 1 else 0

private theorem symm_val_rS (M : CanonMat) :
    (equivRightS.symm M).1 = (Mat2Z.mk M.1.b (-M.1.a) M.1.d (-M.1.c)).norm := by
  change (M.1.mul matS).norm = _; congr 1; ext <;> simp [matS, Mat2Z.mul]

private theorem symm_val_lU2 (M : CanonMat) :
    (equivLeftU2.symm M).1 = (Mat2Z.mk (M.1.a - M.1.c) (M.1.b - M.1.d) M.1.a M.1.b).norm := by
  change (matU.mul M.1).norm = _; congr 1; ext <;> simp [matU, Mat2Z.mul] <;> ring

private theorem symm_val_rU (M : CanonMat) :
    (equivRightU.symm M).1 = (Mat2Z.mk M.1.b (-M.1.a - M.1.b) M.1.d (-M.1.c - M.1.d)).norm := by
  change (M.1.mul matU2).norm = _; congr 1; ext <;> simp [matU2, Mat2Z.mul] <;> ring

private theorem symm_val_lS_rS (M : CanonMat) :
    (equivRightS.symm (equivLeftS.symm M)).1 = (Mat2Z.mk (-M.1.d) M.1.c M.1.b (-M.1.a)).norm := by
  change ((matS.mul M.1).norm.mul matS).norm = _
  have h1 : ((matS.mul M.1).norm.mul matS).norm = ((matS.mul M.1).mul matS).norm := by
    unfold Mat2Z.norm at *
    by_cases hc : (matS.mul M.1).isCanon
    · simp [hc]
    · simp only [hc, ↓reduceIte, Mat2Z.neg_mul]
      have hd1 : matS.det = 1 := by decide
      exact Mat2Z.norm_neg_of_det_pos (by rw [Mat2Z.det_mul, Mat2Z.det_mul, hd1, one_mul, mul_one]; exact M.2.1)
  rw [h1]; congr 1; ext <;> simp [matS, Mat2Z.mul]

private theorem symm_val_lU2_rU (M : CanonMat) :
    (equivRightU.symm (equivLeftU2.symm M)).1 =
      (Mat2Z.mk (M.1.b - M.1.d) (M.1.c + M.1.d - M.1.a - M.1.b) M.1.b (-M.1.a - M.1.b)).norm := by
  change ((matU.mul M.1).norm.mul matU2).norm = _
  have h1 : ((matU.mul M.1).norm.mul matU2).norm = ((matU.mul M.1).mul matU2).norm := by
    unfold Mat2Z.norm at *
    by_cases hc : (matU.mul M.1).isCanon
    · simp [hc]
    · simp only [hc, ↓reduceIte, Mat2Z.neg_mul]
      have hd1 : matU.det = 1 := by decide
      have hd2 : matU2.det = 1 := by decide
      exact Mat2Z.norm_neg_of_det_pos (by rw [Mat2Z.det_mul, Mat2Z.det_mul, hd1, hd2, one_mul, mul_one]; exact M.2.1)
  rw [h1]; congr 1; ext <;> simp [matU, matU2, Mat2Z.mul] <;> ring

private theorem symm_val_lU_rS (M : CanonMat) :
    (equivRightS.symm (equivLeftU.symm M)).1 =
      (Mat2Z.mk (-M.1.d) M.1.c (M.1.b - M.1.d) (M.1.c - M.1.a)).norm := by
  change ((matU2.mul M.1).norm.mul matS).norm = _
  have h1 : ((matU2.mul M.1).norm.mul matS).norm = ((matU2.mul M.1).mul matS).norm := by
    unfold Mat2Z.norm at *
    by_cases hc : (matU2.mul M.1).isCanon
    · simp [hc]
    · simp only [hc, ↓reduceIte, Mat2Z.neg_mul]
      have hd1 : matU2.det = 1 := by decide
      have hd2 : matS.det = 1 := by decide
      exact Mat2Z.norm_neg_of_det_pos (by rw [Mat2Z.det_mul, Mat2Z.det_mul, hd1, hd2, one_mul, mul_one]; exact M.2.1)
  rw [h1]; congr 1; ext <;> simp [matU2, matS, Mat2Z.mul] <;> ring

private theorem symm_val_lS_rU (M : CanonMat) :
    (equivRightU.symm (equivLeftS.symm M)).1 =
      (Mat2Z.mk (-M.1.d) (M.1.c + M.1.d) M.1.b (-M.1.a - M.1.b)).norm := by
  change ((matS.mul M.1).norm.mul matU2).norm = _
  have h1 : ((matS.mul M.1).norm.mul matU2).norm = ((matS.mul M.1).mul matU2).norm := by
    unfold Mat2Z.norm at *
    by_cases hc : (matS.mul M.1).isCanon
    · simp [hc]
    · simp only [hc, ↓reduceIte, Mat2Z.neg_mul]
      have hd1 : matS.det = 1 := by decide
      have hd2 : matU2.det = 1 := by decide
      exact Mat2Z.norm_neg_of_det_pos (by rw [Mat2Z.det_mul, Mat2Z.det_mul, hd1, hd2, one_mul, mul_one]; exact M.2.1)
  rw [h1]; congr 1; ext <;> (simp [matS, matU2, Mat2Z.mul]; try ring)

private theorem det_preserve_all (M : CanonMat) :
    (equivLeftS.symm M).1.det = M.1.det ∧
    (equivRightS.symm M).1.det = M.1.det ∧
    (equivLeftU.symm M).1.det = M.1.det ∧
    (equivLeftU2.symm M).1.det = M.1.det ∧
    (equivRightU.symm M).1.det = M.1.det := by
  have hdS : matS.det = 1 := by decide
  have hdU : matU.det = 1 := by decide
  have hdU2 : matU2.det = 1 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change (matS.mul M.1).norm.det = M.1.det; rw [Mat2Z.det_norm, Mat2Z.det_mul, hdS, one_mul]
  · change (M.1.mul matS).norm.det = M.1.det; rw [Mat2Z.det_norm, Mat2Z.det_mul, hdS, mul_one]
  · change (matU2.mul M.1).norm.det = M.1.det; rw [Mat2Z.det_norm, Mat2Z.det_mul, hdU2, one_mul]
  · change (matU.mul M.1).norm.det = M.1.det; rw [Mat2Z.det_norm, Mat2Z.det_mul, hdU, one_mul]
  · change (M.1.mul matU2).norm.det = M.1.det; rw [Mat2Z.det_norm, Mat2Z.det_mul, hdU2, mul_one]

/-- Eight linear zero-entry implications of `0 < a d - b c`, enabling pure `omega` proofs of all 9 transforms. -/
private theorem det_pos_lin_props {a b c d : ℤ} (hdet : 0 < a * d - b * c) :
    (c = 0 → ((0 < a ∧ 0 < d) ∨ (a < 0 ∧ d < 0))) ∧
    (b = 0 → ((0 < a ∧ 0 < d) ∨ (a < 0 ∧ d < 0))) ∧
    (a = 0 → ((0 < c ∧ b < 0) ∨ (c < 0 ∧ 0 < b))) ∧
    (d = 0 → ((0 < c ∧ b < 0) ∨ (c < 0 ∧ 0 < b))) ∧
    (a = c → ((0 < c ∧ b < d) ∨ (c < 0 ∧ d < b))) ∧
    (b = d → ((d < 0 ∧ a < c) ∨ (0 < d ∧ c < a))) ∧
    (a + b = 0 → ((0 < a ∧ 0 < c + d) ∨ (a < 0 ∧ c + d < 0))) ∧
    (c + d = 0 → ((0 < c ∧ a + b < 0) ∨ (c < 0 ∧ 0 < a + b))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hc; subst hc; rcases lt_trichotomy a 0 with h | rfl | h
    · right; exact ⟨h, by nlinarith⟩
    · nlinarith
    · left; exact ⟨h, by nlinarith⟩
  · intro hb; subst hb; rcases lt_trichotomy a 0 with h | rfl | h
    · right; exact ⟨h, by nlinarith⟩
    · nlinarith
    · left; exact ⟨h, by nlinarith⟩
  · intro ha; subst ha; rcases lt_trichotomy c 0 with h | rfl | h
    · right; exact ⟨h, by nlinarith⟩
    · nlinarith
    · left; exact ⟨h, by nlinarith⟩
  · intro hd; subst hd; rcases lt_trichotomy c 0 with h | rfl | h
    · right; exact ⟨h, by nlinarith⟩
    · nlinarith
    · left; exact ⟨h, by nlinarith⟩
  · intro hac; subst hac
    have hdet' : 0 < a * (d - b) := by linarith
    rcases lt_trichotomy a 0 with h | rfl | h
    · right; exact ⟨h, by nlinarith⟩
    · nlinarith
    · left; exact ⟨h, by nlinarith⟩
  · intro hbd; subst hbd
    have hdet' : 0 < b * (a - c) := by linarith
    rcases lt_trichotomy b 0 with h | rfl | h
    · left; exact ⟨h, by nlinarith⟩
    · nlinarith
    · right; exact ⟨h, by nlinarith⟩
  · intro hab; have hb : b = -a := by omega
    rw [hb] at hdet
    have hdet' : 0 < a * (c + d) := by linarith
    rcases lt_trichotomy a 0 with h | rfl | h
    · right; exact ⟨h, by nlinarith⟩
    · nlinarith
    · left; exact ⟨h, by nlinarith⟩
  · intro hcd; have hd : d = -c := by omega
    rw [hd] at hdet
    have hdet' : 0 < c * (-(a + b)) := by linarith
    rcases lt_trichotomy c 0 with h | rfl | h
    · right; exact ⟨h, by nlinarith⟩
    · nlinarith
    · left; exact ⟨h, by nlinarith⟩

private theorem trans1_SXS (M : CanonMat) :
    w12X (equivRightS.symm (equivLeftS.symm M)).1 = rhsSXS M.1 := by
  rw [symm_val_lS_rS]
  rcases M with ⟨⟨a, b, c, d⟩, hdet, hcan⟩
  unfold Mat2Z.det at hdet; unfold Mat2Z.isCanon at hcan; dsimp at hdet hcan
  have hlin := det_pos_lin_props hdet
  by_cases hn : (Mat2Z.mk (-d) c b (-a)).isCanon <;> simp only [Mat2Z.norm, hn, ↓reduceIte]
  all_goals
    unfold Mat2Z.isCanon at hn; dsimp at hn
    simp only [Mat2Z.neg, w12X, rhsSXS, w12Indep]
    split_ifs <;> omega

private theorem trans2_U2YU (M : CanonMat) :
    w12Y (equivRightU.symm (equivLeftU2.symm M)).1 = rhsU2YU M.1 := by
  rw [symm_val_lU2_rU]
  rcases M with ⟨⟨a, b, c, d⟩, hdet, hcan⟩
  unfold Mat2Z.det at hdet; unfold Mat2Z.isCanon at hcan; dsimp at hdet hcan
  have hlin := det_pos_lin_props hdet
  by_cases hn : (Mat2Z.mk (b - d) (c + d - a - b) b (-a - b)).isCanon <;>
    simp only [Mat2Z.norm, hn, ↓reduceIte]
  all_goals
    unfold Mat2Z.isCanon at hn; dsimp at hn
    simp only [Mat2Z.neg, w12Y, rhsU2YU, w12Chain]
    split_ifs <;> omega

private theorem trans3_U2ZU (M : CanonMat) :
    w12Z (equivRightU.symm (equivLeftU2.symm M)).1 = rhsU2ZU M.1 := by
  rw [symm_val_lU2_rU]
  rcases M with ⟨⟨a, b, c, d⟩, hdet, hcan⟩
  unfold Mat2Z.det at hdet; unfold Mat2Z.isCanon at hcan; dsimp at hdet hcan
  have hlin := det_pos_lin_props hdet
  by_cases hn : (Mat2Z.mk (b - d) (c + d - a - b) b (-a - b)).isCanon <;>
    simp only [Mat2Z.norm, hn, ↓reduceIte]
  all_goals
    unfold Mat2Z.isCanon at hn; dsimp at hn
    simp only [Mat2Z.neg, w12Z, rhsU2ZU, w12Chain]
    split_ifs <;> omega

private theorem trans4_T1S (M : CanonMat) :
    w12T1 (equivRightS.symm M).1 = rhsT1S M.1 := by
  rw [symm_val_rS]
  rcases M with ⟨⟨a, b, c, d⟩, hdet, hcan⟩
  unfold Mat2Z.det at hdet; unfold Mat2Z.isCanon at hcan; dsimp at hdet hcan
  have hlin := det_pos_lin_props hdet
  by_cases hn : (Mat2Z.mk b (-a) d (-c)).isCanon <;>
    simp only [Mat2Z.norm, hn, ↓reduceIte]
  all_goals
    unfold Mat2Z.isCanon at hn; dsimp at hn
    simp only [Mat2Z.neg, w12T1, rhsT1S, w12Chain]
    split_ifs <;> omega

private theorem trans5_UFS (M : CanonMat) :
    w12F (equivRightS.symm (equivLeftU.symm M)).1 = rhsUFS M.1 := by
  rw [symm_val_lU_rS]
  rcases M with ⟨⟨a, b, c, d⟩, hdet, hcan⟩
  unfold Mat2Z.det at hdet; unfold Mat2Z.isCanon at hcan; dsimp at hdet hcan
  have hlin := det_pos_lin_props hdet
  by_cases hn : (Mat2Z.mk (-d) c (b - d) (c - a)).isCanon
  · simp only [Mat2Z.norm, hn, ↓reduceIte]
    unfold Mat2Z.isCanon at hn; dsimp at hn
    have hL : w12F ⟨-d, c, b - d, c - a⟩ = 0 := by unfold w12F; dsimp; split_ifs <;> omega
    have hR : rhsUFS ⟨a, b, c, d⟩ = 0 := by unfold rhsUFS; dsimp; split_ifs <;> omega
    omega
  · simp only [Mat2Z.norm, hn, ↓reduceIte, Mat2Z.neg]
    unfold Mat2Z.isCanon at hn; dsimp at hn
    by_cases hR : a ≤ 0 ∧ 0 < c ∧ b < d ∧ d ≤ a ∧ a ≤ c + d ∧ b + c ≤ a
    · have hL : -(c - a) ≤ -c ∧ -c < 0 ∧ 0 < -(b - d) ∧ 0 ≤ - -d - -(c - a) ∧
          - -d - -(c - a) ≤ -(b - d) ∧ - -d - -(c - a) ≤ - -c := by omega
      unfold w12F rhsUFS; dsimp
      rw [ifPos hL, ifPos hR]
      split_ifs <;> omega
    · have hL : ¬ (-(c - a) ≤ -c ∧ -c < 0 ∧ 0 < -(b - d) ∧ 0 ≤ - -d - -(c - a) ∧
          - -d - -(c - a) ≤ -(b - d) ∧ - -d - -(c - a) ≤ - -c) := by omega
      unfold w12F rhsUFS; dsimp
      rw [ifNeg hL, ifNeg hR]

private theorem trans6_U2F (M : CanonMat) :
    w12F (equivLeftU2.symm M).1 = rhsU2F M.1 := by
  rw [symm_val_lU2]
  rcases M with ⟨⟨a, b, c, d⟩, hdet, hcan⟩
  unfold Mat2Z.det at hdet; unfold Mat2Z.isCanon at hcan; dsimp at hdet hcan
  have hlin := det_pos_lin_props hdet
  by_cases hn : (Mat2Z.mk (a - c) (b - d) a b).isCanon
  · simp only [Mat2Z.norm, hn, ↓reduceIte]
    unfold Mat2Z.isCanon at hn; dsimp at hn
    by_cases hR : b < d ∧ d ≤ 0 ∧ 0 < a ∧ a - d ≤ c ∧ -b ≤ c ∧ c ≤ a - b
    · have hL : b ≤ b - d ∧ b - d < 0 ∧ 0 < a ∧ 0 ≤ a - c - b ∧
          a - c - b ≤ a ∧ a - c - b ≤ -(b - d) := by omega
      unfold w12F rhsU2F; dsimp
      rw [ifPos hL, ifPos hR]
      split_ifs <;> omega
    · have hL : ¬ (b ≤ b - d ∧ b - d < 0 ∧ 0 < a ∧ 0 ≤ a - c - b ∧
          a - c - b ≤ a ∧ a - c - b ≤ -(b - d)) := by omega
      unfold w12F rhsU2F; dsimp
      rw [ifNeg hL, ifNeg hR]
  · simp only [Mat2Z.norm, hn, ↓reduceIte, Mat2Z.neg]
    unfold Mat2Z.isCanon at hn; dsimp at hn
    have hL : w12F ⟨-(a - c), -(b - d), -a, -b⟩ = 0 := by unfold w12F; dsimp; split_ifs <;> omega
    have hR : rhsU2F ⟨a, b, c, d⟩ = 0 := by unfold rhsU2F; dsimp; split_ifs <;> omega
    omega

private theorem trans7_T1U (M : CanonMat) :
    w12T1 (equivRightU.symm M).1 = w12T2 M.1 := by
  rw [symm_val_rU]
  rcases M with ⟨⟨a, b, c, d⟩, hdet, hcan⟩
  unfold Mat2Z.det at hdet; unfold Mat2Z.isCanon at hcan; dsimp at hdet hcan
  have hlin := det_pos_lin_props hdet
  by_cases hn : (Mat2Z.mk b (-a - b) d (-c - d)).isCanon <;>
    simp only [Mat2Z.norm, hn, ↓reduceIte]
  all_goals
    unfold Mat2Z.isCanon at hn; dsimp at hn
    simp only [Mat2Z.neg, w12T1, w12T2, w12Chain]
    split_ifs <;> omega

private theorem trans8_SGU (M : CanonMat) :
    w12G (equivRightU.symm (equivLeftS.symm M)).1 = rhsSGU M.1 := by
  rw [symm_val_lS_rU]
  rcases M with ⟨⟨a, b, c, d⟩, hdet, hcan⟩
  unfold Mat2Z.det at hdet; unfold Mat2Z.isCanon at hcan; dsimp at hdet hcan
  have hlin := det_pos_lin_props hdet
  by_cases hn : (Mat2Z.mk (-d) (c + d) b (-a - b)).isCanon
  · simp only [Mat2Z.norm, hn, ↓reduceIte]
    unfold Mat2Z.isCanon at hn; dsimp at hn
    have hL : w12G ⟨-d, c + d, b, -a - b⟩ = 0 := by unfold w12G; dsimp; refine ifNeg ?_; omega
    have hR : rhsSGU ⟨a, b, c, d⟩ = 0 := by unfold rhsSGU; dsimp; refine ifNeg ?_; omega
    omega
  · simp only [Mat2Z.norm, hn, ↓reduceIte, Mat2Z.neg]
    unfold Mat2Z.isCanon at hn; dsimp at hn
    by_cases hR : -c < d ∧ d ≤ 0 ∧ 0 < -b ∧ 0 ≤ a - d ∧ a - d ≤ -b ∧ -b ≤ c ∧ -b - c ≤ a
    · have hL : - -d ≤ 0 ∧ -(c + d) < 0 ∧ 0 < -b ∧ 0 ≤ - -d - -(-a - b) ∧
          - -d - -(-a - b) ≤ -b ∧ - -d - -(-a - b) ≤ - -(c + d) ∧ - -d ≤ - -(c + d) - -b := by omega
      let val : ℤ :=
        if (a - d = -b ∧ -b = c) ∨ (a = d ∧ -b - c = a) then 3
        else if 0 = a - d ∨ a - d = -b ∨ -b = c ∨ -b - c = a then 6
        else 12
      have h1 : w12G ⟨- -d, -(c + d), -b, -(-a - b)⟩ = val := by
        unfold w12G; dsimp [val]; rw [ifPos hL]; split_ifs <;> omega
      have h2 : rhsSGU ⟨a, b, c, d⟩ = val := by
        unfold rhsSGU; dsimp [val]; rw [ifPos hR]
      rw [h1, h2]
    · have hL : ¬ (- -d ≤ 0 ∧ -(c + d) < 0 ∧ 0 < -b ∧ 0 ≤ - -d - -(-a - b) ∧
          - -d - -(-a - b) ≤ -b ∧ - -d - -(-a - b) ≤ - -(c + d) ∧ - -d ≤ - -(c + d) - -b) := by omega
      unfold w12G rhsSGU; dsimp
      rw [ifNeg hL, ifNeg hR]

private theorem trans9_CornerU (M : CanonMat) :
    w12Corner (equivRightU.symm M).1 = rhsCornerU M.1 := by
  rw [symm_val_rU]
  rcases M with ⟨⟨a, b, c, d⟩, hdet, hcan⟩
  unfold Mat2Z.det at hdet; unfold Mat2Z.isCanon at hcan; dsimp at hdet hcan
  have hlin := det_pos_lin_props hdet
  by_cases hn : (Mat2Z.mk b (-a - b) d (-c - d)).isCanon <;>
    simp only [Mat2Z.norm, hn, ↓reduceIte]
  all_goals
    unfold Mat2Z.isCanon at hn; dsimp at hn
    simp only [Mat2Z.neg, w12Corner, rhsCornerU]
    split_ifs <;> omega

private theorem int_eq12_eq13_c_nonpos {a b c d : ℤ} (hc : c ≤ 0) :
    -w12E ⟨a, b, c, d⟩ + w12H ⟨a, b, c, d⟩ + (w12X ⟨a, b, c, d⟩ - rhsSXS ⟨a, b, c, d⟩) +
      (w12Y ⟨a, b, c, d⟩ - rhsU2YU ⟨a, b, c, d⟩) + (w12Z ⟨a, b, c, d⟩ - rhsU2ZU ⟨a, b, c, d⟩) =
    w12T1 ⟨a, b, c, d⟩ - w12T2 ⟨a, b, c, d⟩ - w12T3 ⟨a, b, c, d⟩ - w12T4 ⟨a, b, c, d⟩ := by
  have hE : w12E ⟨a, b, c, d⟩ = 0 := by unfold w12E; dsimp; split_ifs <;> omega
  have hX : w12X ⟨a, b, c, d⟩ = 0 := by unfold w12X w12Indep; dsimp; split_ifs <;> omega
  have hSXS : rhsSXS ⟨a, b, c, d⟩ = 0 := by unfold rhsSXS; dsimp; split_ifs <;> omega
  have hY : w12Y ⟨a, b, c, d⟩ = 0 := by unfold w12Y; dsimp; split_ifs <;> omega
  have hU2YU : rhsU2YU ⟨a, b, c, d⟩ = 0 := by unfold rhsU2YU w12Chain; dsimp; split_ifs <;> omega
  have hZ : w12Z ⟨a, b, c, d⟩ = 0 := by unfold w12Z; dsimp; split_ifs <;> omega
  have hU2ZU : rhsU2ZU ⟨a, b, c, d⟩ = 0 := by unfold rhsU2ZU w12Chain; dsimp; split_ifs <;> omega
  have hT2 : w12T2 ⟨a, b, c, d⟩ = 0 := by unfold w12T2 w12Chain; dsimp; split_ifs <;> omega
  have hT3 : w12T3 ⟨a, b, c, d⟩ = 0 := by unfold w12T3; dsimp; split_ifs <;> omega
  have hT4 : w12T4 ⟨a, b, c, d⟩ = 0 := by unfold w12T4; dsimp; split_ifs <;> omega
  have hHT1 : w12H ⟨a, b, c, d⟩ = w12T1 ⟨a, b, c, d⟩ := by unfold w12H w12T1; dsimp; split_ifs <;> omega
  omega

private theorem int_eq12_eq13_q1 {a b c d : ℤ} (hc : 0 < c) (ha : 0 < a) (hd : 0 < d) :
    -w12E ⟨a, b, c, d⟩ + w12H ⟨a, b, c, d⟩ + (w12X ⟨a, b, c, d⟩ - rhsSXS ⟨a, b, c, d⟩) +
      (w12Y ⟨a, b, c, d⟩ - rhsU2YU ⟨a, b, c, d⟩) + (w12Z ⟨a, b, c, d⟩ - rhsU2ZU ⟨a, b, c, d⟩) =
    w12T1 ⟨a, b, c, d⟩ - w12T2 ⟨a, b, c, d⟩ - w12T3 ⟨a, b, c, d⟩ - w12T4 ⟨a, b, c, d⟩ := by
  have hH : w12H ⟨a, b, c, d⟩ = 0 := by unfold w12H; dsimp; split_ifs <;> omega
  have hT2 : w12T2 ⟨a, b, c, d⟩ = 0 := by unfold w12T2; dsimp; split_ifs <;> omega
  have hT3 : w12T3 ⟨a, b, c, d⟩ = 0 := by unfold w12T3; dsimp; split_ifs <;> omega
  have hT4 : w12T4 ⟨a, b, c, d⟩ = 0 := by unfold w12T4; dsimp; split_ifs <;> omega
  have hYT1 : w12Y ⟨a, b, c, d⟩ = w12T1 ⟨a, b, c, d⟩ := by unfold w12Y w12T1; dsimp; split_ifs <;> omega
  rw [hH, hT2, hT3, hT4, hYT1]
  by_cases hb : b < 0
  · rcases lt_trichotomy a d with had | rfl | had
    · have hE : w12E ⟨a, b, c, d⟩ = 0 := by unfold w12E; dsimp; split_ifs <;> omega
      have hX : w12X ⟨a, b, c, d⟩ = 0 := by unfold w12X w12Indep; dsimp; split_ifs <;> omega
      have hU2YU : rhsU2YU ⟨a, b, c, d⟩ = 0 := by unfold rhsU2YU w12Chain; dsimp; split_ifs <;> omega
      have hU2ZU : rhsU2ZU ⟨a, b, c, d⟩ = 0 := by unfold rhsU2ZU w12Chain; dsimp; split_ifs <;> omega
      rw [hE, hX, hU2YU, hU2ZU]
      unfold rhsSXS w12Z w12Indep w12Chain; dsimp; split_ifs <;> omega
    · have hU2YU : rhsU2YU ⟨a, b, c, a⟩ = 0 := by unfold rhsU2YU w12Chain; dsimp; split_ifs <;> omega
      have hU2ZU : rhsU2ZU ⟨a, b, c, a⟩ = 0 := by unfold rhsU2ZU w12Chain; dsimp; split_ifs <;> omega
      rw [hU2YU, hU2ZU]
      rcases lt_trichotomy (-b) c with hbc | hbc | hcb
      · have hE : w12E ⟨a, b, c, a⟩ = 6 := by unfold w12E; dsimp; split_ifs <;> omega
        have hX : w12X ⟨a, b, c, a⟩ = 6 := by unfold w12X w12Indep; dsimp; split_ifs <;> omega
        have hSXS : rhsSXS ⟨a, b, c, a⟩ = 0 := by unfold rhsSXS w12Indep; dsimp; split_ifs <;> omega
        have hZ : w12Z ⟨a, b, c, a⟩ = 0 := by unfold w12Z w12Chain; dsimp; split_ifs <;> omega
        omega
      · have hE : w12E ⟨a, b, c, a⟩ = 6 := by unfold w12E; dsimp; split_ifs <;> omega
        have hX : w12X ⟨a, b, c, a⟩ = 3 := by unfold w12X w12Indep; dsimp; split_ifs <;> omega
        have hSXS : rhsSXS ⟨a, b, c, a⟩ = 3 := by unfold rhsSXS w12Indep; dsimp; split_ifs <;> omega
        have hZ : w12Z ⟨a, b, c, a⟩ = 6 := by unfold w12Z w12Chain; dsimp; split_ifs <;> omega
        omega
      · have hE : w12E ⟨a, b, c, a⟩ = 6 := by unfold w12E; dsimp; split_ifs <;> omega
        have hX : w12X ⟨a, b, c, a⟩ = 0 := by unfold w12X w12Indep; dsimp; split_ifs <;> omega
        have hSXS : rhsSXS ⟨a, b, c, a⟩ = 6 := by unfold rhsSXS w12Indep; dsimp; split_ifs <;> omega
        have hZ : w12Z ⟨a, b, c, a⟩ = 12 := by unfold w12Z w12Chain; dsimp; split_ifs <;> omega
        omega
    · have hSXS : rhsSXS ⟨a, b, c, d⟩ = 0 := by unfold rhsSXS w12Indep; dsimp; split_ifs <;> omega
      rw [hSXS]
      rcases lt_trichotomy (-b) c with hbc | hbc | hcb
      · have hZ : w12Z ⟨a, b, c, d⟩ = 0 := by unfold w12Z w12Chain; dsimp; split_ifs <;> omega
        rw [hZ]
        rcases le_or_gt (a - d) (-b) with hadb | hbad
        · have hU2YU : rhsU2YU ⟨a, b, c, d⟩ = 0 := by unfold rhsU2YU w12Chain; dsimp; split_ifs <;> omega
          have hE : w12E ⟨a, b, c, d⟩ = if a - d = -b then 6 else 12 := by
            unfold w12E; dsimp; split_ifs <;> omega
          have hX : w12X ⟨a, b, c, d⟩ = 12 := by unfold w12X w12Indep; dsimp; split_ifs <;> omega
          have hU2ZU : rhsU2ZU ⟨a, b, c, d⟩ = if a - d = -b then 6 else 0 := by
            unfold rhsU2ZU w12Chain; dsimp; split_ifs <;> omega
          rw [hU2YU, hE, hX, hU2ZU]; split_ifs <;> omega
        · have hE : w12E ⟨a, b, c, d⟩ = 0 := by unfold w12E; dsimp; split_ifs <;> omega
          have hX : w12X ⟨a, b, c, d⟩ = 12 := by unfold w12X w12Indep; dsimp; split_ifs <;> omega
          have hU2YU : rhsU2YU ⟨a, b, c, d⟩ = if c ≤ a - d then (if c = a - d then 6 else 12) else 0 := by
            unfold rhsU2YU w12Chain; dsimp; split_ifs <;> omega
          have hU2ZU : rhsU2ZU ⟨a, b, c, d⟩ = if a - d ≤ c then (if a - d = c then 6 else 12) else 0 := by
            unfold rhsU2ZU w12Chain; dsimp; split_ifs <;> omega
          rw [hE, hX, hU2YU, hU2ZU]; split_ifs <;> omega
      · rcases lt_trichotomy (a - d) c with hadc | hadc | hcad
        · have hE : w12E ⟨a, b, c, d⟩ = 12 := by unfold w12E; dsimp; split_ifs <;> omega
          have hX : w12X ⟨a, b, c, d⟩ = 6 := by unfold w12X w12Indep; dsimp; split_ifs <;> omega
          have hU2YU : rhsU2YU ⟨a, b, c, d⟩ = 0 := by unfold rhsU2YU w12Chain; dsimp; split_ifs <;> omega
          have hZ : w12Z ⟨a, b, c, d⟩ = 6 := by unfold w12Z w12Chain; dsimp; split_ifs <;> omega
          have hU2ZU : rhsU2ZU ⟨a, b, c, d⟩ = 0 := by unfold rhsU2ZU w12Chain; dsimp; split_ifs <;> omega
          omega
        · have hE : w12E ⟨a, b, c, d⟩ = 4 := by unfold w12E; dsimp; split_ifs <;> omega
          have hX : w12X ⟨a, b, c, d⟩ = 6 := by unfold w12X w12Indep; dsimp; split_ifs <;> omega
          have hU2YU : rhsU2YU ⟨a, b, c, d⟩ = 2 := by unfold rhsU2YU w12Chain; dsimp; split_ifs <;> omega
          have hZ : w12Z ⟨a, b, c, d⟩ = 2 := by unfold w12Z w12Chain; dsimp; split_ifs <;> omega
          have hU2ZU : rhsU2ZU ⟨a, b, c, d⟩ = 2 := by unfold rhsU2ZU w12Chain; dsimp; split_ifs <;> omega
          omega
        · have hE : w12E ⟨a, b, c, d⟩ = 0 := by unfold w12E; dsimp; split_ifs <;> omega
          have hX : w12X ⟨a, b, c, d⟩ = 6 := by unfold w12X w12Indep; dsimp; split_ifs <;> omega
          have hU2YU : rhsU2YU ⟨a, b, c, d⟩ = 6 := by unfold rhsU2YU w12Chain; dsimp; split_ifs <;> omega
          have hZ : w12Z ⟨a, b, c, d⟩ = 0 := by unfold w12Z w12Chain; dsimp; split_ifs <;> omega
          have hU2ZU : rhsU2ZU ⟨a, b, c, d⟩ = 0 := by unfold rhsU2ZU w12Chain; dsimp; split_ifs <;> omega
          omega
      · have hX : w12X ⟨a, b, c, d⟩ = 0 := by unfold w12X w12Indep; dsimp; split_ifs <;> omega
        have hU2YU : rhsU2YU ⟨a, b, c, d⟩ = 0 := by unfold rhsU2YU w12Chain; dsimp; split_ifs <;> omega
        have hU2ZU : rhsU2ZU ⟨a, b, c, d⟩ = 0 := by unfold rhsU2ZU w12Chain; dsimp; split_ifs <;> omega
        rw [hX, hU2YU, hU2ZU]; unfold w12E w12Z w12Chain; dsimp; split_ifs <;> omega
  · have hE : w12E ⟨a, b, c, d⟩ = 0 := by unfold w12E; dsimp; split_ifs <;> omega
    have hX : w12X ⟨a, b, c, d⟩ = 0 := by unfold w12X; dsimp; split_ifs <;> omega
    have hSXS : rhsSXS ⟨a, b, c, d⟩ = 0 := by unfold rhsSXS w12Indep; dsimp; split_ifs <;> omega
    have hU2YU : rhsU2YU ⟨a, b, c, d⟩ = 0 := by unfold rhsU2YU; dsimp; split_ifs <;> omega
    have hZ : w12Z ⟨a, b, c, d⟩ = 0 := by unfold w12Z w12Chain; dsimp; split_ifs <;> omega
    have hU2ZU : rhsU2ZU ⟨a, b, c, d⟩ = 0 := by unfold rhsU2ZU; dsimp; split_ifs <;> omega
    omega

private theorem int_eq12_eq13_q2 {a b c d : ℤ} (hc : 0 < c) (ha : 0 < a) (hd : d ≤ 0) :
    -w12E ⟨a, b, c, d⟩ + w12H ⟨a, b, c, d⟩ + (w12X ⟨a, b, c, d⟩ - rhsSXS ⟨a, b, c, d⟩) +
      (w12Y ⟨a, b, c, d⟩ - rhsU2YU ⟨a, b, c, d⟩) + (w12Z ⟨a, b, c, d⟩ - rhsU2ZU ⟨a, b, c, d⟩) =
    w12T1 ⟨a, b, c, d⟩ - w12T2 ⟨a, b, c, d⟩ - w12T3 ⟨a, b, c, d⟩ - w12T4 ⟨a, b, c, d⟩ := by
  have hH : w12H ⟨a, b, c, d⟩ = 0 := by unfold w12H; dsimp; split_ifs <;> omega
  have hX : w12X ⟨a, b, c, d⟩ = 0 := by unfold w12X; dsimp; split_ifs <;> omega
  have hSXS : rhsSXS ⟨a, b, c, d⟩ = 0 := by unfold rhsSXS w12Indep; dsimp; split_ifs <;> omega
  have hU2YU : rhsU2YU ⟨a, b, c, d⟩ = 0 := by unfold rhsU2YU; dsimp; split_ifs <;> omega
  have hT3 : w12T3 ⟨a, b, c, d⟩ = 0 := by unfold w12T3; dsimp; split_ifs <;> omega
  have hYT1 : w12Y ⟨a, b, c, d⟩ = w12T1 ⟨a, b, c, d⟩ := by unfold w12Y w12T1; dsimp; split_ifs <;> omega
  have hZU2 : rhsU2ZU ⟨a, b, c, d⟩ = w12T2 ⟨a, b, c, d⟩ := by unfold rhsU2ZU w12T2; dsimp; split_ifs <;> omega
  rw [hH, hX, hSXS, hU2YU, hT3, hYT1, hZU2]
  unfold w12E w12Z w12T4 w12Chain; dsimp; split_ifs <;> omega

private theorem int_eq12_eq13_q3 {a b c d : ℤ} (hc : 0 < c) (ha : a ≤ 0) :
    -w12E ⟨a, b, c, d⟩ + w12H ⟨a, b, c, d⟩ + (w12X ⟨a, b, c, d⟩ - rhsSXS ⟨a, b, c, d⟩) +
      (w12Y ⟨a, b, c, d⟩ - rhsU2YU ⟨a, b, c, d⟩) + (w12Z ⟨a, b, c, d⟩ - rhsU2ZU ⟨a, b, c, d⟩) =
    w12T1 ⟨a, b, c, d⟩ - w12T2 ⟨a, b, c, d⟩ - w12T3 ⟨a, b, c, d⟩ - w12T4 ⟨a, b, c, d⟩ := by
  have hH : w12H ⟨a, b, c, d⟩ = 0 := by unfold w12H; dsimp; split_ifs <;> omega
  have hSXS : rhsSXS ⟨a, b, c, d⟩ = 0 := by unfold rhsSXS; dsimp; split_ifs <;> omega
  have hY : w12Y ⟨a, b, c, d⟩ = 0 := by unfold w12Y; dsimp; split_ifs <;> omega
  have hZ : w12Z ⟨a, b, c, d⟩ = 0 := by unfold w12Z; dsimp; split_ifs <;> omega
  have hT1 : w12T1 ⟨a, b, c, d⟩ = 0 := by unfold w12T1; dsimp; split_ifs <;> omega
  rw [hH, hSXS, hY, hZ, hT1]
  rcases lt_or_ge 0 d with hd_pos | hd_nonpos
  · have hE : w12E ⟨a, b, c, d⟩ = 0 := by unfold w12E; dsimp; split_ifs <;> omega
    have hX : w12X ⟨a, b, c, d⟩ = 0 := by unfold w12X w12Indep; dsimp; split_ifs <;> omega
    have hU2YU : rhsU2YU ⟨a, b, c, d⟩ = 0 := by unfold rhsU2YU w12Chain; dsimp; split_ifs <;> omega
    have hU2ZU : rhsU2ZU ⟨a, b, c, d⟩ = 0 := by unfold rhsU2ZU w12Chain; dsimp; split_ifs <;> omega
    have hT2 : w12T2 ⟨a, b, c, d⟩ = 0 := by unfold w12T2; dsimp; split_ifs <;> omega
    have hT3 : w12T3 ⟨a, b, c, d⟩ = 0 := by unfold w12T3; dsimp; split_ifs <;> omega
    have hT4 : w12T4 ⟨a, b, c, d⟩ = 0 := by unfold w12T4; dsimp; split_ifs <;> omega
    omega
  · have hX : w12X ⟨a, b, c, d⟩ = 0 := by unfold w12X; dsimp; split_ifs <;> omega
    have hU2YU : rhsU2YU ⟨a, b, c, d⟩ = 0 := by unfold rhsU2YU; dsimp; split_ifs <;> omega
    have hZU2 : rhsU2ZU ⟨a, b, c, d⟩ = w12T2 ⟨a, b, c, d⟩ := by unfold rhsU2ZU w12T2; dsimp; split_ifs <;> omega
    rw [hX, hU2YU, hZU2]
    unfold w12E w12T3 w12T4; dsimp; split_ifs <;> omega

private theorem int_eq12_eq13 (M : Mat2Z) :
    -w12E M + w12H M + (w12X M - rhsSXS M) + (w12Y M - rhsU2YU M) + (w12Z M - rhsU2ZU M) =
      w12T1 M - w12T2 M - w12T3 M - w12T4 M := by
  rcases M with ⟨a, b, c, d⟩
  rcases le_or_gt c 0 with hc | hc
  · exact int_eq12_eq13_c_nonpos hc
  · rcases lt_or_ge 0 a with ha | ha
    · rcases lt_or_ge 0 d with hd | hd
      · exact int_eq12_eq13_q1 hc ha hd
      · exact int_eq12_eq13_q2 hc ha hd
    · exact int_eq12_eq13_q3 hc ha

private theorem int_eq14a_d_pos {a b c d : ℤ} (hd : 0 < d) :
    w12T1 ⟨a, b, c, d⟩ - w12T2 ⟨a, b, c, d⟩ - w12T3 ⟨a, b, c, d⟩ - w12T4 ⟨a, b, c, d⟩ =
      -w12F ⟨a, b, c, d⟩ - rhsUFS ⟨a, b, c, d⟩ - rhsU2F ⟨a, b, c, d⟩ +
        (w12T1 ⟨a, b, c, d⟩ - rhsT1S ⟨a, b, c, d⟩) := by
  have hT2 : w12T2 ⟨a, b, c, d⟩ = 0 := by unfold w12T2; dsimp; split_ifs <;> omega
  have hT3 : w12T3 ⟨a, b, c, d⟩ = 0 := by unfold w12T3; dsimp; split_ifs <;> omega
  have hT4 : w12T4 ⟨a, b, c, d⟩ = 0 := by unfold w12T4; dsimp; split_ifs <;> omega
  have hF : w12F ⟨a, b, c, d⟩ = 0 := by unfold w12F; dsimp; split_ifs <;> omega
  have hUFS : rhsUFS ⟨a, b, c, d⟩ = 0 := by unfold rhsUFS; dsimp; split_ifs <;> omega
  have hU2F : rhsU2F ⟨a, b, c, d⟩ = 0 := by unfold rhsU2F; dsimp; split_ifs <;> omega
  have hT1S : rhsT1S ⟨a, b, c, d⟩ = 0 := by unfold rhsT1S; dsimp; split_ifs <;> omega
  omega

private theorem int_eq14a_d_nonpos_ge {a b c d : ℤ} (hd : d ≤ 0) (hdb : d ≤ b) :
    w12T1 ⟨a, b, c, d⟩ - w12T2 ⟨a, b, c, d⟩ - w12T3 ⟨a, b, c, d⟩ - w12T4 ⟨a, b, c, d⟩ =
      -w12F ⟨a, b, c, d⟩ - rhsUFS ⟨a, b, c, d⟩ - rhsU2F ⟨a, b, c, d⟩ +
        (w12T1 ⟨a, b, c, d⟩ - rhsT1S ⟨a, b, c, d⟩) := by
  have hT2 : w12T2 ⟨a, b, c, d⟩ = 0 := by unfold w12T2; dsimp; split_ifs <;> omega
  have hUFS : rhsUFS ⟨a, b, c, d⟩ = 0 := by unfold rhsUFS; dsimp; split_ifs <;> omega
  have hU2F : rhsU2F ⟨a, b, c, d⟩ = 0 := by unfold rhsU2F; dsimp; split_ifs <;> omega
  have hT1S : rhsT1S ⟨a, b, c, d⟩ = 0 := by unfold rhsT1S; dsimp; split_ifs <;> omega
  rw [hT2, hUFS, hU2F, hT1S]
  unfold w12T3 w12T4 w12F; dsimp; split_ifs <;> omega

private theorem int_eq14a_d_nonpos_lt {a b c d : ℤ} (hd : d ≤ 0) (hbd : b < d) :
    w12T1 ⟨a, b, c, d⟩ - w12T2 ⟨a, b, c, d⟩ - w12T3 ⟨a, b, c, d⟩ - w12T4 ⟨a, b, c, d⟩ =
      -w12F ⟨a, b, c, d⟩ - rhsUFS ⟨a, b, c, d⟩ - rhsU2F ⟨a, b, c, d⟩ +
        (w12T1 ⟨a, b, c, d⟩ - rhsT1S ⟨a, b, c, d⟩) := by
  have hF : w12F ⟨a, b, c, d⟩ = 0 := by unfold w12F; dsimp; split_ifs <;> omega
  rw [hF]
  rcases lt_or_ge 0 a with ha | ha
  · have hT3 : w12T3 ⟨a, b, c, d⟩ = 0 := by unfold w12T3; dsimp; split_ifs <;> omega
    have hUFS : rhsUFS ⟨a, b, c, d⟩ = 0 := by unfold rhsUFS; dsimp; split_ifs <;> omega
    rw [hT3, hUFS]
    suffices hsum : w12T2 ⟨a, b, c, d⟩ + w12T4 ⟨a, b, c, d⟩ =
        rhsU2F ⟨a, b, c, d⟩ + rhsT1S ⟨a, b, c, d⟩ by omega
    rcases lt_or_ge c (-b) with hcb | hbc
    · have hT2 : w12T2 ⟨a, b, c, d⟩ = 0 := by unfold w12T2 w12Chain; dsimp; split_ifs <;> omega
      have hT4 : w12T4 ⟨a, b, c, d⟩ = 0 := by unfold w12T4; dsimp; split_ifs <;> omega
      have hU2F : rhsU2F ⟨a, b, c, d⟩ = 0 := by unfold rhsU2F; dsimp; split_ifs <;> omega
      have hT1S : rhsT1S ⟨a, b, c, d⟩ = 0 := by unfold rhsT1S w12Chain; dsimp; split_ifs <;> omega
      omega
    · rcases lt_or_ge c (a - d) with hcad | hadc
      · have hT2 : w12T2 ⟨a, b, c, d⟩ = 0 := by unfold w12T2 w12Chain; dsimp; split_ifs <;> omega
        have hT4 : w12T4 ⟨a, b, c, d⟩ = 0 := by unfold w12T4; dsimp; split_ifs <;> omega
        have hU2F : rhsU2F ⟨a, b, c, d⟩ = 0 := by unfold rhsU2F; dsimp; split_ifs <;> omega
        have hT1S : rhsT1S ⟨a, b, c, d⟩ = 0 := by unfold rhsT1S w12Chain; dsimp; split_ifs <;> omega
        omega
      · rcases lt_trichotomy (a - d) (-b) with hadb | hadb | hbad
        · have hT2 : w12T2 ⟨a, b, c, d⟩ = 0 := by unfold w12T2 w12Chain; dsimp; split_ifs <;> omega
          have hT4 : w12T4 ⟨a, b, c, d⟩ = if -b = c then 6 else 12 := by
            unfold w12T4; dsimp; split_ifs <;> omega
          have hU2F : rhsU2F ⟨a, b, c, d⟩ = if c ≤ a - b then (if -b = c ∨ c = a - b then 6 else 12) else 0 := by
            unfold rhsU2F; dsimp; split_ifs <;> omega
          have hT1S : rhsT1S ⟨a, b, c, d⟩ = if a ≤ b + c then (if a = b + c then 6 else 12) else 0 := by
            unfold rhsT1S w12Chain; dsimp; split_ifs <;> omega
          rw [hT2, hT4, hU2F, hT1S]; split_ifs <;> omega
        · have hT2 : w12T2 ⟨a, b, c, d⟩ = if -b = c then 2 else 6 := by
            unfold w12T2 w12Chain; dsimp; split_ifs <;> omega
          have hT4 : w12T4 ⟨a, b, c, d⟩ = if -b = c then 2 else 6 := by
            unfold w12T4; dsimp; split_ifs <;> omega
          have hU2F : rhsU2F ⟨a, b, c, d⟩ =
              if c ≤ a - b then (if -b = c then 4 else if c = a - b then 6 else 12) else 0 := by
            unfold rhsU2F; dsimp; split_ifs <;> omega
          have hT1S : rhsT1S ⟨a, b, c, d⟩ = if a ≤ b + c then (if a = b + c then 6 else 12) else 0 := by
            unfold rhsT1S w12Chain; dsimp; split_ifs <;> omega
          rw [hT2, hT4, hU2F, hT1S]; split_ifs <;> omega
        · have hT2 : w12T2 ⟨a, b, c, d⟩ = if a - d = c then 6 else 12 := by
            unfold w12T2 w12Chain; dsimp; split_ifs <;> omega
          have hT4 : w12T4 ⟨a, b, c, d⟩ = 0 := by unfold w12T4; dsimp; split_ifs <;> omega
          have hU2F : rhsU2F ⟨a, b, c, d⟩ = if c ≤ a - b then (if a - d = c ∨ c = a - b then 6 else 12) else 0 := by
            unfold rhsU2F; dsimp; split_ifs <;> omega
          have hT1S : rhsT1S ⟨a, b, c, d⟩ = if a ≤ b + c then (if a = b + c then 6 else 12) else 0 := by
            unfold rhsT1S w12Chain; dsimp; split_ifs <;> omega
          rw [hT2, hT4, hU2F, hT1S]; split_ifs <;> omega
  · have hT1 : w12T1 ⟨a, b, c, d⟩ = 0 := by unfold w12T1; dsimp; split_ifs <;> omega
    have hT2 : w12T2 ⟨a, b, c, d⟩ = 0 := by unfold w12T2 w12Chain; dsimp; split_ifs <;> omega
    have hU2F : rhsU2F ⟨a, b, c, d⟩ = 0 := by unfold rhsU2F; dsimp; split_ifs <;> omega
    rw [hT1, hT2, hU2F]
    rcases le_or_gt c 0 with hc | hc
    · have hT3 : w12T3 ⟨a, b, c, d⟩ = 0 := by unfold w12T3; dsimp; split_ifs <;> omega
      have hT4 : w12T4 ⟨a, b, c, d⟩ = 0 := by unfold w12T4; dsimp; split_ifs <;> omega
      have hUFS : rhsUFS ⟨a, b, c, d⟩ = 0 := by unfold rhsUFS; dsimp; split_ifs <;> omega
      have hT1S : rhsT1S ⟨a, b, c, d⟩ = 0 := by unfold rhsT1S w12Chain; dsimp; split_ifs <;> omega
      omega
    · rcases lt_trichotomy c (-b) with hcb | hcb | hbc
      · have hT4 : w12T4 ⟨a, b, c, d⟩ = 0 := by unfold w12T4; dsimp; refine ifNeg ?_; omega
        have hT3 : w12T3 ⟨a, b, c, d⟩ =
            if 0 ≤ a - d ∧ a - d ≤ c then (if 0 = a - d ∨ a - d = c then 6 else 12) else 0 := by
          unfold w12T3; dsimp; split_ifs <;> omega
        have hUFS : rhsUFS ⟨a, b, c, d⟩ =
            if d ≤ a ∧ a ≤ c + d ∧ b + c ≤ a then
              (if d = a ∧ b + c = a then 4 else if d = a ∨ a = c + d ∨ b + c = a then 6 else 12)
            else 0 := by
          by_cases hcond : d ≤ a ∧ a ≤ c + d ∧ b + c ≤ a
          · have hfull : a ≤ 0 ∧ 0 < c ∧ b < d ∧ d ≤ a ∧ a ≤ c + d ∧ b + c ≤ a :=
              ⟨ha, hc, hbd, hcond.1, hcond.2.1, hcond.2.2⟩
            unfold rhsUFS; dsimp; rw [ifPos hfull, ifPos hcond]
          · have hnfull : ¬ (a ≤ 0 ∧ 0 < c ∧ b < d ∧ d ≤ a ∧ a ≤ c + d ∧ b + c ≤ a) := by tauto
            unfold rhsUFS; dsimp; rw [ifNeg hnfull, ifNeg hcond]
        have hT1S : rhsT1S ⟨a, b, c, d⟩ =
            if d ≤ a ∧ a ≤ b + c then
              (if d = a ∧ a = b + c then 2 else if d = a ∨ a = b + c then 6 else 12)
            else 0 := by
          unfold rhsT1S w12Chain; dsimp; rw [ifPos ⟨hbd, hd⟩]
        rw [hT4, hT3, hUFS, hT1S]; split_ifs <;> omega
      · have hT3 : w12T3 ⟨a, b, c, d⟩ =
            if 0 ≤ a - d ∧ a - d ≤ c then (if a - d = c then 2 else if a = d then 3 else 6) else 0 := by
          unfold w12T3; dsimp; split_ifs <;> omega
        have hT4 : w12T4 ⟨a, b, c, d⟩ =
            if 0 ≤ a - d ∧ a - d ≤ c then (if a - d = c then 2 else if a = d then 3 else 6) else 0 := by
          unfold w12T4; dsimp; split_ifs <;> omega
        have hUFS : rhsUFS ⟨a, b, c, d⟩ =
            if a = 0 ∧ -c ≤ d then (if d = 0 then 4 else 6) else 0 := by
          unfold rhsUFS; dsimp; split_ifs <;> omega
        have hT1S : rhsT1S ⟨a, b, c, d⟩ = if d ≤ a then (if d = a ∧ a = 0 then 2 else if d = a ∨ a = 0 then 6 else 12) else 0 := by
          unfold rhsT1S w12Chain; dsimp; split_ifs <;> omega
        rw [hT3, hT4, hUFS, hT1S]; split_ifs <;> omega
      · have hT3 : w12T3 ⟨a, b, c, d⟩ = 0 := by unfold w12T3; dsimp; split_ifs <;> omega
        have hT4 : w12T4 ⟨a, b, c, d⟩ =
            if 0 ≤ a - d ∧ a - d ≤ -b then (if 0 = a - d ∨ a - d = -b then 6 else 12) else 0 := by
          unfold w12T4; dsimp; split_ifs <;> omega
        have hUFS : rhsUFS ⟨a, b, c, d⟩ =
            if a = 0 ∧ -c ≤ d ∧ b + c ≤ 0 then 0 else
              if d ≤ a ∧ a ≤ c + d ∧ b + c ≤ a then (if d = a ∨ a = c + d ∨ b + c = a then 6 else 12) else 0 := by
          unfold rhsUFS; dsimp; split_ifs <;> omega
        have hT1S : rhsT1S ⟨a, b, c, d⟩ = if d ≤ a then (if d = a then 6 else 12) else 0 := by
          unfold rhsT1S w12Chain; dsimp; split_ifs <;> omega
        rw [hT3, hT4, hUFS, hT1S]; split_ifs <;> omega

private theorem int_eq14a (M : Mat2Z) :
    w12T1 M - w12T2 M - w12T3 M - w12T4 M =
      -w12F M - rhsUFS M - rhsU2F M + (w12T1 M - rhsT1S M) := by
  rcases M with ⟨a, b, c, d⟩
  rcases lt_or_ge 0 d with hd | hd
  · exact int_eq14a_d_pos hd
  · rcases le_or_gt d b with hdb | hbd
    · exact int_eq14a_d_nonpos_ge hd hdb
    · exact int_eq14a_d_nonpos_lt hd hbd

private theorem int_eq14b (M : Mat2Z) :
    w12T1 M - w12T2 M - w12T3 M - w12T4 M =
      -w12G M - rhsSGU M + (w12T1 M - w12T2 M) + (w12Corner M - rhsCornerU M) := by
  rcases M with ⟨a, b, c, d⟩
  suffices h : w12T3 ⟨a, b, c, d⟩ + w12T4 ⟨a, b, c, d⟩ =
      w12G ⟨a, b, c, d⟩ + rhsSGU ⟨a, b, c, d⟩ - w12Corner ⟨a, b, c, d⟩ + rhsCornerU ⟨a, b, c, d⟩ by
    omega
  rcases lt_or_ge 0 a with ha | ha
  · have hT3 : w12T3 ⟨a, b, c, d⟩ = 0 := by unfold w12T3; dsimp; split_ifs <;> omega
    have hG : w12G ⟨a, b, c, d⟩ = 0 := by unfold w12G; dsimp; split_ifs <;> omega
    have hCU : rhsCornerU ⟨a, b, c, d⟩ = 0 := by unfold rhsCornerU; dsimp; split_ifs <;> omega
    rw [hT3, hG, hCU]
    unfold w12T4 rhsSGU w12Corner; dsimp; split_ifs <;> omega
  · have hC : w12Corner ⟨a, b, c, d⟩ = 0 := by unfold w12Corner; dsimp; split_ifs <;> omega
    rw [hC]
    rcases lt_or_ge 0 d with hd | hd
    · have hT3 : w12T3 ⟨a, b, c, d⟩ = 0 := by unfold w12T3; dsimp; split_ifs <;> omega
      have hT4 : w12T4 ⟨a, b, c, d⟩ = 0 := by unfold w12T4; dsimp; split_ifs <;> omega
      have hG : w12G ⟨a, b, c, d⟩ = 0 := by unfold w12G; dsimp; split_ifs <;> omega
      have hSGU : rhsSGU ⟨a, b, c, d⟩ = 0 := by unfold rhsSGU; dsimp; split_ifs <;> omega
      have hCU : rhsCornerU ⟨a, b, c, d⟩ = 0 := by unfold rhsCornerU; dsimp; split_ifs <;> omega
      omega
    · rcases le_or_gt c 0 with hc | hc
      · have hT3 : w12T3 ⟨a, b, c, d⟩ = 0 := by unfold w12T3; dsimp; split_ifs <;> omega
        have hT4 : w12T4 ⟨a, b, c, d⟩ = 0 := by unfold w12T4; dsimp; split_ifs <;> omega
        have hG : w12G ⟨a, b, c, d⟩ = 0 := by unfold w12G; dsimp; split_ifs <;> omega
        have hSGU : rhsSGU ⟨a, b, c, d⟩ = 0 := by unfold rhsSGU; dsimp; split_ifs <;> omega
        have hCU : rhsCornerU ⟨a, b, c, d⟩ = 0 := by unfold rhsCornerU; dsimp; split_ifs <;> omega
        omega
      · rcases lt_trichotomy c (-b) with hcb | hcb | hbc
        · have hT4 : w12T4 ⟨a, b, c, d⟩ = 0 := by unfold w12T4; dsimp; split_ifs <;> omega
          have hSGU : rhsSGU ⟨a, b, c, d⟩ = 0 := by unfold rhsSGU; dsimp; split_ifs <;> omega
          have hCU : rhsCornerU ⟨a, b, c, d⟩ = 0 := by unfold rhsCornerU; dsimp; split_ifs <;> omega
          rw [hT4, hSGU, hCU]; unfold w12T3 w12G; dsimp; split_ifs <;> omega
        · rcases lt_or_ge (a - d) 0 with had0 | had0
          · have hT3 : w12T3 ⟨a, b, c, d⟩ = 0 := by unfold w12T3; dsimp; split_ifs <;> omega
            have hT4 : w12T4 ⟨a, b, c, d⟩ = 0 := by unfold w12T4; dsimp; split_ifs <;> omega
            have hG : w12G ⟨a, b, c, d⟩ = 0 := by unfold w12G; dsimp; split_ifs <;> omega
            have hSGU : rhsSGU ⟨a, b, c, d⟩ = 0 := by unfold rhsSGU; dsimp; split_ifs <;> omega
            have hCU : rhsCornerU ⟨a, b, c, d⟩ = 0 := by unfold rhsCornerU; dsimp; split_ifs <;> omega
            omega
          · rcases lt_trichotomy (a - d) c with hadc | hadc | hcad
            · have hT3 : w12T3 ⟨a, b, c, d⟩ = if a = d then 3 else 6 := by
                unfold w12T3; dsimp; split_ifs <;> omega
              have hT4 : w12T4 ⟨a, b, c, d⟩ = if a = d then 3 else 6 := by
                unfold w12T4; dsimp; split_ifs <;> omega
              have hG : w12G ⟨a, b, c, d⟩ = if a = 0 ∧ d = 0 then 3 else if a = d ∨ a = 0 then 6 else 12 := by
                unfold w12G; dsimp; split_ifs <;> omega
              have hSGU : rhsSGU ⟨a, b, c, d⟩ = if a = 0 then (if d = 0 then 3 else 6) else 0 := by
                unfold rhsSGU; dsimp; split_ifs <;> omega
              have hCU : rhsCornerU ⟨a, b, c, d⟩ = 0 := by unfold rhsCornerU; dsimp; split_ifs <;> omega
              rw [hT3, hT4, hG, hSGU, hCU]; split_ifs <;> omega
            · have hT3 : w12T3 ⟨a, b, c, d⟩ = 2 := by unfold w12T3; dsimp; split_ifs <;> omega
              have hT4 : w12T4 ⟨a, b, c, d⟩ = 2 := by unfold w12T4; dsimp; split_ifs <;> omega
              have hG : w12G ⟨a, b, c, d⟩ = 3 := by unfold w12G; dsimp; split_ifs <;> omega
              have hSGU : rhsSGU ⟨a, b, c, d⟩ = 0 := by unfold rhsSGU; dsimp; split_ifs <;> omega
              have hCU : rhsCornerU ⟨a, b, c, d⟩ = 1 := by unfold rhsCornerU; dsimp; split_ifs <;> omega
              rw [hT3, hT4, hG, hSGU, hCU]; omega
            · have hT3 : w12T3 ⟨a, b, c, d⟩ = 0 := by unfold w12T3; dsimp; split_ifs <;> omega
              have hT4 : w12T4 ⟨a, b, c, d⟩ = 0 := by unfold w12T4; dsimp; split_ifs <;> omega
              have hG : w12G ⟨a, b, c, d⟩ = 0 := by unfold w12G; dsimp; split_ifs <;> omega
              have hSGU : rhsSGU ⟨a, b, c, d⟩ = 0 := by unfold rhsSGU; dsimp; split_ifs <;> omega
              have hCU : rhsCornerU ⟨a, b, c, d⟩ = 0 := by unfold rhsCornerU; dsimp; split_ifs <;> omega
              omega
        · have hT3 : w12T3 ⟨a, b, c, d⟩ = 0 := by unfold w12T3; dsimp; split_ifs <;> omega
          have hCU : rhsCornerU ⟨a, b, c, d⟩ = 0 := by unfold rhsCornerU; dsimp; split_ifs <;> omega
          rw [hT3, hCU]; unfold w12T4 w12G rhsSGU; dsimp; split_ifs <;> omega

/-- `T₁ · U = T₂` at every `n ≥ 1`. -/
theorem pzT1_rU_eq_pzT2 {n : ℕ} (hn : 0 < n) : rU (pzT1 n) = pzT2 n := by
  ext M
  rw [rU, actEquiv_apply, pzT1_apply hn, pzT2_apply hn, (det_preserve_all M).2.2.2.2, trans7_T1U]

/-- **PZ2 (Popa–Zagier Lemma 5).** Equation `(12) = (13)` holds at every `n ≥ 1`. -/
theorem pz_lemma5_eq12_eq13 {n : ℕ} (hn : 0 < n) :
    -pzE n + pzH n + (pzX n - lS (rS (pzX n))) +
      (pzY n - lU2 (rU (pzY n))) + (pzZ n - lU2 (rU (pzZ n))) = pzTtilde n := by
  ext M
  simp only [pzTtilde, Finsupp.coe_add, Finsupp.coe_sub, Finsupp.coe_neg, Pi.add_apply,
    Pi.sub_apply, Pi.neg_apply, lS, rS, lU2, rU, actEquiv_apply]
  have hd_ss : (equivRightS.symm (equivLeftS.symm M)).1.det = M.1.det := by
    rw [(det_preserve_all _).2.1, (det_preserve_all M).1]
  have hd_uu : (equivRightU.symm (equivLeftU2.symm M)).1.det = M.1.det := by
    rw [(det_preserve_all _).2.2.2.2, (det_preserve_all M).2.2.2.1]
  rw [pzE_apply hn, pzH_apply hn, pzX_apply hn, pzX_apply hn, pzY_apply hn, pzY_apply hn,
    pzZ_apply hn, pzZ_apply hn, pzT1_apply hn, pzT2_apply hn, pzT3_apply hn, pzT4_apply hn,
    hd_ss, hd_uu, trans1_SXS, trans2_U2YU, trans3_U2ZU]
  split_ifs with hdet
  · have h := congrArg (fun z : ℤ ↦ (z : ℚ) / 12) (int_eq12_eq13 M.1)
    push_cast at h
    linarith
  · ring

/-- **PZ2.** Equation `(14a)` holds at every `n ≥ 1`. -/
theorem pz_eq14a {n : ℕ} (hn : 0 < n) :
    pzTtilde n = -pzF n - lU (rS (pzF n)) - lU2 (pzF n) + (pzT1 n - rS (pzT1 n)) := by
  ext M
  simp only [pzTtilde, Finsupp.coe_add, Finsupp.coe_sub, Finsupp.coe_neg, Pi.add_apply,
    Pi.sub_apply, Pi.neg_apply, lU, lU2, rS, actEquiv_apply]
  have hd_us : (equivRightS.symm (equivLeftU.symm M)).1.det = M.1.det := by
    rw [(det_preserve_all _).2.1, (det_preserve_all M).2.2.1]
  rw [pzT1_apply hn, pzT2_apply hn, pzT3_apply hn, pzT4_apply hn,
    pzF_apply hn, pzF_apply hn, pzF_apply hn, pzT1_apply hn,
    hd_us, (det_preserve_all M).2.2.2.1, (det_preserve_all M).2.1,
    trans5_UFS, trans6_U2F, trans4_T1S]
  split_ifs with hdet
  · have h := congrArg (fun z : ℤ ↦ (z : ℚ) / 12) (int_eq14a M.1)
    push_cast at h
    linarith
  · ring

/-- **PZ2.** Equation `(14b)` holds at every `n ≥ 1`. -/
theorem pz_eq14b {n : ℕ} (hn : 0 < n) :
    pzTtilde n = -pzG n - lS (rU (pzG n)) + (pzT1 n - rU (pzT1 n)) + (pzCorner n - rU (pzCorner n)) := by
  ext M
  simp only [pzTtilde, Finsupp.coe_add, Finsupp.coe_sub, Finsupp.coe_neg, Pi.add_apply,
    Pi.sub_apply, Pi.neg_apply, lS, rU, actEquiv_apply]
  have hd_su : (equivRightU.symm (equivLeftS.symm M)).1.det = M.1.det := by
    rw [(det_preserve_all _).2.2.2.2, (det_preserve_all M).1]
  rw [pzT1_apply hn, pzT2_apply hn, pzT3_apply hn, pzT4_apply hn,
    pzG_apply hn, pzG_apply hn, pzT1_apply hn, pzCorner_apply hn, pzCorner_apply hn,
    hd_su, (det_preserve_all M).2.2.2.2, trans8_SGU, trans7_T1U, trans9_CornerU]
  split_ifs with hdet
  · have h := congrArg (fun z : ℤ ↦ (z : ℚ) / 12) (int_eq14b M.1)
    push_cast at h
    linarith
  · ring

/-- **PZ2 (Popa–Zagier Theorem 4(a), property `(B)`).** At every `n ≥ 1`,
`pzTtilde n * (1 + S) ∈ (1 + U + U²) Rp` and `pzTtilde n * (1 + U + U²) ∈ (1 + S) Rp`. -/
theorem pz_thm4a_propB {n : ℕ} (hn : 0 < n) :
    (∃ ηS : Rp, pzTtilde n + rS (pzTtilde n) = ηS + lU ηS + lU2 ηS) ∧
    (∃ ηU : Rp, pzTtilde n + rU (pzTtilde n) + rU2 (pzTtilde n) = ηU + lS ηU) := by
  constructor
  · refine ⟨-(pzF n + rS (pzF n)), ?_⟩
    have h1 := pz_eq14a hn
    have h2 := congrArg rS h1
    simp only [map_add, map_sub, map_neg, rS_rS, ← lU_comm_rS, ← lU2_comm_rS] at h2
    have h12 := congrArg₂ (· + ·) h1 h2
    rw [h12]
    ext M; simp only [map_add, map_neg, Finsupp.coe_add, Finsupp.coe_sub, Finsupp.coe_neg,
      Pi.add_apply, Pi.sub_apply, Pi.neg_apply]; ring
  · refine ⟨-(pzG n + rU (pzG n) + rU2 (pzG n)), ?_⟩
    have h1 := pz_eq14b hn
    have h2 := congrArg rU h1
    have h3 := congrArg rU2 h1
    simp only [map_add, map_sub, map_neg, rU_rU, ← lS_comm_rU] at h2
    simp only [map_add, map_sub, map_neg, rU2_rU, ← lS_comm_rU2] at h3
    have h123 := congrArg₂ (· + ·) (congrArg₂ (· + ·) h1 h2) h3
    rw [h123]
    ext M; simp only [map_add, map_neg, Finsupp.coe_add, Finsupp.coe_sub, Finsupp.coe_neg,
      Pi.add_apply, Pi.sub_apply, Pi.neg_apply]; ring

/-! ### Coset sums at a prime `p` (`PZ2`, Theorem 4(b)) -/

/-- Sum of coefficients of `ξ : Rp` on a matrix predicate `P`. -/
noncomputable def sliceSum (P : Mat2Z → Prop) [DecidablePred P] (ξ : Rp) : ℚ :=
  ξ.sum fun M c ↦ if P M.1 then c else 0

/-- Total sum of all coefficients of `ξ : Rp`. -/
noncomputable def totalSum (ξ : Rp) : ℚ :=
  ξ.sum fun _ c ↦ c

theorem sliceSum_add (P : Mat2Z → Prop) [DecidablePred P] (ξ η : Rp) :
    sliceSum P (ξ + η) = sliceSum P ξ + sliceSum P η := by
  unfold sliceSum
  exact Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by split_ifs <;> ring)

theorem sliceSum_neg (P : Mat2Z → Prop) [DecidablePred P] (ξ : Rp) :
    sliceSum P (-ξ) = -sliceSum P ξ := by
  unfold sliceSum
  rw [Finsupp.sum_neg_index (fun _ ↦ by simp)]
  unfold Finsupp.sum
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  dsimp
  split_ifs <;> ring

theorem sliceSum_sub (P : Mat2Z → Prop) [DecidablePred P] (ξ η : Rp) :
    sliceSum P (ξ - η) = sliceSum P ξ - sliceSum P η := by
  rw [sub_eq_add_neg, sliceSum_add, sliceSum_neg, sub_eq_add_neg]

theorem totalSum_eq_sliceSum_true (ξ : Rp) : totalSum ξ = sliceSum (fun _ ↦ True) ξ := by
  unfold totalSum sliceSum; simp

theorem sliceSum_actEquiv (P : Mat2Z → Prop) [DecidablePred P] (e : CanonMat ≃ CanonMat) (ξ : Rp) :
    sliceSum P (actEquiv e ξ) =
      ξ.sum (fun M c ↦ if P (e M).1 then c else 0) := by
  unfold sliceSum actEquiv
  change (Finsupp.mapDomain e ξ).sum (fun M c ↦ if P M.1 then c else 0) = _
  rw [Finsupp.sum_mapDomain_index (fun _ ↦ by simp) (fun _ _ _ ↦ by split_ifs <;> ring)]

theorem totalSum_actEquiv (e : CanonMat ≃ CanonMat) (ξ : Rp) :
    totalSum (actEquiv e ξ) = totalSum ξ := by
  rw [totalSum_eq_sliceSum_true, totalSum_eq_sliceSum_true, sliceSum_actEquiv]
  rfl

theorem sliceSum_mkCone (P : Mat2Z → Prop) [DecidablePred P] (w12 : Mat2Z → ℤ) (n : ℕ) :
    sliceSum P (mkCone w12 n) =
      ∑ M ∈ canonBox n, if P M.1 then (w12 M.1 : ℚ) / 12 else 0 := by
  unfold mkCone
  induction canonBox n using Finset.cons_induction with
  | empty => simp [sliceSum]
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, sliceSum_add, ih]
    congr 1
    unfold sliceSum
    rw [Finsupp.sum_single_index (by simp)]

/-- Right coset slice `K₀(p) = {p ∣ c ∧ p ∣ d}`. -/
def inCosetK0 (p : ℕ) (M : Mat2Z) : Prop := (p : ℤ) ∣ M.c ∧ (p : ℤ) ∣ M.d

instance (p : ℕ) (M : Mat2Z) : Decidable (inCosetK0 p M) :=
  inferInstanceAs (Decidable ((p : ℤ) ∣ M.c ∧ (p : ℤ) ∣ M.d))

/-- Right coset slice `K_{1, r}(p) = {p ∣ (a - r c) ∧ p ∣ (b - r d)}`. -/
def inCosetK1 (p : ℕ) (r : ℤ) (M : Mat2Z) : Prop :=
  (p : ℤ) ∣ (M.a - r * M.c) ∧ (p : ℤ) ∣ (M.b - r * M.d)

instance (p : ℕ) (r : ℤ) (M : Mat2Z) : Decidable (inCosetK1 p r M) :=
  inferInstanceAs (Decidable ((p : ℤ) ∣ (M.a - r * M.c) ∧ (p : ℤ) ∣ (M.b - r * M.d)))

private theorem norm_entries_pm (M : Mat2Z) :
    (M.norm = M) ∨ (M.norm = M.neg) := by
  unfold Mat2Z.norm; split_ifs with h
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem inCosetK0_right_inv (p : ℕ) (G : Mat2Z) (M : CanonMat) (hdG : G.det = 1) :
    inCosetK0 p (M.1.mul G).norm ↔ inCosetK0 p M.1 := by
  have fwd : ∀ X Y : Mat2Z, inCosetK0 p X → inCosetK0 p (X.mul Y).norm := by
    rintro X Y ⟨hc, hd⟩
    rcases norm_entries_pm (X.mul Y) with heq | heq <;>
      rw [heq] <;> simp only [inCosetK0, Mat2Z.mul, Mat2Z.neg]
    · exact ⟨dvd_add (dvd_mul_of_dvd_left hc _) (dvd_mul_of_dvd_left hd _),
             dvd_add (dvd_mul_of_dvd_left hc _) (dvd_mul_of_dvd_left hd _)⟩
    · exact ⟨dvd_neg.mpr (dvd_add (dvd_mul_of_dvd_left hc _) (dvd_mul_of_dvd_left hd _)),
             dvd_neg.mpr (dvd_add (dvd_mul_of_dvd_left hc _) (dvd_mul_of_dvd_left hd _))⟩
  constructor
  · intro h
    let H : Mat2Z := ⟨G.d, -G.b, -G.c, G.a⟩
    have hstep := fwd (M.1.mul G).norm H h
    have hnorm : ((M.1.mul G).norm.mul H).norm = M.1 := by
      have hdH : H.det = 1 := by unfold Mat2Z.det at hdG ⊢; dsimp [H]; linarith
      rw [norm_mul_norm_right M.1 G H hdG hdH M.2.1]
      have hGH : G.mul H = matI := by
        unfold Mat2Z.det at hdG
        ext <;> simp [Mat2Z.mul, H, matI] <;> linarith
      rw [hGH, (mul_isPM1_norm M.2.1 (Or.inl rfl)).2, Mat2Z.norm_eq_self_of_isCanon M.2.2]
    rwa [hnorm] at hstep
  · exact fwd M.1 G

private theorem inCosetK1_right_inv (p : ℕ) (r : ℤ) (G : Mat2Z) (M : CanonMat) (hdG : G.det = 1) :
    inCosetK1 p r (M.1.mul G).norm ↔ inCosetK1 p r M.1 := by
  have fwd : ∀ X Y : Mat2Z, inCosetK1 p r X → inCosetK1 p r (X.mul Y).norm := by
    rintro X Y ⟨ha, hb⟩
    have h1 : (p : ℤ) ∣ ((X.mul Y).a - r * (X.mul Y).c) := by
      have hid : (X.mul Y).a - r * (X.mul Y).c = (X.a - r * X.c) * Y.a + (X.b - r * X.d) * Y.c := by
        simp [Mat2Z.mul]; ring
      rw [hid]; exact dvd_add (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_left hb _)
    have h2 : (p : ℤ) ∣ ((X.mul Y).b - r * (X.mul Y).d) := by
      have hid : (X.mul Y).b - r * (X.mul Y).d = (X.a - r * X.c) * Y.b + (X.b - r * X.d) * Y.d := by
        simp [Mat2Z.mul]; ring
      rw [hid]; exact dvd_add (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_left hb _)
    rcases norm_entries_pm (X.mul Y) with heq | heq <;> rw [heq]
    · exact ⟨h1, h2⟩
    · unfold inCosetK1 Mat2Z.neg; dsimp
      refine ⟨?_, ?_⟩
      · have : -((X.mul Y).a) - r * -((X.mul Y).c) = -((X.mul Y).a - r * (X.mul Y).c) := by ring
        rw [this]; exact dvd_neg.mpr h1
      · have : -((X.mul Y).b) - r * -((X.mul Y).d) = -((X.mul Y).b - r * (X.mul Y).d) := by ring
        rw [this]; exact dvd_neg.mpr h2
  constructor
  · intro h
    let H : Mat2Z := ⟨G.d, -G.b, -G.c, G.a⟩
    have hstep := fwd (M.1.mul G).norm H h
    have hnorm : ((M.1.mul G).norm.mul H).norm = M.1 := by
      have hdH : H.det = 1 := by unfold Mat2Z.det at hdG ⊢; dsimp [H]; linarith
      rw [norm_mul_norm_right M.1 G H hdG hdH M.2.1]
      have hGH : G.mul H = matI := by
        unfold Mat2Z.det at hdG
        ext <;> simp [Mat2Z.mul, H, matI] <;> linarith
      rw [hGH, (mul_isPM1_norm M.2.1 (Or.inl rfl)).2, Mat2Z.norm_eq_self_of_isCanon M.2.2]
    rwa [hnorm] at hstep
  · exact fwd M.1 G

/-- **PZ2 (Popa–Zagier Theorem 4(b) on `K₀`).** At every integer `m ≥ 2`, `⟨pzTtilde m, K₀(m)⟩ = -1`. -/
theorem pz_thm4b_cosetK0 {m : ℕ} (hm : 2 ≤ m) :
    sliceSum (inCosetK0 m) (pzTtilde m) = -1 := by
  have hm0 : 0 < m := by omega
  unfold pzTtilde
  rw [sliceSum_sub, sliceSum_sub, sliceSum_sub, ← pzT1_rU_eq_pzT2 hm0]
  have h12 : sliceSum (inCosetK0 m) (pzT1 m) = sliceSum (inCosetK0 m) (rU (pzT1 m)) := by
    rw [rU, sliceSum_actEquiv]
    unfold sliceSum
    refine Finsupp.sum_congr fun M _ ↦ ?_
    have hiff : inCosetK0 m (equivRightU M).1 ↔ inCosetK0 m M.1 :=
      inCosetK0_right_inv m matU M (by decide)
    by_cases h : inCosetK0 m M.1 <;> simp [hiff, h]
  have h3 : sliceSum (inCosetK0 m) (pzT3 m) = 0 := by
    rw [pzT3, sliceSum_mkCone]
    refine Finset.sum_eq_zero fun M hM ↦ ?_
    split_ifs with hK
    · have hdet := ((mem_canonBox_iff hm0 M).mp hM).1
      rcases hK with ⟨⟨c', hc'⟩, _⟩
      suffices hw : w12T3 M.1 = 0 by simp [hw]
      by_contra hne
      unfold w12T3 at hne
      rcases ite_ne_zero_imp hne with ⟨ha0, hc0, had0, _, hcb⟩
      have hm2 : (2 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
      have hc'_pos : 1 ≤ c' := by nlinarith
      have hmc : (m : ℤ) ≤ M.1.c := by nlinarith
      have hmb : (m : ℤ) ≤ -M.1.b := by omega
      have hprod : (m : ℤ) ^ 2 ≤ (-M.1.b) * M.1.c := by nlinarith
      have had_nn : 0 ≤ M.1.a * M.1.d := by nlinarith
      have hm_eq : M.1.a * M.1.d + (-M.1.b) * M.1.c = (m : ℤ) := by unfold Mat2Z.det at hdet; nlinarith
      nlinarith
    · rfl
  have h4 : sliceSum (inCosetK0 m) (pzT4 m) = 1 := by
    rw [pzT4, sliceSum_mkCone]
    have hM0_det : (Mat2Z.mk 0 (-1) (m : ℤ) 0).det = (m : ℤ) := by unfold Mat2Z.det; dsimp; ring
    have hM1_det : (Mat2Z.mk 1 (-1) (m : ℤ) 0).det = (m : ℤ) := by unfold Mat2Z.det; dsimp; ring
    let M0 : CanonMat := ⟨⟨0, -1, (m : ℤ), 0⟩, by rw [hM0_det]; exact_mod_cast hm0, Or.inl (by dsimp; exact_mod_cast hm0)⟩
    let M1 : CanonMat := ⟨⟨1, -1, (m : ℤ), 0⟩, by rw [hM1_det]; exact_mod_cast hm0, Or.inl (by dsimp; exact_mod_cast hm0)⟩
    have hM0_mem : M0 ∈ canonBox m := by
      rw [mem_canonBox_iff hm0]; refine ⟨hM0_det, ?_, ?_, ?_, ?_⟩ <;> dsimp [M0] <;> rw [abs_le] <;> omega
    have hM1_mem : M1 ∈ canonBox m := by
      rw [mem_canonBox_iff hm0]; refine ⟨hM1_det, ?_, ?_, ?_, ?_⟩ <;> dsimp [M1] <;> rw [abs_le] <;> omega
    have hne01 : M0 ≠ M1 := by intro h; have := congrArg (fun x : CanonMat ↦ x.1.a) h; dsimp [M0, M1] at this; omega
    have hsupp : ∀ M ∈ canonBox m, (if inCosetK0 m M.1 then (w12T4 M.1 : ℚ) / 12 else 0) ≠ 0 →
        M = M0 ∨ M = M1 := by
      intro M hM hval
      have hK : inCosetK0 m M.1 := by by_contra hnK; rw [ifNeg hnK] at hval; exact hval rfl
      rw [ifPos hK] at hval
      have hw : w12T4 M.1 ≠ 0 := by intro hz; simp [hz] at hval
      have hdet := ((mem_canonBox_iff hm0 M).mp hM).1
      unfold Mat2Z.det at hdet
      rcases hK with ⟨⟨c', hc'⟩, ⟨d', hd'⟩⟩
      unfold w12T4 at hw
      rcases ite_ne_zero_imp hw with ⟨hd0, hb0, had0, hadb, hbc⟩
      have hm2 : (2 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
      have hd'_le : d' ≤ 0 := by nlinarith
      have hd'_zero : d' = 0 := by
        by_contra hdnz
        have hd'_neg : d' ≤ -1 := by omega
        have hmd_pos : (m : ℤ) ≤ -(M.1.d) := by nlinarith
        have hc'_pos : 1 ≤ c' := by nlinarith
        have hc_ge : (m : ℤ) ≤ M.1.c := by nlinarith
        rcases lt_or_ge M.1.a 0 with ha_neg | ha_nn
        · have had_ge : (m : ℤ) ≤ M.1.a * M.1.d := by nlinarith
          have hbc_ge : (m : ℤ) ≤ (-M.1.b) * M.1.c := by nlinarith
          nlinarith
        · have hb_ge : (m : ℤ) ≤ -M.1.b := by omega
          have h4det : 4 * (M.1.a * M.1.d - M.1.b * M.1.c) =
              4 * (-M.1.b) * (M.1.c - (-M.1.b)) + (2 * (-M.1.b) + M.1.d) ^ 2 +
              4 * (-M.1.d) * (-M.1.b - (M.1.a - M.1.d)) + 3 * M.1.d ^ 2 := by ring
          have h1_nn : 0 ≤ 4 * (-M.1.b) * (M.1.c - (-M.1.b)) := by nlinarith
          have h2_nn : 0 ≤ 4 * (-M.1.d) * (-M.1.b - (M.1.a - M.1.d)) := by nlinarith
          have h3_ge : 3 * (m : ℤ) ^ 2 ≤ 3 * M.1.d ^ 2 := by nlinarith
          nlinarith
      have hd_eq : M.1.d = 0 := by rw [hd', hd'_zero, mul_zero]
      have hbc_eq : (-M.1.b) * c' = 1 := by
        have : (m : ℤ) * ((-M.1.b) * c') = (m : ℤ) * 1 := by nlinarith
        exact mul_left_cancel₀ (by omega) this
      have hc'_pos : 1 ≤ c' := by
        by_contra h
        have hc'0 : c' ≤ 0 := by omega
        nlinarith
      have hb_le : -M.1.b ≤ 1 := by nlinarith
      have hb_eq : M.1.b = -1 := by omega
      have hc'_eq : c' = 1 := by rw [hb_eq] at hbc_eq; linarith
      have hc_eq : M.1.c = (m : ℤ) := by rw [hc', hc'_eq, mul_one]
      have ha_bounds : 0 ≤ M.1.a ∧ M.1.a ≤ 1 := by omega
      rcases eq_or_lt_of_le ha_bounds.1 with ha0' | ha1'
      · left; apply Subtype.ext; ext <;> dsimp [M0] <;> omega
      · right; apply Subtype.ext; ext <;> dsimp [M1] <;> omega
    have hsub : ({M0, M1} : Finset CanonMat) ⊆ canonBox m := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    rw [← Finset.sum_subset hsub (fun x hx hnot ↦ by
      by_contra hnz
      rcases hsupp x hx hnz with rfl | rfl <;> simp at hnot)]
    rw [Finset.sum_pair hne01]
    have hK0 : inCosetK0 m M0.1 := ⟨⟨1, by dsimp [M0]; ring⟩, ⟨0, by dsimp [M0]; ring⟩⟩
    have hK1 : inCosetK0 m M1.1 := ⟨⟨1, by dsimp [M1]; ring⟩, ⟨0, by dsimp [M1]; ring⟩⟩
    have hw0 : w12T4 M0.1 = 6 := by
      unfold w12T4; dsimp [M0]
      have hm2 : (2 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
      split_ifs <;> omega
    have hw1 : w12T4 M1.1 = 6 := by
      unfold w12T4; dsimp [M1]
      have hm2 : (2 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
      split_ifs <;> omega
    rw [ifPos hK0, ifPos hK1, hw0, hw1]
    norm_num
  linarith

private theorem propB_left_invariance {n : ℕ} (hn : 0 < n) (P : Mat2Z → Prop) [DecidablePred P]
    (hPS : ∀ M : CanonMat, P (equivRightS M).1 ↔ P M.1)
    (hPU : ∀ M : CanonMat, P (equivRightU M).1 ↔ P M.1) :
    sliceSum P (pzTtilde n) = sliceSum (fun M ↦ P (matU.mul M).norm) (pzTtilde n) ∧
    sliceSum P (pzTtilde n) = sliceSum (fun M ↦ P (matS.mul M).norm) (pzTtilde n) := by
  obtain ⟨⟨ηS, hS⟩, ⟨ηU, hU⟩⟩ := pz_thm4a_propB hn
  have hrS_eq : ∀ ξ : Rp, sliceSum P (rS ξ) = sliceSum P ξ := fun ξ ↦ by
    rw [rS, sliceSum_actEquiv]; unfold sliceSum
    refine Finsupp.sum_congr fun M _ ↦ ?_
    by_cases h : P M.1 <;> simp [hPS M, h]
  have hrU_eq : ∀ ξ : Rp, sliceSum P (rU ξ) = sliceSum P ξ := fun ξ ↦ by
    rw [rU, sliceSum_actEquiv]; unfold sliceSum
    refine Finsupp.sum_congr fun M _ ↦ ?_
    by_cases h : P M.1 <;> simp [hPU M, h]
  have hrU2_eq : ∀ ξ : Rp, sliceSum P (rU2 ξ) = sliceSum P ξ := fun ξ ↦ by
    rw [← rU_rU, hrU_eq, hrU_eq]
  constructor
  · have hkill : (pzTtilde n + rS (pzTtilde n)) - lU (pzTtilde n + rS (pzTtilde n)) = 0 := by
      rw [hS, map_add, map_add, lU_lU, lU_lU2]
      ext M; simp only [Finsupp.coe_add, Finsupp.coe_sub, Finsupp.coe_zero, Pi.add_apply, Pi.sub_apply, Pi.zero_apply]; ring
    have hsum0 : sliceSum P ((pzTtilde n + rS (pzTtilde n)) - lU (pzTtilde n + rS (pzTtilde n))) = 0 := by
      rw [hkill]; simp [sliceSum]
    rw [sliceSum_sub, sliceSum_add, hrS_eq] at hsum0
    have hlU_sum : sliceSum P (lU (pzTtilde n + rS (pzTtilde n))) =
        2 * sliceSum (fun M ↦ P (matU.mul M).norm) (pzTtilde n) := by
      have hcomm : lU (pzTtilde n + rS (pzTtilde n)) = lU (pzTtilde n) + rS (lU (pzTtilde n)) := by
        rw [map_add, lU_comm_rS]
      rw [hcomm, sliceSum_add, hrS_eq, lU, sliceSum_actEquiv]
      unfold sliceSum
      have heq : (pzTtilde n).sum (fun M c ↦ if P (equivLeftU M).1 then c else 0) =
          (pzTtilde n).sum (fun M c ↦ if P (matU.mul M.1).norm then c else 0) := rfl
      rw [heq]; ring
    linarith
  · have hkill : (pzTtilde n + rU (pzTtilde n) + rU2 (pzTtilde n)) -
        lS (pzTtilde n + rU (pzTtilde n) + rU2 (pzTtilde n)) = 0 := by
      rw [hU, map_add, lS_lS]
      ext M; simp only [Finsupp.coe_add, Finsupp.coe_sub, Finsupp.coe_zero, Pi.add_apply, Pi.sub_apply, Pi.zero_apply]; ring
    have hsum0 : sliceSum P ((pzTtilde n + rU (pzTtilde n) + rU2 (pzTtilde n)) -
        lS (pzTtilde n + rU (pzTtilde n) + rU2 (pzTtilde n))) = 0 := by
      rw [hkill]; simp [sliceSum]
    rw [sliceSum_sub, sliceSum_add, sliceSum_add, hrU_eq, hrU2_eq] at hsum0
    have hlS_sum : sliceSum P (lS (pzTtilde n + rU (pzTtilde n) + rU2 (pzTtilde n))) =
        3 * sliceSum (fun M ↦ P (matS.mul M).norm) (pzTtilde n) := by
      have hcomm : lS (pzTtilde n + rU (pzTtilde n) + rU2 (pzTtilde n)) =
          lS (pzTtilde n) + rU (lS (pzTtilde n)) + rU2 (lS (pzTtilde n)) := by
        rw [map_add, map_add, lS_comm_rU, lS_comm_rU2]
      rw [hcomm, sliceSum_add, sliceSum_add, hrU_eq, hrU2_eq, lS, sliceSum_actEquiv]
      unfold sliceSum
      have heq : (pzTtilde n).sum (fun M c ↦ if P (equivLeftS M).1 then c else 0) =
          (pzTtilde n).sum (fun M c ↦ if P (matS.mul M.1).norm then c else 0) := rfl
      rw [heq]; ring
    linarith

private theorem cosetK1_eq_cosetK0 {p : ℕ} (hp : p.Prime) :
    ∀ r : ℕ, sliceSum (inCosetK1 p (r : ℤ)) (pzTtilde p) = -1
  | 0 => by
    have hinv := (propB_left_invariance hp.pos (inCosetK0 p)
      (fun M ↦ inCosetK0_right_inv p matS M (by decide))
      (fun M ↦ inCosetK0_right_inv p matU M (by decide))).2
    rw [pz_thm4b_cosetK0 hp.two_le] at hinv
    rw [hinv]
    unfold sliceSum
    refine Finsupp.sum_congr fun M _ ↦ ?_
    push_cast
    have hiff : inCosetK1 p 0 M.1 ↔ inCosetK0 p (matS.mul M.1).norm := by
      rcases norm_entries_pm (matS.mul M.1) with heq | heq <;>
        rw [heq] <;> simp [inCosetK1, inCosetK0, matS, Mat2Z.mul, Mat2Z.neg]
    by_cases h : inCosetK1 p 0 M.1
    · rw [ifPos h, ifPos (hiff.mp h)]
    · rw [ifNeg h, ifNeg (mt hiff.mpr h)]
  | r + 1 => by
    have ih := cosetK1_eq_cosetK0 hp r
    let P1 := inCosetK1 p ((r : ℤ) + 1)
    have hU := (propB_left_invariance hp.pos P1
      (fun M ↦ inCosetK1_right_inv p ((r : ℤ) + 1) matS M (by decide))
      (fun M ↦ inCosetK1_right_inv p ((r : ℤ) + 1) matU M (by decide))).1
    let PU : Mat2Z → Prop := fun M ↦ P1 (matU.mul M).norm
    have hdU : matU.det = 1 := by decide
    have hPU_S : ∀ M : CanonMat, PU (equivRightS M).1 ↔ PU M.1 := fun M ↦ by
      dsimp [PU]
      change P1 (matU.mul (M.1.mul matS).norm).norm ↔ P1 (matU.mul M.1).norm
      rw [← norm_mul_comm_lr matU matS M.1 hdU (by decide) M.2.1]
      exact inCosetK1_right_inv p ((r : ℤ) + 1) matS ⟨(matU.mul M.1).norm,
        by rw [Mat2Z.det_norm, Mat2Z.det_mul, hdU, one_mul]; exact M.2.1,
        Mat2Z.isCanon_norm_of_det_pos (by rw [Mat2Z.det_mul, hdU, one_mul]; exact M.2.1)⟩ (by decide)
    have hPU_U : ∀ M : CanonMat, PU (equivRightU M).1 ↔ PU M.1 := fun M ↦ by
      dsimp [PU]
      change P1 (matU.mul (M.1.mul matU).norm).norm ↔ P1 (matU.mul M.1).norm
      rw [← norm_mul_comm_lr matU matU M.1 hdU hdU M.2.1]
      exact inCosetK1_right_inv p ((r : ℤ) + 1) matU ⟨(matU.mul M.1).norm,
        by rw [Mat2Z.det_norm, Mat2Z.det_mul, hdU, one_mul]; exact M.2.1,
        Mat2Z.isCanon_norm_of_det_pos (by rw [Mat2Z.det_mul, hdU, one_mul]; exact M.2.1)⟩ hdU
    have hUS := (propB_left_invariance hp.pos PU hPU_S hPU_U).2
    have hcomb : sliceSum (inCosetK1 p ((r + 1 : ℕ) : ℤ)) (pzTtilde p) =
        sliceSum (fun M ↦ P1 (matU.mul (matS.mul M).norm).norm) (pzTtilde p) := by
      push_cast; exact hU.trans hUS
    rw [hcomb, ← ih]
    unfold sliceSum
    refine Finsupp.sum_congr fun M _ ↦ ?_
    have hT : (matU.mul (matS.mul M.1).norm).norm = (matT.mul M.1).norm := by
      rw [norm_mul_norm_left matU matS M.1 hdU (by decide) M.2.1]
      have h : matU.mul matS = matT.neg := by decide
      have hdT : matT.det = 1 := by decide
      rw [h, Mat2Z.neg_mul, Mat2Z.norm_neg_of_det_pos (by rw [Mat2Z.det_mul, hdT, one_mul]; exact M.2.1)]
    have hiff : P1 (matU.mul (matS.mul M.1).norm).norm ↔ inCosetK1 p (r : ℤ) M.1 := by
      rw [hT]
      rcases norm_entries_pm (matT.mul M.1) with heq | heq <;> rw [heq]
      · simp only [P1, inCosetK1, matT, Mat2Z.mul, one_mul, zero_mul, zero_add]
        have h1 : M.1.a + M.1.c - ((r : ℤ) + 1) * M.1.c = M.1.a - (r : ℤ) * M.1.c := by ring
        have h2 : M.1.b + M.1.d - ((r : ℤ) + 1) * M.1.d = M.1.b - (r : ℤ) * M.1.d := by ring
        rw [h1, h2]
      · simp only [P1, inCosetK1, matT, Mat2Z.mul, Mat2Z.neg, one_mul, zero_mul, zero_add]
        have h1 : -(M.1.a + M.1.c) - ((r : ℤ) + 1) * (-M.1.c) = -(M.1.a - (r : ℤ) * M.1.c) := by ring
        have h2 : -(M.1.b + M.1.d) - ((r : ℤ) + 1) * (-M.1.d) = -(M.1.b - (r : ℤ) * M.1.d) := by ring
        rw [h1, h2, dvd_neg, dvd_neg]
    dsimp only
    by_cases h : inCosetK1 p (r : ℤ) M.1
    · rw [ifPos (hiff.mpr h), ifPos h]
    · rw [ifNeg (mt hiff.mp h), ifNeg h]

private theorem coset_partition_prime {p : ℕ} (hp : p.Prime) {M : Mat2Z} (hdet : M.det = (p : ℤ)) :
    (if inCosetK0 p M then (1 : ℚ) else 0) +
      ∑ r ∈ Finset.range p, (if inCosetK1 p (r : ℤ) M then (1 : ℚ) else 0) = 1 := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  by_cases h0 : inCosetK0 p M
  · rw [ifPos h0]
    suffices hsum : ∑ r ∈ Finset.range p, (if inCosetK1 p (r : ℤ) M then (1 : ℚ) else 0) = 0 by linarith
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    refine ifNeg ?_; rintro ⟨ha, hb⟩
    rcases h0 with ⟨hc, hd⟩
    have ha' : (p : ℤ) ∣ M.a := by
      have := dvd_add ha (dvd_mul_of_dvd_right hc (r : ℤ))
      have heq : M.a - (r : ℤ) * M.c + (r : ℤ) * M.c = M.a := by ring
      rwa [heq] at this
    have hb' : (p : ℤ) ∣ M.b := by
      have := dvd_add hb (dvd_mul_of_dvd_right hd (r : ℤ))
      have heq : M.b - (r : ℤ) * M.d + (r : ℤ) * M.d = M.b := by ring
      rwa [heq] at this
    rcases ha' with ⟨a', ha'⟩; rcases hb' with ⟨b', hb'⟩
    rcases hc with ⟨c', hc'⟩; rcases hd with ⟨d', hd'⟩
    have hp2' : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
    have hp2 : (p : ℤ) * (a' * d' - b' * c') = 1 := by
      have : (p : ℤ) * ((p : ℤ) * (a' * d' - b' * c')) = (p : ℤ) * 1 := by
        unfold Mat2Z.det at hdet; rw [ha', hb', hc', hd'] at hdet; nlinarith
      exact mul_left_cancel₀ (by omega) this
    have hpos : 1 ≤ a' * d' - b' * c' := by nlinarith
    nlinarith
  · rw [ifNeg h0, zero_add]
    have : Fact p.Prime := ⟨hp⟩
    have hex : ∃ r₀ ∈ Finset.range p, inCosetK1 p (r₀ : ℤ) M := by
      by_cases hpc : (p : ℤ) ∣ M.c
      · have hpd : ¬ ((p : ℤ) ∣ M.d) := fun hd ↦ h0 ⟨hpc, hd⟩
        have hpa : (p : ℤ) ∣ M.a := by
          have had : (p : ℤ) ∣ M.a * M.d := by
            rcases hpc with ⟨k, hk⟩
            refine ⟨1 + M.b * k, ?_⟩
            unfold Mat2Z.det at hdet; rw [hk] at hdet; linear_combination hdet
          exact (hpZ.dvd_or_dvd had).resolve_right hpd
        let z : ZMod p := (M.b : ZMod p) * ((M.d : ZMod p))⁻¹
        refine ⟨z.val, Finset.mem_range.mpr (ZMod.val_lt z), ?_, ?_⟩
        · exact dvd_sub hpa (dvd_mul_of_dvd_right hpc _)
        · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast
          have hd_nz : (M.d : ZMod p) ≠ 0 := by
            intro hz; exact hpd ((ZMod.intCast_zmod_eq_zero_iff_dvd M.d p).mp hz)
          rw [ZMod.natCast_zmod_val z]
          dsimp [z]
          rw [mul_assoc, inv_mul_cancel₀ hd_nz, mul_one, sub_self]
      · let z : ZMod p := (M.a : ZMod p) * ((M.c : ZMod p))⁻¹
        refine ⟨z.val, Finset.mem_range.mpr (ZMod.val_lt z), ?_, ?_⟩
        · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast
          have hc_nz : (M.c : ZMod p) ≠ 0 := by
            intro hz; exact hpc ((ZMod.intCast_zmod_eq_zero_iff_dvd M.c p).mp hz)
          rw [ZMod.natCast_zmod_val z]
          dsimp [z]
          rw [mul_assoc, inv_mul_cancel₀ hc_nz, mul_one, sub_self]
        · have hac : (p : ℤ) ∣ (M.a - (z.val : ℤ) * M.c) := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
            have hc_nz : (M.c : ZMod p) ≠ 0 := fun hz ↦ hpc ((ZMod.intCast_zmod_eq_zero_iff_dvd M.c p).mp hz)
            rw [ZMod.natCast_zmod_val z]; dsimp [z]
            rw [mul_assoc, inv_mul_cancel₀ hc_nz, mul_one, sub_self]
          have hmul : (p : ℤ) ∣ M.c * (M.b - (z.val : ℤ) * M.d) := by
            rcases hac with ⟨k, hk⟩
            refine ⟨k * M.d - 1, ?_⟩
            unfold Mat2Z.det at hdet; linear_combination -hdet + M.d * hk
          exact (hpZ.dvd_or_dvd hmul).resolve_left hpc
    rcases hex with ⟨r₀, hr₀, hK₀⟩
    rw [Finset.sum_eq_single r₀]
    · simp [hK₀]
    · intro r hr hne
      refine ifNeg ?_; rintro ⟨ha1, hb1⟩
      rcases hK₀ with ⟨ha0, hb0⟩
      have hdc : (p : ℤ) ∣ ((r : ℤ) - (r₀ : ℤ)) * M.c := by
        have := dvd_sub ha0 ha1
        have heq : M.a - (r₀ : ℤ) * M.c - (M.a - (r : ℤ) * M.c) = ((r : ℤ) - (r₀ : ℤ)) * M.c := by ring
        rwa [heq] at this
      have hdd : (p : ℤ) ∣ ((r : ℤ) - (r₀ : ℤ)) * M.d := by
        have := dvd_sub hb0 hb1
        have heq : M.b - (r₀ : ℤ) * M.d - (M.b - (r : ℤ) * M.d) = ((r : ℤ) - (r₀ : ℤ)) * M.d := by ring
        rwa [heq] at this
      have hnot_r : ¬ ((p : ℤ) ∣ ((r : ℤ) - (r₀ : ℤ))) := by
        rintro ⟨k, hk⟩
        have hp_pos : (0 : ℤ) < p := by exact_mod_cast hp.pos
        have hr_lt := Finset.mem_range.mp hr
        have hr₀_lt := Finset.mem_range.mp hr₀
        have hr_z : (0 : ℤ) ≤ r ∧ (r : ℤ) < p := ⟨Nat.cast_nonneg r, by exact_mod_cast hr_lt⟩
        have hr₀_z : (0 : ℤ) ≤ r₀ ∧ (r₀ : ℤ) < p := ⟨Nat.cast_nonneg r₀, by exact_mod_cast hr₀_lt⟩
        have hk_lt : k < 1 := by
          by_contra h
          have : (p : ℤ) ≤ (p : ℤ) * k := le_mul_of_one_le_right hp_pos.le (by omega)
          omega
        have hk_gt : -1 < k := by
          by_contra h
          have : (p : ℤ) * k ≤ (p : ℤ) * (-1) := mul_le_mul_of_nonneg_left (by omega) hp_pos.le
          omega
        have hk0 : k = 0 := by omega
        have hr_eq : (r : ℤ) = (r₀ : ℤ) := by rw [hk0, mul_zero] at hk; omega
        exact hne (Nat.cast_injective hr_eq)
      exact h0 ⟨(hpZ.dvd_or_dvd hdc).resolve_left hnot_r, (hpZ.dvd_or_dvd hdd).resolve_left hnot_r⟩
    · intro hnot; exact False.elim (hnot hr₀)

/-- **PZ2 (Popa–Zagier Theorem 4(b), total sum at prime `p`).**
The sum of all coefficients of `pzTtilde p` across the `p + 1` right coset slices is `-(p + 1)`. -/
theorem pz_totalSum_prime {p : ℕ} (hp : p.Prime) :
    totalSum (pzTtilde p) = -((p : ℚ) + 1) := by
  have hsupp : ∀ M ∈ (pzTtilde p).support, M.1.det = (p : ℤ) := by
    intro M hM
    have hnz : pzTtilde p M ≠ 0 := Finsupp.mem_support_iff.mp hM
    by_contra hne
    simp [pzTtilde, pzT1_apply hp.pos, pzT2_apply hp.pos, pzT3_apply hp.pos, pzT4_apply hp.pos, hne] at hnz
  have hpart : totalSum (pzTtilde p) =
      sliceSum (inCosetK0 p) (pzTtilde p) +
        ∑ r ∈ Finset.range p, sliceSum (inCosetK1 p (r : ℤ)) (pzTtilde p) := by
    unfold totalSum sliceSum Finsupp.sum
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun M hM ↦ ?_
    have hc := coset_partition_prime hp (hsupp M hM)
    have hlin : (if inCosetK0 p M.1 then pzTtilde p M else 0) +
        ∑ x ∈ Finset.range p, (if inCosetK1 p (x : ℤ) M.1 then pzTtilde p M else 0) =
        pzTtilde p M * ((if inCosetK0 p M.1 then (1 : ℚ) else 0) +
          ∑ x ∈ Finset.range p, (if inCosetK1 p (x : ℤ) M.1 then (1 : ℚ) else 0)) := by
      rw [mul_add, Finset.mul_sum]
      congr 1
      · split_ifs <;> ring
      · refine Finset.sum_congr rfl fun x _ ↦ ?_; split_ifs <;> ring
    rw [hlin, hc, mul_one]
  rw [hpart, pz_thm4b_cosetK0 hp.two_le, Finset.sum_congr rfl (fun r _ ↦ cosetK1_eq_cosetK0 hp r),
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-! ### PZ3: `ℱ(N) = hurwitzH N`, `H_p` and `E_p` trace-sums, and `kroneckerHurwitz_of_prime` -/

/-- `12×`-scaled Popa–Zagier fundamental-domain form weight on `[A, B, C]` (`A, C > 0`, `0 ≤ -B ≤ min(A, C)`). -/
def cf12 (A B C : ℤ) : ℤ :=
  if 0 < A ∧ 0 < C ∧ 0 ≤ -B ∧ -B ≤ C ∧ -B ≤ A then
    if -B = C ∧ -B = A then 4
    else if 0 = -B ∨ -B = C ∨ -B = A then 6
    else 12
  else 0

/-- Popa–Zagier's weighted sum `∑_{[A, B, C] ∈ ℱ, 4AC - B² = N} w([A, B, C])`. -/
def pzFormSum (N : ℕ) : ℚ :=
  ∑ A ∈ Finset.Icc (1 : ℤ) N, ∑ B ∈ Finset.Icc (-A) 0,
    if 4 * A ∣ B ^ 2 + (N : ℤ) then
      (cf12 A B ((B ^ 2 + (N : ℤ)) / (4 * A)) : ℚ) / 12
    else 0

private def hSet (N : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  (Finset.Icc (1 : ℤ) N ×ˢ Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (1 : ℤ) N).filter
    fun q ↦ 4 * q.1 * q.2.2 - q.2.1 ^ 2 = (N : ℤ) ∧
      -q.1 < q.2.1 ∧ q.2.1 ≤ q.1 ∧ q.1 ≤ q.2.2 ∧ (q.1 = q.2.2 → 0 ≤ q.2.1)

private def fSet (N : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  (Finset.Icc (1 : ℤ) N ×ˢ Finset.Icc (-(N : ℤ)) 0 ×ˢ Finset.Icc (1 : ℤ) N).filter
    fun q ↦ 4 * q.1 * q.2.2 - q.2.1 ^ 2 = (N : ℤ) ∧ -q.2.1 ≤ q.1 ∧ -q.2.1 ≤ q.2.2

private def hW12 (q : ℤ × ℤ × ℤ) : ℤ :=
  if q.2.1 = 0 ∧ q.1 = q.2.2 then 6 else if q.2.1 = q.1 ∧ q.1 = q.2.2 then 4 else 12

private def toRed (q : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  if q.1 < q.2.2 ∧ -q.1 < q.2.1 then (q.1, q.2.1, q.2.2)
  else if q.1 ≤ q.2.2 then (q.1, -q.2.1, q.2.2)
  else (q.2.2, -q.2.1, q.1)

private theorem hurwitzH_eq_hSet_sum {N : ℕ} (_hN : 0 < N) :
    hurwitzH N = (∑ q ∈ hSet N, (hW12 q : ℚ)) / 12 := by
  unfold hurwitzH
  rw [Finset.sum_div]
  trans ∑ a ∈ Finset.Icc (1 : ℤ) N, ∑ b ∈ Finset.Icc (-a + 1) a,
      ∑ c ∈ Finset.Icc (1 : ℤ) N,
        if 4 * a * c - b ^ 2 = (N : ℤ) ∧ a ≤ c ∧ (a = c → 0 ≤ b) then (hW12 (a, b, c) : ℚ) / 12 else 0
  · refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ ?_
    simp only [Finset.mem_Icc] at ha hb
    by_cases hcond : 4 * a ∣ b ^ 2 + (N : ℤ) ∧ a ≤ (b ^ 2 + (N : ℤ)) / (4 * a) ∧
        (a = (b ^ 2 + (N : ℤ)) / (4 * a) → 0 ≤ b)
    · rw [ifPos hcond]
      rcases hcond with ⟨⟨c₀, hc₀⟩, hac₀, hpos₀⟩
      have hc₀_eq : (b ^ 2 + (N : ℤ)) / (4 * a) = c₀ := by
        rw [hc₀, Int.mul_ediv_cancel_left _ (by omega)]
      rw [hc₀_eq] at hac₀ hpos₀ ⊢
      have hb2 : b ^ 2 ≤ a * c₀ := by nlinarith
      have hc₀_le : c₀ ≤ (N : ℤ) := by nlinarith
      rw [Finset.sum_eq_single c₀]
      · have hdisc : 4 * a * c₀ - b ^ 2 = (N : ℤ) := by linarith
        have hcondR : 4 * a * c₀ - b ^ 2 = (N : ℤ) ∧ a ≤ c₀ ∧ (a = c₀ → 0 ≤ b) := ⟨hdisc, hac₀, hpos₀⟩
        rw [ifPos hcondR]
        unfold hW12; dsimp
        split_ifs <;> norm_num
      · intro c _ hne
        refine ifNeg ?_; rintro ⟨hdisc, _, _⟩
        have : 4 * a * c = 4 * a * c₀ := by linarith
        exact hne (mul_left_cancel₀ (by omega) this)
      · intro hnot
        exact False.elim (hnot (Finset.mem_Icc.mpr ⟨by omega, hc₀_le⟩))
    · rw [ifNeg hcond, eq_comm]
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      refine ifNeg ?_; rintro ⟨hdisc, hac, hpos⟩
      apply hcond
      have hdvd : 4 * a ∣ b ^ 2 + (N : ℤ) := ⟨c, by linarith⟩
      have hdiv : (b ^ 2 + (N : ℤ)) / (4 * a) = c := by
        have : b ^ 2 + (N : ℤ) = (4 * a) * c := by linarith
        rw [this, Int.mul_ediv_cancel_left _ (by omega)]
      rw [hdiv]; exact ⟨hdvd, hac, hpos⟩
  · unfold hSet
    rw [Finset.sum_filter]; simp_rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    simp only [Finset.mem_Icc] at ha
    have hsub : Finset.Icc (-a + 1) a ⊆ Finset.Icc (-(N : ℤ)) N := by
      intro b hb; simp only [Finset.mem_Icc] at hb ⊢; omega
    rw [← Finset.sum_subset hsub (fun b _ hnot ↦ by
      simp only [Finset.mem_Icc] at hnot
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      refine ifNeg ?_; omega)]
    refine Finset.sum_congr rfl fun b hb ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [Finset.mem_Icc] at hb
    by_cases h : 4 * a * c - b ^ 2 = (N : ℤ) ∧ a ≤ c ∧ (a = c → 0 ≤ b)
    · have hR : 4 * (a, b, c).1 * (a, b, c).2.2 - (a, b, c).2.1 ^ 2 = (N : ℤ) ∧
          -(a, b, c).1 < (a, b, c).2.1 ∧ (a, b, c).2.1 ≤ (a, b, c).1 ∧
          (a, b, c).1 ≤ (a, b, c).2.2 ∧ ((a, b, c).1 = (a, b, c).2.2 → 0 ≤ (a, b, c).2.1) :=
        ⟨h.1, by dsimp; omega, hb.2, h.2.1, h.2.2⟩
      rw [ifPos h, ifPos hR]
    · rw [ifNeg h]; refine (ifNeg ?_).symm; tauto

private theorem pzFormSum_eq_fSet_sum {N : ℕ} (hN : 0 < N) :
    pzFormSum N = (∑ q ∈ fSet N, (cf12 q.1 q.2.1 q.2.2 : ℚ)) / 12 := by
  unfold pzFormSum
  rw [Finset.sum_div]
  trans ∑ A ∈ Finset.Icc (1 : ℤ) N, ∑ B ∈ Finset.Icc (-A) 0,
      ∑ C ∈ Finset.Icc (1 : ℤ) N,
        if 4 * A * C - B ^ 2 = (N : ℤ) ∧ -B ≤ A ∧ -B ≤ C then (cf12 A B C : ℚ) / 12 else 0
  · refine Finset.sum_congr rfl fun A hA ↦ Finset.sum_congr rfl fun B hB ↦ ?_
    simp only [Finset.mem_Icc] at hA hB
    by_cases hdvd : 4 * A ∣ B ^ 2 + (N : ℤ)
    · rw [ifPos hdvd]
      rcases hdvd with ⟨C₀, hC₀⟩
      have hdiv : (B ^ 2 + (N : ℤ)) / (4 * A) = C₀ := by
        rw [hC₀, Int.mul_ediv_cancel_left _ (by omega)]
      rw [hdiv]
      have hNP : 0 < (N : ℤ) := by exact_mod_cast hN
      have hC₀_pos : 1 ≤ C₀ := by nlinarith
      by_cases hBC₀ : -B ≤ C₀
      · have hB2 : B ^ 2 ≤ A * C₀ := by nlinarith
        have hC₀_le : C₀ ≤ (N : ℤ) := by nlinarith
        rw [Finset.sum_eq_single C₀]
        · have hcondR : 4 * A * C₀ - B ^ 2 = (N : ℤ) ∧ -B ≤ A ∧ -B ≤ C₀ := ⟨by linarith, by omega, hBC₀⟩
          rw [ifPos hcondR]
        · intro C _ hne; refine ifNeg ?_; rintro ⟨hdisc, _, _⟩
          exact hne (mul_left_cancel₀ (by omega : 4 * A ≠ 0) (by linarith))
        · intro hnot; exact False.elim (hnot (Finset.mem_Icc.mpr ⟨hC₀_pos, hC₀_le⟩))
      · have hcf0 : cf12 A B C₀ = 0 := by unfold cf12; split_ifs <;> omega
        rw [hcf0, Int.cast_zero, zero_div, eq_comm]
        refine Finset.sum_eq_zero fun C _ ↦ ?_
        refine ifNeg ?_; rintro ⟨hdisc, _, hBC⟩
        have : C = C₀ := mul_left_cancel₀ (by omega : 4 * A ≠ 0) (by linarith)
        omega
    · rw [ifNeg hdvd, eq_comm]
      refine Finset.sum_eq_zero fun C _ ↦ ?_
      refine ifNeg ?_; rintro ⟨hdisc, _, _⟩
      exact hdvd ⟨C, by linarith⟩
  · unfold fSet
    rw [Finset.sum_filter]; simp_rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun A hA ↦ ?_
    simp only [Finset.mem_Icc] at hA
    have hsub : Finset.Icc (-A) 0 ⊆ Finset.Icc (-(N : ℤ)) 0 := by
      intro B hB; simp only [Finset.mem_Icc] at hB ⊢; omega
    rw [← Finset.sum_subset hsub (fun B hB_mem hnot ↦ by
      simp only [Finset.mem_Icc] at hB_mem hnot
      refine Finset.sum_eq_zero fun C _ ↦ ?_
      refine ifNeg ?_; omega)]

private theorem eq_of_toRed_eq {A B C a b c : ℤ} (h : toRed (A, B, C) = (a, b, c)) :
    (A < C ∧ -A < B ∧ A = a ∧ B = b ∧ C = c) ∨
    ((¬ (A < C ∧ -A < B)) ∧ A ≤ C ∧ A = a ∧ -B = b ∧ C = c) ∨
    ((¬ (A < C ∧ -A < B)) ∧ C < A ∧ C = a ∧ -B = b ∧ A = c) := by
  unfold toRed at h; dsimp at h
  split_ifs at h with h1 h2
  · rcases Prod.mk.inj h with ⟨hA, h2'⟩; rcases Prod.mk.inj h2' with ⟨hB, hC⟩
    exact Or.inl ⟨h1.1, h1.2, hA, hB, hC⟩
  · rcases Prod.mk.inj h with ⟨hA, h2'⟩; rcases Prod.mk.inj h2' with ⟨hB, hC⟩
    exact Or.inr (Or.inl ⟨h1, h2, hA, hB, hC⟩)
  · rcases Prod.mk.inj h with ⟨hA, h2'⟩; rcases Prod.mk.inj h2' with ⟨hB, hC⟩
    exact Or.inr (Or.inr ⟨h1, by omega, hA, hB, hC⟩)

/-- **PZ3.** For every `N ≥ 1`, Popa–Zagier's fundamental-domain sum `pzFormSum N` equals `DeltaLaw.hurwitzH N`. -/
theorem pzFormSum_eq_hurwitzH {N : ℕ} (hN : 0 < N) :
    pzFormSum N = hurwitzH N := by
  rw [pzFormSum_eq_fSet_sum hN, hurwitzH_eq_hSet_sum hN]
  congr 1
  have hmaps : ∀ q ∈ fSet N, toRed q ∈ hSet N := by
    rintro ⟨A, B, C⟩ hq
    unfold fSet at hq; rw [Finset.mem_filter] at hq
    rcases hq with ⟨hI, hdisc, hBA, hBC⟩
    simp only [Finset.mem_product, Finset.mem_Icc] at hI
    dsimp at hdisc hBA hBC
    unfold toRed hSet; dsimp
    split_ifs with h1 h2 <;> rw [Finset.mem_filter] <;> simp only [Finset.mem_product, Finset.mem_Icc]
    · exact ⟨⟨hI.1, ⟨by omega, by omega⟩, hI.2.2⟩, hdisc, h1.2, by omega, by omega, fun hEq ↦ by omega⟩
    · exact ⟨⟨hI.1, ⟨by omega, by omega⟩, hI.2.2⟩, by nlinarith, by omega, hBA, h2, fun _ ↦ by omega⟩
    · exact ⟨⟨hI.2.2, ⟨by omega, by omega⟩, hI.1⟩, by nlinarith, by omega, hBC, by omega, fun hEq ↦ by omega⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rcases r with ⟨a, b, c⟩
  unfold hSet at hr; rw [Finset.mem_filter] at hr
  rcases hr with ⟨hIr, hdiscr, hba_gt, hba_le, hac, heq_pos⟩
  simp only [Finset.mem_product, Finset.mem_Icc] at hIr
  dsimp at hdiscr hba_gt hba_le hac heq_pos
  by_cases hb_neg : b < 0
  · have hac_lt : a < c := by by_contra hnc; have := heq_pos (by omega); omega
    have hmem : (a, b, c) ∈ (fSet N).filter (fun x ↦ toRed x = (a, b, c)) := by
      rw [Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · unfold fSet; rw [Finset.mem_filter]; simp only [Finset.mem_product, Finset.mem_Icc]
        exact ⟨⟨hIr.1, ⟨hIr.2.1.1, by omega⟩, hIr.2.2⟩, hdiscr, by omega, by omega⟩
      · unfold toRed; dsimp; rw [ifPos ⟨hac_lt, hba_gt⟩]
    rw [Finset.sum_eq_single (a, b, c)]
    · unfold cf12 hW12; dsimp; split_ifs <;> norm_num <;> omega
    · rintro ⟨A, B, C⟩ hx hne
      rw [Finset.mem_filter] at hx; rcases hx with ⟨hf, hred⟩
      unfold fSet at hf; rw [Finset.mem_filter] at hf
      rcases hf with ⟨hIf, hdiscf, hBAf, hBCf⟩
      simp only [Finset.mem_product, Finset.mem_Icc] at hIf
      dsimp at hdiscf hBAf hBCf
      exfalso; apply hne
      rcases eq_of_toRed_eq hred with hR | hR | hR <;>
        exact Prod.ext (by dsimp; omega) (Prod.ext (by dsimp; omega) (by dsimp; omega))
    · intro hnot; exact False.elim (hnot hmem)
  · by_cases hb_zero : b = 0
    · subst hb_zero
      rcases eq_or_lt_of_le hac with rfl | hac_lt
      · have hmem : (a, 0, a) ∈ (fSet N).filter (fun x ↦ toRed x = (a, 0, a)) := by
          rw [Finset.mem_filter]; refine ⟨?_, ?_⟩
          · unfold fSet; rw [Finset.mem_filter]; simp only [Finset.mem_product, Finset.mem_Icc]
            exact ⟨⟨hIr.1, ⟨by omega, le_rfl⟩, hIr.1⟩, hdiscr, by omega, by omega⟩
          · unfold toRed; dsimp; split_ifs <;> rfl
        rw [Finset.sum_eq_single (a, 0, a)]
        · unfold cf12 hW12; dsimp; split_ifs <;> norm_num <;> omega
        · rintro ⟨A, B, C⟩ hx hne
          rw [Finset.mem_filter] at hx; rcases hx with ⟨_, hred⟩
          exfalso; apply hne
          rcases eq_of_toRed_eq hred with hR | hR | hR <;>
            exact Prod.ext (by dsimp; omega) (Prod.ext (by dsimp; omega) (by dsimp; omega))
        · intro hnot; exact False.elim (hnot hmem)
      · have h1 : (a, 0, c) ∈ (fSet N).filter (fun x ↦ toRed x = (a, 0, c)) := by
          rw [Finset.mem_filter]; refine ⟨?_, ?_⟩
          · unfold fSet; rw [Finset.mem_filter]; simp only [Finset.mem_product, Finset.mem_Icc]
            exact ⟨⟨hIr.1, ⟨by omega, le_rfl⟩, hIr.2.2⟩, hdiscr, by omega, by omega⟩
          · unfold toRed; dsimp; rw [ifPos ⟨hac_lt, by omega⟩]
        have h2 : (c, 0, a) ∈ (fSet N).filter (fun x ↦ toRed x = (a, 0, c)) := by
          rw [Finset.mem_filter]; refine ⟨?_, ?_⟩
          · unfold fSet; rw [Finset.mem_filter]; simp only [Finset.mem_product, Finset.mem_Icc]
            exact ⟨⟨hIr.2.2, ⟨by omega, le_rfl⟩, hIr.1⟩, by nlinarith, by omega, by omega⟩
          · unfold toRed; dsimp; split_ifs <;> first | rfl | omega
        have heq_set : (fSet N).filter (fun x ↦ toRed x = (a, 0, c)) = {(a, 0, c), (c, 0, a)} := by
          ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hx
            rcases x with ⟨A, B, C⟩
            rw [Finset.mem_filter] at hx; rcases hx with ⟨_, hred⟩
            rcases eq_of_toRed_eq hred with hR | hR | hR
            · left; exact Prod.ext (by dsimp; omega) (Prod.ext (by dsimp; omega) (by dsimp; omega))
            · left; exact Prod.ext (by dsimp; omega) (Prod.ext (by dsimp; omega) (by dsimp; omega))
            · right; exact Prod.ext (by dsimp; omega) (Prod.ext (by dsimp; omega) (by dsimp; omega))
          · rintro (rfl | rfl) <;> assumption
        rw [heq_set, Finset.sum_pair (by intro h; rcases Prod.mk.inj h with ⟨_, _⟩; omega)]
        unfold cf12 hW12; dsimp; split_ifs <;> norm_num <;> omega
    · have hb_pos : 0 < b := by omega
      rcases eq_or_lt_of_le hba_le with rfl | hba_lt
      · rcases eq_or_lt_of_le hac with rfl | hac_lt
        · have hmem : (b, -b, b) ∈ (fSet N).filter (fun x ↦ toRed x = (b, b, b)) := by
            rw [Finset.mem_filter]; refine ⟨?_, ?_⟩
            · unfold fSet; rw [Finset.mem_filter]; simp only [Finset.mem_product, Finset.mem_Icc]
              exact ⟨⟨hIr.1, ⟨by omega, by omega⟩, hIr.1⟩, by nlinarith, by omega, by omega⟩
            · unfold toRed; dsimp; split_ifs <;>
                first | omega | exact Prod.ext rfl (Prod.ext (by dsimp; omega) rfl)
          rw [Finset.sum_eq_single (b, -b, b)]
          · unfold cf12 hW12; dsimp; split_ifs <;> norm_num <;> omega
          · rintro ⟨A, B, C⟩ hx hne
            rw [Finset.mem_filter] at hx; rcases hx with ⟨_, hred⟩
            exfalso; apply hne
            rcases eq_of_toRed_eq hred with hR | hR | hR <;>
              exact Prod.ext (by dsimp; omega) (Prod.ext (by dsimp; omega) (by dsimp; omega))
          · intro hnot; exact False.elim (hnot hmem)
        · have h1 : (b, -b, c) ∈ (fSet N).filter (fun x ↦ toRed x = (b, b, c)) := by
            rw [Finset.mem_filter]; refine ⟨?_, ?_⟩
            · unfold fSet; rw [Finset.mem_filter]; simp only [Finset.mem_product, Finset.mem_Icc]
              exact ⟨⟨hIr.1, ⟨by omega, by omega⟩, hIr.2.2⟩, by nlinarith, by omega, by omega⟩
            · unfold toRed; dsimp; split_ifs <;>
                first | omega | exact Prod.ext rfl (Prod.ext (by dsimp; omega) rfl)
          have h2 : (c, -b, b) ∈ (fSet N).filter (fun x ↦ toRed x = (b, b, c)) := by
            rw [Finset.mem_filter]; refine ⟨?_, ?_⟩
            · unfold fSet; rw [Finset.mem_filter]; simp only [Finset.mem_product, Finset.mem_Icc]
              exact ⟨⟨hIr.2.2, ⟨by omega, by omega⟩, hIr.1⟩, by nlinarith, by omega, by omega⟩
            · unfold toRed; dsimp; split_ifs <;>
                first | omega | exact Prod.ext rfl (Prod.ext (by dsimp; omega) rfl)
          have heq_set : (fSet N).filter (fun x ↦ toRed x = (b, b, c)) = {(b, -b, c), (c, -b, b)} := by
            ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor
            · intro hx
              rcases x with ⟨A, B, C⟩
              rw [Finset.mem_filter] at hx; rcases hx with ⟨hf, hred⟩
              unfold fSet at hf; rw [Finset.mem_filter] at hf
              rcases hf with ⟨hIf, _, hBAf, hBCf⟩
              simp only [Finset.mem_product, Finset.mem_Icc] at hIf
              dsimp at hBAf hBCf
              rcases eq_of_toRed_eq hred with hR | hR | hR
              · omega
              · left; exact Prod.ext (by dsimp; omega) (Prod.ext (by dsimp; omega) (by dsimp; omega))
              · right; exact Prod.ext (by dsimp; omega) (Prod.ext (by dsimp; omega) (by dsimp; omega))
            · rintro (rfl | rfl) <;> assumption
          rw [heq_set, Finset.sum_pair (by intro h; rcases Prod.mk.inj h with ⟨_, _⟩; omega)]
          unfold cf12 hW12; dsimp; split_ifs <;> norm_num <;> omega
      · let q0 : ℤ × ℤ × ℤ := if a = c then (a, -b, a) else (c, -b, a)
        have hmem : q0 ∈ (fSet N).filter (fun x ↦ toRed x = (a, b, c)) := by
          rw [Finset.mem_filter]; dsimp [q0]
          rcases eq_or_lt_of_le hac with rfl | hac_lt
          · rw [ifPos rfl]; refine ⟨?_, ?_⟩
            · unfold fSet; rw [Finset.mem_filter]; simp only [Finset.mem_product, Finset.mem_Icc]
              exact ⟨⟨hIr.1, ⟨by omega, by omega⟩, hIr.1⟩, by nlinarith, by omega, by omega⟩
            · unfold toRed; dsimp; split_ifs <;>
                first | omega | exact Prod.ext rfl (Prod.ext (by dsimp; omega) rfl)
          · rw [ifNeg hac_lt.ne]; refine ⟨?_, ?_⟩
            · unfold fSet; rw [Finset.mem_filter]; simp only [Finset.mem_product, Finset.mem_Icc]
              exact ⟨⟨hIr.2.2, ⟨by omega, by omega⟩, hIr.1⟩, by nlinarith, by omega, by omega⟩
            · unfold toRed; dsimp; split_ifs <;>
                first | omega | exact Prod.ext rfl (Prod.ext (by dsimp; omega) rfl)
        rw [Finset.sum_eq_single q0]
        · dsimp [q0]; split_ifs with hac_eq
          · subst hac_eq; unfold cf12 hW12; dsimp; split_ifs <;> norm_num <;> omega
          · unfold cf12 hW12; dsimp; split_ifs <;> norm_num <;> omega
        · rintro ⟨A, B, C⟩ hx hne
          rw [Finset.mem_filter] at hx; rcases hx with ⟨hf, hred⟩
          unfold fSet at hf; rw [Finset.mem_filter] at hf
          rcases hf with ⟨hIf, _, hBAf, hBCf⟩
          simp only [Finset.mem_product, Finset.mem_Icc] at hIf
          dsimp at hBAf hBCf
          exfalso; apply hne; dsimp [q0]
          rcases eq_of_toRed_eq hred with hR | hR | hR <;> split_ifs <;>
            first | omega | exact Prod.ext (by dsimp; omega) (Prod.ext (by dsimp; omega) (by dsimp; omega))
        · intro hnot; exact False.elim (hnot hmem)

/-- **PZ3.** At every prime `p`, every matrix in the support of `pzH p` has trace `p + 1`, and the total weight of `pzH p` is `p - 1`. -/
theorem pzH_trace_and_sum_prime {p : ℕ} (hp : p.Prime) :
    (∀ M ∈ (pzH p).support, M.1.tr = (p : ℤ) + 1) ∧
    totalSum (pzH p) = (p : ℚ) - 1 := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
  have htr : ∀ M : CanonMat, M.1.det = (p : ℤ) → w12H M.1 ≠ 0 → M.1.a = 1 ∧ M.1.d = (p : ℤ) := by
    intro M hdet hw
    unfold w12H at hw
    have h1 := ite_ne_zero_imp hw
    rw [ifPos h1] at hw
    unfold w12Chain at hw
    rcases h1 with ⟨hc0, ha0⟩
    rcases ite_ne_zero_imp hw with ⟨hadb, hbc⟩
    have had : M.1.a * M.1.d = (p : ℤ) := by unfold Mat2Z.det at hdet; rw [hc0] at hdet; linarith
    rcases hpZ.irreducible.isUnit_or_isUnit (a := M.1.a) (b := M.1.d) had.symm with hu | hu
    · have ha1 : M.1.a = 1 := by
        rcases Int.isUnit_iff.mp hu with h1' | hm1 <;> omega
      exact ⟨ha1, by nlinarith⟩
    · exfalso
      have hd1 : M.1.d = 1 := by
        rcases Int.isUnit_iff.mp hu with h1' | hm1
        · exact h1'
        · nlinarith
      have hap : M.1.a = (p : ℤ) := by nlinarith
      omega
  constructor
  · intro M hM
    have hnz : pzH p M ≠ 0 := Finsupp.mem_support_iff.mp hM
    rw [pzH_apply hp.pos] at hnz
    have hdet : M.1.det = (p : ℤ) := by by_contra hnd; rw [ifNeg hnd] at hnz; exact hnz rfl
    rw [ifPos hdet] at hnz
    have hw : w12H M.1 ≠ 0 := fun hz ↦ by simp [hz] at hnz
    obtain ⟨ha, hd⟩ := htr M hdet hw
    unfold Mat2Z.tr; omega
  · rw [totalSum_eq_sliceSum_true, pzH, sliceSum_mkCone]
    simp only [↓reduceIte]
    let mkH : ℤ → CanonMat := fun b ↦
      ⟨⟨1, b, 0, (p : ℤ)⟩,
       ⟨by unfold Mat2Z.det; dsimp; omega, Or.inr ⟨rfl, zero_lt_one⟩⟩⟩
    have hinj : Function.Injective mkH := fun b₁ b₂ h ↦ by
      have := congrArg (fun x : CanonMat ↦ x.1.b) h; exact this
    have himg_sub : (Finset.Icc (0 : ℤ) ((p : ℤ) - 1)).image mkH ⊆ canonBox p := by
      intro M hM
      rcases Finset.mem_image.mp hM with ⟨b, hb, rfl⟩
      simp only [Finset.mem_Icc] at hb
      rw [mem_canonBox_iff hp.pos]
      refine ⟨by unfold Mat2Z.det; dsimp [mkH]; ring, ?_, ?_, ?_, ?_⟩ <;>
        dsimp [mkH] <;> rw [abs_le] <;> omega
    rw [← Finset.sum_subset himg_sub (fun M hM hnot ↦ by
      have hdet := ((mem_canonBox_iff hp.pos M).mp hM).1
      suffices hw : w12H M.1 = 0 by simp [hw]
      by_contra hnz
      obtain ⟨ha, hd⟩ := htr M hdet hnz
      unfold w12H at hnz
      have h1 := ite_ne_zero_imp hnz
      rw [ifPos h1] at hnz
      unfold w12Chain at hnz
      rcases h1 with ⟨hc0, _⟩
      rcases ite_ne_zero_imp hnz with ⟨hadb, hbc⟩
      apply hnot
      refine Finset.mem_image.mpr ⟨M.1.b, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      apply Subtype.ext; ext <;> dsimp [mkH] <;> omega)]
    rw [Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
    have hsplit1 : Finset.Icc (0 : ℤ) ((p : ℤ) - 1) =
        insert 0 (Finset.Icc 1 ((p : ℤ) - 1)) := by
      ext b; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hsplit2 : Finset.Icc (1 : ℤ) ((p : ℤ) - 1) =
        insert ((p : ℤ) - 1) (Finset.Icc 1 ((p : ℤ) - 2)) := by
      ext b; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit1, Finset.sum_insert (by simp), hsplit2, Finset.sum_insert (by simp; omega)]
    have hw0 : w12H (mkH 0).1 = 6 := by
      unfold w12H w12Chain; dsimp [mkH]; split_ifs <;> omega
    have hwp : w12H (mkH ((p : ℤ) - 1)).1 = 6 := by
      unfold w12H w12Chain; dsimp [mkH]; split_ifs <;> omega
    have hmid : ∑ b ∈ Finset.Icc (1 : ℤ) ((p : ℤ) - 2), (w12H (mkH b).1 : ℚ) / 12 =
        ((p : ℚ) - 2) := by
      have hcongr : ∀ b ∈ Finset.Icc (1 : ℤ) ((p : ℤ) - 2), (w12H (mkH b).1 : ℚ) / 12 = 1 := by
        intro b hb; simp only [Finset.mem_Icc] at hb
        have hw : w12H (mkH b).1 = 12 := by
          unfold w12H w12Chain; dsimp [mkH]; split_ifs <;> omega
        rw [hw]; norm_num
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Int.card_Icc, nsmul_eq_mul, mul_one]
      have htoNat : (((p : ℤ) - 2 + 1 - 1).toNat : ℚ) = (p : ℚ) - 2 := by
        have : (p : ℤ) - 2 + 1 - 1 = ((p - 2 : ℕ) : ℤ) := by omega
        rw [this, Int.toNat_natCast, Nat.cast_sub hp.two_le]; norm_num
      exact htoNat
    rw [hw0, hwp, hmid]
    ring

/-- **PZ3.** At every `n ≥ 1`, every matrix in `pzE n` satisfies `(tr M)² < 4n`, and for each `t` with `t² < 4n`
the trace-`t` slice of `pzE n` sums to `DeltaLaw.hurwitzH (4n - t²)`. -/
theorem pzE_trace_sum {n : ℕ} (hn : 0 < n) :
    (∀ M ∈ (pzE n).support, M.1.tr ^ 2 < 4 * (n : ℤ)) ∧
    (∀ t : ℤ, t ^ 2 < 4 * (n : ℤ) →
      sliceSum (fun M ↦ M.tr = t) (pzE n) = hurwitzH (Int.toNat (4 * (n : ℤ) - t ^ 2))) := by
  constructor
  · intro M hM
    have hnz : pzE n M ≠ 0 := Finsupp.mem_support_iff.mp hM
    rw [pzE_apply hn] at hnz
    have hdet : M.1.det = (n : ℤ) := by by_contra hnd; rw [ifNeg hnd] at hnz; exact hnz rfl
    rw [ifPos hdet] at hnz
    have hw : w12E M.1 ≠ 0 := fun hz ↦ by simp [hz] at hnz
    unfold w12E at hw
    rcases ite_ne_zero_imp hw with ⟨hb, hc, had0, hadb, hadc⟩
    have hsq : (M.1.a - M.1.d) ^ 2 ≤ (-M.1.b) * M.1.c := by nlinarith
    have hbc_pos : 1 ≤ (-M.1.b) * M.1.c := by nlinarith
    unfold Mat2Z.tr Mat2Z.det at *
    nlinarith
  · intro t ht
    let N : ℕ := Int.toNat (4 * (n : ℤ) - t ^ 2)
    have hN_pos : 0 < N := by
      have : 0 < 4 * (n : ℤ) - t ^ 2 := by omega
      exact Int.pos_iff_toNat_pos.mp this
    have hNZ : (N : ℤ) = 4 * (n : ℤ) - t ^ 2 := Int.toNat_of_nonneg (by omega)
    rw [← pzFormSum_eq_hurwitzH hN_pos, pzFormSum_eq_fSet_sum hN_pos, pzE, sliceSum_mkCone]
    rw [Finset.sum_div]
    let toForm : CanonMat → ℤ × ℤ × ℤ := fun M ↦ (M.1.c, M.1.d - M.1.a, -M.1.b)
    let Eslice := (canonBox n).filter (fun M ↦ M.1.tr = t ∧ w12E M.1 ≠ 0)
    have hsum_eq : (∑ M ∈ canonBox n, if M.1.tr = t then (w12E M.1 : ℚ) / 12 else 0) =
        ∑ M ∈ Eslice, (w12E M.1 : ℚ) / 12 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun M _ ↦ ?_
      by_cases htr : M.1.tr = t
      · by_cases hw : w12E M.1 = 0 <;> simp [htr, hw]
      · simp [htr]
    rw [hsum_eq]
    let Fsupp := (fSet N).filter (fun q ↦ cf12 q.1 q.2.1 q.2.2 ≠ 0)
    have hsum_f : (∑ q ∈ fSet N, (cf12 q.1 q.2.1 q.2.2 : ℚ) / 12) =
        ∑ q ∈ Fsupp, (cf12 q.1 q.2.1 q.2.2 : ℚ) / 12 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      by_cases hw : cf12 q.1 q.2.1 q.2.2 = 0 <;> simp [hw]
    rw [hsum_f]
    refine Finset.sum_bij (fun M _ ↦ toForm M) ?_ ?_ ?_ ?_
    · intro M hM
      rcases Finset.mem_filter.mp hM with ⟨hB, htr, hw⟩
      have hdet := ((mem_canonBox_iff hn M).mp hB).1
      unfold w12E at hw
      rcases ite_ne_zero_imp hw with ⟨hb, hc, had0, hadb, hadc⟩
      have hdisc : 4 * M.1.c * (-M.1.b) - (M.1.d - M.1.a) ^ 2 = (N : ℤ) := by
        rw [hNZ]; unfold Mat2Z.tr at htr; unfold Mat2Z.det at hdet
        rw [← htr, ← hdet]; ring
      have hB2 : (M.1.d - M.1.a) ^ 2 ≤ M.1.c * (-M.1.b) := by nlinarith
      have hc_le : M.1.c ≤ (N : ℤ) := by nlinarith
      have hb_le : -M.1.b ≤ (N : ℤ) := by nlinarith
      rw [Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · unfold fSet; rw [Finset.mem_filter]; simp only [Finset.mem_product, Finset.mem_Icc]
        dsimp [toForm]
        exact ⟨⟨⟨by omega, hc_le⟩, ⟨by omega, by omega⟩, ⟨by omega, hb_le⟩⟩, hdisc, by omega, by omega⟩
      · unfold cf12; dsimp [toForm]; split_ifs <;> omega
    · intro M₁ hM₁ M₂ hM₂ hEq
      rcases Finset.mem_filter.mp hM₁ with ⟨_, htr₁, _⟩
      rcases Finset.mem_filter.mp hM₂ with ⟨_, htr₂, _⟩
      unfold Mat2Z.tr at htr₁ htr₂
      dsimp [toForm] at hEq
      rcases Prod.mk.inj hEq with ⟨hc_eq, hd_eq⟩
      rcases Prod.mk.inj hd_eq with ⟨hda_eq, hb_eq⟩
      apply Subtype.ext; ext <;> omega
    · intro q hq
      rcases q with ⟨A, B, C⟩
      rcases Finset.mem_filter.mp hq with ⟨hf, hcf⟩
      unfold fSet at hf; rw [Finset.mem_filter] at hf
      rcases hf with ⟨hI, hdisc, hBA, hBC⟩
      simp only [Finset.mem_product, Finset.mem_Icc] at hI
      dsimp at hI hdisc hBA hBC hcf
      have hpar : 2 ∣ (t - B) := by
        have h4 : (2 : ℤ) ∣ (t - B) * (t + B) := ⟨2 * (n : ℤ) - 2 * A * C, by nlinarith⟩
        have hp2_int : Prime (2 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_two
        rcases hp2_int.dvd_or_dvd h4 with hd1 | hd2
        · exact hd1
        · have : t - B = (t + B) - 2 * B := by ring
          rw [this]; exact dvd_sub hd2 ⟨B, by ring⟩
      rcases hpar with ⟨a, ha⟩
      let d : ℤ := t - a
      have hda : d - a = B := by omega
      let Mraw : Mat2Z := ⟨a, -C, A, d⟩
      have hMdet : Mraw.det = (n : ℤ) := by
        unfold Mat2Z.det; dsimp [Mraw]
        have : 4 * (a * d - (-C) * A) = 4 * (n : ℤ) := by nlinarith
        omega
      let M : CanonMat := ⟨Mraw, ⟨by rw [hMdet]; exact_mod_cast hn, Or.inl (by dsimp [Mraw]; omega)⟩⟩
      have hw : w12E M.1 ≠ 0 := by
        unfold w12E; dsimp [M, Mraw]; split_ifs <;> omega
      have hMmem : M ∈ Eslice := by
        rw [Finset.mem_filter]
        refine ⟨?_, ?_, hw⟩
        · rw [mem_canonBox_iff hn]
          have hbM := box_of_E M hMdet hw
          exact ⟨hMdet, hbM.1, hbM.2.1, hbM.2.2.1, hbM.2.2.2⟩
        · unfold Mat2Z.tr; dsimp [M, Mraw]; omega
      refine ⟨M, hMmem, ?_⟩
      dsimp [toForm, M, Mraw]; ext <;> dsimp <;> omega
    · intro M _
      congr 1; congr 1
      unfold w12E cf12; dsimp [toForm]
      split_ifs <;> omega

/-- **PZ3 (Kronecker–Hurwitz relation at every prime `p`).**
For every prime `p` (`p = 2, 3` included), `∑_{t² < 4p} hurwitzH(4p - t²) = 2p`. -/
theorem kroneckerHurwitz_of_prime (p : ℕ) (hp : p.Prime) :
    ∑ t ∈ (Finset.Icc (-(2 * p : ℤ)) (2 * p)).filter (fun t : ℤ ↦ t ^ 2 < 4 * (p : ℤ)),
      hurwitzH (Int.toNat (4 * (p : ℤ) - t ^ 2)) = 2 * (p : ℚ) := by
  have h12 := congrArg totalSum (pz_lemma5_eq12_eq13 hp.pos)
  have hcommX : totalSum (pzX p - lS (rS (pzX p))) = 0 := by
    rw [totalSum_eq_sliceSum_true, sliceSum_sub, ← totalSum_eq_sliceSum_true, ← totalSum_eq_sliceSum_true]
    unfold lS rS; rw [totalSum_actEquiv, totalSum_actEquiv, sub_self]
  have hcommY : totalSum (pzY p - lU2 (rU (pzY p))) = 0 := by
    rw [totalSum_eq_sliceSum_true, sliceSum_sub, ← totalSum_eq_sliceSum_true, ← totalSum_eq_sliceSum_true]
    unfold lU2 rU; rw [totalSum_actEquiv, totalSum_actEquiv, sub_self]
  have hcommZ : totalSum (pzZ p - lU2 (rU (pzZ p))) = 0 := by
    rw [totalSum_eq_sliceSum_true, sliceSum_sub, ← totalSum_eq_sliceSum_true, ← totalSum_eq_sliceSum_true]
    unfold lU2 rU; rw [totalSum_actEquiv, totalSum_actEquiv, sub_self]
  have hadd : ∀ ξ η : Rp, totalSum (ξ + η) = totalSum ξ + totalSum η := fun ξ η ↦ by
    rw [totalSum_eq_sliceSum_true, sliceSum_add, ← totalSum_eq_sliceSum_true, ← totalSum_eq_sliceSum_true]
  have hneg : ∀ ξ : Rp, totalSum (-ξ) = -totalSum ξ := fun ξ ↦ by
    rw [totalSum_eq_sliceSum_true, sliceSum_neg, ← totalSum_eq_sliceSum_true]
  rw [hadd, hadd, hadd, hadd, hneg, hcommX, hcommY, hcommZ,
    (pzH_trace_and_sum_prime hp).2, pz_totalSum_prime hp] at h12
  obtain ⟨hE_bound, hE_slice⟩ := pzE_trace_sum hp.pos
  let Tset := (Finset.Icc (-(2 * p : ℤ)) (2 * p)).filter (fun t : ℤ ↦ t ^ 2 < 4 * (p : ℤ))
  have hE_tot : totalSum (pzE p) = ∑ t ∈ Tset, sliceSum (fun M ↦ M.tr = t) (pzE p) := by
    unfold totalSum sliceSum Finsupp.sum
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun M hM ↦ ?_
    have ht_lt := hE_bound M hM
    have ht_abs : |M.1.tr| ≤ 2 * (p : ℤ) := by
      rw [abs_le]; constructor <;> nlinarith
    rw [abs_le] at ht_abs
    have hmem : M.1.tr ∈ Tset := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ht_abs, ht_lt⟩
    rw [Finset.sum_eq_single M.1.tr]
    · simp
    · intro t _ hne; exact ifNeg (Ne.symm hne)
    · intro hnot; exact False.elim (hnot hmem)
  have hsum_eq : ∑ t ∈ Tset, sliceSum (fun M ↦ M.tr = t) (pzE p) =
      ∑ t ∈ Tset, hurwitzH (Int.toNat (4 * (p : ℤ) - t ^ 2)) :=
    Finset.sum_congr rfl fun t ht ↦ hE_slice t (Finset.mem_filter.mp ht).2
  rw [hE_tot, hsum_eq] at h12
  linarith

end Aperanton.PopaZagierCones

#print axioms Aperanton.PopaZagierCones.pz_lemma5_eq12_eq13
#print axioms Aperanton.PopaZagierCones.pz_eq14a
#print axioms Aperanton.PopaZagierCones.pz_eq14b
#print axioms Aperanton.PopaZagierCones.pz_thm4a_propB
#print axioms Aperanton.PopaZagierCones.pz_thm4b_cosetK0
#print axioms Aperanton.PopaZagierCones.pz_totalSum_prime
#print axioms Aperanton.PopaZagierCones.pzFormSum_eq_hurwitzH
#print axioms Aperanton.PopaZagierCones.pzH_trace_and_sum_prime
#print axioms Aperanton.PopaZagierCones.pzE_trace_sum
#print axioms Aperanton.PopaZagierCones.kroneckerHurwitz_of_prime
