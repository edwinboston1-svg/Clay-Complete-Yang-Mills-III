/-
  Aperanton/PopaZagierAlgebra.lean

  POPA–ZAGIER ALGEBRAIC REDUCTION AT WEIGHT 12 (NODES N2, N3, N5):
  CHOIE–ZAGIER / POPA–ZAGIER `(B) ⇒ (A)` AT EVERY PRIME, PROPOSITION 3 ON `V₁₀`,
  AND THE SYMMETRIC-10 TRACE FORMULA FOR `pzTtilde p`.

  Page: DOCS/III-THE-LANGLANDS-KERNEL-THE-HECKE-ALGEBRA-AT-A-PRIME-THE-SATAKE-TRANSFORM-IN-RANK-ONE-AND-THE-CENTRE-DUALITY.md,
  section 21.2, items PA1 to PA3, staked at 190584fb7c before this file existed.  Seat agy-r2, 2026-11-17.

  WHAT THIS FILE PROVES.
    PA1  `pz_propA_of_prime`: at every prime `p`, with `TpInf p = [p,0;0,1] + ∑_{r<p} [1,r;0,p]`, there exists
         `Q : Rp` supported on determinant-`p` matrices such that
           `(pzTtilde p - lS (pzTtilde p)) - (TpInf p - rS (TpInf p)) = Q - lT Q`.
    PA2  `pz_prop3_trace_W10_eq_V10`: via the explicit `3 + 3 + 5` basis `basisMat10` (`det ≠ 0`) of `V₁₀ = Fin 11 → ℚ`,
         `matRp (pzTtilde n)` preserves `W₁₀ = Span(colW0, colW1, colW2) = Ker(1 + S) ∩ Ker(1 + U + U²)` and its trace
         on `V₁₀` equals its `3 × 3` trace on `W₁₀`.
    PA3  `sym10_trace_eq_heckeSeq` and `pz_trace_V10_prime`: for every `2 × 2` matrix `M`,
         `Matrix.trace (sym10Mat a b c d) = heckeSeq (a + d) (a * d - b * c) 10`, and at every prime `p`,
           `Matrix.trace (matRp (pzTtilde p)) = p¹¹ - 1 - ∑_{t² < 4p} heckeSeq t p 10 · hurwitzH(4p - t²)`.

  Textbook mathematics (Choie–Zagier 1993, Popa–Zagier 2020), W = 0: the claim is the build.
-/
module

public import Mathlib
public import Aperanton.PopaZagierCones

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false

@[expose] public section

namespace Aperanton.PopaZagierAlgebra

open Finset Matrix Aperanton.HeckeSatake Aperanton.DeltaLaw Aperanton.PopaZagierCones

/-! ### PA1: Left-`Γ_∞` orbits, Bass–Serre tree induction, and `(B) ⇒ (A)` at every prime `p` -/

/-- Left action of `T^k = [1, k; 0, 1]` on `CanonMat` (bottom row `(c, d)` is unchanged). -/
def shiftLeftT (k : ℤ) (M : CanonMat) : CanonMat :=
  ⟨⟨M.1.a + k * M.1.c, M.1.b + k * M.1.d, M.1.c, M.1.d⟩,
   ⟨by have h := M.2.1; unfold Mat2Z.det at h ⊢; dsimp; linear_combination h,
    by
      have hc := M.2.2; unfold Mat2Z.isCanon at hc ⊢; dsimp
      rcases hc with h | ⟨h0, ha⟩
      · exact Or.inl h
      · exact Or.inr ⟨h0, by rw [h0]; linarith⟩⟩⟩

@[simp]
theorem shiftLeftT_zero (M : CanonMat) : shiftLeftT 0 M = M := by
  apply Subtype.ext; ext <;> simp [shiftLeftT]

theorem shiftLeftT_add (k₁ k₂ : ℤ) (M : CanonMat) :
    shiftLeftT (k₁ + k₂) M = shiftLeftT k₁ (shiftLeftT k₂ M) := by
  apply Subtype.ext; ext <;> simp [shiftLeftT] <;> ring

@[simp]
theorem shiftLeftT_det (k : ℤ) (M : CanonMat) : (shiftLeftT k M).1.det = M.1.det := by
  unfold shiftLeftT Mat2Z.det; dsimp; ring

private theorem shiftLeftT_eq_mul (k : ℤ) (M : CanonMat) :
    (shiftLeftT k M).1 = ((Mat2Z.mk 1 k 0 1).mul M.1).norm := by
  have hcan : ((Mat2Z.mk 1 k 0 1).mul M.1).isCanon := by
    have hc := M.2.2; unfold Mat2Z.isCanon at hc ⊢
    simp only [Mat2Z.mul, zero_mul, one_mul, zero_add]
    rcases hc with h | ⟨h0, ha⟩
    · exact Or.inl h
    · exact Or.inr ⟨h0, by rw [h0]; linarith⟩
  rw [Mat2Z.norm_eq_self_of_isCanon hcan]
  ext <;> simp [shiftLeftT, Mat2Z.mul]

@[simp]
theorem equivLeftT_eq_shiftLeftT_one (M : CanonMat) : equivLeftT M = shiftLeftT 1 M := by
  apply Subtype.ext
  rw [shiftLeftT_eq_mul 1 M]
  rfl

theorem equivLeftS_invol (M : CanonMat) : equivLeftS (equivLeftS M) = M :=
  equivLeftS.left_inv M

theorem rS_rT_eq_rU (ξ : Rp) : rS (rT ξ) = rU ξ := by
  rw [rT_eq_rU_rS, rS_rS]

/-- Integer translation coordinate along a left-`Γ_∞` orbit. -/
def orbitIdx (M : CanonMat) : ℤ :=
  if 0 < M.1.c then M.1.a / M.1.c else M.1.b / M.1.d

/-- Canonical representative `orbitRep M` of the left-`Γ_∞` orbit of `M`. -/
def orbitRep (M : CanonMat) : CanonMat :=
  shiftLeftT (-orbitIdx M) M

theorem orbitIdx_shiftLeftT (k : ℤ) (M : CanonMat) :
    orbitIdx (shiftLeftT k M) = orbitIdx M + k := by
  unfold orbitIdx shiftLeftT; dsimp
  split_ifs with hc
  · exact Int.add_mul_ediv_right M.1.a k (by omega)
  · have hcan := M.2.2; unfold Mat2Z.isCanon at hcan
    have hc0 : M.1.c = 0 := by omega
    have ha : 0 < M.1.a := by omega
    have hdet := M.2.1; unfold Mat2Z.det at hdet; rw [hc0] at hdet
    have hd : 0 < M.1.d := by nlinarith
    exact Int.add_mul_ediv_right M.1.b k (by omega)

@[simp]
theorem orbitRep_shiftLeftT (k : ℤ) (M : CanonMat) :
    orbitRep (shiftLeftT k M) = orbitRep M := by
  unfold orbitRep
  rw [orbitIdx_shiftLeftT, ← shiftLeftT_add]
  have : -(orbitIdx M + k) + k = -orbitIdx M := by ring
  rw [this]

theorem shiftLeftT_orbitIdx_orbitRep (M : CanonMat) :
    shiftLeftT (orbitIdx M) (orbitRep M) = M := by
  unfold orbitRep
  rw [← shiftLeftT_add, add_neg_cancel, shiftLeftT_zero]

@[simp]
theorem orbitRep_idem (M : CanonMat) : orbitRep (orbitRep M) = orbitRep M := by
  unfold orbitRep
  have h0 : orbitIdx (shiftLeftT (-orbitIdx M) M) = 0 := by rw [orbitIdx_shiftLeftT]; ring
  rw [h0, neg_zero, shiftLeftT_zero]

theorem orbitRep_eq_iff (M₁ M₂ : CanonMat) :
    orbitRep M₁ = orbitRep M₂ ↔ ∃ k : ℤ, M₂ = shiftLeftT k M₁ := by
  constructor
  · intro h
    refine ⟨orbitIdx M₂ - orbitIdx M₁, ?_⟩
    calc M₂ = shiftLeftT (orbitIdx M₂) (orbitRep M₂) := (shiftLeftT_orbitIdx_orbitRep M₂).symm
      _ = shiftLeftT (orbitIdx M₂) (orbitRep M₁) := by rw [← h]
      _ = shiftLeftT (orbitIdx M₂) (shiftLeftT (-orbitIdx M₁) M₁) := rfl
      _ = shiftLeftT (orbitIdx M₂ - orbitIdx M₁) M₁ := by rw [← shiftLeftT_add]; ring_nf
  · rintro ⟨k, rfl⟩
    exact (orbitRep_shiftLeftT k M₁).symm

private theorem shiftLeftT_comm_right (k : ℤ) (M : CanonMat) :
    shiftLeftT k (equivRightS M) = equivRightS (shiftLeftT k M) ∧
    shiftLeftT k (equivRightU M) = equivRightU (shiftLeftT k M) ∧
    shiftLeftT k (equivRightU2 M) = equivRightU2 (shiftLeftT k M) ∧
    shiftLeftT k (equivRightT M) = equivRightT (shiftLeftT k M) := by
  have hdetK : (Mat2Z.mk 1 k 0 1).det = 1 := by unfold Mat2Z.det; dsimp; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Subtype.ext; rw [shiftLeftT_eq_mul]
    change ((Mat2Z.mk 1 k 0 1).mul (M.1.mul matS).norm).norm = ((shiftLeftT k M).1.mul matS).norm
    rw [shiftLeftT_eq_mul, norm_mul_comm_lr ⟨1, k, 0, 1⟩ matS M.1 hdetK (by decide) M.2.1]
  · apply Subtype.ext; rw [shiftLeftT_eq_mul]
    change ((Mat2Z.mk 1 k 0 1).mul (M.1.mul matU).norm).norm = ((shiftLeftT k M).1.mul matU).norm
    rw [shiftLeftT_eq_mul, norm_mul_comm_lr ⟨1, k, 0, 1⟩ matU M.1 hdetK (by decide) M.2.1]
  · apply Subtype.ext; rw [shiftLeftT_eq_mul]
    change ((Mat2Z.mk 1 k 0 1).mul (M.1.mul matU2).norm).norm = ((shiftLeftT k M).1.mul matU2).norm
    rw [shiftLeftT_eq_mul, norm_mul_comm_lr ⟨1, k, 0, 1⟩ matU2 M.1 hdetK (by decide) M.2.1]
  · apply Subtype.ext; rw [shiftLeftT_eq_mul]
    change ((Mat2Z.mk 1 k 0 1).mul (M.1.mul matT).norm).norm = ((shiftLeftT k M).1.mul matT).norm
    rw [shiftLeftT_eq_mul, norm_mul_comm_lr ⟨1, k, 0, 1⟩ matT M.1 hdetK (by decide) M.2.1]

/-- Sum of `ξ : Rp` over the left-`Γ_∞` orbit of `M`. -/
noncomputable def orbitSum (ξ : Rp) (M : CanonMat) : ℚ :=
  ξ.sum fun X c ↦ if orbitRep X = orbitRep M then c else 0

theorem orbitSum_add (ξ η : Rp) (M : CanonMat) :
    orbitSum (ξ + η) M = orbitSum ξ M + orbitSum η M := by
  unfold orbitSum
  exact Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by split_ifs <;> ring)

theorem orbitSum_neg (ξ : Rp) (M : CanonMat) :
    orbitSum (-ξ) M = -orbitSum ξ M := by
  unfold orbitSum
  rw [Finsupp.sum_neg_index (fun _ ↦ by simp)]
  unfold Finsupp.sum
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  dsimp; split_ifs <;> ring

theorem orbitSum_sub (ξ η : Rp) (M : CanonMat) :
    orbitSum (ξ - η) M = orbitSum ξ M - orbitSum η M := by
  rw [sub_eq_add_neg, orbitSum_add, orbitSum_neg, sub_eq_add_neg]

theorem orbitSum_lT (ξ : Rp) (M : CanonMat) :
    orbitSum (lT ξ) M = orbitSum ξ M := by
  unfold orbitSum lT actEquiv
  change (Finsupp.mapDomain equivLeftT ξ).sum (fun X c ↦ if orbitRep X = orbitRep M then c else 0) = _
  rw [Finsupp.sum_mapDomain_index (fun _ ↦ by simp) (fun _ _ _ ↦ by split_ifs <;> ring)]
  refine Finsupp.sum_congr fun X _ ↦ ?_
  rw [equivLeftT_eq_shiftLeftT_one, orbitRep_shiftLeftT]

theorem orbitSum_sub_lT (ξ : Rp) (M : CanonMat) :
    orbitSum (ξ - lT ξ) M = 0 := by
  rw [orbitSum_sub, orbitSum_lT, sub_self]

private theorem orbitSum_right_equiv (e : CanonMat ≃ CanonMat)
    (hcomm : ∀ k M, shiftLeftT k (e M) = e (shiftLeftT k M)) (ξ : Rp) (M : CanonMat) :
    orbitSum (actEquiv e ξ) M = orbitSum ξ (e.symm M) := by
  unfold orbitSum actEquiv
  change (Finsupp.mapDomain e ξ).sum (fun X c ↦ if orbitRep X = orbitRep M then c else 0) = _
  rw [Finsupp.sum_mapDomain_index (fun _ ↦ by simp) (fun _ _ _ ↦ by split_ifs <;> ring)]
  refine Finsupp.sum_congr fun X _ ↦ ?_
  have hiff : orbitRep (e X) = orbitRep M ↔ orbitRep X = orbitRep (e.symm M) := by
    rw [orbitRep_eq_iff, orbitRep_eq_iff]
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      apply e.injective
      rw [← hcomm k X, e.apply_symm_apply]
      exact hk
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have := congrArg e hk
      rw [e.apply_symm_apply, ← hcomm k X] at this
      exact this
  by_cases h : orbitRep X = orbitRep (e.symm M)
  · rw [ifPos (hiff.mpr h), ifPos h]
  · rw [ifNeg (mt hiff.mp h), ifNeg h]

theorem orbitSum_rS (ξ : Rp) (M : CanonMat) : orbitSum (rS ξ) M = orbitSum ξ (equivRightS M) := by
  rw [rS, orbitSum_right_equiv equivRightS (fun k X ↦ (shiftLeftT_comm_right k X).1)]
  rfl

theorem orbitSum_rU (ξ : Rp) (M : CanonMat) : orbitSum (rU ξ) M = orbitSum ξ (equivRightU2 M) := by
  rw [rU, orbitSum_right_equiv equivRightU (fun k X ↦ (shiftLeftT_comm_right k X).2.1)]
  rfl

theorem orbitSum_rU2 (ξ : Rp) (M : CanonMat) : orbitSum (rU2 ξ) M = orbitSum ξ (equivRightU M) := by
  rw [rU2, orbitSum_right_equiv equivRightU2 (fun k X ↦ (shiftLeftT_comm_right k X).2.2.1)]
  rfl

theorem orbitSum_rT (ξ : Rp) (M : CanonMat) : orbitSum (rT ξ) M = orbitSum ξ (equivRightT.symm M) :=
  orbitSum_right_equiv equivRightT (fun k X ↦ (shiftLeftT_comm_right k X).2.2.2) ξ M

private theorem single_shiftLeftT_sub_mem (R : CanonMat) (c : ℚ) :
    ∀ k : ℤ, ∃ q : Rp, (∀ M ∈ q.support, M.1.det = R.1.det) ∧
      Finsupp.single (shiftLeftT k R) c - Finsupp.single R c = q - lT q := by
  intro k
  induction k using Int.induction_on with
  | zero =>
    refine ⟨0, by simp, ?_⟩
    simp
  | succ m ih =>
    rcases ih with ⟨q, hq_det, hq_eq⟩
    let X := shiftLeftT (m : ℤ) R
    refine ⟨q - Finsupp.single X c, ?_, ?_⟩
    · intro M hM
      rcases Finset.mem_union.mp (Finsupp.support_sub hM) with h1 | h2
      · exact hq_det M h1
      · have hMX : M = X := Finset.mem_singleton.mp (Finsupp.support_single_subset h2)
        rw [hMX]; exact shiftLeftT_det (m : ℤ) R
    · have hlT_single : lT (Finsupp.single X c) = Finsupp.single (shiftLeftT ((m : ℤ) + 1) R) c := by
        unfold lT actEquiv
        change Finsupp.mapDomain equivLeftT (Finsupp.single X c) = _
        rw [Finsupp.mapDomain_single]
        congr 1
        rw [equivLeftT_eq_shiftLeftT_one]
        dsimp [X]
        rw [← shiftLeftT_add, add_comm]
      rw [map_sub, hlT_single]
      ext M; simp only [Finsupp.coe_sub, Pi.sub_apply]
      have hM := congrFun (congrArg DFunLike.coe hq_eq) M
      simp only [Finsupp.coe_sub, Pi.sub_apply] at hM
      linarith
  | pred m ih =>
    rcases ih with ⟨q, hq_det, hq_eq⟩
    let X := shiftLeftT (-(m : ℤ) - 1) R
    refine ⟨q + Finsupp.single X c, ?_, ?_⟩
    · intro M hM
      rcases Finset.mem_union.mp (Finsupp.support_add hM) with h1 | h2
      · exact hq_det M h1
      · have hMX : M = X := Finset.mem_singleton.mp (Finsupp.support_single_subset h2)
        rw [hMX]; exact shiftLeftT_det _ R
    · have hlT_single : lT (Finsupp.single X c) = Finsupp.single (shiftLeftT (-(m : ℤ)) R) c := by
        unfold lT actEquiv
        change Finsupp.mapDomain equivLeftT (Finsupp.single X c) = _
        rw [Finsupp.mapDomain_single]
        congr 1
        rw [equivLeftT_eq_shiftLeftT_one]
        dsimp [X]
        rw [← shiftLeftT_add]
        ring_nf
      rw [map_add, hlT_single]
      ext M; simp only [Finsupp.coe_add, Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply]
      have hM := congrFun (congrArg DFunLike.coe hq_eq) M
      simp only [Finsupp.coe_sub, Pi.sub_apply] at hM
      linarith

/-- Any `δ : Rp` supported on `det = n` whose left-`Γ_∞` orbit sums all vanish has the form `Q - lT Q`
with `Q` supported on `det = n`. -/
theorem exists_sub_lT_of_orbitSum_zero {n : ℕ} (δ : Rp)
    (hdet : ∀ M ∈ δ.support, M.1.det = (n : ℤ))
    (horb : ∀ M : CanonMat, orbitSum δ M = 0) :
    ∃ Q : Rp, (∀ M ∈ Q.support, M.1.det = (n : ℤ)) ∧ δ = Q - lT Q := by
  have hdecomp : δ = (∑ X ∈ δ.support, (Finsupp.single X (δ X) - Finsupp.single (orbitRep X) (δ X))) +
      ∑ X ∈ δ.support, Finsupp.single (orbitRep X) (δ X) := by
    rw [Finset.sum_sub_distrib, sub_add_cancel]
    exact (Finsupp.sum_single δ).symm
  have hrep_zero : (∑ X ∈ δ.support, Finsupp.single (orbitRep X) (δ X)) = 0 := by
    ext M
    rw [Finsupp.finsetSum_apply, Finsupp.coe_zero, Pi.zero_apply]
    by_cases hM : orbitRep M = M
    · have hsum := horb M
      unfold orbitSum Finsupp.sum at hsum
      rw [hM] at hsum
      rw [← hsum]
      refine Finset.sum_congr rfl fun X _ ↦ ?_
      dsimp only
      by_cases hEq : orbitRep X = M
      · rw [ifPos hEq, hEq, Finsupp.single_eq_same]
      · rw [ifNeg hEq]; simp [hEq]
    · refine Finset.sum_eq_zero fun X _ ↦ ?_
      by_cases hEq : orbitRep X = M
      · exfalso; apply hM; rw [← hEq, orbitRep_idem]
      · simp [hEq]
  rw [hrep_zero, add_zero] at hdecomp
  have hex_each : ∀ X ∈ δ.support, ∃ q : Rp, (∀ M ∈ q.support, M.1.det = (n : ℤ)) ∧
      Finsupp.single X (δ X) - Finsupp.single (orbitRep X) (δ X) = q - lT q := by
    intro X hX
    obtain ⟨q, hqd, hqe⟩ := single_shiftLeftT_sub_mem (orbitRep X) (δ X) (orbitIdx X)
    rw [shiftLeftT_orbitIdx_orbitRep X] at hqe
    refine ⟨q, fun M hM ↦ ?_, hqe⟩
    rw [hqd M hM, orbitRep, shiftLeftT_det, hdet X hX]
  classical
  choose qFn hq_det hq_eq using fun (X : {x // x ∈ δ.support}) ↦ hex_each X.1 X.2
  let Q : Rp := ∑ X ∈ δ.support.attach, qFn X
  refine ⟨Q, ?_, ?_⟩
  · intro M hM
    rcases Finset.mem_biUnion.mp (Finsupp.support_finsetSum hM) with ⟨X, _, hMX⟩
    exact hq_det X M hMX
  · rw [hdecomp]
    dsimp [Q]
    rw [map_sum, ← Finset.sum_sub_distrib, ← Finset.sum_attach δ.support]
    exact Finset.sum_congr rfl fun X _ ↦ hq_eq X

/-- Upper-triangular Hecke operator `T_p^∞ = [p, 0; 0, 1] + ∑_{r = 0}^{p - 1} [1, r; 0, p]` in `Rp`. -/
def cuspInf (p : ℕ) (hp : 0 < p) : CanonMat :=
  ⟨⟨(p : ℤ), 0, 0, 1⟩, ⟨by unfold Mat2Z.det; dsimp; omega, Or.inr ⟨rfl, by dsimp; omega⟩⟩⟩

def cuspSub (p : ℕ) (hp : 0 < p) (r : ℕ) : CanonMat :=
  ⟨⟨1, (r : ℤ), 0, (p : ℤ)⟩, ⟨by unfold Mat2Z.det; dsimp; omega, Or.inr ⟨rfl, by dsimp; omega⟩⟩⟩

theorem orbitRep_cuspInf {p : ℕ} (hp : 0 < p) : orbitRep (cuspInf p hp) = cuspInf p hp := by
  unfold orbitRep orbitIdx cuspInf; simp

theorem orbitRep_cuspSub_of_lt {p : ℕ} (hp : 0 < p) {r : ℕ} (hr : r < p) :
    orbitRep (cuspSub p hp r) = cuspSub p hp r := by
  unfold orbitRep orbitIdx cuspSub
  have hdiv : (r : ℤ) / (p : ℤ) = 0 := Int.ediv_eq_zero_of_lt (Nat.cast_nonneg r) (by exact_mod_cast hr)
  simp [hdiv]

noncomputable def TpInf (p : ℕ) : Rp :=
  if hp : 0 < p then
    Finsupp.single (cuspInf p hp) 1 + ∑ r ∈ Finset.range p, Finsupp.single (cuspSub p hp r) 1
  else 0

theorem TpInf_support_det {p : ℕ} (hp : 0 < p) :
    ∀ M ∈ (TpInf p).support, M.1.det = (p : ℤ) := by
  unfold TpInf; simp only [hp, ↓reduceDIte]
  intro M hM
  rcases Finset.mem_union.mp (Finsupp.support_add hM) with h1 | h2
  · have hEq := Finset.mem_singleton.mp (Finsupp.support_single_subset h1)
    rw [hEq]; unfold cuspInf Mat2Z.det; dsimp; omega
  · rcases Finset.mem_biUnion.mp (Finsupp.support_finsetSum h2) with ⟨r, _, hr⟩
    have hEq := Finset.mem_singleton.mp (Finsupp.support_single_subset hr)
    rw [hEq]; unfold cuspSub Mat2Z.det; dsimp; omega

private theorem orbitSum_TpInf_sub_rT {p : ℕ} (hp : 0 < p) (M : CanonMat) :
    orbitSum (TpInf p - rT (TpInf p)) M = 0 := by
  unfold TpInf; simp only [hp, ↓reduceDIte]
  rw [map_add, map_sum]
  have h1 : rT (Finsupp.single (cuspInf p hp) 1) = Finsupp.single (shiftLeftT (p : ℤ) (cuspInf p hp)) 1 := by
    unfold rT actEquiv
    change Finsupp.mapDomain equivRightT _ = _
    rw [Finsupp.mapDomain_single]
    congr 1; apply Subtype.ext; dsimp [equivRightT, mkRightEquiv, cuspInf]
    have hc : ((Mat2Z.mk (p : ℤ) 0 0 1).mul matT).isCanon := Or.inr ⟨rfl, by dsimp [Mat2Z.mul, matT]; omega⟩
    rw [Mat2Z.norm_eq_self_of_isCanon hc]
    ext <;> simp [shiftLeftT, matT, Mat2Z.mul]
  have hsub_r : ∀ r : ℕ, rT (Finsupp.single (cuspSub p hp r) 1) =
      Finsupp.single (cuspSub p hp (r + 1)) 1 := fun r ↦ by
    unfold rT actEquiv
    change Finsupp.mapDomain equivRightT _ = _
    rw [Finsupp.mapDomain_single]
    congr 1; apply Subtype.ext; dsimp [equivRightT, mkRightEquiv, cuspSub]
    have hc : ((Mat2Z.mk 1 (r : ℤ) 0 (p : ℤ)).mul matT).isCanon := Or.inr ⟨rfl, by dsimp [Mat2Z.mul, matT]; omega⟩
    rw [Mat2Z.norm_eq_self_of_isCanon hc]
    ext <;> simp [matT, Mat2Z.mul]; omega
  have htel_aux : ∀ m : ℕ, (∑ r ∈ Finset.range m, Finsupp.single (cuspSub p hp r) (1 : ℚ)) -
      (∑ r ∈ Finset.range m, Finsupp.single (cuspSub p hp (r + 1)) 1) =
      Finsupp.single (cuspSub p hp 0) 1 - Finsupp.single (cuspSub p hp m) 1 := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ _ k]
      ext X; simp only [Finsupp.coe_add, Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply]
      have hX := congrFun (congrArg DFunLike.coe ih) X
      simp only [Finsupp.coe_sub, Pi.sub_apply] at hX
      linarith
  have htel : (∑ r ∈ Finset.range p, Finsupp.single (cuspSub p hp r) (1 : ℚ)) -
      (∑ r ∈ Finset.range p, rT (Finsupp.single (cuspSub p hp r) 1)) =
      Finsupp.single (cuspSub p hp 0) 1 - Finsupp.single (cuspSub p hp p) 1 := by
    simp_rw [hsub_r]
    exact htel_aux p
  have hcusp_p : cuspSub p hp p = shiftLeftT 1 (cuspSub p hp 0) := by
    apply Subtype.ext; ext <;> simp [cuspSub, shiftLeftT]
  have heq : (Finsupp.single (cuspInf p hp) 1 + ∑ r ∈ Finset.range p, Finsupp.single (cuspSub p hp r) 1) -
      (rT (Finsupp.single (cuspInf p hp) 1) + ∑ r ∈ Finset.range p, rT (Finsupp.single (cuspSub p hp r) 1)) =
      (Finsupp.single (cuspInf p hp) 1 - Finsupp.single (shiftLeftT (p : ℤ) (cuspInf p hp)) 1) +
      (Finsupp.single (cuspSub p hp 0) 1 - Finsupp.single (shiftLeftT 1 (cuspSub p hp 0)) 1) := by
    rw [h1, ← hcusp_p, ← htel]
    abel
  rw [heq, orbitSum_add, orbitSum_sub, orbitSum_sub]
  unfold orbitSum
  simp [Finsupp.sum_single_index, orbitRep_shiftLeftT]

/-- Bass–Serre tree vanishing lemma on `CanonMat`: a bounded-row function `f` satisfying `(1 + S) = 0`,
`(1 + U + U²) = 0`, and vanishing at `c = 0` is identically zero. -/
private theorem bass_serre_tree_vanishing (f : CanonMat → ℚ) (B : ℕ)
    (hB : ∀ M : CanonMat, B < M.1.c.natAbs + M.1.d.natAbs → f M = 0)
    (hS : ∀ M : CanonMat, f M + f (equivRightS M) = 0)
    (hU : ∀ M : CanonMat, f M + f (equivRightU2 M) + f (equivRightU M) = 0)
    (hC0 : ∀ M : CanonMat, M.1.c = 0 → f M = 0) :
    ∀ M : CanonMat, f M = 0 := by
  have hCD0 : ∀ M : CanonMat, M.1.c * M.1.d = 0 → f M = 0 := by
    intro M hcd
    rcases mul_eq_zero.mp hcd with hc0 | hd0
    · exact hC0 M hc0
    · have hS0 : (equivRightS M).1.c = 0 := by
        change ((M.1.mul matS).norm).c = 0
        unfold Mat2Z.norm
        split_ifs <;> simp [Mat2Z.mul, Mat2Z.neg, matS, hd0]
      have hfS := hC0 (equivRightS M) hS0
      linarith [hS M]
  have hdesc : ∀ k : ℕ, ∀ M : CanonMat, B + 1 - (M.1.c.natAbs + M.1.d.natAbs) ≤ k → f M = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro M hk
      by_cases hgt : B < M.1.c.natAbs + M.1.d.natAbs
      · exact hB M hgt
      · have hpos_case : ∀ X : CanonMat, X.1.c.natAbs + X.1.d.natAbs = M.1.c.natAbs + M.1.d.natAbs →
            0 < X.1.c * X.1.d → f X = 0 := by
          intro X hnorm hmul
          have hc_nz : X.1.c ≠ 0 := fun hz ↦ by rw [hz, zero_mul] at hmul; omega
          have hd_nz : X.1.d ≠ 0 := fun hz ↦ by rw [hz, mul_zero] at hmul; omega
          have hadd_abs : (X.1.c + X.1.d).natAbs = X.1.c.natAbs + X.1.d.natAbs := by
            rcases lt_or_gt_of_ne hc_nz with hc_neg | hc_pos
            · have hd_neg : X.1.d < 0 := by nlinarith
              omega
            · have hd_pos : 0 < X.1.d := by nlinarith
              omega
          have hU_gt : M.1.c.natAbs + M.1.d.natAbs < (equivRightU X).1.c.natAbs + (equivRightU X).1.d.natAbs := by
            change _ < ((X.1.mul matU).norm).c.natAbs + ((X.1.mul matU).norm).d.natAbs
            have hnorm_pm : ((X.1.mul matU).norm).c.natAbs + ((X.1.mul matU).norm).d.natAbs =
                (X.1.c + X.1.d).natAbs + X.1.c.natAbs := by
              unfold Mat2Z.norm
              split_ifs <;> simp [Mat2Z.mul, Mat2Z.neg, matU]; omega
            rw [hnorm_pm, hadd_abs, hnorm]
            have : 0 < X.1.c.natAbs := Int.natAbs_pos.mpr hc_nz
            omega
          have hU2_gt : M.1.c.natAbs + M.1.d.natAbs < (equivRightU2 X).1.c.natAbs + (equivRightU2 X).1.d.natAbs := by
            change _ < ((X.1.mul matU2).norm).c.natAbs + ((X.1.mul matU2).norm).d.natAbs
            have hnorm_pm : ((X.1.mul matU2).norm).c.natAbs + ((X.1.mul matU2).norm).d.natAbs =
                X.1.d.natAbs + (X.1.c + X.1.d).natAbs := by
              unfold Mat2Z.norm
              split_ifs <;> simp [Mat2Z.mul, Mat2Z.neg, matU2] <;> omega
            rw [hnorm_pm, hadd_abs, hnorm]
            have : 0 < X.1.d.natAbs := Int.natAbs_pos.mpr hd_nz
            omega
          have hfU : f (equivRightU X) = 0 := by
            by_cases hBU : B < (equivRightU X).1.c.natAbs + (equivRightU X).1.d.natAbs
            · exact hB _ hBU
            · exact ih (B + 1 - ((equivRightU X).1.c.natAbs + (equivRightU X).1.d.natAbs)) (by omega) _ le_rfl
          have hfU2 : f (equivRightU2 X) = 0 := by
            by_cases hBU2 : B < (equivRightU2 X).1.c.natAbs + (equivRightU2 X).1.d.natAbs
            · exact hB _ hBU2
            · exact ih (B + 1 - ((equivRightU2 X).1.c.natAbs + (equivRightU2 X).1.d.natAbs)) (by omega) _ le_rfl
          linarith [hU X]
        rcases lt_trichotomy (M.1.c * M.1.d) 0 with hlt | hzero | hgt_mul
        · have hS_norm : (equivRightS M).1.c.natAbs + (equivRightS M).1.d.natAbs =
              M.1.c.natAbs + M.1.d.natAbs := by
            change ((M.1.mul matS).norm).c.natAbs + ((M.1.mul matS).norm).d.natAbs = _
            unfold Mat2Z.norm
            split_ifs <;> simp [Mat2Z.mul, Mat2Z.neg, matS] <;> omega
          have hS_mul : 0 < (equivRightS M).1.c * (equivRightS M).1.d := by
            change 0 < ((M.1.mul matS).norm).c * ((M.1.mul matS).norm).d
            unfold Mat2Z.norm
            split_ifs <;> simp [Mat2Z.mul, Mat2Z.neg, matS] <;> linarith
          have hfS := hpos_case (equivRightS M) hS_norm hS_mul
          linarith [hS M]
        · exact hCD0 M hzero
        · exact hpos_case M rfl hgt_mul
  exact fun M ↦ hdesc (B + 1 - (M.1.c.natAbs + M.1.d.natAbs)) M le_rfl

private theorem cusp_orbitSum_eq_one {p : ℕ} (hp : p.Prime) (M : CanonMat)
    (hdet : M.1.det = (p : ℤ)) (hc0 : M.1.c = 0) :
    orbitSum (pzTtilde p - lS (pzTtilde p)) M = 1 ∧
    orbitSum (TpInf p - rS (TpInf p)) M = 1 := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
  have hcanM := M.2.2; unfold Mat2Z.isCanon at hcanM
  have ha_pos : 0 < M.1.a := by omega
  have had : M.1.a * M.1.d = (p : ℤ) := by unfold Mat2Z.det at hdet; rw [hc0] at hdet; linarith
  have hd_pos : 0 < M.1.d := by nlinarith
  have hrS_zero : orbitSum (rS (TpInf p)) M = 0 := by
    unfold orbitSum Finsupp.sum
    refine Finset.sum_eq_zero fun X hX ↦ ?_
    refine ifNeg ?_; intro hEq
    obtain ⟨k, hk⟩ := (orbitRep_eq_iff X M).mp hEq
    have hXc0 : X.1.c = 0 := by
      have := congrArg (fun Y : CanonMat ↦ Y.1.c) hk
      simp [shiftLeftT] at this
      omega
    unfold TpInf at hX; simp only [hp.pos, ↓reduceDIte, map_add, map_sum] at hX
    rcases Finset.mem_union.mp (Finsupp.support_add hX) with h1 | h2
    · unfold rS actEquiv at h1
      change X ∈ (Finsupp.mapDomain equivRightS (Finsupp.single (cuspInf p hp.pos) 1)).support at h1
      rw [Finsupp.mapDomain_single] at h1
      have hEqX := Finset.mem_singleton.mp (Finsupp.support_single_subset h1)
      have hc1 : (equivRightS (cuspInf p hp.pos)).1.c = 1 := by
        dsimp [equivRightS, mkRightEquiv, cuspInf]
        have hc : ((Mat2Z.mk (p : ℤ) 0 0 1).mul matS).isCanon := Or.inl zero_lt_one
        rw [Mat2Z.norm_eq_self_of_isCanon hc]; rfl
      rw [hEqX, hc1] at hXc0; omega
    · rcases Finset.mem_biUnion.mp (Finsupp.support_finsetSum h2) with ⟨r, _, hr⟩
      unfold rS actEquiv at hr
      change X ∈ (Finsupp.mapDomain equivRightS (Finsupp.single (cuspSub p hp.pos r) 1)).support at hr
      rw [Finsupp.mapDomain_single] at hr
      have hEqX := Finset.mem_singleton.mp (Finsupp.support_single_subset hr)
      have hcp : (equivRightS (cuspSub p hp.pos r)).1.c = (p : ℤ) := by
        dsimp [equivRightS, mkRightEquiv, cuspSub]
        have hc : ((Mat2Z.mk 1 (r : ℤ) 0 (p : ℤ)).mul matS).isCanon := Or.inl (by dsimp [Mat2Z.mul, matS]; omega)
        rw [Mat2Z.norm_eq_self_of_isCanon hc]
        simp [Mat2Z.mul, matS]
      rw [hEqX, hcp] at hXc0; omega
  rcases hpZ.irreducible.isUnit_or_isUnit (a := M.1.a) (b := M.1.d) had.symm with hu | hu
  · -- Case `M.1.a = 1`, `M.1.d = p`
    have ha1 : M.1.a = 1 := by rcases Int.isUnit_iff.mp hu with h | h <;> omega
    have hdp : M.1.d = (p : ℤ) := by nlinarith
    let r0 : ℕ := (M.1.b % (p : ℤ)).toNat
    have hr0_nn : 0 ≤ M.1.b % (p : ℤ) := Int.emod_nonneg _ (by omega)
    have hr0_lt_z : M.1.b % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos _ (by omega)
    have hr0_z : (r0 : ℤ) = M.1.b % (p : ℤ) := Int.toNat_of_nonneg hr0_nn
    have hr0_lt : r0 < p := by exact_mod_cast (hr0_z ▸ hr0_lt_z)
    have hrep : orbitRep M = cuspSub p hp.pos r0 := by
      unfold orbitRep orbitIdx
      rw [ifNeg (by omega), hdp]
      apply Subtype.ext
      ext
      · dsimp [shiftLeftT, cuspSub]; rw [ha1, hc0]; ring
      · dsimp [shiftLeftT, cuspSub]; rw [hdp, hr0_z, Int.emod_def]; ring
      · dsimp [shiftLeftT, cuspSub]; exact hc0
      · dsimp [shiftLeftT, cuspSub]; exact hdp
    have hrep_orb : orbitRep (cuspSub p hp.pos r0) = cuspSub p hp.pos r0 :=
      orbitRep_cuspSub_of_lt hp.pos hr0_lt
    have hTp : orbitSum (TpInf p) M = 1 := by
      unfold TpInf; simp only [hp.pos, ↓reduceDIte]
      rw [orbitSum_add]
      have h0 : orbitSum (Finsupp.single (cuspInf p hp.pos) 1) M = 0 := by
        unfold orbitSum; rw [Finsupp.sum_single_index (by simp), hrep, orbitRep_cuspInf hp.pos]
        refine ifNeg ?_; intro hEq
        have := congrArg (fun Y : CanonMat ↦ Y.1.d) hEq
        simp [cuspInf, cuspSub] at this
        omega
      have h1 : orbitSum (∑ r ∈ Finset.range p, Finsupp.single (cuspSub p hp.pos r) 1) M = 1 := by
        have hlin : ∀ s : Finset ℕ, orbitSum (∑ r ∈ s, Finsupp.single (cuspSub p hp.pos r) 1) M =
            ∑ r ∈ s, orbitSum (Finsupp.single (cuspSub p hp.pos r) 1) M := by
          intro s; induction s using Finset.cons_induction with
          | empty => simp [orbitSum]
          | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, orbitSum_add, ih]
        rw [hlin, Finset.sum_eq_single r0]
        · unfold orbitSum; rw [Finsupp.sum_single_index (by simp), hrep, hrep_orb, ifPos rfl]
        · intro r hr hne
          have hr_lt' := Finset.mem_range.mp hr
          unfold orbitSum; rw [Finsupp.sum_single_index (by simp), hrep, orbitRep_cuspSub_of_lt hp.pos hr_lt']
          refine ifNeg ?_; intro hEq
          have hb : (r : ℤ) = (r0 : ℤ) := congrArg (fun Y : CanonMat ↦ Y.1.b) hEq
          exact hne (Nat.cast_injective hb)
        · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hr0_lt))
      rw [h0, h1, zero_add]
    refine ⟨?_, by rw [orbitSum_sub, hTp, hrS_zero, sub_zero]⟩
    have horb_T : orbitSum (pzTtilde p) M = if r0 = 0 ∨ r0 = p - 1 then (1 : ℚ) / 2 else 1 := by
      unfold orbitSum Finsupp.sum
      have hsingle : ∀ X ∈ (pzTtilde p).support,
          (if orbitRep X = orbitRep M then pzTtilde p X else 0) =
            if X = cuspSub p hp.pos r0 then pzTtilde p X else 0 := by
        intro X hX
        have hnz : pzTtilde p X ≠ 0 := Finsupp.mem_support_iff.mp hX
        rw [hrep]
        by_cases hEq : X = cuspSub p hp.pos r0
        · simp [hEq, hrep_orb]
        · rw [ifNeg hEq]; refine ifNeg ?_; intro horbEq
          have horbEq' : orbitRep (cuspSub p hp.pos r0) = orbitRep X := by rw [hrep_orb, horbEq]
          obtain ⟨k, hk⟩ := (orbitRep_eq_iff _ X).mp horbEq'
          have hX_form : X.1 = ⟨1, (r0 : ℤ) + k * (p : ℤ), 0, (p : ℤ)⟩ := by
            rw [hk]; ext <;> simp [shiftLeftT, cuspSub]
          have hk_ne0 : k ≠ 0 := by
            intro hk0; apply hEq; rw [hk, hk0, shiftLeftT_zero]
          have hval0 : pzTtilde p X = 0 := by
            simp only [pzTtilde, Finsupp.coe_sub, Pi.sub_apply,
              pzT1_apply hp.pos, pzT2_apply hp.pos, pzT3_apply hp.pos, pzT4_apply hp.pos]
            have hr0_b : (0 : ℤ) ≤ r0 ∧ (r0 : ℤ) < p := ⟨Nat.cast_nonneg r0, by exact_mod_cast hr0_lt⟩
            have hy_out : (r0 : ℤ) + k * (p : ℤ) < 0 ∨ (p : ℤ) ≤ (r0 : ℤ) + k * (p : ℤ) := by
              rcases lt_or_gt_of_ne hk_ne0 with hk_neg | hk_pos
              · left
                have : k * (p : ℤ) ≤ (-1) * (p : ℤ) := mul_le_mul_of_nonneg_right (by omega) (by omega)
                omega
              · right
                have : 1 * (p : ℤ) ≤ k * (p : ℤ) := mul_le_mul_of_nonneg_right (by omega) (by omega)
                omega
            have hw1 : w12T1 X.1 = 0 := by rw [hX_form]; unfold w12T1 w12Chain; dsimp; split_ifs <;> try omega
            have hw2 : w12T2 X.1 = 0 := by rw [hX_form]; unfold w12T2 w12Chain; dsimp; split_ifs <;> try omega
            have hw3 : w12T3 X.1 = 0 := by rw [hX_form]; unfold w12T3; dsimp
            have hw4 : w12T4 X.1 = 0 := by rw [hX_form]; unfold w12T4; dsimp; split_ifs <;> try omega
            simp [hw1, hw2, hw3, hw4]
          exact hnz hval0
      rw [Finset.sum_congr rfl hsingle]
      have hval_r0 : pzTtilde p (cuspSub p hp.pos r0) = if r0 = 0 ∨ r0 = p - 1 then (1 : ℚ) / 2 else 1 := by
        simp only [pzTtilde, Finsupp.coe_sub, Pi.sub_apply,
          pzT1_apply hp.pos, pzT2_apply hp.pos, pzT3_apply hp.pos, pzT4_apply hp.pos]
        have hd_c : (cuspSub p hp.pos r0).1.det = (p : ℤ) := by unfold cuspSub Mat2Z.det; dsimp; omega
        simp only [hd_c, ↓reduceIte]
        have hr0_b : (0 : ℤ) ≤ r0 ∧ (r0 : ℤ) < p := ⟨Nat.cast_nonneg r0, by exact_mod_cast hr0_lt⟩
        have hw2 : w12T2 (cuspSub p hp.pos r0).1 = 0 := by unfold cuspSub w12T2; dsimp; split_ifs <;> try omega
        have hw3 : w12T3 (cuspSub p hp.pos r0).1 = 0 := by unfold cuspSub w12T3; dsimp
        have hw4 : w12T4 (cuspSub p hp.pos r0).1 = 0 := by unfold cuspSub w12T4; dsimp; split_ifs <;> try omega
        rw [hw2, hw3, hw4]
        unfold cuspSub w12T1 w12Chain; dsimp
        (split_ifs <;> try norm_num) <;> omega
      by_cases hmem : cuspSub p hp.pos r0 ∈ (pzTtilde p).support
      · rw [Finset.sum_eq_single (cuspSub p hp.pos r0)]
        · simp [hval_r0]
        · intro b _ hne; exact ifNeg hne
        · intro hnot; exact False.elim (hnot hmem)
      · exfalso
        have hnz : pzTtilde p (cuspSub p hp.pos r0) ≠ 0 := by rw [hval_r0]; split_ifs <;> norm_num
        exact hmem (Finsupp.mem_support_iff.mpr hnz)
    have horb_lS : orbitSum (lS (pzTtilde p)) M = if r0 = 0 ∨ r0 = p - 1 then -(1 : ℚ) / 2 else 0 := by
      unfold orbitSum lS actEquiv
      change (Finsupp.mapDomain equivLeftS (pzTtilde p)).sum _ = _
      rw [Finsupp.sum_mapDomain_index (fun _ ↦ by simp) (fun _ _ _ ↦ by split_ifs <;> ring)]
      unfold Finsupp.sum
      let Y0 : CanonMat := ⟨⟨0, -(p : ℤ), 1, 0⟩, ⟨by unfold Mat2Z.det; dsimp; omega, Or.inl zero_lt_one⟩⟩
      let Ym1 : CanonMat := ⟨⟨0, -(p : ℤ), 1, -1⟩, ⟨by unfold Mat2Z.det; dsimp; omega, Or.inl zero_lt_one⟩⟩
      let target : CanonMat := if r0 = 0 then Y0 else Ym1
      by_cases hcase : r0 = 0 ∨ r0 = p - 1
      · rw [ifPos hcase]
        have hsingle : ∀ Z ∈ (pzTtilde p).support,
            (if orbitRep (equivLeftS Z) = orbitRep M then pzTtilde p Z else 0) =
              if Z = target then pzTtilde p Z else 0 := by
          intro Z hZ
          have hnz : pzTtilde p Z ≠ 0 := Finsupp.mem_support_iff.mp hZ
          rw [hrep]
          by_cases hZeq : Z = target
          · rw [hZeq]
            have horb_t : orbitRep (equivLeftS target) = cuspSub p hp.pos r0 := by
              rw [← hrep_orb, orbitRep_eq_iff]
              rcases hcase with hr00 | hr_last
              · refine ⟨0, ?_⟩
                apply Subtype.ext; dsimp [target]
                rw [ifPos hr00, hr00]
                dsimp [Y0, equivLeftS, mkLeftEquiv, shiftLeftT, cuspSub]
                have hnc : ¬ (matS.mul ⟨0, -(p : ℤ), 1, 0⟩).isCanon := by
                  unfold Mat2Z.isCanon; simp [matS, Mat2Z.mul]
                unfold Mat2Z.norm; rw [ifNeg hnc]
                ext <;> simp [matS, Mat2Z.mul, Mat2Z.neg]
              · refine ⟨1, ?_⟩
                have hne0 : r0 ≠ 0 := by omega
                have hr_z : (r0 : ℤ) = (p : ℤ) - 1 := by omega
                apply Subtype.ext; dsimp [target]
                rw [ifNeg hne0]
                dsimp [Ym1, equivLeftS, mkLeftEquiv, shiftLeftT, cuspSub]
                have hnc : ¬ (matS.mul ⟨0, -(p : ℤ), 1, -1⟩).isCanon := by
                  unfold Mat2Z.isCanon; simp [matS, Mat2Z.mul]
                unfold Mat2Z.norm; rw [ifNeg hnc]
                (ext <;> simp [matS, Mat2Z.mul, Mat2Z.neg, hr_z]); omega
            rw [ifPos horb_t, ifPos rfl]
          · rw [ifNeg hZeq]; refine ifNeg ?_; intro horbEq
            have horbEq' : orbitRep (cuspSub p hp.pos r0) = orbitRep (equivLeftS Z) := by rw [hrep_orb, horbEq]
            obtain ⟨k, hk⟩ := (orbitRep_eq_iff _ (equivLeftS Z)).mp horbEq'
            have hZ_eq : Z = equivLeftS (shiftLeftT k (cuspSub p hp.pos r0)) := by
              have := congrArg equivLeftS hk
              rwa [equivLeftS_invol Z] at this
            have hZ_val : Z.1 = ⟨0, -(p : ℤ), 1, (r0 : ℤ) + k * (p : ℤ)⟩ := by
              rw [hZ_eq]
              change (matS.mul (shiftLeftT k (cuspSub p hp.pos r0)).1).norm = _
              have hc : (matS.mul (shiftLeftT k (cuspSub p hp.pos r0)).1).isCanon :=
                Or.inl (by simp [shiftLeftT, cuspSub, matS, Mat2Z.mul])
              rw [Mat2Z.norm_eq_self_of_isCanon hc]
              ext <;> simp [shiftLeftT, cuspSub, matS, Mat2Z.mul]
            have hy_not : ¬ (-1 ≤ (r0 : ℤ) + k * (p : ℤ) ∧ (r0 : ℤ) + k * (p : ℤ) ≤ 0) := by
              rintro ⟨hge, hle⟩
              apply hZeq
              rcases hcase with hr00 | hr_last
              · have hr_z : (r0 : ℤ) = 0 := by exact_mod_cast hr00
                have hk_lt : k < 1 := by
                  by_contra h; have : 1 * (p : ℤ) ≤ k * (p : ℤ) := mul_le_mul_of_nonneg_right (by omega) (by omega); omega
                have hk_gt : -1 < k := by
                  by_contra h; have : k * (p : ℤ) ≤ (-1) * (p : ℤ) := mul_le_mul_of_nonneg_right (by omega) (by omega); omega
                have hk0 : k = 0 := by omega
                dsimp [target]; rw [ifPos hr00]; apply Subtype.ext; rw [hZ_val, hr_z, hk0]; ext <;> simp [Y0]
              · have hr_z : (r0 : ℤ) = (p : ℤ) - 1 := by omega
                have hk_lt : k < 0 := by
                  by_contra h; have : 0 ≤ k * (p : ℤ) := mul_nonneg (by omega) (by omega); omega
                have hk_gt : -2 < k := by
                  by_contra h; have : k * (p : ℤ) ≤ (-2) * (p : ℤ) := mul_le_mul_of_nonneg_right (by omega) (by omega); omega
                have hkm1 : k = -1 := by omega
                have hne0 : r0 ≠ 0 := by omega
                dsimp [target]; rw [ifNeg hne0]; apply Subtype.ext; rw [hZ_val, hr_z, hkm1]
                (ext <;> simp [Ym1]); ring
            have hval0 : pzTtilde p Z = 0 := by
              simp only [pzTtilde, Finsupp.coe_sub, Pi.sub_apply,
                pzT1_apply hp.pos, pzT2_apply hp.pos, pzT3_apply hp.pos, pzT4_apply hp.pos]
              have hw1 : w12T1 Z.1 = 0 := by rw [hZ_val]; unfold w12T1; dsimp
              have hw2 : w12T2 Z.1 = 0 := by rw [hZ_val]; unfold w12T2 w12Chain; dsimp; split_ifs <;> try omega
              have hw3 : w12T3 Z.1 = 0 := by rw [hZ_val]; unfold w12T3; dsimp; split_ifs <;> try omega
              have hw4 : w12T4 Z.1 = 0 := by rw [hZ_val]; unfold w12T4; dsimp; split_ifs <;> try omega
              simp [hw1, hw2, hw3, hw4]
            exact hnz hval0
        rw [Finset.sum_congr rfl hsingle]
        have hval_t : pzTtilde p target = -(1 : ℚ) / 2 := by
          by_cases hr00 : r0 = 0
          · have ht_eq : target = Y0 := ifPos hr00
            rw [ht_eq]
            simp only [pzTtilde, Finsupp.coe_sub, Pi.sub_apply,
              pzT1_apply hp.pos, pzT2_apply hp.pos, pzT3_apply hp.pos, pzT4_apply hp.pos]
            have hd : Y0.1.det = (p : ℤ) := by unfold Mat2Z.det; dsimp [Y0]; ring
            simp only [hd, ↓reduceIte]
            have hw1 : w12T1 Y0.1 = 0 := by unfold w12T1; dsimp [Y0]
            have hw2 : w12T2 Y0.1 = 0 := by unfold w12T2 w12Chain; dsimp [Y0]; split_ifs <;> try omega
            have hw3 : w12T3 Y0.1 = 6 := by unfold w12T3; dsimp [Y0]; split_ifs <;> try omega
            have hw4 : w12T4 Y0.1 = 0 := by unfold w12T4; dsimp [Y0]; split_ifs <;> try omega
            rw [hw1, hw2, hw3, hw4]; norm_num
          · have ht_eq : target = Ym1 := ifNeg hr00
            rw [ht_eq]
            simp only [pzTtilde, Finsupp.coe_sub, Pi.sub_apply,
              pzT1_apply hp.pos, pzT2_apply hp.pos, pzT3_apply hp.pos, pzT4_apply hp.pos]
            have hd : Ym1.1.det = (p : ℤ) := by unfold Mat2Z.det; dsimp [Ym1]; ring
            simp only [hd, ↓reduceIte]
            have hw1 : w12T1 Ym1.1 = 0 := by unfold w12T1; dsimp [Ym1]
            have hw2 : w12T2 Ym1.1 = 0 := by unfold w12T2 w12Chain; dsimp [Ym1]; split_ifs <;> try omega
            have hw3 : w12T3 Ym1.1 = 6 := by unfold w12T3; dsimp [Ym1]; split_ifs <;> try omega
            have hw4 : w12T4 Ym1.1 = 0 := by unfold w12T4; dsimp [Ym1]; split_ifs <;> try omega
            rw [hw1, hw2, hw3, hw4]; norm_num
        have hmem_t : target ∈ (pzTtilde p).support := Finsupp.mem_support_iff.mpr (by rw [hval_t]; norm_num)
        rw [Finset.sum_eq_single target]
        · simp [hval_t]
        · intro b _ hne; exact ifNeg hne
        · intro hnot; exact False.elim (hnot hmem_t)
      · rw [ifNeg hcase]
        refine Finset.sum_eq_zero fun Z hZ ↦ ?_
        have hnz : pzTtilde p Z ≠ 0 := Finsupp.mem_support_iff.mp hZ
        rw [hrep]
        dsimp only
        refine ifNeg ?_; intro horbEq
        have horbEq' : orbitRep (cuspSub p hp.pos r0) = orbitRep (equivLeftS Z) := by rw [hrep_orb, horbEq]
        obtain ⟨k, hk⟩ := (orbitRep_eq_iff _ (equivLeftS Z)).mp horbEq'
        have hZ_eq : Z = equivLeftS (shiftLeftT k (cuspSub p hp.pos r0)) := by
          have := congrArg equivLeftS hk
          rwa [equivLeftS_invol Z] at this
        have hZ_val : Z.1 = ⟨0, -(p : ℤ), 1, (r0 : ℤ) + k * (p : ℤ)⟩ := by
          rw [hZ_eq]
          change (matS.mul (shiftLeftT k (cuspSub p hp.pos r0)).1).norm = _
          have hc : (matS.mul (shiftLeftT k (cuspSub p hp.pos r0)).1).isCanon :=
            Or.inl (by simp [shiftLeftT, cuspSub, matS, Mat2Z.mul])
          rw [Mat2Z.norm_eq_self_of_isCanon hc]
          ext <;> simp [shiftLeftT, cuspSub, matS, Mat2Z.mul]
        have hr0_mid : (1 : ℤ) ≤ r0 ∧ (r0 : ℤ) ≤ (p : ℤ) - 2 := by omega
        have hy_not : ¬ (-1 ≤ (r0 : ℤ) + k * (p : ℤ) ∧ (r0 : ℤ) + k * (p : ℤ) ≤ 0) := by
          rintro ⟨hge, hle⟩
          rcases le_or_gt 0 k with hk0 | hk_neg
          · have : 0 ≤ k * (p : ℤ) := mul_nonneg hk0 (by omega)
            omega
          · have : k * (p : ℤ) ≤ (-1) * (p : ℤ) := mul_le_mul_of_nonneg_right (by omega) (by omega)
            omega
        have hval0 : pzTtilde p Z = 0 := by
          simp only [pzTtilde, Finsupp.coe_sub, Pi.sub_apply,
            pzT1_apply hp.pos, pzT2_apply hp.pos, pzT3_apply hp.pos, pzT4_apply hp.pos]
          have hw1 : w12T1 Z.1 = 0 := by rw [hZ_val]; unfold w12T1; dsimp
          have hw2 : w12T2 Z.1 = 0 := by rw [hZ_val]; unfold w12T2 w12Chain; dsimp; split_ifs <;> try omega
          have hw3 : w12T3 Z.1 = 0 := by rw [hZ_val]; unfold w12T3; dsimp; split_ifs <;> try omega
          have hw4 : w12T4 Z.1 = 0 := by rw [hZ_val]; unfold w12T4; dsimp; split_ifs <;> try omega
          simp [hw1, hw2, hw3, hw4]
        exact hnz hval0
    rw [orbitSum_sub, horb_T, horb_lS]
    split_ifs <;> norm_num
  · -- Case `M.1.d = 1`, `M.1.a = p` (`cuspInf`)
    have hd1 : M.1.d = 1 := by rcases Int.isUnit_iff.mp hu with h | h <;> omega
    have hap : M.1.a = (p : ℤ) := by nlinarith
    have hrep : orbitRep M = cuspInf p hp.pos := by
      unfold orbitRep orbitIdx
      rw [ifNeg (by omega), hd1, Int.ediv_one]
      apply Subtype.ext; ext <;> simp [shiftLeftT, cuspInf, hap, hc0, hd1]
    have hrep_inf : orbitRep (cuspInf p hp.pos) = cuspInf p hp.pos :=
      orbitRep_cuspInf hp.pos
    have hTp : orbitSum (TpInf p) M = 1 := by
      unfold TpInf; simp only [hp.pos, ↓reduceDIte]
      rw [orbitSum_add]
      have h0 : orbitSum (Finsupp.single (cuspInf p hp.pos) 1) M = 1 := by
        unfold orbitSum; rw [Finsupp.sum_single_index (by simp), hrep, hrep_inf, ifPos rfl]
      have h1 : orbitSum (∑ r ∈ Finset.range p, Finsupp.single (cuspSub p hp.pos r) 1) M = 0 := by
        have hlin : ∀ s : Finset ℕ, orbitSum (∑ r ∈ s, Finsupp.single (cuspSub p hp.pos r) 1) M =
            ∑ r ∈ s, orbitSum (Finsupp.single (cuspSub p hp.pos r) 1) M := by
          intro s; induction s using Finset.cons_induction with
          | empty => simp [orbitSum]
          | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, orbitSum_add, ih]
        rw [hlin]
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        have hr_lt := Finset.mem_range.mp hr
        unfold orbitSum; rw [Finsupp.sum_single_index (by simp), hrep, orbitRep_cuspSub_of_lt hp.pos hr_lt]
        refine ifNeg ?_; intro hEq
        have := congrArg (fun Y : CanonMat ↦ Y.1.d) hEq
        simp [cuspSub, cuspInf] at this
        omega
      rw [h0, h1, add_zero]
    refine ⟨?_, by rw [orbitSum_sub, hTp, hrS_zero, sub_zero]⟩
    have horb_T : orbitSum (pzTtilde p) M = 0 := by
      unfold orbitSum Finsupp.sum
      refine Finset.sum_eq_zero fun X hX ↦ ?_
      have hnz : pzTtilde p X ≠ 0 := Finsupp.mem_support_iff.mp hX
      rw [hrep]; dsimp only; refine ifNeg ?_; intro horbEq
      have horbEq' : orbitRep (cuspInf p hp.pos) = orbitRep X := by rw [hrep_inf, horbEq]
      obtain ⟨k, hk⟩ := (orbitRep_eq_iff _ X).mp horbEq'
      have hX_val : X.1 = ⟨(p : ℤ), k, 0, 1⟩ := by rw [hk]; ext <;> simp [shiftLeftT, cuspInf]
      have hval0 : pzTtilde p X = 0 := by
        simp only [pzTtilde, Finsupp.coe_sub, Pi.sub_apply,
          pzT1_apply hp.pos, pzT2_apply hp.pos, pzT3_apply hp.pos, pzT4_apply hp.pos]
        have hw1 : w12T1 X.1 = 0 := by rw [hX_val]; unfold w12T1 w12Chain; dsimp; split_ifs <;> try omega
        have hw2 : w12T2 X.1 = 0 := by rw [hX_val]; unfold w12T2; dsimp; split_ifs <;> try omega
        have hw3 : w12T3 X.1 = 0 := by rw [hX_val]; unfold w12T3; dsimp; split_ifs <;> try omega
        have hw4 : w12T4 X.1 = 0 := by rw [hX_val]; unfold w12T4; dsimp
        simp [hw1, hw2, hw3, hw4]
      exact hnz hval0
    have horb_lS : orbitSum (lS (pzTtilde p)) M = -1 := by
      unfold orbitSum lS actEquiv
      change (Finsupp.mapDomain equivLeftS (pzTtilde p)).sum _ = -1
      rw [Finsupp.sum_mapDomain_index (fun _ ↦ by simp) (fun _ _ _ ↦ by split_ifs <;> ring)]
      unfold Finsupp.sum
      let Z0 : CanonMat := ⟨⟨0, -1, (p : ℤ), 0⟩, ⟨by unfold Mat2Z.det; dsimp; omega, Or.inl (by dsimp; omega)⟩⟩
      let Zm1 : CanonMat := ⟨⟨0, -1, (p : ℤ), -1⟩, ⟨by unfold Mat2Z.det; dsimp; omega, Or.inl (by dsimp; omega)⟩⟩
      have hZ0_val : pzTtilde p Z0 = -(1 : ℚ) / 2 := by
        simp only [pzTtilde, Finsupp.coe_sub, Pi.sub_apply,
          pzT1_apply hp.pos, pzT2_apply hp.pos, pzT3_apply hp.pos, pzT4_apply hp.pos]
        have hd : Z0.1.det = (p : ℤ) := by unfold Mat2Z.det; dsimp [Z0]; ring
        simp only [hd, ↓reduceIte]
        have hw1 : w12T1 Z0.1 = 0 := by unfold w12T1; dsimp [Z0]; split_ifs <;> try omega
        have hw2 : w12T2 Z0.1 = 0 := by unfold w12T2 w12Chain; dsimp [Z0]
        have hw3 : w12T3 Z0.1 = 0 := by unfold w12T3; dsimp [Z0]; split_ifs <;> try omega
        have hw4 : w12T4 Z0.1 = 6 := by unfold w12T4; dsimp [Z0]; split_ifs <;> try omega
        rw [hw1, hw2, hw3, hw4]; norm_num
      have hZm1_val : pzTtilde p Zm1 = -(1 : ℚ) / 2 := by
        simp only [pzTtilde, Finsupp.coe_sub, Pi.sub_apply,
          pzT1_apply hp.pos, pzT2_apply hp.pos, pzT3_apply hp.pos, pzT4_apply hp.pos]
        have hd : Zm1.1.det = (p : ℤ) := by unfold Mat2Z.det; dsimp [Zm1]; ring
        simp only [hd, ↓reduceIte]
        have hw1 : w12T1 Zm1.1 = 0 := by unfold w12T1; dsimp [Zm1]; split_ifs <;> try omega
        have hw2 : w12T2 Zm1.1 = 0 := by unfold w12T2 w12Chain; dsimp [Zm1]
        have hw3 : w12T3 Zm1.1 = 0 := by unfold w12T3; dsimp [Zm1]; split_ifs <;> try omega
        have hw4 : w12T4 Zm1.1 = 6 := by unfold w12T4; dsimp [Zm1]; split_ifs <;> try omega
        rw [hw1, hw2, hw3, hw4]; norm_num
      have hne_01 : Z0 ≠ Zm1 := by intro h; have := congrArg (fun Y : CanonMat ↦ Y.1.d) h; dsimp [Z0, Zm1] at this; omega
      have hsub : ({Z0, Zm1} : Finset CanonMat) ⊆ (pzTtilde p).support := by
        intro Z hZ; simp only [Finset.mem_insert, Finset.mem_singleton] at hZ
        rcases hZ with rfl | rfl <;> exact Finsupp.mem_support_iff.mpr (by first | (rw [hZ0_val]; norm_num) | (rw [hZm1_val]; norm_num))
      rw [← Finset.sum_subset hsub (fun Z hZ hnot ↦ by
        have hnz : pzTtilde p Z ≠ 0 := Finsupp.mem_support_iff.mp hZ
        rw [hrep]; dsimp only; refine ifNeg ?_; intro horbEq
        have horbEq' : orbitRep (cuspInf p hp.pos) = orbitRep (equivLeftS Z) := by rw [hrep_inf, horbEq]
        obtain ⟨k, hk⟩ := (orbitRep_eq_iff _ (equivLeftS Z)).mp horbEq'
        have hZ_eq : Z = equivLeftS (shiftLeftT k (cuspInf p hp.pos)) := by
          have := congrArg equivLeftS hk
          rwa [equivLeftS_invol Z] at this
        have hZ_val : Z.1 = ⟨0, -1, (p : ℤ), k⟩ := by
          rw [hZ_eq]
          change (matS.mul (shiftLeftT k (cuspInf p hp.pos)).1).norm = _
          have hc : (matS.mul (shiftLeftT k (cuspInf p hp.pos)).1).isCanon :=
            Or.inl (by simp [shiftLeftT, cuspInf, matS, Mat2Z.mul]; omega)
          rw [Mat2Z.norm_eq_self_of_isCanon hc]
          ext <;> simp [shiftLeftT, cuspInf, matS, Mat2Z.mul]
        have hk_not : k ≠ 0 ∧ k ≠ -1 := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          refine ⟨fun hk0 ↦ hnot.1 ?_, fun hkm1 ↦ hnot.2 ?_⟩
          · apply Subtype.ext; rw [hZ_val, hk0]
          · apply Subtype.ext; rw [hZ_val, hkm1]
        have hval0 : pzTtilde p Z = 0 := by
          simp only [pzTtilde, Finsupp.coe_sub, Pi.sub_apply,
            pzT1_apply hp.pos, pzT2_apply hp.pos, pzT3_apply hp.pos, pzT4_apply hp.pos]
          have hw1 : w12T1 Z.1 = 0 := by rw [hZ_val]; unfold w12T1; dsimp; split_ifs <;> try omega
          have hw2 : w12T2 Z.1 = 0 := by rw [hZ_val]; unfold w12T2 w12Chain; dsimp; split_ifs <;> try omega
          have hw3 : w12T3 Z.1 = 0 := by rw [hZ_val]; unfold w12T3; dsimp; split_ifs <;> try omega
          have hw4 : w12T4 Z.1 = 0 := by rw [hZ_val]; unfold w12T4; dsimp; split_ifs <;> try omega
          simp [hw1, hw2, hw3, hw4]
        exact hnz hval0)]
      rw [Finset.sum_pair hne_01, hrep]
      dsimp only
      have horb0 : orbitRep (equivLeftS Z0) = cuspInf p hp.pos := by
        rw [← hrep_inf, orbitRep_eq_iff]; refine ⟨0, ?_⟩
        apply Subtype.ext; dsimp [Z0, equivLeftS, mkLeftEquiv, shiftLeftT, cuspInf]
        have hnc : ¬ (matS.mul ⟨0, -1, (p : ℤ), 0⟩).isCanon := by
          unfold Mat2Z.isCanon; simp [matS, Mat2Z.mul]
        unfold Mat2Z.norm; rw [ifNeg hnc]
        ext <;> simp [matS, Mat2Z.mul, Mat2Z.neg]
      have horbm1 : orbitRep (equivLeftS Zm1) = cuspInf p hp.pos := by
        rw [← hrep_inf, orbitRep_eq_iff]; refine ⟨1, ?_⟩
        apply Subtype.ext; dsimp [Zm1, equivLeftS, mkLeftEquiv, shiftLeftT, cuspInf]
        have hnc : ¬ (matS.mul ⟨0, -1, (p : ℤ), -1⟩).isCanon := by
          unfold Mat2Z.isCanon; simp [matS, Mat2Z.mul]
        unfold Mat2Z.norm; rw [ifNeg hnc]
        ext <;> simp [matS, Mat2Z.mul, Mat2Z.neg]
      rw [ifPos horb0, ifPos horbm1, hZ0_val, hZm1_val]
      norm_num
    rw [orbitSum_sub, horb_T, horb_lS]
    norm_num

/-- **PA1 (Popa–Zagier Theorem 1 `(B) ⇒ (A)` at every prime `p`).**
At every prime `p`, `(pzTtilde p - lS (pzTtilde p)) - (TpInf p - rS (TpInf p)) = Q - lT Q`
for an explicit `Q : Rp` supported on determinant-`p` matrices. -/
theorem pz_propA_of_prime {p : ℕ} (hp : p.Prime) :
    ∃ Q : Rp, (∀ M ∈ Q.support, M.1.det = (p : ℤ)) ∧
      (pzTtilde p - lS (pzTtilde p)) - (TpInf p - rS (TpInf p)) = Q - lT Q := by
  let δ : Rp := (pzTtilde p - lS (pzTtilde p)) - (TpInf p - rS (TpInf p))
  have hT_det : ∀ M ∈ (pzTtilde p).support, M.1.det = (p : ℤ) := by
    intro M hM
    have hnz : pzTtilde p M ≠ 0 := Finsupp.mem_support_iff.mp hM
    by_contra hne
    simp [pzTtilde, pzT1_apply hp.pos, pzT2_apply hp.pos, pzT3_apply hp.pos, pzT4_apply hp.pos, hne] at hnz
  have hδ_det : ∀ M ∈ δ.support, M.1.det = (p : ℤ) := by
    intro M hM
    rcases Finset.mem_union.mp (Finsupp.support_sub hM) with h1 | h2
    · rcases Finset.mem_union.mp (Finsupp.support_sub h1) with h1a | h1b
      · exact hT_det M h1a
      · have hnz : (lS (pzTtilde p)) M ≠ 0 := Finsupp.mem_support_iff.mp h1b
        rw [lS, actEquiv_apply] at hnz
        have hd := hT_det _ (Finsupp.mem_support_iff.mpr hnz)
        change (matS.mul M.1).norm.det = (p : ℤ) at hd
        have hdS : matS.det = 1 := by decide
        rw [Mat2Z.det_norm, Mat2Z.det_mul, hdS, one_mul] at hd; exact hd
    · rcases Finset.mem_union.mp (Finsupp.support_sub h2) with h2a | h2b
      · exact TpInf_support_det hp.pos M h2a
      · have hnz : (rS (TpInf p)) M ≠ 0 := Finsupp.mem_support_iff.mp h2b
        rw [rS, actEquiv_apply] at hnz
        have hd := TpInf_support_det hp.pos _ (Finsupp.mem_support_iff.mpr hnz)
        change (M.1.mul matS).norm.det = (p : ℤ) at hd
        have hdS : matS.det = 1 := by decide
        rw [Mat2Z.det_norm, Mat2Z.det_mul, hdS, mul_one] at hd; exact hd
  refine exists_sub_lT_of_orbitSum_zero δ hδ_det ?_
  let B : ℕ := δ.support.sup fun X ↦ X.1.c.natAbs + X.1.d.natAbs
  refine bass_serre_tree_vanishing (orbitSum δ) B ?_ ?_ ?_ ?_
  · intro M hgt
    unfold orbitSum Finsupp.sum
    refine Finset.sum_eq_zero fun X hX ↦ ?_
    refine ifNeg ?_; intro hEq
    obtain ⟨k, hk⟩ := (orbitRep_eq_iff X M).mp hEq
    have hc_eq : M.1.c = X.1.c := by rw [hk]; rfl
    have hd_eq : M.1.d = X.1.d := by rw [hk]; rfl
    have hle : X.1.c.natAbs + X.1.d.natAbs ≤ B :=
      Finset.le_sup (f := fun Y : CanonMat ↦ Y.1.c.natAbs + Y.1.d.natAbs) hX
    rw [← hc_eq, ← hd_eq] at hle
    omega
  · intro M
    rw [← orbitSum_rS, ← orbitSum_add]
    obtain ⟨⟨ηS, hS⟩, _⟩ := pz_thm4a_propB hp.pos
    have hTpS : (TpInf p - rS (TpInf p)) + rS (TpInf p - rS (TpInf p)) = 0 := by
      rw [map_sub, rS_rS]; abel
    have hlS_sum : (pzTtilde p - lS (pzTtilde p)) + rS (pzTtilde p - lS (pzTtilde p)) =
        (pzTtilde p + rS (pzTtilde p)) - lS (pzTtilde p + rS (pzTtilde p)) := by
      rw [map_sub, map_add, lAct_comm_rAct_S_S]; abel
    have hδS : δ + rS δ = (pzTtilde p + rS (pzTtilde p)) - lS (pzTtilde p + rS (pzTtilde p)) := by
      dsimp [δ]
      have : ((pzTtilde p - lS (pzTtilde p)) - (TpInf p - rS (TpInf p))) +
          rS ((pzTtilde p - lS (pzTtilde p)) - (TpInf p - rS (TpInf p))) =
          ((pzTtilde p - lS (pzTtilde p)) + rS (pzTtilde p - lS (pzTtilde p))) -
          ((TpInf p - rS (TpInf p)) + rS (TpInf p - rS (TpInf p))) := by
        rw [map_sub]; abel
      rw [this, hTpS, sub_zero, hlS_sum]
    rw [hδS, hS]
    let ζ := lS (ηS + lU ηS + lU2 ηS)
    have h_ann : (ηS + lU ηS + lU2 ηS) - lS (ηS + lU ηS + lU2 ηS) = -(ζ - lT ζ) := by
      change (ηS + lU ηS + lU2 ηS) - lS (ηS + lU ηS + lU2 ηS) =
        -(lS (ηS + lU ηS + lU2 ηS) - lT (lS (ηS + lU ηS + lU2 ηS)))
      simp only [lT_eq_lU_lS, lS_lS, map_add, lU_lU, lU_lU2]
      abel
    rw [h_ann, orbitSum_neg, orbitSum_sub_lT, neg_zero]
  · intro M
    rw [← orbitSum_rU, ← orbitSum_rU2, ← orbitSum_add, ← orbitSum_add]
    obtain ⟨_, ⟨ηU, hU⟩⟩ := pz_thm4a_propB hp.pos
    have h1 : (pzTtilde p - lS (pzTtilde p)) + rU (pzTtilde p - lS (pzTtilde p)) +
        rU2 (pzTtilde p - lS (pzTtilde p)) = 0 := by
      have hcomm : (pzTtilde p - lS (pzTtilde p)) + rU (pzTtilde p - lS (pzTtilde p)) +
          rU2 (pzTtilde p - lS (pzTtilde p)) =
          (pzTtilde p + rU (pzTtilde p) + rU2 (pzTtilde p)) -
          lS (pzTtilde p + rU (pzTtilde p) + rU2 (pzTtilde p)) := by
        rw [map_sub, map_sub, map_add, map_add, lS_comm_rU, lS_comm_rU2]; abel
      rw [hcomm, hU, map_add, lS_lS]; abel
    have h2 : (TpInf p - rS (TpInf p)) + rU (TpInf p - rS (TpInf p)) +
        rU2 (TpInf p - rS (TpInf p)) =
        -(rS (TpInf p - rT (TpInf p)) + rU (rS (TpInf p - rT (TpInf p))) +
          rU2 (rS (TpInf p - rT (TpInf p)))) := by
      rw [map_sub, map_sub, map_sub, rS_rT_eq_rU, map_sub, map_sub, rU_rU, rU2_rU]
      abel
    have hδU : δ + rU δ + rU2 δ =
        rS (TpInf p - rT (TpInf p)) + rU (rS (TpInf p - rT (TpInf p))) +
          rU2 (rS (TpInf p - rT (TpInf p))) := by
      have hsplit : δ + rU δ + rU2 δ =
          ((pzTtilde p - lS (pzTtilde p)) + rU (pzTtilde p - lS (pzTtilde p)) +
            rU2 (pzTtilde p - lS (pzTtilde p))) -
          ((TpInf p - rS (TpInf p)) + rU (TpInf p - rS (TpInf p)) +
            rU2 (TpInf p - rS (TpInf p))) := by
        dsimp [δ]; simp only [map_sub]; abel
      rw [hsplit, h1, h2]; abel
    rw [hδU, orbitSum_add, orbitSum_add, orbitSum_rU, orbitSum_rU2,
      orbitSum_rS, orbitSum_rS, orbitSum_rS,
      orbitSum_TpInf_sub_rT hp.pos, orbitSum_TpInf_sub_rT hp.pos, orbitSum_TpInf_sub_rT hp.pos]
    ring
  · intro M hc0
    by_cases hdet : M.1.det = (p : ℤ)
    · obtain ⟨h1, h2⟩ := cusp_orbitSum_eq_one hp M hdet hc0
      dsimp [δ]
      rw [orbitSum_sub, h1, h2, sub_self]
    · unfold orbitSum Finsupp.sum
      refine Finset.sum_eq_zero fun X hX ↦ ?_
      refine ifNeg ?_; intro hEq
      obtain ⟨k, hk⟩ := (orbitRep_eq_iff X M).mp hEq
      have hd_eq : M.1.det = X.1.det := by rw [hk, shiftLeftT_det]
      exact hdet (hd_eq.trans (hδ_det X hX))

/-! ### PA2 & PA3: Symmetric-`10` representation `sym10Mat`, Proposition 3 (`N3`), and `Sym¹⁰` trace (`N5`) -/

/-- Multiply a homogeneous polynomial coefficient sequence `f : ℕ → R` by `(p X + q Y)`. -/
def mulLinStep {R : Type*} [CommRing R] (p q : R) (f : ℕ → R) : ℕ → R
  | 0 => p * f 0
  | i + 1 => p * f (i + 1) + q * f i

/-- Evaluate `∑_{i=0}^m f(i) X^{m-i} Y^i`. -/
def evalHomogN {R : Type*} [CommRing R] (m : ℕ) (f : ℕ → R) (X Y : R) : R :=
  ∑ i ∈ Finset.range (m + 1), f i * X ^ (m - i) * Y ^ i

private theorem mulLinStep_support {R : Type*} [CommRing R] (p q : R) (m : ℕ) (f : ℕ → R)
    (hf : ∀ i : ℕ, m < i → f i = 0) :
    ∀ i : ℕ, m + 1 < i → mulLinStep p q f i = 0 := by
  intro i hi
  cases i with
  | zero => omega
  | succ k =>
    simp only [mulLinStep]
    rw [hf (k + 1) (by omega), hf k (by omega)]
    ring

theorem evalHomogN_mulLinStep {R : Type*} [CommRing R] (p q : R) (m : ℕ) (f : ℕ → R)
    (hf : ∀ i : ℕ, m < i → f i = 0) (X Y : R) :
    evalHomogN (m + 1) (mulLinStep p q f) X Y = (p * X + q * Y) * evalHomogN m f X Y := by
  unfold evalHomogN
  rw [Finset.sum_range_succ' _ (m + 1)]
  simp only [mulLinStep, Nat.sub_zero, pow_zero, mul_one]
  have hsplit : (∑ k ∈ Finset.range (m + 1),
      (p * f (k + 1) + q * f k) * X ^ (m + 1 - (k + 1)) * Y ^ (k + 1)) =
      (∑ k ∈ Finset.range (m + 1), p * f (k + 1) * X ^ (m - k) * Y ^ (k + 1)) +
      (∑ k ∈ Finset.range (m + 1), q * f k * X ^ (m - k) * Y ^ (k + 1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.add_sub_add_right]; ring
  rw [hsplit]
  have hp_last : (∑ k ∈ Finset.range (m + 1), p * f (k + 1) * X ^ (m - k) * Y ^ (k + 1)) =
      ∑ k ∈ Finset.range m, p * f (k + 1) * X ^ (m - k) * Y ^ (k + 1) := by
    rw [Finset.sum_range_succ, hf (m + 1) (by omega)]; ring
  rw [hp_last]
  have hp_comb : p * f 0 * X ^ (m + 1) +
      (∑ k ∈ Finset.range m, p * f (k + 1) * X ^ (m - k) * Y ^ (k + 1)) =
      p * X * ∑ i ∈ Finset.range (m + 1), f i * X ^ (m - i) * Y ^ i := by
    rw [Finset.mul_sum, Finset.sum_range_succ', add_comm (∑ k ∈ Finset.range m, _)]
    simp only [Nat.sub_zero, pow_zero, mul_one]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k < m := Finset.mem_range.mp hk
      have hsub : m - k = (m - (k + 1)) + 1 := by omega
      rw [hsub, pow_succ]; ring
  have hq_comb : (∑ k ∈ Finset.range (m + 1), q * f k * X ^ (m - k) * Y ^ (k + 1)) =
      q * Y * ∑ i ∈ Finset.range (m + 1), f i * X ^ (m - i) * Y ^ i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pow_succ]; ring
  linear_combination hp_comb + hq_comb

private theorem iter_mulLinStep_eval {R : Type*} [CommRing R] (p q : R) :
    ∀ (k m : ℕ) (f : ℕ → R), (∀ i : ℕ, m < i → f i = 0) → ∀ X Y : R,
      (∀ i : ℕ, m + k < i → ((mulLinStep p q)^[k] f) i = 0) ∧
      evalHomogN (m + k) ((mulLinStep p q)^[k] f) X Y =
        (p * X + q * Y) ^ k * evalHomogN m f X Y
  | 0, m, f, hf, X, Y => by
    simp only [Function.iterate_zero, id_eq, Nat.add_zero, pow_zero]
    exact ⟨hf, by ring⟩
  | k + 1, m, f, hf, X, Y => by
    obtain ⟨hsupp, hev⟩ := iter_mulLinStep_eval p q k m f hf X Y
    rw [Function.iterate_succ_apply', show m + (k + 1) = (m + k) + 1 by omega]
    refine ⟨mulLinStep_support p q (m + k) _ hsupp, ?_⟩
    rw [evalHomogN_mulLinStep p q (m + k) _ hsupp X Y, hev, pow_succ']
    ring

/-- Coefficient sequence of `(a X + b Y)^{10 - j} (c X + d Y)^j`. -/
def sym10Col {R : Type*} [CommRing R] (a b c d : R) (j : ℕ) : ℕ → R :=
  (mulLinStep c d)^[j] ((mulLinStep a b)^[10 - j] (fun i ↦ if i = 0 then 1 else 0))

/-- Explicit `11 × 11` matrix `Sym¹⁰(M)` of `M = [a, b; c, d]` acting on `V₁₀ = (Fin 11 → R)`. -/
def sym10Mat {R : Type*} [CommRing R] (a b c d : R) : Matrix (Fin 11) (Fin 11) R :=
  Matrix.of fun i j ↦ sym10Col a b c d j.val i.val

/-- Homogeneous degree-`10` evaluation on `Fin 11 → R`. -/
def evalHomog10R {R : Type*} [CommRing R] (v : Fin 11 → R) (X Y : R) : R :=
  ∑ i : Fin 11, v i * X ^ (10 - i.val) * Y ^ i.val

theorem sym10_evalHomog10 {R : Type*} [CommRing R] (a b c d : R) (v : Fin 11 → R) (X Y : R) :
    evalHomog10R ((sym10Mat a b c d).mulVec v) X Y =
      evalHomog10R v (a * X + b * Y) (c * X + d * Y) := by
  have hcol : ∀ j : Fin 11,
      (∑ i : Fin 11, sym10Col a b c d j.val i.val * X ^ (10 - i.val) * Y ^ i.val) =
        (a * X + b * Y) ^ (10 - j.val) * (c * X + d * Y) ^ j.val := by
    intro j
    have hj : j.val ≤ 10 := Nat.lt_succ_iff.mp j.isLt
    have hf0 : ∀ i : ℕ, 0 < i → (if i = 0 then (1 : R) else 0) = 0 := by
      intro i hi; simp [Nat.ne_of_gt hi]
    obtain ⟨hsupp1, hev1⟩ := iter_mulLinStep_eval a b (10 - j.val) 0 _ hf0 X Y
    obtain ⟨_, hev2⟩ := iter_mulLinStep_eval c d j.val (0 + (10 - j.val)) _ hsupp1 X Y
    have hsum_eq : (∑ i : Fin 11, sym10Col a b c d j.val i.val * X ^ (10 - i.val) * Y ^ i.val) =
        evalHomogN (0 + (10 - j.val) + j.val) (sym10Col a b c d j.val) X Y := by
      have h10 : 0 + (10 - j.val) + j.val = 10 := by omega
      rw [h10]; unfold evalHomogN sym10Col
      rw [← Fin.sum_univ_eq_sum_range (fun i ↦
        ((mulLinStep c d)^[j.val] ((mulLinStep a b)^[10 - j.val]
          (fun k ↦ if k = 0 then (1 : R) else 0))) i * X ^ (10 - i) * Y ^ i) 11]
    have hev0 : evalHomogN 0 (fun i : ℕ ↦ if i = 0 then (1 : R) else 0) X Y = 1 := by simp [evalHomogN]
    rw [hsum_eq]; unfold sym10Col; rw [hev2, hev1, hev0]; ring
  unfold evalHomog10R sym10Mat
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hpull : (∑ x : Fin 11, sym10Col a b c d j.val x.val * v j * X ^ (10 - x.val) * Y ^ x.val) =
      v j * ∑ x : Fin 11, sym10Col a b c d j.val x.val * X ^ (10 - x.val) * Y ^ x.val := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hpull, hcol j]; ring

/-- **PA3 (Symmetric-10 trace identity).** For every commutative ring `R` and `a, b, c, d : R`,
`Matrix.trace (sym10Mat a b c d) = heckeSeq (a + d) (a * d - b * c) 10`. -/
theorem sym10_trace_eq_heckeSeq {R : Type*} [CommRing R] (a b c d : R) :
    Matrix.trace (sym10Mat a b c d) = heckeSeq (a + d) (a * d - b * c) 10 := by
  unfold Matrix.trace Matrix.diag sym10Mat
  simp only [Fin.sum_univ_succ, Matrix.of_apply, Fin.val_zero, Fin.val_succ]
  dsimp [sym10Col, mulLinStep, heckeSeq]
  ring

private theorem evalHomog10R_expand {R : Type*} [CommRing R] (v : Fin 11 → R) (X Y : R) :
    evalHomog10R v X Y =
      v 0 * X ^ 10 + v 1 * X ^ 9 * Y + v 2 * X ^ 8 * Y ^ 2 + v 3 * X ^ 7 * Y ^ 3 +
      v 4 * X ^ 6 * Y ^ 4 + v 5 * X ^ 5 * Y ^ 5 + v 6 * X ^ 4 * Y ^ 6 + v 7 * X ^ 3 * Y ^ 7 +
      v 8 * X ^ 2 * Y ^ 8 + v 9 * X * Y ^ 9 + v 10 * Y ^ 10 := by
  unfold evalHomog10R; simp [Fin.sum_univ_succ]; ring

theorem evalHomog10Q_injective {v w : Fin 11 → ℚ}
    (h : ∀ X Y : ℚ, evalHomog10R v X Y = evalHomog10R w X Y) : v = w := by
  have p0 := h 1 0; have p1 := h 0 1; have p2 := h 1 1; have p3 := h 1 (-1)
  have p4 := h 1 2; have p5 := h 1 (-2); have p6 := h 1 3; have p7 := h 1 (-3)
  have p8 := h 1 4; have p9 := h 1 (-4); have p10 := h 1 5
  simp only [evalHomog10R_expand] at p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10
  norm_num at p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10
  have huniv : ∀ j : Fin 11,
      j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 := by
    decide
  ext j
  rcases huniv j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> linarith

/-- Matrix of `M : Mat2Z` acting on `V₁₀ = Fin 11 → ℚ`. -/
def matOfZ (M : Mat2Z) : Matrix (Fin 11) (Fin 11) ℚ :=
  sym10Mat (M.a : ℚ) (M.b : ℚ) (M.c : ℚ) (M.d : ℚ)

theorem matOfZ_neg (M : Mat2Z) : matOfZ M.neg = matOfZ M := by
  apply Matrix.ext_of_mulVec_single; intro k
  apply evalHomog10Q_injective; intro X Y
  unfold matOfZ Mat2Z.neg; dsimp
  rw [sym10_evalHomog10, sym10_evalHomog10]
  simp only [evalHomog10R_expand]; ring

theorem matOfZ_norm (M : Mat2Z) : matOfZ M.norm = matOfZ M := by
  unfold Mat2Z.norm; split_ifs
  · rfl
  · exact matOfZ_neg M

theorem matOfZ_mul (M₁ M₂ : Mat2Z) : matOfZ (M₁.mul M₂) = matOfZ M₂ * matOfZ M₁ := by
  apply Matrix.ext_of_mulVec_single; intro k
  apply evalHomog10Q_injective; intro X Y
  rw [← Matrix.mulVec_mulVec]
  unfold matOfZ Mat2Z.mul; dsimp
  push_cast
  rw [sym10_evalHomog10, sym10_evalHomog10, sym10_evalHomog10]
  congr 1 <;> ring

@[simp]
theorem matOfZ_matI : matOfZ matI = 1 := by
  apply Matrix.ext_of_mulVec_single; intro k
  apply evalHomog10Q_injective; intro X Y
  unfold matOfZ matI; dsimp
  rw [sym10_evalHomog10, Matrix.one_mulVec]
  simp

/-- Representation `Rp → Matrix (Fin 11) (Fin 11) ℚ` on `V₁₀` (contravariant: right slash action). -/
noncomputable def matRp (ξ : Rp) : Matrix (Fin 11) (Fin 11) ℚ :=
  ξ.sum fun M c ↦ c • matOfZ M.1

theorem matRp_add (ξ η : Rp) : matRp (ξ + η) = matRp ξ + matRp η := by
  unfold matRp
  exact Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by rw [add_smul])

theorem matRp_neg (ξ : Rp) : matRp (-ξ) = -matRp ξ := by
  unfold matRp
  rw [Finsupp.sum_neg_index (fun _ ↦ by simp)]
  unfold Finsupp.sum
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun M _ ↦ by simp

theorem matRp_sub (ξ η : Rp) : matRp (ξ - η) = matRp ξ - matRp η := by
  rw [sub_eq_add_neg, matRp_add, matRp_neg, sub_eq_add_neg]

theorem matRp_lAct_mul (e : CanonMat ≃ CanonMat) (G : Mat2Z)
    (he : ∀ M : CanonMat, (e M).1 = (G.mul M.1).norm) (ξ : Rp) :
    matRp (actEquiv e ξ) = matRp ξ * matOfZ G := by
  unfold matRp actEquiv
  change (Finsupp.mapDomain e ξ).sum (fun M c ↦ c • matOfZ M.1) = _
  rw [Finsupp.sum_mapDomain_index (fun _ ↦ by simp) (fun _ _ _ ↦ by rw [add_smul])]
  unfold Finsupp.sum
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  dsimp only
  rw [he M, matOfZ_norm, matOfZ_mul, smul_mul_assoc]

theorem matRp_rAct_mul (e : CanonMat ≃ CanonMat) (G : Mat2Z)
    (he : ∀ M : CanonMat, (e M).1 = (M.1.mul G).norm) (ξ : Rp) :
    matRp (actEquiv e ξ) = matOfZ G * matRp ξ := by
  unfold matRp actEquiv
  change (Finsupp.mapDomain e ξ).sum (fun M c ↦ c • matOfZ M.1) = _
  rw [Finsupp.sum_mapDomain_index (fun _ ↦ by simp) (fun _ _ _ ↦ by rw [add_smul])]
  unfold Finsupp.sum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  dsimp only
  rw [he M, matOfZ_norm, matOfZ_mul, mul_smul_comm]

theorem matRp_lS (ξ : Rp) : matRp (lS ξ) = matRp ξ * matOfZ matS :=
  matRp_lAct_mul equivLeftS matS (fun _ ↦ rfl) ξ
theorem matRp_rS (ξ : Rp) : matRp (rS ξ) = matOfZ matS * matRp ξ :=
  matRp_rAct_mul equivRightS matS (fun _ ↦ rfl) ξ
theorem matRp_lU (ξ : Rp) : matRp (lU ξ) = matRp ξ * matOfZ matU :=
  matRp_lAct_mul equivLeftU matU (fun _ ↦ rfl) ξ
theorem matRp_lU2 (ξ : Rp) : matRp (lU2 ξ) = matRp ξ * matOfZ matU2 :=
  matRp_lAct_mul equivLeftU2 matU2 (fun _ ↦ rfl) ξ
theorem matRp_rU (ξ : Rp) : matRp (rU ξ) = matOfZ matU * matRp ξ :=
  matRp_rAct_mul equivRightU matU (fun _ ↦ rfl) ξ
theorem matRp_rU2 (ξ : Rp) : matRp (rU2 ξ) = matOfZ matU2 * matRp ξ :=
  matRp_rAct_mul equivRightU2 matU2 (fun _ ↦ rfl) ξ
theorem matRp_lT (ξ : Rp) : matRp (lT ξ) = matRp ξ * matOfZ matT :=
  matRp_lAct_mul equivLeftT matT (fun _ ↦ rfl) ξ

theorem matOfZ_S_sq_and_U_cube :
    matOfZ matS * matOfZ matS = 1 ∧
    matOfZ matU2 = matOfZ matU * matOfZ matU ∧
    matOfZ matU * matOfZ matU * matOfZ matU = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← matOfZ_mul]
    have h : matS.mul matS = matI.neg := by decide
    rw [h, matOfZ_neg, matOfZ_matI]
  · rw [← matOfZ_mul]
    have h : matU.mul matU = matU2 := by decide
    rw [h]
  · rw [← matOfZ_mul, ← matOfZ_mul]
    have h : matU.mul (matU.mul matU) = matI.neg := by decide
    rw [h, matOfZ_neg, matOfZ_matI]

/-- Period basis vectors `colW0, colW1, colW2 ∈ W₁₀` (`3` columns) and complements in `Ker(1 + S)` (`3` columns)
and `Ker(1 + U + U²)` (`5` columns). -/
def colW0 : Fin 11 → ℚ := ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1]
def colW1 : Fin 11 → ℚ := ![0, 0, 1, 0, -3, 0, 3, 0, -1, 0, 0]
def colW2 : Fin 11 → ℚ := ![0, 4, 0, -25, 0, 42, 0, -25, 0, 4, 0]

def colKS0 : Fin 11 → ℚ := ![0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0]
def colKS1 : Fin 11 → ℚ := ![0, 0, 1, 0, 0, 0, 0, 0, -1, 0, 0]
def colKS2 : Fin 11 → ℚ := ![0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0]

def colKU0 : Fin 11 → ℚ := ![-1, 5, -10, 10, -5, 2, 0, 0, 0, 0, 0]
def colKU1 : Fin 11 → ℚ := ![-1, 4, -6, 4, -1, 0, 1, 0, 0, 0, 0]
def colKU2 : Fin 11 → ℚ := ![-1, 3, -3, 1, 0, 0, 0, 1, 0, 0, 0]
def colKU3 : Fin 11 → ℚ := ![-1, 2, -1, 0, 0, 0, 0, 0, 1, 0, 0]
def colKU4 : Fin 11 → ℚ := ![-1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0]

/-- Explicit `11 × 11` basis matrix `basisMat10` (`det = 15120 ≠ 0`) decomposing
`V₁₀ = W₁₀ (0..2) ⊕ KS (3..5) ⊕ KU (6..10)`, where `W₁₀ ⊕ KS = Ker(1 + S)` (`dim 6`) and
`W₁₀ ⊕ KU = Ker(1 + U + U²)` (`dim 8`). -/
def basisMat10 : Matrix (Fin 11) (Fin 11) ℚ :=
  Matrix.of fun i j ↦
    match j.val with
    | 0 => colW0 i
    | 1 => colW1 i
    | 2 => colW2 i
    | 3 => colKS0 i
    | 4 => colKS1 i
    | 5 => colKS2 i
    | 6 => colKU0 i
    | 7 => colKU1 i
    | 8 => colKU2 i
    | 9 => colKU3 i
    | _ => colKU4 i

theorem basisMat10_injective : Function.Injective (Matrix.toLin' basisMat10) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro c hc
  rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hc
  have e0 := congrFun hc 0; have e1 := congrFun hc 1; have e2 := congrFun hc 2
  have e3 := congrFun hc 3; have e4 := congrFun hc 4; have e5 := congrFun hc 5
  have e6 := congrFun hc 6; have e7 := congrFun hc 7; have e8 := congrFun hc 8
  have e9 := congrFun hc 9; have e10 := congrFun hc 10
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, basisMat10, Matrix.of_apply,
    colW0, colW1, colW2, colKS0, colKS1, colKS2, colKU0, colKU1, colKU2, colKU3, colKU4,
    Pi.zero_apply] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
  dsimp at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
  norm_num at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
  have huniv : ∀ j : Fin 11,
      j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 := by
    decide
  ext j; simp only [Pi.zero_apply]
  rcases huniv j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> linarith

theorem basisMat10_isUnit_det : IsUnit basisMat10.det := by
  rw [isUnit_iff_ne_zero]
  intro hdet0
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  exact hv_ne (basisMat10_injective (by rw [Matrix.toLin'_apply, hv0, map_zero]))

private theorem basisMat10_kernels :
    (∀ j : Fin 11, j.val ≤ 5 → (1 + matOfZ matS).mulVec (fun i ↦ basisMat10 i j) = 0) ∧
    (∀ j : Fin 11, (j.val ≤ 2 ∨ 6 ≤ j.val) →
      (1 + matOfZ matU + matOfZ matU2).mulVec (fun i ↦ basisMat10 i j) = 0) ∧
    (∀ c : Fin 11 → ℚ, (1 + matOfZ matS).mulVec (basisMat10.mulVec c) = 0 →
      c 6 = 0 ∧ c 7 = 0 ∧ c 8 = 0 ∧ c 9 = 0 ∧ c 10 = 0) ∧
    (∀ c : Fin 11 → ℚ, (1 + matOfZ matU + matOfZ matU2).mulVec (basisMat10.mulVec c) = 0 →
      c 3 = 0 ∧ c 4 = 0 ∧ c 5 = 0) := by
  have hS_cols : ∀ j : Fin 11, j.val ≤ 5 → ∀ i : Fin 11, ((1 + matOfZ matS) * basisMat10) i j = 0 := by
    decide +kernel
  have hU_cols : ∀ j : Fin 11, (j.val ≤ 2 ∨ 6 ≤ j.val) →
      ∀ i : Fin 11, ((1 + matOfZ matU + matOfZ matU2) * basisMat10) i j = 0 := by
    decide +kernel
  have hr6 : ((1 + matOfZ matS) * basisMat10) 6 = ![0, 0, 0, 0, 0, 0, -5, 0, 0, 0, 0] := by decide +kernel
  have hr7 : ((1 + matOfZ matS) * basisMat10) 7 = ![0, 0, 0, 0, 0, 0, -10, -4, 0, 0, 0] := by decide +kernel
  have hr8 : ((1 + matOfZ matS) * basisMat10) 8 = ![0, 0, 0, 0, 0, 0, -10, -6, -3, 0, 0] := by decide +kernel
  have hr9 : ((1 + matOfZ matS) * basisMat10) 9 = ![0, 0, 0, 0, 0, 0, -5, -4, -3, -2, 0] := by decide +kernel
  have hr10 : ((1 + matOfZ matS) * basisMat10) 10 = ![0, 0, 0, 0, 0, 0, -1, -1, -1, -1, -1] := by decide +kernel
  have hu0 : ((1 + matOfZ matU + matOfZ matU2) * basisMat10) 0 = ![0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0] := by decide +kernel
  have hu1 : ((1 + matOfZ matU + matOfZ matU2) * basisMat10) 1 = ![0, 0, 0, -10, -6, -10, 0, 0, 0, 0, 0] := by decide +kernel
  have hu2 : ((1 + matOfZ matU + matOfZ matU2) * basisMat10) 2 = ![0, 0, 0, 45, 27, 24, 0, 0, 0, 0, 0] := by decide +kernel
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j hj; ext i
    rw [Pi.zero_apply, ← hS_cols j hj i]
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  · intro j hj; ext i
    rw [Pi.zero_apply, ← hU_cols j hj i]
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  · intro c hc
    rw [Matrix.mulVec_mulVec] at hc
    have s6 := congrFun hc 6; have s7 := congrFun hc 7; have s8 := congrFun hc 8
    have s9 := congrFun hc 9; have s10 := congrFun hc 10
    simp only [Matrix.mulVec, Pi.zero_apply] at s6 s7 s8 s9 s10
    rw [hr6] at s6; rw [hr7] at s7; rw [hr8] at s8; rw [hr9] at s9; rw [hr10] at s10
    simp only [dotProduct, Fin.sum_univ_succ] at s6 s7 s8 s9 s10
    dsimp at s6 s7 s8 s9 s10
    norm_num at s6 s7 s8 s9 s10
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · intro c hc
    rw [Matrix.mulVec_mulVec] at hc
    have q0 := congrFun hc 0; have q1 := congrFun hc 1; have q2 := congrFun hc 2
    simp only [Matrix.mulVec, Pi.zero_apply] at q0 q1 q2
    rw [hu0] at q0; rw [hu1] at q1; rw [hu2] at q2
    simp only [dotProduct, Fin.sum_univ_succ] at q0 q1 q2
    dsimp at q0 q1 q2
    norm_num at q0 q1 q2
    exact ⟨by linarith, by linarith, by linarith⟩

/-- **PA2 (Popa–Zagier Proposition 3 on `V₁₀`).**
At every `n ≥ 1`, `T := matRp (pzTtilde n)` preserves `W₁₀ = Span(colW0, colW1, colW2)` with an explicit
`3 × 3` matrix `C₀..₂,₀..₂` (`T * basisMat10 = basisMat10 * C`), and `Matrix.trace T = C 0 0 + C 1 1 + C 2 2`. -/
theorem pz_prop3_trace_W10_eq_V10 {n : ℕ} (hn : 0 < n) :
    let T := matRp (pzTtilde n)
    let C := basisMat10⁻¹ * T * basisMat10
    (T.mulVec colW0 = C 0 0 • colW0 + C 1 0 • colW1 + C 2 0 • colW2) ∧
    (T.mulVec colW1 = C 0 1 • colW0 + C 1 1 • colW1 + C 2 1 • colW2) ∧
    (T.mulVec colW2 = C 0 2 • colW0 + C 1 2 • colW1 + C 2 2 • colW2) ∧
    Matrix.trace T = C 0 0 + C 1 1 + C 2 2 := by
  intro T C
  have hu := basisMat10_isUnit_det
  have hconj : T * basisMat10 = basisMat10 * C := by
    dsimp [C]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.one_mul]
  obtain ⟨⟨ηS, hS⟩, ⟨ηU, hU⟩⟩ := pz_thm4a_propB hn
  have hST : (1 + matOfZ matS) * T = matRp ηS * (1 + matOfZ matU + matOfZ matU2) := by
    have hm := congrArg matRp hS
    rw [matRp_add, matRp_rS, matRp_add, matRp_add, matRp_lU, matRp_lU2] at hm
    dsimp [T]; rw [Matrix.add_mul, Matrix.one_mul, hm, Matrix.mul_add, Matrix.mul_add, Matrix.mul_one]
  have hUT : (1 + matOfZ matU + matOfZ matU2) * T = matRp ηU * (1 + matOfZ matS) := by
    have hm := congrArg matRp hU
    rw [matRp_add, matRp_add, matRp_rU, matRp_rU2, matRp_add, matRp_lS] at hm
    dsimp [T]; rw [Matrix.add_mul, Matrix.add_mul, Matrix.one_mul, hm, Matrix.mul_add, Matrix.mul_one]
  obtain ⟨hkerS_in, hkerU_in, hkerS_out, hkerU_out⟩ := basisMat10_kernels
  have hcol_eq : ∀ j : Fin 11, T.mulVec (fun i ↦ basisMat10 i j) = basisMat10.mulVec (fun i ↦ C i j) := by
    intro j; ext i
    have hij := congrFun (congrFun hconj i) j
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using hij
  have hmap_S_to_U : ∀ j : Fin 11, j.val ≤ 5 → C 3 j = 0 ∧ C 4 j = 0 ∧ C 5 j = 0 := by
    intro j hj
    apply hkerU_out (fun i ↦ C i j)
    rw [← hcol_eq j, Matrix.mulVec_mulVec, hUT, ← Matrix.mulVec_mulVec, hkerS_in j hj, Matrix.mulVec_zero]
  have hmap_U_to_S : ∀ j : Fin 11, (j.val ≤ 2 ∨ 6 ≤ j.val) →
      C 6 j = 0 ∧ C 7 j = 0 ∧ C 8 j = 0 ∧ C 9 j = 0 ∧ C 10 j = 0 := by
    intro j hj
    apply hkerS_out (fun i ↦ C i j)
    rw [← hcol_eq j, Matrix.mulVec_mulVec, hST, ← Matrix.mulVec_mulVec, hkerU_in j hj, Matrix.mulVec_zero]
  have hw_col : ∀ j : Fin 11, j.val ≤ 2 →
      basisMat10.mulVec (fun i ↦ C i j) = C 0 j • colW0 + C 1 j • colW1 + C 2 j • colW2 := by
    intro j hj
    obtain ⟨h3, h4, h5⟩ := hmap_S_to_U j (by omega)
    obtain ⟨h6, h7, h8, h9, h10⟩ := hmap_U_to_S j (Or.inl hj)
    ext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ,
      basisMat10, Matrix.of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    dsimp
    rw [h3, h4, h5, h6, h7, h8, h9, h10]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h0 := hcol_eq 0
    have hb0 : (fun i ↦ basisMat10 i 0) = colW0 := rfl
    rw [hb0, hw_col 0 (by decide)] at h0; exact h0
  · have h1 := hcol_eq 1
    have hb1 : (fun i ↦ basisMat10 i 1) = colW1 := rfl
    rw [hb1, hw_col 1 (by decide)] at h1; exact h1
  · have h2 := hcol_eq 2
    have hb2 : (fun i ↦ basisMat10 i 2) = colW2 := rfl
    rw [hb2, hw_col 2 (by decide)] at h2; exact h2
  · have htr : Matrix.trace T = Matrix.trace C := by
      dsimp [C]
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.one_mul]
    rw [htr]
    unfold Matrix.trace Matrix.diag
    simp only [Fin.sum_univ_succ]
    have h3 := (hmap_S_to_U 3 (by decide)).1
    have h4 := (hmap_S_to_U 4 (by decide)).2.1
    have h5 := (hmap_S_to_U 5 (by decide)).2.2
    have h6 := (hmap_U_to_S 6 (Or.inr (by decide))).1
    have h7 := (hmap_U_to_S 7 (Or.inr (by decide))).2.1
    have h8 := (hmap_U_to_S 8 (Or.inr (by decide))).2.2.1
    have h9 := (hmap_U_to_S 9 (Or.inr (by decide))).2.2.2.1
    have h10 := (hmap_U_to_S 10 (Or.inr (by decide))).2.2.2.2
    change C 0 0 + (C 1 1 + (C 2 2 + (C 3 3 + (C 4 4 + (C 5 5 + (C 6 6 + (C 7 7 + (C 8 8 + (C 9 9 + (C 10 10 + 0)))))))))) =
      C 0 0 + C 1 1 + C 2 2
    rw [h3, h4, h5, h6, h7, h8, h9, h10]; ring

/-- **PA3 (Symmetric-10 trace of `pzTtilde p` at every prime `p`).**
At every prime `p`, `Matrix.trace (matRp (pzTtilde p)) = p¹¹ - 1 - ∑_{t² < 4p} heckeSeq t p 10 · hurwitzH(4p - t²)`. -/
theorem pz_trace_V10_prime {p : ℕ} (hp : p.Prime) :
    Matrix.trace (matRp (pzTtilde p)) =
      (p : ℚ) ^ 11 - 1 -
        ∑ t ∈ (Finset.Icc (-(2 * (p : ℤ))) (2 * (p : ℤ))).filter (fun t : ℤ ↦ t ^ 2 < 4 * (p : ℤ)),
          heckeSeq (t : ℚ) (p : ℚ) 10 * hurwitzH (Int.toNat (4 * (p : ℤ) - t ^ 2)) := by
  have h12 := congrArg (fun ξ ↦ Matrix.trace (matRp ξ)) (pz_lemma5_eq12_eq13 hp.pos)
  simp only [matRp_add, matRp_sub, matRp_neg, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_neg] at h12
  obtain ⟨hS2, hU2_eq, hU3⟩ := matOfZ_S_sq_and_U_cube
  have hcommX : Matrix.trace (matRp (lS (rS (pzX p)))) = Matrix.trace (matRp (pzX p)) := by
    rw [matRp_lS, matRp_rS, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hS2, Matrix.one_mul]
  have hcommY : Matrix.trace (matRp (lU2 (rU (pzY p)))) = Matrix.trace (matRp (pzY p)) := by
    rw [matRp_lU2, matRp_rU, hU2_eq, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU3, Matrix.one_mul]
  have hcommZ : Matrix.trace (matRp (lU2 (rU (pzZ p)))) = Matrix.trace (matRp (pzZ p)) := by
    rw [matRp_lU2, matRp_rU, hU2_eq, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU3, Matrix.one_mul]
  rw [hcommX, sub_self, hcommY, sub_self, hcommZ, sub_self, add_zero, add_zero, add_zero] at h12
  -- Trace of `pzH p`
  obtain ⟨hH_tr, hH_sum⟩ := pzH_trace_and_sum_prime hp
  have htrH : Matrix.trace (matRp (pzH p)) = (p : ℚ) ^ 11 - 1 := by
    unfold matRp Finsupp.sum
    rw [Matrix.trace_sum]
    have hcongr : ∀ M ∈ (pzH p).support, Matrix.trace (pzH p M • matOfZ M.1) =
        pzH p M * heckeSeq ((p : ℚ) + 1) (p : ℚ) 10 := by
      intro M hM
      have hnz : pzH p M ≠ 0 := Finsupp.mem_support_iff.mp hM
      rw [pzH_apply hp.pos] at hnz
      have hdet : M.1.det = (p : ℤ) := by by_contra hnd; rw [ifNeg hnd] at hnz; exact hnz rfl
      have htrM := hH_tr M hM
      rw [Matrix.trace_smul, smul_eq_mul]; congr 1
      unfold matOfZ; rw [sym10_trace_eq_heckeSeq]
      have htrQ : (M.1.a : ℚ) + (M.1.d : ℚ) = (p : ℚ) + 1 := by
        unfold Mat2Z.tr at htrM; exact_mod_cast htrM
      have hdetQ : (M.1.a : ℚ) * (M.1.d : ℚ) - (M.1.b : ℚ) * (M.1.c : ℚ) = (p : ℚ) := by
        unfold Mat2Z.det at hdet; exact_mod_cast hdet
      rw [htrQ, hdetQ]
    rw [Finset.sum_congr rfl hcongr, ← Finset.sum_mul]
    change totalSum (pzH p) * heckeSeq ((p : ℚ) + 1) (p : ℚ) 10 = _
    rw [hH_sum]
    have hw := heckeSeq_weyl (p : ℚ) (1 : ℚ) 10
    simpa using hw
  -- Trace of `pzE p`
  obtain ⟨hE_bd, hE_slice⟩ := pzE_trace_sum hp.pos
  let Tset := (Finset.Icc (-(2 * (p : ℤ))) (2 * (p : ℤ))).filter (fun t : ℤ ↦ t ^ 2 < 4 * (p : ℤ))
  have htrE : Matrix.trace (matRp (pzE p)) =
      ∑ t ∈ Tset, heckeSeq (t : ℚ) (p : ℚ) 10 * hurwitzH (Int.toNat (4 * (p : ℤ) - t ^ 2)) := by
    unfold matRp Finsupp.sum
    rw [Matrix.trace_sum]
    have hdetE : ∀ M ∈ (pzE p).support, M.1.det = (p : ℤ) := by
      intro M hM
      have hnz : pzE p M ≠ 0 := Finsupp.mem_support_iff.mp hM
      rw [pzE_apply hp.pos] at hnz
      by_contra hnd; rw [ifNeg hnd] at hnz; exact hnz rfl
    have hmaps : ∀ M ∈ (pzE p).support, M.1.tr ∈ Tset := by
      intro M hM
      have hlt := hE_bd M hM
      have habs : |M.1.tr| ≤ 2 * (p : ℤ) := by rw [abs_le]; constructor <;> nlinarith
      rw [abs_le] at habs
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr habs, hlt⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have hslice := hE_slice t (Finset.mem_filter.mp ht).2
    rw [← hslice]
    unfold sliceSum Finsupp.sum
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun M hM ↦ ?_
    dsimp only
    by_cases htrM : M.1.tr = t
    · rw [ifPos htrM, ifPos htrM, Matrix.trace_smul, smul_eq_mul]
      unfold matOfZ; rw [sym10_trace_eq_heckeSeq]
      have htrQ : (M.1.a : ℚ) + (M.1.d : ℚ) = (t : ℚ) := by unfold Mat2Z.tr at htrM; exact_mod_cast htrM
      have hdetQ : (M.1.a : ℚ) * (M.1.d : ℚ) - (M.1.b : ℚ) * (M.1.c : ℚ) = (p : ℚ) := by
        have hd := hdetE M hM; unfold Mat2Z.det at hd; exact_mod_cast hd
      rw [htrQ, hdetQ, mul_comm]
    · rw [ifNeg htrM, ifNeg htrM, mul_zero]
  rw [← h12, htrH, htrE]
  ring

end Aperanton.PopaZagierAlgebra

#print axioms Aperanton.PopaZagierAlgebra.exists_sub_lT_of_orbitSum_zero
#print axioms Aperanton.PopaZagierAlgebra.pz_propA_of_prime
#print axioms Aperanton.PopaZagierAlgebra.sym10_trace_eq_heckeSeq
#print axioms Aperanton.PopaZagierAlgebra.basisMat10_isUnit_det
#print axioms Aperanton.PopaZagierAlgebra.pz_prop3_trace_W10_eq_V10
#print axioms Aperanton.PopaZagierAlgebra.pz_trace_V10_prime
