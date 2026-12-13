/-
  Aperanton/WeingartenHaarBridge4D.lean -- Rational Weingarten Certificate to Compact-Haar
  Unitary Monomial Integral Bridge (Blueprint Module 1A, self-contained Aperanton salvage of
  TriedSolution3_WeingartenHaarBridge).

  Serves: `DOCS/III-COMPACT-SIMPLE-GAUGE-DATA-4D-PREREGISTRATION.md` (§3, Module A, WG1–WG5).
  Law-38 Deduplication:
    Imports and welds directly to `Aperanton.CompactHaarPeterWeyl` (`probHaar`, `ContUnitaryRep`,
    `schur_self_matrix_coeff`) and `Aperanton.CompactLieWeingarten` (`weingartenGramS2`,
    `weingartenInvS2`, `weingartenGramS2_mul_inv`), with zero duplication of existing theorems and
    zero external package dependency outside `LEAN/aperanton`.
  Law-51 Scope Boundary:
    Classical Weingarten / Collins–Śniady rational Gram inversion, permutation tensor-trace cycle
    counting, and Haar unitary monomial contraction carry `W = 0`.
-/
import Aperanton.CompactHaarPeterWeyl
import Aperanton.CompactLieWeingarten

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.style.haveILetI false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.hashCommand false
set_option autoImplicit false

namespace Aperanton.WeingartenHaarBridge4D

open scoped Matrix ComplexConjugate BigOperators
open Aperanton Aperanton.CompactLieWeingarten

/-! ## Section 1. Self-Contained Kernel-Evaluable List-Matrix & `WgCert4D` Core (`WG1`) -/

/-- Matrix represented as a list of rows for kernel reduction (`decide +kernel`); missing rows
    are empty and missing entries read as `0`. -/
abbrev WgLMat (R : Type*) := List (List R)

section ListMatCore

variable {R : Type*} [CommRing R]

/-- Ragged vector addition padding the shorter tail with zeros. -/
def wgAddV : List R → List R → List R
  | [], v => v
  | a :: as, [] => a :: as
  | a :: as, b :: bs => (a + b) :: wgAddV as bs

/-- Linear combination of rows `rs` weighted by coefficients `cs`. -/
def wgLincomb : List R → WgLMat R → List R
  | [], _ => []
  | _ :: _, [] => []
  | c :: cs, r :: rs => wgAddV (r.map fun x ↦ c * x) (wgLincomb cs rs)

/-- List-matrix multiplication `A * B`. -/
def wgMulL (A B : WgLMat R) : WgLMat R :=
  A.map fun row ↦ wgLincomb row B

/-- Entry `(i, j)` of a list matrix, defaulting to `0` out of range. -/
def wgEntry (M : WgLMat R) (i j : ℕ) : R :=
  (M.getD i []).getD j 0

/-- Conversion of a list matrix to Mathlib's `Matrix (Fin m) (Fin n) R`. -/
def wgToMatrix (M : WgLMat R) (m n : ℕ) : Matrix (Fin m) (Fin n) R :=
  Matrix.of fun i j ↦ wgEntry M i j

theorem wgToMatrix_apply (M : WgLMat R) (m n : ℕ) (i : Fin m) (j : Fin n) :
    wgToMatrix M m n i j = wgEntry M i j := rfl

private theorem getD_wgAddV (u v : List R) (j : ℕ) :
    (wgAddV u v).getD j 0 = u.getD j 0 + v.getD j 0 := by
  induction u generalizing v j with
  | nil => simp [wgAddV]
  | cons a as ih =>
    cases v with
    | nil => simp [wgAddV]
    | cons b bs =>
      cases j with
      | zero => simp [wgAddV]
      | succ j => simpa [wgAddV] using ih bs j

private theorem getD_map_mul_wg (c : R) (r : List R) (j : ℕ) :
    (r.map fun x ↦ c * x).getD j 0 = c * r.getD j 0 := by
  induction r generalizing j with
  | nil => simp
  | cons a as ih =>
    cases j with
    | zero => simp
    | succ j => simpa using ih j

private theorem getD_wgLincomb (cs : List R) (rs : WgLMat R) (j n : ℕ) (h : rs.length ≤ n) :
    (wgLincomb cs rs).getD j 0 =
      ∑ k ∈ Finset.range n, cs.getD k 0 * (rs.getD k []).getD j 0 := by
  induction cs generalizing rs n with
  | nil => simp [wgLincomb]
  | cons c cs ih =>
    cases rs with
    | nil => simp [wgLincomb]
    | cons r rs =>
      cases n with
      | zero => simp at h
      | succ n =>
        have hn : rs.length ≤ n := by simpa using h
        rw [Finset.sum_range_succ']
        simp only [wgLincomb, List.getD_cons_succ, List.getD_cons_zero]
        rw [getD_wgAddV, getD_map_mul_wg, ih rs n hn]
        ring

private theorem getD_wgMulL (A B : WgLMat R) (i : ℕ) :
    (wgMulL A B).getD i [] = wgLincomb (A.getD i []) B := by
  unfold wgMulL
  induction A generalizing i with
  | nil => simp [wgLincomb]
  | cons a as ih =>
    cases i with
    | zero => simp
    | succ i => simpa using ih i

private theorem wgEntry_wgMulL (A B : WgLMat R) (i j n : ℕ) (h : B.length ≤ n) :
    wgEntry (wgMulL A B) i j = ∑ k ∈ Finset.range n, wgEntry A i k * wgEntry B k j := by
  unfold wgEntry
  rw [getD_wgMulL, getD_wgLincomb _ _ _ _ h]

theorem wgToMatrix_mulL (A B : WgLMat R) (m n p : ℕ) (h : B.length ≤ n) :
    wgToMatrix (wgMulL A B) m p = wgToMatrix A m n * wgToMatrix B n p := by
  ext i j
  rw [Matrix.mul_apply, wgToMatrix_apply, wgEntry_wgMulL A B i j n h,
    ← Fin.sum_univ_eq_sum_range (fun k ↦ wgEntry A i k * wgEntry B k j) n]
  rfl

/-- Bounded universal quantifier over `0 .. n - 1` for kernel reduction. -/
def wgAllBelow : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n + 1, p => wgAllBelow n p && p n

private theorem wgAllBelow_spec {n : ℕ} {p : ℕ → Bool} (h : wgAllBelow n p = true) :
    ∀ i, i < n → p i = true := by
  induction n with
  | zero => intro i hi; exact absurd hi (Nat.not_lt_zero i)
  | succ n ih =>
    simp only [wgAllBelow, Bool.and_eq_true] at h
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
    · exact ih h.1 i hlt
    · rw [heq]; exact h.2

variable [DecidableEq R]

/-- Kernel-decidable check that `M` represents the `n × n` identity matrix. -/
def wgIsId (M : WgLMat R) (n : ℕ) : Bool :=
  wgAllBelow n fun i ↦ wgAllBelow n fun j ↦ decide (wgEntry M i j = if i = j then 1 else 0)

/-- Kernel-decidable check that `M` and `N` agree on the `m × n` block. -/
def wgIsEq (M N : WgLMat R) (m n : ℕ) : Bool :=
  wgAllBelow m fun i ↦ wgAllBelow n fun j ↦ decide (wgEntry M i j = wgEntry N i j)

theorem wgToMatrix_eq_one_of_isId (M : WgLMat R) (n : ℕ) (h : wgIsId M n = true) :
    wgToMatrix M n n = 1 := by
  ext i j
  have h1 := wgAllBelow_spec h i.val i.isLt
  have h2 := of_decide_eq_true (wgAllBelow_spec h1 j.val j.isLt)
  rw [wgToMatrix_apply, h2, Matrix.one_apply]
  simp [Fin.ext_iff]

theorem wgToMatrix_eq_of_isEq (M N : WgLMat R) (m n : ℕ) (h : wgIsEq M N m n = true) :
    wgToMatrix M m n = wgToMatrix N m n := by
  ext i j
  have h1 := wgAllBelow_spec h i.val i.isLt
  have h2 := of_decide_eq_true (wgAllBelow_spec h1 j.val j.isLt)
  rw [wgToMatrix_apply, wgToMatrix_apply, h2]

end ListMatCore

/-! ### Permutations of `0 .. n - 1`, Cycle Count, Gram Matrix, & `WgCert4D` -/

/-- Every insertion of `a` into a list `l`. -/
def wgInsertions (a : ℕ) : List ℕ → List (List ℕ)
  | [] => [[a]]
  | b :: l => (a :: b :: l) :: (wgInsertions a l).map (fun t ↦ b :: t)

/-- Enumeration of all permutations of `0 .. n - 1` as image lists. -/
def wgPerms : ℕ → List (List ℕ)
  | 0 => [[]]
  | n + 1 => (wgPerms n).flatMap (wgInsertions n)

/-- Image of `i` under a list-encoded permutation `σ`. -/
def wgImg (σ : List ℕ) (i : ℕ) : ℕ := σ.getD i i

/-- Composite permutation `σ ∘ τ` on image lists. -/
def wgCompP (σ τ : List ℕ) : List ℕ := τ.map (wgImg σ)

/-- Inverse of a list-encoded permutation of `0 .. n - 1`. -/
def wgInvP (n : ℕ) (σ : List ℕ) : List ℕ := (List.range n).map (fun j ↦ σ.idxOf j)

/-- Checks whether `i` is the minimum of its orbit under `π` within `fuel` steps from `j`. -/
def wgOrbitMin (π : List ℕ) (i : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | f + 1, j =>
    if wgImg π j = i then true
    else if wgImg π j < i then false
    else wgOrbitMin π i f (wgImg π j)

/-- Cycle count of a list-encoded permutation `π` of `0 .. n - 1` (fixed points counted). -/
def wgCycles (n : ℕ) (π : List ℕ) : ℕ :=
  ((List.range n).filter (fun i ↦ wgOrbitMin π i n i)).length

/-- Symmetric-group Weingarten Gram matrix `G_{σ,τ}(d) = d^{cycles(σ⁻¹ τ)}` over `ℚ`. -/
def wgGram (n : ℕ) (d : ℚ) : WgLMat ℚ :=
  (wgPerms n).map fun σ ↦ (wgPerms n).map fun τ ↦ d ^ wgCycles n (wgCompP (wgInvP n σ) τ)

/-- Rational Weingarten inverse certificate `(n, d, W)` checked directly against `wgGram n d`. -/
structure WgCert4D where
  n : ℕ
  d : ℚ
  W : WgLMat ℚ

namespace WgCert4D

/-- Order `n!` of `S_n` as enumerated by `wgPerms`. -/
def size (c : WgCert4D) : ℕ := (wgPerms c.n).length

/-- Kernel-decidable verification that `wgGram c.n c.d * c.W = I_{n!}`. -/
def check (c : WgCert4D) : Bool :=
  decide (c.W.length ≤ c.size) && wgIsId (wgMulL (wgGram c.n c.d) c.W) c.size

/-- Soundness of `WgCert4D.check`: right-inverse identity `G * W = 1`. -/
theorem sound (c : WgCert4D) (h : c.check = true) :
    wgToMatrix (wgGram c.n c.d) c.size c.size * wgToMatrix c.W c.size c.size = 1 := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [← wgToMatrix_mulL (wgGram c.n c.d) c.W c.size c.size c.size h.1]
  exact wgToMatrix_eq_one_of_isId _ _ h.2

end WgCert4D

noncomputable section

/-- Complex cast of a rational `WgLMat ℚ` entry `(i, j)`. -/
abbrev entryC (M : WgLMat ℚ) (i j : ℕ) : ℂ :=
  ((wgEntry M i j : ℚ) : ℂ)

/-- Over commutative ring `ℚ`, `c.check = true` (`G * W = 1`) implies `W * G = 1`. -/
theorem wgCert_left_inverse (c : WgCert4D) (h : c.check = true) :
    wgToMatrix c.W c.size c.size * wgToMatrix (wgGram c.n c.d) c.size c.size = 1 :=
  mul_eq_one_comm.mp (c.sound h)

/-- Exact entrywise Weingarten left-orthogonality `∑_τ W(σ, τ) G(τ, ρ) = δ_{σ, ρ}` over `ℚ`. -/
theorem wgCert_sum_mul_gram (c : WgCert4D) (h : c.check = true) (σ ρ : Fin c.size) :
    (∑ τ : Fin c.size, wgEntry c.W σ.1 τ.1 * wgEntry (wgGram c.n c.d) τ.1 ρ.1) =
      if σ = ρ then 1 else 0 := by
  have hmul := congrFun (congrFun (wgCert_left_inverse c h) σ) ρ
  simpa [Matrix.mul_apply, wgToMatrix_apply, Matrix.one_apply] using hmul

/-- Exact entrywise Weingarten right-orthogonality `∑_τ G(σ, τ) W(τ, ρ) = δ_{σ, ρ}` over `ℚ`. -/
theorem wgCert_sum_gram_mul (c : WgCert4D) (h : c.check = true) (σ ρ : Fin c.size) :
    (∑ τ : Fin c.size, wgEntry (wgGram c.n c.d) σ.1 τ.1 * wgEntry c.W τ.1 ρ.1) =
      if σ = ρ then 1 else 0 := by
  have hmul := congrFun (congrFun (c.sound h) σ) ρ
  simpa [Matrix.mul_apply, wgToMatrix_apply, Matrix.one_apply] using hmul

/-- Complex-cast Weingarten left-orthogonality `∑_τ W(σ, τ) G(τ, ρ) = δ_{σ, ρ}` over `ℂ`. -/
theorem wgCert_sum_mul_gram_complex (c : WgCert4D) (h : c.check = true) (σ ρ : Fin c.size) :
    (∑ τ : Fin c.size, entryC c.W σ.1 τ.1 * entryC (wgGram c.n c.d) τ.1 ρ.1) =
      if σ = ρ then 1 else 0 := by
  have hQ := wgCert_sum_mul_gram c h σ ρ
  have hC := congrArg (fun q : ℚ ↦ (q : ℂ)) hQ
  dsimp only [entryC]
  push_cast at hC
  by_cases hσρ : σ = ρ <;> simp [hσρ] at hC ⊢ <;> exact hC

/-! ## Section 2. Exact Orbit Representatives, Cycle Count, & Tensor-Trace Cycle Identity (`WG2`) -/

/-- Every point `x : Fin n` returns to itself under some positive power `1 ≤ p ≤ n` of `σ`. -/
theorem exists_pow_eq_self_le {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n) :
    ∃ p : ℕ, 1 ≤ p ∧ p ≤ n ∧ (σ ^ p) x = x := by
  have hcard : Fintype.card (Fin n) < Fintype.card (Fin (n + 1)) := by simp
  have hnot_inj : ¬ Function.Injective (fun s : Fin (n + 1) ↦ (σ ^ s.1) x) :=
    fun hinj ↦ Nat.not_lt.mpr (Fintype.card_le_of_injective _ hinj) hcard
  rw [Function.not_injective_iff] at hnot_inj
  rcases hnot_inj with ⟨a, b, hab, hne⟩
  have hne_val : a.1 ≠ b.1 := fun hv ↦ hne (Fin.ext hv)
  rcases Nat.lt_or_gt_of_ne hne_val with hlt | hgt
  · refine ⟨b.1 - a.1, by omega, by omega, ?_⟩
    have hb : b.1 = a.1 + (b.1 - a.1) := by omega
    rw [hb, pow_add, Equiv.Perm.mul_apply] at hab
    exact (σ ^ a.1).injective hab.symm
  · refine ⟨a.1 - b.1, by omega, by omega, ?_⟩
    have ha : a.1 = b.1 + (a.1 - b.1) := by omega
    rw [ha, pow_add, Equiv.Perm.mul_apply] at hab
    exact (σ ^ b.1).injective hab

/-- Finite orbit `{(σ ^ m) x | 0 ≤ m ≤ n}` of `x : Fin n` under `σ : Equiv.Perm (Fin n)`. -/
def orbitFinset {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n) : Finset (Fin n) :=
  (Finset.range (n + 1)).image (fun m : ℕ ↦ (σ ^ m) x)

theorem mem_orbitFinset_self {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n) :
    x ∈ orbitFinset σ x := by
  unfold orbitFinset
  exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n), rfl⟩

theorem orbitFinset_nonempty {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n) :
    (orbitFinset σ x).Nonempty :=
  ⟨x, mem_orbitFinset_self σ x⟩

private lemma pow_add_mul_period {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n)
    {p : ℕ} (hp : (σ ^ p) x = x) :
    ∀ (q r : ℕ), (σ ^ (r + p * q)) x = (σ ^ r) x
  | 0, r => by simp
  | q + 1, r => by
    have hmul : r + p * (q + 1) = (r + p * q) + p := by ring
    rw [hmul, pow_add, Equiv.Perm.mul_apply, hp]
    exact pow_add_mul_period σ x hp q r

theorem mem_orbitFinset_pow {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n) (m : ℕ) :
    (σ ^ m) x ∈ orbitFinset σ x := by
  obtain ⟨p, hp1, hpn, hp⟩ := exists_pow_eq_self_le σ x
  have hdiv : m = m % p + p * (m / p) := (Nat.mod_add_div m p).symm
  have hmod : m % p < n + 1 := by
    have hlt : m % p < p := Nat.mod_lt m (by omega)
    omega
  rw [hdiv, pow_add_mul_period σ x hp (m / p) (m % p)]
  exact Finset.mem_image.mpr ⟨m % p, Finset.mem_range.mpr hmod, rfl⟩

theorem mem_orbitFinset_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (x y : Fin n) :
    y ∈ orbitFinset σ x ↔ ∃ m : ℕ, (σ ^ m) x = y := by
  constructor
  · intro hy
    rcases Finset.mem_image.mp hy with ⟨m, _, rfl⟩
    exact ⟨m, rfl⟩
  · rintro ⟨m, rfl⟩
    exact mem_orbitFinset_pow σ x m

theorem orbitFinset_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n) :
    orbitFinset σ (σ x) = orbitFinset σ x := by
  ext y
  rw [mem_orbitFinset_iff, mem_orbitFinset_iff]
  constructor
  · rintro ⟨m, rfl⟩
    exact ⟨m + 1, by rw [pow_succ, Equiv.Perm.mul_apply]⟩
  · rintro ⟨m, rfl⟩
    obtain ⟨p, hp1, _, hp⟩ := exists_pow_eq_self_le σ x
    refine ⟨m + (p - 1), ?_⟩
    have hsub : p - 1 + 1 = p := by omega
    have hx : (σ ^ (p - 1)) (σ x) = x := by
      have h1 : (σ ^ (p - 1 + 1)) x = x := by rwa [hsub]
      rwa [pow_succ, Equiv.Perm.mul_apply] at h1
    rw [pow_add, Equiv.Perm.mul_apply, hx]

/-- Canonical minimum element of the `σ`-orbit of `x : Fin n`. -/
def orbitRep {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n) : Fin n :=
  (orbitFinset σ x).min' (orbitFinset_nonempty σ x)

/-- Set of orbit minima (one canonical representative per cycle of `σ`, fixed points counted). -/
def orbitMins {n : ℕ} (σ : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n ↦ orbitRep σ i = i)

/-- Total number of disjoint cycles of `σ : Equiv.Perm (Fin n)`, fixed points counted. -/
def permCycles {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  (orbitMins σ).card

theorem orbitRep_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n) :
    orbitRep σ (σ x) = orbitRep σ x := by
  simp only [orbitRep, orbitFinset_apply]

theorem orbitRep_pow {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n) :
    ∀ m : ℕ, orbitRep σ ((σ ^ m) x) = orbitRep σ x
  | 0 => rfl
  | m + 1 => by
    rw [pow_succ', Equiv.Perm.mul_apply, orbitRep_apply]
    exact orbitRep_pow σ x m

theorem orbitRep_mem_orbitMins {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n) :
    orbitRep σ x ∈ orbitMins σ := by
  simp only [orbitMins, Finset.mem_filter, Finset.mem_univ, true_and]
  have hmem : orbitRep σ x ∈ orbitFinset σ x := Finset.min'_mem _ _
  rcases (mem_orbitFinset_iff σ x _).mp hmem with ⟨m, hm⟩
  conv_lhs => rw [← hm]
  exact orbitRep_pow σ x m

theorem mem_orbitMins_iff_forall_le {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    i ∈ orbitMins σ ↔ ∀ m : ℕ, i ≤ (σ ^ m) i := by
  simp only [orbitMins, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hi m
    conv_lhs => rw [← hi]
    exact Finset.min'_le _ _ (mem_orbitFinset_pow σ i m)
  · intro hall
    apply le_antisymm
    · exact Finset.min'_le _ _ (mem_orbitFinset_self σ i)
    · have hmem : orbitRep σ i ∈ orbitFinset σ i := Finset.min'_mem _ _
      rcases (mem_orbitFinset_iff σ i _).mp hmem with ⟨m, hm⟩
      rw [← hm]
      exact hall m

private lemma const_on_pow_of_invariant {n d : ℕ} {σ : Equiv.Perm (Fin n)}
    {i : Fin n → Fin d} (hi : ∀ k : Fin n, i k = i (σ k)) :
    ∀ (m : ℕ) (k : Fin n), i ((σ ^ m) k) = i k
  | 0, _ => rfl
  | m + 1, k => by
    rw [pow_succ, Equiv.Perm.mul_apply, const_on_pow_of_invariant hi m (σ k), ← hi k]

/-- Exact bijection between `σ`-invariant tensor multi-indices `i : Fin n → Fin d` (`i ∘ σ = i`)
    and arbitrary colorings `orbitMins σ → Fin d` of the cycles of `σ`. -/
def invariantLabelingsEquiv (n d : ℕ) (σ : Equiv.Perm (Fin n)) :
    {i : Fin n → Fin d // ∀ k : Fin n, i k = i (σ k)} ≃ (orbitMins σ → Fin d) where
  toFun := fun ⟨i, _⟩ r ↦ i r.1
  invFun := fun f ↦
    ⟨fun k ↦ f ⟨orbitRep σ k, orbitRep_mem_orbitMins σ k⟩,
     fun k ↦ by simp only [orbitRep_apply]⟩
  left_inv := by
    rintro ⟨i, hi⟩
    ext k
    have hmem : orbitRep σ k ∈ orbitFinset σ k := Finset.min'_mem _ _
    rcases (mem_orbitFinset_iff σ k _).mp hmem with ⟨m, hm⟩
    dsimp only
    rw [← hm]
    exact congrArg Fin.val (const_on_pow_of_invariant hi m k)
  right_inv := by
    intro f
    ext ⟨r, hr⟩
    have hrep : orbitRep σ r = r := (Finset.mem_filter.mp hr).2
    simp only [hrep]

theorem card_invariant_labelings (n d : ℕ) (σ : Equiv.Perm (Fin n)) :
    Fintype.card {i : Fin n → Fin d // ∀ k : Fin n, i k = i (σ k)} = d ^ permCycles σ := by
  rw [Fintype.card_congr (invariantLabelingsEquiv n d σ), Fintype.card_fun,
    Fintype.card_fin, Fintype.card_coe]
  rfl

/-- **Exact Tensor-Trace Cycle Identity (`tensor_delta_sum_eq_pow_cycles`)**:
    For every degree `n`, dimension `d`, permutation `σ : Equiv.Perm (Fin n)`, and commutative
    semiring `R`, `∑_{i : Fin n → Fin d} ∏_{k : Fin n} δ_{i(k), i(σ k)} = d^{permCycles σ}`. -/
theorem tensor_delta_sum_eq_pow_cycles {R : Type*} [CommSemiring R]
    (n d : ℕ) (σ : Equiv.Perm (Fin n)) :
    (∑ i : Fin n → Fin d, ∏ k : Fin n, (if i k = i (σ k) then (1 : R) else 0)) =
      (d : R) ^ permCycles σ := by
  have hprod : ∀ i : Fin n → Fin d,
      (∏ k : Fin n, (if i k = i (σ k) then (1 : R) else 0)) =
        if (∀ k : Fin n, i k = i (σ k)) then (1 : R) else 0 := by
    intro i
    split_ifs with h
    · exact Finset.prod_eq_one fun k _ ↦ ite_eq_left_iff.mpr fun hne ↦ absurd (h k) hne
    · have hex : ∃ k : Fin n, i k ≠ i (σ k) := by
        by_contra hall
        exact h fun k ↦ Decidable.byContradiction fun hk ↦ hall ⟨k, hk⟩
      rcases hex with ⟨k₀, hk₀⟩
      exact Finset.prod_eq_zero (Finset.mem_univ k₀)
        (ite_eq_right_iff.mpr fun heq ↦ absurd heq hk₀)
  simp_rw [hprod]
  rw [Finset.sum_boole]
  have hcard :
      (Finset.univ.filter (fun i : Fin n → Fin d ↦ ∀ k : Fin n, i k = i (σ k))).card =
        d ^ permCycles σ := by
    rw [← Fintype.card_subtype]
    exact card_invariant_labelings n d σ
  rw [hcard, Nat.cast_pow]

/-! ## Section 3. Exact Equivalence with `wgCycles`, `wgPerms`, & `wgGram` -/

/-- Image list `[σ(0), ..., σ(n-1)]` representing `σ : Equiv.Perm (Fin n)`. -/
def permToList {n : ℕ} (σ : Equiv.Perm (Fin n)) : List ℕ :=
  (List.range n).map (fun k : ℕ ↦ if hk : k < n then (σ ⟨k, hk⟩).1 else k)

@[simp] theorem length_permToList {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permToList σ).length = n := by
  simp [permToList]

theorem wgImg_permToList {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Fin n) :
    wgImg (permToList σ) k.1 = (σ k).1 := by
  unfold wgImg permToList
  have hlen : k.1 < ((List.range n).map
      (fun m : ℕ ↦ if hm : m < n then (σ ⟨m, hm⟩).1 else m)).length := by
    simp [k.2]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]
  simp [k.2]

private lemma wgOrbitMin_true_of_orbitMins {n : ℕ} (σ : Equiv.Perm (Fin n))
    {i : Fin n} (hi : i ∈ orbitMins σ) :
    ∀ (f : ℕ) (j : Fin n), j ∈ orbitFinset σ i →
      wgOrbitMin (permToList σ) i.1 f j.1 = true
  | 0, _, _ => rfl
  | f + 1, j, hj => by
    have hj_next : σ j ∈ orbitFinset σ i := by
      rcases (mem_orbitFinset_iff σ i j).mp hj with ⟨m, rfl⟩
      exact (mem_orbitFinset_iff σ i _).mpr ⟨m + 1, by rw [pow_succ', Equiv.Perm.mul_apply]⟩
    have hle : i.1 ≤ (σ j).1 := by
      rcases (mem_orbitFinset_iff σ i (σ j)).mp hj_next with ⟨m, hm⟩
      have hfin := (mem_orbitMins_iff_forall_le σ i).mp hi m
      rwa [hm] at hfin
    simp only [wgOrbitMin, wgImg_permToList σ j]
    by_cases heq : (σ j).1 = i.1
    · simp [heq]
    · have hnotlt : ¬ ((σ j).1 < i.1) := by omega
      simp only [heq, hnotlt, ↓reduceIte]
      exact wgOrbitMin_true_of_orbitMins σ hi f (σ j) hj_next

private lemma wgOrbitMin_false_of_hit {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    ∀ (rem t f : ℕ), rem < f →
      (∀ s < rem, i < (σ ^ (t + 1 + s)) i) →
      (σ ^ (t + 1 + rem)) i < i →
      wgOrbitMin (permToList σ) i.1 f ((σ ^ t) i).1 = false
  | 0, t, 0, hlt, _, _ => absurd hlt (Nat.not_lt_zero 0)
  | 0, t, f + 1, _, _, hhit => by
    have hstep : σ ((σ ^ t) i) = (σ ^ (t + 1 + 0)) i := by
      rw [Nat.add_zero, pow_succ', Equiv.Perm.mul_apply]
    have hlt_val : (σ ((σ ^ t) i)).1 < i.1 := by
      rw [hstep]; exact hhit
    have hne_val : (σ ((σ ^ t) i)).1 ≠ i.1 := by omega
    simp [wgOrbitMin, wgImg_permToList σ ((σ ^ t) i), hne_val, hlt_val]
  | rem + 1, t, 0, hlt, _, _ => absurd hlt (Nat.not_lt_zero _)
  | rem + 1, t, f + 1, hlt, hall, hhit => by
    have hstep : σ ((σ ^ t) i) = (σ ^ (t + 1)) i := by
      rw [pow_succ', Equiv.Perm.mul_apply]
    have h0 : i < (σ ^ (t + 1)) i := by
      simpa using hall 0 (Nat.zero_lt_succ rem)
    have hgt_val : i.1 < (σ ((σ ^ t) i)).1 := by
      rw [hstep]; exact h0
    have hne_val : (σ ((σ ^ t) i)).1 ≠ i.1 := by omega
    have hnot_lt : ¬ ((σ ((σ ^ t) i)).1 < i.1) := by omega
    simp only [wgOrbitMin, wgImg_permToList σ ((σ ^ t) i), hne_val, hnot_lt, ↓reduceIte]
    rw [hstep]
    refine wgOrbitMin_false_of_hit σ i rem (t + 1) f (Nat.lt_of_succ_lt_succ hlt) ?_ ?_
    · intro s hs
      have hs' := hall (s + 1) (Nat.succ_lt_succ hs)
      have heq : t + 1 + 1 + s = t + 1 + (s + 1) := by omega
      rwa [heq]
    · have heq : t + 1 + 1 + rem = t + 1 + (rem + 1) := by omega
      rwa [heq]

theorem wgOrbitMin_permToList_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    wgOrbitMin (permToList σ) i.1 n i.1 = true ↔ i ∈ orbitMins σ := by
  constructor
  · intro horb
    by_contra hnot
    rw [mem_orbitMins_iff_forall_le] at hnot
    have hex : ∃ m : ℕ, (σ ^ m) i < i := by
      by_contra hno
      exact hnot fun m ↦ le_of_not_gt fun hlt ↦ hno ⟨m, hlt⟩
    classical
    let m := Nat.find hex
    have hm_spec : (σ ^ m) i < i := Nat.find_spec hex
    have hm_pos : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with hm0 | hpos
      · rw [hm0] at hm_spec
        exact absurd hm_spec (lt_irrefl i)
      · exact hpos
    have hinj : Function.Injective (fun s : Fin m ↦ (σ ^ s.1) i) := by
      intro a b hab
      dsimp only at hab
      by_contra hne
      have hne_val : a.1 ≠ b.1 := fun hv ↦ hne (Fin.ext hv)
      rcases Nat.lt_or_gt_of_ne hne_val with hlt | hgt
      · have hlt_m : (m - b.1) + a.1 < m := by omega
        have heq_m : (m - b.1) + b.1 = m := by omega
        have hpow_eq : (σ ^ ((m - b.1) + a.1)) i = (σ ^ m) i := by
          calc (σ ^ ((m - b.1) + a.1)) i
              = (σ ^ (m - b.1)) ((σ ^ a.1) i) := by rw [pow_add, Equiv.Perm.mul_apply]
            _ = (σ ^ (m - b.1)) ((σ ^ b.1) i) := by rw [hab]
            _ = (σ ^ ((m - b.1) + b.1)) i := by rw [← Equiv.Perm.mul_apply, ← pow_add]
            _ = (σ ^ m) i := by rw [heq_m]
        exact Nat.find_min hex hlt_m (hpow_eq.symm ▸ hm_spec)
      · have hlt_m : (m - a.1) + b.1 < m := by omega
        have heq_m : (m - a.1) + a.1 = m := by omega
        have hpow_eq : (σ ^ ((m - a.1) + b.1)) i = (σ ^ m) i := by
          calc (σ ^ ((m - a.1) + b.1)) i
              = (σ ^ (m - a.1)) ((σ ^ b.1) i) := by rw [pow_add, Equiv.Perm.mul_apply]
            _ = (σ ^ (m - a.1)) ((σ ^ a.1) i) := by rw [hab]
            _ = (σ ^ ((m - a.1) + a.1)) i := by rw [← Equiv.Perm.mul_apply, ← pow_add]
            _ = (σ ^ m) i := by rw [heq_m]
        exact Nat.find_min hex hlt_m (hpow_eq.symm ▸ hm_spec)
    have hm_le_n : m ≤ n := by
      have hcard := Fintype.card_le_of_injective _ hinj
      simpa using hcard
    have hfalse : wgOrbitMin (permToList σ) i.1 n ((σ ^ 0) i).1 = false := by
      refine wgOrbitMin_false_of_hit σ i (m - 1) 0 n (by omega) ?_ ?_
      · intro s hs
        have hs_lt : s + 1 < m := by omega
        have hge : i ≤ (σ ^ (s + 1)) i :=
          le_of_not_gt (Nat.find_min hex hs_lt)
        have hne_i : (σ ^ (s + 1)) i ≠ i := by
          intro heq_i
          have h01 : (⟨0, hm_pos⟩ : Fin m) = ⟨s + 1, hs_lt⟩ :=
            hinj (by simpa using heq_i.symm)
          have hv : 0 = s + 1 := congrArg Fin.val h01
          omega
        have hidx : 0 + 1 + s = s + 1 := by omega
        rw [hidx]
        exact lt_of_le_of_ne hge hne_i.symm
      · have hidx : 0 + 1 + (m - 1) = m := by omega
        rwa [hidx]
    simp only [pow_zero, Equiv.Perm.one_apply] at hfalse
    rw [horb] at hfalse
    cases hfalse
  · intro hi
    exact wgOrbitMin_true_of_orbitMins σ hi n i (mem_orbitFinset_self σ i)

/-- **Exact Cycle-Count Bridge (`cycles_permToList_eq_permCycles`)**:
    `wgCycles n (permToList σ) = permCycles σ` for every `σ : Equiv.Perm (Fin n)`. -/
theorem cycles_permToList_eq_permCycles {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    wgCycles n (permToList σ) = permCycles σ := by
  unfold wgCycles permCycles
  have hnodup : ((List.range n).filter (fun k ↦ wgOrbitMin (permToList σ) k n k)).Nodup :=
    List.Nodup.filter _ List.nodup_range
  rw [← List.toFinset_card_of_nodup hnodup]
  have heq :
      ((List.range n).filter (fun k ↦ wgOrbitMin (permToList σ) k n k)).toFinset =
        (orbitMins σ).image Fin.val := by
    ext k
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hk, horb⟩
      exact ⟨⟨k, hk⟩, (wgOrbitMin_permToList_iff σ ⟨k, hk⟩).mp horb, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i.2, (wgOrbitMin_permToList_iff σ i).mpr hi⟩
  rw [heq, Finset.card_image_of_injective _ Fin.val_injective]

private lemma mem_wgInsertions_perm :
    ∀ {a : ℕ} {l l' : List ℕ}, l' ∈ wgInsertions a l → l'.Perm (a :: l)
  | a, [], l', h => by
    simp only [wgInsertions, List.mem_singleton] at h
    subst h
    exact List.Perm.refl _
  | a, b :: t, l', h => by
    simp only [wgInsertions, List.mem_cons, List.mem_map] at h
    rcases h with rfl | ⟨u, hu, rfl⟩
    · exact List.Perm.refl _
    · exact ((mem_wgInsertions_perm hu).cons b).trans (List.Perm.swap a b t)

theorem mem_wgPerms_perm_range :
    ∀ {n : ℕ} {π : List ℕ}, π ∈ wgPerms n → π.Perm (List.range n)
  | 0, π, h => by
    simp only [wgPerms, List.mem_singleton] at h
    subst h
    simp
  | n + 1, π, h => by
    simp only [wgPerms, List.mem_flatMap] at h
    rcases h with ⟨l, hl, hins⟩
    have hl_perm := mem_wgPerms_perm_range hl
    have hπ_nl : π.Perm (n :: l) := mem_wgInsertions_perm hins
    have hnl_range : (n :: l).Perm (n :: List.range n) := hl_perm.cons n
    have hrange_succ : (n :: List.range n).Perm (List.range (n + 1)) := by
      rw [List.range_succ]
      exact (List.perm_append_singleton n (List.range n)).symm
    exact (hπ_nl.trans hnl_range).trans hrange_succ

theorem length_wgInsertions (a : ℕ) :
    ∀ l : List ℕ, (wgInsertions a l).length = l.length + 1
  | [] => rfl
  | _ :: t => by simp [wgInsertions, length_wgInsertions a t]

theorem length_wgPerms : ∀ n : ℕ, (wgPerms n).length = n.factorial
  | 0 => rfl
  | n + 1 => by
    simp only [wgPerms, List.length_flatMap]
    have hmap : List.map (fun l ↦ (wgInsertions n l).length) (wgPerms n) =
        List.replicate (wgPerms n).length (n + 1) := by
      refine List.ext_getElem (by simp) fun k hk1 hk2 ↦ ?_
      have hk_lt : k < (wgPerms n).length := by simpa using hk2
      simp only [List.getElem_map, List.getElem_replicate, length_wgInsertions]
      have hmem : (wgPerms n)[k]'hk_lt ∈ wgPerms n := List.getElem_mem hk_lt
      rw [(mem_wgPerms_perm_range hmem).length_eq, List.length_range]
    rw [hmap, List.sum_replicate, length_wgPerms n, smul_eq_mul, Nat.factorial_succ, Nat.mul_comm]

/-- Reconstruct the exact `Equiv.Perm (Fin n)` from any `π` with `π.Perm (List.range n)`. -/
def permOfRangePerm (n : ℕ) (π : List ℕ) (hπ : π.Perm (List.range n)) : Equiv.Perm (Fin n) := by
  have hlen : π.length = n := by rw [hπ.length_eq, List.length_range]
  have hnodup : π.Nodup := hπ.nodup_iff.mpr List.nodup_range
  let f : Fin n → Fin n := fun k ↦
    ⟨π[k.1]'(by omega),
     List.mem_range.mp (hπ.subset (List.getElem_mem (by omega)))⟩
  have hinj : Function.Injective f := by
    intro a b hab
    have hv : π[a.1]'(by omega) = π[b.1]'(by omega) := congrArg Fin.val hab
    exact Fin.ext ((hnodup.getElem_inj_iff).mp hv)
  exact Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)

@[simp] theorem permOfRangePerm_apply_val (n : ℕ) (π : List ℕ)
    (hπ : π.Perm (List.range n)) (k : Fin n) :
    (permOfRangePerm n π hπ k).1 = wgImg π k.1 := by
  have hlen : k.1 < π.length := by
    rw [hπ.length_eq, List.length_range]; exact k.2
  simp [permOfRangePerm, wgImg, List.getElem?_eq_getElem hlen]

/-- The `α`-th permutation in `wgPerms n` as a genuine `Equiv.Perm (Fin n)`. -/
def permAt (n : ℕ) (α : Fin (wgPerms n).length) : Equiv.Perm (Fin n) :=
  permOfRangePerm n ((wgPerms n)[α.1]'α.2)
    (mem_wgPerms_perm_range (List.getElem_mem α.2))

private lemma idxOf_getElem_of_nodup :
    ∀ (l : List ℕ) (_hnd : l.Nodup) (j : ℕ) (hj : j < l.length),
      l.idxOf l[j] = j
  | [], _, j, hj => absurd hj (Nat.not_lt_zero j)
  | _ :: _, _, 0, _ => by simp
  | a :: as, hnd, j + 1, hj => by
    obtain ⟨ha_not_mem, hnd_as⟩ := List.nodup_cons.mp hnd
    have hj' : j < as.length := Nat.lt_of_succ_lt_succ hj
    have hmem : as[j] ∈ as := List.getElem_mem hj'
    have hne : (a == as[j]) = false := beq_false_of_ne (fun heq ↦ ha_not_mem (heq ▸ hmem))
    rw [List.getElem_cons_succ, List.idxOf_cons, hne]
    simp [idxOf_getElem_of_nodup as hnd_as j hj']

theorem wgCompP_invP_eq_permToList (n : ℕ) (σ τ : List ℕ)
    (hσ : σ.Perm (List.range n)) (hτ : τ.Perm (List.range n)) :
    wgCompP (wgInvP n σ) τ =
      permToList ((permOfRangePerm n σ hσ)⁻¹ * permOfRangePerm n τ hτ) := by
  set α := permOfRangePerm n σ hσ
  set β := permOfRangePerm n τ hτ
  have hlenσ : σ.length = n := by rw [hσ.length_eq, List.length_range]
  have hlenτ : τ.length = n := by rw [hτ.length_eq, List.length_range]
  have hndσ : σ.Nodup := hσ.nodup_iff.mpr List.nodup_range
  refine List.ext_getElem ?_ fun k hk1 hk2 ↦ ?_
  · simp [wgCompP, hlenτ]
  · have hk : k < n := by simpa using hk2
    set kf : Fin n := ⟨k, hk⟩
    set j : Fin n := α⁻¹ (β kf)
    have hαj : (α j).1 = (β kf).1 := by simp [j]
    have hσj : σ[j.1]'(by omega) = (β kf).1 := by
      have h1 := permOfRangePerm_apply_val n σ hσ j
      rw [wgImg, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega)] at h1
      simpa using h1.symm.trans hαj
    have hτk : τ[k]'(by omega) = (β kf).1 := by
      have h1 := permOfRangePerm_apply_val n τ hτ kf
      rw [wgImg, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega)] at h1
      dsimp only [Option.getD_some] at h1
      exact h1.symm
    have hlt_inv : (β kf).1 < (wgInvP n σ).length := by
      simp [wgInvP, (β kf).2]
    simp only [wgCompP, List.getElem_map, hτk, wgImg]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_inv]
    simp only [Option.getD_some, wgInvP, List.getElem_map, List.getElem_range]
    rw [← hσj, idxOf_getElem_of_nodup σ hndσ j.1 (by omega)]
    simp [permToList, hk, j, kf, Equiv.Perm.mul_apply]

private lemma list_getD_eq_getElem {α : Type*} (l : List α) (d : α) (i : ℕ) (hi : i < l.length) :
    l.getD i d = l[i]'hi := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rfl

/-- **Exact `wgGram` Entry Characterization (`gram_entry_eq_pow_permCycles`)**:
    Every `(α, β)` entry of `wgGram n d` equals `d ^ permCycles ((permAt n α)⁻¹ * permAt n β)`. -/
theorem gram_entry_eq_pow_permCycles (n : ℕ) (d : ℚ)
    (α β : Fin (wgPerms n).length) :
    wgEntry (wgGram n d) α.1 β.1 =
      d ^ permCycles ((permAt n α)⁻¹ * permAt n β) := by
  unfold wgEntry wgGram permAt
  have hlen_rows : α.1 <
      ((wgPerms n).map fun σ ↦
        (wgPerms n).map fun τ ↦ d ^ wgCycles n (wgCompP (wgInvP n σ) τ)).length := by
    simp [α.2]
  rw [list_getD_eq_getElem _ [] α.1 hlen_rows]
  simp only [List.getElem_map]
  have hlen_cols : β.1 <
      ((wgPerms n).map fun τ ↦
        d ^ wgCycles n (wgCompP (wgInvP n ((wgPerms n)[α.1]'α.2)) τ)).length := by
    simp [β.2]
  rw [list_getD_eq_getElem _ 0 β.1 hlen_cols]
  simp only [List.getElem_map]
  have hσ := mem_wgPerms_perm_range (List.getElem_mem α.2)
  have hτ := mem_wgPerms_perm_range (List.getElem_mem β.2)
  rw [wgCompP_invP_eq_permToList n _ _ hσ hτ, cycles_permToList_eq_permCycles]

/-! ## Section 4. Unitary Tensor Power `(U^{⊗ n})` & Permutation Operator Algebra (`WG3`) -/

/-- Multi-index basis type `Fin n → Fin d` for `(ℂ^d)^{⊗ n}`. -/
abbrev Idx (n d : ℕ) := Fin n → Fin d

/-- Permutation operator `P_σ` on `(ℂ^d)^{⊗ n}` matching `wgCompP`: `(P_σ)_{i, k} = δ_{k, i ∘ σ}`. -/
def permTensorOp (n d : ℕ) (σ : Equiv.Perm (Fin n)) : Matrix (Idx n d) (Idx n d) ℂ :=
  Matrix.of fun i k ↦ if k = i ∘ σ then 1 else 0

/-- `n`-fold matrix tensor power `U^{⊗ n}` on `(ℂ^d)^{⊗ n}`:
    `(U^{⊗ n})_{i, j} = ∏_{r : Fin n} U_{i(r), j(r)}`. -/
def tensorPowMat {d : ℕ} (n : ℕ) (U : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Idx n d) (Idx n d) ℂ :=
  Matrix.of fun i j ↦ ∏ r : Fin n, U (i r) (j r)

theorem permTensorOp_one (n d : ℕ) : permTensorOp n d 1 = 1 := by
  ext i k
  simp [permTensorOp, Matrix.one_apply, eq_comm]

theorem permTensorOp_mul (n d : ℕ) (σ τ : Equiv.Perm (Fin n)) :
    permTensorOp n d τ * permTensorOp n d σ = permTensorOp n d (τ * σ) := by
  ext i m
  simp only [permTensorOp, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (i ∘ τ)]
  · simp only [↓reduceIte, one_mul]
    rfl
  · intro k _ hne
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem permTensorOp_conjTranspose (n d : ℕ) (σ : Equiv.Perm (Fin n)) :
    (permTensorOp n d σ)ᴴ = permTensorOp n d σ⁻¹ := by
  ext i k
  simp only [permTensorOp, Matrix.conjTranspose_apply, Matrix.of_apply, Equiv.Perm.coe_inv]
  have heq : (i = k ∘ ⇑σ) ↔ (k = i ∘ ⇑σ.symm) := by
    constructor
    · rintro rfl; ext r; simp [Function.comp_apply]
    · rintro rfl; ext r; simp [Function.comp_apply]
  by_cases h1 : i = k ∘ ⇑σ
  · rw [ite_eq_left_iff.mpr fun hne ↦ absurd h1 hne,
      ite_eq_left_iff.mpr fun hne ↦ absurd (heq.mp h1) hne, star_one]
  · rw [ite_eq_right_iff.mpr fun ht ↦ absurd ht h1,
      ite_eq_right_iff.mpr fun ht ↦ absurd (heq.mpr ht) h1, star_zero]

/-- Exact trace of `P_σ` on `(ℂ^d)^{⊗ n}`: `Tr(P_σ) = d^{permCycles σ}`. -/
theorem trace_permTensorOp (n d : ℕ) (σ : Equiv.Perm (Fin n)) :
    (permTensorOp n d σ).trace = (d : ℂ) ^ permCycles σ := by
  simp only [Matrix.trace, Matrix.diag, permTensorOp, Matrix.of_apply]
  rw [← tensor_delta_sum_eq_pow_cycles (R := ℂ) n d σ]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with h
  · symm
    exact Finset.prod_eq_one fun r _ ↦ ite_eq_left_iff.mpr fun hne ↦ absurd (congrFun h r) hne
  · have hex : ∃ r : Fin n, i r ≠ i (σ r) := by
      by_contra hall
      exact h (funext fun r ↦ Decidable.byContradiction fun hr ↦ hall ⟨r, hr⟩)
    rcases hex with ⟨r₀, hr₀⟩
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ r₀)
      (ite_eq_right_iff.mpr fun heq ↦ absurd heq hr₀)

/-- Exact Frobenius inner product `Tr(P_σᴴ P_τ) = d^{permCycles (σ⁻¹ * τ)}`. -/
theorem frobInner_permTensorOp (n d : ℕ) (σ τ : Equiv.Perm (Fin n)) :
    ((permTensorOp n d σ)ᴴ * permTensorOp n d τ).trace =
      (d : ℂ) ^ permCycles (σ⁻¹ * τ) := by
  rw [permTensorOp_conjTranspose, permTensorOp_mul, trace_permTensorOp]

/-- **Exact Bridge from `wgGram` to Tensor Frobenius Inner Products**:
    `entryC (wgGram n d) α β = Tr(P_{σ_α}ᴴ P_{σ_β})` on `(ℂ^d)^{⊗ n}`. -/
theorem gram_entry_eq_frobInner_permTensorOp (n d : ℕ)
    (α β : Fin (wgPerms n).length) :
    entryC (wgGram n (d : ℚ)) α.1 β.1 =
      ((permTensorOp n d (permAt n α))ᴴ * permTensorOp n d (permAt n β)).trace := by
  unfold entryC
  rw [gram_entry_eq_pow_permCycles, frobInner_permTensorOp]
  push_cast
  rfl

theorem tensorPowMat_one (n d : ℕ) :
    tensorPowMat n (1 : Matrix (Fin d) (Fin d) ℂ) = 1 := by
  ext i j
  simp only [tensorPowMat, Matrix.of_apply, Matrix.one_apply]
  by_cases h : i = j
  · subst h; simp
  · have hex : ∃ r : Fin n, i r ≠ j r := by
      by_contra hall
      exact h (funext fun r ↦ Decidable.byContradiction fun hr ↦ hall ⟨r, hr⟩)
    rcases hex with ⟨r₀, hr₀⟩
    simp only [h, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_univ r₀) (by simp [hr₀])

theorem tensorPowMat_mul {d : ℕ} (n : ℕ) (U V : Matrix (Fin d) (Fin d) ℂ) :
    tensorPowMat n (U * V) = tensorPowMat n U * tensorPowMat n V := by
  ext i j
  simp only [tensorPowMat, Matrix.of_apply, Matrix.mul_apply]
  rw [Fintype.prod_sum]
  exact Fintype.sum_congr _ _ fun k ↦ Finset.prod_mul_distrib

theorem tensorPowMat_conjTranspose {d : ℕ} (n : ℕ) (U : Matrix (Fin d) (Fin d) ℂ) :
    (tensorPowMat n U)ᴴ = tensorPowMat n Uᴴ := by
  ext i j
  simp [tensorPowMat]

/-- Every `n`-fold matrix power `U^{⊗ n}` commutes with every permutation operator `P_σ`. -/
theorem tensorPowMat_comm_permTensorOp {d : ℕ} (n : ℕ)
    (U : Matrix (Fin d) (Fin d) ℂ) (σ : Equiv.Perm (Fin n)) :
    tensorPowMat n U * permTensorOp n d σ = permTensorOp n d σ * tensorPowMat n U := by
  ext i k
  simp only [Matrix.mul_apply, tensorPowMat, permTensorOp, Matrix.of_apply]
  have hL :
      (∑ m : Idx n d, (∏ r : Fin n, U (i r) (m r)) * (if k = m ∘ ⇑σ then (1 : ℂ) else 0)) =
        ∏ r : Fin n, U (i r) (k (σ⁻¹ r)) := by
    rw [Finset.sum_eq_single (k ∘ ⇑σ.symm)]
    · have hcomp : (k ∘ ⇑σ.symm) ∘ ⇑σ = k := by ext r; simp
      simp [hcomp]
    · intro m _ hm
      have hne : k ≠ m ∘ ⇑σ := by
        intro heq; apply hm; subst heq; ext r; simp
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hR :
      (∑ m : Idx n d, (if m = i ∘ ⇑σ then (1 : ℂ) else 0) * (∏ r : Fin n, U (m r) (k r))) =
        ∏ r : Fin n, U (i (σ r)) (k r) := by
    rw [Finset.sum_eq_single (i ∘ ⇑σ)]
    · simp
    · intro m _ hm; simp [hm]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hL, hR]
  rw [← Equiv.prod_comp σ (fun r ↦ U (i r) (k (σ⁻¹ r)))]
  exact Finset.prod_congr rfl fun r _ ↦ by simp

/-! ## Section 5. General Contraction-State Weingarten Projection & Haar Monomial Bridge (`WG4`) -/

/-- **General Contraction-State Weingarten Projection Theorem (`wgCert_contraction_projection`)**:
    For any `ℂ`-module `V`, family `v : Fin c.size → V`, and contraction functionals
    `E : Fin c.size → (V →ₗ[ℂ] ℂ)` with Gram matrix `wgGram c.n c.d`, whenever `c.check = true`
    and `w = ∑ ρ, coeff ρ • v ρ`, the expansion coefficients are uniquely
    `coeff σ = ∑ τ, W(σ, τ) * E τ w`. -/
theorem wgCert_contraction_projection {V : Type*} [AddCommGroup V] [Module ℂ V]
    (c : WgCert4D) (hcheck : c.check = true)
    (v : Fin c.size → V) (E : Fin c.size → (V →ₗ[ℂ] ℂ))
    (hgram : ∀ τ ρ : Fin c.size, E τ (v ρ) = entryC (wgGram c.n c.d) τ.1 ρ.1)
    (w : V) (coeff : Fin c.size → ℂ)
    (hw : w = ∑ ρ : Fin c.size, coeff ρ • v ρ) (σ : Fin c.size) :
    coeff σ = ∑ τ : Fin c.size, entryC c.W σ.1 τ.1 * E τ w := by
  have hEw : ∀ τ : Fin c.size,
      E τ w = ∑ ρ : Fin c.size, coeff ρ * entryC (wgGram c.n c.d) τ.1 ρ.1 := by
    intro τ
    rw [hw, map_sum]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    rw [LinearMap.map_smul, smul_eq_mul, hgram τ ρ]
  simp_rw [hEw, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hswap :
      (∑ ρ : Fin c.size, ∑ τ : Fin c.size,
          entryC c.W σ.1 τ.1 * (coeff ρ * entryC (wgGram c.n c.d) τ.1 ρ.1)) =
        ∑ ρ : Fin c.size, coeff ρ *
          (∑ τ : Fin c.size,
            entryC c.W σ.1 τ.1 * entryC (wgGram c.n c.d) τ.1 ρ.1) := by
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun τ _ ↦ by ring
  rw [hswap]
  simp_rw [wgCert_sum_mul_gram_complex c hcheck σ]
  simp

/-- Rank-1 tensor matrix unit `E_{j, j'}` on `(ℂ^d)^{⊗ n}`. -/
def tensorMatUnit {n d : ℕ} (j j' : Idx n d) : Matrix (Idx n d) (Idx n d) ℂ :=
  Matrix.of fun p q ↦ if p = j ∧ q = j' then 1 else 0

theorem frobInner_permTensorOp_matUnit {n d : ℕ}
    (σ : Equiv.Perm (Fin n)) (j j' : Idx n d) :
    ((permTensorOp n d σ)ᴴ * tensorMatUnit j j').trace =
      if j' = j ∘ ⇑σ then 1 else 0 := by
  rw [permTensorOp_conjTranspose]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, permTensorOp,
    tensorMatUnit, Matrix.of_apply]
  have hsum :
      (∑ i : Idx n d, ∑ k : Idx n d,
          (if k = i ∘ ⇑(σ⁻¹) then (1 : ℂ) else 0) * (if k = j ∧ i = j' then 1 else 0)) =
        if j = j' ∘ ⇑(σ⁻¹) then 1 else 0 := by
    rw [Finset.sum_eq_single j']
    · rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro i _ hi
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp [hi]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum]
  simp only [Equiv.Perm.coe_inv]
  have heq : (j = j' ∘ ⇑σ.symm) ↔ (j' = j ∘ ⇑σ) := by
    constructor
    · rintro rfl; ext r; simp
    · rintro rfl; ext r; simp
  by_cases h1 : j = j' ∘ ⇑σ.symm
  · rw [ite_eq_left_iff.mpr fun hne ↦ absurd h1 hne,
      ite_eq_left_iff.mpr fun hne ↦ absurd (heq.mp h1) hne]
  · rw [ite_eq_right_iff.mpr fun ht ↦ absurd ht h1,
      ite_eq_right_iff.mpr fun ht ↦ absurd (heq.mpr ht) h1]

theorem sandwich_tensorMatUnit_apply {n d : ℕ}
    (U : Matrix (Fin d) (Fin d) ℂ) (i i' j j' : Idx n d) :
    (tensorPowMat n U * tensorMatUnit j j' * (tensorPowMat n U)ᴴ) i i' =
      (∏ r : Fin n, U (i r) (j r)) * (∏ r : Fin n, conj (U (i' r) (j' r))) := by
  simp only [Matrix.mul_apply, tensorPowMat, tensorMatUnit,
    Matrix.conjTranspose_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single j']
  · rw [Finset.sum_eq_single j]
    · simp
    · intro p _ hp; simp [hp]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro q _ hq
    have hz : (∑ p : Idx n d, (∏ r : Fin n, U (i r) (p r)) *
        (if p = j ∧ q = j' then (1 : ℂ) else 0)) = 0 :=
      Finset.sum_eq_zero fun p _ ↦ by simp [hq]
    rw [hz, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Entrywise probability-Haar tensor twirl `Π_{G, n}(X) = ∫_G U(g)^{⊗ n} X (U(g)ᴴ)^{⊗ n} dμ(g)`
    over any compact Borel topological group `G` and continuous unitary representation `R`. -/
def haarTensorTwirl {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (R : Aperanton.ContUnitaryRep G d) (n : ℕ)
    (X : Matrix (Idx n d) (Idx n d) ℂ) : Matrix (Idx n d) (Idx n d) ℂ :=
  Matrix.of fun i i' ↦
    ∫ g : G, (tensorPowMat n (R.ρ g) * X * (tensorPowMat n (R.ρ g))ᴴ) i i'
      ∂(Aperanton.probHaar G)

private lemma continuous_tensorPowMat_entry {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (R : Aperanton.ContUnitaryRep G d) (n : ℕ) (i j : Idx n d) :
    Continuous (fun g : G ↦ tensorPowMat n (R.ρ g) i j) := by
  simp only [tensorPowMat, Matrix.of_apply]
  exact continuous_finsetProd _ fun r _ ↦ R.ρ_cont (i r) (j r)

private lemma continuous_tensor_sandwich_entry {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (R : Aperanton.ContUnitaryRep G d) (n : ℕ)
    (X : Matrix (Idx n d) (Idx n d) ℂ) (i i' : Idx n d) :
    Continuous (fun g : G ↦
      (tensorPowMat n (R.ρ g) * X * (tensorPowMat n (R.ρ g))ᴴ) i i') := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  refine continuous_finsetSum _ fun q _ ↦ ?_
  refine Continuous.mul ?_ (Complex.continuous_conj.comp (continuous_tensorPowMat_entry R n i' q))
  exact continuous_finsetSum _ fun p _ ↦
    (continuous_tensorPowMat_entry R n i p).mul continuous_const

/-- **Unconditional Unitary-Invariance Trace Identity (`haarTensorTwirl_frobInner_permTensorOp`)**:
    For every compact Borel group `G`, continuous unitary `R : G → U(d)`, degree `n`, matrix `X`,
    and `σ : Equiv.Perm (Fin n)`, `Tr(P_σᴴ Π_{G,n}(X)) = Tr(P_σᴴ X)`. -/
theorem haarTensorTwirl_frobInner_permTensorOp
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : Aperanton.ContUnitaryRep G d) (n : ℕ)
    (X : Matrix (Idx n d) (Idx n d) ℂ) (σ : Equiv.Perm (Fin n)) :
    ((permTensorOp n d σ)ᴴ * haarTensorTwirl R n X).trace =
      ((permTensorOp n d σ)ᴴ * X).trace := by
  have hpointwise : ∀ g : G,
      ((permTensorOp n d σ)ᴴ *
          (tensorPowMat n (R.ρ g) * X * (tensorPowMat n (R.ρ g))ᴴ)).trace =
        ((permTensorOp n d σ)ᴴ * X).trace := by
    intro g
    have hcomm :
        (permTensorOp n d σ)ᴴ * tensorPowMat n (R.ρ g) =
          tensorPowMat n (R.ρ g) * (permTensorOp n d σ)ᴴ := by
      rw [permTensorOp_conjTranspose]
      exact (tensorPowMat_comm_permTensorOp n (R.ρ g) σ⁻¹).symm
    have hassoc :
        (permTensorOp n d σ)ᴴ *
            (tensorPowMat n (R.ρ g) * X * (tensorPowMat n (R.ρ g))ᴴ) =
          (tensorPowMat n (R.ρ g) * ((permTensorOp n d σ)ᴴ * X)) *
            (tensorPowMat n (R.ρ g))ᴴ := by
      calc (permTensorOp n d σ)ᴴ *
              (tensorPowMat n (R.ρ g) * X * (tensorPowMat n (R.ρ g))ᴴ)
          = ((permTensorOp n d σ)ᴴ * tensorPowMat n (R.ρ g)) * X *
              (tensorPowMat n (R.ρ g))ᴴ := by simp only [Matrix.mul_assoc]
        _ = (tensorPowMat n (R.ρ g) * (permTensorOp n d σ)ᴴ) * X *
              (tensorPowMat n (R.ρ g))ᴴ := by rw [hcomm]
        _ = (tensorPowMat n (R.ρ g) * ((permTensorOp n d σ)ᴴ * X)) *
              (tensorPowMat n (R.ρ g))ᴴ := by simp only [Matrix.mul_assoc]
    have hunit :
        (tensorPowMat n (R.ρ g))ᴴ * tensorPowMat n (R.ρ g) = 1 := by
      rw [tensorPowMat_conjTranspose, ← tensorPowMat_mul,
        R.ρ_conjTranspose_mul g, tensorPowMat_one]
    rw [hassoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hunit, Matrix.one_mul]
  have hint_outer : ∀ i : Idx n d,
      (∑ k : Idx n d, (permTensorOp n d σ)ᴴ i k *
          ∫ g : G, (tensorPowMat n (R.ρ g) * X * (tensorPowMat n (R.ρ g))ᴴ) k i
            ∂(Aperanton.probHaar G)) =
        ∫ g : G, (∑ k : Idx n d, (permTensorOp n d σ)ᴴ i k *
            (tensorPowMat n (R.ρ g) * X * (tensorPowMat n (R.ρ g))ᴴ) k i)
          ∂(Aperanton.probHaar G) := by
    intro i
    symm
    rw [MeasureTheory.integral_finsetSum Finset.univ fun k _ ↦
      (Aperanton.continuous_integrable_probHaar
        (continuous_tensor_sandwich_entry R n X k i)).const_mul _]
    exact Finset.sum_congr rfl fun k _ ↦ MeasureTheory.integral_const_mul _ _
  calc ((permTensorOp n d σ)ᴴ * haarTensorTwirl R n X).trace
      = ∑ i : Idx n d, ∑ k : Idx n d,
          (permTensorOp n d σ)ᴴ i k *
            ∫ g : G, (tensorPowMat n (R.ρ g) * X * (tensorPowMat n (R.ρ g))ᴴ) k i
              ∂(Aperanton.probHaar G) := rfl
    _ = ∑ i : Idx n d,
          ∫ g : G, (∑ k : Idx n d, (permTensorOp n d σ)ᴴ i k *
            (tensorPowMat n (R.ρ g) * X * (tensorPowMat n (R.ρ g))ᴴ) k i)
              ∂(Aperanton.probHaar G) :=
        Finset.sum_congr rfl fun i _ ↦ hint_outer i
    _ = ∫ g : G, (∑ i : Idx n d, ∑ k : Idx n d,
          (permTensorOp n d σ)ᴴ i k *
            (tensorPowMat n (R.ρ g) * X * (tensorPowMat n (R.ρ g))ᴴ) k i)
              ∂(Aperanton.probHaar G) :=
        (MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦
          MeasureTheory.integrable_finsetSum _ fun k _ ↦
            (Aperanton.continuous_integrable_probHaar
              (continuous_tensor_sandwich_entry R n X k i)).const_mul _).symm
    _ = ∫ _ : G, ((permTensorOp n d σ)ᴴ * X).trace ∂(Aperanton.probHaar G) :=
        MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpointwise)
    _ = ((permTensorOp n d σ)ᴴ * X).trace := by simp

/-- **Exact `WgCert4D` → Compact-Haar Unitary Monomial Integral Theorem (`wgCert_haar_monomial_bridge`)**:
    Whenever `c : WgCert4D` passes `c.check = true` at `c.d = (d : ℚ)` and the Haar twirl of
    `tensorMatUnit j j'` lies in `span_ℂ {P_{σ_β}}` (Schur–Weyl commutant condition), the Haar
    monomial integral equals the certified rational Weingarten sum. -/
theorem wgCert_haar_monomial_bridge
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : Aperanton.ContUnitaryRep G d)
    (c : WgCert4D) (hcheck : c.check = true) (hd : c.d = (d : ℚ))
    (i i' j j' : Idx c.n d)
    (hspan : ∃ coeff : Fin c.size → ℂ,
      haarTensorTwirl R c.n (tensorMatUnit j j') =
        ∑ β : Fin c.size, coeff β • permTensorOp c.n d (permAt c.n β)) :
    ∫ g : G, (∏ r : Fin c.n, R.ρ g (i r) (j r)) *
        (∏ r : Fin c.n, conj (R.ρ g (i' r) (j' r))) ∂(Aperanton.probHaar G) =
      ∑ α : Fin c.size, ∑ β : Fin c.size,
        if i' = i ∘ ⇑(permAt c.n α) ∧ j' = j ∘ ⇑(permAt c.n β) then
          entryC c.W α.1 β.1
        else 0 := by
  rcases hspan with ⟨coeff, htwirl⟩
  let E : Fin c.size → (Matrix (Idx c.n d) (Idx c.n d) ℂ →ₗ[ℂ] ℂ) := fun τ ↦
    { toFun := fun Y ↦ ((permTensorOp c.n d (permAt c.n τ))ᴴ * Y).trace
      map_add' := fun Y₁ Y₂ ↦ by rw [mul_add, Matrix.trace_add]
      map_smul' := fun z Y ↦ by simp [Matrix.trace_smul] }
  have hgram : ∀ τ ρ : Fin c.size,
      E τ (permTensorOp c.n d (permAt c.n ρ)) =
        entryC (wgGram c.n c.d) τ.1 ρ.1 := by
    intro τ ρ
    rw [hd]
    exact (gram_entry_eq_frobInner_permTensorOp c.n d τ ρ).symm
  have hcoeff : ∀ α : Fin c.size,
      coeff α = ∑ β : Fin c.size,
        entryC c.W α.1 β.1 * (if j' = j ∘ ⇑(permAt c.n β) then 1 else 0) := by
    intro α
    rw [wgCert_contraction_projection c hcheck
      (fun ρ ↦ permTensorOp c.n d (permAt c.n ρ)) E hgram
      (haarTensorTwirl R c.n (tensorMatUnit j j')) coeff htwirl α]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    change entryC c.W α.1 β.1 *
        ((permTensorOp c.n d (permAt c.n β))ᴴ *
          haarTensorTwirl R c.n (tensorMatUnit j j')).trace = _
    rw [haarTensorTwirl_frobInner_permTensorOp, frobInner_permTensorOp_matUnit]
  have hint_eq :
      (∫ g : G, (∏ r : Fin c.n, R.ρ g (i r) (j r)) *
          (∏ r : Fin c.n, conj (R.ρ g (i' r) (j' r))) ∂(Aperanton.probHaar G)) =
        haarTensorTwirl R c.n (tensorMatUnit j j') i i' := by
    simp only [haarTensorTwirl]
    dsimp only [Matrix.of_apply]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
    exact (sandwich_tensorMatUnit_apply (R.ρ g) i i' j j').symm
  rw [hint_eq, htwirl]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, permTensorOp, Matrix.of_apply]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [hcoeff α, Finset.sum_mul]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  by_cases hi' : i' = i ∘ ⇑(permAt c.n α) <;> by_cases hj' : j' = j ∘ ⇑(permAt c.n β) <;>
    simp [hi', hj']

/-! ## Section 6. Concrete Kernel-Checked Certificates at `n = 1, 2, 3`, Welds, & Controls (`WG5`) -/

/-- Dimension-independent integer cycle-count matrix `(wgCycles n (wgCompP (wgInvP n σ) τ))`. -/
def cycleMat (n : ℕ) : WgLMat ℕ :=
  (wgPerms n).map fun σ ↦ (wgPerms n).map fun τ ↦ wgCycles n (wgCompP (wgInvP n σ) τ)

theorem entry_gram_eq_pow_cycleMat (n : ℕ) (d : ℚ)
    (i j : Fin (wgPerms n).length) :
    wgEntry (wgGram n d) i.1 j.1 = d ^ ((cycleMat n).getD i.1 []).getD j.1 0 := by
  unfold wgEntry wgGram cycleMat
  have hr1 : i.1 < ((wgPerms n).map fun σ ↦
      (wgPerms n).map fun τ ↦ d ^ wgCycles n (wgCompP (wgInvP n σ) τ)).length := by simp [i.2]
  have hr2 : i.1 < ((wgPerms n).map fun σ ↦
      (wgPerms n).map fun τ ↦ wgCycles n (wgCompP (wgInvP n σ) τ)).length := by simp [i.2]
  rw [list_getD_eq_getElem _ [] i.1 hr1, list_getD_eq_getElem _ [] i.1 hr2]
  simp only [List.getElem_map]
  have hc1 : j.1 < ((wgPerms n).map fun τ ↦
      d ^ wgCycles n (wgCompP (wgInvP n ((wgPerms n)[i.1]'i.2)) τ)).length := by simp [j.2]
  have hc2 : j.1 < ((wgPerms n).map fun τ ↦
      wgCycles n (wgCompP (wgInvP n ((wgPerms n)[i.1]'i.2)) τ)).length := by simp [j.2]
  rw [list_getD_eq_getElem _ 0 j.1 hc1, list_getD_eq_getElem _ 0 j.1 hc2]
  simp

theorem cycleMat_one_eq : cycleMat 1 = [[1]] := by decide +kernel

theorem cycleMat_two_eq : cycleMat 2 = [[2, 1], [1, 2]] := by decide +kernel

theorem cycleMat_three_eq :
    cycleMat 3 = [[3, 2, 1, 2, 1, 2],
                  [2, 3, 2, 1, 2, 1],
                  [1, 2, 3, 2, 1, 2],
                  [2, 1, 2, 3, 2, 1],
                  [1, 2, 1, 2, 3, 2],
                  [2, 1, 2, 1, 2, 3]] := by decide +kernel

/-- Rational `n = 1` Weingarten certificate `W = [[1 / d]]` for arbitrary `d : ℚ`. -/
def wgCert_n1 (d : ℚ) : WgCert4D :=
  { n := 1, d := d, W := [[1 / d]] }

theorem wgCert_n1_su2_check : (wgCert_n1 2).check = true := by decide +kernel

theorem wgCert_n1_su3_check : (wgCert_n1 3).check = true := by decide +kernel

theorem wgCert_n1_general_sound {d : ℚ} (hd : d ≠ 0) :
    wgToMatrix (wgGram 1 d) 1 1 * wgToMatrix (wgCert_n1 d).W 1 1 = 1 := by
  have hG : wgToMatrix (wgGram 1 d) 1 1 = !![d] := by
    ext i j
    have hi : i.1 < (wgPerms 1).length := i.2
    have hj : j.1 < (wgPerms 1).length := j.2
    rw [wgToMatrix_apply, entry_gram_eq_pow_cycleMat 1 d ⟨i.1, hi⟩ ⟨j.1, hj⟩, cycleMat_one_eq]
    fin_cases i; fin_cases j; simp
  rw [hG]
  ext i j
  fin_cases i; fin_cases j
  simp [wgCert_n1, wgToMatrix_apply, wgEntry, Matrix.mul_apply, hd]

/-- **Unconditional `n = 1` Schur–Weingarten Haar Integral Bridge (`wgCert_n1_haar_unconditional`)**:
    Discharges `hspan` unconditionally for ANY Schur-irreducible `R : ContUnitaryRep G d` (`0 < d`)
    via `Aperanton.schur_self_matrix_coeff`. -/
theorem wgCert_n1_haar_unconditional
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (hd : 0 < d) (R : Aperanton.ContUnitaryRep G d) (hirr : R.IsSchurIrreducible)
    (c : WgCert4D) (hcheck : c.check = true) (hn : c.n = 1) (hdc : c.d = (d : ℚ))
    (i i' j j' : Idx c.n d) :
    ∫ g : G, (∏ r : Fin c.n, R.ρ g (i r) (j r)) *
        (∏ r : Fin c.n, conj (R.ρ g (i' r) (j' r))) ∂(Aperanton.probHaar G) =
      ∑ α : Fin c.size, ∑ β : Fin c.size,
        if i' = i ∘ ⇑(permAt c.n α) ∧ j' = j ∘ ⇑(permAt c.n β) then
          entryC c.W α.1 β.1
        else 0 := by
  cases c with
  | mk cn cd cW =>
    dsimp only at hn hdc
    subst hn
    refine wgCert_haar_monomial_bridge R ⟨1, cd, cW⟩ hcheck hdc i i' j j' ?_
    refine ⟨fun _ ↦ if j 0 = j' 0 then (1 : ℂ) / (d : ℂ) else 0, ?_⟩
    ext p q
    simp only [haarTensorTwirl, Matrix.of_apply, sandwich_tensorMatUnit_apply,
      Fin.prod_univ_one]
    rw [Aperanton.schur_self_matrix_coeff hd R hirr (p 0) (j 0) (q 0) (j' 0)]
    change (if p 0 = q 0 ∧ j 0 = j' 0 then (1 : ℂ) / (d : ℂ) else 0) =
      (∑ β : Fin 1, (if j 0 = j' 0 then (1 : ℂ) / (d : ℂ) else 0) •
        permTensorOp 1 d (permAt 1 ⟨β.1, β.2⟩)) p q
    rw [Fin.sum_univ_one]
    have hp1 : ∀ α : Fin (wgPerms 1).length, permAt 1 α = 1 := fun _ ↦ Subsingleton.elim _ _
    rw [hp1, permTensorOp_one]
    have hpq : (p = q) ↔ (p 0 = q 0) := by
      constructor
      · intro h; rw [h]
      · intro h; funext r; fin_cases r; exact h
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, hpq]
    by_cases h1 : p 0 = q 0 <;> by_cases h2 : j 0 = j' 0 <;> simp [h1, h2]

/-- Rational `n = 2` Weingarten certificate `W_{S_2}(d)`. -/
def wgCert_n2 (d : ℚ) : WgCert4D :=
  { n := 2
    d := d
    W := [[1 / (d ^ 2 - 1), -1 / (d * (d ^ 2 - 1))],
          [-1 / (d * (d ^ 2 - 1)), 1 / (d ^ 2 - 1)]] }

theorem wgCert_n2_su2_check : (wgCert_n2 2).check = true := by decide +kernel

theorem wgCert_n2_su3_check : (wgCert_n2 3).check = true := by decide +kernel

/-- Exact reconciliation with `Aperanton.CompactLieWeingarten.weingartenInvS2`. -/
theorem wgCert_n2_eq_aperanton_weingartenInvS2 (d : ℚ) :
    wgToMatrix (wgCert_n2 d).W 2 2 = weingartenInvS2 d := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [wgCert_n2, weingartenInvS2, wgToMatrix_apply, wgEntry]

/-- Symbolic `n = 2` Weingarten inversion welded directly to `CompactLieWeingarten.weingartenGramS2_mul_inv`. -/
theorem wgCert_n2_general_sound {d : ℚ} (hd0 : d ≠ 0) (hd1 : d ^ 2 - 1 ≠ 0) :
    wgToMatrix (wgGram 2 d) 2 2 * wgToMatrix (wgCert_n2 d).W 2 2 = 1 := by
  have hgram : wgToMatrix (wgGram 2 d) 2 2 = weingartenGramS2 d := by
    ext i j
    have hi : i.1 < (wgPerms 2).length := i.2
    have hj : j.1 < (wgPerms 2).length := j.2
    rw [wgToMatrix_apply, entry_gram_eq_pow_cycleMat 2 d ⟨i.1, hi⟩ ⟨j.1, hj⟩, cycleMat_two_eq]
    fin_cases i <;> fin_cases j <;> simp [weingartenGramS2]
  rw [hgram, wgCert_n2_eq_aperanton_weingartenInvS2]
  exact weingartenGramS2_mul_inv hd0 hd1

/-- **Abelian `U(1)` (`d = 1, n = 2`) Sieve Control (`no_wgCert_n2_d1`)**:
    Because `det G_{S_2}(1) = 0`, NO rational `WgCert4D` passes `check = true` at `(n = 2, d = 1)`. -/
theorem no_wgCert_n2_d1 (W : WgLMat ℚ) : (WgCert4D.mk 2 1 W).check = false := by
  by_contra h
  have htrue : (WgCert4D.mk 2 1 W).check = true := by
    revert h; cases (WgCert4D.mk 2 1 W).check <;> simp
  have hmul := (WgCert4D.mk 2 1 W).sound htrue
  have hsz : (WgCert4D.mk 2 1 W).size = 2 := rfl
  rw [hsz] at hmul
  let v : Fin 2 → ℚ := ![-1, 1]
  have hv0 : Matrix.vecMul v (wgToMatrix (wgGram 2 1) 2 2) = 0 := by decide +kernel
  have hv1 : v = 0 := by
    calc v = Matrix.vecMul v 1 := (Matrix.vecMul_one v).symm
      _ = Matrix.vecMul v (wgToMatrix (wgGram 2 1) 2 2 * wgToMatrix W 2 2) := by rw [hmul]
      _ = Matrix.vecMul (Matrix.vecMul v (wgToMatrix (wgGram 2 1) 2 2)) (wgToMatrix W 2 2) :=
          (Matrix.vecMul_vecMul v _ _).symm
      _ = Matrix.vecMul 0 (wgToMatrix W 2 2) := by rw [hv0]
      _ = 0 := Matrix.zero_vecMul _
  have h0 : v 0 = -1 := rfl
  rw [hv1] at h0
  norm_num at h0

/-- Rational `n = 3` (`6 × 6`) Weingarten certificate `wgCert_n3 d` in the order of `wgPerms 3`. -/
def wgCert_n3 (d : ℚ) : WgCert4D :=
  let wid : ℚ := (d ^ 2 - 2) / (d * (d ^ 2 - 1) * (d ^ 2 - 4))
  let wtr : ℚ := -1 / ((d ^ 2 - 1) * (d ^ 2 - 4))
  let w3c : ℚ := 2 / (d * (d ^ 2 - 1) * (d ^ 2 - 4))
  { n := 3
    d := d
    W := [[wid, wtr, w3c, wtr, w3c, wtr],
          [wtr, wid, wtr, w3c, wtr, w3c],
          [w3c, wtr, wid, wtr, w3c, wtr],
          [wtr, w3c, wtr, wid, wtr, w3c],
          [w3c, wtr, w3c, wtr, wid, wtr],
          [wtr, w3c, wtr, w3c, wtr, wid]] }

/-- Kernel-verified `SU(3)` (`d = 3`) 3-link `S_3` Weingarten certificate (`7/120, -1/40, 1/60`). -/
theorem wgCert_n3_su3_check : (wgCert_n3 3).check = true := by decide +kernel

/-- Kernel-verified `SU(4)` (`d = 4`) 3-link `S_3` Weingarten certificate (`7/360, -1/180, 1/360`). -/
theorem wgCert_n3_su4_check : (wgCert_n3 4).check = true := by decide +kernel

/-- **Symbolic `n = 3` (`S_3`) Weingarten Inversion for All `d ∉ {-2, -1, 0, 1, 2}`**:
    `wgToMatrix (wgGram 3 d) 6 6 * wgToMatrix (wgCert_n3 d).W 6 6 = I_6`. -/
theorem wgCert_n3_general_sound {d : ℚ}
    (hd0 : d ≠ 0) (hd1 : d ^ 2 - 1 ≠ 0) (hd4 : d ^ 2 - 4 ≠ 0) :
    wgToMatrix (wgGram 3 d) 6 6 * wgToMatrix (wgCert_n3 d).W 6 6 = 1 := by
  set wid : ℚ := (d ^ 2 - 2) / (d * (d ^ 2 - 1) * (d ^ 2 - 4))
  set wtr : ℚ := -1 / ((d ^ 2 - 1) * (d ^ 2 - 4))
  set w3c : ℚ := 2 / (d * (d ^ 2 - 1) * (d ^ 2 - 4))
  have e_diag : d ^ 3 * wid + 3 * d ^ 2 * wtr + 2 * d * w3c = 1 := by
    dsimp only [wid, wtr, w3c]; field_simp [hd0, hd1, hd4]; ring
  have e_tr : d ^ 2 * wid + (d ^ 3 + 2 * d) * wtr + 2 * d ^ 2 * w3c = 0 := by
    dsimp only [wid, wtr, w3c]; field_simp [hd0, hd1, hd4]; ring
  have e_3c : d * wid + 3 * d ^ 2 * wtr + (d ^ 3 + d) * w3c = 0 := by
    dsimp only [wid, wtr, w3c]; field_simp [hd0, hd1, hd4]; ring
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [wgToMatrix_apply]
  have hGk : ∀ k : Fin 6,
      wgEntry (wgGram 3 d) i.1 k.1 = d ^ ((cycleMat 3).getD i.1 []).getD k.1 0 :=
    fun k ↦ entry_gram_eq_pow_cycleMat 3 d ⟨i.1, i.2⟩ ⟨k.1, k.2⟩
  have hWk : ∀ k : Fin 6,
      wgEntry (wgCert_n3 d).W k.1 j.1 =
        (([[wid, wtr, w3c, wtr, w3c, wtr],
           [wtr, wid, wtr, w3c, wtr, w3c],
           [w3c, wtr, wid, wtr, w3c, wtr],
           [wtr, w3c, wtr, wid, wtr, w3c],
           [w3c, wtr, w3c, wtr, wid, wtr],
           [wtr, w3c, wtr, w3c, wtr, wid]] : WgLMat ℚ).getD k.1 []).getD j.1 0 :=
    fun _ ↦ rfl
  simp only [hGk, hWk, cycleMat_three_eq]
  rw [Fin.sum_univ_six]
  generalize wid = a, wtr = b, w3c = c at e_diag e_tr e_3c ⊢
  fin_cases i <;> fin_cases j <;> (
    dsimp [List.getD]
    simp
    linarith [e_diag, e_tr, e_3c])

/-- **`SU(2)` (`n = 3, d = 2`) Schouten Antisymmetrizer Obstruction (`no_wgCert_n3_d2`)**:
    Because `⋀^3(ℂ^2) = 0`, `v_anti = ![-1, 1, -1, 1, -1, 1] ∈ ker G(3, 2)`, so NO invertible
    `WgCert4D` exists at `(n = 3, d = 2)`. -/
theorem gram3_d2_vecMul_antisym :
    Matrix.vecMul ![-1, 1, -1, 1, -1, 1] (wgToMatrix (wgGram 3 2) 6 6) = 0 := by
  decide +kernel

theorem no_wgCert_n3_d2 (W : WgLMat ℚ) : (WgCert4D.mk 3 2 W).check = false := by
  by_contra h
  have htrue : (WgCert4D.mk 3 2 W).check = true := by
    revert h; cases (WgCert4D.mk 3 2 W).check <;> simp
  have hmul := (WgCert4D.mk 3 2 W).sound htrue
  have hsz : (WgCert4D.mk 3 2 W).size = 6 := rfl
  rw [hsz] at hmul
  let v : Fin 6 → ℚ := ![-1, 1, -1, 1, -1, 1]
  have hv1 : v = 0 := by
    calc v = Matrix.vecMul v 1 := (Matrix.vecMul_one v).symm
      _ = Matrix.vecMul v (wgToMatrix (wgGram 3 2) 6 6 * wgToMatrix W 6 6) := by rw [hmul]
      _ = Matrix.vecMul (Matrix.vecMul v (wgToMatrix (wgGram 3 2) 6 6)) (wgToMatrix W 6 6) :=
          (Matrix.vecMul_vecMul v _ _).symm
      _ = Matrix.vecMul 0 (wgToMatrix W 6 6) := by rw [gram3_d2_vecMul_antisym]
      _ = 0 := Matrix.zero_vecMul _
  have h0 : v 0 = -1 := rfl
  rw [hv1] at h0
  norm_num at h0

/-- **Exact `SU(2)` (`n = 3, d = 2`) Collins–Śniady Rational Moore–Penrose Pseudoinverse**:
    `W^+ = (1/24) P_triv + (1/6) P_std` (`17/144` diagonal, `1/144` transposition, `-7/144` 3-cycle). -/
def wgPseudo_n3_d2 : WgLMat ℚ :=
  let wp_id : ℚ := 17 / 144
  let wp_tr : ℚ := 1 / 144
  let wp_3c : ℚ := -7 / 144
  [[wp_id, wp_tr, wp_3c, wp_tr, wp_3c, wp_tr],
   [wp_tr, wp_id, wp_tr, wp_3c, wp_tr, wp_3c],
   [wp_3c, wp_tr, wp_id, wp_tr, wp_3c, wp_tr],
   [wp_tr, wp_3c, wp_tr, wp_id, wp_tr, wp_3c],
   [wp_3c, wp_tr, wp_3c, wp_tr, wp_id, wp_tr],
   [wp_tr, wp_3c, wp_tr, wp_3c, wp_tr, wp_id]]

def wgTransL (A : WgLMat ℚ) (m n : ℕ) : WgLMat ℚ :=
  (List.range n).map fun i ↦ (List.range m).map fun j ↦ wgEntry A j i

lemma wgToMatrix_transL (A : WgLMat ℚ) (m n : ℕ) :
    wgToMatrix (wgTransL A m n) n m = (wgToMatrix A m n)ᵀ := by
  ext i j
  simp only [wgToMatrix_apply, Matrix.transpose_apply, wgTransL, wgEntry]
  have hi : i.1 < ((List.range n).map fun r ↦ (List.range m).map fun c ↦ (A.getD c []).getD r 0).length := by
    simp [i.2]
  have hrow : ((List.range n).map fun r ↦ (List.range m).map fun c ↦ (A.getD c []).getD r 0).getD i.1 [] =
      (List.range m).map fun c ↦ (A.getD c []).getD i.1 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
      List.getElem_map, List.getElem_range]
  rw [hrow]
  have hj : j.1 < ((List.range m).map fun c ↦ (A.getD c []).getD i.1 0).length := by
    simp [j.2]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some,
    List.getElem_map, List.getElem_range]

theorem wgPseudo_n3_d2_penrose1_check :
    wgIsEq (wgMulL (wgMulL (wgGram 3 2) wgPseudo_n3_d2) (wgGram 3 2)) (wgGram 3 2) 6 6 = true := by
  decide +kernel

theorem wgPseudo_n3_d2_penrose2_check :
    wgIsEq (wgMulL (wgMulL wgPseudo_n3_d2 (wgGram 3 2)) wgPseudo_n3_d2) wgPseudo_n3_d2 6 6 = true := by
  decide +kernel

theorem wgPseudo_n3_d2_penrose3_check :
    wgIsEq (wgTransL (wgMulL (wgGram 3 2) wgPseudo_n3_d2) 6 6)
      (wgMulL (wgGram 3 2) wgPseudo_n3_d2) 6 6 = true := by
  decide +kernel

theorem wgPseudo_n3_d2_penrose4_check :
    wgIsEq (wgTransL (wgMulL wgPseudo_n3_d2 (wgGram 3 2)) 6 6)
      (wgMulL wgPseudo_n3_d2 (wgGram 3 2)) 6 6 = true := by
  decide +kernel

theorem wgPseudo_n3_d2_penrose1 :
    wgToMatrix (wgGram 3 2) 6 6 * wgToMatrix wgPseudo_n3_d2 6 6 * wgToMatrix (wgGram 3 2) 6 6 =
      wgToMatrix (wgGram 3 2) 6 6 := by
  have h1 := wgToMatrix_eq_of_isEq _ _ 6 6 wgPseudo_n3_d2_penrose1_check
  rw [wgToMatrix_mulL _ _ 6 6 6 (by decide), wgToMatrix_mulL _ _ 6 6 6 (by decide)] at h1
  exact h1

theorem wgPseudo_n3_d2_penrose2 :
    wgToMatrix wgPseudo_n3_d2 6 6 * wgToMatrix (wgGram 3 2) 6 6 * wgToMatrix wgPseudo_n3_d2 6 6 =
      wgToMatrix wgPseudo_n3_d2 6 6 := by
  have h2 := wgToMatrix_eq_of_isEq _ _ 6 6 wgPseudo_n3_d2_penrose2_check
  rw [wgToMatrix_mulL _ _ 6 6 6 (by decide), wgToMatrix_mulL _ _ 6 6 6 (by decide)] at h2
  exact h2

theorem wgPseudo_n3_d2_penrose3 :
    (wgToMatrix (wgGram 3 2) 6 6 * wgToMatrix wgPseudo_n3_d2 6 6)ᵀ =
      wgToMatrix (wgGram 3 2) 6 6 * wgToMatrix wgPseudo_n3_d2 6 6 := by
  have h3 := wgToMatrix_eq_of_isEq _ _ 6 6 wgPseudo_n3_d2_penrose3_check
  rw [wgToMatrix_transL, wgToMatrix_mulL _ _ 6 6 6 (by decide)] at h3
  exact h3

theorem wgPseudo_n3_d2_penrose4 :
    (wgToMatrix wgPseudo_n3_d2 6 6 * wgToMatrix (wgGram 3 2) 6 6)ᵀ =
      wgToMatrix wgPseudo_n3_d2 6 6 * wgToMatrix (wgGram 3 2) 6 6 := by
  have h4 := wgToMatrix_eq_of_isEq _ _ 6 6 wgPseudo_n3_d2_penrose4_check
  rw [wgToMatrix_transL, wgToMatrix_mulL _ _ 6 6 6 (by decide)] at h4
  exact h4

theorem wgPseudo_n3_d2_penrose3_hermitian :
    ((wgToMatrix (wgGram 3 2) 6 6).map (Rat.cast : ℚ → ℂ) *
      (wgToMatrix wgPseudo_n3_d2 6 6).map (Rat.cast : ℚ → ℂ))ᴴ =
      (wgToMatrix (wgGram 3 2) 6 6).map (Rat.cast : ℚ → ℂ) *
        (wgToMatrix wgPseudo_n3_d2 6 6).map (Rat.cast : ℚ → ℂ) := by
  have hmul : (wgToMatrix (wgGram 3 2) 6 6).map (Rat.cast : ℚ → ℂ) *
      (wgToMatrix wgPseudo_n3_d2 6 6).map (Rat.cast : ℚ → ℂ) =
      (wgToMatrix (wgGram 3 2) 6 6 * wgToMatrix wgPseudo_n3_d2 6 6).map (Rat.cast : ℚ → ℂ) := by
    ext i j; simp [Matrix.mul_apply]
  rw [hmul]
  ext i j
  have hsym := congrFun (congrFun wgPseudo_n3_d2_penrose3 i) j
  simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Matrix.transpose_apply] at hsym ⊢
  rw [hsym, Complex.star_def, map_ratCast]

theorem wgPseudo_n3_d2_penrose4_hermitian :
    ((wgToMatrix wgPseudo_n3_d2 6 6).map (Rat.cast : ℚ → ℂ) *
      (wgToMatrix (wgGram 3 2) 6 6).map (Rat.cast : ℚ → ℂ))ᴴ =
      (wgToMatrix wgPseudo_n3_d2 6 6).map (Rat.cast : ℚ → ℂ) *
        (wgToMatrix (wgGram 3 2) 6 6).map (Rat.cast : ℚ → ℂ) := by
  have hmul : (wgToMatrix wgPseudo_n3_d2 6 6).map (Rat.cast : ℚ → ℂ) *
      (wgToMatrix (wgGram 3 2) 6 6).map (Rat.cast : ℚ → ℂ) =
      (wgToMatrix wgPseudo_n3_d2 6 6 * wgToMatrix (wgGram 3 2) 6 6).map (Rat.cast : ℚ → ℂ) := by
    ext i j; simp [Matrix.mul_apply]
  rw [hmul]
  ext i j
  have hsym := congrFun (congrFun wgPseudo_n3_d2_penrose4 i) j
  simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Matrix.transpose_apply] at hsym ⊢
  rw [hsym, Complex.star_def, map_ratCast]

end

end Aperanton.WeingartenHaarBridge4D

#print axioms Aperanton.WeingartenHaarBridge4D.wgCert_left_inverse
#print axioms Aperanton.WeingartenHaarBridge4D.wgCert_sum_mul_gram
#print axioms Aperanton.WeingartenHaarBridge4D.wgCert_sum_gram_mul
#print axioms Aperanton.WeingartenHaarBridge4D.wgCert_sum_mul_gram_complex
#print axioms Aperanton.WeingartenHaarBridge4D.tensor_delta_sum_eq_pow_cycles
#print axioms Aperanton.WeingartenHaarBridge4D.cycles_permToList_eq_permCycles
#print axioms Aperanton.WeingartenHaarBridge4D.length_wgPerms
#print axioms Aperanton.WeingartenHaarBridge4D.gram_entry_eq_pow_permCycles
#print axioms Aperanton.WeingartenHaarBridge4D.trace_permTensorOp
#print axioms Aperanton.WeingartenHaarBridge4D.frobInner_permTensorOp
#print axioms Aperanton.WeingartenHaarBridge4D.gram_entry_eq_frobInner_permTensorOp
#print axioms Aperanton.WeingartenHaarBridge4D.tensorPowMat_comm_permTensorOp
#print axioms Aperanton.WeingartenHaarBridge4D.wgCert_contraction_projection
#print axioms Aperanton.WeingartenHaarBridge4D.haarTensorTwirl_frobInner_permTensorOp
#print axioms Aperanton.WeingartenHaarBridge4D.wgCert_haar_monomial_bridge
#print axioms Aperanton.WeingartenHaarBridge4D.wgCert_n1_haar_unconditional
#print axioms Aperanton.WeingartenHaarBridge4D.wgCert_n1_su2_check
#print axioms Aperanton.WeingartenHaarBridge4D.wgCert_n1_su3_check
#print axioms Aperanton.WeingartenHaarBridge4D.wgCert_n1_general_sound
#print axioms Aperanton.WeingartenHaarBridge4D.wgCert_n2_su2_check
#print axioms Aperanton.WeingartenHaarBridge4D.wgCert_n2_su3_check
#print axioms Aperanton.WeingartenHaarBridge4D.wgCert_n2_eq_aperanton_weingartenInvS2
#print axioms Aperanton.WeingartenHaarBridge4D.wgCert_n2_general_sound
#print axioms Aperanton.WeingartenHaarBridge4D.no_wgCert_n2_d1
#print axioms Aperanton.WeingartenHaarBridge4D.wgCert_n3_su3_check
#print axioms Aperanton.WeingartenHaarBridge4D.wgCert_n3_su4_check
#print axioms Aperanton.WeingartenHaarBridge4D.wgCert_n3_general_sound
#print axioms Aperanton.WeingartenHaarBridge4D.no_wgCert_n3_d2
#print axioms Aperanton.WeingartenHaarBridge4D.wgPseudo_n3_d2_penrose1
#print axioms Aperanton.WeingartenHaarBridge4D.wgPseudo_n3_d2_penrose2
#print axioms Aperanton.WeingartenHaarBridge4D.wgPseudo_n3_d2_penrose3
#print axioms Aperanton.WeingartenHaarBridge4D.wgPseudo_n3_d2_penrose4
#print axioms Aperanton.WeingartenHaarBridge4D.wgPseudo_n3_d2_penrose3_hermitian
#print axioms Aperanton.WeingartenHaarBridge4D.wgPseudo_n3_d2_penrose4_hermitian
#print axioms Aperanton.WeingartenHaarBridge4D.wgToMatrix_apply
#print axioms Aperanton.WeingartenHaarBridge4D.wgToMatrix_mulL
#print axioms Aperanton.WeingartenHaarBridge4D.wgToMatrix_eq_one_of_isId
#print axioms Aperanton.WeingartenHaarBridge4D.wgToMatrix_eq_of_isEq
#print axioms Aperanton.WeingartenHaarBridge4D.exists_pow_eq_self_le
#print axioms Aperanton.WeingartenHaarBridge4D.mem_orbitFinset_self
#print axioms Aperanton.WeingartenHaarBridge4D.orbitFinset_nonempty
#print axioms Aperanton.WeingartenHaarBridge4D.mem_orbitFinset_pow
#print axioms Aperanton.WeingartenHaarBridge4D.mem_orbitFinset_iff
#print axioms Aperanton.WeingartenHaarBridge4D.orbitFinset_apply
#print axioms Aperanton.WeingartenHaarBridge4D.orbitRep_apply
#print axioms Aperanton.WeingartenHaarBridge4D.orbitRep_pow
#print axioms Aperanton.WeingartenHaarBridge4D.orbitRep_mem_orbitMins
#print axioms Aperanton.WeingartenHaarBridge4D.mem_orbitMins_iff_forall_le
#print axioms Aperanton.WeingartenHaarBridge4D.card_invariant_labelings
#print axioms Aperanton.WeingartenHaarBridge4D.length_permToList
#print axioms Aperanton.WeingartenHaarBridge4D.wgImg_permToList
#print axioms Aperanton.WeingartenHaarBridge4D.wgOrbitMin_permToList_iff
#print axioms Aperanton.WeingartenHaarBridge4D.mem_wgPerms_perm_range
#print axioms Aperanton.WeingartenHaarBridge4D.length_wgInsertions
#print axioms Aperanton.WeingartenHaarBridge4D.permOfRangePerm_apply_val
#print axioms Aperanton.WeingartenHaarBridge4D.wgCompP_invP_eq_permToList
#print axioms Aperanton.WeingartenHaarBridge4D.permTensorOp_one
#print axioms Aperanton.WeingartenHaarBridge4D.permTensorOp_mul
#print axioms Aperanton.WeingartenHaarBridge4D.permTensorOp_conjTranspose
#print axioms Aperanton.WeingartenHaarBridge4D.tensorPowMat_one
#print axioms Aperanton.WeingartenHaarBridge4D.tensorPowMat_mul
#print axioms Aperanton.WeingartenHaarBridge4D.tensorPowMat_conjTranspose
#print axioms Aperanton.WeingartenHaarBridge4D.frobInner_permTensorOp_matUnit
#print axioms Aperanton.WeingartenHaarBridge4D.sandwich_tensorMatUnit_apply
#print axioms Aperanton.WeingartenHaarBridge4D.entry_gram_eq_pow_cycleMat
#print axioms Aperanton.WeingartenHaarBridge4D.cycleMat_one_eq
#print axioms Aperanton.WeingartenHaarBridge4D.cycleMat_two_eq
#print axioms Aperanton.WeingartenHaarBridge4D.cycleMat_three_eq
#print axioms Aperanton.WeingartenHaarBridge4D.gram3_d2_vecMul_antisym
#print axioms Aperanton.WeingartenHaarBridge4D.wgPseudo_n3_d2_penrose1_check
#print axioms Aperanton.WeingartenHaarBridge4D.wgPseudo_n3_d2_penrose2_check
#print axioms Aperanton.WeingartenHaarBridge4D.wgPseudo_n3_d2_penrose3_check
#print axioms Aperanton.WeingartenHaarBridge4D.wgPseudo_n3_d2_penrose4_check
