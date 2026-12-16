/-
  Aperanton/PeriodIndependence.lean

  THE VECTOR OF `X^m - 1`, THE PERIOD VECTORS OF THE CUSP FORMS OF WEIGHT `m + 2` AND LEVEL ONE, AND THEIR
  CONJUGATES ARE INDEPENDENT.  NO INTEGRAL OVER A FUNDAMENTAL DOMAIN IS USED.

  Page: DOCS/III-THE-LANGLANDS-KERNEL-THE-HECKE-ALGEBRA-AT-A-PRIME-THE-SATAKE-TRANSFORM-IN-RANK-ONE-AND-THE-CENTRE-DUALITY.md,
  section 71, items PI1 to PI4 (the node N5 of the route of 63.3), staked at a09cf2de70 before this file
  existed.  Seat bb5b99c7, 2026-11-17.

  WHAT THIS FILE PROVES.
    PI1  `exists_common_eigenvector`: over an algebraically closed field, a family of endomorphisms that
         commute two by two has a common eigenvector in every subspace of finite dimension, not zero, that each
         of them sends into itself.
    PI2  `heckeMF_comm`: the Hecke operators of two primes commute on the modular forms of level one.
    PI3  `periodVec_e0C_independent`: for `m` even, `m ≥ 1`, a cusp form `g` of weight `m + 2` and `c : ℂ` with
         `periodVec g + c • e0C m = 0` have `g = 0` and `c = 0`.
    PI4  `periodVec_independent`: for `m` even, `m ≥ 1`, cusp forms `f`, `g` of weight `m + 2` and `c : ℂ` with
         `periodVec f + conjVec (periodVec g) + c • e0C m = 0` have `f = 0`, `g = 0`, `c = 0`.

  HOW.  Two subspaces of the cusp forms, each stable under every `T_p` (`periodVec_heckeMF`,
  `pzTtilde_mulVec_e0C`, and a rational matrix commutes with the conjugation of the coordinates), each emptied
  by one common eigenvector.  `layerOne m`: the `g` with `periodVec g + c • e0C m = 0` for some `c`; at an
  eigenvector the coefficient of index 1 is `2πi` times a Dirichlet series that does not vanish
  (`periodVec_top`, `dirichletVal_ne_zero`).  `layerTwo m`: the `f` with a partner `(g, c)`; at an eigenvector
  `f` the difference of two relations and `layerOne m = ⊥` give the partner the conjugate eigenvalues, and the
  coefficients of index 1 and 2 with `dirichletVal_conj_eigen` give `coeffSeq f 1 = 0`, against
  `coeffSeq_one_ne_zero`.  The two layers ask `m > 6`; below the weight 12 there is no cusp form.

  NOT IN THIS FILE: the trace of `symMat m`, the dimension of the period space, the trace formula.

  Textbook mathematics (Eichler 1957, Shimura 1959; the argument by a common eigenvector and two values of the
  Dirichlet series in the place of the Petersson product is this seat's), W = 0 for the statement.
-/
module

public import Mathlib
public import Aperanton.HeckePeriodEquivariance
public import Aperanton.HeckeEigenNonvanishing

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false

@[expose] public section

namespace Aperanton.PeriodIndependence

open Finset Filter Set Topology UpperHalfPlane ModularForm
open scoped MatrixGroups ComplexConjugate
open Aperanton.HeckeSatake Aperanton.HeckeLevelOne Aperanton.DiscriminantEigen
open Aperanton.PopaZagierCones
open Aperanton.EichlerPeriodWeightK Aperanton.SymmetricPowerAction
  Aperanton.HeckePeriodEquivariance Aperanton.HeckeEigenNonvanishing

noncomputable section

/-! ### A. PI1: a common eigenvector -/

section CommonEigenvector

variable {K : Type*} [Field K] [IsAlgClosed K] {V : Type*} [AddCommGroup V] [Module K V]
  {ι : Type*}

theorem exists_common_eigenvector_aux (T : ι → Module.End K V)
    (hcomm : ∀ i j, Commute (T i) (T j)) :
    ∀ (n : ℕ) (N : Submodule K V) [FiniteDimensional K N], Module.finrank K N = n → N ≠ ⊥ →
      (∀ i, ∀ v ∈ N, T i v ∈ N) → ∃ v ∈ N, v ≠ 0 ∧ ∀ i, ∃ μ : K, T i v = μ • v := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro N _ hn hN hstab
    by_cases hsc : ∀ i, ∃ μ : K, ∀ v ∈ N, T i v = μ • v
    · obtain ⟨v, hvN, hv0⟩ := (Submodule.ne_bot_iff N).mp hN
      exact ⟨v, hvN, hv0, fun i ↦ (hsc i).imp fun μ hμ ↦ hμ v hvN⟩
    · push Not at hsc
      obtain ⟨i₀, hi₀⟩ := hsc
      have hnt : Nontrivial N := Submodule.nontrivial_iff_ne_bot.mpr hN
      obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue ((T i₀).restrict (hstab i₀))
      obtain ⟨w, hw⟩ := hμ.exists_hasEigenvector
      have hw1 : T i₀ (w : V) = μ • (w : V) := by
        have h := congrArg (Subtype.val) hw.apply_eq_smul
        rw [LinearMap.coe_restrict_apply] at h
        exact h
      have hw0 : (w : V) ≠ 0 := fun h ↦ hw.2 (Subtype.ext h)
      have hN'le : N ⊓ Module.End.eigenspace (T i₀) μ ≤ N := inf_le_left
      have hN'ne : N ⊓ Module.End.eigenspace (T i₀) μ ≠ ⊥ := by
        refine (Submodule.ne_bot_iff _).mpr ⟨w, ⟨w.2, ?_⟩, hw0⟩
        exact Module.End.mem_eigenspace_iff.mpr hw1
      have hN'lt : N ⊓ Module.End.eigenspace (T i₀) μ < N := by
        refine lt_of_le_of_ne hN'le fun heq ↦ ?_
        obtain ⟨v, hvN, hv⟩ := hi₀ μ
        have hv' : v ∈ N ⊓ Module.End.eigenspace (T i₀) μ := by
          rw [heq]
          exact hvN
        exact hv (Module.End.mem_eigenspace_iff.mp hv'.2)
      have hfd : FiniteDimensional K ↥(N ⊓ Module.End.eigenspace (T i₀) μ) :=
        Submodule.finiteDimensional_of_le hN'le
      have hrank := Submodule.finrank_lt_finrank_of_lt hN'lt
      rw [hn] at hrank
      have hstab' : ∀ i, ∀ v ∈ N ⊓ Module.End.eigenspace (T i₀) μ,
          T i v ∈ N ⊓ Module.End.eigenspace (T i₀) μ := by
        intro i v hv
        refine ⟨hstab i v hv.1, Module.End.mem_eigenspace_iff.mpr ?_⟩
        have hc := congrArg (fun A : Module.End K V ↦ A v) (hcomm i₀ i).eq
        change T i₀ (T i v) = T i (T i₀ v) at hc
        rw [hc, Module.End.mem_eigenspace_iff.mp hv.2, map_smul]
      obtain ⟨v, hv, hv0, heig⟩ :=
        ih _ hrank (N ⊓ Module.End.eigenspace (T i₀) μ) rfl hN'ne hstab'
      exact ⟨v, hv.1, hv0, heig⟩

/-- **PI1.** A family of endomorphisms that commute two by two has a common eigenvector in every subspace of
finite dimension, not zero, that each of them sends into itself. -/
theorem exists_common_eigenvector (T : ι → Module.End K V)
    (hcomm : ∀ i j, Commute (T i) (T j)) (N : Submodule K V) [FiniteDimensional K N]
    (hN : N ≠ ⊥) (hstab : ∀ i, ∀ v ∈ N, T i v ∈ N) :
    ∃ v ∈ N, v ≠ 0 ∧ ∀ i, ∃ μ : K, T i v = μ • v :=
  exists_common_eigenvector_aux T hcomm _ N rfl hN hstab

end CommonEigenvector

/-! ### B. PI2: the Hecke operators of two primes commute -/

theorem coeffSeq_heckeMF (p : ℕ) [Fact p.Prime] {k : ℤ} (f : ModularForm 𝒮ℒ k) :
    coeffSeq (heckeMF p k f) = heckeOp p ((p : ℂ) ^ (k - 1)) 1 (coeffSeq f) :=
  funext fun n ↦ qExpansion_heckeMF p k f n

/-- **PI2.** The Hecke operators of two primes commute on the modular forms of level one. -/
theorem heckeMF_comm (p q : ℕ) [hp : Fact p.Prime] [hq : Fact q.Prime] {k : ℤ}
    (f : ModularForm 𝒮ℒ k) :
    heckeMF p k (heckeMF q k f) = heckeMF q k (heckeMF p k f) := by
  have hc : Commute (heckeOp p ((p : ℂ) ^ (k - 1)) 1) (heckeOp q ((q : ℂ) ^ (k - 1)) 1) := by
    by_cases hpq : p = q
    · subst hpq
      exact heckeOp_commute hp.out.pos _ 1 1
    · exact heckeOp_commute_of_coprime ((Nat.coprime_primes hp.out hq.out).mpr hpq) _ _ 1 1
  have hcoef : coeffSeq (heckeMF p k (heckeMF q k f)) = coeffSeq (heckeMF q k (heckeMF p k f)) := by
    rw [coeffSeq_heckeMF, coeffSeq_heckeMF, coeffSeq_heckeMF, coeffSeq_heckeMF]
    exact congrArg (fun A : Module.End ℂ (ℕ → ℂ) ↦ A (coeffSeq f)) hc.eq
  apply ModularForm.qExpansion_injective one_pos one_mem_strictPeriods_SL
  show qExpansion 1 (heckeMF p k (heckeMF q k f)) = qExpansion 1 (heckeMF q k (heckeMF p k f))
  ext n
  exact congrFun hcoef n

/-! ### C. The conjugation of the coordinates -/

/-- The conjugate of a vector, coordinate by coordinate. -/
def conjVec {n : ℕ} (v : Fin n → ℂ) : Fin n → ℂ := fun j ↦ conj (v j)

theorem conjVec_add {n : ℕ} (v w : Fin n → ℂ) : conjVec (v + w) = conjVec v + conjVec w := by
  funext j
  simp [conjVec]

theorem conjVec_sub {n : ℕ} (v w : Fin n → ℂ) : conjVec (v - w) = conjVec v - conjVec w := by
  funext j
  simp [conjVec]

theorem conjVec_smul {n : ℕ} (a : ℂ) (v : Fin n → ℂ) : conjVec (a • v) = conj a • conjVec v := by
  funext j
  simp [conjVec]

theorem conjVec_zero {n : ℕ} : conjVec (0 : Fin n → ℂ) = 0 := by
  funext j
  simp [conjVec]

theorem conjVec_conjVec {n : ℕ} (v : Fin n → ℂ) : conjVec (conjVec v) = v := by
  funext j
  simp [conjVec]

theorem conjVec_e0C (m : ℕ) : conjVec (e0C m) = e0C m := by
  funext j
  unfold conjVec e0C
  split_ifs <;> simp

/-- A rational matrix commutes with the conjugation of the coordinates. -/
theorem matRpC_mulVec_conjVec (m : ℕ) (ξ : Rp) (v : Fin (m + 1) → ℂ) :
    (matRpC m ξ).mulVec (conjVec v) = conjVec ((matRpC m ξ).mulVec v) := by
  funext i
  simp only [conjVec, Matrix.mulVec, dotProduct, matRpC, Matrix.map_apply, map_sum, map_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [eq_ratCast, map_ratCast]

/-! ### D. Zero, differences, and the weights below twelve -/

section Small

theorem isCuspForm_zero' {k : ℤ} : IsCuspForm (0 : ModularForm 𝒮ℒ k) :=
  mem_cuspFormSubmodule_iff.mp (Submodule.zero_mem _)

variable {m : ℕ}

theorem periodVec_zero : periodVec (0 : ModularForm 𝒮ℒ ((m + 2 : ℕ) : ℤ)) = 0 := by
  have h := periodVec_smul (0 : ℂ) (0 : ModularForm 𝒮ℒ ((m + 2 : ℕ) : ℤ)) isCuspForm_zero'
  rw [zero_smul, zero_smul] at h
  exact h

theorem periodVec_sub (f g : ModularForm 𝒮ℒ ((m + 2 : ℕ) : ℤ)) (hf : IsCuspForm f)
    (hg : IsCuspForm g) : periodVec (f - g) = periodVec f - periodVec g := by
  have hneg : IsCuspForm ((-1 : ℂ) • g) := isCuspForm_smul (-1) hg
  have e : f - g = f + (-1 : ℂ) • g := by
    rw [neg_one_smul, sub_eq_add_neg]
  rw [e, periodVec_add f _ hf hneg, periodVec_smul (-1) g hg, neg_one_smul, sub_eq_add_neg]

/-- Below the weight twelve a cusp form of level one is zero. -/
theorem eq_zero_of_isCuspForm_of_lt_twelve {k : ℤ} (hk : k < 12) (f : ModularForm 𝒮ℒ k)
    (hf : IsCuspForm f) : f = 0 := by
  obtain ⟨g, hg⟩ := LinearMap.mem_range.mp hf
  have hg0 : g = 0 :=
    rank_zero_iff_forall_zero.mp (CuspForm.rank_eq_zero_of_weight_lt_twelve hk) g
  rw [← hg, hg0, map_zero]

theorem e0C_zero_index (hm1 : 1 ≤ m) : e0C m 0 = 1 := by
  unfold e0C
  have h0 : ((0 : Fin (m + 1)) : ℕ) ≠ m := by
    rw [Fin.val_zero]
    omega
  rw [ifNeg h0, Fin.val_zero, ifPos rfl, sub_zero]

theorem e0C_index_eq_zero {j : ℕ} (hj0 : j ≠ 0) (hjm : j ≠ m) (hj : j < m + 1) :
    e0C m ⟨j, hj⟩ = 0 := by
  unfold e0C
  rw [ifNeg hj0, ifNeg hjm, sub_zero]

/-- The constant of `periodVec_top` is not zero. -/
theorem topConst_ne_zero (M : ℕ) :
    -((-(2 * (Real.pi : ℂ) * Complex.I)) ^ M / (M.factorial : ℂ)) ≠ 0 := by
  have h2 : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  exact neg_ne_zero.mpr (div_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr h2))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero M)))

theorem topConst_one : -((-(2 * (Real.pi : ℂ) * Complex.I)) ^ 1 / ((Nat.factorial 1 : ℕ) : ℂ)) =
    2 * Real.pi * Complex.I := by
  simp

theorem topConst_two : -((-(2 * (Real.pi : ℂ) * Complex.I)) ^ 2 / ((Nat.factorial 2 : ℕ) : ℂ)) =
    2 * (Real.pi : ℂ) ^ 2 := by
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  rw [show Nat.factorial 2 = 2 from rfl]
  push_cast
  linear_combination (-2 * (Real.pi : ℂ) ^ 2) * hI

end Small

/-! ### E. The Hecke operators as a family, and the eigenvalues as a function -/

section Family

variable {m : ℕ}

/-- The Hecke operator of the prime `p`, as an endomorphism of the modular forms of weight `m + 2`. -/
def heckeEnd (m : ℕ) (p : Nat.Primes) : Module.End ℂ (ModularForm 𝒮ℒ ((m + 2 : ℕ) : ℤ)) :=
  haveI : Fact (p : ℕ).Prime := ⟨p.2⟩
  heckeMF (p : ℕ) ((m + 2 : ℕ) : ℤ)

theorem heckeEnd_commute (p q : Nat.Primes) : Commute (heckeEnd m p) (heckeEnd m q) := by
  have : Fact (p : ℕ).Prime := ⟨p.2⟩
  have : Fact (q : ℕ).Prime := ⟨q.2⟩
  exact LinearMap.ext fun f ↦ heckeMF_comm (p : ℕ) (q : ℕ) f

/-- A common eigenvector of the family has its eigenvalues as a function of the prime. -/
theorem exists_lam {f : ModularForm 𝒮ℒ ((m + 2 : ℕ) : ℤ)}
    (h : ∀ p : Nat.Primes, ∃ μ : ℂ, heckeEnd m p f = μ • f) :
    ∃ lam : ℕ → ℂ, ∀ (p : ℕ) [Fact p.Prime], heckeMF p ((m + 2 : ℕ) : ℤ) f = lam p • f := by
  choose μ hμ using h
  refine ⟨fun n ↦ if h : n.Prime then μ ⟨n, h⟩ else 0, fun p hp ↦ ?_⟩
  have h1 := hμ ⟨p, hp.out⟩
  show heckeMF p ((m + 2 : ℕ) : ℤ) f = (if h : p.Prime then μ ⟨p, h⟩ else 0) • f
  rw [dite_eq_left_of_eq_true (eq_true hp.out)]
  exact h1

end Family

/-! ### F. Layer one -/

section LayerOne

variable {m : ℕ}

/-- The cusp forms `g` with `periodVec g + c • e0C m = 0` for some `c`. -/
def layerOne (m : ℕ) : Submodule ℂ (ModularForm 𝒮ℒ ((m + 2 : ℕ) : ℤ)) where
  carrier := {g | IsCuspForm g ∧ ∃ c : ℂ, periodVec g + c • e0C m = 0}
  zero_mem' := ⟨isCuspForm_zero', 0, by rw [periodVec_zero, zero_smul, add_zero]⟩
  add_mem' := by
    rintro g₁ g₂ ⟨h₁, c₁, e₁⟩ ⟨h₂, c₂, e₂⟩
    refine ⟨isCuspForm_add h₁ h₂, c₁ + c₂, ?_⟩
    rw [periodVec_add g₁ g₂ h₁ h₂, add_smul, add_add_add_comm, e₁, e₂, add_zero]
  smul_mem' := by
    rintro a g ⟨h, c, e⟩
    refine ⟨isCuspForm_smul a h, a * c, ?_⟩
    rw [periodVec_smul a g h, mul_smul, ← smul_add, e, smul_zero]

theorem mem_layerOne {g : ModularForm 𝒮ℒ ((m + 2 : ℕ) : ℤ)} :
    g ∈ layerOne m ↔ IsCuspForm g ∧ ∃ c : ℂ, periodVec g + c • e0C m = 0 := Iff.rfl

theorem layerOne_stable (hm : Even m) (p : Nat.Primes) (g : ModularForm 𝒮ℒ ((m + 2 : ℕ) : ℤ))
    (hg : g ∈ layerOne m) : heckeEnd m p g ∈ layerOne m := by
  have : Fact (p : ℕ).Prime := ⟨p.2⟩
  obtain ⟨h, c, e⟩ := mem_layerOne.mp hg
  refine mem_layerOne.mpr ⟨heckeMF_isCuspForm (p : ℕ) _ h, c * (1 + ((p : ℕ) : ℂ) ^ (m + 1)), ?_⟩
  have h2 := congrArg (fun v ↦ (matRpC m (pzTtilde (p : ℕ))).mulVec v) e
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_zero] at h2
  rw [← periodVec_heckeMF hm (p : ℕ) g h, pzTtilde_mulVec_e0C m hm p.2, smul_smul] at h2
  exact h2

/-- Layer one is empty, for `m > 4`. -/
theorem layerOne_eq_bot (hm : Even m) (hm4 : 4 < m) : layerOne m = ⊥ := by
  by_contra hne
  obtain ⟨g, hgN, hg0, heig⟩ := exists_common_eigenvector (heckeEnd m) heckeEnd_commute
    (layerOne m) hne (fun p g hg ↦ layerOne_stable hm p g hg)
  obtain ⟨hcusp, c, e⟩ := mem_layerOne.mp hgN
  obtain ⟨lam, hlam⟩ := exists_lam heig
  have h1 := congrFun e ⟨1, by omega⟩
  rw [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, periodVec_top g hcusp 1 (by omega),
    e0C_index_eq_zero (m := m) one_ne_zero (by omega) (by omega), smul_zero, add_zero] at h1
  rcases mul_eq_zero.mp h1 with h | h
  · exact topConst_ne_zero 1 h
  · exact dirichletVal_ne_zero g hcusp hg0 hlam (m + 1 - 1) (by omega) h

end LayerOne

/-! ### G. Layer two -/

section LayerTwo

variable {m : ℕ}

/-- The relation `periodVec f + conjVec (periodVec g) + c • e0C m = 0`. -/
def Rel (m : ℕ) (f g : ModularForm 𝒮ℒ ((m + 2 : ℕ) : ℤ)) (c : ℂ) : Prop :=
  periodVec f + conjVec (periodVec g) + c • e0C m = 0

theorem rel_add {f₁ g₁ f₂ g₂ : ModularForm 𝒮ℒ ((m + 2 : ℕ) : ℤ)} {c₁ c₂ : ℂ}
    (hf₁ : IsCuspForm f₁) (hg₁ : IsCuspForm g₁) (hf₂ : IsCuspForm f₂) (hg₂ : IsCuspForm g₂)
    (h₁ : Rel m f₁ g₁ c₁) (h₂ : Rel m f₂ g₂ c₂) : Rel m (f₁ + f₂) (g₁ + g₂) (c₁ + c₂) := by
  unfold Rel at h₁ h₂ ⊢
  rw [periodVec_add f₁ f₂ hf₁ hf₂, periodVec_add g₁ g₂ hg₁ hg₂, conjVec_add, add_smul]
  have e : periodVec f₁ + periodVec f₂ + (conjVec (periodVec g₁) + conjVec (periodVec g₂)) +
      (c₁ • e0C m + c₂ • e0C m) =
      (periodVec f₁ + conjVec (periodVec g₁) + c₁ • e0C m) +
        (periodVec f₂ + conjVec (periodVec g₂) + c₂ • e0C m) := by
    abel
  rw [e, h₁, h₂, add_zero]

theorem rel_smul {f g : ModularForm 𝒮ℒ ((m + 2 : ℕ) : ℤ)} {c : ℂ} (a : ℂ)
    (hf : IsCuspForm f) (hg : IsCuspForm g) (h : Rel m f g c) :
    Rel m (a • f) (conj a • g) (a * c) := by
  unfold Rel at h ⊢
  rw [periodVec_smul a f hf, periodVec_smul (conj a) g hg, conjVec_smul, Complex.conj_conj,
    mul_smul, ← smul_add, ← smul_add, h, smul_zero]

theorem rel_hecke (hm : Even m) (p : ℕ) [hp : Fact p.Prime]
    {f g : ModularForm 𝒮ℒ ((m + 2 : ℕ) : ℤ)} {c : ℂ} (hf : IsCuspForm f) (hg : IsCuspForm g)
    (h : Rel m f g c) :
    Rel m (heckeMF p ((m + 2 : ℕ) : ℤ) f) (heckeMF p ((m + 2 : ℕ) : ℤ) g)
      (c * (1 + (p : ℂ) ^ (m + 1))) := by
  unfold Rel at h ⊢
  have h2 := congrArg (fun v ↦ (matRpC m (pzTtilde p)).mulVec v) h
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_zero] at h2
  rw [matRpC_mulVec_conjVec, ← periodVec_heckeMF hm p f hf, ← periodVec_heckeMF hm p g hg,
    pzTtilde_mulVec_e0C m hm hp.out, smul_smul] at h2
  exact h2

/-- The cusp forms `f` with a partner `(g, c)`: `periodVec f + conjVec (periodVec g) + c • e0C m = 0`. -/
def layerTwo (m : ℕ) : Submodule ℂ (ModularForm 𝒮ℒ ((m + 2 : ℕ) : ℤ)) where
  carrier := {f | IsCuspForm f ∧ ∃ g : ModularForm 𝒮ℒ ((m + 2 : ℕ) : ℤ), IsCuspForm g ∧
    ∃ c : ℂ, Rel m f g c}
  zero_mem' := by
    refine ⟨isCuspForm_zero', 0, isCuspForm_zero', 0, ?_⟩
    unfold Rel
    rw [periodVec_zero, conjVec_zero, zero_smul, add_zero, add_zero]
  add_mem' := by
    rintro f₁ f₂ ⟨hf₁, g₁, hg₁, c₁, h₁⟩ ⟨hf₂, g₂, hg₂, c₂, h₂⟩
    exact ⟨isCuspForm_add hf₁ hf₂, g₁ + g₂, isCuspForm_add hg₁ hg₂, c₁ + c₂,
      rel_add hf₁ hg₁ hf₂ hg₂ h₁ h₂⟩
  smul_mem' := by
    rintro a f ⟨hf, g, hg, c, h⟩
    exact ⟨isCuspForm_smul a hf, conj a • g, isCuspForm_smul (conj a) hg, a * c,
      rel_smul a hf hg h⟩

theorem mem_layerTwo {f : ModularForm 𝒮ℒ ((m + 2 : ℕ) : ℤ)} :
    f ∈ layerTwo m ↔ IsCuspForm f ∧ ∃ g : ModularForm 𝒮ℒ ((m + 2 : ℕ) : ℤ), IsCuspForm g ∧
      ∃ c : ℂ, Rel m f g c := Iff.rfl

theorem layerTwo_stable (hm : Even m) (p : Nat.Primes) (f : ModularForm 𝒮ℒ ((m + 2 : ℕ) : ℤ))
    (hf : f ∈ layerTwo m) : heckeEnd m p f ∈ layerTwo m := by
  have : Fact (p : ℕ).Prime := ⟨p.2⟩
  obtain ⟨hf, g, hg, c, h⟩ := mem_layerTwo.mp hf
  exact mem_layerTwo.mpr ⟨heckeMF_isCuspForm (p : ℕ) _ hf, heckeMF (p : ℕ) ((m + 2 : ℕ) : ℤ) g,
    heckeMF_isCuspForm (p : ℕ) _ hg, c * (1 + ((p : ℕ) : ℂ) ^ (m + 1)), rel_hecke hm (p : ℕ) hf hg h⟩

/-- The partner of an eigenform has the conjugate eigenvalues. -/
theorem partner_eigen (hm : Even m) (hm4 : 4 < m) {f g : ModularForm 𝒮ℒ ((m + 2 : ℕ) : ℤ)}
    {c : ℂ} (hf : IsCuspForm f) (hg : IsCuspForm g) (h : Rel m f g c) {lam : ℕ → ℂ}
    (hlam : ∀ (p : ℕ) [Fact p.Prime], heckeMF p ((m + 2 : ℕ) : ℤ) f = lam p • f)
    (p : ℕ) [hp : Fact p.Prime] :
    heckeMF p ((m + 2 : ℕ) : ℤ) g = conj (lam p) • g := by
  have r1 := rel_hecke hm p hf hg h
  have r2 := rel_smul (lam p) hf hg h
  unfold Rel at r1 r2
  rw [hlam p] at r1
  -- the difference of the two relations
  have hTg : IsCuspForm (heckeMF p ((m + 2 : ℕ) : ℤ) g) := heckeMF_isCuspForm p _ hg
  have hsg : IsCuspForm (conj (lam p) • g) := isCuspForm_smul _ hg
  have hd : conjVec (periodVec (heckeMF p ((m + 2 : ℕ) : ℤ) g - conj (lam p) • g)) +
      (c * (1 + (p : ℂ) ^ (m + 1)) - lam p * c) • e0C m = 0 := by
    rw [periodVec_sub _ _ hTg hsg, conjVec_sub, sub_smul]
    have e : conjVec (periodVec (heckeMF p ((m + 2 : ℕ) : ℤ) g)) -
        conjVec (periodVec (conj (lam p) • g)) +
        ((c * (1 + (p : ℂ) ^ (m + 1))) • e0C m - (lam p * c) • e0C m) =
        (periodVec (lam p • f) + conjVec (periodVec (heckeMF p ((m + 2 : ℕ) : ℤ) g)) +
          (c * (1 + (p : ℂ) ^ (m + 1))) • e0C m) -
        (periodVec (lam p • f) + conjVec (periodVec (conj (lam p) • g)) +
          (lam p * c) • e0C m) := by
      abel
    rw [e, r1, r2, sub_zero]
  -- conjugate it: a relation of layer one
  have hd2 := congrArg conjVec hd
  rw [conjVec_add, conjVec_conjVec, conjVec_smul, conjVec_e0C, conjVec_zero] at hd2
  have hmem : heckeMF p ((m + 2 : ℕ) : ℤ) g - conj (lam p) • g ∈ layerOne m :=
    mem_layerOne.mpr ⟨by
      have e : heckeMF p ((m + 2 : ℕ) : ℤ) g - conj (lam p) • g =
          heckeMF p ((m + 2 : ℕ) : ℤ) g + (-1 : ℂ) • (conj (lam p) • g) := by
        rw [neg_one_smul, sub_eq_add_neg]
      rw [e]
      exact isCuspForm_add hTg (isCuspForm_smul (-1) hsg), _, hd2⟩
  rw [layerOne_eq_bot hm hm4, Submodule.mem_bot] at hmem
  exact sub_eq_zero.mp hmem

/-- Layer two is empty, for `m > 6`. -/
theorem layerTwo_eq_bot (hm : Even m) (hm6 : 6 < m) : layerTwo m = ⊥ := by
  by_contra hne
  obtain ⟨f, hfN, hf0, heig⟩ := exists_common_eigenvector (heckeEnd m) heckeEnd_commute
    (layerTwo m) hne (fun p f hf ↦ layerTwo_stable hm p f hf)
  obtain ⟨hf, g, hg, c, h⟩ := mem_layerTwo.mp hfN
  obtain ⟨lam, hlam⟩ := exists_lam heig
  have hglam : ∀ (p : ℕ) [Fact p.Prime], heckeMF p ((m + 2 : ℕ) : ℤ) g = conj (lam p) • g :=
    fun p _ ↦ partner_eigen hm (by omega) hf hg h hlam p
  have ha : coeffSeq f 1 ≠ 0 := coeffSeq_one_ne_zero f hf hf0 hlam
  have hD1 : dirichletVal f (m + 1 - 1) ≠ 0 := dirichletVal_ne_zero f hf hf0 hlam _ (by omega)
  have hD2 : dirichletVal f (m + 1 - 2) ≠ 0 := dirichletVal_ne_zero f hf hf0 hlam _ (by omega)
  have hE1 := dirichletVal_conj_eigen f g hf hg hlam hglam (m + 1 - 1)
  have hE2 := dirichletVal_conj_eigen f g hf hg hlam hglam (m + 1 - 2)
  unfold Rel at h
  -- the coefficients of index 1 and 2
  have h1 := congrFun h ⟨1, by omega⟩
  have h2 := congrFun h ⟨2, by omega⟩
  rw [Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
    e0C_index_eq_zero (m := m) one_ne_zero (by omega) (by omega), smul_zero, add_zero] at h1
  rw [Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
    e0C_index_eq_zero (m := m) two_ne_zero (by omega) (by omega), smul_zero, add_zero] at h2
  change periodVec f ⟨1, by omega⟩ + conj (periodVec g ⟨1, by omega⟩) = 0 at h1
  change periodVec f ⟨2, by omega⟩ + conj (periodVec g ⟨2, by omega⟩) = 0 at h2
  rw [periodVec_top f hf 1 (by omega), periodVec_top g hg 1 (by omega), topConst_one, map_mul,
    map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat] at h1
  rw [periodVec_top f hf 2 (by omega), periodVec_top g hg 2 (by omega), topConst_two, map_mul,
    map_mul, map_pow, Complex.conj_ofReal, map_ofNat] at h2
  -- `ℓ_m(f) = conj ℓ_m(g)` and `ℓ_{m-1}(f) = -conj ℓ_{m-1}(g)`
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hpi2 : (2 * (Real.pi : ℂ) ^ 2) ≠ 0 :=
    mul_ne_zero two_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  have k1 : dirichletVal f (m + 1 - 1) = conj (dirichletVal g (m + 1 - 1)) := by
    have e : (2 * (Real.pi : ℂ) * Complex.I) *
        (dirichletVal f (m + 1 - 1) - conj (dirichletVal g (m + 1 - 1))) = 0 := by
      linear_combination h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left hpi)
  have k2 : dirichletVal f (m + 1 - 2) = -conj (dirichletVal g (m + 1 - 2)) := by
    have e : (2 * (Real.pi : ℂ) ^ 2) *
        (dirichletVal f (m + 1 - 2) + conj (dirichletVal g (m + 1 - 2))) = 0 := by
      linear_combination h2
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp e).resolve_left hpi2)
  -- the first coefficients
  have c1 : dirichletVal g (m + 1 - 1) = conj (dirichletVal f (m + 1 - 1)) := by
    rw [k1, Complex.conj_conj]
  have c2 : dirichletVal g (m + 1 - 2) = -conj (dirichletVal f (m + 1 - 2)) := by
    rw [k2, map_neg, Complex.conj_conj, neg_neg]
  rw [c1] at hE1
  rw [c2] at hE2
  have hcD1 : conj (dirichletVal f (m + 1 - 1)) ≠ 0 := (map_ne_zero _).mpr hD1
  have hcD2 : conj (dirichletVal f (m + 1 - 2)) ≠ 0 := (map_ne_zero _).mpr hD2
  have b1 : conj (coeffSeq f 1) = coeffSeq g 1 := by
    have e : conj (dirichletVal f (m + 1 - 1)) * (conj (coeffSeq f 1) - coeffSeq g 1) = 0 := by
      linear_combination hE1
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left hcD1)
  have b2 : conj (coeffSeq f 1) = -coeffSeq g 1 := by
    have e : conj (dirichletVal f (m + 1 - 2)) * (conj (coeffSeq f 1) + coeffSeq g 1) = 0 := by
      linear_combination -hE2
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp e).resolve_left hcD2)
  have hzero : conj (coeffSeq f 1) = 0 := by
    have e : (2 : ℂ) * conj (coeffSeq f 1) = 0 := by
      linear_combination b1 + b2
    exact (mul_eq_zero.mp e).resolve_left two_ne_zero
  exact ha ((map_eq_zero _).mp hzero)

end LayerTwo

/-! ### H. PI3 and PI4 -/

section Independence

variable {m : ℕ}

/-- **PI3.** For `m` even, `m ≥ 1`: a cusp form `g` of weight `m + 2` and `c` with
`periodVec g + c • e0C m = 0` are zero. -/
theorem periodVec_e0C_independent (hm : Even m) (hm1 : 1 ≤ m)
    (g : ModularForm 𝒮ℒ ((m + 2 : ℕ) : ℤ)) (hg : IsCuspForm g) (c : ℂ)
    (h : periodVec g + c • e0C m = 0) : g = 0 ∧ c = 0 := by
  have hg0 : g = 0 := by
    by_cases hk : m + 2 < 12
    · exact eq_zero_of_isCuspForm_of_lt_twelve (by exact_mod_cast hk) g hg
    · have hmem : g ∈ layerOne m := mem_layerOne.mpr ⟨hg, c, h⟩
      rw [layerOne_eq_bot hm (by omega), Submodule.mem_bot] at hmem
      exact hmem
  refine ⟨hg0, ?_⟩
  rw [hg0, periodVec_zero, zero_add] at h
  have h0 := congrFun h 0
  rw [Pi.smul_apply, Pi.zero_apply, e0C_zero_index hm1, smul_eq_mul, mul_one] at h0
  exact h0

/-- **PI4 (the independence).** For `m` even, `m ≥ 1`: cusp forms `f`, `g` of weight `m + 2` and `c` with
`periodVec f + conjVec (periodVec g) + c • e0C m = 0` are zero. -/
theorem periodVec_independent (hm : Even m) (hm1 : 1 ≤ m)
    (f g : ModularForm 𝒮ℒ ((m + 2 : ℕ) : ℤ)) (hf : IsCuspForm f) (hg : IsCuspForm g) (c : ℂ)
    (h : periodVec f + conjVec (periodVec g) + c • e0C m = 0) : f = 0 ∧ g = 0 ∧ c = 0 := by
  have hf0 : f = 0 := by
    by_cases hk : m + 2 < 12
    · exact eq_zero_of_isCuspForm_of_lt_twelve (by exact_mod_cast hk) f hf
    · have hmem : f ∈ layerTwo m := mem_layerTwo.mpr ⟨hf, g, hg, c, h⟩
      rw [layerTwo_eq_bot hm (by omega), Submodule.mem_bot] at hmem
      exact hmem
  rw [hf0, periodVec_zero, zero_add] at h
  have h2 := congrArg conjVec h
  rw [conjVec_add, conjVec_conjVec, conjVec_smul, conjVec_e0C, conjVec_zero] at h2
  obtain ⟨hg0, hc⟩ := periodVec_e0C_independent hm hm1 g hg (conj c) h2
  exact ⟨hf0, hg0, (map_eq_zero _).mp hc⟩

end Independence

end

end Aperanton.PeriodIndependence
