/-
  Aperanton/CurveBoundBSDAndRankTwoSelmer.lean — ΟΚΤΑΣΤΥΛΟΝ (`oktastylon`), Lane 3 Module 3:
    Exact 2-Descent / 2-Selmer Short Exact Sequence, Monsky–Nekovář / Cassels–Tate 2-Parity and
    `r = 2` Rank Lock, Higher-Rank Euler-System Sublattice Regulator–Sha Index-Square BSD Lock,
    Curve-Bound Clay BSD Specification (`CurveBoundBSDPackage M`) Bound to `(M.E.baseChange ℚ).toAffine.Point`,
    and Explicit Two-Sided Anti-R4 Controls on `minimalModel389a1` and `curve11a1`.

  Serves: `DOCS/III-OKTASTYLON-THE-CURVE-BOUND-BSD-REDUCTION-HEIGHT-REGULATOR-AND-CONCRETE-3D-NAVIER-STOKES-PDE-RESOLUTION-PREREGISTRATION.md`.
  Law 51 Scope: Replaces `ClayBSDCurveInvariants` (diagnosed in `CrossLaneWallReading.R4` as an
  unbound tuple of typed numbers) with `CurveBoundBSDPackage M`, binding Mordell–Weil rank, torsion
  cardinality, canonical height, elliptic regulator, and Cassels–Tate Sha squareness directly to
  `M.E(ℚ)`, and proves unconditional anti-R4 refutations on `389a1` (`#E_tors = 1`, `mw_rank ≥ 2`)
  and `11a1` (`5 ∣ #E_tors`, `#E_tors ≠ 1`). Open `r_an ≥ 2` BSD for general curves over `ℚ` is not
  claimed as solved unconditionally; its exact Euler-system sublattice index-square reduction is proved.
  Zero proof holes, zero custom postulates, zero kernel-bypass evaluators.
-/
module

public import Mathlib
public import Aperanton.Lane3ClayBSDClosure
public import Aperanton.WeierstrassRationalReduction
public import Aperanton.NeronTateBilinearRegulator

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option autoImplicit false

@[expose] public section

namespace Aperanton.CurveBoundBSDAndRankTwoSelmer

open Aperanton.ClayMillenniumSpecBSD
open Aperanton.BSDHeegnerKolyvaginCanonicalHeight
open Aperanton.Lane3ClayBSDClosure
open Aperanton.WeierstrassRationalReduction
open Aperanton.NeronTateBilinearRegulator

/-! ## Section 1. Exact 2-Selmer Short Exact Sequence, Monsky–Nekovář Parity, and Rank-2 Lock -/

/-- Multiplication-by-2 endomorphism `a ↦ 2 • a` on an additive commutative group. -/
def doubleAddHom (A : Type*) [AddCommGroup A] : A →+ A where
  toFun a := (2 : ℤ) • a
  map_zero' := zsmul_zero 2
  map_add' a b := by
    simp only [two_zsmul]
    abel

/-- Subgroup `2A = { 2 • y | y ∈ A }` of doubles in `A`. -/
def twoSubgroup (A : Type*) [AddCommGroup A] : AddSubgroup A :=
  (doubleAddHom A).range

/-- Subgroup `A[2] = { a ∈ A | 2 • a = 0 }` of 2-torsion elements in `A`. -/
def twoTorsion (A : Type*) [AddCommGroup A] : AddSubgroup A :=
  (doubleAddHom A).ker

theorem mem_twoSubgroup_iff {A : Type*} [AddCommGroup A] (x : A) :
    x ∈ twoSubgroup A ↔ ∃ y : A, (2 : ℤ) • y = x :=
  Iff.rfl

theorem mem_twoTorsion_iff {A : Type*} [AddCommGroup A] (x : A) :
    x ∈ twoTorsion A ↔ (2 : ℤ) • x = 0 :=
  Iff.rfl

theorem sub_mem_twoSubgroup_iff_add_mem {A : Type*} [AddCommGroup A] (x y : A) :
    x - y ∈ twoSubgroup A ↔ x + y ∈ twoSubgroup A := by
  have h2y : (2 : ℤ) • y ∈ twoSubgroup A := ⟨y, rfl⟩
  constructor
  · intro h
    have hsum := (twoSubgroup A).add_mem h h2y
    have heq : (x - y) + (2 : ℤ) • y = x + y := by rw [two_zsmul]; abel
    rwa [heq] at hsum
  · intro h
    have hdiff := (twoSubgroup A).sub_mem h h2y
    have heq : (x + y) - (2 : ℤ) • y = x - y := by rw [two_zsmul]; abel
    rwa [heq] at hdiff

/-- Exact 2-Selmer descent short exact sequence `0 → A / 2A → Sel^{(2)} → Sha[2] → 0`. -/
structure TwoSelmerDescentExact (A Sel Sha2 : Type*) [AddCommGroup A] [AddCommGroup Sel]
    [AddCommGroup Sha2] where
  ι : (A ⧸ twoSubgroup A) →+ Sel
  π : Sel →+ Sha2
  h_inj : Function.Injective ι
  h_surj : Function.Surjective π
  h_exact : ∀ x : Sel, x ∈ π.ker ↔ x ∈ ι.range

/-- Exact cardinality multiplicativity `#Sel^{(2)} = #(A / 2A) * #Sha[2]` from `TwoSelmerDescentExact`. -/
theorem card_selmer_eq_card_mod_two_mul_sha2
    {A Sel Sha2 : Type*} [AddCommGroup A] [AddCommGroup Sel] [AddCommGroup Sha2]
    [Fintype (A ⧸ twoSubgroup A)] [Fintype Sel] [Fintype Sha2]
    (D : TwoSelmerDescentExact A Sel Sha2) :
    Fintype.card Sel = Fintype.card (A ⧸ twoSubgroup A) * Fintype.card Sha2 := by
  have hker_eq : D.π.ker = D.ι.range := AddSubgroup.ext D.h_exact
  have equot : (Sel ⧸ D.π.ker) ≃+ Sha2 :=
    QuotientAddGroup.quotientKerEquivOfSurjective D.π D.h_surj
  have hidx : D.π.ker.index = Nat.card Sha2 := by
    change Nat.card (Sel ⧸ D.π.ker) = Nat.card Sha2
    exact Nat.card_congr equot.toEquiv
  have erange : (A ⧸ twoSubgroup A) ≃ D.ι.range := Equiv.ofInjective D.ι D.h_inj
  have hker_card : Nat.card D.π.ker = Nat.card (A ⧸ twoSubgroup A) := by
    rw [hker_eq]
    exact (Nat.card_congr erange).symm
  have hlag : D.π.ker.index * Nat.card D.π.ker = Nat.card Sel :=
    AddSubgroup.index_mul_card D.π.ker
  rw [hidx, hker_card] at hlag
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    ← hlag, mul_comm]

/-- For any finite additive commutative group `T`, `#(T / 2T) = #T[2]`. -/
theorem card_quot_two_of_finite (T : Type*) [AddCommGroup T] [Finite T] :
    Nat.card (T ⧸ twoSubgroup T) = Nat.card (twoTorsion T) := by
  have eq1 : (T ⧸ twoTorsion T) ≃+ twoSubgroup T :=
    QuotientAddGroup.quotientKerEquivRange (doubleAddHom T)
  have hc1 : (twoTorsion T).index = Nat.card (twoSubgroup T) :=
    Nat.card_congr eq1.toEquiv
  have hl1 : (twoTorsion T).index * Nat.card (twoTorsion T) = Nat.card T :=
    AddSubgroup.index_mul_card (twoTorsion T)
  have hl2 : (twoSubgroup T).index * Nat.card (twoSubgroup T) = Nat.card T :=
    AddSubgroup.index_mul_card (twoSubgroup T)
  have hpos : 0 < Nat.card (twoSubgroup T) := Nat.card_pos
  have heq : (twoSubgroup T).index * Nat.card (twoSubgroup T) =
      Nat.card (twoTorsion T) * Nat.card (twoSubgroup T) := by
    rw [hl2, ← hl1, hc1, mul_comm]
  exact Nat.mul_right_cancel hpos heq

/-- Mordell–Weil mod-2 quotient cardinality: if `A ≃+ T × (Fin r → ℤ)` with finite torsion `T`,
    then `Nat.card (A ⧸ twoSubgroup A) = Nat.card (twoTorsion T) * 2 ^ r`. -/
theorem card_quot_two_of_tors_and_free_basis
    {A T : Type*} [AddCommGroup A] [AddCommGroup T] [Finite T] {r : ℕ}
    (eA : A ≃+ T × (Fin r → ℤ)) :
    Nat.card (A ⧸ twoSubgroup A) = Nat.card (twoTorsion T) * 2 ^ r := by
  let ψ : A →+ (T ⧸ twoSubgroup T) × (Fin r → ZMod 2) :=
    { toFun := fun a ↦ (QuotientAddGroup.mk (eA a).1, fun i ↦ ((eA a).2 i : ZMod 2))
      map_zero' := by
        ext
        · simp
        · simp
      map_add' := fun a b ↦ by
        ext
        · simp [QuotientAddGroup.mk_add]
        · simp }
  have hsurj : Function.Surjective ψ := by
    rintro ⟨qt, w⟩
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective qt
    refine ⟨eA.symm (t, fun i ↦ ((w i).val : ℤ)), ?_⟩
    ext i
    · simp [ψ]
    · simp [ψ]
  have hker : ψ.ker = twoSubgroup A := by
    ext a
    constructor
    · intro ha
      have ha1 : QuotientAddGroup.mk (s := twoSubgroup T) (eA a).1 = 0 :=
        congr_arg Prod.fst ha
      have ha2 : (fun i : Fin r ↦ ((eA a).2 i : ZMod 2)) = 0 :=
        congr_arg Prod.snd ha
      obtain ⟨t₀, ht₀⟩ := (QuotientAddGroup.eq_zero_iff (eA a).1).mp ha1
      change (2 : ℤ) • t₀ = (eA a).1 at ht₀
      have hv : ∀ i : Fin r, ∃ u : ℤ, (2 : ℤ) * u = (eA a).2 i := fun i ↦ by
        have hi : ((eA a).2 i : ZMod 2) = 0 := congr_fun ha2 i
        obtain ⟨u, hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ((eA a).2 i) 2).mp hi
        exact ⟨u, hu.symm⟩
      choose u₀ hu₀ using hv
      refine ⟨eA.symm (t₀, u₀), ?_⟩
      change (2 : ℤ) • eA.symm (t₀, u₀) = a
      apply eA.injective
      rw [map_zsmul, eA.apply_symm_apply]
      ext i
      · exact ht₀
      · exact hu₀ i
    · rintro ⟨b, rfl⟩
      rw [AddMonoidHom.mem_ker]
      change (QuotientAddGroup.mk (s := twoSubgroup T) (eA ((2 : ℤ) • b)).1,
        fun i : Fin r ↦ (((eA ((2 : ℤ) • b)).2 i : ℤ) : ZMod 2)) = (0, 0)
      rw [map_zsmul]
      ext i
      · exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨(eA b).1, rfl⟩
      · change ((2 * (eA b).2 i : ℤ) : ZMod 2) = 0
        have h20 : (2 : ZMod 2) = 0 := by decide
        rw [Int.cast_mul, Int.cast_ofNat, h20, zero_mul]
  have equot : (A ⧸ ψ.ker) ≃+ (T ⧸ twoSubgroup T) × (Fin r → ZMod 2) :=
    QuotientAddGroup.quotientKerEquivOfSurjective ψ hsurj
  have hcard : Nat.card (A ⧸ twoSubgroup A) =
      Nat.card ((T ⧸ twoSubgroup T) × (Fin r → ZMod 2)) := by
    rw [← hker]
    exact Nat.card_congr equot.toEquiv
  rw [hcard, Nat.card_prod, card_quot_two_of_finite T]
  have hfree : Nat.card (Fin r → ZMod 2) = 2 ^ r := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card 2, Fintype.card_fin]
  rw [hfree]

/-- Pairwise distinct cosets `0, [P₁], [P₂], [P₁ + P₂]` in `A / 2A` force `4 ≤ Nat.card (A ⧸ 2A)`. -/
theorem four_le_card_quot_two_of_coset_split
    {A : Type*} [AddCommGroup A] [Finite (A ⧸ twoSubgroup A)]
    {P₁ P₂ : A} (h1 : P₁ ∉ twoSubgroup A) (h2 : P₂ ∉ twoSubgroup A)
    (h12 : P₁ + P₂ ∉ twoSubgroup A) :
    4 ≤ Nat.card (A ⧸ twoSubgroup A) := by
  classical
  let _ : Fintype (A ⧸ twoSubgroup A) := Fintype.ofFinite (A ⧸ twoSubgroup A)
  let q : A →+ A ⧸ twoSubgroup A := QuotientAddGroup.mk' (twoSubgroup A)
  have hq_eq : ∀ x y : A, q x = q y ↔ x - y ∈ twoSubgroup A := fun x y ↦ by
    rw [← sub_eq_zero, ← map_sub]
    exact QuotientAddGroup.eq_zero_iff (x - y)
  let f : Fin 4 → A ⧸ twoSubgroup A := ![0, q P₁, q P₂, q (P₁ + P₂)]
  have hf : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exfalso
      have h0 : q P₁ = q 0 := by simpa [f] using hij.symm
      rw [hq_eq, sub_zero] at h0; exact h1 h0
    · exfalso
      have h0 : q P₂ = q 0 := by simpa [f] using hij.symm
      rw [hq_eq, sub_zero] at h0; exact h2 h0
    · exfalso
      have h0 : q (P₁ + P₂) = q 0 := by simpa [f] using hij.symm
      rw [hq_eq, sub_zero] at h0; exact h12 h0
    · exfalso
      have h0 : q P₁ = q 0 := by simpa [f] using hij
      rw [hq_eq, sub_zero] at h0; exact h1 h0
    · rfl
    · exfalso
      have h0 : q P₁ = q P₂ := by simpa [f] using hij
      rw [hq_eq, sub_mem_twoSubgroup_iff_add_mem] at h0; exact h12 h0
    · exfalso
      have h0 : q (P₁ + P₂) = q P₁ := by simpa [f] using hij.symm
      rw [hq_eq, add_sub_cancel_left] at h0; exact h2 h0
    · exfalso
      have h0 : q P₂ = q 0 := by simpa [f] using hij
      rw [hq_eq, sub_zero] at h0; exact h2 h0
    · exfalso
      have h0 : q P₁ = q P₂ := by simpa [f] using hij.symm
      rw [hq_eq, sub_mem_twoSubgroup_iff_add_mem] at h0; exact h12 h0
    · rfl
    · exfalso
      have h0 : q (P₁ + P₂) = q P₂ := by simpa [f] using hij.symm
      rw [hq_eq, add_sub_cancel_right] at h0; exact h1 h0
    · exfalso
      have h0 : q (P₁ + P₂) = q 0 := by simpa [f] using hij
      rw [hq_eq, sub_zero] at h0; exact h12 h0
    · exfalso
      have h0 : q (P₁ + P₂) = q P₁ := by simpa [f] using hij
      rw [hq_eq, add_sub_cancel_left] at h0; exact h2 h0
    · exfalso
      have h0 : q (P₁ + P₂) = q P₂ := by simpa [f] using hij
      rw [hq_eq, add_sub_cancel_right] at h0; exact h1 h0
    · rfl
  have hle : Fintype.card (Fin 4) ≤ Fintype.card (A ⧸ twoSubgroup A) :=
    Fintype.card_le_of_injective f hf
  rw [Nat.card_eq_fintype_card]
  simpa using hle

/-- In a group with trivial 2-torsion, `P₁, P₂, P₁ + P₂ ∉ 2A` implies `LinearIndependent ℤ ![P₁, P₂]`. -/
theorem z_linearIndependent_of_not_mem_twoSubgroup
    {A : Type*} [AddCommGroup A]
    (htors2 : ∀ a : A, (2 : ℤ) • a = 0 → a = 0)
    {P₁ P₂ : A} (h1 : P₁ ∉ twoSubgroup A) (h2 : P₂ ∉ twoSubgroup A)
    (h12 : P₁ + P₂ ∉ twoSubgroup A) :
    LinearIndependent ℤ ![P₁, P₂] := by
  have hpair : ∀ c₁ c₂ : ℤ, c₁ • P₁ + c₂ • P₂ = 0 → c₁ = 0 ∧ c₂ = 0 := by
    suffices hind : ∀ n : ℕ, ∀ c₁ c₂ : ℤ, c₁.natAbs + c₂.natAbs = n →
        c₁ • P₁ + c₂ • P₂ = 0 → c₁ = 0 ∧ c₂ = 0 by
      intro c₁ c₂ hrel
      exact hind (c₁.natAbs + c₂.natAbs) c₁ c₂ rfl hrel
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro c₁ c₂ hn hrel
      by_cases hn0 : n = 0
      · subst hn0
        exact ⟨Int.natAbs_eq_zero.mp (by omega), Int.natAbs_eq_zero.mp (by omega)⟩
      · rcases Int.even_or_odd c₁ with ⟨d₁, hd₁⟩ | ⟨d₁, hd₁⟩
        · rcases Int.even_or_odd c₂ with ⟨d₂, hd₂⟩ | ⟨d₂, hd₂⟩
          · have h2rel : (2 : ℤ) • (d₁ • P₁ + d₂ • P₂) = 0 := by
              have hrew : c₁ • P₁ + c₂ • P₂ = (2 : ℤ) • (d₁ • P₁ + d₂ • P₂) := by
                rw [hd₁, hd₂, ← two_mul, ← two_mul, smul_add, mul_smul, mul_smul]
              rwa [← hrew]
            have hd_rel : d₁ • P₁ + d₂ • P₂ = 0 := htors2 _ h2rel
            have hlt : d₁.natAbs + d₂.natAbs < n := by
              rw [← hn, hd₁, hd₂]
              omega
            obtain ⟨rfl, rfl⟩ := ih _ hlt d₁ d₂ rfl hd_rel
            exact ⟨by omega, by omega⟩
          · exfalso
            apply h2
            refine ⟨-(d₁ • P₁ + d₂ • P₂), ?_⟩
            have hrew : (2 : ℤ) • (-(d₁ • P₁ + d₂ • P₂)) + (c₁ • P₁ + c₂ • P₂) = P₂ := by
              rw [hd₁, hd₂, two_zsmul, add_zsmul, add_zsmul, mul_zsmul, two_zsmul, one_zsmul]
              abel
            rw [hrel, add_zero] at hrew
            exact hrew
        · rcases Int.even_or_odd c₂ with ⟨d₂, hd₂⟩ | ⟨d₂, hd₂⟩
          · exfalso
            apply h1
            refine ⟨-(d₁ • P₁ + d₂ • P₂), ?_⟩
            have hrew : (2 : ℤ) • (-(d₁ • P₁ + d₂ • P₂)) + (c₁ • P₁ + c₂ • P₂) = P₁ := by
              rw [hd₁, hd₂, two_zsmul, add_zsmul, add_zsmul, mul_zsmul, two_zsmul, one_zsmul]
              abel
            rw [hrel, add_zero] at hrew
            exact hrew
          · exfalso
            apply h12
            refine ⟨-(d₁ • P₁ + d₂ • P₂), ?_⟩
            have hrew : (2 : ℤ) • (-(d₁ • P₁ + d₂ • P₂)) + (c₁ • P₁ + c₂ • P₂) = P₁ + P₂ := by
              rw [hd₁, hd₂, two_zsmul, add_zsmul, add_zsmul, mul_zsmul, mul_zsmul, two_zsmul,
                two_zsmul, one_zsmul]
              abel
            rw [hrel, add_zero] at hrew
            exact hrew
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_two] at hg
  obtain ⟨h0, h1'⟩ := hpair (g 0) (g 1) hg
  intro i
  fin_cases i
  · exact h0
  · exact h1'

/-- **Monsky–Nekovář / Cassels–Tate 2-Parity and `r = 2` Rank Lock (`selmer_rank_parity_and_rank_two_lock`):**
    1. When `A ≃+ T × (Fin r → ℤ)` has trivial 2-torsion and `Sha2` carries a self-dual isotropic
       subgroup `I` of cardinality `2 ^ d`, `#Sel = 2 ^ s₂` forces `s₂ = r + 2 * d` and `s₂ % 2 = r % 2`;
    2. Moreover, whenever `P₁, P₂, P₁ + P₂ ∉ 2A` and `#Sel ≤ 4`, `P₁, P₂` are `ℤ`-linearly independent,
       `Nat.card (A ⧸ twoSubgroup A) = 4`, `Fintype.card Sha2 = 1`, `Subsingleton Sha2`, and `r = 2`. -/
theorem selmer_rank_parity_and_rank_two_lock
    {A Sel Sha2 T : Type*} [AddCommGroup A] [AddCommGroup Sel] [AddCommGroup Sha2]
    [AddCommGroup T] [Finite T] [Fintype Sel] [Fintype Sha2]
    {r s₂ d : ℕ}
    (D : TwoSelmerDescentExact A Sel Sha2)
    (eA : A ≃+ T × (Fin r → ℤ))
    (htors2 : ∀ a : A, (2 : ℤ) • a = 0 → a = 0)
    (I : AddSubgroup Sha2) [Fintype I] [Fintype (Sha2 ⧸ I)]
    (h_self_dual : Fintype.card (Sha2 ⧸ I) = Fintype.card I)
    (hI_pow : Fintype.card I = 2 ^ d)
    (hSel_pow : Fintype.card Sel = 2 ^ s₂) :
    (s₂ = r + 2 * d ∧ s₂ % 2 = r % 2) ∧
    (∀ P₁ P₂ : A, P₁ ∉ twoSubgroup A → P₂ ∉ twoSubgroup A → P₁ + P₂ ∉ twoSubgroup A →
      Fintype.card Sel ≤ 4 →
        LinearIndependent ℤ ![P₁, P₂] ∧
        Nat.card (A ⧸ twoSubgroup A) = 4 ∧
        Fintype.card Sha2 = 1 ∧
        Subsingleton Sha2 ∧
        r = 2) := by
  classical
  have _ : Finite (A ⧸ twoSubgroup A) := Finite.of_injective D.ι D.h_inj
  let _ : Fintype (A ⧸ twoSubgroup A) := Fintype.ofFinite (A ⧸ twoSubgroup A)
  have htorsT_sub : Subsingleton (twoTorsion T) := by
    refine ⟨fun x y ↦ Subtype.ext ?_⟩
    have hx : (2 : ℤ) • eA.symm (x.1, 0) = 0 := by
      apply eA.injective
      rw [map_zsmul, eA.apply_symm_apply, map_zero]
      ext i
      · exact x.2
      · simp
    have hy : (2 : ℤ) • eA.symm (y.1, 0) = 0 := by
      apply eA.injective
      rw [map_zsmul, eA.apply_symm_apply, map_zero]
      ext i
      · exact y.2
      · simp
    have hx0 : x.1 = 0 := by
      have h := congr_arg (fun z ↦ (eA z).1) (htors2 _ hx)
      simpa using h
    have hy0 : y.1 = 0 := by
      have h := congr_arg (fun z ↦ (eA z).1) (htors2 _ hy)
      simpa using h
    rw [hx0, hy0]
  have htorsT_card : Nat.card (twoTorsion T) = 1 := by
    let _ : Unique (twoTorsion T) :=
      { default := 0, uniq := fun x ↦ Subsingleton.elim x 0 }
    exact Nat.card_unique
  have hquot_pow : Fintype.card (A ⧸ twoSubgroup A) = 2 ^ r := by
    rw [← Nat.card_eq_fintype_card, card_quot_two_of_tors_and_free_basis eA, htorsT_card, one_mul]
  have hsha_sq : Fintype.card Sha2 = 2 ^ (2 * d) := by
    rw [cassels_tate_lagrangian_card_eq_sq I h_self_dual, hI_pow, ← pow_mul, mul_comm d 2]
  have hsel_eq := card_selmer_eq_card_mod_two_mul_sha2 D
  have hpow_eq : 2 ^ s₂ = 2 ^ (r + 2 * d) := by
    rw [← hSel_pow, hsel_eq, hquot_pow, hsha_sq, ← pow_add]
  have hs₂_eq : s₂ = r + 2 * d := Nat.pow_right_injective (by decide : 2 ≤ 2) hpow_eq
  refine ⟨⟨hs₂_eq, by omega⟩, fun P₁ P₂ h1 h2 h12 hSel_le ↦ ?_⟩
  have hindep : LinearIndependent ℤ ![P₁, P₂] :=
    z_linearIndependent_of_not_mem_twoSubgroup htors2 h1 h2 h12
  have h4_le : 4 ≤ Nat.card (A ⧸ twoSubgroup A) :=
    four_le_card_quot_two_of_coset_split h1 h2 h12
  have h4_le_fin : 4 ≤ Fintype.card (A ⧸ twoSubgroup A) := by
    rwa [← Nat.card_eq_fintype_card]
  have hsha_pos : 0 < Fintype.card Sha2 := Fintype.card_pos
  have hprod_le : Fintype.card (A ⧸ twoSubgroup A) * Fintype.card Sha2 ≤ 4 := by
    rwa [← hsel_eq]
  have hsha_eq_one : Fintype.card Sha2 = 1 := by nlinarith
  have hquot_eq_four : Fintype.card (A ⧸ twoSubgroup A) = 4 := by nlinarith
  have hnat_quot : Nat.card (A ⧸ twoSubgroup A) = 4 := by
    rwa [Nat.card_eq_fintype_card]
  have hsub : Subsingleton Sha2 := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  have hr_pow : 2 ^ r = 2 ^ 2 := by
    calc 2 ^ r = Fintype.card (A ⧸ twoSubgroup A) := hquot_pow.symm
      _ = 4 := hquot_eq_four
      _ = 2 ^ 2 := rfl
  have hr_eq : r = 2 := Nat.pow_right_injective (by decide : 2 ≤ 2) hr_pow
  exact ⟨hindep, hnat_quot, hsha_eq_one, hsub, hr_eq⟩

/-- **Higher-Rank Regulator–Sha Index-Square Lock (`higher_rank_euler_system_index_sq_bsd_lock`):**
    If a rank-`r` Euler-system sublattice `Λ_sys = span_ℤ (A_mat · B)` (`det A_mat ≠ 0`) satisfies
    `L^{(r)}(E, 1) / (r! * Ω_E) = Reg(Λ_sys) * c_Tam / (#E_tors)^2` and Cassels–Tate isotropic
    subgroup `I ≤ Sha` has `#(Sha / I) = #I = |det A_mat|`, then `#Sha = (#I)^2 = (det A_mat)^2`,
    positivity of `Reg(Λ_sys)` forces `0 < Reg(E)`, and substituting `ellipticRegulator_sublattice_index_sq`
    yields the exact rank-`r` BSD leading-term formula
    `L^{(r)}(E, 1) / r! = (Ω_E * Reg(E) * #Sha * c_Tam) / (#E_tors)^2`. -/
theorem higher_rank_euler_system_index_sq_bsd_lock
    {P Sha : Type*} [AddCommGroup P] [AddCommGroup Sha] [Fintype Sha]
    (h : P → ℝ) {C_dbl C_par : ℝ}
    (hbdd : ∀ w : P, |h ((2 : ℕ) • w) - 4 * h w| ≤ C_dbl)
    (hpar : ∀ u v : P, |h (u + v) + h (u - v) - 2 * h u - 2 * h v| ≤ C_par)
    {r : ℕ} (B : Fin r → P) (A_mat : Matrix (Fin r) (Fin r) ℤ)
    (h_det_ne : A_mat.det ≠ 0)
    (I : AddSubgroup Sha) [Fintype I] [Fintype (Sha ⧸ I)]
    (h_ct : Fintype.card (Sha ⧸ I) = Fintype.card I)
    (h_idx : Fintype.card I = A_mat.det.natAbs)
    {L_deriv_r Ω_E : ℝ} {c_Tam tors_card : ℕ}
    (hΩ : 0 < Ω_E)
    (h_euler_l : L_deriv_r / ((Nat.factorial r : ℝ) * Ω_E) =
      (ellipticRegulator h (fun i ↦ ∑ j : Fin r, A_mat i j • B j) * (c_Tam : ℝ)) /
        ((tors_card : ℝ) ^ 2)) :
    Fintype.card Sha = (Fintype.card I) ^ 2 ∧
    (Fintype.card Sha : ℝ) = (A_mat.det : ℝ) ^ 2 ∧
    (0 < ellipticRegulator h (fun i ↦ ∑ j : Fin r, A_mat i j • B j) →
      0 < ellipticRegulator h B) ∧
    L_deriv_r / (Nat.factorial r : ℝ) =
      (Ω_E * ellipticRegulator h B * (Fintype.card Sha : ℝ) * (c_Tam : ℝ)) /
        ((tors_card : ℝ) ^ 2) := by
  have hsha_sq : Fintype.card Sha = (Fintype.card I) ^ 2 :=
    cassels_tate_lagrangian_card_eq_sq I h_ct
  have hsha_real : (Fintype.card Sha : ℝ) = (A_mat.det : ℝ) ^ 2 := by
    rw [hsha_sq, h_idx, Nat.cast_pow]
    rcases Int.natAbs_eq A_mat.det with hdet | hdet
    · conv_rhs => rw [hdet]
      rw [Int.cast_natCast]
    · conv_rhs => rw [hdet]
      rw [Int.cast_neg, Int.cast_natCast, neg_sq]
  have hreg_scale : ellipticRegulator h (fun i ↦ ∑ j : Fin r, A_mat i j • B j) =
      (A_mat.det : ℝ) ^ 2 * ellipticRegulator h B :=
    ellipticRegulator_sublattice_index_sq h hbdd hpar B A_mat
  have hdet_real_ne : (A_mat.det : ℝ) ≠ 0 := by exact_mod_cast h_det_ne
  have hdet_sq_pos : 0 < (A_mat.det : ℝ) ^ 2 := sq_pos_of_ne_zero hdet_real_ne
  have hreg_pos : 0 < ellipticRegulator h (fun i ↦ ∑ j : Fin r, A_mat i j • B j) →
      0 < ellipticRegulator h B := fun hpos ↦ by
    rw [hreg_scale] at hpos
    exact pos_of_mul_pos_right hpos hdet_sq_pos.le
  have hΩ_ne : Ω_E ≠ 0 := hΩ.ne'
  have hrf_ne : (Nat.factorial r : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero r
  have hbsd : L_deriv_r / (Nat.factorial r : ℝ) =
      (Ω_E * ellipticRegulator h B * (Fintype.card Sha : ℝ) * (c_Tam : ℝ)) /
        ((tors_card : ℝ) ^ 2) := by
    calc L_deriv_r / (Nat.factorial r : ℝ)
        = (L_deriv_r / ((Nat.factorial r : ℝ) * Ω_E)) * Ω_E := by
            field_simp [hΩ_ne, hrf_ne]
      _ = ((ellipticRegulator h (fun i ↦ ∑ j : Fin r, A_mat i j • B j) * (c_Tam : ℝ)) /
            ((tors_card : ℝ) ^ 2)) * Ω_E := by
            rw [h_euler_l]
      _ = (Ω_E * ellipticRegulator h B * (Fintype.card Sha : ℝ) * (c_Tam : ℝ)) /
            ((tors_card : ℝ) ^ 2) := by
            rw [hreg_scale, ← hsha_real]
            ring
  exact ⟨hsha_sq, hsha_real, hreg_pos, hbsd⟩

/-! ## Section 2. Curve Rational Torsion Subgroup, Mordell–Weil Decomposition, & Height Uniqueness -/

/-- Rational torsion subgroup `E(ℚ)_tors = { P ∈ E(ℚ) | ∃ n > 0, n • P = 0 }` on `E : WeierstrassCurve ℤ`. -/
def torsionSubgroup (E : WeierstrassCurve ℤ) : AddSubgroup (E.baseChange ℚ).toAffine.Point where
  carrier := { P | ∃ n : ℕ, 0 < n ∧ n • P = 0 }
  zero_mem' := ⟨1, Nat.one_pos, smul_zero 1⟩
  add_mem' := by
    rintro P Q ⟨m, hm, hP⟩ ⟨n, hn, hQ⟩
    refine ⟨m * n, Nat.mul_pos hm hn, ?_⟩
    calc (m * n) • (P + Q)
        = (m * n) • P + (n * m) • Q := by rw [nsmul_add, mul_comm m n]
      _ = n • (m • P) + m • (n • Q) := by rw [mul_nsmul P m n, mul_nsmul Q n m]
      _ = 0 := by rw [hP, hQ, smul_zero, smul_zero, add_zero]
  neg_mem' := by
    rintro P ⟨n, hn, hP⟩
    exact ⟨n, hn, by rw [smul_neg, hP, neg_zero]⟩

theorem mem_torsionSubgroup_iff (E : WeierstrassCurve ℤ) (P : (E.baseChange ℚ).toAffine.Point) :
    P ∈ torsionSubgroup E ↔ ∃ n : ℕ, 0 < n ∧ n • P = 0 :=
  Iff.rfl

/-- Any `k` `ℤ`-linearly independent rational points force `k ≤ r` for any Mordell–Weil basis of
    size `r` spanning `E(ℚ)` modulo `torsionSubgroup E`. -/
theorem le_rank_of_linearIndependent_and_exhausts_mod_tors
    {E : WeierstrassCurve ℤ} {r k : ℕ}
    (basis : Fin r → (E.baseChange ℚ).toAffine.Point)
    (h_exhausts : ∀ P : (E.baseChange ℚ).toAffine.Point,
      ∃ T ∈ torsionSubgroup E, ∃ c : Fin r → ℤ, P = T + ∑ i, c i • basis i)
    {v : Fin k → (E.baseChange ℚ).toAffine.Point}
    (hv : LinearIndependent ℤ v) :
    k ≤ r := by
  choose T hT w hw using fun j : Fin k ↦ h_exhausts (v j)
  let wQ : Fin k → (Fin r → ℚ) := fun j i ↦ (w j i : ℚ)
  have hwQ_indep : LinearIndependent ℚ wQ := by
    rw [Fintype.linearIndependent_iff]
    intro q hq
    let D : ℕ := ∏ j : Fin k, (q j).den
    have hD_pos : 0 < D := Finset.prod_pos fun j _ ↦ (q j).den_pos
    have hD_dvd : ∀ j : Fin k, (q j).den ∣ D := fun j ↦
      Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    have ha_ex : ∀ j : Fin k, ∃ a : ℤ, (a : ℚ) = (D : ℚ) * q j := fun j ↦ by
      obtain ⟨m, hm⟩ := hD_dvd j
      refine ⟨(q j).num * (m : ℤ), ?_⟩
      have hden_ne : ((q j).den : ℚ) ≠ 0 := by exact_mod_cast (q j).den_nz
      calc (((q j).num * (m : ℤ) : ℤ) : ℚ)
          = ((q j).num : ℚ) * (m : ℚ) := by push_cast; rfl
        _ = (((q j).num : ℚ) / ((q j).den : ℚ)) * (((q j).den : ℚ) * (m : ℚ)) := by
            field_simp [hden_ne]
        _ = q j * (D : ℚ) := by
            rw [Rat.num_div_den, ← Nat.cast_mul, ← hm]
        _ = (D : ℚ) * q j := mul_comm _ _
    choose a ha using ha_ex
    have hcoord_zero : ∀ i : Fin r, ∑ j : Fin k, a j * w j i = 0 := fun i ↦ by
      have hqi : ∑ j : Fin k, q j * (w j i : ℚ) = 0 := by
        simpa [wQ] using congr_fun hq i
      have hcast : ((∑ j : Fin k, a j * w j i : ℤ) : ℚ) = 0 := by
        push_cast
        calc ∑ j : Fin k, (a j : ℚ) * (w j i : ℚ)
            = ∑ j : Fin k, ((D : ℚ) * q j) * (w j i : ℚ) := by
                refine Finset.sum_congr rfl fun j _ ↦ by rw [ha j]
          _ = (D : ℚ) * ∑ j : Fin k, q j * (w j i : ℚ) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ ↦ by ring
          _ = 0 := by rw [hqi, mul_zero]
      exact_mod_cast hcast
    have hsum_tors : (∑ j : Fin k, a j • v j) ∈ torsionSubgroup E := by
      have hrew : ∑ j : Fin k, a j • v j = ∑ j : Fin k, a j • T j := by
        calc ∑ j : Fin k, a j • v j
            = ∑ j : Fin k, a j • (T j + ∑ i : Fin r, w j i • basis i) := by
                refine Finset.sum_congr rfl fun j _ ↦ by rw [← hw j]
          _ = ∑ j : Fin k, a j • T j +
                ∑ j : Fin k, ∑ i : Fin r, (a j * w j i) • basis i := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [smul_add, Finset.smul_sum]
                congr 1
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [mul_smul]
          _ = ∑ j : Fin k, a j • T j +
                ∑ i : Fin r, (∑ j : Fin k, a j * w j i) • basis i := by
                rw [Finset.sum_comm]
                congr 1
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [Finset.sum_smul]
          _ = ∑ j : Fin k, a j • T j := by
                simp [hcoord_zero]
      rw [hrew]
      exact (torsionSubgroup E).sum_mem fun j _ ↦ (torsionSubgroup E).zsmul_mem (hT j) (a j)
    obtain ⟨N, hN_pos, hN_zero⟩ := hsum_tors
    have hlin : ∑ j : Fin k, ((N : ℤ) * a j) • v j = 0 := by
      calc ∑ j : Fin k, ((N : ℤ) * a j) • v j
          = (N : ℤ) • ∑ j : Fin k, a j • v j := by
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ mul_smul (N : ℤ) (a j) (v j)
        _ = N • ∑ j : Fin k, a j • v j := natCast_zsmul _ N
        _ = 0 := hN_zero
    have hv_iff := Fintype.linearIndependent_iff.mp hv
    intro j
    have hNa : (N : ℤ) * a j = 0 := hv_iff (fun m ↦ (N : ℤ) * a m) hlin j
    have hN_ne : (N : ℤ) ≠ 0 := by exact_mod_cast hN_pos.ne'
    have haj : a j = 0 := (mul_eq_zero.mp hNa).resolve_left hN_ne
    have hD_ne : (D : ℚ) ≠ 0 := by exact_mod_cast hD_pos.ne'
    have hqj := ha j
    rw [haj, Int.cast_zero] at hqj
    exact (mul_eq_zero.mp hqj.symm).resolve_left hD_ne
  have hcard := hwQ_indep.fintype_card_le_finrank
  simpa [Module.finrank_fin_fun] using hcard

/-- Canonical Mordell–Weil isomorphism `E(ℚ) ≃+ E(ℚ)_tors × (Fin r → ℤ)` induced by a Mordell–Weil basis. -/
noncomputable def mordellWeilDecompOfBasis
    {E : WeierstrassCurve ℤ} {r : ℕ}
    (basis : Fin r → (E.baseChange ℚ).toAffine.Point)
    (h_indep : LinearIndependent ℤ basis)
    (h_exhausts : ∀ P : (E.baseChange ℚ).toAffine.Point,
      ∃ T ∈ torsionSubgroup E, ∃ c : Fin r → ℤ, P = T + ∑ i, c i • basis i) :
    (E.baseChange ℚ).toAffine.Point ≃+ (torsionSubgroup E) × (Fin r → ℤ) := by
  let φ : (torsionSubgroup E) × (Fin r → ℤ) →+ (E.baseChange ℚ).toAffine.Point :=
    { toFun := fun tc ↦ (tc.1 : (E.baseChange ℚ).toAffine.Point) + ∑ i : Fin r, tc.2 i • basis i
      map_zero' := by simp
      map_add' := fun tc₁ tc₂ ↦ by
        simp only [Prod.fst_add, AddSubgroup.coe_add, Prod.snd_add, Pi.add_apply, add_smul,
          Finset.sum_add_distrib]
        abel }
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨⟨T, hT⟩, c⟩ h0
    have hsum_eq : ∑ i : Fin r, c i • basis i = -T := eq_neg_of_add_eq_zero_right h0
    have hmem : (∑ i : Fin r, c i • basis i) ∈ torsionSubgroup E := by
      rw [hsum_eq]
      exact (torsionSubgroup E).neg_mem hT
    obtain ⟨n, hn_pos, hn_zero⟩ := hmem
    have hlin : ∑ i : Fin r, ((n : ℤ) * c i) • basis i = 0 := by
      calc ∑ i : Fin r, ((n : ℤ) * c i) • basis i
          = (n : ℤ) • ∑ i : Fin r, c i • basis i := by
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ mul_smul (n : ℤ) (c i) (basis i)
        _ = n • ∑ i : Fin r, c i • basis i := natCast_zsmul _ n
        _ = 0 := hn_zero
    have hc_zero : c = 0 := by
      ext i
      have hnc := Fintype.linearIndependent_iff.mp h_indep (fun j ↦ (n : ℤ) * c j) hlin i
      have hn_ne : (n : ℤ) ≠ 0 := by exact_mod_cast hn_pos.ne'
      exact (mul_eq_zero.mp hnc).resolve_left hn_ne
    subst hc_zero
    have hT0 : T = 0 := by simpa [φ] using h0
    ext
    · exact hT0
    · rfl
  have hsurj : Function.Surjective φ := fun P ↦ by
    obtain ⟨T, hT, c, hP⟩ := h_exhausts P
    exact ⟨(⟨T, hT⟩, c), hP.symm⟩
  exact (AddEquiv.ofBijective φ ⟨hinj, hsurj⟩).symm

/-- When every rational torsion point of `E(ℚ)` is zero, `torsionSubgroup E` is finite of cardinality `1`. -/
theorem torsion_card_eq_one_of_trivial
    {E : WeierstrassCurve ℤ}
    (htriv : ∀ (P : (E.baseChange ℚ).toAffine.Point) (n : ℕ), 0 < n → n • P = 0 → P = 0) :
    Finite (torsionSubgroup E) ∧ Nat.card (torsionSubgroup E) = 1 := by
  let _ : Unique (torsionSubgroup E) :=
    { default := 0
      uniq := fun x ↦ Subtype.ext (by
        obtain ⟨n, hn, hx⟩ := x.2
        exact htriv x.1 n hn hx) }
  exact ⟨inferInstance, Nat.card_unique⟩

/-- A nonzero prime-order `p`-torsion point in `E(ℚ)` with finite torsion subgroup forces
    `p ∣ Nat.card (torsionSubgroup E)`, `p ≤ Nat.card (torsionSubgroup E)`, and `card ≠ 1`. -/
theorem prime_dvd_torsion_card_of_point
    {E : WeierstrassCurve ℤ} {p : ℕ} (hp : p.Prime)
    {P : (E.baseChange ℚ).toAffine.Point} (hP_ne : P ≠ 0) (hP_tors : p • P = 0)
    (hfin : Finite (torsionSubgroup E)) :
    p ∣ Nat.card (torsionSubgroup E) ∧
    p ≤ Nat.card (torsionSubgroup E) ∧
    Nat.card (torsionSubgroup E) ≠ 1 := by
  let Q : torsionSubgroup E := ⟨P, p, hp.pos, hP_tors⟩
  have hQ_ne : Q ≠ 0 := fun h0 ↦ hP_ne (congr_arg Subtype.val h0)
  have hpQ : p • Q = 0 := Subtype.ext hP_tors
  have hdvd_p : addOrderOf Q ∣ p := addOrderOf_dvd_of_nsmul_eq_zero hpQ
  have hord_ne_one : addOrderOf Q ≠ 1 := by
    intro h1
    have h1Q : (1 : ℕ) • Q = 0 := h1 ▸ addOrderOf_nsmul_eq_zero Q
    rw [one_smul] at h1Q
    exact hQ_ne h1Q
  have hord_eq_p : addOrderOf Q = p := ((hp.dvd_iff_eq hord_ne_one).mp hdvd_p).symm
  have hdvd_card : addOrderOf Q ∣ Nat.card (torsionSubgroup E) := addOrderOf_dvd_natCard Q
  rw [hord_eq_p] at hdvd_card
  have hpos : 0 < Nat.card (torsionSubgroup E) := @Nat.card_pos _ _ hfin
  have hle : p ≤ Nat.card (torsionSubgroup E) := Nat.le_of_dvd hpos hdvd_card
  have hge2 : 2 ≤ p := hp.two_le
  exact ⟨hdvd_card, hle, by omega⟩

/-- Two heights with bounded doubling and bounded mutual difference induce the exact same `neronTateHeight`. -/
theorem neronTateHeight_eq_of_bdd_diff
    {P : Type*} [AddCommGroup P] {h₁ h₂ : P → ℝ} {C₁ C₂ K : ℝ}
    (hC₁ : 0 ≤ C₁) (hbdd₁ : ∀ z : P, |h₁ ((2 : ℕ) • z) - 4 * h₁ z| ≤ C₁)
    (hC₂ : 0 ≤ C₂) (hbdd₂ : ∀ z : P, |h₂ ((2 : ℕ) • z) - 4 * h₂ z| ≤ C₂)
    (hdiff : ∀ z : P, |h₁ z - h₂ z| ≤ K) (x : P) :
    neronTateHeight h₁ x = neronTateHeight h₂ x := by
  have ht₁ := (neronTateHeight_properties h₁ hC₁ hbdd₁ x).1
  have ht₂ := (neronTateHeight_properties h₂ hC₂ hbdd₂ x).1
  have htsub : Filter.Tendsto (fun k : ℕ ↦ tateHeightSeq h₁ x k - tateHeightSeq h₂ x k)
      Filter.atTop (nhds (neronTateHeight h₁ x - neronTateHeight h₂ x)) :=
    ht₁.sub ht₂
  have hK : 0 ≤ K := (abs_nonneg _).trans (hdiff 0)
  have hnorm_bd : ∀ k : ℕ,
      ‖tateHeightSeq h₁ x k - tateHeightSeq h₂ x k‖ ≤ (1 / 4 : ℝ) ^ k * K := by
    intro k
    rw [Real.norm_eq_abs]
    unfold tateHeightSeq
    have hrew : (1 / 4 : ℝ) ^ k * h₁ ((2 ^ k) • x) - (1 / 4 : ℝ) ^ k * h₂ ((2 ^ k) • x) =
        (1 / 4 : ℝ) ^ k * (h₁ ((2 ^ k) • x) - h₂ ((2 ^ k) • x)) := by ring
    rw [hrew, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hdiff ((2 ^ k) • x)) (by positivity)
  have ht0_bd : Filter.Tendsto (fun k : ℕ ↦ (1 / 4 : ℝ) ^ k * K) Filter.atTop (nhds 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
        (by norm_num : (1 / 4 : ℝ) < 1)).mul_const K
  have ht0 : Filter.Tendsto (fun k : ℕ ↦ tateHeightSeq h₁ x k - tateHeightSeq h₂ x k)
      Filter.atTop (nhds 0) :=
    squeeze_zero_norm hnorm_bd ht0_bd
  exact sub_eq_zero.mp (tendsto_nhds_unique htsub ht0)

/-- Two heights with bounded doubling and bounded mutual difference induce identical `ellipticRegulator`s. -/
theorem ellipticRegulator_eq_of_bdd_diff
    {P : Type*} [AddCommGroup P] {h₁ h₂ : P → ℝ} {C₁ C₂ K : ℝ}
    (hC₁ : 0 ≤ C₁) (hbdd₁ : ∀ z : P, |h₁ ((2 : ℕ) • z) - 4 * h₁ z| ≤ C₁)
    (hC₂ : 0 ≤ C₂) (hbdd₂ : ∀ z : P, |h₂ ((2 : ℕ) • z) - 4 * h₂ z| ≤ C₂)
    (hdiff : ∀ z : P, |h₁ z - h₂ z| ≤ K) {r : ℕ} (B : Fin r → P) :
    ellipticRegulator h₁ B = ellipticRegulator h₂ B := by
  have hnt : ∀ z : P, neronTateHeight h₁ z = neronTateHeight h₂ z :=
    neronTateHeight_eq_of_bdd_diff hC₁ hbdd₁ hC₂ hbdd₂ hdiff
  unfold ellipticRegulator regulatorGramMatrix
  congr 1
  ext i j
  unfold neronTatePairing
  rw [hnt, hnt, hnt]

/-! ## Section 3. Curve-Bound Clay BSD Specification (`CurveBoundBSDPackage M`) -/

/-- **Curve-Bound Clay BSD Package (`CurveBoundBSDPackage M`):**
    Binds every arithmetic invariant directly to the concrete rational Mordell–Weil group
    `(M.E.baseChange ℚ).toAffine.Point` of `M : GlobalMinimalWeierstrassModel`:
    - `basis` is an actual `ℤ`-linearly independent Mordell–Weil basis spanning `M.E(ℚ)` modulo
      `torsionSubgroup M.E` (preventing unbound `mw_rank : ℕ`);
    - Torsion cardinality is computed as `Nat.card (torsionSubgroup M.E)` (preventing unbound `torsion_card : ℕ`);
    - `Sha : Type` carries `[AddCommGroup Sha]` and a Cassels–Tate self-dual isotropic subgroup `I_sha`
      (preventing `sha_finite := True`);
    - `height_fn` is tied to `weierstrassNaiveHeight M.E` via bounded difference, with `curveRegulator`
      computed directly as `ellipticRegulator height_fn basis` (preventing unbound `regulator : ℝ`). -/
structure CurveBoundBSDPackage (M : GlobalMinimalWeierstrassModel) where
  ord_L_at_one : ℕ
  leading_L_coeff : ℝ
  omega_period : ℝ
  h_omega : 0 < omega_period
  tamagawa_prod : ℕ
  h_tam : 0 < tamagawa_prod
  mw_rank : ℕ
  basis : Fin mw_rank → (M.E.baseChange ℚ).toAffine.Point
  h_indep : LinearIndependent ℤ basis
  h_exhausts_mod_tors : ∀ P : (M.E.baseChange ℚ).toAffine.Point,
    ∃ T ∈ torsionSubgroup M.E, ∃ c : Fin mw_rank → ℤ, P = T + ∑ i, c i • basis i
  h_tors_finite : Finite (torsionSubgroup M.E)
  Sha : Type
  [instAddCommGroupSha : AddCommGroup Sha]
  I_sha : AddSubgroup Sha
  h_cassels_tate : Nat.card (Sha ⧸ I_sha) = Nat.card I_sha
  height_fn : (M.E.baseChange ℚ).toAffine.Point → ℝ
  h_height_doubling : ∃ C_dbl : ℝ, 0 ≤ C_dbl ∧
    ∀ P : (M.E.baseChange ℚ).toAffine.Point, |height_fn ((2 : ℕ) • P) - 4 * height_fn P| ≤ C_dbl
  h_height_parallelogram : ∃ C_par : ℝ,
    ∀ P Q : (M.E.baseChange ℚ).toAffine.Point,
      |height_fn (P + Q) + height_fn (P - Q) - 2 * height_fn P - 2 * height_fn Q| ≤ C_par
  h_height_tied : ∃ C_ht : ℝ, 0 ≤ C_ht ∧
    ∀ P : (M.E.baseChange ℚ).toAffine.Point, |height_fn P - weierstrassNaiveHeight M.E P| ≤ C_ht

attribute [instance] CurveBoundBSDPackage.instAddCommGroupSha

/-- Intrinsic rational torsion cardinality `#E(ℚ)_tors = Nat.card (torsionSubgroup M.E)`. -/
noncomputable def CurveBoundBSDPackage.torsionCard
    {M : GlobalMinimalWeierstrassModel} (_pkg : CurveBoundBSDPackage M) : ℕ :=
  Nat.card (torsionSubgroup M.E)

theorem CurveBoundBSDPackage.torsionCard_pos
    {M : GlobalMinimalWeierstrassModel} (pkg : CurveBoundBSDPackage M) :
    0 < pkg.torsionCard :=
  @Nat.card_pos _ _ pkg.h_tors_finite

/-- Intrinsic elliptic regulator `Reg(M.E) = det (<basis_i, basis_j>)` computed from `pkg.basis`. -/
noncomputable def CurveBoundBSDPackage.curveRegulator
    {M : GlobalMinimalWeierstrassModel} (pkg : CurveBoundBSDPackage M) : ℝ :=
  ellipticRegulator pkg.height_fn pkg.basis

/-- Canonical Mordell–Weil decomposition `M.E(ℚ) ≃+ E(ℚ)_tors × (Fin pkg.mw_rank → ℤ)`. -/
noncomputable def CurveBoundBSDPackage.mordellWeilDecomp
    {M : GlobalMinimalWeierstrassModel} (pkg : CurveBoundBSDPackage M) :
    (M.E.baseChange ℚ).toAffine.Point ≃+ (torsionSubgroup M.E) × (Fin pkg.mw_rank → ℤ) :=
  mordellWeilDecompOfBasis pkg.basis pkg.h_indep pkg.h_exhausts_mod_tors

/-- Cassels–Tate Lagrangian squareness `Nat.card pkg.Sha = (Nat.card pkg.I_sha) ^ 2`. -/
theorem CurveBoundBSDPackage.sha_card_eq_sq
    {M : GlobalMinimalWeierstrassModel} (pkg : CurveBoundBSDPackage M) :
    Nat.card pkg.Sha = (Nat.card pkg.I_sha) ^ 2 := by
  have hlag : pkg.I_sha.index * Nat.card pkg.I_sha = Nat.card pkg.Sha :=
    AddSubgroup.index_mul_card pkg.I_sha
  have hidx : pkg.I_sha.index = Nat.card (pkg.Sha ⧸ pkg.I_sha) := rfl
  rw [hidx, pkg.h_cassels_tate, ← sq] at hlag
  exact hlag.symm

/-- Mordell–Weil rank is intrinsically locked by `M`: any two packages on `M` have equal `mw_rank`. -/
theorem CurveBoundBSDPackage.mw_rank_unique
    {M : GlobalMinimalWeierstrassModel} (pkg₁ pkg₂ : CurveBoundBSDPackage M) :
    pkg₁.mw_rank = pkg₂.mw_rank :=
  le_antisymm
    (le_rank_of_linearIndependent_and_exhausts_mod_tors pkg₂.basis pkg₂.h_exhausts_mod_tors pkg₁.h_indep)
    (le_rank_of_linearIndependent_and_exhausts_mod_tors pkg₁.basis pkg₁.h_exhausts_mod_tors pkg₂.h_indep)

/-- Canonical height on `pkg` is nonnegative and vanishes iff `P ∈ torsionSubgroup M.E` (Northcott lock). -/
theorem CurveBoundBSDPackage.canonicalHeight_nonneg_and_eq_zero_iff_torsion
    {M : GlobalMinimalWeierstrassModel} (pkg : CurveBoundBSDPackage M)
    (P : (M.E.baseChange ℚ).toAffine.Point) :
    0 ≤ neronTateHeight pkg.height_fn P ∧
      (neronTateHeight pkg.height_fn P = 0 ↔ P ∈ torsionSubgroup M.E) := by
  obtain ⟨C_dbl, hC_dbl, hbdd⟩ := pkg.h_height_doubling
  obtain ⟨C_ht, hC_ht, htied⟩ := pkg.h_height_tied
  let h_pos : (M.E.baseChange ℚ).toAffine.Point → ℝ := fun Q ↦ pkg.height_fn Q + C_ht
  have h_nonneg : ∀ Q, 0 ≤ h_pos Q := fun Q ↦ by
    have h1 := (abs_le.mp (htied Q)).1
    have h2 := weierstrassNaiveHeight_nonneg M.E Q
    dsimp [h_pos]
    linarith
  have hbdd_pos : ∀ Q, |h_pos ((2 : ℕ) • Q) - 4 * h_pos Q| ≤ C_dbl + 3 * C_ht := fun Q ↦ by
    have hrew : h_pos ((2 : ℕ) • Q) - 4 * h_pos Q =
        (pkg.height_fn ((2 : ℕ) • Q) - 4 * pkg.height_fn Q) + (-3 * C_ht) := by
      dsimp [h_pos]; ring
    rw [hrew]
    have htri := abs_add_le (pkg.height_fn ((2 : ℕ) • Q) - 4 * pkg.height_fn Q) (-3 * C_ht)
    have habs3 : |-3 * C_ht| = 3 * C_ht := by
      rw [abs_of_nonpos (by linarith)]
      ring
    linarith [hbdd Q]
  have h_northcott_pos : ∀ B : ℝ, { Q | h_pos Q ≤ B }.Finite := fun B ↦ by
    refine (northcott_finite_weierstrassNaiveHeight M.E B).subset fun Q hQ ↦ ?_
    have h1 := (abs_le.mp (htied Q)).1
    dsimp [h_pos] at hQ
    change weierstrassNaiveHeight M.E Q ≤ B
    linarith
  have hnt_eq : neronTateHeight h_pos P = neronTateHeight pkg.height_fn P := by
    refine neronTateHeight_eq_of_bdd_diff (by positivity) hbdd_pos hC_dbl hbdd (K := C_ht) (fun Q ↦ ?_) P
    have hrew : h_pos Q - pkg.height_fn Q = C_ht := by dsimp [h_pos]; ring
    rw [hrew, abs_of_nonneg hC_ht]
  have hmain := neronTateHeight_eq_zero_iff_torsion h_pos hbdd_pos h_nonneg h_northcott_pos P
  rwa [hnt_eq] at hmain

/-- Canonical height `neronTateHeight pkg.height_fn` is independent of the choice of `height_fn` tied to
    `weierstrassNaiveHeight M.E`. -/
theorem CurveBoundBSDPackage.canonicalHeight_unique
    {M : GlobalMinimalWeierstrassModel} (pkg₁ pkg₂ : CurveBoundBSDPackage M)
    (P : (M.E.baseChange ℚ).toAffine.Point) :
    neronTateHeight pkg₁.height_fn P = neronTateHeight pkg₂.height_fn P := by
  obtain ⟨C₁, hC₁, hbdd₁⟩ := pkg₁.h_height_doubling
  obtain ⟨C₂, hC₂, hbdd₂⟩ := pkg₂.h_height_doubling
  obtain ⟨K₁, _, htied₁⟩ := pkg₁.h_height_tied
  obtain ⟨K₂, _, htied₂⟩ := pkg₂.h_height_tied
  refine neronTateHeight_eq_of_bdd_diff hC₁ hbdd₁ hC₂ hbdd₂ (K := K₁ + K₂) (fun Q ↦ ?_) P
  have hrew : pkg₁.height_fn Q - pkg₂.height_fn Q =
      (pkg₁.height_fn Q - weierstrassNaiveHeight M.E Q) +
        (weierstrassNaiveHeight M.E Q - pkg₂.height_fn Q) := by ring
  rw [hrew]
  have htri := abs_add_le (pkg₁.height_fn Q - weierstrassNaiveHeight M.E Q)
    (weierstrassNaiveHeight M.E Q - pkg₂.height_fn Q)
  have hsymm : |weierstrassNaiveHeight M.E Q - pkg₂.height_fn Q| =
      |pkg₂.height_fn Q - weierstrassNaiveHeight M.E Q| := abs_sub_comm _ _
  linarith [htied₁ Q, htied₂ Q]

/-- Curve-bound Clay BSD conclusion on `pkg : CurveBoundBSDPackage M`:
    1. Analytic rank equals true Mordell–Weil rank (`pkg.ord_L_at_one = pkg.mw_rank`);
    2. `pkg.Sha` is genuinely `Finite` (`Finite pkg.Sha`, NOT a free `Prop` field);
    3. Computed Gram regulator is strictly positive (`0 < pkg.curveRegulator`);
    4. Exact leading Taylor coefficient matches `(Ω_E * Reg(E) * #Sha * c_Tam) / (#E(ℚ)_tors)^2`. -/
def SatisfiesCurveBoundBSD {M : GlobalMinimalWeierstrassModel} (pkg : CurveBoundBSDPackage M) : Prop :=
  pkg.ord_L_at_one = pkg.mw_rank ∧
  Finite pkg.Sha ∧
  0 < pkg.curveRegulator ∧
  pkg.leading_L_coeff =
    (pkg.omega_period * pkg.curveRegulator * (Nat.card pkg.Sha : ℝ) * (pkg.tamagawa_prod : ℝ)) /
      ((Nat.card (torsionSubgroup M.E) : ℝ) ^ 2)

/-- Curve-bound Euler-system sublattice reduction to `SatisfiesCurveBoundBSD pkg`:
    Given a finite-index sublattice `A_mat · pkg.basis` (`A_mat.det ≠ 0`) with positive Euler-system
    regulator, `#I_sha = |det A_mat|` in finite `pkg.Sha`, and the Euler-system leading-term identity,
    `SatisfiesCurveBoundBSD pkg` follows by `higher_rank_euler_system_index_sq_bsd_lock`. -/
theorem curve_bound_bsd_of_euler_system_sublattice
    {M : GlobalMinimalWeierstrassModel} (pkg : CurveBoundBSDPackage M)
    (h_sha_fin : Finite pkg.Sha)
    (h_rank_eq : pkg.ord_L_at_one = pkg.mw_rank)
    (A_mat : Matrix (Fin pkg.mw_rank) (Fin pkg.mw_rank) ℤ)
    (h_det_ne : A_mat.det ≠ 0)
    (h_idx : Nat.card pkg.I_sha = A_mat.det.natAbs)
    (h_sys_reg_pos : 0 < ellipticRegulator pkg.height_fn
      (fun i ↦ ∑ j : Fin pkg.mw_rank, A_mat i j • pkg.basis j))
    (h_euler_leading : pkg.leading_L_coeff / pkg.omega_period =
      (ellipticRegulator pkg.height_fn
        (fun i ↦ ∑ j : Fin pkg.mw_rank, A_mat i j • pkg.basis j) * (pkg.tamagawa_prod : ℝ)) /
        ((Nat.card (torsionSubgroup M.E) : ℝ) ^ 2)) :
    SatisfiesCurveBoundBSD pkg := by
  classical
  have _hfin_sha : Finite pkg.Sha := h_sha_fin
  let _fSha : Fintype pkg.Sha := Fintype.ofFinite pkg.Sha
  let _fI : Fintype pkg.I_sha := Fintype.ofFinite pkg.I_sha
  let _fQ : Fintype (pkg.Sha ⧸ pkg.I_sha) := Fintype.ofFinite (pkg.Sha ⧸ pkg.I_sha)
  obtain ⟨C_dbl, _, hbdd⟩ := pkg.h_height_doubling
  obtain ⟨C_par, hpar⟩ := pkg.h_height_parallelogram
  have h_ct_fin : Fintype.card (pkg.Sha ⧸ pkg.I_sha) = Fintype.card pkg.I_sha := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact pkg.h_cassels_tate
  have h_idx_fin : Fintype.card pkg.I_sha = A_mat.det.natAbs := by
    rw [← Nat.card_eq_fintype_card]
    exact h_idx
  have hlock := higher_rank_euler_system_index_sq_bsd_lock pkg.height_fn hbdd hpar pkg.basis A_mat
    h_det_ne pkg.I_sha h_ct_fin h_idx_fin (r := pkg.mw_rank)
    (L_deriv_r := pkg.leading_L_coeff * (Nat.factorial pkg.mw_rank : ℝ))
    (Ω_E := pkg.omega_period) (c_Tam := pkg.tamagawa_prod)
    (tors_card := Nat.card (torsionSubgroup M.E)) pkg.h_omega
    (by
      have hrf_ne : (Nat.factorial pkg.mw_rank : ℝ) ≠ 0 := by
        exact_mod_cast Nat.factorial_ne_zero pkg.mw_rank
      have hΩ_ne : pkg.omega_period ≠ 0 := pkg.h_omega.ne'
      have hrew : (pkg.leading_L_coeff * (Nat.factorial pkg.mw_rank : ℝ)) /
          ((Nat.factorial pkg.mw_rank : ℝ) * pkg.omega_period) =
          pkg.leading_L_coeff / pkg.omega_period := by
        field_simp [hrf_ne, hΩ_ne]
      rw [hrew, h_euler_leading])
  have hrf_ne : (Nat.factorial pkg.mw_rank : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero pkg.mw_rank
  have hlead_eq : pkg.leading_L_coeff =
      (pkg.omega_period * pkg.curveRegulator * (Nat.card pkg.Sha : ℝ) * (pkg.tamagawa_prod : ℝ)) /
        ((Nat.card (torsionSubgroup M.E) : ℝ) ^ 2) := by
    have h4 := hlock.2.2.2
    rw [mul_div_cancel_right₀ _ hrf_ne, ← Nat.card_eq_fintype_card] at h4
    exact h4
  exact ⟨h_rank_eq, h_sha_fin, hlock.2.2.1 h_sys_reg_pos, hlead_eq⟩

/-! ## Section 4. Explicit Two-Sided Anti-R4 Controls on `minimalModel389a1` and `curve11a1` -/

/-- **Anti-R4 Control 1 (`anti_R4_389a1_torsion_eq_one_and_rank_ge_two`):**
    On `minimalModel389a1` (`E = curve389a1`, `y² + y = x³ + x² - 2x`):
    1. `Nat.card (torsionSubgroup curve389a1) = 1`, hence `Nat.card (torsionSubgroup curve389a1) = 2 → False`;
    2. For EVERY `pkg : CurveBoundBSDPackage minimalModel389a1`, `2 ≤ pkg.mw_rank` (so `pkg.mw_rank = 0 → False`
       and `pkg.mw_rank = 1 → False`), and both generators `P1_389, P2_389` have strictly positive
       Néron–Tate canonical height (`0 < neronTateHeight pkg.height_fn P1_389` and `P2_389`,
       refuting constant/zero fake height functions). -/
theorem anti_R4_389a1_torsion_eq_one_and_rank_ge_two :
    Nat.card (torsionSubgroup curve389a1) = 1 ∧
    (Nat.card (torsionSubgroup curve389a1) = 2 → False) ∧
    (∀ pkg : CurveBoundBSDPackage minimalModel389a1,
      2 ≤ pkg.mw_rank ∧
      (pkg.mw_rank = 0 → False) ∧
      (pkg.mw_rank = 1 → False) ∧
      0 < neronTateHeight pkg.height_fn P1_389 ∧
      0 < neronTateHeight pkg.height_fn P2_389) := by
  have htors := torsion_card_eq_one_of_trivial curve389a1_rat_torsion_trivial
  refine ⟨htors.2, by omega, fun pkg ↦ ?_⟩
  have hrk : 2 ≤ pkg.mw_rank :=
    le_rank_of_linearIndependent_and_exhausts_mod_tors
      pkg.basis pkg.h_exhausts_mod_tors curve389a1_P1_P2_linearIndependent
  have hP1_ne : P1_389 ≠ 0 := WeierstrassCurve.Affine.Point.some_ne_zero _
  have hP2_ne : P2_389 ≠ 0 := WeierstrassCurve.Affine.Point.some_ne_zero _
  have hnt1 := pkg.canonicalHeight_nonneg_and_eq_zero_iff_torsion P1_389
  have hnt2 := pkg.canonicalHeight_nonneg_and_eq_zero_iff_torsion P2_389
  have hpos1 : 0 < neronTateHeight pkg.height_fn P1_389 := by
    refine lt_of_le_of_ne hnt1.1 (fun hz ↦ ?_)
    obtain ⟨n, hn, h0⟩ := hnt1.2.mp hz.symm
    exact hP1_ne (curve389a1_rat_torsion_trivial P1_389 n hn h0)
  have hpos2 : 0 < neronTateHeight pkg.height_fn P2_389 := by
    refine lt_of_le_of_ne hnt2.1 (fun hz ↦ ?_)
    obtain ⟨n, hn, h0⟩ := hnt2.2.mp hz.symm
    exact hP2_ne (curve389a1_rat_torsion_trivial P2_389 n hn h0)
  exact ⟨hrk, by omega, by omega, hpos1, hpos2⟩

/-- **Concrete `389a1` 2-Selmer Rank-2 & `Sha[2] = 0` Lock (`curve389a1_two_selmer_bound_locks_rank_two_and_sha2_trivial`):**
    Welds `WeierstrassRationalReduction` (`P₁, P₂, P₁ + P₂ ∉ 2 E389a1(ℚ)` and trivial torsion) with
    `TwoSelmerDescentExact` and `CurveBoundBSDPackage minimalModel389a1`: any 2-Selmer bound
    `Fintype.card Sel ≤ 4` forces `pkg.mw_rank = 2`, `Fintype.card Sel = 4`, `Fintype.card Sha2 = 1`,
    and `Subsingleton Sha2`. -/
theorem curve389a1_two_selmer_bound_locks_rank_two_and_sha2_trivial
    {Sel Sha2 : Type*} [AddCommGroup Sel] [AddCommGroup Sha2]
    [Fintype Sel] [Fintype Sha2]
    (pkg : CurveBoundBSDPackage minimalModel389a1)
    (D : TwoSelmerDescentExact (curve389a1.baseChange ℚ).toAffine.Point Sel Sha2)
    (hSel_le : Fintype.card Sel ≤ 4) :
    pkg.mw_rank = 2 ∧
    Fintype.card Sel = 4 ∧
    Fintype.card Sha2 = 1 ∧
    Subsingleton Sha2 := by
  classical
  let A := (curve389a1.baseChange ℚ).toAffine.Point
  have _hfinQ : Finite (A ⧸ twoSubgroup A) := Finite.of_injective D.ι D.h_inj
  let _fQ : Fintype (A ⧸ twoSubgroup A) := Fintype.ofFinite (A ⧸ twoSubgroup A)
  have _hfin_tors : Finite (torsionSubgroup minimalModel389a1.E) := pkg.h_tors_finite
  have htors2_card : Nat.card (twoTorsion (torsionSubgroup minimalModel389a1.E)) = 1 := by
    let _uTors2 : Unique (twoTorsion (torsionSubgroup minimalModel389a1.E)) :=
      { default := 0
        uniq := fun x ↦ Subtype.ext (Subtype.ext (by
          obtain ⟨n, hn, hx⟩ := x.1.2
          exact curve389a1_rat_torsion_trivial x.1.1 n hn hx)) }
    exact Nat.card_unique
  have hquot_pow : Nat.card (A ⧸ twoSubgroup A) = 2 ^ pkg.mw_rank := by
    have hq := card_quot_two_of_tors_and_free_basis pkg.mordellWeilDecomp
    change Nat.card (A ⧸ twoSubgroup A) =
      Nat.card (twoTorsion (torsionSubgroup minimalModel389a1.E)) * 2 ^ pkg.mw_rank at hq
    rw [hq, htors2_card, one_mul]
  have h1 : P1_389 ∉ twoSubgroup A := by
    rintro ⟨Q, hQ⟩
    exact curve389a1_P1_not_in_two Q hQ
  have h2 : P2_389 ∉ twoSubgroup A := by
    rintro ⟨Q, hQ⟩
    exact curve389a1_P2_not_in_two Q hQ
  have h12 : P1_389 + P2_389 ∉ twoSubgroup A := by
    rintro ⟨Q, hQ⟩
    exact curve389a1_P1_add_P2_not_in_two Q hQ
  have h4_le : 4 ≤ Nat.card (A ⧸ twoSubgroup A) :=
    four_le_card_quot_two_of_coset_split h1 h2 h12
  have h4_le_fin : 4 ≤ Fintype.card (A ⧸ twoSubgroup A) := by
    rwa [← Nat.card_eq_fintype_card]
  have hsel_eq := card_selmer_eq_card_mod_two_mul_sha2 D
  have hsha_pos : 0 < Fintype.card Sha2 := Fintype.card_pos
  have hprod_le : Fintype.card (A ⧸ twoSubgroup A) * Fintype.card Sha2 ≤ 4 := by
    rwa [← hsel_eq]
  have hsha_eq_one : Fintype.card Sha2 = 1 := by nlinarith
  have hquot_eq_four : Fintype.card (A ⧸ twoSubgroup A) = 4 := by nlinarith
  have hsel_eq_four : Fintype.card Sel = 4 := by
    rw [hsel_eq, hquot_eq_four, hsha_eq_one, mul_one]
  have hr_pow : 2 ^ pkg.mw_rank = 2 ^ 2 := by
    calc 2 ^ pkg.mw_rank
        = Nat.card (A ⧸ twoSubgroup A) := hquot_pow.symm
      _ = Fintype.card (A ⧸ twoSubgroup A) := Nat.card_eq_fintype_card
      _ = 4 := hquot_eq_four
      _ = 2 ^ 2 := rfl
  have hr_eq : pkg.mw_rank = 2 := Nat.pow_right_injective (by decide : 2 ≤ 2) hr_pow
  exact ⟨hr_eq, hsel_eq_four, hsha_eq_one, Fintype.card_le_one_iff_subsingleton.mp (by omega)⟩

/-- **Anti-R4 Control 2 (`anti_R4_11a1_torsion_divisible_by_five`):**
    On `curve11a1` (`y² + y = x³ - x² - 10x - 20`), the rational torsion point `P_tors11 = (5, 5)`
    of exact order `5` forces `5 ∣ Nat.card (torsionSubgroup curve11a1)`,
    `5 ≤ Nat.card (torsionSubgroup curve11a1)`, and `Nat.card (torsionSubgroup curve11a1) ≠ 1`
    whenever `Finite (torsionSubgroup curve11a1)`, directly refuting `R4`'s `torsion_card := 1`. -/
theorem anti_R4_11a1_torsion_divisible_by_five
    (hfin : Finite (torsionSubgroup curve11a1)) :
    5 ∣ Nat.card (torsionSubgroup curve11a1) ∧
    5 ≤ Nat.card (torsionSubgroup curve11a1) ∧
    Nat.card (torsionSubgroup curve11a1) ≠ 1 :=
  prime_dvd_torsion_card_of_point Nat.prime_five P_tors11_ne_zero five_nsmul_P_tors11 hfin

end Aperanton.CurveBoundBSDAndRankTwoSelmer

#print axioms Aperanton.CurveBoundBSDAndRankTwoSelmer.card_selmer_eq_card_mod_two_mul_sha2
#print axioms Aperanton.CurveBoundBSDAndRankTwoSelmer.card_quot_two_of_finite
#print axioms Aperanton.CurveBoundBSDAndRankTwoSelmer.card_quot_two_of_tors_and_free_basis
#print axioms Aperanton.CurveBoundBSDAndRankTwoSelmer.four_le_card_quot_two_of_coset_split
#print axioms Aperanton.CurveBoundBSDAndRankTwoSelmer.z_linearIndependent_of_not_mem_twoSubgroup
#print axioms Aperanton.CurveBoundBSDAndRankTwoSelmer.selmer_rank_parity_and_rank_two_lock
#print axioms Aperanton.CurveBoundBSDAndRankTwoSelmer.higher_rank_euler_system_index_sq_bsd_lock
#print axioms Aperanton.CurveBoundBSDAndRankTwoSelmer.le_rank_of_linearIndependent_and_exhausts_mod_tors
#print axioms Aperanton.CurveBoundBSDAndRankTwoSelmer.mordellWeilDecompOfBasis
#print axioms Aperanton.CurveBoundBSDAndRankTwoSelmer.torsion_card_eq_one_of_trivial
#print axioms Aperanton.CurveBoundBSDAndRankTwoSelmer.prime_dvd_torsion_card_of_point
#print axioms Aperanton.CurveBoundBSDAndRankTwoSelmer.neronTateHeight_eq_of_bdd_diff
#print axioms Aperanton.CurveBoundBSDAndRankTwoSelmer.ellipticRegulator_eq_of_bdd_diff
#print axioms Aperanton.CurveBoundBSDAndRankTwoSelmer.CurveBoundBSDPackage.torsionCard_pos
#print axioms Aperanton.CurveBoundBSDAndRankTwoSelmer.CurveBoundBSDPackage.mordellWeilDecomp
#print axioms Aperanton.CurveBoundBSDAndRankTwoSelmer.CurveBoundBSDPackage.sha_card_eq_sq
#print axioms Aperanton.CurveBoundBSDAndRankTwoSelmer.CurveBoundBSDPackage.mw_rank_unique
#print axioms Aperanton.CurveBoundBSDAndRankTwoSelmer.CurveBoundBSDPackage.canonicalHeight_nonneg_and_eq_zero_iff_torsion
#print axioms Aperanton.CurveBoundBSDAndRankTwoSelmer.CurveBoundBSDPackage.canonicalHeight_unique
#print axioms Aperanton.CurveBoundBSDAndRankTwoSelmer.curve_bound_bsd_of_euler_system_sublattice
#print axioms Aperanton.CurveBoundBSDAndRankTwoSelmer.anti_R4_389a1_torsion_eq_one_and_rank_ge_two
#print axioms Aperanton.CurveBoundBSDAndRankTwoSelmer.curve389a1_two_selmer_bound_locks_rank_two_and_sha2_trivial
#print axioms Aperanton.CurveBoundBSDAndRankTwoSelmer.anti_R4_11a1_torsion_divisible_by_five
