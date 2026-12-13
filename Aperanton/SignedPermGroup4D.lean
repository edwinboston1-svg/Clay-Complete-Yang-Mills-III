/-
  Aperanton/SignedPermGroup4D.lean -- ΚΥΒΟΣ (`kybos`), lane B2 of 2026-11-15, part 1:
  the signed permutations of the four axes as a group, and its action on the points of ℝ⁴.

  Serves: `DOCS/III-THE-HOT-WITNESS-AND-THE-TWO-FIELDS.md`, section 5i.  The lane was stopped
  by the model's safeguards after this module and wrote no page; the main desk landed the
  module as the lane left it, with this paragraph as the one change.  The statements 2 to 5 of
  the lane's list (the action on the sites, links and configurations of a lattice; the
  invariance of the Wilson expectation; the site reflection of every axis; reflection positivity
  through every axis) are NOT proved.

  What is proved here (kernel, no hypothesis):
    1. `SignedPerm4`: the pairs (permutation of the four axes, one sign for each axis), with the
       product that makes `(g • x) μ = ± x (g.perm μ)` a left action. It is a group
       (`instGroupSignedPerm4`) of 384 elements (`card_signedPerm4`).
    2. `toHyperoctahedral`: the same data read as `O4Restoration.HyperoctahedralPerm4`, and
       `smul_eq_actHyperoctahedral4`: the action on `Fin 4 → ℝ` IS
       `O4Restoration.actHyperoctahedral4`. The action is faithful (`eq_of_smul_eq`), so the
       product is the product of the signed permutation matrices and of nothing else.
    3. `toMatrix`, `toOrthogonal`: the matrix of an element, a homomorphism into
       `Matrix.orthogonalGroup (Fin 4) ℝ`, with `toMatrix_mulVec : toMatrix g *ᵥ x = g • x`.
    4. `ofPerm`, `permHom`, `reflAxis`: the permutations of the axes and the reflection of one
       axis as elements; `ofPerm_conj_reflAxis`: a permutation carries the reflection of one axis
       to the reflection of its image.
    5. `axis0Fix`: the subgroup of the elements that fix the unit vector of the axis `0`
       (`mem_axis0Fix_iff_smul`); it has 48 elements (`card_axis0Fix`).
  Nothing about a lattice or a measure is in this module.
-/
import Aperanton.O4EuclideanRestoration

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.flexible false
set_option linter.hashCommand false

namespace Aperanton.LatticeGroup4D

open Aperanton.O4Restoration

/-- A signed permutation of the four axes: a permutation `perm` of the axes and a sign for each
axis (`neg μ = true` is the sign `-`). It acts on a point `x` of `ℝ⁴` by
`(g • x) μ = ± x (g.perm μ)`. -/
@[ext]
structure SignedPerm4 where
  /-- The permutation of the axes: the coordinate `μ` of `g • x` is read at `perm μ`. -/
  perm : Equiv.Perm (Fin 4)
  /-- The signs: `neg μ = true` when the coordinate `μ` of `g • x` carries the sign `-`. -/
  neg : Fin 4 → Bool

namespace SignedPerm4

/-! ## 1. The group -/

instance instMulSignedPerm4 : Mul SignedPerm4 :=
  ⟨fun g h ↦ ⟨h.perm * g.perm, fun μ ↦ (g.neg μ).xor (h.neg (g.perm μ))⟩⟩

instance instOneSignedPerm4 : One SignedPerm4 := ⟨⟨1, fun _ ↦ false⟩⟩

instance instInvSignedPerm4 : Inv SignedPerm4 :=
  ⟨fun g ↦ ⟨g.perm⁻¹, fun μ ↦ g.neg (g.perm⁻¹ μ)⟩⟩

@[simp] lemma mul_perm (g h : SignedPerm4) : (g * h).perm = h.perm * g.perm := rfl

@[simp] lemma mul_neg_apply (g h : SignedPerm4) (μ : Fin 4) :
    (g * h).neg μ = (g.neg μ).xor (h.neg (g.perm μ)) := rfl

@[simp] lemma one_perm : (1 : SignedPerm4).perm = 1 := rfl

@[simp] lemma one_neg_apply (μ : Fin 4) : (1 : SignedPerm4).neg μ = false := rfl

@[simp] lemma inv_perm (g : SignedPerm4) : g⁻¹.perm = g.perm⁻¹ := rfl

@[simp] lemma inv_neg_apply (g : SignedPerm4) (μ : Fin 4) :
    g⁻¹.neg μ = g.neg (g.perm⁻¹ μ) := rfl

/-- **The signed permutations of the four axes form a group.** -/
instance instGroupSignedPerm4 : Group SignedPerm4 where
  mul_assoc a b c := by
    ext μ
    · simp only [mul_perm, Equiv.Perm.mul_apply]
    · simp only [mul_perm, mul_neg_apply, Equiv.Perm.mul_apply, Bool.xor_assoc]
  one_mul a := by
    ext μ
    · simp only [mul_perm, one_perm, mul_one]
    · simp only [mul_neg_apply, one_neg_apply, one_perm, Equiv.Perm.one_apply, Bool.false_xor]
  mul_one a := by
    ext μ
    · simp only [mul_perm, one_perm, one_mul]
    · simp only [mul_neg_apply, one_neg_apply, Bool.xor_false]
  inv_mul_cancel a := by
    ext μ
    · simp only [mul_perm, inv_perm, mul_inv_cancel, one_perm]
    · simp only [mul_neg_apply, inv_neg_apply, inv_perm, Bool.xor_self, one_neg_apply]

/-- The same data, read as a member of `O4Restoration.HyperoctahedralPerm4`. -/
def toHyperoctahedral : SignedPerm4 ≃ HyperoctahedralPerm4 where
  toFun g := (g.perm, g.neg)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] lemma toHyperoctahedral_fst (g : SignedPerm4) : (toHyperoctahedral g).1 = g.perm := rfl

@[simp] lemma toHyperoctahedral_snd (g : SignedPerm4) : (toHyperoctahedral g).2 = g.neg := rfl

instance instDecidableEqSignedPerm4 : DecidableEq SignedPerm4 :=
  toHyperoctahedral.decidableEq

instance instFintypeSignedPerm4 : Fintype SignedPerm4 :=
  Fintype.ofEquiv HyperoctahedralPerm4 toHyperoctahedral.symm

/-- **The group has 384 elements.** -/
theorem card_signedPerm4 : Fintype.card SignedPerm4 = 384 := by
  rw [Fintype.card_congr toHyperoctahedral, card_hyperoctahedralPerm4]

/-! ## 2. The action on the points of `ℝ⁴` -/

lemma sgn_true : (if (true : Bool) then (-1 : ℝ) else 1) = -1 := ite_eq_left rfl

lemma sgn_false : (if (false : Bool) then (-1 : ℝ) else 1) = 1 :=
  ite_eq_right Bool.false_ne_true

/-- **The action on the points of `ℝ⁴`**: it is `O4Restoration.actHyperoctahedral4`, and it is a
left action for the product of `SignedPerm4`. -/
instance instMulActionSignedPerm4 : MulAction SignedPerm4 (Fin 4 → ℝ) where
  smul g x := actHyperoctahedral4 (toHyperoctahedral g) x
  one_smul x := by
    funext μ
    show (if (1 : SignedPerm4).neg μ then (-1 : ℝ) else 1) * x ((1 : SignedPerm4).perm μ) = x μ
    rw [one_neg_apply, sgn_false, one_mul, one_perm, Equiv.Perm.one_apply]
  mul_smul g h x := by
    funext μ
    show (if (g * h).neg μ then (-1 : ℝ) else 1) * x ((g * h).perm μ) =
      (if g.neg μ then (-1 : ℝ) else 1) *
        ((if h.neg (g.perm μ) then (-1 : ℝ) else 1) * x (h.perm (g.perm μ)))
    rw [mul_neg_apply, mul_perm, Equiv.Perm.mul_apply]
    cases g.neg μ <;> cases h.neg (g.perm μ) <;>
      simp only [Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true, ↓reduceIte,
        Bool.false_eq_true, one_mul, neg_mul, neg_neg]

/-- **The action agrees with `O4Restoration.actHyperoctahedral4`.** -/
theorem smul_eq_actHyperoctahedral4 (g : SignedPerm4) (x : Fin 4 → ℝ) :
    g • x = actHyperoctahedral4 (toHyperoctahedral g) x := rfl

/-- The same statement read from the other side: the action of a member of
`HyperoctahedralPerm4` is the action of the group element with the same data. -/
theorem actHyperoctahedral4_eq_smul (p : HyperoctahedralPerm4) (x : Fin 4 → ℝ) :
    actHyperoctahedral4 p x = toHyperoctahedral.symm p • x := rfl

theorem smul_apply (g : SignedPerm4) (x : Fin 4 → ℝ) (μ : Fin 4) :
    (g • x) μ = (if g.neg μ then (-1 : ℝ) else 1) * x (g.perm μ) := rfl

/-- **The action is faithful**: two elements with the same action are equal. The group law of
`SignedPerm4` is therefore the composition of the maps `x ↦ g • x` and nothing else. -/
theorem eq_of_smul_eq {g h : SignedPerm4} (hgh : ∀ x : Fin 4 → ℝ, g • x = h • x) : g = h := by
  have key : ∀ μ : Fin 4, g.perm μ = h.perm μ ∧ g.neg μ = h.neg μ := by
    intro μ
    have hx : (if g.neg μ then (-1 : ℝ) else 1) * (((g.perm μ : ℕ) : ℝ) + 1) =
        (if h.neg μ then (-1 : ℝ) else 1) * (((h.perm μ : ℕ) : ℝ) + 1) :=
      congrFun (hgh (fun ν ↦ ((ν : ℕ) : ℝ) + 1)) μ
    have ha : (0 : ℝ) ≤ ((g.perm μ : ℕ) : ℝ) := Nat.cast_nonneg _
    have hb : (0 : ℝ) ≤ ((h.perm μ : ℕ) : ℝ) := Nat.cast_nonneg _
    have hval : ((g.perm μ : ℕ) : ℝ) = ((h.perm μ : ℕ) : ℝ) ∧ g.neg μ = h.neg μ := by
      cases hg : g.neg μ <;> cases hh : h.neg μ <;> rw [hg, hh] at hx <;>
        simp only [↓reduceIte, Bool.false_eq_true, one_mul, neg_mul] at hx
      · exact ⟨by linarith, rfl⟩
      · exfalso; linarith
      · exfalso; linarith
      · exact ⟨by linarith, rfl⟩
    exact ⟨Fin.ext (Nat.cast_injective hval.1), hval.2⟩
  exact SignedPerm4.ext (Equiv.ext fun μ ↦ (key μ).1) (funext fun μ ↦ (key μ).2)

instance instFaithfulSMulSignedPerm4 : FaithfulSMul SignedPerm4 (Fin 4 → ℝ) :=
  ⟨eq_of_smul_eq⟩

/-! ## 3. The matrices -/

/-- The matrix of a signed permutation: the row `μ` has the entry `±1` in the column
`g.perm μ`. -/
def toMatrix (g : SignedPerm4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun μ ν ↦ if g.perm μ = ν then (if g.neg μ then (-1 : ℝ) else 1) else 0

lemma toMatrix_apply (g : SignedPerm4) (μ ν : Fin 4) :
    toMatrix g μ ν = if g.perm μ = ν then (if g.neg μ then (-1 : ℝ) else 1) else 0 := rfl

/-- **The matrix acts as the group element.** -/
theorem toMatrix_mulVec (g : SignedPerm4) (x : Fin 4 → ℝ) :
    (toMatrix g).mulVec x = g • x := by
  funext μ
  rw [smul_apply]
  simp only [Matrix.mulVec, dotProduct, toMatrix_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

theorem toMatrix_one : toMatrix 1 = 1 := by
  ext μ ν
  rw [toMatrix_apply, one_neg_apply, sgn_false, one_perm, Equiv.Perm.one_apply,
    Matrix.one_apply]

theorem toMatrix_mul (g h : SignedPerm4) : toMatrix (g * h) = toMatrix g * toMatrix h := by
  ext μ ν
  have hrow : (toMatrix g * toMatrix h) μ ν =
      (if g.neg μ then (-1 : ℝ) else 1) * toMatrix h (g.perm μ) ν := by
    simp only [Matrix.mul_apply, toMatrix_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  rw [hrow, toMatrix_apply, toMatrix_apply, mul_neg_apply, mul_perm, Equiv.Perm.mul_apply]
  by_cases hν : h.perm (g.perm μ) = ν
  · rw [ite_eq_left hν, ite_eq_left hν]
    cases g.neg μ <;> cases h.neg (g.perm μ) <;>
      simp only [Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true, ↓reduceIte,
        Bool.false_eq_true, one_mul, neg_mul, neg_neg, mul_one]
  · rw [ite_eq_right hν, ite_eq_right hν, mul_zero]

theorem toMatrix_transpose (g : SignedPerm4) : (toMatrix g).transpose = toMatrix g⁻¹ := by
  ext μ ν
  rw [Matrix.transpose_apply, toMatrix_apply, toMatrix_apply, inv_neg_apply, inv_perm]
  by_cases hμ : g.perm ν = μ
  · have hν : g.perm⁻¹ μ = ν := by rw [Equiv.Perm.inv_eq_iff_eq, hμ]
    rw [ite_eq_left hμ, ite_eq_left hν, hν]
  · have hν : ¬ g.perm⁻¹ μ = ν := by
      intro h
      exact hμ (Equiv.Perm.eq_inv_iff_eq.mp h.symm)
    rw [ite_eq_right hμ, ite_eq_right hν]

/-- **The matrix of a signed permutation is orthogonal.** -/
theorem toMatrix_mem_orthogonalGroup (g : SignedPerm4) :
    toMatrix g ∈ Matrix.orthogonalGroup (Fin 4) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, toMatrix_transpose, ← toMatrix_mul, mul_inv_cancel,
    toMatrix_one]

/-- **The signed permutations as a subgroup of the orthogonal group of `ℝ⁴`**: a homomorphism
whose matrices act on the points as the group elements do (`toOrthogonal_mulVec`). -/
def toOrthogonal : SignedPerm4 →* Matrix.orthogonalGroup (Fin 4) ℝ where
  toFun g := ⟨toMatrix g, toMatrix_mem_orthogonalGroup g⟩
  map_one' := Subtype.ext toMatrix_one
  map_mul' g h := Subtype.ext (toMatrix_mul g h)

theorem toOrthogonal_mulVec (g : SignedPerm4) (x : Fin 4 → ℝ) :
    (toOrthogonal g).1.mulVec x = g • x := toMatrix_mulVec g x

theorem toOrthogonal_injective : Function.Injective toOrthogonal := by
  intro g h hgh
  refine eq_of_smul_eq fun x ↦ ?_
  rw [← toOrthogonal_mulVec, ← toOrthogonal_mulVec, hgh]

/-! ## 4. The permutations of the axes and the reflections of the axes, as elements -/

/-- The permutation of the coordinates by `σ`: `(ofPerm σ • x) μ = x (σ μ)`. -/
def ofPerm (σ : Equiv.Perm (Fin 4)) : SignedPerm4 := ⟨σ, fun _ ↦ false⟩

@[simp] lemma ofPerm_perm (σ : Equiv.Perm (Fin 4)) : (ofPerm σ).perm = σ := rfl

@[simp] lemma ofPerm_neg_apply (σ : Equiv.Perm (Fin 4)) (μ : Fin 4) :
    (ofPerm σ).neg μ = false := rfl

theorem ofPerm_smul (σ : Equiv.Perm (Fin 4)) (x : Fin 4 → ℝ) (μ : Fin 4) :
    (ofPerm σ • x) μ = x (σ μ) := by
  rw [smul_apply, ofPerm_neg_apply, sgn_false, one_mul, ofPerm_perm]

theorem ofPerm_one : ofPerm 1 = 1 := rfl

/-- `ofPerm` reverses the product: `x ↦ x ∘ σ` is a right action of the permutations. -/
theorem ofPerm_mul (σ τ : Equiv.Perm (Fin 4)) : ofPerm (σ * τ) = ofPerm τ * ofPerm σ := by
  ext μ
  · rfl
  · rfl

theorem ofPerm_inv (σ : Equiv.Perm (Fin 4)) : ofPerm σ⁻¹ = (ofPerm σ)⁻¹ := by
  ext μ
  · rfl
  · rfl

/-- The permutations of the axes as a subgroup: `σ ↦ ofPerm σ⁻¹`, a homomorphism, with
`(permHom σ • x) μ = x (σ⁻¹ μ)`. -/
def permHom : Equiv.Perm (Fin 4) →* SignedPerm4 where
  toFun σ := ofPerm σ⁻¹
  map_one' := by rw [inv_one, ofPerm_one]
  map_mul' σ τ := by rw [mul_inv_rev, ofPerm_mul]

theorem permHom_smul (σ : Equiv.Perm (Fin 4)) (x : Fin 4 → ℝ) (μ : Fin 4) :
    (permHom σ • x) μ = x (σ⁻¹ μ) := ofPerm_smul σ⁻¹ x μ

/-- The reflection of the axis `μ`. -/
def reflAxis (μ : Fin 4) : SignedPerm4 := ⟨1, fun ν ↦ decide (ν = μ)⟩

@[simp] lemma reflAxis_perm (μ : Fin 4) : (reflAxis μ).perm = 1 := rfl

@[simp] lemma reflAxis_neg_apply (μ ν : Fin 4) : (reflAxis μ).neg ν = decide (ν = μ) := rfl

theorem reflAxis_smul (μ : Fin 4) (x : Fin 4 → ℝ) (ν : Fin 4) :
    (reflAxis μ • x) ν = if ν = μ then -x ν else x ν := by
  rw [smul_apply, reflAxis_neg_apply, reflAxis_perm, Equiv.Perm.one_apply]
  by_cases h : ν = μ
  · rw [ite_eq_left h, decide_eq_true h, sgn_true, neg_one_mul]
  · rw [ite_eq_right h, decide_eq_false h, sgn_false, one_mul]

theorem reflAxis_mul_self (μ : Fin 4) : reflAxis μ * reflAxis μ = 1 := by
  ext ν
  · rfl
  · simp only [mul_neg_apply, reflAxis_neg_apply, reflAxis_perm, Equiv.Perm.one_apply,
      Bool.xor_self, one_neg_apply]

theorem reflAxis_inv (μ : Fin 4) : (reflAxis μ)⁻¹ = reflAxis μ :=
  inv_eq_of_mul_eq_one_left (reflAxis_mul_self μ)

/-- **A permutation of the axes carries the reflection of the axis `κ` to the reflection of the
axis `σ κ`.** -/
theorem ofPerm_conj_reflAxis (σ : Equiv.Perm (Fin 4)) (κ : Fin 4) :
    (ofPerm σ)⁻¹ * reflAxis κ * ofPerm σ = reflAxis (σ κ) := by
  ext ν
  · simp only [mul_perm, inv_perm, ofPerm_perm, reflAxis_perm, one_mul, mul_inv_cancel]
  · simp only [mul_neg_apply, inv_neg_apply, inv_perm, ofPerm_neg_apply, ofPerm_perm,
      reflAxis_neg_apply, mul_perm, reflAxis_perm, one_mul, Bool.false_xor, Bool.xor_false]
    by_cases h : ν = σ κ
    · have h' : σ⁻¹ ν = κ := by rw [Equiv.Perm.inv_eq_iff_eq, h]
      rw [decide_eq_true h, decide_eq_true h']
    · have h' : ¬ σ⁻¹ ν = κ := by
        intro e
        exact h (Equiv.Perm.inv_eq_iff_eq.mp e)
      rw [decide_eq_false h, decide_eq_false h']

/-! ## 5. The elements that fix the axis `0` -/

/-- The subgroup of the signed permutations that fix the unit vector of the axis `0`
(`mem_axis0Fix_iff_smul`): the signed permutations of the three other axes. -/
def axis0Fix : Subgroup SignedPerm4 where
  carrier := {g | g.perm 0 = 0 ∧ g.neg 0 = false}
  mul_mem' := by
    rintro g h ⟨hg1, hg2⟩ ⟨hh1, hh2⟩
    refine ⟨?_, ?_⟩
    · show (h.perm * g.perm) 0 = 0
      rw [Equiv.Perm.mul_apply, hg1, hh1]
    · show (g.neg 0).xor (h.neg (g.perm 0)) = false
      rw [hg1, hg2, hh2]
      rfl
  one_mem' := ⟨rfl, rfl⟩
  inv_mem' := by
    rintro g ⟨hg1, hg2⟩
    have h0 : g.perm⁻¹ 0 = 0 := by rw [Equiv.Perm.inv_eq_iff_eq, hg1]
    refine ⟨h0, ?_⟩
    show g.neg (g.perm⁻¹ 0) = false
    rw [h0, hg2]

theorem mem_axis0Fix (g : SignedPerm4) : g ∈ axis0Fix ↔ g.perm 0 = 0 ∧ g.neg 0 = false :=
  Iff.rfl

instance instDecidablePredMemAxis0Fix : DecidablePred (· ∈ axis0Fix) :=
  fun g ↦ inferInstanceAs (Decidable (g.perm 0 = 0 ∧ g.neg 0 = false))

/-- **The members of `axis0Fix` are the elements that fix the unit vector of the axis `0`.** -/
theorem mem_axis0Fix_iff_smul (g : SignedPerm4) :
    g ∈ axis0Fix ↔ g • (fun ν : Fin 4 ↦ if ν = 0 then (1 : ℝ) else 0) =
      fun ν : Fin 4 ↦ if ν = 0 then (1 : ℝ) else 0 := by
  constructor
  · rintro ⟨h1, h2⟩
    funext μ
    rw [smul_apply]
    by_cases hμ : μ = 0
    · subst hμ
      rw [h2, sgn_false, one_mul, ite_eq_left h1, ite_eq_left rfl]
    · have hne : g.perm μ ≠ 0 := by
        intro e
        exact hμ (g.perm.injective (e.trans h1.symm))
      rw [ite_eq_right hne, mul_zero, ite_eq_right hμ]
  · intro h
    have h0 : (if g.neg 0 then (-1 : ℝ) else 1) * (if g.perm 0 = 0 then (1 : ℝ) else 0) = 1 := by
      have := congrFun h 0
      rwa [smul_apply, ite_eq_left rfl] at this
    have hperm : g.perm 0 = 0 := by
      by_contra hne
      rw [ite_eq_right hne, mul_zero] at h0
      exact zero_ne_one h0
    refine ⟨hperm, ?_⟩
    rw [ite_eq_left hperm, mul_one] at h0
    cases hg : g.neg 0
    · rfl
    · rw [hg, sgn_true] at h0
      norm_num at h0

/-- The members of `axis0Fix`, as pairs of a permutation that fixes `0` and signs that are `+`
at `0`. -/
def axis0FixEquiv :
    axis0Fix ≃ {σ : Equiv.Perm (Fin 4) // σ 0 = 0} × {f : Fin 4 → Bool // f 0 = false} where
  toFun g := (⟨g.1.perm, ((mem_axis0Fix g.1).mp g.2).1⟩, ⟨g.1.neg, ((mem_axis0Fix g.1).mp g.2).2⟩)
  invFun p := ⟨⟨p.1.1, p.2.1⟩, (mem_axis0Fix _).mpr ⟨p.1.2, p.2.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The subgroup that fixes the axis `0` has 48 elements.** -/
theorem card_axis0Fix : Fintype.card axis0Fix = 48 := by
  rw [Fintype.card_congr axis0FixEquiv, Fintype.card_prod]
  have h1 : Fintype.card {σ : Equiv.Perm (Fin 4) // σ 0 = 0} = 6 := by decide
  have h2 : Fintype.card {f : Fin 4 → Bool // f 0 = false} = 8 := by decide
  rw [h1, h2]

theorem ofPerm_mem_axis0Fix {σ : Equiv.Perm (Fin 4)} (h : σ 0 = 0) : ofPerm σ ∈ axis0Fix :=
  ⟨h, rfl⟩

theorem reflAxis_mem_axis0Fix {μ : Fin 4} (h : μ ≠ 0) : reflAxis μ ∈ axis0Fix :=
  ⟨rfl, decide_eq_false (Ne.symm h)⟩

end SignedPerm4

end Aperanton.LatticeGroup4D

#print axioms Aperanton.LatticeGroup4D.SignedPerm4.instGroupSignedPerm4
#print axioms Aperanton.LatticeGroup4D.SignedPerm4.card_signedPerm4
#print axioms Aperanton.LatticeGroup4D.SignedPerm4.instMulActionSignedPerm4
#print axioms Aperanton.LatticeGroup4D.SignedPerm4.smul_eq_actHyperoctahedral4
#print axioms Aperanton.LatticeGroup4D.SignedPerm4.eq_of_smul_eq
#print axioms Aperanton.LatticeGroup4D.SignedPerm4.toOrthogonal
#print axioms Aperanton.LatticeGroup4D.SignedPerm4.toOrthogonal_mulVec
#print axioms Aperanton.LatticeGroup4D.SignedPerm4.toOrthogonal_injective
#print axioms Aperanton.LatticeGroup4D.SignedPerm4.permHom
#print axioms Aperanton.LatticeGroup4D.SignedPerm4.ofPerm_conj_reflAxis
#print axioms Aperanton.LatticeGroup4D.SignedPerm4.mem_axis0Fix_iff_smul
#print axioms Aperanton.LatticeGroup4D.SignedPerm4.card_axis0Fix
