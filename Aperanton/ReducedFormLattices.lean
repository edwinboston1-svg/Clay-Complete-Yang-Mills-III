/-
  Aperanton/ReducedFormLattices.lean -- THE LATTICE OF A REDUCED FORM: `Λ = ℤa + ℤθ`, `θ = (b + s)/2`,
  `s² = −N`.  IT IS STABLE UNDER `ω = (t + s)/2`; THE INTEGER `a₂` IS A MAP OF THE LATTICE OF ONE FORM
  TO THE LATTICE OF ANOTHER; A HOMOTHETY OF THE LATTICES OF TWO REDUCED FORMS FORCES THE FORMS EQUAL;
  A HOMOTHETY OF THE LATTICE OF ONE REDUCED FORM TO ITSELF HAS ORDER DIVIDING `autOrderForm`.

  The page: DOCS/III-THE-SLOPE-DEFECT-PLAN-AT-THE-DESK-THE-ENERGY-DEFECT-LEMMA-NEEDS-A-LEVEL-COUNT.md,
  section 44 (staked before this module, commit 26303cc9a1).  Seat iii-6f, 2026-11-17.  The fourth module of the Lane 2
  glue.  It rests on `ReducedFormUnique` (RF1, RF3, RF4) and states every lattice lemma for a pair of
  periods `L` with a scale `e ≠ 0` and `z ∈ L ↔ e⁻¹ z ∈ ℤa + ℤθ`, the form in which the assembly
  holds the lattice of a good model.

    FL0 `int_lin_indep`, `inLat_indep`: `1, s` and `a, θ` are independent over `ℤ`.
    FL1 `inLat_stable`, `stable_of_form`: stability under `ω`.
    FL2 `isMap_of_forms`: the map `e₂ a₂ / e₁`, with dual multiple `a₁ a₂`.
    FL3 `homothety_matrix`, `form_eq_of_homothety`.
    FL4 `pow_autOrder_eq_one`.
    FL5 `formPair`, `mem_formPair`, `mem_scaled_formPair`.

  WHAT THIS IS NOT.  A statement on a curve.  `DeuringLiftAt p t` is not proved for any `p`, `t`.
  W = 0 (Gauss, Dedekind): the build is the earning.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
module

public import Mathlib
public import Aperanton.ReducedFormUnique
public import Aperanton.FrobeniusDescentAndDeuringLaw

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false

@[expose] public section

open scoped PeriodPair

namespace Aperanton.ReducedFormLattices

open Aperanton.DeuringLattice Aperanton.DeuringGroupoidMass Aperanton.ReducedFormUnique
  Aperanton.WeierstrassIsogeny Aperanton.FrobeniusDescentAndDeuringLaw

noncomputable section

/-- `θ = (b + s)/2`. -/
def thetaC (b : ℤ) (s : ℂ) : ℂ := ((b : ℂ) + s) / 2

/-- The lattice `ℤa + ℤθ` of the form `(a, b, ·)`. -/
def InLat (a b : ℤ) (s z : ℂ) : Prop := ∃ x y : ℤ, z = (x : ℂ) * a + y * thetaC b s

/-! ### FL0. Independence -/

/-- A root `s` of `X² + N`, `N > 0`, is not real. -/
theorem im_ne_zero_of_sq {s : ℂ} {N : ℤ} (hN : 0 < N) (hs : s ^ 2 = -(N : ℂ)) : s.im ≠ 0 := by
  intro h0
  have hre := congrArg Complex.re hs
  rw [sq] at hre
  simp only [Complex.mul_re, h0, mul_zero, sub_zero, Complex.neg_re, Complex.intCast_re] at hre
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  nlinarith [mul_self_nonneg s.re]

/-- `1` and `s` are independent over `ℤ`. -/
theorem int_lin_indep {s : ℂ} (hs : s.im ≠ 0) {m y : ℤ} (h : (m : ℂ) + y * s = 0) :
    m = 0 ∧ y = 0 := by
  have hy : y = 0 := by
    have him := congrArg Complex.im h
    simp only [Complex.add_im, Complex.intCast_im, Complex.mul_im, Complex.intCast_re, zero_mul,
      add_zero, zero_add, Complex.zero_im] at him
    rcases mul_eq_zero.mp him with h0 | h0
    · exact_mod_cast h0
    · exact absurd h0 hs
  subst hy
  simp only [Int.cast_zero, zero_mul, add_zero] at h
  exact ⟨Int.cast_eq_zero.mp h, rfl⟩

/-- `a` and `θ` are independent over `ℤ`. -/
theorem inLat_indep {a b : ℤ} (ha : a ≠ 0) {s : ℂ} (hs : s.im ≠ 0) {x y : ℤ}
    (h : (x : ℂ) * a + y * thetaC b s = 0) : x = 0 ∧ y = 0 := by
  have h2 : ((2 * x * a + y * b : ℤ) : ℂ) + y * s = 0 := by
    unfold thetaC at h
    push_cast
    linear_combination 2 * h
  obtain ⟨h3, hy⟩ := int_lin_indep hs h2
  subst hy
  have h4 : 2 * x * a = 0 := by linarith
  have h5 : x * a = 0 := by linarith
  exact ⟨(mul_eq_zero.mp h5).resolve_right ha, rfl⟩

/-! ### FL1. Stability under `ω` -/

/-- The lattice of a form of discriminant `−N` is stable under `ω = (t + s)/2`, `t ≡ b (mod 2)`. -/
theorem inLat_stable {a b c N t : ℤ} (hc : 4 * a * c = b ^ 2 + N) {s ω : ℂ}
    (hs : s ^ 2 = -(N : ℂ)) (hω : ω = ((t : ℂ) + s) / 2) (hpar : (2 : ℤ) ∣ t - b) {z : ℂ}
    (hz : InLat a b s z) : InLat a b s (ω * z) := by
  obtain ⟨k, hk⟩ := hpar
  obtain ⟨x, y, rfl⟩ := hz
  refine ⟨x * k - y * c, x * a + y * (b + k), ?_⟩
  have hcC : (4 : ℂ) * a * c = (b : ℂ) ^ 2 + N := by exact_mod_cast hc
  have hkC : (t : ℂ) - b = 2 * k := by exact_mod_cast hk
  rw [hω]
  unfold thetaC
  push_cast
  linear_combination ((y : ℂ) / 4) * hs + ((y : ℂ) / 4) * hcC +
    (((x : ℂ) * a + y * (((b : ℂ) + s) / 2)) / 2) * hkC

/-- The same for a pair of periods whose lattice is the lattice of the form, scaled. -/
theorem stable_of_form {a b c N t : ℤ} (hc : 4 * a * c = b ^ 2 + N) {s ω : ℂ}
    (hs : s ^ 2 = -(N : ℂ)) (hω : ω = ((t : ℂ) + s) / 2) (hpar : (2 : ℤ) ∣ t - b)
    (L : PeriodPair) {e : ℂ} (hL : ∀ z, z ∈ L.lattice ↔ InLat a b s (e⁻¹ * z)) :
    ∀ z ∈ L.lattice, ω * z ∈ L.lattice := by
  intro z hz
  rw [hL] at hz ⊢
  have h := inLat_stable hc hs hω hpar hz
  have e1 : e⁻¹ * (ω * z) = ω * (e⁻¹ * z) := by ring
  rw [e1]
  exact h

/-! ### FL2. The map of the lattice of one form to the lattice of another -/

/-- For two forms with `b₁ ≡ b₂ (mod 2)` and lattices scaled by `e₁`, `e₂`: `e₂ a₂ / e₁` is a map of
the first to the second with dual multiple `a₁ a₂`. -/
theorem isMap_of_forms {a₁ b₁ a₂ b₂ : ℤ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hpar : (2 : ℤ) ∣ b₁ - b₂) {s : ℂ} (L₁ L₂ : PeriodPair) {e₁ e₂ : ℂ} (he₁ : e₁ ≠ 0)
    (he₂ : e₂ ≠ 0) (hL₁ : ∀ z, z ∈ L₁.lattice ↔ InLat a₁ b₁ s (e₁⁻¹ * z))
    (hL₂ : ∀ z, z ∈ L₂.lattice ↔ InLat a₂ b₂ s (e₂⁻¹ * z)) :
    IsMap L₁ L₂ (e₂ * a₂ / e₁) (a₁ * a₂).toNat := by
  obtain ⟨d, hd⟩ := hpar
  have hdC : (b₁ : ℂ) - b₂ = 2 * d := by exact_mod_cast hd
  have ha₁C : (a₁ : ℂ) ≠ 0 := Int.cast_ne_zero.mpr ha₁.ne'
  have ha₂C : (a₂ : ℂ) ≠ 0 := Int.cast_ne_zero.mpr ha₂.ne'
  have hpos : 0 < a₁ * a₂ := mul_pos ha₁ ha₂
  have hn : (((a₁ * a₂).toNat : ℕ) : ℂ) = (a₁ : ℂ) * a₂ := by
    have h := Int.toNat_of_nonneg hpos.le
    have h' : ((((a₁ * a₂).toNat : ℕ) : ℤ) : ℂ) = ((a₁ * a₂ : ℤ) : ℂ) := by rw [h]
    rw [Int.cast_natCast] at h'
    rw [h']
    push_cast
    rfl
  refine ⟨div_ne_zero (mul_ne_zero he₂ ha₂C) he₁, by omega, ?_, ?_⟩
  · intro z hz
    rw [hL₁] at hz
    rw [hL₂]
    obtain ⟨x, y, hxy⟩ := hz
    refine ⟨x * a₁ + y * d, y * a₂, ?_⟩
    have e : e₂⁻¹ * (e₂ * a₂ / e₁ * z) = (a₂ : ℂ) * (e₁⁻¹ * z) := by
      field_simp
    rw [e, hxy]
    unfold thetaC
    push_cast
    linear_combination ((y : ℂ) * a₂ / 2) * hdC
  · intro w hw
    rw [hL₂] at hw
    rw [hL₁]
    obtain ⟨x, y, hxy⟩ := hw
    refine ⟨x * a₂ - y * d, y * a₁, ?_⟩
    have e : e₂⁻¹ * (e₂ * a₂ / e₁ * w) = (a₂ : ℂ) * (e₁⁻¹ * w) := by
      field_simp
    rw [e] at hxy
    have e' : e₁⁻¹ * ((((a₁ * a₂).toNat : ℕ) : ℂ) * w) = (a₁ : ℂ) * ((a₂ : ℂ) * (e₁⁻¹ * w)) := by
      rw [hn]
      ring
    rw [e', hxy]
    unfold thetaC
    push_cast
    linear_combination (-((y : ℂ) * a₁) / 2) * hdC

/-! ### FL3. A homothety is a substitution of determinant `1` -/

/-- **FL3, the matrix.** A homothety `ν` of the lattices of two reduced forms of discriminant `−N` is a
substitution of determinant `1` that carries the second form to the first. -/
theorem homothety_matrix {a₁ b₁ c₁ a₂ b₂ c₂ N : ℤ} (hN : 0 < N) (h₁ : IsRed a₁ b₁ c₁)
    (h₂ : IsRed a₂ b₂ c₂) (hc₁ : 4 * a₁ * c₁ = b₁ ^ 2 + N) (hc₂ : 4 * a₂ * c₂ = b₂ ^ 2 + N)
    {s : ℂ} (hs : s ^ 2 = -(N : ℂ)) {ν : ℂ} (hν : ν ≠ 0)
    (hhom : ∀ w, InLat a₁ b₁ s w ↔ InLat a₂ b₂ s (ν * w)) :
    ∃ α β γ δ : ℤ, ν * a₁ = α * a₂ + γ * thetaC b₂ s ∧
      ν * thetaC b₁ s = β * a₂ + δ * thetaC b₂ s ∧ α * δ - β * γ = 1 ∧
      ∀ X Y : ℤ, bq a₁ b₁ c₁ X Y = bq a₂ b₂ c₂ (α * X + β * Y) (γ * X + δ * Y) := by
  have him := im_ne_zero_of_sq hN hs
  have ha₁ := h₁.pos
  have ha₂ := h₂.pos
  -- the images of the basis of the first lattice
  obtain ⟨α, γ, hαγ⟩ := (hhom (a₁ : ℂ)).mp ⟨1, 0, by push_cast; ring⟩
  obtain ⟨β, δ, hβδ⟩ := (hhom (thetaC b₁ s)).mp ⟨0, 1, by push_cast; ring⟩
  -- the images back of the basis of the second lattice
  obtain ⟨α', γ', hα'⟩ := (hhom ((a₂ : ℂ) / ν)).mpr ⟨1, 0, by
    rw [mul_div_cancel₀ _ hν]
    push_cast
    ring⟩
  obtain ⟨β', δ', hβ'⟩ := (hhom (thetaC b₂ s / ν)).mpr ⟨0, 1, by
    rw [mul_div_cancel₀ _ hν]
    push_cast
    ring⟩
  -- the two matrices are inverse to each other
  have e1 : ((α' * α + γ' * β - 1 : ℤ) : ℂ) * a₂ + ((α' * γ + γ' * δ : ℤ) : ℂ) * thetaC b₂ s = 0 := by
    have h : (a₂ : ℂ) = ν * ((α' : ℂ) * a₁ + γ' * thetaC b₁ s) := by
      rw [← hα', mul_div_cancel₀ _ hν]
    push_cast
    linear_combination -h - (α' : ℂ) * hαγ - (γ' : ℂ) * hβδ
  have e2 : ((β' * α + δ' * β : ℤ) : ℂ) * a₂ + ((β' * γ + δ' * δ - 1 : ℤ) : ℂ) * thetaC b₂ s = 0 := by
    have h : thetaC b₂ s = ν * ((β' : ℂ) * a₁ + δ' * thetaC b₁ s) := by
      rw [← hβ', mul_div_cancel₀ _ hν]
    push_cast
    linear_combination -h - (β' : ℂ) * hαγ - (δ' : ℂ) * hβδ
  obtain ⟨e11, e12⟩ := inLat_indep ha₂.ne' him e1
  obtain ⟨e21, e22⟩ := inLat_indep ha₂.ne' him e2
  have hdd : (α * δ - β * γ) * (α' * δ' - γ' * β') = 1 := by
    linear_combination (β' * γ + δ' * δ) * e11 + e22 - (β' * α + δ' * β) * e12
  -- the two integer relations
  have key : ((2 * a₂ * b₁ * α + (b₁ * b₂ - N) * γ - 4 * a₁ * a₂ * β - 2 * a₁ * b₂ * δ : ℤ) : ℂ) +
      ((2 * a₂ * α + (b₁ + b₂) * γ - 2 * a₁ * δ : ℤ) : ℂ) * s = 0 := by
    unfold thetaC at hαγ hβδ
    push_cast
    linear_combination (-2 * ((b₁ : ℂ) + s)) * hαγ + (4 * (a₁ : ℂ)) * hβδ - (γ : ℂ) * hs
  obtain ⟨hR2, hR1⟩ := int_lin_indep him key
  have hR1' : 2 * a₁ * δ = 2 * a₂ * α + (b₁ + b₂) * γ := by linarith
  have hR2' : 2 * a₁ * β = (b₁ - b₂) * α - 2 * c₂ * γ := by
    have h : 2 * a₂ * ((b₁ - b₂) * α - 2 * c₂ * γ - 2 * a₁ * β) = 0 := by
      linear_combination hR2 - b₂ * hR1 - γ * hc₂
    have h' := (mul_eq_zero.mp h).resolve_left (by omega)
    linarith
  have hE : b₁ ^ 2 - 4 * a₁ * c₁ = b₂ ^ 2 - 4 * a₂ * c₂ := by linarith
  -- the determinant and the form
  have hdet : a₁ * (α * δ - β * γ) = bq a₂ b₂ c₂ α γ := by
    have h : 2 * (a₁ * (α * δ - β * γ)) = 2 * bq a₂ b₂ c₂ α γ := by
      unfold bq
      linear_combination α * hR1' - γ * hR2'
    linarith
  have hform : ∀ X Y : ℤ, a₁ * bq a₂ b₂ c₂ (α * X + β * Y) (γ * X + δ * Y) =
      bq a₂ b₂ c₂ α γ * bq a₁ b₁ c₁ X Y := by
    intro X Y
    have hP : 2 * a₁ * (α * X + β * Y) = 2 * a₁ * α * X + ((b₁ - b₂) * α - 2 * c₂ * γ) * Y := by
      linear_combination Y * hR2'
    have hQ : 2 * a₁ * (γ * X + δ * Y) = 2 * a₁ * γ * X + (2 * a₂ * α + (b₁ + b₂) * γ) * Y := by
      linear_combination Y * hR1'
    have h4 : 4 * a₁ ^ 2 * bq a₂ b₂ c₂ (α * X + β * Y) (γ * X + δ * Y) =
        bq a₂ b₂ c₂ (2 * a₁ * (α * X + β * Y)) (2 * a₁ * (γ * X + δ * Y)) := by
      unfold bq
      ring
    have h5 : bq a₂ b₂ c₂ (2 * a₁ * α * X + ((b₁ - b₂) * α - 2 * c₂ * γ) * Y)
        (2 * a₁ * γ * X + (2 * a₂ * α + (b₁ + b₂) * γ) * Y) =
        4 * a₁ * (bq a₂ b₂ c₂ α γ * bq a₁ b₁ c₁ X Y) := by
      unfold bq
      linear_combination ((a₂ * α ^ 2 + b₂ * α * γ + c₂ * γ ^ 2) * Y ^ 2) * hE
    rw [hP, hQ, h5] at h4
    have h6 : 4 * a₁ * (a₁ * bq a₂ b₂ c₂ (α * X + β * Y) (γ * X + δ * Y)) =
        4 * a₁ * (bq a₂ b₂ c₂ α γ * bq a₁ b₁ c₁ X Y) := by
      linear_combination h4
    exact mul_left_cancel₀ (by omega) h6
  -- the determinant is `1`
  have hd1 : α * δ - β * γ = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hdd with h | h
    · exact h
    · exfalso
      have hne : α ≠ 0 ∨ γ ≠ 0 := by
        by_contra hcon
        push Not at hcon
        rw [hcon.1, hcon.2] at h
        simp at h
      have hge := bq_ge h₂ hne
      rw [h] at hdet
      linarith
  refine ⟨α, β, γ, δ, ?_, ?_, hd1, ?_⟩
  · rw [hαγ]
  · rw [hβδ]
  · intro X Y
    have h := hform X Y
    rw [← hdet, hd1, mul_one] at h
    exact (mul_left_cancel₀ ha₁.ne' h).symm

/-- A scaled homothety: from `L₁ → L₂` by `ν` to the lattices of the forms by `e₂⁻¹ ν e₁`. -/
theorem inLat_hom_of_lattice_hom {a₁ b₁ a₂ b₂ : ℤ} {s : ℂ} (L₁ L₂ : PeriodPair) {e₁ e₂ : ℂ}
    (he₁ : e₁ ≠ 0) (hL₁ : ∀ z, z ∈ L₁.lattice ↔ InLat a₁ b₁ s (e₁⁻¹ * z))
    (hL₂ : ∀ z, z ∈ L₂.lattice ↔ InLat a₂ b₂ s (e₂⁻¹ * z)) {ν : ℂ}
    (hhom : ∀ w, w ∈ L₁.lattice ↔ ν * w ∈ L₂.lattice) :
    ∀ w, InLat a₁ b₁ s w ↔ InLat a₂ b₂ s (e₂⁻¹ * ν * e₁ * w) := by
  intro w
  have h := hhom (e₁ * w)
  rw [hL₁, hL₂] at h
  have e1 : e₁⁻¹ * (e₁ * w) = w := by field_simp
  have e2 : e₂⁻¹ * (ν * (e₁ * w)) = e₂⁻¹ * ν * e₁ * w := by ring
  rw [e1, e2] at h
  exact h

/-- **FL3.** Two reduced forms of `reducedForms N` whose lattices are homothetic are equal. -/
theorem form_eq_of_homothety {N : ℕ} (hN : 0 < N) {q₁ q₂ : Σ _a : ℤ, ℤ}
    (hq₁ : q₁ ∈ reducedForms N) (hq₂ : q₂ ∈ reducedForms N) {s : ℂ}
    (hs : s ^ 2 = -((N : ℤ) : ℂ)) (L₁ L₂ : PeriodPair) {e₁ e₂ : ℂ} (he₁ : e₁ ≠ 0)
    (he₂ : e₂ ≠ 0) (hL₁ : ∀ z, z ∈ L₁.lattice ↔ InLat q₁.1 q₁.2 s (e₁⁻¹ * z))
    (hL₂ : ∀ z, z ∈ L₂.lattice ↔ InLat q₂.1 q₂.2 s (e₂⁻¹ * z)) {ν : ℂ} (hν : ν ≠ 0)
    (hhom : ∀ w, w ∈ L₁.lattice ↔ ν * w ∈ L₂.lattice) : q₁ = q₂ := by
  obtain ⟨hr₁, hc₁⟩ := isRed_of_mem_reducedForms hq₁
  obtain ⟨hr₂, hc₂⟩ := isRed_of_mem_reducedForms hq₂
  have hN' : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN
  have hν' : e₂⁻¹ * ν * e₁ ≠ 0 := mul_ne_zero (mul_ne_zero (inv_ne_zero he₂) hν) he₁
  obtain ⟨α, β, γ, δ, -, -, hdet, hform⟩ := homothety_matrix hN' hr₁ hr₂ hc₁ hc₂ hs hν'
    (inLat_hom_of_lattice_hom L₁ L₂ he₁ hL₁ hL₂ hhom)
  obtain ⟨ha, hb, -⟩ := reduced_unique hr₂ hr₁ hdet hform
  obtain ⟨a₁, b₁⟩ := q₁
  obtain ⟨a₂, b₂⟩ := q₂
  simp only at ha hb
  subst ha hb
  rfl

/-! ### FL4. The homotheties of the lattice of one reduced form -/

/-- **FL4.** A homothety of the lattice of a member of `reducedForms N` to itself has order dividing
`autOrderForm N`. -/
theorem pow_autOrder_eq_one {N : ℕ} (hN : 0 < N) {q : Σ _a : ℤ, ℤ} (hq : q ∈ reducedForms N)
    {s : ℂ} (hs : s ^ 2 = -((N : ℤ) : ℂ)) (L : PeriodPair) {e : ℂ} (he : e ≠ 0)
    (hL : ∀ z, z ∈ L.lattice ↔ InLat q.1 q.2 s (e⁻¹ * z)) {ν : ℂ} (hν : ν ≠ 0)
    (hhom : ∀ w, w ∈ L.lattice ↔ ν * w ∈ L.lattice) : ν ^ autOrderForm N q = 1 := by
  obtain ⟨hr, hc⟩ := isRed_of_mem_reducedForms hq
  obtain ⟨a, b⟩ := q
  simp only at hr hc hL
  set c : ℤ := (b ^ 2 + (N : ℤ)) / (4 * a) with hcdef
  have hN' : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN
  have hhom' : ∀ w, InLat a b s w ↔ InLat a b s (ν * w) := by
    intro w
    have h := inLat_hom_of_lattice_hom L L he hL hL hhom w
    have e1 : e⁻¹ * ν * e * w = ν * w := by field_simp
    rw [e1] at h
    exact h
  obtain ⟨α, β, γ, δ, hαγ, -, hdet, hform⟩ := homothety_matrix hN' hr hr hc hc hs hν hhom'
  have haC : (a : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hr.pos.ne'
  have hcC : (4 : ℂ) * a * c = (b : ℂ) ^ 2 + ((N : ℤ) : ℂ) := by exact_mod_cast hc
  have hk : autOrderForm N ⟨a, b⟩ =
      if b = 0 ∧ a = c then 4 else if b = a ∧ a = c then 6 else 2 := rfl
  rcases automorph_cases hr hdet hform with ⟨rfl, -, rfl, -⟩ | ⟨rfl, -, rfl, -⟩ |
    ⟨hb0, hac, hcase⟩ | ⟨hba, hac, hcase⟩
  · -- the identity
    have h1 : ν = 1 := by
      apply mul_right_cancel₀ haC
      rw [hαγ]
      push_cast
      ring
    rw [h1, one_pow]
  · -- minus the identity
    have h1 : ν = -1 := by
      apply mul_right_cancel₀ haC
      rw [hαγ]
      push_cast
      ring
    rw [h1, hk]
    split_ifs <;> norm_num
  · -- `b = 0`, `a = c`: `ν² = −1`
    have hNC : ((N : ℤ) : ℂ) = 4 * (a : ℂ) ^ 2 := by
      rw [hb0, ← hac] at hcC
      linear_combination -hcC
    have h2 : (ν ^ 2 + 1) * (a : ℂ) ^ 2 = 0 := by
      rcases hcase with ⟨rfl, -, rfl, -⟩ | ⟨rfl, -, rfl, -⟩
      · rw [hb0] at hαγ
        unfold thetaC at hαγ
        push_cast at hαγ
        linear_combination (ν * a + s / 2) * hαγ + (1 / 4 : ℂ) * hs - (1 / 4 : ℂ) * hNC
      · rw [hb0] at hαγ
        unfold thetaC at hαγ
        push_cast at hαγ
        linear_combination (ν * a - s / 2) * hαγ + (1 / 4 : ℂ) * hs - (1 / 4 : ℂ) * hNC
    have h3 : ν ^ 2 = -1 := by
      have := (mul_eq_zero.mp h2).resolve_right (pow_ne_zero 2 haC)
      linear_combination this
    have h4 : ν ^ 4 = 1 := by
      have e4 : ν ^ 4 = (ν ^ 2) ^ 2 := by ring
      rw [e4, h3]
      norm_num
    rw [hk]
    split_ifs with hc1 hc2
    · exact h4
    · exact absurd ⟨hb0, hac⟩ hc1
    · exact absurd ⟨hb0, hac⟩ hc1
  · -- `b = a = c`: `ν` is a sixth root of unity
    have hNC : ((N : ℤ) : ℂ) = 3 * (a : ℂ) ^ 2 := by
      rw [hba, ← hac] at hcC
      linear_combination -hcC
    have hne : ¬ (b = 0 ∧ a = c) := by
      rintro ⟨h0, -⟩
      have := hr.pos
      omega
    -- `ζ = θ / a` satisfies `ζ² − ζ + 1 = 0`
    have hθ : thetaC b s ^ 2 = (a : ℂ) * thetaC b s - (a : ℂ) ^ 2 := by
      unfold thetaC
      rw [hba]
      linear_combination (1 / 4 : ℂ) * hs - (1 / 4 : ℂ) * hNC
    have h6 : (ν ^ 6 - 1) * (a : ℂ) ^ 6 = 0 := by
      rcases hcase with ⟨rfl, -, rfl, -⟩ | ⟨rfl, -, rfl, -⟩ | ⟨rfl, -, rfl, -⟩ | ⟨rfl, -, rfl, -⟩
      · -- `ν a = θ`
        have h1 : ν * a = thetaC b s := by
          rw [hαγ]
          push_cast
          ring
        have e : (ν ^ 6 - 1) * (a : ℂ) ^ 6 = (ν * a) ^ 6 - (a : ℂ) ^ 6 := by ring
        rw [e, h1]
        linear_combination (thetaC b s ^ 4 + (a : ℂ) * thetaC b s ^ 3 - (a : ℂ) ^ 3 * thetaC b s -
          (a : ℂ) ^ 4) * hθ
      · -- `ν a = −θ`
        have h1 : ν * a = -thetaC b s := by
          rw [hαγ]
          push_cast
          ring
        have e : (ν ^ 6 - 1) * (a : ℂ) ^ 6 = (ν * a) ^ 6 - (a : ℂ) ^ 6 := by ring
        rw [e, h1]
        linear_combination (thetaC b s ^ 4 + (a : ℂ) * thetaC b s ^ 3 - (a : ℂ) ^ 3 * thetaC b s -
          (a : ℂ) ^ 4) * hθ
      · -- `ν a = −a + θ`
        have h1 : ν * a = -(a : ℂ) + thetaC b s := by
          rw [hαγ]
          push_cast
          ring
        have e : (ν ^ 6 - 1) * (a : ℂ) ^ 6 = (ν * a) ^ 6 - (a : ℂ) ^ 6 := by ring
        rw [e, h1]
        linear_combination (thetaC b s ^ 4 - 5 * (a : ℂ) * thetaC b s ^ 3 +
          9 * (a : ℂ) ^ 2 * thetaC b s ^ 2 - 6 * (a : ℂ) ^ 3 * thetaC b s) * hθ
      · -- `ν a = a − θ`
        have h1 : ν * a = (a : ℂ) - thetaC b s := by
          rw [hαγ]
          push_cast
          ring
        have e : (ν ^ 6 - 1) * (a : ℂ) ^ 6 = (ν * a) ^ 6 - (a : ℂ) ^ 6 := by ring
        rw [e, h1]
        linear_combination (thetaC b s ^ 4 - 5 * (a : ℂ) * thetaC b s ^ 3 +
          9 * (a : ℂ) ^ 2 * thetaC b s ^ 2 - 6 * (a : ℂ) ^ 3 * thetaC b s) * hθ
    have h7 : ν ^ 6 = 1 := by
      have := (mul_eq_zero.mp h6).resolve_right (pow_ne_zero 6 haC)
      linear_combination this
    rw [hk]
    split_ifs with hc1
    · exact h7
    · exact absurd ⟨hba, hac⟩ hc1

/-! ### FL5. The lattice of a form as a pair of periods -/

/-- The pair of periods `(a, θ)`. -/
def formPair (a b : ℤ) (s : ℂ) (ha : a ≠ 0) (hs : s.im ≠ 0) : PeriodPair where
  ω₁ := a
  ω₂ := thetaC b s
  indep := LinearIndependent.pair_iff.mpr fun x y h => by
    have hθ : thetaC b s = ((1 / 2 : ℝ) : ℂ) * ((b : ℂ) + s) := by
      unfold thetaC
      push_cast
      ring
    have him := congrArg Complex.im h
    simp only [Complex.real_smul, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.intCast_im, Complex.intCast_re, zero_mul, mul_zero, add_zero,
      Complex.zero_im, hθ, zero_add] at him
    have hy : y = 0 := by
      rcases mul_eq_zero.mp him with h0 | h0
      · exact h0
      · rcases mul_eq_zero.mp h0 with h1 | h1
        · norm_num at h1
        · exact absurd h1 hs
    subst hy
    simp only [zero_smul, add_zero, Complex.real_smul] at h
    have hx : (x : ℂ) = 0 := (mul_eq_zero.mp h).resolve_right (Int.cast_ne_zero.mpr ha)
    exact ⟨Complex.ofReal_eq_zero.mp hx, rfl⟩

/-- The lattice of `formPair` is `ℤa + ℤθ`. -/
theorem mem_formPair (a b : ℤ) (s : ℂ) (ha : a ≠ 0) (hs : s.im ≠ 0) (z : ℂ) :
    z ∈ (formPair a b s ha hs).lattice ↔ InLat a b s z := by
  rw [PeriodPair.mem_lattice]
  constructor
  · rintro ⟨m, n, h⟩
    exact ⟨m, n, h.symm⟩
  · rintro ⟨m, n, h⟩
    exact ⟨m, n, h.symm⟩

/-- The lattice of the scaled `formPair`. -/
theorem mem_scaled_formPair (a b : ℤ) (s : ℂ) (ha : a ≠ 0) (hs : s.im ≠ 0) {e : ℂ} (he : e ≠ 0)
    (z : ℂ) :
    z ∈ (scalePeriodPair he (formPair a b s ha hs)).lattice ↔ InLat a b s (e⁻¹ * z) := by
  rw [mem_lattice_scalePeriodPair, mem_formPair]

end

end Aperanton.ReducedFormLattices

#print axioms Aperanton.ReducedFormLattices.isMap_of_forms
#print axioms Aperanton.ReducedFormLattices.homothety_matrix
#print axioms Aperanton.ReducedFormLattices.form_eq_of_homothety
#print axioms Aperanton.ReducedFormLattices.pow_autOrder_eq_one
#print axioms Aperanton.ReducedFormLattices.mem_scaled_formPair
