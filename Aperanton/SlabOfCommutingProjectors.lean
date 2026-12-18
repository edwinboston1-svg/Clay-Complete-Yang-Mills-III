/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Mathlib
import Aperanton.AllCompactSimpleLieGroups
import Aperanton.WilsonLatticeGroup4D

/-!
# The slab of commuting projectors, the trace of the group algebra, and the Lagrangian subgroups

Page: `DOCS/III-HEXAPYLON-THE-SIX-GATES-PREREGISTRATION.md`, Gate 5 (G5-a to G5-d), staked at
`9837918ba0` before this file existed.

A gauge theory of a finite abelian group on a complex is two maps of composite zero: the fields
are the cochains of one degree, a gauge transformation is a translation by a coboundary, and the
flux of a field is its coboundary. On the functions of the fields, the average over the gauge
translations at a cell and the indicator of zero flux at a cell are projectors, and every two of
them commute, because the composite of the two maps is zero. This file proves that for every such
pair of maps, builds the slab `[0, 1] × (ℤ/N)⁴` of five dimensions as a prism over a torus, and
places beside it the positivity of the canonical trace of a group algebra and the subgroups
`Z' × Ann(Z')` of a finite abelian group and its dual.

## What this file proves
* Part 1. `gaugeProj`, `fluxProj`; `gaugeProj_idem`, `fluxProj_idem`, `gaugeProj_comm`,
  `fluxProj_comm`, `gaugeProj_fluxProj_comm` (from `d₁ ∘ d₀ = 0`), `gaugeProj_form`,
  `fluxProj_form` (self-adjoint for the counting form), `gaugeProj_expect_nonneg`,
  `fluxProj_expect_nonneg`.
* Part 2. `Cx` (four groups of cochains and three coboundaries), `Dir`, `prismStep`,
  `prismStep_comp` (two consecutive coboundaries of a prism compose to zero), `prism`, `point`,
  `circle`, `interval`, `torus`, `slab`; `card_torus` (`C(n, k) · N ^ n` cells of degree `k`),
  `card_slab_five` (`2 N⁴`, `9 N⁴`, `16 N⁴`, `14 N⁴`); `Cx.commuting_projectors` (the fields of
  degree two: the theory of a two-form), `Cx.commuting_projectors_one` (the fields of degree one).
* Part 3. `conv`, `adj`, `tr`; `tr_conv_comm` (a trace), `tr_adj_conv` (the trace of `t* t` is the
  sum of the squares of the moduli), `tr_adj_conv_nonneg`, `tr_adj_conv_eq_zero_iff` (faithful).
* Part 4. `annihilator`, `isotropic` (the pairing is trivial on `Z' × Ann(Z')`),
  `annihilatorEquiv` (the annihilator is the dual of the quotient), `card_mul_card_annihilator`
  (the order is `|Z|`), `mem_iff_forall_annihilator` (the annihilator of the annihilator),
  `lagrangian_perp` (`Z' × Ann(Z')` is its own orthogonal), `annihilator_bot`, `annihilator_top`.
* Part 5. `slab_and_wilson_weld`: the facts above beside the tree's
  `ymExpect4D_site_reflection_positive_axis` and
  `all_compact_simple_positive_coxeter_and_asymptotic_freedom`.

## What it does not prove
No theory in the continuum of five dimensions, and no functor: the weld is a conjunction, and no
statement of this file derives the reflection positivity of the weight of four dimensions from the
slab or the slab from it. The trace is that of the group algebra; the algebra of the lines of the
slab, twisted by the pairing, is not constructed.
-/

set_option autoImplicit false

namespace Aperanton.SlabOfCommutingProjectors

open Finset
open scoped ComplexConjugate

/-! ## Part 1. Commuting projectors from two maps of composite zero -/

section Projectors

variable {A : Type*} [AddCommGroup A] [Fintype A]
variable {I₀ I₁ I₂ : Type*} [Fintype I₁] [DecidableEq I₁] [DecidableEq I₀]

/-- The states: the complex functions of the fields `I₁ → A`. -/
abbrev State (A I₁ : Type*) : Type _ := (I₁ → A) → ℂ

/-- The counting form of two states. -/
def form (ψ χ : State A I₁) : ℂ := ∑ φ : I₁ → A, conj (ψ φ) * χ φ

/-- **The gauge projector at `i`**: the average over the translations by `d₀ (a at i)`. -/
noncomputable def gaugeProj (d₀ : (I₀ → A) →+ (I₁ → A)) (i : I₀) (ψ : State A I₁) : State A I₁ :=
  fun φ => (Fintype.card A : ℂ)⁻¹ * ∑ a : A, ψ (φ + d₀ (Pi.single i a))

/-- **The flux projector at `j`**: the indicator of `(d₁ φ) j = 0`. -/
def fluxProj [DecidableEq A] (d₁ : (I₁ → A) →+ (I₂ → A)) (j : I₂) (ψ : State A I₁) :
    State A I₁ :=
  fun φ => if d₁ φ j = 0 then ψ φ else 0

theorem card_ne_zero_complex : (Fintype.card A : ℂ) ≠ 0 := by
  exact_mod_cast (Fintype.card_pos (α := A)).ne'

omit [Fintype I₁] [DecidableEq I₁] in
/-- The gauge projector is idempotent. -/
theorem gaugeProj_idem (d₀ : (I₀ → A) →+ (I₁ → A)) (i : I₀) (ψ : State A I₁) :
    gaugeProj d₀ i (gaugeProj d₀ i ψ) = gaugeProj d₀ i ψ := by
  funext φ
  unfold gaugeProj
  have hinner : ∀ a : A, ∑ b : A, ψ (φ + d₀ (Pi.single i a) + d₀ (Pi.single i b)) =
      ∑ c : A, ψ (φ + d₀ (Pi.single i c)) := by
    intro a
    have h1 : ∀ b : A, ψ (φ + d₀ (Pi.single i a) + d₀ (Pi.single i b)) =
        ψ (φ + d₀ (Pi.single i (Equiv.addLeft a b))) := by
      intro b
      rw [Equiv.coe_addLeft, Pi.single_add, map_add, add_assoc]
    simp_rw [h1]
    exact Equiv.sum_comp (Equiv.addLeft a) (fun c => ψ (φ + d₀ (Pi.single i c)))
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hc := card_ne_zero_complex (A := A)
  field_simp

omit [Fintype I₁] [DecidableEq I₁] in
/-- Two gauge projectors commute. -/
theorem gaugeProj_comm (d₀ : (I₀ → A) →+ (I₁ → A)) (i i' : I₀) (ψ : State A I₁) :
    gaugeProj d₀ i (gaugeProj d₀ i' ψ) = gaugeProj d₀ i' (gaugeProj d₀ i ψ) := by
  funext φ
  unfold gaugeProj
  congr 1
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [add_right_comm]

/-- The gauge projector is self-adjoint for the counting form. -/
theorem gaugeProj_form (d₀ : (I₀ → A) →+ (I₁ → A)) (i : I₀) (ψ χ : State A I₁) :
    form (gaugeProj d₀ i ψ) χ = form ψ (gaugeProj d₀ i χ) := by
  unfold form gaugeProj
  have hL : ∀ φ : I₁ → A,
      conj ((Fintype.card A : ℂ)⁻¹ * ∑ a : A, ψ (φ + d₀ (Pi.single i a))) * χ φ =
        (Fintype.card A : ℂ)⁻¹ * ∑ a : A, conj (ψ (φ + d₀ (Pi.single i a))) * χ φ := by
    intro φ
    rw [map_mul, map_sum, map_inv₀, Complex.conj_natCast, mul_assoc, Finset.sum_mul]
  have hR : ∀ φ : I₁ → A,
      conj (ψ φ) * ((Fintype.card A : ℂ)⁻¹ * ∑ a : A, χ (φ + d₀ (Pi.single i a))) =
        (Fintype.card A : ℂ)⁻¹ * ∑ a : A, conj (ψ φ) * χ (φ + d₀ (Pi.single i a)) := by
    intro φ
    rw [← mul_assoc, mul_comm (conj (ψ φ)), mul_assoc, Finset.mul_sum]
  simp_rw [hL, hR]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm, Finset.sum_comm (f := fun φ a => conj (ψ φ) * χ (φ + d₀ (Pi.single i a)))]
  rw [← Equiv.sum_comp (Equiv.neg A)
    (fun a => ∑ φ : I₁ → A, conj (ψ (φ + d₀ (Pi.single i a))) * χ φ)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Equiv.sum_comp (Equiv.addRight (d₀ (Pi.single i a)))
    (fun φ => conj (ψ (φ + d₀ (Pi.single i (Equiv.neg A a)))) * χ φ)]
  refine Finset.sum_congr rfl fun φ _ => ?_
  simp only [Equiv.neg_apply, Equiv.coe_addRight, Pi.single_neg, map_neg]
  rw [add_neg_cancel_right]

variable [DecidableEq A]

omit [Fintype A] [Fintype I₁] [DecidableEq I₁] in
/-- The flux projector is idempotent. -/
theorem fluxProj_idem (d₁ : (I₁ → A) →+ (I₂ → A)) (j : I₂) (ψ : State A I₁) :
    fluxProj d₁ j (fluxProj d₁ j ψ) = fluxProj d₁ j ψ := by
  funext φ
  unfold fluxProj
  split_ifs <;> rfl

omit [Fintype A] [Fintype I₁] [DecidableEq I₁] in
/-- Two flux projectors commute. -/
theorem fluxProj_comm (d₁ : (I₁ → A) →+ (I₂ → A)) (j j' : I₂) (ψ : State A I₁) :
    fluxProj d₁ j (fluxProj d₁ j' ψ) = fluxProj d₁ j' (fluxProj d₁ j ψ) := by
  funext φ
  unfold fluxProj
  split_ifs <;> rfl

/-- The flux projector is self-adjoint for the counting form. -/
theorem fluxProj_form (d₁ : (I₁ → A) →+ (I₂ → A)) (j : I₂) (ψ χ : State A I₁) :
    form (fluxProj d₁ j ψ) χ = form ψ (fluxProj d₁ j χ) := by
  unfold form fluxProj
  refine Finset.sum_congr rfl fun φ _ => ?_
  split_ifs <;> simp

omit [Fintype I₁] [DecidableEq I₁] in
/-- **A gauge projector and a flux projector commute, because the composite of the two maps is
zero**: the translation by `d₀ x` does not move `d₁ φ`. -/
theorem gaugeProj_fluxProj_comm (d₀ : (I₀ → A) →+ (I₁ → A)) (d₁ : (I₁ → A) →+ (I₂ → A))
    (hdd : ∀ x, d₁ (d₀ x) = 0) (i : I₀) (j : I₂) (ψ : State A I₁) :
    gaugeProj d₀ i (fluxProj d₁ j ψ) = fluxProj d₁ j (gaugeProj d₀ i ψ) := by
  funext φ
  unfold gaugeProj fluxProj
  have hflux : ∀ a : A, d₁ (φ + d₀ (Pi.single i a)) j = d₁ φ j := by
    intro a
    rw [map_add, hdd, add_zero]
  simp_rw [hflux]
  by_cases h : d₁ φ j = 0
  · simp [h]
  · simp [h]

omit [AddCommGroup A] [DecidableEq A] in
/-- The counting form of a state with itself is a sum of squares. -/
theorem form_self_nonneg (ψ : State A I₁) : 0 ≤ (form ψ ψ).re ∧ (form ψ ψ).im = 0 := by
  unfold form
  have h : ∀ φ : I₁ → A, conj (ψ φ) * ψ φ = ((Complex.normSq (ψ φ) : ℝ) : ℂ) := by
    intro φ
    rw [mul_comm, Complex.mul_conj]
  simp_rw [h]
  rw [← Complex.ofReal_sum]
  exact ⟨by rw [Complex.ofReal_re]; exact Finset.sum_nonneg fun φ _ => Complex.normSq_nonneg _,
    Complex.ofReal_im _⟩

omit [DecidableEq A] in
/-- **The expectation of a gauge projector is nonnegative.** -/
theorem gaugeProj_expect_nonneg (d₀ : (I₀ → A) →+ (I₁ → A)) (i : I₀) (ψ : State A I₁) :
    0 ≤ (form ψ (gaugeProj d₀ i ψ)).re := by
  have h : form ψ (gaugeProj d₀ i ψ) = form (gaugeProj d₀ i ψ) (gaugeProj d₀ i ψ) := by
    rw [gaugeProj_form, gaugeProj_idem]
  rw [h]
  exact (form_self_nonneg _).1

/-- **The expectation of a flux projector is nonnegative.** -/
theorem fluxProj_expect_nonneg (d₁ : (I₁ → A) →+ (I₂ → A)) (j : I₂) (ψ : State A I₁) :
    0 ≤ (form ψ (fluxProj d₁ j ψ)).re := by
  have h : form ψ (fluxProj d₁ j ψ) = form (fluxProj d₁ j ψ) (fluxProj d₁ j ψ) := by
    rw [fluxProj_form, fluxProj_idem]
  rw [h]
  exact (form_self_nonneg _).1

end Projectors

/-! ## Part 2. Four groups of cochains, the prism over a direction, the torus and the slab -/

/-- Four consecutive groups of cochains with coefficients in `A`, and their three coboundaries. -/
structure Cx (A : Type*) [AddCommGroup A] where
  /-- The cells of the lowest degree. -/
  K0 : Type
  /-- The cells one degree up. -/
  K1 : Type
  /-- The cells two degrees up. -/
  K2 : Type
  /-- The cells three degrees up. -/
  K3 : Type
  [fin0 : Fintype K0]
  [fin1 : Fintype K1]
  [fin2 : Fintype K2]
  [fin3 : Fintype K3]
  [dec0 : DecidableEq K0]
  [dec1 : DecidableEq K1]
  [dec2 : DecidableEq K2]
  [dec3 : DecidableEq K3]
  /-- The first coboundary. -/
  d0 : (K0 → A) →+ (K1 → A)
  /-- The second coboundary. -/
  d1 : (K1 → A) →+ (K2 → A)
  /-- The third coboundary. -/
  d2 : (K2 → A) →+ (K3 → A)
  d1_d0 : ∀ f, d1 (d0 f) = 0
  d2_d1 : ∀ φ, d2 (d1 φ) = 0

attribute [instance] Cx.fin0 Cx.fin1 Cx.fin2 Cx.fin3 Cx.dec0 Cx.dec1 Cx.dec2 Cx.dec3

/-- A direction: layers, and steps from one layer to another. -/
structure Dir where
  /-- The layers. -/
  L : Type
  /-- The steps. -/
  E : Type
  [finL : Fintype L]
  [finE : Fintype E]
  [decL : DecidableEq L]
  [decE : DecidableEq E]
  /-- The layer a step leaves. -/
  src : E → L
  /-- The layer a step reaches. -/
  tgt : E → L

attribute [instance] Dir.finL Dir.finE Dir.decL Dir.decE

section Prism

variable {A : Type*} [AddCommGroup A]

/-- **The coboundary of the prism over a direction**, from a coboundary `up` of the base and the
coboundary `low` one degree below it: on a cell in a layer it is `up` within the layer; on a cell
swept along a step it is the difference of the two ends minus `low` along the step. -/
def prismStep {Ka Kb Kc : Type} (D : Dir) (low : (Ka → A) →+ (Kb → A))
    (up : (Kb → A) →+ (Kc → A)) :
    ((Kb × D.L ⊕ Ka × D.E) → A) →+ ((Kc × D.L ⊕ Kb × D.E) → A) where
  toFun φ := Sum.elim (fun c => up (fun e => φ (Sum.inl (e, c.2))) c.1)
    (fun c => φ (Sum.inl (c.1, D.tgt c.2)) - φ (Sum.inl (c.1, D.src c.2)) -
      low (fun v => φ (Sum.inr (v, c.2))) c.1)
  map_zero' := by
    funext c
    rcases c with c | c
    · change up (0 : Kb → A) c.1 = 0
      rw [map_zero]
      rfl
    · change (0 : A) - 0 - low (0 : Ka → A) c.1 = 0
      rw [map_zero]
      simp
  map_add' φ φ' := by
    funext c
    rcases c with c | c
    · change up ((fun e => φ (Sum.inl (e, c.2))) + (fun e => φ' (Sum.inl (e, c.2)))) c.1 = _
      rw [map_add]
      rfl
    · change (φ (Sum.inl (c.1, D.tgt c.2)) + φ' (Sum.inl (c.1, D.tgt c.2))) -
          (φ (Sum.inl (c.1, D.src c.2)) + φ' (Sum.inl (c.1, D.src c.2))) -
          low ((fun v => φ (Sum.inr (v, c.2))) + (fun v => φ' (Sum.inr (v, c.2)))) c.1 =
        (φ (Sum.inl (c.1, D.tgt c.2)) - φ (Sum.inl (c.1, D.src c.2)) -
          low (fun v => φ (Sum.inr (v, c.2))) c.1) +
        (φ' (Sum.inl (c.1, D.tgt c.2)) - φ' (Sum.inl (c.1, D.src c.2)) -
          low (fun v => φ' (Sum.inr (v, c.2))) c.1)
      rw [map_add, Pi.add_apply]
      abel

/-- **Two consecutive coboundaries of the prism compose to zero.** -/
theorem prismStep_comp {Ka Kb Kc Kd : Type} (D : Dir) (low : (Ka → A) →+ (Kb → A))
    (mid : (Kb → A) →+ (Kc → A)) (up : (Kc → A) →+ (Kd → A))
    (h1 : ∀ f, mid (low f) = 0) (h2 : ∀ f, up (mid f) = 0) (φ : (Kb × D.L ⊕ Ka × D.E) → A) :
    prismStep D mid up (prismStep D low mid φ) = 0 := by
  funext c
  rcases c with c | c
  · change up (mid (fun e => φ (Sum.inl (e, c.2)))) c.1 = 0
    rw [h2]
    rfl
  · change mid (fun e => φ (Sum.inl (e, D.tgt c.2))) c.1 -
        mid (fun e => φ (Sum.inl (e, D.src c.2))) c.1 -
        mid ((fun e => φ (Sum.inl (e, D.tgt c.2))) - (fun e => φ (Sum.inl (e, D.src c.2))) -
          low (fun v => φ (Sum.inr (v, c.2)))) c.1 = 0
    rw [map_sub, map_sub, h1]
    simp

/-- **The prism of four groups of cochains over a direction.** -/
def prism (X : Cx A) (D : Dir) : Cx A where
  K0 := X.K0 × D.L ⊕ Empty × D.E
  K1 := X.K1 × D.L ⊕ X.K0 × D.E
  K2 := X.K2 × D.L ⊕ X.K1 × D.E
  K3 := X.K3 × D.L ⊕ X.K2 × D.E
  d0 := prismStep D (0 : (Empty → A) →+ (X.K0 → A)) X.d0
  d1 := prismStep D X.d0 X.d1
  d2 := prismStep D X.d1 X.d2
  d1_d0 := prismStep_comp D 0 X.d0 X.d1 (fun _ => map_zero _) X.d1_d0
  d2_d1 := prismStep_comp D X.d0 X.d1 X.d2 X.d1_d0 X.d2_d1

/-- The point. -/
def point : Cx A where
  K0 := Unit
  K1 := Empty
  K2 := Empty
  K3 := Empty
  d0 := 0
  d1 := 0
  d2 := 0
  d1_d0 := fun _ => rfl
  d2_d1 := fun _ => rfl

/-- The circle of `N` steps. -/
def circle (N : ℕ) [NeZero N] : Dir where
  L := ZMod N
  E := ZMod N
  src := id
  tgt := fun x => x + 1

/-- The interval: two layers and one step. -/
def interval : Dir where
  L := Fin 2
  E := Unit
  src := fun _ => 0
  tgt := fun _ => 1

/-- **The torus of dimension `n` and side `N`**: the prism over the circle, `n` times. -/
def torus (N : ℕ) [NeZero N] : ℕ → Cx A
  | 0 => point
  | n + 1 => prism (torus N n) (circle N)

/-- **The slab** `[0, 1] ×` (the torus of dimension `n` and side `N`). -/
def slab (N : ℕ) [NeZero N] (n : ℕ) : Cx A := prism (torus N n) interval

theorem card_prism (X : Cx A) (D : Dir) :
    Fintype.card (prism X D).K0 = Fintype.card X.K0 * Fintype.card D.L ∧
      Fintype.card (prism X D).K1 =
        Fintype.card X.K1 * Fintype.card D.L + Fintype.card X.K0 * Fintype.card D.E ∧
      Fintype.card (prism X D).K2 =
        Fintype.card X.K2 * Fintype.card D.L + Fintype.card X.K1 * Fintype.card D.E ∧
      Fintype.card (prism X D).K3 =
        Fintype.card X.K3 * Fintype.card D.L + Fintype.card X.K2 * Fintype.card D.E := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change Fintype.card (X.K0 × D.L ⊕ Empty × D.E) = _
    simp
  · change Fintype.card (X.K1 × D.L ⊕ X.K0 × D.E) = _
    simp
  · change Fintype.card (X.K2 × D.L ⊕ X.K1 × D.E) = _
    simp
  · change Fintype.card (X.K3 × D.L ⊕ X.K2 × D.E) = _
    simp

/-- **The cells of the torus**: `C(n, k) · N ^ n` in degree `k`. -/
theorem card_torus (N : ℕ) [NeZero N] (n : ℕ) :
    Fintype.card (torus (A := A) N n).K0 = N ^ n ∧
      Fintype.card (torus (A := A) N n).K1 = n * N ^ n ∧
      Fintype.card (torus (A := A) N n).K2 = n.choose 2 * N ^ n ∧
      Fintype.card (torus (A := A) N n).K3 = n.choose 3 * N ^ n := by
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · change Fintype.card Unit = _
      simp
    · change Fintype.card Empty = _
      simp
    · change Fintype.card Empty = _
      simp
    · change Fintype.card Empty = _
      simp
  | succ n ih =>
    obtain ⟨h0, h1, h2, h3⟩ := ih
    obtain ⟨p0, p1, p2, p3⟩ := card_prism (torus (A := A) N n) (circle N)
    have hL : Fintype.card (circle N).L = N := ZMod.card N
    have hE : Fintype.card (circle N).E = N := ZMod.card N
    refine ⟨?_, ?_, ?_, ?_⟩
    · change Fintype.card (prism (torus (A := A) N n) (circle N)).K0 = _
      rw [p0, h0, hL, pow_succ]
    · change Fintype.card (prism (torus (A := A) N n) (circle N)).K1 = _
      rw [p1, h1, h0, hL, hE, pow_succ]
      ring
    · change Fintype.card (prism (torus (A := A) N n) (circle N)).K2 = _
      rw [p2, h2, h1, hL, hE, pow_succ, Nat.choose_succ_succ' n 1, Nat.choose_one_right]
      ring
    · change Fintype.card (prism (torus (A := A) N n) (circle N)).K3 = _
      rw [p3, h3, h2, hL, hE, pow_succ, Nat.choose_succ_succ' n 2]
      ring

/-- **The cells of the slab of five dimensions** `[0, 1] × (ℤ/N)⁴`: `2 N⁴` vertices, `9 N⁴` edges,
`16 N⁴` plaquettes, `14 N⁴` cubes. -/
theorem card_slab_five (N : ℕ) [NeZero N] :
    Fintype.card (slab (A := A) N 4).K0 = 2 * N ^ 4 ∧
      Fintype.card (slab (A := A) N 4).K1 = 9 * N ^ 4 ∧
      Fintype.card (slab (A := A) N 4).K2 = 16 * N ^ 4 ∧
      Fintype.card (slab (A := A) N 4).K3 = 14 * N ^ 4 := by
  obtain ⟨h0, h1, h2, h3⟩ := card_torus (A := A) N 4
  obtain ⟨p0, p1, p2, p3⟩ := card_prism (torus (A := A) N 4) interval
  have hL : Fintype.card interval.L = 2 := Fintype.card_fin 2
  have hE : Fintype.card interval.E = 1 := Fintype.card_unit
  have c2 : Nat.choose 4 2 = 6 := by decide
  have c3 : Nat.choose 4 3 = 4 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · change Fintype.card (prism (torus (A := A) N 4) interval).K0 = _
    rw [p0, h0, hL]
    ring
  · change Fintype.card (prism (torus (A := A) N 4) interval).K1 = _
    rw [p1, h1, h0, hL, hE]
    ring
  · change Fintype.card (prism (torus (A := A) N 4) interval).K2 = _
    rw [p2, h2, h1, hL, hE, c2]
    ring
  · change Fintype.card (prism (torus (A := A) N 4) interval).K3 = _
    rw [p3, h3, h2, hL, hE, c3, c2]
    ring

end Prism

section CxProjectors

variable {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]

/-- **THE COMMUTING PROJECTORS OF THE FIELDS OF DEGREE TWO**: on the functions of the cochains of
degree two of any four groups of cochains, the gauge projectors of the cells of degree one and the
flux projectors of the cells of degree three are idempotent, self-adjoint for the counting form,
commute two by two, and have nonnegative expectations. -/
theorem Cx.commuting_projectors (X : Cx A) (i i' : X.K1) (j j' : X.K3) (ψ χ : State A X.K2) :
    gaugeProj X.d1 i (gaugeProj X.d1 i ψ) = gaugeProj X.d1 i ψ ∧
      fluxProj X.d2 j (fluxProj X.d2 j ψ) = fluxProj X.d2 j ψ ∧
      gaugeProj X.d1 i (gaugeProj X.d1 i' ψ) = gaugeProj X.d1 i' (gaugeProj X.d1 i ψ) ∧
      fluxProj X.d2 j (fluxProj X.d2 j' ψ) = fluxProj X.d2 j' (fluxProj X.d2 j ψ) ∧
      gaugeProj X.d1 i (fluxProj X.d2 j ψ) = fluxProj X.d2 j (gaugeProj X.d1 i ψ) ∧
      form (gaugeProj X.d1 i ψ) χ = form ψ (gaugeProj X.d1 i χ) ∧
      form (fluxProj X.d2 j ψ) χ = form ψ (fluxProj X.d2 j χ) ∧
      0 ≤ (form ψ (gaugeProj X.d1 i ψ)).re ∧ 0 ≤ (form ψ (fluxProj X.d2 j ψ)).re :=
  ⟨gaugeProj_idem _ _ _, fluxProj_idem _ _ _, gaugeProj_comm _ _ _ _, fluxProj_comm _ _ _ _,
    gaugeProj_fluxProj_comm _ _ X.d2_d1 _ _ _, gaugeProj_form _ _ _ _, fluxProj_form _ _ _ _,
    gaugeProj_expect_nonneg _ _ _, fluxProj_expect_nonneg _ _ _⟩

/-- **THE COMMUTING PROJECTORS OF THE FIELDS OF DEGREE ONE.** -/
theorem Cx.commuting_projectors_one (X : Cx A) (i i' : X.K0) (j j' : X.K2)
    (ψ χ : State A X.K1) :
    gaugeProj X.d0 i (gaugeProj X.d0 i ψ) = gaugeProj X.d0 i ψ ∧
      fluxProj X.d1 j (fluxProj X.d1 j ψ) = fluxProj X.d1 j ψ ∧
      gaugeProj X.d0 i (gaugeProj X.d0 i' ψ) = gaugeProj X.d0 i' (gaugeProj X.d0 i ψ) ∧
      fluxProj X.d1 j (fluxProj X.d1 j' ψ) = fluxProj X.d1 j' (fluxProj X.d1 j ψ) ∧
      gaugeProj X.d0 i (fluxProj X.d1 j ψ) = fluxProj X.d1 j (gaugeProj X.d0 i ψ) ∧
      form (gaugeProj X.d0 i ψ) χ = form ψ (gaugeProj X.d0 i χ) ∧
      form (fluxProj X.d1 j ψ) χ = form ψ (fluxProj X.d1 j χ) ∧
      0 ≤ (form ψ (gaugeProj X.d0 i ψ)).re ∧ 0 ≤ (form ψ (fluxProj X.d1 j ψ)).re :=
  ⟨gaugeProj_idem _ _ _, fluxProj_idem _ _ _, gaugeProj_comm _ _ _ _, fluxProj_comm _ _ _ _,
    gaugeProj_fluxProj_comm _ _ X.d1_d0 _ _ _, gaugeProj_form _ _ _ _, fluxProj_form _ _ _ _,
    gaugeProj_expect_nonneg _ _ _, fluxProj_expect_nonneg _ _ _⟩

end CxProjectors

/-! ## Part 3. The canonical trace of the group algebra -/

section Trace

variable {G : Type*} [Group G] [Fintype G]

/-- The product of the group algebra. -/
def conv (s t : G → ℂ) : G → ℂ := fun g => ∑ h : G, s h * t (h⁻¹ * g)

/-- The adjoint of the group algebra. -/
def adj (t : G → ℂ) : G → ℂ := fun g => conj (t g⁻¹)

/-- The canonical trace: the coefficient at the unit. -/
def tr (t : G → ℂ) : ℂ := t 1

theorem tr_conv (s t : G → ℂ) : tr (conv s t) = ∑ h : G, s h * t h⁻¹ := by
  unfold tr conv
  simp

/-- **The canonical trace is a trace.** -/
theorem tr_conv_comm (s t : G → ℂ) : tr (conv s t) = tr (conv t s) := by
  rw [tr_conv, tr_conv, ← Equiv.sum_comp (Equiv.inv G)]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Equiv.inv_apply, inv_inv, mul_comm]

/-- **The trace of `t* t` is the sum of the squares of the moduli.** -/
theorem tr_adj_conv (t : G → ℂ) :
    tr (conv (adj t) t) = ((∑ g : G, Complex.normSq (t g) : ℝ) : ℂ) := by
  rw [tr_conv, ← Equiv.sum_comp (Equiv.inv G), Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Equiv.inv_apply, inv_inv]
  unfold adj
  rw [inv_inv, mul_comm, Complex.mul_conj]

/-- **The canonical trace is positive.** -/
theorem tr_adj_conv_nonneg (t : G → ℂ) :
    0 ≤ (tr (conv (adj t) t)).re ∧ (tr (conv (adj t) t)).im = 0 := by
  rw [tr_adj_conv]
  exact ⟨by rw [Complex.ofReal_re]; exact Finset.sum_nonneg fun g _ => Complex.normSq_nonneg _,
    Complex.ofReal_im _⟩

/-- **The canonical trace is faithful**: the trace of `t* t` vanishes only at `t = 0`. -/
theorem tr_adj_conv_eq_zero_iff (t : G → ℂ) : tr (conv (adj t) t) = 0 ↔ t = 0 := by
  rw [tr_adj_conv, Complex.ofReal_eq_zero,
    Finset.sum_eq_zero_iff_of_nonneg fun g _ => Complex.normSq_nonneg _]
  constructor
  · intro h
    funext g
    exact Complex.normSq_eq_zero.mp (h g (Finset.mem_univ g))
  · intro h g _
    rw [h]
    simp

end Trace

/-! ## Part 4. The Lagrangian subgroups of a finite abelian group and its dual -/

section Lagrangian

variable {Z : Type*} [AddCommGroup Z]

/-- **The annihilator of a subgroup**: the characters that are trivial on it. -/
def annihilator (Z' : AddSubgroup Z) : Subgroup (AddChar Z ℂ) where
  carrier := {χ | ∀ z ∈ Z', χ z = 1}
  one_mem' := fun z _ => AddChar.one_apply z
  mul_mem' := by
    intro χ χ' h h' z hz
    rw [AddChar.mul_apply, h z hz, h' z hz, mul_one]
  inv_mem' := by
    intro χ h z hz
    rw [AddChar.inv_apply, h (-z) (Z'.neg_mem hz)]

theorem mem_annihilator (Z' : AddSubgroup Z) (χ : AddChar Z ℂ) :
    χ ∈ annihilator Z' ↔ ∀ z ∈ Z', χ z = 1 := Iff.rfl

/-- **The pairing is trivial on `Z' × Ann(Z')`.** -/
theorem isotropic (Z' : AddSubgroup Z) {z z' : Z} {χ χ' : AddChar Z ℂ} (hz : z ∈ Z')
    (hz' : z' ∈ Z') (hχ : χ ∈ annihilator Z') (hχ' : χ' ∈ annihilator Z') :
    χ' z * χ z' = 1 := by
  rw [hχ' z hz, hχ z' hz', mul_one]

/-- A character that is trivial on a subgroup, as a character of the quotient. -/
def descend (Z' : AddSubgroup Z) (χ : AddChar Z ℂ) (h : ∀ z ∈ Z', χ z = 1) :
    AddChar (Z ⧸ Z') ℂ where
  toFun := fun q => Quotient.liftOn' q χ (by
    intro a b hab
    rw [QuotientAddGroup.leftRel_apply] at hab
    have hb : b = a + (-a + b) := by abel
    rw [hb, AddChar.map_add_eq_mul, h _ hab, mul_one])
  map_zero_eq_one' := AddChar.map_zero_eq_one χ
  map_add_eq_mul' := by
    intro a b
    induction a using Quotient.inductionOn' with
    | h a =>
      induction b using Quotient.inductionOn' with
      | h b => exact AddChar.map_add_eq_mul χ a b

/-- The pullback of a character of the quotient is trivial on the subgroup. -/
theorem pullback_mem (Z' : AddSubgroup Z) (ψ : AddChar (Z ⧸ Z') ℂ) :
    ψ.compAddMonoidHom (QuotientAddGroup.mk' Z') ∈ annihilator Z' := by
  intro z hz
  change ψ (QuotientAddGroup.mk' Z' z) = 1
  rw [QuotientAddGroup.mk'_apply, (QuotientAddGroup.eq_zero_iff z).mpr hz, AddChar.map_zero_eq_one]

/-- **The annihilator of a subgroup is the dual of the quotient.** -/
def annihilatorEquiv (Z' : AddSubgroup Z) : annihilator Z' ≃ AddChar (Z ⧸ Z') ℂ where
  toFun χ := descend Z' χ.1 χ.2
  invFun ψ := ⟨ψ.compAddMonoidHom (QuotientAddGroup.mk' Z'), pullback_mem Z' ψ⟩
  left_inv χ := by
    apply Subtype.ext
    ext z
    rfl
  right_inv ψ := by
    ext q
    induction q using Quotient.inductionOn' with
    | h a => rfl

variable [Finite Z]

/-- **THE ORDER OF `Z' × Ann(Z')` IS THE ORDER OF `Z`**: half of the logarithm of the order of
`Z × Ẑ`, the order of a Lagrangian subgroup. -/
theorem card_mul_card_annihilator (Z' : AddSubgroup Z) :
    Nat.card Z' * Nat.card (annihilator Z') = Nat.card Z := by
  classical
  have : Fintype (Z ⧸ Z') := Fintype.ofFinite _
  rw [Nat.card_congr (annihilatorEquiv Z'), Nat.card_eq_fintype_card (α := AddChar (Z ⧸ Z') ℂ),
    AddChar.card_eq, ← Nat.card_eq_fintype_card, mul_comm]
  exact (AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup Z').symm

/-- **The annihilator of the annihilator is the subgroup**: an element on which every character
of the annihilator is trivial lies in the subgroup. -/
theorem mem_iff_forall_annihilator (Z' : AddSubgroup Z) (z : Z) :
    z ∈ Z' ↔ ∀ χ ∈ annihilator Z', χ z = 1 := by
  constructor
  · intro hz χ hχ
    exact hχ z hz
  · intro h
    by_contra hz
    have hne : (QuotientAddGroup.mk z : Z ⧸ Z') ≠ 0 := by
      rwa [Ne, QuotientAddGroup.eq_zero_iff]
    obtain ⟨ψ, hψ⟩ := AddChar.exists_apply_ne_zero.mpr hne
    exact hψ (h _ (pullback_mem Z' ψ))

/-- **`Z' × Ann(Z')` IS ITS OWN ORTHOGONAL**: a pair `(z, χ)` pairs trivially with every member of
`Z' × Ann(Z')` exactly when it is a member. -/
theorem lagrangian_perp (Z' : AddSubgroup Z) (z : Z) (χ : AddChar Z ℂ) :
    (∀ z' ∈ Z', ∀ χ' ∈ annihilator Z', χ' z * χ z' = 1) ↔ z ∈ Z' ∧ χ ∈ annihilator Z' := by
  constructor
  · intro h
    refine ⟨(mem_iff_forall_annihilator Z' z).mpr fun χ' hχ' => ?_, fun z' hz' => ?_⟩
    · have h0 := h 0 Z'.zero_mem χ' hχ'
      rwa [AddChar.map_zero_eq_one, mul_one] at h0
    · have h1 := h z' hz' 1 (annihilator Z').one_mem
      rwa [AddChar.one_apply, one_mul] at h1
  · rintro ⟨hz, hχ⟩ z' hz' χ' hχ'
    exact isotropic Z' hz hz' hχ hχ'

omit [Finite Z] in
/-- At the trivial subgroup the annihilator is every character. -/
theorem annihilator_bot : annihilator (⊥ : AddSubgroup Z) = ⊤ := by
  ext χ
  simp only [mem_annihilator, AddSubgroup.mem_bot, Subgroup.mem_top, iff_true]
  rintro z rfl
  exact AddChar.map_zero_eq_one χ

omit [Finite Z] in
/-- At the whole group the annihilator is the trivial character. -/
theorem annihilator_top : annihilator (⊤ : AddSubgroup Z) = ⊥ := by
  ext χ
  simp only [mem_annihilator, AddSubgroup.mem_top, forall_true_left, Subgroup.mem_bot]
  constructor
  · intro h
    ext z
    rw [h z, AddChar.one_apply]
  · rintro rfl z
    exact AddChar.one_apply z

end Lagrangian

/-! ## Part 5. The weld with the four-dimensional weight -/

section Weld

open Aperanton.LatticeGaugeModel4D Aperanton.LatticeGroup4D Aperanton.AllCompactSimpleLieGroups

/-- **THE WELD.** Seven facts that hold together, for every valid compact simple type `R`, every
finite abelian group `Z` of the order of the centre of its simply connected group with a subgroup
`Z'`, every finite abelian group `A` of coefficients, every finite group `H`, and every compact
group `G` with a continuous class function: on the slab of five dimensions a gauge projector and a
flux projector of the fields of degree two commute and have nonnegative expectations; the
canonical trace of the algebra of `H` is nonnegative on `t* t`; the order of `Z' × Ann(Z')` is the
order of the centre; `11 h^∨ ≥ 22`; and the expectation of the Wilson weight on the periodic
lattice of four dimensions is reflection positive across every axis. -/
theorem slab_and_wilson_weld
    (R : CompactSimpleRootType) (hR : R.isValid)
    {Z : Type*} [AddCommGroup Z] [Finite Z] (Z' : AddSubgroup Z)
    (hZ : Nat.card Z = R.centerOrderSimplyConnected)
    {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A] (L : ℕ) [NeZero L]
    (i : (slab (A := A) L 4).K1) (j : (slab (A := A) L 4).K3)
    (ψ : State A (slab (A := A) L 4).K2)
    {H : Type*} [Group H] [Fintype H] (t : H → ℂ)
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Fin 4) {N : Fin 4 → ℕ} [∀ ν, NeZero (N ν)] {n : ℕ} (hNμ : N μ = 2 * n) (hn : 0 < n)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) {F : (Link4D N → G) → ℝ} (hF : Continuous F)
    (hF_supp : ∀ U V : Link4D N → G,
      (∀ e : Link4D N, ¬ isNegHalfLinkAxis μ n e → U e = V e) → F U = F V) :
    gaugeProj (slab (A := A) L 4).d1 i (fluxProj (slab (A := A) L 4).d2 j ψ) =
        fluxProj (slab (A := A) L 4).d2 j (gaugeProj (slab (A := A) L 4).d1 i ψ) ∧
      0 ≤ (form ψ (gaugeProj (slab (A := A) L 4).d1 i ψ)).re ∧
      0 ≤ (form ψ (fluxProj (slab (A := A) L 4).d2 j ψ)).re ∧
      0 ≤ (tr (conv (adj t) t)).re ∧
      Nat.card Z' * Nat.card (annihilator Z') = R.centerOrderSimplyConnected ∧
      22 ≤ R.oneLoopBetaNum ∧
      0 ≤ ymExpect4D G s β N (fun U ↦ F (reflLinkConfigAxis μ U) * F U) :=
  ⟨gaugeProj_fluxProj_comm _ _ (slab (A := A) L 4).d2_d1 _ _ _, gaugeProj_expect_nonneg _ _ _,
    fluxProj_expect_nonneg _ _ _, (tr_adj_conv_nonneg t).1,
    (card_mul_card_annihilator Z').trans hZ,
    (all_compact_simple_positive_coxeter_and_asymptotic_freedom R hR).2.2.2.1,
    ymExpect4D_site_reflection_positive_axis G μ hNμ hn hs hs_conj hs_inv β hF hF_supp⟩

end Weld

end Aperanton.SlabOfCommutingProjectors
