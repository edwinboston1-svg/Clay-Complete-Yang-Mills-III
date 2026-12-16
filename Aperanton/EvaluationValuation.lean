/-
  Aperanton/EvaluationValuation.lean

  THE EVALUATION OF A MAP AT A POINT IS A HOMOMORPHISM OF GROUPS IN THE MAP.

  Page: DOCS/III-THE-LANGLANDS-KERNEL-THE-HECKE-ALGEBRA-AT-A-PRIME-THE-SATAKE-TRANSFORM-IN-RANK-ONE-AND-THE-CENTRE-DUALITY.md,
  section 20.3, items EV1 to EV5, staked at a9fc1a898f before this file existed.  Seat iii-6f, 2026-11-16.

  It is the first half of the part C-a of the node C of the page's 20.2 (the dictionary from the points of a twist to
  maps on points).  A map to `y² = x³ + a x + b` from `y² = f(x)` is a point of the twist over `K(x)`; its value at a
  point `(x₀, y₀)` is the reduction of that point (`ReductionOfPoints`, along a local homomorphism) for the valuation
  ring of the fractions regular at `x₀`, whose residue map is the value at `x₀`, followed by a scaling by `y₀`.

  WHAT THIS FILE PROVES.  `K` a field, `x₀ ∈ K`.
    EV1  `evalSubring x₀ : ValuationSubring (RatFunc K)`: the fractions `g / h` with `h(x₀) ≠ 0`.
    EV2  `evalG x₀ : evalSubring x₀ →+* K`, `g / h ↦ g(x₀) / h(x₀)`; `evalG_surjective`; `instIsLocalHomEvalG`.
    EV3  `good_twist`: for `2 ≠ 0`, `4a³ + 27b² ≠ 0`, `f(x₀) ≠ 0`, the pair `(a f², b f³)` satisfies `Good` over
         `evalSubring x₀`; `curveK_eq_twist`; `evalG_coeff_a`, `evalG_coeff_b`: the reduced coefficients.
    EV4  `scaleHom`: `(X, Y) ↦ (X / u², Y / u³)` is a homomorphism of groups from the points of
         `y² = x³ + a u⁴ x + b u⁶` to the points of `y² = x³ + a x + b`.
    EV5  `evalAt`: for `y₀² = f(x₀)`, `y₀ ≠ 0`, the value at `(x₀, y₀)` of a point of the twist, a homomorphism of
         groups to the points of `y² = x³ + a x + b` over `K`.

  WHAT IT DOES NOT PROVE.  That evaluation commutes with reduction (the second half of C-a); the value at a point with
  `y₀ = 0`; composition; anything about L5.  Textbook mathematics, W = 0: the claim is the build.
-/
module

public import Mathlib
public import Aperanton.ReductionOfPoints
public import Aperanton.TwistDegree

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false

@[expose] public section

namespace Aperanton.EvaluationValuation

open IsLocalRing Polynomial Aperanton.ReductionOfPoints

noncomputable section

variable {K : Type*} [Field K] (x₀ : K)

/-! ### A. EV1: the fractions regular at `x₀` -/

/-- A polynomial over `K`, read in `K(x)`. -/
def emb : K[X] →+* RatFunc K := algebraMap K[X] (RatFunc K)

theorem emb_injective : Function.Injective (emb (K := K)) := RatFunc.algebraMap_injective K

theorem emb_ne_zero {h : K[X]} (hh : h.eval x₀ ≠ 0) : emb h ≠ 0 :=
  (map_ne_zero_iff _ emb_injective).mpr fun e => hh (by rw [e, eval_zero])

/-- A fraction `g / h` with `h(x₀) ≠ 0`. -/
abbrev RegularAt (r : RatFunc K) : Prop := ∃ g h : K[X], h.eval x₀ ≠ 0 ∧ r * emb h = emb g

theorem regularAt_zero : RegularAt x₀ (0 : RatFunc K) :=
  ⟨0, 1, by rw [eval_one]; exact one_ne_zero, by rw [map_zero, zero_mul]⟩

/-- **EV1.** The valuation ring of the fractions regular at `x₀`. -/
def evalSubring : ValuationSubring (RatFunc K) where
  carrier := {r | RegularAt x₀ r}
  mul_mem' := by
    rintro x y ⟨g₁, h₁, n₁, e₁⟩ ⟨g₂, h₂, n₂, e₂⟩
    change RegularAt x₀ (x * y)
    refine ⟨g₁ * g₂, h₁ * h₂, ?_, ?_⟩
    · rw [eval_mul]
      exact mul_ne_zero n₁ n₂
    · simp only [map_mul]
      rw [← e₁, ← e₂]
      ring
  one_mem' := by
    change RegularAt x₀ 1
    exact ⟨1, 1, by rw [eval_one]; exact one_ne_zero, by rw [map_one, mul_one]⟩
  add_mem' := by
    rintro x y ⟨g₁, h₁, n₁, e₁⟩ ⟨g₂, h₂, n₂, e₂⟩
    change RegularAt x₀ (x + y)
    refine ⟨g₁ * h₂ + h₁ * g₂, h₁ * h₂, ?_, ?_⟩
    · rw [eval_mul]
      exact mul_ne_zero n₁ n₂
    · simp only [map_mul, map_add]
      rw [← e₁, ← e₂]
      ring
  zero_mem' := regularAt_zero x₀
  neg_mem' := by
    rintro x ⟨g, h, n, e⟩
    change RegularAt x₀ (-x)
    exact ⟨-g, h, n, by rw [map_neg, ← e, neg_mul]⟩
  mem_or_inv_mem' := by
    intro r
    by_cases hr : r = 0
    · left
      rw [hr]
      exact regularAt_zero x₀
    · have hnum : emb r.num ≠ 0 := (map_ne_zero_iff _ emb_injective).mpr (RatFunc.num_ne_zero hr)
      have hden : emb r.denom ≠ 0 := (map_ne_zero_iff _ emb_injective).mpr r.denom_ne_zero
      have hr' : emb r.num / emb r.denom = r := RatFunc.num_div_denom r
      by_cases hd : r.denom.eval x₀ = 0
      · -- the denominator vanishes at `x₀`: the numerator does not, and the inverse is regular
        right
        change RegularAt x₀ r⁻¹
        have hn : r.num.eval x₀ ≠ 0 := by
          intro hn0
          obtain ⟨u, v, huv⟩ := RatFunc.isCoprime_num_denom r
          have h1 := congrArg (eval x₀) huv
          rw [eval_add, eval_mul, eval_mul, hn0, hd, mul_zero, mul_zero, add_zero, eval_one] at h1
          exact zero_ne_one h1
        have hkey : emb r.num = r * emb r.denom := (div_eq_iff hden).mp hr'
        refine ⟨r.denom, r.num, hn, ?_⟩
        rw [hkey, ← mul_assoc, inv_mul_cancel₀ hr, one_mul]
      · left
        change RegularAt x₀ r
        exact ⟨r.num, r.denom, hd, ((div_eq_iff hden).mp hr').symm⟩

theorem mem_evalSubring {r : RatFunc K} : r ∈ evalSubring x₀ ↔ RegularAt x₀ r := Iff.rfl

/-- A polynomial, as an element of the ring. -/
def polyE : K[X] →+* evalSubring x₀ where
  toFun p := ⟨emb p, (mem_evalSubring x₀).mpr
    ⟨p, 1, by rw [eval_one]; exact one_ne_zero, by rw [map_one, mul_one]⟩⟩
  map_one' := Subtype.ext (map_one emb)
  map_mul' p q := Subtype.ext (map_mul emb p q)
  map_zero' := Subtype.ext (map_zero emb)
  map_add' p q := Subtype.ext (map_add emb p q)

theorem coe_polyE (p : K[X]) : ((polyE x₀ p : evalSubring x₀) : RatFunc K) = emb p := rfl

/-- A polynomial that does not vanish at `x₀` is a unit of the ring. -/
theorem isUnit_polyE (h : K[X]) (hh : h.eval x₀ ≠ 0) : IsUnit (polyE x₀ h) := by
  have h0 : emb h ≠ 0 := emb_ne_zero x₀ hh
  have hinv : (emb h)⁻¹ ∈ evalSubring x₀ :=
    (mem_evalSubring x₀).mpr ⟨1, h, hh, by rw [map_one, inv_mul_cancel₀ h0]⟩
  exact IsUnit.of_mul_eq_one ⟨_, hinv⟩ (Subtype.ext (mul_inv_cancel₀ h0))

/-- A polynomial that vanishes at `x₀` is not. -/
theorem not_isUnit_polyE (g : K[X]) (hg : g.eval x₀ = 0) : ¬IsUnit (polyE x₀ g) := by
  intro hU
  obtain ⟨v, hv⟩ := hU.exists_right_inv
  obtain ⟨g', h', n', e'⟩ := (mem_evalSubring x₀).mp v.2
  have hv' : emb g * (v : RatFunc K) = 1 := congrArg Subtype.val hv
  have e2 : emb h' = emb (g * g') := by
    rw [map_mul, ← e', ← mul_assoc, hv', one_mul]
  have e3 : h' = g * g' := emb_injective e2
  exact n' (by rw [e3, eval_mul, hg, zero_mul])

/-! ### B. EV2: the value at `x₀` -/

/-- The value `g(x₀) / h(x₀)` does not depend on the fraction. -/
theorem value_wd {g₁ h₁ g₂ h₂ : K[X]} {r : RatFunc K} (n₁ : h₁.eval x₀ ≠ 0) (n₂ : h₂.eval x₀ ≠ 0)
    (e₁ : r * emb h₁ = emb g₁) (e₂ : r * emb h₂ = emb g₂) :
    g₁.eval x₀ / h₁.eval x₀ = g₂.eval x₀ / h₂.eval x₀ := by
  have h : g₁ * h₂ = g₂ * h₁ := by
    apply emb_injective
    simp only [map_mul]
    rw [← e₁, ← e₂]
    ring
  have h' := congrArg (eval x₀) h
  rw [eval_mul, eval_mul] at h'
  rw [div_eq_div_iff n₁ n₂]
  exact h'

/-- The value of an element of the ring at `x₀`, by a chosen fraction. -/
def valueFun (x : evalSubring x₀) : K :=
  (Classical.choose ((mem_evalSubring x₀).mp x.2)).eval x₀
    / (Classical.choose (Classical.choose_spec ((mem_evalSubring x₀).mp x.2))).eval x₀

theorem valueFun_eq (x : evalSubring x₀) {g h : K[X]} (n : h.eval x₀ ≠ 0)
    (e : (x : RatFunc K) * emb h = emb g) : valueFun x₀ x = g.eval x₀ / h.eval x₀ :=
  value_wd x₀ (Classical.choose_spec (Classical.choose_spec ((mem_evalSubring x₀).mp x.2))).1 n
    (Classical.choose_spec (Classical.choose_spec ((mem_evalSubring x₀).mp x.2))).2 e

/-- **EV2.** The value at `x₀`: `g / h ↦ g(x₀) / h(x₀)`. -/
def evalG : evalSubring x₀ →+* K where
  toFun := valueFun x₀
  map_one' := by
    rw [valueFun_eq x₀ 1 (g := 1) (h := 1) (by rw [eval_one]; exact one_ne_zero)
      (by rw [map_one, mul_one, OneMemClass.coe_one])]
    rw [eval_one, div_one]
  map_mul' x y := by
    obtain ⟨g₁, h₁, n₁, e₁⟩ := (mem_evalSubring x₀).mp x.2
    obtain ⟨g₂, h₂, n₂, e₂⟩ := (mem_evalSubring x₀).mp y.2
    rw [valueFun_eq x₀ x n₁ e₁, valueFun_eq x₀ y n₂ e₂,
      valueFun_eq x₀ (x * y) (g := g₁ * g₂) (h := h₁ * h₂) (by rw [eval_mul]; exact mul_ne_zero n₁ n₂)
        (by rw [map_mul, map_mul, ← e₁, ← e₂, MulMemClass.coe_mul]; ring)]
    rw [eval_mul, eval_mul, mul_div_mul_comm]
  map_zero' := by
    rw [valueFun_eq x₀ 0 (g := 0) (h := 1) (by rw [eval_one]; exact one_ne_zero)
      (by rw [map_zero, ZeroMemClass.coe_zero, zero_mul])]
    rw [eval_zero, zero_div]
  map_add' x y := by
    obtain ⟨g₁, h₁, n₁, e₁⟩ := (mem_evalSubring x₀).mp x.2
    obtain ⟨g₂, h₂, n₂, e₂⟩ := (mem_evalSubring x₀).mp y.2
    rw [valueFun_eq x₀ x n₁ e₁, valueFun_eq x₀ y n₂ e₂,
      valueFun_eq x₀ (x + y) (g := g₁ * h₂ + h₁ * g₂) (h := h₁ * h₂)
        (by rw [eval_mul]; exact mul_ne_zero n₁ n₂)
        (by rw [map_add, map_mul, map_mul, map_mul, ← e₁, ← e₂, AddMemClass.coe_add]; ring)]
    rw [eval_add, eval_mul, eval_mul, eval_mul, div_add_div _ _ n₁ n₂]

theorem evalG_apply (x : evalSubring x₀) {g h : K[X]} (n : h.eval x₀ ≠ 0)
    (e : (x : RatFunc K) * emb h = emb g) : evalG x₀ x = g.eval x₀ / h.eval x₀ :=
  valueFun_eq x₀ x n e

/-- The value of a polynomial is its value. -/
theorem evalG_polyE (p : K[X]) : evalG x₀ (polyE x₀ p) = p.eval x₀ := by
  rw [evalG_apply x₀ (polyE x₀ p) (g := p) (h := 1) (by rw [eval_one]; exact one_ne_zero)
    (by rw [map_one, mul_one, coe_polyE])]
  rw [eval_one, div_one]

/-- **EV2.** The value at `x₀` is onto `K`. -/
theorem evalG_surjective : Function.Surjective (evalG x₀) := fun c =>
  ⟨polyE x₀ (C c), by rw [evalG_polyE, eval_C]⟩

/-- A quotient of two polynomials whose denominator does not vanish at `x₀` is in the ring. -/
theorem div_mem (g h : K[X]) (hh : h.eval x₀ ≠ 0) : emb g / emb h ∈ evalSubring x₀ :=
  (mem_evalSubring x₀).mpr ⟨g, h, hh, div_mul_cancel₀ _ (emb_ne_zero x₀ hh)⟩

/-- **EV2.** The value of `g / h` at `x₀` is `g(x₀) / h(x₀)`. -/
theorem evalG_div (g h : K[X]) (hh : h.eval x₀ ≠ 0) :
    evalG x₀ ⟨emb g / emb h, div_mem x₀ g h hh⟩ = g.eval x₀ / h.eval x₀ :=
  evalG_apply x₀ _ hh (div_mul_cancel₀ _ (emb_ne_zero x₀ hh))

/-- An element whose value is not zero is a unit. -/
theorem isUnit_of_evalG_ne_zero (x : evalSubring x₀) (hx : evalG x₀ x ≠ 0) : IsUnit x := by
  obtain ⟨g, h, n, e⟩ := (mem_evalSubring x₀).mp x.2
  have hg : g.eval x₀ ≠ 0 := by
    intro hg0
    apply hx
    rw [evalG_apply x₀ x n e, hg0, zero_div]
  have hx0 : (x : RatFunc K) ≠ 0 := fun hx0 => emb_ne_zero x₀ hg (by rw [← e, hx0, zero_mul])
  have hinv : (x : RatFunc K)⁻¹ ∈ evalSubring x₀ :=
    (mem_evalSubring x₀).mpr ⟨h, g, hg, by rw [← e, ← mul_assoc, inv_mul_cancel₀ hx0, one_mul]⟩
  exact IsUnit.of_mul_eq_one ⟨_, hinv⟩ (Subtype.ext (mul_inv_cancel₀ hx0))

/-- **EV2.** The value at `x₀` sends non-units to zero. -/
instance instIsLocalHomEvalG : IsLocalHom (evalG x₀) :=
  ⟨fun x hx => isUnit_of_evalG_ne_zero x₀ x hx.ne_zero⟩

/-! ### C. EV3: the twist over the ring -/

variable {x₀}

/-- **EV3.** Where `f(x₀) ≠ 0`, the twist by `f` of a curve with `2 ≠ 0` and `4a³ + 27b² ≠ 0` satisfies `Good` over
the ring of the fractions regular at `x₀`. -/
theorem good_twist {a b : K} (h2 : (2 : K) ≠ 0) (hd : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (f : K[X])
    (hf : f.eval x₀ ≠ 0) :
    Good (evalSubring x₀) (polyE x₀ (C a * f ^ 2)) (polyE x₀ (C b * f ^ 3)) where
  h2 := by
    have h := isUnit_polyE x₀ (C (2 : K)) (by rw [eval_C]; exact h2)
    simpa only [map_ofNat] using h
  hΔ := by
    have e : (4 * polyE x₀ (C a * f ^ 2) ^ 3 + 27 * polyE x₀ (C b * f ^ 3) ^ 2 : evalSubring x₀)
        = polyE x₀ (C (4 * a ^ 3 + 27 * b ^ 2) * f ^ 6) := by
      simp only [map_add, map_mul, map_pow, map_ofNat]
      ring
    rw [e]
    apply isUnit_polyE
    rw [eval_mul, eval_C, eval_pow]
    exact mul_ne_zero hd (pow_ne_zero 6 hf)

/-- The curve over `K(x)` is the twist of `TwistDegree`. -/
theorem curveK_eq_twist (a b : K) (f : K[X]) :
    curveK (evalSubring x₀) (polyE x₀ (C a * f ^ 2)) (polyE x₀ (C b * f ^ 3))
      = TwistDegree.twist a b f := by
  have ea : ((polyE x₀ (C a * f ^ 2) : evalSubring x₀) : RatFunc K)
      = algebraMap K[X] (RatFunc K) (C a) * algebraMap K[X] (RatFunc K) f ^ 2 := by
    rw [coe_polyE, emb, map_mul, map_pow]
  have eb : ((polyE x₀ (C b * f ^ 3) : evalSubring x₀) : RatFunc K)
      = algebraMap K[X] (RatFunc K) (C b) * algebraMap K[X] (RatFunc K) f ^ 3 := by
    rw [coe_polyE, emb, map_mul, map_pow]
  unfold TwistDegree.twist
  rw [← ea, ← eb]
  rfl

/-- The reduced coefficient of `x`: `a f(x₀)²`. -/
theorem evalG_coeff_a (a : K) (f : K[X]) : evalG x₀ (polyE x₀ (C a * f ^ 2)) = a * f.eval x₀ ^ 2 := by
  rw [evalG_polyE, eval_mul, eval_C, eval_pow]

/-- The reduced constant coefficient: `b f(x₀)³`. -/
theorem evalG_coeff_b (b : K) (f : K[X]) : evalG x₀ (polyE x₀ (C b * f ^ 3)) = b * f.eval x₀ ^ 3 := by
  rw [evalG_polyE, eval_mul, eval_C, eval_pow]

/-! ### D. EV4: the scaling -/

section Scale

variable {F : Type*} [Field F]

/-- The sum of two points of `y² = x³ + a x + b` that are not opposite, from a slope `l` exhibited. -/
theorem add_eq_of_slope [DecidableEq F] (a b : F) {x₁ y₁ x₂ y₂ x₃ y₃ : F} (l : F)
    (h₁ : (short a b).Nonsingular x₁ y₁) (h₂ : (short a b).Nonsingular x₂ y₂)
    (h₃ : (short a b).Nonsingular x₃ y₃) (hne : ¬(x₁ = x₂ ∧ y₁ = -y₂))
    (hl : (l * (x₁ - x₂) = y₁ - y₂ ∧ x₁ ≠ x₂) ∨
      (l * (y₁ + y₂) = x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + a ∧ y₁ + y₂ ≠ 0))
    (hx : x₃ = l ^ 2 - x₁ - x₂) (hy : y₃ = -(l * (x₃ - x₁) + y₁)) :
    WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ + WeierstrassCurve.Affine.Point.some x₂ y₂ h₂
      = WeierstrassCurve.Affine.Point.some x₃ y₃ h₃ := by
  have hne' : ¬(x₁ = x₂ ∧ y₁ = (short a b).negY x₂ y₂) := by rwa [negY_short]
  obtain ⟨s1, s2⟩ := slope_spec a b h₁.1 h₂.1 hne'
  have hs : (short a b).slope x₁ x₂ y₁ y₂ = l := by
    rcases hl with ⟨e, hxx⟩ | ⟨e, hyy⟩
    · exact mul_right_cancel₀ (sub_ne_zero.mpr hxx) (s1.trans e.symm)
    · exact mul_right_cancel₀ hyy (s2.trans e.symm)
  rw [WeierstrassCurve.Affine.Point.add_some hne', WeierstrassCurve.Affine.Point.some.injEq, addX_short,
    addY_short, hs]
  exact ⟨hx.symm, by rw [hy, hx]⟩

variable {a b a' b' u v : F}

/-- The scaled point lies on the curve. -/
theorem equation_scale (ha : a' = a * u ^ 4) (hb : b' = b * u ^ 6) (huv : u * v = 1) {x y : F}
    (h : (short a' b').Equation x y) : (short a b).Equation (x * v ^ 2) (y * v ^ 3) := by
  subst ha hb
  rw [equation_short] at h ⊢
  linear_combination v ^ 6 * h
    + (a * x * v ^ 2 * (u * v + 1) * ((u * v) ^ 2 + 1)
      + b * ((u * v) ^ 5 + (u * v) ^ 4 + (u * v) ^ 3 + (u * v) ^ 2 + u * v + 1)) * huv

theorem nonsingular_scale (hΔ : (short a b).Δ ≠ 0) (ha : a' = a * u ^ 4) (hb : b' = b * u ^ 6)
    (huv : u * v = 1) {x y : F} (h : (short a' b').Nonsingular x y) :
    (short a b).Nonsingular (x * v ^ 2) (y * v ^ 3) :=
  (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp (equation_scale ha hb huv h.1)

/-- The scaling `(X, Y) ↦ (X v², Y v³)` with `u v = 1`: from `y² = x³ + a u⁴ x + b u⁶` to `y² = x³ + a x + b`. -/
def scale (hΔ : (short a b).Δ ≠ 0) (ha : a' = a * u ^ 4) (hb : b' = b * u ^ 6) (huv : u * v = 1) :
    (short a' b').Point → (short a b).Point
  | .zero => 0
  | .some x y h => .some (x * v ^ 2) (y * v ^ 3) (nonsingular_scale hΔ ha hb huv h)

theorem scale_zero (hΔ : (short a b).Δ ≠ 0) (ha : a' = a * u ^ 4) (hb : b' = b * u ^ 6) (huv : u * v = 1) :
    scale hΔ ha hb huv 0 = 0 := rfl

theorem scale_some (hΔ : (short a b).Δ ≠ 0) (ha : a' = a * u ^ 4) (hb : b' = b * u ^ 6) (huv : u * v = 1)
    {x y : F} (h : (short a' b').Nonsingular x y) :
    scale hΔ ha hb huv (.some x y h) = .some (x * v ^ 2) (y * v ^ 3) (nonsingular_scale hΔ ha hb huv h) := rfl

variable [DecidableEq F]

/-- **EV4.** The scaling is additive. -/
theorem scale_add (hΔ : (short a b).Δ ≠ 0) (ha : a' = a * u ^ 4) (hb : b' = b * u ^ 6) (huv : u * v = 1)
    (P Q : (short a' b').Point) :
    scale hΔ ha hb huv (P + Q) = scale hΔ ha hb huv P + scale hΔ ha hb huv Q := by
  have hv : v ≠ 0 := right_ne_zero_of_mul_eq_one huv
  subst ha hb
  cases P with
  | zero =>
    have e : (WeierstrassCurve.Affine.Point.zero : (short (a * u ^ 4) (b * u ^ 6)).Point) = 0 := rfl
    rw [e, zero_add, scale_zero, zero_add]
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero =>
      have e : (WeierstrassCurve.Affine.Point.zero : (short (a * u ^ 4) (b * u ^ 6)).Point) = 0 := rfl
      rw [e, add_zero, scale_zero, add_zero]
    | some x₂ y₂ h₂ =>
      rw [scale_some, scale_some]
      by_cases hO : x₁ = x₂ ∧ y₁ = (short (a * u ^ 4) (b * u ^ 6)).negY x₂ y₂
      · -- opposite points: both sums are zero
        rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hO.1 hO.2, scale_zero]
        have h2' := hO.2
        rw [negY_short] at h2'
        symm
        exact WeierstrassCurve.Affine.Point.add_of_Y_eq (by rw [hO.1])
          (by rw [negY_short, h2', neg_mul])
      · rw [WeierstrassCurve.Affine.Point.add_some hO, scale_some]
        obtain ⟨s1, s2⟩ := slope_spec (a * u ^ 4) (b * u ^ 6) h₁.1 h₂.1 hO
        have hO' : ¬(x₁ = x₂ ∧ y₁ = -y₂) := by rwa [negY_short] at hO
        symm
        refine add_eq_of_slope a b ((short (a * u ^ 4) (b * u ^ 6)).slope x₁ x₂ y₁ y₂ * v) _ _ _ ?_ ?_ ?_ ?_
        · -- the images are not opposite
          rintro ⟨e1, e2⟩
          apply hO'
          have e1' : x₁ = x₂ := mul_right_cancel₀ (pow_ne_zero 2 hv) e1
          have e2' : y₁ = -y₂ := by
            apply mul_right_cancel₀ (pow_ne_zero 3 hv)
            rw [e2, neg_mul]
          exact ⟨e1', e2'⟩
        · by_cases hx : x₁ = x₂
          · right
            have hy : y₁ + y₂ ≠ 0 := fun h => hO' ⟨hx, eq_neg_of_add_eq_zero_left h⟩
            refine ⟨?_, ?_⟩
            · linear_combination v ^ 4 * s2
                + a * (u * v + 1) * ((u * v) ^ 2 + 1) * huv
            · intro h
              apply hy
              apply mul_right_cancel₀ (pow_ne_zero 3 hv)
              rw [add_mul, h, zero_mul]
          · left
            refine ⟨?_, ?_⟩
            · linear_combination v ^ 3 * s1
            · intro h
              exact hx (mul_right_cancel₀ (pow_ne_zero 2 hv) h)
        · rw [addX_short]
          ring
        · rw [addY_short, addX_short]
          ring

/-- **EV4.** The scaling as a homomorphism of groups. -/
def scaleHom (hΔ : (short a b).Δ ≠ 0) (ha : a' = a * u ^ 4) (hb : b' = b * u ^ 6) (huv : u * v = 1) :
    (short a' b').Point →+ (short a b).Point where
  toFun := scale hΔ ha hb huv
  map_zero' := rfl
  map_add' := scale_add hΔ ha hb huv

theorem scaleHom_some (hΔ : (short a b).Δ ≠ 0) (ha : a' = a * u ^ 4) (hb : b' = b * u ^ 6) (huv : u * v = 1)
    {x y : F} (h : (short a' b').Nonsingular x y) :
    scaleHom hΔ ha hb huv (.some x y h)
      = .some (x * v ^ 2) (y * v ^ 3) (nonsingular_scale hΔ ha hb huv h) := rfl

end Scale

/-! ### E. EV5: the value of a map at a point -/

/-- The discriminant of `y² = x³ + a x + b` is not zero when `2 ≠ 0` and `4a³ + 27b² ≠ 0`. -/
theorem short_Δ_ne_zero {a b : K} (h2 : (2 : K) ≠ 0) (hd : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    (short a b).Δ ≠ 0 := by
  rw [short_Δ]
  have h16 : (-16 : K) = -(2 ^ 4) := by norm_num
  rw [h16]
  exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 4 h2)) hd

/-- At a point `(x₀, y₀)` of `y² = f(x)` with `y₀ ≠ 0`, the cubic does not vanish. -/
theorem eval_ne_zero_of_sq {f : K[X]} {y₀ : K} (hy : y₀ ^ 2 = f.eval x₀) (hy0 : y₀ ≠ 0) : f.eval x₀ ≠ 0 := by
  rw [← hy]
  exact pow_ne_zero 2 hy0

/-- **EV5.** The value at the point `(x₀, y₀)` of `y² = f(x)`, `y₀ ≠ 0`, of a point of the twist over `K(x)`: a
homomorphism of groups to the points of `y² = x³ + a x + b` over `K`. -/
def evalAt [DecidableEq K] [DecidableEq (RatFunc K)] {a b : K} (h2 : (2 : K) ≠ 0)
    (hd : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (f : K[X]) {y₀ : K} (hy : y₀ ^ 2 = f.eval x₀) (hy0 : y₀ ≠ 0) :
    (curveK (evalSubring x₀) (polyE x₀ (C a * f ^ 2)) (polyE x₀ (C b * f ^ 3))).Point →+ (short a b).Point :=
  (scaleHom (u := y₀) (v := y₀⁻¹) (short_Δ_ne_zero h2 hd)
      (by rw [evalG_coeff_a, ← hy]; ring) (by rw [evalG_coeff_b, ← hy]; ring) (mul_inv_cancel₀ hy0)).comp
    (redHom (evalG x₀) (good_twist h2 hd f (eval_ne_zero_of_sq hy hy0)))

section Values

variable [DecidableEq K] [DecidableEq (RatFunc K)] {a b : K} (h2 : (2 : K) ≠ 0)
  (hd : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (f : K[X]) {y₀ : K} (hy : y₀ ^ 2 = f.eval x₀) (hy0 : y₀ ≠ 0)

/-- The value of a point whose abscissa is regular at `x₀`: the values of its coordinates, scaled by `y₀`. -/
theorem evalAt_some {X Y : RatFunc K}
    (h : (curveK (evalSubring x₀) (polyE x₀ (C a * f ^ 2)) (polyE x₀ (C b * f ^ 3))).Nonsingular X Y)
    (X' Y' : evalSubring x₀) (hX : X = X') (hY : Y = Y')
    (h' : (short a b).Nonsingular (evalG x₀ X' * y₀⁻¹ ^ 2) (evalG x₀ Y' * y₀⁻¹ ^ 3)) :
    evalAt h2 hd f hy hy0 (.some X Y h) = .some (evalG x₀ X' * y₀⁻¹ ^ 2) (evalG x₀ Y' * y₀⁻¹ ^ 3) h' := by
  obtain ⟨hn, e⟩ := red_some_coords (evalG x₀) (good_twist h2 hd f (eval_ne_zero_of_sq hy hy0)) h X' Y' hX hY
  rw [evalAt, AddMonoidHom.comp_apply, redHom_apply, e, scaleHom_some]

/-- The same, with the two coordinates of the value named. -/
theorem evalAt_some_eq {X Y : RatFunc K}
    (h : (curveK (evalSubring x₀) (polyE x₀ (C a * f ^ 2)) (polyE x₀ (C b * f ^ 3))).Nonsingular X Y)
    (X' Y' : evalSubring x₀) (hX : X = X') (hY : Y = Y') {u v : K}
    (hu : evalG x₀ X' * y₀⁻¹ ^ 2 = u) (hv : evalG x₀ Y' * y₀⁻¹ ^ 3 = v) (h' : (short a b).Nonsingular u v) :
    evalAt h2 hd f hy hy0 (.some X Y h) = .some u v h' := by
  subst hu hv
  exact evalAt_some h2 hd f hy hy0 h X' Y' hX hY h'

/-- A point whose abscissa is not regular at `x₀` has the value zero. -/
theorem evalAt_some_of_notMem {X Y : RatFunc K}
    (h : (curveK (evalSubring x₀) (polyE x₀ (C a * f ^ 2)) (polyE x₀ (C b * f ^ 3))).Nonsingular X Y)
    (hX : X ∉ evalSubring x₀) : evalAt h2 hd f hy hy0 (.some X Y h) = 0 := by
  rw [evalAt, AddMonoidHom.comp_apply, redHom_apply,
    red_some_of_notMem (evalG x₀) (good_twist h2 hd f (eval_ne_zero_of_sq hy hy0)) h hX, map_zero]

/-- The value of a point is zero exactly when the point is zero or its abscissa is not regular at `x₀`. -/
theorem evalAt_eq_zero_iff
    (P : (curveK (evalSubring x₀) (polyE x₀ (C a * f ^ 2)) (polyE x₀ (C b * f ^ 3))).Point) :
    evalAt h2 hd f hy hy0 P = 0 ↔ P = 0 ∨ ∃ X Y h, P = .some X Y h ∧ X ∉ evalSubring x₀ := by
  constructor
  · intro h0
    rcases point_cases P with rfl | ⟨X, Y, h, rfl⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨X, Y, h, rfl, fun hX => ?_⟩
      have hY := y_mem_of_x_mem h.1 hX
      obtain ⟨hn, e⟩ := red_some_coords (evalG x₀) (good_twist h2 hd f (eval_ne_zero_of_sq hy hy0)) h
        ⟨X, hX⟩ ⟨Y, hY⟩ rfl rfl
      rw [evalAt, AddMonoidHom.comp_apply, redHom_apply, e, scaleHom_some] at h0
      exact WeierstrassCurve.Affine.Point.some_ne_zero _ h0
  · rintro (rfl | ⟨X, Y, h, rfl, hX⟩)
    · exact map_zero _
    · exact evalAt_some_of_notMem h2 hd f hy hy0 h hX

end Values

/-- The discriminant of a curve of good reduction is not zero over the field. -/
theorem curveK_Δ_ne_zero {L : Type*} [Field L] {A : ValuationSubring L} {a b : A} (hg : Good A a b) :
    (curveK A a b).Δ ≠ 0 :=
  hg.Δ_ne_zero A.subtype

/-- A solution of the equation of the twist over `K(x)` is a nonsingular point of it. -/
theorem nonsingular_twist {a b : K} (h2 : (2 : K) ≠ 0) (hd : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (f : K[X])
    (hf : f.eval x₀ ≠ 0) {X Y : RatFunc K}
    (h : Y ^ 2 = X ^ 3 + emb (C a * f ^ 2) * X + emb (C b * f ^ 3)) :
    (curveK (evalSubring x₀) (polyE x₀ (C a * f ^ 2)) (polyE x₀ (C b * f ^ 3))).Nonsingular X Y :=
  (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero
    (curveK_Δ_ne_zero (good_twist h2 hd f hf))).mp ((equation_short _ _ X Y).mpr h)

end

end Aperanton.EvaluationValuation

#print axioms Aperanton.EvaluationValuation.evalSubring
#print axioms Aperanton.EvaluationValuation.isUnit_polyE
#print axioms Aperanton.EvaluationValuation.not_isUnit_polyE
#print axioms Aperanton.EvaluationValuation.evalG
#print axioms Aperanton.EvaluationValuation.evalG_polyE
#print axioms Aperanton.EvaluationValuation.evalG_surjective
#print axioms Aperanton.EvaluationValuation.instIsLocalHomEvalG
#print axioms Aperanton.EvaluationValuation.good_twist
#print axioms Aperanton.EvaluationValuation.curveK_eq_twist
#print axioms Aperanton.EvaluationValuation.scale_add
#print axioms Aperanton.EvaluationValuation.scaleHom
#print axioms Aperanton.EvaluationValuation.evalAt
#print axioms Aperanton.EvaluationValuation.evalG_div
#print axioms Aperanton.EvaluationValuation.evalAt_some
#print axioms Aperanton.EvaluationValuation.evalAt_some_of_notMem
#print axioms Aperanton.EvaluationValuation.evalAt_eq_zero_iff
#print axioms Aperanton.EvaluationValuation.nonsingular_twist
