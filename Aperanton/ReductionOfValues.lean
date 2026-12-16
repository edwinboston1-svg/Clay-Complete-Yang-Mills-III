/-
  Aperanton/ReductionOfValues.lean -- THE VALUE AT A POINT COMMUTES WITH THE REDUCTION WHERE THE
  REDUCTION KEEPS THE DEGREE (THE SECOND HALF OF C-a).

  Page: DOCS/III-THE-LANGLANDS-KERNEL-THE-HECKE-ALGEBRA-AT-A-PRIME-THE-SATAKE-TRANSFORM-IN-RANK-ONE-AND-THE-CENTRE-DUALITY.md,
  section 51 (staked alone at `ee3ca1f75e`), items V0 to V6.  It stands on `ReductionOfPoints`,
  `GaussValuation` (seat `iii-6f`), `EvaluationValuation` (20.3), `ReductionOfComposition` and
  `RatFuncDerivative` of this seat; none of them is edited.

  What is proved.  `K` a field, `A` a valuation subring, `k` its residue field, `x₀ ∈ A`, `x̃₀` its
  residue.
   V0  `locSubring A x₀`: the fractions `g / h`, `g, h` over `A`, with `h̃(x̃₀) ≠ 0`; a subring of
       `K(x)` (the local ring of `A[x]` at the point `(𝔪, x - x₀)`).
   V1  `loc_spec`: such a fraction is regular at `x₀` with a value `c` in `A`, is in the Gauss ring,
       its reduction is regular at `x̃₀`, and the value of the reduction is the residue of `c`.  The
       two composite places of `K(x)` agree on this ring.
   V2  `isLoc_of_sq`: a fraction whose square is in the ring is in the ring.
   V3  `red_val_of_loc`: for a point `(X, Y)` of a twist with `X` in the ring, the reduction of the
       value at `(x₀, y₀)` is the value of the reduction at `(x̃₀, ỹ₀)`.
   V4  `red_val_of_pole`: if `X · g = h` with `h̃(x̃₀) ≠ 0` and `g̃(x̃₀) = 0`, both are zero.
   V5  `red_val_eq_val_redTw`: for a point of positive degree whose degree is kept by `redTw`, the
       reduction of the value is the value of the reduction at every `(x₀, y₀)` with `ỹ₀ ≠ 0`.
   V6  `red_val_eq_zero_of_notMem`: for such a point whose abscissa over `f` has a denominator of
       smaller degree than its numerator, the value at a point with `x₀ ∉ A` reduces to zero.

  What is NOT proved here.  That `redTw` keeps the degree of any given point (F3 gives it for the
  multiplications of one lattice); the ring of the maps of a reduced curve; `DeuringLiftAt p t` for
  any `p`, `t`.  The statement of V5 without the hypothesis on the degrees is false for a fraction
  (`x / (x - 5)` at the 5-adic place and `x₀ = 0`: the probe's K32 (a)).
-/
module

public import Mathlib
public import Aperanton.RatFuncDerivative
public import Aperanton.ReductionOfComposition

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false

@[expose] public section

open IsLocalRing Polynomial

namespace Aperanton.ReductionOfValues

open Aperanton.ReductionOfPoints Aperanton.GaussValuation Aperanton.TwistDegree
  Aperanton.ReductionOfComposition Aperanton.RatFuncDerivative

noncomputable section

variable {K : Type*} [Field K] (A : ValuationSubring K)

/-! ## Values of a polynomial over `A`, read in `K` and in the residue field -/

lemma eval_map_subtype (p : A[X]) (x : A) :
    (p.map A.subtype).eval (x : K) = ((p.eval x : A) : K) := by
  rw [eval_map]
  exact eval₂_at_apply A.subtype x

lemma eval_map_residue (p : A[X]) (x : A) :
    (p.map (residue A)).eval (residue A x) = residue A (p.eval x) := by
  rw [eval_map]
  exact eval₂_at_apply (residue A) x

lemma coe_ne_zero_of_residue {y : A} (h : residue A y ≠ 0) : (y : K) ≠ 0 := by
  intro e
  apply h
  have h0 : y = 0 := Subtype.ext e
  rw [h0, map_zero]

/-- The equation `y₀² = f(x₀)` read in the residue field. -/
lemma sq_residue {f : A[X]} {fK : K[X]} {fk : (ResidueField A)[X]} (hK : f.map A.subtype = fK)
    (hk : f.map (residue A) = fk) {x₀ y₀ : A} (hy : (y₀ : K) ^ 2 = fK.eval (x₀ : K)) :
    residue A y₀ ^ 2 = fk.eval (residue A x₀) := by
  subst hK hk
  rw [eval_map_subtype] at hy
  have h1 : y₀ ^ 2 = f.eval x₀ := Subtype.ext hy
  rw [eval_map_residue, ← h1, map_pow]

/-- The value at a point outside `A`, through the reversed polynomial at the inverse. -/
lemma eval_map_eq_reverse (p : A[X]) {x : K} (hx0 : x ≠ 0) (ξ : A) (hξ : (ξ : K) = x⁻¹) :
    (p.map A.subtype).eval x = ((p.reverse.eval ξ : A) : K) * x ^ p.natDegree := by
  let _ : Invertible x := invertibleOfNonzero hx0
  have h1 := eval₂_reverse_mul_pow A.subtype x p
  rw [invOf_eq_inv, ← hξ] at h1
  rw [eval_map, ← h1]
  congr 1
  exact eval₂_at_apply A.subtype ξ

/-- The reversed polynomial at an element of the maximal ideal has the residue of the leading
coefficient. -/
lemma residue_eval_reverse (p : A[X]) {ξ : A} (hξ : residue A ξ = 0) :
    residue A (p.reverse.eval ξ) = residue A p.leadingCoeff := by
  rw [← eval_map_residue, hξ, ← coeff_zero_eq_eval_zero, coeff_map, coeff_zero_reverse]

/-! ## V0. The local ring of `A[x]` at the point `(𝔪, x - x₀)` -/

variable (x₀ : A)

/-- A fraction `g / h`, `g, h` over `A`, whose denominator does not vanish at the residue of `x₀`. -/
abbrev IsLoc (r : RatFunc K) : Prop :=
  ∃ g h : A[X], (rho A h).eval (residue A x₀) ≠ 0 ∧ r * iota A h = iota A g

lemma rho_ne_zero_of_eval {h : A[X]} {c : ResidueField A} (hh : (rho A h).eval c ≠ 0) :
    rho A h ≠ 0 := fun e => hh (by rw [e, eval_zero])

/-- **V0.** The local ring. -/
def locSubring : Subring (RatFunc K) where
  carrier := {r | IsLoc A x₀ r}
  mul_mem' := by
    rintro x y ⟨g₁, h₁, n₁, e₁⟩ ⟨g₂, h₂, n₂, e₂⟩
    change IsLoc A x₀ (x * y)
    refine ⟨g₁ * g₂, h₁ * h₂, ?_, ?_⟩
    · rw [map_mul, eval_mul]
      exact mul_ne_zero n₁ n₂
    · simp only [map_mul]
      rw [← e₁, ← e₂]
      ring
  one_mem' := by
    change IsLoc A x₀ 1
    exact ⟨1, 1, by rw [map_one, eval_one]; exact one_ne_zero, by rw [map_one, mul_one]⟩
  add_mem' := by
    rintro x y ⟨g₁, h₁, n₁, e₁⟩ ⟨g₂, h₂, n₂, e₂⟩
    change IsLoc A x₀ (x + y)
    refine ⟨g₁ * h₂ + h₁ * g₂, h₁ * h₂, ?_, ?_⟩
    · rw [map_mul, eval_mul]
      exact mul_ne_zero n₁ n₂
    · simp only [map_mul, map_add]
      rw [← e₁, ← e₂]
      ring
  zero_mem' := by
    change IsLoc A x₀ 0
    exact ⟨0, 1, by rw [map_one, eval_one]; exact one_ne_zero, by rw [map_zero, zero_mul]⟩
  neg_mem' := by
    rintro x ⟨g, h, n, e⟩
    change IsLoc A x₀ (-x)
    exact ⟨-g, h, n, by rw [map_neg, ← e, neg_mul]⟩

theorem mem_locSubring {r : RatFunc K} : r ∈ locSubring A x₀ ↔ IsLoc A x₀ r := Iff.rfl

/-- A polynomial over `A` is in the local ring. -/
theorem iota_mem_loc (p : A[X]) : iota A p ∈ locSubring A x₀ :=
  (mem_locSubring A x₀).mpr ⟨p, 1, by rw [map_one, eval_one]; exact one_ne_zero,
    by rw [map_one, mul_one]⟩

/-- The value at `x₀` of a polynomial over `A` whose reduction does not vanish at `x̃₀` is a unit. -/
lemma isUnit_eval_of_residue {h : A[X]} (hh : (rho A h).eval (residue A x₀) ≠ 0) :
    IsUnit (h.eval x₀) := by
  apply isUnit_of_residue_ne_zero (ρ := residue A)
  rw [← eval_map_residue]
  exact hh

/-! ## V1. The two composite places agree on the local ring -/

/-- **V1.** A fraction of the local ring is regular at `x₀` with a value in `A`; it is in the Gauss
ring; its reduction is regular at `x̃₀`; the value of the reduction is the residue of the value. -/
theorem loc_spec {r : RatFunc K} (hr : IsLoc A x₀ r) :
    ∃ (h1 : r ∈ EvaluationValuation.evalSubring (x₀ : K)) (c : A) (h2 : r ∈ gaussSubring A)
      (h3 : resG A ⟨r, h2⟩ ∈ EvaluationValuation.evalSubring (residue A x₀)),
      EvaluationValuation.evalG (x₀ : K) ⟨r, h1⟩ = (c : K) ∧
      EvaluationValuation.evalG (residue A x₀) ⟨resG A ⟨r, h2⟩, h3⟩ = residue A c := by
  obtain ⟨g, h, hh, e⟩ := hr
  have hu := isUnit_eval_of_residue A x₀ hh
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  have hv' : ((h.eval x₀ : A) : K) * (v : K) = 1 := congrArg Subtype.val hv
  have hne' : ((h.eval x₀ : A) : K) ≠ 0 := left_ne_zero_of_mul_eq_one hv'
  have hhK : (h.map A.subtype).eval (x₀ : K) ≠ 0 := by
    rw [eval_map_subtype]
    exact hne'
  have eK : r * EvaluationValuation.emb (h.map A.subtype) =
      EvaluationValuation.emb (g.map A.subtype) := e
  have h1 : r ∈ EvaluationValuation.evalSubring (x₀ : K) :=
    (EvaluationValuation.mem_evalSubring (x₀ : K)).mpr ⟨g.map A.subtype, h.map A.subtype, hhK, eK⟩
  have hn : rho A h ≠ 0 := rho_ne_zero_of_eval A hh
  have h2 : r ∈ gaussSubring A := (mem_gaussSubring A).mpr ⟨g, h, hn, e⟩
  have eres : resG A ⟨r, h2⟩ = fracRes A g h := resG_apply A ⟨r, h2⟩ hn e
  have e3 : resG A ⟨r, h2⟩ * EvaluationValuation.emb (rho A h) =
      EvaluationValuation.emb (rho A g) := by
    rw [eres]
    unfold fracRes
    exact div_mul_cancel₀ _ (algRes_ne_zero A hn)
  have h3 : resG A ⟨r, h2⟩ ∈ EvaluationValuation.evalSubring (residue A x₀) :=
    (EvaluationValuation.mem_evalSubring (residue A x₀)).mpr ⟨rho A g, rho A h, hh, e3⟩
  have hv2 : residue A (h.eval x₀) * residue A v = 1 := by rw [← map_mul, hv, map_one]
  have hne2 : residue A (h.eval x₀) ≠ 0 := left_ne_zero_of_mul_eq_one hv2
  refine ⟨h1, g.eval x₀ * v, h2, h3, ?_, ?_⟩
  · rw [EvaluationValuation.evalG_apply (x₀ : K) ⟨r, h1⟩ hhK eK, eval_map_subtype,
      eval_map_subtype, div_eq_iff hne']
    show ((g.eval x₀ : A) : K) = ((g.eval x₀ : A) : K) * (v : K) * ((h.eval x₀ : A) : K)
    rw [mul_assoc, mul_comm (v : K), hv', mul_one]
  · rw [EvaluationValuation.evalG_apply (residue A x₀) ⟨resG A ⟨r, h2⟩, h3⟩ hh e3, rho_apply,
      rho_apply, eval_map_residue, eval_map_residue, div_eq_iff hne2, map_mul, mul_assoc,
      mul_comm (residue A v), hv2, mul_one]

/-! ## V2. Square roots stay in the local ring -/

/-- **V2.** A fraction whose square is in the local ring is in it. -/
theorem isLoc_of_sq {r : RatFunc K} (hr : IsLoc A x₀ (r ^ 2)) : IsLoc A x₀ r := by
  obtain ⟨g, h, hh, e⟩ := hr
  have hn : rho A h ≠ 0 := rho_ne_zero_of_eval A hh
  have hih : iota A h ≠ 0 := iota_ne_zero A hn
  have hs2 : (r * iota A h) ^ 2 = iota A (g * h) := by
    rw [mul_pow, map_mul, ← e]
    ring
  -- `r · h` is integral over `K[x]`, so it is a polynomial
  have hint : IsIntegral K[X] (r * iota A h) := by
    refine ⟨X ^ 2 - C ((g * h).map A.subtype), monic_X_pow_sub_C _ two_ne_zero, ?_⟩
    rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, hs2, iota_apply, sub_self]
  obtain ⟨S, hS⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  by_cases hS0 : S = 0
  · have h0 : r * iota A h = 0 := by rw [← hS, hS0, map_zero]
    have hr0 : r = 0 := (mul_eq_zero.mp h0).resolve_right hih
    rw [hr0]
    exact (locSubring A x₀).zero_mem
  obtain ⟨c, S', hc0, nS, eS⟩ := exists_primitive A S hS0
  have hsS : r * iota A h = RatFunc.C c * iota A S' := by
    rw [← hS, eS, map_mul, RatFunc.algebraMap_C, iota_apply]
  -- `r · h` is in the Gauss ring, its square being in it
  have hsG : r * iota A h ∈ gaussSubring A := by
    apply mem_of_sq_mem (gaussSubring A)
    rw [hs2]
    exact (polyG A (g * h)).2
  obtain ⟨vS, hvS⟩ := (isUnit_polyG A S' nS).exists_right_inv
  have hvSK : (vS : RatFunc K) = (iota A S')⁻¹ :=
    eq_inv_of_mul_eq_one_right (congrArg Subtype.val hvS)
  have hc : c ∈ A := by
    refine const_mem_of_coe_eq_C A (⟨r * iota A h, hsG⟩ * vS) c ?_
    show r * iota A h * (vS : RatFunc K) = RatFunc.C c
    rw [hvSK, hsS, mul_assoc, mul_inv_cancel₀ (iota_ne_zero A nS), mul_one]
  exact ⟨C (⟨c, hc⟩ : A) * S', h, hh, by rw [iota_C_mk_mul, hsS]⟩

/-! ## The two homomorphisms of values -/

section Val

variable {F : Type*} [Field F] [DecidableEq F] [DecidableEq (RatFunc F)]

/-- The value at the point `(x₀, y₀)` of `y² = f(x)`, `y₀ ≠ 0`, of a point of the twist of
`TwistDegree`: `evalAt` of 20.3 read on the twist. -/
def valTw {a b : F} (h2 : (2 : F) ≠ 0) (hd : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (f : F[X]) {x₀ y₀ : F}
    (hy : y₀ ^ 2 = f.eval x₀) (hy0 : y₀ ≠ 0) : (twist a b f).Point →+ (short a b).Point :=
  (EvaluationValuation.evalAt (x₀ := x₀) h2 hd f hy hy0).comp
    (castHom (EvaluationValuation.curveK_eq_twist (x₀ := x₀) a b f).symm)

/-- The value of a point whose coordinates are regular at `x₀`. -/
theorem valTw_some {a b : F} (h2 : (2 : F) ≠ 0) (hd : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (f : F[X])
    {x₀ y₀ : F} (hy : y₀ ^ 2 = f.eval x₀) (hy0 : y₀ ≠ 0) {X Y : RatFunc F}
    (h : (twist a b f).Nonsingular X Y) (X' Y' : EvaluationValuation.evalSubring x₀)
    (hX : X = X') (hY : Y = Y') :
    ∃ h', valTw h2 hd f hy hy0 (WeierstrassCurve.Affine.Point.some X Y h) =
      WeierstrassCurve.Affine.Point.some (EvaluationValuation.evalG x₀ X' * y₀⁻¹ ^ 2)
        (EvaluationValuation.evalG x₀ Y' * y₀⁻¹ ^ 3) h' := by
  obtain ⟨h1, e1⟩ := castHom_some (EvaluationValuation.curveK_eq_twist (x₀ := x₀) a b f).symm h
  obtain ⟨hn, e⟩ := red_some_coords (EvaluationValuation.evalG x₀)
    (EvaluationValuation.good_twist h2 hd f (EvaluationValuation.eval_ne_zero_of_sq hy hy0))
    h1 X' Y' hX hY
  refine ⟨EvaluationValuation.nonsingular_scale (EvaluationValuation.short_Δ_ne_zero h2 hd)
    (by rw [EvaluationValuation.evalG_coeff_a, ← hy]; ring)
    (by rw [EvaluationValuation.evalG_coeff_b, ← hy]; ring) (mul_inv_cancel₀ hy0) hn, ?_⟩
  show EvaluationValuation.evalAt h2 hd f hy hy0
    (castHom (EvaluationValuation.curveK_eq_twist (x₀ := x₀) a b f).symm
      (WeierstrassCurve.Affine.Point.some X Y h)) = _
  rw [e1, EvaluationValuation.evalAt, AddMonoidHom.comp_apply, redHom_apply, e,
    EvaluationValuation.scaleHom_some]

/-- The value of a point whose abscissa is not regular at `x₀` is zero. -/
theorem valTw_of_notMem {a b : F} (h2 : (2 : F) ≠ 0) (hd : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (f : F[X])
    {x₀ y₀ : F} (hy : y₀ ^ 2 = f.eval x₀) (hy0 : y₀ ≠ 0) {X Y : RatFunc F}
    (h : (twist a b f).Nonsingular X Y) (hX : X ∉ EvaluationValuation.evalSubring x₀) :
    valTw h2 hd f hy hy0 (WeierstrassCurve.Affine.Point.some X Y h) = 0 := by
  obtain ⟨h1, e1⟩ := castHom_some (EvaluationValuation.curveK_eq_twist (x₀ := x₀) a b f).symm h
  show EvaluationValuation.evalAt h2 hd f hy hy0
    (castHom (EvaluationValuation.curveK_eq_twist (x₀ := x₀) a b f).symm
      (WeierstrassCurve.Affine.Point.some X Y h)) = 0
  rw [e1]
  exact EvaluationValuation.evalAt_some_of_notMem h2 hd f hy hy0 h1 hX

omit [DecidableEq F] [DecidableEq (RatFunc F)] in
/-- The ordinate of a point of the twist whose abscissa is regular at `x₀` is regular at `x₀`. -/
theorem ordinate_regular {a b : F} (f : F[X]) {x₀ : F} {X Y : RatFunc F}
    (h : (twist a b f).Nonsingular X Y) (hX : X ∈ EvaluationValuation.evalSubring x₀) :
    Y ∈ EvaluationValuation.evalSubring x₀ := by
  have h1 : (curveK (EvaluationValuation.evalSubring x₀)
      (EvaluationValuation.polyE x₀ (C a * f ^ 2))
      (EvaluationValuation.polyE x₀ (C b * f ^ 3))).Nonsingular X Y := by
    rw [EvaluationValuation.curveK_eq_twist (x₀ := x₀) a b f]
    exact h
  exact y_mem_of_x_mem h1.1 hX

end Val

variable [DecidableEq K] [DecidableEq (ResidueField A)]

/-- The reduction of the points of `y² = x³ + a x + b`, at a pair of `K` equal to the coercions of
a good pair of `A`. -/
def redSp {a b : A} (hg : Good A a b) {aK bK : K} (ha : (a : K) = aK) (hb : (b : K) = bK) :
    (short aK bK).Point →+ (short (residue A a) (residue A b)).Point := by
  subst ha hb
  exact redHom (residue A) hg

theorem redSp_some_of_mem {a b : A} (hg : Good A a b) {aK bK : K} (ha : (a : K) = aK)
    (hb : (b : K) = bK) {x y : K} (h : (short aK bK).Nonsingular x y) (x' y' : A)
    (hx : x = x') (hy : y = y') :
    ∃ h', redSp A hg ha hb (WeierstrassCurve.Affine.Point.some x y h) =
      WeierstrassCurve.Affine.Point.some (residue A x') (residue A y') h' := by
  subst ha hb
  exact red_some_coords (residue A) hg h x' y' hx hy

theorem redSp_some_of_notMem {a b : A} (hg : Good A a b) {aK bK : K} (ha : (a : K) = aK)
    (hb : (b : K) = bK) {x y : K} (h : (short aK bK).Nonsingular x y) (hx : x ∉ A) :
    redSp A hg ha hb (WeierstrassCurve.Affine.Point.some x y h) = 0 := by
  subst ha hb
  exact red_some_of_notMem (residue A) hg h hx

/-! ## V3, V4. The value at a regular abscissa and at a pole -/

variable [DecidableEq (RatFunc K)] [DecidableEq (RatFunc (ResidueField A))]

/-- **V3.** For a point of the twist whose abscissa is in the local ring at `x₀`, the reduction of
the value at `(x₀, y₀)` is the value of the reduction at `(x̃₀, ỹ₀)`. -/
theorem red_val_of_loc {a b : A} (hg : Good A a b) (f : A[X]) (hf : f.Monic) {aK bK : K}
    (ha : (a : K) = aK) (hb : (b : K) = bK) {fK : K[X]} {fk : (ResidueField A)[X]}
    (hK : f.map A.subtype = fK) (hk : f.map (residue A) = fk)
    (h2K : (2 : K) ≠ 0) (hdK : 4 * aK ^ 3 + 27 * bK ^ 2 ≠ 0)
    (h2k : (2 : ResidueField A) ≠ 0)
    (hdk : 4 * residue A a ^ 3 + 27 * residue A b ^ 2 ≠ 0)
    (x₀ y₀ : A) (hy : (y₀ : K) ^ 2 = fK.eval (x₀ : K)) (hy0K : (y₀ : K) ≠ 0)
    (hyk : residue A y₀ ^ 2 = fk.eval (residue A x₀)) (hy0 : residue A y₀ ≠ 0)
    {X Y : RatFunc K} (h : (twist aK bK fK).Nonsingular X Y) (hX : IsLoc A x₀ X) :
    redSp A hg ha hb (valTw h2K hdK fK hy hy0K (WeierstrassCurve.Affine.Point.some X Y h)) =
      valTw h2k hdk fk hyk hy0
        (redTw A hg f hf ha hb hK hk (WeierstrassCurve.Affine.Point.some X Y h)) := by
  subst ha hb hK hk
  have h1 : (curveK (gaussSubring A) (polyG A (C a * f ^ 2))
      (polyG A (C b * f ^ 3))).Nonsingular X Y := by
    rw [GaussValuation.curveK_eq_twist a b f]
    exact h
  have hYsq : Y ^ 2 = X ^ 3 + iota A (C a * f ^ 2) * X + iota A (C b * f ^ 3) :=
    (equation_short _ _ X Y).mp h1.1
  have hXl : X ∈ locSubring A x₀ := hX
  have hYl : IsLoc A x₀ Y := by
    apply isLoc_of_sq
    rw [hYsq]
    exact (locSubring A x₀).add_mem ((locSubring A x₀).add_mem ((locSubring A x₀).pow_mem hXl 3)
      ((locSubring A x₀).mul_mem (iota_mem_loc A x₀ _) hXl)) (iota_mem_loc A x₀ _)
  obtain ⟨hX1, cX, hX2, hX3, eX1, eX2⟩ := loc_spec A x₀ hX
  obtain ⟨hY1, cY, hY2, hY3, eY1, eY2⟩ := loc_spec A x₀ hYl
  obtain ⟨w, hw⟩ := (isUnit_of_residue_ne_zero (ρ := residue A) hy0).exists_right_inv
  have hwK : ((y₀ : K))⁻¹ = (w : K) :=
    (eq_inv_of_mul_eq_one_right (congrArg Subtype.val hw)).symm
  have hwk : (residue A y₀)⁻¹ = residue A w := by
    have h3 : residue A y₀ * residue A w = 1 := by rw [← map_mul, hw, map_one]
    exact (eq_inv_of_mul_eq_one_right h3).symm
  -- the left side
  obtain ⟨hL, eL⟩ := valTw_some h2K hdK (f.map A.subtype) hy hy0K h ⟨X, hX1⟩ ⟨Y, hY1⟩ rfl rfl
  have exL : EvaluationValuation.evalG (x₀ : K) ⟨X, hX1⟩ * ((y₀ : K))⁻¹ ^ 2 =
      ((cX * w ^ 2 : A) : K) := by
    rw [eX1, hwK]
    rfl
  have eyL : EvaluationValuation.evalG (x₀ : K) ⟨Y, hY1⟩ * ((y₀ : K))⁻¹ ^ 3 =
      ((cY * w ^ 3 : A) : K) := by
    rw [eY1, hwK]
    rfl
  obtain ⟨hL', eL'⟩ := redSp_some_of_mem A hg rfl rfl hL (cX * w ^ 2) (cY * w ^ 3) exL eyL
  -- the right side
  obtain ⟨hR, eR⟩ := redTw_some_of_mem A hg f hf rfl rfl rfl rfl h ⟨X, hX2⟩ ⟨Y, hY2⟩ rfl rfl
  obtain ⟨hR', eR'⟩ := valTw_some h2k hdk (f.map (residue A)) hyk hy0 hR
    ⟨resG A ⟨X, hX2⟩, hX3⟩ ⟨resG A ⟨Y, hY2⟩, hY3⟩ rfl rfl
  rw [eL, eL', eR, eR', WeierstrassCurve.Affine.Point.some.injEq]
  refine ⟨?_, ?_⟩
  · rw [eX2, hwk, map_mul, map_pow]
  · rw [eY2, hwk, map_mul, map_pow]

/-- **V4.** For a point of the twist with `X · g = h`, `h̃(x̃₀) ≠ 0`, `g̃(x̃₀) = 0`: the value at
`(x₀, y₀)` reduces to zero, and the value of the reduction at `(x̃₀, ỹ₀)` is zero. -/
theorem red_val_of_pole {a b : A} (hg : Good A a b) (f : A[X]) (hf : f.Monic) {aK bK : K}
    (ha : (a : K) = aK) (hb : (b : K) = bK) {fK : K[X]} {fk : (ResidueField A)[X]}
    (hK : f.map A.subtype = fK) (hk : f.map (residue A) = fk)
    (h2K : (2 : K) ≠ 0) (hdK : 4 * aK ^ 3 + 27 * bK ^ 2 ≠ 0)
    (h2k : (2 : ResidueField A) ≠ 0)
    (hdk : 4 * residue A a ^ 3 + 27 * residue A b ^ 2 ≠ 0)
    (x₀ y₀ : A) (hy : (y₀ : K) ^ 2 = fK.eval (x₀ : K)) (hy0K : (y₀ : K) ≠ 0)
    (hyk : residue A y₀ ^ 2 = fk.eval (residue A x₀)) (hy0 : residue A y₀ ≠ 0)
    {X Y : RatFunc K} (h : (twist aK bK fK).Nonsingular X Y)
    (g p : A[X]) (hp : (rho A p).eval (residue A x₀) ≠ 0)
    (hg0 : (rho A g).eval (residue A x₀) = 0) (e : X * iota A g = iota A p) :
    redSp A hg ha hb (valTw h2K hdK fK hy hy0K (WeierstrassCurve.Affine.Point.some X Y h)) = 0 ∧
      valTw h2k hdk fk hyk hy0
        (redTw A hg f hf ha hb hK hk (WeierstrassCurve.Affine.Point.some X Y h)) = 0 := by
  subst ha hb hK hk
  have hpe : residue A (p.eval x₀) ≠ 0 := by
    rw [← eval_map_residue]
    exact hp
  have hge : residue A (g.eval x₀) = 0 := by
    rw [← eval_map_residue]
    exact hg0
  constructor
  · by_cases hXr : X ∈ EvaluationValuation.evalSubring (x₀ : K)
    · have hYr := ordinate_regular (f.map A.subtype) h hXr
      obtain ⟨hL, eL⟩ := valTw_some h2K hdK (f.map A.subtype) hy hy0K h ⟨X, hXr⟩ ⟨Y, hYr⟩ rfl rfl
      rw [eL]
      apply redSp_some_of_notMem A hg rfl rfl hL
      intro hmem
      -- the value of `X` at `x₀` would be in `A`
      have hval : EvaluationValuation.evalG (x₀ : K) ⟨X, hXr⟩ ∈ A := by
        have h4 : EvaluationValuation.evalG (x₀ : K) ⟨X, hXr⟩ =
            EvaluationValuation.evalG (x₀ : K) ⟨X, hXr⟩ * ((y₀ : K))⁻¹ ^ 2 * (y₀ : K) ^ 2 := by
          rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hy0K, one_pow, mul_one]
        rw [h4]
        exact mul_mem hmem (pow_mem y₀.2 2)
      -- and `c · g(x₀) = p(x₀)` in `A`
      have e5 : (⟨X, hXr⟩ : EvaluationValuation.evalSubring (x₀ : K)) *
          EvaluationValuation.polyE (x₀ : K) (g.map A.subtype) =
          EvaluationValuation.polyE (x₀ : K) (p.map A.subtype) := Subtype.ext e
      have e6 := congrArg (EvaluationValuation.evalG (x₀ : K)) e5
      rw [map_mul, EvaluationValuation.evalG_polyE, EvaluationValuation.evalG_polyE,
        eval_map_subtype, eval_map_subtype] at e6
      have e7 : (⟨_, hval⟩ : A) * g.eval x₀ = p.eval x₀ := Subtype.ext e6
      have e8 := congrArg (residue A) e7
      rw [map_mul, hge, mul_zero] at e8
      exact hpe e8.symm
    · rw [valTw_of_notMem h2K hdK (f.map A.subtype) hy hy0K h hXr, map_zero]
  · by_cases hXG : X ∈ gaussSubring A
    · have hYG := ordinate_memG A f rfl h hXG
      obtain ⟨hR, eR⟩ := redTw_some_of_mem A hg f hf rfl rfl rfl rfl h ⟨X, hXG⟩ ⟨Y, hYG⟩ rfl rfl
      rw [eR]
      apply valTw_of_notMem h2k hdk (f.map (residue A)) hyk hy0 hR
      intro hreg
      have e5 : (⟨X, hXG⟩ : gaussSubring A) * polyG A g = polyG A p := Subtype.ext e
      have e6 := congrArg (resG A) e5
      rw [map_mul, resG_polyG, resG_polyG] at e6
      have e7 : (⟨resG A ⟨X, hXG⟩, hreg⟩ : EvaluationValuation.evalSubring (residue A x₀)) *
          EvaluationValuation.polyE (residue A x₀) (rho A g) =
          EvaluationValuation.polyE (residue A x₀) (rho A p) := Subtype.ext e6
      have e8 := congrArg (EvaluationValuation.evalG (residue A x₀)) e7
      rw [map_mul, EvaluationValuation.evalG_polyE, EvaluationValuation.evalG_polyE, hg0,
        mul_zero] at e8
      exact hp e8.symm
    · rw [redTw_some_of_notMem A hg f hf rfl rfl rfl rfl h hXG, map_zero]

/-! ## The fraction of a point whose degree is kept -/

omit [DecidableEq K] [DecidableEq (ResidueField A)] in
/-- For a point of positive degree whose degree is kept by the reduction: its abscissa is
`(N / D) · f` with `N`, `D` over `A`, the reductions of `N` and `D` coprime, and no degree lost. -/
theorem exists_repr {a b : A} (hg : Good A a b) (f : A[X]) (hf : f.Monic) {X Y : RatFunc K}
    (h : (twist (a : K) (b : K) (f.map A.subtype)).Nonsingular X Y)
    (hpos : 0 < uDeg (a : K) (b : K) (f.map A.subtype) (WeierstrassCurve.Affine.Point.some X Y h))
    (hdeg : uDeg (residue A a) (residue A b) (f.map (residue A))
        (redTw A hg f hf rfl rfl rfl rfl (WeierstrassCurve.Affine.Point.some X Y h)) =
      uDeg (a : K) (b : K) (f.map A.subtype) (WeierstrassCurve.Affine.Point.some X Y h)) :
    ∃ N D : A[X], X * iota A D = iota A (N * f) ∧ IsCoprime (rho A N) (rho A D) ∧
      N.natDegree = (X / iota A f).num.natDegree ∧ D.natDegree = (X / iota A f).denom.natDegree ∧
      max (rho A N).natDegree (rho A D).natDegree = max N.natDegree D.natDegree := by
  have hposu : 0 < max (X / iota A f).num.natDegree (X / iota A f).denom.natDegree := hpos
  -- `X` is in the Gauss ring: otherwise the reduction is zero, of degree zero
  have hXG : X ∈ gaussSubring A := by
    by_contra hXn
    rw [redTw_some_of_notMem A hg f hf rfl rfl rfl rfl h hXn, uDeg_zero] at hdeg
    exact absurd hpos (by rw [← hdeg]; exact lt_irrefl 0)
  have hYG := ordinate_memG A f rfl h hXG
  have nf : rho A f ≠ 0 := by
    rw [rho_apply]
    exact (hf.map _).ne_zero
  have hf_emb : iota A f ≠ 0 := iota_ne_zero A nf
  obtain ⟨vf, hvf⟩ := (isUnit_polyG A f nf).exists_right_inv
  have hvf_eq : (vf : RatFunc K) = (iota A f)⁻¹ :=
    eq_inv_of_mul_eq_one_right (congrArg Subtype.val hvf)
  -- `u = X / f`, an element of the Gauss ring
  set u : RatFunc K := X / iota A f with hu
  have huG : u ∈ gaussSubring A := by
    have h5 : u = ((⟨X, hXG⟩ * vf : gaussSubring A) : RatFunc K) := by
      show u = X * (vf : RatFunc K)
      rw [hvf_eq, hu, div_eq_mul_inv]
    rw [h5]
    exact SetLike.coe_mem _
  have hu_ne : u ≠ 0 := by
    intro h0
    rw [h0, RatFunc.num_zero, RatFunc.denom_zero, natDegree_zero, natDegree_one, max_self] at hposu
    exact lt_irrefl 0 hposu
  obtain ⟨c, P', hc0, nP, eP⟩ := exists_primitive A u.num (RatFunc.num_ne_zero hu_ne)
  obtain ⟨d, Q', hd0, nQ, eQ⟩ := exists_primitive A u.denom u.denom_ne_zero
  have hdegP' : u.num.natDegree = P'.natDegree := by
    rw [eP, Polynomial.natDegree_C_mul hc0,
      Polynomial.natDegree_map_eq_of_injective (fun x y h ↦ Subtype.ext h)]
  have hdegQ' : u.denom.natDegree = Q'.natDegree := by
    rw [eQ, Polynomial.natDegree_C_mul hd0,
      Polynomial.natDegree_map_eq_of_injective (fun x y h ↦ Subtype.ext h)]
  have hiP : iota A P' ≠ 0 := iota_ne_zero A nP
  have hiQ : iota A Q' ≠ 0 := iota_ne_zero A nQ
  have hCd : RatFunc.C d ≠ 0 := (map_ne_zero_iff _ RatFunc.C_injective).mpr hd0
  have hfrac : RatFunc.C c * iota A P' / (RatFunc.C d * iota A Q') = u := by
    have hr' := RatFunc.num_div_denom u
    rw [eP, eQ, map_mul, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_C] at hr'
    exact hr'
  obtain ⟨vP, hvP⟩ := (isUnit_polyG A P' nP).exists_right_inv
  have hvPK : (vP : RatFunc K) = (iota A P')⁻¹ :=
    eq_inv_of_mul_eq_one_right (congrArg Subtype.val hvP)
  have hκ : c / d ∈ A := by
    refine const_mem_of_coe_eq_C A (⟨u, huG⟩ * polyG A Q' * vP) (c / d) ?_
    show u * iota A Q' * (vP : RatFunc K) = RatFunc.C (c / d)
    rw [hvPK, ← hfrac, map_div₀]
    field_simp
  have hκ0 : (⟨c / d, hκ⟩ : A) ≠ 0 := by
    intro h0
    exact div_ne_zero hc0 hd0 (congrArg Subtype.val h0)
  have eu : u * iota A Q' = iota A (C (⟨c / d, hκ⟩ : A) * P') := by
    rw [iota_C_mk_mul, ← hfrac, map_div₀]
    field_simp
  have hNdeg : (C (⟨c / d, hκ⟩ : A) * P').natDegree = P'.natDegree :=
    Polynomial.natDegree_C_mul hκ0
  -- the reduction of `u`
  have hres : resG A ⟨u, huG⟩ = fracRes A (C (⟨c / d, hκ⟩ : A) * P') Q' :=
    resG_apply A ⟨u, huG⟩ nQ eu
  have hXu : (⟨X, hXG⟩ : gaussSubring A) = ⟨u, huG⟩ * polyG A f := Subtype.ext (by
    show X = u * iota A f
    rw [hu, div_mul_cancel₀ _ hf_emb])
  have hres_div : resG A ⟨X, hXG⟩ /
      algebraMap (ResidueField A)[X] (RatFunc (ResidueField A)) (f.map (residue A)) =
      resG A ⟨u, huG⟩ := by
    rw [hXu, map_mul, resG_polyG, rho_apply]
    exact mul_div_cancel_right₀ _ (RatFunc.algebraMap_ne_zero (hf.map _).ne_zero)
  -- the degree of the reduced point, read on the fraction
  obtain ⟨hR, eR⟩ := redTw_some_of_mem A hg f hf rfl rfl rfl rfl h ⟨X, hXG⟩ ⟨Y, hYG⟩ rfl rfl
  rw [eR] at hdeg
  set ñ : (ResidueField A)[X] := rho A (C (⟨c / d, hκ⟩ : A) * P') with hñ
  set q : RatFunc (ResidueField A) :=
    algebraMap (ResidueField A)[X] (RatFunc (ResidueField A)) ñ /
      algebraMap (ResidueField A)[X] (RatFunc (ResidueField A)) (rho A Q') with hq
  have hdeg' : max q.num.natDegree q.denom.natDegree = max P'.natDegree Q'.natDegree := by
    have h6 : max (resG A ⟨X, hXG⟩ / algebraMap (ResidueField A)[X]
          (RatFunc (ResidueField A)) (f.map (residue A))).num.natDegree
        (resG A ⟨X, hXG⟩ / algebraMap (ResidueField A)[X]
          (RatFunc (ResidueField A)) (f.map (residue A))).denom.natDegree =
        max u.num.natDegree u.denom.natDegree := hdeg
    rw [hres_div, hres] at h6
    rw [← hdegP', ← hdegQ']
    exact h6
  have hposP : 0 < max P'.natDegree Q'.natDegree := by
    rw [← hdegP', ← hdegQ']
    exact hposu
  have hq_ne : q ≠ 0 := by
    intro h0
    rw [h0, RatFunc.num_zero, RatFunc.denom_zero, natDegree_zero, natDegree_one, max_self] at hdeg'
    rw [← hdeg'] at hposP
    exact lt_irrefl 0 hposP
  have hñ_ne : ñ ≠ 0 := by
    intro h0
    apply hq_ne
    rw [hq, h0, map_zero, zero_div]
  have hnum_ne : q.num ≠ 0 := RatFunc.num_ne_zero hq_ne
  have hden_ne : q.denom ≠ 0 := q.denom_ne_zero
  have hcross : q.num * rho A Q' = ñ * q.denom := by
    apply RatFunc.algebraMap_injective (ResidueField A)
    simp only [map_mul]
    exact (div_eq_div_iff (RatFunc.algebraMap_ne_zero hden_ne)
      (RatFunc.algebraMap_ne_zero nQ)).mp (RatFunc.num_div_denom q)
  obtain ⟨e₁, he₁⟩ : q.denom ∣ rho A Q' :=
    q.isCoprime_num_denom.symm.dvd_of_dvd_mul_left (Dvd.intro_left ñ hcross.symm)
  have he₂ : ñ = q.num * e₁ := by
    have h7 : ñ * q.denom = q.num * e₁ * q.denom := by
      rw [← hcross, he₁]
      ring
    exact mul_right_cancel₀ hden_ne h7
  have he₁_ne : e₁ ≠ 0 := by
    intro h0
    apply nQ
    rw [he₁, h0, mul_zero]
  have hdQ : (rho A Q').natDegree = q.denom.natDegree + e₁.natDegree := by
    rw [he₁, natDegree_mul hden_ne he₁_ne]
  have hdN : ñ.natDegree = q.num.natDegree + e₁.natDegree := by
    rw [he₂, natDegree_mul hnum_ne he₁_ne]
  have hleN : ñ.natDegree ≤ P'.natDegree := by
    rw [hñ, rho_apply]
    exact natDegree_map_le.trans (le_of_eq hNdeg)
  have hleQ : (rho A Q').natDegree ≤ Q'.natDegree := by
    rw [rho_apply]
    exact natDegree_map_le
  have he0 : e₁.natDegree = 0 := by
    have h8 : max ñ.natDegree (rho A Q').natDegree =
        max q.num.natDegree q.denom.natDegree + e₁.natDegree := by
      rw [hdN, hdQ, Nat.add_max_add_right]
    have h9 : max ñ.natDegree (rho A Q').natDegree ≤ max P'.natDegree Q'.natDegree :=
      max_le_max hleN hleQ
    omega
  have hunit : IsUnit e₁ := by
    rw [eq_C_of_natDegree_eq_zero he0]
    refine (Polynomial.isUnit_C).mpr (IsUnit.mk0 _ ?_)
    intro h0
    apply he₁_ne
    rw [eq_C_of_natDegree_eq_zero he0, h0, C_0]
  refine ⟨C (⟨c / d, hκ⟩ : A) * P', Q', ?_, ?_, ?_, hdegQ'.symm, ?_⟩
  · rw [map_mul, ← eu, hu, mul_right_comm, div_mul_cancel₀ _ hf_emb]
  · show IsCoprime ñ (rho A Q')
    rw [he₂, he₁]
    exact (isCoprime_mul_unit_right_left hunit _ _).mpr
      ((isCoprime_mul_unit_right_right hunit _ _).mpr q.isCoprime_num_denom)
  · rw [hNdeg, hdegP']
  · show max ñ.natDegree (rho A Q').natDegree = _
    rw [hdN, hdQ, he0, add_zero, add_zero, hdeg', hNdeg]

/-! ## V5. The theorem -/

/-- **V5.** For a point of the twist of positive degree whose degree is kept by `redTw`: at every
point `(x₀, y₀)` with `x₀, y₀ ∈ A` and `ỹ₀ ≠ 0`, the reduction of the value is the value of the
reduction. -/
theorem red_val_eq_val_redTw {a b : A} (hg : Good A a b) (f : A[X]) (hf : f.Monic) {aK bK : K}
    (ha : (a : K) = aK) (hb : (b : K) = bK) {fK : K[X]} {fk : (ResidueField A)[X]}
    (hK : f.map A.subtype = fK) (hk : f.map (residue A) = fk)
    (h2K : (2 : K) ≠ 0) (hdK : 4 * aK ^ 3 + 27 * bK ^ 2 ≠ 0)
    (h2k : (2 : ResidueField A) ≠ 0)
    (hdk : 4 * residue A a ^ 3 + 27 * residue A b ^ 2 ≠ 0)
    (x₀ y₀ : A) (hy : (y₀ : K) ^ 2 = fK.eval (x₀ : K)) (hy0K : (y₀ : K) ≠ 0)
    (hyk : residue A y₀ ^ 2 = fk.eval (residue A x₀)) (hy0 : residue A y₀ ≠ 0)
    (φ : (twist aK bK fK).Point) (hpos : 0 < uDeg aK bK fK φ)
    (hdeg : uDeg (residue A a) (residue A b) fk (redTw A hg f hf ha hb hK hk φ) =
      uDeg aK bK fK φ) :
    redSp A hg ha hb (valTw h2K hdK fK hy hy0K φ) =
      valTw h2k hdk fk hyk hy0 (redTw A hg f hf ha hb hK hk φ) := by
  subst ha hb hK hk
  cases φ with
  | zero =>
    exact absurd (hpos.trans_eq (uDeg_zero _ _ _ :
      uDeg (a : K) (b : K) (f.map A.subtype) WeierstrassCurve.Affine.Point.zero = 0))
      (lt_irrefl 0)
  | some X Y h =>
    obtain ⟨N, D, eX, hcop, -, -, -⟩ := exists_repr A hg f hf h hpos hdeg
    have hfe : (rho A f).eval (residue A x₀) ≠ 0 := by
      rw [rho_apply, ← hyk]
      exact pow_ne_zero 2 hy0
    by_cases hD0 : (rho A D).eval (residue A x₀) = 0
    · -- a pole: the numerator does not vanish there
      have hN0 : (rho A N).eval (residue A x₀) ≠ 0 := by
        intro hN0
        obtain ⟨s, t, hst⟩ := hcop
        have h1 := congrArg (eval (residue A x₀)) hst
        rw [eval_add, eval_mul, eval_mul, hN0, hD0, mul_zero, mul_zero, add_zero, eval_one] at h1
        exact zero_ne_one h1
      have hNf : (rho A (N * f)).eval (residue A x₀) ≠ 0 := by
        rw [map_mul, eval_mul]
        exact mul_ne_zero hN0 hfe
      obtain ⟨hl, hr⟩ := red_val_of_pole A hg f hf rfl rfl rfl rfl h2K hdK h2k hdk x₀ y₀ hy hy0K
        hyk hy0 h D (N * f) hNf hD0 eX
      rw [hl, hr]
    · exact red_val_of_loc A hg f hf rfl rfl rfl rfl h2K hdK h2k hdk x₀ y₀ hy hy0K hyk hy0 h
        ⟨N * f, D, hD0, eX⟩

/-! ## V6. The kernel of the reduction is kept -/

/-- **V6.** For a point of the twist whose degree is kept by `redTw` and whose abscissa over `f`
has a denominator of smaller degree than its numerator: its value at a point `(x₀, y₀)` with
`x₀ ∉ A` reduces to zero. -/
theorem red_val_eq_zero_of_notMem {a b : A} (hg : Good A a b) (f : A[X]) (hf : f.Monic)
    {aK bK : K} (ha : (a : K) = aK) (hb : (b : K) = bK) {fK : K[X]} {fk : (ResidueField A)[X]}
    (hK : f.map A.subtype = fK) (hk : f.map (residue A) = fk)
    (h2K : (2 : K) ≠ 0) (hdK : 4 * aK ^ 3 + 27 * bK ^ 2 ≠ 0)
    {x₀ y₀ : K} (hx : x₀ ∉ A) (hy : y₀ ^ 2 = fK.eval x₀) (hy0 : y₀ ≠ 0)
    (φ : (twist aK bK fK).Point)
    (hdeg : uDeg (residue A a) (residue A b) fk (redTw A hg f hf ha hb hK hk φ) =
      uDeg aK bK fK φ)
    (hpole : (uRep aK bK fK φ 1).natDegree < (uRep aK bK fK φ 0).natDegree) :
    redSp A hg ha hb (valTw h2K hdK fK hy hy0 φ) = 0 := by
  subst ha hb hK hk
  cases φ with
  | zero =>
    have h0 : ((0 : K[X])).natDegree < ((1 : K[X])).natDegree := hpole
    rw [natDegree_zero, natDegree_one] at h0
    exact absurd h0 (lt_irrefl 0)
  | some X Y h =>
    have hpole' : (X / iota A f).denom.natDegree < (X / iota A f).num.natDegree := hpole
    have hpos : 0 < uDeg (a : K) (b : K) (f.map A.subtype)
        (WeierstrassCurve.Affine.Point.some X Y h) := by
      show 0 < max (X / iota A f).num.natDegree (X / iota A f).denom.natDegree
      exact lt_max_of_lt_left (Nat.zero_lt_of_lt hpole')
    obtain ⟨N, D, eX, -, hN, hD, hmax⟩ := exists_repr A hg f hf h hpos hdeg
    have hDN : D.natDegree < N.natDegree := by
      rw [hN, hD]
      exact hpole'
    have hρN : (rho A N).natDegree = N.natDegree := by
      have h1 : (rho A D).natDegree ≤ D.natDegree := by
        rw [rho_apply]
        exact natDegree_map_le
      have h2 : (rho A N).natDegree ≤ N.natDegree := by
        rw [rho_apply]
        exact natDegree_map_le
      rw [max_eq_left (le_of_lt hDN)] at hmax
      rcases max_choice (rho A N).natDegree (rho A D).natDegree with h3 | h3
      · rw [h3] at hmax
        exact hmax
      · rw [h3] at hmax
        omega
    -- the leading coefficient of `N` is a unit
    have hlc : residue A N.leadingCoeff ≠ 0 := by
      intro h0
      have h1 : (rho A N).coeff N.natDegree = 0 := by
        rw [rho_apply, coeff_map]
        exact h0
      have h2 : rho A N ≠ 0 := by
        intro h3
        rw [h3, natDegree_zero] at hρN
        omega
      apply h2
      apply leadingCoeff_eq_zero.mp
      rw [leadingCoeff, hρN]
      exact h1
    have hx0 : x₀ ≠ 0 := ne_zero_of_notMem hx
    obtain ⟨ξ, hξ, hξ0⟩ := exists_inv_coe (ρ := residue A) hx
    have hNx := eval_map_eq_reverse A N hx0 ξ hξ
    have hDx := eval_map_eq_reverse A D hx0 ξ hξ
    have hnr : residue A (N.reverse.eval ξ) ≠ 0 := by
      rw [residue_eval_reverse A N hξ0]
      exact hlc
    by_cases hXr : X ∈ EvaluationValuation.evalSubring x₀
    · have hYr := ordinate_regular (f.map A.subtype) h hXr
      obtain ⟨hL, eL⟩ := valTw_some h2K hdK (f.map A.subtype) hy hy0 h ⟨X, hXr⟩ ⟨Y, hYr⟩ rfl rfl
      rw [eL]
      apply redSp_some_of_notMem A hg rfl rfl hL
      intro hmem
      -- the abscissa `α` of the value, in `A`, satisfies `α · D(x₀) = N(x₀)`
      have e5 : (⟨X, hXr⟩ : EvaluationValuation.evalSubring x₀) *
          EvaluationValuation.polyE x₀ (D.map A.subtype) =
          EvaluationValuation.polyE x₀ ((N * f).map A.subtype) := Subtype.ext eX
      have e6 := congrArg (EvaluationValuation.evalG x₀) e5
      rw [map_mul, EvaluationValuation.evalG_polyE, EvaluationValuation.evalG_polyE,
        Polynomial.map_mul, eval_mul, ← hy] at e6
      have e7 : EvaluationValuation.evalG x₀ ⟨X, hXr⟩ * y₀⁻¹ ^ 2 * (D.map A.subtype).eval x₀ =
          (N.map A.subtype).eval x₀ := by
        have h4 : EvaluationValuation.evalG x₀ ⟨X, hXr⟩ * y₀⁻¹ ^ 2 * (D.map A.subtype).eval x₀ =
            EvaluationValuation.evalG x₀ ⟨X, hXr⟩ * (D.map A.subtype).eval x₀ * y₀⁻¹ ^ 2 := by
          ring
        rw [h4, e6, mul_assoc, ← mul_pow, mul_inv_cancel₀ hy0, one_pow, mul_one]
      rw [hNx, hDx] at e7
      -- divide by `x₀ ^ deg N`
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt hDN
      have hxm : x₀ ^ N.natDegree = x₀ ^ D.natDegree * x₀ ^ (m + 1) := by
        rw [hm, add_assoc, pow_add]
      have hξx : (ξ : K) * x₀ = 1 := by rw [hξ, inv_mul_cancel₀ hx0]
      have e8 : ((⟨_, hmem⟩ * D.reverse.eval ξ * ξ ^ (m + 1) : A) : K) =
          ((N.reverse.eval ξ : A) : K) := by
        show EvaluationValuation.evalG x₀ ⟨X, hXr⟩ * y₀⁻¹ ^ 2 * ((D.reverse.eval ξ : A) : K) *
          (ξ : K) ^ (m + 1) = ((N.reverse.eval ξ : A) : K)
        have hxD : x₀ ^ D.natDegree ≠ 0 := pow_ne_zero _ hx0
        have h5 : EvaluationValuation.evalG x₀ ⟨X, hXr⟩ * y₀⁻¹ ^ 2 * ((D.reverse.eval ξ : A) : K) =
            ((N.reverse.eval ξ : A) : K) * x₀ ^ (m + 1) := by
          apply mul_right_cancel₀ hxD
          rw [mul_assoc _ (x₀ ^ (m + 1)), mul_comm (x₀ ^ (m + 1)), ← hxm, ← e7]
          ring
        rw [h5, mul_assoc, ← mul_pow, mul_comm x₀, hξx, one_pow, mul_one]
      have e9 := congrArg (residue A) (Subtype.ext e8 :
        (⟨_, hmem⟩ * D.reverse.eval ξ * ξ ^ (m + 1) : A) = N.reverse.eval ξ)
      rw [map_mul, map_pow, hξ0, zero_pow (Nat.succ_ne_zero m), mul_zero] at e9
      exact hnr e9.symm
    · rw [valTw_of_notMem h2K hdK (f.map A.subtype) hy hy0 h hXr, map_zero]

end

end Aperanton.ReductionOfValues
