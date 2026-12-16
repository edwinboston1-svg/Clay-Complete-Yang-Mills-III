/-
  Aperanton/ReductionOfComposition.lean -- THE REDUCTION OF TWIST POINTS ALONG THE GAUSS VALUATION
  COMMUTES WITH COMPOSITION, AND THE DEGREES OF THE REDUCTIONS MULTIPLY.

  Page: DOCS/III-THE-LANGLANDS-KERNEL-THE-HECKE-ALGEBRA-AT-A-PRIME-THE-SATAKE-TRANSFORM-IN-RANK-ONE-AND-THE-CENTRE-DUALITY.md,
  section 45 (staked alone at `f2d0e97fe3`), items RS, RN, RT, RC, RM.  It stands on
  `GaussValuation` and `ReductionOfPoints` (seat `iii-6f`), on `TwistComposition` and
  `L2GoodReduction` (desk `agy-r2`), and on `compRight_some` of section 44; none of them is edited.

  What is proved.  `K` a field, `A` a valuation subring, `k` its residue field, `resG` the residue
  map of the Gauss ring onto `k(x)`.
   RS  `substHom_memG`: for `r` in the Gauss ring whose reduction has positive degree (then `r` has
       positive degree, `pos_deg_of_resG`) and `s` in the Gauss ring, `substHom r s` is in the Gauss
       ring and `resG (substHom r s) = substHom (resG r) (resG s)`.
   RN  `substHom_notMemG`: with such an `r`, the substitution of a fraction outside the Gauss ring
       is outside it.
   RT  `redTw`: the reduction of the points of `twist a b f` over `K(x)` to the points of
       `twist ã b̃ f̃` over `k(x)`, a homomorphism of groups; `redTw_some_of_mem`,
       `redTw_some_of_notMem`, `uDeg_redTw_le`.
   RC  `redTw_compRight`: `redTw (compRight φ ψ) = compRight (redTw φ) (redTw ψ)` when
       `0 < uDeg (redTw φ)`.
   RM  `uDeg_redTw_compRight`: the degree of the left side is the product of the two degrees.
   ID  (beside the stake's list; the known answer K29 (c) asks for it) `idTw`: the identity point
       `(x f, f²)` of the twist of `(a, b)` by its own cubic, over any field (over `ZMod p` it is
       `HasseBound.iotaPt`); `uDeg_idTw` (its degree is one); `substHom_X` and `compRight_idTw`
       (`ψ ∘ ι = ψ`); `redTw_idTw` (its reduction is the identity point).
  RC and RM take the polynomial `f₁` over `A` with its two images under any spelling (`hK`, `hk`),
  so that they apply to a twist by a cubic written out.  Since section 47 of the page, RT, RC, RM
  and `redTw_idTw` take the pair of `K` under any spelling too (`ha : ↑a = aK`, `hb : ↑b = bK`), so
  that they apply to the curve of a lattice, which is the coercion of a pair of `A` by a proved
  equality.

  Classical: `W = 0`; the claim is the build.  NOT proved here: that the degree of the reduction of
  a map of lattices is its degree; the place; the Frobenius.  The four-dimensional continuum gap is
  not proved.  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
module

public import Mathlib
public import Aperanton.L2GoodReduction
public import Aperanton.WeierstrassIsogenyComposition

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false

@[expose] public section

open IsLocalRing Polynomial

namespace Aperanton.ReductionOfComposition

open Aperanton.ReductionOfPoints Aperanton.GaussValuation Aperanton.TwistDegree
  Aperanton.TwistComposition Aperanton.L2GoodReduction Aperanton.WeierstrassIsogeny

noncomputable section

/-! ## The points of a curve read on an equal curve -/

section Cast

variable {F : Type*} [Field F] [DecidableEq F]

/-- The points of a curve read on an equal curve, as a homomorphism of groups. -/
def castHom {C₁ C₂ : WeierstrassCurve.Affine F} (h : C₁ = C₂) : C₁.Point →+ C₂.Point := by
  subst h
  exact AddMonoidHom.id _

theorem castHom_some {C₁ C₂ : WeierstrassCurve.Affine F} (h : C₁ = C₂) {x y : F}
    (hns : C₁.Nonsingular x y) :
    ∃ hns' : C₂.Nonsingular x y,
      castHom h (WeierstrassCurve.Affine.Point.some x y hns) =
        WeierstrassCurve.Affine.Point.some x y hns' := by
  subst h
  exact ⟨hns, rfl⟩

theorem castHom_eq_castCurvePoint {C₁ C₂ : WeierstrassCurve.Affine F} (h : C₁ = C₂)
    (P : C₁.Point) : castHom h P = castCurvePoint h P := by
  subst h
  rfl

theorem castCurvePoint_castHom_symm {C₁ C₂ : WeierstrassCurve.Affine F} (h : C₁ = C₂)
    (P : C₂.Point) : castCurvePoint h (castHom h.symm P) = P := by
  subst h
  rfl

end Cast

/-! ## The identity point of a twist by its own cubic, over any field -/

section Identity

variable {F : Type*} [Field F]

/-- `X` has positive degree. -/
lemma deg_X_pos : 0 < max (RatFunc.X : RatFunc F).num.natDegree
    (RatFunc.X : RatFunc F).denom.natDegree := by
  rw [RatFunc.num_X, natDegree_X]
  exact lt_max_of_lt_left one_pos

/-- A polynomial evaluated at `X` of `F(x)` is itself. -/
lemma eval₂_ratX (P : F[X]) :
    P.eval₂ RatFunc.C (RatFunc.X : RatFunc F) = EvaluationValuation.emb P := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [eval₂_add, hp, hq, map_add]
  | monomial n c =>
    rw [eval₂_monomial, ← C_mul_X_pow_eq_monomial, map_mul, map_pow]
    show RatFunc.C c * RatFunc.X ^ n =
      algebraMap F[X] (RatFunc F) (C c) * algebraMap F[X] (RatFunc F) X ^ n
    rw [RatFunc.algebraMap_C, RatFunc.algebraMap_X]

/-- The substitution of `X` is the identity. -/
theorem substHom_X (hX : 0 < max (RatFunc.X : RatFunc F).num.natDegree
    (RatFunc.X : RatFunc F).denom.natDegree) (R : RatFunc F) : substHom RatFunc.X hX R = R := by
  have hR : EvaluationValuation.emb R.num / EvaluationValuation.emb R.denom = R :=
    RatFunc.num_div_denom R
  calc substHom RatFunc.X hX R
      = substHom RatFunc.X hX
          (EvaluationValuation.emb R.num / EvaluationValuation.emb R.denom) := by rw [hR]
    _ = EvaluationValuation.emb R.num / EvaluationValuation.emb R.denom := by
        rw [map_div₀, substHom_emb, substHom_emb, eval₂_ratX, eval₂_ratX]
    _ = R := hR

/-- The pair `(x f, f²)` is a point of the twist of `(a, b)` by its own cubic `f`. -/
theorem nonsingular_idTw {a b : F} (h2 : (2 : F) ≠ 0) (hd : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    (twist a b (X ^ 3 + C a * X + C b)).Nonsingular
      (EvaluationValuation.emb (X * (X ^ 3 + C a * X + C b)))
      (EvaluationValuation.emb ((X ^ 3 + C a * X + C b) ^ 2)) := by
  have hΔ : (twist a b (X ^ 3 + C a * X + C b)).Δ ≠ 0 :=
    compDiscF1 h2 hd (monic_cubic_poly a b).ne_zero
  refine (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp ?_
  show (short (EvaluationValuation.emb (C a) * EvaluationValuation.emb (X ^ 3 + C a * X + C b) ^ 2)
    (EvaluationValuation.emb (C b) *
      EvaluationValuation.emb (X ^ 3 + C a * X + C b) ^ 3)).Equation _ _
  rw [equation_short]
  have hpoly : ((X ^ 3 + C a * X + C b : F[X]) ^ 2) ^ 2 =
      (X * (X ^ 3 + C a * X + C b)) ^ 3 +
        C a * (X ^ 3 + C a * X + C b) ^ 2 * (X * (X ^ 3 + C a * X + C b)) +
          C b * (X ^ 3 + C a * X + C b) ^ 3 := by ring
  have hm := congrArg (EvaluationValuation.emb (K := F)) hpoly
  simp only [map_pow, map_add, map_mul] at hm ⊢
  exact hm

/-- **The identity point** of the twist of `(a, b)` by its own cubic: `(x f, f²)`. Over `ZMod p`
it is `HasseBound.iotaPt`. -/
def idTw {a b : F} (h2 : (2 : F) ≠ 0) (hd : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    (twist a b (X ^ 3 + C a * X + C b)).Point :=
  WeierstrassCurve.Affine.Point.some _ _ (nonsingular_idTw h2 hd)

/-- The degree of the identity point is one. -/
theorem uDeg_idTw {a b : F} (h2 : (2 : F) ≠ 0) (hd : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    uDeg a b (X ^ 3 + C a * X + C b) (idTw h2 hd) = 1 := by
  have hf : EvaluationValuation.emb (X ^ 3 + C a * X + C b : F[X]) ≠ 0 :=
    (map_ne_zero_iff _ EvaluationValuation.emb_injective).mpr (monic_cubic_poly a b).ne_zero
  have e : EvaluationValuation.emb (X * (X ^ 3 + C a * X + C b)) /
      EvaluationValuation.emb (X ^ 3 + C a * X + C b : F[X]) = RatFunc.X := by
    rw [map_mul, mul_div_cancel_right₀ _ hf]
    exact RatFunc.algebraMap_X
  have h1 : uDeg a b (X ^ 3 + C a * X + C b) (idTw h2 hd) =
      max (EvaluationValuation.emb (X * (X ^ 3 + C a * X + C b)) /
          EvaluationValuation.emb (X ^ 3 + C a * X + C b : F[X])).num.natDegree
        (EvaluationValuation.emb (X * (X ^ 3 + C a * X + C b)) /
          EvaluationValuation.emb (X ^ 3 + C a * X + C b : F[X])).denom.natDegree := rfl
  rw [h1, e, RatFunc.num_X, RatFunc.denom_X, natDegree_X, natDegree_one]
  exact max_eq_left (Nat.zero_le 1)

theorem uDeg_idTw_pos {a b : F} (h2 : (2 : F) ≠ 0) (hd : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    0 < uDeg a b (X ^ 3 + C a * X + C b) (idTw h2 hd) := by
  rw [uDeg_idTw]
  exact one_pos

/-- **The identity point is a unit of the composition**: `ψ ∘ ι = ψ`. -/
theorem compRight_idTw [DecidableEq (RatFunc F)] {a₂ b₂ a₃ b₃ : F} (h2 : (2 : F) ≠ 0)
    (hd₂ : 4 * a₂ ^ 3 + 27 * b₂ ^ 2 ≠ 0) (hd₃ : 4 * a₃ ^ 3 + 27 * b₃ ^ 2 ≠ 0)
    (ψ : (twist a₃ b₃ (X ^ 3 + C a₂ * X + C b₂)).Point) :
    compRight h2 hd₃ (monic_cubic_poly a₂ b₂).ne_zero (uDeg_idTw_pos h2 hd₂) ψ = ψ := by
  have hf0 : (X ^ 3 + C a₂ * X + C b₂ : F[X]) ≠ 0 := (monic_cubic_poly a₂ b₂).ne_zero
  have hf : EvaluationValuation.emb (X ^ 3 + C a₂ * X + C b₂ : F[X]) ≠ 0 :=
    (map_ne_zero_iff _ EvaluationValuation.emb_injective).mpr hf0
  have hc : WeierstrassCurve.Affine.Point.some (compX1 (uDeg_idTw_pos h2 hd₂))
      (compY1 (uDeg_idTw_pos h2 hd₂)) (compH1 (uDeg_idTw_pos h2 hd₂)) =
      WeierstrassCurve.Affine.Point.some _ _ (nonsingular_idTw h2 hd₂) :=
    (compPhiEq (uDeg_idTw_pos h2 hd₂)).symm
  rw [WeierstrassCurve.Affine.Point.some.injEq] at hc
  have hu : compX1 (uDeg_idTw_pos h2 hd₂) /
      EvaluationValuation.emb (X ^ 3 + C a₂ * X + C b₂ : F[X]) = RatFunc.X := by
    rw [hc.1, map_mul, mul_div_cancel_right₀ _ hf]
    exact RatFunc.algebraMap_X
  have hw : compY1 (uDeg_idTw_pos h2 hd₂) /
      EvaluationValuation.emb (X ^ 3 + C a₂ * X + C b₂ : F[X]) ^ 2 = 1 := by
    rw [hc.2, map_pow, div_self (pow_ne_zero 2 hf)]
  have hσ : substHom (compX1 (uDeg_idTw_pos h2 hd₂) /
      EvaluationValuation.emb (X ^ 3 + C a₂ * X + C b₂ : F[X]))
      (compU1Deg (uDeg_idTw_pos h2 hd₂)) = substHom RatFunc.X deg_X_pos :=
    substHom_congr hu _ _
  cases ψ with
  | zero => exact map_zero _
  | some X₂ Y₂ h₂ =>
    obtain ⟨hns, e⟩ := compRight_some h2 hd₃ hf0 (uDeg_idTw_pos h2 hd₂) h₂
    rw [e]
    refine point_some_congr _ _ ?_ ?_
    · rw [hσ, substHom_X, hw, inv_one, one_pow, mul_one]
    · rw [hσ, substHom_X, hw, inv_one, one_pow, mul_one]

end Identity

variable {K : Type*} [Field K] (A : ValuationSubring K)

/-! ## RS. The reduction of a substitution -/

/-- The constants of `A`, in the Gauss ring. -/
def constG : A →+* gaussSubring A := (polyG A).comp Polynomial.C

lemma coe_constG (c : A) : ((constG A c : gaussSubring A) : RatFunc K) = RatFunc.C (c : K) := by
  show algebraMap K[X] (RatFunc K) ((C c : A[X]).map A.subtype) = RatFunc.C (c : K)
  rw [Polynomial.map_C]
  exact RatFunc.algebraMap_C _

lemma resG_constG (c : A) : resG A (constG A c) = RatFunc.C (residue A c) := by
  show resG A (polyG A (C c)) = RatFunc.C (residue A c)
  rw [resG_polyG, rho_apply, Polynomial.map_C]
  exact RatFunc.algebraMap_C _

/-- A polynomial over `A` in an element of the Gauss ring is in the Gauss ring, with its
reduction. -/
lemma eval₂_memG (r : gaussSubring A) (P : A[X]) :
    (P.map A.subtype).eval₂ RatFunc.C (r : RatFunc K) =
        ((P.eval₂ (constG A) r : gaussSubring A) : RatFunc K) ∧
      resG A (P.eval₂ (constG A) r) = (P.map (residue A)).eval₂ RatFunc.C (resG A r) := by
  constructor
  · have h := Polynomial.hom_eval₂ P (constG A) (gaussSubring A).subtype r
    have hc : (gaussSubring A).subtype.comp (constG A) = RatFunc.C.comp A.subtype := by
      ext c
      exact coe_constG A c
    rw [hc] at h
    rw [Polynomial.eval₂_map]
    exact h.symm
  · have h := Polynomial.hom_eval₂ P (constG A) (resG A) r
    have hc : (resG A).comp (constG A) = RatFunc.C.comp (residue A) := by
      ext c
      exact resG_constG A c
    rw [hc] at h
    rw [Polynomial.eval₂_map]
    exact h

/-- An element of the Gauss ring that is a constant reduces to a constant. -/
lemma resG_of_coe_eq_C (r : gaussSubring A) (c : K) (hc : (r : RatFunc K) = RatFunc.C c) :
    ∃ c' : A, resG A r = RatFunc.C (residue A c') := by
  obtain ⟨g, h, hh, e⟩ := (mem_gaussSubring A).mp r.2
  have e0 : RatFunc.C c * iota A h = iota A g := by rw [← hc]; exact e
  have e1 : g.map A.subtype = C c * h.map A.subtype := by
    apply RatFunc.algebraMap_injective K
    rw [map_mul, RatFunc.algebraMap_C]
    exact e0.symm
  obtain ⟨j, hj⟩ : ∃ j, (rho A h).coeff j ≠ 0 := by
    by_contra hall
    apply hh
    ext j
    rw [coeff_zero]
    by_contra hj
    exact hall ⟨j, hj⟩
  rw [rho_apply, coeff_map] at hj
  have hu : IsUnit (h.coeff j) := isUnit_of_residue_ne_zero hj
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  have hv' : ((h.coeff j : A) : K) * (v : K) = 1 := congrArg Subtype.val hv
  have ecj := congrArg (fun q : K[X] ↦ q.coeff j) e1
  simp only [coeff_map, coeff_C_mul] at ecj
  have ecj' : ((g.coeff j : A) : K) = c * ((h.coeff j : A) : K) := ecj
  have hcm : c = ((g.coeff j * v : A) : K) := by
    show c = ((g.coeff j : A) : K) * (v : K)
    rw [ecj', mul_assoc, hv', mul_one]
  have e2 : g = C (g.coeff j * v) * h := by
    apply Polynomial.map_injective A.subtype (fun x y hxy ↦ Subtype.ext hxy)
    rw [e1, Polynomial.map_mul, Polynomial.map_C, hcm]
    rfl
  refine ⟨g.coeff j * v, ?_⟩
  rw [resG_apply A r hh e]
  unfold fracRes
  have e3 : rho A g = C (residue A (g.coeff j * v)) * rho A h := by
    rw [e2, map_mul, rho_apply, Polynomial.map_C, ← e2]
  rw [e3, map_mul, RatFunc.algebraMap_C, mul_div_cancel_right₀ _ (algRes_ne_zero A hh)]

/-- If the reduction of an element of the Gauss ring has positive degree, so has the element. -/
lemma pos_deg_of_resG (r : gaussSubring A)
    (hdt : 0 < max (resG A r).num.natDegree (resG A r).denom.natDegree) :
    0 < max (r : RatFunc K).num.natDegree (r : RatFunc K).denom.natDegree := by
  by_contra h0
  have hn : (r : RatFunc K).num.natDegree = 0 := by
    have := le_max_left (r : RatFunc K).num.natDegree (r : RatFunc K).denom.natDegree
    omega
  have hd : (r : RatFunc K).denom.natDegree = 0 := by
    have := le_max_right (r : RatFunc K).num.natDegree (r : RatFunc K).denom.natDegree
    omega
  have hnum := Polynomial.eq_C_of_natDegree_eq_zero hn
  have hden := Polynomial.eq_C_of_natDegree_eq_zero hd
  have hr : (r : RatFunc K) =
      RatFunc.C ((r : RatFunc K).num.coeff 0 / (r : RatFunc K).denom.coeff 0) := by
    have h1 := RatFunc.num_div_denom (r : RatFunc K)
    rw [map_div₀, ← RatFunc.algebraMap_C, ← RatFunc.algebraMap_C, ← hnum, ← hden]
    exact h1.symm
  obtain ⟨c', hc'⟩ := resG_of_coe_eq_C A r _ hr
  rw [hc', RatFunc.num_C, RatFunc.denom_C] at hdt
  simp at hdt

/-- **RS, the reduction of a substitution.** -/
theorem substHom_memG (r : gaussSubring A)
    (hdt : 0 < max (resG A r).num.natDegree (resG A r).denom.natDegree) (s : gaussSubring A) :
    ∃ q : gaussSubring A,
      (q : RatFunc K) = substHom (r : RatFunc K) (pos_deg_of_resG A r hdt) (s : RatFunc K) ∧
        resG A q = substHom (resG A r) hdt (resG A s) := by
  obtain ⟨g, h, hh, e⟩ := (mem_gaussSubring A).mp s.2
  obtain ⟨hg1, hg2⟩ := eval₂_memG A r g
  obtain ⟨hh1, hh2⟩ := eval₂_memG A r h
  have hne : resG A (h.eval₂ (constG A) r) ≠ 0 := by
    rw [hh2]
    exact eval₂_C_ne_zero_of_pos_deg hdt hh
  have hunit : IsUnit (h.eval₂ (constG A) r) := isUnit_of_residue_ne_zero hne
  obtain ⟨w, hw⟩ := hunit
  have e1 : substHom (r : RatFunc K) (pos_deg_of_resG A r hdt) (iota A g) =
      (g.map A.subtype).eval₂ RatFunc.C (r : RatFunc K) := substHom_emb _ _ (g.map A.subtype)
  have e2 : substHom (r : RatFunc K) (pos_deg_of_resG A r hdt) (iota A h) =
      (h.map A.subtype).eval₂ RatFunc.C (r : RatFunc K) := substHom_emb _ _ (h.map A.subtype)
  have e' : substHom (r : RatFunc K) (pos_deg_of_resG A r hdt) (s : RatFunc K) *
      substHom (r : RatFunc K) (pos_deg_of_resG A r hdt) (iota A h) =
      substHom (r : RatFunc K) (pos_deg_of_resG A r hdt) (iota A g) := by
    rw [← map_mul, e]
  rw [e1, e2, hg1, hh1, ← hw] at e'
  have hw1 : ((w : gaussSubring A) : RatFunc K) *
      (((w⁻¹ : (gaussSubring A)ˣ) : gaussSubring A) : RatFunc K) = 1 := by
    have h1 : (w : gaussSubring A) * ((w⁻¹ : (gaussSubring A)ˣ) : gaussSubring A) = 1 :=
      w.mul_inv
    exact congrArg (fun t : gaussSubring A ↦ (t : RatFunc K)) h1
  refine ⟨g.eval₂ (constG A) r * ((w⁻¹ : (gaussSubring A)ˣ) : gaussSubring A), ?_, ?_⟩
  · show ((g.eval₂ (constG A) r : gaussSubring A) : RatFunc K) *
        (((w⁻¹ : (gaussSubring A)ˣ) : gaussSubring A) : RatFunc K) = _
    rw [← e', mul_assoc, hw1, mul_one]
  · have hv : resG A ((w⁻¹ : (gaussSubring A)ˣ) : gaussSubring A) =
        ((h.map (residue A)).eval₂ RatFunc.C (resG A r))⁻¹ := by
      have h1 : resG A (w : gaussSubring A) *
          resG A ((w⁻¹ : (gaussSubring A)ˣ) : gaussSubring A) = 1 := by
        rw [← map_mul, Units.mul_inv, map_one]
      rw [hw, hh2] at h1
      exact eq_inv_of_mul_eq_one_right h1
    have e3 : substHom (resG A r) hdt
        (algebraMap (ResidueField A)[X] (RatFunc (ResidueField A)) (rho A g)) =
        (g.map (residue A)).eval₂ RatFunc.C (resG A r) := substHom_emb _ _ (rho A g)
    have e4 : substHom (resG A r) hdt
        (algebraMap (ResidueField A)[X] (RatFunc (ResidueField A)) (rho A h)) =
        (h.map (residue A)).eval₂ RatFunc.C (resG A r) := substHom_emb _ _ (rho A h)
    rw [map_mul, hg2, hv, resG_apply A s hh e]
    unfold fracRes
    rw [map_div₀, e3, e4, div_eq_mul_inv]

/-- **RN, a substitution keeps what is not integral.** -/
theorem substHom_notMemG (r : gaussSubring A)
    (hdt : 0 < max (resG A r).num.natDegree (resG A r).denom.natDegree) {R : RatFunc K}
    (hR : R ∉ gaussSubring A) :
    substHom (r : RatFunc K) (pos_deg_of_resG A r hdt) R ∉ gaussSubring A := by
  intro hmem
  obtain ⟨ξ, hξ, hξ0⟩ := exists_inv_coe (resG A) hR
  obtain ⟨q, hq, hvq⟩ := substHom_memG A r hdt ξ
  rw [hξ0, map_zero] at hvq
  have hR0 : R ≠ 0 := ne_zero_of_notMem hR
  have hmul : q * (⟨_, hmem⟩ : gaussSubring A) = 1 := by
    apply Subtype.ext
    show (q : RatFunc K) * substHom (r : RatFunc K) (pos_deg_of_resG A r hdt) R = 1
    rw [hq, hξ, ← map_mul, inv_mul_cancel₀ hR0, map_one]
  have h1 := congrArg (resG A) hmul
  rw [map_mul, hvq, zero_mul, map_one] at h1
  exact zero_ne_one h1

/-! ## The cubic of a pair of `A`, and the coercions written out -/

/-- The ordinate of a point of the twist whose abscissa is in the Gauss ring is in it. -/
theorem ordinate_memG {a b : A} (f : A[X]) {fK : K[X]} (hK : f.map A.subtype = fK)
    {X Y : RatFunc K} (h : (twist (a : K) (b : K) fK).Nonsingular X Y)
    (hX : X ∈ gaussSubring A) : Y ∈ gaussSubring A := by
  subst hK
  have h1 : (curveK (gaussSubring A) (polyG A (C a * f ^ 2))
      (polyG A (C b * f ^ 3))).Nonsingular X Y := by
    rw [GaussValuation.curveK_eq_twist a b f]
    exact h
  exact y_mem_of_x_mem h1.1 hX

/-- The cubic of a pair of `A`. -/
def cubicA (a b : A) : A[X] := X ^ 3 + C a * X + C b

lemma cubicA_map_subtype (a b : A) :
    (cubicA A a b).map A.subtype = X ^ 3 + C (a : K) * X + C (b : K) := by
  unfold cubicA
  rw [Polynomial.map_add, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C, Polynomial.map_C]
  rfl

lemma cubicA_map_residue (a b : A) :
    (cubicA A a b).map (residue A) = X ^ 3 + C (residue A a) * X + C (residue A b) := by
  unfold cubicA
  rw [Polynomial.map_add, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C, Polynomial.map_C]

lemma monic_cubicA (a b : A) : (cubicA A a b).Monic := by
  unfold cubicA
  rw [add_assoc]
  exact Polynomial.monic_X_pow_add (lt_of_le_of_lt Polynomial.degree_linear_le (by decide))

/-- The discriminant of a good pair, read in `K` with the coercion written out (so that the
implicit arguments of `compRight` are the coercions, letter for letter). -/
lemma disc_ne_zero_coe {a b : A} (hg : Good A a b) : 4 * (a : K) ^ 3 + 27 * (b : K) ^ 2 ≠ 0 :=
  hg.disc_ne_zero A.subtype

lemma two_ne_zero_coe {a b : A} (hg : Good A a b) : (2 : K) ≠ 0 := hg.two_ne_zero A.subtype

/-- The discriminant of a good pair, at a pair of `K` equal to its coercions. -/
lemma disc_ne_zero_sp {a b : A} (hg : Good A a b) {aK bK : K} (ha : (a : K) = aK)
    (hb : (b : K) = bK) : 4 * aK ^ 3 + 27 * bK ^ 2 ≠ 0 := by
  subst ha hb
  exact hg.disc_ne_zero A.subtype

/-- The image over `K` of the cubic of a pair of `A`, at a pair of `K` equal to its coercions. -/
lemma cubicA_map_subtype_sp {a b : A} {aK bK : K} (ha : (a : K) = aK) (hb : (b : K) = bK) :
    (cubicA A a b).map A.subtype = X ^ 3 + C aK * X + C bK := by
  subst ha hb
  exact cubicA_map_subtype A a b

/-- The image over `K` of a monic polynomial over `A` is not zero. -/
lemma map_subtype_ne_zero {f : A[X]} (hf : f.Monic) {fK : K[X]} (hK : f.map A.subtype = fK) :
    fK ≠ 0 := by
  subst hK
  exact (hf.map A.subtype).ne_zero

/-- The reduction of a monic polynomial over `A` is not zero. -/
lemma map_residue_ne_zero {f : A[X]} (hf : f.Monic) {fk : (ResidueField A)[X]}
    (hk : f.map (residue A) = fk) : fk ≠ 0 := by
  subst hk
  exact (hf.map (residue A)).ne_zero

/-! ## RT. The reduction on the twists of `TwistDegree` -/

variable [DecidableEq (RatFunc K)] [DecidableEq (RatFunc (ResidueField A))]

/-- **RT.** The reduction of the points of a twist over `K(x)` to the points of the twist over
`k(x)`, a homomorphism of groups. -/
def redTw {a b : A} (hg : Good A a b) (f : A[X]) (hf : f.Monic) {aK bK : K}
    (ha : (a : K) = aK) (hb : (b : K) = bK) {fK : K[X]}
    {fk : (ResidueField A)[X]} (hK : f.map A.subtype = fK) (hk : f.map (residue A) = fk) :
    (twist aK bK fK).Point →+ (twist (residue A a) (residue A b) fk).Point := by
  subst ha hb hK hk
  exact (castHom (curveAlong_resG_twist a b f)).comp
    ((redHom (resG A) (GaussValuation.good_twist hg f hf)).comp
      (castHom (GaussValuation.curveK_eq_twist a b f).symm))

/-- The reduction of a point with coordinates in the Gauss ring. -/
theorem redTw_some_of_mem {a b : A} (hg : Good A a b) (f : A[X]) (hf : f.Monic) {aK bK : K}
    (ha : (a : K) = aK) (hb : (b : K) = bK) {fK : K[X]}
    {fk : (ResidueField A)[X]} (hK : f.map A.subtype = fK) (hk : f.map (residue A) = fk)
    {X Y : RatFunc K} (h : (twist aK bK fK).Nonsingular X Y) (X' Y' : gaussSubring A)
    (hX : X = X') (hY : Y = Y') :
    ∃ hns, redTw A hg f hf ha hb hK hk (WeierstrassCurve.Affine.Point.some X Y h) =
      WeierstrassCurve.Affine.Point.some (resG A X') (resG A Y') hns := by
  subst ha hb hK hk
  obtain ⟨h1, e1⟩ := castHom_some (GaussValuation.curveK_eq_twist a b f).symm h
  obtain ⟨h2, e2⟩ := red_some_coords (resG A) (GaussValuation.good_twist hg f hf) h1 X' Y' hX hY
  obtain ⟨h3, e3⟩ := castHom_some (curveAlong_resG_twist a b f) h2
  refine ⟨h3, ?_⟩
  show castHom (curveAlong_resG_twist a b f) (redHom (resG A) (GaussValuation.good_twist hg f hf)
    (castHom (GaussValuation.curveK_eq_twist a b f).symm
      (WeierstrassCurve.Affine.Point.some X Y h))) = _
  rw [e1, redHom_apply, e2, e3]

/-- The reduction of a point whose abscissa is outside the Gauss ring is zero. -/
theorem redTw_some_of_notMem {a b : A} (hg : Good A a b) (f : A[X]) (hf : f.Monic) {aK bK : K}
    (ha : (a : K) = aK) (hb : (b : K) = bK) {fK : K[X]}
    {fk : (ResidueField A)[X]} (hK : f.map A.subtype = fK) (hk : f.map (residue A) = fk)
    {X Y : RatFunc K} (h : (twist aK bK fK).Nonsingular X Y)
    (hX : X ∉ gaussSubring A) :
    redTw A hg f hf ha hb hK hk (WeierstrassCurve.Affine.Point.some X Y h) = 0 := by
  subst ha hb hK hk
  obtain ⟨h1, e1⟩ := castHom_some (GaussValuation.curveK_eq_twist a b f).symm h
  show castHom (curveAlong_resG_twist a b f) (redHom (resG A) (GaussValuation.good_twist hg f hf)
    (castHom (GaussValuation.curveK_eq_twist a b f).symm
      (WeierstrassCurve.Affine.Point.some X Y h))) = 0
  rw [e1, redHom_apply, red_some_of_notMem (resG A) (GaussValuation.good_twist hg f hf) h1 hX,
    map_zero]

/-- The degree does not rise under the reduction. -/
theorem uDeg_redTw_le {a b : A} (hg : Good A a b) (f : A[X]) (hf : f.Monic) {aK bK : K}
    (ha : (a : K) = aK) (hb : (b : K) = bK) {fK : K[X]}
    {fk : (ResidueField A)[X]} (hK : f.map A.subtype = fK) (hk : f.map (residue A) = fk)
    (P : (twist aK bK fK).Point) :
    uDeg (residue A a) (residue A b) fk (redTw A hg f hf ha hb hK hk P) ≤ uDeg aK bK fK P := by
  subst ha hb hK hk
  have h := uDeg_red_resG_le A hg f hf (castHom (GaussValuation.curveK_eq_twist a b f).symm P)
  rw [castCurvePoint_castHom_symm, ← castHom_eq_castCurvePoint] at h
  exact h

/-! ## RC. The reduction commutes with composition -/

/-- The reduction of the identity point is the identity point. -/
theorem redTw_idTw {a b : A} (hg : Good A a b) {aK bK : K} (ha : (a : K) = aK)
    (hb : (b : K) = bK) :
    redTw A hg (cubicA A a b) (monic_cubicA A a b) ha hb (cubicA_map_subtype_sp A ha hb)
        (cubicA_map_residue A a b) (idTw (two_ne_zero_coe A hg) (disc_ne_zero_sp A hg ha hb)) =
      idTw (hg.two_ne_zero (residue A)) (hg.disc_ne_zero (residue A)) := by
  subst ha hb
  have hX : EvaluationValuation.emb (X * (X ^ 3 + C (a : K) * X + C (b : K))) =
      ((polyG A (X * cubicA A a b) : gaussSubring A) : RatFunc K) := by
    rw [coe_polyG, iota_apply, Polynomial.map_mul, Polynomial.map_X, cubicA_map_subtype]
    rfl
  have hY : EvaluationValuation.emb ((X ^ 3 + C (a : K) * X + C (b : K)) ^ 2) =
      ((polyG A (cubicA A a b ^ 2) : gaussSubring A) : RatFunc K) := by
    rw [coe_polyG, iota_apply, Polynomial.map_pow, cubicA_map_subtype]
    rfl
  unfold idTw
  obtain ⟨hns, e⟩ := redTw_some_of_mem A hg (cubicA A a b) (monic_cubicA A a b) rfl rfl
    (cubicA_map_subtype_sp A rfl rfl) (cubicA_map_residue A a b)
    (nonsingular_idTw (two_ne_zero_coe A hg) (disc_ne_zero_sp A hg rfl rfl))
    (polyG A (X * cubicA A a b)) (polyG A (cubicA A a b ^ 2)) hX hY
  rw [e]
  refine point_some_congr _ _ ?_ ?_
  · rw [resG_polyG, rho_apply, Polynomial.map_mul, Polynomial.map_X, cubicA_map_residue]
    rfl
  · rw [resG_polyG, rho_apply, Polynomial.map_pow, cubicA_map_residue]
    rfl

/-- **RC, the reduction commutes with composition.** The polynomial `f₁` is given over `A`, with
its images over `K` and over the residue field under any spelling (`hK`, `hk`), so that the
theorem applies to a twist by a cubic written out. -/
theorem redTw_compRight {a₂ b₂ a₃ b₃ : A} (hg₂ : Good A a₂ b₂) (hg₃ : Good A a₃ b₃) (f₁ : A[X])
    (hf₁ : f₁.Monic) {a₂K b₂K a₃K b₃K : K} (ha₂ : (a₂ : K) = a₂K) (hb₂ : (b₂ : K) = b₂K)
    (ha₃ : (a₃ : K) = a₃K) (hb₃ : (b₃ : K) = b₃K) {f₁K : K[X]} {f₁k : (ResidueField A)[X]}
    (hK : f₁.map A.subtype = f₁K) (hk : f₁.map (residue A) = f₁k)
    (φ : (twist a₂K b₂K f₁K).Point) (hφK : 0 < uDeg a₂K b₂K f₁K φ)
    (hφt : 0 < uDeg (residue A a₂) (residue A b₂) f₁k
      (redTw A hg₂ f₁ hf₁ ha₂ hb₂ hK hk φ))
    (ψ : (twist a₃K b₃K (X ^ 3 + C a₂K * X + C b₂K)).Point) :
    redTw A hg₃ f₁ hf₁ ha₃ hb₃ hK hk
        (compRight (two_ne_zero_coe A hg₃) (disc_ne_zero_sp A hg₃ ha₃ hb₃)
          (map_subtype_ne_zero A hf₁ hK) hφK ψ) =
      compRight (hg₃.two_ne_zero (residue A)) (hg₃.disc_ne_zero (residue A))
        (map_residue_ne_zero A hf₁ hk) hφt
        (redTw A hg₃ (cubicA A a₂ b₂) (monic_cubicA A a₂ b₂) ha₃ hb₃
          (cubicA_map_subtype_sp A ha₂ hb₂) (cubicA_map_residue A a₂ b₂) ψ) := by
  subst ha₂ hb₂ ha₃ hb₃ hK hk
  have hφ0 : redTw A hg₂ f₁ hf₁ rfl rfl rfl rfl φ ≠ 0 := by
    intro h0
    rw [h0, uDeg_zero] at hφt
    exact lt_irrefl 0 hφt
  -- the coordinates of `φ`, in the Gauss ring
  obtain ⟨X₁, Y₁, h₁, hφeq⟩ := exists_some_of_uDeg_pos hφK
  have hX₁ : X₁ ∈ gaussSubring A := by
    by_contra hX
    apply hφ0
    rw [hφeq]
    exact redTw_some_of_notMem A hg₂ f₁ hf₁ rfl rfl rfl rfl h₁ hX
  have hY₁ : Y₁ ∈ gaussSubring A := ordinate_memG A f₁ rfl h₁ hX₁
  obtain ⟨hnsφ, eφ⟩ := redTw_some_of_mem A hg₂ f₁ hf₁ rfl rfl rfl rfl h₁ ⟨X₁, hX₁⟩ ⟨Y₁, hY₁⟩ rfl rfl
  -- the coordinates the composition reads
  have hcK : compX1 hφK = X₁ ∧ compY1 hφK = Y₁ := by
    have h := (compPhiEq hφK).symm.trans hφeq
    rw [WeierstrassCurve.Affine.Point.some.injEq] at h
    exact h
  have hck : compX1 hφt = resG A ⟨X₁, hX₁⟩ ∧ compY1 hφt = resG A ⟨Y₁, hY₁⟩ := by
    have h := (compPhiEq hφt).symm.trans
      ((congrArg (redTw A hg₂ f₁ hf₁ rfl rfl rfl rfl) hφeq).trans eφ)
    rw [WeierstrassCurve.Affine.Point.some.injEq] at h
    exact h
  -- the polynomial `f₁` is a unit of the Gauss ring
  have hrho : rho A f₁ ≠ 0 := by
    rw [rho_apply]
    exact (hf₁.map _).ne_zero
  have hfK : iota A f₁ ≠ 0 := iota_ne_zero A hrho
  have hfk : algebraMap (ResidueField A)[X] (RatFunc (ResidueField A)) (f₁.map (residue A)) ≠ 0 :=
    algRes_ne_zero A hrho
  obtain ⟨vf, hvf⟩ := (isUnit_polyG A f₁ hrho).exists_right_inv
  have hvfK : (vf : RatFunc K) = (iota A f₁)⁻¹ := by
    have h1 : iota A f₁ * (vf : RatFunc K) = 1 := congrArg Subtype.val hvf
    exact eq_inv_of_mul_eq_one_right h1
  have hvfk : resG A vf =
      (algebraMap (ResidueField A)[X] (RatFunc (ResidueField A)) (f₁.map (residue A)))⁻¹ := by
    have h1 := congrArg (resG A) hvf
    rw [map_mul, map_one, resG_polyG, rho_apply] at h1
    exact eq_inv_of_mul_eq_one_right h1
  -- `u₁ = X₁ / f₁` and `w₁ = Y₁ / f₁²`
  have hr₁K : (((⟨X₁, hX₁⟩ : gaussSubring A) * vf : gaussSubring A) : RatFunc K) =
      compX1 hφK / EvaluationValuation.emb (f₁.map A.subtype) := by
    show X₁ * (vf : RatFunc K) = _
    rw [hvfK, hcK.1, div_eq_mul_inv]
    rfl
  have hr₁k : resG A ((⟨X₁, hX₁⟩ : gaussSubring A) * vf) =
      compX1 hφt / EvaluationValuation.emb (f₁.map (residue A)) := by
    rw [map_mul, hvfk, hck.1, div_eq_mul_inv]
    rfl
  have hdt : 0 < max (resG A ((⟨X₁, hX₁⟩ : gaussSubring A) * vf)).num.natDegree
      (resG A ((⟨X₁, hX₁⟩ : gaussSubring A) * vf)).denom.natDegree := by
    rw [hr₁k]
    exact compU1Deg hφt
  have hσK : substHom (compX1 hφK / EvaluationValuation.emb (f₁.map A.subtype)) (compU1Deg hφK) =
      substHom (((⟨X₁, hX₁⟩ : gaussSubring A) * vf : gaussSubring A) : RatFunc K)
        (pos_deg_of_resG A _ hdt) := substHom_congr hr₁K.symm _ _
  have hσk : substHom (compX1 hφt / EvaluationValuation.emb (f₁.map (residue A)))
      (compU1Deg hφt) = substHom (resG A ((⟨X₁, hX₁⟩ : gaussSubring A) * vf)) hdt :=
    substHom_congr hr₁k.symm _ _
  have hw₁K : (((⟨Y₁, hY₁⟩ : gaussSubring A) * vf ^ 2 : gaussSubring A) : RatFunc K) =
      compY1 hφK / EvaluationValuation.emb (f₁.map A.subtype) ^ 2 := by
    show Y₁ * (vf : RatFunc K) ^ 2 = _
    rw [hvfK, hcK.2, div_eq_mul_inv, inv_pow]
    rfl
  have hw₁k : resG A ((⟨Y₁, hY₁⟩ : gaussSubring A) * vf ^ 2) =
      compY1 hφt / EvaluationValuation.emb (f₁.map (residue A)) ^ 2 := by
    rw [map_mul, map_pow, hvfk, hck.2, div_eq_mul_inv, inv_pow]
    rfl
  have hw₁ne : resG A ((⟨Y₁, hY₁⟩ : gaussSubring A) * vf ^ 2) ≠ 0 := by
    rw [hw₁k]
    exact compW1Ne (map_residue_ne_zero A hf₁ rfl) hφt
  obtain ⟨wi, hwi⟩ := (isUnit_of_residue_ne_zero hw₁ne).exists_right_inv
  have hwiK : (wi : RatFunc K) =
      (compY1 hφK / EvaluationValuation.emb (f₁.map A.subtype) ^ 2)⁻¹ := by
    have h1 : (((⟨Y₁, hY₁⟩ : gaussSubring A) * vf ^ 2 : gaussSubring A) : RatFunc K) *
        (wi : RatFunc K) = 1 := congrArg Subtype.val hwi
    rw [hw₁K] at h1
    exact eq_inv_of_mul_eq_one_right h1
  have hwik : resG A wi =
      (compY1 hφt / EvaluationValuation.emb (f₁.map (residue A)) ^ 2)⁻¹ := by
    have h1 := congrArg (resG A) hwi
    rw [map_mul, map_one, hw₁k] at h1
    exact eq_inv_of_mul_eq_one_right h1
  cases ψ with
  | zero =>
    have e0 : (WeierstrassCurve.Affine.Point.zero :
        (twist (a₃ : K) (b₃ : K) (X ^ 3 + C (a₂ : K) * X + C (b₂ : K))).Point) = 0 := rfl
    rw [e0, map_zero, map_zero, map_zero, map_zero]
  | some X₂ Y₂ h₂ =>
    obtain ⟨hnsK, eK⟩ := compRight_some (two_ne_zero_coe A hg₃) (disc_ne_zero_sp A hg₃ rfl rfl)
      (map_subtype_ne_zero A hf₁ rfl) hφK h₂
    rw [eK]
    by_cases hX₂ : X₂ ∈ gaussSubring A
    · have hY₂ : Y₂ ∈ gaussSubring A :=
        ordinate_memG A (cubicA A a₂ b₂) (cubicA_map_subtype A a₂ b₂) h₂ hX₂
      obtain ⟨hnsψ, eψ⟩ := redTw_some_of_mem A hg₃ (cubicA A a₂ b₂) (monic_cubicA A a₂ b₂) rfl rfl
        (cubicA_map_subtype_sp A rfl rfl) (cubicA_map_residue A a₂ b₂) h₂ ⟨X₂, hX₂⟩ ⟨Y₂, hY₂⟩ rfl rfl
      obtain ⟨hnsk, ek⟩ := compRight_some (hg₃.two_ne_zero (residue A))
        (hg₃.disc_ne_zero (residue A)) (map_residue_ne_zero A hf₁ rfl) hφt hnsψ
      obtain ⟨qX, hqX, hvX⟩ := substHom_memG A _ hdt ⟨X₂, hX₂⟩
      obtain ⟨qY, hqY, hvY⟩ := substHom_memG A _ hdt ⟨Y₂, hY₂⟩
      have hXeq : substHom (compX1 hφK / EvaluationValuation.emb (f₁.map A.subtype))
          (compU1Deg hφK) X₂ *
          (compY1 hφK / EvaluationValuation.emb (f₁.map A.subtype) ^ 2)⁻¹ ^ 2 =
          ((qX * wi ^ 2 : gaussSubring A) : RatFunc K) := by
        show _ = (qX : RatFunc K) * (wi : RatFunc K) ^ 2
        rw [hσK, hqX, hwiK]
      have hYeq : substHom (compX1 hφK / EvaluationValuation.emb (f₁.map A.subtype))
          (compU1Deg hφK) Y₂ *
          (compY1 hφK / EvaluationValuation.emb (f₁.map A.subtype) ^ 2)⁻¹ ^ 3 =
          ((qY * wi ^ 3 : gaussSubring A) : RatFunc K) := by
        show _ = (qY : RatFunc K) * (wi : RatFunc K) ^ 3
        rw [hσK, hqY, hwiK]
      obtain ⟨hnsR, eR⟩ := redTw_some_of_mem A hg₃ f₁ hf₁ rfl rfl rfl rfl hnsK (qX * wi ^ 2)
        (qY * wi ^ 3) hXeq hYeq
      rw [eR, eψ, ek]
      refine point_some_congr _ _ ?_ ?_
      · rw [map_mul, map_pow, hvX, hwik, hσk]
      · rw [map_mul, map_pow, hvY, hwik, hσk]
    · rw [redTw_some_of_notMem A hg₃ (cubicA A a₂ b₂) (monic_cubicA A a₂ b₂) rfl rfl
        (cubicA_map_subtype_sp A rfl rfl) (cubicA_map_residue A a₂ b₂) h₂ hX₂, map_zero]
      apply redTw_some_of_notMem A hg₃ f₁ hf₁ rfl rfl rfl rfl hnsK
      intro hmem
      have hσX : substHom (((⟨X₁, hX₁⟩ : gaussSubring A) * vf : gaussSubring A) : RatFunc K)
          (pos_deg_of_resG A _ hdt) X₂ ∈ gaussSubring A := by
        have h1 : (((⟨_, hmem⟩ : gaussSubring A) *
            ((⟨Y₁, hY₁⟩ : gaussSubring A) * vf ^ 2) ^ 2 : gaussSubring A) : RatFunc K) =
            substHom (((⟨X₁, hX₁⟩ : gaussSubring A) * vf : gaussSubring A) : RatFunc K)
              (pos_deg_of_resG A _ hdt) X₂ := by
          show substHom (compX1 hφK / EvaluationValuation.emb (f₁.map A.subtype))
              (compU1Deg hφK) X₂ *
              (compY1 hφK / EvaluationValuation.emb (f₁.map A.subtype) ^ 2)⁻¹ ^ 2 *
              (((⟨Y₁, hY₁⟩ : gaussSubring A) * vf ^ 2 : gaussSubring A) : RatFunc K) ^ 2 = _
          rw [hw₁K, hσK]
          have hne : compY1 hφK / EvaluationValuation.emb (f₁.map A.subtype) ^ 2 ≠ 0 :=
            compW1Ne (map_subtype_ne_zero A hf₁ rfl) hφK
          rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hne, one_pow, mul_one]
        rw [← h1]
        exact SetLike.coe_mem _
      exact substHom_notMemG A _ hdt hX₂ hσX

/-- A positive degree after the reduction is a positive degree before it. -/
theorem uDeg_pos_of_redTw {a b : A} (hg : Good A a b) (f : A[X]) (hf : f.Monic) {aK bK : K}
    (ha : (a : K) = aK) (hb : (b : K) = bK) {fK : K[X]}
    {fk : (ResidueField A)[X]} (hK : f.map A.subtype = fK) (hk : f.map (residue A) = fk)
    (φ : (twist aK bK fK).Point)
    (hφt : 0 < uDeg (residue A a) (residue A b) fk (redTw A hg f hf ha hb hK hk φ)) :
    0 < uDeg aK bK fK φ :=
  lt_of_lt_of_le hφt (uDeg_redTw_le A hg f hf ha hb hK hk φ)

/-- **RM, the degrees of the reductions multiply.** -/
theorem uDeg_redTw_compRight {a₂ b₂ a₃ b₃ : A} (hg₂ : Good A a₂ b₂) (hg₃ : Good A a₃ b₃)
    (f₁ : A[X]) (hf₁ : f₁.Monic) {a₂K b₂K a₃K b₃K : K} (ha₂ : (a₂ : K) = a₂K)
    (hb₂ : (b₂ : K) = b₂K) (ha₃ : (a₃ : K) = a₃K) (hb₃ : (b₃ : K) = b₃K) {f₁K : K[X]}
    {f₁k : (ResidueField A)[X]} (hK : f₁.map A.subtype = f₁K) (hk : f₁.map (residue A) = f₁k)
    (φ : (twist a₂K b₂K f₁K).Point) (hφK : 0 < uDeg a₂K b₂K f₁K φ)
    (hφt : 0 < uDeg (residue A a₂) (residue A b₂) f₁k
      (redTw A hg₂ f₁ hf₁ ha₂ hb₂ hK hk φ))
    (ψ : (twist a₃K b₃K (X ^ 3 + C a₂K * X + C b₂K)).Point) :
    uDeg (residue A a₃) (residue A b₃) f₁k
        (redTw A hg₃ f₁ hf₁ ha₃ hb₃ hK hk
          (compRight (two_ne_zero_coe A hg₃) (disc_ne_zero_sp A hg₃ ha₃ hb₃)
            (map_subtype_ne_zero A hf₁ hK) hφK ψ)) =
      uDeg (residue A a₃) (residue A b₃) (X ^ 3 + C (residue A a₂) * X + C (residue A b₂))
          (redTw A hg₃ (cubicA A a₂ b₂) (monic_cubicA A a₂ b₂) ha₃ hb₃
            (cubicA_map_subtype_sp A ha₂ hb₂) (cubicA_map_residue A a₂ b₂) ψ) *
        uDeg (residue A a₂) (residue A b₂) f₁k (redTw A hg₂ f₁ hf₁ ha₂ hb₂ hK hk φ) := by
  rw [redTw_compRight A hg₂ hg₃ f₁ hf₁ ha₂ hb₂ ha₃ hb₃ hK hk φ hφK hφt ψ, uDeg_compRight]

end

end Aperanton.ReductionOfComposition
