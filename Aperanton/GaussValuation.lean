/-
  Aperanton/GaussValuation.lean

  THE GAUSS VALUATION RING OF `K(x)` OVER A VALUATION RING OF `K`, ITS UNITS, ITS RESIDUE FIELD `k(x)`, AND THE TWIST OF
  A CURVE OF GOOD REDUCTION OVER IT.

  Page: DOCS/III-THE-LANGLANDS-KERNEL-THE-HECKE-ALGEBRA-AT-A-PRIME-THE-SATAKE-TRANSFORM-IN-RANK-ONE-AND-THE-CENTRE-DUALITY.md,
  section 17.5 item RP4, written out as GV1 to GV4 in section 18.5, staked at d159dafc08 before this file existed.
  Seat iii-6f, 2026-11-16.

  It is the second file of the node L5 of the page's 17.4.  A map to the curve `y² = x³ + a x + b` from `y² = f(x)` is a
  point of the twist over `K(x)` (the model of `TwistDegree`), so the reduction of maps is the reduction of points
  (`ReductionOfPoints`) over the valuation ring this file builds.

  WHAT THIS FILE PROVES.  `K` a field, `A` a valuation subring with residue field `k`.
    GV1  `gaussSubring A : ValuationSubring (RatFunc K)`: the fractions `g / h`, `g, h` polynomials over `A`, the
         reduction of `h` not zero.
    GV2  `isUnit_polyG`: a polynomial over `A` with nonzero reduction is a unit of it; `not_isUnit_polyG`: a polynomial
         with zero reduction is not.
    GV3  `resG : gaussSubring A →+* RatFunc k`, `g / h ↦ g̃ / h̃`; `resG_surjective`; `resG_eq_zero_iff`: its kernel is
         the maximal ideal.
    GV4  `good_twist`: for `a, b` in `A` with `2` and `4a³ + 27b²` units and `f` monic over `A`, the pair
         `(a f², b f³)` satisfies `Good` over `gaussSubring A`; `curveK_eq_twist`: the curve is `TwistDegree`'s twist.

  HOW.  No valuation function is written.  Every nonzero polynomial over `K` is a constant times a polynomial over `A`
  with a coefficient `1` (`exists_primitive`: the coefficient of greatest valuation is divided out), and a product of
  two polynomials with nonzero reductions has a nonzero reduction (`k[X]` is a domain).

  ADDED (the page's 19.4, staked at a48632f4e9).  RA4 `curveAlong_resG_twist`: along `resG` the twist over `K(x)` goes to
  the twist over `k(x)`, so the reduction of a twist point is a twist point.  `DeuringOnto`: L5 as a proposition, a
  definition, not proved.

  WHAT IT DOES NOT PROVE.  Nothing about maps between curves beyond GV4: the node L5 and every other node of the wall
  are not in this file.  Textbook mathematics (the Gauss valuation; Bourbaki, Commutative Algebra VI §10), W = 0: the
  claim is the build.
-/
module

public import Mathlib
public import Aperanton.ReductionOfPoints
public import Aperanton.TwistDegree

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false

@[expose] public section

namespace Aperanton.GaussValuation

open IsLocalRing Polynomial Aperanton.ReductionOfPoints

noncomputable section

variable {K : Type*} [Field K] (A : ValuationSubring K)

/-! ### A. Polynomials over `A`, read in `K(x)` and reduced -/

/-- A polynomial over `A`, read in `K(x)`. -/
def iota : A[X] →+* RatFunc K := (algebraMap K[X] (RatFunc K)).comp (mapRingHom A.subtype)

/-- The reduction of a polynomial over `A`. -/
def rho : A[X] →+* (ResidueField A)[X] := mapRingHom (residue A)

theorem iota_apply (p : A[X]) : iota A p = algebraMap K[X] (RatFunc K) (p.map A.subtype) := rfl

theorem rho_apply (p : A[X]) : rho A p = p.map (residue A) := rfl

theorem iota_injective : Function.Injective (iota A) := by
  intro p q h
  have h1 : p.map A.subtype = q.map A.subtype := RatFunc.algebraMap_injective K h
  exact Polynomial.map_injective _ (fun x y hxy => Subtype.ext hxy) h1

theorem iota_ne_zero {h : A[X]} (hh : rho A h ≠ 0) : iota A h ≠ 0 :=
  (map_ne_zero_iff _ (iota_injective A)).mpr fun e => hh (by rw [e, map_zero])

theorem iota_C_mk_mul (x : K) (m : x ∈ A) (p : A[X]) :
    iota A (C (⟨x, m⟩ : A) * p) = RatFunc.C x * iota A p := by
  rw [iota_apply, Polynomial.map_mul, Polynomial.map_C, map_mul, RatFunc.algebraMap_C, iota_apply]
  rfl

/-- Every nonzero polynomial over `K` is a constant times a polynomial over `A` with a coefficient `1`. -/
theorem exists_primitive (P : K[X]) (hP : P ≠ 0) :
    ∃ (c : K) (P' : A[X]), c ≠ 0 ∧ rho A P' ≠ 0 ∧ P = C c * P'.map A.subtype := by
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image P.support (fun i => A.valuation (P.coeff i))
    (nonempty_support_iff.mpr hP)
  have hc : P.coeff j ≠ 0 := mem_support_iff.mp hj
  have hlift : C (P.coeff j)⁻¹ * P ∈ lifts A.subtype := by
    rw [lifts_iff_coeff_lifts]
    intro n
    rw [coeff_C_mul]
    have hmem : (P.coeff j)⁻¹ * P.coeff n ∈ A := by
      by_cases hn : n ∈ P.support
      · rw [← A.valuation_le_one_iff, map_mul, map_inv₀]
        have h0 : A.valuation (P.coeff j) ≠ 0 := (Valuation.ne_zero_iff _).mpr hc
        exact (inv_mul_le_one₀ (zero_lt_iff.mpr h0)).mpr (hmax n hn)
      · rw [notMem_support_iff.mp hn, mul_zero]
        exact zero_mem A
    exact ⟨⟨_, hmem⟩, rfl⟩
  obtain ⟨P', hP'⟩ := (mem_lifts _).mp hlift
  refine ⟨P.coeff j, P', hc, ?_, ?_⟩
  · intro h0
    have h1 : (rho A P').coeff j = 0 := by rw [h0, coeff_zero]
    have h2 : A.subtype (P'.coeff j) = 1 := by
      have h3 := congrArg (fun q => q.coeff j) hP'
      simp only [coeff_map, coeff_C_mul] at h3
      rw [inv_mul_cancel₀ hc] at h3
      exact h3
    have h4 : P'.coeff j = 1 := Subtype.ext h2
    rw [rho_apply, coeff_map, h4, map_one] at h1
    exact one_ne_zero h1
  · rw [hP', ← mul_assoc, ← C_mul, mul_inv_cancel₀ hc, C_1, one_mul]

/-! ### B. GV1: the Gauss ring is a valuation subring of `K(x)` -/

/-- A fraction `g / h` with `g, h` over `A` and the reduction of `h` not zero. -/
abbrev IsGauss (r : RatFunc K) : Prop := ∃ g h : A[X], rho A h ≠ 0 ∧ r * iota A h = iota A g

theorem isGauss_zero : IsGauss A 0 :=
  ⟨0, 1, by rw [map_one]; exact one_ne_zero, by rw [map_zero, zero_mul]⟩

/-- **GV1.** The Gauss valuation ring of `K(x)`. -/
def gaussSubring : ValuationSubring (RatFunc K) where
  carrier := {r | IsGauss A r}
  mul_mem' := by
    rintro x y ⟨g₁, h₁, n₁, e₁⟩ ⟨g₂, h₂, n₂, e₂⟩
    change IsGauss A (x * y)
    refine ⟨g₁ * g₂, h₁ * h₂, ?_, ?_⟩
    · rw [map_mul]
      exact mul_ne_zero n₁ n₂
    · simp only [map_mul]
      rw [← e₁, ← e₂]
      ring
  one_mem' := by
    change IsGauss A 1
    exact ⟨1, 1, by rw [map_one]; exact one_ne_zero, by rw [map_one, mul_one]⟩
  add_mem' := by
    rintro x y ⟨g₁, h₁, n₁, e₁⟩ ⟨g₂, h₂, n₂, e₂⟩
    change IsGauss A (x + y)
    refine ⟨g₁ * h₂ + h₁ * g₂, h₁ * h₂, ?_, ?_⟩
    · rw [map_mul]
      exact mul_ne_zero n₁ n₂
    · simp only [map_mul, map_add]
      rw [← e₁, ← e₂]
      ring
  zero_mem' := isGauss_zero A
  neg_mem' := by
    rintro x ⟨g, h, n, e⟩
    change IsGauss A (-x)
    exact ⟨-g, h, n, by rw [map_neg, ← e, neg_mul]⟩
  mem_or_inv_mem' := by
    intro r
    by_cases hr : r = 0
    · left
      rw [hr]
      exact isGauss_zero A
    · obtain ⟨c, P', hc, nP, eP⟩ := exists_primitive A r.num (RatFunc.num_ne_zero hr)
      obtain ⟨d, Q', hd, nQ, eQ⟩ := exists_primitive A r.denom r.denom_ne_zero
      have hr' := RatFunc.num_div_denom r
      rw [eP, eQ, map_mul, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_C] at hr'
      change RatFunc.C c * iota A P' / (RatFunc.C d * iota A Q') = r at hr'
      have hiP : iota A P' ≠ 0 := iota_ne_zero A nP
      have hiQ : iota A Q' ≠ 0 := iota_ne_zero A nQ
      rcases A.mem_or_inv_mem (c / d) with m | m
      · left
        change IsGauss A r
        refine ⟨C (⟨c / d, m⟩ : A) * P', Q', nQ, ?_⟩
        rw [← hr', iota_C_mk_mul, map_div₀, div_mul_eq_mul_div, mul_div_mul_right _ _ hiQ]
        ring
      · right
        change IsGauss A r⁻¹
        refine ⟨C (⟨(c / d)⁻¹, m⟩ : A) * Q', P', nP, ?_⟩
        rw [← hr', inv_div, iota_C_mk_mul, map_inv₀, map_div₀, div_mul_eq_mul_div,
          mul_div_mul_right _ _ hiP, inv_div]
        ring

theorem mem_gaussSubring {r : RatFunc K} : r ∈ gaussSubring A ↔ IsGauss A r := Iff.rfl

/-! ### C. GV2: the polynomials over `A` in the Gauss ring, and its units among them -/

/-- A polynomial over `A`, as an element of the Gauss ring. -/
def polyG : A[X] →+* gaussSubring A where
  toFun p := ⟨iota A p, (mem_gaussSubring A).mpr
    ⟨p, 1, by rw [map_one]; exact one_ne_zero, by rw [map_one, mul_one]⟩⟩
  map_one' := Subtype.ext (map_one (iota A))
  map_mul' p q := Subtype.ext (map_mul (iota A) p q)
  map_zero' := Subtype.ext (map_zero (iota A))
  map_add' p q := Subtype.ext (map_add (iota A) p q)

theorem coe_polyG (p : A[X]) : ((polyG A p : gaussSubring A) : RatFunc K) = iota A p := rfl

/-- **GV2.** A polynomial over `A` with nonzero reduction is a unit of the Gauss ring. -/
theorem isUnit_polyG (h : A[X]) (hh : rho A h ≠ 0) : IsUnit (polyG A h) := by
  have h0 : iota A h ≠ 0 := iota_ne_zero A hh
  have hinv : (iota A h)⁻¹ ∈ gaussSubring A :=
    (mem_gaussSubring A).mpr ⟨1, h, hh, by rw [map_one, inv_mul_cancel₀ h0]⟩
  exact IsUnit.of_mul_eq_one ⟨_, hinv⟩ (Subtype.ext (mul_inv_cancel₀ h0))

/-- **GV2.** A polynomial over `A` with zero reduction is not a unit of the Gauss ring. -/
theorem not_isUnit_polyG (g : A[X]) (hg : rho A g = 0) : ¬IsUnit (polyG A g) := by
  intro hU
  obtain ⟨v, hv⟩ := hU.exists_right_inv
  obtain ⟨g', h', n', e'⟩ := (mem_gaussSubring A).mp v.2
  have hv' : iota A g * (v : RatFunc K) = 1 := congrArg Subtype.val hv
  have e2 : iota A h' = iota A (g * g') := by
    rw [map_mul, ← e', ← mul_assoc, hv', one_mul]
  have e3 : h' = g * g' := iota_injective A e2
  exact n' (by rw [e3, map_mul, hg, zero_mul])

/-! ### D. GV3: the residue map onto `k(x)` -/

/-- `g̃ / h̃` in `k(x)`. -/
def fracRes (g h : A[X]) : RatFunc (ResidueField A) :=
  algebraMap (ResidueField A)[X] (RatFunc (ResidueField A)) (rho A g)
    / algebraMap (ResidueField A)[X] (RatFunc (ResidueField A)) (rho A h)

theorem algRes_ne_zero {h : A[X]} (n : rho A h ≠ 0) :
    algebraMap (ResidueField A)[X] (RatFunc (ResidueField A)) (rho A h) ≠ 0 :=
  (map_ne_zero_iff _ (RatFunc.algebraMap_injective _)).mpr n

/-- The value `g̃ / h̃` does not depend on the fraction that represents the element. -/
theorem fracRes_wd {g₁ h₁ g₂ h₂ : A[X]} {r : RatFunc K} (n₁ : rho A h₁ ≠ 0) (n₂ : rho A h₂ ≠ 0)
    (e₁ : r * iota A h₁ = iota A g₁) (e₂ : r * iota A h₂ = iota A g₂) :
    fracRes A g₁ h₁ = fracRes A g₂ h₂ := by
  have h : g₁ * h₂ = g₂ * h₁ := by
    apply iota_injective A
    simp only [map_mul]
    rw [← e₁, ← e₂]
    ring
  have h' := congrArg (rho A) h
  rw [map_mul, map_mul] at h'
  unfold fracRes
  have h2 := congrArg (algebraMap (ResidueField A)[X] (RatFunc (ResidueField A))) h'
  rw [map_mul, map_mul] at h2
  rw [div_eq_div_iff (algRes_ne_zero A n₁) (algRes_ne_zero A n₂)]
  exact h2

/-- The residue of an element of the Gauss ring, by a chosen fraction. -/
def resFun (x : gaussSubring A) : RatFunc (ResidueField A) :=
  fracRes A (Classical.choose ((mem_gaussSubring A).mp x.2))
    (Classical.choose (Classical.choose_spec ((mem_gaussSubring A).mp x.2)))

theorem resFun_eq (x : gaussSubring A) {g h : A[X]} (n : rho A h ≠ 0)
    (e : (x : RatFunc K) * iota A h = iota A g) : resFun A x = fracRes A g h :=
  fracRes_wd A (Classical.choose_spec (Classical.choose_spec ((mem_gaussSubring A).mp x.2))).1 n
    (Classical.choose_spec (Classical.choose_spec ((mem_gaussSubring A).mp x.2))).2 e

/-- **GV3.** The residue map of the Gauss ring: `g / h ↦ g̃ / h̃`. -/
def resG : gaussSubring A →+* RatFunc (ResidueField A) where
  toFun := resFun A
  map_one' := by
    rw [resFun_eq A 1 (g := 1) (h := 1) (by rw [map_one]; exact one_ne_zero)
      (by rw [map_one, mul_one, OneMemClass.coe_one])]
    unfold fracRes
    rw [map_one, map_one, div_one]
  map_mul' x y := by
    obtain ⟨g₁, h₁, n₁, e₁⟩ := (mem_gaussSubring A).mp x.2
    obtain ⟨g₂, h₂, n₂, e₂⟩ := (mem_gaussSubring A).mp y.2
    rw [resFun_eq A x n₁ e₁, resFun_eq A y n₂ e₂,
      resFun_eq A (x * y) (g := g₁ * g₂) (h := h₁ * h₂) (by rw [map_mul]; exact mul_ne_zero n₁ n₂)
        (by rw [map_mul, map_mul, ← e₁, ← e₂, MulMemClass.coe_mul]; ring)]
    unfold fracRes
    rw [map_mul, map_mul, map_mul, map_mul, mul_div_mul_comm]
  map_zero' := by
    rw [resFun_eq A 0 (g := 0) (h := 1) (by rw [map_one]; exact one_ne_zero)
      (by rw [map_zero, ZeroMemClass.coe_zero, zero_mul])]
    unfold fracRes
    rw [map_zero, map_zero, zero_div]
  map_add' x y := by
    obtain ⟨g₁, h₁, n₁, e₁⟩ := (mem_gaussSubring A).mp x.2
    obtain ⟨g₂, h₂, n₂, e₂⟩ := (mem_gaussSubring A).mp y.2
    rw [resFun_eq A x n₁ e₁, resFun_eq A y n₂ e₂,
      resFun_eq A (x + y) (g := g₁ * h₂ + h₁ * g₂) (h := h₁ * h₂)
        (by rw [map_mul]; exact mul_ne_zero n₁ n₂)
        (by rw [map_add, map_mul, map_mul, map_mul, ← e₁, ← e₂, AddMemClass.coe_add]; ring)]
    unfold fracRes
    rw [map_add, map_mul, map_mul, map_mul, map_add, map_mul, map_mul, map_mul,
      div_add_div _ _ (algRes_ne_zero A n₁) (algRes_ne_zero A n₂)]

theorem resG_apply (x : gaussSubring A) {g h : A[X]} (n : rho A h ≠ 0)
    (e : (x : RatFunc K) * iota A h = iota A g) : resG A x = fracRes A g h :=
  resFun_eq A x n e

theorem resG_polyG (p : A[X]) :
    resG A (polyG A p) = algebraMap (ResidueField A)[X] (RatFunc (ResidueField A)) (rho A p) := by
  rw [resG_apply A (polyG A p) (g := p) (h := 1) (by rw [map_one]; exact one_ne_zero)
    (by rw [map_one, mul_one, coe_polyG])]
  unfold fracRes
  rw [map_one, map_one, div_one]

/-- **GV3.** The residue map is onto `k(x)`. -/
theorem resG_surjective : Function.Surjective (resG A) := by
  intro q
  obtain ⟨g, hg⟩ := Polynomial.map_surjective (residue A) IsLocalRing.residue_surjective q.num
  obtain ⟨h, hh⟩ := Polynomial.map_surjective (residue A) IsLocalRing.residue_surjective q.denom
  have nh : rho A h ≠ 0 := by
    rw [rho_apply, hh]
    exact q.denom_ne_zero
  have h0 : iota A h ≠ 0 := iota_ne_zero A nh
  refine ⟨⟨iota A g / iota A h, (mem_gaussSubring A).mpr ⟨g, h, nh, div_mul_cancel₀ _ h0⟩⟩, ?_⟩
  rw [resG_apply A _ nh (div_mul_cancel₀ _ h0)]
  unfold fracRes
  rw [rho_apply, rho_apply, hg, hh, RatFunc.num_div_denom]

/-- **GV3.** The kernel of the residue map is the maximal ideal. -/
theorem resG_eq_zero_iff (x : gaussSubring A) : resG A x = 0 ↔ x ∈ maximalIdeal (gaussSubring A) := by
  rw [mem_maximalIdeal]
  change _ ↔ ¬IsUnit x
  constructor
  · intro h0 hU
    exact (hU.map (resG A)).ne_zero h0
  · intro hU
    by_contra h0
    apply hU
    obtain ⟨g, h, n, e⟩ := (mem_gaussSubring A).mp x.2
    have hg : rho A g ≠ 0 := by
      intro hg0
      apply h0
      rw [resG_apply A x n e]
      unfold fracRes
      rw [hg0, map_zero, zero_div]
    have hx0 : (x : RatFunc K) ≠ 0 := fun hx => iota_ne_zero A hg (by rw [← e, hx, zero_mul])
    have hinv : (x : RatFunc K)⁻¹ ∈ gaussSubring A :=
      (mem_gaussSubring A).mpr ⟨h, g, hg, by rw [← e, ← mul_assoc, inv_mul_cancel₀ hx0, one_mul]⟩
    exact IsUnit.of_mul_eq_one ⟨_, hinv⟩ (Subtype.ext (mul_inv_cancel₀ hx0))

/-! ### E. GV4: the twist of a curve of good reduction, over the Gauss ring -/

variable {A}

/-- **GV4.** The twist by a monic polynomial of a curve of good reduction satisfies `Good` over the Gauss ring. -/
theorem good_twist {a b : A} (hg : Good A a b) (f : A[X]) (hf : f.Monic) :
    Good (gaussSubring A) (polyG A (C a * f ^ 2)) (polyG A (C b * f ^ 3)) where
  h2 := by
    have h := hg.h2.map ((polyG A).comp C)
    rwa [map_ofNat] at h
  hΔ := by
    have hf' : IsUnit (polyG A f) := isUnit_polyG A f (by rw [rho_apply]; exact (hf.map _).ne_zero)
    have hd : IsUnit ((polyG A).comp C (4 * a ^ 3 + 27 * b ^ 2)) := hg.hΔ.map _
    have e : (4 * polyG A (C a * f ^ 2) ^ 3 + 27 * polyG A (C b * f ^ 3) ^ 2 : gaussSubring A)
        = (polyG A).comp C (4 * a ^ 3 + 27 * b ^ 2) * polyG A f ^ 6 := by
      simp only [RingHom.comp_apply, map_add, map_mul, map_pow, map_ofNat]
      ring
    rw [e]
    exact hd.mul (hf'.pow 6)

/-- **GV4.** The curve over `K(x)` is the twist of `TwistDegree`. -/
theorem curveK_eq_twist (a b : A) (f : A[X]) :
    curveK (gaussSubring A) (polyG A (C a * f ^ 2)) (polyG A (C b * f ^ 3))
      = TwistDegree.twist (a : K) (b : K) (f.map A.subtype) := by
  have ea : ((polyG A (C a * f ^ 2) : gaussSubring A) : RatFunc K)
      = algebraMap K[X] (RatFunc K) (C (a : K)) * algebraMap K[X] (RatFunc K) (f.map A.subtype) ^ 2 := by
    rw [coe_polyG, iota_apply, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, map_mul, map_pow,
      ValuationSubring.subtype_apply]
  have eb : ((polyG A (C b * f ^ 3) : gaussSubring A) : RatFunc K)
      = algebraMap K[X] (RatFunc K) (C (b : K)) * algebraMap K[X] (RatFunc K) (f.map A.subtype) ^ 3 := by
    rw [coe_polyG, iota_apply, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, map_mul, map_pow,
      ValuationSubring.subtype_apply]
  unfold TwistDegree.twist
  rw [← ea, ← eb]
  rfl


/-! ### F. RA4 and L5: the reduction of a twist point is a twist point over `k(x)` -/

/-- The residue map of the Gauss ring sends non-units to zero. -/
instance instIsLocalHomResG : IsLocalHom (resG A) :=
  ⟨fun x hx => by
    by_contra hU
    exact hx.ne_zero ((resG_eq_zero_iff A x).mpr ((mem_maximalIdeal x).mpr hU))⟩

/-- **RA4.** Along the residue map of the Gauss ring, the twist over `K(x)` goes to the twist over `k(x)`: the
curve of `TwistDegree` with the reduced coefficients and the reduced polynomial. -/
theorem curveAlong_resG_twist (a b : A) (f : A[X]) :
    curveAlong (resG A) (polyG A (C a * f ^ 2)) (polyG A (C b * f ^ 3))
      = TwistDegree.twist (residue A a) (residue A b) (f.map (residue A)) := by
  have ea : resG A (polyG A (C a * f ^ 2))
      = algebraMap (ResidueField A)[X] (RatFunc (ResidueField A)) (C (residue A a))
        * algebraMap (ResidueField A)[X] (RatFunc (ResidueField A)) (f.map (residue A)) ^ 2 := by
    rw [resG_polyG, rho_apply, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, map_mul, map_pow]
  have eb : resG A (polyG A (C b * f ^ 3))
      = algebraMap (ResidueField A)[X] (RatFunc (ResidueField A)) (C (residue A b))
        * algebraMap (ResidueField A)[X] (RatFunc (ResidueField A)) (f.map (residue A)) ^ 3 := by
    rw [resG_polyG, rho_apply, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, map_mul, map_pow]
  unfold TwistDegree.twist
  rw [← ea, ← eb]
  rfl

/-- **L5 as a proposition (a definition; not proved).** The reduction of the points of the twist over `K(x)` is
onto the points of the twist over `k(x)`.  It is meant for a valuation ring whose residue field is `𝔽_p`, where the
points over `k(x)` are the maps over `𝔽_p`; its hypotheses (the multiplication by `ω` on both curves) are not written. -/
def DeuringOnto {a b : A} (hg : Good A a b) (f : A[X]) (hf : f.Monic) : Prop :=
  Function.Surjective (red (resG A) (good_twist hg f hf))

end

end Aperanton.GaussValuation

#print axioms Aperanton.GaussValuation.exists_primitive
#print axioms Aperanton.GaussValuation.gaussSubring
#print axioms Aperanton.GaussValuation.isUnit_polyG
#print axioms Aperanton.GaussValuation.not_isUnit_polyG
#print axioms Aperanton.GaussValuation.resG
#print axioms Aperanton.GaussValuation.resG_polyG
#print axioms Aperanton.GaussValuation.resG_surjective
#print axioms Aperanton.GaussValuation.resG_eq_zero_iff
#print axioms Aperanton.GaussValuation.good_twist
#print axioms Aperanton.GaussValuation.curveK_eq_twist
#print axioms Aperanton.GaussValuation.instIsLocalHomResG
#print axioms Aperanton.GaussValuation.curveAlong_resG_twist
