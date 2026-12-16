/-
  Aperanton/ReductionOfPoints.lean

  REDUCTION OF THE POINTS OF `y² = x³ + a x + b` MODULO A VALUATION RING IS A GROUP HOMOMORPHISM, AND ITS KERNEL HAS
  NO TORSION AT A UNIT.

  Page: DOCS/III-THE-LANGLANDS-KERNEL-THE-HECKE-ALGEBRA-AT-A-PRIME-THE-SATAKE-TRANSFORM-IN-RANK-ONE-AND-THE-CENTRE-DUALITY.md,
  section 17.5, items RP1 to RP3, staked at ce7edf8f48 before this file existed.  Seat iii-6f, 2026-11-16.

  It is the first file of the node L5 of the page's 17.4 (the reduction of `Hom` is onto: Deuring's reduction theorem in
  the form the count of curves needs).  L5's proof divides a map by each prime: away from the residue characteristic it
  uses RP2 and RP3 at their full strength.

  WHAT THIS FILE PROVES.  `K` a field, `A` a valuation subring, `a b : A`, `2` and `4a³ + 27b²` units of `A`.
    RP1  `red`: the reduction of the points of `y² = x³ + a x + b` over `K` to the points of the same equation over the
         residue field (a point with abscissa outside `A` goes to zero).
    RP2  `red_add`: `red (P + Q) = red P + red Q`.
    RP3  `nsmul_ne_zero_of_red_eq_zero`: for `P ≠ 0` with `red P = 0` and `n` a unit of `A`, `n • P ≠ 0`.

  HOW.  For two points with integral coordinates the slope `L` of Mathlib's addition satisfies
  `L (x₁ - x₂) = y₁ - y₂` and `L (y₁ + y₂) = x₁² + x₁x₂ + x₂² + a` (`slope_spec`); one of the two right factors is a
  unit unless the reductions are opposite, and then `L` is not integral.  For two points of the kernel Mathlib's
  add-and-subtract map (M. Stoll, 2026) gives, in the coordinate `ξ = 1/x`, `ξ₊ + ξ₋ = F₁/F₀` and `ξ₊ ξ₋ = F₂/F₀` with
  `F₀` a unit: the kernel is closed under addition, and `ξ (k P) ≡ k² ξ (P)` modulo `ξ (P)` times the maximal ideal.

  THE ROUTE OF RP3 IS NOT THE ONE THE PAGE STAKED.  17.5 named an identity in `z = x/y`, `w = 1/y`; this file proves the
  same statement by the ladder in `ξ` above (`rung`), which needs no second coordinate.

  GENERALISED IN PLACE (the page's 19.4, item RA, staked at a48632f4e9).  Every statement is along a ring homomorphism
  `ρ : A → F` to a field with `IsLocalHom ρ` (non-units go to zero); the residue map is the case `ρ = residue A`, and
  the residue map of the Gauss ring onto `k(x)` and the evaluation at a point are two more.

  WHAT IT DOES NOT PROVE.  Nothing about maps between curves: the Gauss valuation on `K(x)` (RP4), the node L5 itself,
  and every other node of the wall are not in this file.  Textbook mathematics, W = 0: the claim is the build.
-/
module

public import Mathlib

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false

@[expose] public section

namespace Aperanton.ReductionOfPoints

open IsLocalRing

noncomputable section

/-! ### A. The curve `y² = x³ + a x + b` over a field: the slope of the addition -/

section Short

variable {F : Type*} [Field F] (a b : F)

/-- The curve `y² = x³ + a x + b`. -/
def short : WeierstrassCurve.Affine F := ⟨0, 0, 0, a, b⟩

theorem equation_short (x y : F) : (short a b).Equation x y ↔ y ^ 2 = x ^ 3 + a * x + b := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp [short]

theorem negY_short (x y : F) : (short a b).negY x y = -y := by
  simp [short, WeierstrassCurve.Affine.negY]

theorem addX_short (x₁ x₂ l : F) : (short a b).addX x₁ x₂ l = l ^ 2 - x₁ - x₂ := by
  simp [short, WeierstrassCurve.Affine.addX]

theorem addY_short (x₁ x₂ y₁ l : F) :
    (short a b).addY x₁ x₂ y₁ l = -(l * (l ^ 2 - x₁ - x₂ - x₁) + y₁) := by
  simp [short, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY,
    WeierstrassCurve.Affine.addX]

theorem short_Δ : (short a b).Δ = -16 * (4 * a ^ 3 + 27 * b ^ 2) := by
  simp only [short, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  ring

theorem short_b₂ : (short a b).b₂ = 0 := by
  simp [short, WeierstrassCurve.b₂]

theorem short_b₄ : (short a b).b₄ = 2 * a := by
  simp [short, WeierstrassCurve.b₄]

theorem short_b₆ : (short a b).b₆ = 4 * b := by
  simp [short, WeierstrassCurve.b₆]

theorem short_b₈ : (short a b).b₈ = -a ^ 2 := by
  simp [short, WeierstrassCurve.b₈]

/-- A root of the cubic is simple when the discriminant is not zero. -/
theorem deriv_ne_zero_of_root {c : F} (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (hc : c ^ 3 + a * c + b = 0) :
    3 * c ^ 2 + a ≠ 0 := by
  intro h
  apply hΔ
  linear_combination (27 * b - 18 * a * c) * hc + (4 * a ^ 2 + 6 * a * c ^ 2 - 9 * b * c) * h

variable [DecidableEq F]

/-- The two equations of the slope of the sum of two points that are not opposite. -/
theorem slope_spec {x₁ y₁ x₂ y₂ : F} (h₁ : (short a b).Equation x₁ y₁) (h₂ : (short a b).Equation x₂ y₂)
    (hne : ¬(x₁ = x₂ ∧ y₁ = (short a b).negY x₂ y₂)) :
    (short a b).slope x₁ x₂ y₁ y₂ * (x₁ - x₂) = y₁ - y₂ ∧
      (short a b).slope x₁ x₂ y₁ y₂ * (y₁ + y₂) = x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + a := by
  have e1 := (equation_short a b x₁ y₁).mp h₁
  have e2 := (equation_short a b x₂ y₂).mp h₂
  by_cases hx : x₁ = x₂
  · subst hx
    have hy : y₁ ≠ (short a b).negY x₁ y₂ := fun h => hne ⟨rfl, h⟩
    have hy' : y₁ ≠ -y₂ := by rwa [negY_short] at hy
    have hyy : y₁ = y₂ := by
      have hprod : (y₁ - y₂) * (y₁ + y₂) = 0 := by linear_combination e1 - e2
      rcases mul_eq_zero.mp hprod with h | h
      · exact sub_eq_zero.mp h
      · exact absurd (eq_neg_of_add_eq_zero_left h) hy'
    subst hyy
    have h2y : y₁ + y₁ ≠ 0 := fun h => hy' (eq_neg_of_add_eq_zero_left h)
    have hs : (short a b).slope x₁ x₁ y₁ y₁ = (3 * x₁ ^ 2 + a) / (y₁ + y₁) := by
      rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy, negY_short]
      simp [short]
    rw [hs]
    refine ⟨by simp, ?_⟩
    rw [div_mul_cancel₀ _ h2y]
    ring
  · have hx' : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
    rw [WeierstrassCurve.Affine.slope_of_X_ne hx]
    refine ⟨div_mul_cancel₀ _ hx', ?_⟩
    rw [div_mul_eq_mul_div, div_eq_iff hx']
    linear_combination e1 - e2

end Short

/-! ### B. The valuation ring, the two curves and the reduction of points -/

variable {K : Type*} [Field K] (A : ValuationSubring K) (a b : A)

/-- An element of `K` whose square is in `A` is in `A`. -/
theorem mem_of_sq_mem {y : K} (h : y ^ 2 ∈ A) : y ∈ A := by
  rw [← A.valuation_le_one_iff] at h ⊢
  rw [map_pow] at h
  by_contra hy
  exact absurd h (not_le.mpr (one_lt_pow₀ (not_le.mp hy) two_ne_zero))

/-- The curve over `K`. -/
abbrev curveK : WeierstrassCurve.Affine K := short (a : K) (b : K)

/-- Good reduction, with `2` a unit. -/
structure Good : Prop where
  h2 : IsUnit (2 : A)
  hΔ : IsUnit (4 * a ^ 3 + 27 * b ^ 2 : A)

variable {A a b}

variable {F : Type*} [Field F] (ρ : A →+* F)

/-- The curve over the field `F`, along the homomorphism `ρ`. -/
abbrev curveAlong (a b : A) : WeierstrassCurve.Affine F := short (ρ a) (ρ b)

/-- The curve over the residue field: the case `ρ = residue A`. -/
abbrev curveRes (A : ValuationSubring K) (a b : A) : WeierstrassCurve.Affine (ResidueField A) :=
  curveAlong (residue A) a b

theorem Good.disc_ne_zero (hg : Good A a b) : 4 * ρ a ^ 3 + 27 * ρ b ^ 2 ≠ 0 := by
  have h := (hg.hΔ.map (ρ)).ne_zero
  simpa only [map_add, map_mul, map_pow, map_ofNat] using h

theorem Good.two_ne_zero (hg : Good A a b) (ρ : A →+* F) : (2 : F) ≠ 0 := by
  have h := (hg.h2.map (ρ)).ne_zero
  simpa only [map_ofNat] using h

theorem Good.Δ_ne_zero (hg : Good A a b) : (curveAlong ρ a b).Δ ≠ 0 := by
  rw [short_Δ]
  have h16 : (-16 : F) = -(2 ^ 4) := by norm_num
  rw [h16]
  exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 4 (hg.two_ne_zero ρ))) (hg.disc_ne_zero ρ)

/-- An equation between elements of `A` read in `K`. -/
theorem coe_eq_iff {u w : A} : (u : K) = (w : K) ↔ u = w := Subtype.coe_inj

/-- A point with integral abscissa has an integral ordinate. -/
theorem y_mem_of_x_mem {x y : K} (h : (curveK A a b).Equation x y) (hx : x ∈ A) : y ∈ A := by
  apply mem_of_sq_mem A
  rw [(equation_short _ _ x y).mp h]
  exact add_mem (add_mem (pow_mem hx 3) (mul_mem a.2 hx)) b.2

/-- The reduction of an integral point lies on the reduced curve. -/
theorem equation_res {x y : A} (h : (curveK A a b).Equation (x : K) (y : K)) :
    (curveAlong ρ a b).Equation (ρ x) (ρ y) := by
  rw [equation_short]
  have h' : y ^ 2 = x ^ 3 + a * x + b := by
    apply Subtype.coe_injective
    push_cast
    exact (equation_short _ _ _ _).mp h
  have h'' := congrArg (ρ) h'
  simpa only [map_add, map_mul, map_pow] using h''

theorem nonsingular_res (hg : Good A a b) {x y : A} (h : (curveK A a b).Equation (x : K) (y : K)) :
    (curveAlong ρ a b).Nonsingular (ρ x) (ρ y) :=
  (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero (hg.Δ_ne_zero ρ)).mp (equation_res ρ h)

open Classical in
/-- **RP1.** The reduction of points: a point with abscissa outside `A` goes to zero. -/
def red (hg : Good A a b) : (curveK A a b).Point → (curveAlong ρ a b).Point
  | .zero => 0
  | .some x y h =>
    if hx : x ∈ A then
      .some (ρ ⟨x, hx⟩) (ρ ⟨y, y_mem_of_x_mem h.1 hx⟩)
        (nonsingular_res ρ hg (x := ⟨x, hx⟩) (y := ⟨y, y_mem_of_x_mem h.1 hx⟩) h.1)
    else 0

theorem red_zero (hg : Good A a b) : red ρ hg 0 = 0 := rfl

theorem red_some_of_notMem (hg : Good A a b) {x y : K} (h : (curveK A a b).Nonsingular x y) (hx : x ∉ A) :
    red ρ hg (.some x y h) = 0 := by
  simp only [red, dite_eq_right hx]

theorem red_some_eq (hg : Good A a b) {x y : K} (h : (curveK A a b).Nonsingular x y) (x' y' : A)
    (hx : x = x') (hy : y = y') (h' : (curveAlong ρ a b).Nonsingular (ρ x') (ρ y')) :
    red ρ hg (.some x y h) = .some (ρ x') (ρ y') h' := by
  subst hx hy
  simp only [red, dite_eq_left x'.2]

theorem red_some_ne_zero (hg : Good A a b) {x y : K} (h : (curveK A a b).Nonsingular x y) (hx : x ∈ A) :
    red ρ hg (.some x y h) ≠ 0 := by
  rw [red_some_eq ρ hg h ⟨x, hx⟩ ⟨y, y_mem_of_x_mem h.1 hx⟩ rfl rfl (nonsingular_res ρ hg h.1)]
  exact WeierstrassCurve.Affine.Point.some_ne_zero _

theorem red_neg (hg : Good A a b) (P : (curveK A a b).Point) : red ρ hg (-P) = -red ρ hg P := by
  cases P with
  | zero => rfl
  | some x y h =>
    rw [WeierstrassCurve.Affine.Point.neg_some]
    by_cases hx : x ∈ A
    · have hy := y_mem_of_x_mem h.1 hx
      have hyn : (curveK A a b).negY x y = ((-⟨y, hy⟩ : A) : K) := by
        rw [negY_short]; rfl
      rw [red_some_eq ρ hg _ ⟨x, hx⟩ (-⟨y, hy⟩) rfl hyn
          (by
            have := nonsingular_res ρ hg (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) h.1
            have hn := (WeierstrassCurve.Affine.nonsingular_neg (W' := curveAlong ρ a b) _ _).mpr this
            rwa [negY_short, ← map_neg] at hn),
        red_some_eq ρ hg h ⟨x, hx⟩ ⟨y, hy⟩ rfl rfl (nonsingular_res ρ hg h.1),
        WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.Point.some.injEq]
      exact ⟨rfl, by rw [negY_short, map_neg]⟩
    · rw [red_some_of_notMem ρ hg _ hx, red_some_of_notMem ρ hg h hx]
      rfl

/-- A point is zero or has coordinates. -/
theorem point_cases (P : (curveK A a b).Point) : P = 0 ∨ ∃ x y h, P = .some x y h := by
  cases P with
  | zero => exact Or.inl rfl
  | some x y h => exact Or.inr ⟨x, y, h, rfl⟩

/-- A ring homomorphism to a field that sends non-units to zero: where it is not zero, the element is a unit. -/
theorem isUnit_of_residue_ne_zero {ρ : A →+* F} [IsLocalHom ρ] {u : A} (h : ρ u ≠ 0) : IsUnit u :=
  IsUnit.of_map ρ u (IsUnit.mk0 _ h)

/-- The inverse of an element outside `A` is in `A`, and `ρ` sends it to zero. -/
theorem exists_inv_coe [IsLocalHom ρ] {x : K} (hx : x ∉ A) : ∃ ξ : A, (ξ : K) = x⁻¹ ∧ ρ ξ = 0 := by
  have hinv : x⁻¹ ∈ A := (A.mem_or_inv_mem x).resolve_left hx
  refine ⟨⟨x⁻¹, hinv⟩, rfl, ?_⟩
  by_contra h0
  have hU : IsUnit (⟨x⁻¹, hinv⟩ : A) := isUnit_of_residue_ne_zero h0
  have h1 : A.valuation x⁻¹ = 1 := (A.valuation_eq_one_iff ⟨x⁻¹, hinv⟩).mp hU
  rw [map_inv₀, inv_eq_one] at h1
  exact hx ((A.valuation_le_one_iff x).mp (le_of_eq h1))

theorem ne_zero_of_notMem {x : K} (hx : x ∉ A) : x ≠ 0 := fun h => hx (h ▸ zero_mem A)

/-! ### C. The three quadrics of the add-and-subtract map in the coordinate `ξ = 1/x` -/

section Quadrics

variable {R S : Type*} [CommRing R] [CommRing S]

/-- `F₀`: the first quadric of the add-and-subtract map at `(1 : ξ₁ + ξ₂ : ξ₁ξ₂)`. -/
def kF0 (a b ξ₁ ξ₂ : R) : R :=
  1 - 2 * a * (ξ₁ * ξ₂) - 4 * b * (ξ₁ + ξ₂) * (ξ₁ * ξ₂) + a ^ 2 * (ξ₁ * ξ₂) ^ 2

/-- `F₁`: the second quadric. -/
def kF1 (a b ξ₁ ξ₂ : R) : R :=
  2 * (ξ₁ + ξ₂) + 2 * a * (ξ₁ + ξ₂) * (ξ₁ * ξ₂) + 4 * b * (ξ₁ * ξ₂) ^ 2

/-- `F₂`: the third quadric. -/
def kF2 (ξ₁ ξ₂ : R) : R := (ξ₁ - ξ₂) ^ 2

theorem map_kF0 (f : R →+* S) (a b ξ₁ ξ₂ : R) : f (kF0 a b ξ₁ ξ₂) = kF0 (f a) (f b) (f ξ₁) (f ξ₂) := by
  simp only [kF0, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat]

theorem map_kF1 (f : R →+* S) (a b ξ₁ ξ₂ : R) : f (kF1 a b ξ₁ ξ₂) = kF1 (f a) (f b) (f ξ₁) (f ξ₂) := by
  simp only [kF1, map_add, map_mul, map_pow, map_ofNat]

theorem map_kF2 (f : R →+* S) (ξ₁ ξ₂ : R) : f (kF2 ξ₁ ξ₂) = kF2 (f ξ₁) (f ξ₂) := by
  simp [kF2]

theorem kF0_zero (a b : R) : kF0 a b 0 0 = 1 := by simp [kF0]

theorem kF1_zero (a b : R) : kF1 a b 0 0 = 0 := by simp [kF1]

theorem kF2_zero : kF2 (0 : R) 0 = 0 := by simp [kF2]

end Quadrics

/-! ### D. Two points with integral coordinates -/

section Add

open WeierstrassCurve.Affine

variable [DecidableEq K] [DecidableEq F] [IsLocalHom ρ]

omit [DecidableEq K] [DecidableEq F] in
/-- `L u = w` with `u` a unit of `A` and `w ∈ A`: then `L ∈ A`. -/
theorem mem_of_mul_unit {L : K} {u w : A} (hu : IsUnit u) (h : L * (u : K) = (w : K)) : L ∈ A := by
  rw [← A.valuation_le_one_iff]
  have hv := congrArg A.valuation h
  rw [map_mul, (A.valuation_eq_one_iff u).mp hu, mul_one] at hv
  rw [hv]
  exact A.valuation_le_one w

omit [DecidableEq K] [DecidableEq F] [IsLocalHom ρ] in
/-- The reduction of a point with integral coordinates, by its coordinates. -/
theorem red_some_coords (hg : Good A a b) {x y : K} (h : (curveK A a b).Nonsingular x y) (x' y' : A)
    (hx : x = x') (hy : y = y') :
    ∃ h', red ρ hg (Point.some x y h) = Point.some (ρ x') (ρ y') h' := by
  subst hx hy
  exact ⟨nonsingular_res ρ hg h.1, red_some_eq ρ hg h x' y' rfl rfl _⟩

/-- **RP2 for two points with integral coordinates.** -/
theorem red_add_of_mem (hg : Good A a b) {x₁ y₁ x₂ y₂ : A}
    (h₁ : (curveK A a b).Nonsingular (x₁ : K) (y₁ : K)) (h₂ : (curveK A a b).Nonsingular (x₂ : K) (y₂ : K)) :
    red ρ hg (Point.some (x₁ : K) (y₁ : K) h₁ + Point.some (x₂ : K) (y₂ : K) h₂)
      = red ρ hg (Point.some (x₁ : K) (y₁ : K) h₁) + red ρ hg (Point.some (x₂ : K) (y₂ : K) h₂) := by
  have n₁ := nonsingular_res ρ hg h₁.1
  have n₂ := nonsingular_res ρ hg h₂.1
  rw [red_some_eq ρ hg h₁ x₁ y₁ rfl rfl n₁, red_some_eq ρ hg h₂ x₂ y₂ rfl rfl n₂]
  by_cases hD : ρ x₁ = ρ x₂ ∧ ρ y₁ + ρ y₂ = 0
  · -- the reductions are opposite: both sides are zero
    have hR : Point.some (ρ x₁) (ρ y₁) n₁ + Point.some (ρ x₂) (ρ y₂) n₂ = 0 :=
      Point.add_of_Y_eq hD.1 (by rw [negY_short]; exact eq_neg_of_add_eq_zero_left hD.2)
    rw [hR]
    by_cases hO : (x₁ : K) = x₂ ∧ (y₁ : K) = (curveK A a b).negY x₂ y₂
    · rw [Point.add_of_Y_eq hO.1 hO.2]
      rfl
    · rw [Point.add_some hO]
      apply red_some_of_notMem
      intro hX
      obtain ⟨s1, s2⟩ := slope_spec (a : K) (b : K) h₁.1 h₂.1 hO
      have hLmem : (curveK A a b).slope x₁ x₂ y₁ y₂ ∈ A := by
        apply mem_of_sq_mem A
        have e : (curveK A a b).slope (x₁ : K) x₂ y₁ y₂ ^ 2
            = (curveK A a b).addX x₁ x₂ ((curveK A a b).slope x₁ x₂ y₁ y₂) + x₁ + x₂ := by
          rw [addX_short]; ring
        rw [e]
        exact add_mem (add_mem hX x₁.2) x₂.2
      obtain ⟨L, hL⟩ : ∃ L : A, (L : K) = (curveK A a b).slope x₁ x₂ y₁ y₂ := ⟨⟨_, hLmem⟩, rfl⟩
      rw [← hL] at s1 s2
      have s1A : L * (x₁ - x₂) = y₁ - y₂ := Subtype.ext (by push_cast; exact s1)
      have s2A : L * (y₁ + y₂) = x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + a := Subtype.ext (by push_cast; exact s2)
      have r1 := congrArg (ρ) s1A
      have r2 := congrArg (ρ) s2A
      simp only [map_mul, map_sub, map_add, map_pow] at r1 r2
      rw [hD.1, sub_self, mul_zero] at r1
      rw [hD.2, mul_zero, hD.1] at r2
      have hy0 : ρ y₁ = 0 := by
        have h2 : (2 : F) * ρ y₁ = 0 := by linear_combination hD.2 - r1
        exact (mul_eq_zero.mp h2).resolve_left (hg.two_ne_zero ρ)
      have e₁ := (equation_short _ _ _ _).mp (equation_res ρ h₁.1)
      rw [hy0] at e₁
      have hroot : ρ x₁ ^ 3 + ρ a * ρ x₁ + ρ b = 0 := by
        linear_combination -e₁
      have hder : 3 * ρ x₁ ^ 2 + ρ a = 0 := by
        rw [hD.1]; linear_combination -r2
      exact deriv_ne_zero_of_root _ _ (hg.disc_ne_zero ρ) hroot hder
  · -- the reductions are not opposite: the slope is integral and reduces to the slope
    have hOres : ¬(ρ x₁ = ρ x₂
        ∧ ρ y₁ = (curveAlong ρ a b).negY (ρ x₂) (ρ y₂)) := by
      rintro ⟨h1, h2⟩
      rw [negY_short] at h2
      exact hD ⟨h1, by rw [h2, neg_add_cancel]⟩
    have hO : ¬((x₁ : K) = x₂ ∧ (y₁ : K) = (curveK A a b).negY x₂ y₂) := by
      rintro ⟨h1, h2⟩
      rw [negY_short] at h2
      have hx : x₁ = x₂ := Subtype.ext h1
      have hy : y₁ = -y₂ := Subtype.ext (by push_cast; exact h2)
      exact hD ⟨by rw [hx], by rw [hy, map_neg, neg_add_cancel]⟩
    rw [Point.add_some hO, Point.add_some hOres]
    obtain ⟨s1, s2⟩ := slope_spec (a : K) (b : K) h₁.1 h₂.1 hO
    obtain ⟨t1, t2⟩ := slope_spec (ρ a) (ρ b) n₁.1 n₂.1 hOres
    have hLmem : (curveK A a b).slope x₁ x₂ y₁ y₂ ∈ A := by
      by_cases hx : ρ x₁ = ρ x₂
      · have hy : ρ (y₁ + y₂) ≠ 0 := by
          rw [map_add]; exact fun h => hD ⟨hx, h⟩
        exact mem_of_mul_unit (isUnit_of_residue_ne_zero hy) (w := x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + a)
          (by push_cast; exact s2)
      · have hxx : ρ (x₁ - x₂) ≠ 0 := by
          rw [map_sub]; exact sub_ne_zero.mpr hx
        exact mem_of_mul_unit (isUnit_of_residue_ne_zero hxx) (w := y₁ - y₂) (by push_cast; exact s1)
    obtain ⟨L, hL⟩ : ∃ L : A, (L : K) = (curveK A a b).slope x₁ x₂ y₁ y₂ := ⟨⟨_, hLmem⟩, rfl⟩
    rw [← hL] at s1 s2
    have s1A : L * (x₁ - x₂) = y₁ - y₂ := Subtype.ext (by push_cast; exact s1)
    have s2A : L * (y₁ + y₂) = x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + a := Subtype.ext (by push_cast; exact s2)
    have r1 := congrArg (ρ) s1A
    have r2 := congrArg (ρ) s2A
    simp only [map_mul, map_sub, map_add, map_pow] at r1 r2
    have hLL : ρ L
        = (curveAlong ρ a b).slope (ρ x₁) (ρ x₂) (ρ y₁) (ρ y₂) := by
      by_cases hx : ρ x₁ = ρ x₂
      · have hy : ρ y₁ + ρ y₂ ≠ 0 := fun h => hD ⟨hx, h⟩
        apply mul_right_cancel₀ hy
        rw [r2, t2]
      · apply mul_right_cancel₀ (sub_ne_zero.mpr hx)
        rw [r1, t1]
    obtain ⟨h', e⟩ := red_some_coords ρ hg (nonsingular_add h₁ h₂ hO) (L ^ 2 - x₁ - x₂)
      (-(L * (L ^ 2 - x₁ - x₂ - x₁) + y₁))
      (by rw [addX_short, ← hL]; norm_cast) (by rw [addY_short, ← hL]; norm_cast)
    rw [e, Point.some.injEq, addX_short, addY_short, ← hLL]
    constructor
    · simp only [map_sub, map_pow]
    · simp only [map_neg, map_add, map_mul, map_sub, map_pow]

/-- **RP2 for two points with integral abscissas.** -/
theorem red_add_of_mem' (hg : Good A a b) {x₁ y₁ x₂ y₂ : K} (h₁ : (curveK A a b).Nonsingular x₁ y₁)
    (h₂ : (curveK A a b).Nonsingular x₂ y₂) (m₁ : x₁ ∈ A) (m₂ : x₂ ∈ A) :
    red ρ hg (Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂)
      = red ρ hg (Point.some x₁ y₁ h₁) + red ρ hg (Point.some x₂ y₂ h₂) :=
  red_add_of_mem ρ hg (x₁ := ⟨x₁, m₁⟩) (y₁ := ⟨y₁, y_mem_of_x_mem h₁.1 m₁⟩) (x₂ := ⟨x₂, m₂⟩)
    (y₂ := ⟨y₂, y_mem_of_x_mem h₂.1 m₂⟩) h₁ h₂

/-! ### E. The coordinate `ξ = 1/x` and Mathlib's add-and-subtract map -/

/-- The coordinate `ξ = 1/x` of a point; `0` at the point at infinity. -/
def xi : (curveK A a b).Point → K
  | .zero => 0
  | .some x _ _ => x⁻¹

omit [DecidableEq K] [DecidableEq F] in
theorem xi_zero : xi (0 : (curveK A a b).Point) = 0 := rfl

omit [DecidableEq K] [DecidableEq F] in
theorem xi_some {x y : K} (h : (curveK A a b).Nonsingular x y) : xi (Point.some x y h) = x⁻¹ := rfl

omit [DecidableEq F] in
/-- Mathlib's theorem for two points with nonzero abscissas, in the coordinate `ξ`: the three entries of
`sym2x (P + Q) (P - Q)` are proportional to `F₀`, `F₁`, `F₂`. -/
theorem sym2x_add_sub_xi {x₁ y₁ x₂ y₂ : K} (h₁ : (curveK A a b).Nonsingular x₁ y₁)
    (h₂ : (curveK A a b).Nonsingular x₂ y₂) (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) :
    ∃ t : K, t ≠ 0 ∧
      t * (Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂).sym2x (Point.some x₁ y₁ h₁ - Point.some x₂ y₂ h₂) 0
        = kF0 (a : K) b x₁⁻¹ x₂⁻¹ ∧
      t * (Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂).sym2x (Point.some x₁ y₁ h₁ - Point.some x₂ y₂ h₂) 1
        = kF1 (a : K) b x₁⁻¹ x₂⁻¹ ∧
      t * (Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂).sym2x (Point.some x₁ y₁ h₁ - Point.some x₂ y₂ h₂) 2
        = kF2 x₁⁻¹ x₂⁻¹ := by
  obtain ⟨t, ht, e⟩ := Point.sym2x_add_sub_eq_addSubMap_sym2x (Point.some x₁ y₁ h₁) (Point.some x₂ y₂ h₂)
  rw [Point.addSubMap_sym2x_some_some] at e
  have e0 : t * (Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂).sym2x
        (Point.some x₁ y₁ h₁ - Point.some x₂ y₂ h₂) 0
      = (x₁ * x₂) ^ 2 - (curveK A a b).b₄ * (x₁ * x₂) - (curveK A a b).b₆ * (x₁ + x₂)
        - (curveK A a b).b₈ := congrFun e 0
  have e1 : t * (Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂).sym2x
        (Point.some x₁ y₁ h₁ - Point.some x₂ y₂ h₂) 1
      = 2 * (x₁ + x₂) * (x₁ * x₂) + (curveK A a b).b₂ * (x₁ * x₂) + (curveK A a b).b₄ * (x₁ + x₂)
        + (curveK A a b).b₆ := congrFun e 1
  have e2 : t * (Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂).sym2x
        (Point.some x₁ y₁ h₁ - Point.some x₂ y₂ h₂) 2 = (x₁ - x₂) ^ 2 := congrFun e 2
  rw [short_b₄, short_b₆, short_b₈] at e0
  rw [short_b₂, short_b₄, short_b₆] at e1
  have i₁ : x₁⁻¹ * x₁ = 1 := inv_mul_cancel₀ hx₁
  have i₂ : x₂⁻¹ * x₂ = 1 := inv_mul_cancel₀ hx₂
  refine ⟨(x₁⁻¹ * x₂⁻¹) ^ 2 * t,
    mul_ne_zero (pow_ne_zero 2 (mul_ne_zero (inv_ne_zero hx₁) (inv_ne_zero hx₂))) ht, ?_, ?_, ?_⟩
  · rw [mul_assoc, e0]
    simp only [kF0]
    linear_combination
      ((x₁⁻¹ * x₁ + 1) * (x₂⁻¹ * x₂) ^ 2 - 2 * (a : K) * x₁⁻¹ * x₂⁻¹ * (x₂⁻¹ * x₂)
          - 4 * (b : K) * x₁⁻¹ * x₂⁻¹ ^ 2) * i₁
        + ((x₂⁻¹ * x₂ + 1) - 2 * (a : K) * x₁⁻¹ * x₂⁻¹ - 4 * (b : K) * x₁⁻¹ ^ 2 * x₂⁻¹) * i₂
  · rw [mul_assoc, e1]
    simp only [kF1]
    linear_combination
      (2 * (x₂⁻¹ * (x₁⁻¹ * x₁ + 1) * (x₂⁻¹ * x₂) + x₁⁻¹ * (x₂⁻¹ * x₂) ^ 2)
          + 2 * (a : K) * x₁⁻¹ * x₂⁻¹ ^ 2) * i₁
        + (2 * (x₂⁻¹ + x₁⁻¹ * (x₂⁻¹ * x₂ + 1)) + 2 * (a : K) * x₁⁻¹ ^ 2 * x₂⁻¹) * i₂
  · rw [mul_assoc, e2]
    simp only [kF2]
    linear_combination
      (x₂⁻¹ * (x₂⁻¹ * (x₁⁻¹ * x₁) - x₁⁻¹ * (x₂⁻¹ * x₂) + x₂⁻¹ - x₁⁻¹)) * i₁
        - (x₁⁻¹ * (x₂⁻¹ * (x₁⁻¹ * x₁) - x₁⁻¹ * (x₂⁻¹ * x₂) + x₂⁻¹ - x₁⁻¹)) * i₂

/-! ### F. Two points of the kernel -/

omit [DecidableEq F] in
/-- **RP2 for two points with abscissas outside `A`.** Their sum reduces to zero. -/
theorem red_add_of_notMem (hg : Good A a b) {x₁ y₁ x₂ y₂ : K} (h₁ : (curveK A a b).Nonsingular x₁ y₁)
    (h₂ : (curveK A a b).Nonsingular x₂ y₂) (m₁ : x₁ ∉ A) (m₂ : x₂ ∉ A) :
    red ρ hg (Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂) = 0 := by
  obtain ⟨u₁, hu₁, r₁⟩ := exists_inv_coe ρ m₁
  obtain ⟨u₂, hu₂, r₂⟩ := exists_inv_coe ρ m₂
  obtain ⟨t, -, e0, e1, e2⟩ := sym2x_add_sub_xi h₁ h₂ (ne_zero_of_notMem m₁) (ne_zero_of_notMem m₂)
  have c0 : ((kF0 a b u₁ u₂ : A) : K) = kF0 (a : K) b u₁ u₂ := map_kF0 A.subtype a b u₁ u₂
  have c1 : ((kF1 a b u₁ u₂ : A) : K) = kF1 (a : K) b u₁ u₂ := map_kF1 A.subtype a b u₁ u₂
  have c2 : ((kF2 u₁ u₂ : A) : K) = kF2 (u₁ : K) u₂ := map_kF2 A.subtype u₁ u₂
  have rF0 : ρ (kF0 a b u₁ u₂) = 1 := by rw [map_kF0, r₁, r₂, kF0_zero]
  have rF1 : ρ (kF1 a b u₁ u₂) = 0 := by rw [map_kF1, r₁, r₂, kF1_zero]
  have rF2 : ρ (kF2 u₁ u₂) = 0 := by rw [map_kF2, r₁, r₂, kF2_zero]
  rw [← hu₁, ← hu₂, ← c0] at e0
  rw [← hu₁, ← hu₂, ← c1] at e1
  rw [← hu₁, ← hu₂, ← c2] at e2
  rcases point_cases (Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂) with hR | ⟨x₃, _, _, hR⟩
  · rw [hR]
    rfl
  · rw [hR] at e0 e1 e2 ⊢
    apply red_some_of_notMem
    intro m₃
    rcases point_cases (Point.some x₁ y₁ h₁ - Point.some x₂ y₂ h₂) with hR' | ⟨x₄, _, _, hR'⟩
    · rw [hR', Point.sym2x_some_zero] at e0 e1
      have f0 : t * x₃ = ((kF0 a b u₁ u₂ : A) : K) := e0
      have f1 : t * 1 = ((kF1 a b u₁ u₂ : A) : K) := e1
      have hA : kF0 a b u₁ u₂ = kF1 a b u₁ u₂ * ⟨x₃, m₃⟩ := by
        apply Subtype.ext
        change ((kF0 a b u₁ u₂ : A) : K) = ((kF1 a b u₁ u₂ : A) : K) * x₃
        linear_combination -f0 + x₃ * f1
      have hres := congrArg (ρ) hA
      rw [map_mul, rF0, rF1, zero_mul] at hres
      exact one_ne_zero hres
    · rw [hR', Point.sym2x_some_some] at e0 e1 e2
      have f0 : t * (x₃ * x₄) = ((kF0 a b u₁ u₂ : A) : K) := e0
      have f1 : t * (x₃ + x₄) = ((kF1 a b u₁ u₂ : A) : K) := e1
      have f2 : t * 1 = ((kF2 u₁ u₂ : A) : K) := e2
      have hA : kF0 a b u₁ u₂ = ⟨x₃, m₃⟩ * (kF1 a b u₁ u₂ - kF2 u₁ u₂ * ⟨x₃, m₃⟩) := by
        apply Subtype.ext
        change ((kF0 a b u₁ u₂ : A) : K)
          = x₃ * (((kF1 a b u₁ u₂ : A) : K) - ((kF2 u₁ u₂ : A) : K) * x₃)
        linear_combination -f0 + x₃ * f1 - x₃ ^ 2 * f2
      have hres := congrArg (ρ) hA
      rw [map_mul, map_sub, map_mul, rF0, rF1, rF2, zero_mul, sub_zero, mul_zero] at hres
      exact one_ne_zero hres

omit [DecidableEq K] [DecidableEq F] [IsLocalHom ρ] in
/-- The kernel of reduction: the point at infinity and the points with abscissa outside `A`. -/
theorem red_eq_zero_iff (hg : Good A a b) (P : (curveK A a b).Point) :
    red ρ hg P = 0 ↔ P = 0 ∨ ∃ x y h, P = Point.some x y h ∧ x ∉ A := by
  constructor
  · intro h0
    rcases point_cases P with rfl | ⟨x, y, h, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨x, y, h, rfl, fun hx => red_some_ne_zero ρ hg h hx h0⟩
  · rintro (rfl | ⟨x, y, h, rfl, hx⟩)
    · rfl
    · exact red_some_of_notMem ρ hg h hx

omit [DecidableEq K] [DecidableEq F] [IsLocalHom ρ] in
theorem exists_of_red_ne_zero (hg : Good A a b) {P : (curveK A a b).Point} (h0 : red ρ hg P ≠ 0) :
    ∃ x y h, P = Point.some x y h ∧ x ∈ A := by
  rcases point_cases P with rfl | ⟨x, y, h, rfl⟩
  · exact absurd (red_zero ρ hg) h0
  · exact ⟨x, y, h, rfl, by_contra fun hx => h0 (red_some_of_notMem ρ hg h hx)⟩

omit [DecidableEq F] in
/-- The kernel of reduction is closed under addition. -/
theorem red_add_of_ker (hg : Good A a b) {P Q : (curveK A a b).Point} (hP : red ρ hg P = 0)
    (hQ : red ρ hg Q = 0) : red ρ hg (P + Q) = 0 := by
  rcases (red_eq_zero_iff ρ hg P).mp hP with rfl | ⟨x₁, y₁, h₁, rfl, m₁⟩
  · rw [zero_add]
    exact hQ
  · rcases (red_eq_zero_iff ρ hg Q).mp hQ with rfl | ⟨x₂, y₂, h₂, rfl, m₂⟩
    · rw [add_zero]
      exact hP
    · exact red_add_of_notMem ρ hg h₁ h₂ m₁ m₂

/-! ### G. RP2: the reduction is a homomorphism -/

omit [DecidableEq F] in
/-- A point outside the kernel plus a point of the kernel. -/
theorem red_add_of_ker_right (hg : Good A a b) {P Q : (curveK A a b).Point} (hP : red ρ hg P ≠ 0)
    (hQ : red ρ hg Q = 0) : red ρ hg (P + Q) = red ρ hg P := by
  classical
  have hR : red ρ hg (P + Q) ≠ 0 := by
    intro h0
    apply hP
    have hnQ : red ρ hg (-Q) = 0 := by rw [red_neg, hQ, neg_zero]
    have h1 := red_add_of_ker ρ hg h0 hnQ
    rwa [add_neg_cancel_right] at h1
  obtain ⟨x₁, y₁, h₁, eP, m₁⟩ := exists_of_red_ne_zero ρ hg hP
  obtain ⟨x₃, y₃, h₃, eR, m₃⟩ := exists_of_red_ne_zero ρ hg hR
  have hsum : Point.some x₃ y₃ h₃ + -Point.some x₁ y₁ h₁ = Q := by
    rw [← eR, ← eP]
    abel
  have key : red ρ hg (Point.some x₃ y₃ h₃ + -Point.some x₁ y₁ h₁)
      = red ρ hg (Point.some x₃ y₃ h₃) + red ρ hg (-Point.some x₁ y₁ h₁) := by
    rw [Point.neg_some]
    exact red_add_of_mem' ρ hg h₃ _ m₃ m₁
  rw [hsum, hQ, red_neg, ← eR, ← eP] at key
  exact add_neg_eq_zero.mp key.symm

/-- **RP2.** The reduction of points is additive. -/
theorem red_add (hg : Good A a b) (P Q : (curveK A a b).Point) :
    red ρ hg (P + Q) = red ρ hg P + red ρ hg Q := by
  by_cases hP : red ρ hg P = 0
  · by_cases hQ : red ρ hg Q = 0
    · rw [red_add_of_ker ρ hg hP hQ, hP, hQ, add_zero]
    · rw [add_comm P Q, red_add_of_ker_right ρ hg hQ hP, hP, zero_add]
  · by_cases hQ : red ρ hg Q = 0
    · rw [red_add_of_ker_right ρ hg hP hQ, hQ, add_zero]
    · obtain ⟨x₁, y₁, h₁, rfl, m₁⟩ := exists_of_red_ne_zero ρ hg hP
      obtain ⟨x₂, y₂, h₂, rfl, m₂⟩ := exists_of_red_ne_zero ρ hg hQ
      exact red_add_of_mem' ρ hg h₁ h₂ m₁ m₂

/-- **RP2 as a homomorphism of groups.** -/
def redHom (hg : Good A a b) : (curveK A a b).Point →+ (curveAlong ρ a b).Point where
  toFun := red ρ hg
  map_zero' := rfl
  map_add' := red_add ρ hg

theorem redHom_apply (hg : Good A a b) (P : (curveK A a b).Point) : redHom ρ hg P = red ρ hg P := rfl

theorem red_nsmul (hg : Good A a b) (n : ℕ) (P : (curveK A a b).Point) :
    red ρ hg (n • P) = n • red ρ hg P := map_nsmul (redHom ρ hg) n P

/-! ### H. RP3: the kernel has no torsion at a unit -/

omit [DecidableEq F] in
/-- The sum and the difference of two points in the coordinate `ξ`. -/
theorem xi_add_sub {x₁ y₁ x₂ y₂ : K} (h₁ : (curveK A a b).Nonsingular x₁ y₁)
    (h₂ : (curveK A a b).Nonsingular x₂ y₂) (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0)
    (hF : kF0 (a : K) b x₁⁻¹ x₂⁻¹ ≠ 0) :
    (xi (Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂) + xi (Point.some x₁ y₁ h₁ - Point.some x₂ y₂ h₂))
      * kF0 (a : K) b x₁⁻¹ x₂⁻¹ = kF1 (a : K) b x₁⁻¹ x₂⁻¹ := by
  obtain ⟨t, -, e0, e1, -⟩ := sym2x_add_sub_xi h₁ h₂ hx₁ hx₂
  rcases point_cases (Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂) with hR | ⟨x₃, _, _, hR⟩
  · rcases point_cases (Point.some x₁ y₁ h₁ - Point.some x₂ y₂ h₂) with hR' | ⟨x₄, _, _, hR'⟩
    · rw [hR, hR', Point.sym2x_zero_zero] at e1
      have f1 : t * 0 = kF1 (a : K) b x₁⁻¹ x₂⁻¹ := e1
      rw [hR, hR', xi_zero]
      linear_combination f1
    · rw [hR, hR', Point.sym2x_zero_some] at e0 e1
      have f0 : t * x₄ = kF0 (a : K) b x₁⁻¹ x₂⁻¹ := e0
      have f1 : t * 1 = kF1 (a : K) b x₁⁻¹ x₂⁻¹ := e1
      have hx₄ : x₄ ≠ 0 := fun h0 => hF (by rw [← f0, h0, mul_zero])
      have i₄ : x₄⁻¹ * x₄ = 1 := inv_mul_cancel₀ hx₄
      rw [hR, hR', xi_zero, xi_some]
      linear_combination -x₄⁻¹ * f0 + f1 + t * i₄
  · rcases point_cases (Point.some x₁ y₁ h₁ - Point.some x₂ y₂ h₂) with hR' | ⟨x₄, _, _, hR'⟩
    · rw [hR, hR', Point.sym2x_some_zero] at e0 e1
      have f0 : t * x₃ = kF0 (a : K) b x₁⁻¹ x₂⁻¹ := e0
      have f1 : t * 1 = kF1 (a : K) b x₁⁻¹ x₂⁻¹ := e1
      have hx₃ : x₃ ≠ 0 := fun h0 => hF (by rw [← f0, h0, mul_zero])
      have i₃ : x₃⁻¹ * x₃ = 1 := inv_mul_cancel₀ hx₃
      rw [hR, hR', xi_zero, xi_some]
      linear_combination -x₃⁻¹ * f0 + f1 + t * i₃
    · rw [hR, hR', Point.sym2x_some_some] at e0 e1
      have f0 : t * (x₃ * x₄) = kF0 (a : K) b x₁⁻¹ x₂⁻¹ := e0
      have f1 : t * (x₃ + x₄) = kF1 (a : K) b x₁⁻¹ x₂⁻¹ := e1
      have hx₃ : x₃ ≠ 0 := fun h0 => hF (by rw [← f0, h0, zero_mul, mul_zero])
      have hx₄ : x₄ ≠ 0 := fun h0 => hF (by rw [← f0, h0, mul_zero, mul_zero])
      have i₃ : x₃⁻¹ * x₃ = 1 := inv_mul_cancel₀ hx₃
      have i₄ : x₄⁻¹ * x₄ = 1 := inv_mul_cancel₀ hx₄
      rw [hR, hR', xi_some, xi_some]
      linear_combination -(x₃⁻¹ + x₄⁻¹) * f0 + f1 + t * x₄ * i₃ + t * x₃ * i₄

/-- A rung of the ladder: `ξ(kP) = ξ(P) c` with `c ∈ A` of residue `k²`. -/
abbrev Rung (u : A) (P : (curveK A a b).Point) (k : ℕ) : Prop :=
  ∃ c : A, xi (k • P) = (u : K) * c ∧ ρ c = (k : F) ^ 2

omit [DecidableEq F] in
/-- Two rungs give the next. -/
theorem rung_succ_succ (hg : Good A a b) {P : (curveK A a b).Point} {x y : K}
    {h : (curveK A a b).Nonsingular x y} (eP : P = Point.some x y h) (hx : x ∉ A) {u : A}
    (hu : (u : K) = x⁻¹) (ru : ρ u = 0) {k : ℕ} (hr₀ : Rung ρ u P k) (hr₁ : Rung ρ u P (k + 1)) :
    Rung ρ u P (k + 1 + 1) := by
  classical
  obtain ⟨c₀, e₀, r₀⟩ := hr₀
  obtain ⟨c₁, e₁, r₁⟩ := hr₁
  have hx0 : x ≠ 0 := ne_zero_of_notMem hx
  have hu0 : (u : K) ≠ 0 := by
    rw [hu]
    exact inv_ne_zero hx0
  by_cases hz : (k + 1) • P = 0
  · rw [hz, xi_zero] at e₁
    have hc₁ : c₁ = 0 := ZeroMemClass.coe_eq_zero.mp ((mul_eq_zero.mp e₁.symm).resolve_left hu0)
    rw [hc₁, map_zero] at r₁
    have hk : ((k + 1 : ℕ) : F) = 0 := (pow_eq_zero_iff two_ne_zero).mp r₁.symm
    refine ⟨1, ?_, ?_⟩
    · rw [succ_nsmul, hz, zero_add, eP, xi_some, OneMemClass.coe_one, mul_one, hu]
    · rw [map_one, Nat.cast_add_one, hk, zero_add, one_pow]
  · have hredP : red ρ hg P = 0 := by
      rw [eP]
      exact red_some_of_notMem ρ hg h hx
    have hred₁ : red ρ hg ((k + 1) • P) = 0 := by rw [red_nsmul, hredP, nsmul_zero]
    obtain ⟨x₁, y₁, h₁, e₁', m₁⟩ := ((red_eq_zero_iff ρ hg _).mp hred₁).resolve_left hz
    rw [e₁', xi_some] at e₁
    have hw : ((u * c₁ : A) : K) = x₁⁻¹ := by
      rw [MulMemClass.coe_mul]
      exact e₁.symm
    have c0 : ((kF0 a b (u * c₁) u : A) : K) = kF0 (a : K) b (u * c₁ : A) u :=
      map_kF0 A.subtype a b (u * c₁) u
    have c1 : ((kF1 a b (u * c₁) u : A) : K) = kF1 (a : K) b (u * c₁ : A) u :=
      map_kF1 A.subtype a b (u * c₁) u
    have rF0 : ρ (kF0 a b (u * c₁) u) = 1 := by
      rw [map_kF0, map_mul, ru, zero_mul, kF0_zero]
    have hF0 : IsUnit (kF0 a b (u * c₁) u) := isUnit_of_residue_ne_zero (by rw [rF0]; exact one_ne_zero)
    have hF : kF0 (a : K) b x₁⁻¹ x⁻¹ ≠ 0 := by
      rw [← hw, ← hu, ← c0]
      exact fun h0 => hF0.ne_zero (ZeroMemClass.coe_eq_zero.mp h0)
    have rel := xi_add_sub h₁ h (ne_zero_of_notMem m₁) hx0 hF
    rw [← e₁', ← eP, ← succ_nsmul,
      show (k + 1) • P - P = k • P by rw [succ_nsmul, add_sub_cancel_right],
      ← hw, ← hu, ← c0, ← c1, e₀] at rel
    obtain ⟨v, hv⟩ := hF0.exists_right_inv
    have hvK : ((kF0 a b (u * c₁) u : A) : K) * (v : K) = 1 := by
      rw [← MulMemClass.coe_mul, hv, OneMemClass.coe_one]
    have rv : ρ v = 1 := by
      have h1 := congrArg (ρ) hv
      rwa [map_mul, rF0, one_mul, map_one] at h1
    obtain ⟨G, hG, rG⟩ : ∃ G : A, kF1 a b (u * c₁) u = u * G ∧ ρ G = 2 * (ρ c₁ + 1) :=
      ⟨2 * (c₁ + 1) + 2 * a * (c₁ + 1) * c₁ * u ^ 2 + 4 * b * c₁ ^ 2 * u ^ 3,
        by simp only [kF1]; ring,
        by simp only [map_add, map_mul, map_pow, map_one, map_ofNat, ru]; ring⟩
    have hGK : ((kF1 a b (u * c₁) u : A) : K) = (u : K) * (G : K) := by
      rw [hG, MulMemClass.coe_mul]
    refine ⟨G * v - c₀, ?_, ?_⟩
    · rw [AddSubgroupClass.coe_sub, MulMemClass.coe_mul]
      linear_combination (v : K) * rel + (v : K) * hGK
        - (xi ((k + 1 + 1) • P) + (u : K) * (c₀ : K)) * hvK
    · rw [map_sub, map_mul, rG, rv, mul_one, r₁, r₀]
      push_cast
      ring

omit [DecidableEq F] in
/-- **The ladder.** For a point `P` of the kernel with `ξ(P) = u`: `ξ(kP) = u c_k`, `c_k ≡ k²`. -/
theorem rung (hg : Good A a b) {P : (curveK A a b).Point} {x y : K}
    {h : (curveK A a b).Nonsingular x y} (eP : P = Point.some x y h) (hx : x ∉ A) {u : A}
    (hu : (u : K) = x⁻¹) (ru : ρ u = 0) (k : ℕ) : Rung ρ u P k ∧ Rung ρ u P (k + 1) := by
  induction k with
  | zero =>
    refine ⟨⟨0, ?_, ?_⟩, ⟨1, ?_, ?_⟩⟩
    · rw [zero_nsmul, xi_zero, ZeroMemClass.coe_zero, mul_zero]
    · rw [map_zero, Nat.cast_zero, zero_pow two_ne_zero]
    · rw [zero_add, one_nsmul, eP, xi_some, OneMemClass.coe_one, mul_one, hu]
    · rw [map_one, zero_add, Nat.cast_one, one_pow]
  | succ k ih => exact ⟨ih.2, rung_succ_succ ρ hg eP hx hu ru ih.1 ih.2⟩

omit [DecidableEq F] in
/-- **RP3.** The kernel of reduction has no `n`-torsion for `n` a unit of `A`. -/
theorem nsmul_ne_zero_of_red_eq_zero (hg : Good A a b) {n : ℕ} (hn : IsUnit (n : A))
    {P : (curveK A a b).Point} (hP : red ρ hg P = 0) (hP0 : P ≠ 0) : n • P ≠ 0 := by
  obtain ⟨x, y, h, eP, hx⟩ := ((red_eq_zero_iff ρ hg P).mp hP).resolve_left hP0
  obtain ⟨u, hu, ru⟩ := exists_inv_coe ρ hx
  obtain ⟨c, e, r⟩ := (rung ρ hg eP hx hu ru n).1
  intro hz
  rw [hz, xi_zero] at e
  have hu0 : (u : K) ≠ 0 := by
    rw [hu]
    exact inv_ne_zero (ne_zero_of_notMem hx)
  have hc : c = 0 := ZeroMemClass.coe_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_left hu0)
  rw [hc, map_zero] at r
  have hn0 : (n : F) = 0 := (pow_eq_zero_iff two_ne_zero).mp r.symm
  have hres : ρ (n : A) = 0 := by
    rw [map_natCast]
    exact hn0
  exact (hn.map ρ).ne_zero hres

omit [DecidableEq F] in
/-- **RP3 for an integer.** -/
theorem zsmul_ne_zero_of_red_eq_zero (hg : Good A a b) {n : ℤ} (hn : IsUnit (n : A))
    {P : (curveK A a b).Point} (hP : red ρ hg P = 0) (hP0 : P ≠ 0) : n • P ≠ 0 := by
  rcases Int.natAbs_eq n with h | h
  · have hn' : IsUnit ((n.natAbs : ℕ) : A) := by
      rw [h] at hn
      simpa using hn
    rw [h, natCast_zsmul]
    exact nsmul_ne_zero_of_red_eq_zero ρ hg hn' hP hP0
  · have hn' : IsUnit ((n.natAbs : ℕ) : A) := by
      rw [h] at hn
      simpa using hn
    rw [h, neg_zsmul, natCast_zsmul, neg_ne_zero]
    exact nsmul_ne_zero_of_red_eq_zero ρ hg hn' hP hP0

omit [DecidableEq F] in
/-- **RP3 as the page states it.** A point of the kernel killed by a unit is zero. -/
theorem eq_zero_of_zsmul_eq_zero (hg : Good A a b) {n : ℤ} (hn : IsUnit (n : A))
    {P : (curveK A a b).Point} (hP : red ρ hg P = 0) (hz : n • P = 0) : P = 0 :=
  by_contra fun hP0 => zsmul_ne_zero_of_red_eq_zero ρ hg hn hP hP0 hz

end Add

end

end Aperanton.ReductionOfPoints

#print axioms Aperanton.ReductionOfPoints.slope_spec
#print axioms Aperanton.ReductionOfPoints.red
#print axioms Aperanton.ReductionOfPoints.red_add_of_mem
#print axioms Aperanton.ReductionOfPoints.sym2x_add_sub_xi
#print axioms Aperanton.ReductionOfPoints.red_add_of_notMem
#print axioms Aperanton.ReductionOfPoints.red_add
#print axioms Aperanton.ReductionOfPoints.redHom
#print axioms Aperanton.ReductionOfPoints.xi_add_sub
#print axioms Aperanton.ReductionOfPoints.rung
#print axioms Aperanton.ReductionOfPoints.nsmul_ne_zero_of_red_eq_zero
#print axioms Aperanton.ReductionOfPoints.zsmul_ne_zero_of_red_eq_zero
#print axioms Aperanton.ReductionOfPoints.eq_zero_of_zsmul_eq_zero
