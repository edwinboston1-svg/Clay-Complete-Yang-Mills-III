/-
  Aperanton/NeronTateBilinearRegulator.lean — ΟΚΤΑΣΤΥΛΟΝ (`oktastylon`), Lane 3 Module 2:
    Concrete Logarithmic Naive Height on `ℚ` and `WeierstrassCurve ℤ` Rational Points,
    Northcott's Finiteness Theorem, Unconditional Silverman Bezout Height-Doubling Bound
    on Short Integral Weierstrass Curves (with Cuspidal Singular Counterexample Control),
    Exact Néron–Tate Parallelogram Law, Symmetric `ℤ`-Bilinear Pairing, Northcott Torsion
    Kernel Characterization, and Elliptic Regulator Gram Determinant (`GL_r(ℤ)` Invariance,
    Sublattice Index-Square Scaling, Cauchy–Schwarz Rank-2 Positivity, & `ℤ`-Dependence Kernel).

  Zero `sorry`, zero custom `axiom`, zero `native_decide`.
-/
module

public import Mathlib
public import Aperanton.BSDHeegnerKolyvaginCanonicalHeight
public import Aperanton.ReductionOfPoints

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
set_option autoImplicit false

@[expose] public section

namespace Aperanton.NeronTateBilinearRegulator

open Filter Topology Finset
open Aperanton.BSDHeegnerKolyvaginCanonicalHeight
open Aperanton.ReductionOfPoints

/-! ## Section 1. Concrete Multiplicative & Logarithmic Naive Heights and Northcott Finiteness -/

/-- Multiplicative naive height `H(x) = max(|num(x)|, den(x))` on `ℚ`. -/
def ratMultHeight (x : ℚ) : ℕ :=
  max x.num.natAbs x.den

theorem one_le_ratMultHeight (x : ℚ) : 1 ≤ ratMultHeight x :=
  le_trans x.pos (le_max_right x.num.natAbs x.den)

theorem ratMultHeight_pos (x : ℚ) : 0 < ratMultHeight x :=
  one_le_ratMultHeight x

@[simp]
theorem ratMultHeight_zero : ratMultHeight 0 = 1 := by
  simp [ratMultHeight]

@[simp]
theorem ratMultHeight_neg (x : ℚ) : ratMultHeight (-x) = ratMultHeight x := by
  simp [ratMultHeight]

theorem ratMultHeight_intCast (n : ℤ) : ratMultHeight (n : ℚ) = max n.natAbs 1 := by
  simp [ratMultHeight]

/-- **Exact Cancellation Law for `ratMultHeight`:**
    For any integers `u, v` with `v ≠ 0`, `H(u / v) * gcd(u, v) = max(|u|, |v|)`. -/
theorem ratMultHeight_div_int_mul_gcd (u v : ℤ) (hv : v ≠ 0) :
    ratMultHeight ((u : ℚ) / (v : ℚ)) * Int.gcd u v = max u.natAbs v.natAbs := by
  set x : ℚ := (u : ℚ) / (v : ℚ)
  have hv_q : (v : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hv
  have hden_q : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
  have hfrac : (u : ℚ) / (v : ℚ) = (x.num : ℚ) / (x.den : ℚ) := (Rat.num_div_den x).symm
  have hcross_q : (u : ℚ) * (x.den : ℚ) = (x.num : ℚ) * (v : ℚ) :=
    (div_eq_div_iff hv_q hden_q).mp hfrac
  have hcross : u * (x.den : ℤ) = x.num * v := by exact_mod_cast hcross_q
  have habs : u.natAbs * x.den = x.num.natAbs * v.natAbs := by
    have h1 := congrArg Int.natAbs hcross
    rwa [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast] at h1
  have hdvd_prod : x.den ∣ x.num.natAbs * v.natAbs := ⟨u.natAbs, by linarith⟩
  have hdvd : x.den ∣ v.natAbs := x.reduced.symm.dvd_of_dvd_mul_left hdvd_prod
  obtain ⟨k, hk⟩ := hdvd
  have hu : u.natAbs = x.num.natAbs * k := by
    apply Nat.eq_of_mul_eq_mul_right x.pos
    calc u.natAbs * x.den
        = x.num.natAbs * v.natAbs := habs
      _ = x.num.natAbs * (x.den * k) := by rw [hk]
      _ = (x.num.natAbs * k) * x.den := by ring
  have hgcd : Int.gcd u v = k := by
    change Nat.gcd u.natAbs v.natAbs = k
    rw [hu, hk, Nat.gcd_mul_right, x.reduced.gcd_eq_one, one_mul]
  rw [hgcd, ratMultHeight, hu, hk]
  rcases le_total x.num.natAbs x.den with hle | hle
  · rw [max_eq_right hle, max_eq_right (Nat.mul_le_mul_right k hle)]
  · rw [max_eq_left hle, max_eq_left (Nat.mul_le_mul_right k hle)]

/-- Upper bound on `ratMultHeight (u / v)` by `max(|u|, |v|)` when `v ≠ 0`. -/
theorem ratMultHeight_div_int_le (u v : ℤ) (hv : v ≠ 0) :
    ratMultHeight ((u : ℚ) / (v : ℚ)) ≤ max u.natAbs v.natAbs := by
  have hgcd_pos : 0 < Int.gcd u v := Int.gcd_pos_iff.mpr (Or.inr hv)
  have heq := ratMultHeight_div_int_mul_gcd u v hv
  nlinarith

/-- Logarithmic naive height `h(x) = log H(x)` on `ℚ`. -/
noncomputable def ratLogHeight (x : ℚ) : ℝ :=
  Real.log (ratMultHeight x : ℝ)

theorem ratLogHeight_nonneg (x : ℚ) : 0 ≤ ratLogHeight x := by
  apply Real.log_nonneg
  exact_mod_cast one_le_ratMultHeight x

@[simp]
theorem ratLogHeight_zero : ratLogHeight 0 = 0 := by
  simp [ratLogHeight]

@[simp]
theorem ratLogHeight_neg (x : ℚ) : ratLogHeight (-x) = ratLogHeight x := by
  simp [ratLogHeight]

/-- Logarithmic naive height on rational points of `E : WeierstrassCurve ℤ` (`0` at `.zero`,
    `ratLogHeight x` at `.some x y h`). -/
noncomputable def weierstrassNaiveHeight (E : WeierstrassCurve ℤ) :
    (E.baseChange ℚ).toAffine.Point → ℝ
  | .zero => 0
  | .some x _ _ => ratLogHeight x

@[simp]
theorem weierstrassNaiveHeight_zero (E : WeierstrassCurve ℤ) :
    weierstrassNaiveHeight E 0 = 0 := rfl

@[simp]
theorem weierstrassNaiveHeight_some (E : WeierstrassCurve ℤ) {x y : ℚ}
    (h : (E.baseChange ℚ).toAffine.Nonsingular x y) :
    weierstrassNaiveHeight E (.some x y h) = ratLogHeight x := rfl

theorem weierstrassNaiveHeight_nonneg (E : WeierstrassCurve ℤ)
    (P : (E.baseChange ℚ).toAffine.Point) :
    0 ≤ weierstrassNaiveHeight E P := by
  cases P with
  | zero => exact le_rfl
  | some x _ _ => exact ratLogHeight_nonneg x

theorem weierstrassNaiveHeight_neg (E : WeierstrassCurve ℤ)
    (P : (E.baseChange ℚ).toAffine.Point) :
    weierstrassNaiveHeight E (-P) = weierstrassNaiveHeight E P := by
  cases P with
  | zero => rfl
  | some x y h =>
    rw [WeierstrassCurve.Affine.Point.neg_some]
    rfl

/-- Northcott finiteness for `ratMultHeight` on `ℚ`. -/
theorem northcott_finite_ratMultHeight (M : ℕ) :
    { x : ℚ | ratMultHeight x ≤ M }.Finite := by
  let S : Finset ℚ :=
    ((Finset.Icc (-(M : ℤ)) (M : ℤ)) ×ˢ (Finset.Icc 1 M)).image
      (fun p : ℤ × ℕ ↦ (p.1 : ℚ) / (p.2 : ℚ))
  refine S.finite_toSet.subset ?_
  intro x hx
  have hnum : x.num.natAbs ≤ M := (le_max_left x.num.natAbs x.den).trans hx
  have hden : x.den ≤ M := (le_max_right x.num.natAbs x.den).trans hx
  have hnum_mem : x.num ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) :=
    Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hden_mem : x.den ∈ Finset.Icc 1 M :=
    Finset.mem_Icc.mpr ⟨x.pos, hden⟩
  exact Finset.mem_coe.mpr
    (Finset.mem_image.mpr ⟨(x.num, x.den), Finset.mem_product.mpr ⟨hnum_mem, hden_mem⟩,
      Rat.num_div_den x⟩)

/-- Northcott finiteness for `ratLogHeight` on `ℚ`. -/
theorem northcott_finite_ratLogHeight (B : ℝ) :
    { x : ℚ | ratLogHeight x ≤ B }.Finite := by
  refine (northcott_finite_ratMultHeight ⌊Real.exp B⌋₊).subset ?_
  intro x hx
  change ratLogHeight x ≤ B at hx
  unfold ratLogHeight at hx
  have hpos : (0 : ℝ) < (ratMultHeight x : ℝ) := by exact_mod_cast ratMultHeight_pos x
  have hexp : (ratMultHeight x : ℝ) ≤ Real.exp B := by
    rw [← Real.exp_log hpos]
    exact Real.exp_le_exp.mpr hx
  exact Nat.le_floor hexp

/-- For any affine Weierstrass curve `W` over `ℚ` and any abscissa `x : ℚ`, at most two rational
    ordinates `y` satisfy the quadratic Weierstrass equation, so the fiber over `x` is finite. -/
theorem affine_point_fiber_finite (W : WeierstrassCurve.Affine ℚ) (x : ℚ) :
    { P : W.Point | ∃ y h, P = .some x y h }.Finite := by
  classical
  by_cases hex : ∃ y₀ : ℚ, W.Equation x y₀
  · obtain ⟨y₀, hy₀⟩ := hex
    let y₁ : ℚ := -y₀ - W.a₁ * x - W.a₃
    let fiberPt (y : ℚ) : Set W.Point := { P : W.Point | ∃ h : W.Nonsingular x y, P = .some x y h }
    have hsub : ∀ y : ℚ, (fiberPt y).Subsingleton := by
      rintro y _ ⟨h₁, rfl⟩ _ ⟨h₂, rfl⟩
      rfl
    refine ((hsub y₀).finite.union (hsub y₁).finite).subset ?_
    rintro _ ⟨y, h, rfl⟩
    have ey := (W.equation_iff x y).mp h.1
    have e0 := (W.equation_iff x y₀).mp hy₀
    have hprod : (y - y₀) * (y + y₀ + W.a₁ * x + W.a₃) = 0 := by
      linear_combination ey - e0
    rcases mul_eq_zero.mp hprod with hd | hs
    · have hy : y = y₀ := sub_eq_zero.mp hd
      subst hy
      exact Or.inl ⟨h, rfl⟩
    · have hy : y = y₁ := by
        dsimp [y₁]
        linarith
      subst hy
      exact Or.inr ⟨h, rfl⟩
  · refine Set.finite_empty.subset ?_
    rintro _ ⟨y, h, rfl⟩
    exact hex ⟨y, h.1⟩

/-- **Northcott's Finiteness Theorem (`northcott_finite_weierstrassNaiveHeight`):**
    For EVERY `E : WeierstrassCurve ℤ` and EVERY height bound `B : ℝ`, the set of rational points
    `{ P ∈ E(ℚ) | weierstrassNaiveHeight E P ≤ B }` is finite. -/
theorem northcott_finite_weierstrassNaiveHeight (E : WeierstrassCurve ℤ) (B : ℝ) :
    { P : (E.baseChange ℚ).toAffine.Point | weierstrassNaiveHeight E P ≤ B }.Finite := by
  have hX : { x : ℚ | ratLogHeight x ≤ B }.Finite := northcott_finite_ratLogHeight B
  have hU : (⋃ x ∈ { x : ℚ | ratLogHeight x ≤ B },
      { P : (E.baseChange ℚ).toAffine.Point | ∃ y h, P = .some x y h }).Finite :=
    hX.biUnion fun x _ ↦ affine_point_fiber_finite (E.baseChange ℚ).toAffine x
  refine (hU.insert 0).subset ?_
  intro P hP
  cases P with
  | zero => exact Set.mem_insert 0 _
  | some x y h =>
    refine Set.mem_insert_of_mem 0 ?_
    exact Set.mem_biUnion hP ⟨y, h, rfl⟩

/-! ## Section 2. Unconditional Silverman Bezout Height-Doubling Bound on Short Integral Curves -/

/-- Logarithmic naive height on `(ReductionOfPoints.short a b).Point` over `ℚ`. -/
noncomputable def shortNaiveHeight {a b : ℚ} : (ReductionOfPoints.short a b).Point → ℝ
  | .zero => 0
  | .some x _ _ => ratLogHeight x

@[simp]
theorem shortNaiveHeight_zero (a b : ℚ) :
    shortNaiveHeight (0 : (ReductionOfPoints.short a b).Point) = 0 := rfl

@[simp]
theorem shortNaiveHeight_some {a b x y : ℚ}
    (h : (ReductionOfPoints.short a b).Nonsingular x y) :
    shortNaiveHeight (.some x y h) = ratLogHeight x := rfl

theorem shortNaiveHeight_nonneg {a b : ℚ} (P : (ReductionOfPoints.short a b).Point) :
    0 ≤ shortNaiveHeight P := by
  cases P with
  | zero => exact le_rfl
  | some x _ _ => exact ratLogHeight_nonneg x

theorem shortNaiveHeight_neg {a b : ℚ} (P : (ReductionOfPoints.short a b).Point) :
    shortNaiveHeight (-P) = shortNaiveHeight P := by
  cases P with
  | zero => rfl
  | some x y h =>
    rw [WeierstrassCurve.Affine.Point.neg_some]
    rfl

/-- Northcott finiteness for `shortNaiveHeight` on `(ReductionOfPoints.short a b).Point`. -/
theorem northcott_finite_shortNaiveHeight (a b : ℚ) (B : ℝ) :
    { P : (ReductionOfPoints.short a b).Point | shortNaiveHeight P ≤ B }.Finite := by
  have hX : { x : ℚ | ratLogHeight x ≤ B }.Finite := northcott_finite_ratLogHeight B
  have hU : (⋃ x ∈ { x : ℚ | ratLogHeight x ≤ B },
      { P : (ReductionOfPoints.short a b).Point | ∃ y h, P = .some x y h }).Finite :=
    hX.biUnion fun x _ ↦ affine_point_fiber_finite (ReductionOfPoints.short a b) x
  refine (hU.insert 0).subset ?_
  intro P hP
  cases P with
  | zero => exact Set.mem_insert 0 _
  | some x y h =>
    refine Set.mem_insert_of_mem 0 ?_
    exact Set.mem_biUnion hP ⟨y, h, rfl⟩

/-- Homogeneous degree-4 doubling numerator `Φ(u, v) = u⁴ - 2au²v² - 8buv³ + a²v⁴`. -/
def shortDoublingPhi (a b u v : ℤ) : ℤ :=
  u ^ 4 - 2 * a * u ^ 2 * v ^ 2 - 8 * b * u * v ^ 3 + a ^ 2 * v ^ 4

/-- Homogeneous degree-3 cubic `Ψ₀(u, v) = u³ + auv² + bv³`. -/
def shortDoublingPsi0 (a b u v : ℤ) : ℤ :=
  u ^ 3 + a * u * v ^ 2 + b * v ^ 3

/-- Homogeneous degree-4 doubling denominator `Ψ(u, v) = 4 * v * Ψ₀(u, v)`. -/
def shortDoublingPsi (a b u v : ℤ) : ℤ :=
  4 * v * shortDoublingPsi0 a b u v

/-- **First Homogeneous Bezout Resultant Identity (`short_bezout_v_pow_seven`):**
    Eliminates `u` between `Φ(u, v)` and `v * Ψ₀(u, v)` to isolate `(4a³ + 27b²) v⁷`. -/
theorem short_bezout_v_pow_seven (a b u v : ℤ) :
    (3 * u ^ 2 * v + 4 * a * v ^ 3) * shortDoublingPhi a b u v -
      (3 * u ^ 3 - 5 * a * u * v ^ 2 - 27 * b * v ^ 3) * (v * shortDoublingPsi0 a b u v) =
      (4 * a ^ 3 + 27 * b ^ 2) * v ^ 7 := by
  unfold shortDoublingPhi shortDoublingPsi0
  ring

/-- **Dual Homogeneous Bezout Resultant Identity (`short_bezout_u_pow_seven`):**
    Eliminates `v` between `Φ(u, v)` and `v * Ψ₀(u, v)` to isolate `(4a³ + 27b²) u⁷`. -/
theorem short_bezout_u_pow_seven (a b u v : ℤ) :
    ((4 * a ^ 3 + 27 * b ^ 2) * u ^ 3 - a ^ 2 * b * u ^ 2 * v +
        (3 * a ^ 4 + 22 * a * b ^ 2) * u * v ^ 2 + (3 * a ^ 3 * b + 24 * b ^ 3) * v ^ 3) *
      shortDoublingPhi a b u v +
    (a ^ 2 * b * u ^ 3 + (5 * a ^ 4 + 32 * a * b ^ 2) * u ^ 2 * v +
        (26 * a ^ 3 * b + 192 * b ^ 3) * u * v ^ 2 - (3 * a ^ 5 + 24 * a ^ 2 * b ^ 2) * v ^ 3) *
      (v * shortDoublingPsi0 a b u v) =
      (4 * a ^ 3 + 27 * b ^ 2) * u ^ 7 := by
  unfold shortDoublingPhi shortDoublingPsi0
  ring

/-- Scaled Bezout `v⁷` identity for `(Φ, Ψ = 4 v Ψ₀)`. -/
theorem short_bezout_psi_v_pow_seven (a b u v : ℤ) :
    (12 * u ^ 2 * v + 16 * a * v ^ 3) * shortDoublingPhi a b u v +
      (-3 * u ^ 3 + 5 * a * u * v ^ 2 + 27 * b * v ^ 3) * shortDoublingPsi a b u v =
      4 * (4 * a ^ 3 + 27 * b ^ 2) * v ^ 7 := by
  unfold shortDoublingPsi
  linear_combination 4 * short_bezout_v_pow_seven a b u v

/-- Scaled Bezout `u⁷` identity for `(Φ, Ψ = 4 v Ψ₀)`. -/
theorem short_bezout_psi_u_pow_seven (a b u v : ℤ) :
    (4 * (4 * a ^ 3 + 27 * b ^ 2) * u ^ 3 - 4 * a ^ 2 * b * u ^ 2 * v +
        (12 * a ^ 4 + 88 * a * b ^ 2) * u * v ^ 2 + (12 * a ^ 3 * b + 96 * b ^ 3) * v ^ 3) *
      shortDoublingPhi a b u v +
    (a ^ 2 * b * u ^ 3 + (5 * a ^ 4 + 32 * a * b ^ 2) * u ^ 2 * v +
        (26 * a ^ 3 * b + 192 * b ^ 3) * u * v ^ 2 - (3 * a ^ 5 + 24 * a ^ 2 * b ^ 2) * v ^ 3) *
      shortDoublingPsi a b u v =
      4 * (4 * a ^ 3 + 27 * b ^ 2) * u ^ 7 := by
  unfold shortDoublingPsi
  linear_combination 4 * short_bezout_u_pow_seven a b u v

/-- **GCD Elimination Bound (`short_doubling_gcd_dvd_four_disc`):**
    For coprime `(u, v)`, `Int.gcd (Φ(u, v)) (4 * v * Ψ₀(u, v))` divides `4 * |4a³ + 27b²|`. -/
theorem short_doubling_gcd_dvd_four_disc {a b u v : ℤ} (hcop : Int.gcd u v = 1) :
    Int.gcd (shortDoublingPhi a b u v) (shortDoublingPsi a b u v) ∣
      4 * (4 * a ^ 3 + 27 * b ^ 2).natAbs := by
  set g : ℕ := Int.gcd (shortDoublingPhi a b u v) (shortDoublingPsi a b u v)
  have hg_phi : (g : ℤ) ∣ shortDoublingPhi a b u v := Int.gcd_dvd_left _ _
  have hg_psi : (g : ℤ) ∣ shortDoublingPsi a b u v := Int.gcd_dvd_right _ _
  have hdvd_v_z : (g : ℤ) ∣ 4 * (4 * a ^ 3 + 27 * b ^ 2) * v ^ 7 := by
    rw [← short_bezout_psi_v_pow_seven a b u v]
    exact dvd_add (dvd_mul_of_dvd_right hg_phi _) (dvd_mul_of_dvd_right hg_psi _)
  have hdvd_u_z : (g : ℤ) ∣ 4 * (4 * a ^ 3 + 27 * b ^ 2) * u ^ 7 := by
    rw [← short_bezout_psi_u_pow_seven a b u v]
    exact dvd_add (dvd_mul_of_dvd_right hg_phi _) (dvd_mul_of_dvd_right hg_psi _)
  have hdvd_v : g ∣ (4 * (4 * a ^ 3 + 27 * b ^ 2).natAbs) * v.natAbs ^ 7 := by
    have h1 := Int.natAbs_dvd_natAbs.mpr hdvd_v_z
    simpa [Int.natAbs_mul, Int.natAbs_pow] using h1
  have hdvd_u : g ∣ (4 * (4 * a ^ 3 + 27 * b ^ 2).natAbs) * u.natAbs ^ 7 := by
    have h1 := Int.natAbs_dvd_natAbs.mpr hdvd_u_z
    simpa [Int.natAbs_mul, Int.natAbs_pow] using h1
  have hcop_nat : Nat.Coprime u.natAbs v.natAbs := hcop
  have hcop7 : Nat.Coprime (u.natAbs ^ 7) (v.natAbs ^ 7) := hcop_nat.pow 7 7
  have hgcd_eq :
      Nat.gcd ((4 * (4 * a ^ 3 + 27 * b ^ 2).natAbs) * u.natAbs ^ 7)
        ((4 * (4 * a ^ 3 + 27 * b ^ 2).natAbs) * v.natAbs ^ 7) =
      4 * (4 * a ^ 3 + 27 * b ^ 2).natAbs := by
    rw [Nat.gcd_mul_left, hcop7.gcd_eq_one, mul_one]
  rw [← hgcd_eq]
  exact Nat.dvd_gcd hdvd_u hdvd_v

private lemma homog3_natAbs_le (c₃ c₂ c₁ c₀ u v : ℤ) {H : ℕ}
    (hu : u.natAbs ≤ H) (hv : v.natAbs ≤ H) :
    (c₃ * u ^ 3 + c₂ * u ^ 2 * v + c₁ * u * v ^ 2 + c₀ * v ^ 3).natAbs ≤
      (c₃.natAbs + c₂.natAbs + c₁.natAbs + c₀.natAbs) * H ^ 3 := by
  have h1 : (c₃ * u ^ 3 + c₂ * u ^ 2 * v + c₁ * u * v ^ 2 + c₀ * v ^ 3).natAbs ≤
      (c₃ * u ^ 3 + c₂ * u ^ 2 * v + c₁ * u * v ^ 2).natAbs + (c₀ * v ^ 3).natAbs :=
    Int.natAbs_add_le _ _
  have h2 : (c₃ * u ^ 3 + c₂ * u ^ 2 * v + c₁ * u * v ^ 2).natAbs ≤
      (c₃ * u ^ 3 + c₂ * u ^ 2 * v).natAbs + (c₁ * u * v ^ 2).natAbs :=
    Int.natAbs_add_le _ _
  have h3 : (c₃ * u ^ 3 + c₂ * u ^ 2 * v).natAbs ≤
      (c₃ * u ^ 3).natAbs + (c₂ * u ^ 2 * v).natAbs :=
    Int.natAbs_add_le _ _
  simp only [Int.natAbs_mul, Int.natAbs_pow] at h1 h2 h3
  have m3 : u.natAbs ^ 3 ≤ H ^ 3 := Nat.pow_le_pow_left hu 3
  have m21 : u.natAbs ^ 2 * v.natAbs ≤ H ^ 3 := by
    calc u.natAbs ^ 2 * v.natAbs ≤ H ^ 2 * H :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hu 2) hv
      _ = H ^ 3 := by ring
  have m12 : u.natAbs * v.natAbs ^ 2 ≤ H ^ 3 := by
    calc u.natAbs * v.natAbs ^ 2 ≤ H * H ^ 2 :=
          Nat.mul_le_mul hu (Nat.pow_le_pow_left hv 2)
      _ = H ^ 3 := by ring
  have m03 : v.natAbs ^ 3 ≤ H ^ 3 := Nat.pow_le_pow_left hv 3
  have b3 := Nat.mul_le_mul_left c₃.natAbs m3
  have b2 := Nat.mul_le_mul_left c₂.natAbs m21
  have b1 := Nat.mul_le_mul_left c₁.natAbs m12
  have b0 := Nat.mul_le_mul_left c₀.natAbs m03
  linarith

private lemma homog4_natAbs_le (c₄ c₃ c₂ c₁ c₀ u v : ℤ) {H : ℕ}
    (hu : u.natAbs ≤ H) (hv : v.natAbs ≤ H) :
    (c₄ * u ^ 4 + c₃ * u ^ 3 * v + c₂ * u ^ 2 * v ^ 2 + c₁ * u * v ^ 3 + c₀ * v ^ 4).natAbs ≤
      (c₄.natAbs + c₃.natAbs + c₂.natAbs + c₁.natAbs + c₀.natAbs) * H ^ 4 := by
  have h1 := Int.natAbs_add_le (c₄ * u ^ 4 + c₃ * u ^ 3 * v + c₂ * u ^ 2 * v ^ 2 + c₁ * u * v ^ 3) (c₀ * v ^ 4)
  have h2 := Int.natAbs_add_le (c₄ * u ^ 4 + c₃ * u ^ 3 * v + c₂ * u ^ 2 * v ^ 2) (c₁ * u * v ^ 3)
  have h3 := Int.natAbs_add_le (c₄ * u ^ 4 + c₃ * u ^ 3 * v) (c₂ * u ^ 2 * v ^ 2)
  have h4 := Int.natAbs_add_le (c₄ * u ^ 4) (c₃ * u ^ 3 * v)
  simp only [Int.natAbs_mul, Int.natAbs_pow] at h1 h2 h3 h4
  have m40 : u.natAbs ^ 4 ≤ H ^ 4 := Nat.pow_le_pow_left hu 4
  have m31 : u.natAbs ^ 3 * v.natAbs ≤ H ^ 4 := by
    calc u.natAbs ^ 3 * v.natAbs ≤ H ^ 3 * H :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hu 3) hv
      _ = H ^ 4 := by ring
  have m22 : u.natAbs ^ 2 * v.natAbs ^ 2 ≤ H ^ 4 := by
    calc u.natAbs ^ 2 * v.natAbs ^ 2 ≤ H ^ 2 * H ^ 2 :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hu 2) (Nat.pow_le_pow_left hv 2)
      _ = H ^ 4 := by ring
  have m13 : u.natAbs * v.natAbs ^ 3 ≤ H ^ 4 := by
    calc u.natAbs * v.natAbs ^ 3 ≤ H * H ^ 3 :=
          Nat.mul_le_mul hu (Nat.pow_le_pow_left hv 3)
      _ = H ^ 4 := by ring
  have m04 : v.natAbs ^ 4 ≤ H ^ 4 := Nat.pow_le_pow_left hv 4
  have b4 := Nat.mul_le_mul_left c₄.natAbs m40
  have b3 := Nat.mul_le_mul_left c₃.natAbs m31
  have b2 := Nat.mul_le_mul_left c₂.natAbs m22
  have b1 := Nat.mul_le_mul_left c₁.natAbs m13
  have b0 := Nat.mul_le_mul_left c₀.natAbs m04
  linarith

/-- Rational 2-torsion abscissas on `y² = x³ + ax + b` (`a, b ∈ ℤ`) are integers with
    `ratMultHeight x ≤ |a| + |b| + 1`. -/
theorem ratMultHeight_le_of_cubic_root {a b : ℤ} {x : ℚ}
    (hcub : x ^ 3 + (a : ℚ) * x + (b : ℚ) = 0) :
    ratMultHeight x ≤ a.natAbs + b.natAbs + 1 := by
  set u : ℤ := x.num
  set d : ℕ := x.den
  have hd_pos : 0 < d := x.pos
  have hd_q : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
  have hx_eq : x = (u : ℚ) / (d : ℚ) := (Rat.num_div_den x).symm
  have hclear_q : (u : ℚ) ^ 3 + (a : ℚ) * (u : ℚ) * (d : ℚ) ^ 2 + (b : ℚ) * (d : ℚ) ^ 3 = 0 := by
    have hmul : (d : ℚ) ^ 3 * (x ^ 3 + (a : ℚ) * x + (b : ℚ)) = 0 := by rw [hcub, mul_zero]
    rw [hx_eq] at hmul
    field_simp [hd_q] at hmul
    linarith
  have hclear : u ^ 3 + a * u * (d : ℤ) ^ 2 + b * (d : ℤ) ^ 3 = 0 := by
    exact_mod_cast hclear_q
  have hd_dvd_u3_z : (d : ℤ) ∣ u ^ 3 := by
    refine ⟨-(a * u * (d : ℤ) + b * (d : ℤ) ^ 2), ?_⟩
    linear_combination hclear
  have hd_dvd_u3 : d ∣ u.natAbs ^ 3 := by
    have h1 := Int.natAbs_dvd_natAbs.mpr hd_dvd_u3_z
    simpa [Int.natAbs_pow] using h1
  have hd_eq_one : d = 1 :=
    Nat.eq_one_of_dvd_one (x.reduced.symm.pow_right 3 |>.dvd_of_dvd_mul_right (by simpa using hd_dvd_u3))
  have hmonic : u ^ 3 + a * u + b = 0 := by
    rw [hd_eq_one] at hclear
    simpa using hclear
  have hu_le : u.natAbs ≤ a.natAbs + b.natAbs := by
    by_cases hu0 : u = 0
    · rw [hu0]; simp
    · have hU_pos : 1 ≤ u.natAbs := Int.natAbs_pos.mpr hu0
      have hu3_eq : u ^ 3 = -(a * u + b) := by linarith
      have habs3 : u.natAbs ^ 3 ≤ a.natAbs * u.natAbs + b.natAbs := by
        have h1 : (u ^ 3).natAbs = (-(a * u + b)).natAbs := congrArg Int.natAbs hu3_eq
        rw [Int.natAbs_pow, Int.natAbs_neg] at h1
        have h2 := Int.natAbs_add_le (a * u) b
        rw [Int.natAbs_mul] at h2
        linarith
      have hU_sq1 : 1 ≤ u.natAbs ^ 2 := by nlinarith
      have hU_sq2 : u.natAbs ≤ u.natAbs ^ 2 := by nlinarith
      have habs_sq : u.natAbs ^ 3 ≤ (a.natAbs + b.natAbs) * u.natAbs ^ 2 := by
        calc u.natAbs ^ 3 ≤ a.natAbs * u.natAbs + b.natAbs * 1 := by linarith
          _ ≤ a.natAbs * u.natAbs ^ 2 + b.natAbs * u.natAbs ^ 2 :=
              Nat.add_le_add (Nat.mul_le_mul_left _ hU_sq2) (Nat.mul_le_mul_left _ hU_sq1)
          _ = (a.natAbs + b.natAbs) * u.natAbs ^ 2 := by ring
      have hsq_pos : 0 < u.natAbs ^ 2 := by positivity
      have hmul_le : u.natAbs * u.natAbs ^ 2 ≤ (a.natAbs + b.natAbs) * u.natAbs ^ 2 := by
        simpa [pow_succ'] using habs_sq
      exact Nat.le_of_mul_le_mul_right hmul_le hsq_pos
  unfold ratMultHeight
  change max u.natAbs d ≤ a.natAbs + b.natAbs + 1
  rw [hd_eq_one]
  omega

/-- **Unconditional Silverman Bezout Height-Doubling Bound (`short_naiveHeight_doubling_bound`):**
    For any integers `a, b : ℤ` with `4 * a ^ 3 + 27 * b ^ 2 ≠ 0`, there exists `C ≥ 0` such that
    for EVERY rational point `P` on `y² = x³ + ax + b`,
    `|shortNaiveHeight ((2 : ℕ) • P) - 4 * shortNaiveHeight P| ≤ C`. -/
theorem short_naiveHeight_doubling_bound (a b : ℤ) (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    ∃ C ≥ 0, ∀ P : (ReductionOfPoints.short (a : ℚ) (b : ℚ)).Point,
      |shortNaiveHeight ((2 : ℕ) • P) - 4 * shortNaiveHeight P| ≤ C := by
  let Δ₀ : ℤ := 4 * a ^ 3 + 27 * b ^ 2
  have hΔ_pos : 0 < Δ₀.natAbs := Int.natAbs_pos.mpr hΔ
  have h4Δ_pos : 0 < 4 * Δ₀.natAbs := by omega
  let K_phi : ℕ := 1 + 0 + (2 * a).natAbs + (8 * b).natAbs + (a ^ 2).natAbs
  let K_psi : ℕ := 0 + 4 + 0 + (4 * a).natAbs + (4 * b).natAbs
  let K_up : ℕ := max K_phi K_psi + 1
  let K_Av : ℕ := 0 + 12 + 0 + (16 * a).natAbs
  let K_Bv : ℕ := 3 + 0 + (5 * a).natAbs + (27 * b).natAbs
  let K_Au : ℕ :=
    (4 * Δ₀).natAbs + (4 * a ^ 2 * b).natAbs + (12 * a ^ 4 + 88 * a * b ^ 2).natAbs +
      (12 * a ^ 3 * b + 96 * b ^ 3).natAbs
  let K_Bu : ℕ :=
    (a ^ 2 * b).natAbs + (5 * a ^ 4 + 32 * a * b ^ 2).natAbs +
      (26 * a ^ 3 * b + 192 * b ^ 3).natAbs + (3 * a ^ 5 + 24 * a ^ 2 * b ^ 2).natAbs
  let K_dn : ℕ := max (K_Av + K_Bv) (K_Au + K_Bu) + 1
  let C_tors : ℝ := 4 * Real.log ((a.natAbs + b.natAbs + 1 : ℕ) : ℝ)
  let C_up : ℝ := Real.log (K_up : ℝ)
  let C_dn : ℝ := Real.log (K_dn : ℝ)
  let C : ℝ := max C_tors (max C_up C_dn)
  have hC_tors_nn : 0 ≤ C_tors := by
    dsimp [C_tors]
    have h1 : (1 : ℝ) ≤ ((a.natAbs + b.natAbs + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ a.natAbs + b.natAbs + 1)
    exact mul_nonneg (by norm_num) (Real.log_nonneg h1)
  have hC_nn : 0 ≤ C := le_trans hC_tors_nn (le_max_left _ _)
  refine ⟨C, hC_nn, fun P ↦ ?_⟩
  cases P with
  | zero =>
    change |shortNaiveHeight ((2 : ℕ) • (0 : (ReductionOfPoints.short (a : ℚ) (b : ℚ)).Point)) -
      4 * shortNaiveHeight (0 : (ReductionOfPoints.short (a : ℚ) (b : ℚ)).Point)| ≤ C
    rw [nsmul_zero, shortNaiveHeight_zero]
    norm_num
    exact hC_nn
  | some x y h =>
    rw [two_nsmul]
    have heq_xy : y ^ 2 = x ^ 3 + (a : ℚ) * x + (b : ℚ) :=
      (equation_short (a : ℚ) (b : ℚ) x y).mp h.1
    by_cases hy0 : y = 0
    · have hneg : y = (ReductionOfPoints.short (a : ℚ) (b : ℚ)).negY x y := by
        rw [negY_short, hy0, neg_zero]
      rw [WeierstrassCurve.Affine.Point.add_of_Y_eq rfl hneg]
      simp only [shortNaiveHeight_zero, shortNaiveHeight_some, zero_sub, abs_neg]
      rw [abs_of_nonneg (mul_nonneg (by norm_num) (ratLogHeight_nonneg x))]
      have hcub : x ^ 3 + (a : ℚ) * x + (b : ℚ) = 0 := by
        rw [hy0, zero_pow two_ne_zero] at heq_xy
        exact heq_xy.symm
      have hH_le : ratMultHeight x ≤ a.natAbs + b.natAbs + 1 :=
        ratMultHeight_le_of_cubic_root hcub
      have hlog_le : ratLogHeight x ≤ Real.log ((a.natAbs + b.natAbs + 1 : ℕ) : ℝ) := by
        unfold ratLogHeight
        exact Real.log_le_log (by exact_mod_cast ratMultHeight_pos x) (by exact_mod_cast hH_le)
      have h4log : 4 * ratLogHeight x ≤ C_tors := by
        dsimp [C_tors]; linarith
      exact le_trans h4log (le_max_left _ _)
    · have h2y_ne : y + y ≠ 0 := by
        intro hsum
        apply hy0
        linarith
      have hO : ¬ (x = x ∧ y = (ReductionOfPoints.short (a : ℚ) (b : ℚ)).negY x y) := by
        rintro ⟨_, hny⟩
        rw [negY_short] at hny
        exact hy0 (by linarith)
      rw [WeierstrassCurve.Affine.Point.add_some hO]
      simp only [shortNaiveHeight_some]
      set L : ℚ := (ReductionOfPoints.short (a : ℚ) (b : ℚ)).slope x x y y
      set x₂ : ℚ := (ReductionOfPoints.short (a : ℚ) (b : ℚ)).addX x x L
      have hy_ne_neg : y ≠ (ReductionOfPoints.short (a : ℚ) (b : ℚ)).negY x y := fun hny ↦ hO ⟨rfl, hny⟩
      have hL_eq : L = (3 * x ^ 2 + (a : ℚ)) / (y + y) := by
        dsimp [L]
        rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy_ne_neg, negY_short]
        simp [ReductionOfPoints.short]
      set u : ℤ := x.num
      set v : ℤ := (x.den : ℤ)
      have hv_pos : 0 < x.den := x.pos
      have hv_ne : v ≠ 0 := Int.natCast_ne_zero.mpr x.den_nz
      have hv_q : (v : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hv_ne
      have hx_uv : x = (u : ℚ) / (v : ℚ) := (Rat.num_div_den x).symm
      have hpsi_q_eq : (shortDoublingPsi a b u v : ℚ) = (v : ℚ) ^ 4 * (y + y) ^ 2 := by
        have h4y2 : (y + y) ^ 2 = 4 * (x ^ 3 + (a : ℚ) * x + (b : ℚ)) := by
          linear_combination 4 * heq_xy
        rw [h4y2, hx_uv]
        unfold shortDoublingPsi shortDoublingPsi0
        push_cast
        field_simp [hv_q]
      have hpsi_q_ne : (shortDoublingPsi a b u v : ℚ) ≠ 0 := by
        rw [hpsi_q_eq]
        exact mul_ne_zero (pow_ne_zero 4 hv_q) (pow_ne_zero 2 h2y_ne)
      have hpsi_ne : shortDoublingPsi a b u v ≠ 0 :=
        Int.cast_ne_zero.mp hpsi_q_ne
      have hx2_eq : x₂ = (shortDoublingPhi a b u v : ℚ) / (shortDoublingPsi a b u v : ℚ) := by
        have hx2_raw : x₂ = L ^ 2 - x - x := addX_short (a : ℚ) (b : ℚ) x x L
        have h4y2 : (y + y) ^ 2 = 4 * (x ^ 3 + (a : ℚ) * x + (b : ℚ)) := by
          linear_combination 4 * heq_xy
        have h4cub_ne : 4 * (x ^ 3 + (a : ℚ) * x + (b : ℚ)) ≠ 0 := by
          rw [← h4y2]
          exact pow_ne_zero 2 h2y_ne
        have hx2_rat : x₂ = (x ^ 4 - 2 * (a : ℚ) * x ^ 2 - 8 * (b : ℚ) * x + (a : ℚ) ^ 2) /
            (4 * (x ^ 3 + (a : ℚ) * x + (b : ℚ))) := by
          rw [hx2_raw, hL_eq, div_pow, h4y2, eq_div_iff h4cub_ne]
          calc ((3 * x ^ 2 + (a : ℚ)) ^ 2 / (4 * (x ^ 3 + (a : ℚ) * x + (b : ℚ))) - x - x) *
                  (4 * (x ^ 3 + (a : ℚ) * x + (b : ℚ)))
              = (3 * x ^ 2 + (a : ℚ)) ^ 2 / (4 * (x ^ 3 + (a : ℚ) * x + (b : ℚ))) *
                  (4 * (x ^ 3 + (a : ℚ) * x + (b : ℚ))) -
                  2 * x * (4 * (x ^ 3 + (a : ℚ) * x + (b : ℚ))) := by ring
            _ = (3 * x ^ 2 + (a : ℚ)) ^ 2 - 2 * x * (4 * (x ^ 3 + (a : ℚ) * x + (b : ℚ))) := by
                  rw [div_mul_cancel₀ _ h4cub_ne]
            _ = x ^ 4 - 2 * (a : ℚ) * x ^ 2 - 8 * (b : ℚ) * x + (a : ℚ) ^ 2 := by ring
        rw [hx2_rat, hx_uv]
        unfold shortDoublingPhi shortDoublingPsi shortDoublingPsi0
        push_cast
        field_simp [hv_q]
      set H : ℕ := ratMultHeight x
      have hH_pos : 1 ≤ H := one_le_ratMultHeight x
      have hu_H : u.natAbs ≤ H := le_max_left u.natAbs x.den
      have hv_H : v.natAbs ≤ H := by
        dsimp [v, H, ratMultHeight]
        exact le_max_right u.natAbs x.den
      have hphi_le : (shortDoublingPhi a b u v).natAbs ≤ K_phi * H ^ 4 := by
        have hform : shortDoublingPhi a b u v =
            1 * u ^ 4 + 0 * u ^ 3 * v + (-2 * a) * u ^ 2 * v ^ 2 +
              (-8 * b) * u * v ^ 3 + a ^ 2 * v ^ 4 := by
          unfold shortDoublingPhi; ring
        rw [hform]
        have hbnd := homog4_natAbs_le 1 0 (-2 * a) (-8 * b) (a ^ 2) u v hu_H hv_H
        have hn1 : (-2 * a).natAbs = (2 * a).natAbs := by
          rw [show -2 * a = -(2 * a) by ring, Int.natAbs_neg]
        have hn2 : (-8 * b).natAbs = (8 * b).natAbs := by
          rw [show -8 * b = -(8 * b) by ring, Int.natAbs_neg]
        have ho1 : (1 : ℤ).natAbs = 1 := rfl
        have ho0 : (0 : ℤ).natAbs = 0 := rfl
        rw [ho1, ho0, hn1, hn2] at hbnd
        exact hbnd
      have hpsi_le : (shortDoublingPsi a b u v).natAbs ≤ K_psi * H ^ 4 := by
        have hform : shortDoublingPsi a b u v =
            0 * u ^ 4 + 4 * u ^ 3 * v + 0 * u ^ 2 * v ^ 2 +
              (4 * a) * u * v ^ 3 + (4 * b) * v ^ 4 := by
          unfold shortDoublingPsi shortDoublingPsi0; ring
        rw [hform]
        simpa [K_psi] using
          homog4_natAbs_le 0 4 0 (4 * a) (4 * b) u v hu_H hv_H
      set M : ℕ := max (shortDoublingPhi a b u v).natAbs (shortDoublingPsi a b u v).natAbs
      have hM_le : M ≤ K_up * H ^ 4 := by
        have hm1 : (shortDoublingPhi a b u v).natAbs ≤ K_up * H ^ 4 :=
          le_trans hphi_le (Nat.mul_le_mul_right (H ^ 4) (le_trans (le_max_left K_phi K_psi) (Nat.le_succ _)))
        have hm2 : (shortDoublingPsi a b u v).natAbs ≤ K_up * H ^ 4 :=
          le_trans hpsi_le (Nat.mul_le_mul_right (H ^ 4) (le_trans (le_max_right K_phi K_psi) (Nat.le_succ _)))
        exact max_le hm1 hm2
      have hHx2_le : ratMultHeight x₂ ≤ K_up * H ^ 4 := by
        rw [hx2_eq]
        exact le_trans (ratMultHeight_div_int_le _ _ hpsi_ne) hM_le
      have hup_log : ratLogHeight x₂ - 4 * ratLogHeight x ≤ C := by
        have hK_pos : (0 : ℝ) < (K_up : ℝ) := by
          dsimp [K_up]; positivity
        have hH_r_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast ratMultHeight_pos x
        have hlog1 : ratLogHeight x₂ ≤ Real.log ((K_up : ℝ) * (H : ℝ) ^ 4) := by
          unfold ratLogHeight
          refine Real.log_le_log (by exact_mod_cast ratMultHeight_pos x₂) ?_
          exact_mod_cast hHx2_le
        rw [Real.log_mul hK_pos.ne' (pow_pos hH_r_pos 4).ne', Real.log_pow] at hlog1
        have hsub_le : ratLogHeight x₂ - 4 * ratLogHeight x ≤ C_up := by
          dsimp [C_up, ratLogHeight, H] at hlog1 ⊢
          linarith
        exact le_trans hsub_le (le_trans (le_max_left C_up C_dn) (le_max_right C_tors _))
      -- Lower bound via Bezout identities in `v^7` and `u^7`:
      have hcop : Int.gcd u v = 1 := by
        change Nat.gcd u.natAbs (x.den : ℤ).natAbs = 1
        rw [Int.natAbs_natCast]
        exact x.reduced.gcd_eq_one
      set g : ℕ := Int.gcd (shortDoublingPhi a b u v) (shortDoublingPsi a b u v)
      have hg_le : g ≤ 4 * Δ₀.natAbs :=
        Nat.le_of_dvd h4Δ_pos (short_doubling_gcd_dvd_four_disc hcop)
      have hM_eq : ratMultHeight x₂ * g = M := by
        rw [hx2_eq]
        exact ratMultHeight_div_int_mul_gcd _ _ hpsi_ne
      have hv7_le : 4 * Δ₀.natAbs * v.natAbs ^ 7 ≤ K_dn * H ^ 3 * M := by
        have hid := short_bezout_psi_v_pow_seven a b u v
        have habs_id := congrArg Int.natAbs hid
        have hlhs : (4 * (4 * a ^ 3 + 27 * b ^ 2) * v ^ 7).natAbs = 4 * Δ₀.natAbs * v.natAbs ^ 7 := by
          dsimp [Δ₀]
          simp [Int.natAbs_mul, Int.natAbs_pow]
        rw [hlhs] at habs_id
        have htri := Int.natAbs_add_le
          ((12 * u ^ 2 * v + 16 * a * v ^ 3) * shortDoublingPhi a b u v)
          ((-3 * u ^ 3 + 5 * a * u * v ^ 2 + 27 * b * v ^ 3) * shortDoublingPsi a b u v)
        rw [habs_id, Int.natAbs_mul, Int.natAbs_mul] at htri
        have hAv : (12 * u ^ 2 * v + 16 * a * v ^ 3).natAbs ≤ K_Av * H ^ 3 := by
          have hf : 12 * u ^ 2 * v + 16 * a * v ^ 3 =
              0 * u ^ 3 + 12 * u ^ 2 * v + 0 * u * v ^ 2 + (16 * a) * v ^ 3 := by ring
          rw [hf]
          simpa [K_Av] using homog3_natAbs_le 0 12 0 (16 * a) u v hu_H hv_H
        have hBv : (-3 * u ^ 3 + 5 * a * u * v ^ 2 + 27 * b * v ^ 3).natAbs ≤ K_Bv * H ^ 3 := by
          have hf : -3 * u ^ 3 + 5 * a * u * v ^ 2 + 27 * b * v ^ 3 =
              (-3) * u ^ 3 + 0 * u ^ 2 * v + (5 * a) * u * v ^ 2 + (27 * b) * v ^ 3 := by ring
          rw [hf]
          simpa [K_Bv] using homog3_natAbs_le (-3) 0 (5 * a) (27 * b) u v hu_H hv_H
        have hp1 : (12 * u ^ 2 * v + 16 * a * v ^ 3).natAbs * (shortDoublingPhi a b u v).natAbs ≤
            (K_Av * H ^ 3) * M := Nat.mul_le_mul hAv (le_max_left _ _)
        have hp2 : (-3 * u ^ 3 + 5 * a * u * v ^ 2 + 27 * b * v ^ 3).natAbs *
            (shortDoublingPsi a b u v).natAbs ≤ (K_Bv * H ^ 3) * M :=
          Nat.mul_le_mul hBv (le_max_right _ _)
        have hK_le : K_Av + K_Bv ≤ K_dn :=
          le_trans (le_max_left (K_Av + K_Bv) (K_Au + K_Bu)) (Nat.le_succ _)
        have hsum : (K_Av * H ^ 3) * M + (K_Bv * H ^ 3) * M ≤ K_dn * H ^ 3 * M := by
          calc (K_Av * H ^ 3) * M + (K_Bv * H ^ 3) * M
              = (K_Av + K_Bv) * (H ^ 3 * M) := by ring
            _ ≤ K_dn * (H ^ 3 * M) := Nat.mul_le_mul_right _ hK_le
            _ = K_dn * H ^ 3 * M := by ring
        linarith
      have hu7_le : 4 * Δ₀.natAbs * u.natAbs ^ 7 ≤ K_dn * H ^ 3 * M := by
        have hid := short_bezout_psi_u_pow_seven a b u v
        have habs_id := congrArg Int.natAbs hid
        have hlhs : (4 * (4 * a ^ 3 + 27 * b ^ 2) * u ^ 7).natAbs = 4 * Δ₀.natAbs * u.natAbs ^ 7 := by
          dsimp [Δ₀]
          simp [Int.natAbs_mul, Int.natAbs_pow]
        rw [hlhs] at habs_id
        set P_u := 4 * (4 * a ^ 3 + 27 * b ^ 2) * u ^ 3 - 4 * a ^ 2 * b * u ^ 2 * v +
          (12 * a ^ 4 + 88 * a * b ^ 2) * u * v ^ 2 + (12 * a ^ 3 * b + 96 * b ^ 3) * v ^ 3
        set Q_u := a ^ 2 * b * u ^ 3 + (5 * a ^ 4 + 32 * a * b ^ 2) * u ^ 2 * v +
          (26 * a ^ 3 * b + 192 * b ^ 3) * u * v ^ 2 - (3 * a ^ 5 + 24 * a ^ 2 * b ^ 2) * v ^ 3
        have htri := Int.natAbs_add_le (P_u * shortDoublingPhi a b u v) (Q_u * shortDoublingPsi a b u v)
        rw [habs_id, Int.natAbs_mul, Int.natAbs_mul] at htri
        have hAu : P_u.natAbs ≤ K_Au * H ^ 3 := by
          have hf : P_u = (4 * Δ₀) * u ^ 3 + (-4 * a ^ 2 * b) * u ^ 2 * v +
              (12 * a ^ 4 + 88 * a * b ^ 2) * u * v ^ 2 + (12 * a ^ 3 * b + 96 * b ^ 3) * v ^ 3 := by
            dsimp [P_u, Δ₀]; ring
          rw [hf]
          have hbnd := homog3_natAbs_le (4 * Δ₀) (-4 * a ^ 2 * b)
            (12 * a ^ 4 + 88 * a * b ^ 2) (12 * a ^ 3 * b + 96 * b ^ 3) u v hu_H hv_H
          have hneg1 : (-4 * a ^ 2 * b).natAbs = (4 * a ^ 2 * b).natAbs := by
            rw [show -4 * a ^ 2 * b = -(4 * a ^ 2 * b) by ring, Int.natAbs_neg]
          simpa [K_Au, hneg1] using hbnd
        have hBu : Q_u.natAbs ≤ K_Bu * H ^ 3 := by
          have hf : Q_u = (a ^ 2 * b) * u ^ 3 + (5 * a ^ 4 + 32 * a * b ^ 2) * u ^ 2 * v +
              (26 * a ^ 3 * b + 192 * b ^ 3) * u * v ^ 2 + (-(3 * a ^ 5 + 24 * a ^ 2 * b ^ 2)) * v ^ 3 := by
            dsimp [Q_u]; ring
          rw [hf]
          have hbnd := homog3_natAbs_le (a ^ 2 * b)
            (5 * a ^ 4 + 32 * a * b ^ 2) (26 * a ^ 3 * b + 192 * b ^ 3)
            (-(3 * a ^ 5 + 24 * a ^ 2 * b ^ 2)) u v hu_H hv_H
          rw [Int.natAbs_neg] at hbnd
          exact hbnd
        have hp1 : P_u.natAbs * (shortDoublingPhi a b u v).natAbs ≤ (K_Au * H ^ 3) * M :=
          Nat.mul_le_mul hAu (le_max_left _ _)
        have hp2 : Q_u.natAbs * (shortDoublingPsi a b u v).natAbs ≤ (K_Bu * H ^ 3) * M :=
          Nat.mul_le_mul hBu (le_max_right _ _)
        have hK_le : K_Au + K_Bu ≤ K_dn :=
          le_trans (le_max_right (K_Av + K_Bv) (K_Au + K_Bu)) (Nat.le_succ _)
        have hsum : (K_Au * H ^ 3) * M + (K_Bu * H ^ 3) * M ≤ K_dn * H ^ 3 * M := by
          calc (K_Au * H ^ 3) * M + (K_Bu * H ^ 3) * M
              = (K_Au + K_Bu) * (H ^ 3 * M) := by ring
            _ ≤ K_dn * (H ^ 3 * M) := Nat.mul_le_mul_right _ hK_le
            _ = K_dn * H ^ 3 * M := by ring
        linarith
      have hH7_le : 4 * Δ₀.natAbs * H ^ 7 ≤ K_dn * H ^ 3 * M := by
        have hv_abs : v.natAbs = x.den := Int.natAbs_natCast x.den
        rcases max_choice u.natAbs x.den with hEq | hEq
        · have hH_eq : H = u.natAbs := hEq
          calc 4 * Δ₀.natAbs * H ^ 7 = 4 * Δ₀.natAbs * u.natAbs ^ 7 := by rw [hH_eq]
            _ ≤ K_dn * H ^ 3 * M := hu7_le
        · have hH_eq : H = v.natAbs := hEq.trans hv_abs.symm
          calc 4 * Δ₀.natAbs * H ^ 7 = 4 * Δ₀.natAbs * v.natAbs ^ 7 := by rw [hH_eq]
            _ ≤ K_dn * H ^ 3 * M := hv7_le
      have hH4_mul : (4 * Δ₀.natAbs * H ^ 4) * H ^ 3 ≤ (K_dn * M) * H ^ 3 := by
        calc (4 * Δ₀.natAbs * H ^ 4) * H ^ 3
            = 4 * Δ₀.natAbs * H ^ 7 := by ring
          _ ≤ K_dn * H ^ 3 * M := hH7_le
          _ = (K_dn * M) * H ^ 3 := by ring
      have hH3_pos : 0 < H ^ 3 := pow_pos (ratMultHeight_pos x) 3
      have hH4_M : 4 * Δ₀.natAbs * H ^ 4 ≤ K_dn * M :=
        Nat.le_of_mul_le_mul_right hH4_mul hH3_pos
      have hH4_le : H ^ 4 ≤ K_dn * ratMultHeight x₂ := by
        have hchain : H ^ 4 * (4 * Δ₀.natAbs) ≤ (K_dn * ratMultHeight x₂) * (4 * Δ₀.natAbs) := by
          calc H ^ 4 * (4 * Δ₀.natAbs)
              = 4 * Δ₀.natAbs * H ^ 4 := by ring
            _ ≤ K_dn * M := hH4_M
            _ = K_dn * (ratMultHeight x₂ * g) := by rw [← hM_eq]
            _ = (K_dn * ratMultHeight x₂) * g := by ring
            _ ≤ (K_dn * ratMultHeight x₂) * (4 * Δ₀.natAbs) := Nat.mul_le_mul_left _ hg_le
        exact Nat.le_of_mul_le_mul_right hchain h4Δ_pos
      have hdn_log : 4 * ratLogHeight x - ratLogHeight x₂ ≤ C := by
        have hK_pos : (0 : ℝ) < (K_dn : ℝ) := by
          dsimp [K_dn]; positivity
        have hH_r_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast ratMultHeight_pos x
        have hHx2_r_pos : (0 : ℝ) < (ratMultHeight x₂ : ℝ) := by exact_mod_cast ratMultHeight_pos x₂
        have hlog2 : Real.log ((H : ℝ) ^ 4) ≤ Real.log ((K_dn : ℝ) * (ratMultHeight x₂ : ℝ)) := by
          refine Real.log_le_log (pow_pos hH_r_pos 4) ?_
          exact_mod_cast hH4_le
        rw [Real.log_pow, Real.log_mul hK_pos.ne' hHx2_r_pos.ne'] at hlog2
        have hsub_le : 4 * ratLogHeight x - ratLogHeight x₂ ≤ C_dn := by
          dsimp [C_dn, ratLogHeight, H] at hlog2 ⊢
          linarith
        exact le_trans hsub_le (le_trans (le_max_right C_up C_dn) (le_max_right C_tors _))
      exact abs_sub_le_iff.mpr ⟨hup_log, hdn_log⟩

/-- **Sighted Singular Control (`short_naiveHeight_doubling_unbounded_at_cusp`):**
    When `4 * a ^ 3 + 27 * b ^ 2 = 0` (`a = 0, b = 0`, cuspidal cubic `y² = x³`), `Φ` and `Ψ` share
    an unbounded common factor `u³`: doubling `P_k = ((2k+1)², (2k+1)³)` yields `x(2 P_k) = (2k+1)² / 4`,
    so `|h(2 P_k) - 4 h(P_k)| = 6 log(2k+1) → +∞`! Thus `hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0` is strictly necessary. -/
theorem short_naiveHeight_doubling_unbounded_at_cusp :
    ¬ (∃ C : ℝ, ∀ P : (ReductionOfPoints.short (0 : ℚ) (0 : ℚ)).Point,
      |shortNaiveHeight ((2 : ℕ) • P) - 4 * shortNaiveHeight P| ≤ C) := by
  rintro ⟨C, hC⟩
  let k : ℕ := ⌊Real.exp (max C 0)⌋₊ + 2
  let m : ℕ := 2 * k + 1
  have hm_gt2 : 2 < m := by omega
  have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (by omega : 0 < m)
  let x : ℚ := (m : ℚ) ^ 2
  let y : ℚ := (m : ℚ) ^ 3
  have heq : (ReductionOfPoints.short (0 : ℚ) (0 : ℚ)).Equation x y := by
    rw [equation_short]
    dsimp [x, y]
    ring
  have hns : (ReductionOfPoints.short (0 : ℚ) (0 : ℚ)).Nonsingular x y := by
    rw [WeierstrassCurve.Affine.nonsingular_iff']
    refine ⟨heq, Or.inr ?_⟩
    simp only [ReductionOfPoints.short, zero_mul, add_zero]
    dsimp [y]
    positivity
  let P : (ReductionOfPoints.short (0 : ℚ) (0 : ℚ)).Point := .some x y hns
  have h2y_ne : y + y ≠ 0 := by dsimp [y]; positivity
  have hO : ¬ (x = x ∧ y = (ReductionOfPoints.short (0 : ℚ) (0 : ℚ)).negY x y) := by
    rintro ⟨_, hny⟩
    rw [negY_short] at hny
    have : y = 0 := by linarith
    have : (0 : ℚ) < y := by dsimp [y]; positivity
    linarith
  have h2P_x : shortNaiveHeight ((2 : ℕ) • P) =
      ratLogHeight ((ReductionOfPoints.short (0 : ℚ) (0 : ℚ)).addX x x
        ((ReductionOfPoints.short (0 : ℚ) (0 : ℚ)).slope x x y y)) := by
    dsimp [P]
    rw [two_nsmul, WeierstrassCurve.Affine.Point.add_some hO, shortNaiveHeight_some]
    rfl
  have hy_ne_neg : y ≠ (ReductionOfPoints.short (0 : ℚ) (0 : ℚ)).negY x y := fun hny ↦ hO ⟨rfl, hny⟩
  have hslope : (ReductionOfPoints.short (0 : ℚ) (0 : ℚ)).slope x x y y = (3 : ℚ) / 2 * (m : ℚ) := by
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy_ne_neg, negY_short]
    simp only [ReductionOfPoints.short, zero_mul, mul_zero, add_zero, sub_zero, sub_neg_eq_add]
    dsimp [x, y]
    field_simp [hm_pos.ne']
    ring
  have haddX : (ReductionOfPoints.short (0 : ℚ) (0 : ℚ)).addX x x
      ((ReductionOfPoints.short (0 : ℚ) (0 : ℚ)).slope x x y y) = ((m ^ 2 : ℤ) : ℚ) / 4 := by
    rw [addX_short, hslope]
    dsimp [x]
    push_cast
    ring
  have hcop_m2_4 : Int.gcd (m ^ 2 : ℤ) 4 = 1 := by
    change Nat.gcd (m ^ 2 : ℤ).natAbs (4 : ℤ).natAbs = 1
    have h1 : (m ^ 2 : ℤ).natAbs = m ^ 2 := by simp [Int.natAbs_pow]
    have h4 : (4 : ℤ).natAbs = 2 ^ 2 := rfl
    rw [h1, h4]
    have hcop_m_2 : Nat.Coprime m 2 := by
      rw [Nat.coprime_two_right]
      exact ⟨k, rfl⟩
    exact (hcop_m_2.pow 2 2).gcd_eq_one
  have hH_div4 : ratMultHeight (((m ^ 2 : ℤ) : ℚ) / 4) = m ^ 2 := by
    have heq_gcd := ratMultHeight_div_int_mul_gcd (m ^ 2 : ℤ) 4 (by decide)
    change ratMultHeight (((m ^ 2 : ℤ) : ℚ) / 4) * Int.gcd (m ^ 2 : ℤ) 4 =
      max (m ^ 2 : ℤ).natAbs (4 : ℤ).natAbs at heq_gcd
    rw [hcop_m2_4, mul_one] at heq_gcd
    have hm2_ge4 : 4 ≤ m ^ 2 := by nlinarith
    have hmax : max (m ^ 2 : ℤ).natAbs (4 : ℤ).natAbs = m ^ 2 := by
      have h1 : (m ^ 2 : ℤ).natAbs = m ^ 2 := by simp [Int.natAbs_pow]
      have h4 : (4 : ℤ).natAbs = 4 := rfl
      rw [h1, h4]
      exact max_eq_left hm2_ge4
    exact heq_gcd.trans hmax
  have hH_x : ratMultHeight x = m ^ 2 := by
    have hx_cast : x = ((m ^ 2 : ℤ) : ℚ) := by dsimp [x]; push_cast; rfl
    rw [hx_cast, ratMultHeight_intCast]
    have h1 : (m ^ 2 : ℤ).natAbs = m ^ 2 := by simp [Int.natAbs_pow]
    rw [h1]
    exact max_eq_left (by nlinarith)
  have hlog_eq : shortNaiveHeight ((2 : ℕ) • P) = shortNaiveHeight P := by
    rw [h2P_x, haddX]
    change Real.log (ratMultHeight (((m ^ 2 : ℤ) : ℚ) / 4) : ℝ) = Real.log (ratMultHeight x : ℝ)
    rw [hH_div4, hH_x]
  have hbd := hC P
  rw [hlog_eq] at hbd
  have h3h : 3 * shortNaiveHeight P ≤ C := by
    have hsub : shortNaiveHeight P - 4 * shortNaiveHeight P = -(3 * shortNaiveHeight P) := by ring
    rw [hsub, abs_neg, abs_of_nonneg (mul_nonneg (by norm_num) (shortNaiveHeight_nonneg P))] at hbd
    exact hbd
  have hexp_lt : Real.exp (max C 0) < (m : ℝ) := by
    have hfl : Real.exp (max C 0) < (⌊Real.exp (max C 0)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hm_gt : (⌊Real.exp (max C 0)⌋₊ : ℝ) + 1 < (m : ℝ) := by
      exact_mod_cast (by omega : ⌊Real.exp (max C 0)⌋₊ + 1 < 2 * (⌊Real.exp (max C 0)⌋₊ + 2) + 1)
    linarith
  have hlog_gt : max C 0 < Real.log (m : ℝ) := by
    rw [← Real.log_exp (max C 0)]
    exact Real.log_lt_log (Real.exp_pos _) hexp_lt
  have hm_le_m2 : (m : ℝ) ≤ ((m ^ 2 : ℕ) : ℝ) := by exact_mod_cast (by nlinarith : m ≤ m ^ 2)
  have hP_ge : Real.log (m : ℝ) ≤ shortNaiveHeight P := by
    dsimp [P, shortNaiveHeight, ratLogHeight]
    rw [hH_x]
    exact Real.log_le_log (by exact_mod_cast (by omega : 0 < m)) hm_le_m2
  have hC_le : C ≤ max C 0 := le_max_left C 0
  have hP_nn : 0 ≤ shortNaiveHeight P := shortNaiveHeight_nonneg P
  linarith

/-! ## Section 3. Exact Néron–Tate Parallelogram Law, Bilinear Pairing, Torsion Kernel, & Regulator -/

/-- When `h 0 = 0`, `neronTateHeight h 0 = 0` directly from the telescoping series. -/
theorem neronTateHeight_zero_of_map_zero {P : Type*} [AddCommGroup P] {h : P → ℝ} (h0 : h 0 = 0) :
    neronTateHeight h 0 = 0 := by
  have hseq : ∀ k : ℕ, tateHeightSeq h 0 k = 0 := fun k ↦ by
    simp [tateHeightSeq, h0]
  have hstep : ∀ k : ℕ, tateHeightStep h 0 k = 0 := fun k ↦ by
    simp [tateHeightStep, hseq]
  simp [neronTateHeight, h0, hstep]

/-- Under bounded doubling defect, `neronTateHeight h 0 = 0` unconditionally (`ĥ(0) = 4 ĥ(0)`). -/
theorem neronTateHeight_zero {P : Type*} [AddCommGroup P] (h : P → ℝ) {C_dbl : ℝ}
    (hbdd : ∀ x : P, |h ((2 : ℕ) • x) - 4 * h x| ≤ C_dbl) :
    neronTateHeight h 0 = 0 := by
  have hC : 0 ≤ C_dbl := (abs_nonneg _).trans (hbdd 0)
  have h2 := (neronTateHeight_properties h hC hbdd 0).2.1
  rw [nsmul_zero] at h2
  linarith

/-- If `h` is even (`h (-x) = h x`), then `neronTateHeight h (-x) = neronTateHeight h x`. -/
theorem neronTateHeight_neg {P : Type*} [AddCommGroup P] (h : P → ℝ)
    (h_even : ∀ x : P, h (-x) = h x) (x : P) :
    neronTateHeight h (-x) = neronTateHeight h x := by
  have hseq : ∀ k : ℕ, tateHeightSeq h (-x) k = tateHeightSeq h x k := fun k ↦ by
    unfold tateHeightSeq
    rw [smul_neg, h_even]
  have hstep : tateHeightStep h (-x) = tateHeightStep h x := by
    ext k
    unfold tateHeightStep
    rw [hseq, hseq]
  unfold neronTateHeight
  rw [h_even, hstep]

/-- If `h` already satisfies exact quadratic doubling `h (2 • x) = 4 * h x`, then
    `neronTateHeight h x = h x`. -/
theorem neronTateHeight_eq_self_of_quadratic {P : Type*} [AddCommGroup P] (h : P → ℝ)
    (hquad : ∀ x : P, h ((2 : ℕ) • x) = 4 * h x) (x : P) :
    neronTateHeight h x = h x := by
  have hstep : ∀ k : ℕ, tateHeightStep h x k = 0 := by
    intro k
    unfold tateHeightStep tateHeightSeq
    have hnsmul : (2 ^ (k + 1)) • x = (2 : ℕ) • ((2 ^ k) • x) := by
      rw [pow_succ, mul_nsmul]
    rw [hnsmul, hquad, pow_succ']
    ring
  simp [neronTateHeight, hstep]

/-- **Exact Néron–Tate Parallelogram Law (`neronTateHeight_parallelogram`):**
    If `h : P → ℝ` has bounded doubling defect `C_dbl` and bounded parallelogram defect `C_par`,
    then `neronTateHeight h` satisfies the exact parallelogram identity with ZERO error! -/
theorem neronTateHeight_parallelogram {P : Type*} [AddCommGroup P] (h : P → ℝ)
    {C_dbl C_par : ℝ}
    (hbdd : ∀ z : P, |h ((2 : ℕ) • z) - 4 * h z| ≤ C_dbl)
    (hpar : ∀ u v : P, |h (u + v) + h (u - v) - 2 * h u - 2 * h v| ≤ C_par)
    (x y : P) :
    neronTateHeight h (x + y) + neronTateHeight h (x - y) =
      2 * neronTateHeight h x + 2 * neronTateHeight h y := by
  have hC_dbl : 0 ≤ C_dbl := (abs_nonneg _).trans (hbdd 0)
  have ht_add := (neronTateHeight_properties h hC_dbl hbdd (x + y)).1
  have ht_sub := (neronTateHeight_properties h hC_dbl hbdd (x - y)).1
  have ht_x := (neronTateHeight_properties h hC_dbl hbdd x).1
  have ht_y := (neronTateHeight_properties h hC_dbl hbdd y).1
  let D : ℕ → ℝ := fun k ↦
    tateHeightSeq h (x + y) k + tateHeightSeq h (x - y) k -
      2 * tateHeightSeq h x k - 2 * tateHeightSeq h y k
  have ht_D : Tendsto D atTop (𝓝 (neronTateHeight h (x + y) + neronTateHeight h (x - y) -
      2 * neronTateHeight h x - 2 * neronTateHeight h y)) :=
    ((ht_add.add ht_sub).sub (ht_x.const_mul 2)).sub (ht_y.const_mul 2)
  have hD_norm : ∀ k : ℕ, ‖D k‖ ≤ (1 / 4 : ℝ) ^ k * C_par := by
    intro k
    rw [Real.norm_eq_abs]
    dsimp [D, tateHeightSeq]
    rw [nsmul_add, nsmul_sub]
    have hrew : (1 / 4 : ℝ) ^ k * h ((2 ^ k) • x + (2 ^ k) • y) +
        (1 / 4 : ℝ) ^ k * h ((2 ^ k) • x - (2 ^ k) • y) -
        2 * ((1 / 4 : ℝ) ^ k * h ((2 ^ k) • x)) -
        2 * ((1 / 4 : ℝ) ^ k * h ((2 ^ k) • y)) =
        (1 / 4 : ℝ) ^ k * (h ((2 ^ k) • x + (2 ^ k) • y) + h ((2 ^ k) • x - (2 ^ k) • y) -
          2 * h ((2 ^ k) • x) - 2 * h ((2 ^ k) • y)) := by ring
    rw [hrew, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hpar ((2 ^ k) • x) ((2 ^ k) • y)) (by positivity)
  have ht_zero_bound : Tendsto (fun k : ℕ ↦ (1 / 4 : ℝ) ^ k * C_par) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
        (by norm_num : (1 / 4 : ℝ) < 1)).mul_const C_par
  have ht_D_zero : Tendsto D atTop (𝓝 0) :=
    squeeze_zero_norm hD_norm ht_zero_bound
  have heq : neronTateHeight h (x + y) + neronTateHeight h (x - y) -
      2 * neronTateHeight h x - 2 * neronTateHeight h y = 0 :=
    tendsto_nhds_unique ht_D ht_D_zero
  linarith

/-- Evenness of `neronTateHeight` deduced directly from bounded doubling + parallelogram defect. -/
theorem neronTateHeight_neg_of_parallelogram {P : Type*} [AddCommGroup P] (h : P → ℝ)
    {C_dbl C_par : ℝ}
    (hbdd : ∀ z : P, |h ((2 : ℕ) • z) - 4 * h z| ≤ C_dbl)
    (hpar : ∀ u v : P, |h (u + v) + h (u - v) - 2 * h u - 2 * h v| ≤ C_par)
    (x : P) :
    neronTateHeight h (-x) = neronTateHeight h x := by
  have hp := neronTateHeight_parallelogram h hbdd hpar 0 x
  have h0 := neronTateHeight_zero h hbdd
  rw [zero_add, zero_sub, h0] at hp
  linarith

/-- Exact `ℕ`-quadratic scaling `neronTateHeight h (n • x) = n² * neronTateHeight h x`. -/
theorem neronTateHeight_nsmul {P : Type*} [AddCommGroup P] (h : P → ℝ)
    {C_dbl C_par : ℝ}
    (hbdd : ∀ z : P, |h ((2 : ℕ) • z) - 4 * h z| ≤ C_dbl)
    (hpar : ∀ u v : P, |h (u + v) + h (u - v) - 2 * h u - 2 * h v| ≤ C_par)
    (n : ℕ) (x : P) :
    neronTateHeight h (n • x) = (n : ℝ) ^ 2 * neronTateHeight h x := by
  suffices hpair : ∀ k : ℕ,
      neronTateHeight h (k • x) = (k : ℝ) ^ 2 * neronTateHeight h x ∧
      neronTateHeight h ((k + 1) • x) = ((k + 1 : ℕ) : ℝ) ^ 2 * neronTateHeight h x from
    (hpair n).1
  intro k
  induction k with
  | zero =>
    refine ⟨?_, ?_⟩
    · rw [zero_nsmul, neronTateHeight_zero h hbdd]
      norm_num
    · simp
  | succ m ih =>
    refine ⟨ih.2, ?_⟩
    have hp := neronTateHeight_parallelogram h hbdd hpar ((m + 1) • x) x
    have hadd : (m + 1) • x + x = (m + 1 + 1) • x := (succ_nsmul x (m + 1)).symm
    have hsub : (m + 1) • x - x = m • x := by
      rw [succ_nsmul, add_sub_cancel_right]
    rw [hadd, hsub, ih.1, ih.2] at hp
    push_cast at hp ⊢
    linarith

/-- **Exact `ℤ`-Quadratic Homogeneity (`neronTateHeight_zsmul`):**
    For all `m : ℤ`, `neronTateHeight h (m • x) = (m : ℝ) ^ 2 * neronTateHeight h x`. -/
theorem neronTateHeight_zsmul {P : Type*} [AddCommGroup P] (h : P → ℝ)
    {C_dbl C_par : ℝ}
    (hbdd : ∀ z : P, |h ((2 : ℕ) • z) - 4 * h z| ≤ C_dbl)
    (hpar : ∀ u v : P, |h (u + v) + h (u - v) - 2 * h u - 2 * h v| ≤ C_par)
    (m : ℤ) (x : P) :
    neronTateHeight h (m • x) = (m : ℝ) ^ 2 * neronTateHeight h x := by
  obtain ⟨k, rfl | rfl⟩ : ∃ k : ℕ, m = (k : ℤ) ∨ m = -(k : ℤ) := ⟨m.natAbs, Int.natAbs_eq m⟩
  · rw [natCast_zsmul, neronTateHeight_nsmul h hbdd hpar k x, Int.cast_natCast]
  · rw [neg_zsmul, neronTateHeight_neg_of_parallelogram h hbdd hpar, natCast_zsmul,
      neronTateHeight_nsmul h hbdd hpar k x, Int.cast_neg, Int.cast_natCast]
    ring

/-- Symmetric Néron–Tate canonical height pairing `<x, y> = (ĥ(x + y) - ĥ(x) - ĥ(y)) / 2`. -/
noncomputable def neronTatePairing {P : Type*} [AddCommGroup P] (h : P → ℝ) (x y : P) : ℝ :=
  (neronTateHeight h (x + y) - neronTateHeight h x - neronTateHeight h y) / 2

theorem neronTatePairing_symm {P : Type*} [AddCommGroup P] (h : P → ℝ) (x y : P) :
    neronTatePairing h x y = neronTatePairing h y x := by
  unfold neronTatePairing
  rw [add_comm x y]
  ring

theorem neronTatePairing_self {P : Type*} [AddCommGroup P] (h : P → ℝ) {C_dbl : ℝ}
    (hbdd : ∀ z : P, |h ((2 : ℕ) • z) - 4 * h z| ≤ C_dbl) (x : P) :
    neronTatePairing h x x = neronTateHeight h x := by
  have hC : 0 ≤ C_dbl := (abs_nonneg _).trans (hbdd 0)
  have h2 := (neronTateHeight_properties h hC hbdd x).2.1
  unfold neronTatePairing
  rw [← two_nsmul, h2]
  ring

/-- **Jordan–von Neumann Additivity of `neronTatePairing` (`neronTatePairing_add_left`):**
    `<x + y, z> = <x, z> + <y, z>`. -/
theorem neronTatePairing_add_left {P : Type*} [AddCommGroup P] (h : P → ℝ)
    {C_dbl C_par : ℝ}
    (hbdd : ∀ w : P, |h ((2 : ℕ) • w) - 4 * h w| ≤ C_dbl)
    (hpar : ∀ u v : P, |h (u + v) + h (u - v) - 2 * h u - 2 * h v| ≤ C_par)
    (x y z : P) :
    neronTatePairing h (x + y) z = neronTatePairing h x z + neronTatePairing h y z := by
  have e1 := neronTateHeight_parallelogram h hbdd hpar (x + z) y
  have e2 := neronTateHeight_parallelogram h hbdd hpar (y + z) x
  have e3 := neronTateHeight_parallelogram h hbdd hpar z (x - y)
  have e4 := neronTateHeight_parallelogram h hbdd hpar x y
  have g1 : x + z + y = x + y + z := by abel
  have g2 : y + z + x = x + y + z := by abel
  have g3 : z + (x - y) = x + z - y := by abel
  have g4 : z - (x - y) = y + z - x := by abel
  rw [g1] at e1
  rw [g2] at e2
  rw [g3, g4] at e3
  unfold neronTatePairing
  linarith

theorem neronTatePairing_add_right {P : Type*} [AddCommGroup P] (h : P → ℝ)
    {C_dbl C_par : ℝ}
    (hbdd : ∀ w : P, |h ((2 : ℕ) • w) - 4 * h w| ≤ C_dbl)
    (hpar : ∀ u v : P, |h (u + v) + h (u - v) - 2 * h u - 2 * h v| ≤ C_par)
    (x y z : P) :
    neronTatePairing h x (y + z) = neronTatePairing h x y + neronTatePairing h x z := by
  rw [neronTatePairing_symm h x (y + z), neronTatePairing_add_left h hbdd hpar y z x,
    neronTatePairing_symm h y x, neronTatePairing_symm h z x]

/-- Bundled left-argument `AddMonoidHom` `x ↦ neronTatePairing h x z`. -/
noncomputable def neronTatePairingLeftHom {P : Type*} [AddCommGroup P] (h : P → ℝ)
    {C_dbl C_par : ℝ}
    (hbdd : ∀ w : P, |h ((2 : ℕ) • w) - 4 * h w| ≤ C_dbl)
    (hpar : ∀ u v : P, |h (u + v) + h (u - v) - 2 * h u - 2 * h v| ≤ C_par)
    (z : P) : P →+ ℝ where
  toFun x := neronTatePairing h x z
  map_zero' := by
    unfold neronTatePairing
    rw [zero_add, neronTateHeight_zero h hbdd]
    ring
  map_add' x y := neronTatePairing_add_left h hbdd hpar x y z

theorem neronTatePairing_zero_left {P : Type*} [AddCommGroup P] (h : P → ℝ) {C_dbl : ℝ}
    (hbdd : ∀ w : P, |h ((2 : ℕ) • w) - 4 * h w| ≤ C_dbl) (y : P) :
    neronTatePairing h 0 y = 0 := by
  unfold neronTatePairing
  rw [zero_add, neronTateHeight_zero h hbdd]
  ring

theorem neronTatePairing_zero_right {P : Type*} [AddCommGroup P] (h : P → ℝ) {C_dbl : ℝ}
    (hbdd : ∀ w : P, |h ((2 : ℕ) • w) - 4 * h w| ≤ C_dbl) (x : P) :
    neronTatePairing h x 0 = 0 := by
  rw [neronTatePairing_symm, neronTatePairing_zero_left h hbdd x]

/-- **`ℤ`-Linearity of `neronTatePairing` (`neronTatePairing_zsmul_left`):**
    `<m • x, y> = (m : ℝ) * <x, y>`. -/
theorem neronTatePairing_zsmul_left {P : Type*} [AddCommGroup P] (h : P → ℝ)
    {C_dbl C_par : ℝ}
    (hbdd : ∀ w : P, |h ((2 : ℕ) • w) - 4 * h w| ≤ C_dbl)
    (hpar : ∀ u v : P, |h (u + v) + h (u - v) - 2 * h u - 2 * h v| ≤ C_par)
    (m : ℤ) (x y : P) :
    neronTatePairing h (m • x) y = (m : ℝ) * neronTatePairing h x y := by
  have hmap := map_zsmul (neronTatePairingLeftHom h hbdd hpar y) m x
  simpa [neronTatePairingLeftHom, zsmul_eq_mul] using hmap

theorem neronTatePairing_zsmul_right {P : Type*} [AddCommGroup P] (h : P → ℝ)
    {C_dbl C_par : ℝ}
    (hbdd : ∀ w : P, |h ((2 : ℕ) • w) - 4 * h w| ≤ C_dbl)
    (hpar : ∀ u v : P, |h (u + v) + h (u - v) - 2 * h u - 2 * h v| ≤ C_par)
    (m : ℤ) (x y : P) :
    neronTatePairing h x (m • y) = (m : ℝ) * neronTatePairing h x y := by
  rw [neronTatePairing_symm h x (m • y), neronTatePairing_zsmul_left h hbdd hpar m y x,
    neronTatePairing_symm h y x]

theorem neronTatePairing_sum_left {P : Type*} [AddCommGroup P] (h : P → ℝ)
    {C_dbl C_par : ℝ}
    (hbdd : ∀ w : P, |h ((2 : ℕ) • w) - 4 * h w| ≤ C_dbl)
    (hpar : ∀ u v : P, |h (u + v) + h (u - v) - 2 * h u - 2 * h v| ≤ C_par)
    {ι : Type*} (s : Finset ι) (f : ι → P) (y : P) :
    neronTatePairing h (∑ i ∈ s, f i) y = ∑ i ∈ s, neronTatePairing h (f i) y :=
  map_sum (neronTatePairingLeftHom h hbdd hpar y) f s

theorem neronTatePairing_sum_right {P : Type*} [AddCommGroup P] (h : P → ℝ)
    {C_dbl C_par : ℝ}
    (hbdd : ∀ w : P, |h ((2 : ℕ) • w) - 4 * h w| ≤ C_dbl)
    (hpar : ∀ u v : P, |h (u + v) + h (u - v) - 2 * h u - 2 * h v| ≤ C_par)
    {ι : Type*} (s : Finset ι) (x : P) (f : ι → P) :
    neronTatePairing h x (∑ i ∈ s, f i) = ∑ i ∈ s, neronTatePairing h x (f i) := by
  rw [neronTatePairing_symm h x _, neronTatePairing_sum_left h hbdd hpar s f x]
  exact Finset.sum_congr rfl fun i _ ↦ neronTatePairing_symm h (f i) x

/-- Nonnegativity of `neronTateHeight` when `0 ≤ h`. -/
theorem neronTateHeight_nonneg {P : Type*} [AddCommGroup P] (h : P → ℝ) {C_dbl : ℝ}
    (hbdd : ∀ z : P, |h ((2 : ℕ) • z) - 4 * h z| ≤ C_dbl)
    (h_nonneg : ∀ z : P, 0 ≤ h z) (x : P) :
    0 ≤ neronTateHeight h x := by
  have hC : 0 ≤ C_dbl := (abs_nonneg _).trans (hbdd 0)
  have ht := (neronTateHeight_properties h hC hbdd x).1
  refine ge_of_tendsto' ht fun k ↦ ?_
  unfold tateHeightSeq
  exact mul_nonneg (by positivity) (h_nonneg _)

/-- **Exact Northcott Torsion Characterization (`neronTateHeight_eq_zero_iff_torsion`):**
    If `h : P → ℝ` is nonnegative, has bounded doubling defect, and satisfies the Northcott
    finiteness property `∀ B, { z : P | h z ≤ B }.Finite`, then:
    1. `0 ≤ neronTateHeight h x`;
    2. `neronTateHeight h x = 0 ↔ ∃ n : ℕ, 0 < n ∧ n • x = 0`! -/
theorem neronTateHeight_eq_zero_iff_torsion {P : Type*} [AddCommGroup P] (h : P → ℝ)
    {C_dbl : ℝ}
    (hbdd : ∀ z : P, |h ((2 : ℕ) • z) - 4 * h z| ≤ C_dbl)
    (h_nonneg : ∀ z : P, 0 ≤ h z)
    (h_northcott : ∀ B : ℝ, { z : P | h z ≤ B }.Finite) (x : P) :
    0 ≤ neronTateHeight h x ∧
      (neronTateHeight h x = 0 ↔ ∃ n : ℕ, 0 < n ∧ n • x = 0) := by
  have hC : 0 ≤ C_dbl := (abs_nonneg _).trans (hbdd 0)
  refine ⟨neronTateHeight_nonneg h hbdd h_nonneg x, ⟨fun hzero ↦ ?_, fun htors ↦ ?_⟩⟩
  · have hdyad_zero : ∀ k : ℕ, neronTateHeight h ((2 ^ k) • x) = 0 := by
      intro k
      induction k with
      | zero => simpa using hzero
      | succ m ih =>
        have hmul : (2 ^ (m + 1)) • x = (2 : ℕ) • ((2 ^ m) • x) := by
          rw [pow_succ, mul_nsmul]
        rw [hmul, (neronTateHeight_properties h hC hbdd ((2 ^ m) • x)).2.1, ih, mul_zero]
    let S : Set P := { z : P | h z ≤ C_dbl / 3 }
    have hS_fin : S.Finite := h_northcott (C_dbl / 3)
    haveI : Finite S := hS_fin.to_subtype
    have hmem : ∀ k : ℕ, (2 ^ k) • x ∈ S := by
      intro k
      have hdiff := (neronTateHeight_properties h hC hbdd ((2 ^ k) • x)).2.2
      rw [hdyad_zero k, zero_sub, abs_neg, abs_of_nonneg (h_nonneg _)] at hdiff
      exact hdiff
    let orb : ℕ → S := fun k ↦ ⟨(2 ^ k) • x, hmem k⟩
    have hnot_inj : ¬ Function.Injective orb := not_injective_infinite_finite orb
    obtain ⟨i, j, hij_eq_sub, hij_ne⟩ : ∃ i j : ℕ, orb i = orb j ∧ i ≠ j := by
      by_contra hno
      apply hnot_inj
      intro i j hij
      by_contra hne
      exact hno ⟨i, j, hij, hne⟩
    have hij_eq : (2 ^ i) • x = (2 ^ j) • x := congrArg Subtype.val hij_eq_sub
    rcases lt_or_gt_of_ne hij_ne with hlt | hgt
    · have hpow_lt : 2 ^ i < 2 ^ j := Nat.pow_lt_pow_right (by decide : 1 < 2) hlt
      refine ⟨2 ^ j - 2 ^ i, Nat.sub_pos_of_lt hpow_lt, ?_⟩
      apply add_right_cancel (b := (2 ^ i) • x)
      rw [← add_nsmul, Nat.sub_add_cancel (le_of_lt hpow_lt), zero_add]
      exact hij_eq.symm
    · have hpow_lt : 2 ^ j < 2 ^ i := Nat.pow_lt_pow_right (by decide : 1 < 2) hgt
      refine ⟨2 ^ i - 2 ^ j, Nat.sub_pos_of_lt hpow_lt, ?_⟩
      apply add_right_cancel (b := (2 ^ j) • x)
      rw [← add_nsmul, Nat.sub_add_cancel (le_of_lt hpow_lt), zero_add]
      exact hij_eq
  · obtain ⟨n, hn_pos, hnx⟩ := htors
    let vals : Finset ℝ := (Finset.range n).image (fun r : ℕ ↦ h (r • x))
    have hvals_ne : vals.Nonempty := by
      refine Finset.Nonempty.image ?_ _
      exact ⟨0, Finset.mem_range.mpr hn_pos⟩
    let M : ℝ := vals.max' hvals_ne
    have hmod_eq : ∀ m : ℕ, m • x = (m % n) • x := by
      intro m
      conv_lhs => rw [← Nat.div_add_mod m n]
      rw [add_nsmul, mul_nsmul, hnx, nsmul_zero, zero_add]
    have hseq_bd : ∀ k : ℕ, ‖tateHeightSeq h x k‖ ≤ (1 / 4 : ℝ) ^ k * M := by
      intro k
      unfold tateHeightSeq
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (h_nonneg _))]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [hmod_eq (2 ^ k)]
      have hmem_v : h (((2 ^ k) % n) • x) ∈ vals :=
        Finset.mem_image.mpr ⟨(2 ^ k) % n, Finset.mem_range.mpr (Nat.mod_lt _ hn_pos), rfl⟩
      exact vals.le_max' _ hmem_v
    have ht_zero_bd : Tendsto (fun k : ℕ ↦ (1 / 4 : ℝ) ^ k * M) atTop (𝓝 0) := by
      simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
          (by norm_num : (1 / 4 : ℝ) < 1)).mul_const M
    have ht0 : Tendsto (tateHeightSeq h x) atTop (𝓝 0) :=
      squeeze_zero_norm hseq_bd ht_zero_bd
    exact tendsto_nhds_unique (neronTateHeight_properties h hC hbdd x).1 ht0

/-- **Unconditional Short-Curve Canonical Height Torsion Theorem
    (`shortCanonicalHeight_nonneg_and_eq_zero_iff_torsion`):**
    Welds `northcott_finite_shortNaiveHeight` + `short_naiveHeight_doubling_bound` +
    `neronTateHeight_eq_zero_iff_torsion` into a zero-assumption curve theorem on
    `y² = x³ + ax + b` (`4a³ + 27b² ≠ 0`)! -/
theorem shortCanonicalHeight_nonneg_and_eq_zero_iff_torsion {a b : ℤ}
    (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (P : (ReductionOfPoints.short (a : ℚ) (b : ℚ)).Point) :
    0 ≤ neronTateHeight shortNaiveHeight P ∧
      (neronTateHeight shortNaiveHeight P = 0 ↔ ∃ n : ℕ, 0 < n ∧ n • P = 0) := by
  obtain ⟨C, _, hbdd⟩ := short_naiveHeight_doubling_bound a b hΔ
  exact neronTateHeight_eq_zero_iff_torsion shortNaiveHeight hbdd
    shortNaiveHeight_nonneg (northcott_finite_shortNaiveHeight (a : ℚ) (b : ℚ)) P

/-! ## Section 4. Elliptic Regulator Gram Matrix, Sublattice Index-Square Scaling, & Rank-2 Positivity -/

/-- Elliptic regulator Gram matrix `G_{i, j} = <B_i, B_j>`. -/
noncomputable def regulatorGramMatrix {P : Type*} [AddCommGroup P] (h : P → ℝ) {r : ℕ}
    (B : Fin r → P) : Matrix (Fin r) (Fin r) ℝ :=
  fun i j ↦ neronTatePairing h (B i) (B j)

/-- Elliptic regulator `Reg(B) = det (<B_i, B_j>)_{i, j < r}`. -/
noncomputable def ellipticRegulator {P : Type*} [AddCommGroup P] (h : P → ℝ) {r : ℕ}
    (B : Fin r → P) : ℝ :=
  (regulatorGramMatrix h B).det

theorem regulatorGramMatrix_isSymm {P : Type*} [AddCommGroup P] (h : P → ℝ) {r : ℕ}
    (B : Fin r → P) : (regulatorGramMatrix h B).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ neronTatePairing_symm h (B j) (B i)

/-- **Change-of-Basis Congruence (`regulatorGramMatrix_change_of_basis`):**
    Under an integer matrix `A : Matrix (Fin r) (Fin r) ℤ`, the Gram matrix transforms by
    `G(A · B) = A_ℝ · G(B) · A_ℝᵀ`. -/
theorem regulatorGramMatrix_change_of_basis {P : Type*} [AddCommGroup P] (h : P → ℝ)
    {C_dbl C_par : ℝ}
    (hbdd : ∀ w : P, |h ((2 : ℕ) • w) - 4 * h w| ≤ C_dbl)
    (hpar : ∀ u v : P, |h (u + v) + h (u - v) - 2 * h u - 2 * h v| ≤ C_par)
    {r : ℕ} (B : Fin r → P) (A : Matrix (Fin r) (Fin r) ℤ) :
    regulatorGramMatrix h (fun i ↦ ∑ j : Fin r, A i j • B j) =
      A.map Int.cast * regulatorGramMatrix h B * (A.map Int.cast).transpose := by
  ext i k
  simp only [regulatorGramMatrix, Matrix.mul_apply, Matrix.map_apply, Matrix.transpose_apply]
  rw [neronTatePairing_sum_left h hbdd hpar Finset.univ (fun j ↦ A i j • B j)]
  have h1 : (∑ j : Fin r, neronTatePairing h (A i j • B j) (∑ l : Fin r, A k l • B l)) =
      ∑ j : Fin r, ∑ l : Fin r,
        (A i j : ℝ) * neronTatePairing h (B j) (B l) * (A k l : ℝ) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [neronTatePairing_zsmul_left h hbdd hpar (A i j) (B j) _,
      neronTatePairing_sum_right h hbdd hpar Finset.univ (B j) (fun l ↦ A k l • B l),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [neronTatePairing_zsmul_right h hbdd hpar (A k l) (B j) (B l)]
    ring
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.sum_mul]

/-- **Sublattice Index-Square Scaling (`ellipticRegulator_sublattice_index_sq`):**
    For any `A : Matrix (Fin r) (Fin r) ℤ`,
    `ellipticRegulator h (fun i ↦ ∑ j, A i j • B j) = (A.det : ℝ) ^ 2 * ellipticRegulator h B`. -/
theorem ellipticRegulator_sublattice_index_sq {P : Type*} [AddCommGroup P] (h : P → ℝ)
    {C_dbl C_par : ℝ}
    (hbdd : ∀ w : P, |h ((2 : ℕ) • w) - 4 * h w| ≤ C_dbl)
    (hpar : ∀ u v : P, |h (u + v) + h (u - v) - 2 * h u - 2 * h v| ≤ C_par)
    {r : ℕ} (B : Fin r → P) (A : Matrix (Fin r) (Fin r) ℤ) :
    ellipticRegulator h (fun i ↦ ∑ j : Fin r, A i j • B j) =
      (A.det : ℝ) ^ 2 * ellipticRegulator h B := by
  unfold ellipticRegulator
  rw [regulatorGramMatrix_change_of_basis h hbdd hpar B A, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose]
  have hdet_cast : (A.map Int.cast : Matrix (Fin r) (Fin r) ℝ).det = (A.det : ℝ) := by
    have hmap : A.map Int.cast = (Int.castRingHom ℝ).mapMatrix A := by
      ext i j; rfl
    rw [hmap, ← RingHom.map_det (Int.castRingHom ℝ) A]
    rfl
  rw [hdet_cast]
  ring

/-- **`GL_r(ℤ)` Basis Invariance (`ellipticRegulator_inv_of_det_pm_one`):**
    Whenever `A.det ^ 2 = 1` (`A ∈ GL_r(ℤ)`), `ellipticRegulator` is strictly invariant! -/
theorem ellipticRegulator_inv_of_det_pm_one {P : Type*} [AddCommGroup P] (h : P → ℝ)
    {C_dbl C_par : ℝ}
    (hbdd : ∀ w : P, |h ((2 : ℕ) • w) - 4 * h w| ≤ C_dbl)
    (hpar : ∀ u v : P, |h (u + v) + h (u - v) - 2 * h u - 2 * h v| ≤ C_par)
    {r : ℕ} (B : Fin r → P) (A : Matrix (Fin r) (Fin r) ℤ) (hdet : A.det ^ 2 = 1) :
    ellipticRegulator h (fun i ↦ ∑ j : Fin r, A i j • B j) = ellipticRegulator h B := by
  rw [ellipticRegulator_sublattice_index_sq h hbdd hpar B A]
  have h1 : (A.det : ℝ) ^ 2 = 1 := by exact_mod_cast hdet
  rw [h1, one_mul]

/-- Rank-0 regulator convention `Reg(∅) = 1`. -/
@[simp]
theorem ellipticRegulator_rank_zero {P : Type*} [AddCommGroup P] (h : P → ℝ)
    (B : Fin 0 → P) : ellipticRegulator h B = 1 :=
  Matrix.det_fin_zero

/-- Rank-1 regulator `Reg([B₀]) = ĥ(B₀)` (matching Gross–Zagier `r = 1`). -/
theorem ellipticRegulator_rank_one {P : Type*} [AddCommGroup P] (h : P → ℝ) {C_dbl : ℝ}
    (hbdd : ∀ z : P, |h ((2 : ℕ) • z) - 4 * h z| ≤ C_dbl)
    (B : Fin 1 → P) : ellipticRegulator h B = neronTateHeight h (B 0) := by
  unfold ellipticRegulator
  rw [Matrix.det_fin_one]
  simp only [regulatorGramMatrix, neronTatePairing_self h hbdd (B 0)]

/-- **Rank-2 Regulator Cauchy–Schwarz Formula & Strict Positivity (`ellipticRegulator_rank_two_eq`):**
    1. `ellipticRegulator h B = ĥ(B 0) * ĥ(B 1) - <B 0, B 1> ^ 2`;
    2. Whenever the Gram quadratic form `<·, ·>` is positive-definite on `ℝ²` (`span_ℝ {B 0, B 1}`),
       `0 < ellipticRegulator h B`! -/
theorem ellipticRegulator_rank_two_eq {P : Type*} [AddCommGroup P] (h : P → ℝ) {C_dbl : ℝ}
    (hbdd : ∀ z : P, |h ((2 : ℕ) • z) - 4 * h z| ≤ C_dbl)
    (B : Fin 2 → P) :
    ellipticRegulator h B =
      neronTateHeight h (B 0) * neronTateHeight h (B 1) -
        neronTatePairing h (B 0) (B 1) ^ 2 ∧
    ((∀ c : Fin 2 → ℝ, c ≠ 0 →
        0 < ∑ i : Fin 2, ∑ j : Fin 2, c i * c j * regulatorGramMatrix h B i j) →
      0 < ellipticRegulator h B) := by
  have hformula : ellipticRegulator h B =
      neronTateHeight h (B 0) * neronTateHeight h (B 1) -
        neronTatePairing h (B 0) (B 1) ^ 2 := by
    unfold ellipticRegulator
    rw [Matrix.det_fin_two]
    simp only [regulatorGramMatrix, neronTatePairing_self h hbdd (B 0),
      neronTatePairing_self h hbdd (B 1), neronTatePairing_symm h (B 1) (B 0), sq]
  refine ⟨hformula, fun hpd ↦ ?_⟩
  let c0 : Fin 2 → ℝ := ![1, 0]
  have hc0_ne : c0 ≠ 0 := by
    intro hz
    have h1 : c0 0 = 0 := congrFun hz 0
    norm_num [c0] at h1
  have hB0_pos : 0 < neronTateHeight h (B 0) := by
    have hq0 := hpd c0 hc0_ne
    simp only [Fin.sum_univ_two, c0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      regulatorGramMatrix, neronTatePairing_self h hbdd (B 0)] at hq0
    linarith
  let c1 : Fin 2 → ℝ := ![-neronTatePairing h (B 0) (B 1), neronTateHeight h (B 0)]
  have hc1_ne : c1 ≠ 0 := by
    intro hz
    have h1 : c1 1 = 0 := congrFun hz 1
    simp only [c1, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons] at h1
    linarith
  have hqc1 := hpd c1 hc1_ne
  simp only [Fin.sum_univ_two, c1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    regulatorGramMatrix, neronTatePairing_self h hbdd (B 0),
    neronTatePairing_self h hbdd (B 1), neronTatePairing_symm h (B 1) (B 0)] at hqc1
  have hprod_pos : 0 < neronTateHeight h (B 0) * ellipticRegulator h B := by
    rw [hformula]
    linarith
  exact pos_of_mul_pos_right hprod_pos hB0_pos.le

/-- **Sighted `ℤ`-Dependence Kernel Control (`ellipticRegulator_eq_zero_of_z_linear_dep`):**
    If `B : Fin r → P` satisfies a nontrivial `ℤ`-linear relation `∑ j, c j • B j = 0` (`c ≠ 0`),
    then `ellipticRegulator h B = 0` (refusing fake positive regulators on dependent/torsion tuples!). -/
theorem ellipticRegulator_eq_zero_of_z_linear_dep {P : Type*} [AddCommGroup P] (h : P → ℝ)
    {C_dbl C_par : ℝ}
    (hbdd : ∀ w : P, |h ((2 : ℕ) • w) - 4 * h w| ≤ C_dbl)
    (hpar : ∀ u v : P, |h (u + v) + h (u - v) - 2 * h u - 2 * h v| ≤ C_par)
    {r : ℕ} (B : Fin r → P) {c : Fin r → ℤ} (hc : c ≠ 0)
    (hdep : ∑ j : Fin r, c j • B j = 0) :
    ellipticRegulator h B = 0 := by
  unfold ellipticRegulator
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  let v : Fin r → ℝ := fun j ↦ (c j : ℝ)
  have hv_ne : v ≠ 0 := by
    intro hv0
    apply hc
    ext j
    have hj : (c j : ℝ) = 0 := congrFun hv0 j
    exact_mod_cast hj
  refine ⟨v, hv_ne, ?_⟩
  ext i
  simp only [Matrix.mulVec, dotProduct, regulatorGramMatrix, v, Pi.zero_apply]
  have hlin : (∑ j : Fin r, neronTatePairing h (B i) (B j) * (c j : ℝ)) =
      neronTatePairing h (B i) (∑ j : Fin r, c j • B j) := by
    rw [neronTatePairing_sum_right h hbdd hpar Finset.univ (B i) (fun j ↦ c j • B j)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [neronTatePairing_zsmul_right h hbdd hpar (c j) (B i) (B j)]
    ring
  rw [hlin, hdep, neronTatePairing_zero_right h hbdd (B i)]

end Aperanton.NeronTateBilinearRegulator

#print axioms Aperanton.NeronTateBilinearRegulator.ratMultHeight_div_int_mul_gcd
#print axioms Aperanton.NeronTateBilinearRegulator.northcott_finite_weierstrassNaiveHeight
#print axioms Aperanton.NeronTateBilinearRegulator.short_bezout_v_pow_seven
#print axioms Aperanton.NeronTateBilinearRegulator.short_bezout_u_pow_seven
#print axioms Aperanton.NeronTateBilinearRegulator.short_doubling_gcd_dvd_four_disc
#print axioms Aperanton.NeronTateBilinearRegulator.short_naiveHeight_doubling_bound
#print axioms Aperanton.NeronTateBilinearRegulator.short_naiveHeight_doubling_unbounded_at_cusp
#print axioms Aperanton.NeronTateBilinearRegulator.neronTateHeight_parallelogram
#print axioms Aperanton.NeronTateBilinearRegulator.neronTateHeight_zsmul
#print axioms Aperanton.NeronTateBilinearRegulator.neronTatePairing_add_left
#print axioms Aperanton.NeronTateBilinearRegulator.neronTatePairing_zsmul_left
#print axioms Aperanton.NeronTateBilinearRegulator.neronTateHeight_eq_zero_iff_torsion
#print axioms Aperanton.NeronTateBilinearRegulator.shortCanonicalHeight_nonneg_and_eq_zero_iff_torsion
#print axioms Aperanton.NeronTateBilinearRegulator.regulatorGramMatrix_change_of_basis
#print axioms Aperanton.NeronTateBilinearRegulator.ellipticRegulator_sublattice_index_sq
#print axioms Aperanton.NeronTateBilinearRegulator.ellipticRegulator_inv_of_det_pm_one
#print axioms Aperanton.NeronTateBilinearRegulator.ellipticRegulator_rank_zero
#print axioms Aperanton.NeronTateBilinearRegulator.ellipticRegulator_rank_two_eq
#print axioms Aperanton.NeronTateBilinearRegulator.ellipticRegulator_eq_zero_of_z_linear_dep
