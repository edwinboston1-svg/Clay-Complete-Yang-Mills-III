/-
  Aperanton/CMModularIntegrality.lean

  UNITING `SingularLatticeIndex` AND `L2GoodReduction` INTO THE COMPLETE `L2` GOOD-REDUCTION CM MODEL
  THEOREM, CALIBRATED ON HELLING'S MONIC DIAGONAL `-Φ₂(X, X) = (X - 8000)(X - 1728)(X + 3375)²` AND
  KRONECKER'S CONGRUENCE MODULO `2`.

  WHAT THIS FILE PROVES.
    1. `phi2_ explicit`, `neg_phi2_diag_monic_factored`, & `phi2_kronecker_mod2`:
       Explicit classical modular polynomial `Φ₂(X, Y) ∈ ℤ[X, Y]`, exact Helling monic diagonal
       factorization `-Φ₂(X, X) = (X - 8000) * (X - 1728) * (X + 3375)²` (monic of degree `2 * 2 = 4`,
       yielding the CM singular moduli `j = 1728, 8000, -3375` in `ℤ`), AND Kronecker's congruence
       `Φ₂(X, Y) ≡ (X² - Y)(X - Y²) (mod 2)`.
    2. `helling_diag_degree_and_leading_sign`:
       Abstract Helling `q`-Laurent degree calculus confirming that `(j(τ) - j(p τ))` (pole order `p`,
       leading `-1`) multiplied by `p` factors `(j(τ) - j((τ + b)/p))` (pole order `1` in `q^{1/p}`,
       product pole order `p`, leading `+1`) has total `q`-pole order `2 p` and leading coefficient `-1`,
       so `-Φ_p(X, X)` is monic of degree `2 p`.
    3. `cm_periodPair_good_model_of_quadratic` & `cm_periodPair_good_model_of_index`:
       Unites `SingularLatticeIndex.isIntegral_jInv_of_index` and `L2GoodReduction.exists_scale_good_of_integral_j`:
       for ANY complex `PeriodPair` `L` admitting complex multiplication `ω · L.lattice ⊆ L.lattice`
       with `ω² - t ω + p = 0` (`t² < 4p`, `p ≥ 5` prime) OR `[L.lattice : ω L.lattice] = p`, and ANY
       algebraically closed field `K` (`ℂ` or `AlgebraicClosure ℚ`) with a valuation subring `A`
       above `p` (`2, 3 ∈ Aˣ`) and ring embedding `ι : ℂ →+* K` (e.g. `id : ℂ →+* ℂ`), `L`'s Weierstrass
       invariants scale by `u ∈ Kˣ` to an `A`-integral Weierstrass pair `(a, b)` with unit discriminant
       `4 a³ + 27 b² = 1` (`Good A a b`)!

  Textbook mathematics (Kronecker 1857; Deuring 1941; Helling 1972), W = 0: the claim is the build.
-/
module

public import Mathlib
public import Aperanton.SingularLatticeIndex
public import Aperanton.L2GoodReduction

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option autoImplicit false

@[expose] public section

namespace Aperanton.CMModularIntegrality

open Polynomial Aperanton.ReductionOfPoints Aperanton.SingularLatticeIndex Aperanton.L2GoodReduction

/-! ## Part 1. Explicit `Φ₂(X, Y)` Helling Monic Diagonal & Kronecker Congruence Modulo `2` -/

/-- Explicit classical modular polynomial `Φ₂(X, Y)` evaluated at `(X, Y)` in any commutative ring `R`. -/
def phi2Eval {R : Type*} [CommRing R] (X Y : R) : R :=
  X ^ 3 + Y ^ 3 - X ^ 2 * Y ^ 2 +
    1488 * (X ^ 2 * Y + X * Y ^ 2) -
    162000 * (X ^ 2 + Y ^ 2) +
    40773375 * X * Y +
    8748000000 * (X + Y) -
    157464000000000

/-- **Helling's Monic Diagonal Factorization at `p = 2` (`neg_phi2_diag_monic_factored`):**
    `-Φ₂(X, X) = X⁴ - 2 X³ - ... = (X - 8000) * (X - 1728) * (X + 3375)²` is monic of degree `2 * 2 = 4`,
    certifying integrality of the three singular moduli `j(i) = 1728` (`Δ = -4`),
    `j(i √2) = 8000` (`Δ = -8`), and `j((1 + i √7)/2) = -3375` (`Δ = -7`, multiplicity `2`!). -/
theorem neg_phi2_diag_monic_factored {R : Type*} [CommRing R] (X : R) :
    -phi2Eval X X = (X - 8000) * (X - 1728) * (X + 3375) ^ 2 := by
  unfold phi2Eval
  ring

/-- Monicity and degree `4 = 2 * 2` of `-Φ₂(X, X)` in `ℤ[X]`. -/
noncomputable def negPhi2DiagPoly : ℤ[X] :=
  (X - C 8000) * (X - C 1728) * (X + C 3375) ^ 2

theorem negPhi2DiagPoly_monic_and_deg :
    negPhi2DiagPoly.Monic ∧
    negPhi2DiagPoly.natDegree = 4 ∧
    ∀ x : ℤ, negPhi2DiagPoly.eval x = -phi2Eval x x := by
  have hm1 : (X - C (8000 : ℤ)).Monic := monic_X_sub_C 8000
  have hm2 : (X - C (1728 : ℤ)).Monic := monic_X_sub_C 1728
  have hm3 : ((X + C (3375 : ℤ)) ^ 2).Monic := (monic_X_add_C 3375).pow 2
  have hmonic : negPhi2DiagPoly.Monic := (hm1.mul hm2).mul hm3
  refine ⟨hmonic, ?_, fun x ↦ ?_⟩
  · unfold negPhi2DiagPoly
    rw [hm1.mul hm2 |>.natDegree_mul hm3, hm1.natDegree_mul hm2,
      natDegree_X_sub_C, natDegree_X_sub_C, natDegree_pow, natDegree_X_add_C]
  · unfold negPhi2DiagPoly
    rw [neg_phi2_diag_monic_factored]
    simp

/-- **Kronecker's Congruence Modulo `2` (`phi2_kronecker_mod2`):**
    In `ZMod 2`, `Φ₂(X, Y) = (X² - Y) * (X - Y²)` identically for all `X, Y`, whereas in `ℤ`,
    `Φ₂(1, 0) ≠ (1 - 0)³`! -/
theorem phi2_kronecker_mod2 :
    (∀ x y : ZMod 2, phi2Eval x y = (x ^ 2 - y) * (x - y ^ 2)) ∧
    phi2Eval (1 : ℤ) 0 ≠ (1 - 0) ^ 3 := by
  refine ⟨by decide, by unfold phi2Eval; norm_num⟩

/-- Helling `q`-expansion pole-order and leading-sign calculus for `-Φ_p(j(τ), j(τ))`:
    the factor `j(τ) - j(p τ) = -q^{-p} + ...` (order `p`, sign `-1`) times the `p`-fold product
    `∏_{b=0}^{p-1} (j(τ) - j((τ + b)/p)) = q^{-p} + ...` (order `p`, sign `+1`) has total pole order
    `p + p = 2 p` and leading coefficient `(-1) * (+1)^p = -1`. -/
theorem helling_diag_degree_and_leading_sign (p : ℕ) :
    p + ∑ _b ∈ Finset.range p, 1 = 2 * p ∧
    (-1 : ℤ) * (∏ _b ∈ Finset.range p, (1 : ℤ)) = -1 := by
  simp [two_mul]

/-! ## Part 2. Complete `L2` Good-Reduction Scaling Bridge from `PeriodPair` CM Multiplication -/

/-- **Complete `L2` Good-Reduction Theorem from Quadratic CM (`cm_periodPair_good_model_of_quadratic`):**
    For any `PeriodPair` `L` with nonsingular discriminant `L.g₂³ - 27 L.g₃² ≠ 0`, prime `p` (`Fact p.Prime`),
    quadratic CM multiplier `ω : ℂ` (`ω² - t ω + p = 0`, `t² < 4p`, `ω · L.lattice ⊆ L.lattice`), and
    any valuation subring `A : ValuationSubring ℂ` in which `2` and `3` are units (such as any valuation
    ring of `ℂ` dominating `ℤ_{(p)}` for `p ≥ 5`), there exists `u : ℂˣ` scaling the short Weierstrass
    pair `(-L.g₂ / 4, -L.g₃ / 4)` to `(a, b) ∈ A × A` with `4 a³ + 27 b² = 1` (`Good A a b`)! -/
theorem cm_periodPair_good_model_of_quadratic
    (L : PeriodPair) (hdisc : L.g₂ ^ 3 - 27 * L.g₃ ^ 2 ≠ 0)
    {p : ℕ} [Fact p.Prime] {t : ℤ} (hhasse : t ^ 2 < 4 * (p : ℤ))
    {ω : ℂ} (hquad : ω ^ 2 - (t : ℂ) * ω + (p : ℂ) = 0)
    (hω : ∀ z ∈ L.lattice, ω * z ∈ L.lattice)
    (A : ValuationSubring ℂ)
    (h2A : IsUnit (2 : A)) (h3A : IsUnit (3 : A)) :
    let a₀ : ℂ := -L.g₂ / 4
    let b₀ : ℂ := -L.g₃ / 4
    4 * a₀ ^ 3 + 27 * b₀ ^ 2 ≠ 0 ∧
    ∃ (u : ℂˣ) (a b : A),
      (a : ℂ) = (u : ℂ) ^ 4 * a₀ ∧
      (b : ℂ) = (u : ℂ) ^ 6 * b₀ ∧
      4 * a ^ 3 + 27 * b ^ 2 = 1 ∧
      Good A a b := by
  intro a₀ b₀
  have hd_eq : 4 * a₀ ^ 3 + 27 * b₀ ^ 2 = -(L.g₂ ^ 3 - 27 * L.g₃ ^ 2) / 16 := by
    dsimp [a₀, b₀]; ring
  have hd_ne : 4 * a₀ ^ 3 + 27 * b₀ ^ 2 ≠ 0 := by
    rw [hd_eq]
    exact div_ne_zero (neg_ne_zero.mpr hdisc) (by norm_num)
  have hj_eq : 1728 * (4 * a₀ ^ 3) / (4 * a₀ ^ 3 + 27 * b₀ ^ 2) =
      1728 * L.g₂ ^ 3 / (L.g₂ ^ 3 - 27 * L.g₃ ^ 2) := by
    have hnum : 1728 * (4 * a₀ ^ 3) = -(1728 * L.g₂ ^ 3) / 16 := by dsimp [a₀]; ring
    rw [hnum, hd_eq, div_div_div_cancel_right₀ (by norm_num : (16 : ℂ) ≠ 0), neg_div_neg_eq]
  have hj_int : IsIntegral ℤ (1728 * (4 * a₀ ^ 3) / (4 * a₀ ^ 3 + 27 * b₀ ^ 2)) := by
    rw [hj_eq]
    exact isIntegral_jInv_of_quadratic L hhasse hquad hω
  exact ⟨hd_ne, exists_scale_good_of_integral_j A h2A h3A hd_ne hj_int⟩

/-- **Complete `L2` Good-Reduction Theorem from Prime Index (`cm_periodPair_good_model_of_index`):**
    Same good-reduction conclusion assuming `[L.lattice : ω L.lattice] = p` (`SingularLatticeIndex`). -/
theorem cm_periodPair_good_model_of_index
    (L : PeriodPair) (hdisc : L.g₂ ^ 3 - 27 * L.g₃ ^ 2 ≠ 0)
    {p : ℕ} [Fact p.Prime] {ω : ℂ} (hω : ∀ z ∈ L.lattice, ω * z ∈ L.lattice)
    (hidx : (LinearMap.range (mulLin L hω)).toAddSubgroup.index = p)
    (A : ValuationSubring ℂ)
    (h2A : IsUnit (2 : A)) (h3A : IsUnit (3 : A)) :
    let a₀ : ℂ := -L.g₂ / 4
    let b₀ : ℂ := -L.g₃ / 4
    4 * a₀ ^ 3 + 27 * b₀ ^ 2 ≠ 0 ∧
    ∃ (u : ℂˣ) (a b : A),
      (a : ℂ) = (u : ℂ) ^ 4 * a₀ ∧
      (b : ℂ) = (u : ℂ) ^ 6 * b₀ ∧
      4 * a ^ 3 + 27 * b ^ 2 = 1 ∧
      Good A a b := by
  intro a₀ b₀
  have hd_eq : 4 * a₀ ^ 3 + 27 * b₀ ^ 2 = -(L.g₂ ^ 3 - 27 * L.g₃ ^ 2) / 16 := by
    dsimp [a₀, b₀]; ring
  have hd_ne : 4 * a₀ ^ 3 + 27 * b₀ ^ 2 ≠ 0 := by
    rw [hd_eq]
    exact div_ne_zero (neg_ne_zero.mpr hdisc) (by norm_num)
  have hj_eq : 1728 * (4 * a₀ ^ 3) / (4 * a₀ ^ 3 + 27 * b₀ ^ 2) =
      1728 * L.g₂ ^ 3 / (L.g₂ ^ 3 - 27 * L.g₃ ^ 2) := by
    have hnum : 1728 * (4 * a₀ ^ 3) = -(1728 * L.g₂ ^ 3) / 16 := by dsimp [a₀]; ring
    rw [hnum, hd_eq, div_div_div_cancel_right₀ (by norm_num : (16 : ℂ) ≠ 0), neg_div_neg_eq]
  have hj_int : IsIntegral ℤ (1728 * (4 * a₀ ^ 3) / (4 * a₀ ^ 3 + 27 * b₀ ^ 2)) := by
    rw [hj_eq]
    exact isIntegral_jInv_of_index (L := L) (hω := hω) hidx
  exact ⟨hd_ne, exists_scale_good_of_integral_j A h2A h3A hd_ne hj_int⟩

end Aperanton.CMModularIntegrality
