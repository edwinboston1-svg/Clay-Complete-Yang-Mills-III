/-
  Aperanton/CMFpDescent.lean — ΤΕΤΡΑΠΥΛΟΝ (`tetrapylon`), Track IV.1 (Blueprint §2.1):
    Landing Reduced CM `j`-Invariants and Short Weierstrass Models in `𝔽_p`:
    1. `jInv_frob_fixed_of_scale_rel`: over any field `k` of prime characteristic `p`, whenever
       `4 a³ + 27 b² ≠ 0` and `a^p = u⁻⁴ a`, `b^p = u⁻⁶ b` (`u ∈ kˣ`), the `12`-th powers of `u`
       cancel identically in `j(a, b)^p`, proving `j(a, b)^p = j(a, b)` and `j(a, b) ∈ 𝔽_p`;
    2. `cm_reduced_j_and_fp_model_of_inseparable`: combines `frob_descent_of_inseparable_affine_abscissa`
       with `jInv_frob_fixed_of_scale_rel` to land both `(a₀, b₀) ∈ (ZMod p)²` and `j(a, b) ∈ 𝔽_p`
       with `j(a, b) = fpEmb p (j(a₀, b₀))`!

    3. `pole_parity_counterexample`, `frobenius_then_two_torsion_translation`,
       `mobius_affine_of_natDegree_lt`, `mobius_affine_of_intDegree_pos` (lane `katorthoma`,
       2026-11-18): the parity count of the poles in the blueprint's Deliverable A.1 fails on
       `Y² = X³ − X` (Frobenius followed by the translation by a point of order two); a function
       of degree one with its pole at infinity is affine.  No statement above used the count.

  Serves: `DOCS/III-TETRAPYLON-...-PREREGISTRATION.md`.
  Zero `sorry`, zero custom `axiom`, zero `native_decide`.
-/
module

public import Mathlib
public import Aperanton.FrobeniusDescentAndDeuringLaw
public import Aperanton.CMPointInseparable

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.haveILetI false
set_option autoImplicit false

@[expose] public section

namespace Aperanton.CMFpDescent

open Polynomial Aperanton.TwistDegree Aperanton.FrobeniusDescentAndDeuringLaw

/-- Short Weierstrass `j`-invariant `1728 * (4 a³) / (4 a³ + 27 b²)` over any field `F`. -/
noncomputable def shortJInv {F : Type*} [Field F] (a b : F) : F :=
  1728 * (4 * a ^ 3) / (4 * a ^ 3 + 27 * b ^ 2)

/-- **Cancellation of `u^{-12}` Lands `j(a, b)` Directly in `𝔽_p`
    (`jInv_frob_fixed_of_scale_rel`, Blueprint §2.1):**
    Over any field `k` of prime characteristic `p`, if `4 a³ + 27 b² ≠ 0` and `w^4 * a^p = a`,
    `w^6 * b^p = b` (`w ≠ 0`), then `(shortJInv a b)^p = shortJInv a b` and
    `∃ j₀ : ZMod p, fpEmb p j₀ = shortJInv a b`! -/
theorem jInv_frob_fixed_of_scale_rel
    {k : Type*} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    {a b w : k} (hd : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (hw : w ≠ 0)
    (ha : w ^ 4 * a ^ p = a) (hb : w ^ 6 * b ^ p = b) :
    (shortJInv a b) ^ p = shortJInv a b ∧
    ∃ j₀ : ZMod p, fpEmb p j₀ = shortJInv a b := by
  have hnat_pow : ∀ n : ℕ, ((n : k)) ^ p = (n : k) := fun n ↦ by
    have hmap : fpEmb p (k := k) (n : ZMod p) = (n : k) := map_natCast (fpEmb p (k := k)) n
    rw [← hmap, ← map_pow, ZMod.pow_card]
  have hw12 : w ^ 12 ≠ 0 := pow_ne_zero 12 hw
  have hnum_rel : w ^ 12 * ((1728 : k) * (4 * (a ^ p) ^ 3)) = 1728 * (4 * a ^ 3) := by
    calc w ^ 12 * ((1728 : k) * (4 * (a ^ p) ^ 3))
        = 1728 * (4 * (w ^ 4 * a ^ p) ^ 3) := by ring
      _ = 1728 * (4 * a ^ 3) := by rw [ha]
  have hden_rel : w ^ 12 * (4 * (a ^ p) ^ 3 + 27 * (b ^ p) ^ 2) = 4 * a ^ 3 + 27 * b ^ 2 := by
    calc w ^ 12 * (4 * (a ^ p) ^ 3 + 27 * (b ^ p) ^ 2)
        = 4 * (w ^ 4 * a ^ p) ^ 3 + 27 * (w ^ 6 * b ^ p) ^ 2 := by ring
      _ = 4 * a ^ 3 + 27 * b ^ 2 := by rw [ha, hb]
  have hfix : (shortJInv a b) ^ p = shortJInv a b := by
    unfold shortJInv
    have hap3 : (a ^ 3) ^ p = (a ^ p) ^ 3 := by rw [← pow_mul, mul_comm 3 p, pow_mul]
    have hbp2 : (b ^ 2) ^ p = (b ^ p) ^ 2 := by rw [← pow_mul, mul_comm 2 p, pow_mul]
    rw [div_pow, mul_pow, mul_pow, add_pow_char, mul_pow, mul_pow, hap3, hbp2]
    have h1728 : (1728 : k) ^ p = 1728 := by exact_mod_cast hnat_pow 1728
    have h4 : (4 : k) ^ p = 4 := by exact_mod_cast hnat_pow 4
    have h27 : (27 : k) ^ p = 27 := by exact_mod_cast hnat_pow 27
    rw [h1728, h4, h27]
    have hden_p_ne : 4 * (a ^ p) ^ 3 + 27 * (b ^ p) ^ 2 ≠ 0 :=
      fun h0 ↦ hd (by rw [← hden_rel, h0, mul_zero])
    rw [div_eq_div_iff hden_p_ne hd]
    calc (1728 * (4 * (a ^ p) ^ 3)) * (4 * a ^ 3 + 27 * b ^ 2)
        = (1728 * (4 * (a ^ p) ^ 3)) * (w ^ 12 * (4 * (a ^ p) ^ 3 + 27 * (b ^ p) ^ 2)) := by
            rw [hden_rel]
      _ = (w ^ 12 * (1728 * (4 * (a ^ p) ^ 3))) * (4 * (a ^ p) ^ 3 + 27 * (b ^ p) ^ 2) := by ring
      _ = (1728 * (4 * a ^ 3)) * (4 * (a ^ p) ^ 3 + 27 * (b ^ p) ^ 2) := by rw [hnum_rel]
  exact ⟨hfix, (mem_zmod_range_iff_pow_eq_self p (shortJInv a b)).mp hfix⟩

/-- **Complete Inseparable CM `j`-Descent (`cm_reduced_j_and_fp_model_of_inseparable`):**
    Under the hypotheses of `frob_descent_of_inseparable_affine_abscissa`, lands BOTH a nonsingular
    `𝔽_p`-model `(a₀, b₀)` scaling `(a, b)` AND `shortJInv a b = fpEmb p (shortJInv a₀ b₀) ∈ 𝔽_p`! -/
theorem cm_reduced_j_and_fp_model_of_inseparable
    {k : Type*} [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p] (hp5 : 5 ≤ p)
    {a b α β : k} (hd : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (hα : α ≠ 0)
    {Y : RatFunc k}
    (hpt : (twist a b (X ^ 3 + C a * X + C b)).Equation
      (algebraMap k[X] (RatFunc k) (C α * X ^ p + C β) *
        algebraMap k[X] (RatFunc k) (X ^ 3 + C a * X + C b)) Y) :
    β = 0 ∧
    ∃ (γ : kˣ) (a₀ b₀ : ZMod p),
      4 * a₀ ^ 3 + 27 * b₀ ^ 2 ≠ 0 ∧
      (γ : k) ^ 4 * a = fpEmb p a₀ ∧
      (γ : k) ^ 6 * b = fpEmb p b₀ ∧
      shortJInv a b = fpEmb p (shortJInv a₀ b₀) := by
  obtain ⟨hβ0, γ, a₀, b₀, hd₀, ha₀, hb₀⟩ :=
    frob_descent_of_inseparable_affine_abscissa p hp5 hd hα hpt
  refine ⟨hβ0, γ, a₀, b₀, hd₀, ha₀, hb₀, ?_⟩
  unfold shortJInv
  simp only [map_div₀, map_mul, map_add, map_pow, map_ofNat]
  rw [← ha₀, ← hb₀]
  have hγ12 : (γ : k) ^ 12 ≠ 0 := pow_ne_zero 12 γ.ne_zero
  have hd_γ : 4 * ((γ : k) ^ 4 * a) ^ 3 + 27 * ((γ : k) ^ 6 * b) ^ 2 ≠ 0 := by
    have hfac : 4 * ((γ : k) ^ 4 * a) ^ 3 + 27 * ((γ : k) ^ 6 * b) ^ 2 =
        (γ : k) ^ 12 * (4 * a ^ 3 + 27 * b ^ 2) := by ring
    rw [hfac]; exact mul_ne_zero hγ12 hd
  rw [div_eq_div_iff hd hd_γ]
  ring

open scoped PeriodPair in
/-- **Unconditional `(F1) + (F2) + (F3) + (C3) + (F4)` Seam Weld
    (`cm_periodPair_unconditional_fp_descent`):**
    Combines `ComplexValuationPlace` (`F1`), `exists_scaled_periodPair_good` (`F2`),
    `CMPointInseparable.exists_affine_abscissa` (`C3`, grounded on `F3`), and
    `cm_reduced_j_and_fp_model_of_inseparable` (`F4`) to descend ANY complex `PeriodPair` `L`
    with quadratic CM multiplier `ω` (`ω² - t ω + p = 0`, `t² < 4p`, `p ≥ 5` prime) unconditionally
    to a nonsingular Weierstrass model `(a₀, b₀) ∈ (ZMod p)²` and `j`-invariant in `𝔽_p`! -/
theorem cm_periodPair_unconditional_fp_descent
    (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p)
    (L : PeriodPair) {t : ℤ} (hhasse : t ^ 2 < 4 * (p : ℤ))
    {ω : ℂ} (hq : ω ^ 2 - (t : ℂ) * ω + (p : ℂ) = 0)
    (hω : ∀ z ∈ L.lattice, ω * z ∈ L.lattice) :
    ∃ (A : ValuationSubring ℂ) (hchar : CharP (IsLocalRing.ResidueField A) p)
      (_ : IsAlgClosed (IsLocalRing.ResidueField A))
      (L' : PeriodPair) (a b : A) (_ : Aperanton.ReductionOfPoints.Good A a b)
      (γ : (IsLocalRing.ResidueField A)ˣ) (a₀ b₀ : ZMod p),
      (a : ℂ) = Aperanton.WeierstrassAddition.aL L' ∧
      (b : ℂ) = Aperanton.WeierstrassAddition.bL L' ∧
      4 * a₀ ^ 3 + 27 * b₀ ^ 2 ≠ 0 ∧
      (γ : IsLocalRing.ResidueField A) ^ 4 * IsLocalRing.residue A a = @fpEmb _ _ p hchar a₀ ∧
      (γ : IsLocalRing.ResidueField A) ^ 6 * IsLocalRing.residue A b = @fpEmb _ _ p hchar b₀ ∧
      shortJInv (IsLocalRing.residue A a) (IsLocalRing.residue A b) =
        @fpEmb _ _ p hchar (shortJInv a₀ b₀) := by
  obtain ⟨A, hp_max, hchar, halg, hunits⟩ :=
    Aperanton.ComplexValuationPlace.exists_complex_place_above_prime p
  obtain ⟨h2A, h3A⟩ := hunits hp5
  letI : CharP (IsLocalRing.ResidueField A) p := hchar
  letI : IsAlgClosed (IsLocalRing.ResidueField A) := halg
  obtain ⟨ω₀, hchoice, hq₀, w, hw, hw0⟩ :=
    Aperanton.ComplexValuationPlace.omega_or_conj_mem_maximalIdeal hq A hp_max
  have hω₀ : ∀ z ∈ L.lattice, ω₀ * z ∈ L.lattice := by
    intro z hz
    rcases hchoice with rfl | rfl
    · exact hω z hz
    · have heq : ((t : ℂ) - ω) * z = t • z - ω * z := by rw [zsmul_eq_mul]; ring
      rw [heq]
      exact sub_mem (zsmul_mem hz t) (hω z hz)
  obtain ⟨L', a, b, hω', ha, hb, hg⟩ :=
    exists_scaled_periodPair_good L hhasse hq₀ hω₀ A h2A h3A
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨α, _β, Y, hns, hα, _⟩ :=
    Aperanton.WeierstrassIsogeny.exists_affine_abscissa A hg L' ha hb hω' hp_pos hhasse hq₀ w hw hw0
  have hd_res : 4 * (IsLocalRing.residue A a) ^ 3 + 27 * (IsLocalRing.residue A b) ^ 2 ≠ 0 :=
    hg.disc_ne_zero (IsLocalRing.residue A)
  obtain ⟨_, γ, a₀, b₀, hd₀, ha₀, hb₀, hj₀⟩ :=
    cm_reduced_j_and_fp_model_of_inseparable p hp5 hd_res hα hns.1
  exact ⟨A, hchar, halg, L', a, b, hg, γ, a₀, b₀, ha, hb, hd₀, ha₀, hb₀, hj₀⟩

/-! ### The blueprint's parity count of the poles, and the origin

The operator's blueprint of 2026-11-18 (its Deliverable A.1) takes `ū_ω(X) = w(Xᵖ)`, `w` of degree
one, to `w` affine by a parity count of the poles of
`h(T)² (T³ + āᵖ T + b̄ᵖ) = w(T)³ + ā w(T) + b̄`.  The count is false at a root of the cubic
(`pole_parity_counterexample`): the function it misses is Frobenius followed by the translation
by a point of order two (`frobenius_then_two_torsion_translation`), a morphism of the curve that
does not fix the origin.  What excludes it is the origin: a function of degree one with its pole
at infinity is affine (`mobius_affine_of_natDegree_lt`, `mobius_affine_of_intDegree_pos`).
No statement of the kernel passed through the parity count: `WeierstrassIsogeny.exists_affine_abscissa`
reads the pole at infinity (`1 ≤ intDegree`) and hands `cm_reduced_j_and_fp_model_of_inseparable`
an abscissa that is already `C α * X ^ p + C β`. -/

/-- **The parity count fails (`pole_parity_counterexample`).**  Over every field, with `w = -1/T`
    and `h = 1/T²`: `h² (T³ − T) = w³ − w`, and `w` is not a polynomial.  On `Y² = X³ − X`
    (`a = −1`, `b = 0`, which Frobenius fixes) the pole of `w` sits at the root `T = 0` of the
    cubic, and the cubic lowers the order of the pole of the left side from `4` to `3`: odd, the
    order on the right. -/
theorem pole_parity_counterexample (k : Type*) [Field k] :
    ((RatFunc.X : RatFunc k) ^ 2)⁻¹ ^ 2 * (RatFunc.X ^ 3 - RatFunc.X) =
        (-(RatFunc.X : RatFunc k)⁻¹) ^ 3 - -(RatFunc.X : RatFunc k)⁻¹ ∧
    ¬ ∃ q : k[X], -(RatFunc.X : RatFunc k)⁻¹ = algebraMap k[X] (RatFunc k) q := by
  have hX : (RatFunc.X : RatFunc k) ≠ 0 := RatFunc.X_ne_zero
  refine ⟨by field_simp; ring, ?_⟩
  rintro ⟨q, hq⟩
  have h1 : algebraMap k[X] (RatFunc k) (q * X) = algebraMap k[X] (RatFunc k) (-1) := by
    rw [map_mul, RatFunc.algebraMap_X, ← hq, map_neg, map_one, neg_mul, inv_mul_cancel₀ hX]
  have h2 : q * X = -1 := RatFunc.algebraMap_injective k h1
  have h3 := congrArg (Polynomial.eval 0) h2
  simp at h3

/-- **What the counterexample is (`frobenius_then_two_torsion_translation`).**  In characteristic
    `p`, for a point `(x, y)` of `Y² = X³ − X` with `x ≠ 0`, the pair `(−1/xᵖ, yᵖ/x²ᵖ)` is a point
    of the same curve: Frobenius, then the translation by the point `(0, 0)` of order two.  Its
    abscissa is `w(xᵖ)` with `w = −1/T`. -/
theorem frobenius_then_two_torsion_translation
    {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {x y : K} (hx : x ≠ 0) (hxy : y ^ 2 = x ^ 3 - x) :
    (y ^ p / x ^ (2 * p)) ^ 2 = (-(x ^ p)⁻¹) ^ 3 - -(x ^ p)⁻¹ := by
  have hu : x ^ p ≠ 0 := pow_ne_zero p hx
  have hv : (y ^ p) ^ 2 = (x ^ p) ^ 3 - x ^ p := by
    calc (y ^ p) ^ 2 = (y ^ 2) ^ p := by ring
      _ = (x ^ 3 - x) ^ p := by rw [hxy]
      _ = (x ^ 3) ^ p - x ^ p := by rw [sub_pow_char]
      _ = (x ^ p) ^ 3 - x ^ p := by ring
  rw [pow_mul' x 2 p, div_pow, hv]
  field_simp
  ring

/-- **The repair, on the degrees (`mobius_affine_of_natDegree_lt`).**  A function
    `(αT + β)/(γT + δ)` with `αδ − βγ ≠ 0` whose numerator has the larger degree has `γ = 0`: it
    is the affine function `(α/δ) T + β/δ`, with `α ≠ 0`. -/
theorem mobius_affine_of_natDegree_lt {k : Type*} [Field k] {α β γ δ : k}
    (hdet : α * δ - β * γ ≠ 0)
    (hdeg : (C γ * X + C δ : k[X]).natDegree < (C α * X + C β : k[X]).natDegree) :
    γ = 0 ∧ α ≠ 0 ∧ δ ≠ 0 ∧
    algebraMap k[X] (RatFunc k) (C α * X + C β) / algebraMap k[X] (RatFunc k) (C γ * X + C δ) =
      algebraMap k[X] (RatFunc k) (C (α / δ) * X + C (β / δ)) := by
  have hγ : γ = 0 := by
    by_contra hγ
    have h1 : (C γ * X + C δ : k[X]).natDegree = 1 := natDegree_linear hγ
    have h2 : (C α * X + C β : k[X]).natDegree ≤ 1 := natDegree_linear_le
    omega
  subst hγ
  have hαδ : α * δ ≠ 0 := by simpa using hdet
  have hα : α ≠ 0 := left_ne_zero_of_mul hαδ
  have hδ : δ ≠ 0 := right_ne_zero_of_mul hαδ
  refine ⟨rfl, hα, hδ, ?_⟩
  have hden : algebraMap k[X] (RatFunc k) (C 0 * X + C δ) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (by simp [hδ])
  rw [div_eq_iff hden, ← map_mul]
  congr 1
  rw [map_zero, zero_mul, zero_add, add_mul, mul_right_comm, ← C_mul, ← C_mul,
    div_mul_cancel₀ α hδ, div_mul_cancel₀ β hδ]

/-- **The repair, at the origin (`mobius_affine_of_intDegree_pos`).**  A function of degree one
    with a pole at infinity (`0 < intDegree`: the reduction of an endomorphism keeps the origin)
    is affine. -/
theorem mobius_affine_of_intDegree_pos {k : Type*} [Field k] {α β γ δ : k}
    (hdet : α * δ - β * γ ≠ 0)
    (hinf : 0 < RatFunc.intDegree (algebraMap k[X] (RatFunc k) (C α * X + C β) /
      algebraMap k[X] (RatFunc k) (C γ * X + C δ))) :
    γ = 0 ∧ α ≠ 0 ∧ δ ≠ 0 ∧
    algebraMap k[X] (RatFunc k) (C α * X + C β) / algebraMap k[X] (RatFunc k) (C γ * X + C δ) =
      algebraMap k[X] (RatFunc k) (C (α / δ) * X + C (β / δ)) := by
  have hnum : (C α * X + C β : k[X]) ≠ 0 := by
    intro h0
    have hβ : β = 0 := by simpa using congrArg (Polynomial.eval 0) h0
    have hα : α + β = 0 := by simpa using congrArg (Polynomial.eval 1) h0
    exact hdet (by rw [show α = 0 by rw [hβ, add_zero] at hα; exact hα, hβ]; ring)
  have hden : (C γ * X + C δ : k[X]) ≠ 0 := by
    intro h0
    have hδ : δ = 0 := by simpa using congrArg (Polynomial.eval 0) h0
    have hγ : γ + δ = 0 := by simpa using congrArg (Polynomial.eval 1) h0
    exact hdet (by rw [show γ = 0 by rw [hδ, add_zero] at hγ; exact hγ, hδ]; ring)
  rw [RatFunc.intDegree_div (RatFunc.algebraMap_ne_zero hnum) (RatFunc.algebraMap_ne_zero hden),
    RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial] at hinf
  exact mobius_affine_of_natDegree_lt hdet (by omega)

end Aperanton.CMFpDescent
