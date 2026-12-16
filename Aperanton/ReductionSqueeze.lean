/-
  Aperanton/ReductionSqueeze.lean -- THE SQUEEZE: THE DEGREE FORM OF `ℤι + ℤπ` DOES NOT FALL UNDER THE
  REDUCTION.

  Page: DOCS/III-THE-LANGLANDS-KERNEL-THE-HECKE-ALGEBRA-AT-A-PRIME-THE-SATAKE-TRANSFORM-IN-RANK-ONE-AND-THE-CENTRE-DUALITY.md,
  section 47 (staked alone at `4eddd26f9e`), items RU, CG, SQ.  It stands on `ReductionOfComposition`
  (section 46) and on `TwistDegree.parallelogram` and `TwistDegree.quadratic_combo` (seat `iii-6f`).

  What is proved.
   RU  `compRight_idTw_right`: `compRight φ ι = φ`, the identity point is a unit on the right.
   CG  `compRight_congr`: `compRight φ ψ` depends on `φ`, not on the proof of `0 < uDeg φ`.
   Q2  `quad_two`: a function with the parallelogram law is a quadratic form on `ℤx + ℤy`.
   SQ  `squeeze`: `A` a valuation subring of `K`, `(a, b)` good with `↑a = aK`, `↑b = bK`, `ι` the
       identity point of `(aK, bK)`, `π` a point of the twist of `(aK, bK)` by its own cubic,
       integers `t`, `p > 0`, `s` with `0 < s² − st`.  If `uDeg π = p`, `uDeg (ι + π) = 1 + t + p`
       and `compRight (s•ι − π) ((s − t)•ι + π) = (s² − st + p)•ι`, then for all integers `m, n`
       `uDeg (redTw (m•ι + n•π)) = m² + mnt + n²p`.

  The route of SQ (page 47.1): the reduced degree `N̂` has the parallelogram law and `N̂(ι) = 1`, so
  it is `m² + mnB̂ + n²ĉ`; the degree does not rise, so `ĉ ≤ p` and `B̂ = t`; then
  `N̂(s, −1) = N̂(s − t, 1) = s² − st + ĉ > 0`, and RM at that pair gives
  `(s² − st + p)² = (s² − st + ĉ)²`, so `ĉ = p`.

  Classical: `W = 0`; the claim is the build.  NOT proved here: that the hypotheses of SQ hold for a
  point of a lattice (the module `CMPointReduction`); the place; the Frobenius.  The four-dimensional
  continuum gap is not proved.  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
module

public import Mathlib
public import Aperanton.ReductionOfComposition

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false

@[expose] public section

open IsLocalRing Polynomial

namespace Aperanton.ReductionSqueeze

open Aperanton.ReductionOfPoints Aperanton.EvaluationValuation Aperanton.TwistDegree
  Aperanton.TwistComposition Aperanton.ReductionOfComposition Aperanton.WeierstrassIsogeny

noncomputable section

/-! ## Q2. A function with the parallelogram law, on `ℤx + ℤy` -/

/-- **Q2.** A function with the parallelogram law is a quadratic form on `ℤx + ℤy`. -/
theorem quad_two {G : Type*} [AddCommGroup G] (q : G → ℤ)
    (hpar : ∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y) (x y : G) (m n : ℤ) :
    q (m • x + n • y) = m ^ 2 * q x + m * n * (q (x + y) - q x - q y) + n ^ 2 * q y := by
  have h0 : q 0 = 0 := by
    have h := hpar 0 0
    simp only [add_zero, sub_zero] at h
    linarith
  have h1 := quadratic_combo q hpar 0 y n
  have h2 := quadratic_combo q hpar x y n
  have h3 := quadratic_combo q hpar (n • y) x m
  simp only [zero_add, h0] at h1
  have e : n • y + x = x + n • y := add_comm _ _
  have e' : n • y + m • x = m • x + n • y := add_comm _ _
  rw [e, e', h2, h1] at h3
  rw [h3]
  ring

/-! ## RU, CG. The identity point is a unit on the right -/


section Unit

variable {F : Type*} [Field F]

/-- The discriminant of `TwistDegree` is not zero for a nonsingular pair. -/
lemma asDisc_ne_zero {a b : F} (h2 : (2 : F) ≠ 0) (hd : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    asDisc a b ≠ 0 := by
  unfold asDisc
  have h16 : (-16 : F) = -(2 ^ 4) := by norm_num
  rw [h16]
  exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 4 h2)) hd

variable [DecidableEq (RatFunc F)]

/-- **CG.** `compRight φ ψ` depends on `φ`, not on the proof that its degree is positive. -/
theorem compRight_congr {a₂ b₂ a₃ b₃ : F} (h2 : (2 : F) ≠ 0)
    (hd₃ : 4 * a₃ ^ 3 + 27 * b₃ ^ 2 ≠ 0) {f₁ : F[X]} (hf₁ : f₁ ≠ 0)
    {φ φ' : (twist a₂ b₂ f₁).Point} (h : φ = φ') (hφ : 0 < uDeg a₂ b₂ f₁ φ)
    (hφ' : 0 < uDeg a₂ b₂ f₁ φ') (ψ : (twist a₃ b₃ (X ^ 3 + C a₂ * X + C b₂)).Point) :
    compRight h2 hd₃ hf₁ hφ ψ = compRight h2 hd₃ hf₁ hφ' ψ := by
  subst h
  rfl

/-- **RU, the right unit.** `ι ∘ φ = φ`. -/
theorem compRight_idTw_right {a₂ b₂ : F} (h2 : (2 : F) ≠ 0)
    (hd₂ : 4 * a₂ ^ 3 + 27 * b₂ ^ 2 ≠ 0) {f₁ : F[X]} (hf₁ : f₁ ≠ 0)
    {φ : (twist a₂ b₂ f₁).Point} (hφ : 0 < uDeg a₂ b₂ f₁ φ) :
    compRight h2 hd₂ hf₁ hφ (idTw h2 hd₂) = φ := by
  have hfe : emb f₁ ≠ 0 := (map_ne_zero_iff _ emb_injective).mpr hf₁
  have hw : compY1 hφ / emb f₁ ^ 2 ≠ 0 := compW1Ne hf₁ hφ
  obtain ⟨hns, e⟩ := compRight_some h2 hd₂ hf₁ hφ (nonsingular_idTw h2 hd₂)
  have e' : compRight h2 hd₂ hf₁ hφ (idTw h2 hd₂) =
      WeierstrassCurve.Affine.Point.some _ _ hns := e
  rw [e']
  have hσg := compSigmaF2 hf₁ hφ
  have hσX : substHom (compX1 hφ / emb f₁) (compU1Deg hφ) (emb X) = compX1 hφ / emb f₁ := by
    rw [substHom_emb, eval₂_X]
  refine (point_some_congr hns (compH1 hφ) ?_ ?_).trans (compPhiEq hφ).symm
  · rw [map_mul emb, map_mul (substHom _ _), hσg, hσX]
    calc compX1 hφ / emb f₁ * (emb f₁ * (compY1 hφ / emb f₁ ^ 2) ^ 2) *
          (compY1 hφ / emb f₁ ^ 2)⁻¹ ^ 2
        = compX1 hφ / emb f₁ * emb f₁ *
            ((compY1 hφ / emb f₁ ^ 2) * (compY1 hφ / emb f₁ ^ 2)⁻¹) ^ 2 := by ring
      _ = compX1 hφ := by
          rw [mul_inv_cancel₀ hw, one_pow, mul_one, div_mul_cancel₀ _ hfe]
  · rw [map_pow emb, map_pow (substHom _ _), hσg]
    calc (emb f₁ * (compY1 hφ / emb f₁ ^ 2) ^ 2) ^ 2 * (compY1 hφ / emb f₁ ^ 2)⁻¹ ^ 3
        = emb f₁ ^ 2 * (compY1 hφ / emb f₁ ^ 2) *
            ((compY1 hφ / emb f₁ ^ 2) * (compY1 hφ / emb f₁ ^ 2)⁻¹) ^ 3 := by ring
      _ = compY1 hφ := by
          rw [mul_inv_cancel₀ hw, one_pow, mul_one, mul_div_cancel₀ _ (pow_ne_zero 2 hfe)]

end Unit

/-! ## SQ. The squeeze -/

variable {K : Type*} [Field K] (A : ValuationSubring K)
  [DecidableEq (RatFunc K)] [DecidableEq (RatFunc (ResidueField A))]

/-- **SQ, the squeeze.** The degree form of `ℤι + ℤπ` does not fall under the reduction. -/
theorem squeeze {a b : A} (hg : Good A a b) {aK bK : K} (ha : (a : K) = aK) (hb : (b : K) = bK)
    (π : (twist aK bK (X ^ 3 + C aK * X + C bK)).Point) (t p s : ℤ) (hp : 0 < p)
    (hs : 0 < s ^ 2 - s * t)
    (hN1 : (uDeg aK bK (X ^ 3 + C aK * X + C bK) π : ℤ) = p)
    (hN2 : (uDeg aK bK (X ^ 3 + C aK * X + C bK)
      (idTw (two_ne_zero_coe A hg) (disc_ne_zero_sp A hg ha hb) + π) : ℤ) = 1 + t + p)
    (hC : ∀ h : 0 < uDeg aK bK (X ^ 3 + C aK * X + C bK)
        (s • idTw (two_ne_zero_coe A hg) (disc_ne_zero_sp A hg ha hb) - π),
      compRight (two_ne_zero_coe A hg) (disc_ne_zero_sp A hg ha hb)
          (monic_cubic_poly aK bK).ne_zero h
          ((s - t) • idTw (two_ne_zero_coe A hg) (disc_ne_zero_sp A hg ha hb) + π) =
        (s ^ 2 - s * t + p) • idTw (two_ne_zero_coe A hg) (disc_ne_zero_sp A hg ha hb))
    (m n : ℤ) :
    (uDeg (residue A a) (residue A b) (X ^ 3 + C (residue A a) * X + C (residue A b))
      (redTw A hg (cubicA A a b) (monic_cubicA A a b) ha hb (cubicA_map_subtype_sp A ha hb)
        (cubicA_map_residue A a b)
        (m • idTw (two_ne_zero_coe A hg) (disc_ne_zero_sp A hg ha hb) + n • π)) : ℤ) =
      m ^ 2 + m * n * t + n ^ 2 * p := by
  subst ha hb
  -- the two degree functions
  have hι1 : uDeg (a : K) (b : K) (X ^ 3 + C (a : K) * X + C (b : K))
      (idTw (two_ne_zero_coe A hg) (disc_ne_zero_sp A hg rfl rfl)) = 1 := uDeg_idTw _ _
  have hρι : redTw A hg (cubicA A a b) (monic_cubicA A a b) rfl rfl
      (cubicA_map_subtype_sp A rfl rfl) (cubicA_map_residue A a b)
      (idTw (two_ne_zero_coe A hg) (disc_ne_zero_sp A hg rfl rfl)) =
      idTw (hg.two_ne_zero (residue A)) (hg.disc_ne_zero (residue A)) := redTw_idTw A hg rfl rfl
  have hparK : ∀ x y : (twist (a : K) (b : K) (X ^ 3 + C (a : K) * X + C (b : K))).Point,
      (uDeg (a : K) (b : K) (X ^ 3 + C (a : K) * X + C (b : K)) (x + y) : ℤ) +
        (uDeg (a : K) (b : K) (X ^ 3 + C (a : K) * X + C (b : K)) (x - y) : ℤ) =
      2 * (uDeg (a : K) (b : K) (X ^ 3 + C (a : K) * X + C (b : K)) x : ℤ) +
        2 * (uDeg (a : K) (b : K) (X ^ 3 + C (a : K) * X + C (b : K)) y : ℤ) := by
    intro x y
    have h := parallelogram (a : K) (b : K) (X ^ 3 + C (a : K) * X + C (b : K))
      (asDisc_ne_zero (two_ne_zero_coe A hg) (disc_ne_zero_sp A hg rfl rfl))
      (monic_cubic_poly (a : K) (b : K)).ne_zero x y
    exact_mod_cast h
  have hpark : ∀ x y : (twist (a : K) (b : K) (X ^ 3 + C (a : K) * X + C (b : K))).Point,
      (uDeg (residue A a) (residue A b) (X ^ 3 + C (residue A a) * X + C (residue A b))
          (redTw A hg (cubicA A a b) (monic_cubicA A a b) rfl rfl
            (cubicA_map_subtype_sp A rfl rfl) (cubicA_map_residue A a b) (x + y)) : ℤ) +
        (uDeg (residue A a) (residue A b) (X ^ 3 + C (residue A a) * X + C (residue A b))
          (redTw A hg (cubicA A a b) (monic_cubicA A a b) rfl rfl
            (cubicA_map_subtype_sp A rfl rfl) (cubicA_map_residue A a b) (x - y)) : ℤ) =
      2 * (uDeg (residue A a) (residue A b) (X ^ 3 + C (residue A a) * X + C (residue A b))
          (redTw A hg (cubicA A a b) (monic_cubicA A a b) rfl rfl
            (cubicA_map_subtype_sp A rfl rfl) (cubicA_map_residue A a b) x) : ℤ) +
        2 * (uDeg (residue A a) (residue A b) (X ^ 3 + C (residue A a) * X + C (residue A b))
          (redTw A hg (cubicA A a b) (monic_cubicA A a b) rfl rfl
            (cubicA_map_subtype_sp A rfl rfl) (cubicA_map_residue A a b) y) : ℤ) := by
    intro x y
    rw [map_add, map_sub]
    have h := parallelogram (residue A a) (residue A b)
      (X ^ 3 + C (residue A a) * X + C (residue A b))
      (asDisc_ne_zero (hg.two_ne_zero (residue A)) (hg.disc_ne_zero (residue A)))
      (monic_cubic_poly (residue A a) (residue A b)).ne_zero
      (redTw A hg (cubicA A a b) (monic_cubicA A a b) rfl rfl
        (cubicA_map_subtype_sp A rfl rfl) (cubicA_map_residue A a b) x)
      (redTw A hg (cubicA A a b) (monic_cubicA A a b) rfl rfl
        (cubicA_map_subtype_sp A rfl rfl) (cubicA_map_residue A a b) y)
    exact_mod_cast h
  -- the form before the reduction
  have hA : ∀ m n : ℤ, (uDeg (a : K) (b : K) (X ^ 3 + C (a : K) * X + C (b : K))
      (m • idTw (two_ne_zero_coe A hg) (disc_ne_zero_sp A hg rfl rfl) + n • π) : ℤ) =
      m ^ 2 + m * n * t + n ^ 2 * p := by
    intro m n
    have h := quad_two (fun P ↦ (uDeg (a : K) (b : K) (X ^ 3 + C (a : K) * X + C (b : K)) P : ℤ))
      hparK (idTw (two_ne_zero_coe A hg) (disc_ne_zero_sp A hg rfl rfl)) π m n
    rw [h, hN2, hN1, hι1]
    push_cast
    ring
  -- the form after the reduction
  have hρι1 : (uDeg (residue A a) (residue A b) (X ^ 3 + C (residue A a) * X + C (residue A b))
      (redTw A hg (cubicA A a b) (monic_cubicA A a b) rfl rfl
        (cubicA_map_subtype_sp A rfl rfl) (cubicA_map_residue A a b)
        (idTw (two_ne_zero_coe A hg) (disc_ne_zero_sp A hg rfl rfl))) : ℤ) = 1 := by
    rw [hρι, uDeg_idTw]
    rfl
  obtain ⟨c, hc⟩ : ∃ c : ℤ, c = (uDeg (residue A a) (residue A b)
      (X ^ 3 + C (residue A a) * X + C (residue A b))
      (redTw A hg (cubicA A a b) (monic_cubicA A a b) rfl rfl
        (cubicA_map_subtype_sp A rfl rfl) (cubicA_map_residue A a b) π) : ℤ) := ⟨_, rfl⟩
  obtain ⟨B, hBdef⟩ : ∃ B : ℤ, B = (uDeg (residue A a) (residue A b)
      (X ^ 3 + C (residue A a) * X + C (residue A b))
      (redTw A hg (cubicA A a b) (monic_cubicA A a b) rfl rfl
        (cubicA_map_subtype_sp A rfl rfl) (cubicA_map_residue A a b)
        (idTw (two_ne_zero_coe A hg) (disc_ne_zero_sp A hg rfl rfl) + π)) : ℤ) - 1 - c :=
    ⟨_, rfl⟩
  have hB : ∀ m n : ℤ, (uDeg (residue A a) (residue A b)
      (X ^ 3 + C (residue A a) * X + C (residue A b))
      (redTw A hg (cubicA A a b) (monic_cubicA A a b) rfl rfl
        (cubicA_map_subtype_sp A rfl rfl) (cubicA_map_residue A a b)
        (m • idTw (two_ne_zero_coe A hg) (disc_ne_zero_sp A hg rfl rfl) + n • π)) : ℤ) =
      m ^ 2 + m * n * B + n ^ 2 * c := by
    intro m n
    have h := quad_two (fun P ↦ (uDeg (residue A a) (residue A b)
      (X ^ 3 + C (residue A a) * X + C (residue A b))
      (redTw A hg (cubicA A a b) (monic_cubicA A a b) rfl rfl
        (cubicA_map_subtype_sp A rfl rfl) (cubicA_map_residue A a b) P) : ℤ))
      hpark (idTw (two_ne_zero_coe A hg) (disc_ne_zero_sp A hg rfl rfl)) π m n
    rw [h, hρι1, ← hc, hBdef]
    ring
  have hc0 : 0 ≤ c := by
    rw [hc]
    exact Int.natCast_nonneg _
  -- the degree does not rise
  have hle : ∀ m : ℤ, m ^ 2 + m * 1 * B + 1 ^ 2 * c ≤ m ^ 2 + m * 1 * t + 1 ^ 2 * p := by
    intro m
    rw [← hB m 1, ← hA m 1]
    exact_mod_cast uDeg_redTw_le A hg (cubicA A a b) (monic_cubicA A a b) rfl rfl
      (cubicA_map_subtype_sp A rfl rfl) (cubicA_map_residue A a b)
      (m • idTw (two_ne_zero_coe A hg) (disc_ne_zero_sp A hg rfl rfl) + (1 : ℤ) • π)
  have hcp : c ≤ p := by
    have h := hle 0
    linarith
  have hBt : B = t := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h := hle (-(p - c + 1))
      nlinarith
    · have h := hle (p - c + 1)
      nlinarith
  -- the composition at `s`
  have e1 : s • idTw (two_ne_zero_coe A hg) (disc_ne_zero_sp A hg rfl rfl) - π =
      s • idTw (two_ne_zero_coe A hg) (disc_ne_zero_sp A hg rfl rfl) + (-1 : ℤ) • π := by
    rw [neg_one_zsmul, sub_eq_add_neg]
  have e2 : (s - t) • idTw (two_ne_zero_coe A hg) (disc_ne_zero_sp A hg rfl rfl) + π =
      (s - t) • idTw (two_ne_zero_coe A hg) (disc_ne_zero_sp A hg rfl rfl) + (1 : ℤ) • π := by
    rw [one_zsmul]
  have e3 : (s ^ 2 - s * t + p) • idTw (two_ne_zero_coe A hg) (disc_ne_zero_sp A hg rfl rfl) =
      (s ^ 2 - s * t + p) • idTw (two_ne_zero_coe A hg) (disc_ne_zero_sp A hg rfl rfl) +
        (0 : ℤ) • π := by
    rw [zero_zsmul, add_zero]
  have hφK : 0 < uDeg (a : K) (b : K) (X ^ 3 + C (a : K) * X + C (b : K))
      (s • idTw (two_ne_zero_coe A hg) (disc_ne_zero_sp A hg rfl rfl) - π) := by
    have h := hA s (-1)
    rw [← e1] at h
    have h' : (0 : ℤ) < (uDeg (a : K) (b : K) (X ^ 3 + C (a : K) * X + C (b : K))
        (s • idTw (two_ne_zero_coe A hg) (disc_ne_zero_sp A hg rfl rfl) - π) : ℤ) := by
      rw [h]
      nlinarith
    exact_mod_cast h'
  have hφt : 0 < uDeg (residue A a) (residue A b)
      (X ^ 3 + C (residue A a) * X + C (residue A b))
      (redTw A hg (cubicA A a b) (monic_cubicA A a b) rfl rfl
        (cubicA_map_subtype_sp A rfl rfl) (cubicA_map_residue A a b)
        (s • idTw (two_ne_zero_coe A hg) (disc_ne_zero_sp A hg rfl rfl) - π)) := by
    have h := hB s (-1)
    rw [← e1, hBt] at h
    have h' : (0 : ℤ) < (uDeg (residue A a) (residue A b)
        (X ^ 3 + C (residue A a) * X + C (residue A b))
        (redTw A hg (cubicA A a b) (monic_cubicA A a b) rfl rfl
          (cubicA_map_subtype_sp A rfl rfl) (cubicA_map_residue A a b)
          (s • idTw (two_ne_zero_coe A hg) (disc_ne_zero_sp A hg rfl rfl) - π)) : ℤ) := by
      rw [h]
      nlinarith
    exact_mod_cast h'
  have hRM := uDeg_redTw_compRight A hg hg (cubicA A a b) (monic_cubicA A a b) rfl rfl rfl rfl
    (cubicA_map_subtype_sp A rfl rfl) (cubicA_map_residue A a b)
    (s • idTw (two_ne_zero_coe A hg) (disc_ne_zero_sp A hg rfl rfl) - π) hφK hφt
    ((s - t) • idTw (two_ne_zero_coe A hg) (disc_ne_zero_sp A hg rfl rfl) + π)
  have hRM' : uDeg (residue A a) (residue A b) (X ^ 3 + C (residue A a) * X + C (residue A b))
      (redTw A hg (cubicA A a b) (monic_cubicA A a b) rfl rfl
        (cubicA_map_subtype_sp A rfl rfl) (cubicA_map_residue A a b)
        (compRight (two_ne_zero_coe A hg) (disc_ne_zero_sp A hg rfl rfl)
          (monic_cubic_poly (a : K) (b : K)).ne_zero hφK
          ((s - t) • idTw (two_ne_zero_coe A hg) (disc_ne_zero_sp A hg rfl rfl) + π))) =
      uDeg (residue A a) (residue A b) (X ^ 3 + C (residue A a) * X + C (residue A b))
          (redTw A hg (cubicA A a b) (monic_cubicA A a b) rfl rfl
            (cubicA_map_subtype_sp A rfl rfl) (cubicA_map_residue A a b)
            ((s - t) • idTw (two_ne_zero_coe A hg) (disc_ne_zero_sp A hg rfl rfl) + π)) *
        uDeg (residue A a) (residue A b) (X ^ 3 + C (residue A a) * X + C (residue A b))
          (redTw A hg (cubicA A a b) (monic_cubicA A a b) rfl rfl
            (cubicA_map_subtype_sp A rfl rfl) (cubicA_map_residue A a b)
            (s • idTw (two_ne_zero_coe A hg) (disc_ne_zero_sp A hg rfl rfl) - π)) := hRM
  rw [hC hφK] at hRM'
  have hRMz := congrArg (fun k : ℕ ↦ (k : ℤ)) hRM'
  simp only [Nat.cast_mul] at hRMz
  rw [e3, hB, e2, hB, e1, hB, hBt] at hRMz
  -- `(s² − st + p)² = (s² − st + c)²`, both bases positive
  have hcp' : c = p := by
    have hpos1 : 0 < s ^ 2 - s * t + p := by linarith
    have hpos2 : 0 < s ^ 2 - s * t + c := by linarith
    have hfac : (s ^ 2 - s * t + p - (s ^ 2 - s * t + c)) *
        (s ^ 2 - s * t + p + (s ^ 2 - s * t + c)) = 0 := by
      ring_nf
      ring_nf at hRMz
      linarith
    rcases mul_eq_zero.mp hfac with h | h
    · linarith
    · linarith
  rw [hB, hBt, hcp']

end

end Aperanton.ReductionSqueeze
