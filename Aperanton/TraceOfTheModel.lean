/-
  Aperanton/TraceOfTheModel.lean

  THE MODEL OVER THE PRIME FIELD OF A LATTICE WITH A MULTIPLICATION `ω`, `ω² − tω + p = 0`, HAS TRACE `t`.

  Page: DOCS/III-THE-LANGLANDS-KERNEL-THE-HECKE-ALGEBRA-AT-A-PRIME-THE-SATAKE-TRANSFORM-IN-RANK-ONE-AND-THE-CENTRE-DUALITY.md,
  section 59, items TM1 to TM4, staked at c1e6da8c3f before this file existed.  Seat bb5b99c7, 2026-11-17.

  WHAT THIS FILE PROVES.
    TM1  `map_add_some`: for a map of fields `ψ` and two points of a Weierstrass curve with different abscissae,
         the sum of the image points on the image curve has the image coordinates of the sum.  With it:
         `twist_map` (the image of a twist is the twist of the images), `negY_twist`, `uDeg_some_map` (the degree
         of a point is kept by a map of the field of constants).
    TM2  `uDeg_frobTw_one_sub_idTw`: for a pair `(a₀, b₀)` over `ZMod p` and a field `k` of characteristic `p`, the
         degree over `k(x)` of `frobTw 1 − ι` on the image pair is `affinePoints p a₀ b₀ + 1`;
         `mem_tracePairsFinset_of_uDeg`: if that degree is `p + 1 − t`, the pair is in `tracePairsFinset p t`.
    TM3  `uDeg_conj_frob_sub_id`: in the setting of FM4, the degree of `frobTw 1 − ι` on the model is the degree
         of `frobTw w − ι` on `(a, b)`.
    TM4  `exists_frobenius_model`: for a lattice with a multiplication `ω`, `ω² − tω + p = 0`, a good model at a
         place of residue characteristic `p` with `ω` in its maximal ideal: a scalar `γ` and a pair over
         `ZMod p` such that the conjugate by the scaling of `γ` of the map of the reduced points of `ω` agrees
         with `frobTw 1` on the image pair, and the pair is in `tracePairsFinset p t`.

  WHAT IT DOES NOT PROVE.  The comparison of kernels; the forms; anything about `DeuringLiftAt`.
  Textbook mathematics, W = 0: the claim is the build.
-/
module

public import Mathlib
public import Aperanton.FrobeniusOnTheModel

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false

@[expose] public section

open Polynomial IsLocalRing
open scoped PeriodPair

namespace Aperanton.TraceOfTheModel

open Aperanton.ReductionOfPoints Aperanton.EvaluationValuation Aperanton.TwistDegree
  Aperanton.TwistComposition Aperanton.ReductionOfComposition Aperanton.ReductionOfValues
  Aperanton.WeierstrassAddition Aperanton.WeierstrassUniformization Aperanton.WeierstrassIsogeny
  Aperanton.MapsOfACurve Aperanton.ReductionOfLatticeMaps Aperanton.MapsOfTwoCurves
  Aperanton.FrobeniusOnTheModel

open Aperanton.HasseBound (cubicPoly embP frobPt iotaPt uDeg_frobPt_sub_iotaPt monic_cubicPoly)
open Aperanton.DeltaLaw (affinePoints frobTrace)
open Aperanton.DeuringGroupoidMass (tracePairsFinset)
open Aperanton.FrobeniusDescentAndDeuringLaw (fpEmb ratFuncFieldEmb ratFuncFieldEmb_algebraMap
  ratFunc_num_denom_map_fieldEmb)

noncomputable section

/-! ### A. TM1: a map of fields and the sum of two points -/

/-- On a twist the opposite of a point changes the sign of the ordinate. -/
theorem negY_twist {F : Type*} [Field F] (a b : F) (f : F[X]) (x y : RatFunc F) :
    (twist a b f).negY x y = -y :=
  negY_short _ _ x y

/-- The image of a twist under the map of the fields of rational functions is the twist of the images. -/
theorem twist_map {F K : Type*} [Field F] [Field K] (φ : F →+* K) (a b : F) (f : F[X]) :
    twist (φ a) (φ b) (f.map φ) = (twist a b f).map (ratFuncFieldEmb φ) := by
  have h4 : ratFuncFieldEmb φ
      (algebraMap F[X] (RatFunc F) (C a) * algebraMap F[X] (RatFunc F) f ^ 2) =
      algebraMap K[X] (RatFunc K) (C (φ a)) * algebraMap K[X] (RatFunc K) (f.map φ) ^ 2 := by
    rw [map_mul, map_pow, ratFuncFieldEmb_algebraMap, ratFuncFieldEmb_algebraMap, Polynomial.map_C]
  have h6 : ratFuncFieldEmb φ
      (algebraMap F[X] (RatFunc F) (C b) * algebraMap F[X] (RatFunc F) f ^ 3) =
      algebraMap K[X] (RatFunc K) (C (φ b)) * algebraMap K[X] (RatFunc K) (f.map φ) ^ 3 := by
    rw [map_mul, map_pow, ratFuncFieldEmb_algebraMap, ratFuncFieldEmb_algebraMap, Polynomial.map_C]
  ext
  · exact (map_zero (ratFuncFieldEmb φ)).symm
  · exact (map_zero (ratFuncFieldEmb φ)).symm
  · exact (map_zero (ratFuncFieldEmb φ)).symm
  · exact h4.symm
  · exact h6.symm

/-- The degree of a point of a twist is kept by a map of the field of constants. -/
theorem uDeg_some_map {F K : Type*} [Field F] [Field K] (φ : F →+* K) (a b : F) (f : F[X])
    (a' b' : K) (f' : K[X]) (hf : f' = f.map φ) {x y : RatFunc F}
    (h : (twist a b f).Nonsingular x y)
    (h' : (twist a' b' f').Nonsingular (ratFuncFieldEmb φ x) (ratFuncFieldEmb φ y)) :
    uDeg a' b' f' (WeierstrassCurve.Affine.Point.some _ _ h') =
      uDeg a b f (WeierstrassCurve.Affine.Point.some _ _ h) := by
  subst hf
  have e : ratFuncFieldEmb φ x / algebraMap K[X] (RatFunc K) (f.map φ) =
      ratFuncFieldEmb φ (x / algebraMap F[X] (RatFunc F) f) := by
    rw [map_div₀, ratFuncFieldEmb_algebraMap]
  have h1 : uDeg a' b' (f.map φ) (WeierstrassCurve.Affine.Point.some _ _ h') =
      max (ratFuncFieldEmb φ x / algebraMap K[X] (RatFunc K) (f.map φ)).num.natDegree
        (ratFuncFieldEmb φ x / algebraMap K[X] (RatFunc K) (f.map φ)).denom.natDegree := rfl
  have h2 : uDeg a b f (WeierstrassCurve.Affine.Point.some _ _ h) =
      max (x / algebraMap F[X] (RatFunc F) f).num.natDegree
        (x / algebraMap F[X] (RatFunc F) f).denom.natDegree := rfl
  rw [h1, h2, e, (ratFunc_num_denom_map_fieldEmb φ _).1, (ratFunc_num_denom_map_fieldEmb φ _).2,
    natDegree_map_eq_of_injective φ.injective, natDegree_map_eq_of_injective φ.injective]

/-- **TM1, the sum of two points under a map of fields.** For two points of `W₁` with different abscissae and
the two points of `W₂ = W₁.map ψ` with the image coordinates, the sum on `W₂` has the image coordinates of the
sum on `W₁`. -/
theorem map_add_some {K₁ K₂ : Type*} [Field K₁] [Field K₂] [DecidableEq K₁] [DecidableEq K₂]
    (ψ : K₁ →+* K₂) {W₁ : WeierstrassCurve.Affine K₁} {W₂ : WeierstrassCurve.Affine K₂}
    (hW : W₂ = W₁.map ψ) {x₁ y₁ x₂ y₂ : K₁} (h₁ : W₁.Nonsingular x₁ y₁)
    (h₂ : W₁.Nonsingular x₂ y₂) (hx : x₁ ≠ x₂) (k₁ : W₂.Nonsingular (ψ x₁) (ψ y₁))
    (k₂ : W₂.Nonsingular (ψ x₂) (ψ y₂)) :
    ∃ (x₃ y₃ : K₁) (h₃ : W₁.Nonsingular x₃ y₃) (k₃ : W₂.Nonsingular (ψ x₃) (ψ y₃)),
      WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ + WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ =
        WeierstrassCurve.Affine.Point.some x₃ y₃ h₃ ∧
      WeierstrassCurve.Affine.Point.some (ψ x₁) (ψ y₁) k₁ +
          WeierstrassCurve.Affine.Point.some (ψ x₂) (ψ y₂) k₂ =
        WeierstrassCurve.Affine.Point.some (ψ x₃) (ψ y₃) k₃ := by
  subst hW
  have hxy : ¬(x₁ = x₂ ∧ y₁ = W₁.negY x₂ y₂) := fun h => hx h.1
  have hxy' : ¬(ψ x₁ = ψ x₂ ∧ ψ y₁ = (W₁.map ψ).negY (ψ x₂) (ψ y₂)) :=
    fun h => hx (ψ.injective h.1)
  have ex : (W₁.map ψ).addX (ψ x₁) (ψ x₂) ((W₁.map ψ).slope (ψ x₁) (ψ x₂) (ψ y₁) (ψ y₂)) =
      ψ (W₁.addX x₁ x₂ (W₁.slope x₁ x₂ y₁ y₂)) := by
    rw [WeierstrassCurve.Affine.map_slope, WeierstrassCurve.Affine.map_addX]
  have ey : (W₁.map ψ).addY (ψ x₁) (ψ x₂) (ψ y₁)
      ((W₁.map ψ).slope (ψ x₁) (ψ x₂) (ψ y₁) (ψ y₂)) =
      ψ (W₁.addY x₁ x₂ y₁ (W₁.slope x₁ x₂ y₁ y₂)) := by
    rw [WeierstrassCurve.Affine.map_slope, WeierstrassCurve.Affine.map_addY]
  have k₃ := WeierstrassCurve.Affine.nonsingular_add k₁ k₂ hxy'
  rw [ex, ey] at k₃
  refine ⟨_, _, WeierstrassCurve.Affine.nonsingular_add h₁ h₂ hxy, k₃,
    WeierstrassCurve.Affine.Point.add_some hxy, ?_⟩
  rw [WeierstrassCurve.Affine.Point.add_some hxy']
  exact point_some_congr _ _ ex ey

/-! ### B. TM2: the trace from the degree over `k` -/

open Classical in
/-- **TM2.** For a pair over `ZMod p` and a field `k` of characteristic `p`, the degree over `k(x)` of the
Frobenius point less the identity point, on the image pair, is the number of affine points and one. -/
theorem uDeg_frobTw_one_sub_idTw (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) {k : Type*} [Field k]
    [CharP k p] [DecidableEq (RatFunc k)] (φ : ZMod p →+* k) (a₀ b₀ : ZMod p)
    (hd₀ : 4 * a₀ ^ 3 + 27 * b₀ ^ 2 ≠ 0) (h2 : (2 : k) ≠ 0)
    (hd' : 4 * (φ a₀) ^ 3 + 27 * (φ b₀) ^ 2 ≠ 0) (ha1 : (1 : k) ^ 4 * (φ a₀) ^ p = φ a₀)
    (hb1 : (1 : k) ^ 6 * (φ b₀) ^ p = φ b₀) :
    uDeg (φ a₀) (φ b₀) (X ^ 3 + C (φ a₀) * X + C (φ b₀))
      (frobTw p hp5 1 h2 hd' ha1 hb1 - idTw h2 hd') = affinePoints p a₀ b₀ + 1 := by
  have hf' : (X ^ 3 + C (φ a₀) * X + C (φ b₀) : k[X]) = (cubicPoly p a₀ b₀).map φ := by
    simp [cubicPoly]
  have hW : twist (φ a₀) (φ b₀) (X ^ 3 + C (φ a₀) * X + C (φ b₀)) =
      (twist a₀ b₀ (cubicPoly p a₀ b₀)).map (ratFuncFieldEmb φ) := by
    rw [hf']
    exact twist_map φ a₀ b₀ _
  -- the two points over the prime field
  obtain ⟨hF, eF⟩ : ∃ h, frobPt p hp5 hd₀ = WeierstrassCurve.Affine.Point.some
      (embP p (X ^ p * cubicPoly p a₀ b₀)) (embP p (cubicPoly p a₀ b₀ ^ ((p - 1) / 2 + 2))) h :=
    ⟨_, rfl⟩
  obtain ⟨hI, eI⟩ : ∃ h, iotaPt p hp5 hd₀ = WeierstrassCurve.Affine.Point.some
      (embP p (X * cubicPoly p a₀ b₀)) (embP p (cubicPoly p a₀ b₀ ^ 2)) h := ⟨_, rfl⟩
  have hIn : (twist a₀ b₀ (cubicPoly p a₀ b₀)).Nonsingular (embP p (X * cubicPoly p a₀ b₀))
      (-(embP p (cubicPoly p a₀ b₀ ^ 2))) := by
    have h := (WeierstrassCurve.Affine.nonsingular_neg _ _).mpr hI
    rwa [negY_twist] at h
  have eIn : -iotaPt p hp5 hd₀ = WeierstrassCurve.Affine.Point.some _ _ hIn := by
    rw [eI, WeierstrassCurve.Affine.Point.neg_some]
    exact point_some_congr _ _ rfl (negY_twist _ _ _ _ _)
  have hx : embP p (X ^ p * cubicPoly p a₀ b₀) ≠ embP p (X * cubicPoly p a₀ b₀) := by
    intro h
    have h1 := mul_right_cancel₀ (monic_cubicPoly p a₀ b₀).ne_zero
      (RatFunc.algebraMap_injective (ZMod p) h)
    have h3 := congrArg natDegree h1
    rw [natDegree_X_pow, natDegree_X] at h3
    omega
  -- the coordinates over `k` are the images
  have ex₁ : emb (C ((1 : k) ^ 2) * (X ^ p * (X ^ 3 + C (φ a₀) * X + C (φ b₀)))) =
      ratFuncFieldEmb φ (embP p (X ^ p * cubicPoly p a₀ b₀)) := by
    rw [ratFuncFieldEmb_algebraMap, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      ← hf', one_pow, C_1, one_mul]
    rfl
  have ey₁ : emb (C ((1 : k) ^ 3) * (X ^ 3 + C (φ a₀) * X + C (φ b₀)) ^ ((p - 1) / 2 + 2)) =
      ratFuncFieldEmb φ (embP p (cubicPoly p a₀ b₀ ^ ((p - 1) / 2 + 2))) := by
    rw [ratFuncFieldEmb_algebraMap, Polynomial.map_pow, ← hf', one_pow, C_1, one_mul]
    rfl
  have ex₂ : emb (X * (X ^ 3 + C (φ a₀) * X + C (φ b₀))) =
      ratFuncFieldEmb φ (embP p (X * cubicPoly p a₀ b₀)) := by
    rw [ratFuncFieldEmb_algebraMap, Polynomial.map_mul, Polynomial.map_X, ← hf']
    rfl
  have ey₂ : -emb ((X ^ 3 + C (φ a₀) * X + C (φ b₀)) ^ 2) =
      ratFuncFieldEmb φ (-(embP p (cubicPoly p a₀ b₀ ^ 2))) := by
    rw [map_neg, ratFuncFieldEmb_algebraMap, Polynomial.map_pow, ← hf']
    rfl
  have k₁ : (twist (φ a₀) (φ b₀) (X ^ 3 + C (φ a₀) * X + C (φ b₀))).Nonsingular
      (ratFuncFieldEmb φ (embP p (X ^ p * cubicPoly p a₀ b₀)))
      (ratFuncFieldEmb φ (embP p (cubicPoly p a₀ b₀ ^ ((p - 1) / 2 + 2)))) := by
    have h := nonsingular_frobTw p hp5 h2 hd' ha1 hb1
    rwa [ex₁, ey₁] at h
  have k₂ : (twist (φ a₀) (φ b₀) (X ^ 3 + C (φ a₀) * X + C (φ b₀))).Nonsingular
      (ratFuncFieldEmb φ (embP p (X * cubicPoly p a₀ b₀)))
      (ratFuncFieldEmb φ (-(embP p (cubicPoly p a₀ b₀ ^ 2)))) := by
    have h := (WeierstrassCurve.Affine.nonsingular_neg _ _).mpr (nonsingular_idTw h2 hd')
    rwa [negY_twist, ex₂, ey₂] at h
  have eK : frobTw p hp5 1 h2 hd' ha1 hb1 - idTw h2 hd' =
      WeierstrassCurve.Affine.Point.some _ _ k₁ + WeierstrassCurve.Affine.Point.some _ _ k₂ := by
    rw [sub_eq_add_neg]
    congr 1
    · exact point_some_congr _ _ ex₁ ey₁
    · show -WeierstrassCurve.Affine.Point.some _ _ (nonsingular_idTw h2 hd') = _
      rw [WeierstrassCurve.Affine.Point.neg_some]
      refine point_some_congr _ _ ex₂ ?_
      rw [negY_twist]
      exact ey₂
  obtain ⟨x₃, y₃, h₃, k₃, eF3, eK3⟩ := map_add_some (ratFuncFieldEmb φ) hW hF hIn hx k₁ k₂
  have e1 : frobPt p hp5 hd₀ - iotaPt p hp5 hd₀ =
      WeierstrassCurve.Affine.Point.some x₃ y₃ h₃ := by
    rw [sub_eq_add_neg, eIn, eF]
    exact eF3
  rw [eK, eK3, uDeg_some_map φ a₀ b₀ (cubicPoly p a₀ b₀) (φ a₀) (φ b₀) _ hf' h₃ k₃, ← e1]
  exact uDeg_frobPt_sub_iotaPt p hp5 hd₀

open Classical in
/-- **TM2, the trace.** If the degree over `k(x)` of the Frobenius point less the identity point is
`p + 1 − t`, the pair over `ZMod p` is in `tracePairsFinset p t`. -/
theorem mem_tracePairsFinset_of_uDeg (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) {k : Type*} [Field k]
    [CharP k p] [DecidableEq (RatFunc k)] (φ : ZMod p →+* k) (a₀ b₀ : ZMod p)
    (hd₀ : 4 * a₀ ^ 3 + 27 * b₀ ^ 2 ≠ 0) (h2 : (2 : k) ≠ 0)
    (hd' : 4 * (φ a₀) ^ 3 + 27 * (φ b₀) ^ 2 ≠ 0) (ha1 : (1 : k) ^ 4 * (φ a₀) ^ p = φ a₀)
    (hb1 : (1 : k) ^ 6 * (φ b₀) ^ p = φ b₀) {t : ℤ}
    (hdeg : (uDeg (φ a₀) (φ b₀) (X ^ 3 + C (φ a₀) * X + C (φ b₀))
      (frobTw p hp5 1 h2 hd' ha1 hb1 - idTw h2 hd') : ℤ) = (p : ℤ) + 1 - t) :
    (a₀, b₀) ∈ tracePairsFinset p t := by
  rw [uDeg_frobTw_one_sub_idTw p hp5 φ a₀ b₀ hd₀ h2 hd' ha1 hb1] at hdeg
  push_cast at hdeg
  unfold tracePairsFinset
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd₀, ?_⟩
  show (p : ℤ) - (affinePoints p a₀ b₀ : ℤ) = t
  linarith

/-! ### C. TM3: conjugation keeps the degree -/

section Conj

variable {k : Type*} [Field k] [DecidableEq k] [DecidableEq (RatFunc k)]

/-- **TM3, conjugation keeps the degree.** In the setting of FM4, the degree of the Frobenius point less the
identity point on the model is the degree of the twisted Frobenius point less the identity point on `(a, b)`. -/
theorem uDeg_conj_frob_sub_id [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p] (hp5 : 5 ≤ p)
    {a b a' b' w : k} (h2 : (2 : k) ≠ 0) (hd : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (hd' : 4 * a' ^ 3 + 27 * b' ^ 2 ≠ 0) (γ : k) (hγ : γ ≠ 0) (ha' : a' = γ ^ 4 * a)
    (hb' : b' = γ ^ 6 * b) (hab : a = γ⁻¹ ^ 4 * a') (hbb : b = γ⁻¹ ^ 6 * b')
    (hγw : γ ^ (p - 1) = w) (ha : w ^ 4 * a ^ p = a) (hb : w ^ 6 * b ^ p = b)
    (ha1 : (1 : k) ^ 4 * a' ^ p = a') (hb1 : (1 : k) ^ 6 * b' ^ p = b')
    {e : (short a b).Point →+ (short a b).Point}
    (he : AgreesH h2 hd (frobTw p hp5 w h2 hd ha hb) e)
    (hpos : 0 < uDeg a b (X ^ 3 + C a * X + C b) (frobTw p hp5 w h2 hd ha hb - idTw h2 hd)) :
    uDeg a' b' (X ^ 3 + C a' * X + C b') (frobTw p hp5 1 h2 hd' ha1 hb1 - idTw h2 hd') =
      uDeg a b (X ^ 3 + C a * X + C b) (frobTw p hp5 w h2 hd ha hb - idTw h2 hd) := by
  -- the two scalings, as pairs
  have cb := agreesH_scale h2 hd γ⁻¹ (inv_ne_zero hγ) hab hbb
  have cf := agreesH_scale h2 hd' γ hγ ha' hb'
  have hposb : 0 < uDeg a b (X ^ 3 + C a' * X + C b') (scalePt h2 hd γ⁻¹ hab hbb) := by
    rw [uDeg_scalePt h2 hd γ⁻¹ (inv_ne_zero hγ) hab hbb]
    exact one_pos
  -- the pair of `e − 1`
  have hid : AgreesH h2 hd (idTw h2 hd) (AddMonoidHom.id _) := agrees_one h2 hd
  have hsub : AgreesH h2 hd (frobTw p hp5 w h2 hd ha hb - idTw h2 hd) (e - AddMonoidHom.id _) := by
    have h := he.add hid.neg
    rwa [← sub_eq_add_neg, ← sub_eq_add_neg] at h
  have c1 := cb.comp hsub hposb
  have hdeg1 : uDeg a b (X ^ 3 + C a' * X + C b')
      (compRight h2 hd (monic_cubic_poly a' b').ne_zero hposb
        (frobTw p hp5 w h2 hd ha hb - idTw h2 hd)) =
      uDeg a b (X ^ 3 + C a * X + C b) (frobTw p hp5 w h2 hd ha hb - idTw h2 hd) := by
    rw [uDeg_compRight, uDeg_scalePt h2 hd γ⁻¹ (inv_ne_zero hγ) hab hbb, mul_one]
  have hpos2 : 0 < uDeg a b (X ^ 3 + C a' * X + C b')
      (compRight h2 hd (monic_cubic_poly a' b').ne_zero hposb
        (frobTw p hp5 w h2 hd ha hb - idTw h2 hd)) := by
    rw [hdeg1]
    exact hpos
  have c2 := c1.comp cf hpos2
  -- the pair of Frobenius less the identity on the model
  have hFr := agreesH_conj_frobTw p hp5 h2 hd hd' γ hγ ha' hb' hab hbb hγw ha hb ha1 hb1 he
  have hid' : AgreesH h2 hd' (idTw h2 hd') (AddMonoidHom.id _) := agrees_one h2 hd'
  have hsub' : AgreesH h2 hd' (frobTw p hp5 1 h2 hd' ha1 hb1 - idTw h2 hd')
      ((scaleMap h2 hd' γ hγ ha' hb').comp
        (e.comp (scaleMap h2 hd γ⁻¹ (inv_ne_zero hγ) hab hbb)) - AddMonoidHom.id _) := by
    have h := hFr.add hid'.neg
    rwa [← sub_eq_add_neg, ← sub_eq_add_neg] at h
  -- the two maps are equal
  have hmaps : (scaleMap h2 hd' γ hγ ha' hb').comp
      ((e - AddMonoidHom.id _).comp (scaleMap h2 hd γ⁻¹ (inv_ne_zero hγ) hab hbb)) =
      (scaleMap h2 hd' γ hγ ha' hb').comp
        (e.comp (scaleMap h2 hd γ⁻¹ (inv_ne_zero hγ) hab hbb)) - AddMonoidHom.id _ := by
    ext P
    have hforth : scaleMap h2 hd' γ hγ ha' hb' (scaleMap h2 hd γ⁻¹ (inv_ne_zero hγ) hab hbb P) =
        P := DFunLike.congr_fun (scaleMap_forth h2 hd hd' γ hγ ha' hb' hab hbb) P
    show scaleMap h2 hd' γ hγ ha' hb'
        (e (scaleMap h2 hd γ⁻¹ (inv_ne_zero hγ) hab hbb P) -
          scaleMap h2 hd γ⁻¹ (inv_ne_zero hγ) hab hbb P) =
      scaleMap h2 hd' γ hγ ha' hb' (e (scaleMap h2 hd γ⁻¹ (inv_ne_zero hγ) hab hbb P)) - P
    rw [map_sub, hforth]
  rw [hmaps] at c2
  have hpt := AgreesH.unique_point hd' hsub' c2
  rw [hpt, uDeg_compRight, uDeg_scalePt h2 hd' γ hγ ha' hb', one_mul, hdeg1]

end Conj

/-! ### D. TM4: the lattice -/

section Lattice

variable (A : ValuationSubring ℂ) [IsAlgClosed (ResidueField A)] {a b : A}

open Classical in
/-- **TM4, the lattice.** For a lattice with a multiplication `ω`, `ω² − tω + p = 0`, `t² < 4p`, `p ≥ 5` prime, a
good model at a place whose residue field is algebraically closed of characteristic `p`, and `ω` in the maximal
ideal: there are `γ ≠ 0` in the residue field and a pair `(a₀, b₀)` over `ZMod p`, not singular, with image
`(γ⁴ã, γ⁶b̃)`, such that the conjugate by the scaling of `γ` of the map of the reduced points of `ω` agrees with
the Frobenius point of the image pair, and `(a₀, b₀)` is in `tracePairsFinset p t`. -/
theorem exists_frobenius_model (hg : Good A a b) (L : PeriodPair) (ha : (a : ℂ) = aL L)
    (hb : (b : ℂ) = bL L) {ω : ℂ} (hω : ∀ z ∈ L.lattice, ω * z ∈ L.lattice) {t : ℤ} {p : ℕ}
    [Fact p.Prime] [CharP (ResidueField A) p] (hp : 0 < p) (hp5 : 5 ≤ p)
    (hlt : t ^ 2 < 4 * (p : ℤ)) (hq : ω ^ 2 - t * ω + p = 0) (wA : A) (hw : (wA : ℂ) = ω)
    (hw0 : residue A wA = 0) :
    ∃ (γ : ResidueField A) (a₀ b₀ : ZMod p) (hγ : γ ≠ 0)
      (hd' : 4 * (fpEmb (k := ResidueField A) p a₀) ^ 3 +
        27 * (fpEmb (k := ResidueField A) p b₀) ^ 2 ≠ 0)
      (ha' : fpEmb (k := ResidueField A) p a₀ = γ ^ 4 * residue A a)
      (hb' : fpEmb (k := ResidueField A) p b₀ = γ ^ 6 * residue A b)
      (hab : residue A a = γ⁻¹ ^ 4 * fpEmb (k := ResidueField A) p a₀)
      (hbb : residue A b = γ⁻¹ ^ 6 * fpEmb (k := ResidueField A) p b₀)
      (ha1 : (1 : ResidueField A) ^ 4 * (fpEmb (k := ResidueField A) p a₀) ^ p =
        fpEmb (k := ResidueField A) p a₀)
      (hb1 : (1 : ResidueField A) ^ 6 * (fpEmb (k := ResidueField A) p b₀) ^ p =
        fpEmb (k := ResidueField A) p b₀),
      4 * a₀ ^ 3 + 27 * b₀ ^ 2 ≠ 0 ∧
      AgreesH (hg.two_ne_zero (residue A)) hd'
        (frobTw p hp5 1 (hg.two_ne_zero (residue A)) hd' ha1 hb1)
        ((scaleMap (hg.two_ne_zero (residue A)) hd' γ hγ ha' hb').comp
          ((redMap A hg hg L L ha hb ha hb (isMap_of_quadratic L hω hp hq)).comp
            (scaleMap (hg.two_ne_zero (residue A)) (hg.disc_ne_zero (residue A)) γ⁻¹
              (inv_ne_zero hγ) hab hbb))) ∧
      (a₀, b₀) ∈ tracePairsFinset p t := by
  obtain ⟨α, β, Y, hns, hα, eφ⟩ := exists_affine_abscissa A hg L ha hb hω hp hlt hq wA hw hw0
  have h2k := hg.two_ne_zero (residue A)
  have hdk := hg.disc_ne_zero (residue A)
  obtain ⟨hβ, wk, hwk, hw2, ha_rel, hb_rel, hY⟩ := shape_of_inseparable p hp5 hdk hα hns.1
  subst hβ
  -- the reduced point of `ω` is the twisted Frobenius point
  have hφ : redTw A hg (cubicA A a b) (monic_cubicA A a b) ha hb (cubicA_map_subtype_sp A ha hb)
      (cubicA_map_residue A a b) (isMap_of_quadratic L hω hp hq).pointC =
      frobTw p hp5 wk h2k hdk ha_rel hb_rel := by
    rw [eφ]
    refine point_some_congr _ _ ?_ hY
    rw [← hw2, map_zero, add_zero, ← map_mul, mul_assoc]
  have he : AgreesH h2k hdk (frobTw p hp5 wk h2k hdk ha_rel hb_rel)
      (redMap A hg hg L L ha hb ha hb (isMap_of_quadratic L hω hp hq)) := by
    rw [← hφ]
    exact agreesH_redMap A hg hg L L ha hb ha hb (isMap_of_quadratic L hω hp hq)
  -- the model
  obtain ⟨γ, a₀, b₀, hγ, hγw, hd₀, ha₀, hb₀⟩ := exists_model p hdk hwk ha_rel hb_rel
  obtain ⟨hab, hbb⟩ := scale_back_eqs hγ ha₀ hb₀
  have hd' : 4 * (fpEmb (k := ResidueField A) p a₀) ^ 3 +
      27 * (fpEmb (k := ResidueField A) p b₀) ^ 2 ≠ 0 := by
    intro h0
    apply hd₀
    apply (fpEmb (k := ResidueField A) p).injective
    simp only [map_add, map_mul, map_pow, map_ofNat, map_zero]
    exact h0
  have ha1 : (1 : ResidueField A) ^ 4 * (fpEmb (k := ResidueField A) p a₀) ^ p =
      fpEmb (k := ResidueField A) p a₀ := by rw [one_pow, one_mul, fpEmb_pow]
  have hb1 : (1 : ResidueField A) ^ 6 * (fpEmb (k := ResidueField A) p b₀) ^ p =
      fpEmb (k := ResidueField A) p b₀ := by rw [one_pow, one_mul, fpEmb_pow]
  refine ⟨γ, a₀, b₀, hγ, hd', ha₀, hb₀, hab, hbb, ha1, hb1, hd₀, ?_, ?_⟩
  · exact agreesH_conj_frobTw p hp5 h2k hdk hd' γ hγ ha₀ hb₀ hab hbb hγw ha_rel hb_rel ha1 hb1 he
  · -- the degree of the reduction of `π − ι`, by F3 at `(−1, 1)`
    have hF3 := uDeg_redTw_order A hg L ha hb hω hp hlt hq (-1) 1
    rw [neg_one_zsmul, one_zsmul, map_add, map_neg, redTw_idTw A hg ha hb, hφ,
      neg_add_eq_sub] at hF3
    have hval : (0 : ℤ) < (-1) ^ 2 + (-1) * 1 * t + 1 ^ 2 * (p : ℤ) := by
      by_contra hneg
      have h3 : (p : ℤ) + 1 ≤ t := by linarith
      have h4 : ((p : ℤ) + 1) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
      nlinarith [sq_nonneg ((p : ℤ) - 1)]
    have hpos : 0 < uDeg (residue A a) (residue A b)
        (X ^ 3 + C (residue A a) * X + C (residue A b))
        (frobTw p hp5 wk h2k hdk ha_rel hb_rel - idTw h2k hdk) := by
      have h5 : (0 : ℤ) < (uDeg (residue A a) (residue A b)
          (X ^ 3 + C (residue A a) * X + C (residue A b))
          (frobTw p hp5 wk h2k hdk ha_rel hb_rel - idTw h2k hdk) : ℤ) := hF3 ▸ hval
      exact_mod_cast h5
    have hconj := uDeg_conj_frob_sub_id p hp5 h2k hdk hd' γ hγ ha₀ hb₀ hab hbb hγw ha_rel hb_rel
      ha1 hb1 he hpos
    refine mem_tracePairsFinset_of_uDeg p hp5 (fpEmb (k := ResidueField A) p) a₀ b₀ hd₀ h2k hd'
      ha1 hb1 ?_
    rw [hconj]
    exact hF3.trans (by ring)

end Lattice

end

end Aperanton.TraceOfTheModel
