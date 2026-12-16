/-
  Aperanton/EichlerSelbergTwelve.lean

  THE EICHLER–SELBERG TRACE FORMULA AT WEIGHT 12 AND LEVEL ONE AT EVERY PRIME `p`, AND THE WELD OF `R2` AND `KH` TO
  `DeltaLaw.LawAt p` (BOTH TWO-SIDED AND ONE-SIDED).

  Page: DOCS/III-THE-LANGLANDS-KERNEL-THE-HECKE-ALGEBRA-AT-A-PRIME-THE-SATAKE-TRANSFORM-IN-RANK-ONE-AND-THE-CENTRE-DUALITY.md,
  section 21, items ES1 and ES2 (closing R2 and KH in full), staked at 190584fb7c before this file existed.

  WHAT THIS FILE PROVES.
    ES1  `traceFormulaTwelve_of_prime`: for every prime `p`, `Aperanton.DeltaLaw.TraceFormulaTwelve p` holds:
           `(tauZ p : ℚ) = -1 - (1 / 2) * ∑_{t² < 4p} heckeSeq t p 10 * hurwitzH (4p - t²)`.
         Proved by intertwining Popa–Zagier's Proposition A (`PA1`) with the weight-`(-10)` slash action on `UHP`,
         evaluating on `g₀(z) = -1` (`e0C`, eigenvalue `1 + p¹¹`) and on the Eichler integral `eichlerG` (`EB2`–`EB3`,
         `pVec` and `conjPVec`, eigenvalue `tau p`), computing `tr(pzTtilde p | W₁₀) = 1 + p¹¹ + 2 * tauZ p` via the
         invertible period basis matrix `periodBasisMat` (`EB4`) and Proposition 3 (`PA2`), and equating with the
         `Sym¹⁰` trace (`PA3`).
    ES2  `nonsingular_weierstrass_card_eq`, `HasseAt`, `lawAt_of_deuringCount_and_hasse`, and
         `lawAt_of_one_sided_deuring_and_hasse`: because `traceFormulaTwelve_of_prime` and `kroneckerHurwitz_of_prime`
         are now unconditional theorems at every prime `p`, `DeltaLaw.LawAt p` at any prime `p ≥ 5` follows immediately
         from `HasseAt p` together with `(∀ t, t² < 4p → DeuringCount p t)` — OR from `HasseAt p` together with
         EITHER one-sided inequality across `t² < 4p` (`N_p(t) ≤ D_p(t)` or `D_p(t) ≤ N_p(t)`), plus Birch–KAMPYLE
         tenth-moment equivalence `birchKampyleLawAt_iff_lawAt` with Catalan ballot coefficients `[1, 9, 35, 75, 90, 42]`.

  Textbook mathematics (Eichler 1955; Selberg 1956; Eichler 1957; Shimura 1959; Birch 1968; Popa–Zagier 2020), W = 0:
  the claim is the build.
-/
module

public import Mathlib
public import Aperanton.EichlerBridgeTwelve
public import Aperanton.PopaZagierAlgebra

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false

@[expose] public section

namespace Aperanton.EichlerSelbergTwelve

open Finset Matrix
open Aperanton.HeckeSatake Aperanton.DiscriminantEigen Aperanton.DeltaLaw
open Aperanton.EichlerBridgeTwelve Aperanton.PopaZagierCones Aperanton.PopaZagierAlgebra

/-! ### ES1: Weight-`(-10)` slash action on `UHP`, intertwining with `V₁₀ ⊗ ℂ`, and `TraceFormulaTwelve p` -/

/-- Weight-`(-10)` right slash action `(f ∣_{-10} M)(z) = (c z + d)^{10} f((a z + b)/(c z + d))` on `ℂ → ℂ`. -/
noncomputable def slashM10 (f : ℂ → ℂ) (M : Mat2Z) (z : ℂ) : ℂ :=
  ((M.c : ℂ) * z + (M.d : ℂ)) ^ 10 *
    f (((M.a : ℂ) * z + (M.b : ℂ)) / ((M.c : ℂ) * z + (M.d : ℂ)))

/-- Degree-`≤ 10` polynomial evaluation `∑_{j=0}^{10} v_j z^{10 - j}` on `ℂ`. -/
def evalPoly10C (v : Fin 11 → ℂ) (z : ℂ) : ℂ :=
  ∑ j : Fin 11, v j * z ^ (10 - j.val)

theorem denom_ne_zero_of_det_pos {M : Mat2Z} (hd : 0 < M.det) {z : ℂ} (hz : z ∈ UHP) :
    (M.c : ℂ) * z + (M.d : ℂ) ≠ 0 := by
  intro h0
  change 0 < z.im at hz
  have him : ((M.c : ℂ) * z + (M.d : ℂ)).im = 0 := by rw [h0, Complex.zero_im]
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
    zero_mul, add_zero] at him
  have hc0 : M.c = 0 := by
    have : (M.c : ℝ) = 0 := (mul_eq_zero.mp him).resolve_right hz.ne'
    exact_mod_cast this
  rw [hc0, Int.cast_zero, zero_mul, zero_add] at h0
  have hd0 : M.d = 0 := by exact_mod_cast h0
  unfold Mat2Z.det at hd
  rw [hc0, hd0] at hd
  omega

theorem moebius_mem_UHP_of_det_pos {M : Mat2Z} (hd : 0 < M.det) {z : ℂ} (hz : z ∈ UHP) :
    ((M.a : ℂ) * z + (M.b : ℂ)) / ((M.c : ℂ) * z + (M.d : ℂ)) ∈ UHP := by
  have hden : (M.c : ℂ) * z + (M.d : ℂ) ≠ 0 := denom_ne_zero_of_det_pos hd hz
  change 0 < (((M.a : ℂ) * z + (M.b : ℂ)) / ((M.c : ℂ) * z + (M.d : ℂ))).im
  change 0 < z.im at hz
  rw [Complex.div_im, ← sub_div]
  refine div_pos ?_ (Complex.normSq_pos.mpr hden)
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.intCast_re, Complex.intCast_im, zero_mul, sub_zero, add_zero]
  have hdetR : (0 : ℝ) < (M.a : ℝ) * (M.d : ℝ) - (M.b : ℝ) * (M.c : ℝ) := by
    unfold Mat2Z.det at hd
    exact_mod_cast hd
  have hid : ((M.a : ℝ) * z.im) * ((M.c : ℝ) * z.re + (M.d : ℝ)) -
      ((M.a : ℝ) * z.re + (M.b : ℝ)) * ((M.c : ℝ) * z.im) =
      ((M.a : ℝ) * (M.d : ℝ) - (M.b : ℝ) * (M.c : ℝ)) * z.im := by ring
  rw [hid]
  exact mul_pos hdetR hz

theorem slashM10_neg (f : ℂ → ℂ) {M : Mat2Z} (hd : 0 < M.det) {z : ℂ} (hz : z ∈ UHP) :
    slashM10 f M.neg z = slashM10 f M z := by
  have hden : (M.c : ℂ) * z + (M.d : ℂ) ≠ 0 := denom_ne_zero_of_det_pos hd hz
  unfold slashM10 Mat2Z.neg; dsimp
  push_cast
  have hden_neg : -((M.c : ℂ) * z + (M.d : ℂ)) ≠ 0 := neg_ne_zero.mpr hden
  have hpow : (- (M.c : ℂ) * z + -(M.d : ℂ)) ^ 10 = ((M.c : ℂ) * z + (M.d : ℂ)) ^ 10 := by ring
  have harg : (-(M.a : ℂ) * z + -(M.b : ℂ)) / (-(M.c : ℂ) * z + -(M.d : ℂ)) =
      ((M.a : ℂ) * z + (M.b : ℂ)) / ((M.c : ℂ) * z + (M.d : ℂ)) := by
    have h1 : -(M.c : ℂ) * z + -(M.d : ℂ) = -((M.c : ℂ) * z + (M.d : ℂ)) := by ring
    have h2 : -(M.a : ℂ) * z + -(M.b : ℂ) = -((M.a : ℂ) * z + (M.b : ℂ)) := by ring
    rw [h1, h2, neg_div_neg_eq]
  rw [hpow, harg]

theorem slashM10_norm (f : ℂ → ℂ) {M : Mat2Z} (hd : 0 < M.det) {z : ℂ} (hz : z ∈ UHP) :
    slashM10 f M.norm z = slashM10 f M z := by
  unfold Mat2Z.norm
  split_ifs
  · rfl
  · exact slashM10_neg f hd hz

theorem slashM10_mul (f : ℂ → ℂ) {M₁ M₂ : Mat2Z} (hd₁ : 0 < M₁.det) (hd₂ : 0 < M₂.det)
    {z : ℂ} (hz : z ∈ UHP) :
    slashM10 (fun w ↦ slashM10 f M₁ w) M₂ z = slashM10 f (M₁.mul M₂) z := by
  have hden₂ : (M₂.c : ℂ) * z + (M₂.d : ℂ) ≠ 0 := denom_ne_zero_of_det_pos hd₂ hz
  have hz₂ : ((M₂.a : ℂ) * z + (M₂.b : ℂ)) / ((M₂.c : ℂ) * z + (M₂.d : ℂ)) ∈ UHP :=
    moebius_mem_UHP_of_det_pos hd₂ hz
  have hden₁ : (M₁.c : ℂ) * (((M₂.a : ℂ) * z + (M₂.b : ℂ)) / ((M₂.c : ℂ) * z + (M₂.d : ℂ))) + (M₁.d : ℂ) ≠ 0 :=
    denom_ne_zero_of_det_pos hd₁ hz₂
  have hden₁₂ : ((M₁.mul M₂).c : ℂ) * z + ((M₁.mul M₂).d : ℂ) ≠ 0 :=
    denom_ne_zero_of_det_pos (by rw [Mat2Z.det_mul]; exact mul_pos hd₁ hd₂) hz
  unfold slashM10 Mat2Z.mul; dsimp
  push_cast
  set w₂ := (M₂.c : ℂ) * z + (M₂.d : ℂ)
  set u₂ := (M₂.a : ℂ) * z + (M₂.b : ℂ)
  have hw_div : w₂ * (u₂ / w₂) = u₂ := mul_div_cancel₀ u₂ hden₂
  have hprod_den : w₂ * ((M₁.c : ℂ) * (u₂ / w₂) + (M₁.d : ℂ)) =
      ((M₁.c : ℂ) * (M₂.a : ℂ) + (M₁.d : ℂ) * (M₂.c : ℂ)) * z +
        ((M₁.c : ℂ) * (M₂.b : ℂ) + (M₁.d : ℂ) * (M₂.d : ℂ)) := by
    calc w₂ * ((M₁.c : ℂ) * (u₂ / w₂) + (M₁.d : ℂ))
      _ = (M₁.c : ℂ) * (w₂ * (u₂ / w₂)) + w₂ * (M₁.d : ℂ) := by ring
      _ = (M₁.c : ℂ) * u₂ + w₂ * (M₁.d : ℂ) := by rw [hw_div]
      _ = _ := by dsimp [u₂, w₂]; ring
  have hprod_num : w₂ * ((M₁.a : ℂ) * (u₂ / w₂) + (M₁.b : ℂ)) =
      ((M₁.a : ℂ) * (M₂.a : ℂ) + (M₁.b : ℂ) * (M₂.c : ℂ)) * z +
        ((M₁.a : ℂ) * (M₂.b : ℂ) + (M₁.b : ℂ) * (M₂.d : ℂ)) := by
    calc w₂ * ((M₁.a : ℂ) * (u₂ / w₂) + (M₁.b : ℂ))
      _ = (M₁.a : ℂ) * (w₂ * (u₂ / w₂)) + w₂ * (M₁.b : ℂ) := by ring
      _ = (M₁.a : ℂ) * u₂ + w₂ * (M₁.b : ℂ) := by rw [hw_div]
      _ = _ := by dsimp [u₂, w₂]; ring
  have harg : ((M₁.a : ℂ) * (u₂ / w₂) + (M₁.b : ℂ)) / ((M₁.c : ℂ) * (u₂ / w₂) + (M₁.d : ℂ)) =
      (((M₁.a : ℂ) * (M₂.a : ℂ) + (M₁.b : ℂ) * (M₂.c : ℂ)) * z +
        ((M₁.a : ℂ) * (M₂.b : ℂ) + (M₁.b : ℂ) * (M₂.d : ℂ))) /
      (((M₁.c : ℂ) * (M₂.a : ℂ) + (M₁.d : ℂ) * (M₂.c : ℂ)) * z +
        ((M₁.c : ℂ) * (M₂.b : ℂ) + (M₁.d : ℂ) * (M₂.d : ℂ))) := by
    rw [← hprod_num, ← hprod_den, mul_div_mul_left _ _ hden₂]
  have hpow : w₂ ^ 10 * ((M₁.c : ℂ) * (u₂ / w₂) + (M₁.d : ℂ)) ^ 10 =
      (((M₁.c : ℂ) * (M₂.a : ℂ) + (M₁.d : ℂ) * (M₂.c : ℂ)) * z +
        ((M₁.c : ℂ) * (M₂.b : ℂ) + (M₁.d : ℂ) * (M₂.d : ℂ))) ^ 10 := by
    rw [← mul_pow, hprod_den]
  rw [← mul_assoc, hpow, harg]

/-- Cast `(matOfZ M)` from `ℚ` to `ℂ`. -/
noncomputable def matOfZC (M : Mat2Z) : Matrix (Fin 11) (Fin 11) ℂ :=
  (matOfZ M).map (Rat.castHom ℂ)

/-- Cast `matRp ξ` from `ℚ` to `ℂ`. -/
noncomputable def matRpC (ξ : Rp) : Matrix (Fin 11) (Fin 11) ℂ :=
  (matRp ξ).map (Rat.castHom ℂ)

private theorem mulLinStep_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (p q : R) :
    ∀ (k : ℕ) (f : ℕ → R) (i : ℕ),
      φ (((mulLinStep p q)^[k] f) i) = ((mulLinStep (φ p) (φ q))^[k] (fun r ↦ φ (f r))) i
  | 0, f, i => rfl
  | k + 1, f, i => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    cases i with
    | zero =>
      simp only [mulLinStep, map_mul]
      rw [mulLinStep_map φ p q k f 0]
    | succ r =>
      simp only [mulLinStep, map_add, map_mul]
      rw [mulLinStep_map φ p q k f (r + 1), mulLinStep_map φ p q k f r]

private theorem matOfZC_eq_sym10Mat (M : Mat2Z) :
    matOfZC M = sym10Mat (M.a : ℂ) (M.b : ℂ) (M.c : ℂ) (M.d : ℂ) := by
  ext i j
  unfold matOfZC matOfZ sym10Mat sym10Col
  simp only [Matrix.map_apply, Matrix.of_apply]
  let φ : ℚ →+* ℂ := Rat.castHom ℂ
  have h1 := mulLinStep_map φ (M.c : ℚ) (M.d : ℚ) j.val
    ((mulLinStep (M.a : ℚ) (M.b : ℚ))^[10 - j.val] (fun k ↦ if k = 0 then 1 else 0)) i.val
  have hinit : (fun r : ℕ ↦ φ (if r = 0 then (1 : ℚ) else 0)) =
      (fun k : ℕ ↦ if k = 0 then (1 : ℂ) else 0) := by
    funext k; split_ifs <;> simp [φ]
  have h2 : (fun r : ℕ ↦ φ (((mulLinStep (M.a : ℚ) (M.b : ℚ))^[10 - j.val]
      (fun k ↦ if k = 0 then (1 : ℚ) else 0)) r)) =
      (mulLinStep (φ (M.a : ℚ)) (φ (M.b : ℚ)))^[10 - j.val] (fun k ↦ if k = 0 then 1 else 0) := by
    funext r
    rw [mulLinStep_map φ (M.a : ℚ) (M.b : ℚ) (10 - j.val) _ r, hinit]
  rw [h1, h2]
  simp [φ]

theorem slashM10_evalPoly10C (v : Fin 11 → ℂ) {M : Mat2Z} (hd : 0 < M.det) {z : ℂ} (hz : z ∈ UHP) :
    slashM10 (evalPoly10C v) M z = evalPoly10C ((matOfZC M).mulVec v) z := by
  have hden : (M.c : ℂ) * z + (M.d : ℂ) ≠ 0 := denom_ne_zero_of_det_pos hd hz
  have hev_z1 : ∀ w : Fin 11 → ℂ, evalPoly10C w z = evalHomog10R w z 1 := by
    intro w; unfold evalPoly10C evalHomog10R
    refine Finset.sum_congr rfl fun j _ ↦ by simp
  rw [hev_z1 ((matOfZC M).mulVec v), matOfZC_eq_sym10Mat, sym10_evalHomog10]
  unfold slashM10 evalPoly10C evalHomog10R
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : j.val ≤ 10 := Nat.lt_succ_iff.mp j.isLt
  set u := (M.a : ℂ) * z + (M.b : ℂ)
  set w := (M.c : ℂ) * z + (M.d : ℂ)
  have hsplit : w ^ 10 = w ^ (10 - j.val) * w ^ j.val := by
    rw [← pow_add, Nat.sub_add_cancel hj]
  have hdiv_pow : w ^ (10 - j.val) * (u / w) ^ (10 - j.val) = u ^ (10 - j.val) := by
    rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero _ hden)]
  calc w ^ 10 * (v j * (u / w) ^ (10 - j.val))
    _ = v j * (w ^ (10 - j.val) * (u / w) ^ (10 - j.val)) * w ^ j.val := by rw [hsplit]; ring
    _ = v j * (M.a * z + M.b * 1) ^ (10 - j.val) * (M.c * z + M.d * 1) ^ j.val := by
      rw [hdiv_pow]; dsimp [u, w]; ring

/-- Extend `slashM10` linearly to the formal group ring `Rp = CanonMat →₀ ℚ`. -/
noncomputable def slashRp (f : ℂ → ℂ) (ξ : Rp) (z : ℂ) : ℂ :=
  ξ.sum fun M c ↦ (c : ℂ) * slashM10 f M.1 z

theorem slashRp_add (f : ℂ → ℂ) (ξ η : Rp) (z : ℂ) :
    slashRp f (ξ + η) z = slashRp f ξ z + slashRp f η z := by
  unfold slashRp
  exact Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by push_cast; ring)

theorem slashRp_sub (f : ℂ → ℂ) (ξ η : Rp) (z : ℂ) :
    slashRp f (ξ - η) z = slashRp f ξ z - slashRp f η z := by
  have hneg : ∀ ζ : Rp, slashRp f (-ζ) z = -slashRp f ζ z := by
    intro ζ; unfold slashRp
    rw [Finsupp.sum_neg_index (fun _ ↦ by simp)]
    unfold Finsupp.sum; rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun M _ ↦ by push_cast; ring
  rw [sub_eq_add_neg, slashRp_add, hneg, sub_eq_add_neg]

theorem slashRp_lAct (f : ℂ → ℂ) (e : CanonMat ≃ CanonMat) (G : Mat2Z) (hdG : G.det = 1)
    (he : ∀ M : CanonMat, (e M).1 = (G.mul M.1).norm) (ξ : Rp) {z : ℂ} (hz : z ∈ UHP) :
    slashRp f (actEquiv e ξ) z = slashRp (fun w ↦ slashM10 f G w) ξ z := by
  unfold slashRp actEquiv
  change (Finsupp.mapDomain e ξ).sum (fun M c ↦ (c : ℂ) * slashM10 f M.1 z) = _
  rw [Finsupp.sum_mapDomain_index (fun _ ↦ by simp) (fun _ _ _ ↦ by push_cast; ring)]
  unfold Finsupp.sum
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  dsimp only
  have hdGM : 0 < (G.mul M.1).det := by rw [Mat2Z.det_mul, hdG, one_mul]; exact M.2.1
  rw [he M, slashM10_norm f hdGM hz, ← slashM10_mul f (by omega) M.2.1 hz]

theorem slashRp_rAct (f : ℂ → ℂ) (e : CanonMat ≃ CanonMat) (G : Mat2Z) (hdG : G.det = 1)
    (he : ∀ M : CanonMat, (e M).1 = (M.1.mul G).norm) (ξ : Rp) {z : ℂ} (hz : z ∈ UHP) :
    slashRp f (actEquiv e ξ) z = slashM10 (fun w ↦ slashRp f ξ w) G z := by
  unfold slashRp actEquiv
  change (Finsupp.mapDomain e ξ).sum (fun M c ↦ (c : ℂ) * slashM10 f M.1 z) = _
  rw [Finsupp.sum_mapDomain_index (fun _ ↦ by simp) (fun _ _ _ ↦ by push_cast; ring)]
  unfold Finsupp.sum
  have hG : slashM10 (fun w ↦ ∑ x ∈ ξ.support, (ξ x : ℂ) * slashM10 f x.1 w) G z =
      ∑ x ∈ ξ.support, (ξ x : ℂ) * (((G.c : ℂ) * z + (G.d : ℂ)) ^ 10 *
        slashM10 f x.1 (((G.a : ℂ) * z + (G.b : ℂ)) / ((G.c : ℂ) * z + (G.d : ℂ)))) := by
    unfold slashM10
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hG]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  dsimp only
  have hdMG : 0 < (M.1.mul G).det := by rw [Mat2Z.det_mul, hdG, mul_one]; exact M.2.1
  rw [he M, slashM10_norm f hdMG hz, ← slashM10_mul f M.2.1 (by omega) hz]
  rfl

theorem slashRp_evalPoly10C (v : Fin 11 → ℂ) (ξ : Rp) {z : ℂ} (hz : z ∈ UHP) :
    slashRp (evalPoly10C v) ξ z = evalPoly10C ((matRpC ξ).mulVec v) z := by
  unfold slashRp matRpC matRp Finsupp.sum evalPoly10C
  have h1 : ∀ M ∈ ξ.support,
      (ξ M : ℂ) * slashM10 (fun w ↦ ∑ j : Fin 11, v j * w ^ (10 - j.val)) M.1 z =
      ∑ j : Fin 11, ((ξ M : ℂ) * ((matOfZC M.1).mulVec v j)) * z ^ (10 - j.val) := by
    intro M _
    have hs := slashM10_evalPoly10C v M.2.1 hz
    unfold evalPoly10C at hs
    rw [hs, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_mul]
  congr 1
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun M _ ↦ ?_
  unfold matOfZC
  simp only [Matrix.map_apply, eq_ratCast]
  ring

/-- **Popa–Zagier Proposition A intertwining on `UHP`:**
for every `1`-periodic `g : ℂ → ℂ` and every prime `p`,
`(eichlerPeriod10 g ∣ pzTtilde p)(z) = eichlerPeriod10 (g ∣ TpInf p) z` on `UHP`. -/
theorem slashRp_eichlerPeriod10_eq {p : ℕ} (hp : p.Prime) (g : ℂ → ℂ)
    (hper : ∀ w ∈ UHP, g (w + 1) = g w) {z : ℂ} (hz : z ∈ UHP) :
    slashRp (eichlerPeriod10 g) (pzTtilde p) z =
      eichlerPeriod10 (fun w ↦ slashRp g (TpInf p) w) z := by
  obtain ⟨Q, _, hA⟩ := pz_propA_of_prime hp
  have hdS : matS.det = 1 := by decide
  have hdT : matT.det = 1 := by decide
  have hS_slash : ∀ (h : ℂ → ℂ) (w : ℂ), w ∈ UHP →
      slashM10 h matS w = w ^ 10 * h (-w⁻¹) := by
    intro h w hw
    have hw_ne : w ≠ 0 := uhp_ne_zero hw
    unfold slashM10 matS; dsimp
    push_cast
    have harg : (0 * w + (-1 : ℂ)) / (1 * w + 0) = -w⁻¹ := by field_simp [hw_ne]; ring
    rw [harg]; ring
  have hT_slash : ∀ w ∈ UHP, slashM10 g matT w = g w := by
    intro w hw
    unfold slashM10 matT; dsimp
    push_cast
    have harg : (1 * w + (1 : ℂ)) / (0 * w + 1) = w + 1 := by ring
    have hpow : (0 * w + (1 : ℂ)) ^ 10 = 1 := by ring
    rw [hpow, one_mul, harg, hper w hw]
  have hRHS0 : slashRp g (Q - lT Q) z = 0 := by
    rw [slashRp_sub, lT, slashRp_lAct g equivLeftT matT hdT (fun _ ↦ rfl) Q hz]
    unfold slashRp Finsupp.sum
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun M _ ↦ ?_
    have hMw : ((M.1.a : ℂ) * z + (M.1.b : ℂ)) / ((M.1.c : ℂ) * z + (M.1.d : ℂ)) ∈ UHP :=
      moebius_mem_UHP_of_det_pos M.2.1 hz
    dsimp only
    change (Q M : ℂ) * (((M.1.c : ℂ) * z + (M.1.d : ℂ)) ^ 10 *
        g (((M.1.a : ℂ) * z + (M.1.b : ℂ)) / ((M.1.c : ℂ) * z + (M.1.d : ℂ)))) -
      (Q M : ℂ) * (((M.1.c : ℂ) * z + (M.1.d : ℂ)) ^ 10 *
        slashM10 g matT (((M.1.a : ℂ) * z + (M.1.b : ℂ)) / ((M.1.c : ℂ) * z + (M.1.d : ℂ)))) = 0
    rw [hT_slash _ hMw, sub_self]
  have heval := congrArg (fun ξ ↦ slashRp g ξ z) hA
  rw [hRHS0, slashRp_sub, slashRp_sub, slashRp_sub] at heval
  have hlS_eq : slashRp g (lS (pzTtilde p)) z =
      slashRp (fun w ↦ slashM10 g matS w) (pzTtilde p) z :=
    slashRp_lAct g equivLeftS matS hdS (fun _ ↦ rfl) (pzTtilde p) hz
  have hrS_eq : slashRp g (rS (TpInf p)) z =
      slashM10 (fun w ↦ slashRp g (TpInf p) w) matS z :=
    slashRp_rAct g equivRightS matS hdS (fun _ ↦ rfl) (TpInf p) hz
  have hdiff_per : slashRp g (pzTtilde p) z - slashRp (fun w ↦ slashM10 g matS w) (pzTtilde p) z =
      slashRp (eichlerPeriod10 g) (pzTtilde p) z := by
    unfold slashRp Finsupp.sum
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun M _ ↦ ?_
    have hMw : ((M.1.a : ℂ) * z + (M.1.b : ℂ)) / ((M.1.c : ℂ) * z + (M.1.d : ℂ)) ∈ UHP :=
      moebius_mem_UHP_of_det_pos M.2.1 hz
    dsimp only
    change ((pzTtilde p) M : ℂ) * (((M.1.c : ℂ) * z + (M.1.d : ℂ)) ^ 10 *
        g (((M.1.a : ℂ) * z + (M.1.b : ℂ)) / ((M.1.c : ℂ) * z + (M.1.d : ℂ)))) -
      ((pzTtilde p) M : ℂ) * (((M.1.c : ℂ) * z + (M.1.d : ℂ)) ^ 10 *
        slashM10 g matS (((M.1.a : ℂ) * z + (M.1.b : ℂ)) / ((M.1.c : ℂ) * z + (M.1.d : ℂ)))) =
      ((pzTtilde p) M : ℂ) * (((M.1.c : ℂ) * z + (M.1.d : ℂ)) ^ 10 *
        eichlerPeriod10 g (((M.1.a : ℂ) * z + (M.1.b : ℂ)) / ((M.1.c : ℂ) * z + (M.1.d : ℂ))))
    rw [hS_slash g _ hMw]
    unfold eichlerPeriod10
    ring
  rw [hlS_eq, hrS_eq, hdiff_per, hS_slash (fun w ↦ slashRp g (TpInf p) w) z hz] at heval
  change slashRp (eichlerPeriod10 g) (pzTtilde p) z =
    slashRp g (TpInf p) z - z ^ 10 * slashRp g (TpInf p) (-z⁻¹)
  linear_combination heval

private theorem slashRp_TpInf_apply {p : ℕ} (hp : p.Prime) (g : ℂ → ℂ) (z : ℂ) :
    slashRp g (TpInf p) z =
      g ((p : ℂ) * z) + (p : ℂ) ^ 10 * ∑ r ∈ Finset.range p, g ((z + (r : ℂ)) / (p : ℂ)) := by
  have hlin : ∀ s : Finset ℕ,
      slashRp g (∑ r ∈ s, Finsupp.single (cuspSub p hp.pos r) 1) z =
        ∑ r ∈ s, slashRp g (Finsupp.single (cuspSub p hp.pos r) 1) z := by
    intro s; induction s using Finset.cons_induction with
    | empty => simp [slashRp]
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, slashRp_add, ih]
  unfold TpInf
  simp only [hp.pos, ↓reduceDIte]
  rw [slashRp_add, hlin]
  have h0 : slashRp g (Finsupp.single (cuspInf p hp.pos) 1) z = g ((p : ℂ) * z) := by
    unfold slashRp; rw [Finsupp.sum_single_index (by simp)]
    unfold slashM10 cuspInf; dsimp; push_cast
    have hpow : (0 * z + (1 : ℂ)) ^ 10 = 1 := by ring
    have harg : ((p : ℂ) * z + 0) / (0 * z + 1) = (p : ℂ) * z := by ring
    rw [one_mul, hpow, one_mul, harg]
  have h1 : ∀ r ∈ Finset.range p,
      slashRp g (Finsupp.single (cuspSub p hp.pos r) 1) z =
        (p : ℂ) ^ 10 * g ((z + (r : ℂ)) / (p : ℂ)) := by
    intro r _
    unfold slashRp; rw [Finsupp.sum_single_index (by simp)]
    unfold slashM10 cuspSub; dsimp; push_cast
    have hpow : (0 * z + (p : ℂ)) ^ 10 = (p : ℂ) ^ 10 := by ring
    have harg : (1 * z + (r : ℂ)) / (0 * z + (p : ℂ)) = (z + (r : ℂ)) / (p : ℂ) := by ring
    rw [one_mul, hpow, harg]
  rw [h0, Finset.sum_congr rfl h1, ← Finset.mul_sum]

/-- `e0C` is an eigenvector of `matRpC (pzTtilde p)` with eigenvalue `1 + p¹¹`. -/
theorem pzTtilde_mulVec_e0C {p : ℕ} (hp : p.Prime) :
    (matRpC (pzTtilde p)).mulVec e0C = (1 + (p : ℂ) ^ 11) • e0C := by
  let g0 : ℂ → ℂ := fun _ ↦ (-1 : ℂ)
  have he0_eval : ∀ w : ℂ, evalPoly10C e0C w = eichlerPeriod10 g0 w := by
    intro w
    unfold evalPoly10C e0C e0Q eichlerPeriod10 g0
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    dsimp; norm_num; ring
  apply poly10_eq_of_eqOn_UHP
  intro z hz
  change evalPoly10C ((matRpC (pzTtilde p)).mulVec e0C) z =
    evalPoly10C ((1 + (p : ℂ) ^ 11) • e0C) z
  rw [← slashRp_evalPoly10C e0C (pzTtilde p) hz]
  have hfun : evalPoly10C e0C = eichlerPeriod10 g0 := funext he0_eval
  rw [hfun, slashRp_eichlerPeriod10_eq hp g0 (fun _ _ ↦ rfl) hz]
  have hTp_g0 : (fun w ↦ slashRp g0 (TpInf p) w) = fun _ ↦ -(1 + (p : ℂ) ^ 11) := by
    funext w
    rw [slashRp_TpInf_apply hp g0 w]
    simp only [g0, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  rw [hTp_g0]
  unfold eichlerPeriod10 evalPoly10C e0C e0Q
  simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_succ, Fin.sum_univ_zero]
  dsimp; norm_num; ring

/-- `pVec` is an eigenvector of `matRpC (pzTtilde p)` with eigenvalue `tau p`. -/
theorem pzTtilde_mulVec_pVec {p : ℕ} (hp : p.Prime) :
    (matRpC (pzTtilde p)).mulVec pVec = tau p • pVec := by
  have : Fact p.Prime := ⟨hp⟩
  apply poly10_eq_of_eqOn_UHP
  intro z hz
  change evalPoly10C ((matRpC (pzTtilde p)).mulVec pVec) z = evalPoly10C (tau p • pVec) z
  have hagree : slashRp (evalPoly10C pVec) (pzTtilde p) z =
      slashRp (eichlerPeriod10 eichlerG) (pzTtilde p) z := by
    unfold slashRp Finsupp.sum
    refine Finset.sum_congr rfl fun M _ ↦ ?_
    dsimp only
    congr 1
    unfold slashM10 evalPoly10C
    congr 1
    exact (pVec_eval_eq (moebius_mem_UHP_of_det_pos M.2.1 hz)).symm
  rw [slashRp_evalPoly10C pVec (pzTtilde p) hz] at hagree
  rw [hagree, slashRp_eichlerPeriod10_eq hp eichlerG (fun w _ ↦ eichlerG_periodic w) hz]
  have hTp_G : ∀ w ∈ UHP, slashRp eichlerG (TpInf p) w = tau p * eichlerG w := by
    intro w hw
    rw [slashRp_TpInf_apply hp eichlerG w]
    exact eichlerG_hecke_inf p hw
  have hz_inv : -z⁻¹ ∈ UHP := neg_inv_mem_UHP hz
  unfold eichlerPeriod10
  dsimp only
  rw [hTp_G z hz, hTp_G (-z⁻¹) hz_inv]
  have hlhs : tau p * eichlerG z - z ^ 10 * (tau p * eichlerG (-z⁻¹)) =
      tau p * eichlerPeriod10 eichlerG z := by
    unfold eichlerPeriod10; ring
  rw [hlhs, pVec_eval_eq hz]
  unfold evalPoly10C
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- `conjPVec` is an eigenvector of `matRpC (pzTtilde p)` with eigenvalue `tau p`. -/
theorem pzTtilde_mulVec_conjPVec {p : ℕ} (hp : p.Prime) :
    (matRpC (pzTtilde p)).mulVec conjPVec = tau p • conjPVec := by
  have hpv := pzTtilde_mulVec_pVec hp
  have hconj_tau : starRingEnd ℂ (tau p) = tau p := by
    rw [← tauZ_cast p, map_intCast]
  ext i
  have hi := congrArg (starRingEnd ℂ) (congrFun hpv i)
  simp only [Matrix.mulVec, dotProduct, matRpC, Matrix.map_apply, Pi.smul_apply, smul_eq_mul,
    map_sum, map_mul] at hi ⊢
  have hrat_conj : ∀ j : Fin 11,
      starRingEnd ℂ ((Rat.castHom ℂ) (matRp (pzTtilde p) i j)) =
        (Rat.castHom ℂ) (matRp (pzTtilde p) i j) := by
    intro j; simp [map_ratCast]
  unfold conjPVec
  rw [← hconj_tau, ← hi]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hrat_conj j]

/-- **ES1 (Eichler–Selberg trace formula at weight 12 and level one, `R2` at every prime `p`).**
For every prime `p = 2, 3, 5, 7, 11, 13, 17, 19, …`,
`Aperanton.DeltaLaw.TraceFormulaTwelve p` holds unconditionally. -/
theorem traceFormulaTwelve_of_prime (p : ℕ) (hp : p.Prime) :
    Aperanton.DeltaLaw.TraceFormulaTwelve p := by
  obtain ⟨TQ, hTQ⟩ : ∃ TQ : Matrix (Fin 11) (Fin 11) ℚ, TQ = matRp (pzTtilde p) := ⟨_, rfl⟩
  obtain ⟨hw0, hw1, hw2, htr_Q⟩ := pz_prop3_trace_W10_eq_V10 hp.pos
  obtain ⟨CQ, hCQ⟩ : ∃ CQ : Matrix (Fin 11) (Fin 11) ℚ,
      CQ = basisMat10⁻¹ * matRp (pzTtilde p) * basisMat10 := ⟨_, rfl⟩
  rw [← hCQ, ← hTQ] at hw0 hw1 hw2 htr_Q
  clear hCQ
  -- `3 × 3` restriction of `TQ` to `W₁₀ = Span(e0Q, e1Q, e2Q)`
  let idx3 : Fin 3 → Fin 11 := ![0, 1, 2]
  let MW : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of fun i j : Fin 3 ↦ CQ (idx3 i) (idx3 j)
  let MWC : Matrix (Fin 3) (Fin 3) ℂ := MW.map (Rat.castHom ℂ)
  have htr_MW : Matrix.trace TQ = Matrix.trace MW := by
    rw [htr_Q]
    unfold Matrix.trace Matrix.diag MW idx3
    rw [Fin.sum_univ_three]
    rfl
  -- Action of `matRpC (pzTtilde p)` on `e0C, e1C, e2C`
  have hcast_mulVec : ∀ (v : Fin 11 → ℚ) (i : Fin 11),
      ((matRpC (pzTtilde p)).mulVec (fun k ↦ (v k : ℂ))) i = ((TQ.mulVec v i) : ℂ) := by
    intro v i
    rw [hTQ]
    simp only [Matrix.mulVec, dotProduct, matRpC, Matrix.map_apply, eq_ratCast]
    push_cast; rfl
  have he0_act : (matRpC (pzTtilde p)).mulVec e0C =
      MWC 0 0 • e0C + MWC 1 0 • e1C + MWC 2 0 • e2C := by
    ext i
    have hQ := congrArg (fun x : ℚ ↦ (x : ℂ)) (congrFun hw0 i)
    have h0eq : colW0 = e0Q := rfl
    have h1eq : colW1 = e1Q := rfl
    have h2eq : colW2 = e2Q := rfl
    rw [h0eq, h1eq, h2eq] at hQ
    have hl : (matRpC (pzTtilde p)).mulVec e0C i = (TQ.mulVec e0Q i : ℂ) := hcast_mulVec e0Q i
    rw [hl, hQ]
    simp only [MWC, MW, idx3, Matrix.map_apply, Matrix.of_apply, eq_ratCast,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, e0C, e1C, e2C]
    push_cast; rfl
  have he1_act : (matRpC (pzTtilde p)).mulVec e1C =
      MWC 0 1 • e0C + MWC 1 1 • e1C + MWC 2 1 • e2C := by
    ext i
    have hQ := congrArg (fun x : ℚ ↦ (x : ℂ)) (congrFun hw1 i)
    have h0eq : colW0 = e0Q := rfl
    have h1eq : colW1 = e1Q := rfl
    have h2eq : colW2 = e2Q := rfl
    rw [h0eq, h1eq, h2eq] at hQ
    have hl : (matRpC (pzTtilde p)).mulVec e1C i = (TQ.mulVec e1Q i : ℂ) := hcast_mulVec e1Q i
    rw [hl, hQ]
    simp only [MWC, MW, idx3, Matrix.map_apply, Matrix.of_apply, eq_ratCast,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, e0C, e1C, e2C]
    push_cast; rfl
  have he2_act : (matRpC (pzTtilde p)).mulVec e2C =
      MWC 0 2 • e0C + MWC 1 2 • e1C + MWC 2 2 • e2C := by
    ext i
    have hQ := congrArg (fun x : ℚ ↦ (x : ℂ)) (congrFun hw2 i)
    have h0eq : colW0 = e0Q := rfl
    have h1eq : colW1 = e1Q := rfl
    have h2eq : colW2 = e2Q := rfl
    rw [h0eq, h1eq, h2eq] at hQ
    have hl : (matRpC (pzTtilde p)).mulVec e2C i = (TQ.mulVec e2Q i : ℂ) := hcast_mulVec e2Q i
    rw [hl, hQ]
    simp only [MWC, MW, idx3, Matrix.map_apply, Matrix.of_apply, eq_ratCast,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, e0C, e1C, e2C]
    push_cast; rfl
  -- Basis `(e0C, e1C, e2C)` is linearly independent over `ℂ`
  have hbasis_indep : ∀ a b c : ℂ, a • e0C + b • e1C + c • e2C = 0 → a = 0 ∧ b = 0 ∧ c = 0 := by
    intro a b c h0
    have h_0 := congrFun h0 0
    have h_1 := congrFun h0 1
    have h_2 := congrFun h0 2
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
      e0C, e1C, e2C, e0Q, e1Q, e2Q] at h_0 h_1 h_2
    dsimp at h_0 h_1 h_2
    norm_num at h_0 h_1 h_2
    exact ⟨h_0, h_2, h_1⟩
  -- Matrix intertwining `MWC * periodBasisMat = periodBasisMat * diagonal ![1 + p¹¹, tau p, tau p]`
  let D : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![1 + (p : ℂ) ^ 11, tau p, tau p]
  have hintertwine : MWC * periodBasisMat = periodBasisMat * D := by
    -- Column 0: `e0C`
    have hc0 : MWC 0 0 = 1 + (p : ℂ) ^ 11 ∧ MWC 1 0 = 0 ∧ MWC 2 0 = 0 := by
      have heq := he0_act.symm.trans (pzTtilde_mulVec_e0C hp)
      have hsub : (MWC 0 0 - (1 + (p : ℂ) ^ 11)) • e0C + MWC 1 0 • e1C + MWC 2 0 • e2C = 0 := by
        ext k; have hk := congrFun heq k
        simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hk ⊢
        linear_combination hk
      obtain ⟨z0, z1, z2⟩ := hbasis_indep _ _ _ hsub
      exact ⟨sub_eq_zero.mp z0, z1, z2⟩
    -- Column 1: `pVec`
    have hc1 :
        (MWC 0 0 * periodBasisMat 0 1 + MWC 0 1 * periodBasisMat 1 1 + MWC 0 2 * periodBasisMat 2 1 =
          periodBasisMat 0 1 * tau p) ∧
        (MWC 1 0 * periodBasisMat 0 1 + MWC 1 1 * periodBasisMat 1 1 + MWC 1 2 * periodBasisMat 2 1 =
          periodBasisMat 1 1 * tau p) ∧
        (MWC 2 0 * periodBasisMat 0 1 + MWC 2 1 * periodBasisMat 1 1 + MWC 2 2 * periodBasisMat 2 1 =
          periodBasisMat 2 1 * tau p) := by
      have hp_exp : pVec = periodBasisMat 0 1 • e0C + periodBasisMat 1 1 • e1C + periodBasisMat 2 1 • e2C := by
        rw [pVec_basis_expansion]; unfold periodBasisMat; rfl
      have hlhs : (matRpC (pzTtilde p)).mulVec pVec =
          (MWC 0 0 * periodBasisMat 0 1 + MWC 0 1 * periodBasisMat 1 1 + MWC 0 2 * periodBasisMat 2 1) • e0C +
          (MWC 1 0 * periodBasisMat 0 1 + MWC 1 1 * periodBasisMat 1 1 + MWC 1 2 * periodBasisMat 2 1) • e1C +
          (MWC 2 0 * periodBasisMat 0 1 + MWC 2 1 * periodBasisMat 1 1 + MWC 2 2 * periodBasisMat 2 1) • e2C := by
        rw [hp_exp, Matrix.mulVec_add, Matrix.mulVec_add,
          Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul,
          he0_act, he1_act, he2_act]
        ext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      have hrhs : tau p • pVec =
          (periodBasisMat 0 1 * tau p) • e0C + (periodBasisMat 1 1 * tau p) • e1C +
          (periodBasisMat 2 1 * tau p) • e2C := by
        rw [hp_exp]; ext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      have heq := hlhs.symm.trans ((pzTtilde_mulVec_pVec hp).trans hrhs)
      have hsub :
          ((MWC 0 0 * periodBasisMat 0 1 + MWC 0 1 * periodBasisMat 1 1 + MWC 0 2 * periodBasisMat 2 1) -
            periodBasisMat 0 1 * tau p) • e0C +
          ((MWC 1 0 * periodBasisMat 0 1 + MWC 1 1 * periodBasisMat 1 1 + MWC 1 2 * periodBasisMat 2 1) -
            periodBasisMat 1 1 * tau p) • e1C +
          ((MWC 2 0 * periodBasisMat 0 1 + MWC 2 1 * periodBasisMat 1 1 + MWC 2 2 * periodBasisMat 2 1) -
            periodBasisMat 2 1 * tau p) • e2C = 0 := by
        ext k; have hk := congrFun heq k
        simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hk ⊢
        linear_combination hk
      obtain ⟨z0, z1, z2⟩ := hbasis_indep _ _ _ hsub
      exact ⟨sub_eq_zero.mp z0, sub_eq_zero.mp z1, sub_eq_zero.mp z2⟩
    -- Column 2: `conjPVec`
    have hc2 :
        (MWC 0 0 * periodBasisMat 0 2 + MWC 0 1 * periodBasisMat 1 2 + MWC 0 2 * periodBasisMat 2 2 =
          periodBasisMat 0 2 * tau p) ∧
        (MWC 1 0 * periodBasisMat 0 2 + MWC 1 1 * periodBasisMat 1 2 + MWC 1 2 * periodBasisMat 2 2 =
          periodBasisMat 1 2 * tau p) ∧
        (MWC 2 0 * periodBasisMat 0 2 + MWC 2 1 * periodBasisMat 1 2 + MWC 2 2 * periodBasisMat 2 2 =
          periodBasisMat 2 2 * tau p) := by
      have hcp_exp : conjPVec = periodBasisMat 0 2 • e0C + periodBasisMat 1 2 • e1C + periodBasisMat 2 2 • e2C := by
        rw [conjPVec_basis_expansion]; unfold periodBasisMat; rfl
      have hlhs : (matRpC (pzTtilde p)).mulVec conjPVec =
          (MWC 0 0 * periodBasisMat 0 2 + MWC 0 1 * periodBasisMat 1 2 + MWC 0 2 * periodBasisMat 2 2) • e0C +
          (MWC 1 0 * periodBasisMat 0 2 + MWC 1 1 * periodBasisMat 1 2 + MWC 1 2 * periodBasisMat 2 2) • e1C +
          (MWC 2 0 * periodBasisMat 0 2 + MWC 2 1 * periodBasisMat 1 2 + MWC 2 2 * periodBasisMat 2 2) • e2C := by
        rw [hcp_exp, Matrix.mulVec_add, Matrix.mulVec_add,
          Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul,
          he0_act, he1_act, he2_act]
        ext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      have hrhs : tau p • conjPVec =
          (periodBasisMat 0 2 * tau p) • e0C + (periodBasisMat 1 2 * tau p) • e1C +
          (periodBasisMat 2 2 * tau p) • e2C := by
        rw [hcp_exp]; ext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      have heq := hlhs.symm.trans ((pzTtilde_mulVec_conjPVec hp).trans hrhs)
      have hsub :
          ((MWC 0 0 * periodBasisMat 0 2 + MWC 0 1 * periodBasisMat 1 2 + MWC 0 2 * periodBasisMat 2 2) -
            periodBasisMat 0 2 * tau p) • e0C +
          ((MWC 1 0 * periodBasisMat 0 2 + MWC 1 1 * periodBasisMat 1 2 + MWC 1 2 * periodBasisMat 2 2) -
            periodBasisMat 1 2 * tau p) • e1C +
          ((MWC 2 0 * periodBasisMat 0 2 + MWC 2 1 * periodBasisMat 1 2 + MWC 2 2 * periodBasisMat 2 2) -
            periodBasisMat 2 2 * tau p) • e2C = 0 := by
        ext k; have hk := congrFun heq k
        simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hk ⊢
        linear_combination hk
      obtain ⟨z0, z1, z2⟩ := hbasis_indep _ _ _ hsub
      exact ⟨sub_eq_zero.mp z0, sub_eq_zero.mp z1, sub_eq_zero.mp z2⟩
    have huniv3 : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_three]
    rcases huniv3 i with rfl | rfl | rfl <;> rcases huniv3 j with rfl | rfl | rfl
    · simp [D, periodBasisMat, hc0.1]
    · simp only [D, Matrix.diagonal_apply]; norm_num; exact hc1.1
    · simp only [D, Matrix.diagonal_apply]; norm_num; exact hc2.1
    · simp [D, periodBasisMat, hc0.2.1]
    · simp only [D, Matrix.diagonal_apply]; norm_num; exact hc1.2.1
    · simp only [D, Matrix.diagonal_apply]; norm_num; exact hc2.2.1
    · simp [D, periodBasisMat, hc0.2.2]
    · simp only [D, Matrix.diagonal_apply]; norm_num; exact hc1.2.2
    · simp only [D, Matrix.diagonal_apply]; norm_num; exact hc2.2.2
  -- Deduce `Matrix.trace MWC = 1 + p¹¹ + 2 * tau p` via `periodBasisMat.det ≠ 0` (`EB4`)
  have huP : IsUnit periodBasisMat.det := isUnit_iff_ne_zero.mpr periodBasisMat_det_and_ne_zero.2
  have htr_MWC : Matrix.trace MWC = 1 + (p : ℂ) ^ 11 + 2 * (tauZ p : ℂ) := by
    have hsim2 : periodBasisMat⁻¹ * (MWC * periodBasisMat) = periodBasisMat⁻¹ * (periodBasisMat * D) :=
      congrArg (periodBasisMat⁻¹ * ·) hintertwine
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ huP, Matrix.one_mul] at hsim2
    have htr_sim : Matrix.trace (periodBasisMat⁻¹ * MWC * periodBasisMat) = Matrix.trace MWC := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ huP, Matrix.one_mul]
    rw [← htr_sim, hsim2]
    unfold D Matrix.trace Matrix.diag
    rw [Fin.sum_univ_three]
    simp only [Matrix.diagonal_apply_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ← tauZ_cast p]
    ring
  have htr_MW_cast : ((Matrix.trace MW : ℚ) : ℂ) = Matrix.trace MWC := by
    unfold MWC Matrix.trace Matrix.diag
    simp [Fin.sum_univ_three]
  have htr_TQ_Q : Matrix.trace TQ = 1 + (p : ℚ) ^ 11 + 2 * (tauZ p : ℚ) := by
    apply Rat.cast_injective (α := ℂ)
    rw [htr_MW, htr_MW_cast, htr_MWC]
    push_cast; rfl
  -- Equate with `PA3` (`pz_trace_V10_prime`)
  have hV10 := pz_trace_V10_prime hp
  rw [← hTQ, htr_TQ_Q] at hV10
  unfold Aperanton.DeltaLaw.TraceFormulaTwelve
  have hhecke_cast : ∀ t : ℤ, (heckeSeq t (p : ℤ) 10 : ℚ) = heckeSeq (t : ℚ) (p : ℚ) 10 := by
    intro t; dsimp [heckeSeq]; push_cast; ring
  have hsum_eq :
      (∑ t ∈ (Finset.Icc (-(2 * (p : ℤ))) (2 * (p : ℤ))).filter (fun t : ℤ ↦ t ^ 2 < 4 * (p : ℤ)),
        (heckeSeq t (p : ℤ) 10 : ℚ) * hurwitzH (Int.toNat (4 * (p : ℤ) - t ^ 2))) =
      ∑ t ∈ (Finset.Icc (-(2 * (p : ℤ))) (2 * (p : ℤ))).filter (fun t : ℤ ↦ t ^ 2 < 4 * (p : ℤ)),
        heckeSeq (t : ℚ) (p : ℚ) 10 * hurwitzH (Int.toNat (4 * (p : ℤ) - t ^ 2)) :=
    Finset.sum_congr rfl fun t _ ↦ by rw [hhecke_cast t]
  rw [hsum_eq]
  linarith

/-! ### ES2: Nonsingular Weierstrass count `p² - p`, one-sided Deuring reduction, and `LawAt p` + Birch–KAMPYLE -/

/-- Rational cuspidal parametrization `u ↦ (-3 u², 2 u³)` of `4 a³ + 27 b² = 0`. -/
def cuspidalMap (p : ℕ) (u : ZMod p) : ZMod p × ZMod p :=
  (-3 * u ^ 2, 2 * u ^ 3)

private theorem two_ne_zero_zmod (p : ℕ) (hp5 : 5 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro h0
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
  have hle := Nat.le_of_dvd (by decide) hdvd
  omega

private theorem three_ne_zero_zmod (p : ℕ) (hp5 : 5 ≤ p) : (3 : ZMod p) ≠ 0 := by
  intro h0
  have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h0)
  have hle := Nat.le_of_dvd (by decide) hdvd
  omega

theorem singular_weierstrass_card_eq (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) :
    (Finset.univ.filter (fun ab : ZMod p × ZMod p ↦ 4 * ab.1 ^ 3 + 27 * ab.2 ^ 2 = 0)).card = p := by
  have h2 := two_ne_zero_zmod p hp5
  have h3 := three_ne_zero_zmod p hp5
  symm
  calc p = (Finset.univ : Finset (ZMod p)).card := by rw [Finset.card_univ, ZMod.card]
    _ = (Finset.univ.filter (fun ab : ZMod p × ZMod p ↦ 4 * ab.1 ^ 3 + 27 * ab.2 ^ 2 = 0)).card := by
      refine Finset.card_nbij (cuspidalMap p) ?_ ?_ ?_
      · intro u _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [cuspidalMap]; ring⟩
      · intro u _ v _ huv
        dsimp [cuspidalMap] at huv
        have h1 := Prod.mk.inj huv
        have hu2 : u ^ 2 = v ^ 2 := mul_left_cancel₀ (neg_ne_zero.mpr h3) h1.1
        have hu3 : u ^ 3 = v ^ 3 := mul_left_cancel₀ h2 h1.2
        by_cases hu0 : u = 0
        · subst hu0
          have hv2 : v ^ 2 = 0 := by simpa using hu2.symm
          exact (sq_eq_zero_iff.mp hv2).symm
        · exact mul_right_cancel₀ (pow_ne_zero 2 hu0) (by
            calc u * u ^ 2 = u ^ 3 := by ring
              _ = v ^ 3 := hu3
              _ = v * v ^ 2 := by ring
              _ = v * u ^ 2 := by rw [hu2])
      · rintro ⟨a, b⟩ hab
        have hsing : 4 * a ^ 3 + 27 * b ^ 2 = 0 := (Finset.mem_filter.mp hab).2
        by_cases ha : a = 0
        · subst ha
          have h27 : (27 : ZMod p) ≠ 0 := by rw [show (27 : ZMod p) = 3 ^ 3 by norm_num]; exact pow_ne_zero 3 h3
          have hb2 : b ^ 2 = 0 := mul_left_cancel₀ h27 (by linear_combination hsing)
          have hb : b = 0 := sq_eq_zero_iff.mp hb2
          subst hb; exact ⟨0, Finset.mem_univ 0, by simp [cuspidalMap]⟩
        · have h2a : 2 * a ≠ 0 := mul_ne_zero h2 ha
          refine ⟨(-3 * b) / (2 * a), Finset.mem_univ _, ?_⟩
          dsimp [cuspidalMap]; ext
          · field_simp [h2a]; linear_combination -hsing
          · field_simp [h2a]; linear_combination -b * hsing

/-- For every prime `p ≥ 5`, `#{(a, b) ∈ (ZMod p)² : 4a³ + 27b² ≠ 0} = p² - p`. -/
theorem nonsingular_weierstrass_card_eq (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) :
    (Finset.univ.filter (fun ab : ZMod p × ZMod p ↦ 4 * ab.1 ^ 3 + 27 * ab.2 ^ 2 ≠ 0)).card =
      p ^ 2 - p := by
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (ZMod p × ZMod p)))
    (fun ab : ZMod p × ZMod p ↦ 4 * ab.1 ^ 3 + 27 * ab.2 ^ 2 = 0)
  have htot : (Finset.univ : Finset (ZMod p × ZMod p)).card = p ^ 2 := by
    rw [Finset.card_univ, Fintype.card_prod, ZMod.card]; ring
  rw [singular_weierstrass_card_eq p hp5, htot] at hpart
  simp only [ne_eq] at hpart ⊢
  omega

/-- Hasse bound predicate at `p`: every nonsingular Weierstrass curve over `𝔽_p` has `t² < 4p`. -/
def HasseAt (p : ℕ) [NeZero p] : Prop :=
  ∀ ab : ZMod p × ZMod p, 4 * ab.1 ^ 3 + 27 * ab.2 ^ 2 ≠ 0 →
    (frobTrace p ab.1 ab.2) ^ 2 < 4 * (p : ℤ)

/-- Hasse trace interval `{t ∈ [-2p, 2p] : t² < 4p}`. -/
def hasseSupport (p : ℕ) : Finset ℤ :=
  (Finset.Icc (-(2 * p : ℤ)) (2 * p)).filter (fun t : ℤ ↦ t ^ 2 < 4 * (p : ℤ))

theorem mem_hasseSupport_iff {p : ℕ} (hp : 1 ≤ p) (t : ℤ) :
    t ∈ hasseSupport p ↔ t ^ 2 < 4 * (p : ℤ) := by
  unfold hasseSupport
  rw [Finset.mem_filter, Finset.mem_Icc]
  refine ⟨fun h ↦ h.2, fun hlt ↦ ⟨⟨?_, ?_⟩, hlt⟩⟩
  · by_contra hle; push Not at hle
    have : (2 * (p : ℤ) + 1) ^ 2 ≤ t ^ 2 := by nlinarith
    nlinarith
  · by_contra hge; push Not at hge
    have : (2 * (p : ℤ) + 1) ^ 2 ≤ t ^ 2 := by nlinarith
    nlinarith

/-- **ES2.** With `TraceFormulaTwelve p` now proved unconditionally (`traceFormulaTwelve_of_prime`),
`HasseAt p` and `(∀ t, t² < 4p → DeuringCount p t)` imply `DeltaLaw.LawAt p` at every prime `p`. -/
theorem lawAt_of_deuringCount_and_hasse (p : ℕ) [hp : Fact p.Prime]
    (hH : HasseAt p) (hD : ∀ t : ℤ, t ^ 2 < 4 * (p : ℤ) → DeuringCount p t) :
    Aperanton.DeltaLaw.LawAt p := by
  have hp1 : 1 ≤ p := hp.out.pos
  have hR2 : Aperanton.DeltaLaw.TraceFormulaTwelve p := traceFormulaTwelve_of_prime p hp.out
  let S := Finset.univ.filter (fun ab : ZMod p × ZMod p ↦ 4 * ab.1 ^ 3 + 27 * ab.2 ^ 2 ≠ 0)
  have hmaps : ∀ ab ∈ S, frobTrace p ab.1 ab.2 ∈ hasseSupport p :=
    fun ab hab ↦ (mem_hasseSupport_iff hp1 _).mpr (hH ab (Finset.mem_filter.mp hab).2)
  have hgal : (galoisSum p 10 : ℚ) =
      ∑ t ∈ hasseSupport p, (pairsWithTrace p t : ℚ) * ((heckeSeq t (p : ℤ) 10 : ℤ) : ℚ) := by
    unfold galoisSum
    push_cast
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hfib : (∑ ab ∈ S.filter (fun ab ↦ frobTrace p ab.1 ab.2 = t),
        ((heckeSeq (frobTrace p ab.1 ab.2) (p : ℤ) 10 : ℤ) : ℚ)) =
        ∑ _ab ∈ S.filter (fun ab ↦ frobTrace p ab.1 ab.2 = t), ((heckeSeq t (p : ℤ) 10 : ℤ) : ℚ) :=
      Finset.sum_congr rfl fun ab hab ↦ by rw [(Finset.mem_filter.mp hab).2]
    rw [hfib, Finset.sum_const, nsmul_eq_mul]
    congr 2
    unfold pairsWithTrace; congr 1; ext ab; simp [S]
  have hhecke_cast : ∀ t : ℤ, ((heckeSeq t (p : ℤ) 10 : ℤ) : ℚ) = heckeSeq (t : ℚ) (p : ℚ) 10 := by
    intro t; dsimp [heckeSeq]; push_cast; ring
  have hterm : ∀ t ∈ hasseSupport p,
      (pairsWithTrace p t : ℚ) * ((heckeSeq t (p : ℤ) 10 : ℤ) : ℚ) =
      (((p : ℚ) - 1) / 2) *
        (heckeSeq (t : ℚ) (p : ℚ) 10 * hurwitzH (Int.toNat (4 * (p : ℤ) - t ^ 2))) := by
    intro t ht
    rw [hD t ((mem_hasseSupport_iff hp1 t).mp ht), hhecke_cast t]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum] at hgal
  unfold Aperanton.DeltaLaw.TraceFormulaTwelve at hR2
  change _ = -1 - (1 / 2) * ∑ t ∈ hasseSupport p, _ at hR2
  have hgal_val : (galoisSum p 10 : ℚ) = -((p : ℚ) - 1) * (1 + (tauZ p : ℚ)) := by
    linear_combination hgal + ((p : ℚ) - 1) * hR2
  unfold Aperanton.DeltaLaw.LawAt
  exact_mod_cast hgal_val

/-- **ES2 (One-sided Deuring reduction to `DeuringCount p t` and `DeltaLaw.LawAt p`).**
Because `kroneckerHurwitz_of_prime` and `traceFormulaTwelve_of_prime` are unconditional theorems,
at every prime `p ≥ 5`, `HasseAt p` together with EITHER one-sided inequality across `t² < 4p`
(`pairsWithTrace p t ≤ ((p - 1)/2) * hurwitzH(4p - t²)` OR `((p - 1)/2) * hurwitzH(4p - t²) ≤ pairsWithTrace p t`)
forces BOTH `(∀ t, t² < 4p → DeuringCount p t)` AND `DeltaLaw.LawAt p`! -/
theorem lawAt_of_one_sided_deuring_and_hasse (p : ℕ) [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    (hH : HasseAt p)
    (hone :
      (∀ t : ℤ, t ^ 2 < 4 * (p : ℤ) →
        (pairsWithTrace p t : ℚ) ≤ (((p : ℚ) - 1) / 2) * hurwitzH (Int.toNat (4 * (p : ℤ) - t ^ 2))) ∨
      (∀ t : ℤ, t ^ 2 < 4 * (p : ℤ) →
        (((p : ℚ) - 1) / 2) * hurwitzH (Int.toNat (4 * (p : ℤ) - t ^ 2)) ≤ (pairsWithTrace p t : ℚ))) :
    (∀ t : ℤ, t ^ 2 < 4 * (p : ℤ) → DeuringCount p t) ∧ Aperanton.DeltaLaw.LawAt p := by
  have hp1 : 1 ≤ p := hp.out.pos
  have hKH : ∑ t ∈ hasseSupport p, hurwitzH (Int.toNat (4 * (p : ℤ) - t ^ 2)) = 2 * (p : ℚ) :=
    kroneckerHurwitz_of_prime p hp.out
  let S := Finset.univ.filter (fun ab : ZMod p × ZMod p ↦ 4 * ab.1 ^ 3 + 27 * ab.2 ^ 2 ≠ 0)
  have hmaps : ∀ ab ∈ S, frobTrace p ab.1 ab.2 ∈ hasseSupport p :=
    fun ab hab ↦ (mem_hasseSupport_iff hp1 _).mpr (hH ab (Finset.mem_filter.mp hab).2)
  have hsum_nat : ∑ t ∈ hasseSupport p, pairsWithTrace p t = p ^ 2 - p := by
    rw [← nonsingular_weierstrass_card_eq p hp5, Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    unfold pairsWithTrace; congr 1; ext ab; simp [S]
  have hsum_Q : (∑ t ∈ hasseSupport p, (pairsWithTrace p t : ℚ)) =
      ∑ t ∈ hasseSupport p, (((p : ℚ) - 1) / 2) * hurwitzH (Int.toNat (4 * (p : ℤ) - t ^ 2)) := by
    rw [← Nat.cast_sum, hsum_nat, Nat.cast_sub (by nlinarith), Nat.cast_pow, ← Finset.mul_sum, hKH]
    ring
  have hD : ∀ t : ℤ, t ^ 2 < 4 * (p : ℤ) → DeuringCount p t := by
    rcases hone with hle | hge
    · intro t ht
      have hall := (Finset.sum_eq_sum_iff_of_le fun s hs ↦
        hle s ((mem_hasseSupport_iff hp1 s).mp hs)).mp hsum_Q
      exact hall t ((mem_hasseSupport_iff hp1 t).mpr ht)
    · intro t ht
      have hall := (Finset.sum_eq_sum_iff_of_le fun s hs ↦
        hge s ((mem_hasseSupport_iff hp1 s).mp hs)).mp hsum_Q.symm
      exact (hall t ((mem_hasseSupport_iff hp1 t).mpr ht)).symm
  exact ⟨hD, lawAt_of_deuringCount_and_hasse p hH hD⟩

/-- **Catalan–Ballot Degree-10 Inversion (`[1, 9, 35, 75, 90, 42]`, `C₅ = 42`):**
`t¹⁰ = heckeSeq t p 10 + 9 p h₈ + 35 p² h₆ + 75 p³ h₄ + 90 p⁴ h₂ + 42 p⁵ h₀` in every commutative ring `R`. -/
theorem tenth_power_eq_catalan_heckeSeq {R : Type*} [CommRing R] (t p : R) :
    t ^ 10 =
      heckeSeq t p 10 +
      9 * p * heckeSeq t p 8 +
      35 * p ^ 2 * heckeSeq t p 6 +
      75 * p ^ 3 * heckeSeq t p 4 +
      90 * p ^ 4 * heckeSeq t p 2 +
      42 * p ^ 5 * heckeSeq t p 0 := by
  dsimp [heckeSeq]
  ring

/-- Tenth raw moment of Frobenius traces over nonsingular Weierstrass models `(a, b) ∈ (ZMod p)²`. -/
def tenthMomentSum (p : ℕ) [NeZero p] : ℤ :=
  ∑ ab ∈ Finset.univ.filter (fun ab : ZMod p × ZMod p ↦ 4 * ab.1 ^ 3 + 27 * ab.2 ^ 2 ≠ 0),
    (frobTrace p ab.1 ab.2) ^ 10

/-- Birch's 1968 tenth-moment law (`KAMPYLE` Addendum V `M₁₀`, ballot coefficients `[1, 9, 35, 75, 90, 42]`):
`∑_{4a³ + 27b² ≠ 0} t_{a,b}¹⁰ = (p - 1) * (42 p⁶ - 90 p⁴ - 75 p³ - 35 p² - 9 p - 1 - τ(p))`. -/
def BirchKampyleLawAt (p : ℕ) [NeZero p] : Prop :=
  tenthMomentSum p =
    ((p : ℤ) - 1) *
      (42 * (p : ℤ) ^ 6 - 90 * (p : ℤ) ^ 4 - 75 * (p : ℤ) ^ 3 -
       35 * (p : ℤ) ^ 2 - 9 * (p : ℤ) - 1 - tauZ p)

/-- Equivalence of Birch's `KAMPYLE` tenth-moment formula with `DeltaLaw.LawAt p` given the cusp-free lower moments. -/
theorem birchKampyleLawAt_iff_lawAt (p : ℕ) [NeZero p]
    (hg0 : galoisSum p 0 = (p : ℤ) * ((p : ℤ) - 1))
    (hg2 : galoisSum p 2 = -((p : ℤ) - 1))
    (hg4 : galoisSum p 4 = -((p : ℤ) - 1))
    (hg6 : galoisSum p 6 = -((p : ℤ) - 1))
    (hg8 : galoisSum p 8 = -((p : ℤ) - 1)) :
    BirchKampyleLawAt p ↔ Aperanton.DeltaLaw.LawAt p := by
  have hexp : tenthMomentSum p =
      galoisSum p 10 + 9 * (p : ℤ) * galoisSum p 8 + 35 * (p : ℤ) ^ 2 * galoisSum p 6 +
      75 * (p : ℤ) ^ 3 * galoisSum p 4 + 90 * (p : ℤ) ^ 4 * galoisSum p 2 +
      42 * (p : ℤ) ^ 5 * galoisSum p 0 := by
    unfold tenthMomentSum galoisSum
    have hterm :
        (∑ ab ∈ Finset.univ.filter (fun ab : ZMod p × ZMod p ↦ 4 * ab.1 ^ 3 + 27 * ab.2 ^ 2 ≠ 0),
          (frobTrace p ab.1 ab.2) ^ 10) =
        ∑ ab ∈ Finset.univ.filter (fun ab : ZMod p × ZMod p ↦ 4 * ab.1 ^ 3 + 27 * ab.2 ^ 2 ≠ 0),
          (heckeSeq (frobTrace p ab.1 ab.2) (p : ℤ) 10 +
           9 * (p : ℤ) * heckeSeq (frobTrace p ab.1 ab.2) (p : ℤ) 8 +
           35 * (p : ℤ) ^ 2 * heckeSeq (frobTrace p ab.1 ab.2) (p : ℤ) 6 +
           75 * (p : ℤ) ^ 3 * heckeSeq (frobTrace p ab.1 ab.2) (p : ℤ) 4 +
           90 * (p : ℤ) ^ 4 * heckeSeq (frobTrace p ab.1 ab.2) (p : ℤ) 2 +
           42 * (p : ℤ) ^ 5 * heckeSeq (frobTrace p ab.1 ab.2) (p : ℤ) 0) :=
      Finset.sum_congr rfl fun ab _ ↦ tenth_power_eq_catalan_heckeSeq (frobTrace p ab.1 ab.2) (p : ℤ)
    rw [hterm]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  unfold BirchKampyleLawAt Aperanton.DeltaLaw.LawAt
  rw [hexp, hg0, hg2, hg4, hg6, hg8]
  constructor <;> intro h <;> linear_combination h

end Aperanton.EichlerSelbergTwelve

#print axioms Aperanton.EichlerSelbergTwelve.slashM10_evalPoly10C
#print axioms Aperanton.EichlerSelbergTwelve.slashRp_eichlerPeriod10_eq
#print axioms Aperanton.EichlerSelbergTwelve.pzTtilde_mulVec_e0C
#print axioms Aperanton.EichlerSelbergTwelve.pzTtilde_mulVec_pVec
#print axioms Aperanton.EichlerSelbergTwelve.traceFormulaTwelve_of_prime
#print axioms Aperanton.EichlerSelbergTwelve.nonsingular_weierstrass_card_eq
#print axioms Aperanton.EichlerSelbergTwelve.lawAt_of_deuringCount_and_hasse
#print axioms Aperanton.EichlerSelbergTwelve.lawAt_of_one_sided_deuring_and_hasse
#print axioms Aperanton.EichlerSelbergTwelve.birchKampyleLawAt_iff_lawAt
