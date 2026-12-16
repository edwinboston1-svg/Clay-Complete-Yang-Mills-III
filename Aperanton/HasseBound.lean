/-
  Aperanton/HasseBound.lean

  THE HASSE BOUND AT EVERY PRIME `p ≥ 5` AND THE FROBENIUS TWIST POINT `π` (SECTION 16.4 ITEM H, AND NODE L4).

  Page: DOCS/III-THE-LANGLANDS-KERNEL-THE-HECKE-ALGEBRA-AT-A-PRIME-THE-SATAKE-TRANSFORM-IN-RANK-ONE-AND-THE-CENTRE-DUALITY.md,
  section 16.4 item H (staked at f9c2e140a5), section 23.3, and section 29.2 (staked at 30749df5b4).
  Seat agy-r2, 2026-11-17.  No sorry, no axiom, no native_decide.

  WHAT THIS FILE PROVES.
    H1  `iotaPt` and `frobPt`: for any prime `p ≥ 5` and nonsingular `(a, b)` over `ZMod p`, the identity point
        `ι = (X f, f²)` and the `p`-power Frobenius point `π = (X^p f, f^{(p+3)/2})` on `twist a b f` (`f = X³ + a X + b`),
        with `uDeg a b f iotaPt = 1` and `uDeg a b f frobPt = p`.
    H2  `uDeg_frobPt_sub_iotaPt`: exact degree of `π - ι` on `twist a b f`:
          `uDeg a b f (frobPt p hp5 hd - iotaPt p hp5 hd) = affinePoints p a b + 1 = p + 1 - frobTrace p a b`.
    H3  `hasse_bound_of_prime` and `hasseAt_of_prime`: for every prime `p ≥ 5` and nonsingular `(a, b)` over `ZMod p`,
          `(frobTrace p a b) ^ 2 < 4 * (p : ℤ)` (`EichlerSelbergTwelve.HasseAt p`).
    H4  `lawAt_of_one_sided_deuring`: discharging `HasseAt p` from `EichlerSelbergTwelve.lawAt_of_one_sided_deuring_and_hasse`,
        so at every prime `p ≥ 5`, EITHER one-sided Deuring inequality alone implies `DeuringCount p t` and `LawAt p`!

  Textbook mathematics (Hasse 1936), W = 0: the claim is the build.
-/

module

public import Mathlib
public import Aperanton.ReductionOfPoints
public import Aperanton.TwistDegree
public import Aperanton.EichlerSelbergTwelve

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false

@[expose] public section

namespace Aperanton.HasseBound

open Polynomial Finset Aperanton.DeltaLaw Aperanton.TwistDegree Aperanton.ReductionOfPoints
open Aperanton.EichlerSelbergTwelve

noncomputable section

section PrimeField

attribute [local instance] Classical.propDecidable

variable (p : ℕ) [hp : Fact p.Prime]

/-- Cubic `f_{a,b}(X) = X³ + a X + b` over `ZMod p`. -/
def cubicPoly (a b : ZMod p) : (ZMod p)[X] :=
  X ^ 3 + C a * X + C b

theorem monic_cubicPoly (a b : ZMod p) : (cubicPoly p a b).Monic := by
  unfold cubicPoly
  rw [add_assoc]
  refine Polynomial.monic_X_pow_add ?_
  calc (C a * X + C b).degree
      ≤ max (C a * X).degree (C b).degree := Polynomial.degree_add_le _ _
    _ ≤ max 1 0 := max_le (by
        calc (C a * X).degree ≤ (C a).degree + X.degree := Polynomial.degree_mul_le _ _
          _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le (le_of_eq Polynomial.degree_X)
          _ = 1 := zero_add 1
          _ ≤ max 1 0 := le_max_left 1 0) (Polynomial.degree_C_le.trans (le_max_right 1 0))
    _ < 3 := by decide

theorem natDegree_cubicPoly (a b : ZMod p) : (cubicPoly p a b).natDegree = 3 := by
  unfold cubicPoly
  rw [add_assoc]
  have hlt : (C a * X + C b).natDegree < (X ^ 3 : (ZMod p)[X]).natDegree := by
    rw [Polynomial.natDegree_X_pow]
    calc (C a * X + C b).natDegree
        ≤ max (C a * X).natDegree (C b).natDegree := Polynomial.natDegree_add_le _ _
      _ ≤ max 1 0 := max_le
          ((Polynomial.natDegree_C_mul_le a X).trans (by rw [Polynomial.natDegree_X]; exact le_max_left 1 0))
          (by rw [Polynomial.natDegree_C]; exact le_max_right 1 0)
      _ < 3 := by decide
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]

theorem eval_cubicPoly (a b x : ZMod p) :
    (cubicPoly p a b).eval x = x ^ 3 + a * x + b := by
  simp [cubicPoly]

/-- In `(ZMod p)[X]`, `(X³ + a X + b)^p = X^{3p} + a X^p + b`. -/
theorem cubicPoly_pow_prime (a b : ZMod p) :
    (cubicPoly p a b) ^ p = X ^ (3 * p) + C a * X ^ p + C b := by
  have : CharP (ZMod p)[X] p := Polynomial.charP
  unfold cubicPoly
  rw [add_pow_char, add_pow_char, ← pow_mul, mul_pow, ← C_pow, ← C_pow,
    ZMod.pow_card, ZMod.pow_card]

abbrev embP : (ZMod p)[X] →+* RatFunc (ZMod p) :=
  algebraMap (ZMod p)[X] (RatFunc (ZMod p))

theorem two_ne_zero_zmod5 (hp5 : 5 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro h0
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
  have hle := Nat.le_of_dvd (by decide) hdvd
  omega

theorem twist_disc_ne_zero (hp5 : 5 ≤ p) {a b : ZMod p} (hd : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    (twist a b (cubicPoly p a b)).Δ ≠ 0 := by
  have htw : twist a b (cubicPoly p a b) =
      short (embP p (C a) * embP p (cubicPoly p a b) ^ 2)
        (embP p (C b) * embP p (cubicPoly p a b) ^ 3) := rfl
  rw [htw, short_Δ]
  have h2R : (2 : RatFunc (ZMod p)) ≠ 0 := by
    have h2P : (2 : (ZMod p)[X]) ≠ 0 := by
      intro h0
      have := congrArg (fun Q : (ZMod p)[X] ↦ Q.coeff 0) h0
      exact two_ne_zero_zmod5 p hp5 (by simpa using this)
    rw [← map_ofNat (embP p) 2]
    exact RatFunc.algebraMap_ne_zero h2P
  have h16 : (-16 : RatFunc (ZMod p)) = -(2 ^ 4) := by norm_num
  rw [h16]
  have hf_ne : embP p (cubicPoly p a b) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (monic_cubicPoly p a b).ne_zero
  have hd_eq : 4 * (embP p (C a) * embP p (cubicPoly p a b) ^ 2) ^ 3 +
      27 * (embP p (C b) * embP p (cubicPoly p a b) ^ 3) ^ 2 =
      embP p (C (4 * a ^ 3 + 27 * b ^ 2)) * embP p (cubicPoly p a b) ^ 6 := by
    simp only [map_add, map_mul, map_pow, map_ofNat]; ring
  rw [hd_eq]
  refine mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 4 h2R)) (mul_ne_zero ?_ (pow_ne_zero 6 hf_ne))
  exact RatFunc.algebraMap_ne_zero (Polynomial.C_ne_zero.mpr hd)

/-- **H1a (`iotaPt`).** The identity map `ι = (X f, f²)` on `twist a b f`. -/
def iotaPt (hp5 : 5 ≤ p) {a b : ZMod p} (hd : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    (twist a b (cubicPoly p a b)).Point :=
  .some (embP p (X * cubicPoly p a b)) (embP p (cubicPoly p a b ^ 2)) <| by
    refine (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero (twist_disc_ne_zero p hp5 hd)).mp ?_
    have htw : twist a b (cubicPoly p a b) =
        short (embP p (C a) * embP p (cubicPoly p a b) ^ 2)
          (embP p (C b) * embP p (cubicPoly p a b) ^ 3) := rfl
    rw [htw, equation_short]
    have hpoly : (cubicPoly p a b ^ 2) ^ 2 =
        (X * cubicPoly p a b) ^ 3 + C a * cubicPoly p a b ^ 2 * (X * cubicPoly p a b) +
          C b * cubicPoly p a b ^ 3 := by
      unfold cubicPoly; ring
    have hm := congrArg (embP p) hpoly
    simp only [map_pow, map_add, map_mul] at hm ⊢
    exact hm

/-- **H1b (`frobPt`).** The `p`-power Frobenius map `π = (X^p f, f^{(p+3)/2})` on `twist a b f`. -/
def frobPt (hp5 : 5 ≤ p) {a b : ZMod p} (hd : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    (twist a b (cubicPoly p a b)).Point :=
  .some (embP p (X ^ p * cubicPoly p a b)) (embP p (cubicPoly p a b ^ ((p - 1) / 2 + 2))) <| by
    refine (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero (twist_disc_ne_zero p hp5 hd)).mp ?_
    change (short (embP p (C a) * embP p (cubicPoly p a b) ^ 2)
      (embP p (C b) * embP p (cubicPoly p a b) ^ 3)).Equation _ _
    rw [equation_short]
    have hodd : p % 2 = 1 := hp.out.mod_two_eq_one_iff_ne_two.mpr (by omega)
    have hexp : ((p - 1) / 2 + 2) * 2 = p + 3 := by omega
    have hpoly : (cubicPoly p a b ^ ((p - 1) / 2 + 2)) ^ 2 =
        (X ^ p * cubicPoly p a b) ^ 3 + C a * cubicPoly p a b ^ 2 * (X ^ p * cubicPoly p a b) +
          C b * cubicPoly p a b ^ 3 := by
      rw [← pow_mul, hexp, pow_add, cubicPoly_pow_prime p a b]
      ring
    have hm := congrArg (embP p) hpoly
    simp only [map_pow, map_add, map_mul] at hm ⊢
    exact hm

theorem uDeg_of_coprime_div {a b : ZMod p} (P Q : (ZMod p)[X]) {X₀ Y₀ : RatFunc (ZMod p)}
    (h : (twist a b (cubicPoly p a b)).Nonsingular X₀ Y₀)
    (hcop : IsCoprime P Q) (hQ : Q ≠ 0)
    (hu : X₀ / embP p (cubicPoly p a b) = embP p P / embP p Q) :
    uDeg a b (cubicPoly p a b) (.some X₀ Y₀ h) = max P.natDegree Q.natDegree := by
  unfold uDeg hDeg uRep
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  rw [hu]
  set r := embP p P / embP p Q
  have hQ_emb : embP p Q ≠ 0 := RatFunc.algebraMap_ne_zero hQ
  have heq : embP p r.num / embP p r.denom = embP p P / embP p Q := RatFunc.num_div_denom r
  have hcross : r.num * Q = P * r.denom := by
    apply RatFunc.algebraMap_injective (ZMod p)
    simp only [map_mul]
    exact (div_eq_div_iff (RatFunc.algebraMap_ne_zero r.denom_ne_zero) hQ_emb).mp heq
  have hdvd1 : Q ∣ r.denom := hcop.symm.dvd_of_dvd_mul_left (Dvd.intro_left r.num hcross)
  have hdvd2 : r.denom ∣ Q := r.isCoprime_num_denom.symm.dvd_of_dvd_mul_left (Dvd.intro_left P hcross.symm)
  obtain ⟨u, hu_ass⟩ := associated_of_dvd_dvd hdvd1 hdvd2
  obtain ⟨c, hc_unit, hc_eq⟩ := Polynomial.isUnit_iff.mp u.isUnit
  have hc0 : c ≠ 0 := hc_unit.ne_zero
  have hden_eq : r.denom = C c * Q := by rw [← hu_ass, ← hc_eq, mul_comm]
  have hnum_eq : r.num = C c * P := by
    rw [hden_eq] at hcross
    exact mul_right_cancel₀ hQ (by linear_combination hcross)
  change max r.num.natDegree r.denom.natDegree = max P.natDegree Q.natDegree
  rw [hnum_eq, hden_eq, Polynomial.natDegree_C_mul hc0, Polynomial.natDegree_C_mul hc0]

theorem uDeg_iotaPt (hp5 : 5 ≤ p) {a b : ZMod p} (hd : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    uDeg a b (cubicPoly p a b) (iotaPt p hp5 hd) = 1 := by
  have hf_ne : embP p (cubicPoly p a b) ≠ 0 := RatFunc.algebraMap_ne_zero (monic_cubicPoly p a b).ne_zero
  unfold iotaPt
  rw [uDeg_of_coprime_div p X 1 _ isCoprime_one_right one_ne_zero (by
    rw [map_mul, map_one, div_one, mul_div_cancel_right₀ _ hf_ne])]
  simp

theorem uDeg_frobPt (hp5 : 5 ≤ p) {a b : ZMod p} (hd : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    uDeg a b (cubicPoly p a b) (frobPt p hp5 hd) = p := by
  have hf_ne : embP p (cubicPoly p a b) ≠ 0 := RatFunc.algebraMap_ne_zero (monic_cubicPoly p a b).ne_zero
  unfold frobPt
  rw [uDeg_of_coprime_div p (X ^ p) 1 _ isCoprime_one_right one_ne_zero (by
    rw [map_mul, map_one, div_one, mul_div_cancel_right₀ _ hf_ne])]
  simp

/-- Fiber cardinality `#{y : ZMod p | y² = f(x₀)} ∈ {0, 1, 2}` over `x₀ ∈ ZMod p`. -/
def ptsAt (a b x₀ : ZMod p) : ℕ :=
  (Finset.univ.filter fun y : ZMod p ↦ y ^ 2 = (cubicPoly p a b).eval x₀).card

theorem sum_ptsAt_eq_affinePoints (a b : ZMod p) :
    ∑ x₀ : ZMod p, ptsAt p a b x₀ = affinePoints p a b := by
  unfold affinePoints ptsAt
  have hbij : (Finset.univ.filter fun P : ZMod p × ZMod p ↦ P.2 ^ 2 = P.1 ^ 3 + a * P.1 + b) =
      Finset.univ.biUnion (fun x₀ : ZMod p ↦
        (Finset.univ.filter fun y : ZMod p ↦ y ^ 2 = (cubicPoly p a b).eval x₀).image (fun y ↦ (x₀, y))) := by
    ext ⟨x₀, y₀⟩
    simp [eval_cubicPoly]
  rw [hbij, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun x₀ _ ↦
      (Finset.card_image_of_injective _ (f := fun y : ZMod p ↦ (x₀, y)) fun y₁ y₂ h ↦ (Prod.mk.inj h).2).symm
  · intro x₁ _ x₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro P h₁ h₂
    obtain ⟨y₁, _, rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨y₂, _, heq⟩ := Finset.mem_image.mp h₂
    exact hne (Prod.mk.inj heq).1.symm

/-- Exact classification of `ptsAt p a b x₀` via Euler's criterion `(f(x₀))^{(p-1)/2} ∈ {0, 1, -1}` (`p ≥ 5`). -/
theorem ptsAt_cases (hp5 : 5 ≤ p) (a b x₀ : ZMod p) :
    let m := (p - 1) / 2
    let v := (cubicPoly p a b).eval x₀
    (v = 0 ∧ ptsAt p a b x₀ = 1) ∨
    (v ≠ 0 ∧ v ^ m = 1 ∧ ptsAt p a b x₀ = 2) ∨
    (v ≠ 0 ∧ v ^ m = -1 ∧ ptsAt p a b x₀ = 0) := by
  intro m v
  have hp2 : p ≠ 2 := by omega
  have h2_ne : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod5 p hp5
  have hodd : p % 2 = 1 := hp.out.mod_two_eq_one_iff_ne_two.mpr hp2
  have hm2 : 2 * m = p - 1 := by dsimp [m]; omega
  by_cases hv0 : v = 0
  · left
    refine ⟨hv0, ?_⟩
    have hfilt : (Finset.univ.filter fun y : ZMod p ↦ y ^ 2 = v) = {0} := by
      ext y; simp [hv0]
    unfold ptsAt; change (Finset.univ.filter fun y : ZMod p ↦ y ^ 2 = v).card = 1
    rw [hfilt, Finset.card_singleton]
  · have hpow_sq : (v ^ m) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, hm2, ZMod.pow_card_sub_one_eq_one hv0]
    rcases sq_eq_one_iff.mp hpow_sq with hm1 | hmn1
    · -- Does there exist `y` with `y² = v`? Check via `(X² - C v)` roots vs `X^{p-1} - 1`!
      by_cases hsq : ∃ y₀ : ZMod p, y₀ ^ 2 = v
      · right; left
        refine ⟨hv0, hm1, ?_⟩
        obtain ⟨y₀, hy₀⟩ := hsq
        have hy₀_ne : y₀ ≠ 0 := fun h0 ↦ hv0 (by rw [← hy₀, h0, zero_pow (by decide)])
        have hne_neg : y₀ ≠ -y₀ := fun h ↦ h2_ne (mul_right_cancel₀ hy₀_ne (by linear_combination h))
        have hfilt : (Finset.univ.filter fun y : ZMod p ↦ y ^ 2 = v) = {y₀, -y₀} := by
          ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, ← hy₀, sq_eq_sq_iff_eq_or_eq_neg]
        unfold ptsAt; change (Finset.univ.filter fun y : ZMod p ↦ y ^ 2 = v).card = 2
        rw [hfilt, Finset.card_pair hne_neg]
      · exfalso
        -- Count squares in `(ZMod p)ˣ` vs roots of `X^m - 1`:
        have hchi := ZMod.euler_criterion p hv0
        have hnsq : ¬ IsSquare v := fun ⟨r, hr⟩ ↦ hsq ⟨r, by rw [sq, ← hr]⟩
        have h_m1 : v ^ (p / 2) = -1 := by
          have hnc : p / 2 = m := by dsimp [m]; omega
          -- `ZMod.euler_criterion` gives `IsSquare v ↔ v ^ (p / 2) = 1`:
          have hnot1 : v ^ (p / 2) ≠ 1 := fun h1 ↦ hnsq (hchi.mpr h1)
          rw [hnc] at hnot1
          exact absurd hm1 hnot1
        have hnc : p / 2 = m := by dsimp [m]; omega
        rw [hnc, hm1] at h_m1
        exact h2_ne (by linear_combination h_m1)
    · right; right
      refine ⟨hv0, hmn1, ?_⟩
      have hfilt : (Finset.univ.filter fun y : ZMod p ↦ y ^ 2 = v) = ∅ := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hy
        have hy_ne : y ≠ 0 := fun h0 ↦ hv0 (by rw [← hy, h0, zero_pow (by decide)])
        have h1 : v ^ m = 1 := by
          rw [← hy, ← pow_mul, hm2, ZMod.pow_card_sub_one_eq_one hy_ne]
        rw [h1] at hmn1
        exact h2_ne (by linear_combination hmn1)
      unfold ptsAt; change (Finset.univ.filter fun y : ZMod p ↦ y ^ 2 = v).card = 0
      rw [hfilt, Finset.card_empty]

theorem ptsAt_le_two (hp5 : 5 ≤ p) (a b x₀ : ZMod p) : ptsAt p a b x₀ ≤ 2 := by
  rcases ptsAt_cases p hp5 a b x₀ with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> omega

/-- Over `ZMod p`, `X^p - X = ∏ x₀ : ZMod p, (X - C x₀)`. -/
theorem Xp_sub_X_eq_prod :
    (X ^ p - X : (ZMod p)[X]) = ∏ x₀ : ZMod p, (X - C x₀) := by
  let P : (ZMod p)[X] := X ^ p - X
  let Q : (ZMod p)[X] := ∏ x₀ : ZMod p, (X - C x₀)
  have hP_monic : P.Monic := Polynomial.monic_X_pow_sub (by simp [hp.out.one_lt])
  have hQ_monic : Q.Monic := Polynomial.monic_prod_of_monic _ _ fun x₀ _ ↦ Polynomial.monic_X_sub_C x₀
  have hP_deg : P.natDegree = p := by
    dsimp [P]
    rw [sub_eq_add_neg, Polynomial.natDegree_add_eq_left_of_natDegree_lt
      (by rw [Polynomial.natDegree_neg, Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; exact hp.out.one_lt),
      Polynomial.natDegree_X_pow]
  have hQ_deg : Q.natDegree = p := by
    dsimp [Q]
    rw [Polynomial.natDegree_prod_of_monic _ _ fun x₀ _ ↦ Polynomial.monic_X_sub_C x₀]
    simp [ZMod.card]
  have hdvd : Q ∣ P := by
    dsimp [Q]
    refine Finset.prod_dvd_of_coprime (fun x₁ _ x₂ _ hne ↦ ?_) (fun x₀ _ ↦ ?_)
    · exact Polynomial.pairwise_coprime_X_sub_C Function.injective_id hne
    · rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
      dsimp [P]
      simp [ZMod.pow_card]
  obtain ⟨R, hR⟩ := hdvd
  have hR_monic : R.Monic := by
    rw [Polynomial.Monic.def]
    have hl := congrArg Polynomial.leadingCoeff hR
    rw [hP_monic.leadingCoeff, Polynomial.leadingCoeff_mul, hQ_monic.leadingCoeff, one_mul] at hl
    exact hl.symm
  have hR_deg : R.natDegree = 0 := by
    have hd := congrArg Polynomial.natDegree hR
    rw [hP_deg, Polynomial.natDegree_mul hQ_monic.ne_zero hR_monic.ne_zero, hQ_deg] at hd
    omega
  change P = Q
  rw [hR, Polynomial.eq_one_of_monic_natDegree_zero hR_monic hR_deg, mul_one]

/-- **H2 (`uDeg_frobPt_sub_iotaPt`).** On `twist a b f` over `𝔽_p(x)` (`p ≥ 5`),
`uDeg a b f (frobPt - iotaPt) = affinePoints p a b + 1`. -/
theorem uDeg_frobPt_sub_iotaPt (hp5 : 5 ≤ p) {a b : ZMod p} (hd : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    uDeg a b (cubicPoly p a b) (frobPt p hp5 hd - iotaPt p hp5 hd) = affinePoints p a b + 1 := by
  classical
  set f := cubicPoly p a b
  set m := (p - 1) / 2
  have hodd : p % 2 = 1 := hp.out.mod_two_eq_one_iff_ne_two.mpr (by omega)
  have hm2 : 2 * m = p - 1 := by dsimp [m]; omega
  have hf_monic : f.Monic := monic_cubicPoly p a b
  have hf_deg : f.natDegree = 3 := natDegree_cubicPoly p a b
  have hf_ne : embP p f ≠ 0 := RatFunc.algebraMap_ne_zero hf_monic.ne_zero
  -- Abscissas of `frobPt` and `-iotaPt` are distinct since `X^p ≠ X`:
  have hXp_ne_X : (X ^ p - X : (ZMod p)[X]) ≠ 0 := by
    rw [Xp_sub_X_eq_prod p]
    exact (Polynomial.monic_prod_of_monic _ _ fun x₀ _ ↦ Polynomial.monic_X_sub_C x₀).ne_zero
  have hX_ne : embP p (X ^ p * f) ≠ embP p (X * f) := by
    intro h
    have h1 := mul_right_cancel₀ hf_monic.ne_zero (RatFunc.algebraMap_injective (ZMod p) h)
    exact hXp_ne_X (sub_eq_zero.mpr h1)
  -- Compute the abscissa of `frobPt - iotaPt = frobPt + (-iotaPt)`:
  let Num : (ZMod p)[X] := f * (f ^ m + 1) ^ 2 - (X ^ p + X) * (X ^ p - X) ^ 2
  let Den : (ZMod p)[X] := (X ^ p - X) ^ 2
  have hDen_ne : Den ≠ 0 := pow_ne_zero 2 hXp_ne_X
  have hsub_coords : ∃ X_diff Y_diff h_diff,
      frobPt p hp5 hd - iotaPt p hp5 hd = .some X_diff Y_diff h_diff ∧
      X_diff / embP p f = embP p Num / embP p Den := by
    unfold frobPt iotaPt
    rw [sub_eq_add_neg, WeierstrassCurve.Affine.Point.neg_some]
    have hnot_opp : ¬ (embP p (X ^ p * cubicPoly p a b) = embP p (X * cubicPoly p a b) ∧
        embP p (cubicPoly p a b ^ ((p - 1) / 2 + 2)) =
          (twist a b (cubicPoly p a b)).negY (embP p (X * cubicPoly p a b))
            ((twist a b (cubicPoly p a b)).negY (embP p (X * cubicPoly p a b))
              (embP p (cubicPoly p a b ^ 2)))) :=
      fun h ↦ by dsimp only [f] at hX_ne; exact hX_ne h.1
    rw [WeierstrassCurve.Affine.Point.add_some hnot_opp]
    refine ⟨_, _, _, rfl, ?_⟩
    have hnegY : (twist a b f).negY (embP p (X * f)) (embP p (f ^ 2)) = -embP p (f ^ 2) := by
      change (short _ _).negY _ _ = _; rw [negY_short]
    have hslope : (twist a b f).slope (embP p (X ^ p * f)) (embP p (X * f))
        (embP p (f ^ (m + 2))) ((twist a b f).negY (embP p (X * f)) (embP p (f ^ 2))) =
        embP p (f * (f ^ m + 1)) / embP p (X ^ p - X) := by
      rw [hnegY]
      change (short _ _).slope _ _ _ _ = _
      rw [WeierstrassCurve.Affine.slope_of_X_ne hX_ne]
      have hXp_emb : embP p (X ^ p - X) ≠ 0 := RatFunc.algebraMap_ne_zero hXp_ne_X
      have hm_f : f ^ (m + 2) + f ^ 2 = f ^ 2 * (f ^ m + 1) := by rw [pow_add]; ring
      have hdx : X ^ p * f - X * f = (X ^ p - X) * f := by ring
      have hy_num : embP p (f ^ (m + 2)) - -embP p (f ^ 2) = embP p (f ^ 2 * (f ^ m + 1)) := by
        rw [sub_neg_eq_add, ← map_add, hm_f]
      have hx_den : embP p (X ^ p * f) - embP p (X * f) = embP p ((X ^ p - X) * f) := by
        rw [← map_sub, hdx]
      rw [hy_num, hx_den, map_mul, map_mul, pow_two, map_mul]
      field_simp [hXp_emb, hf_ne]
      rw [← map_mul]
    change ((short _ _).addX _ _ _) / embP p f = _
    rw [addX_short, hslope]
    have hXp_emb : embP p (X ^ p - X) ≠ 0 := RatFunc.algebraMap_ne_zero hXp_ne_X
    have hDen_emb : embP p Den = embP p (X ^ p - X) ^ 2 := by
      dsimp only [Den]; rw [map_pow]
    rw [hDen_emb]
    dsimp only [f] at hf_ne ⊢
    field_simp [hXp_emb, hf_ne]
    simp only [← map_pow, ← map_mul, ← map_sub]
    congr 1
    dsimp only [Num, f]
    ring
  obtain ⟨X_diff, Y_diff, h_diff, hpt_eq, hu_eq⟩ := hsub_coords
  -- Show `Num` is monic of degree `2 * p + 1`:
  have hNum_clean : Num = X ^ (2 * p + 1) +
      (C a * X ^ p + C b + 2 * f ^ (m + 1) + f + X ^ (p + 2) - X ^ 3) := by
    dsimp [Num]
    have hfp : f * (f ^ m) ^ 2 = X ^ (3 * p) + C a * X ^ p + C b := by
      have he : f * (f ^ m) ^ 2 = f ^ p := by
        rw [mul_comm, ← pow_mul, ← pow_succ, mul_comm m 2, hm2, Nat.sub_add_cancel hp.out.pos]
      rw [he]; exact cubicPoly_pow_prime p a b
    have hfm1 : f * f ^ m = f ^ (m + 1) := by rw [pow_succ']
    have hexp2 : ((X : (ZMod p)[X]) ^ p + X) * (X ^ p - X) ^ 2 =
        X ^ (3 * p) - X ^ (2 * p + 1) - X ^ (p + 2) + X ^ 3 := by
      have hp3 : (X : (ZMod p)[X]) ^ p * (X ^ p) ^ 2 = X ^ (3 * p) := by
        rw [← pow_mul, ← pow_add]; congr 1; omega
      have hp21 : (X : (ZMod p)[X]) * (X ^ p) ^ 2 = X ^ (2 * p + 1) := by
        rw [← pow_mul, ← pow_succ']; congr 1; omega
      have hp12 : (X : (ZMod p)[X]) ^ p * X ^ 2 = X ^ (p + 2) := by rw [← pow_add]
      have hring : ((X : (ZMod p)[X]) ^ p + X) * (X ^ p - X) ^ 2 =
          X ^ p * (X ^ p) ^ 2 - X * (X ^ p) ^ 2 - X ^ p * X ^ 2 + X ^ 3 := by ring
      linear_combination hring + hp3 - hp21 - hp12
    linear_combination (by ring : f * (f ^ m + 1) ^ 2 - (X ^ p + X) * (X ^ p - X) ^ 2 =
      f * (f ^ m) ^ 2 + 2 * (f * f ^ m) + f - (X ^ p + X) * (X ^ p - X) ^ 2) + hfp + 2 * hfm1 - hexp2
  have hrem_deg : (C a * X ^ p + C b + 2 * f ^ (m + 1) + f + X ^ (p + 2) - X ^ 3).natDegree < 2 * p + 1 := by
    have hd1 : (C a * X ^ p).natDegree < 2 * p + 1 :=
      (Polynomial.natDegree_C_mul_le a (X ^ p)).trans_lt (by rw [Polynomial.natDegree_X_pow]; omega)
    have hd2 : (C b : (ZMod p)[X]).natDegree < 2 * p + 1 := by rw [Polynomial.natDegree_C]; omega
    have hd3 : (2 * f ^ (m + 1)).natDegree < 2 * p + 1 := by
      have hle : (2 * f ^ (m + 1)).natDegree ≤ (f ^ (m + 1)).natDegree := by
        rw [show (2 : (ZMod p)[X]) = C (2 : ZMod p) from (map_ofNat C 2).symm]
        exact Polynomial.natDegree_C_mul_le (2 : ZMod p) (f ^ (m + 1))
      have hpow : (f ^ (m + 1)).natDegree ≤ (m + 1) * 3 := by
        rw [← hf_deg]
        exact Polynomial.natDegree_pow_le
      omega
    have hd4 : f.natDegree < 2 * p + 1 := by rw [hf_deg]; omega
    have hd5 : (X ^ (p + 2) : (ZMod p)[X]).natDegree < 2 * p + 1 := by rw [Polynomial.natDegree_X_pow]; omega
    have hd6 : (X ^ 3 : (ZMod p)[X]).natDegree < 2 * p + 1 := by rw [Polynomial.natDegree_X_pow]; omega
    refine (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt ?_ hd6)
    refine (Polynomial.natDegree_add_le _ _).trans_lt (max_lt ?_ hd5)
    refine (Polynomial.natDegree_add_le _ _).trans_lt (max_lt ?_ hd4)
    refine (Polynomial.natDegree_add_le _ _).trans_lt (max_lt ?_ hd3)
    exact (Polynomial.natDegree_add_le _ _).trans_lt (max_lt hd1 hd2)
  have hNum_monic : Num.Monic := by
    rw [hNum_clean]
    have hdeg_lt : (C a * X ^ p + C b + 2 * f ^ (m + 1) + f + X ^ (p + 2) - X ^ 3).degree <
        (X ^ (2 * p + 1) : (ZMod p)[X]).degree :=
      Polynomial.degree_lt_degree (by rw [Polynomial.natDegree_X_pow]; exact hrem_deg)
    rw [Polynomial.degree_X_pow] at hdeg_lt
    exact Polynomial.monic_X_pow_add hdeg_lt
  have hNum_deg : Num.natDegree = 2 * p + 1 := by
    rw [hNum_clean, Polynomial.natDegree_add_eq_left_of_natDegree_lt
      (by rw [Polynomial.natDegree_X_pow]; exact hrem_deg), Polynomial.natDegree_X_pow]
  -- Explicit gcd factorization `Den = G₀ * Q₁` and `Num = G₀ * P₁`:
  let G₀ : (ZMod p)[X] := ∏ x₀ : ZMod p, (X - C x₀) ^ (2 - ptsAt p a b x₀)
  let Q₁ : (ZMod p)[X] := ∏ x₀ : ZMod p, (X - C x₀) ^ (ptsAt p a b x₀)
  have hG₀_monic : G₀.Monic := Polynomial.monic_prod_of_monic _ _ fun x₀ _ ↦ (Polynomial.monic_X_sub_C x₀).pow _
  have hQ₁_monic : Q₁.Monic := Polynomial.monic_prod_of_monic _ _ fun x₀ _ ↦ (Polynomial.monic_X_sub_C x₀).pow _
  have hDen_fac : G₀ * Q₁ = Den := by
    dsimp [G₀, Q₁, Den]
    rw [← Finset.prod_mul_distrib, Xp_sub_X_eq_prod p, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun x₀ _ ↦ ?_
    rw [← pow_add, Nat.sub_add_cancel (ptsAt_le_two p hp5 a b x₀)]
  -- Show `(X - C x₀) ^ (2 - ptsAt p a b x₀) ∣ Num` and `(X - C x₀) ^ (2 - ptsAt + 1) ∤ Num` when `ptsAt > 0`:
  have hlocal : ∀ x₀ : ZMod p,
      (X - C x₀) ^ (2 - ptsAt p a b x₀) ∣ Num ∧
      (0 < ptsAt p a b x₀ → ¬ ((X - C x₀) ^ (2 - ptsAt p a b x₀ + 1) ∣ Num)) := by
    intro x₀
    have hXp_eval : (X ^ p - X : (ZMod p)[X]).eval x₀ = 0 := by simp [ZMod.pow_card]
    have hXp_dvd : (X - C x₀) ∣ (X ^ p - X) := Polynomial.dvd_iff_isRoot.mpr hXp_eval
    have hDen_dvd2 : (X - C x₀) ^ 2 ∣ (X ^ p + X) * (X ^ p - X) ^ 2 :=
      dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hXp_dvd 2) _
    rcases ptsAt_cases p hp5 a b x₀ with ⟨hv0, hpt1⟩ | ⟨hvnz, hm_pos1, hpt2⟩ | ⟨hvnz, hm_neg1, hpt0⟩
    · -- `f(x₀) = 0`, `ptsAt = 1`, `2 - ptsAt = 1`:
      rw [hpt1]
      have hf_dvd : (X - C x₀) ∣ f := Polynomial.dvd_iff_isRoot.mpr hv0
      have hdvd1 : (X - C x₀) ^ 1 ∣ Num := by
        rw [pow_one]
        exact dvd_sub (dvd_mul_of_dvd_left hf_dvd _) (dvd_trans (dvd_pow_self _ (by decide)) hDen_dvd2)
      refine ⟨hdvd1, fun _ hdvd2 ↦ ?_⟩
      -- If `(X - C x₀)^2 ∣ Num`, then `(X - C x₀)^2 ∣ f * (f^m + 1)^2`:
      have hdvd_f : (X - C x₀) ^ 2 ∣ f * (f ^ m + 1) ^ 2 := by
        have : f * (f ^ m + 1) ^ 2 = Num + (X ^ p + X) * (X ^ p - X) ^ 2 := by dsimp [Num]; ring
        rw [this]
        exact dvd_add hdvd2 hDen_dvd2
      -- `(f^m + 1).eval x₀ = 0^m + 1 = 1 ≠ 0` (`0 < m` since `p ≥ 5`), so `IsCoprime (X - C x₀) ((f^m + 1)^2)`!
      have hm_ne0 : (p - 1) / 2 ≠ 0 := by omega
      have hev1 : ((f ^ m + 1) ^ 2).eval x₀ = 1 := by
        dsimp only [f, m]
        rw [eval_pow, eval_add, eval_pow, eval_one, hv0, zero_pow hm_ne0, zero_add, one_pow]
      have hnot_dvd1 : ¬ ((X - C x₀) ∣ (f ^ m + 1) ^ 2) := by
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, hev1]; exact one_ne_zero
      have hcop_lin : IsCoprime ((X - C x₀) ^ 2) ((f ^ m + 1) ^ 2) := by
        have hirr : Irreducible (X - C x₀) := Polynomial.irreducible_X_sub_C x₀
        exact (hirr.coprime_iff_not_dvd.mpr hnot_dvd1).pow_left
      have hdvd_f2 : (X - C x₀) ^ 2 ∣ f := hcop_lin.dvd_of_dvd_mul_right hdvd_f
      -- Then `f.derivative.eval x₀ = 0`, contradicting `deriv_ne_zero_of_root` (`4a³ + 27b² ≠ 0`)!
      obtain ⟨Q_f, hQf⟩ := hdvd_f2
      have hder0 : f.derivative.eval x₀ = 0 := by
        rw [hQf, sq, mul_assoc, Polynomial.derivative_mul, Polynomial.derivative_mul,
          Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C]
        simp
      have hder_val : f.derivative.eval x₀ = 3 * x₀ ^ 2 + a := by
        dsimp [f, cubicPoly]
        simp [Polynomial.derivative_pow]
      have hroot_val : x₀ ^ 3 + a * x₀ + b = 0 := by simpa [f, eval_cubicPoly] using hv0
      exact deriv_ne_zero_of_root a b hd hroot_val (hder_val ▸ hder0)
    · -- `f(x₀) ≠ 0`, `f(x₀)^m = 1`, `ptsAt = 2`, `2 - ptsAt = 0`:
      rw [hpt2]
      refine ⟨one_dvd Num, fun _ hdvd1 ↦ ?_⟩
      simp only [Nat.sub_self, zero_add, pow_one, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def] at hdvd1
      have hev_Num : Num.eval x₀ = 4 * f.eval x₀ := by
        dsimp only [Num, f, m]
        simp only [eval_sub, eval_mul, eval_pow, eval_add, eval_X, eval_one, ZMod.pow_card, sub_self,
          zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero, hm_pos1]
        ring
      rw [hev_Num] at hdvd1
      have h4_ne : (4 : ZMod p) ≠ 0 := by rw [show (4 : ZMod p) = 2 ^ 2 by norm_num]; exact pow_ne_zero 2 (two_ne_zero_zmod5 p hp5)
      exact mul_ne_zero h4_ne hvnz hdvd1
    · -- `f(x₀) ≠ 0`, `f(x₀)^m = -1`, `ptsAt = 0`, `2 - ptsAt = 2`:
      rw [hpt0]
      refine ⟨?_, fun hpos ↦ absurd hpos (Nat.not_lt_zero 0)⟩
      have hfm_root : (f ^ m + 1).eval x₀ = 0 := by
        dsimp only [f, m]
        simp only [eval_add, eval_pow, eval_one, hm_neg1, neg_add_cancel]
      have hfm_dvd : (X - C x₀) ∣ (f ^ m + 1) := Polynomial.dvd_iff_isRoot.mpr hfm_root
      exact dvd_sub (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hfm_dvd 2) _) hDen_dvd2
  -- Pairwise coprimality of `(X - C x₀)^(2 - ptsAt)` gives `G₀ ∣ Num`:
  have hG₀_dvd : G₀ ∣ Num := by
    dsimp [G₀]
    refine Finset.prod_dvd_of_coprime (fun x₁ _ x₂ _ hne ↦ ?_) (fun x₀ _ ↦ (hlocal x₀).1)
    exact (Polynomial.pairwise_coprime_X_sub_C Function.injective_id hne).pow
  obtain ⟨P₁, hP₁_eq⟩ := hG₀_dvd
  have hP₁_monic : P₁.Monic := by
    rw [Polynomial.Monic.def]
    have hl := congrArg Polynomial.leadingCoeff hP₁_eq
    rw [hNum_monic.leadingCoeff, Polynomial.leadingCoeff_mul, hG₀_monic.leadingCoeff, one_mul] at hl
    exact hl.symm
  -- Show `IsCoprime P₁ Q₁`: if `(X - C x₀)` divided `P₁` at some `ptsAt x₀ > 0`, `(X - C x₀)^(2 - ptsAt + 1)` would divide `Num`!
  have hcop_P₁Q₁ : IsCoprime P₁ Q₁ := by
    dsimp [Q₁]
    rw [IsCoprime.prod_right_iff]
    intro x₀ _
    rcases Nat.eq_zero_or_pos (ptsAt p a b x₀) with hz | hpos
    · rw [hz, pow_zero]; exact isCoprime_one_right
    · refine ((Polynomial.irreducible_X_sub_C x₀).coprime_iff_not_dvd.mpr ?_).symm.pow_right
      intro hdvdP₁
      obtain ⟨W, hW⟩ := hdvdP₁
      apply (hlocal x₀).2 hpos
      have hG_split : ∃ R₀, G₀ = (X - C x₀) ^ (2 - ptsAt p a b x₀) * R₀ := by
        dsimp [G₀]
        exact ⟨∏ y ∈ Finset.univ.erase x₀, (X - C y) ^ (2 - ptsAt p a b y),
          (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x₀)).symm⟩
      obtain ⟨R₀, hR₀⟩ := hG_split
      refine ⟨R₀ * W, ?_⟩
      rw [hP₁_eq, hR₀, hW, pow_succ]
      ring
  -- Compute degrees of `G₀`, `Q₁`, and `P₁`:
  have hG₀_deg : G₀.natDegree = ∑ x₀ : ZMod p, (2 - ptsAt p a b x₀) := by
    dsimp [G₀]
    rw [Polynomial.natDegree_prod_of_monic _ _ fun x₀ _ ↦ (Polynomial.monic_X_sub_C x₀).pow _]
    refine Finset.sum_congr rfl fun x₀ _ ↦ ?_
    rw [Polynomial.natDegree_pow' (by rw [(Polynomial.monic_X_sub_C x₀).leadingCoeff, one_pow]; exact one_ne_zero),
      Polynomial.natDegree_X_sub_C, mul_one]
  have hQ₁_deg : Q₁.natDegree = affinePoints p a b := by
    rw [← sum_ptsAt_eq_affinePoints p a b]
    dsimp [Q₁]
    rw [Polynomial.natDegree_prod_of_monic _ _ fun x₀ _ ↦ (Polynomial.monic_X_sub_C x₀).pow _]
    refine Finset.sum_congr rfl fun x₀ _ ↦ ?_
    rw [Polynomial.natDegree_pow' (by rw [(Polynomial.monic_X_sub_C x₀).leadingCoeff, one_pow]; exact one_ne_zero),
      Polynomial.natDegree_X_sub_C, mul_one]
  have hsum_2 : G₀.natDegree + Q₁.natDegree = 2 * p := by
    have hd := congrArg Polynomial.natDegree hDen_fac
    have hDen_deg : Den.natDegree = 2 * p := by
      dsimp [Den]
      rw [Xp_sub_X_eq_prod p]
      have hm := Polynomial.monic_prod_of_monic Finset.univ (fun x₀ : ZMod p ↦ X - C x₀)
        fun x₀ _ ↦ Polynomial.monic_X_sub_C x₀
      rw [Polynomial.natDegree_pow' (by rw [hm.leadingCoeff, one_pow]; exact one_ne_zero),
        Polynomial.natDegree_prod_of_monic _ _ fun x₀ _ ↦ Polynomial.monic_X_sub_C x₀]
      simp [ZMod.card, mul_comm]
    rw [Polynomial.natDegree_mul hG₀_monic.ne_zero hQ₁_monic.ne_zero, hDen_deg] at hd
    exact hd
  have hP₁_deg : P₁.natDegree = affinePoints p a b + 1 := by
    have hd := congrArg Polynomial.natDegree hP₁_eq
    rw [hNum_deg, Polynomial.natDegree_mul hG₀_monic.ne_zero hP₁_monic.ne_zero] at hd
    omega
  -- Cancel `embP p G₀` in `embP p Num / embP p Den`:
  have hG₀_emb : embP p G₀ ≠ 0 := RatFunc.algebraMap_ne_zero hG₀_monic.ne_zero
  have hu_red : X_diff / embP p f = embP p P₁ / embP p Q₁ := by
    rw [hu_eq, hP₁_eq, ← hDen_fac, map_mul, map_mul, mul_div_mul_left _ _ hG₀_emb]
  rw [hpt_eq, uDeg_of_coprime_div p P₁ Q₁ h_diff hcop_P₁Q₁ hQ₁_monic.ne_zero hu_red, hP₁_deg, hQ₁_deg]
  omega

/-- **H3a (`hasse_bound_of_prime`).** Hasse's bound `(frobTrace p a b)² < 4p` at every prime `p ≥ 5`. -/
theorem hasse_bound_of_prime (hp5 : 5 ≤ p) {a b : ZMod p} (hd : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    (frobTrace p a b) ^ 2 < 4 * (p : ℤ) := by
  classical
  set f := cubicPoly p a b
  have h2_ne : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod5 p hp5
  have hdisc_ne : asDisc a b ≠ 0 := by
    unfold asDisc
    have h16 : (-16 : ZMod p) = -(2 ^ 4) := by norm_num
    rw [h16]
    exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 4 h2_ne)) hd
  have hf_ne : f ≠ 0 := (monic_cubicPoly p a b).ne_zero
  let q : (twist a b f).Point → ℤ := fun P ↦ (uDeg a b f P : ℤ)
  have hpar : ∀ P Q, q (P + Q) + q (P - Q) = 2 * q P + 2 * q Q := by
    intro P Q
    dsimp [q]
    exact_mod_cast parallelogram a b f hdisc_ne hf_ne P Q
  set π := frobPt p hp5 hd
  set ι := iotaPt p hp5 hd
  set t := frobTrace p a b
  have hq_π : q π = (p : ℤ) := by dsimp [q, π]; rw [uDeg_frobPt p hp5 hd]
  have hq_nι : q (-ι) = 1 := by
    have h0 : q 0 = 0 := by dsimp [q]; rw [uDeg_zero]; rfl
    have hneg := hpar 0 ι
    rw [zero_add, zero_sub, h0] at hneg
    have hq_ι : q ι = 1 := by dsimp [q, ι]; rw [uDeg_iotaPt p hp5 hd]; rfl
    linarith
  have hq_diff : q (π + (-ι)) = (p : ℤ) + 1 - t := by
    rw [← sub_eq_add_neg]
    dsimp [q, π, ι, t, frobTrace]
    rw [uDeg_frobPt_sub_iotaPt p hp5 hd]
    omega
  -- Apply `quadratic_combo` at `x = π`, `y = -ι`, `n = t / 2`:
  set k : ℤ := t / 2
  have hnn : 0 ≤ q (π + k • (-ι)) := Nat.cast_nonneg _
  rw [quadratic_combo q hpar π (-ι) k, hq_π, hq_nι, hq_diff] at hnn
  have hineq : 0 ≤ (p : ℤ) - t * k + k ^ 2 := by linarith
  -- Split on parity of `t`:
  rcases Int.even_or_odd t with ⟨m, hm_eq⟩ | ⟨m, hm_eq⟩
  · -- `t = m + m = 2 * m`: `k = m`, so `m² ≤ p`, and `m² ≠ p` because `p` is prime!
    have hk : k = m := by dsimp [k]; omega
    rw [hk, hm_eq] at hineq
    rw [hm_eq]
    have hm_le : m ^ 2 ≤ (p : ℤ) := by nlinarith
    have hm_ne : m ^ 2 ≠ (p : ℤ) := by
      intro heq
      have hnat : m.natAbs * m.natAbs = p := by
        have hsq : m.natAbs ^ 2 = p := by zify; simpa [sq_abs] using heq
        rwa [sq] at hsq
      have hdvd : p ∣ m.natAbs * m.natAbs := ⟨1, by omega⟩
      have hdvd1 : p ∣ m.natAbs := (hp.out.dvd_mul.mp hdvd).elim id id
      obtain ⟨r, hr⟩ := hdvd1
      rcases Nat.eq_zero_or_pos r with rfl | hr_pos
      · rw [hr, mul_zero, mul_zero] at hnat; omega
      · have hle : p ≤ m.natAbs := by rw [hr]; exact Nat.le_mul_of_pos_right p hr_pos
        nlinarith [hle, hnat, hp5]
    have hm_lt : m ^ 2 < (p : ℤ) := lt_of_le_of_ne hm_le hm_ne
    nlinarith
  · -- `t = 2 * m + 1`: `k = m`, so `m * (m + 1) ≤ p`, and `m * (m + 1)` is EVEN while `p ≥ 5` is ODD!
    have hk : k = m := by dsimp [k]; omega
    rw [hk, hm_eq] at hineq
    rw [hm_eq]
    have hm_le : m * (m + 1) ≤ (p : ℤ) := by nlinarith
    have hm_ne : m * (m + 1) ≠ (p : ℤ) := by
      intro heq
      have heven : 2 ∣ m * (m + 1) := by
        rcases Int.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
        · exact ⟨r * (r + r + 1), by ring⟩
        · exact ⟨(2 * r + 1) * (r + 1), by ring⟩
      rw [heq] at heven
      have hdvd_nat : 2 ∣ p := Int.natCast_dvd_natCast.mp heven
      have hp2_eq := (Nat.dvd_prime hp.out).mp hdvd_nat
      omega
    have hm_lt : m * (m + 1) < (p : ℤ) := lt_of_le_of_ne hm_le hm_ne
    nlinarith

/-- **H3b (`hasseAt_of_prime`).** `HasseAt p` holds unconditionally at every prime `p ≥ 5`. -/
theorem hasseAt_of_prime (hp5 : 5 ≤ p) : HasseAt p :=
  fun _ab hd ↦ hasse_bound_of_prime p hp5 hd

/-- **H4 (`lawAt_of_one_sided_deuring`).** Unconditional Hasse + Kronecker–Hurwitz + Eichler–Selberg squeeze:
at every prime `p ≥ 5`, EITHER one-sided Deuring inequality across `t² < 4p` alone forces both
`(∀ t, t² < 4p → DeuringCount p t)` AND `DeltaLaw.LawAt p`! -/
theorem lawAt_of_one_sided_deuring (hp5 : 5 ≤ p)
    (hone :
      (∀ t : ℤ, t ^ 2 < 4 * (p : ℤ) →
        (pairsWithTrace p t : ℚ) ≤ (((p : ℚ) - 1) / 2) * hurwitzH (Int.toNat (4 * (p : ℤ) - t ^ 2))) ∨
      (∀ t : ℤ, t ^ 2 < 4 * (p : ℤ) →
        (((p : ℚ) - 1) / 2) * hurwitzH (Int.toNat (4 * (p : ℤ) - t ^ 2)) ≤ (pairsWithTrace p t : ℚ))) :
    (∀ t : ℤ, t ^ 2 < 4 * (p : ℤ) → DeuringCount p t) ∧ Aperanton.DeltaLaw.LawAt p :=
  lawAt_of_one_sided_deuring_and_hasse p hp5 (hasseAt_of_prime p hp5) hone

end PrimeField

end

end Aperanton.HasseBound

#print axioms Aperanton.HasseBound.iotaPt
#print axioms Aperanton.HasseBound.frobPt
#print axioms Aperanton.HasseBound.uDeg_iotaPt
#print axioms Aperanton.HasseBound.uDeg_frobPt
#print axioms Aperanton.HasseBound.uDeg_frobPt_sub_iotaPt
#print axioms Aperanton.HasseBound.hasse_bound_of_prime
#print axioms Aperanton.HasseBound.hasseAt_of_prime
#print axioms Aperanton.HasseBound.lawAt_of_one_sided_deuring
