/-
  Aperanton/AmosBoundsAllOrdersAndOneLinkRate4D.lean -- AMOS' TWO BOUNDS OF THE BESSEL QUOTIENTS AT
  EVERY ORDER, FROM TWO FUNCTIONS WHOSE DERIVATIVES ARE SQUARES, AND THE RATE OF THE LEVELS OF ONE
  LINK AT EVERY COUPLING (AB1 TO AB3, OL1 TO OL3).

  The page: the pair-tensor page (s4/pinbox/PAIR_TENSOR_2026-12-05.md of the nullcone folder),
  section 31 (staked before the first compile of this module, commit 28e819377d); it is Theorem A
  of that page's section 20, which was a desk proof quoting Amos.

  (UNB) IS NOT PROVED.  (A) IS NOT PROVED.  This module is about ONE link: no slice is in it.

  The integrals are the library's (`Su2OneLinkSharpRow4D`): `hbJ n κ = ∫₀^π sin^n θ e^{κ cos θ} dθ`
  and `hbK n κ = ∫₀^π sin^n θ cos θ e^{κ cos θ} dθ`, with `hbJ n' = hbK n`,
  `(n + 1) hbK n = κ hbJ (n + 2)` and `(n + 1) hbJ n - (n + 2) hbJ (n + 2) = κ hbK (n + 2)`.
  For `n = 2 ν` the quotient `hbK n / hbJ n` is the quotient of modified Bessel functions
  `I_{ν+1} / I_ν` (classical; quoted, not rebuilt here).

    AB1 `hasDerivAt_hbK`: `hbK n' = hbJ n - hbJ (n + 2)`.
    AB2 `hasDerivAt_amosFn`: the function `κ^(n+1) (κ K² + c K J - κ J²)` has the derivative
        `κ^(n+1) ((c - n) K² + (c - n - 2) J²)`: a square for `c = n + 2`, minus a square for
        `c = n`.
    AB3 `amos_lower`, `amos_upper`: for `κ ≥ 0`,
        `(√(κ² + ((n+2)/2)²) - (n+2)/2) J ≤ κ K ≤ (√(κ² + (n/2)²) - n/2) J`.
    OL1 `hasDerivAt_lnRatio`: `log J_k - log K_k` has the derivative
        `K_k / J_k - K_{k+2} / J_{k+2} - 1 / β`.
    OL2 `linkEnergy`, `hasDerivAt_linkEnergy`, `linkEnergy_ge`.
    OL3 `oneLink_rate_le`, `oneLink_rate` (THEOREM A): for `N ≥ 1` and `β > 0` the level of the
        dimension `N + 1` of one link falls at most at the relative rate
        `kappaA β = 1 / (β log ((1 + √(β² + 1)) / β))`, which is `1 / (β arsinh (1 / β))`.
    OL4 `ratio_succ_le` (Turán at every order), `lnRatio_le_succ`,
        `linkEnergy_superadditive` (the pair floor of one link at every level).

  WHAT THIS IS NOT.  The identification of `linkEnergy N` with the level `log (I_1 / I_{N+1})` of
  the convolution by Wilson's class function on `L²(SU(2))` is the classical expansion
  `e^{β x} = ∑ (2 n / β) I_n(β) U_{n-1}(x)`; it is quoted, not proved here.  No slice, no
  plaquette of a slice, no rate of a level of a slice is in this module.
  Technique: classical (D. E. Amos, Math. Comp. 28 (1974) 239-251; W = 0).  The device of a
  function whose derivative is a square is the library's own at one order
  (`SU2HigherSpinHaarEnclosures4D.amos_riccati_lower_bound`), carried here to every order and to
  the upper bound.  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.Su2OneLinkSharpRow4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option autoImplicit false

namespace Aperanton.AmosBoundsAllOrdersAndOneLinkRate4D

noncomputable section

open Real Set Filter Topology
open Aperanton.Su2OneLinkSharpRow4D

/-! ## Part 1. AB1: the derivative of `hbK`, and its sign -/

/-- **AB1 (`hasDerivAt_hbK`).** `hbK n' = hbJ n - hbJ (n + 2)`: from the library's three facts,
    with no new integral. -/
theorem hasDerivAt_hbK (n : ℕ) (κ : ℝ) :
    HasDerivAt (hbK n) (hbJ n κ - hbJ (n + 2) κ) κ := by
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hfun : hbK n = fun x : ℝ ↦ x * hbJ (n + 2) x / ((n : ℝ) + 1) := by
    funext x
    rw [eq_div_iff hn]
    linear_combination ibp_a n x
  have h1 : HasDerivAt (fun x : ℝ ↦ x * hbJ (n + 2) x)
      (1 * hbJ (n + 2) κ + κ * hbK (n + 2) κ) κ :=
    (hasDerivAt_id' κ).mul (hasDerivAt_J (n + 2) κ)
  have h2 := h1.div_const ((n : ℝ) + 1)
  rw [hfun]
  refine h2.congr_deriv ?_
  rw [div_eq_iff hn]
  linear_combination (-1 : ℝ) * ibp_b n κ

lemma hbK_nonneg (n : ℕ) {κ : ℝ} (hκ : 0 ≤ κ) : 0 ≤ hbK n κ := by
  have h := ibp_a n κ
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h2 : 0 ≤ ((n : ℝ) + 1) * hbK n κ := by
    rw [h]
    exact mul_nonneg hκ (J_pos (n + 2) κ).le
  exact (mul_nonneg_iff_of_pos_left hpos).mp h2

lemma hbK_pos (n : ℕ) {κ : ℝ} (hκ : 0 < κ) : 0 < hbK n κ := by
  have h := ibp_a n κ
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h2 : 0 < ((n : ℝ) + 1) * hbK n κ := by
    rw [h]
    exact mul_pos hκ (J_pos (n + 2) κ)
  exact (mul_pos_iff_of_pos_left hpos).mp h2

/-! ## Part 2. AB2: one function, two signs -/

/-- The function `κ^(n+1) (κ K² + c K J - κ J²)` of the integrals `J = hbJ n`, `K = hbK n`. -/
def amosFn (n : ℕ) (c κ : ℝ) : ℝ :=
  κ ^ (n + 1) *
    (κ * (hbK n κ * hbK n κ) + c * hbK n κ * hbJ n κ - κ * (hbJ n κ * hbJ n κ))

lemma amosFn_zero (n : ℕ) (c : ℝ) : amosFn n c 0 = 0 := by
  simp [amosFn]

/-- **AB2 (`hasDerivAt_amosFn`).** The derivative of `amosFn n c` is
    `κ^(n+1) ((c - n) K² + (c - n - 2) J²)`. -/
theorem hasDerivAt_amosFn (n : ℕ) (c κ : ℝ) :
    HasDerivAt (amosFn n c)
      (κ ^ (n + 1) * ((c - (n : ℝ)) * (hbK n κ * hbK n κ) +
        (c - (n : ℝ) - 2) * (hbJ n κ * hbJ n κ))) κ := by
  have hJ := hasDerivAt_J n κ
  have hK := hasDerivAt_hbK n κ
  have hid := hasDerivAt_id' κ
  have hpow : HasDerivAt (fun x : ℝ ↦ x ^ (n + 1)) (((n : ℝ) + 1) * κ ^ n) κ := by
    simpa using hasDerivAt_pow (n + 1) κ
  have hA : HasDerivAt (fun x : ℝ ↦ x * (hbK n x * hbK n x))
      (1 * (hbK n κ * hbK n κ) + κ * ((hbJ n κ - hbJ (n + 2) κ) * hbK n κ +
        hbK n κ * (hbJ n κ - hbJ (n + 2) κ))) κ := hid.mul (hK.mul hK)
  have hB : HasDerivAt (fun x : ℝ ↦ c * hbK n x * hbJ n x)
      (c * (hbJ n κ - hbJ (n + 2) κ) * hbJ n κ + c * hbK n κ * hbK n κ) κ :=
    (hK.const_mul c).mul hJ
  have hC : HasDerivAt (fun x : ℝ ↦ x * (hbJ n x * hbJ n x))
      (1 * (hbJ n κ * hbJ n κ) + κ * (hbK n κ * hbJ n κ + hbJ n κ * hbK n κ)) κ :=
    hid.mul (hJ.mul hJ)
  have h : HasDerivAt (fun x : ℝ ↦ x ^ (n + 1) *
        (x * (hbK n x * hbK n x) + c * hbK n x * hbJ n x - x * (hbJ n x * hbJ n x)))
      (((n : ℝ) + 1) * κ ^ n *
          (κ * (hbK n κ * hbK n κ) + c * hbK n κ * hbJ n κ - κ * (hbJ n κ * hbJ n κ)) +
        κ ^ (n + 1) *
          ((1 * (hbK n κ * hbK n κ) + κ * ((hbJ n κ - hbJ (n + 2) κ) * hbK n κ +
              hbK n κ * (hbJ n κ - hbJ (n + 2) κ))) +
            (c * (hbJ n κ - hbJ (n + 2) κ) * hbJ n κ + c * hbK n κ * hbK n κ) -
            (1 * (hbJ n κ * hbJ n κ) + κ * (hbK n κ * hbJ n κ + hbJ n κ * hbK n κ)))) κ :=
    hpow.mul ((hA.add hB).sub hC)
  refine h.congr_deriv ?_
  linear_combination (2 * κ ^ (n + 1) * hbK n κ + c * κ ^ n * hbJ n κ) * ibp_a n κ

lemma amosLower_nonneg (n : ℕ) {κ : ℝ} (hκ : 0 ≤ κ) : 0 ≤ amosFn n ((n : ℝ) + 2) κ := by
  have hmono : MonotoneOn (amosFn n ((n : ℝ) + 2)) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact fun x _ ↦ (hasDerivAt_amosFn n _ x).continuousAt.continuousWithinAt
    · exact fun x _ ↦ (hasDerivAt_amosFn n _ x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(hasDerivAt_amosFn n _ x).deriv]
      have e : x ^ (n + 1) * (((n : ℝ) + 2 - (n : ℝ)) * (hbK n x * hbK n x) +
          ((n : ℝ) + 2 - (n : ℝ) - 2) * (hbJ n x * hbJ n x)) =
          2 * x ^ (n + 1) * (hbK n x * hbK n x) := by ring
      rw [e]
      exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (le_of_lt hx) _))
        (mul_self_nonneg _)
  have h := hmono (Set.mem_Ici.mpr le_rfl) hκ hκ
  rwa [amosFn_zero] at h

lemma amosUpper_nonpos (n : ℕ) {κ : ℝ} (hκ : 0 ≤ κ) : amosFn n (n : ℝ) κ ≤ 0 := by
  have hanti : AntitoneOn (amosFn n (n : ℝ)) (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
    · exact fun x _ ↦ (hasDerivAt_amosFn n _ x).continuousAt.continuousWithinAt
    · exact fun x _ ↦ (hasDerivAt_amosFn n _ x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(hasDerivAt_amosFn n _ x).deriv]
      have e : x ^ (n + 1) * (((n : ℝ) - (n : ℝ)) * (hbK n x * hbK n x) +
          ((n : ℝ) - (n : ℝ) - 2) * (hbJ n x * hbJ n x)) =
          -(2 * x ^ (n + 1) * (hbJ n x * hbJ n x)) := by ring
      rw [e]
      exact neg_nonpos.mpr (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (le_of_lt hx) _))
        (mul_self_nonneg _))
  have h := hanti (Set.mem_Ici.mpr le_rfl) hκ hκ
  rwa [amosFn_zero] at h

/-! ## Part 3. AB3: Amos' two bounds at every order -/

/-- **AB3 (`amos_lower`).** For `κ ≥ 0` and every `n`:
    `(√(κ² + ((n+2)/2)²) - (n+2)/2) hbJ n κ ≤ κ hbK n κ`. -/
theorem amos_lower (n : ℕ) {κ : ℝ} (hκ : 0 ≤ κ) :
    (Real.sqrt (κ ^ 2 + (((n : ℝ) + 2) / 2) ^ 2) - ((n : ℝ) + 2) / 2) * hbJ n κ ≤
      κ * hbK n κ := by
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = ((n : ℝ) + 2) / 2 := ⟨_, rfl⟩
  rw [← ha]
  have ha0 : 0 ≤ a := by
    rw [ha]
    positivity
  have hJ := J_pos n κ
  have hK := hbK_nonneg n hκ
  have hW := amosLower_nonneg n hκ
  have hQ : 0 ≤ κ * (κ * (hbK n κ * hbK n κ) + ((n : ℝ) + 2) * hbK n κ * hbJ n κ -
      κ * (hbJ n κ * hbJ n κ)) := by
    rcases hκ.eq_or_lt with h0 | hpos
    · rw [← h0]
      simp
    · unfold amosFn at hW
      exact mul_nonneg hpos.le ((mul_nonneg_iff_of_pos_left (pow_pos hpos (n + 1))).mp hW)
  have h1 : (κ ^ 2 + a ^ 2) * hbJ n κ ^ 2 ≤ (κ * hbK n κ + a * hbJ n κ) ^ 2 := by
    have e2 : (n : ℝ) + 2 = 2 * a := by
      rw [ha]
      ring
    rw [e2] at hQ
    nlinarith [hQ]
  have h2 := Real.sqrt_le_sqrt h1
  rw [Real.sqrt_sq (add_nonneg (mul_nonneg hκ hK) (mul_nonneg ha0 hJ.le)),
    Real.sqrt_mul (show (0 : ℝ) ≤ κ ^ 2 + a ^ 2 by positivity) (hbJ n κ ^ 2),
    Real.sqrt_sq hJ.le] at h2
  linarith

/-- **AB3 (`amos_upper`).** For `κ ≥ 0` and every `n`:
    `κ hbK n κ ≤ (√(κ² + (n/2)²) - n/2) hbJ n κ`. -/
theorem amos_upper (n : ℕ) {κ : ℝ} (hκ : 0 ≤ κ) :
    κ * hbK n κ ≤
      (Real.sqrt (κ ^ 2 + ((n : ℝ) / 2) ^ 2) - (n : ℝ) / 2) * hbJ n κ := by
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = (n : ℝ) / 2 := ⟨_, rfl⟩
  rw [← ha]
  have ha0 : 0 ≤ a := by
    rw [ha]
    positivity
  have hJ := J_pos n κ
  have hK := hbK_nonneg n hκ
  have hX := amosUpper_nonpos n hκ
  have hP : κ * (κ * (hbK n κ * hbK n κ) + (n : ℝ) * hbK n κ * hbJ n κ -
      κ * (hbJ n κ * hbJ n κ)) ≤ 0 := by
    rcases hκ.eq_or_lt with h0 | hpos
    · rw [← h0]
      simp
    · unfold amosFn at hX
      have hp : 0 < κ ^ (n + 1) := pow_pos hpos (n + 1)
      have h3 : κ * (hbK n κ * hbK n κ) + (n : ℝ) * hbK n κ * hbJ n κ -
          κ * (hbJ n κ * hbJ n κ) ≤ 0 := by
        by_contra hc
        push Not at hc
        have h4 := mul_pos hp hc
        linarith
      nlinarith [mul_nonneg hpos.le (neg_nonneg.mpr h3)]
  have h1 : (κ * hbK n κ + a * hbJ n κ) ^ 2 ≤ (κ ^ 2 + a ^ 2) * hbJ n κ ^ 2 := by
    have e2 : (n : ℝ) = 2 * a := by
      rw [ha]
      ring
    rw [e2] at hP
    nlinarith [hP]
  have h2 := Real.sqrt_le_sqrt h1
  rw [Real.sqrt_sq (add_nonneg (mul_nonneg hκ hK) (mul_nonneg ha0 hJ.le)),
    Real.sqrt_mul (show (0 : ℝ) ≤ κ ^ 2 + a ^ 2 by positivity) (hbJ n κ ^ 2),
    Real.sqrt_sq hJ.le] at h2
  linarith

/-! ## Part 4. OL1: the logarithm of one quotient -/

/-- `log (hbJ k β) - log (hbK k β)`: for `k = 2 m` it is `log (I_m / I_{m+1})`. -/
def lnRatio (k : ℕ) (β : ℝ) : ℝ := Real.log (hbJ k β) - Real.log (hbK k β)

/-- **OL1 (`hasDerivAt_lnRatio`).** For `β > 0`, `lnRatio k` has the derivative
    `K_k / J_k - K_{k+2} / J_{k+2} - 1 / β`. -/
theorem hasDerivAt_lnRatio (k : ℕ) {β : ℝ} (hβ : 0 < β) :
    HasDerivAt (lnRatio k)
      (hbK k β / hbJ k β - hbK (k + 2) β / hbJ (k + 2) β - 1 / β) β := by
  have hJ := J_pos k β
  have hK := hbK_pos k hβ
  have hJ2 := J_pos (k + 2) β
  have h1 := (hasDerivAt_J k β).log hJ.ne'
  have h2 := (hasDerivAt_hbK k β).log hK.ne'
  have h := h1.sub h2
  refine h.congr_deriv ?_
  have ea := ibp_a k β
  have eb := ibp_b k β
  have key : (hbJ k β - hbJ (k + 2) β) / hbK k β =
      hbK (k + 2) β / hbJ (k + 2) β + 1 / β := by
    rw [div_add_div _ _ hJ2.ne' hβ.ne',
      div_eq_div_iff hK.ne' (mul_ne_zero hJ2.ne' hβ.ne')]
    linear_combination (-(hbJ k β - hbJ (k + 2) β)) * ea + hbK k β * eb
  rw [key]
  ring

/-! ## Part 5. OL2: the level of one link -/

/-- The level of the dimension `N + 1` of one link, `log (I_1 / I_{N+1})`, as the sum of the
    logarithms of the `N` quotients `I_m / I_{m+1}`, `m = 1 .. N`. -/
def linkEnergy (N : ℕ) (β : ℝ) : ℝ := ∑ i ∈ Finset.range N, lnRatio (2 * (i + 1)) β

/-- **OL2 (`hasDerivAt_linkEnergy`).** The derivative of the level:
    `K_2 / J_2 - K_{2N+2} / J_{2N+2} - N / β`. -/
theorem hasDerivAt_linkEnergy (N : ℕ) {β : ℝ} (hβ : 0 < β) :
    HasDerivAt (linkEnergy N)
      (hbK 2 β / hbJ 2 β - hbK (2 * N + 2) β / hbJ (2 * N + 2) β - (N : ℝ) / β) β := by
  induction N with
  | zero =>
    have hfun : linkEnergy 0 = fun _ : ℝ ↦ (0 : ℝ) := by
      funext b
      simp [linkEnergy]
    have e : hbK 2 β / hbJ 2 β - hbK (2 * 0 + 2) β / hbJ (2 * 0 + 2) β - ((0 : ℕ) : ℝ) / β =
        0 := by simp
    rw [hfun, e]
    exact hasDerivAt_const β 0
  | succ N ih =>
    have hfun : linkEnergy (N + 1) = fun b : ℝ ↦ linkEnergy N b + lnRatio (2 * (N + 1)) b := by
      funext b
      simp [linkEnergy, Finset.sum_range_succ]
    rw [hfun]
    refine (ih.add (hasDerivAt_lnRatio (2 * (N + 1)) hβ)).congr_deriv ?_
    rw [show 2 * (N + 1) = 2 * N + 2 by ring]
    push_cast
    ring

/-- The floor of one quotient's logarithm: `log ((1 + √(β² + 1)) / β)`, which is
    `arsinh (1 / β)`. -/
def linkStep (β : ℝ) : ℝ := Real.log ((1 + Real.sqrt (β ^ 2 + 1)) / β)

lemma linkStep_pos {β : ℝ} (hβ : 0 < β) : 0 < linkStep β := by
  unfold linkStep
  apply Real.log_pos
  rw [lt_div_iff₀ hβ]
  have h1 : β < Real.sqrt (β ^ 2 + 1) := by
    calc β = Real.sqrt (β ^ 2) := (Real.sqrt_sq hβ.le).symm
      _ < Real.sqrt (β ^ 2 + 1) := Real.sqrt_lt_sqrt (sq_nonneg β) (by linarith)
  linarith

lemma linkStep_eq_arsinh {β : ℝ} (hβ : 0 < β) : linkStep β = Real.arsinh (1 / β) := by
  unfold linkStep Real.arsinh
  congr 1
  have hβ2 : β ^ 2 ≠ 0 := pow_ne_zero 2 hβ.ne'
  have e : 1 + (1 / β) ^ 2 = (β ^ 2 + 1) / β ^ 2 := by
    field_simp
  rw [e, Real.sqrt_div (by positivity), Real.sqrt_sq hβ.le]
  ring

/-- One quotient: `linkStep β ≤ log (I_m / I_{m+1})` for `m ≥ 1` (from Amos' upper bound). -/
lemma lnRatio_ge (m : ℕ) (hm : 1 ≤ m) {β : ℝ} (hβ : 0 < β) :
    linkStep β ≤ lnRatio (2 * m) β := by
  have hJ := J_pos (2 * m) β
  have hK := hbK_pos (2 * m) hβ
  have hu := amos_upper (2 * m) hβ.le
  have e : ((2 * m : ℕ) : ℝ) / 2 = (m : ℝ) := by
    push_cast
    ring
  rw [e] at hu
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sqrt (β ^ 2 + (m : ℝ) ^ 2) := ⟨_, rfl⟩
  rw [← hs] at hu
  have hs0 : 0 ≤ s := by
    rw [hs]
    exact Real.sqrt_nonneg _
  have hs2 : s ^ 2 = β ^ 2 + (m : ℝ) ^ 2 := by
    rw [hs]
    exact Real.sq_sqrt (by positivity)
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h1 : (s + (m : ℝ)) / β ≤ hbJ (2 * m) β / hbK (2 * m) β := by
    rw [div_le_div_iff₀ hβ hK]
    have h2 := mul_le_mul_of_nonneg_left hu (add_nonneg hs0 hm0)
    have e3 : (s + (m : ℝ)) * ((s - (m : ℝ)) * hbJ (2 * m) β) = β ^ 2 * hbJ (2 * m) β := by
      have e4 : (s + (m : ℝ)) * (s - (m : ℝ)) = β ^ 2 := by
        have e5 : (s + (m : ℝ)) * (s - (m : ℝ)) = s ^ 2 - (m : ℝ) ^ 2 := by ring
        rw [e5, hs2]
        ring
      calc (s + (m : ℝ)) * ((s - (m : ℝ)) * hbJ (2 * m) β)
          = ((s + (m : ℝ)) * (s - (m : ℝ))) * hbJ (2 * m) β := by ring
        _ = β ^ 2 * hbJ (2 * m) β := by rw [e4]
    have h3 : β * ((s + (m : ℝ)) * hbK (2 * m) β) ≤ β * (hbJ (2 * m) β * β) := by
      calc β * ((s + (m : ℝ)) * hbK (2 * m) β)
          = (s + (m : ℝ)) * (β * hbK (2 * m) β) := by ring
        _ ≤ (s + (m : ℝ)) * ((s - (m : ℝ)) * hbJ (2 * m) β) := h2
        _ = β ^ 2 * hbJ (2 * m) β := e3
        _ = β * (hbJ (2 * m) β * β) := by ring
    exact le_of_mul_le_mul_left h3 hβ
  have h5 : Real.sqrt (β ^ 2 + 1) ≤ s := by
    rw [hs]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have h6 : (1 + Real.sqrt (β ^ 2 + 1)) / β ≤ (s + (m : ℝ)) / β :=
    div_le_div_of_nonneg_right (by linarith) hβ.le
  unfold lnRatio linkStep
  rw [← Real.log_div hJ.ne' hK.ne']
  exact Real.log_le_log (by positivity) (le_trans h6 h1)

/-- **OL2 (`linkEnergy_ge`).** `N linkStep β ≤ linkEnergy N β`. -/
theorem linkEnergy_ge (N : ℕ) {β : ℝ} (hβ : 0 < β) :
    (N : ℝ) * linkStep β ≤ linkEnergy N β := by
  unfold linkEnergy
  have h := Finset.card_nsmul_le_sum (Finset.range N) (fun i ↦ lnRatio (2 * (i + 1)) β)
    (linkStep β) (fun i _ ↦ lnRatio_ge (i + 1) (by omega) hβ)
  simpa [nsmul_eq_mul] using h

/-! ## Part 6. OL3: Theorem A, the rate of one link -/

/-- The constant of Theorem A: `1 / (β log ((1 + √(β² + 1)) / β))`. -/
def kappaA (β : ℝ) : ℝ := 1 / (β * linkStep β)

/-- `a ↦ √(β² + a²) - a` does not rise. -/
lemma sqrt_sub_antitone {β a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.sqrt (β ^ 2 + b ^ 2) - b ≤ Real.sqrt (β ^ 2 + a ^ 2) - a := by
  have hsa : a ≤ Real.sqrt (β ^ 2 + a ^ 2) := by
    calc a = Real.sqrt (a ^ 2) := (Real.sqrt_sq ha).symm
      _ ≤ Real.sqrt (β ^ 2 + a ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg β])
  have hs2 : Real.sqrt (β ^ 2 + a ^ 2) ^ 2 = β ^ 2 + a ^ 2 := Real.sq_sqrt (by positivity)
  have h : Real.sqrt (β ^ 2 + b ^ 2) ≤ Real.sqrt (β ^ 2 + a ^ 2) + (b - a) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by linarith [Real.sqrt_nonneg (β ^ 2 + a ^ 2)], ?_⟩
    nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hsa), hs2]
  linarith

/-- **OL3 (`oneLink_rate_le`).** For `N ≥ 1` and `β > 0`: minus the derivative of the level is at
    most `N / β`, and `N / β ≤ kappaA β * linkEnergy N β`. -/
theorem oneLink_rate_le (N : ℕ) (hN : 1 ≤ N) {β : ℝ} (hβ : 0 < β) :
    -(hbK 2 β / hbJ 2 β - hbK (2 * N + 2) β / hbJ (2 * N + 2) β - (N : ℝ) / β) ≤ (N : ℝ) / β ∧
      (N : ℝ) / β ≤ kappaA β * linkEnergy N β := by
  constructor
  · have hJa := J_pos 2 β
    have hJb := J_pos (2 * N + 2) β
    have hlow := amos_lower 2 hβ.le
    have e1 : (((2 : ℕ) : ℝ) + 2) / 2 = 2 := by norm_num
    rw [e1] at hlow
    have hup := amos_upper (2 * N + 2) hβ.le
    have e2 : ((2 * N + 2 : ℕ) : ℝ) / 2 = (N : ℝ) + 1 := by
      push_cast
      ring
    rw [e2] at hup
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hmono := sqrt_sub_antitone (β := β) (a := 2) (b := (N : ℝ) + 1) (by norm_num)
      (by linarith)
    have h1 : hbK (2 * N + 2) β / hbJ (2 * N + 2) β ≤
        (Real.sqrt (β ^ 2 + ((N : ℝ) + 1) ^ 2) - ((N : ℝ) + 1)) / β := by
      rw [div_le_div_iff₀ hJb hβ]
      linarith
    have h2 : (Real.sqrt (β ^ 2 + (2 : ℝ) ^ 2) - 2) / β ≤ hbK 2 β / hbJ 2 β := by
      rw [div_le_div_iff₀ hβ hJa]
      linarith
    have h3 : (Real.sqrt (β ^ 2 + ((N : ℝ) + 1) ^ 2) - ((N : ℝ) + 1)) / β ≤
        (Real.sqrt (β ^ 2 + (2 : ℝ) ^ 2) - 2) / β :=
      div_le_div_of_nonneg_right hmono hβ.le
    linarith
  · have hE := linkEnergy_ge N hβ
    have hstep := linkStep_pos hβ
    have hβ' := hβ.ne'
    have hs' := hstep.ne'
    unfold kappaA
    calc (N : ℝ) / β = 1 / (β * linkStep β) * ((N : ℝ) * linkStep β) := by
          field_simp
      _ ≤ 1 / (β * linkStep β) * linkEnergy N β :=
          mul_le_mul_of_nonneg_left hE (by positivity)

/-- **OL3 (`oneLink_rate`). THEOREM A.** For `N ≥ 1` and `β > 0`: the level of the dimension
    `N + 1` of one link falls at most at the relative rate `kappaA β`. -/
theorem oneLink_rate (N : ℕ) (hN : 1 ≤ N) {β : ℝ} (hβ : 0 < β) :
    -(deriv (linkEnergy N) β) ≤ kappaA β * linkEnergy N β := by
  rw [(hasDerivAt_linkEnergy N hβ).deriv]
  obtain ⟨h1, h2⟩ := oneLink_rate_le N hN hβ
  exact le_trans h1 h2

/-! ## Part 7. OL4: Turán at every order, and the pair floor of one link at every level -/

/-- **OL4 (`ratio_succ_le`). Turán's inequality at every order.** For `κ > 0`:
    `K_{k+2} / J_{k+2} ≤ K_k / J_k`.  Amos' upper bound at `k + 2` and his lower bound at `k`
    carry the same number `√(κ² + ((k+2)/2)²) - (k+2)/2`. -/
theorem ratio_succ_le (k : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    hbK (k + 2) κ / hbJ (k + 2) κ ≤ hbK k κ / hbJ k κ := by
  have hJ := J_pos k κ
  have hJ2 := J_pos (k + 2) κ
  have hlow := amos_lower k hκ.le
  have hup := amos_upper (k + 2) hκ.le
  have e : ((k + 2 : ℕ) : ℝ) / 2 = ((k : ℝ) + 2) / 2 := by
    push_cast
    ring
  rw [e] at hup
  have h1 : hbK (k + 2) κ / hbJ (k + 2) κ ≤
      (Real.sqrt (κ ^ 2 + (((k : ℝ) + 2) / 2) ^ 2) - ((k : ℝ) + 2) / 2) / κ := by
    rw [div_le_div_iff₀ hJ2 hκ]
    linarith
  have h2 : (Real.sqrt (κ ^ 2 + (((k : ℝ) + 2) / 2) ^ 2) - ((k : ℝ) + 2) / 2) / κ ≤
      hbK k κ / hbJ k κ := by
    rw [div_le_div_iff₀ hκ hJ]
    linarith
  exact le_trans h1 h2

/-- The logarithms of the quotients do not fall with the order. -/
theorem lnRatio_le_succ (k : ℕ) {κ : ℝ} (hκ : 0 < κ) : lnRatio k κ ≤ lnRatio (k + 2) κ := by
  have hJ := J_pos k κ
  have hJ2 := J_pos (k + 2) κ
  have hK := hbK_pos k hκ
  have hK2 := hbK_pos (k + 2) hκ
  have h := ratio_succ_le k hκ
  have h1 : hbJ k κ / hbK k κ ≤ hbJ (k + 2) κ / hbK (k + 2) κ := by
    rw [div_le_div_iff₀ hK hK2]
    rw [div_le_div_iff₀ hJ2 hJ] at h
    linarith
  unfold lnRatio
  rw [← Real.log_div hJ.ne' hK.ne', ← Real.log_div hJ2.ne' hK2.ne']
  exact Real.log_le_log (div_pos hJ hK) h1

/-- **OL4 (`linkEnergy_superadditive`). The pair floor of one link, at every level.** For
    `β > 0`: `linkEnergy M β + linkEnergy N β ≤ linkEnergy (M + N) β`.  With `M = N = 1` it reads:
    the level of the dimension three is at least twice the level of the dimension two. -/
theorem linkEnergy_superadditive (M N : ℕ) {β : ℝ} (hβ : 0 < β) :
    linkEnergy M β + linkEnergy N β ≤ linkEnergy (M + N) β := by
  have hstep : ∀ i : ℕ, lnRatio (2 * (i + 1)) β ≤ lnRatio (2 * (i + 1 + 1)) β := fun i ↦ by
    have h := lnRatio_le_succ (2 * (i + 1)) hβ
    have e : 2 * (i + 1) + 2 = 2 * (i + 1 + 1) := by ring
    rw [e] at h
    exact h
  have hmono : Monotone fun i : ℕ ↦ lnRatio (2 * (i + 1)) β := monotone_nat_of_le_succ hstep
  unfold linkEnergy
  rw [Finset.sum_range_add]
  have h2 : ∑ i ∈ Finset.range N, lnRatio (2 * (i + 1)) β ≤
      ∑ i ∈ Finset.range N, lnRatio (2 * (M + i + 1)) β :=
    Finset.sum_le_sum fun i _ ↦ hmono (Nat.le_add_left i M)
  linarith

end

end Aperanton.AmosBoundsAllOrdersAndOneLinkRate4D
