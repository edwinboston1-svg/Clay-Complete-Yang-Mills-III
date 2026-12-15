/-
  Aperanton.TheSchwingerFunctionsOfTheOutsideStatementGrowPolynomiallyAlongTimeTranslations4D
  The seminorm of the outside statement on a translated test; the polynomial bound, in the
  translation, of the Schwinger function of a reflected product with one slot translated along
  the time axis; the lemma that turns a polynomial bound into a bound by the value at zero.
-/
import Aperanton.TheReflectedPairingOfTheOutsideStatementIsASymmetricPositiveForm4D

set_option linter.style.header false
set_option autoImplicit false

/-!
# The Schwinger functions of the outside statement grow polynomially along time translations

## What it binds
`WilsonOS.partialDeriv`, `WilsonOS.seminorm`, the clause `growth` of
`WilsonOS.EuclideanAxioms`, `WilsonOS.reflectedProduct`, `WilsonOS.translate`; the carried tests
of root 1273.

## What it proves
* `TR1` (`partialDeriv_shiftBy`): every partial derivative of the outside statement commutes
  with the translation of a test by a fixed configuration.
* `TR2` (`seminorm_shiftBy_le`): the seminorm of order `k` of a test translated by `W` is at
  most `(2 (1 + |W|²)) ^ (k / 2)` times the seminorm of the test.
* `TR3` (`growth_shiftBy`): FROM the Euclidean axioms: one bound for the Schwinger function of
  every translated flat test, with the factor of `TR2`.
* `TR4` (`exists_poly_bound_rp`): FROM the Euclidean axioms, for tests `F`, `G` carried at
  positive times with at least one point between them: constants `A`, `d` with
  `‖S (reflectedProduct F (translate (t e₃) G))‖ ≤ A (1 + t) ^ d` at every `t ≥ 0`.
* `TR5` (`le_zero_value_of_dyadic_of_poly`): a function on the half line with `φ t ≥ 0`,
  `φ(t)² ≤ φ(0) φ(2t)` and `φ(t) ≤ A (1 + t) ^ d` satisfies `φ(t) ≤ φ(0)`.

## From which hypotheses
`WilsonOS.EuclideanAxioms S` in `TR3` and `TR4`; none in `TR1`, `TR2`, `TR5`.
-/

namespace Aperanton.OutsideGrowth

open Filter Topology Set
open scoped ContDiff ENNReal ComplexConjugate
open YangMills YangMills.Wilson
open Aperanton.OutsideFlat Aperanton.OutsidePairing

noncomputable section

variable {N : ℕ}

/-! ## Part 1. Translation by a configuration and the partial derivatives -/

/-- The translation of a test by a fixed configuration. -/
def shiftBy (W : WilsonOS.Config N) (u : WilsonOS.Test N) : WilsonOS.Test N := fun y => u (y - W)

theorem lineDeriv_shiftBy (W : WilsonOS.Config N) (u : WilsonOS.Test N) (v : WilsonOS.Config N) :
    (fun x => lineDeriv ℝ (shiftBy W u) x v) = shiftBy W (fun x => lineDeriv ℝ u x v) := by
  funext x
  unfold shiftBy lineDeriv
  have h : (fun t : ℝ => u (x + t • v - W)) = fun t : ℝ => u (x - W + t • v) := by
    funext t
    rw [add_sub_right_comm]
  exact congrArg (fun g : ℝ → ℂ => deriv g 0) h

theorem iterate_lineDeriv_shiftBy (W v : WilsonOS.Config N) (k : ℕ) (u : WilsonOS.Test N) :
    (fun (g : WilsonOS.Test N) x => lineDeriv ℝ g x v)^[k] (shiftBy W u) =
      shiftBy W ((fun (g : WilsonOS.Test N) x => lineDeriv ℝ g x v)^[k] u) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact lineDeriv_shiftBy W _ v

theorem foldr_shiftBy {β : Type} (W : WilsonOS.Config N) (l : List β)
    (op : β → WilsonOS.Test N → WilsonOS.Test N)
    (hop : ∀ b g, op b (shiftBy W g) = shiftBy W (op b g)) (g : WilsonOS.Test N) :
    l.foldr op (shiftBy W g) = shiftBy W (l.foldr op g) := by
  induction l with
  | nil => rfl
  | cons b l ih => rw [List.foldr_cons, List.foldr_cons, ih, hop]

/-- **`TR1`.** Every partial derivative commutes with the translation by a configuration. -/
theorem partialDeriv_shiftBy (W : WilsonOS.Config N) (α : WilsonOS.Index N)
    (A : WilsonOS.Test N) :
    WilsonOS.partialDeriv α (shiftBy W A) = shiftBy W (WilsonOS.partialDeriv α A) := by
  unfold WilsonOS.partialDeriv
  exact foldr_shiftBy W _ _
    (fun i h => foldr_shiftBy W _ _ (fun μ g => iterate_lineDeriv_shiftBy W _ _ g) h) A

/-! ## Part 2. The seminorm of a translated test -/

theorem weight_le (x W : WilsonOS.Config N) :
    1 + ∑ i, ∑ μ, x i μ ^ 2 ≤
      (2 * (1 + ∑ i, ∑ μ, W i μ ^ 2)) * (1 + ∑ i, ∑ μ, (x - W) i μ ^ 2) := by
  have h1 : ∑ i, ∑ μ, x i μ ^ 2 ≤
      2 * (∑ i, ∑ μ, W i μ ^ 2) + 2 * ∑ i, ∑ μ, (x - W) i μ ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun μ _ => ?_
    have h : (x - W) i μ = x i μ - W i μ := rfl
    rw [h]
    nlinarith [sq_nonneg (x i μ - 2 * W i μ)]
  have hW : 0 ≤ ∑ i, ∑ μ, W i μ ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun μ _ => sq_nonneg _
  have hy : 0 ≤ ∑ i, ∑ μ, (x - W) i μ ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun μ _ => sq_nonneg _
  nlinarith [mul_nonneg hW hy]

/-- Every term of the supremum is below the seminorm. -/
theorem le_seminorm (k : ℕ) (A : WilsonOS.Test N) (y : WilsonOS.Config N) (β : WilsonOS.Index N)
    (hβ : (∑ i, ∑ μ, β i μ) ≤ k) :
    ENNReal.ofReal ((1 + ∑ i, ∑ μ, y i μ ^ 2) ^ ((k : ℝ) / 2) * ‖WilsonOS.partialDeriv β A y‖) ≤
      WilsonOS.seminorm k A := by
  unfold WilsonOS.seminorm
  exact le_iSup_of_le y (le_iSup_of_le β (le_iSup_of_le hβ le_rfl))

/-- **`TR2`.** The seminorm of a translated test. -/
theorem seminorm_shiftBy_le (k : ℕ) (W : WilsonOS.Config N) (A : WilsonOS.Test N) :
    WilsonOS.seminorm k (shiftBy W A) ≤
      ENNReal.ofReal ((2 * (1 + ∑ i, ∑ μ, W i μ ^ 2)) ^ ((k : ℝ) / 2)) *
        WilsonOS.seminorm k A := by
  have hW : 0 ≤ ∑ i, ∑ μ, W i μ ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun μ _ => sq_nonneg _
  have hbase : 0 ≤ 2 * (1 + ∑ i, ∑ μ, W i μ ^ 2) := by positivity
  have hk : 0 ≤ (k : ℝ) / 2 := by positivity
  have hdef : WilsonOS.seminorm k (shiftBy W A) =
      ⨆ (x : WilsonOS.Config N) (α : WilsonOS.Index N) (_ : (∑ i, ∑ μ, α i μ) ≤ k),
        ENNReal.ofReal ((1 + ∑ i, ∑ μ, x i μ ^ 2) ^ ((k : ℝ) / 2) *
          ‖WilsonOS.partialDeriv α (shiftBy W A) x‖) := rfl
  rw [hdef]
  refine iSup_le fun x => iSup_le fun α => iSup_le fun hα => ?_
  rw [partialDeriv_shiftBy]
  have hy : 0 ≤ ∑ i, ∑ μ, (x - W) i μ ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun μ _ => sq_nonneg _
  have hy1 : 0 ≤ 1 + ∑ i, ∑ μ, (x - W) i μ ^ 2 := by linarith
  have hx : 0 ≤ ∑ i, ∑ μ, x i μ ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun μ _ => sq_nonneg _
  have hpow : (1 + ∑ i, ∑ μ, x i μ ^ 2) ^ ((k : ℝ) / 2) ≤
      (2 * (1 + ∑ i, ∑ μ, W i μ ^ 2)) ^ ((k : ℝ) / 2) *
        (1 + ∑ i, ∑ μ, (x - W) i μ ^ 2) ^ ((k : ℝ) / 2) := by
    rw [← Real.mul_rpow hbase hy1]
    exact Real.rpow_le_rpow (by linarith) (weight_le x W) hk
  calc ENNReal.ofReal ((1 + ∑ i, ∑ μ, x i μ ^ 2) ^ ((k : ℝ) / 2) *
          ‖shiftBy W (WilsonOS.partialDeriv α A) x‖)
      ≤ ENNReal.ofReal ((2 * (1 + ∑ i, ∑ μ, W i μ ^ 2)) ^ ((k : ℝ) / 2) *
          ((1 + ∑ i, ∑ μ, (x - W) i μ ^ 2) ^ ((k : ℝ) / 2) *
            ‖WilsonOS.partialDeriv α A (x - W)‖)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
    _ = ENNReal.ofReal ((2 * (1 + ∑ i, ∑ μ, W i μ ^ 2)) ^ ((k : ℝ) / 2)) *
          ENNReal.ofReal ((1 + ∑ i, ∑ μ, (x - W) i μ ^ 2) ^ ((k : ℝ) / 2) *
            ‖WilsonOS.partialDeriv α A (x - W)‖) :=
        ENNReal.ofReal_mul (Real.rpow_nonneg hbase _)
    _ ≤ _ := mul_le_mul' le_rfl (le_seminorm k A (x - W) α hα)

theorem seminorm_shiftBy_toReal_le (k : ℕ) (W : WilsonOS.Config N) (A : WilsonOS.Test N)
    (hA : WilsonOS.seminorm k A < ⊤) :
    (WilsonOS.seminorm k (shiftBy W A)).toReal ≤
      (2 * (1 + ∑ i, ∑ μ, W i μ ^ 2)) ^ ((k : ℝ) / 2) * (WilsonOS.seminorm k A).toReal := by
  have hW : 0 ≤ ∑ i, ∑ μ, W i μ ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun μ _ => sq_nonneg _
  have hbase : 0 ≤ 2 * (1 + ∑ i, ∑ μ, W i μ ^ 2) := by positivity
  have h := seminorm_shiftBy_le k W A
  have hfin : ENNReal.ofReal ((2 * (1 + ∑ i, ∑ μ, W i μ ^ 2)) ^ ((k : ℝ) / 2)) *
      WilsonOS.seminorm k A ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA.ne
  have h2 := ENNReal.toReal_mono hfin h
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hbase _)] at h2

/-! ## Part 3. The bound of the Schwinger functions on translated tests -/

variable {S : WilsonOS.Family}

/-- **`TR3`.** The clause `growth` on translated flat tests. -/
theorem growth_shiftBy (hS : WilsonOS.EuclideanAxioms S) :
    ∃ (k : ℕ) (c C s : ℝ), 0 < k ∧ 0 < c ∧ 0 < C ∧ 0 < s ∧
      ∀ (M : ℕ), M ≠ 0 → ∀ (A : WilsonOS.Test M) (W : WilsonOS.Config M), WilsonOS.Flat A →
        WilsonOS.Flat (shiftBy W A) →
        ‖S M (shiftBy W A)‖ ≤ c * C ^ M * (M.factorial : ℝ) ^ s *
          ((2 * (1 + ∑ i, ∑ μ, W i μ ^ 2)) ^ (((k * M : ℕ) : ℝ) / 2) *
            (WilsonOS.seminorm (k * M) A).toReal) := by
  obtain ⟨k, c, C, s, hk, hc, hC, hs, h⟩ := hS.growth
  refine ⟨k, c, C, s, hk, hc, hC, hs, fun M hM A W hA hAW => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := Nat.exists_eq_succ_of_ne_zero hM
  have h1 := h m (shiftBy W A) hAW
  have hfin : WilsonOS.seminorm (k * (m + 1)) A < ⊤ :=
    hA.2.1 _ (Nat.mul_pos hk (Nat.succ_pos m))
  have h2 := seminorm_shiftBy_toReal_le (k * (m + 1)) W A hfin
  refine h1.trans ?_
  have hpos : 0 ≤ c * C ^ (m + 1) * ((m + 1).factorial : ℝ) ^ s := by positivity
  exact mul_le_mul_of_nonneg_left h2 hpos

variable {p q : ℕ}

/-- The configuration that moves the right block by `t` along the time axis. -/
def rightShift (p q : ℕ) (t : ℝ) : WilsonOS.Config (p + q) :=
  Fin.append (fun _ => 0) (fun _ => Pi.single 3 t)

theorem rp_translate_right (F : WilsonOS.Test p) (G : WilsonOS.Test q) (t : ℝ) :
    WilsonOS.reflectedProduct F (WilsonOS.translate (Pi.single 3 t) G) =
      shiftBy (rightShift p q t) (WilsonOS.reflectedProduct F G) := by
  funext z
  simp only [WilsonOS.reflectedProduct, WilsonOS.reflectConj, WilsonOS.translate, shiftBy,
    rightShift, Pi.sub_apply, Fin.append_left, Fin.append_right, sub_zero]

theorem rightShift_weight_le (p q : ℕ) (t : ℝ) :
    ∑ i, ∑ μ, rightShift p q t i μ ^ 2 ≤ ((p + q : ℕ) : ℝ) * t ^ 2 := by
  have hrow : ∀ i : Fin (p + q), ∑ μ, rightShift p q t i μ ^ 2 ≤ t ^ 2 := by
    intro i
    induction i using Fin.addCases with
    | left i =>
      simp only [rightShift, Fin.append_left, Pi.zero_apply]
      refine le_trans (le_of_eq ?_) (sq_nonneg t)
      simp
    | right j =>
      simp only [rightShift, Fin.append_right]
      rw [Finset.sum_eq_single (3 : Fin 4)]
      · simp
      · intro μ _ hμ
        simp [Pi.single_eq_of_ne hμ]
      · intro h
        exact absurd (Finset.mem_univ _) h
  calc ∑ i, ∑ μ, rightShift p q t i μ ^ 2 ≤ ∑ _i : Fin (p + q), t ^ 2 :=
        Finset.sum_le_sum fun i _ => hrow i
    _ = ((p + q : ℕ) : ℝ) * t ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **`TR4`.** The Schwinger function of a reflected product with one slot translated along the
time axis is bounded by a polynomial in the translation. -/
theorem exists_poly_bound_rp (hS : WilsonOS.EuclideanAxioms S) {F : WilsonOS.Test p}
    {G : WilsonOS.Test q} (hF : CarriedPos F) (hG : CarriedPos G) (hpq : p + q ≠ 0) :
    ∃ (A : ℝ) (d : ℕ), ∀ t : ℝ, 0 ≤ t →
      ‖S (p + q) (WilsonOS.reflectedProduct F (WilsonOS.translate (Pi.single 3 t) G))‖ ≤
        A * (1 + t) ^ d := by
  obtain ⟨k, c, C, s, hk, hc, hC, hs, h⟩ := growth_shiftBy hS
  have hFG : WilsonOS.Flat (WilsonOS.reflectedProduct F G) :=
    flat_of_carriedInj (carried_reflectedProduct hF hG)
  refine ⟨c * C ^ (p + q) * ((p + q).factorial : ℝ) ^ s *
      ((2 * ((p + q : ℕ) + 1 : ℝ)) ^ (k * (p + q)) *
        (WilsonOS.seminorm (k * (p + q)) (WilsonOS.reflectedProduct F G)).toReal),
    2 * (k * (p + q)), fun t ht => ?_⟩
  have hFGt : WilsonOS.Flat (shiftBy (rightShift p q t) (WilsonOS.reflectedProduct F G)) := by
    rw [← rp_translate_right]
    exact flat_of_carriedInj (carried_reflectedProduct hF (carried_translate hG ht))
  have h1 := h (p + q) hpq _ (rightShift p q t) hFG hFGt
  rw [rp_translate_right]
  refine h1.trans ?_
  have hW0 : 0 ≤ ∑ i, ∑ μ, rightShift p q t i μ ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun μ _ => sq_nonneg _
  have hW := rightShift_weight_le p q t
  have hNn : (0 : ℝ) ≤ ((p + q : ℕ) : ℝ) := Nat.cast_nonneg _
  have hb1 : 1 ≤ 2 * (1 + ∑ i, ∑ μ, rightShift p q t i μ ^ 2) := by linarith
  have hb2 : 2 * (1 + ∑ i, ∑ μ, rightShift p q t i μ ^ 2) ≤
      2 * ((p + q : ℕ) + 1 : ℝ) * (1 + t) ^ 2 := by
    nlinarith [mul_nonneg hNn ht, sq_nonneg t, mul_nonneg hNn (sq_nonneg t)]
  have hfac : (2 * (1 + ∑ i, ∑ μ, rightShift p q t i μ ^ 2)) ^ (((k * (p + q) : ℕ) : ℝ) / 2) ≤
      (2 * ((p + q : ℕ) + 1 : ℝ)) ^ (k * (p + q)) * (1 + t) ^ (2 * (k * (p + q))) := by
    have hK : (((k * (p + q) : ℕ) : ℝ) / 2) ≤ ((k * (p + q) : ℕ) : ℝ) := by
      have : (0 : ℝ) ≤ ((k * (p + q) : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    calc (2 * (1 + ∑ i, ∑ μ, rightShift p q t i μ ^ 2)) ^ (((k * (p + q) : ℕ) : ℝ) / 2)
        ≤ (2 * (1 + ∑ i, ∑ μ, rightShift p q t i μ ^ 2)) ^ (((k * (p + q) : ℕ) : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hb1 hK
      _ = (2 * (1 + ∑ i, ∑ μ, rightShift p q t i μ ^ 2)) ^ (k * (p + q)) :=
          Real.rpow_natCast _ _
      _ ≤ (2 * ((p + q : ℕ) + 1 : ℝ) * (1 + t) ^ 2) ^ (k * (p + q)) :=
          pow_le_pow_left₀ (by linarith) hb2 _
      _ = (2 * ((p + q : ℕ) + 1 : ℝ)) ^ (k * (p + q)) * (1 + t) ^ (2 * (k * (p + q))) := by
          rw [mul_pow, ← pow_mul]
  have hsem : 0 ≤ (WilsonOS.seminorm (k * (p + q)) (WilsonOS.reflectedProduct F G)).toReal :=
    ENNReal.toReal_nonneg
  have hpos : 0 ≤ c * C ^ (p + q) * ((p + q).factorial : ℝ) ^ s := by positivity
  calc c * C ^ (p + q) * ((p + q).factorial : ℝ) ^ s *
        ((2 * (1 + ∑ i, ∑ μ, rightShift p q t i μ ^ 2)) ^ (((k * (p + q) : ℕ) : ℝ) / 2) *
          (WilsonOS.seminorm (k * (p + q)) (WilsonOS.reflectedProduct F G)).toReal)
      ≤ c * C ^ (p + q) * ((p + q).factorial : ℝ) ^ s *
        (((2 * ((p + q : ℕ) + 1 : ℝ)) ^ (k * (p + q)) * (1 + t) ^ (2 * (k * (p + q)))) *
          (WilsonOS.seminorm (k * (p + q)) (WilsonOS.reflectedProduct F G)).toReal) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hfac hsem) hpos
    _ = _ := by ring

/-! ## Part 4. From a polynomial bound to the value at zero -/

/-- A number whose powers `q ^ (2 ^ r)` are bounded by a polynomial in `2 ^ r` is at most `1`. -/
theorem le_one_of_pow_two_pow_le_poly {q C : ℝ} {d : ℕ}
    (h : ∀ r : ℕ, q ^ (2 ^ r) ≤ C * ((2 : ℝ) ^ r) ^ d) : q ≤ 1 := by
  by_contra hlt
  rw [not_le] at hlt
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt d hlt
  have hpos : (0 : ℝ) < 1 / (|C| + 1) := by positivity
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hpos))
  have hM' := hM (2 ^ M) M.lt_two_pow_self.le
  have hqpos : 0 < q ^ (2 ^ M) := pow_pos (lt_trans one_pos hlt) _
  have hcast : ((2 ^ M : ℕ) : ℝ) = (2 : ℝ) ^ M := by push_cast; rfl
  rw [hcast, div_lt_iff₀ hqpos, one_div, inv_mul_eq_div, lt_div_iff₀ (by positivity)] at hM'
  have hx : 0 < ((2 : ℝ) ^ M) ^ d := by positivity
  have h4 := h M
  have h5 : C * ((2 : ℝ) ^ M) ^ d ≤ |C| * ((2 : ℝ) ^ M) ^ d :=
    mul_le_mul_of_nonneg_right (le_abs_self C) hx.le
  nlinarith

/-- **`TR5`.** A function on the half line that is not negative, satisfies
`φ t ^ 2 ≤ φ 0 * φ (2 t)` and grows at most polynomially is bounded by its value at zero. -/
theorem le_zero_value_of_dyadic_of_poly {φ : ℝ → ℝ} {A : ℝ} {d : ℕ}
    (hnn : ∀ t, 0 ≤ t → 0 ≤ φ t)
    (hcs : ∀ t, 0 ≤ t → φ t ^ 2 ≤ φ 0 * φ (2 * t))
    (hgrow : ∀ t, 0 ≤ t → φ t ≤ A * (1 + t) ^ d) :
    ∀ t, 0 ≤ t → φ t ≤ φ 0 := by
  intro t ht
  have h0 := hnn 0 le_rfl
  rcases eq_or_lt_of_le h0 with hz | hpos
  · have h1 := hcs t ht
    rw [← hz, zero_mul] at h1
    have h2 : φ t = 0 := by nlinarith [hnn t ht]
    rw [h2]
    exact h0
  · have hA : 0 < A := by
      have h1 := hgrow 0 le_rfl
      rw [add_zero, one_pow, mul_one] at h1
      linarith
    have hiter : ∀ r : ℕ, φ t ^ (2 ^ r) ≤ φ 0 ^ (2 ^ r - 1) * φ ((2 : ℝ) ^ r * t) := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        have htr : 0 ≤ (2 : ℝ) ^ r * t := by positivity
        have hstep := hcs _ htr
        have hmul : 2 * ((2 : ℝ) ^ r * t) = (2 : ℝ) ^ (r + 1) * t := by
          rw [pow_succ]
          ring
        rw [hmul] at hstep
        have hl : 0 ≤ φ t ^ (2 ^ r) := pow_nonneg (hnn t ht) _
        have hsq : (φ t ^ (2 ^ r)) ^ 2 ≤ (φ 0 ^ (2 ^ r - 1) * φ ((2 : ℝ) ^ r * t)) ^ 2 :=
          pow_le_pow_left₀ hl ih 2
        have hexp : 2 ^ (r + 1) - 1 = (2 ^ r - 1) + (2 ^ r - 1) + 1 := by
          have h1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
          rw [pow_succ]
          omega
        calc φ t ^ (2 ^ (r + 1)) = (φ t ^ (2 ^ r)) ^ 2 := by rw [← pow_mul, pow_succ]
          _ ≤ (φ 0 ^ (2 ^ r - 1) * φ ((2 : ℝ) ^ r * t)) ^ 2 := hsq
          _ = (φ 0 ^ (2 ^ r - 1)) ^ 2 * φ ((2 : ℝ) ^ r * t) ^ 2 := mul_pow _ _ _
          _ ≤ (φ 0 ^ (2 ^ r - 1)) ^ 2 * (φ 0 * φ ((2 : ℝ) ^ (r + 1) * t)) :=
              mul_le_mul_of_nonneg_left hstep (sq_nonneg _)
          _ = φ 0 ^ (2 ^ (r + 1) - 1) * φ ((2 : ℝ) ^ (r + 1) * t) := by
              rw [hexp, pow_succ, pow_add]
              ring
    have hq : φ t / φ 0 ≤ 1 := by
      refine le_one_of_pow_two_pow_le_poly (d := d) (C := A * (1 + t) ^ d / φ 0) fun r => ?_
      have h1 := hiter r
      have htr : 0 ≤ (2 : ℝ) ^ r * t := by positivity
      have h2 := hgrow _ htr
      have h3 : (1 + (2 : ℝ) ^ r * t) ^ d ≤ ((2 : ℝ) ^ r) ^ d * (1 + t) ^ d := by
        rw [← mul_pow]
        refine pow_le_pow_left₀ (by positivity) ?_ d
        have h2r : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num)
        nlinarith
      have h4 : φ 0 ^ (2 ^ r) = φ 0 ^ (2 ^ r - 1) * φ 0 := by
        rw [← pow_succ, Nat.sub_add_cancel Nat.one_le_two_pow]
      rw [div_pow, div_le_iff₀ (pow_pos hpos _)]
      calc φ t ^ (2 ^ r) ≤ φ 0 ^ (2 ^ r - 1) * φ ((2 : ℝ) ^ r * t) := h1
        _ ≤ φ 0 ^ (2 ^ r - 1) * (A * (((2 : ℝ) ^ r) ^ d * (1 + t) ^ d)) :=
            mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 hA.le))
              (pow_nonneg hpos.le _)
        _ = A * (1 + t) ^ d / φ 0 * ((2 : ℝ) ^ r) ^ d * φ 0 ^ (2 ^ r) := by
            rw [h4]
            field_simp
    exact (div_le_one hpos).mp hq

end

end Aperanton.OutsideGrowth
