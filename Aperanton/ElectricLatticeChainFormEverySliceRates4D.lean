/-
  Aperanton/ElectricLatticeChainFormEverySliceRates4D.lean -- THE CHAIN FORM OF ONE LINK, AND THE
  ELECTRIC LATTICE: EVERY FINITE FAMILY OF LINKS AT EVERY COUPLING, WITH CONSTANTS THAT DO NOT SEE
  THE FAMILY, IN THE EIGENVALUE FORM (EL0 TO EL3).

  The page: the pair-tensor page (s4/pinbox/PAIR_TENSOR_2026-12-05.md of the nullcone folder),
  section 33 (staked before the first compile of this module, commit 36068166da); they are
  Theorems A' and B of that page's section 20, which were desk proofs.

  (UNB) IS NOT PROVED.  (A) IS NOT PROVED.  This module is about the electric step alone: the
  spatial plaquettes of a slice are switched off.  It binds neither `ymExpect4D` nor
  `swapDefect4D`.

  The letters are the library's (`AmosBoundsAllOrdersAndOneLinkRate4D`): `linkEnergy N β` is the
  level of the dimension `N + 1` of one link, `linkStep β = log ((1 + √(β² + 1)) / β)`,
  `kappaA β = 1 / (β linkStep β)`.

    EL0 `linkLevel`, `linkRate`, `stepQ`, `kappaB`: the number `exp (-linkEnergy N β)`
        (classically `I_{N+1} / I_1`), minus the derivative of the level, the number
        `q = β / (1 + √(β² + 1))`, and the constant `1 / (1 + √(β² + 1) - β)`.
        `hasDerivAt_linkLevel`: the derivative of `linkLevel N` is `linkLevel N β * linkRate N β`.
    EL1 `oneLink_chain` (THEOREM A').  For every `N` and `β > 0`:
        `linkLevel N β * linkRate N β ≤ kappaB β * (1 - linkLevel N β)`.
    EL2 `slice_rate` (THEOREM B (i), the eigenvalue form).  For a finite family of links with the
        dimensions `n l + 1`: the sum of the rates is at most `kappaA β` times the sum of the
        levels, and `hasDerivAt_sliceEnergy` says that this sum of rates is minus the derivative
        of the sum of the levels.
    EL3 `slice_chain` (THEOREM B (ii), the eigenvalue form).  The product `sliceLevel n β` of the
        links' numbers has the derivative `sliceLevel n β * ∑ l, linkRate (n l) β`
        (`hasDerivAt_sliceLevel`), and that derivative is at most
        `kappaB β * (1 - sliceLevel n β)`: the constant is one link's.

  WHAT THIS IS NOT.  It is the eigenvalue form: the operator form of Theorem B (the electric
  transfer operator of a slice as a function of the commuting Casimir operators of its links) is
  not in this module, and neither is the slope of the defect of the electric lattice.  The
  identification of `linkLevel N β` with `I_{N+1}(β) / I_1(β)` is classical and quoted, as in
  the module this one stands on.  No plaquette of a slice, no rate of a level of Wilson's slice
  operator is here.
  Technique: classical (Amos' bounds through the library's Theorem A; a geometric sum; the
  product step for two commuting factors; W = 0).  No proof holes, no added postulates, no
  kernel-bypass evaluators.
-/
import Aperanton.AmosBoundsAllOrdersAndOneLinkRate4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option autoImplicit false

namespace Aperanton.ElectricLatticeChainFormEverySliceRates4D

noncomputable section

open Real Finset
open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.AmosBoundsAllOrdersAndOneLinkRate4D

/-! ## Part 1. EL0: the letters -/

/-- The number of the level of the dimension `N + 1` of one link: `exp (-linkEnergy N β)`
    (classically `I_{N+1} / I_1`). -/
def linkLevel (N : ℕ) (β : ℝ) : ℝ := Real.exp (-(linkEnergy N β))

/-- Minus the derivative of the level of the dimension `N + 1` of one link. -/
def linkRate (N : ℕ) (β : ℝ) : ℝ :=
  -(hbK 2 β / hbJ 2 β - hbK (2 * N + 2) β / hbJ (2 * N + 2) β - (N : ℝ) / β)

/-- The number `q = β / (1 + √(β² + 1))`, which is `exp (-linkStep β)`. -/
def stepQ (β : ℝ) : ℝ := β / (1 + Real.sqrt (β ^ 2 + 1))

/-- The constant of Theorem A': `1 / (1 + √(β² + 1) - β)`. -/
def kappaB (β : ℝ) : ℝ := 1 / (1 + Real.sqrt (β ^ 2 + 1) - β)

lemma linkEnergy_zero (β : ℝ) : linkEnergy 0 β = 0 := by
  simp [linkEnergy]

lemma linkEnergy_nonneg (N : ℕ) {β : ℝ} (hβ : 0 < β) : 0 ≤ linkEnergy N β :=
  le_trans (mul_nonneg (Nat.cast_nonneg N) (linkStep_pos hβ).le) (linkEnergy_ge N hβ)

lemma linkLevel_pos (N : ℕ) (β : ℝ) : 0 < linkLevel N β := Real.exp_pos _

lemma linkLevel_le_one (N : ℕ) {β : ℝ} (hβ : 0 < β) : linkLevel N β ≤ 1 := by
  unfold linkLevel
  calc Real.exp (-(linkEnergy N β)) ≤ Real.exp 0 :=
        Real.exp_le_exp.mpr (by linarith [linkEnergy_nonneg N hβ])
    _ = 1 := Real.exp_zero

lemma sqrt_gt {β : ℝ} (hβ : 0 < β) : β < Real.sqrt (β ^ 2 + 1) := by
  have h : Real.sqrt (β ^ 2) < Real.sqrt (β ^ 2 + 1) :=
    Real.sqrt_lt_sqrt (sq_nonneg β) (by linarith)
  rwa [Real.sqrt_sq hβ.le] at h

lemma stepQ_pos {β : ℝ} (hβ : 0 < β) : 0 < stepQ β := by
  unfold stepQ
  have hs : 0 ≤ Real.sqrt (β ^ 2 + 1) := Real.sqrt_nonneg _
  positivity

lemma stepQ_lt_one {β : ℝ} (hβ : 0 < β) : stepQ β < 1 := by
  unfold stepQ
  have hs := sqrt_gt hβ
  rw [div_lt_one (by linarith)]
  linarith

lemma kappaB_pos {β : ℝ} (hβ : 0 < β) : 0 < kappaB β := by
  unfold kappaB
  have hs := sqrt_gt hβ
  have h : 0 < 1 + Real.sqrt (β ^ 2 + 1) - β := by linarith
  positivity

/-- `kappaB β * (β (1 - q)) = q`. -/
lemma kappaB_mul {β : ℝ} (hβ : 0 < β) : kappaB β * (β * (1 - stepQ β)) = stepQ β := by
  unfold kappaB stepQ
  have hs := sqrt_gt hβ
  have h1 : (1 + Real.sqrt (β ^ 2 + 1) - β) ≠ 0 := by
    have : 0 < 1 + Real.sqrt (β ^ 2 + 1) - β := by linarith
    exact this.ne'
  have h2 : (1 + Real.sqrt (β ^ 2 + 1)) ≠ 0 := by
    have : 0 < 1 + Real.sqrt (β ^ 2 + 1) := by linarith
    exact this.ne'
  rw [one_sub_div h2]
  field_simp

lemma exp_neg_linkStep {β : ℝ} (hβ : 0 < β) : Real.exp (-(linkStep β)) = stepQ β := by
  unfold linkStep stepQ
  have hs : 0 ≤ Real.sqrt (β ^ 2 + 1) := Real.sqrt_nonneg _
  have hpos : 0 < (1 + Real.sqrt (β ^ 2 + 1)) / β := by positivity
  rw [Real.exp_neg, Real.exp_log hpos, inv_div]

lemma linkLevel_le_pow (N : ℕ) {β : ℝ} (hβ : 0 < β) : linkLevel N β ≤ stepQ β ^ N := by
  unfold linkLevel
  rw [← exp_neg_linkStep hβ, ← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have h := linkEnergy_ge N hβ
  have e : (N : ℝ) * -(linkStep β) = -((N : ℝ) * linkStep β) := by ring
  rw [e]
  linarith

/-- The derivative of the number of a level of one link. -/
theorem hasDerivAt_linkLevel (N : ℕ) {β : ℝ} (hβ : 0 < β) :
    HasDerivAt (linkLevel N) (linkLevel N β * linkRate N β) β := by
  have h := ((hasDerivAt_linkEnergy N hβ).neg).exp
  unfold linkLevel linkRate
  exact h

/-! ## Part 2. EL1: Theorem A', the chain form of one link -/

/-- The count that stands in the place of Bernoulli's inequality:
    `N q^N (1 - q) ≤ q (1 - q^N)` for `0 ≤ q ≤ 1`. -/
lemma nat_mul_pow_mul_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (N : ℕ) :
    (N : ℝ) * q ^ N * (1 - q) ≤ q * (1 - q ^ N) := by
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h
    simp
  · obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    have hgeom : (∑ i ∈ Finset.range (M + 1), q ^ i) * (1 - q) = 1 - q ^ (M + 1) :=
      geom_sum_mul_neg q (M + 1)
    have hsum : ((M + 1 : ℕ) : ℝ) * q ^ M ≤ ∑ i ∈ Finset.range (M + 1), q ^ i := by
      have h := Finset.card_nsmul_le_sum (Finset.range (M + 1)) (fun i ↦ q ^ i) (q ^ M)
        (fun i hi ↦ pow_le_pow_of_le_one hq0 hq1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
      simpa [nsmul_eq_mul] using h
    have h1q : 0 ≤ 1 - q := by linarith
    calc ((M + 1 : ℕ) : ℝ) * q ^ (M + 1) * (1 - q)
        = q * (((M + 1 : ℕ) : ℝ) * q ^ M * (1 - q)) := by ring
      _ ≤ q * ((∑ i ∈ Finset.range (M + 1), q ^ i) * (1 - q)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsum h1q) hq0
      _ = q * (1 - q ^ (M + 1)) := by rw [hgeom]

/-- The step of Theorem A' on numbers: a rate with `β μ ≤ N` and a number `0 ≤ ϑ ≤ q^N` have
    `ϑ μ ≤ kappaB β (1 - ϑ)`. -/
lemma chain_core {β μ ϑ : ℝ} (hβ : 0 < β) (N : ℕ) (hμ : β * μ ≤ (N : ℝ)) (hϑ0 : 0 ≤ ϑ)
    (hϑ : ϑ ≤ stepQ β ^ N) : ϑ * μ ≤ kappaB β * (1 - ϑ) := by
  have hq0 := stepQ_pos hβ
  have hq1 := stepQ_lt_one hβ
  have h1q : 0 < 1 - stepQ β := by linarith
  have hpos : 0 < β * (1 - stepQ β) := mul_pos hβ h1q
  have hkey := nat_mul_pow_mul_le hq0.le hq1.le N
  have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have e1 : ϑ * (β * μ) * (1 - stepQ β) ≤ ϑ * (N : ℝ) * (1 - stepQ β) := by
    have h0 : 0 ≤ ϑ * (1 - stepQ β) := mul_nonneg hϑ0 h1q.le
    nlinarith [mul_nonneg h0 (sub_nonneg.mpr hμ)]
  have e2 : ϑ * (N : ℝ) * (1 - stepQ β) ≤ stepQ β * (1 - ϑ) := by
    have hc : 0 ≤ stepQ β + (N : ℝ) * (1 - stepQ β) :=
      add_nonneg hq0.le (mul_nonneg hN h1q.le)
    nlinarith [mul_nonneg hc (sub_nonneg.mpr hϑ), hkey]
  have hexp : kappaB β * (1 - ϑ) * (β * (1 - stepQ β)) = stepQ β * (1 - ϑ) := by
    calc kappaB β * (1 - ϑ) * (β * (1 - stepQ β))
        = kappaB β * (β * (1 - stepQ β)) * (1 - ϑ) := by ring
      _ = stepQ β * (1 - ϑ) := by rw [kappaB_mul hβ]
  by_contra hcon
  rw [not_le] at hcon
  have hp := mul_pos (sub_pos.mpr hcon) hpos
  have hring : (ϑ * μ - kappaB β * (1 - ϑ)) * (β * (1 - stepQ β)) =
      ϑ * (β * μ) * (1 - stepQ β) - kappaB β * (1 - ϑ) * (β * (1 - stepQ β)) := by ring
  rw [hring, hexp] at hp
  linarith

/-- `β linkRate N β ≤ N` for every `N` (for `N = 0` the rate is zero). -/
lemma mul_linkRate_le (N : ℕ) {β : ℝ} (hβ : 0 < β) : β * linkRate N β ≤ (N : ℝ) := by
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h
    unfold linkRate
    simp
  · have h1 := (oneLink_rate_le N h hβ).1
    have h2 := mul_le_mul_of_nonneg_left h1 hβ.le
    have e : β * ((N : ℝ) / β) = (N : ℝ) := by field_simp
    rw [e] at h2
    unfold linkRate
    exact h2

/-- **EL1 (`oneLink_chain`). THEOREM A'.** For every `N` and `β > 0` the derivative of the number
    of the level of the dimension `N + 1` of one link is at most `kappaB β` times one minus that
    number. -/
theorem oneLink_chain (N : ℕ) {β : ℝ} (hβ : 0 < β) :
    linkLevel N β * linkRate N β ≤ kappaB β * (1 - linkLevel N β) :=
  chain_core hβ N (mul_linkRate_le N hβ) (linkLevel_pos N β).le (linkLevel_le_pow N hβ)

/-- Theorem A' with the derivative written as a derivative. -/
theorem deriv_linkLevel_le (N : ℕ) {β : ℝ} (hβ : 0 < β) :
    deriv (linkLevel N) β ≤ kappaB β * (1 - linkLevel N β) := by
  rw [(hasDerivAt_linkLevel N hβ).deriv]
  exact oneLink_chain N hβ

/-! ## Part 3. EL2: Theorem B (i), the sum of the levels of a family of links -/

/-- The rate of one link against its level, at every `N` (for `N = 0` both are zero). -/
lemma linkRate_le (N : ℕ) {β : ℝ} (hβ : 0 < β) : linkRate N β ≤ kappaA β * linkEnergy N β := by
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h
    rw [linkEnergy_zero]
    unfold linkRate
    simp
  · obtain ⟨h1, h2⟩ := oneLink_rate_le N h hβ
    unfold linkRate
    exact le_trans h1 h2

/-- The level of a finite family of links with the dimensions `n l + 1`. -/
def sliceEnergy {ι : Type*} [Fintype ι] (n : ι → ℕ) (β : ℝ) : ℝ := ∑ l, linkEnergy (n l) β

/-- The derivative of the level of a family of links is minus the sum of the links' rates. -/
theorem hasDerivAt_sliceEnergy {ι : Type*} [Fintype ι] (n : ι → ℕ) {β : ℝ} (hβ : 0 < β) :
    HasDerivAt (sliceEnergy n) (-(∑ l, linkRate (n l) β)) β := by
  have h : HasDerivAt (fun b : ℝ ↦ ∑ l, linkEnergy (n l) b)
      (∑ l, (hbK 2 β / hbJ 2 β - hbK (2 * n l + 2) β / hbJ (2 * n l + 2) β - (n l : ℝ) / β)) β :=
    HasDerivAt.fun_sum fun l _ ↦ hasDerivAt_linkEnergy (n l) hβ
  have e : -(∑ l, linkRate (n l) β) =
      ∑ l, (hbK 2 β / hbJ 2 β - hbK (2 * n l + 2) β / hbJ (2 * n l + 2) β - (n l : ℝ) / β) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    unfold linkRate
    ring
  rw [e]
  exact h

/-- **EL2 (`slice_rate`). THEOREM B (i), the eigenvalue form.** For every finite family of links
    and every `β > 0` the sum of the links' rates is at most `kappaA β` times the family's level:
    the constant does not see the family. -/
theorem slice_rate {ι : Type*} [Fintype ι] (n : ι → ℕ) {β : ℝ} (hβ : 0 < β) :
    ∑ l, linkRate (n l) β ≤ kappaA β * sliceEnergy n β := by
  unfold sliceEnergy
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun l _ ↦ linkRate_le (n l) hβ

/-- Theorem B (i) with the derivative written as a derivative. -/
theorem neg_deriv_sliceEnergy_le {ι : Type*} [Fintype ι] (n : ι → ℕ) {β : ℝ} (hβ : 0 < β) :
    -(deriv (sliceEnergy n) β) ≤ kappaA β * sliceEnergy n β := by
  rw [(hasDerivAt_sliceEnergy n hβ).deriv, neg_neg]
  exact slice_rate n hβ

/-! ## Part 4. EL3: Theorem B (ii), the product of the numbers of a family of links -/

/-- The product step: two factors with the chain form and values in `[0, 1]` give the chain form
    of the product, with the same constant. -/
lemma chain_combine {κ μ₁ ϑ₁ M P : ℝ} (hκ : 0 ≤ κ) (h1 : ϑ₁ * μ₁ ≤ κ * (1 - ϑ₁))
    (h2 : P * M ≤ κ * (1 - P)) (hϑ0 : 0 ≤ ϑ₁) (hϑ1 : ϑ₁ ≤ 1) (hP0 : 0 ≤ P) (hP1 : P ≤ 1) :
    ϑ₁ * P * (μ₁ + M) ≤ κ * (1 - ϑ₁ * P) := by
  have e1 : ϑ₁ * μ₁ * P ≤ κ * (1 - ϑ₁) * P := mul_le_mul_of_nonneg_right h1 hP0
  have e2 : P * M * ϑ₁ ≤ κ * (1 - P) * ϑ₁ := mul_le_mul_of_nonneg_right h2 hϑ0
  have e3 : 0 ≤ κ * ((1 - P) * (1 - ϑ₁)) :=
    mul_nonneg hκ (mul_nonneg (by linarith) (by linarith))
  nlinarith [e1, e2, e3]

/-- The chain form of the product over a finite set of links. -/
lemma prod_chain {ι : Type*} (s : Finset ι) (n : ι → ℕ) {β : ℝ} (hβ : 0 < β) :
    (∏ l ∈ s, linkLevel (n l) β) * (∑ l ∈ s, linkRate (n l) β) ≤
      kappaB β * (1 - ∏ l ∈ s, linkLevel (n l) β) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k t hk ih =>
    rw [Finset.prod_insert hk, Finset.sum_insert hk]
    exact chain_combine (kappaB_pos hβ).le (oneLink_chain (n k) hβ) ih (linkLevel_pos _ _).le
      (linkLevel_le_one _ hβ) (Finset.prod_nonneg fun l _ ↦ (linkLevel_pos _ _).le)
      (Finset.prod_le_one₀ (fun l _ ↦ (linkLevel_pos _ _).le) fun l _ ↦ linkLevel_le_one _ hβ)

/-- The number of a level of a finite family of links: the product of the links' numbers. -/
def sliceLevel {ι : Type*} [Fintype ι] (n : ι → ℕ) (β : ℝ) : ℝ := ∏ l, linkLevel (n l) β

lemma sliceLevel_eq_exp {ι : Type*} [Fintype ι] (n : ι → ℕ) (β : ℝ) :
    sliceLevel n β = Real.exp (-(sliceEnergy n β)) := by
  unfold sliceLevel sliceEnergy linkLevel
  rw [← Finset.sum_neg_distrib, Real.exp_sum]

/-- The derivative of the number of a level of a family of links. -/
theorem hasDerivAt_sliceLevel {ι : Type*} [Fintype ι] (n : ι → ℕ) {β : ℝ} (hβ : 0 < β) :
    HasDerivAt (sliceLevel n) (sliceLevel n β * ∑ l, linkRate (n l) β) β := by
  have h := ((hasDerivAt_sliceEnergy n hβ).neg).exp
  have hfun : sliceLevel n = fun b : ℝ ↦ Real.exp (-(sliceEnergy n b)) := by
    funext b
    exact sliceLevel_eq_exp n b
  have hval : sliceLevel n β * ∑ l, linkRate (n l) β =
      Real.exp (-(sliceEnergy n β)) * -(-(∑ l, linkRate (n l) β)) := by
    rw [sliceLevel_eq_exp n β, neg_neg]
  rw [hval, hfun]
  exact h

/-- **EL3 (`slice_chain`). THEOREM B (ii), the eigenvalue form.** For every finite family of
    links and every `β > 0`: the derivative of the number of a level of the family is at most
    `kappaB β` times one minus that number.  The constant is the single link's. -/
theorem slice_chain {ι : Type*} [Fintype ι] (n : ι → ℕ) {β : ℝ} (hβ : 0 < β) :
    sliceLevel n β * ∑ l, linkRate (n l) β ≤ kappaB β * (1 - sliceLevel n β) := by
  unfold sliceLevel
  exact prod_chain Finset.univ n hβ

/-- Theorem B (ii) with the derivative written as a derivative. -/
theorem deriv_sliceLevel_le {ι : Type*} [Fintype ι] (n : ι → ℕ) {β : ℝ} (hβ : 0 < β) :
    deriv (sliceLevel n) β ≤ kappaB β * (1 - sliceLevel n β) := by
  rw [(hasDerivAt_sliceLevel n hβ).deriv]
  exact slice_chain n hβ

end

end Aperanton.ElectricLatticeChainFormEverySliceRates4D
