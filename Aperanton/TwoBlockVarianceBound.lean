/-
  Aperanton/TwoBlockVarianceBound.lean -- THE CONNECTED CORRELATION OF TWO BLOCKS IN THE EIGENFRAME
  IS AT MOST THE GEOMETRIC MEAN OF THEIR TWO REFLECTED VARIANCES, UP TO THE WEIGHT OF THE EXCITED
  LEVELS.

  The page: DOCS/III-THE-SLOPE-DEFECT-PLAN-AT-THE-DESK-THE-ENERGY-DEFECT-LEMMA-NEEDS-A-LEVEL-COUNT.md,
  section 46 (staked before this module, commit 1afb6db7ba).  Seat iii-6f, 2026-11-17.  It is step 1
  of the route of that section for the third input (V) of the lattice wall, in the frame of
  `TransferClusterBound` and `WeightedGramBlocks`: conditioning on a slice is the Cauchy–Schwarz
  inequality of the trace pairing.  The kernel's `core_bound` has the product of the two sup
  constants where this has the geometric mean of `cv`.

    TB1 `sq_sum_pairs_le`: Cauchy–Schwarz over a set of pairs, with the exponents split.
    TB2 `abs_cv2_le`: the bound of the two-block correlation `cv2`.
    TB3 `cv_add_delta_nonneg`.
    TB4 `abs_sum_cv2_le`: the sum over a finite family of second blocks.

  WHAT THIS IS NOT.  (V): steps 2 to 5 of section 46 are owed.  No lattice is in this module.
  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.WeightedGramBlocks

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false

open Matrix

namespace Aperanton.TwoBlockVarianceBound

open Aperanton.TransferClusterBound Aperanton.WeightedGramBlocks

noncomputable section

/-! ### The arithmetic -/

/-- One block: the part off the top entry, over `Z`, is at most the reflected correlation plus
`K² (2r + r²)`. -/
lemma block_arith (α m R ρ K r : ℝ) (hK : 0 ≤ K) (hα : |α| ≤ K) (hm : |m| ≤ K * r)
    (hρ : 0 ≤ ρ) (hr : 0 ≤ r) :
    R / (1 + ρ) ≤ (α ^ 2 + R) / (1 + ρ) - ((α + m) / (1 + ρ)) ^ 2 + K ^ 2 * (2 * r + r ^ 2) := by
  have hZ : 0 < 1 + ρ := by linarith
  have hαm : |α * m| ≤ K * (K * r) := by
    rw [abs_mul]
    exact mul_le_mul hα hm (abs_nonneg _) hK
  have hm2 : m ^ 2 ≤ (K * r) ^ 2 := by
    have h := abs_le.mp hm
    exact sq_le_sq' h.1 h.2
  have hδ : 0 ≤ K ^ 2 * (2 * r + r ^ 2) := by positivity
  have key : 0 ≤ α ^ 2 / (1 + ρ) - ((α + m) / (1 + ρ)) ^ 2 + K ^ 2 * (2 * r + r ^ 2) := by
    have e : α ^ 2 / (1 + ρ) - ((α + m) / (1 + ρ)) ^ 2 + K ^ 2 * (2 * r + r ^ 2) =
        (α ^ 2 * (1 + ρ) - (α + m) ^ 2 + K ^ 2 * (2 * r + r ^ 2) * (1 + ρ) ^ 2) / (1 + ρ) ^ 2 := by
      field_simp
    rw [e]
    apply div_nonneg _ (by positivity)
    have a1 : 0 ≤ α ^ 2 * ρ := mul_nonneg (sq_nonneg α) hρ
    have a2 : 0 ≤ K ^ 2 * (2 * r + r ^ 2) * (2 * ρ + ρ ^ 2) := mul_nonneg hδ (by positivity)
    have a3 := (abs_le.mp hαm).2
    nlinarith [a1, a2, a3, hm2]
  have e2 : (α ^ 2 + R) / (1 + ρ) = α ^ 2 / (1 + ρ) + R / (1 + ρ) := add_div _ _ _
  rw [e2]
  linarith

/-- Two blocks: the real inequality behind `abs_cv2_le`. -/
lemma cv2_arith (α₁ α₂ m₁ m₂ R₁ R₂ R₁₂ ρ K₁ K₂ r₁ r₂ : ℝ) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hα₁ : |α₁| ≤ K₁) (hα₂ : |α₂| ≤ K₂) (hm₁ : |m₁| ≤ K₁ * r₁) (hm₂ : |m₂| ≤ K₂ * r₂)
    (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) (hR : R₁₂ ^ 2 ≤ R₁ * R₂) (hρ : 0 ≤ ρ) (hr₁ : 0 ≤ r₁)
    (hr₂ : 0 ≤ r₂) :
    |(α₁ * α₂ + R₁₂) / (1 + ρ) - (α₁ + m₁) / (1 + ρ) * ((α₂ + m₂) / (1 + ρ))| ≤
      Real.sqrt (((α₁ ^ 2 + R₁) / (1 + ρ) - ((α₁ + m₁) / (1 + ρ)) ^ 2 +
          K₁ ^ 2 * (2 * r₁ + r₁ ^ 2)) *
        ((α₂ ^ 2 + R₂) / (1 + ρ) - ((α₂ + m₂) / (1 + ρ)) ^ 2 + K₂ ^ 2 * (2 * r₂ + r₂ ^ 2))) +
      K₁ * K₂ * (ρ + r₁ + r₂ + r₁ * r₂) := by
  have hZ : 0 < 1 + ρ := by linarith
  have hb₁ := block_arith α₁ m₁ R₁ ρ K₁ r₁ hK₁ hα₁ hm₁ hρ hr₁
  have hb₂ := block_arith α₂ m₂ R₂ ρ K₂ r₂ hK₂ hα₂ hm₂ hρ hr₂
  set c₁ := (α₁ ^ 2 + R₁) / (1 + ρ) - ((α₁ + m₁) / (1 + ρ)) ^ 2 + K₁ ^ 2 * (2 * r₁ + r₁ ^ 2)
    with hc₁def
  set c₂ := (α₂ ^ 2 + R₂) / (1 + ρ) - ((α₂ + m₂) / (1 + ρ)) ^ 2 + K₂ ^ 2 * (2 * r₂ + r₂ ^ 2)
    with hc₂def
  have hc₁ : 0 ≤ c₁ := le_trans (div_nonneg hR₁ hZ.le) hb₁
  -- the part off the top entry
  have hsq : (|R₁₂| / (1 + ρ)) ^ 2 ≤ c₁ * c₂ := by
    have e1 : (|R₁₂| / (1 + ρ)) ^ 2 = R₁₂ ^ 2 / (1 + ρ) ^ 2 := by rw [div_pow, sq_abs]
    have e2 : R₁ * R₂ / (1 + ρ) ^ 2 = R₁ / (1 + ρ) * (R₂ / (1 + ρ)) := by
      field_simp
    rw [e1]
    calc R₁₂ ^ 2 / (1 + ρ) ^ 2 ≤ R₁ * R₂ / (1 + ρ) ^ 2 :=
          div_le_div_of_nonneg_right hR (by positivity)
      _ = R₁ / (1 + ρ) * (R₂ / (1 + ρ)) := e2
      _ ≤ c₁ * c₂ := mul_le_mul hb₁ hb₂ (div_nonneg hR₂ hZ.le) hc₁
  have h12 : |R₁₂| / (1 + ρ) ≤ Real.sqrt (c₁ * c₂) := by
    have h0 : 0 ≤ |R₁₂| / (1 + ρ) := div_nonneg (abs_nonneg _) hZ.le
    calc |R₁₂| / (1 + ρ) = Real.sqrt ((|R₁₂| / (1 + ρ)) ^ 2) := (Real.sqrt_sq h0).symm
      _ ≤ Real.sqrt (c₁ * c₂) := Real.sqrt_le_sqrt hsq
  -- the rest
  have hid : (α₁ * α₂ + R₁₂) / (1 + ρ) - (α₁ + m₁) / (1 + ρ) * ((α₂ + m₂) / (1 + ρ)) =
      R₁₂ / (1 + ρ) + (α₁ * α₂ * ρ - α₁ * m₂ - α₂ * m₁ - m₁ * m₂) / (1 + ρ) ^ 2 := by
    field_simp
    ring
  have t1 : |α₁ * α₂ * ρ| ≤ K₁ * K₂ * ρ := by
    rw [abs_mul, abs_mul, abs_of_nonneg hρ]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hα₁ hα₂ (abs_nonneg _) hK₁) hρ
  have t2 : |α₁ * m₂| ≤ K₁ * (K₂ * r₂) := by
    rw [abs_mul]
    exact mul_le_mul hα₁ hm₂ (abs_nonneg _) hK₁
  have t3 : |α₂ * m₁| ≤ K₂ * (K₁ * r₁) := by
    rw [abs_mul]
    exact mul_le_mul hα₂ hm₁ (abs_nonneg _) hK₂
  have t4 : |m₁ * m₂| ≤ K₁ * r₁ * (K₂ * r₂) := by
    rw [abs_mul]
    exact mul_le_mul hm₁ hm₂ (abs_nonneg _) (mul_nonneg hK₁ hr₁)
  have hnum : |α₁ * α₂ * ρ - α₁ * m₂ - α₂ * m₁ - m₁ * m₂| ≤
      K₁ * K₂ * (ρ + r₁ + r₂ + r₁ * r₂) := by
    obtain ⟨l1, u1⟩ := abs_le.mp t1
    obtain ⟨l2, u2⟩ := abs_le.mp t2
    obtain ⟨l3, u3⟩ := abs_le.mp t3
    obtain ⟨l4, u4⟩ := abs_le.mp t4
    have eq : K₁ * K₂ * (ρ + r₁ + r₂ + r₁ * r₂) =
        K₁ * K₂ * ρ + K₂ * (K₁ * r₁) + K₁ * (K₂ * r₂) + K₁ * r₁ * (K₂ * r₂) := by ring
    rw [eq, abs_le]
    constructor <;> linarith
  have hE : |(α₁ * α₂ * ρ - α₁ * m₂ - α₂ * m₁ - m₁ * m₂) / (1 + ρ) ^ 2| ≤
      K₁ * K₂ * (ρ + r₁ + r₂ + r₁ * r₂) := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (1 + ρ) ^ 2)]
    have h1 : (1 : ℝ) ≤ (1 + ρ) ^ 2 := one_le_pow₀ (by linarith)
    exact le_trans (div_le_self (abs_nonneg _) h1) hnum
  have hA : |R₁₂ / (1 + ρ)| ≤ Real.sqrt (c₁ * c₂) := by
    rw [abs_div, abs_of_pos hZ]
    exact h12
  rw [hid]
  obtain ⟨lA, uA⟩ := abs_le.mp hA
  obtain ⟨lE, uE⟩ := abs_le.mp hE
  rw [abs_le]
  constructor <;> linarith

/-! ### The frame -/

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The connected correlation of two blocks in the eigenframe: the expression inside
`TransferClusterBound.core_bound`. -/
def cv2 (x : I → ℝ) (P₁ P₂ : Matrix I I ℝ) (g g' s₁ s₂ n : ℕ) : ℝ :=
  (∑ j, ∑ i, P₁ j i * x i ^ g * (P₂ i j * x j ^ g')) / (∑ i, x i ^ n) -
    (∑ i, P₁ i i * x i ^ s₁) / (∑ i, x i ^ n) * ((∑ i, P₂ i i * x i ^ s₂) / (∑ i, x i ^ n))

omit [Fintype I] [DecidableEq I] in
/-- **TB1.** Cauchy–Schwarz over a set of pairs, with the two exponents split between the factors. -/
theorem sq_sum_pairs_le {x : I → ℝ} (hx0 : ∀ i, 0 ≤ x i) (P₁ P₂ : Matrix I I ℝ)
    (S : Finset (I × I)) {g g' g₁ g₂ g'₁ g'₂ : ℕ} (hg : g₁ + g₂ = 2 * g)
    (hg' : g'₁ + g'₂ = 2 * g') :
    (∑ p ∈ S, P₁ p.1 p.2 * x p.2 ^ g * (P₂ p.2 p.1 * x p.1 ^ g')) ^ 2 ≤
      (∑ p ∈ S, P₁ p.1 p.2 ^ 2 * (x p.2 ^ g₁ * x p.1 ^ g'₁)) *
        (∑ p ∈ S, P₂ p.2 p.1 ^ 2 * (x p.2 ^ g₂ * x p.1 ^ g'₂)) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq S
    (fun p ↦ P₁ p.1 p.2 * Real.sqrt (x p.2 ^ g₁ * x p.1 ^ g'₁))
    (fun p ↦ P₂ p.2 p.1 * Real.sqrt (x p.2 ^ g₂ * x p.1 ^ g'₂))
  have hnn : ∀ (i j : I) (a b : ℕ), 0 ≤ x i ^ a * x j ^ b := fun i j a b ↦
    mul_nonneg (pow_nonneg (hx0 i) a) (pow_nonneg (hx0 j) b)
  have e1 : ∀ p ∈ S, P₁ p.1 p.2 * Real.sqrt (x p.2 ^ g₁ * x p.1 ^ g'₁) *
      (P₂ p.2 p.1 * Real.sqrt (x p.2 ^ g₂ * x p.1 ^ g'₂)) =
      P₁ p.1 p.2 * x p.2 ^ g * (P₂ p.2 p.1 * x p.1 ^ g') := by
    intro p _
    have ea : x p.2 ^ g₁ * x p.2 ^ g₂ = (x p.2 ^ g) ^ 2 := by
      rw [← pow_add, hg, mul_comm, pow_mul]
    have eb : x p.1 ^ g'₁ * x p.1 ^ g'₂ = (x p.1 ^ g') ^ 2 := by
      rw [← pow_add, hg', mul_comm, pow_mul]
    have hprod : x p.2 ^ g₁ * x p.1 ^ g'₁ * (x p.2 ^ g₂ * x p.1 ^ g'₂) =
        (x p.2 ^ g * x p.1 ^ g') ^ 2 := by
      calc x p.2 ^ g₁ * x p.1 ^ g'₁ * (x p.2 ^ g₂ * x p.1 ^ g'₂)
          = x p.2 ^ g₁ * x p.2 ^ g₂ * (x p.1 ^ g'₁ * x p.1 ^ g'₂) := by ring
        _ = (x p.2 ^ g * x p.1 ^ g') ^ 2 := by rw [ea, eb]; ring
    have hs : Real.sqrt (x p.2 ^ g₁ * x p.1 ^ g'₁) * Real.sqrt (x p.2 ^ g₂ * x p.1 ^ g'₂) =
        x p.2 ^ g * x p.1 ^ g' := by
      rw [← Real.sqrt_mul (hnn _ _ _ _), hprod, Real.sqrt_sq (hnn _ _ _ _)]
    calc P₁ p.1 p.2 * Real.sqrt (x p.2 ^ g₁ * x p.1 ^ g'₁) *
          (P₂ p.2 p.1 * Real.sqrt (x p.2 ^ g₂ * x p.1 ^ g'₂))
        = P₁ p.1 p.2 * P₂ p.2 p.1 * (Real.sqrt (x p.2 ^ g₁ * x p.1 ^ g'₁) *
            Real.sqrt (x p.2 ^ g₂ * x p.1 ^ g'₂)) := by ring
      _ = P₁ p.1 p.2 * x p.2 ^ g * (P₂ p.2 p.1 * x p.1 ^ g') := by rw [hs]; ring
  have e2 : ∀ p ∈ S, (P₁ p.1 p.2 * Real.sqrt (x p.2 ^ g₁ * x p.1 ^ g'₁)) ^ 2 =
      P₁ p.1 p.2 ^ 2 * (x p.2 ^ g₁ * x p.1 ^ g'₁) := by
    intro p _
    rw [mul_pow, Real.sq_sqrt (hnn _ _ _ _)]
  have e3 : ∀ p ∈ S, (P₂ p.2 p.1 * Real.sqrt (x p.2 ^ g₂ * x p.1 ^ g'₂)) ^ 2 =
      P₂ p.2 p.1 ^ 2 * (x p.2 ^ g₂ * x p.1 ^ g'₂) := by
    intro p _
    rw [mul_pow, Real.sq_sqrt (hnn _ _ _ _)]
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, Finset.sum_congr rfl e3] at h
  exact h

omit [DecidableEq I] in
/-- The mean off the top index is at most `K` times the weight of the excited levels. -/
lemma abs_offmean_le {x : I → ℝ} (hx0 : ∀ i, 0 ≤ x i) (i₀ : I) {P : Matrix I I ℝ} {K : ℝ}
    (hP : WB x P K) (s : ℕ) [DecidableEq I] :
    |∑ i ∈ Finset.univ.erase i₀, P i i * x i ^ s| ≤ K * rsum x i₀ (s + 1) := by
  unfold rsum
  rw [Finset.mul_sum]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ ↦ ?_)
  have h1 := hP.entry i i
  have h2 : |P i i| ≤ K * x i := by
    apply abs_le_of_sq_le (mul_nonneg hP.1 (hx0 i))
    calc P i i ^ 2 ≤ K ^ 2 * x i * x i := h1
      _ = (K * x i) ^ 2 := by ring
  rw [abs_mul, abs_of_nonneg (pow_nonneg (hx0 i) s)]
  calc |P i i| * x i ^ s ≤ K * x i * x i ^ s :=
        mul_le_mul_of_nonneg_right h2 (pow_nonneg (hx0 i) s)
    _ = K * x i ^ (s + 1) := by rw [pow_succ]; ring

/-- **TB2.** The connected correlation of two blocks is at most the geometric mean of their two
reflected correlations, each with the exponents of its own side, up to the weight of the excited
levels. -/
theorem abs_cv2_le {x : I → ℝ} (hx0 : ∀ i, 0 ≤ x i) (i₀ : I) (hi₀ : x i₀ = 1)
    {P₁ P₂ : Matrix I I ℝ} {K₁ K₂ : ℝ} (h₁ : WB x P₁ K₁) (h₂ : WB x P₂ K₂)
    {g g' g₁ g₂ g'₁ g'₂ : ℕ} (hg : g₁ + g₂ = 2 * g) (hg' : g'₁ + g'₂ = 2 * g') (s₁ s₂ n : ℕ) :
    |cv2 x P₁ P₂ g g' s₁ s₂ n| ≤
      Real.sqrt ((cv x P₁ g'₁ g₁ s₁ n +
          K₁ ^ 2 * (2 * rsum x i₀ (s₁ + 1) + rsum x i₀ (s₁ + 1) ^ 2)) *
        (cv x P₂ g₂ g'₂ s₂ n +
          K₂ ^ 2 * (2 * rsum x i₀ (s₂ + 1) + rsum x i₀ (s₂ + 1) ^ 2))) +
      K₁ * K₂ * (rsum x i₀ n + rsum x i₀ (s₁ + 1) + rsum x i₀ (s₂ + 1) +
        rsum x i₀ (s₁ + 1) * rsum x i₀ (s₂ + 1)) := by
  have hZ := sum_pow_eq_one_add_rsum i₀ hi₀ n
  have hmem : (i₀, i₀) ∈ (Finset.univ ×ˢ Finset.univ : Finset (I × I)) := by simp
  set S : Finset (I × I) := (Finset.univ ×ˢ Finset.univ).erase (i₀, i₀) with hS
  -- the three numerators over pairs
  have n12 : ∑ j, ∑ i, P₁ j i * x i ^ g * (P₂ i j * x j ^ g') =
      P₁ i₀ i₀ * P₂ i₀ i₀ +
        ∑ p ∈ S, P₁ p.1 p.2 * x p.2 ^ g * (P₂ p.2 p.1 * x p.1 ^ g') := by
    rw [← Finset.sum_product (s := Finset.univ) (t := Finset.univ)
      (f := fun p : I × I ↦ P₁ p.1 p.2 * x p.2 ^ g * (P₂ p.2 p.1 * x p.1 ^ g')),
      ← Finset.add_sum_erase _ _ hmem]
    simp only [hi₀, one_pow, mul_one]
    rfl
  have n1 : ∑ j, ∑ i, P₁ i j * x i ^ g'₁ * (P₁ i j * x j ^ g₁) =
      P₁ i₀ i₀ ^ 2 + ∑ p ∈ S, P₁ p.1 p.2 ^ 2 * (x p.2 ^ g₁ * x p.1 ^ g'₁) := by
    rw [Finset.sum_comm, ← Finset.sum_product (s := Finset.univ) (t := Finset.univ)
      (f := fun p : I × I ↦ P₁ p.1 p.2 * x p.1 ^ g'₁ * (P₁ p.1 p.2 * x p.2 ^ g₁)),
      ← Finset.add_sum_erase _ _ hmem]
    simp only [hi₀, one_pow, mul_one]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun p _ ↦ by ring
  have n2 : ∑ j, ∑ i, P₂ i j * x i ^ g₂ * (P₂ i j * x j ^ g'₂) =
      P₂ i₀ i₀ ^ 2 + ∑ p ∈ S, P₂ p.2 p.1 ^ 2 * (x p.2 ^ g₂ * x p.1 ^ g'₂) := by
    rw [← Finset.sum_product (s := Finset.univ) (t := Finset.univ)
      (f := fun p : I × I ↦ P₂ p.2 p.1 * x p.2 ^ g₂ * (P₂ p.2 p.1 * x p.1 ^ g'₂)),
      ← Finset.add_sum_erase _ _ hmem]
    simp only [hi₀, one_pow, mul_one]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun p _ ↦ by ring
  -- the two means
  have mean : ∀ (P : Matrix I I ℝ) (s : ℕ), ∑ i, P i i * x i ^ s =
      P i₀ i₀ + ∑ i ∈ Finset.univ.erase i₀, P i i * x i ^ s := by
    intro P s
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), hi₀, one_pow, mul_one]
  have hα : ∀ {P : Matrix I I ℝ} {K : ℝ}, WB x P K → |P i₀ i₀| ≤ K := by
    intro P K hP
    apply abs_le_of_sq_le hP.1
    have h1 := hP.entry i₀ i₀
    rw [hi₀] at h1
    linarith
  have hR₁ : 0 ≤ ∑ p ∈ S, P₁ p.1 p.2 ^ 2 * (x p.2 ^ g₁ * x p.1 ^ g'₁) :=
    Finset.sum_nonneg fun p _ ↦ mul_nonneg (sq_nonneg _)
      (mul_nonneg (pow_nonneg (hx0 _) _) (pow_nonneg (hx0 _) _))
  have hR₂ : 0 ≤ ∑ p ∈ S, P₂ p.2 p.1 ^ 2 * (x p.2 ^ g₂ * x p.1 ^ g'₂) :=
    Finset.sum_nonneg fun p _ ↦ mul_nonneg (sq_nonneg _)
      (mul_nonneg (pow_nonneg (hx0 _) _) (pow_nonneg (hx0 _) _))
  have hR := sq_sum_pairs_le hx0 P₁ P₂ S hg hg'
  have key := cv2_arith (P₁ i₀ i₀) (P₂ i₀ i₀)
    (∑ i ∈ Finset.univ.erase i₀, P₁ i i * x i ^ s₁)
    (∑ i ∈ Finset.univ.erase i₀, P₂ i i * x i ^ s₂)
    (∑ p ∈ S, P₁ p.1 p.2 ^ 2 * (x p.2 ^ g₁ * x p.1 ^ g'₁))
    (∑ p ∈ S, P₂ p.2 p.1 ^ 2 * (x p.2 ^ g₂ * x p.1 ^ g'₂))
    (∑ p ∈ S, P₁ p.1 p.2 * x p.2 ^ g * (P₂ p.2 p.1 * x p.1 ^ g'))
    (rsum x i₀ n) K₁ K₂ (rsum x i₀ (s₁ + 1)) (rsum x i₀ (s₂ + 1)) h₁.1 h₂.1 (hα h₁) (hα h₂)
    (abs_offmean_le hx0 i₀ h₁ s₁) (abs_offmean_le hx0 i₀ h₂ s₂) hR₁ hR₂ hR
    (rsum_nonneg hx0 i₀ n) (rsum_nonneg hx0 i₀ _) (rsum_nonneg hx0 i₀ _)
  unfold cv2 cv
  rw [n12, n1, n2, mean P₁ s₁, mean P₂ s₂, hZ]
  exact key

/-- **TB3.** The reflected correlation of one block plus `K² (2r + r²)` is not negative. -/
theorem cv_add_delta_nonneg {x : I → ℝ} (hx0 : ∀ i, 0 ≤ x i) (i₀ : I) (hi₀ : x i₀ = 1)
    {P : Matrix I I ℝ} {K : ℝ} (hP : WB x P K) (g g' s n : ℕ) :
    0 ≤ cv x P g g' s n + K ^ 2 * (2 * rsum x i₀ (s + 1) + rsum x i₀ (s + 1) ^ 2) := by
  have hZ := sum_pow_eq_one_add_rsum i₀ hi₀ n
  have hmem : (i₀, i₀) ∈ (Finset.univ ×ˢ Finset.univ : Finset (I × I)) := by simp
  have n1 : ∑ j, ∑ i, P i j * x i ^ g * (P i j * x j ^ g') =
      P i₀ i₀ ^ 2 + ∑ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (I × I)).erase (i₀, i₀),
        P p.1 p.2 ^ 2 * (x p.2 ^ g' * x p.1 ^ g) := by
    rw [Finset.sum_comm, ← Finset.sum_product (s := Finset.univ) (t := Finset.univ)
      (f := fun p : I × I ↦ P p.1 p.2 * x p.1 ^ g * (P p.1 p.2 * x p.2 ^ g')),
      ← Finset.add_sum_erase _ _ hmem]
    simp only [hi₀, one_pow, mul_one]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun p _ ↦ by ring
  have hR : 0 ≤ ∑ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (I × I)).erase (i₀, i₀),
      P p.1 p.2 ^ 2 * (x p.2 ^ g' * x p.1 ^ g) :=
    Finset.sum_nonneg fun p _ ↦ mul_nonneg (sq_nonneg _)
      (mul_nonneg (pow_nonneg (hx0 _) _) (pow_nonneg (hx0 _) _))
  have hα : |P i₀ i₀| ≤ K := by
    apply abs_le_of_sq_le hP.1
    have h1 := hP.entry i₀ i₀
    rw [hi₀] at h1
    linarith
  have hb := block_arith (P i₀ i₀) (∑ i ∈ Finset.univ.erase i₀, P i i * x i ^ s)
    (∑ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (I × I)).erase (i₀, i₀),
      P p.1 p.2 ^ 2 * (x p.2 ^ g' * x p.1 ^ g)) (rsum x i₀ n) K (rsum x i₀ (s + 1)) hP.1 hα
    (abs_offmean_le hx0 i₀ hP s) (rsum_nonneg hx0 i₀ n) (rsum_nonneg hx0 i₀ _)
  have hmean : ∑ i, P i i * x i ^ s = P i₀ i₀ + ∑ i ∈ Finset.univ.erase i₀, P i i * x i ^ s := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), hi₀, one_pow, mul_one]
  unfold cv
  rw [n1, hmean, hZ]
  exact le_trans (div_nonneg hR (by linarith [rsum_nonneg hx0 i₀ n])) hb

/-- **TB4.** The sum over a finite family of second blocks, with one first block at fixed exponents:
the root of the reflected correlation of the first block comes out of the sum. -/
theorem abs_sum_cv2_le {x : I → ℝ} (hx0 : ∀ i, 0 ≤ x i) (i₀ : I) (hi₀ : x i₀ = 1)
    {P : Matrix I I ℝ} {K : ℝ} (hP : WB x P K) {ι : Type*} (T : Finset ι)
    (Q : ι → Matrix I I ℝ) (Kq : ι → ℝ) (hQ : ∀ q ∈ T, WB x (Q q) (Kq q))
    (g g' g₂ g'₂ s₂ : ι → ℕ) {g₁ g'₁ : ℕ} (hg : ∀ q ∈ T, g₁ + g₂ q = 2 * g q)
    (hg' : ∀ q ∈ T, g'₁ + g'₂ q = 2 * g' q) (s₁ n : ℕ) :
    |∑ q ∈ T, cv2 x P (Q q) (g q) (g' q) s₁ (s₂ q) n| ≤
      Real.sqrt (cv x P g'₁ g₁ s₁ n +
          K ^ 2 * (2 * rsum x i₀ (s₁ + 1) + rsum x i₀ (s₁ + 1) ^ 2)) *
        (∑ q ∈ T, Real.sqrt (cv x (Q q) (g₂ q) (g'₂ q) (s₂ q) n +
          Kq q ^ 2 * (2 * rsum x i₀ (s₂ q + 1) + rsum x i₀ (s₂ q + 1) ^ 2))) +
      ∑ q ∈ T, K * Kq q * (rsum x i₀ n + rsum x i₀ (s₁ + 1) + rsum x i₀ (s₂ q + 1) +
        rsum x i₀ (s₁ + 1) * rsum x i₀ (s₂ q + 1)) := by
  have hcP := cv_add_delta_nonneg hx0 i₀ hi₀ hP g'₁ g₁ s₁ n
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun q hq ↦ ?_
  have h := abs_cv2_le hx0 i₀ hi₀ hP (hQ q hq) (hg q hq) (hg' q hq) s₁ (s₂ q) n
  rw [Real.sqrt_mul hcP] at h
  exact h

end

end Aperanton.TwoBlockVarianceBound

#print axioms Aperanton.TwoBlockVarianceBound.sq_sum_pairs_le
#print axioms Aperanton.TwoBlockVarianceBound.abs_cv2_le
#print axioms Aperanton.TwoBlockVarianceBound.cv_add_delta_nonneg
#print axioms Aperanton.TwoBlockVarianceBound.abs_sum_cv2_le
