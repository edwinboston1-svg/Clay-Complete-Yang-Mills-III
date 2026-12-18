/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SymanzikImprovedPropagator4D

/-!
# The block averages of the lattice Laplacian converge to the fixed-point form

Namespace `Aperanton.BlockAveragesOfTheLatticeLaplacianConvergeToTheFixedPointForm4D`.

A Gaussian field on the unit lattice of `d` dimensions with the covariance `f` in momentum
space, averaged over the blocks of `2^d` sites with the factor `2^(-(d+2)/2)`, is a Gaussian
field on the lattice of twice the spacing. In the units of the coarse lattice its covariance is

    blockStep f k = (1/4) * ∑ over l in {0,1}^d of
      (∏ over μ of cos² ((k μ + 2π l μ) / 4)) * f ((k + 2π l) / 2),

the sum over the `2^d` fine momenta that the block average carries to `k`. A soft block kernel
of the variance `κ` adds `κ`: `softStep κ f = blockStep f + κ`. The covariance of the lattice
Laplacian is `latticeCov k = (∑ μ, 4 sin² (k μ / 2))⁻¹`; in four dimensions the sum is the
library's `latLaplacian4 1 k` (`lapSymbol_eq_latLaplacian4`).

## What it proves
* `sum_aliasWeight`: the weights of the `2^d` aliases sum to one.
* `abs_blockStep_le`: on a set of momenta closed under the aliases, `|f| ≤ M` gives
  `|blockStep f| ≤ M / 4`. One block step divides a bounded difference of two covariances by
  four, in every dimension.
* `abs_iterate_sub_iterate_le`: `|f - g| ≤ M` gives
  `|(softStep κ)^[J] f - (softStep κ)^[J] g| ≤ M / 4 ^ J`.
* `alias_mean_bounds`: for numbers `s μ` in `[0, 1]` with `V = ∑ s μ (1 - s μ) > 0`, the sum
  over the aliases of the weight over the symbol lies between `V⁻¹ - 3` and `V⁻¹ + 2`.
* `blockStep_latticeCov_sub_bounds`, `abs_blockStep_latticeCov_sub_le`: at every momentum where
  the symbol is not zero, `-(3/16) ≤ blockStep latticeCov k - latticeCov k ≤ 1/8`.
* `abs_iterate_succ_latticeCov_sub_le`: with `C J = (softStep κ)^[J] latticeCov`,
  `|C (J + 1) k - C J k| ≤ (3/16 + |κ|) / 4 ^ J`.
* `fixedPointCov`, `tendsto_iterate_latticeCov`, `abs_iterate_latticeCov_sub_fixedPointCov_le`,
  `abs_blockStep_iterate_latticeCov_sub_le`: the limit of `C J k` exists,
  `|C J k - fixedPointCov κ k| ≤ (4/3) (3/16 + |κ|) / 4 ^ J`, and for the sharp kernel
  `|blockStep^[J] latticeCov k - fixedPointCov 0 k| ≤ 1 / 4 ^ (J + 1)`.
* `softStep_fixedPointCov`: the limit is a fixed point of the step.
* `abs_iterate_sub_fixedPointCov_le`: every covariance within a bounded distance of
  `latticeCov` converges to the same limit at the same rate.
* `eq_fixedPointCov_of_fixed`: the limit is the only fixed point within a bounded distance of
  `latticeCov`.
* `lapSymbol_eq_zero_iff`: the symbol vanishes exactly at the momenta whose coordinates are
  integer multiples of `2π`.
* `block_averages_of_latLaplacian4`: the three statements in four dimensions, on
  `latLaplacian4 1`.

The momenta of a periodic box of any side are real momenta, so every bound holds on every box
with one constant.
-/

set_option autoImplicit false

namespace Aperanton.BlockAveragesOfTheLatticeLaplacianConvergeToTheFixedPointForm4D

open Filter Topology

noncomputable section

/-! ## Section 1. The two factors of an alias bit -/

/-- The factor of an alias bit in the weight: `1 - s` at `false`, `s` at `true`. -/
def pa (s : ℝ) : Bool → ℝ
  | false => 1 - s
  | true => s

/-- The factor of an alias bit in the symbol: `s` at `false`, `1 - s` at `true`. -/
def pb (s : ℝ) : Bool → ℝ
  | false => s
  | true => 1 - s

theorem pa_add_pb (s : ℝ) (b : Bool) : pa s b + pb s b = 1 := by
  cases b
  · change 1 - s + s = 1
    ring
  · change s + (1 - s) = 1
    ring

theorem pa_nonneg {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (b : Bool) : 0 ≤ pa s b := by
  cases b
  · change 0 ≤ 1 - s
    linarith
  · exact h0

theorem pb_nonneg {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (b : Bool) : 0 ≤ pb s b := by
  cases b
  · exact h0
  · change 0 ≤ 1 - s
    linarith

theorem pb_mul_one_sub (s : ℝ) (b : Bool) : pb s b * (1 - pb s b) = s * (1 - s) := by
  cases b
  · rfl
  · change (1 - s) * (1 - (1 - s)) = s * (1 - s)
    ring

/-- The dominant alias bit: `true` when `1/2 < s`. -/
def domBit (s : ℝ) : Bool := decide (1 / 2 < s)

theorem pb_domBit_le_half (s : ℝ) : pb s (domBit s) ≤ 1 / 2 := by
  by_cases h : 1 / 2 < s
  · have hd : domBit s = true := decide_eq_true h
    rw [hd]
    change 1 - s ≤ 1 / 2
    linarith
  · have hd : domBit s = false := decide_eq_false h
    rw [hd]
    change s ≤ 1 / 2
    linarith

theorem half_le_pb_of_ne_domBit {s : ℝ} {b : Bool} (h : b ≠ domBit s) : 1 / 2 ≤ pb s b := by
  by_cases hs : 1 / 2 < s
  · have hd : domBit s = true := decide_eq_true hs
    rw [hd] at h
    cases b
    · change 1 / 2 ≤ s
      linarith
    · exact absurd rfl h
  · have hd : domBit s = false := decide_eq_false hs
    rw [hd] at h
    cases b
    · exact absurd rfl h
    · change 1 / 2 ≤ 1 - s
      linarith

/-- `1 - ∑ t ≤ ∏ (1 - t)` for numbers in `[0, 1]`. -/
theorem one_sub_sum_le_prod {α : Type*} (t : α → ℝ) (h0 : ∀ a, 0 ≤ t a) (h1 : ∀ a, t a ≤ 1)
    (F : Finset α) : 1 - ∑ a ∈ F, t a ≤ ∏ a ∈ F, (1 - t a) := by
  classical
  refine Finset.induction_on F (by simp) ?_
  intro a F' ha ih
  rw [Finset.sum_insert ha, Finset.prod_insert ha]
  have hs0 : 0 ≤ ∑ b ∈ F', t b := Finset.sum_nonneg fun b _ ↦ h0 b
  have h2 := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (h1 a))
  have h3 := mul_nonneg (h0 a) hs0
  nlinarith [h2, h3]

/-- `C * (1/4) ^ J = C / 4 ^ J`. -/
theorem mul_quarter_pow (C : ℝ) (J : ℕ) : C * (1 / 4 : ℝ) ^ J = C / 4 ^ J := by
  rw [one_div_pow, mul_one_div]

/-- `sin² (x / 4)`. -/
def sq4 (x : ℝ) : ℝ := Real.sin (x / 4) ^ 2

theorem sq4_nonneg (x : ℝ) : 0 ≤ sq4 x := sq_nonneg _

theorem sq4_le_one (x : ℝ) : sq4 x ≤ 1 := Real.sin_sq_le_one _

/-- The shift of one coordinate of an alias: `0` or `2π`. -/
def aliasShift : Bool → ℝ
  | false => 0
  | true => 2 * Real.pi

theorem cos_sq_alias (x : ℝ) (b : Bool) :
    Real.cos ((x + aliasShift b) / 2 / 2) ^ 2 = pa (sq4 x) b := by
  cases b
  · change Real.cos ((x + 0) / 2 / 2) ^ 2 = 1 - Real.sin (x / 4) ^ 2
    rw [show (x + 0) / 2 / 2 = x / 4 by ring, Real.cos_sq']
  · change Real.cos ((x + 2 * Real.pi) / 2 / 2) ^ 2 = Real.sin (x / 4) ^ 2
    rw [show (x + 2 * Real.pi) / 2 / 2 = x / 4 + Real.pi / 2 by ring,
      Real.cos_add_pi_div_two, neg_sq]

theorem sin_sq_alias (x : ℝ) (b : Bool) :
    Real.sin ((x + aliasShift b) / 2 / 2) ^ 2 = pb (sq4 x) b := by
  cases b
  · change Real.sin ((x + 0) / 2 / 2) ^ 2 = Real.sin (x / 4) ^ 2
    rw [show (x + 0) / 2 / 2 = x / 4 by ring]
  · change Real.sin ((x + 2 * Real.pi) / 2 / 2) ^ 2 = 1 - Real.sin (x / 4) ^ 2
    rw [show (x + 2 * Real.pi) / 2 / 2 = x / 4 + Real.pi / 2 by ring,
      Real.sin_add_pi_div_two, Real.cos_sq']

/-! ## Section 2. The aliases of a momentum -/

section Momenta

variable {ι : Type*} [Fintype ι]

/-- The weight of the alias `l` for the numbers `s`: `∏ μ, pa (s μ) (l μ)`. -/
def wP (s : ι → ℝ) (l : ι → Bool) : ℝ := ∏ μ, pa (s μ) (l μ)

/-- The symbol of the alias `l` over four: `∑ μ, pb (s μ) (l μ)`. -/
def wN (s : ι → ℝ) (l : ι → Bool) : ℝ := ∑ μ, pb (s μ) (l μ)

/-- The dominant alias. -/
def dom (s : ι → ℝ) : ι → Bool := fun μ ↦ domBit (s μ)

/-- The coordinate of the dominant alias in the symbol: the smaller of `s μ` and `1 - s μ`. -/
def tdom (s : ι → ℝ) (μ : ι) : ℝ := pb (s μ) (dom s μ)

theorem wP_nonneg {s : ι → ℝ} (h0 : ∀ μ, 0 ≤ s μ) (h1 : ∀ μ, s μ ≤ 1) (l : ι → Bool) :
    0 ≤ wP s l :=
  Finset.prod_nonneg fun μ _ ↦ pa_nonneg (h0 μ) (h1 μ) (l μ)

theorem wN_nonneg {s : ι → ℝ} (h0 : ∀ μ, 0 ≤ s μ) (h1 : ∀ μ, s μ ≤ 1) (l : ι → Bool) :
    0 ≤ wN s l :=
  Finset.sum_nonneg fun μ _ ↦ pb_nonneg (h0 μ) (h1 μ) (l μ)

theorem half_le_wN_of_ne_dom {s : ι → ℝ} (h0 : ∀ μ, 0 ≤ s μ) (h1 : ∀ μ, s μ ≤ 1)
    {l : ι → Bool} (hl : l ≠ dom s) : 1 / 2 ≤ wN s l := by
  obtain ⟨μ, hμ⟩ := Function.ne_iff.mp hl
  have h : 1 / 2 ≤ pb (s μ) (l μ) := half_le_pb_of_ne_domBit hμ
  have h2 : pb (s μ) (l μ) ≤ wN s l :=
    Finset.single_le_sum (f := fun ν ↦ pb (s ν) (l ν))
      (fun ν _ ↦ pb_nonneg (h0 ν) (h1 ν) (l ν)) (Finset.mem_univ μ)
  linarith

/-- The symbol of the lattice Laplacian on the unit lattice: `∑ μ, 4 sin² (k μ / 2)`. -/
def lapSymbol (k : ι → ℝ) : ℝ := ∑ μ, 4 * Real.sin (k μ / 2) ^ 2

/-- The covariance of the lattice Gaussian field at the momentum `k`. -/
def latticeCov (k : ι → ℝ) : ℝ := (lapSymbol k)⁻¹

/-- The fine momentum of the alias `l` of the coarse momentum `k`: `(k + 2π l) / 2`. -/
def halfMom (k : ι → ℝ) (l : ι → Bool) : ι → ℝ := fun μ ↦ (k μ + aliasShift (l μ)) / 2

/-- The weight of the alias `l`: `∏ μ, cos² ((k μ + 2π l μ) / 4)`. -/
def aliasWeight (k : ι → ℝ) (l : ι → Bool) : ℝ := ∏ μ, Real.cos (halfMom k l μ / 2) ^ 2

/-- A set of momenta closed under the passage to the aliases of the half momentum. -/
def AliasClosed (S : Set (ι → ℝ)) : Prop := ∀ k ∈ S, ∀ l : ι → Bool, halfMom k l ∈ S

/-- The momenta at which the symbol of the lattice Laplacian is not zero. -/
def regularMomenta : Set (ι → ℝ) := {k | lapSymbol k ≠ 0}

theorem lapSymbol_eq (k : ι → ℝ) :
    lapSymbol k = 16 * ∑ μ, sq4 (k μ) * (1 - sq4 (k μ)) := by
  unfold lapSymbol
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  have h : Real.sin (k μ / 2) = 2 * Real.sin (k μ / 4) * Real.cos (k μ / 4) := by
    rw [← Real.sin_two_mul]
    congr 1
    ring
  have hc : Real.cos (k μ / 4) ^ 2 = 1 - Real.sin (k μ / 4) ^ 2 := Real.cos_sq' _
  unfold sq4
  rw [h, mul_pow, mul_pow, hc]
  ring

/-- The symbol vanishes exactly at the momenta whose coordinates are integer multiples of
    `2π`. -/
theorem lapSymbol_eq_zero_iff (k : ι → ℝ) :
    lapSymbol k = 0 ↔ ∀ μ, ∃ n : ℤ, k μ = 2 * Real.pi * n := by
  unfold lapSymbol
  rw [Finset.sum_eq_zero_iff_of_nonneg fun μ _ ↦ by positivity]
  constructor
  · intro h μ
    have h2 : Real.sin (k μ / 2) ^ 2 = 0 := by
      have := h μ (Finset.mem_univ μ)
      linarith
    have h1 : Real.sin (k μ / 2) = 0 := (pow_eq_zero_iff two_ne_zero).mp h2
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp h1
    exact ⟨n, by linarith⟩
  · intro h μ _
    obtain ⟨n, hn⟩ := h μ
    have h1 : Real.sin (k μ / 2) = 0 :=
      Real.sin_eq_zero_iff.mpr ⟨n, by rw [hn]; ring⟩
    rw [h1]
    norm_num

theorem sum_sq4_pos {k : ι → ℝ} (hk : lapSymbol k ≠ 0) :
    0 < ∑ μ, sq4 (k μ) * (1 - sq4 (k μ)) := by
  have h0 : 0 ≤ ∑ μ, sq4 (k μ) * (1 - sq4 (k μ)) :=
    Finset.sum_nonneg fun μ _ ↦ mul_nonneg (sq4_nonneg _) (sub_nonneg.mpr (sq4_le_one _))
  rcases h0.lt_or_eq with h | h
  · exact h
  · exact absurd (by rw [lapSymbol_eq, ← h, mul_zero]) hk

theorem aliasWeight_eq (k : ι → ℝ) (l : ι → Bool) :
    aliasWeight k l = wP (fun μ ↦ sq4 (k μ)) l :=
  Finset.prod_congr rfl fun μ _ ↦ cos_sq_alias (k μ) (l μ)

theorem aliasWeight_nonneg (k : ι → ℝ) (l : ι → Bool) : 0 ≤ aliasWeight k l :=
  Finset.prod_nonneg fun _ _ ↦ sq_nonneg _

theorem lapSymbol_halfMom (k : ι → ℝ) (l : ι → Bool) :
    lapSymbol (halfMom k l) = 4 * wN (fun μ ↦ sq4 (k μ)) l := by
  unfold lapSymbol wN
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun μ _ ↦
    congrArg (fun x ↦ 4 * x) (sin_sq_alias (k μ) (l μ))

/-- The momenta where the symbol is not zero are closed under the aliases. -/
theorem aliasClosed_regularMomenta : AliasClosed (regularMomenta : Set (ι → ℝ)) := by
  intro k hk l
  change lapSymbol (halfMom k l) ≠ 0
  intro hzero
  have hk' : lapSymbol k ≠ 0 := hk
  apply hk'
  rw [lapSymbol_halfMom] at hzero
  have h4 : (4 : ℝ) * ∑ μ, pb (sq4 (k μ)) (l μ) = 0 := hzero
  have hN : ∑ μ, pb (sq4 (k μ)) (l μ) = 0 := by linarith
  have hall : ∀ μ, pb (sq4 (k μ)) (l μ) = 0 := fun μ ↦
    (Finset.sum_eq_zero_iff_of_nonneg
      (fun ν _ ↦ pb_nonneg (sq4_nonneg (k ν)) (sq4_le_one (k ν)) (l ν))).mp hN μ
      (Finset.mem_univ μ)
  have hsum : ∑ μ, sq4 (k μ) * (1 - sq4 (k μ)) = 0 :=
    Finset.sum_eq_zero fun μ _ ↦ by
      rw [← pb_mul_one_sub (sq4 (k μ)) (l μ), hall μ, zero_mul]
  rw [lapSymbol_eq, hsum, mul_zero]

end Momenta

/-! ## Section 3. The sum over the aliases -/

section Aliases

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A sum over `{0,1}^d` of a product over the coordinates is the product of the sums. -/
theorem sum_bool_prod (g : ι → Bool → ℝ) :
    ∑ l : ι → Bool, ∏ μ, g μ (l μ) = ∏ μ, (g μ false + g μ true) := by
  have h := Finset.prod_univ_sum (fun _ : ι ↦ (Finset.univ : Finset Bool)) g
  rw [Fintype.piFinset_univ] at h
  rw [← h]
  refine Finset.prod_congr rfl fun μ _ ↦ ?_
  rw [Fintype.sum_bool, add_comm]

theorem sum_wP (s : ι → ℝ) : ∑ l : ι → Bool, wP s l = 1 := by
  unfold wP
  rw [sum_bool_prod]
  refine Finset.prod_eq_one fun μ _ ↦ ?_
  change 1 - s μ + s μ = 1
  ring

/-- **The mean over the aliases of the inverse symbol.** For numbers `s μ` in `[0, 1]` with
    `V = ∑ μ, s μ (1 - s μ) > 0`:
    `V⁻¹ - 3 ≤ ∑ over l of wP s l / wN s l ≤ V⁻¹ + 2`. -/
theorem alias_mean_bounds {s : ι → ℝ} (h0 : ∀ μ, 0 ≤ s μ) (h1 : ∀ μ, s μ ≤ 1)
    (hV : 0 < ∑ μ, s μ * (1 - s μ)) :
    (∑ μ, s μ * (1 - s μ))⁻¹ - 3 ≤ ∑ l : ι → Bool, wP s l / wN s l ∧
      ∑ l : ι → Bool, wP s l / wN s l ≤ (∑ μ, s μ * (1 - s μ))⁻¹ + 2 := by
  have ht0 : ∀ μ, 0 ≤ tdom s μ := fun μ ↦ pb_nonneg (h0 μ) (h1 μ) _
  have ht1 : ∀ μ, tdom s μ ≤ 1 / 2 := fun μ ↦ pb_domBit_le_half (s μ)
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = ∑ μ, tdom s μ := ⟨_, rfl⟩
  obtain ⟨V, hVe⟩ : ∃ V : ℝ, V = ∑ μ, s μ * (1 - s μ) := ⟨_, rfl⟩
  rw [← hVe] at hV ⊢
  have hVt : V = ∑ μ, tdom s μ * (1 - tdom s μ) := by
    rw [hVe]
    exact Finset.sum_congr rfl fun μ _ ↦ (pb_mul_one_sub (s μ) (dom s μ)).symm
  have hVT : V ≤ T := by
    rw [hVt, hT]
    refine Finset.sum_le_sum fun μ _ ↦ ?_
    nlinarith [sq_nonneg (tdom s μ)]
  have hT2V : T ≤ 2 * V := by
    rw [hVt, hT, Finset.mul_sum]
    refine Finset.sum_le_sum fun μ _ ↦ ?_
    have h := mul_nonneg (ht0 μ) (sub_nonneg.mpr (ht1 μ))
    nlinarith [h]
  have hTpos : 0 < T := lt_of_lt_of_le hV hVT
  have hle : ∀ μ, tdom s μ ≤ T := fun μ ↦ by
    rw [hT]
    exact Finset.single_le_sum (f := tdom s) (fun ν _ ↦ ht0 ν) (Finset.mem_univ μ)
  have hsq : T - V ≤ T * T := by
    have h : ∑ μ, (tdom s μ - tdom s μ * (1 - tdom s μ)) ≤ ∑ μ, tdom s μ * T := by
      refine Finset.sum_le_sum fun μ _ ↦ ?_
      have h' := mul_le_mul_of_nonneg_left (hle μ) (ht0 μ)
      nlinarith [h']
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← hT, ← hVt] at h
    exact h
  have hP0 : ∀ l, 0 ≤ wP s l := wP_nonneg h0 h1
  have hN0 : ∀ l, 0 ≤ wN s l := wN_nonneg h0 h1
  have hNd : wN s (dom s) = T := by
    rw [hT]
    rfl
  have hPd : wP s (dom s) = ∏ μ, (1 - tdom s μ) :=
    Finset.prod_congr rfl fun μ _ ↦ by
      have h := pa_add_pb (s μ) (dom s μ)
      change pa (s μ) (dom s μ) = 1 - pb (s μ) (dom s μ)
      linarith
  have hPd1 : wP s (dom s) ≤ 1 := by
    rw [hPd]
    exact Finset.prod_le_one₀ (fun μ _ ↦ by linarith [ht1 μ]) (fun μ _ ↦ by linarith [ht0 μ])
  have hPdT : 1 - T ≤ wP s (dom s) := by
    rw [hPd, hT]
    exact one_sub_sum_le_prod (tdom s) ht0 (fun μ ↦ by linarith [ht1 μ]) Finset.univ
  have hsplit : ∑ l : ι → Bool, wP s l / wN s l =
      wP s (dom s) / T + ∑ l ∈ Finset.univ.erase (dom s), wP s l / wN s l := by
    rw [← hNd]
    exact (Finset.add_sum_erase Finset.univ (fun l ↦ wP s l / wN s l)
      (Finset.mem_univ (dom s))).symm
  have hPsplit : wP s (dom s) + ∑ l ∈ Finset.univ.erase (dom s), wP s l = 1 := by
    rw [Finset.add_sum_erase Finset.univ (fun l ↦ wP s l) (Finset.mem_univ (dom s))]
    exact sum_wP s
  have hR0 : 0 ≤ ∑ l ∈ Finset.univ.erase (dom s), wP s l / wN s l :=
    Finset.sum_nonneg fun l _ ↦ div_nonneg (hP0 l) (hN0 l)
  have hR2 : ∑ l ∈ Finset.univ.erase (dom s), wP s l / wN s l ≤
      2 * ∑ l ∈ Finset.univ.erase (dom s), wP s l := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l hl ↦ ?_
    have hN : 1 / 2 ≤ wN s l := half_le_wN_of_ne_dom h0 h1 (Finset.ne_of_mem_erase hl)
    have hNpos : 0 < wN s l := by linarith
    rw [div_le_iff₀ hNpos]
    nlinarith [mul_nonneg (hP0 l) (sub_nonneg.mpr hN)]
  have hTinv : 0 < T⁻¹ := inv_pos.mpr hTpos
  have hTu : T * T⁻¹ = 1 := mul_inv_cancel₀ hTpos.ne'
  have hdiff : V⁻¹ - T⁻¹ = (T - V) / (V * T) := inv_sub_inv hV.ne' hTpos.ne'
  have hd0 : 0 ≤ V⁻¹ - T⁻¹ := by
    rw [hdiff]
    exact div_nonneg (sub_nonneg.mpr hVT) (mul_pos hV hTpos).le
  have hd2 : V⁻¹ - T⁻¹ ≤ 2 := by
    rw [hdiff, div_le_iff₀ (mul_pos hV hTpos)]
    nlinarith [mul_le_mul_of_nonneg_left hT2V hTpos.le]
  have hmain : wP s (dom s) / T = wP s (dom s) * T⁻¹ := div_eq_mul_inv _ _
  have hlow : T⁻¹ - 1 ≤ wP s (dom s) * T⁻¹ := by
    have h := mul_le_mul_of_nonneg_right hPdT hTinv.le
    nlinarith [h, hTu]
  have hup : wP s (dom s) * T⁻¹ ≤ T⁻¹ := by
    have h := mul_le_mul_of_nonneg_right hPd1 hTinv.le
    linarith
  have hPd0 : 0 ≤ wP s (dom s) := hP0 _
  constructor
  · rw [hsplit, hmain]
    linarith
  · rw [hsplit, hmain]
    linarith

/-! ## Section 4. The block step -/

/-- The block step on covariances in momentum space. -/
def blockStep (f : (ι → ℝ) → ℝ) (k : ι → ℝ) : ℝ :=
  1 / 4 * ∑ l : ι → Bool, aliasWeight k l * f (halfMom k l)

/-- The block step with a soft kernel of the variance `κ`. -/
def softStep (κ : ℝ) (f : (ι → ℝ) → ℝ) (k : ι → ℝ) : ℝ := blockStep f k + κ

theorem softStep_zero : softStep (0 : ℝ) = (blockStep : ((ι → ℝ) → ℝ) → (ι → ℝ) → ℝ) := by
  funext f k
  unfold softStep
  rw [add_zero]

/-- The weights of the aliases sum to one. -/
theorem sum_aliasWeight (k : ι → ℝ) : ∑ l : ι → Bool, aliasWeight k l = 1 := by
  rw [Finset.sum_congr rfl fun l _ ↦ aliasWeight_eq k l]
  exact sum_wP _

/-- **One block step divides a bound by four.** -/
theorem abs_blockStep_le {S : Set (ι → ℝ)} (hS : AliasClosed S) {f : (ι → ℝ) → ℝ} {M : ℝ}
    (hf : ∀ k ∈ S, |f k| ≤ M) : ∀ k ∈ S, |blockStep f k| ≤ M / 4 := by
  intro k hk
  have h1 : |∑ l : ι → Bool, aliasWeight k l * f (halfMom k l)| ≤ M := by
    calc |∑ l : ι → Bool, aliasWeight k l * f (halfMom k l)|
        ≤ ∑ l : ι → Bool, |aliasWeight k l * f (halfMom k l)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ l : ι → Bool, aliasWeight k l * M := by
          refine Finset.sum_le_sum fun l _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (aliasWeight_nonneg k l)]
          exact mul_le_mul_of_nonneg_left (hf _ (hS k hk l)) (aliasWeight_nonneg k l)
      _ = M := by rw [← Finset.sum_mul, sum_aliasWeight, one_mul]
  unfold blockStep
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  linarith

theorem blockStep_le_blockStep {S : Set (ι → ℝ)} (hS : AliasClosed S) {f g : (ι → ℝ) → ℝ}
    (h : ∀ k ∈ S, f k ≤ g k) : ∀ k ∈ S, blockStep f k ≤ blockStep g k := by
  intro k hk
  unfold blockStep
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦ ?_) (by norm_num)
  exact mul_le_mul_of_nonneg_left (h _ (hS k hk l)) (aliasWeight_nonneg k l)

theorem blockStep_congr {S : Set (ι → ℝ)} (hS : AliasClosed S) {f g : (ι → ℝ) → ℝ}
    (h : ∀ k ∈ S, f k = g k) : ∀ k ∈ S, blockStep f k = blockStep g k := by
  intro k hk
  unfold blockStep
  exact congrArg (fun x ↦ 1 / 4 * x)
    (Finset.sum_congr rfl fun l _ ↦ by rw [h _ (hS k hk l)])

theorem blockStep_sub (f g : (ι → ℝ) → ℝ) (k : ι → ℝ) :
    blockStep (fun p ↦ f p - g p) k = blockStep f k - blockStep g k := by
  unfold blockStep
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  exact congrArg (fun x ↦ 1 / 4 * x) (Finset.sum_congr rfl fun l _ ↦ mul_sub _ _ _)

theorem softStep_sub_softStep (κ : ℝ) (f g : (ι → ℝ) → ℝ) (k : ι → ℝ) :
    softStep κ f k - softStep κ g k = blockStep (fun p ↦ f p - g p) k := by
  unfold softStep
  rw [blockStep_sub]
  ring

/-- **Two orbits of the step.** On a set of momenta closed under the aliases, `|f - g| ≤ M`
    gives `|(softStep κ)^[J] f - (softStep κ)^[J] g| ≤ M / 4 ^ J`. -/
theorem abs_iterate_sub_iterate_le {S : Set (ι → ℝ)} (hS : AliasClosed S) (κ : ℝ)
    {f g : (ι → ℝ) → ℝ} {M : ℝ} (h : ∀ k ∈ S, |f k - g k| ≤ M) (J : ℕ) :
    ∀ k ∈ S, |(softStep κ)^[J] f k - (softStep κ)^[J] g k| ≤ M / 4 ^ J := by
  induction J with
  | zero =>
    intro k hk
    simpa using h k hk
  | succ J ih =>
    intro k hk
    have e1 : (softStep κ)^[J + 1] f k = softStep κ ((softStep κ)^[J] f) k :=
      congrFun (Function.iterate_succ_apply' (softStep κ) J f) k
    have e2 : (softStep κ)^[J + 1] g k = softStep κ ((softStep κ)^[J] g) k :=
      congrFun (Function.iterate_succ_apply' (softStep κ) J g) k
    rw [e1, e2, softStep_sub_softStep, pow_succ, ← div_div]
    exact abs_blockStep_le hS
      (f := fun p ↦ (softStep κ)^[J] f p - (softStep κ)^[J] g p) ih k hk

/-- **Two consecutive rungs.** `|softStep κ f - f| ≤ M` gives
    `|(softStep κ)^[J + 1] f - (softStep κ)^[J] f| ≤ M / 4 ^ J`. -/
theorem abs_iterate_succ_sub_le {S : Set (ι → ℝ)} (hS : AliasClosed S) (κ : ℝ)
    {f : (ι → ℝ) → ℝ} {M : ℝ} (h : ∀ k ∈ S, |softStep κ f k - f k| ≤ M) (J : ℕ) :
    ∀ k ∈ S, |(softStep κ)^[J + 1] f k - (softStep κ)^[J] f k| ≤ M / 4 ^ J := by
  intro k hk
  have e : (softStep κ)^[J + 1] f = (softStep κ)^[J] (softStep κ f) :=
    Function.iterate_succ_apply (softStep κ) J f
  rw [e]
  exact abs_iterate_sub_iterate_le hS κ h J k hk

/-! ## Section 5. One block step of the covariance of the lattice Laplacian -/

theorem blockStep_latticeCov (k : ι → ℝ) :
    blockStep latticeCov k =
      1 / 16 * ∑ l : ι → Bool, wP (fun μ ↦ sq4 (k μ)) l / wN (fun μ ↦ sq4 (k μ)) l := by
  have h : ∀ l : ι → Bool, aliasWeight k l * latticeCov (halfMom k l) =
      1 / 4 * (wP (fun μ ↦ sq4 (k μ)) l / wN (fun μ ↦ sq4 (k μ)) l) := by
    intro l
    unfold latticeCov
    rw [aliasWeight_eq, lapSymbol_halfMom]
    ring
  unfold blockStep
  rw [Finset.sum_congr rfl fun l _ ↦ h l, ← Finset.mul_sum]
  ring

/-- **One block step of the lattice covariance.** At every momentum where the symbol is not
    zero: `-(3/16) ≤ blockStep latticeCov k - latticeCov k ≤ 1/8`. -/
theorem blockStep_latticeCov_sub_bounds {k : ι → ℝ} (hk : lapSymbol k ≠ 0) :
    -(3 / 16) ≤ blockStep latticeCov k - latticeCov k ∧
      blockStep latticeCov k - latticeCov k ≤ 1 / 8 := by
  have hV := sum_sq4_pos hk
  obtain ⟨hlo, hhi⟩ := alias_mean_bounds (s := fun μ ↦ sq4 (k μ))
    (fun μ ↦ sq4_nonneg (k μ)) (fun μ ↦ sq4_le_one (k μ)) hV
  have hcov : latticeCov k = 1 / 16 * (∑ μ, sq4 (k μ) * (1 - sq4 (k μ)))⁻¹ := by
    unfold latticeCov
    rw [lapSymbol_eq, mul_inv]
    norm_num
  rw [blockStep_latticeCov, hcov]
  constructor <;> linarith

theorem abs_blockStep_latticeCov_sub_le {k : ι → ℝ} (hk : lapSymbol k ≠ 0) :
    |blockStep latticeCov k - latticeCov k| ≤ 3 / 16 := by
  obtain ⟨h1, h2⟩ := blockStep_latticeCov_sub_bounds hk
  rw [abs_le]
  constructor <;> linarith

theorem abs_softStep_latticeCov_sub_le (κ : ℝ) {k : ι → ℝ} (hk : lapSymbol k ≠ 0) :
    |softStep κ latticeCov k - latticeCov k| ≤ 3 / 16 + |κ| := by
  obtain ⟨h1, h2⟩ := blockStep_latticeCov_sub_bounds hk
  unfold softStep
  rw [abs_le]
  constructor <;> linarith [neg_abs_le κ, le_abs_self κ]

/-- **Two consecutive rungs of the lattice covariance.** -/
theorem abs_iterate_succ_latticeCov_sub_le (κ : ℝ) (J : ℕ) {k : ι → ℝ}
    (hk : lapSymbol k ≠ 0) :
    |(softStep κ)^[J + 1] latticeCov k - (softStep κ)^[J] latticeCov k| ≤
      (3 / 16 + |κ|) / 4 ^ J :=
  abs_iterate_succ_sub_le aliasClosed_regularMomenta κ
    (fun _ hp ↦ abs_softStep_latticeCov_sub_le κ hp) J k hk

/-! ## Section 6. The limit: the fixed-point form -/

/-- The fixed-point form: the limit of the block averages of the lattice covariance. -/
def fixedPointCov (κ : ℝ) (k : ι → ℝ) : ℝ :=
  limUnder atTop fun J : ℕ ↦ (softStep κ)^[J] latticeCov k

theorem dist_iterate_latticeCov_le (κ : ℝ) {k : ι → ℝ} (hk : lapSymbol k ≠ 0) (J : ℕ) :
    dist ((softStep κ)^[J] latticeCov k) ((softStep κ)^[J + 1] latticeCov k) ≤
      (3 / 16 + |κ|) * (1 / 4) ^ J := by
  rw [Real.dist_eq, abs_sub_comm, mul_quarter_pow]
  exact abs_iterate_succ_latticeCov_sub_le κ J hk

theorem cauchySeq_iterate_latticeCov (κ : ℝ) {k : ι → ℝ} (hk : lapSymbol k ≠ 0) :
    CauchySeq fun J : ℕ ↦ (softStep κ)^[J] latticeCov k :=
  cauchySeq_of_le_geometric (1 / 4) (3 / 16 + |κ|) (by norm_num)
    (dist_iterate_latticeCov_le κ hk)

/-- The block averages of the lattice covariance converge. -/
theorem tendsto_iterate_latticeCov (κ : ℝ) {k : ι → ℝ} (hk : lapSymbol k ≠ 0) :
    Tendsto (fun J : ℕ ↦ (softStep κ)^[J] latticeCov k) atTop (𝓝 (fixedPointCov κ k)) :=
  (cauchySeq_iterate_latticeCov κ hk).tendsto_limUnder

/-- **The rate.** `|C J k - fixedPointCov κ k| ≤ (4/3) (3/16 + |κ|) / 4 ^ J`. -/
theorem abs_iterate_latticeCov_sub_fixedPointCov_le (κ : ℝ) (J : ℕ) {k : ι → ℝ}
    (hk : lapSymbol k ≠ 0) :
    |(softStep κ)^[J] latticeCov k - fixedPointCov κ k| ≤
      4 / 3 * (3 / 16 + |κ|) / 4 ^ J := by
  have h := dist_le_of_le_geometric_of_tendsto (1 / 4) (3 / 16 + |κ|) (by norm_num)
    (dist_iterate_latticeCov_le κ hk) (tendsto_iterate_latticeCov κ hk) J
  rw [Real.dist_eq] at h
  have e : (3 / 16 + |κ|) * (1 / 4) ^ J / (1 - 1 / 4) = 4 / 3 * (3 / 16 + |κ|) / 4 ^ J := by
    rw [mul_quarter_pow]
    ring
  rw [e] at h
  exact h

/-- **The rate for the sharp kernel.**
    `|blockStep^[J] latticeCov k - fixedPointCov 0 k| ≤ 1 / 4 ^ (J + 1)`. -/
theorem abs_blockStep_iterate_latticeCov_sub_le (J : ℕ) {k : ι → ℝ} (hk : lapSymbol k ≠ 0) :
    |blockStep^[J] latticeCov k - fixedPointCov 0 k| ≤ 1 / 4 ^ (J + 1) := by
  have h := abs_iterate_latticeCov_sub_fixedPointCov_le 0 J hk
  rw [softStep_zero, abs_zero, add_zero] at h
  have e : 4 / 3 * (3 / 16 : ℝ) / 4 ^ J = 1 / 4 ^ (J + 1) := by
    rw [pow_succ]
    ring
  rw [e] at h
  exact h

/-- **The limit is a fixed point of the step.** -/
theorem softStep_fixedPointCov (κ : ℝ) {k : ι → ℝ} (hk : lapSymbol k ≠ 0) :
    softStep κ (fixedPointCov κ) k = fixedPointCov κ k := by
  have h1 : Tendsto (fun J : ℕ ↦ softStep κ ((softStep κ)^[J] latticeCov) k) atTop
      (𝓝 (softStep κ (fixedPointCov κ) k)) := by
    have hsum : Tendsto (fun J : ℕ ↦ ∑ l : ι → Bool,
        aliasWeight k l * (softStep κ)^[J] latticeCov (halfMom k l)) atTop
        (𝓝 (∑ l : ι → Bool, aliasWeight k l * fixedPointCov κ (halfMom k l))) :=
      tendsto_finsetSum _ fun l _ ↦
        (tendsto_iterate_latticeCov κ (aliasClosed_regularMomenta k hk l)).const_mul
          (aliasWeight k l)
    exact (hsum.const_mul (1 / 4)).add_const κ
  have h2 : Tendsto (fun J : ℕ ↦ softStep κ ((softStep κ)^[J] latticeCov) k) atTop
      (𝓝 (fixedPointCov κ k)) := by
    have h := (tendsto_iterate_latticeCov κ hk).comp (tendsto_add_atTop_nat 1)
    refine h.congr fun J ↦ ?_
    exact congrFun (Function.iterate_succ_apply' (softStep κ) J latticeCov) k
  exact tendsto_nhds_unique h1 h2

/-- **Every covariance within a bounded distance of the lattice covariance has the same
    limit.** -/
theorem abs_iterate_sub_fixedPointCov_le (κ : ℝ) {g : (ι → ℝ) → ℝ} {M : ℝ}
    (hg : ∀ k, lapSymbol k ≠ 0 → |g k - latticeCov k| ≤ M) (J : ℕ) {k : ι → ℝ}
    (hk : lapSymbol k ≠ 0) :
    |(softStep κ)^[J] g k - fixedPointCov κ k| ≤
      (M + 4 / 3 * (3 / 16 + |κ|)) / 4 ^ J := by
  have h1 := abs_iterate_sub_iterate_le aliasClosed_regularMomenta κ (f := g)
    (g := latticeCov) (M := M) (fun p hp ↦ hg p hp) J k hk
  have h2 := abs_iterate_latticeCov_sub_fixedPointCov_le κ J hk
  have h3 : |(softStep κ)^[J] g k - fixedPointCov κ k| ≤
      |(softStep κ)^[J] g k - (softStep κ)^[J] latticeCov k| +
        |(softStep κ)^[J] latticeCov k - fixedPointCov κ k| := abs_sub_le _ _ _
  have e : (M + 4 / 3 * (3 / 16 + |κ|)) / 4 ^ J =
      M / 4 ^ J + 4 / 3 * (3 / 16 + |κ|) / 4 ^ J := by
    ring
  rw [e]
  linarith

/-- **The limit is the only fixed point within a bounded distance of the lattice
    covariance.** -/
theorem eq_fixedPointCov_of_fixed (κ : ℝ) {g : (ι → ℝ) → ℝ} {M : ℝ}
    (hg : ∀ k, lapSymbol k ≠ 0 → |g k - latticeCov k| ≤ M)
    (hfix : ∀ k, lapSymbol k ≠ 0 → softStep κ g k = g k) {k : ι → ℝ}
    (hk : lapSymbol k ≠ 0) : g k = fixedPointCov κ k := by
  have hit : ∀ J : ℕ, ∀ p, lapSymbol p ≠ 0 → (softStep κ)^[J] g p = g p := by
    intro J
    induction J with
    | zero =>
      intro p _
      rfl
    | succ J ih =>
      intro p hp
      have e : (softStep κ)^[J + 1] g p = softStep κ ((softStep κ)^[J] g) p :=
        congrFun (Function.iterate_succ_apply' (softStep κ) J g) p
      have e2 : softStep κ ((softStep κ)^[J] g) p = softStep κ g p :=
        congrArg (fun x ↦ x + κ) (blockStep_congr aliasClosed_regularMomenta ih p hp)
      rw [e, e2, hfix p hp]
  have hb : ∀ J : ℕ, |g k - fixedPointCov κ k| ≤
      (M + 4 / 3 * (3 / 16 + |κ|)) * (1 / 4 : ℝ) ^ J := fun J ↦ by
    have h := abs_iterate_sub_fixedPointCov_le κ hg J hk
    rw [hit J k hk] at h
    rw [mul_quarter_pow]
    exact h
  have hlim : Tendsto (fun J : ℕ ↦ (M + 4 / 3 * (3 / 16 + |κ|)) * (1 / 4 : ℝ) ^ J) atTop
      (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num : (1 / 4 : ℝ) < 1)).const_mul (M + 4 / 3 * (3 / 16 + |κ|))
    rwa [mul_zero] at h
  have hle : |g k - fixedPointCov κ k| ≤ 0 := ge_of_tendsto' hlim hb
  have h0 : g k - fixedPointCov κ k = 0 := abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
  linarith

end Aliases

/-! ## Section 7. Four dimensions -/

section FourDimensions

open Aperanton.SymanzikImprovedPropagator4D

/-- On `Fin 4` the symbol is the library's `latLaplacian4` at the spacing one. -/
theorem lapSymbol_eq_latLaplacian4 (k : Fin 4 → ℝ) : lapSymbol k = latLaplacian4 1 k := by
  unfold lapSymbol latLaplacian4
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  norm_num

theorem latticeCov_eq_inv_latLaplacian4 :
    (latticeCov : (Fin 4 → ℝ) → ℝ) = fun k ↦ (latLaplacian4 1 k)⁻¹ := by
  funext k
  unfold latticeCov
  rw [lapSymbol_eq_latLaplacian4]

/-- **The block averages of the lattice Laplacian of four dimensions.** At every momentum
    where `latLaplacian4 1` is not zero, with `C J = blockStep^[J] (latLaplacian4 1)⁻¹`:
    `|C (J + 1) k - C J k| ≤ (3/16) / 4 ^ J`, `|C J k - fixedPointCov 0 k| ≤ 1 / 4 ^ (J + 1)`,
    and `blockStep (fixedPointCov 0) k = fixedPointCov 0 k`. -/
theorem block_averages_of_latLaplacian4 (J : ℕ) {k : Fin 4 → ℝ}
    (hk : latLaplacian4 1 k ≠ 0) :
    |blockStep^[J + 1] (fun p ↦ (latLaplacian4 1 p)⁻¹) k -
        blockStep^[J] (fun p ↦ (latLaplacian4 1 p)⁻¹) k| ≤ 3 / 16 / 4 ^ J ∧
      |blockStep^[J] (fun p ↦ (latLaplacian4 1 p)⁻¹) k - fixedPointCov 0 k| ≤
        1 / 4 ^ (J + 1) ∧
      blockStep (fixedPointCov 0) k = fixedPointCov 0 k := by
  have hk' : lapSymbol k ≠ 0 := by
    rw [lapSymbol_eq_latLaplacian4]
    exact hk
  rw [← latticeCov_eq_inv_latLaplacian4]
  refine ⟨?_, abs_blockStep_iterate_latticeCov_sub_le J hk', ?_⟩
  · have h := abs_iterate_succ_latticeCov_sub_le 0 J hk'
    rw [softStep_zero, abs_zero, add_zero] at h
    exact h
  · have h := softStep_fixedPointCov 0 hk'
    rw [softStep_zero] at h
    exact h

end FourDimensions

end

end Aperanton.BlockAveragesOfTheLatticeLaplacianConvergeToTheFixedPointForm4D
