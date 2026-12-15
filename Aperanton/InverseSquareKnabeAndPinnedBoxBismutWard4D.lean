/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.EvenParityJacobianAndFirstCrossingWeld4D
import Aperanton.IntraBlockFibreWeld4D

/-!
# Inverse-Square Finite-Size Gap Criterion (`1 / m²`), Pinned-Box Positive Definiteness,
  and Finite-Volume `linkHaar4D` Bismut–Elworthy–Li Vector-Field Ward Identity (`IKBW1`–`IKBW4`)

Preregistration:
`DOCS/III-UNB-DRESSED-BLOCKED-STEP-AND-TWOLOOP-CROSSOVER-4D-PREREGISTRATION.md`, Section 91
(staked at `eb0b7a7ab1` strictly before any file of this module existed in `LEAN/`).

## What this file proves

1. **`IKBW1` (`tentTaper1D`, `tentTaper1D_moments_and_autocorr`,
   `inverseSquare_knabe_torus_gap_general`):**
   Answers `#337` Item 5(a) and `Reading Log §54.2` / `§54.8 (4)–(5)`: defines the zero-trigonometry
   1D discrete tent taper `tentTaper1D n k` on `[0, 2 n)` (`1 ≤ n`), proves exact rational moments
   `W₁ = n(n + 1)`, `C₀ = n(n + 1)(2n + 1) / 3`, Cauchy–Schwarz efficiency
   `W₁² / (2 n C₀) = (3 / 4)(2n + 2) / (2n + 1) > 3 / 4`, and exact 1-step autocorrelation defect
   `1 - C₁ / C₀ = 6 / ((2n + 1)(2n + 2))`. Proves the complete Lemm–Xiang Lemma 3.2 /
   Gosset–Mozgunov `1 / m²` inverse-square finite-size gap criterion on ANY real inner product
   space `E` (infinite-dimensional `L²(μ)` included, zero `ℂ^d` assumption!) for periodic `d`-torus
   local orthogonal projections `P_{x, α}` commuting at `ℓ^∞`-distance `> 1`.
2. **`IKBW2` (`heatBath4D_inverseSquare_threshold`, `heatBath4D_inverseSquare_box_criterion`,
   `gaussianDirichlet_inverseSquare_marginality_foil`):**
   Instantiates `IKBW1` directly at `d = 4, k_loc = 4` (explicit efficiency `81 / 256` and
   threshold `16384 / ((2n + 1)(2n + 2))`), proves directly on `Link4D (fun _ ↦ L)` (`5 ≤ L`) that
   links at `ℓ^∞`-distance `≥ 2` share zero lattice plaquettes (`r = 1` for 19-body 4D Wilson link
   heat-bath projections), proves `O(ξ)` box-side compression (versus Knabe's `O(ξ²)`) when
   `γ_box ≥ c / ξ²`, and proves the massless Gaussian Dirichlet-gap marginality foil
   `0 < 2 - 2 cos(π / (m + 2)) ≤ π² / (m + 2)² < heatBath4D_inverseSquare_threshold n`
   (`§54.2`, `§54.8 (3)`).
3. **`IKBW3` (`pinnedBox_posDef_of_reflection`, `su2_pinnedBox_twist_le_two_kappa`,
   `pinnedBox_twist_le_integral_meanCurrent`, `pinnedBox_so3_u1_foils_50_7`):**
   Formalizes `Reading Log §50.3 (c)–(d)`, `§50.7`, and `§54.3` (first-derivative current integral):
   reflection positivity `Z(v u⁻¹) = ⟨Ψ_u, Ψ_v⟩` implies positive definiteness and `|Z g| ≤ Z 1`;
   every nonnegative `SU(2)` spin-character sum `Z(θ) = ∑ c_m χ_{m/2}(θ)` satisfies
   `-(Z''(0) / Z(0)) = (4 / 3) ∑ (m(m + 2) / 4) p_m =: κ` and
   `1 - Z(π) / Z(0) = 2 ∑_{Odd m} p_m ≤ 2 κ` (sharp at `j = 1/2`); proves
   `1 - Z(π) / Z(0) ≤ ∫₀^π |meanCurrent θ| dθ`; and proves `SO(3)` / `U(1)` foil separations.
4. **`IKBW4` (`linkHaar4D_bismut_vectorField_ward_ibp`,
   `bismut_cauchySchwarz_variance_lower_and_gaussian_attainment`,
   `seagull_contact_lossy_obstruction_54_3`, `ikbw_candor_fence_4D`):**
   Answers `#337` Item 5(b) (`Reading Log §54.3`, `§54.8 (2)`, `Pass 109`): proves the exact
   finite-volume configuration-dependent Bismut–Elworthy–Li vector-field Ward identity
   `Cov_μ(J, D_V S - div V) = E_μ[D_V J]` directly on `linkHaar4D G N` (any compact topological
   group `G`, any 4D torus `N`); derives the Cauchy–Schwarz variance bound and proves exact
   non-symmetry Gaussian attainment (`J(y) = (1/2) a y²`, `V(y) = y`, `§54.8 (2)`); proves the
   quantitative `O(β N²)` seagull-loss obstruction (`§54.3`); and bundles the Law 51 candor fence.

## Attribution & Candor (`W = 0` on classical tools)

Discrete tent tapers, Lemm–Xiang / Gosset–Mozgunov quadratic-form algebra, positive-definite class
functions, finite-volume Haar integration by parts, and Cauchy–Schwarz carry `W = 0`.

## The hypotheses of the closing theorems

* `IKBW1`–`IKBW2` conclude the gap of the periodic box from the gap `γ_box` of the box of the
  side `2 n`, taken as a hypothesis on translation-balanced states, whenever
  `heatBath4D_inverseSquare_threshold n < γ_box`; a box side of the order of `ξ` suffices where
  `γ_box ≥ c / ξ²`.
* `IKBW3` takes a nonnegative sum `Z` of `SU(2)` spin characters and concludes
  `1 - Z(π) / Z(0) ≤ 2 κ`, with `κ = -(Z''(0) / Z(0))` the stiffness of that sum.
* `IKBW4` holds for every compact topological group `G` and every 4D torus `N`;
  `seagull_contact_lossy_obstruction_54_3` bounds `ε` by `2 B / (c N²)` under its stated
  inequalities.
-/

set_option autoImplicit false

namespace Aperanton.InverseSquareKnabeAndPinnedBoxBismutWard4D

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.EvenParityJacobianAndFirstCrossingWeld4D
open Aperanton.AllTwentySimpleFamiliesComplete4D

noncomputable section

/-! ## Section 1 (`IKBW1`): Zero-Trig Tent Taper & General Infinite-Dimensional `1/m²` Criterion -/

/-- Exact 1D discrete tent taper on `{0, ..., 2 n - 1}` (`m = 2 n`, extended by `0` outside):
    `t_n(k) = min (k + 1) (2 n - k)` for `0 ≤ k < 2 n` and `0` otherwise. -/
def tentTaper1D (n : ℕ) (k : ℤ) : ℝ :=
  if 0 ≤ k ∧ k < (2 * n : ℤ) then (min (k + 1) ((2 * n : ℤ) - k) : ℝ) else 0

private lemma tentTaper1D_nonneg (n : ℕ) (k : ℤ) : 0 ≤ tentTaper1D n k := by
  unfold tentTaper1D
  split_ifs with h
  · exact le_min (by exact_mod_cast (by omega : (0 : ℤ) ≤ k + 1))
      (by exact_mod_cast (by omega : (0 : ℤ) ≤ (2 * n : ℤ) - k))
  · exact le_rfl

private lemma tentTaper1D_of_lt_zero (n : ℕ) {k : ℤ} (hk : k < 0) :
    tentTaper1D n k = 0 := by
  unfold tentTaper1D
  rw [ite_eq_right (by omega)]

private lemma tentTaper1D_of_ge (n : ℕ) {k : ℤ} (hk : (2 * n : ℤ) ≤ k) :
    tentTaper1D n k = 0 := by
  unfold tentTaper1D
  rw [ite_eq_right (by omega)]

private lemma tentTaper1D_left (n : ℕ) {k : ℤ} (hk0 : 0 ≤ k) (hkn : k < (n : ℤ)) :
    tentTaper1D n k = (k : ℝ) + 1 := by
  unfold tentTaper1D
  rw [ite_eq_left (by omega)]
  have hle : (k : ℝ) + 1 ≤ ((2 * n : ℤ) : ℝ) - (k : ℝ) := by
    have : k + 1 ≤ (2 * n : ℤ) - k := by omega
    exact_mod_cast this
  simpa using min_eq_left hle

private lemma tentTaper1D_right (n : ℕ) {k : ℤ} (hkn : (n : ℤ) ≤ k) (hk2 : k < (2 * n : ℤ)) :
    tentTaper1D n k = ((2 * n : ℤ) : ℝ) - (k : ℝ) := by
  unfold tentTaper1D
  rw [ite_eq_left (by omega)]
  have hle : ((2 * n : ℤ) : ℝ) - (k : ℝ) ≤ (k : ℝ) + 1 := by
    have : (2 * n : ℤ) - k ≤ k + 1 := by omega
    exact_mod_cast this
  simpa using min_eq_right hle

private lemma sum_range_succ_real_ikbw (n : ℕ) :
    ∑ j ∈ Finset.range n, ((j : ℝ) + 1) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring

private lemma sum_range_sq_succ_real_ikbw (n : ℕ) :
    ∑ j ∈ Finset.range n, ((j : ℝ) + 1) ^ 2 =
      (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) / 6 := by
  induction n with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring

private lemma tentTaper1D_sum_Ico_eq_ikbw (n : ℕ) (f : ℝ → ℝ) :
    ∑ k ∈ Finset.Ico (0 : ℤ) (2 * n), f (tentTaper1D n k) =
      2 * ∑ j ∈ Finset.range n, f ((j : ℝ) + 1) := by
  have hsplit : Finset.Ico (0 : ℤ) (2 * n) =
      Finset.Ico (0 : ℤ) (n : ℤ) ∪ Finset.Ico (n : ℤ) (2 * n) := by
    ext k
    simp only [Finset.mem_Ico, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Ico (0 : ℤ) (n : ℤ)) (Finset.Ico (n : ℤ) (2 * n)) := by
    rw [Finset.disjoint_left]
    intro k h1 h2
    simp only [Finset.mem_Ico] at h1 h2
    omega
  rw [hsplit, Finset.sum_union hdisj]
  have hL : ∑ k ∈ Finset.Ico (0 : ℤ) (n : ℤ), f (tentTaper1D n k) =
      ∑ j ∈ Finset.range n, f ((j : ℝ) + 1) := by
    symm
    refine Finset.sum_bij (fun j _ ↦ (j : ℤ)) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_range] at hj
      rw [Finset.mem_Ico]
      omega
    · intro j₁ _ j₂ _ h
      exact Int.ofNat.inj h
    · intro k hk
      rw [Finset.mem_Ico] at hk
      refine ⟨k.toNat, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j hj
      rw [Finset.mem_range] at hj
      rw [tentTaper1D_left n (by omega) (by omega)]
      simp
  have hR : ∑ k ∈ Finset.Ico (n : ℤ) (2 * n), f (tentTaper1D n k) =
      ∑ j ∈ Finset.range n, f ((j : ℝ) + 1) := by
    symm
    refine Finset.sum_bij (fun j _ ↦ (2 * n : ℤ) - 1 - (j : ℤ)) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_range] at hj
      rw [Finset.mem_Ico]
      omega
    · intro j₁ _ j₂ _ h
      omega
    · intro k hk
      rw [Finset.mem_Ico] at hk
      refine ⟨((2 * n : ℤ) - 1 - k).toNat, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j hj
      rw [Finset.mem_range] at hj
      rw [tentTaper1D_right n (by omega) (by omega)]
      congr 1
      push_cast
      ring
  rw [hL, hR]
  ring

private lemma tentTaper1D_diff1_sq_sum_ikbw {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Ico (-1 : ℤ) (2 * n), (tentTaper1D n (k + 1) - tentTaper1D n k) ^ 2 =
      (2 * n : ℝ) := by
  have hpt : ∀ k ∈ Finset.Ico (-1 : ℤ) (2 * n),
      (tentTaper1D n (k + 1) - tentTaper1D n k) ^ 2 =
        if k = (n : ℤ) - 1 then (0 : ℝ) else 1 := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    by_cases hmid : k = (n : ℤ) - 1
    · rw [ite_eq_left hmid, hmid]
      have h1 : tentTaper1D n ((n : ℤ) - 1 + 1) = (n : ℝ) := by
        rw [tentTaper1D_right n (by omega) (by omega)]
        push_cast; ring
      have h2 : tentTaper1D n ((n : ℤ) - 1) = (n : ℝ) := by
        rw [tentTaper1D_left n (by omega) (by omega)]
        push_cast; ring
      rw [h1, h2, sub_self, zero_pow two_ne_zero]
    · rw [ite_eq_right hmid]
      by_cases hneg : k = -1
      · subst hneg
        have h1 : tentTaper1D n ((-1 : ℤ) + 1) = 1 := by
          rw [tentTaper1D_left n (by omega) (by omega)]
          norm_num
        have h2 : tentTaper1D n (-1 : ℤ) = 0 := tentTaper1D_of_lt_zero n (by omega)
        rw [h1, h2]; norm_num
      · by_cases hlt : k < (n : ℤ) - 1
        · have h1 : tentTaper1D n (k + 1) = (k : ℝ) + 2 := by
            rw [tentTaper1D_left n (by omega) (by omega)]
            push_cast; ring
          have h2 : tentTaper1D n k = (k : ℝ) + 1 :=
            tentTaper1D_left n (by omega) (by omega)
          rw [h1, h2]; ring
        · by_cases htop : k = (2 * n : ℤ) - 1
          · subst htop
            have h1 : tentTaper1D n ((2 * n : ℤ) - 1 + 1) = 0 :=
              tentTaper1D_of_ge n (by omega)
            have h2 : tentTaper1D n ((2 * n : ℤ) - 1) = 1 := by
              rw [tentTaper1D_right n (by omega) (by omega)]
              push_cast; ring
            rw [h1, h2]; norm_num
          · have h1 : tentTaper1D n (k + 1) = ((2 * n : ℤ) : ℝ) - (k : ℝ) - 1 := by
              rw [tentTaper1D_right n (by omega) (by omega)]
              push_cast; ring
            have h2 : tentTaper1D n k = ((2 * n : ℤ) : ℝ) - (k : ℝ) :=
              tentTaper1D_right n (by omega) (by omega)
            rw [h1, h2]; ring
  rw [Finset.sum_congr rfl hpt]
  have hmem : (n : ℤ) - 1 ∈ Finset.Ico (-1 : ℤ) (2 * n) := by
    rw [Finset.mem_Ico]; omega
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hfilt : (Finset.Ico (-1 : ℤ) (2 * n)).filter (fun k ↦ ¬ k = (n : ℤ) - 1) =
      (Finset.Ico (-1 : ℤ) (2 * n)).erase ((n : ℤ) - 1) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_erase, and_comm]
  rw [hfilt, Finset.card_erase_of_mem hmem, Int.card_Ico]
  have hcard : ((2 * n : ℤ) - (-1 : ℤ)).toNat - 1 = 2 * n := by omega
  rw [hcard]
  push_cast
  ring

/-- **`IKBW1a` (`tentTaper1D_moments_and_autocorr`):**
    Exact zero-trigonometry rational moments and autocorrelation of `tentTaper1D n` (`1 ≤ n`):
    1. `W₁ = n (n + 1)` and `C₀ = n (n + 1) (2 n + 1) / 3 > 0`;
    2. Cauchy–Schwarz efficiency `W₁² / ((2 n) * C₀) = (3 / 4) * (2 n + 2) / (2 n + 1) > 3 / 4`;
    3. Exact 1-step autocorrelation defect `C₀ - C₁ = n` and
       `1 - C₁ / C₀ = 6 / ((2 n + 1) (2 n + 2))` (and `C_{-1} = C₁`). -/
theorem tentTaper1D_moments_and_autocorr {n : ℕ} (hn : 1 ≤ n) :
    let W₁ : ℝ := ∑ k ∈ Finset.Ico (0 : ℤ) (2 * n), tentTaper1D n k
    let C₀ : ℝ := ∑ k ∈ Finset.Ico (0 : ℤ) (2 * n), (tentTaper1D n k) ^ 2
    let C₁ : ℝ := ∑ k ∈ Finset.Ico (0 : ℤ) (2 * n), tentTaper1D n k * tentTaper1D n (k + 1)
    let Cm1 : ℝ := ∑ k ∈ Finset.Ico (0 : ℤ) (2 * n), tentTaper1D n k * tentTaper1D n (k - 1)
    W₁ = (n : ℝ) * ((n : ℝ) + 1) ∧
    C₀ = (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) / 3 ∧
    0 < C₀ ∧
    W₁ ^ 2 / ((2 * (n : ℝ)) * C₀) =
      (3 / 4 : ℝ) * (2 * (n : ℝ) + 2) / (2 * (n : ℝ) + 1) ∧
    (3 / 4 : ℝ) < W₁ ^ 2 / ((2 * (n : ℝ)) * C₀) ∧
    C₀ - C₁ = (n : ℝ) ∧
    Cm1 = C₁ ∧
    1 - C₁ / C₀ = 6 / ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 2)) := by
  dsimp only
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hW : ∑ k ∈ Finset.Ico (0 : ℤ) (2 * n), tentTaper1D n k = (n : ℝ) * ((n : ℝ) + 1) := by
    have hid := tentTaper1D_sum_Ico_eq_ikbw n id
    simp only [id_eq] at hid
    rw [hid, sum_range_succ_real_ikbw]
    ring
  have hC0 : ∑ k ∈ Finset.Ico (0 : ℤ) (2 * n), (tentTaper1D n k) ^ 2 =
      (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) / 3 := by
    rw [tentTaper1D_sum_Ico_eq_ikbw n (fun x ↦ x ^ 2), sum_range_sq_succ_real_ikbw]
    ring
  have hC0_pos : 0 < ∑ k ∈ Finset.Ico (0 : ℤ) (2 * n), (tentTaper1D n k) ^ 2 := by
    rw [hC0]; positivity
  have heff :
      (∑ k ∈ Finset.Ico (0 : ℤ) (2 * n), tentTaper1D n k) ^ 2 /
        ((2 * (n : ℝ)) * ∑ k ∈ Finset.Ico (0 : ℤ) (2 * n), (tentTaper1D n k) ^ 2) =
      (3 / 4 : ℝ) * (2 * (n : ℝ) + 2) / (2 * (n : ℝ) + 1) := by
    rw [hW, hC0]
    have h1 : (n : ℝ) ≠ 0 := hn_pos.ne'
    have h2 : (n : ℝ) + 1 ≠ 0 := by linarith
    have h3 : 2 * (n : ℝ) + 1 ≠ 0 := by linarith
    field_simp [h1, h2, h3]
    ring
  have heff_gt : (3 / 4 : ℝ) <
      (∑ k ∈ Finset.Ico (0 : ℤ) (2 * n), tentTaper1D n k) ^ 2 /
        ((2 * (n : ℝ)) * ∑ k ∈ Finset.Ico (0 : ℤ) (2 * n), (tentTaper1D n k) ^ 2) := by
    rw [heff]
    have hden : 0 < 2 * (n : ℝ) + 1 := by linarith
    rw [lt_div_iff₀ hden]
    linarith
  have hshift_sq : ∑ k ∈ Finset.Ico (-1 : ℤ) (2 * n), (tentTaper1D n (k + 1)) ^ 2 =
      ∑ k ∈ Finset.Ico (0 : ℤ) (2 * n), (tentTaper1D n k) ^ 2 := by
    have hbij : ∑ k ∈ Finset.Ico (-1 : ℤ) (2 * n), (tentTaper1D n (k + 1)) ^ 2 =
        ∑ j ∈ Finset.Ico (0 : ℤ) ((2 * n : ℤ) + 1), (tentTaper1D n j) ^ 2 := by
      refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro k hk; rw [Finset.mem_Ico] at hk ⊢; omega
      · intro k₁ _ k₂ _ h; omega
      · intro j hj
        rw [Finset.mem_Ico] at hj
        exact ⟨j - 1, Finset.mem_Ico.mpr (by omega), by omega⟩
    rw [hbij]
    have hsplit : Finset.Ico (0 : ℤ) ((2 * n : ℤ) + 1) =
        insert (2 * n : ℤ) (Finset.Ico (0 : ℤ) (2 * n)) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp [Finset.mem_Ico]),
      tentTaper1D_of_ge n le_rfl, zero_pow two_ne_zero, zero_add]
  have hbase_sq : ∑ k ∈ Finset.Ico (-1 : ℤ) (2 * n), (tentTaper1D n k) ^ 2 =
      ∑ k ∈ Finset.Ico (0 : ℤ) (2 * n), (tentTaper1D n k) ^ 2 := by
    have hsplit : Finset.Ico (-1 : ℤ) (2 * n) =
        insert (-1 : ℤ) (Finset.Ico (0 : ℤ) (2 * n)) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp [Finset.mem_Ico]),
      tentTaper1D_of_lt_zero n (by omega), zero_pow two_ne_zero, zero_add]
  have hcross_ext : ∑ k ∈ Finset.Ico (-1 : ℤ) (2 * n),
        tentTaper1D n k * tentTaper1D n (k + 1) =
      ∑ k ∈ Finset.Ico (0 : ℤ) (2 * n), tentTaper1D n k * tentTaper1D n (k + 1) := by
    have hsplit : Finset.Ico (-1 : ℤ) (2 * n) =
        insert (-1 : ℤ) (Finset.Ico (0 : ℤ) (2 * n)) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp [Finset.mem_Ico]),
      tentTaper1D_of_lt_zero n (by omega), zero_mul, zero_add]
  have hdiff :
      (∑ k ∈ Finset.Ico (0 : ℤ) (2 * n), (tentTaper1D n k) ^ 2) -
        (∑ k ∈ Finset.Ico (0 : ℤ) (2 * n), tentTaper1D n k * tentTaper1D n (k + 1)) = (n : ℝ) := by
    have hexp : ∑ k ∈ Finset.Ico (-1 : ℤ) (2 * n),
        (tentTaper1D n (k + 1) - tentTaper1D n k) ^ 2 =
        (∑ k ∈ Finset.Ico (-1 : ℤ) (2 * n), (tentTaper1D n (k + 1)) ^ 2) +
          (∑ k ∈ Finset.Ico (-1 : ℤ) (2 * n), (tentTaper1D n k) ^ 2) -
          2 * (∑ k ∈ Finset.Ico (-1 : ℤ) (2 * n), tentTaper1D n k * tentTaper1D n (k + 1)) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun _ _ ↦ by ring
    have hsum := tentTaper1D_diff1_sq_sum_ikbw hn
    rw [hshift_sq, hbase_sq, hcross_ext] at hexp
    linarith
  have hsym : ∑ k ∈ Finset.Ico (0 : ℤ) (2 * n), tentTaper1D n k * tentTaper1D n (k - 1) =
      ∑ k ∈ Finset.Ico (0 : ℤ) (2 * n), tentTaper1D n k * tentTaper1D n (k + 1) := by
    have hL : ∑ k ∈ Finset.Ico (0 : ℤ) (2 * n), tentTaper1D n k * tentTaper1D n (k - 1) =
        ∑ k ∈ Finset.Ico (1 : ℤ) (2 * n), tentTaper1D n k * tentTaper1D n (k - 1) := by
      have hsplit : Finset.Ico (0 : ℤ) (2 * n) =
          insert (0 : ℤ) (Finset.Ico (1 : ℤ) (2 * n)) := by
        ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp [Finset.mem_Ico]),
        show (0 : ℤ) - 1 = -1 by rfl, tentTaper1D_of_lt_zero n (k := -1) (by omega), mul_zero,
        zero_add]
    have hR : ∑ k ∈ Finset.Ico (0 : ℤ) (2 * n), tentTaper1D n k * tentTaper1D n (k + 1) =
        ∑ k ∈ Finset.Ico (0 : ℤ) ((2 * n : ℤ) - 1), tentTaper1D n k * tentTaper1D n (k + 1) := by
      have hsplit : Finset.Ico (0 : ℤ) (2 * n) =
          insert ((2 * n : ℤ) - 1) (Finset.Ico (0 : ℤ) ((2 * n : ℤ) - 1)) := by
        ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp [Finset.mem_Ico]),
        show ((2 * n : ℤ) - 1) + 1 = (2 * n : ℤ) by omega,
        tentTaper1D_of_ge n le_rfl, mul_zero, zero_add]
    rw [hL, hR]
    refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Ico] at hk ⊢; omega
    · intro k₁ _ k₂ _ h; omega
    · intro j hj; rw [Finset.mem_Ico] at hj; exact ⟨j + 1, Finset.mem_Ico.mpr (by omega), by omega⟩
    · intro k _
      have h1 : k - 1 + 1 = k := by omega
      rw [h1, mul_comm]
  have hrat :
      1 - (∑ k ∈ Finset.Ico (0 : ℤ) (2 * n), tentTaper1D n k * tentTaper1D n (k + 1)) /
          (∑ k ∈ Finset.Ico (0 : ℤ) (2 * n), (tentTaper1D n k) ^ 2) =
        6 / ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 2)) := by
    have hC0_ne : (∑ k ∈ Finset.Ico (0 : ℤ) (2 * n), (tentTaper1D n k) ^ 2) ≠ 0 := hC0_pos.ne'
    rw [one_sub_div hC0_ne, hdiff, hC0]
    have h1 : (n : ℝ) ≠ 0 := hn_pos.ne'
    have h2 : (n : ℝ) + 1 ≠ 0 := by linarith
    have h3 : 2 * (n : ℝ) + 1 ≠ 0 := by linarith
    have h4 : 2 * (n : ℝ) + 2 ≠ 0 := by linarith
    field_simp [h1, h2, h3, h4]
    ring
  exact ⟨hW, hC0, hC0_pos, heff, heff_gt, hdiff, hsym, hrat⟩

private lemma zmod_fin_cast_inj_ikbw {L m : ℕ} [NeZero L] (hm : m < L) :
    Function.Injective (fun u : Fin m ↦ ((u.val : ℕ) : ZMod L)) := by
  intro u v huv
  have h1 : u.val % L = v.val % L := (ZMod.natCast_eq_natCast_iff' u.val v.val L).mp huv
  rw [Nat.mod_eq_of_lt (lt_trans u.isLt hm), Nat.mod_eq_of_lt (lt_trans v.isLt hm)] at h1
  exact Fin.ext h1

private lemma zmod_diff_eq_zero_iff_ikbw {L m : ℕ} [NeZero L] (hm : m < L) (u v : Fin m) :
    ((v.val : ℕ) : ZMod L) - ((u.val : ℕ) : ZMod L) = 0 ↔ v = u := by
  rw [sub_eq_zero]
  exact ⟨fun h ↦ zmod_fin_cast_inj_ikbw hm h, fun h ↦ by rw [h]⟩

private lemma zmod_diff_eq_one_iff_ikbw {L m : ℕ} [NeZero L] (hm : 2 * m + 2 ≤ L) (u v : Fin m) :
    ((v.val : ℕ) : ZMod L) - ((u.val : ℕ) : ZMod L) = 1 ↔ v.val = u.val + 1 := by
  constructor
  · intro h
    have hadd : ((v.val : ℕ) : ZMod L) = ((u.val + 1 : ℕ) : ZMod L) := by
      push_cast; exact eq_add_of_sub_eq' h
    have hmod := (ZMod.natCast_eq_natCast_iff' v.val (u.val + 1) L).mp hadd
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
    exact hmod
  · intro h
    rw [h]
    push_cast
    ring

private lemma zmod_diff_eq_neg_one_iff_ikbw {L m : ℕ} [NeZero L] (hm : 2 * m + 2 ≤ L)
    (u v : Fin m) :
    ((v.val : ℕ) : ZMod L) - ((u.val : ℕ) : ZMod L) = -1 ↔ u.val = v.val + 1 := by
  have hswap : ((v.val : ℕ) : ZMod L) - ((u.val : ℕ) : ZMod L) = -1 ↔
      ((u.val : ℕ) : ZMod L) - ((v.val : ℕ) : ZMod L) = 1 := by
    constructor <;> intro h <;> linear_combination -h
  rw [hswap, zmod_diff_eq_one_iff_ikbw hm v u]

private lemma one_sub_pow_le_mul_ikbw {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (k : ℕ) :
    1 - (1 - ρ) ^ k ≤ (k : ℝ) * ρ := by
  induction k with
  | zero => simp
  | succ m ih =>
      have h1 : 0 ≤ 1 - ρ := by linarith
      have hle : (1 - ρ) ^ m ≤ 1 := pow_le_one₀ h1 (by linarith)
      rw [pow_succ]
      push_cast
      nlinarith

private lemma sum_indicator_unitBox_ikbw (d : ℕ) {L : ℕ} [NeZero L] (hL : 3 ≤ L) :
    let unitBox : Finset (Fin d → ZMod L) :=
      Fintype.piFinset fun _ : Fin d ↦ ({-1, 0, 1} : Finset (ZMod L))
    (∑ δ ∈ unitBox, ((Finset.univ.filter fun μ : Fin d ↦ δ μ ≠ 0).card : ℝ)) =
      (d : ℝ) * (2 * (3 : ℝ) ^ (d - 1)) := by
  dsimp only
  have h01 : (0 : ZMod L) ≠ 1 := by
    intro h
    have h' : 0 % L = 1 % L := (ZMod.natCast_eq_natCast_iff' 0 1 L).mp (by simpa using h)
    rw [Nat.zero_mod, Nat.mod_eq_of_lt (by omega)] at h'
    omega
  have hm10 : (-1 : ZMod L) ≠ 0 := by
    intro h
    have : (1 : ZMod L) = 0 := by linear_combination -h
    exact h01 this.symm
  have hm11 : (-1 : ZMod L) ≠ (1 : ZMod L) := by
    intro h
    have h2 : ((2 : ℕ) : ZMod L) = ((0 : ℕ) : ZMod L) := by
      push_cast; linear_combination -h
    have hmod := (ZMod.natCast_eq_natCast_iff' 2 0 L).mp h2
    rw [Nat.zero_mod, Nat.mod_eq_of_lt (by omega)] at hmod
    omega
  have hcard3 : ({-1, 0, 1} : Finset (ZMod L)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [h01]
    · simp [hm10, hm11]
  have hsum_swap :
      (∑ δ ∈ Fintype.piFinset (fun _ : Fin d ↦ ({-1, 0, 1} : Finset (ZMod L))),
        ((Finset.univ.filter fun μ : Fin d ↦ δ μ ≠ 0).card : ℝ)) =
      ∑ μ : Fin d, ∑ δ ∈ Fintype.piFinset (fun _ : Fin d ↦ ({-1, 0, 1} : Finset (ZMod L))),
        (if δ μ ≠ 0 then (1 : ℝ) else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun δ _ ↦ ?_
    rw [Finset.sum_boole]
  rw [hsum_swap]
  have hcoord : ∀ μ₀ : Fin d,
      (∑ δ ∈ Fintype.piFinset (fun _ : Fin d ↦ ({-1, 0, 1} : Finset (ZMod L))),
        (if δ μ₀ ≠ 0 then (1 : ℝ) else 0)) = 2 * (3 : ℝ) ^ (d - 1) := by
    intro μ₀
    let S : Fin d → Finset (ZMod L) := fun μ ↦
      if μ = μ₀ then ({-1, 1} : Finset (ZMod L)) else ({-1, 0, 1} : Finset (ZMod L))
    have hfilt : (Fintype.piFinset (fun _ : Fin d ↦ ({-1, 0, 1} : Finset (ZMod L)))).filter
        (fun δ ↦ δ μ₀ ≠ 0) = Fintype.piFinset S := by
      ext δ
      simp only [Finset.mem_filter, Fintype.mem_piFinset, S]
      constructor
      · rintro ⟨hmem, hne⟩ μ
        by_cases hμ : μ = μ₀
        · subst hμ
          rw [ite_eq_left rfl]
          have hm := hmem μ
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
          rcases hm with h | h | h
          · exact Or.inl h
          · exact absurd h hne
          · exact Or.inr h
        · rw [ite_eq_right hμ]; exact hmem μ
      · intro hS
        refine ⟨fun μ ↦ ?_, ?_⟩
        · have hm := hS μ
          by_cases hμ : μ = μ₀
          · rw [ite_eq_left hμ] at hm
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
            rcases hm with h | h
            · exact Or.inl h
            · exact Or.inr (Or.inr h)
          · rwa [ite_eq_right hμ] at hm
        · have hm := hS μ₀
          rw [ite_eq_left rfl] at hm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h
          · rwa [h]
          · rw [h]; exact h01.symm
    rw [Finset.sum_boole, hfilt, Fintype.card_piFinset]
    have hprod_S : (∏ μ : Fin d, (S μ).card) = 2 * 3 ^ (d - 1) := by
      have hcard2 : ({-1, 1} : Finset (ZMod L)).card = 2 := by
        rw [Finset.card_insert_of_notMem, Finset.card_singleton]
        simp [hm11]
      rw [← Finset.mul_prod_erase Finset.univ (fun μ ↦ (S μ).card) (Finset.mem_univ μ₀)]
      have hμ0 : (S μ₀).card = 2 := by simp [S, hcard2]
      have hrest : ∏ μ ∈ Finset.univ.erase μ₀, (S μ).card = 3 ^ (d - 1) := by
        have heq : ∀ μ ∈ Finset.univ.erase μ₀, (S μ).card = 3 := fun μ hμ ↦ by
          have hne : μ ≠ μ₀ := (Finset.mem_erase.mp hμ).1
          simp [S, hne, hcard3]
        rw [Finset.prod_congr rfl heq, Finset.prod_const,
          Finset.card_erase_of_mem (Finset.mem_univ μ₀),
          Finset.card_univ, Fintype.card_fin]
      rw [hμ0, hrest]
    rw [hprod_S]
    push_cast
    ring
  simp_rw [hcoord]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **`IKBW1b` (`inverseSquare_knabe_torus_gap_general`):**
    Complete infinite-dimensional Lemm–Xiang / Gosset–Mozgunov `1 / m²` inverse-square finite-size
    gap criterion (`Reading Log §54.2`, `§54.8 (4)–(5)`): on ANY real inner product space `E`
    (no finite-dimensionality / `ℂ^d` assumption — applies directly to `L²(Link4D N → G, μ)`!),
    ANY dimension `d ≥ 1`, ANY periodic torus side `L ≥ 4 n + 2` (`1 ≤ n`), and ANY family of
    `k_loc` symmetric idempotent projections `P x α` per site commuting whenever
    `∃ μ, y μ - x μ ∉ {-1, 0, 1}`:
    for every translation-balanced non-ground state `φ : E` (`∀ x, ∑ α, ⟨φ, P x α φ⟩ = e > 0`)
    and unweighted `(2 n)^d`-box gap `γ_box ≥ 0`
    (`∀ a, ∃ φ₀ ∈ ker H_a, γ_box ‖φ - φ₀‖² ≤ ⟨φ, H_a φ⟩`), proves
    `((3/4)^d) γ_box - k_loc d 2 3^(d-1) (6 / ((2n+1)(2n+2))) ≤ ‖H φ‖² / ⟨φ, H φ⟩`. -/
theorem inverseSquare_knabe_torus_gap_general
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {d L n k_loc : ℕ} [NeZero L]
    (_hd : 1 ≤ d) (hn : 1 ≤ n) (hL : 4 * n + 2 ≤ L)
    (P : (Fin d → ZMod L) → Fin k_loc → (E →ₗ[ℝ] E))
    (hP_symm : ∀ x α (u v : E), inner ℝ u (P x α v) = inner ℝ (P x α u) v)
    (hP_idem : ∀ x α (v : E), P x α (P x α v) = P x α v)
    (hP_comm : ∀ x y α β (v : E),
      (∃ μ : Fin d, y μ - x μ ∉ ({-1, 0, 1} : Finset (ZMod L))) →
      P x α (P y β v) = P y β (P x α v))
    (φ : E) {e γ_box : ℝ} (he_pos : 0 < e) (hγ_nn : 0 ≤ γ_box)
    (hbal : ∀ x : Fin d → ZMod L, (∑ α : Fin k_loc, inner ℝ φ (P x α φ)) = e)
    (hbox : ∀ a : Fin d → ZMod L, ∃ φ₀ : E,
      (∀ (u : Fin d → Fin (2 * n)) (α : Fin k_loc),
        P (fun μ ↦ a μ + ((u μ : ℕ) : ZMod L)) α φ₀ = 0) ∧
      γ_box * ‖φ - φ₀‖ ^ 2 ≤
        inner ℝ φ (∑ u : Fin d → Fin (2 * n), ∑ α : Fin k_loc,
          P (fun μ ↦ a μ + ((u μ : ℕ) : ZMod L)) α φ)) :
    let H : E →ₗ[ℝ] E := ∑ x : Fin d → ZMod L, ∑ α : Fin k_loc, P x α
    0 < inner ℝ φ (H φ) ∧
    ((3 / 4 : ℝ) ^ d) * γ_box -
        (k_loc : ℝ) * (d : ℝ) * (2 * (3 : ℝ) ^ (d - 1)) *
          (6 / ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 2))) ≤
      ‖H φ‖ ^ 2 / inner ℝ φ (H φ) := by
  dsimp only
  let Λ := Fin d → ZMod L
  let Box := Fin d → Fin (2 * n)
  let H : E →ₗ[ℝ] E := ∑ x : Λ, ∑ α : Fin k_loc, P x α
  let w : Box → ℝ := fun u ↦ ∏ μ : Fin d, tentTaper1D n (u μ : ℤ)
  let shift : Λ → Box → Λ := fun a u μ ↦ a μ + ((u μ : ℕ) : ZMod L)
  let T : Λ → (E →ₗ[ℝ] E) := fun a ↦
    ∑ u : Box, w u • (∑ α : Fin k_loc, P (shift a u) α)
  have hcardΛ_pos : (0 : ℝ) < (Fintype.card Λ : ℝ) := by
    have : 0 < Fintype.card Λ := Fintype.card_pos
    exact_mod_cast this
  have hH_val : inner ℝ φ (H φ) = (Fintype.card Λ : ℝ) * e := by
    change inner ℝ φ ((∑ x : Λ, ∑ α : Fin k_loc, P x α) φ) = _
    simp only [LinearMap.sum_apply, inner_sum, hbal, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
  have hH_pos : 0 < inner ℝ φ (H φ) := by rw [hH_val]; exact mul_pos hcardΛ_pos he_pos
  refine ⟨hH_pos, ?_⟩
  -- 1D tent moments
  obtain ⟨_, _, hC0_pos, _, heff_gt, _, hCm1_eq, hrat1⟩ :=
    tentTaper1D_moments_and_autocorr hn
  let W1 : ℝ := ∑ k ∈ Finset.Ico (0 : ℤ) (2 * n), tentTaper1D n k
  let C0 : ℝ := ∑ k ∈ Finset.Ico (0 : ℤ) (2 * n), (tentTaper1D n k) ^ 2
  let C1 : ℝ := ∑ k ∈ Finset.Ico (0 : ℤ) (2 * n), tentTaper1D n k * tentTaper1D n (k + 1)
  have hW1_fin : (∑ j : Fin (2 * n), tentTaper1D n (j : ℤ)) = W1 := by
    dsimp [W1]
    refine Finset.sum_bij (fun j _ ↦ (j.val : ℤ)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro j _; rw [Finset.mem_Ico]; omega
    · intro j₁ _ j₂ _ h; exact Fin.ext (Int.ofNat.inj h)
    · intro k hk
      rw [Finset.mem_Ico] at hk
      exact ⟨⟨k.toNat, by omega⟩, Finset.mem_univ _, Int.toNat_of_nonneg hk.1⟩
  have hC0_fin : (∑ j : Fin (2 * n), (tentTaper1D n (j : ℤ)) ^ 2) = C0 := by
    dsimp [C0]
    refine Finset.sum_bij (fun j _ ↦ (j.val : ℤ)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro j _; rw [Finset.mem_Ico]; omega
    · intro j₁ _ j₂ _ h; exact Fin.ext (Int.ofNat.inj h)
    · intro k hk
      rw [Finset.mem_Ico] at hk
      exact ⟨⟨k.toNat, by omega⟩, Finset.mem_univ _, Int.toNat_of_nonneg hk.1⟩
  have hw_sum : (∑ u : Box, w u) = W1 ^ d := by
    dsimp [w]
    rw [← Fintype.prod_sum (fun _ : Fin d ↦ fun j : Fin (2 * n) ↦ tentTaper1D n (j : ℤ))]
    simp [hW1_fin]
  have hw_sq_sum : (∑ u : Box, (w u) ^ 2) = C0 ^ d := by
    have hsq : ∀ u : Box, (w u) ^ 2 = ∏ μ : Fin d, (tentTaper1D n (u μ : ℤ)) ^ 2 := fun u ↦ by
      dsimp [w]; rw [Finset.prod_pow]
    simp_rw [hsq]
    rw [← Fintype.prod_sum (fun _ : Fin d ↦ fun j : Fin (2 * n) ↦ (tentTaper1D n (j : ℤ)) ^ 2)]
    simp [hC0_fin]
  -- Lower bound (Lemm-Xiang Lemma 3.2): `∑ a, ‖T a φ‖² ≥ γ_box * (W1^2 / (2n))^d * ⟨φ, H φ⟩`
  have hlow : γ_box * ((W1 ^ 2 / (2 * (n : ℝ))) ^ d) * inner ℝ φ (H φ) ≤
      ∑ a : Λ, ‖T a φ‖ ^ 2 := by
    have hpt : ∀ a : Λ, γ_box * ((W1 ^ 2 / (2 * (n : ℝ))) ^ d) * e ≤ ‖T a φ‖ ^ 2 := by
      intro a
      obtain ⟨φ₀, hφ₀_ker, hφ₀_gap⟩ := hbox a
      have hT_ker : T a φ₀ = 0 := by
        dsimp [T]
        simp only [LinearMap.sum_apply, LinearMap.smul_apply]
        refine Finset.sum_eq_zero fun u _ ↦ ?_
        rw [Finset.sum_eq_zero fun α _ ↦ hφ₀_ker u α, smul_zero]
      have hT_symm : ∀ v₁ v₂ : E, inner ℝ v₁ (T a v₂) = inner ℝ (T a v₁) v₂ := by
        intro v₁ v₂
        dsimp [T]
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, inner_sum, sum_inner,
          inner_smul_right, inner_smul_left, RCLike.conj_to_real]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        congr 1
        exact Finset.sum_congr rfl fun α _ ↦ hP_symm (shift a u) α v₁ v₂
      have hinner_diff : inner ℝ φ (T a φ) = inner ℝ (φ - φ₀) (T a φ) := by
        rw [inner_sub_left, hT_symm φ₀ φ, hT_ker, inner_zero_left, sub_zero]
      have hT_val : inner ℝ φ (T a φ) = W1 ^ d * e := by
        dsimp [T]
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, inner_sum, inner_smul_right, hbal]
        rw [← Finset.sum_mul, hw_sum]
      have hHa_val :
          inner ℝ φ (∑ u : Box, ∑ α : Fin k_loc, P (shift a u) α φ) =
            ((2 * (n : ℝ)) ^ d) * e := by
        simp only [inner_sum, hbal, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hcardB : (Fintype.card Box : ℝ) = (2 * (n : ℝ)) ^ d := by
          dsimp [Box]
          rw [Fintype.card_pi]
          simp [Fintype.card_fin]
        rw [hcardB]
      have hcs : (inner ℝ φ (T a φ)) ^ 2 ≤ ‖φ - φ₀‖ ^ 2 * ‖T a φ‖ ^ 2 := by
        rw [hinner_diff]
        have h1 := abs_real_inner_le_norm (φ - φ₀) (T a φ)
        have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        simpa [sq_abs, mul_pow] using h2
      have hmul : γ_box * (W1 ^ d * e) ^ 2 ≤ ((2 * (n : ℝ)) ^ d * e) * ‖T a φ‖ ^ 2 := by
        calc γ_box * (W1 ^ d * e) ^ 2
            = γ_box * (inner ℝ φ (T a φ)) ^ 2 := by rw [hT_val]
          _ ≤ γ_box * (‖φ - φ₀‖ ^ 2 * ‖T a φ‖ ^ 2) := mul_le_mul_of_nonneg_left hcs hγ_nn
          _ = (γ_box * ‖φ - φ₀‖ ^ 2) * ‖T a φ‖ ^ 2 := by ring
          _ ≤ ((2 * (n : ℝ)) ^ d * e) * ‖T a φ‖ ^ 2 := by
              rw [← hHa_val]
              exact mul_le_mul_of_nonneg_right hφ₀_gap (sq_nonneg _)
      have h2n_pos : (0 : ℝ) < (2 * (n : ℝ)) ^ d := by
        have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        positivity
      have hden_pos : (0 : ℝ) < (2 * (n : ℝ)) ^ d * e := mul_pos h2n_pos he_pos
      have hdiv := (div_le_iff₀ hden_pos).mpr
        (by linarith : γ_box * (W1 ^ d * e) ^ 2 ≤ ‖T a φ‖ ^ 2 * ((2 * (n : ℝ)) ^ d * e))
      have hrew : γ_box * (W1 ^ d * e) ^ 2 / ((2 * (n : ℝ)) ^ d * e) =
          γ_box * ((W1 ^ 2 / (2 * (n : ℝ))) ^ d) * e := by
        rw [div_pow, ← pow_mul, mul_comm 2 d, pow_mul, mul_pow]
        field_simp [h2n_pos.ne', he_pos.ne']
      rwa [hrew] at hdiv
    calc γ_box * ((W1 ^ 2 / (2 * (n : ℝ))) ^ d) * inner ℝ φ (H φ)
        = ∑ _a : Λ, γ_box * ((W1 ^ 2 / (2 * (n : ℝ))) ^ d) * e := by
          rw [hH_val, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      _ ≤ ∑ a : Λ, ‖T a φ‖ ^ 2 := Finset.sum_le_sum fun a _ ↦ hpt a
  -- Autocorrelation expansion of `∑ a, ‖T a φ‖²`
  let C_tor : Λ → ℝ := fun δ ↦
    ∑ u : Box, ∑ v : Box,
      if (fun μ : Fin d ↦ ((v μ : ℕ) : ZMod L) - ((u μ : ℕ) : ZMod L)) = δ then w u * w v else 0
  let corr : Λ → ℝ := fun δ ↦
    ∑ x : Λ, ∑ α : Fin k_loc, ∑ β : Fin k_loc, inner ℝ (P x α φ) (P (x + δ) β φ)
  have hQ_eq : (∑ a : Λ, ‖T a φ‖ ^ 2) = ∑ δ : Λ, C_tor δ * corr δ := by
    have hnorm : ∀ a : Λ, ‖T a φ‖ ^ 2 =
        ∑ u : Box, ∑ v : Box, w u * w v *
          (∑ α : Fin k_loc, ∑ β : Fin k_loc,
            inner ℝ (P (shift a u) α φ) (P (shift a v) β φ)) := by
      intro a
      rw [← real_inner_self_eq_norm_sq]
      have hT : T a φ = ∑ u : Box, w u • ∑ α : Fin k_loc, P (shift a u) α φ := by
        dsimp [T]
        simp only [LinearMap.sum_apply, LinearMap.smul_apply]
      rw [hT, sum_inner]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [inner_smul_left, inner_smul_right, sum_inner]
      simp only [inner_sum, RCLike.conj_to_real]
      ring
    simp_rw [hnorm]
    rw [Finset.sum_comm]
    have hswap2 : (∑ u : Box, ∑ a : Λ, ∑ v : Box, w u * w v *
          (∑ α : Fin k_loc, ∑ β : Fin k_loc,
            inner ℝ (P (shift a u) α φ) (P (shift a v) β φ))) =
        ∑ u : Box, ∑ v : Box, w u * w v *
          corr (fun μ ↦ ((v μ : ℕ) : ZMod L) - ((u μ : ℕ) : ZMod L)) := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [← Finset.mul_sum]
      congr 1
      let uZ : Λ := fun μ ↦ ((u μ : ℕ) : ZMod L)
      let vZ : Λ := fun μ ↦ ((v μ : ℕ) : ZMod L)
      have hsh : ∀ a : Λ, shift a u = a + uZ ∧ shift a v = (a + uZ) + (vZ - uZ) := by
        intro a; constructor
        · funext μ; rfl
        · funext μ; change a μ + vZ μ = (a μ + uZ μ) + (vZ μ - uZ μ); ring
      simp_rw [fun a ↦ (hsh a).1, fun a ↦ (hsh a).2]
      exact Equiv.sum_comp (Equiv.addRight uZ)
        (fun x : Λ ↦ ∑ α : Fin k_loc, ∑ β : Fin k_loc, inner ℝ (P x α φ) (P (x + (vZ - uZ)) β φ))
    rw [hswap2]
    have hinsert : ∀ (u v : Box),
        w u * w v * corr (fun μ ↦ ((v μ : ℕ) : ZMod L) - ((u μ : ℕ) : ZMod L)) =
        ∑ δ : Λ, (if (fun μ : Fin d ↦ ((v μ : ℕ) : ZMod L) - ((u μ : ℕ) : ZMod L)) = δ
          then w u * w v else 0) * corr δ := by
      intro u v
      rw [Finset.sum_eq_single (fun μ : Fin d ↦ ((v μ : ℕ) : ZMod L) - ((u μ : ℕ) : ZMod L))]
      · simp
      · intro δ _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinsert]
    trans ∑ δ : Λ, ∑ u : Box, ∑ v : Box,
        (if (fun μ : Fin d ↦ ((v μ : ℕ) : ZMod L) - ((u μ : ℕ) : ZMod L)) = δ
          then w u * w v else 0) * corr δ
    · exact (Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm).trans Finset.sum_comm
    · refine Finset.sum_congr rfl fun δ _ ↦ ?_
      dsimp [C_tor]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ ↦ (Finset.sum_mul _ _ _).symm
  have hH2_eq : ‖H φ‖ ^ 2 = ∑ δ : Λ, corr δ := by
    rw [← real_inner_self_eq_norm_sq]
    have hHφ : H φ = ∑ x : Λ, ∑ α : Fin k_loc, P x α φ := by
      dsimp [H]
      simp only [LinearMap.sum_apply]
    have hch : ∀ x : Λ,
        (∑ y : Λ, ∑ α : Fin k_loc, ∑ β : Fin k_loc, inner ℝ (P x α φ) (P y β φ)) =
        ∑ δ : Λ, ∑ α : Fin k_loc, ∑ β : Fin k_loc, inner ℝ (P x α φ) (P (x + δ) β φ) := by
      intro x
      symm
      exact Equiv.sum_comp (Equiv.addLeft x)
        (fun y : Λ ↦ ∑ α : Fin k_loc, ∑ β : Fin k_loc, inner ℝ (P x α φ) (P y β φ))
    have hexp : inner ℝ (H φ) (H φ) = ∑ x : Λ, ∑ y : Λ, ∑ α : Fin k_loc, ∑ β : Fin k_loc,
        inner ℝ (P x α φ) (P y β φ) := by
      rw [hHφ, sum_inner]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [sum_inner]
      simp only [inner_sum]
      exact Finset.sum_comm
    rw [hexp]
    simp_rw [hch]
    exact Finset.sum_comm
  -- Properties of `C_tor`
  have hCtor0 : C_tor 0 = C0 ^ d := by
    dsimp [C_tor]
    have hterm : ∀ u : Box,
        (∑ v : Box, if (fun μ : Fin d ↦ ((v μ : ℕ) : ZMod L) - ((u μ : ℕ) : ZMod L)) = 0
          then w u * w v else 0) = (w u) ^ 2 := by
      intro u
      rw [Finset.sum_eq_single u]
      · rw [ite_eq_left (by funext μ; simp)]
        ring
      · intro v _ hvu
        rw [ite_eq_right]
        intro h0
        apply hvu
        funext μ
        have hμ := congrFun h0 μ
        exact (zmod_diff_eq_zero_iff_ikbw (by omega) (u μ) (v μ)).mp hμ
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hterm, hw_sq_sum]
  have hCtor_le : ∀ δ : Λ, C_tor δ ≤ C_tor 0 := by
    intro δ
    rw [hCtor0, ← hw_sq_sum]
    dsimp [C_tor]
    have hamgm : ∀ u v : Box,
        (if (fun μ : Fin d ↦ ((v μ : ℕ) : ZMod L) - ((u μ : ℕ) : ZMod L)) = δ
          then w u * w v else 0) ≤
        (if (fun μ : Fin d ↦ ((v μ : ℕ) : ZMod L) - ((u μ : ℕ) : ZMod L)) = δ
          then (w u) ^ 2 / 2 else 0) +
        (if (fun μ : Fin d ↦ ((v μ : ℕ) : ZMod L) - ((u μ : ℕ) : ZMod L)) = δ
          then (w v) ^ 2 / 2 else 0) := by
      intro u v
      split_ifs
      · nlinarith [sq_nonneg (w u - w v)]
      · norm_num
    have hsum_le := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) ↦
      Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) ↦ hamgm u v
    have hsplit : (∑ u : Box, ∑ v : Box,
        ((if (fun μ : Fin d ↦ ((v μ : ℕ) : ZMod L) - ((u μ : ℕ) : ZMod L)) = δ
          then (w u) ^ 2 / 2 else 0) +
        (if (fun μ : Fin d ↦ ((v μ : ℕ) : ZMod L) - ((u μ : ℕ) : ZMod L)) = δ
          then (w v) ^ 2 / 2 else 0))) =
      (∑ u : Box, ∑ v : Box,
        if (fun μ : Fin d ↦ ((v μ : ℕ) : ZMod L) - ((u μ : ℕ) : ZMod L)) = δ
          then (w u) ^ 2 / 2 else 0) +
      (∑ v : Box, ∑ u : Box,
        if (fun μ : Fin d ↦ ((v μ : ℕ) : ZMod L) - ((u μ : ℕ) : ZMod L)) = δ
          then (w v) ^ 2 / 2 else 0) := by
      simp_rw [Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_comm
    have h1 : ∀ u : Box,
        (∑ v : Box, if (fun μ : Fin d ↦ ((v μ : ℕ) : ZMod L) - ((u μ : ℕ) : ZMod L)) = δ
          then (w u) ^ 2 / 2 else 0) ≤ (w u) ^ 2 / 2 := by
      intro u
      by_cases hex : ∃ v₀ : Box, (fun μ : Fin d ↦ ((v₀ μ : ℕ) : ZMod L) - ((u μ : ℕ) : ZMod L)) = δ
      · rcases hex with ⟨v₀, hv₀⟩
        rw [Finset.sum_eq_single v₀]
        · rw [ite_eq_left hv₀]
        · intro v _ hne
          rw [ite_eq_right]
          intro hv
          apply hne
          funext μ
          have hμ : ((v μ : ℕ) : ZMod L) - ((u μ : ℕ) : ZMod L) =
              ((v₀ μ : ℕ) : ZMod L) - ((u μ : ℕ) : ZMod L) := by
            rw [congrFun hv μ, congrFun hv₀ μ]
          have hEq : ((v μ : ℕ) : ZMod L) = ((v₀ μ : ℕ) : ZMod L) := sub_left_inj.mp hμ
          exact zmod_fin_cast_inj_ikbw (by omega) hEq
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hall : ∀ v : Box,
            (if (fun μ : Fin d ↦ ((v μ : ℕ) : ZMod L) - ((u μ : ℕ) : ZMod L)) = δ
              then (w u) ^ 2 / 2 else 0) = 0 := fun v ↦ ite_eq_right fun hv ↦ hex ⟨v, hv⟩
        simp_rw [hall, Finset.sum_const_zero]
        positivity
    have h2 : ∀ v : Box,
        (∑ u : Box, if (fun μ : Fin d ↦ ((v μ : ℕ) : ZMod L) - ((u μ : ℕ) : ZMod L)) = δ
          then (w v) ^ 2 / 2 else 0) ≤ (w v) ^ 2 / 2 := by
      intro v
      by_cases hex : ∃ u₀ : Box, (fun μ : Fin d ↦ ((v μ : ℕ) : ZMod L) - ((u₀ μ : ℕ) : ZMod L)) = δ
      · rcases hex with ⟨u₀, hu₀⟩
        rw [Finset.sum_eq_single u₀]
        · rw [ite_eq_left hu₀]
        · intro u _ hne
          rw [ite_eq_right]
          intro hu
          apply hne
          funext μ
          have hμ : ((v μ : ℕ) : ZMod L) - ((u μ : ℕ) : ZMod L) =
              ((v μ : ℕ) : ZMod L) - ((u₀ μ : ℕ) : ZMod L) := by
            rw [congrFun hu μ, congrFun hu₀ μ]
          have hEq : ((u μ : ℕ) : ZMod L) = ((u₀ μ : ℕ) : ZMod L) := sub_right_inj.mp hμ
          exact zmod_fin_cast_inj_ikbw (by omega) hEq
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hall : ∀ u : Box,
            (if (fun μ : Fin d ↦ ((v μ : ℕ) : ZMod L) - ((u μ : ℕ) : ZMod L)) = δ
              then (w v) ^ 2 / 2 else 0) = 0 := fun u ↦ ite_eq_right fun hu ↦ hex ⟨u, hu⟩
        simp_rw [hall, Finset.sum_const_zero]
        positivity
    calc C_tor δ
        ≤ _ := hsum_le
      _ = _ := hsplit
      _ ≤ (∑ u : Box, (w u) ^ 2 / 2) + (∑ v : Box, (w v) ^ 2 / 2) :=
          add_le_add (Finset.sum_le_sum fun u _ ↦ h1 u) (Finset.sum_le_sum fun v _ ↦ h2 v)
      _ = ∑ u : Box, (w u) ^ 2 := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
  -- Correlation sign/lower bounds
  let unitBox : Finset Λ := Fintype.piFinset fun _ : Fin d ↦ ({-1, 0, 1} : Finset (ZMod L))
  have hcorr_nonneg : ∀ δ : Λ, δ ∉ unitBox → 0 ≤ corr δ := by
    intro δ hnot
    have hfar : ∃ μ : Fin d, δ μ ∉ ({-1, 0, 1} : Finset (ZMod L)) := by
      by_contra hall
      push Not at hall
      exact hnot (Fintype.mem_piFinset.mpr hall)
    dsimp [corr]
    refine Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun α _ ↦ Finset.sum_nonneg fun β _ ↦ ?_
    have hfar' : ∃ μ : Fin d, (x + δ) μ - x μ ∉ ({-1, 0, 1} : Finset (ZMod L)) := by
      rcases hfar with ⟨μ, hμ⟩
      refine ⟨μ, ?_⟩
      change (x μ + δ μ) - x μ ∉ _
      simpa [add_sub_cancel_left] using hμ
    have hcomm := hP_comm x (x + δ) α β
    have heq : inner ℝ (P x α φ) (P (x + δ) β φ) =
        ‖P x α (P (x + δ) β φ)‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← hP_symm x α (P (x + δ) β φ),
        hP_idem x α, hcomm φ hfar', ← hP_symm (x + δ) β,
        hP_idem (x + δ) β, ← hcomm φ hfar', hP_symm x α]
    rw [heq]
    exact sq_nonneg _
  have hcorr_lower : ∀ δ : Λ, -(k_loc : ℝ) * inner ℝ φ (H φ) ≤ corr δ := by
    intro δ
    have hpt : ∀ (x : Λ) (α β : Fin k_loc),
        -(1 / 2 : ℝ) * (inner ℝ φ (P x α φ) + inner ℝ φ (P (x + δ) β φ)) ≤
          inner ℝ (P x α φ) (P (x + δ) β φ) := by
      intro x α β
      have hsq : 0 ≤ ‖P x α φ + P (x + δ) β φ‖ ^ 2 := sq_nonneg _
      rw [norm_add_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        ← hP_symm x α φ, hP_idem x α, ← hP_symm (x + δ) β φ, hP_idem (x + δ) β] at hsq
      linarith
    have hsum1 :
        ∑ x : Λ, ∑ α : Fin k_loc, ∑ β : Fin k_loc,
          (-(1 / 2 : ℝ) * (inner ℝ φ (P x α φ) + inner ℝ φ (P (x + δ) β φ))) ≤ corr δ :=
      Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun α _ ↦ Finset.sum_le_sum fun β _ ↦ hpt x α β
    have heval :
        (∑ x : Λ, ∑ α : Fin k_loc, ∑ β : Fin k_loc,
          (-(1 / 2 : ℝ) * (inner ℝ φ (P x α φ) + inner ℝ φ (P (x + δ) β φ)))) =
        -(k_loc : ℝ) * inner ℝ φ (H φ) := by
      have h1 : ∀ x : Λ, (∑ α : Fin k_loc, ∑ β : Fin k_loc,
            (-(1 / 2 : ℝ) * (inner ℝ φ (P x α φ) + inner ℝ φ (P (x + δ) β φ)))) =
          -(1 / 2 : ℝ) * ((k_loc : ℝ) * e + (k_loc : ℝ) * e) := by
        intro x
        simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, hbal]
      simp_rw [h1]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hH_val]
      ring
    linarith
  -- Upper bound on `C_tor 0 * ‖H φ‖² - ∑ a, ‖T a φ‖²`
  have hdiff_upper :
      (∑ a : Λ, ‖T a φ‖ ^ 2) ≤
        C_tor 0 * ‖H φ‖ ^ 2 +
          (∑ δ ∈ unitBox, (C_tor 0 - C_tor δ)) * ((k_loc : ℝ) * inner ℝ φ (H φ)) := by
    have hsplit : C_tor 0 * ‖H φ‖ ^ 2 - (∑ a : Λ, ‖T a φ‖ ^ 2) =
        ∑ δ : Λ, (C_tor 0 - C_tor δ) * corr δ := by
      rw [hH2_eq, hQ_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun δ _ ↦ by ring
    have hterm_lb : ∀ δ : Λ,
        (if δ ∈ unitBox then -(C_tor 0 - C_tor δ) * ((k_loc : ℝ) * inner ℝ φ (H φ)) else 0) ≤
          (C_tor 0 - C_tor δ) * corr δ := by
      intro δ
      have hCdiff : 0 ≤ C_tor 0 - C_tor δ := sub_nonneg.mpr (hCtor_le δ)
      by_cases hmem : δ ∈ unitBox
      · rw [ite_eq_left hmem]
        have hmul := mul_le_mul_of_nonneg_left (hcorr_lower δ) hCdiff
        linarith
      · rw [ite_eq_right hmem]
        exact mul_nonneg hCdiff (hcorr_nonneg δ hmem)
    have hsum_lb := Finset.sum_le_sum fun δ (_ : δ ∈ Finset.univ) ↦ hterm_lb δ
    rw [Finset.sum_ite_mem, Finset.univ_inter] at hsum_lb
    have hneg_sum :
        (∑ δ ∈ unitBox, -(C_tor 0 - C_tor δ) * ((k_loc : ℝ) * inner ℝ φ (H φ))) =
        -(∑ δ ∈ unitBox, (C_tor 0 - C_tor δ)) * ((k_loc : ℝ) * inner ℝ φ (H φ)) := by
      rw [← Finset.sum_mul, Finset.sum_neg_distrib]
    linarith
  -- Exact factorization of `C_tor δ` on `unitBox`
  have hCtor_unit : ∀ δ ∈ unitBox,
      C_tor δ = ∏ μ : Fin d, (if δ μ = 0 then C0 else C1) := by
    intro δ hδ
    have hδ_mem : ∀ μ : Fin d, δ μ ∈ ({-1, 0, 1} : Finset (ZMod L)) := Fintype.mem_piFinset.mp hδ
    let C1D : ZMod L → ℝ := fun s ↦
      ∑ u : Fin (2 * n), ∑ v : Fin (2 * n),
        if ((v.val : ℕ) : ZMod L) - ((u.val : ℕ) : ZMod L) = s
        then tentTaper1D n (u : ℤ) * tentTaper1D n (v : ℤ) else 0
    have hfac : C_tor δ = ∏ μ : Fin d, C1D (δ μ) := by
      dsimp [C_tor, C1D, w]
      have hprod_uv : ∀ u v : Box,
          (if (fun μ : Fin d ↦ ((v μ : ℕ) : ZMod L) - ((u μ : ℕ) : ZMod L)) = δ
            then (∏ μ : Fin d, tentTaper1D n (u μ : ℤ)) *
                 (∏ μ : Fin d, tentTaper1D n (v μ : ℤ)) else 0) =
          ∏ μ : Fin d,
            (if ((v μ : ℕ) : ZMod L) - ((u μ : ℕ) : ZMod L) = δ μ
              then tentTaper1D n (u μ : ℤ) * tentTaper1D n (v μ : ℤ) else 0) := by
        intro u v
        by_cases heq : (fun μ : Fin d ↦ ((v μ : ℕ) : ZMod L) - ((u μ : ℕ) : ZMod L)) = δ
        · rw [ite_eq_left heq, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun μ _ ↦ by rw [ite_eq_left (congrFun heq μ)]
        · rw [ite_eq_right heq]
          have hex : ∃ μ₀ : Fin d, ((v μ₀ : ℕ) : ZMod L) - ((u μ₀ : ℕ) : ZMod L) ≠ δ μ₀ := by
            by_contra hall; push Not at hall; exact heq (funext hall)
          rcases hex with ⟨μ₀, hμ₀⟩
          symm
          exact Finset.prod_eq_zero (Finset.mem_univ μ₀) (ite_eq_right hμ₀)
      simp_rw [hprod_uv]
      have hpair :
          (∑ u : Box, ∑ v : Box, ∏ μ : Fin d,
            (if ((v μ : ℕ) : ZMod L) - ((u μ : ℕ) : ZMod L) = δ μ
              then tentTaper1D n (u μ : ℤ) * tentTaper1D n (v μ : ℤ) else 0)) =
          ∑ uv : Fin d → (Fin (2 * n) × Fin (2 * n)), ∏ μ : Fin d,
            (if (((uv μ).2 : ℕ) : ZMod L) - (((uv μ).1 : ℕ) : ZMod L) = δ μ
              then tentTaper1D n ((uv μ).1 : ℤ) * tentTaper1D n ((uv μ).2 : ℤ) else 0) := by
        rw [← Fintype.sum_prod_type']
        exact Fintype.sum_equiv
          (Equiv.arrowProdEquivProdArrow (Fin d)
            (fun _ ↦ Fin (2 * n)) (fun _ ↦ Fin (2 * n))).symm _ _ fun _ ↦ rfl
      rw [hpair]
      rw [← Fintype.prod_sum (fun (μ : Fin d) (p : Fin (2 * n) × Fin (2 * n)) ↦
        if ((p.2 : ℕ) : ZMod L) - ((p.1 : ℕ) : ZMod L) = δ μ
          then tentTaper1D n (p.1 : ℤ) * tentTaper1D n (p.2 : ℤ) else 0)]
      refine Finset.prod_congr rfl fun μ _ ↦ ?_
      rw [Fintype.sum_prod_type]
    rw [hfac]
    refine Finset.prod_congr rfl fun μ _ ↦ ?_
    have hμ := hδ_mem μ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hμ
    rcases hμ with h | h | h
    · have hm10 : (-1 : ZMod L) ≠ 0 := by
        intro hc
        have h10 : ((1 : ℕ) : ZMod L) = ((0 : ℕ) : ZMod L) := by push_cast; linear_combination -hc
        have hmod := (ZMod.natCast_eq_natCast_iff' 1 0 L).mp h10
        rw [Nat.zero_mod, Nat.mod_eq_of_lt (by omega)] at hmod
        omega
      rw [h, ite_eq_right hm10]
      refine Eq.trans ?_ hCm1_eq
      dsimp [C1D]
      have h1 : ∀ u : Fin (2 * n),
          (∑ v : Fin (2 * n), if ((v.val : ℕ) : ZMod L) - ((u.val : ℕ) : ZMod L) = -1
            then tentTaper1D n (u : ℤ) * tentTaper1D n (v : ℤ) else 0) =
          tentTaper1D n (u : ℤ) * tentTaper1D n ((u : ℤ) - 1) := by
        intro u
        by_cases hu0 : u.val = 0
        · have hall : ∀ v : Fin (2 * n),
              ¬ (((v.val : ℕ) : ZMod L) - ((u.val : ℕ) : ZMod L) = -1) := fun v hv ↦ by
            have := (zmod_diff_eq_neg_one_iff_ikbw (by omega) u v).mp hv; omega
          rw [Finset.sum_eq_zero fun v _ ↦ ite_eq_right (hall v)]
          have hlt : ((u : ℤ) - 1) < 0 := by omega
          rw [tentTaper1D_of_lt_zero n hlt, mul_zero]
        · let v₀ : Fin (2 * n) := ⟨u.val - 1, by omega⟩
          rw [Finset.sum_eq_single v₀]
          · rw [ite_eq_left
              ((zmod_diff_eq_neg_one_iff_ikbw (by omega) u v₀).mpr (by dsimp [v₀]; omega))]
            congr 2
            dsimp [v₀]; omega
          · intro v _ hne
            rw [ite_eq_right]
            intro hv
            have heq := (zmod_diff_eq_neg_one_iff_ikbw (by omega) u v).mp hv
            exact hne (Fin.ext (by dsimp [v₀]; omega))
          · intro hc; exact absurd (Finset.mem_univ _) hc
      simp_rw [h1]
      refine Finset.sum_bij (fun j _ ↦ (j.val : ℤ)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro j _; rw [Finset.mem_Ico]; omega
      · intro j₁ _ j₂ _ h'; exact Fin.ext (Int.ofNat.inj h')
      · intro k hk
        rw [Finset.mem_Ico] at hk
        exact ⟨⟨k.toNat, by omega⟩, Finset.mem_univ _, Int.toNat_of_nonneg hk.1⟩
    · rw [h, ite_eq_left rfl]
      dsimp [C1D]
      have h1 : ∀ u : Fin (2 * n),
          (∑ v : Fin (2 * n), if ((v.val : ℕ) : ZMod L) - ((u.val : ℕ) : ZMod L) = 0
            then tentTaper1D n (u : ℤ) * tentTaper1D n (v : ℤ) else 0) =
          (tentTaper1D n (u : ℤ)) ^ 2 := by
        intro u
        rw [Finset.sum_eq_single u]
        · simp [sq]
        · intro v _ hne
          rw [ite_eq_right fun hv ↦ hne ((zmod_diff_eq_zero_iff_ikbw (by omega) u v).mp hv)]
        · intro hc; exact absurd (Finset.mem_univ _) hc
      simp_rw [h1, hC0_fin]
    · have h10 : (1 : ZMod L) ≠ 0 := by
        intro hc
        have hmod := (ZMod.natCast_eq_natCast_iff' 1 0 L).mp (by simpa using hc)
        rw [Nat.zero_mod, Nat.mod_eq_of_lt (by omega)] at hmod
        omega
      rw [h, ite_eq_right h10]
      dsimp [C1D, C1]
      have h1 : ∀ u : Fin (2 * n),
          (∑ v : Fin (2 * n), if ((v.val : ℕ) : ZMod L) - ((u.val : ℕ) : ZMod L) = 1
            then tentTaper1D n (u : ℤ) * tentTaper1D n (v : ℤ) else 0) =
          tentTaper1D n (u : ℤ) * tentTaper1D n ((u : ℤ) + 1) := by
        intro u
        by_cases hutop : u.val + 1 = 2 * n
        · have hall : ∀ v : Fin (2 * n),
              ¬ (((v.val : ℕ) : ZMod L) - ((u.val : ℕ) : ZMod L) = 1) := fun v hv ↦ by
            have := (zmod_diff_eq_one_iff_ikbw (by omega) u v).mp hv; omega
          rw [Finset.sum_eq_zero fun v _ ↦ ite_eq_right (hall v)]
          have hge : (2 * n : ℤ) ≤ (u : ℤ) + 1 := by omega
          rw [tentTaper1D_of_ge n hge, mul_zero]
        · let v₀ : Fin (2 * n) := ⟨u.val + 1, by omega⟩
          rw [Finset.sum_eq_single v₀]
          · rw [ite_eq_left ((zmod_diff_eq_one_iff_ikbw (by omega) u v₀).mpr rfl)]
            congr 2
          · intro v _ hne
            rw [ite_eq_right]
            intro hv
            have heq := (zmod_diff_eq_one_iff_ikbw (by omega) u v).mp hv
            exact hne (Fin.ext heq)
          · intro hc; exact absurd (Finset.mem_univ _) hc
      simp_rw [h1]
      refine Finset.sum_bij (fun j _ ↦ (j.val : ℤ)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro j _; rw [Finset.mem_Ico]; omega
      · intro j₁ _ j₂ _ h'; exact Fin.ext (Int.ofNat.inj h')
      · intro k hk
        rw [Finset.mem_Ico] at hk
        exact ⟨⟨k.toNat, by omega⟩, Finset.mem_univ _, Int.toNat_of_nonneg hk.1⟩
  -- Bound `∑_{δ ∈ unitBox} (1 - C_tor δ / C_tor 0)`
  let ρ : ℝ := 6 / ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 2))
  have hρ_pos : 0 < ρ := by dsimp [ρ]; positivity
  have hρ_le1 : ρ ≤ 1 := by
    dsimp [ρ]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hden : 0 < (2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 2) := by positivity
    rw [div_le_one hden]
    nlinarith
  have hC0d_pos : 0 < C0 ^ d := pow_pos hC0_pos d
  have hsum_ratio :
      (∑ δ ∈ unitBox, (C_tor 0 - C_tor δ)) / C_tor 0 ≤
        (d : ℝ) * (2 * (3 : ℝ) ^ (d - 1)) * ρ := by
    rw [Finset.sum_div]
    have hpt : ∀ δ ∈ unitBox,
        (C_tor 0 - C_tor δ) / C_tor 0 ≤
          ((Finset.univ.filter fun μ : Fin d ↦ δ μ ≠ 0).card : ℝ) * ρ := by
      intro δ hδ
      rw [hCtor_unit δ hδ, hCtor0, sub_div, div_self hC0d_pos.ne']
      have hprod_div :
          (∏ μ : Fin d, (if δ μ = 0 then C0 else C1)) / C0 ^ d =
            (1 - ρ) ^ (Finset.univ.filter fun μ : Fin d ↦ δ μ ≠ 0).card := by
        have hC1_eq : C1 / C0 = 1 - ρ := by linarith
        have hC0_d : C0 ^ d = ∏ _μ : Fin d, C0 := by simp
        rw [hC0_d, ← Finset.prod_div_distrib]
        have hterm : ∀ μ : Fin d, (if δ μ = 0 then C0 else C1) / C0 =
            if δ μ ≠ 0 then (1 - ρ) else 1 := fun μ ↦ by
          by_cases h0 : δ μ = 0
          · rw [ite_eq_left h0, ite_eq_right (not_not.mpr h0), div_self hC0_pos.ne']
          · simp [h0, hC1_eq]
        simp_rw [hterm]
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
      rw [hprod_div]
      exact one_sub_pow_le_mul_ikbw hρ_pos.le hρ_le1 _
    calc ∑ δ ∈ unitBox, (C_tor 0 - C_tor δ) / C_tor 0
        ≤ ∑ δ ∈ unitBox, ((Finset.univ.filter fun μ : Fin d ↦ δ μ ≠ 0).card : ℝ) * ρ :=
          Finset.sum_le_sum hpt
      _ = (∑ δ ∈ unitBox, ((Finset.univ.filter fun μ : Fin d ↦ δ μ ≠ 0).card : ℝ)) * ρ := by
          rw [Finset.sum_mul]
      _ = (d : ℝ) * (2 * (3 : ℝ) ^ (d - 1)) * ρ := by
          rw [sum_indicator_unitBox_ikbw d (by omega)]
  -- Combine lower and upper bounds
  have hCtor0_pos : 0 < C_tor 0 := by rw [hCtor0]; exact hC0d_pos
  have hcomb :
      γ_box * ((W1 ^ 2 / (2 * (n : ℝ))) ^ d) * inner ℝ φ (H φ) ≤
        C_tor 0 * ‖H φ‖ ^ 2 +
          (∑ δ ∈ unitBox, (C_tor 0 - C_tor δ)) * ((k_loc : ℝ) * inner ℝ φ (H φ)) :=
    hlow.trans hdiff_upper
  have hdiv_all := div_le_div_of_nonneg_right hcomb (mul_pos hCtor0_pos hH_pos).le
  have hLHS :
      γ_box * ((W1 ^ 2 / (2 * (n : ℝ))) ^ d) * inner ℝ φ (H φ) / (C_tor 0 * inner ℝ φ (H φ)) =
        γ_box * ((W1 ^ 2 / ((2 * (n : ℝ)) * C0)) ^ d) := by
    rw [hCtor0]
    rw [mul_div_mul_right _ _ hH_pos.ne', mul_div_assoc, ← div_pow, div_div]
  have hRHS :
      (C_tor 0 * ‖H φ‖ ^ 2 +
        (∑ δ ∈ unitBox, (C_tor 0 - C_tor δ)) * ((k_loc : ℝ) * inner ℝ φ (H φ))) /
        (C_tor 0 * inner ℝ φ (H φ)) =
      ‖H φ‖ ^ 2 / inner ℝ φ (H φ) +
        (k_loc : ℝ) * ((∑ δ ∈ unitBox, (C_tor 0 - C_tor δ)) / C_tor 0) := by
    field_simp [hCtor0_pos.ne', hH_pos.ne']
  rw [hLHS, hRHS] at hdiv_all
  have h34_pow : (3 / 4 : ℝ) ^ d ≤ (W1 ^ 2 / ((2 * (n : ℝ)) * C0)) ^ d :=
    pow_le_pow_left₀ (by norm_num) heff_gt.le d
  have hγ_le : ((3 / 4 : ℝ) ^ d) * γ_box ≤ γ_box * ((W1 ^ 2 / ((2 * (n : ℝ)) * C0)) ^ d) := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left h34_pow hγ_nn
  have hk_mul :
      (k_loc : ℝ) * ((∑ δ ∈ unitBox, (C_tor 0 - C_tor δ)) / C_tor 0) ≤
        (k_loc : ℝ) * ((d : ℝ) * (2 * (3 : ℝ) ^ (d - 1)) * ρ) :=
    mul_le_mul_of_nonneg_left hsum_ratio (Nat.cast_nonneg k_loc)
  have hfinal : ((3 / 4 : ℝ) ^ d) * γ_box -
      (k_loc : ℝ) * (d : ℝ) * (2 * (3 : ℝ) ^ (d - 1)) * ρ ≤
      ‖H φ‖ ^ 2 / inner ℝ φ (H φ) := by linarith
  exact hfinal

/-! ## Section 2 (`IKBW2`): 4D Link Heat-Bath `1/m²` Criterion & Gaussian Marginality Foil -/

/-- Explicit 4D 4-link-per-site (`19`-body) inverse-square finite-size gap threshold on a `(2 n)^4`
    box: `heatBath4D_inverseSquare_threshold n = 16384 / ((2 n + 1) (2 n + 2))`,
    matching `(256 / 81) * (5184 / ((2 n + 1) (2 n + 2)))`. -/
def heatBath4D_inverseSquare_threshold (n : ℕ) : ℝ :=
  16384 / ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 2))

private def plaqContainsLink4D_ikbw {N : Fin 4 → ℕ}
    (z : Site4D N) (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) (ℓ : Link4D N) : Prop :=
  ℓ = (z, pq.1.1) ∨ ℓ = (shiftSite4D z pq.1.1, pq.1.2) ∨
  ℓ = (shiftSite4D z pq.1.2, pq.1.1) ∨ ℓ = (z, pq.1.2)

private lemma shiftSite4D_sub_mem_unit_ikbw {L : ℕ} [NeZero L]
    (z x : Site4D (fun _ : Fin 4 ↦ L)) (μ : Fin 4)
    (hx : x = z ∨ x = shiftSite4D z μ) (ρ : Fin 4) :
    x ρ - z ρ = 0 ∨ x ρ - z ρ = 1 := by
  rcases hx with rfl | rfl
  · exact Or.inl (sub_self _)
  · unfold shiftSite4D
    by_cases hρ : ρ = μ
    · subst hρ; simp
    · simp [hρ]

/-- **`IKBW2a` (`heatBath4D_inverseSquare_box_criterion`):**
    4D 19-body link heat-bath instantiation of `IKBW1` (`Reading Log §54.2`, `§54.8 (4)–(5)`):
    1. **Direct 4D inverse-square spectral gap:** For `d = 4, k_loc = 4`, `1 ≤ n`, `4 n + 2 ≤ L`,
       any real inner product space `E` (including infinite-dimensional `L²(Link4D → G, μ)`),
       symmetric idempotent link projections `P x μ` commuting at `ℓ^∞`-distance `> 1`, and any
       translation-balanced state `φ` with box gap `γ_box ≥ 0`:
       `(81 / 256) * (γ_box - heatBath4D_inverseSquare_threshold n) ≤ ‖H φ‖² / ⟨φ, H φ⟩`,
       strictly positive whenever `heatBath4D_inverseSquare_threshold n < γ_box`;
    2. **`O(ξ)` box-side compression (vs Knabe's `O(ξ²)`):** For any `c > 0, ξ > 0`,
       `n = ⌈91 ξ / √c⌉ + 1` satisfies `heatBath4D_inverseSquare_threshold n < (1 / 2) * (c / ξ²)`,
       so any `γ_box ≥ c / ξ²` clears the threshold with margin `(1 / 2) * (c / ξ²)`;
    3. **Genuine `Link4D (fun _ ↦ L)` plaquette-disjointness (`r = 1`):** Any two links `(x, μ₁)`,
       `(y, μ₂)` with `∃ ρ : Fin 4, y ρ - x ρ ∉ {-1, 0, 1}` share ZERO 4D lattice plaquettes. -/
theorem heatBath4D_inverseSquare_box_criterion :
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {L n : ℕ} [NeZero L], 1 ≤ n → 4 * n + 2 ≤ L →
      ∀ (P : (Fin 4 → ZMod L) → Fin 4 → (E →ₗ[ℝ] E)),
        (∀ x μ (u v : E), inner ℝ u (P x μ v) = inner ℝ (P x μ u) v) →
        (∀ x μ (v : E), P x μ (P x μ v) = P x μ v) →
        (∀ x y μ ν (v : E),
          (∃ ρ : Fin 4, y ρ - x ρ ∉ ({-1, 0, 1} : Finset (ZMod L))) →
          P x μ (P y ν v) = P y ν (P x μ v)) →
      ∀ (φ : E) {e γ_box : ℝ}, 0 < e → 0 ≤ γ_box →
        (∀ x : Fin 4 → ZMod L, (∑ μ : Fin 4, inner ℝ φ (P x μ φ)) = e) →
        (∀ a : Fin 4 → ZMod L, ∃ φ₀ : E,
          (∀ (u : Fin 4 → Fin (2 * n)) (μ : Fin 4),
            P (fun ρ ↦ a ρ + ((u ρ : ℕ) : ZMod L)) μ φ₀ = 0) ∧
          γ_box * ‖φ - φ₀‖ ^ 2 ≤
            inner ℝ φ (∑ u : Fin 4 → Fin (2 * n), ∑ μ : Fin 4,
              P (fun ρ ↦ a ρ + ((u ρ : ℕ) : ZMod L)) μ φ)) →
        let H : E →ₗ[ℝ] E := ∑ x : Fin 4 → ZMod L, ∑ μ : Fin 4, P x μ
        0 < inner ℝ φ (H φ) ∧
        (81 / 256 : ℝ) * (γ_box - heatBath4D_inverseSquare_threshold n) ≤
          ‖H φ‖ ^ 2 / inner ℝ φ (H φ)) ∧
    (∀ {c ξ : ℝ}, 0 < c → 0 < ξ →
      let n : ℕ := Nat.ceil (91 * ξ / Real.sqrt c) + 1
      1 ≤ n ∧
      heatBath4D_inverseSquare_threshold n < (1 / 2 : ℝ) * (c / ξ ^ 2) ∧
      ∀ {γ_box : ℝ}, c / ξ ^ 2 ≤ γ_box →
        (81 / 512 : ℝ) * (c / ξ ^ 2) <
          (81 / 256 : ℝ) * (γ_box - heatBath4D_inverseSquare_threshold n)) ∧
    (∀ {L : ℕ} [NeZero L] (x y : Site4D (fun _ : Fin 4 ↦ L)) (μ₁ μ₂ : Fin 4),
      (∃ ρ : Fin 4, y ρ - x ρ ∉ ({-1, 0, 1} : Finset (ZMod L))) →
      ∀ (z : Site4D (fun _ : Fin 4 ↦ L)) (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }),
        let hasLink : Link4D (fun _ : Fin 4 ↦ L) → Prop := fun ℓ ↦
          ℓ = (z, pq.1.1) ∨ ℓ = (shiftSite4D z pq.1.1, pq.1.2) ∨
          ℓ = (shiftSite4D z pq.1.2, pq.1.1) ∨ ℓ = (z, pq.1.2)
        ¬ (hasLink (x, μ₁) ∧ hasLink (y, μ₂))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro E _ _ L n _ hn hL P hsymm hidem hcomm φ e γ_box he hγ hbal hbox
    dsimp only
    obtain ⟨hpos, hgen⟩ := inverseSquare_knabe_torus_gap_general (d := 4) (L := L) (n := n)
      (k_loc := 4) (by decide) hn hL P hsymm hidem hcomm φ he hγ hbal hbox
    refine ⟨hpos, ?_⟩
    have halg :
        (81 / 256 : ℝ) * (γ_box - heatBath4D_inverseSquare_threshold n) =
        ((3 / 4 : ℝ) ^ (4 : ℕ)) * γ_box -
          ((4 : ℕ) : ℝ) * ((4 : ℕ) : ℝ) * (2 * (3 : ℝ) ^ ((4 : ℕ) - 1)) *
            (6 / ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 2))) := by
      unfold heatBath4D_inverseSquare_threshold
      norm_num
      ring
    linarith
  · intro c ξ hc hξ
    dsimp only
    let n : ℕ := Nat.ceil (91 * ξ / Real.sqrt c) + 1
    have hn1 : 1 ≤ n := Nat.succ_le_succ (Nat.zero_le _)
    have hsc_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
    have hn_ge : 91 * ξ / Real.sqrt c ≤ (n : ℝ) := by
      have h1 : 91 * ξ / Real.sqrt c ≤ (Nat.ceil (91 * ξ / Real.sqrt c) : ℝ) :=
        Nat.le_ceil _
      have h2 : (Nat.ceil (91 * ξ / Real.sqrt c) : ℝ) ≤ (n : ℝ) := by
        dsimp [n]; push_cast; linarith
      exact h1.trans h2
    have h182 : 182 * ξ / Real.sqrt c = 2 * (91 * ξ / Real.sqrt c) := by ring
    have h2n_gt : 182 * ξ / Real.sqrt c < 2 * (n : ℝ) + 1 := by
      rw [h182]
      linarith
    have h2n2_gt : 182 * ξ / Real.sqrt c < 2 * (n : ℝ) + 2 := by linarith
    have hden_pos : 0 < (2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 2) := by positivity
    have hsq_lt : (182 * ξ / Real.sqrt c) ^ 2 < (2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 2) := by
      have hpos_l : 0 < 182 * ξ / Real.sqrt c := div_pos (by positivity) hsc_pos
      nlinarith
    have h33124 : (182 * ξ / Real.sqrt c) ^ 2 = 33124 * ξ ^ 2 / c := by
      rw [div_pow, mul_pow, Real.sq_sqrt hc.le]
      ring
    have hden_big : 32768 * ξ ^ 2 / c < (2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 2) := by
      have hξ2c : 0 < ξ ^ 2 / c := by positivity
      have hlt : 32768 * ξ ^ 2 / c < 33124 * ξ ^ 2 / c := by
        rw [mul_div_assoc, mul_div_assoc]
        linarith
      linarith
    have hth : heatBath4D_inverseSquare_threshold n < (1 / 2 : ℝ) * (c / ξ ^ 2) := by
      unfold heatBath4D_inverseSquare_threshold
      rw [div_lt_iff₀ hden_pos]
      have hmul := (div_lt_iff₀ hc).mp
        (by linarith : 32768 * ξ ^ 2 / c < (2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 2))
      have hξ2_pos : 0 < ξ ^ 2 := sq_pos_of_pos hξ
      have hdiv := (lt_div_iff₀ hξ2_pos).mpr
        (by linarith : 32768 * ξ ^ 2 < (2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 2) * c)
      have hrew : (1 / 2 : ℝ) * (c / ξ ^ 2) * ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 2)) =
          ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 2) * c / ξ ^ 2) / 2 := by ring
      linarith
    refine ⟨hn1, hth, fun {γ_box} hγ ↦ ?_⟩
    linarith
  · intro L _ x y μ₁ μ₂ ⟨ρ, hρ⟩ z pq
    dsimp only
    rintro ⟨hx, hy⟩
    have hsite_in : ∀ (w : Site4D (fun _ : Fin 4 ↦ L)) (ν : Fin 4),
        plaqContainsLink4D_ikbw z pq (w, ν) → w ρ - z ρ = 0 ∨ w ρ - z ρ = 1 := by
      intro w ν hw
      rcases hw with h | h | h | h
      · exact shiftSite4D_sub_mem_unit_ikbw z w pq.1.1 (Or.inl (Prod.mk.inj h).1) ρ
      · exact shiftSite4D_sub_mem_unit_ikbw z w pq.1.1 (Or.inr (Prod.mk.inj h).1) ρ
      · exact shiftSite4D_sub_mem_unit_ikbw z w pq.1.2 (Or.inr (Prod.mk.inj h).1) ρ
      · exact shiftSite4D_sub_mem_unit_ikbw z w pq.1.2 (Or.inl (Prod.mk.inj h).1) ρ
    have hx' := hsite_in x μ₁ hx
    have hy' := hsite_in y μ₂ hy
    apply hρ
    have hdiff : y ρ - x ρ = (y ρ - z ρ) - (x ρ - z ρ) := by ring
    rw [hdiff]
    rcases hy' with h1 | h1 <;> rcases hx' with h2 | h2 <;> simp [h1, h2]

/-- **`IKBW2b` (`gaussianDirichlet_inverseSquare_marginality_foil`):**
    Massless Gaussian / `4D U(1)` Dirichlet-gap marginality foil (`Reading Log §54.2`, `§54.8 (3)`):
    for every `n ≥ 1` (`m = 2 n`), the 1D Dirichlet Laplacian gap `2 - 2 cos(π / (2 n + 2))`
    satisfies `0 < 2 - 2 cos(π/(2n+2)) ≤ π²/(2n+2)² < heatBath4D_inverseSquare_threshold n`,
    showing the inverse-square criterion never falsely fires on massless free fields. -/
theorem gaussianDirichlet_inverseSquare_marginality_foil {n : ℕ} (hn : 1 ≤ n) :
    0 < 2 - 2 * Real.cos (Real.pi / (2 * (n : ℝ) + 2)) ∧
    2 - 2 * Real.cos (Real.pi / (2 * (n : ℝ) + 2)) ≤
      Real.pi ^ 2 / (2 * (n : ℝ) + 2) ^ 2 ∧
    Real.pi ^ 2 / (2 * (n : ℝ) + 2) ^ 2 < heatBath4D_inverseSquare_threshold n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let θ : ℝ := Real.pi / (2 * (n : ℝ) + 2)
  have hden_pos : 0 < 2 * (n : ℝ) + 2 := by linarith
  have hθ_pos : 0 < θ := div_pos Real.pi_pos hden_pos
  have hθ_lt_pi : θ < Real.pi := by
    dsimp [θ]
    rw [div_lt_iff₀ hden_pos]
    nlinarith [Real.pi_pos]
  have hcos_lt1 : Real.cos θ < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le)
      ⟨hθ_pos.le, hθ_lt_pi.le⟩ hθ_pos
  have hpos : 0 < 2 - 2 * Real.cos θ := by linarith
  have hcos_eq : 2 - 2 * Real.cos θ = 4 * (Real.sin (θ / 2)) ^ 2 := by
    have h2 : θ = 2 * (θ / 2) := by ring
    conv_lhs => rw [h2, Real.cos_two_mul']
    have hsq := Real.sin_sq_add_cos_sq (θ / 2)
    linarith
  have hsin_le : (Real.sin (θ / 2)) ^ 2 ≤ (θ / 2) ^ 2 := by
    have habs : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
    have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
    simpa [sq_abs] using hsq
  have hquad : 2 - 2 * Real.cos θ ≤ Real.pi ^ 2 / (2 * (n : ℝ) + 2) ^ 2 := by
    rw [hcos_eq]
    have hrew : 4 * (θ / 2) ^ 2 = Real.pi ^ 2 / (2 * (n : ℝ) + 2) ^ 2 := by
      dsimp [θ]
      field_simp
      ring
    linarith
  have hlt_th : Real.pi ^ 2 / (2 * (n : ℝ) + 2) ^ 2 < heatBath4D_inverseSquare_threshold n := by
    unfold heatBath4D_inverseSquare_threshold
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    have hpi2 : Real.pi ^ 2 < 16 := by nlinarith [Real.pi_pos]
    have hden1 : 0 < 2 * (n : ℝ) + 1 := by linarith
    have hle_den : (2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 2) ≤ (2 * (n : ℝ) + 2) ^ 2 := by
      nlinarith
    have hstep1 : Real.pi ^ 2 / (2 * (n : ℝ) + 2) ^ 2 <
        16 / (2 * (n : ℝ) + 2) ^ 2 := div_lt_div_of_pos_right hpi2 (sq_pos_of_pos hden_pos)
    have hstep2 : 16 / (2 * (n : ℝ) + 2) ^ 2 ≤
        16 / ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 2)) :=
      div_le_div_of_nonneg_left (by norm_num) (mul_pos hden1 hden_pos) hle_den
    have hstep3 : 16 / ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 2)) <
        16384 / ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 2)) :=
      div_lt_div_of_pos_right (by norm_num) (mul_pos hden1 hden_pos)
    linarith
  exact ⟨hpos, hquad, hlt_th⟩

/-! ## Section 3 (`IKBW3`): Pinned-Box Positive-Definiteness Reduction, Current Bound & Foils -/

/-- **`IKBW3a` (`pinnedBox_posDef_of_reflection` — `Reading Log §50.3 (c)`):**
    If a boundary-holonomy partition function `Z : G → ℝ` admits a reflection-positivity
    factorization `Z (v * u⁻¹) = inner ℝ (Ψ u) (Ψ v)` in a real inner product space `E`, then:
    1. `Z` is positive definite: `0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * Z (u j * (u i)⁻¹)`;
    2. `0 ≤ Z 1` and `∀ g : G, |Z g| ≤ Z 1`. -/
theorem pinnedBox_posDef_of_reflection
    {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Ψ : G → E) (Z : G → ℝ)
    (hZ : ∀ u v : G, Z (v * u⁻¹) = inner ℝ (Ψ u) (Ψ v)) :
    (∀ {ι : Type*} (s : Finset ι) (c : ι → ℝ) (u : ι → G),
      0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * Z (u j * (u i)⁻¹)) ∧
    0 ≤ Z 1 ∧
    (∀ g : G, |Z g| ≤ Z 1) := by
  refine ⟨fun {ι} s c u ↦ ?_, ?_⟩
  · have hnorm : ‖∑ i ∈ s, c i • Ψ (u i)‖ ^ 2 =
        ∑ i ∈ s, ∑ j ∈ s, c i * c j * Z (u j * (u i)⁻¹) := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, hZ]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [real_inner_comm]
      ring
    rw [← hnorm]
    exact sq_nonneg _
  have hZ1_eq : ∀ g : G, Z 1 = ‖Ψ g‖ ^ 2 := fun g ↦ by
    have h1 := hZ g g
    rw [mul_inv_cancel, real_inner_self_eq_norm_sq] at h1
    exact h1
  have hZ1_nn : 0 ≤ Z 1 := by rw [hZ1_eq (1 : G)]; exact sq_nonneg _
  have hle : ∀ g : G, |Z g| ≤ Z 1 := fun g ↦ by
    have hg : Z g = inner ℝ (Ψ 1) (Ψ g) := by
      have h1 := hZ 1 g
      simpa using h1
    rw [hg]
    have hcs := abs_real_inner_le_norm (Ψ 1) (Ψ g)
    have hn1 : ‖Ψ 1‖ = Real.sqrt (Z 1) := by
      rw [hZ1_eq (1 : G), Real.sqrt_sq (norm_nonneg _)]
    have hng : ‖Ψ g‖ = Real.sqrt (Z 1) := by
      rw [hZ1_eq g, Real.sqrt_sq (norm_nonneg _)]
    rw [hn1, hng, Real.mul_self_sqrt hZ1_nn] at hcs
    exact hcs
  exact ⟨hZ1_nn, hle⟩

private def su2CharCosSum_ikbw (m : ℕ) (θ : ℝ) : ℝ :=
  ∑ r ∈ Finset.range (m + 1), Real.cos (((m : ℝ) - 2 * (r : ℝ)) * θ)

private lemma su2CharCosSum_zero_ikbw (m : ℕ) :
    su2CharCosSum_ikbw m 0 = (m : ℝ) + 1 := by
  unfold su2CharCosSum_ikbw
  simp

private lemma su2CharCosSum_pi_ikbw (m : ℕ) :
    su2CharCosSum_ikbw m Real.pi = (-1 : ℝ) ^ m * ((m : ℝ) + 1) := by
  unfold su2CharCosSum_ikbw
  have hterm : ∀ r ∈ Finset.range (m + 1),
      Real.cos (((m : ℝ) - 2 * (r : ℝ)) * Real.pi) = (-1 : ℝ) ^ m := by
    intro r _
    have hrew : ((m : ℝ) - 2 * (r : ℝ)) * Real.pi =
        (m : ℝ) * Real.pi - (r : ℝ) * (2 * Real.pi) := by ring
    rw [hrew, Real.cos_sub_nat_mul_two_pi, Real.cos_nat_mul_pi]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

private lemma sum_sq_symm_ikbw (m : ℕ) :
    ∑ r ∈ Finset.range (m + 1), ((m : ℝ) - 2 * (r : ℝ)) ^ 2 =
      (m : ℝ) * ((m : ℝ) + 1) * ((m : ℝ) + 2) / 3 := by
  have hsum1 : ∑ r ∈ Finset.range (m + 1), (r : ℝ) = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
    induction m with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  have hsum2 : ∑ r ∈ Finset.range (m + 1), (r : ℝ) ^ 2 =
      (m : ℝ) * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) / 6 := by
    have key : ∀ k : ℕ, ∑ r ∈ Finset.range (k + 1), (r : ℝ) ^ 2 =
        (k : ℝ) * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) / 6 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
    exact key m
  have hexp : ∑ r ∈ Finset.range (m + 1), ((m : ℝ) - 2 * (r : ℝ)) ^ 2 =
      (∑ _r ∈ Finset.range (m + 1), (m : ℝ) ^ 2) -
        4 * (m : ℝ) * (∑ r ∈ Finset.range (m + 1), (r : ℝ)) +
        4 * (∑ r ∈ Finset.range (m + 1), (r : ℝ) ^ 2) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hexp, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hsum1, hsum2]
  push_cast
  ring

private lemma su2CharCosSum_hasDeriv2_ikbw (m : ℕ) (θ : ℝ) :
    HasDerivAt (su2CharCosSum_ikbw m)
      (-∑ r ∈ Finset.range (m + 1),
        ((m : ℝ) - 2 * (r : ℝ)) * Real.sin (((m : ℝ) - 2 * (r : ℝ)) * θ)) θ ∧
    HasDerivAt
      (fun t ↦ -∑ r ∈ Finset.range (m + 1),
        ((m : ℝ) - 2 * (r : ℝ)) * Real.sin (((m : ℝ) - 2 * (r : ℝ)) * t))
      (-∑ r ∈ Finset.range (m + 1),
        ((m : ℝ) - 2 * (r : ℝ)) ^ 2 * Real.cos (((m : ℝ) - 2 * (r : ℝ)) * θ)) θ := by
  constructor
  · have h1 : HasDerivAt (fun t ↦ ∑ r ∈ Finset.range (m + 1),
        Real.cos (((m : ℝ) - 2 * (r : ℝ)) * t))
        (∑ r ∈ Finset.range (m + 1),
          -(((m : ℝ) - 2 * (r : ℝ)) * Real.sin (((m : ℝ) - 2 * (r : ℝ)) * θ))) θ := by
      refine HasDerivAt.fun_sum fun r _ ↦ ?_
      have hl : HasDerivAt (fun t : ℝ ↦ ((m : ℝ) - 2 * (r : ℝ)) * t)
          ((m : ℝ) - 2 * (r : ℝ)) θ := by
        simpa only [id_eq, mul_one] using (hasDerivAt_id θ).const_mul ((m : ℝ) - 2 * (r : ℝ))
      have hc : HasDerivAt (fun t : ℝ ↦ Real.cos (((m : ℝ) - 2 * (r : ℝ)) * t))
          (-Real.sin (((m : ℝ) - 2 * (r : ℝ)) * θ) * ((m : ℝ) - 2 * (r : ℝ))) θ :=
        (Real.hasDerivAt_cos (((m : ℝ) - 2 * (r : ℝ)) * θ)).comp θ hl
      exact hc.congr_deriv (by ring)
    rw [Finset.sum_neg_distrib] at h1
    exact h1
  · have h2 : HasDerivAt (fun t ↦ ∑ r ∈ Finset.range (m + 1),
        ((m : ℝ) - 2 * (r : ℝ)) * Real.sin (((m : ℝ) - 2 * (r : ℝ)) * t))
        (∑ r ∈ Finset.range (m + 1),
          ((m : ℝ) - 2 * (r : ℝ)) ^ 2 * Real.cos (((m : ℝ) - 2 * (r : ℝ)) * θ)) θ := by
      refine HasDerivAt.fun_sum fun r _ ↦ ?_
      have hl : HasDerivAt (fun t : ℝ ↦ ((m : ℝ) - 2 * (r : ℝ)) * t)
          ((m : ℝ) - 2 * (r : ℝ)) θ := by
        simpa only [id_eq, mul_one] using (hasDerivAt_id θ).const_mul ((m : ℝ) - 2 * (r : ℝ))
      have hs : HasDerivAt
          (fun t : ℝ ↦ ((m : ℝ) - 2 * (r : ℝ)) * Real.sin (((m : ℝ) - 2 * (r : ℝ)) * t))
          (((m : ℝ) - 2 * (r : ℝ)) *
            (Real.cos (((m : ℝ) - 2 * (r : ℝ)) * θ) * ((m : ℝ) - 2 * (r : ℝ)))) θ :=
        ((Real.hasDerivAt_sin (((m : ℝ) - 2 * (r : ℝ)) * θ)).comp θ hl).const_mul
          ((m : ℝ) - 2 * (r : ℝ))
      exact hs.congr_deriv (by ring)
    exact h2.neg

/-- **`IKBW3b` (`su2_pinnedBox_twist_le_two_kappa` — `Reading Log §50.3 (d)`):**
    For every nonnegative finite `SU(2)` spin-character sum
    `Z(θ) = ∑ m ∈ s, c m * χ_{m/2}(θ)` (`c m ≥ 0`, `Z 0 > 0`):
    1. `deriv Z 0 = 0` and
       `κ := -(deriv (deriv Z) 0 / Z 0) = (4 / 3) * ∑ m ∈ s, ((m / 2) * (m / 2 + 1)) * p_m`
       where `p_m := c m * (m + 1) / Z 0` sums to `1`;
    2. `1 - Z Real.pi / Z 0 = 2 * ∑ m ∈ s.filter Odd, p_m ≤ 2 * κ` unconditionally;
    3. **Sharpness at `j = 1/2` (`m = 1`):** for `s = {1}`, `c 1 = 1`, `κ = 1` and
       `1 - Z Real.pi / Z 0 = 2 = 2 * κ`. -/
theorem su2_pinnedBox_twist_le_two_kappa
    (s : Finset ℕ) (c : ℕ → ℝ) (hc : ∀ m ∈ s, 0 ≤ c m)
    (hZ0_pos : 0 < ∑ m ∈ s, c m * ((m : ℝ) + 1)) :
    let Z : ℝ → ℝ := fun θ ↦
      ∑ m ∈ s, c m * (∑ r ∈ Finset.range (m + 1), Real.cos (((m : ℝ) - 2 * (r : ℝ)) * θ))
    let p : ℕ → ℝ := fun m ↦ c m * ((m : ℝ) + 1) / Z 0
    let κ : ℝ := -(deriv (deriv Z) 0 / Z 0)
    Z 0 = ∑ m ∈ s, c m * ((m : ℝ) + 1) ∧
    (∑ m ∈ s, p m) = 1 ∧
    deriv Z 0 = 0 ∧
    κ = (4 / 3 : ℝ) * ∑ m ∈ s, (((m : ℝ) / 2) * ((m : ℝ) / 2 + 1)) * p m ∧
    1 - Z Real.pi / Z 0 = 2 * ∑ m ∈ s.filter Odd, p m ∧
    1 - Z Real.pi / Z 0 ≤ 2 * κ ∧
    (let Z_half : ℝ → ℝ := fun θ ↦
        ∑ r ∈ Finset.range 2, Real.cos (((1 : ℝ) - 2 * (r : ℝ)) * θ);
      -(deriv (deriv Z_half) 0 / Z_half 0) = 1 ∧
      1 - Z_half Real.pi / Z_half 0 = 2 * (-(deriv (deriv Z_half) 0 / Z_half 0))) := by
  dsimp only
  let Z : ℝ → ℝ := fun θ ↦ ∑ m ∈ s, c m * su2CharCosSum_ikbw m θ
  let Z' : ℝ → ℝ := fun θ ↦
    ∑ m ∈ s, c m * (-∑ r ∈ Finset.range (m + 1),
      ((m : ℝ) - 2 * (r : ℝ)) * Real.sin (((m : ℝ) - 2 * (r : ℝ)) * θ))
  let Z'' : ℝ → ℝ := fun θ ↦
    ∑ m ∈ s, c m * (-∑ r ∈ Finset.range (m + 1),
      ((m : ℝ) - 2 * (r : ℝ)) ^ 2 * Real.cos (((m : ℝ) - 2 * (r : ℝ)) * θ))
  have hZ0 : Z 0 = ∑ m ∈ s, c m * ((m : ℝ) + 1) := by
    dsimp [Z]
    refine Finset.sum_congr rfl fun m _ ↦ by rw [su2CharCosSum_zero_ikbw]
  have hZ0p : 0 < Z 0 := hZ0.symm ▸ hZ0_pos
  have hp_sum : (∑ m ∈ s, c m * ((m : ℝ) + 1) / Z 0) = 1 := by
    rw [← Finset.sum_div, ← hZ0, div_self hZ0p.ne']
  have hd1 : ∀ θ : ℝ, HasDerivAt Z (Z' θ) θ := fun θ ↦ by
    dsimp [Z, Z']
    exact HasDerivAt.fun_sum fun m _ ↦ (su2CharCosSum_hasDeriv2_ikbw m θ).1.const_mul (c m)
  have hd2 : ∀ θ : ℝ, HasDerivAt Z' (Z'' θ) θ := fun θ ↦ by
    dsimp [Z', Z'']
    exact HasDerivAt.fun_sum fun m _ ↦ (su2CharCosSum_hasDeriv2_ikbw m θ).2.const_mul (c m)
  have hderiv1 : deriv Z = Z' := funext fun θ ↦ (hd1 θ).deriv
  have hderiv1_0 : deriv Z 0 = 0 := by
    rw [hderiv1]
    dsimp [Z']
    simp
  have hderiv2_0 : deriv (deriv Z) 0 =
      -∑ m ∈ s, c m * ((m : ℝ) * ((m : ℝ) + 1) * ((m : ℝ) + 2) / 3) := by
    rw [hderiv1, (hd2 0).deriv]
    dsimp [Z'']
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [mul_zero, Real.cos_zero, mul_one]
    rw [sum_sq_symm_ikbw m]
    ring
  have hκ : -(deriv (deriv Z) 0 / Z 0) =
      (4 / 3 : ℝ) * ∑ m ∈ s, (((m : ℝ) / 2) * ((m : ℝ) / 2 + 1)) * (c m * ((m : ℝ) + 1) / Z 0) := by
    rw [hderiv2_0, neg_div, neg_neg, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  have hZpi : Z Real.pi = ∑ m ∈ s, (-1 : ℝ) ^ m * (c m * ((m : ℝ) + 1)) := by
    dsimp [Z]
    refine Finset.sum_congr rfl fun m _ ↦ by rw [su2CharCosSum_pi_ikbw]; ring
  have htwist : 1 - Z Real.pi / Z 0 =
      2 * ∑ m ∈ s.filter Odd, (c m * ((m : ℝ) + 1) / Z 0) := by
    have hone : (1 : ℝ) - Z Real.pi / Z 0 =
        (∑ m ∈ s, c m * ((m : ℝ) + 1) / Z 0) - Z Real.pi / Z 0 := by rw [hp_sum]
    rw [hone, hZpi, Finset.sum_div, ← Finset.sum_sub_distrib, Finset.mul_sum,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hodd : Odd m
    · rw [ite_eq_left hodd, hodd.neg_one_pow]
      ring
    · have heven : Even m := Nat.not_odd_iff_even.mp hodd
      rw [ite_eq_right hodd, heven.neg_one_pow]
      ring
  have hle : 1 - Z Real.pi / Z 0 ≤ 2 * (-(deriv (deriv Z) 0 / Z 0)) := by
    rw [htwist, hκ, Finset.sum_filter, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm ↦ ?_
    have hpm_nn : 0 ≤ c m * ((m : ℝ) + 1) / Z 0 :=
      div_nonneg (mul_nonneg (hc m hm) (by positivity)) hZ0p.le
    by_cases hodd : Odd m
    · rw [ite_eq_left hodd]
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by
        rcases hodd with ⟨k, rfl⟩
        push_cast; linarith
      have hcas : (1 : ℝ) ≤ (4 / 3 : ℝ) * (((m : ℝ) / 2) * ((m : ℝ) / 2 + 1)) := by nlinarith
      nlinarith
    · rw [ite_eq_right hodd, mul_zero]
      have hcas_nn : 0 ≤ (4 / 3 : ℝ) * (((m : ℝ) / 2) * ((m : ℝ) / 2 + 1)) := by positivity
      nlinarith
  have hsharp :
      let Z_half : ℝ → ℝ := fun θ ↦
        ∑ r ∈ Finset.range 2, Real.cos (((1 : ℝ) - 2 * (r : ℝ)) * θ);
      -(deriv (deriv Z_half) 0 / Z_half 0) = 1 ∧
      1 - Z_half Real.pi / Z_half 0 = 2 * (-(deriv (deriv Z_half) 0 / Z_half 0)) := by
    intro Z_half
    have hZh : Z_half = su2CharCosSum_ikbw 1 := by
      funext θ
      simp [Z_half, su2CharCosSum_ikbw]
    have h0 : Z_half 0 = 2 := by
      rw [hZh, su2CharCosSum_zero_ikbw]; norm_num
    have hpi : Z_half Real.pi = -2 := by
      rw [hZh, su2CharCosSum_pi_ikbw]; norm_num
    have hd1h : deriv Z_half = fun θ ↦
        -∑ r ∈ Finset.range (1 + 1),
          (((1 : ℕ) : ℝ) - 2 * (r : ℝ)) * Real.sin ((((1 : ℕ) : ℝ) - 2 * (r : ℝ)) * θ) := by
      rw [hZh]
      exact funext fun θ ↦ (su2CharCosSum_hasDeriv2_ikbw 1 θ).1.deriv
    have hd2h : deriv (deriv Z_half) 0 = -2 := by
      rw [hd1h, (su2CharCosSum_hasDeriv2_ikbw 1 0).2.deriv]
      norm_num [Finset.sum_range_succ]
    have hkh : -(deriv (deriv Z_half) 0 / Z_half 0) = 1 := by
      rw [hd2h, h0]; norm_num
    refine ⟨hkh, ?_⟩
    rw [hkh, hpi, h0]
    norm_num
  exact ⟨hZ0, hp_sum, hderiv1_0, hκ, htwist, hle, hsharp⟩

/-- **`IKBW3c` (`pinnedBox_twist_le_integral_meanCurrent` — `Reading Log §54.3` line 2268):**
    First-derivative current-expectation form of the pinned-box twist cost: for any differentiable
    `Z : ℝ → ℝ` with `0 < Z 0`, `∀ θ ∈ [0, π], |Z θ| ≤ Z 0` (from positive definiteness `IKBW3a`),
    and continuous `meanCurrent : ℝ → ℝ` satisfying `HasDerivAt Z (-Z θ * meanCurrent θ) θ` on
    `[0, π]`, proves `1 - Z Real.pi / Z 0 ≤ ∫ θ in (0 : ℝ)..Real.pi, |meanCurrent θ|`. -/
theorem pinnedBox_twist_le_integral_meanCurrent
    (Z meanCurrent : ℝ → ℝ)
    (hZ0 : 0 < Z 0)
    (hZ_bd : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, |Z θ| ≤ Z 0)
    (hZ_deriv : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, HasDerivAt Z (-Z θ * meanCurrent θ) θ)
    (hJ_cont : ContinuousOn meanCurrent (Set.Icc (0 : ℝ) Real.pi)) :
    1 - Z Real.pi / Z 0 ≤ ∫ θ in (0 : ℝ)..Real.pi, |meanCurrent θ| := by
  have hpi : (0 : ℝ) ≤ Real.pi := Real.pi_pos.le
  have hZ_cont : ContinuousOn Z (Set.Icc (0 : ℝ) Real.pi) :=
    fun θ hθ ↦ (hZ_deriv θ hθ).continuousAt.continuousWithinAt
  have hprod_cont : ContinuousOn (fun θ ↦ -Z θ * meanCurrent θ) (Set.Icc (0 : ℝ) Real.pi) :=
    (hZ_cont.neg).mul hJ_cont
  have hprod_int : IntervalIntegrable (fun θ ↦ -Z θ * meanCurrent θ) volume 0 Real.pi :=
    hprod_cont.intervalIntegrable_of_Icc hpi
  have hftc : (∫ θ in (0 : ℝ)..Real.pi, (-Z θ * meanCurrent θ)) = Z Real.pi - Z 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun θ hθ ↦ hZ_deriv θ (by rwa [Set.uIcc_of_le hpi] at hθ)) hprod_int
  have hZ_sub : Z 0 - Z Real.pi = ∫ θ in (0 : ℝ)..Real.pi, Z θ * meanCurrent θ := by
    have hneg : (∫ θ in (0 : ℝ)..Real.pi, (-Z θ * meanCurrent θ)) =
        -(∫ θ in (0 : ℝ)..Real.pi, Z θ * meanCurrent θ) := by
      have heq : (fun θ ↦ -Z θ * meanCurrent θ) = fun θ ↦ -(Z θ * meanCurrent θ) :=
        funext fun _ ↦ by ring
      rw [heq, intervalIntegral.integral_neg]
    linarith
  have hzm_int : IntervalIntegrable (fun θ ↦ Z θ * meanCurrent θ) volume 0 Real.pi :=
    (hZ_cont.mul hJ_cont).intervalIntegrable_of_Icc hpi
  have hmaj_int : IntervalIntegrable (fun θ ↦ Z 0 * |meanCurrent θ|) volume 0 Real.pi :=
    (continuousOn_const.mul hJ_cont.abs).intervalIntegrable_of_Icc hpi
  have hle_int : (∫ θ in (0 : ℝ)..Real.pi, Z θ * meanCurrent θ) ≤
      ∫ θ in (0 : ℝ)..Real.pi, Z 0 * |meanCurrent θ| := by
    refine intervalIntegral.integral_mono_on hpi hzm_int hmaj_int fun θ hθ ↦ ?_
    calc Z θ * meanCurrent θ
        ≤ |Z θ * meanCurrent θ| := le_abs_self _
      _ = |Z θ| * |meanCurrent θ| := abs_mul _ _
      _ ≤ Z 0 * |meanCurrent θ| := mul_le_mul_of_nonneg_right (hZ_bd θ hθ) (abs_nonneg _)
  rw [intervalIntegral.integral_const_mul] at hle_int
  have hdiv := div_le_div_of_nonneg_right (hZ_sub.symm ▸ hle_int) hZ0.le
  rw [sub_div, div_self hZ0.ne', mul_div_cancel_left₀ _ hZ0.ne'] at hdiv
  exact hdiv

/-- **`IKBW3d` (`pinnedBox_so3_u1_foils_50_7` — `Reading Log §50.7`):**
    Foil separations for the pinned-box reduction:
    1. **`SO(3)` (even-`m` integer-spin spectrum only):** `Z Real.pi = Z 0`, so
       `1 - Z Real.pi / Z 0 = 0` identically (no half-odd classes exist);
    2. **`U(1)` / large-stiffness vacuity:** whenever `|Z Real.pi| ≤ Z 0`, `0 < Z 0`, and `1 ≤ κ`,
       `1 - Z Real.pi / Z 0 ≤ 2 ≤ 2 * κ` holds trivially with no confinement information. -/
theorem pinnedBox_so3_u1_foils_50_7 :
    (∀ (s : Finset ℕ) (c : ℕ → ℝ), (∀ m ∈ s, Even m) →
      (∑ m ∈ s, c m * (∑ r ∈ Finset.range (m + 1), Real.cos (((m : ℝ) - 2 * (r : ℝ)) * Real.pi))) =
      ∑ m ∈ s, c m * ((m : ℝ) + 1)) ∧
    (∀ {Z0 Zpi κ : ℝ}, 0 < Z0 → |Zpi| ≤ Z0 → 1 ≤ κ →
      1 - Zpi / Z0 ≤ 2 ∧ 2 ≤ 2 * κ ∧ 1 - Zpi / Z0 ≤ 2 * κ) := by
  constructor
  · intro s c heven
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    change c m * su2CharCosSum_ikbw m Real.pi = c m * ((m : ℝ) + 1)
    rw [su2CharCosSum_pi_ikbw m, (heven m hm).neg_one_pow, one_mul]
  · intro Z0 Zpi κ hZ0 hbd hκ
    have h1 : -Z0 ≤ Zpi := (abs_le.mp hbd).1
    have h2 : -(Zpi / Z0) ≤ 1 := by
      rw [← neg_div, div_le_one hZ0]
      linarith
    exact ⟨by linarith, by linarith, by linarith⟩

/-! ## Section 4 (`IKBW4`): Finite-Volume `linkHaar4D` Bismut–Elworthy–Li Ward Identity,
    Non-Symmetry Gaussian Attainment, & `O(β N²)` Seagull-Loss Obstruction -/

private def linkRightShift_ikbw {G : Type*} [Group G] {N : Fin 4 → ℕ}
    (e₀ : Link4D N) (γ : ℝ → G) (t : ℝ) (U : Link4D N → G) : Link4D N → G :=
  fun e ↦ if e = e₀ then U e * γ t else U e

private def linkRightShiftEquiv_ikbw {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} (e₀ : Link4D N) (g : G) :
    (Link4D N → G) ≃ᵐ (Link4D N → G) :=
  { toFun := fun U e ↦ if e = e₀ then U e * g else U e
    invFun := fun U e ↦ if e = e₀ then U e * g⁻¹ else U e
    left_inv := fun U ↦ by
      funext e; by_cases he : e = e₀ <;> simp [he, mul_assoc]
    right_inv := fun U ↦ by
      funext e; by_cases he : e = e₀ <;> simp [he, mul_assoc]
    measurable_toFun := Measurable.of_eval fun e ↦ by
      by_cases he : e = e₀
      · have h : Measurable fun U : Link4D N → G ↦ U e * g :=
          (continuous_mul_const g).measurable.comp (measurable_pi_apply e)
        simpa [he] using h
      · have h : Measurable fun U : Link4D N → G ↦ U e := measurable_pi_apply e
        simpa [he] using h
    measurable_invFun := Measurable.of_eval fun e ↦ by
      by_cases he : e = e₀
      · have h : Measurable fun U : Link4D N → G ↦ U e * g⁻¹ :=
          (continuous_mul_const g⁻¹).measurable.comp (measurable_pi_apply e)
        simpa [he] using h
      · have h : Measurable fun U : Link4D N → G ↦ U e := measurable_pi_apply e
        simpa [he] using h }

private lemma measurePreserving_linkRightShift_ikbw
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (e₀ : Link4D N) (γ : ℝ → G) (t : ℝ) :
    MeasurePreserving (linkRightShiftEquiv_ikbw e₀ (γ t)) (linkHaar4D G N) (linkHaar4D G N) := by
  have hmeas : Measurable (linkRightShiftEquiv_ikbw e₀ (γ t) :
      (Link4D N → G) → (Link4D N → G)) := (linkRightShiftEquiv_ikbw e₀ (γ t)).measurable
  refine ⟨hmeas, ?_⟩
  unfold linkHaar4D
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : (linkRightShiftEquiv_ikbw e₀ (γ t)) ⁻¹' (Set.univ.pi s) =
      Set.univ.pi fun e : Link4D N ↦
        (fun u : G ↦ (1 : G) * u * (if e = e₀ then γ t else 1)) ⁻¹' (s e) := by
    ext U
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]
    refine forall_congr' fun e ↦ ?_
    change (if e = e₀ then U e * γ t else U e) ∈ s e ↔
      1 * U e * (if e = e₀ then γ t else 1) ∈ s e
    by_cases he : e = e₀ <;> simp [he]
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  have hmp_e := measurePreserving_bilateral_mul G (1 : G) (if e = e₀ then γ t else 1)
  exact hmp_e.measure_preimage (hs e).nullMeasurableSet

private lemma haar_ibp_negAction_singleLink_ikbw
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (e₀ : Link4D N) (γ : ℝ → G) (hγ0 : γ 0 = 1)
    (F S : (Link4D N → G) → ℝ) (hF_cont : Continuous F) (hS_cont : Continuous S)
    (F'_t S'_t : ℝ → (Link4D N → G) → ℝ) (F' S' : (Link4D N → G) → ℝ)
    {δ CF CS : ℝ} (hδ : 0 < δ) (hCF : 0 ≤ CF) (hCS : 0 ≤ CS)
    (hF'_m : Measurable F') (hS'_m : Measurable S')
    (hF'_0 : ∀ U, F'_t 0 U = F' U) (hS'_0 : ∀ U, S'_t 0 U = S' U)
    (hF_d : ∀ U, ∀ t ∈ Metric.ball (0 : ℝ) δ,
      HasDerivAt (fun τ ↦ F (linkRightShift_ikbw e₀ γ τ U)) (F'_t t U) t)
    (hS_d : ∀ U, ∀ t ∈ Metric.ball (0 : ℝ) δ,
      HasDerivAt (fun τ ↦ S (linkRightShift_ikbw e₀ γ τ U)) (S'_t t U) t)
    (hF'_bd : ∀ U, ∀ t ∈ Metric.ball (0 : ℝ) δ, |F'_t t U| ≤ CF)
    (hS'_bd : ∀ U, ∀ t ∈ Metric.ball (0 : ℝ) δ, |S'_t t U| ≤ CS) :
    ∫ U, (F' U - F U * S' U) * Real.exp (-S U) ∂(linkHaar4D G N) = 0 := by
  let μ := linkHaar4D G N
  let Φ : ℝ → (Link4D N → G) → ℝ := fun t U ↦
    F (linkRightShift_ikbw e₀ γ t U) * Real.exp (-S (linkRightShift_ikbw e₀ γ t U))
  let Φ' : ℝ → (Link4D N → G) → ℝ := fun t U ↦
    (F'_t t U - F (linkRightShift_ikbw e₀ γ t U) * S'_t t U) *
      Real.exp (-S (linkRightShift_ikbw e₀ γ t U))
  have hshift0 : ∀ U : Link4D N → G, linkRightShift_ikbw e₀ γ 0 U = U := fun U ↦ by
    funext e; unfold linkRightShift_ikbw; by_cases he : e = e₀ <;> simp [he, hγ0]
  have hne : (Set.univ : Set (Link4D N → G)).Nonempty := ⟨fun _ ↦ 1, Set.mem_univ _⟩
  obtain ⟨U_F, _, hmaxF⟩ := isCompact_univ.exists_isMaxOn hne
    (continuous_abs.comp hF_cont).continuousOn
  obtain ⟨U_S, _, hmaxS⟩ := isCompact_univ.exists_isMaxOn hne hS_cont.neg.continuousOn
  set MF : ℝ := |F U_F|
  set MS : ℝ := -S U_S
  have hMF_nn : 0 ≤ MF := abs_nonneg _
  have hF_le : ∀ U, |F U| ≤ MF := fun U ↦ hmaxF (Set.mem_univ U)
  have hS_le : ∀ U, -S U ≤ MS := fun U ↦ hmaxS (Set.mem_univ U)
  have hΦ_meas : ∀ t : ℝ, AEStronglyMeasurable (Φ t) μ := fun t ↦ by
    have hmp := measurePreserving_linkRightShift_ikbw (G := G) (N := N) e₀ γ t
    exact ((hF_cont.measurable.mul (Real.continuous_exp.measurable.comp
      hS_cont.neg.measurable)).comp hmp.measurable).aestronglyMeasurable
  have hΦ_int0 : Integrable (Φ 0) μ := by
    have heq : Φ 0 = fun U ↦ F U * Real.exp (-S U) := funext fun U ↦ by simp [Φ, hshift0]
    rw [heq]
    exact (hF_cont.mul (Real.continuous_exp.comp hS_cont.neg)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hΦ'_0 : Φ' 0 = fun U ↦ (F' U - F U * S' U) * Real.exp (-S U) :=
    funext fun U ↦ by simp [Φ', hshift0, hF'_0, hS'_0]
  have hΦ'_meas0 : AEStronglyMeasurable (Φ' 0) μ := by
    rw [hΦ'_0]
    exact ((hF'_m.sub (hF_cont.measurable.mul hS'_m)).mul
      (Real.continuous_exp.measurable.comp hS_cont.neg.measurable)).aestronglyMeasurable
  have hΦ_diff : ∀ᵐ U ∂μ, ∀ t ∈ Metric.ball (0 : ℝ) δ, HasDerivAt (fun τ ↦ Φ τ U) (Φ' t U) t :=
    Filter.Eventually.of_forall fun U t ht ↦ by
      have h1 := (hF_d U t ht).mul (hS_d U t ht).neg.exp
      have hval : F'_t t U * Real.exp (-S (linkRightShift_ikbw e₀ γ t U)) +
            F (linkRightShift_ikbw e₀ γ t U) *
              (Real.exp (-S (linkRightShift_ikbw e₀ γ t U)) * -(S'_t t U)) = Φ' t U := by
        dsimp [Φ']; ring
      have h2 : HasDerivAt (fun τ ↦ Φ τ U)
          (F'_t t U * Real.exp (-S (linkRightShift_ikbw e₀ γ t U)) +
            F (linkRightShift_ikbw e₀ γ t U) *
              (Real.exp (-S (linkRightShift_ikbw e₀ γ t U)) * -(S'_t t U))) t := h1
      exact h2.congr_deriv hval
  set C_bd : ℝ := (CF + MF * CS) * Real.exp MS
  have hΦ'_bd : ∀ᵐ U ∂μ, ∀ t ∈ Metric.ball (0 : ℝ) δ, ‖Φ' t U‖ ≤ C_bd :=
    Filter.Eventually.of_forall fun U t ht ↦ by
      rw [Real.norm_eq_abs]
      dsimp [Φ']
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have h1 : |F'_t t U - F (linkRightShift_ikbw e₀ γ t U) * S'_t t U| ≤ CF + MF * CS := by
        calc |F'_t t U - F (linkRightShift_ikbw e₀ γ t U) * S'_t t U|
            ≤ |F'_t t U| + |F (linkRightShift_ikbw e₀ γ t U) * S'_t t U| := abs_sub _ _
          _ = |F'_t t U| + |F (linkRightShift_ikbw e₀ γ t U)| * |S'_t t U| := by rw [abs_mul]
          _ ≤ CF + MF * CS := add_le_add (hF'_bd U t ht)
                (mul_le_mul (hF_le _) (hS'_bd U t ht) (abs_nonneg _) hMF_nn)
      have h2 : Real.exp (-S (linkRightShift_ikbw e₀ γ t U)) ≤ Real.exp MS :=
        Real.exp_le_exp.mpr (hS_le _)
      exact mul_le_mul h1 h2 (Real.exp_pos _).le (add_nonneg hCF (mul_nonneg hMF_nn hCS))
  have hderiv_int : HasDerivAt (fun t ↦ ∫ U, Φ t U ∂μ) (∫ U, Φ' 0 U ∂μ) 0 :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := Φ) (F' := Φ')
      (x₀ := (0 : ℝ)) (bound := fun _ ↦ C_bd)
      (Metric.ball_mem_nhds 0 hδ)
      (Filter.Eventually.of_forall hΦ_meas)
      hΦ_int0 hΦ'_meas0 hΦ'_bd (integrable_const (μ := μ) C_bd) hΦ_diff).2
  have hconst_int : (fun t : ℝ ↦ ∫ U, Φ t U ∂μ) = fun _ ↦ ∫ U, F U * Real.exp (-S U) ∂μ := by
    funext t
    have hmp := measurePreserving_linkRightShift_ikbw (G := G) (N := N) e₀ γ t
    exact hmp.integral_comp' (fun U ↦ F U * Real.exp (-S U))
  have hderiv_zero : HasDerivAt (fun t : ℝ ↦ ∫ U, Φ t U ∂μ) 0 0 := by
    rw [hconst_int]; exact hasDerivAt_const 0 _
  have heq := hderiv_int.unique hderiv_zero
  rwa [hΦ'_0] at heq

/-- **`IKBW4a` (`linkHaar4D_bismut_vectorField_ward_ibp` — `#337` Item 5(b) / `Pass 109`):**
    Exact finite-volume configuration-dependent Bismut–Elworthy–Li vector-field Ward identity on
    `linkHaar4D G N` (any compact topological group `G`, any 4D torus `N`): for any continuous
    action `S`, continuous observable `J`, and configuration-dependent link-vector-field amplitudes
    `a e U` along right-shift curves `γ e` (`γ e 0 = 1`) with uniformly bounded directional
    derivatives `S'_e, J'_e, a'_e` (`div V = ∑_e a'_e`, `D_V S = ∑_e a_e S'_e`,
    `D_V J = ∑_e a_e J'_e`), proves at every finite volume (zero approximation):
    1. `0 < Z := ∫ U, exp (-S U) ∂(linkHaar4D G N)`;
    2. Exact score zero-mean: `∫ U, (D_V S U - div V U) * exp (-S U) ∂(linkHaar4D G N) = 0`;
    3. Exact Bismut–Elworthy–Li covariance identity:
       `(∫ U, (J U - E_J) * (D_V S U - div V U) * exp (-S U) ∂(linkHaar4D G N)) / Z =
        (∫ U, D_V J U * exp (-S U) ∂(linkHaar4D G N)) / Z`. -/
theorem linkHaar4D_bismut_vectorField_ward_ibp
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (γ : Link4D N → ℝ → G) (hγ0 : ∀ e, γ e 0 = 1)
    (S J : (Link4D N → G) → ℝ) (hS_cont : Continuous S) (hJ_cont : Continuous J)
    (a : Link4D N → (Link4D N → G) → ℝ) (ha_cont : ∀ e, Continuous (a e))
    (S'_t J'_t a'_t : Link4D N → ℝ → (Link4D N → G) → ℝ)
    (S' J' a' : Link4D N → (Link4D N → G) → ℝ)
    {δ CS CJ Ca : ℝ} (hδ : 0 < δ) (hCS : 0 ≤ CS) (hCJ : 0 ≤ CJ) (hCa : 0 ≤ Ca)
    (hS'_m : ∀ e, Measurable (S' e)) (hJ'_m : ∀ e, Measurable (J' e))
    (ha'_m : ∀ e, Measurable (a' e))
    (hS'_0 : ∀ e U, S'_t e 0 U = S' e U) (hJ'_0 : ∀ e U, J'_t e 0 U = J' e U)
    (ha'_0 : ∀ e U, a'_t e 0 U = a' e U)
    (hS_d : ∀ e U, ∀ t ∈ Metric.ball (0 : ℝ) δ,
      HasDerivAt (fun τ ↦ S (fun e' ↦ if e' = e then U e' * γ e τ else U e')) (S'_t e t U) t)
    (hJ_d : ∀ e U, ∀ t ∈ Metric.ball (0 : ℝ) δ,
      HasDerivAt (fun τ ↦ J (fun e' ↦ if e' = e then U e' * γ e τ else U e')) (J'_t e t U) t)
    (ha_d : ∀ e U, ∀ t ∈ Metric.ball (0 : ℝ) δ,
      HasDerivAt (fun τ ↦ a e (fun e' ↦ if e' = e then U e' * γ e τ else U e')) (a'_t e t U) t)
    (hS'_bd : ∀ e U, ∀ t ∈ Metric.ball (0 : ℝ) δ, |S'_t e t U| ≤ CS)
    (hJ'_bd : ∀ e U, ∀ t ∈ Metric.ball (0 : ℝ) δ, |J'_t e t U| ≤ CJ)
    (ha'_bd : ∀ e U, ∀ t ∈ Metric.ball (0 : ℝ) δ, |a'_t e t U| ≤ Ca) :
    let μ := linkHaar4D G N
    let W : (Link4D N → G) → ℝ := fun U ↦ Real.exp (-S U)
    let Z : ℝ := ∫ U, W U ∂μ
    let E_J : ℝ := (∫ U, J U * W U ∂μ) / Z
    let scoreV : (Link4D N → G) → ℝ := fun U ↦ ∑ e : Link4D N, (a e U * S' e U - a' e U)
    let dvJ : (Link4D N → G) → ℝ := fun U ↦ ∑ e : Link4D N, a e U * J' e U
    0 < Z ∧
    (∫ U, scoreV U * W U ∂μ) = 0 ∧
    (∫ U, (J U - E_J) * scoreV U * W U ∂μ) / Z = (∫ U, dvJ U * W U ∂μ) / Z := by
  dsimp only
  let μ := linkHaar4D G N
  let W : (Link4D N → G) → ℝ := fun U ↦ Real.exp (-S U)
  have hW_cont : Continuous W := Real.continuous_exp.comp hS_cont.neg
  have hne : (Set.univ : Set (Link4D N → G)).Nonempty := ⟨fun _ ↦ 1, Set.mem_univ _⟩
  obtain ⟨U_min, _, hminS⟩ := isCompact_univ.exists_isMinOn hne hW_cont.continuousOn
  obtain ⟨U_max, _, hmaxW⟩ := isCompact_univ.exists_isMaxOn hne hW_cont.continuousOn
  obtain ⟨U_J, _, hmaxJ⟩ := isCompact_univ.exists_isMaxOn hne
    (continuous_abs.comp hJ_cont).continuousOn
  set MJ : ℝ := |J U_J|
  have hMJ_nn : 0 ≤ MJ := abs_nonneg _
  have hJ_le : ∀ U, |J U| ≤ MJ := fun U ↦ hmaxJ (Set.mem_univ U)
  have hW_le : ∀ U, |W U| ≤ W U_max := fun U ↦ by
    rw [abs_of_pos (Real.exp_pos _)]; exact hmaxW (Set.mem_univ U)
  have hZ_pos : 0 < ∫ U, W U ∂μ := by
    have hW_int : Integrable W μ :=
      hW_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hlow : W U_min ≤ ∫ U, W U ∂μ := by
      calc W U_min = ∫ _U, W U_min ∂μ := by simp [μ]
        _ ≤ ∫ U, W U ∂μ := integral_mono (integrable_const (μ := μ) (W U_min)) hW_int
              fun U ↦ hminS (Set.mem_univ U)
    exact lt_of_lt_of_le (Real.exp_pos _) hlow
  have hint_prod : ∀ {g : (Link4D N → G) → ℝ} {Cg : ℝ},
      Measurable g → (∀ U, |g U| ≤ Cg) → Integrable (fun U ↦ g U * W U) μ := by
    intro g Cg hgm hgbd
    exact Integrable.of_bound (hgm.mul hW_cont.measurable).aestronglyMeasurable (Cg * W U_max)
      (Filter.Eventually.of_forall fun U ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hgbd U) (hW_le U) (abs_nonneg _)
          (le_trans (abs_nonneg _) (hgbd U)))
  have h0_in : (0 : ℝ) ∈ Metric.ball (0 : ℝ) δ := Metric.mem_ball_self hδ
  have ha_bd : ∀ e : Link4D N, ∃ Ma : ℝ, 0 ≤ Ma ∧ ∀ U, |a e U| ≤ Ma := fun e ↦ by
    obtain ⟨Ua, _, hmaxa⟩ := isCompact_univ.exists_isMaxOn hne
      (continuous_abs.comp (ha_cont e)).continuousOn
    exact ⟨|a e Ua|, abs_nonneg _, fun U ↦ hmaxa (Set.mem_univ U)⟩
  have hscore_e : ∀ e : Link4D N,
      ∫ U, (a e U * S' e U - a' e U) * W U ∂μ = 0 := fun e ↦ by
    have hibp := haar_ibp_negAction_singleLink_ikbw e (γ e) (hγ0 e) (a e) S (ha_cont e) hS_cont
      (a'_t e) (S'_t e) (a' e) (S' e) hδ hCa hCS (ha'_m e) (hS'_m e) (ha'_0 e) (hS'_0 e)
      (ha_d e) (hS_d e) (ha'_bd e) (hS'_bd e)
    have hneg : (fun U ↦ (a e U * S' e U - a' e U) * W U) =
        fun U ↦ -((a' e U - a e U * S' e U) * W U) := funext fun _ ↦ by ring
    rw [hneg, integral_neg, hibp, neg_zero]
  have hscore_int_e : ∀ e : Link4D N,
      Integrable (fun U ↦ (a e U * S' e U - a' e U) * W U) μ := fun e ↦ by
    obtain ⟨Ma, hMa_nn, hMa⟩ := ha_bd e
    refine hint_prod (((ha_cont e).measurable.mul (hS'_m e)).sub (ha'_m e)) (Cg := Ma * CS + Ca)
      fun U ↦ ?_
    have hS0 : |S' e U| ≤ CS := by rw [← hS'_0 e U]; exact hS'_bd e U 0 h0_in
    have ha0 : |a' e U| ≤ Ca := by rw [← ha'_0 e U]; exact ha'_bd e U 0 h0_in
    calc |a e U * S' e U - a' e U|
        ≤ |a e U * S' e U| + |a' e U| := abs_sub _ _
      _ = |a e U| * |S' e U| + |a' e U| := by rw [abs_mul]
      _ ≤ Ma * CS + Ca := add_le_add (mul_le_mul (hMa U) hS0 (abs_nonneg _) hMa_nn) ha0
  have hscore_zero : (∫ U, (∑ e : Link4D N, (a e U * S' e U - a' e U)) * W U ∂μ) = 0 := by
    have hsum : (fun U ↦ (∑ e : Link4D N, (a e U * S' e U - a' e U)) * W U) =
        fun U ↦ ∑ e : Link4D N, (a e U * S' e U - a' e U) * W U :=
      funext fun U ↦ Finset.sum_mul _ _ _
    rw [hsum, integral_finsetSum _ fun e _ ↦ hscore_int_e e]
    exact Finset.sum_eq_zero fun e _ ↦ hscore_e e
  have hcov_e : ∀ e : Link4D N,
      ∫ U, J U * (a e U * S' e U - a' e U) * W U ∂μ = ∫ U, a e U * J' e U * W U ∂μ := fun e ↦ by
    obtain ⟨Ma, hMa_nn, hMa⟩ := ha_bd e
    let F : (Link4D N → G) → ℝ := fun U ↦ a e U * J U
    let F'_t : ℝ → (Link4D N → G) → ℝ := fun t U ↦
      a'_t e t U * J (linkRightShift_ikbw e (γ e) t U) +
        a e (linkRightShift_ikbw e (γ e) t U) * J'_t e t U
    let F' : (Link4D N → G) → ℝ := fun U ↦ a' e U * J U + a e U * J' e U
    have hshift0 : ∀ U, linkRightShift_ikbw e (γ e) 0 U = U := fun U ↦ by
      funext e'; unfold linkRightShift_ikbw; by_cases he : e' = e <;> simp [he, hγ0]
    have hF_d : ∀ U, ∀ t ∈ Metric.ball (0 : ℝ) δ,
        HasDerivAt (fun τ ↦ F (linkRightShift_ikbw e (γ e) τ U)) (F'_t t U) t :=
      fun U t ht ↦ (ha_d e U t ht).mul (hJ_d e U t ht)
    have hF'_bd : ∀ U, ∀ t ∈ Metric.ball (0 : ℝ) δ, |F'_t t U| ≤ Ca * MJ + Ma * CJ := by
      intro U t ht
      dsimp [F'_t]
      calc |a'_t e t U * J (linkRightShift_ikbw e (γ e) t U) +
              a e (linkRightShift_ikbw e (γ e) t U) * J'_t e t U|
          ≤ |a'_t e t U * J (linkRightShift_ikbw e (γ e) t U)| +
            |a e (linkRightShift_ikbw e (γ e) t U) * J'_t e t U| := abs_add_le _ _
        _ = |a'_t e t U| * |J (linkRightShift_ikbw e (γ e) t U)| +
            |a e (linkRightShift_ikbw e (γ e) t U)| * |J'_t e t U| := by rw [abs_mul, abs_mul]
        _ ≤ Ca * MJ + Ma * CJ := add_le_add
              (mul_le_mul (ha'_bd e U t ht) (hJ_le _) (abs_nonneg _) hCa)
              (mul_le_mul (hMa _) (hJ'_bd e U t ht) (abs_nonneg _) hMa_nn)
    have hibp := haar_ibp_negAction_singleLink_ikbw e (γ e) (hγ0 e) F S
      ((ha_cont e).mul hJ_cont) hS_cont F'_t (S'_t e) F' (S' e)
      hδ (add_nonneg (mul_nonneg hCa hMJ_nn) (mul_nonneg hMa_nn hCJ)) hCS
      (((ha'_m e).mul hJ_cont.measurable).add ((ha_cont e).measurable.mul (hJ'_m e)))
      (hS'_m e) (fun U ↦ by simp [F'_t, F', hshift0, ha'_0, hJ'_0]) (hS'_0 e)
      hF_d (hS_d e) hF'_bd (hS'_bd e)
    have hsplit : (fun U ↦ (F' U - F U * S' e U) * W U) =
        fun U ↦ a e U * J' e U * W U - J U * (a e U * S' e U - a' e U) * W U :=
      funext fun U ↦ by dsimp [F, F']; ring
    have hi1 : Integrable (fun U ↦ a e U * J' e U * W U) μ := by
      refine hint_prod ((ha_cont e).measurable.mul (hJ'_m e)) (Cg := Ma * CJ) fun U ↦ ?_
      have hJ0 : |J' e U| ≤ CJ := by rw [← hJ'_0 e U]; exact hJ'_bd e U 0 h0_in
      rw [abs_mul]
      exact mul_le_mul (hMa U) hJ0 (abs_nonneg _) hMa_nn
    have hi2 : Integrable (fun U ↦ J U * (a e U * S' e U - a' e U) * W U) μ := by
      refine hint_prod (hJ_cont.measurable.mul (((ha_cont e).measurable.mul (hS'_m e)).sub
        (ha'_m e))) (Cg := MJ * (Ma * CS + Ca)) fun U ↦ ?_
      have hS0 : |S' e U| ≤ CS := by rw [← hS'_0 e U]; exact hS'_bd e U 0 h0_in
      have ha0 : |a' e U| ≤ Ca := by rw [← ha'_0 e U]; exact ha'_bd e U 0 h0_in
      have hsc : |a e U * S' e U - a' e U| ≤ Ma * CS + Ca := by
        calc |a e U * S' e U - a' e U|
            ≤ |a e U * S' e U| + |a' e U| := abs_sub _ _
          _ = |a e U| * |S' e U| + |a' e U| := by rw [abs_mul]
          _ ≤ Ma * CS + Ca := add_le_add (mul_le_mul (hMa U) hS0 (abs_nonneg _) hMa_nn) ha0
      rw [abs_mul]
      exact mul_le_mul (hJ_le U) hsc (abs_nonneg _) hMJ_nn
    rw [hsplit, integral_sub hi1 hi2] at hibp
    linarith
  have hJ_score_int : Integrable (fun U ↦ J U * (∑ e : Link4D N, (a e U * S' e U - a' e U)) * W U)
      μ := by
    have hsum : (fun U ↦ J U * (∑ e : Link4D N, (a e U * S' e U - a' e U)) * W U) =
        fun U ↦ ∑ e : Link4D N, J U * (a e U * S' e U - a' e U) * W U :=
      funext fun U ↦ by rw [Finset.mul_sum, Finset.sum_mul]
    rw [hsum]
    refine integrable_finsetSum _ fun e _ ↦ ?_
    obtain ⟨Ma, hMa_nn, hMa⟩ := ha_bd e
    refine hint_prod (hJ_cont.measurable.mul (((ha_cont e).measurable.mul (hS'_m e)).sub
      (ha'_m e))) (Cg := MJ * (Ma * CS + Ca)) fun U ↦ ?_
    have hS0 : |S' e U| ≤ CS := by rw [← hS'_0 e U]; exact hS'_bd e U 0 h0_in
    have ha0 : |a' e U| ≤ Ca := by rw [← ha'_0 e U]; exact ha'_bd e U 0 h0_in
    have hsc : |a e U * S' e U - a' e U| ≤ Ma * CS + Ca := by
      calc |a e U * S' e U - a' e U|
          ≤ |a e U * S' e U| + |a' e U| := abs_sub _ _
        _ = |a e U| * |S' e U| + |a' e U| := by rw [abs_mul]
        _ ≤ Ma * CS + Ca := add_le_add (mul_le_mul (hMa U) hS0 (abs_nonneg _) hMa_nn) ha0
    rw [abs_mul]
    exact mul_le_mul (hJ_le U) hsc (abs_nonneg _) hMJ_nn
  have hscore_int : Integrable (fun U ↦ (∑ e : Link4D N, (a e U * S' e U - a' e U)) * W U) μ := by
    have hsum : (fun U ↦ (∑ e : Link4D N, (a e U * S' e U - a' e U)) * W U) =
        fun U ↦ ∑ e : Link4D N, (a e U * S' e U - a' e U) * W U :=
      funext fun U ↦ Finset.sum_mul _ _ _
    rw [hsum]
    exact integrable_finsetSum _ fun e _ ↦ hscore_int_e e
  have hdvJ_int : ∀ e : Link4D N, Integrable (fun U ↦ a e U * J' e U * W U) μ := fun e ↦ by
    obtain ⟨Ma, hMa_nn, hMa⟩ := ha_bd e
    refine hint_prod ((ha_cont e).measurable.mul (hJ'_m e)) (Cg := Ma * CJ) fun U ↦ ?_
    have hJ0 : |J' e U| ≤ CJ := by rw [← hJ'_0 e U]; exact hJ'_bd e U 0 h0_in
    rw [abs_mul]
    exact mul_le_mul (hMa U) hJ0 (abs_nonneg _) hMa_nn
  refine ⟨hZ_pos, hscore_zero, ?_⟩
  congr 1
  set EJ : ℝ := (∫ U, J U * W U ∂μ) / ∫ U, W U ∂μ
  have hsub_pt : (fun U ↦ (J U - EJ) * (∑ e : Link4D N, (a e U * S' e U - a' e U)) * W U) =
      fun U ↦ J U * (∑ e : Link4D N, (a e U * S' e U - a' e U)) * W U -
        EJ * ((∑ e : Link4D N, (a e U * S' e U - a' e U)) * W U) :=
    funext fun _ ↦ by ring
  rw [hsub_pt, integral_sub hJ_score_int (hscore_int.const_mul EJ), integral_const_mul,
    hscore_zero, mul_zero, sub_zero]
  have hsumL : (fun U ↦ J U * (∑ e : Link4D N, (a e U * S' e U - a' e U)) * W U) =
      fun U ↦ ∑ e : Link4D N, J U * (a e U * S' e U - a' e U) * W U :=
    funext fun U ↦ by rw [Finset.mul_sum, Finset.sum_mul]
  have hsumR : (fun U ↦ (∑ e : Link4D N, a e U * J' e U) * W U) =
      fun U ↦ ∑ e : Link4D N, a e U * J' e U * W U :=
    funext fun U ↦ Finset.sum_mul _ _ _
  have hJ_sc_e : ∀ e : Link4D N, Integrable (fun U ↦ J U * (a e U * S' e U - a' e U) * W U) μ := by
    intro e
    obtain ⟨Ma, hMa_nn, hMa⟩ := ha_bd e
    refine hint_prod (hJ_cont.measurable.mul (((ha_cont e).measurable.mul (hS'_m e)).sub
      (ha'_m e))) (Cg := MJ * (Ma * CS + Ca)) fun U ↦ ?_
    have hS0 : |S' e U| ≤ CS := by rw [← hS'_0 e U]; exact hS'_bd e U 0 h0_in
    have ha0 : |a' e U| ≤ Ca := by rw [← ha'_0 e U]; exact ha'_bd e U 0 h0_in
    have hsc : |a e U * S' e U - a' e U| ≤ Ma * CS + Ca := by
      calc |a e U * S' e U - a' e U|
          ≤ |a e U * S' e U| + |a' e U| := abs_sub _ _
        _ = |a e U| * |S' e U| + |a' e U| := by rw [abs_mul]
        _ ≤ Ma * CS + Ca := add_le_add (mul_le_mul (hMa U) hS0 (abs_nonneg _) hMa_nn) ha0
    rw [abs_mul]
    exact mul_le_mul (hJ_le U) hsc (abs_nonneg _) hMJ_nn
  rw [hsumL, hsumR, integral_finsetSum _ fun e _ ↦ hJ_sc_e e,
    integral_finsetSum _ fun e _ ↦ hdvJ_int e]
  exact Finset.sum_congr rfl fun e _ ↦ hcov_e e

private lemma gauss_pow_le_exp_ikbw (y : ℝ) :
    |y * Real.exp (-(1 / 2 : ℝ) * y ^ 2)| ≤ 2 * Real.exp (-(1 / 4 : ℝ) * y ^ 2) ∧
    |y ^ 2 * Real.exp (-(1 / 2 : ℝ) * y ^ 2)| ≤ 4 * Real.exp (-(1 / 4 : ℝ) * y ^ 2) ∧
    |y ^ 3 * Real.exp (-(1 / 2 : ℝ) * y ^ 2)| ≤ 16 * Real.exp (-(1 / 4 : ℝ) * y ^ 2) ∧
    |y ^ 4 * Real.exp (-(1 / 2 : ℝ) * y ^ 2)| ≤ 32 * Real.exp (-(1 / 4 : ℝ) * y ^ 2) := by
  have h1 : y ^ 2 / 4 ≤ Real.exp (y ^ 2 / 4) := by
    linarith [Real.add_one_le_exp (y ^ 2 / 4)]
  have h2 : (y ^ 2 / 4) ^ 2 / 2 ≤ Real.exp (y ^ 2 / 4) := by
    have hsq := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ y ^ 2 / 4) 3
    simp [Finset.sum_range_succ, Nat.factorial] at hsq
    nlinarith [sq_nonneg y]
  have hexp_split : Real.exp (-(1 / 2 : ℝ) * y ^ 2) * Real.exp (y ^ 2 / 4) =
      Real.exp (-(1 / 4 : ℝ) * y ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hy_abs : |y| ≤ 2 * Real.exp (y ^ 2 / 4) := by
    have h : |y| ≤ 1 + y ^ 2 / 4 := by
      have : 0 ≤ (|y| - 2) ^ 2 := sq_nonneg _
      have hsq : |y| ^ 2 = y ^ 2 := sq_abs y
      nlinarith
    have he1 : 1 + y ^ 2 / 4 ≤ Real.exp (y ^ 2 / 4) := by
      linarith [Real.add_one_le_exp (y ^ 2 / 4)]
    linarith [Real.exp_pos (y ^ 2 / 4)]
  have hy3_abs : |y| ^ 3 ≤ 16 * Real.exp (y ^ 2 / 4) := by
    have hsq2 : |y| ^ 2 = y ^ 2 := sq_abs y
    have hq4 : |y| ^ 4 = (y ^ 2) ^ 2 := by rw [← sq_abs y]; ring
    have hquad := Real.quadratic_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ y ^ 2 / 4)
    nlinarith [mul_nonneg (sq_nonneg |y|) (sq_nonneg (|y| - 1)), sq_nonneg y, sq_nonneg |y|]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |y| * Real.exp (-(1 / 2 : ℝ) * y ^ 2)
        ≤ (2 * Real.exp (y ^ 2 / 4)) * Real.exp (-(1 / 2 : ℝ) * y ^ 2) :=
          mul_le_mul_of_nonneg_right hy_abs (Real.exp_pos _).le
      _ = 2 * Real.exp (-(1 / 4 : ℝ) * y ^ 2) := by
          rw [mul_assoc, mul_comm (Real.exp (y ^ 2 / 4)), hexp_split]
  · rw [abs_mul, abs_of_nonneg (sq_nonneg y), abs_of_pos (Real.exp_pos _)]
    calc y ^ 2 * Real.exp (-(1 / 2 : ℝ) * y ^ 2)
        ≤ (4 * Real.exp (y ^ 2 / 4)) * Real.exp (-(1 / 2 : ℝ) * y ^ 2) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = 4 * Real.exp (-(1 / 4 : ℝ) * y ^ 2) := by
          rw [mul_assoc, mul_comm (Real.exp (y ^ 2 / 4)), hexp_split]
  · rw [abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
    calc |y| ^ 3 * Real.exp (-(1 / 2 : ℝ) * y ^ 2)
        ≤ (16 * Real.exp (y ^ 2 / 4)) * Real.exp (-(1 / 2 : ℝ) * y ^ 2) :=
          mul_le_mul_of_nonneg_right hy3_abs (Real.exp_pos _).le
      _ = 16 * Real.exp (-(1 / 4 : ℝ) * y ^ 2) := by
          rw [mul_assoc, mul_comm (Real.exp (y ^ 2 / 4)), hexp_split]
  · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ y ^ 4), abs_of_pos (Real.exp_pos _)]
    calc y ^ 4 * Real.exp (-(1 / 2 : ℝ) * y ^ 2)
        ≤ (32 * Real.exp (y ^ 2 / 4)) * Real.exp (-(1 / 2 : ℝ) * y ^ 2) :=
          mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_pos _).le
      _ = 32 * Real.exp (-(1 / 4 : ℝ) * y ^ 2) := by
          rw [mul_assoc, mul_comm (Real.exp (y ^ 2 / 4)), hexp_split]

private lemma tendsto_exp_neg_quarter_sq_ikbw :
    Tendsto (fun y : ℝ ↦ Real.exp (-(1 / 4 : ℝ) * y ^ 2)) atBot (𝓝 0) ∧
    Tendsto (fun y : ℝ ↦ Real.exp (-(1 / 4 : ℝ) * y ^ 2)) atTop (𝓝 0) := by
  have hneg_sq_top : Tendsto (fun y : ℝ ↦ -(1 / 4 : ℝ) * y ^ 2) atTop atBot := by
    rw [Filter.tendsto_atBot]
    intro b
    rw [Filter.eventually_atTop]
    refine ⟨max 0 (2 * Real.sqrt (max (-b) 0) + 1), fun y hy ↦ ?_⟩
    have hy0 : 0 ≤ y := le_trans (le_max_left _ _) hy
    have h1 : 2 * Real.sqrt (max (-b) 0) < y :=
      lt_of_lt_of_le (by linarith) ((le_max_right _ _).trans hy)
    have hsq : 4 * max (-b) 0 ≤ y ^ 2 := by
      have hm := mul_le_mul h1.le h1.le (by positivity) hy0
      have hss : (2 * Real.sqrt (max (-b) 0)) ^ 2 = 4 * max (-b) 0 := by
        rw [mul_pow, Real.sq_sqrt (le_max_right _ _)]; ring
      nlinarith
    have hb : -b ≤ max (-b) 0 := le_max_left _ _
    linarith
  have hneg_sq_bot : Tendsto (fun y : ℝ ↦ -(1 / 4 : ℝ) * y ^ 2) atBot atBot := by
    have heven : (fun y : ℝ ↦ -(1 / 4 : ℝ) * y ^ 2) =
        (fun z : ℝ ↦ -(1 / 4 : ℝ) * z ^ 2) ∘ Neg.neg := funext fun y ↦ by simp
    rw [heven]
    exact hneg_sq_top.comp Filter.tendsto_neg_atBot_atTop
  exact ⟨Real.tendsto_exp_atBot.comp hneg_sq_bot, Real.tendsto_exp_atBot.comp hneg_sq_top⟩

/-- **`IKBW4b` (`bismut_cauchySchwarz_variance_lower_and_gaussian_attainment` — `§54.8 (2)`):**
    1. **Cauchy–Schwarz variance lower bound:** On ANY probability space `(Ω, μ)` and bounded
       measurable `J, T`, `(Cov_μ(J, T))² ≤ Var_μ(J) * Var_μ(T)`, so whenever `0 < Var_μ(T)`,
       `(Cov_μ(J, T))² / Var_μ(T) ≤ Var_μ(J)`;
    2. **Exact non-symmetry Gaussian attainment (`Reading Log §54.8 (2)`):** On the 1D standard
       Gaussian `w(y) = (1 / √(2 π)) * exp(-y² / 2)`, for ANY `a ≠ 0`, quadratic current
       `J(y) = (1 / 2) a y²`, and linear non-symmetry vector field `V(y) = y` (`div V = 1`,
       score `T(y) = y² - 1`, `D_V J(y) = a y²`), proves `Cov(J, T) = a = E[D_V J]`,
       `Var(T) = 2 > 0`, `Var(J) = a² / 2`, and exact equality `(E[D_V J])² / Var(T) = Var(J)`. -/
theorem bismut_cauchySchwarz_variance_lower_and_gaussian_attainment :
    (∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (J T : Ω → ℝ) {KJ KT : ℝ},
      Measurable J → Measurable T → (∀ ω, |J ω| ≤ KJ) → (∀ ω, |T ω| ≤ KT) →
      let mJ := ∫ ω, J ω ∂μ
      let mT := ∫ ω, T ω ∂μ
      let cov := ∫ ω, (J ω - mJ) * (T ω - mT) ∂μ
      let varJ := ∫ ω, (J ω - mJ) ^ 2 ∂μ
      let varT := ∫ ω, (T ω - mT) ^ 2 ∂μ
      cov ^ 2 ≤ varJ * varT ∧ (0 < varT → cov ^ 2 / varT ≤ varJ)) ∧
    (∀ a : ℝ,
      let w : ℝ → ℝ := fun y ↦ (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(1 / 2 : ℝ) * y ^ 2)
      let J : ℝ → ℝ := fun y ↦ (1 / 2 : ℝ) * a * y ^ 2
      let T : ℝ → ℝ := fun y ↦ y ^ 2 - 1
      let dvJ : ℝ → ℝ := fun y ↦ a * y ^ 2
      (∫ y : ℝ, w y) = 1 ∧
      (∫ y : ℝ, J y * w y) = a / 2 ∧
      (∫ y : ℝ, T y * w y) = 0 ∧
      (∫ y : ℝ, dvJ y * w y) = a ∧
      (∫ y : ℝ, (J y - a / 2) * T y * w y) = a ∧
      (∫ y : ℝ, (T y) ^ 2 * w y) = 2 ∧
      (∫ y : ℝ, (J y - a / 2) ^ 2 * w y) = a ^ 2 / 2 ∧
      (∫ y : ℝ, dvJ y * w y) ^ 2 / (∫ y : ℝ, (T y) ^ 2 * w y) =
        ∫ y : ℝ, (J y - a / 2) ^ 2 * w y) := by
  constructor
  · intro Ω _ μ _ J T KJ KT hJm hTm hJb hTb
    dsimp only
    set mJ := ∫ ω, J ω ∂μ
    set mT := ∫ ω, T ω ∂μ
    set cov := ∫ ω, (J ω - mJ) * (T ω - mT) ∂μ
    set varJ := ∫ ω, (J ω - mJ) ^ 2 ∂μ
    set varT := ∫ ω, (T ω - mT) ^ 2 ∂μ
    have hKJ_nn : 0 ≤ KJ := by
      have : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
      exact le_trans (abs_nonneg _) (hJb (Classical.arbitrary Ω))
    have hJ_int : Integrable J μ :=
      Integrable.of_bound hJm.aestronglyMeasurable KJ
        (Filter.Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hJb ω)
    have hT_int : Integrable T μ :=
      Integrable.of_bound hTm.aestronglyMeasurable KT
        (Filter.Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hTb ω)
    have hmJ_bd : |mJ| ≤ KJ := by
      calc |∫ ω, J ω ∂μ| ≤ ∫ ω, |J ω| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ _ω, KJ ∂μ := integral_mono hJ_int.abs (integrable_const (μ := μ) KJ) hJb
        _ = KJ := by simp
    have hmT_bd : |mT| ≤ KT := by
      calc |∫ ω, T ω ∂μ| ≤ ∫ ω, |T ω| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ _ω, KT ∂μ := integral_mono hT_int.abs (integrable_const (μ := μ) KT) hTb
        _ = KT := by simp
    have hdJ_bd : ∀ ω, |J ω - mJ| ≤ 2 * KJ := fun ω ↦ by
      calc |J ω - mJ| ≤ |J ω| + |mJ| := abs_sub _ _
        _ ≤ KJ + KJ := add_le_add (hJb ω) hmJ_bd
        _ = 2 * KJ := by ring
    have hdT_bd : ∀ ω, |T ω - mT| ≤ 2 * KT := fun ω ↦ by
      calc |T ω - mT| ≤ |T ω| + |mT| := abs_sub _ _
        _ ≤ KT + KT := add_le_add (hTb ω) hmT_bd
        _ = 2 * KT := by ring
    have hiJ2 : Integrable (fun ω ↦ (J ω - mJ) ^ 2) μ :=
      Integrable.of_bound ((hJm.sub measurable_const).pow_const 2).aestronglyMeasurable
        ((2 * KJ) ^ 2) (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hdJ_bd ω) 2)
    have hiT2 : Integrable (fun ω ↦ (T ω - mT) ^ 2) μ :=
      Integrable.of_bound ((hTm.sub measurable_const).pow_const 2).aestronglyMeasurable
        ((2 * KT) ^ 2) (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hdT_bd ω) 2)
    have hiJT : Integrable (fun ω ↦ (J ω - mJ) * (T ω - mT)) μ :=
      Integrable.of_bound
        ((hJm.sub measurable_const).mul (hTm.sub measurable_const)).aestronglyMeasurable
        ((2 * KJ) * (2 * KT)) (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hdJ_bd ω) (hdT_bd ω) (abs_nonneg _) (by linarith))
    have hcs : cov ^ 2 ≤ varJ * varT := by
      have hvarT_nn : 0 ≤ varT := integral_nonneg fun _ ↦ sq_nonneg _
      by_cases hT0 : varT = 0
      · have hzero : ∀ t : ℝ, 0 ≤ t ^ 2 * varJ + 2 * t * cov := fun t ↦ by
          have hsq : 0 ≤ ∫ ω, (t * (J ω - mJ) + (T ω - mT)) ^ 2 ∂μ :=
            integral_nonneg fun _ ↦ sq_nonneg _
          have hexp : (fun ω ↦ (t * (J ω - mJ) + (T ω - mT)) ^ 2) =
              fun ω ↦ (t ^ 2 * (J ω - mJ) ^ 2 + (2 * t) * ((J ω - mJ) * (T ω - mT))) +
                (T ω - mT) ^ 2 := funext fun _ ↦ by ring
          have hA : Integrable (fun ω ↦ t ^ 2 * (J ω - mJ) ^ 2) μ := hiJ2.const_mul _
          have hB : Integrable (fun ω ↦ (2 * t) * ((J ω - mJ) * (T ω - mT))) μ :=
            hiJT.const_mul _
          have hAB : Integrable (fun ω ↦ t ^ 2 * (J ω - mJ) ^ 2 +
              (2 * t) * ((J ω - mJ) * (T ω - mT))) μ := hA.add hB
          rw [hexp, integral_add hAB hiT2, integral_add hA hB,
            integral_const_mul, integral_const_mul] at hsq
          change 0 ≤ t ^ 2 * varJ + 2 * t * cov + varT at hsq
          linarith
        have hcov0 : cov = 0 := by
          by_contra hc
          have h1 := hzero (-cov / (varJ + 1))
          have hvarJ_nn : 0 ≤ varJ := integral_nonneg fun _ ↦ sq_nonneg _
          have hden : 0 < varJ + 1 := by linarith
          have hmul : 0 ≤ (-cov / (varJ + 1)) ^ 2 * varJ * (varJ + 1) ^ 2 +
              2 * (-cov / (varJ + 1)) * cov * (varJ + 1) ^ 2 := by
            have := mul_nonneg h1 (sq_nonneg (varJ + 1))
            linarith
          have halg : (-cov / (varJ + 1)) ^ 2 * varJ * (varJ + 1) ^ 2 +
              2 * (-cov / (varJ + 1)) * cov * (varJ + 1) ^ 2 = -(cov ^ 2 * (varJ + 2)) := by
            field_simp [hden.ne']; ring
          rw [halg] at hmul
          have hpos : 0 < cov ^ 2 * (varJ + 2) := mul_pos (sq_pos_of_ne_zero hc) (by linarith)
          linarith
        rw [hcov0, hT0]; norm_num
      · have hT_pos : 0 < varT := lt_of_le_of_ne hvarT_nn (Ne.symm hT0)
        have hsq : 0 ≤ ∫ ω, (varT * (J ω - mJ) - cov * (T ω - mT)) ^ 2 ∂μ :=
          integral_nonneg fun _ ↦ sq_nonneg _
        have hexp : (fun ω ↦ (varT * (J ω - mJ) - cov * (T ω - mT)) ^ 2) =
            fun ω ↦ (varT ^ 2 * (J ω - mJ) ^ 2 - (2 * varT * cov) * ((J ω - mJ) * (T ω - mT))) +
              cov ^ 2 * (T ω - mT) ^ 2 := funext fun _ ↦ by ring
        have hA : Integrable (fun ω ↦ varT ^ 2 * (J ω - mJ) ^ 2) μ := hiJ2.const_mul _
        have hB : Integrable (fun ω ↦ (2 * varT * cov) * ((J ω - mJ) * (T ω - mT))) μ :=
          hiJT.const_mul _
        have hC : Integrable (fun ω ↦ cov ^ 2 * (T ω - mT) ^ 2) μ := hiT2.const_mul _
        have hAB : Integrable (fun ω ↦ varT ^ 2 * (J ω - mJ) ^ 2 -
            (2 * varT * cov) * ((J ω - mJ) * (T ω - mT))) μ := hA.sub hB
        rw [hexp, integral_add hAB hC, integral_sub hA hB,
          integral_const_mul, integral_const_mul, integral_const_mul] at hsq
        change 0 ≤ varT ^ 2 * varJ - 2 * varT * cov * cov + cov ^ 2 * varT at hsq
        have hfac : varT * cov ^ 2 ≤ varT * (varJ * varT) := by linarith
        exact le_of_mul_le_mul_left hfac hT_pos
    exact ⟨hcs, fun hT_pos ↦ (div_le_iff₀ hT_pos).mpr (by linarith)⟩
  · intro a
    dsimp only
    have hg0 : ∫ y : ℝ, Real.exp (-(1 / 2 : ℝ) * y ^ 2) = Real.sqrt (2 * Real.pi) := by
      have h := integral_gaussian (1 / 2 : ℝ)
      have harg : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
      rwa [harg] at h
    have hi_base : Integrable (fun y : ℝ ↦ Real.exp (-(1 / 4 : ℝ) * y ^ 2)) :=
      integrable_exp_neg_mul_sq (by norm_num)
    have hi0 : Integrable (fun y : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * y ^ 2)) :=
      integrable_exp_neg_mul_sq (by norm_num)
    have hi2 : Integrable (fun y : ℝ ↦ y ^ 2 * Real.exp (-(1 / 2 : ℝ) * y ^ 2)) :=
      (hi_base.const_mul 4).mono'
        (((continuous_pow 2).mul (Real.continuous_exp.comp
          (continuous_const.mul (continuous_pow 2)))).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun y ↦ by
          rw [Real.norm_eq_abs]; exact (gauss_pow_le_exp_ikbw y).2.1)
    have hi4 : Integrable (fun y : ℝ ↦ y ^ 4 * Real.exp (-(1 / 2 : ℝ) * y ^ 2)) :=
      (hi_base.const_mul 32).mono'
        (((continuous_pow 4).mul (Real.continuous_exp.comp
          (continuous_const.mul (continuous_pow 2)))).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun y ↦ by
          rw [Real.norm_eq_abs]; exact (gauss_pow_le_exp_ikbw y).2.2.2)
    have ht_exp := tendsto_exp_neg_quarter_sq_ikbw
    have hg2 : ∫ y : ℝ, y ^ 2 * Real.exp (-(1 / 2 : ℝ) * y ^ 2) = Real.sqrt (2 * Real.pi) := by
      have hd : ∀ y : ℝ, HasDerivAt (fun u ↦ u * Real.exp (-(1 / 2 : ℝ) * u ^ 2))
          (Real.exp (-(1 / 2 : ℝ) * y ^ 2) - y ^ 2 * Real.exp (-(1 / 2 : ℝ) * y ^ 2)) y := by
        intro y
        have he : HasDerivAt (fun u : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * u ^ 2))
            (Real.exp (-(1 / 2 : ℝ) * y ^ 2) * (-y)) y := by
          have hp : HasDerivAt (fun u : ℝ ↦ -(1 / 2 : ℝ) * u ^ 2) (-y) y := by
            convert (hasDerivAt_pow 2 y).const_mul (-(1 / 2 : ℝ)) using 1; ring
          exact hp.exp
        have hmul : HasDerivAt (fun u : ℝ ↦ u * Real.exp (-(1 / 2 : ℝ) * u ^ 2))
            (1 * Real.exp (-(1 / 2 : ℝ) * y ^ 2) +
              y * (Real.exp (-(1 / 2 : ℝ) * y ^ 2) * (-y))) y := (hasDerivAt_id y).mul he
        exact hmul.congr_deriv (by ring)
      have hbot : Tendsto (fun u : ℝ ↦ u * Real.exp (-(1 / 2 : ℝ) * u ^ 2)) atBot (𝓝 0) :=
        squeeze_zero_norm (a := fun y : ℝ ↦ 2 * Real.exp (-(1 / 4 : ℝ) * y ^ 2))
          (fun y ↦ by rw [Real.norm_eq_abs]; exact (gauss_pow_le_exp_ikbw y).1)
          (by simpa using ht_exp.1.const_mul 2)
      have htop : Tendsto (fun u : ℝ ↦ u * Real.exp (-(1 / 2 : ℝ) * u ^ 2)) atTop (𝓝 0) :=
        squeeze_zero_norm (a := fun y : ℝ ↦ 2 * Real.exp (-(1 / 4 : ℝ) * y ^ 2))
          (fun y ↦ by rw [Real.norm_eq_abs]; exact (gauss_pow_le_exp_ikbw y).1)
          (by simpa using ht_exp.2.const_mul 2)
      have h0 := integral_of_hasDerivAt_of_tendsto hd (hi0.sub hi2) hbot htop
      rw [integral_sub hi0 hi2, sub_self, hg0] at h0
      linarith
    have hg4 : ∫ y : ℝ, y ^ 4 * Real.exp (-(1 / 2 : ℝ) * y ^ 2) = 3 * Real.sqrt (2 * Real.pi) := by
      have hd : ∀ y : ℝ, HasDerivAt (fun u ↦ u ^ 3 * Real.exp (-(1 / 2 : ℝ) * u ^ 2))
          (3 * (y ^ 2 * Real.exp (-(1 / 2 : ℝ) * y ^ 2)) -
            y ^ 4 * Real.exp (-(1 / 2 : ℝ) * y ^ 2)) y := fun y ↦ by
        have he : HasDerivAt (fun u : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * u ^ 2))
            (Real.exp (-(1 / 2 : ℝ) * y ^ 2) * (-y)) y := by
          have hp : HasDerivAt (fun u : ℝ ↦ -(1 / 2 : ℝ) * u ^ 2) (-y) y := by
            convert (hasDerivAt_pow 2 y).const_mul (-(1 / 2 : ℝ)) using 1; ring
          exact hp.exp
        convert (hasDerivAt_pow 3 y).mul he using 1; ring
      have hbot : Tendsto (fun u : ℝ ↦ u ^ 3 * Real.exp (-(1 / 2 : ℝ) * u ^ 2)) atBot (𝓝 0) :=
        squeeze_zero_norm (a := fun y : ℝ ↦ 16 * Real.exp (-(1 / 4 : ℝ) * y ^ 2))
          (fun y ↦ by rw [Real.norm_eq_abs]; exact (gauss_pow_le_exp_ikbw y).2.2.1)
          (by simpa using ht_exp.1.const_mul 16)
      have htop : Tendsto (fun u : ℝ ↦ u ^ 3 * Real.exp (-(1 / 2 : ℝ) * u ^ 2)) atTop (𝓝 0) :=
        squeeze_zero_norm (a := fun y : ℝ ↦ 16 * Real.exp (-(1 / 4 : ℝ) * y ^ 2))
          (fun y ↦ by rw [Real.norm_eq_abs]; exact (gauss_pow_le_exp_ikbw y).2.2.1)
          (by simpa using ht_exp.2.const_mul 16)
      have h0 := integral_of_hasDerivAt_of_tendsto hd ((hi2.const_mul 3).sub hi4) hbot htop
      rw [integral_sub (hi2.const_mul 3) hi4, integral_const_mul, sub_self, hg2] at h0
      linarith
    have hs_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    set c : ℝ := 1 / Real.sqrt (2 * Real.pi)
    have hc_mul : c * Real.sqrt (2 * Real.pi) = 1 := one_div_mul_cancel hs_pos.ne'
    have hm0 : ∫ y : ℝ, c * Real.exp (-(1 / 2 : ℝ) * y ^ 2) = 1 := by
      rw [integral_const_mul, hg0, hc_mul]
    have hm2 : ∫ y : ℝ, y ^ 2 * (c * Real.exp (-(1 / 2 : ℝ) * y ^ 2)) = 1 := by
      have heq : (fun y : ℝ ↦ y ^ 2 * (c * Real.exp (-(1 / 2 : ℝ) * y ^ 2))) =
          fun y ↦ c * (y ^ 2 * Real.exp (-(1 / 2 : ℝ) * y ^ 2)) := funext fun _ ↦ by ring
      rw [heq, integral_const_mul, hg2, hc_mul]
    have hEJ :
        ∫ y : ℝ, ((1 / 2 : ℝ) * a * y ^ 2) * (c * Real.exp (-(1 / 2 : ℝ) * y ^ 2)) = a / 2 := by
      have heq : (fun y : ℝ ↦ ((1 / 2 : ℝ) * a * y ^ 2) * (c * Real.exp (-(1 / 2 : ℝ) * y ^ 2))) =
          fun y ↦ ((1 / 2 : ℝ) * a) * (y ^ 2 * (c * Real.exp (-(1 / 2 : ℝ) * y ^ 2))) :=
        funext fun _ ↦ by ring
      rw [heq, integral_const_mul, hm2]; ring
    have hET : ∫ y : ℝ, (y ^ 2 - 1) * (c * Real.exp (-(1 / 2 : ℝ) * y ^ 2)) = 0 := by
      have heq : (fun y : ℝ ↦ (y ^ 2 - 1) * (c * Real.exp (-(1 / 2 : ℝ) * y ^ 2))) =
          fun y ↦ c * (y ^ 2 * Real.exp (-(1 / 2 : ℝ) * y ^ 2)) -
            c * Real.exp (-(1 / 2 : ℝ) * y ^ 2) := funext fun _ ↦ by ring
      rw [heq, integral_sub (hi2.const_mul c) (hi0.const_mul c),
        integral_const_mul, integral_const_mul, hg2, hg0]; ring
    have hEdvJ : ∫ y : ℝ, (a * y ^ 2) * (c * Real.exp (-(1 / 2 : ℝ) * y ^ 2)) = a := by
      have heq : (fun y : ℝ ↦ (a * y ^ 2) * (c * Real.exp (-(1 / 2 : ℝ) * y ^ 2))) =
          fun y ↦ a * (y ^ 2 * (c * Real.exp (-(1 / 2 : ℝ) * y ^ 2))) := funext fun _ ↦ by ring
      rw [heq, integral_const_mul, hm2]; ring
    have hVarT : ∫ y : ℝ, (y ^ 2 - 1) ^ 2 * (c * Real.exp (-(1 / 2 : ℝ) * y ^ 2)) = 2 := by
      have heq : (fun y : ℝ ↦ (y ^ 2 - 1) ^ 2 * (c * Real.exp (-(1 / 2 : ℝ) * y ^ 2))) =
          fun y ↦ (c * (y ^ 4 * Real.exp (-(1 / 2 : ℝ) * y ^ 2)) -
            (2 * c) * (y ^ 2 * Real.exp (-(1 / 2 : ℝ) * y ^ 2))) +
            c * Real.exp (-(1 / 2 : ℝ) * y ^ 2) := funext fun _ ↦ by ring
      have hA : Integrable (fun y : ℝ ↦ c * (y ^ 4 * Real.exp (-(1 / 2 : ℝ) * y ^ 2))) :=
        hi4.const_mul c
      have hB : Integrable (fun y : ℝ ↦ (2 * c) * (y ^ 2 * Real.exp (-(1 / 2 : ℝ) * y ^ 2))) :=
        hi2.const_mul (2 * c)
      have hC : Integrable (fun y : ℝ ↦ c * Real.exp (-(1 / 2 : ℝ) * y ^ 2)) := hi0.const_mul c
      have hAB : Integrable (fun y : ℝ ↦ c * (y ^ 4 * Real.exp (-(1 / 2 : ℝ) * y ^ 2)) -
          (2 * c) * (y ^ 2 * Real.exp (-(1 / 2 : ℝ) * y ^ 2))) := hA.sub hB
      rw [heq, integral_add hAB hC, integral_sub hA hB,
        integral_const_mul, integral_const_mul, integral_const_mul, hg4, hg2, hg0]
      calc c * (3 * Real.sqrt (2 * Real.pi)) - 2 * c * Real.sqrt (2 * Real.pi) +
              c * Real.sqrt (2 * Real.pi)
          = 2 * (c * Real.sqrt (2 * Real.pi)) := by ring
        _ = 2 := by rw [hc_mul]; ring
    have hCov : ∫ y : ℝ, ((1 / 2 : ℝ) * a * y ^ 2 - a / 2) * (y ^ 2 - 1) *
        (c * Real.exp (-(1 / 2 : ℝ) * y ^ 2)) = a := by
      have heq : (fun y : ℝ ↦ ((1 / 2 : ℝ) * a * y ^ 2 - a / 2) * (y ^ 2 - 1) *
            (c * Real.exp (-(1 / 2 : ℝ) * y ^ 2))) =
          fun y ↦ ((1 / 2 : ℝ) * a) * ((y ^ 2 - 1) ^ 2 * (c * Real.exp (-(1 / 2 : ℝ) * y ^ 2))) :=
        funext fun _ ↦ by ring
      rw [heq, integral_const_mul, hVarT]; ring
    have hVarJ : ∫ y : ℝ, ((1 / 2 : ℝ) * a * y ^ 2 - a / 2) ^ 2 *
        (c * Real.exp (-(1 / 2 : ℝ) * y ^ 2)) = a ^ 2 / 2 := by
      have heq : (fun y : ℝ ↦ ((1 / 2 : ℝ) * a * y ^ 2 - a / 2) ^ 2 *
            (c * Real.exp (-(1 / 2 : ℝ) * y ^ 2))) =
          fun y ↦ (a ^ 2 / 4) * ((y ^ 2 - 1) ^ 2 * (c * Real.exp (-(1 / 2 : ℝ) * y ^ 2))) :=
        funext fun _ ↦ by ring
      rw [heq, integral_const_mul, hVarT]; ring
    refine ⟨hm0, hEJ, hET, hEdvJ, hCov, hVarT, hVarJ, ?_⟩
    rw [hEdvJ, hVarT, hVarJ]

/-- **`IKBW4c` (`seagull_contact_lossy_obstruction_54_3` — `Reading Log §54.3` & `§54.8 (2)`):**
    Quantitative `O(β N²)` seagull-contact lossy-field obstruction: if `κ = C₀ - V` (`0 ≤ κ, V`)
    with seagull contact term `c β N² ≤ C₀` and a test variable recovers `(1 - ε) V` (`0 ≤ ε ≤ 1`),
    then `C₀ - (1 - ε) V = κ + ε V ≥ κ + ε (c β N² - κ)`; hence achieving `C₀ - (1 - ε) V ≤ B β`
    when `κ ≤ (c / 2) β N²` (`c, β, N > 0`) forces `ε ≤ 2 B / (c N²)` (`O(N⁻²)` accuracy!). -/
theorem seagull_contact_lossy_obstruction_54_3
    {C0 V κ c β N ε B : ℝ}
    (hκ_eq : κ = C0 - V) (hκ_nn : 0 ≤ κ) (_hV_nn : 0 ≤ V)
    (hC0_lb : c * β * N ^ 2 ≤ C0) (hε0 : 0 ≤ ε) (_hε1 : ε ≤ 1) :
    C0 - (1 - ε) * V = κ + ε * V ∧
    κ + ε * (c * β * N ^ 2 - κ) ≤ C0 - (1 - ε) * V ∧
    (0 < c → 0 < β → 0 < N → κ ≤ (c / 2) * β * N ^ 2 → C0 - (1 - ε) * V ≤ B * β →
      ε ≤ 2 * B / (c * N ^ 2)) := by
  have heq : C0 - (1 - ε) * V = κ + ε * V := by linarith
  have hV_ge : c * β * N ^ 2 - κ ≤ V := by linarith
  have hlb : κ + ε * (c * β * N ^ 2 - κ) ≤ C0 - (1 - ε) * V := by nlinarith
  refine ⟨heq, hlb, fun hc hβ hN hκ_hi hB ↦ ?_⟩
  have hden : 0 < c * N ^ 2 := mul_pos hc (sq_pos_of_pos hN)
  have hhalf : (c / 2) * β * N ^ 2 ≤ c * β * N ^ 2 - κ := by linarith
  have hmul : ε * ((c / 2) * β * N ^ 2) ≤ B * β := by nlinarith
  have hmul2 : ε * (c * N ^ 2) * β ≤ (2 * B) * β := by linarith
  have hcancel : ε * (c * N ^ 2) ≤ 2 * B := le_of_mul_le_mul_right hmul2 hβ
  exact (le_div_iff₀ hden).mpr hcancel

/-- **`IKBW4d` (`ikbw_candor_fence_4D`):**
    Law 51 candor bundle combining the massless Gaussian Dirichlet marginality foil (`§54.2`),
    the `¬ SimplyConnectedSpace (SONGroup 3)` and even-spin `SO(3)` foils (`§50.7`), and the
    `O(β N²)` seagull-loss obstruction (`§54.3`). -/
theorem ikbw_candor_fence_4D {n : ℕ} (hn : 1 ≤ n) :
    2 - 2 * Real.cos (Real.pi / (2 * (n : ℝ) + 2)) < heatBath4D_inverseSquare_threshold n ∧
    ¬ SimplyConnectedSpace (SONGroup 3) ∧
    (∀ (s : Finset ℕ) (c : ℕ → ℝ), (∀ m ∈ s, Even m) →
      (∑ m ∈ s, c m * (∑ r ∈ Finset.range (m + 1), Real.cos (((m : ℝ) - 2 * (r : ℝ)) * Real.pi))) =
      ∑ m ∈ s, c m * ((m : ℝ) + 1)) ∧
    (∀ {C0 V κ c β N ε B : ℝ},
      κ = C0 - V → 0 ≤ κ → 0 ≤ V → c * β * N ^ 2 ≤ C0 → 0 ≤ ε → ε ≤ 1 →
      0 < c → 0 < β → 0 < N → κ ≤ (c / 2) * β * N ^ 2 → C0 - (1 - ε) * V ≤ B * β →
      ε ≤ 2 * B / (c * N ^ 2)) := by
  have hg := gaussianDirichlet_inverseSquare_marginality_foil hn
  refine ⟨lt_of_le_of_lt hg.2.1 hg.2.2,
    so3_not_simplyConnectedSpace_and_guard_refusal.1,
    pinnedBox_so3_u1_foils_50_7.1,
    fun h1 h2 h3 h4 h5 h6 hc hβ hN hk hB ↦
      (seagull_contact_lossy_obstruction_54_3 h1 h2 h3 h4 h5 h6).2.2 hc hβ hN hk hB⟩

end

end Aperanton.InverseSquareKnabeAndPinnedBoxBismutWard4D
