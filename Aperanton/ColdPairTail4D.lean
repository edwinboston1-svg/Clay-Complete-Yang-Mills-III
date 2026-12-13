/-
  Aperanton/ColdPairTail4D.lean -- UNDER ONE COLD BOX, ON THE CUBIC TORUS `cube4 (2M)`: THE SUM OF
  THE COVARIANCES OF THE CUBE FIELD AT A CELL WITH THE CHARACTERS OF THE PLAQUETTES OF ONE PLANE
  WHOSE BASE SITE IS FAR FROM THE CELL ALONG AN AXIS OF SPACE.  IT IS AT MOST
  `C₂ (48 q^(ρ+1) / (q^12 (1 − q)^4) + 4 (2M)^4 r^(2^(k−1)))`, `q = r^(1/(4 N₀))`, `r = 17/20`,
  AND FOR EVERY `ε > 0` THERE ARE `ρ` AND `j₀` THAT MAKE IT AT MOST `ε` FROM `j₀` DOUBLINGS ON.

  The page: DOCS/III-THE-YANG-MILLS-RECORD-OF-2026-11-18-WHAT-THE-KERNEL-HOLDS-AND-WHAT-IS-LEFT-TO-PROVE.md,
  section 18.3 (staked before this module, commit 4515c3f696), rows TL1 to TL5; Step 5 of that
  page's 13.3 with the change of its 17.2 (2): no level set is counted.  The largest of the four
  circular offsets is at least their mean, so `r^(n_max / N₀) ≤ ∏_μ q^(n_μ)`, and the sum over the
  sites of a product over the axes is a product of four sums over one coordinate.

  Part 1.  TL1 `circ`, `circ_cases`, `two_mul_circ_le`: the circular distance on `ZMod L`.
  Part 2.  TL2 `sum_pow_circ_le`, `sum_far_pow_circ_le`: the two sums over one coordinate.
  Part 3.  `tailRate` and its powers; TL3 is `Fintype.prod_sum`, used in Part 4.
  Part 4.  TL4 `cold_far_sum_le`: one plane, the sum over the far base sites.
  Part 5.  TL5 `exists_far_sum_le`: one plane.
  Part 6.  TL4 and TL5 ON THE FAR SUM of seat iii-6f's `SpaceFarSum4D` (in the kernel since
           3cf669570f; the stake said: if its definition is in the kernel when this module
           compiles, TL4 and TL5 are stated on it): `not_spaceNear_iff_circ` (the far set of that
           module is the far set of Part 4), `farSum_le_sum_planes` (the far sum is at most the
           sum over the six planes of the sums of Part 4; the planes with a time axis are kept in
           the bound and cost a factor `6` in the place of `3`), `cold_farSum_le`,
           `exists_farSum_le`.

  THE HYPOTHESIS.  Parts 4 to 6 take ONE COLD BOX, `swapDefect4D G (charPlaq G R) β N₀ ≤ 1/80`,
  the hypothesis of `ColdPairAxes4D`, which they compose.  Parts 1 to 3 are about finite sums of
  real numbers and take nothing; `not_spaceNear_iff_circ` and `farSum_le_sum_planes` take nothing.
  No statement proves a cold box at any coupling.  No gap and no limit is a hypothesis.

  What is NOT in this module.  The sum over the lags of a slice sum (the row *in 3a*).  The floor
  of the lattice variance.  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.ColdPairAxes4D
import Aperanton.SpaceFarSum4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1600000

open Filter Topology MeasureTheory

namespace Aperanton.ColdPairTail4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ColdPairTimeAxis4D Aperanton.ColdPairAxes4D
open Aperanton.SpaceFarSum4D

noncomputable section

/-! ## Part 1. The circular distance -/

/-- **TL1.** The circular distance of an element of `ZMod L` from `0`. -/
def circ {L : ℕ} (t : ZMod L) : ℕ := min t.val (-t).val

/-- Two elements at the circular distance `n` are `n` steps apart, one way or the other. -/
theorem circ_cases {L : ℕ} [NeZero L] (a b : ZMod L) :
    b = a + ((circ (b - a) : ℕ) : ZMod L) ∨ a = b + ((circ (b - a) : ℕ) : ZMod L) := by
  unfold circ
  rcases min_choice (b - a).val (-(b - a)).val with h | h
  · left
    rw [h, ZMod.natCast_zmod_val]
    ring
  · right
    rw [h, ZMod.natCast_zmod_val]
    ring

/-- The circular distance is at most half the period. -/
theorem two_mul_circ_le {L : ℕ} [NeZero L] (t : ZMod L) : 2 * circ t ≤ L := by
  have hlt := ZMod.val_lt t
  have h1 : circ t ≤ t.val := Nat.min_le_left _ _
  have h2 : circ t ≤ (-t).val := Nat.min_le_right _ _
  rw [ZMod.neg_val] at h2
  split_ifs at h2 with h0
  · omega
  · omega

/-! ## Part 2. The sums over one coordinate -/

/-- The translation by `-a` as a permutation of `ZMod L`. -/
private def subEquiv {L : ℕ} (a : ZMod L) : ZMod L ≃ ZMod L where
  toFun t := t - a
  invFun t := t + a
  left_inv t := sub_add_cancel t a
  right_inv t := add_sub_cancel_right t a

/-- The negation as a permutation of `ZMod L`. -/
private def negEquiv (L : ℕ) : ZMod L ≃ ZMod L where
  toFun t := -t
  invFun t := -t
  left_inv t := neg_neg t
  right_inv t := neg_neg t

private lemma sum_val_eq_sum_range {L : ℕ} [NeZero L] (g : ℕ → ℝ) :
    ∑ t : ZMod L, g t.val = ∑ j ∈ Finset.range L, g j :=
  Finset.sum_nbij' (fun t : ZMod L ↦ t.val) (fun j : ℕ ↦ (j : ZMod L))
    (fun t _ ↦ Finset.mem_range.mpr (ZMod.val_lt t)) (fun _ _ ↦ Finset.mem_univ _)
    (fun t _ ↦ ZMod.natCast_zmod_val t)
    (fun j hj ↦ ZMod.val_cast_of_lt (Finset.mem_range.mp hj)) (fun _ _ ↦ rfl)

/-- A nonnegative function of the circular distance from `a`, summed over the circle, is at most
twice its sum over the distances below the period. -/
private lemma sum_circ_le {L : ℕ} [NeZero L] (g : ℕ → ℝ) (hg : ∀ j, 0 ≤ g j) (a : ZMod L) :
    ∑ t : ZMod L, g (circ (t - a)) ≤ 2 * ∑ j ∈ Finset.range L, g j := by
  have hshift : ∑ t : ZMod L, g (circ (t - a)) = ∑ t : ZMod L, g (circ t) :=
    Equiv.sum_comp (subEquiv a) (fun t ↦ g (circ t))
  have hneg : ∑ t : ZMod L, g (-t).val = ∑ t : ZMod L, g t.val :=
    Equiv.sum_comp (negEquiv L) (fun t ↦ g t.val)
  have hterm : ∀ t : ZMod L, g (circ t) ≤ g t.val + g (-t).val := by
    intro t
    unfold circ
    rcases min_choice t.val (-t).val with h | h
    · rw [h]
      linarith [hg (-t).val]
    · rw [h]
      linarith [hg t.val]
  calc ∑ t : ZMod L, g (circ (t - a)) = ∑ t : ZMod L, g (circ t) := hshift
    _ ≤ ∑ t : ZMod L, (g t.val + g (-t).val) := Finset.sum_le_sum fun t _ ↦ hterm t
    _ = ∑ t : ZMod L, g t.val + ∑ t : ZMod L, g (-t).val := Finset.sum_add_distrib
    _ = 2 * ∑ j ∈ Finset.range L, g j := by
      rw [hneg, sum_val_eq_sum_range]
      ring

private lemma geom_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    ∑ i ∈ Finset.range n, q ^ i ≤ 1 / (1 - q) := by
  have hpos : 0 < 1 - q := by linarith
  have h := geom_sum_mul q n
  have h' : (∑ i ∈ Finset.range n, q ^ i) * (1 - q) = 1 - q ^ n := by linear_combination -h
  rw [le_div_iff₀ hpos, h']
  linarith [pow_nonneg hq0 n]

private lemma far_geom_le {q : ℝ} (hq0 : 0 ≤ q) (ρ n : ℕ) :
    ∑ j ∈ Finset.range n, (if ρ < j then q ^ j else 0) ≤
      q ^ (ρ + 1) * ∑ i ∈ Finset.range (n - (ρ + 1)), q ^ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    by_cases h : ρ < n
    · have hn : n + 1 - (ρ + 1) = (n - (ρ + 1)) + 1 := by omega
      have hpow : q ^ (ρ + 1) * q ^ (n - (ρ + 1)) = q ^ n := by
        rw [← pow_add]
        congr 1
        omega
      rw [hn, Finset.sum_range_succ, mul_add, hpow]
      simp only [h, ↓reduceIte]
      linarith
    · have h1 : n - (ρ + 1) = 0 := by omega
      have h2 : n + 1 - (ρ + 1) = 0 := by omega
      rw [h1] at ih
      rw [h2]
      simp only [h, ↓reduceIte, add_zero]
      exact ih

/-- **TL2a.** The sum over the circle of `q` to the circular distance from `a`. -/
theorem sum_pow_circ_le {L : ℕ} [NeZero L] {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (a : ZMod L) :
    ∑ t : ZMod L, q ^ circ (t - a) ≤ 2 / (1 - q) := by
  have h := sum_circ_le (fun j ↦ q ^ j) (fun j ↦ pow_nonneg hq0 j) a
  have hg := geom_le hq0 hq1 L
  calc ∑ t : ZMod L, q ^ circ (t - a) ≤ 2 * ∑ j ∈ Finset.range L, q ^ j := h
    _ ≤ 2 * (1 / (1 - q)) := by linarith
    _ = 2 / (1 - q) := by ring

/-- **TL2b.** The part of that sum at the circular distances above `ρ`. -/
theorem sum_far_pow_circ_le {L : ℕ} [NeZero L] {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (a : ZMod L) (ρ : ℕ) :
    ∑ t : ZMod L, (if ρ < circ (t - a) then q ^ circ (t - a) else 0) ≤
      2 * q ^ (ρ + 1) / (1 - q) := by
  have hg0 : ∀ j : ℕ, 0 ≤ (if ρ < j then q ^ j else 0 : ℝ) := by
    intro j
    split_ifs
    · exact pow_nonneg hq0 j
    · exact le_refl 0
  have h := sum_circ_le (fun j ↦ if ρ < j then q ^ j else 0) hg0 a
  have hf := far_geom_le hq0 ρ L
  have hg := geom_le hq0 hq1 (L - (ρ + 1))
  have hq' : 0 ≤ q ^ (ρ + 1) := pow_nonneg hq0 _
  have h3 : q ^ (ρ + 1) * ∑ i ∈ Finset.range (L - (ρ + 1)), q ^ i ≤
      q ^ (ρ + 1) * (1 / (1 - q)) := mul_le_mul_of_nonneg_left hg hq'
  calc ∑ t : ZMod L, (if ρ < circ (t - a) then q ^ circ (t - a) else 0)
      ≤ 2 * ∑ j ∈ Finset.range L, (if ρ < j then q ^ j else 0) := h
    _ ≤ 2 * (q ^ (ρ + 1) * (1 / (1 - q))) := by linarith
    _ = 2 * q ^ (ρ + 1) / (1 - q) := by ring

/-! ## Part 3. The rate of the tail -/

/-- The rate of the tail per lattice step: `(17/20)^(1/(4 N₀))`. -/
def tailRate (N₀ : ℕ) : ℝ := (17 / 20 : ℝ) ^ ((1 : ℝ) / (4 * (N₀ : ℝ)))

theorem tailRate_pos (N₀ : ℕ) : 0 < tailRate N₀ :=
  Real.rpow_pos_of_pos (by norm_num) _

theorem tailRate_lt_one {N₀ : ℕ} (hN₀ : 0 < N₀) : tailRate N₀ < 1 := by
  have hN : (0 : ℝ) < (N₀ : ℝ) := Nat.cast_pos.mpr hN₀
  exact Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)

/-- The rate of the cluster inequality at `m` steps is the fourth power of the rate of the tail
at `m` steps. -/
theorem tailRate_pow {N₀ : ℕ} (hN₀ : 0 < N₀) (m : ℕ) :
    (17 / 20 : ℝ) ^ ((m : ℝ) / (N₀ : ℝ)) = tailRate N₀ ^ (4 * m) := by
  have he : (1 / (4 * (N₀ : ℝ))) * ((4 * m : ℕ) : ℝ) = (m : ℝ) / (N₀ : ℝ) := by
    push_cast
    rw [div_mul_eq_mul_div, one_mul]
    exact mul_div_mul_left _ _ (by norm_num)
  unfold tailRate
  rw [← he, Real.rpow_mul (by norm_num), Real.rpow_natCast]

/-- A product over the four axes with one distinguished factor. -/
private lemma prod_ite_single (ν : Fin 4) (a b : ℝ) :
    ∏ μ : Fin 4, (if μ = ν then a else b) = a * b ^ 3 := by
  have hrest : ∀ μ ∈ (Finset.univ : Finset (Fin 4)).erase ν,
      (if μ = ν then a else b) = b := fun μ hμ ↦ by
    simp only [Finset.ne_of_mem_erase hμ, ↓reduceIte]
  have hcard : ((Finset.univ : Finset (Fin 4)).erase ν).card = 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ ν), Finset.card_univ, Fintype.card_fin]
  rw [← Finset.mul_prod_erase Finset.univ (fun μ : Fin 4 ↦ if μ = ν then a else b)
    (Finset.mem_univ ν), Finset.prod_congr rfl hrest, Finset.prod_const, hcard]
  simp

/-- The number of the sites of the cubic torus. -/
private lemma card_site_cube4 (L : ℕ) [NeZero L] :
    (Fintype.card (Site4D (cube4 L)) : ℝ) = (L : ℝ) ^ 4 := by
  rw [card_site4D (cube4 L)]
  simp [cube4]

/-! ## Part 4. The sum over the far plaquettes of one plane -/

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- One far base site: the bound of `ColdPairAxes4D` along the axis of the largest circular
offset, written as a product over the four axes. -/
private lemma far_site_abs_le {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 < β)
    {N₀ : ℕ} (hN₀ : 0 < N₀) (hcold : swapDefect4D G (charPlaq G R) β N₀ ≤ 1 / 80) (k : ℕ)
    (hk : 1 ≤ k) (M : ℕ) [NeZero M] (hM : M = 2 ^ k * N₀) (hM4 : 4 ≤ M)
    (x w : Site4D (cube4 (2 * M))) (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 })
    (ρ : ℕ) (hρ : 3 ≤ ρ) (hfar : ∃ i : Fin 3, ρ < circ (w i.succ - x i.succ)) :
    |cubePlaqCov (N := cube4 (2 * M)) (charPlaq G R) β x (w, pq)| ≤
      (3 * (d : ℝ) + 2) / d * (3 * (d : ℝ) + 2) *
        ((tailRate N₀ ^ 12)⁻¹ * ∏ μ : Fin 4, tailRate N₀ ^ circ (w μ - x μ) +
          4 * (17 / 20 : ℝ) ^ (2 ^ (k - 1))) := by
  obtain ⟨i, hi⟩ := hfar
  obtain ⟨μs, -, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 4))
    (fun μ : Fin 4 ↦ circ (w μ - x μ)) ⟨0, Finset.mem_univ 0⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = circ (w μs - x μs) := ⟨_, rfl⟩
  have hc : ∀ μ : Fin 4, circ (w μ - x μ) ≤ n := fun μ ↦ by
    rw [hn]
    exact hmax μ (Finset.mem_univ μ)
  have hn_gt : ρ < n := lt_of_lt_of_le hi (hc i.succ)
  have h2n : 2 * n ≤ 2 * M := by
    rw [hn]
    exact two_mul_circ_le (w μs - x μs)
  have hq0 : 0 ≤ tailRate N₀ := (tailRate_pos N₀).le
  have hq1 : tailRate N₀ ≤ 1 := (tailRate_lt_one hN₀).le
  have hCX : 0 ≤ (3 * (d : ℝ) + 2) / d * (3 * (d : ℝ) + 2) :=
    mul_nonneg
      (div_nonneg (add_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg d)) (by norm_num))
        (Nat.cast_nonneg d))
      (add_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg d)) (by norm_num))
  have hax : |cubePlaqCov (N := cube4 (2 * M)) (charPlaq G R) β x (w, pq)| ≤
      (3 * (d : ℝ) + 2) / d * (3 * (d : ℝ) + 2) *
        ((17 / 20 : ℝ) ^ (((n - 3 : ℕ) : ℝ) / (N₀ : ℝ)) +
          4 * (17 / 20 : ℝ) ^ (2 ^ (k - 1))) := by
    rcases circ_cases (x μs) (w μs) with hup | hdown
    · rw [← hn] at hup
      exact cube_plaq_axis_up_abs_le R hβ hN₀ hcold k hk M hM hM4 μs x w pq n (by omega)
        (by omega) hup
    · rw [← hn] at hdown
      exact cube_plaq_axis_down_abs_le R hβ hN₀ hcold k hk M hM hM4 μs x w pq n (by omega)
        (by omega) hdown
  have hsum : ∑ μ : Fin 4, circ (w μ - x μ) ≤ 4 * n := by
    rw [Fin.sum_univ_four]
    have h0 := hc 0
    have h1 := hc 1
    have h2 := hc 2
    have h3 := hc 3
    omega
  have hprod : ∏ μ : Fin 4, tailRate N₀ ^ circ (w μ - x μ) =
      tailRate N₀ ^ ∑ μ : Fin 4, circ (w μ - x μ) :=
    Finset.prod_pow_eq_pow_sum Finset.univ (fun μ : Fin 4 ↦ circ (w μ - x μ)) (tailRate N₀)
  have hstep : tailRate N₀ ^ (4 * (n - 3)) * tailRate N₀ ^ 12 ≤
      ∏ μ : Fin 4, tailRate N₀ ^ circ (w μ - x μ) := by
    rw [hprod, ← pow_add, show 4 * (n - 3) + 12 = 4 * n by omega]
    exact pow_le_pow_of_le_one hq0 hq1 hsum
  have h12 : 0 < tailRate N₀ ^ 12 := pow_pos (tailRate_pos N₀) 12
  have hle : (17 / 20 : ℝ) ^ (((n - 3 : ℕ) : ℝ) / (N₀ : ℝ)) ≤
      (tailRate N₀ ^ 12)⁻¹ * ∏ μ : Fin 4, tailRate N₀ ^ circ (w μ - x μ) := by
    rw [tailRate_pow hN₀ (n - 3), ← div_eq_inv_mul]
    exact (le_div_iff₀ h12).mpr hstep
  exact hax.trans (mul_le_mul_of_nonneg_left (by linarith) hCX)

/-- The sum over the sites of the product over the axes of the rate to the circular offsets,
restricted to the sites far along the axis `ν`. -/
private lemma sum_far_prod_le {N₀ : ℕ} (hN₀ : 0 < N₀) (M : ℕ) [NeZero M]
    (x : Site4D (cube4 (2 * M))) (ρ : ℕ) (ν : Fin 4) :
    ∑ w : Site4D (cube4 (2 * M)),
        (if ρ < circ (w ν - x ν) then ∏ μ : Fin 4, tailRate N₀ ^ circ (w μ - x μ) else 0) ≤
      2 * tailRate N₀ ^ (ρ + 1) / (1 - tailRate N₀) * (2 / (1 - tailRate N₀)) ^ 3 := by
  have hq0 : 0 ≤ tailRate N₀ := (tailRate_pos N₀).le
  have hq1 : tailRate N₀ < 1 := tailRate_lt_one hN₀
  have hpt : ∀ w : Site4D (cube4 (2 * M)),
      (if ρ < circ (w ν - x ν) then ∏ μ : Fin 4, tailRate N₀ ^ circ (w μ - x μ) else 0) =
        ∏ μ : Fin 4, (if μ = ν then
          (if ρ < circ (w μ - x μ) then tailRate N₀ ^ circ (w μ - x μ) else 0)
          else tailRate N₀ ^ circ (w μ - x μ)) := by
    intro w
    by_cases hc : ρ < circ (w ν - x ν)
    · simp only [hc, ↓reduceIte]
      refine Finset.prod_congr rfl fun μ _ ↦ ?_
      by_cases hμ : μ = ν
      · subst hμ
        simp only [hc, ↓reduceIte]
      · simp only [hμ, ↓reduceIte]
    · simp only [hc, ↓reduceIte]
      refine (Finset.prod_eq_zero (Finset.mem_univ ν) ?_).symm
      simp only [hc, ↓reduceIte]
  have hfac := Fintype.prod_sum
    (fun (μ : Fin 4) (t : ZMod (cube4 (2 * M) μ)) ↦
      (if μ = ν then (if ρ < circ (t - x μ) then tailRate N₀ ^ circ (t - x μ) else 0)
        else tailRate N₀ ^ circ (t - x μ)))
  have hbound : ∏ μ : Fin 4, ∑ t : ZMod (cube4 (2 * M) μ),
        (if μ = ν then (if ρ < circ (t - x μ) then tailRate N₀ ^ circ (t - x μ) else 0)
          else tailRate N₀ ^ circ (t - x μ)) ≤
      ∏ μ : Fin 4, (if μ = ν then 2 * tailRate N₀ ^ (ρ + 1) / (1 - tailRate N₀)
        else 2 / (1 - tailRate N₀)) := by
    refine Finset.prod_le_prod₀ (fun μ _ ↦ ?_) (fun μ _ ↦ ?_)
    · refine Finset.sum_nonneg fun t _ ↦ ?_
      by_cases hμ : μ = ν
      · simp only [hμ, ↓reduceIte]
        split_ifs
        · exact pow_nonneg hq0 _
        · exact le_refl 0
      · simp only [hμ, ↓reduceIte]
        exact pow_nonneg hq0 _
    · by_cases hμ : μ = ν
      · simp only [hμ, ↓reduceIte]
        exact sum_far_pow_circ_le hq0 hq1 (x μ) ρ
      · simp only [hμ, ↓reduceIte]
        exact sum_pow_circ_le hq0 hq1 (x μ)
  calc ∑ w : Site4D (cube4 (2 * M)),
        (if ρ < circ (w ν - x ν) then ∏ μ : Fin 4, tailRate N₀ ^ circ (w μ - x μ) else 0)
      = ∑ w : Site4D (cube4 (2 * M)), ∏ μ : Fin 4, (if μ = ν then
          (if ρ < circ (w μ - x μ) then tailRate N₀ ^ circ (w μ - x μ) else 0)
          else tailRate N₀ ^ circ (w μ - x μ)) := Finset.sum_congr rfl fun w _ ↦ hpt w
    _ = ∏ μ : Fin 4, ∑ t : ZMod (cube4 (2 * M) μ),
        (if μ = ν then (if ρ < circ (t - x μ) then tailRate N₀ ^ circ (t - x μ) else 0)
          else tailRate N₀ ^ circ (t - x μ)) := hfac.symm
    _ ≤ ∏ μ : Fin 4, (if μ = ν then 2 * tailRate N₀ ^ (ρ + 1) / (1 - tailRate N₀)
        else 2 / (1 - tailRate N₀)) := hbound
    _ = 2 * tailRate N₀ ^ (ρ + 1) / (1 - tailRate N₀) * (2 / (1 - tailRate N₀)) ^ 3 :=
      prod_ite_single ν _ _

/-- **TL4. THE SUM OVER THE FAR PLAQUETTES OF ONE PLANE.**  One cold box `N₀`, the cubic torus of
side `2M`, `M = 2^k N₀ ≥ 4`, `k ≥ 1`, a cell `x`, a plane `pq`, `ρ ≥ 3`: the sum over the base
sites `w` whose circular offset from `x` is above `ρ` along some axis of space. -/
theorem cold_far_sum_le {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 < β)
    {N₀ : ℕ} (hN₀ : 0 < N₀) (hcold : swapDefect4D G (charPlaq G R) β N₀ ≤ 1 / 80) (k : ℕ)
    (hk : 1 ≤ k) (M : ℕ) [NeZero M] (hM : M = 2 ^ k * N₀) (hM4 : 4 ≤ M)
    (x : Site4D (cube4 (2 * M))) (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 })
    (ρ : ℕ) (hρ : 3 ≤ ρ) :
    ∑ w : Site4D (cube4 (2 * M)),
        (if ∃ i : Fin 3, ρ < circ (w i.succ - x i.succ) then
          |cubePlaqCov (N := cube4 (2 * M)) (charPlaq G R) β x (w, pq)| else 0) ≤
      (3 * (d : ℝ) + 2) / d * (3 * (d : ℝ) + 2) *
        (48 * tailRate N₀ ^ (ρ + 1) / (tailRate N₀ ^ 12 * (1 - tailRate N₀) ^ 4) +
          4 * ((2 * M : ℕ) : ℝ) ^ 4 * (17 / 20 : ℝ) ^ (2 ^ (k - 1))) := by
  have hq0 : 0 ≤ tailRate N₀ := (tailRate_pos N₀).le
  have h12 : 0 < tailRate N₀ ^ 12 := pow_pos (tailRate_pos N₀) 12
  have h1q : 0 < 1 - tailRate N₀ := by linarith [tailRate_lt_one hN₀]
  have hv : 0 ≤ (17 / 20 : ℝ) ^ (2 ^ (k - 1)) := pow_nonneg (by norm_num) _
  obtain ⟨C₂, hC₂⟩ : ∃ C₂ : ℝ, C₂ = (3 * (d : ℝ) + 2) / d * (3 * (d : ℝ) + 2) := ⟨_, rfl⟩
  have hC0 : 0 ≤ C₂ := by
    rw [hC₂]
    exact mul_nonneg
      (div_nonneg (add_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg d)) (by norm_num))
        (Nat.cast_nonneg d))
      (add_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg d)) (by norm_num))
  rw [← hC₂]
  have hP0 : ∀ w : Site4D (cube4 (2 * M)),
      0 ≤ ∏ μ : Fin 4, tailRate N₀ ^ circ (w μ - x μ) :=
    fun w ↦ Finset.prod_nonneg fun μ _ ↦ pow_nonneg hq0 _
  have hT0 : ∀ (w : Site4D (cube4 (2 * M))) (i : Fin 3),
      0 ≤ (if ρ < circ (w i.succ - x i.succ) then
        ∏ μ : Fin 4, tailRate N₀ ^ circ (w μ - x μ) else 0) := by
    intro w i
    split_ifs
    · exact hP0 w
    · exact le_refl 0
  have hterm : ∀ w : Site4D (cube4 (2 * M)),
      (if ∃ i : Fin 3, ρ < circ (w i.succ - x i.succ) then
        |cubePlaqCov (N := cube4 (2 * M)) (charPlaq G R) β x (w, pq)| else 0) ≤
        C₂ * (tailRate N₀ ^ 12)⁻¹ * ∑ i : Fin 3,
            (if ρ < circ (w i.succ - x i.succ) then
              ∏ μ : Fin 4, tailRate N₀ ^ circ (w μ - x μ) else 0) +
          C₂ * (4 * (17 / 20 : ℝ) ^ (2 ^ (k - 1))) := by
    intro w
    have hS0 : 0 ≤ ∑ i : Fin 3, (if ρ < circ (w i.succ - x i.succ) then
        ∏ μ : Fin 4, tailRate N₀ ^ circ (w μ - x μ) else 0) :=
      Finset.sum_nonneg fun i _ ↦ hT0 w i
    have hA0 : 0 ≤ C₂ * (tailRate N₀ ^ 12)⁻¹ := mul_nonneg hC0 (inv_nonneg.mpr h12.le)
    by_cases hfar : ∃ i : Fin 3, ρ < circ (w i.succ - x i.succ)
    · simp only [hfar, ↓reduceIte]
      have hb := far_site_abs_le R hβ hN₀ hcold k hk M hM hM4 x w pq ρ hρ hfar
      rw [← hC₂] at hb
      obtain ⟨i, hi⟩ := hfar
      have hone : ∏ μ : Fin 4, tailRate N₀ ^ circ (w μ - x μ) ≤
          ∑ i : Fin 3, (if ρ < circ (w i.succ - x i.succ) then
            ∏ μ : Fin 4, tailRate N₀ ^ circ (w μ - x μ) else 0) := by
        have hsingle := Finset.single_le_sum (f := fun i : Fin 3 ↦
          (if ρ < circ (w i.succ - x i.succ) then
            ∏ μ : Fin 4, tailRate N₀ ^ circ (w μ - x μ) else 0))
          (fun i _ ↦ hT0 w i) (Finset.mem_univ i)
        simp only [hi, ↓reduceIte] at hsingle
        exact hsingle
      have hmul : C₂ * (tailRate N₀ ^ 12)⁻¹ * ∏ μ : Fin 4, tailRate N₀ ^ circ (w μ - x μ) ≤
          C₂ * (tailRate N₀ ^ 12)⁻¹ * ∑ i : Fin 3,
            (if ρ < circ (w i.succ - x i.succ) then
              ∏ μ : Fin 4, tailRate N₀ ^ circ (w μ - x μ) else 0) :=
        mul_le_mul_of_nonneg_left hone hA0
      calc |cubePlaqCov (N := cube4 (2 * M)) (charPlaq G R) β x (w, pq)|
          ≤ C₂ * ((tailRate N₀ ^ 12)⁻¹ * ∏ μ : Fin 4, tailRate N₀ ^ circ (w μ - x μ) +
              4 * (17 / 20 : ℝ) ^ (2 ^ (k - 1))) := hb
        _ = C₂ * (tailRate N₀ ^ 12)⁻¹ * ∏ μ : Fin 4, tailRate N₀ ^ circ (w μ - x μ) +
              C₂ * (4 * (17 / 20 : ℝ) ^ (2 ^ (k - 1))) := by ring
        _ ≤ _ := by linarith
    · simp only [hfar, ↓reduceIte]
      have h1 := mul_nonneg hA0 hS0
      have h2 : 0 ≤ C₂ * (4 * (17 / 20 : ℝ) ^ (2 ^ (k - 1))) :=
        mul_nonneg hC0 (mul_nonneg (by norm_num) hv)
      linarith
  have hsum3 : ∑ w : Site4D (cube4 (2 * M)), ∑ i : Fin 3,
        (if ρ < circ (w i.succ - x i.succ) then
          ∏ μ : Fin 4, tailRate N₀ ^ circ (w μ - x μ) else 0) ≤
      3 * (2 * tailRate N₀ ^ (ρ + 1) / (1 - tailRate N₀) * (2 / (1 - tailRate N₀)) ^ 3) := by
    rw [Finset.sum_comm]
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 3)))
      (fun i _ ↦ sum_far_prod_le hN₀ M x ρ i.succ)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin] at h
    simpa using h
  have hcard : (Fintype.card (Site4D (cube4 (2 * M))) : ℝ) = ((2 * M : ℕ) : ℝ) ^ 4 :=
    card_site_cube4 (2 * M)
  calc ∑ w : Site4D (cube4 (2 * M)),
        (if ∃ i : Fin 3, ρ < circ (w i.succ - x i.succ) then
          |cubePlaqCov (N := cube4 (2 * M)) (charPlaq G R) β x (w, pq)| else 0)
      ≤ ∑ w : Site4D (cube4 (2 * M)),
          (C₂ * (tailRate N₀ ^ 12)⁻¹ * ∑ i : Fin 3,
              (if ρ < circ (w i.succ - x i.succ) then
                ∏ μ : Fin 4, tailRate N₀ ^ circ (w μ - x μ) else 0) +
            C₂ * (4 * (17 / 20 : ℝ) ^ (2 ^ (k - 1)))) :=
        Finset.sum_le_sum fun w _ ↦ hterm w
    _ = C₂ * (tailRate N₀ ^ 12)⁻¹ * ∑ w : Site4D (cube4 (2 * M)), ∑ i : Fin 3,
            (if ρ < circ (w i.succ - x i.succ) then
              ∏ μ : Fin 4, tailRate N₀ ^ circ (w μ - x μ) else 0) +
          (Fintype.card (Site4D (cube4 (2 * M))) : ℝ) *
            (C₂ * (4 * (17 / 20 : ℝ) ^ (2 ^ (k - 1)))) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul]
    _ ≤ C₂ * (tailRate N₀ ^ 12)⁻¹ *
          (3 * (2 * tailRate N₀ ^ (ρ + 1) / (1 - tailRate N₀) * (2 / (1 - tailRate N₀)) ^ 3)) +
          (Fintype.card (Site4D (cube4 (2 * M))) : ℝ) *
            (C₂ * (4 * (17 / 20 : ℝ) ^ (2 ^ (k - 1)))) := by
        have hA0 : 0 ≤ C₂ * (tailRate N₀ ^ 12)⁻¹ := mul_nonneg hC0 (inv_nonneg.mpr h12.le)
        linarith [mul_le_mul_of_nonneg_left hsum3 hA0]
    _ = C₂ * (48 * tailRate N₀ ^ (ρ + 1) / (tailRate N₀ ^ 12 * (1 - tailRate N₀) ^ 4) +
          4 * ((2 * M : ℕ) : ℝ) ^ 4 * (17 / 20 : ℝ) ^ (2 ^ (k - 1))) := by
        rw [hcard]
        field_simp
        ring


/-! ## Part 5. For every `ε` there are `ρ` and `j₀` -/

private lemma twenty_mul_le_two_pow (j : ℕ) : 20 * (j + 9) ≤ 2 ^ (j + 8) := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    have h : 2 ^ (j + 1 + 8) = 2 * 2 ^ (j + 8) := by
      rw [show j + 1 + 8 = (j + 8) + 1 by omega, pow_succ]
      ring
    omega

/-- `16^k r^(2^(k−1))` tends to `0`: from nine doublings on it is below a geometric sequence. -/
private lemma pow_sixteen_mul_le {δ : ℝ} (hδ : 0 < δ) :
    ∃ j₀ : ℕ, 9 ≤ j₀ ∧ ∀ k : ℕ, j₀ ≤ k →
      (16 : ℝ) ^ k * (17 / 20 : ℝ) ^ (2 ^ (k - 1)) ≤ δ := by
  have hc0 : (0 : ℝ) ≤ 16 * (17 / 20 : ℝ) ^ 20 := by norm_num
  have hc1 : (16 : ℝ) * (17 / 20 : ℝ) ^ 20 < 1 := by norm_num
  obtain ⟨j₁, hj₁⟩ := exists_pow_lt_of_lt_one hδ hc1
  refine ⟨max j₁ 9, le_max_right _ _, fun k hk ↦ ?_⟩
  have hk1 : j₁ ≤ k := le_trans (le_max_left _ _) hk
  have hk9 : 9 ≤ k := le_trans (le_max_right _ _) hk
  have h20 : 20 * k ≤ 2 ^ (k - 1) := by
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = j + 9 := ⟨k - 9, by omega⟩
    have h := twenty_mul_le_two_pow j
    have e : j + 9 - 1 = j + 8 := by omega
    rw [e]
    exact h
  have hr0 : (0 : ℝ) ≤ 17 / 20 := by norm_num
  have hr1 : (17 / 20 : ℝ) ≤ 1 := by norm_num
  have h1 : (17 / 20 : ℝ) ^ (2 ^ (k - 1)) ≤ (17 / 20 : ℝ) ^ (20 * k) :=
    pow_le_pow_of_le_one hr0 hr1 h20
  have h2 : (16 : ℝ) ^ k * (17 / 20 : ℝ) ^ (20 * k) = (16 * (17 / 20 : ℝ) ^ 20) ^ k := by
    rw [mul_pow, pow_mul]
  have h3 : (16 * (17 / 20 : ℝ) ^ 20) ^ k ≤ (16 * (17 / 20 : ℝ) ^ 20) ^ j₁ :=
    pow_le_pow_of_le_one hc0 hc1.le hk1
  have h16 : (0 : ℝ) ≤ (16 : ℝ) ^ k := pow_nonneg (by norm_num) k
  calc (16 : ℝ) ^ k * (17 / 20 : ℝ) ^ (2 ^ (k - 1))
      ≤ (16 : ℝ) ^ k * (17 / 20 : ℝ) ^ (20 * k) := mul_le_mul_of_nonneg_left h1 h16
    _ = (16 * (17 / 20 : ℝ) ^ 20) ^ k := h2
    _ ≤ (16 * (17 / 20 : ℝ) ^ 20) ^ j₁ := h3
    _ ≤ δ := hj₁.le

/-- A product is at most `ε / 2` once its second factor is at most `ε / (2 (A + 1))`. -/
private lemma half_bound {A ε t : ℝ} (hA : 0 ≤ A) (hε : 0 < ε) (ht : t ≤ ε / (2 * (A + 1))) :
    A * t ≤ ε / 2 := by
  have hD : 0 < 2 * (A + 1) := by linarith
  have hu : 0 < ε / (2 * (A + 1)) := div_pos hε hD
  have hmul : ε / (2 * (A + 1)) * (2 * (A + 1)) = ε := div_mul_cancel₀ ε hD.ne'
  have h1 : A * t ≤ A * (ε / (2 * (A + 1))) := mul_le_mul_of_nonneg_left ht hA
  nlinarith

/-- **TL5. FOR EVERY `ε > 0` THERE ARE `ρ` AND `j₀`**, depending on `N₀`, `d` and `ε` only, such
that from `j₀` doublings on, at every coupling at which the box of side `N₀` is cold, for every
cell and every plane, the sum of TL4 is at most `ε`. -/
theorem exists_far_sum_le {d : ℕ} (R : ContUnitaryRep G d) {N₀ : ℕ} (hN₀ : 0 < N₀) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ ρ j₀ : ℕ, 3 ≤ ρ ∧ 2 ≤ j₀ ∧ ∀ (β : ℝ), 0 < β →
      swapDefect4D G (charPlaq G R) β N₀ ≤ 1 / 80 → ∀ (k : ℕ), j₀ ≤ k →
        ∀ (M : ℕ) [NeZero M], M = 2 ^ k * N₀ →
          ∀ (x : Site4D (cube4 (2 * M))) (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }),
            ∑ w : Site4D (cube4 (2 * M)),
              (if ∃ i : Fin 3, ρ < circ (w i.succ - x i.succ) then
                |cubePlaqCov (N := cube4 (2 * M)) (charPlaq G R) β x (w, pq)| else 0) ≤ ε := by
  obtain ⟨C₂, hC₂⟩ : ∃ C₂ : ℝ, C₂ = (3 * (d : ℝ) + 2) / d * (3 * (d : ℝ) + 2) := ⟨_, rfl⟩
  have hC0 : 0 ≤ C₂ := by
    rw [hC₂]
    exact mul_nonneg
      (div_nonneg (add_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg d)) (by norm_num))
        (Nat.cast_nonneg d))
      (add_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg d)) (by norm_num))
  have hq0 : 0 < tailRate N₀ := tailRate_pos N₀
  have hq1 : tailRate N₀ < 1 := tailRate_lt_one hN₀
  have h1q : 0 < 1 - tailRate N₀ := by linarith
  obtain ⟨K₁, hK₁⟩ : ∃ K₁ : ℝ, K₁ = 48 / (tailRate N₀ ^ 12 * (1 - tailRate N₀) ^ 4) :=
    ⟨_, rfl⟩
  have hK₁0 : 0 ≤ K₁ := by
    rw [hK₁]
    exact div_nonneg (by norm_num) (mul_nonneg (pow_nonneg hq0.le 12) (pow_nonneg h1q.le 4))
  have hA1 : 0 ≤ C₂ * K₁ := mul_nonneg hC0 hK₁0
  have hN4 : (0 : ℝ) ≤ 64 * (N₀ : ℝ) ^ 4 := mul_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg N₀) 4)
  have hA2 : 0 ≤ C₂ * (64 * (N₀ : ℝ) ^ 4) := mul_nonneg hC0 hN4
  have hδ₁ : 0 < ε / (2 * (C₂ * K₁ + 1)) := div_pos hε (by linarith)
  have hδ₂ : 0 < ε / (2 * (C₂ * (64 * (N₀ : ℝ) ^ 4) + 1)) := div_pos hε (by linarith)
  obtain ⟨n₁, hn₁⟩ := exists_pow_lt_of_lt_one hδ₁ hq1
  obtain ⟨j₁, hj9, hj₁⟩ := pow_sixteen_mul_le hδ₂
  refine ⟨max n₁ 3, j₁, le_max_right _ _, by omega, fun β hβ hcold k hk M _ hM x pq ↦ ?_⟩
  have hk1 : 1 ≤ k := by omega
  have hM4 : 4 ≤ M := by
    have h4 : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h5 : 2 ^ k ≤ 2 ^ k * N₀ := Nat.le_mul_of_pos_right _ hN₀
    omega
  have hmain := cold_far_sum_le R hβ hN₀ hcold k hk1 M hM hM4 x pq (max n₁ 3) (le_max_right _ _)
  rw [← hC₂] at hmain
  refine hmain.trans ?_
  have hρn : n₁ ≤ max n₁ 3 + 1 := by
    have := le_max_left n₁ 3
    omega
  have hpowρ : tailRate N₀ ^ (max n₁ 3 + 1) ≤ ε / (2 * (C₂ * K₁ + 1)) :=
    (pow_le_pow_of_le_one hq0.le hq1.le hρn).trans hn₁.le
  have hfirst : C₂ * K₁ * tailRate N₀ ^ (max n₁ 3 + 1) ≤ ε / 2 := half_bound hA1 hε hpowρ
  have hsecond : C₂ * (64 * (N₀ : ℝ) ^ 4) *
      ((16 : ℝ) ^ k * (17 / 20 : ℝ) ^ (2 ^ (k - 1))) ≤ ε / 2 := half_bound hA2 hε (hj₁ k hk)
  have hMR : ((2 * M : ℕ) : ℝ) = 2 * ((2 : ℝ) ^ k * (N₀ : ℝ)) := by
    exact_mod_cast congrArg (fun n : ℕ ↦ 2 * n) hM
  have h16 : ((2 : ℝ) ^ k) ^ 4 = (16 : ℝ) ^ k := by
    have e16 : (16 : ℝ) = 2 ^ 4 := by norm_num
    rw [e16, ← pow_mul, ← pow_mul, mul_comm]
  have hM4R : ((2 * M : ℕ) : ℝ) ^ 4 = 16 * (16 : ℝ) ^ k * (N₀ : ℝ) ^ 4 := by
    rw [hMR, mul_pow, mul_pow, h16]
    ring
  have e1 : 48 * tailRate N₀ ^ (max n₁ 3 + 1) / (tailRate N₀ ^ 12 * (1 - tailRate N₀) ^ 4) =
      K₁ * tailRate N₀ ^ (max n₁ 3 + 1) := by
    rw [hK₁]
    ring
  have e2 : 4 * ((2 * M : ℕ) : ℝ) ^ 4 * (17 / 20 : ℝ) ^ (2 ^ (k - 1)) =
      64 * (N₀ : ℝ) ^ 4 * ((16 : ℝ) ^ k * (17 / 20 : ℝ) ^ (2 ^ (k - 1))) := by
    rw [hM4R]
    ring
  rw [e1, e2]
  have e3 : C₂ * (K₁ * tailRate N₀ ^ (max n₁ 3 + 1) +
      64 * (N₀ : ℝ) ^ 4 * ((16 : ℝ) ^ k * (17 / 20 : ℝ) ^ (2 ^ (k - 1)))) =
      C₂ * K₁ * tailRate N₀ ^ (max n₁ 3 + 1) +
        C₂ * (64 * (N₀ : ℝ) ^ 4) * ((16 : ℝ) ^ k * (17 / 20 : ℝ) ^ (2 ^ (k - 1))) := by ring
  rw [e3]
  linarith

/-! ## Part 6. TL4 and TL5 on the far sum of `SpaceFarSum4D` -/

/-- The far side of `SpaceFarSum4D.spaceNear`, by the circular distance: an axis of space along
which the base site is more than `ρ` steps from the cell, both ways round. -/
theorem not_spaceNear_iff_circ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (ρ : ℕ) (x w : Site4D N) :
    ¬ spaceNear ρ x w ↔ ∃ i : Fin 3, ρ < circ (w i.succ - x i.succ) := by
  rw [not_spaceNear_iff_val]
  refine exists_congr fun i ↦ ?_
  unfold circ
  rw [lt_min_iff, neg_sub]

/-- **THE FAR SUM IS AT MOST THE SUM, OVER THE SIX PLANES, OF THE SUMS OVER THE FAR BASE SITES.**
On every box, at every coupling, for every plaquette function.  The far sum reads the planes of
space only; the planes with a time axis are kept on the right, where they add terms that are
not negative. -/
theorem farSum_le_sum_planes {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (s : G → ℝ) (β : ℝ)
    (x : Site4D N) (ρ : ℕ) :
    farSum s β x ρ ≤ ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, ∑ w : Site4D N,
      (if ∃ i : Fin 3, ρ < circ (w i.succ - x i.succ) then
        |cubePlaqCov s β x (w, pq)| else 0) := by
  have hsub : farPlaq x ρ ⊆ (Finset.univ : Finset (Plaquette4D N)).filter
      (fun p ↦ ∃ i : Fin 3, ρ < circ (p.1 i.succ - x i.succ)) := by
    intro p hp
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ p, (not_spaceNear_iff_circ ρ x p.1).mp (mem_farPlaq.mp hp).2⟩
  have h1 : farSum s β x ρ ≤ ∑ p ∈ (Finset.univ : Finset (Plaquette4D N)).filter
      (fun p ↦ ∃ i : Fin 3, ρ < circ (p.1 i.succ - x i.succ)), |cubePlaqCov s β x p| :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦ abs_nonneg _
  refine h1.trans (le_of_eq ?_)
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  exact Finset.sum_comm

/-- **TL4 ON THE FAR SUM.**  On `cube4 (2M)` under the cold box, for `ρ ≥ 3`: the far sum of a cell
is at most six times the bound of `cold_far_sum_le`. -/
theorem cold_farSum_le {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 < β) {N₀ : ℕ}
    (hN₀ : 0 < N₀) (hcold : swapDefect4D G (charPlaq G R) β N₀ ≤ 1 / 80) (k : ℕ) (hk : 1 ≤ k)
    (M : ℕ) [NeZero M] (hM : M = 2 ^ k * N₀) (hM4 : 4 ≤ M) (x : Site4D (cube4 (2 * M)))
    (ρ : ℕ) (hρ : 3 ≤ ρ) :
    farSum (N := cube4 (2 * M)) (charPlaq G R) β x ρ ≤
      6 * ((3 * (d : ℝ) + 2) / d * (3 * (d : ℝ) + 2) *
        (48 * tailRate N₀ ^ (ρ + 1) / (tailRate N₀ ^ 12 * (1 - tailRate N₀) ^ 4) +
          4 * ((2 * M : ℕ) : ℝ) ^ 4 * (17 / 20 : ℝ) ^ (2 ^ (k - 1)))) := by
  refine (farSum_le_sum_planes (charPlaq G R) β x ρ).trans ?_
  have h := Finset.sum_le_sum
    (s := (Finset.univ : Finset { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }))
    (fun pq _ ↦ cold_far_sum_le R hβ hN₀ hcold k hk M hM hM4 x pq ρ hρ)
  have h6 : ((Fintype.card { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } : ℕ) : ℝ) = 6 := by
    rw [card_orientedPlanes4D]
    norm_num
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h6] at h
  exact h

/-- **TL5 ON THE FAR SUM. FOR EVERY `ε > 0` THERE ARE `ρ` AND `j₀`**, depending on `N₀`, `d` and
`ε` only, such that from `j₀` doublings on, at every coupling at which the box of side `N₀` is
cold, the far sum of every cell of `cube4 (2M)`, `M = 2^k N₀`, is at most `ε`. -/
theorem exists_farSum_le {d : ℕ} (R : ContUnitaryRep G d) {N₀ : ℕ} (hN₀ : 0 < N₀) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ ρ j₀ : ℕ, 3 ≤ ρ ∧ 2 ≤ j₀ ∧ ∀ (β : ℝ), 0 < β →
      swapDefect4D G (charPlaq G R) β N₀ ≤ 1 / 80 → ∀ (k : ℕ), j₀ ≤ k →
        ∀ (M : ℕ) [NeZero M], M = 2 ^ k * N₀ →
          ∀ (x : Site4D (cube4 (2 * M))),
            farSum (N := cube4 (2 * M)) (charPlaq G R) β x ρ ≤ ε := by
  obtain ⟨ρ, j₀, hρ, hj₀, h⟩ :=
    exists_far_sum_le R hN₀ (ε := ε / 6) (div_pos hε (by norm_num))
  refine ⟨ρ, j₀, hρ, hj₀, fun β hβ hcold k hk M _ hM x ↦ ?_⟩
  refine (farSum_le_sum_planes (charPlaq G R) β x ρ).trans ?_
  have hsum := Finset.sum_le_sum
    (s := (Finset.univ : Finset { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }))
    (fun pq _ ↦ h β hβ hcold k hk M hM x pq)
  have h6 : ((Fintype.card { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } : ℕ) : ℝ) = 6 := by
    rw [card_orientedPlanes4D]
    norm_num
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h6] at hsum
  linarith

end

end Aperanton.ColdPairTail4D

#print axioms Aperanton.ColdPairTail4D.farSum_le_sum_planes
#print axioms Aperanton.ColdPairTail4D.cold_farSum_le
#print axioms Aperanton.ColdPairTail4D.exists_farSum_le
#print axioms Aperanton.ColdPairTail4D.circ_cases
#print axioms Aperanton.ColdPairTail4D.two_mul_circ_le
#print axioms Aperanton.ColdPairTail4D.sum_pow_circ_le
#print axioms Aperanton.ColdPairTail4D.sum_far_pow_circ_le
#print axioms Aperanton.ColdPairTail4D.tailRate_pow
#print axioms Aperanton.ColdPairTail4D.cold_far_sum_le
#print axioms Aperanton.ColdPairTail4D.exists_far_sum_le
