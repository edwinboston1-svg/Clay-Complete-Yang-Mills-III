/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ColdCubeAllAxisCellCovAndTail4D
import Aperanton.TwoLoopRescaledSchedule4D

/-!
# Box-Averaged Cube Variance, `N₀ ^ 4` Susceptibility, & Macroscopic Top Screening (`BACV`)

Composes `ColdCubeAllAxisCellCovAndTail4D` (`CCAC1`–`CCAC4`) with exact polynomial bounds on
`1 - tailRate N₀` and exact box-averaging algebra on `cube4 (2 * M)`:

1. **`BACV1` (`boxAveragedCubeField`, `ymExpect4D_boxAveragedCubeField_eq_fieldMean`,
   `boxAveragedCubeField_var_eq_sum_cubeCubeCov`):**
   Defines the spatial/spacetime volume average `boxAveragedCubeField s Q U` over any `Q : Finset
   (Site4D N)`, proves its expectation equals `fieldMean s β N (plaqCubeCellField s)` when
   `Q.Nonempty`, and proves the exact double-sum covariance identity
   `ymExpect4D ((boxAveragedCubeField s Q - fieldMean) ^ 2) = (Q.card : ℝ)⁻¹ ^ 2 * ∑_{x, w ∈ Q}
   cubeCubeCov G s β x w`.
2. **`BACV2` (`one_sub_tailRate_ge`, `tailRate_pow_twelve_ge`, `abs_cubeCubeCov_charPlaq_le_two`,
   `card_torusInfDist_le_three_le`, `cold_total_cubeCubeCov_susceptibility_le`):**
   Proves by elementary geometric-sum telescoping (`tailRate N₀ ^ (4 * N₀) = 17 / 20`) that
   `3 / (80 * N₀) ≤ 1 - tailRate N₀` and `3 / 5 ≤ tailRate N₀ ^ 12` for all `0 < N₀`, bounds the
   near-ball `{w | torusInfDist ≤ 3}` by `4096` sites and `|cubeCubeCov| ≤ 2`, and establishes the
   total 4D susceptibility cap
   `∑_w |cubeCubeCov x w| ≤ 8192 + ((3 * d + 2) / d) ^ 2 * (64000000 * N₀ ^ 4 + 4 * (2 * M) ^ 4 *
   (17 / 20) ^ (2 ^ (k - 1)))` under one cold box at `N₀`.
3. **`BACV3` (`cold_boxAveragedCubeField_var_le_inv_card`, `macroCubeSites4D`,
   `macroCubeSites4D_card`, `cold_macroTop_boxAveraged_var_le_and_tendsto_zero`):**
   Proves `O(1 / Q.card)` variance decay for every nonempty `Q`, constructs the centered `4D`
   sub-cube `macroCubeSites4D L r z` of exact size `(2 * r + 1) ^ 4 ≥ 16 * r ^ 4`, and proves that
   under `J2`'s cold-box premise `hcold₁` (`swapDefect4D β_m (dyadicConfBase M₁ m) ≤ 1 / 80`), on
   every macroscopic cube of radius `r_top m ≥ 2 ^ (K m - 3) * dyadicConfBase M₁ m`, the factors
   `N_m ^ 4 / (r_top m) ^ 4 ≤ (1 / 16) ^ (K m - 3)` cancel `N_m ^ 4` identically so the macroscopic
   box-averaged variance tends to `0` for **every** `Tendsto K atTop atTop`!
4. **`BACV4` (`unconditional_boxAveraged_var_inv_card_4D`, Rule 15.6):**
   Unconditional `O(1 / Q.card)` variance bound on Wilson's 4D measure across all dyadic tori
   `cube4 (2 * (2 ^ k * 16))` (`1 ≤ k`) for `0 < β ≤ 1 / (430 * d)`.

## What this file does not prove

* Bounds the variance (`k = 2` moment) of the linear spacetime box average `boxAveragedCubeField`,
  not the non-linear `ballCondExpect` exponential moment or UV shell Bernstein moments.
* `(UNB)` is not proved; `hoffB` is not proved; `hseq` and `hmgf` are not proved; the 4D continuum
  Yang-Mills mass gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.BoxAveragedCubeVarianceAndColdTopHoffB4D

open Filter Topology MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.WilsonTimeSymmetries4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.ColdPairTail4D Aperanton.RescaledOffDiagShellBound4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.Psychrotes Aperanton.SimpleLieMatrixReduction4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.ColdCubeAllAxisCellCovAndTail4D

noncomputable section

/-- **`BACV1a` (`boxAveragedCubeField`).** Normalized average of `plaqCubeCellField s x` over a
    finite set of lattice cells `Q : Finset (Site4D N)`. -/
def boxAveragedCubeField {G : Type*} [Group G] {N : Fin 4 → ℕ}
    (s : G → ℝ) (Q : Finset (Site4D N))
    (U : Link4D N → G) : ℝ :=
  (Q.card : ℝ)⁻¹ * ∑ x ∈ Q, plaqCubeCellField s x U

section BoxAveragedCube

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Section 1 (`BACV1`): `boxAveragedCubeField` & Double-Sum `cubeCubeCov` Variance Identity -/

private lemma continuous_boxAveragedCubeField {N : Fin 4 → ℕ} {s : G → ℝ} (hs : Continuous s)
    (Q : Finset (Site4D N)) :
    Continuous (boxAveragedCubeField s Q) := by
  unfold boxAveragedCubeField
  exact continuous_const.mul
    (continuous_finsetSum Q fun x _ ↦ continuous_plaqCubeCellField hs x)

private lemma ymExpect4D_finset_sum {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {ι : Type*} (S : Finset ι)
    (f : ι → (Link4D N → G) → ℝ) (hf : ∀ i ∈ S, Continuous (f i)) :
    ymExpect4D G s β N (fun U ↦ ∑ i ∈ S, f i U) = ∑ i ∈ S, ymExpect4D G s β N (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simpa using ymExpect4D_const G hs β N 0
  | @insert a S ha ih =>
    have hfa : Continuous (f a) := hf a (Finset.mem_insert_self a S)
    have hfS : Continuous (fun U : Link4D N → G ↦ ∑ i ∈ S, f i U) :=
      continuous_finsetSum S fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hpt : (fun U : Link4D N → G ↦ ∑ i ∈ insert a S, f i U) =
        fun U ↦ f a U + ∑ i ∈ S, f i U := by
      funext U
      exact Finset.sum_insert ha
    rw [hpt, ymExpect4D_add G hs β N hfa hfS,
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

/-- **`BACV1b` (`ymExpect4D_boxAveragedCubeField_eq_fieldMean`).** For every nonempty `Q`,
    `ymExpect4D G s β N (boxAveragedCubeField s Q) = fieldMean s β N (plaqCubeCellField s)`. -/
theorem ymExpect4D_boxAveragedCubeField_eq_fieldMean {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {Q : Finset (Site4D N)} (hQ : Q.Nonempty) :
    ymExpect4D G s β N (boxAveragedCubeField s Q) =
      fieldMean s β N (plaqCubeCellField s) := by
  have hcard_pos : (0 : ℝ) < (Q.card : ℝ) := Nat.cast_pos.mpr hQ.card_pos
  unfold boxAveragedCubeField
  rw [ymExpect4D_const_mul,
    ymExpect4D_finset_sum G hs β Q (fun x ↦ plaqCubeCellField s x)
      (fun x _ ↦ continuous_plaqCubeCellField hs x)]
  have hconst : ∀ x ∈ Q,
      ymExpect4D G s β N (plaqCubeCellField s x) = fieldMean s β N (plaqCubeCellField s) :=
    fun x _ ↦ mean_site β (plaqCubeCellField_shift s) x
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
    inv_mul_cancel_left₀ hcard_pos.ne']

/-- **`BACV1c` (`boxAveragedCubeField_var_eq_sum_cubeCubeCov`).** Exact variance identity:
    `ymExpect4D ((boxAveragedCubeField s Q - fieldMean) ^ 2)` equals
    `(Q.card : ℝ)⁻¹ ^ 2 * ∑ x ∈ Q, ∑ w ∈ Q, cubeCubeCov G s β x w`. -/
theorem boxAveragedCubeField_var_eq_sum_cubeCubeCov {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {Q : Finset (Site4D N)} (hQ : Q.Nonempty) :
    ymExpect4D G s β N
        (fun U ↦ (boxAveragedCubeField s Q U -
          fieldMean s β N (plaqCubeCellField s)) ^ 2) =
      (Q.card : ℝ)⁻¹ ^ 2 * ∑ x ∈ Q, ∑ w ∈ Q, cubeCubeCov G s β x w := by
  set μ0 : ℝ := fieldMean s β N (plaqCubeCellField s)
  have hcard_ne : (Q.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hQ.card_pos).ne'
  have hdiff_pt : ∀ U : Link4D N → G,
      (boxAveragedCubeField s Q U - μ0) ^ 2 =
        (Q.card : ℝ)⁻¹ ^ 2 *
          ∑ x ∈ Q, ∑ w ∈ Q,
            ((plaqCubeCellField s x U - μ0) * (plaqCubeCellField s w U - μ0)) := by
    intro U
    have h1 : boxAveragedCubeField s Q U - μ0 =
        (Q.card : ℝ)⁻¹ * ∑ x ∈ Q, (plaqCubeCellField s x U - μ0) := by
      unfold boxAveragedCubeField
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_sub,
        inv_mul_cancel_left₀ hcard_ne]
    rw [h1, mul_pow, sq (∑ x ∈ Q, _), Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ Finset.mul_sum Q _ _
  have hpair_cov : ∀ x w : Site4D N,
      ymExpect4D G s β N
        (fun U ↦ (plaqCubeCellField s x U - μ0) * (plaqCubeCellField s w U - μ0)) =
        cubeCubeCov G s β x w := by
    intro x w
    have hx_m : ymExpect4D G s β N (plaqCubeCellField s x) = μ0 :=
      mean_site β (plaqCubeCellField_shift s) x
    have hw_m : ymExpect4D G s β N (plaqCubeCellField s w) = μ0 :=
      mean_site β (plaqCubeCellField_shift s) w
    have hcx : Continuous (plaqCubeCellField s x) := continuous_plaqCubeCellField hs x
    have hcw : Continuous (plaqCubeCellField s w) := continuous_plaqCubeCellField hs w
    have hexp : (fun U : Link4D N → G ↦
          (plaqCubeCellField s x U - μ0) * (plaqCubeCellField s w U - μ0)) =
        fun U ↦ (plaqCubeCellField s x U * plaqCubeCellField s w U -
            μ0 * plaqCubeCellField s x U) -
          (μ0 * plaqCubeCellField s w U - μ0 ^ 2) := by
      funext U; ring
    have hg₁ : Continuous (fun U ↦ plaqCubeCellField s x U * plaqCubeCellField s w U -
        μ0 * plaqCubeCellField s x U) :=
      Continuous.sub (Continuous.mul hcx hcw) (continuous_const.mul hcx)
    have hg₂ : Continuous (fun U ↦ μ0 * plaqCubeCellField s w U - μ0 ^ 2) :=
      Continuous.sub (continuous_const.mul hcw) continuous_const
    rw [hexp,
      ymExpect4D_sub G hs β N hg₁ hg₂,
      ymExpect4D_sub G hs β N
        (show Continuous (fun U ↦ plaqCubeCellField s x U * plaqCubeCellField s w U) from
          Continuous.mul hcx hcw)
        (show Continuous (fun U ↦ μ0 * plaqCubeCellField s x U) from
          continuous_const.mul hcx),
      ymExpect4D_sub G hs β N
        (show Continuous (fun U ↦ μ0 * plaqCubeCellField s w U) from
          continuous_const.mul hcw)
        continuous_const,
      ymExpect4D_const_mul, ymExpect4D_const_mul, ymExpect4D_const G hs β N,
      hx_m, hw_m]
    unfold cubeCubeCov
    rw [hx_m, hw_m]
    ring
  rw [show (fun U : Link4D N → G ↦ (boxAveragedCubeField s Q U - μ0) ^ 2) =
      fun U ↦ (Q.card : ℝ)⁻¹ ^ 2 *
        ∑ x ∈ Q, ∑ w ∈ Q,
          ((plaqCubeCellField s x U - μ0) * (plaqCubeCellField s w U - μ0)) from
      funext hdiff_pt,
    ymExpect4D_const_mul,
    ymExpect4D_finset_sum G hs β Q
      (fun x U ↦ ∑ w ∈ Q, ((plaqCubeCellField s x U - μ0) * (plaqCubeCellField s w U - μ0)))
      (fun x _ ↦ continuous_finsetSum Q fun w _ ↦
        (Continuous.sub (continuous_plaqCubeCellField hs x) continuous_const).mul
          (Continuous.sub (continuous_plaqCubeCellField hs w) continuous_const))]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [ymExpect4D_finset_sum G hs β Q
    (fun w U ↦ (plaqCubeCellField s x U - μ0) * (plaqCubeCellField s w U - μ0))
    (fun w _ ↦
      (Continuous.sub (continuous_plaqCubeCellField hs x) continuous_const).mul
        (Continuous.sub (continuous_plaqCubeCellField hs w) continuous_const))]
  exact Finset.sum_congr rfl fun w _ ↦ hpair_cov x w

/-! ## Section 2 (`BACV2`): Polynomial `1 - tailRate N₀` Bounds & Total 4D Susceptibility -/

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
private lemma one_sub_mul_geom_sum (q : ℝ) (n : ℕ) :
    (1 - q) * (∑ j ∈ Finset.range n, q ^ j) = 1 - q ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- **`BACV2a` (`one_sub_tailRate_ge`).** Pure polynomial telescoping lower bound: for every
    `0 < N₀`, `3 / (80 * (N₀ : ℝ)) ≤ 1 - tailRate N₀`. -/
theorem one_sub_tailRate_ge {N₀ : ℕ} (hN₀ : 0 < N₀) :
    3 / (80 * (N₀ : ℝ)) ≤ 1 - tailRate N₀ := by
  have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := Nat.cast_pos.mpr hN₀
  have hq0 : 0 ≤ tailRate N₀ := (tailRate_pos N₀).le
  have hq1 : tailRate N₀ ≤ 1 := (tailRate_lt_one hN₀).le
  have hpow4N : tailRate N₀ ^ (4 * N₀) = 17 / 20 := by
    have hp := (tailRate_pow hN₀ N₀).symm
    rw [div_self hN₀_pos.ne', Real.rpow_one] at hp
    exact hp
  have hsum_le : ∑ j ∈ Finset.range (4 * N₀), tailRate N₀ ^ j ≤ 4 * (N₀ : ℝ) := by
    calc ∑ j ∈ Finset.range (4 * N₀), tailRate N₀ ^ j
        ≤ ∑ _j ∈ Finset.range (4 * N₀), (1 : ℝ) :=
          Finset.sum_le_sum fun j _ ↦ pow_le_one₀ hq0 hq1
      _ = ((4 * N₀ : ℕ) : ℝ) := by simp
      _ = 4 * (N₀ : ℝ) := by push_cast; ring
  have htel := one_sub_mul_geom_sum (tailRate N₀) (4 * N₀)
  rw [hpow4N] at htel
  have h1q_nn : 0 ≤ 1 - tailRate N₀ := by linarith
  have hprod_le : (3 / 20 : ℝ) ≤ (1 - tailRate N₀) * (4 * (N₀ : ℝ)) := by
    have hm := mul_le_mul_of_nonneg_left hsum_le h1q_nn
    linarith
  rw [div_le_iff₀ (by positivity)]
  linarith

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- **`BACV2b` (`tailRate_pow_twelve_ge`).** Uniform lower bound `3 / 5 ≤ tailRate N₀ ^ 12` for
    every `0 < N₀`. -/
theorem tailRate_pow_twelve_ge {N₀ : ℕ} (hN₀ : 0 < N₀) :
    (3 / 5 : ℝ) ≤ tailRate N₀ ^ 12 := by
  have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := Nat.cast_pos.mpr hN₀
  have hq0 : 0 ≤ tailRate N₀ := (tailRate_pos N₀).le
  have hq1 : tailRate N₀ ≤ 1 := (tailRate_lt_one hN₀).le
  have hpow4N : tailRate N₀ ^ (4 * N₀) = 17 / 20 := by
    have hp := (tailRate_pow hN₀ N₀).symm
    rw [div_self hN₀_pos.ne', Real.rpow_one] at hp
    exact hp
  have h12_le : 12 ≤ 4 * N₀ * 3 := by omega
  have hp_ge : tailRate N₀ ^ (4 * N₀ * 3) ≤ tailRate N₀ ^ 12 :=
    pow_le_pow_of_le_one hq0 hq1 h12_le
  rw [pow_mul, hpow4N] at hp_ge
  linarith [show (3 / 5 : ℝ) ≤ (17 / 20 : ℝ) ^ 3 by norm_num]

/-- **`BACV2c` (`abs_cubeCubeCov_charPlaq_le_two`).** Universal pointwise bound
    `|cubeCubeCov G (charPlaq G R) β x w| ≤ 2` across all `d : ℕ` (`0` included) and `β : ℝ`. -/
theorem abs_cubeCubeCov_charPlaq_le_two {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (x w : Site4D N) :
    |cubeCubeCov G (charPlaq G R) β x w| ≤ 2 := by
  have hs : Continuous (charPlaq G R) := continuous_charPlaq G R
  have hbd : ∀ (z : Site4D N) (U : Link4D N → G),
      |plaqCubeCellField (charPlaq G R) z U| ≤ 1 := by
    intro z U
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · unfold plaqCubeCellField
      have h1 : charPlaq G R 1 = 0 := by
        simpa using charPlaq_one_dim R
      rw [h1, mul_zero, div_zero, abs_zero]
      norm_num
    · refine abs_plaqCubeCellField_le (charPlaq G R) (fun u ↦ ?_) ?_ z U
      · rw [charPlaq_one_dim R]; exact abs_charPlaq_le_dim G R u
      · rw [charPlaq_one_dim R]; exact Nat.cast_pos.mpr hd_pos
  have hcx : Continuous (plaqCubeCellField (charPlaq G R) x) := continuous_plaqCubeCellField hs x
  have hcw : Continuous (plaqCubeCellField (charPlaq G R) w) := continuous_plaqCubeCellField hs w
  have he1 : |ymExpect4D G (charPlaq G R) β N
      (fun U ↦ plaqCubeCellField (charPlaq G R) x U *
        plaqCubeCellField (charPlaq G R) w U)| ≤ 1 := by
    refine abs_ymExpect4D_le G hs β N
      (show Continuous (fun U ↦ plaqCubeCellField (charPlaq G R) x U *
          plaqCubeCellField (charPlaq G R) w U) from Continuous.mul hcx hcw) fun U ↦ ?_
    rw [abs_mul]
    simpa using mul_le_mul (hbd x U) (hbd w U) (abs_nonneg _) (by norm_num)
  have hex : |ymExpect4D G (charPlaq G R) β N (plaqCubeCellField (charPlaq G R) x)| ≤ 1 :=
    abs_ymExpect4D_le G hs β N hcx (hbd x)
  have hew : |ymExpect4D G (charPlaq G R) β N (plaqCubeCellField (charPlaq G R) w)| ≤ 1 :=
    abs_ymExpect4D_le G hs β N hcw (hbd w)
  have he2 : |ymExpect4D G (charPlaq G R) β N (plaqCubeCellField (charPlaq G R) x) *
      ymExpect4D G (charPlaq G R) β N (plaqCubeCellField (charPlaq G R) w)| ≤ 1 := by
    rw [abs_mul]
    simpa using mul_le_mul hex hew (abs_nonneg _) (by norm_num)
  unfold cubeCubeCov
  exact (abs_sub _ _).trans (by linarith)

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
private lemma card_circ_le_three_le (L : ℕ) [NeZero L] (a : ZMod L) :
    (Finset.univ.filter fun t : ZMod L ↦ circ (t - a) ≤ 3).card ≤ 8 := by
  let coverMap : Bool × Fin 4 → ZMod L :=
    fun p ↦ if p.1 then a + ((p.2.1 : ℕ) : ZMod L) else a - ((p.2.1 : ℕ) : ZMod L)
  have hsub : (Finset.univ.filter fun t : ZMod L ↦ circ (t - a) ≤ 3) ⊆
      Finset.univ.image coverMap := by
    intro t ht
    have hle : circ (t - a) ≤ 3 := (Finset.mem_filter.mp ht).2
    let idx : Fin 4 := ⟨circ (t - a), by omega⟩
    rcases circ_cases a t with hup | hdown
    · refine Finset.mem_image.mpr ⟨(true, idx), Finset.mem_univ _, ?_⟩
      dsimp [coverMap, idx]
      exact hup.symm
    · refine Finset.mem_image.mpr ⟨(false, idx), Finset.mem_univ _, ?_⟩
      dsimp [coverMap, idx]
      exact sub_eq_of_eq_add hdown
  calc (Finset.univ.filter fun t : ZMod L ↦ circ (t - a) ≤ 3).card
      ≤ (Finset.univ.image coverMap).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Bool × Fin 4)).card := Finset.card_image_le
    _ = 8 := by decide

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- **`BACV2d` (`card_torusInfDist_le_three_le`).** On every `cube4 L` (`[NeZero L]`), at most
    `4096` (`= 8 ^ 4`) sites `w` satisfy `torusInfDist L x w ≤ 3`. -/
theorem card_torusInfDist_le_three_le (L : ℕ) [NeZero L] (x : Site4D (cube4 L)) :
    (Finset.univ.filter fun w : Site4D (cube4 L) ↦ torusInfDist L x w ≤ 3).card ≤ 4096 := by
  let Scoord : ∀ μ : Fin 4, Finset (ZMod (cube4 L μ)) :=
    fun μ ↦ Finset.univ.filter fun t : ZMod (cube4 L μ) ↦ circ (t - x μ) ≤ 3
  have hsub : (Finset.univ.filter fun w : Site4D (cube4 L) ↦ torusInfDist L x w ≤ 3) ⊆
      Fintype.piFinset Scoord := by
    intro w hw
    have hle : torusInfDist L x w ≤ 3 := (Finset.mem_filter.mp hw).2
    rw [Fintype.mem_piFinset]
    intro μ
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hc : circ (w μ - x μ) = torusCoordDist L (x μ) (w μ) :=
      circ_eq_torusCoordDist L (x μ) (w μ)
    rw [hc]
    exact (Finset.le_sup (f := fun ν : Fin 4 ↦ torusCoordDist L (x ν) (w ν))
      (Finset.mem_univ μ)).trans hle
  calc (Finset.univ.filter fun w : Site4D (cube4 L) ↦ torusInfDist L x w ≤ 3).card
      ≤ (Fintype.piFinset Scoord).card := Finset.card_le_card hsub
    _ = ∏ μ : Fin 4, (Scoord μ).card := Fintype.card_piFinset Scoord
    _ ≤ ∏ _μ : Fin 4, 8 :=
        Finset.prod_le_prod₀ (fun _ _ ↦ Nat.zero_le _) fun μ _ ↦ card_circ_le_three_le L (x μ)
    _ = 4096 := by norm_num

/-- **`BACV2e` (`cold_total_cubeCubeCov_susceptibility_le`).** Complete 4D susceptibility bound
    on `cube4 (2 * M)` (`1 ≤ k`, `M = 2 ^ k * N₀`, `4 ≤ M`) under one cold box at `N₀`, with
    explicit polynomial `N₀ ^ 4` growth! -/
theorem cold_total_cubeCubeCov_susceptibility_le {d : ℕ} (R : ContUnitaryRep G d)
    {β : ℝ} (hβ : 0 < β) {N₀ : ℕ} (hN₀ : 0 < N₀)
    (hcold : swapDefect4D G (charPlaq G R) β N₀ ≤ 1 / 80)
    (k : ℕ) (hk : 1 ≤ k) (M : ℕ) [NeZero M] (hM : M = 2 ^ k * N₀) (hM4 : 4 ≤ M)
    (x : Site4D (cube4 (2 * M))) :
    ∑ w : Site4D (cube4 (2 * M)),
        |cubeCubeCov G (N := cube4 (2 * M)) (charPlaq G R) β x w| ≤
      8192 + ((3 * (d : ℝ) + 2) / d) ^ 2 *
        (64000000 * (N₀ : ℝ) ^ 4 +
          4 * ((2 * M : ℕ) : ℝ) ^ 4 * (17 / 20 : ℝ) ^ (2 ^ (k - 1))) := by
  have hsplit : ∑ w : Site4D (cube4 (2 * M)),
        |cubeCubeCov G (N := cube4 (2 * M)) (charPlaq G R) β x w| =
      (∑ w : Site4D (cube4 (2 * M)),
        if torusInfDist (2 * M) x w ≤ 3 then
          |cubeCubeCov G (N := cube4 (2 * M)) (charPlaq G R) β x w| else 0) +
      (∑ w : Site4D (cube4 (2 * M)),
        if 3 < torusInfDist (2 * M) x w then
          |cubeCubeCov G (N := cube4 (2 * M)) (charPlaq G R) β x w| else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases h3 : torusInfDist (2 * M) x w ≤ 3
    · have hnot : ¬ (3 < torusInfDist (2 * M) x w) := by omega
      simp [h3, hnot]
    · have hgt : 3 < torusInfDist (2 * M) x w := by omega
      simp [h3, hgt]
  have hnear : (∑ w : Site4D (cube4 (2 * M)),
      if torusInfDist (2 * M) x w ≤ 3 then
        |cubeCubeCov G (N := cube4 (2 * M)) (charPlaq G R) β x w| else 0) ≤ 8192 := by
    rw [← Finset.sum_filter]
    calc ∑ w ∈ Finset.univ.filter (fun w ↦ torusInfDist (2 * M) x w ≤ 3),
            |cubeCubeCov G (N := cube4 (2 * M)) (charPlaq G R) β x w|
        ≤ ∑ _w ∈ Finset.univ.filter (fun w ↦ torusInfDist (2 * M) x w ≤ 3), (2 : ℝ) :=
          Finset.sum_le_sum fun w _ ↦ abs_cubeCubeCov_charPlaq_le_two G R β x w
      _ = ((Finset.univ.filter (fun w ↦ torusInfDist (2 * M) x w ≤ 3)).card : ℝ) * 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 4096 * 2 := by
          have hc : ((Finset.univ.filter (fun w ↦ torusInfDist (2 * M) x w ≤ 3)).card : ℝ) ≤
              4096 := by exact_mod_cast card_torusInfDist_le_three_le (2 * M) x
          linarith
      _ = 8192 := by norm_num
  have hfar := cold_cube_far_susceptibility_le G R hβ hN₀ hcold k hk M hM hM4 x 3 le_rfl
  have hN_pos : (0 : ℝ) < (N₀ : ℝ) := Nat.cast_pos.mpr hN₀
  have hq0 : 0 < tailRate N₀ := tailRate_pos N₀
  have hq1 : tailRate N₀ ≤ 1 := (tailRate_lt_one hN₀).le
  have hq4_le1 : tailRate N₀ ^ 4 ≤ 1 := pow_le_one₀ hq0.le hq1
  have hq12_ge : (3 / 5 : ℝ) ≤ tailRate N₀ ^ 12 := tailRate_pow_twelve_ge hN₀
  have h1q_ge : 3 / (80 * (N₀ : ℝ)) ≤ 1 - tailRate N₀ := one_sub_tailRate_ge hN₀
  have h1q4_ge : (81 / 40960000 : ℝ) / (N₀ : ℝ) ^ 4 ≤ (1 - tailRate N₀) ^ 4 := by
    have hp := pow_le_pow_left₀ (by positivity) h1q_ge 4
    refine (le_of_eq ?_).trans hp
    rw [div_pow, mul_pow]
    ring
  have hden_ge : (1 / 1000000 : ℝ) / (N₀ : ℝ) ^ 4 ≤
      tailRate N₀ ^ 12 * (1 - tailRate N₀) ^ 4 := by
    have hm := mul_le_mul hq12_ge h1q4_ge (by positivity) (by positivity)
    have hconst : (1 / 1000000 : ℝ) / (N₀ : ℝ) ^ 4 ≤
        (3 / 5 : ℝ) * ((81 / 40960000 : ℝ) / (N₀ : ℝ) ^ 4) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    exact hconst.trans hm
  have hden_pos : 0 < (1 / 1000000 : ℝ) / (N₀ : ℝ) ^ 4 := by positivity
  have hrat_le : 64 * tailRate N₀ ^ (3 + 1) / (tailRate N₀ ^ 12 * (1 - tailRate N₀) ^ 4) ≤
      64000000 * (N₀ : ℝ) ^ 4 := by
    calc 64 * tailRate N₀ ^ 4 / (tailRate N₀ ^ 12 * (1 - tailRate N₀) ^ 4)
        ≤ 64 * 1 / (tailRate N₀ ^ 12 * (1 - tailRate N₀) ^ 4) := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          linarith
      _ ≤ 64 / ((1 / 1000000 : ℝ) / (N₀ : ℝ) ^ 4) := by
          rw [mul_one]
          exact div_le_div_of_nonneg_left (by norm_num) hden_pos hden_ge
      _ = 64000000 * (N₀ : ℝ) ^ 4 := by field_simp; ring
  have hfar2 : ∑ w : Site4D (cube4 (2 * M)),
      (if 3 < torusInfDist (2 * M) x w then
        |cubeCubeCov G (N := cube4 (2 * M)) (charPlaq G R) β x w| else 0) ≤
      ((3 * (d : ℝ) + 2) / d) ^ 2 *
        (64000000 * (N₀ : ℝ) ^ 4 +
          4 * ((2 * M : ℕ) : ℝ) ^ 4 * (17 / 20 : ℝ) ^ (2 ^ (k - 1))) :=
    hfar.trans (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _))
  rw [hsplit]
  linarith

/-! ## Section 3 (`BACV3`): `O(1 / Q.card)` Box-Average Variance & Macroscopic `K m` Cancellation -/

/-- **`BACV3a` (`cold_boxAveragedCubeField_var_le_inv_card`).** Under one cold box at `N₀`, every
    nonempty `Q : Finset (Site4D (cube4 (2 * M)))` obeys `O(1 / Q.card)` variance decay! -/
theorem cold_boxAveragedCubeField_var_le_inv_card {d : ℕ} (R : ContUnitaryRep G d)
    {β : ℝ} (hβ : 0 < β) {N₀ : ℕ} (hN₀ : 0 < N₀)
    (hcold : swapDefect4D G (charPlaq G R) β N₀ ≤ 1 / 80)
    (k : ℕ) (hk : 1 ≤ k) (M : ℕ) [NeZero M] (hM : M = 2 ^ k * N₀) (hM4 : 4 ≤ M)
    {Q : Finset (Site4D (cube4 (2 * M)))} (hQ : Q.Nonempty) :
    ymExpect4D G (charPlaq G R) β (cube4 (2 * M))
        (fun U ↦ (boxAveragedCubeField (charPlaq G R) Q U -
          fieldMean (charPlaq G R) β (cube4 (2 * M)) (plaqCubeCellField (charPlaq G R))) ^ 2) ≤
      (8192 + ((3 * (d : ℝ) + 2) / d) ^ 2 *
        (64000000 * (N₀ : ℝ) ^ 4 +
          4 * ((2 * M : ℕ) : ℝ) ^ 4 * (17 / 20 : ℝ) ^ (2 ^ (k - 1)))) / (Q.card : ℝ) := by
  have hs : Continuous (charPlaq G R) := continuous_charPlaq G R
  have hcard_pos : (0 : ℝ) < (Q.card : ℝ) := Nat.cast_pos.mpr hQ.card_pos
  rw [boxAveragedCubeField_var_eq_sum_cubeCubeCov G hs β hQ]
  set B_sus : ℝ := 8192 + ((3 * (d : ℝ) + 2) / d) ^ 2 *
    (64000000 * (N₀ : ℝ) ^ 4 + 4 * ((2 * M : ℕ) : ℝ) ^ 4 * (17 / 20 : ℝ) ^ (2 ^ (k - 1)))
  have hdbl : ∑ x ∈ Q, ∑ w ∈ Q, cubeCubeCov G (N := cube4 (2 * M)) (charPlaq G R) β x w ≤
      (Q.card : ℝ) * B_sus := by
    calc ∑ x ∈ Q, ∑ w ∈ Q, cubeCubeCov G (N := cube4 (2 * M)) (charPlaq G R) β x w
        ≤ ∑ x ∈ Q, ∑ w ∈ Q, |cubeCubeCov G (N := cube4 (2 * M)) (charPlaq G R) β x w| :=
          Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun w _ ↦ le_abs_self _
      _ ≤ ∑ x ∈ Q, ∑ w : Site4D (cube4 (2 * M)),
            |cubeCubeCov G (N := cube4 (2 * M)) (charPlaq G R) β x w| :=
          Finset.sum_le_sum fun x _ ↦ Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _
      _ ≤ ∑ _x ∈ Q, B_sus :=
          Finset.sum_le_sum fun x _ ↦
            cold_total_cubeCubeCov_susceptibility_le G R hβ hN₀ hcold k hk M hM hM4 x
      _ = (Q.card : ℝ) * B_sus := by rw [Finset.sum_const, nsmul_eq_mul]
  calc (Q.card : ℝ)⁻¹ ^ 2 *
        ∑ x ∈ Q, ∑ w ∈ Q, cubeCubeCov G (N := cube4 (2 * M)) (charPlaq G R) β x w
      ≤ (Q.card : ℝ)⁻¹ ^ 2 * ((Q.card : ℝ) * B_sus) :=
        mul_le_mul_of_nonneg_left hdbl (sq_nonneg _)
    _ = B_sus / (Q.card : ℝ) := by field_simp

/-- Centered 4D sub-cube `{z + u - r | u ∈ [0, 2r]^4}` on `cube4 L`. -/
def macroCubeSites4D (L r : ℕ) (z : Site4D (cube4 L)) : Finset (Site4D (cube4 L)) :=
  Finset.univ.image fun u : Fin 4 → Fin (2 * r + 1) ↦
    fun μ ↦ z μ + ((u μ).1 : ZMod (cube4 L μ)) - (r : ZMod (cube4 L μ))

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- **`BACV3b` (`macroCubeSites4D_card`).** Whenever `2 * r + 1 ≤ L`, `macroCubeSites4D L r z` has
    exact cardinality `(2 * r + 1) ^ 4` and is nonempty. -/
theorem macroCubeSites4D_card {L r : ℕ} [NeZero L] (hrL : 2 * r + 1 ≤ L)
    (z : Site4D (cube4 L)) :
    (macroCubeSites4D L r z).card = (2 * r + 1) ^ 4 ∧
      (macroCubeSites4D L r z).Nonempty := by
  have hcard : (macroCubeSites4D L r z).card = (2 * r + 1) ^ 4 := by
    unfold macroCubeSites4D
    rw [Finset.card_image_of_injective]
    · simp [Finset.card_univ]
    · intro u₁ u₂ heq
      funext μ
      have hμ := congrFun heq μ
      have hcast' : ((u₁ μ).1 : ZMod (cube4 L μ)) = ((u₂ μ).1 : ZMod (cube4 L μ)) := by
        calc ((u₁ μ).1 : ZMod (cube4 L μ))
            = (z μ + ((u₁ μ).1 : ZMod (cube4 L μ)) - (r : ZMod (cube4 L μ))) -
                z μ + (r : ZMod (cube4 L μ)) := by ring
          _ = (z μ + ((u₂ μ).1 : ZMod (cube4 L μ)) - (r : ZMod (cube4 L μ))) -
                z μ + (r : ZMod (cube4 L μ)) :=
              congrArg (fun t ↦ t - z μ + (r : ZMod (cube4 L μ))) hμ
          _ = ((u₂ μ).1 : ZMod (cube4 L μ)) := by ring
      have hcast : ((u₁ μ).1 : ZMod L) = ((u₂ μ).1 : ZMod L) := hcast'
      have hv := congrArg ZMod.val hcast
      rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le (u₁ μ).2 hrL),
        ZMod.val_natCast_of_lt (lt_of_lt_of_le (u₂ μ).2 hrL)] at hv
      exact Fin.ext hv
  refine ⟨hcard, Finset.card_pos.mp ?_⟩
  rw [hcard]
  positivity

/-- **`BACV3c` (`cold_macroTop_boxAveraged_var_tendsto_zero`).**
    Under `J2`'s cold-box premise `hcold₁ : ∀ m, swapDefect4D G F.wilsonPlaq (β_sc m)
    (dyadicConfBase M₁ m) ≤ 1 / 80` (`0 < β_sc m`), for **every** `Tendsto K atTop atTop` (with
    zero growth-rate restriction on `K` relative to `m`!), the variance of the macroscopic
    `twoLoopTorusSide M₁ K m / 16`-cube average on `cube4 (twoLoopTorusSide M₁ K m)` cancels
    `N_m ^ 4` identically and converges to `0` as `m → ∞`! -/
theorem cold_macroTop_boxAveraged_var_tendsto_zero
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (M₁ : ℕ) [NeZero M₁] {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop)
    {β_sc : ℕ → ℝ} (hβ_pos : ∀ m : ℕ, 0 < β_sc m)
    (hcold₁ : ∀ m : ℕ,
      swapDefect4D G F.wilsonPlaq (β_sc m) (dyadicConfBase M₁ m) ≤ 1 / 80) :
    Tendsto (fun m : ℕ ↦
      ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (fun U ↦ (boxAveragedCubeField F.wilsonPlaq
            (macroCubeSites4D (twoLoopTorusSide M₁ K m) (twoLoopTorusSide M₁ K m / 16) 0) U -
          fieldMean F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (plaqCubeCellField F.wilsonPlaq)) ^ 2)) atTop (𝓝 0) := by
  set C₂ : ℝ := ((3 * (d : ℝ) + 2) / d) ^ 2
  let envSeq : ℕ → ℝ := fun Kval ↦
    (512 + C₂ * 4000000) * (1 / 16 : ℝ) ^ (Kval - 3) +
      16384 * C₂ * (17 / 20 : ℝ) ^ (2 ^ (Kval - 1))
  have henv_zero : Tendsto envSeq atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 / 16 : ℝ) ^ (n - 3)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_sub_atTop_nat 3)
    have hpow2 : Tendsto (fun n : ℕ ↦ 2 ^ (n - 1)) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (tendsto_sub_atTop_nat 1)
    have h2 : Tendsto (fun n : ℕ ↦ (17 / 20 : ℝ) ^ (2 ^ (n - 1))) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp hpow2
    simpa [envSeq, mul_zero, add_zero] using
      (h1.const_mul (512 + C₂ * 4000000)).add (h2.const_mul (16384 * C₂))
  refine squeeze_zero'
    (Eventually.of_forall fun m ↦ ymExpect4D_nonneg G (continuous_charPlaq G F.rep) (β_sc m) _
      fun _ ↦ sq_nonneg _)
    ?_ (henv_zero.comp hK_top)
  filter_upwards [hK_top.eventually (eventually_ge_atTop 4)] with m hK4
  set N_m : ℕ := dyadicConfBase M₁ m
  have hNm_pos : 0 < N_m := dyadicConfBase_pos (NeZero.pos M₁) m
  set M_half : ℕ := 2 ^ K m * N_m
  have hMh_pos : 0 < M_half := Nat.mul_pos (pow_pos two_pos _) hNm_pos
  have : NeZero M_half := ⟨hMh_pos.ne'⟩
  have hMh4 : 4 ≤ M_half := by
    dsimp [M_half]
    have h16 : 16 ≤ 2 ^ K m := by
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ K m := Nat.pow_le_pow_right two_pos hK4
    nlinarith
  have htor_eq : twoLoopTorusSide M₁ K m = 2 * M_half := rfl
  set r_top : ℕ := twoLoopTorusSide M₁ K m / 16
  have hr_eq : r_top = 2 ^ (K m - 3) * N_m := by
    dsimp [r_top]
    unfold twoLoopTorusSide
    have hk_sp : K m = (K m - 3) + 3 := by omega
    have h16 : 2 * (2 ^ K m * N_m) = 16 * (2 ^ (K m - 3) * N_m) := by
      conv_lhs => rw [hk_sp, pow_add]
      ring
    rw [h16]
    exact Nat.mul_div_right _ (by decide : 0 < 16)
  have hr_pos : 1 ≤ r_top := by
    rw [hr_eq]
    exact Nat.one_le_iff_ne_zero.mpr
      (Nat.mul_ne_zero (pow_ne_zero _ two_ne_zero) hNm_pos.ne')
  have hr_fit : 2 * r_top + 1 ≤ 2 * M_half := by
    rw [hr_eq]
    have hk_sp : K m = (K m - 3) + 3 := by omega
    have h8 : M_half = 8 * (2 ^ (K m - 3) * N_m) := by
      dsimp [M_half]
      conv_lhs => rw [hk_sp, pow_add]
      ring
    omega
  obtain ⟨hQ_card, hQ_ne⟩ := macroCubeSites4D_card (L := 2 * M_half) hr_fit 0
  have hvar := cold_boxAveragedCubeField_var_le_inv_card G F.rep (hβ_pos m) hNm_pos (hcold₁ m)
    (K m) (by omega) M_half rfl hMh4 (Q := macroCubeSites4D (2 * M_half) r_top 0) hQ_ne
  change ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 (2 * M_half))
    (fun U ↦ (boxAveragedCubeField F.wilsonPlaq (macroCubeSites4D (2 * M_half) r_top 0) U -
      fieldMean F.wilsonPlaq (β_sc m) (cube4 (2 * M_half))
        (plaqCubeCellField F.wilsonPlaq)) ^ 2) ≤ _ at hvar
  refine hvar.trans ?_
  rw [hQ_card]
  push_cast
  have h16r4 : 16 * (r_top : ℝ) ^ 4 ≤ (2 * (r_top : ℝ) + 1) ^ 4 := by
    have h2 : 16 * (r_top : ℝ) ^ 4 = (2 * (r_top : ℝ)) ^ 4 := by ring
    rw [h2]
    exact pow_le_pow_left₀ (by positivity) (by linarith) 4
  have hr4_eq : (r_top : ℝ) ^ 4 = (16 : ℝ) ^ (K m - 3) * (N_m : ℝ) ^ 4 := by
    rw [hr_eq]; push_cast
    rw [mul_pow, ← pow_mul, mul_comm (K m - 3) 4, pow_mul]
    norm_num
  have h2M4_eq : (2 * (M_half : ℝ)) ^ 4 = 65536 * (16 : ℝ) ^ (K m - 3) * (N_m : ℝ) ^ 4 := by
    have hk_sp : K m = (K m - 3) + 3 := by omega
    have h16_eq : 2 * M_half = 16 * (2 ^ (K m - 3) * N_m) := by
      dsimp [M_half]
      conv_lhs => rw [hk_sp, pow_add]
      ring
    have h16_r : 2 * (M_half : ℝ) = 16 * (r_top : ℝ) := by
      rw [hr_eq]
      exact_mod_cast h16_eq
    rw [h16_r, mul_pow, hr4_eq]
    ring
  have hr_pos_r : (0 : ℝ) < (r_top : ℝ) := Nat.cast_pos.mpr hr_pos
  have hstep1 : (8192 + ((3 * (d : ℝ) + 2) / d) ^ 2 * (64000000 * (N_m : ℝ) ^ 4 +
        4 * (2 * (M_half : ℝ)) ^ 4 * (17 / 20 : ℝ) ^ (2 ^ (K m - 1)))) /
      ((2 * (r_top : ℝ) + 1) ^ 4) ≤
      (8192 + ((3 * (d : ℝ) + 2) / d) ^ 2 * (64000000 * (N_m : ℝ) ^ 4 +
        4 * (2 * (M_half : ℝ)) ^ 4 * (17 / 20 : ℝ) ^ (2 ^ (K m - 1)))) /
      (16 * (r_top : ℝ) ^ 4) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) h16r4
  refine hstep1.trans ?_
  have hN_ge1 : (1 : ℝ) ≤ (N_m : ℝ) ^ 4 :=
    one_le_pow₀ (by exact_mod_cast hNm_pos)
  have h8192_le : (8192 : ℝ) ≤ 8192 * (N_m : ℝ) ^ 4 := by linarith
  have hstep2 : (8192 + ((3 * (d : ℝ) + 2) / d) ^ 2 * (64000000 * (N_m : ℝ) ^ 4 +
        4 * (2 * (M_half : ℝ)) ^ 4 * (17 / 20 : ℝ) ^ (2 ^ (K m - 1)))) /
      (16 * (r_top : ℝ) ^ 4) ≤
      (8192 * (N_m : ℝ) ^ 4 + ((3 * (d : ℝ) + 2) / d) ^ 2 * (64000000 * (N_m : ℝ) ^ 4 +
        4 * (2 * (M_half : ℝ)) ^ 4 * (17 / 20 : ℝ) ^ (2 ^ (K m - 1)))) /
      (16 * (r_top : ℝ) ^ 4) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  refine hstep2.trans ?_
  rw [h2M4_eq, hr4_eq]
  have hNm4_ne : (N_m : ℝ) ^ 4 ≠ 0 := (pow_pos (Nat.cast_pos.mpr hNm_pos) 4).ne'
  have h16_ne : (16 : ℝ) ^ (K m - 3) ≠ 0 := pow_ne_zero _ (by norm_num)
  dsimp [envSeq, C₂]
  refine le_of_eq ?_
  have hinv_pow : ((16 : ℝ) ^ (K m - 3))⁻¹ = (1 / 16 : ℝ) ^ (K m - 3) := by
    rw [one_div, inv_pow]
  rw [← hinv_pow]
  field_simp
  ring

/-! ## Section 4 (`BACV4`): Unconditional `O(1 / Q.card)` Box-Average Variance -/

/-- **`BACV4` (`unconditional_boxAveraged_var_inv_card_4D`, Rule 15.6).**
    Unconditionally on Wilson's true 4D measure (zero open hypotheses!) for **every**
    `CompactNonAbelianGaugeCarrier G d`, **every** `0 < β ≤ 1 / (430 * d)`, **every** `1 ≤ k`, and
    **every** nonempty `Q : Finset (Site4D (cube4 (2 * (2 ^ k * 16))))`, the variance of
    `boxAveragedCubeField C.wilsonPlaq Q` decays as `O(1 / Q.card)`! -/
theorem unconditional_boxAveraged_var_inv_card_4D {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d) {β : ℝ}
    (hβ0 : 0 < β) (hβle : β ≤ 1 / (430 * (d : ℝ)))
    (k : ℕ) (hk : 1 ≤ k)
    {Q : Finset (Site4D (cube4 (2 * (2 ^ k * 16))))} (hQ : Q.Nonempty) :
    ymExpect4D G C.wilsonPlaq β (cube4 (2 * (2 ^ k * 16)))
        (fun U ↦ (boxAveragedCubeField C.wilsonPlaq Q U -
          fieldMean C.wilsonPlaq β (cube4 (2 * (2 ^ k * 16)))
            (plaqCubeCellField C.wilsonPlaq)) ^ 2) ≤
      (8192 + ((3 * (d : ℝ) + 2) / d) ^ 2 *
        (64000000 * (16 : ℝ) ^ 4 +
          4 * ((2 * (2 ^ k * 16) : ℕ) : ℝ) ^ 4 * (17 / 20 : ℝ) ^ (2 ^ (k - 1)))) /
        (Q.card : ℝ) := by
  have hcold1 : swapDefect4D G C.wilsonPlaq β 1 ≤ 1 / 80 :=
    Psychrotes.carrier_cold_side_one C hβle
  have hdec := Psychrotes.dyadic_decay (interfaceICrit_swapDefect4D_char G C.rep) hcold1 4
  change 68 * swapDefect4D G C.wilsonPlaq β (2 ^ 4 * 1) ≤ (17 / 20 : ℝ) ^ (2 ^ 4) at hdec
  have h16 : 2 ^ 4 * 1 = 16 := by norm_num
  rw [h16] at hdec
  have hnum : (17 / 20 : ℝ) ^ (2 ^ 4) ≤ 68 * (1 / 80 : ℝ) := by norm_num
  have hcold16 : swapDefect4D G (charPlaq G C.rep) β 16 ≤ 1 / 80 := by
    change swapDefect4D G C.wilsonPlaq β 16 ≤ 1 / 80
    linarith
  have hM_pos : 0 < 2 ^ k * 16 := Nat.mul_pos (pow_pos two_pos k) (by decide)
  have : NeZero (2 ^ k * 16) := ⟨hM_pos.ne'⟩
  have hM4 : 4 ≤ 2 ^ k * 16 := by
    have h2 : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right two_pos hk
    omega
  exact cold_boxAveragedCubeField_var_le_inv_card G C.rep hβ0 (by decide : 0 < 16) hcold16
    k hk (2 ^ k * 16) rfl hM4 hQ

end BoxAveragedCube

end

end Aperanton.BoxAveragedCubeVarianceAndColdTopHoffB4D
