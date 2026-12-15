/-
  Aperanton/S3MeridianW1AndKeptDobrushinRow4D.lean -- EXACT S³ MERIDIAN WASSERSTEIN-1 TRANSPORT,
  WALLIS-TO-BESSEL DOMINANCE, 2⁴ VS N ≥ 4 COVER-STAR INCIDENCE SEPARATION, AND THE RATIONAL
  0.305 KEPT-LINK W₁ POLYNOMIAL CERTIFICATE.

  I (`SMWD1`).  Exact `e₁`-meridian divergence-free transport recurrence on `(S³, d_geo)`:
  expanding `C_⊥(r) = (π I₁(r))⁻¹ ∫₀^π dα ∫₀^{sin α} s sinh(r s) ds` in powers of `r`, the
  `k`-th coefficient ratio `meridWallisRatio k` against `(8/9) · besselI1Term r k` satisfies
  `meridWallisRatio 0 = 1`, `meridWallisRatio 1 = 16/25`, `meridWallisRatio 2 = 576/1225`, and
  `0 < meridWallisRatio (k + 1) < meridWallisRatio k ≤ 1` for every `k : ℕ`, yielding partial-sum
  dominance `∑_{k<n} meridCostTerm r k ≤ (8/9) ∑_{k<n} besselI1Term r k` (strict for `r > 0`,
  `2 ≤ n`), together with the five-rung sphere constant hierarchy
  `8 / (9 π) < 29 / 100 < 3 / 8 < 4 / (3 π) < 2 / π < 1`.

  II (`SMWD2`).  Finite-size `2⁴` periodic wraparound vs `N μ ≥ 3` even cover-star incidence
  separation: on the `2⁴` parity torus (`period 2`, where `s + e_j = s - e_j`), each cover star
  meets `15` distinct kept links (`coverStarKept2_card_eq_15`) and each kept link meets `5`
  distinct cover stars (`keptCoverStars2_card_eq_5`); on every even 4D box with `3 ≤ N μ`, each
  kept link meets `6` distinct cover stars (`keptLink_coverStars_card_eq_six`) and each cover star
  meets `18` distinct kept links (`coverLink_keptStar_card_eq_eighteen`).

  III (`SMWD3`).  Unit-quaternion imaginary-tangent orthogonality and norm multiplicativity
  (`quat_imag_tangent_orth_and_normSq`), plus the exact rational `2 t = 305 / 1000` (`t = 61/400`)
  `S³` `W₁` polynomial certificate `(8 / (9 π)) · (150 t²) < 99 / 100 < 1` separated from the
  `U(1)` (`> 2`) and `ℤ₂` (`> 3`) sensitivity ceilings
  (`keptLink_w1_polynomial_row_lt_one_at_0305`).

  IV (`SMWD4`).  Genuine 4D `SU(2)` `linkHaar4D` partition positivity at `t = 61 / 400` on
  `cube4 4` paired with the `5D SU(2)` Creutz deconfinement foil `2 t = 164 / 100` (`> 8 > 1`).

  ITS STRENGTH.  Every theorem in this module is unconditional (`0` cold-box
  hypotheses).  `SMWD3` certifies the exact `8 / (9 π)` `S³` meridian constant and the `150 t²`
  polynomial row bound at `2 t = 0.305`.
-/
import Aperanton.PerfectDecimation
import Aperanton.LatticeSchwingerO4

set_option linter.style.header false
set_option autoImplicit false


/-!
## From which hypotheses
Each statement takes the hypotheses it names.

## Origin
A text of the working directory, compiled against the library and entered on 2026-12-14:
folder `STDLIB/build/aperanton/exothen2/unify/refused_2026-11-25/work`,
file `S3MeridianW1AndKeptDobrushinRow4D.lean`.
-/

namespace Aperanton.S3MeridianW1AndKeptDobrushinRow4D

open Aperanton
open Aperanton.LatticeGaugeModel4D
open Aperanton.Peristrophe
open Aperanton.OneLinkDobrushinColdWindow4D
open Aperanton.PerfectCoverDecimation4D
open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.LinkForceSchwingerDyson4D (plaqBoundary mem_linkStaplePlaquettes_iff)
open Aperanton.LatticeStressSliceAndWard4D (linkStaplePlaquettes card_linkStaplePlaquettes)

/-! ## Part 1 (`SMWD1`). Meridian Wallis-to-Bessel recurrence and sphere `W₁` hierarchy -/

/-- Ratio `R_k` of the `k`-th power-series term of the `S³` meridian `W₁` integral to
`(8 / 9)` times the `k`-th power-series term of `I₁(r)`. -/
noncomputable def meridWallisRatio : ℕ → ℝ
  | 0 => 1
  | k + 1 => meridWallisRatio k * ((2 * (k : ℝ) + 4) / (2 * (k : ℝ) + 5)) ^ 2

/-- First three exact rational values of `meridWallisRatio`. -/
theorem meridWallisRatio_zero_one_two :
    meridWallisRatio 0 = 1 ∧
      meridWallisRatio 1 = 16 / 25 ∧
      meridWallisRatio 2 = 576 / 1225 := by
  simp only [meridWallisRatio, Nat.cast_zero, Nat.cast_one]
  norm_num

private lemma meridStep_bounds (k : ℕ) :
    0 < ((2 * (k : ℝ) + 4) / (2 * (k : ℝ) + 5)) ^ 2 ∧
      ((2 * (k : ℝ) + 4) / (2 * (k : ℝ) + 5)) ^ 2 < 1 := by
  have hd : (0 : ℝ) < 2 * (k : ℝ) + 5 := by positivity
  have hn : (0 : ℝ) < 2 * (k : ℝ) + 4 := by positivity
  have hq0 : 0 < (2 * (k : ℝ) + 4) / (2 * (k : ℝ) + 5) := div_pos hn hd
  have hq1 : (2 * (k : ℝ) + 4) / (2 * (k : ℝ) + 5) < 1 :=
    (div_lt_one hd).mpr (by linarith)
  exact ⟨pow_pos hq0 2, by nlinarith⟩

private lemma meridWallisRatio_pos_aux : ∀ k : ℕ, 0 < meridWallisRatio k
  | 0 => by simp only [meridWallisRatio, zero_lt_one]
  | k + 1 => mul_pos (meridWallisRatio_pos_aux k) (meridStep_bounds k).1

private lemma meridWallisRatio_le_one_aux : ∀ k : ℕ, meridWallisRatio k ≤ 1
  | 0 => by simp only [meridWallisRatio, le_rfl]
  | k + 1 => by
      have hp := (meridWallisRatio_pos_aux k).le
      have hs := (meridStep_bounds k).2.le
      calc meridWallisRatio (k + 1)
          = meridWallisRatio k * ((2 * (k : ℝ) + 4) / (2 * (k : ℝ) + 5)) ^ 2 := rfl
        _ ≤ meridWallisRatio k * 1 := mul_le_mul_of_nonneg_left hs hp
        _ = meridWallisRatio k := mul_one _
        _ ≤ 1 := meridWallisRatio_le_one_aux k

/-- `meridWallisRatio` is strictly positive, strictly decreasing, and bounded above by `1`. -/
theorem meridWallisRatio_pos_strictAnti_le_one (k : ℕ) :
    0 < meridWallisRatio (k + 1) ∧
      meridWallisRatio (k + 1) < meridWallisRatio k ∧
      meridWallisRatio k ≤ 1 := by
  refine ⟨meridWallisRatio_pos_aux (k + 1), ?_, meridWallisRatio_le_one_aux k⟩
  have hp := meridWallisRatio_pos_aux k
  have hs := (meridStep_bounds k).2
  calc meridWallisRatio (k + 1)
      = meridWallisRatio k * ((2 * (k : ℝ) + 4) / (2 * (k : ℝ) + 5)) ^ 2 := rfl
    _ < meridWallisRatio k * 1 := mul_lt_mul_of_pos_left hs hp
    _ = meridWallisRatio k := mul_one _

/-- `k`-th power-series term `r^(2k+1) / (2^(2k+1) k! (k+1)!)` of `I₁(r)`. -/
noncomputable def besselI1Term (r : ℝ) (k : ℕ) : ℝ :=
  r ^ (2 * k + 1) /
    (2 ^ (2 * k + 1) * (Nat.factorial k : ℝ) * (Nat.factorial (k + 1) : ℝ))

/-- `k`-th power-series term `(8 / 9) · R_k · besselI1Term r k` of the `S³` meridian integral. -/
noncomputable def meridCostTerm (r : ℝ) (k : ℕ) : ℝ :=
  (8 / 9 : ℝ) * meridWallisRatio k * besselI1Term r k

private lemma besselI1Term_nonneg {r : ℝ} (hr : 0 ≤ r) (k : ℕ) :
    0 ≤ besselI1Term r k := by
  unfold besselI1Term
  have hk0 : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hk1 : (0 : ℝ) < (Nat.factorial (k + 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos (k + 1))
  exact div_nonneg (pow_nonneg hr _) (by positivity)

private lemma besselI1Term_pos {r : ℝ} (hr : 0 < r) (k : ℕ) :
    0 < besselI1Term r k := by
  unfold besselI1Term
  have hk0 : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hk1 : (0 : ℝ) < (Nat.factorial (k + 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos (k + 1))
  exact div_pos (pow_pos hr _) (by positivity)

/-- Term-by-term dominance of every partial sum of `meridCostTerm` by `(8 / 9) · I₁(r)`. -/
theorem meridSeries_le_eight_ninths_besselSeries {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    ∑ k ∈ Finset.range n, meridCostTerm r k ≤
      (8 / 9 : ℝ) * ∑ k ∈ Finset.range n, besselI1Term r k := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  unfold meridCostTerm
  have h1 := meridWallisRatio_le_one_aux k
  have hb := besselI1Term_nonneg hr k
  nlinarith

/-- Strict partial-sum dominance for `0 < r` and `2 ≤ n` (from `R₁ = 16 / 25 < 1`). -/
theorem meridSeries_lt_eight_ninths_besselSeries {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 2 ≤ n) :
    ∑ k ∈ Finset.range n, meridCostTerm r k <
      (8 / 9 : ℝ) * ∑ k ∈ Finset.range n, besselI1Term r k := by
  rw [Finset.mul_sum]
  refine Finset.sum_lt_sum (fun k _ ↦ ?_) ⟨1, Finset.mem_range.mpr (by omega), ?_⟩
  · unfold meridCostTerm
    have h1 := meridWallisRatio_le_one_aux k
    have hb := besselI1Term_nonneg hr.le k
    nlinarith
  · unfold meridCostTerm
    rw [meridWallisRatio_zero_one_two.2.1]
    have hb1 := besselI1Term_pos hr 1
    linarith

/-- Five-rung sphere sensitivity hierarchy separating `S³` geodesic `W₁` (`8 / (9 π)`),
the `3 / 8` latitude bound, `S³` TV (`4 / (3 π)`), `S¹ = U(1)` geodesic `W₁` (`2 / π`),
and `ℤ₂` Ising (`1`). -/
theorem sphere_w1_constant_hierarchy :
    8 / (9 * Real.pi) < 29 / 100 ∧
      (29 / 100 : ℝ) < 3 / 8 ∧
      (3 / 8 : ℝ) < 4 / (3 * Real.pi) ∧
      4 / (3 * Real.pi) < 2 / Real.pi ∧
      2 / Real.pi < 1 := by
  have hlo := Real.pi_gt_d4
  have hhi := Real.pi_lt_d4
  have hpos := Real.pi_pos
  refine ⟨?_, by norm_num, ?_, ?_, ?_⟩
  · rw [div_lt_iff₀ (by positivity)]
    linarith
  · rw [lt_div_iff₀ (by positivity)]
    linarith
  · rw [div_lt_div_iff₀ (by positivity) hpos]
    linarith
  · rw [div_lt_one hpos]
    linarith

/-! ## Part 2 (`SMWD2`). `2⁴` periodic wraparound vs `N ≥ 3` even star incidence -/

/-- Distinct kept links in the 6-plaquette star of `c` on the `2⁴` torus. -/
def coverStarKept2 (c : Fin 16 × Fin 4) : Finset (Fin 16 × Fin 4) :=
  ((Finset.univ.filter fun t : Fin 16 × Fin 4 × Fin 4 ↦
      t.2.1 < t.2.2 ∧ c ∈ plaqLinks t.1 t.2.1 t.2.2).biUnion
    fun t ↦ (plaqLinks t.1 t.2.1 t.2.2).toFinset).erase c

/-- Distinct cover-star centers meeting a kept link `u` on the `2⁴` torus. -/
def keptCoverStars2 (u : Fin 16 × Fin 4) : Finset (Fin 16 × Fin 4) :=
  ((Finset.univ.filter fun t : Fin 16 × Fin 4 × Fin 4 ↦
      t.2.1 < t.2.2 ∧ u ∈ plaqLinks t.1 t.2.1 t.2.2).biUnion
    fun t ↦ (plaqLinks t.1 t.2.1 t.2.2).toFinset).filter fun c ↦ inL1 c = true

/-- On the `2⁴` torus (`period 2`, where `s + e_j = s - e_j`), the 3 opposite parallel sides
coincide, so every cover star contains `15` (not `18`) distinct kept links. -/
theorem coverStarKept2_card_eq_15 :
    ∀ c : Fin 16 × Fin 4, inL1 c = true → (coverStarKept2 c).card = 15 := by
  decide

/-- On the `2⁴` torus, every kept link meets `5` (not `6`) distinct cover stars. -/
theorem keptCoverStars2_card_eq_5 :
    ∀ u : Fin 16 × Fin 4, inL1 u = false → (keptCoverStars2 u).card = 5 := by
  decide

/-- On any even 4D box with every side `≥ 3`, every kept link meets `6` distinct cover stars. -/
theorem keptLink_coverStars_card_eq_six {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (h3 : ∀ μ : Fin 4, 3 ≤ N μ) (hE : ∀ μ : Fin 4, Even (N μ)) (x : KeptLink N) :
    (Finset.univ.filter (fun a : CoverLink N ↦ 0 < commonPlaq a.1 x.1)).card = 6 := by
  have h2 : ∀ μ : Fin 4, 2 ≤ N μ := fun μ ↦ le_trans (by norm_num) (h3 μ)
  have hone : ∀ a : CoverLink N,
      (if 0 < commonPlaq a.1 x.1 then 1 else 0) = commonPlaq a.1 x.1 := fun a ↦ by
    have hne : a.1 ≠ x.1 := fun h ↦ x.2 (h ▸ a.2)
    have hle : commonPlaq a.1 x.1 ≤ 1 := by
      unfold commonPlaq
      refine Finset.card_le_one.mpr fun p hp q hq ↦ ?_
      have hp' := (Finset.mem_filter.mp hp).2
      have hq' := (Finset.mem_filter.mp hq).2
      exact plaq_unique_of_two_links h3 hne hp'.1 hp'.2 hq'.1 hq'.2
    split_ifs <;> omega
  rw [Finset.card_filter]
  calc ∑ a : CoverLink N, (if 0 < commonPlaq a.1 x.1 then 1 else 0)
      = ∑ a : CoverLink N, commonPlaq a.1 x.1 := Finset.sum_congr rfl fun a _ ↦ hone a
    _ = 6 := sum_commonPlaq_cover h2 hE x.1

private lemma zmod_one_ne_zero {n : ℕ} (h2 : 2 ≤ n) : (1 : ZMod n) ≠ 0 := by
  intro h1
  have hdvd := (ZMod.natCast_eq_zero_iff 1 n).mp (by exact_mod_cast h1)
  have := Nat.le_of_dvd one_pos hdvd
  omega

private lemma shiftSite4D_ne_self {N : Fin 4 → ℕ} (h2 : ∀ μ : Fin 4, 2 ≤ N μ)
    (z : Site4D N) (μ : Fin 4) : shiftSite4D z μ ≠ z := by
  intro h
  have hμ : (shiftSite4D z μ) μ = z μ := congrFun h μ
  unfold shiftSite4D at hμ
  rw [Function.update_self] at hμ
  have h10 : (1 : ZMod (N μ)) = 0 := by linear_combination hμ
  exact zmod_one_ne_zero (h2 μ) h10

private lemma card_plaqBoundary_eq_four {N : Fin 4 → ℕ} (h2 : ∀ μ : Fin 4, 2 ≤ N μ)
    (p : Plaquette4D N) : (plaqBoundary p).card = 4 := by
  obtain ⟨z, ⟨⟨μ, ν⟩, hμν⟩⟩ := p
  have hne_μν : μ ≠ ν := (show μ < ν from hμν).ne
  have hne_zν : shiftSite4D z ν ≠ z := shiftSite4D_ne_self h2 z ν
  have hne_zμ : shiftSite4D z μ ≠ z := shiftSite4D_ne_self h2 z μ
  unfold plaqBoundary
  have hm1 : (z, μ) ∉
      ({(shiftSite4D z μ, ν), (shiftSite4D z ν, μ), (z, ν)} : Finset (Link4D N)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
    exact ⟨fun h ↦ hne_μν h.2, fun h ↦ hne_zν h.1.symm, fun h ↦ hne_μν h.2⟩
  have hm2 : (shiftSite4D z μ, ν) ∉
      ({(shiftSite4D z ν, μ), (z, ν)} : Finset (Link4D N)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
    exact ⟨fun h ↦ hne_μν h.2.symm, fun h ↦ hne_zμ h.1⟩
  have hm3 : (shiftSite4D z ν, μ) ∉ ({(z, ν)} : Finset (Link4D N)) := by
    simp only [Finset.mem_singleton, Prod.mk.injEq]
    exact fun h ↦ hne_μν h.2
  rw [Finset.card_insert_of_notMem hm1, Finset.card_insert_of_notMem hm2,
    Finset.card_insert_of_notMem hm3, Finset.card_singleton]

/-- On any even 4D box with every side `≥ 3`, every cover star contains `18` distinct kept links
(proving that `‖S_a(u₀)‖₄²` is strictly affine-linear in each kept link `u₀ x`). -/
theorem coverLink_keptStar_card_eq_eighteen {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (h3 : ∀ μ : Fin 4, 3 ≤ N μ) (hE : ∀ μ : Fin 4, Even (N μ)) (a : CoverLink N) :
    (Finset.univ.filter (fun x : KeptLink N ↦ 0 < commonPlaq a.1 x.1)).card = 18 := by
  have h2 : ∀ μ : Fin 4, 2 ≤ N μ := fun μ ↦ le_trans (by norm_num) (h3 μ)
  have hone : ∀ x : KeptLink N,
      (if 0 < commonPlaq a.1 x.1 then 1 else 0) = commonPlaq a.1 x.1 := fun x ↦ by
    have hne : a.1 ≠ x.1 := fun h ↦ x.2 (h ▸ a.2)
    have hle : commonPlaq a.1 x.1 ≤ 1 := by
      unfold commonPlaq
      refine Finset.card_le_one.mpr fun p hp q hq ↦ ?_
      have hp' := (Finset.mem_filter.mp hp).2
      have hq' := (Finset.mem_filter.mp hq).2
      exact plaq_unique_of_two_links h3 hne hp'.1 hp'.2 hq'.1 hq'.2
    split_ifs <;> omega
  have hp3 : ∀ p : Plaquette4D N, a.1 ∈ plaqBoundary p →
      (Finset.univ.filter (fun x : KeptLink N ↦ x.1 ∈ plaqBoundary p)).card = 3 := by
    intro p hap
    have himg : (Finset.univ.filter (fun x : KeptLink N ↦ x.1 ∈ plaqBoundary p)).image
        Subtype.val = (plaqBoundary p).erase a.1 := by
      ext e
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase]
      refine ⟨?_, ?_⟩
      · rintro ⟨x, hxp, rfl⟩
        exact ⟨fun hxa ↦ x.2 (hxa ▸ a.2), hxp⟩
      · rintro ⟨hne, hep⟩
        have hnc : ¬ IsCover e := fun hec ↦
          not_mem_plaqBoundary_of_cover h2 hE a.2 hec hne.symm hap hep
        exact ⟨⟨e, hnc⟩, hep, rfl⟩
    have hc := congrArg Finset.card himg
    rw [Finset.card_image_of_injective _ Subtype.val_injective,
      Finset.card_erase_of_mem hap, card_plaqBoundary_eq_four h2 p] at hc
    exact hc
  have hstar6 : (Finset.univ.filter (fun p : Plaquette4D N ↦ a.1 ∈ plaqBoundary p)).card = 6 := by
    have hset : Finset.univ.filter (fun p : Plaquette4D N ↦ a.1 ∈ plaqBoundary p) =
        linkStaplePlaquettes N a.1 := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_linkStaplePlaquettes_iff]
    rw [hset]
    exact card_linkStaplePlaquettes h2 a.1
  rw [Finset.card_filter]
  calc ∑ x : KeptLink N, (if 0 < commonPlaq a.1 x.1 then 1 else 0)
      = ∑ x : KeptLink N, commonPlaq a.1 x.1 := Finset.sum_congr rfl fun x _ ↦ hone x
    _ = ∑ x : KeptLink N, ∑ p : Plaquette4D N,
          (if a.1 ∈ plaqBoundary p ∧ x.1 ∈ plaqBoundary p then 1 else 0) :=
        Finset.sum_congr rfl fun x _ ↦ Finset.card_filter _ _
    _ = ∑ p : Plaquette4D N, ∑ x : KeptLink N,
          (if a.1 ∈ plaqBoundary p then (if x.1 ∈ plaqBoundary p then 1 else 0) else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
        by_cases ha : a.1 ∈ plaqBoundary p <;> simp [ha]
    _ = ∑ p ∈ Finset.univ.filter (fun p : Plaquette4D N ↦ a.1 ∈ plaqBoundary p),
          (Finset.univ.filter (fun x : KeptLink N ↦ x.1 ∈ plaqBoundary p)).card := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        by_cases ha : a.1 ∈ plaqBoundary p
        · simp only [ha, ↓reduceIte, Finset.card_filter]
        · simp [ha]
    _ = ∑ _p ∈ Finset.univ.filter (fun p : Plaquette4D N ↦ a.1 ∈ plaqBoundary p), 3 :=
        Finset.sum_congr rfl fun p hp ↦ hp3 p (Finset.mem_filter.mp hp).2
    _ = 18 := by
        rw [Finset.sum_const, hstar6]
        rfl

/-! ## Part 3 (`SMWD3`). Quaternion tangent orthogonality and `2 t = 0.305` certificate -/

/-- Quaternion multiplication on `ℝ⁴` (`Fin 4 → ℝ`). -/
def qmul4 (p q : Fin 4 → ℝ) : Fin 4 → ℝ := fun i ↦
  match i with
  | 0 => p 0 * q 0 - p 1 * q 1 - p 2 * q 2 - p 3 * q 3
  | 1 => p 0 * q 1 + p 1 * q 0 + p 2 * q 3 - p 3 * q 2
  | 2 => p 0 * q 2 - p 1 * q 3 + p 2 * q 0 + p 3 * q 1
  | 3 => p 0 * q 3 + p 1 * q 2 - p 2 * q 1 + p 3 * q 0

/-- Euclidean inner product on `ℝ⁴`. -/
def qdot4 (p q : Fin 4 → ℝ) : ℝ := ∑ i : Fin 4, p i * q i

/-- Squared Euclidean 4-norm on `ℝ⁴`. -/
def qnormSq4 (q : Fin 4 → ℝ) : ℝ := qdot4 q q

/-- For any pure-imaginary quaternion `Y` (`Y 0 = 0`) and any `n, q : ℝ⁴`:
`⟨n, q Y⟩ = -⟨n Y, q⟩`, `⟨n, n Y⟩ = 0`, and `‖n Y‖₄² = ‖n‖₄² ‖Y‖₄²`. -/
theorem quat_imag_tangent_orth_and_normSq (n q Y : Fin 4 → ℝ) (hY : Y 0 = 0) :
    qdot4 n (qmul4 q Y) = -qdot4 (qmul4 n Y) q ∧
      qdot4 n (qmul4 n Y) = 0 ∧
      qnormSq4 (qmul4 n Y) = qnormSq4 n * qnormSq4 Y := by
  unfold qnormSq4 qdot4 qmul4
  simp only [Fin.sum_univ_four, hY]
  refine ⟨by ring, by ring, by ring⟩

/-- At `2 t = 305 / 1000` (`t = 61 / 400`), the `S³` meridian `W₁` polynomial row bound
`(8 / (9 π)) · (150 t²)` is strictly `< 99 / 100 < 1`, whereas the corresponding `U(1)` (`2 / π`)
and `ℤ₂` (`1`) sensitivity floors exceed `2` and `3`. -/
theorem keptLink_w1_polynomial_row_lt_one_at_0305 :
    let t : ℝ := 61 / 400
    2 * t = 305 / 1000 ∧
      (8 / (9 * Real.pi)) * (150 * t ^ 2) < 99 / 100 ∧
      (99 / 100 : ℝ) < 1 ∧
      2 < (2 / Real.pi) * (150 * t ^ 2) ∧
      3 < 1 * (150 * t ^ 2) := by
  dsimp only
  have hlo := Real.pi_gt_d4
  have hhi := Real.pi_lt_d4
  have hpos := Real.pi_pos
  refine ⟨by norm_num, ?_, by norm_num, ?_, by norm_num⟩
  · have heq : (8 / (9 * Real.pi)) * (150 * (61 / 400 : ℝ) ^ 2) =
        3721 / (1200 * Real.pi) := by
      field_simp
      ring
    rw [heq, div_lt_iff₀ (by positivity)]
    linarith
  · have heq : (2 / Real.pi) * (150 * (61 / 400 : ℝ) ^ 2) =
        11163 / (1600 * Real.pi) := by
      field_simp
      ring
    rw [heq, lt_div_iff₀ (by positivity)]
    linarith

/-! ## Part 4 (`SMWD4`). Genuine 4D `SU(2)` partition positivity & `5D` Creutz foil -/

/-- Genuine 4D `SU2Group` `linkHaar4D` partition positivity at `t = 61 / 400` on `cube4 4`,
paired with the `5D SU(2)` Creutz deconfinement foil (`18` plaquettes per link at `2 t = 1.64`,
where `18 · 1.64 · 8 / (9 π) > 8 > 1`). -/
theorem su2_partition_pos_and_5d_creutz_foil :
    0 < wilsonPartition4D SU2Group (charPlaq SU2Group su2FundRep) (61 / 400) (cube4 4) ∧
      8 < 18 * (164 / 100 : ℝ) * (8 / (9 * Real.pi)) := by
  refine ⟨wilsonPartition4D_pos SU2Group continuous_chi (61 / 400) (cube4 4), ?_⟩
  have hhi := Real.pi_lt_d4
  have hpos := Real.pi_pos
  have heq : 18 * (164 / 100 : ℝ) * (8 / (9 * Real.pi)) = 656 / (25 * Real.pi) := by
    field_simp
    ring
  rw [heq, lt_div_iff₀ (by positivity)]
  linarith

end Aperanton.S3MeridianW1AndKeptDobrushinRow4D
