/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.PinnedVortexStiffnessCramerRaoAndTwoWallFlux4D
import Aperanton.PeriodicTwistWalshAndThickVortexStiffness4D

/-!
# Disjoint Thick-Tube Cartan Spreading, `SU(n)` Jensen & Schur Trial-Shift Bounds, and All-`n`
  Neutral-Sector Contraction (`TTSJ1`–`TTSJ3`)

`W = 0`: Jordan's trigonometric concavity inequality on `[0, π / 4]`, `Real.add_one_le_exp`
exponential Jensen inequality, Schur's lemma (`haar_conj_intertwiner_scalar`) on `SUNGroup n`,
compact Haar uniqueness under continuous automorphisms (`eq_probHaar_of_isMulLeftInvariant_prob`),
and rational Padé bounds on `SwapDefectSpine.B_sharp`.

## What this file proves

* **`TTSJ1` (`tubePatch2D`, `tubePlaqSet4D`, `tubePlaqSet4D_pairwiseDisjoint_and_card`,
  `sunCartanDiag`, `sunCartanDiag_hom_and_center_bridge`, `sunTubeSpreadDeficit`,
  `sunTubeSpreadDeficit_two_sided_bracket`):**
  Decomposes an `N 0 × N 1` torus cross-section (`K₀ * w ≤ N 0`, `K₁ * w ≤ N 1`) into `K₀ * K₁`
  pairwise disjoint `w × w` thick `2`-tubes (`w ^ 2 * N 2 * N 3` `(0, 1)`-plaquettes each,
  partitioning all `8 * L ^ 4` `(0, 1)`-plaquettes of `boxHalf4D L` when `K₀ * w = L` and
  `K₁ * w = 2 * L`); constructs the `SUNGroup n` Cartan cocharacter `sunCartanDiag n : ℝ →
  SUNGroup n` interpolating inside `SU(n)` from `1` to every `ℤ_n` center element
  `(sunCenterIndex n k).1` at `θ = -2 * π * k` with `‖χ_n(θ)‖ ^ 2 = n ^ 2 - 2(n - 1)(1 - cos θ)`;
  and proves the exact two-sided curvature bracket
  `[16((n - 1)/n) β A_perp / (K_tubes * w^2), 2π^2((n - 1)/n) β A_perp / (K_tubes * w^2)]`
  (`O(β / w^2)` per tube, `[32((n - 1)/n) β, 4π^2((n - 1)/n) β]` `L`-independent at full `4D`
  packing, and `= 0` on trivial `SUNGroup 1`).
* **`TTSJ2` (`sunTwist`, `sunTwist_zero_add_and_mem_center`,
  `swapDefect4D_le_of_neutralDefect_and_twistRatio_floor`,
  `sun_neutralCold140_and_twistLeak281_contraction`, `SUNFiniteWindowNeutralTwistHyp`,
  `sun_unboundedCold_of_finiteWindowNeutralTwist`):**
  Constructs the `(ZMod n)^3` temporal center twists `sunTwist n` on `SUNGroup n` (`n ≥ 2`,
  including `SU(3)` complex cube roots of unity where `SignTwists` does not apply) and proves an
  `n`-independent twist-leakage transfer: `|Zt(a) / Z - 1| ≤ y` (`0 ≤ y < 1`) implies
  `1 + fluxSum(boxHalf4D L) ≤ (1 - ((|A| - 1)/|A|) y)⁻¹ ≤ (1 - y)⁻¹` while reflection positivity
  (`sector_nonneg`) gives `0 ≤ fluxSum(boxFull4D L)`, so `SectorCold 0 (1 / 140)` and `y ≤ 1 / 281`
  yield `swapDefect4D ≤ 1 / 70` at `L` (the bar of `SwapDefectSpine.F_4d_sharp`), `≤ 1 / 80` at
  `16 * L`, `≤ 1 / 700` for all `M ≥ 512 * L`, and isolate `SUNFiniteWindowNeutralTwistHyp` feeding
  `UnboundedCold` for every `SUNGroup n` (`n ≥ 2`).
* **`TTSJ3` (`ymExpect4D_exp_ge_exp_ymExpect4D`, `Zt_div_Z_eq_and_ge_exp_ymExpect4D_leftShift`,
  `sunConj`, `sun_ymExpect4D_im_char_eq_zero_and_Zt_jensen_floor`,
  `sun_ymExpect4D_temporalCartan_plaq02_schur`):**
  Unconditional `ymExpect4D (SUNGroup n)` theorems for all `n ≥ 2`:
  1. Universal `ymExpect4D` trial-shift identity and exponential Jensen bound on `Zt / Z`;
  2. Continuous charge-conjugation automorphism `sunConj : SUNGroup n ≃* SUNGroup n` preserving
     `probHaar` and `wilsonBoltzmann4D`, proving `ymExpect4D ... (Im χ_n(U_p)) = 0` and the exact
     unconditional center-twist Jensen floor
     `Zt / Z ≥ exp(-β ∑_p (1 - cos(2π k_p / n)) E_YM[charPlaq(U_p)]) ≥ exp(-β n ∑_p (1 - cos(...)))`
     (`= 1` at `β = 0`);
  3. Exact 2-site local-gauge Schur identity on `(0, 2)` plaquettes (`∀ μ, 2 ≤ N μ`):
     `E_YM[charPlaq(hol(Ω · U, p_02))] = (1 - (2(n - 1)/n^2)(1 - cos θ)) E_YM[charPlaq(hol(U, p))]`,
     verifying the non-Abelian transporter obstruction for non-central constant Cartan shifts.

## What this file does not prove

`SUNFiniteWindowNeutralTwistHyp` is a conditional hypothesis: this file does not prove either
`SectorCold ... 0 (1 / 140)` or `|Zt / Z - 1| ≤ 1 / 281` unconditionally at positive coupling `β`,
nor does it construct multi-scale smeared non-Abelian parallel transporters avoiding perimeter loss.
In `TTSJ2c`, `1 / 70` is the contraction bar of `SwapDefectSpine.F_4d_sharp` (whereas
`OptimalFourDimSymBoxContraction4D.F_4d_opt` contracts on `[0, 1 / 45]`).

`(UNB)` is not proved. `hoffB` is not proved. The four-dimensional continuum Yang-Mills mass gap is
not proved.
-/

set_option autoImplicit false

namespace Aperanton.ThickTubeSpreadJensenAndSectorContraction4D

open Filter Set Topology MeasureTheory Matrix Finset ComplexConjugate
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs
open Aperanton.LatticeGaugeModel4D Aperanton.AllCompactSimpleLieGroups
open Aperanton.SimpleLieMatrixReduction4D Aperanton.CompactSimpleGaugeData4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.CentreFluxSwapSplit4D Aperanton.CentreFluxBounds4D
open Aperanton.ColdBoxCompanionSpecs4D Aperanton.ColdBoxSectorMeans4D
open Aperanton.SectorPurity Aperanton.UnboundedCold
open Aperanton.SwapDefectEnlargement
open Aperanton.PeriodicTwistWalshAndThickVortexStiffness4D

noncomputable section

/-! ## Section 1 (`TTSJ1`): Disjoint `w × w` Thick Tubes & `SU(n)` Cartan Cocharacter Bracket -/

/-- `w × w` two-dimensional thick-tube cross-section at grid index `idx : Fin K₀ × Fin K₁` inside
`ZMod N₀ × ZMod N₁`. -/
def tubePatch2D (N₀ N₁ w : ℕ) {K₀ K₁ : ℕ} (idx : Fin K₀ × Fin K₁) :
    Finset (ZMod N₀ × ZMod N₁) :=
  (Finset.range w ×ˢ Finset.range w).image fun pq : ℕ × ℕ ↦
    (((idx.1.1 * w + pq.1 : ℕ) : ZMod N₀), ((idx.2.1 * w + pq.2 : ℕ) : ZMod N₁))

/-- Four-dimensional thick `2`-tube of `(0, 1)`-plaquettes over `tubePatch2D (N 0) (N 1) w idx`
extended across all transverse `(x 2, x 3) ∈ ZMod (N 2) × ZMod (N 3)`. -/
def tubePlaqSet4D (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (w : ℕ) {K₀ K₁ : ℕ}
    (idx : Fin K₀ × Fin K₁) : Finset (Plaquette4D N) :=
  (Finset.univ : Finset (Plaquette4D N)).filter fun p ↦
    p.2.1.1 = 0 ∧ p.2.1.2 = 1 ∧ (p.1 0, p.1 1) ∈ tubePatch2D (N 0) (N 1) w idx

private lemma natCast_zmod_inj_of_lt {M a b : ℕ} [NeZero M] (ha : a < M) (hb : b < M)
    (heq : (a : ZMod M) = (b : ZMod M)) : a = b := by
  have hv := congrArg ZMod.val heq
  rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv

/-- **`TTSJ1a` (`tubePlaqSet4D_pairwiseDisjoint_and_card`).** Whenever `K₀ * w ≤ N 0` and
`K₁ * w ≤ N 1`:
1. Each `tubePatch2D` has cardinality `w ^ 2`, and each `tubePlaqSet4D N w idx` has cardinality
   `w ^ 2 * N 2 * N 3`;
2. Distinct indices `idx ≠ idx'` yield disjoint patches and disjoint `4D` thick `2`-tubes;
3. The disjoint union over all `idx : Fin K₀ × Fin K₁` has exact cardinality
   `(K₀ * K₁) * w ^ 2 * N 2 * N 3` (`= 8 * L ^ 4`, the entire `(0, 1)`-plaquette set of
   `boxHalf4D L`, when `K₀ * w = L` and `K₁ * w = 2 * L`). -/
theorem tubePlaqSet4D_pairwiseDisjoint_and_card (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    {w K₀ K₁ : ℕ} (h0 : K₀ * w ≤ N 0) (h1 : K₁ * w ≤ N 1) :
    (∀ idx : Fin K₀ × Fin K₁, (tubePatch2D (N 0) (N 1) w idx).card = w ^ 2 ∧
      (tubePlaqSet4D N w idx).card = w ^ 2 * N 2 * N 3) ∧
    (∀ {idx idx' : Fin K₀ × Fin K₁}, idx ≠ idx' →
      Disjoint (tubePatch2D (N 0) (N 1) w idx) (tubePatch2D (N 0) (N 1) w idx') ∧
      Disjoint (tubePlaqSet4D N w idx) (tubePlaqSet4D N w idx')) ∧
    (((Finset.univ : Finset (Fin K₀ × Fin K₁)).biUnion
        (fun idx ↦ tubePlaqSet4D N w idx)).card = (K₀ * K₁) * w ^ 2 * N 2 * N 3) := by
  have hlt0 : ∀ (i : Fin K₀) {p : ℕ}, p < w → i.1 * w + p < N 0 := fun i {p} hp ↦ by
    have hi : (i.1 + 1) * w ≤ K₀ * w := Nat.mul_le_mul_right w (Nat.succ_le_of_lt i.2)
    nlinarith
  have hlt1 : ∀ (j : Fin K₁) {q : ℕ}, q < w → j.1 * w + q < N 1 := fun j {q} hq ↦ by
    have hj : (j.1 + 1) * w ≤ K₁ * w := Nat.mul_le_mul_right w (Nat.succ_le_of_lt j.2)
    nlinarith
  have hcard_one : ∀ idx : Fin K₀ × Fin K₁,
      (tubePatch2D (N 0) (N 1) w idx).card = w ^ 2 ∧
      (tubePlaqSet4D N w idx).card = w ^ 2 * N 2 * N 3 := by
    intro idx
    have hp_card : (tubePatch2D (N 0) (N 1) w idx).card = w ^ 2 := by
      unfold tubePatch2D
      rw [Finset.card_image_of_injOn]
      · rw [Finset.card_product, Finset.card_range, sq]
      · intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at ha hb
        have heq0 := natCast_zmod_inj_of_lt (hlt0 idx.1 ha.1) (hlt0 idx.1 hb.1)
          (congrArg Prod.fst hab)
        have heq1 := natCast_zmod_inj_of_lt (hlt1 idx.2 ha.2) (hlt1 idx.2 hb.2)
          (congrArg Prod.snd hab)
        exact Prod.ext (by omega) (by omega)
    refine ⟨hp_card, ?_⟩
    let emb : (ZMod (N 0) × ZMod (N 1)) × (ZMod (N 2) × ZMod (N 3)) ↪ Plaquette4D N :=
      ⟨fun u ↦ (fun μ ↦ match μ with
          | 0 => u.1.1
          | 1 => u.1.2
          | 2 => u.2.1
          | 3 => u.2.2, ⟨(0, 1), by decide⟩),
       fun u v huv ↦ by
        have hx := congrArg Prod.fst huv
        have h00 : u.1.1 = v.1.1 := congrFun hx 0
        have h01 : u.1.2 = v.1.2 := congrFun hx 1
        have h02 : u.2.1 = v.2.1 := congrFun hx 2
        have h03 : u.2.2 = v.2.2 := congrFun hx 3
        exact Prod.ext (Prod.ext h00 h01) (Prod.ext h02 h03)⟩
    have hset_eq : tubePlaqSet4D N w idx =
        (tubePatch2D (N 0) (N 1) w idx ×ˢ
          (Finset.univ : Finset (ZMod (N 2) × ZMod (N 3)))).map emb := by
      ext ⟨x, ⟨⟨μ, ν⟩, hμν⟩⟩
      simp only [tubePlaqSet4D, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Finset.mem_product, and_true]
      constructor
      · rintro ⟨rfl, rfl, hmem⟩
        refine ⟨((x 0, x 1), (x 2, x 3)), hmem, ?_⟩
        refine Prod.ext ?_ rfl
        ext α
        fin_cases α <;> rfl
      · rintro ⟨⟨⟨z0, z1⟩, ⟨z2, z3⟩⟩, hmem, heq⟩
        have hx := congrArg Prod.fst heq
        have hpq := congrArg (fun q : Plaquette4D N ↦ q.2.1) heq
        dsimp only [emb] at hx hpq
        have hμ0 : μ = 0 := (congrArg Prod.fst hpq).symm
        have hν1 : ν = 1 := (congrArg Prod.snd hpq).symm
        have hx0 : x 0 = z0 := (congrFun hx 0).symm
        have hx1 : x 1 = z1 := (congrFun hx 1).symm
        rw [hx0, hx1]
        exact ⟨hμ0, hν1, hmem⟩
    rw [hset_eq, Finset.card_map, Finset.card_product, hp_card, Finset.card_univ,
      Fintype.card_prod, ZMod.card, ZMod.card]
    ring
  have hdisj : ∀ {idx idx' : Fin K₀ × Fin K₁}, idx ≠ idx' →
      Disjoint (tubePatch2D (N 0) (N 1) w idx) (tubePatch2D (N 0) (N 1) w idx') ∧
      Disjoint (tubePlaqSet4D N w idx) (tubePlaqSet4D N w idx') := by
    intro idx idx' hne
    have hp_disj : Disjoint (tubePatch2D (N 0) (N 1) w idx)
        (tubePatch2D (N 0) (N 1) w idx') := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      simp only [tubePatch2D, Finset.mem_image, Finset.mem_product, Finset.mem_range] at hz1 hz2
      obtain ⟨⟨p1, q1⟩, ⟨hp1, hq1⟩, rfl⟩ := hz1
      obtain ⟨⟨p2, q2⟩, ⟨hp2, hq2⟩, heq⟩ := hz2
      have heq0 := natCast_zmod_inj_of_lt (hlt0 idx'.1 hp2) (hlt0 idx.1 hp1)
        (congrArg Prod.fst heq)
      have heq1 := natCast_zmod_inj_of_lt (hlt1 idx'.2 hq2) (hlt1 idx.2 hq1)
        (congrArg Prod.snd heq)
      have hi0 : idx.1.1 = idx'.1.1 := by nlinarith
      have hi1 : idx.2.1 = idx'.2.1 := by nlinarith
      exact hne (Prod.ext (Fin.ext hi0) (Fin.ext hi1))
    refine ⟨hp_disj, ?_⟩
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [tubePlaqSet4D, Finset.mem_filter] at hp1 hp2
    exact Finset.disjoint_left.mp hp_disj hp1.2.2.2 hp2.2.2.2
  refine ⟨hcard_one, hdisj, ?_⟩
  rw [Finset.card_biUnion (fun idx _ idx' _ hne ↦ (hdisj hne).2)]
  simp_rw [(hcard_one _).2]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    smul_eq_mul]
  ring

private def sunCartanPhase (n : ℕ) (θ : ℝ) (i : Fin n) : ℝ :=
  if i.1 = 0 then (((n : ℝ) - 1) / (n : ℝ)) * θ else (-1 / (n : ℝ)) * θ

private lemma sum_sunCartanPhase_eq_zero (n : ℕ) (θ : ℝ) :
    (∑ i : Fin n, sunCartanPhase n θ i) = 0 := by
  rcases n with _ | m
  · simp
  · rw [Fin.sum_univ_succ]
    unfold sunCartanPhase
    simp only [Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hm_ne]
    ring

/-- Cartan fundamental-weight diagonal one-parameter subgroup `sunCartanDiag n θ ∈ SUNGroup n`:
entry `0` carries `exp(i ((n - 1)/n) θ)` and entries `i ≠ 0` carry `exp(-i θ / n)`. -/
def sunCartanDiag (n : ℕ) (θ : ℝ) : SUNGroup n :=
  ⟨⟨Matrix.diagonal (fun i : Fin n ↦ Complex.exp (((sunCartanPhase n θ i : ℝ) : ℂ) * Complex.I)),
      by
        rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
          Matrix.diagonal_conjTranspose, Pi.star_def, Matrix.diagonal_mul_diagonal]
        ext i j
        by_cases hij : i = j
        · subst hij
          simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Complex.star_def,
            ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg,
            ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
        · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]⟩,
    by
      change (Matrix.diagonal _).det = 1
      rw [Matrix.det_diagonal, ← Complex.exp_sum]
      have hsum : (∑ i : Fin n, ((sunCartanPhase n θ i : ℝ) : ℂ) * Complex.I) =
          (((∑ i : Fin n, sunCartanPhase n θ i : ℝ) : ℂ) * Complex.I) := by
        rw [Complex.ofReal_sum, Finset.sum_mul]
      rw [hsum, sum_sunCartanPhase_eq_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero]⟩

/-- **`TTSJ1b` (`sunCartanDiag_hom_and_center_bridge`).** Structural properties of `sunCartanDiag`:
1. One-parameter subgroup laws (`0 ↦ 1`, `θ₁ + θ₂ ↦ *`, `-θ ↦ ⁻¹`) and continuity;
2. At `θ = -2 * π * k.1` (`1 ≤ n`, `k : Fin n`), `sunCartanDiag n (-2 * π * k.1) =
   (sunCenterIndex n k).1 ∈ Subgroup.center (SUNGroup n)`;
3. Exact character and squared-modulus formulas for `1 ≤ n`, plus `SUNGroup 1` zero-deficit foil. -/
theorem sunCartanDiag_hom_and_center_bridge :
    (∀ n : ℕ, sunCartanDiag n 0 = 1 ∧
      (∀ θ₁ θ₂ : ℝ, sunCartanDiag n (θ₁ + θ₂) = sunCartanDiag n θ₁ * sunCartanDiag n θ₂) ∧
      (∀ θ : ℝ, (sunCartanDiag n θ)⁻¹ = sunCartanDiag n (-θ)) ∧
      Continuous (sunCartanDiag n)) ∧
    (∀ {n : ℕ}, 1 ≤ n → ∀ k : Fin n,
      sunCartanDiag n (-2 * Real.pi * (k.1 : ℝ)) = (sunCenterIndex n k).1 ∧
      sunCartanDiag n (-2 * Real.pi * (k.1 : ℝ)) ∈ Subgroup.center (SUNGroup n)) ∧
    (∀ {n : ℕ}, 1 ≤ n → ∀ θ : ℝ,
      charPlaq (SUNGroup n) (sunFundRep n) (sunCartanDiag n θ) =
        Real.cos ((((n : ℝ) - 1) / (n : ℝ)) * θ) + ((n : ℝ) - 1) * Real.cos (θ / (n : ℝ)) ∧
      ‖(sunFundRep n).char (sunCartanDiag n θ)‖ ^ 2 =
        (n : ℝ) ^ 2 - 2 * ((n : ℝ) - 1) * (1 - Real.cos θ)) ∧
    (∀ θ : ℝ, (1 : ℝ) - charPlaq (SUNGroup 1) (sunFundRep 1) (sunCartanDiag 1 θ) = 0) := by
  have hpart1 : ∀ n : ℕ, sunCartanDiag n 0 = 1 ∧
      (∀ θ₁ θ₂ : ℝ, sunCartanDiag n (θ₁ + θ₂) = sunCartanDiag n θ₁ * sunCartanDiag n θ₂) ∧
      (∀ θ : ℝ, (sunCartanDiag n θ)⁻¹ = sunCartanDiag n (-θ)) ∧
      Continuous (sunCartanDiag n) := by
    intro n
    have h0 : sunCartanDiag n 0 = 1 := by
      apply sun_ext
      change Matrix.diagonal _ = 1
      have hfn : (fun i : Fin n ↦
          Complex.exp (((sunCartanPhase n 0 i : ℝ) : ℂ) * Complex.I)) = fun _ ↦ 1 := by
        ext i; simp [sunCartanPhase]
      rw [hfn, Matrix.diagonal_one]
    have hadd : ∀ θ₁ θ₂ : ℝ,
        sunCartanDiag n (θ₁ + θ₂) = sunCartanDiag n θ₁ * sunCartanDiag n θ₂ := by
      intro θ₁ θ₂
      apply sun_ext
      change Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal _
      rw [Matrix.diagonal_mul_diagonal]
      congr 1; ext i
      rw [← Complex.exp_add]
      congr 1
      unfold sunCartanPhase
      split_ifs <;> push_cast <;> ring
    have hinv : ∀ θ : ℝ, (sunCartanDiag n θ)⁻¹ = sunCartanDiag n (-θ) := fun θ ↦ by
      refine inv_eq_of_mul_eq_one_left ?_
      rw [← hadd, neg_add_cancel, h0]
    have hcont : Continuous (sunCartanDiag n) := by
      have hind : Topology.IsInducing
          (fun g : SUNGroup n ↦ (g.1.1 : Matrix (Fin n) (Fin n) ℂ)) :=
        Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal
      rw [hind.continuous_iff]
      refine continuous_matrix fun i j ↦ ?_
      by_cases hij : i = j
      · subst hij
        simp only [Function.comp_def, sunCartanDiag, Matrix.diagonal_apply_eq]
        refine Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp ?_).mul
          continuous_const)
        unfold sunCartanPhase
        split_ifs <;> exact continuous_const.mul continuous_id
      · simp only [Function.comp_def, sunCartanDiag, Matrix.diagonal_apply_ne _ hij]
        exact continuous_const
    exact ⟨h0, hadd, hinv, hcont⟩
  have hpart2 : ∀ {n : ℕ}, 1 ≤ n → ∀ k : Fin n,
      sunCartanDiag n (-2 * Real.pi * (k.1 : ℝ)) = (sunCenterIndex n k).1 ∧
      sunCartanDiag n (-2 * Real.pi * (k.1 : ℝ)) ∈ Subgroup.center (SUNGroup n) := by
    intro n hn k
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have heq : sunCartanDiag n (-2 * Real.pi * (k.1 : ℝ)) = (sunCenterIndex n k).1 := by
      apply sun_ext
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [sunCartanDiag, Matrix.diagonal_apply_eq, sunCenterIndex, sunScalarElem_val,
          Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, sunRoot]
        unfold sunCartanPhase
        by_cases hi0 : i.1 = 0
        · simp only [hi0, ↓reduceIte]
          have harg : ((((n : ℝ) - 1) / (n : ℝ) * (-2 * Real.pi * (k.1 : ℝ)) : ℝ) : ℂ) *
                Complex.I =
              ((-k.1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) +
                ((2 * Real.pi * (k.1 : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I := by
            have hr : ((n : ℝ) - 1) / (n : ℝ) * (-2 * Real.pi * (k.1 : ℝ)) =
                -(k.1 : ℝ) * (2 * Real.pi) + 2 * Real.pi * (k.1 : ℝ) / (n : ℝ) := by
              field_simp [hn_ne]; ring
            rw [hr]; push_cast; ring
          rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]
        · simp only [hi0, ↓reduceIte]
          congr 2
          field_simp [hn_ne]
      · simp [sunCartanDiag, Matrix.diagonal_apply_ne _ hij, sunCenterIndex,
          Matrix.one_apply_ne hij]
    exact ⟨heq, heq ▸ (sunCenterIndex n k).2⟩
  have hpart3 : ∀ {n : ℕ}, 1 ≤ n → ∀ θ : ℝ,
      charPlaq (SUNGroup n) (sunFundRep n) (sunCartanDiag n θ) =
        Real.cos ((((n : ℝ) - 1) / (n : ℝ)) * θ) + ((n : ℝ) - 1) * Real.cos (θ / (n : ℝ)) ∧
      ‖(sunFundRep n).char (sunCartanDiag n θ)‖ ^ 2 =
        (n : ℝ) ^ 2 - 2 * ((n : ℝ) - 1) * (1 - Real.cos θ) := by
    intro n hn θ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have htr : (sunFundRep (m + 1)).char (sunCartanDiag (m + 1) θ) =
        Complex.exp ((((((m + 1 : ℕ) : ℝ) - 1) / ((m + 1 : ℕ) : ℝ) * θ : ℝ) : ℂ) * Complex.I) +
          (m : ℂ) * Complex.exp (((-1 / ((m + 1 : ℕ) : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
      unfold ContUnitaryRep.char sunFundRep sunCartanDiag
      simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_apply_eq]
      rw [Fin.sum_univ_succ]
      unfold sunCartanPhase
      simp [Fin.val_succ]
    have hre : charPlaq (SUNGroup (m + 1)) (sunFundRep (m + 1)) (sunCartanDiag (m + 1) θ) =
        Real.cos (((((m + 1 : ℕ) : ℝ) - 1) / ((m + 1 : ℕ) : ℝ)) * θ) +
          (((m + 1 : ℕ) : ℝ) - 1) * Real.cos (θ / ((m + 1 : ℕ) : ℝ)) := by
      unfold charPlaq
      rw [htr, Complex.add_re, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.natCast_re,
        Complex.natCast_im]
      have hneg : -1 / ((m + 1 : ℕ) : ℝ) * θ = -(θ / ((m + 1 : ℕ) : ℝ)) := by ring
      rw [hneg, Real.cos_neg]
      push_cast; ring
    refine ⟨hre, ?_⟩
    have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hfac : (sunFundRep (m + 1)).char (sunCartanDiag (m + 1) θ) =
        Complex.exp (((-1 / ((m + 1 : ℕ) : ℝ) * θ : ℝ) : ℂ) * Complex.I) *
          (Complex.exp ((θ : ℂ) * Complex.I) + (m : ℂ)) := by
      have harg : ((((((m + 1 : ℕ) : ℝ) - 1) / ((m + 1 : ℕ) : ℝ) * θ : ℝ) : ℂ) * Complex.I) =
          (((-1 / ((m + 1 : ℕ) : ℝ) * θ : ℝ) : ℂ) * Complex.I) + (θ : ℂ) * Complex.I := by
        have hr : (((m + 1 : ℕ) : ℝ) - 1) / ((m + 1 : ℕ) : ℝ) * θ =
            -1 / ((m + 1 : ℕ) : ℝ) * θ + θ := by
          field_simp [hm_ne]; ring
        rw [hr]; push_cast; ring
      rw [htr, harg, Complex.exp_add]
      ring
    rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Complex.natCast_re, Complex.natCast_im]
    have hpyth := Real.sin_sq_add_cos_sq θ
    push_cast
    nlinarith
  refine ⟨hpart1, hpart2, hpart3, fun θ ↦ ?_⟩
  rw [(hpart3 le_rfl θ).1]
  norm_num

private lemma jordan_one_sub_cos_bracket {α : ℝ} (hα : |α| ≤ Real.pi / 2) :
    (4 / Real.pi ^ 2) * α ^ 2 ≤ 1 - Real.cos α ∧ 1 - Real.cos α ≤ (1 / 2 : ℝ) * α ^ 2 := by
  set u : ℝ := |α| / 2
  have hu0 : 0 ≤ u := by dsimp only [u]; positivity
  have hu1 : u ≤ Real.pi / 4 := by dsimp only [u]; linarith
  have hcos_eq : 1 - Real.cos α = 2 * Real.sin u ^ 2 := by
    have h1 : Real.cos α = Real.cos (2 * u) := by
      rw [← Real.cos_abs α]; dsimp only [u]; ring_nf
    rw [h1, Real.cos_two_mul']
    linarith [Real.sin_sq_add_cos_sq u]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hsin_lb : (2 * Real.sqrt 2 / Real.pi) * u ≤ Real.sin u := by
    set c : ℝ := 2 * Real.sqrt 2 / Real.pi
    set g : ℝ → ℝ := fun t ↦ Real.sin t - c * t
    have hg0 : g 0 = 0 := by simp [g]
    have hg_end : g (Real.pi / 4) = 0 := by
      dsimp only [g, c]
      rw [Real.sin_pi_div_four]
      field_simp [hpi_ne]; ring
    by_contra hlt
    push Not at hlt
    have hgu_neg : g u < 0 := by dsimp only [g, c]; linarith
    have hu_pos : 0 < u := lt_of_le_of_ne hu0 (fun h ↦ by rw [← h] at hgu_neg; linarith)
    have hu_lt : u < Real.pi / 4 := lt_of_le_of_ne hu1 (fun h ↦ by rw [h] at hgu_neg; linarith)
    have hd : ∀ t : ℝ, HasDerivAt g (Real.cos t - c) t := fun t ↦ by
      dsimp only [g]
      have hp : HasDerivAt (fun y : ℝ ↦ c * y) c t :=
        ((hasDerivAt_id t).const_mul c).congr_deriv (by ring)
      exact (Real.hasDerivAt_sin t).sub hp
    obtain ⟨c₁, hc₁_mem, hc₁_eq⟩ := exists_hasDerivAt_eq_slope g (fun t ↦ Real.cos t - c) hu_pos
      (fun t _ ↦ (hd t).continuousAt.continuousWithinAt) (fun t _ ↦ hd t)
    obtain ⟨c₂, hc₂_mem, hc₂_eq⟩ := exists_hasDerivAt_eq_slope g (fun t ↦ Real.cos t - c) hu_lt
      (fun t _ ↦ (hd t).continuousAt.continuousWithinAt) (fun t _ ↦ hd t)
    rw [hg0, sub_zero, sub_zero] at hc₁_eq
    rw [hg_end, zero_sub] at hc₂_eq
    have hslope1 : Real.cos c₁ - c < 0 := by
      rw [hc₁_eq]; exact div_neg_of_neg_of_pos hgu_neg hu_pos
    have hslope2 : 0 < Real.cos c₂ - c := by
      rw [hc₂_eq]; exact div_pos (neg_pos.mpr hgu_neg) (sub_pos.mpr hu_lt)
    have hc1_Icc : c₁ ∈ Set.Icc 0 Real.pi :=
      ⟨le_of_lt hc₁_mem.1, le_of_lt (hc₁_mem.2.trans (hu_lt.trans (by linarith [Real.pi_pos])))⟩
    have hc2_Icc : c₂ ∈ Set.Icc 0 Real.pi :=
      ⟨le_of_lt (hu_pos.trans hc₂_mem.1),
        le_of_lt (hc₂_mem.2.trans (by linarith [Real.pi_pos]))⟩
    have hanti := Real.antitoneOn_cos hc1_Icc hc2_Icc (le_of_lt (hc₁_mem.2.trans hc₂_mem.1))
    linarith
  have hsin_nn : 0 ≤ (2 * Real.sqrt 2 / Real.pi) * u := by positivity
  have hsin_ge0 : 0 ≤ Real.sin u := le_trans hsin_nn hsin_lb
  have hsin_ub : Real.sin u ≤ u := Real.sin_le hu0
  have hsq_abs : |α| ^ 2 = α ^ 2 := sq_abs α
  rw [hcos_eq]
  refine ⟨?_, ?_⟩
  · have h1 := pow_le_pow_left₀ hsin_nn hsin_lb 2
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hval : 2 * ((2 * Real.sqrt 2 / Real.pi) * u) ^ 2 = (4 / Real.pi ^ 2) * α ^ 2 := by
      dsimp only [u]
      calc 2 * ((2 * Real.sqrt 2 / Real.pi) * (|α| / 2)) ^ 2
          = (2 * Real.sqrt 2 ^ 2 / Real.pi ^ 2) * (|α| ^ 2 / 1) := by
              field_simp [hpi_ne]
        _ = (4 / Real.pi ^ 2) * α ^ 2 := by rw [hs2, hsq_abs]; ring
    linarith
  · have h1 := pow_le_pow_left₀ hsin_ge0 hsin_ub 2
    have hval : 2 * u ^ 2 = (1 / 2 : ℝ) * α ^ 2 := by
      dsimp only [u]
      calc 2 * (|α| / 2) ^ 2 = (1 / 2 : ℝ) * |α| ^ 2 := by ring
        _ = (1 / 2 : ℝ) * α ^ 2 := by rw [hsq_abs]
    linarith

/-- Total classical Wilson `charPlaq` action deficit of spreading a `2π` Cartan center loop across
`K_tubes` disjoint `w × w` thick tubes of transverse area `A_perp`. -/
def sunTubeSpreadDeficit (n : ℕ) (β : ℝ) (A_perp K_tubes w : ℕ) : ℝ :=
  β * (A_perp : ℝ) * (K_tubes : ℝ) * (w : ℝ) ^ 2 *
    ((n : ℝ) - charPlaq (SUNGroup n) (sunFundRep n)
      (sunCartanDiag n (2 * Real.pi / ((K_tubes : ℝ) * (w : ℝ) ^ 2))))

/-- **`TTSJ1c` (`sunTubeSpreadDeficit_two_sided_bracket`).** Two-sided second-order curvature
bracket for `sunCartanDiag n θ` (`|θ| ≤ π / 2`) and `sunTubeSpreadDeficit` (`4 ≤ K_tubes * w^2`):
`O(β / w^2)` per single `w × w` tube, `O(β L^2 / (K_tubes * w^2))` across `K_tubes` parallel tubes
on `boxHalf4D L` (`A_perp = 4 L^2`), and strictly `L`-independent `[32((n-1)/n) β, 4π^2((n-1)/n) β]`
when `K_tubes * w^2 = 2 * L^2` packs the `4D` `(0, 1)` cross-section. -/
theorem sunTubeSpreadDeficit_two_sided_bracket :
    (∀ {n : ℕ} {θ : ℝ}, 1 ≤ n → |θ| ≤ Real.pi / 2 →
      (4 * ((n : ℝ) - 1) / (Real.pi ^ 2 * (n : ℝ))) * θ ^ 2 ≤
        (n : ℝ) - charPlaq (SUNGroup n) (sunFundRep n) (sunCartanDiag n θ) ∧
      (n : ℝ) - charPlaq (SUNGroup n) (sunFundRep n) (sunCartanDiag n θ) ≤
        (((n : ℝ) - 1) / (2 * (n : ℝ))) * θ ^ 2) ∧
    (∀ {n A_perp K_tubes w : ℕ} {β : ℝ}, 1 ≤ n → 0 ≤ β → 4 ≤ K_tubes * w ^ 2 →
      16 * (((n : ℝ) - 1) / (n : ℝ)) * (β * (A_perp : ℝ) / ((K_tubes : ℝ) * (w : ℝ) ^ 2)) ≤
        sunTubeSpreadDeficit n β A_perp K_tubes w ∧
      sunTubeSpreadDeficit n β A_perp K_tubes w ≤
        2 * Real.pi ^ 2 * (((n : ℝ) - 1) / (n : ℝ)) *
          (β * (A_perp : ℝ) / ((K_tubes : ℝ) * (w : ℝ) ^ 2))) ∧
    (∀ {n L K_tubes w : ℕ} {β : ℝ}, 1 ≤ n → 0 ≤ β → 2 ≤ L → K_tubes * w ^ 2 = 2 * L ^ 2 →
      32 * (((n : ℝ) - 1) / (n : ℝ)) * β ≤
        sunTubeSpreadDeficit n β (4 * L ^ 2) K_tubes w ∧
      sunTubeSpreadDeficit n β (4 * L ^ 2) K_tubes w ≤
        4 * Real.pi ^ 2 * (((n : ℝ) - 1) / (n : ℝ)) * β) := by
  have hpt : ∀ {n : ℕ} {θ : ℝ}, 1 ≤ n → |θ| ≤ Real.pi / 2 →
      (4 * ((n : ℝ) - 1) / (Real.pi ^ 2 * (n : ℝ))) * θ ^ 2 ≤
        (n : ℝ) - charPlaq (SUNGroup n) (sunFundRep n) (sunCartanDiag n θ) ∧
      (n : ℝ) - charPlaq (SUNGroup n) (sunFundRep n) (sunCartanDiag n θ) ≤
        (((n : ℝ) - 1) / (2 * (n : ℝ))) * θ ^ 2 := by
    intro n θ hn hθ
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hn1_nn : 0 ≤ (n : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
      linarith
    have hfrac1 : |(((n : ℝ) - 1) / (n : ℝ)) * θ| ≤ Real.pi / 2 := by
      rw [abs_mul, abs_of_nonneg (div_nonneg hn1_nn hn_pos.le)]
      have hle1 : ((n : ℝ) - 1) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by linarith)
      calc (((n : ℝ) - 1) / (n : ℝ)) * |θ| ≤ 1 * (Real.pi / 2) :=
            mul_le_mul hle1 hθ (abs_nonneg θ) zero_le_one
        _ = Real.pi / 2 := one_mul _
    have hfrac2 : |θ / (n : ℝ)| ≤ Real.pi / 2 := by
      rw [abs_div, abs_of_pos hn_pos]
      have hge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
      calc |θ| / (n : ℝ) ≤ |θ| / 1 :=
            div_le_div_of_nonneg_left (abs_nonneg θ) zero_lt_one hge1
        _ ≤ Real.pi / 2 := by linarith
    obtain ⟨hl1, hu1⟩ := jordan_one_sub_cos_bracket hfrac1
    obtain ⟨hl2, hu2⟩ := jordan_one_sub_cos_bracket hfrac2
    rw [(sunCartanDiag_hom_and_center_bridge.2.2.1 hn θ).1]
    have hsplit : (n : ℝ) - (Real.cos ((((n : ℝ) - 1) / (n : ℝ)) * θ) +
          ((n : ℝ) - 1) * Real.cos (θ / (n : ℝ))) =
        (1 - Real.cos ((((n : ℝ) - 1) / (n : ℝ)) * θ)) +
          ((n : ℝ) - 1) * (1 - Real.cos (θ / (n : ℝ))) := by ring
    rw [hsplit]
    have hsum_sq : ((((n : ℝ) - 1) / (n : ℝ)) * θ) ^ 2 + ((n : ℝ) - 1) * (θ / (n : ℝ)) ^ 2 =
        (((n : ℝ) - 1) / (n : ℝ)) * θ ^ 2 := by
      field_simp [hn_pos.ne']; ring
    refine ⟨?_, ?_⟩
    · have hm2 := mul_le_mul_of_nonneg_left hl2 hn1_nn
      have hcomb : (4 / Real.pi ^ 2) * (((((n : ℝ) - 1) / (n : ℝ)) * θ) ^ 2 +
            ((n : ℝ) - 1) * (θ / (n : ℝ)) ^ 2) ≤
          (1 - Real.cos ((((n : ℝ) - 1) / (n : ℝ)) * θ)) +
            ((n : ℝ) - 1) * (1 - Real.cos (θ / (n : ℝ))) := by linarith
      rw [hsum_sq] at hcomb
      have halg : (4 * ((n : ℝ) - 1) / (Real.pi ^ 2 * (n : ℝ))) * θ ^ 2 =
          (4 / Real.pi ^ 2) * ((((n : ℝ) - 1) / (n : ℝ)) * θ ^ 2) := by
        field_simp [Real.pi_pos.ne', hn_pos.ne']
      linarith
    · have hm2 := mul_le_mul_of_nonneg_left hu2 hn1_nn
      have hcomb : (1 - Real.cos ((((n : ℝ) - 1) / (n : ℝ)) * θ)) +
            ((n : ℝ) - 1) * (1 - Real.cos (θ / (n : ℝ))) ≤
          (1 / 2 : ℝ) * (((((n : ℝ) - 1) / (n : ℝ)) * θ) ^ 2 +
            ((n : ℝ) - 1) * (θ / (n : ℝ)) ^ 2) := by linarith
      rw [hsum_sq] at hcomb
      have halg : (((n : ℝ) - 1) / (2 * (n : ℝ))) * θ ^ 2 =
          (1 / 2 : ℝ) * ((((n : ℝ) - 1) / (n : ℝ)) * θ ^ 2) := by
        field_simp [hn_pos.ne']
      linarith
  have htube : ∀ {n A_perp K_tubes w : ℕ} {β : ℝ}, 1 ≤ n → 0 ≤ β → 4 ≤ K_tubes * w ^ 2 →
      16 * (((n : ℝ) - 1) / (n : ℝ)) * (β * (A_perp : ℝ) / ((K_tubes : ℝ) * (w : ℝ) ^ 2)) ≤
        sunTubeSpreadDeficit n β A_perp K_tubes w ∧
      sunTubeSpreadDeficit n β A_perp K_tubes w ≤
        2 * Real.pi ^ 2 * (((n : ℝ) - 1) / (n : ℝ)) *
          (β * (A_perp : ℝ) / ((K_tubes : ℝ) * (w : ℝ) ^ 2)) := by
    intro n A_perp K_tubes w β hn hβ hKw
    have hKw_real : (4 : ℝ) ≤ (K_tubes : ℝ) * (w : ℝ) ^ 2 := by exact_mod_cast hKw
    have hKw_pos : 0 < (K_tubes : ℝ) * (w : ℝ) ^ 2 := by linarith
    set θ : ℝ := 2 * Real.pi / ((K_tubes : ℝ) * (w : ℝ) ^ 2)
    have hθ_nn : 0 ≤ θ := by dsimp only [θ]; positivity
    have hθ_ub : |θ| ≤ Real.pi / 2 := by
      rw [abs_of_nonneg hθ_nn]
      dsimp only [θ]
      rw [div_le_div_iff₀ hKw_pos (by norm_num)]
      nlinarith [Real.pi_pos]
    obtain ⟨hl, hu⟩ := hpt hn hθ_ub
    have hpref_nn : 0 ≤ β * (A_perp : ℝ) * (K_tubes : ℝ) * (w : ℝ) ^ 2 := by positivity
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
    unfold sunTubeSpreadDeficit
    refine ⟨?_, ?_⟩
    · have hm := mul_le_mul_of_nonneg_left hl hpref_nn
      have halg : (β * (A_perp : ℝ) * (K_tubes : ℝ) * (w : ℝ) ^ 2) *
            ((4 * ((n : ℝ) - 1) / (Real.pi ^ 2 * (n : ℝ))) * θ ^ 2) =
          16 * (((n : ℝ) - 1) / (n : ℝ)) *
            (β * (A_perp : ℝ) / ((K_tubes : ℝ) * (w : ℝ) ^ 2)) := by
        dsimp only [θ]
        field_simp [hKw_pos.ne', hn_ne, hpi_ne]
        ring
      linarith
    · have hm := mul_le_mul_of_nonneg_left hu hpref_nn
      have halg : (β * (A_perp : ℝ) * (K_tubes : ℝ) * (w : ℝ) ^ 2) *
            ((((n : ℝ) - 1) / (2 * (n : ℝ))) * θ ^ 2) =
          2 * Real.pi ^ 2 * (((n : ℝ) - 1) / (n : ℝ)) *
            (β * (A_perp : ℝ) / ((K_tubes : ℝ) * (w : ℝ) ^ 2)) := by
        dsimp only [θ]
        field_simp [hKw_pos.ne', hn_ne]
      linarith
  refine ⟨hpt, htube, fun {n L K_tubes w β} hn hβ hL hpack ↦ ?_⟩
  have hKw4 : 4 ≤ K_tubes * w ^ 2 := by nlinarith
  obtain ⟨hl, hu⟩ := htube (A_perp := 4 * L ^ 2) hn hβ hKw4
  have hpack_real : (K_tubes : ℝ) * (w : ℝ) ^ 2 = 2 * (L : ℝ) ^ 2 := by exact_mod_cast hpack
  have hL_ne : (L : ℝ) ≠ 0 := by
    have : 0 < L := by omega
    exact Nat.cast_ne_zero.mpr this.ne'
  have hrat : β * ((4 * L ^ 2 : ℕ) : ℝ) / ((K_tubes : ℝ) * (w : ℝ) ^ 2) = 2 * β := by
    rw [hpack_real, div_eq_iff (mul_ne_zero two_ne_zero (pow_ne_zero 2 hL_ne))]
    push_cast; ring
  rw [hrat] at hl hu
  exact ⟨by linarith, by linarith⟩

/-! ## Section 2 (`TTSJ2`): All-`n` `SU(n)` Neutral-Sector Contraction & Twist-Leakage Budget -/

/-- `(ZMod n)^3` temporal center twists on `SUNGroup n`, placing `(sunCenterIndex n k).1` on spatial
direction `Fin.succ b` (`1` at temporal index `0`). -/
def sunTwist (n : ℕ) [NeZero n] (a : Fin 3 → ZMod n) : Fin 4 → SUNGroup n
  | 0 => 1
  | ⟨1, _⟩ => (sunCenterIndex n ⟨(a 0).val, ZMod.val_lt (a 0)⟩).1
  | ⟨2, _⟩ => (sunCenterIndex n ⟨(a 1).val, ZMod.val_lt (a 1)⟩).1
  | ⟨3, _⟩ => (sunCenterIndex n ⟨(a 2).val, ZMod.val_lt (a 2)⟩).1

private lemma sunCenterIndex_val_add (n : ℕ) [NeZero n] (x y : ZMod n) :
    (sunCenterIndex n ⟨(x + y).val, ZMod.val_lt (x + y)⟩).1 =
      (sunCenterIndex n ⟨x.val, ZMod.val_lt x⟩).1 *
        (sunCenterIndex n ⟨y.val, ZMod.val_lt y⟩).1 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  apply sun_ext
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [sunCenterIndex, sunScalarElem_val, sun_coe_mul, Matrix.mul_smul,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, sunRoot]
    rw [ZMod.val_add, ← Complex.exp_add]
    set s : ℕ := x.val + y.val
    set q : ℕ := s / n
    have hdiv : (s % n : ℕ) + n * q = s := Nat.mod_add_div s n
    have hdiv_r : ((s % n : ℕ) : ℝ) = (x.val : ℝ) + (y.val : ℝ) - (n : ℝ) * (q : ℝ) := by
      have hc : ((s % n : ℕ) : ℝ) + (n : ℝ) * (q : ℝ) = (x.val : ℝ) + (y.val : ℝ) := by
        dsimp only [s] at hdiv; exact_mod_cast hdiv
      linarith
    have harg : (((2 * Real.pi * ((s % n : ℕ) : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I) =
        (-((q : ℕ) : ℂ) * (2 * Real.pi * Complex.I)) +
          (((2 * Real.pi * (x.val : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I +
            ((2 * Real.pi * (y.val : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I) := by
      rw [hdiv_r]
      have hr : 2 * Real.pi * ((x.val : ℝ) + (y.val : ℝ) - (n : ℝ) * (q : ℝ)) / (n : ℝ) =
          -(q : ℝ) * (2 * Real.pi) +
            (2 * Real.pi * (x.val : ℝ) / (n : ℝ) + 2 * Real.pi * (y.val : ℝ) / (n : ℝ)) := by
        field_simp [hn_ne]; ring
      rw [hr]; push_cast; ring
    rw [harg, Complex.exp_add]
    have hq1 : Complex.exp (-((q : ℕ) : ℂ) * (2 * Real.pi * Complex.I)) = 1 := by
      have hz := Complex.exp_int_mul_two_pi_mul_I (-(q : ℤ))
      push_cast at hz
      exact hz
    rw [hq1, one_mul, add_comm]
  · simp [sunCenterIndex, sunScalarElem_val, Matrix.one_apply_ne hij]

/-- **`TTSJ2a` (`sunTwist_zero_add_and_mem_center`).** `sunTwist n` is a central group homomorphism
`(Fin 3 → ZMod n) → Fin 4 → Subgroup.center (SUNGroup n)` of exact twist group size `n ^ 3`. -/
theorem sunTwist_zero_add_and_mem_center (n : ℕ) [NeZero n] :
    sunTwist n 0 = 1 ∧
    (∀ a b : Fin 3 → ZMod n, sunTwist n (a + b) = sunTwist n a * sunTwist n b) ∧
    (∀ (a : Fin 3 → ZMod n) (ν : Fin 4), sunTwist n a ν ∈ Subgroup.center (SUNGroup n)) ∧
    Fintype.card (Fin 3 → ZMod n) = n ^ 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hz0 : (sunCenterIndex n ⟨(0 : ZMod n).val, ZMod.val_lt (0 : ZMod n)⟩).1 = 1 := by
      apply sun_ext
      change ((sunCenterIndex n ⟨(0 : ZMod n).val, ZMod.val_lt (0 : ZMod n)⟩).1).1.1 = 1
      simp [sunCenterIndex, sunScalarElem_val, sunRoot]
    funext ν
    fin_cases ν
    · rfl
    · exact hz0
    · exact hz0
    · exact hz0
  · intro a b
    ext ν
    fin_cases ν
    · simp [sunTwist]
    · simp [sunTwist, sunCenterIndex_val_add]
    · simp [sunTwist, sunCenterIndex_val_add]
    · simp [sunTwist, sunCenterIndex_val_add]
  · intro a ν
    fin_cases ν
    · exact Subgroup.one_mem _
    · exact (sunCenterIndex n _).2
    · exact (sunCenterIndex n _).2
    · exact (sunCenterIndex n _).2
  · simp [Fintype.card_pi, ZMod.card, pow_three]

/-- **`TTSJ2b` (`swapDefect4D_le_of_neutralDefect_and_twistRatio_floor`).** General finite-abelian
center-twist transfer (requiring NO `±1` sign hypothesis — applies to all `ℤ_n` center twists):
if every nontrivial twist `a ≠ 0` satisfies `Zt(τ a) / Z ≥ 1 - y` (`0 ≤ y < 1`) on `boxHalf4D L`,
then:
1. `1 + fluxSum(boxHalf4D L) ≤ (1 - (((Fintype.card A : ℝ) - 1) / Fintype.card A) * y)⁻¹ ≤
   (1 - y)⁻¹`;
2. `0 ≤ fluxSum(boxFull4D L)` (by even-time reflection positivity `sector_nonneg`);
3. `swapDefect4D G s β L ≤ neutralDefect - 2 * log(1 - (((|A| - 1)/|A|) * y)) ≤
   neutralDefect - 2 * log(1 - y)` independently of `|A|`. -/
theorem swapDefect4D_le_of_neutralDefect_and_twistRatio_floor
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {A : Type*} [AddCommGroup A] [Fintype A]
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    {β : ℝ} (hβ : 0 ≤ β) (L : ℕ) [NeZero L]
    (τ : A → Fin 4 → G) (hτ0 : τ 0 = 1)
    (hτadd : ∀ a b, τ (a + b) = τ a * τ b) (hτc : ∀ a ν, τ a ν ∈ Subgroup.center G)
    {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1)
    (hrat : ∀ a : A, a ≠ 0 →
      1 - y ≤ Zt G s β (boxHalf4D L) (τ a) / wilsonPartition4D G s β (boxHalf4D L)) :
    let cA := ((Fintype.card A : ℝ) - 1) / (Fintype.card A : ℝ)
    1 + fluxSum G s β (boxHalf4D L) τ ≤ (1 - cA * y)⁻¹ ∧
    0 ≤ fluxSum G s β (boxFull4D L) τ ∧
    swapDefect4D G s β L ≤
      (2 * Real.log (sector G s β (boxHalf4D L) τ 0) -
          Real.log (sector G s β (boxFull4D L) τ 0)) -
        2 * Real.log (1 - cA * y) ∧
    swapDefect4D G s β L ≤
      (2 * Real.log (sector G s β (boxHalf4D L) τ 0) -
          Real.log (sector G s β (boxFull4D L) τ 0)) -
        2 * Real.log (1 - y) := by
  classical
  intro cA
  have hcard_pos : (0 : ℝ) < (Fintype.card A : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_ge1 : (1 : ℝ) ≤ (Fintype.card A : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  have hcA_nn : 0 ≤ cA := div_nonneg (by linarith) hcard_pos.le
  have hcA_le1 : cA ≤ 1 := (div_le_one hcard_pos).mpr (by linarith)
  have hcA_y_lt1 : cA * y < 1 := by
    calc cA * y ≤ 1 * y := mul_le_mul_of_nonneg_right hcA_le1 hy0
      _ < 1 := by linarith
  have h1_cAy_pos : 0 < 1 - cA * y := by linarith
  have h1_y_pos : 0 < 1 - y := by linarith
  have hZ : 0 < wilsonPartition4D G s β (boxHalf4D L) := wilsonPartition4D_pos G hs β (boxHalf4D L)
  have hsec0_ge : (1 - cA * y) * wilsonPartition4D G s β (boxHalf4D L) ≤
      sector G s β (boxHalf4D L) τ 0 := by
    unfold sector
    simp only [AddChar.zero_apply, Complex.one_re, one_mul]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : A)), hτ0, Zt_one]
    have herase : ((Finset.univ : Finset A).erase 0).card *
          ((1 - y) * wilsonPartition4D G s β (boxHalf4D L)) ≤
        ∑ a ∈ (Finset.univ : Finset A).erase 0, Zt G s β (boxHalf4D L) (τ a) := by
      rw [← nsmul_eq_mul]
      exact Finset.card_nsmul_le_sum _ _ _ fun a ha ↦
        (le_div_iff₀ hZ).mp (hrat a (Finset.ne_of_mem_erase ha))
    have hcard_er : (((Finset.univ : Finset A).erase 0).card : ℝ) = (Fintype.card A : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ,
        Nat.cast_sub Fintype.card_pos, Nat.cast_one]
    rw [hcard_er] at herase
    have hsum_lb : wilsonPartition4D G s β (boxHalf4D L) +
          ((Fintype.card A : ℝ) - 1) * ((1 - y) * wilsonPartition4D G s β (boxHalf4D L)) ≤
        wilsonPartition4D G s β (boxHalf4D L) +
          ∑ a ∈ (Finset.univ : Finset A).erase 0, Zt G s β (boxHalf4D L) (τ a) := by linarith
    have hm := mul_le_mul_of_nonneg_left hsum_lb (inv_nonneg.mpr hcard_pos.le)
    have halg : (Fintype.card A : ℝ)⁻¹ * (wilsonPartition4D G s β (boxHalf4D L) +
          ((Fintype.card A : ℝ) - 1) * ((1 - y) * wilsonPartition4D G s β (boxHalf4D L))) =
        (1 - cA * y) * wilsonPartition4D G s β (boxHalf4D L) := by
      dsimp only [cA]
      field_simp [hcard_pos.ne']
      ring
    linarith
  have hs0_pos : 0 < sector G s β (boxHalf4D L) τ 0 := sector_zero_pos G hs β (boxHalf4D L) τ
  have hflux_half : 1 + fluxSum G s β (boxHalf4D L) τ ≤ (1 - cA * y)⁻¹ := by
    have hZ_eq := wilsonPartition4D_eq_sector_mul G hs β (boxHalf4D L) τ hτ0
    rw [le_inv_comm₀ (one_add_fluxSum_pos G hs β (boxHalf4D L) τ hτ0) h1_cAy_pos]
    rw [inv_eq_one_div, le_div_iff₀ (one_add_fluxSum_pos G hs β (boxHalf4D L) τ hτ0)]
    nlinarith [hZ_eq, hsec0_ge]
  have hflux_full : 0 ≤ fluxSum G s β (boxFull4D L) τ := by
    have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
    have hN0 : boxFull4D L 0 = 2 * L := by simp [boxFull4D]
    unfold fluxSum
    refine Finset.sum_nonneg fun ψ _ ↦ div_nonneg ?_ (sector_zero_pos G hs β _ τ).le
    exact sector_nonneg G hN0 hL hs hs_conj hs_inv β τ hτadd hτc ψ
  have hlog_half : Real.log (1 + fluxSum G s β (boxHalf4D L) τ) ≤ -Real.log (1 - cA * y) := by
    have h1 := Real.log_le_log (one_add_fluxSum_pos G hs β (boxHalf4D L) τ hτ0) hflux_half
    rwa [Real.log_inv] at h1
  have hlog_full : 0 ≤ Real.log (1 + fluxSum G s β (boxFull4D L) τ) :=
    Real.log_nonneg (by linarith)
  have hsplit := swapDefect4D_eq_neutral_add_flux G hs hβ L τ hτ0
  have hb1 : swapDefect4D G s β L ≤
      (2 * Real.log (sector G s β (boxHalf4D L) τ 0) -
          Real.log (sector G s β (boxFull4D L) τ 0)) -
        2 * Real.log (1 - cA * y) := by linarith
  have hlog_mono : Real.log (1 - y) ≤ Real.log (1 - cA * y) :=
    Real.log_le_log h1_y_pos (by nlinarith)
  exact ⟨hflux_half, hflux_full, hb1, by linarith⟩

private lemma F_4d_sharp_le_of_le_rat {A b u1 u2 u3 u4 : ℝ}
    (hA0 : 0 ≤ A) (hAb : A ≤ b)
    (hb_ub : b ≤ 2 / 5) (hu1 : SwapDefectChain.B_rat_ub b ≤ u1)
    (hq2_ub : 2 * b + u1 ≤ 2 / 5) (hu2 : SwapDefectChain.B_rat_ub (2 * b + u1) ≤ u2)
    (hq1_ub : 2 * (2 * b + u1) + (2 * u1 + u2) ≤ 2 / 5)
    (hu3 : SwapDefectChain.B_rat_ub (2 * (2 * b + u1) + (2 * u1 + u2)) ≤ u3)
    (hq0_ub : 2 * (2 * (2 * b + u1) + (2 * u1 + u2)) + (2 * (2 * u1 + u2) + u3) ≤ 2 / 5)
    (hu4 : SwapDefectChain.B_rat_ub
      (2 * (2 * (2 * b + u1) + (2 * u1 + u2)) + (2 * (2 * u1 + u2) + u3)) ≤ u4) :
    SwapDefectChain.q0_4d A ≤ 2 / 5 ∧
    SwapDefectChain.q0_4d A ≤ Real.log 2 ∧
    SwapDefectSpine.F_4d_sharp A ≤ 2 * (2 * (2 * u1 + u2) + u3) + u4 := by
  have hb_step : ∀ {x r u : ℝ}, 0 ≤ x → x ≤ r → r ≤ 2 / 5 →
      SwapDefectChain.B_rat_ub r ≤ u → SwapDefectSpine.B_sharp x ≤ u := by
    intro x r u hx0 hxr hr25 hru
    have hr_log2 : r ≤ Real.log 2 := le_trans hr25 SwapDefectChain.two_fifths_lt_log_two.le
    exact le_trans (SwapDefectSpine.B_sharp_mono hx0 hxr hr_log2)
      (le_trans (SwapDefectChain.B_sharp_le_B_rat_ub (le_trans hx0 hxr) hr25) hru)
  have h1 : SwapDefectSpine.B_sharp A ≤ u1 := hb_step hA0 hAb hb_ub hu1
  have hq2_nn : 0 ≤ SwapDefectChain.q2_2d A := by
    unfold SwapDefectChain.q2_2d; linarith [SwapDefectSpine.B_sharp_nonneg A]
  have hq2 : SwapDefectChain.q2_2d A ≤ 2 * b + u1 := by
    unfold SwapDefectChain.q2_2d; linarith
  have h2 : SwapDefectSpine.B_sharp (SwapDefectChain.q2_2d A) ≤ u2 :=
    hb_step hq2_nn hq2 hq2_ub hu2
  set c1 := 2 * u1 + u2
  have hc1 : SwapDefectChain.F_2d_sharp A ≤ c1 := by
    unfold SwapDefectChain.F_2d_sharp; linarith
  have hq1_nn : 0 ≤ SwapDefectChain.q1_3d A := by
    unfold SwapDefectChain.q1_3d SwapDefectChain.F_2d_sharp
    linarith [hq2_nn, SwapDefectSpine.B_sharp_nonneg A,
      SwapDefectSpine.B_sharp_nonneg (SwapDefectChain.q2_2d A)]
  have hq1 : SwapDefectChain.q1_3d A ≤ 2 * (2 * b + u1) + c1 := by
    unfold SwapDefectChain.q1_3d; linarith
  have h3 : SwapDefectSpine.B_sharp (SwapDefectChain.q1_3d A) ≤ u3 :=
    hb_step hq1_nn hq1 hq1_ub hu3
  set c2 := 2 * c1 + u3
  have hc2 : SwapDefectChain.F_3d_sharp A ≤ c2 := by
    unfold SwapDefectChain.F_3d_sharp; linarith
  have hq0_nn : 0 ≤ SwapDefectChain.q0_4d A := by
    unfold SwapDefectChain.q0_4d SwapDefectChain.F_3d_sharp SwapDefectChain.F_2d_sharp
    linarith [hq1_nn, SwapDefectSpine.B_sharp_nonneg A,
      SwapDefectSpine.B_sharp_nonneg (SwapDefectChain.q2_2d A),
      SwapDefectSpine.B_sharp_nonneg (SwapDefectChain.q1_3d A)]
  have hq0 : SwapDefectChain.q0_4d A ≤ 2 * (2 * (2 * b + u1) + c1) + c2 := by
    unfold SwapDefectChain.q0_4d; linarith
  have h4 : SwapDefectSpine.B_sharp (SwapDefectChain.q0_4d A) ≤ u4 :=
    hb_step hq0_nn hq0 hq0_ub hu4
  have hq0_25 : SwapDefectChain.q0_4d A ≤ 2 / 5 := le_trans hq0 hq0_ub
  refine ⟨hq0_25, le_trans hq0_25 SwapDefectChain.two_fifths_lt_log_two.le, ?_⟩
  rw [← SwapDefectChain.F_4d_sharp_eq_step]
  linarith

private lemma bar70_fourStep_to_eighty
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (N : ℕ)
    (hN70 : swapDefect4D G (charPlaq G R) β N ≤ 1 / 70) :
    swapDefect4D G (charPlaq G R) β (2 * N) ≤ 1413 / 100000 ∧
    swapDefect4D G (charPlaq G R) β (16 * N) ≤ 1 / 80 := by
  have hnn : ∀ M : ℕ, 0 ≤ swapDefect4D G (charPlaq G R) β M :=
    fun M ↦ (interfaceICrit_swapDefect4D_char G R).hA_nonneg β M
  have hs1 := F_4d_sharp_le_of_le_rat (hnn N) hN70
    (u1 := 10352 / 100000000) (u2 := 42325 / 100000000)
    (u3 := 178409 / 100000000) (u4 := 803400 / 100000000)
    (by norm_num) (by norm_num [SwapDefectChain.B_rat_ub])
    (by norm_num) (by norm_num [SwapDefectChain.B_rat_ub])
    (by norm_num) (by norm_num [SwapDefectChain.B_rat_ub])
    (by norm_num) (by norm_num [SwapDefectChain.B_rat_ub])
  have h2N : swapDefect4D G (charPlaq G R) β (2 * N) ≤ 1413 / 100000 := by
    have hd := Aperanton.Klitys.swapDefect4D_doubling_sharp G R β N hs1.2.1
    linarith [hs1.2.2]
  have hs2 := F_4d_sharp_le_of_le_rat (hnn (2 * N)) h2N
    (u1 := 10128 / 100000000) (u2 := 41400 / 100000000)
    (u3 := 174400 / 100000000) (u4 := 784500 / 100000000)
    (by norm_num) (by norm_num [SwapDefectChain.B_rat_ub])
    (by norm_num) (by norm_num [SwapDefectChain.B_rat_ub])
    (by norm_num) (by norm_num [SwapDefectChain.B_rat_ub])
    (by norm_num) (by norm_num [SwapDefectChain.B_rat_ub])
  have h4N : swapDefect4D G (charPlaq G R) β (4 * N) ≤ 1383 / 100000 := by
    have hd := Aperanton.Klitys.swapDefect4D_doubling_sharp G R β (2 * N) hs2.2.1
    have hmul4 : 2 * (2 * N) = 4 * N := by omega
    rw [hmul4] at hd
    linarith [hs2.2.2]
  have hs3 := F_4d_sharp_le_of_le_rat (hnn (4 * N)) h4N
    (u1 := 9701 / 100000000) (u2 := 39635 / 100000000)
    (u3 := 166800 / 100000000) (u4 := 748800 / 100000000)
    (by norm_num) (by norm_num [SwapDefectChain.B_rat_ub])
    (by norm_num) (by norm_num [SwapDefectChain.B_rat_ub])
    (by norm_num) (by norm_num [SwapDefectChain.B_rat_ub])
    (by norm_num) (by norm_num [SwapDefectChain.B_rat_ub])
  have h8N : swapDefect4D G (charPlaq G R) β (8 * N) ≤ 1 / 75 := by
    have hd := Aperanton.Klitys.swapDefect4D_doubling_sharp G R β (4 * N) hs3.2.1
    have hmul8 : 2 * (4 * N) = 8 * N := by omega
    rw [hmul8] at hd
    linarith [hs3.2.2]
  have h16 := Aperanton.Klitys.swapDefect4D_double_of_le_seventy_five G R β (8 * N) h8N
  have hmul16 : 2 * (8 * N) = 16 * N := by omega
  rw [hmul16] at h16
  exact ⟨h2N, h16⟩

/-- **`TTSJ2c` (`sun_neutralCold140_and_twistLeak281_contraction`).** Universal all-`n ≥ 2`
`SUNGroup n` (`SU(2)`, `SU(3)`, ..., `SU(n)`) contraction transfer: if the neutral `(ZMod n)^3`
sector satisfies `SectorCold ... 0 (1 / 140)` at `L` (`[NeZero L]`) and every nontrivial center
twist satisfies `|Zt / Z - 1| ≤ y` with `y ≤ 1 / 281`, then:
- `swapDefect4D (SUNGroup n) (sunGaugeCarrier n hn).wilsonPlaq β L ≤ 1 / 70`,
- `swapDefect4D ... β (2 * L) ≤ 1413 / 100000`,
- `swapDefect4D ... β (16 * L) ≤ 1 / 80`, and
- `∀ M ≥ 512 * L, swapDefect4D ... β M ≤ 1 / 700`. -/
theorem sun_neutralCold140_and_twistLeak281_contraction {n : ℕ} (hn : 2 ≤ n)
    {β : ℝ} (hβ : 0 ≤ β) (L : ℕ) [NeZero L] {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ 1 / 281)
    (hB : letI : NeZero n := ⟨by omega⟩
      SectorCold (secH (SUNGroup n) (sunFundRep n) β L (sunTwist n))
        (secF (SUNGroup n) (sunFundRep n) β L (sunTwist n)) 0 (1 / 140))
    (hrat : letI : NeZero n := ⟨by omega⟩
      ∀ a : Fin 3 → ZMod n, a ≠ 0 →
        |Zt (SUNGroup n) (charPlaq (SUNGroup n) (sunFundRep n)) β (boxHalf4D L) (sunTwist n a) /
            wilsonPartition4D (SUNGroup n) (charPlaq (SUNGroup n) (sunFundRep n)) β (boxHalf4D L) -
          1| ≤ y) :
    swapDefect4D (SUNGroup n) (sunGaugeCarrier n hn).wilsonPlaq β L ≤ 1 / 70 ∧
    swapDefect4D (SUNGroup n) (sunGaugeCarrier n hn).wilsonPlaq β (2 * L) ≤ 1413 / 100000 ∧
    swapDefect4D (SUNGroup n) (sunGaugeCarrier n hn).wilsonPlaq β (16 * L) ≤ 1 / 80 ∧
    (∀ M : ℕ, 512 * L ≤ M →
      swapDefect4D (SUNGroup n) (sunGaugeCarrier n hn).wilsonPlaq β M ≤ 1 / 700) := by
  classical
  let : NeZero n := ⟨by omega⟩
  obtain ⟨htw0, htw_add, htw_c, _⟩ := sunTwist_zero_add_and_mem_center n
  have hplaq_eq : (sunGaugeCarrier n hn).wilsonPlaq = charPlaq (SUNGroup n) (sunFundRep n) := rfl
  have hneut : 2 * Real.log (sector (SUNGroup n) (charPlaq (SUNGroup n) (sunFundRep n)) β
          (boxHalf4D L) (sunTwist n) 0) -
        Real.log (sector (SUNGroup n) (charPlaq (SUNGroup n) (sunFundRep n)) β
          (boxFull4D L) (sunTwist n) 0) ≤ 1 / 140 :=
    (sectorCold_zero_iff_neutral_defect_le (SUNGroup n) (sunFundRep n) β L (sunTwist n)
      (1 / 140)).mp hB
  have hfloor : ∀ a : Fin 3 → ZMod n, a ≠ 0 →
      1 - y ≤ Zt (SUNGroup n) (charPlaq (SUNGroup n) (sunFundRep n)) β (boxHalf4D L)
          (sunTwist n a) /
        wilsonPartition4D (SUNGroup n) (charPlaq (SUNGroup n) (sunFundRep n)) β (boxHalf4D L) :=
    fun a ha ↦ by linarith [(abs_le.mp (hrat a ha)).1]
  have hy1 : y < 1 := by linarith
  have htr := (swapDefect4D_le_of_neutralDefect_and_twistRatio_floor (SUNGroup n)
    (continuous_charPlaq (SUNGroup n) (sunFundRep n))
    (charPlaq_conj (SUNGroup n) (sunFundRep n))
    (charPlaq_inv (SUNGroup n) (sunFundRep n))
    hβ L (sunTwist n) htw0 htw_add htw_c hy0 hy1 hfloor).2.2.2
  have hlog280 : -2 * Real.log (1 - y) ≤ 1 / 140 := by
    have hexp := Real.add_one_le_exp (-(1 / 280 : ℝ))
    have h281 : (280 / 281 : ℝ) ≤ 1 - y := by linarith
    have hle : Real.exp (-(1 / 280 : ℝ)) ≤ 280 / 281 := by
      have h1 := Real.add_one_le_exp (1 / 280 : ℝ)
      have hprod : Real.exp (1 / 280 : ℝ) * Real.exp (-(1 / 280 : ℝ)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hpos : 0 < Real.exp (-(1 / 280 : ℝ)) := Real.exp_pos _
      nlinarith
    have hlog_le := Real.log_le_log (Real.exp_pos _) (le_trans hle h281)
    rw [Real.log_exp] at hlog_le
    linarith
  have h70 : swapDefect4D (SUNGroup n) (charPlaq (SUNGroup n) (sunFundRep n)) β L ≤ 1 / 70 := by
    linarith
  obtain ⟨h2L, h16L⟩ := bar70_fourStep_to_eighty (SUNGroup n) (sunFundRep n) β L h70
  rw [hplaq_eq]
  refine ⟨h70, h2L, h16L, fun M hM ↦ ?_⟩
  have hL_pos : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have h16_pos : 0 < 16 * L := by omega
  have h32 : 32 * (16 * L) ≤ M := by omega
  exact (carrier_far (sunGaugeCarrier n hn) β h16_pos h16L h32).2

/-- Finite-window neutral-sector + twist-leakage condition for `SUNGroup n` (`n ≥ 2`): on every
compact coupling window `[0, B]` (`B ≥ 0`) and every `β ∈ Set.Icc 0 B`, there exists a box side
`L_0 ≥ 1` where the neutral `(ZMod n)^3` sector is `1 / 140`-cold and nontrivial center-twist ratios
lie within `1 / 281` of `1`. -/
def SUNFiniteWindowNeutralTwistHyp (n : ℕ) [NeZero n] : Prop :=
  ∀ B : ℝ, 0 ≤ B → ∀ β ∈ Set.Icc 0 B, ∃ L : ℕ, ∃ hL : NeZero L,
    (letI := hL
     SectorCold (secH (SUNGroup n) (sunFundRep n) β L (sunTwist n))
       (secF (SUNGroup n) (sunFundRep n) β L (sunTwist n)) 0 (1 / 140)) ∧
    (letI := hL
     ∀ a : Fin 3 → ZMod n, a ≠ 0 →
       |Zt (SUNGroup n) (charPlaq (SUNGroup n) (sunFundRep n)) β (boxHalf4D L) (sunTwist n a) /
           wilsonPartition4D (SUNGroup n) (charPlaq (SUNGroup n) (sunFundRep n)) β (boxHalf4D L) -
         1| ≤ 1 / 281)

/-- **`TTSJ2d` (`sun_unboundedCold_of_finiteWindowNeutralTwist`).** `SUNFiniteWindowNeutralTwistHyp`
implies `UnboundedCold` and `lastColdOf → +∞` for `(SUNGroup n, sunIsCompactConnectedSimpleLieGroup
n hn)` across every `n ≥ 2`. -/
theorem sun_unboundedCold_of_finiteWindowNeutralTwist {n : ℕ} (hn : 2 ≤ n)
    (hfin : letI : NeZero n := ⟨by omega⟩; SUNFiniteWindowNeutralTwistHyp n) :
    UnboundedCold (swapDefect4D (SUNGroup n) (sunGaugeCarrier n hn).wilsonPlaq) ∧
    Tendsto (lastColdOf (SUNGroup n) (sunIsCompactConnectedSimpleLieGroup n hn)) atTop atTop := by
  let : NeZero n := ⟨by omega⟩
  have hunb : UnboundedCold (swapDefect4D (SUNGroup n) (sunGaugeCarrier n hn).wilsonPlaq) := by
    intro B
    set β := max B 0
    have hβ0 : 0 ≤ β := le_max_right B 0
    obtain ⟨L, hL_nz, hB_cold, hrat⟩ := hfin β hβ0 β ⟨hβ0, le_rfl⟩
    let : NeZero L := hL_nz
    have hL_pos : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
    have h16 := (sun_neutralCold140_and_twistLeak281_contraction hn hβ0 L
      (by norm_num : (0 : ℝ) ≤ 1 / 281) le_rfl hB_cold hrat).2.2.1
    exact ⟨β, le_max_left B 0, 16 * L, by omega, h16⟩
  exact ⟨hunb, (unboundedCold_iff_tendsto_lastColdOf (SUNGroup n)
    (sunIsCompactConnectedSimpleLieGroup n hn)).mp hunb⟩

/-! ## Section 3 (`TTSJ3`): Unconditional `ymExpect4D (SUNGroup n)` Jensen & Schur Identities -/

/-- **`TTSJ3a` (`ymExpect4D_exp_ge_exp_ymExpect4D`).** Universal `ymExpect4D` exponential Jensen
inequality (`W = 0` via `Real.add_one_le_exp`): for every compact group `G`, continuous `s` and `F`,
`exp(ymExpect4D G s β N F) ≤ ymExpect4D G s β N (fun U ↦ exp(F U))`. -/
theorem ymExpect4D_exp_ge_exp_ymExpect4D
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    {F : (Link4D N → G) → ℝ} (hF : Continuous F) :
    Real.exp (ymExpect4D G s β N F) ≤ ymExpect4D G s β N (fun U ↦ Real.exp (F U)) := by
  set c : ℝ := ymExpect4D G s β N F
  have hZ : 0 < wilsonPartition4D G s β N := wilsonPartition4D_pos G hs β N
  have hB_int : Integrable (wilsonBoltzmann4D s β) (linkHaar4D G N) :=
    integrable_continuous_linkHaar4D G (continuous_wilsonBoltzmann4D G hs β)
  have hBF_int : Integrable (fun U ↦ wilsonBoltzmann4D s β U * F U) (linkHaar4D G N) :=
    integrable_continuous_linkHaar4D G ((continuous_wilsonBoltzmann4D G hs β).mul hF)
  have hBexp_int : Integrable (fun U ↦ wilsonBoltzmann4D s β U * Real.exp (F U)) (linkHaar4D G N) :=
    integrable_continuous_linkHaar4D G
      ((continuous_wilsonBoltzmann4D G hs β).mul (Real.continuous_exp.comp hF))
  have hpt : ∀ U : Link4D N → G, Real.exp c * (1 + (F U - c)) ≤ Real.exp (F U) := fun U ↦ by
    have h1 := Real.add_one_le_exp (F U - c)
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos c).le
    have hexp_eq : Real.exp c * Real.exp (F U - c) = Real.exp (F U) := by
      rw [← Real.exp_add]; congr 1; ring
    linarith
  have hint_lhs : (∫ U, wilsonBoltzmann4D s β U * (Real.exp c * (1 + (F U - c)))
        ∂(linkHaar4D G N)) =
      Real.exp c * wilsonPartition4D G s β N := by
    have hfun : (fun U ↦ wilsonBoltzmann4D s β U * (Real.exp c * (1 + (F U - c)))) =
        fun U ↦ Real.exp c * ((1 - c) * wilsonBoltzmann4D s β U +
          wilsonBoltzmann4D s β U * F U) := by
      funext U; ring
    rw [hfun, integral_const_mul, integral_add (hB_int.const_mul (1 - c)) hBF_int,
      integral_const_mul]
    have hBF_val : (∫ U, wilsonBoltzmann4D s β U * F U ∂(linkHaar4D G N)) =
        c * wilsonPartition4D G s β N := by
      dsimp only [c]; unfold ymExpect4D; rw [div_mul_cancel₀ _ hZ.ne']
    rw [hBF_val]
    unfold wilsonPartition4D
    ring
  have hmono := integral_mono_ae
    (((hB_int.const_mul (1 - c)).add hBF_int).const_mul (Real.exp c) |>.congr
      (Filter.Eventually.of_forall fun U ↦ by simp only [Pi.add_apply]; ring))
    hBexp_int
    (Filter.Eventually.of_forall fun U ↦
      mul_le_mul_of_nonneg_left (hpt U) (wilsonBoltzmann4D_pos s β U).le)
  rw [hint_lhs] at hmono
  unfold ymExpect4D
  exact (le_div_iff₀ hZ).mpr hmono

/-- **`TTSJ3b` (`Zt_div_Z_eq_and_ge_exp_ymExpect4D_leftShift`).** For every compact group `G`,
continuous `s`, `β : ℝ`, lattice `N`, twist `z : Fin 4 → G`, and trial link configuration
`Ω : Link4D N → G`, `Zt / wilsonPartition4D` equals the `ymExpect4D` expectation of the shifted
action difference `exp(β ∑_p (s(z_p * hol(Ω * U, p)) - s(hol(U, p))))` and is bounded below via
Jensen by `exp(β ∑_p (ymExpect4D[s(z_p * hol(Ω * U, p))] - ymExpect4D[s(hol(U, p))]))`. -/
theorem Zt_div_Z_eq_and_ge_exp_ymExpect4D_leftShift
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (z : Fin 4 → G) (Ω : Link4D N → G) :
    let ΔS : (Link4D N → G) → ℝ := fun U ↦
      β * ∑ p : Plaquette4D N,
        (s (timeTwist 0 z p * plaquetteHolonomy4D (Ω * U) p) - s (plaquetteHolonomy4D U p))
    Zt G s β N z / wilsonPartition4D G s β N = ymExpect4D G s β N (fun U ↦ Real.exp (ΔS U)) ∧
    Real.exp (β * ∑ p : Plaquette4D N,
        (ymExpect4D G s β N (fun U ↦ s (timeTwist 0 z p * plaquetteHolonomy4D (Ω * U) p)) -
          ymExpect4D G s β N (fun U ↦ s (plaquetteHolonomy4D U p)))) ≤
      Zt G s β N z / wilsonPartition4D G s β N := by
  intro ΔS
  have hZ : 0 < wilsonPartition4D G s β N := wilsonPartition4D_pos G hs β N
  have hmul_cont : Continuous (fun U : Link4D N → G ↦ Ω * U) :=
    continuous_pi fun e ↦ continuous_const.mul (continuous_apply e)
  have hterm_cont : ∀ p : Plaquette4D N, Continuous (fun U : Link4D N → G ↦
      s (timeTwist 0 z p * plaquetteHolonomy4D (Ω * U) p) - s (plaquetteHolonomy4D U p)) :=
    fun p ↦ (hs.comp (continuous_const.mul
      ((continuous_plaquetteHolonomy4D G p).comp hmul_cont))).sub
      (hs.comp (continuous_plaquetteHolonomy4D G p))
  have hΔS_cont : Continuous ΔS :=
    continuous_const.mul (continuous_finsetSum _ fun p _ ↦ hterm_cont p)
  have heq : Zt G s β N z / wilsonPartition4D G s β N =
      ymExpect4D G s β N (fun U ↦ Real.exp (ΔS U)) := by
    have hnum : twPartition G s β N (timeTwist 0 z) =
        ∫ U : Link4D N → G, wilsonBoltzmann4D s β U * Real.exp (ΔS U) ∂(linkHaar4D G N) := by
      unfold twPartition
      have hmp := measurePreserving_link_mul G (N := N) Ω
      have hmap := integral_map (μ := linkHaar4D G N) hmp.measurable.aemeasurable
        (f := fun U : Link4D N → G ↦ twBoltzmann s β (timeTwist 0 z) U)
        (by rw [hmp.map_eq]; exact (continuous_twBoltzmann G hs β _).aestronglyMeasurable)
      rw [hmp.map_eq] at hmap
      rw [hmap]
      refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
      dsimp only [ΔS]
      unfold twBoltzmann wilsonBoltzmann4D wilsonAction4D
      rw [← Real.exp_add]
      congr 1
      rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl fun p _ ↦ by ring
    unfold ymExpect4D Zt
    rw [hnum]
  refine ⟨heq, ?_⟩
  rw [heq]
  have hlin : ymExpect4D G s β N ΔS =
      β * ∑ p : Plaquette4D N,
        (ymExpect4D G s β N (fun U ↦ s (timeTwist 0 z p * plaquetteHolonomy4D (Ω * U) p)) -
          ymExpect4D G s β N (fun U ↦ s (plaquetteHolonomy4D U p))) := by
    dsimp only [ΔS]
    rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul,
      Aperanton.Peristrophe.ymExpect4D_sum hs β Finset.univ _ (fun p _ ↦ hterm_cont p)]
    congr 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hsub_fn : (fun U : Link4D N → G ↦
          s (timeTwist 0 z p * plaquetteHolonomy4D (Ω * U) p) - s (plaquetteHolonomy4D U p)) =
        fun U ↦ 1 * s (timeTwist 0 z p * plaquetteHolonomy4D (Ω * U) p) +
          (-1) * s (plaquetteHolonomy4D U p) := by
      funext U; ring
    have hc1 : Continuous (fun U : Link4D N → G ↦
        s (timeTwist 0 z p * plaquetteHolonomy4D (Ω * U) p)) :=
      hs.comp (continuous_const.mul ((continuous_plaquetteHolonomy4D G p).comp hmul_cont))
    have hc2 : Continuous (fun U : Link4D N → G ↦ s (plaquetteHolonomy4D U p)) :=
      hs.comp (continuous_plaquetteHolonomy4D G p)
    have h2 := ymExpect4D_linear_comb G (N := N) hs β (Finset.univ : Finset (Fin 2))
      ![1, -1] ![fun U ↦ s (timeTwist 0 z p * plaquetteHolonomy4D (Ω * U) p),
        fun U ↦ s (plaquetteHolonomy4D U p)]
      (fun i _ ↦ by fin_cases i <;> [exact hc1; exact hc2])
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul,
      neg_one_mul] at h2
    have hfun2 : (fun U : Link4D N → G ↦
          s (timeTwist 0 z p * plaquetteHolonomy4D (Ω * U) p) + -s (plaquetteHolonomy4D U p)) =
        fun U ↦ s (timeTwist 0 z p * plaquetteHolonomy4D (Ω * U) p) -
          s (plaquetteHolonomy4D U p) := by
      funext U; ring
    rw [← hfun2, h2]
    ring
  rw [← hlin]
  exact ymExpect4D_exp_ge_exp_ymExpect4D G hs β N hΔS_cont

private lemma mapMatrix_conj_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    (starRingEnd ℂ).mapMatrix (A * B) =
      (starRingEnd ℂ).mapMatrix A * (starRingEnd ℂ).mapMatrix B := by
  ext i j
  simp [RingHom.mapMatrix_apply, Matrix.mul_apply]

/-- Continuous involutive charge-conjugation automorphism `g ↦ conj(g)` on `SUNGroup n`. -/
def sunConj (n : ℕ) : SUNGroup n ≃* SUNGroup n where
  toFun g :=
    ⟨⟨(starRingEnd ℂ).mapMatrix g.1.1, by
        rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
        have hconj : ((starRingEnd ℂ).mapMatrix g.1.1)ᴴ = (starRingEnd ℂ).mapMatrix (g.1.1)ᴴ := by
          ext i j; simp [RingHom.mapMatrix_apply, Matrix.conjTranspose_apply]
        rw [hconj, ← mapMatrix_conj_mul, sun_mul_conjTranspose g, map_one]⟩,
      by
        change ((starRingEnd ℂ).mapMatrix g.1.1).det = 1
        rw [← RingHom.map_det, sun_det g, map_one]⟩
  invFun g :=
    ⟨⟨(starRingEnd ℂ).mapMatrix g.1.1, by
        rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
        have hconj : ((starRingEnd ℂ).mapMatrix g.1.1)ᴴ = (starRingEnd ℂ).mapMatrix (g.1.1)ᴴ := by
          ext i j; simp [RingHom.mapMatrix_apply, Matrix.conjTranspose_apply]
        rw [hconj, ← mapMatrix_conj_mul, sun_mul_conjTranspose g, map_one]⟩,
      by
        change ((starRingEnd ℂ).mapMatrix g.1.1).det = 1
        rw [← RingHom.map_det, sun_det g, map_one]⟩
  left_inv g := by
    apply sun_ext; ext i j; simp [RingHom.mapMatrix_apply]
  right_inv g := by
    apply sun_ext; ext i j; simp [RingHom.mapMatrix_apply]
  map_mul' g h := by
    apply sun_ext; exact mapMatrix_conj_mul g.1.1 h.1.1

private lemma continuous_sunConj (n : ℕ) : Continuous (sunConj n) := by
  have hind : Topology.IsInducing (fun g : SUNGroup n ↦ (g.1.1 : Matrix (Fin n) (Fin n) ℂ)) :=
    Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal
  rw [hind.continuous_iff]
  refine continuous_matrix fun i j ↦ ?_
  simp only [Function.comp_def, sunConj, MulEquiv.coe_mk, Equiv.coe_fn_mk, RingHom.mapMatrix_apply,
    Matrix.map_apply]
  have hrow : Continuous (fun g : SUNGroup n ↦ (g.1.1 : Fin n → Fin n → ℂ) i) :=
    (continuous_apply i).comp hind.continuous
  exact Complex.continuous_conj.comp ((continuous_apply j).comp hrow)

private lemma probHaar_sunConj (n : ℕ) :
    Measure.map (sunConj n) (probHaar (SUNGroup n)) = probHaar (SUNGroup n) := by
  set μC : Measure (SUNGroup n) := Measure.map (sunConj n) (probHaar (SUNGroup n))
  have hmC : Measurable (sunConj n : SUNGroup n → SUNGroup n) := (continuous_sunConj n).measurable
  have hprobC : IsProbabilityMeasure μC :=
    ⟨by rw [Measure.map_apply hmC MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hleftC : Measure.IsMulLeftInvariant μC := ⟨fun a ↦ by
    dsimp only [μC]
    rw [Measure.map_map (measurable_const_mul a) hmC]
    have hcomm : (fun x : SUNGroup n ↦ a * x) ∘ (sunConj n) =
        (sunConj n) ∘ (fun g : SUNGroup n ↦ (sunConj n).symm a * g) := by
      ext g
      simp only [Function.comp_apply, map_mul, MulEquiv.apply_symm_apply]
    rw [hcomm, ← Measure.map_map hmC (measurable_const_mul _),
      probHaar_mul_left (SUNGroup n) _]⟩
  exact @eq_probHaar_of_isMulLeftInvariant_prob (SUNGroup n) _ _ _ _ _ _ μC hleftC hprobC

private def sunConjLinkHomeo (n : ℕ) (N : Fin 4 → ℕ) :
    (Link4D N → SUNGroup n) ≃ₜ (Link4D N → SUNGroup n) where
  toFun U e := sunConj n (U e)
  invFun U e := (sunConj n).symm (U e)
  left_inv U := by funext e; exact (sunConj n).symm_apply_apply (U e)
  right_inv U := by funext e; exact (sunConj n).apply_symm_apply (U e)
  continuous_toFun := continuous_pi fun e ↦ (continuous_sunConj n).comp (continuous_apply e)
  continuous_invFun := continuous_pi fun e ↦
    ((continuous_sunConj n).comp (continuous_apply e))

@[simp] private lemma sunConjLinkHomeo_apply (n : ℕ) (N : Fin 4 → ℕ)
    (U : Link4D N → SUNGroup n) (e : Link4D N) :
    sunConjLinkHomeo n N U e = sunConj n (U e) := rfl

private lemma measurePreserving_sunConjLink (n : ℕ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    MeasurePreserving (sunConjLinkHomeo n N)
      (linkHaar4D (SUNGroup n) N) (linkHaar4D (SUNGroup n) N) := by
  have hmeas : Measurable (sunConjLinkHomeo n N) := (sunConjLinkHomeo n N).continuous.measurable
  refine ⟨hmeas, ?_⟩
  unfold linkHaar4D
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : (sunConjLinkHomeo n N) ⁻¹' (Set.univ.pi s) =
      Set.univ.pi (fun e : Link4D N ↦ (sunConj n) ⁻¹' (s e)) := by
    ext U; simp
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  have hmp_e : MeasurePreserving (sunConj n) (probHaar (SUNGroup n)) (probHaar (SUNGroup n)) :=
    ⟨(continuous_sunConj n).measurable, probHaar_sunConj n⟩
  exact hmp_e.measure_preimage (hs e).nullMeasurableSet

private lemma plaq_sheet_ite_split {N : Fin 4 → ℕ} (c f₀ f₁ f₂ : ℝ) (p : Plaquette4D N) :
    (if p.2.1.1 = 0 ∧ p.1 0 = 0 ∧ p.1 p.2.1.2 = 0 then
        c * (if p.2.1.2 = 1 then f₀ else if p.2.1.2 = 2 then f₁ else f₂)
      else 0) =
      (if p.2.1.1 = 0 ∧ p.2.1.2 = 1 ∧ p.1 0 = 0 ∧ p.1 1 = 0 then c * f₀ else 0) +
      (if p.2.1.1 = 0 ∧ p.2.1.2 = 2 ∧ p.1 0 = 0 ∧ p.1 2 = 0 then c * f₁ else 0) +
      (if p.2.1.1 = 0 ∧ p.2.1.2 = 3 ∧ p.1 0 = 0 ∧ p.1 3 = 0 then c * f₂ else 0) := by
  rcases p with ⟨x, ⟨⟨μ, ν⟩, hμν⟩⟩
  dsimp only at hμν ⊢
  fin_cases μ
  · fin_cases ν
    · exact absurd hμν (by decide)
    · by_cases hx0 : x 0 = 0
      · by_cases hx1 : x 1 = 0 <;> simp [hx0, hx1]
      · simp [hx0]
    · by_cases hx0 : x 0 = 0
      · by_cases hx2 : x 2 = 0 <;> simp [hx0, hx2]
      · simp [hx0]
    · by_cases hx0 : x 0 = 0
      · by_cases hx3 : x 3 = 0 <;> simp [hx0, hx3]
      · simp [hx0]
  · simp
  · simp
  · simp

/-- **`TTSJ3c` (`sun_ymExpect4D_im_char_eq_zero_and_Zt_jensen_floor`).** Unconditional `SUNGroup n`
(`n ≥ 2`) charge-conjugation & center-twist Jensen theorem on any finite 4D torus `N`:
1. `ymExpect4D (SUNGroup n) ... (fun U ↦ ((sunFundRep n).char (plaquetteHolonomy4D U p)).im) = 0`
   at every `β : ℝ` and every plaquette `p : Plaquette4D N`;
2. For every `a : Fin 3 → ZMod n` and `0 ≤ β`, `Zt / Z` satisfies the exact unconditional Jensen
   lower bound `exp(-β * n * ∑_{b : Fin 3} (1 - cos(2π (a b).val / n)) * (∏_μ N_μ / (N 0 *
   N b.succ))) ≤ Zt / Z` (attaining `= 1` at `β = 0`). -/
theorem sun_ymExpect4D_im_char_eq_zero_and_Zt_jensen_floor {n : ℕ} (hn : 2 ≤ n) :
    (∀ (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (p : Plaquette4D N),
      ymExpect4D (SUNGroup n) (charPlaq (SUNGroup n) (sunFundRep n)) β N
        (fun U ↦ ((sunFundRep n).char (plaquetteHolonomy4D U p)).im) = 0) ∧
    (∀ {β : ℝ}, 0 ≤ β → ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)],
      letI : NeZero n := ⟨by omega⟩
      ∀ a : Fin 3 → ZMod n,
        Real.exp (-β * (n : ℝ) * ∑ b : Fin 3,
            (1 - Real.cos (2 * Real.pi * ((a b).val : ℝ) / (n : ℝ))) *
              ((∏ μ : Fin 4, (N μ : ℝ)) / ((N 0 : ℝ) * (N (Fin.succ b) : ℝ)))) ≤
          Zt (SUNGroup n) (charPlaq (SUNGroup n) (sunFundRep n)) β N (sunTwist n a) /
            wilsonPartition4D (SUNGroup n) (charPlaq (SUNGroup n) (sunFundRep n)) β N) := by
  have hs_cont : Continuous (charPlaq (SUNGroup n) (sunFundRep n)) :=
    continuous_charPlaq (SUNGroup n) (sunFundRep n)
  have hchar_conj : ∀ g : SUNGroup n,
      (sunFundRep n).char (sunConj n g) = conj ((sunFundRep n).char g) := by
    intro g
    unfold ContUnitaryRep.char sunFundRep sunConj
    simp [Matrix.trace, Matrix.diag, RingHom.mapMatrix_apply, map_sum]
  have hhol_conj : ∀ {N : Fin 4 → ℕ} (U : Link4D N → SUNGroup n) (p : Plaquette4D N),
      plaquetteHolonomy4D (sunConjLinkHomeo n N U) p = sunConj n (plaquetteHolonomy4D U p) := by
    intro N U ⟨x, ⟨⟨μ, ν⟩, _⟩⟩
    unfold plaquetteHolonomy4D
    simp only [sunConjLinkHomeo_apply, map_mul, map_inv]
  have him0 : ∀ (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (p : Plaquette4D N),
      ymExpect4D (SUNGroup n) (charPlaq (SUNGroup n) (sunFundRep n)) β N
        (fun U ↦ ((sunFundRep n).char (plaquetteHolonomy4D U p)).im) = 0 := by
    intro β N _ p
    set σ := sunConjLinkHomeo n N
    have hmp := measurePreserving_sunConjLink n N
    have hboltz_σ : ∀ U : Link4D N → SUNGroup n,
        wilsonBoltzmann4D (charPlaq (SUNGroup n) (sunFundRep n)) β (σ U) =
          wilsonBoltzmann4D (charPlaq (SUNGroup n) (sunFundRep n)) β U := by
      intro U
      have hsum_eq : (∑ q : Plaquette4D N,
            charPlaq (SUNGroup n) (sunFundRep n) (plaquetteHolonomy4D (σ U) q)) =
          ∑ q : Plaquette4D N,
            charPlaq (SUNGroup n) (sunFundRep n) (plaquetteHolonomy4D U q) := by
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        unfold charPlaq
        rw [hhol_conj, hchar_conj, Complex.conj_re]
      unfold wilsonBoltzmann4D wilsonAction4D
      rw [hsum_eq]
    unfold ymExpect4D
    have hint_neg : (∫ U, wilsonBoltzmann4D (charPlaq (SUNGroup n) (sunFundRep n)) β U *
          ((sunFundRep n).char (plaquetteHolonomy4D U p)).im ∂(linkHaar4D (SUNGroup n) N)) =
        -(∫ U, wilsonBoltzmann4D (charPlaq (SUNGroup n) (sunFundRep n)) β U *
          ((sunFundRep n).char (plaquetteHolonomy4D U p)).im ∂(linkHaar4D (SUNGroup n) N)) := by
      conv_lhs => rw [← hmp.map_eq, σ.measurableEmbedding.integral_map]
      rw [← integral_neg]
      refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
      dsimp only
      rw [hboltz_σ U, hhol_conj U p, hchar_conj, Complex.conj_im, mul_neg]
    have hint0 : (∫ U, wilsonBoltzmann4D (charPlaq (SUNGroup n) (sunFundRep n)) β U *
        ((sunFundRep n).char (plaquetteHolonomy4D U p)).im ∂(linkHaar4D (SUNGroup n) N)) = 0 := by
      linarith
    rw [hint0, zero_div]
  refine ⟨him0, fun {β} hβ N _ a ↦ ?_⟩
  let : NeZero n := ⟨by omega⟩
  have hjensen := (Zt_div_Z_eq_and_ge_exp_ymExpect4D_leftShift (SUNGroup n) hs_cont β N
    (sunTwist n a) 1).2
  simp only [one_mul] at hjensen
  refine le_trans (Real.exp_le_exp.mpr ?_) hjensen
  have htw_term : ∀ p : Plaquette4D N,
      ymExpect4D (SUNGroup n) (charPlaq (SUNGroup n) (sunFundRep n)) β N
          (fun U ↦ charPlaq (SUNGroup n) (sunFundRep n)
            (timeTwist 0 (sunTwist n a) p * plaquetteHolonomy4D U p)) -
        ymExpect4D (SUNGroup n) (charPlaq (SUNGroup n) (sunFundRep n)) β N
          (fun U ↦ charPlaq (SUNGroup n) (sunFundRep n) (plaquetteHolonomy4D U p)) ≥
      if p.2.1.1 = 0 ∧ p.1 0 = 0 ∧ p.1 p.2.1.2 = 0 then
        -(n : ℝ) * (if p.2.1.2 = 1 then
            1 - Real.cos (2 * Real.pi * ((a 0).val : ℝ) / (n : ℝ))
          else if p.2.1.2 = 2 then
            1 - Real.cos (2 * Real.pi * ((a 1).val : ℝ) / (n : ℝ))
          else 1 - Real.cos (2 * Real.pi * ((a 2).val : ℝ) / (n : ℝ)))
      else 0 := by
    intro ⟨x, ⟨⟨μ, ν⟩, hμν⟩⟩
    dsimp only at hμν ⊢
    by_cases hcond : μ = 0 ∧ x 0 = 0 ∧ x ν = 0
    · rcases hcond with ⟨rfl, hx0, hxν⟩
      simp only [hx0, hxν, and_self, ↓reduceIte]
      have htw_eq : timeTwist 0 (sunTwist n a) (x, ⟨(0, ν), hμν⟩) = sunTwist n a ν := by
        rw [timeTwist_apply]; simp [hx0, hxν]
      rw [htw_eq]
      have hν_cases : ∃ b : Fin 3, ν = Fin.succ b := by
        fin_cases ν
        · exact absurd hμν (by decide)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
      obtain ⟨b, rfl⟩ := hν_cases
      set φ : ℝ := 2 * Real.pi * ((a b).val : ℝ) / (n : ℝ)
      have htwist_mat : ((sunTwist n a (Fin.succ b)).1.1 : Matrix (Fin n) (Fin n) ℂ) =
          Complex.exp ((φ : ℂ) * Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
        fin_cases b <;> rfl
      have hchar_mul : ∀ W : SUNGroup n,
          charPlaq (SUNGroup n) (sunFundRep n) (sunTwist n a (Fin.succ b) * W) =
            Real.cos φ * charPlaq (SUNGroup n) (sunFundRep n) W -
              Real.sin φ * ((sunFundRep n).char W).im := by
        intro W
        unfold charPlaq ContUnitaryRep.char sunFundRep
        change ((sunTwist n a (Fin.succ b)).1.1 * W.1.1).trace.re = _
        rw [htwist_mat, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul,
          Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      simp_rw [hchar_mul]
      have hc_re : Continuous (fun U : Link4D N → SUNGroup n ↦
          charPlaq (SUNGroup n) (sunFundRep n)
            (plaquetteHolonomy4D U (x, ⟨(0, Fin.succ b), hμν⟩))) :=
        hs_cont.comp (continuous_plaquetteHolonomy4D (SUNGroup n) _)
      have hc_im : Continuous (fun U : Link4D N → SUNGroup n ↦
          ((sunFundRep n).char (plaquetteHolonomy4D U (x, ⟨(0, Fin.succ b), hμν⟩))).im) :=
        Complex.continuous_im.comp ((sunFundRep n).continuous_char.comp
          (continuous_plaquetteHolonomy4D (SUNGroup n) _))
      have hlin := ymExpect4D_linear_comb (SUNGroup n) (N := N) hs_cont β
        (Finset.univ : Finset (Fin 2)) ![Real.cos φ, -Real.sin φ]
        ![fun U ↦ charPlaq (SUNGroup n) (sunFundRep n)
            (plaquetteHolonomy4D U (x, ⟨(0, Fin.succ b), hμν⟩)),
          fun U ↦ ((sunFundRep n).char
            (plaquetteHolonomy4D U (x, ⟨(0, Fin.succ b), hμν⟩))).im]
        (fun i _ ↦ by fin_cases i <;> [exact hc_re; exact hc_im])
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hlin
      have hsub_fn : (fun U : Link4D N → SUNGroup n ↦
            Real.cos φ * charPlaq (SUNGroup n) (sunFundRep n)
              (plaquetteHolonomy4D U (x, ⟨(0, Fin.succ b), hμν⟩)) -
              Real.sin φ * ((sunFundRep n).char
                (plaquetteHolonomy4D U (x, ⟨(0, Fin.succ b), hμν⟩))).im) =
          fun U ↦ Real.cos φ * charPlaq (SUNGroup n) (sunFundRep n)
              (plaquetteHolonomy4D U (x, ⟨(0, Fin.succ b), hμν⟩)) +
            -Real.sin φ * ((sunFundRep n).char
              (plaquetteHolonomy4D U (x, ⟨(0, Fin.succ b), hμν⟩))).im := by
        funext U; ring
      rw [hsub_fn, hlin, him0 β N (x, ⟨(0, Fin.succ b), hμν⟩), mul_zero, add_zero]
      have hexp_ub : ymExpect4D (SUNGroup n) (charPlaq (SUNGroup n) (sunFundRep n)) β N
          (fun U ↦ charPlaq (SUNGroup n) (sunFundRep n)
            (plaquetteHolonomy4D U (x, ⟨(0, Fin.succ b), hμν⟩))) ≤ (n : ℝ) := by
        have hZ : 0 < wilsonPartition4D (SUNGroup n) (charPlaq (SUNGroup n) (sunFundRep n)) β N :=
          wilsonPartition4D_pos (SUNGroup n) hs_cont β N
        unfold ymExpect4D
        rw [div_le_iff₀ hZ]
        have hconst : (n : ℝ) * wilsonPartition4D (SUNGroup n)
              (charPlaq (SUNGroup n) (sunFundRep n)) β N =
            ∫ U, wilsonBoltzmann4D (charPlaq (SUNGroup n) (sunFundRep n)) β U * (n : ℝ)
              ∂(linkHaar4D (SUNGroup n) N) := by
          unfold wilsonPartition4D; rw [mul_comm, ← integral_mul_const]
        rw [hconst]
        refine integral_mono_ae
          (integrable_continuous_linkHaar4D (SUNGroup n)
            ((continuous_wilsonBoltzmann4D (SUNGroup n) hs_cont β).mul hc_re))
          ((integrable_continuous_linkHaar4D (SUNGroup n)
            (continuous_wilsonBoltzmann4D (SUNGroup n) hs_cont β)).mul_const _)
          (Filter.Eventually.of_forall fun U ↦ mul_le_mul_of_nonneg_left
            ((abs_le.mp (abs_charPlaq_le_dim (SUNGroup n) (sunFundRep n) _)).2)
            (wilsonBoltzmann4D_pos _ β U).le)
      have h1_cos_nn : 0 ≤ 1 - Real.cos φ := by linarith [Real.cos_le_one φ]
      have hprod_le := mul_le_mul_of_nonneg_left hexp_ub h1_cos_nn
      have hbranch : (if Fin.succ b = 1 then
            1 - Real.cos (2 * Real.pi * ((a 0).val : ℝ) / (n : ℝ))
          else if Fin.succ b = 2 then
            1 - Real.cos (2 * Real.pi * ((a 1).val : ℝ) / (n : ℝ))
          else 1 - Real.cos (2 * Real.pi * ((a 2).val : ℝ) / (n : ℝ))) = 1 - Real.cos φ := by
        fin_cases b <;> simp [φ]
      rw [hbranch]
      linarith
    · simp only [hcond, ↓reduceIte]
      have htw1 : timeTwist 0 (sunTwist n a) (x, ⟨(μ, ν), hμν⟩) = 1 := by
        rw [timeTwist_apply]; simp [hcond]
      simp [htw1]
  have hsum_ge := Finset.sum_le_sum fun p (_ : p ∈ (Finset.univ : Finset (Plaquette4D N))) ↦
    htw_term p
  -- Evaluate the sum over `(x, 0, Fin.succ b)` with `x 0 = 0 ∧ x (Fin.succ b) = 0`
  have hcard_sheet : ∀ b : Fin 3,
      (((Finset.univ : Finset (Plaquette4D N)).filter
          (fun p : Plaquette4D N ↦
            p.2.1.1 = 0 ∧ p.2.1.2 = Fin.succ b ∧ p.1 0 = 0 ∧ p.1 (Fin.succ b) = 0)).card : ℝ) =
        (∏ μ : Fin 4, (N μ : ℝ)) / ((N 0 : ℝ) * (N (Fin.succ b) : ℝ)) := by
    intro b
    have hN0_ne : (N 0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (N 0))
    fin_cases b
    · have hN1_ne : (N 1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (N 1))
      let emb0 : ZMod (N 2) × ZMod (N 3) ↪ Plaquette4D N :=
        ⟨fun uv ↦ (fun μ ↦ match μ with | 0 => 0 | 1 => 0 | 2 => uv.1 | 3 => uv.2,
            ⟨(0, 1), by decide⟩),
         fun u v huv ↦ by
          have hx := congrArg Prod.fst huv
          exact Prod.ext (congrFun hx 2) (congrFun hx 3)⟩
      have hset : (Finset.univ : Finset (Plaquette4D N)).filter
            (fun p : Plaquette4D N ↦ p.2.1.1 = 0 ∧ p.2.1.2 = 1 ∧ p.1 0 = 0 ∧ p.1 1 = 0) =
          (Finset.univ : Finset (ZMod (N 2) × ZMod (N 3))).map emb0 := by
        ext ⟨x, ⟨⟨μ, ν⟩, hμν⟩⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        constructor
        · rintro ⟨rfl, rfl, hx0, hx1⟩
          refine ⟨(x 2, x 3), Prod.ext ?_ rfl⟩
          ext α; fin_cases α <;> [exact hx0.symm; exact hx1.symm; rfl; rfl]
        · rintro ⟨⟨z2, z3⟩, heq⟩
          have hx := congrArg Prod.fst heq
          have hpq := congrArg (fun q : Plaquette4D N ↦ q.2.1) heq
          exact ⟨(congrArg Prod.fst hpq).symm, (congrArg Prod.snd hpq).symm,
            (congrFun hx 0).symm, (congrFun hx 1).symm⟩
      change (((Finset.univ : Finset (Plaquette4D N)).filter
          (fun p : Plaquette4D N ↦ p.2.1.1 = 0 ∧ p.2.1.2 = 1 ∧ p.1 0 = 0 ∧ p.1 1 = 0)).card : ℝ) =
        (∏ μ : Fin 4, (N μ : ℝ)) / ((N 0 : ℝ) * (N 1 : ℝ))
      rw [hset, Finset.card_map, Finset.card_univ, Fintype.card_prod, ZMod.card, ZMod.card,
        Fin.prod_univ_four, eq_div_iff (mul_ne_zero hN0_ne hN1_ne)]
      push_cast; ring
    · have hN2_ne : (N 2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (N 2))
      let emb1 : ZMod (N 1) × ZMod (N 3) ↪ Plaquette4D N :=
        ⟨fun uv ↦ (fun μ ↦ match μ with | 0 => 0 | 1 => uv.1 | 2 => 0 | 3 => uv.2,
            ⟨(0, 2), by decide⟩),
         fun u v huv ↦ by
          have hx := congrArg Prod.fst huv
          exact Prod.ext (congrFun hx 1) (congrFun hx 3)⟩
      have hset : (Finset.univ : Finset (Plaquette4D N)).filter
            (fun p : Plaquette4D N ↦ p.2.1.1 = 0 ∧ p.2.1.2 = 2 ∧ p.1 0 = 0 ∧ p.1 2 = 0) =
          (Finset.univ : Finset (ZMod (N 1) × ZMod (N 3))).map emb1 := by
        ext ⟨x, ⟨⟨μ, ν⟩, hμν⟩⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        constructor
        · rintro ⟨rfl, rfl, hx0, hx2⟩
          refine ⟨(x 1, x 3), Prod.ext ?_ rfl⟩
          ext α; fin_cases α <;> [exact hx0.symm; rfl; exact hx2.symm; rfl]
        · rintro ⟨⟨z1, z3⟩, heq⟩
          have hx := congrArg Prod.fst heq
          have hpq := congrArg (fun q : Plaquette4D N ↦ q.2.1) heq
          exact ⟨(congrArg Prod.fst hpq).symm, (congrArg Prod.snd hpq).symm,
            (congrFun hx 0).symm, (congrFun hx 2).symm⟩
      change (((Finset.univ : Finset (Plaquette4D N)).filter
          (fun p : Plaquette4D N ↦ p.2.1.1 = 0 ∧ p.2.1.2 = 2 ∧ p.1 0 = 0 ∧ p.1 2 = 0)).card : ℝ) =
        (∏ μ : Fin 4, (N μ : ℝ)) / ((N 0 : ℝ) * (N 2 : ℝ))
      rw [hset, Finset.card_map, Finset.card_univ, Fintype.card_prod, ZMod.card, ZMod.card,
        Fin.prod_univ_four, eq_div_iff (mul_ne_zero hN0_ne hN2_ne)]
      push_cast; ring
    · have hN3_ne : (N 3 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (N 3))
      let emb2 : ZMod (N 1) × ZMod (N 2) ↪ Plaquette4D N :=
        ⟨fun uv ↦ (fun μ ↦ match μ with | 0 => 0 | 1 => uv.1 | 2 => uv.2 | 3 => 0,
            ⟨(0, 3), by decide⟩),
         fun u v huv ↦ by
          have hx := congrArg Prod.fst huv
          exact Prod.ext (congrFun hx 1) (congrFun hx 2)⟩
      have hset : (Finset.univ : Finset (Plaquette4D N)).filter
            (fun p : Plaquette4D N ↦ p.2.1.1 = 0 ∧ p.2.1.2 = 3 ∧ p.1 0 = 0 ∧ p.1 3 = 0) =
          (Finset.univ : Finset (ZMod (N 1) × ZMod (N 2))).map emb2 := by
        ext ⟨x, ⟨⟨μ, ν⟩, hμν⟩⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        constructor
        · rintro ⟨rfl, rfl, hx0, hx3⟩
          refine ⟨(x 1, x 2), Prod.ext ?_ rfl⟩
          ext α; fin_cases α <;> [exact hx0.symm; rfl; rfl; exact hx3.symm]
        · rintro ⟨⟨z1, z2⟩, heq⟩
          have hx := congrArg Prod.fst heq
          have hpq := congrArg (fun q : Plaquette4D N ↦ q.2.1) heq
          exact ⟨(congrArg Prod.fst hpq).symm, (congrArg Prod.snd hpq).symm,
            (congrFun hx 0).symm, (congrFun hx 3).symm⟩
      change (((Finset.univ : Finset (Plaquette4D N)).filter
          (fun p : Plaquette4D N ↦ p.2.1.1 = 0 ∧ p.2.1.2 = 3 ∧ p.1 0 = 0 ∧ p.1 3 = 0)).card : ℝ) =
        (∏ μ : Fin 4, (N μ : ℝ)) / ((N 0 : ℝ) * (N 3 : ℝ))
      rw [hset, Finset.card_map, Finset.card_univ, Fintype.card_prod, ZMod.card, ZMod.card,
        Fin.prod_univ_four, eq_div_iff (mul_ne_zero hN0_ne hN3_ne)]
      push_cast; ring
  have hsum_eval : (∑ p : Plaquette4D N,
        if p.2.1.1 = 0 ∧ p.1 0 = 0 ∧ p.1 p.2.1.2 = 0 then
          -(n : ℝ) * (if p.2.1.2 = 1 then
              1 - Real.cos (2 * Real.pi * ((a 0).val : ℝ) / (n : ℝ))
            else if p.2.1.2 = 2 then
              1 - Real.cos (2 * Real.pi * ((a 1).val : ℝ) / (n : ℝ))
            else 1 - Real.cos (2 * Real.pi * ((a 2).val : ℝ) / (n : ℝ)))
        else 0) =
      -(n : ℝ) * ∑ b : Fin 3,
        (1 - Real.cos (2 * Real.pi * ((a b).val : ℝ) / (n : ℝ))) *
          ((∏ μ : Fin 4, (N μ : ℝ)) / ((N 0 : ℝ) * (N (Fin.succ b) : ℝ))) := by
    have hc0 : (((Finset.univ : Finset (Plaquette4D N)).filter
          (fun p : Plaquette4D N ↦ p.2.1.1 = 0 ∧ p.2.1.2 = 1 ∧ p.1 0 = 0 ∧ p.1 1 = 0)).card : ℝ) =
        (∏ μ : Fin 4, (N μ : ℝ)) / ((N 0 : ℝ) * (N (Fin.succ 0) : ℝ)) := hcard_sheet 0
    have hc1 : (((Finset.univ : Finset (Plaquette4D N)).filter
          (fun p : Plaquette4D N ↦ p.2.1.1 = 0 ∧ p.2.1.2 = 2 ∧ p.1 0 = 0 ∧ p.1 2 = 0)).card : ℝ) =
        (∏ μ : Fin 4, (N μ : ℝ)) / ((N 0 : ℝ) * (N (Fin.succ 1) : ℝ)) := hcard_sheet 1
    have hc2 : (((Finset.univ : Finset (Plaquette4D N)).filter
          (fun p : Plaquette4D N ↦ p.2.1.1 = 0 ∧ p.2.1.2 = 3 ∧ p.1 0 = 0 ∧ p.1 3 = 0)).card : ℝ) =
        (∏ μ : Fin 4, (N μ : ℝ)) / ((N 0 : ℝ) * (N (Fin.succ 2) : ℝ)) := hcard_sheet 2
    simp_rw [plaq_sheet_ite_split (-(n : ℝ))
        (1 - Real.cos (2 * Real.pi * ((a 0).val : ℝ) / (n : ℝ)))
        (1 - Real.cos (2 * Real.pi * ((a 1).val : ℝ) / (n : ℝ)))
        (1 - Real.cos (2 * Real.pi * ((a 2).val : ℝ) / (n : ℝ))),
      Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [Fin.sum_univ_three, hc0, hc1, hc2]
    ring
  rw [hsum_eval] at hsum_ge
  have hm := mul_le_mul_of_nonneg_left hsum_ge hβ
  linarith

private lemma haar_conj_char_mul
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (hd : 0 < d) (R : ContUnitaryRep G d) (hirr : R.IsSchurIrreducible) (y w : G) :
    ∫ x : G, R.char (x * y * x⁻¹ * w) ∂(probHaar G) = (R.char y / (d : ℂ)) * R.char w := by
  have hexpand : ∀ x : G, R.char (x * y * x⁻¹ * w) =
      ∑ i : Fin d, ∑ k : Fin d, (R.ρ x * R.ρ y * (R.ρ x)ᴴ) i k * (R.ρ w) k i := by
    intro x
    unfold ContUnitaryRep.char
    rw [R.ρ_mul, R.ρ_mul, R.ρ_mul, ρ_inv_eq_conjTranspose G R x]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  simp_rw [hexpand]
  rw [MeasureTheory.integral_finsetSum Finset.univ
    (f := fun i x ↦ ∑ k : Fin d, (R.ρ x * R.ρ y * (R.ρ x)ᴴ) i k * (R.ρ w) k i)
    (fun i _ ↦ integrable_finsetSum _ fun k _ ↦
      (continuous_integrable_probHaar (continuous_sandwich_entry R R (R.ρ y) i k)).mul_const _)]
  have hinner : (∑ i : Fin d, ∫ x : G,
        (∑ k : Fin d, (R.ρ x * R.ρ y * (R.ρ x)ᴴ) i k * (R.ρ w) k i) ∂(probHaar G)) =
      (haarIntertwiner R R (R.ρ y) * R.ρ w).trace := by
    change _ = ∑ i : Fin d, ∑ k : Fin d, haarIntertwiner R R (R.ρ y) i k * (R.ρ w) k i
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [MeasureTheory.integral_finsetSum Finset.univ
      (f := fun k x ↦ (R.ρ x * R.ρ y * (R.ρ x)ᴴ) i k * (R.ρ w) k i)
      (fun k _ ↦
        (continuous_integrable_probHaar
          (continuous_sandwich_entry R R (R.ρ y) i k)).mul_const _)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [MeasureTheory.integral_mul_const]
    rfl
  rw [hinner, haar_conj_intertwiner_scalar hd R hirr y,
    Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]
  rfl

private lemma char_mul_comm {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (x y : G) :
    R.char (x * y) = R.char (y * x) := by
  unfold ContUnitaryRep.char
  rw [R.ρ_mul, R.ρ_mul, Matrix.trace_mul_comm]

/-- **`TTSJ3d` (`sun_ymExpect4D_temporalCartan_plaq02_schur`).** Exact non-Abelian 2-site Schur
gauge-averaging identity on `SUNGroup n` (`n ≥ 2`, `∀ μ, 2 ≤ N μ`): under a translation-invariant
temporal Cartan link shift `Ω(y, 0) = sunCartanDiag n (φ (y 0) (y 1))` (`Ω(y, μ) = 1` for `μ ≠ 0`),
every `(0, 2)` plaquette `p = (x, ⟨(0, 2), _⟩)` satisfies the exact `ymExpect4D` factorization
`E_YM[charPlaq(hol(Ω * U, p))] = (1 - (2(n - 1)/n^2)(1 - cos(φ (x 0) (x 1)))) *
E_YM[charPlaq(hol(U, p))]` (`= 1 * E_YM[...]` iff `cos φ = 1`, i.e. central `φ ∈ 2π ℤ`). -/
theorem sun_ymExpect4D_temporalCartan_plaq02_schur {n : ℕ} (hn : 2 ≤ n)
    (β : ℝ) {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (hN2 : ∀ μ : Fin 4, 2 ≤ N μ)
    (φ : ZMod (N 0) → ZMod (N 1) → ℝ) (x : Site4D N) :
    let Ω : Link4D N → SUNGroup n := fun e ↦
      if e.2 = 0 then sunCartanDiag n (φ (e.1 0) (e.1 1)) else 1
    let p : Plaquette4D N := (x, ⟨(0, 2), by decide⟩)
    ymExpect4D (SUNGroup n) (charPlaq (SUNGroup n) (sunFundRep n)) β N
        (fun U ↦ charPlaq (SUNGroup n) (sunFundRep n) (plaquetteHolonomy4D (Ω * U) p)) =
      (1 - (2 * ((n : ℝ) - 1) / (n : ℝ) ^ 2) * (1 - Real.cos (φ (x 0) (x 1)))) *
        ymExpect4D (SUNGroup n) (charPlaq (SUNGroup n) (sunFundRep n)) β N
          (fun U ↦ charPlaq (SUNGroup n) (sunFundRep n) (plaquetteHolonomy4D U p)) := by
  classical
  intro Ω p
  set θ : ℝ := φ (x 0) (x 1)
  set D : SUNGroup n := sunCartanDiag n θ
  set s := charPlaq (SUNGroup n) (sunFundRep n)
  have hs_cont : Continuous s := continuous_charPlaq (SUNGroup n) (sunFundRep n)
  have hs_conj := charPlaq_conj (SUNGroup n) (sunFundRep n)
  have hirr := (sunFundRep_isSubspaceIrreducible hn).toIsSchurIrreducible
  have hn_pos : 0 < n := by omega
  set v₁ : Site4D N := shiftSite4D x 0
  set v₂ : Site4D N := shiftSite4D v₁ 2
  set v₃ : Site4D N := shiftSite4D x 2
  have h1_ne_0 : (1 : ZMod (N 0)) ≠ 0 := by
    have : Fact (1 < N 0) := ⟨by have := hN2 0; omega⟩
    exact one_ne_zero
  have h1_ne_2 : (1 : ZMod (N 2)) ≠ 0 := by
    have : Fact (1 < N 2) := ⟨by have := hN2 2; omega⟩
    exact one_ne_zero
  have hv3_ne_x : v₃ ≠ x := fun h ↦ by
    have h2 := congrFun h 2
    simp only [v₃, shiftSite4D, Function.update_self, add_eq_left] at h2
    exact h1_ne_2 h2
  have hv1_ne_x : v₁ ≠ x := fun h ↦ by
    have h0 := congrFun h 0
    simp only [v₁, shiftSite4D, Function.update_self, add_eq_left] at h0
    exact h1_ne_0 h0
  have hv1_ne_v3 : v₁ ≠ v₃ := fun h ↦ by
    have h0 := congrFun h 0
    simp only [v₁, v₃, shiftSite4D, Function.update_self,
      Function.update_of_ne (by decide : (0 : Fin 4) ≠ 2), add_eq_left] at h0
    exact h1_ne_0 h0
  have hv2_ne_x : v₂ ≠ x := fun h ↦ by
    have h0 := congrFun h 0
    simp only [v₂, v₁, shiftSite4D, Function.update_of_ne (by decide : (0 : Fin 4) ≠ 2),
      Function.update_self, add_eq_left] at h0
    exact h1_ne_0 h0
  have hv2_ne_v3 : v₂ ≠ v₃ := fun h ↦ by
    have h0 := congrFun h 0
    simp only [v₂, v₁, v₃, shiftSite4D, Function.update_of_ne (by decide : (0 : Fin 4) ≠ 2),
      Function.update_self, add_eq_left] at h0
    exact h1_ne_0 h0
  let gSite (a c : SUNGroup n) : Site4D N → SUNGroup n := fun y ↦
    if y = x then a⁻¹ else if y = v₃ then c⁻¹ else 1
  have hhol_g : ∀ (a c : SUNGroup n) (U : Link4D N → SUNGroup n),
      s (plaquetteHolonomy4D (Ω * gaugeTransform4D (gSite a c) U) p) =
        ((sunFundRep n).char
          (a * D * a⁻¹ *
            (U (x, 0) * U (v₁, 2) * (U (v₃, 0))⁻¹ * (c * D⁻¹ * c⁻¹) * (U (x, 2))⁻¹))).re := by
    intro a c U
    have hΩ1 : Ω (x, 0) = D := rfl
    have hΩ2 : Ω (v₁, 2) = 1 := by simp [Ω]
    have hΩ3 : Ω (v₃, 0) = D := by
      dsimp only [Ω, v₃, D, θ]
      simp [shiftSite4D]
    have hΩ4 : Ω (x, 2) = 1 := by simp [Ω]
    have hg_x : gSite a c x = a⁻¹ := by simp [gSite]
    have hg_v3 : gSite a c v₃ = c⁻¹ := by simp [gSite, hv3_ne_x]
    have hg_v1 : gSite a c v₁ = 1 := by simp [gSite, hv1_ne_x, hv1_ne_v3]
    have hg_v2 : gSite a c v₂ = 1 := by simp [gSite, hv2_ne_x, hv2_ne_v3]
    have hv3_2 : shiftSite4D v₃ 0 = v₂ := by
      dsimp only [v₂, v₁, v₃]; exact shiftSite4D_comm x (by decide : (2 : Fin 4) ≠ 0)
    have hprod : plaquetteHolonomy4D (Ω * gaugeTransform4D (gSite a c) U) p =
        a⁻¹ * (a * D * a⁻¹ *
          (U (x, 0) * U (v₁, 2) * (U (v₃, 0))⁻¹ * (c * D⁻¹ * c⁻¹) * (U (x, 2))⁻¹)) *
          (a⁻¹)⁻¹ := by
      dsimp only [plaquetteHolonomy4D, p, Pi.mul_apply, gaugeTransform4D]
      change Ω (x, 0) * (gSite a c x * U (x, 0) * (gSite a c v₁)⁻¹) *
          (Ω (v₁, 2) * (gSite a c v₁ * U (v₁, 2) * (gSite a c v₂)⁻¹)) *
          (Ω (v₃, 0) * (gSite a c v₃ * U (v₃, 0) * (gSite a c (shiftSite4D v₃ 0))⁻¹))⁻¹ *
          (Ω (x, 2) * (gSite a c x * U (x, 2) * (gSite a c v₃)⁻¹))⁻¹ = _
      rw [hv3_2, hΩ1, hΩ2, hΩ3, hΩ4, hg_x, hg_v3, hg_v1, hg_v2]
      group
    rw [hprod]
    exact hs_conj a⁻¹ _
  -- Pointwise double-Haar average over `(a, c)` equals the Schur factor times `s (hol U p)`
  have hschur_pt : ∀ U : Link4D N → SUNGroup n,
      (∫ c : SUNGroup n, (∫ a : SUNGroup n,
          s (plaquetteHolonomy4D (Ω * gaugeTransform4D (gSite a c) U) p)
            ∂(probHaar (SUNGroup n))) ∂(probHaar (SUNGroup n))) =
        (1 - (2 * ((n : ℝ) - 1) / (n : ℝ) ^ 2) * (1 - Real.cos θ)) *
          s (plaquetteHolonomy4D U p) := by
    intro U
    simp_rw [hhol_g _ _ U]
    have hca : ∀ c : SUNGroup n,
        (∫ a : SUNGroup n,
            ((sunFundRep n).char
              (a * D * a⁻¹ * (U (x, 0) * U (v₁, 2) * (U (v₃, 0))⁻¹ *
                (c * D⁻¹ * c⁻¹) * (U (x, 2))⁻¹))).re ∂(probHaar (SUNGroup n))) =
          (((sunFundRep n).char D / (n : ℂ)) *
            (sunFundRep n).char
              (c * D⁻¹ * c⁻¹ * ((U (x, 2))⁻¹ * U (x, 0) * U (v₁, 2) * (U (v₃, 0))⁻¹))).re := by
      intro c
      set wc : SUNGroup n :=
        U (x, 0) * U (v₁, 2) * (U (v₃, 0))⁻¹ * (c * D⁻¹ * c⁻¹) * (U (x, 2))⁻¹
      have hcont_a : Continuous (fun a : SUNGroup n ↦ (sunFundRep n).char (a * D * a⁻¹ * wc)) :=
        (sunFundRep n).continuous_char.comp
          (((continuous_id.mul continuous_const).mul continuous_inv).mul continuous_const)
      have hre_int := (RCLike.reCLM (K := ℂ)).integral_comp_comm
        (continuous_integrable_probHaar hcont_a)
      change (∫ a : SUNGroup n, RCLike.reCLM ((sunFundRep n).char (a * D * a⁻¹ * wc))
        ∂(probHaar (SUNGroup n))) = _
      rw [hre_int, haar_conj_char_mul hn_pos (sunFundRep n) hirr D wc]
      have hcyc : (sunFundRep n).char wc =
          (sunFundRep n).char
            (c * D⁻¹ * c⁻¹ * ((U (x, 2))⁻¹ * U (x, 0) * U (v₁, 2) * (U (v₃, 0))⁻¹)) := by
        have hw1 : wc = (U (x, 0) * U (v₁, 2) * (U (v₃, 0))⁻¹) *
            ((c * D⁻¹ * c⁻¹) * (U (x, 2))⁻¹) := by dsimp only [wc]; group
        have hw2 : ((c * D⁻¹ * c⁻¹) * (U (x, 2))⁻¹) *
            (U (x, 0) * U (v₁, 2) * (U (v₃, 0))⁻¹) =
          c * D⁻¹ * c⁻¹ * ((U (x, 2))⁻¹ * U (x, 0) * U (v₁, 2) * (U (v₃, 0))⁻¹) := by group
        rw [hw1, char_mul_comm, hw2]
      rw [hcyc]; rfl
    simp_rw [hca]
    set w₀ : SUNGroup n := (U (x, 2))⁻¹ * U (x, 0) * U (v₁, 2) * (U (v₃, 0))⁻¹
    have hcont_c : Continuous (fun c : SUNGroup n ↦
        ((sunFundRep n).char D / (n : ℂ)) * (sunFundRep n).char (c * D⁻¹ * c⁻¹ * w₀)) :=
      continuous_const.mul ((sunFundRep n).continuous_char.comp
        (((continuous_id.mul continuous_const).mul continuous_inv).mul continuous_const))
    have hre_int2 := (RCLike.reCLM (K := ℂ)).integral_comp_comm
      (continuous_integrable_probHaar hcont_c)
    change (∫ c : SUNGroup n,
      RCLike.reCLM (((sunFundRep n).char D / (n : ℂ)) *
        (sunFundRep n).char (c * D⁻¹ * c⁻¹ * w₀)) ∂(probHaar (SUNGroup n))) = _
    rw [hre_int2, integral_const_mul, haar_conj_char_mul hn_pos (sunFundRep n) hirr D⁻¹ w₀]
    have hchar_inv : (sunFundRep n).char D⁻¹ = conj ((sunFundRep n).char D) := by
      unfold ContUnitaryRep.char
      rw [ρ_inv_eq_conjTranspose (SUNGroup n) (sunFundRep n) D, Matrix.trace_conjTranspose,
        Complex.star_def]
    have hcyc0 : (sunFundRep n).char w₀ = (sunFundRep n).char (plaquetteHolonomy4D U p) := by
      have hw0_eq : w₀ = (U (x, 2))⁻¹ * (U (x, 0) * U (v₁, 2) * (U (v₃, 0))⁻¹) := by
        dsimp only [w₀]; group
      rw [hw0_eq, char_mul_comm]; rfl
    rw [hchar_inv, hcyc0]
    have hprod_scalar : ((sunFundRep n).char D / (n : ℂ)) *
          ((conj ((sunFundRep n).char D) / (n : ℂ)) *
            (sunFundRep n).char (plaquetteHolonomy4D U p)) =
        (((‖(sunFundRep n).char D‖ ^ 2 / (n : ℝ) ^ 2 : ℝ) : ℂ) *
          (sunFundRep n).char (plaquetteHolonomy4D U p)) := by
      have h1 : (sunFundRep n).char D * conj ((sunFundRep n).char D) =
          ((‖(sunFundRep n).char D‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      calc ((sunFundRep n).char D / (n : ℂ)) *
            ((conj ((sunFundRep n).char D) / (n : ℂ)) *
              (sunFundRep n).char (plaquetteHolonomy4D U p))
          = (((sunFundRep n).char D * conj ((sunFundRep n).char D)) / ((n : ℂ) ^ 2)) *
              (sunFundRep n).char (plaquetteHolonomy4D U p) := by ring
        _ = _ := by rw [h1]; push_cast; rfl
    rw [hprod_scalar]
    change (((‖(sunFundRep n).char D‖ ^ 2 / (n : ℝ) ^ 2 : ℝ) : ℂ) *
      (sunFundRep n).char (plaquetteHolonomy4D U p)).re = _
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hns := (sunCartanDiag_hom_and_center_bridge.2.2.1 (by omega : 1 ≤ n) θ).2
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    have hratio : ‖(sunFundRep n).char D‖ ^ 2 / (n : ℝ) ^ 2 =
        1 - (2 * ((n : ℝ) - 1) / (n : ℝ) ^ 2) * (1 - Real.cos θ) := by
      dsimp only [D]; rw [hns]; field_simp [hn_ne]
    rw [hratio]
    rfl
  -- Lift `hschur_pt` through `ymExpect4D` via gauge invariance + Fubini
  have hg_inv : ∀ a c : SUNGroup n,
      ymExpect4D (SUNGroup n) s β N
          (fun U ↦ s (plaquetteHolonomy4D (Ω * U) p)) =
        ymExpect4D (SUNGroup n) s β N
          (fun U ↦ s (plaquetteHolonomy4D (Ω * gaugeTransform4D (gSite a c) U) p)) := by
    intro a c
    have hint_eq : (∫ U, wilsonBoltzmann4D s β U * s (plaquetteHolonomy4D (Ω * U) p)
          ∂(linkHaar4D (SUNGroup n) N)) =
        ∫ U, wilsonBoltzmann4D s β U *
            s (plaquetteHolonomy4D (Ω * gaugeTransform4D (gSite a c) U) p)
          ∂(linkHaar4D (SUNGroup n) N) := by
      have hmp := measurePreserving_gaugeTransform4D (SUNGroup n) (N := N) (gSite a c)
      set gh := gaugeHomeomorph4D (SUNGroup n) (gSite a c)
      have hmp_gh : MeasurePreserving gh (linkHaar4D (SUNGroup n) N) (linkHaar4D (SUNGroup n) N) :=
        hmp
      conv_lhs => rw [← hmp_gh.map_eq, gh.measurableEmbedding.integral_map]
      refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
      change wilsonBoltzmann4D s β (gaugeTransform4D (gSite a c) U) *
          s (plaquetteHolonomy4D (Ω * gaugeTransform4D (gSite a c) U) p) = _
      rw [wilsonBoltzmann4D_gauge_invariant s hs_conj β (gSite a c) U]
    unfold ymExpect4D
    rw [hint_eq]
  have hjoint_cont : Continuous (fun q : (SUNGroup n × SUNGroup n) × (Link4D N → SUNGroup n) ↦
      wilsonBoltzmann4D s β q.2 *
        s (plaquetteHolonomy4D (Ω * gaugeTransform4D (gSite q.1.1 q.1.2) q.2) p)) := by
    refine ((continuous_wilsonBoltzmann4D (SUNGroup n) hs_cont β).comp continuous_snd).mul ?_
    refine hs_cont.comp ((continuous_plaquetteHolonomy4D (SUNGroup n) p).comp ?_)
    refine continuous_pi fun e ↦ continuous_const.mul ?_
    dsimp only [gaugeTransform4D]
    have hge : ∀ z : Site4D N,
        Continuous (fun q : (SUNGroup n × SUNGroup n) × (Link4D N → SUNGroup n) ↦
          gSite q.1.1 q.1.2 z) := by
      intro z
      dsimp only [gSite]
      split_ifs
      · exact (continuous_fst.comp continuous_fst).inv
      · exact (continuous_snd.comp continuous_fst).inv
      · exact continuous_const
    exact ((hge e.1).mul ((continuous_apply e).comp continuous_snd)).mul
      (hge (shiftSite4D e.1 e.2)).inv
  set μ2 := (probHaar (SUNGroup n)).prod (probHaar (SUNGroup n))
  have hprob2 : IsProbabilityMeasure μ2 := inferInstance
  have hjoint_int : Integrable (fun q : (SUNGroup n × SUNGroup n) × (Link4D N → SUNGroup n) ↦
      wilsonBoltzmann4D s β q.2 *
        s (plaquetteHolonomy4D (Ω * gaugeTransform4D (gSite q.1.1 q.1.2) q.2) p))
      (μ2.prod (linkHaar4D (SUNGroup n) N)) :=
    hjoint_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold ymExpect4D
  have hZ : 0 < wilsonPartition4D (SUNGroup n) s β N :=
    wilsonPartition4D_pos (SUNGroup n) hs_cont β N
  rw [div_eq_iff hZ.ne']
  have hconst_int : (∫ U, wilsonBoltzmann4D s β U * s (plaquetteHolonomy4D (Ω * U) p)
        ∂(linkHaar4D (SUNGroup n) N)) =
      ∫ ac : SUNGroup n × SUNGroup n,
        (∫ U, wilsonBoltzmann4D s β U *
            s (plaquetteHolonomy4D (Ω * gaugeTransform4D (gSite ac.1 ac.2) U) p)
          ∂(linkHaar4D (SUNGroup n) N)) ∂μ2 := by
    have hpt_eq : ∀ ac : SUNGroup n × SUNGroup n,
        (∫ U, wilsonBoltzmann4D s β U *
            s (plaquetteHolonomy4D (Ω * gaugeTransform4D (gSite ac.1 ac.2) U) p)
          ∂(linkHaar4D (SUNGroup n) N)) =
        ∫ U, wilsonBoltzmann4D s β U * s (plaquetteHolonomy4D (Ω * U) p)
          ∂(linkHaar4D (SUNGroup n) N) := by
      intro ⟨a, c⟩
      have h := congrArg (fun t ↦ t * wilsonPartition4D (SUNGroup n) s β N) (hg_inv a c)
      dsimp only [ymExpect4D] at h
      rw [div_mul_cancel₀ _ hZ.ne', div_mul_cancel₀ _ hZ.ne'] at h
      exact h.symm
    simp_rw [hpt_eq, integral_const, probReal_univ, one_smul]
  rw [hconst_int, MeasureTheory.integral_integral_swap hjoint_int]
  have hinner_eq : ∀ U : Link4D N → SUNGroup n,
      (∫ ac : SUNGroup n × SUNGroup n,
          wilsonBoltzmann4D s β U *
            s (plaquetteHolonomy4D (Ω * gaugeTransform4D (gSite ac.1 ac.2) U) p) ∂μ2) =
        wilsonBoltzmann4D s β U *
          ((1 - (2 * ((n : ℝ) - 1) / (n : ℝ) ^ 2) * (1 - Real.cos θ)) *
            s (plaquetteHolonomy4D U p)) := by
    intro U
    have hac_eq : (∫ ac : SUNGroup n × SUNGroup n,
          s (plaquetteHolonomy4D (Ω * gaugeTransform4D (gSite ac.1 ac.2) U) p) ∂μ2) =
        (1 - (2 * ((n : ℝ) - 1) / (n : ℝ) ^ 2) * (1 - Real.cos θ)) *
          s (plaquetteHolonomy4D U p) := by
      have hac_cont : Continuous (fun ac : SUNGroup n × SUNGroup n ↦
          s (plaquetteHolonomy4D (Ω * gaugeTransform4D (gSite ac.1 ac.2) U) p)) := by
        have hc := hjoint_cont.comp (Continuous.prodMk continuous_id
          (continuous_const : Continuous fun _ : SUNGroup n × SUNGroup n ↦ U))
        have hpos : wilsonBoltzmann4D s β U ≠ 0 := (wilsonBoltzmann4D_pos s β U).ne'
        exact (hc.div_const (wilsonBoltzmann4D s β U)).congr fun ac ↦ by
          dsimp only [Function.comp_def]
          exact mul_div_cancel_left₀ _ hpos
      have hac_int : Integrable (fun ac : SUNGroup n × SUNGroup n ↦
          s (plaquetteHolonomy4D (Ω * gaugeTransform4D (gSite ac.1 ac.2) U) p)) μ2 :=
        hac_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      dsimp only [μ2] at hac_int ⊢
      rw [MeasureTheory.integral_prod_symm _ hac_int]
      exact hschur_pt U
    rw [integral_const_mul, hac_eq]
  simp_rw [hinner_eq]
  have hpull : (fun U : Link4D N → SUNGroup n ↦
        wilsonBoltzmann4D s β U *
          ((1 - (2 * ((n : ℝ) - 1) / (n : ℝ) ^ 2) * (1 - Real.cos θ)) *
            s (plaquetteHolonomy4D U p))) =
      fun U ↦ (1 - (2 * ((n : ℝ) - 1) / (n : ℝ) ^ 2) * (1 - Real.cos θ)) *
        (wilsonBoltzmann4D s β U * s (plaquetteHolonomy4D U p)) := by
    funext U; ring
  rw [hpull, integral_const_mul, mul_assoc, div_mul_cancel₀ _ hZ.ne']

end

end Aperanton.ThickTubeSpreadJensenAndSectorContraction4D
