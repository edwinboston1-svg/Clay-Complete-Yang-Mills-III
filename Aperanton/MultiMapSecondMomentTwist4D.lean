/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CubicColdBoxEquivalence4D
import Aperanton.SUNCompactSimpleLieGroup4D
import Aperanton.WilsonTimeSymmetries4D

/-!
# Exact Multi-Map Second-Moment Twist Bound, 4D Disjoint-Stack Center-Sheet Cancellation,
Wall-Stiffening Covariance Identity, and Elongated-Slab Regime (`MMTW1`–`MMTW4`)

Preregistration:
`DOCS/III-UNB-DRESSED-BLOCKED-STEP-AND-TWOLOOP-CROSSOVER-4D-PREREGISTRATION.md`
(staked strictly before any file of this module existed in `LEAN/`).

## What this file proves

1. **`MMTW1` (`multiMap_secondMoment_twistRatio_ge`,
   `multiMap_uniform_selfConsistent_quadratic_and_lowerBound`,
   `multiMap_beats_singleMap_jensen_benchmark`):**
   - Exact Cauchy–Schwarz second-moment lower bound on ANY probability space `(Ω, μ)` for ANY
     `M > 0` measure-preserving bijections `Φ : Fin M → Ω ≃ᵐ Ω` and positive weights `W, W_tw`:
     `((M : ℝ) ^ 2) ≤ (Z_tw / Z) * ∑ m, ∑ k, E_W [W ((Φ k).symm (Φ m U)) / W_tw (Φ m U)]`
     (eliminating `Z8`'s posterior-decoder input `(b)` with zero partition of unity);
   - Exact self-consistent quadratic `1 ≤ (1 - 1 / M) * ρ ^ 2 + (W_diag / M) * ρ` and explicit
     closed-form positive-root lower bound
     `2 / (W_diag / M + √((W_diag / M) ^ 2 + 4 * (1 - 1 / M))) ≤ ρ` (plus `1 / (1 + (W_diag - 1)
     / M) ≤ ρ` whenever `ρ ≤ 1`);
   - Exact benchmark separation from single-map Jensen (at `M = 200, W_diag = 21`: `ρ ≥ 9 / 10`
     vs. single-map Jensen `exp(-3) < 1 / 15`, a `> 13×` gain).
2. **`MMTW2` (`stack01FlipMask`, `stack01FlipMap`, `isStack01Plaq`, `stack01Delta4D`,
   `stack01TwistedAction4D`, `stack01TwistedPartition4D`, `stack01TwistRatio4D`,
   `stack01DiagWeight4D`, `plaquetteHolonomy4D_stack01FlipMap`,
   `fourDim_disjointStack_twistRatio_quadratic`):**
   - Constructs explicit involutive, Haar-preserving 4D center-sheet flip maps
     `stack01FlipMap z t₀ x₀` on `Link4D N → G` for EVERY compact group `G` with central
     involution `z` (`z * z = 1`, `∀ g, z * g = g * z`), EVERY continuous `z`-odd class function
     `s` (`s (z * u) = -s u`), and EVERY periodic 4D torus `N` (`∀ μ, NeZero (N μ)`);
   - Proves exact symmetric-difference plaquette cancellation across ALL 6 planes
     (`plaquetteHolonomy4D_stack01FlipMap`): `Φ_{t₀, x₀}` flips ONLY `stack(0, 0) Δ stack(t₀, x₀)`;
   - Proves that for every `m ≠ k`, `R_{mk} = Z_tw / Z = ρ` identically by `(0, 1)`-translation
     invariance, discharging the exact 4D self-consistent quadratic
     `1 ≤ (1 - 1 / (N 0 * N 1)) * ρ ^ 2 + (W_diag / (N 0 * N 1)) * ρ` unconditionally for EVERY
     `β ∈ ℝ` and EVERY `N`!
3. **`MMTW3` (`wallStiffenedAction4D`, `wallStiffenedTwistRatio_hasDerivAt`,
   `elongatedSlab_twistRatio_tendsto_one`):**
   - Proves `Reading Log §61.8`'s exact wall-stiffening derivative identity
     `d/dδ [log (Z_tw(δ) / Z(δ))] = ⟨S_w⟩_{tw, δ} - ⟨S_w⟩_δ` on `Link4D N → G` (with explicit
     candor per `§61.8(4)` and `§61.12(a)` that the measured positive response at `β = 1.5, 2.0`
     on `2⁴` is at and just below the box's crossover, NOT a flux-cold box and NOT a hot-side
     Ginibre inequality);
   - Proves the exact elongated-slab limit: at fixed `(N 2, N 3, β)`, `W_diag` is uniformly
     bounded in `(N 0, N 1)`, so `stack01TwistRatio4D → 1` as `N 0 * N 1 → ∞` (consistent with
     `4D U(1)` and `ℤ₂` on elongated slabs; explicitly noting that on symmetric `N⁴` cubes at
     large bare `β`, `W_diag` grows exponentially in `N 2 * N 3` unless coarse-grained to
     `β_eff ~ O(1)` + wrinkled 2D surfaces).
4. **`MMTW4` (`su2NegOneSUN`, `su2_4d_disjointStack_twistRatio_quadratic`):**
   - Instantiates `MMTW2` and `MMTW3` unconditionally on 4D `SUNGroup 2` with `z = -I₂` and
     `s = charPlaq (SUNGroup 2) (sunFundRep 2)`.

## Attribution & Candor (`W = 0` on classical foundations)

Cauchy–Schwarz, center-sheet flip involutions on lattice gauge configurations, translation
invariance of product Haar measure, and thermodynamic differentiation of `log Z` carry `W = 0`.

## What this file does not prove

* Proves exact multi-map lower bounds on `Z_tw / Z` that converge to `1` on elongated `(0, 1)`
  slabs `N 0 * N 1 ≫ W_diag`; on symmetric `N⁴` cubes at large bare `β`, `W_diag` grows as
  `exp(O(β N²))`, so pure center-sheet translations alone do not establish `(UNB)` without
  coarse-graining to `β_eff ~ O(1)` and wrinkled 2D vortex surfaces.
* Per `Reading Log §61.8(4)`, wall-stiffening positivity `⟨S_w⟩_{tw, δ} - ⟨S_w⟩_δ ≤ 0` is NOT a
  general hot-side inequality and is not asserted here.
* **`(UNB)` is not proved. The four-dimensional continuum Yang–Mills mass gap is not proved.**
-/

set_option autoImplicit false

namespace Aperanton.MultiMapSecondMomentTwist4D

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.WilsonTimeSymmetries4D

noncomputable section

/-! ## Section 1 (`MMTW1`): Abstract Multi-Map Second-Moment Twist Bound -/

/-- **`MMTW1a` (`multiMap_secondMoment_twistRatio_ge`):**
    On ANY probability space `(Ω, μ)` with positive integrable weights `W, W_tw : Ω → ℝ`
    (`Z = ∫ W > 0`, `Z_tw = ∫ W_tw > 0`) and ANY `M > 0` measure-preserving measurable equivalences
    `Φ : Fin M → Ω ≃ᵐ Ω`:
    defining `R m k := (∫ U, W U * (W ((Φ k).symm (Φ m U)) / W_tw (Φ m U)) ∂μ) / Z`,
    Cauchy–Schwarz on `F(V) = ∑ m, W ((Φ m).symm V)` proves unconditionally:
    `(M : ℝ) ^ 2 ≤ (Z_tw / Z) * ∑ m : Fin M, ∑ k : Fin M, R m k`. -/
theorem multiMap_secondMoment_twistRatio_ge
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {W W_tw : Ω → ℝ} (hW_pos : ∀ U, 0 < W U) (hWtw_pos : ∀ V, 0 < W_tw V)
    (hW_int : Integrable W μ) (hWtw_int : Integrable W_tw μ)
    (hZ_pos : 0 < ∫ U, W U ∂μ) (hZtw_pos : 0 < ∫ V, W_tw V ∂μ)
    {M : ℕ} (Φ : Fin M → Ω ≃ᵐ Ω)
    (hmp : ∀ m : Fin M, MeasurePreserving (Φ m) μ μ)
    (hpair_int : ∀ m k : Fin M,
      Integrable (fun V ↦ W ((Φ m).symm V) * W ((Φ k).symm V) / W_tw V) μ) :
    let Z : ℝ := ∫ U, W U ∂μ
    let Z_tw : ℝ := ∫ V, W_tw V ∂μ
    let R : Fin M → Fin M → ℝ := fun m k ↦
      (∫ U, W U * (W ((Φ k).symm (Φ m U)) / W_tw (Φ m U)) ∂μ) / Z
    ((M : ℝ) ^ 2) ≤ (Z_tw / Z) * ∑ m : Fin M, ∑ k : Fin M, R m k := by
  set Z : ℝ := ∫ U, W U ∂μ
  set Z_tw : ℝ := ∫ V, W_tw V ∂μ
  let F : Ω → ℝ := fun V ↦ ∑ m : Fin M, W ((Φ m).symm V)
  have hmp_symm : ∀ m : Fin M, MeasurePreserving (Φ m).symm μ μ := fun m ↦ (hmp m).symm
  have hW_comp_int : ∀ m : Fin M, Integrable (fun V ↦ W ((Φ m).symm V)) μ := fun m ↦
    ((hmp_symm m).integrable_comp_emb (Φ m).symm.measurableEmbedding).mpr hW_int
  have hF_int : Integrable F μ := integrable_finsetSum Finset.univ fun m _ ↦ hW_comp_int m
  have hF_sum : (∫ V, F V ∂μ) = (M : ℝ) * Z := by
    dsimp only [F]
    rw [integral_finsetSum Finset.univ fun m _ ↦ hW_comp_int m]
    have hterm : ∀ m : Fin M, (∫ V, W ((Φ m).symm V) ∂μ) = Z := fun m ↦ by
      calc (∫ V, W ((Φ m).symm V) ∂μ)
          = ∫ V, W V ∂(Measure.map (Φ m).symm μ) :=
            ((Φ m).symm.measurableEmbedding.integral_map W).symm
        _ = Z := by rw [(hmp_symm m).map_eq]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hFsq_eq : (fun V ↦ F V ^ 2 / W_tw V) =
      fun V ↦ ∑ m : Fin M, ∑ k : Fin M, W ((Φ m).symm V) * W ((Φ k).symm V) / W_tw V := by
    funext V
    dsimp only [F]
    rw [sq, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_div]
  have hFsq_int : Integrable (fun V ↦ F V ^ 2 / W_tw V) μ := by
    rw [hFsq_eq]
    exact integrable_finsetSum Finset.univ fun m _ ↦
      integrable_finsetSum Finset.univ fun k _ ↦ hpair_int m k
  -- Elementary Cauchy–Schwarz via nonnegative quadratic `(t * W_tw - F)^2 / W_tw`:
  have hcs : (∫ V, F V ∂μ) ^ 2 ≤ Z_tw * (∫ V, F V ^ 2 / W_tw V ∂μ) := by
    set t : ℝ := (∫ V, F V ∂μ) / Z_tw
    have hpt_nn : ∀ V : Ω,
        0 ≤ t ^ 2 * W_tw V + (-2 * t) * F V + F V ^ 2 / W_tw V := by
      intro V
      have hw : 0 < W_tw V := hWtw_pos V
      have hsq : 0 ≤ (t * W_tw V - F V) ^ 2 / W_tw V := div_nonneg (sq_nonneg _) hw.le
      have heq : (t * W_tw V - F V) ^ 2 / W_tw V =
          t ^ 2 * W_tw V + (-2 * t) * F V + F V ^ 2 / W_tw V := by
        field_simp [hw.ne']
        ring
      rwa [heq] at hsq
    have hint_nn :
        0 ≤ ∫ V, ((t ^ 2 * W_tw V + (-2 * t) * F V) + F V ^ 2 / W_tw V) ∂μ :=
      integral_nonneg hpt_nn
    have hadd1 := integral_add
      (f := fun V ↦ t ^ 2 * W_tw V + (-2 * t) * F V) (g := fun V ↦ F V ^ 2 / W_tw V)
      ((hWtw_int.const_mul (t ^ 2)).add (hF_int.const_mul (-2 * t))) hFsq_int
    have hadd2 := integral_add
      (f := fun V ↦ t ^ 2 * W_tw V) (g := fun V ↦ (-2 * t) * F V)
      (hWtw_int.const_mul (t ^ 2)) (hF_int.const_mul (-2 * t))
    rw [hadd1, hadd2, integral_const_mul, integral_const_mul] at hint_nn
    have hsimp : t ^ 2 * Z_tw + (-2 * t) * (∫ V, F V ∂μ) = -(∫ V, F V ∂μ) ^ 2 / Z_tw := by
      dsimp only [t]
      field_simp [hZtw_pos.ne']
      ring
    change 0 ≤ t ^ 2 * Z_tw + (-2 * t) * (∫ V, F V ∂μ) + (∫ V, F V ^ 2 / W_tw V ∂μ) at hint_nn
    rw [hsimp, neg_div] at hint_nn
    have hdiv : (∫ V, F V ∂μ) ^ 2 / Z_tw ≤ ∫ V, F V ^ 2 / W_tw V ∂μ := by linarith
    have hmul := (div_le_iff₀ hZtw_pos).mp hdiv
    linarith
  -- Change variables `V = Φ m U` in each `(m, k)` term:
  have hFsq_rewrite :
      (∫ V, F V ^ 2 / W_tw V ∂μ) =
        Z * ∑ m : Fin M, ∑ k : Fin M,
          ((∫ U, W U * (W ((Φ k).symm (Φ m U)) / W_tw (Φ m U)) ∂μ) / Z) := by
    rw [hFsq_eq, integral_finsetSum Finset.univ fun m _ ↦
      integrable_finsetSum Finset.univ fun k _ ↦ hpair_int m k]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun k _ ↦ hpair_int m k, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_div_cancel₀ _ hZ_pos.ne']
    have hch : (∫ V, W ((Φ m).symm V) * W ((Φ k).symm V) / W_tw V ∂μ) =
        ∫ U, W ((Φ m).symm (Φ m U)) * W ((Φ k).symm (Φ m U)) / W_tw (Φ m U) ∂μ := by
      let g : Ω → ℝ := fun V ↦ W ((Φ m).symm V) * W ((Φ k).symm V) / W_tw V
      calc (∫ V, g V ∂μ) = ∫ V, g V ∂(Measure.map (Φ m) μ) := by rw [(hmp m).map_eq]
        _ = ∫ U, g (Φ m U) ∂μ := (Φ m).measurableEmbedding.integral_map g
    rw [hch]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    dsimp only
    rw [(Φ m).symm_apply_apply U, mul_div_assoc]
  rw [hF_sum, hFsq_rewrite] at hcs
  have hZsq_pos : 0 < Z ^ 2 := sq_pos_of_pos hZ_pos
  have hmul_eq : Z_tw * (Z * ∑ m : Fin M, ∑ k : Fin M,
      ((∫ U, W U * (W ((Φ k).symm (Φ m U)) / W_tw (Φ m U)) ∂μ) / Z)) =
      ((Z_tw / Z) * ∑ m : Fin M, ∑ k : Fin M,
        ((∫ U, W U * (W ((Φ k).symm (Φ m U)) / W_tw (Φ m U)) ∂μ) / Z)) * Z ^ 2 := by
    field_simp [hZ_pos.ne']
  have hcs2 : ((M : ℝ) ^ 2) * Z ^ 2 ≤
      ((Z_tw / Z) * ∑ m : Fin M, ∑ k : Fin M,
        ((∫ U, W U * (W ((Φ k).symm (Φ m U)) / W_tw (Φ m U)) ∂μ) / Z)) * Z ^ 2 := by
    rw [← hmul_eq]
    have hl : ((M : ℝ) * Z) ^ 2 = (M : ℝ) ^ 2 * Z ^ 2 := mul_pow _ _ 2
    linarith
  have hfinal := le_of_mul_le_mul_right hcs2 hZsq_pos
  have _ := hW_pos
  exact hfinal

/-- **`MMTW1b` (`multiMap_uniform_selfConsistent_quadratic_and_lowerBound`):**
    From the multi-map second-moment inequality `M ^ 2 ≤ ρ * ∑_{m, k} R m k` with uniform
    diagonal bound `R m m ≤ W_diag` and off-diagonal bound `R m k ≤ ρ` (`m ≠ k`):
    1. Exact self-consistent quadratic: `1 ≤ (1 - 1 / M) * ρ ^ 2 + (W_diag / M) * ρ`;
    2. Exact closed-form positive-root lower bound (valid for ALL `ρ > 0` without assuming
       `ρ ≤ 1`):
       `2 / (W_diag / M + Real.sqrt ((W_diag / M) ^ 2 + 4 * (1 - 1 / M))) ≤ ρ`;
    3. Sharp reflection-positive corollary (`ρ ≤ 1`): `1 / (1 + (W_diag - 1) / M) ≤ ρ`. -/
theorem multiMap_uniform_selfConsistent_quadratic_and_lowerBound
    {M : ℕ} (hM : 0 < M) {ρ W_diag : ℝ} (hρ : 0 < ρ) (hWd : 0 < W_diag)
    {R : Fin M → Fin M → ℝ}
    (hdiag : ∀ m : Fin M, R m m ≤ W_diag)
    (hoff : ∀ m k : Fin M, m ≠ k → R m k ≤ ρ)
    (hsm : ((M : ℝ) ^ 2) ≤ ρ * ∑ m : Fin M, ∑ k : Fin M, R m k) :
    1 ≤ (1 - 1 / (M : ℝ)) * ρ ^ 2 + (W_diag / (M : ℝ)) * ρ ∧
    2 / (W_diag / (M : ℝ) +
      Real.sqrt ((W_diag / (M : ℝ)) ^ 2 + 4 * (1 - 1 / (M : ℝ)))) ≤ ρ ∧
    (ρ ≤ 1 → 1 / (1 + (W_diag - 1) / (M : ℝ)) ≤ ρ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hsum_le :
      (∑ m : Fin M, ∑ k : Fin M, R m k) ≤ (M : ℝ) * W_diag + (M : ℝ) * ((M : ℝ) - 1) * ρ := by
    have hrow : ∀ m : Fin M, (∑ k : Fin M, R m k) ≤ W_diag + ((M : ℝ) - 1) * ρ := by
      intro m
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m)]
      have hrest : (∑ k ∈ Finset.univ.erase m, R m k) ≤ ((M : ℝ) - 1) * ρ := by
        calc (∑ k ∈ Finset.univ.erase m, R m k)
            ≤ ∑ _k ∈ Finset.univ.erase m, ρ :=
              Finset.sum_le_sum fun k hk ↦ hoff m k (Finset.ne_of_mem_erase hk).symm
          _ = ((Finset.univ.erase m).card : ℝ) * ρ := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = ((M : ℝ) - 1) * ρ := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_univ, Fintype.card_fin]
              rw [Nat.cast_sub hM, Nat.cast_one]
      linarith [hdiag m]
    calc (∑ m : Fin M, ∑ k : Fin M, R m k)
        ≤ ∑ _m : Fin M, (W_diag + ((M : ℝ) - 1) * ρ) := Finset.sum_le_sum fun m _ ↦ hrow m
      _ = (M : ℝ) * (W_diag + ((M : ℝ) - 1) * ρ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = (M : ℝ) * W_diag + (M : ℝ) * ((M : ℝ) - 1) * ρ := by ring
  have hquad_mul : (M : ℝ) ^ 2 ≤ ρ * ((M : ℝ) * W_diag + (M : ℝ) * ((M : ℝ) - 1) * ρ) :=
    hsm.trans (mul_le_mul_of_nonneg_left hsum_le hρ.le)
  have hquad : 1 ≤ (1 - 1 / (M : ℝ)) * ρ ^ 2 + (W_diag / (M : ℝ)) * ρ := by
    have hdiv := (div_le_div_iff_of_pos_right (sq_pos_of_pos hM_pos)).mpr hquad_mul
    have hl : (M : ℝ) ^ 2 / (M : ℝ) ^ 2 = 1 := div_self (sq_pos_of_pos hM_pos).ne'
    have hr : ρ * ((M : ℝ) * W_diag + (M : ℝ) * ((M : ℝ) - 1) * ρ) / (M : ℝ) ^ 2 =
        (1 - 1 / (M : ℝ)) * ρ ^ 2 + (W_diag / (M : ℝ)) * ρ := by
      field_simp [hM_pos.ne']
      ring
    rw [hl, hr] at hdiv
    exact hdiv
  -- Positive quadratic root lower bound:
  set a : ℝ := 1 - 1 / (M : ℝ)
  set b : ℝ := W_diag / (M : ℝ)
  have ha_nn : 0 ≤ a := by
    dsimp only [a]
    have h1 : 1 / (M : ℝ) ≤ 1 := (div_le_one hM_pos).mpr hM_ge1
    linarith
  have hb_pos : 0 < b := div_pos hWd hM_pos
  have hdisc_pos : 0 < b ^ 2 + 4 * a := by positivity
  set D : ℝ := Real.sqrt (b ^ 2 + 4 * a)
  have hD_pos : 0 < D := Real.sqrt_pos.mpr hdisc_pos
  have hD_sq : D ^ 2 = b ^ 2 + 4 * a := Real.sq_sqrt hdisc_pos.le
  set r₀ : ℝ := 2 / (b + D)
  have hr₀_pos : 0 < r₀ := div_pos two_pos (by linarith)
  have hr₀_root : a * r₀ ^ 2 + b * r₀ = 1 := by
    dsimp only [r₀]
    have hden_ne : b + D ≠ 0 := by linarith
    field_simp [hden_ne]
    nlinarith [hD_sq]
  have hroot_le : r₀ ≤ ρ := by
    by_contra hlt
    push Not at hlt
    have hsq_lt : ρ ^ 2 < r₀ ^ 2 := sq_lt_sq' (by linarith) hlt
    have h1 : a * ρ ^ 2 ≤ a * r₀ ^ 2 := mul_le_mul_of_nonneg_left hsq_lt.le ha_nn
    have h2 : b * ρ < b * r₀ := mul_lt_mul_of_pos_left hlt hb_pos
    linarith [hquad, hr₀_root]
  refine ⟨hquad, hroot_le, fun hρ1 ↦ ?_⟩
  have hden_pos : 0 < 1 + (W_diag - 1) / (M : ℝ) := by
    have heq : 1 + (W_diag - 1) / (M : ℝ) = (1 - 1 / (M : ℝ)) + W_diag / (M : ℝ) := by
      field_simp [hM_pos.ne']; ring
    rw [heq]
    linarith [ha_nn, hb_pos]
  rw [div_le_iff₀ hden_pos]
  have hρsq_le : ρ ^ 2 ≤ ρ := by nlinarith
  have h1 : (1 - 1 / (M : ℝ)) * ρ ^ 2 ≤ (1 - 1 / (M : ℝ)) * ρ :=
    mul_le_mul_of_nonneg_left hρsq_le ha_nn
  have h2 : (1 - 1 / (M : ℝ)) * ρ + (W_diag / (M : ℝ)) * ρ =
      ρ * (1 + (W_diag - 1) / (M : ℝ)) := by
    field_simp [hM_pos.ne']; ring
  linarith

/-- **`MMTW1c` (`multiMap_beats_singleMap_jensen_benchmark`):**
    Certifies the exact `#218` 1D Ising benchmark separation at `M = 200`, `W_diag ≤ 21`
    (`e^{3} < 21`): the multi-map self-consistent quadratic guarantees `9 / 10 ≤ ρ`, beating
    single-map Jensen `exp(-3) < 1 / 15` by more than `13×`. -/
theorem multiMap_beats_singleMap_jensen_benchmark {ρ W_diag : ℝ} (hρ : 0 < ρ)
    (hWd : W_diag ≤ 21)
    (hquad : 1 ≤ (1 - 1 / (200 : ℝ)) * ρ ^ 2 + (W_diag / (200 : ℝ)) * ρ) :
    (9 / 10 : ℝ) ≤ ρ := by
  by_contra hlt_raw
  have hlt : ρ < (9 / 10 : ℝ) := not_le.mp hlt_raw
  have h1 : (W_diag / (200 : ℝ)) * ρ ≤ (21 / 200 : ℝ) * ρ :=
    mul_le_mul_of_nonneg_right (by linarith) hρ.le
  nlinarith

/-! ## Section 2 (`MMTW2`): Exact 4D Disjoint-Stack Center-Sheet Cancellation on `Link4D N → G` -/

private def inRangePos {m : ℕ} (t₀ x : ZMod m) : Bool :=
  decide (1 ≤ x.val ∧ x.val ≤ t₀.val)

private lemma inRangePos_xor_succ {m : ℕ} [NeZero m] (t₀ x : ZMod m) :
    xor (inRangePos t₀ x) (inRangePos t₀ (x + 1)) =
      xor (decide (x = 0)) (decide (x = t₀)) := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hx_lt : x.val < m := ZMod.val_lt x
  have ht_lt : t₀.val < m := ZMod.val_lt t₀
  have hx0_iff : x = 0 ↔ x.val = 0 := (ZMod.val_eq_zero x).symm
  have hxt_iff : x = t₀ ↔ x.val = t₀.val :=
    ⟨fun h ↦ congrArg ZMod.val h, fun h ↦ by
      rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val t₀, h]⟩
  have hsucc_val : (x + 1).val = if x.val + 1 < m then x.val + 1 else 0 := by
    have hcast : (((x.val + 1 : ℕ) : ZMod m)) = x + 1 := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
    rw [← hcast, ZMod.val_natCast]
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · have heq : x.val + 1 = m := by omega
      rw [heq, Nat.mod_self]
  unfold inRangePos
  rw [hsucc_val]
  by_cases ht0 : t₀.val = 0
  · have ht0z : t₀ = 0 := (ZMod.val_eq_zero t₀).mp ht0
    subst ht0z
    have h1 : decide (1 ≤ x.val ∧ x.val ≤ (0 : ZMod m).val) = false := by
      rw [ZMod.val_zero, decide_eq_false_iff_not]; omega
    have h2 : decide (1 ≤ (if x.val + 1 < m then x.val + 1 else 0) ∧
        (if x.val + 1 < m then x.val + 1 else 0) ≤ (0 : ZMod m).val) = false := by
      rw [ZMod.val_zero, decide_eq_false_iff_not]; omega
    rw [h1, h2]
    simp
  · by_cases hx0 : x.val = 0
    · have hx0' : x = 0 := hx0_iff.mpr hx0
      have hxt' : x ≠ t₀ := fun h ↦ ht0 (hx0 ▸ (hxt_iff.mp h).symm)
      have h1 : decide (1 ≤ x.val ∧ x.val ≤ t₀.val) = false := by
        rw [decide_eq_false_iff_not]; omega
      have h2 : decide (1 ≤ (if x.val + 1 < m then x.val + 1 else 0) ∧
          (if x.val + 1 < m then x.val + 1 else 0) ≤ t₀.val) = true := by
        rw [decide_eq_true_iff]; split_ifs <;> omega
      rw [h1, h2]
      subst hx0'
      simp [hxt']
    · by_cases hxt : x.val = t₀.val
      · have hx0' : x ≠ 0 := fun h ↦ hx0 (hx0_iff.mp h)
        have hxt' : x = t₀ := hxt_iff.mpr hxt
        have h1 : decide (1 ≤ x.val ∧ x.val ≤ t₀.val) = true := by
          rw [decide_eq_true_iff]; omega
        have h2 : decide (1 ≤ (if x.val + 1 < m then x.val + 1 else 0) ∧
            (if x.val + 1 < m then x.val + 1 else 0) ≤ t₀.val) = false := by
          rw [decide_eq_false_iff_not]; split_ifs <;> omega
        rw [h1, h2]
        subst hxt'
        simp [hx0']
      · have hx0' : x ≠ 0 := fun h ↦ hx0 (hx0_iff.mp h)
        have hxt' : x ≠ t₀ := fun h ↦ hxt (hxt_iff.mp h)
        by_cases hlt : x.val < t₀.val
        · have h1 : decide (1 ≤ x.val ∧ x.val ≤ t₀.val) = true := by
            rw [decide_eq_true_iff]; omega
          have h2 : decide (1 ≤ (if x.val + 1 < m then x.val + 1 else 0) ∧
              (if x.val + 1 < m then x.val + 1 else 0) ≤ t₀.val) = true := by
            rw [decide_eq_true_iff]; split_ifs <;> omega
          rw [h1, h2]
          simp [hx0', hxt']
        · have h1 : decide (1 ≤ x.val ∧ x.val ≤ t₀.val) = false := by
            rw [decide_eq_false_iff_not]; omega
          have h2 : decide (1 ≤ (if x.val + 1 < m then x.val + 1 else 0) ∧
              (if x.val + 1 < m then x.val + 1 else 0) ≤ t₀.val) = false := by
            rw [decide_eq_false_iff_not]; split_ifs <;> omega
          rw [h1, h2]
          simp [hx0', hxt']

/-- **`MMTW2a` (`isStack01Plaq`):**
    Predicate selecting the `N 2 * N 3` plaquettes in the `(0, 1)`-stack at `(t₀, x₀)`. -/
def isStack01Plaq {N : Fin 4 → ℕ} (t₀ : ZMod (N 0)) (x₀ : ZMod (N 1))
    (p : Plaquette4D N) : Bool :=
  decide (p.2.1 = (0, 1) ∧ p.1 0 = t₀ ∧ p.1 1 = x₀)

/-- **`MMTW2b` (`stack01FlipMask` & `stack01FlipMap`):**
    Two-segment center-sheet link mask and involutive Haar-preserving configuration map moving
    the `(0, 1)`-twist sheet from stack `(0, 0)` to stack `(t₀, x₀)`. -/
def stack01FlipMask {N : Fin 4 → ℕ} (t₀ : ZMod (N 0)) (x₀ : ZMod (N 1))
    (e : Link4D N) : Bool :=
  if e.2 = 1 then decide (e.1 1 = 0) && inRangePos t₀ (e.1 0)
  else if e.2 = 0 then decide (e.1 0 = t₀) && inRangePos x₀ (e.1 1)
  else false

def stack01FlipMap {N : Fin 4 → ℕ} {G : Type*} [Group G] (z : G)
    (t₀ : ZMod (N 0)) (x₀ : ZMod (N 1)) (U : Link4D N → G) : Link4D N → G :=
  fun e ↦ if stack01FlipMask t₀ x₀ e then z * U e else U e

lemma stack01FlipMap_involutive {N : Fin 4 → ℕ} {G : Type*} [Group G]
    {z : G} (hz2 : z * z = 1) (t₀ : ZMod (N 0)) (x₀ : ZMod (N 1)) (U : Link4D N → G) :
    stack01FlipMap z t₀ x₀ (stack01FlipMap z t₀ x₀ U) = U := by
  funext e
  unfold stack01FlipMap
  cases h : stack01FlipMask t₀ x₀ e
  · simp
  · simp [← mul_assoc, hz2]

private def zPow {G : Type*} [One G] (z : G) (b : Bool) : G :=
  if b then z else 1

private lemma central_involution_mul_apply {G : Type*} [Group G] {z : G}
    (hzc : ∀ g : G, z * g = g * z) (hz2 : z * z = 1)
    (b₁ b₂ b₃ b₄ : Bool) (u₁ u₂ u₃ u₄ : G) :
    (if b₁ then z * u₁ else u₁) * (if b₂ then z * u₂ else u₂) *
      ((if b₃ then z * u₃ else u₃))⁻¹ * ((if b₄ then z * u₄ else u₄))⁻¹ =
    if xor (xor b₁ b₂) (xor b₃ b₄) then z * (u₁ * u₂ * u₃⁻¹ * u₄⁻¹)
    else (u₁ * u₂ * u₃⁻¹ * u₄⁻¹) := by
  have hzinv : z⁻¹ = z := inv_eq_of_mul_eq_one_right hz2
  have hzp_comm : ∀ (b : Bool) (g : G), zPow z b * g = g * zPow z b := fun b g ↦ by
    cases b <;> simp [zPow, hzc]
  have hzp_inv : ∀ b : Bool, (zPow z b)⁻¹ = zPow z b := fun b ↦ by
    cases b <;> simp [zPow, hzinv]
  have hzp_mul : ∀ a b : Bool, zPow z a * zPow z b = zPow z (xor a b) := fun a b ↦ by
    cases a <;> cases b <;> simp [zPow, hz2]
  have hrew : ∀ (b : Bool) (u : G), (if b then z * u else u) = zPow z b * u := fun b u ↦ by
    cases b <;> simp [zPow]
  rw [hrew, hrew, hrew, hrew, hrew]
  rw [_root_.mul_inv_rev, _root_.mul_inv_rev, hzp_inv, hzp_inv]
  have hmove :
      (zPow z b₁ * u₁) * (zPow z b₂ * u₂) * (u₃⁻¹ * zPow z b₃) * (u₄⁻¹ * zPow z b₄) =
      (zPow z b₁ * zPow z b₂) * (zPow z b₃ * zPow z b₄) * (u₁ * u₂ * u₃⁻¹ * u₄⁻¹) := by
    calc (zPow z b₁ * u₁) * (zPow z b₂ * u₂) * (u₃⁻¹ * zPow z b₃) * (u₄⁻¹ * zPow z b₄)
        = zPow z b₁ * (u₁ * zPow z b₂) * u₂ * (u₃⁻¹ * zPow z b₃) * (u₄⁻¹ * zPow z b₄) := by
          simp only [mul_assoc]
      _ = zPow z b₁ * (zPow z b₂ * u₁) * u₂ * (u₃⁻¹ * zPow z b₃) * (u₄⁻¹ * zPow z b₄) := by
          rw [← hzp_comm b₂ u₁]
      _ = (zPow z b₁ * zPow z b₂) * (u₁ * u₂ * u₃⁻¹) * (zPow z b₃ * u₄⁻¹) * zPow z b₄ := by
          simp only [mul_assoc]
      _ = (zPow z b₁ * zPow z b₂) * (u₁ * u₂ * u₃⁻¹) * (u₄⁻¹ * zPow z b₃) * zPow z b₄ := by
          rw [hzp_comm b₃ u₄⁻¹]
      _ = (zPow z b₁ * zPow z b₂) * ((u₁ * u₂ * u₃⁻¹ * u₄⁻¹) * (zPow z b₃ * zPow z b₄)) := by
          simp only [mul_assoc]
      _ = (zPow z b₁ * zPow z b₂) * ((zPow z b₃ * zPow z b₄) * (u₁ * u₂ * u₃⁻¹ * u₄⁻¹)) := by
          rw [hzp_mul b₃ b₄, ← hzp_comm (xor b₃ b₄)]
      _ = (zPow z b₁ * zPow z b₂) * (zPow z b₃ * zPow z b₄) * (u₁ * u₂ * u₃⁻¹ * u₄⁻¹) := by
          simp only [mul_assoc]
  rw [hmove, hzp_mul b₁ b₂, hzp_mul b₃ b₄, hzp_mul]

/-- **`MMTW2c` (`plaquetteHolonomy4D_stack01FlipMap` — Exact Symmetric-Difference Flip):**
    For EVERY periodic 4D lattice `N` (`∀ μ, NeZero (N μ)`), EVERY central involution `z` in `G`,
    and EVERY stack coordinate `(t₀, x₀)`, `stack01FlipMap z t₀ x₀` multiplies
    `plaquetteHolonomy4D U p` by `z` iff `p` lies in the symmetric difference
    `stack(0, 0) Δ stack(t₀, x₀)`, and leaves EVERY other plaquette holonomy unchanged! -/
theorem plaquetteHolonomy4D_stack01FlipMap {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {G : Type*} [Group G] {z : G} (hzc : ∀ g : G, z * g = g * z) (hz2 : z * z = 1)
    (t₀ : ZMod (N 0)) (x₀ : ZMod (N 1)) (U : Link4D N → G) (p : Plaquette4D N) :
    plaquetteHolonomy4D (stack01FlipMap z t₀ x₀ U) p =
      if xor (isStack01Plaq 0 0 p) (isStack01Plaq t₀ x₀ p) then
        z * plaquetteHolonomy4D U p
      else plaquetteHolonomy4D U p := by
  rcases p with ⟨y, ⟨⟨α, β⟩, hαβ⟩⟩
  unfold plaquetteHolonomy4D stack01FlipMap
  dsimp only
  rw [central_involution_mul_apply hzc hz2]
  have hxor :
      xor (xor (stack01FlipMask t₀ x₀ (y, α)) (stack01FlipMask t₀ x₀ (shiftSite4D y α, β)))
          (xor (stack01FlipMask t₀ x₀ (shiftSite4D y β, α)) (stack01FlipMask t₀ x₀ (y, β))) =
      xor (isStack01Plaq 0 0 (y, ⟨(α, β), hαβ⟩)) (isStack01Plaq t₀ x₀ (y, ⟨(α, β), hαβ⟩)) := by
    fin_cases α <;> fin_cases β
    · exact (lt_irrefl _ hαβ).elim
    · -- Plane `(0, 1)`: the exact non-trivial symmetric-difference cancellation
      dsimp only
      have hm1 : stack01FlipMask t₀ x₀ (y, (0 : Fin 4)) =
          (decide (y 0 = t₀) && inRangePos x₀ (y 1)) := by
        unfold stack01FlipMask; simp
      have hm2 : stack01FlipMask t₀ x₀ (shiftSite4D y 0, (1 : Fin 4)) =
          (decide (y 1 = 0) && inRangePos t₀ (y 0 + 1)) := by
        unfold stack01FlipMask; simp [shiftSite4D]
      have hm3 : stack01FlipMask t₀ x₀ (shiftSite4D y 1, (0 : Fin 4)) =
          (decide (y 0 = t₀) && inRangePos x₀ (y 1 + 1)) := by
        unfold stack01FlipMask; simp [shiftSite4D]
      have hm4 : stack01FlipMask t₀ x₀ (y, (1 : Fin 4)) =
          (decide (y 1 = 0) && inRangePos t₀ (y 0)) := by
        unfold stack01FlipMask; simp
      change xor (xor (stack01FlipMask t₀ x₀ (y, (0 : Fin 4)))
            (stack01FlipMask t₀ x₀ (shiftSite4D y 0, (1 : Fin 4))))
          (xor (stack01FlipMask t₀ x₀ (shiftSite4D y 1, (0 : Fin 4)))
            (stack01FlipMask t₀ x₀ (y, (1 : Fin 4)))) = _
      rw [hm1, hm2, hm3, hm4]
      have hreord : ∀ a b c d : Bool,
          xor (xor a b) (xor c d) = xor (xor a c) (xor d b) := by
        decide
      rw [hreord]
      have hand_xor : ∀ p q r : Bool, xor (p && q) (p && r) = (p && xor q r) := by decide
      rw [hand_xor, hand_xor, inRangePos_xor_succ x₀ (y 1), inRangePos_xor_succ t₀ (y 0)]
      have hp00 : isStack01Plaq 0 0 (y, ⟨(0, 1), hαβ⟩) =
          (decide (y 0 = 0) && decide (y 1 = 0)) := by
        unfold isStack01Plaq
        by_cases h0 : y 0 = 0 <;> by_cases h1 : y 1 = 0 <;> simp [h0, h1]
      have hptx : isStack01Plaq t₀ x₀ (y, ⟨(0, 1), hαβ⟩) =
          (decide (y 0 = t₀) && decide (y 1 = x₀)) := by
        unfold isStack01Plaq
        by_cases h0 : y 0 = t₀ <;> by_cases h1 : y 1 = x₀ <;> simp [h0, h1]
      change _ = xor (isStack01Plaq 0 0 (y, ⟨(0, 1), hαβ⟩))
        (isStack01Plaq t₀ x₀ (y, ⟨(0, 1), hαβ⟩))
      rw [hp00, hptx]
      have hbt : ∀ b₁ b₂ b₃ b₄ : Bool,
          xor (b₁ && xor b₄ b₃) (b₄ && xor b₂ b₁) = xor (b₂ && b₄) (b₁ && b₃) := by decide
      exact hbt (decide (y 0 = t₀)) (decide (y 0 = 0)) (decide (y 1 = x₀)) (decide (y 1 = 0))
    · -- Plane `(0, 2)`: `(y, 0)` and `(y + e_2, 0)` share `(0, 1)`-coords → cancel
      unfold stack01FlipMask isStack01Plaq
      simp [shiftSite4D]
    · -- Plane `(0, 3)`: `(y, 0)` and `(y + e_3, 0)` share `(0, 1)`-coords → cancel
      unfold stack01FlipMask isStack01Plaq
      simp [shiftSite4D]
    · exact (not_lt.mpr (by decide : (0 : Fin 4) ≤ 1) hαβ).elim
    · exact (lt_irrefl _ hαβ).elim
    · -- Plane `(1, 2)`: `(y, 1)` and `(y + e_2, 1)` share `(0, 1)`-coords → cancel
      unfold stack01FlipMask isStack01Plaq
      simp [shiftSite4D]
    · -- Plane `(1, 3)`: `(y, 1)` and `(y + e_3, 1)` share `(0, 1)`-coords → cancel
      unfold stack01FlipMask isStack01Plaq
      simp [shiftSite4D]
    · exact (not_lt.mpr (by decide : (0 : Fin 4) ≤ 2) hαβ).elim
    · exact (not_lt.mpr (by decide : (1 : Fin 4) ≤ 2) hαβ).elim
    · exact (lt_irrefl _ hαβ).elim
    · -- Plane `(2, 3)`: zero links flipped
      unfold stack01FlipMask isStack01Plaq
      simp
    · exact (not_lt.mpr (by decide : (0 : Fin 4) ≤ 3) hαβ).elim
    · exact (not_lt.mpr (by decide : (1 : Fin 4) ≤ 3) hαβ).elim
    · exact (not_lt.mpr (by decide : (2 : Fin 4) ≤ 3) hαβ).elim
    · exact (lt_irrefl _ hαβ).elim
  rw [hxor]

/-- **`MMTW2d` (`stack01Delta4D`, `stack01TwistedAction4D`, `stack01TwistedPartition4D`,
    `stack01TwistRatio4D`, `stack01DiagWeight4D`):**
    Single `(0, 1)`-stack action flip `Δ_{t₀, x₀}`, twisted Wilson action on stack `(0, 0)`,
    twisted partition function `Z_tw`, twist ratio `ρ = Z_tw / Z`, and diagonal weight
    `W_diag = E_W [exp(+Δ_{0, 0})]`. -/
def stack01Delta4D {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {G : Type*} [Group G]
    (s : G → ℝ) (β : ℝ) (t₀ : ZMod (N 0)) (x₀ : ZMod (N 1)) (U : Link4D N → G) : ℝ :=
  2 * β * ∑ p ∈ Finset.univ.filter (fun q : Plaquette4D N ↦ isStack01Plaq t₀ x₀ q = true),
    s (plaquetteHolonomy4D U p)

def stack01TwistedAction4D {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {G : Type*} [Group G]
    (s : G → ℝ) (β : ℝ) (U : Link4D N → G) : ℝ :=
  wilsonAction4D s β U - stack01Delta4D s β 0 0 U

def stack01TwistedPartition4D (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] : ℝ :=
  ∫ U : Link4D N → G, Real.exp (stack01TwistedAction4D s β U) ∂(linkHaar4D G N)

def stack01TwistRatio4D (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] : ℝ :=
  stack01TwistedPartition4D G s β N / wilsonPartition4D G s β N

def stack01DiagWeight4D (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] : ℝ :=
  ymExpect4D G s β N (fun U ↦ Real.exp (stack01Delta4D s β 0 0 U))

private lemma wilsonAction4D_stack01FlipMap {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {G : Type*} [Group G] {z : G} (hzc : ∀ g : G, z * g = g * z) (hz2 : z * z = 1)
    {s : G → ℝ} (hs_odd : ∀ u : G, s (z * u) = -s u) (β : ℝ)
    (t₀ : ZMod (N 0)) (x₀ : ZMod (N 1)) (U : Link4D N → G) :
    wilsonAction4D s β (stack01FlipMap z t₀ x₀ U) =
      if (t₀, x₀) = (0, 0) then wilsonAction4D s β U
      else wilsonAction4D s β U - stack01Delta4D s β 0 0 U - stack01Delta4D s β t₀ x₀ U := by
  have hterm : ∀ p : Plaquette4D N,
      s (plaquetteHolonomy4D (stack01FlipMap z t₀ x₀ U) p) =
        s (plaquetteHolonomy4D U p) -
          (if xor (isStack01Plaq 0 0 p) (isStack01Plaq t₀ x₀ p) then
            2 * s (plaquetteHolonomy4D U p) else 0) := fun p ↦ by
    rw [plaquetteHolonomy4D_stack01FlipMap hzc hz2 t₀ x₀ U p]
    cases h : xor (isStack01Plaq 0 0 p) (isStack01Plaq t₀ x₀ p)
    · simp
    · simp only [↓reduceIte, hs_odd]; ring
  unfold wilsonAction4D stack01Delta4D
  simp_rw [hterm, Finset.sum_sub_distrib, mul_sub]
  split_ifs with h00
  · rcases Prod.mk.inj h00 with ⟨rfl, rfl⟩
    have hzero : (∑ p : Plaquette4D N,
        if xor (isStack01Plaq 0 0 p) (isStack01Plaq 0 0 p) then
          2 * s (plaquetteHolonomy4D U p) else 0) = 0 :=
      Finset.sum_eq_zero fun p _ ↦ by simp
    rw [hzero, mul_zero, sub_zero]
  · have hdisj : Disjoint
        (Finset.univ.filter (fun q : Plaquette4D N ↦ isStack01Plaq 0 0 q = true))
        (Finset.univ.filter (fun q : Plaquette4D N ↦ isStack01Plaq t₀ x₀ q = true)) := by
      rw [Finset.disjoint_filter]
      intro q _ h1 h2
      unfold isStack01Plaq at h1 h2
      rw [decide_eq_true_eq] at h1 h2
      exact h00 (Prod.ext (h2.2.1.symm.trans h1.2.1) (h2.2.2.symm.trans h1.2.2))
    have hsplit :
        (∑ p : Plaquette4D N,
          if xor (isStack01Plaq 0 0 p) (isStack01Plaq t₀ x₀ p) then
            2 * s (plaquetteHolonomy4D U p) else 0) =
        2 * (∑ p ∈ Finset.univ.filter (fun q : Plaquette4D N ↦ isStack01Plaq 0 0 q = true),
          s (plaquetteHolonomy4D U p)) +
        2 * (∑ p ∈ Finset.univ.filter (fun q : Plaquette4D N ↦ isStack01Plaq t₀ x₀ q = true),
          s (plaquetteHolonomy4D U p)) := by
      rw [← mul_add, ← Finset.sum_union hdisj, Finset.mul_sum, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun p _ ↦ rfl
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      cases h1 : isStack01Plaq 0 0 p <;> cases h2 : isStack01Plaq t₀ x₀ p
      · simp
      · simp
      · simp
      · exfalso
        unfold isStack01Plaq at h1 h2
        rw [decide_eq_true_eq] at h1 h2
        exact h00 (Prod.ext (h2.2.1.symm.trans h1.2.1) (h2.2.2.symm.trans h1.2.2))
    rw [hsplit]
    ring

private lemma stack01TwistedAction4D_flip {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {G : Type*} [Group G] {z : G} (hzc : ∀ g : G, z * g = g * z) (hz2 : z * z = 1)
    {s : G → ℝ} (hs_odd : ∀ u : G, s (z * u) = -s u) (β : ℝ)
    (t₀ : ZMod (N 0)) (x₀ : ZMod (N 1)) (U : Link4D N → G) :
    stack01TwistedAction4D s β (stack01FlipMap z t₀ x₀ U) =
      wilsonAction4D s β U - stack01Delta4D s β t₀ x₀ U := by
  unfold stack01TwistedAction4D
  rw [wilsonAction4D_stack01FlipMap hzc hz2 hs_odd β t₀ x₀ U]
  have hdel : stack01Delta4D s β 0 0 (stack01FlipMap z t₀ x₀ U) =
      if (t₀, x₀) = (0, 0) then stack01Delta4D s β 0 0 U else -stack01Delta4D s β 0 0 U := by
    unfold stack01Delta4D
    split_ifs with h00
    · rcases Prod.mk.inj h00 with ⟨rfl, rfl⟩
      congr 1
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [plaquetteHolonomy4D_stack01FlipMap hzc hz2 0 0 U p]
      simp
    · rw [← mul_neg, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [Finset.mem_filter] at hp
      have hp0 : isStack01Plaq 0 0 p = true := hp.2
      have hpt : isStack01Plaq t₀ x₀ p = false := by
        by_contra h
        have htrue : isStack01Plaq t₀ x₀ p = true := Bool.eq_true_of_not_eq_false h
        unfold isStack01Plaq at hp0 htrue
        rw [decide_eq_true_eq] at hp0 htrue
        exact h00 (Prod.ext (htrue.2.1.symm.trans hp0.2.1) (htrue.2.2.symm.trans hp0.2.2))
      rw [plaquetteHolonomy4D_stack01FlipMap hzc hz2 t₀ x₀ U p, hp0, hpt]
      simp [hs_odd]
  rw [hdel]
  split_ifs with h00
  · rcases Prod.mk.inj h00 with ⟨rfl, rfl⟩; rfl
  · ring

private lemma wilsonAction4D_double_flip {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {G : Type*} [Group G] {z : G} (hzc : ∀ g : G, z * g = g * z) (hz2 : z * z = 1)
    {s : G → ℝ} (hs_odd : ∀ u : G, s (z * u) = -s u) (β : ℝ)
    (t₁ t₂ : ZMod (N 0)) (x₁ x₂ : ZMod (N 1)) (U : Link4D N → G) :
    wilsonAction4D s β (stack01FlipMap z t₂ x₂ (stack01FlipMap z t₁ x₁ U)) =
      if (t₁, x₁) = (t₂, x₂) then wilsonAction4D s β U
      else wilsonAction4D s β U - stack01Delta4D s β t₁ x₁ U - stack01Delta4D s β t₂ x₂ U := by
  have hhol : ∀ p : Plaquette4D N,
      plaquetteHolonomy4D (stack01FlipMap z t₂ x₂ (stack01FlipMap z t₁ x₁ U)) p =
        if xor (isStack01Plaq t₁ x₁ p) (isStack01Plaq t₂ x₂ p) then
          z * plaquetteHolonomy4D U p
        else plaquetteHolonomy4D U p := fun p ↦ by
    rw [plaquetteHolonomy4D_stack01FlipMap hzc hz2 t₂ x₂ _ p,
      plaquetteHolonomy4D_stack01FlipMap hzc hz2 t₁ x₁ U p]
    cases isStack01Plaq 0 0 p <;> cases isStack01Plaq t₁ x₁ p <;> cases isStack01Plaq t₂ x₂ p <;>
      simp [← mul_assoc, hz2]
  have hterm : ∀ p : Plaquette4D N,
      s (plaquetteHolonomy4D (stack01FlipMap z t₂ x₂ (stack01FlipMap z t₁ x₁ U)) p) =
        s (plaquetteHolonomy4D U p) -
          (if xor (isStack01Plaq t₁ x₁ p) (isStack01Plaq t₂ x₂ p) then
            2 * s (plaquetteHolonomy4D U p) else 0) := fun p ↦ by
    rw [hhol p]
    cases xor (isStack01Plaq t₁ x₁ p) (isStack01Plaq t₂ x₂ p)
    · simp
    · simp only [↓reduceIte, hs_odd]; ring
  unfold wilsonAction4D stack01Delta4D
  simp_rw [hterm, Finset.sum_sub_distrib, mul_sub]
  split_ifs with heq
  · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    have hzero : (∑ p : Plaquette4D N,
        if xor (isStack01Plaq t₁ x₁ p) (isStack01Plaq t₁ x₁ p) then
          2 * s (plaquetteHolonomy4D U p) else 0) = 0 :=
      Finset.sum_eq_zero fun p _ ↦ by simp
    rw [hzero, mul_zero, sub_zero]
  · have hdisj : Disjoint
        (Finset.univ.filter (fun q : Plaquette4D N ↦ isStack01Plaq t₁ x₁ q = true))
        (Finset.univ.filter (fun q : Plaquette4D N ↦ isStack01Plaq t₂ x₂ q = true)) := by
      rw [Finset.disjoint_filter]
      intro q _ h1 h2
      unfold isStack01Plaq at h1 h2
      rw [decide_eq_true_eq] at h1 h2
      exact heq (Prod.ext (h1.2.1.symm.trans h2.2.1) (h1.2.2.symm.trans h2.2.2))
    have hsplit :
        (∑ p : Plaquette4D N,
          if xor (isStack01Plaq t₁ x₁ p) (isStack01Plaq t₂ x₂ p) then
            2 * s (plaquetteHolonomy4D U p) else 0) =
        2 * (∑ p ∈ Finset.univ.filter (fun q : Plaquette4D N ↦ isStack01Plaq t₁ x₁ q = true),
          s (plaquetteHolonomy4D U p)) +
        2 * (∑ p ∈ Finset.univ.filter (fun q : Plaquette4D N ↦ isStack01Plaq t₂ x₂ q = true),
          s (plaquetteHolonomy4D U p)) := by
      rw [← mul_add, ← Finset.sum_union hdisj, Finset.mul_sum, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun p _ ↦ rfl
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      cases h1 : isStack01Plaq t₁ x₁ p <;> cases h2 : isStack01Plaq t₂ x₂ p
      · simp
      · simp
      · simp
      · exfalso
        unfold isStack01Plaq at h1 h2
        rw [decide_eq_true_eq] at h1 h2
        exact heq (Prod.ext (h1.2.1.symm.trans h2.2.1) (h1.2.2.symm.trans h2.2.2))
    rw [hsplit]
    ring

private def shift01Site {N : Fin 4 → ℕ} (a₀ : ZMod (N 0)) (a₁ : ZMod (N 1))
    (x : Site4D N) : Site4D N :=
  Function.update (Function.update x 0 (x 0 + a₀)) 1 (x 1 + a₁)

private lemma shift01Site_shiftSite4D {N : Fin 4 → ℕ} (a₀ : ZMod (N 0)) (a₁ : ZMod (N 1))
    (x : Site4D N) (μ : Fin 4) :
    shift01Site a₀ a₁ (shiftSite4D x μ) = shiftSite4D (shift01Site a₀ a₁ x) μ := by
  ext α
  fin_cases α <;> fin_cases μ <;> simp [shift01Site, shiftSite4D, add_assoc, add_comm]

private def shift01LinkEquiv {N : Fin 4 → ℕ} (a₀ : ZMod (N 0)) (a₁ : ZMod (N 1)) :
    Link4D N ≃ Link4D N where
  toFun e := (shift01Site a₀ a₁ e.1, e.2)
  invFun e := (shift01Site (-a₀) (-a₁) e.1, e.2)
  left_inv e := Prod.ext (funext fun α ↦ by fin_cases α <;> simp [shift01Site]) rfl
  right_inv e := Prod.ext (funext fun α ↦ by fin_cases α <;> simp [shift01Site]) rfl

private def shift01PlaqEquiv {N : Fin 4 → ℕ} (a₀ : ZMod (N 0)) (a₁ : ZMod (N 1)) :
    Plaquette4D N ≃ Plaquette4D N where
  toFun p := (shift01Site a₀ a₁ p.1, p.2)
  invFun p := (shift01Site (-a₀) (-a₁) p.1, p.2)
  left_inv p := Prod.ext (funext fun α ↦ by fin_cases α <;> simp [shift01Site]) rfl
  right_inv p := Prod.ext (funext fun α ↦ by fin_cases α <;> simp [shift01Site]) rfl

private def shift01Conf {N : Fin 4 → ℕ} {G : Type*} (a₀ : ZMod (N 0)) (a₁ : ZMod (N 1))
    (U : Link4D N → G) : Link4D N → G :=
  fun e ↦ U (shift01LinkEquiv a₀ a₁ e)

private lemma measurePreserving_shift01Conf (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (a₀ : ZMod (N 0)) (a₁ : ZMod (N 1)) :
    MeasurePreserving (shift01Conf (G := G) a₀ a₁) (linkHaar4D G N) (linkHaar4D G N) := by
  have hmeas : Measurable (shift01Conf (G := G) a₀ a₁) :=
    measurable_pi_iff.mpr fun e ↦ measurable_pi_apply (shift01LinkEquiv a₀ a₁ e)
  refine ⟨hmeas, ?_⟩
  unfold linkHaar4D
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : (shift01Conf (G := G) a₀ a₁) ⁻¹' (Set.univ.pi s) =
      Set.univ.pi (fun e : Link4D N ↦ s ((shift01LinkEquiv a₀ a₁).symm e)) := by
    ext U
    simp only [Set.mem_preimage, Set.mem_univ_pi, shift01Conf]
    constructor
    · intro h e
      simpa using h ((shift01LinkEquiv a₀ a₁).symm e)
    · intro h e
      simpa using h (shift01LinkEquiv a₀ a₁ e)
  rw [hpre, Measure.pi_pi]
  exact Equiv.prod_comp (shift01LinkEquiv a₀ a₁).symm (fun e ↦ probHaar G (s e))

private lemma shift01Conf_stack01Delta4D {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {G : Type*} [Group G] (s : G → ℝ) (β : ℝ) (a₀ : ZMod (N 0)) (a₁ : ZMod (N 1))
    (U : Link4D N → G) :
    stack01Delta4D s β 0 0 (shift01Conf a₀ a₁ U) = stack01Delta4D s β a₀ a₁ U := by
  unfold stack01Delta4D
  congr 1
  refine Finset.sum_bij (fun p _ ↦ shift01PlaqEquiv a₀ a₁ p) ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter] at hp ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    unfold isStack01Plaq at hp ⊢
    rw [decide_eq_true_eq] at hp ⊢
    refine ⟨hp.2.1, ?_, ?_⟩
    · simp [shift01PlaqEquiv, shift01Site, hp.2.2.1]
    · simp [shift01PlaqEquiv, shift01Site, hp.2.2.2]
  · intro p₁ _ p₂ _ h
    exact (shift01PlaqEquiv a₀ a₁).injective h
  · intro q hq
    rw [Finset.mem_filter] at hq
    refine ⟨(shift01PlaqEquiv a₀ a₁).symm q, ?_, (shift01PlaqEquiv a₀ a₁).apply_symm_apply q⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    unfold isStack01Plaq at hq ⊢
    rw [decide_eq_true_eq] at hq ⊢
    refine ⟨hq.2.1, ?_, ?_⟩
    · simp [shift01PlaqEquiv, shift01Site, hq.2.2.1]
    · simp [shift01PlaqEquiv, shift01Site, hq.2.2.2]
  · intro p _
    congr 1
    unfold plaquetteHolonomy4D shift01Conf
    change U (shift01Site a₀ a₁ p.1, p.2.1.1) *
        U (shift01Site a₀ a₁ (shiftSite4D p.1 p.2.1.1), p.2.1.2) *
        (U (shift01Site a₀ a₁ (shiftSite4D p.1 p.2.1.2), p.2.1.1))⁻¹ *
        (U (shift01Site a₀ a₁ p.1, p.2.1.2))⁻¹ =
      U (shift01Site a₀ a₁ p.1, p.2.1.1) *
        U (shiftSite4D (shift01Site a₀ a₁ p.1) p.2.1.1, p.2.1.2) *
        (U (shiftSite4D (shift01Site a₀ a₁ p.1) p.2.1.2, p.2.1.1))⁻¹ *
        (U (shift01Site a₀ a₁ p.1, p.2.1.2))⁻¹
    rw [shift01Site_shiftSite4D, shift01Site_shiftSite4D]

private lemma shift01Conf_wilsonAction4D {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {G : Type*} [Group G] (s : G → ℝ) (β : ℝ) (a₀ : ZMod (N 0)) (a₁ : ZMod (N 1))
    (U : Link4D N → G) :
    wilsonAction4D s β (shift01Conf a₀ a₁ U) = wilsonAction4D s β U := by
  unfold wilsonAction4D
  congr 1
  conv_rhs => rw [← Equiv.sum_comp (shift01PlaqEquiv a₀ a₁)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  congr 1
  unfold plaquetteHolonomy4D shift01Conf
  change U (shift01Site a₀ a₁ p.1, p.2.1.1) *
      U (shift01Site a₀ a₁ (shiftSite4D p.1 p.2.1.1), p.2.1.2) *
      (U (shift01Site a₀ a₁ (shiftSite4D p.1 p.2.1.2), p.2.1.1))⁻¹ *
      (U (shift01Site a₀ a₁ p.1, p.2.1.2))⁻¹ =
    U (shift01Site a₀ a₁ p.1, p.2.1.1) *
      U (shiftSite4D (shift01Site a₀ a₁ p.1) p.2.1.1, p.2.1.2) *
      (U (shiftSite4D (shift01Site a₀ a₁ p.1) p.2.1.2, p.2.1.1))⁻¹ *
      (U (shift01Site a₀ a₁ p.1, p.2.1.2))⁻¹
  rw [shift01Site_shiftSite4D, shift01Site_shiftSite4D]

/-- **`MMTW2e` (`fourDim_disjointStack_twistRatio_quadratic` — Exact 4D Disjoint-Stack
    Self-Consistent Quadratic Theorem):**
    For EVERY compact topological group `G`, EVERY central involution `z : G` (`z * z = 1`,
    `∀ g, z * g = g * z`), EVERY continuous `z`-odd class function `s : G → ℝ`
    (`s (z * u) = -s u`), EVERY periodic 4D lattice `N` (`∀ μ, NeZero (N μ)`), and EVERY `β : ℝ`:
    with `M := N 0 * N 1`, `ρ := stack01TwistRatio4D G s β N`, and
    `W_diag := stack01DiagWeight4D G s β N`:
    1. `0 < ρ` and `0 < W_diag`;
    2. `1 ≤ (1 - 1 / (M : ℝ)) * ρ ^ 2 + (W_diag / (M : ℝ)) * ρ`;
    3. `2 / (W_diag / (M : ℝ) + Real.sqrt ((W_diag / (M : ℝ)) ^ 2 + 4 * (1 - 1 / (M : ℝ)))) ≤ ρ`. -/
theorem fourDim_disjointStack_twistRatio_quadratic
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {z : G} (hzc : ∀ g : G, z * g = g * z) (hz2 : z * z = 1)
    {s : G → ℝ} (hs : Continuous s) (hs_odd : ∀ u : G, s (z * u) = -s u)
    (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    let M : ℕ := N 0 * N 1
    let ρ : ℝ := stack01TwistRatio4D G s β N
    let W_diag : ℝ := stack01DiagWeight4D G s β N
    0 < ρ ∧ 0 < W_diag ∧
    1 ≤ (1 - 1 / (M : ℝ)) * ρ ^ 2 + (W_diag / (M : ℝ)) * ρ ∧
    2 / (W_diag / (M : ℝ) +
      Real.sqrt ((W_diag / (M : ℝ)) ^ 2 + 4 * (1 - 1 / (M : ℝ)))) ≤ ρ := by
  let M : ℕ := N 0 * N 1
  have hM_pos : 0 < M :=
    Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne (N 0))) (Nat.pos_of_ne_zero (NeZero.ne (N 1)))
  have hdel_cont : ∀ (t₀ : ZMod (N 0)) (x₀ : ZMod (N 1)),
      Continuous (stack01Delta4D (N := N) (G := G) s β t₀ x₀) := fun t₀ x₀ ↦
    continuous_const.mul (continuous_finsetSum _ fun p _ ↦
      hs.comp (continuous_plaquetteHolonomy4D G p))
  have hW_cont : Continuous (wilsonBoltzmann4D (N := N) s β) :=
    continuous_wilsonBoltzmann4D G hs β
  have hWtw_cont : Continuous (fun U : Link4D N → G ↦
      Real.exp (stack01TwistedAction4D s β U)) := by
    unfold stack01TwistedAction4D
    exact Real.continuous_exp.comp
      ((continuous_const.mul (continuous_finsetSum _ fun p _ ↦
        hs.comp (continuous_plaquetteHolonomy4D G p))).sub (hdel_cont 0 0))
  have hZ_pos : 0 < wilsonPartition4D G s β N := wilsonPartition4D_pos G hs β N
  have hZtw_pos : 0 < stack01TwistedPartition4D G s β N := by
    obtain ⟨U₀, _, hU₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hWtw_cont.continuousOn
    have hmono := integral_mono (integrable_const _)
      (integrable_continuous_linkHaar4D G hWtw_cont) (fun U ↦ hU₀ (Set.mem_univ U))
    simp only [integral_const, probReal_univ, one_smul] at hmono
    exact lt_of_lt_of_le (Real.exp_pos _) hmono
  have hρ_pos : 0 < stack01TwistRatio4D G s β N := div_pos hZtw_pos hZ_pos
  have hWd_pos : 0 < stack01DiagWeight4D G s β N := by
    unfold stack01DiagWeight4D ymExpect4D
    refine div_pos ?_ hZ_pos
    have hcont_d : Continuous (fun U : Link4D N → G ↦
        wilsonBoltzmann4D s β U * Real.exp (stack01Delta4D s β 0 0 U)) :=
      hW_cont.mul (Real.continuous_exp.comp (hdel_cont 0 0))
    obtain ⟨U₀, _, hU₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont_d.continuousOn
    have hmono := integral_mono (integrable_const _)
      (integrable_continuous_linkHaar4D G hcont_d) (fun U ↦ hU₀ (Set.mem_univ U))
    simp only [integral_const, probReal_univ, one_smul] at hmono
    exact lt_of_lt_of_le (mul_pos (wilsonBoltzmann4D_pos s β U₀) (Real.exp_pos _)) hmono
  -- Index the `M = N 0 * N 1` stack coordinates by `Fin M ≃ ZMod (N 0) × ZMod (N 1)`:
  have hcard : Fintype.card (ZMod (N 0) × ZMod (N 1)) = M := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card]
  let idxE : Fin M ≃ ZMod (N 0) × ZMod (N 1) := (Fintype.equivFinOfCardEq hcard).symm
  let flipHomeo : ZMod (N 0) × ZMod (N 1) → (Link4D N → G) ≃ₜ (Link4D N → G) := fun tx ↦
    { toFun := stack01FlipMap z tx.1 tx.2
      invFun := stack01FlipMap z tx.1 tx.2
      left_inv := stack01FlipMap_involutive hz2 tx.1 tx.2
      right_inv := stack01FlipMap_involutive hz2 tx.1 tx.2
      continuous_toFun := continuous_pi fun e ↦ by
        unfold stack01FlipMap
        cases stack01FlipMask tx.1 tx.2 e
        · exact continuous_apply e
        · exact continuous_const.mul (continuous_apply e)
      continuous_invFun := continuous_pi fun e ↦ by
        unfold stack01FlipMap
        cases stack01FlipMask tx.1 tx.2 e
        · exact continuous_apply e
        · exact continuous_const.mul (continuous_apply e) }
  let Φ : Fin M → (Link4D N → G) ≃ᵐ (Link4D N → G) := fun m ↦
    (flipHomeo (idxE m)).toMeasurableEquiv
  have hmp : ∀ m : Fin M, MeasurePreserving (Φ m) (linkHaar4D G N) (linkHaar4D G N) := by
    intro m
    have heq : (Φ m : (Link4D N → G) → (Link4D N → G)) =
        fun U e ↦
          (if stack01FlipMask (idxE m).1 (idxE m).2 e then fun u ↦ z * u else id) (U e) := by
      funext U e
      change stack01FlipMap z (idxE m).1 (idxE m).2 U e = _
      unfold stack01FlipMap
      cases stack01FlipMask (idxE m).1 (idxE m).2 e <;> rfl
    rw [heq]
    unfold linkHaar4D
    refine MeasureTheory.measurePreserving_pi (fun _ : Link4D N ↦ probHaar G)
      (fun _ : Link4D N ↦ probHaar G) fun e ↦ ?_
    cases stack01FlipMask (idxE m).1 (idxE m).2 e
    · exact MeasurePreserving.id _
    · exact ⟨measurable_const_mul z, probHaar_mul_left G z⟩
  have hpair_int : ∀ m k : Fin M,
      Integrable (fun V : Link4D N → G ↦
        wilsonBoltzmann4D s β ((Φ m).symm V) * wilsonBoltzmann4D s β ((Φ k).symm V) /
          Real.exp (stack01TwistedAction4D s β V)) (linkHaar4D G N) := fun m k ↦ by
    refine integrable_continuous_linkHaar4D G ?_
    exact ((hW_cont.comp (flipHomeo (idxE m)).continuous_invFun).mul
      (hW_cont.comp (flipHomeo (idxE k)).continuous_invFun)).div hWtw_cont
      (fun V ↦ (Real.exp_pos _).ne')
  have hsm := multiMap_secondMoment_twistRatio_ge (linkHaar4D G N)
    (wilsonBoltzmann4D_pos s β) (fun V ↦ Real.exp_pos _)
    (integrable_continuous_linkHaar4D G hW_cont) (integrable_continuous_linkHaar4D G hWtw_cont)
    hZ_pos hZtw_pos Φ hmp hpair_int
  -- Evaluate `R m m = W_diag` and `R m k = ρ` (`m ≠ k`) by `(0, 1)`-translation invariance:
  have hshift_eval : ∀ (a₀ : ZMod (N 0)) (a₁ : ZMod (N 1)) (c : ℝ),
      (∫ U : Link4D N → G,
        wilsonBoltzmann4D s β U * Real.exp (c * stack01Delta4D s β a₀ a₁ U)
        ∂(linkHaar4D G N)) =
      ∫ U : Link4D N → G,
        wilsonBoltzmann4D s β U * Real.exp (c * stack01Delta4D s β 0 0 U)
        ∂(linkHaar4D G N) := by
    intro a₀ a₁ c
    let me : (Link4D N → G) ≃ᵐ (Link4D N → G) :=
      { toFun := shift01Conf a₀ a₁
        invFun := shift01Conf (-a₀) (-a₁)
        left_inv := fun U ↦ funext fun e ↦ by
          unfold shift01Conf
          congr 1
          exact Prod.ext (funext fun α ↦ by
            fin_cases α <;> simp [shift01LinkEquiv, shift01Site]) rfl
        right_inv := fun U ↦ funext fun e ↦ by
          unfold shift01Conf
          congr 1
          exact Prod.ext (funext fun α ↦ by
            fin_cases α <;> simp [shift01LinkEquiv, shift01Site]) rfl
        measurable_toFun := (measurePreserving_shift01Conf G a₀ a₁).measurable
        measurable_invFun := (measurePreserving_shift01Conf G (-a₀) (-a₁)).measurable }
    have hmp_s : MeasurePreserving me (linkHaar4D G N) (linkHaar4D G N) :=
      measurePreserving_shift01Conf G a₀ a₁
    let g0 : (Link4D N → G) → ℝ := fun U ↦
      wilsonBoltzmann4D s β U * Real.exp (c * stack01Delta4D s β 0 0 U)
    have hchg : (∫ U, g0 U ∂(linkHaar4D G N)) = ∫ U, g0 (me U) ∂(linkHaar4D G N) := by
      calc (∫ U, g0 U ∂(linkHaar4D G N))
          = ∫ U, g0 U ∂(Measure.map me (linkHaar4D G N)) := by rw [hmp_s.map_eq]
        _ = ∫ U, g0 (me U) ∂(linkHaar4D G N) := me.measurableEmbedding.integral_map g0
    rw [hchg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    change wilsonBoltzmann4D s β U * Real.exp (c * stack01Delta4D s β a₀ a₁ U) =
      wilsonBoltzmann4D s β (shift01Conf a₀ a₁ U) *
        Real.exp (c * stack01Delta4D s β 0 0 (shift01Conf a₀ a₁ U))
    unfold wilsonBoltzmann4D
    rw [shift01Conf_wilsonAction4D, shift01Conf_stack01Delta4D]
  have hdiag : ∀ m : Fin M,
      (∫ U : Link4D N → G,
        wilsonBoltzmann4D s β U *
          (wilsonBoltzmann4D s β ((Φ m).symm (Φ m U)) /
            Real.exp (stack01TwistedAction4D s β (Φ m U))) ∂(linkHaar4D G N)) /
        wilsonPartition4D G s β N ≤ stack01DiagWeight4D G s β N := by
    intro m
    have hpt : ∀ U : Link4D N → G,
        wilsonBoltzmann4D s β U *
          (wilsonBoltzmann4D s β ((Φ m).symm (Φ m U)) /
            Real.exp (stack01TwistedAction4D s β (Φ m U))) =
        wilsonBoltzmann4D s β U *
          Real.exp ((1 : ℝ) * stack01Delta4D s β (idxE m).1 (idxE m).2 U) := fun U ↦ by
      rw [(Φ m).symm_apply_apply U]
      change wilsonBoltzmann4D s β U *
          (Real.exp (wilsonAction4D s β U) /
            Real.exp (stack01TwistedAction4D s β (stack01FlipMap z (idxE m).1 (idxE m).2 U))) = _
      rw [stack01TwistedAction4D_flip hzc hz2 hs_odd β, ← Real.exp_sub]
      congr 2; ring
    simp_rw [hpt]
    rw [hshift_eval (idxE m).1 (idxE m).2 1]
    simp only [one_mul]
    exact le_refl _
  have hoff : ∀ m k : Fin M, m ≠ k →
      (∫ U : Link4D N → G,
        wilsonBoltzmann4D s β U *
          (wilsonBoltzmann4D s β ((Φ k).symm (Φ m U)) /
            Real.exp (stack01TwistedAction4D s β (Φ m U))) ∂(linkHaar4D G N)) /
        wilsonPartition4D G s β N ≤ stack01TwistRatio4D G s β N := by
    intro m k hmk
    have hne : idxE m ≠ idxE k := fun h ↦ hmk (idxE.injective h)
    have hpt : ∀ U : Link4D N → G,
        wilsonBoltzmann4D s β U *
          (wilsonBoltzmann4D s β ((Φ k).symm (Φ m U)) /
            Real.exp (stack01TwistedAction4D s β (Φ m U))) =
        wilsonBoltzmann4D s β U *
          Real.exp ((-1 : ℝ) * stack01Delta4D s β (idxE k).1 (idxE k).2 U) := fun U ↦ by
      change wilsonBoltzmann4D s β U *
          (Real.exp (wilsonAction4D s β
            (stack01FlipMap z (idxE k).1 (idxE k).2 (stack01FlipMap z (idxE m).1 (idxE m).2 U))) /
            Real.exp (stack01TwistedAction4D s β (stack01FlipMap z (idxE m).1 (idxE m).2 U))) = _
      rw [wilsonAction4D_double_flip hzc hz2 hs_odd β, ite_eq_right hne,
        stack01TwistedAction4D_flip hzc hz2 hs_odd β, ← Real.exp_sub]
      congr 2; ring
    simp_rw [hpt]
    rw [hshift_eval (idxE k).1 (idxE k).2 (-1)]
    have htw_eq : ∀ U : Link4D N → G,
        wilsonBoltzmann4D s β U * Real.exp ((-1 : ℝ) * stack01Delta4D s β 0 0 U) =
          Real.exp (stack01TwistedAction4D s β U) := fun U ↦ by
      unfold wilsonBoltzmann4D stack01TwistedAction4D
      rw [← Real.exp_add]; congr 1; ring
    simp_rw [htw_eq]
    exact le_refl _
  have hmain := multiMap_uniform_selfConsistent_quadratic_and_lowerBound hM_pos hρ_pos hWd_pos
    hdiag hoff hsm
  exact ⟨hρ_pos, hWd_pos, hmain.1, hmain.2.1⟩

/-! ## Section 3 (`MMTW3`): Wall-Stiffening Exact Derivative & Elongated-Slab Regime -/

/-- **`MMTW3a` (`wallStiffenedPartition4D` & `wallStiffenedTwistRatio_hasDerivAt`):**
    Exact `Reading Log §61.8` derivative identity for stiffening any subset of plaquettes `S_w`
    by coupling increment `δ` (`w_δ = β + δ` on `S_w`):
    `d/dδ [log (Z_tw(δ) / Z(δ))] = ⟨S_w⟩_{tw, δ} - ⟨S_w⟩_δ`.
    (Per `§61.8(4)`, this exact identity does NOT claim a hot-side sign!) -/
theorem wallStiffenedTwistRatio_hasDerivAt
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {S₀ S_tw S_w : (Link4D N → G) → ℝ}
    (hS₀ : Continuous S₀) (hStw : Continuous S_tw) (hSw : Continuous S_w) (δ : ℝ) :
    let Z : ℝ → ℝ := fun t ↦ ∫ U, Real.exp (S₀ U + t * S_w U) ∂(linkHaar4D G N)
    let Z_tw : ℝ → ℝ := fun t ↦ ∫ U, Real.exp (S_tw U + t * S_w U) ∂(linkHaar4D G N)
    let E_w : ℝ := (∫ U, Real.exp (S₀ U + δ * S_w U) * S_w U ∂(linkHaar4D G N)) / Z δ
    let E_tw : ℝ := (∫ U, Real.exp (S_tw U + δ * S_w U) * S_w U ∂(linkHaar4D G N)) / Z_tw δ
    HasDerivAt (fun t ↦ Real.log (Z_tw t / Z t)) (E_tw - E_w) δ := by
  have hlog_deriv : ∀ {A : (Link4D N → G) → ℝ}, Continuous A →
      HasDerivAt (fun t ↦ Real.log (∫ U, Real.exp (A U + t * S_w U) ∂(linkHaar4D G N)))
        ((∫ U, Real.exp (A U + δ * S_w U) * S_w U ∂(linkHaar4D G N)) /
          (∫ U, Real.exp (A U + δ * S_w U) ∂(linkHaar4D G N))) δ := by
    intro A hA
    obtain ⟨U_A, _, hU_A⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
      (continuous_abs.comp hA).continuousOn
    obtain ⟨U_w, _, hU_w⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
      (continuous_abs.comp hSw).continuousOn
    set BA : ℝ := |A U_A|
    set Bw : ℝ := |S_w U_w|
    have hBA : ∀ U, |A U| ≤ BA := fun U ↦ hU_A (Set.mem_univ U)
    have hBw : ∀ U, |S_w U| ≤ Bw := fun U ↦ hU_w (Set.mem_univ U)
    set C_dom : ℝ := Real.exp (BA + (|δ| + 1) * Bw) * Bw
    have hdZ :
        HasDerivAt (fun t ↦ ∫ U, Real.exp (A U + t * S_w U) ∂(linkHaar4D G N))
          (∫ U, Real.exp (A U + δ * S_w U) * S_w U ∂(linkHaar4D G N)) δ :=
      (hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (μ := linkHaar4D G N)
        (F := fun t U ↦ Real.exp (A U + t * S_w U))
        (F' := fun t U ↦ Real.exp (A U + t * S_w U) * S_w U)
        (x₀ := δ) (bound := fun _ ↦ C_dom)
        (Metric.ball_mem_nhds δ one_pos)
        (Filter.Eventually.of_forall fun t ↦
          (Real.continuous_exp.comp (hA.add (continuous_const.mul hSw))).aestronglyMeasurable)
        (integrable_continuous_linkHaar4D G
          (Real.continuous_exp.comp (hA.add (continuous_const.mul hSw))))
        (((Real.continuous_exp.comp (hA.add (continuous_const.mul hSw))).mul
          hSw).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun U t ht ↦ by
          rw [Metric.mem_ball, Real.dist_eq] at ht
          have ht_abs : |t| ≤ |δ| + 1 := by linarith [abs_sub_abs_le_abs_sub t δ]
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          have hexp : Real.exp (A U + t * S_w U) ≤ Real.exp (BA + (|δ| + 1) * Bw) := by
            refine Real.exp_le_exp.mpr ?_
            have h1 : A U ≤ BA := (le_abs_self _).trans (hBA U)
            have h2 : t * S_w U ≤ (|δ| + 1) * Bw :=
              (le_abs_self _).trans (by
                rw [abs_mul]
                exact mul_le_mul ht_abs (hBw U) (abs_nonneg _) (by positivity))
            linarith
          exact mul_le_mul hexp (hBw U) (abs_nonneg _) (Real.exp_pos _).le)
        (integrable_const C_dom)
        (Filter.Eventually.of_forall fun U t _ ↦ by
          have hd : HasDerivAt (fun τ ↦ A U + τ * S_w U) (S_w U) t := by
            simpa using ((hasDerivAt_id t).mul_const (S_w U)).const_add (A U)
          exact hd.exp)).2
    have hZ_pos : 0 < ∫ U, Real.exp (A U + δ * S_w U) ∂(linkHaar4D G N) := by
      have hcont : Continuous (fun U : Link4D N → G ↦ Real.exp (A U + δ * S_w U)) :=
        Real.continuous_exp.comp (hA.add (continuous_const.mul hSw))
      obtain ⟨U₀, _, hU₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont.continuousOn
      have hmono := integral_mono (integrable_const _) (integrable_continuous_linkHaar4D G hcont)
        (fun U ↦ hU₀ (Set.mem_univ U))
      simp only [integral_const, probReal_univ, one_smul] at hmono
      exact lt_of_lt_of_le (Real.exp_pos _) hmono
    exact hdZ.log hZ_pos.ne'
  have h1 := hlog_deriv hStw
  have h2 := hlog_deriv hS₀
  have hZpos_all : ∀ {A : (Link4D N → G) → ℝ}, Continuous A → ∀ t : ℝ,
      0 < ∫ U, Real.exp (A U + t * S_w U) ∂(linkHaar4D G N) := fun {A} hA t ↦ by
    have hcont : Continuous (fun U : Link4D N → G ↦ Real.exp (A U + t * S_w U)) :=
      Real.continuous_exp.comp (hA.add (continuous_const.mul hSw))
    obtain ⟨U₀, _, hU₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont.continuousOn
    have hmono := integral_mono (integrable_const _) (integrable_continuous_linkHaar4D G hcont)
      (fun U ↦ hU₀ (Set.mem_univ U))
    simp only [integral_const, probReal_univ, one_smul] at hmono
    exact lt_of_lt_of_le (Real.exp_pos _) hmono
  have heq : (fun t ↦ Real.log ((∫ U, Real.exp (S_tw U + t * S_w U) ∂(linkHaar4D G N)) /
      (∫ U, Real.exp (S₀ U + t * S_w U) ∂(linkHaar4D G N)))) =
      fun t ↦ Real.log (∫ U, Real.exp (S_tw U + t * S_w U) ∂(linkHaar4D G N)) -
        Real.log (∫ U, Real.exp (S₀ U + t * S_w U) ∂(linkHaar4D G N)) :=
    funext fun t ↦ Real.log_div (hZpos_all hStw t).ne' (hZpos_all hS₀ t).ne'
  dsimp only
  rw [heq]
  exact h1.sub h2

/-- **`MMTW3b` (`elongatedSlab_twistRatio_tendsto_one`):**
    On fixed transverse cross-section `(N₂, N₃)` and coupling `β`, the diagonal stack weight
    `W_diag` is uniformly bounded by `exp (2 * |β| * B * N₂ * N₃)` independent of `(N₀, N₁)`.
    Hence for EVERY `ε > 0`, taking `N₀ * N₁` sufficiently large unconditionally forces
    `1 - ε ≤ stack01TwistRatio4D G s β ![N₀, N₁, N₂, N₃]`.
    (Candor: holds for every compact group with central involution — including abelian `U(1)` and
    `ℤ₂` — on elongated slabs; symmetric `N⁴` cubes at large bare `β` still have `W_diag` growing
    exponentially in `N₂ * N₃`.) -/
theorem elongatedSlab_twistRatio_tendsto_one
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {z : G} (hzc : ∀ g : G, z * g = g * z) (hz2 : z * z = 1)
    {s : G → ℝ} (hs : Continuous s) (hs_odd : ∀ u : G, s (z * u) = -s u)
    {B : ℝ} (hB : ∀ u : G, |s u| ≤ B) (hB0 : 0 ≤ B)
    (β : ℝ) (N₂ N₃ : ℕ) [NeZero N₂] [NeZero N₃]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (N₀ N₁ : ℕ) [NeZero N₀] [NeZero N₁], M₀ ≤ N₀ * N₁ →
      let N : Fin 4 → ℕ := ![N₀, N₁, N₂, N₃]
      let _ : ∀ μ, NeZero (N μ) := fun μ ↦ by fin_cases μ <;> dsimp [N] <;> infer_instance
      1 - ε ≤ stack01TwistRatio4D G s β N := by
  set C_slab : ℝ := Real.exp (2 * |β| * B * ((N₂ : ℝ) * (N₃ : ℝ)))
  have hC_pos : 0 < C_slab := Real.exp_pos _
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt ((C_slab + 1) / ε)
  refine ⟨max M₀ 1, by omega, fun N₀ N₁ _ _ hge ↦ ?_⟩
  let N : Fin 4 → ℕ := ![N₀, N₁, N₂, N₃]
  let _ : ∀ μ, NeZero (N μ) := fun μ ↦ by fin_cases μ <;> dsimp [N] <;> infer_instance
  have hq := fourDim_disjointStack_twistRatio_quadratic G hzc hz2 hs hs_odd β N
  -- Uniform bound `stack01DiagWeight4D G s β N ≤ C_slab`:
  have hcard_stack :
      ((Finset.univ.filter (fun q : Plaquette4D N ↦ isStack01Plaq 0 0 q = true)).card : ℝ) ≤
        (N₂ : ℝ) * (N₃ : ℝ) := by
    let f : ZMod (N 2) × ZMod (N 3) → Plaquette4D N := fun ab ↦
      (fun μ : Fin 4 ↦
        match μ with
        | ⟨0, _⟩ => (0 : ZMod (N 0))
        | ⟨1, _⟩ => (0 : ZMod (N 1))
        | ⟨2, _⟩ => ab.1
        | ⟨3, _⟩ => ab.2,
       ⟨(0, 1), by decide⟩)
    have hsub :
        Finset.univ.filter (fun q : Plaquette4D N ↦ isStack01Plaq 0 0 q = true) ⊆
          Finset.univ.image f := by
      intro q hq
      rw [Finset.mem_filter] at hq
      unfold isStack01Plaq at hq
      rw [decide_eq_true_eq] at hq
      rw [Finset.mem_image]
      refine ⟨(q.1 2, q.1 3), Finset.mem_univ _, ?_⟩
      rcases q with ⟨x, ⟨⟨α, γ⟩, hαγ⟩⟩
      dsimp only at hq
      rcases Prod.mk.inj hq.2.1 with ⟨rfl, rfl⟩
      refine Prod.ext ?_ rfl
      funext μ
      fin_cases μ
      · exact hq.2.2.1.symm
      · exact hq.2.2.2.symm
      · rfl
      · rfl
    have hle_nat := (Finset.card_le_card hsub).trans Finset.card_image_le
    have hcard_prod : (Finset.univ : Finset (ZMod (N 2) × ZMod (N 3))).card = N₂ * N₃ := by
      rw [Finset.card_univ, Fintype.card_prod, ZMod.card, ZMod.card]
      rfl
    rw [hcard_prod] at hle_nat
    exact_mod_cast hle_nat
  have hWd_le : stack01DiagWeight4D G s β N ≤ C_slab := by
    unfold stack01DiagWeight4D ymExpect4D
    rw [div_le_iff₀ (wilsonPartition4D_pos G hs β N)]
    have hpt : ∀ U : Link4D N → G,
        wilsonBoltzmann4D s β U * Real.exp (stack01Delta4D s β 0 0 U) ≤
          C_slab * wilsonBoltzmann4D s β U := fun U ↦ by
      rw [mul_comm C_slab]
      refine mul_le_mul_of_nonneg_left ?_ (wilsonBoltzmann4D_pos s β U).le
      refine Real.exp_le_exp.mpr ?_
      unfold stack01Delta4D
      set F0 := Finset.univ.filter (fun q : Plaquette4D N ↦ isStack01Plaq 0 0 q = true)
      calc 2 * β * ∑ p ∈ F0, s (plaquetteHolonomy4D U p)
          ≤ |2 * β * ∑ p ∈ F0, s (plaquetteHolonomy4D U p)| := le_abs_self _
        _ = 2 * |β| * |∑ p ∈ F0, s (plaquetteHolonomy4D U p)| := by
            rw [abs_mul, abs_mul, abs_of_pos two_pos]
        _ ≤ 2 * |β| * ((F0.card : ℝ) * B) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            calc |∑ p ∈ F0, s (plaquetteHolonomy4D U p)|
                ≤ ∑ p ∈ F0, |s (plaquetteHolonomy4D U p)| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _p ∈ F0, B := Finset.sum_le_sum fun p _ ↦ hB _
              _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 2 * |β| * (((N₂ : ℝ) * (N₃ : ℝ)) * B) := by
            refine mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hcard_stack hB0) (by positivity)
        _ = 2 * |β| * B * ((N₂ : ℝ) * (N₃ : ℝ)) := by ring
    have hint1 : Integrable (fun U : Link4D N → G ↦
        wilsonBoltzmann4D s β U * Real.exp (stack01Delta4D s β 0 0 U)) (linkHaar4D G N) :=
      integrable_continuous_linkHaar4D G ((continuous_wilsonBoltzmann4D G hs β).mul
        (Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun p _ ↦
          hs.comp (continuous_plaquetteHolonomy4D G p)))))
    have hint2 : Integrable (fun U : Link4D N → G ↦ C_slab * wilsonBoltzmann4D s β U)
        (linkHaar4D G N) :=
      (integrable_continuous_linkHaar4D G (continuous_wilsonBoltzmann4D G hs β)).const_mul C_slab
    have hm := integral_mono hint1 hint2 hpt
    rw [integral_const_mul] at hm
    unfold wilsonPartition4D
    exact hm
  set ρ : ℝ := stack01TwistRatio4D G s β N
  have hρ_pos : 0 < ρ := hq.1
  have hM_eq : N 0 * N 1 = N₀ * N₁ := rfl
  set M : ℕ := N₀ * N₁
  have hM_gt : (C_slab + 1) / ε < (M : ℝ) := by
    have h1 : (M₀ : ℝ) ≤ (M : ℝ) := by exact_mod_cast (le_max_left M₀ 1).trans hge
    linarith
  have hM_pos : (0 : ℝ) < (M : ℝ) := by
    have : 1 ≤ M := (le_max_right M₀ 1).trans hge
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one this
  have hquad : 1 ≤ (1 - 1 / (M : ℝ)) * ρ ^ 2 + (C_slab / (M : ℝ)) * ρ := by
    have hq0 := hq.2.2.1
    rw [hM_eq] at hq0
    have hmono := mul_le_mul_of_nonneg_right
      ((div_le_div_iff_of_pos_right hM_pos).mpr hWd_le) hρ_pos.le
    linarith
  by_contra hlt_raw
  have hlt : ρ < 1 - ε := not_le.mp hlt_raw
  rcases le_or_gt (1 - ε) 0 with hneg | hpos
  · linarith
  · have hε_lt1 : ε < 1 := by linarith
    have hρ_lt1 : ρ < 1 := by linarith
    have hρsq : ρ ^ 2 ≤ ρ := by nlinarith
    have h1M_nn : 0 ≤ 1 - 1 / (M : ℝ) := by
      have : 1 ≤ (M : ℝ) := by exact_mod_cast (le_max_right M₀ 1).trans hge
      have h1 : 1 / (M : ℝ) ≤ 1 := (div_le_one hM_pos).mpr this
      linarith
    have hcomb : 1 ≤ (1 + C_slab / (M : ℝ)) * ρ := by
      have h1 : (1 - 1 / (M : ℝ)) * ρ ^ 2 ≤ (1 - 1 / (M : ℝ)) * ρ :=
        mul_le_mul_of_nonneg_left hρsq h1M_nn
      have h2 : (1 - 1 / (M : ℝ)) * ρ + (C_slab / (M : ℝ)) * ρ ≤
          (1 + C_slab / (M : ℝ)) * ρ := by
        have : 0 ≤ (1 / (M : ℝ)) * ρ := by positivity
        linarith
      linarith
    have hbound : (1 + C_slab / (M : ℝ)) * ρ < (1 + C_slab / (M : ℝ)) * (1 - ε) :=
      mul_lt_mul_of_pos_left hlt (by positivity)
    have hCM : C_slab / (M : ℝ) < ε := by
      rw [div_lt_iff₀ hM_pos]
      have h := (div_lt_iff₀ hε).mp hM_gt
      linarith
    nlinarith [mul_pos hε hpos]

/-! ## Section 4 (`MMTW4`): Concrete 4D `SUNGroup 2` Disjoint-Stack Specialization -/

/-- **`MMTW4a` (`su2NegOneSUN`):**
    The central involution `-I₂ ∈ SUNGroup 2` (`su2NegOneSUN * su2NegOneSUN = 1`, central,
    reversing the sign of `charPlaq (SUNGroup 2) (sunFundRep 2)`). -/
def su2NegOneSUN : SUNGroup 2 :=
  ⟨⟨-(1 : Matrix (Fin 2) (Fin 2) ℂ), Matrix.mem_unitaryGroup_iff.mpr (by simp)⟩,
    by change (-(1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 1; rw [Matrix.det_fin_two]; simp⟩

lemma su2NegOneSUN_center (g : SUNGroup 2) : su2NegOneSUN * g = g * su2NegOneSUN := by
  apply sun_ext
  change (-(1 : Matrix (Fin 2) (Fin 2) ℂ)) * g.1.1 = g.1.1 * (-(1 : Matrix (Fin 2) (Fin 2) ℂ))
  simp

lemma su2NegOneSUN_mul_self : su2NegOneSUN * su2NegOneSUN = 1 := by
  apply sun_ext
  change (-(1 : Matrix (Fin 2) (Fin 2) ℂ)) * (-(1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1
  simp

lemma charPlaq_sunFundRep_two_neg (u : SUNGroup 2) :
    charPlaq (SUNGroup 2) (sunFundRep 2) (su2NegOneSUN * u) =
      -charPlaq (SUNGroup 2) (sunFundRep 2) u := by
  unfold charPlaq ContUnitaryRep.char sunFundRep
  change (Matrix.trace ((-(1 : Matrix (Fin 2) (Fin 2) ℂ)) * u.1.1)).re =
    -(Matrix.trace u.1.1).re
  simp [Matrix.trace_neg]

/-- **`MMTW4b` (`su2_4d_disjointStack_twistRatio_quadratic`):**
    Unconditional 4D `SUNGroup 2` Wilson disjoint-stack multi-map second-moment quadratic and
    elongated-slab convergence theorem:
    1. On EVERY periodic 4D lattice `N` (`∀ μ, NeZero (N μ)`) and EVERY `β ∈ ℝ`,
       `1 ≤ (1 - 1 / (N 0 * N 1)) * ρ ^ 2 + (W_diag / (N 0 * N 1)) * ρ` and
       `2 / (W_diag / (N 0 * N 1) + √((W_diag / (N 0 * N 1)) ^ 2 + 4 * (1 - 1 / (N 0 * N 1))))
         ≤ ρ`;
    2. For every fixed `(N₂, N₃, β)` and every `ε > 0`, `1 - ε ≤ ρ` for all sufficiently large
       `N₀ * N₁`. -/
theorem su2_4d_disjointStack_twistRatio_quadratic (β : ℝ) :
    (∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)],
      let M : ℕ := N 0 * N 1
      let s := charPlaq (SUNGroup 2) (sunFundRep 2)
      let ρ : ℝ := stack01TwistRatio4D (SUNGroup 2) s β N
      let W_diag : ℝ := stack01DiagWeight4D (SUNGroup 2) s β N
      0 < ρ ∧ 0 < W_diag ∧
      1 ≤ (1 - 1 / (M : ℝ)) * ρ ^ 2 + (W_diag / (M : ℝ)) * ρ ∧
      2 / (W_diag / (M : ℝ) +
        Real.sqrt ((W_diag / (M : ℝ)) ^ 2 + 4 * (1 - 1 / (M : ℝ)))) ≤ ρ) ∧
    (∀ (N₂ N₃ : ℕ) [NeZero N₂] [NeZero N₃] {ε : ℝ}, 0 < ε →
      ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (N₀ N₁ : ℕ) [NeZero N₀] [NeZero N₁], M₀ ≤ N₀ * N₁ →
        let N : Fin 4 → ℕ := ![N₀, N₁, N₂, N₃]
        let _ : ∀ μ, NeZero (N μ) := fun μ ↦ by fin_cases μ <;> dsimp [N] <;> infer_instance
        1 - ε ≤ stack01TwistRatio4D (SUNGroup 2) (charPlaq (SUNGroup 2) (sunFundRep 2)) β N) := by
  have hs : Continuous (charPlaq (SUNGroup 2) (sunFundRep 2)) :=
    continuous_charPlaq (SUNGroup 2) (sunFundRep 2)
  have hB : ∀ u : SUNGroup 2, |charPlaq (SUNGroup 2) (sunFundRep 2) u| ≤ 2 := by
    intro u
    have hu := sun_mul_conjTranspose u
    have h00 := congrFun (congrFun hu 0) 0
    have h11 := congrFun (congrFun hu 1) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Matrix.one_apply_eq, Fin.isValue] at h00 h11
    have hr0 := congrArg Complex.re h00
    have hr1 := congrArg Complex.re h11
    simp only [Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re,
      Complex.conj_im, Complex.one_re, mul_neg, sub_neg_eq_add] at hr0 hr1
    unfold charPlaq ContUnitaryRep.char sunFundRep
    change |(Matrix.trace u.1.1).re| ≤ 2
    rw [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.diag_apply, Complex.add_re]
    have ha0 : (u.1.1 0 0).re ^ 2 ≤ 1 := by
      nlinarith [sq_nonneg (u.1.1 0 0).im, sq_nonneg (u.1.1 0 1).re, sq_nonneg (u.1.1 0 1).im]
    have ha1 : (u.1.1 1 1).re ^ 2 ≤ 1 := by
      nlinarith [sq_nonneg (u.1.1 1 0).re, sq_nonneg (u.1.1 1 0).im, sq_nonneg (u.1.1 1 1).im]
    have hb0 : -1 ≤ (u.1.1 0 0).re ∧ (u.1.1 0 0).re ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    have hb1 : -1 ≤ (u.1.1 1 1).re ∧ (u.1.1 1 1).re ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  refine ⟨fun N _ ↦ fourDim_disjointStack_twistRatio_quadratic (SUNGroup 2)
      su2NegOneSUN_center su2NegOneSUN_mul_self hs charPlaq_sunFundRep_two_neg β N,
    fun N₂ N₃ _ _ ε hε ↦ elongatedSlab_twistRatio_tendsto_one (SUNGroup 2)
      su2NegOneSUN_center su2NegOneSUN_mul_self hs charPlaq_sunFundRep_two_neg hB
      (by norm_num) β N₂ N₃ hε⟩

end

end Aperanton.MultiMapSecondMomentTwist4D
