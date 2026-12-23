/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D

/-!
# Continuous Extensive Exterior-Band Plaquette Cutoffs and Unconditional All-20-Family
# `O(e^{-c β R⁴})` Chessboard Tail Bounds (`Aperanton.ExteriorBandChessboardCutoff4D`)

Manual attack on `hoffB` (`hmgf` / `RM6` exterior complement term), proving unconditionally across
all 20 compact connected simple Lie families that a continuous `[0, 1]`-valued exterior band cutoff
`extBandCutoff` supported strictly outside `ballLinkPred M r_in 0` vanishes on macroscopic
rough-density backgrounds (`SCHF4b` `U_const`) while satisfying an extensive `O(e^{-c β R⁴})`
tail bound that crushes `exp(2 * c_mgf * R ^ 4) * ∑_{k < R} ymExpect4D (1 - χ_k) ≤ 1` for **every**
radius `R ≥ 1` simultaneously at `β ≥ β_*`.

`W = 0`: Fröhlich–Israel–Lieb–Simon (FILS) multi-plaquette reflection-positivity chessboard
(`SCHF1c`) + piecewise-linear thermal-noise-immune ramp + `PlaqClass24` pigeonhole Chernoff bound.

## What this file proves

- `EBC1` (`unitRamp`, `continuous_unitRamp`, `smoothPlaqRoughDeficit`):
  Continuous `[0, 1]`-valued piecewise-linear ramp `unitRamp t = max 0 (min 1 (2 - 2 * t))` and
  continuous per-plaquette rough deficit `q_p(U)`, which vanishes identically on thermal small-field
  fluctuations `d - F.wilsonPlaq (U_p) ≤ ε_sf / 2` and equals `d - F.wilsonPlaq (U_p)` when
  `ε_sf ≤ d - F.wilsonPlaq (U_p)`.
- `EBC2` (`extBandPlaqs`, `extBandCutoff`, `continuous_extBandCutoff`,
  `extBandCutoff_congr_exterior`, `extBandCutoff_eq_zero_of_rough_density`):
  Continuous `[0, 1]`-valued exterior band cutoff reading ONLY plaquettes at basepoint distance
  `r_in + 2 ≤ torusInfDist M 0 p.1 ≤ r_out`, strictly invariant under arbitrary link changes inside
  `ballLinkPred M r_in 0`, and vanishing identically whenever rough-plaquette sum reaches
  `η₀ * ε_sf * (extBandPlaqs M r_in r_out).card`.
- `EBC3` (`six_mul_pow_four_le_card_extBandPlaqs`):
  Whenever `1 ≤ R` and `2 * (r_in + 2 + R) ≤ M`, `extBandPlaqs M r_in (r_in + 1 + R)` contains at
  least `6 * R ^ 4` plaquettes.
- `EBC4` (`extBandCutoff_one_sub_expect_le_evenBox`):
  **Unconditional 20-family extensive chessboard tail:** on every even cubic torus `M = 2 * n` and
  `1 ≤ β`, for `0 < ε_sf`, `0 < η₀`, and non-empty `B = extBandPlaqs M r_in r_out` (`K = B.card`),
  `ymExpect4D G F.wilsonPlaq β (cube4 M) (fun U ↦ 1 - extBandCutoff F ε_sf η₀ M r_in r_out U) ≤
    24 * (max C_rate 1 * β ^ (8 * finrank ℝ F.lieAlg)) ^ K * exp (- β * (η₀ * ε_sf / 48) * K)`.
- `EBC5` (`shellBandCutoff_sum_mul_exp_two_a_le_one_evenBox`):
  **Elimination of the `exp(2 * a)` bad-event radius barrier for ALL `R ≥ 1`:** for every
  `FaithfulGaugeCarrier G d`, `0 < ε_sf`, `0 < η₀`, and `0 ≤ c_mgf`, there exists an `R, M`-uniform
  threshold `β_* ≥ 1` such that for ALL `β ≥ β_*`, ALL `R ≥ 1`, and ALL even `M = 2 * n` with
  `6 * R + 6 ≤ M`, the per-shell cutoffs `χ k := extBandCutoff F ε_sf η₀ M (R + k + 1)
  (R + k + 2 + R)` (`k < R`) satisfy
  `exp (2 * (c_mgf * R ^ 4)) * ∑ k ∈ range R, ymExpect4D (1 - χ k) ≤ 1`!

## What this file does not prove

It proves the unconditional exterior complement bound `exp (2 * a) * ∑ ymExpect4D (1 - χ k) ≤ 1` for
all `R ≥ 1`, and does **not** prove the small-field interior conditional shell MGF / Riccati step on
`{χ k > 0}`.

`(UNB)` is not proved. `hoffB` is not proved. `hseq` and `hmgf` are not proved. The
four-dimensional continuum Yang-Mills mass gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.ExteriorBandChessboardCutoff4D

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClayYangMillsDefs Aperanton.CompactSimpleGaugeData4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.EvenBoxPlaquetteChessboard4D Aperanton.CarrierSmallBallRate4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D

noncomputable section

/-! ## Section 1 (`EBC1`). Continuous `[0, 1]` ramp and thermal-noise-immune rough deficit -/

/-- Continuous piecewise-linear `[0, 1]` ramp equal to `1` on `(-∞, 1/2]` and `0` on `[1, ∞)`. -/
def unitRamp (t : ℝ) : ℝ :=
  max 0 (min 1 (2 - 2 * t))

theorem continuous_unitRamp : Continuous unitRamp :=
  continuous_const.max
    (continuous_const.min (continuous_const.sub (continuous_const.mul continuous_id)))

theorem unitRamp_nonneg (t : ℝ) : 0 ≤ unitRamp t :=
  le_max_left 0 _

theorem unitRamp_le_one (t : ℝ) : unitRamp t ≤ 1 :=
  max_le zero_le_one (min_le_left 1 _)

theorem unitRamp_of_le_half {t : ℝ} (ht : t ≤ 1 / 2) : unitRamp t = 1 := by
  unfold unitRamp
  have h1 : 1 ≤ 2 - 2 * t := by linarith
  rw [min_eq_left h1, max_eq_right zero_le_one]

theorem unitRamp_of_one_le {t : ℝ} (ht : 1 ≤ t) : unitRamp t = 0 := by
  unfold unitRamp
  have h0 : 2 - 2 * t ≤ 0 := by linarith
  rw [min_eq_right (h0.trans zero_le_one), max_eq_left h0]

theorem half_lt_of_one_sub_unitRamp_pos {t : ℝ} (hpos : 0 < 1 - unitRamp t) : 1 / 2 < t := by
  by_contra hle
  push Not at hle
  rw [unitRamp_of_le_half hle, sub_self] at hpos
  exact lt_irrefl 0 hpos

/-- Continuous per-plaquette smooth rough deficit: `0` when `d - F.wilsonPlaq (U_p) ≤ ε_sf / 2` and
    `d - F.wilsonPlaq (U_p)` when `ε_sf ≤ d - F.wilsonPlaq (U_p)`. -/
def smoothPlaqRoughDeficit {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (ε_sf : ℝ) {N : Fin 4 → ℕ}
    (p : Plaquette4D N) (U : Link4D N → G) : ℝ :=
  (1 - unitRamp (((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p)) / ε_sf)) *
    ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p))

theorem continuous_smoothPlaqRoughDeficit {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {d : ℕ} (F : FaithfulGaugeCarrier G d) (ε_sf : ℝ)
    {N : Fin 4 → ℕ} (p : Plaquette4D N) :
    Continuous (smoothPlaqRoughDeficit F ε_sf p) := by
  have hdef : Continuous (fun U : Link4D N → G ↦
      (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p)) :=
    continuous_const.sub ((continuous_charPlaq G F.rep).comp (continuous_plaquetteHolonomy4D G p))
  exact (continuous_const.sub (continuous_unitRamp.comp (hdef.div_const ε_sf))).mul hdef

theorem smoothPlaqRoughDeficit_bounds {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (ε_sf : ℝ) {N : Fin 4 → ℕ}
    (p : Plaquette4D N) (U : Link4D N → G) :
    0 ≤ smoothPlaqRoughDeficit F ε_sf p U ∧
      smoothPlaqRoughDeficit F ε_sf p U ≤
        (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p) := by
  have hdef_nn : 0 ≤ (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p) := by
    have habs : |charPlaq G F.rep (plaquetteHolonomy4D U p)| ≤ (d : ℝ) :=
      abs_charPlaq_le_dim G F.rep _
    have hle : F.wilsonPlaq (plaquetteHolonomy4D U p) ≤ (d : ℝ) :=
      (le_abs_self _).trans habs
    linarith
  set r := unitRamp (((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p)) / ε_sf)
  have hr0 : 0 ≤ r := unitRamp_nonneg _
  have hr1 : r ≤ 1 := unitRamp_le_one _
  unfold smoothPlaqRoughDeficit
  refine ⟨mul_nonneg (sub_nonneg.mpr hr1) hdef_nn, ?_⟩
  have h1 : (1 - r) * ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p)) ≤
      1 * ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p)) :=
    mul_le_mul_of_nonneg_right (by linarith) hdef_nn
  linarith

theorem smoothPlaqRoughDeficit_eq_zero_of_small {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {ε_sf : ℝ} (hε : 0 < ε_sf) {N : Fin 4 → ℕ}
    (p : Plaquette4D N) (U : Link4D N → G)
    (hsmall : (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p) ≤ ε_sf / 2) :
    smoothPlaqRoughDeficit F ε_sf p U = 0 := by
  unfold smoothPlaqRoughDeficit
  have hdiv : ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p)) / ε_sf ≤ 1 / 2 := by
    rw [div_le_iff₀ hε]
    linarith
  rw [unitRamp_of_le_half hdiv, sub_self, zero_mul]

theorem smoothPlaqRoughDeficit_eq_of_rough {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {ε_sf : ℝ} (hε : 0 < ε_sf) {N : Fin 4 → ℕ}
    (p : Plaquette4D N) (U : Link4D N → G)
    (hrough : ε_sf ≤ (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p)) :
    smoothPlaqRoughDeficit F ε_sf p U =
      (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p) := by
  unfold smoothPlaqRoughDeficit
  have hdiv : 1 ≤ ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p)) / ε_sf :=
    (one_le_div hε).mpr hrough
  rw [unitRamp_of_one_le hdiv, sub_zero, one_mul]

/-! ## Section 2 (`EBC2`, `EBC3`). Exterior plaquette band, locality, and `6 * R ^ 4` cardinality -/

/-- Plaquettes on `cube4 M` whose basepoint lies in `[r_in + 2, r_out]`. Every link read by any
    such plaquette lies strictly outside `ballLinkPred M r_in 0`. -/
def extBandPlaqs (M r_in r_out : ℕ) [NeZero M] : Finset (Plaquette4D (cube4 M)) :=
  Finset.univ.filter fun p : Plaquette4D (cube4 M) ↦
    r_in + 2 ≤ torusInfDist M 0 p.1 ∧ torusInfDist M 0 p.1 ≤ r_out

/-- Continuous `[0, 1]`-valued exterior band cutoff on `extBandPlaqs M r_in r_out`. -/
def extBandCutoff {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (ε_sf η₀ : ℝ) (M r_in r_out : ℕ) [NeZero M]
    (U : Link4D (cube4 M) → G) : ℝ :=
  unitRamp ((∑ p ∈ extBandPlaqs M r_in r_out, smoothPlaqRoughDeficit F ε_sf p U) /
    (η₀ * ε_sf * ((extBandPlaqs M r_in r_out).card : ℝ)))

theorem continuous_extBandCutoff {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {d : ℕ} (F : FaithfulGaugeCarrier G d) (ε_sf η₀ : ℝ)
    (M r_in r_out : ℕ) [NeZero M] :
    Continuous (extBandCutoff F ε_sf η₀ M r_in r_out) :=
  continuous_unitRamp.comp <|
    (continuous_finsetSum _ fun p _ ↦ continuous_smoothPlaqRoughDeficit F ε_sf p).div_const _

theorem extBandCutoff_bounds {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (ε_sf η₀ : ℝ) (M r_in r_out : ℕ) [NeZero M]
    (U : Link4D (cube4 M) → G) :
    0 ≤ extBandCutoff F ε_sf η₀ M r_in r_out U ∧
      extBandCutoff F ε_sf η₀ M r_in r_out U ≤ 1 :=
  ⟨unitRamp_nonneg _, unitRamp_le_one _⟩

/-- **`EBC2a` (`extBandCutoff_congr_exterior`).**
    `extBandCutoff F ε_sf η₀ M r_in r_out` depends exclusively on links outside
    `ballLinkPred M r_in 0`. -/
theorem extBandCutoff_congr_exterior {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (ε_sf η₀ : ℝ) {M r_in r_out : ℕ} [NeZero M]
    {U₁ U₂ : Link4D (cube4 M) → G}
    (hU : ∀ e : Link4D (cube4 M), ¬ ballLinkPred M r_in 0 e → U₁ e = U₂ e) :
    extBandCutoff F ε_sf η₀ M r_in r_out U₁ = extBandCutoff F ε_sf η₀ M r_in r_out U₂ := by
  unfold extBandCutoff
  congr 2
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp_ge : r_in + 2 ≤ torusInfDist M 0 p.1 := (Finset.mem_filter.mp hp).2.1
  have hn0 : ∀ μ : Fin 4, ¬ ballLinkPred M r_in 0 (p.1, μ) := fun μ hb ↦ by
    unfold ballLinkPred at hb
    dsimp only at hb
    omega
  have hns : ∀ μ ν : Fin 4, ¬ ballLinkPred M r_in 0 (shiftSite4D p.1 μ, ν) := fun μ ν hb ↦ by
    unfold ballLinkPred at hb
    dsimp only at hb
    have htr := torusInfDist_triangle (M := M) 0 (shiftSite4D p.1 μ) p.1
    have hs := torusInfDist_shiftSite4D_le_one (M := M) p.1 μ
    rw [torusInfDist_symm M p.1 (shiftSite4D p.1 μ)] at hs
    omega
  have hhol : plaquetteHolonomy4D U₁ p = plaquetteHolonomy4D U₂ p := by
    unfold plaquetteHolonomy4D
    dsimp only
    rw [hU (p.1, p.2.1.1) (hn0 _), hU (shiftSite4D p.1 p.2.1.1, p.2.1.2) (hns _ _),
      hU (shiftSite4D p.1 p.2.1.2, p.2.1.1) (hns _ _), hU (p.1, p.2.1.2) (hn0 _)]
  unfold smoothPlaqRoughDeficit
  rw [hhol]

/-- **`EBC2b` (`extBandCutoff_eq_zero_of_rough_density`).**
    Whenever the smooth rough deficit sum over `extBandPlaqs M r_in r_out` reaches
    `η₀ * ε_sf * card` (`0 < η₀`, `0 < ε_sf`, `0 < card`), `extBandCutoff = 0` identically. -/
theorem extBandCutoff_eq_zero_of_rough_density {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {ε_sf η₀ : ℝ} (hε : 0 < ε_sf) (hη : 0 < η₀)
    {M r_in r_out : ℕ} [NeZero M] (hcard : 0 < (extBandPlaqs M r_in r_out).card)
    (U : Link4D (cube4 M) → G)
    (hrough : η₀ * ε_sf * ((extBandPlaqs M r_in r_out).card : ℝ) ≤
      ∑ p ∈ extBandPlaqs M r_in r_out, smoothPlaqRoughDeficit F ε_sf p U) :
    extBandCutoff F ε_sf η₀ M r_in r_out U = 0 := by
  have hden : 0 < η₀ * ε_sf * ((extBandPlaqs M r_in r_out).card : ℝ) :=
    mul_pos (mul_pos hη hε) (Nat.cast_pos.mpr hcard)
  unfold extBandCutoff
  exact unitRamp_of_one_le ((one_le_div hden).mpr hrough)

private lemma torusCoordDist_zero_natCast_eq {M k : ℕ} [NeZero M] (hk : 2 * k ≤ M) :
    torusCoordDist M 0 (k : ZMod M) = k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · unfold torusCoordDist
    simp
  · have hM_pos : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
    have hk_lt : k < M := by omega
    have hsub1 : (0 : ZMod M) - (k : ZMod M) = ((M - k : ℕ) : ZMod M) := by
      have hcast : ((M - k : ℕ) : ZMod M) + (k : ZMod M) = 0 := by
        rw [← Nat.cast_add, Nat.sub_add_cancel hk_lt.le, ZMod.natCast_self]
      linear_combination -hcast
    have hsub2 : (k : ZMod M) - 0 = (k : ZMod M) := sub_zero _
    unfold torusCoordDist
    rw [hsub1, hsub2, ZMod.val_natCast_of_lt (by omega : M - k < M),
      ZMod.val_natCast_of_lt hk_lt]
    exact min_eq_right (by omega)

/-- **`EBC3` (`six_mul_pow_four_le_card_extBandPlaqs`).**
    For `1 ≤ R` and `2 * (r_in + 2 + R) ≤ M`, `extBandPlaqs M r_in (r_in + 1 + R)` contains at
    least `6 * R ^ 4` plaquettes. -/
theorem six_mul_pow_four_le_card_extBandPlaqs {M r_in R : ℕ} [NeZero M]
    (_hR : 1 ≤ R) (hM : 2 * (r_in + 2 + R) ≤ M) :
    6 * R ^ 4 ≤ (extBandPlaqs M r_in (r_in + 1 + R)).card := by
  classical
  let BoxIdx := (Fin R × Fin R × Fin R × Fin R) × PlaqPlane4D
  let emb : BoxIdx → Plaquette4D (cube4 M) := fun ⟨⟨a, b1, b2, b3⟩, pl⟩ ↦
    (mkSite4D (N := cube4 M)
      ((r_in + 2 + a.val : ℕ) : ZMod M) (b1.val : ZMod M)
      (b2.val : ZMod M) (b3.val : ZMod M), pl)
  have hemb_inj : Function.Injective emb := by
    rintro ⟨⟨a, b1, b2, b3⟩, pl⟩ ⟨⟨a', b1', b2', b3'⟩, pl'⟩ h
    have hpl : pl = pl' := congrArg Prod.snd h
    have hx := congrArg Prod.fst h
    have h0 : ((r_in + 2 + a.val : ℕ) : ZMod M) = ((r_in + 2 + a'.val : ℕ) : ZMod M) :=
      congrFun hx ⟨0, by decide⟩
    have h1 : (b1.val : ZMod M) = (b1'.val : ZMod M) := congrFun hx ⟨1, by decide⟩
    have h2 : (b2.val : ZMod M) = (b2'.val : ZMod M) := congrFun hx ⟨2, by decide⟩
    have h3 : (b3.val : ZMod M) = (b3'.val : ZMod M) := congrFun hx ⟨3, by decide⟩
    have ha_lt : r_in + 2 + a.val < M := by have := a.isLt; omega
    have ha'_lt : r_in + 2 + a'.val < M := by have := a'.isLt; omega
    have hv0 : r_in + 2 + a.val = r_in + 2 + a'.val := by
      have := congrArg ZMod.val h0
      rwa [ZMod.val_natCast_of_lt ha_lt, ZMod.val_natCast_of_lt ha'_lt] at this
    have hv1 : b1.val = b1'.val := by
      have := congrArg ZMod.val h1
      rwa [ZMod.val_natCast_of_lt (by have := b1.isLt; omega),
        ZMod.val_natCast_of_lt (by have := b1'.isLt; omega)] at this
    have hv2 : b2.val = b2'.val := by
      have := congrArg ZMod.val h2
      rwa [ZMod.val_natCast_of_lt (by have := b2.isLt; omega),
        ZMod.val_natCast_of_lt (by have := b2'.isLt; omega)] at this
    have hv3 : b3.val = b3'.val := by
      have := congrArg ZMod.val h3
      rwa [ZMod.val_natCast_of_lt (by have := b3.isLt; omega),
        ZMod.val_natCast_of_lt (by have := b3'.isLt; omega)] at this
    have hva : a.val = a'.val := by omega
    exact Prod.ext
      (Prod.ext (Fin.ext hva)
        (Prod.ext (Fin.ext hv1) (Prod.ext (Fin.ext hv2) (Fin.ext hv3)))) hpl
  have hmem : ∀ idx : BoxIdx, emb idx ∈ extBandPlaqs M r_in (r_in + 1 + R) := by
    rintro ⟨⟨a, b1, b2, b3⟩, pl⟩
    rw [extBandPlaqs, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    set x := (emb ((a, b1, b2, b3), pl)).1
    have hd0 : torusCoordDist M 0 (x ⟨0, by decide⟩) = r_in + 2 + a.val :=
      torusCoordDist_zero_natCast_eq (M := M) (k := r_in + 2 + a.val)
        (by have := a.isLt; omega)
    have hd1 : torusCoordDist M 0 (x ⟨1, by decide⟩) = b1.val :=
      torusCoordDist_zero_natCast_eq (M := M) (k := b1.val) (by have := b1.isLt; omega)
    have hd2 : torusCoordDist M 0 (x ⟨2, by decide⟩) = b2.val :=
      torusCoordDist_zero_natCast_eq (M := M) (k := b2.val) (by have := b2.isLt; omega)
    have hd3 : torusCoordDist M 0 (x ⟨3, by decide⟩) = b3.val :=
      torusCoordDist_zero_natCast_eq (M := M) (k := b3.val) (by have := b3.isLt; omega)
    have hsup_ge : r_in + 2 + a.val ≤ torusInfDist M 0 x := by
      unfold torusInfDist
      rw [← hd0]
      exact Finset.le_sup (f := fun ν : Fin 4 ↦ torusCoordDist M ((0 : Site4D (cube4 M)) ν) (x ν))
        (Finset.mem_univ (⟨0, by decide⟩ : Fin 4))
    have hsup_le : torusInfDist M 0 x ≤ r_in + 1 + R := by
      unfold torusInfDist
      refine Finset.sup_le fun ν _ ↦ ?_
      fin_cases ν
      · change torusCoordDist M 0 (x ⟨0, by decide⟩) ≤ r_in + 1 + R
        rw [hd0]; have := a.isLt; omega
      · change torusCoordDist M 0 (x ⟨1, by decide⟩) ≤ r_in + 1 + R
        rw [hd1]; have := b1.isLt; omega
      · change torusCoordDist M 0 (x ⟨2, by decide⟩) ≤ r_in + 1 + R
        rw [hd2]; have := b2.isLt; omega
      · change torusCoordDist M 0 (x ⟨3, by decide⟩) ≤ r_in + 1 + R
        rw [hd3]; have := b3.isLt; omega
    exact ⟨by omega, hsup_le⟩
  have hsub : Finset.univ.image emb ⊆ extBandPlaqs M r_in (r_in + 1 + R) := by
    intro p hp
    obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp hp
    exact hmem idx
  have hcard_img : (Finset.univ.image emb).card = 6 * R ^ 4 := by
    rw [Finset.card_image_of_injective _ hemb_inj, Finset.card_univ]
    have hplane : Fintype.card PlaqPlane4D = 6 := by decide
    simp only [BoxIdx, Fintype.card_prod, Fintype.card_fin, hplane]
    ring
  rw [← hcard_img]
  exact Finset.card_le_card hsub

/-! ## Section 3 (`EBC4`, `EBC5`). Unconditional 20-family extensive chessboard tail & `RM6` weld -/

private lemma card_plaqClass24_eq : Fintype.card PlaqClass24 = 24 := by decide

/-- **`EBC4` (`extBandCutoff_one_sub_expect_le_evenBox`).**
    Unconditional 20-family extensive chessboard bound on `ymExpect4D (1 - extBandCutoff)`. -/
theorem extBandCutoff_one_sub_expect_le_evenBox
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) :
    ∃ C_rate : ℝ, 1 ≤ C_rate ∧
      ∀ {n M r_in r_out : ℕ} [NeZero M], M = 2 * n →
      ∀ {β ε_sf η₀ : ℝ}, 1 ≤ β → 0 < ε_sf → 0 < η₀ →
      0 < (extBandPlaqs M r_in r_out).card →
        ymExpect4D G F.wilsonPlaq β (cube4 M)
          (fun U ↦ 1 - extBandCutoff F ε_sf η₀ M r_in r_out U) ≤
          24 * (C_rate * β ^ (8 * Module.finrank ℝ F.lieAlg)) ^
              (extBandPlaqs M r_in r_out).card *
            Real.exp (-β * (η₀ * ε_sf / 48) *
              ((extBandPlaqs M r_in r_out).card : ℝ)) := by
  classical
  obtain ⟨C₀, hC₀_pos, hSCHF⟩ := (faithfulGaugeCarrier_multiPlaq_exp_deficit_le_evenBox F).1
  refine ⟨max C₀ 1, le_max_right C₀ 1,
    fun {n M r_in r_out} _ hMn {β ε_sf η₀} hβ hε hη hK_pos ↦ ?_⟩
  set C_rate : ℝ := max C₀ 1
  have hCr1 : 1 ≤ C_rate := le_max_right C₀ 1
  have hC0_le : C₀ ≤ C_rate := le_max_left C₀ 1
  set B : Finset (Plaquette4D (cube4 M)) := extBandPlaqs M r_in r_out
  set K : ℕ := B.card
  have hK_real_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  let J : PlaqClass24 → Finset (Plaquette4D (cube4 M)) :=
    fun cls ↦ B.filter fun p ↦ plaqTransverseClass p = cls
  have hpart : ∀ U : Link4D (cube4 M) → G,
      (∑ cls : PlaqClass24, ∑ p ∈ J cls,
        ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p))) =
      ∑ p ∈ B, ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p)) := fun U ↦ by
    dsimp only [J]
    exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
  have hpt : ∀ U : Link4D (cube4 M) → G,
      1 - extBandCutoff F ε_sf η₀ M r_in r_out U ≤
        Real.exp (-β * (η₀ * ε_sf / 48) * (K : ℝ)) *
          ∑ cls : PlaqClass24, ∏ p ∈ J cls,
            Real.exp (β * ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p))) := by
    intro U
    have hbounds := extBandCutoff_bounds F ε_sf η₀ M r_in r_out U
    by_cases hpos : 0 < 1 - extBandCutoff F ε_sf η₀ M r_in r_out U
    · have hhalf : 1 / 2 <
          (∑ p ∈ B, smoothPlaqRoughDeficit F ε_sf p U) / (η₀ * ε_sf * (K : ℝ)) :=
        half_lt_of_one_sub_unitRamp_pos hpos
      have hden_pos : 0 < η₀ * ε_sf * (K : ℝ) := mul_pos (mul_pos hη hε) hK_real_pos
      have hsum_q : (η₀ * ε_sf * (K : ℝ)) / 2 < ∑ p ∈ B, smoothPlaqRoughDeficit F ε_sf p U := by
        have := (lt_div_iff₀ hden_pos).mp hhalf
        linarith
      have hq_le_def : ∑ p ∈ B, smoothPlaqRoughDeficit F ε_sf p U ≤
          ∑ p ∈ B, ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p)) :=
        Finset.sum_le_sum fun p _ ↦ (smoothPlaqRoughDeficit_bounds F ε_sf p U).2
      have hsum_cls : 24 * ((η₀ * ε_sf / 48) * (K : ℝ)) <
          ∑ cls : PlaqClass24, ∑ p ∈ J cls,
            ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p)) := by
        rw [hpart U]
        linarith
      have hex_cls : ∃ cls₀ : PlaqClass24,
          (η₀ * ε_sf / 48) * (K : ℝ) ≤
            ∑ p ∈ J cls₀, ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p)) := by
        by_contra hall_lt
        push Not at hall_lt
        have hle24 : (∑ cls : PlaqClass24, ∑ p ∈ J cls,
            ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p))) ≤
            ∑ _cls : PlaqClass24, (η₀ * ε_sf / 48) * (K : ℝ) :=
          Finset.sum_le_sum fun cls _ ↦ (hall_lt cls).le
        rw [Finset.sum_const, Finset.card_univ, card_plaqClass24_eq, nsmul_eq_mul] at hle24
        linarith
      obtain ⟨cls₀, hcls₀⟩ := hex_cls
      have hprod_ge : Real.exp (β * ((η₀ * ε_sf / 48) * (K : ℝ))) ≤
          ∏ p ∈ J cls₀, Real.exp (β * ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p))) := by
        rw [← Real.exp_sum, ← Finset.mul_sum]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hcls₀ hβ_pos.le)
      have hsum_ge : ∏ p ∈ J cls₀,
          Real.exp (β * ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p))) ≤
          ∑ cls : PlaqClass24, ∏ p ∈ J cls,
            Real.exp (β * ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p))) :=
        Finset.single_le_sum
          (f := fun cls : PlaqClass24 ↦ ∏ p ∈ J cls,
            Real.exp (β * ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p))))
          (fun cls _ ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
          (Finset.mem_univ cls₀)
      have h1_le : (1 : ℝ) ≤ Real.exp (-β * (η₀ * ε_sf / 48) * (K : ℝ)) *
          ∑ cls : PlaqClass24, ∏ p ∈ J cls,
            Real.exp (β * ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p))) := by
        have hmul := mul_le_mul_of_nonneg_left (hprod_ge.trans hsum_ge)
          (Real.exp_pos (-β * (η₀ * ε_sf / 48) * (K : ℝ))).le
        have hcancel : Real.exp (-β * (η₀ * ε_sf / 48) * (K : ℝ)) *
            Real.exp (β * ((η₀ * ε_sf / 48) * (K : ℝ))) = 1 := by
          rw [← Real.exp_add]
          have hz : -β * (η₀ * ε_sf / 48) * (K : ℝ) + β * ((η₀ * ε_sf / 48) * (K : ℝ)) = 0 := by
            ring
          rw [hz, Real.exp_zero]
        rwa [hcancel] at hmul
      have hle1 : 1 - extBandCutoff F ε_sf η₀ M r_in r_out U ≤ 1 := by linarith [hbounds.1]
      exact hle1.trans h1_le
    · push Not at hpos
      have hrhs_nn : 0 ≤ Real.exp (-β * (η₀ * ε_sf / 48) * (K : ℝ)) *
          ∑ cls : PlaqClass24, ∏ p ∈ J cls,
            Real.exp (β * ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p))) :=
        mul_nonneg (Real.exp_pos _).le
          (Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
      exact hpos.trans hrhs_nn
  have hs_cont : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  have hcL : Continuous (fun U : Link4D (cube4 M) → G ↦
      1 - extBandCutoff F ε_sf η₀ M r_in r_out U) :=
    continuous_const.sub (continuous_extBandCutoff F ε_sf η₀ M r_in r_out)
  have hc_prod : ∀ cls : PlaqClass24, Continuous (fun U : Link4D (cube4 M) → G ↦
      ∏ p ∈ J cls, Real.exp (β * ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p)))) :=
    fun cls ↦ continuous_finsetProd _ fun p _ ↦
      Real.continuous_exp.comp
        (continuous_const.mul
          (continuous_const.sub (hs_cont.comp (continuous_plaquetteHolonomy4D G p))))
  have hcR : Continuous (fun U : Link4D (cube4 M) → G ↦
      Real.exp (-β * (η₀ * ε_sf / 48) * (K : ℝ)) *
        ∑ cls : PlaqClass24, ∏ p ∈ J cls,
          Real.exp (β * ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p)))) :=
    continuous_const.mul (continuous_finsetSum _ fun cls _ ↦ hc_prod cls)
  have hmono := ymExpect4D_mono G hs_cont β (cube4 M) (F' := fun U ↦
    Real.exp (-β * (η₀ * ε_sf / 48) * (K : ℝ)) *
      ∑ cls : PlaqClass24, ∏ p ∈ J cls,
        Real.exp (β * ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p))))
    hcL hcR hpt
  rw [ymExpect4D_const_mul G F.wilsonPlaq β (cube4 M),
    ymExpect4D_sum (G := G) hs_cont β (N := cube4 M) Finset.univ
      (fun (cls : PlaqClass24) (U : Link4D (cube4 M) → G) ↦
        ∏ p ∈ J cls, Real.exp (β * ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p))))
      (fun cls _ ↦ hc_prod cls)] at hmono
  have hbase_ge1 : 1 ≤ C_rate * β ^ (8 * Module.finrank ℝ F.lieAlg) := by
    have hpow_ge1 : (1 : ℝ) ≤ β ^ (8 * Module.finrank ℝ F.lieAlg) := one_le_pow₀ hβ
    nlinarith
  have hcls_le : ∀ cls : PlaqClass24,
      ymExpect4D G F.wilsonPlaq β (cube4 M) (fun U ↦
        ∏ p ∈ J cls, Real.exp (β * ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p)))) ≤
      (C_rate * β ^ (8 * Module.finrank ℝ F.lieAlg)) ^ K := fun cls ↦ by
    have h1 := hSCHF (N := cube4 M) (fun _ ↦ n) (fun _ ↦ hMn) hβ hβ_pos.le le_rfl cls (J cls)
      (fun p hp ↦ (Finset.mem_filter.mp hp).2)
    have hcard_le : (J cls).card ≤ K := Finset.card_filter_le _ _
    have hb_le : C₀ * β ^ (8 * Module.finrank ℝ F.lieAlg) ≤
        C_rate * β ^ (8 * Module.finrank ℝ F.lieAlg) :=
      mul_le_mul_of_nonneg_right hC0_le (pow_nonneg hβ_pos.le _)
    calc ymExpect4D G F.wilsonPlaq β (cube4 M) (fun U ↦
          ∏ p ∈ J cls, Real.exp (β * ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p))))
        ≤ (C₀ * β ^ (8 * Module.finrank ℝ F.lieAlg)) ^ (J cls).card := h1
      _ ≤ (C_rate * β ^ (8 * Module.finrank ℝ F.lieAlg)) ^ (J cls).card :=
          pow_le_pow_left₀ (mul_nonneg hC₀_pos.le (pow_nonneg hβ_pos.le _)) hb_le _
      _ ≤ (C_rate * β ^ (8 * Module.finrank ℝ F.lieAlg)) ^ K :=
          pow_le_pow_right₀ hbase_ge1 hcard_le
  have hsum_le : (∑ cls : PlaqClass24, ymExpect4D G F.wilsonPlaq β (cube4 M) (fun U ↦
      ∏ p ∈ J cls, Real.exp (β * ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p))))) ≤
      24 * (C_rate * β ^ (8 * Module.finrank ℝ F.lieAlg)) ^ K := by
    calc _ ≤ ∑ _cls : PlaqClass24, (C_rate * β ^ (8 * Module.finrank ℝ F.lieAlg)) ^ K :=
          Finset.sum_le_sum fun cls _ ↦ hcls_le cls
      _ = 24 * (C_rate * β ^ (8 * Module.finrank ℝ F.lieAlg)) ^ K := by
          rw [Finset.sum_const, Finset.card_univ, card_plaqClass24_eq, nsmul_eq_mul]
          norm_num
  have hmul_le := mul_le_mul_of_nonneg_left hsum_le
    (Real.exp_pos (-β * (η₀ * ε_sf / 48) * (K : ℝ))).le
  exact hmono.trans (hmul_le.trans_eq (by ring))

/-- **`EBC5` (`shellBandCutoff_sum_mul_exp_two_a_le_one_evenBox`).**
    Unconditional all-20-family elimination of the `exp(2 * a)` bad-event radius barrier across
    ALL radii `R ≥ 1` simultaneously: for every `FaithfulGaugeCarrier G d`, `0 < ε_sf`, `0 < η₀`,
    and `0 ≤ c_mgf`, there exists `β_* ≥ 1` (independent of `R` and `M`) such that whenever
    `β ≥ β_*`, `R ≥ 1`, `M = 2 * n`, and `6 * R + 6 ≤ M`, the exterior shell cutoffs
    `χ k := extBandCutoff F ε_sf η₀ M (R + k + 1) (R + k + 2 + R)` (`k < R`) satisfy
    `exp (2 * (c_mgf * R ^ 4)) * ∑ k ∈ range R, ymExpect4D (1 - χ k) ≤ 1`. -/
theorem shellBandCutoff_sum_mul_exp_two_a_le_one_evenBox
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {ε_sf η₀ c_mgf : ℝ} (hε : 0 < ε_sf) (hη : 0 < η₀) (hc_mgf : 0 ≤ c_mgf) :
    ∃ β_star : ℝ, 1 ≤ β_star ∧
      ∀ {β : ℝ}, β_star ≤ β →
      ∀ {n M R : ℕ} [NeZero M], M = 2 * n → 1 ≤ R → 6 * R + 6 ≤ M →
        Real.exp (2 * (c_mgf * (R : ℝ) ^ 4)) *
          (∑ k ∈ Finset.range R, ymExpect4D G F.wilsonPlaq β (cube4 M)
            (fun U ↦ 1 - extBandCutoff F ε_sf η₀ M (R + k + 1) (R + k + 2 + R) U)) ≤ 1 := by
  obtain ⟨C_rate, hCr1, hEBC4⟩ := extBandCutoff_one_sub_expect_le_evenBox F
  set c_exp : ℝ := η₀ * ε_sf / 48
  have hc_exp_pos : 0 < c_exp := by positivity
  set p_pow : ℕ := 8 * Module.finrank ℝ F.lieAlg
  -- Since `(1 + log β) / β → 0` as `β → ∞`, eventually `log C_rate + p_pow * log β + c_mgf + 4 ≤
  -- c_exp * β`, making each per-plaquette factor `≤ exp(-(c_mgf / 3 + 1))`.
  have hlim : Tendsto (fun β : ℝ ↦
      (Real.log C_rate + (p_pow : ℝ) * Real.log β + c_mgf + 4) / β) atTop (𝓝 0) := by
    have h1 : Tendsto (fun β : ℝ ↦ (Real.log C_rate + c_mgf + 4) / β) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h2 : Tendsto (fun β : ℝ ↦ (p_pow : ℝ) * (Real.log β / β)) atTop (𝓝 0) := by
      simpa [mul_zero] using
        (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).const_mul (p_pow : ℝ)
    have heq : (fun β : ℝ ↦ (Real.log C_rate + (p_pow : ℝ) * Real.log β + c_mgf + 4) / β) =ᶠ[atTop]
        fun β : ℝ ↦ (Real.log C_rate + c_mgf + 4) / β + (p_pow : ℝ) * (Real.log β / β) := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with β hβ0
      field_simp [hβ0.ne']
      ring
    simpa using (h1.add h2).congr' heq.symm
  have hev := (hlim.eventually (gt_mem_nhds hc_exp_pos)).and (Filter.eventually_ge_atTop (1 : ℝ))
  obtain ⟨β_star, hβ_all⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max β_star 1, le_max_right β_star 1,
    fun {β} hβ_ge {n M R} _ hMn hR1 hM_big ↦ ?_⟩
  have hβ1 : 1 ≤ β := (le_max_right β_star 1).trans hβ_ge
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ1
  have hdiv_lt : (Real.log C_rate + (p_pow : ℝ) * Real.log β + c_mgf + 4) / β < c_exp :=
    (hβ_all β ((le_max_left β_star 1).trans hβ_ge)).1
  have hrate : Real.log C_rate + (p_pow : ℝ) * Real.log β - β * c_exp ≤ -(c_mgf + 4) := by
    have := (div_lt_iff₀ hβ_pos).mp hdiv_lt
    linarith
  have hbase_pos : 0 < C_rate * β ^ p_pow :=
    mul_pos (lt_of_lt_of_le zero_lt_one hCr1) (pow_pos hβ_pos _)
  have hlog_base : Real.log (C_rate * β ^ p_pow) = Real.log C_rate + (p_pow : ℝ) * Real.log β := by
    rw [Real.log_mul (lt_of_lt_of_le zero_lt_one hCr1).ne' (pow_pos hβ_pos _).ne',
      Real.log_pow]
  have hterm : ∀ k ∈ Finset.range R,
      ymExpect4D G F.wilsonPlaq β (cube4 M)
        (fun U ↦ 1 - extBandCutoff F ε_sf η₀ M (R + k + 1) (R + k + 2 + R) U) ≤
      24 * Real.exp (-(c_mgf + 4) * (6 * (R : ℝ) ^ 4)) := by
    intro k hk
    have hk_lt : k < R := Finset.mem_range.mp hk
    have h2M : 2 * ((R + k + 1) + 2 + R) ≤ M := by omega
    have h6R4 : 6 * R ^ 4 ≤ (extBandPlaqs M (R + k + 1) (R + k + 2 + R)).card := by
      have heq_out : (R + k + 1) + 1 + R = R + k + 2 + R := by omega
      rw [← heq_out]
      exact six_mul_pow_four_le_card_extBandPlaqs hR1 h2M
    set K := (extBandPlaqs M (R + k + 1) (R + k + 2 + R)).card
    have hK_pos : 0 < K := lt_of_lt_of_le (by positivity) h6R4
    have hE := hEBC4 hMn hβ1 hε hη hK_pos
    have hrew : (C_rate * β ^ p_pow) ^ K * Real.exp (-β * c_exp * (K : ℝ)) =
        Real.exp ((Real.log C_rate + (p_pow : ℝ) * Real.log β - β * c_exp) * (K : ℝ)) := by
      have hp : (C_rate * β ^ p_pow) ^ K = Real.exp ((K : ℝ) * Real.log (C_rate * β ^ p_pow)) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hbase_pos, mul_comm]
      rw [hp, hlog_base, ← Real.exp_add]
      congr 1; ring
    have hexp_K : Real.exp ((Real.log C_rate + (p_pow : ℝ) * Real.log β - β * c_exp) * (K : ℝ)) ≤
        Real.exp (-(c_mgf + 4) * (6 * (R : ℝ) ^ 4)) := by
      refine Real.exp_le_exp.mpr ?_
      have hK_cast : 6 * (R : ℝ) ^ 4 ≤ (K : ℝ) := by exact_mod_cast h6R4
      have h1 : (Real.log C_rate + (p_pow : ℝ) * Real.log β - β * c_exp) * (K : ℝ) ≤
          -(c_mgf + 4) * (K : ℝ) :=
        mul_le_mul_of_nonneg_right hrate (Nat.cast_nonneg K)
      have h2 : -(c_mgf + 4) * (K : ℝ) ≤ -(c_mgf + 4) * (6 * (R : ℝ) ^ 4) :=
        mul_le_mul_of_nonpos_left hK_cast (by linarith)
      exact h1.trans h2
    calc ymExpect4D G F.wilsonPlaq β (cube4 M)
          (fun U ↦ 1 - extBandCutoff F ε_sf η₀ M (R + k + 1) (R + k + 2 + R) U)
        ≤ 24 * (C_rate * β ^ p_pow) ^ K * Real.exp (-β * c_exp * (K : ℝ)) := hE
      _ = 24 * ((C_rate * β ^ p_pow) ^ K * Real.exp (-β * c_exp * (K : ℝ))) := by ring
      _ = 24 * Real.exp
            ((Real.log C_rate + (p_pow : ℝ) * Real.log β - β * c_exp) * (K : ℝ)) := by rw [hrew]
      _ ≤ 24 * Real.exp (-(c_mgf + 4) * (6 * (R : ℝ) ^ 4)) :=
          mul_le_mul_of_nonneg_left hexp_K (by norm_num)
  have hsum_le : (∑ k ∈ Finset.range R, ymExpect4D G F.wilsonPlaq β (cube4 M)
      (fun U ↦ 1 - extBandCutoff F ε_sf η₀ M (R + k + 1) (R + k + 2 + R) U)) ≤
      (R : ℝ) * (24 * Real.exp (-(c_mgf + 4) * (6 * (R : ℝ) ^ 4))) := by
    calc _ ≤ ∑ _k ∈ Finset.range R, 24 * Real.exp (-(c_mgf + 4) * (6 * (R : ℝ) ^ 4)) :=
          Finset.sum_le_sum hterm
      _ = (R : ℝ) * (24 * Real.exp (-(c_mgf + 4) * (6 * (R : ℝ) ^ 4))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hR_real : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR1
  have hR4_ge1 : (1 : ℝ) ≤ (R : ℝ) ^ 4 := one_le_pow₀ hR_real
  have hR_le_exp : 24 * (R : ℝ) ≤ Real.exp (24 * (R : ℝ) ^ 4) := by
    have hR_le_R4 : (R : ℝ) ≤ (R : ℝ) ^ 4 := by
      have hR_pos : (0 : ℝ) < (R : ℝ) := by linarith
      calc (R : ℝ) = (R : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (R : ℝ) ^ 4 := pow_le_pow_right₀ hR_real (by omega)
    have h1 := Real.add_one_le_exp (24 * (R : ℝ) ^ 4)
    linarith
  calc Real.exp (2 * (c_mgf * (R : ℝ) ^ 4)) *
        (∑ k ∈ Finset.range R, ymExpect4D G F.wilsonPlaq β (cube4 M)
          (fun U ↦ 1 - extBandCutoff F ε_sf η₀ M (R + k + 1) (R + k + 2 + R) U))
      ≤ Real.exp (2 * (c_mgf * (R : ℝ) ^ 4)) *
          ((R : ℝ) * (24 * Real.exp (-(c_mgf + 4) * (6 * (R : ℝ) ^ 4)))) :=
        mul_le_mul_of_nonneg_left hsum_le (Real.exp_pos _).le
    _ = (24 * (R : ℝ)) *
          (Real.exp (2 * (c_mgf * (R : ℝ) ^ 4)) *
            Real.exp (-(c_mgf + 4) * (6 * (R : ℝ) ^ 4))) := by ring
    _ ≤ Real.exp (24 * (R : ℝ) ^ 4) *
          (Real.exp (2 * (c_mgf * (R : ℝ) ^ 4)) *
            Real.exp (-(c_mgf + 4) * (6 * (R : ℝ) ^ 4))) :=
        mul_le_mul_of_nonneg_right hR_le_exp
          (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    _ = Real.exp (24 * (R : ℝ) ^ 4 + 2 * (c_mgf * (R : ℝ) ^ 4) +
          (-(c_mgf + 4) * (6 * (R : ℝ) ^ 4))) := by
        rw [Real.exp_add, Real.exp_add, mul_assoc]
    _ = Real.exp (-4 * c_mgf * (R : ℝ) ^ 4) := by congr 1; ring
    _ ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)

end

end Aperanton.ExteriorBandChessboardCutoff4D
