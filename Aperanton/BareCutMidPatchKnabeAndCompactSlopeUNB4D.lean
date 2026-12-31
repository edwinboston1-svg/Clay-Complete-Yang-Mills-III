/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.GaugeInvariantKnabeAndLemmExitWeld4D
import Aperanton.EvenParityJacobianAndFirstCrossingWeld4D

/-!
# Bare Cut-Mid-Slab Patch Knabe Bridge, Sharp `36 / m` Overlap, and Single-Coupling `(UNB)` Welds
(`Aperanton.BareCutMidPatchKnabeAndCompactSlopeUNB4D`, `BCKP1`–`BCKP4`)

Addresses Wall 1B Wave-9 (`#133`) and `§9BU`:
1. **`BCKP1` (`unboundedCold_of_plain_cutMidSlab_heatBath_gap`,
   `unboundedCold_of_bareDressedCutMid_patch_knabe_gap`):**
   * Promotes `§9BU` Row 38 to the library (zero inline let-bindings in `Prop` statements): for any
     compact topological group `G` and continuous class function `s` (`|s g| ≤ b`), combining `CSH2`
     (`swapDefect4D_le_bar_of_cutMidSlab_heatBath_gap`) with `EPFC4a-1`
     (`exists_exitSide_for_generalRange_heatBath_gap`) yields `UnboundedCold (swapDefect4D G s)`
     from an `L`-uniform `IsGaugeInvariantObs` Poincaré lower bound `γ > 0` on
     `cutMidSlabBoltzmann4D` at unbounded couplings `β ≥ B`.
   * Welds `GIKL3` (`knabe_gaugeInv_dressedCutMid_poincare_of_interiorGaugeInv_patch_gap` at
     `r₀ = 2`, `c_rect = 0`, `Φ = 0`) + `CSXD3c` (`dressedCutMid_lazyHeatBath_cold_of_gap`) +
     `dressedSwapDefect4D_zero_eq_swapDefect4D` + `exists_exitSide_for_generalRange_heatBath_gap`
     so that a single finite patch side `m > 2` with `IsInteriorPatchGaugeInvariant m x₀` Poincaré
     constant `Γ_m > 4 * 2 * (4 * 3 ^ 8) / m` (`= 209952 / m`) along unbounded couplings `β ≥ B`
     gives `UnboundedCold (swapDefect4D G s)`.
2. **`BCKP2` (`patch_operatorSq_of_pointwise_poincare`,
   `variableOverlap_subspace_heatBath_poincare`, `barePlaq_patch_overlap_card_ge`,
   `knabe_gaugeInv_bareCutMidSlab_poincare_thirtySix_div_m`):**
   * Exports publicly the `unifHeatBathStep`-invariant subspace variable-overlap Knabe–Lemm
     operator theorem (`(Γ - ((n - N_lo : ℕ) : ℝ) * D_int / n) * gibbsVar ≤ heatBathDirichlet`).
   * Proves on bare `cutMidSlabBoltzmann4D` that two links sharing a `1 × 1` plaquette (`0 <
     commonPlaq e₁ e₂`) share base coordinates in the `2` orthogonal axes of `Fin 4` and vary by at
     most `1` in the `2` plaquette axes, hence lie together in at least `(m - 1) ^ 2 * m ^ 2`
     patches `dressedCubePatch4D m x₀` (`2 ≤ m`, `∀ ρ, m ≤ N ρ`). With `n = m ^ 4` and `D_int = 18`
     (`sum_commonPlaq_le`), the overlap loss is `18 * (2 * m - 1) / m ^ 2 < 36 / m` (`5,832×`
     sharper than `209,952 / m`), giving `(Γ_m - 36 / m) * gibbsVar ≤ heatBathDirichlet` on
     `IsGaugeInvariantObs` whenever `36 / (m : ℝ) < Γ_m` on `IsInteriorPatchGaugeInvariant m x₀`.
3. **`BCKP3` (`swapDefect4D_cold_of_bareCutMidSlab_patch_thirtySix_div_m`,
   `unboundedCold_of_bareCutMidSlab_patch_thirtySix_div_m`):**
   Welds `BCKP2` + `CSH2` + `exists_exitSide_for_generalRange_heatBath_gap`: at any fixed `β ≥ 0`
   where some finite patch side `m ≥ 2` satisfies `36 / (m : ℝ) < Γ_m` on
   `IsInteriorPatchGaugeInvariant m x₀` across `cutMidSlabBoltzmann4D`, there exists `L_exit ≥ 6`
   with `swapDefect4D G s β L ≤ 1 / 80` for all `L ≥ L_exit`; hence `UnboundedCold` holds for
   `swapDefect4D G s` along unbounded `β ≥ B` (and in particular if every fixed `β ≥ 0` admits
   some `m(β) ≥ 2` with `36 / m(β) < Γ_{m(β)}(β)`).
4. **`BCKP4` (`beta_zero_bareCutMidSlab_poincare_and_patch37_nonvacuity`,
   `su2_su3_barePatch_knabe_and_pureGauge_contrast_checks`):**
   Proves unconditionally (`Rule 15.6` non-vacuity) at `β = 0` that `cutMidSlabBoltzmann4D` has
   patch Poincaré constant `Γ_m = 1` on every patch `m ≥ 2`, yielding `36 / 37 < 1` (`γ = 1 / 37`)
   at `m = 37` vs `¬ (36 / (36 : ℝ) < 1)` at `m = 36`, plus `SU(2)`/`SU(3)` instantiations and
   `SU(2)` non-gauge-invariant interior single-link exclusion via `su2DiagI`.

## Attribution & Freshness (`W = 0` on classical tools)

Reversible Markov Cesàro operator-square bounds (Knabe 1988; Lemm 2020) and `L²` Cauchy–Schwarz are
classical (`W = 0`). `GIKL1`–`GIKL3` come from `Aperanton.GaugeInvariantKnabeAndLemmExitWeld4D`
and `exists_exitSide_for_generalRange_heatBath_gap` from
`Aperanton.EvenParityJacobianAndFirstCrossingWeld4D`.

## What this file does not prove

* No finite-patch `IsInteriorPatchGaugeInvariant` Poincaré bound `Γ_m > 36 / m` or
  `Γ_m > 209952 / m`
  is proved above the strong-coupling Dobrushin window `18 * b * β ≤ 1 - γ₀` (`CSH3`). Per `§9BU.3`,
  choosing `L ≥ L_exit(β)` at a fixed coupling `β` targets `UnboundedCold` (`(UNB)`) and does not
  bound the heat-bath Poincaré constant along a coupled UV scaling schedule `hcold_sc` (Wall 1′).
* `(UNB)` is not proved; `hoffB` is not proved; `hcold_sc` is not proved; `hseq` and `hmgf` are not
  proved. The four-dimensional continuum Yang–Mills mass gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.BareCutMidPatchKnabeAndCompactSlopeUNB4D

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.UnboundedCold
open Aperanton.LinkForceSchwingerDyson4D
open Aperanton.OneLinkDobrushinColdWindow4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.CoupledSchurExitAndDressedHeatBath4D
open Aperanton.KnabeHeatBathBlockAndInnerZoneCrossover4D
open Aperanton.GaugeInvariantKnabeAndLemmExitWeld4D
open Aperanton.EvenParityJacobianAndFirstCrossingWeld4D
open Aperanton.SUNCompactSimpleLieGroup4D

noncomputable section

/-! ## Section 1 (`BCKP1`): `§9BU` Plain Row Promotion & `GIKL3` (`c_rect = 0, Φ = 0`) Weld -/

/-- Transfers the sublinear length and gap conditions from
    `exists_exitSide_for_generalRange_heatBath_gap` (`r₀ = 2`) to the plain `CSH2` constants
    (`16000` and `30000`). -/
private lemma bckp_plain_scale_of_generalRange {x K L γ c₁ c₂ : ℝ}
    (hx : 0 ≤ x) (hK : x ≤ K) (hL : 0 < L) (hc1 : 16000 ≤ c₁) (hc2 : 30000 ≤ c₂)
    (h1 : c₁ * Real.log (Real.exp 1 + K) ≤ L)
    (h2 : c₂ * Real.log (Real.exp 1 + K) / L ≤ γ) :
    16000 * Real.log (Real.exp 1 + x) ≤ L ∧
      30000 * Real.log (Real.exp 1 + x) / L ≤ γ := by
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hpos : 0 < Real.exp 1 + x := by linarith
  have hlog_le : Real.log (Real.exp 1 + x) ≤ Real.log (Real.exp 1 + K) :=
    Real.log_le_log hpos (by linarith)
  have hlog_nn : 0 ≤ Real.log (Real.exp 1 + x) := by
    have h := Real.log_le_log he (by linarith : Real.exp 1 ≤ Real.exp 1 + x)
    rw [Real.log_exp] at h
    linarith
  refine ⟨?_, ?_⟩
  · calc 16000 * Real.log (Real.exp 1 + x) ≤ c₁ * Real.log (Real.exp 1 + K) :=
          mul_le_mul hc1 hlog_le hlog_nn (by linarith)
      _ ≤ L := h1
  · have hnum : 30000 * Real.log (Real.exp 1 + x) ≤ c₂ * Real.log (Real.exp 1 + K) :=
      mul_le_mul hc2 hlog_le hlog_nn (by linarith)
    exact (div_le_div_of_nonneg_right hnum hL.le).trans h2

/-- **`BCKP1a` (`unboundedCold_of_plain_cutMidSlab_heatBath_gap`).** Library promotion of `§9BU`
    Row 38 (statement-clean, zero inline let-bindings in `Prop`): for any compact group `G` and
    continuous class function `s` (`|s g| ≤ b`), if above every `B : ℝ` there exist `β ≥ B`
    (`0 ≤ β`), `γ > 0`, and arbitrarily large sides `L ≥ L_min` (`6 ≤ L`, `[NeZero L]`) where every
    bounded `IsGaugeInvariantObs` obeys `γ * gibbsVar ≤ heatBathDirichlet` under
    `cutMidSlabBoltzmann4D` on `boxHalf4D L` and `boxFull4D L` (`τ, u ∈ [0, 1]`), then
    `UnboundedCold (swapDefect4D G s)` holds. -/
theorem unboundedCold_of_plain_cutMidSlab_heatBath_gap
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h x : G, s (h * x * h⁻¹) = s x)
    {b : ℝ} (hb : ∀ g, |s g| ≤ b)
    (hgap : ∀ B : ℝ, ∃ β : ℝ, B ≤ β ∧ 0 ≤ β ∧ ∃ γ : ℝ, 0 < γ ∧
      ∀ L_min : ℕ, ∃ (L : ℕ) (_ : NeZero L), 6 ≤ L ∧ L_min ≤ L ∧
        (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
          ∀ {f : (Link4D (boxHalf4D L) → G) → ℝ} {Kf : ℝ},
            Measure.Obs f Kf → IsGaugeInvariantObs f →
            γ * gibbsVar (probHaar G)
                (cutMidSlabBoltzmann4D (N := boxHalf4D L) L s β τ u) f ≤
              heatBathDirichlet (probHaar G)
                (cutMidSlabBoltzmann4D (N := boxHalf4D L) L s β τ u) f) ∧
        (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
          ∀ {f : (Link4D (boxFull4D L) → G) → ℝ} {Kf : ℝ},
            Measure.Obs f Kf → IsGaugeInvariantObs f →
            γ * gibbsVar (probHaar G)
                (cutMidSlabBoltzmann4D (N := boxFull4D L) L s β τ u) f ≤
              heatBathDirichlet (probHaar G)
                (cutMidSlabBoltzmann4D (N := boxFull4D L) L s β τ u) f)) :
    UnboundedCold (swapDefect4D G s) := by
  intro B
  obtain ⟨β, hBβ, hβ0, γ, hγ, hsides⟩ := hgap B
  have hb0 : 0 ≤ b := (abs_nonneg _).trans (hb 1)
  obtain ⟨M_min, _, _, hscale⟩ :=
    exists_exitSide_for_generalRange_heatBath_gap 0 2 (by norm_num)
      (B_Φ := b * β) (β_max := 0) (C_rect := 0) (γ₀ := γ)
      (mul_nonneg hb0 hβ0) le_rfl le_rfl hγ
  obtain ⟨L, hL_nz, hL6, hLmin, hph, hpf⟩ := hsides M_min
  let _ : NeZero L := hL_nz
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  obtain ⟨hlen2, hgap2⟩ := @hscale L hLmin 0 0 (by simp) (by simp)
  have hx : 0 ≤ b * β * (L : ℝ) ^ 3 := mul_nonneg (mul_nonneg hb0 hβ0) (by positivity)
  obtain ⟨hlen, hgs⟩ := bckp_plain_scale_of_generalRange hx
    (by
      simp only [Nat.cast_zero, Nat.cast_ofNat, abs_zero, mul_zero, zero_add]
      nlinarith [hx])
    hL_pos (by norm_num) (by norm_num) hlen2 hgap2
  refine ⟨β, hBβ, L, by omega,
    swapDefect4D_le_bar_of_cutMidSlab_heatBath_gap hL6 hs hs_conj hb hβ0 hγ.le hlen hgs ?_ ?_⟩
  · intro τ hτ u hu f Kf hf hf_gi
    exact hph τ hτ u hu hf hf_gi
  · intro τ hτ u hu f Kf hf hf_gi
    exact hpf τ hτ u hu hf hf_gi

/-- **`BCKP1b` (`unboundedCold_of_bareDressedCutMid_patch_knabe_gap`).** Direct weld of `GIKL3`
    (`knabe_gaugeInv_dressedCutMid_poincare_of_interiorGaugeInv_patch_gap` at `r₀ = 2`,
    `c_rect = 0`, `Φ = 0`), `CSXD3c` (`dressedCutMid_lazyHeatBath_cold_of_gap`),
    `dressedSwapDefect4D_zero_eq_swapDefect4D`, and
    `exists_exitSide_for_generalRange_heatBath_gap`: if along unbounded couplings `β ≥ B` (`0 ≤ β`)
    there exist one finite patch side `m > 2` and `Γ_m > 4 * 2 * (4 * 3 ^ 8) / m` (`= 209952 / m`)
    such that for arbitrarily large `L ≥ m`, every `m ^ 4`-patch `dressedCubePatch4D m x₀`
    satisfies `Γ_m * gibbsVar ≤ heatBathDirichlet` solely on `IsInteriorPatchGaugeInvariant m x₀`
    under `dressedCutMidBoltzmann4D (r₀ := 2) L s β 0 0 τ u` (`τ, u ∈ [0, 1]`), then
    `UnboundedCold (swapDefect4D G s)` holds. -/
theorem unboundedCold_of_bareDressedCutMid_patch_knabe_gap
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h x : G, s (h * x * h⁻¹) = s x)
    {b : ℝ} (hb : ∀ g, |s g| ≤ b)
    (hpatch : ∀ B : ℝ, ∃ β : ℝ, B ≤ β ∧ 0 ≤ β ∧
      ∃ (m : ℕ), 2 < m ∧ ∃ Γ_m : ℝ,
        4 * (2 : ℝ) * (4 * ((2 + 1 : ℕ) : ℝ) ^ 8) / (m : ℝ) < Γ_m ∧
        ∀ L_min : ℕ, ∃ (L : ℕ) (_ : NeZero L), m ≤ L ∧ L_min ≤ L ∧
          (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
            ∀ (x₀ : Site4D (boxHalf4D L)) (ω : Link4D (boxHalf4D L) → G)
              {g : (dressedCubePatch4D m x₀ → G) → ℝ} {Kg : ℝ},
              Measure.Obs g Kg → IsInteriorPatchGaugeInvariant m x₀ g →
              Γ_m * gibbsVar (probHaar G)
                  (fun σ : dressedCubePatch4D m x₀ → G ↦
                    dressedCutMidBoltzmann4D (N := boxHalf4D L) (r₀ := 2) L s β 0 0 τ u
                      (patchUpdate ω σ)) g ≤
                heatBathDirichlet (probHaar G)
                  (fun σ : dressedCubePatch4D m x₀ → G ↦
                    dressedCutMidBoltzmann4D (N := boxHalf4D L) (r₀ := 2) L s β 0 0 τ u
                      (patchUpdate ω σ)) g) ∧
          (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
            ∀ (x₀ : Site4D (boxFull4D L)) (ω : Link4D (boxFull4D L) → G)
              {g : (dressedCubePatch4D m x₀ → G) → ℝ} {Kg : ℝ},
              Measure.Obs g Kg → IsInteriorPatchGaugeInvariant m x₀ g →
              Γ_m * gibbsVar (probHaar G)
                  (fun σ : dressedCubePatch4D m x₀ → G ↦
                    dressedCutMidBoltzmann4D (N := boxFull4D L) (r₀ := 2) L s β 0 0 τ u
                      (patchUpdate ω σ)) g ≤
                heatBathDirichlet (probHaar G)
                  (fun σ : dressedCubePatch4D m x₀ → G ↦
                    dressedCutMidBoltzmann4D (N := boxFull4D L) (r₀ := 2) L s β 0 0 τ u
                      (patchUpdate ω σ)) g)) :
    UnboundedCold (swapDefect4D G s) := by
  intro B
  obtain ⟨β, hBβ, hβ0, m, hm2, Γ_m, hΓ_gt, hsides⟩ := hpatch B
  have hb0 : 0 ≤ b := (abs_nonneg _).trans (hb 1)
  set γ₀ : ℝ := Γ_m - 4 * (2 : ℝ) * (4 * ((2 + 1 : ℕ) : ℝ) ^ 8) / (m : ℝ)
  have hγ₀_pos : 0 < γ₀ := sub_pos.mpr hΓ_gt
  obtain ⟨M_min, h16, _, hscale⟩ :=
    exists_exitSide_for_generalRange_heatBath_gap 0 2 (by decide)
      (B_Φ := 6 * b * |β|) (β_max := 0) (C_rect := 0) (γ₀ := γ₀)
      (by positivity) le_rfl le_rfl hγ₀_pos
  obtain ⟨L, hL_nz, hmL, hLmin, hph, hpf⟩ := hsides M_min
  let _ : NeZero L := hL_nz
  have hL_pos : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  obtain ⟨hlen0, hgap0⟩ := @hscale L hLmin 0 0 (by simp) (by simp)
  have hlen : 500 * ((2 : ℕ) : ℝ) * (4 * ((2 + 1 : ℕ) : ℝ) ^ 8) *
      Real.log (Real.exp 1 +
        ((2 : ℕ) : ℝ) * (6 * b * |β| + 12 * b * |(0 : ℝ)| + 0) * (L : ℝ) ^ 3) ≤ (L : ℝ) := by
    simpa only [Nat.cast_zero, abs_zero, mul_zero, zero_add, add_zero] using hlen0
  have hgap : 1000 * ((2 : ℕ) : ℝ) * (4 * ((2 + 1 : ℕ) : ℝ) ^ 8) *
      Real.log (Real.exp 1 +
        ((2 : ℕ) : ℝ) * (6 * b * |β| + 12 * b * |(0 : ℝ)| + 0) * (L : ℝ) ^ 3) / (L : ℝ) ≤ γ₀ := by
    simpa only [Nat.cast_zero, abs_zero, mul_zero, zero_add, add_zero] using hgap0
  have hm_half : ∀ ρ : Fin 4, m ≤ boxHalf4D L ρ := by
    intro ρ
    fin_cases ρ
    · exact hmL
    · change m ≤ 2 * L; omega
    · change m ≤ 2 * L; omega
    · change m ≤ 2 * L; omega
  have hm_full : ∀ ρ : Fin 4, m ≤ boxFull4D L ρ := by
    intro ρ
    fin_cases ρ <;> (change m ≤ 2 * L; omega)
  have hΦ_cont : Continuous (0 : (PatchLinkIdx 2 → G) → ℝ) := continuous_const
  have hΦ_gi : IsPatchGaugeInvariant (0 : (PatchLinkIdx 2 → G) → ℝ) := fun _ _ ↦ rfl
  have hΦ_bd : ∀ p : PatchLinkIdx 2 → G, |(0 : (PatchLinkIdx 2 → G) → ℝ) p| ≤ 0 := by simp
  have hpoinc_half : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ∀ {f : (Link4D (boxHalf4D L) → G) → ℝ} {Kf : ℝ},
        Measure.Obs f Kf → IsGaugeInvariantObs f →
        γ₀ * gibbsVar (probHaar G)
            (dressedCutMidBoltzmann4D (N := boxHalf4D L) (r₀ := 2) L s β 0 0 τ u) f ≤
          heatBathDirichlet (probHaar G)
            (dressedCutMidBoltzmann4D (N := boxHalf4D L) (r₀ := 2) L s β 0 0 τ u) f :=
    fun τ hτ u hu _ _ hf hf_gi ↦
      knabe_gaugeInv_dressedCutMid_poincare_of_interiorGaugeInv_patch_gap
        (by decide) hm2 hm_half hs hs_conj hb β 0 hΦ_cont hΦ_gi hΦ_bd τ u
        (hph τ hτ u hu) hγ₀_pos hf hf_gi
  have hpoinc_full : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ∀ {f : (Link4D (boxFull4D L) → G) → ℝ} {Kf : ℝ},
        Measure.Obs f Kf → IsGaugeInvariantObs f →
        γ₀ * gibbsVar (probHaar G)
            (dressedCutMidBoltzmann4D (N := boxFull4D L) (r₀ := 2) L s β 0 0 τ u) f ≤
          heatBathDirichlet (probHaar G)
            (dressedCutMidBoltzmann4D (N := boxFull4D L) (r₀ := 2) L s β 0 0 τ u) f :=
    fun τ hτ u hu _ _ hf hf_gi ↦
      knabe_gaugeInv_dressedCutMid_poincare_of_interiorGaugeInv_patch_gap
        (by decide) hm2 hm_full hs hs_conj hb β 0 hΦ_cont hΦ_gi hΦ_bd τ u
        (hpf τ hτ u hu) hγ₀_pos hf hf_gi
  have hcold160 := dressedCutMid_lazyHeatBath_cold_of_gap
    (L := L) (r₀ := 2) (by decide) hs hs_conj hb β 0 hΦ_cont hΦ_gi hΦ_bd
    hγ₀_pos.le hlen hgap hpoinc_half hpoinc_full
  have hlpa_h : localPatchAction4D (N := boxHalf4D L) (0 : (PatchLinkIdx 2 → G) → ℝ) =
      fun _ ↦ 0 := by
    funext U
    exact localPatchAction4D_zero U
  have hlpa_f : localPatchAction4D (N := boxFull4D L) (0 : (PatchLinkIdx 2 → G) → ℝ) =
      fun _ ↦ 0 := by
    funext U
    exact localPatchAction4D_zero U
  rw [hlpa_h, hlpa_f, dressedSwapDefect4D_zero_eq_swapDefect4D G s hβ0] at hcold160
  have hcold80 : swapDefect4D G s β L ≤ 1 / 80 :=
    (le_abs_self _).trans (hcold160.trans (by norm_num))
  exact ⟨β, hBβ, L, hL_pos, hcold80⟩

/-! ## Section 2 (`BCKP2`): Subspace Variable-Overlap Knabe & Sharp `36 / m` Bare Overlap -/

private lemma bckp_condExp_sub {S : Type*} [Finite S] [DecidableEq S]
    {G : Type*} [MeasurableSpace G] (μ : MeasureTheory.Measure G)
    [IsProbabilityMeasure μ] [Nonempty G]
    {W : (S → G) → ℝ} {m M : ℝ} (hW : Measure.Weight W m M)
    (s : S) {f g : (S → G) → ℝ} {Kf Kg : ℝ}
    (hf : Measure.Obs f Kf) (hg : Measure.Obs g Kg) (ω : S → G) :
    Measure.condExp μ W s (fun ω' ↦ f ω' - g ω') ω =
      Measure.condExp μ W s f ω - Measure.condExp μ W s g ω := by
  let _ : Fintype S := Fintype.ofFinite S
  unfold Measure.condExp
  have hif : Integrable (fun x ↦ Measure.cond μ W s ω x * f (Function.update ω s x)) μ :=
    (Measure.cond_integrable (μ := μ) hW s ω).mul_bdd
      (hf.meas.comp (Measure.measurable_update_spin ω s)).aestronglyMeasurable
      (Eventually.of_forall fun _ ↦ by rw [Real.norm_eq_abs]; exact hf.bd _)
  have hig : Integrable (fun x ↦ Measure.cond μ W s ω x * g (Function.update ω s x)) μ :=
    (Measure.cond_integrable (μ := μ) hW s ω).mul_bdd
      (hg.meas.comp (Measure.measurable_update_spin ω s)).aestronglyMeasurable
      (Eventually.of_forall fun _ ↦ by rw [Real.norm_eq_abs]; exact hg.bd _)
  have hpt : (fun x ↦ Measure.cond μ W s ω x *
      (f (Function.update ω s x) - g (Function.update ω s x))) =
      fun x ↦ Measure.cond μ W s ω x * f (Function.update ω s x) -
        Measure.cond μ W s ω x * g (Function.update ω s x) := by
    funext x
    ring
  rw [hpt, MeasureTheory.integral_sub hif hig]

private lemma bckp_condExp_smul {S : Type*} [DecidableEq S]
    {G : Type*} [MeasurableSpace G] (μ : MeasureTheory.Measure G)
    (W : (S → G) → ℝ) (s : S) (c : ℝ) (f : (S → G) → ℝ) (ω : S → G) :
    Measure.condExp μ W s (fun ω' ↦ c * f ω') ω =
      c * Measure.condExp μ W s f ω := by
  unfold Measure.condExp
  have hpt : (fun x ↦ Measure.cond μ W s ω x * (c * f (Function.update ω s x))) =
      fun x ↦ c * (Measure.cond μ W s ω x * f (Function.update ω s x)) := by
    funext x
    ring
  rw [hpt, MeasureTheory.integral_const_mul]

private lemma bckp_obs_fluct {S : Type*} [Finite S] [DecidableEq S]
    {G : Type*} [MeasurableSpace G] (μ : MeasureTheory.Measure G)
    [IsProbabilityMeasure μ] [Nonempty G]
    {W : (S → G) → ℝ} {m M : ℝ} (hW : Measure.Weight W m M)
    (s : S) {f : (S → G) → ℝ} {Kf : ℝ} (hf : Measure.Obs f Kf) :
    Measure.Obs (gibbsFluctProj μ W s f) (Kf + Kf) := by
  let _ : Fintype S := Fintype.ofFinite S
  exact obs_sub hf (Measure.condExp_obs (μ := μ) hW s hf)

private lemma bckp_fluct_self_adj {S : Type*} [Fintype S] [DecidableEq S]
    {G : Type*} [MeasurableSpace G] (μ : MeasureTheory.Measure G)
    [IsProbabilityMeasure μ] [Nonempty G]
    {W : (S → G) → ℝ} {m M : ℝ} (hW : Measure.Weight W m M)
    (s : S) {f g : (S → G) → ℝ} {Kf Kg : ℝ}
    (hf : Measure.Obs f Kf) (hg : Measure.Obs g Kg) :
    Measure.gibbs μ W (fun ω ↦ gibbsFluctProj μ W s f ω * g ω) =
      Measure.gibbs μ W (fun ω ↦ f ω * gibbsFluctProj μ W s g ω) ∧
    Measure.gibbs μ W (fun ω ↦ gibbsFluctProj μ W s f ω * g ω) =
      Measure.gibbs μ W (fun ω ↦ gibbsFluctProj μ W s f ω * gibbsFluctProj μ W s g ω) := by
  have hcf := Measure.condExp_obs (μ := μ) hW s hf
  have hcg := Measure.condExp_obs (μ := μ) hW s hg
  have hc := gibbs_condExp_mul_eq μ hW s hf hg
  have hL : (fun ω ↦ gibbsFluctProj μ W s f ω * g ω) =
      fun ω ↦ f ω * g ω - Measure.condExp μ W s f ω * g ω := by
    funext ω; unfold gibbsFluctProj; ring
  have hR : (fun ω ↦ f ω * gibbsFluctProj μ W s g ω) =
      fun ω ↦ f ω * g ω - f ω * Measure.condExp μ W s g ω := by
    funext ω; unfold gibbsFluctProj; ring
  have hM : (fun ω ↦ gibbsFluctProj μ W s f ω * gibbsFluctProj μ W s g ω) =
      fun ω ↦ (f ω * g ω - Measure.condExp μ W s f ω * g ω) -
        (f ω * Measure.condExp μ W s g ω -
          Measure.condExp μ W s f ω * Measure.condExp μ W s g ω) := by
    funext ω; unfold gibbsFluctProj; ring
  have h1 : Measure.gibbs μ W (fun ω ↦ gibbsFluctProj μ W s f ω * g ω) =
      Measure.gibbs μ W (fun ω ↦ f ω * gibbsFluctProj μ W s g ω) := by
    rw [hL, hR, Measure.gibbs_sub (μ := μ) hW (obs_mul hf hg) (obs_mul hcf hg),
      Measure.gibbs_sub (μ := μ) hW (obs_mul hf hg) (obs_mul hf hcg), hc.2]
  have h2 : Measure.gibbs μ W (fun ω ↦ gibbsFluctProj μ W s f ω * g ω) =
      Measure.gibbs μ W (fun ω ↦ gibbsFluctProj μ W s f ω * gibbsFluctProj μ W s g ω) := by
    rw [hL, hM,
      Measure.gibbs_sub (μ := μ) hW (obs_sub (obs_mul hf hg) (obs_mul hcf hg))
        (obs_sub (obs_mul hf hcg) (obs_mul hcf hcg)),
      Measure.gibbs_sub (μ := μ) hW (obs_mul hf hg) (obs_mul hcf hg),
      Measure.gibbs_sub (μ := μ) hW (obs_mul hf hcg) (obs_mul hcf hcg),
      ← hc.2, hc.1, sub_self, sub_zero]
  exact ⟨h1, h2⟩

private lemma bckp_gibbsVar_le_crude_dirichlet
    {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    {G : Type*} [MeasurableSpace G] (μ : MeasureTheory.Measure G)
    [IsProbabilityMeasure μ] [Nonempty G]
    {W : (S → G) → ℝ} {m M : ℝ} (hW : Measure.Weight W m M)
    {g : (S → G) → ℝ} {Kg : ℝ} (hg : Measure.Obs g Kg) :
    gibbsVar μ W g ≤ (M / m) ^ 2 * heatBathDirichlet μ W g := by
  let W₀ : (S → G) → ℝ := fun _ ↦ 1
  have hW₀ : Measure.Weight W₀ 1 1 :=
    ⟨measurable_const, zero_lt_one, fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  have hm_pos : 0 < m := hW.mpos
  have hm_le_M : m ≤ M :=
    (hW.lo (fun _ ↦ Classical.arbitrary G)).trans (hW.hi (fun _ ↦ Classical.arbitrary G))
  have hM_pos : 0 < M := lt_of_lt_of_le hm_pos hm_le_M
  have hZ₀ : ∫ ω, W₀ ω ∂(Measure.conf μ) = 1 := by
    dsimp [W₀]
    simp [MeasureTheory.integral_const, MeasureTheory.probReal_univ]
  have hZW_lo : m ≤ ∫ ω, W ω ∂(Measure.conf μ) := by
    have h := MeasureTheory.integral_mono
      (MeasureTheory.integrable_const (μ := Measure.conf μ) m)
      (Measure.integrable_W (μ := μ) hW) hW.lo
    simpa only [MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul] using h
  have hZW_hi : ∫ ω, W ω ∂(Measure.conf μ) ≤ M := by
    have h := MeasureTheory.integral_mono
      (Measure.integrable_W (μ := μ) hW)
      (MeasureTheory.integrable_const (μ := Measure.conf μ) M) hW.hi
    simpa only [MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul] using h
  have hZW_pos : 0 < ∫ ω, W ω ∂(Measure.conf μ) := lt_of_lt_of_le hm_pos hZW_lo
  have hW_le_W₀ : ∀ {φ : (S → G) → ℝ} {Kφ : ℝ}, Measure.Obs φ Kφ → (∀ ω, 0 ≤ φ ω) →
      Measure.gibbs μ W φ ≤ (M / m) * Measure.gibbs μ W₀ φ := by
    intro φ Kφ hφ hφ_nn
    unfold Measure.gibbs
    rw [hZ₀, div_one]
    have hint_nn : 0 ≤ ∫ ω, W ω * φ ω ∂(Measure.conf μ) :=
      MeasureTheory.integral_nonneg fun ω ↦ mul_nonneg (hW.pos ω).le (hφ_nn ω)
    have hint_le : ∫ ω, W ω * φ ω ∂(Measure.conf μ) ≤ M * ∫ ω, W₀ ω * φ ω ∂(Measure.conf μ) := by
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_mono (Measure.integrable_W_mul hW hφ)
        ((Measure.integrable_W_mul hW₀ hφ).const_mul M) fun ω ↦ ?_
      dsimp [W₀]
      rw [one_mul]
      exact mul_le_mul_of_nonneg_right (hW.hi ω) (hφ_nn ω)
    calc (∫ ω, W ω * φ ω ∂(Measure.conf μ)) / ∫ ω, W ω ∂(Measure.conf μ)
        ≤ (∫ ω, W ω * φ ω ∂(Measure.conf μ)) / m :=
          div_le_div_of_nonneg_left hint_nn hm_pos hZW_lo
      _ ≤ (M * ∫ ω, W₀ ω * φ ω ∂(Measure.conf μ)) / m :=
          div_le_div_of_nonneg_right hint_le hm_pos.le
      _ = (M / m) * ∫ ω, W₀ ω * φ ω ∂(Measure.conf μ) := by ring
  have hW₀_le_W : ∀ {φ : (S → G) → ℝ} {Kφ : ℝ}, Measure.Obs φ Kφ → (∀ ω, 0 ≤ φ ω) →
      Measure.gibbs μ W₀ φ ≤ (M / m) * Measure.gibbs μ W φ := by
    intro φ Kφ hφ hφ_nn
    unfold Measure.gibbs
    rw [hZ₀, div_one]
    have hint_nn : 0 ≤ ∫ ω, W ω * φ ω ∂(Measure.conf μ) :=
      MeasureTheory.integral_nonneg fun ω ↦ mul_nonneg (hW.pos ω).le (hφ_nn ω)
    have hint_lo : m * ∫ ω, W₀ ω * φ ω ∂(Measure.conf μ) ≤ ∫ ω, W ω * φ ω ∂(Measure.conf μ) := by
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_mono ((Measure.integrable_W_mul hW₀ hφ).const_mul m)
        (Measure.integrable_W_mul hW hφ) fun ω ↦ ?_
      dsimp [W₀]
      rw [one_mul]
      exact mul_le_mul_of_nonneg_right (hW.lo ω) (hφ_nn ω)
    have hdiv_M : (∫ ω, W ω * φ ω ∂(Measure.conf μ)) / M ≤
        (∫ ω, W ω * φ ω ∂(Measure.conf μ)) / ∫ ω, W ω ∂(Measure.conf μ) :=
      div_le_div_of_nonneg_left hint_nn hZW_pos hZW_hi
    have h1 : ∫ ω, W₀ ω * φ ω ∂(Measure.conf μ) ≤ (M / m) *
        ((∫ ω, W ω * φ ω ∂(Measure.conf μ)) / M) := by
      have hm : ∫ ω, W₀ ω * φ ω ∂(Measure.conf μ) ≤
          (∫ ω, W ω * φ ω ∂(Measure.conf μ)) / m :=
        (le_div_iff₀ hm_pos).mpr (by linarith [hint_lo])
      have heq : (∫ ω, W ω * φ ω ∂(Measure.conf μ)) / m =
          (M / m) * ((∫ ω, W ω * φ ω ∂(Measure.conf μ)) / M) := by
        field_simp [hM_pos.ne', hm_pos.ne']
      rwa [heq] at hm
    exact h1.trans (mul_le_mul_of_nonneg_left hdiv_M (div_nonneg hM_pos.le hm_pos.le))
  set c₀ := Measure.gibbs μ W₀ g
  set cW := Measure.gibbs μ W g
  let uW : (S → G) → ℝ := fun ω ↦ g ω - cW
  let u₀ : (S → G) → ℝ := fun ω ↦ g ω - c₀
  have huW : Measure.Obs uW (Kg + |cW|) := obs_sub hg (obs_const cW)
  have hu₀ : Measure.Obs u₀ (Kg + |c₀|) := obs_sub hg (obs_const c₀)
  have huW_mean : Measure.gibbs μ W uW = 0 := by
    change Measure.gibbs μ W (fun ω ↦ g ω - cW) = 0
    rw [Measure.gibbs_sub (μ := μ) hW hg (obs_const cW), gibbs_const μ hW cW, sub_self]
  have hvar_W_le : gibbsVar μ W g ≤ (M / m) * gibbsVar μ W₀ g := by
    have hdecomp : (fun ω ↦ (u₀ ω) ^ 2) =
        fun ω ↦ (uW ω) ^ 2 + (2 * (cW - c₀) * uW ω + (cW - c₀) ^ 2) := by
      funext ω; dsimp [u₀, uW]; ring
    have heq := congrArg (Measure.gibbs μ W) hdecomp
    rw [gibbs_add hW (obs_sq huW)
        (obs_add (obs_smul (2 * (cW - c₀)) huW) (obs_const ((cW - c₀) ^ 2))),
      gibbs_add hW (obs_smul (2 * (cW - c₀)) huW) (obs_const ((cW - c₀) ^ 2)),
      gibbs_smul (2 * (cW - c₀)) W uW, huW_mean, mul_zero, zero_add,
      gibbs_const μ hW ((cW - c₀) ^ 2)] at heq
    have h1 : gibbsVar μ W g ≤ Measure.gibbs μ W (fun ω ↦ (u₀ ω) ^ 2) := by
      change Measure.gibbs μ W (fun ω ↦ (uW ω) ^ 2) ≤ _
      linarith [heq, sq_nonneg (cW - c₀)]
    exact h1.trans (hW_le_W₀ (obs_sq hu₀) (fun _ ↦ sq_nonneg _))
  have hW₀_int : Measure.Interdep μ W₀ (fun _ _ ↦ 0) := by
    intro s t _ ω x
    have hc : Measure.cond μ W₀ s (Function.update ω t x) = Measure.cond μ W₀ s ω := rfl
    rw [hc, Measure.tv_self]
  have hpoinc₀ : gibbsVar μ W₀ g ≤ heatBathDirichlet μ W₀ g := by
    have h := heatBathDirichlet_ge_of_interdep μ hW₀ (fun _ _ ↦ 0) (fun _ _ ↦ le_rfl) hW₀_int
      le_rfl zero_le_one (fun _ ↦ by simp) hg
    linarith
  have hdir_le : heatBathDirichlet μ W₀ g ≤ (M / m) * heatBathDirichlet μ W g := by
    unfold heatBathDirichlet
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    let d₀ : (S → G) → ℝ := gibbsFluctProj μ W₀ s g
    let ψ : (S → G) → ℝ := fun ω ↦ Measure.condExp μ W₀ s g ω - Measure.condExp μ W s g ω
    have hd₀ : Measure.Obs d₀ (Kg + Kg) := bckp_obs_fluct μ hW₀ s hg
    have hψ : Measure.Obs ψ (Kg + Kg) :=
      obs_sub (Measure.condExp_obs (μ := μ) hW₀ s hg) (Measure.condExp_obs (μ := μ) hW s hg)
    have hψ_inv : ∀ ω, Measure.condExp μ W₀ s ψ ω = ψ ω := by
      intro ω
      unfold Measure.condExp
      have hupd : ∀ x : G, ψ (Function.update ω s x) = ψ ω := fun x ↦ by
        dsimp [ψ]
        rw [Measure.condExp_update, Measure.condExp_update]
      simp_rw [hupd]
      rw [MeasureTheory.integral_mul_const, Measure.cond_integral (μ := μ) hW₀ s ω, one_mul]
    have horth : Measure.gibbs μ W₀ (fun ω ↦ d₀ ω * ψ ω) = 0 := by
      have hmul : (fun ω ↦ d₀ ω * ψ ω) =
          fun ω ↦ g ω * ψ ω - Measure.condExp μ W₀ s g ω * ψ ω := by
        funext ω; dsimp [d₀, gibbsFluctProj]; ring
      rw [hmul, Measure.gibbs_sub (μ := μ) hW₀ (obs_mul hg hψ)
        (obs_mul (Measure.condExp_obs (μ := μ) hW₀ s hg) hψ)]
      have hcs := (gibbs_condExp_mul_eq μ hW₀ s hg hψ).2
      simp_rw [hψ_inv] at hcs
      linarith
    have hsq_split : Measure.gibbs μ W₀ (fun ω ↦ (g ω - Measure.condExp μ W s g ω) ^ 2) =
        Measure.gibbs μ W₀ (fun ω ↦ (d₀ ω) ^ 2) +
          Measure.gibbs μ W₀ (fun ω ↦ (ψ ω) ^ 2) := by
      have hpt : (fun ω ↦ (g ω - Measure.condExp μ W s g ω) ^ 2) =
          fun ω ↦ (d₀ ω) ^ 2 + (2 * (d₀ ω * ψ ω) + (ψ ω) ^ 2) := by
        funext ω; dsimp [d₀, ψ, gibbsFluctProj]; ring
      rw [hpt, gibbs_add hW₀ (obs_sq hd₀) (obs_add (obs_smul 2 (obs_mul hd₀ hψ)) (obs_sq hψ)),
        gibbs_add hW₀ (obs_smul 2 (obs_mul hd₀ hψ)) (obs_sq hψ),
        gibbs_smul 2 W₀ _, horth, mul_zero, zero_add]
    have hψ2_nn : 0 ≤ Measure.gibbs μ W₀ (fun ω ↦ (ψ ω) ^ 2) :=
      gibbs_nonneg hW₀ (obs_sq hψ) (fun _ ↦ sq_nonneg _)
    have hd₀_le : Measure.gibbs μ W₀ (fun ω ↦ (g ω - Measure.condExp μ W₀ s g ω) ^ 2) ≤
        Measure.gibbs μ W₀ (fun ω ↦ (g ω - Measure.condExp μ W s g ω) ^ 2) := by
      change Measure.gibbs μ W₀ (fun ω ↦ (d₀ ω) ^ 2) ≤ _
      linarith [hsq_split, hψ2_nn]
    exact hd₀_le.trans
      (hW₀_le_W (obs_sq (obs_sub hg (Measure.condExp_obs (μ := μ) hW s hg)))
        (fun _ ↦ sq_nonneg _))
  have hratio_nn : 0 ≤ M / m := div_nonneg hM_pos.le hm_pos.le
  calc gibbsVar μ W g
      ≤ (M / m) * gibbsVar μ W₀ g := hvar_W_le
    _ ≤ (M / m) * heatBathDirichlet μ W₀ g := mul_le_mul_of_nonneg_left hpoinc₀ hratio_nn
    _ ≤ (M / m) * ((M / m) * heatBathDirichlet μ W g) :=
        mul_le_mul_of_nonneg_left hdir_le hratio_nn
    _ = (M / m) ^ 2 * heatBathDirichlet μ W g := by ring

private lemma bckp_measurable_patchUpdate {S G : Type*} [DecidableEq S] [MeasurableSpace G]
    {B : Finset S} (ω : S → G) :
    Measurable (fun τ : B → G ↦ patchUpdate ω τ) := by
  rw [measurable_pi_iff]
  intro s
  unfold patchUpdate
  by_cases hs : s ∈ B
  · simp only [hs, ↓reduceDIte]
    exact measurable_pi_apply (⟨s, hs⟩ : B)
  · simp only [hs, ↓reduceDIte]
    exact measurable_const

private lemma bckp_measurable_patchUpdate_joint {S G : Type*} [DecidableEq S] [MeasurableSpace G]
    (B : Finset S) :
    Measurable (fun p : (S → G) × (B → G) ↦ patchUpdate p.1 p.2) := by
  rw [measurable_pi_iff]
  intro s
  unfold patchUpdate
  by_cases hs : s ∈ B
  · simp only [hs, ↓reduceDIte]
    exact (measurable_pi_apply (⟨s, hs⟩ : B)).comp measurable_snd
  · simp only [hs, ↓reduceDIte]
    exact (measurable_pi_apply s).comp measurable_fst

private lemma bckp_patchUpdate_idem {S G : Type*} [DecidableEq S] {B : Finset S}
    (ω : S → G) (τ₁ τ₂ : B → G) :
    patchUpdate (patchUpdate ω τ₁) τ₂ = patchUpdate ω τ₂ := by
  funext s
  unfold patchUpdate
  by_cases hs : s ∈ B <;> simp [hs]

private lemma bckp_patchUpdate_update_mem {S G : Type*} [DecidableEq S] {B : Finset S}
    (ω : S → G) (τ : B → G) {s : S} (hs : s ∈ B) (x : G) :
    Function.update (patchUpdate ω τ) s x =
      patchUpdate ω (Function.update τ ⟨s, hs⟩ x) := by
  funext r
  by_cases hrs : r = s
  · subst hrs; simp [patchUpdate, hs]
  · unfold patchUpdate
    rw [Function.update_of_ne hrs]
    by_cases hr : r ∈ B
    · simp only [hr, ↓reduceDIte]
      have hne : (⟨r, hr⟩ : B) ≠ ⟨s, hs⟩ := fun h ↦ hrs (congrArg Subtype.val h)
      rw [Function.update_of_ne hne]
    · simp only [hr, ↓reduceDIte]

private lemma bckp_patchUpdate_update_left_mem {S G : Type*} [DecidableEq S] {B : Finset S}
    (ω : S → G) (τ : B → G) {s : S} (hs : s ∈ B) (x : G) :
    patchUpdate (Function.update ω s x) τ = patchUpdate ω τ := by
  funext r
  unfold patchUpdate
  by_cases hr : r ∈ B
  · simp [hr]
  · simp only [hr, ↓reduceDIte]
    have hrs : r ≠ s := fun h ↦ hr (h ▸ hs)
    rw [Function.update_of_ne hrs]

private lemma bckp_weight_patchUpdate {S : Type*} [DecidableEq S]
    {G : Type*} [MeasurableSpace G]
    {W : (S → G) → ℝ} {m M : ℝ} (hW : Measure.Weight W m M)
    (B : Finset S) (ω : S → G) :
    Measure.Weight (fun τ : B → G ↦ W (patchUpdate ω τ)) m M :=
  ⟨hW.meas.comp (bckp_measurable_patchUpdate ω), hW.mpos, fun _ ↦ hW.lo _, fun _ ↦ hW.hi _⟩

private lemma bckp_obs_patchUpdate {S : Type*} [DecidableEq S]
    {G : Type*} [MeasurableSpace G]
    {f : (S → G) → ℝ} {Kf : ℝ} (hf : Measure.Obs f Kf)
    (B : Finset S) (ω : S → G) :
    Measure.Obs (fun τ : B → G ↦ f (patchUpdate ω τ)) Kf :=
  ⟨hf.meas.comp (bckp_measurable_patchUpdate ω), fun _ ↦ hf.bd _⟩

private lemma bckp_obs_condExpSub {S : Type*} [DecidableEq S]
    {G : Type*} [MeasurableSpace G] (μ : MeasureTheory.Measure G)
    [IsProbabilityMeasure μ] [Nonempty G]
    {W : (S → G) → ℝ} {m M : ℝ} (hW : Measure.Weight W m M)
    (B : Finset S) {f : (S → G) → ℝ} {Kf : ℝ} (hf : Measure.Obs f Kf) :
    Measure.Obs (condExpSub μ W B f) Kf := by
  have hjW : Measurable (fun p : (S → G) × (B → G) ↦ W (patchUpdate p.1 p.2)) :=
    hW.meas.comp (bckp_measurable_patchUpdate_joint B)
  have hjf : Measurable (fun p : (S → G) × (B → G) ↦ f (patchUpdate p.1 p.2)) :=
    hf.meas.comp (bckp_measurable_patchUpdate_joint B)
  have hnum_m : Measurable (fun ω : S → G ↦
      ∫ τ : B → G, W (patchUpdate ω τ) * f (patchUpdate ω τ) ∂(Measure.conf μ)) :=
    ((hjW.mul hjf).stronglyMeasurable.integral_prod_right').measurable
  have hden_m : Measurable (fun ω : S → G ↦
      ∫ τ : B → G, W (patchUpdate ω τ) ∂(Measure.conf μ)) :=
    (hjW.stronglyMeasurable.integral_prod_right').measurable
  refine ⟨hnum_m.div hden_m, fun ω ↦ ?_⟩
  change |Measure.gibbs μ (fun τ : B → G ↦ W (patchUpdate ω τ))
      (fun τ : B → G ↦ f (patchUpdate ω τ))| ≤ Kf
  exact Measure.abs_gibbs_le (μ := μ) (bckp_weight_patchUpdate hW B ω)
    (bckp_obs_patchUpdate hf B ω) Kf (fun _ ↦ hf.bd _)

private lemma bckp_condExp_condExpSub_mem {S : Type*} [Finite S] [DecidableEq S]
    {G : Type*} [MeasurableSpace G] (μ : MeasureTheory.Measure G)
    [IsProbabilityMeasure μ] [Nonempty G]
    {W : (S → G) → ℝ} {m M : ℝ} (hW : Measure.Weight W m M)
    (B : Finset S) {f : (S → G) → ℝ} {s : S} (hs : s ∈ B) (ω : S → G) :
    Measure.condExp μ W s (condExpSub μ W B f) ω = condExpSub μ W B f ω := by
  let _ : Fintype S := Fintype.ofFinite S
  unfold Measure.condExp
  have hupd : ∀ x : G, condExpSub μ W B f (Function.update ω s x) = condExpSub μ W B f ω := by
    intro x
    unfold condExpSub
    simp_rw [bckp_patchUpdate_update_left_mem ω _ hs x]
  simp_rw [hupd]
  rw [MeasureTheory.integral_mul_const, Measure.cond_integral (μ := μ) hW s ω, one_mul]

private lemma bckp_gibbs_condExpSub {S : Type*} [Fintype S] [DecidableEq S]
    {G : Type*} [MeasurableSpace G] (μ : MeasureTheory.Measure G)
    [IsProbabilityMeasure μ] [Nonempty G]
    {W : (S → G) → ℝ} {m M : ℝ} (hW : Measure.Weight W m M)
    (B : Finset S) {f : (S → G) → ℝ} {Kf : ℝ} (hf : Measure.Obs f Kf) :
    Measure.gibbs μ W (condExpSub μ W B f) = Measure.gibbs μ W f := by
  obtain ⟨g₀⟩ : Nonempty G := inferInstance
  unfold Measure.gibbs
  congr 1
  let P : S → Prop := fun s ↦ s ∈ B
  let me := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : S ↦ G) P
  let μB : Measure (Subtype P → G) := Measure.conf μ
  let μBc : Measure (Subtype (fun s ↦ ¬ P s) → G) :=
    @Measure.pi (Subtype (fun s ↦ ¬ P s)) (fun _ ↦ G)
      (Subtype.fintype (fun s ↦ ¬ P s)) _ (fun _ ↦ μ)
  have : IsProbabilityMeasure μBc :=
    @Measure.pi.instIsProbabilityMeasure (Subtype (fun s ↦ ¬ P s)) (fun _ ↦ G)
      (Subtype.fintype (fun s ↦ ¬ P s)) _ (fun _ ↦ μ) _
  have hμB_eq : (@Measure.pi (Subtype P) (fun _ ↦ G)
      (Subtype.fintype P) _ (fun _ ↦ μ)) = μB := by
    unfold μB Measure.conf
    congr 1
    exact Subsingleton.elim _ _
  have hmp : MeasurePreserving me.symm (μB.prod μBc) (Measure.conf μ) := by
    rw [← hμB_eq]
    exact (MeasureTheory.measurePreserving_piEquivPiSubtypeProd (fun _ : S ↦ μ) P).symm
  let baseCfg : (Subtype (fun s ↦ ¬ P s) → G) → (S → G) :=
    fun η s ↦ if hs : s ∈ B then g₀ else η ⟨s, hs⟩
  have hsymm_eq : ∀ p : (B → G) × (Subtype (fun s ↦ ¬ P s) → G),
      me.symm p = patchUpdate (baseCfg p.2) p.1 := by
    rintro ⟨τ, η⟩
    funext s
    by_cases hs : s ∈ B
    · simp [me, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd,
        patchUpdate, P, hs]
    · simp [me, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd,
        patchUpdate, baseCfg, P, hs]
  have hces := bckp_obs_condExpSub μ hW B hf
  have hintL_p : Integrable (fun p : (B → G) × (Subtype (fun s ↦ ¬ P s) → G) ↦
      W (me.symm p) * condExpSub μ W B f (me.symm p)) (μB.prod μBc) := by
    change Integrable ((fun ω ↦ W ω * condExpSub μ W B f ω) ∘ me.symm) (μB.prod μBc)
    rw [← me.symm.measurableEmbedding.integrable_map_iff, hmp.map_eq]
    exact Measure.integrable_W_mul (μ := μ) hW hces
  have hintR_p : Integrable (fun p : (B → G) × (Subtype (fun s ↦ ¬ P s) → G) ↦
      W (me.symm p) * f (me.symm p)) (μB.prod μBc) := by
    change Integrable ((fun ω ↦ W ω * f ω) ∘ me.symm) (μB.prod μBc)
    rw [← me.symm.measurableEmbedding.integrable_map_iff, hmp.map_eq]
    exact Measure.integrable_W_mul (μ := μ) hW hf
  rw [← hmp.map_eq, me.symm.measurableEmbedding.integral_map,
    me.symm.measurableEmbedding.integral_map,
    MeasureTheory.integral_prod_symm _ hintL_p, MeasureTheory.integral_prod_symm _ hintR_p]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun η ↦ ?_)
  have hces_const : ∀ τ : B → G,
      condExpSub μ W B f (me.symm (τ, η)) = condExpSub μ W B f (baseCfg η) := by
    intro τ
    rw [hsymm_eq (τ, η)]
    unfold condExpSub
    simp_rw [bckp_patchUpdate_idem (baseCfg η) τ]
  simp_rw [hces_const, hsymm_eq]
  rw [MeasureTheory.integral_mul_const]
  unfold condExpSub
  have hZpos : 0 < ∫ τ : B → G, W (patchUpdate (baseCfg η) τ) ∂(Measure.conf μ) :=
    Measure.integral_W_pos (μ := μ) (bckp_weight_patchUpdate hW B (baseCfg η))
  exact mul_div_cancel₀ _ hZpos.ne'

/-- **`BCKP2a`, part 1 (`patch_operatorSq_of_pointwise_poincare`).** Pointwise single-observable
    patch operator-square inequality: if `f` satisfies `Γ * gibbsVar ≤ heatBathDirichlet` on its
    own patch restrictions `τ ↦ f (patchUpdate ω τ)` across all exterior `ω`, then
    `Γ * ∑_{s ∈ B} E_W[(P_s f)^2] ≤ E_W[(∑_{s ∈ B} P_s f)^2]` without needing non-gauge-invariant
    observables on `B`. -/
theorem patch_operatorSq_of_pointwise_poincare
    {S : Type*} [Fintype S] [DecidableEq S]
    {G : Type*} [MeasurableSpace G] (μ : MeasureTheory.Measure G)
    [IsProbabilityMeasure μ] [Nonempty G]
    {W : (S → G) → ℝ} {m M : ℝ} (hW : Measure.Weight W m M)
    (B : Finset S) {Γ : ℝ} (hΓ0 : 0 ≤ Γ)
    {f : (S → G) → ℝ} {Kf : ℝ} (hf : Measure.Obs f Kf)
    (hpatch_f : ∀ ω : S → G,
      Γ * gibbsVar μ (fun τ : B → G ↦ W (patchUpdate ω τ)) (fun τ ↦ f (patchUpdate ω τ)) ≤
        heatBathDirichlet μ (fun τ : B → G ↦ W (patchUpdate ω τ)) (fun τ ↦ f (patchUpdate ω τ))) :
    Γ * (∑ s ∈ B, Measure.gibbs μ W (fun ω ↦ (gibbsFluctProj μ W s f ω) ^ 2)) ≤
      Measure.gibbs μ W (fun ω ↦ (∑ s ∈ B, gibbsFluctProj μ W s f ω) ^ 2) := by
  have hces := bckp_obs_condExpSub μ hW B hf
  set f₀ : (S → G) → ℝ := fun ω ↦ f ω - condExpSub μ W B f ω
  have hf₀ : Measure.Obs f₀ (Kf + Kf) := obs_sub hf hces
  have hcond_s : ∀ (ω : S → G) (b : B) (τ : B → G),
      Measure.condExp μ (fun τ' : B → G ↦ W (patchUpdate ω τ')) b
        (fun τ' : B → G ↦ f (patchUpdate ω τ')) τ =
      Measure.condExp μ W b.1 f (patchUpdate ω τ) := by
    intro ω b τ
    have hz : Measure.zsite μ (fun τ' : B → G ↦ W (patchUpdate ω τ')) b τ =
        Measure.zsite μ W b.1 (patchUpdate ω τ) := by
      unfold Measure.zsite
      refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [bckp_patchUpdate_update_mem ω τ b.2 x]
    unfold Measure.condExp Measure.cond
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [hz, bckp_patchUpdate_update_mem ω τ b.2 x]
  have hpt_ineq : ∀ ω : S → G,
      Γ * condExpSub μ W B (fun ω' ↦ f₀ ω' ^ 2) ω ≤
        condExpSub μ W B (fun ω' ↦ ∑ s ∈ B, (gibbsFluctProj μ W s f ω') ^ 2) ω := by
    intro ω
    have hp := hpatch_f ω
    have hvar_eq : gibbsVar μ (fun τ : B → G ↦ W (patchUpdate ω τ))
        (fun τ : B → G ↦ f (patchUpdate ω τ)) =
        condExpSub μ W B (fun ω' ↦ f₀ ω' ^ 2) ω := by
      dsimp only [f₀]
      unfold gibbsVar Measure.gibbs condExpSub
      congr 1
      refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun τ ↦ ?_)
      dsimp only
      simp_rw [bckp_patchUpdate_idem ω τ]
    have hdir_eq : heatBathDirichlet μ (fun τ : B → G ↦ W (patchUpdate ω τ))
        (fun τ : B → G ↦ f (patchUpdate ω τ)) =
        condExpSub μ W B (fun ω' ↦ ∑ s ∈ B, (gibbsFluctProj μ W s f ω') ^ 2) ω := by
      unfold heatBathDirichlet
      have hterm : ∀ b : B,
          Measure.gibbs μ (fun τ : B → G ↦ W (patchUpdate ω τ))
            (fun τ ↦ (f (patchUpdate ω τ) -
              Measure.condExp μ (fun τ' ↦ W (patchUpdate ω τ')) b
                (fun τ' ↦ f (patchUpdate ω τ')) τ) ^ 2) =
          condExpSub μ W B (fun ω' ↦ (gibbsFluctProj μ W b.1 f ω') ^ 2) ω := by
        intro b
        unfold Measure.gibbs condExpSub gibbsFluctProj
        congr 1
        refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun τ ↦ ?_)
        dsimp only
        rw [hcond_s ω b τ]
      simp_rw [hterm]
      have hB_eq : (∑ b : B,
          condExpSub μ W B (fun ω' ↦ (gibbsFluctProj μ W b.1 f ω') ^ 2) ω) =
          ∑ s ∈ B, condExpSub μ W B (fun ω' ↦ (gibbsFluctProj μ W s f ω') ^ 2) ω :=
        Finset.sum_coe_sort B (fun s ↦
          condExpSub μ W B (fun ω' ↦ (gibbsFluctProj μ W s f ω') ^ 2) ω)
      rw [hB_eq]
      have hWB := bckp_weight_patchUpdate hW B ω
      change (∑ s ∈ B, Measure.gibbs μ (fun τ : B → G ↦ W (patchUpdate ω τ))
          (fun τ ↦ (gibbsFluctProj μ W s f (patchUpdate ω τ)) ^ 2)) =
        Measure.gibbs μ (fun τ : B → G ↦ W (patchUpdate ω τ))
          (fun τ ↦ ∑ s ∈ B, (gibbsFluctProj μ W s f (patchUpdate ω τ)) ^ 2)
      exact (gibbs_finset_sum B hWB fun s _ ↦
        bckp_obs_patchUpdate (obs_sq (bckp_obs_fluct μ hW s hf)) B ω).symm
    rwa [hvar_eq, hdir_eq] at hp
  have hsum_sq_obs := obs_finset_sum B fun s _ ↦ obs_sq (bckp_obs_fluct μ hW s hf)
  have hpart1 : Γ * Measure.gibbs μ W (fun ω ↦ f₀ ω ^ 2) ≤
      ∑ s ∈ B, Measure.gibbs μ W (fun ω ↦ (gibbsFluctProj μ W s f ω) ^ 2) := by
    rw [← bckp_gibbs_condExpSub μ hW B (obs_sq hf₀),
      ← gibbs_smul Γ W (condExpSub μ W B (fun ω' ↦ f₀ ω' ^ 2)),
      ← gibbs_finset_sum B hW (fun s _ ↦ obs_sq (bckp_obs_fluct μ hW s hf)),
      ← bckp_gibbs_condExpSub μ hW B hsum_sq_obs]
    have hdiff_nn : ∀ ω, 0 ≤ condExpSub μ W B
        (fun ω' ↦ ∑ s ∈ B, (gibbsFluctProj μ W s f ω') ^ 2) ω -
        Γ * condExpSub μ W B (fun ω' ↦ f₀ ω' ^ 2) ω := fun ω ↦ sub_nonneg.mpr (hpt_ineq ω)
    have h1 := gibbs_nonneg (μ := μ) hW
      (obs_sub (bckp_obs_condExpSub μ hW B hsum_sq_obs)
        (obs_smul Γ (bckp_obs_condExpSub μ hW B (obs_sq hf₀)))) hdiff_nn
    rw [Measure.gibbs_sub (μ := μ) hW (bckp_obs_condExpSub μ hW B hsum_sq_obs)
      (obs_smul Γ (bckp_obs_condExpSub μ hW B (obs_sq hf₀)))] at h1
    linarith
  let HB : (S → G) → ℝ := fun ω ↦ ∑ s ∈ B, gibbsFluctProj μ W s f ω
  have hHB : Measure.Obs HB (∑ _s ∈ B, (Kf + Kf)) :=
    obs_finset_sum B fun s _ ↦ bckp_obs_fluct μ hW s hf
  have hPs_f₀ : ∀ s ∈ B, ∀ ω, gibbsFluctProj μ W s f₀ ω = gibbsFluctProj μ W s f ω := by
    intro s hs ω
    unfold gibbsFluctProj f₀
    rw [bckp_condExp_sub μ hW s hf hces ω, bckp_condExp_condExpSub_mem μ hW B hs ω]
    ring
  have hcross_eq : (∑ s ∈ B, Measure.gibbs μ W (fun ω ↦ (gibbsFluctProj μ W s f ω) ^ 2)) =
      Measure.gibbs μ W (fun ω ↦ f₀ ω * HB ω) := by
    have hterm : ∀ s ∈ B, Measure.gibbs μ W (fun ω ↦ (gibbsFluctProj μ W s f ω) ^ 2) =
        Measure.gibbs μ W (fun ω ↦ f₀ ω * gibbsFluctProj μ W s f ω) := by
      intro s hs
      have hpt1 : (fun ω ↦ (gibbsFluctProj μ W s f ω) ^ 2) =
          fun ω ↦ gibbsFluctProj μ W s f₀ ω * gibbsFluctProj μ W s f₀ ω := by
        funext ω; rw [hPs_f₀ s hs ω, sq]
      have hpt2 : (fun ω ↦ f₀ ω * gibbsFluctProj μ W s f ω) =
          fun ω ↦ f₀ ω * gibbsFluctProj μ W s f₀ ω := by
        funext ω; rw [hPs_f₀ s hs ω]
      rw [hpt1, hpt2]
      have sa := bckp_fluct_self_adj μ hW s hf₀ hf₀
      exact sa.2.symm.trans sa.1
    rw [Finset.sum_congr rfl hterm,
      ← gibbs_finset_sum B hW (fun s _ ↦ obs_mul hf₀ (bckp_obs_fluct μ hW s hf))]
    congr 1
    funext ω
    exact (Finset.mul_sum B (fun s ↦ gibbsFluctProj μ W s f ω) (f₀ ω)).symm
  set D_B := ∑ s ∈ B, Measure.gibbs μ W (fun ω ↦ (gibbsFluctProj μ W s f ω) ^ 2)
  have hDB_nn : 0 ≤ D_B := Finset.sum_nonneg fun s _ ↦
    gibbs_nonneg hW (obs_sq (bckp_obs_fluct μ hW s hf)) (fun _ ↦ sq_nonneg _)
  rcases eq_or_lt_of_le hDB_nn with hDB0 | hDB_pos
  · rw [← hDB0, mul_zero]
    exact gibbs_nonneg hW (obs_sq hHB) (fun _ ↦ sq_nonneg _)
  · have hcs := gibbs_cauchy_schwarz μ hW hf₀ hHB
    rw [← hcross_eq] at hcs
    have hmul1 : Γ * D_B ^ 2 ≤ Γ * (Measure.gibbs μ W (fun ω ↦ f₀ ω ^ 2) *
        Measure.gibbs μ W (fun ω ↦ HB ω ^ 2)) :=
      mul_le_mul_of_nonneg_left hcs hΓ0
    have hHB_nn : 0 ≤ Measure.gibbs μ W (fun ω ↦ HB ω ^ 2) :=
      gibbs_nonneg hW (obs_sq hHB) (fun _ ↦ sq_nonneg _)
    have hmul2 : (Γ * Measure.gibbs μ W (fun ω ↦ f₀ ω ^ 2)) *
        Measure.gibbs μ W (fun ω ↦ HB ω ^ 2) ≤
        D_B * Measure.gibbs μ W (fun ω ↦ HB ω ^ 2) :=
      mul_le_mul_of_nonneg_right hpart1 hHB_nn
    have hcomb : D_B * (Γ * D_B) ≤ D_B * Measure.gibbs μ W (fun ω ↦ HB ω ^ 2) := by
      linarith
    exact le_of_mul_le_mul_left hcomb hDB_pos

private lemma bckp_heatBath_poincare_of_subspace_operatorSq
    {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    {G : Type*} [MeasurableSpace G] (μ : MeasureTheory.Measure G)
    [IsProbabilityMeasure μ] [Nonempty G]
    {W : (S → G) → ℝ} {m M : ℝ} (hW : Measure.Weight W m M)
    (P : ((S → G) → ℝ) → Prop)
    (hP_sub_const : ∀ {f : (S → G) → ℝ} (c : ℝ), P f → P (fun ω ↦ f ω - c))
    (hP_step : ∀ {f : (S → G) → ℝ}, P f → P (unifHeatBathStep μ W f))
    (hP_sum_smul : ∀ (k : ℕ) (c : ℝ) (fn : ℕ → (S → G) → ℝ),
      (∀ j, P (fn j)) → P (fun ω ↦ c * ∑ j ∈ Finset.range k, fn j ω))
    {γ : ℝ} (hγ : 0 < γ)
    (hop : ∀ {g : (S → G) → ℝ} {Kg : ℝ}, Measure.Obs g Kg → P g →
      γ * heatBathDirichlet μ W g ≤
        Measure.gibbs μ W (fun ω ↦ (∑ s : S, gibbsFluctProj μ W s g ω) ^ 2))
    {h : (S → G) → ℝ} {Kh : ℝ} (hh : Measure.Obs h Kh) (hPh : P h) :
    γ * gibbsVar μ W h ≤ heatBathDirichlet μ W h := by
  have hNS_pos : (0 : ℝ) < (Fintype.card S : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  set NS : ℝ := (Fintype.card S : ℝ)
  set μh := Measure.gibbs μ W h
  set u : (S → G) → ℝ := fun ω ↦ h ω - μh
  have hu : Measure.Obs u (Kh + |μh|) := obs_sub hh (obs_const μh)
  have hPu : P u := hP_sub_const μh hPh
  have hu_mean : Measure.gibbs μ W u = 0 := by
    change Measure.gibbs μ W (fun ω ↦ h ω - μh) = 0
    rw [Measure.gibbs_sub (μ := μ) hW hh (obs_const μh), gibbs_const μ hW μh, sub_self]
  have hdir_u : heatBathDirichlet μ W u = heatBathDirichlet μ W h := by
    unfold heatBathDirichlet
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    congr 1; funext ω; dsimp [u]
    rw [bckp_condExp_sub μ hW s hh (obs_const μh) ω]
    have hc : Measure.condExp μ W s (fun _ ↦ μh) ω = μh := by
      unfold Measure.condExp
      rw [MeasureTheory.integral_mul_const, Measure.cond_integral (μ := μ) hW s ω, one_mul]
    rw [hc]; ring
  have hvar_u : gibbsVar μ W h = Measure.gibbs μ W (fun ω ↦ u ω ^ 2) := rfl
  rw [hvar_u, ← hdir_u]
  have hDu_nn : 0 ≤ heatBathDirichlet μ W u := Finset.sum_nonneg fun s _ ↦
    gibbs_nonneg hW (obs_sq (bckp_obs_fluct μ hW s hu)) (fun _ ↦ sq_nonneg _)
  rcases eq_or_lt_of_le hDu_nn with hDu0 | hDu_pos
  · have hcrude := bckp_gibbsVar_le_crude_dirichlet μ hW hu
    have hvu : gibbsVar μ W u = Measure.gibbs μ W (fun ω ↦ u ω ^ 2) := by
      unfold gibbsVar; rw [hu_mean]; simp_rw [sub_zero]
    rw [hvu, ← hDu0, mul_zero] at hcrude
    have hu2_nn := gibbs_nonneg (μ := μ) hW (obs_sq hu) (fun _ ↦ sq_nonneg _)
    have hu2_0 : Measure.gibbs μ W (fun ω ↦ u ω ^ 2) = 0 := le_antisymm hcrude hu2_nn
    rw [hu2_0, mul_zero]
    exact hDu_nn
  · let H_op : ((S → G) → ℝ) → (S → G) → ℝ := fun g ω ↦ ∑ s : S, gibbsFluctProj μ W s g ω
    have hH_obs : ∀ {g : (S → G) → ℝ} {Kg : ℝ}, Measure.Obs g Kg →
        Measure.Obs (H_op g) (∑ _s : S, (Kg + Kg)) :=
      fun hg ↦ obs_finset_sum Finset.univ fun s _ ↦ bckp_obs_fluct μ hW s hg
    have hH_upper : ∀ {g : (S → G) → ℝ} {Kg : ℝ} (hg : Measure.Obs g Kg),
        Measure.gibbs μ W (fun ω ↦ (H_op g ω) ^ 2) ≤ NS * heatBathDirichlet μ W g := by
      intro g Kg hg
      have hpt : ∀ ω, (H_op g ω) ^ 2 ≤ NS * ∑ s : S, (gibbsFluctProj μ W s g ω) ^ 2 := fun ω ↦ by
        simpa [H_op, NS] using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset S))
          (f := fun s ↦ gibbsFluctProj μ W s g ω)
      have hobsR := obs_smul NS (obs_finset_sum Finset.univ fun s _ ↦
        obs_sq (bckp_obs_fluct μ hW s hg))
      have hnn := gibbs_nonneg (μ := μ) hW (obs_sub hobsR (obs_sq (hH_obs hg)))
        fun ω ↦ sub_nonneg.mpr (hpt ω)
      rw [Measure.gibbs_sub (μ := μ) hW hobsR (obs_sq (hH_obs hg)),
        gibbs_smul NS W _,
        gibbs_finset_sum Finset.univ hW (fun s _ ↦ obs_sq (bckp_obs_fluct μ hW s hg))] at hnn
      unfold heatBathDirichlet
      unfold gibbsFluctProj at hnn
      linarith
    have hH_bilin : ∀ {f g : (S → G) → ℝ} {Kf Kg : ℝ}
        (hf : Measure.Obs f Kf) (hg : Measure.Obs g Kg),
        (∑ s : S, Measure.gibbs μ W
          (fun ω ↦ gibbsFluctProj μ W s f ω * gibbsFluctProj μ W s g ω)) =
          Measure.gibbs μ W (fun ω ↦ f ω * H_op g ω) ∧
        Measure.gibbs μ W (fun ω ↦ f ω * H_op g ω) =
          Measure.gibbs μ W (fun ω ↦ H_op f ω * g ω) := by
      intro f g Kf Kg hf hg
      have hterm1 : ∀ s : S,
          Measure.gibbs μ W (fun ω ↦ gibbsFluctProj μ W s f ω * gibbsFluctProj μ W s g ω) =
            Measure.gibbs μ W (fun ω ↦ f ω * gibbsFluctProj μ W s g ω) := fun s ↦ by
        have sa := bckp_fluct_self_adj μ hW s hf hg
        exact sa.2.symm.trans sa.1
      have hterm2 : ∀ s : S,
          Measure.gibbs μ W (fun ω ↦ f ω * gibbsFluctProj μ W s g ω) =
            Measure.gibbs μ W (fun ω ↦ gibbsFluctProj μ W s f ω * g ω) := fun s ↦
        (bckp_fluct_self_adj μ hW s hf hg).1.symm
      have h1 : (∑ s : S, Measure.gibbs μ W
          (fun ω ↦ gibbsFluctProj μ W s f ω * gibbsFluctProj μ W s g ω)) =
          Measure.gibbs μ W (fun ω ↦ f ω * H_op g ω) := by
        simp_rw [hterm1, ← gibbs_finset_sum Finset.univ hW
          (fun s _ ↦ obs_mul hf (bckp_obs_fluct μ hW s hg))]
        congr 1; funext ω; exact (Finset.mul_sum Finset.univ _ (f ω)).symm
      have h2 : Measure.gibbs μ W (fun ω ↦ f ω * H_op g ω) =
          Measure.gibbs μ W (fun ω ↦ H_op f ω * g ω) := by
        rw [← h1]
        simp_rw [hterm1, hterm2]
        rw [← gibbs_finset_sum Finset.univ hW
          (fun s _ ↦ obs_mul (bckp_obs_fluct μ hW s hf) hg)]
        congr 1; funext ω; exact (Finset.sum_mul Finset.univ _ (g ω)).symm
      exact ⟨h1, h2⟩
    have hD_le_NS_sq : ∀ {g : (S → G) → ℝ} {Kg : ℝ} (hg : Measure.Obs g Kg),
        heatBathDirichlet μ W g ≤ NS * Measure.gibbs μ W (fun ω ↦ g ω ^ 2) := by
      intro g Kg hg
      have hbil := (hH_bilin hg hg).1
      have hDu_eq : heatBathDirichlet μ W g = Measure.gibbs μ W (fun ω ↦ g ω * H_op g ω) := by
        unfold heatBathDirichlet
        unfold gibbsFluctProj at hbil
        simpa [sq] using hbil
      have hcs := gibbs_cauchy_schwarz μ hW hg (hH_obs hg)
      rw [← hDu_eq] at hcs
      have hup := hH_upper hg
      have hg2_nn := gibbs_nonneg (μ := μ) hW (obs_sq hg) (fun _ ↦ sq_nonneg _)
      have hDg_nn : 0 ≤ heatBathDirichlet μ W g := Finset.sum_nonneg fun s _ ↦
        gibbs_nonneg hW (obs_sq (bckp_obs_fluct μ hW s hg)) (fun _ ↦ sq_nonneg _)
      rcases eq_or_lt_of_le hDg_nn with h0 | hpos
      · rw [← h0]; exact mul_nonneg hNS_pos.le hg2_nn
      · have hm := hcs.trans (mul_le_mul_of_nonneg_left hup hg2_nn)
        nlinarith
    have hγ_le_NS : γ ≤ NS := by
      have h1 := (hop hu hPu).trans (hH_upper hu)
      exact le_of_mul_le_mul_right h1 hDu_pos
    let T := unifHeatBathStep μ W
    have hT_eq : ∀ (g : (S → G) → ℝ) (ω : S → G),
        T g ω = g ω - NS⁻¹ * H_op g ω := by
      intro g ω
      unfold T unifHeatBathStep H_op gibbsFluctProj
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp [hNS_pos.ne']
      ring
    have hT_obs : ∀ {g : (S → G) → ℝ} {Kg : ℝ}, Measure.Obs g Kg → Measure.Obs (T g) Kg := by
      intro g Kg hg
      unfold T unifHeatBathStep
      have hsum := obs_finset_sum Finset.univ
        (fun s _ ↦ Measure.condExp_obs (μ := μ) hW s hg)
      refine ⟨measurable_const.mul hsum.meas, fun ω ↦ ?_⟩
      rw [abs_mul, abs_of_pos (inv_pos.mpr hNS_pos)]
      have hb := hsum.bd ω
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hb
      calc NS⁻¹ * |∑ s : S, Measure.condExp μ W s g ω|
          ≤ NS⁻¹ * (NS * Kg) := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hNS_pos.le)
        _ = Kg := inv_mul_cancel_left₀ hNS_pos.ne' Kg
    have hr_obs : ∀ k : ℕ, Measure.Obs (T^[k] u) (Kh + |μh|) := by
      intro k; induction k with
      | zero => exact hu
      | succ k ih => rw [Function.iterate_succ_apply']; exact hT_obs ih
    have hr_P : ∀ k : ℕ, P (T^[k] u) := by
      intro k; induction k with
      | zero => exact hPu
      | succ k ih => rw [Function.iterate_succ_apply']; exact hP_step ih
    have hr_mean : ∀ k : ℕ, Measure.gibbs μ W (T^[k] u) = 0 := by
      intro k; induction k with
      | zero => exact hu_mean
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        change Measure.gibbs μ W (unifHeatBathStep μ W (T^[k] u)) = 0
        unfold unifHeatBathStep
        rw [gibbs_smul _ W _,
          gibbs_finset_sum Finset.univ hW
            (fun s _ ↦ Measure.condExp_obs (μ := μ) hW s (hr_obs k))]
        have hterm : ∀ s : S, Measure.gibbs μ W (Measure.condExp μ W s (T^[k] u)) = 0 :=
          fun s ↦ (Measure.gibbs_condExp (μ := μ) hW s (hr_obs k)).trans ih
        simp_rw [hterm]
        simp
    have hH_lin_sub : ∀ {f g : (S → G) → ℝ} {Kf Kg : ℝ}
        (hf : Measure.Obs f Kf) (hg : Measure.Obs g Kg) (c : ℝ) (ω : S → G),
        H_op (fun η ↦ f η - c * g η) ω = H_op f ω - c * H_op g ω := by
      intro f g Kf Kg hf hg c ω
      unfold H_op gibbsFluctProj
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [bckp_condExp_sub μ hW s hf (obs_smul c hg) ω, bckp_condExp_smul μ W s c g ω]
      ring
    have hD_step : ∀ k : ℕ,
        heatBathDirichlet μ W (T^[k + 1] u) ≤
          (1 - γ / NS) * heatBathDirichlet μ W (T^[k] u) := by
      intro k
      set rk := T^[k] u
      have hrk := hr_obs k
      have hHr := hH_obs hrk
      have hpt_T : T^[k + 1] u = fun ω ↦ rk ω - NS⁻¹ * H_op rk ω := by
        rw [Function.iterate_succ_apply']
        exact funext (hT_eq rk)
      have hbil_T := (hH_bilin (hr_obs (k + 1)) (hr_obs (k + 1))).1
      have hD_next : heatBathDirichlet μ W (T^[k + 1] u) =
          Measure.gibbs μ W (fun ω ↦ T^[k + 1] u ω * H_op (T^[k + 1] u) ω) := by
        unfold heatBathDirichlet
        unfold gibbsFluctProj at hbil_T
        simpa [sq] using hbil_T
      have hexp_op : (fun ω ↦ T^[k + 1] u ω * H_op (T^[k + 1] u) ω) =
          fun ω ↦ (rk ω * H_op rk ω -
              NS⁻¹ * (rk ω * H_op (H_op rk) ω + H_op rk ω * H_op rk ω)) +
            (NS⁻¹) ^ 2 * (H_op rk ω * H_op (H_op rk) ω) := by
        funext ω
        have hlin := hH_lin_sub hrk hHr NS⁻¹ ω
        have h1 : T^[k + 1] u ω = rk ω - NS⁻¹ * H_op rk ω := congrFun hpt_T ω
        have h2 : H_op (T^[k + 1] u) ω = H_op rk ω - NS⁻¹ * H_op (H_op rk) ω := by
          rw [hpt_T]; exact hlin
        rw [h1, h2]; ring
      have hHH := hH_obs hHr
      have hsym_r := (hH_bilin hrk hHr).2
      have hDrk : Measure.gibbs μ W (fun ω ↦ rk ω * H_op rk ω) = heatBathDirichlet μ W rk := by
        have hb := (hH_bilin hrk hrk).1
        unfold heatBathDirichlet
        unfold gibbsFluctProj at hb
        simpa [sq] using hb.symm
      have hD_Hr : Measure.gibbs μ W (fun ω ↦ H_op rk ω * H_op (H_op rk) ω) =
          heatBathDirichlet μ W (H_op rk) := by
        have hb := (hH_bilin hHr hHr).1
        unfold heatBathDirichlet
        unfold gibbsFluctProj at hb
        simpa [sq] using hb.symm
      rw [hD_next, hexp_op,
        gibbs_add hW
          (obs_sub (obs_mul hrk hHr)
            (obs_smul NS⁻¹ (obs_add (obs_mul hrk hHH) (obs_mul hHr hHr))))
          (obs_smul (NS⁻¹ ^ 2) (obs_mul hHr hHH)),
        Measure.gibbs_sub (μ := μ) hW (obs_mul hrk hHr)
          (obs_smul NS⁻¹ (obs_add (obs_mul hrk hHH) (obs_mul hHr hHr))),
        gibbs_smul NS⁻¹ W _,
        gibbs_add hW (obs_mul hrk hHH) (obs_mul hHr hHr),
        gibbs_smul (NS⁻¹ ^ 2) W _,
        hsym_r, hDrk, hD_Hr]
      have hsq_eq : (fun ω ↦ H_op rk ω * H_op rk ω) = fun ω ↦ (H_op rk ω) ^ 2 := by
        funext ω; ring
      rw [hsq_eq]
      have h1 := hD_le_NS_sq hHr
      have h2 := hop hrk (hr_P k)
      have hinv2 : (NS⁻¹) ^ 2 * heatBathDirichlet μ W (H_op rk) ≤
          NS⁻¹ * Measure.gibbs μ W (fun ω ↦ (H_op rk ω) ^ 2) := by
        calc (NS⁻¹) ^ 2 * heatBathDirichlet μ W (H_op rk)
            ≤ (NS⁻¹) ^ 2 * (NS * Measure.gibbs μ W (fun ω ↦ (H_op rk ω) ^ 2)) :=
              mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
          _ = NS⁻¹ * Measure.gibbs μ W (fun ω ↦ (H_op rk ω) ^ 2) := by
              field_simp [hNS_pos.ne']
      have h3 : NS⁻¹ * (γ * heatBathDirichlet μ W rk) ≤
          NS⁻¹ * Measure.gibbs μ W (fun ω ↦ (H_op rk ω) ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hNS_pos.le)
      calc heatBathDirichlet μ W rk -
            NS⁻¹ * (Measure.gibbs μ W (fun ω ↦ (H_op rk ω) ^ 2) +
              Measure.gibbs μ W (fun ω ↦ (H_op rk ω) ^ 2)) +
            NS⁻¹ ^ 2 * heatBathDirichlet μ W (H_op rk)
          ≤ heatBathDirichlet μ W rk - NS⁻¹ * (γ * heatBathDirichlet μ W rk) := by
              linarith [hinv2, h3]
        _ = (1 - γ / NS) * heatBathDirichlet μ W rk := by
            field_simp [hNS_pos.ne']
    set q : ℝ := 1 - γ / NS
    have hq_nn : 0 ≤ q := sub_nonneg.mpr ((div_le_one hNS_pos).mpr hγ_le_NS)
    have hq_lt1 : q < 1 := sub_lt_self 1 (div_pos hγ hNS_pos)
    have hD_pow : ∀ k : ℕ,
        heatBathDirichlet μ W (T^[k] u) ≤ q ^ k * heatBathDirichlet μ W u := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        calc heatBathDirichlet μ W (T^[k + 1] u)
            ≤ q * heatBathDirichlet μ W (T^[k] u) := hD_step k
          _ ≤ q * (q ^ k * heatBathDirichlet μ W u) := mul_le_mul_of_nonneg_left ih hq_nn
          _ = q ^ (k + 1) * heatBathDirichlet μ W u := by rw [pow_succ']; ring
    have hr_l2_le : ∀ k : ℕ,
        Measure.gibbs μ W (fun ω ↦ (T^[k] u ω) ^ 2) ≤
          (M / m) ^ 2 * heatBathDirichlet μ W u * q ^ k := by
      intro k
      have hcr := bckp_gibbsVar_le_crude_dirichlet μ hW (hr_obs k)
      have hvk : gibbsVar μ W (T^[k] u) = Measure.gibbs μ W (fun ω ↦ (T^[k] u ω) ^ 2) := by
        unfold gibbsVar; rw [hr_mean k]; simp_rw [sub_zero]
      rw [hvk] at hcr
      calc Measure.gibbs μ W (fun ω ↦ (T^[k] u ω) ^ 2)
          ≤ (M / m) ^ 2 * (q ^ k * heatBathDirichlet μ W u) :=
            hcr.trans (mul_le_mul_of_nonneg_left (hD_pow k) (sq_nonneg _))
        _ = (M / m) ^ 2 * heatBathDirichlet μ W u * q ^ k := by ring
    let v_seq : ℕ → (S → G) → ℝ := fun k ω ↦
      NS⁻¹ * ∑ j ∈ Finset.range k, T^[j] u ω
    have hv_obs : ∀ k : ℕ,
        Measure.Obs (v_seq k) (|NS⁻¹| * ∑ _j ∈ Finset.range k, (Kh + |μh|)) :=
      fun k ↦ obs_smul NS⁻¹ (obs_finset_sum (Finset.range k) fun j _ ↦ hr_obs j)
    have hv_P : ∀ k : ℕ, P (v_seq k) :=
      fun k ↦ hP_sum_smul k NS⁻¹ (fun j ↦ T^[j] u) hr_P
    have hHv_eq : ∀ (k : ℕ) (ω : S → G), H_op (v_seq k) ω = u ω - T^[k] u ω := by
      intro k
      induction k with
      | zero => intro ω; simp [v_seq, H_op, gibbsFluctProj, Measure.condExp]
      | succ k ih =>
        intro ω
        have hv_step : v_seq (k + 1) = fun η ↦ v_seq k η - (-NS⁻¹) * T^[k] u η := by
          funext η; dsimp [v_seq]; rw [Finset.sum_range_succ]; ring
        rw [hv_step, hH_lin_sub (hv_obs k) (hr_obs k) (-NS⁻¹) ω, ih ω,
          Function.iterate_succ_apply', hT_eq (T^[k] u) ω]
        field_simp [hNS_pos.ne']
        ring
    have hseq_ineq : ∀ k : ℕ,
        γ * (Measure.gibbs μ W (fun ω ↦ (u ω - T^[k] u ω) * u ω)) ^ 2 ≤
          Measure.gibbs μ W (fun ω ↦ (u ω - T^[k] u ω) ^ 2) * heatBathDirichlet μ W u := by
      intro k
      set vk := v_seq k
      have hvk := hv_obs k
      have hcs_sum_S : (∑ s : S, Measure.gibbs μ W
          (fun ω ↦ gibbsFluctProj μ W s vk ω * gibbsFluctProj μ W s u ω)) ^ 2 ≤
          heatBathDirichlet μ W vk * heatBathDirichlet μ W u := by
        have hdisc : ∀ t : ℝ, 0 ≤ (heatBathDirichlet μ W vk) * t ^ 2 +
            2 * (∑ s : S, Measure.gibbs μ W
              (fun ω ↦ gibbsFluctProj μ W s vk ω * gibbsFluctProj μ W s u ω)) * t +
            heatBathDirichlet μ W u := by
          intro t
          have hnn : 0 ≤ ∑ s : S, Measure.gibbs μ W
              (fun ω ↦ (t * gibbsFluctProj μ W s vk ω + gibbsFluctProj μ W s u ω) ^ 2) :=
            Finset.sum_nonneg fun s _ ↦ gibbs_nonneg hW
              (obs_sq (obs_add (obs_smul t (bckp_obs_fluct μ hW s hvk))
                (bckp_obs_fluct μ hW s hu))) (fun _ ↦ sq_nonneg _)
          have hterm : ∀ s : S, Measure.gibbs μ W
              (fun ω ↦ (t * gibbsFluctProj μ W s vk ω + gibbsFluctProj μ W s u ω) ^ 2) =
              t ^ 2 * Measure.gibbs μ W (fun ω ↦ (gibbsFluctProj μ W s vk ω) ^ 2) +
                2 * t * Measure.gibbs μ W
                  (fun ω ↦ gibbsFluctProj μ W s vk ω * gibbsFluctProj μ W s u ω) +
                Measure.gibbs μ W (fun ω ↦ (gibbsFluctProj μ W s u ω) ^ 2) := by
            intro s
            have hpvk := bckp_obs_fluct μ hW s hvk
            have hpu := bckp_obs_fluct μ hW s hu
            have hexp :
                (fun ω ↦ (t * gibbsFluctProj μ W s vk ω + gibbsFluctProj μ W s u ω) ^ 2) =
                fun ω ↦ t ^ 2 * (gibbsFluctProj μ W s vk ω) ^ 2 +
                  (2 * t * (gibbsFluctProj μ W s vk ω * gibbsFluctProj μ W s u ω) +
                    (gibbsFluctProj μ W s u ω) ^ 2) := by funext ω; ring
            rw [hexp, gibbs_add hW (obs_smul (t ^ 2) (obs_sq hpvk))
                (obs_add (obs_smul (2 * t) (obs_mul hpvk hpu)) (obs_sq hpu)),
              gibbs_smul (t ^ 2) W _,
              gibbs_add hW (obs_smul (2 * t) (obs_mul hpvk hpu)) (obs_sq hpu),
              gibbs_smul (2 * t) W _]
            ring
          simp_rw [hterm] at hnn
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
            ← Finset.mul_sum] at hnn
          unfold heatBathDirichlet
          unfold gibbsFluctProj at hnn ⊢
          linarith
        set A := heatBathDirichlet μ W vk
        set B := ∑ s : S, Measure.gibbs μ W
          (fun ω ↦ gibbsFluctProj μ W s vk ω * gibbsFluctProj μ W s u ω)
        set C := heatBathDirichlet μ W u
        have hA0 : 0 ≤ A := Finset.sum_nonneg fun s _ ↦
          gibbs_nonneg hW (obs_sq (bckp_obs_fluct μ hW s hvk)) (fun _ ↦ sq_nonneg _)
        rcases eq_or_lt_of_le hA0 with hAz | hAp
        · by_contra hcon
          have hBne : B ≠ 0 := by intro hB0; rw [hB0, ← hAz] at hcon; norm_num at hcon
          have hsp := hdisc (-(C + 1) / (2 * B))
          rw [← hAz, zero_mul, zero_add] at hsp
          have hc : 2 * B * (-(C + 1) / (2 * B)) + C = -1 := by field_simp [hBne]; ring
          linarith
        · have hsp := hdisc (-B / A)
          have hc : A * (-B / A) ^ 2 + 2 * B * (-B / A) + C = C - B ^ 2 / A := by
            field_simp [hAp.ne']; ring
          rw [hc] at hsp
          have hm := mul_le_mul_of_nonneg_left hsp hAp.le
          have hs : A * (C - B ^ 2 / A) = A * C - B ^ 2 := by field_simp [hAp.ne']
          linarith
      have hbil_vk := hH_bilin hvk hu
      rw [hbil_vk.1, hbil_vk.2] at hcs_sum_S
      have hHv_pt : (fun ω ↦ H_op vk ω * u ω) = fun ω ↦ (u ω - T^[k] u ω) * u ω := by
        funext ω; rw [hHv_eq k ω]
      have hHv_sq : (fun ω ↦ (H_op vk ω) ^ 2) = fun ω ↦ (u ω - T^[k] u ω) ^ 2 := by
        funext ω; rw [hHv_eq k ω]
      rw [hHv_pt] at hcs_sum_S
      have hop_vk := hop hvk (hv_P k)
      rw [hHv_sq] at hop_vk
      calc γ * (Measure.gibbs μ W (fun ω ↦ (u ω - T^[k] u ω) * u ω)) ^ 2
          ≤ γ * (heatBathDirichlet μ W vk * heatBathDirichlet μ W u) :=
            mul_le_mul_of_nonneg_left hcs_sum_S hγ.le
        _ = (γ * heatBathDirichlet μ W vk) * heatBathDirichlet μ W u := by ring
        _ ≤ Measure.gibbs μ W (fun ω ↦ (u ω - T^[k] u ω) ^ 2) * heatBathDirichlet μ W u :=
            mul_le_mul_of_nonneg_right hop_vk hDu_nn
    have hr_sq_zero : Tendsto (fun k : ℕ ↦ Measure.gibbs μ W (fun ω ↦ (T^[k] u ω) ^ 2))
        atTop (𝓝 0) := by
      have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt1).const_mul
        ((M / m) ^ 2 * heatBathDirichlet μ W u)
      rw [mul_zero] at hlim
      exact squeeze_zero (fun k ↦ gibbs_nonneg hW (obs_sq (hr_obs k)) (fun _ ↦ sq_nonneg _))
        hr_l2_le hlim
    have hr_u_zero : Tendsto (fun k : ℕ ↦ Measure.gibbs μ W (fun ω ↦ T^[k] u ω * u ω))
        atTop (𝓝 0) := by
      have hsq_zero : Tendsto
          (fun k : ℕ ↦ (Measure.gibbs μ W (fun ω ↦ T^[k] u ω * u ω)) ^ 2)
          atTop (𝓝 0) :=
        squeeze_zero (fun _ ↦ sq_nonneg _)
          (fun k ↦ gibbs_cauchy_schwarz μ hW (hr_obs k) hu)
          (by simpa using hr_sq_zero.mul_const (Measure.gibbs μ W (fun ω ↦ u ω ^ 2)))
      have hcont := (Real.continuous_sqrt.tendsto 0).comp hsq_zero
      simp only [Real.sqrt_zero] at hcont
      change Tendsto (fun k : ℕ ↦
          Real.sqrt ((Measure.gibbs μ W fun ω ↦ T^[k] u ω * u ω) ^ 2))
        atTop (𝓝 0) at hcont
      have habs : (fun k : ℕ ↦ |Measure.gibbs μ W (fun ω ↦ T^[k] u ω * u ω)|) =
          (fun k : ℕ ↦ Real.sqrt ((Measure.gibbs μ W (fun ω ↦ T^[k] u ω * u ω)) ^ 2)) := by
        funext k; exact (Real.sqrt_sq_eq_abs _).symm
      rw [← habs] at hcont
      exact squeeze_zero_norm (fun k ↦ le_of_eq (Real.norm_eq_abs _)) hcont
    set U2 := Measure.gibbs μ W (fun ω ↦ u ω ^ 2)
    have hLHS_lim : Tendsto
        (fun k : ℕ ↦ γ * (Measure.gibbs μ W (fun ω ↦ (u ω - T^[k] u ω) * u ω)) ^ 2)
        atTop (𝓝 (γ * U2 ^ 2)) := by
      have hpt : ∀ k : ℕ, Measure.gibbs μ W (fun ω ↦ (u ω - T^[k] u ω) * u ω) =
          U2 - Measure.gibbs μ W (fun ω ↦ T^[k] u ω * u ω) := by
        intro k
        have hexp : (fun ω ↦ (u ω - T^[k] u ω) * u ω) =
            fun ω ↦ u ω ^ 2 - T^[k] u ω * u ω := by funext ω; ring
        rw [hexp, Measure.gibbs_sub (μ := μ) hW (obs_sq hu) (obs_mul (hr_obs k) hu)]
      simp_rw [hpt]
      have hsub : Tendsto (fun k : ℕ ↦ U2 - Measure.gibbs μ W (fun ω ↦ T^[k] u ω * u ω))
          atTop (𝓝 (U2 - 0)) := tendsto_const_nhds.sub hr_u_zero
      rw [sub_zero] at hsub
      exact (hsub.pow 2).const_mul γ
    have hRHS_lim : Tendsto
        (fun k : ℕ ↦ Measure.gibbs μ W (fun ω ↦ (u ω - T^[k] u ω) ^ 2) *
          heatBathDirichlet μ W u)
        atTop (𝓝 (U2 * heatBathDirichlet μ W u)) := by
      have hpt : ∀ k : ℕ, Measure.gibbs μ W (fun ω ↦ (u ω - T^[k] u ω) ^ 2) =
          (U2 - 2 * Measure.gibbs μ W (fun ω ↦ T^[k] u ω * u ω)) +
            Measure.gibbs μ W (fun ω ↦ (T^[k] u ω) ^ 2) := by
        intro k
        have hexp : (fun ω ↦ (u ω - T^[k] u ω) ^ 2) =
            fun ω ↦ (u ω ^ 2 - 2 * (T^[k] u ω * u ω)) + (T^[k] u ω) ^ 2 := by funext ω; ring
        rw [hexp, gibbs_add hW
            (obs_sub (obs_sq hu) (obs_smul 2 (obs_mul (hr_obs k) hu))) (obs_sq (hr_obs k)),
          Measure.gibbs_sub (μ := μ) hW (obs_sq hu) (obs_smul 2 (obs_mul (hr_obs k) hu)),
          gibbs_smul 2 W _]
      simp_rw [hpt]
      have h1 : Tendsto
          (fun k : ℕ ↦ (U2 - 2 * Measure.gibbs μ W (fun ω ↦ T^[k] u ω * u ω)) +
            Measure.gibbs μ W (fun ω ↦ (T^[k] u ω) ^ 2))
          atTop (𝓝 ((U2 - 2 * 0) + 0)) :=
        (tendsto_const_nhds.sub (hr_u_zero.const_mul 2)).add hr_sq_zero
      have h2 : (U2 - 2 * 0) + 0 = U2 := by ring
      rw [h2] at h1
      exact h1.mul_const (heatBathDirichlet μ W u)
    have hlim_le : γ * U2 ^ 2 ≤ U2 * heatBathDirichlet μ W u :=
      le_of_tendsto_of_tendsto hLHS_lim hRHS_lim (Eventually.of_forall hseq_ineq)
    have hU2_nn : 0 ≤ U2 := gibbs_nonneg (μ := μ) hW (obs_sq hu) (fun _ ↦ sq_nonneg _)
    rcases eq_or_lt_of_le hU2_nn with hU2_0 | hU2_pos
    · rw [← hU2_0, mul_zero]; exact hDu_nn
    · have hrew : U2 * (γ * U2) ≤ U2 * heatBathDirichlet μ W u := by linarith
      exact le_of_mul_le_mul_left hrew hU2_pos

/-- **`BCKP2a`, part 2 (`variableOverlap_subspace_heatBath_poincare`).** Public subspace
    variable-overlap Knabe–Lemm operator theorem: if each coordinate belongs to `n` patches
    (`1 ≤ n`), each interacting pair (`¬ NonInteractingPair W s t`) belongs together to at least
    `N_lo` patches, each coordinate interacts with at most `D_int` others, and each patch `B i`
    satisfies the operator-square bound at `Γ` on a `unifHeatBathStep`-invariant subspace `P`, then
    `(Γ - ((n - N_lo : ℕ) : ℝ) * D_int / n) * gibbsVar μ W h ≤ heatBathDirichlet μ W h` for every
    `P h`. -/
theorem variableOverlap_subspace_heatBath_poincare
    {S ι : Type*} [Fintype S] [DecidableEq S] [Nonempty S] [Fintype ι]
    {G : Type*} [MeasurableSpace G] (μ : MeasureTheory.Measure G)
    [IsProbabilityMeasure μ] [Nonempty G]
    {W : (S → G) → ℝ} {m M : ℝ} (hW : Measure.Weight W m M)
    (P : ((S → G) → ℝ) → Prop)
    (hP_sub_const : ∀ {f : (S → G) → ℝ} (c : ℝ), P f → P (fun ω ↦ f ω - c))
    (hP_step : ∀ {f : (S → G) → ℝ}, P f → P (unifHeatBathStep μ W f))
    (hP_sum_smul : ∀ (k : ℕ) (c : ℝ) (fn : ℕ → (S → G) → ℝ),
      (∀ j, P (fn j)) → P (fun ω ↦ c * ∑ j ∈ Finset.range k, fn j ω))
    (B : ι → Finset S) (N_int : S → Finset S)
    {n N_lo D_int : ℕ} (hn_pos : 1 ≤ n)
    (hcov_one : ∀ s : S, (Finset.univ.filter fun i : ι ↦ s ∈ B i).card = n)
    (hcov_int_lo : ∀ s t : S, s ≠ t → ¬ NonInteractingPair W s t →
      N_lo ≤ (Finset.univ.filter fun i : ι ↦ s ∈ B i ∧ t ∈ B i).card)
    (hdeg_sub : ∀ s t : S, s ≠ t → ¬ NonInteractingPair W s t → t ∈ N_int s)
    (hdeg_card : ∀ s : S, (N_int s).card ≤ D_int)
    {Γ : ℝ}
    (hpatch_op : ∀ (i : ι) {g : (S → G) → ℝ} {Kg : ℝ}, Measure.Obs g Kg → P g →
      Γ * (∑ s ∈ B i, Measure.gibbs μ W (fun ω ↦ (gibbsFluctProj μ W s g ω) ^ 2)) ≤
        Measure.gibbs μ W (fun ω ↦ (∑ s ∈ B i, gibbsFluctProj μ W s g ω) ^ 2))
    (hγ_pos : 0 < Γ - ((n - N_lo : ℕ) : ℝ) * (D_int : ℝ) / (n : ℝ))
    {h : (S → G) → ℝ} {Kh : ℝ} (hh : Measure.Obs h Kh) (hPh : P h) :
    (Γ - ((n - N_lo : ℕ) : ℝ) * (D_int : ℝ) / (n : ℝ)) * gibbsVar μ W h ≤
      heatBathDirichlet μ W h := by
  classical
  refine bckp_heatBath_poincare_of_subspace_operatorSq μ hW P hP_sub_const hP_step hP_sum_smul
    hγ_pos (fun {g Kg} hg hPg ↦ ?_) hh hPh
  have hn_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hrew : (Γ - ((n - N_lo : ℕ) : ℝ) * (D_int : ℝ) / (n : ℝ)) *
      heatBathDirichlet μ W g =
      ((n : ℝ) * Γ - ((n - N_lo : ℕ) : ℝ) * (D_int : ℝ)) *
        heatBathDirichlet μ W g / (n : ℝ) := by
    field_simp [hn_r.ne']
  rw [hrew, div_le_iff₀ hn_r]
  let Ip : S → S → ℝ := fun s t ↦
    Measure.gibbs μ W (fun ω ↦ gibbsFluctProj μ W s g ω * gibbsFluctProj μ W t g ω)
  have hIp_cs : ∀ s t : S, -((Ip s s + Ip t t) / 2) ≤ Ip s t := by
    intro s t
    have hnn := gibbs_nonneg (μ := μ) hW
      (obs_sq (obs_add (bckp_obs_fluct μ hW s hg) (bckp_obs_fluct μ hW t hg)))
      (fun _ ↦ sq_nonneg _)
    have hexp : (fun ω ↦ (gibbsFluctProj μ W s g ω + gibbsFluctProj μ W t g ω) ^ 2) =
        fun ω ↦ ((gibbsFluctProj μ W s g ω * gibbsFluctProj μ W s g ω) +
          (gibbsFluctProj μ W t g ω * gibbsFluctProj μ W t g ω)) +
          2 * (gibbsFluctProj μ W s g ω * gibbsFluctProj μ W t g ω) := by
      funext ω; ring
    have hps := bckp_obs_fluct μ hW s hg
    have hpt := bckp_obs_fluct μ hW t hg
    rw [hexp, gibbs_add hW (obs_add (obs_mul hps hps) (obs_mul hpt hpt))
        (obs_smul 2 (obs_mul hps hpt)),
      gibbs_add hW (obs_mul hps hps) (obs_mul hpt hpt),
      gibbs_smul 2 W _] at hnn
    dsimp [Ip]
    linarith
  have hsq_exp : ∀ A : Finset S,
      Measure.gibbs μ W (fun ω ↦ (∑ s ∈ A, gibbsFluctProj μ W s g ω) ^ 2) =
        ∑ s ∈ A, ∑ t ∈ A, Ip s t := by
    intro A
    have hpt : (fun ω ↦ (∑ s ∈ A, gibbsFluctProj μ W s g ω) ^ 2) =
        fun ω ↦ ∑ s ∈ A, ∑ t ∈ A,
          gibbsFluctProj μ W s g ω * gibbsFluctProj μ W t g ω := by
      funext ω; rw [sq, Finset.sum_mul_sum]
    rw [hpt, gibbs_finset_sum A hW (fun s _ ↦ obs_finset_sum A fun t _ ↦
      obs_mul (bckp_obs_fluct μ hW s hg) (bckp_obs_fluct μ hW t hg))]
    exact Finset.sum_congr rfl fun s _ ↦ gibbs_finset_sum A hW fun t _ ↦
      obs_mul (bckp_obs_fluct μ hW s hg) (bckp_obs_fluct μ hW t hg)
  have hpatch_sum : (n : ℝ) * Γ * heatBathDirichlet μ W g ≤
      ∑ s : S, ∑ t : S,
        ((Finset.univ.filter fun i : ι ↦ s ∈ B i ∧ t ∈ B i).card : ℝ) * Ip s t := by
    have h1 : Γ * (∑ i : ι, ∑ s ∈ B i, Ip s s) ≤
        ∑ i : ι, ∑ s ∈ B i, ∑ t ∈ B i, Ip s t := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hop_i := hpatch_op i hg hPg
      rw [hsq_exp (B i)] at hop_i
      simpa [Ip, sq] using hop_i
    have hL_count : (∑ i : ι, ∑ s ∈ B i, Ip s s) = (n : ℝ) * heatBathDirichlet μ W g := by
      have hswap : (∑ i : ι, ∑ s ∈ B i, Ip s s) =
          ∑ s : S, ∑ i : ι, if s ∈ B i then Ip s s else 0 := by
        have hsum_i : (∑ i : ι, ∑ s ∈ B i, Ip s s) =
            ∑ i : ι, ∑ s : S, if s ∈ B i then Ip s s else 0 :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [← Finset.sum_filter, Finset.filter_univ_mem]
        rw [hsum_i, Finset.sum_comm]
      rw [hswap]
      have hinner : ∀ s : S, (∑ i : ι, if s ∈ B i then Ip s s else 0) = (n : ℝ) * Ip s s := by
        intro s
        rw [← Finset.sum_filter, Finset.sum_const, hcov_one s, nsmul_eq_mul]
      simp_rw [hinner, ← Finset.mul_sum]
      unfold heatBathDirichlet Ip
      dsimp only [gibbsFluctProj]
      simp_rw [sq]
    have hR_count : (∑ i : ι, ∑ s ∈ B i, ∑ t ∈ B i, Ip s t) =
        ∑ s : S, ∑ t : S,
          ((Finset.univ.filter fun i : ι ↦ s ∈ B i ∧ t ∈ B i).card : ℝ) * Ip s t := by
      have hpt : ∀ i : ι, (∑ s ∈ B i, ∑ t ∈ B i, Ip s t) =
          ∑ s : S, ∑ t : S, if s ∈ B i ∧ t ∈ B i then Ip s t else 0 := by
        intro i
        calc (∑ s ∈ B i, ∑ t ∈ B i, Ip s t)
            = ∑ s : S, if s ∈ B i then (∑ t ∈ B i, Ip s t) else 0 := by
                rw [← Finset.sum_filter, Finset.filter_univ_mem]
          _ = ∑ s : S, ∑ t : S, if s ∈ B i ∧ t ∈ B i then Ip s t else 0 := by
                refine Finset.sum_congr rfl fun s _ ↦ ?_
                by_cases hs : s ∈ B i
                · simp only [hs, true_and, ↓reduceIte]
                  rw [← Finset.sum_filter, Finset.filter_univ_mem]
                · simp [hs]
      simp_rw [hpt]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hL_count, hR_count] at h1
    linarith
  have hglobal_exp : Measure.gibbs μ W
      (fun ω ↦ (∑ s : S, gibbsFluctProj μ W s g ω) ^ 2) * (n : ℝ) =
      ∑ s : S, ∑ t : S, (n : ℝ) * Ip s t := by
    rw [hsq_exp Finset.univ, mul_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ ↦ Finset.mul_sum Finset.univ (Ip s) (n : ℝ)
  rw [hglobal_exp]
  set δn : ℝ := ((n - N_lo : ℕ) : ℝ)
  have hδn_nn : 0 ≤ δn := Nat.cast_nonneg _
  have hpair_diff : ∀ s t : S,
      ((Finset.univ.filter fun i : ι ↦ s ∈ B i ∧ t ∈ B i).card : ℝ) * Ip s t -
        (if s ≠ t ∧ ¬ NonInteractingPair W s t then δn * ((Ip s s + Ip t t) / 2) else 0) ≤
        (n : ℝ) * Ip s t := by
    intro s t
    have hc_le_n : ((Finset.univ.filter fun i : ι ↦ s ∈ B i ∧ t ∈ B i).card : ℝ) ≤ (n : ℝ) := by
      have hsub : (Finset.univ.filter fun i : ι ↦ s ∈ B i ∧ t ∈ B i) ⊆
          Finset.univ.filter fun i : ι ↦ s ∈ B i :=
        fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2.1⟩
      exact_mod_cast (Finset.card_le_card hsub).trans_eq (hcov_one s)
    by_cases hst : s = t
    · subst hst; simp [hcov_one s]
    · by_cases hni : NonInteractingPair W s t
      · simp only [hni, not_true_eq_false, and_false, ↓reduceIte, sub_zero]
        have hip_nn : 0 ≤ Ip s t := by
          dsimp [Ip]
          rw [(gibbsFluctProj_comm_and_inner_nonneg μ hW hni hg).2.2]
          exact gibbs_nonneg hW
            (obs_sq (bckp_obs_fluct μ hW s (bckp_obs_fluct μ hW t hg)))
            (fun _ ↦ sq_nonneg _)
        exact mul_le_mul_of_nonneg_right hc_le_n hip_nn
      · simp only [hst, ne_eq, not_false_eq_true, hni, not_false_eq_true, and_self, ↓reduceIte]
        have hc_lo : (N_lo : ℝ) ≤
            ((Finset.univ.filter fun i : ι ↦ s ∈ B i ∧ t ∈ B i).card : ℝ) := by
          exact_mod_cast hcov_int_lo s t hst hni
        have hδ_ge : (n : ℝ) - ((Finset.univ.filter fun i : ι ↦ s ∈ B i ∧ t ∈ B i).card : ℝ) ≤
            δn := by
          have hle : N_lo ≤ n := by exact_mod_cast hc_lo.trans hc_le_n
          dsimp [δn]
          rw [Nat.cast_sub hle]
          linarith
        by_cases hip : 0 ≤ Ip s t
        · have hdiag_nn : 0 ≤ (Ip s s + Ip t t) / 2 := by
            have hs_nn : 0 ≤ Ip s s :=
              gibbs_nonneg hW (obs_mul (bckp_obs_fluct μ hW s hg) (bckp_obs_fluct μ hW s hg))
                (fun _ ↦ mul_self_nonneg _)
            have ht_nn : 0 ≤ Ip t t :=
              gibbs_nonneg hW (obs_mul (bckp_obs_fluct μ hW t hg) (bckp_obs_fluct μ hW t hg))
                (fun _ ↦ mul_self_nonneg _)
            linarith
          have h1 : ((Finset.univ.filter fun i : ι ↦ s ∈ B i ∧ t ∈ B i).card : ℝ) * Ip s t ≤
              (n : ℝ) * Ip s t := mul_le_mul_of_nonneg_right hc_le_n hip
          linarith [mul_nonneg hδn_nn hdiag_nn]
        · have hip_lt : Ip s t < 0 := not_le.mp hip
          have h1 : ((Finset.univ.filter fun i : ι ↦ s ∈ B i ∧ t ∈ B i).card : ℝ) * Ip s t -
              (n : ℝ) * Ip s t =
              ((n : ℝ) - ((Finset.univ.filter fun i : ι ↦ s ∈ B i ∧ t ∈ B i).card : ℝ)) *
                (-Ip s t) := by ring
          have hneg_pos : 0 ≤ -Ip s t := by linarith
          have hneg_le : -Ip s t ≤ (Ip s s + Ip t t) / 2 := by linarith [hIp_cs s t]
          have hm : ((n : ℝ) - ((Finset.univ.filter fun i : ι ↦ s ∈ B i ∧ t ∈ B i).card : ℝ)) *
              (-Ip s t) ≤ δn * ((Ip s s + Ip t t) / 2) :=
            mul_le_mul hδ_ge hneg_le hneg_pos hδn_nn
          linarith
  have hsum_cmp : (∑ s : S, ∑ t : S,
      (((Finset.univ.filter fun i : ι ↦ s ∈ B i ∧ t ∈ B i).card : ℝ) * Ip s t -
        (if s ≠ t ∧ ¬ NonInteractingPair W s t then δn * ((Ip s s + Ip t t) / 2) else 0))) ≤
      ∑ s : S, ∑ t : S, (n : ℝ) * Ip s t :=
    Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun t _ ↦ hpair_diff s t
  simp_rw [Finset.sum_sub_distrib] at hsum_cmp
  have hpen_le : (∑ s : S, ∑ t : S,
      if s ≠ t ∧ ¬ NonInteractingPair W s t then δn * ((Ip s s + Ip t t) / 2) else 0) ≤
      δn * (D_int : ℝ) * heatBathDirichlet μ W g := by
    have hsym_ni : ∀ s t : S, (t ≠ s ∧ ¬ NonInteractingPair W t s) ↔
        (s ≠ t ∧ ¬ NonInteractingPair W s t) := by
      intro s t
      constructor <;> rintro ⟨hne, hni⟩ <;>
        refine ⟨hne.symm, fun h ↦ hni ⟨h.1.symm, fun ω y x ↦ ?_⟩⟩
      · rw [Function.update_comm h.1.symm y x ω, h.2 ω x y, mul_comm _ _]
      · rw [Function.update_comm h.1.symm y x ω, h.2 ω x y, mul_comm _ _]
    have hsplit_half : (∑ s : S, ∑ t : S,
        if s ≠ t ∧ ¬ NonInteractingPair W s t then δn * ((Ip s s + Ip t t) / 2) else 0) =
        ∑ s : S, ∑ t : S,
          if s ≠ t ∧ ¬ NonInteractingPair W s t then δn * Ip s s else 0 := by
      have hL : (∑ s : S, ∑ t : S,
          if s ≠ t ∧ ¬ NonInteractingPair W s t then δn * ((Ip s s + Ip t t) / 2) else 0) =
          (1 / 2 : ℝ) * (∑ s : S, ∑ t : S,
            if s ≠ t ∧ ¬ NonInteractingPair W s t then δn * Ip s s else 0) +
          (1 / 2 : ℝ) * (∑ s : S, ∑ t : S,
            if s ≠ t ∧ ¬ NonInteractingPair W s t then δn * Ip t t else 0) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        split_ifs <;> ring
      have hswap_t : (∑ s : S, ∑ t : S,
          if s ≠ t ∧ ¬ NonInteractingPair W s t then δn * Ip t t else 0) =
          ∑ s : S, ∑ t : S,
            if s ≠ t ∧ ¬ NonInteractingPair W s t then δn * Ip s s else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
        simp only [hsym_ni t s]
      rw [hL, hswap_t]
      ring
    rw [hsplit_half]
    have hrow : ∀ s : S,
        (∑ t : S, if s ≠ t ∧ ¬ NonInteractingPair W s t then δn * Ip s s else 0) ≤
          δn * (D_int : ℝ) * Ip s s := by
      intro s
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hsub_N : (Finset.univ.filter fun t : S ↦ s ≠ t ∧ ¬ NonInteractingPair W s t) ⊆
          N_int s := fun t ht ↦
        hdeg_sub s t (Finset.mem_filter.mp ht).2.1 (Finset.mem_filter.mp ht).2.2
      have hc_le : ((Finset.univ.filter fun t : S ↦ s ≠ t ∧ ¬ NonInteractingPair W s t).card : ℝ) ≤
          (D_int : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub_N).trans (hdeg_card s)
      have hip_nn : 0 ≤ Ip s s :=
        gibbs_nonneg hW (obs_mul (bckp_obs_fluct μ hW s hg) (bckp_obs_fluct μ hW s hg))
          (fun _ ↦ mul_self_nonneg _)
      have hm := mul_le_mul_of_nonneg_right hc_le (mul_nonneg hδn_nn hip_nn)
      have heq : (D_int : ℝ) * (δn * Ip s s) = δn * (D_int : ℝ) * Ip s s := by ring
      linarith [hm, heq]
    calc (∑ s : S, ∑ t : S,
          if s ≠ t ∧ ¬ NonInteractingPair W s t then δn * Ip s s else 0)
        ≤ ∑ s : S, δn * (D_int : ℝ) * Ip s s := Finset.sum_le_sum fun s _ ↦ hrow s
      _ = δn * (D_int : ℝ) * ∑ s : S, Ip s s := (Finset.mul_sum _ _ _).symm
      _ = δn * (D_int : ℝ) * heatBathDirichlet μ W g := by
          congr 1; unfold heatBathDirichlet Ip; dsimp only [gibbsFluctProj]; simp_rw [sq]
  linarith

/-- Coordinate offsets of any link `e ∈ plaqBoundary p` relative to `p.1`: width `≤ 1` along the
    two plaquette axes `p.2.1.1, p.2.1.2` and `0` along the two orthogonal axes of `Fin 4`. -/
private lemma plaqBoundary_coord_offset {N : Fin 4 → ℕ}
    {p : Plaquette4D N} {e : Link4D N} (he : e ∈ plaqBoundary p) :
    ∃ δ : Fin 4 → ℕ,
      (∀ ρ : Fin 4, δ ρ ≤ (if ρ = p.2.1.1 ∨ ρ = p.2.1.2 then 1 else 0)) ∧
      (∀ ρ : Fin 4, e.1 ρ = p.1 ρ + (δ ρ : ZMod (N ρ))) := by
  unfold plaqBoundary at he
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl
  · refine ⟨fun _ ↦ 0, fun _ ↦ Nat.zero_le _, fun ρ ↦ ?_⟩
    simp
  · refine ⟨fun ρ ↦ if ρ = p.2.1.1 then 1 else 0, fun ρ ↦ ?_, fun ρ ↦ ?_⟩
    · by_cases h1 : ρ = p.2.1.1
      · simp [h1]
      · simp [h1]
    · by_cases h1 : ρ = p.2.1.1
      · subst h1; simp [shiftSite4D]
      · simp [shiftSite4D, h1]
  · refine ⟨fun ρ ↦ if ρ = p.2.1.2 then 1 else 0, fun ρ ↦ ?_, fun ρ ↦ ?_⟩
    · by_cases h2 : ρ = p.2.1.2
      · simp [h2]
      · simp [h2]
    · by_cases h2 : ρ = p.2.1.2
      · subst h2; simp [shiftSite4D]
      · simp [shiftSite4D, h2]
  · refine ⟨fun _ ↦ 0, fun _ ↦ Nat.zero_le _, fun ρ ↦ ?_⟩
    simp

/-- **`BCKP2b`, part 1 (`barePlaq_patch_overlap_card_ge`).** Exact `r₀ = 1` 2D-plaquette patch
    overlap bound: if `2 ≤ m`, `∀ ρ, m ≤ N ρ`, and `0 < commonPlaq e₁ e₂`, then `e₁` and `e₂` lie
    together in at least `(m - 1) ^ 2 * m ^ 2` patches `dressedCubePatch4D m x₀`, so the Knabe
    overlap loss with `n = m ^ 4` and `D_int = 18` satisfies
    `((m ^ 4 - (m - 1) ^ 2 * m ^ 2 : ℕ) : ℝ) * 18 / (m : ℝ) ^ 4 < 36 / (m : ℝ)`. -/
theorem barePlaq_patch_overlap_card_ge
    {N : Fin 4 → ℕ} [∀ ρ, NeZero (N ρ)]
    {m : ℕ} (hm : 2 ≤ m) (hmN : ∀ ρ : Fin 4, m ≤ N ρ)
    {e₁ e₂ : Link4D N} (hcp : 0 < commonPlaq e₁ e₂) :
    (m - 1) ^ 2 * m ^ 2 ≤
      (Finset.univ.filter fun x₀ : Site4D N ↦
        e₁ ∈ dressedCubePatch4D m x₀ ∧ e₂ ∈ dressedCubePatch4D m x₀).card ∧
    (((m ^ 4 - (m - 1) ^ 2 * m ^ 2 : ℕ) : ℝ) * 18 / ((m ^ 4 : ℕ) : ℝ) =
      18 * (2 * (m : ℝ) - 1) / (m : ℝ) ^ 2) ∧
    (((m ^ 4 - (m - 1) ^ 2 * m ^ 2 : ℕ) : ℝ) * 18 / ((m ^ 4 : ℕ) : ℝ) <
      36 / (m : ℝ)) := by
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hcp
  obtain ⟨hp1, hp2⟩ := (Finset.mem_filter.mp hp).2
  obtain ⟨δ₁, hδ₁_bd, hδ₁_eq⟩ := plaqBoundary_coord_offset hp1
  obtain ⟨δ₂, hδ₂_bd, hδ₂_eq⟩ := plaqBoundary_coord_offset hp2
  rcases p with ⟨z, ⟨⟨a, b⟩, hab⟩⟩
  have hab_ne : a ≠ b := ne_of_lt hab
  let Orth : Type := { ρ : Fin 4 // ρ ≠ a ∧ ρ ≠ b }
  have horth_card : Fintype.card Orth = 2 := by
    dsimp only [Orth]
    fin_cases a <;> fin_cases b <;>
      first
      | exact absurd hab (by decide)
      | decide
  let Idx : Type := (Fin (m - 1) × Fin (m - 1)) × (Orth → Fin m)
  let shiftBack : Idx → Site4D N := fun q ρ ↦
    if h1 : ρ = a then z ρ - ((q.1.1.val : ℕ) : ZMod (N ρ))
    else if h2 : ρ = b then z ρ - ((q.1.2.val : ℕ) : ZMod (N ρ))
    else z ρ - (((q.2 ⟨ρ, h1, h2⟩).val : ℕ) : ZMod (N ρ))
  have hsb_inj : Function.Injective shiftBack := by
    rintro ⟨⟨wa₁, wb₁⟩, wo₁⟩ ⟨⟨wa₂, wb₂⟩, wo₂⟩ heq
    have ha_eq : wa₁ = wa₂ := by
      have hρ := congrFun heq a
      simp only [shiftBack, ↓reduceDIte] at hρ
      have hcast := sub_right_injective hρ
      have hv := congrArg ZMod.val hcast
      have hlt1 : wa₁.val < N a := lt_of_lt_of_le wa₁.isLt ((Nat.sub_le m 1).trans (hmN a))
      have hlt2 : wa₂.val < N a := lt_of_lt_of_le wa₂.isLt ((Nat.sub_le m 1).trans (hmN a))
      rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv
      exact Fin.ext hv
    have hb_eq : wb₁ = wb₂ := by
      have hρ := congrFun heq b
      simp only [shiftBack, hab_ne.symm, ↓reduceDIte] at hρ
      have hcast := sub_right_injective hρ
      have hv := congrArg ZMod.val hcast
      have hlt1 : wb₁.val < N b := lt_of_lt_of_le wb₁.isLt ((Nat.sub_le m 1).trans (hmN b))
      have hlt2 : wb₂.val < N b := lt_of_lt_of_le wb₂.isLt ((Nat.sub_le m 1).trans (hmN b))
      rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv
      exact Fin.ext hv
    have ho_eq : wo₁ = wo₂ := by
      funext r
      have hρ := congrFun heq r.1
      simp only [shiftBack, r.2.1, r.2.2, ↓reduceDIte] at hρ
      have hcast := sub_right_injective hρ
      have hv := congrArg ZMod.val hcast
      have hlt1 : (wo₁ r).val < N r.1 := lt_of_lt_of_le (wo₁ r).isLt (hmN r.1)
      have hlt2 : (wo₂ r).val < N r.1 := lt_of_lt_of_le (wo₂ r).isLt (hmN r.1)
      rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv
      exact Fin.ext hv
    subst ha_eq; subst hb_eq; subst ho_eq; rfl
  have himg_sub : Finset.univ.image shiftBack ⊆
      Finset.univ.filter fun x₀ : Site4D N ↦
        e₁ ∈ dressedCubePatch4D m x₀ ∧ e₂ ∈ dressedCubePatch4D m x₀ := by
    intro x₀ hx₀
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hx₀
    have hmem_link : ∀ (e : Link4D N) (δ : Fin 4 → ℕ),
        (∀ ρ : Fin 4, δ ρ ≤ (if ρ = a ∨ ρ = b then 1 else 0)) →
        (∀ ρ : Fin 4, e.1 ρ = z ρ + (δ ρ : ZMod (N ρ))) →
        e ∈ dressedCubePatch4D m (shiftBack q) := by
      intro e δ hbd he_eq
      let u : Fin 4 → Fin m := fun ρ ↦
        if h1 : ρ = a then ⟨q.1.1.val + δ a, by
          have hw := q.1.1.isLt
          have hd : δ a ≤ 1 := by simpa using hbd a
          omega⟩
        else if h2 : ρ = b then ⟨q.1.2.val + δ b, by
          have hw := q.1.2.isLt
          have hd : δ b ≤ 1 := by simpa using hbd b
          omega⟩
        else ⟨(q.2 ⟨ρ, h1, h2⟩).val + δ ρ, by
          have hw := (q.2 ⟨ρ, h1, h2⟩).isLt
          have hd : δ ρ ≤ 0 := by simpa [h1, h2] using hbd ρ
          omega⟩
      refine Finset.mem_image.mpr
        ⟨(u, e.2), Finset.mem_univ _, Prod.ext (funext fun ρ ↦ ?_) rfl⟩
      by_cases h1 : ρ = a
      · rw [h1]
        simp only [shiftBack, u, ↓reduceDIte]
        rw [he_eq a, Nat.cast_add]; ring
      · by_cases h2 : ρ = b
        · rw [h2]
          simp only [shiftBack, u, hab_ne.symm, ↓reduceDIte]
          rw [he_eq b, Nat.cast_add]; ring
        · simp only [shiftBack, u, h1, h2, ↓reduceDIte]
          rw [he_eq ρ, Nat.cast_add]; ring
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hmem_link e₁ δ₁ hδ₁_bd hδ₁_eq, hmem_link e₂ δ₂ hδ₂_bd hδ₂_eq⟩
  have hcard_idx : (Finset.univ : Finset Idx).card = (m - 1) ^ 2 * m ^ 2 := by
    dsimp only [Idx]
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_pi,
      Finset.prod_const, Finset.card_univ, horth_card, Fintype.card_fin, Fintype.card_fin]
    ring
  have hlo : (m - 1) ^ 2 * m ^ 2 ≤
      (Finset.univ.filter fun x₀ : Site4D N ↦
        e₁ ∈ dressedCubePatch4D m x₀ ∧ e₂ ∈ dressedCubePatch4D m x₀).card := by
    calc (m - 1) ^ 2 * m ^ 2
        = (Finset.univ.image shiftBack).card := by
            rw [Finset.card_image_of_injective _ hsb_inj, hcard_idx]
      _ ≤ (Finset.univ.filter fun x₀ : Site4D N ↦
            e₁ ∈ dressedCubePatch4D m x₀ ∧ e₂ ∈ dressedCubePatch4D m x₀).card :=
          Finset.card_le_card himg_sub
  have hm_le : (m - 1) ^ 2 * m ^ 2 ≤ m ^ 4 := by
    have h1 : m - 1 ≤ m := Nat.sub_le m 1
    calc (m - 1) ^ 2 * m ^ 2 ≤ m ^ 2 * m ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h1 2)
      _ = m ^ 4 := by ring
  have hm1_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ m)
  have hm_pos_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hexact : ((m ^ 4 - (m - 1) ^ 2 * m ^ 2 : ℕ) : ℝ) * 18 / ((m ^ 4 : ℕ) : ℝ) =
      18 * (2 * (m : ℝ) - 1) / (m : ℝ) ^ 2 := by
    rw [Nat.cast_sub hm_le]
    push_cast
    rw [hm1_cast]
    field_simp [hm_pos_r.ne']
    ring
  have hstrict : 18 * (2 * (m : ℝ) - 1) / (m : ℝ) ^ 2 < 36 / (m : ℝ) := by
    have hdiff : 36 / (m : ℝ) - 18 * (2 * (m : ℝ) - 1) / (m : ℝ) ^ 2 =
        18 / (m : ℝ) ^ 2 := by
      field_simp [hm_pos_r.ne']
      ring
    have hpos18 : 0 < 18 / (m : ℝ) ^ 2 := div_pos (by norm_num) (sq_pos_of_pos hm_pos_r)
    linarith
  exact ⟨hlo, hexact, hexact.trans_lt hstrict⟩

/-- Continuous bounded weight certificate for `cutMidSlabBoltzmann4D`. -/
private lemma bckp_cutMidSlab_weight {N : Fin 4 → ℕ} [∀ ρ, NeZero (N ρ)]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : ℕ) {s : G → ℝ} (hs : Continuous s) {b : ℝ} (hb : ∀ g, |s g| ≤ b)
    (β τ u : ℝ) :
    ∃ mW MW : ℝ, Measure.Weight (cutMidSlabBoltzmann4D (N := N) L s β τ u) mW MW := by
  have hb0 : 0 ≤ b := (abs_nonneg _).trans (hb 1)
  set C_max : ℝ := (|τ * β| + |u * β| + |β|) * b * (Fintype.card (Plaquette4D N) : ℝ)
  have hcont : Continuous (cutMidSlabBoltzmann4D (N := N) L s β τ u) := by
    unfold cutMidSlabBoltzmann4D
    refine Real.continuous_exp.comp (continuous_finsetSum _ fun p _ ↦ ?_)
    exact continuous_const.mul (hs.comp (continuous_plaquetteHolonomy4D G p))
  have hbd : ∀ U : Link4D N → G,
      |∑ p : Plaquette4D N, cutMidPlaqCoupling L β τ u p * s (plaquetteHolonomy4D U p)| ≤
        C_max := by
    intro U
    have hterm : ∀ p : Plaquette4D N,
        |cutMidPlaqCoupling L β τ u p * s (plaquetteHolonomy4D U p)| ≤
          (|τ * β| + |u * β| + |β|) * b := by
      intro p
      rw [abs_mul]
      have hc : |cutMidPlaqCoupling L β τ u p| ≤ |τ * β| + |u * β| + |β| := by
        unfold cutMidPlaqCoupling
        split_ifs
        · linarith [abs_nonneg (u * β), abs_nonneg β]
        · linarith [abs_nonneg (τ * β), abs_nonneg β]
        · linarith [abs_nonneg (τ * β), abs_nonneg (u * β)]
      exact mul_le_mul hc (hb _) (abs_nonneg _) (by positivity)
    calc |∑ p : Plaquette4D N, cutMidPlaqCoupling L β τ u p * s (plaquetteHolonomy4D U p)|
        ≤ ∑ p : Plaquette4D N,
            |cutMidPlaqCoupling L β τ u p * s (plaquetteHolonomy4D U p)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p : Plaquette4D N, ((|τ * β| + |u * β| + |β|) * b) :=
          Finset.sum_le_sum fun p _ ↦ hterm p
      _ = C_max := by
          dsimp only [C_max]
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
  exact ⟨Real.exp (-C_max), Real.exp C_max, hcont.measurable, Real.exp_pos _,
    fun U ↦ Real.exp_le_exp.mpr (abs_le.mp (hbd U)).1,
    fun U ↦ Real.exp_le_exp.mpr (abs_le.mp (hbd U)).2⟩

/-- **`BCKP2b`, part 2 (`knabe_gaugeInv_bareCutMidSlab_poincare_thirtySix_div_m`).** Sharp
    `r₀ = 1` `36 / m` subspace Knabe–Lemm bridge on bare `cutMidSlabBoltzmann4D`: if `2 ≤ m`,
    `∀ ρ, m ≤ N ρ`, and every `m ^ 4`-patch `dressedCubePatch4D m x₀` satisfies `Γ_m * gibbsVar ≤
    heatBathDirichlet` **solely on `IsInteriorPatchGaugeInvariant m x₀`** with `36 / (m : ℝ) ≤ Γ_m`,
    then every globally gauge-invariant observable `f` (`IsGaugeInvariantObs f`) obeys both the
    exact `(Γ_m - 18 * (2 * m - 1) / m ^ 2)` bound and the clean `(Γ_m - 36 / m)` bound. -/
theorem knabe_gaugeInv_bareCutMidSlab_poincare_thirtySix_div_m
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ ρ, NeZero (N ρ)]
    {L m : ℕ} (hm : 2 ≤ m) (hmN : ∀ ρ : Fin 4, m ≤ N ρ)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h x : G, s (h * x * h⁻¹) = s x)
    {b : ℝ} (hb : ∀ g, |s g| ≤ b)
    (β τ u : ℝ) {Γ_m : ℝ}
    (hpatch_gi : ∀ (x₀ : Site4D N) (ω : Link4D N → G)
      {g : (dressedCubePatch4D m x₀ → G) → ℝ} {Kg : ℝ},
      Measure.Obs g Kg → IsInteriorPatchGaugeInvariant m x₀ g →
      Γ_m * gibbsVar (probHaar G)
          (fun σ : dressedCubePatch4D m x₀ → G ↦
            cutMidSlabBoltzmann4D (N := N) L s β τ u (patchUpdate ω σ)) g ≤
        heatBathDirichlet (probHaar G)
          (fun σ : dressedCubePatch4D m x₀ → G ↦
            cutMidSlabBoltzmann4D (N := N) L s β τ u (patchUpdate ω σ)) g)
    (hΓ_ge : 36 / (m : ℝ) ≤ Γ_m)
    {f : (Link4D N → G) → ℝ} {Kf : ℝ} (hf : Measure.Obs f Kf) (hf_gi : IsGaugeInvariantObs f) :
    (Γ_m - 18 * (2 * (m : ℝ) - 1) / (m : ℝ) ^ 2) *
      gibbsVar (probHaar G) (cutMidSlabBoltzmann4D (N := N) L s β τ u) f ≤
      heatBathDirichlet (probHaar G) (cutMidSlabBoltzmann4D (N := N) L s β τ u) f ∧
    (Γ_m - 36 / (m : ℝ)) *
      gibbsVar (probHaar G) (cutMidSlabBoltzmann4D (N := N) L s β τ u) f ≤
      heatBathDirichlet (probHaar G) (cutMidSlabBoltzmann4D (N := N) L s β τ u) f := by
  classical
  let _ : Nonempty (Link4D N) := ⟨(fun _ ↦ 0, 0)⟩
  set W := cutMidSlabBoltzmann4D (N := N) L s β τ u
  have hW_gi : IsGaugeInvariantObs W := by
    intro γ U
    unfold W cutMidSlabBoltzmann4D
    congr 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [plaquetteHolonomy4D_gaugeTransform, hs_conj]
  obtain ⟨mW, MW, hW⟩ := bckp_cutMidSlab_weight (N := N) L hs hb β τ u
  have hm_pos : 0 < m := by omega
  have hm_pos_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hΓ_nn : 0 ≤ Γ_m := (by positivity : (0 : ℝ) ≤ 36 / (m : ℝ)).trans hΓ_ge
  have hcov_one : ∀ e : Link4D N,
      (Finset.univ.filter fun x₀ : Site4D N ↦ e ∈ dressedCubePatch4D m x₀).card = m ^ 4 := by
    intro e
    let back : (Fin 4 → Fin m) → Site4D N := fun v ρ ↦ e.1 ρ - ((v ρ).val : ZMod (N ρ))
    have hback_inj : Function.Injective back := by
      intro v₁ v₂ heq
      funext ρ
      have hρ := congrFun heq ρ
      dsimp [back] at hρ
      have hcast := sub_right_injective hρ
      have hv := congrArg ZMod.val hcast
      rw [ZMod.val_natCast_of_lt ((v₁ ρ).isLt.trans_le (hmN ρ)),
        ZMod.val_natCast_of_lt ((v₂ ρ).isLt.trans_le (hmN ρ))] at hv
      exact Fin.ext hv
    have hset_eq : (Finset.univ.filter fun x₀ : Site4D N ↦ e ∈ dressedCubePatch4D m x₀) =
        Finset.univ.image back := by
      ext x₀
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, dressedCubePatch4D,
        Finset.mem_image]
      constructor
      · rintro ⟨⟨v, μ⟩, hp⟩
        have hsite := (Prod.ext_iff.mp hp).1
        refine ⟨v, funext fun ρ ↦ ?_⟩
        have hρ := congrFun hsite ρ
        dsimp [back] at hρ ⊢
        rw [← hρ, add_sub_cancel_right]
      · rintro ⟨v, rfl⟩
        refine ⟨(v, e.2), Prod.ext (funext fun ρ ↦ ?_) rfl⟩
        dsimp [back]; exact sub_add_cancel _ _
    rw [hset_eq, Finset.card_image_of_injective _ hback_inj, Finset.card_univ, Fintype.card_pi,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
  let N_int : Link4D N → Finset (Link4D N) :=
    fun e ↦ Finset.univ.filter fun e' : Link4D N ↦ e ≠ e' ∧ 0 < commonPlaq e e'
  have hnonint_of_zero_cp : ∀ e₁ e₂ : Link4D N, e₁ ≠ e₂ → commonPlaq e₁ e₂ = 0 →
      NonInteractingPair W e₁ e₂ := by
    intro e₁ e₂ hne hcp0
    refine ⟨hne, fun ω x y ↦ ?_⟩
    let term : Plaquette4D N → (Link4D N → G) → ℝ :=
      fun p U ↦ cutMidPlaqCoupling L β τ u p * s (plaquetteHolonomy4D U p)
    let P₁ : Finset (Plaquette4D N) := Finset.univ.filter fun p ↦ e₁ ∈ plaqBoundary p
    let P₂ : Finset (Plaquette4D N) := Finset.univ.filter fun p ↦ e₁ ∉ plaqBoundary p
    have hsplit : ∀ U : Link4D N → G,
        W U = Real.exp (∑ p ∈ P₁, term p U) * Real.exp (∑ p ∈ P₂, term p U) := by
      intro U
      dsimp only [W]
      unfold cutMidSlabBoltzmann4D
      rw [← Real.exp_add]
      congr 1
      have hp := (Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
        (p := fun p : Plaquette4D N ↦ e₁ ∈ plaqBoundary p) (f := fun p ↦ term p U)).symm
      dsimp only [P₁, P₂, term] at hp ⊢
      linarith only [hp]
    have hP₂_inv : ∀ (U₀ : Link4D N → G) (g : G),
        Real.exp (∑ p ∈ P₂, term p (Function.update U₀ e₁ g)) =
          Real.exp (∑ p ∈ P₂, term p U₀) := by
      intro U₀ g
      congr 1
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      dsimp only [term]
      rw [plaquetteHolonomy4D_update_of_not_mem U₀ (Finset.mem_filter.mp hp).2 g]
    have hP₁_inv : ∀ (U₀ : Link4D N → G) (g : G),
        Real.exp (∑ p ∈ P₁, term p (Function.update U₀ e₂ g)) =
          Real.exp (∑ p ∈ P₁, term p U₀) := by
      intro U₀ g
      congr 1
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have he₂_not : e₂ ∉ plaqBoundary p := by
        intro he₂_mem
        have hpos : 0 < commonPlaq e₁ e₂ := Finset.card_pos.mpr
          ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, (Finset.mem_filter.mp hp).2, he₂_mem⟩⟩
        omega
      dsimp only [term]
      rw [plaquetteHolonomy4D_update_of_not_mem U₀ he₂_not g]
    have hcomm_upd : Function.update (Function.update ω e₁ x) e₂ y =
        Function.update (Function.update ω e₂ y) e₁ x :=
      Function.update_comm hne x y ω
    rw [hsplit (Function.update (Function.update ω e₁ x) e₂ y), hsplit ω,
      hsplit (Function.update ω e₁ x), hsplit (Function.update ω e₂ y),
      hP₁_inv (Function.update ω e₁ x) y, hP₁_inv ω y,
      hcomm_upd, hP₂_inv (Function.update ω e₂ y) x, hP₂_inv ω x]
    ring
  have hdeg_sub : ∀ e₁ e₂ : Link4D N, e₁ ≠ e₂ → ¬ NonInteractingPair W e₁ e₂ →
      e₂ ∈ N_int e₁ := by
    intro e₁ e₂ hne hni
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, ?_⟩
    by_contra hle0
    have hcp0 : commonPlaq e₁ e₂ = 0 := by omega
    exact hni (hnonint_of_zero_cp e₁ e₂ hne hcp0)
  have hN2 : ∀ ρ : Fin 4, 2 ≤ N ρ := fun ρ ↦ hm.trans (hmN ρ)
  have hdeg_card : ∀ e : Link4D N, (N_int e).card ≤ 18 := by
    intro e
    have hterm : ∀ e' : Link4D N,
        (if e ≠ e' ∧ 0 < commonPlaq e e' then 1 else 0) ≤
          (if e = e' then 0 else commonPlaq e e') := by
      intro e'
      by_cases heq : e = e'
      · simp [heq]
      · simp only [heq, ne_eq, not_false_eq_true, true_and, ↓reduceIte]
        split_ifs with hpos
        · exact hpos
        · exact Nat.zero_le _
    have hcard_eq : (N_int e).card =
        ∑ e' : Link4D N, if e ≠ e' ∧ 0 < commonPlaq e e' then 1 else 0 := by
      dsimp only [N_int]
      rw [Finset.card_filter]
    rw [hcard_eq]
    exact (Finset.sum_le_sum fun e' _ ↦ hterm e').trans (sum_commonPlaq_le hN2 e)
  have hcov_int_lo : ∀ e₁ e₂ : Link4D N, e₁ ≠ e₂ → ¬ NonInteractingPair W e₁ e₂ →
      (m - 1) ^ 2 * m ^ 2 ≤
        (Finset.univ.filter fun x₀ : Site4D N ↦
          e₁ ∈ dressedCubePatch4D m x₀ ∧ e₂ ∈ dressedCubePatch4D m x₀).card := by
    intro e₁ e₂ hne hni
    have hmem := hdeg_sub e₁ e₂ hne hni
    exact (barePlaq_patch_overlap_card_ge hm hmN (Finset.mem_filter.mp hmem).2.2).1
  have hP_sub : ∀ {g : (Link4D N → G) → ℝ} (c : ℝ),
      IsGaugeInvariantObs g → IsGaugeInvariantObs (fun ω ↦ g ω - c) :=
    fun c hg γ U ↦ by dsimp only; rw [hg γ U]
  have hP_step : ∀ {g : (Link4D N → G) → ℝ},
      IsGaugeInvariantObs g → IsGaugeInvariantObs (unifHeatBathStep (probHaar G) W g) :=
    fun hg ↦ (isGaugeInvariantObs_heatBathStep_iter hW_gi hg).2.2.1 hg
  have hP_sum : ∀ (k : ℕ) (c : ℝ) (fn : ℕ → (Link4D N → G) → ℝ),
      (∀ j, IsGaugeInvariantObs (fn j)) →
      IsGaugeInvariantObs (fun ω ↦ c * ∑ j ∈ Finset.range k, fn j ω) :=
    fun k c fn hfn γ U ↦ congrArg (c * ·) (Finset.sum_congr rfl fun j _ ↦ hfn j γ U)
  have hpatch_op : ∀ (x₀ : Site4D N) {g : (Link4D N → G) → ℝ} {Kg : ℝ},
      Measure.Obs g Kg → IsGaugeInvariantObs g →
      Γ_m * (∑ e ∈ dressedCubePatch4D m x₀,
          Measure.gibbs (probHaar G) W (fun ω ↦ (gibbsFluctProj (probHaar G) W e g ω) ^ 2)) ≤
        Measure.gibbs (probHaar G) W
          (fun ω ↦ (∑ e ∈ dressedCubePatch4D m x₀, gibbsFluctProj (probHaar G) W e g ω) ^ 2) :=
    fun x₀ {_ _} hg hg_gi ↦ patch_operatorSq_of_pointwise_poincare (probHaar G) hW
      (dressedCubePatch4D m x₀) hΓ_nn hg (fun ω ↦ hpatch_gi x₀ ω
        (bckp_obs_patchUpdate hg (dressedCubePatch4D m x₀) ω)
        (isInteriorPatchGaugeInvariant_patchUpdate_of_global m x₀ hg_gi ω))
  have hm_le : (m - 1) ^ 2 * m ^ 2 ≤ m ^ 4 := by
    have h1 : m - 1 ≤ m := Nat.sub_le m 1
    calc (m - 1) ^ 2 * m ^ 2 ≤ m ^ 2 * m ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h1 2)
      _ = m ^ 4 := by ring
  have hm1_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ m)
  have hexact : ((m ^ 4 - (m - 1) ^ 2 * m ^ 2 : ℕ) : ℝ) * ((18 : ℕ) : ℝ) / ((m ^ 4 : ℕ) : ℝ) =
      18 * (2 * (m : ℝ) - 1) / (m : ℝ) ^ 2 := by
    rw [Nat.cast_sub hm_le]
    push_cast
    rw [hm1_cast]
    field_simp [hm_pos_r.ne']
    ring
  have hstrict36 : 18 * (2 * (m : ℝ) - 1) / (m : ℝ) ^ 2 < 36 / (m : ℝ) := by
    have hdiff : 36 / (m : ℝ) - 18 * (2 * (m : ℝ) - 1) / (m : ℝ) ^ 2 =
        18 / (m : ℝ) ^ 2 := by
      field_simp [hm_pos_r.ne']
      ring
    have hpos18 : 0 < 18 / (m : ℝ) ^ 2 := div_pos (by norm_num) (sq_pos_of_pos hm_pos_r)
    linarith
  have hγ_pos :
      0 < Γ_m - ((m ^ 4 - (m - 1) ^ 2 * m ^ 2 : ℕ) : ℝ) * ((18 : ℕ) : ℝ) / ((m ^ 4 : ℕ) : ℝ) := by
    rw [hexact]
    linarith
  have hmain := variableOverlap_subspace_heatBath_poincare (probHaar G) hW
    IsGaugeInvariantObs hP_sub hP_step hP_sum
    (fun x₀ : Site4D N ↦ dressedCubePatch4D m x₀) N_int
    (Nat.one_le_pow 4 m hm_pos) hcov_one hcov_int_lo hdeg_sub hdeg_card
    hpatch_op hγ_pos hf hf_gi
  rw [hexact] at hmain
  have hvar_nn : 0 ≤ gibbsVar (probHaar G) W f :=
    gibbs_nonneg hW (obs_sq (obs_sub hf (obs_const _))) (fun _ ↦ sq_nonneg _)
  have hsub_le : (Γ_m - 36 / (m : ℝ)) * gibbsVar (probHaar G) W f ≤
      (Γ_m - 18 * (2 * (m : ℝ) - 1) / (m : ℝ) ^ 2) * gibbsVar (probHaar G) W f :=
    mul_le_mul_of_nonneg_right (by linarith) hvar_nn
  exact ⟨hmain, hsub_le.trans hmain⟩

/-! ## Section 3 (`BCKP3`): Single-Coupling & Unbounded Bare-Patch `36 / m` Welds to `(UNB)` -/

/-- **`BCKP3a` (`swapDefect4D_cold_of_bareCutMidSlab_patch_thirtySix_div_m`).** Single-coupling
    exit side theorem: at any fixed coupling `β ≥ 0`, if some finite patch side `m ≥ 2` has
    `36 / (m : ℝ) < Γ_m`, then there exists an explicit `L_exit ≥ max 6 m` such that whenever
    `L ≥ L_exit` (`[NeZero L]`) satisfies the `IsInteriorPatchGaugeInvariant m x₀` patch Poincaré
    bound at `Γ_m` on `boxHalf4D L` and `boxFull4D L` (`τ, u ∈ [0, 1]`),
    `swapDefect4D G s β L ≤ 1 / 80` holds. -/
theorem swapDefect4D_cold_of_bareCutMidSlab_patch_thirtySix_div_m
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h x : G, s (h * x * h⁻¹) = s x)
    {b : ℝ} (hb : ∀ g, |s g| ≤ b)
    {β : ℝ} (hβ0 : 0 ≤ β) {m : ℕ} (hm : 2 ≤ m)
    {Γ_m : ℝ} (hΓ_gt : 36 / (m : ℝ) < Γ_m) :
    ∃ L_exit : ℕ, 6 ≤ L_exit ∧ m ≤ L_exit ∧
      ∀ (L : ℕ) [NeZero L], L_exit ≤ L →
        (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
          ∀ (x₀ : Site4D (boxHalf4D L)) (ω : Link4D (boxHalf4D L) → G)
            {g : (dressedCubePatch4D m x₀ → G) → ℝ} {Kg : ℝ},
            Measure.Obs g Kg → IsInteriorPatchGaugeInvariant m x₀ g →
            Γ_m * gibbsVar (probHaar G)
                (fun σ : dressedCubePatch4D m x₀ → G ↦
                  cutMidSlabBoltzmann4D (N := boxHalf4D L) L s β τ u (patchUpdate ω σ)) g ≤
              heatBathDirichlet (probHaar G)
                (fun σ : dressedCubePatch4D m x₀ → G ↦
                  cutMidSlabBoltzmann4D (N := boxHalf4D L) L s β τ u (patchUpdate ω σ)) g) →
        (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
          ∀ (x₀ : Site4D (boxFull4D L)) (ω : Link4D (boxFull4D L) → G)
            {g : (dressedCubePatch4D m x₀ → G) → ℝ} {Kg : ℝ},
            Measure.Obs g Kg → IsInteriorPatchGaugeInvariant m x₀ g →
            Γ_m * gibbsVar (probHaar G)
                (fun σ : dressedCubePatch4D m x₀ → G ↦
                  cutMidSlabBoltzmann4D (N := boxFull4D L) L s β τ u (patchUpdate ω σ)) g ≤
              heatBathDirichlet (probHaar G)
                (fun σ : dressedCubePatch4D m x₀ → G ↦
                  cutMidSlabBoltzmann4D (N := boxFull4D L) L s β τ u (patchUpdate ω σ)) g) →
        swapDefect4D G s β L ≤ 1 / 80 := by
  have hb0 : 0 ≤ b := (abs_nonneg _).trans (hb 1)
  set γ : ℝ := Γ_m - 36 / (m : ℝ)
  have hγ_pos : 0 < γ := sub_pos.mpr hΓ_gt
  obtain ⟨M_min, h16, _, hscale⟩ :=
    exists_exitSide_for_generalRange_heatBath_gap 0 2 (by norm_num)
      (B_Φ := b * β) (β_max := 0) (C_rect := 0) (γ₀ := γ)
      (mul_nonneg hb0 hβ0) le_rfl le_rfl hγ_pos
  refine ⟨max M_min m, by omega, le_max_right _ _, fun L hL_nz hL_ge hph hpf ↦ ?_⟩
  let _ : NeZero L := hL_nz
  have hL6 : 6 ≤ L := by omega
  have hmL : m ≤ L := (le_max_right M_min m).trans hL_ge
  have hLmin : M_min ≤ L := (le_max_left M_min m).trans hL_ge
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  obtain ⟨hlen2, hgap2⟩ := @hscale L hLmin 0 0 (by simp) (by simp)
  have hx : 0 ≤ b * β * (L : ℝ) ^ 3 := mul_nonneg (mul_nonneg hb0 hβ0) (by positivity)
  obtain ⟨hlen, hgs⟩ := bckp_plain_scale_of_generalRange hx
    (by
      simp only [Nat.cast_zero, Nat.cast_ofNat, abs_zero, mul_zero, zero_add]
      nlinarith [hx])
    hL_pos (by norm_num) (by norm_num) hlen2 hgap2
  have hm_half : ∀ ρ : Fin 4, m ≤ boxHalf4D L ρ := by
    intro ρ
    fin_cases ρ
    · exact hmL
    · change m ≤ 2 * L; omega
    · change m ≤ 2 * L; omega
    · change m ≤ 2 * L; omega
  have hm_full : ∀ ρ : Fin 4, m ≤ boxFull4D L ρ := by
    intro ρ
    fin_cases ρ <;> (change m ≤ 2 * L; omega)
  have hglob_h : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ∀ {f : (Link4D (boxHalf4D L) → G) → ℝ} {Kf : ℝ},
        Measure.Obs f Kf → IsGaugeInvariantObs f →
        γ * gibbsVar (probHaar G) (cutMidSlabBoltzmann4D (N := boxHalf4D L) L s β τ u) f ≤
          heatBathDirichlet (probHaar G) (cutMidSlabBoltzmann4D (N := boxHalf4D L) L s β τ u) f :=
    fun τ hτ u hu _ _ hf hf_gi ↦
      (knabe_gaugeInv_bareCutMidSlab_poincare_thirtySix_div_m
        hm hm_half hs hs_conj hb β τ u (hph τ hτ u hu) hΓ_gt.le hf hf_gi).2
  have hglob_f : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ∀ {f : (Link4D (boxFull4D L) → G) → ℝ} {Kf : ℝ},
        Measure.Obs f Kf → IsGaugeInvariantObs f →
        γ * gibbsVar (probHaar G) (cutMidSlabBoltzmann4D (N := boxFull4D L) L s β τ u) f ≤
          heatBathDirichlet (probHaar G) (cutMidSlabBoltzmann4D (N := boxFull4D L) L s β τ u) f :=
    fun τ hτ u hu _ _ hf hf_gi ↦
      (knabe_gaugeInv_bareCutMidSlab_poincare_thirtySix_div_m
        hm hm_full hs hs_conj hb β τ u (hpf τ hτ u hu) hΓ_gt.le hf hf_gi).2
  refine swapDefect4D_le_bar_of_cutMidSlab_heatBath_gap hL6 hs hs_conj hb hβ0 hγ_pos.le hlen hgs
    ?_ ?_
  · intro τ hτ u hu f Kf hf hf_gi
    exact hglob_h τ hτ u hu hf hf_gi
  · intro τ hτ u hu f Kf hf hf_gi
    exact hglob_f τ hτ u hu hf hf_gi

/-- **`BCKP3b` (`unboundedCold_of_bareCutMidSlab_patch_thirtySix_div_m`).** Master `r₀ = 1`
    `36 / m` `(UNB)` weld: if above every `B : ℝ` there exist `β ≥ B` (`0 ≤ β`), **one finite patch
    side `m ≥ 2`**, and `Γ_m > 36 / m` such that for arbitrarily large `L ≥ m`, every `m ^ 4`-patch
    `dressedCubePatch4D m x₀` satisfies `Γ_m * gibbsVar ≤ heatBathDirichlet` solely on
    `IsInteriorPatchGaugeInvariant m x₀` under `cutMidSlabBoltzmann4D L s β τ u` (`τ, u ∈ [0, 1]`),
    then `UnboundedCold (swapDefect4D G s)` holds. -/
theorem unboundedCold_of_bareCutMidSlab_patch_thirtySix_div_m
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h x : G, s (h * x * h⁻¹) = s x)
    {b : ℝ} (hb : ∀ g, |s g| ≤ b)
    (hpatch : ∀ B : ℝ, ∃ β : ℝ, B ≤ β ∧ 0 ≤ β ∧
      ∃ (m : ℕ), 2 ≤ m ∧ ∃ Γ_m : ℝ, 36 / (m : ℝ) < Γ_m ∧
        ∀ L_min : ℕ, ∃ (L : ℕ) (_ : NeZero L), m ≤ L ∧ L_min ≤ L ∧
          (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
            ∀ (x₀ : Site4D (boxHalf4D L)) (ω : Link4D (boxHalf4D L) → G)
              {g : (dressedCubePatch4D m x₀ → G) → ℝ} {Kg : ℝ},
              Measure.Obs g Kg → IsInteriorPatchGaugeInvariant m x₀ g →
              Γ_m * gibbsVar (probHaar G)
                  (fun σ : dressedCubePatch4D m x₀ → G ↦
                    cutMidSlabBoltzmann4D (N := boxHalf4D L) L s β τ u (patchUpdate ω σ)) g ≤
                heatBathDirichlet (probHaar G)
                  (fun σ : dressedCubePatch4D m x₀ → G ↦
                    cutMidSlabBoltzmann4D (N := boxHalf4D L) L s β τ u (patchUpdate ω σ)) g) ∧
          (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
            ∀ (x₀ : Site4D (boxFull4D L)) (ω : Link4D (boxFull4D L) → G)
              {g : (dressedCubePatch4D m x₀ → G) → ℝ} {Kg : ℝ},
              Measure.Obs g Kg → IsInteriorPatchGaugeInvariant m x₀ g →
              Γ_m * gibbsVar (probHaar G)
                  (fun σ : dressedCubePatch4D m x₀ → G ↦
                    cutMidSlabBoltzmann4D (N := boxFull4D L) L s β τ u (patchUpdate ω σ)) g ≤
                heatBathDirichlet (probHaar G)
                  (fun σ : dressedCubePatch4D m x₀ → G ↦
                    cutMidSlabBoltzmann4D (N := boxFull4D L) L s β τ u (patchUpdate ω σ)) g)) :
    UnboundedCold (swapDefect4D G s) := by
  intro B
  obtain ⟨β, hBβ, hβ0, m, hm, Γ_m, hΓ_gt, hsides⟩ := hpatch B
  obtain ⟨L_exit, hL6, _, hcold_exit⟩ :=
    swapDefect4D_cold_of_bareCutMidSlab_patch_thirtySix_div_m hs hs_conj hb hβ0 hm hΓ_gt
  obtain ⟨L, hL_nz, _, hL_ge, hph, hpf⟩ := hsides L_exit
  let _ : NeZero L := hL_nz
  exact ⟨β, hBβ, L, by omega, hcold_exit L hL_ge hph hpf⟩

/-! ## Section 4 (`BCKP4`): `Rule 15.6` `β = 0` `m = 37` Non-Vacuity & `SU(2)`/`SU(3)` Checks -/

/-- **`BCKP4a` (`beta_zero_bareCutMidSlab_poincare_and_patch37_nonvacuity`).** `Rule 15.6`
    non-vacuity and sharpness at `β = 0`:
    1. `cutMidSlabBoltzmann4D (N := N) L s 0 τ u = fun _ ↦ 1` identically, so every patch
       `dressedCubePatch4D m x₀` satisfies `1 * gibbsVar ≤ heatBathDirichlet` (`Γ_m = 1`).
    2. At `m = 37` (`37 ≤ N ρ`), `36 / 37 < 1` and `BCKP2b` yields `(1 / 37) * gibbsVar ≤
       heatBathDirichlet` globally on `IsGaugeInvariantObs`, whereas at `m = 36`,
       `¬ (36 / (36 : ℝ) < 1)`. -/
theorem beta_zero_bareCutMidSlab_poincare_and_patch37_nonvacuity
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ ρ, NeZero (N ρ)] (hN37 : ∀ ρ : Fin 4, 37 ≤ N ρ)
    (L : ℕ) {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h x : G, s (h * x * h⁻¹) = s x)
    {b : ℝ} (hb : ∀ g, |s g| ≤ b) (τ u : ℝ) :
    (∀ U : Link4D N → G, cutMidSlabBoltzmann4D (N := N) L s 0 τ u U = 1) ∧
    (∀ {m : ℕ}, 1 ≤ m → ∀ (x₀ : Site4D N) (ω : Link4D N → G)
        {g : (dressedCubePatch4D m x₀ → G) → ℝ} {Kg : ℝ},
      Measure.Obs g Kg →
      (1 : ℝ) * gibbsVar (probHaar G)
          (fun σ : dressedCubePatch4D m x₀ → G ↦
            cutMidSlabBoltzmann4D (N := N) L s 0 τ u (patchUpdate ω σ)) g ≤
        heatBathDirichlet (probHaar G)
          (fun σ : dressedCubePatch4D m x₀ → G ↦
            cutMidSlabBoltzmann4D (N := N) L s 0 τ u (patchUpdate ω σ)) g) ∧
    (∀ {f : (Link4D N → G) → ℝ} {Kf : ℝ},
      Measure.Obs f Kf → IsGaugeInvariantObs f →
      (1 / 37 : ℝ) * gibbsVar (probHaar G) (cutMidSlabBoltzmann4D (N := N) L s 0 τ u) f ≤
        heatBathDirichlet (probHaar G) (cutMidSlabBoltzmann4D (N := N) L s 0 τ u) f) ∧
    ¬ ((36 : ℝ) / (36 : ℝ) < 1) := by
  have hW_one : ∀ U : Link4D N → G, cutMidSlabBoltzmann4D (N := N) L s 0 τ u U = 1 := by
    intro U
    unfold cutMidSlabBoltzmann4D cutMidPlaqCoupling
    have hzero : (∑ p : Plaquette4D N,
        (if isCutPlaq4D L p = true then τ * 0
         else if isMidSlabPlaq4D L p = true then u * 0 else 0) *
          s (plaquetteHolonomy4D U p)) = 0 := by
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      split_ifs <;> ring
    rw [hzero, Real.exp_zero]
  have hpatch1 : ∀ {m : ℕ}, 1 ≤ m → ∀ (x₀ : Site4D N) (ω : Link4D N → G)
      {g : (dressedCubePatch4D m x₀ → G) → ℝ} {Kg : ℝ},
      Measure.Obs g Kg →
      (1 : ℝ) * gibbsVar (probHaar G)
          (fun σ : dressedCubePatch4D m x₀ → G ↦
            cutMidSlabBoltzmann4D (N := N) L s 0 τ u (patchUpdate ω σ)) g ≤
        heatBathDirichlet (probHaar G)
          (fun σ : dressedCubePatch4D m x₀ → G ↦
            cutMidSlabBoltzmann4D (N := N) L s 0 τ u (patchUpdate ω σ)) g := by
    intro m hm1 x₀ ω g Kg hg
    have hmem0 : (x₀, (0 : Fin 4)) ∈ dressedCubePatch4D m x₀ :=
      Finset.mem_image.mpr
        ⟨(fun _ ↦ ⟨0, hm1⟩, 0), Finset.mem_univ _, Prod.ext (funext fun ρ ↦ by simp) rfl⟩
    let _ : Nonempty (dressedCubePatch4D m x₀) := ⟨⟨(x₀, 0), hmem0⟩⟩
    have hW_p : (fun σ : dressedCubePatch4D m x₀ → G ↦
        cutMidSlabBoltzmann4D (N := N) L s 0 τ u (patchUpdate ω σ)) = fun _ ↦ 1 := by
      funext σ
      exact hW_one (patchUpdate ω σ)
    rw [hW_p]
    have hW₀ : Measure.Weight (fun _ : dressedCubePatch4D m x₀ → G ↦ (1 : ℝ)) 1 1 :=
      ⟨measurable_const, zero_lt_one, fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
    have hW₀_int : Measure.Interdep (probHaar G)
        (fun _ : dressedCubePatch4D m x₀ → G ↦ (1 : ℝ)) (fun _ _ ↦ 0) := by
      intro s' t' _ η x
      have hc : Measure.cond (probHaar G) (fun _ ↦ (1 : ℝ)) s' (Function.update η t' x) =
          Measure.cond (probHaar G) (fun _ ↦ (1 : ℝ)) s' η := rfl
      rw [hc, Measure.tv_self]
    have h := heatBathDirichlet_ge_of_interdep (probHaar G) hW₀ (fun _ _ ↦ 0)
      (fun _ _ ↦ le_rfl) hW₀_int le_rfl zero_le_one (fun _ ↦ by simp) hg
    linarith
  refine ⟨hW_one, hpatch1, ?_, by norm_num⟩
  intro f Kf hf hf_gi
  have h37 := (knabe_gaugeInv_bareCutMidSlab_poincare_thirtySix_div_m
    (m := 37) (by decide) hN37 hs hs_conj hb 0 τ u (Γ_m := 1)
    (fun x₀ ω {_ _} hg _ ↦ hpatch1 (by decide : 1 ≤ 37) x₀ ω hg) (by norm_num) hf hf_gi).2
  have hsub : (1 : ℝ) - 36 / ((37 : ℕ) : ℝ) = 1 / 37 := by norm_num
  rwa [hsub] at h37

/-- **`BCKP4b` (`su2_su3_barePatch_knabe_and_pureGauge_contrast_checks`).** Concrete `SU(2)` and
    `SU(3)` checks:
    1. `5,832×` overlap improvement: `(4 * 2 * (4 * 3 ^ 8) : ℝ) / 36 = 5832`.
    2. On `SU2Group`, evaluating `charPlaq SU2Group su2FundRep` on the unanchored interior link
       `(interiorWitnessSite4D x₀, 0)` violates `IsInteriorPatchGaugeInvariant m x₀` for every
       `2 ≤ m ≤ N ρ` (`su2DiagI` has `charPlaq = 0 ≠ 2 = charPlaq 1`), proving why `BCKP2b` and
       `BCKP3` must restrict to `IsInteriorPatchGaugeInvariant`.
    3. Concrete `SU3Group` instantiation of `BCKP3b` (`36 / m < Γ_m` → `UnboundedCold`). -/
theorem su2_su3_barePatch_knabe_and_pureGauge_contrast_checks :
    ((4 * (2 : ℝ) * (4 * ((2 + 1 : ℕ) : ℝ) ^ 8)) / 36 = 5832) ∧
    (∀ {N : Fin 4 → ℕ} [∀ ρ, NeZero (N ρ)] {m : ℕ} (hm : 2 ≤ m),
      (∀ ρ : Fin 4, m ≤ N ρ) → ∀ (x₀ : Site4D N),
        ¬ IsInteriorPatchGaugeInvariant m x₀
          (fun τ : dressedCubePatch4D m x₀ → SU2Group ↦
            charPlaq SU2Group su2FundRep
              (τ ⟨(interiorWitnessSite4D x₀, 0),
                (isInteriorPatchSite4D_witness hm x₀ 0).1⟩))) ∧
    ((∀ B : ℝ, ∃ β : ℝ, B ≤ β ∧ 0 ≤ β ∧
        ∃ (m : ℕ), 2 ≤ m ∧ ∃ Γ_m : ℝ, 36 / (m : ℝ) < Γ_m ∧
          ∀ L_min : ℕ, ∃ (L : ℕ) (_ : NeZero L), m ≤ L ∧ L_min ≤ L ∧
            (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
              ∀ (x₀ : Site4D (boxHalf4D L)) (ω : Link4D (boxHalf4D L) → SU3Group)
                {g : (dressedCubePatch4D m x₀ → SU3Group) → ℝ} {Kg : ℝ},
                Measure.Obs g Kg → IsInteriorPatchGaugeInvariant m x₀ g →
                Γ_m * gibbsVar (probHaar SU3Group)
                    (fun σ : dressedCubePatch4D m x₀ → SU3Group ↦
                      cutMidSlabBoltzmann4D (N := boxHalf4D L) L
                        (charPlaq SU3Group su3FundRep) β τ u (patchUpdate ω σ)) g ≤
                  heatBathDirichlet (probHaar SU3Group)
                    (fun σ : dressedCubePatch4D m x₀ → SU3Group ↦
                      cutMidSlabBoltzmann4D (N := boxHalf4D L) L
                        (charPlaq SU3Group su3FundRep) β τ u (patchUpdate ω σ)) g) ∧
            (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
              ∀ (x₀ : Site4D (boxFull4D L)) (ω : Link4D (boxFull4D L) → SU3Group)
                {g : (dressedCubePatch4D m x₀ → SU3Group) → ℝ} {Kg : ℝ},
                Measure.Obs g Kg → IsInteriorPatchGaugeInvariant m x₀ g →
                Γ_m * gibbsVar (probHaar SU3Group)
                    (fun σ : dressedCubePatch4D m x₀ → SU3Group ↦
                      cutMidSlabBoltzmann4D (N := boxFull4D L) L
                        (charPlaq SU3Group su3FundRep) β τ u (patchUpdate ω σ)) g ≤
                  heatBathDirichlet (probHaar SU3Group)
                    (fun σ : dressedCubePatch4D m x₀ → SU3Group ↦
                      cutMidSlabBoltzmann4D (N := boxFull4D L) L
                        (charPlaq SU3Group su3FundRep) β τ u (patchUpdate ω σ)) g)) →
      UnboundedCold (swapDefect4D SU3Group (charPlaq SU3Group su3FundRep))) := by
  refine ⟨by norm_num, ?_, ?_⟩
  · intro N _ m hm hmN x₀
    have hne_su2 : charPlaq SU2Group su2FundRep LatticeGaugeModel4D.su2DiagI ≠
        charPlaq SU2Group su2FundRep 1 := by
      have h1 : charPlaq SU2Group su2FundRep 1 = 2 := by
        unfold charPlaq ContUnitaryRep.char
        rw [su2FundRep.ρ_one, Matrix.trace_one]
        norm_num
      have hi : charPlaq SU2Group su2FundRep LatticeGaugeModel4D.su2DiagI = 0 := by
        unfold charPlaq ContUnitaryRep.char su2FundRep LatticeGaugeModel4D.su2DiagI
        simp [Matrix.trace, Fin.sum_univ_two]
      rw [hi, h1]
      norm_num
    exact interior_link_obs_not_interiorPatchGaugeInvariant hm hmN x₀ hne_su2
  · intro hpatch
    exact unboundedCold_of_bareCutMidSlab_patch_thirtySix_div_m
      (continuous_charPlaq SU3Group su3FundRep)
      (charPlaq_conj SU3Group su3FundRep)
      (fun g ↦ abs_charPlaq_le_dim SU3Group su3FundRep g)
      hpatch

end

end Aperanton.BareCutMidPatchKnabeAndCompactSlopeUNB4D
