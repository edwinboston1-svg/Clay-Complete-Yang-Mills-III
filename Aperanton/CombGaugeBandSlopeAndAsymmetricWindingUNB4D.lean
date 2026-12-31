/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.PatchCombAxialGaugeAndLogSlopeWindowUNB4D
import Aperanton.DefectCurvatureSeamCovariance4D
import Aperanton.FiniteCeilingCriticalPointAndBoundedCouplingUNB4D

/-!
# Comb-Gauge Sub-Cube Matching, Midpoint-to-Cut Wrap-Seam Band Slope, and Asymmetric Winding `(UNB)`
(`Aperanton.CombGaugeBandSlopeAndAsymmetricWindingUNB4D`, `CGBA1`–`CGBA4`)

Addresses Wall 1B Wave-11 (`#171`) and `2026-12-02` kernel audit notes `§9BY`–`§9CP`:
1. **`CGBA1` (`cutSeamAction`, `midPatchEquiv`, `swapDefect4D_feynmanHellmann_mvt_and_bulkCancel`,
   `cutOpened_midPatch_and_combNonTree_expect_eq`,
   `localShift_and_defectSlope_eq_midSite_cutSeam_duhamel`):**
   * Proves the exact Feynman–Hellmann mean-value difference formula (`0 < β₁ < β₂`, `0 < L`):
     `(swapDefect4D G s β₂ L - swapDefect4D G s β₁ L) / (β₂ - β₁) = defectSlope s β_* L =
     2 * ymExpect4D G s β_* (boxHalf4D L) (plaqSum s) -
     ymExpect4D G s β_* (boxFull4D L) (plaqSum s) = 16 * (L : ℝ) ^ 4 * localShift s β_* L` for some
     `β_* ∈ Set.Ioo β₁ β₂`, with `100%` cancellation of any per-plaquette bulk constant `c_bulk`
     (`2 * 48 * L^4 - 96 * L^4 = 0`).
   * Whenever `2 ≤ m` and `L / 2 + m ≤ L`, constructs the wrap-free bijection `midPatchEquiv`
     between `dressedCubePatch4D m (midSiteHalf L)` and `dressedCubePatch4D m (midSiteFull L)`,
     proving that **every** bounded patch observable has identical `cutOpenedBoltzmann4D ... 0`
     (`τ = 0`) expectation on `boxHalf4D L` and `boxFull4D L` and, when
     `IsInteriorPatchGaugeInvariant`, equals its comb-gauged `PatchNonTreeLinks` expectation
     (`PCAG1b`, `det = 1`).
   * Differentiates `cutOpenedBoltzmann4D` across `τ ∈ [0, 1]` from `τ = 0` (`= 0` midpoint shift)
     to `τ = 1`, expressing `localShift s β L` and `defectSlope s β L` exclusively via `gibbsCov`
     between `sitePlaqSum s (midSiteHalf L)` / `sitePlaqSum s (midSiteFull L)` (`t = L / 2`) and
     `cutPlaquettes4D` (`t ≡ L - 1 (mod L)`), separated along axis `0` by
     `torusTimeDist ≥ L / 2 - 2`.
2. **`CGBA2` (`defectSlope_le_inv_beta_of_wrapShift_and_cutSeam_integral`,
   `exponential_lastColdOf_growth_of_inv_beta_band_slope`):**
   * Proves `|defectSlope s β L| ≤ 192 * C_wrap / β` when each plane expectation deviates from a
     common bulk profile `c_bulk pq` by `≤ C_wrap / (β * L^4)` (`16 * 6 * 2 = 192`, cancelling `L^4`
     identically), `|defectSlope s β L| ≤ 16 * C_signed / β` under a signed `τ ∈ [0, 1]` seam
     integral bound `≤ C_signed / (β^2 * L^4)` (`§9BZ.2` signed-sum form, zero `L^3` loss), and
     `|defectSlope s β L| ≤ 1152 * C_seam / β` under plaquette-wise `τ ∈ [0, 1]` integral decay
     `≤ C_seam / (β^2 * L^7)` (matching `ASGK2b`'s `1 / (β^2 * L^7)` electric-toron integral).
   * Proves geometric doubling `(1 + 1 / (1200 * C_band)) * lastColdOf G L₀ (2^k * M) ≤
     lastColdOf G L₀ (2 * (2^k * M))` and exponential growth `(1 + 1 / (1200 * C_band))^k` under
     `defectSlope ≤ C_band / β` on the `[1 / 80, 1 / 75]` crossing band.
3. **`CGBA3` (`unboundedCold_of_weakCoupling_band_wrapShift`,
   `unconditional_dobrushin_and_cutSeam_duhamel_band_unboundedCold`,
   `groundedYangMills4D_of_weakCoupling_band_wrapShift_and_layer2A`):**
   * Welds `CGBA1`–`CGBA2` into `FCCP4a` (`unboundedCold_iff_compact_ceiling_divergent_slopes`) on
     the weak-coupling crossing band (`β ≥ β₀`, `lastColdOf ≤ β`, `swapDefect4D ≤ 1 / 75`, which
     automatically traps `β ≤ lastColdOf (2 * N)` — immune to `§9CE` and `§9CD.4`), and eliminates
     strong coupling unconditionally at `β₀ = 1 / (700 * d)`.
4. **`CGBA4` (`splitConfig_double_plaqSum_and_asymmetric_polyakov_winding`,
   `su2_su3_band_wrapSlope_and_asymmetric_winding_checks`):**
   * Proves for `V := splitConfigEquiv G L (U, U)` on `boxFull4D L` that all plaquettes (including
     cut plaquettes!) match `U` (`plaqSum s V = 2 * plaqSum s U`), spatial `2L`-Polyakov loops
     match `U`, while the axis-`0` Polyakov loop squares (`torusPolyakovLoop4D V ... 0 =
     (torusPolyakovLoop4D U ... 0)^2`), and exhibits the explicit flat `SU(2)` center connection
     `z := su2DiagI^2 = -I_2 ≠ 1` (`z^2 = 1`) non-trivializable on `boxHalf4D L` whose `L`-periodic
     lift has trivial axis-`0` holonomy `1` on `boxFull4D L`.

## Attribution & Freshness (`W = 0` on classical tools)

Mean-value differentiation of finite-volume Gibbs expectations (Duhamel), harmonic/geometric series
divergence, and `FCCP4a` (`Aperanton.FiniteCeilingCriticalPointAndBoundedCouplingUNB4D`), `CSC1`
(`Aperanton.DefectCurvatureSeamCovariance4D`), and `PCAG1`/`PCAG4`
(`Aperanton.PatchCombAxialGaugeAndLogSlopeWindowUNB4D`) are composed directly (`W = 0` on classical
calculus).

## What this file does not prove

* Wrap-shift decay `≤ C_wrap(β) * ψ(k) / (β * L_k^4)` and signed `τ ∈ [0, 1]` midpoint-to-cut
  covariance bounds `≤ C_seam(β) * ψ(k) / (β^2 * L_k^4)` on the weak-coupling `[1 / 80, 1 / 75]`
  crossing band are explicit conditional hypotheses and are not proved unconditionally for 4D
  Wilson Yang–Mills above the strong-coupling Dobrushin threshold.
* `(UNB)` is not proved; `hoffB` is not proved; `hcold_sc` is not proved; `hseq` and `hmgf` are not
  proved. The four-dimensional continuum Yang–Mills mass gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.CombGaugeBandSlopeAndAsymmetricWindingUNB4D

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClayYangMillsDefs
open Aperanton.ClayMillenniumSpec4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.UnboundedCold
open Aperanton.Klitys
open Aperanton.DefectSlopeLocalShift4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.KnabeHeatBathBlockAndInnerZoneCrossover4D
open Aperanton.GaugeInvariantKnabeAndLemmExitWeld4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.DefectCurvatureSeamCovariance4D
open Aperanton.FiniteCeilingCriticalPointAndBoundedCouplingUNB4D
open Aperanton.PatchCombAxialGaugeAndLogSlopeWindowUNB4D

noncomputable section

/-! ## Section 1 (`CGBA1`): Feynman–Hellmann MVT, Comb Sub-Cube Match & Midpoint-to-Cut Duhamel -/

/-- **`CGBA1` (`cutSeamAction`).** Temporal cut-seam action generator
    `β * ∑ p ∈ cutPlaquettes4D N L, s (plaquetteHolonomy4D U p)` differentiating
    `cutOpenedBoltzmann4D` with respect to `τ`. -/
def cutSeamAction {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {G : Type*} [Group G]
    (L : ℕ) (s : G → ℝ) (β : ℝ) (U : Link4D N → G) : ℝ :=
  β * ∑ p ∈ cutPlaquettes4D N L, s (plaquetteHolonomy4D U p)

/-- **`CGBA1a` (`swapDefect4D_feynmanHellmann_mvt_and_bulkCancel`).**
    1. **Exact Feynman–Hellmann Coupling-Difference Formula:** For `0 < β₁ < β₂` and `0 < L`
       (`[NeZero L]`), there exists `β_* ∈ Set.Ioo β₁ β₂` such that
       `(swapDefect4D G s β₂ L - swapDefect4D G s β₁ L) / (β₂ - β₁) = defectSlope s β_* L`,
       `defectSlope s β_* L = 2 * ymExpect4D G s β_* (boxHalf4D L) (plaqSum s) -
       ymExpect4D G s β_* (boxFull4D L) (plaqSum s)`, and
       `defectSlope s β_* L = 16 * (L : ℝ) ^ 4 * localShift s β_* L`.
    2. **`100%` Bulk Plaquette Cancellation:** Because `#Plaquette4D (boxHalf4D L) = 48 * L^4` and
       `#Plaquette4D (boxFull4D L) = 96 * L^4` (`2 * 48 - 96 = 0`), subtracting any translation-
       invariant per-plaquette constant `c_bulk : ℝ` (or plane profile `c_plane pq`) leaves both
       `2 * E_half[plaqSum] - E_full[plaqSum]` and `localShift` identically unchanged. -/
theorem swapDefect4D_feynmanHellmann_mvt_and_bulkCancel
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₁₂ : β₁ < β₂)
    (L : ℕ) [NeZero L] :
    (∃ β_star ∈ Set.Ioo β₁ β₂,
      (swapDefect4D G s β₂ L - swapDefect4D G s β₁ L) / (β₂ - β₁) =
        defectSlope s β_star L ∧
      defectSlope s β_star L =
        2 * ymExpect4D G s β_star (boxHalf4D L) (plaqSum s) -
          ymExpect4D G s β_star (boxFull4D L) (plaqSum s) ∧
      defectSlope s β_star L = 16 * (L : ℝ) ^ 4 * localShift s β_star L) ∧
    (∀ (β c_bulk : ℝ),
      2 * (ymExpect4D G s β (boxHalf4D L) (plaqSum s) - 48 * (L : ℝ) ^ 4 * c_bulk) -
        (ymExpect4D G s β (boxFull4D L) (plaqSum s) - 96 * (L : ℝ) ^ 4 * c_bulk) =
        defectSlope s β L) ∧
    (∀ (β : ℝ) (c_plane : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } → ℝ),
      (∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
        ((ymExpect4D G s β (boxHalf4D L)
            (fun U ↦ s (plaquetteHolonomy4D U ((0 : Site4D (boxHalf4D L)), pq))) - c_plane pq) -
         (ymExpect4D G s β (boxFull4D L)
            (fun U ↦ s (plaquetteHolonomy4D U ((0 : Site4D (boxFull4D L)), pq))) - c_plane pq))) =
        localShift s β L) := by
  have hL_pos : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hderiv : ∀ x ∈ Set.Icc β₁ β₂,
      HasDerivAt (fun b : ℝ ↦ swapDefect4D G s b L) (defectSlope s x L) x :=
    fun x hx ↦ hasDerivAt_swapDefect4D hs (lt_of_lt_of_le hβ₁ hx.1) hL_pos
  obtain ⟨β_star, hmem, hmvt⟩ := exists_hasDerivAt_eq_slope
    (fun b : ℝ ↦ swapDefect4D G s b L) (fun b : ℝ ↦ defectSlope s b L) hβ₁₂
    (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ hderiv x ⟨hx.1.le, hx.2.le⟩)
  have hsl_def : ∀ b : ℝ, defectSlope s b L =
      2 * ymExpect4D G s b (boxHalf4D L) (plaqSum s) -
        ymExpect4D G s b (boxFull4D L) (plaqSum s) := by
    intro b
    unfold defectSlope
    rw [meanActionHalf_of_pos s b hL_pos, meanActionFull_of_pos s b hL_pos]
  refine ⟨⟨β_star, hmem, hmvt.symm, hsl_def β_star, defectSlope_eq_localShift hs β_star L⟩,
    fun β c_bulk ↦ ?_, fun β c_plane ↦ ?_⟩
  · rw [hsl_def β]
    ring
  · rw [localShift_of_pos s β hL_pos]
    refine Finset.sum_congr rfl fun pq _ ↦ ?_
    ring

private lemma embedSite0_midSiteHalf_add_offset {L m : ℕ} [NeZero L]
    (hm_sub : L / 2 + m ≤ L) (v : Fin 4 → Fin m) :
    embedSite0 L (fun ρ ↦ midSiteHalf L ρ + ((v ρ).val : ZMod (boxHalf4D L ρ))) =
      fun ρ ↦ midSiteFull L ρ + ((v ρ).val : ZMod (boxFull4D L ρ)) := by
  funext ρ
  refine Fin.cases ?_ (fun _ ↦ rfl) ρ
  rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr (NeZero.ne L)) with h1 | hgt1
  · subst h1
    have hv0_eq : (v 0).val = 0 := by have h := (v 0).isLt; omega
    change (((midSiteHalf 1 0 + ((v 0).val : ZMod (boxHalf4D 1 0))).val : ℕ) :
        ZMod (boxFull4D 1 0)) =
      midSiteFull 1 0 + ((v 0).val : ZMod (boxFull4D 1 0))
    rw [hv0_eq, Nat.cast_zero, add_zero, Nat.cast_zero, add_zero]
    rfl
  · have hL2 : 2 ≤ L := by omega
    change (((midSiteHalf L 0 + ((v 0).val : ZMod (boxHalf4D L 0))).val : ℕ) :
        ZMod (boxFull4D L 0)) =
      midSiteFull L 0 + ((v 0).val : ZMod (boxFull4D L 0))
    have hv_lt : (v 0).val < L := by have h := (v 0).isLt; omega
    have hbh : boxHalf4D L 0 = L := rfl
    have hval : (midSiteHalf L 0 + ((v 0).val : ZMod (boxHalf4D L 0))).val =
        L / 2 + (v 0).val := by
      have hm0 := midSiteHalf_val_zero L hL2
      have hc := zmod_val_add_nat_cases (midSiteHalf L 0) (u := (v 0).val)
        (by simp only [boxHalf4D_zero]; exact hv_lt)
      rcases hc with hc | hc <;> omega
    rw [hval]
    unfold midSiteFull
    change (((L / 2 + (v 0).val : ℕ) : ZMod (boxFull4D L 0))) =
      (((midSiteHalf L 0).val : ℕ) : ZMod (boxFull4D L 0)) + ((v 0).val : ZMod (boxFull4D L 0))
    rw [midSiteHalf_val_zero L hL2, Nat.cast_add]

/-- **`CGBA1` (`midPatchEquiv`).** Explicit wrap-free bijection from the `m^4`-cube patch
    `dressedCubePatch4D m (midSiteHalf L)` on `boxHalf4D L` onto
    `dressedCubePatch4D m (midSiteFull L)` on `boxFull4D L` whenever `L / 2 + m ≤ L`. -/
def midPatchEquiv {L m : ℕ} [NeZero L] (hm_sub : L / 2 + m ≤ L) :
    dressedCubePatch4D m (midSiteHalf L) ≃ dressedCubePatch4D m (midSiteFull L) := by
  refine Equiv.ofBijective
    (fun b ↦ ⟨(embedSite0 L b.1.1, b.1.2), by
      have hb : b.1 ∈ Finset.univ.image
          (fun p : (Fin 4 → Fin m) × Fin 4 ↦
            (fun ρ ↦ midSiteHalf L ρ + ((p.1 ρ).val : ZMod (boxHalf4D L ρ)), p.2)) := b.2
      obtain ⟨⟨v, μ⟩, _, heq⟩ := Finset.mem_image.mp hb
      obtain ⟨hs, hμ⟩ := Prod.ext_iff.mp heq
      subst hμ
      refine Finset.mem_image.mpr ⟨(v, b.1.2), Finset.mem_univ _, ?_⟩
      refine Prod.ext ?_ rfl
      rw [← hs]
      exact (embedSite0_midSiteHalf_add_offset hm_sub v).symm⟩) ⟨?_, ?_⟩
  · rintro ⟨⟨x₁, μ₁⟩, _⟩ ⟨⟨x₂, μ₂⟩, _⟩ heq
    obtain ⟨hx, hμ⟩ := Prod.ext_iff.mp (Subtype.ext_iff.mp heq)
    subst hμ
    have hx_eq := embedSite0_injective L hx
    subst hx_eq
    rfl
  · rintro ⟨e_f, he_f⟩
    have hf : e_f ∈ Finset.univ.image
        (fun p : (Fin 4 → Fin m) × Fin 4 ↦
          (fun ρ ↦ midSiteFull L ρ + ((p.1 ρ).val : ZMod (boxFull4D L ρ)), p.2)) := he_f
    obtain ⟨⟨v, μ⟩, _, heq⟩ := Finset.mem_image.mp hf
    let e_h : Link4D (boxHalf4D L) :=
      (fun ρ ↦ midSiteHalf L ρ + ((v ρ).val : ZMod (boxHalf4D L ρ)), μ)
    have he_h : e_h ∈ dressedCubePatch4D m (midSiteHalf L) :=
      Finset.mem_image.mpr ⟨(v, μ), Finset.mem_univ _, rfl⟩
    refine ⟨⟨e_h, he_h⟩, Subtype.ext ?_⟩
    change (embedSite0 L e_h.1, e_h.2) = e_f
    rw [← heq]
    exact Prod.ext (embedSite0_midSiteHalf_add_offset hm_sub v) rfl

private lemma cgba_cutOpenedFull_eq_splitWeight {G : Type*} [Group G] [MeasurableSpace G]
    {L : ℕ} [NeZero L] (s : G → ℝ) (β : ℝ) (V : Link4D (boxFull4D L) → G) :
    cutOpenedBoltzmann4D (N := boxFull4D L) L s β 0 V =
      splitWeight (cutOpenedBoltzmann4D (N := boxHalf4D L) L s β 0) V := by
  let sp : Plaquette4D (boxHalf4D L) ⊕ Plaquette4D (boxHalf4D L) ≃ Plaquette4D (boxFull4D L) :=
    (Equiv.sumProdDistrib (Site4D (boxHalf4D L)) (Site4D (boxHalf4D L))
      { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }).symm.trans
      ((splitSiteEquiv L).prodCongr (Equiv.refl _))
  unfold cutOpenedBoltzmann4D cutMidSlabBoltzmann4D splitWeight
  rw [← Real.exp_add]
  congr 1
  rw [← Equiv.sum_comp sp, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    change cutMidPlaqCoupling L β 0 1 (embedSite0 L p.1, p.2) *
        s (plaquetteHolonomy4D V (embedSite0 L p.1, p.2)) = _
    have hc_eq : isCutPlaq4D L ((embedSite0 L p.1, p.2) : Plaquette4D (boxFull4D L)) =
        isCutPlaq4D L p := by
      unfold isCutPlaq4D; dsimp only; rw [embedSite0_val_zero]
    have hm_eq : isMidSlabPlaq4D L ((embedSite0 L p.1, p.2) : Plaquette4D (boxFull4D L)) =
        isMidSlabPlaq4D L p := by
      unfold isMidSlabPlaq4D; dsimp only; rw [embedSite0_val_zero]
    unfold cutMidPlaqCoupling
    rw [hc_eq, hm_eq]
    cases hcut : isCutPlaq4D L p
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hy_lt : (p.1 0).val < L := ZMod.val_lt (p.1 0)
      by_cases ht : (p.1 0).val + 1 < L
      · congr 2
        unfold plaquetteHolonomy4D
        dsimp only [halfProj0_apply]
        rw [shiftSite4D_embedSite0 ht, shiftSite4D_embedSite0 ht]
      · have hval : (p.1 0).val = L - 1 := by omega
        have hmod : (p.1 0).val % L = L - 1 := by rw [Nat.mod_eq_of_lt hy_lt, hval]
        have hp1_ne : p.2.1.1 ≠ 0 := by
          intro hp0
          have ht_cut : isCutPlaq4D L p = true := decide_eq_true ⟨hmod, hp0⟩
          rw [hcut] at ht_cut
          exact Bool.noConfusion ht_cut
        have hp2_ne : p.2.1.2 ≠ 0 := by have hlt := p.2.2; omega
        have hsh_ne : ∀ μ : Fin 4, μ ≠ 0 →
            shiftSite4D (embedSite0 L p.1) μ = embedSite0 L (shiftSite4D p.1 μ) := by
          intro μ hμ; funext ρ; refine Fin.cases ?_ (fun i ↦ ?_) ρ
          · unfold shiftSite4D; rw [Function.update_of_ne (Ne.symm hμ)]
            change embedSite0 L p.1 0 =
              (((Function.update p.1 μ (p.1 μ + 1) 0).val : ℕ) : ZMod (boxFull4D L 0))
            rw [Function.update_of_ne (Ne.symm hμ)]; rfl
          · change Function.update (embedSite0 L p.1) μ (embedSite0 L p.1 μ + 1) i.succ =
              Function.update p.1 μ (p.1 μ + 1) i.succ
            by_cases hi : i.succ = μ
            · subst hi; rw [Function.update_self, Function.update_self]; rfl
            · rw [Function.update_of_ne hi, Function.update_of_ne hi]; rfl
        congr 2
        unfold plaquetteHolonomy4D
        dsimp only [halfProj0_apply]
        rw [hsh_ne _ hp1_ne, hsh_ne _ hp2_ne]
    · simp
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    change cutMidPlaqCoupling L β 0 1 (embedSite1 L p.1, p.2) *
        s (plaquetteHolonomy4D V (embedSite1 L p.1, p.2)) = _
    have hc_eq : isCutPlaq4D L ((embedSite1 L p.1, p.2) : Plaquette4D (boxFull4D L)) =
        isCutPlaq4D L p := by
      unfold isCutPlaq4D; dsimp only; rw [embedSite1_val_zero, Nat.add_mod_right]
    have hm_eq : isMidSlabPlaq4D L ((embedSite1 L p.1, p.2) : Plaquette4D (boxFull4D L)) =
        isMidSlabPlaq4D L p := by
      unfold isMidSlabPlaq4D; dsimp only; rw [embedSite1_val_zero, Nat.add_mod_right]
    unfold cutMidPlaqCoupling
    rw [hc_eq, hm_eq]
    cases hcut : isCutPlaq4D L p
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hy_lt : (p.1 0).val < L := ZMod.val_lt (p.1 0)
      by_cases ht : (p.1 0).val + 1 < L
      · have hsh1 : ∀ μ : Fin 4,
            shiftSite4D (embedSite1 L p.1) μ = embedSite1 L (shiftSite4D p.1 μ) := by
          intro μ; funext ρ; refine Fin.cases ?_ (fun i ↦ ?_) ρ
          · by_cases hμ0 : μ = 0
            · subst hμ0
              change shiftSite4D (embedSite1 L p.1) 0 0 =
                (((shiftSite4D p.1 0 0).val + L : ℕ) : ZMod (boxFull4D L 0))
              unfold shiftSite4D
              rw [Function.update_self, Function.update_self]
              have hc := zmod_val_add_nat_cases (p.1 0) (u := 1)
                (by simp only [boxHalf4D_zero]; omega)
              have hval : (p.1 0 + 1).val = (p.1 0).val + 1 := by
                rw [Nat.cast_one] at hc
                have hbh : boxHalf4D L 0 = L := rfl
                rcases hc with hc | hc <;> omega
              rw [hval]
              change (((p.1 0).val + L : ℕ) : ZMod (boxFull4D L 0)) + 1 =
                (((p.1 0).val + 1 + L : ℕ) : ZMod (boxFull4D L 0))
              push_cast
              ring
            · unfold shiftSite4D; rw [Function.update_of_ne (Ne.symm hμ0)]
              change embedSite1 L p.1 0 =
                (((Function.update p.1 μ (p.1 μ + 1) 0).val + L : ℕ) : ZMod (boxFull4D L 0))
              rw [Function.update_of_ne (Ne.symm hμ0)]; rfl
          · change Function.update (embedSite1 L p.1) μ (embedSite1 L p.1 μ + 1) i.succ =
              Function.update p.1 μ (p.1 μ + 1) i.succ
            by_cases hi : i.succ = μ
            · subst hi; rw [Function.update_self, Function.update_self]; rfl
            · rw [Function.update_of_ne hi, Function.update_of_ne hi]; rfl
        congr 2
        unfold plaquetteHolonomy4D
        dsimp only [halfProj1_apply]
        rw [hsh1, hsh1]
      · have hval : (p.1 0).val = L - 1 := by omega
        have hmod : (p.1 0).val % L = L - 1 := by rw [Nat.mod_eq_of_lt hy_lt, hval]
        have hp1_ne : p.2.1.1 ≠ 0 := by
          intro hp0
          have ht_cut : isCutPlaq4D L p = true := decide_eq_true ⟨hmod, hp0⟩
          rw [hcut] at ht_cut
          exact Bool.noConfusion ht_cut
        have hp2_ne : p.2.1.2 ≠ 0 := by have hlt := p.2.2; omega
        have hsh_ne : ∀ μ : Fin 4, μ ≠ 0 →
            shiftSite4D (embedSite1 L p.1) μ = embedSite1 L (shiftSite4D p.1 μ) := by
          intro μ hμ; funext ρ; refine Fin.cases ?_ (fun i ↦ ?_) ρ
          · unfold shiftSite4D; rw [Function.update_of_ne (Ne.symm hμ)]
            change embedSite1 L p.1 0 =
              (((Function.update p.1 μ (p.1 μ + 1) 0).val + L : ℕ) : ZMod (boxFull4D L 0))
            rw [Function.update_of_ne (Ne.symm hμ)]; rfl
          · change Function.update (embedSite1 L p.1) μ (embedSite1 L p.1 μ + 1) i.succ =
              Function.update p.1 μ (p.1 μ + 1) i.succ
            by_cases hi : i.succ = μ
            · subst hi; rw [Function.update_self, Function.update_self]; rfl
            · rw [Function.update_of_ne hi, Function.update_of_ne hi]; rfl
        congr 2
        unfold plaquetteHolonomy4D
        dsimp only [halfProj1_apply]
        rw [hsh_ne _ hp1_ne, hsh_ne _ hp2_ne]
    · simp

private lemma cgba_cutOpened_weight {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : ℕ) {s : G → ℝ} (hs : Continuous s) {b : ℝ} (hb : ∀ g, |s g| ≤ b)
    (β τ : ℝ) :
    ∃ mW MW : ℝ, Measure.Weight (cutOpenedBoltzmann4D (N := N) L s β τ) mW MW := by
  have hb0 : 0 ≤ b := (abs_nonneg _).trans (hb 1)
  set C_max : ℝ := (|τ * β| + |β|) * b * (Fintype.card (Plaquette4D N) : ℝ)
  have hcont : Continuous (cutOpenedBoltzmann4D (N := N) L s β τ) := by
    unfold cutOpenedBoltzmann4D cutMidSlabBoltzmann4D
    refine Real.continuous_exp.comp (continuous_finsetSum _ fun p _ ↦ ?_)
    exact continuous_const.mul (hs.comp (continuous_plaquetteHolonomy4D G p))
  have hbd : ∀ U : Link4D N → G,
      |∑ p : Plaquette4D N, cutMidPlaqCoupling L β τ 1 p * s (plaquetteHolonomy4D U p)| ≤
        C_max := by
    intro U
    have hterm : ∀ p : Plaquette4D N,
        |cutMidPlaqCoupling L β τ 1 p * s (plaquetteHolonomy4D U p)| ≤ (|τ * β| + |β|) * b := by
      intro p
      rw [abs_mul]
      refine mul_le_mul ?_ (hb _) (abs_nonneg _) (by positivity)
      unfold cutMidPlaqCoupling
      cases isCutPlaq4D L p
      · cases isMidSlabPlaq4D L p
        · change |β| ≤ |τ * β| + |β|
          linarith [abs_nonneg (τ * β)]
        · change |1 * β| ≤ |τ * β| + |β|
          rw [one_mul]
          linarith [abs_nonneg (τ * β)]
      · change |τ * β| ≤ |τ * β| + |β|
        linarith [abs_nonneg β]
    calc |∑ p : Plaquette4D N, cutMidPlaqCoupling L β τ 1 p * s (plaquetteHolonomy4D U p)|
        ≤ ∑ p : Plaquette4D N, |cutMidPlaqCoupling L β τ 1 p * s (plaquetteHolonomy4D U p)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p : Plaquette4D N, ((|τ * β| + |β|) * b) := Finset.sum_le_sum fun p _ ↦ hterm p
      _ = C_max := by dsimp [C_max]; rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  refine ⟨Real.exp (-C_max), Real.exp C_max,
    ⟨hcont.measurable, Real.exp_pos _, fun U ↦ ?_, fun U ↦ ?_⟩⟩
  · exact Real.exp_le_exp.mpr (abs_le.mp (hbd U)).1
  · exact Real.exp_le_exp.mpr (abs_le.mp (hbd U)).2

/-- **`CGBA1b` (`cutOpened_midPatch_and_combNonTree_expect_eq`).**
    **Comb-Gauge Sub-Cube Matching at `τ = 0`:** Whenever `2 ≤ m` and `L / 2 + m ≤ L` (`[NeZero L]`,
    so `m < boxHalf4D L ρ` and `m < boxFull4D L ρ`):
    1. Every bounded observable `g_h : (dressedCubePatch4D m (midSiteHalf L) → G) → ℝ` has
       **identical** `cutOpenedBoltzmann4D ... 0` (`τ = 0`) expectation on `boxHalf4D L` and
       `boxFull4D L` under `midPatchEquiv hm_sub`.
    2. For every exterior `ω` and `IsInteriorPatchGaugeInvariant m (midSiteHalf L) g_h` with
       conjugation-invariant `s`, the conditional `τ = 0` patch expectation equals the comb-gauged
       `PatchNonTreeLinks m (midSiteHalf L) → G` expectation (`det = 1`, tree links clamped to `1`).
-/
theorem cutOpened_midPatch_and_combNonTree_expect_eq
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L m : ℕ} [NeZero L] (hm : 2 ≤ m) (hm_sub : L / 2 + m ≤ L)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h x : G, s (h * x * h⁻¹) = s x)
    {b : ℝ} (hb : ∀ g, |s g| ≤ b) (β : ℝ)
    {g_h : (dressedCubePatch4D m (midSiteHalf L) → G) → ℝ} {Kg : ℝ}
    (hg : Measure.Obs g_h Kg) :
    (∀ ρ : Fin 4, m < boxHalf4D L ρ ∧ m < boxFull4D L ρ) ∧
    (Measure.gibbs (probHaar G)
        (cutOpenedBoltzmann4D (N := boxHalf4D L) L s β 0)
        (fun U ↦ g_h (fun q ↦ U q.1)) =
      Measure.gibbs (probHaar G)
        (cutOpenedBoltzmann4D (N := boxFull4D L) L s β 0)
        (fun V ↦ g_h (fun q ↦ V (midPatchEquiv hm_sub q).1))) ∧
    (IsInteriorPatchGaugeInvariant m (midSiteHalf L) g_h →
      ∀ ω : Link4D (boxHalf4D L) → G,
        Measure.gibbs (probHaar G)
            (fun τ : dressedCubePatch4D m (midSiteHalf L) → G ↦
              cutOpenedBoltzmann4D (N := boxHalf4D L) L s β 0 (patchUpdate ω τ)) g_h =
          Measure.gibbs (probHaar G)
            (fun σ : PatchNonTreeLinks m (midSiteHalf L) → G ↦
              cutOpenedBoltzmann4D (N := boxHalf4D L) L s β 0
                (patchUpdate ω (extendPatchNonTree m (midSiteHalf L) σ)))
            (fun σ ↦ g_h (extendPatchNonTree m (midSiteHalf L) σ))) := by
  have hm_lt_L : m < L := by omega
  have hprop : ∀ ρ : Fin 4, m < boxHalf4D L ρ ∧ m < boxFull4D L ρ := by
    intro ρ
    fin_cases ρ <;> (simp [boxHalf4D, boxFull4D]; omega)
  obtain ⟨mW, MW, hWh⟩ := cgba_cutOpened_weight (N := boxHalf4D L) L hs hb β 0
  have hres_meas : Measurable (fun U : Link4D (boxHalf4D L) → G ↦
      (fun q : dressedCubePatch4D m (midSiteHalf L) ↦ U q.1)) :=
    measurable_pi_iff.mpr fun q ↦ measurable_pi_apply q.1
  have hg_obs : Measure.Obs (fun U : Link4D (boxHalf4D L) → G ↦ g_h (fun q ↦ U q.1)) Kg :=
    ⟨hg.meas.comp hres_meas, fun U ↦ hg.bd _⟩
  have heq_full : Measure.gibbs (probHaar G)
      (cutOpenedBoltzmann4D (N := boxFull4D L) L s β 0)
      (fun V ↦ g_h (fun q ↦ V (midPatchEquiv hm_sub q).1)) =
      Measure.gibbs (probHaar G)
        (splitWeight (cutOpenedBoltzmann4D (N := boxHalf4D L) L s β 0))
        (fun V ↦ g_h (fun q ↦ halfProj0 G L V q.1)) := by
    rw [← funext (cgba_cutOpenedFull_eq_splitWeight s β)]
    congr 1
  refine ⟨hprop, ?_, fun hg_gi ω ↦ ?_⟩
  · rw [heq_full, gibbs_splitWeight_fst hWh hg_obs]
  · unfold cutOpenedBoltzmann4D
    exact (patchCombGauge_haar_jacobian_one_gibbsVar hm (fun ρ ↦ (hprop ρ).1)
      L hs hs_conj hb β 0 1 (midSiteHalf L) ω hg hg_gi).1

private lemma cgba_exp_tilt_weight {S : Type*} {G : Type*} [MeasurableSpace G]
    {S₀ R : (S → G) → ℝ} {K₀ KR : ℝ}
    (hS₀ : Measure.Obs S₀ K₀) (hR : Measure.Obs R KR) (t : ℝ) :
    Measure.Weight (fun ω ↦ Real.exp (S₀ ω + t * R ω))
      (Real.exp (-(K₀ + |t| * KR))) (Real.exp (K₀ + |t| * KR)) where
  meas := Real.continuous_exp.measurable.comp (hS₀.meas.add (measurable_const.mul hR.meas))
  mpos := Real.exp_pos _
  lo ω := Real.exp_le_exp.mpr (by
    have habs : |t * R ω| ≤ |t| * KR := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hR.bd ω) (abs_nonneg t)
    linarith [neg_abs_le (S₀ ω), hS₀.bd ω, neg_abs_le (t * R ω)])
  hi ω := Real.exp_le_exp.mpr (by
    have habs : |t * R ω| ≤ |t| * KR := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hR.bd ω) (abs_nonneg t)
    linarith [le_abs_self (S₀ ω), hS₀.bd ω, le_abs_self (t * R ω)])

private lemma cgba_hasDerivAt_gibbs_exp_tilt {S : Type*} [Fintype S]
    {G : Type*} [MeasurableSpace G] (μ : MeasureTheory.Measure G)
    [IsProbabilityMeasure μ] [Nonempty G]
    {S₀ R F : (S → G) → ℝ} {K₀ KR KF : ℝ}
    (hS₀ : Measure.Obs S₀ K₀) (hR : Measure.Obs R KR) (hF : Measure.Obs F KF) (t₀ : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ Measure.gibbs μ (fun ω ↦ Real.exp (S₀ ω + t * R ω)) F)
      (gibbsCov μ (fun ω ↦ Real.exp (S₀ ω + t₀ * R ω)) F R) t₀ := by
  classical
  have hKR_nn : 0 ≤ KR := (abs_nonneg _).trans (hR.bd fun _ ↦ Classical.arbitrary G)
  have hKF_nn : 0 ≤ KF := (abs_nonneg _).trans (hF.bd fun _ ↦ Classical.arbitrary G)
  set M_exp : ℝ := K₀ + (|t₀| + 1) * KR
  have hW₀ := cgba_exp_tilt_weight hS₀ hR t₀
  have h_meas1 : ∀ t : ℝ,
      AEStronglyMeasurable (fun ω : S → G ↦ Real.exp (S₀ ω + t * R ω)) (Measure.conf μ) :=
    fun t ↦ (Real.continuous_exp.measurable.comp
      (hS₀.meas.add (measurable_const.mul hR.meas))).aestronglyMeasurable
  have h_measF : ∀ t : ℝ,
      AEStronglyMeasurable (fun ω : S → G ↦ Real.exp (S₀ ω + t * R ω) * F ω) (Measure.conf μ) :=
    fun t ↦ ((h_meas1 t).mul hF.meas.aestronglyMeasurable)
  have h_bound1 : ∀ᵐ ω ∂(Measure.conf μ), ∀ t ∈ Metric.ball t₀ 1,
      ‖Real.exp (S₀ ω + t * R ω) * R ω‖ ≤ Real.exp M_exp * KR := by
    refine Filter.Eventually.of_forall fun ω t ht ↦ ?_
    rw [Metric.mem_ball, Real.dist_eq] at ht
    have ht1 : |t| ≤ |t₀| + 1 := by linarith [abs_sub_abs_le_abs_sub t t₀]
    have hexp : Real.exp (S₀ ω + t * R ω) ≤ Real.exp M_exp := by
      refine Real.exp_le_exp.mpr ?_
      have h1 : S₀ ω ≤ K₀ := (le_abs_self _).trans (hS₀.bd ω)
      have h2 : t * R ω ≤ (|t₀| + 1) * KR := (le_abs_self _).trans
        (by rw [abs_mul]; exact mul_le_mul ht1 (hR.bd ω) (abs_nonneg _) (by positivity))
      dsimp only [M_exp]; linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul hexp (hR.bd ω) (abs_nonneg _) (Real.exp_pos _).le
  have h_boundF : ∀ᵐ ω ∂(Measure.conf μ), ∀ t ∈ Metric.ball t₀ 1,
      ‖Real.exp (S₀ ω + t * R ω) * (F ω * R ω)‖ ≤ Real.exp M_exp * (KF * KR) := by
    refine Filter.Eventually.of_forall fun ω t ht ↦ ?_
    rw [Metric.mem_ball, Real.dist_eq] at ht
    have ht1 : |t| ≤ |t₀| + 1 := by linarith [abs_sub_abs_le_abs_sub t t₀]
    have hexp : Real.exp (S₀ ω + t * R ω) ≤ Real.exp M_exp := by
      refine Real.exp_le_exp.mpr ?_
      have h1 : S₀ ω ≤ K₀ := (le_abs_self _).trans (hS₀.bd ω)
      have h2 : t * R ω ≤ (|t₀| + 1) * KR := (le_abs_self _).trans
        (by rw [abs_mul]; exact mul_le_mul ht1 (hR.bd ω) (abs_nonneg _) (by positivity))
      dsimp only [M_exp]; linarith
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul hexp
      (mul_le_mul (hF.bd ω) (hR.bd ω) (abs_nonneg _) hKF_nn)
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (Real.exp_pos _).le
  have h_diff1 : ∀ᵐ ω ∂(Measure.conf μ), ∀ t ∈ Metric.ball t₀ 1,
      HasDerivAt (fun τ : ℝ ↦ Real.exp (S₀ ω + τ * R ω))
        (Real.exp (S₀ ω + t * R ω) * R ω) t := by
    refine Filter.Eventually.of_forall fun ω t _ ↦ ?_
    have hlin : HasDerivAt (fun τ : ℝ ↦ S₀ ω + τ * R ω) (R ω) t := by
      simpa only [id_eq, one_mul] using ((hasDerivAt_id t).mul_const (R ω)).const_add (S₀ ω)
    exact hlin.exp
  have h_diffF : ∀ᵐ ω ∂(Measure.conf μ), ∀ t ∈ Metric.ball t₀ 1,
      HasDerivAt (fun τ : ℝ ↦ Real.exp (S₀ ω + τ * R ω) * F ω)
        (Real.exp (S₀ ω + t * R ω) * (F ω * R ω)) t := by
    refine Filter.Eventually.of_forall fun ω t _ ↦ ?_
    have hlin : HasDerivAt (fun τ : ℝ ↦ S₀ ω + τ * R ω) (R ω) t := by
      simpa only [id_eq, one_mul] using ((hasDerivAt_id t).mul_const (R ω)).const_add (S₀ ω)
    exact (hlin.exp.mul_const (F ω)).congr_deriv (by ring)
  have hZ_deriv : HasDerivAt
      (fun t : ℝ ↦ ∫ ω, Real.exp (S₀ ω + t * R ω) ∂(Measure.conf μ))
      (∫ ω, Real.exp (S₀ ω + t₀ * R ω) * R ω ∂(Measure.conf μ)) t₀ :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := Measure.conf μ)
      (F := fun (t : ℝ) (ω : S → G) ↦ Real.exp (S₀ ω + t * R ω))
      (F' := fun (t : ℝ) (ω : S → G) ↦ Real.exp (S₀ ω + t * R ω) * R ω)
      (x₀ := t₀) (bound := fun _ ↦ Real.exp M_exp * KR)
      (Metric.ball_mem_nhds t₀ one_pos)
      (Filter.Eventually.of_forall h_meas1)
      (Measure.integrable_W (μ := μ) hW₀)
      ((h_meas1 t₀).mul hR.meas.aestronglyMeasurable)
      h_bound1 (integrable_const _) h_diff1).2
  have hN_deriv : HasDerivAt
      (fun t : ℝ ↦ ∫ ω, Real.exp (S₀ ω + t * R ω) * F ω ∂(Measure.conf μ))
      (∫ ω, Real.exp (S₀ ω + t₀ * R ω) * (F ω * R ω) ∂(Measure.conf μ)) t₀ :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := Measure.conf μ)
      (F := fun (t : ℝ) (ω : S → G) ↦ Real.exp (S₀ ω + t * R ω) * F ω)
      (F' := fun (t : ℝ) (ω : S → G) ↦ Real.exp (S₀ ω + t * R ω) * (F ω * R ω))
      (x₀ := t₀) (bound := fun _ ↦ Real.exp M_exp * (KF * KR))
      (Metric.ball_mem_nhds t₀ one_pos)
      (Filter.Eventually.of_forall h_measF)
      (Measure.integrable_W_mul (μ := μ) hW₀ hF)
      ((h_meas1 t₀).mul (hF.meas.mul hR.meas).aestronglyMeasurable)
      h_boundF (integrable_const _) h_diffF).2
  have hZpos := Measure.integral_W_pos (μ := μ) hW₀
  refine (hN_deriv.div hZ_deriv hZpos.ne').congr_deriv ?_
  set W₀ := fun ω : S → G ↦ Real.exp (S₀ ω + t₀ * R ω)
  set Z₀ := ∫ ω, W₀ ω ∂(Measure.conf μ)
  have hcov_eq : gibbsCov μ W₀ F R =
      Measure.gibbs μ W₀ (fun ω ↦ F ω * R ω) -
        Measure.gibbs μ W₀ F * Measure.gibbs μ W₀ R := by
    unfold gibbsCov
    set μF := Measure.gibbs μ W₀ F
    set μR := Measure.gibbs μ W₀ R
    have hFR : Measure.Obs (fun ω ↦ F ω * R ω) (KF * KR) := obs_mul hF hR
    unfold Measure.gibbs
    have hi_FR := Measure.integrable_W_mul (μ := μ) hW₀ hFR
    have hpt : (fun ω ↦ W₀ ω * ((F ω - μF) * (R ω - μR))) =
        fun ω ↦ (W₀ ω * (F ω * R ω) - μF * (W₀ ω * R ω)) +
          (-μR * (W₀ ω * F ω) + (μF * μR) * W₀ ω) := by funext ω; ring
    have hi1 : Integrable (fun ω ↦ W₀ ω * (F ω * R ω) - μF * (W₀ ω * R ω)) (Measure.conf μ) :=
      hi_FR.sub ((Measure.integrable_W_mul (μ := μ) hW₀ hR).const_mul μF)
    have hi2 : Integrable (fun ω ↦ -μR * (W₀ ω * F ω) + (μF * μR) * W₀ ω) (Measure.conf μ) :=
      ((Measure.integrable_W_mul (μ := μ) hW₀ hF).const_mul (-μR)).add
        ((Measure.integrable_W (μ := μ) hW₀).const_mul (μF * μR))
    rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ congrFun hpt ω),
        MeasureTheory.integral_add hi1 hi2,
        MeasureTheory.integral_sub hi_FR
          ((Measure.integrable_W_mul (μ := μ) hW₀ hR).const_mul μF),
        MeasureTheory.integral_add
          ((Measure.integrable_W_mul (μ := μ) hW₀ hF).const_mul (-μR))
          ((Measure.integrable_W (μ := μ) hW₀).const_mul (μF * μR)),
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
        MeasureTheory.integral_const_mul]
    change (_ / Z₀) = (_ / Z₀) - μF * μR
    have hZne : Z₀ ≠ 0 := hZpos.ne'
    have hμF_def : (∫ ω, W₀ ω * F ω ∂(Measure.conf μ)) = μF * Z₀ := (div_eq_iff hZne).mp rfl
    have hμR_def : (∫ ω, W₀ ω * R ω ∂(Measure.conf μ)) = μR * Z₀ := (div_eq_iff hZne).mp rfl
    have hZ_def : (∫ ω, W₀ ω ∂(Measure.conf μ)) = Z₀ := rfl
    rw [hμF_def, hμR_def, hZ_def]
    field_simp [hZne]; ring
  rw [hcov_eq]
  unfold Measure.gibbs
  change ((∫ ω, W₀ ω * (F ω * R ω) ∂(Measure.conf μ)) * Z₀ -
      (∫ ω, W₀ ω * F ω ∂(Measure.conf μ)) * (∫ ω, W₀ ω * R ω ∂(Measure.conf μ))) / Z₀ ^ 2 =
    (∫ ω, W₀ ω * (F ω * R ω) ∂(Measure.conf μ)) / Z₀ -
      ((∫ ω, W₀ ω * F ω ∂(Measure.conf μ)) / Z₀) * ((∫ ω, W₀ ω * R ω ∂(Measure.conf μ)) / Z₀)
  field_simp [hZpos.ne']

/-- **`CGBA1c` (`localShift_and_defectSlope_eq_midSite_cutSeam_duhamel`).**
    **Exact Midpoint-to-Cut Wrap-Seam Duhamel Representation (`4 ≤ L`):**
    1. At `τ = 0`, `sitePlaqSum s (midSiteHalf L)` and `sitePlaqSum s (midSiteFull L)` have
       **equal** `cutOpenedBoltzmann4D ... 0` expectation (`= 0` local shift at `τ = 0`).
    2. Integrating `d/dτ` across `τ ∈ [0, 1]` yields BOTH the exact interval integral AND the
       mean-value witness `τ_* ∈ Set.Ioo 0 1` expressing `localShift s β L` and
       `defectSlope s β L = 16 * (L : ℝ) ^ 4 * localShift s β L` exclusively via `gibbsCov`
       against `cutSeamAction L s β` (`cutPlaquettes4D`).
    3. Every cut plaquette `p ∈ cutPlaquettes4D (boxHalf4D L) L` sits at cyclic time distance
       `torusTimeDist L ((midSiteHalf L 0).val) ((p.1 0).val) ≥ L / 2 - 1` from `midSiteHalf L`
       (and similarly `≥ L / 2 - 1` on `boxFull4D L`). -/
theorem localShift_and_defectSlope_eq_midSite_cutSeam_duhamel
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : ℕ} [NeZero L] (hL4 : 4 ≤ L)
    {s : G → ℝ} (hs : Continuous s) {b : ℝ} (hb : ∀ g, |s g| ≤ b) (β : ℝ) :
    (Measure.gibbs (probHaar G) (cutOpenedBoltzmann4D (N := boxHalf4D L) L s β 0)
        (sitePlaqSum s (midSiteHalf L)) =
      Measure.gibbs (probHaar G) (cutOpenedBoltzmann4D (N := boxFull4D L) L s β 0)
        (sitePlaqSum s (midSiteFull L))) ∧
    (localShift s β L =
      ∫ τ in (0 : ℝ)..1,
        (gibbsCov (probHaar G) (cutOpenedBoltzmann4D (N := boxHalf4D L) L s β τ)
            (sitePlaqSum s (midSiteHalf L)) (cutSeamAction L s β) -
          gibbsCov (probHaar G) (cutOpenedBoltzmann4D (N := boxFull4D L) L s β τ)
            (sitePlaqSum s (midSiteFull L)) (cutSeamAction L s β))) ∧
    (defectSlope s β L =
      16 * (L : ℝ) ^ 4 *
        ∫ τ in (0 : ℝ)..1,
          (gibbsCov (probHaar G) (cutOpenedBoltzmann4D (N := boxHalf4D L) L s β τ)
              (sitePlaqSum s (midSiteHalf L)) (cutSeamAction L s β) -
            gibbsCov (probHaar G) (cutOpenedBoltzmann4D (N := boxFull4D L) L s β τ)
              (sitePlaqSum s (midSiteFull L)) (cutSeamAction L s β))) ∧
    (∃ τ_star ∈ Set.Ioo (0 : ℝ) 1,
      defectSlope s β L =
        16 * (L : ℝ) ^ 4 *
          (gibbsCov (probHaar G) (cutOpenedBoltzmann4D (N := boxHalf4D L) L s β τ_star)
              (sitePlaqSum s (midSiteHalf L)) (cutSeamAction L s β) -
            gibbsCov (probHaar G) (cutOpenedBoltzmann4D (N := boxFull4D L) L s β τ_star)
              (sitePlaqSum s (midSiteFull L)) (cutSeamAction L s β))) ∧
    (∀ p ∈ cutPlaquettes4D (boxHalf4D L) L,
      L / 2 - 1 ≤ torusTimeDist L (midSiteHalf L 0).val (p.1 0).val) ∧
    (∀ q ∈ cutPlaquettes4D (boxFull4D L) L,
      L / 2 - 1 ≤ torusTimeDist (2 * L) (midSiteFull L 0).val (q.1 0).val) := by
  have hL_pos : 0 < L := by omega
  have hL2 : 2 ≤ L := by omega
  have hb0 : 0 ≤ b := (abs_nonneg _).trans (hb 1)
  -- Step 1: τ = 0 equality of sitePlaqSum at midSiteHalf vs midSiteFull
  obtain ⟨mWh, MWh, hWh0⟩ := cgba_cutOpened_weight (N := boxHalf4D L) L hs hb β 0
  have hsite_obs : ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (x : Site4D N),
      Measure.Obs (sitePlaqSum (G := G) s x) (6 * b) := by
    intro N _ x
    refine ⟨(continuous_sitePlaqSum hs x).measurable, fun U ↦ ?_⟩
    unfold sitePlaqSum
    calc |∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, s (plaquetteHolonomy4D U (x, pq))|
        ≤ ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, |s (plaquetteHolonomy4D U (x, pq))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, b := Finset.sum_le_sum fun _ _ ↦ hb _
      _ = 6 * b := by
          have hc6 : Fintype.card { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } = 6 := by decide
          rw [Finset.sum_const, Finset.card_univ, hc6, nsmul_eq_mul]
          ring
  have hmid_hol : ∀ V : Link4D (boxFull4D L) → G,
      sitePlaqSum s (midSiteFull L) V = sitePlaqSum s (midSiteHalf L) (halfProj0 G L V) := by
    intro V
    unfold sitePlaqSum midSiteFull
    refine Finset.sum_congr rfl fun pq _ ↦ ?_
    have ht : (midSiteHalf L 0).val + 1 < L := by
      rw [midSiteHalf_val_zero L hL2]; omega
    congr 1
    unfold plaquetteHolonomy4D
    dsimp only [halfProj0_apply]
    rw [shiftSite4D_embedSite0 ht, shiftSite4D_embedSite0 ht]
  have hzero_eq : Measure.gibbs (probHaar G) (cutOpenedBoltzmann4D (N := boxHalf4D L) L s β 0)
      (sitePlaqSum s (midSiteHalf L)) =
      Measure.gibbs (probHaar G) (cutOpenedBoltzmann4D (N := boxFull4D L) L s β 0)
        (sitePlaqSum s (midSiteFull L)) := by
    have hmid_fn : sitePlaqSum (G := G) s (midSiteFull L) =
        fun V ↦ sitePlaqSum s (midSiteHalf L) (halfProj0 G L V) := funext hmid_hol
    rw [funext (cgba_cutOpenedFull_eq_splitWeight s β), hmid_fn]
    exact (gibbs_splitWeight_fst hWh0 (hsite_obs (boxHalf4D L) (midSiteHalf L))).symm
  -- Step 2: τ = 1 gives localShift s β L
  have hW1_eq : ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)],
      cutOpenedBoltzmann4D (N := N) L s β 1 = wilsonBoltzmann4D (G := G) s β := by
    intro N _; funext U
    unfold cutOpenedBoltzmann4D cutMidSlabBoltzmann4D cutMidPlaqCoupling
      wilsonBoltzmann4D wilsonAction4D
    congr 1; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    split_ifs <;> ring
  have hgibbs1_eq : ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (f : (Link4D N → G) → ℝ),
      Measure.gibbs (probHaar G) (cutOpenedBoltzmann4D (N := N) L s β 1) f =
        ymExpect4D G s β N f := by
    intro N _ f
    rw [hW1_eq N]
    unfold Measure.gibbs ymExpect4D wilsonPartition4D linkHaar4D
    congr 1
  have hone_eq : Measure.gibbs (probHaar G) (cutOpenedBoltzmann4D (N := boxHalf4D L) L s β 1)
        (sitePlaqSum s (midSiteHalf L)) -
      Measure.gibbs (probHaar G) (cutOpenedBoltzmann4D (N := boxFull4D L) L s β 1)
        (sitePlaqSum s (midSiteFull L)) = localShift s β L := by
    rw [hgibbs1_eq, hgibbs1_eq, localShift_of_pos s β hL_pos]
    have hsh_h : ymExpect4D G s β (boxHalf4D L) (sitePlaqSum s (midSiteHalf L)) =
        ymExpect4D G s β (boxHalf4D L) (sitePlaqSum s 0) := by
      have h := ymExpect4D_shiftConfig (G := G) s β (midSiteHalf L)
        (sitePlaqSum s (0 + midSiteHalf L))
      have heq : (fun U ↦ sitePlaqSum s (0 + midSiteHalf L) (shiftConfig (midSiteHalf L) U)) =
          sitePlaqSum s 0 := by funext U; exact sitePlaqSum_shiftConfig s 0 (midSiteHalf L) U
      rw [heq, zero_add] at h
      exact h.symm
    have hsh_f : ymExpect4D G s β (boxFull4D L) (sitePlaqSum s (midSiteFull L)) =
        ymExpect4D G s β (boxFull4D L) (sitePlaqSum s 0) := by
      have h := ymExpect4D_shiftConfig (G := G) s β (midSiteFull L)
        (sitePlaqSum s (0 + midSiteFull L))
      have heq : (fun V ↦ sitePlaqSum s (0 + midSiteFull L) (shiftConfig (midSiteFull L) V)) =
          sitePlaqSum s 0 := by funext V; exact sitePlaqSum_shiftConfig s 0 (midSiteFull L) V
      rw [heq, zero_add] at h
      exact h.symm
    rw [hsh_h, hsh_f]
    unfold sitePlaqSum
    rw [ymExpect4D_sum hs β Finset.univ
        (fun pq (U : Link4D (boxHalf4D L) → G) ↦ s (plaquetteHolonomy4D U (0, pq)))
        (fun pq _ ↦ hs.comp (continuous_plaquetteHolonomy4D G (0, pq))),
      ymExpect4D_sum hs β Finset.univ
        (fun pq (U : Link4D (boxFull4D L) → G) ↦ s (plaquetteHolonomy4D U (0, pq)))
        (fun pq _ ↦ hs.comp (continuous_plaquetteHolonomy4D G (0, pq))),
      ← Finset.sum_sub_distrib]
  -- Step 3: Differentiability in τ and FTC + MVT
  let S₀ : ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)], (Link4D N → G) → ℝ :=
    fun N _ U ↦ β * ∑ p ∈ Finset.univ.filter (fun p : Plaquette4D N ↦ !isCutPlaq4D L p),
      s (plaquetteHolonomy4D U p)
  have hexp_eq : ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (τ : ℝ),
      (fun U : Link4D N → G ↦ Real.exp (S₀ N U + τ * cutSeamAction L s β U)) =
        cutOpenedBoltzmann4D (N := N) L s β τ := by
    intro N _ τ; funext U
    unfold cutOpenedBoltzmann4D cutMidSlabBoltzmann4D cutSeamAction
    dsimp only [S₀]
    congr 1
    rw [← mul_assoc, cutPlaquettes4D, Finset.sum_filter, Finset.sum_filter,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    unfold cutMidPlaqCoupling
    cases isCutPlaq4D L p <;> simp
  have hplaq_obs : ∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (p : Plaquette4D N),
      Measure.Obs (fun U : Link4D N → G ↦ s (plaquetteHolonomy4D U p)) b :=
    fun p ↦ ⟨(hs.comp (continuous_plaquetteHolonomy4D G p)).measurable, fun U ↦ hb _⟩
  have hS₀_obs : ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)], ∃ K₀, Measure.Obs (S₀ N) K₀ :=
    fun N _ ↦ ⟨_, obs_smul β (obs_finset_sum _ fun p _ ↦ hplaq_obs p)⟩
  have hR_obs : ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)],
      ∃ KR, Measure.Obs (cutSeamAction (N := N) (G := G) L s β) KR :=
    fun N _ ↦ ⟨_, obs_smul β (obs_finset_sum _ fun p _ ↦ hplaq_obs p)⟩
  obtain ⟨K₀h, hS₀h⟩ := hS₀_obs (boxHalf4D L)
  obtain ⟨K₀f, hS₀f⟩ := hS₀_obs (boxFull4D L)
  obtain ⟨KRh, hRh⟩ := hR_obs (boxHalf4D L)
  obtain ⟨KRf, hRf⟩ := hR_obs (boxFull4D L)
  let Φ_diff : ℝ → ℝ := fun τ ↦
    Measure.gibbs (probHaar G) (cutOpenedBoltzmann4D (N := boxHalf4D L) L s β τ)
        (sitePlaqSum s (midSiteHalf L)) -
      Measure.gibbs (probHaar G) (cutOpenedBoltzmann4D (N := boxFull4D L) L s β τ)
        (sitePlaqSum s (midSiteFull L))
  let Φ_deriv : ℝ → ℝ := fun τ ↦
    gibbsCov (probHaar G) (cutOpenedBoltzmann4D (N := boxHalf4D L) L s β τ)
        (sitePlaqSum s (midSiteHalf L)) (cutSeamAction L s β) -
      gibbsCov (probHaar G) (cutOpenedBoltzmann4D (N := boxFull4D L) L s β τ)
        (sitePlaqSum s (midSiteFull L)) (cutSeamAction L s β)
  have hΦ_hasDeriv : ∀ τ : ℝ, HasDerivAt Φ_diff (Φ_deriv τ) τ := by
    intro τ
    have hdh := cgba_hasDerivAt_gibbs_exp_tilt (probHaar G) hS₀h hRh
      (hsite_obs (boxHalf4D L) (midSiteHalf L)) τ
    have hdf := cgba_hasDerivAt_gibbs_exp_tilt (probHaar G) hS₀f hRf
      (hsite_obs (boxFull4D L) (midSiteFull L)) τ
    simp_rw [hexp_eq] at hdh hdf
    exact hdh.sub hdf
  have hcov_cont : ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
      {F R : (Link4D N → G) → ℝ} {KF KR : ℝ},
      Measure.Obs F KF → Measure.Obs R KR →
      Continuous (fun τ : ℝ ↦
        gibbsCov (probHaar G) (cutOpenedBoltzmann4D (N := N) L s β τ) F R) := by
    intro N _ F R KF KR hF hR
    obtain ⟨K₀, hS₀N⟩ := hS₀_obs N
    obtain ⟨KR', hRN⟩ := hR_obs N
    have hcont_g : ∀ {H : (Link4D N → G) → ℝ} {KH : ℝ}, Measure.Obs H KH →
        Continuous (fun τ : ℝ ↦
          Measure.gibbs (probHaar G) (cutOpenedBoltzmann4D (N := N) L s β τ) H) := by
      intro H KH hH
      refine continuous_iff_continuousAt.mpr fun τ ↦ ?_
      have hd := cgba_hasDerivAt_gibbs_exp_tilt (probHaar G) hS₀N hRN hH τ
      simp_rw [hexp_eq] at hd
      exact hd.continuousAt
    have heq_cov : (fun τ : ℝ ↦
        gibbsCov (probHaar G) (cutOpenedBoltzmann4D (N := N) L s β τ) F R) =
        fun τ ↦ Measure.gibbs (probHaar G) (cutOpenedBoltzmann4D (N := N) L s β τ)
            (fun U ↦ F U * R U) -
          Measure.gibbs (probHaar G) (cutOpenedBoltzmann4D (N := N) L s β τ) F *
            Measure.gibbs (probHaar G) (cutOpenedBoltzmann4D (N := N) L s β τ) R := by
      funext τ
      obtain ⟨mW, MW, hWτ⟩ := cgba_cutOpened_weight (N := N) L hs hb β τ
      unfold gibbsCov
      set μF := Measure.gibbs (probHaar G) (cutOpenedBoltzmann4D (N := N) L s β τ) F
      set μR := Measure.gibbs (probHaar G) (cutOpenedBoltzmann4D (N := N) L s β τ) R
      have hpt : (fun U ↦ (F U - μF) * (R U - μR)) =
          fun U ↦ F U * R U + (-μF * R U + (-μR * F U + μF * μR)) := by funext U; ring
      rw [hpt,
        gibbs_add hWτ (obs_mul hF hR)
          (obs_add (obs_smul (-μF) hR) (obs_add (obs_smul (-μR) hF) (obs_const (μF * μR)))),
        gibbs_add hWτ (obs_smul (-μF) hR) (obs_add (obs_smul (-μR) hF) (obs_const (μF * μR))),
        gibbs_add hWτ (obs_smul (-μR) hF) (obs_const (μF * μR)),
        gibbs_smul, gibbs_smul, gibbs_const (probHaar G) hWτ (μF * μR)]
      ring
    rw [heq_cov]
    exact (hcont_g (obs_mul hF hR)).sub ((hcont_g hF).mul (hcont_g hR))
  have hΦ'_cont : Continuous Φ_deriv :=
    (hcov_cont (boxHalf4D L) (hsite_obs _ _) hRh).sub
      (hcov_cont (boxFull4D L) (hsite_obs _ _) hRf)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun τ _ ↦ hΦ_hasDeriv τ) (hΦ'_cont.intervalIntegrable 0 1)
  have hΦ0 : Φ_diff 0 = 0 := sub_eq_zero.mpr hzero_eq
  have hΦ1 : Φ_diff 1 = localShift s β L := hone_eq
  have hint_ls : localShift s β L = ∫ τ in (0 : ℝ)..1, Φ_deriv τ := by
    rw [hftc, hΦ1, hΦ0, sub_zero]
  obtain ⟨τ_star, hτ_mem, hmvt⟩ := exists_hasDerivAt_eq_slope Φ_diff Φ_deriv zero_lt_one
    (fun τ _ ↦ (hΦ_hasDeriv τ).continuousAt.continuousWithinAt)
    (fun τ _ ↦ hΦ_hasDeriv τ)
  simp only [hΦ1, hΦ0, sub_zero, div_one] at hmvt
  refine ⟨hzero_eq, hint_ls, ?_, ⟨τ_star, hτ_mem, ?_⟩, ?_, ?_⟩
  · rw [defectSlope_eq_localShift hs β L, hint_ls]
  · rw [defectSlope_eq_localShift hs β L, ← hmvt]
  · intro p hp
    obtain ⟨hmod, _⟩ := of_decide_eq_true (Finset.mem_filter.mp hp).2
    have hp_lt : (p.1 0).val < L := ZMod.val_lt (p.1 0)
    have hp_eq : (p.1 0).val = L - 1 := by rw [Nat.mod_eq_of_lt hp_lt] at hmod; exact hmod
    rw [midSiteHalf_val_zero L hL2, hp_eq]
    unfold torusTimeDist Nat.dist
    omega
  · intro q hq
    obtain ⟨hmod, _⟩ := of_decide_eq_true (Finset.mem_filter.mp hq).2
    have hq_lt : (q.1 0).val < 2 * L := ZMod.val_lt (q.1 0)
    rw [midSiteFull_val_zero L hL2]
    unfold torusTimeDist Nat.dist
    rcases Nat.lt_or_ge (q.1 0).val L with hltL | hgeL
    · rw [Nat.mod_eq_of_lt hltL] at hmod
      omega
    · have hsub_lt : (q.1 0).val - L < L := by omega
      rw [Nat.mod_eq_sub_mod hgeL, Nat.mod_eq_of_lt hsub_lt] at hmod
      omega

/-! ## Section 2 (`CGBA2`): `192 * C_wrap / β` Band-Slope Bound & Geometric `lastColdOf` Growth -/

private lemma cgba_card_cutPlaquettes_half_le (L : ℕ) [NeZero L] :
    (cutPlaquettes4D (boxHalf4D L) L).card ≤ 24 * L ^ 3 := by
  let f : (∀ i : Fin 3, ZMod (boxHalf4D L i.succ)) × Fin 3 →
      Plaquette4D (boxHalf4D L) := fun q ↦
    (Fin.cases (((L - 1 : ℕ) : ZMod (boxHalf4D L 0))) (fun i ↦ q.1 i),
      ⟨(0, q.2.succ), Fin.succ_pos q.2⟩)
  have hsub : cutPlaquettes4D (boxHalf4D L) L ⊆ Finset.univ.image f := by
    intro p hp
    obtain ⟨hmod, hp0⟩ := of_decide_eq_true (Finset.mem_filter.mp hp).2
    have hy_lt : (p.1 0).val < L := ZMod.val_lt (p.1 0)
    have hy_eq : (p.1 0).val = L - 1 := by rw [Nat.mod_eq_of_lt hy_lt] at hmod; exact hmod
    have hp2_ne : p.2.1.2 ≠ 0 := by have := p.2.2; omega
    obtain ⟨j, hj⟩ := Fin.exists_succ_eq.mpr hp2_ne
    refine Finset.mem_image.mpr ⟨(fun i ↦ p.1 i.succ, j), Finset.mem_univ _, ?_⟩
    refine Prod.ext ?_ (Subtype.ext (Prod.ext hp0.symm hj))
    funext ρ; refine Fin.cases ?_ (fun _ ↦ rfl) ρ
    change (((L - 1 : ℕ) : ZMod (boxHalf4D L 0))) = p.1 0
    rw [← hy_eq, ZMod.natCast_zmod_val]
  calc (cutPlaquettes4D (boxHalf4D L) L).card
      ≤ (Finset.univ.image f).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset ((∀ i : Fin 3, ZMod (boxHalf4D L i.succ)) × Fin 3)).card :=
        Finset.card_image_le
    _ = 24 * L ^ 3 := by
        rw [Finset.card_univ, Fintype.card_prod, Fintype.card_pi, Fin.prod_univ_three,
          ZMod.card, ZMod.card, ZMod.card, Fintype.card_fin]
        dsimp [boxHalf4D]; ring

private lemma cgba_card_cutPlaquettes_full_le (L : ℕ) [NeZero L] :
    (cutPlaquettes4D (boxFull4D L) L).card ≤ 48 * L ^ 3 := by
  let sp : Plaquette4D (boxHalf4D L) ⊕ Plaquette4D (boxHalf4D L) ≃ Plaquette4D (boxFull4D L) :=
    (Equiv.sumProdDistrib (Site4D (boxHalf4D L)) (Site4D (boxHalf4D L))
      { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }).symm.trans
      ((splitSiteEquiv L).prodCongr (Equiv.refl _))
  have hc0 : ∀ p : Plaquette4D (boxHalf4D L),
      isCutPlaq4D L (sp (Sum.inl p)) = isCutPlaq4D L p := by
    intro p
    change isCutPlaq4D L (embedSite0 L p.1, p.2) = isCutPlaq4D L p
    unfold isCutPlaq4D; dsimp only; rw [embedSite0_val_zero]
  have hc1 : ∀ p : Plaquette4D (boxHalf4D L),
      isCutPlaq4D L (sp (Sum.inr p)) = isCutPlaq4D L p := by
    intro p
    change isCutPlaq4D L (embedSite1 L p.1, p.2) = isCutPlaq4D L p
    unfold isCutPlaq4D; dsimp only; rw [embedSite1_val_zero, Nat.add_mod_right]
  have himg : cutPlaquettes4D (boxFull4D L) L =
      (cutPlaquettes4D (boxHalf4D L) L).map
        ⟨fun p ↦ sp (Sum.inl p), fun a b h ↦ Sum.inl.inj (sp.injective h)⟩ ∪
      (cutPlaquettes4D (boxHalf4D L) L).map
        ⟨fun p ↦ sp (Sum.inr p), fun a b h ↦ Sum.inr.inj (sp.injective h)⟩ := by
    ext q
    simp only [cutPlaquettes4D, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_map]
    constructor
    · intro hq
      obtain ⟨s_pl, rfl⟩ := sp.surjective q
      rcases s_pl with p | p
      · left; refine ⟨p, ?_, rfl⟩; rwa [hc0 p] at hq
      · right; refine ⟨p, ?_, rfl⟩; rwa [hc1 p] at hq
    · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
      · change isCutPlaq4D L (sp (Sum.inl p)) = true; rwa [hc0 p]
      · change isCutPlaq4D L (sp (Sum.inr p)) = true; rwa [hc1 p]
  rw [himg]
  have hc := cgba_card_cutPlaquettes_half_le L
  have hu := Finset.card_union_le
    ((cutPlaquettes4D (boxHalf4D L) L).map
      ⟨fun p ↦ sp (Sum.inl p), fun a b h ↦ Sum.inl.inj (sp.injective h)⟩)
    ((cutPlaquettes4D (boxHalf4D L) L).map
      ⟨fun p ↦ sp (Sum.inr p), fun a b h ↦ Sum.inr.inj (sp.injective h)⟩)
  rw [Finset.card_map, Finset.card_map] at hu
  omega

/-- **`CGBA2a` (`defectSlope_le_inv_beta_of_wrapShift_and_cutSeam_integral`).**
    **Quantitative `O(1 / β)` Band-Slope Cancellation (`L^4` Eliminated):**
    1. **Per-plane wrap shift (`192 * C_wrap / β`):** If `0 < β`, `[NeZero L]`, and around any bulk
       profile `c_bulk pq`, each plane expectation on `boxHalf4D L` and `boxFull4D L` deviates by
       `≤ C_wrap / (β * (L : ℝ) ^ 4)`, then `|localShift s β L| ≤ 12 * C_wrap / (β * (L : ℝ) ^ 4)`
       and `|defectSlope s β L| ≤ 192 * C_wrap / β` (`16 * 6 * 2 = 192`).
    2. **Signed `τ ∈ [0, 1]` Cut-Seam Integral Bound (`§9BZ.2`, zero `L^3` union loss):** If
       `4 ≤ L`, `0 < β`, and the signed `τ`-integrated midpoint-to-cut covariance difference is
       bounded by `C_signed / (β ^ 2 * (L : ℝ) ^ 4)` (after factoring out `β` from
       `cutSeamAction`), then `|defectSlope s β L| ≤ 16 * C_signed / β`.
    3. **Plaquette-wise `τ ∈ [0, 1]` Cut-Seam Integral Bound (`1152 * C_seam / β`):** If `4 ≤ L`,
       `0 < β`, and each `p ∈ cutPlaquettes4D` satisfies
       `|∫ τ in (0 : ℝ)..1, gibbsCov ... (sitePlaqSum) (plaq p)| ≤ C_seam / (β ^ 2 * (L : ℝ) ^ 7)`
       (matching `ASGK2b`'s `1 / (β^2 * L^7)` electric-toron integral), then
       `|localShift s β L| ≤ 72 * C_seam / (β * (L : ℝ) ^ 4)` and
       `|defectSlope s β L| ≤ 1152 * C_seam / β`. -/
theorem defectSlope_le_inv_beta_of_wrapShift_and_cutSeam_integral
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) {b : ℝ} (hb : ∀ g, |s g| ≤ b)
    {β : ℝ} (hβ : 0 < β) (L : ℕ) [NeZero L] :
    (∀ {C_wrap : ℝ} (c_bulk : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } → ℝ),
      (∀ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
        |ymExpect4D G s β (boxHalf4D L)
            (fun U ↦ s (plaquetteHolonomy4D U ((0 : Site4D (boxHalf4D L)), pq))) - c_bulk pq| ≤
          C_wrap / (β * (L : ℝ) ^ 4)) →
      (∀ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
        |ymExpect4D G s β (boxFull4D L)
            (fun U ↦ s (plaquetteHolonomy4D U ((0 : Site4D (boxFull4D L)), pq))) - c_bulk pq| ≤
          C_wrap / (β * (L : ℝ) ^ 4)) →
      |localShift s β L| ≤ 12 * C_wrap / (β * (L : ℝ) ^ 4) ∧
      |defectSlope s β L| ≤ 192 * C_wrap / β) ∧
    (4 ≤ L → ∀ {C_signed : ℝ},
      |∫ τ in (0 : ℝ)..1,
        (gibbsCov (probHaar G) (cutOpenedBoltzmann4D (N := boxHalf4D L) L s β τ)
            (sitePlaqSum s (midSiteHalf L)) (cutSeamAction L s β) -
          gibbsCov (probHaar G) (cutOpenedBoltzmann4D (N := boxFull4D L) L s β τ)
            (sitePlaqSum s (midSiteFull L)) (cutSeamAction L s β))| ≤
        C_signed / (β * (L : ℝ) ^ 4) →
      |defectSlope s β L| ≤ 16 * C_signed / β) ∧
    (4 ≤ L → ∀ {C_seam : ℝ}, 0 ≤ C_seam →
      (∀ p ∈ cutPlaquettes4D (boxHalf4D L) L,
        |∫ τ in (0 : ℝ)..1,
          gibbsCov (probHaar G) (cutOpenedBoltzmann4D (N := boxHalf4D L) L s β τ)
            (sitePlaqSum s (midSiteHalf L)) (fun U ↦ s (plaquetteHolonomy4D U p))| ≤
          C_seam / (β ^ 2 * (L : ℝ) ^ 7)) →
      (∀ q ∈ cutPlaquettes4D (boxFull4D L) L,
        |∫ τ in (0 : ℝ)..1,
          gibbsCov (probHaar G) (cutOpenedBoltzmann4D (N := boxFull4D L) L s β τ)
            (sitePlaqSum s (midSiteFull L)) (fun V ↦ s (plaquetteHolonomy4D V q))| ≤
          C_seam / (β ^ 2 * (L : ℝ) ^ 7)) →
      |localShift s β L| ≤ 72 * C_seam / (β * (L : ℝ) ^ 4) ∧
      |defectSlope s β L| ≤ 1152 * C_seam / β) := by
  have hL_pos : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hL_r : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
  have hL4_pos : (0 : ℝ) < (L : ℝ) ^ 4 := pow_pos hL_r 4
  refine ⟨fun {C_wrap} c_bulk hh hf ↦ ?_, fun hL4 {C_signed} hsig ↦ ?_,
    fun hL4 {C_seam} hC_nn hph hpf ↦ ?_⟩
  · have hcancel : localShift s β L =
        ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
          ((ymExpect4D G s β (boxHalf4D L)
              (fun U ↦ s (plaquetteHolonomy4D U (0, pq))) - c_bulk pq) -
           (ymExpect4D G s β (boxFull4D L)
              (fun U ↦ s (plaquetteHolonomy4D U (0, pq))) - c_bulk pq)) := by
      rw [localShift_of_pos s β hL_pos]
      refine Finset.sum_congr rfl fun pq _ ↦ ?_; ring
    have hls_le : |localShift s β L| ≤ 12 * C_wrap / (β * (L : ℝ) ^ 4) := by
      rw [hcancel]
      have hterm : ∀ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
          |(ymExpect4D G s β (boxHalf4D L)
              (fun U ↦ s (plaquetteHolonomy4D U (0, pq))) - c_bulk pq) -
           (ymExpect4D G s β (boxFull4D L)
              (fun U ↦ s (plaquetteHolonomy4D U (0, pq))) - c_bulk pq)| ≤
            2 * (C_wrap / (β * (L : ℝ) ^ 4)) := fun pq ↦ by
        have h1 := abs_sub
          (ymExpect4D G s β (boxHalf4D L)
            (fun U ↦ s (plaquetteHolonomy4D U (0, pq))) - c_bulk pq)
          (ymExpect4D G s β (boxFull4D L)
            (fun U ↦ s (plaquetteHolonomy4D U (0, pq))) - c_bulk pq)
        linarith [hh pq, hf pq]
      have hc6 : Fintype.card { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } = 6 := by decide
      calc |∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, _|
          ≤ ∑ pq, |(ymExpect4D G s β (boxHalf4D L)
                (fun U ↦ s (plaquetteHolonomy4D U (0, pq))) - c_bulk pq) -
              (ymExpect4D G s β (boxFull4D L)
                (fun U ↦ s (plaquetteHolonomy4D U (0, pq))) - c_bulk pq)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
              (2 * (C_wrap / (β * (L : ℝ) ^ 4))) := Finset.sum_le_sum fun pq _ ↦ hterm pq
        _ = 12 * C_wrap / (β * (L : ℝ) ^ 4) := by
            rw [Finset.sum_const, Finset.card_univ, hc6, nsmul_eq_mul]; ring
    refine ⟨hls_le, ?_⟩
    rw [defectSlope_eq_localShift hs β L, abs_mul,
      abs_of_pos (by positivity : 0 < 16 * (L : ℝ) ^ 4)]
    calc 16 * (L : ℝ) ^ 4 * |localShift s β L|
        ≤ 16 * (L : ℝ) ^ 4 * (12 * C_wrap / (β * (L : ℝ) ^ 4)) :=
          mul_le_mul_of_nonneg_left hls_le (by positivity)
      _ = 192 * C_wrap / β := by field_simp [hβ.ne', hL4_pos.ne']; ring
  · have hduh := (localShift_and_defectSlope_eq_midSite_cutSeam_duhamel hL4 hs hb β).2.2.1
    rw [hduh, abs_mul, abs_of_pos (by positivity : 0 < 16 * (L : ℝ) ^ 4)]
    calc 16 * (L : ℝ) ^ 4 * |∫ τ in (0 : ℝ)..1, _|
        ≤ 16 * (L : ℝ) ^ 4 * (C_signed / (β * (L : ℝ) ^ 4)) :=
          mul_le_mul_of_nonneg_left hsig (by positivity)
      _ = 16 * C_signed / β := by field_simp [hβ.ne', hL4_pos.ne']
  · have hduh := (localShift_and_defectSlope_eq_midSite_cutSeam_duhamel hL4 hs hb β).2.1
    have hcov_lin : ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (x : Site4D N) (τ : ℝ),
        gibbsCov (probHaar G) (cutOpenedBoltzmann4D (N := N) L s β τ)
          (sitePlaqSum s x) (cutSeamAction L s β) =
          β * ∑ p ∈ cutPlaquettes4D N L,
            gibbsCov (probHaar G) (cutOpenedBoltzmann4D (N := N) L s β τ)
              (sitePlaqSum s x) (fun U ↦ s (plaquetteHolonomy4D U p)) := by
      intro N _ x τ
      obtain ⟨mW, MW, hWτ⟩ := cgba_cutOpened_weight (N := N) L hs hb β τ
      have hF : Measure.Obs (sitePlaqSum (G := G) s x) (6 * (|b| + 1)) := by
        refine ⟨(continuous_sitePlaqSum hs x).measurable, fun U ↦ ?_⟩
        unfold sitePlaqSum
        have hc6 : Fintype.card { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } = 6 := by decide
        calc |∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, s (plaquetteHolonomy4D U (x, pq))|
            ≤ ∑ pq, |s (plaquetteHolonomy4D U (x, pq))| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, (|b| + 1) :=
              Finset.sum_le_sum fun _ _ ↦ (hb _).trans (by linarith [le_abs_self b])
          _ = 6 * (|b| + 1) := by rw [Finset.sum_const, Finset.card_univ, hc6, nsmul_eq_mul]; ring
      have hp_obs : ∀ p : Plaquette4D N,
          Measure.Obs (fun U : Link4D N → G ↦ s (plaquetteHolonomy4D U p)) b :=
        fun p ↦ ⟨(hs.comp (continuous_plaquetteHolonomy4D G p)).measurable, fun U ↦ hb _⟩
      unfold gibbsCov cutSeamAction
      set μF := Measure.gibbs (probHaar G) (cutOpenedBoltzmann4D (N := N) L s β τ) (sitePlaqSum s x)
      have hR_sum := gibbs_finset_sum (μ := probHaar G) (cutPlaquettes4D N L) hWτ
        (F := fun p U ↦ s (plaquetteHolonomy4D U p)) (fun p _ ↦ hp_obs p)
      rw [gibbs_smul]
      have hpt : (fun U : Link4D N → G ↦
          (sitePlaqSum s x U - μF) *
            (β * (∑ p ∈ cutPlaquettes4D N L, s (plaquetteHolonomy4D U p)) -
              β * Measure.gibbs (probHaar G) (cutOpenedBoltzmann4D (N := N) L s β τ)
                (fun U' ↦ ∑ p ∈ cutPlaquettes4D N L, s (plaquetteHolonomy4D U' p)))) =
          fun U ↦ β * ∑ p ∈ cutPlaquettes4D N L,
            (sitePlaqSum s x U - μF) *
              (s (plaquetteHolonomy4D U p) -
                Measure.gibbs (probHaar G) (cutOpenedBoltzmann4D (N := N) L s β τ)
                  (fun U' ↦ s (plaquetteHolonomy4D U' p))) := by
        funext U
        rw [hR_sum, ← mul_sub, ← mul_left_comm, ← Finset.sum_sub_distrib, Finset.mul_sum]
      rw [hpt, gibbs_smul, gibbs_finset_sum (μ := probHaar G) (cutPlaquettes4D N L) hWτ (fun p _ ↦
        obs_mul (obs_sub hF (obs_const μF))
          (obs_sub (hp_obs p) (obs_const _)))]
    have hcov_int_N : ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (x : Site4D N)
        (p : Plaquette4D N),
        IntervalIntegrable (fun τ : ℝ ↦
          gibbsCov (probHaar G) (cutOpenedBoltzmann4D (N := N) L s β τ)
            (sitePlaqSum s x) (fun U ↦ s (plaquetteHolonomy4D U p))) volume 0 1 := by
      intro N _ x p
      have hS₀N : ∃ K₀, Measure.Obs
          (fun U : Link4D N → G ↦
            β * ∑ q ∈ Finset.univ.filter (fun q : Plaquette4D N ↦ !isCutPlaq4D L q),
              s (plaquetteHolonomy4D U q)) K₀ :=
        ⟨_, obs_smul β (obs_finset_sum _ fun q _ ↦
          ⟨(hs.comp (continuous_plaquetteHolonomy4D G q)).measurable, fun _ ↦ hb _⟩)⟩
      have hRN : ∃ KR, Measure.Obs (cutSeamAction (N := N) (G := G) L s β) KR :=
        ⟨_, obs_smul β (obs_finset_sum _ fun q _ ↦
          ⟨(hs.comp (continuous_plaquetteHolonomy4D G q)).measurable, fun _ ↦ hb _⟩)⟩
      obtain ⟨K₀, h0N⟩ := hS₀N
      obtain ⟨KR, h1N⟩ := hRN
      have hexp_N : ∀ τ : ℝ,
          (fun U : Link4D N → G ↦ Real.exp ((β * ∑ q ∈ Finset.univ.filter
            (fun q : Plaquette4D N ↦ !isCutPlaq4D L q), s (plaquetteHolonomy4D U q)) +
            τ * cutSeamAction L s β U)) = cutOpenedBoltzmann4D (N := N) L s β τ := by
        intro τ; funext U
        unfold cutOpenedBoltzmann4D cutMidSlabBoltzmann4D cutSeamAction
        congr 1; rw [← mul_assoc, cutPlaquettes4D, Finset.sum_filter, Finset.sum_filter,
          Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        unfold cutMidPlaqCoupling; cases isCutPlaq4D L q <;> simp
      have hcont_g : ∀ {H : (Link4D N → G) → ℝ} {KH : ℝ}, Measure.Obs H KH →
          Continuous (fun τ : ℝ ↦
            Measure.gibbs (probHaar G) (cutOpenedBoltzmann4D (N := N) L s β τ) H) := by
        intro H KH hH
        refine continuous_iff_continuousAt.mpr fun τ ↦ ?_
        have hd := cgba_hasDerivAt_gibbs_exp_tilt (probHaar G) h0N h1N hH τ
        simp_rw [hexp_N] at hd; exact hd.continuousAt
      have hF : Measure.Obs (sitePlaqSum (G := G) s x) (6 * (|b| + 1)) := by
        refine ⟨(continuous_sitePlaqSum hs x).measurable, fun U ↦ ?_⟩
        unfold sitePlaqSum
        have hc6 : Fintype.card { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } = 6 := by decide
        calc |∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, s (plaquetteHolonomy4D U (x, pq))|
            ≤ ∑ pq, |s (plaquetteHolonomy4D U (x, pq))| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, (|b| + 1) :=
              Finset.sum_le_sum fun _ _ ↦ (hb _).trans (by linarith [le_abs_self b])
          _ = 6 * (|b| + 1) := by rw [Finset.sum_const, Finset.card_univ, hc6, nsmul_eq_mul]; ring
      have hP : Measure.Obs (fun U : Link4D N → G ↦ s (plaquetteHolonomy4D U p)) b :=
        ⟨(hs.comp (continuous_plaquetteHolonomy4D G p)).measurable, fun _ ↦ hb _⟩
      have heq_c : (fun τ : ℝ ↦ gibbsCov (probHaar G) (cutOpenedBoltzmann4D (N := N) L s β τ)
          (sitePlaqSum s x) (fun U ↦ s (plaquetteHolonomy4D U p))) =
          fun τ ↦ Measure.gibbs (probHaar G) (cutOpenedBoltzmann4D (N := N) L s β τ)
              (fun U ↦ sitePlaqSum s x U * s (plaquetteHolonomy4D U p)) -
            Measure.gibbs (probHaar G) (cutOpenedBoltzmann4D (N := N) L s β τ) (sitePlaqSum s x) *
              Measure.gibbs (probHaar G) (cutOpenedBoltzmann4D (N := N) L s β τ)
                (fun U ↦ s (plaquetteHolonomy4D U p)) := by
        funext τ
        obtain ⟨mW, MW, hWτ⟩ := cgba_cutOpened_weight (N := N) L hs hb β τ
        unfold gibbsCov
        set μF := Measure.gibbs (probHaar G) (cutOpenedBoltzmann4D (N := N) L s β τ)
          (sitePlaqSum s x)
        set μP := Measure.gibbs (probHaar G) (cutOpenedBoltzmann4D (N := N) L s β τ)
          (fun U ↦ s (plaquetteHolonomy4D U p))
        have hpt : (fun U ↦ (sitePlaqSum s x U - μF) * (s (plaquetteHolonomy4D U p) - μP)) =
            fun U ↦ sitePlaqSum s x U * s (plaquetteHolonomy4D U p) +
              (-μF * s (plaquetteHolonomy4D U p) + (-μP * sitePlaqSum s x U + μF * μP)) := by
          funext U; ring
        rw [hpt,
          gibbs_add hWτ (obs_mul hF hP)
            (obs_add (obs_smul (-μF) hP) (obs_add (obs_smul (-μP) hF) (obs_const (μF * μP)))),
          gibbs_add hWτ (obs_smul (-μF) hP) (obs_add (obs_smul (-μP) hF) (obs_const (μF * μP))),
          gibbs_add hWτ (obs_smul (-μP) hF) (obs_const (μF * μP)),
          gibbs_smul, gibbs_smul, gibbs_const (probHaar G) hWτ (μF * μP)]
        ring
      rw [heq_c]
      exact ((hcont_g (obs_mul hF hP)).sub ((hcont_g hF).mul (hcont_g hP))).intervalIntegrable 0 1
    have hint_h_ii : IntervalIntegrable (fun τ : ℝ ↦
        β * ∑ p ∈ cutPlaquettes4D (boxHalf4D L) L,
          gibbsCov (probHaar G) (cutOpenedBoltzmann4D (N := boxHalf4D L) L s β τ)
            (sitePlaqSum s (midSiteHalf L)) (fun U ↦ s (plaquetteHolonomy4D U p))) volume 0 1 := by
      have hs_ii := IntervalIntegrable.sum (cutPlaquettes4D (boxHalf4D L) L)
        fun p _ ↦ hcov_int_N (boxHalf4D L) (midSiteHalf L) p
      have hpt : (∑ p ∈ cutPlaquettes4D (boxHalf4D L) L, fun τ : ℝ ↦
          gibbsCov (probHaar G) (cutOpenedBoltzmann4D (N := boxHalf4D L) L s β τ)
            (sitePlaqSum s (midSiteHalf L)) (fun U ↦ s (plaquetteHolonomy4D U p))) =
          fun τ : ℝ ↦ ∑ p ∈ cutPlaquettes4D (boxHalf4D L) L,
            gibbsCov (probHaar G) (cutOpenedBoltzmann4D (N := boxHalf4D L) L s β τ)
              (sitePlaqSum s (midSiteHalf L)) (fun U ↦ s (plaquetteHolonomy4D U p)) :=
        funext fun τ ↦ Finset.sum_apply τ _ _
      rw [hpt] at hs_ii
      exact hs_ii.const_mul β
    have hint_f_ii : IntervalIntegrable (fun τ : ℝ ↦
        β * ∑ q ∈ cutPlaquettes4D (boxFull4D L) L,
          gibbsCov (probHaar G) (cutOpenedBoltzmann4D (N := boxFull4D L) L s β τ)
            (sitePlaqSum s (midSiteFull L)) (fun V ↦ s (plaquetteHolonomy4D V q))) volume 0 1 := by
      have hs_ii := IntervalIntegrable.sum (cutPlaquettes4D (boxFull4D L) L)
        fun q _ ↦ hcov_int_N (boxFull4D L) (midSiteFull L) q
      have hpt : (∑ q ∈ cutPlaquettes4D (boxFull4D L) L, fun τ : ℝ ↦
          gibbsCov (probHaar G) (cutOpenedBoltzmann4D (N := boxFull4D L) L s β τ)
            (sitePlaqSum s (midSiteFull L)) (fun V ↦ s (plaquetteHolonomy4D V q))) =
          fun τ : ℝ ↦ ∑ q ∈ cutPlaquettes4D (boxFull4D L) L,
            gibbsCov (probHaar G) (cutOpenedBoltzmann4D (N := boxFull4D L) L s β τ)
              (sitePlaqSum s (midSiteFull L)) (fun V ↦ s (plaquetteHolonomy4D V q)) :=
        funext fun τ ↦ Finset.sum_apply τ _ _
      rw [hpt] at hs_ii
      exact hs_ii.const_mul β
    simp_rw [hcov_lin] at hduh
    rw [intervalIntegral.integral_sub hint_h_ii hint_f_ii,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum (fun p _ ↦ hcov_int_N _ _ p),
      intervalIntegral.integral_finsetSum (fun q _ ↦ hcov_int_N _ _ q)] at hduh
    have hcard_h : ((cutPlaquettes4D (boxHalf4D L) L).card : ℝ) ≤ 24 * (L : ℝ) ^ 3 := by
      exact_mod_cast cgba_card_cutPlaquettes_half_le L
    have hcard_f : ((cutPlaquettes4D (boxFull4D L) L).card : ℝ) ≤ 48 * (L : ℝ) ^ 3 := by
      exact_mod_cast cgba_card_cutPlaquettes_full_le L
    have hsum_h : |∑ p ∈ cutPlaquettes4D (boxHalf4D L) L,
        ∫ τ in (0 : ℝ)..1,
          gibbsCov (probHaar G) (cutOpenedBoltzmann4D (N := boxHalf4D L) L s β τ)
            (sitePlaqSum s (midSiteHalf L)) (fun U ↦ s (plaquetteHolonomy4D U p))| ≤
        24 * (L : ℝ) ^ 3 * (C_seam / (β ^ 2 * (L : ℝ) ^ 7)) := by
      calc |∑ p ∈ cutPlaquettes4D (boxHalf4D L) L, _|
          ≤ ∑ p ∈ cutPlaquettes4D (boxHalf4D L) L, |∫ τ in (0 : ℝ)..1, _| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p ∈ cutPlaquettes4D (boxHalf4D L) L, (C_seam / (β ^ 2 * (L : ℝ) ^ 7)) :=
            Finset.sum_le_sum hph
        _ = ((cutPlaquettes4D (boxHalf4D L) L).card : ℝ) * (C_seam / (β ^ 2 * (L : ℝ) ^ 7)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 24 * (L : ℝ) ^ 3 * (C_seam / (β ^ 2 * (L : ℝ) ^ 7)) :=
            mul_le_mul_of_nonneg_right hcard_h (by positivity)
    have hsum_f : |∑ q ∈ cutPlaquettes4D (boxFull4D L) L,
        ∫ τ in (0 : ℝ)..1,
          gibbsCov (probHaar G) (cutOpenedBoltzmann4D (N := boxFull4D L) L s β τ)
            (sitePlaqSum s (midSiteFull L)) (fun V ↦ s (plaquetteHolonomy4D V q))| ≤
        48 * (L : ℝ) ^ 3 * (C_seam / (β ^ 2 * (L : ℝ) ^ 7)) := by
      calc |∑ q ∈ cutPlaquettes4D (boxFull4D L) L, _|
          ≤ ∑ q ∈ cutPlaquettes4D (boxFull4D L) L, |∫ τ in (0 : ℝ)..1, _| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _q ∈ cutPlaquettes4D (boxFull4D L) L, (C_seam / (β ^ 2 * (L : ℝ) ^ 7)) :=
            Finset.sum_le_sum hpf
        _ = ((cutPlaquettes4D (boxFull4D L) L).card : ℝ) * (C_seam / (β ^ 2 * (L : ℝ) ^ 7)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 48 * (L : ℝ) ^ 3 * (C_seam / (β ^ 2 * (L : ℝ) ^ 7)) :=
            mul_le_mul_of_nonneg_right hcard_f (by positivity)
    have hls_le : |localShift s β L| ≤ 72 * C_seam / (β * (L : ℝ) ^ 4) := by
      rw [hduh, ← mul_sub, abs_mul, abs_of_pos hβ]
      have htri := abs_sub
        (∑ p ∈ cutPlaquettes4D (boxHalf4D L) L, ∫ τ in (0 : ℝ)..1,
          gibbsCov (probHaar G) (cutOpenedBoltzmann4D (N := boxHalf4D L) L s β τ)
            (sitePlaqSum s (midSiteHalf L)) (fun U ↦ s (plaquetteHolonomy4D U p)))
        (∑ q ∈ cutPlaquettes4D (boxFull4D L) L, ∫ τ in (0 : ℝ)..1,
          gibbsCov (probHaar G) (cutOpenedBoltzmann4D (N := boxFull4D L) L s β τ)
            (sitePlaqSum s (midSiteFull L)) (fun V ↦ s (plaquetteHolonomy4D V q)))
      calc β * |∑ p ∈ cutPlaquettes4D (boxHalf4D L) L, _ -
              ∑ q ∈ cutPlaquettes4D (boxFull4D L) L, _|
          ≤ β * (24 * (L : ℝ) ^ 3 * (C_seam / (β ^ 2 * (L : ℝ) ^ 7)) +
              48 * (L : ℝ) ^ 3 * (C_seam / (β ^ 2 * (L : ℝ) ^ 7))) :=
            mul_le_mul_of_nonneg_left (htri.trans (add_le_add hsum_h hsum_f)) hβ.le
        _ = 72 * C_seam / (β * (L : ℝ) ^ 4) := by
            field_simp [hβ.ne', hL_r.ne']; ring
    refine ⟨hls_le, ?_⟩
    rw [defectSlope_eq_localShift hs β L, abs_mul,
      abs_of_pos (by positivity : 0 < 16 * (L : ℝ) ^ 4)]
    calc 16 * (L : ℝ) ^ 4 * |localShift s β L|
        ≤ 16 * (L : ℝ) ^ 4 * (72 * C_seam / (β * (L : ℝ) ^ 4)) :=
          mul_le_mul_of_nonneg_left hls_le (by positivity)
      _ = 1152 * C_seam / β := by field_simp [hβ.ne', hL4_pos.ne']; ring

/-- **`CGBA2b` (`exponential_lastColdOf_growth_of_inv_beta_band_slope`).**
    **Geometric Doubling of `lastColdOf` under `C_band / β` Band Slope:** If `0 < M`, `0 < C_band`,
    and on the `[1 / 80, 1 / 75]` crossing band of `2 ^ k * M` (`lastColdOf ≤ β`,
    `swapDefect4D ≤ 1 / 75`), `defectSlope ≤ C_band / β`, then:
    1. `(1 + 1 / (1200 * C_band)) * lastColdOf G L₀ (2 ^ k * M) ≤
       lastColdOf G L₀ (2 * (2 ^ k * M))`,
    2. `(1 + 1 / (1200 * C_band)) ^ k * lastColdOf G L₀ M ≤ lastColdOf G L₀ (2 ^ k * M)`,
    3. `Tendsto (fun k ↦ lastColdOf G L₀ (2 ^ k * M)) atTop atTop` and `UnboundedCold`. -/
theorem exponential_lastColdOf_growth_of_inv_beta_band_slope
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L₀ : IsCompactConnectedSimpleLieGroup G)
    {M : ℕ} (hM : 0 < M) {C_band : ℝ} (hC : 0 < C_band)
    (hband : ∀ (k : ℕ) (β : ℝ),
      lastColdOf G L₀ (2 ^ k * M) ≤ β →
      swapDefect4D G L₀.carrier.wilsonPlaq β (2 ^ k * M) ≤ 1 / 75 →
      defectSlope L₀.carrier.wilsonPlaq β (2 ^ k * M) ≤ C_band / β) :
    (∀ k : ℕ, (1 + 1 / (1200 * C_band)) * lastColdOf G L₀ (2 ^ k * M) ≤
      lastColdOf G L₀ (2 * (2 ^ k * M))) ∧
    (∀ k : ℕ, (1 + 1 / (1200 * C_band)) ^ k * lastColdOf G L₀ M ≤
      lastColdOf G L₀ (2 ^ k * M)) ∧
    Tendsto (fun k : ℕ ↦ lastColdOf G L₀ (2 ^ k * M)) atTop atTop ∧
    UnboundedCold (swapDefect4D G L₀.carrier.wilsonPlaq) := by
  have hstep : ∀ k : ℕ, (1 + 1 / (1200 * C_band)) * lastColdOf G L₀ (2 ^ k * M) ≤
      lastColdOf G L₀ (2 * (2 ^ k * M)) := by
    intro k
    have hNk : 0 < 2 ^ k * M := Nat.mul_pos (pow_pos two_pos k) hM
    set b_k := lastColdOf G L₀ (2 ^ k * M)
    have hbk_pos : 0 < b_k := lastColdOf_pos G L₀ hNk
    have hK_pos : 0 < C_band / b_k := div_pos hC hbk_pos
    have hgain := lastColdOf_double_of_sublevel_slope G L₀ hNk hK_pos fun β hlo h75 ↦
      (hband k β hlo h75).trans (div_le_div_of_nonneg_left hC.le hbk_pos hlo)
    have halg : b_k + 1 / (1200 * (C_band / b_k)) = (1 + 1 / (1200 * C_band)) * b_k := by
      field_simp [hC.ne', hbk_pos.ne']
    linarith [hgain, halg]
  have hpow : ∀ k : ℕ, (1 + 1 / (1200 * C_band)) ^ k * lastColdOf G L₀ M ≤
      lastColdOf G L₀ (2 ^ k * M) := by
    intro k
    induction k with
    | zero => simp
    | succ j ih =>
      have heq_side : 2 ^ (j + 1) * M = 2 * (2 ^ j * M) := by ring
      rw [heq_side, pow_succ, mul_assoc]
      have hr_nn : 0 ≤ 1 + 1 / (1200 * C_band) := by positivity
      calc (1 + 1 / (1200 * C_band)) ^ j * ((1 + 1 / (1200 * C_band)) * lastColdOf G L₀ M)
          = (1 + 1 / (1200 * C_band)) *
              ((1 + 1 / (1200 * C_band)) ^ j * lastColdOf G L₀ M) := by ring
        _ ≤ (1 + 1 / (1200 * C_band)) * lastColdOf G L₀ (2 ^ j * M) :=
            mul_le_mul_of_nonneg_left ih hr_nn
        _ ≤ lastColdOf G L₀ (2 * (2 ^ j * M)) := hstep j
  have hb0_pos : 0 < lastColdOf G L₀ M := lastColdOf_pos G L₀ hM
  have hr_gt1 : 1 < 1 + 1 / (1200 * C_band) := by
    have hp : 0 < 1 / (1200 * C_band) := by positivity
    linarith
  have htend_geom : Tendsto (fun k : ℕ ↦ (1 + 1 / (1200 * C_band)) ^ k * lastColdOf G L₀ M)
      atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hr_gt1).atTop_mul_const hb0_pos
  have htend : Tendsto (fun k : ℕ ↦ lastColdOf G L₀ (2 ^ k * M)) atTop atTop :=
    tendsto_atTop_mono hpow htend_geom
  refine ⟨hstep, hpow, htend, fun B ↦ ?_⟩
  obtain ⟨k, hk⟩ := eventually_atTop.mp (tendsto_atTop.mp htend B)
  have hNk : 0 < 2 ^ k * M := Nat.mul_pos (pow_pos two_pos k) hM
  exact ⟨lastColdOf G L₀ (2 ^ k * M), hk k le_rfl, 2 ^ k * M, hNk, lastColdOf_mem G L₀ hNk⟩

/-! ## Section 3 (`CGBA3`): `FCCP4a` + `PCAG2` Band-Crossing Weld (`§9CE` & `§9CD.4` Immune) -/

/-- **`CGBA3a` (`unboundedCold_of_weakCoupling_band_wrapShift`).**
    **Weak-Coupling Band-Crossing Wrap-Shift Weld via `FCCP4a`:**
    1. Any cold seed `swapDefect4D G L₀.carrier.wilsonPlaq β₀ M₀ ≤ 1 / 80` (`0 ≤ β₀`, `0 < M₀`)
       anchors `β₀ ≤ lastColdOf G L₀ (2 ^ k * M₀)` across **every** dyadic step `k : ℕ`, and every
       `β` in the crossing band `lastColdOf G L₀ N ≤ β ∧ swapDefect4D ... β N ≤ 1 / 75` satisfies
       `β ≤ lastColdOf G L₀ (2 * N)` (`FCCP1a` — side `N` necessarily grows with `β`, immune to
       `§9CE` and `§9CD.4`).
    2. If **solely for `β ≥ β₀`** on the crossing band of `L_k = 2 ^ k * M₀`, there exists a bulk
       profile `c_bulk β` with plane wrap-shift `≤ C_wrap β * ψ k / (β * (L_k : ℝ) ^ 4)` where
       `C_wrap` is bounded on compact intervals `[β₀, B]`, `0 < ψ k`, and
       `Tendsto (fun n ↦ ∑ k ∈ Finset.range n, 1 / ψ k) atTop atTop`, then
       `UnboundedCold (swapDefect4D G L₀.carrier.wilsonPlaq)` holds. -/
theorem unboundedCold_of_weakCoupling_band_wrapShift
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L₀ : IsCompactConnectedSimpleLieGroup G)
    {β₀ : ℝ} {M₀ : ℕ} (hM₀ : 0 < M₀)
    (hseed : swapDefect4D G L₀.carrier.wilsonPlaq β₀ M₀ ≤ 1 / 80)
    {C_wrap : ℝ → ℝ}
    (hC_bdd : ∀ B : ℝ, β₀ ≤ B → ∃ c_B : ℝ, 0 < c_B ∧ ∀ β ∈ Set.Icc β₀ B, C_wrap β ≤ c_B)
    {ψ : ℕ → ℝ} (hψ_pos : ∀ k : ℕ, 0 < ψ k)
    (hψ_div : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, 1 / ψ k) atTop atTop)
    (hwrap_band : ∀ (k : ℕ) [NeZero (2 ^ k * M₀)] (β : ℝ),
      β₀ ≤ β →
      lastColdOf G L₀ (2 ^ k * M₀) ≤ β →
      swapDefect4D G L₀.carrier.wilsonPlaq β (2 ^ k * M₀) ≤ 1 / 75 →
      ∃ c_bulk : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } → ℝ,
        (∀ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
          |ymExpect4D G L₀.carrier.wilsonPlaq β (boxHalf4D (2 ^ k * M₀))
              (fun U ↦ L₀.carrier.wilsonPlaq
                (plaquetteHolonomy4D U ((0 : Site4D (boxHalf4D (2 ^ k * M₀))), pq))) -
            c_bulk pq| ≤
            (C_wrap β * ψ k) / (β * ((2 ^ k * M₀ : ℕ) : ℝ) ^ 4)) ∧
        (∀ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
          |ymExpect4D G L₀.carrier.wilsonPlaq β (boxFull4D (2 ^ k * M₀))
              (fun U ↦ L₀.carrier.wilsonPlaq
                (plaquetteHolonomy4D U ((0 : Site4D (boxFull4D (2 ^ k * M₀))), pq))) -
            c_bulk pq| ≤
            (C_wrap β * ψ k) / (β * ((2 ^ k * M₀ : ℕ) : ℝ) ^ 4))) :
    (∀ k : ℕ, β₀ ≤ lastColdOf G L₀ (2 ^ k * M₀)) ∧
    (∀ (N : ℕ), 0 < N → ∀ β : ℝ,
      swapDefect4D G L₀.carrier.wilsonPlaq β N ≤ 1 / 75 → β ≤ lastColdOf G L₀ (2 * N)) ∧
    UnboundedCold (swapDefect4D G L₀.carrier.wilsonPlaq) := by
  have hcold_all : ∀ k : ℕ, swapDefect4D G L₀.carrier.wilsonPlaq β₀ (2 ^ k * M₀) ≤ 1 / 80 := by
    intro k
    induction k with
    | zero => simpa using hseed
    | succ j ih =>
      have heq_mul : 2 ^ (j + 1) * M₀ = 2 * (2 ^ j * M₀) := by ring
      rw [heq_mul]
      exact general_double_of_le_seventy_five G L₀ β₀ (2 ^ j * M₀)
        (ih.trans (by norm_num : (1 / 80 : ℝ) ≤ 1 / 75))
  have hanchor : ∀ k : ℕ, β₀ ≤ lastColdOf G L₀ (2 ^ k * M₀) := fun k ↦
    le_lastColdOf G L₀ (Nat.mul_pos (pow_pos two_pos k) hM₀) (hcold_all k)
  have htrap : ∀ (N : ℕ), 0 < N → ∀ β : ℝ,
      swapDefect4D G L₀.carrier.wilsonPlaq β N ≤ 1 / 75 → β ≤ lastColdOf G L₀ (2 * N) :=
    fun _ hN _ h75 ↦ sublevel_le_lastColdOf_double G L₀ hN h75
  refine ⟨hanchor, htrap, ?_⟩
  refine (unboundedCold_iff_compact_ceiling_divergent_slopes G L₀ hM₀).mpr fun {B} _hB ↦ ?_
  set b_min : ℝ := lastColdOf G L₀ M₀
  have hb_min_pos : 0 < b_min := lastColdOf_pos G L₀ hM₀
  obtain ⟨c_B, hc_pos, hc_le⟩ := hC_bdd (max B β₀) (le_max_right B β₀)
  set M_const : ℝ := 192 * c_B / b_min
  have hM_pos : 0 < M_const := by positivity
  have hscale_pos : 0 < 1 / (1200 * M_const) := by positivity
  have hdiv_scaled := hψ_div.const_mul_atTop hscale_pos
  have hdiv : Tendsto
      (fun n : ℕ ↦ ∑ j ∈ Finset.range n,
        (Set.univ : Set ℕ).indicator (fun j : ℕ ↦ 1 / (1200 * (M_const * ψ j))) j)
      atTop atTop := by
    refine hdiv_scaled.congr fun n ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Set.indicator_univ, one_div_mul_one_div, mul_assoc]
  have hb_dim : ∀ g : G, |L₀.carrier.wilsonPlaq g| ≤ (L₀.repDim : ℝ) :=
    fun g ↦ abs_charPlaq_le_dim G L₀.carrier.rep g
  have hb_min_all : ∀ m : ℕ, b_min ≤ lastColdOf G L₀ (2 ^ m * M₀) := by
    intro m
    induction m with
    | zero => simp [b_min]
    | succ j ih =>
      have heq_j : 2 ^ (j + 1) * M₀ = 2 * (2 ^ j * M₀) := by ring
      rw [heq_j]
      exact ih.trans (lastColdOf_lt_double G L₀ (Nat.mul_pos (pow_pos two_pos j) hM₀)).le
  refine ⟨Set.univ, fun k ↦ M_const * ψ k, fun k _ ↦ mul_pos hM_pos (hψ_pos k),
    fun k _ β hlo hhi h75 ↦ ?_, hdiv⟩
  have hNk_pos : 0 < 2 ^ k * M₀ := Nat.mul_pos (pow_pos two_pos k) hM₀
  let instNk : NeZero (2 ^ k * M₀) := ⟨hNk_pos.ne'⟩
  have hβ_ge_β₀ : β₀ ≤ β := (hanchor k).trans hlo
  have hβ_ge_min : b_min ≤ β := (hb_min_all k).trans hlo
  have hβ_pos : 0 < β := lt_of_lt_of_le hb_min_pos hβ_ge_min
  obtain ⟨c_bulk, hh, hf⟩ := @hwrap_band k instNk β hβ_ge_β₀ hlo h75
  have hsl := ((defectSlope_le_inv_beta_of_wrapShift_and_cutSeam_integral
    L₀.carrier.continuous_wilsonPlaq hb_dim hβ_pos (2 ^ k * M₀)).1 c_bulk hh hf).2
  have hC_le : C_wrap β ≤ c_B := hc_le β ⟨hβ_ge_β₀, hhi.trans (le_max_left B β₀)⟩
  have hψ_nn : 0 ≤ ψ k := (hψ_pos k).le
  calc defectSlope L₀.carrier.wilsonPlaq β (2 ^ k * M₀)
      ≤ |defectSlope L₀.carrier.wilsonPlaq β (2 ^ k * M₀)| := le_abs_self _
    _ ≤ 192 * (C_wrap β * ψ k) / β := hsl
    _ = (192 * C_wrap β / β) * ψ k := by ring
    _ ≤ (192 * c_B / β) * ψ k := by
        refine mul_le_mul_of_nonneg_right ?_ hψ_nn
        exact div_le_div_of_nonneg_right (by linarith) hβ_pos.le
    _ ≤ (192 * c_B / b_min) * ψ k := by
        refine mul_le_mul_of_nonneg_right ?_ hψ_nn
        exact div_le_div_of_nonneg_left (by positivity) hb_min_pos hβ_ge_min
    _ = M_const * ψ k := rfl

private lemma cgba_plain_scale_of_generalRange {x K L γ c₁ c₂ : ℝ}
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
    rw [Real.log_exp] at h; linarith
  refine ⟨?_, ?_⟩
  · calc 16000 * Real.log (Real.exp 1 + x) ≤ c₁ * Real.log (Real.exp 1 + K) :=
          mul_le_mul hc1 hlog_le hlog_nn (by linarith)
      _ ≤ L := h1
  · have hnum : 30000 * Real.log (Real.exp 1 + x) ≤ c₂ * Real.log (Real.exp 1 + K) :=
      mul_le_mul hc2 hlog_le hlog_nn (by linarith)
    exact (div_le_div_of_nonneg_right hnum hL.le).trans h2

/-- **`CGBA3b` (`unconditional_dobrushin_and_cutSeam_duhamel_band_unboundedCold`).**
    **Zero-Strong-Coupling Midpoint-to-Cut Duhamel Band Weld (`β₀ = 1 / (700 * d)`):**
    Supplies the strong-coupling seed unconditionally at `β₀ = 1 / (700 * (L₀.repDim : ℝ))` via
    `CSH3` + `CSH2` and welds `CGBA1c` + `CGBA2a.2` into `FCCP4a`: if **solely for
    `β ≥ 1 / (700 * (L₀.repDim : ℝ))`** and `4 ≤ N` on the crossing band (`lastColdOf G L₀ N ≤ β`,
    `swapDefect4D ≤ 1 / 75`), the signed `τ ∈ [0, 1]` midpoint-to-cut covariance integral satisfies
    `|∫_0^1 (Cov_half - Cov_full) dτ| ≤ (C_seam β * ψ (Nat.log 2 N)) / (β * (N : ℝ) ^ 4)` with
    `C_seam` bounded on compact intervals, `0 < ψ`, monotone `ψ`, and `∑ (ψ k)⁻¹ = +∞`, then
    `UnboundedCold (swapDefect4D G L₀.carrier.wilsonPlaq)` holds. -/
theorem unconditional_dobrushin_and_cutSeam_duhamel_band_unboundedCold
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L₀ : IsCompactConnectedSimpleLieGroup G)
    {C_seam : ℝ → ℝ}
    (hC_bdd : ∀ B : ℝ, 1 / (700 * (L₀.repDim : ℝ)) ≤ B →
      ∃ c_B : ℝ, 0 < c_B ∧ ∀ β ∈ Set.Icc (1 / (700 * (L₀.repDim : ℝ))) B, C_seam β ≤ c_B)
    {ψ : ℕ → ℝ} (hψ_pos : ∀ k : ℕ, 0 < ψ k) (hψ_mono : Monotone ψ)
    (hψ_div : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, 1 / ψ k) atTop atTop)
    (hseam_band : ∀ (N : ℕ) [NeZero N], 4 ≤ N → ∀ β : ℝ,
      1 / (700 * (L₀.repDim : ℝ)) ≤ β →
      lastColdOf G L₀ N ≤ β →
      swapDefect4D G L₀.carrier.wilsonPlaq β N ≤ 1 / 75 →
      |∫ τ in (0 : ℝ)..1,
        (gibbsCov (probHaar G)
            (cutOpenedBoltzmann4D (N := boxHalf4D N) N L₀.carrier.wilsonPlaq β τ)
            (sitePlaqSum L₀.carrier.wilsonPlaq (midSiteHalf N))
            (cutSeamAction N L₀.carrier.wilsonPlaq β) -
          gibbsCov (probHaar G)
            (cutOpenedBoltzmann4D (N := boxFull4D N) N L₀.carrier.wilsonPlaq β τ)
            (sitePlaqSum L₀.carrier.wilsonPlaq (midSiteFull N))
            (cutSeamAction N L₀.carrier.wilsonPlaq β))| ≤
        (C_seam β * ψ (Nat.log 2 N)) / (β * (N : ℝ) ^ 4)) :
    UnboundedCold (swapDefect4D G L₀.carrier.wilsonPlaq) := by
  have hd_pos : (0 : ℝ) < (L₀.repDim : ℝ) := by
    have hge2 : 2 ≤ L₀.repDim := L₀.hrepDim
    exact_mod_cast (by omega : 0 < L₀.repDim)
  set β₀ : ℝ := 1 / (700 * (L₀.repDim : ℝ))
  have hβ₀_nn : 0 ≤ β₀ := by dsimp [β₀]; positivity
  have hwin_val : 1 - 18 * (L₀.repDim : ℝ) * β₀ = 682 / 700 := by
    dsimp [β₀]; field_simp [hd_pos.ne']; norm_num
  have hwin_le : 18 * (L₀.repDim : ℝ) * β₀ ≤ 1 - 682 / 700 := by linarith [hwin_val]
  have hb_dim : ∀ g : G, |L₀.carrier.wilsonPlaq g| ≤ (L₀.repDim : ℝ) :=
    fun g ↦ abs_charPlaq_le_dim G L₀.carrier.rep g
  have hs_conj : ∀ h x : G, L₀.carrier.wilsonPlaq (h * x * h⁻¹) = L₀.carrier.wilsonPlaq x :=
    charPlaq_conj G L₀.carrier.rep
  obtain ⟨M_min, h16, _, hscale⟩ :=
    Aperanton.EvenParityJacobianAndFirstCrossingWeld4D.exists_exitSide_for_generalRange_heatBath_gap
      0 2 (by norm_num) (B_Φ := (L₀.repDim : ℝ) * β₀) (β_max := 0) (C_rect := 0)
      (γ₀ := 682 / 700) (mul_nonneg hd_pos.le hβ₀_nn) le_rfl le_rfl (by norm_num)
  let _ : NeZero M_min := ⟨by omega⟩
  have hM_pos : 0 < M_min := by omega
  have hM_r_pos : (0 : ℝ) < (M_min : ℝ) := Nat.cast_pos.mpr hM_pos
  obtain ⟨hlen2, hgap2⟩ := @hscale M_min le_rfl 0 0 (by simp) (by simp)
  have hx : 0 ≤ (L₀.repDim : ℝ) * β₀ * (M_min : ℝ) ^ 3 := by positivity
  obtain ⟨hlen, hgs⟩ := cgba_plain_scale_of_generalRange hx
    (by simp only [Nat.cast_zero, Nat.cast_ofNat, abs_zero, mul_zero, zero_add]; nlinarith [hx])
    hM_r_pos (by norm_num) (by norm_num) hlen2 hgap2
  have h2_half : ∀ μ : Fin 4, 2 ≤ boxHalf4D M_min μ := by
    intro μ; fin_cases μ <;> (simp [boxHalf4D]; omega)
  have h2_full : ∀ μ : Fin 4, 2 ≤ boxFull4D M_min μ := by
    intro μ; fin_cases μ <;> (simp [boxFull4D]; omega)
  have hseed : swapDefect4D G L₀.carrier.wilsonPlaq β₀ M_min ≤ 1 / 80 :=
    swapDefect4D_le_bar_of_cutMidSlab_heatBath_gap (by omega) L₀.carrier.continuous_wilsonPlaq
      hs_conj hb_dim hβ₀_nn (by norm_num) hlen hgs
      (fun τ hτ u hu {_ _} hf _ ↦ wilson_cutMidSlab_heatBathDirichlet_ge_of_dobrushin
        h2_half M_min L₀.carrier.continuous_wilsonPlaq hb_dim hβ₀_nn hτ hu
        (by norm_num) (by norm_num) hwin_le hf)
      (fun τ hτ u hu {_ _} hf _ ↦ wilson_cutMidSlab_heatBathDirichlet_ge_of_dobrushin
        h2_full M_min L₀.carrier.continuous_wilsonPlaq hb_dim hβ₀_nn hτ hu
        (by norm_num) (by norm_num) hwin_le hf)
  have hcold_all : ∀ k : ℕ, swapDefect4D G L₀.carrier.wilsonPlaq β₀ (2 ^ k * M_min) ≤ 1 / 80 := by
    intro k
    induction k with
    | zero => simpa using hseed
    | succ j ih =>
      have heq_j : 2 ^ (j + 1) * M_min = 2 * (2 ^ j * M_min) := by ring
      rw [heq_j]
      exact general_double_of_le_seventy_five G L₀ β₀ (2 ^ j * M_min)
        (ih.trans (by norm_num : (1 / 80 : ℝ) ≤ 1 / 75))
  have hanchor : ∀ k : ℕ, β₀ ≤ lastColdOf G L₀ (2 ^ k * M_min) := fun k ↦
    le_lastColdOf G L₀ (Nat.mul_pos (pow_pos two_pos k) hM_pos) (hcold_all k)
  -- Shifted sequence ψ_M k := ψ (k + M_min) also has divergent reciprocals!
  let ψ_M : ℕ → ℝ := fun k ↦ ψ (k + M_min)
  have hψM_div : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, 1 / ψ_M k) atTop atTop := by
    have hsplit : ∀ n : ℕ,
        ∑ k ∈ Finset.range (n + M_min), 1 / ψ k =
          (∑ k ∈ Finset.range M_min, 1 / ψ k) + ∑ k ∈ Finset.range n, 1 / ψ_M k := by
      intro n
      rw [add_comm n M_min, Finset.sum_range_add]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp [ψ_M]
      rw [add_comm M_min k]
    have hsub := hψ_div.comp (tendsto_add_atTop_nat M_min)
    have heq_fn : (fun n : ℕ ↦ ∑ k ∈ Finset.range n, 1 / ψ_M k) =
        fun n : ℕ ↦ (∑ k ∈ Finset.range (n + M_min), 1 / ψ k) -
          ∑ k ∈ Finset.range M_min, 1 / ψ k := by
      funext n; linarith [hsplit n]
    rw [heq_fn]
    exact tendsto_atTop_add_const_right _ (-∑ k ∈ Finset.range M_min, 1 / ψ k) hsub
  refine (unboundedCold_iff_compact_ceiling_divergent_slopes G L₀ hM_pos).mpr fun {B} _hB ↦ ?_
  set b_min : ℝ := lastColdOf G L₀ M_min
  have hb_min_pos : 0 < b_min := lastColdOf_pos G L₀ hM_pos
  obtain ⟨c_B, hc_pos, hc_le⟩ := hC_bdd (max B β₀) (le_max_right B β₀)
  set K_const : ℝ := 16 * c_B / b_min
  have hK_pos : 0 < K_const := by positivity
  have hscale_pos : 0 < 1 / (1200 * K_const) := by positivity
  have hdiv_scaled := hψM_div.const_mul_atTop hscale_pos
  have hdiv : Tendsto
      (fun n : ℕ ↦ ∑ j ∈ Finset.range n,
        (Set.univ : Set ℕ).indicator (fun j : ℕ ↦ 1 / (1200 * (K_const * ψ_M j))) j)
      atTop atTop := by
    refine hdiv_scaled.congr fun n ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Set.indicator_univ, one_div_mul_one_div, mul_assoc]
  have hb_min_all : ∀ m : ℕ, b_min ≤ lastColdOf G L₀ (2 ^ m * M_min) := by
    intro m
    induction m with
    | zero => simp [b_min]
    | succ j ih =>
      have heq_j : 2 ^ (j + 1) * M_min = 2 * (2 ^ j * M_min) := by ring
      rw [heq_j]
      exact ih.trans (lastColdOf_lt_double G L₀ (Nat.mul_pos (pow_pos two_pos j) hM_pos)).le
  refine ⟨Set.univ, fun k ↦ K_const * ψ_M k, fun k _ ↦ mul_pos hK_pos (hψ_pos (k + M_min)),
    fun k _ β hlo hhi h75 ↦ ?_, hdiv⟩
  set N_k : ℕ := 2 ^ k * M_min
  have h1le2k : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
  have hNk_ge16 : 16 ≤ N_k := by
    calc 16 ≤ 1 * M_min := by omega
      _ ≤ 2 ^ k * M_min := Nat.mul_le_mul_right M_min h1le2k
  have hNk4 : 4 ≤ N_k := by omega
  let instNk : NeZero N_k := ⟨by omega⟩
  have hβ_ge_β₀ : β₀ ≤ β := (hanchor k).trans hlo
  have hβ_ge_min : b_min ≤ β := (hb_min_all k).trans hlo
  have hβ_pos : 0 < β := lt_of_lt_of_le hb_min_pos hβ_ge_min
  have hlog_le : Nat.log 2 N_k ≤ k + M_min := by
    have hM_lt_pow : M_min < 2 ^ M_min := Nat.lt_two_pow_self
    have hNk_lt : N_k < 2 ^ (k + M_min + 1) := by
      calc N_k = 2 ^ k * M_min := rfl
        _ < 2 ^ k * 2 ^ M_min := Nat.mul_lt_mul_of_pos_left hM_lt_pow (pow_pos two_pos k)
        _ = 2 ^ (k + M_min) := (pow_add 2 k M_min).symm
        _ < 2 ^ (k + M_min + 1) := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _)
    exact Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mpr hNk_lt)
  have hψ_le : ψ (Nat.log 2 N_k) ≤ ψ_M k := hψ_mono hlog_le
  have hC_le : C_seam β ≤ c_B := hc_le β ⟨hβ_ge_β₀, hhi.trans (le_max_left B β₀)⟩
  have hcov_bd := @hseam_band N_k instNk hNk4 β hβ_ge_β₀ hlo h75
  have hsl := (defectSlope_le_inv_beta_of_wrapShift_and_cutSeam_integral
    L₀.carrier.continuous_wilsonPlaq hb_dim hβ_pos N_k).2.1 hNk4 hcov_bd
  have hψ_log_nn : 0 ≤ ψ (Nat.log 2 N_k) := (hψ_pos _).le
  have hψM_nn : 0 ≤ ψ_M k := (hψ_pos _).le
  calc defectSlope L₀.carrier.wilsonPlaq β N_k
      ≤ |defectSlope L₀.carrier.wilsonPlaq β N_k| := le_abs_self _
    _ ≤ 16 * (C_seam β * ψ (Nat.log 2 N_k)) / β := hsl
    _ = (16 * C_seam β / β) * ψ (Nat.log 2 N_k) := by ring
    _ ≤ (16 * c_B / β) * ψ (Nat.log 2 N_k) := by
        refine mul_le_mul_of_nonneg_right ?_ hψ_log_nn
        exact div_le_div_of_nonneg_right (by linarith) hβ_pos.le
    _ ≤ (16 * c_B / b_min) * ψ (Nat.log 2 N_k) := by
        refine mul_le_mul_of_nonneg_right ?_ hψ_log_nn
        exact div_le_div_of_nonneg_left (by positivity) hb_min_pos hβ_ge_min
    _ ≤ (16 * c_B / b_min) * ψ_M k :=
        mul_le_mul_of_nonneg_left hψ_le (by positivity)
    _ = K_const * ψ_M k := rfl

/-- **`CGBA3c` (`groundedYangMills4D_of_weakCoupling_band_wrapShift_and_layer2A`).**
    Welds `CGBA3a` directly with `U1`
    (`groundedYangMills4D_of_unboundedCold_and_spanningCutSet_layer2A`)
    along `dyadicLastColdSchedule G L₀ M_lat`. -/
theorem groundedYangMills4D_of_weakCoupling_band_wrapShift_and_layer2A
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L₀ : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L₀.carrier.rep.ρ)
    {β₀ : ℝ} {M₀ : ℕ} (hM₀ : 0 < M₀)
    (hseed : swapDefect4D G L₀.carrier.wilsonPlaq β₀ M₀ ≤ 1 / 80)
    {C_wrap : ℝ → ℝ}
    (hC_bdd : ∀ B : ℝ, β₀ ≤ B → ∃ c_B : ℝ, 0 < c_B ∧ ∀ β ∈ Set.Icc β₀ B, C_wrap β ≤ c_B)
    {ψ : ℕ → ℝ} (hψ_pos : ∀ k : ℕ, 0 < ψ k)
    (hψ_div : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, 1 / ψ k) atTop atTop)
    (hwrap_band : ∀ (k : ℕ) [NeZero (2 ^ k * M₀)] (β : ℝ),
      β₀ ≤ β →
      lastColdOf G L₀ (2 ^ k * M₀) ≤ β →
      swapDefect4D G L₀.carrier.wilsonPlaq β (2 ^ k * M₀) ≤ 1 / 75 →
      ∃ c_bulk : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } → ℝ,
        (∀ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
          |ymExpect4D G L₀.carrier.wilsonPlaq β (boxHalf4D (2 ^ k * M₀))
              (fun U ↦ L₀.carrier.wilsonPlaq
                (plaquetteHolonomy4D U ((0 : Site4D (boxHalf4D (2 ^ k * M₀))), pq))) -
            c_bulk pq| ≤
            (C_wrap β * ψ k) / (β * ((2 ^ k * M₀ : ℕ) : ℝ) ^ 4)) ∧
        (∀ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
          |ymExpect4D G L₀.carrier.wilsonPlaq β (boxFull4D (2 ^ k * M₀))
              (fun U ↦ L₀.carrier.wilsonPlaq
                (plaquetteHolonomy4D U ((0 : Site4D (boxFull4D (2 ^ k * M₀))), pq))) -
            c_bulk pq| ≤
            (C_wrap β * ψ k) / (β * ((2 ^ k * M₀ : ℕ) : ℝ) ^ 4)))
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M_lat : ℕ} [NeZero M_lat]
    (hlayer2A : ∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
      CoverSpanningCutSetLayer2AHyp L₀ (FaithfulGaugeCarrier.ofSimpleLieGroup L₀ hfaith)
        ℓ_conf M_lat K (dyadicLastColdSchedule G L₀ M_lat)) :
    UnboundedCold (swapDefect4D G L₀.carrier.wilsonPlaq) ∧
    Nonempty (GroundedYangMills4D G L₀) := by
  have hunb := (unboundedCold_of_weakCoupling_band_wrapShift
    G L₀ hM₀ hseed hC_bdd hψ_pos hψ_div hwrap_band).2.2
  exact ⟨hunb,
    groundedYangMills4D_of_unboundedCold_and_spanningCutSet_layer2A L₀ hfaith hℓ hunb hlayer2A⟩

/-! ## Section 4 (`CGBA4`): Asymmetric Winding Doubling & `SU(2)` / `SUNGroup 3` Checks -/

private lemma cgba_dvd_box0 (L : ℕ) : boxHalf4D L 0 ∣ boxFull4D L 0 :=
  ⟨2, Nat.mul_comm 2 L⟩

private def cgbaProjHalfSite (L : ℕ) [NeZero L] (y : Site4D (boxFull4D L)) :
    Site4D (boxHalf4D L) :=
  Fin.cases
    (ZMod.castHom (cgba_dvd_box0 L) (ZMod (boxHalf4D L 0)) (y 0))
    (fun i ↦ y i.succ)

private lemma cgbaProjHalfSite_embedSite0 (L : ℕ) [NeZero L] (x : Site4D (boxHalf4D L)) :
    cgbaProjHalfSite L (embedSite0 L x) = x := by
  funext ρ
  refine Fin.cases ?_ (fun _ ↦ rfl) ρ
  change ZMod.castHom (cgba_dvd_box0 L) (ZMod (boxHalf4D L 0))
    (((x 0).val : ℕ) : ZMod (boxFull4D L 0)) = x 0
  rw [map_natCast, ZMod.natCast_zmod_val]

private lemma cgbaProjHalfSite_embedSite1 (L : ℕ) [NeZero L] (x : Site4D (boxHalf4D L)) :
    cgbaProjHalfSite L (embedSite1 L x) = x := by
  funext ρ
  refine Fin.cases ?_ (fun _ ↦ rfl) ρ
  change ZMod.castHom (cgba_dvd_box0 L) (ZMod (boxHalf4D L 0))
    ((((x 0).val + L : ℕ) : ZMod (boxFull4D L 0))) = x 0
  rw [map_natCast, Nat.cast_add, ZMod.natCast_zmod_val]
  have hLz : ((L : ℕ) : ZMod (boxHalf4D L 0)) = 0 := ZMod.natCast_self L
  rw [hLz, add_zero]

private lemma splitConfigEquiv_diag_apply {G : Type*} [MeasurableSpace G]
    (L : ℕ) [NeZero L] (U : Link4D (boxHalf4D L) → G) (e : Link4D (boxFull4D L)) :
    splitConfigEquiv G L (U, U) e = U (cgbaProjHalfSite L e.1, e.2) := by
  obtain ⟨s_x, hs_x⟩ := (splitSiteEquiv L).surjective e.1
  rcases e with ⟨y, μ⟩
  dsimp only at hs_x ⊢
  rw [← hs_x]
  rcases s_x with x | x
  · change (splitConfigEquiv G L (U, U)) (embedSite0 L x, μ) =
      U (cgbaProjHalfSite L (embedSite0 L x), μ)
    rw [cgbaProjHalfSite_embedSite0]
    have h0 : halfProj0 G L (splitConfigEquiv G L (U, U)) = U := by
      unfold halfProj0; rw [MeasurableEquiv.symm_apply_apply]
    exact congrFun h0 (x, μ)
  · change (splitConfigEquiv G L (U, U)) (embedSite1 L x, μ) =
      U (cgbaProjHalfSite L (embedSite1 L x), μ)
    rw [cgbaProjHalfSite_embedSite1]
    have h1 : halfProj1 G L (splitConfigEquiv G L (U, U)) = U := by
      unfold halfProj1; rw [MeasurableEquiv.symm_apply_apply]
    exact congrFun h1 (x, μ)

private lemma cgbaProjHalfSite_shiftSite4D (L : ℕ) [NeZero L]
    (y : Site4D (boxFull4D L)) (μ : Fin 4) :
    cgbaProjHalfSite L (shiftSite4D y μ) = shiftSite4D (cgbaProjHalfSite L y) μ := by
  funext ρ
  refine Fin.cases ?_ (fun i ↦ ?_) ρ
  · by_cases hμ0 : μ = 0
    · subst hμ0
      change ZMod.castHom (cgba_dvd_box0 L) (ZMod (boxHalf4D L 0))
          (Function.update y 0 (y 0 + 1) 0) =
        Function.update (cgbaProjHalfSite L y) 0 (cgbaProjHalfSite L y 0 + 1) 0
      rw [Function.update_self, Function.update_self, map_add, map_one]; rfl
    · change ZMod.castHom (cgba_dvd_box0 L) (ZMod (boxHalf4D L 0))
          (Function.update y μ (y μ + 1) 0) =
        Function.update (cgbaProjHalfSite L y) μ (cgbaProjHalfSite L y μ + 1) 0
      rw [Function.update_of_ne (Ne.symm hμ0), Function.update_of_ne (Ne.symm hμ0)]; rfl
  · change Function.update y μ (y μ + 1) i.succ =
      Function.update (cgbaProjHalfSite L y) μ (cgbaProjHalfSite L y μ + 1) i.succ
    by_cases hi : i.succ = μ
    · subst hi; rw [Function.update_self, Function.update_self]; rfl
    · rw [Function.update_of_ne hi, Function.update_of_ne hi]; rfl

/-- **`CGBA4a` (`splitConfig_double_plaqSum_and_asymmetric_polyakov_winding`).**
    **Exact Plaquette Doubling vs Asymmetric Axis-`0` Polyakov Winding Squaring:**
    For every `[NeZero L]`, group `G`, and `U : Link4D (boxHalf4D L) → G`, let
    `V := splitConfigEquiv G L (U, U) : Link4D (boxFull4D L) → G` be the `L`-periodic lift along
    axis `0`:
    1. **All plaquettes match (including cut plaquettes):**
       `plaquetteHolonomy4D V (embedSite0 L p.1, p.2) = plaquetteHolonomy4D U p` and
       `plaquetteHolonomy4D V (embedSite1 L p.1, p.2) = plaquetteHolonomy4D U p`, so
       `plaqSum s V = 2 * plaqSum s U` and `wilsonBoltzmann4D s β V = (wilsonBoltzmann4D s β U)^2`.
    2. **Spatial `2L`-Polyakov loops match (`i : Fin 3`):**
       `torusPolyakovLoop4D V (embedSite0 L x₀) i.succ = torusPolyakovLoop4D U x₀ i.succ`.
    3. **Axis-`0` Polyakov loop squares (`μ = 0`):**
       `torusPolyakovLoop4D V (embedSite0 L x₀) 0 = (torusPolyakovLoop4D U x₀ 0) ^ 2`. -/
theorem splitConfig_double_plaqSum_and_asymmetric_polyakov_winding
    {G : Type*} [Group G] [MeasurableSpace G] (L : ℕ) [NeZero L]
    (s : G → ℝ) (β : ℝ) (U : Link4D (boxHalf4D L) → G) :
    (∀ p : Plaquette4D (boxHalf4D L),
      plaquetteHolonomy4D (splitConfigEquiv G L (U, U)) (embedSite0 L p.1, p.2) =
        plaquetteHolonomy4D U p ∧
      plaquetteHolonomy4D (splitConfigEquiv G L (U, U)) (embedSite1 L p.1, p.2) =
        plaquetteHolonomy4D U p) ∧
    (plaqSum s (splitConfigEquiv G L (U, U)) = 2 * plaqSum s U) ∧
    (wilsonBoltzmann4D s β (splitConfigEquiv G L (U, U)) =
      (wilsonBoltzmann4D s β U) ^ 2) ∧
    (∀ (x₀ : Site4D (boxHalf4D L)) (i : Fin 3),
      torusPolyakovLoop4D (splitConfigEquiv G L (U, U)) (embedSite0 L x₀) i.succ =
        torusPolyakovLoop4D U x₀ i.succ) ∧
    (∀ x₀ : Site4D (boxHalf4D L),
      torusPolyakovLoop4D (splitConfigEquiv G L (U, U)) (embedSite0 L x₀) 0 =
        (torusPolyakovLoop4D U x₀ 0) ^ 2) := by
  have hplaq_proj : ∀ q : Plaquette4D (boxFull4D L),
      plaquetteHolonomy4D (splitConfigEquiv G L (U, U)) q =
        plaquetteHolonomy4D U (cgbaProjHalfSite L q.1, q.2) := by
    rintro ⟨y, ⟨⟨μ, ν⟩, hμν⟩⟩
    unfold plaquetteHolonomy4D
    dsimp only
    rw [splitConfigEquiv_diag_apply, splitConfigEquiv_diag_apply,
      splitConfigEquiv_diag_apply, splitConfigEquiv_diag_apply,
      cgbaProjHalfSite_shiftSite4D, cgbaProjHalfSite_shiftSite4D]
  have hp_both : ∀ p : Plaquette4D (boxHalf4D L),
      plaquetteHolonomy4D (splitConfigEquiv G L (U, U)) (embedSite0 L p.1, p.2) =
        plaquetteHolonomy4D U p ∧
      plaquetteHolonomy4D (splitConfigEquiv G L (U, U)) (embedSite1 L p.1, p.2) =
        plaquetteHolonomy4D U p := fun p ↦ by
    refine ⟨?_, ?_⟩
    · rw [hplaq_proj]; dsimp only; rw [cgbaProjHalfSite_embedSite0]
    · rw [hplaq_proj]; dsimp only; rw [cgbaProjHalfSite_embedSite1]
  have hsum_eq : plaqSum s (splitConfigEquiv G L (U, U)) = 2 * plaqSum s U := by
    let sp : Plaquette4D (boxHalf4D L) ⊕ Plaquette4D (boxHalf4D L) ≃ Plaquette4D (boxFull4D L) :=
      (Equiv.sumProdDistrib (Site4D (boxHalf4D L)) (Site4D (boxHalf4D L))
        { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }).symm.trans
        ((splitSiteEquiv L).prodCongr (Equiv.refl _))
    unfold plaqSum
    rw [← Equiv.sum_comp sp, Fintype.sum_sum_type]
    have h1 : (∑ p : Plaquette4D (boxHalf4D L),
        s (plaquetteHolonomy4D (splitConfigEquiv G L (U, U)) (sp (Sum.inl p)))) =
        ∑ p : Plaquette4D (boxHalf4D L), s (plaquetteHolonomy4D U p) :=
      Finset.sum_congr rfl fun p _ ↦ congrArg s (hp_both p).1
    have h2 : (∑ p : Plaquette4D (boxHalf4D L),
        s (plaquetteHolonomy4D (splitConfigEquiv G L (U, U)) (sp (Sum.inr p)))) =
        ∑ p : Plaquette4D (boxHalf4D L), s (plaquetteHolonomy4D U p) :=
      Finset.sum_congr rfl fun p _ ↦ congrArg s (hp_both p).2
    rw [h1, h2]
    ring
  have hboltz : wilsonBoltzmann4D s β (splitConfigEquiv G L (U, U)) =
      (wilsonBoltzmann4D s β U) ^ 2 := by
    rw [wilsonBoltzmann4D_eq_exp_plaqSum, wilsonBoltzmann4D_eq_exp_plaqSum,
      hsum_eq, sq, ← Real.exp_add]
    exact congrArg Real.exp (by ring)
  have hwalk_eq : ∀ (x₀ : Site4D (boxHalf4D L)) (μ : Fin 4) (k : ℕ),
      polyakovWalkProd (splitConfigEquiv G L (U, U)) (embedSite0 L x₀) μ k =
        polyakovWalkProd U x₀ μ k := by
    intro x₀ μ k
    induction k with
    | zero => rfl
    | succ j ih =>
      unfold polyakovWalkProd
      rw [ih, splitConfigEquiv_diag_apply]
      congr 2
      refine Prod.ext ?_ rfl
      funext ρ
      refine Fin.cases ?_ (fun i ↦ ?_) ρ
      · by_cases hμ0 : μ = 0
        · subst hμ0
          change ZMod.castHom (cgba_dvd_box0 L) (ZMod (boxHalf4D L 0))
              (Function.update (embedSite0 L x₀) 0
                (embedSite0 L x₀ 0 + (j : ZMod (boxFull4D L 0))) 0) =
            Function.update x₀ 0 (x₀ 0 + (j : ZMod (boxHalf4D L 0))) 0
          rw [Function.update_self, Function.update_self, map_add, map_natCast]
          have hx0 : ZMod.castHom (cgba_dvd_box0 L) (ZMod (boxHalf4D L 0))
              (embedSite0 L x₀ 0) = x₀ 0 :=
            congrFun (cgbaProjHalfSite_embedSite0 L x₀) 0
          rw [hx0]
        · change ZMod.castHom (cgba_dvd_box0 L) (ZMod (boxHalf4D L 0))
              (Function.update (embedSite0 L x₀) μ
                (embedSite0 L x₀ μ + (j : ZMod (boxFull4D L μ))) 0) =
            Function.update x₀ μ (x₀ μ + (j : ZMod (boxHalf4D L μ))) 0
          rw [Function.update_of_ne (Ne.symm hμ0), Function.update_of_ne (Ne.symm hμ0)]
          exact congrFun (cgbaProjHalfSite_embedSite0 L x₀) 0
      · change Function.update (embedSite0 L x₀) μ
            (embedSite0 L x₀ μ + (j : ZMod (boxFull4D L μ))) i.succ =
          Function.update x₀ μ (x₀ μ + (j : ZMod (boxHalf4D L μ))) i.succ
        by_cases hi : i.succ = μ
        · subst hi; rw [Function.update_self, Function.update_self]; rfl
        · rw [Function.update_of_ne hi, Function.update_of_ne hi]; rfl
  refine ⟨hp_both, hsum_eq, hboltz, fun x₀ i ↦ ?_, fun x₀ ↦ ?_⟩
  · unfold torusPolyakovLoop4D
    have hdim : boxFull4D L i.succ = boxHalf4D L i.succ := rfl
    rw [hdim]
    exact hwalk_eq x₀ i.succ (boxHalf4D L i.succ)
  · unfold torusPolyakovLoop4D
    have hdim0 : boxFull4D L 0 = L + L := by change 2 * L = L + L; ring
    have hbh0 : boxHalf4D L 0 = L := rfl
    rw [hdim0, hbh0, hwalk_eq x₀ 0 (L + L)]
    have hadd_L : ∀ k : ℕ,
        polyakovWalkProd U x₀ 0 (L + k) =
          polyakovWalkProd U x₀ 0 L * polyakovWalkProd U x₀ 0 k := by
      intro k
      induction k with
      | zero => simp [polyakovWalkProd]
      | succ j ih =>
        rw [Nat.add_succ]
        change polyakovWalkProd U x₀ 0 (L + j) *
            U (Function.update x₀ 0 (x₀ 0 + ((L + j : ℕ) : ZMod (boxHalf4D L 0))), 0) =
          polyakovWalkProd U x₀ 0 L *
            (polyakovWalkProd U x₀ 0 j *
              U (Function.update x₀ 0 (x₀ 0 + (j : ZMod (boxHalf4D L 0))), 0))
        rw [ih, mul_assoc]
        congr 2
        congr 1
        refine Prod.ext ?_ rfl
        funext ρ
        by_cases hρ : ρ = 0
        · subst hρ
          dsimp only
          simp only [Function.update_self, Nat.cast_add]
          have hLz : ((L : ℕ) : ZMod (boxHalf4D L 0)) = 0 := ZMod.natCast_self L
          rw [hLz, zero_add]
        · dsimp only
          rw [Function.update_of_ne hρ, Function.update_of_ne hρ]
    rw [hadd_L L, sq]

/-- **`CGBA4b` (`su2_su3_band_wrapSlope_and_asymmetric_winding_checks`).**
    Concrete `Rule 15.6` instantiations on `SU2Group` and `SUNGroup 3` (`SU3Group`):
    1. **Asymmetric `ℤ_2` Center Winding on `SU2Group`:** `z := (su2DiagI)^2 = -I_2` satisfies
       `z ≠ 1` and `z ^ 2 = 1`, so `U := flatPolyakovCfg ![z, 1, 1, 1]` on `boxHalf4D L` is
       strictly flat (`plaquetteHolonomy4D = 1` everywhere), has nontrivial axis-`0` holonomy
       `z ≠ 1` (impossible to trivialize by any global gauge transformation on `boxHalf4D L`),
       yet its `L`-periodic lift `splitConfigEquiv SU2Group L (U, U)` onto `boxFull4D L` has
       **trivial** axis-`0` holonomy `1`!
    2. **Concrete `SUNGroup 3` (`SU3Group`) `192 * C_wrap / β` & Geometric `lastColdOf` Check:**
       Instantiates `CGBA2b` on `SUNGroup 3` at `C_band = 192 * C_wrap` (`230400 = 1200 * 192`). -/
theorem su2_su3_band_wrapSlope_and_asymmetric_winding_checks
    (L : ℕ) [NeZero L] :
    ((LatticeGaugeModel4D.su2DiagI ^ 2 : SU2Group) ≠ 1 ∧
      ((LatticeGaugeModel4D.su2DiagI ^ 2 : SU2Group) ^ 2 = 1) ∧
      (∀ p : Plaquette4D (boxHalf4D L),
        plaquetteHolonomy4D
          (flatPolyakovCfg (N := boxHalf4D L) ![LatticeGaugeModel4D.su2DiagI ^ 2, 1, 1, 1]) p =
          1) ∧
      (∀ γ : Site4D (boxHalf4D L) → SU2Group,
        ∃ e : Link4D (boxHalf4D L), e.2 = 0 ∧
          gaugeTransform4D γ
            (flatPolyakovCfg (N := boxHalf4D L) ![LatticeGaugeModel4D.su2DiagI ^ 2, 1, 1, 1]) e ≠
            1) ∧
      torusPolyakovLoop4D
        (splitConfigEquiv SU2Group L
          (flatPolyakovCfg (N := boxHalf4D L) ![LatticeGaugeModel4D.su2DiagI ^ 2, 1, 1, 1],
           flatPolyakovCfg (N := boxHalf4D L) ![LatticeGaugeModel4D.su2DiagI ^ 2, 1, 1, 1]))
        (embedSite0 L 0) 0 = 1) ∧
    (∀ {M : ℕ}, 0 < M → ∀ {C_wrap : ℝ}, 0 < C_wrap →
      (∀ (k : ℕ) (β : ℝ),
        lastColdOf (SUNGroup 3) su3IsCompactConnectedSimpleLieGroup (2 ^ k * M) ≤ β →
        swapDefect4D (SUNGroup 3) su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
          β (2 ^ k * M) ≤ 1 / 75 →
        defectSlope su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (2 ^ k * M) ≤
          (192 * C_wrap) / β) →
      (∀ k : ℕ, (1 + 1 / (230400 * C_wrap)) ^ k *
          lastColdOf (SUNGroup 3) su3IsCompactConnectedSimpleLieGroup M ≤
        lastColdOf (SUNGroup 3) su3IsCompactConnectedSimpleLieGroup (2 ^ k * M)) ∧
      UnboundedCold
        (swapDefect4D (SUNGroup 3) su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq)) := by
  set z : SU2Group := LatticeGaugeModel4D.su2DiagI ^ 2
  have hz_ne1 : z ≠ 1 := by
    intro heq
    have htr : charPlaq SU2Group su2FundRep z = charPlaq SU2Group su2FundRep 1 :=
      congrArg (charPlaq SU2Group su2FundRep) heq
    have h1 : charPlaq SU2Group su2FundRep 1 = 2 := by
      unfold charPlaq ContUnitaryRep.char
      rw [su2FundRep.ρ_one, Matrix.trace_one]; norm_num
    have hz_tr : charPlaq SU2Group su2FundRep z = -2 := by
      dsimp only [z]
      rw [sq]
      unfold charPlaq ContUnitaryRep.char su2FundRep LatticeGaugeModel4D.su2DiagI
      simp [Matrix.trace, Fin.sum_univ_two]
      norm_num
    rw [hz_tr, h1] at htr
    norm_num at htr
  have hz_sq1 : z ^ 2 = 1 := by
    apply Subtype.ext
    ext i j
    dsimp only [z]
    rw [sq, sq]
    unfold LatticeGaugeModel4D.su2DiagI
    fin_cases i <;> fin_cases j <;> simp
  let w : Fin 4 → SU2Group := ![z, 1, 1, 1]
  have hw0 : w 0 = z := rfl
  have hcomm : ∀ μ ν : Fin 4, w μ * w ν = w ν * w μ := by
    intro μ ν
    fin_cases μ <;> fin_cases ν <;> simp [w]
  have hp_obs := (torusPolyakovLoop_conj_and_flat_winding_obstruction
    (N := boxHalf4D L) (G := SU2Group)).2.1 w hcomm
  have hsq_loop := (splitConfig_double_plaqSum_and_asymmetric_polyakov_winding
    (G := SU2Group) L (fun _ ↦ 0) 0 (flatPolyakovCfg (N := boxHalf4D L) w)).2.2.2.2 0
  rw [hp_obs.2.1 0, hw0, hz_sq1] at hsq_loop
  refine ⟨⟨hz_ne1, hz_sq1, hp_obs.1, hp_obs.2.2 0 (by rw [hw0]; exact hz_ne1), hsq_loop⟩, ?_⟩
  intro M hM C_wrap hC hband
  have h192 : 0 < 192 * C_wrap := by positivity
  have hexp := exponential_lastColdOf_growth_of_inv_beta_band_slope
    (SUNGroup 3) su3IsCompactConnectedSimpleLieGroup hM h192 hband
  have h230400 : 1200 * (192 * C_wrap) = 230400 * C_wrap := by ring
  refine ⟨fun k ↦ ?_, hexp.2.2.2⟩
  have hk := hexp.2.1 k
  rwa [h230400] at hk

end

end Aperanton.CombGaugeBandSlopeAndAsymmetricWindingUNB4D

