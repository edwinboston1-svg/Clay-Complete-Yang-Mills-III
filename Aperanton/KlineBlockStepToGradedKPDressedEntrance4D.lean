/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.NonlinearL3KLineLinkHaarBlockStep4D
import Aperanton.GradedKoteckyPreissDobrushinAndScopedExit4D
import Aperanton.OptimalFourDimSymBoxContraction4D
import Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D

/-!
# Concrete `L = 3 K_line` Dressed Saddle Entrance into the Graded Kotecký–Preiss Dobrushin Cold Base
  and `1 / 45` Optimal-Bar Weld (`KBGD1`–`KBGD4`)

`W = 0`: Fubini/product-Haar integration, Markov/Chernoff bounds, Dobrushin uniqueness, and monotone
log-ratio inequalities are classical; only the concrete 4D lattice weld is earned here.

## Resolution of `§9AZ` item 1

1. **Dressed Symanzik + graded Kotecký–Preiss target (never bare single-plaquette Wilson):**
   `klineDressedSaddleRef4D` instantiates `KLNL3`'s fine reference density `W_gauss` so that its
   integral over `klineSmallFieldEvent4D G R ε` (`0 < ε`) equals `klineCoarseSaddleTarget4D`
   (`exp(c_bulk * |Site4D M|) * dressedBoltzmann4D (charPlaq G R) β_eff c_rect
     (localPatchAction4D (gradedKPPatchPotential K_s w)) V`),
   carrying both the `1 × 2` rectangle coupling `c_rect` and the scale-graded polymer hierarchy `w`.
2. **Joint `(U, V)` `KLNL3` small-field saddle hypothesis + unconditional `KLNL2`/`SCHF1c` tail:**
   `KBGD1`–`KBGD3` constrain the joint fine-coarse integrand on `U ∈ klineSmallFieldEvent4D G R ε`
   via `KLNL3`, while `KBGD2` discharges `KLNL2`'s single-plaquette moment premise `hmom`
   hypothesis-free across all 20 simple Lie families (`FaithfulGaugeCarrier G d`, `1 ≤ β`) via
   `SCHF1c` (`faithfulGaugeCarrier_multiPlaq_exp_deficit_le_evenBox`) on singleton `{p}`.

## What this file proves

* **`KBGD1` (`klineSmallFieldEvent4D_meas_pos_and_neg_empty`, `klineCoarseSaddleTarget4D`,
  `klineDressedSaddleRef4D`, `klineDressedSaddleRef4D_pos_gaugeInv_and_klnl3_sandwich`,
  `klineBulkCancel_swapDefect_to_dressedSwapDefect4D`):**
  Proves `0 < ((linkHaar4D G N) (klineSmallFieldEvent4D G R ε)).toReal` and strict positivity of
  small-field integrals for `0 < ε` (paired with `klineSmallFieldEvent4D G R ε = ∅` for `ε < 0`);
  constructs `klineDressedSaddleRef4D` discharging `KLNL3`'s `hW_cont`, `hW_pos`, and `hZg_pos`
  automatically with coarse gauge invariance under `IsPatchGaugeInvariant`; and proves exact
  cancellation of `c_bulk` (`2 * 8 L^4 = 16 L^4`) between `swapDefect4D ... (3 * L)` and
  `dressedSwapDefect4D ... L` under both pointwise `Z_lf / Z_sf` and coarse-averaged
  `(∫ Z_lf dV) / Z_fine < 1` large-field control.
* **`KBGD2` (`faithfulCarrier_klineLargeField_tail_evenBox`):**
  Discharges `KLNL2`'s `hmom` premise across all 20 simple Lie families (`FaithfulGaugeCarrier G d`)
  on every even 4D torus `N μ = 2 * n μ` (`1 ≤ β`, `0 ≤ θ ≤ β`), yielding hypothesis-free
  `Z_eff^{lf}` upper bounds on `boxFull4D (3 * L)` (`7776 * L^4`) and `boxHalf4D (6 * L_half)`
  (`3888 * (2 * L_half)^4`).
* **`KBGD3` (`gradedKP_dressedSwapDefect_cold_of_sq_margin`,
  `klineGradedKP_singleStep_fortyEight_cold`, `KlineGradedKPEntranceHyp`,
  `unboundedCold_of_klineGradedKPEntrance`):**
  Proves `|dressedSwapDefect4D ... L (localPatchAction4D (gradedKPPatchPotential K_s w)) ...| ≤
  1 / 160` for **every** `K_s ≥ 2` and **every** `L ≥ 128 * K_s ^ 2` inside
  `gradedKPDobrushinAlpha b β_eff c_rect A ρ ≤ 1 / 2`, and welds it with `KBGD1`, `KBGD2`, and
  `OSBC5f` (`1 / 45` optimal contraction bar, `23 / 1440 = 11 / 720 + 1 / 1440` slack at
  `δ_lf ≤ 1 / 2881`) to force `swapDefect4D ... (6 * L_half) ≤ 1 / 45`,
  `swapDefect4D ... (96 * L_half) ≤ 1 / 80`, and conditional `UnboundedCold`.
* **`KBGD4` (`kbgd_su2_su3_strongCoupling_and_all20_tail_anchor`):**
  Unconditional verification on `SUNGroup 2` (`SU(2)`) and `SUNGroup 3` (`SU(3)`) at strong
  coupling (`|β_eff| ≤ 1 / 200`, `|c_rect| ≤ 1 / 2000`, `K_s = 2`, `L = 512`), unconditional
  `β ≥ 1` `KLNL2` large-field bounds on `SUNGroup 2` and `SUNGroup 3`, `ε = -1` empty-event foil,
  and `¬ SimplyConnectedSpace (SONGroup 3)`.

## What this file does not prove

`KlineGradedKPEntranceHyp` is a conditional hypothesis: this file does not prove that bare 4D
Wilson theories at arbitrarily large coupling `β → ∞` satisfy the small-field saddle bound
`2 * η_sf_h + η_sf_f ≤ 11 / 720` into `gradedKPDobrushinAlpha ≤ 1 / 2` in a single or finitely many
blocking steps, nor does it bound `dressedSwapDefect4D` outside `gradedKPDobrushinAlpha < 1`.

`(UNB)` is not proved. `hoffB` is not proved. The four-dimensional continuum Yang-Mills mass gap is
not proved.
-/

set_option autoImplicit false

namespace Aperanton.KlineBlockStepToGradedKPDressedEntrance4D

open MeasureTheory Set Filter Topology
open scoped BigOperators
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.CoupledSchurExitAndDressedHeatBath4D
open Aperanton.CubicColdBoxCriterion4D
open Aperanton.CubicColdBoxEquivalence4D
open Aperanton.UnboundedCold
open Aperanton.AllTwentySimpleFamiliesComplete4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.NonlinearL3KLineLinkHaarBlockStep4D
open Aperanton.GradedKoteckyPreissDobrushinAndScopedExit4D
open Aperanton.OptimalFourDimSymBoxContraction4D

noncomputable section

/-! ## Section 1 (`KBGD1`): Concrete `KLNL3` Dressed Saddle Reference & Bulk Cancellation -/

private lemma plaquetteHolonomy4D_one {N : Fin 4 → ℕ} {G : Type*} [Group G]
    (p : Plaquette4D N) :
    plaquetteHolonomy4D (1 : Link4D N → G) p = 1 := by
  unfold plaquetteHolonomy4D
  change (1 : G) * 1 * 1⁻¹ * 1⁻¹ = 1
  group

private lemma isClosed_and_measurable_klineSmallField
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (ε : ℝ) :
    IsClosed (klineSmallFieldEvent4D G R (N := N) ε) ∧
    MeasurableSet (klineSmallFieldEvent4D G R (N := N) ε) := by
  have heq : klineSmallFieldEvent4D G R (N := N) ε =
      ⋂ p : Plaquette4D N,
        { U : Link4D N → G | (d : ℝ) - charPlaq G R (plaquetteHolonomy4D U p) ≤ ε } := by
    ext U; simp [klineSmallFieldEvent4D]
  have hcl : IsClosed (klineSmallFieldEvent4D G R (N := N) ε) := by
    rw [heq]
    refine isClosed_iInter fun p ↦ isClosed_le ?_ continuous_const
    exact continuous_const.sub ((continuous_charPlaq G R).comp (continuous_plaquetteHolonomy4D G p))
  have heq_fin : klineSmallFieldEvent4D G R (N := N) ε =
      ⋂ p ∈ (Finset.univ : Finset (Plaquette4D N)),
        { U : Link4D N → G | (d : ℝ) - charPlaq G R (plaquetteHolonomy4D U p) ≤ ε } := by
    ext U; simp [klineSmallFieldEvent4D]
  have hmeas : MeasurableSet (klineSmallFieldEvent4D G R (N := N) ε) := by
    rw [heq_fin]
    refine Finset.measurableSet_biInter Finset.univ fun p _ ↦ measurableSet_le ?_ measurable_const
    let x := p.1; let μ := p.2.1.1; let ν := p.2.1.2
    have hm_hol : Measurable (fun U : Link4D N → G ↦ plaquetteHolonomy4D U p) :=
      (((measurable_pi_apply (x, μ)).mul (measurable_pi_apply (shiftSite4D x μ, ν))).mul
        (measurable_pi_apply (shiftSite4D x ν, μ)).inv).mul (measurable_pi_apply (x, ν)).inv
    exact measurable_const.sub ((continuous_charPlaq G R).measurable.comp hm_hol)
  exact ⟨hcl, hmeas⟩

/-- **`KBGD1a` (`klineSmallFieldEvent4D_meas_pos_and_neg_empty`).** Sharp positivity/emptiness
dichotomy of `klineSmallFieldEvent4D G R ε` on `linkHaar4D G N` at `ε = 0`:
1. Whenever `0 < ε`: `(1 : Link4D N → G) ∈ klineSmallFieldEvent4D G R ε`,
   `0 < ((linkHaar4D G N) (klineSmallFieldEvent4D G R ε)).toReal`, and every continuous function
   `q : (Link4D N → G) → ℝ` strictly positive on `klineSmallFieldEvent4D G R ε` satisfies
   `0 < ∫ U in klineSmallFieldEvent4D G R ε, q U ∂(linkHaar4D G N)`;
2. Whenever `ε < 0`: `klineSmallFieldEvent4D G R ε = ∅`. -/
theorem klineSmallFieldEvent4D_meas_pos_and_neg_empty
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    (∀ {ε : ℝ}, 0 < ε →
      (1 : Link4D N → G) ∈ klineSmallFieldEvent4D G R (N := N) ε ∧
      0 < ((linkHaar4D G N) (klineSmallFieldEvent4D G R (N := N) ε)).toReal ∧
      ∀ {q : (Link4D N → G) → ℝ}, Continuous q →
        (∀ U ∈ klineSmallFieldEvent4D G R (N := N) ε, 0 < q U) →
        0 < ∫ U in klineSmallFieldEvent4D G R (N := N) ε, q U ∂(linkHaar4D G N)) ∧
    (∀ {ε : ℝ}, ε < 0 → klineSmallFieldEvent4D G R (N := N) ε = ∅) := by
  constructor
  · intro ε hε
    let O : Set (Link4D N → G) :=
      { U | ∀ p : Plaquette4D N, (d : ℝ) - charPlaq G R (plaquetteHolonomy4D U p) < ε }
    have hO_eq : O = ⋂ p : Plaquette4D N,
        { U : Link4D N → G | (d : ℝ) - charPlaq G R (plaquetteHolonomy4D U p) < ε } := by
      ext U; simp [O]
    have hO_open : IsOpen O := by
      rw [hO_eq]
      refine isOpen_iInter_of_finite fun p ↦ isOpen_lt ?_ continuous_const
      exact continuous_const.sub
        ((continuous_charPlaq G R).comp (continuous_plaquetteHolonomy4D G p))
    have h1O : (1 : Link4D N → G) ∈ O := fun p ↦ by
      rw [plaquetteHolonomy4D_one p, charPlaq_one_dim R, sub_self]
      exact hε
    have hO_sub : O ⊆ klineSmallFieldEvent4D G R (N := N) ε := fun U hU p ↦ (hU p).le
    have h1_mem : (1 : Link4D N → G) ∈ klineSmallFieldEvent4D G R (N := N) ε := hO_sub h1O
    have : (linkHaar4D G N).IsOpenPosMeasure := by unfold linkHaar4D; infer_instance
    have hmO_pos : 0 < ((linkHaar4D G N) O).toReal :=
      ENNReal.toReal_pos
        (hO_open.measure_ne_zero (linkHaar4D G N) ⟨1, h1O⟩)
        (measure_ne_top (linkHaar4D G N) O)
    have hm_le : ((linkHaar4D G N) O).toReal ≤
        ((linkHaar4D G N) (klineSmallFieldEvent4D G R (N := N) ε)).toReal :=
      ENNReal.toReal_mono (measure_ne_top (linkHaar4D G N) _) (measure_mono hO_sub)
    have hm_pos : 0 < ((linkHaar4D G N) (klineSmallFieldEvent4D G R (N := N) ε)).toReal :=
      lt_of_lt_of_le hmO_pos hm_le
    refine ⟨h1_mem, hm_pos, fun {q} hq_cont hq_pos ↦ ?_⟩
    obtain ⟨hcl, hmeas⟩ := isClosed_and_measurable_klineSmallField G R (N := N) ε
    obtain ⟨U₀, hU₀_mem, hU₀_min⟩ :=
      hcl.isCompact.exists_isMinOn ⟨1, h1_mem⟩ hq_cont.continuousOn
    have hq0_pos : 0 < q U₀ := hq_pos U₀ hU₀_mem
    have hq_int : Integrable q (linkHaar4D G N) := integrable_continuous_linkHaar4D G hq_cont
    have hge := setIntegral_mono_on (integrable_const (q U₀)) hq_int.integrableOn hmeas
      (fun U hU ↦ hU₀_min hU)
    rw [setIntegral_const, smul_eq_mul, Measure.real_def] at hge
    exact lt_of_lt_of_le (mul_pos hm_pos hq0_pos) hge
  · intro ε hε
    ext U
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hU
    let p₀ : Plaquette4D N := (0, ⟨(0, 1), by decide⟩)
    have hp₀ := hU p₀
    have hle_d : charPlaq G R (plaquetteHolonomy4D U p₀) ≤ (d : ℝ) :=
      (le_abs_self _).trans (abs_charPlaq_le_dim G R _)
    linarith

private lemma continuous_gradedKP {G : Type*} [TopologicalSpace G] (K_s : ℕ)
    (w : ∀ k : ℕ, (PatchLinkIdx k → G) → ℝ)
    (hw_cont : ∀ k ∈ Finset.Icc 1 K_s, Continuous (w k)) :
    Continuous (gradedKPPatchPotential K_s w) := by
  unfold gradedKPPatchPotential
  refine continuous_finsetSum _ fun k hk ↦ ?_
  have hkle : k ≤ K_s := (Finset.mem_Icc.mp hk).2
  simp only [hkle, ↓reduceDIte]
  exact (hw_cont k hk).comp (continuous_pi fun p ↦ continuous_apply (embedPatchIdx hkle p))

private lemma isPatchGaugeInvariant_gradedKP {G : Type*} [Group G] (K_s : ℕ)
    (w : ∀ k : ℕ, (PatchLinkIdx k → G) → ℝ)
    (hw_gi : ∀ k ∈ Finset.Icc 1 K_s, IsPatchGaugeInvariant (w k)) :
    IsPatchGaugeInvariant (gradedKPPatchPotential K_s w) := by
  intro g P
  unfold gradedKPPatchPotential
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkle : k ≤ K_s := (Finset.mem_Icc.mp hk).2
  simp only [hkle, ↓reduceDIte]
  let g_k : (Fin 4 → Fin (k + 2)) → G :=
    fun v ↦ g (fun ρ ↦ Fin.castLE (by omega) (v ρ))
  have hrestrict : (fun p : PatchLinkIdx k ↦
      patchGaugeTransform g P (embedPatchIdx hkle p)) =
      patchGaugeTransform g_k (fun q ↦ P (embedPatchIdx hkle q)) := by
    funext p
    unfold patchGaugeTransform
    dsimp only [g_k]
    congr 1
    apply congrArg (fun u ↦ (g u)⁻¹)
    funext ρ; ext
    by_cases hρ : ρ = p.2
    · subst hρ; simp only [embedPatchIdx, Function.update_self, Fin.val_castLE]
    · simp only [embedPatchIdx, Function.update_of_ne hρ, Fin.val_castLE]
  rw [hrestrict]
  exact hw_gi k hk g_k (fun q ↦ P (embedPatchIdx hkle q))

/-- Coarse Symanzik + graded Kotecký–Preiss saddle target weight
`exp(c_bulk * |Site4D M|) * dressedBoltzmann4D (charPlaq G R) β_eff c_rect
  (localPatchAction4D (gradedKPPatchPotential K_s w)) V`. -/
def klineCoarseSaddleTarget4D
    (G : Type*) [Group G] [TopologicalSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    {M : Fin 4 → ℕ} [∀ μ, NeZero (M μ)]
    (c_bulk β_eff c_rect : ℝ) (K_s : ℕ)
    (w : ∀ k : ℕ, (PatchLinkIdx k → G) → ℝ) (V : Link4D M → G) : ℝ :=
  Real.exp (c_bulk * (Fintype.card (Site4D M) : ℝ)) *
    dressedBoltzmann4D (charPlaq G R) β_eff c_rect
      (localPatchAction4D (gradedKPPatchPotential K_s w)) V

/-- Concrete `KLNL3` small-field saddle reference density on `(Link4D M → G) × (Link4D N → G)`
whose small-field integral over `klineSmallFieldEvent4D G R ε` equals
`klineCoarseSaddleTarget4D G R c_bulk β_eff c_rect K_s w V`. -/
def klineDressedSaddleRef4D
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d)
    {N M : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] [∀ μ, NeZero (M μ)]
    (c_bulk β_eff c_rect ε : ℝ) (K_s : ℕ)
    (w : ∀ k : ℕ, (PatchLinkIdx k → G) → ℝ)
    (q_fluct : (Link4D M → G) → (Link4D N → G) → ℝ)
    (V : Link4D M → G) (U : Link4D N → G) : ℝ :=
  (klineCoarseSaddleTarget4D G R c_bulk β_eff c_rect K_s w V /
      (∫ U' in klineSmallFieldEvent4D G R (N := N) ε, q_fluct V U' ∂(linkHaar4D G N))) *
    q_fluct V U

/-- **`KBGD1b` (`klineDressedSaddleRef4D_pos_gaugeInv_and_klnl3_sandwich`).** Concrete instantiation
of `KLNL3` (`klineNonlinearSaddleLogRatio_sandwich_linkHaar4D`) with `klineDressedSaddleRef4D`:
1. Automatic continuity (`hW_cont`), strict positivity (`hW_pos`, `hZg_pos`), and exact `Ω_sf(ε)`
   normalization `∫ U in Ω_sf(ε), W_ref V U dU = klineCoarseSaddleTarget4D ... V`;
2. Exact coarse gauge invariance of `klineCoarseSaddleTarget4D` whenever `w k` are patch-gauge
   invariant;
3. Exact two-sided `KLNL3` small-field and total effective-action bounds on
   `klineSmallFieldEffBoltzmann4D` and `klineBlockedEffBoltzmann4D`. -/
theorem klineDressedSaddleRef4D_pos_gaugeInv_and_klnl3_sandwich
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d)
    {N M : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] [∀ μ, NeZero (M μ)]
    (β a c_bulk β_eff c_rect : ℝ) {ε : ℝ} (hε : 0 < ε) (K_s : ℕ)
    (w : ∀ k : ℕ, (PatchLinkIdx k → G) → ℝ)
    (q_fluct : (Link4D M → G) → (Link4D N → G) → ℝ)
    (hq_cont : ∀ V, Continuous (q_fluct V))
    (hq_pos : ∀ V, ∀ U ∈ klineSmallFieldEvent4D G R (N := N) ε, 0 < q_fluct V U)
    (V : Link4D M → G) :
    Continuous (klineDressedSaddleRef4D G R (N := N) (M := M) c_bulk β_eff c_rect ε K_s w
      q_fluct V) ∧
    (∀ U ∈ klineSmallFieldEvent4D G R (N := N) ε,
      0 < klineDressedSaddleRef4D G R (N := N) (M := M) c_bulk β_eff c_rect ε K_s w q_fluct V U) ∧
    0 < klineCoarseSaddleTarget4D G R c_bulk β_eff c_rect K_s w V ∧
    (∫ U in klineSmallFieldEvent4D G R (N := N) ε,
        klineDressedSaddleRef4D G R (N := N) (M := M) c_bulk β_eff c_rect ε K_s w q_fluct V U
          ∂(linkHaar4D G N)) =
      klineCoarseSaddleTarget4D G R c_bulk β_eff c_rect K_s w V ∧
    ((∀ k ∈ Finset.Icc 1 K_s, Continuous (w k)) →
      (∀ k ∈ Finset.Icc 1 K_s, IsPatchGaugeInvariant (w k)) →
      ∀ g_c : Site4D M → G,
        klineCoarseSaddleTarget4D G R c_bulk β_eff c_rect K_s w (gaugeTransform4D g_c V) =
          klineCoarseSaddleTarget4D G R c_bulk β_eff c_rect K_s w V) ∧
    (∀ {η_sf : ℝ},
      (∀ U ∈ klineSmallFieldEvent4D G R (N := N) ε,
        |Real.log ((wilsonBoltzmann4D (charPlaq G R) β U *
          klineGlobalBlockKer4D G (charPlaq G R) a U V) /
          klineDressedSaddleRef4D G R (N := N) (M := M) c_bulk β_eff c_rect ε K_s w
            q_fluct V U)| ≤ η_sf) →
      0 < klineSmallFieldEffBoltzmann4D G R (N := N) β a ε V ∧
      Real.exp (-η_sf) * klineCoarseSaddleTarget4D G R c_bulk β_eff c_rect K_s w V ≤
        klineSmallFieldEffBoltzmann4D G R (N := N) β a ε V ∧
      klineSmallFieldEffBoltzmann4D G R (N := N) β a ε V ≤
        Real.exp η_sf * klineCoarseSaddleTarget4D G R c_bulk β_eff c_rect K_s w V ∧
      Real.log (klineCoarseSaddleTarget4D G R c_bulk β_eff c_rect K_s w V) - η_sf ≤
        Real.log (klineBlockedEffBoltzmann4D G (N := N) (charPlaq G R) β a V) ∧
      Real.log (klineBlockedEffBoltzmann4D G (N := N) (charPlaq G R) β a V) ≤
        Real.log (klineCoarseSaddleTarget4D G R c_bulk β_eff c_rect K_s w V) + η_sf +
          klineLargeFieldEffBoltzmann4D G R (N := N) β a ε V /
            klineSmallFieldEffBoltzmann4D G R (N := N) β a ε V) := by
  set W_coarse := klineCoarseSaddleTarget4D G R (M := M) c_bulk β_eff c_rect K_s w
  set W_ref := klineDressedSaddleRef4D G R (N := N) (M := M) c_bulk β_eff c_rect ε K_s w q_fluct V
  have hq_int_pos : 0 < ∫ U' in klineSmallFieldEvent4D G R (N := N) ε,
      q_fluct V U' ∂(linkHaar4D G N) :=
    ((klineSmallFieldEvent4D_meas_pos_and_neg_empty G R N).1 hε).2.2 (hq_cont V) (hq_pos V)
  have hWc_pos : 0 < W_coarse V := by
    dsimp only [W_coarse, klineCoarseSaddleTarget4D]
    unfold dressedBoltzmann4D
    exact mul_pos (Real.exp_pos _)
      (mul_pos (wilsonBoltzmann4D_pos (charPlaq G R) β_eff V) (Real.exp_pos _))
  have hW_cont : Continuous W_ref := by
    dsimp only [W_ref, klineDressedSaddleRef4D]
    exact continuous_const.mul (hq_cont V)
  have hW_pos : ∀ U ∈ klineSmallFieldEvent4D G R (N := N) ε, 0 < W_ref U := fun U hU ↦ by
    dsimp only [W_ref, klineDressedSaddleRef4D]
    exact mul_pos (div_pos hWc_pos hq_int_pos) (hq_pos V U hU)
  have hZg_eq : (∫ U in klineSmallFieldEvent4D G R (N := N) ε, W_ref U ∂(linkHaar4D G N)) =
      W_coarse V := by
    dsimp only [W_ref, klineDressedSaddleRef4D]
    rw [MeasureTheory.integral_const_mul]
    exact div_mul_cancel₀ (W_coarse V) hq_int_pos.ne'
  have hZg_pos : 0 < ∫ U in klineSmallFieldEvent4D G R (N := N) ε, W_ref U ∂(linkHaar4D G N) := by
    rw [hZg_eq]; exact hWc_pos
  have hgi : (∀ k ∈ Finset.Icc 1 K_s, Continuous (w k)) →
      (∀ k ∈ Finset.Icc 1 K_s, IsPatchGaugeInvariant (w k)) →
      ∀ g_c : Site4D M → G, W_coarse (gaugeTransform4D g_c V) = W_coarse V := by
    intro hw_cont hw_gi g_c
    dsimp only [W_coarse, klineCoarseSaddleTarget4D]
    have hΦ_cont := continuous_gradedKP K_s w hw_cont
    have hΦ_gi := isPatchGaugeInvariant_gradedKP K_s w hw_gi
    have hloc_gi : ∀ U' : Link4D M → G,
        localPatchAction4D (gradedKPPatchPotential K_s w) (gaugeTransform4D g_c U') =
          localPatchAction4D (gradedKPPatchPotential K_s w) U' := fun U' ↦ by
      unfold localPatchAction4D
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [patchAt4D_gaugeTransform_eq, hΦ_gi]
    have hdr := (dressedBoltzmann4D_continuous_gauge_and_shift_invariant G
      (continuous_charPlaq G R) (charPlaq_conj G R) β_eff c_rect
      (continuous_localPatchAction4D hΦ_cont)).2.1 g_c hloc_gi V
    rw [hdr]
  refine ⟨hW_cont, hW_pos, hWc_pos, hZg_eq, hgi, fun {η_sf} hrem ↦ ?_⟩
  obtain ⟨hsf_pos, hlog_rat, hlb, hub⟩ :=
    klineNonlinearSaddleLogRatio_sandwich_linkHaar4D G R (N := N) (M := M) β a ε V W_ref
      hW_cont hW_pos hZg_pos hrem
  rw [hZg_eq] at hlog_rat hlb hub
  have hrat_pos : 0 < klineSmallFieldEffBoltzmann4D G R (N := N) β a ε V / W_coarse V :=
    div_pos hsf_pos hWc_pos
  have habs := abs_le.mp hlog_rat
  have hexp_lb : Real.exp (-η_sf) * W_coarse V ≤
      klineSmallFieldEffBoltzmann4D G R (N := N) β a ε V := by
    have h1 := Real.exp_le_exp.mpr habs.1
    rw [Real.exp_log hrat_pos] at h1
    exact (le_div_iff₀ hWc_pos).mp h1
  have hexp_ub : klineSmallFieldEffBoltzmann4D G R (N := N) β a ε V ≤
      Real.exp η_sf * W_coarse V := by
    have h2 := Real.exp_le_exp.mpr habs.2
    rw [Real.exp_log hrat_pos] at h2
    exact (div_le_iff₀ hWc_pos).mp h2
  exact ⟨hsf_pos, hexp_lb, hexp_ub, hlb, hub⟩

private lemma dressedPartition4D_pos_aux
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (β c_rect : ℝ) {K_poly : (Link4D N → G) → ℝ} (hK : Continuous K_poly) :
    0 < dressedPartition4D G s β c_rect N K_poly ∧
    Integrable (dressedBoltzmann4D (N := N) s β c_rect K_poly) (linkHaar4D G N) := by
  have hcont := (dressedBoltzmann4D_continuous_gauge_and_shift_invariant G hs hs_conj
    β c_rect hK).1
  have hint := integrable_continuous_linkHaar4D G hcont
  obtain ⟨V₀, _, hV₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont.continuousOn
  have hpos₀ : 0 < dressedBoltzmann4D s β c_rect K_poly V₀ :=
    mul_pos (wilsonBoltzmann4D_pos s β V₀) (Real.exp_pos _)
  have hge := integral_mono (integrable_const _) hint (fun V ↦ hV₀ (Set.mem_univ V))
  simp only [integral_const, probReal_univ, one_smul] at hge
  exact ⟨lt_of_lt_of_le hpos₀ hge, hint⟩

private lemma card_site4D_boxFull_eq_two_boxHalf (L : ℕ) [NeZero L] :
    (Fintype.card (Site4D (boxFull4D L)) : ℝ) =
      2 * (Fintype.card (Site4D (boxHalf4D L)) : ℝ) := by
  have hh0 : boxHalf4D L 0 = L := rfl
  have hh1 : boxHalf4D L 1 = 2 * L := rfl
  have hh2 : boxHalf4D L 2 = 2 * L := rfl
  have hh3 : boxHalf4D L 3 = 2 * L := rfl
  have hf0 : boxFull4D L 0 = 2 * L := rfl
  have hf1 : boxFull4D L 1 = 2 * L := rfl
  have hf2 : boxFull4D L 2 = 2 * L := rfl
  have hf3 : boxFull4D L 3 = 2 * L := rfl
  rw [card_site4D, card_site4D, Fin.prod_univ_four, Fin.prod_univ_four,
    hh0, hh1, hh2, hh3, hf0, hf1, hf2, hf3]
  push_cast; ring

/-- **`KBGD1c` (`klineBulkCancel_swapDefect_to_dressedSwapDefect4D`).** Exact bulk-free-energy
cancellation (`2 * |Site4D (boxHalf4D L)| = |Site4D (boxFull4D L)|`) under `KLNL1` + `KLNL2` +
`KLNL3` from fine side `3 * L` to coarse side `L` (`[NeZero L]`, `0 ≤ β`, `0 < ε`) for arbitrary
`c_bulk : ℝ`:
1. **Pointwise `Z_lf / Z_sf` transfer:** If `∀ V_h, Z_eff_h^{lf}(V_h) / Z_eff_h^{sf}(V_h) ≤ ρ_lf_h`,
   then `swapDefect4D G (charPlaq G R) β (3 * L) ≤ dressedSwapDefect4D ... L +
   2 * η_sf_h + η_sf_f + 2 * ρ_lf_h` (no large-field upper bound needed on `boxFull4D`!);
2. **Global coarse-average `KLNL2` transfer:** If `(∫ V_h, Z_eff_h^{lf}(V_h) dV_h) / Z_fine_h ≤
   δ_lf_h` with `δ_lf_h < 1`, then `swapDefect4D G (charPlaq G R) β (3 * L) ≤
   dressedSwapDefect4D ... L + 2 * η_sf_h + η_sf_f - 2 * log(1 - δ_lf_h)`. -/
theorem klineBulkCancel_swapDefect_to_dressedSwapDefect4D
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d)
    (L : ℕ) [NeZero L] {β : ℝ} (hβ : 0 ≤ β)
    (a c_bulk β_eff c_rect : ℝ) {ε : ℝ} (hε : 0 < ε) (K_s : ℕ)
    (w : ∀ k : ℕ, (PatchLinkIdx k → G) → ℝ)
    (hw_cont : ∀ k ∈ Finset.Icc 1 K_s, Continuous (w k))
    (q_h : (Link4D (boxHalf4D L) → G) → (Link4D (boxHalf4D (3 * L)) → G) → ℝ)
    (hqh_cont : ∀ V, Continuous (q_h V))
    (hqh_pos : ∀ V, ∀ U ∈ klineSmallFieldEvent4D G R (N := boxHalf4D (3 * L)) ε, 0 < q_h V U)
    (q_f : (Link4D (boxFull4D L) → G) → (Link4D (boxFull4D (3 * L)) → G) → ℝ)
    (hqf_cont : ∀ V, Continuous (q_f V))
    (hqf_pos : ∀ V, ∀ U ∈ klineSmallFieldEvent4D G R (N := boxFull4D (3 * L)) ε, 0 < q_f V U)
    {η_sf_h η_sf_f : ℝ}
    (hrem_h : ∀ (V : Link4D (boxHalf4D L) → G),
      ∀ U ∈ klineSmallFieldEvent4D G R (N := boxHalf4D (3 * L)) ε,
        |Real.log ((wilsonBoltzmann4D (charPlaq G R) β U *
          klineGlobalBlockKer4D G (charPlaq G R) a U V) /
          klineDressedSaddleRef4D G R (N := boxHalf4D (3 * L)) (M := boxHalf4D L)
            c_bulk β_eff c_rect ε K_s w q_h V U)| ≤ η_sf_h)
    (hrem_f : ∀ (V : Link4D (boxFull4D L) → G),
      ∀ U ∈ klineSmallFieldEvent4D G R (N := boxFull4D (3 * L)) ε,
        |Real.log ((wilsonBoltzmann4D (charPlaq G R) β U *
          klineGlobalBlockKer4D G (charPlaq G R) a U V) /
          klineDressedSaddleRef4D G R (N := boxFull4D (3 * L)) (M := boxFull4D L)
            c_bulk β_eff c_rect ε K_s w q_f V U)| ≤ η_sf_f) :
    (∀ {ρ_lf_h : ℝ},
      (∀ V : Link4D (boxHalf4D L) → G,
        klineLargeFieldEffBoltzmann4D G R (N := boxHalf4D (3 * L)) β a ε V /
          klineSmallFieldEffBoltzmann4D G R (N := boxHalf4D (3 * L)) β a ε V ≤ ρ_lf_h) →
      swapDefect4D G (charPlaq G R) β (3 * L) ≤
        dressedSwapDefect4D G (charPlaq G R) β_eff c_rect L
          (localPatchAction4D (N := boxHalf4D L) (gradedKPPatchPotential K_s w))
          (localPatchAction4D (N := boxFull4D L) (gradedKPPatchPotential K_s w)) +
          2 * η_sf_h + η_sf_f + 2 * ρ_lf_h) ∧
    (∀ {δ_lf_h : ℝ}, δ_lf_h < 1 →
      ((∫ V : Link4D (boxHalf4D L) → G,
          klineLargeFieldEffBoltzmann4D G R (N := boxHalf4D (3 * L)) β a ε V
            ∂(linkHaar4D G (boxHalf4D L))) /
        wilsonPartition4D G (charPlaq G R) β (boxHalf4D (3 * L)) ≤ δ_lf_h) →
      swapDefect4D G (charPlaq G R) β (3 * L) ≤
        dressedSwapDefect4D G (charPlaq G R) β_eff c_rect L
          (localPatchAction4D (N := boxHalf4D L) (gradedKPPatchPotential K_s w))
          (localPatchAction4D (N := boxFull4D L) (gradedKPPatchPotential K_s w)) +
          2 * η_sf_h + η_sf_f - 2 * Real.log (1 - δ_lf_h)) := by
  set Φ_h := localPatchAction4D (N := boxHalf4D L) (gradedKPPatchPotential K_s w)
  set Φ_f := localPatchAction4D (N := boxFull4D L) (gradedKPPatchPotential K_s w)
  have hL_pos : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have h3L_pos : 0 < 3 * L := by omega
  have hNM_h : ∀ μ : Fin 4, boxHalf4D (3 * L) μ = 3 * boxHalf4D L μ := fun μ ↦ by
    fin_cases μ <;> simp [boxHalf4D] <;> ring
  have hNM_f : ∀ μ : Fin 4, boxFull4D (3 * L) μ = 3 * boxFull4D L μ := fun μ ↦ by
    fin_cases μ <;> simp [boxFull4D] <;> ring
  have hs_cont := continuous_charPlaq G R
  have hs_conj := charPlaq_conj G R
  have hs_inv := charPlaq_inv G R
  have hΦ_cont := continuous_gradedKP K_s w hw_cont
  obtain ⟨hZdh_pos, hWdh_int⟩ := dressedPartition4D_pos_aux G hs_cont hs_conj β_eff c_rect
    (N := boxHalf4D L) (continuous_localPatchAction4D hΦ_cont)
  obtain ⟨hZdf_pos, hWdf_int⟩ := dressedPartition4D_pos_aux G hs_cont hs_conj β_eff c_rect
    (N := boxFull4D L) (continuous_localPatchAction4D hΦ_cont)
  have hZwh_pos := wilsonPartition4D_pos G hs_cont β (boxHalf4D (3 * L))
  have hZwf_pos := wilsonPartition4D_pos G hs_cont β (boxFull4D (3 * L))
  have hmom0_h : ∀ p : Plaquette4D (boxHalf4D (3 * L)),
      ymExpect4D G (charPlaq G R) β (boxHalf4D (3 * L))
        (fun U ↦ Real.exp (0 * ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D U p)))) ≤ 1 :=
    fun _ ↦ by simp only [zero_mul, Real.exp_zero, ymExpect4D, mul_one]
               exact (div_self hZwh_pos.ne').le
  have hmom0_f : ∀ p : Plaquette4D (boxFull4D (3 * L)),
      ymExpect4D G (charPlaq G R) β (boxFull4D (3 * L))
        (fun U ↦ Real.exp (0 * ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D U p)))) ≤ 1 :=
    fun _ ↦ by simp only [zero_mul, Real.exp_zero, ymExpect4D, mul_one]
               exact (div_self hZwf_pos.ne').le
  have hpart_h := (klineGlobal_markov_partition_and_coarseGaugeInv_linkHaar4D G hNM_h
    hs_cont hs_conj hs_inv β a (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)).2.2.2.2.1
  have hpart_f := (klineGlobal_markov_partition_and_coarseGaugeInv_linkHaar4D G hNM_f
    hs_cont hs_conj hs_inv β a (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)).2.2.2.2.1
  have hraw_cont : ∀ (Nf Mc : Fin 4 → ℕ) (b : Link4D Mc),
      Continuous (fun U : Link4D Nf → G ↦ raw3LinkLineProd4D (M := Mc) U b) := by
    intro Nf Mc b
    unfold raw3LinkLineProd4D
    set x0 : Site4D Nf := fun ν ↦ ((3 * (b.1 ν).val : ℕ) : ZMod (Nf ν))
    set x1 : Site4D Nf := shiftSite4D x0 b.2
    set x2 : Site4D Nf := shiftSite4D x1 b.2
    exact ((continuous_apply (x0, b.2)).mul (continuous_apply (x1, b.2))).mul
      (continuous_apply (x2, b.2))
  -- Continuity of `klineBlockedEffBoltzmann4D` on coarse configurations
  have hZeff_cont : ∀ (Nf Mc : Fin 4 → ℕ) [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Mc μ)],
      Continuous (klineBlockedEffBoltzmann4D G (N := Nf) (M := Mc) (charPlaq G R) β a) := by
    intro Nf Mc _ _
    unfold klineBlockedEffBoltzmann4D klineGlobalBlockKer4D
    refine continuous_integral_compact (linkHaar4D G Nf) _ ?_
    refine ((continuous_wilsonBoltzmann4D G (N := Nf) hs_cont β).comp continuous_snd).mul ?_
    refine continuous_finsetProd Finset.univ fun b _ ↦ ?_
    exact (Real.continuous_exp.comp (continuous_const.mul (hs_cont.comp
      (((continuous_apply b).comp continuous_fst).inv.mul
        ((hraw_cont Nf Mc b).comp continuous_snd))))).div_const _
  have hZeff_h_int := integrable_continuous_linkHaar4D G
    (hZeff_cont (boxHalf4D (3 * L)) (boxHalf4D L))
  have hZeff_f_int := integrable_continuous_linkHaar4D G
    (hZeff_cont (boxFull4D (3 * L)) (boxFull4D L))
  -- Lower bound on `log Z_fine(boxFull4D (3 * L))` (shared across both parts, 0 LF loss!)
  have hfull_lb : c_bulk * (Fintype.card (Site4D (boxFull4D L)) : ℝ) +
        Real.log (dressedPartition4D G (charPlaq G R) β_eff c_rect (boxFull4D L) Φ_f) - η_sf_f ≤
      Real.log (wilsonPartition4D G (charPlaq G R) β (boxFull4D (3 * L))) := by
    have hpt : ∀ V : Link4D (boxFull4D L) → G,
        (Real.exp (-η_sf_f) * Real.exp (c_bulk * (Fintype.card (Site4D (boxFull4D L)) : ℝ))) *
          dressedBoltzmann4D (charPlaq G R) β_eff c_rect Φ_f V ≤
        klineBlockedEffBoltzmann4D G (N := boxFull4D (3 * L)) (charPlaq G R) β a V := by
      intro V
      have hsnd := (klineDressedSaddleRef4D_pos_gaugeInv_and_klnl3_sandwich G R
        (N := boxFull4D (3 * L)) (M := boxFull4D L) β a c_bulk β_eff c_rect hε K_s w q_f
        hqf_cont hqf_pos V).2.2.2.2.2 (hrem_f V)
      have hsplit := (klineSmallLargeSplit_and_couplingFree_tailBound_linkHaar4D G R
        (N := boxFull4D (3 * L)) (M := boxFull4D L) β a ε le_rfl hmom0_f V).2.2
      have h1 : Real.exp (-η_sf_f) *
            (Real.exp (c_bulk * (Fintype.card (Site4D (boxFull4D L)) : ℝ)) *
              dressedBoltzmann4D (charPlaq G R) β_eff c_rect Φ_f V) ≤
          klineSmallFieldEffBoltzmann4D G R (N := boxFull4D (3 * L)) β a ε V := hsnd.2.1
      linarith [hsplit.1, hsplit.2.2.1]
    have hint_le := integral_mono (hWdf_int.const_mul _) hZeff_f_int hpt
    rw [integral_const_mul, hpart_f] at hint_le
    change (Real.exp (-η_sf_f) * Real.exp (c_bulk * (Fintype.card (Site4D (boxFull4D L)) : ℝ))) *
        dressedPartition4D G (charPlaq G R) β_eff c_rect (boxFull4D L) Φ_f ≤
      wilsonPartition4D G (charPlaq G R) β (boxFull4D (3 * L)) at hint_le
    have hlhs_pos : 0 < (Real.exp (-η_sf_f) *
        Real.exp (c_bulk * (Fintype.card (Site4D (boxFull4D L)) : ℝ))) *
        dressedPartition4D G (charPlaq G R) β_eff c_rect (boxFull4D L) Φ_f :=
      mul_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)) hZdf_pos
    have hlog := Real.log_le_log hlhs_pos hint_le
    rw [Real.log_mul (mul_pos (Real.exp_pos _) (Real.exp_pos _)).ne' hZdf_pos.ne',
      Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos _).ne',
      Real.log_exp, Real.log_exp] at hlog
    linarith
  have hvol_eq := card_site4D_boxFull_eq_two_boxHalf L
  have hsw_def := swapDefect4D_of_nonneg G (charPlaq G R) hβ h3L_pos
  constructor
  · -- Part 1: Pointwise `Z_lf / Z_sf ≤ ρ_lf_h`
    intro ρ_lf_h hρ_lf
    have hpt_h : ∀ V : Link4D (boxHalf4D L) → G,
        klineBlockedEffBoltzmann4D G (N := boxHalf4D (3 * L)) (charPlaq G R) β a V ≤
          (Real.exp (η_sf_h + ρ_lf_h) *
            Real.exp (c_bulk * (Fintype.card (Site4D (boxHalf4D L)) : ℝ))) *
            dressedBoltzmann4D (charPlaq G R) β_eff c_rect Φ_h V := by
      intro V
      have hsnd_full := klineDressedSaddleRef4D_pos_gaugeInv_and_klnl3_sandwich G R
        (N := boxHalf4D (3 * L)) (M := boxHalf4D L) β a c_bulk β_eff c_rect hε K_s w q_h
        hqh_cont hqh_pos V
      have hWc_pos := hsnd_full.2.2.1
      have hsnd := hsnd_full.2.2.2.2.2 (hrem_h V)
      have hZeff_pos := (klineGlobal_markov_partition_and_coarseGaugeInv_linkHaar4D G hNM_h
        hs_cont hs_conj hs_inv β a (fun _ ↦ 1) (fun _ ↦ 1) V).2.2.1
      have hlog_ub : Real.log
            (klineBlockedEffBoltzmann4D G (N := boxHalf4D (3 * L)) (charPlaq G R) β a V) ≤
          Real.log (klineCoarseSaddleTarget4D G R c_bulk β_eff c_rect K_s w V) +
            (η_sf_h + ρ_lf_h) := by
        linarith [hsnd.2.2.2.2, hρ_lf V]
      have hexp := Real.exp_le_exp.mpr hlog_ub
      rw [Real.exp_log hZeff_pos, Real.exp_add, Real.exp_log hWc_pos] at hexp
      dsimp only [klineCoarseSaddleTarget4D] at hexp
      linarith
    have hint_h := integral_mono hZeff_h_int (hWdh_int.const_mul _) hpt_h
    rw [hpart_h, integral_const_mul] at hint_h
    change wilsonPartition4D G (charPlaq G R) β (boxHalf4D (3 * L)) ≤
        (Real.exp (η_sf_h + ρ_lf_h) *
          Real.exp (c_bulk * (Fintype.card (Site4D (boxHalf4D L)) : ℝ))) *
          dressedPartition4D G (charPlaq G R) β_eff c_rect (boxHalf4D L) Φ_h at hint_h
    have hlog_h := Real.log_le_log hZwh_pos hint_h
    rw [Real.log_mul (mul_pos (Real.exp_pos _) (Real.exp_pos _)).ne' hZdh_pos.ne',
      Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos _).ne',
      Real.log_exp, Real.log_exp] at hlog_h
    rw [hsw_def]
    unfold dressedSwapDefect4D
    rw [hvol_eq] at hfull_lb
    linarith
  · -- Part 2: Coarse-averaged `KLNL2` large-field bound `(∫ V, Z_lf dV) / Z_fine ≤ δ_lf_h < 1`
    intro δ_lf_h hδ_lt1 hlf_avg
    have h1m_pos : 0 < 1 - δ_lf_h := sub_pos.mpr hδ_lt1
    have hlf_le : (∫ V : Link4D (boxHalf4D L) → G,
          klineLargeFieldEffBoltzmann4D G R (N := boxHalf4D (3 * L)) β a ε V
            ∂(linkHaar4D G (boxHalf4D L))) ≤
        δ_lf_h * wilsonPartition4D G (charPlaq G R) β (boxHalf4D (3 * L)) :=
      (div_le_iff₀ hZwh_pos).mp hlf_avg
    have hZlf_eq : (fun V : Link4D (boxHalf4D L) → G ↦
          klineLargeFieldEffBoltzmann4D G R (N := boxHalf4D (3 * L)) β a ε V) =
        fun V ↦ klineBlockedEffBoltzmann4D G (N := boxHalf4D (3 * L)) (charPlaq G R) β a V -
          klineSmallFieldEffBoltzmann4D G R (N := boxHalf4D (3 * L)) β a ε V := by
      funext V
      have hsp := (klineSmallLargeSplit_and_couplingFree_tailBound_linkHaar4D G R
        (N := boxHalf4D (3 * L)) (M := boxHalf4D L) β a ε le_rfl hmom0_h V).2.2.1
      linarith
    have hZsf_cont : Continuous (fun V : Link4D (boxHalf4D L) → G ↦
        klineSmallFieldEffBoltzmann4D G R (N := boxHalf4D (3 * L)) β a ε V) := by
      unfold klineSmallFieldEffBoltzmann4D klineGlobalBlockKer4D
      refine continuous_integral_compact
        ((linkHaar4D G (boxHalf4D (3 * L))).restrict
          (klineSmallFieldEvent4D G R (N := boxHalf4D (3 * L)) ε)) _ ?_
      refine ((continuous_wilsonBoltzmann4D G (N := boxHalf4D (3 * L)) hs_cont β).comp
        continuous_snd).mul ?_
      refine continuous_finsetProd Finset.univ fun b _ ↦ ?_
      exact (Real.continuous_exp.comp (continuous_const.mul (hs_cont.comp
        (((continuous_apply b).comp continuous_fst).inv.mul
          ((hraw_cont (boxHalf4D (3 * L)) (boxHalf4D L) b).comp continuous_snd))))).div_const _
    have hZsf_int := integrable_continuous_linkHaar4D G hZsf_cont
    have hZlf_int : Integrable (fun V : Link4D (boxHalf4D L) → G ↦
        klineLargeFieldEffBoltzmann4D G R (N := boxHalf4D (3 * L)) β a ε V)
        (linkHaar4D G (boxHalf4D L)) := by
      rw [hZlf_eq]; exact hZeff_h_int.sub hZsf_int
    have hpt_sf : ∀ V : Link4D (boxHalf4D L) → G,
        klineSmallFieldEffBoltzmann4D G R (N := boxHalf4D (3 * L)) β a ε V ≤
          (Real.exp η_sf_h * Real.exp (c_bulk * (Fintype.card (Site4D (boxHalf4D L)) : ℝ))) *
            dressedBoltzmann4D (charPlaq G R) β_eff c_rect Φ_h V := by
      intro V
      have hsnd := (klineDressedSaddleRef4D_pos_gaugeInv_and_klnl3_sandwich G R
        (N := boxHalf4D (3 * L)) (M := boxHalf4D L) β a c_bulk β_eff c_rect hε K_s w q_h
        hqh_cont hqh_pos V).2.2.2.2.2 (hrem_h V)
      have h2 := hsnd.2.2.1
      dsimp only [klineCoarseSaddleTarget4D] at h2
      linarith
    have hint_sf := integral_mono hZsf_int (hWdh_int.const_mul _) hpt_sf
    rw [integral_const_mul] at hint_sf
    change (∫ V : Link4D (boxHalf4D L) → G,
        klineSmallFieldEffBoltzmann4D G R (N := boxHalf4D (3 * L)) β a ε V
          ∂(linkHaar4D G (boxHalf4D L))) ≤
      (Real.exp η_sf_h * Real.exp (c_bulk * (Fintype.card (Site4D (boxHalf4D L)) : ℝ))) *
        dressedPartition4D G (charPlaq G R) β_eff c_rect (boxHalf4D L) Φ_h at hint_sf
    have htot_split : wilsonPartition4D G (charPlaq G R) β (boxHalf4D (3 * L)) =
        (∫ V, klineSmallFieldEffBoltzmann4D G R (N := boxHalf4D (3 * L)) β a ε V
          ∂(linkHaar4D G (boxHalf4D L))) +
        (∫ V, klineLargeFieldEffBoltzmann4D G R (N := boxHalf4D (3 * L)) β a ε V
          ∂(linkHaar4D G (boxHalf4D L))) := by
      rw [← hpart_h, ← integral_add hZsf_int hZlf_int]
      refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
      exact (klineSmallLargeSplit_and_couplingFree_tailBound_linkHaar4D G R
        (N := boxHalf4D (3 * L)) (M := boxHalf4D L) β a ε le_rfl hmom0_h V).2.2.1
    have hmul_1m : (1 - δ_lf_h) * wilsonPartition4D G (charPlaq G R) β (boxHalf4D (3 * L)) ≤
        (Real.exp η_sf_h * Real.exp (c_bulk * (Fintype.card (Site4D (boxHalf4D L)) : ℝ))) *
          dressedPartition4D G (charPlaq G R) β_eff c_rect (boxHalf4D L) Φ_h := by
      linarith
    have hlog_1m := Real.log_le_log (mul_pos h1m_pos hZwh_pos) hmul_1m
    rw [Real.log_mul h1m_pos.ne' hZwh_pos.ne',
      Real.log_mul (mul_pos (Real.exp_pos _) (Real.exp_pos _)).ne' hZdh_pos.ne',
      Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos _).ne',
      Real.log_exp, Real.log_exp] at hlog_1m
    rw [hsw_def]
    unfold dressedSwapDefect4D
    rw [hvol_eq] at hfull_lb
    linarith

/-! ## Section 2 (`KBGD2`): All-20-Family Hypothesis-Free `KLNL2` Large-Field Tail Bound -/

/-- **`KBGD2` (`faithfulCarrier_klineLargeField_tail_evenBox`).** Discharges `KLNL2`'s
single-plaquette exponential moment premise `hmom` across all 20 simple Lie families
(`FaithfulGaugeCarrier G d`) on every even 4D torus `N μ = 2 * n μ` (`1 ≤ β`, `0 ≤ θ ≤ β`),
yielding hypothesis-free `Z_eff^{lf}` upper bounds generally and specialized to
`boxFull4D (3 * L)` (`7776 * L^4`) and `boxHalf4D (6 * L_half)` (`3888 * (2 * L_half)^4`). -/
theorem faithfulCarrier_klineLargeField_tail_evenBox
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) :
    (∀ {N M : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] [∀ μ, NeZero (M μ)]
      (n : Fin 4 → ℕ), (∀ μ, N μ = 2 * n μ) →
      ∀ {β θ : ℝ} (a ε : ℝ), 1 ≤ β → 0 ≤ θ → θ ≤ β →
      ((∫ V' : Link4D M → G,
          klineLargeFieldEffBoltzmann4D G F.rep (N := N) β a ε V' ∂(linkHaar4D G M)) /
        wilsonPartition4D G F.wilsonPlaq β N ≤
        (Fintype.card (Plaquette4D N) : ℝ) * (carrierRateConst d * β ^ (d * d * 16)) *
          Real.exp (-(θ * ε)))) ∧
    (∀ (L : ℕ) [NeZero L] {β θ : ℝ} (a ε : ℝ), 1 ≤ β → 0 ≤ θ → θ ≤ β →
      ((∫ V' : Link4D (boxFull4D L) → G,
          klineLargeFieldEffBoltzmann4D G F.rep (N := boxFull4D (3 * L)) β a ε V'
            ∂(linkHaar4D G (boxFull4D L))) /
        wilsonPartition4D G F.wilsonPlaq β (boxFull4D (3 * L)) ≤
        (7776 * (L : ℝ) ^ 4) * (carrierRateConst d * β ^ (d * d * 16)) *
          Real.exp (-(θ * ε)))) ∧
    (∀ (L_half : ℕ) [NeZero L_half] {β θ : ℝ} (a ε : ℝ), 1 ≤ β → 0 ≤ θ → θ ≤ β →
      ((∫ V' : Link4D (boxHalf4D (2 * L_half)) → G,
          klineLargeFieldEffBoltzmann4D G F.rep (N := boxHalf4D (6 * L_half)) β a ε V'
            ∂(linkHaar4D G (boxHalf4D (2 * L_half)))) /
        wilsonPartition4D G F.wilsonPlaq β (boxHalf4D (6 * L_half)) ≤
        (3888 * ((2 * L_half : ℕ) : ℝ) ^ 4) * (carrierRateConst d * β ^ (d * d * 16)) *
          Real.exp (-(θ * ε)))) := by
  have hgen : ∀ {N M : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] [∀ μ, NeZero (M μ)]
      (n : Fin 4 → ℕ), (∀ μ, N μ = 2 * n μ) →
      ∀ {β θ : ℝ} (a ε : ℝ), 1 ≤ β → 0 ≤ θ → θ ≤ β →
      ((∫ V' : Link4D M → G,
          klineLargeFieldEffBoltzmann4D G F.rep (N := N) β a ε V' ∂(linkHaar4D G M)) /
        wilsonPartition4D G F.wilsonPlaq β N ≤
        (Fintype.card (Plaquette4D N) : ℝ) * (carrierRateConst d * β ^ (d * d * 16)) *
          Real.exp (-(θ * ε))) := by
    intro N M _ _ n hN β θ a ε hβ1 hθ0 hθβ
    have hplaq : F.wilsonPlaq = charPlaq G F.rep := rfl
    have hmom : ∀ p : Plaquette4D N,
        ymExpect4D G (charPlaq G F.rep) β N
          (fun U ↦ Real.exp (θ * ((d : ℝ) - charPlaq G F.rep (plaquetteHolonomy4D U p)))) ≤
        carrierRateConst d * β ^ (d * d * 16) := by
      intro p
      have h1 := (faithfulGaugeCarrier_multiPlaq_exp_deficit_le_evenBox F).2
        (N := N) n hN hβ1 hθ0 hθβ (plaqTransverseClass p) {p}
        (fun q hq ↦ by rw [Finset.mem_singleton.mp hq])
      simp only [Finset.prod_singleton, Finset.card_singleton, pow_one, hplaq] at h1
      exact h1
    rw [hplaq]
    exact (klineSmallLargeSplit_and_couplingFree_tailBound_linkHaar4D G F.rep
      (N := N) (M := M) β a ε hθ0 hmom (fun _ ↦ 1)).2.2.2.2.2.2
  refine ⟨hgen, fun L _ {β θ} a ε hβ1 hθ0 hθβ ↦ ?_, fun L_half _ {β θ} a ε hβ1 hθ0 hθβ ↦ ?_⟩
  · have hN_ev : ∀ μ : Fin 4, boxFull4D (3 * L) μ = 2 * (3 * L) := fun μ ↦ by
      fin_cases μ <;> rfl
    have hb := hgen (N := boxFull4D (3 * L)) (M := boxFull4D L) (fun _ ↦ 3 * L) hN_ev a ε
      hβ1 hθ0 hθβ
    have hcard : (Fintype.card (Plaquette4D (boxFull4D (3 * L))) : ℝ) = 7776 * (L : ℝ) ^ 4 := by
      rw [card_plaquette4D_full (3 * L)]; push_cast; ring
    rwa [hcard] at hb
  · let n_h : Fin 4 → ℕ := ![3 * L_half, 6 * L_half, 6 * L_half, 6 * L_half]
    have hN_ev : ∀ μ : Fin 4, boxHalf4D (6 * L_half) μ = 2 * n_h μ := fun μ ↦ by
      (fin_cases μ <;> simp [boxHalf4D, n_h]); ring
    have hb := hgen (N := boxHalf4D (6 * L_half)) (M := boxHalf4D (2 * L_half)) n_h hN_ev a ε
      hβ1 hθ0 hθβ
    have hcard : (Fintype.card (Plaquette4D (boxHalf4D (6 * L_half))) : ℝ) =
        3888 * ((2 * L_half : ℕ) : ℝ) ^ 4 := by
      rw [card_plaquette4D_half (6 * L_half)]; push_cast; ring
    rwa [hcard] at hb

/-! ## Section 3 (`KBGD3`): Graded Dobrushin Cold Base at Every `L ≥ 128 K_s²` & `1 / 45` Weld -/

/-- **`KBGD3a` (`gradedKP_dressedSwapDefect_cold_of_sq_margin`).** For **every** cutoff `2 ≤ K_s`
and **every** box side `L ≥ 128 * K_s ^ 2` (`[NeZero L]`, including `L = 512` at `K_s = 2`),
`gradedKPDobrushinAlpha b β_eff c_rect A ρ ≤ 1 / 2` forces
`|dressedSwapDefect4D G s β_eff c_rect L (localPatchAction4D (gradedKPPatchPotential K_s w)) ...|
≤ 1 / 160` unconditionally via `DDB5b` (`abs_dressedSwapDefect4D_local_le_inv160`). -/
theorem gradedKP_dressedSwapDefect_cold_of_sq_margin
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {K_s L : ℕ} [NeZero L] (hK2 : 2 ≤ K_s) (hL : 128 * K_s ^ 2 ≤ L)
    {s : G → ℝ} (hs : Continuous s) {b : ℝ} (hb : ∀ g, |s g| ≤ b)
    (β_eff c_rect : ℝ) {A ρ : ℝ} (hA : 0 ≤ A) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (halpha : gradedKPDobrushinAlpha b β_eff c_rect A ρ ≤ 1 / 2)
    (w : ∀ k : ℕ, (PatchLinkIdx k → G) → ℝ)
    (hw_cont : ∀ k ∈ Finset.Icc 1 K_s, Continuous (w k))
    (hw_bd : ∀ k ∈ Finset.Icc 1 K_s, ∀ P, |w k P| ≤ A * ρ ^ k) :
    |dressedSwapDefect4D G s β_eff c_rect L
      (localPatchAction4D (N := boxHalf4D L) (gradedKPPatchPotential K_s w))
      (localPatchAction4D (N := boxFull4D L) (gradedKPPatchPotential K_s w))| ≤ 1 / 160 := by
  have hb0 : 0 ≤ b := (abs_nonneg _).trans (hb 1)
  have h1m : 0 < 1 - ρ := sub_pos.mpr hρ1
  have h6K : 6 * K_s ≤ L := by nlinarith
  have hΦ_cont := continuous_gradedKP K_s w hw_cont
  obtain ⟨d_Φ, hd_nn, hosc, hd_sum, hΦ_sup⟩ :=
    gradedKPPatchPotential_oscBound K_s hA hρ0 hρ1 w hw_bd
  have hD : 48 * b * |β_eff| + 144 * b * |c_rect| + ∑ i : PatchLinkIdx K_s, d_Φ i ≤ 20 := by
    unfold gradedKPDobrushinAlpha at halpha
    have hp1 : 0 ≤ 18 * b * |β_eff| := by positivity
    have hp2 : 0 ≤ 90 * b * |c_rect| := by positivity
    have hp3 : 0 ≤ 82575360 * A * ρ / (1 - ρ) ^ 9 := by positivity
    have hpow : (1 - ρ) ^ 9 ≤ (1 - ρ) ^ 5 :=
      pow_le_pow_of_le_one h1m.le (by linarith) (by decide)
    have hdiv59 : 3072 * A * ρ / (1 - ρ) ^ 5 ≤ 3072 * A * ρ / (1 - ρ) ^ 9 :=
      div_le_div_of_nonneg_left (by positivity) (pow_pos h1m 9) hpow
    have h3072 : 3072 * A * ρ / (1 - ρ) ^ 9 ≤ 82575360 * A * ρ / (1 - ρ) ^ 9 := by
      have hnn : 0 ≤ A * ρ / (1 - ρ) ^ 9 := by positivity
      have heq1 : 3072 * A * ρ / (1 - ρ) ^ 9 = 3072 * (A * ρ / (1 - ρ) ^ 9) := by ring
      have heq2 : 82575360 * A * ρ / (1 - ρ) ^ 9 = 82575360 * (A * ρ / (1 - ρ) ^ 9) := by ring
      linarith
    linarith
  have hrow_seg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∃ C_t : Link4D (boxFull4D L) → Link4D (boxFull4D L) → ℝ,
        (∀ e e', 0 ≤ C_t e e') ∧
        Measure.Interdep (probHaar G)
          (dressedBoltzmann4D (N := boxFull4D L) s (t * β_eff) (t * c_rect)
            (localPatchAction4D (fun p ↦ t * gradedKPPatchPotential K_s w p))) C_t ∧
        (∀ e, ∑ e', C_t e e' ≤ 1 / 2) ∧
        RangeOne C_t (torusCircleLev L K_s) := by
    intro t ht
    let wt : ∀ k : ℕ, (PatchLinkIdx k → G) → ℝ := fun k P ↦ t * w k P
    have hwt_cont : ∀ k ∈ Finset.Icc 1 K_s, Continuous (wt k) := fun k hk ↦
      continuous_const.mul (hw_cont k hk)
    have hwt_bd : ∀ k ∈ Finset.Icc 1 K_s, ∀ P, |wt k P| ≤ (t * A) * ρ ^ k := by
      intro k hk P
      dsimp only [wt]
      rw [abs_mul, abs_of_nonneg ht.1, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hw_bd k hk P) ht.1
    have hPhi_eq : (fun p ↦ t * gradedKPPatchPotential K_s w p) =
        gradedKPPatchPotential K_s wt := by
      funext p
      unfold gradedKPPatchPotential
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkle : k ≤ K_s := (Finset.mem_Icc.mp hk).2
      simp only [hkle, ↓reduceDIte, wt]
    obtain ⟨hCnn, hinter, hrow, hr1⟩ := gradedKP_dressedBoltzmann_interdep_and_rangeOne
      (G := G) (L := L) (K_s := K_s) hK2 h6K hs hb (t * β_eff) (t * c_rect)
      (mul_nonneg ht.1 hA) hρ0 hρ1 wt hwt_cont hwt_bd
    have halpha_t : gradedKPDobrushinAlpha b (t * β_eff) (t * c_rect) (t * A) ρ ≤ 1 / 2 := by
      unfold gradedKPDobrushinAlpha at halpha ⊢
      rw [abs_mul, abs_mul, abs_of_nonneg ht.1]
      have hnn : 0 ≤ 18 * b * |β_eff| + 90 * b * |c_rect| + 82575360 * A * ρ / (1 - ρ) ^ 9 := by
        positivity
      have heq : 18 * b * (t * |β_eff|) + 90 * b * (t * |c_rect|) +
            82575360 * (t * A) * ρ / (1 - ρ) ^ 9 =
          t * (18 * b * |β_eff| + 90 * b * |c_rect| + 82575360 * A * ρ / (1 - ρ) ^ 9) := by
        ring
      rw [heq]
      nlinarith [ht.2]
    rw [← hPhi_eq] at hinter
    exact ⟨_, hCnn, hinter, fun e ↦ (hrow e).trans halpha_t, hr1⟩
  exact abs_dressedSwapDefect4D_local_le_inv160 hK2 hL hs hb β_eff c_rect
    hΦ_cont hΦ_sup hd_nn hosc hD hrow_seg

/-- **`KBGD3b` (`klineGradedKP_singleStep_fortyEight_cold`).** Hypothesis-free large-field weld of
`KBGD1c` + `KBGD2` + `KBGD3a` + `OSBC5f` (`1 / 45` optimal doubling bar) on even coarse side
`L = 2 * L_half` (`[NeZero L_half]`, `2 ≤ K_s`, `128 * K_s ^ 2 ≤ 2 * L_half`, `1 ≤ β`,
`0 ≤ θ ≤ β`, `0 < ε`): whenever `gradedKPDobrushinAlpha (d : ℝ) β_eff c_rect A ρ ≤ 1 / 2`, the
`KBGD2` tail bound satisfies `(3888 * (2 * L_half)^4) * (carrierRateConst d * β^(16 d^2)) *
exp(-(θ * ε)) ≤ 1 / 2881`, and the `KLNL3` small-field saddle remainders satisfy
`2 * η_sf_h + η_sf_f ≤ 11 / 720`, we have:
- `swapDefect4D G F.wilsonPlaq β (6 * L_half) ≤ 1 / 45`, and
- `swapDefect4D G F.wilsonPlaq β (96 * L_half) ≤ 1 / 80` (`48 * (2 * L_half) = 96 * L_half`). -/
theorem klineGradedKP_singleStep_fortyEight_cold
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {K_s L_half : ℕ} [NeZero L_half] (hK2 : 2 ≤ K_s) (hL : 128 * K_s ^ 2 ≤ 2 * L_half)
    {β θ : ℝ} (hβ1 : 1 ≤ β) (hθ0 : 0 ≤ θ) (hθβ : θ ≤ β)
    (a c_bulk β_eff c_rect : ℝ) {ε : ℝ} (hε : 0 < ε)
    {A ρ : ℝ} (hA : 0 ≤ A) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (halpha : gradedKPDobrushinAlpha (d : ℝ) β_eff c_rect A ρ ≤ 1 / 2)
    (htail_cap : (3888 * ((2 * L_half : ℕ) : ℝ) ^ 4) * (carrierRateConst d * β ^ (d * d * 16)) *
        Real.exp (-(θ * ε)) ≤ 1 / 2881)
    (w : ∀ k : ℕ, (PatchLinkIdx k → G) → ℝ)
    (hw_cont : ∀ k ∈ Finset.Icc 1 K_s, Continuous (w k))
    (hw_bd : ∀ k ∈ Finset.Icc 1 K_s, ∀ P, |w k P| ≤ A * ρ ^ k)
    (q_h : (Link4D (boxHalf4D (2 * L_half)) → G) →
      (Link4D (boxHalf4D (3 * (2 * L_half))) → G) → ℝ)
    (hqh_cont : ∀ V, Continuous (q_h V))
    (hqh_pos : ∀ V,
      ∀ U ∈ klineSmallFieldEvent4D G F.rep (N := boxHalf4D (3 * (2 * L_half))) ε, 0 < q_h V U)
    (q_f : (Link4D (boxFull4D (2 * L_half)) → G) →
      (Link4D (boxFull4D (3 * (2 * L_half))) → G) → ℝ)
    (hqf_cont : ∀ V, Continuous (q_f V))
    (hqf_pos : ∀ V,
      ∀ U ∈ klineSmallFieldEvent4D G F.rep (N := boxFull4D (3 * (2 * L_half))) ε, 0 < q_f V U)
    {η_sf_h η_sf_f : ℝ} (hη_budget : 2 * η_sf_h + η_sf_f ≤ 11 / 720)
    (hrem_h : ∀ (V : Link4D (boxHalf4D (2 * L_half)) → G),
      ∀ U ∈ klineSmallFieldEvent4D G F.rep (N := boxHalf4D (3 * (2 * L_half))) ε,
        |Real.log ((wilsonBoltzmann4D (charPlaq G F.rep) β U *
          klineGlobalBlockKer4D G (charPlaq G F.rep) a U V) /
          klineDressedSaddleRef4D G F.rep (N := boxHalf4D (3 * (2 * L_half)))
            (M := boxHalf4D (2 * L_half)) c_bulk β_eff c_rect ε K_s w q_h V U)| ≤ η_sf_h)
    (hrem_f : ∀ (V : Link4D (boxFull4D (2 * L_half)) → G),
      ∀ U ∈ klineSmallFieldEvent4D G F.rep (N := boxFull4D (3 * (2 * L_half))) ε,
        |Real.log ((wilsonBoltzmann4D (charPlaq G F.rep) β U *
          klineGlobalBlockKer4D G (charPlaq G F.rep) a U V) /
          klineDressedSaddleRef4D G F.rep (N := boxFull4D (3 * (2 * L_half)))
            (M := boxFull4D (2 * L_half)) c_bulk β_eff c_rect ε K_s w q_f V U)| ≤ η_sf_f) :
    swapDefect4D G F.wilsonPlaq β (6 * L_half) ≤ 1 / 45 ∧
    swapDefect4D G F.wilsonPlaq β (96 * L_half) ≤ 1 / 80 := by
  have hplaq : F.wilsonPlaq = charPlaq G F.rep := rfl
  have hb : ∀ g : G, |charPlaq G F.rep g| ≤ (d : ℝ) := fun g ↦ abs_charPlaq_le_dim G F.rep g
  have hdr := gradedKP_dressedSwapDefect_cold_of_sq_margin (L := 2 * L_half) hK2 hL
    (continuous_charPlaq G F.rep) hb β_eff c_rect hA hρ0 hρ1 halpha w hw_cont hw_bd
  have hlf_raw := (faithfulCarrier_klineLargeField_tail_evenBox F).2.2 L_half a ε hβ1 hθ0 hθβ
  have h6_eq : 3 * (2 * L_half) = 6 * L_half := by ring
  have hlf_2881 :
      ((∫ V' : Link4D (boxHalf4D (2 * L_half)) → G,
          klineLargeFieldEffBoltzmann4D G F.rep (N := boxHalf4D (3 * (2 * L_half))) β a ε V'
            ∂(linkHaar4D G (boxHalf4D (2 * L_half)))) /
        wilsonPartition4D G (charPlaq G F.rep) β (boxHalf4D (3 * (2 * L_half))) ≤ 1 / 2881) := by
    have hlf' :
        ((∫ V' : Link4D (boxHalf4D (2 * L_half)) → G,
            klineLargeFieldEffBoltzmann4D G F.rep (N := boxHalf4D (6 * L_half)) β a ε V'
              ∂(linkHaar4D G (boxHalf4D (2 * L_half)))) /
          wilsonPartition4D G (charPlaq G F.rep) β (boxHalf4D (6 * L_half)) ≤ 1 / 2881) := by
      rw [← hplaq]; exact hlf_raw.trans htail_cap
    simpa only [h6_eq] using hlf'
  have hbulk := (klineBulkCancel_swapDefect_to_dressedSwapDefect4D G F.rep (2 * L_half)
    (by linarith : 0 ≤ β) a c_bulk β_eff c_rect hε K_s w hw_cont
    q_h hqh_cont hqh_pos q_f hqf_cont hqf_pos hrem_h hrem_f).2
    (δ_lf_h := 1 / 2881) (by norm_num) hlf_2881
  have hlog2880 : -2 * Real.log (1 - (1 / 2881 : ℝ)) ≤ 1 / 1440 := by
    have h1 := Real.add_one_le_exp (1 / 2880 : ℝ)
    have hprod : Real.exp (1 / 2880 : ℝ) * Real.exp (-(1 / 2880 : ℝ)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hpos : 0 < Real.exp (-(1 / 2880 : ℝ)) := Real.exp_pos _
    have hle : Real.exp (-(1 / 2880 : ℝ)) ≤ 1 - (1 / 2881 : ℝ) := by nlinarith
    have hlog_le := Real.log_le_log hpos hle
    rw [Real.log_exp] at hlog_le
    linarith
  have h45 : swapDefect4D G (charPlaq G F.rep) β (6 * L_half) ≤ 1 / 45 := by
    rw [← h6_eq]
    linarith [(abs_le.mp hdr).2, hbulk, hη_budget, hlog2880]
  have h96 := swapDefect4D_sixteen_le_cold_of_le_one_fortyfifth G F.rep β (6 * L_half) h45
  have hmul96 : 16 * (6 * L_half) = 96 * L_half := by ring
  rw [hmul96] at h96
  rw [hplaq]
  exact ⟨h45, h96⟩

/-- Conditional `KLNL3` small-field saddle entrance hypothesis into the graded Kotecký–Preiss
Dobrushin cold base (`gradedKPDobrushinAlpha ≤ 1 / 2`) at arbitrarily large bare coupling `β`. -/
def KlineGradedKPEntranceHyp
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) : Prop :=
  ∀ B : ℝ, ∃ (K_s L_half : ℕ) (β θ a c_bulk β_eff c_rect ε A ρ η_sf_h η_sf_f : ℝ)
    (w : ∀ k : ℕ, (PatchLinkIdx k → G) → ℝ)
    (q_h : (Link4D (boxHalf4D (2 * L_half)) → G) →
      (Link4D (boxHalf4D (3 * (2 * L_half))) → G) → ℝ)
    (q_f : (Link4D (boxFull4D (2 * L_half)) → G) →
      (Link4D (boxFull4D (3 * (2 * L_half))) → G) → ℝ),
    B ≤ β ∧ 1 ≤ β ∧ 0 ≤ θ ∧ θ ≤ β ∧ 0 < ε ∧
    2 ≤ K_s ∧ 128 * K_s ^ 2 ≤ 2 * L_half ∧
    0 ≤ A ∧ 0 ≤ ρ ∧ ρ < 1 ∧
    gradedKPDobrushinAlpha (d : ℝ) β_eff c_rect A ρ ≤ 1 / 2 ∧
    (3888 * ((2 * L_half : ℕ) : ℝ) ^ 4) * (carrierRateConst d * β ^ (d * d * 16)) *
      Real.exp (-(θ * ε)) ≤ 1 / 2881 ∧
    (∀ k ∈ Finset.Icc 1 K_s, Continuous (w k)) ∧
    (∀ k ∈ Finset.Icc 1 K_s, ∀ P, |w k P| ≤ A * ρ ^ k) ∧
    (∀ V, Continuous (q_h V)) ∧
    (∀ V, ∀ U ∈ klineSmallFieldEvent4D G F.rep (N := boxHalf4D (3 * (2 * L_half))) ε,
      0 < q_h V U) ∧
    (∀ V, Continuous (q_f V)) ∧
    (∀ V, ∀ U ∈ klineSmallFieldEvent4D G F.rep (N := boxFull4D (3 * (2 * L_half))) ε,
      0 < q_f V U) ∧
    2 * η_sf_h + η_sf_f ≤ 11 / 720 ∧
    (∀ [NeZero L_half],
      (∀ (V : Link4D (boxHalf4D (2 * L_half)) → G),
        ∀ U ∈ klineSmallFieldEvent4D G F.rep (N := boxHalf4D (3 * (2 * L_half))) ε,
          |Real.log ((wilsonBoltzmann4D (charPlaq G F.rep) β U *
            klineGlobalBlockKer4D G (charPlaq G F.rep) a U V) /
            klineDressedSaddleRef4D G F.rep (N := boxHalf4D (3 * (2 * L_half)))
              (M := boxHalf4D (2 * L_half)) c_bulk β_eff c_rect ε K_s w q_h V U)| ≤ η_sf_h) ∧
      (∀ (V : Link4D (boxFull4D (2 * L_half)) → G),
        ∀ U ∈ klineSmallFieldEvent4D G F.rep (N := boxFull4D (3 * (2 * L_half))) ε,
          |Real.log ((wilsonBoltzmann4D (charPlaq G F.rep) β U *
            klineGlobalBlockKer4D G (charPlaq G F.rep) a U V) /
            klineDressedSaddleRef4D G F.rep (N := boxFull4D (3 * (2 * L_half)))
              (M := boxFull4D (2 * L_half)) c_bulk β_eff c_rect ε K_s w q_f V U)| ≤ η_sf_f))

/-- **`KBGD3c` (`unboundedCold_of_klineGradedKPEntrance`).** `KlineGradedKPEntranceHyp F` implies
both `UnboundedCold (swapDefect4D G F.wilsonPlaq)` and `UnboundedCold (cubicDefect G F.rep)` across
all 20 simple Lie families (`FaithfulGaugeCarrier G d`). -/
theorem unboundedCold_of_klineGradedKPEntrance
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (hent : KlineGradedKPEntranceHyp F) :
    UnboundedCold (swapDefect4D G F.wilsonPlaq) ∧
    UnboundedCold (cubicDefect G F.rep) := by
  have hunb : UnboundedCold (swapDefect4D G F.wilsonPlaq) := by
    intro B
    obtain ⟨K_s, L_half, β, θ, a, c_bulk, β_eff, c_rect, ε, A, ρ, η_sf_h, η_sf_f,
      w, q_h, q_f, hB, hβ1, hθ0, hθβ, hε, hK2, hL, hA, hρ0, hρ1, halpha, htail,
      hw_cont, hw_bd, hqh_cont, hqh_pos, hqf_cont, hqf_pos, hη, hrems⟩ := hent B
    have hLh_pos : 0 < L_half := by nlinarith
    let : NeZero L_half := ⟨hLh_pos.ne'⟩
    obtain ⟨hrem_h, hrem_f⟩ := hrems
    have h96 := (klineGradedKP_singleStep_fortyEight_cold F hK2 hL hβ1 hθ0 hθβ
      a c_bulk β_eff c_rect hε hA hρ0 hρ1 halpha htail w hw_cont hw_bd
      q_h hqh_cont hqh_pos q_f hqf_cont hqf_pos hη hrem_h hrem_f).2
    exact ⟨β, hB, 96 * L_half, by nlinarith, h96⟩
  have hplaq : F.wilsonPlaq = charPlaq G F.rep := rfl
  exact ⟨hunb, (unboundedCold_cubicDefect_iff_swapDefect4D G F.rep).mpr (hplaq ▸ hunb)⟩

/-! ## Section 4 (`KBGD4`): Unconditional `SU(2)` & `SU(3)` Strong-Coupling & Tail Anchor -/

/-- **`KBGD4` (`kbgd_su2_su3_strongCoupling_and_all20_tail_anchor`).** Unconditional verification
on `SUNGroup 2` (`SU(2)`) and `SUNGroup 3` (`SU(3)`):
1. At `K_s = 2`, `L = 512`, `|β_eff| ≤ 1 / 200`, `|c_rect| ≤ 1 / 2000`, `A = 1 / 10 ^ 12`,
   `ρ = 1 / 2`, `ε = 1`: `0 < ((linkHaar4D ...) (klineSmallFieldEvent4D ... 1)).toReal` and
   `|dressedSwapDefect4D (SUNGroup n) ... 512 ...| ≤ 1 / 160` for `n = 2` and `n = 3`;
2. At every `β ≥ 1`, `0 ≤ θ ≤ β`, `L_half ≥ 1` (`[NeZero L_half]`), `a, ε : ℝ`: unconditional
   `KLNL2` coarse-averaged `Z_eff^{lf}` upper bounds on `SUNGroup 2` and `SUNGroup 3`;
3. Sharp `ε = -1 < 0` empty-event foil and `¬ SimplyConnectedSpace (SONGroup 3)`. -/
theorem kbgd_su2_su3_strongCoupling_and_all20_tail_anchor :
    0 < ((linkHaar4D (SUNGroup 2) (boxHalf4D 1536))
      (klineSmallFieldEvent4D (SUNGroup 2) (sunFundRep 2) 1)).toReal ∧
    0 < ((linkHaar4D (SUNGroup 3) (boxHalf4D 1536))
      (klineSmallFieldEvent4D (SUNGroup 3) (sunFundRep 3) 1)).toReal ∧
    (∀ (β_eff c_rect : ℝ), |β_eff| ≤ 1 / 200 → |c_rect| ≤ 1 / 2000 →
      ∀ (w : ∀ k : ℕ, (PatchLinkIdx k → SUNGroup 2) → ℝ),
        (∀ k ∈ Finset.Icc 1 2, Continuous (w k)) →
        (∀ k ∈ Finset.Icc 1 2, ∀ P, |w k P| ≤ (1 / 10 ^ 12 : ℝ) * (1 / 2 : ℝ) ^ k) →
        |dressedSwapDefect4D (SUNGroup 2) (charPlaq (SUNGroup 2) (sunFundRep 2)) β_eff c_rect 512
          (localPatchAction4D (N := boxHalf4D 512) (gradedKPPatchPotential 2 w))
          (localPatchAction4D (N := boxFull4D 512) (gradedKPPatchPotential 2 w))| ≤ 1 / 160) ∧
    (∀ (β_eff c_rect : ℝ), |β_eff| ≤ 1 / 200 → |c_rect| ≤ 1 / 2000 →
      ∀ (w : ∀ k : ℕ, (PatchLinkIdx k → SUNGroup 3) → ℝ),
        (∀ k ∈ Finset.Icc 1 2, Continuous (w k)) →
        (∀ k ∈ Finset.Icc 1 2, ∀ P, |w k P| ≤ (1 / 10 ^ 12 : ℝ) * (1 / 2 : ℝ) ^ k) →
        |dressedSwapDefect4D (SUNGroup 3) (charPlaq (SUNGroup 3) (sunFundRep 3)) β_eff c_rect 512
          (localPatchAction4D (N := boxHalf4D 512) (gradedKPPatchPotential 2 w))
          (localPatchAction4D (N := boxFull4D 512) (gradedKPPatchPotential 2 w))| ≤ 1 / 160) ∧
    (∀ (L_half : ℕ) [NeZero L_half] {β θ : ℝ} (a ε : ℝ), 1 ≤ β → 0 ≤ θ → θ ≤ β →
      ((∫ V' : Link4D (boxHalf4D (2 * L_half)) → SUNGroup 3,
          klineLargeFieldEffBoltzmann4D (SUNGroup 3) (sunFundRep 3)
            (N := boxHalf4D (6 * L_half)) β a ε V'
            ∂(linkHaar4D (SUNGroup 3) (boxHalf4D (2 * L_half)))) /
        wilsonPartition4D (SUNGroup 3) (charPlaq (SUNGroup 3) (sunFundRep 3)) β
          (boxHalf4D (6 * L_half)) ≤
        (3888 * ((2 * L_half : ℕ) : ℝ) ^ 4) * (carrierRateConst 3 * β ^ 144) *
          Real.exp (-(θ * ε)))) ∧
    klineSmallFieldEvent4D (SUNGroup 2) (sunFundRep 2) (N := boxFull4D 1) (-1) = ∅ ∧
    ¬ SimplyConnectedSpace (SONGroup 3) := by
  have hm2 := ((klineSmallFieldEvent4D_meas_pos_and_neg_empty (SUNGroup 2) (sunFundRep 2)
    (boxHalf4D 1536)).1 (by norm_num : (0 : ℝ) < 1)).2.1
  have hm3 := ((klineSmallFieldEvent4D_meas_pos_and_neg_empty (SUNGroup 3) (sunFundRep 3)
    (boxHalf4D 1536)).1 (by norm_num : (0 : ℝ) < 1)).2.1
  have hsu2 : ∀ (β_eff c_rect : ℝ), |β_eff| ≤ 1 / 200 → |c_rect| ≤ 1 / 2000 →
      ∀ (w : ∀ k : ℕ, (PatchLinkIdx k → SUNGroup 2) → ℝ),
        (∀ k ∈ Finset.Icc 1 2, Continuous (w k)) →
        (∀ k ∈ Finset.Icc 1 2, ∀ P, |w k P| ≤ (1 / 10 ^ 12 : ℝ) * (1 / 2 : ℝ) ^ k) →
        |dressedSwapDefect4D (SUNGroup 2) (charPlaq (SUNGroup 2) (sunFundRep 2)) β_eff c_rect 512
          (localPatchAction4D (N := boxHalf4D 512) (gradedKPPatchPotential 2 w))
          (localPatchAction4D (N := boxFull4D 512) (gradedKPPatchPotential 2 w))| ≤ 1 / 160 := by
    intro β_eff c_rect hβ hcr w hw_cont hw_bd
    have hα : gradedKPDobrushinAlpha (2 : ℝ) β_eff c_rect (1 / 10 ^ 12) (1 / 2) ≤ 1 / 2 := by
      unfold gradedKPDobrushinAlpha
      have h1 : 18 * (2 : ℝ) * |β_eff| ≤ 18 * 2 * (1 / 200) := by linarith
      have h2 : 90 * (2 : ℝ) * |c_rect| ≤ 90 * 2 * (1 / 2000) := by linarith
      have h3 : 82575360 * (1 / 10 ^ 12 : ℝ) * (1 / 2) / (1 - (1 / 2 : ℝ)) ^ 9 ≤ 1 / 40 := by
        norm_num
      linarith
    exact gradedKP_dressedSwapDefect_cold_of_sq_margin (K_s := 2) (L := 512) le_rfl (by decide)
      (continuous_charPlaq (SUNGroup 2) (sunFundRep 2))
      (fun g ↦ abs_charPlaq_le_dim (SUNGroup 2) (sunFundRep 2) g)
      β_eff c_rect (by norm_num) (by norm_num) (by norm_num) hα w hw_cont hw_bd
  have hsu3 : ∀ (β_eff c_rect : ℝ), |β_eff| ≤ 1 / 200 → |c_rect| ≤ 1 / 2000 →
      ∀ (w : ∀ k : ℕ, (PatchLinkIdx k → SUNGroup 3) → ℝ),
        (∀ k ∈ Finset.Icc 1 2, Continuous (w k)) →
        (∀ k ∈ Finset.Icc 1 2, ∀ P, |w k P| ≤ (1 / 10 ^ 12 : ℝ) * (1 / 2 : ℝ) ^ k) →
        |dressedSwapDefect4D (SUNGroup 3) (charPlaq (SUNGroup 3) (sunFundRep 3)) β_eff c_rect 512
          (localPatchAction4D (N := boxHalf4D 512) (gradedKPPatchPotential 2 w))
          (localPatchAction4D (N := boxFull4D 512) (gradedKPPatchPotential 2 w))| ≤ 1 / 160 := by
    intro β_eff c_rect hβ hcr w hw_cont hw_bd
    have hα : gradedKPDobrushinAlpha (3 : ℝ) β_eff c_rect (1 / 10 ^ 12) (1 / 2) ≤ 1 / 2 := by
      unfold gradedKPDobrushinAlpha
      have h1 : 18 * (3 : ℝ) * |β_eff| ≤ 18 * 3 * (1 / 200) := by linarith
      have h2 : 90 * (3 : ℝ) * |c_rect| ≤ 90 * 3 * (1 / 2000) := by linarith
      have h3 : 82575360 * (1 / 10 ^ 12 : ℝ) * (1 / 2) / (1 - (1 / 2 : ℝ)) ^ 9 ≤ 1 / 40 := by
        norm_num
      linarith
    exact gradedKP_dressedSwapDefect_cold_of_sq_margin (K_s := 2) (L := 512) le_rfl (by decide)
      (continuous_charPlaq (SUNGroup 3) (sunFundRep 3))
      (fun g ↦ abs_charPlaq_le_dim (SUNGroup 3) (sunFundRep 3) g)
      β_eff c_rect (by norm_num) (by norm_num) (by norm_num) hα w hw_cont hw_bd
  have htail3 : ∀ (L_half : ℕ) [NeZero L_half] {β θ : ℝ} (a ε : ℝ), 1 ≤ β → 0 ≤ θ → θ ≤ β →
      ((∫ V' : Link4D (boxHalf4D (2 * L_half)) → SUNGroup 3,
          klineLargeFieldEffBoltzmann4D (SUNGroup 3) (sunFundRep 3)
            (N := boxHalf4D (6 * L_half)) β a ε V'
            ∂(linkHaar4D (SUNGroup 3) (boxHalf4D (2 * L_half)))) /
        wilsonPartition4D (SUNGroup 3) (charPlaq (SUNGroup 3) (sunFundRep 3)) β
          (boxHalf4D (6 * L_half)) ≤
        (3888 * ((2 * L_half : ℕ) : ℝ) ^ 4) * (carrierRateConst 3 * β ^ 144) *
          Real.exp (-(θ * ε))) := by
    intro L_half _ β θ a ε hβ1 hθ0 hθβ
    exact (faithfulCarrier_klineLargeField_tail_evenBox
      (sunFaithfulGaugeCarrier 3 (by decide))).2.2 L_half a ε hβ1 hθ0 hθβ
  have hemp := (klineSmallFieldEvent4D_meas_pos_and_neg_empty (SUNGroup 2) (sunFundRep 2)
    (boxFull4D 1)).2 (by norm_num : (-1 : ℝ) < 0)
  exact ⟨hm2, hm3, hsu2, hsu3, htail3, hemp, so3_not_simplyConnectedSpace_and_guard_refusal.1⟩

end

end Aperanton.KlineBlockStepToGradedKPDressedEntrance4D
