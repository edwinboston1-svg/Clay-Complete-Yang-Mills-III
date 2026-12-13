/-
  Aperanton/SecondMomentColdBand4D.lean -- ΨΥΧΡΟΖΩΝΗ (`psychrozone`):
  Single-Link Haar Plaquette Orthogonality on `boxHalf4D 1`, Quadratic Swap-Defect Bound `104 * β ^ 2`,
  and Universal Strong-Coupling Cold Bands (Lane A17).

  Serves: `DOCS/III-SECOND-MOMENT-COLD-BAND-4D-THE-UNIVERSAL-STRONG-COUPLING-SWAP-DEFECT-BOUND-PREREGISTRATION.md`
  (staked at commit 81fab97c17 and pre-code addendum 1f7fb04ad1 strictly before this module).

  What is proved here:
    1. `plaq_pair_integral_zero_of_unpaired_link` & `plaq_pair_integral_zero_of_central_involution` (P1):
       Under `linkHaar4D G N`, (a) for any continuous class function `s : G → ℝ` with
       `∫ g, s g ∂(probHaar G) = 0` (no `s u⁻¹ = s u` assumption needed), if link `e : Link4D N` has
       slot multiplicity `plaqIncidence4D p e = 1` on `p` and `plaqIncidence4D q e = 0` on `q`, then
       `∫ U, s (U_p) * s (U_q) ∂(linkHaar4D G N) = 0`;
       (b) if `z ∈ Subgroup.center G` satisfies `z * z = 1` and `∀ g, s (z * g) = -s g`, the same
       pair integral vanishes whenever `plaqIncidence4D p e + plaqIncidence4D q e` is odd.
    2. `wilsonAction_sq_integral_boxHalf_one_le_72` (P2):
       On `boxHalf4D 1 = ![1, 2, 2, 2]` (8 sites, 48 plaquettes), for every
       `CompactNonAbelianGaugeCarrier G d` of every dimension `d ≥ 2`,
       `∫ U, wilsonAction4D C.wilsonPlaq 1 U ∂(linkHaar4D G (boxHalf4D 1)) = 0` and
       `∫ U, (wilsonAction4D C.wilsonPlaq 1 U) ^ 2 ∂(linkHaar4D G (boxHalf4D 1)) ≤ 72`
       with no `d ^ 2` factor (via `schur_self_character_norm` + symbolic incidence pairing).
    3. `normPlaq_swapDefect4D_one_le_104_mul_sq` & `swapDefect4D_one_le_104_mul_sq` (P3):
       For normalized `normPlaq C` (`0 ≤ β ≤ 1 / 48`) and unnormalized `C.wilsonPlaq`
       (`0 ≤ β ≤ 1 / (48 * d)`), `1 ≤ Z_full`, `Z_half ≤ 1 + 52 * β ^ 2`, and
       `swapDefect4D ≤ 104 * β ^ 2` at side `1`.
    4. `normPlaq_uniform_cold_band`, `carrier_uniform_cold_band`, `su2_uniform_cold_band`,
       `simpleLie_uniform_cold_band`, & `const_one_action_sq_eq_2304` (P4):
       Universal strong-coupling cold bands (`[0, 1 / 92]` for `64 ≤ N` and `[0, 1 / 123]` for
       `1 ≤ N` on `normPlaq C`; `[0, 1 / (48 * d)]` for `64 ≤ N` — since `d ≥ 2` gives `48 d ≥ 96 > 92` —
       and `[0, min (1 / 123) (1 / (48 * d))]` for `1 ≤ N` on `C.wilsonPlaq`; `[0, 1 / 96]` for `64 ≤ N`
       and `[0, 1 / 123]` for ALL `1 ≤ N` on `SU(2)`), separated from constant `s = 1` (`2304 > 72`).

  Honest scope boundary: Strong-coupling uniformity at fixed small `β` is not weak-coupling
  continuum scaling `β → +∞`; the 4D continuum mass gap is not proved here.
  No sorry, no axiom, no native_decide. -/
import Aperanton.ColdSetStructure4D
import Aperanton.LastColdRateControl
import Aperanton.SimpleLieMatrixReduction4D

set_option linter.style.header false
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.style.longLine false
set_option linter.style.setOption false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.hashCommand false
-- Higher heartbeat ceiling for 48x48 plaquette incidence Fubini reductions on boxHalf4D 1.
set_option maxHeartbeats 800000

namespace Aperanton.SecondMomentColdBand4D

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.Psychrotes Aperanton.SwapDefectEnlargement Aperanton.LastColdCoupling
open Aperanton.LastColdRateControl Aperanton.SimpleLieMatrixReduction4D

noncomputable section

/-! ## Part 1. Boundary incidence of a 4D plaquette and single-link Haar orthogonality (`P1`) -/

/-- The four ordered boundary links `(x, μ), (x + e_μ, ν), (x + e_ν, μ), (x, ν)` of a plaquette `p`. -/
def plaqLinks4D {N : Fin 4 → ℕ} (p : Plaquette4D N) : Fin 4 → Link4D N
  | 0 => (p.1, p.2.1.1)
  | 1 => (shiftSite4D p.1 p.2.1.1, p.2.1.2)
  | 2 => (shiftSite4D p.1 p.2.1.2, p.2.1.1)
  | 3 => (p.1, p.2.1.2)

/-- Number of times (in `{0, 1, 2, 3, 4}`) that directed link `e` appears among the four boundary
    slots of plaquette `p`. -/
def plaqIncidence4D {N : Fin 4 → ℕ} (p : Plaquette4D N) (e : Link4D N) : ℕ :=
  (Finset.univ.filter (fun k : Fin 4 ↦ plaqLinks4D p k = e)).card

lemma plaquetteHolonomy4D_eq_slots {N : Fin 4 → ℕ} {G : Type*} [Group G]
    (U : Link4D N → G) (p : Plaquette4D N) :
    plaquetteHolonomy4D U p =
      U (plaqLinks4D p 0) * U (plaqLinks4D p 1) *
        (U (plaqLinks4D p 2))⁻¹ * (U (plaqLinks4D p 3))⁻¹ := rfl

lemma plaqIncidence4D_eq_zero_iff {N : Fin 4 → ℕ} (p : Plaquette4D N) (e : Link4D N) :
    plaqIncidence4D p e = 0 ↔ ∀ k : Fin 4, plaqLinks4D p k ≠ e := by
  unfold plaqIncidence4D
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h k
    exact h (Finset.mem_univ k)
  · intro h k _
    exact h k

lemma plaquetteHolonomy4D_linkMul_of_inc_zero {N : Fin 4 → ℕ} {G : Type*} [Group G]
    (U : Link4D N → G) (p : Plaquette4D N) (e : Link4D N) (c : G)
    (h0 : plaqIncidence4D p e = 0) :
    plaquetteHolonomy4D (linkMul e c U) p = plaquetteHolonomy4D U p := by
  have hall := (plaqIncidence4D_eq_zero_iff p e).mp h0
  rw [plaquetteHolonomy4D_eq_slots, plaquetteHolonomy4D_eq_slots]
  simp [linkMul, hall 0, hall 1, hall 2, hall 3]

/-- Explicit continuous word `w(U)` and link multiplier `φ(c) ∈ {c, c⁻¹}` witnessing
    `s (plaquetteHolonomy4D (linkMul e (φ c) U) p) = s (c * w U)` whenever `plaqIncidence4D p e = 1`
    (requiring only conjugation invariance `hs_conj`, without any `s u⁻¹ = s u` assumption). -/
lemma exists_continuous_word_of_inc_one {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {N : Fin 4 → ℕ} {s : G → ℝ}
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (p : Plaquette4D N) (e : Link4D N) (h1 : plaqIncidence4D p e = 1) :
    ∃ (φ : G → G) (w : (Link4D N → G) → G), Continuous w ∧
      ∀ (U : Link4D N → G) (c : G),
        s (plaquetteHolonomy4D (linkMul e (φ c) U) p) = s (c * w U) := by
  unfold plaqIncidence4D at h1
  obtain ⟨k₀, hk₀⟩ := Finset.card_eq_one.mp h1
  have hk₀_mem : k₀ ∈ Finset.univ.filter (fun k : Fin 4 ↦ plaqLinks4D p k = e) := by
    rw [hk₀]
    exact Finset.mem_singleton_self k₀
  have heq₀ : plaqLinks4D p k₀ = e := (Finset.mem_filter.mp hk₀_mem).2
  have hne_of_ne : ∀ k : Fin 4, k ≠ k₀ → plaqLinks4D p k ≠ e := by
    intro k hk he
    have hmem : k ∈ Finset.univ.filter (fun j : Fin 4 ↦ plaqLinks4D p j = e) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ k, he⟩
    rw [hk₀, Finset.mem_singleton] at hmem
    exact hk hmem
  have hc0 : Continuous (fun U : Link4D N → G ↦ U (plaqLinks4D p 0)) := continuous_apply _
  have hc1 : Continuous (fun U : Link4D N → G ↦ U (plaqLinks4D p 1)) := continuous_apply _
  have hc2 : Continuous (fun U : Link4D N → G ↦ U (plaqLinks4D p 2)) := continuous_apply _
  have hc3 : Continuous (fun U : Link4D N → G ↦ U (plaqLinks4D p 3)) := continuous_apply _
  fin_cases k₀
  · refine ⟨id, fun U ↦ U (plaqLinks4D p 0) * U (plaqLinks4D p 1) *
        (U (plaqLinks4D p 2))⁻¹ * (U (plaqLinks4D p 3))⁻¹,
      ((hc0.mul hc1).mul hc2.inv).mul hc3.inv, fun U c ↦ ?_⟩
    have heq0 : plaqLinks4D p 0 = e := heq₀
    have h10 : plaqLinks4D p 1 ≠ e := hne_of_ne 1 (by decide)
    have h20 : plaqLinks4D p 2 ≠ e := hne_of_ne 2 (by decide)
    have h30 : plaqLinks4D p 3 ≠ e := hne_of_ne 3 (by decide)
    rw [plaquetteHolonomy4D_eq_slots]
    simp only [id_eq, linkMul, heq0, h10, h20, h30, ↓reduceIte]
    congr 1
    group
  · refine ⟨id, fun U ↦ U (plaqLinks4D p 1) * (U (plaqLinks4D p 2))⁻¹ *
        (U (plaqLinks4D p 3))⁻¹ * U (plaqLinks4D p 0),
      ((hc1.mul hc2.inv).mul hc3.inv).mul hc0, fun U c ↦ ?_⟩
    have heq1 : plaqLinks4D p 1 = e := heq₀
    have h01 : plaqLinks4D p 0 ≠ e := hne_of_ne 0 (by decide)
    have h21 : plaqLinks4D p 2 ≠ e := hne_of_ne 2 (by decide)
    have h31 : plaqLinks4D p 3 ≠ e := hne_of_ne 3 (by decide)
    rw [plaquetteHolonomy4D_eq_slots]
    simp only [id_eq, linkMul, h01, heq1, h21, h31, ↓reduceIte]
    have hgrp : U (plaqLinks4D p 0) * (c * U e) *
        (U (plaqLinks4D p 2))⁻¹ * (U (plaqLinks4D p 3))⁻¹ =
      U (plaqLinks4D p 0) *
        (c * (U e * (U (plaqLinks4D p 2))⁻¹ *
          (U (plaqLinks4D p 3))⁻¹ * U (plaqLinks4D p 0))) *
        (U (plaqLinks4D p 0))⁻¹ := by group
    rw [hgrp, hs_conj]
  · refine ⟨Inv.inv, fun U ↦ (U (plaqLinks4D p 3))⁻¹ * U (plaqLinks4D p 0) *
        U (plaqLinks4D p 1) * (U (plaqLinks4D p 2))⁻¹,
      ((hc3.inv.mul hc0).mul hc1).mul hc2.inv, fun U c ↦ ?_⟩
    have heq2 : plaqLinks4D p 2 = e := heq₀
    have h02 : plaqLinks4D p 0 ≠ e := hne_of_ne 0 (by decide)
    have h12 : plaqLinks4D p 1 ≠ e := hne_of_ne 1 (by decide)
    have h32 : plaqLinks4D p 3 ≠ e := hne_of_ne 3 (by decide)
    rw [plaquetteHolonomy4D_eq_slots]
    simp only [linkMul, h02, h12, heq2, h32, ↓reduceIte]
    have hgrp : U (plaqLinks4D p 0) * U (plaqLinks4D p 1) *
        (c⁻¹ * U e)⁻¹ * (U (plaqLinks4D p 3))⁻¹ =
      (U (plaqLinks4D p 0) * U (plaqLinks4D p 1) * (U e)⁻¹) *
        (c * ((U (plaqLinks4D p 3))⁻¹ * U (plaqLinks4D p 0) *
          U (plaqLinks4D p 1) * (U e)⁻¹)) *
        (U (plaqLinks4D p 0) * U (plaqLinks4D p 1) * (U e)⁻¹)⁻¹ := by group
    rw [hgrp, hs_conj]
  · refine ⟨Inv.inv, fun U ↦ U (plaqLinks4D p 0) * U (plaqLinks4D p 1) *
        (U (plaqLinks4D p 2))⁻¹ * (U (plaqLinks4D p 3))⁻¹,
      ((hc0.mul hc1).mul hc2.inv).mul hc3.inv, fun U c ↦ ?_⟩
    have heq3 : plaqLinks4D p 3 = e := heq₀
    have h03 : plaqLinks4D p 0 ≠ e := hne_of_ne 0 (by decide)
    have h13 : plaqLinks4D p 1 ≠ e := hne_of_ne 1 (by decide)
    have h23 : plaqLinks4D p 2 ≠ e := hne_of_ne 2 (by decide)
    rw [plaquetteHolonomy4D_eq_slots]
    simp only [linkMul, h03, h13, h23, heq3, ↓reduceIte]
    have hgrp : U (plaqLinks4D p 0) * U (plaqLinks4D p 1) *
        (U (plaqLinks4D p 2))⁻¹ * (c⁻¹ * U e)⁻¹ =
      (U (plaqLinks4D p 0) * U (plaqLinks4D p 1) *
          (U (plaqLinks4D p 2))⁻¹ * (U e)⁻¹) *
        (c * (U (plaqLinks4D p 0) * U (plaqLinks4D p 1) *
          (U (plaqLinks4D p 2))⁻¹ * (U e)⁻¹)) *
        (U (plaqLinks4D p 0) * U (plaqLinks4D p 1) *
          (U (plaqLinks4D p 2))⁻¹ * (U e)⁻¹)⁻¹ := by group
    rw [hgrp, hs_conj]

/-- **SINGLE-LINK HAAR PLAQUETTE ORTHOGONALITY (`P1a`, NO CENTRAL ELEMENT OR INVERSION SYMMETRY NEEDED):**
    For EVERY compact topological group `G` and continuous class function `s : G → ℝ` with
    `∫ g, s g ∂(probHaar G) = 0`, if link `e` has slot multiplicity `plaqIncidence4D p e = 1` on `p`
    and `plaqIncidence4D q e = 0` on `q`, then `s (U_p)` and `s (U_q)` are `L²(linkHaar4D G N)`-orthogonal. -/
theorem plaq_pair_integral_zero_of_unpaired_link
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (hmean : ∫ g : G, s g ∂(probHaar G) = 0)
    (p q : Plaquette4D N) (e : Link4D N)
    (hp1 : plaqIncidence4D p e = 1) (hq0 : plaqIncidence4D q e = 0) :
    ∫ U : Link4D N → G,
      s (plaquetteHolonomy4D U p) * s (plaquetteHolonomy4D U q) ∂(linkHaar4D G N) = 0 := by
  obtain ⟨φ, w, hw_cont, hw_eq⟩ := exists_continuous_word_of_inc_one hs_conj p e hp1
  have hinv_c : ∀ c : G,
      ∫ U : Link4D N → G,
        s (plaquetteHolonomy4D U p) * s (plaquetteHolonomy4D U q) ∂(linkHaar4D G N) =
      ∫ U : Link4D N → G,
        s (c * w U) * s (plaquetteHolonomy4D U q) ∂(linkHaar4D G N) := by
    intro c
    have hmp := measurePreserving_linkMul (G := G) (N := N) e (φ c)
    have hf_cont : Continuous (fun U : Link4D N → G ↦
        s (plaquetteHolonomy4D U p) * s (plaquetteHolonomy4D U q)) :=
      (hs.comp (continuous_plaquetteHolonomy4D G p)).mul
        (hs.comp (continuous_plaquetteHolonomy4D G q))
    have hmap := integral_map (μ := linkHaar4D G N) hmp.measurable.aemeasurable
      (f := fun U : Link4D N → G ↦
        s (plaquetteHolonomy4D U p) * s (plaquetteHolonomy4D U q))
      (by rw [hmp.map_eq]; exact hf_cont.aestronglyMeasurable)
    rw [hmp.map_eq] at hmap
    refine hmap.trans (integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_))
    dsimp
    rw [hw_eq U c, plaquetteHolonomy4D_linkMul_of_inc_zero U q e (φ c) hq0]
  have hprod_cont : Continuous (fun r : G × (Link4D N → G) ↦
      s (r.1 * w r.2) * s (plaquetteHolonomy4D r.2 q)) :=
    (hs.comp (continuous_fst.mul (hw_cont.comp continuous_snd))).mul
      (hs.comp ((continuous_plaquetteHolonomy4D G q).comp continuous_snd))
  have hint : Integrable
      (Function.uncurry fun (c : G) (U : Link4D N → G) ↦
        s (c * w U) * s (plaquetteHolonomy4D U q))
      ((probHaar G).prod (linkHaar4D G N)) :=
    hprod_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hswap := integral_integral_swap hint
  have hlhs : (∫ c : G, ∫ U : Link4D N → G,
      s (c * w U) * s (plaquetteHolonomy4D U q) ∂(linkHaar4D G N) ∂(probHaar G)) =
      ∫ U : Link4D N → G,
        s (plaquetteHolonomy4D U p) * s (plaquetteHolonomy4D U q) ∂(linkHaar4D G N) := by
    simp_rw [← hinv_c]
    simp
  have hinner : ∀ U : Link4D N → G,
      (∫ c : G, s (c * w U) * s (plaquetteHolonomy4D U q) ∂(probHaar G)) = 0 := by
    intro U
    rw [integral_mul_const, integral_mul_right_eq_self (fun g : G ↦ s g) (w U), hmean, zero_mul]
  have hrhs : (∫ U : Link4D N → G, ∫ c : G,
      s (c * w U) * s (plaquetteHolonomy4D U q) ∂(probHaar G) ∂(linkHaar4D G N)) = 0 := by
    simp_rw [hinner, integral_zero]
  linarith [hswap, hlhs, hrhs]

lemma plaquetteHolonomy4D_linkMul_central_involution
    {N : Fin 4 → ℕ} {G : Type*} [Group G]
    (U : Link4D N → G) (p : Plaquette4D N) (e : Link4D N)
    {z : G} (hz_center : z ∈ Subgroup.center G) (hz_sq : z * z = 1) :
    plaquetteHolonomy4D (linkMul e z U) p =
      z ^ (plaqIncidence4D p e) * plaquetteHolonomy4D U p := by
  have hz_comm : ∀ g : G, z * g = g * z := fun g ↦ (Subgroup.mem_center_iff.mp hz_center g).symm
  have hz_inv : z⁻¹ = z := inv_eq_of_mul_eq_one_right hz_sq
  have hslot_inv : ∀ a : Link4D N, (linkMul e z U a)⁻¹ =
      (if a = e then z else 1) * (U a)⁻¹ := by
    intro a
    unfold linkMul
    split_ifs with ha
    · rw [mul_inv_rev, hz_inv, ← hz_comm (U a)⁻¹]
    · simp
  have hslot_pos : ∀ a : Link4D N, linkMul e z U a =
      (if a = e then z else 1) * U a := by
    intro a
    unfold linkMul
    split_ifs <;> simp
  rw [plaquetteHolonomy4D_eq_slots, plaquetteHolonomy4D_eq_slots,
    hslot_pos (plaqLinks4D p 0), hslot_pos (plaqLinks4D p 1),
    hslot_inv (plaqLinks4D p 2), hslot_inv (plaqLinks4D p 3)]
  let f : Fin 4 → G := fun k ↦ if plaqLinks4D p k = e then z else 1
  have hf_comm : ∀ (k : Fin 4) (g : G), f k * g = g * f k := by
    intro k g
    dsimp [f]
    split_ifs
    · exact hz_comm g
    · simp
  have hpull : (f 0 * U (plaqLinks4D p 0)) * (f 1 * U (plaqLinks4D p 1)) *
      (f 2 * (U (plaqLinks4D p 2))⁻¹) * (f 3 * (U (plaqLinks4D p 3))⁻¹) =
      (f 0 * f 1 * f 2 * f 3) *
        (U (plaqLinks4D p 0) * U (plaqLinks4D p 1) *
          (U (plaqLinks4D p 2))⁻¹ * (U (plaqLinks4D p 3))⁻¹) := by
    calc (f 0 * U (plaqLinks4D p 0)) * (f 1 * U (plaqLinks4D p 1)) *
            (f 2 * (U (plaqLinks4D p 2))⁻¹) * (f 3 * (U (plaqLinks4D p 3))⁻¹)
        = f 0 * (U (plaqLinks4D p 0) * f 1) * U (plaqLinks4D p 1) *
            (f 2 * (U (plaqLinks4D p 2))⁻¹) * (f 3 * (U (plaqLinks4D p 3))⁻¹) := by group
      _ = f 0 * (f 1 * U (plaqLinks4D p 0)) * U (plaqLinks4D p 1) *
            (f 2 * (U (plaqLinks4D p 2))⁻¹) * (f 3 * (U (plaqLinks4D p 3))⁻¹) := by
            rw [← hf_comm 1]
      _ = (f 0 * f 1) * ((U (plaqLinks4D p 0) * U (plaqLinks4D p 1)) * f 2) *
            (U (plaqLinks4D p 2))⁻¹ * (f 3 * (U (plaqLinks4D p 3))⁻¹) := by group
      _ = (f 0 * f 1) * (f 2 * (U (plaqLinks4D p 0) * U (plaqLinks4D p 1))) *
            (U (plaqLinks4D p 2))⁻¹ * (f 3 * (U (plaqLinks4D p 3))⁻¹) := by
            rw [← hf_comm 2]
      _ = (f 0 * f 1 * f 2) *
            ((U (plaqLinks4D p 0) * U (plaqLinks4D p 1) * (U (plaqLinks4D p 2))⁻¹) * f 3) *
            (U (plaqLinks4D p 3))⁻¹ := by group
      _ = (f 0 * f 1 * f 2) *
            (f 3 * (U (plaqLinks4D p 0) * U (plaqLinks4D p 1) * (U (plaqLinks4D p 2))⁻¹)) *
            (U (plaqLinks4D p 3))⁻¹ := by
            rw [← hf_comm 3]
      _ = (f 0 * f 1 * f 2 * f 3) *
            (U (plaqLinks4D p 0) * U (plaqLinks4D p 1) *
              (U (plaqLinks4D p 2))⁻¹ * (U (plaqLinks4D p 3))⁻¹) := by group
  have hprod_z : f 0 * f 1 * f 2 * f 3 = z ^ (plaqIncidence4D p e) := by
    let b : Fin 4 → ℕ := fun k ↦ if plaqLinks4D p k = e then 1 else 0
    have hfb : ∀ k : Fin 4, f k = z ^ (b k) := by
      intro k
      dsimp [f, b]
      split_ifs <;> simp
    rw [hfb 0, hfb 1, hfb 2, hfb 3, ← pow_add, ← pow_add, ← pow_add]
    congr 1
    unfold plaqIncidence4D
    rw [Finset.card_filter, Fin.sum_univ_four]
  change (f 0 * U (plaqLinks4D p 0)) * (f 1 * U (plaqLinks4D p 1)) *
      (f 2 * (U (plaqLinks4D p 2))⁻¹) * (f 3 * (U (plaqLinks4D p 3))⁻¹) = _
  rw [hpull, hprod_z]

/-- **CENTRAL-INVOLUTION PLAQUETTE ORTHOGONALITY (`P1b`, LANE A17 SIGN FLIP):**
    Whenever `z ∈ Subgroup.center G` satisfies `z * z = 1` and `s (z * g) = -s g`, any pair of
    plaquettes `(p, q)` with odd total incidence at some link `e` is `L²(linkHaar4D G N)`-orthogonal. -/
theorem plaq_pair_integral_zero_of_central_involution
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs : Continuous s)
    {z : G} (hz_center : z ∈ Subgroup.center G) (hz_sq : z * z = 1)
    (hs_flip : ∀ g : G, s (z * g) = -s g)
    (p q : Plaquette4D N) (e : Link4D N)
    (hodd : Odd (plaqIncidence4D p e + plaqIncidence4D q e)) :
    ∫ U : Link4D N → G,
      s (plaquetteHolonomy4D U p) * s (plaquetteHolonomy4D U q) ∂(linkHaar4D G N) = 0 := by
  have hs_pow : ∀ (m : ℕ) (g : G), s (z ^ m * g) = (-1 : ℝ) ^ m * s g := by
    intro m
    induction m with
    | zero => intro g; simp
    | succ m ihm =>
        intro g
        rw [pow_succ', mul_assoc, hs_flip, ihm, pow_succ']
        ring
  have hmp := measurePreserving_linkMul (G := G) (N := N) e z
  have hf_cont : Continuous (fun U : Link4D N → G ↦
      s (plaquetteHolonomy4D U p) * s (plaquetteHolonomy4D U q)) :=
    (hs.comp (continuous_plaquetteHolonomy4D G p)).mul
      (hs.comp (continuous_plaquetteHolonomy4D G q))
  have hmap := integral_map (μ := linkHaar4D G N) hmp.measurable.aemeasurable
    (f := fun U : Link4D N → G ↦
      s (plaquetteHolonomy4D U p) * s (plaquetteHolonomy4D U q))
    (by rw [hmp.map_eq]; exact hf_cont.aestronglyMeasurable)
  rw [hmp.map_eq] at hmap
  have hpt : ∀ U : Link4D N → G,
      s (plaquetteHolonomy4D (linkMul e z U) p) *
        s (plaquetteHolonomy4D (linkMul e z U) q) =
      -(s (plaquetteHolonomy4D U p) * s (plaquetteHolonomy4D U q)) := by
    intro U
    rw [plaquetteHolonomy4D_linkMul_central_involution U p e hz_center hz_sq,
      plaquetteHolonomy4D_linkMul_central_involution U q e hz_center hz_sq,
      hs_pow, hs_pow]
    have hmul : ((-1 : ℝ) ^ plaqIncidence4D p e * s (plaquetteHolonomy4D U p)) *
        ((-1 : ℝ) ^ plaqIncidence4D q e * s (plaquetteHolonomy4D U q)) =
        (-1 : ℝ) ^ (plaqIncidence4D p e + plaqIncidence4D q e) *
          (s (plaquetteHolonomy4D U p) * s (plaquetteHolonomy4D U q)) := by
      rw [pow_add]
      ring
    rw [hmul, hodd.neg_one_pow]
    ring
  simp_rw [hpt, integral_neg] at hmap
  linarith

/-! ## Part 2. Exact incidence structure and second moment `≤ 72` on `boxHalf4D 1` (`P2`) -/

lemma boxHalf_one_zero : boxHalf4D 1 0 = 1 := rfl

lemma boxHalf_one_spatial {j : Fin 4} (hj : j ≠ 0) : boxHalf4D 1 j = 2 := by
  fin_cases j
  · exact (hj rfl).elim
  · rfl
  · rfl
  · rfl

lemma shiftSite_boxHalf_one_zero (x : Site4D (boxHalf4D 1)) :
    shiftSite4D x 0 = x := by
  ext μ
  by_cases hμ : μ = 0
  · subst hμ
    have : Subsingleton (ZMod (boxHalf4D 1 0)) := by
      change Subsingleton (ZMod 1)
      infer_instance
    exact Subsingleton.elim _ _
  · simp [shiftSite4D, hμ]

lemma shiftSite_boxHalf_one_ne_self (x : Site4D (boxHalf4D 1)) {j : Fin 4} (hj : j ≠ 0) :
    shiftSite4D x j ≠ x := by
  apply shiftSite4D_ne_self x j
  rw [boxHalf_one_spatial hj]
  norm_num

lemma shiftSite_boxHalf_one_invol (x : Site4D (boxHalf4D 1)) {j : Fin 4} (hj : j ≠ 0) :
    shiftSite4D (shiftSite4D x j) j = x := by
  ext μ
  by_cases hμ : μ = j
  · subst hμ
    simp only [shiftSite4D, Function.update_self]
    have h2 : boxHalf4D 1 μ = 2 := boxHalf_one_spatial hj
    change x μ + 1 + 1 = x μ
    rw [add_assoc]
    have h11 : (1 : ZMod (boxHalf4D 1 μ)) + 1 = 0 := by
      revert h2
      generalize boxHalf4D 1 μ = n
      rintro rfl
      decide
    rw [h11, add_zero]
  · simp [shiftSite4D, hμ]

lemma shiftSite_boxHalf_one_inj_dir (x : Site4D (boxHalf4D 1)) {j k : Fin 4}
    (hj : j ≠ 0) (hjk : j ≠ k) :
    shiftSite4D x j ≠ shiftSite4D x k := by
  intro heq
  have h1 := congrFun heq j
  simp only [shiftSite4D, Function.update_self, Function.update_of_ne hjk] at h1
  exact shiftSite_boxHalf_one_ne_self x hj (by
    ext μ
    by_cases hμ : μ = j
    · subst hμ
      simpa [shiftSite4D] using h1
    · simp [shiftSite4D, hμ])

/-- Companion plaquette on `boxHalf4D 1`: `(shiftSite4D x j, 0 < j)` for temporal plaquettes
    `(x, 0 < j)` and `p` itself for spatial plaquettes `(x, i < j)` (`1 ≤ i < j`). -/
def companionPlaqHalf1 (p : Plaquette4D (boxHalf4D 1)) : Plaquette4D (boxHalf4D 1) :=
  if p.2.1.1 = 0 then (shiftSite4D p.1 p.2.1.2, p.2) else p

lemma plaqIncidence_temporal_link0 (x : Site4D (boxHalf4D 1)) (ν : Fin 4) (hlt : (0 : Fin 4) < ν) :
    plaqIncidence4D (x, ⟨(0, ν), hlt⟩) (x, 0) = 1 ∧
      plaqIncidence4D (x, ⟨(0, ν), hlt⟩) (shiftSite4D x ν, 0) = 1 := by
  have hν0 : ν ≠ 0 := (ne_of_lt hlt).symm
  have hsh_ne : shiftSite4D x ν ≠ x := shiftSite_boxHalf_one_ne_self x hν0
  constructor
  · unfold plaqIncidence4D
    have hfilt : Finset.univ.filter
        (fun k : Fin 4 ↦ plaqLinks4D (x, ⟨(0, ν), hlt⟩) k = (x, 0)) = {0} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      fin_cases k
      · simp [plaqLinks4D]
      · simp [plaqLinks4D, hν0]
      · simp [plaqLinks4D, hsh_ne]
      · simp [plaqLinks4D, hν0]
    rw [hfilt, Finset.card_singleton]
  · unfold plaqIncidence4D
    have hfilt : Finset.univ.filter
        (fun k : Fin 4 ↦ plaqLinks4D (x, ⟨(0, ν), hlt⟩) k = (shiftSite4D x ν, 0)) = {2} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      fin_cases k
      · simp [plaqLinks4D, hsh_ne.symm]
      · simp [plaqLinks4D, hν0]
      · simp [plaqLinks4D]
      · simp [plaqLinks4D, hν0]
    rw [hfilt, Finset.card_singleton]

lemma plaqIncidence_spatial_links (x : Site4D (boxHalf4D 1)) (μ ν : Fin 4)
    (hμ0 : μ ≠ 0) (hlt : μ < ν) :
    plaqIncidence4D (x, ⟨(μ, ν), hlt⟩) (x, μ) = 1 ∧
      plaqIncidence4D (x, ⟨(μ, ν), hlt⟩) (x, ν) = 1 := by
  have hν0 : ν ≠ 0 := by omega
  have hne : μ ≠ ν := ne_of_lt hlt
  have hshν_ne : shiftSite4D x ν ≠ x := shiftSite_boxHalf_one_ne_self x hν0
  have hshμ_ne : shiftSite4D x μ ≠ x := shiftSite_boxHalf_one_ne_self x hμ0
  constructor
  · unfold plaqIncidence4D
    have hfilt : Finset.univ.filter
        (fun k : Fin 4 ↦ plaqLinks4D (x, ⟨(μ, ν), hlt⟩) k = (x, μ)) = {0} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      fin_cases k
      · simp [plaqLinks4D]
      · simp [plaqLinks4D, hne.symm]
      · simp [plaqLinks4D, hshν_ne]
      · simp [plaqLinks4D, hne.symm]
    rw [hfilt, Finset.card_singleton]
  · unfold plaqIncidence4D
    have hfilt : Finset.univ.filter
        (fun k : Fin 4 ↦ plaqLinks4D (x, ⟨(μ, ν), hlt⟩) k = (x, ν)) = {3} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      fin_cases k
      · simp [plaqLinks4D, hne]
      · simp [plaqLinks4D, hshμ_ne]
      · simp [plaqLinks4D, hne]
      · simp [plaqLinks4D]
    rw [hfilt, Finset.card_singleton]

/-- Every pair `(p, q)` on `boxHalf4D 1` with `q ≠ p` and `q ≠ companionPlaqHalf1 p` admits an
    unpaired link (`plaqIncidence4D p e = 1` and `plaqIncidence4D q e = 0`). -/
lemma exists_unpaired_link_boxHalf_one (p q : Plaquette4D (boxHalf4D 1))
    (hqp : q ≠ p) (hqc : q ≠ companionPlaqHalf1 p) :
    ∃ e : Link4D (boxHalf4D 1), plaqIncidence4D p e = 1 ∧ plaqIncidence4D q e = 0 := by
  rcases p with ⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩
  rcases q with ⟨y, ⟨⟨μ', ν'⟩, hlt'⟩⟩
  by_cases hμ0 : μ = 0
  · subst hμ0
    have hν0 : ν ≠ 0 := (ne_of_lt hlt).symm
    have hinc := plaqIncidence_temporal_link0 x ν hlt
    have hcomp_ne : (y, (⟨(μ', ν'), hlt'⟩ : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 })) ≠
        (shiftSite4D x ν, ⟨(0, ν), hlt⟩) := by
      simpa [companionPlaqHalf1] using hqc
    by_cases hμ'0 : μ' = 0
    · subst hμ'0
      have hν'0 : ν' ≠ 0 := (ne_of_lt hlt').symm
      by_cases hx_in : x = y ∨ x = shiftSite4D y ν'
      · refine ⟨(shiftSite4D x ν, 0), hinc.2, (plaqIncidence4D_eq_zero_iff _ _).mpr fun k ↦ ?_⟩
        rcases hx_in with rfl | hxy
        · have hν_ne : ν' ≠ ν := fun he ↦ hqp (by subst he; rfl)
          fin_cases k
          · simp [plaqLinks4D, (shiftSite_boxHalf_one_ne_self x hν0).symm]
          · simp [plaqLinks4D, hν'0]
          · simp [plaqLinks4D, shiftSite_boxHalf_one_inj_dir x hν'0 hν_ne]
          · simp [plaqLinks4D, hν'0]
        · have hy_eq : y = shiftSite4D x ν' := by
            rw [hxy, shiftSite_boxHalf_one_invol y hν'0]
          have hν_ne : ν' ≠ ν := fun he ↦ hcomp_ne (by subst he; rw [hy_eq])
          fin_cases k
          · simp [plaqLinks4D, hy_eq, shiftSite_boxHalf_one_inj_dir x hν'0 hν_ne]
          · simp [plaqLinks4D, hν'0]
          · simp [plaqLinks4D, ← hxy, (shiftSite_boxHalf_one_ne_self x hν0).symm]
          · simp [plaqLinks4D, hν'0]
      · refine ⟨(x, 0), hinc.1, (plaqIncidence4D_eq_zero_iff _ _).mpr fun k ↦ ?_⟩
        have h1 : y ≠ x := fun he ↦ hx_in (Or.inl he.symm)
        have h2 : shiftSite4D y ν' ≠ x := fun he ↦ hx_in (Or.inr he.symm)
        fin_cases k
        · simp [plaqLinks4D, h1]
        · simp [plaqLinks4D, hν'0]
        · simp [plaqLinks4D, h2]
        · simp [plaqLinks4D, hν'0]
    · have hν'0 : ν' ≠ 0 := by
        intro h
        subst h
        exact Nat.not_lt_zero _ (show μ'.val < 0 from hlt')
      refine ⟨(x, 0), hinc.1, (plaqIncidence4D_eq_zero_iff _ _).mpr fun k ↦ ?_⟩
      fin_cases k <;> simp [plaqLinks4D, hμ'0, hν'0]
  · have hν0 : ν ≠ 0 := by
      intro h
      subst h
      exact Nat.not_lt_zero _ (show μ.val < 0 from hlt)
    have hinc := plaqIncidence_spatial_links x μ ν hμ0 hlt
    by_cases hi_out : μ ≠ μ' ∧ μ ≠ ν'
    · refine ⟨(x, μ), hinc.1, (plaqIncidence4D_eq_zero_iff _ _).mpr fun k ↦ ?_⟩
      fin_cases k <;> simp [plaqLinks4D, hi_out.1.symm, hi_out.2.symm]
    · by_cases hj_out : ν ≠ μ' ∧ ν ≠ ν'
      · refine ⟨(x, ν), hinc.2, (plaqIncidence4D_eq_zero_iff _ _).mpr fun k ↦ ?_⟩
        fin_cases k <;> simp [plaqLinks4D, hj_out.1.symm, hj_out.2.symm]
      · have hplane : μ = μ' ∧ ν = ν' := by
          have h1v : μ.val = μ'.val ∨ μ.val = ν'.val := by
            by_cases h : μ = μ'
            · exact Or.inl (congrArg Fin.val h)
            · exact Or.inr (congrArg Fin.val (Classical.not_not.mp fun h2 ↦ hi_out ⟨h, h2⟩))
          have h2v : ν.val = μ'.val ∨ ν.val = ν'.val := by
            by_cases h : ν = μ'
            · exact Or.inl (congrArg Fin.val h)
            · exact Or.inr (congrArg Fin.val (Classical.not_not.mp fun h2 ↦ hj_out ⟨h, h2⟩))
          have hlt1 : μ.val < ν.val := hlt
          have hlt2 : μ'.val < ν'.val := hlt'
          have heqv : μ.val = μ'.val ∧ ν.val = ν'.val := by omega
          exact ⟨Fin.ext heqv.1, Fin.ext heqv.2⟩
        rcases hplane with ⟨rfl, rfl⟩
        have hyx : y ≠ x := fun he ↦ hqp (by subst he; rfl)
        by_cases hy_sh : shiftSite4D y ν = x
        · have hy_eq : y = shiftSite4D x ν := by
            rw [← hy_sh, shiftSite_boxHalf_one_invol y hν0]
          refine ⟨(x, ν), hinc.2, (plaqIncidence4D_eq_zero_iff _ _).mpr fun k ↦ ?_⟩
          have hne_μν : μ ≠ ν := ne_of_lt hlt
          have h3 : shiftSite4D y μ ≠ x := by
            intro he
            have hc := congrFun he ν
            simp only [hy_eq, shiftSite4D, Function.update_of_ne hne_μν.symm,
              Function.update_self] at hc
            exact shiftSite_boxHalf_one_ne_self x hν0 (by
              ext κ
              by_cases hκ : κ = ν
              · subst hκ
                simpa [shiftSite4D] using hc
              · simp [shiftSite4D, hκ])
          fin_cases k
          · simp [plaqLinks4D, hne_μν]
          · simp [plaqLinks4D, h3]
          · simp [plaqLinks4D, hne_μν]
          · simp [plaqLinks4D, hyx]
        · refine ⟨(x, μ), hinc.1, (plaqIncidence4D_eq_zero_iff _ _).mpr fun k ↦ ?_⟩
          have hne_μν : μ ≠ ν := ne_of_lt hlt
          fin_cases k
          · simp [plaqLinks4D, hyx]
          · simp [plaqLinks4D, hne_μν.symm]
          · simp [plaqLinks4D, hy_sh]
          · simp [plaqLinks4D, hne_μν.symm]

/-- Any continuous class function `s` with `∫ s = 0` and `∫ s^2 ≤ 1` satisfies
    `∫ (wilsonAction4D s 1 U)^2 ≤ 72` on `boxHalf4D 1`. -/
theorem action_sq_integral_boxHalf_one_le_72_of_unit_l2
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (hmean : ∫ g : G, s g ∂(probHaar G) = 0)
    (hl2 : ∫ g : G, (s g) ^ 2 ∂(probHaar G) ≤ 1) :
    ∫ U : Link4D (boxHalf4D 1) → G, wilsonAction4D s 1 U ∂(linkHaar4D G (boxHalf4D 1)) = 0 ∧
      ∫ U : Link4D (boxHalf4D 1) → G,
        (wilsonAction4D s 1 U) ^ 2 ∂(linkHaar4D G (boxHalf4D 1)) ≤ 72 := by
  have hp_gt1 : ∀ p : Plaquette4D (boxHalf4D 1), 1 < boxHalf4D 1 p.2.1.2 := by
    intro p
    have hν0 : p.2.1.2 ≠ 0 := by
      have := p.2.2
      omega
    rw [boxHalf_one_spatial hν0]
    norm_num
  have hp_mean : ∀ p : Plaquette4D (boxHalf4D 1),
      ∫ U : Link4D (boxHalf4D 1) → G,
        s (plaquetteHolonomy4D U p) ∂(linkHaar4D G (boxHalf4D 1)) = 0 := by
    intro p
    rw [integral_plaquette_eq_integral_haar hs p (hp_gt1 p)]
    exact hmean
  have hact_mean : ∫ U : Link4D (boxHalf4D 1) → G,
      wilsonAction4D s 1 U ∂(linkHaar4D G (boxHalf4D 1)) = 0 := by
    unfold wilsonAction4D
    simp only [one_mul]
    exact integral_action_eq_zero_of_mean_zero hs (boxHalf4D 1) hp_mean
  have hp_sq_le : ∀ p : Plaquette4D (boxHalf4D 1),
      ∫ U : Link4D (boxHalf4D 1) → G,
        (s (plaquetteHolonomy4D U p)) ^ 2 ∂(linkHaar4D G (boxHalf4D 1)) ≤ 1 := by
    intro p
    have heq := integral_plaquette_eq_integral_haar (s := fun g ↦ (s g) ^ 2)
      (hs.pow 2) p (hp_gt1 p)
    exact heq.le.trans hl2
  have hpair_le_one : ∀ p q : Plaquette4D (boxHalf4D 1),
      ∫ U : Link4D (boxHalf4D 1) → G,
        s (plaquetteHolonomy4D U p) * s (plaquetteHolonomy4D U q)
          ∂(linkHaar4D G (boxHalf4D 1)) ≤ 1 := by
    intro p q
    have hpt : ∀ U : Link4D (boxHalf4D 1) → G,
        s (plaquetteHolonomy4D U p) * s (plaquetteHolonomy4D U q) ≤
          ((s (plaquetteHolonomy4D U p)) ^ 2 + (s (plaquetteHolonomy4D U q)) ^ 2) / 2 := by
      intro U
      nlinarith [sq_nonneg (s (plaquetteHolonomy4D U p) - s (plaquetteHolonomy4D U q))]
    have hi_prod : Integrable (fun U : Link4D (boxHalf4D 1) → G ↦
        s (plaquetteHolonomy4D U p) * s (plaquetteHolonomy4D U q))
        (linkHaar4D G (boxHalf4D 1)) :=
      integrable_continuous_linkHaar4D G
        ((hs.comp (continuous_plaquetteHolonomy4D G p)).mul
          (hs.comp (continuous_plaquetteHolonomy4D G q)))
    have hi_p2 : Integrable (fun U : Link4D (boxHalf4D 1) → G ↦
        (s (plaquetteHolonomy4D U p)) ^ 2) (linkHaar4D G (boxHalf4D 1)) :=
      integrable_continuous_linkHaar4D G ((hs.comp (continuous_plaquetteHolonomy4D G p)).pow 2)
    have hi_q2 : Integrable (fun U : Link4D (boxHalf4D 1) → G ↦
        (s (plaquetteHolonomy4D U q)) ^ 2) (linkHaar4D G (boxHalf4D 1)) :=
      integrable_continuous_linkHaar4D G ((hs.comp (continuous_plaquetteHolonomy4D G q)).pow 2)
    calc ∫ U : Link4D (boxHalf4D 1) → G,
            s (plaquetteHolonomy4D U p) * s (plaquetteHolonomy4D U q)
              ∂(linkHaar4D G (boxHalf4D 1))
        ≤ ∫ U : Link4D (boxHalf4D 1) → G,
            (((s (plaquetteHolonomy4D U p)) ^ 2 + (s (plaquetteHolonomy4D U q)) ^ 2) / 2)
              ∂(linkHaar4D G (boxHalf4D 1)) :=
          integral_mono hi_prod ((hi_p2.add hi_q2).div_const 2) hpt
      _ = ((∫ U, (s (plaquetteHolonomy4D U p)) ^ 2 ∂(linkHaar4D G (boxHalf4D 1))) +
            (∫ U, (s (plaquetteHolonomy4D U q)) ^ 2 ∂(linkHaar4D G (boxHalf4D 1)))) / 2 := by
          rw [integral_div, integral_add hi_p2 hi_q2]
      _ ≤ (1 + 1) / 2 := by linarith [hp_sq_le p, hp_sq_le q]
      _ = 1 := by norm_num
  have hrow_bound : ∀ p : Plaquette4D (boxHalf4D 1),
      (∑ q : Plaquette4D (boxHalf4D 1),
        ∫ U : Link4D (boxHalf4D 1) → G,
          s (plaquetteHolonomy4D U p) * s (plaquetteHolonomy4D U q)
            ∂(linkHaar4D G (boxHalf4D 1))) ≤
        if p.2.1.1 = 0 then (2 : ℝ) else 1 := by
    intro p
    let f : Plaquette4D (boxHalf4D 1) → ℝ := fun q ↦
      ∫ U : Link4D (boxHalf4D 1) → G,
        s (plaquetteHolonomy4D U p) * s (plaquetteHolonomy4D U q)
          ∂(linkHaar4D G (boxHalf4D 1))
    have hf_zero : ∀ q : Plaquette4D (boxHalf4D 1),
        q ≠ p → q ≠ companionPlaqHalf1 p → f q = 0 := by
      intro q hqp hqc
      obtain ⟨e, hp1, hq0⟩ := exists_unpaired_link_boxHalf_one p q hqp hqc
      exact plaq_pair_integral_zero_of_unpaired_link hs hs_conj hmean p q e hp1 hq0
    by_cases hp0 : p.2.1.1 = 0
    · simp only [hp0, ↓reduceIte]
      have hne_comp : companionPlaqHalf1 p ≠ p := by
        unfold companionPlaqHalf1
        simp only [hp0, ↓reduceIte]
        intro heq
        have hν0 : p.2.1.2 ≠ 0 := by
          have := p.2.2
          omega
        exact shiftSite_boxHalf_one_ne_self p.1 hν0 (congrArg Prod.fst heq)
      have hsum_eq : (∑ q : Plaquette4D (boxHalf4D 1), f q) = f p + f (companionPlaqHalf1 p) := by
        rw [← Finset.sum_pair hne_comp.symm]
        refine (Finset.sum_subset (Finset.subset_univ _) fun q _ hnot ↦ ?_).symm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hnot
        exact hf_zero q (fun he ↦ hnot (Or.inl he)) (fun he ↦ hnot (Or.inr he))
      change (∑ q : Plaquette4D (boxHalf4D 1), f q) ≤ 2
      rw [hsum_eq]
      linarith [hpair_le_one p p, hpair_le_one p (companionPlaqHalf1 p)]
    · simp only [hp0, ↓reduceIte]
      have hcomp_eq : companionPlaqHalf1 p = p := by simp [companionPlaqHalf1, hp0]
      have hsum_eq : (∑ q : Plaquette4D (boxHalf4D 1), f q) = f p := by
        refine Finset.sum_eq_single p (fun q _ hqp ↦ ?_) (fun h ↦ (h (Finset.mem_univ p)).elim)
        exact hf_zero q hqp (by rwa [hcomp_eq])
      change (∑ q : Plaquette4D (boxHalf4D 1), f q) ≤ 1
      rw [hsum_eq]
      exact hpair_le_one p p
  refine ⟨hact_mean, ?_⟩
  have hexpand : ∀ U : Link4D (boxHalf4D 1) → G,
      (wilsonAction4D s 1 U) ^ 2 =
        ∑ p : Plaquette4D (boxHalf4D 1), ∑ q : Plaquette4D (boxHalf4D 1),
          s (plaquetteHolonomy4D U p) * s (plaquetteHolonomy4D U q) := by
    intro U
    unfold wilsonAction4D
    simp only [one_mul, sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ ↦ Finset.mul_sum _ _ _
  simp_rw [hexpand]
  have hint_pq : ∀ p q : Plaquette4D (boxHalf4D 1),
      Integrable (fun U : Link4D (boxHalf4D 1) → G ↦
        s (plaquetteHolonomy4D U p) * s (plaquetteHolonomy4D U q))
        (linkHaar4D G (boxHalf4D 1)) := fun p q ↦
    integrable_continuous_linkHaar4D G
      ((hs.comp (continuous_plaquetteHolonomy4D G p)).mul
        (hs.comp (continuous_plaquetteHolonomy4D G q)))
  have hint_p : ∀ p : Plaquette4D (boxHalf4D 1),
      Integrable (fun U : Link4D (boxHalf4D 1) → G ↦
        ∑ q : Plaquette4D (boxHalf4D 1),
          s (plaquetteHolonomy4D U p) * s (plaquetteHolonomy4D U q))
        (linkHaar4D G (boxHalf4D 1)) := fun p ↦
    integrable_finsetSum Finset.univ fun q _ ↦ hint_pq p q
  rw [integral_finsetSum Finset.univ fun p _ ↦ hint_p p]
  have hswap_in : (∑ p : Plaquette4D (boxHalf4D 1),
      ∫ U : Link4D (boxHalf4D 1) → G,
        (∑ q : Plaquette4D (boxHalf4D 1),
          s (plaquetteHolonomy4D U p) * s (plaquetteHolonomy4D U q))
          ∂(linkHaar4D G (boxHalf4D 1))) =
      ∑ p : Plaquette4D (boxHalf4D 1), ∑ q : Plaquette4D (boxHalf4D 1),
        ∫ U : Link4D (boxHalf4D 1) → G,
          s (plaquetteHolonomy4D U p) * s (plaquetteHolonomy4D U q)
            ∂(linkHaar4D G (boxHalf4D 1)) := by
    refine Finset.sum_congr rfl fun p _ ↦ integral_finsetSum Finset.univ fun q _ ↦ hint_pq p q
  rw [hswap_in]
  calc (∑ p : Plaquette4D (boxHalf4D 1), ∑ q : Plaquette4D (boxHalf4D 1),
          ∫ U : Link4D (boxHalf4D 1) → G,
            s (plaquetteHolonomy4D U p) * s (plaquetteHolonomy4D U q)
              ∂(linkHaar4D G (boxHalf4D 1)))
      ≤ ∑ p : Plaquette4D (boxHalf4D 1), (if p.2.1.1 = 0 then (2 : ℝ) else 1) :=
        Finset.sum_le_sum fun p _ ↦ hrow_bound p
    _ = 72 := by
        rw [Fintype.sum_prod_type]
        dsimp only
        have huniv6 : (Finset.univ : Finset { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) =
            {⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(0, 3), by decide⟩,
             ⟨(1, 2), by decide⟩, ⟨(1, 3), by decide⟩, ⟨(2, 3), by decide⟩} := by
          ext ⟨⟨i, j⟩, hij⟩
          fin_cases i <;> fin_cases j <;> simp at hij ⊢
        have hplanes :
            (∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
              if pq.1.1 = 0 then (2 : ℝ) else 1) = 9 := by
          rw [huniv6]
          simp
          norm_num
        simp only [hplanes]
        rw [Finset.sum_const, Finset.card_univ, card_site4D, nsmul_eq_mul]
        simp [Fin.prod_univ_four, boxHalf4D]
        norm_num

/-- Every `CompactNonAbelianGaugeCarrier G d` satisfies `∫_G (C.wilsonPlaq g)^2 dμ(g) ≤ 1`
    with NO `d ^ 2` factor, via `CompactHaarPeterWeyl.schur_self_character_norm`. -/
theorem carrier_wilsonPlaq_sq_integral_le_one
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) :
    ∫ g : G, (C.wilsonPlaq g) ^ 2 ∂(probHaar G) ≤ 1 := by
  have hd_pos : 0 < d := by
    have := C.two_le_dim
    omega
  have hnorm1 : ∫ g : G, ‖C.rep.char g‖ ^ 2 ∂(probHaar G) = 1 :=
    schur_self_character_norm hd_pos C.rep C.subspace_irred.toIsSchurIrreducible
  rw [← hnorm1]
  refine integral_mono
    ((C.continuous_wilsonPlaq.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    (((C.rep.continuous_char.norm).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    fun g ↦ ?_
  change ((C.rep.char g).re) ^ 2 ≤ ‖C.rep.char g‖ ^ 2
  have hre : |(C.rep.char g).re| ≤ ‖C.rep.char g‖ := Complex.abs_re_le_norm (C.rep.char g)
  nlinarith [abs_nonneg ((C.rep.char g).re), sq_abs ((C.rep.char g).re)]

/-- **SECOND MOMENT `≤ 72` ON `boxHalf4D 1` (`P2`, DIMENSION-FREE):**
    For every `CompactNonAbelianGaugeCarrier G d` (`d ≥ 2`), `∫ wilsonAction4D C.wilsonPlaq 1 U = 0`
    and `∫ (wilsonAction4D C.wilsonPlaq 1 U) ^ 2 ≤ 72` on `boxHalf4D 1 = ![1, 2, 2, 2]`. -/
theorem wilsonAction_sq_integral_boxHalf_one_le_72
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) :
    ∫ U : Link4D (boxHalf4D 1) → G,
        wilsonAction4D C.wilsonPlaq 1 U ∂(linkHaar4D G (boxHalf4D 1)) = 0 ∧
      ∫ U : Link4D (boxHalf4D 1) → G,
        (wilsonAction4D C.wilsonPlaq 1 U) ^ 2 ∂(linkHaar4D G (boxHalf4D 1)) ≤ 72 :=
  action_sq_integral_boxHalf_one_le_72_of_unit_l2
    C.continuous_wilsonPlaq
    (fun h u ↦ C.wilsonPlaq_conj h u)
    (integral_charPlaq_eq_zero C.two_le_dim C.rep C.subspace_irred)
    (carrier_wilsonPlaq_sq_integral_le_one C)

/-! ## Part 3. Quadratic bound `104 * β ^ 2` at side `1` (`P3`) -/

/-- Normalized single-plaquette character `(1 / d) Re χ_R(g)` bounded pointwise by `1`. -/
def normPlaq {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d) (g : G) : ℝ :=
  C.wilsonPlaq g / (d : ℝ)

lemma abs_normPlaq_le_one {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d) (g : G) :
    |normPlaq C g| ≤ 1 := by
  unfold normPlaq
  have hd_pos : (0 : ℝ) < (d : ℝ) := by
    have := C.two_le_dim
    positivity
  rw [abs_div, abs_of_pos hd_pos, div_le_one hd_pos]
  exact abs_charPlaq_le_dim G C.rep g

lemma exp_le_quadratic_13_18 {y : ℝ} (hy : |y| ≤ 1) :
    Real.exp y ≤ 1 + y + (13 / 18 : ℝ) * y ^ 2 := by
  have hb := Real.exp_bound hy (n := 3) (by decide)
  have hsum : (∑ m ∈ Finset.range 3, y ^ m / (m.factorial : ℝ)) = 1 + y + y ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum] at hb
  have hdiff : Real.exp y - (1 + y + y ^ 2 / 2) ≤ |y| ^ 3 * ((Nat.succ 3 : ℝ) / ((Nat.factorial 3 : ℝ) * 3)) :=
    (le_abs_self _).trans hb
  have hfac : ((Nat.succ 3 : ℝ) / ((Nat.factorial 3 : ℝ) * 3)) = 2 / 9 := by
    norm_num [Nat.factorial]
  rw [hfac] at hdiff
  have hpow3 : |y| ^ 3 ≤ y ^ 2 := by
    calc |y| ^ 3 = |y| * |y| ^ 2 := by ring
      _ ≤ 1 * |y| ^ 2 := mul_le_mul_of_nonneg_right hy (sq_nonneg _)
      _ = y ^ 2 := by rw [one_mul, sq_abs]
  linarith [mul_le_mul_of_nonneg_right hpow3 (by norm_num : (0 : ℝ) ≤ 2 / 9)]

/-- General quadratic partition and swap-defect bound at side `1` from supremum `B`, zero mean,
    and unit-`L²` character norm. -/
theorem swapDefect4D_one_le_104_mul_sq_of_bounds
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    {B : ℝ} (hB_pos : 0 < B) (hB : ∀ g : G, |s g| ≤ B)
    (hmean : ∫ g : G, s g ∂(probHaar G) = 0)
    (hl2 : ∫ g : G, (s g) ^ 2 ∂(probHaar G) ≤ 1)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβB : β ≤ 1 / (48 * B)) :
    1 ≤ wilsonPartition4D G s β (boxFull4D 1) ∧
      wilsonPartition4D G s β (boxHalf4D 1) ≤ 1 + 52 * β ^ 2 ∧
      swapDefect4D G s β 1 ≤ 104 * β ^ 2 := by
  have hfull_mean : ∀ p : Plaquette4D (boxFull4D 1),
      ∫ U : Link4D (boxFull4D 1) → G,
        s (plaquetteHolonomy4D U p) ∂(linkHaar4D G (boxFull4D 1)) = 0 := by
    intro p
    have hp2 : 1 < boxFull4D 1 p.2.1.2 := by
      rcases p with ⟨_, ⟨⟨_, ν⟩, _⟩⟩
      fin_cases ν <;> simp [boxFull4D]
    rw [integral_plaquette_eq_integral_haar hs p hp2]
    exact hmean
  have hZfull : 1 ≤ wilsonPartition4D G s β (boxFull4D 1) :=
    one_le_wilsonPartition4D_of_mean_zero hs (boxFull4D 1) hfull_mean β
  obtain ⟨hact0, hact72⟩ :=
    action_sq_integral_boxHalf_one_le_72_of_unit_l2 hs hs_conj hmean hl2
  have hcard48 : (Fintype.card (Plaquette4D (boxHalf4D 1)) : ℝ) = 48 := by
    have h := card_plaquette4D_half 1
    norm_num at h
    exact_mod_cast h
  have hpt_abs : ∀ U : Link4D (boxHalf4D 1) → G, |wilsonAction4D s β U| ≤ 1 := by
    intro U
    unfold wilsonAction4D
    rw [abs_mul, abs_of_nonneg hβ0]
    have hsum_le : |∑ p : Plaquette4D (boxHalf4D 1), s (plaquetteHolonomy4D U p)| ≤ 48 * B := by
      calc |∑ p : Plaquette4D (boxHalf4D 1), s (plaquetteHolonomy4D U p)|
          ≤ ∑ p : Plaquette4D (boxHalf4D 1), |s (plaquetteHolonomy4D U p)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p : Plaquette4D (boxHalf4D 1), B := Finset.sum_le_sum fun _ _ ↦ hB _
        _ = 48 * B := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard48]
    calc β * |∑ p : Plaquette4D (boxHalf4D 1), s (plaquetteHolonomy4D U p)|
        ≤ (1 / (48 * B)) * (48 * B) :=
          mul_le_mul hβB hsum_le (abs_nonneg _) (by positivity)
      _ = 1 := one_div_mul_cancel (by positivity)
  have hSc : Continuous (fun U : Link4D (boxHalf4D 1) → G ↦ wilsonAction4D s 1 U) := by
    unfold wilsonAction4D
    exact continuous_const.mul
      (continuous_finsetSum _ fun p _ ↦ hs.comp (continuous_plaquetteHolonomy4D G p))
  have hZhalf : wilsonPartition4D G s β (boxHalf4D 1) ≤ 1 + 52 * β ^ 2 := by
    have hpt : ∀ U : Link4D (boxHalf4D 1) → G,
        wilsonBoltzmann4D s β U ≤
          1 + β * wilsonAction4D s 1 U + ((13 / 18 : ℝ) * β ^ 2) * (wilsonAction4D s 1 U) ^ 2 := by
      intro U
      have hscale : wilsonAction4D s β U = β * wilsonAction4D s 1 U := by
        unfold wilsonAction4D
        ring
      have h1 := exp_le_quadratic_13_18 (hpt_abs U)
      unfold wilsonBoltzmann4D
      rw [hscale] at h1 ⊢
      linarith [show (13 / 18 : ℝ) * (β * wilsonAction4D s 1 U) ^ 2 =
        ((13 / 18 : ℝ) * β ^ 2) * (wilsonAction4D s 1 U) ^ 2 by ring]
    have hi_boltz := integrable_continuous_linkHaar4D G
      (continuous_wilsonBoltzmann4D G (N := boxHalf4D 1) hs β)
    have hi_lin : Integrable (fun U : Link4D (boxHalf4D 1) → G ↦ β * wilsonAction4D s 1 U)
        (linkHaar4D G (boxHalf4D 1)) :=
      integrable_continuous_linkHaar4D G (continuous_const.mul hSc)
    have hi_quad : Integrable (fun U : Link4D (boxHalf4D 1) → G ↦
        ((13 / 18 : ℝ) * β ^ 2) * (wilsonAction4D s 1 U) ^ 2) (linkHaar4D G (boxHalf4D 1)) :=
      integrable_continuous_linkHaar4D G (continuous_const.mul (hSc.pow 2))
    calc wilsonPartition4D G s β (boxHalf4D 1)
        ≤ ∫ U : Link4D (boxHalf4D 1) → G,
            (1 + β * wilsonAction4D s 1 U +
              ((13 / 18 : ℝ) * β ^ 2) * (wilsonAction4D s 1 U) ^ 2)
              ∂(linkHaar4D G (boxHalf4D 1)) :=
          integral_mono hi_boltz ((integrable_const 1).add hi_lin |>.add hi_quad) hpt
      _ = (∫ _U : Link4D (boxHalf4D 1) → G, (1 : ℝ) ∂(linkHaar4D G (boxHalf4D 1))) +
            β * (∫ U, wilsonAction4D s 1 U ∂(linkHaar4D G (boxHalf4D 1))) +
            ((13 / 18 : ℝ) * β ^ 2) *
              (∫ U, (wilsonAction4D s 1 U) ^ 2 ∂(linkHaar4D G (boxHalf4D 1))) := by
          have hsplit1 : (∫ U : Link4D (boxHalf4D 1) → G,
              (1 + β * wilsonAction4D s 1 U +
                ((13 / 18 : ℝ) * β ^ 2) * (wilsonAction4D s 1 U) ^ 2)
              ∂(linkHaar4D G (boxHalf4D 1))) =
            (∫ U : Link4D (boxHalf4D 1) → G,
                (1 + β * wilsonAction4D s 1 U) ∂(linkHaar4D G (boxHalf4D 1))) +
              ∫ U : Link4D (boxHalf4D 1) → G,
                ((13 / 18 : ℝ) * β ^ 2) * (wilsonAction4D s 1 U) ^ 2
                ∂(linkHaar4D G (boxHalf4D 1)) :=
            integral_add (by simpa [Pi.add_apply] using (integrable_const (1 : ℝ)).add hi_lin)
              hi_quad
          have hsplit2 : (∫ U : Link4D (boxHalf4D 1) → G,
              (1 + β * wilsonAction4D s 1 U) ∂(linkHaar4D G (boxHalf4D 1))) =
            (∫ _U : Link4D (boxHalf4D 1) → G, (1 : ℝ) ∂(linkHaar4D G (boxHalf4D 1))) +
              ∫ U : Link4D (boxHalf4D 1) → G,
                β * wilsonAction4D s 1 U ∂(linkHaar4D G (boxHalf4D 1)) :=
            integral_add (integrable_const (1 : ℝ)) hi_lin
          rw [hsplit1, hsplit2, integral_const_mul, integral_const_mul]
      _ = 1 + ((13 / 18 : ℝ) * β ^ 2) *
            (∫ U, (wilsonAction4D s 1 U) ^ 2 ∂(linkHaar4D G (boxHalf4D 1))) := by
          rw [hact0, mul_zero, add_zero]
          simp
      _ ≤ 1 + ((13 / 18 : ℝ) * β ^ 2) * 72 := by
          linarith [mul_le_mul_of_nonneg_left hact72 (by positivity : 0 ≤ (13 / 18 : ℝ) * β ^ 2)]
      _ = 1 + 52 * β ^ 2 := by ring
  refine ⟨hZfull, hZhalf, ?_⟩
  rw [swapDefect4D_of_nonneg G s hβ0 one_pos]
  have hlog_full : 0 ≤ Real.log (wilsonPartition4D G s β (boxFull4D 1)) :=
    Real.log_nonneg hZfull
  have hlog_half : Real.log (wilsonPartition4D G s β (boxHalf4D 1)) ≤ 52 * β ^ 2 := by
    have hpos := wilsonPartition4D_pos G hs β (boxHalf4D 1)
    have hlog1 := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 52 * β ^ 2)
    have hlog_mono := Real.log_le_log hpos hZhalf
    linarith
  linarith

/-- **NORMALIZED QUADRATIC SWAP-DEFECT BOUND (`P3a`, DIMENSION-FREE CUTOFF `β ≤ 1 / 48`):**
    For `normPlaq C = C.wilsonPlaq / d` and ALL `0 ≤ β ≤ 1 / 48`, `Z_half ≤ 1 + 52 * β ^ 2`
    and `swapDefect4D G (normPlaq C) β 1 ≤ 104 * β ^ 2` independently of `d`. -/
theorem normPlaq_swapDefect4D_one_le_104_mul_sq
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β ≤ 1 / 48) :
    1 ≤ wilsonPartition4D G (normPlaq C) β (boxFull4D 1) ∧
      wilsonPartition4D G (normPlaq C) β (boxHalf4D 1) ≤ 1 + 52 * β ^ 2 ∧
      swapDefect4D G (normPlaq C) β 1 ≤ 104 * β ^ 2 := by
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by
    have := C.two_le_dim
    exact_mod_cast (by omega : 1 ≤ d)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  refine swapDefect4D_one_le_104_mul_sq_of_bounds
    (C.continuous_wilsonPlaq.div_const (d : ℝ))
    (fun h u ↦ by simp [normPlaq, C.wilsonPlaq_conj h u])
    one_pos (abs_normPlaq_le_one C)
    (by
      have hw0 : ∫ g : G, C.wilsonPlaq g ∂(probHaar G) = 0 :=
        integral_charPlaq_eq_zero C.two_le_dim C.rep C.subspace_irred
      change ∫ g : G, C.wilsonPlaq g / (d : ℝ) ∂(probHaar G) = 0
      rw [integral_div, hw0, zero_div])
    (by
      have hsq : (fun g : G ↦ (C.wilsonPlaq g / (d : ℝ)) ^ 2) =
          fun g : G ↦ (C.wilsonPlaq g) ^ 2 / (d : ℝ) ^ 2 := by
        funext g
        ring
      rw [hsq, integral_div]
      calc (∫ g : G, (C.wilsonPlaq g) ^ 2 ∂(probHaar G)) / (d : ℝ) ^ 2
          ≤ 1 / (d : ℝ) ^ 2 := div_le_div_of_nonneg_right
            (carrier_wilsonPlaq_sq_integral_le_one C) (by positivity)
        _ ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ hd1) (by positivity))
    hβ0 (by simpa using hβ)

/-- **UNNORMALIZED `C.wilsonPlaq` QUADRATIC BOUND (`P3b`, `d`-FREE COEFFICIENT `104`):**
    For every `CompactNonAbelianGaugeCarrier G d` and every `0 ≤ β ≤ 1 / (48 * d)`,
    `1 ≤ Z_full`, `Z_half ≤ 1 + 52 * β ^ 2`, and `swapDefect4D G C.wilsonPlaq β 1 ≤ 104 * β ^ 2`. -/
theorem swapDefect4D_one_le_104_mul_sq
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β ≤ 1 / (48 * (d : ℝ))) :
    1 ≤ wilsonPartition4D G C.wilsonPlaq β (boxFull4D 1) ∧
      wilsonPartition4D G C.wilsonPlaq β (boxHalf4D 1) ≤ 1 + 52 * β ^ 2 ∧
      swapDefect4D G C.wilsonPlaq β 1 ≤ 104 * β ^ 2 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by
    have := C.two_le_dim
    positivity
  exact swapDefect4D_one_le_104_mul_sq_of_bounds
    C.continuous_wilsonPlaq
    (fun h u ↦ C.wilsonPlaq_conj h u)
    hd_pos (abs_charPlaq_le_dim G C.rep)
    (integral_charPlaq_eq_zero C.two_le_dim C.rep C.subspace_irred)
    (carrier_wilsonPlaq_sq_integral_le_one C)
    hβ0 hβ

/-! ## Part 4. Universal side-independent strong-coupling cold bands & two-sided control (`P4`) -/

lemma swapDefect4D_normPlaq_eq {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) {β : ℝ} (hβ0 : 0 ≤ β) (N : ℕ) :
    swapDefect4D G (normPlaq C) β N = swapDefect4D G C.wilsonPlaq (β / (d : ℝ)) N := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by
    have := C.two_le_dim
    positivity
  by_cases hN : 0 < N
  · have : NeZero N := ⟨hN.ne'⟩
    rw [swapDefect4D_of_nonneg G (normPlaq C) hβ0 hN,
      swapDefect4D_of_nonneg G C.wilsonPlaq (div_nonneg hβ0 hd_pos.le) hN]
    have hpart : ∀ M : Fin 4 → ℕ, [∀ μ, NeZero (M μ)] →
        wilsonPartition4D G (normPlaq C) β M =
          wilsonPartition4D G C.wilsonPlaq (β / (d : ℝ)) M := by
      intro M _
      unfold wilsonPartition4D wilsonBoltzmann4D wilsonAction4D normPlaq
      refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
      dsimp only
      congr 1
      rw [← Finset.sum_div]
      ring
    rw [hpart (boxHalf4D N), hpart (boxFull4D N)]
  · have hN0 : N = 0 := by omega
    subst hN0
    simp [swapDefect4D]

/-- **DIMENSION- AND SIDE-INDEPENDENT COLD BAND ON `normPlaq C` (`P4a`):**
    For every `CompactNonAbelianGaugeCarrier G d`,
    (1) `0 ≤ β ≤ 1 / 92` is cold (`swapDefect4D ≤ 1 / 80`) for every `N ≥ 64` (and `N ≥ 32`);
    (2) `0 ≤ β ≤ 1 / 123` is cold (`swapDefect4D ≤ 1 / 80`) for EVERY positive side `N ≥ 1`. -/
theorem normPlaq_uniform_cold_band
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) :
    (∀ {β : ℝ}, 0 ≤ β → β ≤ 1 / 92 → ∀ {N : ℕ}, 64 ≤ N →
      swapDefect4D G (normPlaq C) β N ≤ 1 / 80) ∧
    (∀ {β : ℝ}, 0 ≤ β → β ≤ 1 / 123 → ∀ {N : ℕ}, 0 < N →
      swapDefect4D G (normPlaq C) β N ≤ 1 / 80) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by
    have := C.two_le_dim
    positivity
  constructor
  · intro β hβ0 hβ92 N hN64
    have h1 := (normPlaq_swapDefect4D_one_le_104_mul_sq C hβ0 (by linarith)).2.2
    have hsq : β ^ 2 ≤ (1 / 92 : ℝ) ^ 2 := pow_le_pow_left₀ hβ0 hβ92 2
    have hcold1 : swapDefect4D G C.wilsonPlaq (β / (d : ℝ)) 1 ≤ 1 / 80 := by
      rw [← swapDefect4D_normPlaq_eq C hβ0 1]
      linarith
    rw [swapDefect4D_normPlaq_eq C hβ0 N]
    exact (carrier_far C (β / (d : ℝ)) one_pos hcold1 (by omega : 32 * 1 ≤ N)).1.trans hcold1
  · intro β hβ0 hβ123 N hN
    have h1 := (normPlaq_swapDefect4D_one_le_104_mul_sq C hβ0 (by linarith)).2.2
    have hsq : β ^ 2 ≤ (1 / 123 : ℝ) ^ 2 := pow_le_pow_left₀ hβ0 hβ123 2
    have hunit : swapDefect4D G C.wilsonPlaq (β / (d : ℝ)) 1 ≤ 139 / 20000 := by
      rw [← swapDefect4D_normPlaq_eq C hβ0 1]
      linarith
    rw [swapDefect4D_normPlaq_eq C hβ0 N]
    exact cold_every_side_of_unit C.interfaceICrit_swapDefect4D (carrier_enlargementLaws C)
      hunit hN

/-- **UNIVERSAL CARRIER COLD BAND ON `C.wilsonPlaq` (`P4b`):**
    For every `CompactNonAbelianGaugeCarrier G d` (`d ≥ 2`, so `48 * d ≥ 96 > 92`),
    (1) `0 ≤ β ≤ 1 / (48 * d)` gives `swapDefect4D G C.wilsonPlaq β N ≤ 1 / 80`
        for every `N ≥ 64`;
    (2) `0 ≤ β ≤ min (1 / 123) (1 / (48 * d))` gives `swapDefect4D G C.wilsonPlaq β N ≤ 1 / 80`
        for EVERY `N ≥ 1`. -/
theorem carrier_uniform_cold_band
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) :
    (∀ {β : ℝ}, 0 ≤ β → β ≤ 1 / (48 * (d : ℝ)) → ∀ {N : ℕ}, 64 ≤ N →
      swapDefect4D G C.wilsonPlaq β N ≤ 1 / 80) ∧
    (∀ {β : ℝ}, 0 ≤ β → β ≤ min (1 / 123) (1 / (48 * (d : ℝ))) → ∀ {N : ℕ}, 0 < N →
      swapDefect4D G C.wilsonPlaq β N ≤ 1 / 80) := by
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast C.two_le_dim
  have h48d_le_96 : 1 / (48 * (d : ℝ)) ≤ 1 / 96 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  constructor
  · intro β hβ0 h48d N hN64
    have h92 : β ≤ 1 / 92 := h48d.trans (h48d_le_96.trans (by norm_num))
    have h1 := (swapDefect4D_one_le_104_mul_sq C hβ0 h48d).2.2
    have hsq : β ^ 2 ≤ (1 / 92 : ℝ) ^ 2 := pow_le_pow_left₀ hβ0 h92 2
    have hcold1 : swapDefect4D G C.wilsonPlaq β 1 ≤ 1 / 80 := by linarith
    exact (carrier_far C β one_pos hcold1 (by omega : 32 * 1 ≤ N)).1.trans hcold1
  · intro β hβ0 hβ N hN
    have h123 : β ≤ 1 / 123 := hβ.trans (min_le_left _ _)
    have h48d : β ≤ 1 / (48 * (d : ℝ)) := hβ.trans (min_le_right _ _)
    have h1 := (swapDefect4D_one_le_104_mul_sq C hβ0 h48d).2.2
    have hsq : β ^ 2 ≤ (1 / 123 : ℝ) ^ 2 := pow_le_pow_left₀ hβ0 h123 2
    have hunit : swapDefect4D G C.wilsonPlaq β 1 ≤ 139 / 20000 := by linarith
    exact cold_every_side_of_unit C.interfaceICrit_swapDefect4D (carrier_enlargementLaws C)
      hunit hN

/-- **WILSON'S `SU(2)` COLD BAND (`P4c`, IMPROVING `1 / 859` AND `1 / 1152` TO `1 / 96` AND `1 / 123`):**
    On `SU2Group` (`d = 2`), `(1 / 96 : ℝ) ≤ LastColdCoupling.lastCold N` for all `N ≥ 64` (and `N ≥ 32`)
    and `(1 / 123 : ℝ) ≤ LastColdCoupling.lastCold N` for EVERY positive side `N ≥ 1`. -/
theorem su2_uniform_cold_band :
    (∀ {N : ℕ}, 64 ≤ N → (1 / 96 : ℝ) ≤ LastColdCoupling.lastCold N) ∧
    (∀ {N : ℕ}, 0 < N → (1 / 123 : ℝ) ≤ LastColdCoupling.lastCold N) := by
  have hsu2_eq : su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq =
      su2GaugeCarrier.wilsonPlaq := rfl
  constructor
  · intro N hN64
    refine le_lastCold (by omega) ?_
    rw [hsu2_eq]
    exact (carrier_uniform_cold_band su2GaugeCarrier).1 (by norm_num) (by norm_num) hN64
  · intro N hN
    refine le_lastCold hN ?_
    rw [hsu2_eq]
    exact (carrier_uniform_cold_band su2GaugeCarrier).2 (by norm_num) (by norm_num) hN

/-- **UNIVERSAL SIMPLE LIE GROUP COLD BAND (`P4d`):**
    For every `(G, L : IsCompactConnectedSimpleLieGroup G)`,
    `1 / (48 * L.repDim) ≤ lastColdOf G L N` for all `N ≥ 64` and
    `min (1 / 123) (1 / (48 * L.repDim)) ≤ lastColdOf G L N` for ALL `N ≥ 1`. -/
theorem simpleLie_uniform_cold_band
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    (∀ {N : ℕ}, 64 ≤ N →
      (1 / (48 * (L.repDim : ℝ))) ≤ lastColdOf G L N) ∧
    (∀ {N : ℕ}, 0 < N →
      min (1 / 123 : ℝ) (1 / (48 * (L.repDim : ℝ))) ≤ lastColdOf G L N) := by
  have hd_pos : (0 : ℝ) < (L.repDim : ℝ) := by
    have := L.carrier.two_le_dim
    positivity
  constructor
  · intro N hN64
    refine le_lastColdOf G L (by omega) ?_
    exact (carrier_uniform_cold_band L.carrier).1 (by positivity) le_rfl hN64
  · intro N hN
    refine le_lastColdOf G L hN ?_
    exact (carrier_uniform_cold_band L.carrier).2 (by positivity) le_rfl hN

/-- **TWO-SIDED CONTROL (`const_one_action_sq_eq_2304`):**
    When the zero-mean character condition fails (`s = 1`), the second moment on `boxHalf4D 1`
    jumps from `≤ 72` to `48 ^ 2 = 2304`. -/
theorem const_one_action_sq_eq_2304
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] :
    ∫ U : Link4D (boxHalf4D 1) → G,
      (wilsonAction4D (fun _ : G ↦ (1 : ℝ)) 1 U) ^ 2 ∂(linkHaar4D G (boxHalf4D 1)) = 2304 := by
  have hcard48 : (Fintype.card (Plaquette4D (boxHalf4D 1)) : ℝ) = 48 := by
    have h := card_plaquette4D_half 1
    norm_num at h
    exact_mod_cast h
  have hconst : ∀ U : Link4D (boxHalf4D 1) → G,
      (wilsonAction4D (fun _ : G ↦ (1 : ℝ)) 1 U) ^ 2 = 2304 := by
    intro U
    unfold wilsonAction4D
    rw [one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard48]
    norm_num
  simp_rw [hconst]
  simp

end

end Aperanton.SecondMomentColdBand4D

#print axioms Aperanton.SecondMomentColdBand4D.plaq_pair_integral_zero_of_unpaired_link
#print axioms Aperanton.SecondMomentColdBand4D.plaq_pair_integral_zero_of_central_involution
#print axioms Aperanton.SecondMomentColdBand4D.wilsonAction_sq_integral_boxHalf_one_le_72
#print axioms Aperanton.SecondMomentColdBand4D.normPlaq_swapDefect4D_one_le_104_mul_sq
#print axioms Aperanton.SecondMomentColdBand4D.swapDefect4D_one_le_104_mul_sq
#print axioms Aperanton.SecondMomentColdBand4D.normPlaq_uniform_cold_band
#print axioms Aperanton.SecondMomentColdBand4D.carrier_uniform_cold_band
#print axioms Aperanton.SecondMomentColdBand4D.su2_uniform_cold_band
#print axioms Aperanton.SecondMomentColdBand4D.simpleLie_uniform_cold_band
#print axioms Aperanton.SecondMomentColdBand4D.const_one_action_sq_eq_2304
