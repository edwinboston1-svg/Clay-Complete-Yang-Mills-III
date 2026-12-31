/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.NestedBallMartingaleMGFAndShellVariance4D
import Aperanton.CentreFluxEater4D

/-!
# Smoothed `2r + 1` Tangential Collar Good Event, `§9AU` Equivalence, & Cutoff Immunity (`TCSE`)

Resolves the `CL2` outer-collar support-disjointness audit (`§9AU`, commit `5425a96616`):

1. **`TCSE1` (`collarCutoffConfig4D`, `ballCondExpect_ballIncrement_eq_collarCutoff`,
   `outerDisjointEvent_shellBound_iff_unconditioned`):**
   Formalizes the exact equivalence noted in `§9AU`: defining `collarCutoffConfig4D M r₂ z W` equal
   to `W` on `{e | torusInfDist M z e.1 ≤ r₂ + 2}` and `1` beyond, `CL2`
   (`ballCondExpect_ballIncrement_fn_congr_outerCollar`) proves that the conditional shell law at
   `W` equals that at `collarCutoffConfig4D M r₂ z W`. Hence for **every** event `E` containing all
   such cutoffs (in particular any event reading only links at distance `≥ r₂ + 3` that contains
   `fun _ ↦ 1`), `(∀ W ∈ E, ballCondExpect ≤ B) ↔ (∀ W, ballCondExpect ≤ B)`.
2. **`TCSE2` (`tangentialCollarSite4D`, `tangentialCollarPlaq4D`,
   `tangentialCollarPlaq_links_in_thinCollar`, `smoothedTangentialCollarDeficit4D`,
   `smoothedTangentialCollarGoodEvent4D`, `smoothedTangentialCollar_laws`):**
   Constructs the `(2r)^3`-site scale-`r` smoothed tangential `(1, 2)`-plaquette collar observable
   on the face `x 0 = ((2 * r + 1 : ℕ) : ZMod M)` (`1 ≤ r`, `4 * r + 3 ≤ M`). Proves that **all
   four links** of every face plaquette satisfy **both** `¬ ballLinkPred M (2 * r) 0 e` (strictly
   exterior to `B_{2r}(0)`) **and** `torusInfDist M 0 e.1 = 2 * r + 1 ≤ 2 * r + 2` (100% inside
   `CL2`'s thin collar!), so `smoothedTangentialCollarGoodEvent4D` is open, Borel-measurable,
   gauge-invariant, exterior to `B_{2r}(0)`, AND **cutoff-immune**:
   `W ∈ E ↔ collarCutoffConfig4D M (2 * r) 0 W ∈ E`!
3. **`TCSE3` (`smoothedTangentialCollar_markov_compl_le`, `piecewiseCollarShellEvent4D`,
   `dyadicShellGoodEventMGF4D_of_tangentialCollar`):**
   Proves the Markov bad-event complement bound and wires `piecewiseCollarShellEvent4D` directly
   into `NestedBallMartingaleMGFAndShellVariance4D.DyadicShellGoodEventMGF4D`.
4. **`TCSE4` (`su2LandauCollarFoil4D`, `su2LandauCollarFoil_cutoff_refused_by_tangentialCollar`,
   Rule 15.6):**
   Constructs an explicit `SU(2)` discrete-Landau link configuration `W_foil` whose `2 * r + 2`
   cutoff `W_cut := collarCutoffConfig4D M (2 * r) 0 W_foil` is identically `1` on `{torusInfDist ≥
   2 * r + 3}` (fooling every `≥ 2 * r + 3` band event!), yet has exact smoothed collar deficit `4`
   on **both** `W_foil` and `W_cut`, strictly refusing both for every `δ_col ≤ 4`!

## What this file does not prove

* Does not prove unconditionally on bare Wilson `ymExpect4D` that
  `smoothedTangentialCollarGoodEvent4D` suffices to force `O(r ^ (-4))` conditional shell
  sub-Gaussian moments or exponentially small `M_bad` at radii above `(β / (1 + log β)) ^ (1 / 4)`.
* `(UNB)` is not proved; `hoffB` is not proved; `hmgf` is not proved; the 4D continuum Yang-Mills
  mass gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.TangentialCollarSmoothedEventAndZeroCutExclusion4D

open Filter Topology MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClayYangMillsDefs
open Aperanton.WilsonTimeSymmetries4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.NestedBallConditionalTowerLaw4D
open Aperanton.NestedBallMartingaleMGFAndShellVariance4D
open Aperanton.CentreFluxSU2Sectors4D Aperanton.CentreFluxEater4D

noncomputable section

/-! ## Section 1 (`TCSE1`): `§9AU` Collar Cutoff & Outer-Disjoint Equivalence (`↔`) -/

/-- **`TCSE1a` (`collarCutoffConfig4D`).** Configuration agreeing with `W` on `torusInfDist M z e.1
    ≤ r₂ + 2` and equal to `1` on all links with `r₂ + 3 ≤ torusInfDist M z e.1`. -/
def collarCutoffConfig4D {G : Type*} [One G] (M r₂ : ℕ) (z : Site4D (cube4 M))
    (W : Link4D (cube4 M) → G) (e : Link4D (cube4 M)) : G :=
  if torusInfDist M z e.1 ≤ r₂ + 2 then W e else 1

/-- **`TCSE1b` (`ballCondExpect_ballIncrement_eq_collarCutoff`).** By `CL2`
    (`ballCondExpect_ballIncrement_fn_congr_outerCollar`), cutting off `W` to `1` beyond `r₂ + 2`
    leaves `ballCondExpect G s β M r₂ z (fun V ↦ g (ballIncrement ... V))` unchanged. -/
theorem ballCondExpect_ballIncrement_eq_collarCutoff
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) {M r₁ r₂ : ℕ} [NeZero M] (hr : r₁ ≤ r₂)
    (z : Site4D (cube4 M)) {Φ : (Link4D (cube4 M) → G) → ℝ}
    (hΦ_loc : ∀ U₁ U₂ : Link4D (cube4 M) → G,
      (∀ e : Link4D (cube4 M), ballLinkPred M r₁ z e → U₁ e = U₂ e) → Φ U₁ = Φ U₂)
    (g : ℝ → ℝ) (W : Link4D (cube4 M) → G) :
    ballCondExpect G s β M r₂ z (fun V ↦ g (ballIncrement G s β M r₁ r₂ z Φ V)) W =
      ballCondExpect G s β M r₂ z (fun V ↦ g (ballIncrement G s β M r₁ r₂ z Φ V))
        (collarCutoffConfig4D M r₂ z W) :=
  ballCondExpect_ballIncrement_fn_congr_outerCollar G s β hr z hΦ_loc g fun e _ hdist ↦ by
    simp [collarCutoffConfig4D, hdist]

/-- **`TCSE1c` (`outerDisjointEvent_shellBound_iff_unconditioned`).**
    Formalization of `§9AU`: if an event `E` contains `fun _ ↦ 1` and depends only on links `e`
    with `r₂ + 3 ≤ torusInfDist M z e.1`, then `E` contains `collarCutoffConfig4D M r₂ z W` for
    every `W`, and a shell bound `≤ B` on `W ∈ E` is **equivalent (`↔`)** to the unconditioned
    bound at **every** `W`! -/
theorem outerDisjointEvent_shellBound_iff_unconditioned
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) {M r₁ r₂ : ℕ} [NeZero M] (hr : r₁ ≤ r₂)
    (z : Site4D (cube4 M)) {Φ : (Link4D (cube4 M) → G) → ℝ}
    (hΦ_loc : ∀ U₁ U₂ : Link4D (cube4 M) → G,
      (∀ e : Link4D (cube4 M), ballLinkPred M r₁ z e → U₁ e = U₂ e) → Φ U₁ = Φ U₂)
    {E : Set (Link4D (cube4 M) → G)}
    (h1_mem : (fun _ : Link4D (cube4 M) ↦ (1 : G)) ∈ E)
    (hE_far : ∀ U₁ U₂ : Link4D (cube4 M) → G,
      (∀ e : Link4D (cube4 M), r₂ + 3 ≤ torusInfDist M z e.1 → U₁ e = U₂ e) →
        (U₁ ∈ E ↔ U₂ ∈ E))
    (g : ℝ → ℝ) (B : ℝ) :
    (∀ W ∈ E,
      ballCondExpect G s β M r₂ z (fun V ↦ g (ballIncrement G s β M r₁ r₂ z Φ V)) W ≤ B) ↔
    (∀ W : Link4D (cube4 M) → G,
      ballCondExpect G s β M r₂ z (fun V ↦ g (ballIncrement G s β M r₁ r₂ z Φ V)) W ≤ B) := by
  constructor
  · intro hE W
    have hcut_mem : collarCutoffConfig4D M r₂ z W ∈ E := by
      refine (hE_far (collarCutoffConfig4D M r₂ z W) (fun _ ↦ 1) fun e hfar ↦ ?_).mpr h1_mem
      have hnot : ¬ (torusInfDist M z e.1 ≤ r₂ + 2) := by omega
      simp [collarCutoffConfig4D, hnot]
    rw [ballCondExpect_ballIncrement_eq_collarCutoff G s β hr z hΦ_loc g W]
    exact hE (collarCutoffConfig4D M r₂ z W) hcut_mem
  · exact fun hall W _ ↦ hall W

/-! ## Section 2 (`TCSE2`): Scale-`r` Smoothed `2r + 1` Tangential Collar Event & Cutoff Immunity -/

/-- Site `((2 * r + 1 : ℕ), u 0, u 1, u 2)` on the `2 * r + 1` positive axis-`0` collar face. -/
def tangentialCollarSite4D (M r : ℕ) (u : Fin 3 → Fin (2 * r)) : Site4D (cube4 M) :=
  fun μ ↦
    if h0 : μ = 0 then ((2 * r + 1 : ℕ) : ZMod (cube4 M μ))
    else ((u ⟨μ.1 - 1, by have := μ.2; omega⟩).1 : ZMod (cube4 M μ))

/-- Tangential `(1, 2)`-plane plaquette based at `tangentialCollarSite4D M r u`. -/
def tangentialCollarPlaq4D (M r : ℕ) (u : Fin 3 → Fin (2 * r)) : Plaquette4D (cube4 M) :=
  (tangentialCollarSite4D M r u, ⟨(1, 2), by decide⟩)

private lemma torusCoordDist_zero_natCast_of_two_mul_lt {M k : ℕ} [NeZero M] (h2k : 2 * k < M) :
    torusCoordDist M 0 ((k : ℕ) : ZMod M) = k := by
  unfold torusCoordDist
  rw [zero_sub, sub_zero]
  set a : ZMod M := ((k : ℕ) : ZMod M)
  have hkM : k < M := by omega
  have hval : a.val = k := ZMod.val_natCast_of_lt hkM
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp [a]
  · have hneg : (-a).val = M - k := by
      have hapos : 0 < a.val := by omega
      rw [ZMod.neg_val' a, hval, Nat.mod_eq_of_lt (by omega)]
    rw [hval, hneg]
    omega

private lemma torusInfDist_tangentialSite_and_shifts {M r : ℕ} [NeZero M]
    (hfit : 4 * r + 3 ≤ M) (u : Fin 3 → Fin (2 * r)) :
    torusInfDist M 0 (tangentialCollarSite4D M r u) = 2 * r + 1 ∧
    torusInfDist M 0 (shiftSite4D (tangentialCollarSite4D M r u) 1) = 2 * r + 1 ∧
    torusInfDist M 0 (shiftSite4D (tangentialCollarSite4D M r u) 2) = 2 * r + 1 := by
  have h0_dist : ∀ x : Site4D (cube4 M),
      x 0 = ((2 * r + 1 : ℕ) : ZMod (cube4 M 0)) →
      (∀ i : Fin 3, ∃ c : ℕ, c ≤ 2 * r ∧ x i.succ = ((c : ℕ) : ZMod (cube4 M i.succ))) →
      torusInfDist M 0 x = 2 * r + 1 := by
    intro x hx0 hsp
    have hc0 : torusCoordDist M 0 (x 0) = 2 * r + 1 := by
      have hx0' : (x 0 : ZMod M) = ((2 * r + 1 : ℕ) : ZMod M) := hx0
      rw [hx0']
      exact torusCoordDist_zero_natCast_of_two_mul_lt (by omega)
    apply le_antisymm
    · unfold torusInfDist
      refine Finset.sup_le fun μ _ ↦ ?_
      change torusCoordDist M 0 (x μ) ≤ 2 * r + 1
      rcases Fin.eq_zero_or_eq_succ μ with rfl | ⟨i, rfl⟩
      · rw [hc0]
      · obtain ⟨c, hc_le, hxi⟩ := hsp i
        have hxi' : (x i.succ : ZMod M) = ((c : ℕ) : ZMod M) := hxi
        rw [hxi', torusCoordDist_zero_natCast_of_two_mul_lt (M := M) (k := c) (by omega)]
        omega
    · rw [← hc0]
      unfold torusInfDist
      exact Finset.le_sup (f := fun μ : Fin 4 ↦ torusCoordDist M 0 (x μ)) (Finset.mem_univ 0)
  refine ⟨h0_dist _ (by simp [tangentialCollarSite4D]) ?_,
    h0_dist _ (by simp [shiftSite4D, tangentialCollarSite4D]) ?_,
    h0_dist _ (by simp [shiftSite4D, tangentialCollarSite4D]) ?_⟩
  · intro i
    refine ⟨(u i).1, (u i).2.le, ?_⟩
    have hne : i.succ ≠ 0 := Fin.succ_ne_zero i
    simp [tangentialCollarSite4D, hne]
  · intro i
    by_cases hi1 : i.succ = (1 : Fin 4)
    · refine ⟨(u i).1 + 1, by have := (u i).2; omega, ?_⟩
      rw [hi1]
      simp [shiftSite4D, tangentialCollarSite4D, Nat.cast_add, ← hi1]
    · refine ⟨(u i).1, (u i).2.le, ?_⟩
      have hne0 : i.succ ≠ 0 := Fin.succ_ne_zero i
      simp [shiftSite4D, hi1, tangentialCollarSite4D, hne0]
  · intro i
    by_cases hi2 : i.succ = (2 : Fin 4)
    · refine ⟨(u i).1 + 1, by have := (u i).2; omega, ?_⟩
      rw [hi2]
      simp [shiftSite4D, tangentialCollarSite4D, Nat.cast_add, ← hi2]
    · refine ⟨(u i).1, (u i).2.le, ?_⟩
      have hne0 : i.succ ≠ 0 := Fin.succ_ne_zero i
      simp [shiftSite4D, hi2, tangentialCollarSite4D, hne0]

/-- **`TCSE2a` (`tangentialCollarPlaq_links_in_thinCollar`).**
    Whenever `4 * r + 3 ≤ M`, **all four links** of `tangentialCollarPlaq4D M r u` lie at exact
    distance `torusInfDist M 0 ℓ.1 = 2 * r + 1`, so they are simultaneously strictly exterior to
    `B_{2r}(0)` (`¬ ballLinkPred M (2 * r) 0 ℓ`) AND inside `CL2`'s `≤ 2 * r + 2` collar! -/
theorem tangentialCollarPlaq_links_in_thinCollar {M r : ℕ} [NeZero M]
    (hfit : 4 * r + 3 ≤ M) (u : Fin 3 → Fin (2 * r)) :
    (¬ ballLinkPred M (2 * r) 0 (tangentialCollarSite4D M r u, 1) ∧
      torusInfDist M 0 (tangentialCollarSite4D M r u) = 2 * r + 1) ∧
    (¬ ballLinkPred M (2 * r) 0 (shiftSite4D (tangentialCollarSite4D M r u) 1, 2) ∧
      torusInfDist M 0 (shiftSite4D (tangentialCollarSite4D M r u) 1) = 2 * r + 1) ∧
    (¬ ballLinkPred M (2 * r) 0 (shiftSite4D (tangentialCollarSite4D M r u) 2, 1) ∧
      torusInfDist M 0 (shiftSite4D (tangentialCollarSite4D M r u) 2) = 2 * r + 1) ∧
    (¬ ballLinkPred M (2 * r) 0 (tangentialCollarSite4D M r u, 2) ∧
      torusInfDist M 0 (tangentialCollarSite4D M r u) = 2 * r + 1) := by
  obtain ⟨hd0, hd1, hd2⟩ := torusInfDist_tangentialSite_and_shifts hfit u
  have hn0 : ¬ ballLinkPred M (2 * r) 0 (tangentialCollarSite4D M r u, 1) := by
    change ¬ (torusInfDist M 0 (tangentialCollarSite4D M r u) ≤ 2 * r)
    omega
  have hn0' : ¬ ballLinkPred M (2 * r) 0 (tangentialCollarSite4D M r u, 2) := hn0
  have hn1 : ¬ ballLinkPred M (2 * r) 0
      (shiftSite4D (tangentialCollarSite4D M r u) 1, 2) := by
    change ¬ (torusInfDist M 0 (shiftSite4D (tangentialCollarSite4D M r u) 1) ≤ 2 * r)
    omega
  have hn2 : ¬ ballLinkPred M (2 * r) 0
      (shiftSite4D (tangentialCollarSite4D M r u) 2, 1) := by
    change ¬ (torusInfDist M 0 (shiftSite4D (tangentialCollarSite4D M r u) 2) ≤ 2 * r)
    omega
  exact ⟨⟨hn0, hd0⟩, ⟨hn1, hd1⟩, ⟨hn2, hd2⟩, ⟨hn0', hd0⟩⟩

/-- Scale-`r` smoothed plaquette deficit over the `(2 * r)^3` tangential collar face at `2r + 1`. -/
def smoothedTangentialCollarDeficit4D {G : Type*} [Group G] (s : G → ℝ) (M r : ℕ)
    (U : Link4D (cube4 M) → G) : ℝ :=
  (((2 * r : ℕ) ^ 3 : ℕ) : ℝ)⁻¹ *
    ∑ u : Fin 3 → Fin (2 * r),
      (s 1 - s (plaquetteHolonomy4D U (tangentialCollarPlaq4D M r u)))

/-- Good event `{U | smoothedTangentialCollarDeficit4D s M r U < δ_col}` on the `2r + 1` collar. -/
def smoothedTangentialCollarGoodEvent4D {G : Type*} [Group G] (s : G → ℝ) (δ_col : ℝ)
    (M r : ℕ) : Set (Link4D (cube4 M) → G) :=
  {U | smoothedTangentialCollarDeficit4D s M r U < δ_col}

/-- **`TCSE2b` (`smoothedTangentialCollar_laws`).** Openness, Borel measurability, gauge invariance,
    `B_{2r}(0)`-exterior locality, AND **exact `2 * r + 2` collar-cutoff immunity**! -/
theorem smoothedTangentialCollar_laws
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ g h : G, s (g * h * g⁻¹) = s h)
    (δ_col : ℝ) {M r : ℕ} [NeZero M] (hfit : 4 * r + 3 ≤ M) :
    IsOpen (smoothedTangentialCollarGoodEvent4D s δ_col M r) ∧
    MeasurableSet (smoothedTangentialCollarGoodEvent4D s δ_col M r) ∧
    (∀ (γ : Site4D (cube4 M) → G) (U : Link4D (cube4 M) → G),
      gaugeTransform4D γ U ∈ smoothedTangentialCollarGoodEvent4D s δ_col M r ↔
        U ∈ smoothedTangentialCollarGoodEvent4D s δ_col M r) ∧
    (∀ U₁ U₂ : Link4D (cube4 M) → G,
      (∀ e : Link4D (cube4 M), ¬ ballLinkPred M (2 * r) 0 e → U₁ e = U₂ e) →
        (U₁ ∈ smoothedTangentialCollarGoodEvent4D s δ_col M r ↔
          U₂ ∈ smoothedTangentialCollarGoodEvent4D s δ_col M r)) ∧
    (∀ W : Link4D (cube4 M) → G,
      smoothedTangentialCollarDeficit4D s M r (collarCutoffConfig4D M (2 * r) 0 W) =
        smoothedTangentialCollarDeficit4D s M r W) ∧
    (∀ W : Link4D (cube4 M) → G,
      collarCutoffConfig4D M (2 * r) 0 W ∈ smoothedTangentialCollarGoodEvent4D s δ_col M r ↔
        W ∈ smoothedTangentialCollarGoodEvent4D s δ_col M r) := by
  have hcont : Continuous (smoothedTangentialCollarDeficit4D s M r) := by
    unfold smoothedTangentialCollarDeficit4D
    exact continuous_const.mul (continuous_finsetSum Finset.univ fun u _ ↦
      continuous_const.sub (hs.comp (continuous_plaquetteHolonomy4D G _)))
  have hopen : IsOpen (smoothedTangentialCollarGoodEvent4D s δ_col M r) :=
    isOpen_lt hcont continuous_const
  have hthin_congr : ∀ U₁ U₂ : Link4D (cube4 M) → G,
      (∀ e : Link4D (cube4 M),
        ¬ ballLinkPred M (2 * r) 0 e → torusInfDist M 0 e.1 ≤ 2 * r + 2 → U₁ e = U₂ e) →
      smoothedTangentialCollarDeficit4D s M r U₁ =
        smoothedTangentialCollarDeficit4D s M r U₂ := by
    intro U₁ U₂ hU
    unfold smoothedTangentialCollarDeficit4D
    congr 1
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    obtain ⟨⟨hn0, hd0⟩, ⟨hn1, hd1⟩, ⟨hn2, hd2⟩, ⟨hn0', _⟩⟩ :=
      tangentialCollarPlaq_links_in_thinCollar hfit u
    congr 1; congr 1
    unfold tangentialCollarPlaq4D plaquetteHolonomy4D
    dsimp only
    rw [hU _ hn0 (Nat.le_succ_of_le hd0.le), hU _ hn1 (Nat.le_succ_of_le hd1.le),
      hU _ hn2 (Nat.le_succ_of_le hd2.le), hU _ hn0' (Nat.le_succ_of_le hd0.le)]
  have hcut_eq : ∀ W : Link4D (cube4 M) → G,
      smoothedTangentialCollarDeficit4D s M r (collarCutoffConfig4D M (2 * r) 0 W) =
        smoothedTangentialCollarDeficit4D s M r W := fun W ↦
    hthin_congr _ _ fun e _ hle ↦ by simp [collarCutoffConfig4D, hle]
  refine ⟨hopen, hopen.measurableSet, ?_, ?_, hcut_eq, fun W ↦ ?_⟩
  · intro γ U
    have hgi : smoothedTangentialCollarDeficit4D s M r (gaugeTransform4D γ U) =
        smoothedTangentialCollarDeficit4D s M r U := by
      unfold smoothedTangentialCollarDeficit4D
      congr 1
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [plaquetteHolonomy4D_gaugeTransform, hs_conj]
    change smoothedTangentialCollarDeficit4D s M r (gaugeTransform4D γ U) < δ_col ↔
      smoothedTangentialCollarDeficit4D s M r U < δ_col
    rw [hgi]
  · intro U₁ U₂ hU
    have heq := hthin_congr U₁ U₂ fun e he _ ↦ hU e he
    change smoothedTangentialCollarDeficit4D s M r U₁ < δ_col ↔
      smoothedTangentialCollarDeficit4D s M r U₂ < δ_col
    rw [heq]
  · change smoothedTangentialCollarDeficit4D s M r (collarCutoffConfig4D M (2 * r) 0 W) < δ_col ↔
      smoothedTangentialCollarDeficit4D s M r W < δ_col
    rw [hcut_eq W]

/-! ## Section 3 (`TCSE3`): Markov Complement Bound & `DyadicShellGoodEventMGF4D` Weld -/

/-- **`TCSE3a` (`smoothedTangentialCollar_markov_compl_le`).** Markov inequality bounding the bad
    collar complement probability by `ymExpect4D (smoothedTangentialCollarDeficit4D) / δ_col`. -/
theorem smoothedTangentialCollar_markov_compl_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (hs_le : ∀ g : G, s g ≤ s 1)
    (β : ℝ) {δ_col : ℝ} (hδ : 0 < δ_col) {M r : ℕ} [NeZero M] (_hfit : 4 * r + 3 ≤ M) :
    ymExpect4D G s β (cube4 M)
        ((smoothedTangentialCollarGoodEvent4D s δ_col M r)ᶜ.indicator (fun _ ↦ (1 : ℝ))) ≤
      ymExpect4D G s β (cube4 M) (smoothedTangentialCollarDeficit4D s M r) / δ_col := by
  let E := smoothedTangentialCollarGoodEvent4D s δ_col M r
  have hE_meas : MeasurableSet Eᶜ := (isOpen_lt
    (continuous_const.mul (continuous_finsetSum Finset.univ fun u _ ↦
      continuous_const.sub (hs.comp (continuous_plaquetteHolonomy4D G _))))
    continuous_const).measurableSet.compl
  have hdef_cont : Continuous (smoothedTangentialCollarDeficit4D s M r) :=
    continuous_const.mul (continuous_finsetSum Finset.univ fun u _ ↦
      continuous_const.sub (hs.comp (continuous_plaquetteHolonomy4D G _)))
  have hdef_nn : ∀ U : Link4D (cube4 M) → G, 0 ≤ smoothedTangentialCollarDeficit4D s M r U :=
    fun U ↦ mul_nonneg (by positivity) (Finset.sum_nonneg fun u _ ↦ sub_nonneg.mpr (hs_le _))
  have hpt : ∀ U : Link4D (cube4 M) → G,
      δ_col * Eᶜ.indicator (fun _ ↦ (1 : ℝ)) U ≤ smoothedTangentialCollarDeficit4D s M r U := by
    intro U
    by_cases hU : U ∈ E
    · simp [hU, hdef_nn U]
    · have hge : δ_col ≤ smoothedTangentialCollarDeficit4D s M r U :=
        not_lt.mp hU
      simpa [hU] using hge
  have hZ := wilsonPartition4D_pos G hs β (cube4 M)
  have hint_c : Integrable (fun U : Link4D (cube4 M) → G ↦
      wilsonBoltzmann4D s β U * (δ_col * Eᶜ.indicator (fun _ ↦ (1 : ℝ)) U))
      (linkHaar4D G (cube4 M)) := by
    have h1 := (integrable_boltzmann_mul G hs β (cube4 M) continuous_const
      (F := fun _ ↦ δ_col)).indicator hE_meas
    refine h1.congr (Eventually.of_forall fun U ↦ ?_)
    by_cases hU : U ∈ E <;> simp [hU]
  have hmono : ∫ U, wilsonBoltzmann4D s β U * (δ_col * Eᶜ.indicator (fun _ ↦ (1 : ℝ)) U)
        ∂(linkHaar4D G (cube4 M)) ≤
      ∫ U, wilsonBoltzmann4D s β U * smoothedTangentialCollarDeficit4D s M r U
        ∂(linkHaar4D G (cube4 M)) :=
    integral_mono_of_nonneg
      (Eventually.of_forall fun U ↦ mul_nonneg (wilsonBoltzmann4D_pos s β U).le
        (mul_nonneg hδ.le (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) U)))
      (integrable_boltzmann_mul G hs β (cube4 M) hdef_cont)
      (Eventually.of_forall fun U ↦ mul_le_mul_of_nonneg_left (hpt U)
        (wilsonBoltzmann4D_pos s β U).le)
  have hpull : ∫ U, wilsonBoltzmann4D s β U * (δ_col * Eᶜ.indicator (fun _ ↦ (1 : ℝ)) U)
        ∂(linkHaar4D G (cube4 M)) =
      δ_col * ∫ U, wilsonBoltzmann4D s β U * Eᶜ.indicator (fun _ ↦ (1 : ℝ)) U
        ∂(linkHaar4D G (cube4 M)) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun U ↦ by ring)
  rw [hpull] at hmono
  unfold ymExpect4D
  rw [le_div_iff₀ hδ, mul_comm _ δ_col, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hmono hZ.le

/-- Piecewise shell event using `smoothedTangentialCollarGoodEvent4D` whenever `4 * r + 3 ≤ M` and
    `Set.univ` on macroscopic top shells `4 * r + 3 > M`. -/
def piecewiseCollarShellEvent4D {G : Type*} [Group G] (s : G → ℝ) (δ_col : ℝ)
    (M r : ℕ) : Set (Link4D (cube4 M) → G) :=
  if 4 * r + 3 ≤ M then smoothedTangentialCollarGoodEvent4D s δ_col M r else Set.univ

/-- **`TCSE3b` (`dyadicShellGoodEventMGF4D_of_tangentialCollar`).** Wires
    `piecewiseCollarShellEvent4D` directly into `DyadicShellGoodEventMGF4D`! -/
theorem dyadicShellGoodEventMGF4D_of_tangentialCollar
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ g h : G, s (g * h * g⁻¹) = s h)
    (β δ_col : ℝ) {M R : ℕ} [NeZero M] (hR : 1 ≤ R) (C_sh M_bad : ℝ)
    (hshell : ∀ r : ℕ, R ≤ r → r < M → ∀ {t : ℝ}, |t| * C_sh ≤ (r : ℝ) ^ 4 →
      ∀ W ∈ piecewiseCollarShellEvent4D s δ_col M r,
        ballCondExpect G s β M (2 * r) 0
          (fun V ↦ Real.exp (t * ballIncrement G s β M r (2 * r) 0
            (plaqCubeCellField s 0) V)) W ≤
            Real.exp ((1 / 2 : ℝ) * (C_sh / (r : ℝ) ^ 4) ^ 2 * t ^ 2))
    (hbad : ymExpect4D G s β (cube4 M)
      ((⋂ j ∈ Finset.range (dyadicStepsTo R hR M),
          piecewiseCollarShellEvent4D s δ_col M (2 ^ j * R))ᶜ.indicator
        (fun U ↦ Real.exp ((C_sh⁻¹ * (R : ℝ) ^ 4) *
          |ballCondExpect G s β M R 0 (plaqCubeCellField s 0) U -
            fieldMean s β (cube4 M) (plaqCubeCellField s)|))) ≤ M_bad) :
    DyadicShellGoodEventMGF4D G s β M R hR C_sh M_bad := by
  refine ⟨piecewiseCollarShellEvent4D s δ_col M, fun r _ _ ↦ ?_, fun r _ _ U₁ U₂ hU ↦ ?_,
    hshell, hbad⟩
  · unfold piecewiseCollarShellEvent4D
    by_cases hfit : 4 * r + 3 ≤ M
    · simp only [hfit, ↓reduceIte]
      exact (smoothedTangentialCollar_laws hs hs_conj δ_col hfit).2.1
    · simp [hfit]
  · unfold piecewiseCollarShellEvent4D
    by_cases hfit : 4 * r + 3 ≤ M
    · simp only [hfit, ↓reduceIte]
      exact (smoothedTangentialCollar_laws hs hs_conj δ_col hfit).2.2.2.1 U₁ U₂ hU
    · simp [hfit]

/-! ## Section 4 (`TCSE4`): Constructive `SU(2)` Discrete-Landau Foil & Cutoff Separation -/

/-- Explicit `SU(2)` discrete-Landau link configuration setting `e = (y, 2)` to `su2NegOne` when
    `(y 1).val` is odd and `1` otherwise. -/
def su2LandauCollarFoil4D (M : ℕ) (e : Link4D (cube4 M)) : SU2Group :=
  if e.2 = (2 : Fin 4) ∧ (e.1 1).val % 2 = 1 then su2NegOne else 1

/-- **`TCSE4` (`su2LandauCollarFoil_cutoff_refused_by_tangentialCollar`, Rule 15.6).**
    For every `1 ≤ r` and `4 * r + 3 ≤ M`, let `W_foil := su2LandauCollarFoil4D M` and
    `W_cut := collarCutoffConfig4D M (2 * r) 0 W_foil`:
    1. `W_cut` equals `1` on **every** link at distance `torusInfDist M 0 e.1 ≥ 2 * r + 3`
       (so `W_cut` fools every outer-band event reading only `≥ 2 * r + 3`!);
    2. Yet **both** `W_foil` and `W_cut` have exact smoothed tangential collar deficit **`= 4`** on
       `su2FundRep` (`charPlaq SU2Group su2FundRep 1 = 2` vs `charPlaq ... su2NegOne = -2`), and
       **both** are refused by `smoothedTangentialCollarGoodEvent4D` for all `δ_col ≤ 4`! -/
theorem su2LandauCollarFoil_cutoff_refused_by_tangentialCollar
    {M r : ℕ} [NeZero M] (hr : 1 ≤ r) (hfit : 4 * r + 3 ≤ M)
    {δ_col : ℝ} (hδ_le : δ_col ≤ 4) :
    (∀ e : Link4D (cube4 M), 2 * r + 3 ≤ torusInfDist M 0 e.1 →
      collarCutoffConfig4D M (2 * r) 0 (su2LandauCollarFoil4D M) e = 1) ∧
    smoothedTangentialCollarDeficit4D (charPlaq SU2Group su2FundRep) M r
      (su2LandauCollarFoil4D M) = 4 ∧
    smoothedTangentialCollarDeficit4D (charPlaq SU2Group su2FundRep) M r
      (collarCutoffConfig4D M (2 * r) 0 (su2LandauCollarFoil4D M)) = 4 ∧
    su2LandauCollarFoil4D M ∉
      smoothedTangentialCollarGoodEvent4D (charPlaq SU2Group su2FundRep) δ_col M r ∧
    collarCutoffConfig4D M (2 * r) 0 (su2LandauCollarFoil4D M) ∉
      smoothedTangentialCollarGoodEvent4D (charPlaq SU2Group su2FundRep) δ_col M r := by
  have hfar_one : ∀ e : Link4D (cube4 M), 2 * r + 3 ≤ torusInfDist M 0 e.1 →
      collarCutoffConfig4D M (2 * r) 0 (su2LandauCollarFoil4D M) e = 1 := fun e hfar ↦ by
    have hnot : ¬ (torusInfDist M 0 e.1 ≤ 2 * r + 2) := by omega
    simp [collarCutoffConfig4D, hnot]
  have hplaq_neg : ∀ u : Fin 3 → Fin (2 * r),
      plaquetteHolonomy4D (su2LandauCollarFoil4D M) (tangentialCollarPlaq4D M r u) =
        su2NegOne := by
    intro u
    set x := tangentialCollarSite4D M r u
    have h1_ne2 : (1 : Fin 4) ≠ (2 : Fin 4) := by decide
    have hw1 : su2LandauCollarFoil4D M (x, 1) = 1 := by
      simp [su2LandauCollarFoil4D, h1_ne2]
    have hw3 : su2LandauCollarFoil4D M (shiftSite4D x 2, 1) = 1 := by
      simp [su2LandauCollarFoil4D, h1_ne2]
    have hu_lt : (u 0).1 < M := lt_of_lt_of_le (u 0).2 (by omega)
    have hu1_lt : (u 0).1 + 1 < M := by have := (u 0).2; omega
    have hx1_val : (x 1).val = (u 0).1 := by
      have hdef : (x 1 : ZMod M) = ((u 0).1 : ZMod M) := by
        have hne0 : (1 : Fin 4) ≠ 0 := by decide
        simp [x, tangentialCollarSite4D, hne0]; rfl
      change (x 1 : ZMod M).val = (u 0).1
      rw [hdef]
      exact ZMod.val_natCast_of_lt hu_lt
    have hsx1_val : (shiftSite4D x 1 1).val = (u 0).1 + 1 := by
      have hdef : (shiftSite4D x 1 1 : ZMod M) = (((u 0).1 + 1 : ℕ) : ZMod M) := by
        have hne0 : (1 : Fin 4) ≠ 0 := by decide
        simp [shiftSite4D, x, tangentialCollarSite4D, hne0, Nat.cast_add]; rfl
      change (shiftSite4D x 1 1 : ZMod M).val = (u 0).1 + 1
      rw [hdef]
      exact ZMod.val_natCast_of_lt hu1_lt
    unfold tangentialCollarPlaq4D plaquetteHolonomy4D
    dsimp only
    change su2LandauCollarFoil4D M (x, 1) *
        su2LandauCollarFoil4D M (shiftSite4D x 1, 2) *
        (su2LandauCollarFoil4D M (shiftSite4D x 2, 1))⁻¹ *
        (su2LandauCollarFoil4D M (x, 2))⁻¹ = su2NegOne
    rw [hw1, hw3, one_mul, inv_one, mul_one]
    by_cases hpar : (u 0).1 % 2 = 1
    · have hpar' : ((u 0).1 + 1) % 2 ≠ 1 := by omega
      have ha : su2LandauCollarFoil4D M (shiftSite4D x 1, 2) = 1 := by
        simp [su2LandauCollarFoil4D, hsx1_val, hpar']
      have hb : su2LandauCollarFoil4D M (x, 2) = su2NegOne := by
        simp [su2LandauCollarFoil4D, hx1_val, hpar]
      rw [ha, hb, one_mul, su2NegOne_inv]
    · have hpar' : ((u 0).1 + 1) % 2 = 1 := by omega
      have ha : su2LandauCollarFoil4D M (shiftSite4D x 1, 2) = su2NegOne := by
        simp [su2LandauCollarFoil4D, hsx1_val, hpar']
      have hb : su2LandauCollarFoil4D M (x, 2) = 1 := by
        simp [su2LandauCollarFoil4D, hx1_val, hpar]
      rw [ha, hb, inv_one, mul_one]
  have hs1 : charPlaq SU2Group su2FundRep 1 = 2 := CentreFluxSU2Sectors4D.charPlaq_one
  have hs_neg : charPlaq SU2Group su2FundRep su2NegOne = -2 := by
    have h := charPlaq_negOne_mul 1
    rw [mul_one, hs1] at h
    exact h
  have hdef_val : smoothedTangentialCollarDeficit4D (charPlaq SU2Group su2FundRep) M r
      (su2LandauCollarFoil4D M) = 4 := by
    unfold smoothedTangentialCollarDeficit4D
    have hterm : ∀ u : Fin 3 → Fin (2 * r),
        charPlaq SU2Group su2FundRep 1 -
          charPlaq SU2Group su2FundRep
            (plaquetteHolonomy4D (su2LandauCollarFoil4D M) (tangentialCollarPlaq4D M r u)) =
        4 := fun u ↦ by rw [hplaq_neg u, hs1, hs_neg]; norm_num
    have hcard_pos : (0 : ℝ) < (((2 * r : ℕ) ^ 3 : ℕ) : ℝ) := by positivity
    rw [Finset.sum_congr rfl fun u _ ↦ hterm u, Finset.sum_const, Finset.card_univ,
      Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Fintype.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hcard_pos.ne']
  have hcut_eq := (smoothedTangentialCollar_laws
    (continuous_charPlaq SU2Group su2FundRep) (charPlaq_conj SU2Group su2FundRep)
    δ_col hfit).2.2.2.2.1 (su2LandauCollarFoil4D M)
  have hdef_cut : smoothedTangentialCollarDeficit4D (charPlaq SU2Group su2FundRep) M r
      (collarCutoffConfig4D M (2 * r) 0 (su2LandauCollarFoil4D M)) = 4 :=
    hcut_eq.trans hdef_val
  refine ⟨hfar_one, hdef_val, hdef_cut, fun hmem ↦ ?_, fun hmem ↦ ?_⟩
  · change smoothedTangentialCollarDeficit4D (charPlaq SU2Group su2FundRep) M r
        (su2LandauCollarFoil4D M) < δ_col at hmem
    linarith
  · change smoothedTangentialCollarDeficit4D (charPlaq SU2Group su2FundRep) M r
        (collarCutoffConfig4D M (2 * r) 0 (su2LandauCollarFoil4D M)) < δ_col at hmem
    linarith

end

end Aperanton.TangentialCollarSmoothedEventAndZeroCutExclusion4D
