/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.NestedBallMartingaleMGFAndShellVariance4D
import Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
import Aperanton.CentreFluxEater4D

/-!
# Even-Coordinate `2 * r + 2` Thin-Collar Chessboard Event, `§9AU`-Immune `(r ^ 3)`-Power Tail, and
  Unconditional Sub-Ballistic `M_bad ≤ 1`
  (`Aperanton.EvenThinCollarMultiPlaqTailAndSubBallisticHoffB4D`)

Directly resolves the `§9AU` (`5425a96616`) outer-collar disjointness obstruction of
`evenCollarBandGoodEvent4D` (`EB1`–`EB3`) across **all 20 compact simple Lie families**:

1. **`ETCM1` (`plaqPlane12`, `evenClass12`, `evenThinCollarSite4D`, `evenThinCollarPlaq4D`,
   `evenThinCollarPlaqSet4D`, `card_evenThinCollarPlaqSet4D`,
   `plaqTransverseClass_mem_evenThinCollar`, `evenThinCollarPlaq_links_at_two_mul_add_two`):**
   Places `r ^ 3` even-coordinate tangential `(1, 2)`-plaquettes at
   `x = (2 * r + 2, 2 * v₀, 2 * v₁, 2 * v₂)` (`v : Fin 3 → Fin r`) on `cube4 M` (`1 ≤ r`,
   `4 * r + 5 ≤ M`):
   - Exact cardinality `(evenThinCollarPlaqSet4D M r).card = r ^ 3`;
   - Because all four coordinates of `x` are even, **every** `p ∈ evenThinCollarPlaqSet4D M r` lies
     in the single `PlaqClass24` chessboard class `evenClass12`;
   - **All four links** of every `p ∈ evenThinCollarPlaqSet4D M r` sit at exact base distance
     `torusInfDist M 0 ℓ.1 = 2 * r + 2`: strictly exterior to `B_{2r}(0)` (`¬ ballLinkPred M (2 * r)
     0 ℓ`) AND **100% inside `CL2`'s `≤ 2 * r + 2` thin collar**.
2. **`ETCM2` (`evenThinCollarGoodEvent4D`, `evenThinCollarGoodEvent4D_laws`,
   `evenThinCollarGoodEvent4D_compl_prob_le_evenBox`):**
   Proves openness, Borel measurability, gauge invariance, `B_{2r}(0)`-exteriority, **exact
   `≤ 2 * r + 2` thin-collar locality (`§9AU` cutoff immunity!)**, and the volume-free `(r ^ 3)`-
   power `SCHF1c` chessboard tail bound across **every `FaithfulGaugeCarrier G d`** on even tori:
   `ymExpect4D G F.wilsonPlaq β (cube4 M) ((evenThinCollarGoodEvent4D F δ_col M r)ᶜ.indicator 1) ≤
     (C_rate * β ^ (8 * finrank ℝ F.lieAlg) * exp(-(β * δ_col))) ^ (r ^ 3)`.
3. **`ETCM3` (`evenThinCollar_subBallistic_badTail_eventually_le_one`):**
   Because `2 * C_sh⁻¹ * R ^ 4` depends only on the starting radius `R` whereas `(2 ^ j * R) ^ 3 =
   8 ^ j * R ^ 3` grows by `8 ^ j` per dyadic shell, half of `exp(-(β_sc m * δ_col) * 8^j * R^3)`
   completely absorbs `exp(2 * C_sh⁻¹ * R ^ 4)` whenever `(R : ℝ) ≤ (C_sh * δ_col / 4) * β_sc m`
   (covering the entire UV-to-ballistic multiscale window `(β / log β)^(1/4) < R ≤ c_bal * β` with
   **zero `m ≤ K m` restriction** and **zero `§9AU` flaw**!), discharging `M_bad ≤ 1`!
4. **`ETCM4` (`su2EvenCollarCutoffFoil4D`, `su2EvenCollarCutoffFoil_refused_by_evenThinCollar`):**
   Constructs on `SU2Group` (`su2FaithfulCarrierETCM`) a concrete `§9AU` cutoff configuration
   `W_cut` equal to `1` on **every** link with `2 * r + 3 ≤ torusInfDist M 0 e.1` (so
   `evenCollarBandGoodEvent4D` at `≥ 2 * r + 3` sees `1`!) yet having holonomy `-1` and deficit `4`
   on every plaquette of `evenThinCollarPlaqSet4D M r`, proving `W_cut ∉ evenThinCollarGoodEvent4D
   ... δ_col M r` for all `δ_col ≤ 4`!

## What this file does not prove

* `ETCM3` proves `M_bad ≤ 1` for sub-ballistic starting radii `(R : ℝ) ≤ (C_sh * δ_col / 4) *
  β_sc m`; for super-ballistic radii `R > (C_sh * δ_col / 4) * β_sc m`, `R ^ 4` exceeds `β * R ^ 3`
  on a `3D` collar.
* Does not prove the single-shell conditional sub-Gaussian MGF bound on `W ∈
  evenThinCollarGoodEvent4D` (`§9AU` notes that average collar deficit `< δ_col` alone leaves smooth
  `O(δ_col^(1/2))` background fields).
* `(UNB)` is not proved; `hoffB` is not proved; the 4D continuum Yang-Mills mass gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.EvenThinCollarMultiPlaqTailAndSubBallisticHoffB4D

open Filter Topology MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClayYangMillsDefs Aperanton.WilsonTimeSymmetries4D
open Aperanton.ClaySpecLatticeVariance4D Aperanton.ContinuumO4Restoration4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.CarrierSmallBallRate4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledOffDiagShellBound4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.NestedBallMartingaleMGFAndShellVariance4D
open Aperanton.CentreFluxSU2Sectors4D Aperanton.CentreFluxEater4D

noncomputable section

/-! ## Section 1 (`ETCM1`): Even-Coordinate `2 * r + 2` Thin-Collar Plaquette Geometry -/

/-- Oriented `(1, 2)` spatial plaquette plane tangential to the axis-`0` collar face. -/
def plaqPlane12 : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } :=
  ⟨(1, 2), by decide⟩

/-- Even-parity `PlaqClass24` chessboard class for `(1, 2)`-plaquettes at all-even sites. -/
def evenClass12 : PlaqClass24 :=
  (plaqPlane12, (⟨0, by decide⟩, ⟨0, by decide⟩))

/-- All-even thin-collar site `(2 * r + 2, 2 * v₀, 2 * v₁, 2 * v₂)` on `cube4 M`. -/
def evenThinCollarSite4D (M r : ℕ) (v : Fin 3 → Fin r) : Site4D (cube4 M) :=
  fun μ ↦
    if h0 : μ = 0 then ((2 * r + 2 : ℕ) : ZMod (cube4 M μ))
    else ((2 * (v (μ.pred h0)).1 : ℕ) : ZMod (cube4 M μ))

/-- Tangential `(1, 2)`-plaquette anchored at `evenThinCollarSite4D M r v`. -/
def evenThinCollarPlaq4D (M r : ℕ) (v : Fin 3 → Fin r) : Plaquette4D (cube4 M) :=
  (evenThinCollarSite4D M r v, plaqPlane12)

/-- Finite set of `r ^ 3` all-even `(1, 2)`-plaquettes on the `2 * r + 2` thin collar. -/
def evenThinCollarPlaqSet4D (M r : ℕ) : Finset (Plaquette4D (cube4 M)) :=
  Finset.univ.image (evenThinCollarPlaq4D M r)

private lemma evenThinCollarSite_val_zero {M r : ℕ} [NeZero M] (hM : 4 * r + 5 ≤ M)
    (v : Fin 3 → Fin r) :
    (evenThinCollarSite4D M r v 0 : ZMod M).val = 2 * r + 2 := by
  change (((2 * r + 2 : ℕ) : ZMod M)).val = 2 * r + 2
  exact ZMod.val_natCast_of_lt (by omega)

private lemma evenThinCollarSite_val_succ {M r : ℕ} [NeZero M] (hM : 4 * r + 5 ≤ M)
    (v : Fin 3 → Fin r) (i : Fin 3) :
    (evenThinCollarSite4D M r v i.succ : ZMod M).val = 2 * (v i).1 := by
  have hi : (v i).1 < r := (v i).2
  have hne : i.succ ≠ 0 := Fin.succ_ne_zero i
  have hdef : (evenThinCollarSite4D M r v i.succ : ZMod M) = ((2 * (v i).1 : ℕ) : ZMod M) := by
    simp [evenThinCollarSite4D, hne]; rfl
  rw [hdef]
  exact ZMod.val_natCast_of_lt (n := M) (by omega)

/-- **`ETCM1a` (`card_evenThinCollarPlaqSet4D`).**
    Exact cardinality `r ^ 3` when `4 * r + 5 ≤ M`. -/
theorem card_evenThinCollarPlaqSet4D {M r : ℕ} [NeZero M] (hM : 4 * r + 5 ≤ M) :
    (evenThinCollarPlaqSet4D M r).card = r ^ 3 := by
  unfold evenThinCollarPlaqSet4D
  have hinj : Function.Injective (evenThinCollarPlaq4D M r) := by
    intro v₁ v₂ heq
    have hs : evenThinCollarSite4D M r v₁ = evenThinCollarSite4D M r v₂ := congrArg Prod.fst heq
    funext i
    have hi : (evenThinCollarSite4D M r v₁ i.succ : ZMod M) =
        (evenThinCollarSite4D M r v₂ i.succ : ZMod M) := congrFun hs i.succ
    have hv := congrArg ZMod.val hi
    rw [evenThinCollarSite_val_succ hM v₁ i, evenThinCollarSite_val_succ hM v₂ i] at hv
    exact Fin.ext (by omega)
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin]

private lemma evenThinCollarSite_val_mod_two {M r : ℕ} [NeZero M] (hM : 4 * r + 5 ≤ M)
    (v : Fin 3 → Fin r) (μ : Fin 4) :
    (evenThinCollarSite4D M r v μ : ZMod M).val % 2 = 0 := by
  refine Fin.cases ?_ (fun i ↦ ?_) μ
  · rw [evenThinCollarSite_val_zero hM v]; omega
  · rw [evenThinCollarSite_val_succ hM v i]; omega

/-- **`ETCM1b` (`plaqTransverseClass_mem_evenThinCollar`).** Every plaquette in
    `evenThinCollarPlaqSet4D M r` belongs to the single chessboard class `evenClass12`. -/
theorem plaqTransverseClass_mem_evenThinCollar {M r : ℕ} [NeZero M] (hM : 4 * r + 5 ≤ M)
    {p : Plaquette4D (cube4 M)} (hp : p ∈ evenThinCollarPlaqSet4D M r) :
    plaqTransverseClass p = evenClass12 := by
  obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hp
  unfold plaqTransverseClass evenThinCollarPlaq4D evenClass12
  refine Prod.ext rfl (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
  · exact evenThinCollarSite_val_mod_two hM v _
  · exact evenThinCollarSite_val_mod_two hM v _

private lemma torusCoordDist_zero_natCast_eq {M k : ℕ} [NeZero M] (hk : 2 * k < M) :
    torusCoordDist M 0 (k : ZMod M) = k := by
  unfold torusCoordDist
  rw [zero_sub, sub_zero]
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp
  · have hkM : k < M := by omega
    have hval : ((k : ZMod M)).val = k := ZMod.val_natCast_of_lt hkM
    have hneg_eq : (-(k : ZMod M)) = ((M - k : ℕ) : ZMod M) := by
      symm
      apply eq_neg_of_add_eq_zero_right
      rw [← Nat.cast_add, Nat.add_sub_of_le hkM.le, ZMod.natCast_self]
    have hneg_val : (-(k : ZMod M)).val = M - k := by
      rw [hneg_eq]
      exact ZMod.val_natCast_of_lt (by omega)
    rw [hneg_val, hval]
    omega

private lemma torusInfDist_evenThinSite_and_shifts {M r : ℕ} [NeZero M]
    (hM : 4 * r + 5 ≤ M) (v : Fin 3 → Fin r) :
    torusInfDist M 0 (evenThinCollarSite4D M r v) = 2 * r + 2 ∧
    torusInfDist M 0 (shiftSite4D (evenThinCollarSite4D M r v) 1) = 2 * r + 2 ∧
    torusInfDist M 0 (shiftSite4D (evenThinCollarSite4D M r v) 2) = 2 * r + 2 := by
  have hc0 : torusCoordDist M 0 ((2 * r + 2 : ℕ) : ZMod M) = 2 * r + 2 :=
    torusCoordDist_zero_natCast_eq (by omega)
  have h0_dist : ∀ x : Site4D (cube4 M),
      x 0 = ((2 * r + 2 : ℕ) : ZMod (cube4 M 0)) →
      (∀ i : Fin 3, ∃ m_i : ℕ, m_i ≤ 2 * r + 2 ∧
        x i.succ = ((m_i : ℕ) : ZMod (cube4 M i.succ))) →
      torusInfDist M 0 x = 2 * r + 2 := by
    intro x hx0 hrest
    apply le_antisymm
    · unfold torusInfDist
      refine Finset.sup_le fun μ _ ↦ ?_
      change torusCoordDist M 0 (x μ) ≤ 2 * r + 2
      rcases Fin.eq_zero_or_eq_succ μ with rfl | ⟨i, rfl⟩
      · have hx0' : (x 0 : ZMod M) = ((2 * r + 2 : ℕ) : ZMod M) := hx0
        rw [hx0', hc0]
      · obtain ⟨m_i, hmi_le, hxi⟩ := hrest i
        have hxi' : (x i.succ : ZMod M) = (m_i : ZMod M) := hxi
        rw [hxi', torusCoordDist_zero_natCast_eq (M := M) (k := m_i) (by omega)]
        exact hmi_le
    · have hc0' : torusCoordDist M ((0 : Site4D (cube4 M)) 0) (x 0) = 2 * r + 2 := by
        change torusCoordDist M 0 (x 0) = 2 * r + 2
        have hx0' : (x 0 : ZMod M) = ((2 * r + 2 : ℕ) : ZMod M) := hx0
        rwa [hx0']
      rw [← hc0']
      unfold torusInfDist
      exact Finset.le_sup (f := fun μ : Fin 4 ↦ torusCoordDist M 0 (x μ)) (Finset.mem_univ 0)
  refine ⟨h0_dist _ (by simp [evenThinCollarSite4D]) ?_,
    h0_dist _ (by simp [shiftSite4D, evenThinCollarSite4D]) ?_,
    h0_dist _ (by simp [shiftSite4D, evenThinCollarSite4D]) ?_⟩
  · intro i
    refine ⟨2 * (v i).1, by have := (v i).2; omega, ?_⟩
    have hne : i.succ ≠ 0 := Fin.succ_ne_zero i
    simp [evenThinCollarSite4D, hne]
  · intro i
    by_cases hi1 : i.succ = (1 : Fin 4)
    · refine ⟨2 * (v i).1 + 1, by have := (v i).2; omega, ?_⟩
      rw [hi1]
      simp [shiftSite4D, evenThinCollarSite4D, Nat.cast_add, ← hi1]
    · refine ⟨2 * (v i).1, by have := (v i).2; omega, ?_⟩
      have hne0 : i.succ ≠ 0 := Fin.succ_ne_zero i
      simp [shiftSite4D, hi1, evenThinCollarSite4D, hne0]
  · intro i
    by_cases hi2 : i.succ = (2 : Fin 4)
    · refine ⟨2 * (v i).1 + 1, by have := (v i).2; omega, ?_⟩
      rw [hi2]
      simp [shiftSite4D, evenThinCollarSite4D, Nat.cast_add, ← hi2]
    · refine ⟨2 * (v i).1, by have := (v i).2; omega, ?_⟩
      have hne0 : i.succ ≠ 0 := Fin.succ_ne_zero i
      simp [shiftSite4D, hi2, evenThinCollarSite4D, hne0]

/-- **`ETCM1c` (`evenThinCollarPlaq_links_at_two_mul_add_two`).**
    Whenever `4 * r + 5 ≤ M`, **all four links** of `evenThinCollarPlaq4D M r v` lie at exact
    distance `torusInfDist M 0 ℓ.1 = 2 * r + 2`, simultaneously outside `ballLinkPred M (2 * r) 0`
    AND inside `CL2`'s `≤ 2 * r + 2` thin collar! -/
theorem evenThinCollarPlaq_links_at_two_mul_add_two {M r : ℕ} [NeZero M]
    (hM : 4 * r + 5 ≤ M) (v : Fin 3 → Fin r) :
    (¬ ballLinkPred M (2 * r) 0 (evenThinCollarSite4D M r v, 1) ∧
      torusInfDist M 0 (evenThinCollarSite4D M r v) = 2 * r + 2) ∧
    (¬ ballLinkPred M (2 * r) 0 (shiftSite4D (evenThinCollarSite4D M r v) 1, 2) ∧
      torusInfDist M 0 (shiftSite4D (evenThinCollarSite4D M r v) 1) = 2 * r + 2) ∧
    (¬ ballLinkPred M (2 * r) 0 (shiftSite4D (evenThinCollarSite4D M r v) 2, 1) ∧
      torusInfDist M 0 (shiftSite4D (evenThinCollarSite4D M r v) 2) = 2 * r + 2) ∧
    (¬ ballLinkPred M (2 * r) 0 (evenThinCollarSite4D M r v, 2) ∧
      torusInfDist M 0 (evenThinCollarSite4D M r v) = 2 * r + 2) := by
  obtain ⟨hd0, hd1, hd2⟩ := torusInfDist_evenThinSite_and_shifts hM v
  have hn0 : ¬ ballLinkPred M (2 * r) 0 (evenThinCollarSite4D M r v, 1) := by
    change ¬ (torusInfDist M 0 (evenThinCollarSite4D M r v) ≤ 2 * r); omega
  have hn0' : ¬ ballLinkPred M (2 * r) 0 (evenThinCollarSite4D M r v, 2) := hn0
  have hn1 : ¬ ballLinkPred M (2 * r) 0
      (shiftSite4D (evenThinCollarSite4D M r v) 1, 2) := by
    change ¬ (torusInfDist M 0 (shiftSite4D (evenThinCollarSite4D M r v) 1) ≤ 2 * r); omega
  have hn2 : ¬ ballLinkPred M (2 * r) 0
      (shiftSite4D (evenThinCollarSite4D M r v) 2, 1) := by
    change ¬ (torusInfDist M 0 (shiftSite4D (evenThinCollarSite4D M r v) 2) ≤ 2 * r); omega
  exact ⟨⟨hn0, hd0⟩, ⟨hn1, hd1⟩, ⟨hn2, hd2⟩, ⟨hn0', hd0⟩⟩

/-! ## Section 2 (`ETCM2`): `evenThinCollarGoodEvent4D`, `§9AU` Immunity, & `(r ^ 3)`-Power Tail -/

/-- Open thin-collar event requiring the sum of plaquette deficits over the `r ^ 3` all-even
    `(1, 2)`-plaquettes at `torusInfDist = 2 * r + 2` to stay strictly below `δ_col * r ^ 3`. -/
def evenThinCollarGoodEvent4D
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (δ_col : ℝ) (M r : ℕ) : Set (Link4D (cube4 M) → G) :=
  {U | ∑ p ∈ evenThinCollarPlaqSet4D M r,
    ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p)) < δ_col * ((r : ℝ) ^ 3)}

/-- **`ETCM2a` (`evenThinCollarGoodEvent4D_laws`).**
    1. Openness and Borel measurability;
    2. Gauge invariance under `gaugeTransform4D`;
    3. **Exact `2 * r < torusInfDist ≤ 2 * r + 2` thin-collar locality (`§9AU` immunity!):** any two
       configurations agreeing on links with `¬ ballLinkPred M (2 * r) 0 e` AND `torusInfDist M 0
       e.1 ≤ 2 * r + 2` have identical membership in `evenThinCollarGoodEvent4D` (which immediately
       implies `B_{2r}(0)`-exteriority as well!). -/
theorem evenThinCollarGoodEvent4D_laws
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (δ_col : ℝ) {M r : ℕ} [NeZero M]
    (hM : 4 * r + 5 ≤ M) :
    IsOpen (evenThinCollarGoodEvent4D F δ_col M r) ∧
    MeasurableSet (evenThinCollarGoodEvent4D F δ_col M r) ∧
    (∀ (γ : Site4D (cube4 M) → G) (U : Link4D (cube4 M) → G),
      gaugeTransform4D γ U ∈ evenThinCollarGoodEvent4D F δ_col M r ↔
        U ∈ evenThinCollarGoodEvent4D F δ_col M r) ∧
    (∀ U₁ U₂ : Link4D (cube4 M) → G,
      (∀ e : Link4D (cube4 M), ¬ ballLinkPred M (2 * r) 0 e →
        torusInfDist M 0 e.1 ≤ 2 * r + 2 → U₁ e = U₂ e) →
      (U₁ ∈ evenThinCollarGoodEvent4D F δ_col M r ↔
        U₂ ∈ evenThinCollarGoodEvent4D F δ_col M r)) := by
  have hs : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  have hsum_cont : Continuous (fun U : Link4D (cube4 M) → G ↦
      ∑ p ∈ evenThinCollarPlaqSet4D M r, ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p))) :=
    continuous_finsetSum _ fun p _ ↦
      continuous_const.sub (hs.comp (continuous_plaquetteHolonomy4D G p))
  have hopen : IsOpen (evenThinCollarGoodEvent4D F δ_col M r) :=
    isOpen_lt hsum_cont continuous_const
  refine ⟨hopen, hopen.measurableSet, ?_, ?_⟩
  · intro γ U
    have hsum_eq : (∑ p ∈ evenThinCollarPlaqSet4D M r,
          ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D (gaugeTransform4D γ U) p))) =
        ∑ p ∈ evenThinCollarPlaqSet4D M r,
          ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p)) := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      change (d : ℝ) - charPlaq G F.rep (plaquetteHolonomy4D (gaugeTransform4D γ U) p) =
        (d : ℝ) - charPlaq G F.rep (plaquetteHolonomy4D U p)
      rw [plaquetteHolonomy4D_gaugeTransform, charPlaq_conj G F.rep]
    change (∑ p ∈ evenThinCollarPlaqSet4D M r,
          ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D (gaugeTransform4D γ U) p))) < _ ↔
        (∑ p ∈ evenThinCollarPlaqSet4D M r,
          ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p))) < _
    rw [hsum_eq]
  · intro U₁ U₂ hU
    have hsum_eq : (∑ p ∈ evenThinCollarPlaqSet4D M r,
          ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U₁ p))) =
        ∑ p ∈ evenThinCollarPlaqSet4D M r,
          ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U₂ p)) := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨⟨hn0, hd0⟩, ⟨hn1, hd1⟩, ⟨hn2, hd2⟩, ⟨hn0', _⟩⟩ :=
        evenThinCollarPlaq_links_at_two_mul_add_two hM v
      have hhol : plaquetteHolonomy4D U₁ (evenThinCollarPlaq4D M r v) =
          plaquetteHolonomy4D U₂ (evenThinCollarPlaq4D M r v) := by
        unfold plaquetteHolonomy4D evenThinCollarPlaq4D plaqPlane12
        dsimp only
        rw [hU _ hn0 hd0.le, hU _ hn1 hd1.le, hU _ hn2 hd2.le, hU _ hn0' hd0.le]
      rw [hhol]
    change (∑ p ∈ evenThinCollarPlaqSet4D M r,
          ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U₁ p))) < _ ↔
        (∑ p ∈ evenThinCollarPlaqSet4D M r,
          ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U₂ p))) < _
    rw [hsum_eq]

/-- **`ETCM2b` (`evenThinCollarGoodEvent4D_compl_prob_le_evenBox`).**
    Volume-free `(r ^ 3)`-power `SCHF1c` chessboard tail bound on
    `(evenThinCollarGoodEvent4D F δ_col M r)ᶜ` across **all 20 simple Lie families** on every even
    torus `M = 2 * n` (`4 * r + 5 ≤ M`, `1 ≤ β`). -/
theorem evenThinCollarGoodEvent4D_compl_prob_le_evenBox
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) :
    ∃ C_rate : ℝ, 0 < C_rate ∧
      ∀ {M n r : ℕ} [NeZero M], M = 2 * n → 4 * r + 5 ≤ M →
      ∀ {β δ_col : ℝ}, 1 ≤ β →
        ymExpect4D G F.wilsonPlaq β (cube4 M)
            ((evenThinCollarGoodEvent4D F δ_col M r)ᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
          (C_rate * β ^ (8 * Module.finrank ℝ F.lieAlg) *
            Real.exp (-(β * δ_col))) ^ (r ^ 3) := by
  obtain ⟨C_rate, hC_pos, hmulti⟩ :=
    (faithfulGaugeCarrier_multiPlaq_exp_deficit_le_evenBox (G := G) F).1
  refine ⟨C_rate, hC_pos, fun {M n r} _ hMn hM {β δ_col} hβ ↦ ?_⟩
  have hs : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  let J := evenThinCollarPlaqSet4D M r
  have hJ_card : J.card = r ^ 3 := card_evenThinCollarPlaqSet4D hM
  have hJ_cls : ∀ p ∈ J, plaqTransverseClass p = evenClass12 :=
    fun p hp ↦ plaqTransverseClass_mem_evenThinCollar hM hp
  let prodFn : (Link4D (cube4 M) → G) → ℝ := fun U ↦
    ∏ p ∈ J, Real.exp (β * ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p)))
  have hprod_cont : Continuous prodFn :=
    continuous_finsetProd J fun p _ ↦
      Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub (hs.comp (continuous_plaquetteHolonomy4D G p))))
  let majFn : (Link4D (cube4 M) → G) → ℝ :=
    fun U ↦ (Real.exp (-(β * δ_col)) ^ (r ^ 3)) * prodFn U
  have hmaj_cont : Continuous majFn := continuous_const.mul hprod_cont
  have hmeas_compl : MeasurableSet (evenThinCollarGoodEvent4D F δ_col M r)ᶜ :=
    (evenThinCollarGoodEvent4D_laws F δ_col hM).2.1.compl
  have hpt : ∀ U ∈ (evenThinCollarGoodEvent4D F δ_col M r)ᶜ, (1 : ℝ) ≤ majFn U := by
    intro U hU
    rw [Set.mem_compl_iff] at hU
    change ¬ ((∑ p ∈ evenThinCollarPlaqSet4D M r,
        ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p))) < δ_col * ((r : ℝ) ^ 3)) at hU
    have hmul := mul_le_mul_of_nonneg_left (not_lt.mp hU) hβ_pos.le
    have hexp_sum : Real.exp (β * (δ_col * ((r : ℝ) ^ 3))) ≤ prodFn U := by
      have hprod_eq : prodFn U = Real.exp (∑ p ∈ J,
          β * ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p))) := by
        dsimp only [prodFn]; rw [Real.exp_sum]
      rw [hprod_eq, ← Finset.mul_sum]
      exact Real.exp_le_exp.mpr hmul
    have hcancel : (Real.exp (-(β * δ_col)) ^ (r ^ 3)) *
        Real.exp (β * (δ_col * ((r : ℝ) ^ 3))) = 1 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      have h0 : ((r ^ 3 : ℕ) : ℝ) * -(β * δ_col) + β * (δ_col * (r : ℝ) ^ 3) = 0 := by
        push_cast; ring
      rw [h0, Real.exp_zero]
    dsimp only [majFn]
    calc (1 : ℝ)
        = (Real.exp (-(β * δ_col)) ^ (r ^ 3)) *
            Real.exp (β * (δ_col * ((r : ℝ) ^ 3))) := hcancel.symm
      _ ≤ (Real.exp (-(β * δ_col)) ^ (r ^ 3)) * prodFn U :=
          mul_le_mul_of_nonneg_left hexp_sum (by positivity)
  have hind_le : ymExpect4D G F.wilsonPlaq β (cube4 M)
      ((evenThinCollarGoodEvent4D F δ_col M r)ᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
        ymExpect4D G F.wilsonPlaq β (cube4 M) majFn := by
    have h1 := ymExpect4D_indicator_mono G hs β (cube4 M) hmeas_compl MeasurableSet.univ
      (Set.subset_univ _)
      (show Continuous (fun _ : Link4D (cube4 M) → G ↦ (1 : ℝ)) from continuous_const) hmaj_cont
      (fun _ _ ↦ mul_nonneg (by positivity)
        (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)) hpt
    rwa [Set.indicator_univ] at h1
  have hschf := hmulti (N := cube4 M) (fun _ ↦ n) (fun _ ↦ hMn) hβ hβ_pos.le le_rfl
    evenClass12 J hJ_cls
  rw [hJ_card] at hschf
  have hconst_pull : ymExpect4D G F.wilsonPlaq β (cube4 M) majFn =
      (Real.exp (-(β * δ_col)) ^ (r ^ 3)) * ymExpect4D G F.wilsonPlaq β (cube4 M) prodFn :=
    ymExpect4D_const_mul G F.wilsonPlaq β (cube4 M)
      (Real.exp (-(β * δ_col)) ^ (r ^ 3)) prodFn
  refine hind_le.trans ?_
  rw [hconst_pull]
  calc (Real.exp (-(β * δ_col)) ^ (r ^ 3)) * ymExpect4D G F.wilsonPlaq β (cube4 M) prodFn
      ≤ (Real.exp (-(β * δ_col)) ^ (r ^ 3)) *
          (C_rate * β ^ (8 * Module.finrank ℝ F.lieAlg)) ^ (r ^ 3) :=
        mul_le_mul_of_nonneg_left hschf (by positivity)
    _ = (C_rate * β ^ (8 * Module.finrank ℝ F.lieAlg) *
          Real.exp (-(β * δ_col))) ^ (r ^ 3) := by rw [← mul_pow]; ring

/-! ## Section 3 (`ETCM3`): Unconditional Sub-Ballistic `M_bad ≤ 1` (`0` `§9AU`, `0` `m ≤ K m`) -/

private lemma succ_le_eight_pow_mul_pow3 {R : ℕ} (hR : 1 ≤ R) (j : ℕ) :
    j + 1 ≤ 8 ^ j * R ^ 3 := by
  have hR3 : 1 ≤ R ^ 3 := Nat.one_le_pow 3 R hR
  have hj8 : j + 1 ≤ 8 ^ j := by
    induction j with
    | zero => simp
    | succ k ih =>
      rw [pow_succ 8 k]
      omega
  calc j + 1 ≤ 8 ^ j * 1 := by omega
    _ ≤ 8 ^ j * R ^ 3 := Nat.mul_le_mul_left (8 ^ j) hR3

private lemma sum_quarter_pow_succ_le_one (K : ℕ) :
    ∑ j ∈ Finset.range K, (1 / 4 : ℝ) ^ (j + 1) ≤ 1 := by
  have hid : (∑ j ∈ Finset.range K, (1 / 4 : ℝ) ^ (j + 1)) * (3 / 4) =
      (1 / 4) * (1 - (1 / 4 : ℝ) ^ K) := by
    induction K with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
      ring
  have hnn : 0 ≤ (1 / 4 : ℝ) ^ K := pow_nonneg (by norm_num) K
  linarith

private lemma ymExpect4D_compl_iInter_indicator_le_etcm
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (K : ℕ) (E : ℕ → Set (Link4D N → G)) (hE : ∀ j < K, MeasurableSet (E j))
    {g : (Link4D N → G) → ℝ} (hg : Continuous g) {B_g : ℝ} (hBg0 : 0 ≤ B_g)
    (hg_le : ∀ U, g U ≤ B_g) :
    ymExpect4D G s β N (((⋂ j ∈ Finset.range K, E j)ᶜ).indicator g) ≤
      ∑ j ∈ Finset.range K, B_g * ymExpect4D G s β N ((E j)ᶜ.indicator fun _ ↦ (1 : ℝ)) := by
  have hZ_pos := wilsonPartition4D_pos G hs β N
  have hE_all_meas : MeasurableSet (⋂ j ∈ Finset.range K, E j) :=
    MeasurableSet.biInter (Finset.countable_toSet _) fun j hj ↦ hE j (Finset.mem_range.mp hj)
  have hwg := integrable_boltzmann_mul G hs β N hg
  have hw1 := integrable_boltzmann_mul G hs β N
    (show Continuous (fun _ : Link4D N → G ↦ (1 : ℝ)) from continuous_const)
  have hint_L : Integrable (fun U : Link4D N → G ↦
      wilsonBoltzmann4D s β U * ((⋂ j ∈ Finset.range K, E j)ᶜ).indicator g U) (linkHaar4D G N) := by
    have heq : (fun U : Link4D N → G ↦
          wilsonBoltzmann4D s β U * ((⋂ j ∈ Finset.range K, E j)ᶜ).indicator g U) =
        ((⋂ j ∈ Finset.range K, E j)ᶜ).indicator (fun U ↦ wilsonBoltzmann4D s β U * g U) := by
      funext U
      by_cases hU : U ∈ (⋂ j ∈ Finset.range K, E j)ᶜ
      · rw [Set.indicator_of_mem hU, Set.indicator_of_mem hU]
      · rw [Set.indicator_of_notMem hU, Set.indicator_of_notMem hU, mul_zero]
    rw [heq]; exact hwg.indicator hE_all_meas.compl
  have hint_j : ∀ j ∈ Finset.range K, Integrable (fun U : Link4D N → G ↦
      B_g * (wilsonBoltzmann4D s β U * (E j)ᶜ.indicator (fun _ ↦ (1 : ℝ)) U)) (linkHaar4D G N) := by
    intro j hj
    have heq : (fun U : Link4D N → G ↦
          wilsonBoltzmann4D s β U * (E j)ᶜ.indicator (fun _ ↦ (1 : ℝ)) U) =
        (E j)ᶜ.indicator (fun U ↦ wilsonBoltzmann4D s β U * 1) := by
      funext U
      by_cases hU : U ∈ (E j)ᶜ <;> simp [hU]
    rw [show (fun U ↦ B_g * (wilsonBoltzmann4D s β U * (E j)ᶜ.indicator (fun _ ↦ (1 : ℝ)) U)) =
      fun U ↦ B_g * (E j)ᶜ.indicator (fun V ↦ wilsonBoltzmann4D s β V * 1) U by rw [← heq]]
    exact (hw1.indicator (hE j (Finset.mem_range.mp hj)).compl).const_mul B_g
  have hpt : ∀ U : Link4D N → G,
      wilsonBoltzmann4D s β U * ((⋂ j ∈ Finset.range K, E j)ᶜ).indicator g U ≤
        ∑ j ∈ Finset.range K,
          B_g * (wilsonBoltzmann4D s β U * (E j)ᶜ.indicator (fun _ ↦ (1 : ℝ)) U) := fun U ↦ by
    have hw_nn : 0 ≤ wilsonBoltzmann4D s β U := (wilsonBoltzmann4D_pos s β U).le
    have hterm_nn : ∀ j ∈ Finset.range K,
        0 ≤ B_g * (wilsonBoltzmann4D s β U * (E j)ᶜ.indicator (fun _ ↦ (1 : ℝ)) U) := fun j _ ↦
      mul_nonneg hBg0 (mul_nonneg hw_nn (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) U))
    by_cases hU : U ∈ ⋂ j ∈ Finset.range K, E j
    · have hnot : U ∉ (⋂ j ∈ Finset.range K, E j)ᶜ := fun hc ↦ hc hU
      rw [Set.indicator_of_notMem hnot, mul_zero]
      exact Finset.sum_nonneg hterm_nn
    · have hmem_c : U ∈ (⋂ j ∈ Finset.range K, E j)ᶜ := hU
      simp only [Set.mem_iInter, Finset.mem_range, not_forall] at hU
      obtain ⟨j₀, hj₀_lt, hj₀_not⟩ := hU
      have hj₀_mem : j₀ ∈ Finset.range K := Finset.mem_range.mpr hj₀_lt
      have hj₀_c : U ∈ (E j₀)ᶜ := hj₀_not
      calc wilsonBoltzmann4D s β U * ((⋂ j ∈ Finset.range K, E j)ᶜ).indicator g U
          = wilsonBoltzmann4D s β U * g U := by rw [Set.indicator_of_mem hmem_c]
        _ ≤ wilsonBoltzmann4D s β U * B_g := mul_le_mul_of_nonneg_left (hg_le U) hw_nn
        _ = B_g * (wilsonBoltzmann4D s β U * (E j₀)ᶜ.indicator (fun _ ↦ (1 : ℝ)) U) := by
            rw [Set.indicator_of_mem hj₀_c]; ring
        _ ≤ ∑ j ∈ Finset.range K,
              B_g * (wilsonBoltzmann4D s β U * (E j)ᶜ.indicator (fun _ ↦ (1 : ℝ)) U) :=
            Finset.single_le_sum hterm_nn hj₀_mem
  have hint_mono := (integral_mono hint_L (integrable_finsetSum _ hint_j) hpt).trans_eq
    (integral_finsetSum _ hint_j)
  have hdiv := div_le_div_of_nonneg_right hint_mono hZ_pos.le
  unfold ymExpect4D at hdiv ⊢
  refine hdiv.trans_eq ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, mul_div_assoc]

/-- **`ETCM3` (`evenThinCollar_subBallistic_badTail_eventually_le_one`).**
    Unconditional `§9AU`-immune discharge of `M_bad ≤ 1` across **every** `Tendsto K atTop atTop`
    and `Tendsto β_sc atTop atTop` (using `R_cut m = twoLoopTorusSide M₁ K m / 8`, which satisfies
    `4 * (2 * r) + 5 ≤ 8 * R_cut m + 5 ≤ M_m` eventually with **zero `m ≤ K m` restriction**!) for
    all sub-ballistic starting radii `1 ≤ R` with `(R : ℝ) ≤ (C_sh * δ_col / 4) * β_sc m`! -/
theorem evenThinCollar_subBallistic_badTail_eventually_le_one
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {C_sh δ_col : ℝ} (hC_sh : 0 < C_sh) (hδ : 0 < δ_col)
    {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop)
    {β_sc : ℕ → ℝ} (hβ_top : Tendsto β_sc atTop atTop) :
    ∀ᶠ m : ℕ in atTop, ∀ (R : ℕ) (hR : 1 ≤ R),
      (R : ℝ) ≤ (C_sh * δ_col / 4) * β_sc m →
      ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (((⋂ j ∈ Finset.range (dyadicStepsTo R hR (twoLoopTorusSide M₁ K m / 8)),
          evenThinCollarGoodEvent4D F δ_col (twoLoopTorusSide M₁ K m)
            (2 ^ j * R))ᶜ).indicator
            (fun U ↦ Real.exp ((C_sh⁻¹ * (R : ℝ) ^ 4) *
              |ballCondExpect G F.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m) R 0
                  (plaqCubeCellField F.wilsonPlaq 0) U -
                fieldMean F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                  (plaqCubeCellField F.wilsonPlaq)|))) ≤ 1 := by
  obtain ⟨C_rate, hC_pos, hETCM2⟩ := evenThinCollarGoodEvent4D_compl_prob_le_evenBox (G := G) F
  set p : ℕ := 8 * Module.finrank ℝ F.lieAlg
  have hqtr_pos : 0 < δ_col / 4 := by positivity
  have hq_zero : Tendsto (fun m : ℕ ↦
      C_rate * (β_sc m) ^ p * Real.exp (-(β_sc m * (δ_col / 2)))) atTop (𝓝 0) := by
    have hexp0 : Tendsto (fun m : ℕ ↦ Real.exp (-(δ_col / 4) * β_sc m)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hqtr_pos) hβ_top)
    set K_p : ℝ := C_rate * ((p : ℝ) / (δ_col / 4)) ^ p
    have hmul0 : Tendsto (fun m : ℕ ↦ K_p * Real.exp (-(δ_col / 4) * β_sc m)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hexp0.const_mul K_p
    refine squeeze_zero' ?_ ?_ hmul0
    · filter_upwards [hβ_top.eventually_ge_atTop (0 : ℝ)] with m hm
      exact mul_nonneg (mul_nonneg hC_pos.le (pow_nonneg hm p)) (Real.exp_pos _).le
    · filter_upwards [hβ_top.eventually_ge_atTop (0 : ℝ)] with m hm
      have hsplit : Real.exp (-(β_sc m * (δ_col / 2))) =
          Real.exp (-(δ_col / 4) * β_sc m) * Real.exp (-(δ_col / 4) * β_sc m) := by
        rw [← Real.exp_add]; congr 1; ring
      have hpow := Aperanton.LorentzForwardTube4D.pow_mul_exp_neg_le hqtr_pos hm p
      rw [hsplit]
      calc C_rate * (β_sc m) ^ p *
              (Real.exp (-(δ_col / 4) * β_sc m) * Real.exp (-(δ_col / 4) * β_sc m))
          = C_rate * ((β_sc m) ^ p * Real.exp (-(δ_col / 4) * β_sc m)) *
              Real.exp (-(δ_col / 4) * β_sc m) := by ring
        _ ≤ C_rate * ((p : ℝ) / (δ_col / 4)) ^ p * Real.exp (-(δ_col / 4) * β_sc m) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpow hC_pos.le) (Real.exp_pos _).le
  have hs : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  have hs1_pos : 0 < F.wilsonPlaq 1 := by
    change 0 < charPlaq G F.rep 1
    rw [CarrierSmallBallRate4D.charPlaq_one_dim]
    exact Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) F.two_le_dim)
  have habs : ∀ u : G, |F.wilsonPlaq u| ≤ F.wilsonPlaq 1 := fun u ↦ by
    change |charPlaq G F.rep u| ≤ charPlaq G F.rep 1
    rw [CarrierSmallBallRate4D.charPlaq_one_dim]
    exact abs_charPlaq_le_dim G F.rep u
  filter_upwards [hβ_top.eventually_ge_atTop (1 : ℝ),
    hK_top.eventually (eventually_ge_atTop 3),
    hq_zero.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with
    m hβ1 hK3 hq4 R hR hR_bal
  set M_m : ℕ := twoLoopTorusSide M₁ K m
  have hMm_ge16 : 16 ≤ M_m := by
    dsimp [M_m]
    unfold twoLoopTorusSide
    have h8 : 8 ≤ 2 ^ K m := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ K m := Nat.pow_le_pow_right two_pos hK3
    have hN : 1 ≤ dyadicConfBase M₁ m := dyadicConfBase_pos (NeZero.pos M₁) m
    nlinarith
  have hMm_pos : 0 < M_m := by omega
  have : NeZero M_m := ⟨hMm_pos.ne'⟩
  set K_st : ℕ := dyadicStepsTo R hR (M_m / 8)
  set a : ℝ := C_sh⁻¹ * (R : ℝ) ^ 4
  have ha_nn : 0 ≤ a := mul_nonneg (inv_nonneg.mpr hC_sh.le) (by positivity)
  have hψ0 : Continuous (plaqCubeCellField F.wilsonPlaq (0 : Site4D (cube4 M_m))) :=
    continuous_plaqCubeCellField hs 0
  have hΦ_bdd : ∀ U : Link4D (cube4 M_m) → G,
      |plaqCubeCellField F.wilsonPlaq (0 : Site4D (cube4 M_m)) U| ≤ 1 :=
    abs_plaqCubeCellField_le F.wilsonPlaq habs hs1_pos 0
  have hmean_bdd : |fieldMean F.wilsonPlaq (β_sc m) (cube4 M_m)
      (plaqCubeCellField F.wilsonPlaq)| ≤ 1 := by
    unfold fieldMean
    have hlow : ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 M_m) (fun _ ↦ (-1 : ℝ)) ≤
        ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 M_m) (plaqCubeCellField F.wilsonPlaq 0) :=
      ymExpect4D_mono G hs (β_sc m) (cube4 M_m)
        continuous_const hψ0 fun U ↦ (abs_le.mp (hΦ_bdd U)).1
    have hhi : ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 M_m) (plaqCubeCellField F.wilsonPlaq 0) ≤
        ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 M_m) (fun _ ↦ (1 : ℝ)) :=
      ymExpect4D_mono G hs (β_sc m) (cube4 M_m)
        hψ0 continuous_const fun U ↦ (abs_le.mp (hΦ_bdd U)).2
    rw [ymExpect4D_const G hs (β_sc m) (cube4 M_m) (-1)] at hlow
    rw [ymExpect4D_const G hs (β_sc m) (cube4 M_m) 1] at hhi
    exact abs_le.mpr ⟨hlow, hhi⟩
  let g_fn : (Link4D (cube4 M_m) → G) → ℝ := fun U ↦
    Real.exp (a * |ballCondExpect G F.wilsonPlaq (β_sc m) M_m R 0
        (plaqCubeCellField F.wilsonPlaq 0) U -
      fieldMean F.wilsonPlaq (β_sc m) (cube4 M_m) (plaqCubeCellField F.wilsonPlaq)|)
  have hg_cont : Continuous g_fn := Real.continuous_exp.comp
    (continuous_const.mul
      ((continuous_ballCondExpect G hs (β_sc m) M_m R 0 hψ0).2.sub continuous_const).abs)
  have hg_le : ∀ U : Link4D (cube4 M_m) → G, g_fn U ≤ Real.exp (2 * a) := fun U ↦ by
    refine Real.exp_le_exp.mpr ?_
    have hcond_le1 : |ballCondExpect G F.wilsonPlaq (β_sc m) M_m R 0
        (plaqCubeCellField F.wilsonPlaq 0) U| ≤ 1 :=
      abs_ballCondExpect_le G hs (β_sc m) M_m R 0 hψ0 hΦ_bdd U
    have hdiff_le2 : |ballCondExpect G F.wilsonPlaq (β_sc m) M_m R 0
        (plaqCubeCellField F.wilsonPlaq 0) U -
      fieldMean F.wilsonPlaq (β_sc m) (cube4 M_m) (plaqCubeCellField F.wilsonPlaq)| ≤ 2 :=
      (abs_sub _ _).trans (by linarith)
    nlinarith
  have hfit_j : ∀ j < K_st, 4 * (2 ^ j * R) + 5 ≤ M_m := fun j hj ↦ by
    have hlt : 2 ^ j * R < M_m / 8 := two_pow_lt_cutoff_of_lt_dyadicStepsTo hR hj
    omega
  have hmeas_j : ∀ j < K_st,
      MeasurableSet (evenThinCollarGoodEvent4D F δ_col M_m (2 ^ j * R)) :=
    fun j hj ↦ (evenThinCollarGoodEvent4D_laws F δ_col (hfit_j j hj)).2.1
  have hunion := ymExpect4D_compl_iInter_indicator_le_etcm G hs (β_sc m) (cube4 M_m) K_st
    (fun j ↦ evenThinCollarGoodEvent4D F δ_col M_m (2 ^ j * R)) hmeas_j hg_cont
    (Real.exp_pos _).le hg_le
  refine hunion.trans ?_
  have hterm_le : ∀ j ∈ Finset.range K_st,
      Real.exp (2 * a) * ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 M_m)
          ((evenThinCollarGoodEvent4D F δ_col M_m (2 ^ j * R))ᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
        (1 / 4 : ℝ) ^ (j + 1) := by
    intro j hj
    have hj_lt : j < K_st := Finset.mem_range.mp hj
    have heven_M : M_m = 2 * (2 ^ K m * dyadicConfBase M₁ m) := rfl
    have hpr := hETCM2 (δ_col := δ_col) heven_M (hfit_j j hj_lt) hβ1
    set N_j : ℕ := (2 ^ j * R) ^ 3
    have hNj_eq : N_j = 8 ^ j * R ^ 3 := by
      dsimp [N_j]; rw [mul_pow, ← pow_mul, mul_comm j 3, pow_mul]; norm_num
    have hNj_ge : j + 1 ≤ N_j := by
      rw [hNj_eq]; exact succ_le_eight_pow_mul_pow3 hR j
    set q_m : ℝ := C_rate * (β_sc m) ^ p * Real.exp (-(β_sc m * (δ_col / 2)))
    have hq_nn : 0 ≤ q_m :=
      mul_nonneg (mul_nonneg hC_pos.le (by positivity)) (Real.exp_pos _).le
    have hq_le : q_m ≤ 1 / 4 := hq4
    have hbase_eq : C_rate * (β_sc m) ^ p * Real.exp (-(β_sc m * δ_col)) =
        q_m * Real.exp (-(β_sc m * (δ_col / 2))) := by
      dsimp [q_m]
      have hexp : Real.exp (-(β_sc m * δ_col)) =
          Real.exp (-(β_sc m * (δ_col / 2))) * Real.exp (-(β_sc m * (δ_col / 2))) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp]; ring
    rw [hbase_eq, mul_pow, ← Real.exp_nat_mul] at hpr
    have hexp_absorb : Real.exp (2 * a) *
        Real.exp ((N_j : ℝ) * -(β_sc m * (δ_col / 2))) ≤ 1 := by
      rw [← Real.exp_add]
      refine Real.exp_le_one_iff.mpr ?_
      have h2a_le : 2 * a ≤ (δ_col / 2) * β_sc m * (R : ℝ) ^ 3 := by
        dsimp [a]
        have hR_div : C_sh⁻¹ * (R : ℝ) ≤ (δ_col / 4) * β_sc m := by
          have h1 := mul_le_mul_of_nonneg_left hR_bal (inv_nonneg.mpr hC_sh.le)
          have hcancel : C_sh⁻¹ * ((C_sh * δ_col / 4) * β_sc m) = (δ_col / 4) * β_sc m := by
            field_simp [hC_sh.ne']
          rwa [hcancel] at h1
        have hR3_nn : (0 : ℝ) ≤ (R : ℝ) ^ 3 := by positivity
        calc 2 * (C_sh⁻¹ * (R : ℝ) ^ 4)
            = (2 * (C_sh⁻¹ * (R : ℝ))) * (R : ℝ) ^ 3 := by ring
          _ ≤ (2 * ((δ_col / 4) * β_sc m)) * (R : ℝ) ^ 3 :=
              mul_le_mul_of_nonneg_right (by linarith) hR3_nn
          _ = (δ_col / 2) * β_sc m * (R : ℝ) ^ 3 := by ring
      have hR3_le_Nj : (R : ℝ) ^ 3 ≤ (N_j : ℝ) := by
        have hnat : R ^ 3 ≤ N_j := by
          rw [hNj_eq]
          exact Nat.le_mul_of_pos_left _ (pow_pos (by decide : 0 < 8) j)
        exact_mod_cast hnat
      have hprod_le : (δ_col / 2) * β_sc m * (R : ℝ) ^ 3 ≤
          (N_j : ℝ) * (β_sc m * (δ_col / 2)) := by
        have hβδ_nn : 0 ≤ β_sc m * (δ_col / 2) := by positivity
        calc (δ_col / 2) * β_sc m * (R : ℝ) ^ 3
            = (R : ℝ) ^ 3 * (β_sc m * (δ_col / 2)) := by ring
          _ ≤ (N_j : ℝ) * (β_sc m * (δ_col / 2)) :=
              mul_le_mul_of_nonneg_right hR3_le_Nj hβδ_nn
      linarith
    calc Real.exp (2 * a) * ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 M_m)
            ((evenThinCollarGoodEvent4D F δ_col M_m (2 ^ j * R))ᶜ.indicator fun _ ↦ (1 : ℝ))
        ≤ Real.exp (2 * a) *
            (q_m ^ N_j * Real.exp ((N_j : ℝ) * -(β_sc m * (δ_col / 2)))) :=
          mul_le_mul_of_nonneg_left hpr (Real.exp_pos _).le
      _ = q_m ^ N_j *
            (Real.exp (2 * a) * Real.exp ((N_j : ℝ) * -(β_sc m * (δ_col / 2)))) := by ring
      _ ≤ q_m ^ N_j * 1 := mul_le_mul_of_nonneg_left hexp_absorb (pow_nonneg hq_nn N_j)
      _ = q_m ^ N_j := mul_one _
      _ ≤ (1 / 4 : ℝ) ^ N_j := pow_le_pow_left₀ hq_nn hq_le N_j
      _ ≤ (1 / 4 : ℝ) ^ (j + 1) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hNj_ge
  exact (Finset.sum_le_sum hterm_le).trans (sum_quarter_pow_succ_le_one K_st)

/-! ## Section 4 (`ETCM4`): Constructive `SU(2)` `§9AU` Cutoff Foil Separation -/

/-- **`ETCM4a` (`su2EvenCollarCutoffFoil4D`).**
    Configuration on `cube4 M` equal to `su2NegOne : SU2Group` ONLY on axis-`2` links at
    `(e.1 0).val = 2 * r + 2` with `(e.1 1).val % 2 = 1` and `torusInfDist M 0 e.1 ≤ 2 * r + 2`,
    and equal to `1` everywhere else (in particular equal to `1` on **every** link with
    `2 * r + 3 ≤ torusInfDist M 0 e.1`!). -/
def su2EvenCollarCutoffFoil4D (M r : ℕ) : Link4D (cube4 M) → SU2Group :=
  fun e ↦
    if e.2 = (2 : Fin 4) ∧ (e.1 0).val = 2 * r + 2 ∧
        (e.1 1).val % 2 = 1 ∧ torusInfDist M 0 e.1 ≤ 2 * r + 2 then
      su2NegOne
    else 1

/-- Canonical `SU2Group` faithful gauge carrier for `ETCM4`. -/
def su2FaithfulCarrierETCM : FaithfulGaugeCarrier SU2Group 2 :=
  FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
    (fun _ _ h ↦ su2_ext_iff.mpr h)

/-- **`ETCM4b` (`su2EvenCollarCutoffFoil_refused_by_evenThinCollar`).**
    For `1 ≤ r` and `4 * r + 5 ≤ M`:
    1. `su2EvenCollarCutoffFoil4D M r e = 1` on **every** link with `2 * r + 3 ≤ torusInfDist M 0
       e.1` (so `evenCollarBandGoodEvent4D` at `≥ 2 * r + 3` sees `1` everywhere and cannot
       exclude `su2EvenCollarCutoffFoil4D M r`!);
    2. Every plaquette in `evenThinCollarPlaqSet4D M r` has holonomy `-1` and deficit `4`;
    3. `su2EvenCollarCutoffFoil4D M r ∉ evenThinCollarGoodEvent4D su2FaithfulCarrierETCM δ_col M r`
       for all `δ_col ≤ 4`! -/
theorem su2EvenCollarCutoffFoil_refused_by_evenThinCollar
    {M r : ℕ} [NeZero M] (hr1 : 1 ≤ r) (hM : 4 * r + 5 ≤ M) :
    (∀ e : Link4D (cube4 M), 2 * r + 3 ≤ torusInfDist M 0 e.1 →
      su2EvenCollarCutoffFoil4D M r e = 1) ∧
    (∀ p ∈ evenThinCollarPlaqSet4D M r,
      (2 : ℝ) -
        su2FaithfulCarrierETCM.wilsonPlaq
          (plaquetteHolonomy4D (su2EvenCollarCutoffFoil4D M r) p) = 4) ∧
    (∀ {δ_col : ℝ}, δ_col ≤ 4 →
      su2EvenCollarCutoffFoil4D M r ∉
        evenThinCollarGoodEvent4D su2FaithfulCarrierETCM δ_col M r) := by
  let F_su2 := su2FaithfulCarrierETCM
  have h1_out : ∀ e : Link4D (cube4 M), 2 * r + 3 ≤ torusInfDist M 0 e.1 →
      su2EvenCollarCutoffFoil4D M r e = 1 := by
    intro e hge
    unfold su2EvenCollarCutoffFoil4D
    split_ifs with hcond
    · rcases hcond with ⟨_, _, _, hle⟩; omega
    · rfl
  have hp_four : ∀ p ∈ evenThinCollarPlaqSet4D M r,
      (2 : ℝ) - F_su2.wilsonPlaq (plaquetteHolonomy4D (su2EvenCollarCutoffFoil4D M r) p) = 4 := by
    intro p hp
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hp
    set x := evenThinCollarSite4D M r v
    obtain ⟨_, hd1, _⟩ := torusInfDist_evenThinSite_and_shifts hM v
    have he1 : su2EvenCollarCutoffFoil4D M r (x, 1) = 1 := by
      unfold su2EvenCollarCutoffFoil4D
      split_ifs with hcond
      · exact absurd hcond.1 (by decide : (1 : Fin 4) ≠ (2 : Fin 4))
      · rfl
    have he3 : su2EvenCollarCutoffFoil4D M r (shiftSite4D x 2, 1) = 1 := by
      unfold su2EvenCollarCutoffFoil4D
      split_ifs with hcond
      · exact absurd hcond.1 (by decide : (1 : Fin 4) ≠ (2 : Fin 4))
      · rfl
    have hx1_even : (x 1 : ZMod M).val % 2 = 0 := evenThinCollarSite_val_mod_two hM v 1
    have he4 : su2EvenCollarCutoffFoil4D M r (x, 2) = 1 := by
      unfold su2EvenCollarCutoffFoil4D
      split_ifs with hcond
      · have hmod' : (x 1 : ZMod M).val % 2 = 1 := hcond.2.2.1
        omega
      · rfl
    have hsx1_0 : (shiftSite4D x 1 0).val = 2 * r + 2 := by
      have hne01 : (0 : Fin 4) ≠ (1 : Fin 4) := by decide
      have h0eq : (shiftSite4D x 1 0 : ZMod M) = (x 0 : ZMod M) := by
        simp [shiftSite4D, hne01]
      change (shiftSite4D x 1 0 : ZMod M).val = 2 * r + 2
      rw [h0eq]
      exact evenThinCollarSite_val_zero hM v
    have hsx1_odd : (shiftSite4D x 1 1).val % 2 = 1 := by
      have hv0_lt : (v 0).1 < r := (v 0).2
      have hdef : (shiftSite4D x 1 1 : ZMod M) = (((2 * (v 0).1 + 1 : ℕ) : ZMod M)) := by
        have hne10 : (1 : Fin 4) ≠ 0 := by decide
        simp [shiftSite4D, x, evenThinCollarSite4D, hne10, Nat.cast_add]; rfl
      have hval_eq : (shiftSite4D x 1 1 : ZMod M).val = 2 * (v 0).1 + 1 := by
        rw [hdef]
        exact ZMod.val_natCast_of_lt (n := M) (by omega)
      change (shiftSite4D x 1 1 : ZMod M).val % 2 = 1
      omega
    have he2 : su2EvenCollarCutoffFoil4D M r (shiftSite4D x 1, 2) = su2NegOne := by
      unfold su2EvenCollarCutoffFoil4D
      split_ifs with hcond
      · rfl
      · exact absurd ⟨rfl, hsx1_0, hsx1_odd, hd1.le⟩ hcond
    have hhol : plaquetteHolonomy4D (su2EvenCollarCutoffFoil4D M r)
        (evenThinCollarPlaq4D M r v) = su2NegOne := by
      unfold plaquetteHolonomy4D evenThinCollarPlaq4D plaqPlane12
      dsimp only
      change su2EvenCollarCutoffFoil4D M r (x, 1) *
          su2EvenCollarCutoffFoil4D M r (shiftSite4D x 1, 2) *
          (su2EvenCollarCutoffFoil4D M r (shiftSite4D x 2, 1))⁻¹ *
          (su2EvenCollarCutoffFoil4D M r (x, 2))⁻¹ = _
      rw [he1, he2, he3, he4, one_mul, inv_one, mul_one, mul_one]
    have hs1 : charPlaq SU2Group su2FundRep 1 = 2 := CentreFluxSU2Sectors4D.charPlaq_one
    have hs_neg : charPlaq SU2Group su2FundRep su2NegOne = -2 := by
      have h := charPlaq_negOne_mul 1
      rw [mul_one, hs1] at h
      exact h
    have hplaq_eq : F_su2.wilsonPlaq su2NegOne = -2 := hs_neg
    rw [hhol, hplaq_eq]
    ring
  refine ⟨h1_out, hp_four, fun {δ_col} hδ hmem ↦ ?_⟩
  change (∑ p ∈ evenThinCollarPlaqSet4D M r,
      ((2 : ℝ) - F_su2.wilsonPlaq (plaquetteHolonomy4D (su2EvenCollarCutoffFoil4D M r) p))) <
    δ_col * ((r : ℝ) ^ 3) at hmem
  have hsum_eq : (∑ p ∈ evenThinCollarPlaqSet4D M r,
      ((2 : ℝ) - F_su2.wilsonPlaq (plaquetteHolonomy4D (su2EvenCollarCutoffFoil4D M r) p))) =
      4 * ((r : ℝ) ^ 3) := by
    rw [Finset.sum_congr rfl (fun p hp ↦ hp_four p hp), Finset.sum_const,
      card_evenThinCollarPlaqSet4D hM, nsmul_eq_mul]
    push_cast
    ring
  rw [hsum_eq] at hmem
  have hr3_pos : (0 : ℝ) < (r : ℝ) ^ 3 := pow_pos (Nat.cast_pos.mpr hr1) 3
  have hle : δ_col * ((r : ℝ) ^ 3) ≤ 4 * ((r : ℝ) ^ 3) :=
    mul_le_mul_of_nonneg_right hδ hr3_pos.le
  linarith

end

end Aperanton.EvenThinCollarMultiPlaqTailAndSubBallisticHoffB4D
