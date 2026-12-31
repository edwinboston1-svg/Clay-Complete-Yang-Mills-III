/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.RoughStoppingDomainStrongMarkov4D
import Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
import Aperanton.SUNCompactSimpleLieGroup4D

/-!
# All-20-Families Rough-Cube Spanning Animal Tail & `hlf_span` Reduction for `SDSM3`
  (`Aperanton.RoughSpanGoodEventAll20FamiliesTailAndSDSMHoffB4D`)

Supplies the rough-4-cube spanning animal exponential tail across **all 20 compact simple Lie
families** (addressing `§9BB.4` / Row 29 of `7fdaa29e58` on `RoughStoppingDomainStrongMarkov4D`):

1. **`RSGT1` (`cubeShiftSite_injective`, `exists_roughCubeFace_of_isRoughCube4D`,
   `IsSpanningRoughCubePath4D`, `cubeSpanGoodEvent4D`, `cubeSpanGoodEvent4D_open_meas_shift`):**
   - Proves `x ↦ cubeShiftSite x ε` is injective on `Site4D N` for every `ε : Fin 4 → Bool`;
   - Proves by `24`-face averaging that every rough 4-cube (`isRoughCube4D F.wilsonPlaq δ₀ x U`,
     i.e. `δ₀ ≤ 1 - plaqCubeCellField F.wilsonPlaq x U`) contains a face `f : CubeFace4D` with raw
     plaquette deficit `δ₀ * d ≤ d - F.wilsonPlaq (plaquetteHolonomy4D U (cubeShiftSite x f.1.1,
     f.1.2))`;
   - Defines the public rough-4-cube spanning cut-set event `cubeSpanGoodEvent4D` and proves
     openness, Borel measurability, and `shiftConfig` translation covariance at arbitrary centers
     `z : Site4D (cube4 M)`.
2. **`RSGT2` (`RoughCubeTuple`, `roughCubeBadPlaqs`, `validRoughCubeTuples`,
   `exists_roughCubeBadTuple_of_not_mem_cubeSpanGoodEvent4D`):**
   - Loop-erases any spanning rough-4-cube `ℓ∞`-path across `[R, 2 * R]` around `0` to a `Nodup`
     prefix of length `R + 1` encoded by `(2 * R + 1)^4 * 81^R` walks;
   - Applies fiberwise pigeonhole over the **`96 = 24 * 4`** pairs `(f, par) : CubeFace4D ×
     (Fin 2 × Fin 2)` (fixed face `f` fixes plane `f.1.2` AND makes `x ↦ cubeShiftSite x f.1.1`
     injective!) to extract `R / 96 + 1` pairwise distinct rough plaquettes in a **single**
     `PlaqClass24` chessboard class `(f.1.2, par)`!
3. **`RSGT3` (`cubeSpanGoodEvent4D_compl_expect_le_evenBox`,
   `cubeSpanGoodEvent4D_hlf_discharge_of_tendsto_atTop`,
   `roughSpanGoodEvent_hlf_span_of_tendsto_atTop`,
   `faithful_hoffB_hlfFree_of_stoppingDom_subexp_mgf`):**
   - Proves `(roughSpanGoodEvent s δ₀ M z R)ᶜ ⊆ (cubeSpanGoodEvent4D s δ₀ M z R)ᶜ` unconditionally
     (`1 ≤ R`, `§9BF.1` at `db182753cc`) by reversing the `roughOuterReach` `ReflTransGen` chain;
   - Proves via `SCHF1c` (`θ = β`) at every center `z : Site4D (cube4 M)` on every even torus
     `M = 2 * n` (`1 ≤ R`, `1 ≤ β`) that whenever
     `C_rate * β ^ (8 * finrank ℝ F.lieAlg) * exp(-(β * (δ₀ * d))) ≤ ((200 * exp kappaBanachUV)⁻¹)
     ^ 96`, the complement expectation satisfies `≤ (192 * 81 * (4 / Real.log (100 / 81)) ^ 4) *
     exp(-(kappaBanachUV * R))`;
   - Discharges `SDSM3`'s `hlf_span` unconditionally along every `Tendsto β_sc atTop atTop` for all
     `0 < δ₀` across all 20 compact simple Lie families, leaving `hmgf_shell` as the sole premise!
4. **`RSGT4` (`su2_zeroThreshold_foil_and_weakCoupling_tail`, Rule 15.6):**
   - Proves on `SU(2)` that for `δ₀ ≤ 0` and `4 * R + 1 ≤ M` (`1 ≤ R`), `cubeSpanGoodEvent4D
     ... δ₀ M 0 R = ∅` and the complement expectation equals `1` at every `β : ℝ` (so `0 < δ₀` is
     sharp), alongside positive weak-coupling decay of `roughSpanGoodEvent` at `δ₀ = 1 / 48`.

## What this file does not prove

* Does not prove the stopping-domain small-field shell sub-exponential MGF bound `hmgf_shell` on
  `stopCondCentred` across `[1, δ_uv / (16 * a_m)]`.
* `(UNB)` is not proved; `hoffB` is not proved; `hmgf_shell` is not proved; the 4D continuum
  Yang-Mills mass gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.RoughSpanGoodEventAll20FamiliesTailAndSDSMHoffB4D

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClayYangMillsDefs Aperanton.WilsonTimeSymmetries4D
open Aperanton.ContinuumO4Restoration4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.PlaquetteChessboard4D
open Aperanton.OffDiagOSDatum Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.RescaledScheduleGroundedBridge4D Aperanton.PerturbativeUVDriftCone4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.RescaledOffDiagShellBound4D
open Aperanton.LorentzForwardTube4D (pow_mul_exp_neg_le)
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.RoughStoppingDomainStrongMarkov4D
open Aperanton.CentreFluxSU2Sectors4D

noncomputable section

/-! ## Section 1 (`RSGT1`): `cubeShiftSite`, 24-Face Pigeonhole, and `cubeSpanGoodEvent4D` -/

/-- **`RSGT1a` (`cubeShiftSite_injective`).**
    For every binary corner offset `ε : Fin 4 → Bool`, `x ↦ cubeShiftSite x ε` is injective. -/
theorem cubeShiftSite_injective {N : Fin 4 → ℕ} (ε : Fin 4 → Bool) :
    Function.Injective (fun x : Site4D N ↦ cubeShiftSite x ε) := by
  intro x₁ x₂ h
  funext ν
  have hν := congrFun h ν
  simp only [cubeShiftSite_apply] at hν
  exact add_right_cancel hν

/-- **`RSGT1b` (`exists_roughCubeFace_of_isRoughCube4D`).**
    If a 4-cube at `x` is `δ₀`-rough (`δ₀ ≤ 1 - plaqCubeCellField F.wilsonPlaq x U`), at least one
    of its `24` faces `f : CubeFace4D` has character deficit `≥ δ₀ * d`. -/
theorem exists_roughCubeFace_of_isRoughCube4D
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {δ₀ : ℝ} {M : ℕ}
    {x : Site4D (cube4 M)} {U : Link4D (cube4 M) → G}
    (hrough : isRoughCube4D F.wilsonPlaq δ₀ x U) :
    ∃ f : CubeFace4D,
      δ₀ * (d : ℝ) ≤
        (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U (cubeShiftSite x f.1.1, f.1.2)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) F.two_le_dim)
  have hs1 : F.wilsonPlaq 1 = (d : ℝ) := CarrierSmallBallRate4D.charPlaq_one_dim F.rep
  by_contra hall
  push Not at hall
  have hne_univ : (Finset.univ : Finset CubeFace4D).Nonempty := by
    rw [← Finset.card_pos, Finset.card_univ, card_cubeFace4D]
    decide
  have hsum_lt : ∑ f : CubeFace4D,
        ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U (cubeShiftSite x f.1.1, f.1.2))) <
      ∑ _f : CubeFace4D, (δ₀ * (d : ℝ)) :=
    Finset.sum_lt_sum_of_nonempty hne_univ fun f _ ↦ hall f
  rw [Finset.sum_const, Finset.card_univ, card_cubeFace4D, nsmul_eq_mul] at hsum_lt
  push_cast at hsum_lt
  have hsum_eq : ∑ f : CubeFace4D,
        ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U (cubeShiftSite x f.1.1, f.1.2))) =
      24 * (d : ℝ) * (1 - plaqCubeCellField F.wilsonPlaq x U) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_cubeFace4D, nsmul_eq_mul]
    unfold plaqCubeCellField
    rw [hs1]
    simp only [Nat.cast_ofNat]
    field_simp [hd_pos.ne']
  unfold isRoughCube4D at hrough
  have hge : 24 * (δ₀ * (d : ℝ)) ≤ 24 * (d : ℝ) * (1 - plaqCubeCellField F.wilsonPlaq x U) := by
    nlinarith
  linarith

/-- Spanning `ℓ∞`-nearest-neighbor chain of `δ₀`-rough 4-cubes across `[R, 2 * R]` around `z`. -/
def IsSpanningRoughCubePath4D {G : Type*} [Group G] (s : G → ℝ) (δ₀ : ℝ) (M : ℕ)
    (z : Site4D (cube4 M)) (R : ℕ) (U : Link4D (cube4 M) → G)
    (γ : List (Site4D (cube4 M))) : Prop :=
  ∃ hne : γ ≠ [],
    IsLInfPath4D M γ ∧
    (∀ x ∈ γ, isRoughCube4D s δ₀ x U ∧ R ≤ torusInfDist M z x ∧ torusInfDist M z x ≤ 2 * R) ∧
    torusInfDist M z (γ.head hne) = R ∧
    torusInfDist M z (γ.getLast hne) = 2 * R

/-- Public rough-4-cube spanning cut-set good event around center `z` at scale `R`. -/
def cubeSpanGoodEvent4D {G : Type*} [Group G] (s : G → ℝ) (δ₀ : ℝ) (M : ℕ)
    (z : Site4D (cube4 M)) (R : ℕ) : Set (Link4D (cube4 M) → G) :=
  {U | ¬ ∃ γ : List (Site4D (cube4 M)), IsSpanningRoughCubePath4D s δ₀ M z R U γ}

private lemma exists_nodup_spanningRoughCubePath {G : Type*} [Group G] (s : G → ℝ) (δ₀ : ℝ)
    {M : ℕ} {z : Site4D (cube4 M)} {R : ℕ}
    {U : Link4D (cube4 M) → G} {γ₀ : List (Site4D (cube4 M))}
    (hγ₀ : IsSpanningRoughCubePath4D s δ₀ M z R U γ₀) :
    ∃ γ : List (Site4D (cube4 M)), γ.Nodup ∧ IsSpanningRoughCubePath4D s δ₀ M z R U γ := by
  classical
  have haux : ∀ k : ℕ, ∀ γ : List (Site4D (cube4 M)), γ.length ≤ k →
      IsSpanningRoughCubePath4D s δ₀ M z R U γ →
      ∃ γ' : List (Site4D (cube4 M)), γ'.Nodup ∧ IsSpanningRoughCubePath4D s δ₀ M z R U γ' := by
    intro k
    induction k with
    | zero =>
      intro γ hlen ⟨hne, _⟩
      exact absurd (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)) hne
    | succ k ih =>
      intro γ hlen hspan
      by_cases hnd : γ.Nodup
      · exact ⟨γ, hnd, hspan⟩
      · obtain ⟨hne, hpath, hmem, hhd, hlast⟩ := hspan
        rw [List.Nodup, List.pairwise_iff_getElem] at hnd
        push Not at hnd
        obtain ⟨i, j, hi, hj, hlt, hij_eq⟩ := hnd
        set γ₁ : List (Site4D (cube4 M)) := γ.take (i + 1) ++ γ.drop (j + 1)
        have hlen₁ : γ₁.length = (i + 1) + (γ.length - (j + 1)) := by
          dsimp only [γ₁]
          rw [List.length_append, List.length_take, List.length_drop,
            Nat.min_eq_left (by omega : i + 1 ≤ γ.length)]
        have hne₁ : γ₁ ≠ [] := by
          intro hemp
          have h0 : γ₁.length = 0 := by rw [hemp]; rfl
          omega
        have hmem₁ : ∀ x ∈ γ₁,
            isRoughCube4D s δ₀ x U ∧ R ≤ torusInfDist M z x ∧ torusInfDist M z x ≤ 2 * R := by
          intro x hx
          rcases List.mem_append.mp hx with h1 | h2
          · exact hmem x (List.mem_of_mem_take h1)
          · exact hmem x (List.mem_of_mem_drop h2)
        have hhd₁ : torusInfDist M z (γ₁.head hne₁) = R := by
          have h0 : γ₁.head hne₁ = γ.head hne := by
            rw [List.head_eq_getElem_zero, List.head_eq_getElem_zero]
            dsimp only [γ₁]
            rw [List.getElem_append_left (by rw [List.length_take]; omega), List.getElem_take]
          rw [h0]; exact hhd
        have hlast₁ : torusInfDist M z (γ₁.getLast hne₁) = 2 * R := by
          have hL : γ₁.getLast hne₁ = γ.getLast hne := by
            by_cases hjL : j + 1 = γ.length
            · have hdrop_nil : γ.drop (j + 1) = [] := by rw [List.drop_eq_nil_iff]; omega
              have hγ1_eq : γ₁ = γ.take (i + 1) := by dsimp [γ₁]; rw [hdrop_nil, List.append_nil]
              rw [List.getLast_eq_getElem, List.getLast_eq_getElem]
              have he1 : γ₁[γ₁.length - 1]'(by omega) = γ[i]'hi := by
                simp only [hγ1_eq, List.getElem_take]
                congr 1; rw [List.length_take, Nat.min_eq_left (by omega)]; omega
              rw [he1, hij_eq]; congr 1; omega
            · rw [List.getLast_eq_getElem, List.getLast_eq_getElem]
              have hge_t : (γ.take (i + 1)).length ≤ γ₁.length - 1 := by
                rw [List.length_take]; omega
              dsimp only [γ₁]
              rw [List.getElem_append_right (by dsimp only [γ₁] at hge_t; exact hge_t),
                List.getElem_drop]
              congr 1
              rw [List.length_append, List.length_take, List.length_drop,
                Nat.min_eq_left (by omega : i + 1 ≤ γ.length)]
              omega
          rw [hL]; exact hlast
        have hpath₁ : IsLInfPath4D M γ₁ := by
          intro t ht
          have hlen_t : (γ.take (i + 1)).length = i + 1 := by rw [List.length_take]; omega
          by_cases ht1 : t + 1 < i + 1
          · have e1 : γ₁[t]'(Nat.lt_of_succ_lt ht) = γ[t]'(by omega) := by
              dsimp only [γ₁]; rw [List.getElem_append_left (by omega), List.getElem_take]
            have e2 : γ₁[t + 1]'ht = γ[t + 1]'(by omega) := by
              dsimp only [γ₁]; rw [List.getElem_append_left (by omega), List.getElem_take]
            rw [e1, e2]; exact hpath t (by omega)
          · by_cases ht2 : t = i
            · have e1 : γ₁[t]'(Nat.lt_of_succ_lt ht) = γ[i]'hi := by
                dsimp only [γ₁]; rw [List.getElem_append_left (by omega), List.getElem_take]
                congr 1
              have e2 : γ₁[t + 1]'ht = γ[j + 1]'(by omega) := by
                dsimp only [γ₁]
                rw [List.getElem_append_right (by rw [List.length_take]; omega), List.getElem_drop]
                congr 1; rw [List.length_take, Nat.min_eq_left (by omega)]; omega
              rw [e1, hij_eq, e2]; exact hpath j (by omega)
            · have e1 : γ₁[t]'(Nat.lt_of_succ_lt ht) = γ[j + 1 + (t - (i + 1))]'(by omega) := by
                dsimp only [γ₁]
                rw [List.getElem_append_right (by rw [List.length_take]; omega), List.getElem_drop]
                congr 1; rw [List.length_take, Nat.min_eq_left (by omega)]
              have e2 : γ₁[t + 1]'ht = γ[j + 1 + (t - (i + 1)) + 1]'(by omega) := by
                dsimp only [γ₁]
                rw [List.getElem_append_right (by rw [List.length_take]; omega), List.getElem_drop]
                congr 1; rw [List.length_take, Nat.min_eq_left (by omega)]; omega
              rw [e1, e2]; exact hpath (j + 1 + (t - (i + 1))) (by omega)
        exact ih γ₁ (by omega) ⟨hne₁, hpath₁, hmem₁, hhd₁, hlast₁⟩
  exact haux γ₀.length γ₀ le_rfl hγ₀

/-- **`RSGT1c` (`cubeSpanGoodEvent4D_open_meas_shift`).**
    Openness, Borel measurability, and `shiftConfig` translation covariance of
    `cubeSpanGoodEvent4D`. -/
theorem cubeSpanGoodEvent4D_open_meas_shift
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (δ₀ : ℝ) {M : ℕ} [NeZero M]
    (z : Site4D (cube4 M)) (R : ℕ) :
    IsOpen (cubeSpanGoodEvent4D s δ₀ M z R) ∧
    MeasurableSet (cubeSpanGoodEvent4D s δ₀ M z R) ∧
    (∀ (v : Site4D (cube4 M)) (U : Link4D (cube4 M) → G),
      shiftConfig v U ∈ cubeSpanGoodEvent4D s δ₀ M (z + v) R ↔
        U ∈ cubeSpanGoodEvent4D s δ₀ M z R) := by
  classical
  let goodSubsets : Finset (Finset (Site4D (cube4 M))) :=
    Finset.univ.filter fun B : Finset (Site4D (cube4 M)) ↦
      ¬ ∃ γ : List (Site4D (cube4 M)), ∃ hne : γ ≠ [],
        IsLInfPath4D M γ ∧
        (∀ x ∈ γ, x ∈ B ∧ R ≤ torusInfDist M z x ∧ torusInfDist M z x ≤ 2 * R) ∧
        torusInfDist M z (γ.head hne) = R ∧
        torusInfDist M z (γ.getLast hne) = 2 * R
  let badSubsets : Finset (Finset (Site4D (cube4 M))) := Finset.univ \ goodSubsets
  have heq_open : cubeSpanGoodEvent4D s δ₀ M z R =
      ⋂ B ∈ badSubsets,
        ⋃ x ∈ B, {U : Link4D (cube4 M) → G | 1 - plaqCubeCellField s x U < δ₀} := by
    ext U
    simp only [cubeSpanGoodEvent4D, Set.mem_ofPred, Set.mem_iInter, Set.mem_iUnion]
    constructor
    · intro hgood B hBbad
      have hBnot : B ∉ goodSubsets := (Finset.mem_sdiff.mp hBbad).2
      simp only [goodSubsets, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hBnot
      obtain ⟨γ, hne, hpath, hmem, hhd, hlast⟩ := hBnot
      by_contra hall_rough
      push Not at hall_rough
      exact hgood ⟨γ, hne, hpath,
        fun x hx ↦ ⟨hall_rough x (hmem x hx).1, (hmem x hx).2.1, (hmem x hx).2.2⟩, hhd, hlast⟩
    · rintro hinter ⟨γ, hne, hpath, hmem, hhd, hlast⟩
      let B_U : Finset (Site4D (cube4 M)) :=
        Finset.univ.filter fun x ↦ isRoughCube4D s δ₀ x U
      have hnot_good : B_U ∈ badSubsets := by
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
        simp only [goodSubsets, Finset.mem_filter, Finset.mem_univ, true_and, not_not]
        exact ⟨γ, hne, hpath, fun x hx ↦ ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hmem x hx).1⟩, (hmem x hx).2.1, (hmem x hx).2.2⟩, hhd, hlast⟩
      obtain ⟨x, hxB, hlt⟩ := hinter B_U hnot_good
      have hge : δ₀ ≤ 1 - plaqCubeCellField s x U := (Finset.mem_filter.mp hxB).2
      linarith
  have hopen : IsOpen (cubeSpanGoodEvent4D s δ₀ M z R) := by
    rw [heq_open]
    refine isOpen_biInter_finset fun B _ ↦ isOpen_biUnion fun x _ ↦ ?_
    exact isOpen_lt (continuous_const.sub (continuous_plaqCubeCellField hs x)) continuous_const
  refine ⟨hopen, hopen.measurableSet, fun v U ↦ ?_⟩
  have hshift_fwd : ∀ (w : Site4D (cube4 M)) (z₀ : Site4D (cube4 M))
      (V : Link4D (cube4 M) → G) (γ : List (Site4D (cube4 M))),
      IsSpanningRoughCubePath4D s δ₀ M z₀ R V γ →
      IsSpanningRoughCubePath4D s δ₀ M (z₀ + w) R (shiftConfig w V) (γ.map (· + w)) := by
    intro w z₀ V γ ⟨hne, hpath, hmem, hhd, hlast⟩
    have hne_m : γ.map (· + w) ≠ [] := by
      intro hm; exact hne (List.map_eq_nil_iff.mp hm)
    have hdist_add : ∀ a b : Site4D (cube4 M),
        torusInfDist M (a + w) (b + w) = torusInfDist M a b := fun a b ↦ by
      unfold torusInfDist torusCoordDist
      refine Finset.sup_congr rfl fun μ _ ↦ ?_
      change min ((a μ + w μ) - (b μ + w μ)).val ((b μ + w μ) - (a μ + w μ)).val =
        min (a μ - b μ).val (b μ - a μ).val
      rw [add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]
    refine ⟨hne_m, ?_, ?_, ?_, ?_⟩
    · intro i hi
      rw [List.length_map] at hi
      rw [List.getElem_map, List.getElem_map, hdist_add]
      exact hpath i hi
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      obtain ⟨hrc, hlo, hhi⟩ := hmem x hx
      have hcell : plaqCubeCellField s (x + w) (shiftConfig w V) = plaqCubeCellField s x V :=
        plaqCubeCellField_shift s x w V
      have hd := hdist_add z₀ x
      refine ⟨?_, by rwa [hd], by rwa [hd]⟩
      unfold isRoughCube4D at hrc ⊢
      rwa [hcell]
    · rw [List.head_map, hdist_add]
      exact hhd
    · rw [List.getLast_map, hdist_add]
      exact hlast
  constructor
  · intro hgood ⟨γ, hγ⟩
    exact hgood ⟨γ.map (· + v), hshift_fwd v z U γ hγ⟩
  · intro hgood ⟨γ, hγ⟩
    have hback := hshift_fwd (-v) (z + v) (shiftConfig v U) γ hγ
    have hz_eq : z + v + -v = z := add_neg_cancel_right z v
    have hU_eq : shiftConfig (-v) (shiftConfig v U) = U := by
      funext ⟨y, μ⟩
      have h1 := shiftConfig_apply (-v) (shiftConfig v U) (y + v) μ
      have h2 := shiftConfig_apply v U y μ
      rw [add_neg_cancel_right] at h1
      rw [h1, h2]
    rw [hz_eq, hU_eq] at hback
    exact hgood ⟨γ.map (· + -v), hback⟩

/-! ## Section 2 (`RSGT2`): `96`-Class Walk Encoding & Fiberwise Pigeonhole -/

/-- Walk code around `0` on `cube4 M`: initial offset in `[-R, R]^4` (`(2R + 1)^4` choices) plus
    `R` steps in `{-1, 0, 1}^4` (`81^R` choices). -/
abbrev RoughWalkCode (R : ℕ) : Type :=
  (Fin 4 → Fin (2 * R + 1)) × (Fin R → (Fin 4 → Fin 3))

/-- `96`-class rough-cube bad tuple: walk code, cube face (`24`), transverse parity (`4`), and
    subset mask (`2^(R + 1)`). -/
abbrev RoughCubeTuple (R : ℕ) : Type :=
  RoughWalkCode R × CubeFace4D × (Fin 2 × Fin 2) × (Fin (R + 1) → Bool)

private def decodeRoughWalkNat (M R : ℕ) (w : RoughWalkCode R) : ℕ → Site4D (cube4 M)
  | 0 => fun μ ↦ (((w.1 μ : ℕ) : ℤ) - (R : ℤ) : ZMod (cube4 M μ))
  | k + 1 =>
    if hk : k < R then
      fun μ ↦ decodeRoughWalkNat M R w k μ +
        ((((w.2 ⟨k, hk⟩ μ : ℕ) : ℤ) - 1 : ℤ) : ZMod (cube4 M μ))
    else
      decodeRoughWalkNat M R w k

/-- Decoded `i`-th site (`i : Fin (R + 1)`) of `w : RoughWalkCode R`. -/
def decodeRoughWalk (M R : ℕ) (w : RoughWalkCode R) (i : Fin (R + 1)) : Site4D (cube4 M) :=
  decodeRoughWalkNat M R w i.1

/-- Monochromatic plaquette set extracted from `t : RoughCubeTuple R` in chessboard class
    `(t.2.1.1.2, t.2.2.1) : PlaqClass24`. -/
def roughCubeBadPlaqs (M R : ℕ) [NeZero M] (t : RoughCubeTuple R) :
    Finset (Plaquette4D (cube4 M)) :=
  (Finset.univ.filter fun i : Fin (R + 1) ↦
    t.2.2.2 i = true ∧
      plaqTransverseClass (cubeShiftSite (decodeRoughWalk M R t.1 i) t.2.1.1.1, t.2.1.1.2) =
        (t.2.1.1.2, t.2.2.1)).image
    fun i ↦ (cubeShiftSite (decodeRoughWalk M R t.1 i) t.2.1.1.1, t.2.1.1.2)

/-- Valid rough-cube bad tuples with at least `R / 96 + 1` monochromatic plaquettes. -/
def validRoughCubeTuples (M R : ℕ) [NeZero M] : Finset (RoughCubeTuple R) :=
  Finset.univ.filter fun t : RoughCubeTuple R ↦ R / 96 + 1 ≤ (roughCubeBadPlaqs M R t).card

private lemma card_roughCubeTuple (R : ℕ) :
    Fintype.card (RoughCubeTuple R) = (2 * R + 1) ^ 4 * 81 ^ R * 96 * 2 ^ (R + 1) := by
  have hwalk : Fintype.card (RoughWalkCode R) = (2 * R + 1) ^ 4 * 81 ^ R := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    have h81 : (3 : ℕ) ^ 4 = 81 := by decide
    rw [h81]
  have hpar : Fintype.card (Fin 2 × Fin 2) = 4 := by decide
  rw [Fintype.card_prod, hwalk, Fintype.card_prod, card_cubeFace4D, Fintype.card_prod, hpar,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  ring

private lemma exists_ballCode_rsgt {M R : ℕ} [NeZero M] {u : ZMod M}
    (hu : torusCoordDist M 0 u ≤ R) :
    ∃ c : Fin (2 * R + 1), (((c : ℕ) : ℤ) - (R : ℤ) : ZMod M) = u := by
  unfold torusCoordDist at hu
  rw [zero_sub, sub_zero] at hu
  rcases min_le_iff.mp hu with hneg | hpos
  · refine ⟨⟨R - (-u).val, by omega⟩, ?_⟩
    have hsub : (((R - (-u).val : ℕ) : ℤ) - (R : ℤ)) = -(((-u).val : ℕ) : ℤ) := by omega
    dsimp only
    rw [← Int.cast_sub, hsub, Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val, neg_neg]
  · refine ⟨⟨R + u.val, by omega⟩, ?_⟩
    have hadd : (((R + u.val : ℕ) : ℤ) - (R : ℤ)) = ((u.val : ℕ) : ℤ) := by omega
    dsimp only
    rw [← Int.cast_sub, hadd, Int.cast_natCast, ZMod.natCast_zmod_val]

private lemma exists_stepCode_rsgt {M : ℕ} [NeZero M] {u v : ZMod M}
    (huv : torusCoordDist M u v ≤ 1) :
    ∃ δ : Fin 3, u + ((((δ : ℕ) : ℤ) - 1 : ℤ) : ZMod M) = v := by
  unfold torusCoordDist at huv
  rcases min_le_iff.mp huv with h1 | h2
  · refine ⟨⟨1 - (u - v).val, by omega⟩, ?_⟩
    have hsub : (((1 - (u - v).val : ℕ) : ℤ) - 1) = -(((u - v).val : ℕ) : ℤ) := by omega
    rw [hsub, Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val]; ring
  · refine ⟨⟨1 + (v - u).val, by omega⟩, ?_⟩
    have hadd : (((1 + (v - u).val : ℕ) : ℤ) - 1) = (((v - u).val : ℕ) : ℤ) := by omega
    rw [hadd, Int.cast_natCast, ZMod.natCast_zmod_val]; ring

private lemma exists_roughWalkCode_of_prefix {M R : ℕ} [NeZero M]
    (p : List (Site4D (cube4 M))) (hlen : p.length = R + 1)
    (hpath : IsLInfPath4D M p)
    (hhd : torusInfDist M 0 (p[0]'(by omega)) ≤ R) :
    ∃ w : RoughWalkCode R, ∀ i : Fin (R + 1), decodeRoughWalk M R w i = p[i.1]'(by omega) := by
  have hcoord0 : ∀ μ : Fin 4, ∃ c : Fin (2 * R + 1),
      (((c : ℕ) : ℤ) - (R : ℤ) : ZMod (cube4 M μ)) = (p[0]'(by omega)) μ := fun μ ↦ by
    refine exists_ballCode_rsgt (M := M) ?_
    exact (Finset.le_sup (f := fun ν : Fin 4 ↦ torusCoordDist M (0 : ZMod M)
      ((p[0]'(by omega)) ν)) (Finset.mem_univ μ)).trans hhd
  choose c0 hc0 using hcoord0
  have hstep : ∀ (k : Fin R) (μ : Fin 4), ∃ δ : Fin 3,
      (p[k.1]'(by omega)) μ + ((((δ : ℕ) : ℤ) - 1 : ℤ) : ZMod (cube4 M μ)) =
        (p[k.1 + 1]'(by omega)) μ := fun k μ ↦ by
    refine exists_stepCode_rsgt (M := M) ?_
    have hp := hpath k.1 (by omega)
    exact (Finset.le_sup (f := fun ν : Fin 4 ↦ torusCoordDist M
      ((p[k.1]'(by omega)) ν) ((p[k.1 + 1]'(by omega)) ν)) (Finset.mem_univ μ)).trans hp
  choose step hstep_eq using hstep
  refine ⟨(c0, step), fun i ↦ ?_⟩
  have hind : ∀ (k : ℕ) (hk : k < R + 1),
      decodeRoughWalkNat M R (c0, step) k = p[k]'(by omega) := by
    intro k
    induction k with
    | zero =>
      intro _; ext μ; exact hc0 μ
    | succ k ih =>
      intro hk
      have hkR : k < R := by omega
      simp only [decodeRoughWalkNat, hkR, ↓reduceDIte]
      ext μ; rw [ih (by omega)]; exact hstep_eq ⟨k, hkR⟩ μ
  exact hind i.1 i.2

/-- **`RSGT2` (`exists_roughCubeBadTuple_of_not_mem_cubeSpanGoodEvent4D`).**
    Every `U ∈ (cubeSpanGoodEvent4D F.wilsonPlaq δ₀ M 0 R)ᶜ` has some `t ∈ validRoughCubeTuples M R`
    (`R / 96 + 1 ≤ card`) all of whose plaquettes lie in one chessboard class and have character
    deficit `≥ δ₀ * d`. -/
theorem exists_roughCubeBadTuple_of_not_mem_cubeSpanGoodEvent4D
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (δ₀ : ℝ) {M R : ℕ} [NeZero M]
    {U : Link4D (cube4 M) → G} (hU : U ∈ (cubeSpanGoodEvent4D F.wilsonPlaq δ₀ M 0 R)ᶜ) :
    ∃ t ∈ validRoughCubeTuples M R,
      ∀ q ∈ roughCubeBadPlaqs M R t,
        δ₀ * (d : ℝ) ≤ (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U q) := by
  classical
  rw [Set.mem_compl_iff, cubeSpanGoodEvent4D, Set.mem_ofPred, not_not] at hU
  obtain ⟨γ₀, hγ₀⟩ := hU
  obtain ⟨γ, hnd, hne, hpath, hmem, hhd, hlast⟩ :=
    exists_nodup_spanningRoughCubePath F.wilsonPlaq δ₀ hγ₀
  have hlen_pos : 0 < γ.length := List.length_pos_iff.mpr hne
  have hdist : ∀ (k : ℕ) (hk : k < γ.length),
      torusInfDist M 0 (γ[k]'hk) ≤ torusInfDist M 0 (γ[0]'hlen_pos) + k := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have htri := torusInfDist_triangle (M := M) 0 (γ[k]'(by omega)) (γ[k + 1]'hk)
      have hst := hpath k hk
      have hprev := ih (by omega)
      omega
  have hlen_ge : R + 1 ≤ γ.length := by
    have hL := hdist (γ.length - 1) (by omega)
    have h0 : γ[0]'hlen_pos = γ.head hne := (List.head_eq_getElem_zero hne).symm
    have h1 : γ[γ.length - 1]'(by omega) = γ.getLast hne := (List.getLast_eq_getElem hne).symm
    rw [h0, h1, hhd, hlast] at hL
    omega
  set p : List (Site4D (cube4 M)) := γ.take (R + 1)
  have hp_len : p.length = R + 1 := by
    dsimp only [p]; rw [List.length_take, Nat.min_eq_left hlen_ge]
  have hp_nd : p.Nodup := hnd.take
  have hp_path : IsLInfPath4D M p := fun i hi ↦ by
    have hi_lt : i + 1 < γ.length := by omega
    have e1 : p[i]'(Nat.lt_of_succ_lt hi) = γ[i]'(by omega) := List.getElem_take
    have e2 : p[i + 1]'hi = γ[i + 1]'hi_lt := List.getElem_take
    rw [e1, e2]; exact hpath i hi_lt
  have hp_hd : torusInfDist M 0 (p[0]'(by omega)) ≤ R := by
    have e0 : p[0]'(by omega) = γ.head hne := by
      rw [List.head_eq_getElem_zero]; exact List.getElem_take
    rw [e0, hhd]
  obtain ⟨w, hw⟩ := exists_roughWalkCode_of_prefix p hp_len hp_path hp_hd
  have hface_i : ∀ i : Fin (R + 1), ∃ f : CubeFace4D,
      δ₀ * (d : ℝ) ≤
        (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U
          (cubeShiftSite (decodeRoughWalk M R w i) f.1.1, f.1.2)) := fun i ↦ by
    have hmem_p : decodeRoughWalk M R w i ∈ γ := by
      rw [hw i]
      exact List.mem_of_mem_take (List.getElem_mem (by omega : i.1 < p.length))
    exact exists_roughCubeFace_of_isRoughCube4D F (hmem _ hmem_p).1
  choose f_of hf_of using hface_i
  let pair_of : Fin (R + 1) → CubeFace4D × (Fin 2 × Fin 2) := fun i ↦
    (f_of i,
      (plaqTransverseClass (cubeShiftSite (decodeRoughWalk M R w i) (f_of i).1.1, (f_of i).1.2)).2)
  have hcard_pair : Fintype.card (CubeFace4D × (Fin 2 × Fin 2)) = 96 := by
    rw [Fintype.card_prod, card_cubeFace4D]
    have h4 : Fintype.card (Fin 2 × Fin 2) = 4 := by decide
    rw [h4]
  have hex_pair : ∃ fp₀ : CubeFace4D × (Fin 2 × Fin 2),
      R / 96 + 1 ≤ (Finset.univ.filter fun i : Fin (R + 1) ↦ pair_of i = fp₀).card := by
    by_contra hall
    push Not at hall
    have hsum_eq : ∑ fp : CubeFace4D × (Fin 2 × Fin 2),
        (Finset.univ.filter fun i : Fin (R + 1) ↦ pair_of i = fp).card = R + 1 := by
      have h := Finset.sum_card_fiberwise_eq_card_filter
        (s := (Finset.univ : Finset (Fin (R + 1))))
        (t := (Finset.univ : Finset (CubeFace4D × (Fin 2 × Fin 2)))) (g := pair_of)
      simp only [Finset.mem_univ, Finset.filter_true, Finset.card_univ, Fintype.card_fin] at h
      exact h
    have hsum_le : ∑ fp : CubeFace4D × (Fin 2 × Fin 2),
        (Finset.univ.filter fun i : Fin (R + 1) ↦ pair_of i = fp).card ≤
        ∑ _fp : CubeFace4D × (Fin 2 × Fin 2), (R / 96) :=
      Finset.sum_le_sum fun fp _ ↦ Nat.le_of_lt_succ (hall fp)
    rw [hsum_eq, Finset.sum_const, Finset.card_univ, hcard_pair, smul_eq_mul] at hsum_le
    omega
  obtain ⟨⟨f₀, par₀⟩, hfp₀⟩ := hex_pair
  let S_i : Finset (Fin (R + 1)) :=
    Finset.univ.filter fun i : Fin (R + 1) ↦ pair_of i = (f₀, par₀)
  let mask : Fin (R + 1) → Bool := fun i ↦ decide (i ∈ S_i)
  let t : RoughCubeTuple R := (w, f₀, par₀, mask)
  have hf_eq : ∀ i ∈ S_i, f_of i = f₀ := fun i hi ↦
    congrArg Prod.fst (Finset.mem_filter.mp hi).2
  have hsub_idx : S_i ⊆ Finset.univ.filter fun i : Fin (R + 1) ↦
      t.2.2.2 i = true ∧
        plaqTransverseClass (cubeShiftSite (decodeRoughWalk M R t.1 i) t.2.1.1.1, t.2.1.1.2) =
          (t.2.1.1.2, t.2.2.1) := by
    intro i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [t, mask, hi], ?_⟩
    have hfp : pair_of i = (f₀, par₀) := (Finset.mem_filter.mp hi).2
    have hfi : f_of i = f₀ := hf_eq i hi
    have hpar : (plaqTransverseClass
        (cubeShiftSite (decodeRoughWalk M R w i) f₀.1.1, f₀.1.2)).2 = par₀ := by
      have h2 := congrArg Prod.snd hfp
      dsimp only [pair_of] at h2
      rwa [hfi] at h2
    have hfst : (plaqTransverseClass
        (cubeShiftSite (decodeRoughWalk M R w i) f₀.1.1, f₀.1.2)).1 = f₀.1.2 := rfl
    exact Prod.ext hfst hpar
  have hinj_plaq : Set.InjOn
      (fun i : Fin (R + 1) ↦ (cubeShiftSite (decodeRoughWalk M R w i) f₀.1.1, f₀.1.2))
      (S_i : Set _) := by
    intro a _ b _ hab
    have hsite : decodeRoughWalk M R w a = decodeRoughWalk M R w b :=
      cubeShiftSite_injective f₀.1.1 (congrArg Prod.fst hab)
    rw [hw a, hw b] at hsite
    have hpw := List.pairwise_iff_getElem.mp hp_nd
    rcases lt_trichotomy a.1 b.1 with hlt | heq | hgt
    · exact absurd hsite (hpw a.1 b.1 (by omega) (by omega) hlt)
    · exact Fin.ext heq
    · exact absurd hsite.symm (hpw b.1 a.1 (by omega) (by omega) hgt)
  have hcard_ge : R / 96 + 1 ≤ (roughCubeBadPlaqs M R t).card := by
    have himg_sub : S_i.image
        (fun i : Fin (R + 1) ↦ (cubeShiftSite (decodeRoughWalk M R w i) f₀.1.1, f₀.1.2)) ⊆
        roughCubeBadPlaqs M R t := Finset.image_subset_image hsub_idx
    calc R / 96 + 1 ≤ S_i.card := hfp₀
      _ = (S_i.image (fun i : Fin (R + 1) ↦
            (cubeShiftSite (decodeRoughWalk M R w i) f₀.1.1, f₀.1.2))).card :=
          (Finset.card_image_of_injOn hinj_plaq).symm
      _ ≤ (roughCubeBadPlaqs M R t).card := Finset.card_le_card himg_sub
  refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard_ge⟩, fun q hq ↦ ?_⟩
  obtain ⟨i, hi_filt, rfl⟩ := Finset.mem_image.mp hq
  have hi_mem : i ∈ S_i := by simpa [t, mask] using (Finset.mem_filter.mp hi_filt).2.1
  dsimp only [t]
  rw [← hf_eq i hi_mem]
  exact hf_of i

/-! ## Section 3 (`RSGT3`): All-20-Families Exponential Tail & `SDSM3` `hlf_span` Weld -/

/-- **`RSGT3a` (`cubeSpanGoodEvent4D_compl_expect_le_evenBox`).**
    Volume-free exponential tail bound for `(cubeSpanGoodEvent4D F.wilsonPlaq δ₀ M z R)ᶜ` at
    **every** center `z : Site4D (cube4 M)` on **every** even torus `M = 2 * n` (`1 ≤ R`) across
    **all 20 compact simple Lie families** (`FaithfulGaugeCarrier G d`, `0` `(UNB)` premise!). -/
theorem cubeSpanGoodEvent4D_compl_expect_le_evenBox
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) :
    ∃ C_rate : ℝ, 0 < C_rate ∧
      ∀ {M n R : ℕ} [NeZero M], M = 2 * n → 1 ≤ R →
      ∀ (z : Site4D (cube4 M)) {β δ₀ : ℝ}, 1 ≤ β →
        C_rate * β ^ (8 * Module.finrank ℝ F.lieAlg) * Real.exp (-(β * (δ₀ * (d : ℝ)))) ≤
          ((200 * Real.exp kappaBanachUV)⁻¹) ^ 96 →
        ymExpect4D G F.wilsonPlaq β (cube4 M)
            ((cubeSpanGoodEvent4D F.wilsonPlaq δ₀ M z R)ᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
          (192 * 81 * (4 / Real.log (100 / 81)) ^ 4) *
            Real.exp (-(kappaBanachUV * (R : ℝ))) := by
  obtain ⟨C_rate, hC_pos, hmulti⟩ :=
    (faithfulGaugeCarrier_multiPlaq_exp_deficit_le_evenBox F).1
  refine ⟨C_rate, hC_pos, fun {M n R} _ hM hR1 z {β δ₀} hβ hthresh ↦ ?_⟩
  have hβ_pos : 0 < β := by linarith
  have hs_cont : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  -- Reduce arbitrary center `z` to `0` by translation invariance `shiftConfig (-z)`!
  have hmeas_0 : MeasurableSet (cubeSpanGoodEvent4D F.wilsonPlaq δ₀ M 0 R)ᶜ :=
    (cubeSpanGoodEvent4D_open_meas_shift hs_cont δ₀ 0 R).2.1.compl
  have hshift_eq : ymExpect4D G F.wilsonPlaq β (cube4 M)
        ((cubeSpanGoodEvent4D F.wilsonPlaq δ₀ M z R)ᶜ.indicator fun _ ↦ (1 : ℝ)) =
      ymExpect4D G F.wilsonPlaq β (cube4 M)
        ((cubeSpanGoodEvent4D F.wilsonPlaq δ₀ M 0 R)ᶜ.indicator fun _ ↦ (1 : ℝ)) := by
    rw [← ymExpect4D_shiftConfig (G := G) (N := cube4 M) F.wilsonPlaq β z]
    refine congrArg (ymExpect4D G F.wilsonPlaq β (cube4 M)) (funext fun U ↦ ?_)
    have hiff := (cubeSpanGoodEvent4D_open_meas_shift hs_cont δ₀ 0 R).2.2 z U
    rw [zero_add] at hiff
    by_cases hU : U ∈ cubeSpanGoodEvent4D F.wilsonPlaq δ₀ M 0 R
    · have hz : shiftConfig z U ∈ cubeSpanGoodEvent4D F.wilsonPlaq δ₀ M z R := hiff.mpr hU
      have hnz : shiftConfig z U ∉ (cubeSpanGoodEvent4D F.wilsonPlaq δ₀ M z R)ᶜ :=
        Set.notMem_compl_iff.mpr hz
      have hn0 : U ∉ (cubeSpanGoodEvent4D F.wilsonPlaq δ₀ M 0 R)ᶜ :=
        Set.notMem_compl_iff.mpr hU
      rw [Set.indicator_of_notMem hnz, Set.indicator_of_notMem hn0]
    · have hz : shiftConfig z U ∈ (cubeSpanGoodEvent4D F.wilsonPlaq δ₀ M z R)ᶜ :=
        Set.mem_compl (fun hm ↦ hU (hiff.mp hm))
      have h0 : U ∈ (cubeSpanGoodEvent4D F.wilsonPlaq δ₀ M 0 R)ᶜ := Set.mem_compl hU
      rw [Set.indicator_of_mem hz, Set.indicator_of_mem h0]
  rw [hshift_eq]
  set ε₀ : ℝ := δ₀ * (d : ℝ)
  let major : (Link4D (cube4 M) → G) → ℝ := fun U ↦
    ∑ t ∈ validRoughCubeTuples M R,
      Real.exp (-(β * ε₀ * ((roughCubeBadPlaqs M R t).card : ℝ))) *
        ∏ q ∈ roughCubeBadPlaqs M R t,
          Real.exp (β * ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U q)))
  have hmaj_cont : Continuous major :=
    continuous_finsetSum _ fun t _ ↦ continuous_const.mul
      (continuous_finsetProd _ fun q _ ↦ Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub
          (hs_cont.comp (continuous_plaquetteHolonomy4D G q)))))
  have hpt : ∀ U : Link4D (cube4 M) → G,
      (cubeSpanGoodEvent4D F.wilsonPlaq δ₀ M 0 R)ᶜ.indicator (fun _ ↦ (1 : ℝ)) U ≤ major U :=
    fun U ↦ by
      by_cases hU : U ∈ (cubeSpanGoodEvent4D F.wilsonPlaq δ₀ M 0 R)ᶜ
      · rw [Set.indicator_of_mem hU]
        obtain ⟨t, ht_mem, ht_rough⟩ :=
          exists_roughCubeBadTuple_of_not_mem_cubeSpanGoodEvent4D F δ₀ hU
        have hterm_ge1 : (1 : ℝ) ≤
            Real.exp (-(β * ε₀ * ((roughCubeBadPlaqs M R t).card : ℝ))) *
              ∏ q ∈ roughCubeBadPlaqs M R t,
                Real.exp (β * ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U q))) := by
          rw [← Real.exp_sum, ← Real.exp_add]
          refine Real.one_le_exp ?_
          have hsum_ge : β * ε₀ * ((roughCubeBadPlaqs M R t).card : ℝ) ≤
              ∑ q ∈ roughCubeBadPlaqs M R t,
                β * ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U q)) := by
            calc β * ε₀ * ((roughCubeBadPlaqs M R t).card : ℝ)
                = ∑ _q ∈ roughCubeBadPlaqs M R t, (β * ε₀) := by
                  rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
              _ ≤ ∑ q ∈ roughCubeBadPlaqs M R t,
                    β * ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U q)) :=
                  Finset.sum_le_sum fun q hq ↦ mul_le_mul_of_nonneg_left (ht_rough q hq) hβ_pos.le
          linarith
        change (1 : ℝ) ≤ ∑ x ∈ validRoughCubeTuples M R,
          Real.exp (-(β * ε₀ * ((roughCubeBadPlaqs M R x).card : ℝ))) *
            ∏ q ∈ roughCubeBadPlaqs M R x,
              Real.exp (β * ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U q)))
        exact hterm_ge1.trans (Finset.single_le_sum
          (f := fun x ↦ Real.exp (-(β * ε₀ * ((roughCubeBadPlaqs M R x).card : ℝ))) *
            ∏ q ∈ roughCubeBadPlaqs M R x,
              Real.exp (β * ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U q))))
          (fun _ _ ↦ mul_nonneg (Real.exp_pos _).le
            (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le))
          ht_mem)
      · rw [Set.indicator_of_notMem hU]
        exact Finset.sum_nonneg fun _ _ ↦
          mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
  have hB_cont := continuous_wilsonBoltzmann4D G (N := cube4 M) hs_cont β
  have hZ_pos := wilsonPartition4D_pos G hs_cont β (cube4 M)
  have hint_lhs : Integrable (fun U : Link4D (cube4 M) → G ↦
      wilsonBoltzmann4D F.wilsonPlaq β U *
        (cubeSpanGoodEvent4D F.wilsonPlaq δ₀ M 0 R)ᶜ.indicator (fun _ ↦ (1 : ℝ)) U)
      (linkHaar4D G (cube4 M)) := by
    have h1 : Integrable (fun U : Link4D (cube4 M) → G ↦
        wilsonBoltzmann4D F.wilsonPlaq β U) (linkHaar4D G (cube4 M)) :=
      hB_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    refine h1.mono'
      (hB_cont.aestronglyMeasurable.mul
        (measurable_const.indicator hmeas_0).aestronglyMeasurable)
      (Eventually.of_forall fun U ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (wilsonBoltzmann4D_pos _ β U)]
    by_cases hU : U ∈ (cubeSpanGoodEvent4D F.wilsonPlaq δ₀ M 0 R)ᶜ
    · rw [Set.indicator_of_mem hU, abs_one, mul_one]
    · rw [Set.indicator_of_notMem hU, abs_zero, mul_zero]; exact (wilsonBoltzmann4D_pos _ β U).le
  have hint_rhs : Integrable (fun U : Link4D (cube4 M) → G ↦
      wilsonBoltzmann4D F.wilsonPlaq β U * major U) (linkHaar4D G (cube4 M)) :=
    (hB_cont.mul hmaj_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hexp_le : ymExpect4D G F.wilsonPlaq β (cube4 M)
        ((cubeSpanGoodEvent4D F.wilsonPlaq δ₀ M 0 R)ᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
      ymExpect4D G F.wilsonPlaq β (cube4 M) major := by
    unfold ymExpect4D
    refine div_le_div_of_nonneg_right ?_ hZ_pos.le
    exact integral_mono hint_lhs hint_rhs fun U ↦
      mul_le_mul_of_nonneg_left (hpt U) (wilsonBoltzmann4D_pos _ β U).le
  have hmaj_sum : ymExpect4D G F.wilsonPlaq β (cube4 M) major =
      ∑ t ∈ validRoughCubeTuples M R,
        Real.exp (-(β * ε₀ * ((roughCubeBadPlaqs M R t).card : ℝ))) *
          ymExpect4D G F.wilsonPlaq β (cube4 M) (fun U ↦
            ∏ q ∈ roughCubeBadPlaqs M R t,
              Real.exp (β * ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U q)))) := by
    unfold ymExpect4D; dsimp only [major]
    have hterm_int : ∀ t ∈ validRoughCubeTuples M R, Integrable (fun U : Link4D (cube4 M) → G ↦
        wilsonBoltzmann4D F.wilsonPlaq β U *
          (Real.exp (-(β * ε₀ * ((roughCubeBadPlaqs M R t).card : ℝ))) *
            ∏ q ∈ roughCubeBadPlaqs M R t,
              Real.exp (β * ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U q)))))
        (linkHaar4D G (cube4 M)) := fun t _ ↦
      (hB_cont.mul (continuous_const.mul (continuous_finsetProd _ fun q _ ↦
        Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub
          (hs_cont.comp (continuous_plaquetteHolonomy4D G q))))))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    simp_rw [Finset.mul_sum]
    rw [MeasureTheory.integral_finsetSum (validRoughCubeTuples M R) hterm_int, Finset.sum_div]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hassoc : (fun U : Link4D (cube4 M) → G ↦
          wilsonBoltzmann4D F.wilsonPlaq β U *
            (Real.exp (-(β * ε₀ * ((roughCubeBadPlaqs M R t).card : ℝ))) *
              ∏ q ∈ roughCubeBadPlaqs M R t,
                Real.exp (β * ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U q))))) =
        fun U ↦ Real.exp (-(β * ε₀ * ((roughCubeBadPlaqs M R t).card : ℝ))) *
          (wilsonBoltzmann4D F.wilsonPlaq β U *
            ∏ q ∈ roughCubeBadPlaqs M R t,
              Real.exp (β * ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U q)))) := by
      funext U; ring
    rw [hassoc, integral_const_mul, mul_div_assoc]
  set q_rate : ℝ := C_rate * β ^ (8 * Module.finrank ℝ F.lieAlg) * Real.exp (-(β * ε₀))
  have hq_nn : 0 ≤ q_rate := by dsimp only [q_rate]; positivity
  set u : ℝ := (200 * Real.exp kappaBanachUV)⁻¹
  have hκ_pos : 0 < kappaBanachUV := by
    unfold kappaBanachUV kappaInf
    have hs3 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    have hlog : 0 < Real.log (2 + Real.sqrt 3) := Real.log_pos (by linarith)
    linarith
  have hu_pos : 0 < u := inv_pos.mpr (mul_pos (by norm_num) (Real.exp_pos _))
  have hu_le1 : u ≤ 1 := by
    dsimp only [u]
    have he : 1 ≤ Real.exp kappaBanachUV := Real.one_le_exp hκ_pos.le
    exact inv_le_one_of_one_le₀ (by linarith)
  have hterm_le : ∀ t ∈ validRoughCubeTuples M R,
      Real.exp (-(β * ε₀ * ((roughCubeBadPlaqs M R t).card : ℝ))) *
        ymExpect4D G F.wilsonPlaq β (cube4 M) (fun U ↦
          ∏ q ∈ roughCubeBadPlaqs M R t,
            Real.exp (β * ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U q)))) ≤ u ^ R := by
    intro t ht
    have hcard_ge : R / 96 + 1 ≤ (roughCubeBadPlaqs M R t).card := (Finset.mem_filter.mp ht).2
    have hcls_t : ∀ q ∈ roughCubeBadPlaqs M R t,
        plaqTransverseClass q = (t.2.1.1.2, t.2.2.1) := fun q hq ↦ by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
      exact (Finset.mem_filter.mp hi).2.2
    have hmom := hmulti (fun _ ↦ n) (fun _ ↦ hM) hβ hβ_pos.le le_rfl
      (t.2.1.1.2, t.2.2.1) (roughCubeBadPlaqs M R t) hcls_t
    have hexp_pow : Real.exp (-(β * ε₀ * ((roughCubeBadPlaqs M R t).card : ℝ))) =
        Real.exp (-(β * ε₀)) ^ (roughCubeBadPlaqs M R t).card := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hmul_le : Real.exp (-(β * ε₀ * ((roughCubeBadPlaqs M R t).card : ℝ))) *
        ymExpect4D G F.wilsonPlaq β (cube4 M) (fun U ↦
          ∏ q ∈ roughCubeBadPlaqs M R t,
            Real.exp (β * ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U q)))) ≤
        q_rate ^ (roughCubeBadPlaqs M R t).card := by
      calc _ ≤ Real.exp (-(β * ε₀ * ((roughCubeBadPlaqs M R t).card : ℝ))) *
              (C_rate * β ^ (8 * Module.finrank ℝ F.lieAlg)) ^
                (roughCubeBadPlaqs M R t).card :=
            mul_le_mul_of_nonneg_left hmom (Real.exp_pos _).le
        _ = (C_rate * β ^ (8 * Module.finrank ℝ F.lieAlg) * Real.exp (-(β * ε₀))) ^
              (roughCubeBadPlaqs M R t).card := by rw [hexp_pow, ← mul_pow, mul_comm]
    have hq_le1 : q_rate ≤ 1 := hthresh.trans (pow_le_one₀ hu_pos.le hu_le1)
    have hpow_step : q_rate ^ (roughCubeBadPlaqs M R t).card ≤ u ^ R := by
      calc q_rate ^ (roughCubeBadPlaqs M R t).card
          ≤ q_rate ^ (R / 96 + 1) := pow_le_pow_of_le_one hq_nn hq_le1 hcard_ge
        _ ≤ (u ^ 96) ^ (R / 96 + 1) := pow_le_pow_left₀ hq_nn hthresh _
        _ = u ^ (96 * (R / 96 + 1)) := by rw [← pow_mul]
        _ ≤ u ^ R := pow_le_pow_of_le_one hu_pos.le hu_le1 (by omega)
    exact hmul_le.trans hpow_step
  have hsum_bound : ymExpect4D G F.wilsonPlaq β (cube4 M) major ≤
      ((validRoughCubeTuples M R).card : ℝ) * u ^ R := by
    rw [hmaj_sum]
    calc _ ≤ ∑ _t ∈ validRoughCubeTuples M R, u ^ R := Finset.sum_le_sum hterm_le
      _ = ((validRoughCubeTuples M R).card : ℝ) * u ^ R := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcard_le : ((validRoughCubeTuples M R).card : ℝ) ≤
      192 * ((2 * (R : ℝ) + 1) ^ 4) * (162 : ℝ) ^ R := by
    have hnat : (validRoughCubeTuples M R).card ≤ (2 * R + 1) ^ 4 * 81 ^ R * 96 * 2 ^ (R + 1) :=
      (Finset.card_le_univ _).trans_eq (card_roughCubeTuple R)
    have hcast : ((validRoughCubeTuples M R).card : ℝ) ≤
        (((2 * R + 1) ^ 4 * 81 ^ R * 96 * 2 ^ (R + 1) : ℕ) : ℝ) := Nat.cast_le.mpr hnat
    refine hcast.trans_eq ?_
    push_cast; rw [pow_succ]
    have h162 : (81 : ℝ) ^ R * (2 : ℝ) ^ R = (162 : ℝ) ^ R := by rw [← mul_pow]; norm_num
    calc ((2 * (R : ℝ) + 1) ^ 4 * 81 ^ R * 96 * (2 ^ R * 2))
        = 192 * (2 * (R : ℝ) + 1) ^ 4 * (81 ^ R * 2 ^ R) := by ring
      _ = 192 * (2 * (R : ℝ) + 1) ^ 4 * 162 ^ R := by rw [h162]
  have hR_ge1 : (1 : ℝ) ≤ (R : ℝ) := Nat.one_le_cast.mpr hR1
  have hpoly_le : (2 * (R : ℝ) + 1) ^ 4 ≤ 81 * (R : ℝ) ^ 4 :=
    (pow_le_pow_left₀ (by linarith) (by linarith : 2 * (R : ℝ) + 1 ≤ 3 * (R : ℝ)) 4).trans_eq
      (by ring)
  have hgeo_eq : (162 : ℝ) ^ R * u ^ R =
      Real.exp (-(Real.log (100 / 81) * (R : ℝ))) * Real.exp (-(kappaBanachUV * (R : ℝ))) := by
    dsimp only [u]
    rw [mul_inv, mul_pow, ← mul_assoc, ← mul_pow, ← Real.exp_neg, ← Real.exp_nat_mul]
    have hratio : (162 : ℝ) * (200 : ℝ)⁻¹ = (81 / 100 : ℝ) := by norm_num
    rw [hratio]
    have h81_eq : (81 / 100 : ℝ) = Real.exp (-Real.log (100 / 81)) := by
      rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 100 / 81)]; norm_num
    rw [h81_eq, ← Real.exp_nat_mul]
    congr 1 <;> [congr 1; congr 1] <;> ring
  have hlog_pos : 0 < Real.log (100 / 81) := Real.log_pos (by norm_num)
  have hR4_exp : (R : ℝ) ^ 4 * Real.exp (-(Real.log (100 / 81) * (R : ℝ))) ≤
      (4 / Real.log (100 / 81)) ^ 4 := by
    simpa only [neg_mul, Nat.cast_ofNat] using pow_mul_exp_neg_le hlog_pos (Nat.cast_nonneg R) 4
  calc ymExpect4D G F.wilsonPlaq β (cube4 M)
          ((cubeSpanGoodEvent4D F.wilsonPlaq δ₀ M 0 R)ᶜ.indicator fun _ ↦ (1 : ℝ))
      ≤ ymExpect4D G F.wilsonPlaq β (cube4 M) major := hexp_le
    _ ≤ ((validRoughCubeTuples M R).card : ℝ) * u ^ R := hsum_bound
    _ ≤ (192 * ((2 * (R : ℝ) + 1) ^ 4) * (162 : ℝ) ^ R) * u ^ R :=
        mul_le_mul_of_nonneg_right hcard_le (pow_nonneg hu_pos.le R)
    _ = 192 * (2 * (R : ℝ) + 1) ^ 4 * ((162 : ℝ) ^ R * u ^ R) := by ring
    _ ≤ 192 * (81 * (R : ℝ) ^ 4) * ((162 : ℝ) ^ R * u ^ R) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpoly_le (by norm_num))
          (mul_nonneg (pow_nonneg (by norm_num) R) (pow_nonneg hu_pos.le R))
    _ = 192 * 81 * ((R : ℝ) ^ 4 * Real.exp (-(Real.log (100 / 81) * (R : ℝ)))) *
          Real.exp (-(kappaBanachUV * (R : ℝ))) := by rw [hgeo_eq]; ring
    _ ≤ 192 * 81 * (4 / Real.log (100 / 81)) ^ 4 * Real.exp (-(kappaBanachUV * (R : ℝ))) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hR4_exp (by norm_num))
          (Real.exp_pos _).le

/-- **`RSGT3b` (`cubeSpanGoodEvent4D_hlf_discharge_of_tendsto_atTop`).**
    **Unconditional All-20-Families Rough-Cube Tail Discharge (`0` `(UNB)` Premise!):**
    along every `Tendsto β_sc atTop atTop`, for every `0 < δ₀`, even torus `M = 2 * n`, `1 ≤ R`,
    and center `z`, the complement expectation of `cubeSpanGoodEvent4D` decays as
    `192 * 81 * (4 / log(100 / 81))^4 * exp(-(kappaBanachUV * R))`. -/
theorem cubeSpanGoodEvent4D_hlf_discharge_of_tendsto_atTop
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    {β_sc : ℕ → ℝ} (hβ_top : Tendsto β_sc atTop atTop) :
    ∀ᶠ m : ℕ in atTop, ∀ (M n R : ℕ) [NeZero M], M = 2 * n → 1 ≤ R →
      ∀ z : Site4D (cube4 M),
        ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 M)
            ((cubeSpanGoodEvent4D F.wilsonPlaq δ₀ M z R)ᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
          (192 * 81 * (4 / Real.log (100 / 81)) ^ 4) *
            Real.exp (-(kappaBanachUV * (R : ℝ))) := by
  obtain ⟨C_rate, hC_pos, hbound⟩ := cubeSpanGoodEvent4D_compl_expect_le_evenBox F
  set p : ℕ := 8 * Module.finrank ℝ F.lieAlg
  set ε₀ : ℝ := δ₀ * (d : ℝ)
  have hd_pos : (0 : ℝ) < (d : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) F.two_le_dim)
  have hε₀ : 0 < ε₀ := mul_pos hδ₀ hd_pos
  set τ : ℝ := ((200 * Real.exp kappaBanachUV)⁻¹) ^ 96
  have hτ_pos : 0 < τ := pow_pos (inv_pos.mpr (mul_pos (by norm_num) (Real.exp_pos _))) 96
  have hhalf_pos : 0 < ε₀ / 2 := half_pos hε₀
  have hzero : Tendsto (fun m : ℕ ↦
      C_rate * (β_sc m) ^ p * Real.exp (-(β_sc m * ε₀))) atTop (𝓝 0) := by
    have hexp0 : Tendsto (fun m : ℕ ↦ Real.exp (-(ε₀ / 2) * β_sc m)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hhalf_pos) hβ_top)
    set K_p : ℝ := C_rate * ((p : ℝ) / (ε₀ / 2)) ^ p
    have hmul0 : Tendsto (fun m : ℕ ↦ K_p * Real.exp (-(ε₀ / 2) * β_sc m)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hexp0.const_mul K_p
    refine squeeze_zero' ?_ ?_ hmul0
    · filter_upwards [hβ_top.eventually_ge_atTop (0 : ℝ)] with m hm
      exact mul_nonneg (mul_nonneg hC_pos.le (pow_nonneg hm p)) (Real.exp_pos _).le
    · filter_upwards [hβ_top.eventually_ge_atTop (0 : ℝ)] with m hm
      have hsplit : Real.exp (-(β_sc m * ε₀)) =
          Real.exp (-(ε₀ / 2) * β_sc m) * Real.exp (-(ε₀ / 2) * β_sc m) := by
        rw [← Real.exp_add]; congr 1; ring
      have hpow := pow_mul_exp_neg_le hhalf_pos hm p
      rw [hsplit]
      calc C_rate * (β_sc m) ^ p *
              (Real.exp (-(ε₀ / 2) * β_sc m) * Real.exp (-(ε₀ / 2) * β_sc m))
          = C_rate * ((β_sc m) ^ p * Real.exp (-(ε₀ / 2) * β_sc m)) *
              Real.exp (-(ε₀ / 2) * β_sc m) := by ring
        _ ≤ C_rate * ((p : ℝ) / (ε₀ / 2)) ^ p * Real.exp (-(ε₀ / 2) * β_sc m) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpow hC_pos.le) (Real.exp_pos _).le
  filter_upwards [hβ_top.eventually_ge_atTop (1 : ℝ),
    hzero.eventually (Iic_mem_nhds hτ_pos)] with m hm1 hm_le M n R _ hM hR1 z
  exact hbound hM hR1 z hm1 hm_le

/-- **`RSGT1d` (`roughSpanGoodEvent_compl_subset_cubeSpanGoodEvent4D_compl`).**
    Unconditional event-complement inclusion (`§9BF.1`): every `U ∉ roughSpanGoodEvent s δ₀ M z R`
    (`1 ≤ R`) yields a reversed `ℓ∞`-nearest-neighbor chain of `δ₀`-rough 4-cubes in `[R, 2 * R]`
    from `torusInfDist M z = R` to `torusInfDist M z = 2 * R`. -/
theorem roughSpanGoodEvent_compl_subset_cubeSpanGoodEvent4D_compl
    {G : Type*} [Group G] (s : G → ℝ) (δ₀ : ℝ) {M R : ℕ} [NeZero M] (_hR : 1 ≤ R)
    (z : Site4D (cube4 M)) :
    (roughSpanGoodEvent s δ₀ M z R)ᶜ ⊆ (cubeSpanGoodEvent4D s δ₀ M z R)ᶜ := by
  classical
  intro U hU
  have hnot : ¬ (∀ x ∈ roughOuterReach s δ₀ M z R U, R < torusInfDist M z x) := hU
  push Not at hnot
  obtain ⟨x₀, hx₀_reach, hx₀_le⟩ := hnot
  obtain ⟨b, hb_2R, hb_mem, hrel₀⟩ := (Finset.mem_filter.mp hx₀_reach).2
  have hb_rough : isRoughCube4D s δ₀ b U := (Finset.mem_filter.mp hb_mem).2
  let stepRel : Site4D (cube4 M) → Site4D (cube4 M) → Prop := fun u v ↦
    (R ≤ torusInfDist M z u ∧ torusInfDist M z u ≤ 2 * R) ∧
    (R ≤ torusInfDist M z v ∧ torusInfDist M z v ≤ 2 * R) ∧
    isRoughCube4D s δ₀ u U ∧ isRoughCube4D s δ₀ v U ∧ torusInfDist M u v ≤ 1
  have hrel : Relation.ReflTransGen stepRel b x₀ :=
    @Relation.ReflTransGen.mono _ _ stepRel
      (fun u v huv ↦ by
        have hu_r : isRoughCube4D s δ₀ u U := (Finset.mem_filter.mp huv.2.2.1).2
        have hv_r : isRoughCube4D s δ₀ v U := (Finset.mem_filter.mp huv.2.2.2.1).2
        exact ⟨huv.1, huv.2.1, hu_r, hv_r, huv.2.2.2.2⟩) b x₀ hrel₀
  have hchain : ∀ {x : Site4D (cube4 M)}, Relation.ReflTransGen stepRel b x →
      ∃ γ : List (Site4D (cube4 M)), ∃ hne : γ ≠ [],
        IsLInfPath4D M γ ∧
        (∀ y ∈ γ, isRoughCube4D s δ₀ y U ∧
          R ≤ torusInfDist M z y ∧ torusInfDist M z y ≤ 2 * R) ∧
        γ.head hne = x ∧ γ.getLast hne = b := by
    intro x hx
    induction hx with
    | refl =>
      refine ⟨[b], List.cons_ne_nil b [], ?_, ?_, rfl, rfl⟩
      · intro i hi; simp at hi
      · intro y hy
        rw [List.mem_singleton.mp hy]
        exact ⟨hb_rough, by omega, by omega⟩
    | @tail c w _ hcw ih =>
      obtain ⟨γ_c, hne_c, hpath_c, hmem_c, hhd_c, hlast_c⟩ := ih
      refine ⟨w :: γ_c, List.cons_ne_nil w γ_c, ?_, ?_, rfl, ?_⟩
      · intro i hi
        rcases i with _ | j
        · have h0 : (w :: γ_c)[0]'(Nat.lt_of_succ_lt hi) = w := rfl
          have hlen_c : 0 < γ_c.length := List.length_pos_iff.mpr hne_c
          have h1 : (w :: γ_c)[1]'hi = c := by
            change γ_c[0]'hlen_c = c
            rw [← List.head_eq_getElem_zero hne_c, hhd_c]
          rw [h0, h1, torusInfDist_symm]
          exact hcw.2.2.2.2
        · exact hpath_c j (by simpa using hi)
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy_c
        · exact ⟨hcw.2.2.2.1, hcw.2.1.1, hcw.2.1.2⟩
        · exact hmem_c y hy_c
      · rw [List.getLast_cons hne_c, hlast_c]
  obtain ⟨γ, hne, hpath, hmem, hhd, hlast⟩ := hchain hrel
  have hx₀_ge : R ≤ torusInfDist M z x₀ := by
    have hx₀_in : x₀ ∈ γ := by rw [← hhd]; exact List.head_mem hne
    exact (hmem x₀ hx₀_in).2.1
  rw [Set.mem_compl_iff, cubeSpanGoodEvent4D, Set.mem_ofPred, not_not]
  refine ⟨γ, hne, hpath, hmem, ?_, ?_⟩
  · rw [hhd]; exact le_antisymm hx₀_le hx₀_ge
  · rw [hlast]; exact hb_2R

/-- **`RSGT3c` (`roughSpanGoodEvent_hlf_span_of_tendsto_atTop`).**
    **Unconditional All-20-Families `roughSpanGoodEvent` Tail Discharge (`0` `(UNB)` Premise!):**
    along every `Tendsto β_sc atTop atTop`, for every `0 < δ₀`, even torus `M = 2 * n` with
    `4 * R + 4 ≤ M` (`1 ≤ R`), and center `z`,
    `ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 M) ((roughSpanGoodEvent F.wilsonPlaq δ₀ M z R)ᶜ
    .indicator 1) ≤ (192 * 81 * (4 / Real.log (100 / 81)) ^ 4) * exp(-(kappaBanachUV * R))`. -/
theorem roughSpanGoodEvent_hlf_span_of_tendsto_atTop
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    {β_sc : ℕ → ℝ} (hβ_top : Tendsto β_sc atTop atTop) :
    ∀ᶠ m : ℕ in atTop, ∀ (M n R : ℕ) [NeZero M], M = 2 * n → 1 ≤ R → 4 * R + 4 ≤ M →
      ∀ z : Site4D (cube4 M),
        ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 M)
            ((roughSpanGoodEvent F.wilsonPlaq δ₀ M z R)ᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
          (192 * 81 * (4 / Real.log (100 / 81)) ^ 4) *
            Real.exp (-(kappaBanachUV * (R : ℝ))) := by
  have hs_cont : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  filter_upwards [cubeSpanGoodEvent4D_hlf_discharge_of_tendsto_atTop F hδ₀ hβ_top] with
    m hm M n R _ hM hR1 hfit z
  have hmeas_r : MeasurableSet (roughSpanGoodEvent F.wilsonPlaq δ₀ M z R)ᶜ :=
    (roughStopDom_stopping_and_shell_smallField hs_cont δ₀ hR1 hfit z).2.2.2.2.1.compl
  have hmeas_c : MeasurableSet (cubeSpanGoodEvent4D F.wilsonPlaq δ₀ M z R)ᶜ :=
    (cubeSpanGoodEvent4D_open_meas_shift hs_cont δ₀ z R).2.1.compl
  have hsub := roughSpanGoodEvent_compl_subset_cubeSpanGoodEvent4D_compl
    F.wilsonPlaq δ₀ hR1 z
  have hB_cont := continuous_wilsonBoltzmann4D G (N := cube4 M) hs_cont (β_sc m)
  have hB_int : Integrable (fun U : Link4D (cube4 M) → G ↦
      wilsonBoltzmann4D F.wilsonPlaq (β_sc m) U) (linkHaar4D G (cube4 M)) :=
    hB_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_ind : ∀ {E : Set (Link4D (cube4 M) → G)}, MeasurableSet E →
      Integrable (fun U : Link4D (cube4 M) → G ↦
        wilsonBoltzmann4D F.wilsonPlaq (β_sc m) U * E.indicator (fun _ ↦ (1 : ℝ)) U)
        (linkHaar4D G (cube4 M)) := fun {E} hEm ↦ by
    refine hB_int.mono'
      (hB_cont.aestronglyMeasurable.mul
        (measurable_const.indicator hEm).aestronglyMeasurable)
      (Eventually.of_forall fun U ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (wilsonBoltzmann4D_pos _ (β_sc m) U)]
    by_cases hU : U ∈ E
    · rw [Set.indicator_of_mem hU, abs_one, mul_one]
    · rw [Set.indicator_of_notMem hU, abs_zero, mul_zero]
      exact (wilsonBoltzmann4D_pos _ (β_sc m) U).le
  have hmono : ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 M)
        ((roughSpanGoodEvent F.wilsonPlaq δ₀ M z R)ᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
      ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 M)
        ((cubeSpanGoodEvent4D F.wilsonPlaq δ₀ M z R)ᶜ.indicator fun _ ↦ (1 : ℝ)) := by
    unfold ymExpect4D
    refine div_le_div_of_nonneg_right ?_
      (wilsonPartition4D_pos G hs_cont (β_sc m) (cube4 M)).le
    exact integral_mono (hint_ind hmeas_r) (hint_ind hmeas_c) fun U ↦
      mul_le_mul_of_nonneg_left
        (Set.indicator_le_indicator_of_subset hsub (fun _ ↦ zero_le_one) U)
        (wilsonBoltzmann4D_pos _ (β_sc m) U).le
  exact hmono.trans (hm M n R hM hR1 z)

/-- **`RSGT3d` (`faithful_hoffB_hlfFree_of_stoppingDom_subexp_mgf`).**
    **Complete `hlf_span`-Free Stopping-Domain `hoffB` Weld Across All 20 Simple Families:**
    plugs `RSGT3c` directly into `SDSM3` (`faithful_hoffB_of_stoppingDom_subexp_mgf_and_spanTail`),
    so that **both linear-`k!` and `(k!)²` `hoffB`** on `faithfulRescaledCubeField` follow from
    **`hmgf_shell` alone** (`0` `hlf_span` premise, `0` inclusion premise)! -/
theorem faithful_hoffB_hlfFree_of_stoppingDom_subexp_mgf
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf C_mgf M_mgf δ₀ δ_uv : ℝ}
    (hℓ : 0 < ℓ_conf) (hC_mgf : 1 ≤ C_mgf) (hM_mgf : 1 ≤ M_mgf)
    (hδ₀ : 0 < δ₀) (huv_pos : 0 < δ_uv) (huv_le1 : δ_uv ≤ 1)
    {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop)
    {β_sc : ℕ → ℝ} (hβ_top : Tendsto β_sc atTop atTop)
    (hmgf_shell : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (Set.indicator (roughSpanGoodEvent F_sc.wilsonPlaq δ₀
          (twoLoopTorusSide M₁ K m) 0 R)
          (fun U ↦ Real.exp (((F_sc.c_R * C_mgf)⁻¹ * (R : ℝ) ^ 4) *
            |stopCondCentred G_sc F_sc.wilsonPlaq (β_sc m) δ₀
              (twoLoopTorusSide M₁ K m) 0 R
              (plaqCubeCellField F_sc.wilsonPlaq) U|))) ≤ M_mgf) :
    ∃ C₀_F : ℝ, 1 ≤ C₀_F ∧
    (∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
        |siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          (twoLoopSpacing ℓ_conf M₁ m)
          (faithfulRescaledCubeField F_sc
            (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
            (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤
          C₀_F ^ k * (Nat.factorial k : ℝ) * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) ∧
    (∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
        |siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          (twoLoopSpacing ℓ_conf M₁ m)
          (faithfulRescaledCubeField F_sc
            (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
            (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤
          C₀_F ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) := by
  have hC_lf_nn : (0 : ℝ) ≤ 192 * 81 * (4 / Real.log (100 / 81)) ^ 4 := by
    have hlog : 0 < Real.log (100 / 81) := Real.log_pos (by norm_num)
    positivity
  have hκ_pos : 0 < kappaBanachUV := by
    unfold kappaBanachUV kappaInf
    have hs3 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    have hlog : 0 < Real.log (2 + Real.sqrt 3) := Real.log_pos (by linarith)
    linarith
  set C_K : ℕ := Nat.ceil (4 / ℓ_conf) + 4
  have htail := roughSpanGoodEvent_hlf_span_of_tendsto_atTop F_sc hδ₀ hβ_top
  have hlf_span : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (Set.indicator (roughSpanGoodEvent F_sc.wilsonPlaq δ₀
          (twoLoopTorusSide M₁ K m) 0 R)ᶜ fun _ ↦ (1 : ℝ)) ≤
        (192 * 81 * (4 / Real.log (100 / 81)) ^ 4) *
          Real.exp (-(kappaBanachUV * (R : ℝ))) := by
    filter_upwards [htail, hK_top.eventually (eventually_ge_atTop C_K)] with m htm hKC R hR1 hRa
    set M_m : ℕ := twoLoopTorusSide M₁ K m
    set N_m : ℕ := dyadicConfBase M₁ m
    have hM₁_pos : 0 < M₁ := Nat.pos_of_ne_zero (NeZero.ne M₁)
    have hNm_pos : 0 < N_m := dyadicConfBase_pos hM₁_pos m
    have hMm_pos : 0 < M_m := twoLoopTorusSide_pos hM₁_pos K m
    have : NeZero M_m := ⟨hMm_pos.ne'⟩
    have heven : M_m = 2 * (2 ^ K m * N_m) := rfl
    have hfit : 4 * R + 4 ≤ M_m := by
      have hNm_r : (1 : ℝ) ≤ (N_m : ℝ) := Nat.one_le_cast.mpr hNm_pos
      have hNm_pos_r : (0 : ℝ) < (N_m : ℝ) := by linarith
      unfold twoLoopSpacing at hRa
      have hRa1 : (R : ℝ) * (ℓ_conf / (N_m : ℝ)) ≤ 1 / 16 := hRa.trans (by linarith)
      rw [mul_div_assoc', div_le_iff₀ hNm_pos_r] at hRa1
      have h4R : 4 * (R : ℝ) ≤ (4 / ℓ_conf) * (N_m : ℝ) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hℓ]
        linarith
      have hceil : 4 / ℓ_conf ≤ (Nat.ceil (4 / ℓ_conf) : ℝ) := Nat.le_ceil _
      have hCK_ge : 4 / ℓ_conf + 4 ≤ (C_K : ℝ) := by
        dsimp [C_K]; push_cast; linarith
      have hK_pow : C_K ≤ 2 ^ K m :=
        hKC.trans (Nat.lt_two_pow_self).le
      have hK_pow_r : (C_K : ℝ) ≤ ((2 ^ K m : ℕ) : ℝ) := Nat.cast_le.mpr hK_pow
      have hreal : (4 * (R : ℝ) + 4) ≤ (M_m : ℝ) := by
        calc 4 * (R : ℝ) + 4
            ≤ (4 / ℓ_conf) * (N_m : ℝ) + 4 * (N_m : ℝ) := by linarith
          _ = (4 / ℓ_conf + 4) * (N_m : ℝ) := by ring
          _ ≤ (C_K : ℝ) * (N_m : ℝ) := mul_le_mul_of_nonneg_right hCK_ge hNm_pos_r.le
          _ ≤ ((2 ^ K m : ℕ) : ℝ) * (N_m : ℝ) := mul_le_mul_of_nonneg_right hK_pow_r hNm_pos_r.le
          _ ≤ 2 * ((2 ^ K m : ℕ) : ℝ) * (N_m : ℝ) := by nlinarith
          _ = (M_m : ℝ) := by
              change _ = ((2 * (2 ^ K m * N_m) : ℕ) : ℝ)
              push_cast; ring
      exact_mod_cast hreal
    exact htm M_m (2 ^ K m * N_m) R heven hR1 hfit 0
  have hsds := faithful_hoffB_of_stoppingDom_subexp_mgf_and_spanTail F_sc
    hℓ hC_mgf hM_mgf hC_lf_nn hκ_pos huv_pos huv_le1 hK_top β_sc hmgf_shell hlf_span
  exact ⟨_, hsds⟩

/-! ## Section 4 (`RSGT4`): Constructive `SU(2)` Foils & Weak-Coupling Tail Verification -/

private lemma torusCoordDist_zero_natCast_rsgt {M k : ℕ} [NeZero M] (hk : 2 * k < M) :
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

/-- Canonical `SU2Group` faithful gauge carrier for `RSGT4`. -/
def su2FaithfulCarrierRSGT : FaithfulGaugeCarrier SU2Group 2 :=
  FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
    (fun _ _ h ↦ su2_ext_iff.mpr h)

/-- **`RSGT4` (`su2_zeroThreshold_foil_and_weakCoupling_tail`, Rule 15.6).**
    1. **Zero-threshold foil (`δ₀ ≤ 0`):** on `SU2Group`, whenever `1 ≤ R` and `4 * R + 1 ≤ M`,
       every 4-cube of every configuration is `δ₀`-rough (`1 - plaqCubeCellField ≥ 0 ≥ δ₀`), so
       `cubeSpanGoodEvent4D F_su2.wilsonPlaq δ₀ M 0 R = ∅` and its complement expectation equals
       `1` at every `β : ℝ` (`0 < δ₀` in `RSGT3b`/`RSGT3c` cannot be relaxed to `0 ≤ δ₀`!);
    2. **Positive weak-coupling `roughSpanGoodEvent` decay (`δ₀ = 1 / 48`):** along `β_sc m = m + 1`
       on `SU2Group`, `ymExpect4D ((roughSpanGoodEvent ... (1 / 48) M 0 R)ᶜ.indicator 1)` decays
       exponentially at rate `kappaBanachUV` across all even `M = 2 * n` with `4 * R + 4 ≤ M`. -/
theorem su2_zeroThreshold_foil_and_weakCoupling_tail :
    (∀ {M R : ℕ} [NeZero M], 1 ≤ R → 4 * R + 1 ≤ M → ∀ {δ₀ : ℝ}, δ₀ ≤ 0 → ∀ β : ℝ,
       cubeSpanGoodEvent4D su2FaithfulCarrierRSGT.wilsonPlaq δ₀ M 0 R = ∅ ∧
       ymExpect4D SU2Group su2FaithfulCarrierRSGT.wilsonPlaq β (cube4 M)
         ((cubeSpanGoodEvent4D su2FaithfulCarrierRSGT.wilsonPlaq δ₀ M 0 R)ᶜ.indicator
           fun _ ↦ (1 : ℝ)) = 1) ∧
    (∀ᶠ m : ℕ in atTop, ∀ (M n R : ℕ) [NeZero M], M = 2 * n → 1 ≤ R → 4 * R + 4 ≤ M →
       ymExpect4D SU2Group su2FaithfulCarrierRSGT.wilsonPlaq ((m : ℝ) + 1) (cube4 M)
         ((roughSpanGoodEvent su2FaithfulCarrierRSGT.wilsonPlaq (1 / 48) M 0 R)ᶜ.indicator
           fun _ ↦ (1 : ℝ)) ≤
         (192 * 81 * (4 / Real.log (100 / 81)) ^ 4) *
           Real.exp (-(kappaBanachUV * (R : ℝ)))) := by
  let F_su2 := su2FaithfulCarrierRSGT
  have hs_cont : Continuous F_su2.wilsonPlaq := continuous_charPlaq SU2Group F_su2.rep
  refine ⟨fun {M R} _ hR1 hM {δ₀} hδ₀ β ↦ ?_, ?_⟩
  · have hs1_pos : 0 < F_su2.wilsonPlaq 1 := by
      change 0 < charPlaq SU2Group F_su2.rep 1
      rw [CarrierSmallBallRate4D.charPlaq_one_dim]
      norm_num
    have habs : ∀ g : SU2Group, |F_su2.wilsonPlaq g| ≤ F_su2.wilsonPlaq 1 := fun g ↦ by
      change |charPlaq SU2Group F_su2.rep g| ≤ charPlaq SU2Group F_su2.rep 1
      rw [CarrierSmallBallRate4D.charPlaq_one_dim]
      exact abs_charPlaq_le_dim SU2Group F_su2.rep g
    let siteAt : ℕ → Site4D (cube4 M) := fun k μ ↦
      if μ = 0 then ((R + k : ℕ) : ZMod (cube4 M μ)) else 0
    have hdist_site : ∀ k ≤ R, torusInfDist M 0 (siteAt k) = R + k := by
      intro k hk
      have hc0 : torusCoordDist M 0 ((R + k : ℕ) : ZMod M) = R + k :=
        torusCoordDist_zero_natCast_rsgt (by omega)
      apply le_antisymm
      · unfold torusInfDist
        refine Finset.sup_le fun μ _ ↦ ?_
        change torusCoordDist M ((0 : Site4D (cube4 M)) μ) (siteAt k μ) ≤ R + k
        by_cases h0 : μ = 0
        · subst h0
          have heq : siteAt k 0 = ((R + k : ℕ) : ZMod M) := ite_eq_left rfl
          rw [heq]; exact le_of_eq hc0
        · have heq : siteAt k μ = 0 := ite_eq_right h0
          rw [heq]; exact (le_of_eq (torusCoordDist_self M _)).trans (Nat.zero_le _)
      · have heq : siteAt k 0 = ((R + k : ℕ) : ZMod M) := ite_eq_left rfl
        have hle : torusCoordDist M ((0 : Site4D (cube4 M)) 0) (siteAt k 0) ≤
            torusInfDist M 0 (siteAt k) :=
          Finset.le_sup (f := fun μ : Fin 4 ↦ torusCoordDist M 0 (siteAt k μ))
            (Finset.mem_univ 0)
        rw [heq] at hle
        exact (le_of_eq hc0.symm).trans hle
    let γ : List (Site4D (cube4 M)) := (List.range (R + 1)).map siteAt
    have hlen : γ.length = R + 1 := by simp [γ]
    have hne : γ ≠ [] := by intro he; rw [he] at hlen; simp at hlen
    have hemp : cubeSpanGoodEvent4D F_su2.wilsonPlaq δ₀ M 0 R = ∅ := by
      ext U
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hgood
      refine hgood ⟨γ, hne, ?_, ?_, ?_, ?_⟩
      · intro i hi
        have eg1 : γ[i]'(Nat.lt_of_succ_lt hi) = siteAt i := by simp [γ]
        have eg2 : γ[i + 1]'hi = siteAt (i + 1) := by simp [γ]
        rw [eg1, eg2]
        have hsh : siteAt (i + 1) = shiftSite4D (siteAt i) 0 := by
          ext μ
          by_cases h0 : μ = 0
          · subst h0
            simp [siteAt, shiftSite4D, Nat.cast_add, add_assoc]
          · simp [siteAt, shiftSite4D, h0]
        rw [hsh]
        exact torusInfDist_shiftSite4D_le_one (siteAt i) 0
      · intro x hx
        obtain ⟨k, hk_mem, rfl⟩ := List.mem_map.mp hx
        have hk_le : k ≤ R := Nat.lt_succ_iff.mp (List.mem_range.mp hk_mem)
        have hcell_le1 : plaqCubeCellField F_su2.wilsonPlaq (siteAt k) U ≤ 1 :=
          (abs_le.mp (abs_plaqCubeCellField_le F_su2.wilsonPlaq habs hs1_pos (siteAt k) U)).2
        refine ⟨?_, ?_, ?_⟩
        · unfold isRoughCube4D; linarith
        · rw [hdist_site k hk_le]; omega
        · rw [hdist_site k hk_le]; omega
      · have hhd_eq : γ.head hne = siteAt 0 := by
          rw [List.head_eq_getElem_zero]; simp [γ]
        rw [hhd_eq, hdist_site 0 (Nat.zero_le R)]; omega
      · have hlast_eq : γ.getLast hne = siteAt R := by
          rw [List.getLast_eq_getElem]
          simp [γ, hlen]
        rw [hlast_eq, hdist_site R le_rfl]; omega
    refine ⟨hemp, ?_⟩
    rw [hemp, Set.compl_empty, Set.indicator_univ]
    exact ymExpect4D_const SU2Group hs_cont β (cube4 M) 1
  · have htop : Tendsto (fun m : ℕ ↦ (m : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    filter_upwards [roughSpanGoodEvent_hlf_span_of_tendsto_atTop F_su2
      (by norm_num : (0 : ℝ) < 1 / 48) htop] with m hm M n R _ hM hR1 hfit
    exact hm M n R hM hR1 hfit 0

end

end Aperanton.RoughSpanGoodEventAll20FamiliesTailAndSDSMHoffB4D
