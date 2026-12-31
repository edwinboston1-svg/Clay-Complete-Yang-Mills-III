/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SignedBoundaryActionDuhamelAndGaussCancelHoffB4D

/-!
# Cell-Center `(1/2, 1/2, 1/2, 1/2)` Inversion Symmetry, Unconditional Cold-Ball Odd-Multipole
# Vanishing (`Cov_0 = 0`), Even-Projected Cold-Ball Tower Identity, and `hoffB` Weld
# (`Aperanton.CellCenterInversionAndColdBallOddMultipoleKillHoffB4D`, `CCIO1`--`CCIO4`, Wave 92)

## Exact Geometric Resolution of `§9CR.8`--`§9CR.9`

While lattice reflection `z ↦ -z` around site `0` does **not** preserve the unit hypercube `[0,
1]^4`
(`§9CR.9`), reflection `z ↦ (1, 1, 1, 1) - z` across the **hypercube center `(1/2, 1/2, 1/2,
1/2)`**
maps each unit hypercube `[x, x + 1]^4` bijectively onto `[-x, -x + 1]^4`! Because `torusInfBall4D M
0 r = {x | torusInfDist M 0 x < r}` is strictly invariant under `x ↦ -x` (`torusCoordDist M 0
(-a) =
torusCoordDist M 0 a`), **both** `plaqCubeCellField s 0` (the 24 faces of `[0, 1]^4`) **and**
`domIntLinkPred M (torusInfBall4D M 0 r)` share the **exact same geometric center
`(1/2, 1/2, 1/2, 1/2)`**!

Moreover, in four Euclidean dimensions (`(-1)^2 = +1` on every coordinate plane `(μ < ν)`),
`cellInvConfig4D U e := (U (cellInvLink4D e))⁻¹` maps every plaquette holonomy `U_p` to a
**conjugate** of `U_{p'}` (`s(U_p) = s(U_{p'})` by `hs_conj` alone, without even needing
`s(u⁻¹) =
s(u)`!). Consequently (`0` open hypotheses on all identities):
1. **`CCIO1`:** `cellInvConfig4D` is involutive and preserves `plaqCubeCellField s 0`,
   `wilsonBoltzmann4D s beta`, and `domIntLinkPred M D` on every origin-symmetric `D` (including
   every ball `torusInfBall4D M 0 r`).
2. **`CCIO2`:** `cellInvInt M D hD` preserves `domLinkHaar4D G M D`, kills **every** cell-inversion-
   odd mode at `t = 0` (`duhamelDomCov ... 1 W 0 (plaqCubeCellField s 0) ψ_odd = 0` identically!),
   and projects `duhamelDomCov ... 0` onto the cell-even subspace `cellEvenProj`.
3. **`CCIO3`:** Combines `CCIO2`, `ymExpect4D_domCondExpect_tower`, and `combFixedConfig4D` (`Wave
   90`) on `B_R = torusInfBall4D M 0 R` to eliminate all odd multipoles from the `t = 0` cold-ball
   shift and weld directly into `hoffB`.
4. **`CCIO4`:** Concrete `Rule 15.6` `SU(2)` and `SU(3)` checks.

## What this file does not prove (`Law 51`)
`(UNB)` is not proved; `hoffB` is not proved; `hcold_sc` is not proved; `CCIO3b` remains conditional
on `hsigned_gf`, `hext_mgf`, `hball_even_shift`, and `hdom_ball_bridge`; `CLAY_STATEMENT_4D` is not
proved.
-/

set_option autoImplicit false

namespace Aperanton.CellCenterInversionAndColdBallOddMultipoleKillHoffB4D

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.WilsonTimeSymmetries4D Aperanton.ContinuumRungBridge4D
open Aperanton.ContinuumO4Restoration4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.FaithfulRescaledCubeField4D
open Aperanton.OffDiagOSDatum (ballN)
open Aperanton.RoughStoppingDomainStrongMarkov4D
open Aperanton.StoppingDomainSmallFieldDuhamelAndShellMGF4D
open Aperanton.RoughSpanGoodEventAll20FamiliesTailAndSDSMHoffB4D
open Aperanton.SignedBoundaryActionDuhamelAndGaussCancelHoffB4D

noncomputable section

private instance ccio_isProbabilityMeasure_domLinkHaar4D
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (M : ℕ) [NeZero M] (D : Finset (Site4D (cube4 M))) :
    IsProbabilityMeasure (domLinkHaar4D G M D) := by
  unfold domLinkHaar4D; infer_instance

private lemma ccio_integrable_domLinkHaar4D
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (M : ℕ) [NeZero M] (D : Finset (Site4D (cube4 M)))
    (f : (Subtype (domIntLinkPred M D) → G) → ℝ) (hf : Continuous f) :
    Integrable f (domLinkHaar4D G M D) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-! ## Section 1 (`CCIO1`). Cell-Center `(1/2)^4` Link Involution & Exact Action/Cell Invariance -/

/-- Reflection of a directed link `(v, μ)` across `(1/2, 1/2, 1/2, 1/2)`: maps `[v, v + e_μ]` to
    the
    reversed segment based at `ρ ↦ if ρ = μ then -v μ else 1 - v ρ`. -/
def cellInvLink4D {N : Fin 4 → ℕ} (e : Link4D N) : Link4D N :=
  (fun ρ ↦ if ρ = e.2 then -e.1 ρ else 1 - e.1 ρ, e.2)

/-- Cell-center `(1/2)^4` inverted link configuration `(U (cellInvLink4D e))⁻¹`. -/
def cellInvConfig4D {N : Fin 4 → ℕ} {G : Type*} [Group G] (U : Link4D N → G) : Link4D N →
  G :=
  fun e ↦ (U (cellInvLink4D e))⁻¹

private lemma ccio_cellInvLink4D_involutive {N : Fin 4 → ℕ} :
    Function.Involutive (cellInvLink4D (N := N)) := fun e ↦ by
  rcases e with ⟨v, μ⟩
  ext ρ
  · dsimp [cellInvLink4D]
    by_cases hρ : ρ = μ
    · simp [hρ]
    · simp [hρ]
  · rfl

private def ccioLinkEquiv (N : Fin 4 → ℕ) : Link4D N ≃ Link4D N where
  toFun := cellInvLink4D
  invFun := cellInvLink4D
  left_inv := ccio_cellInvLink4D_involutive
  right_inv := ccio_cellInvLink4D_involutive

private def ccioPlaqMap {N : Fin 4 → ℕ} (p : Plaquette4D N) : Plaquette4D N :=
  (fun ρ ↦ if ρ = p.2.1.1 ∨ ρ = p.2.1.2 then -p.1 ρ else 1 - p.1 ρ, p.2)

private lemma ccio_plaqMap_involutive {N : Fin 4 → ℕ} :
    Function.Involutive (ccioPlaqMap (N := N)) := fun p ↦ by
  rcases p with ⟨x, pq⟩
  refine Prod.ext (funext fun ρ ↦ ?_) rfl
  dsimp [ccioPlaqMap]
  by_cases h : ρ = pq.1.1 ∨ ρ = pq.1.2
  · simp [h]
  · simp [h]

private def ccioPlaqEquiv (N : Fin 4 → ℕ) : Plaquette4D N ≃ Plaquette4D N where
  toFun := ccioPlaqMap
  invFun := ccioPlaqMap
  left_inv := ccio_plaqMap_involutive
  right_inv := ccio_plaqMap_involutive

private lemma ccio_plaquetteHolonomy4D_cellInvConfig4D
    {N : Fin 4 → ℕ} {G : Type*} [Group G]
    {s : G → ℝ} (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (U : Link4D N → G) (p : Plaquette4D N) :
    s (plaquetteHolonomy4D (cellInvConfig4D U) p) =
      s (plaquetteHolonomy4D U (ccioPlaqMap p)) := by
  rcases p with ⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩
  have hne : μ ≠ ν := ne_of_lt hlt
  set x' : Site4D N := fun ρ ↦ if ρ = μ ∨ ρ = ν then -x ρ else 1 - x ρ
  have hl1 : cellInvLink4D (x, μ) = (shiftSite4D x' ν, μ) := by
    ext ρ
    · dsimp [cellInvLink4D, shiftSite4D, x']
      by_cases hμ : ρ = μ
      · subst hμ; simp [hne]
      · by_cases hν : ρ = ν
        · subst hν; simp [hne.symm]; ring
        · simp [hμ, hν]
    · rfl
  have hl2 : cellInvLink4D (shiftSite4D x μ, ν) = (x', ν) := by
    ext ρ
    · dsimp [cellInvLink4D, shiftSite4D, x']
      by_cases hν : ρ = ν
      · subst hν; simp [hne.symm]
      · by_cases hμ : ρ = μ
        · subst hμ; simp [hne]
        · simp [hμ, hν]
    · rfl
  have hl3 : cellInvLink4D (shiftSite4D x ν, μ) = (x', μ) := by
    ext ρ
    · dsimp [cellInvLink4D, shiftSite4D, x']
      by_cases hμ : ρ = μ
      · subst hμ; simp [hne]
      · by_cases hν : ρ = ν
        · subst hν; simp [hne.symm]
        · simp [hμ, hν]
    · rfl
  have hl4 : cellInvLink4D (x, ν) = (shiftSite4D x' μ, ν) := by
    ext ρ
    · dsimp [cellInvLink4D, shiftSite4D, x']
      by_cases hν : ρ = ν
      · subst hν; simp [hne.symm]
      · by_cases hμ : ρ = μ
        · subst hμ; simp [hne]; ring
        · simp [hμ, hν]
    · rfl
  set h : G := U (x', ν) * U (shiftSite4D x' ν, μ)
  have hconj : h * plaquetteHolonomy4D (cellInvConfig4D U) (x, ⟨⟨μ, ν⟩, hlt⟩) * h⁻¹ =
      plaquetteHolonomy4D U (x', ⟨⟨μ, ν⟩, hlt⟩) := by
    dsimp only [plaquetteHolonomy4D, cellInvConfig4D, h]
    rw [hl1, hl2, hl3, hl4]
    group
  rw [← hs_conj h (plaquetteHolonomy4D (cellInvConfig4D U) (x, ⟨⟨μ, ν⟩, hlt⟩)), hconj]
  rfl

private def ccioCubeFaceMap (f : CubeFace4D) : CubeFace4D :=
  ⟨(fun ρ ↦ if ρ = f.1.2.1.1 ∨ ρ = f.1.2.1.2 then false else !f.1.1 ρ, f.1.2), by
    simp⟩

private lemma ccio_cubeFaceMap_involutive : Function.Involutive ccioCubeFaceMap := fun f ↦ by
  rcases f with ⟨⟨ε, pq⟩, ha, hb⟩
  dsimp only at ha hb
  refine Subtype.ext (Prod.ext (funext fun ρ ↦ ?_) rfl)
  dsimp [ccioCubeFaceMap]
  by_cases h : ρ = pq.1.1 ∨ ρ = pq.1.2
  · rcases h with rfl | rfl
    · simp [ha]
    · simp [hb]
  · simp [h]

private def ccioCubeFaceEquiv : CubeFace4D ≃ CubeFace4D where
  toFun := ccioCubeFaceMap
  invFun := ccioCubeFaceMap
  left_inv := ccio_cubeFaceMap_involutive
  right_inv := ccio_cubeFaceMap_involutive

/-- **`CCIO1` (`cellInv_involutive_and_invariance`):**
    **Exact `(1/2)^4` Cell-Center Inversion Invariance (`0` open hypotheses!):**
    1. `cellInvLink4D` and `cellInvConfig4D` are involutive;
    2. `plaqCubeCellField s 0 (cellInvConfig4D U) = plaqCubeCellField s 0 U`;
    3. `wilsonBoltzmann4D s β (cellInvConfig4D U) = wilsonBoltzmann4D s β U`;
    4. `linkInUnitCube4D M x e ↔ linkInUnitCube4D M (-x) (cellInvLink4D e)`,
       `-x ∈ torusInfBall4D M 0 r ↔ x ∈ torusInfBall4D M 0 r`, and
       `domIntLinkPred M D (cellInvLink4D e) ↔ domIntLinkPred M D e` for every origin-symmetric
       `D`. -/
theorem cellInv_involutive_and_invariance
    {G : Type*} [Group G] {s : G → ℝ} (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (β : ℝ) (M r : ℕ) [NeZero M] (U : Link4D (cube4 M) → G) :
    Function.Involutive (cellInvLink4D (N := cube4 M)) ∧
    Function.Involutive (cellInvConfig4D (N := cube4 M) (G := G)) ∧
    plaqCubeCellField s 0 (cellInvConfig4D U) = plaqCubeCellField s 0 U ∧
    wilsonBoltzmann4D s β (cellInvConfig4D U) = wilsonBoltzmann4D s β U ∧
    (∀ (x : Site4D (cube4 M)) (e : Link4D (cube4 M)),
      linkInUnitCube4D M x e ↔ linkInUnitCube4D M (-x) (cellInvLink4D e)) ∧
    (∀ x : Site4D (cube4 M), -x ∈ torusInfBall4D M 0 r ↔ x ∈ torusInfBall4D M 0 r) ∧
    (∀ D : Finset (Site4D (cube4 M)), (∀ x, -x ∈ D ↔ x ∈ D) →
      ∀ e : Link4D (cube4 M), domIntLinkPred M D (cellInvLink4D e) ↔ domIntLinkPred M D e) := by
  have hcfg_inv : Function.Involutive (cellInvConfig4D (N := cube4 M) (G := G)) := fun V ↦ by
    funext e; unfold cellInvConfig4D; rw [ccio_cellInvLink4D_involutive, inv_inv]
  have hcell_eq : plaqCubeCellField s 0 (cellInvConfig4D U) = plaqCubeCellField s 0 U := by
    unfold plaqCubeCellField
    congr 1
    have hface : ∀ f : CubeFace4D,
        ccioPlaqMap (N := cube4 M) (cubeShiftSite 0 f.1.1, f.1.2) =
          (cubeShiftSite 0 (ccioCubeFaceEquiv f).1.1, (ccioCubeFaceEquiv f).1.2) := fun f ↦ by
      change ccioPlaqMap (N := cube4 M) (cubeShiftSite 0 f.1.1, f.1.2) =
        (cubeShiftSite 0 (ccioCubeFaceMap f).1.1, (ccioCubeFaceMap f).1.2)
      rcases f with ⟨⟨ε, pq⟩, ha, hb⟩
      dsimp only at ha hb
      refine Prod.ext (funext fun ρ ↦ ?_) rfl
      dsimp [ccioPlaqMap, ccioCubeFaceMap, cubeShiftSite]
      by_cases h : ρ = pq.1.1 ∨ ρ = pq.1.2
      · rcases h with rfl | rfl
        · simp [ha]
        · simp [hb]
      · simp only [h, ↓reduceIte, zero_add]
        cases hε : ε ρ <;> simp
    have hsum : (∑ f : CubeFace4D,
          s (plaquetteHolonomy4D (cellInvConfig4D U) (cubeShiftSite 0 f.1.1, f.1.2))) =
        ∑ f : CubeFace4D,
          s (plaquetteHolonomy4D U
            (cubeShiftSite 0 (ccioCubeFaceEquiv f).1.1, (ccioCubeFaceEquiv f).1.2)) := by
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      rw [ccio_plaquetteHolonomy4D_cellInvConfig4D hs_conj U, hface f]
    rw [hsum]
    exact Equiv.sum_comp ccioCubeFaceEquiv
      (fun f : CubeFace4D ↦ s (plaquetteHolonomy4D U (cubeShiftSite 0 f.1.1, f.1.2)))
  have hboltz_eq : wilsonBoltzmann4D s β (cellInvConfig4D U) = wilsonBoltzmann4D s β U := by
    unfold wilsonBoltzmann4D wilsonAction4D
    congr 2
    have hsum : (∑ p : Plaquette4D (cube4 M), s (plaquetteHolonomy4D (cellInvConfig4D U) p)) =
        ∑ p : Plaquette4D (cube4 M), s (plaquetteHolonomy4D U (ccioPlaqEquiv (cube4 M) p)) :=
      Finset.sum_congr rfl fun p _ ↦ ccio_plaquetteHolonomy4D_cellInvConfig4D hs_conj U p
    rw [hsum]
    exact Equiv.sum_comp (ccioPlaqEquiv (cube4 M))
      (fun p : Plaquette4D (cube4 M) ↦ s (plaquetteHolonomy4D U p))
  have hunit : ∀ (x : Site4D (cube4 M)) (e : Link4D (cube4 M)),
      linkInUnitCube4D M x e ↔ linkInUnitCube4D M (-x) (cellInvLink4D e) :=
        fun x ⟨v, μ⟩ ↦ by
    unfold linkInUnitCube4D cellInvLink4D
    dsimp only [Pi.neg_apply]
    constructor
    · rintro ⟨hμ, hρ⟩
      refine ⟨by simp [hμ], fun ρ hne ↦ ?_⟩
      simp only [hne, ↓reduceIte]
      rcases hρ ρ hne with hv0 | hv1
      · right; rw [hv0]; ring
      · left; rw [hv1]; ring
    · rintro ⟨hμ, hρ⟩
      simp only [↓reduceIte, neg_inj] at hμ
      refine ⟨hμ, fun ρ hne ↦ ?_⟩
      have h1 := hρ ρ hne
      simp only [hne, ↓reduceIte] at h1
      rcases h1 with ha | hb
      · right
        calc v ρ = 1 - (1 - v ρ) := by ring
          _ = 1 - (-x ρ) := by rw [ha]
          _ = x ρ + 1 := by ring
      · left
        calc v ρ = 1 - (1 - v ρ) := by ring
          _ = 1 - (-x ρ + 1) := by rw [hb]
          _ = x ρ := by ring
  have hball_sym : ∀ x : Site4D (cube4 M),
      -x ∈ torusInfBall4D M 0 r ↔ x ∈ torusInfBall4D M 0 r := fun x ↦ by
    have hdist : torusInfDist M 0 (-x) = torusInfDist M 0 x := by
      unfold torusInfDist
      refine Finset.sup_congr rfl fun μ _ ↦ ?_
      let a : ZMod M := x μ
      change min ((0 : ZMod M) - -a).val (-a - (0 : ZMod M)).val =
        min ((0 : ZMod M) - a).val (a - (0 : ZMod M)).val
      rw [sub_neg_eq_add, zero_add, sub_zero, zero_sub, sub_zero, min_comm]
    simp only [torusInfBall4D, Finset.mem_filter, Finset.mem_univ, true_and, hdist]
  have hdom_sym : ∀ D : Finset (Site4D (cube4 M)), (∀ x, -x ∈ D ↔ x ∈ D) →
      ∀ e : Link4D (cube4 M),
        domIntLinkPred M D (cellInvLink4D e) ↔ domIntLinkPred M D e := fun D hD e ↦ by
    have hf : ∀ d : Link4D (cube4 M),
        domIntLinkPred M D d → domIntLinkPred M D (cellInvLink4D d) := fun d hd x hx hc ↦ by
      have hnx : -x ∉ D := fun hmem ↦ hx ((hD x).mp hmem)
      have hc' : linkInUnitCube4D M (-x) d := by
        have h := (hunit (-x) d).mpr
        rw [neg_neg] at h
        exact h hc
      exact hd (-x) hnx hc'
    exact ⟨fun h ↦ by simpa only [ccio_cellInvLink4D_involutive e] using hf _ h, hf e⟩
  exact ⟨ccio_cellInvLink4D_involutive, hcfg_inv, hcell_eq, hboltz_eq, hunit, hball_sym,
    hdom_sym⟩

/-! ## Section 2 (`CCIO2`). Interior Haar Preservation & Unconditional Cold-Ball Odd-Multipole
  Kill -/

/-- Cell-center `(1/2)^4` link-inversion involution on interior configurations of an origin-
    symmetric domain `D` (`∀ x, -x ∈ D ↔ x ∈ D`). -/
def cellInvInt {G : Type*} [Group G] (M : ℕ) [NeZero M]
    (D : Finset (Site4D (cube4 M))) (hD : ∀ x, -x ∈ D ↔ x ∈ D)
    (u_in : Subtype (domIntLinkPred M D) → G) : Subtype (domIntLinkPred M D) → G :=
  fun e ↦ (u_in ⟨cellInvLink4D e.1,
    ((cellInv_involutive_and_invariance (G := G) (s :=
      fun _ ↦ 0) (fun _ _ ↦ rfl) 0 M 0 1).2.2.2.2.2.2
      D hD e.1).mpr e.2⟩)⁻¹

/-- Cell-even projection `(ψ + ψ ∘ cellInvInt) / 2` on `Subtype (domIntLinkPred M D) → G`. -/
def cellEvenProj {G : Type*} [Group G] (M : ℕ) [NeZero M]
    (D : Finset (Site4D (cube4 M))) (hD : ∀ x, -x ∈ D ↔ x ∈ D)
    (ψ : (Subtype (domIntLinkPred M D) → G) → ℝ) :
    (Subtype (domIntLinkPred M D) → G) → ℝ :=
  fun u_in ↦ (ψ u_in + ψ (cellInvInt M D hD u_in)) / 2

private def ccioDomSubEquiv (M : ℕ) [NeZero M]
    (D : Finset (Site4D (cube4 M))) (hD : ∀ x, -x ∈ D ↔ x ∈ D) :
    Subtype (domIntLinkPred M D) ≃ Subtype (domIntLinkPred M D) where
  toFun e := ⟨cellInvLink4D e.1,
    ((cellInv_involutive_and_invariance (G := Unit) (s :=
      fun _ ↦ 0) (fun _ _ ↦ rfl) 0 M 0 1).2.2.2.2.2.2
      D hD e.1).mpr e.2⟩
  invFun e := ⟨cellInvLink4D e.1,
    ((cellInv_involutive_and_invariance (G := Unit) (s :=
      fun _ ↦ 0) (fun _ _ ↦ rfl) 0 M 0 1).2.2.2.2.2.2
      D hD e.1).mpr e.2⟩
  left_inv e := Subtype.ext (ccio_cellInvLink4D_involutive e.1)
  right_inv e := Subtype.ext (ccio_cellInvLink4D_involutive e.1)

private lemma ccio_measurePreserving_cellInvInt
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (M : ℕ) [NeZero M] (D : Finset (Site4D (cube4 M))) (hD : ∀ x, -x ∈ D ↔ x ∈ D) :
    MeasurePreserving (cellInvInt (G := G) M D hD)
      (domLinkHaar4D G M D) (domLinkHaar4D G M D) := by
  let σ := ccioDomSubEquiv M D hD
  have hcont : Continuous (cellInvInt (G := G) M D hD) :=
    continuous_pi fun e ↦ (continuous_apply (σ e)).inv
  have hmeas := hcont.measurable
  refine ⟨hmeas, ?_⟩
  unfold domLinkHaar4D
  symm
  refine Measure.pi_eq fun t ht ↦ ?_
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi ht)]
  have hpre : (cellInvInt (G := G) M D hD) ⁻¹' (Set.univ.pi t) =
      Set.univ.pi (fun e : Subtype (domIntLinkPred M D) ↦ Inv.inv ⁻¹' (t (σ e))) := by
    ext u_in
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    constructor
    · intro h e
      have he := h (σ e)
      unfold cellInvInt at he
      have hσ2 : σ (σ e) = e := σ.left_inv e
      change (u_in (σ (σ e)))⁻¹ ∈ t (σ e) at he
      rwa [hσ2] at he
    · intro h e
      have he := h (σ e)
      have hσ2 : σ (σ e) = e := σ.left_inv e
      change (u_in (σ e))⁻¹ ∈ t (σ (σ e)) at he
      rwa [hσ2] at he
  rw [hpre, Measure.pi_pi]
  rw [← Equiv.prod_comp σ (fun e ↦ probHaar G (t e))]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  have hinv : MeasurePreserving (Inv.inv : G → G) (probHaar G) (probHaar G) :=
    ⟨continuous_inv.measurable, probHaar_inv G⟩
  exact hinv.measure_preimage (ht (σ e)).nullMeasurableSet

/-- **`CCIO2` (`duhamelDomCov_zeroEndpoint_odd_eq_zero_and_even_proj`):**
    **Unconditional Cold-Ball Odd-Multipole Vanishing & Even Projection (`0` open hypotheses!):**
    on every origin-symmetric domain `D` (`∀ x, -x ∈ D ↔ x ∈ D`, including **every** ball
    `torusInfBall4D M 0 r`):
    1. `MeasurePreserving (cellInvInt M D hD) (domLinkHaar4D G M D) (domLinkHaar4D G M D)`;
    2. For **every** continuous `ψ_odd` satisfying `∀ u_in, ψ_odd (cellInvInt M D hD u_in) =
       -ψ_odd u_in`, `duhamelDomCov G s β M D 1 W 0 (plaqCubeCellField s 0) ψ_odd = 0`
       identically!
    3. For **every** continuous `ψ`, `duhamelDomCov G s β M D 1 W 0 (plaqCubeCellField s 0) ψ =
       duhamelDomCov G s β M D 1 W 0 (plaqCubeCellField s 0) (cellEvenProj M D hD ψ)`. -/
theorem duhamelDomCov_zeroEndpoint_odd_eq_zero_and_even_proj
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (β : ℝ) {M : ℕ} [NeZero M] (D : Finset (Site4D (cube4 M)))
    (hD : ∀ x : Site4D (cube4 M), -x ∈ D ↔ x ∈ D)
    (W : Link4D (cube4 M) → G) :
    MeasurePreserving (cellInvInt (G := G) M D hD)
      (domLinkHaar4D G M D) (domLinkHaar4D G M D) ∧
    (∀ {ψ_odd : (Subtype (domIntLinkPred M D) → G) → ℝ}, Continuous ψ_odd →
      (∀ u_in, ψ_odd (cellInvInt M D hD u_in) = -ψ_odd u_in) →
      duhamelDomCov G s β M D 1 W 0 (plaqCubeCellField s 0) ψ_odd = 0) ∧
    (∀ {ψ : (Subtype (domIntLinkPred M D) → G) → ℝ}, Continuous ψ →
      duhamelDomCov G s β M D 1 W 0 (plaqCubeCellField s 0) ψ =
        duhamelDomCov G s β M D 1 W 0 (plaqCubeCellField s 0) (cellEvenProj M D hD ψ)) := by
  have hmp := ccio_measurePreserving_cellInvInt G M D hD
  have hinv_c : Continuous (cellInvInt (G := G) M D hD) :=
    continuous_pi fun e ↦ (continuous_apply (ccioDomSubEquiv M D hD e)).inv
  have hcov_int : ∀ F : (Subtype (domIntLinkPred M D) → G) → ℝ, Continuous F →
      ∫ u_in, F u_in ∂(domLinkHaar4D G M D) =
        ∫ u_in, F (cellInvInt M D hD u_in) ∂(domLinkHaar4D G M D) := fun F hF ↦ by
    have h := integral_map (μ := domLinkHaar4D G M D) (φ := cellInvInt M D hD)
      hmp.measurable.aemeasurable (f := F)
      (by rw [hmp.map_eq]; exact hF.aestronglyMeasurable)
    rwa [hmp.map_eq] at h
  have hpatch_inv : ∀ u_in : Subtype (domIntLinkPred M D) → G,
      patchDomLinks M D (cellInvInt M D hD u_in) (1 : Link4D (cube4 M) → G) =
        cellInvConfig4D (patchDomLinks M D u_in 1) := fun u_in ↦ by
    funext e
    have hdom_iff := (cellInv_involutive_and_invariance hs_conj β M 0
      (patchDomLinks M D u_in 1)).2.2.2.2.2.2 D hD e
    unfold patchDomLinks cellInvConfig4D cellInvInt
    by_cases he : domIntLinkPred M D e
    · have he' : domIntLinkPred M D (cellInvLink4D e) := hdom_iff.mpr he
      simp [he, he']
    · have he' : ¬ domIntLinkPred M D (cellInvLink4D e) := fun hc ↦ he (hdom_iff.mp hc)
      simp [he, he']
  have hwt0 : ∀ u_in : Subtype (domIntLinkPred M D) → G,
      duhamelDomBoltzmann s β M D 1 W 0 (cellInvInt M D hD u_in) =
        duhamelDomBoltzmann s β M D 1 W 0 u_in := fun u_in ↦ by
    unfold duhamelDomBoltzmann
    simp only [zero_mul, Real.exp_zero, mul_one]
    rw [hpatch_inv u_in,
      (cellInv_involutive_and_invariance hs_conj β M 0 (patchDomLinks M D u_in 1)).2.2.2.1]
  have hφ0 : ∀ u_in : Subtype (domIntLinkPred M D) → G,
      plaqCubeCellField s 0 (patchDomLinks M D (cellInvInt M D hD u_in) 1) =
        plaqCubeCellField s 0 (patchDomLinks M D u_in 1) := fun u_in ↦ by
    rw [hpatch_inv u_in,
      (cellInv_involutive_and_invariance hs_conj β M 0 (patchDomLinks M D u_in 1)).2.2.1]
  have hp1 : Continuous (fun u_in : Subtype (domIntLinkPred M D) → G ↦
      patchDomLinks M D u_in (1 : Link4D (cube4 M) → G)) := by
    refine continuous_pi fun e ↦ ?_; unfold patchDomLinks
    by_cases he : domIntLinkPred M D e
    · simp only [he, ↓reduceDIte]
      exact continuous_apply (⟨e, he⟩ : Subtype (domIntLinkPred M D))
    · simp only [he, ↓reduceDIte]; exact continuous_const
  have hw0_c : Continuous (duhamelDomBoltzmann s β M D 1 W 0) := by
    have h1 : duhamelDomBoltzmann s β M D 1 W 0 =
        fun u_in ↦ wilsonBoltzmann4D s β (patchDomLinks M D u_in 1) := by
      funext u_in; unfold duhamelDomBoltzmann; simp
    rw [h1]; exact (continuous_wilsonBoltzmann4D G hs β).comp hp1
  have hφ_c := (continuous_plaqCubeCellField hs (0 : Site4D (cube4 M))).comp hp1
  have hcov_comp : ∀ {ψ : (Subtype (domIntLinkPred M D) → G) → ℝ}, Continuous ψ →
      duhamelDomCov G s β M D 1 W 0 (plaqCubeCellField s 0)
          (fun u_in ↦ ψ (cellInvInt M D hD u_in)) =
        duhamelDomCov G s β M D 1 W 0 (plaqCubeCellField s 0) ψ := by
    intro ψ hψ
    have h1 : ∫ u_in, duhamelDomBoltzmann s β M D 1 W 0 u_in *
          (plaqCubeCellField s 0 (patchDomLinks M D u_in 1) * ψ u_in) ∂(domLinkHaar4D G M D) =
        ∫ u_in, duhamelDomBoltzmann s β M D 1 W 0 u_in *
          (plaqCubeCellField s 0 (patchDomLinks M D u_in 1) *
            ψ (cellInvInt M D hD u_in)) ∂(domLinkHaar4D G M D) := by
      rw [hcov_int (fun u_in ↦ duhamelDomBoltzmann s β M D 1 W 0 u_in *
          (plaqCubeCellField s 0 (patchDomLinks M D u_in 1) * ψ u_in))
        (hw0_c.mul (hφ_c.mul hψ))]
      refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun u_in ↦ ?_)
      dsimp only; rw [hwt0 u_in, hφ0 u_in]
    have h2 : ∫ u_in, duhamelDomBoltzmann s β M D 1 W 0 u_in * ψ u_in ∂(domLinkHaar4D G M D) =
        ∫ u_in, duhamelDomBoltzmann s β M D 1 W 0 u_in *
          ψ (cellInvInt M D hD u_in) ∂(domLinkHaar4D G M D) := by
      rw [hcov_int (fun u_in ↦ duhamelDomBoltzmann s β M D 1 W 0 u_in * ψ u_in)
        (hw0_c.mul hψ)]
      refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun u_in ↦ ?_)
      dsimp only; rw [hwt0 u_in]
    unfold duhamelDomCov duhamelDomExpect
    rw [← h1, ← h2]
  have hneg_cov : ∀ {ψ : (Subtype (domIntLinkPred M D) → G) → ℝ},
      duhamelDomCov G s β M D 1 W 0 (plaqCubeCellField s 0) (fun u_in ↦ -ψ u_in) =
        -duhamelDomCov G s β M D 1 W 0 (plaqCubeCellField s 0) ψ := by
    intro ψ
    unfold duhamelDomCov duhamelDomExpect
    have hp_a : (fun u_in ↦ duhamelDomBoltzmann s β M D 1 W 0 u_in *
          (plaqCubeCellField s 0 (patchDomLinks M D u_in 1) * -ψ u_in)) =
        fun u_in ↦ -(duhamelDomBoltzmann s β M D 1 W 0 u_in *
          (plaqCubeCellField s 0 (patchDomLinks M D u_in 1) * ψ u_in)) := by
      funext u_in; ring
    have hp_b : (fun u_in ↦ duhamelDomBoltzmann s β M D 1 W 0 u_in * -ψ u_in) =
        fun u_in ↦ -(duhamelDomBoltzmann s β M D 1 W 0 u_in * ψ u_in) := by
      funext u_in; ring
    rw [hp_a, hp_b, MeasureTheory.integral_neg, MeasureTheory.integral_neg]
    ring
  have hodd_zero : ∀ {ψ_odd : (Subtype (domIntLinkPred M D) → G) →
    ℝ}, Continuous ψ_odd →
      (∀ u_in, ψ_odd (cellInvInt M D hD u_in) = -ψ_odd u_in) →
      duhamelDomCov G s β M D 1 W 0 (plaqCubeCellField s 0) ψ_odd = 0 := by
    intro ψ_odd hψ hodd
    have hc := hcov_comp hψ
    have heq : (fun u_in ↦ ψ_odd (cellInvInt M D hD u_in)) = fun u_in ↦ -ψ_odd u_in :=
      funext hodd
    rw [heq, hneg_cov] at hc
    linarith
  have heven_eq : ∀ {ψ : (Subtype (domIntLinkPred M D) → G) → ℝ}, Continuous ψ →
      duhamelDomCov G s β M D 1 W 0 (plaqCubeCellField s 0) ψ =
        duhamelDomCov G s β M D 1 W 0 (plaqCubeCellField s 0) (cellEvenProj M D hD ψ) := by
    intro ψ hψ
    have hc := hcov_comp hψ
    have hi1 := ccio_integrable_domLinkHaar4D M D
      (fun u_in ↦ duhamelDomBoltzmann s β M D 1 W 0 u_in *
        (plaqCubeCellField s 0 (patchDomLinks M D u_in 1) * ψ u_in))
      (hw0_c.mul (hφ_c.mul hψ))
    have hi2 := ccio_integrable_domLinkHaar4D M D
      (fun u_in ↦ duhamelDomBoltzmann s β M D 1 W 0 u_in *
        (plaqCubeCellField s 0 (patchDomLinks M D u_in 1) * ψ (cellInvInt M D hD u_in)))
      (hw0_c.mul (hφ_c.mul (hψ.comp hinv_c)))
    have hi3 := ccio_integrable_domLinkHaar4D M D
      (fun u_in ↦ duhamelDomBoltzmann s β M D 1 W 0 u_in * ψ u_in) (hw0_c.mul hψ)
    have hi4 := ccio_integrable_domLinkHaar4D M D
      (fun u_in ↦ duhamelDomBoltzmann s β M D 1 W 0 u_in * ψ (cellInvInt M D hD u_in))
      (hw0_c.mul (hψ.comp hinv_c))
    have hlin : duhamelDomCov G s β M D 1 W 0 (plaqCubeCellField s 0) (cellEvenProj M D hD ψ) =
        (duhamelDomCov G s β M D 1 W 0 (plaqCubeCellField s 0) ψ +
          duhamelDomCov G s β M D 1 W 0 (plaqCubeCellField s 0)
            (fun u_in ↦ ψ (cellInvInt M D hD u_in))) / 2 := by
      unfold duhamelDomCov duhamelDomExpect cellEvenProj
      have hp_a : (fun u_in ↦ duhamelDomBoltzmann s β M D 1 W 0 u_in *
            (plaqCubeCellField s 0 (patchDomLinks M D u_in 1) *
              ((ψ u_in + ψ (cellInvInt M D hD u_in)) / 2))) =
          fun u_in ↦ (1 / 2 : ℝ) * (duhamelDomBoltzmann s β M D 1 W 0 u_in *
              (plaqCubeCellField s 0 (patchDomLinks M D u_in 1) * ψ u_in) +
            duhamelDomBoltzmann s β M D 1 W 0 u_in *
              (plaqCubeCellField s 0 (patchDomLinks M D u_in 1) *
                ψ (cellInvInt M D hD u_in))) := by funext u_in; ring
      have hp_b : (fun u_in ↦ duhamelDomBoltzmann s β M D 1 W 0 u_in *
            ((ψ u_in + ψ (cellInvInt M D hD u_in)) / 2)) =
          fun u_in ↦ (1 / 2 : ℝ) * (duhamelDomBoltzmann s β M D 1 W 0 u_in * ψ u_in +
            duhamelDomBoltzmann s β M D 1 W 0 u_in * ψ (cellInvInt M D hD u_in)) := by
        funext u_in; ring
      rw [hp_a, hp_b, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
        MeasureTheory.integral_add hi1 hi2, MeasureTheory.integral_add hi3 hi4]
      ring
    rw [hlin, hc]; ring
  exact ⟨hmp, hodd_zero, heven_eq⟩

/-! ## Section 3 (`CCIO3`). Even-Projected Cold-Ball Shift Identity & All-20-Families `hoffB` -/

/-- Origin-inversion invariance `-x ∈ torusInfBall4D M 0 r ↔ x ∈ torusInfBall4D M 0 r`. -/
theorem torusInfBall4D_origin_sym (M r : ℕ) [NeZero M] (x : Site4D (cube4 M)) :
    -x ∈ torusInfBall4D M 0 r ↔ x ∈ torusInfBall4D M 0 r :=
  (cellInv_involutive_and_invariance (G := Unit) (s := fun _ ↦ 0) (fun _ _ ↦ rfl)
    0 M r 1).2.2.2.2.2.1 x

/-- **`CCIO3a` (`coldBall_shift_at_combFixed_eq_evenProjectedZero_add_var`):**
    **Exact Even-Projected Cold-Ball Duhamel Decomposition (`0` open hypotheses!):**
    on `B_R := torusInfBall4D M 0 R` (`2 <= R`, `4 * R + 4 <= M`), for **every** link configuration
    `U`, `domCondExpect ... B_R Φ_0 U - domCondExpect ... B_R Φ_0 1` equals:
    `beta * duhamelDomCov ... B_R 1 (combFixedConfig4D M U) 0 Φ_0 (cellEvenProj ...
    (domBdryActionCenteredDiff4D ... (combFixedConfig4D M U)))`
    `+ beta * ∫_0^1 (duhamelDomCov ... t - duhamelDomCov ... 0) dt`,
    killing **100% of cell-inversion-odd multipoles** at `t = 0`! -/
theorem coldBall_shift_at_combFixed_eq_evenProjectedZero_add_var
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (β : ℝ) {M R : ℕ} [NeZero M] (hR2 : 2 ≤ R) (h4R4 : 4 * R + 4 ≤ M)
    (U : Link4D (cube4 M) → G) :
    domCondExpect G s β M (torusInfBall4D M 0 R) (plaqCubeCellField s 0) U -
        domCondExpect G s β M (torusInfBall4D M 0 R) (plaqCubeCellField s 0) 1 =
      β * duhamelDomCov G s β M (torusInfBall4D M 0 R) 1 (combFixedConfig4D M U) 0
          (plaqCubeCellField s 0)
          (cellEvenProj M (torusInfBall4D M 0 R) (torusInfBall4D_origin_sym M R)
            (domBdryActionCenteredDiff4D s M (torusInfBall4D M 0 R) (combFixedConfig4D M U))) +
        β * ∫ t in (0 : ℝ)..1,
          (duhamelDomCov G s β M (torusInfBall4D M 0 R) 1 (combFixedConfig4D M U) t
              (plaqCubeCellField s 0)
              (domBdryActionCenteredDiff4D s M (torusInfBall4D M 0 R) (combFixedConfig4D M U)) -
            duhamelDomCov G s β M (torusInfBall4D M 0 R) 1 (combFixedConfig4D M U) 0
              (plaqCubeCellField s 0)
              (domBdryActionCenteredDiff4D s M (torusInfBall4D M 0 R)
                (combFixedConfig4D M U))) := by
  set B_R := torusInfBall4D M 0 R
  have hBR : ∀ x : Site4D (cube4 M), -x ∈ B_R ↔ x ∈ B_R := torusInfBall4D_origin_sym M R
  set U_gf := combFixedConfig4D M U
  set ψ_gf := domBdryActionCenteredDiff4D s M B_R U_gf
  have hΦ_c := continuous_plaqCubeCellField hs (0 : Site4D (cube4 M))
  have hΦ_gi : ∀ (γ : Site4D (cube4 M) → G) (V : Link4D (cube4 M) → G),
      plaqCubeCellField s 0 (gaugeTransform4D γ V) = plaqCubeCellField s 0 V := fun γ V ↦ by
    unfold plaqCubeCellField; congr 1
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [plaquetteHolonomy4D_gaugeTransform, hs_conj]
  have hbdry := card_domBdryPlaqs_le_of_subset_ball (by omega : 1 ≤ R) h4R4 B_R
  have hinner : ∀ u : Site4D (cube4 M), torusInfDist M 0 u < R → u ∈ B_R :=
    fun u hu ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩
  have hΦ_int : ∀ u_in : Subtype (domIntLinkPred M B_R) → G,
      plaqCubeCellField s 0 (patchDomLinks M B_R u_in U_gf) =
        plaqCubeCellField s 0 (patchDomLinks M B_R u_in 1) := fun u_in ↦
    (hbdry.2 hR2 hinner).2 s u_in U_gf 1
  have hgf_eq := (domCondExpect_gaugeTransform4D hs hs_conj β B_R hΦ_c
    (torusSignedCombHolonomy4D M U) U).2 (hΦ_gi _)
  have hftc := duhamelDomExpect_ftc_signed_bdryAction hs β B_R 1 U_gf hΦ_c hΦ_int
  have hcent : (∫ t in (0 : ℝ)..1,
        duhamelDomCov G s β M B_R 1 U_gf t (plaqCubeCellField s 0)
          (domBdryActionDiff4D s M B_R 1 U_gf)) =
      ∫ t in (0 : ℝ)..1,
        duhamelDomCov G s β M B_R 1 U_gf t (plaqCubeCellField s 0) ψ_gf :=
    intervalIntegral.integral_congr fun t _ ↦
      (duhamelDomCov_bdryAction_eq_centered hs β B_R U_gf t hΦ_c).1
  have hp_ugf : Continuous (fun u_in : Subtype (domIntLinkPred M B_R) → G ↦
      patchDomLinks M B_R u_in U_gf) := by
    refine continuous_pi fun e ↦ ?_; unfold patchDomLinks
    by_cases he : domIntLinkPred M B_R e
    · simp only [he, ↓reduceDIte]
      exact continuous_apply (⟨e, he⟩ : Subtype (domIntLinkPred M B_R))
    · simp only [he, ↓reduceDIte]; exact continuous_const
  have hp_1 : Continuous (fun u_in : Subtype (domIntLinkPred M B_R) → G ↦
      patchDomLinks M B_R u_in (1 : Link4D (cube4 M) → G)) := by
    refine continuous_pi fun e ↦ ?_; unfold patchDomLinks
    by_cases he : domIntLinkPred M B_R e
    · simp only [he, ↓reduceDIte]
      exact continuous_apply (⟨e, he⟩ : Subtype (domIntLinkPred M B_R))
    · simp only [he, ↓reduceDIte]; exact continuous_const
  have hψ_c : Continuous ψ_gf := by
    dsimp [ψ_gf]; unfold domBdryActionCenteredDiff4D
    refine continuous_finsetSum _ fun p _ ↦ ?_
    exact ((hs.comp ((continuous_plaquetteHolonomy4D G p).comp hp_ugf)).sub continuous_const).sub
      ((hs.comp ((continuous_plaquetteHolonomy4D G p).comp hp_1)).sub continuous_const)
  have hbd_c : Continuous (domBdryActionDiff4D s M B_R 1 U_gf) := by
    unfold domBdryActionDiff4D
    refine continuous_finsetSum _ fun p _ ↦ ?_
    exact (hs.comp ((continuous_plaquetteHolonomy4D G p).comp hp_ugf)).sub
      (hs.comp ((continuous_plaquetteHolonomy4D G p).comp hp_1))
  have : IsProbabilityMeasure (domLinkHaar4D G M B_R) := by unfold domLinkHaar4D; infer_instance
  let csnd : Continuous
      (Prod.snd : ℝ × (Subtype (domIntLinkPred M B_R) → G) →
        (Subtype (domIntLinkPred M B_R) → G)) := continuous_snd
  have hwt_j : Continuous (fun q : ℝ × (Subtype (domIntLinkPred M B_R) → G) ↦
      duhamelDomBoltzmann s β M B_R 1 U_gf q.1 q.2) := by
    unfold duhamelDomBoltzmann
    exact (((continuous_wilsonBoltzmann4D G hs β).comp hp_1).comp csnd).mul
      (Real.continuous_exp.comp
        (continuous_fst.mul (continuous_const.mul (hbd_c.comp csnd))))
  have hZ_c := continuous_parametric_integral_of_continuous (μ := domLinkHaar4D G M B_R)
    (f := fun (t : ℝ) (u_in : Subtype (domIntLinkPred M B_R) → G) ↦
      duhamelDomBoltzmann s β M B_R 1 U_gf t u_in) hwt_j isCompact_univ
  simp only [Measure.restrict_univ] at hZ_c
  have hc1 := continuous_parametric_integral_of_continuous (μ := domLinkHaar4D G M B_R)
    (f := fun (t : ℝ) (u_in : Subtype (domIntLinkPred M B_R) → G) ↦
      duhamelDomBoltzmann s β M B_R 1 U_gf t u_in *
        (plaqCubeCellField s 0 (patchDomLinks M B_R u_in 1) * ψ_gf u_in))
    (hwt_j.mul (((hΦ_c.comp hp_1).comp csnd).mul (hψ_c.comp csnd)))
    isCompact_univ
  simp only [Measure.restrict_univ] at hc1
  have hc2 := continuous_parametric_integral_of_continuous (μ := domLinkHaar4D G M B_R)
    (f := fun (t : ℝ) (u_in : Subtype (domIntLinkPred M B_R) → G) ↦
      duhamelDomBoltzmann s β M B_R 1 U_gf t u_in *
        plaqCubeCellField s 0 (patchDomLinks M B_R u_in 1))
    (hwt_j.mul ((hΦ_c.comp hp_1).comp csnd)) isCompact_univ
  simp only [Measure.restrict_univ] at hc2
  have hc3 := continuous_parametric_integral_of_continuous (μ := domLinkHaar4D G M B_R)
    (f := fun (t : ℝ) (u_in : Subtype (domIntLinkPred M B_R) → G) ↦
      duhamelDomBoltzmann s β M B_R 1 U_gf t u_in * ψ_gf u_in)
    (hwt_j.mul (hψ_c.comp csnd)) isCompact_univ
  simp only [Measure.restrict_univ] at hc3
  have hZ_ne : ∀ t : ℝ,
      (∫ u_in, duhamelDomBoltzmann s β M B_R 1 U_gf t u_in ∂(domLinkHaar4D G M B_R)) ≠ 0 :=
        by
    intro t
    have hwt_t : Continuous (duhamelDomBoltzmann s β M B_R 1 U_gf t) := by
      unfold duhamelDomBoltzmann
      exact ((continuous_wilsonBoltzmann4D G hs β).comp hp_1).mul
        (Real.continuous_exp.comp (continuous_const.mul (continuous_const.mul hbd_c)))
    obtain ⟨u_min, _, hmin⟩ :=
      isCompact_univ.exists_isMinOn Set.univ_nonempty hwt_t.continuousOn
    have hpos : 0 < duhamelDomBoltzmann s β M B_R 1 U_gf t u_min := by
      unfold duhamelDomBoltzmann wilsonBoltzmann4D
      exact mul_pos (Real.exp_pos _) (Real.exp_pos _)
    have hle := MeasureTheory.integral_mono
      (MeasureTheory.integrable_const (μ := domLinkHaar4D G M B_R)
        (duhamelDomBoltzmann s β M B_R 1 U_gf t u_min))
      (ccio_integrable_domLinkHaar4D M B_R _ hwt_t)
      (fun u ↦ hmin (Set.mem_univ u))
    rw [MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul] at hle
    exact (lt_of_lt_of_le hpos hle).ne'
  let g_cov : ℝ → ℝ :=
    fun t ↦ duhamelDomCov G s β M B_R 1 U_gf t (plaqCubeCellField s 0) ψ_gf
  have hg_cont : Continuous g_cov := by
    have hrew : g_cov = fun t ↦
        (∫ u_in, duhamelDomBoltzmann s β M B_R 1 U_gf t u_in *
            (plaqCubeCellField s 0 (patchDomLinks M B_R u_in 1) * ψ_gf u_in)
          ∂(domLinkHaar4D G M B_R)) /
          (∫ u_in, duhamelDomBoltzmann s β M B_R 1 U_gf t u_in ∂(domLinkHaar4D G M B_R)) -
        ((∫ u_in, duhamelDomBoltzmann s β M B_R 1 U_gf t u_in *
            plaqCubeCellField s 0 (patchDomLinks M B_R u_in 1) ∂(domLinkHaar4D G M B_R)) /
          (∫ u_in, duhamelDomBoltzmann s β M B_R 1 U_gf t u_in ∂(domLinkHaar4D G M B_R))) *
        ((∫ u_in, duhamelDomBoltzmann s β M B_R 1 U_gf t u_in * ψ_gf u_in
            ∂(domLinkHaar4D G M B_R)) /
          (∫ u_in, duhamelDomBoltzmann s β M B_R 1 U_gf t u_in ∂(domLinkHaar4D G M B_R))) :=
      rfl
    rw [hrew]
    exact (hc1.div hZ_c hZ_ne).sub ((hc2.div hZ_c hZ_ne).mul (hc3.div hZ_c hZ_ne))
  have hsplit_int : (∫ t in (0 : ℝ)..1, g_cov t) =
      g_cov 0 + ∫ t in (0 : ℝ)..1, (g_cov t - g_cov 0) := by
    rw [intervalIntegral.integral_sub (hg_cont.intervalIntegrable 0 1)
      (intervalIntegrable_const (c := g_cov 0)), intervalIntegral.integral_const]
    simp
  have heven := (duhamelDomCov_zeroEndpoint_odd_eq_zero_and_even_proj
    hs hs_conj β B_R hBR U_gf).2.2 hψ_c
  have hcf_def : gaugeTransform4D (torusSignedCombHolonomy4D M U) U = U_gf := rfl
  rw [hcf_def] at hgf_eq
  rw [← hgf_eq, hftc, hcent]
  have hint_g : (∫ t in (0 : ℝ)..1,
        duhamelDomCov G s β M B_R 1 U_gf t (plaqCubeCellField s 0) ψ_gf) =
      g_cov 0 + ∫ t in (0 : ℝ)..1, (g_cov t - g_cov 0) := hsplit_int
  rw [hint_g]
  dsimp only [g_cov]
  rw [heven]
  ring

/-- **`CCIO3b` (`hoffB_hlfFree_of_combFixed_ballBridge_and_evenColdBallShift`):**
    **All-20-Families `hoffB` Weld via Even-Projected Cold-Ball Shift + Domain-to-Ball Bridge:**
    decomposes the cold-wall shift `domCondExpect ... D Φ_0 1 - fieldMean` through the origin-
    symmetric ball `B_R = torusInfBall4D M_m 0 R` (`domCondExpect ... D Φ_0 1 - domCondExpect ...
    B_R Φ_0 1` + `domCondExpect ... B_R Φ_0 1 - fieldMean`, where all odd multipoles at `t = 0` on
    `B_R` vanish by `CCIO3a`!) and welds into `SBAG3b`. -/
theorem hoffB_hlfFree_of_combFixed_ballBridge_and_evenColdBallShift
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf C_mgf C_dip C_lin C_br C_ball M_ext δ₀ δ_uv : ℝ} (R₀ : ℕ)
    (hℓ : 0 < ℓ_conf) (hC_mgf : 1 ≤ C_mgf)
    (hC_lin : 0 ≤ C_lin) (hM_ext : 1 ≤ M_ext)
    (hδ₀ : 0 < δ₀) (huv_pos : 0 < δ_uv) (huv_le1 : δ_uv ≤ 1)
    {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop)
    {β_sc : ℕ → ℝ} (hβ_top : Tendsto β_sc atTop atTop)
    (Φ_ext : ∀ m : ℕ, ℕ → (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc) → ℝ)
    (hΦ_ext_meas : ∀ (m R : ℕ), Measurable (Φ_ext m R))
    (hΦ_ext_bdd : ∀ (m R : ℕ), ∃ B_ext : ℝ,
      ∀ W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc, Φ_ext m R W ≤ B_ext)
    (hsigned_gf : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      max R₀ 1 < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ∀ W ∈ roughSpanGoodEvent F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R,
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |duhamelDomCov G_sc F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m)
          (roughStopDom F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W) 1
          (combFixedConfig4D (twoLoopTorusSide M₁ K m) W) t
          (plaqCubeCellField F_sc.wilsonPlaq 0)
          (domBdryActionDiff4D F_sc.wilsonPlaq (twoLoopTorusSide M₁ K m)
            (roughStopDom F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W) 1
            (combFixedConfig4D (twoLoopTorusSide M₁ K m) W))| ≤
          C_dip / ((β_sc m) ^ 2 * (R : ℝ) ^ 4) +
            (C_lin / (β_sc m * (R : ℝ) ^ 4)) * Φ_ext m R W)
    (hext_mgf : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      max R₀ 1 < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (Set.indicator (roughSpanGoodEvent F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R)
          (fun W ↦ Real.exp (((F_sc.c_R * C_mgf)⁻¹ * C_lin) * Φ_ext m R W))) ≤ M_ext)
    (hdom_ball_bridge : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      max R₀ 1 < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ∀ W ∈ roughSpanGoodEvent F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R,
        |domCondExpect G_sc F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m)
            (roughStopDom F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W)
            (plaqCubeCellField F_sc.wilsonPlaq 0) 1 -
          domCondExpect G_sc F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m)
            (torusInfBall4D (twoLoopTorusSide M₁ K m) 0 R)
            (plaqCubeCellField F_sc.wilsonPlaq 0) 1| ≤
          C_br / (β_sc m * (R : ℝ) ^ 4))
    (hball_even_shift : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      max R₀ 1 < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      |domCondExpect G_sc F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m)
          (torusInfBall4D (twoLoopTorusSide M₁ K m) 0 R)
          (plaqCubeCellField F_sc.wilsonPlaq 0) 1 -
        fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          (plaqCubeCellField F_sc.wilsonPlaq)| ≤
        C_ball / (β_sc m * (R : ℝ) ^ 4)) :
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
  have hcw : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      max R₀ 1 < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ∀ W ∈ roughSpanGoodEvent F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R,
        |domCondExpect G_sc F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m)
            (roughStopDom F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W)
            (plaqCubeCellField F_sc.wilsonPlaq 0) 1 -
          fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (plaqCubeCellField F_sc.wilsonPlaq)| ≤
          (C_br + C_ball) / (β_sc m * (R : ℝ) ^ 4) := by
    filter_upwards [hβ_top.eventually_gt_atTop 0, hdom_ball_bridge, hball_even_shift]
      with m hβ_pos hbr hbl R hR_gt hRa W hW
    have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
    set a := domCondExpect G_sc F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m)
      (roughStopDom F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W)
      (plaqCubeCellField F_sc.wilsonPlaq 0) 1
    set b := domCondExpect G_sc F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m)
      (torusInfBall4D (twoLoopTorusSide M₁ K m) 0 R)
      (plaqCubeCellField F_sc.wilsonPlaq 0) 1
    set c := fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
      (plaqCubeCellField F_sc.wilsonPlaq)
    have hsp : a - c = (a - b) + (b - c) := by ring
    rw [hsp]
    have habs := abs_add_le (a - b) (b - c)
    have h1 := hbr R hR_gt hRa W hW
    have h2 := hbl R hR_gt hRa
    have hsum : C_br / (β_sc m * (R : ℝ) ^ 4) + C_ball / (β_sc m * (R : ℝ) ^ 4) =
        (C_br + C_ball) / (β_sc m * (R : ℝ) ^ 4) := by
      field_simp [hβ_pos.ne', hR_pos.ne']
    linarith
  exact hoffB_hlfFree_of_gaugeFixed_signedBdryAction_cov_and_coldWallShift
    F_sc R₀ hℓ hC_mgf hC_lin hM_ext hδ₀ huv_pos huv_le1 hK_top hβ_top
    (fun m _ W ↦ torusSignedCombHolonomy4D (twoLoopTorusSide M₁ K m) W)
    Φ_ext hΦ_ext_meas hΦ_ext_bdd hsigned_gf hext_mgf hcw

/-! ## Section 4 (`CCIO4`). Concrete `SU(2)` / `SU(3)` Odd-Multipole Vanishing & Cell Checks -/

/-- **`CCIO4` (`ccio_su2_su3_odd_multipole_kill_and_invariance_checks`):**
    Concrete `Rule 15.6` verification on `SU2Group` and `SUNGroup 3` (`SU3Group`):
    1. On `torusInfBall4D 16 0 2`, for **every** continuous `f` and **every** `β : ℝ`, `W`, the
       cell-odd projection `f - f ∘ cellInvInt` has **exact zero covariance (`= 0`)** with
       `plaqCubeCellField su2WilsonPlaq 0` at `t = 0`!
    2. Exact `plaqCubeCellField` and `wilsonBoltzmann4D` invariance under `cellInvConfig4D` on
       `SUNGroup 3`. -/
theorem ccio_su2_su3_odd_multipole_kill_and_invariance_checks
    (β : ℝ) (W₂ : Link4D (cube4 16) → SU2Group)
    (U₃ : Link4D (cube4 16) → SUNGroup 3)
    {f : (Subtype (domIntLinkPred 16 (torusInfBall4D 16 0 2)) → SU2Group) → ℝ}
    (hf : Continuous f) :
    duhamelDomCov SU2Group sbagSu2Plaq β 16 (torusInfBall4D 16 0 2) 1 W₂ 0
        (plaqCubeCellField sbagSu2Plaq 0)
        (fun u_in ↦ f u_in -
          f (cellInvInt 16 (torusInfBall4D 16 0 2) (torusInfBall4D_origin_sym 16 2) u_in)) = 0 ∧
    plaqCubeCellField sbagSu3Carrier.wilsonPlaq 0 (cellInvConfig4D U₃) =
      plaqCubeCellField sbagSu3Carrier.wilsonPlaq 0 U₃ ∧
    wilsonBoltzmann4D sbagSu3Carrier.wilsonPlaq β (cellInvConfig4D U₃) =
      wilsonBoltzmann4D sbagSu3Carrier.wilsonPlaq β U₃ := by
  have hs2_c : Continuous sbagSu2Plaq :=
    continuous_charPlaq SU2Group su2FaithfulCarrierRSGT.rep
  have hs2_conj : ∀ h u : SU2Group, sbagSu2Plaq (h * u * h⁻¹) = sbagSu2Plaq u :=
    fun h u ↦ charPlaq_conj SU2Group su2FaithfulCarrierRSGT.rep h u
  have hinv_c : Continuous (cellInvInt (G := SU2Group) 16 (torusInfBall4D 16 0 2)
      (torusInfBall4D_origin_sym 16 2)) :=
    continuous_pi fun e ↦
      (continuous_apply (ccioDomSubEquiv 16 (torusInfBall4D 16 0 2)
        (torusInfBall4D_origin_sym 16 2) e)).inv
  have hinv_invol : ∀ u_in : Subtype (domIntLinkPred 16 (torusInfBall4D 16 0 2)) → SU2Group,
      cellInvInt 16 (torusInfBall4D 16 0 2) (torusInfBall4D_origin_sym 16 2)
        (cellInvInt 16 (torusInfBall4D 16 0 2) (torusInfBall4D_origin_sym 16 2) u_in) = u_in :=
    fun u_in ↦ by
      funext e; unfold cellInvInt
      have h2 : Subtype.mk (cellInvLink4D (cellInvLink4D e.1))
          (((cellInv_involutive_and_invariance (G := SU2Group) (s := fun _ ↦ 0) (fun _ _ ↦ rfl)
            0 16 0 1).2.2.2.2.2.2 (torusInfBall4D 16 0 2) (torusInfBall4D_origin_sym 16 2)
            (cellInvLink4D e.1)).mpr
            (((cellInv_involutive_and_invariance (G := SU2Group) (s :=
              fun _ ↦ 0) (fun _ _ ↦ rfl)
              0 16 0 1).2.2.2.2.2.2 (torusInfBall4D 16 0 2) (torusInfBall4D_origin_sym 16 2)
              e.1).mpr e.2)) = e :=
        Subtype.ext (ccio_cellInvLink4D_involutive e.1)
      rw [h2, inv_inv]
  have hodd := (duhamelDomCov_zeroEndpoint_odd_eq_zero_and_even_proj
    hs2_c hs2_conj β (torusInfBall4D 16 0 2) (torusInfBall4D_origin_sym 16 2) W₂).2.1
    (ψ_odd := fun u_in ↦ f u_in -
      f (cellInvInt 16 (torusInfBall4D 16 0 2) (torusInfBall4D_origin_sym 16 2) u_in))
    (hf.sub (hf.comp hinv_c))
    (fun u_in ↦ by rw [hinv_invol u_in]; ring)
  have hs3_conj : ∀ h u : SUNGroup 3,
      sbagSu3Carrier.wilsonPlaq (h * u * h⁻¹) = sbagSu3Carrier.wilsonPlaq u :=
    fun h u ↦ charPlaq_conj (SUNGroup 3) sbagSu3Carrier.rep h u
  have hc3 := cellInv_involutive_and_invariance hs3_conj β 16 2 U₃
  exact ⟨hodd, hc3.2.2.1, hc3.2.2.2.1⟩

end

end Aperanton.CellCenterInversionAndColdBallOddMultipoleKillHoffB4D
