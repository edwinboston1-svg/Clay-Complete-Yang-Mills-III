/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.RoughStoppingDomainStrongMarkov4D
import Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
import Aperanton.SUNCompactSimpleLieGroup4D

/-!
# Fractal-Perimeter-Immune Stopping-Domain Boundary Duhamel and Shell MGF Weld
(`Aperanton.StoppingDomainSmallFieldDuhamelAndShellMGF4D`)

Serves `DOCS/III-COVARIANT-STAPLED-HESSIAN-AND-CONTINUUM-WALLS-4D-PREREGISTRATION.md`
(`SDSD1`–`SDSD4`, advancing `SDSM1`–`SDSM3` in `Aperanton.RoughStoppingDomainStrongMarkov4D`).

`W = 0` on classical boundary Duhamel interpolation, Leibniz differentiation under the Haar
integral on compact product spaces, and discrete ball-inclusion counting on `ℤ⁴ / M ℤ⁴`. Zero
proof holes, zero custom postulates, zero kernel-bypass evaluators, zero direct `Mathlib.*`
imports.

## Core Geometric-Analytic Observation & `§9BK` Constant-Field Audit

On `W ∈ roughSpanGoodEvent F.wilsonPlaq δ₀ M 0 R` (`4 * R + 4 ≤ M`), the random Dobrushin–Shlosman
stopping domain `D := roughStopDom F.wilsonPlaq δ₀ M 0 R W` satisfies `B_{R-1}(0) ⊆ D ⊆ B_{2R-1}(0)`
(`SDSM1`), while its boundary plaquettes `domBdryPlaqs M D` may form an arbitrarily rough lattice
hypersurface inside `[R - 1, 2 R - 1]`. Crucially, **no `O(R ^ 3)` isoperimetric perimeter bound**
on `∂ D` is needed:
1. Every `p ∈ domBdryPlaqs M D` touches an interior link `domIntLinkPred M D e₁`; since all four
   links of `p` satisfy `linkInUnitCube4D M p.1 e`, we have `p.1 ∈ D`, so `torusInfDist M 0 p.1 <
   2 * R` and `(domBdryPlaqs M D).card ≤ 6 * (4 * R + 1) ^ 4 ≤ 3750 * R ^ 4` (`1 ≤ R`)
   unconditionally for **every** subset `D ⊆ B_{2R-1}(0)`.
2. Whenever `B_{R-1}(0) ⊆ D` (`2 ≤ R`), every `p ∈ domBdryPlaqs M D` has `R - 1 ≤
   torusInfDist M 0 p.1` (hence `R - 2 ≤ torusInfDist M 0 p.1`), and every link read by
   `plaqCubeCellField s 0` lies strictly inside `domIntLinkPred M D`.
3. Boundary Duhamel interpolation between the cold vacuum exterior `W₀ = 1` and `W₁ = W` cancels
   the `u_in`-independent pure-exterior Boltzmann factor identically at `t = 0` and `t = 1`.
4. **Resolution of the `§9BK` (`7d7e145381`) Constant-Magnetic-Field Audit (`SDSM4` `U_unif`):**
   Requiring a `W`-uniform `C_dip / (β ^ 2 * R ^ 8)` bound at **every** `W ∈ roughSpanGoodEvent`
   would imply a pointwise bound `|stopCondCentred W| ≤ C / (β * R ^ 4)`, which fails on `SDSM4`'s
   constant small magnetic field `U_unif ∈ roughSpanGoodEvent` (cell deficit `≥ c₀ > 0` everywhere,
   inducing a linear cross-term `O(c₀ / (β * R ^ 4))` per boundary plaquette). `SDSD3b` and
   `SDSD3c` therefore pair a **`W`-dependent** boundary Duhamel bound
   `C_dip / (β ^ 2 * R ^ 8) + (C_lin / (β * R ^ 8)) * Φ_ext m R W` (`Φ_ext m R 1 = 0`,
   `Φ_ext m R U_unif ~ R ^ 4 * c₀`) with the **integrated Boltzmann MGF bound**
   `ymExpect4D (1_{roughSpanGoodEvent} * exp(((c_R * C_mgf)⁻¹ * (3750 * C_lin)) * Φ_ext m R W))
   ≤ M_ext` and the cold-wall shift `|domCondExpect ... D Φ_0 1 - fieldMean| ≤ C_cw / (β * R ^ 4)`
   (evaluated at exterior `1`, not `W`), discharging `hmgf_shell` with
   `M_mgf = max (2 * M_ext) (Real.exp (2 * (F_sc.c_R * C_mgf)⁻¹ * (R₀ : ℝ) ^ 4))` and welding
   directly into `SDSM3`.

## What this file holds (`19` public declarations)

* **`SDSD1` (`plaqLinks4D`, `domBdryPlaqs`, `domExtActionDiff4D`,
  `card_domBdryPlaqs_le_of_subset_ball`, `domAction_diff_eq_ext_add_bdry`):**
  Boundary plaquette set, outer/inner distance bounds (`torusInfDist ≤ 2 * R` and
  `R - 2 ≤ torusInfDist`), universal `6 * (4 * R + 1) ^ 4 ≤ 3750 * R ^ 4` cardinality bound,
  strict interiority of `plaqCubeCellField s 0` for `2 ≤ R`, and exact `u_in`-independent
  pure-exterior + boundary Wilson action decomposition.
* **`SDSD2` (`domLinkHaar4D`, `domBdryActionDiff4D`, `duhamelDomBoltzmann`, `duhamelDomExpect`,
  `duhamelDomCov`, `duhamelDomExpect_endpoints_and_ftc`,
  `domCondExpect_sub_coldWall_le_sum_bdryCov`):**
  Boundary Duhamel interpolated conditional expectation on `domLinkHaar4D G M D`, exact endpoint
  identities (`t = 0` and `t = 1`), exact `HasDerivAt` + FTC identity, and `sSup` covariance bound
  between `W` and cold vacuum exterior `1` (`0 < β`).
* **`SDSD3` (`abs_stopCondCentred_le_two`,
  `hmgf_shell_of_stoppingDom_bdryDipole_and_coldWallShift`,
  `hoffB_of_stoppingDom_bdryDipole_and_coldWallShift`,
  `all20_stoppingDom_clamp_and_coldWall_zero`):**
  Unconditional `|stopCondCentred| ≤ 2` bound, `§9BK`-compliant `W`-dependent exterior-mode
  `hmgf_shell` discharge with `M_mgf = max (2 * M_ext) (Real.exp (2 * (F_sc.c_R * C_mgf)⁻¹ *
  (R₀ : ℝ) ^ 4))`, direct weld into `SDSM3`, and all-20-family `SimpleFamilyTag20` instantiation.
* **`SDSD4` (`domExtAnnulusSites`, `stoppingExtSmoothEnergy4D`,
  `su2_stoppingDomain_coldWall_zero_clamp_and_bdryCard`):**
  Rule 15.6 unconditional `SU(2)` and `SU(N)` (`2 ≤ N`) verification at `W = 1`, small-`R` clamp
  `R = 1` on `ymExpect4D`, concrete `M = 16, R = 2` boundary plaquette bound `≤ 39366 ≤ 60000`,
  and explicit kernel verification of `stoppingExtSmoothEnergy4D` on `SDSM4`'s constant magnetic
  field `U_unif` (`§9BK.2`–`§9BK.4`).

## What this file does not prove (`Law 51`)

* `(UNB)` is not proved; `hoffB` is not proved; `hseq` and `hmgf` (`hmgf_shell`) are not proved.
* Neither the `W`-dependent boundary Duhamel bound, nor the integrated Boltzmann MGF bound
  `hext_mgf` on `Φ_ext`, nor the cold-wall vacuum shift `C_cw / (β * R ^ 4)`, nor `hlf_span` on
  `roughSpanGoodEvent`, nor `52.8(2)`, `52.8(3)`, nor the 4D continuum Yang–Mills mass gap
  (`CLAY_STATEMENT_4D`) is proved inside this file.
-/

set_option autoImplicit false

namespace Aperanton.StoppingDomainSmallFieldDuhamelAndShellMGF4D

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.WilsonTimeSymmetries4D Aperanton.ContinuumRungBridge4D
open Aperanton.ContinuumO4Restoration4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.RescaledOffDiagShellBound4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.UVCompositeOperatorLocalization4D Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.AllCompactSimpleLieGroups
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.FaithfulRescaledCubeField4D
open Aperanton.OffDiagOSDatum (ballN)
open Aperanton.CarrierSmallBallRate4D (charPlaq_one_dim)
open Aperanton.RoughStoppingDomainStrongMarkov4D
open Aperanton.AllTwentySimpleFamiliesComplete4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.SUNCompactSimpleLieGroup4D

noncomputable section

/-!
## Section 1 (`SDSD1`): Boundary Plaquettes `domBdryPlaqs`, Universal `O(R ^ 4)` Volume Bound,
and Exact Exterior + Boundary Action Decomposition
-/

section BoundaryPlaquettesAndActionSplit

/-- The four oriented boundary links of a 4D lattice plaquette `p = (x, (a, b))`. -/
def plaqLinks4D (M : ℕ) (p : Plaquette4D (cube4 M)) : Finset (Link4D (cube4 M)) :=
  {(p.1, p.2.1.1), (shiftSite4D p.1 p.2.1.1, p.2.1.2),
    (shiftSite4D p.1 p.2.1.2, p.2.1.1), (p.1, p.2.1.2)}

/-- Boundary plaquettes of a finite site domain `D : Finset (Site4D (cube4 M))`: plaquettes
    containing at least one interior link (`domIntLinkPred M D`) AND at least one exterior link
    (`¬ domIntLinkPred M D`). -/
def domBdryPlaqs (M : ℕ) [NeZero M] (D : Finset (Site4D (cube4 M))) :
    Finset (Plaquette4D (cube4 M)) :=
  Finset.univ.filter fun p ↦
    (∃ e₁ ∈ plaqLinks4D M p, domIntLinkPred M D e₁) ∧
    (∃ e₂ ∈ plaqLinks4D M p, ¬ domIntLinkPred M D e₂)

/-- Pure-exterior single-plaquette sum difference (completely independent of interior links
    `u_in : Subtype (domIntLinkPred M D) → G`) over plaquettes touching no interior link of `D`. -/
def domExtActionDiff4D {G : Type*} [Group G] (s : G → ℝ)
    (M : ℕ) [NeZero M] (D : Finset (Site4D (cube4 M)))
    (W₁ W₂ : Link4D (cube4 M) → G) : ℝ :=
  ∑ p ∈ Finset.univ.filter (fun p : Plaquette4D (cube4 M) ↦
      ∀ e ∈ plaqLinks4D M p, ¬ domIntLinkPred M D e),
    (s (plaquetteHolonomy4D W₁ p) - s (plaquetteHolonomy4D W₂ p))

private lemma card_plaqPlane4D_sdsd : Fintype.card PlaqPlane4D = 6 := by
  decide

private lemma torusCoordDist_self_sdsd (M : ℕ) (u : ZMod M) :
    torusCoordDist M u u = 0 := by
  unfold torusCoordDist; simp

private lemma torusCoordDist_symm_sdsd (M : ℕ) (u v : ZMod M) :
    torusCoordDist M u v = torusCoordDist M v u :=
  min_comm _ _

private lemma torusCoordDist_triangle_sdsd {M : ℕ} [NeZero M] (a b c : ZMod M) :
    torusCoordDist M a c ≤ torusCoordDist M a b + torusCoordDist M b c := by
  have hadd_le : ∀ x y : ZMod M, (x + y).val ≤ x.val + y.val := fun x y ↦ by
    rw [ZMod.val_add]; exact Nat.mod_le _ _
  have hsub_le : ∀ x y : ZMod M, min (x - y).val (y - x).val ≤ x.val + y.val := fun x y ↦ by
    have hx : x.val < M := ZMod.val_lt x
    have hy : y.val < M := ZMod.val_lt y
    rcases le_total y.val x.val with hle | hle
    · refine (min_le_left _ _).trans ?_
      have hcast : x - y = ((x.val - y.val : ℕ) : ZMod M) := by
        rw [Nat.cast_sub hle, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      rw [hcast, ZMod.val_natCast_of_lt (by omega)]; omega
    · refine (min_le_right _ _).trans ?_
      have hcast : y - x = ((y.val - x.val : ℕ) : ZMod M) := by
        rw [Nat.cast_sub hle, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      rw [hcast, ZMod.val_natCast_of_lt (by omega)]; omega
  unfold torusCoordDist
  rcases min_cases (a - b).val (b - a).val with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
  rcases min_cases (b - c).val (c - b).val with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
  rw [h1, h2]
  · refine (min_le_left _ _).trans ?_
    have heq : a - c = (a - b) + (b - c) := by ring
    rw [heq]; exact hadd_le _ _
  · have heq1 : a - c = (a - b) - (c - b) := by ring
    have heq2 : c - a = (c - b) - (a - b) := by ring
    rw [heq1, heq2]; exact hsub_le (a - b) (c - b)
  · have heq1 : a - c = (b - c) - (b - a) := by ring
    have heq2 : c - a = (b - a) - (b - c) := by ring
    rw [heq1, heq2, min_comm]; exact hsub_le (b - a) (b - c)
  · refine (min_le_right _ _).trans ?_
    have heq : c - a = (c - b) + (b - a) := by ring
    rw [heq, add_comm]; exact hadd_le _ _

private lemma torusInfDist_symm_sdsd (M : ℕ) (x y : Site4D (cube4 M)) :
    torusInfDist M x y = torusInfDist M y x := by
  unfold torusInfDist
  exact Finset.sup_congr rfl fun μ _ ↦ torusCoordDist_symm_sdsd M (x μ) (y μ)

private lemma torusInfDist_triangle_sdsd {M : ℕ} [NeZero M] (x y z : Site4D (cube4 M)) :
    torusInfDist M x z ≤ torusInfDist M x y + torusInfDist M y z := by
  unfold torusInfDist
  refine Finset.sup_le fun μ _ ↦ ?_
  have ht := torusCoordDist_triangle_sdsd (M := M) (x μ) (y μ) (z μ)
  have h1 : torusCoordDist M (x μ) (y μ) ≤
      Finset.univ.sup fun ν : Fin 4 ↦ torusCoordDist M (x ν) (y ν) :=
    Finset.le_sup (f := fun ν : Fin 4 ↦ torusCoordDist M (x ν) (y ν)) (Finset.mem_univ μ)
  have h2 : torusCoordDist M (y μ) (z μ) ≤
      Finset.univ.sup fun ν : Fin 4 ↦ torusCoordDist M (y ν) (z ν) :=
    Finset.le_sup (f := fun ν : Fin 4 ↦ torusCoordDist M (y ν) (z ν)) (Finset.mem_univ μ)
  omega

private lemma torusCoordDist_add_one_le_sdsd {M : ℕ} [NeZero M] (a : ZMod M) :
    torusCoordDist M a (a + 1) ≤ 1 := by
  have h1 : torusInfDist M (fun _ : Fin 4 ↦ a) (shiftSite4D (fun _ : Fin 4 ↦ a) 0) ≤ 1 :=
    torusInfDist_shiftSite4D_le_one (fun _ : Fin 4 ↦ a) 0
  have hle : torusCoordDist M a (shiftSite4D (fun _ : Fin 4 ↦ a) 0 0) ≤
      torusInfDist M (fun _ : Fin 4 ↦ a) (shiftSite4D (fun _ : Fin 4 ↦ a) 0) :=
    Finset.le_sup (f := fun μ : Fin 4 ↦
      torusCoordDist M a (shiftSite4D (fun _ : Fin 4 ↦ a) 0 μ)) (Finset.mem_univ (0 : Fin 4))
  have hs : shiftSite4D (fun _ : Fin 4 ↦ a) 0 0 = a + 1 := by simp [shiftSite4D]
  rw [hs] at hle
  exact hle.trans h1

private lemma torusCoordDist_le_one_of_eq_or_succ_sdsd {M : ℕ} [NeZero M] {a b : ZMod M}
    (h : a = b ∨ a = b + 1 ∨ b = a + 1) : torusCoordDist M a b ≤ 1 := by
  rcases h with rfl | rfl | rfl
  · exact (le_of_eq (torusCoordDist_self_sdsd M _)).trans (Nat.zero_le 1)
  · exact (le_of_eq (torusCoordDist_symm_sdsd M (b + 1) b)).trans
      (torusCoordDist_add_one_le_sdsd b)
  · exact torusCoordDist_add_one_le_sdsd a

private lemma linkInUnitCube4D_plaqLinks4D {M : ℕ} (p : Plaquette4D (cube4 M))
    {e : Link4D (cube4 M)} (he : e ∈ plaqLinks4D M p) :
    linkInUnitCube4D M p.1 e := by
  have hab : p.2.1.1 ≠ p.2.1.2 := ne_of_lt p.2.2
  simp only [plaqLinks4D, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨rfl, fun _ _ ↦ Or.inl rfl⟩
  · refine ⟨by simp [shiftSite4D, Function.update_of_ne hab.symm], fun ρ hρ ↦ ?_⟩
    by_cases hρa : ρ = p.2.1.1
    · subst hρa; exact Or.inr (by simp [shiftSite4D])
    · exact Or.inl (by simp [shiftSite4D, Function.update_of_ne hρa])
  · refine ⟨by simp [shiftSite4D, Function.update_of_ne hab], fun ρ hρ ↦ ?_⟩
    by_cases hρb : ρ = p.2.1.2
    · subst hρb; exact Or.inr (by simp [shiftSite4D])
    · exact Or.inl (by simp [shiftSite4D, Function.update_of_ne hρb])
  · exact ⟨rfl, fun _ _ ↦ Or.inl rfl⟩

private lemma linkInUnitCube4D_of_cubeFace_sdsd {M : ℕ} (x : Site4D (cube4 M))
    (f : CubeFace4D) :
    linkInUnitCube4D M x (cubeShiftSite x f.1.1, f.1.2.1.1) ∧
    linkInUnitCube4D M x (shiftSite4D (cubeShiftSite x f.1.1) f.1.2.1.1, f.1.2.1.2) ∧
    linkInUnitCube4D M x (shiftSite4D (cubeShiftSite x f.1.1) f.1.2.1.2, f.1.2.1.1) ∧
    linkInUnitCube4D M x (cubeShiftSite x f.1.1, f.1.2.1.2) := by
  set y := cubeShiftSite x f.1.1
  set a := f.1.2.1.1
  set b := f.1.2.1.2
  have ha : f.1.1 a = false := f.2.1
  have hb : f.1.1 b = false := f.2.2
  have hab : a ≠ b := ne_of_lt f.1.2.2
  have hy_coord : ∀ ρ : Fin 4, y ρ = x ρ ∨ y ρ = x ρ + 1 := fun ρ ↦ by
    dsimp only [y]; rw [cubeShiftSite_apply]; cases f.1.1 ρ <;> simp
  have hya : y a = x a := by dsimp only [y]; rw [cubeShiftSite_apply, ha]; simp
  have hyb : y b = x b := by dsimp only [y]; rw [cubeShiftSite_apply, hb]; simp
  refine ⟨⟨hya, fun ρ _ ↦ hy_coord ρ⟩, ?_, ?_, ⟨hyb, fun ρ _ ↦ hy_coord ρ⟩⟩
  · refine ⟨by simp only [shiftSite4D, Function.update_of_ne hab.symm, hyb], fun ρ hρ ↦ ?_⟩
    by_cases hρa : ρ = a
    · rw [hρa]; simp only [shiftSite4D, Function.update_self, hya]; exact Or.inr trivial
    · simp only [shiftSite4D, Function.update_of_ne hρa]; exact hy_coord ρ
  · refine ⟨by simp only [shiftSite4D, Function.update_of_ne hab, hya], fun ρ hρ ↦ ?_⟩
    by_cases hρb : ρ = b
    · rw [hρb]; simp only [shiftSite4D, Function.update_self, hyb]; exact Or.inr trivial
    · simp only [shiftSite4D, Function.update_of_ne hρb]; exact hy_coord ρ

private lemma torusInfDist_le_one_of_linkInUnitCube4D {M : ℕ} [NeZero M]
    {x y : Site4D (cube4 M)} {e : Link4D (cube4 M)}
    (hx : linkInUnitCube4D M x e) (hy : linkInUnitCube4D M y e) :
    torusInfDist M x y ≤ 1 := by
  unfold torusInfDist
  refine Finset.sup_le fun ρ _ ↦ torusCoordDist_le_one_of_eq_or_succ_sdsd ?_
  by_cases hρ : ρ = e.2
  · subst hρ; exact Or.inl (hx.1.symm.trans hy.1)
  · rcases hx.2 ρ hρ with hx0 | hx1 <;> rcases hy.2 ρ hρ with hy0 | hy1
    · exact Or.inl (hx0.symm.trans hy0)
    · exact Or.inr (Or.inl (hx0.symm.trans hy1))
    · exact Or.inr (Or.inr (hy0.symm.trans hx1))
    · exact Or.inl (by have h := hx1.symm.trans hy1; linear_combination h)

private lemma exists_ballCode_twoR {M R : ℕ} [NeZero M] {u : ZMod M}
    (hu : torusCoordDist M 0 u ≤ 2 * R) :
    ∃ c : Fin (4 * R + 1), (((c : ℕ) : ℤ) - ((2 * R : ℕ) : ℤ) : ZMod M) = u := by
  unfold torusCoordDist at hu
  rw [zero_sub, sub_zero] at hu
  rcases min_le_iff.mp hu with hneg | hpos
  · refine ⟨⟨2 * R - (-u).val, by omega⟩, ?_⟩
    have hsub : (((2 * R - (-u).val : ℕ) : ℤ) - ((2 * R : ℕ) : ℤ)) =
        -(((-u).val : ℕ) : ℤ) := by omega
    dsimp only
    rw [← Int.cast_sub, hsub, Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val, neg_neg]
  · refine ⟨⟨2 * R + u.val, by omega⟩, ?_⟩
    have hadd : (((2 * R + u.val : ℕ) : ℤ) - ((2 * R : ℕ) : ℤ)) = ((u.val : ℕ) : ℤ) := by omega
    dsimp only
    rw [← Int.cast_sub, hadd, Int.cast_natCast, ZMod.natCast_zmod_val]

private lemma plaqCubeCellField_zero_patchDomLinks_eq {G : Type*} [Group G] (s : G → ℝ)
    {M R : ℕ} [NeZero M] (hR2 : 2 ≤ R) (D : Finset (Site4D (cube4 M)))
    (hinner : ∀ u : Site4D (cube4 M), torusInfDist M 0 u < R → u ∈ D)
    (u_in : Subtype (domIntLinkPred M D) → G)
    (W₁ W₂ : Link4D (cube4 M) → G) :
    plaqCubeCellField s 0 (patchDomLinks M D u_in W₁) =
      plaqCubeCellField s 0 (patchDomLinks M D u_in W₂) := by
  have hint_of_zero : ∀ e : Link4D (cube4 M), linkInUnitCube4D M 0 e → domIntLinkPred M D e :=
    fun e h0e x hnx hxe ↦ by
      have hd : torusInfDist M 0 x ≤ 1 := by
        rw [torusInfDist_symm_sdsd]
        exact torusInfDist_le_one_of_linkInUnitCube4D hxe h0e
      exact hnx (hinner x (by omega))
  unfold plaqCubeCellField
  congr 1
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  obtain ⟨h1, h2, h3, h4⟩ := linkInUnitCube4D_of_cubeFace_sdsd (0 : Site4D (cube4 M)) f
  have hi1 := hint_of_zero _ h1
  have hi2 := hint_of_zero _ h2
  have hi3 := hint_of_zero _ h3
  have hi4 := hint_of_zero _ h4
  congr 1
  unfold plaquetteHolonomy4D patchDomLinks
  simp only [hi1, hi2, hi3, hi4, ↓reduceDIte]

/-- **SDSD1a (`card_domBdryPlaqs_le_of_subset_ball`):**
    Fractal-perimeter-immune boundary plaquette bounds for **any** site subset
    `D : Finset (Site4D (cube4 M))` (`1 ≤ R`, `4 * R + 4 ≤ M`):
    1. Whenever `∀ v ∈ D, torusInfDist M 0 v < 2 * R`, every `p ∈ domBdryPlaqs M D` satisfies
       `p.1 ∈ D` and `torusInfDist M 0 p.1 ≤ 2 * R`, with `(domBdryPlaqs M D).card ≤
       6 * (4 * R + 1) ^ 4` and `(domBdryPlaqs M D).card ≤ 3750 * R ^ 4` (requiring **zero**
       isoperimetric regularity on `∂ D`);
    2. Whenever `2 ≤ R` and `∀ u, torusInfDist M 0 u < R → u ∈ D`, every `p ∈ domBdryPlaqs M D`
       satisfies `R - 1 ≤ torusInfDist M 0 p.1` and `R - 2 ≤ torusInfDist M 0 p.1`, AND every
       link read by `plaqCubeCellField s 0` lies strictly inside `domIntLinkPred M D`. -/
theorem card_domBdryPlaqs_le_of_subset_ball
    {M R : ℕ} [NeZero M] (hR : 1 ≤ R) (_hM : 4 * R + 4 ≤ M)
    (D : Finset (Site4D (cube4 M))) :
    ((∀ v ∈ D, torusInfDist M 0 v < 2 * R) →
      (∀ p ∈ domBdryPlaqs M D, p.1 ∈ D ∧ torusInfDist M 0 p.1 ≤ 2 * R) ∧
      (domBdryPlaqs M D).card ≤ 6 * (4 * R + 1) ^ 4 ∧
      (domBdryPlaqs M D).card ≤ 3750 * R ^ 4) ∧
    ((2 ≤ R → (∀ u : Site4D (cube4 M), torusInfDist M 0 u < R → u ∈ D) →
      (∀ p ∈ domBdryPlaqs M D,
        R - 1 ≤ torusInfDist M 0 p.1 ∧ R - 2 ≤ torusInfDist M 0 p.1) ∧
      ∀ {G : Type*} [Group G] (s : G → ℝ) (u_in : Subtype (domIntLinkPred M D) → G)
        (W₁ W₂ : Link4D (cube4 M) → G),
        plaqCubeCellField s 0 (patchDomLinks M D u_in W₁) =
          plaqCubeCellField s 0 (patchDomLinks M D u_in W₂))) := by
  refine ⟨fun houter ↦ ?_, fun hR2 hinner ↦ ?_⟩
  · have hp_out : ∀ p ∈ domBdryPlaqs M D, p.1 ∈ D ∧ torusInfDist M 0 p.1 ≤ 2 * R := fun p hp ↦ by
      obtain ⟨⟨e₁, he₁_mem, he₁_in⟩, _⟩ := (Finset.mem_filter.mp hp).2
      have hp1_inD : p.1 ∈ D := by
        by_contra hnot
        exact he₁_in p.1 hnot (linkInUnitCube4D_plaqLinks4D p he₁_mem)
      exact ⟨hp1_inD, (houter p.1 hp1_inD).le⟩
    let decodePlaq : ((Fin 4 → Fin (4 * R + 1)) × PlaqPlane4D) → Plaquette4D (cube4 M) :=
      fun c ↦ (fun μ ↦ (((c.1 μ : ℕ) : ℤ) - ((2 * R : ℕ) : ℤ) : ZMod M), c.2)
    have hsub : domBdryPlaqs M D ⊆ Finset.univ.image decodePlaq := fun p hp ↦ by
      have hd2R : torusInfDist M 0 p.1 ≤ 2 * R := (hp_out p hp).2
      have hcoord : ∀ μ : Fin 4,
          ∃ c : Fin (4 * R + 1), (((c : ℕ) : ℤ) - ((2 * R : ℕ) : ℤ) : ZMod M) = p.1 μ := fun μ ↦ by
        refine exists_ballCode_twoR ?_
        exact (Finset.le_sup (f := fun ν : Fin 4 ↦
          torusCoordDist M ((0 : Site4D (cube4 M)) ν) (p.1 ν)) (Finset.mem_univ μ)).trans hd2R
      choose c0 hc0 using hcoord
      refine Finset.mem_image.mpr ⟨(c0, p.2), Finset.mem_univ _, ?_⟩
      exact Prod.ext (funext hc0) rfl
    have hcard_code :
        Fintype.card ((Fin 4 → Fin (4 * R + 1)) × PlaqPlane4D) = 6 * (4 * R + 1) ^ 4 := by
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
        card_plaqPlane4D_sdsd, Nat.mul_comm]
    have hcard1 : (domBdryPlaqs M D).card ≤ 6 * (4 * R + 1) ^ 4 :=
      (Finset.card_le_card hsub).trans
        (Finset.card_image_le.trans (by rw [Finset.card_univ, hcard_code]))
    have h5R : (4 * R + 1) ^ 4 ≤ (5 * R) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    have hcard2 : (domBdryPlaqs M D).card ≤ 3750 * R ^ 4 := by
      calc (domBdryPlaqs M D).card
          ≤ 6 * (4 * R + 1) ^ 4 := hcard1
        _ ≤ 6 * (5 * R) ^ 4 := Nat.mul_le_mul_left 6 h5R
        _ = 3750 * R ^ 4 := by ring
    exact ⟨hp_out, hcard1, hcard2⟩
  · refine ⟨fun p hp ↦ ?_, fun s u_in W₁ W₂ ↦
      plaqCubeCellField_zero_patchDomLinks_eq s hR2 D hinner u_in W₁ W₂⟩
    obtain ⟨_, ⟨e₂, he₂_mem, he₂_out⟩⟩ := (Finset.mem_filter.mp hp).2
    simp only [domIntLinkPred, not_forall, not_not] at he₂_out
    obtain ⟨x, hx_notD, hx_cube⟩ := he₂_out
    have hx_geR : R ≤ torusInfDist M 0 x := by
      by_contra hlt
      exact hx_notD (hinner x (Nat.lt_of_not_le hlt))
    have hxp1 : torusInfDist M x p.1 ≤ 1 :=
      torusInfDist_le_one_of_linkInUnitCube4D hx_cube (linkInUnitCube4D_plaqLinks4D p he₂_mem)
    have htr := torusInfDist_triangle_sdsd (M := M) 0 p.1 x
    rw [torusInfDist_symm_sdsd M p.1 x] at htr
    omega

/-- **SDSD1b (`domAction_diff_eq_ext_add_bdry`):**
    Exact decomposition of the single-plaquette Wilson action difference between any two exterior
    link configurations `W₁, W₂` patched with interior links `u_in : Subtype (domIntLinkPred M D) →
    G`: all strictly interior plaquettes cancel identically (`0`), leaving the `u_in`-independent
    pure-exterior constant `domExtActionDiff4D s M D W₁ W₂` plus the sum over `domBdryPlaqs M D`. -/
theorem domAction_diff_eq_ext_add_bdry {G : Type*} [Group G] (s : G → ℝ)
    (M : ℕ) [NeZero M] (D : Finset (Site4D (cube4 M)))
    (W₁ W₂ : Link4D (cube4 M) → G)
    (u_in : Subtype (domIntLinkPred M D) → G) :
    (∑ p : Plaquette4D (cube4 M), s (plaquetteHolonomy4D (patchDomLinks M D u_in W₁) p)) -
      (∑ p : Plaquette4D (cube4 M), s (plaquetteHolonomy4D (patchDomLinks M D u_in W₂) p)) =
    domExtActionDiff4D s M D W₁ W₂ +
      ∑ p ∈ domBdryPlaqs M D,
        (s (plaquetteHolonomy4D (patchDomLinks M D u_in W₁) p) -
          s (plaquetteHolonomy4D (patchDomLinks M D u_in W₂) p)) := by
  let extPlaqs : Finset (Plaquette4D (cube4 M)) :=
    Finset.univ.filter fun p ↦ ∀ e ∈ plaqLinks4D M p, ¬ domIntLinkPred M D e
  have hpt : ∀ p : Plaquette4D (cube4 M),
      s (plaquetteHolonomy4D (patchDomLinks M D u_in W₁) p) -
        s (plaquetteHolonomy4D (patchDomLinks M D u_in W₂) p) =
      (if p ∈ extPlaqs then s (plaquetteHolonomy4D W₁ p) - s (plaquetteHolonomy4D W₂ p) else 0) +
      (if p ∈ domBdryPlaqs M D then
        s (plaquetteHolonomy4D (patchDomLinks M D u_in W₁) p) -
          s (plaquetteHolonomy4D (patchDomLinks M D u_in W₂) p)
       else 0) := fun p ↦ by
    have he1_mem : (p.1, p.2.1.1) ∈ plaqLinks4D M p := by simp [plaqLinks4D]
    have he2_mem : (shiftSite4D p.1 p.2.1.1, p.2.1.2) ∈ plaqLinks4D M p := by simp [plaqLinks4D]
    have he3_mem : (shiftSite4D p.1 p.2.1.2, p.2.1.1) ∈ plaqLinks4D M p := by simp [plaqLinks4D]
    have he4_mem : (p.1, p.2.1.2) ∈ plaqLinks4D M p := by simp [plaqLinks4D]
    by_cases hall_in : ∀ e ∈ plaqLinks4D M p, domIntLinkPred M D e
    · have hnot_ext : p ∉ extPlaqs := fun hx ↦
        (Finset.mem_filter.mp hx).2 _ he1_mem (hall_in _ he1_mem)
      have hnot_bdry : p ∉ domBdryPlaqs M D := by
        intro hb
        obtain ⟨_, ⟨e₂, he₂, hn₂⟩⟩ := (Finset.mem_filter.mp hb).2
        exact hn₂ (hall_in e₂ he₂)
      have hhol : plaquetteHolonomy4D (patchDomLinks M D u_in W₁) p =
          plaquetteHolonomy4D (patchDomLinks M D u_in W₂) p := by
        have h1 := hall_in _ he1_mem
        have h2 := hall_in _ he2_mem
        have h3 := hall_in _ he3_mem
        have h4 := hall_in _ he4_mem
        unfold plaquetteHolonomy4D patchDomLinks
        simp only [h1, h2, h3, h4, ↓reduceDIte]
      simp only [hhol, sub_self, hnot_ext, hnot_bdry, ↓reduceIte, add_zero]
    · by_cases hall_out : ∀ e ∈ plaqLinks4D M p, ¬ domIntLinkPred M D e
      · have hin_ext : p ∈ extPlaqs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall_out⟩
        have hnot_bdry : p ∉ domBdryPlaqs M D := by
          intro hb
          obtain ⟨⟨e₁, he₁, hi₁⟩, _⟩ := (Finset.mem_filter.mp hb).2
          exact hall_out e₁ he₁ hi₁
        have hhol : ∀ W : Link4D (cube4 M) → G,
            plaquetteHolonomy4D (patchDomLinks M D u_in W) p = plaquetteHolonomy4D W p := fun W ↦ by
          have h1 := hall_out _ he1_mem
          have h2 := hall_out _ he2_mem
          have h3 := hall_out _ he3_mem
          have h4 := hall_out _ he4_mem
          unfold plaquetteHolonomy4D patchDomLinks
          simp only [h1, h2, h3, h4, ↓reduceDIte]
        simp only [hhol W₁, hhol W₂, hin_ext, hnot_bdry, ↓reduceIte, add_zero]
      · have hnot_ext : p ∉ extPlaqs := fun hx ↦ hall_out (Finset.mem_filter.mp hx).2
        simp only [not_forall, not_not] at hall_in hall_out
        obtain ⟨e₂, he₂, hn₂⟩ := hall_in
        obtain ⟨e₁, he₁, hi₁⟩ := hall_out
        have hin_bdry : p ∈ domBdryPlaqs M D :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨e₁, he₁, hi₁⟩, ⟨e₂, he₂, hn₂⟩⟩
        simp only [hnot_ext, hin_bdry, ↓reduceIte, zero_add]
  rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun p _ ↦ hpt p,
    Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.sum_ite_mem,
    Finset.univ_inter, Finset.univ_inter]
  rfl

end BoundaryPlaquettesAndActionSplit


/-!
## Section 2 (`SDSD2`): Boundary Duhamel Interpolation `duhamelDomExpect` and Cold-Wall
Covariance Bound
-/

section StoppingDomainBoundaryDuhamel

/-- Normalized product Haar probability measure on strict interior links
    `Subtype (domIntLinkPred M D) → G`. -/
def domLinkHaar4D (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (M : ℕ) [NeZero M] (D : Finset (Site4D (cube4 M))) :
    Measure (Subtype (domIntLinkPred M D) → G) :=
  Measure.pi fun _ : Subtype (domIntLinkPred M D) ↦ probHaar G

/-- Boundary plaquette action difference between `W₁` and `W₀` at interior configuration `u_in`. -/
def domBdryActionDiff4D {G : Type*} [Group G] (s : G → ℝ)
    (M : ℕ) [NeZero M] (D : Finset (Site4D (cube4 M)))
    (W₀ W₁ : Link4D (cube4 M) → G) (u_in : Subtype (domIntLinkPred M D) → G) : ℝ :=
  ∑ p ∈ domBdryPlaqs M D,
    (s (plaquetteHolonomy4D (patchDomLinks M D u_in W₁) p) -
      s (plaquetteHolonomy4D (patchDomLinks M D u_in W₀) p))

/-- Boundary-interpolated Wilson Boltzmann weight on `D` at parameter `t ∈ ℝ` between `W₀`
    (`t = 0`) and `W₁` (`t = 1`, up to the `u_in`-independent pure-exterior Boltzmann factor). -/
def duhamelDomBoltzmann {G : Type*} [Group G] (s : G → ℝ) (β : ℝ)
    (M : ℕ) [NeZero M] (D : Finset (Site4D (cube4 M)))
    (W₀ W₁ : Link4D (cube4 M) → G) (t : ℝ)
    (u_in : Subtype (domIntLinkPred M D) → G) : ℝ :=
  wilsonBoltzmann4D s β (patchDomLinks M D u_in W₀) *
    Real.exp (t * (β * domBdryActionDiff4D s M D W₀ W₁ u_in))

/-- Boundary Duhamel interpolated conditional expectation on `domLinkHaar4D G M D` at parameter
    `t : ℝ`. -/
def duhamelDomExpect (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (M : ℕ) [NeZero M] (D : Finset (Site4D (cube4 M)))
    (W₀ W₁ : Link4D (cube4 M) → G) (t : ℝ)
    (Φ : (Link4D (cube4 M) → G) → ℝ) : ℝ :=
  (∫ u_in : Subtype (domIntLinkPred M D) → G,
      duhamelDomBoltzmann s β M D W₀ W₁ t u_in *
        Φ (patchDomLinks M D u_in W₀) ∂(domLinkHaar4D G M D)) /
    (∫ u_in : Subtype (domIntLinkPred M D) → G,
      duhamelDomBoltzmann s β M D W₀ W₁ t u_in ∂(domLinkHaar4D G M D))

/-- Connected covariance under the `t`-interpolated boundary Duhamel Gibbs measure on `D` between
    `u_in ↦ Φ (patchDomLinks M D u_in W₀)` and an interior function `ψ`. -/
def duhamelDomCov (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (M : ℕ) [NeZero M] (D : Finset (Site4D (cube4 M)))
    (W₀ W₁ : Link4D (cube4 M) → G) (t : ℝ)
    (Φ : (Link4D (cube4 M) → G) → ℝ)
    (ψ : (Subtype (domIntLinkPred M D) → G) → ℝ) : ℝ :=
  (∫ u_in : Subtype (domIntLinkPred M D) → G,
      duhamelDomBoltzmann s β M D W₀ W₁ t u_in *
        (Φ (patchDomLinks M D u_in W₀) * ψ u_in) ∂(domLinkHaar4D G M D)) /
    (∫ u_in : Subtype (domIntLinkPred M D) → G,
      duhamelDomBoltzmann s β M D W₀ W₁ t u_in ∂(domLinkHaar4D G M D)) -
  duhamelDomExpect G s β M D W₀ W₁ t Φ *
    ((∫ u_in : Subtype (domIntLinkPred M D) → G,
        duhamelDomBoltzmann s β M D W₀ W₁ t u_in * ψ u_in ∂(domLinkHaar4D G M D)) /
      (∫ u_in : Subtype (domIntLinkPred M D) → G,
        duhamelDomBoltzmann s β M D W₀ W₁ t u_in ∂(domLinkHaar4D G M D)))

private lemma domCondExpect_eq_ratio_sdsd {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (M : ℕ) [NeZero M] (D : Finset (Site4D (cube4 M)))
    (Φ : (Link4D (cube4 M) → G) → ℝ) (W : Link4D (cube4 M) → G) :
    domCondExpect G s β M D Φ W =
      (∫ u_in : Subtype (domIntLinkPred M D) → G,
          wilsonBoltzmann4D s β (patchDomLinks M D u_in W) *
            Φ (patchDomLinks M D u_in W) ∂(domLinkHaar4D G M D)) /
        (∫ u_in : Subtype (domIntLinkPred M D) → G,
          wilsonBoltzmann4D s β (patchDomLinks M D u_in W) ∂(domLinkHaar4D G M D)) :=
  rfl

private lemma continuous_patchDomLinks_uin {G : Type*} [TopologicalSpace G]
    (M : ℕ) [NeZero M] (D : Finset (Site4D (cube4 M))) (W : Link4D (cube4 M) → G) :
    Continuous (fun u_in : Subtype (domIntLinkPred M D) → G ↦ patchDomLinks M D u_in W) := by
  refine continuous_pi fun e ↦ ?_
  unfold patchDomLinks
  by_cases he : domIntLinkPred M D e
  · simp only [he, ↓reduceDIte]
    exact continuous_apply (⟨e, he⟩ : Subtype (domIntLinkPred M D))
  · simp only [he, ↓reduceDIte]
    exact continuous_const

private lemma continuous_domBdryActionDiff4D {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {s : G → ℝ} (hs : Continuous s)
    (M : ℕ) [NeZero M] (D : Finset (Site4D (cube4 M)))
    (W₀ W₁ : Link4D (cube4 M) → G) :
    Continuous (domBdryActionDiff4D s M D W₀ W₁) := by
  unfold domBdryActionDiff4D
  refine continuous_finsetSum _ fun p _ ↦ ?_
  exact (hs.comp ((continuous_plaquetteHolonomy4D G p).comp
    (continuous_patchDomLinks_uin M D W₁))).sub
    (hs.comp ((continuous_plaquetteHolonomy4D G p).comp
      (continuous_patchDomLinks_uin M D W₀)))

private lemma duhamelDomPart_pos {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {M : ℕ} [NeZero M] (D : Finset (Site4D (cube4 M)))
    (W₀ W₁ : Link4D (cube4 M) → G) (t : ℝ) :
    0 < ∫ u_in : Subtype (domIntLinkPred M D) → G,
      duhamelDomBoltzmann s β M D W₀ W₁ t u_in ∂(domLinkHaar4D G M D) := by
  have : IsProbabilityMeasure (domLinkHaar4D G M D) := by unfold domLinkHaar4D; infer_instance
  let f : (Subtype (domIntLinkPred M D) → G) → ℝ := duhamelDomBoltzmann s β M D W₀ W₁ t
  have hf_cont : Continuous f := by
    dsimp only [f]; unfold duhamelDomBoltzmann
    exact ((continuous_wilsonBoltzmann4D G hs β).comp (continuous_patchDomLinks_uin M D W₀)).mul
      (Real.continuous_exp.comp (continuous_const.mul
        (continuous_const.mul (continuous_domBdryActionDiff4D hs M D W₀ W₁))))
  obtain ⟨u₀, _, hu₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hf_cont.continuousOn
  have hmono : (∫ _u : Subtype (domIntLinkPred M D) → G, f u₀ ∂(domLinkHaar4D G M D)) ≤
      ∫ u_in : Subtype (domIntLinkPred M D) → G, f u_in ∂(domLinkHaar4D G M D) :=
    integral_mono (integrable_const _)
      (hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (fun u ↦ hu₀ (Set.mem_univ u))
  rw [integral_const, probReal_univ, one_smul] at hmono
  have hu₀_pos : 0 < f u₀ :=
    mul_pos (wilsonBoltzmann4D_pos s β _) (Real.exp_pos _)
  exact lt_of_lt_of_le hu₀_pos hmono

private lemma hasDerivAt_weighted_exp_integral
    {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {g X : Ω → ℝ} (hg : Continuous g) (hX : Continuous X) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ∫ u : Ω, g u * Real.exp (t * X u) ∂μ)
      (∫ u : Ω, g u * X u * Real.exp (t₀ * X u) ∂μ) t₀ := by
  obtain ⟨Bg, hBg⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  obtain ⟨BX, hBX⟩ := isCompact_univ.exists_bound_of_continuousOn hX.continuousOn
  set Mg : ℝ := max Bg 0
  set MX : ℝ := max BX 0
  have hMg_nn : 0 ≤ Mg := le_max_right _ _
  have hMX_nn : 0 ≤ MX := le_max_right _ _
  have hg_b : ∀ u : Ω, |g u| ≤ Mg := fun u ↦
    (Real.norm_eq_abs _).symm.trans_le ((hBg u (Set.mem_univ u)).trans (le_max_left _ _))
  have hX_b : ∀ u : Ω, |X u| ≤ MX := fun u ↦
    (Real.norm_eq_abs _).symm.trans_le ((hBX u (Set.mem_univ u)).trans (le_max_left _ _))
  have hint : ∀ t : ℝ, Integrable (fun u : Ω ↦ g u * Real.exp (t * X u)) μ := fun t ↦
    (hg.mul (Real.continuous_exp.comp (continuous_const.mul hX))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hF_meas : ∀ᶠ t : ℝ in 𝓝 t₀,
      AEStronglyMeasurable (fun u : Ω ↦ g u * Real.exp (t * X u)) μ :=
    Eventually.of_forall fun t ↦ (hint t).aestronglyMeasurable
  have hF'_cont : Continuous (fun u : Ω ↦ g u * X u * Real.exp (t₀ * X u)) :=
    (hg.mul hX).mul (Real.continuous_exp.comp (continuous_const.mul hX))
  set C_dom : ℝ := Mg * MX * Real.exp ((|t₀| + 1) * MX)
  have h_bound : ∀ᵐ u : Ω ∂μ, ∀ t ∈ Metric.ball t₀ 1,
      ‖g u * X u * Real.exp (t * X u)‖ ≤ C_dom := by
    refine Eventually.of_forall fun u t ht ↦ ?_
    rw [Metric.mem_ball, Real.dist_eq] at ht
    have ht_abs : |t| ≤ |t₀| + 1 := by linarith [abs_sub_abs_le_abs_sub t t₀]
    have harg : t * X u ≤ (|t₀| + 1) * MX :=
      (le_abs_self _).trans ((abs_mul t (X u)).trans_le
        (mul_le_mul ht_abs (hX_b u) (abs_nonneg _) (by positivity)))
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (mul_le_mul (hg_b u) (hX_b u) (abs_nonneg _) hMg_nn)
      (Real.exp_le_exp.mpr harg) (Real.exp_pos _).le (mul_nonneg hMg_nn hMX_nn)
  have h_diff : ∀ᵐ u : Ω ∂μ, ∀ t ∈ Metric.ball t₀ 1,
      HasDerivAt (fun r : ℝ ↦ g u * Real.exp (r * X u))
        (g u * X u * Real.exp (t * X u)) t := by
    refine Eventually.of_forall fun u t _ ↦ ?_
    have hlin : HasDerivAt (fun r : ℝ ↦ r * X u) (X u) t :=
      ((hasDerivAt_id t).mul_const (X u)).congr_deriv (one_mul _)
    exact (hlin.exp.const_mul (g u)).congr_deriv (by ring)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := fun (t : ℝ) (u : Ω) ↦ g u * Real.exp (t * X u))
    (F' := fun (t : ℝ) (u : Ω) ↦ g u * X u * Real.exp (t * X u))
    (x₀ := t₀) (bound := fun _ ↦ C_dom)
    (Metric.ball_mem_nhds t₀ one_pos)
    hF_meas (hint t₀) hF'_cont.aestronglyMeasurable h_bound (integrable_const C_dom) h_diff).2

private lemma continuous_weighted_exp_integral
    {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {g X : Ω → ℝ} (hg : Continuous g) (hX : Continuous X) :
    Continuous (fun t : ℝ ↦ ∫ u : Ω, g u * Real.exp (t * X u) ∂μ) :=
  continuous_iff_continuousAt.mpr fun t₀ ↦
    (hasDerivAt_weighted_exp_integral μ hg hX t₀).continuousAt

private lemma duhamelDomCov_finsetSum {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {M : ℕ} [NeZero M] (D : Finset (Site4D (cube4 M)))
    (W₀ W₁ : Link4D (cube4 M) → G) (t : ℝ)
    {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ)
    {ι : Type*} (S : Finset ι)
    (ψ : ι → (Subtype (domIntLinkPred M D) → G) → ℝ)
    (hψ : ∀ i ∈ S, Continuous (ψ i)) :
    duhamelDomCov G s β M D W₀ W₁ t Φ (fun u_in ↦ ∑ i ∈ S, ψ i u_in) =
      ∑ i ∈ S, duhamelDomCov G s β M D W₀ W₁ t Φ (ψ i) := by
  have : IsProbabilityMeasure (domLinkHaar4D G M D) := by unfold domLinkHaar4D; infer_instance
  have hw_cont : Continuous (duhamelDomBoltzmann s β M D W₀ W₁ t) := by
    unfold duhamelDomBoltzmann
    exact ((continuous_wilsonBoltzmann4D G hs β).comp (continuous_patchDomLinks_uin M D W₀)).mul
      (Real.continuous_exp.comp (continuous_const.mul
        (continuous_const.mul (continuous_domBdryActionDiff4D hs M D W₀ W₁))))
  have hφ_cont : Continuous (fun u_in ↦ Φ (patchDomLinks M D u_in W₀)) :=
    hΦ.comp (continuous_patchDomLinks_uin M D W₀)
  have hint1 : ∀ i ∈ S, Integrable (fun u_in ↦
      duhamelDomBoltzmann s β M D W₀ W₁ t u_in *
        (Φ (patchDomLinks M D u_in W₀) * ψ i u_in)) (domLinkHaar4D G M D) := fun i hi ↦
    (hw_cont.mul (hφ_cont.mul (hψ i hi))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint2 : ∀ i ∈ S, Integrable (fun u_in ↦
      duhamelDomBoltzmann s β M D W₀ W₁ t u_in * ψ i u_in) (domLinkHaar4D G M D) := fun i hi ↦
    (hw_cont.mul (hψ i hi)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsum1 : (∫ u_in, duhamelDomBoltzmann s β M D W₀ W₁ t u_in *
        (Φ (patchDomLinks M D u_in W₀) * ∑ i ∈ S, ψ i u_in) ∂(domLinkHaar4D G M D)) =
      ∑ i ∈ S, ∫ u_in, duhamelDomBoltzmann s β M D W₀ W₁ t u_in *
        (Φ (patchDomLinks M D u_in W₀) * ψ i u_in) ∂(domLinkHaar4D G M D) := by
    have heq : (fun u_in ↦ duhamelDomBoltzmann s β M D W₀ W₁ t u_in *
          (Φ (patchDomLinks M D u_in W₀) * ∑ i ∈ S, ψ i u_in)) =
        fun u_in ↦ ∑ i ∈ S, duhamelDomBoltzmann s β M D W₀ W₁ t u_in *
          (Φ (patchDomLinks M D u_in W₀) * ψ i u_in) := by
      funext u_in; simp_rw [Finset.mul_sum]
    rw [heq, MeasureTheory.integral_finsetSum S hint1]
  have hsum2 : (∫ u_in, duhamelDomBoltzmann s β M D W₀ W₁ t u_in *
        (∑ i ∈ S, ψ i u_in) ∂(domLinkHaar4D G M D)) =
      ∑ i ∈ S, ∫ u_in, duhamelDomBoltzmann s β M D W₀ W₁ t u_in *
        ψ i u_in ∂(domLinkHaar4D G M D) := by
    have heq : (fun u_in ↦ duhamelDomBoltzmann s β M D W₀ W₁ t u_in * ∑ i ∈ S, ψ i u_in) =
        fun u_in ↦ ∑ i ∈ S, duhamelDomBoltzmann s β M D W₀ W₁ t u_in * ψ i u_in := by
      funext u_in; simp_rw [Finset.mul_sum]
    rw [heq, MeasureTheory.integral_finsetSum S hint2]
  unfold duhamelDomCov
  rw [hsum1, hsum2, Finset.sum_div, Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]

private lemma continuous_duhamelDomCov {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {M : ℕ} [NeZero M] (D : Finset (Site4D (cube4 M)))
    (W₀ W₁ : Link4D (cube4 M) → G)
    {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ)
    {ψ : (Subtype (domIntLinkPred M D) → G) → ℝ} (hψ : Continuous ψ) :
    Continuous (fun t : ℝ ↦ duhamelDomCov G s β M D W₀ W₁ t Φ ψ) := by
  have : IsProbabilityMeasure (domLinkHaar4D G M D) := by unfold domLinkHaar4D; infer_instance
  let w0 : (Subtype (domIntLinkPred M D) → G) → ℝ :=
    fun u_in ↦ wilsonBoltzmann4D s β (patchDomLinks M D u_in W₀)
  let X : (Subtype (domIntLinkPred M D) → G) → ℝ :=
    fun u_in ↦ β * domBdryActionDiff4D s M D W₀ W₁ u_in
  let φ : (Subtype (domIntLinkPred M D) → G) → ℝ :=
    fun u_in ↦ Φ (patchDomLinks M D u_in W₀)
  have hw0 : Continuous w0 :=
    (continuous_wilsonBoltzmann4D G hs β).comp (continuous_patchDomLinks_uin M D W₀)
  have hX : Continuous X :=
    continuous_const.mul (continuous_domBdryActionDiff4D hs M D W₀ W₁)
  have hφ : Continuous φ := hΦ.comp (continuous_patchDomLinks_uin M D W₀)
  have hZ_cont : Continuous (fun t : ℝ ↦
      ∫ u_in, duhamelDomBoltzmann s β M D W₀ W₁ t u_in ∂(domLinkHaar4D G M D)) :=
    continuous_weighted_exp_integral (domLinkHaar4D G M D) hw0 hX
  have hZ_ne : ∀ t : ℝ,
      (∫ u_in, duhamelDomBoltzmann s β M D W₀ W₁ t u_in ∂(domLinkHaar4D G M D)) ≠ 0 :=
    fun t ↦ (duhamelDomPart_pos hs β D W₀ W₁ t).ne'
  have hNφ_cont : Continuous (fun t : ℝ ↦
      ∫ u_in, duhamelDomBoltzmann s β M D W₀ W₁ t u_in * φ u_in ∂(domLinkHaar4D G M D)) := by
    have heq : (fun t : ℝ ↦
          ∫ u_in, duhamelDomBoltzmann s β M D W₀ W₁ t u_in * φ u_in ∂(domLinkHaar4D G M D)) =
        fun t : ℝ ↦ ∫ u_in, (w0 u_in * φ u_in) * Real.exp (t * X u_in) ∂(domLinkHaar4D G M D) := by
      funext t
      refine integral_congr_ae (Eventually.of_forall fun u_in ↦ ?_)
      dsimp only [duhamelDomBoltzmann, w0, X, φ]; ring
    rw [heq]
    exact continuous_weighted_exp_integral (domLinkHaar4D G M D) (hw0.mul hφ) hX
  have hNψ_cont : Continuous (fun t : ℝ ↦
      ∫ u_in, duhamelDomBoltzmann s β M D W₀ W₁ t u_in * ψ u_in ∂(domLinkHaar4D G M D)) := by
    have heq : (fun t : ℝ ↦
          ∫ u_in, duhamelDomBoltzmann s β M D W₀ W₁ t u_in * ψ u_in ∂(domLinkHaar4D G M D)) =
        fun t : ℝ ↦ ∫ u_in, (w0 u_in * ψ u_in) * Real.exp (t * X u_in) ∂(domLinkHaar4D G M D) := by
      funext t
      refine integral_congr_ae (Eventually.of_forall fun u_in ↦ ?_)
      dsimp only [duhamelDomBoltzmann, w0, X]; ring
    rw [heq]
    exact continuous_weighted_exp_integral (domLinkHaar4D G M D) (hw0.mul hψ) hX
  have hNφψ_cont : Continuous (fun t : ℝ ↦
      ∫ u_in, duhamelDomBoltzmann s β M D W₀ W₁ t u_in * (φ u_in * ψ u_in)
        ∂(domLinkHaar4D G M D)) := by
    have heq : (fun t : ℝ ↦
          ∫ u_in, duhamelDomBoltzmann s β M D W₀ W₁ t u_in * (φ u_in * ψ u_in)
            ∂(domLinkHaar4D G M D)) =
        fun t : ℝ ↦ ∫ u_in, (w0 u_in * (φ u_in * ψ u_in)) * Real.exp (t * X u_in)
          ∂(domLinkHaar4D G M D) := by
      funext t
      refine integral_congr_ae (Eventually.of_forall fun u_in ↦ ?_)
      dsimp only [duhamelDomBoltzmann, w0, X, φ]; ring
    rw [heq]
    exact continuous_weighted_exp_integral (domLinkHaar4D G M D) (hw0.mul (hφ.mul hψ)) hX
  unfold duhamelDomCov duhamelDomExpect
  exact (hNφψ_cont.div hZ_cont hZ_ne).sub
    ((hNφ_cont.div hZ_cont hZ_ne).mul (hNψ_cont.div hZ_cont hZ_ne))

/-- **SDSD2a (`duhamelDomExpect_endpoints_and_ftc`):**
    Exact endpoint identities, Leibniz derivative `HasDerivAt`, and Fundamental Theorem of Calculus
    formula for `duhamelDomExpect` on `domLinkHaar4D G M D`:
    1. `duhamelDomExpect G s β M D W₀ W₁ 0 Φ = domCondExpect G s β M D Φ W₀`;
    2. Whenever `Φ` depends only on interior links of `D` (`∀ u_in, Φ (patch ... W₁) =
       Φ (patch ... W₀)`), `duhamelDomExpect G s β M D W₀ W₁ 1 Φ = domCondExpect G s β M D Φ W₁`
       (cancelling `Real.exp (β * domExtActionDiff4D s M D W₁ W₀)` identically);
    3. Pointwise `HasDerivAt` in `t : ℝ` and exact FTC integral over `t ∈ [0, 1]`. -/
theorem duhamelDomExpect_endpoints_and_ftc
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {M : ℕ} [NeZero M] (D : Finset (Site4D (cube4 M)))
    (W₀ W₁ : Link4D (cube4 M) → G)
    {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ) :
    duhamelDomExpect G s β M D W₀ W₁ 0 Φ = domCondExpect G s β M D Φ W₀ ∧
    ((∀ u_in : Subtype (domIntLinkPred M D) → G,
        Φ (patchDomLinks M D u_in W₁) = Φ (patchDomLinks M D u_in W₀)) →
      duhamelDomExpect G s β M D W₀ W₁ 1 Φ = domCondExpect G s β M D Φ W₁) ∧
    (∀ t₀ : ℝ, HasDerivAt (fun t : ℝ ↦ duhamelDomExpect G s β M D W₀ W₁ t Φ)
      (β * ∑ p ∈ domBdryPlaqs M D, duhamelDomCov G s β M D W₀ W₁ t₀ Φ
        (fun u_in ↦ s (plaquetteHolonomy4D (patchDomLinks M D u_in W₁) p) -
          s (plaquetteHolonomy4D (patchDomLinks M D u_in W₀) p))) t₀) ∧
    ((∀ u_in : Subtype (domIntLinkPred M D) → G,
        Φ (patchDomLinks M D u_in W₁) = Φ (patchDomLinks M D u_in W₀)) →
      domCondExpect G s β M D Φ W₁ - domCondExpect G s β M D Φ W₀ =
        ∫ t in (0 : ℝ)..1, (β * ∑ p ∈ domBdryPlaqs M D, duhamelDomCov G s β M D W₀ W₁ t Φ
          (fun u_in ↦ s (plaquetteHolonomy4D (patchDomLinks M D u_in W₁) p) -
            s (plaquetteHolonomy4D (patchDomLinks M D u_in W₀) p)))) := by
  have : IsProbabilityMeasure (domLinkHaar4D G M D) := by unfold domLinkHaar4D; infer_instance
  have hend0 : duhamelDomExpect G s β M D W₀ W₁ 0 Φ = domCondExpect G s β M D Φ W₀ := by
    rw [domCondExpect_eq_ratio_sdsd]
    unfold duhamelDomExpect duhamelDomBoltzmann
    simp only [zero_mul, Real.exp_zero, mul_one]
  have hend1 : (∀ u_in : Subtype (domIntLinkPred M D) → G,
        Φ (patchDomLinks M D u_in W₁) = Φ (patchDomLinks M D u_in W₀)) →
      duhamelDomExpect G s β M D W₀ W₁ 1 Φ = domCondExpect G s β M D Φ W₁ := fun hΦ_int ↦ by
    rw [domCondExpect_eq_ratio_sdsd]
    set C_ext : ℝ := Real.exp (β * domExtActionDiff4D s M D W₁ W₀)
    have hC_ne : C_ext ≠ 0 := Real.exp_ne_zero _
    have hboltz : ∀ u_in : Subtype (domIntLinkPred M D) → G,
        wilsonBoltzmann4D s β (patchDomLinks M D u_in W₁) =
          C_ext * duhamelDomBoltzmann s β M D W₀ W₁ 1 u_in := fun u_in ↦ by
      unfold duhamelDomBoltzmann wilsonBoltzmann4D wilsonAction4D domBdryActionDiff4D
      dsimp only [C_ext]
      rw [one_mul, ← Real.exp_add, ← Real.exp_add]
      congr 1
      have hdiff := domAction_diff_eq_ext_add_bdry s M D W₁ W₀ u_in
      linear_combination β * hdiff
    have hnum_eq : (∫ u_in, wilsonBoltzmann4D s β (patchDomLinks M D u_in W₁) *
          Φ (patchDomLinks M D u_in W₁) ∂(domLinkHaar4D G M D)) =
        C_ext * ∫ u_in, duhamelDomBoltzmann s β M D W₀ W₁ 1 u_in *
          Φ (patchDomLinks M D u_in W₀) ∂(domLinkHaar4D G M D) := by
      have h1 : (fun u_in ↦ wilsonBoltzmann4D s β (patchDomLinks M D u_in W₁) *
            Φ (patchDomLinks M D u_in W₁)) =
          fun u_in ↦ C_ext * (duhamelDomBoltzmann s β M D W₀ W₁ 1 u_in *
            Φ (patchDomLinks M D u_in W₀)) := by
        funext u_in; rw [hboltz u_in, hΦ_int u_in, mul_assoc]
      rw [h1, integral_const_mul]
    have hden_eq : (∫ u_in, wilsonBoltzmann4D s β (patchDomLinks M D u_in W₁)
          ∂(domLinkHaar4D G M D)) =
        C_ext * ∫ u_in, duhamelDomBoltzmann s β M D W₀ W₁ 1 u_in ∂(domLinkHaar4D G M D) := by
      simp_rw [hboltz]
      exact integral_const_mul _ _
    unfold duhamelDomExpect
    rw [hnum_eq, hden_eq, mul_div_mul_left _ _ hC_ne]
  have hderiv : ∀ t₀ : ℝ, HasDerivAt (fun t : ℝ ↦ duhamelDomExpect G s β M D W₀ W₁ t Φ)
      (β * ∑ p ∈ domBdryPlaqs M D, duhamelDomCov G s β M D W₀ W₁ t₀ Φ
        (fun u_in ↦ s (plaquetteHolonomy4D (patchDomLinks M D u_in W₁) p) -
          s (plaquetteHolonomy4D (patchDomLinks M D u_in W₀) p))) t₀ := fun t₀ ↦ by
    let w0 : (Subtype (domIntLinkPred M D) → G) → ℝ :=
      fun u_in ↦ wilsonBoltzmann4D s β (patchDomLinks M D u_in W₀)
    let Δ : (Subtype (domIntLinkPred M D) → G) → ℝ := domBdryActionDiff4D s M D W₀ W₁
    let X : (Subtype (domIntLinkPred M D) → G) → ℝ := fun u_in ↦ β * Δ u_in
    let φ : (Subtype (domIntLinkPred M D) → G) → ℝ :=
      fun u_in ↦ Φ (patchDomLinks M D u_in W₀)
    have hw0 : Continuous w0 :=
      (continuous_wilsonBoltzmann4D G hs β).comp (continuous_patchDomLinks_uin M D W₀)
    have hΔ : Continuous Δ := continuous_domBdryActionDiff4D hs M D W₀ W₁
    have hX : Continuous X := continuous_const.mul hΔ
    have hφ : Continuous φ := hΦ.comp (continuous_patchDomLinks_uin M D W₀)
    have hN_eq : (fun t : ℝ ↦
          ∫ u_in, duhamelDomBoltzmann s β M D W₀ W₁ t u_in * φ u_in ∂(domLinkHaar4D G M D)) =
        fun t : ℝ ↦ ∫ u_in, (w0 u_in * φ u_in) * Real.exp (t * X u_in) ∂(domLinkHaar4D G M D) := by
      funext t
      refine integral_congr_ae (Eventually.of_forall fun u_in ↦ ?_)
      dsimp only [duhamelDomBoltzmann, w0, X, Δ, φ]; ring
    have hN_d : HasDerivAt (fun t : ℝ ↦
          ∫ u_in, duhamelDomBoltzmann s β M D W₀ W₁ t u_in * φ u_in ∂(domLinkHaar4D G M D))
        (β * ∫ u_in, duhamelDomBoltzmann s β M D W₀ W₁ t₀ u_in * (φ u_in * Δ u_in)
          ∂(domLinkHaar4D G M D)) t₀ := by
      rw [hN_eq]
      refine (hasDerivAt_weighted_exp_integral (domLinkHaar4D G M D)
        (hw0.mul hφ) hX t₀).congr_deriv ?_
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun u_in ↦ ?_)
      dsimp only [Pi.mul_apply, duhamelDomBoltzmann, w0, X, Δ, φ]; ring
    have hZ_d : HasDerivAt (fun t : ℝ ↦
          ∫ u_in, duhamelDomBoltzmann s β M D W₀ W₁ t u_in ∂(domLinkHaar4D G M D))
        (β * ∫ u_in, duhamelDomBoltzmann s β M D W₀ W₁ t₀ u_in * Δ u_in
          ∂(domLinkHaar4D G M D)) t₀ := by
      refine (hasDerivAt_weighted_exp_integral (domLinkHaar4D G M D) hw0 hX t₀).congr_deriv ?_
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun u_in ↦ ?_)
      dsimp only [duhamelDomBoltzmann, w0, X, Δ]; ring
    have hZ_ne :
        (∫ u_in, duhamelDomBoltzmann s β M D W₀ W₁ t₀ u_in ∂(domLinkHaar4D G M D)) ≠ 0 :=
      (duhamelDomPart_pos hs β D W₀ W₁ t₀).ne'
    refine (hN_d.div hZ_d hZ_ne).congr_deriv ?_
    have hcov_sum := duhamelDomCov_finsetSum hs β D W₀ W₁ t₀ hΦ (domBdryPlaqs M D)
      (fun p u_in ↦ s (plaquetteHolonomy4D (patchDomLinks M D u_in W₁) p) -
        s (plaquetteHolonomy4D (patchDomLinks M D u_in W₀) p))
      (fun p _ ↦ (hs.comp ((continuous_plaquetteHolonomy4D G p).comp
        (continuous_patchDomLinks_uin M D W₁))).sub
        (hs.comp ((continuous_plaquetteHolonomy4D G p).comp
          (continuous_patchDomLinks_uin M D W₀))))
    rw [← hcov_sum]
    dsimp only [duhamelDomCov, duhamelDomExpect, Δ, domBdryActionDiff4D, φ]
    field_simp [hZ_ne]
  refine ⟨hend0, hend1, hderiv, fun hΦ_int ↦ ?_⟩
  have hf'_cont : Continuous (fun t : ℝ ↦
      β * ∑ p ∈ domBdryPlaqs M D, duhamelDomCov G s β M D W₀ W₁ t Φ
        (fun u_in ↦ s (plaquetteHolonomy4D (patchDomLinks M D u_in W₁) p) -
          s (plaquetteHolonomy4D (patchDomLinks M D u_in W₀) p))) :=
    continuous_const.mul (continuous_finsetSum _ fun p _ ↦
      continuous_duhamelDomCov hs β D W₀ W₁ hΦ
        ((hs.comp ((continuous_plaquetteHolonomy4D G p).comp
          (continuous_patchDomLinks_uin M D W₁))).sub
          (hs.comp ((continuous_plaquetteHolonomy4D G p).comp
            (continuous_patchDomLinks_uin M D W₀)))))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ ↦ duhamelDomExpect G s β M D W₀ W₁ t Φ)
    (f' := fun t : ℝ ↦ β * ∑ p ∈ domBdryPlaqs M D, duhamelDomCov G s β M D W₀ W₁ t Φ
      (fun u_in ↦ s (plaquetteHolonomy4D (patchDomLinks M D u_in W₁) p) -
        s (plaquetteHolonomy4D (patchDomLinks M D u_in W₀) p)))
    (a := 0) (b := 1) (fun t _ ↦ hderiv t) (hf'_cont.intervalIntegrable 0 1)
  rw [← hend1 hΦ_int, ← hend0, hftc]

/-- **SDSD2b (`domCondExpect_sub_coldWall_le_sum_bdryCov`):**
    Cold-wall boundary Duhamel bound (`0 < β`): for any interior-supported observable `Φ` on `D`
    (`∀ u_in, Φ (patchDomLinks M D u_in W) = Φ (patchDomLinks M D u_in 1)`), comparing
    `domCondExpect G s β M D Φ W` against the cold vacuum exterior `W₀ = 1` gives
    `|domCondExpect G s β M D Φ W - domCondExpect G s β M D Φ 1| ≤
      β * ∑ p ∈ domBdryPlaqs M D, sSup ((fun t : ℝ ↦ |duhamelDomCov G s β M D 1 W t Φ
        (fun u_in ↦ s (plaquetteHolonomy4D (patchDomLinks M D u_in W) p) -
          s (plaquetteHolonomy4D (patchDomLinks M D u_in 1) p))|) '' Set.Icc 0 1)`. -/
theorem domCondExpect_sub_coldWall_le_sum_bdryCov
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) {β : ℝ} (hβ : 0 < β)
    {M : ℕ} [NeZero M] (D : Finset (Site4D (cube4 M)))
    {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ)
    (W : Link4D (cube4 M) → G)
    (hΦ_int : ∀ u_in : Subtype (domIntLinkPred M D) → G,
      Φ (patchDomLinks M D u_in W) = Φ (patchDomLinks M D u_in 1)) :
    |domCondExpect G s β M D Φ W - domCondExpect G s β M D Φ 1| ≤
      β * ∑ p ∈ domBdryPlaqs M D,
        sSup ((fun t : ℝ ↦ |duhamelDomCov G s β M D 1 W t Φ
          (fun u_in ↦ s (plaquetteHolonomy4D (patchDomLinks M D u_in W) p) -
            s (plaquetteHolonomy4D (patchDomLinks M D u_in 1) p))|) '' Set.Icc 0 1) := by
  have hftc := (duhamelDomExpect_endpoints_and_ftc hs β D 1 W hΦ).2.2.2 hΦ_int
  rw [hftc]
  set S_sup : ℝ := ∑ p ∈ domBdryPlaqs M D,
    sSup ((fun t : ℝ ↦ |duhamelDomCov G s β M D 1 W t Φ
      (fun u_in ↦ s (plaquetteHolonomy4D (patchDomLinks M D u_in W) p) -
        s (plaquetteHolonomy4D (patchDomLinks M D u_in 1) p))|) '' Set.Icc 0 1)
  have hpt : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
      ‖β * ∑ p ∈ domBdryPlaqs M D, duhamelDomCov G s β M D 1 W t Φ
        (fun u_in ↦ s (plaquetteHolonomy4D (patchDomLinks M D u_in W) p) -
          s (plaquetteHolonomy4D (patchDomLinks M D u_in 1) p))‖ ≤ β * S_sup := fun t ht ↦ by
    have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := by
      have hu : Set.uIcc (0 : ℝ) 1 = Set.Icc 0 1 := Set.uIcc_of_le zero_le_one
      rw [← hu]
      exact Set.uIoc_subset_uIcc ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hβ]
    refine mul_le_mul_of_nonneg_left ?_ hβ.le
    calc |∑ p ∈ domBdryPlaqs M D, duhamelDomCov G s β M D 1 W t Φ
            (fun u_in ↦ s (plaquetteHolonomy4D (patchDomLinks M D u_in W) p) -
              s (plaquetteHolonomy4D (patchDomLinks M D u_in 1) p))|
        ≤ ∑ p ∈ domBdryPlaqs M D, |duhamelDomCov G s β M D 1 W t Φ
            (fun u_in ↦ s (plaquetteHolonomy4D (patchDomLinks M D u_in W) p) -
              s (plaquetteHolonomy4D (patchDomLinks M D u_in 1) p))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ S_sup := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          have hcont_p : Continuous (fun r : ℝ ↦ |duhamelDomCov G s β M D 1 W r Φ
              (fun u_in ↦ s (plaquetteHolonomy4D (patchDomLinks M D u_in W) p) -
                s (plaquetteHolonomy4D (patchDomLinks M D u_in 1) p))|) :=
            (continuous_duhamelDomCov hs β D 1 W hΦ
              ((hs.comp ((continuous_plaquetteHolonomy4D G p).comp
                (continuous_patchDomLinks_uin M D W))).sub
                (hs.comp ((continuous_plaquetteHolonomy4D G p).comp
                  (continuous_patchDomLinks_uin M D 1))))).abs
          have hbdd : BddAbove ((fun r : ℝ ↦ |duhamelDomCov G s β M D 1 W r Φ
              (fun u_in ↦ s (plaquetteHolonomy4D (patchDomLinks M D u_in W) p) -
                s (plaquetteHolonomy4D (patchDomLinks M D u_in 1) p))|) '' Set.Icc 0 1) :=
            (isCompact_Icc.image hcont_p).bddAbove
          exact le_csSup hbdd (Set.mem_image_of_mem _ ht_icc)
  have hn := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [Real.norm_eq_abs] at hn
  have h10 : |(1 : ℝ) - 0| = 1 := by norm_num
  rw [h10, mul_one] at hn
  exact hn

private lemma domCondExpect_sub_coldWall_le_card_mul_bound
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) {β : ℝ} (hβ : 0 < β)
    {M : ℕ} [NeZero M] (D : Finset (Site4D (cube4 M)))
    {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ)
    (W : Link4D (cube4 M) → G)
    (hΦ_int : ∀ u_in : Subtype (domIntLinkPred M D) → G,
      Φ (patchDomLinks M D u_in W) = Φ (patchDomLinks M D u_in 1))
    {B_cov : ℝ}
    (hcov : ∀ p ∈ domBdryPlaqs M D, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |duhamelDomCov G s β M D 1 W t Φ
        (fun u_in ↦ s (plaquetteHolonomy4D (patchDomLinks M D u_in W) p) -
          s (plaquetteHolonomy4D (patchDomLinks M D u_in 1) p))| ≤ B_cov) :
    |domCondExpect G s β M D Φ W - domCondExpect G s β M D Φ 1| ≤
      β * ((domBdryPlaqs M D).card : ℝ) * B_cov := by
  have hsum := domCondExpect_sub_coldWall_le_sum_bdryCov hs hβ D hΦ W hΦ_int
  have hterm : ∀ p ∈ domBdryPlaqs M D,
      sSup ((fun t : ℝ ↦ |duhamelDomCov G s β M D 1 W t Φ
        (fun u_in ↦ s (plaquetteHolonomy4D (patchDomLinks M D u_in W) p) -
          s (plaquetteHolonomy4D (patchDomLinks M D u_in 1) p))|) '' Set.Icc 0 1) ≤ B_cov := by
    intro p hp
    have hne : ((fun t : ℝ ↦ |duhamelDomCov G s β M D 1 W t Φ
        (fun u_in ↦ s (plaquetteHolonomy4D (patchDomLinks M D u_in W) p) -
          s (plaquetteHolonomy4D (patchDomLinks M D u_in 1) p))|) '' Set.Icc 0 1).Nonempty :=
      ⟨_, Set.mem_image_of_mem _ (left_mem_Icc.mpr zero_le_one)⟩
    refine csSup_le hne ?_
    rintro _ ⟨t, ht, rfl⟩
    exact hcov p hp t ht
  calc |domCondExpect G s β M D Φ W - domCondExpect G s β M D Φ 1|
      ≤ β * ∑ p ∈ domBdryPlaqs M D,
          sSup ((fun t : ℝ ↦ |duhamelDomCov G s β M D 1 W t Φ
            (fun u_in ↦ s (plaquetteHolonomy4D (patchDomLinks M D u_in W) p) -
              s (plaquetteHolonomy4D (patchDomLinks M D u_in 1) p))|) '' Set.Icc 0 1) := hsum
    _ ≤ β * ∑ _p ∈ domBdryPlaqs M D, B_cov :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) hβ.le
    _ = β * ((domBdryPlaqs M D).card : ℝ) * B_cov := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]

end StoppingDomainBoundaryDuhamel


/-!
## Section 3 (`SDSD3`): Unconditional `≤ 2` Clamp, Boundary-Dipole + Cold-Wall `hmgf_shell`
Discharge, and Direct `SDSM3` `hoffB` Weld
-/

section ShellMGFAndHoffBWeld

private lemma abs_domCondExpect_le_sdsd
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {M : ℕ} [NeZero M] (D : Finset (Site4D (cube4 M)))
    {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ)
    {B : ℝ} (hB : ∀ U, |Φ U| ≤ B) (W : Link4D (cube4 M) → G) :
    |domCondExpect G s β M D Φ W| ≤ B := by
  have : IsProbabilityMeasure (domLinkHaar4D G M D) := by unfold domLinkHaar4D; infer_instance
  rw [domCondExpect_eq_ratio_sdsd]
  have hZ : 0 < ∫ u_in : Subtype (domIntLinkPred M D) → G,
      wilsonBoltzmann4D s β (patchDomLinks M D u_in W) ∂(domLinkHaar4D G M D) := by
    have h0 := duhamelDomPart_pos hs β D W W 0
    unfold duhamelDomBoltzmann at h0
    simpa only [zero_mul, Real.exp_zero, mul_one] using h0
  rw [abs_div, abs_of_pos hZ, div_le_iff₀ hZ]
  have hw_cont : Continuous (fun u_in ↦ wilsonBoltzmann4D s β (patchDomLinks M D u_in W)) :=
    (continuous_wilsonBoltzmann4D G hs β).comp (continuous_patchDomLinks_uin M D W)
  calc |∫ u_in, wilsonBoltzmann4D s β (patchDomLinks M D u_in W) *
          Φ (patchDomLinks M D u_in W) ∂(domLinkHaar4D G M D)|
      ≤ ∫ u_in, ‖wilsonBoltzmann4D s β (patchDomLinks M D u_in W) *
          Φ (patchDomLinks M D u_in W)‖ ∂(domLinkHaar4D G M D) :=
        (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
    _ ≤ ∫ u_in, wilsonBoltzmann4D s β (patchDomLinks M D u_in W) * B
          ∂(domLinkHaar4D G M D) := by
        have hprod_cont : Continuous (fun u_in ↦
            wilsonBoltzmann4D s β (patchDomLinks M D u_in W) *
              Φ (patchDomLinks M D u_in W)) :=
          hw_cont.mul (hΦ.comp (continuous_patchDomLinks_uin M D W))
        refine integral_mono
          (hprod_cont.norm.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          ((hw_cont.mul continuous_const).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)) fun u_in ↦ ?_
        have hw_pos : 0 < wilsonBoltzmann4D s β (patchDomLinks M D u_in W) := Real.exp_pos _
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos hw_pos]
        exact mul_le_mul_of_nonneg_left (hB _) hw_pos.le
    _ = B * ∫ u_in, wilsonBoltzmann4D s β (patchDomLinks M D u_in W) ∂(domLinkHaar4D G M D) := by
        rw [integral_mul_const, mul_comm]

private lemma continuous_domCondExpect_sdsd
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {M : ℕ} [NeZero M] (D : Finset (Site4D (cube4 M)))
    {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ) :
    Continuous (domCondExpect G s β M D Φ) := by
  have : IsProbabilityMeasure (domLinkHaar4D G M D) := by unfold domLinkHaar4D; infer_instance
  have hpatch : Continuous (fun p : (Link4D (cube4 M) → G) × (Subtype (domIntLinkPred M D) → G) ↦
      patchDomLinks M D p.2 p.1) := by
    refine continuous_pi fun e ↦ ?_
    unfold patchDomLinks
    by_cases he : domIntLinkPred M D e
    · simp only [he, ↓reduceDIte]
      exact (continuous_apply (⟨e, he⟩ : Subtype (domIntLinkPred M D))).comp continuous_snd
    · simp only [he, ↓reduceDIte]
      exact (continuous_apply e).comp continuous_fst
  have hB : Continuous (fun p : (Link4D (cube4 M) → G) × (Subtype (domIntLinkPred M D) → G) ↦
      wilsonBoltzmann4D s β (patchDomLinks M D p.2 p.1)) :=
    (continuous_wilsonBoltzmann4D G hs β).comp hpatch
  have hpart_s := continuous_parametric_integral_of_continuous (μ := domLinkHaar4D G M D)
    (f := fun (W : Link4D (cube4 M) → G) (u_in : Subtype (domIntLinkPred M D) → G) ↦
      wilsonBoltzmann4D s β (patchDomLinks M D u_in W)) hB isCompact_univ
  simp only [Measure.restrict_univ] at hpart_s
  have hnum_s := continuous_parametric_integral_of_continuous (μ := domLinkHaar4D G M D)
    (f := fun (W : Link4D (cube4 M) → G) (u_in : Subtype (domIntLinkPred M D) → G) ↦
      wilsonBoltzmann4D s β (patchDomLinks M D u_in W) * Φ (patchDomLinks M D u_in W))
    (hB.mul (hΦ.comp hpatch)) isCompact_univ
  simp only [Measure.restrict_univ] at hnum_s
  have hZ_ne : ∀ W : Link4D (cube4 M) → G,
      (∫ u_in, wilsonBoltzmann4D s β (patchDomLinks M D u_in W) ∂(domLinkHaar4D G M D)) ≠ 0 := by
    intro W
    have h0 := duhamelDomPart_pos hs β D W W 0
    unfold duhamelDomBoltzmann at h0
    simpa only [zero_mul, Real.exp_zero, mul_one] using h0.ne'
  have heq : domCondExpect G s β M D Φ =
      fun W ↦ (∫ u_in, wilsonBoltzmann4D s β (patchDomLinks M D u_in W) *
          Φ (patchDomLinks M D u_in W) ∂(domLinkHaar4D G M D)) /
        (∫ u_in, wilsonBoltzmann4D s β (patchDomLinks M D u_in W) ∂(domLinkHaar4D G M D)) :=
    funext fun W ↦ domCondExpect_eq_ratio_sdsd s β M D Φ W
  rw [heq]
  exact hnum_s.div hpart_s hZ_ne

private lemma measurable_stopCondCentred_sdsd
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β δ₀ : ℝ)
    {M R : ℕ} [NeZero M] (hR : 1 ≤ R) (hM : 4 * R + 4 ≤ M)
    (z : Site4D (cube4 M))
    (ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ)
    (hψ_cont : Continuous (ψ z)) :
    Measurable (stopCondCentred G s β δ₀ M z R ψ) := by
  classical
  have h1 : (fun U ↦ domCondExpect G s β M (roughStopDom s δ₀ M z R U) (ψ z) U) =
      fun U ↦ ∑ D : Finset (Site4D (cube4 M)),
        ({V | roughStopDom s δ₀ M z R V = D}).indicator
          (domCondExpect G s β M D (ψ z)) U := funext fun U ↦ by
    rw [Finset.sum_eq_single (roughStopDom s δ₀ M z R U)]
    · have hmem : U ∈ {V : Link4D (cube4 M) → G |
          roughStopDom s δ₀ M z R V = roughStopDom s δ₀ M z R U} := rfl
      rw [Set.indicator_of_mem hmem]
    · intro D _ hne
      have hnot : U ∉ {V : Link4D (cube4 M) → G | roughStopDom s δ₀ M z R V = D} :=
        fun h ↦ hne (Eq.symm h)
      rw [Set.indicator_of_notMem hnot]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hm : Measurable (fun U ↦ domCondExpect G s β M (roughStopDom s δ₀ M z R U) (ψ z) U) := by
    rw [h1]
    exact Finset.measurable_sum Finset.univ fun D _ ↦
      (continuous_domCondExpect_sdsd hs β D hψ_cont).measurable.indicator
        ((roughStopDom_stopping_and_shell_smallField hs δ₀ hR hM z).2.2.2.2.2.1 D)
  unfold stopCondCentred
  exact hm.sub measurable_const

private lemma ymExpect4D_indicator_le_of_pointwise
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M : ℕ} [NeZero M]
    {E : Set (Link4D (cube4 M) → G)} (hE : MeasurableSet E)
    {f : (Link4D (cube4 M) → G) → ℝ} (hf_meas : Measurable f)
    {B : ℝ} (hB_nn : 0 ≤ B)
    (hf_nn : ∀ U ∈ E, 0 ≤ f U) (hf_le : ∀ U ∈ E, f U ≤ B) :
    ymExpect4D G s β (cube4 M) (E.indicator f) ≤ B := by
  have hBoltz_cont := continuous_wilsonBoltzmann4D G (N := cube4 M) hs β
  have hZ_pos := wilsonPartition4D_pos G hs β (cube4 M)
  have hint_R : Integrable (fun U : Link4D (cube4 M) → G ↦ wilsonBoltzmann4D s β U * B)
      (linkHaar4D G (cube4 M)) :=
    (hBoltz_cont.mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_L : Integrable (fun U : Link4D (cube4 M) → G ↦
      wilsonBoltzmann4D s β U * E.indicator f U) (linkHaar4D G (cube4 M)) := by
    refine hint_R.mono'
      (hBoltz_cont.aestronglyMeasurable.mul (hf_meas.indicator hE).aestronglyMeasurable)
      (Eventually.of_forall fun U ↦ ?_)
    have hw_pos := wilsonBoltzmann4D_pos s β U
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hw_pos]
    by_cases hU : U ∈ E
    · rw [Set.indicator_of_mem hU, abs_of_nonneg (hf_nn U hU)]
      exact mul_le_mul_of_nonneg_left (hf_le U hU) hw_pos.le
    · rw [Set.indicator_of_notMem hU, abs_zero, mul_zero]
      exact mul_nonneg hw_pos.le hB_nn
  have hmono : ymExpect4D G s β (cube4 M) (E.indicator f) ≤
      ymExpect4D G s β (cube4 M) (fun _ ↦ B) := by
    unfold ymExpect4D
    refine div_le_div_of_nonneg_right ?_ hZ_pos.le
    refine integral_mono hint_L hint_R fun U ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (wilsonBoltzmann4D_pos s β U).le
    by_cases hU : U ∈ E
    · rw [Set.indicator_of_mem hU]; exact hf_le U hU
    · rw [Set.indicator_of_notMem hU]; exact hB_nn
  exact hmono.trans_eq (WilsonTimeSymmetries4D.ymExpect4D_const G hs β (cube4 M) B)

/-- **SDSD3a (`abs_stopCondCentred_le_two`):**
    Unconditional pointwise `≤ 2` clamp on `stopCondCentred` for `plaqCubeCellField F.wilsonPlaq`
    across every `FaithfulGaugeCarrier G d`, every `β, δ₀ : ℝ`, every torus side `M` (`[NeZero M]`),
    every center `z`, every radius `R`, and every link configuration `U` (ensuring finite radii
    `1 ≤ R ≤ R₀` are ALWAYS bounded by `Real.exp (2 * (F.c_R * C_mgf)⁻¹ * (R₀ : ℝ) ^ 4)` with zero
    dynamical hypotheses). -/
theorem abs_stopCondCentred_le_two
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (β δ₀ : ℝ)
    {M : ℕ} [NeZero M] (z : Site4D (cube4 M)) (R : ℕ)
    (U : Link4D (cube4 M) → G) :
    |stopCondCentred G F.wilsonPlaq β δ₀ M z R (plaqCubeCellField F.wilsonPlaq) U| ≤ 2 := by
  have hs_cont : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  have hs1_pos : 0 < F.wilsonPlaq 1 := by
    change 0 < charPlaq G F.rep 1; rw [charPlaq_one_dim]
    exact Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_two F.two_le_dim)
  have habs_s : ∀ g : G, |F.wilsonPlaq g| ≤ F.wilsonPlaq 1 := fun g ↦ by
    change |charPlaq G F.rep g| ≤ charPlaq G F.rep 1; rw [charPlaq_one_dim]
    exact abs_charPlaq_le_dim G F.rep g
  have hB0 : ∀ V : Link4D (cube4 M) → G, |plaqCubeCellField F.wilsonPlaq 0 V| ≤ 1 :=
    abs_plaqCubeCellField_le F.wilsonPlaq habs_s hs1_pos 0
  have hBz : ∀ V : Link4D (cube4 M) → G, |plaqCubeCellField F.wilsonPlaq z V| ≤ 1 :=
    abs_plaqCubeCellField_le F.wilsonPlaq habs_s hs1_pos z
  have hμ : |fieldMean F.wilsonPlaq β (cube4 M) (plaqCubeCellField F.wilsonPlaq)| ≤ 1 :=
    (Peristrophe.abs_ymExpect4D_le hs_cont β (plaqCubeCellField F.wilsonPlaq 0)
      continuous_const hB0).trans_eq
      (WilsonTimeSymmetries4D.ymExpect4D_const G hs_cont β (cube4 M) 1)
  have hd : |domCondExpect G F.wilsonPlaq β M (roughStopDom F.wilsonPlaq δ₀ M z R U)
      (plaqCubeCellField F.wilsonPlaq z) U| ≤ 1 :=
    abs_domCondExpect_le_sdsd hs_cont β _ (continuous_plaqCubeCellField hs_cont z) hBz U
  unfold stopCondCentred
  calc |domCondExpect G F.wilsonPlaq β M (roughStopDom F.wilsonPlaq δ₀ M z R U)
          (plaqCubeCellField F.wilsonPlaq z) U -
        fieldMean F.wilsonPlaq β (cube4 M) (plaqCubeCellField F.wilsonPlaq)|
      ≤ |domCondExpect G F.wilsonPlaq β M (roughStopDom F.wilsonPlaq δ₀ M z R U)
          (plaqCubeCellField F.wilsonPlaq z) U| +
        |fieldMean F.wilsonPlaq β (cube4 M) (plaqCubeCellField F.wilsonPlaq)| := abs_sub _ _
    _ ≤ 1 + 1 := add_le_add hd hμ
    _ = 2 := by norm_num

private lemma ymExpect4D_indicator_le_const_mul_indicator
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M : ℕ} [NeZero M]
    {E : Set (Link4D (cube4 M) → G)} (hE : MeasurableSet E)
    {f g : (Link4D (cube4 M) → G) → ℝ} (hf_meas : Measurable f) (hg_meas : Measurable g)
    {K B_g : ℝ} (hK_nn : 0 ≤ K) (hBg_nn : 0 ≤ B_g)
    (hf_nn : ∀ U ∈ E, 0 ≤ f U) (hg_nn : ∀ U ∈ E, 0 ≤ g U)
    (hg_le : ∀ U ∈ E, g U ≤ B_g) (hfg : ∀ U ∈ E, f U ≤ K * g U) :
    ymExpect4D G s β (cube4 M) (E.indicator f) ≤
      K * ymExpect4D G s β (cube4 M) (E.indicator g) := by
  have hBoltz_cont := continuous_wilsonBoltzmann4D G (N := cube4 M) hs β
  have hZ_pos := wilsonPartition4D_pos G hs β (cube4 M)
  have hint_cap_g : Integrable (fun U : Link4D (cube4 M) → G ↦ wilsonBoltzmann4D s β U * B_g)
      (linkHaar4D G (cube4 M)) :=
    (hBoltz_cont.mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_cap_f : Integrable (fun U : Link4D (cube4 M) → G ↦
      wilsonBoltzmann4D s β U * (K * B_g)) (linkHaar4D G (cube4 M)) :=
    (hBoltz_cont.mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_g : Integrable (fun U : Link4D (cube4 M) → G ↦
      wilsonBoltzmann4D s β U * E.indicator g U) (linkHaar4D G (cube4 M)) := by
    refine hint_cap_g.mono'
      (hBoltz_cont.aestronglyMeasurable.mul (hg_meas.indicator hE).aestronglyMeasurable)
      (Eventually.of_forall fun U ↦ ?_)
    have hw_pos := wilsonBoltzmann4D_pos s β U
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hw_pos]
    by_cases hU : U ∈ E
    · rw [Set.indicator_of_mem hU, abs_of_nonneg (hg_nn U hU)]
      exact mul_le_mul_of_nonneg_left (hg_le U hU) hw_pos.le
    · rw [Set.indicator_of_notMem hU, abs_zero, mul_zero]
      exact mul_nonneg hw_pos.le hBg_nn
  have hint_f : Integrable (fun U : Link4D (cube4 M) → G ↦
      wilsonBoltzmann4D s β U * E.indicator f U) (linkHaar4D G (cube4 M)) := by
    refine hint_cap_f.mono'
      (hBoltz_cont.aestronglyMeasurable.mul (hf_meas.indicator hE).aestronglyMeasurable)
      (Eventually.of_forall fun U ↦ ?_)
    have hw_pos := wilsonBoltzmann4D_pos s β U
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hw_pos]
    by_cases hU : U ∈ E
    · rw [Set.indicator_of_mem hU, abs_of_nonneg (hf_nn U hU)]
      exact mul_le_mul_of_nonneg_left
        ((hfg U hU).trans (mul_le_mul_of_nonneg_left (hg_le U hU) hK_nn)) hw_pos.le
    · rw [Set.indicator_of_notMem hU, abs_zero, mul_zero]
      exact mul_nonneg hw_pos.le (mul_nonneg hK_nn hBg_nn)
  unfold ymExpect4D
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ hZ_pos.le
  rw [← integral_const_mul]
  refine integral_mono hint_f (hint_g.const_mul K) fun U ↦ ?_
  have hw_nn := (wilsonBoltzmann4D_pos s β U).le
  by_cases hU : U ∈ E
  · simp only [Set.indicator_of_mem hU]
    have hm := mul_le_mul_of_nonneg_left (hfg U hU) hw_nn
    linarith
  · simp only [Set.indicator_of_notMem hU, mul_zero]; exact le_rfl

/-- **SDSD3b (`hmgf_shell_of_stoppingDom_bdryDipole_and_coldWallShift`, `§9BK`):**
    Discharges `SDSM3`'s stopping-shell sub-exponential MGF premise `hmgf_shell` with explicit
    envelope `max (2 * M_ext) (Real.exp (2 * (F_sc.c_R * C_mgf)⁻¹ * (R₀ : ℝ) ^ 4))` (`1 ≤ R₀`,
    `1 ≤ M_ext`, `Tendsto β_sc atTop atTop`) from:
    1. A **`W`-dependent** boundary plaquette Duhamel bound
       `≤ C_dip / (β_sc m ^ 2 * R ^ 8) + (C_lin / (β_sc m * R ^ 8)) * Φ_ext m R W` across
       `domBdryPlaqs` of `roughStopDom ... W` on `W ∈ roughSpanGoodEvent` (`R₀ < R`), where
       `Φ_ext m R` is a nonnegative measurable bounded exterior smooth-mode functional vanishing
       at `W = 1` (accommodating `SDSM4`'s constant magnetic field `U_unif` per `§9BK`);
    2. Integrated Boltzmann MGF bound `ymExpect4D (1_{roughSpanGoodEvent} *
       exp(((F_sc.c_R * C_mgf)⁻¹ * (3750 * C_lin)) * Φ_ext m R W)) ≤ M_ext` (`R₀ < R`); and
    3. Cold-wall vacuum shift `|domCondExpect ... 1 - fieldMean ...| ≤ C_cw / (β_sc m * R ^ 4)`
       evaluated at exterior `1` on `W ∈ roughSpanGoodEvent` (`R₀ < R`). -/
theorem hmgf_shell_of_stoppingDom_bdryDipole_and_coldWallShift
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf C_mgf C_dip C_lin C_cw M_ext δ₀ δ_uv : ℝ} {R₀ : ℕ}
    (hℓ : 0 < ℓ_conf) (hC_mgf : 1 ≤ C_mgf) (hC_dip : 0 ≤ C_dip)
    (hC_lin : 0 ≤ C_lin) (hC_cw : 0 ≤ C_cw) (hM_ext : 1 ≤ M_ext)
    (huv_pos : 0 < δ_uv) (hR₀ : 1 ≤ R₀)
    {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop)
    {β_sc : ℕ → ℝ} (hβ_top : Tendsto β_sc atTop atTop)
    (Φ_ext : ∀ m : ℕ, ℕ → (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc) → ℝ)
    (hΦ_ext_meas : ∀ (m R : ℕ), Measurable (Φ_ext m R))
    (hΦ_ext_nn : ∀ (m R : ℕ) (W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc),
      0 ≤ Φ_ext m R W)
    (hΦ_ext_one : ∀ (m R : ℕ), Φ_ext m R 1 = 0)
    (hΦ_ext_bdd : ∀ (m R : ℕ), ∃ B_ext : ℝ,
      ∀ W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc, Φ_ext m R W ≤ B_ext)
    (hbdry_dip : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      R₀ < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ∀ W ∈ roughSpanGoodEvent F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R,
      ∀ p ∈ domBdryPlaqs (twoLoopTorusSide M₁ K m)
        (roughStopDom F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W),
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |duhamelDomCov G_sc F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m)
          (roughStopDom F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W) 1 W t
          (plaqCubeCellField F_sc.wilsonPlaq 0)
          (fun u_in ↦
            F_sc.wilsonPlaq (plaquetteHolonomy4D
              (patchDomLinks (twoLoopTorusSide M₁ K m)
                (roughStopDom F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W) u_in W) p) -
            F_sc.wilsonPlaq (plaquetteHolonomy4D
              (patchDomLinks (twoLoopTorusSide M₁ K m)
                (roughStopDom F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W) u_in 1) p))| ≤
          C_dip / ((β_sc m) ^ 2 * (R : ℝ) ^ 8) +
            (C_lin / (β_sc m * (R : ℝ) ^ 8)) * Φ_ext m R W)
    (hext_mgf : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      R₀ < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (Set.indicator (roughSpanGoodEvent F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R)
          (fun W ↦ Real.exp (((F_sc.c_R * C_mgf)⁻¹ * (3750 * C_lin)) * Φ_ext m R W))) ≤ M_ext)
    (hcw_shift : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      R₀ < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ∀ W ∈ roughSpanGoodEvent F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R,
        |domCondExpect G_sc F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m)
            (roughStopDom F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W)
            (plaqCubeCellField F_sc.wilsonPlaq 0) 1 -
          fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (plaqCubeCellField F_sc.wilsonPlaq)| ≤
          C_cw / (β_sc m * (R : ℝ) ^ 4)) :
    ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (Set.indicator (roughSpanGoodEvent F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R)
          (fun U ↦ Real.exp (((F_sc.c_R * C_mgf)⁻¹ * (R : ℝ) ^ 4) *
            |stopCondCentred G_sc F_sc.wilsonPlaq (β_sc m) δ₀ (twoLoopTorusSide M₁ K m) 0 R
              (plaqCubeCellField F_sc.wilsonPlaq) U|))) ≤
        max (2 * M_ext) (Real.exp (2 * (F_sc.c_R * C_mgf)⁻¹ * (R₀ : ℝ) ^ 4)) := by
  have _ := hΦ_ext_one
  have _ := hC_cw
  have _ := huv_pos
  have hM₁_pos : 0 < M₁ := Nat.pos_of_ne_zero (NeZero.ne M₁)
  have hcR : 0 < F_sc.c_R := F_sc.hc_R_pos
  have hs_cont : Continuous F_sc.wilsonPlaq := continuous_charPlaq G_sc F_sc.rep
  have ha_props := twoLoopSpacing_properties hℓ hM₁_pos
  have hIR := (twoLoopTorusSide_physical_ir hℓ hM₁_pos hK_top).2
  have hev_box : ∀ᶠ m : ℕ in atTop,
      δ_uv / 4 + 4 * twoLoopSpacing ℓ_conf M₁ m ≤
        (twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m := by
    have h4a : Tendsto (fun m ↦ δ_uv / 4 + 4 * twoLoopSpacing ℓ_conf M₁ m)
        atTop (𝓝 (δ_uv / 4)) := by
      have ht := (tendsto_const_nhds (x := δ_uv / 4)).add (ha_props.2.2.2.const_mul 4)
      rwa [mul_zero, add_zero] at ht
    filter_upwards [h4a.eventually (eventually_le_nhds (by linarith : δ_uv / 4 < δ_uv / 4 + 1)),
      hIR.eventually (eventually_ge_atTop (δ_uv / 4 + 1))] with m h1 h2
    linarith
  set K_num : ℝ := (F_sc.c_R * C_mgf)⁻¹ * (3750 * C_dip + C_cw)
  set c_tilt : ℝ := (F_sc.c_R * C_mgf)⁻¹ * (3750 * C_lin)
  have hinv_pos : 0 < (F_sc.c_R * C_mgf)⁻¹ := inv_pos.mpr (mul_pos hcR (by linarith))
  have hct_nn : 0 ≤ c_tilt := mul_nonneg hinv_pos.le (by positivity)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hev_rate : ∀ᶠ m : ℕ in atTop, K_num * (β_sc m)⁻¹ ≤ Real.log 2 := by
    have ht0 : Tendsto (fun m : ℕ ↦ K_num * (β_sc m)⁻¹) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using
        (tendsto_inv_atTop_zero.comp hβ_top).const_mul K_num
    exact ht0.eventually (eventually_le_nhds hlog2)
  set M_mgf : ℝ := max (2 * M_ext) (Real.exp (2 * (F_sc.c_R * C_mgf)⁻¹ * (R₀ : ℝ) ^ 4))
  have hM_nn : 0 ≤ M_mgf := (by linarith : (0 : ℝ) ≤ 2 * M_ext).trans (le_max_left _ _)
  filter_upwards [hβ_top.eventually_ge_atTop (1 : ℝ), hev_rate, hev_box,
    hbdry_dip, hext_mgf, hcw_shift]
    with m hβ1 hrate hbox hm_dip hm_ext hm_cw R hR1 hRa
  set M_m := twoLoopTorusSide M₁ K m
  have _ : NeZero M_m := ⟨(twoLoopTorusSide_pos hM₁_pos K m).ne'⟩
  have hβ_pos : 0 < β_sc m := by linarith
  have h4R4 : 4 * R + 4 ≤ M_m := by
    have hmul : ((4 * R + 4 : ℕ) : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤
        (M_m : ℝ) * twoLoopSpacing ℓ_conf M₁ m := by
      push_cast; nlinarith [huv_pos]
    exact_mod_cast le_of_mul_le_mul_right hmul (ha_props.1 m)
  have hsdsm := roughStopDom_stopping_and_shell_smallField hs_cont δ₀ hR1 h4R4
    (0 : Site4D (cube4 M_m))
  have hG_meas : MeasurableSet (roughSpanGoodEvent F_sc.wilsonPlaq δ₀ M_m 0 R) :=
    hsdsm.2.2.2.2.1
  have hsc_meas : Measurable (stopCondCentred G_sc F_sc.wilsonPlaq (β_sc m) δ₀ M_m 0 R
      (plaqCubeCellField F_sc.wilsonPlaq)) :=
    measurable_stopCondCentred_sdsd hs_cont (β_sc m) δ₀ hR1 h4R4 0
      (plaqCubeCellField F_sc.wilsonPlaq) (continuous_plaqCubeCellField hs_cont 0)
  have hf_meas : Measurable (fun U : Link4D (cube4 M_m) → G_sc ↦
      Real.exp (((F_sc.c_R * C_mgf)⁻¹ * (R : ℝ) ^ 4) *
        |stopCondCentred G_sc F_sc.wilsonPlaq (β_sc m) δ₀ M_m 0 R
          (plaqCubeCellField F_sc.wilsonPlaq) U|)) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul hsc_meas.abs)
  rcases le_or_gt R R₀ with hR_le | hR_gt
  · refine ymExpect4D_indicator_le_of_pointwise hs_cont (β_sc m) hG_meas hf_meas hM_nn
      (fun U _ ↦ (Real.exp_pos _).le) fun W _ ↦ ?_
    have h2 := abs_stopCondCentred_le_two F_sc (β_sc m) δ₀ (0 : Site4D (cube4 M_m)) R W
    have hR4 : (R : ℝ) ^ 4 ≤ (R₀ : ℝ) ^ 4 :=
      pow_le_pow_left₀ (Nat.cast_nonneg R) (Nat.cast_le.mpr hR_le) 4
    have hexp_arg : ((F_sc.c_R * C_mgf)⁻¹ * (R : ℝ) ^ 4) *
          |stopCondCentred G_sc F_sc.wilsonPlaq (β_sc m) δ₀ M_m 0 R
            (plaqCubeCellField F_sc.wilsonPlaq) W| ≤
        2 * (F_sc.c_R * C_mgf)⁻¹ * (R₀ : ℝ) ^ 4 := by
      have h1 : ((F_sc.c_R * C_mgf)⁻¹ * (R : ℝ) ^ 4) *
            |stopCondCentred G_sc F_sc.wilsonPlaq (β_sc m) δ₀ M_m 0 R
              (plaqCubeCellField F_sc.wilsonPlaq) W| ≤
          ((F_sc.c_R * C_mgf)⁻¹ * (R₀ : ℝ) ^ 4) * 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hR4 hinv_pos.le) h2
          (abs_nonneg _) (mul_nonneg hinv_pos.le (pow_nonneg (Nat.cast_nonneg R₀) 4))
      linarith
    exact (Real.exp_le_exp.mpr hexp_arg).trans (le_max_right _ _)
  · have hR2 : 2 ≤ R := by omega
    have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
    obtain ⟨B_ext, hB_ext⟩ := hΦ_ext_bdd m R
    have hg_meas : Measurable (fun W : Link4D (cube4 M_m) → G_sc ↦
        Real.exp (c_tilt * Φ_ext m R W)) :=
      Real.continuous_exp.measurable.comp (measurable_const.mul (hΦ_ext_meas m R))
    have hpt_fg : ∀ W ∈ roughSpanGoodEvent F_sc.wilsonPlaq δ₀ M_m 0 R,
        Real.exp (((F_sc.c_R * C_mgf)⁻¹ * (R : ℝ) ^ 4) *
          |stopCondCentred G_sc F_sc.wilsonPlaq (β_sc m) δ₀ M_m 0 R
            (plaqCubeCellField F_sc.wilsonPlaq) W|) ≤
          2 * Real.exp (c_tilt * Φ_ext m R W) := fun W hW ↦ by
      set D := roughStopDom F_sc.wilsonPlaq δ₀ M_m 0 R W
      obtain ⟨hinner, houter, _, _⟩ := hsdsm.2.2.2.1 W hW
      have hbdry := card_domBdryPlaqs_le_of_subset_ball hR1 h4R4 D
      have hcard_r : ((domBdryPlaqs M_m D).card : ℝ) ≤ 3750 * (R : ℝ) ^ 4 := by
        exact_mod_cast (hbdry.1 houter).2.2
      have hΦ_int : ∀ u_in : Subtype (domIntLinkPred M_m D) → G_sc,
          plaqCubeCellField F_sc.wilsonPlaq 0 (patchDomLinks M_m D u_in W) =
            plaqCubeCellField F_sc.wilsonPlaq 0 (patchDomLinks M_m D u_in 1) := fun u_in ↦
        (hbdry.2 hR2 hinner).2 F_sc.wilsonPlaq u_in W 1
      have hΦ_nn : 0 ≤ Φ_ext m R W := hΦ_ext_nn m R W
      have hcov_nn : 0 ≤ C_dip / ((β_sc m) ^ 2 * (R : ℝ) ^ 8) +
            (C_lin / (β_sc m * (R : ℝ) ^ 8)) * Φ_ext m R W :=
        add_nonneg (div_nonneg hC_dip (mul_nonneg (sq_nonneg _) (pow_nonneg hR_pos.le 8)))
          (mul_nonneg (div_nonneg hC_lin (mul_nonneg hβ_pos.le (pow_nonneg hR_pos.le 8))) hΦ_nn)
      have hduh := domCondExpect_sub_coldWall_le_card_mul_bound hs_cont hβ_pos D
        (continuous_plaqCubeCellField hs_cont 0) W hΦ_int
        (hm_dip R hR_gt hRa W hW)
      have hduh_r : |domCondExpect G_sc F_sc.wilsonPlaq (β_sc m) M_m D
            (plaqCubeCellField F_sc.wilsonPlaq 0) W -
          domCondExpect G_sc F_sc.wilsonPlaq (β_sc m) M_m D
            (plaqCubeCellField F_sc.wilsonPlaq 0) 1| ≤
          (3750 * C_dip) / (β_sc m * (R : ℝ) ^ 4) +
            ((3750 * C_lin) / (R : ℝ) ^ 4) * Φ_ext m R W := by
        calc |domCondExpect G_sc F_sc.wilsonPlaq (β_sc m) M_m D
                (plaqCubeCellField F_sc.wilsonPlaq 0) W -
              domCondExpect G_sc F_sc.wilsonPlaq (β_sc m) M_m D
                (plaqCubeCellField F_sc.wilsonPlaq 0) 1|
            ≤ β_sc m * ((domBdryPlaqs M_m D).card : ℝ) *
                (C_dip / ((β_sc m) ^ 2 * (R : ℝ) ^ 8) +
                  (C_lin / (β_sc m * (R : ℝ) ^ 8)) * Φ_ext m R W) := hduh
          _ ≤ β_sc m * (3750 * (R : ℝ) ^ 4) *
                (C_dip / ((β_sc m) ^ 2 * (R : ℝ) ^ 8) +
                  (C_lin / (β_sc m * (R : ℝ) ^ 8)) * Φ_ext m R W) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hcard_r hβ_pos.le) hcov_nn
          _ = (3750 * C_dip) / (β_sc m * (R : ℝ) ^ 4) +
                ((3750 * C_lin) / (R : ℝ) ^ 4) * Φ_ext m R W := by
              field_simp [hβ_pos.ne', hR_pos.ne']
      have hcw_r := hm_cw R hR_gt hRa W hW
      have htot : |stopCondCentred G_sc F_sc.wilsonPlaq (β_sc m) δ₀ M_m 0 R
            (plaqCubeCellField F_sc.wilsonPlaq) W| ≤
          (3750 * C_dip + C_cw) / (β_sc m * (R : ℝ) ^ 4) +
            ((3750 * C_lin) / (R : ℝ) ^ 4) * Φ_ext m R W := by
        unfold stopCondCentred
        have hsplit : domCondExpect G_sc F_sc.wilsonPlaq (β_sc m) M_m D
              (plaqCubeCellField F_sc.wilsonPlaq 0) W -
            fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 M_m) (plaqCubeCellField F_sc.wilsonPlaq) =
          (domCondExpect G_sc F_sc.wilsonPlaq (β_sc m) M_m D
              (plaqCubeCellField F_sc.wilsonPlaq 0) W -
            domCondExpect G_sc F_sc.wilsonPlaq (β_sc m) M_m D
              (plaqCubeCellField F_sc.wilsonPlaq 0) 1) +
          (domCondExpect G_sc F_sc.wilsonPlaq (β_sc m) M_m D
              (plaqCubeCellField F_sc.wilsonPlaq 0) 1 -
            fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
              (plaqCubeCellField F_sc.wilsonPlaq)) := by ring
        change |domCondExpect G_sc F_sc.wilsonPlaq (β_sc m) M_m D
            (plaqCubeCellField F_sc.wilsonPlaq 0) W -
          fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
            (plaqCubeCellField F_sc.wilsonPlaq)| ≤ _
        rw [hsplit]
        have habs := abs_add_le
          (domCondExpect G_sc F_sc.wilsonPlaq (β_sc m) M_m D
            (plaqCubeCellField F_sc.wilsonPlaq 0) W -
            domCondExpect G_sc F_sc.wilsonPlaq (β_sc m) M_m D
              (plaqCubeCellField F_sc.wilsonPlaq 0) 1)
          (domCondExpect G_sc F_sc.wilsonPlaq (β_sc m) M_m D
            (plaqCubeCellField F_sc.wilsonPlaq 0) 1 -
            fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
              (plaqCubeCellField F_sc.wilsonPlaq))
        have hsum := add_le_add hduh_r hcw_r
        have hcomb : (3750 * C_dip) / (β_sc m * (R : ℝ) ^ 4) +
              ((3750 * C_lin) / (R : ℝ) ^ 4) * Φ_ext m R W +
              C_cw / (β_sc m * (R : ℝ) ^ 4) =
            (3750 * C_dip + C_cw) / (β_sc m * (R : ℝ) ^ 4) +
              ((3750 * C_lin) / (R : ℝ) ^ 4) * Φ_ext m R W := by
          field_simp [hβ_pos.ne', hR_pos.ne']; ring
        linarith
      have hprod_le : ((F_sc.c_R * C_mgf)⁻¹ * (R : ℝ) ^ 4) *
            |stopCondCentred G_sc F_sc.wilsonPlaq (β_sc m) δ₀ M_m 0 R
              (plaqCubeCellField F_sc.wilsonPlaq) W| ≤
          Real.log 2 + c_tilt * Φ_ext m R W := by
        calc ((F_sc.c_R * C_mgf)⁻¹ * (R : ℝ) ^ 4) *
              |stopCondCentred G_sc F_sc.wilsonPlaq (β_sc m) δ₀ M_m 0 R
                (plaqCubeCellField F_sc.wilsonPlaq) W|
            ≤ ((F_sc.c_R * C_mgf)⁻¹ * (R : ℝ) ^ 4) *
                ((3750 * C_dip + C_cw) / (β_sc m * (R : ℝ) ^ 4) +
                  ((3750 * C_lin) / (R : ℝ) ^ 4) * Φ_ext m R W) :=
              mul_le_mul_of_nonneg_left htot
                (mul_nonneg hinv_pos.le (pow_nonneg hR_pos.le 4))
          _ = K_num * (β_sc m)⁻¹ + c_tilt * Φ_ext m R W := by
              dsimp only [K_num, c_tilt]
              field_simp [hβ_pos.ne', hR_pos.ne']
          _ ≤ Real.log 2 + c_tilt * Φ_ext m R W := by linarith
      calc Real.exp (((F_sc.c_R * C_mgf)⁻¹ * (R : ℝ) ^ 4) *
              |stopCondCentred G_sc F_sc.wilsonPlaq (β_sc m) δ₀ M_m 0 R
                (plaqCubeCellField F_sc.wilsonPlaq) W|)
          ≤ Real.exp (Real.log 2 + c_tilt * Φ_ext m R W) := Real.exp_le_exp.mpr hprod_le
        _ = 2 * Real.exp (c_tilt * Φ_ext m R W) := by
            rw [Real.exp_add, Real.exp_log zero_lt_two]
    have hdom := ymExpect4D_indicator_le_const_mul_indicator hs_cont (β_sc m)
      hG_meas hf_meas hg_meas (by norm_num : (0 : ℝ) ≤ 2)
      (Real.exp_pos (c_tilt * max B_ext 0)).le
      (fun U _ ↦ (Real.exp_pos _).le) (fun U _ ↦ (Real.exp_pos _).le)
      (fun U _ ↦ Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left ((hB_ext U).trans (le_max_left _ _)) hct_nn))
      hpt_fg
    calc ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
            (Set.indicator (roughSpanGoodEvent F_sc.wilsonPlaq δ₀ M_m 0 R)
              (fun U ↦ Real.exp (((F_sc.c_R * C_mgf)⁻¹ * (R : ℝ) ^ 4) *
                |stopCondCentred G_sc F_sc.wilsonPlaq (β_sc m) δ₀ M_m 0 R
                  (plaqCubeCellField F_sc.wilsonPlaq) U|)))
        ≤ 2 * ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
            (Set.indicator (roughSpanGoodEvent F_sc.wilsonPlaq δ₀ M_m 0 R)
              (fun W ↦ Real.exp (c_tilt * Φ_ext m R W))) := hdom
      _ ≤ 2 * M_ext := mul_le_mul_of_nonneg_left (hm_ext R hR_gt hRa) (by norm_num)
      _ ≤ M_mgf := le_max_left _ _

/-- **SDSD3c (`hoffB_of_stoppingDom_bdryDipole_and_coldWallShift`, `§9BK`):**
    Direct weld of `SDSD3b` into `RoughStoppingDomainStrongMarkov4D`'s `SDSM3`
    (`faithful_hoffB_of_stoppingDom_subexp_mgf_and_spanTail`), establishing both linear-`k!` and
    `(k!)²` quarter-box off-diagonal shell bounds `hoffB` on `faithfulRescaledCubeField F_sc`
    from the `W`-dependent boundary Duhamel bound, integrated exterior-mode MGF `hext_mgf`,
    cold-wall shift `hcw_shift`, and spanning-animal tail `hlf_span`. -/
theorem hoffB_of_stoppingDom_bdryDipole_and_coldWallShift
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf C_mgf C_dip C_lin C_cw M_ext C_lf γ_lf δ₀ δ_uv : ℝ} {R₀ : ℕ}
    (hℓ : 0 < ℓ_conf) (hC_mgf : 1 ≤ C_mgf) (hC_dip : 0 ≤ C_dip)
    (hC_lin : 0 ≤ C_lin) (hC_cw : 0 ≤ C_cw) (hM_ext : 1 ≤ M_ext)
    (hC_lf : 0 ≤ C_lf) (hγ_lf : 0 < γ_lf)
    (huv_pos : 0 < δ_uv) (huv_le1 : δ_uv ≤ 1) (hR₀ : 1 ≤ R₀)
    {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop)
    {β_sc : ℕ → ℝ} (hβ_top : Tendsto β_sc atTop atTop)
    (Φ_ext : ∀ m : ℕ, ℕ → (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc) → ℝ)
    (hΦ_ext_meas : ∀ (m R : ℕ), Measurable (Φ_ext m R))
    (hΦ_ext_nn : ∀ (m R : ℕ) (W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc),
      0 ≤ Φ_ext m R W)
    (hΦ_ext_one : ∀ (m R : ℕ), Φ_ext m R 1 = 0)
    (hΦ_ext_bdd : ∀ (m R : ℕ), ∃ B_ext : ℝ,
      ∀ W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc, Φ_ext m R W ≤ B_ext)
    (hbdry_dip : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      R₀ < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ∀ W ∈ roughSpanGoodEvent F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R,
      ∀ p ∈ domBdryPlaqs (twoLoopTorusSide M₁ K m)
        (roughStopDom F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W),
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |duhamelDomCov G_sc F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m)
          (roughStopDom F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W) 1 W t
          (plaqCubeCellField F_sc.wilsonPlaq 0)
          (fun u_in ↦
            F_sc.wilsonPlaq (plaquetteHolonomy4D
              (patchDomLinks (twoLoopTorusSide M₁ K m)
                (roughStopDom F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W) u_in W) p) -
            F_sc.wilsonPlaq (plaquetteHolonomy4D
              (patchDomLinks (twoLoopTorusSide M₁ K m)
                (roughStopDom F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W) u_in 1) p))| ≤
          C_dip / ((β_sc m) ^ 2 * (R : ℝ) ^ 8) +
            (C_lin / (β_sc m * (R : ℝ) ^ 8)) * Φ_ext m R W)
    (hext_mgf : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      R₀ < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (Set.indicator (roughSpanGoodEvent F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R)
          (fun W ↦ Real.exp (((F_sc.c_R * C_mgf)⁻¹ * (3750 * C_lin)) * Φ_ext m R W))) ≤ M_ext)
    (hcw_shift : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      R₀ < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ∀ W ∈ roughSpanGoodEvent F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R,
        |domCondExpect G_sc F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m)
            (roughStopDom F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W)
            (plaqCubeCellField F_sc.wilsonPlaq 0) 1 -
          fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (plaqCubeCellField F_sc.wilsonPlaq)| ≤
          C_cw / (β_sc m * (R : ℝ) ^ 4))
    (hlf_span : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (Set.indicator (roughSpanGoodEvent F_sc.wilsonPlaq δ₀
          (twoLoopTorusSide M₁ K m) 0 R)ᶜ fun _ ↦ (1 : ℝ)) ≤
        C_lf * Real.exp (-(γ_lf * (R : ℝ)))) :
    ∃ C₀_F : ℝ,
      C₀_F = 2 * max (2 * M_ext) (Real.exp (2 * (F_sc.c_R * C_mgf)⁻¹ * (R₀ : ℝ) ^ 4)) *
        ((24 : ℝ) ^ 4 * C_mgf) * (1 + δ_uv ^ (-7 : ℤ)) ∧
      1 ≤ C₀_F ∧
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
  have hM_mgf : 1 ≤ max (2 * M_ext) (Real.exp (2 * (F_sc.c_R * C_mgf)⁻¹ * (R₀ : ℝ) ^ 4)) :=
    (by linarith : (1 : ℝ) ≤ 2 * M_ext).trans (le_max_left _ _)
  have hmgf := hmgf_shell_of_stoppingDom_bdryDipole_and_coldWallShift
    F_sc hℓ hC_mgf hC_dip hC_lin hC_cw hM_ext huv_pos hR₀ hK_top hβ_top
    Φ_ext hΦ_ext_meas hΦ_ext_nn hΦ_ext_one hΦ_ext_bdd hbdry_dip hext_mgf hcw_shift
  have hweld := faithful_hoffB_of_stoppingDom_subexp_mgf_and_spanTail
    F_sc hℓ hC_mgf hM_mgf hC_lf hγ_lf huv_pos huv_le1 hK_top β_sc hmgf hlf_span
  exact ⟨_, rfl, hweld.1, hweld.2.1, hweld.2.2⟩

/-- **SDSD3d (`all20_stoppingDom_clamp_and_coldWall_zero`):**
    Unconditional instantiation across **all `20` compact connected simple Lie families**
    (`CompactSimpleGaugeFamily` from `All20FamiliesSpanningCutSetAndHlfFreeHoffB4D`): every family
    admits a concrete `FaithfulGaugeCarrier G_F tag.faithfulRepDim` on which the cold-wall
    difference at `W = 1` vanishes, `abs_stopCondCentred_le_two` holds on every torus `cube4 M`,
    and the `R = 1` stopping-shell MGF is unconditionally bounded by `Real.exp (2 * θ)`. -/
theorem all20_stoppingDom_clamp_and_coldWall_zero (tag : CompactSimpleGaugeFamily) :
    ∃ (G_F : Type) (_ : Group G_F) (_ : TopologicalSpace G_F) (_ : IsTopologicalGroup G_F)
      (_ : CompactSpace G_F) (_ : T2Space G_F) (_ : SecondCountableTopology G_F)
      (_ : MeasurableSpace G_F) (_ : BorelSpace G_F)
      (FC_F : FaithfulGaugeCarrier G_F tag.faithfulRepDim),
      (∀ (M : ℕ) [NeZero M] (D : Finset (Site4D (cube4 M))) (β : ℝ),
        domCondExpect G_F FC_F.wilsonPlaq β M D (plaqCubeCellField FC_F.wilsonPlaq 0) 1 -
          domCondExpect G_F FC_F.wilsonPlaq β M D (plaqCubeCellField FC_F.wilsonPlaq 0) 1 = 0) ∧
      (∀ (M R : ℕ) [NeZero M] (β δ₀ : ℝ) (U : Link4D (cube4 M) → G_F),
        |stopCondCentred G_F FC_F.wilsonPlaq β δ₀ M 0 R
          (plaqCubeCellField FC_F.wilsonPlaq) U| ≤ 2) ∧
      (∀ (M : ℕ) [NeZero M], 8 ≤ M → ∀ (β δ₀ θ : ℝ), 0 ≤ θ →
        ymExpect4D G_F FC_F.wilsonPlaq β (cube4 M)
          (Set.indicator (roughSpanGoodEvent FC_F.wilsonPlaq δ₀ M 0 1)
            (fun U ↦ Real.exp (θ * |stopCondCentred G_F FC_F.wilsonPlaq β δ₀ M 0 1
              (plaqCubeCellField FC_F.wilsonPlaq) U|))) ≤ Real.exp (2 * θ)) := by
  obtain ⟨G_F, i1, i2, i3, i4, i5, i6, i7, i8, _L_F, FC_F, _⟩ :=
    all20_ymExpect4D_faithful_closedLoop_gauge_inv tag
  let _ := i1; let _ := i2; let _ := i3; let _ := i4
  let _ := i5; let _ := i6; let _ := i7; let _ := i8
  refine ⟨G_F, i1, i2, i3, i4, i5, i6, i7, i8, FC_F,
    fun _ _ _ _ ↦ sub_self _,
    fun M R _ β δ₀ U ↦ abs_stopCondCentred_le_two FC_F β δ₀ 0 R U,
    fun M _ hM8 β δ₀ θ hθ ↦ ?_⟩
  have hs_cont : Continuous FC_F.wilsonPlaq := continuous_charPlaq G_F FC_F.rep
  have hsdsm := roughStopDom_stopping_and_shell_smallField hs_cont δ₀ (le_refl 1) hM8
    (0 : Site4D (cube4 M))
  have hsc_meas := measurable_stopCondCentred_sdsd hs_cont β δ₀ (le_refl 1) hM8 0
    (plaqCubeCellField FC_F.wilsonPlaq) (continuous_plaqCubeCellField hs_cont 0)
  refine ymExpect4D_indicator_le_of_pointwise hs_cont β hsdsm.2.2.2.2.1
    (Real.continuous_exp.measurable.comp (measurable_const.mul hsc_meas.abs))
    (Real.exp_pos _).le (fun _ _ ↦ (Real.exp_pos _).le) fun U _ ↦ ?_
  refine Real.exp_le_exp.mpr ?_
  calc θ * |stopCondCentred G_F FC_F.wilsonPlaq β δ₀ M 0 1
          (plaqCubeCellField FC_F.wilsonPlaq) U|
      ≤ θ * 2 := mul_le_mul_of_nonneg_left
          (abs_stopCondCentred_le_two FC_F β δ₀ 0 1 U) hθ
    _ = 2 * θ := mul_comm θ 2

end ShellMGFAndHoffBWeld


/-!
## Section 4 (`SDSD4`): Rule 15.6 Concrete Verification on `SU(2)` / `SU(N)` and `§9BK`
Constant-Field Witness `U_unif`
-/

section ConcreteSU2AndSUNVerification

private def su2FaithfulCarrier_sdsd : FaithfulGaugeCarrier SU2Group 2 :=
  FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
    (fun _ _ h ↦ su2_ext_iff.mpr h)

/-- Exterior annulus site set `(univ \ D) ∩ {torusInfDist M 0 x ≤ 2 * R}` outside domain `D`. -/
def domExtAnnulusSites (M R : ℕ) [NeZero M] (D : Finset (Site4D (cube4 M))) :
    Finset (Site4D (cube4 M)) :=
  (Finset.univ \ D).filter fun x ↦ torusInfDist M 0 x ≤ 2 * R

/-- Concrete `R ^ 4`-scaled exterior annulus deficit functional on `roughStopDom`:
    vanishes at `W = 1`, is measurable and bounded by `2 * R ^ 4`, and scales as `≥ R ^ 4 * c₀` on
    `SDSM4`'s constant small magnetic field `U_unif` (`§9BK.2`–`§9BK.4`). -/
def stoppingExtSmoothEnergy4D {G : Type*} [Group G] (s : G → ℝ) (δ₀ : ℝ)
    (M R : ℕ) [NeZero M] (W : Link4D (cube4 M) → G) : ℝ :=
  if (domExtAnnulusSites M R (roughStopDom s δ₀ M 0 R W)).Nonempty then
    (R : ℝ) ^ 4 *
      ((∑ x ∈ domExtAnnulusSites M R (roughStopDom s δ₀ M 0 R W),
          max 0 (1 - plaqCubeCellField s x W)) /
        ((domExtAnnulusSites M R (roughStopDom s δ₀ M 0 R W)).card : ℝ))
  else 0

private lemma measurable_stoppingExtSmoothEnergy4D
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (δ₀ : ℝ)
    {M R : ℕ} [NeZero M] (hR : 1 ≤ R) (hM : 4 * R + 4 ≤ M) :
    Measurable (stoppingExtSmoothEnergy4D s δ₀ M R) := by
  classical
  let branch (D : Finset (Site4D (cube4 M))) : (Link4D (cube4 M) → G) → ℝ := fun W ↦
    if (domExtAnnulusSites M R D).Nonempty then
      (R : ℝ) ^ 4 *
        ((∑ x ∈ domExtAnnulusSites M R D, max 0 (1 - plaqCubeCellField s x W)) /
          ((domExtAnnulusSites M R D).card : ℝ))
    else 0
  have hbr_cont : ∀ D : Finset (Site4D (cube4 M)), Continuous (branch D) := fun D ↦ by
    dsimp only [branch]
    by_cases hne : (domExtAnnulusSites M R D).Nonempty
    · simp only [hne, ↓reduceIte]
      exact continuous_const.mul ((continuous_finsetSum _ fun x _ ↦
        continuous_const.max
          (continuous_const.sub (continuous_plaqCubeCellField hs x))).div_const _)
    · simp only [hne, ↓reduceIte]; exact continuous_const
  have heq : stoppingExtSmoothEnergy4D s δ₀ M R =
      fun W ↦ ∑ D : Finset (Site4D (cube4 M)),
        ({V | roughStopDom s δ₀ M 0 R V = D}).indicator (branch D) W := funext fun W ↦ by
    rw [Finset.sum_eq_single (roughStopDom s δ₀ M 0 R W)]
    · have hmem : W ∈ {V : Link4D (cube4 M) → G |
          roughStopDom s δ₀ M 0 R V = roughStopDom s δ₀ M 0 R W} := rfl
      rw [Set.indicator_of_mem hmem]; rfl
    · intro D _ hne
      have hnot : W ∉ {V : Link4D (cube4 M) → G | roughStopDom s δ₀ M 0 R V = D} :=
        fun h ↦ hne (Eq.symm h)
      rw [Set.indicator_of_notMem hnot]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [heq]
  have hsdsm := roughStopDom_stopping_and_shell_smallField hs δ₀ hR hM (0 : Site4D (cube4 M))
  exact Finset.measurable_sum Finset.univ fun D _ ↦
    (hbr_cont D).measurable.indicator (hsdsm.2.2.2.2.2.1 D)

private lemma sphere_twoR_nonempty_sdsd {m R : ℕ} [NeZero (2 * m)]
    (_hR : 1 ≤ R) (hM : 4 * R + 4 ≤ 2 * m) :
    (domExtAnnulusSites (2 * m) R
      (Finset.univ.filter fun v : Site4D (cube4 (2 * m)) ↦
        torusInfDist (2 * m) 0 v < 2 * R)).Nonempty := by
  let x₀ : Site4D (cube4 (2 * m)) :=
    fun μ ↦ if μ = 0 then ((2 * R : ℕ) : ZMod (2 * m)) else 0
  have hd0 : torusCoordDist (2 * m) 0 (((2 * R : ℕ) : ZMod (2 * m))) = 2 * R := by
    unfold torusCoordDist
    rw [zero_sub, sub_zero]
    rcases Nat.eq_zero_or_pos R with rfl | hRpos
    · simp
    · have hlt : 2 * R < 2 * m := by omega
      have hv1 : (((2 * R : ℕ) : ZMod (2 * m))).val = 2 * R := ZMod.val_natCast_of_lt hlt
      have hv2 : (-(((2 * R : ℕ) : ZMod (2 * m)))).val = 2 * m - 2 * R := by
        have hcast : ((2 * m - 2 * R : ℕ) : ZMod (2 * m)) = -((2 * R : ℕ) : ZMod (2 * m)) :=
          eq_neg_of_add_eq_zero_left
            (by rw [← Nat.cast_add, Nat.sub_add_cancel hlt.le, ZMod.natCast_self])
        rw [← hcast, ZMod.val_natCast_of_lt (by omega)]
      rw [hv1, hv2, min_eq_right (by omega)]
  have hdist : torusInfDist (2 * m) 0 x₀ = 2 * R := by
    refine le_antisymm ?_ ?_
    · unfold torusInfDist
      refine Finset.sup_le fun μ _ ↦ ?_
      change torusCoordDist (2 * m) 0 (x₀ μ) ≤ 2 * R
      by_cases hμ : μ = 0
      · subst hμ; dsimp only [x₀]; simp only [↓reduceIte]; exact hd0.le
      · dsimp only [x₀]; simp only [hμ, ↓reduceIte]
        exact (torusCoordDist_self_sdsd (2 * m) 0).le.trans (Nat.zero_le _)
    · have hle : torusCoordDist (2 * m) ((0 : Site4D (cube4 (2 * m))) 0) (x₀ 0) ≤
          torusInfDist (2 * m) 0 x₀ :=
        Finset.le_sup (f := fun μ : Fin 4 ↦
          torusCoordDist (2 * m) ((0 : Site4D (cube4 (2 * m))) μ) (x₀ μ))
          (Finset.mem_univ (0 : Fin 4))
      have hx0 : x₀ 0 = ((2 * R : ℕ) : ZMod (2 * m)) := rfl
      rw [hx0] at hle
      exact hd0.symm.le.trans hle
  unfold domExtAnnulusSites
  refine ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩, hdist.le⟩⟩
  intro hmem
  have hlt := (Finset.mem_filter.mp hmem).2
  omega

/-- **SDSD4 (`su2_stoppingDomain_coldWall_zero_clamp_and_bdryCard`):**
    Rule 15.6 concrete unconditional verification on `SU2Group` and `SUNGroup N` (`2 ≤ N`):
    1. **Cold-wall identity at `W = 1` on `SU2Group`:** `duhamelDomExpect SU2Group ... 1 1 t Φ =
       domCondExpect SU2Group ... D Φ 1`, `domCondExpect ... 1 - domCondExpect ... 1 = 0`, and
       every boundary Duhamel covariance at `W = 1` vanishes identically;
    2. **Small-`R` clamp `R = 1` on `SU2Group` and `SUNGroup N` (`2 ≤ N`):** pointwise
       `|stopCondCentred ... 1 ... U| ≤ 2` and `ymExpect4D` MGF bound `≤ Real.exp (2 * θ)` on
       `cube4 M` (`8 ≤ M`, `0 ≤ θ`);
    3. **Concrete `M = 16, R = 2` boundary plaquette bound on `SU2Group` (`1 / 4 ≤ δ₀ ≤ 2`):**
       `1 ∈ roughSpanGoodEvent`, `(domBdryPlaqs 16 D).card ≤ 39366 ≤ 60000`, and every
       `p ∈ domBdryPlaqs 16 D` satisfies `1 ≤ torusInfDist 16 0 p.1` and
       `torusInfDist 16 0 p.1 ≤ 4`;
    4. **Concrete `§9BK` `U_unif` verification for `stoppingExtSmoothEnergy4D` on `SU2Group`:**
       measurable, `0 ≤ stoppingExtSmoothEnergy4D ... W ≤ 2 * R ^ 4`, vanishes at `W = 1`, AND on
       `SDSM4`'s constant small magnetic field `U_unif ∈ roughSpanGoodEvent` satisfies
       `(R : ℝ) ^ 4 * ((1 - Real.cos (θ₀ / 2)) / 6) ≤ stoppingExtSmoothEnergy4D ... U_unif`. -/
theorem su2_stoppingDomain_coldWall_zero_clamp_and_bdryCard :
    (∀ (M : ℕ) [NeZero M] (D : Finset (Site4D (cube4 M))) (β t : ℝ)
        (Φ : (Link4D (cube4 M) → SU2Group) → ℝ), Continuous Φ →
      duhamelDomExpect SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
          β M D 1 1 t Φ =
        domCondExpect SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
          β M D Φ 1 ∧
      domCondExpect SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β M D Φ 1 -
        domCondExpect SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
          β M D Φ 1 = 0 ∧
      ∀ p ∈ domBdryPlaqs M D,
        duhamelDomCov SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
          β M D 1 1 t Φ
          (fun u_in ↦
            su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
              (plaquetteHolonomy4D (patchDomLinks M D u_in 1) p) -
            su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
              (plaquetteHolonomy4D (patchDomLinks M D u_in 1) p)) = 0) ∧
    (∀ (M : ℕ) [NeZero M], 8 ≤ M → ∀ (β δ₀ θ : ℝ), 0 ≤ θ →
      (∀ U : Link4D (cube4 M) → SU2Group,
        |stopCondCentred SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
          β δ₀ M 0 1
          (plaqCubeCellField su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq) U| ≤ 2) ∧
      ymExpect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (cube4 M)
        (Set.indicator
          (roughSpanGoodEvent su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq δ₀ M 0 1)
          (fun U ↦ Real.exp (θ *
            |stopCondCentred SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
              β δ₀ M 0 1
              (plaqCubeCellField su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq) U|))) ≤
        Real.exp (2 * θ)) ∧
    (∀ (N M : ℕ) (hN : 2 ≤ N) [NeZero M], 8 ≤ M → ∀ (β δ₀ θ : ℝ), 0 ≤ θ →
      ymExpect4D (SUNGroup N) (sunFaithfulGaugeCarrier N hN).wilsonPlaq β (cube4 M)
        (Set.indicator (roughSpanGoodEvent (sunFaithfulGaugeCarrier N hN).wilsonPlaq δ₀ M 0 1)
          (fun U ↦ Real.exp (θ *
            |stopCondCentred (SUNGroup N) (sunFaithfulGaugeCarrier N hN).wilsonPlaq
              β δ₀ M 0 1
              (plaqCubeCellField (sunFaithfulGaugeCarrier N hN).wilsonPlaq) U|))) ≤
        Real.exp (2 * θ)) ∧
    (∀ {m : ℕ} [NeZero (2 * m)], m = 8 → ∀ {δ₀ : ℝ}, 1 / 4 ≤ δ₀ → δ₀ ≤ 2 →
      (1 : Link4D (cube4 (2 * m)) → SU2Group) ∈
        roughSpanGoodEvent su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
          δ₀ (2 * m) 0 2 ∧
      (domBdryPlaqs (2 * m)
        (roughStopDom su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq δ₀ (2 * m) 0 2
          (1 : Link4D (cube4 (2 * m)) → SU2Group))).card ≤ 39366 ∧
      (domBdryPlaqs (2 * m)
        (roughStopDom su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq δ₀ (2 * m) 0 2
          (1 : Link4D (cube4 (2 * m)) → SU2Group))).card ≤ 60000 ∧
      ∀ p ∈ domBdryPlaqs (2 * m)
        (roughStopDom su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq δ₀ (2 * m) 0 2
          (1 : Link4D (cube4 (2 * m)) → SU2Group)),
        1 ≤ torusInfDist (2 * m) 0 p.1 ∧ torusInfDist (2 * m) 0 p.1 ≤ 4) ∧
    (∀ {m R : ℕ} [NeZero (2 * m)], 1 ≤ R → 4 * R + 4 ≤ 2 * m →
      ∀ {δ₀ θ₀ : ℝ}, 0 < δ₀ → δ₀ ≤ 2 → 0 < θ₀ → θ₀ ≤ Real.pi →
        (1 - Real.cos θ₀) / 6 < δ₀ → 2 * Real.pi ≤ θ₀ * (m : ℝ) →
      Measurable (stoppingExtSmoothEnergy4D
        su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq δ₀ (2 * m) R) ∧
      stoppingExtSmoothEnergy4D su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
        δ₀ (2 * m) R 1 = 0 ∧
      (∀ W : Link4D (cube4 (2 * m)) → SU2Group,
        0 ≤ stoppingExtSmoothEnergy4D su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
          δ₀ (2 * m) R W ∧
        stoppingExtSmoothEnergy4D su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
          δ₀ (2 * m) R W ≤ 2 * (R : ℝ) ^ 4) ∧
      ∃ U_unif : Link4D (cube4 (2 * m)) → SU2Group,
        U_unif ∈ roughSpanGoodEvent su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
          δ₀ (2 * m) 0 R ∧
        0 < (1 - Real.cos (θ₀ / 2)) / 6 ∧
        (R : ℝ) ^ 4 * ((1 - Real.cos (θ₀ / 2)) / 6) ≤
          stoppingExtSmoothEnergy4D su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
            δ₀ (2 * m) R U_unif) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro M _ D β t Φ _
    have hbdry0 : ∀ u_in : Subtype (domIntLinkPred M D) → SU2Group,
        domBdryActionDiff4D su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
          M D 1 1 u_in = 0 := fun u_in ↦ by
      unfold domBdryActionDiff4D
      simp only [sub_self, Finset.sum_const_zero]
    have hboltz_eq : ∀ u_in : Subtype (domIntLinkPred M D) → SU2Group,
        duhamelDomBoltzmann su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
          β M D 1 1 t u_in =
        wilsonBoltzmann4D su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
          β (patchDomLinks M D u_in 1) := fun u_in ↦ by
      unfold duhamelDomBoltzmann
      rw [hbdry0 u_in, mul_zero, mul_zero, Real.exp_zero, mul_one]
    refine ⟨?_, sub_self _, fun p _ ↦ ?_⟩
    · rw [domCondExpect_eq_ratio_sdsd]
      unfold duhamelDomExpect
      simp_rw [hboltz_eq]
    · unfold duhamelDomCov
      simp only [sub_self, mul_zero, integral_zero, zero_div]
  · intro M _ hM8 β δ₀ θ hθ
    have hpt : ∀ U : Link4D (cube4 M) → SU2Group,
        |stopCondCentred SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
          β δ₀ M 0 1
          (plaqCubeCellField su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq) U| ≤ 2 :=
      fun U ↦ abs_stopCondCentred_le_two su2FaithfulCarrier_sdsd β δ₀ 0 1 U
    refine ⟨hpt, ?_⟩
    have hs_cont : Continuous su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq :=
      continuous_charPlaq SU2Group su2FundRep
    have hsdsm := roughStopDom_stopping_and_shell_smallField hs_cont δ₀ (le_refl 1) hM8
      (0 : Site4D (cube4 M))
    have hsc_meas := measurable_stopCondCentred_sdsd hs_cont β δ₀ (le_refl 1) hM8 0
      (plaqCubeCellField su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq)
      (continuous_plaqCubeCellField hs_cont 0)
    refine ymExpect4D_indicator_le_of_pointwise hs_cont β hsdsm.2.2.2.2.1
      (Real.continuous_exp.measurable.comp (measurable_const.mul hsc_meas.abs))
      (Real.exp_pos _).le (fun _ _ ↦ (Real.exp_pos _).le) fun U _ ↦ ?_
    refine Real.exp_le_exp.mpr ?_
    calc θ * |stopCondCentred SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
            β δ₀ M 0 1
            (plaqCubeCellField su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq) U|
        ≤ θ * 2 := mul_le_mul_of_nonneg_left (hpt U) hθ
      _ = 2 * θ := mul_comm θ 2
  · intro N M hN _ hM8 β δ₀ θ hθ
    let F_N := sunFaithfulGaugeCarrier N hN
    have hs_cont : Continuous F_N.wilsonPlaq := continuous_charPlaq (SUNGroup N) F_N.rep
    have hsdsm := roughStopDom_stopping_and_shell_smallField hs_cont δ₀ (le_refl 1) hM8
      (0 : Site4D (cube4 M))
    have hsc_meas := measurable_stopCondCentred_sdsd hs_cont β δ₀ (le_refl 1) hM8 0
      (plaqCubeCellField F_N.wilsonPlaq) (continuous_plaqCubeCellField hs_cont 0)
    refine ymExpect4D_indicator_le_of_pointwise hs_cont β hsdsm.2.2.2.2.1
      (Real.continuous_exp.measurable.comp (measurable_const.mul hsc_meas.abs))
      (Real.exp_pos _).le (fun _ _ ↦ (Real.exp_pos _).le) fun U _ ↦ ?_
    refine Real.exp_le_exp.mpr ?_
    calc θ * |stopCondCentred (SUNGroup N) F_N.wilsonPlaq β δ₀ M 0 1
            (plaqCubeCellField F_N.wilsonPlaq) U|
        ≤ θ * 2 := mul_le_mul_of_nonneg_left
            (abs_stopCondCentred_le_two F_N β δ₀ 0 1 U) hθ
      _ = 2 * θ := mul_comm θ 2
  · intro m _ hm8 δ₀ hδ0_lo hδ0_hi
    have hδ0_pos : 0 < δ₀ := by linarith
    have h4R4 : 4 * 2 + 4 ≤ 2 * m := by omega
    have hq1 : 1 ≤ m := by omega
    have hcos_nn : 0 ≤ Real.cos (((1 : ℕ) : ℝ) * Real.pi / (m : ℝ)) := by
      rw [hm8]; push_cast
      refine Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩
      · linarith [Real.pi_pos]
      · linarith [Real.pi_pos]
    have hsmall_mag : (1 - Real.cos (((1 : ℕ) : ℝ) * Real.pi / (m : ℝ))) / 6 < δ₀ := by
      linarith
    have hfoils := su2_stoppingDomain_vacuum_constField_and_roughRay_foils
      (m := m) (R := 2) (q := 1) (by decide) h4R4 (by decide) hq1
      hδ0_pos hδ0_hi hsmall_mag
    have hvac_good : (1 : Link4D (cube4 (2 * m)) → SU2Group) ∈
        roughSpanGoodEvent su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
          δ₀ (2 * m) 0 2 :=
      hfoils.1.1
    have hs_cont : Continuous su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq :=
      continuous_charPlaq SU2Group su2FundRep
    have hsdsm := roughStopDom_stopping_and_shell_smallField hs_cont δ₀
      (by decide : 1 ≤ 2) h4R4 (0 : Site4D (cube4 (2 * m)))
    obtain ⟨hinner, houter, _, _⟩ :=
      hsdsm.2.2.2.1 (1 : Link4D (cube4 (2 * m)) → SU2Group) hvac_good
    have hbdry := card_domBdryPlaqs_le_of_subset_ball.{0}
      (M := 2 * m) (R := 2) (by decide) h4R4
      (roughStopDom su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq δ₀ (2 * m) 0 2
        (1 : Link4D (cube4 (2 * m)) → SU2Group))
    have hc1 := (hbdry.1 houter).2.1
    have hc2 := (hbdry.1 houter).2.2
    have hn1 : 6 * (4 * 2 + 1) ^ 4 = 39366 := by norm_num
    have hn2 : 3750 * 2 ^ 4 = 60000 := by norm_num
    have hout_d := (hbdry.1 houter).1
    have hin_d := (hbdry.2 (by decide) hinner).1
    refine ⟨hvac_good, hc1.trans_eq hn1, hc2.trans_eq hn2, fun p hp ↦ ?_⟩
    exact ⟨(hin_d p hp).1, (hout_d p hp).2⟩
  · intro m R _ hR hM δ₀ θ₀ hδ0_pos hδ0_le2 hθ0_pos hθ0_le_pi hθ0_small h2pi_le
    let s := su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
    have hs_cont : Continuous s := continuous_charPlaq SU2Group su2FundRep
    have hs1_eq : s 1 = 2 := by
      change charPlaq SU2Group su2FundRep 1 = 2
      rw [charPlaq_one_dim]; norm_num
    have hs1_pos : 0 < s 1 := by linarith
    have habs_s : ∀ g : SU2Group, |s g| ≤ s 1 := fun g ↦ by
      change |charPlaq SU2Group su2FundRep g| ≤ charPlaq SU2Group su2FundRep 1
      rw [charPlaq_one_dim]; exact abs_charPlaq_le_dim SU2Group su2FundRep g
    have hmeas := measurable_stoppingExtSmoothEnergy4D hs_cont δ₀ hR hM
    have hcell_one : ∀ x : Site4D (cube4 (2 * m)),
        plaqCubeCellField s x (1 : Link4D (cube4 (2 * m)) → SU2Group) = 1 := fun x ↦ by
      unfold plaqCubeCellField
      have hhol : ∀ f : CubeFace4D,
          plaquetteHolonomy4D (1 : Link4D (cube4 (2 * m)) → SU2Group)
            (cubeShiftSite x f.1.1, f.1.2) = 1 := fun _ ↦ by
        unfold plaquetteHolonomy4D; simp
      simp_rw [hhol, hs1_eq]
      rw [Finset.sum_const, Finset.card_univ, card_cubeFace4D, nsmul_eq_mul]; norm_num
    have hone_zero : stoppingExtSmoothEnergy4D s δ₀ (2 * m) R 1 = 0 := by
      unfold stoppingExtSmoothEnergy4D
      by_cases hne : (domExtAnnulusSites (2 * m) R (roughStopDom s δ₀ (2 * m) 0 R 1)).Nonempty
      · simp only [hne, ↓reduceIte, hcell_one, sub_self, max_self, Finset.sum_const_zero,
          zero_div, mul_zero]
      · simp only [hne, ↓reduceIte]
    have hbounds : ∀ W : Link4D (cube4 (2 * m)) → SU2Group,
        0 ≤ stoppingExtSmoothEnergy4D s δ₀ (2 * m) R W ∧
        stoppingExtSmoothEnergy4D s δ₀ (2 * m) R W ≤ 2 * (R : ℝ) ^ 4 := fun W ↦ by
      unfold stoppingExtSmoothEnergy4D
      set S := domExtAnnulusSites (2 * m) R (roughStopDom s δ₀ (2 * m) 0 R W)
      by_cases hne : S.Nonempty
      · simp only [hne, ↓reduceIte]
        have hSc_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
        have hnn : 0 ≤ (R : ℝ) ^ 4 *
            ((∑ x ∈ S, max 0 (1 - plaqCubeCellField s x W)) / (S.card : ℝ)) :=
          mul_nonneg (pow_nonneg (Nat.cast_nonneg R) 4)
            (div_nonneg (Finset.sum_nonneg fun _ _ ↦ le_max_left 0 _) hSc_pos.le)
        have hterm_le : ∀ x ∈ S, max 0 (1 - plaqCubeCellField s x W) ≤ 2 := fun x _ ↦ by
          have habs := abs_plaqCubeCellField_le s habs_s hs1_pos x W
          have hlo : -1 ≤ plaqCubeCellField s x W := neg_le_of_abs_le habs
          exact max_le (by norm_num) (by linarith)
        have havg_le : (∑ x ∈ S, max 0 (1 - plaqCubeCellField s x W)) / (S.card : ℝ) ≤ 2 := by
          rw [div_le_iff₀ hSc_pos]
          calc ∑ x ∈ S, max 0 (1 - plaqCubeCellField s x W)
              ≤ ∑ _x ∈ S, (2 : ℝ) := Finset.sum_le_sum hterm_le
            _ = 2 * (S.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        exact ⟨hnn, (mul_le_mul_of_nonneg_left havg_le
          (pow_nonneg (Nat.cast_nonneg R) 4)).trans_eq (mul_comm _ _)⟩
      · simp only [hne, ↓reduceIte]
        exact ⟨le_rfl, by positivity⟩
    have hq_m : 1 ≤ m := by omega
    have hq1_small : (1 - Real.cos (((1 : ℕ) : ℝ) * Real.pi / (m : ℝ))) / 6 < δ₀ := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have harg_le : ((1 : ℕ) : ℝ) * Real.pi / (m : ℝ) ≤ θ₀ := by
        rw [Nat.cast_one, one_mul, div_le_iff₀ hm_pos]
        linarith
      have harg_nn : 0 ≤ ((1 : ℕ) : ℝ) * Real.pi / (m : ℝ) := by positivity
      have hcos_ge : Real.cos θ₀ ≤ Real.cos (((1 : ℕ) : ℝ) * Real.pi / (m : ℝ)) :=
        Real.cos_le_cos_of_nonneg_of_le_pi harg_nn hθ0_le_pi harg_le
      linarith
    have hfoils := su2_stoppingDomain_vacuum_constField_and_roughRay_foils
      (m := m) (R := R) (q := 1) hR hM (le_refl 1) hq_m hδ0_pos hδ0_le2 hq1_small
    obtain ⟨U_unif, hU_good, _, hU_dom, hc0_pos, hU_floor⟩ :=
      hfoils.2.2.1 θ₀ hθ0_pos hθ0_le_pi hθ0_small h2pi_le
    refine ⟨hmeas, hone_zero, hbounds, U_unif, hU_good, hc0_pos, ?_⟩
    unfold stoppingExtSmoothEnergy4D
    change (R : ℝ) ^ 4 * ((1 - Real.cos (θ₀ / 2)) / 6) ≤
      if (domExtAnnulusSites (2 * m) R (roughStopDom s δ₀ (2 * m) 0 R U_unif)).Nonempty then _
      else 0
    rw [hU_dom]
    have hne := sphere_twoR_nonempty_sdsd hR hM
    simp only [hne, ↓reduceIte]
    set S₀ := domExtAnnulusSites (2 * m) R
      (Finset.univ.filter fun v : Site4D (cube4 (2 * m)) ↦ torusInfDist (2 * m) 0 v < 2 * R)
    have hS0_pos : (0 : ℝ) < (S₀.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (Nat.cast_nonneg R) 4)
    rw [le_div_iff₀ hS0_pos]
    calc ((1 - Real.cos (θ₀ / 2)) / 6) * (S₀.card : ℝ)
        = ∑ _x ∈ S₀, ((1 - Real.cos (θ₀ / 2)) / 6) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ x ∈ S₀, max 0 (1 - plaqCubeCellField s x U_unif) :=
          Finset.sum_le_sum fun x _ ↦ (hU_floor x).trans (le_max_right 0 _)

end ConcreteSU2AndSUNVerification
end
end Aperanton.StoppingDomainSmallFieldDuhamelAndShellMGF4D
