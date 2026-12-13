/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.AllSUNConvexCubeEvenBrascampLiebMGF4D
import Aperanton.SmallFieldBrascampLiebFibre4D
import Aperanton.UVContractibleAxialGaugeAndPyramidCollar4D

/-!
# Boundary-Preserving Ball Interior Gauge Fixing, Left-Haar Exponential Cube Fubini,
and Zero-PDE Anisotropic Self-Bounding Sub-Gamma MGF
(`Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4D`)

Serves `DOCS/III-COVARIANT-STAPLED-HESSIAN-AND-CONTINUUM-WALLS-4D-PREREGISTRATION.md` and
`DOCS/III-CLAY-COMPLETE-YANG-MILLS-SYNTHESIS-AND-CROWN-GATE-4D-PREREGISTRATION.md` (`BIGS1`–`BIGS4`:
closing Gaps A-1, A-2, A-3, and A-4 of the curved small-field Brascamp–Lieb and fixed-octave
`UCPC3` pyramid bridge).

`W = 0` on boundary-preserving lattice spanning-forest gauge fixing (`det = 1`), left-Haar
exponential chart Fubini integration, Barthe–Prékopa–Leindler anisotropic self-bounding sub-Gamma
concentration, and `UCPC3` disjoint-pyramid moment factorization. Zero proof holes, zero custom
postulates, zero kernel-bypass evaluators, zero direct `Mathlib.*` imports.

## Summary of Proved Results (`BIGS1`–`BIGS4`)

1. **Boundary-Preserving Interior Ball Gauge Fixing (`BIGS1`):**
   Defines `ballInteriorVertexPred M R z x` and proves 3-line exterior invariance of
   `patchBallLinks M R z u_in W` under any `g` trivial outside `ballInteriorVertexPred`, plus
   for `2 * R + 2 < M` constructs the interior axis-`0` forest gauge `ballInteriorForestGauge`
   gauging all links of `ballAxis0ForestPred M R z` simultaneously to `1 ∈ G` while reducing
   `ballCondExpect G s β M R z Φ W` to the non-forest Haar integral over `patchNonForestBallLinks`
   with exact Jacobian `1` (zero Faddeev–Popov ghost determinant).
2. **Left-Haar Multiplicative Background Cube Pullback (`BIGS2`):**
   Composes left-translation invariance of `probHaar H` with `HJ5`
   (`probHaar_expBall_eq_integral_jacobian`) via smooth coordinate-cube cutoffs on
   `expCubeSet H hClosed r_sf` (`0 < r_sf`,
   `Real.sqrt (lieDimSubgroup H hClosed : ℝ) * r_sf < haarChartRadius H hClosed`), centering
   `haarExpJacobian` at `0` independently of any background `g₀ : H`, and lifts by finite
   induction across `Fin K → H` (`Measure.pi`) onto `cubeIterIntegral (K * m) (-r_sf) r_sf`.
3. **Zero-PDE Anisotropic Self-Bounding Cube Sub-Gamma MGF (`BIGS3`):**
   Replaces Euclidean isotropy on `[a, b]^D` (`a < b`) by any non-negative semi-norm `Q` under
   `W((x + y) / 2) ≤ (W x + W y) / 2 - (1 / 8) * Q(x - y)`, proving both `Q`-Lipschitz sub-Gaussian
   concentration across all `t : ℝ` and two-sided sub-Gamma concentration for quadratic
   self-bounding observables `u(z) = Real.sqrt (τ₀ ^ 2 + lam₁ * f z)` (`0 ≤ t, t * lam₁ < 1` upper
   Bernstein tail and pole-free `0 ≤ s` lower tail) with zero PDE and zero outer extension.
4. **All-20-Family Sub-Threshold Ball & Fixed-Octave `UCPC3` Pyramid Weld (`BIGS4`):**
   Combines `BIGS1`–`BIGS3` with `SFBL3a` (`0 < killingRatio L / 48`) on the zero-extension
   small-field cube event inside `ballCondExpect`, and welds fixed-octave `(s, k)` sub-exponential
   pyramid MGF + collar tail bounds into `UCPC3` (`faithful_hoffB_of_single_pyr_subexp_moment`).

## What this file does not prove (`Law 51`)

* `(UNB)` is not proved; `hoffB` is not proved; `hseq` and `hmgf` are not proved.
* Curved covariant `Q`-midpoint convexity on `ballCondExpect` and multiscale pyramid `L^k` /
  Laplace bounds in `BIGS4` remain explicit hypotheses; neither `52.8(2)`, `52.8(3)`, nor the
  four-dimensional continuum Yang–Mills mass gap (`CLAY_STATEMENT_4D`) is proved here.
-/

set_option autoImplicit false

namespace Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4D

open Filter Set Topology MeasureTheory Finset Matrix
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.OffDiagOSDatum Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.LieExpHaarJacobian4D Aperanton.SmallFieldBrascampLiebFibre4D
open Aperanton.AllSUNConvexCubeEvenBrascampLiebMGF4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledOffDiagShellBound4D
open Aperanton.RescaledScheduleGroundedBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ToronRigidityAndGraphCombesThomas4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVOctaveScales4D Aperanton.UVMultiscaleCollarAndSymanzikAF4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.UVContractibleAxialGaugeAndPyramidCollar4D

noncomputable section

/-!
## Section 1 (`BIGS1`): Boundary-Preserving Interior Ball Gauge Fixing Inside `ballCondExpect`
-/

section BallInteriorGaugeFixing

/-- Backward unit lattice shift `x - e_μ` along axis `μ : Fin 4` on `Site4D N`. -/
def unshiftSite4D {N : Fin 4 → ℕ} (x : Site4D N) (μ : Fin 4) : Site4D N :=
  Function.update x μ (x μ - 1)

private lemma unshiftSite4D_shiftSite4D {N : Fin 4 → ℕ} (y : Site4D N) (μ : Fin 4) :
    unshiftSite4D (shiftSite4D y μ) μ = y := by
  funext ρ; unfold unshiftSite4D shiftSite4D
  by_cases h : ρ = μ
  · subst h; simp
  · simp [h]

private lemma shiftSite4D_unshiftSite4D {N : Fin 4 → ℕ} (x : Site4D N) (μ : Fin 4) :
    shiftSite4D (unshiftSite4D x μ) μ = x := by
  funext ρ; unfold unshiftSite4D shiftSite4D
  by_cases h : ρ = μ
  · subst h; simp
  · simp [h]

/-- Interior gauge-mutable vertex predicate inside `ballLinkPred M R z`: every forward link
    `(x, μ)` and every backward link `(unshiftSite4D x μ, μ)` incident to `x` lies in
    `ballLinkPred M R z`. -/
def ballInteriorVertexPred (M R : ℕ) (z x : Site4D (cube4 M)) : Prop :=
  (∀ μ : Fin 4, ballLinkPred M R z (x, μ)) ∧
  (∀ μ : Fin 4, ballLinkPred M R z (unshiftSite4D x μ, μ))

/-- Decidability of `ballInteriorVertexPred M R z`. -/
instance instDecidablePredBallInteriorVertex (M R : ℕ) (z : Site4D (cube4 M)) :
    DecidablePred (ballInteriorVertexPred M R z) :=
  fun x ↦ inferInstanceAs
    (Decidable ((∀ μ : Fin 4, ballLinkPred M R z (x, μ)) ∧
      (∀ μ : Fin 4, ballLinkPred M R z (unshiftSite4D x μ, μ))))

/-- Interior axis-`0` spanning forest predicate inside `ballLinkPred M R z`: axis-`0` interior
    links whose forward endpoint `shiftSite4D e.1 0` belongs to `ballInteriorVertexPred M R z`. -/
def ballAxis0ForestPred (M R : ℕ) (z : Site4D (cube4 M)) (e : Link4D (cube4 M)) : Prop :=
  e.2 = 0 ∧ ballLinkPred M R z e ∧ ballInteriorVertexPred M R z (shiftSite4D e.1 0)

/-- Decidability of `ballAxis0ForestPred M R z`. -/
instance instDecidablePredBallAxis0Forest (M R : ℕ) (z : Site4D (cube4 M)) :
    DecidablePred (ballAxis0ForestPred M R z) :=
  fun e ↦ inferInstanceAs
    (Decidable (e.2 = 0 ∧ ballLinkPred M R z e ∧
      ballInteriorVertexPred M R z (shiftSite4D e.1 0)))

private def siteCoord {M : ℕ} (z : Site4D (cube4 M)) (α : Fin 4) : ZMod M :=
  z α

private lemma siteCoord_unshiftSite4D {M : ℕ} (x : Site4D (cube4 M)) (μ α : Fin 4) :
    siteCoord (unshiftSite4D x μ) α =
      if α = μ then siteCoord x μ - 1 else siteCoord x α := by
  unfold siteCoord unshiftSite4D
  by_cases h : α = μ
  · subst h; rw [Function.update_self]; simp only [↓reduceIte]; rfl
  · rw [Function.update_of_ne h]; simp only [h, ↓reduceIte]; rfl

private lemma siteCoord_shiftSite4D {M : ℕ} (x : Site4D (cube4 M)) (μ α : Fin 4) :
    siteCoord (shiftSite4D x μ) α =
      if α = μ then siteCoord x μ + 1 else siteCoord x α := by
  unfold siteCoord shiftSite4D
  by_cases h : α = μ
  · subst h; rw [Function.update_self]; simp only [↓reduceIte]; rfl
  · rw [Function.update_of_ne h]; simp only [h, ↓reduceIte]; rfl

private lemma siteCoord_update_zero {M : ℕ} (x : Site4D (cube4 M)) (v : ZMod M) (α : Fin 4) :
    siteCoord (Function.update x 0 v) α = if α = 0 then v else siteCoord x α := by
  unfold siteCoord Function.update
  by_cases h : α = 0
  · subst h; rfl
  · simp only [h, ↓reduceDIte, ↓reduceIte]; rfl

/-- Exterior-preserving axis-`0` comb forest gauge on `cube4 M`: equals `1` outside
    `ballInteriorVertexPred M R z`, and equals the axis-`0` `polyakovChain4D` from `z 0 - R`
    inside `ballInteriorVertexPred M R z`. -/
def ballInteriorForestGauge {G : Type*} [Group G] (M R : ℕ)
    (z : Site4D (cube4 M)) (U : Link4D (cube4 M) → G) (x : Site4D (cube4 M)) : G :=
  if ballInteriorVertexPred M R z x then
    polyakovChain4D U (Function.update x 0 (siteCoord z 0 - (R : ZMod M))) 0
      (siteCoord x 0 - (siteCoord z 0 - (R : ZMod M))).val
  else 1

/-- Patches dynamic non-forest interior ball links `u_dyn` with `1` on `ballAxis0ForestPred M R z`
    and `W` outside `ballLinkPred M R z`. -/
def patchNonForestBallLinks {G : Type*} [One G] (M R : ℕ) (z : Site4D (cube4 M))
    (u_dyn : {e : Subtype (ballLinkPred M R z) // ¬ ballAxis0ForestPred M R z e.1} → G)
    (W : Link4D (cube4 M) → G) (e : Link4D (cube4 M)) : G :=
  if hb : ballLinkPred M R z e then
    if hf : ballAxis0ForestPred M R z e then 1 else u_dyn ⟨⟨e, hb⟩, hf⟩
  else W e

private lemma torusCoordDist_le_iff_offset_le {M R : ℕ} [NeZero M] (hM : 2 * R + 2 < M)
    (c u : ZMod M) :
    torusCoordDist M c u ≤ R ↔ (u - (c - (R : ZMod M))).val ≤ 2 * R := by
  constructor
  · intro hd
    unfold torusCoordDist at hd
    rcases le_total (c - u).val (u - c).val with hle | hle
    · rw [min_eq_left hle] at hd
      set d := (c - u).val
      have hd_le : d ≤ R := hd
      have heq : u - (c - (R : ZMod M)) = ((R - d : ℕ) : ZMod M) := by
        have h1 : ((d : ℕ) : ZMod M) = c - u := ZMod.natCast_zmod_val (c - u)
        rw [Nat.cast_sub hd_le, h1]; ring
      rw [heq, ZMod.val_natCast_of_lt (by omega)]
      omega
    · rw [min_eq_right hle] at hd
      set d := (u - c).val
      have hd_le : d ≤ R := hd
      have heq : u - (c - (R : ZMod M)) = ((R + d : ℕ) : ZMod M) := by
        have h1 : ((d : ℕ) : ZMod M) = u - c := ZMod.natCast_zmod_val (u - c)
        rw [Nat.cast_add, h1]; ring
      rw [heq, ZMod.val_natCast_of_lt (by omega)]
      omega
  · intro hk
    set k := (u - (c - (R : ZMod M))).val
    have hk_cast : ((k : ℕ) : ZMod M) = u - (c - (R : ZMod M)) := ZMod.natCast_zmod_val _
    unfold torusCoordDist
    rcases le_or_gt R k with hRk | hkR
    · have huc : u - c = ((k - R : ℕ) : ZMod M) := by
        rw [Nat.cast_sub hRk, hk_cast]; ring
      rw [huc]
      exact (min_le_right _ _).trans ((ZMod.val_natCast_of_lt (by omega)).le.trans (by omega))
    · have hcu : c - u = ((R - k : ℕ) : ZMod M) := by
        rw [Nat.cast_sub hkR.le, hk_cast]; ring
      rw [hcu]
      exact (min_le_left _ _).trans ((ZMod.val_natCast_of_lt (by omega)).le.trans (by omega))

private lemma ballInteriorVertexPred_iff_offsets {M R : ℕ} [NeZero M] (hM : 2 * R + 2 < M)
    (z x : Site4D (cube4 M)) :
    ballInteriorVertexPred M R z x ↔
      ∀ μ : Fin 4,
        1 ≤ (siteCoord x μ - (siteCoord z μ - (R : ZMod M))).val ∧
          (siteCoord x μ - (siteCoord z μ - (R : ZMod M))).val ≤ 2 * R := by
  have hlink : ∀ y : Site4D (cube4 M),
      (∀ μ : Fin 4, ballLinkPred M R z (y, μ)) ↔
        ∀ α : Fin 4, (siteCoord y α - (siteCoord z α - (R : ZMod M))).val ≤ 2 * R := fun y ↦ by
    constructor
    · intro hy α
      have h0 : torusInfDist M z y ≤ R := hy 0
      have hα : torusCoordDist M (siteCoord z α) (siteCoord y α) ≤ R :=
        (Finset.le_sup (f := fun ν : Fin 4 ↦ torusCoordDist M (z ν) (y ν))
          (Finset.mem_univ α)).trans h0
      exact (torusCoordDist_le_iff_offset_le hM (siteCoord z α) (siteCoord y α)).mp hα
    · intro hα _
      unfold ballLinkPred torusInfDist
      exact Finset.sup_le fun α _ ↦
        (torusCoordDist_le_iff_offset_le hM (siteCoord z α) (siteCoord y α)).mpr (hα α)
  constructor
  · rintro ⟨hfwd, hbwd⟩ μ
    have hk_le : (siteCoord x μ - (siteCoord z μ - (R : ZMod M))).val ≤ 2 * R :=
      (hlink x).mp hfwd μ
    refine ⟨?_, hk_le⟩
    by_contra hk0
    have h0 : (siteCoord x μ - (siteCoord z μ - (R : ZMod M))).val = 0 := by omega
    have hx_eq : siteCoord x μ = siteCoord z μ - (R : ZMod M) :=
      sub_eq_zero.mp (by rw [← ZMod.natCast_zmod_val (siteCoord x μ - _), h0, Nat.cast_zero])
    have hb_μ : torusCoordDist M (siteCoord z μ) (siteCoord (unshiftSite4D x μ) μ) ≤ R :=
      (Finset.le_sup (f := fun ν : Fin 4 ↦ torusCoordDist M (z ν) (unshiftSite4D x μ ν))
        (Finset.mem_univ μ)).trans (hbwd μ)
    have hoff := (torusCoordDist_le_iff_offset_le hM
      (siteCoord z μ) (siteCoord (unshiftSite4D x μ) μ)).mp hb_μ
    rw [siteCoord_unshiftSite4D] at hoff
    simp only [↓reduceIte, hx_eq] at hoff
    have hm1 : (siteCoord z μ - (R : ZMod M) - 1) - (siteCoord z μ - (R : ZMod M)) =
        ((M - 1 : ℕ) : ZMod M) := by
      have hcast : ((M - 1 : ℕ) : ZMod M) + 1 = 0 := by
        have hc1 : ((M - 1 : ℕ) : ZMod M) + ((1 : ℕ) : ZMod M) = 0 := by
          rw [← Nat.cast_add, show M - 1 + 1 = M by omega, ZMod.natCast_self]
        simpa only [Nat.cast_one] using hc1
      have hneg1 : ((M - 1 : ℕ) : ZMod M) = -1 := eq_neg_of_add_eq_zero_left hcast
      rw [hneg1]; ring
    rw [hm1, ZMod.val_natCast_of_lt (by omega)] at hoff
    omega
  · intro hall
    refine ⟨(hlink x).mpr fun α ↦ (hall α).2, fun μ ↦ ?_⟩
    unfold ballLinkPred torusInfDist
    refine Finset.sup_le fun α _ ↦
      (torusCoordDist_le_iff_offset_le hM (siteCoord z α)
        (siteCoord (unshiftSite4D x μ) α)).mpr ?_
    rw [siteCoord_unshiftSite4D]
    by_cases hα : α = μ
    · subst hα
      simp only [↓reduceIte]
      obtain ⟨h1, h2⟩ := hall α
      set k := (siteCoord x α - (siteCoord z α - (R : ZMod M))).val
      have hsub : (siteCoord x α - 1) - (siteCoord z α - (R : ZMod M)) =
          ((k - 1 : ℕ) : ZMod M) := by
        rw [Nat.cast_sub h1, ZMod.natCast_zmod_val]; push_cast; ring
      rw [hsub, ZMod.val_natCast_of_lt (by omega)]
      omega
    · simp only [hα, ↓reduceIte]
      exact (hall α).2

private lemma shiftSiteIter4D_axis0_apply {M : ℕ} (x₀ : Site4D (cube4 M))
    (t : ℕ) (α : Fin 4) :
    siteCoord (shiftSiteIter4D x₀ 0 t) α =
      if α = 0 then siteCoord x₀ 0 + (t : ZMod M) else siteCoord x₀ α := by
  induction t with
  | zero =>
    by_cases h : α = 0 <;> simp [shiftSiteIter4D, h]
  | succ s ih =>
    simp only [shiftSiteIter4D]
    rw [siteCoord_shiftSite4D]
    by_cases h : α = 0
    · subst h
      simp only [↓reduceIte] at ih ⊢
      rw [ih]; push_cast; ring
    · simp only [h, ↓reduceIte] at ih ⊢
      exact ih

private lemma ballInteriorForestGauge_props {G : Type*} [Group G] {M R : ℕ} [NeZero M]
    (hM : 2 * R + 2 < M) (z : Site4D (cube4 M)) :
    (∀ (U : Link4D (cube4 M) → G) (x : Site4D (cube4 M)),
      ¬ ballInteriorVertexPred M R z x → ballInteriorForestGauge M R z U x = 1) ∧
    (∀ {U₁ U₂ : Link4D (cube4 M) → G},
      (∀ e : Link4D (cube4 M), ballAxis0ForestPred M R z e → U₁ e = U₂ e) →
      ballInteriorForestGauge M R z U₁ = ballInteriorForestGauge M R z U₂) ∧
    (∀ (U : Link4D (cube4 M) → G) (e : Link4D (cube4 M)),
      ballAxis0ForestPred M R z e →
      gaugeTransform4D (ballInteriorForestGauge M R z U) U e = 1) := by
  refine ⟨fun U x hx ↦ by unfold ballInteriorForestGauge; simp [hx],
    fun {U₁ U₂} hfor ↦ ?_, fun U e he ↦ ?_⟩
  · funext x
    unfold ballInteriorForestGauge
    by_cases hx : ballInteriorVertexPred M R z x
    · simp only [hx, ↓reduceIte]
      have hx_off := (ballInteriorVertexPred_iff_offsets hM z x).mp hx
      set k := (siteCoord x 0 - (siteCoord z 0 - (R : ZMod M))).val
      set x_st := Function.update x 0 (siteCoord z 0 - (R : ZMod M))
      have hchain_eq : ∀ t ≤ k,
          polyakovChain4D U₁ x_st 0 t = polyakovChain4D U₂ x_st 0 t := by
        intro t
        induction t with
        | zero => intro _; rfl
        | succ s ih =>
          intro hsk
          change polyakovChain4D U₁ x_st 0 s * U₁ (shiftSiteIter4D x_st 0 s, 0) =
            polyakovChain4D U₂ x_st 0 s * U₂ (shiftSiteIter4D x_st 0 s, 0)
          rw [ih (by omega)]
          congr 1
          refine hfor (shiftSiteIter4D x_st 0 s, 0) ⟨rfl, ?_, ?_⟩
          · unfold ballLinkPred torusInfDist
            refine Finset.sup_le fun α _ ↦
              (torusCoordDist_le_iff_offset_le hM (siteCoord z α)
                (siteCoord (shiftSiteIter4D x_st 0 s) α)).mpr ?_
            rw [shiftSiteIter4D_axis0_apply]
            by_cases hα : α = 0
            · subst hα
              simp only [↓reduceIte, x_st, siteCoord_update_zero, add_sub_cancel_left]
              have hs_lt : s < M := by have := (hx_off 0).2; omega
              rw [ZMod.val_natCast_of_lt hs_lt]; have := (hx_off 0).2; omega
            · simp only [hα, ↓reduceIte, x_st, siteCoord_update_zero]
              exact (hx_off α).2
          · rw [ballInteriorVertexPred_iff_offsets hM]
            intro α
            rw [siteCoord_shiftSite4D]
            by_cases hα : α = 0
            · subst hα
              simp only [↓reduceIte, shiftSiteIter4D_axis0_apply, x_st, siteCoord_update_zero]
              have heq_s : (siteCoord z 0 - (R : ZMod M) + (s : ZMod M) + 1) -
                  (siteCoord z 0 - (R : ZMod M)) = ((s + 1 : ℕ) : ZMod M) := by push_cast; ring
              have hs1_lt : s + 1 < M := by have := (hx_off 0).2; omega
              rw [heq_s, ZMod.val_natCast_of_lt hs1_lt]
              have := (hx_off 0).2; omega
            · simp only [hα, ↓reduceIte, shiftSiteIter4D_axis0_apply, x_st, siteCoord_update_zero]
              exact hx_off α
      exact hchain_eq k le_rfl
    · simp [hx]
  · rcases e with ⟨y, μ⟩
    obtain ⟨hμ, hy_ball, hx_int⟩ := he
    dsimp only at hμ hx_int
    subst hμ
    set x := shiftSite4D y 0
    have hx_off := (ballInteriorVertexPred_iff_offsets hM z x).mp hx_int
    set k := (siteCoord x 0 - (siteCoord z 0 - (R : ZMod M))).val
    have hk_bounds : 1 ≤ k ∧ k ≤ 2 * R := hx_off 0
    have hy_off0 : (siteCoord y 0 - (siteCoord z 0 - (R : ZMod M))).val = k - 1 := by
      have hy_le : (siteCoord y 0 - (siteCoord z 0 - (R : ZMod M))).val ≤ 2 * R :=
        (torusCoordDist_le_iff_offset_le hM (siteCoord z 0) (siteCoord y 0)).mp
          ((Finset.le_sup (f := fun ν : Fin 4 ↦ torusCoordDist M (z ν) (y ν))
            (Finset.mem_univ 0)).trans hy_ball)
      set j := (siteCoord y 0 - (siteCoord z 0 - (R : ZMod M))).val
      have hx0_eq : siteCoord x 0 - (siteCoord z 0 - (R : ZMod M)) =
          ((j + 1 : ℕ) : ZMod M) := by
        dsimp only [x]
        rw [siteCoord_shiftSite4D]
        simp only [↓reduceIte, Nat.cast_add, Nat.cast_one]
        have hj : ((j : ℕ) : ZMod M) = siteCoord y 0 - (siteCoord z 0 - (R : ZMod M)) :=
          ZMod.natCast_zmod_val _
        rw [hj]; ring
      have hval_x : k = j + 1 := by
        dsimp only [k]; rw [hx0_eq, ZMod.val_natCast_of_lt (by omega)]
      omega
    have hupd_eq : Function.update x 0 (siteCoord z 0 - (R : ZMod M)) =
        Function.update y 0 (siteCoord z 0 - (R : ZMod M)) := by
      funext α
      change siteCoord (Function.update x 0 (siteCoord z 0 - (R : ZMod M))) α =
        siteCoord (Function.update y 0 (siteCoord z 0 - (R : ZMod M))) α
      rw [siteCoord_update_zero, siteCoord_update_zero]
      by_cases hα : α = 0
      · subst hα; rfl
      · simp only [hα, ↓reduceIte]
        dsimp only [x]
        rw [siteCoord_shiftSite4D]
        simp only [hα, ↓reduceIte]
    set x_st := Function.update y 0 (siteCoord z 0 - (R : ZMod M))
    have hiter_y : shiftSiteIter4D x_st 0 (k - 1) = y := by
      funext α
      change siteCoord (shiftSiteIter4D x_st 0 (k - 1)) α = siteCoord y α
      rw [shiftSiteIter4D_axis0_apply]
      by_cases hα : α = 0
      · subst hα
        simp only [↓reduceIte, x_st, siteCoord_update_zero]
        rw [← hy_off0, ZMod.natCast_zmod_val]; ring
      · simp only [hα, ↓reduceIte, x_st, siteCoord_update_zero]
    have hgx : ballInteriorForestGauge M R z U x =
        polyakovChain4D U x_st 0 (k - 1) * U (y, 0) := by
      unfold ballInteriorForestGauge
      simp only [hx_int, ↓reduceIte]
      rw [hupd_eq]
      change polyakovChain4D U x_st 0 k = _
      have hk_succ : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk_succ]
      change polyakovChain4D U x_st 0 (k - 1) * U (shiftSiteIter4D x_st 0 (k - 1), 0) = _
      rw [hiter_y]
    have hgy : ballInteriorForestGauge M R z U y = polyakovChain4D U x_st 0 (k - 1) := by
      by_cases hk1 : k = 1
      · have h0 : k - 1 = 0 := by omega
        rw [h0]
        have hnot_y : ¬ ballInteriorVertexPred M R z y := by
          rw [ballInteriorVertexPred_iff_offsets hM]
          intro hall; have h1 := (hall 0).1; omega
        unfold ballInteriorForestGauge
        simp only [hnot_y, ↓reduceIte]; rfl
      · have hy_int : ballInteriorVertexPred M R z y := by
          rw [ballInteriorVertexPred_iff_offsets hM]
          intro α
          by_cases hα : α = 0
          · subst hα; omega
          · have hxα : siteCoord x α = siteCoord y α := by
              dsimp only [x]; rw [siteCoord_shiftSite4D]; simp only [hα, ↓reduceIte]
            rw [← hxα]; exact hx_off α
        unfold ballInteriorForestGauge
        simp only [hy_int, ↓reduceIte]
        rw [hy_off0]
    unfold gaugeTransform4D
    dsimp only
    change ballInteriorForestGauge M R z U y * U (y, 0) *
      (ballInteriorForestGauge M R z U x)⁻¹ = 1
    rw [hgy, hgx]
    group

/-- **BIGS1 (`patchBallLinks_gaugeTransform_exterior_and_forest_eq`):**
    1. **3-Line Exterior Invariance:** Any `g : Site4D (cube4 M) → G` trivial outside
       `ballInteriorVertexPred M R z` leaves every exterior link `¬ ballLinkPred M R z e` fixed
       (`gaugeTransform4D g (patchBallLinks M R z u_in W) = patchBallLinks M R z u_in' W`);
    2. **Exact Ghost-Free Interior Axis-`0` Forest Reduction (`det = 1`, `2 * R + 2 < M`):**
       `ballInteriorForestGauge M R z U` fixes all exterior vertices, gauges every link of
       `ballAxis0ForestPred M R z` to `1 ∈ G`, and reduces `ballCondExpect G s β M R z Φ W` of
       every gauge-invariant continuous `Φ` (`∀ γ U, Φ (gaugeTransform4D γ U) = Φ U`) to the
       normalized product Haar integral over non-forest interior links `patchNonForestBallLinks`. -/
theorem patchBallLinks_gaugeTransform_exterior_and_forest_eq
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (M R : ℕ) [NeZero M] (z : Site4D (cube4 M)) :
    (∀ {g : Site4D (cube4 M) → G},
      (∀ x : Site4D (cube4 M), ¬ ballInteriorVertexPred M R z x → g x = 1) →
      (∀ (U : Link4D (cube4 M) → G) (e : Link4D (cube4 M)),
        ¬ ballLinkPred M R z e → gaugeTransform4D g U e = U e) ∧
      (∀ (u_in : Subtype (ballLinkPred M R z) → G) (W : Link4D (cube4 M) → G),
        gaugeTransform4D g (patchBallLinks M R z u_in W) =
          patchBallLinks M R z
            (fun e ↦ g e.1.1 * u_in e * (g (shiftSite4D e.1.1 e.1.2))⁻¹) W)) ∧
    (2 * R + 2 < M →
      ∀ {s : G → ℝ}, Continuous s → (∀ h u : G, s (h * u * h⁻¹) = s u) →
      ∀ (β : ℝ) {Φ : (Link4D (cube4 M) → G) → ℝ}, Continuous Φ →
        (∀ (γ : Site4D (cube4 M) → G) (U : Link4D (cube4 M) → G),
          Φ (gaugeTransform4D γ U) = Φ U) →
      ∀ (W : Link4D (cube4 M) → G),
        (∀ (U : Link4D (cube4 M) → G) (e : Link4D (cube4 M)),
          ballAxis0ForestPred M R z e →
          gaugeTransform4D (ballInteriorForestGauge M R z U) U e = 1) ∧
        ballCondExpect G s β M R z Φ W =
          (∫ u_dyn : {e : Subtype (ballLinkPred M R z) // ¬ ballAxis0ForestPred M R z e.1} → G,
              wilsonBoltzmann4D s β (patchNonForestBallLinks M R z u_dyn W) *
                Φ (patchNonForestBallLinks M R z u_dyn W)
              ∂(Measure.pi fun _ ↦ probHaar G)) /
            (∫ u_dyn : {e : Subtype (ballLinkPred M R z) // ¬ ballAxis0ForestPred M R z e.1} → G,
              wilsonBoltzmann4D s β (patchNonForestBallLinks M R z u_dyn W)
              ∂(Measure.pi fun _ ↦ probHaar G))) := by
  have hext_gen : ∀ {g : Site4D (cube4 M) → G},
      (∀ x : Site4D (cube4 M), ¬ ballInteriorVertexPred M R z x → g x = 1) →
      (∀ (U : Link4D (cube4 M) → G) (e : Link4D (cube4 M)),
        ¬ ballLinkPred M R z e → gaugeTransform4D g U e = U e) ∧
      (∀ (u_in : Subtype (ballLinkPred M R z) → G) (W : Link4D (cube4 M) → G),
        gaugeTransform4D g (patchBallLinks M R z u_in W) =
          patchBallLinks M R z
            (fun e ↦ g e.1.1 * u_in e * (g (shiftSite4D e.1.1 e.1.2))⁻¹) W) :=
    fun {g} hg_ext ↦ by
      have hout : ∀ (U : Link4D (cube4 M) → G) (e : Link4D (cube4 M)),
          ¬ ballLinkPred M R z e → gaugeTransform4D g U e = U e := fun U e he ↦ by
        have h1 : ¬ ballInteriorVertexPred M R z e.1 := fun h ↦ he (h.1 e.2)
        have h2 : ¬ ballInteriorVertexPred M R z (shiftSite4D e.1 e.2) := fun h ↦
          he (by have hb := h.2 e.2; rwa [unshiftSite4D_shiftSite4D] at hb)
        unfold gaugeTransform4D
        rw [hg_ext _ h1, hg_ext _ h2, one_mul, inv_one, mul_one]
      refine ⟨hout, fun u_in W ↦ funext fun e ↦ ?_⟩
      by_cases he : ballLinkPred M R z e
      · unfold patchBallLinks gaugeTransform4D
        simp only [he, ↓reduceDIte]
      · rw [hout _ e he]
        unfold patchBallLinks; simp only [he, ↓reduceDIte]
  refine ⟨hext_gen, fun hM {s} hs hs_conj β {Φ} hΦ hΦ_inv W ↦ ?_⟩
  obtain ⟨hg_ext, hg_dep, hg_fix⟩ := ballInteriorForestGauge_props (G := G) hM z
  refine ⟨hg_fix, ?_⟩
  let P_for : Subtype (ballLinkPred M R z) → Prop := fun e ↦ ballAxis0ForestPred M R z e.1
  let μ_tr : Measure (Subtype P_for → G) := Measure.pi fun _ ↦ probHaar G
  let μ_dyn : Measure ({e : Subtype (ballLinkPred M R z) // ¬ P_for e} → G) :=
    Measure.pi fun _ ↦ probHaar G
  have : IsProbabilityMeasure μ_tr := by unfold μ_tr; infer_instance
  have : IsProbabilityMeasure μ_dyn := by unfold μ_dyn; infer_instance
  let me := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Subtype (ballLinkPred M R z) ↦ G) P_for
  have hmp_split : MeasurePreserving me.symm (μ_tr.prod μ_dyn) (ballLinkHaar G M R z) := by
    unfold ballLinkHaar
    exact (MeasureTheory.measurePreserving_piEquivPiSubtypeProd
      (fun _ : Subtype (ballLinkPred M R z) ↦ probHaar G) P_for).symm
  have hcont_symm : Continuous me.symm := by
    refine continuous_pi fun e ↦ ?_
    by_cases hp : P_for e
    · have heq : (fun p : (Subtype P_for → G) × ({i // ¬ P_for i} → G) ↦ me.symm p e) =
          fun p ↦ p.1 ⟨e, hp⟩ := by
        funext p; simp [me, MeasurableEquiv.piEquivPiSubtypeProd, hp]
      rw [heq]
      exact (continuous_apply (⟨e, hp⟩ : Subtype P_for)).comp continuous_fst
    · have heq : (fun p : (Subtype P_for → G) × ({i // ¬ P_for i} → G) ↦ me.symm p e) =
          fun p ↦ p.2 ⟨e, hp⟩ := by
        funext p; simp [me, MeasurableEquiv.piEquivPiSubtypeProd, hp]
      rw [heq]
      exact (continuous_apply (⟨e, hp⟩ : {i // ¬ P_for i})).comp continuous_snd
  have hpatch_c : Continuous (fun u_in : Subtype (ballLinkPred M R z) → G ↦
      patchBallLinks M R z u_in W) := by
    refine continuous_pi fun e ↦ ?_
    unfold patchBallLinks
    by_cases hb : ballLinkPred M R z e
    · simp only [hb, ↓reduceDIte]
      exact continuous_apply (⟨e, hb⟩ : Subtype (ballLinkPred M R z))
    · simp only [hb, ↓reduceDIte]; exact continuous_const
  have hfub_eq : ∀ {Ψ : (Link4D (cube4 M) → G) → ℝ}, Continuous Ψ →
      (∀ (γ : Site4D (cube4 M) → G) (U : Link4D (cube4 M) → G),
        Ψ (gaugeTransform4D γ U) = Ψ U) →
      (∫ u_in, Ψ (patchBallLinks M R z u_in W) ∂(ballLinkHaar G M R z)) =
        ∫ u_dyn, Ψ (patchNonForestBallLinks M R z u_dyn W) ∂μ_dyn := by
    intro Ψ hΨ hΨ_inv
    conv_lhs =>
      rw [← hmp_split.map_eq, me.symm.measurableEmbedding.integral_map]
    have hint_prod : Integrable (fun p : (Subtype P_for → G) × _ ↦
        Ψ (patchBallLinks M R z (me.symm p) W)) (μ_tr.prod μ_dyn) :=
      ((hΨ.comp hpatch_c).comp hcont_symm).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [MeasureTheory.integral_prod _ hint_prod]
    have hslice : ∀ u_tr : Subtype P_for → G,
        (∫ u_dyn, Ψ (patchBallLinks M R z (me.symm (u_tr, u_dyn)) W) ∂μ_dyn) =
          ∫ u_dyn, Ψ (patchNonForestBallLinks M R z u_dyn W) ∂μ_dyn := fun u_tr ↦ by
      let U_tr0 : Link4D (cube4 M) → G :=
        patchBallLinks M R z (me.symm (u_tr, fun _ ↦ 1)) W
      let γ₀ : Site4D (cube4 M) → G := ballInteriorForestGauge M R z U_tr0
      let φ_dyn : ({e : Subtype (ballLinkPred M R z) // ¬ P_for e} → G) →
          ({e : Subtype (ballLinkPred M R z) // ¬ P_for e} → G) :=
        fun u_dyn w ↦ γ₀ w.1.1.1 * u_dyn w * (γ₀ (shiftSite4D w.1.1.1 w.1.1.2))⁻¹
      have hφ_mp : MeasurePreserving φ_dyn μ_dyn μ_dyn := by
        have hφ_c : Continuous φ_dyn :=
          continuous_pi fun w ↦ (continuous_const.mul (continuous_apply w)).mul continuous_const
        refine ⟨hφ_c.measurable, ?_⟩
        unfold μ_dyn
        symm
        refine Measure.pi_eq fun s_set hs_set ↦ ?_
        rw [Measure.map_apply hφ_c.measurable (MeasurableSet.univ_pi hs_set)]
        have hpre : φ_dyn ⁻¹' (Set.univ.pi s_set) =
            Set.univ.pi (fun w ↦ (fun u : G ↦ γ₀ w.1.1.1 * u *
              (γ₀ (shiftSite4D w.1.1.1 w.1.1.2))⁻¹) ⁻¹' (s_set w)) := by
          ext u_dyn; simp [φ_dyn]
        rw [hpre, Measure.pi_pi]
        refine Finset.prod_congr rfl fun w _ ↦ ?_
        exact (measurePreserving_bilateral_mul G (γ₀ w.1.1.1)
          (γ₀ (shiftSite4D w.1.1.1 w.1.1.2))⁻¹).measure_preimage
            (hs_set w).nullMeasurableSet
      have hid_pt : ∀ u_dyn,
          gaugeTransform4D γ₀ (patchBallLinks M R z (me.symm (u_tr, u_dyn)) W) =
            patchNonForestBallLinks M R z (φ_dyn u_dyn) W := fun u_dyn ↦ by
        have hγ_eq : ballInteriorForestGauge M R z
            (patchBallLinks M R z (me.symm (u_tr, u_dyn)) W) = γ₀ :=
          hg_dep fun e he_for ↦ by
            have hb : ballLinkPred M R z e := he_for.2.1
            have hp : P_for ⟨e, hb⟩ := he_for
            unfold U_tr0 patchBallLinks
            simp only [hb, ↓reduceDIte]
            change me.symm (u_tr, u_dyn) ⟨e, hb⟩ = me.symm (u_tr, fun _ ↦ 1) ⟨e, hb⟩
            simp [me, MeasurableEquiv.piEquivPiSubtypeProd, hp]
        funext e
        by_cases hb : ballLinkPred M R z e
        · by_cases hf : ballAxis0ForestPred M R z e
          · have hfix := hg_fix (patchBallLinks M R z (me.symm (u_tr, u_dyn)) W) e hf
            rw [hγ_eq] at hfix
            rw [hfix]
            unfold patchNonForestBallLinks; simp only [hb, hf, ↓reduceDIte]
          · unfold patchNonForestBallLinks gaugeTransform4D patchBallLinks
            simp only [hb, hf, ↓reduceDIte]
            have hnp : ¬ P_for ⟨e, hb⟩ := hf
            have hsymm : me.symm (u_tr, u_dyn) ⟨e, hb⟩ = u_dyn ⟨⟨e, hb⟩, hnp⟩ := by
              simp [me, MeasurableEquiv.piEquivPiSubtypeProd, hnp]
            rw [hsymm]
        · rw [(hext_gen (hg_ext U_tr0)).1 _ e hb]
          unfold patchBallLinks patchNonForestBallLinks
          simp only [hb, ↓reduceDIte]
      have hrew : (fun u_dyn ↦ Ψ (patchBallLinks M R z (me.symm (u_tr, u_dyn)) W)) =
          fun u_dyn ↦ Ψ (patchNonForestBallLinks M R z (φ_dyn u_dyn) W) := funext fun u_dyn ↦ by
        rw [← hΨ_inv γ₀, hid_pt]
      have hnf_c : Continuous (fun u_dyn ↦ Ψ (patchNonForestBallLinks M R z u_dyn W)) := by
        refine hΨ.comp (continuous_pi fun e ↦ ?_)
        unfold patchNonForestBallLinks
        by_cases hb : ballLinkPred M R z e
        · by_cases hf : ballAxis0ForestPred M R z e
          · simp only [hb, hf, ↓reduceDIte]; exact continuous_const
          · simp only [hb, hf, ↓reduceDIte]
            exact continuous_apply (⟨⟨e, hb⟩, hf⟩ :
              {e : Subtype (ballLinkPred M R z) // ¬ ballAxis0ForestPred M R z e.1})
        · simp only [hb, ↓reduceDIte]; exact continuous_const
      rw [hrew]
      have hsm : AEStronglyMeasurable
          (fun u_dyn ↦ Ψ (patchNonForestBallLinks M R z u_dyn W))
          (Measure.map φ_dyn μ_dyn) := by
        rw [hφ_mp.map_eq]; exact hnf_c.aestronglyMeasurable
      have hmap := integral_map hφ_mp.measurable.aemeasurable hsm
      rw [hφ_mp.map_eq] at hmap
      exact hmap.symm
    simp_rw [hslice]
    rw [integral_const, probReal_univ, one_smul]
  have hwB_c := continuous_wilsonBoltzmann4D G (N := cube4 M) hs β
  have hwB_inv : ∀ (γ : Site4D (cube4 M) → G) (U : Link4D (cube4 M) → G),
      wilsonBoltzmann4D s β (gaugeTransform4D γ U) = wilsonBoltzmann4D s β U :=
    fun γ U ↦ wilsonBoltzmann4D_gauge_invariant s hs_conj β γ U
  unfold ballCondExpect ballCondPartition
  rw [hfub_eq (Ψ := fun U ↦ wilsonBoltzmann4D s β U * Φ U) (hwB_c.mul hΦ)
      (fun γ U ↦ by rw [hwB_inv, hΦ_inv]),
    hfub_eq hwB_c hwB_inv]

end BallInteriorGaugeFixing


/-!
## Section 2 (`BIGS2`): Left-Haar Exponential Cube Pullback & Multi-Link Finite-Product Lift
-/

section LeftHaarExpCubeFubini

/-- Image `expEucl H hClosed '' [-r_sf, r_sf]^m` of the Euclidean `ℓ_∞`-cube of half-side `r_sf`
    inside `H ≤ Matrix.unitaryGroup (Fin d) ℂ`. -/
def expCubeSet {d : ℕ} (H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ))
    (hClosed : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ))) (r_sf : ℝ) : Set H :=
  expEucl H hClosed '' {x : EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed)) |
    ∀ i : Fin (lieDimSubgroup H hClosed), x.ofLp i ∈ Set.Icc (-r_sf) r_sf}

private lemma eucl_norm_le_sqrt_mul_of_abs_le {m : ℕ} {r : ℝ} (hr : 0 ≤ r)
    {x : EuclideanSpace ℝ (Fin m)} (hx : ∀ i : Fin m, |x.ofLp i| ≤ r) :
    ‖x‖ ≤ Real.sqrt (m : ℝ) * r := by
  have hsq : ‖x‖ ^ 2 ≤ (Real.sqrt (m : ℝ) * r) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
    calc (∑ i : Fin m, (x.ofLp i) ^ 2)
        = ∑ i : Fin m, |x.ofLp i| ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ (sq_abs _).symm
      _ ≤ ∑ _i : Fin m, r ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (abs_nonneg _) (hx i) 2
      _ = (m : ℝ) * r ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
  exact abs_le_of_sq_le_sq' hsq (mul_nonneg (Real.sqrt_nonneg _) hr) |>.2

private def cube1DRamp (a b t : ℝ) : ℝ :=
  max 0 (min 1 ((b - t) / (b - a)))

private lemma cube1DRamp_props {a b : ℝ} (hab : a < b) :
    Continuous (cube1DRamp a b) ∧
    (∀ t : ℝ, 0 ≤ cube1DRamp a b t ∧ cube1DRamp a b t ≤ 1) ∧
    (∀ t : ℝ, t ≤ a → cube1DRamp a b t = 1) ∧
    (∀ t : ℝ, b ≤ t → cube1DRamp a b t = 0) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  refine ⟨continuous_const.max (continuous_const.min
      ((continuous_const.sub continuous_id).div_const _)),
    fun t ↦ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩,
    fun t hta ↦ ?_, fun t hbt ↦ ?_⟩
  · have hge1 : 1 ≤ (b - t) / (b - a) := (one_le_div hba).mpr (by linarith)
    unfold cube1DRamp; rw [min_eq_left hge1, max_eq_right zero_le_one]
  · have hle0 : (b - t) / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hba.le
    unfold cube1DRamp; rw [min_eq_right (hle0.trans zero_le_one), max_eq_left hle0]

open Classical in
private def expCubeCutoff {d : ℕ} (H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ))
    (hClosed : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ)))
    (r a b : ℝ) (g : H) : ℝ :=
  if g ∈ expBall H hClosed r then
    ∏ i : Fin (lieDimSubgroup H hClosed), cube1DRamp a b |(logVec H hClosed g).ofLp i|
  else 0

private lemma cont_finCons_prod_bigs (D : ℕ) :
    Continuous (fun p : ℝ × (Fin D → ℝ) ↦ @Fin.cons D (fun _ ↦ ℝ) p.1 p.2) := by
  refine continuous_pi fun i ↦ ?_
  refine @Fin.cases D (fun k ↦ Continuous fun p : ℝ × (Fin D → ℝ) ↦
    @Fin.cons D (fun _ ↦ ℝ) p.1 p.2 k) ?_ ?_ i
  · exact continuous_fst
  · intro j; exact (continuous_apply j).comp continuous_snd

private lemma cont_finCons_const_bigs (D : ℕ) (c : ℝ) :
    Continuous (fun xs : Fin D → ℝ ↦ @Fin.cons D (fun _ ↦ ℝ) c xs) := by
  refine continuous_pi fun i ↦ ?_
  refine @Fin.cases D (fun k ↦ Continuous fun xs : Fin D → ℝ ↦
    @Fin.cons D (fun _ ↦ ℝ) c xs k) ?_ ?_ i
  · exact continuous_const
  · intro j; exact continuous_apply j

private lemma setIntegral_pi_Icc_eq_cubeIterIntegral {a b : ℝ} (hab : a ≤ b) (D : ℕ) :
    ∀ {f : (Fin D → ℝ) → ℝ}, Continuous f →
      (∫ x in {x : Fin D → ℝ | ∀ i : Fin D, x i ∈ Set.Icc a b}, f x ∂volume) =
        cubeIterIntegral D a b f := by
  induction D with
  | zero =>
    intro f _
    have huniv : {x : Fin 0 → ℝ | ∀ i : Fin 0, x i ∈ Set.Icc a b} = Set.univ := by
      ext x; simp
    have hconst : f = fun _ ↦ f Fin.elim0 :=
      funext fun x ↦ congrArg f (funext fun i ↦ Fin.elim0 i)
    have hvol1 : (volume : Measure (Fin 0 → ℝ)).real Set.univ = 1 := by
      change (Measure.pi fun _ : Fin 0 ↦ (volume : Measure ℝ)).real Set.univ = 1
      rw [measureReal_def, Measure.pi_univ]
      simp
    rw [huniv, Measure.restrict_univ, hconst, integral_const, hvol1, one_smul]
    rfl
  | succ n ih =>
    intro f hf
    let C_succ : Set (Fin (n + 1) → ℝ) := {x | ∀ i : Fin (n + 1), x i ∈ Set.Icc a b}
    let C_n : Set (Fin n → ℝ) := {xs | ∀ j : Fin n, xs j ∈ Set.Icc a b}
    have hmeas_succ : MeasurableSet C_succ := by
      have heq : C_succ = Set.univ.pi (fun _ ↦ Set.Icc a b) :=
        Set.ext fun x ↦ ⟨fun hx i _ ↦ hx i, fun hx i ↦ hx i (Set.mem_univ i)⟩
      rw [heq]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
    have hmeas_n : MeasurableSet C_n := by
      have heq : C_n = Set.univ.pi (fun _ ↦ Set.Icc a b) :=
        Set.ext fun xs ↦ ⟨fun hx i _ ↦ hx i, fun hx i ↦ hx i (Set.mem_univ i)⟩
      rw [heq]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
    let me := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
    have hmp := (MeasureTheory.volume_preserving_piFinSuccAbove
      (fun _ : Fin (n + 1) ↦ ℝ) 0).symm
    have hsymm_eq : ∀ p : ℝ × (Fin n → ℝ), me.symm p = Fin.cons p.1 p.2 := fun p ↦ by
      funext i
      refine Fin.cases ?_ (fun j ↦ ?_) i <;>
        simp [me, MeasurableEquiv.piFinSuccAbove]
    rw [← integral_indicator hmeas_succ, ← hmp.map_eq, me.symm.measurableEmbedding.integral_map]
    have hpt : (fun p : ℝ × (Fin n → ℝ) ↦ C_succ.indicator f (me.symm p)) =
        fun p ↦ (Set.Icc a b).indicator (fun _ ↦ (1 : ℝ)) p.1 * C_n.indicator
          (fun xs ↦ f (Fin.cons p.1 xs)) p.2 := by
      funext ⟨x₀, xs⟩
      rw [hsymm_eq]
      by_cases hx₀ : x₀ ∈ Set.Icc a b <;> by_cases hxs : xs ∈ C_n
      · have hm : Fin.cons x₀ xs ∈ C_succ := fun i ↦ Fin.cases hx₀ hxs i
        simp [hx₀, hxs, hm]
      · have hm : Fin.cons x₀ xs ∉ C_succ := fun h ↦ hxs fun j ↦ h j.succ
        simp [hx₀, hxs, hm]
      · have hm : Fin.cons x₀ xs ∉ C_succ := fun h ↦ hx₀ (h 0)
        simp [hx₀, hxs, hm]
      · have hm : Fin.cons x₀ xs ∉ C_succ := fun h ↦ hx₀ (h 0)
        simp [hx₀, hxs, hm]
    have hint_prod : Integrable
        (fun p : ℝ × (Fin n → ℝ) ↦ (Set.Icc a b).indicator (fun _ ↦ (1 : ℝ)) p.1 *
          C_n.indicator (fun xs ↦ f (Fin.cons p.1 xs)) p.2)
        ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) := by
      have hcomp_c : Continuous (fun p : ℝ × (Fin n → ℝ) ↦ f (Fin.cons p.1 p.2)) :=
        hf.comp (cont_finCons_prod_bigs n)
      have hK : IsCompact ((Set.Icc a b) ×ˢ C_n) := by
        have hCn_eq : C_n = Set.univ.pi (fun _ ↦ Set.Icc a b) :=
          Set.ext fun xs ↦ ⟨fun hx i _ ↦ hx i, fun hx i ↦ hx i (Set.mem_univ i)⟩
        refine isCompact_Icc.prod ?_
        rw [hCn_eq]
        exact isCompact_univ_pi fun _ ↦ isCompact_Icc
      have heq_ind : (fun p : ℝ × (Fin n → ℝ) ↦
            (Set.Icc a b).indicator (fun _ ↦ (1 : ℝ)) p.1 *
              C_n.indicator (fun xs ↦ f (Fin.cons p.1 xs)) p.2) =
          ((Set.Icc a b) ×ˢ C_n).indicator (fun p ↦ f (Fin.cons p.1 p.2)) := by
        funext ⟨x₀, xs⟩
        by_cases hx₀ : x₀ ∈ Set.Icc a b <;> by_cases hxs : xs ∈ C_n <;>
          simp [hx₀, hxs]
      change Integrable _ (volume : Measure (ℝ × (Fin n → ℝ)))
      rw [heq_ind]
      exact (hcomp_c.continuousOn.integrableOn_compact hK).integrable_indicator
        (measurableSet_Icc.prod hmeas_n)
    rw [hpt]
    change (∫ p : ℝ × (Fin n → ℝ),
        (Set.Icc a b).indicator (fun _ ↦ (1 : ℝ)) p.1 *
          C_n.indicator (fun xs ↦ f (Fin.cons p.1 xs)) p.2
        ∂((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ)))) = _
    rw [MeasureTheory.integral_prod _ hint_prod]
    have hinner : ∀ x₀ : ℝ,
        (∫ xs : Fin n → ℝ, (Set.Icc a b).indicator (fun _ ↦ (1 : ℝ)) x₀ *
            C_n.indicator (fun xs ↦ f (Fin.cons x₀ xs)) xs ∂volume) =
          (Set.Icc a b).indicator
            (fun t ↦ cubeIterIntegral n a b (fun xs ↦ f (Fin.cons t xs))) x₀ := fun x₀ ↦ by
      rw [integral_const_mul]
      by_cases hx₀ : x₀ ∈ Set.Icc a b
      · rw [Set.indicator_of_mem hx₀, Set.indicator_of_mem hx₀, one_mul,
          integral_indicator hmeas_n]
        exact ih (hf.comp (cont_finCons_const_bigs n x₀))
      · simp [hx₀]
    simp_rw [hinner]
    rw [integral_indicator measurableSet_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hab]
    rfl

private lemma continuous_and_props_expCubeCutoff {d : ℕ}
    (H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ))
    (hClosed : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ)))
    {r a b : ℝ} (ha0 : 0 < a) (hab : a < b)
    (hbr : Real.sqrt (lieDimSubgroup H hClosed : ℝ) * b < r)
    (hr : r ≤ haarChartRadius H hClosed) :
    Continuous (expCubeCutoff H hClosed r a b) ∧
    (∀ g : H, 0 ≤ expCubeCutoff H hClosed r a b g ∧ expCubeCutoff H hClosed r a b g ≤ 1) ∧
    (∀ g ∈ expCubeSet H hClosed a, expCubeCutoff H hClosed r a b g = 1) ∧
    (∀ g : H, g ∉ expBall H hClosed r → expCubeCutoff H hClosed r a b g = 0) := by
  set m := lieDimSubgroup H hClosed
  have hr_pos : 0 < r := lt_of_le_of_lt (mul_nonneg (Real.sqrt_nonneg _) (ha0.trans hab).le) hbr
  have hr_tenth : r ≤ 1 / 10 := hr.trans (haarChartRadius_le_tenth H hClosed)
  obtain ⟨hramp_c, hramp_b, hramp_1, hramp_0⟩ := cube1DRamp_props hab
  have hbounds : ∀ g : H, 0 ≤ expCubeCutoff H hClosed r a b g ∧
      expCubeCutoff H hClosed r a b g ≤ 1 := fun g ↦ by
    unfold expCubeCutoff
    by_cases hg : g ∈ expBall H hClosed r
    · simp only [hg, ↓reduceIte]
      exact ⟨Finset.prod_nonneg fun i _ ↦ (hramp_b |(logVec H hClosed g).ofLp i|).1,
        Finset.prod_le_one₀ (fun i _ ↦ (hramp_b |(logVec H hClosed g).ofLp i|).1)
          (fun i _ ↦ (hramp_b |(logVec H hClosed g).ofLp i|).2)⟩
    · simp [hg]
  have h_one : ∀ g ∈ expCubeSet H hClosed a, expCubeCutoff H hClosed r a b g = 1 := by
    rintro g ⟨x, hx, rfl⟩
    have hx_norm_a : ‖x‖ ≤ Real.sqrt (m : ℝ) * a :=
      eucl_norm_le_sqrt_mul_of_abs_le ha0.le fun i ↦ abs_le.mpr (hx i)
    have hx_lt_r : ‖x‖ < r := by
      have hm_le : Real.sqrt (m : ℝ) * a ≤ Real.sqrt (m : ℝ) * b :=
        mul_le_mul_of_nonneg_left hab.le (Real.sqrt_nonneg _)
      linarith
    have hmem_r : expEucl H hClosed x ∈ expBall H hClosed r := by
      rw [← expEucl_image_ball]
      exact ⟨x, by simpa [Metric.mem_ball, dist_zero_right] using hx_lt_r, rfl⟩
    unfold expCubeCutoff
    simp only [hmem_r, ↓reduceIte]
    rw [logVec_expEucl H hClosed (hx_lt_r.le.trans hr_tenth)]
    exact Finset.prod_eq_one fun i _ ↦ hramp_1 _ (abs_le.mpr (hx i))
  have h_zero : ∀ g : H, g ∉ expBall H hClosed r → expCubeCutoff H hClosed r a b g = 0 :=
    fun g hg ↦ by unfold expCubeCutoff; simp [hg]
  refine ⟨?_, hbounds, h_one, h_zero⟩
  rw [continuous_iff_continuousAt]
  intro g₀
  by_cases hg₀ : g₀ ∈ expBall H hClosed r
  · have hopen := isOpen_expBall H hClosed hr
    have hlog_cont : ContinuousAt (logVec H hClosed) g₀ := by
      rw [ContinuousAt, Metric.tendsto_nhds]
      intro ε hε
      have hop2 : IsOpen {g : H | frobNorm ((g.1 : Matrix (Fin d) (Fin d) ℂ) -
          (g₀.1 : Matrix (Fin d) (Fin d) ℂ)) < ε / 2} :=
        isOpen_lt (continuous_frobNorm.comp
          ((continuous_subtype_val.comp continuous_subtype_val).sub continuous_const))
          continuous_const
      have hg₀_2 : g₀ ∈ {g : H | frobNorm ((g.1 : Matrix (Fin d) (Fin d) ℂ) -
          (g₀.1 : Matrix (Fin d) (Fin d) ℂ)) < ε / 2} := by
        change frobNorm (_ - _) < ε / 2; simpa using half_pos hε
      filter_upwards [hopen.mem_nhds hg₀, hop2.mem_nhds hg₀_2] with g hg_r hg_dist
      obtain ⟨x, hx_lt, hx_eq⟩ := (expEucl_image_ball H hClosed r) ▸ hg_r
      obtain ⟨x₀, hx₀_lt, hx₀_eq⟩ := (expEucl_image_ball H hClosed r) ▸ hg₀
      rw [Metric.mem_ball, dist_zero_right] at hx_lt hx₀_lt
      rw [← hx_eq, logVec_expEucl H hClosed (hx_lt.le.trans hr_tenth),
        ← hx₀_eq, logVec_expEucl H hClosed (hx₀_lt.le.trans hr_tenth), dist_eq_norm]
      have hlip := (expEucl_biLipschitz_tenth H hClosed
        (hx_lt.le.trans hr_tenth) (hx₀_lt.le.trans hr_tenth)).1
      rw [hx_eq, hx₀_eq] at hlip
      have hlt : frobNorm ((g.1 : Matrix (Fin d) (Fin d) ℂ) -
          (g₀.1 : Matrix (Fin d) (Fin d) ℂ)) < ε / 2 := hg_dist
      linarith
    have hprod_c : Continuous (fun x : EuclideanSpace ℝ (Fin m) ↦
        ∏ i : Fin m, cube1DRamp a b |x.ofLp i|) :=
      continuous_finsetProd _ fun i _ ↦ hramp_c.comp (continuous_abs.comp
        ((continuous_apply i).comp (EuclideanSpace.equiv (Fin m) ℝ).continuous))
    refine (hprod_c.continuousAt.comp hlog_cont).congr ?_
    filter_upwards [hopen.mem_nhds hg₀] with g hg
    unfold expCubeCutoff; simp only [hg, ↓reduceIte]; rfl
  · set rad_b : ℝ := Real.sqrt (m : ℝ) * b
    set K_b : Set H := expEucl H hClosed '' Metric.closedBall 0 rad_b
    have hKb_closed : IsClosed K_b :=
      ((ProperSpace.isCompact_closedBall 0 rad_b).image (continuous_expEucl H hClosed)).isClosed
    by_cases hg₀_Kb : g₀ ∈ K_b
    · exfalso
      obtain ⟨x, hx_cl, rfl⟩ := hg₀_Kb
      rw [Metric.mem_closedBall, dist_zero_right] at hx_cl
      apply hg₀; rw [← expEucl_image_ball]
      exact ⟨x, by rw [Metric.mem_ball, dist_zero_right]; linarith, rfl⟩
    · refine (continuousAt_const : ContinuousAt (fun _ : H ↦ (0 : ℝ)) g₀).congr ?_
      filter_upwards [hKb_closed.isOpen_compl.mem_nhds hg₀_Kb] with g hg_not_Kb
      unfold expCubeCutoff
      by_cases hg_r : g ∈ expBall H hClosed r
      · simp only [hg_r, ↓reduceIte]
        obtain ⟨x, hx_lt, hx_eq⟩ := (expEucl_image_ball H hClosed r) ▸ hg_r
        rw [Metric.mem_ball, dist_zero_right] at hx_lt
        have hlog_g : logVec H hClosed g = x := by
          rw [← hx_eq, logVec_expEucl H hClosed (hx_lt.le.trans hr_tenth)]
        rw [hlog_g]
        have hex_i : ∃ i : Fin m, b ≤ |x.ofLp i| := by
          by_contra hall
          push Not at hall
          have hn := eucl_norm_le_sqrt_mul_of_abs_le (ha0.trans hab).le fun i ↦ (hall i).le
          exact hg_not_Kb ⟨x, by rw [Metric.mem_closedBall, dist_zero_right]; exact hn, hx_eq⟩
        obtain ⟨i₀, hi₀⟩ := hex_i
        exact (Finset.prod_eq_zero (f := fun i : Fin m ↦ cube1DRamp a b |x.ofLp i|)
          (Finset.mem_univ i₀) (hramp_0 _ hi₀)).symm
      · simp [hg_r]

/-- **BIGS2a (`probHaar_leftMul_expCube_eq_cubeIterIntegral`):**
    Left-Haar multiplicative background centering onto `cubeIterIntegral`: for every compact closed
    subgroup `H ≤ Matrix.unitaryGroup (Fin d) ℂ`, background `g₀ : H`, continuous `f : H → ℝ`,
    and cube half-width `0 < r_sf` satisfying
    `Real.sqrt (lieDimSubgroup H hClosed : ℝ) * r_sf < haarChartRadius H hClosed`, `expCubeSet`
    is compact (hence measurable) and the `probHaar H` integral over `(fun g ↦ g₀ * g) ''
    expCubeSet H hClosed r_sf` equals `haarChartConst H hClosed * cubeIterIntegral m (-r_sf) r_sf`
    with `haarExpJacobian` centered at `0` (independent of `g₀`). -/
theorem probHaar_leftMul_expCube_eq_cubeIterIntegral {d : ℕ}
    (H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ)) [CompactSpace H]
    (hClosed : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ)))
    (g₀ : H) {f : H → ℝ} (hf : Continuous f) {r_sf : ℝ} (hr_pos : 0 < r_sf)
    (hr_lt : Real.sqrt (lieDimSubgroup H hClosed : ℝ) * r_sf < haarChartRadius H hClosed) :
    MeasurableSet ((fun g : H ↦ g₀ * g) '' expCubeSet H hClosed r_sf) ∧
    (∫ u in (fun g : H ↦ g₀ * g) '' expCubeSet H hClosed r_sf, f u ∂(probHaar H)) =
      haarChartConst H hClosed *
        cubeIterIntegral (lieDimSubgroup H hClosed) (-r_sf) r_sf
          (fun x : Fin (lieDimSubgroup H hClosed) → ℝ ↦
            f (g₀ * expEucl H hClosed (WithLp.toLp 2 x)) *
              haarExpJacobian (chartToLie H hClosed (WithLp.toLp 2 x))) := by
  set m := lieDimSubgroup H hClosed
  set r := haarChartRadius H hClosed
  have hr_tenth : r ≤ 1 / 10 := haarChartRadius_le_tenth H hClosed
  have hr0 : 0 < r := haarChartRadius_pos H hClosed
  let C_eucl : Set (EuclideanSpace ℝ (Fin m)) :=
    {x | ∀ i : Fin m, x.ofLp i ∈ Set.Icc (-r_sf) r_sf}
  have hC_comp : IsCompact C_eucl := by
    let C_pi : Set (Fin m → ℝ) := Set.univ.pi fun _ ↦ Set.Icc (-r_sf) r_sf
    have hpi_c : IsCompact C_pi := isCompact_univ_pi fun _ ↦ isCompact_Icc
    have himg : C_eucl = (EuclideanSpace.equiv (Fin m) ℝ).symm '' C_pi := by
      ext x; constructor
      · intro hx
        exact ⟨x.ofLp, fun i _ ↦ hx i, rfl⟩
      · rintro ⟨y, hy, rfl⟩ i
        exact hy i (Set.mem_univ i)
    rw [himg]
    exact hpi_c.image (EuclideanSpace.equiv (Fin m) ℝ).symm.continuous
  have hS_comp : IsCompact (expCubeSet H hClosed r_sf) :=
    hC_comp.image (continuous_expEucl H hClosed)
  have hmul_comp : IsCompact ((fun g : H ↦ g₀ * g) '' expCubeSet H hClosed r_sf) :=
    hS_comp.image (continuous_const.mul continuous_id)
  have hmul_meas : MeasurableSet ((fun g : H ↦ g₀ * g) '' expCubeSet H hClosed r_sf) :=
    hmul_comp.isClosed.measurableSet
  have hS_meas : MeasurableSet (expCubeSet H hClosed r_sf) := hS_comp.isClosed.measurableSet
  refine ⟨hmul_meas, ?_⟩
  -- Step 1: Left-translation invariance of `probHaar H` shifts `g₀ * g` to `expCubeSet`
  have hlhs_shift : (∫ u in (fun g : H ↦ g₀ * g) '' expCubeSet H hClosed r_sf, f u ∂(probHaar H)) =
      ∫ g in expCubeSet H hClosed r_sf, f (g₀ * g) ∂(probHaar H) := by
    rw [← integral_indicator hmul_meas, ← integral_indicator hS_meas]
    have hhaar := integral_mul_left_eq_self (μ := probHaar H)
      (((fun g : H ↦ g₀ * g) '' expCubeSet H hClosed r_sf).indicator f) g₀
    rw [← hhaar]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
    dsimp only
    have hinj : Function.Injective (fun h : H ↦ g₀ * h) := mul_right_injective g₀
    by_cases hg : g ∈ expCubeSet H hClosed r_sf
    · have hmg : g₀ * g ∈ (fun h : H ↦ g₀ * h) '' expCubeSet H hClosed r_sf := ⟨g, hg, rfl⟩
      rw [Set.indicator_of_mem hmg, Set.indicator_of_mem hg]
    · have hmg : g₀ * g ∉ (fun h : H ↦ g₀ * h) '' expCubeSet H hClosed r_sf := by
        rintro ⟨h', hh', heq⟩
        exact hg (hinj heq ▸ hh')
      rw [Set.indicator_of_notMem hmg, Set.indicator_of_notMem hg]
  rw [hlhs_shift]
  -- Step 2: Approximate `expCubeSet H hClosed r_sf` from outside inside `expBall H hClosed r`
  set δ₀ : ℝ := (r - Real.sqrt (m : ℝ) * r_sf) / (2 * (Real.sqrt (m : ℝ) + 1))
  have hδ₀_pos : 0 < δ₀ :=
    div_pos (sub_pos.mpr hr_lt) (mul_pos zero_lt_two (by positivity))
  let bSeq : ℕ → ℝ := fun n ↦ r_sf + min δ₀ (1 / (n + 2 : ℝ))
  have hb_props : ∀ n : ℕ, r_sf < bSeq n ∧ Real.sqrt (m : ℝ) * bSeq n < r := fun n ↦ by
    have hmin_pos : 0 < min δ₀ (1 / (n + 2 : ℝ)) := lt_min hδ₀_pos (by positivity)
    have hmin_le : min δ₀ (1 / (n + 2 : ℝ)) ≤ δ₀ := min_le_left _ _
    refine ⟨by dsimp [bSeq]; linarith, ?_⟩
    dsimp [bSeq]
    calc Real.sqrt (m : ℝ) * (r_sf + min δ₀ (1 / (n + 2 : ℝ)))
        ≤ Real.sqrt (m : ℝ) * r_sf + (Real.sqrt (m : ℝ) + 1) * δ₀ := by
          nlinarith [Real.sqrt_nonneg (m : ℝ)]
      _ = (r + Real.sqrt (m : ℝ) * r_sf) / 2 := by
          dsimp [δ₀]
          have hden : (Real.sqrt (m : ℝ) + 1) ≠ 0 := by positivity
          field_simp [hden]; ring
      _ < r := by linarith
  let ψ : ℕ → H → ℝ := fun n ↦ expCubeCutoff H hClosed r r_sf (bSeq n)
  have hψ : ∀ n : ℕ, Continuous (ψ n) ∧
      (∀ g : H, 0 ≤ ψ n g ∧ ψ n g ≤ 1) ∧
      (∀ g ∈ expCubeSet H hClosed r_sf, ψ n g = 1) ∧
      (∀ g : H, g ∉ expBall H hClosed r → ψ n g = 0) :=
    fun n ↦ continuous_and_props_expCubeCutoff H hClosed hr_pos (hb_props n).1
      (hb_props n).2 le_rfl
  let f₀ : H → ℝ := fun g ↦ f (g₀ * g)
  have hf₀_c : Continuous f₀ := hf.comp (continuous_const.mul continuous_id)
  have hstep_n : ∀ n : ℕ,
      (∫ g : H, f₀ g * ψ n g ∂(probHaar H)) =
        haarChartConst H hClosed *
          ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin m)) r,
            f₀ (expEucl H hClosed x) * ψ n (expEucl H hClosed x) *
              haarExpJacobian (chartToLie H hClosed x) ∂volume := fun n ↦ by
    have hsupp : ∀ g : H, g ∉ expBall H hClosed r → f₀ g * ψ n g = 0 := fun g hg ↦ by
      rw [(hψ n).2.2.2 g hg, mul_zero]
    have hset : (∫ g : H, f₀ g * ψ n g ∂(probHaar H)) =
        ∫ g in expBall H hClosed r, f₀ g * ψ n g ∂(probHaar H) := by
      rw [← integral_indicator (measurableSet_expBall H hClosed le_rfl)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
      dsimp only
      by_cases hg : g ∈ expBall H hClosed r
      · rw [Set.indicator_of_mem hg]
      · rw [Set.indicator_of_notMem hg, hsupp g hg]
    rw [hset, probHaar_expBall_eq_integral_jacobian H hClosed
      (f := fun g ↦ f₀ g * ψ n g) (hf₀_c.mul (hψ n).1) hr0 le_rfl,
      setIntegral_lieLebesgue_lieBall H hClosed r]
    rfl
  obtain ⟨Mf, hMf⟩ := isCompact_univ.exists_bound_of_continuousOn hf₀_c.continuousOn
  have hlhs_lim : Tendsto (fun n : ℕ ↦ ∫ g : H, f₀ g * ψ n g ∂(probHaar H)) atTop
      (𝓝 (∫ g in expCubeSet H hClosed r_sf, f₀ g ∂(probHaar H))) := by
    rw [← integral_indicator hS_meas]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ : H ↦ Mf)
      (fun n ↦ (hf₀_c.mul (hψ n).1).aestronglyMeasurable) (integrable_const Mf)
      (fun n ↦ Filter.Eventually.of_forall fun g ↦ ?_)
      (Filter.Eventually.of_forall fun g ↦ ?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ((hψ n).2.1 g).1]
      have h1 : |f₀ g| ≤ Mf := by simpa [Real.norm_eq_abs] using hMf g (Set.mem_univ g)
      exact (mul_le_of_le_one_right (abs_nonneg _) ((hψ n).2.1 g).2).trans h1
    · by_cases hg : g ∈ expCubeSet H hClosed r_sf
      · rw [Set.indicator_of_mem hg]
        refine tendsto_atTop_of_eventually_const (i₀ := 0) fun n _ ↦ ?_
        rw [(hψ n).2.2.1 g hg, mul_one]
      · rw [Set.indicator_of_notMem hg]
        by_cases hgr : g ∈ expBall H hClosed r
        · obtain ⟨x, hx_r, rfl⟩ := (expEucl_image_ball H hClosed r) ▸ hgr
          rw [Metric.mem_ball, dist_zero_right] at hx_r
          have hx_not_C : x ∉ C_eucl := fun hxC ↦ hg ⟨x, hxC, rfl⟩
          have hex_i : ∃ i : Fin m, r_sf < |x.ofLp i| := by
            by_contra hall; push Not at hall
            exact hx_not_C fun i ↦ abs_le.mp (hall i)
          obtain ⟨i₀, hi₀⟩ := hex_i
          have hgap : 0 < |x.ofLp i₀| - r_sf := sub_pos.mpr hi₀
          obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / (|x.ofLp i₀| - r_sf))
          refine tendsto_atTop_of_eventually_const (i₀ := N₀) fun n hn ↦ ?_
          have hb_le : bSeq n ≤ |x.ofLp i₀| := by
            dsimp [bSeq]
            have hn_gt : 1 / (|x.ofLp i₀| - r_sf) < (n + 2 : ℝ) :=
              lt_of_lt_of_le hN₀ (by linarith [show (N₀ : ℝ) ≤ (n : ℝ) from Nat.cast_le.mpr hn])
            have hinv : 1 / (n + 2 : ℝ) < |x.ofLp i₀| - r_sf :=
              (one_div_lt hgap (by positivity)).mp hn_gt
            linarith [min_le_right δ₀ (1 / (n + 2 : ℝ))]
          have hψ0 : ψ n (expEucl H hClosed x) = 0 := by
            dsimp [ψ]; unfold expCubeCutoff
            simp only [hgr, ↓reduceIte]
            rw [logVec_expEucl H hClosed (hx_r.le.trans hr_tenth)]
            exact Finset.prod_eq_zero
              (f := fun i : Fin m ↦ cube1DRamp r_sf (bSeq n) |x.ofLp i|)
              (Finset.mem_univ i₀)
              ((cube1DRamp_props (hb_props n).1).2.2.2 _ hb_le)
          rw [hψ0, mul_zero]
        · refine tendsto_atTop_of_eventually_const (i₀ := 0) fun n _ ↦ ?_
          rw [(hψ n).2.2.2 g hgr, mul_zero]
  have hC_sub_ball : C_eucl ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) r := fun x hx ↦ by
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt (eucl_norm_le_sqrt_mul_of_abs_le hr_pos.le fun i ↦ abs_le.mpr (hx i)) hr_lt
  have hC_meas : MeasurableSet C_eucl := hC_comp.isClosed.measurableSet
  have hrhs_lim : Tendsto (fun n : ℕ ↦ haarChartConst H hClosed *
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin m)) r,
          f₀ (expEucl H hClosed x) * ψ n (expEucl H hClosed x) *
            haarExpJacobian (chartToLie H hClosed x) ∂volume)
      atTop
      (𝓝 (haarChartConst H hClosed *
        ∫ x in C_eucl, f₀ (expEucl H hClosed x) *
          haarExpJacobian (chartToLie H hClosed x) ∂volume)) := by
    refine Tendsto.const_mul (haarChartConst H hClosed) ?_
    set Br := Metric.ball (0 : EuclideanSpace ℝ (Fin m)) r
    have hsub_eq : (∫ x in C_eucl, f₀ (expEucl H hClosed x) *
          haarExpJacobian (chartToLie H hClosed x) ∂volume) =
        ∫ x in Br, C_eucl.indicator (fun x ↦ f₀ (expEucl H hClosed x) *
          haarExpJacobian (chartToLie H hClosed x)) x ∂volume := by
      rw [← integral_indicator hC_meas, ← integral_indicator Metric.isOpen_ball.measurableSet]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      by_cases hxC : x ∈ C_eucl
      · rw [Set.indicator_of_mem hxC, Set.indicator_of_mem (hC_sub_ball hxC),
          Set.indicator_of_mem hxC]
      · by_cases hxB : x ∈ Br
        · rw [Set.indicator_of_notMem hxC, Set.indicator_of_mem hxB,
            Set.indicator_of_notMem hxC]
        · rw [Set.indicator_of_notMem hxC, Set.indicator_of_notMem hxB]
    rw [hsub_eq]
    have : IsFiniteMeasure (volume.restrict Br) := ⟨by
      rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
      exact measure_ball_lt_top⟩
    have hjac_c : Continuous (fun x : EuclideanSpace ℝ (Fin m) ↦
        haarExpJacobian (chartToLie H hClosed x)) := continuous_jacEucl H hClosed
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ Mf)
      (fun n ↦ (((hf₀_c.comp (continuous_expEucl H hClosed)).mul
        ((hψ n).1.comp (continuous_expEucl H hClosed))).mul hjac_c).aestronglyMeasurable)
      (integrable_const Mf)
      (fun n ↦ Filter.Eventually.of_forall fun x ↦ ?_)
      ((ae_restrict_iff' Metric.isOpen_ball.measurableSet).mpr
        (Filter.Eventually.of_forall fun x hx ↦ ?_))
    · rw [Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg ((hψ n).2.1 (expEucl H hClosed x)).1]
      have hb1 : |f₀ (expEucl H hClosed x)| ≤ Mf := by
        simpa [Real.norm_eq_abs] using hMf _ (Set.mem_univ _)
      have hb2 : ψ n (expEucl H hClosed x) ≤ 1 := ((hψ n).2.1 _).2
      have hb3 : |haarExpJacobian (chartToLie H hClosed x)| ≤ 1 := by
        have hsq := haarExpJacobian_sq_le_one (chartToLie H hClosed x)
        have habs : |haarExpJacobian (chartToLie H hClosed x)| ^ 2 ≤ 1 := by
          rw [sq_abs]; exact hsq
        nlinarith [abs_nonneg (haarExpJacobian (chartToLie H hClosed x))]
      have hp1 := (mul_le_of_le_one_right (abs_nonneg _) hb2).trans hb1
      exact (mul_le_of_le_one_right
        (mul_nonneg (abs_nonneg _) (((hψ n).2.1 _).1)) hb3).trans hp1
    · rw [Metric.mem_ball, dist_zero_right] at hx
      have hmem_r : expEucl H hClosed x ∈ expBall H hClosed r := by
        rw [← expEucl_image_ball]
        exact ⟨x, by rw [Metric.mem_ball, dist_zero_right]; exact hx, rfl⟩
      by_cases hxC : x ∈ C_eucl
      · rw [Set.indicator_of_mem hxC]
        refine tendsto_atTop_of_eventually_const (i₀ := 0) fun n _ ↦ ?_
        rw [(hψ n).2.2.1 _ ⟨x, hxC, rfl⟩, mul_one]
      · rw [Set.indicator_of_notMem hxC]
        have hex_i : ∃ i : Fin m, r_sf < |x.ofLp i| := by
          by_contra hall; push Not at hall
          exact hxC fun i ↦ abs_le.mp (hall i)
        obtain ⟨i₀, hi₀⟩ := hex_i
        have hgap : 0 < |x.ofLp i₀| - r_sf := sub_pos.mpr hi₀
        obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / (|x.ofLp i₀| - r_sf))
        refine tendsto_atTop_of_eventually_const (i₀ := N₀) fun n hn ↦ ?_
        have hb_le : bSeq n ≤ |x.ofLp i₀| := by
          dsimp [bSeq]
          have hn_gt : 1 / (|x.ofLp i₀| - r_sf) < (n + 2 : ℝ) :=
            lt_of_lt_of_le hN₀ (by linarith [show (N₀ : ℝ) ≤ (n : ℝ) from Nat.cast_le.mpr hn])
          have hinv : 1 / (n + 2 : ℝ) < |x.ofLp i₀| - r_sf :=
            (one_div_lt hgap (by positivity)).mp hn_gt
          linarith [min_le_right δ₀ (1 / (n + 2 : ℝ))]
        have hψ0 : ψ n (expEucl H hClosed x) = 0 := by
          dsimp [ψ]; unfold expCubeCutoff
          simp only [hmem_r, ↓reduceIte]
          rw [logVec_expEucl H hClosed (hx.le.trans hr_tenth)]
          exact Finset.prod_eq_zero
            (f := fun i : Fin m ↦ cube1DRamp r_sf (bSeq n) |x.ofLp i|)
            (Finset.mem_univ i₀)
            ((cube1DRamp_props (hb_props n).1).2.2.2 _ hb_le)
        rw [hψ0, mul_zero, zero_mul]
  have heq_eucl := tendsto_nhds_unique hlhs_lim (hrhs_lim.congr fun n ↦ (hstep_n n).symm)
  rw [heq_eucl]
  congr 1
  -- Step 3: Push `C_eucl` on `EuclideanSpace ℝ (Fin m)` to `Fin m → ℝ` (`cubeIterIntegral`)
  have hmp_lp := PiLp.volume_preserving_toLp (Fin m)
  let me_lp := (EuclideanSpace.equiv (Fin m) ℝ).symm.toHomeomorph.toMeasurableEquiv
  have hme_mp : MeasurePreserving me_lp (volume : Measure (Fin m → ℝ))
      (volume : Measure (EuclideanSpace ℝ (Fin m))) := hmp_lp
  rw [← integral_indicator hC_meas, ← hme_mp.map_eq, me_lp.measurableEmbedding.integral_map]
  let C_pi : Set (Fin m → ℝ) := {x | ∀ i : Fin m, x i ∈ Set.Icc (-r_sf) r_sf}
  have hC_pi_meas : MeasurableSet C_pi := by
    have heq : C_pi = Set.univ.pi fun _ ↦ Set.Icc (-r_sf) r_sf :=
      Set.ext fun x ↦ ⟨fun hx i _ ↦ hx i, fun hx i ↦ hx i (Set.mem_univ i)⟩
    rw [heq]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hind_eq : (fun x : Fin m → ℝ ↦ C_eucl.indicator
        (fun z ↦ f₀ (expEucl H hClosed z) * haarExpJacobian (chartToLie H hClosed z))
          (me_lp x)) =
      C_pi.indicator (fun x ↦ f (g₀ * expEucl H hClosed (WithLp.toLp 2 x)) *
        haarExpJacobian (chartToLie H hClosed (WithLp.toLp 2 x))) := by
    funext x
    have hmem_iff : me_lp x ∈ C_eucl ↔ x ∈ C_pi := Iff.rfl
    by_cases hx : x ∈ C_pi
    · rw [Set.indicator_of_mem (hmem_iff.mpr hx), Set.indicator_of_mem hx]; rfl
    · rw [Set.indicator_of_notMem (mt hmem_iff.mp hx), Set.indicator_of_notMem hx]
  rw [hind_eq, integral_indicator hC_pi_meas]
  have hjac_c : Continuous (fun x : EuclideanSpace ℝ (Fin m) ↦
      haarExpJacobian (chartToLie H hClosed x)) := continuous_jacEucl H hClosed
  have hcont_pi : Continuous (fun x : Fin m → ℝ ↦
      f (g₀ * expEucl H hClosed (WithLp.toLp 2 x)) *
        haarExpJacobian (chartToLie H hClosed (WithLp.toLp 2 x))) :=
    ((hf₀_c.comp (continuous_expEucl H hClosed)).mul hjac_c).comp
      (EuclideanSpace.equiv (Fin m) ℝ).symm.continuous
  exact setIntegral_pi_Icc_eq_cubeIterIntegral (by linarith : -r_sf ≤ r_sf) m hcont_pi


private lemma cubeIterIntegral_cast_dim {D₁ D₂ : ℕ} (h : D₁ = D₂) (a b : ℝ)
    (g : (Fin D₂ → ℝ) → ℝ) :
    cubeIterIntegral D₁ a b (fun x ↦ g (fun i ↦ x (Fin.cast h.symm i))) =
      cubeIterIntegral D₂ a b g := by
  subst h; rfl

private lemma cubeIterIntegral_cast_dim' {D₁ D₂ : ℕ} (h : D₁ = D₂) (a b : ℝ)
    (g : (Fin D₁ → ℝ) → ℝ) :
    cubeIterIntegral D₁ a b g =
      cubeIterIntegral D₂ a b (fun y ↦ g (fun i ↦ y (Fin.cast h i))) := by
  subst h; rfl

private def joinHeadBlock {m D : ℕ} (x₀ : Fin m → ℝ) (xs : Fin D → ℝ)
    (idx : Fin (m + D)) : ℝ :=
  if h : idx.1 < m then x₀ ⟨idx.1, h⟩ else xs ⟨idx.1 - m, by omega⟩

private lemma joinHeadBlock_lt {m D : ℕ} (x₀ : Fin m → ℝ) (xs : Fin D → ℝ)
    (idx : Fin (m + D)) (h : idx.1 < m) :
    joinHeadBlock x₀ xs idx = x₀ ⟨idx.1, h⟩ := by
  unfold joinHeadBlock; simp only [h, ↓reduceDIte]

private lemma joinHeadBlock_not_lt {m D : ℕ} (x₀ : Fin m → ℝ) (xs : Fin D → ℝ)
    (idx : Fin (m + D)) (h : ¬ (idx.1 < m)) :
    joinHeadBlock x₀ xs idx = xs ⟨idx.1 - m, by omega⟩ := by
  unfold joinHeadBlock; simp only [h, ↓reduceDIte]

private lemma continuous_joinHeadBlock_pair (m D : ℕ) :
    Continuous (fun p : (Fin m → ℝ) × (Fin D → ℝ) ↦ joinHeadBlock p.1 p.2) := by
  refine continuous_pi fun idx ↦ ?_
  unfold joinHeadBlock
  by_cases h : idx.1 < m
  · simp only [h, ↓reduceDIte]
    exact (continuous_apply (⟨idx.1, h⟩ : Fin m)).comp continuous_fst
  · simp only [h, ↓reduceDIte]
    exact (continuous_apply (⟨idx.1 - m, by omega⟩ : Fin D)).comp continuous_snd

private lemma cubeIterIntegral_joinHeadBlock (m : ℕ) :
    ∀ (D : ℕ) (a b : ℝ) (g : (Fin (m + D) → ℝ) → ℝ),
      cubeIterIntegral (m + D) a b g =
        cubeIterIntegral m a b (fun x₀ ↦
          cubeIterIntegral D a b (fun xs ↦ g (joinHeadBlock x₀ xs))) := by
  induction m with
  | zero =>
    intro D a b g
    have h0 : 0 + D = D := Nat.zero_add D
    rw [cubeIterIntegral_cast_dim' h0 a b g]
    rfl
  | succ k ih =>
    intro D a b g
    have hassoc : (k + 1) + D = (k + D) + 1 := by omega
    rw [cubeIterIntegral_cast_dim' hassoc a b g]
    dsimp only [cubeIterIntegral]
    refine intervalIntegral.integral_congr fun x₀ _ ↦ ?_
    rw [ih D a b]
    refine congrArg _ (funext fun x_tail ↦ congrArg _ (funext fun xs ↦
      congrArg g (funext fun ⟨val, hval⟩ ↦ ?_)))
    cases val with
    | zero =>
      have hc0 : Fin.cast hassoc ⟨0, hval⟩ = (0 : Fin ((k + D) + 1)) := Fin.ext rfl
      rw [hc0]
      have h0lt : (⟨0, hval⟩ : Fin ((k + 1) + D)).1 < k + 1 := Nat.zero_lt_succ k
      unfold joinHeadBlock
      simp only [h0lt, ↓reduceDIte]
      rfl
    | succ v =>
      have hcv : Fin.cast hassoc ⟨v + 1, hval⟩ = (⟨v, by omega⟩ : Fin (k + D)).succ :=
        Fin.ext rfl
      rw [hcv, Fin.cons_succ]
      dsimp only [joinHeadBlock]
      by_cases hv : v < k
      · have hv1 : v + 1 < k + 1 := Nat.succ_lt_succ hv
        simp only [hv, hv1, ↓reduceDIte]
        have hc1 : (⟨v + 1, hv1⟩ : Fin (k + 1)) = (⟨v, hv⟩ : Fin k).succ := Fin.ext rfl
        rw [hc1, Fin.cons_succ]
      · have hnv1 : ¬ (v + 1 < k + 1) := by omega
        simp only [hv, hnv1, ↓reduceDIte]
        exact congrArg xs (Fin.ext (by dsimp only; omega))

/-- Extracts block `k : Fin K` of length `m` from a flattened cube vector `x : Fin (K * m) → ℝ`. -/
def coordBlockSlice {K m : ℕ} (x : Fin (K * m) → ℝ) (k : Fin K) (i : Fin m) : ℝ :=
  x ⟨k.1 * m + i.1, by
    have hk : k.1 + 1 ≤ K := k.2
    have hi : i.1 < m := i.2
    have hmul : (k.1 + 1) * m ≤ K * m := Nat.mul_le_mul_right m hk
    nlinarith⟩

private lemma cont_param_intervalIntegral_bigs
    (α : Type*) [TopologicalSpace α] (a b : ℝ) {F : α → ℝ → ℝ}
    (hF : Continuous (fun p : α × ℝ ↦ F p.1 p.2)) :
    Continuous (fun y : α ↦ ∫ x in a..b, F y x) := by
  rw [continuous_iff_continuousAt]
  intro y₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  rcases eq_or_ne a b with rfl | hne
  · filter_upwards with _
    simp only [intervalIntegral.integral_same, dist_self]; exact hε
  · have hlen : 0 < |b - a| := abs_pos.mpr (sub_ne_zero.mpr hne.symm)
    set δ_f : ℝ := ε / (2 * |b - a|)
    have hδ_f : 0 < δ_f := div_pos hε (mul_pos zero_lt_two hlen)
    have htube : ∀ x : ℝ, ∃ (U : Set α) (V : Set ℝ),
        U ∈ 𝓝 y₀ ∧ IsOpen V ∧ x ∈ V ∧
          ∀ y ∈ U, ∀ x' ∈ V, |F y x' - F y₀ x'| < δ_f := fun x ↦ by
      have hop : IsOpen {p : α × ℝ | |F p.1 p.2 - F y₀ x| < δ_f / 2} :=
        isOpen_lt (continuous_abs.comp (hF.sub continuous_const)) continuous_const
      have hmem0 : (y₀, x) ∈ {p : α × ℝ | |F p.1 p.2 - F y₀ x| < δ_f / 2} := by
        change |F y₀ x - F y₀ x| < δ_f / 2
        simpa using half_pos hδ_f
      obtain ⟨U, hU_nhds, V₀, hV₀_nhds, hsub⟩ := mem_nhds_prod_iff.mp (hop.mem_nhds hmem0)
      obtain ⟨V, hV_sub, hV_open, hxV⟩ := mem_nhds_iff.mp hV₀_nhds
      refine ⟨U, V, hU_nhds, hV_open, hxV, fun y hy x' hx' ↦ ?_⟩
      have d1 : |F y x' - F y₀ x| < δ_f / 2 := @hsub (y, x') ⟨hy, hV_sub hx'⟩
      have d2 : |F y₀ x' - F y₀ x| < δ_f / 2 :=
        @hsub (y₀, x') ⟨mem_of_mem_nhds hU_nhds, hV_sub hx'⟩
      linarith [abs_sub_le (F y x') (F y₀ x) (F y₀ x'), abs_sub_comm (F y₀ x') (F y₀ x)]
    choose U V hU_nhds hV_open hxV hUV_b using htube
    obtain ⟨t_fin, _, hcov⟩ := isCompact_uIcc (a := a) (b := b) |>.elim_nhds_subcover V
      (fun x _ ↦ (hV_open x).mem_nhds (hxV x))
    have hU_inter : (⋂ x ∈ t_fin, U x) ∈ 𝓝 y₀ :=
      (biInter_finset_mem t_fin).mpr fun x _ ↦ hU_nhds x
    filter_upwards [hU_inter] with y hy
    have hpt : ∀ x' ∈ Set.uIoc a b, ‖F y x' - F y₀ x'‖ ≤ δ_f := fun x' hx' ↦ by
      obtain ⟨x_c, hxc, hx'_in⟩ := Set.mem_iUnion₂.mp (hcov (Set.uIoc_subset_uIcc hx'))
      rw [Real.norm_eq_abs]
      exact (hUV_b x_c y (Set.mem_iInter₂.mp hy x_c hxc) x' hx'_in).le
    rw [Real.dist_eq, ← intervalIntegral.integral_sub (a := a) (b := b) (μ := volume)
      (f := fun x ↦ F y x) (g := fun x ↦ F y₀ x)
      ((hF.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b)
      ((hF.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b)]
    have hn := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [Real.norm_eq_abs] at hn
    have hp : δ_f * |b - a| = ε / 2 := by dsimp only [δ_f]; field_simp [hlen.ne']
    linarith

private lemma cont_cubeIterIntegral_param_bigs (D : ℕ) :
    ∀ {α : Type*} [TopologicalSpace α] (a b : ℝ) {F : α → (Fin D → ℝ) → ℝ},
      Continuous (fun p : α × (Fin D → ℝ) ↦ F p.1 p.2) →
      Continuous (fun y : α ↦ cubeIterIntegral D a b (F y)) := by
  induction D with
  | zero =>
    intro α _ _ _ _ hF
    exact hF.comp (continuous_id.prodMk (continuous_const : Continuous fun _ : α ↦ (@Fin.elim0 ℝ)))
  | succ n ih =>
    intro α _ a b F hF
    dsimp only [cubeIterIntegral]
    refine cont_param_intervalIntegral_bigs α a b ?_
    refine ih (α := α × ℝ) a b (F := fun (p : α × ℝ) xs ↦ F p.1 (Fin.cons p.2 xs)) ?_
    exact hF.comp ((continuous_fst.comp continuous_fst).prodMk
      ((cont_finCons_prod_bigs n).comp
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))

private lemma cubeIterIntegral_const_mul_bigs
    (D : ℕ) (a b c : ℝ) {f : (Fin D → ℝ) → ℝ} (hf : Continuous f) :
    cubeIterIntegral D a b (fun x ↦ c * f x) = c * cubeIterIntegral D a b f := by
  induction D with
  | zero => rfl
  | succ n ih =>
    dsimp only [cubeIterIntegral]
    have hcongr : (fun x₀ ↦ cubeIterIntegral n a b fun xs ↦ c * f (Fin.cons x₀ xs)) =
        fun x₀ ↦ c * cubeIterIntegral n a b (fun xs ↦ f (Fin.cons x₀ xs)) :=
      funext fun x₀ ↦ ih (hf.comp (cont_finCons_const_bigs n x₀))
    rw [hcongr]
    exact intervalIntegral.integral_const_mul c _

/-- **BIGS2b (`finPi_probHaar_leftMul_expCube_eq_cubeIterIntegral`):**
    Inductive `K`-link product lift of `BIGS2a` around any background tuple `U_bg : Fin K → H`:
    under `0 < r_sf` and `Real.sqrt (lieDimSubgroup H hClosed : ℝ) * r_sf < haarChartRadius H
    hClosed`, the `Measure.pi (fun _ : Fin K ↦ probHaar H)` integral over the product cube
    neighborhood `{u : Fin K → H | ∀ k, u k ∈ (U_bg k * ·) '' expCubeSet H hClosed r_sf}` equals
    `(haarChartConst H hClosed) ^ K * cubeIterIntegral (K * m) (-r_sf) r_sf` with centered
    product Jacobian `∏ k : Fin K, haarExpJacobian (chartToLie (coordBlockSlice x k))`. -/
theorem finPi_probHaar_leftMul_expCube_eq_cubeIterIntegral {d : ℕ}
    (H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ)) [CompactSpace H]
    (hClosed : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ)))
    (K : ℕ) (U_bg : Fin K → H) {F : (Fin K → H) → ℝ} (hF : Continuous F)
    {r_sf : ℝ} (hr_pos : 0 < r_sf)
    (hr_lt : Real.sqrt (lieDimSubgroup H hClosed : ℝ) * r_sf < haarChartRadius H hClosed) :
    MeasurableSet {u : Fin K → H |
      ∀ k : Fin K, u k ∈ (fun g : H ↦ U_bg k * g) '' expCubeSet H hClosed r_sf} ∧
    (∫ u in {u : Fin K → H |
        ∀ k : Fin K, u k ∈ (fun g : H ↦ U_bg k * g) '' expCubeSet H hClosed r_sf},
        F u ∂(Measure.pi fun _ : Fin K ↦ probHaar H)) =
      (haarChartConst H hClosed) ^ K *
        cubeIterIntegral (K * lieDimSubgroup H hClosed) (-r_sf) r_sf
          (fun x : Fin (K * lieDimSubgroup H hClosed) → ℝ ↦
            F (fun k ↦ U_bg k *
                expEucl H hClosed (WithLp.toLp 2 (coordBlockSlice x k))) *
              ∏ k : Fin K,
                haarExpJacobian (chartToLie H hClosed
                  (WithLp.toLp 2 (coordBlockSlice x k)))) := by
  set m := lieDimSubgroup H hClosed
  have hm_meas : ∀ g₀ : H,
      MeasurableSet ((fun g : H ↦ g₀ * g) '' expCubeSet H hClosed r_sf) := fun g₀ ↦
    (probHaar_leftMul_expCube_eq_cubeIterIntegral H hClosed g₀
      (f := fun _ ↦ 0) continuous_const hr_pos hr_lt).1
  have hmeas_K : ∀ (n : ℕ) (bg : Fin n → H),
      MeasurableSet {u : Fin n → H |
        ∀ k : Fin n, u k ∈ (fun g : H ↦ bg k * g) '' expCubeSet H hClosed r_sf} :=
    fun n bg ↦ by
      have heq : {u : Fin n → H |
            ∀ k : Fin n, u k ∈ (fun g : H ↦ bg k * g) '' expCubeSet H hClosed r_sf} =
          Set.univ.pi fun k : Fin n ↦ (fun g : H ↦ bg k * g) '' expCubeSet H hClosed r_sf := by
        ext u; simp
      rw [heq]
      exact MeasurableSet.univ_pi fun k ↦ hm_meas (bg k)
  refine ⟨hmeas_K K U_bg, ?_⟩
  induction K with
  | zero =>
    have huniv : {u : Fin 0 → H |
        ∀ k : Fin 0, u k ∈ (fun g : H ↦ U_bg k * g) '' expCubeSet H hClosed r_sf} =
          Set.univ := by ext u; simp
    have hconst : F = fun _ ↦ F Fin.elim0 :=
      funext fun u ↦ congrArg F (funext fun k ↦ Fin.elim0 k)
    have : IsProbabilityMeasure (Measure.pi fun _ : Fin 0 ↦ probHaar H) := inferInstance
    rw [huniv, Measure.restrict_univ, hconst, integral_const, probReal_univ, one_smul, pow_zero,
      one_mul]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    rw [cubeIterIntegral_cast_dim' (Nat.zero_mul m) (-r_sf) r_sf]
    rfl
  | succ n ih =>
    let S_head : Set H := (fun g : H ↦ U_bg 0 * g) '' expCubeSet H hClosed r_sf
    let bg_tail : Fin n → H := fun j ↦ U_bg j.succ
    let S_tail : Set (Fin n → H) :=
      {us | ∀ j : Fin n, us j ∈ (fun g : H ↦ bg_tail j * g) '' expCubeSet H hClosed r_sf}
    let S_all : Set (Fin (n + 1) → H) :=
      {u | ∀ k : Fin (n + 1), u k ∈ (fun g : H ↦ U_bg k * g) '' expCubeSet H hClosed r_sf}
    let me := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ H) 0
    have hmp := (MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin (n + 1) ↦ probHaar H) 0).symm
    have hsymm_eq : ∀ p : H × (Fin n → H), me.symm p = Fin.cons p.1 p.2 := fun p ↦ by
      funext k
      refine Fin.cases ?_ (fun j ↦ ?_) k <;>
        simp [me, MeasurableEquiv.piFinSuccAbove]
    have hsymm_c : Continuous (fun p : H × (Fin n → H) ↦
        (Fin.cons p.1 p.2 : Fin (n + 1) → H)) := by
      refine continuous_pi fun k ↦ ?_
      refine Fin.cases ?_ (fun j ↦ ?_) k
      · exact continuous_fst
      · exact (continuous_apply j).comp continuous_snd
    rw [← integral_indicator (hmeas_K (n + 1) U_bg), ← hmp.map_eq,
      me.symm.measurableEmbedding.integral_map]
    have hpt_ind : (fun p : H × (Fin n → H) ↦ S_all.indicator F (me.symm p)) =
        fun p ↦ S_head.indicator (fun _ ↦ (1 : ℝ)) p.1 *
          S_tail.indicator (fun us ↦ F (Fin.cons p.1 us)) p.2 := by
      funext ⟨u₀, us⟩
      rw [hsymm_eq]
      by_cases hu₀ : u₀ ∈ S_head <;> by_cases hus : us ∈ S_tail
      · have hm : Fin.cons u₀ us ∈ S_all := fun k ↦ Fin.cases hu₀ hus k
        simp [hu₀, hus, hm]
      · have hm : Fin.cons u₀ us ∉ S_all := fun h ↦ hus fun j ↦ h j.succ
        simp [hu₀, hus, hm]
      · have hm : Fin.cons u₀ us ∉ S_all := fun h ↦ hu₀ (h 0)
        simp [hu₀, hus, hm]
      · have hm : Fin.cons u₀ us ∉ S_all := fun h ↦ hu₀ (h 0)
        simp [hu₀, hus, hm]
    have : IsProbabilityMeasure (Measure.pi fun _ : Fin n ↦ probHaar H) := inferInstance
    have hint_prod : Integrable
        (fun p : H × (Fin n → H) ↦ S_head.indicator (fun _ ↦ (1 : ℝ)) p.1 *
          S_tail.indicator (fun us ↦ F (Fin.cons p.1 us)) p.2)
        ((probHaar H).prod (Measure.pi fun _ : Fin n ↦ probHaar H)) := by
      have heq_p : (fun p : H × (Fin n → H) ↦ S_head.indicator (fun _ ↦ (1 : ℝ)) p.1 *
            S_tail.indicator (fun us ↦ F (Fin.cons p.1 us)) p.2) =
          (S_head ×ˢ S_tail).indicator (fun p ↦ F (Fin.cons p.1 p.2)) := by
        funext ⟨u₀, us⟩
        by_cases hu₀ : u₀ ∈ S_head <;> by_cases hus : us ∈ S_tail <;> simp [hu₀, hus]
      rw [heq_p]
      exact ((hF.comp hsymm_c).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).indicator ((hm_meas (U_bg 0)).prod
          (hmeas_K n bg_tail))
    rw [hpt_ind, MeasureTheory.integral_prod _ hint_prod]
    let G_head : H → ℝ := fun u₀ ↦
      cubeIterIntegral (n * m) (-r_sf) r_sf
        (fun xs : Fin (n * m) → ℝ ↦
          F (Fin.cons u₀ (fun j ↦ bg_tail j *
              expEucl H hClosed (WithLp.toLp 2 (coordBlockSlice xs j)))) *
            ∏ j : Fin n,
              haarExpJacobian (chartToLie H hClosed (WithLp.toLp 2 (coordBlockSlice xs j))))
    have hinner : ∀ u₀ : H,
        (∫ us : Fin n → H, S_head.indicator (fun _ ↦ (1 : ℝ)) u₀ *
            S_tail.indicator (fun us ↦ F (Fin.cons u₀ us)) us
            ∂(Measure.pi fun _ : Fin n ↦ probHaar H)) =
          S_head.indicator (fun u ↦ (haarChartConst H hClosed) ^ n * G_head u) u₀ := fun u₀ ↦ by
      rw [integral_const_mul]
      by_cases hu₀ : u₀ ∈ S_head
      · rw [Set.indicator_of_mem hu₀, Set.indicator_of_mem hu₀, one_mul,
          integral_indicator (hmeas_K n bg_tail)]
        exact ih bg_tail (hF.comp (hsymm_c.comp (continuous_const.prodMk continuous_id)))
      · simp [hu₀]
    simp_rw [hinner]
    have hslice_c : ∀ (k : Fin n),
        Continuous (fun xs : Fin (n * m) → ℝ ↦ WithLp.toLp 2 (coordBlockSlice xs k)) :=
      fun k ↦ (EuclideanSpace.equiv (Fin m) ℝ).symm.continuous.comp
        (continuous_pi fun i ↦ continuous_apply _)
    have hjac_c : Continuous (fun z : EuclideanSpace ℝ (Fin m) ↦
        haarExpJacobian (chartToLie H hClosed z)) := continuous_jacEucl H hClosed
    have hG_c : Continuous G_head := by
      refine cont_cubeIterIntegral_param_bigs (n * m) (α := H) (-r_sf) r_sf ?_
      have harg_c : Continuous (fun p : H × (Fin (n * m) → ℝ) ↦
          (Fin.cons p.1 (fun j : Fin n ↦ bg_tail j *
            expEucl H hClosed (WithLp.toLp 2 (coordBlockSlice p.2 j))) : Fin (n + 1) → H)) :=
        hsymm_c.comp (continuous_fst.prodMk (continuous_pi fun j ↦
          continuous_const.mul ((continuous_expEucl H hClosed).comp
            ((hslice_c j).comp continuous_snd))))
      have hprod_j : Continuous (fun p : H × (Fin (n * m) → ℝ) ↦
          ∏ j : Fin n,
            haarExpJacobian (chartToLie H hClosed (WithLp.toLp 2 (coordBlockSlice p.2 j)))) :=
        continuous_finsetProd _ fun j _ ↦ hjac_c.comp ((hslice_c j).comp continuous_snd)
      exact (hF.comp harg_c).mul hprod_j
    rw [integral_indicator (hm_meas (U_bg 0)), integral_const_mul]
    rw [(probHaar_leftMul_expCube_eq_cubeIterIntegral H hClosed (U_bg 0) hG_c hr_pos hr_lt).2]
    have hpow_c : (haarChartConst H hClosed) ^ n * (haarChartConst H hClosed *
          cubeIterIntegral m (-r_sf) r_sf
            (fun x₀ ↦ G_head (U_bg 0 * expEucl H hClosed (WithLp.toLp 2 x₀)) *
              haarExpJacobian (chartToLie H hClosed (WithLp.toLp 2 x₀)))) =
        (haarChartConst H hClosed) ^ (n + 1) *
          cubeIterIntegral m (-r_sf) r_sf
            (fun x₀ ↦ G_head (U_bg 0 * expEucl H hClosed (WithLp.toLp 2 x₀)) *
              haarExpJacobian (chartToLie H hClosed (WithLp.toLp 2 x₀))) := by
      rw [pow_succ]; ring
    rw [hpow_c]
    congr 1
    -- Merge `cubeIterIntegral m` and `cubeIterIntegral (n * m)` into `((n + 1) * m)`
    have hmul_dim : m + n * m = (n + 1) * m := by ring
    let Φ_full : (Fin ((n + 1) * m) → ℝ) → ℝ := fun x ↦
      F (fun k ↦ U_bg k * expEucl H hClosed (WithLp.toLp 2 (coordBlockSlice x k))) *
        ∏ k : Fin (n + 1),
          haarExpJacobian (chartToLie H hClosed (WithLp.toLp 2 (coordBlockSlice x k)))
    have hcast_rhs : cubeIterIntegral ((n + 1) * m) (-r_sf) r_sf Φ_full =
        cubeIterIntegral (m + n * m) (-r_sf) r_sf
          (fun y ↦ Φ_full (fun i ↦ y (Fin.cast hmul_dim.symm i))) :=
      (cubeIterIntegral_cast_dim hmul_dim (-r_sf) r_sf Φ_full).symm
    rw [hcast_rhs, cubeIterIntegral_joinHeadBlock m (n * m) (-r_sf) r_sf]
    congr 1; funext x₀
    set j0 : ℝ := haarExpJacobian (chartToLie H hClosed (WithLp.toLp 2 x₀))
    have hpull_j0 : G_head (U_bg 0 * expEucl H hClosed (WithLp.toLp 2 x₀)) * j0 =
        cubeIterIntegral (n * m) (-r_sf) r_sf
          (fun xs ↦ j0 * (F (Fin.cons (U_bg 0 * expEucl H hClosed (WithLp.toLp 2 x₀))
              (fun j ↦ bg_tail j *
                expEucl H hClosed (WithLp.toLp 2 (coordBlockSlice xs j)))) *
            ∏ j : Fin n,
              haarExpJacobian (chartToLie H hClosed (WithLp.toLp 2 (coordBlockSlice xs j))))) := by
      rw [mul_comm _ j0]
      refine (cubeIterIntegral_const_mul_bigs (n * m) (-r_sf) r_sf j0 ?_).symm
      exact (hF.comp (hsymm_c.comp (continuous_const.prodMk (continuous_pi fun j ↦
        continuous_const.mul ((continuous_expEucl H hClosed).comp (hslice_c j)))))).mul
        (continuous_finsetProd _ fun j _ ↦ hjac_c.comp (hslice_c j))
    rw [hpull_j0]
    congr 1; funext xs
    let y_full : Fin ((n + 1) * m) → ℝ :=
      fun i ↦ joinHeadBlock x₀ xs (Fin.cast hmul_dim.symm i)
    have hslice0 : coordBlockSlice y_full 0 = x₀ := by
      funext i
      unfold coordBlockSlice y_full
      refine (joinHeadBlock_lt x₀ xs _ ?_).trans (congrArg x₀ (Fin.ext ?_))
      · change (0 : Fin (n + 1)).1 * m + i.1 < m
        simp [i.2]
      · change (0 : Fin (n + 1)).1 * m + i.1 = i.1
        simp
    have hslices : ∀ j : Fin n, coordBlockSlice y_full j.succ = coordBlockSlice xs j :=
      fun j ↦ by
        funext i
        unfold coordBlockSlice y_full
        refine (joinHeadBlock_not_lt x₀ xs _ ?_).trans (congrArg xs (Fin.ext ?_))
        · change ¬ ((j.1 + 1) * m + i.1 < m)
          have hm1 : 1 * m ≤ (j.1 + 1) * m := Nat.mul_le_mul_right m (by omega)
          omega
        · change (j.1 + 1) * m + i.1 - m = j.1 * m + i.1
          have hexp : (j.1 + 1) * m = j.1 * m + m := by ring
          omega
    have hF_eq : F (Fin.cons (U_bg 0 * expEucl H hClosed (WithLp.toLp 2 x₀))
          (fun j ↦ bg_tail j * expEucl H hClosed (WithLp.toLp 2 (coordBlockSlice xs j)))) =
        F (fun k ↦ U_bg k * expEucl H hClosed (WithLp.toLp 2 (coordBlockSlice y_full k))) := by
      congr 1; funext k
      refine Fin.cases ?_ (fun j ↦ ?_) k
      · simp [hslice0]
      · simp [bg_tail, hslices j]
    dsimp only [Φ_full]
    change j0 * _ = F (fun k ↦ U_bg k * expEucl H hClosed
        (WithLp.toLp 2 (coordBlockSlice y_full k))) *
      ∏ k : Fin (n + 1),
        haarExpJacobian (chartToLie H hClosed (WithLp.toLp 2 (coordBlockSlice y_full k)))
    rw [Fin.prod_univ_succ, hslice0, hF_eq]
    simp_rw [hslices]
    dsimp only [j0]; ring

end LeftHaarExpCubeFubini


/-!
## Section 3 (`BIGS3`): Zero-PDE Anisotropic Maurey & Self-Bounding Sub-Gamma Cube MGF
-/

section AnisotropicSelfBoundingCubeSubGamma

private lemma clamp_mem_bigs {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    max a (min b x) ∈ Set.Icc a b :=
  ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩

private lemma clamp_eq_bigs {a b x : ℝ} (hx : x ∈ Set.Icc a b) :
    max a (min b x) = x := by
  rw [min_eq_right hx.2, max_eq_right hx.1]

private lemma prekopa_leindler_1d_bigs {a b : ℝ} (hab : a ≤ b)
    {g₁ g₂ h : ℝ → ℝ}
    (hg₁_c : Continuous g₁) (hg₂_c : Continuous g₂) (hh_c : Continuous h)
    (hg₁_p : ∀ x ∈ Set.Icc a b, 0 < g₁ x)
    (hg₂_p : ∀ y ∈ Set.Icc a b, 0 < g₂ y)
    (hmid : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b,
      Real.sqrt (g₁ x * g₂ y) ≤ h ((x + y) / 2)) :
    Real.sqrt ((∫ x in a..b, g₁ x) * (∫ y in a..b, g₂ y)) ≤ ∫ u in a..b, h u := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp only [intervalIntegral.integral_same, mul_zero, Real.sqrt_zero, le_refl]
  · have hne : (Set.Icc a b).Nonempty := Set.nonempty_Icc.mpr hab
    obtain ⟨x_m, hx_m_in, hx_m⟩ := isCompact_Icc.exists_isMinOn hne hg₁_c.continuousOn
    obtain ⟨y_m, hy_m_in, hy_m⟩ := isCompact_Icc.exists_isMinOn hne hg₂_c.continuousOn
    set c₁ : ℝ := g₁ x_m
    set c₂ : ℝ := g₂ y_m
    have hc₁_p : 0 < c₁ := hg₁_p x_m hx_m_in
    have hc₂_p : 0 < c₂ := hg₂_p y_m hy_m_in
    let cl : ℝ → ℝ := fun x ↦ max a (min b x)
    have hcl_c : Continuous cl := continuous_const.max (continuous_const.min continuous_id)
    let G₁ : ℝ → ℝ := fun x ↦ g₁ (cl x)
    let G₂ : ℝ → ℝ := fun x ↦ g₂ (cl x)
    have hG₁_c : Continuous G₁ := hg₁_c.comp hcl_c
    have hG₂_c : Continuous G₂ := hg₂_c.comp hcl_c
    have hG₁_ge : ∀ x : ℝ, c₁ ≤ G₁ x := fun x ↦ hx_m (clamp_mem_bigs hab x)
    have hG₂_ge : ∀ x : ℝ, c₂ ≤ G₂ x := fun x ↦ hy_m (clamp_mem_bigs hab x)
    have hI₁_eq : (∫ x in a..b, G₁ x) = ∫ x in a..b, g₁ x :=
      intervalIntegral.integral_congr fun x hx ↦
        congrArg g₁ (clamp_eq_bigs (by rwa [Set.uIcc_of_le hab] at hx))
    have hI₂_eq : (∫ y in a..b, G₂ y) = ∫ y in a..b, g₂ y :=
      intervalIntegral.integral_congr fun y hy ↦
        congrArg g₂ (clamp_eq_bigs (by rwa [Set.uIcc_of_le hab] at hy))
    set I₁ : ℝ := ∫ x in a..b, G₁ x
    set I₂ : ℝ := ∫ y in a..b, G₂ y
    have hI₁_p : 0 < I₁ := by
      have hlo := intervalIntegral.integral_mono_on hab
        ((continuous_const : Continuous fun _ : ℝ ↦ c₁).intervalIntegrable (μ := volume) a b)
        (hG₁_c.intervalIntegrable a b) (fun x _ ↦ hG₁_ge x)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hlo
      linarith [mul_pos (sub_pos.mpr hlt) hc₁_p]
    have hI₂_p : 0 < I₂ := by
      have hlo := intervalIntegral.integral_mono_on hab
        ((continuous_const : Continuous fun _ : ℝ ↦ c₂).intervalIntegrable (μ := volume) a b)
        (hG₂_c.intervalIntegrable a b) (fun y _ ↦ hG₂_ge y)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hlo
      linarith [mul_pos (sub_pos.mpr hlt) hc₂_p]
    let F₁ : ℝ → ℝ := fun x ↦ (∫ t in a..x, G₁ t) / I₁
    let F₂ : ℝ → ℝ := fun y ↦ (∫ t in a..y, G₂ t) / I₂
    have hF₁_sd : ∀ x : ℝ, HasStrictDerivAt F₁ (G₁ x / I₁) x := fun x ↦
      (intervalIntegral.integral_hasStrictDerivAt_right (hG₁_c.intervalIntegrable a x)
        (hG₁_c.stronglyMeasurableAtFilter volume (𝓝 x)) hG₁_c.continuousAt).div_const I₁
    have hF₂_sd : ∀ y : ℝ, HasStrictDerivAt F₂ (G₂ y / I₂) y := fun y ↦
      (intervalIntegral.integral_hasStrictDerivAt_right (hG₂_c.intervalIntegrable a y)
        (hG₂_c.stronglyMeasurableAtFilter volume (𝓝 y)) hG₂_c.continuousAt).div_const I₂
    have hF_diff : ∀ {G : ℝ → ℝ} {c I : ℝ},
        Continuous G → 0 < I → (∀ x, c ≤ G x) →
        ∀ {x y : ℝ}, x ≤ y →
          (c / I) * (y - x) ≤ (∫ t in a..y, G t) / I - (∫ t in a..x, G t) / I := by
      intro G c I hGc hIp hGge x y hxy
      have hsp : (∫ t in a..y, G t) - (∫ t in a..x, G t) = ∫ t in x..y, G t := by
        have ha := intervalIntegral.integral_add_adjacent_intervals
          (hGc.intervalIntegrable (μ := volume) a x)
          (hGc.intervalIntegrable (μ := volume) x y)
        linarith
      have hlo := intervalIntegral.integral_mono_on hxy
        ((continuous_const : Continuous fun _ : ℝ ↦ c).intervalIntegrable (μ := volume) x y)
        (hGc.intervalIntegrable x y) (fun t _ ↦ hGge t)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hlo
      rw [← sub_div, hsp]
      have hd := div_le_div_of_nonneg_right hlo hIp.le
      rwa [mul_comm (y - x) c, mul_div_right_comm] at hd
    have hF₁_mono : StrictMono F₁ := fun x y hxy ↦ by
      have hd := hF_diff hG₁_c hI₁_p hG₁_ge hxy.le
      have hp : 0 < (c₁ / I₁) * (y - x) := mul_pos (div_pos hc₁_p hI₁_p) (sub_pos.mpr hxy)
      dsimp only [F₁]; linarith
    have hF₂_mono : StrictMono F₂ := fun x y hxy ↦ by
      have hd := hF_diff hG₂_c hI₂_p hG₂_ge hxy.le
      have hp : 0 < (c₂ / I₂) * (y - x) := mul_pos (div_pos hc₂_p hI₂_p) (sub_pos.mpr hxy)
      dsimp only [F₂]; linarith
    have hF₁_a : F₁ a = 0 := by dsimp only [F₁]; rw [intervalIntegral.integral_same, zero_div]
    have hF₂_a : F₂ a = 0 := by dsimp only [F₂]; rw [intervalIntegral.integral_same, zero_div]
    have hF₁_b : F₁ b = 1 := div_self hI₁_p.ne'
    have hF₂_b : F₂ b = 1 := div_self hI₂_p.ne'
    have hF₁_c : Continuous F₁ :=
      continuous_iff_continuousAt.mpr fun x ↦ (hF₁_sd x).hasDerivAt.continuousAt
    have hF₂_c : Continuous F₂ :=
      continuous_iff_continuousAt.mpr fun y ↦ (hF₂_sd y).hasDerivAt.continuousAt
    have hsurj_aux : ∀ {F G : ℝ → ℝ} {c I : ℝ},
        (∀ x, F x = (∫ t in a..x, G t) / I) → Continuous F → F a = 0 →
          0 < c → 0 < I → Continuous G → (∀ x, c ≤ G x) → Function.Surjective F := by
      intro F G c I hFdef hFc hFa hcp hIp hGc hGge p
      set R_hi : ℝ := a + max 0 p * (I / c)
      set R_lo : ℝ := a - max 0 (-p) * (I / c)
      have hlo_a : R_lo ≤ a := by
        dsimp only [R_lo]; linarith [mul_nonneg (le_max_left 0 (-p)) (div_pos hIp hcp).le]
      have ha_hi : a ≤ R_hi := by
        dsimp only [R_hi]; linarith [mul_nonneg (le_max_left 0 p) (div_pos hIp hcp).le]
      have h1 := hF_diff hGc hIp hGge hlo_a
      have h2 := hF_diff hGc hIp hGge ha_hi
      rw [← hFdef a, ← hFdef R_lo, hFa] at h1
      rw [← hFdef a, ← hFdef R_hi, hFa] at h2
      have he1 : (c / I) * (a - R_lo) = max 0 (-p) := by
        dsimp only [R_lo]; field_simp [hcp.ne', hIp.ne']; ring
      have he2 : (c / I) * (R_hi - a) = max 0 p := by
        dsimp only [R_hi]; field_simp [hcp.ne', hIp.ne']; ring
      rw [he1] at h1; rw [he2] at h2
      have hp_mem : p ∈ Set.Icc (F R_lo) (F R_hi) :=
        ⟨by linarith [le_max_right 0 (-p)], by linarith [le_max_right 0 p]⟩
      obtain ⟨x, -, hFx⟩ := intermediate_value_Icc (hlo_a.trans ha_hi) hFc.continuousOn hp_mem
      exact ⟨x, hFx⟩
    have hF₁_surj := hsurj_aux (fun _ ↦ rfl) hF₁_c hF₁_a hc₁_p hI₁_p hG₁_c hG₁_ge
    have hF₂_surj := hsurj_aux (fun _ ↦ rfl) hF₂_c hF₂_a hc₂_p hI₂_p hG₂_c hG₂_ge
    let e₁ : ℝ ≃o ℝ := (StrictMono.orderIsoOfSurjective F₁ hF₁_mono hF₁_surj).symm
    let e₂ : ℝ ≃o ℝ := (StrictMono.orderIsoOfSurjective F₂ hF₂_mono hF₂_surj).symm
    have he₁_c : Continuous e₁ := e₁.toHomeomorph.continuous
    have he₂_c : Continuous e₂ := e₂.toHomeomorph.continuous
    have he₁_r : ∀ p : ℝ, F₁ (e₁ p) = p :=
      (StrictMono.orderIsoOfSurjective F₁ hF₁_mono hF₁_surj).apply_symm_apply
    have he₂_r : ∀ p : ℝ, F₂ (e₂ p) = p :=
      (StrictMono.orderIsoOfSurjective F₂ hF₂_mono hF₂_surj).apply_symm_apply
    have he₁_l : ∀ x : ℝ, e₁ (F₁ x) = x :=
      (StrictMono.orderIsoOfSurjective F₁ hF₁_mono hF₁_surj).symm_apply_apply
    have he₂_l : ∀ y : ℝ, e₂ (F₂ y) = y :=
      (StrictMono.orderIsoOfSurjective F₂ hF₂_mono hF₂_surj).symm_apply_apply
    have he₁_0 : e₁ 0 = a := by rw [← hF₁_a, he₁_l]
    have he₁_1 : e₁ 1 = b := by rw [← hF₁_b, he₁_l]
    have he₂_0 : e₂ 0 = a := by rw [← hF₂_a, he₂_l]
    have he₂_1 : e₂ 1 = b := by rw [← hF₂_b, he₂_l]
    have he₁_d : ∀ p : ℝ, HasDerivAt e₁ (I₁ / G₁ (e₁ p)) p := fun p ↦ by
      have hp : 0 < G₁ (e₁ p) := lt_of_lt_of_le hc₁_p (hG₁_ge _)
      have hinv := (HasStrictDerivAt.of_local_left_inverse he₁_c.continuousAt
        (hF₁_sd (e₁ p)) (div_pos hp hI₁_p).ne' (Eventually.of_forall he₁_r)).hasDerivAt
      rwa [inv_div] at hinv
    have he₂_d : ∀ p : ℝ, HasDerivAt e₂ (I₂ / G₂ (e₂ p)) p := fun p ↦ by
      have hp : 0 < G₂ (e₂ p) := lt_of_lt_of_le hc₂_p (hG₂_ge _)
      have hinv := (HasStrictDerivAt.of_local_left_inverse he₂_c.continuousAt
        (hF₂_sd (e₂ p)) (div_pos hp hI₂_p).ne' (Eventually.of_forall he₂_r)).hasDerivAt
      rwa [inv_div] at hinv
    let φ : ℝ → ℝ := fun p ↦ (e₁ p + e₂ p) / 2
    let φ' : ℝ → ℝ := fun p ↦ (I₁ / G₁ (e₁ p) + I₂ / G₂ (e₂ p)) / 2
    have hφ_d : ∀ p : ℝ, HasDerivAt φ (φ' p) p := fun p ↦
      ((he₁_d p).add (he₂_d p)).div_const 2
    have hφ'_c : Continuous φ' :=
      ((continuous_const.div (hG₁_c.comp he₁_c)
          fun p ↦ (lt_of_lt_of_le hc₁_p (hG₁_ge (e₁ p))).ne').add
        (continuous_const.div (hG₂_c.comp he₂_c)
          fun p ↦ (lt_of_lt_of_le hc₂_p (hG₂_ge (e₂ p))).ne')).div_const 2
    have hφ0 : φ 0 = a := by dsimp only [φ]; rw [he₁_0, he₂_0]; ring
    have hφ1 : φ 1 = b := by dsimp only [φ]; rw [he₁_1, he₂_1]; ring
    have hsub := intervalIntegral.integral_comp_mul_deriv
      (a := 0) (b := 1) (fun p _ ↦ hφ_d p) hφ'_c.continuousOn hh_c
    rw [hφ0, hφ1] at hsub
    rw [← hI₁_eq, ← hI₂_eq, ← hsub]
    have hpt : ∀ p ∈ Set.Icc (0 : ℝ) 1, Real.sqrt (I₁ * I₂) ≤ (h ∘ φ) p * φ' p := by
      intro p hp
      have hm1 : e₁ p ∈ Set.Icc a b := by
        rw [← he₁_0, ← he₁_1]; exact ⟨e₁.monotone hp.1, e₁.monotone hp.2⟩
      have hm2 : e₂ p ∈ Set.Icc a b := by
        rw [← he₂_0, ← he₂_1]; exact ⟨e₂.monotone hp.1, e₂.monotone hp.2⟩
      have hG1 : G₁ (e₁ p) = g₁ (e₁ p) := congrArg g₁ (clamp_eq_bigs hm1)
      have hG2 : G₂ (e₂ p) = g₂ (e₂ p) := congrArg g₂ (clamp_eq_bigs hm2)
      have hp1 : 0 < g₁ (e₁ p) := hg₁_p (e₁ p) hm1
      have hp2 : 0 < g₂ (e₂ p) := hg₂_p (e₂ p) hm2
      have hd1 : 0 < I₁ / g₁ (e₁ p) := div_pos hI₁_p hp1
      have hd2 : 0 < I₂ / g₂ (e₂ p) := div_pos hI₂_p hp2
      have ham : Real.sqrt ((I₁ / g₁ (e₁ p)) * (I₂ / g₂ (e₂ p))) ≤ φ' p := by
        dsimp only [φ']; rw [hG1, hG2]
        have hsq : (Real.sqrt ((I₁ / g₁ (e₁ p)) * (I₂ / g₂ (e₂ p)))) ^ 2 ≤
            ((I₁ / g₁ (e₁ p) + I₂ / g₂ (e₂ p)) / 2) ^ 2 := by
          rw [Real.sq_sqrt (mul_pos hd1 hd2).le]
          have hd : 0 ≤ (I₁ / g₁ (e₁ p) - I₂ / g₂ (e₂ p)) ^ 2 := sq_nonneg _
          have hexp : ((I₁ / g₁ (e₁ p) + I₂ / g₂ (e₂ p)) / 2) ^ 2 -
              (I₁ / g₁ (e₁ p)) * (I₂ / g₂ (e₂ p)) =
              (I₁ / g₁ (e₁ p) - I₂ / g₂ (e₂ p)) ^ 2 / 4 := by ring
          linarith
        exact abs_le_of_sq_le_sq' hsq (by positivity) |>.2
      have hmp_p := hmid (e₁ p) hm1 (e₂ p) hm2
      have hid : Real.sqrt (g₁ (e₁ p) * g₂ (e₂ p)) *
          Real.sqrt ((I₁ / g₁ (e₁ p)) * (I₂ / g₂ (e₂ p))) = Real.sqrt (I₁ * I₂) := by
        rw [← Real.sqrt_mul (mul_pos hp1 hp2).le]
        congr 1; field_simp [hp1.ne', hp2.ne']
      calc Real.sqrt (I₁ * I₂)
          = Real.sqrt (g₁ (e₁ p) * g₂ (e₂ p)) *
              Real.sqrt ((I₁ / g₁ (e₁ p)) * (I₂ / g₂ (e₂ p))) := hid.symm
        _ ≤ (h ∘ φ) p * φ' p :=
            mul_le_mul hmp_p ham (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans hmp_p)
    have hmono := intervalIntegral.integral_mono_on zero_le_one
      ((continuous_const : Continuous fun _ : ℝ ↦
        Real.sqrt (I₁ * I₂)).intervalIntegrable (μ := volume) 0 1)
      (((hh_c.comp ((he₁_c.add he₂_c).div_const 2)).mul hφ'_c).intervalIntegrable 0 1) hpt
    rwa [intervalIntegral.integral_const, sub_zero, one_smul] at hmono

private lemma cubeIterIntegral_pos_bigs {a b : ℝ} (hlt : a < b) (D : ℕ) :
    ∀ {f : (Fin D → ℝ) → ℝ}, Continuous f →
      (∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → 0 < f x) →
      0 < cubeIterIntegral D a b f := by
  induction D with
  | zero => intro _ _ hp; exact hp Fin.elim0 (fun i ↦ Fin.elim0 i)
  | succ n ih =>
    intro f hf hp
    dsimp only [cubeIterIntegral]
    let G : ℝ → ℝ := fun x₀ ↦ cubeIterIntegral n a b (fun xs ↦ f (Fin.cons x₀ xs))
    have hGc : Continuous G :=
      cont_cubeIterIntegral_param_bigs n a b (hf.comp (cont_finCons_prod_bigs n))
    have hGp : ∀ x₀ ∈ Set.Icc a b, 0 < G x₀ := fun x₀ hx₀ ↦
      ih (hf.comp (cont_finCons_const_bigs n x₀))
        (fun xs hxs ↦ hp (Fin.cons x₀ xs) (fun i ↦ Fin.cases hx₀ hxs i))
    obtain ⟨x_m, hxm_in, hxm⟩ :=
      isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hlt.le) hGc.continuousOn
    have hlo := intervalIntegral.integral_mono_on hlt.le
      ((continuous_const : Continuous fun _ : ℝ ↦
        G x_m).intervalIntegrable (μ := volume) a b)
      (hGc.intervalIntegrable a b) (fun t ht ↦ hxm ht)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hlo
    linarith [mul_pos (sub_pos.mpr hlt) (hGp x_m hxm_in)]

private lemma prekopa_leindler_cube_bigs {a b : ℝ} (hlt : a < b) (D : ℕ) :
    ∀ {g₁ g₂ h : (Fin D → ℝ) → ℝ},
      Continuous g₁ → Continuous g₂ → Continuous h →
      (∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → 0 < g₁ x) →
      (∀ y : Fin D → ℝ, (∀ i, y i ∈ Set.Icc a b) → 0 < g₂ y) →
      (∀ x y : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
        Real.sqrt (g₁ x * g₂ y) ≤ h (fun i ↦ (x i + y i) / 2)) →
      Real.sqrt (cubeIterIntegral D a b g₁ * cubeIterIntegral D a b g₂) ≤
        cubeIterIntegral D a b h := by
  induction D with
  | zero =>
    intro _ _ h _ _ _ _ _ hmid
    dsimp only [cubeIterIntegral]
    have hm := hmid Fin.elim0 Fin.elim0 (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i)
    exact hm.trans_eq (congrArg h (funext fun i ↦ Fin.elim0 i))
  | succ n ih =>
    intro g₁ g₂ h hg₁c hg₂c hhc hg₁p hg₂p hmid
    dsimp only [cubeIterIntegral]
    have hcc := cont_finCons_prod_bigs n
    refine prekopa_leindler_1d_bigs hlt.le
      (cont_cubeIterIntegral_param_bigs n a b (hg₁c.comp hcc))
      (cont_cubeIterIntegral_param_bigs n a b (hg₂c.comp hcc))
      (cont_cubeIterIntegral_param_bigs n a b (hhc.comp hcc))
      (fun x₀ hx₀ ↦ cubeIterIntegral_pos_bigs hlt n
        (hg₁c.comp (cont_finCons_const_bigs n x₀))
        (fun xs hxs ↦ hg₁p (Fin.cons x₀ xs) (fun i ↦ Fin.cases hx₀ hxs i)))
      (fun y₀ hy₀ ↦ cubeIterIntegral_pos_bigs hlt n
        (hg₂c.comp (cont_finCons_const_bigs n y₀))
        (fun ys hys ↦ hg₂p (Fin.cons y₀ ys) (fun i ↦ Fin.cases hy₀ hys i)))
      (fun x₀ hx₀ y₀ hy₀ ↦ ?_)
    refine ih
      (hg₁c.comp (cont_finCons_const_bigs n x₀))
      (hg₂c.comp (cont_finCons_const_bigs n y₀))
      (hhc.comp (cont_finCons_const_bigs n ((x₀ + y₀) / 2)))
      (fun xs hxs ↦ hg₁p (Fin.cons x₀ xs) (fun i ↦ Fin.cases hx₀ hxs i))
      (fun ys hys ↦ hg₂p (Fin.cons y₀ ys) (fun i ↦ Fin.cases hy₀ hys i))
      (fun xs ys hxs hys ↦ ?_)
    have hm := hmid (Fin.cons x₀ xs) (Fin.cons y₀ ys)
      (fun i ↦ Fin.cases hx₀ hxs i) (fun i ↦ Fin.cases hy₀ hys i)
    exact hm.trans_eq (congrArg h (funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i))

private lemma cubeIterIntegral_mono_bigs {a b : ℝ} (hab : a ≤ b) (D : ℕ) :
    ∀ {f g : (Fin D → ℝ) → ℝ}, Continuous f → Continuous g →
      (∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → f x ≤ g x) →
      cubeIterIntegral D a b f ≤ cubeIterIntegral D a b g := by
  induction D with
  | zero => intro _ _ _ _ hle; exact hle Fin.elim0 (fun i ↦ Fin.elim0 i)
  | succ n ih =>
    intro f g hf hg hle
    dsimp only [cubeIterIntegral]
    have hcc := cont_finCons_prod_bigs n
    refine intervalIntegral.integral_mono_on hab
      ((cont_cubeIterIntegral_param_bigs n a b (hf.comp hcc)).intervalIntegrable a b)
      ((cont_cubeIterIntegral_param_bigs n a b (hg.comp hcc)).intervalIntegrable a b)
      fun x₀ hx₀ ↦ ih (hf.comp (cont_finCons_const_bigs n x₀))
        (hg.comp (cont_finCons_const_bigs n x₀))
        (fun xs hxs ↦ hle (Fin.cons x₀ xs) (fun i ↦ Fin.cases hx₀ hxs i))

private lemma cubeIterIntegral_add_bigs
    (D : ℕ) (a b : ℝ) {f g : (Fin D → ℝ) → ℝ} (hf : Continuous f) (hg : Continuous g) :
    cubeIterIntegral D a b (fun x ↦ f x + g x) =
      cubeIterIntegral D a b f + cubeIterIntegral D a b g := by
  induction D with
  | zero => rfl
  | succ n ih =>
    dsimp only [cubeIterIntegral]
    have hcc := cont_finCons_prod_bigs n
    have hcongr :
        (fun x₀ ↦ cubeIterIntegral n a b fun xs ↦ f (Fin.cons x₀ xs) + g (Fin.cons x₀ xs)) =
        fun x₀ ↦ cubeIterIntegral n a b (fun xs ↦ f (Fin.cons x₀ xs)) +
          cubeIterIntegral n a b (fun xs ↦ g (Fin.cons x₀ xs)) :=
      funext fun x₀ ↦ ih (hf.comp (cont_finCons_const_bigs n x₀))
        (hg.comp (cont_finCons_const_bigs n x₀))
    rw [hcongr]
    exact intervalIntegral.integral_add
      ((cont_cubeIterIntegral_param_bigs n a b (hf.comp hcc)).intervalIntegrable a b)
      ((cont_cubeIterIntegral_param_bigs n a b (hg.comp hcc)).intervalIntegrable a b)

private lemma cubeBoltzmannExpect_jensen_exp_neg_bigs
    (D : ℕ) {a b : ℝ} (hlt : a < b) {W f : (Fin D → ℝ) → ℝ}
    (hW_c : Continuous W) (hf_c : Continuous f) (θ : ℝ) :
    Real.exp (-(θ * cubeBoltzmannExpect D a b W f)) ≤
      cubeBoltzmannExpect D a b W (fun y ↦ Real.exp (-(θ * f y))) := by
  let w0 : (Fin D → ℝ) → ℝ := fun x ↦ Real.exp (-W x)
  have hw0_c : Continuous w0 := Real.continuous_exp.comp hW_c.neg
  have hZ_p : 0 < cubeIterIntegral D a b w0 :=
    cubeIterIntegral_pos_bigs hlt D hw0_c (fun _ _ ↦ Real.exp_pos _)
  set μ_f : ℝ := cubeBoltzmannExpect D a b W f
  let lin_f : (Fin D → ℝ) → ℝ := fun y ↦ (1 - θ * (f y - μ_f)) * w0 y
  have hlin_c : Continuous lin_f :=
    (continuous_const.sub (continuous_const.mul (hf_c.sub continuous_const))).mul hw0_c
  let g₂ : (Fin D → ℝ) → ℝ := fun y ↦ Real.exp (-(θ * f y)) * w0 y
  have hg₂_c : Continuous g₂ :=
    (Real.continuous_exp.comp (continuous_const.mul hf_c).neg).mul hw0_c
  have hj_pt : ∀ y : Fin D → ℝ, Real.exp (-(θ * μ_f)) * lin_f y ≤ g₂ y := fun y ↦ by
    dsimp only [lin_f, g₂]
    have hmul := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(θ * (f y - μ_f))))
      (Real.exp_pos (-(θ * μ_f))).le
    rw [← Real.exp_add, show -(θ * μ_f) + -(θ * (f y - μ_f)) = -(θ * f y) by ring] at hmul
    exact (by ring : Real.exp (-(θ * μ_f)) * ((1 - θ * (f y - μ_f)) * w0 y) =
      (Real.exp (-(θ * μ_f)) * (-(θ * (f y - μ_f)) + 1)) * w0 y).trans_le
      (mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le)
  have hmj := cubeIterIntegral_mono_bigs hlt.le D
    (f := fun y ↦ Real.exp (-(θ * μ_f)) * lin_f y) (g := g₂)
    (continuous_const.mul hlin_c) hg₂_c (fun y _ ↦ hj_pt y)
  rw [cubeIterIntegral_const_mul_bigs D a b (Real.exp (-(θ * μ_f))) hlin_c] at hmj
  have hm0 : cubeIterIntegral D a b lin_f = cubeIterIntegral D a b w0 := by
    have heq : lin_f = fun y ↦ (1 + θ * μ_f) * w0 y + (-θ) * (f y * w0 y) := by
      funext y; dsimp only [lin_f]; ring
    rw [heq,
      cubeIterIntegral_add_bigs D a b
        (f := fun y ↦ (1 + θ * μ_f) * w0 y) (g := fun y ↦ (-θ) * (f y * w0 y))
        (continuous_const.mul hw0_c) (continuous_const.mul (hf_c.mul hw0_c)),
      cubeIterIntegral_const_mul_bigs D a b (1 + θ * μ_f) hw0_c,
      cubeIterIntegral_const_mul_bigs D a b (-θ) (f := fun y ↦ f y * w0 y) (hf_c.mul hw0_c)]
    have hμ : cubeIterIntegral D a b (fun y ↦ f y * w0 y) =
        μ_f * cubeIterIntegral D a b w0 := (div_mul_cancel₀ _ hZ_p.ne').symm
    rw [hμ]; ring
  rw [hm0] at hmj
  exact (le_div_iff₀ hZ_p).mpr hmj

/-- **BIGS3a (`anisotropic_maurey_cube_mgf`):**
    Zero-PDE anisotropic Barthe–Prékopa–Leindler–Maurey MGF on `[a, b]^D` (`a < b`) under
    `W((x + y) / 2) ≤ (W x + W y) / 2 - (1 / 8) * Q(x - y)` and `|f x - f y| ≤ L_Q * √(Q(x - y))`:
    eliminates the `r ^ 2` scalar-eigenvalue loss by contracting directly against any non-negative
    covariant Hessian quadratic form `Q`. -/
theorem anisotropic_maurey_cube_mgf
    (D : ℕ) {a b L_Q : ℝ} (hlt : a < b) (_hLQ : 0 ≤ L_Q)
    {Q W f : (Fin D → ℝ) → ℝ} (hQ_nn : ∀ v : Fin D → ℝ, 0 ≤ Q v)
    (hW_c : Continuous W) (hf_c : Continuous f)
    (hW_sc : ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      W (fun i ↦ (x i + y i) / 2) ≤ (W x + W y) / 2 - (1 / 8 : ℝ) * Q (x - y))
    (hf_lip : ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |f x - f y| ≤ L_Q * Real.sqrt (Q (x - y)))
    (t : ℝ) :
    cubeBoltzmannExpect D a b W
      (fun x ↦ Real.exp (t * (f x - cubeBoltzmannExpect D a b W f))) ≤
      Real.exp (L_Q ^ 2 * t ^ 2) := by
  let w0 : (Fin D → ℝ) → ℝ := fun x ↦ Real.exp (-W x)
  have hw0_c : Continuous w0 := Real.continuous_exp.comp hW_c.neg
  have hZ_p : 0 < cubeIterIntegral D a b w0 :=
    cubeIterIntegral_pos_bigs hlt D hw0_c (fun _ _ ↦ Real.exp_pos _)
  let g₁ : (Fin D → ℝ) → ℝ := fun x ↦ Real.exp (t * f x) * w0 x
  let g₂ : (Fin D → ℝ) → ℝ := fun y ↦ Real.exp (-(t * f y)) * w0 y
  set C_t : ℝ := Real.exp (L_Q ^ 2 * t ^ 2 / 2)
  let h : (Fin D → ℝ) → ℝ := fun u ↦ C_t * w0 u
  have hg₁_c : Continuous g₁ := (Real.continuous_exp.comp (continuous_const.mul hf_c)).mul hw0_c
  have hg₂_c : Continuous g₂ :=
    (Real.continuous_exp.comp (continuous_const.mul hf_c).neg).mul hw0_c
  have hh_c : Continuous h := continuous_const.mul hw0_c
  have hmid : ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      Real.sqrt (g₁ x * g₂ y) ≤ h (fun i ↦ (x i + y i) / 2) := fun x y hx hy ↦ by
    set r : ℝ := Real.sqrt (Q (x - y))
    have hr_sq : r ^ 2 = Q (x - y) := Real.sq_sqrt (hQ_nn (x - y))
    have hsqrt : Real.sqrt (g₁ x * g₂ y) = Real.exp ((t * (f x - f y) - (W x + W y)) / 2) := by
      have hp : g₁ x * g₂ y = (Real.exp ((t * (f x - f y) - (W x + W y)) / 2)) ^ 2 := by
        dsimp only [g₁, g₂, w0]
        rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1; ring
      rw [hp, Real.sqrt_sq (Real.exp_pos _).le]
    have hlip : t * (f x - f y) ≤ |t| * (L_Q * r) :=
      (le_abs_self _).trans ((abs_mul t _).trans_le
        (mul_le_mul_of_nonneg_left (hf_lip x y hx hy) (abs_nonneg t)))
    have hsc := hW_sc x y hx hy
    rw [← hr_sq] at hsc
    have hquad : (|t| * (L_Q * r)) / 2 - (1 / 8 : ℝ) * r ^ 2 ≤ L_Q ^ 2 * t ^ 2 / 2 := by
      have hsq_nn : 0 ≤ (r - 2 * |t| * L_Q) ^ 2 / 8 := div_nonneg (sq_nonneg _) (by norm_num)
      have hid : (r - 2 * |t| * L_Q) ^ 2 / 8 =
          L_Q ^ 2 * |t| ^ 2 / 2 - ((|t| * (L_Q * r)) / 2 - (1 / 8 : ℝ) * r ^ 2) := by ring
      rw [sq_abs] at hid; linarith
    rw [hsqrt]; dsimp only [h, C_t, w0]; rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hpl := prekopa_leindler_cube_bigs hlt D hg₁_c hg₂_c hh_c
    (fun _ _ ↦ mul_pos (Real.exp_pos _) (Real.exp_pos _))
    (fun _ _ ↦ mul_pos (Real.exp_pos _) (Real.exp_pos _)) hmid
  rw [cubeIterIntegral_const_mul_bigs D a b C_t hw0_c] at hpl
  have hg₁_p := cubeIterIntegral_pos_bigs hlt D hg₁_c
    (fun _ _ ↦ mul_pos (Real.exp_pos _) (Real.exp_pos _))
  have hg₂_p := cubeIterIntegral_pos_bigs hlt D hg₂_c
    (fun _ _ ↦ mul_pos (Real.exp_pos _) (Real.exp_pos _))
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hpl 2
  rw [Real.sq_sqrt (mul_pos hg₁_p hg₂_p).le, mul_pow] at hsq
  have hCt2 : C_t ^ 2 = Real.exp (L_Q ^ 2 * t ^ 2) := by
    dsimp only [C_t]; rw [sq, ← Real.exp_add]; congr 1; ring
  rw [hCt2] at hsq
  have hsym : cubeBoltzmannExpect D a b W (fun x ↦ Real.exp (t * f x)) *
      cubeBoltzmannExpect D a b W (fun y ↦ Real.exp (-(t * f y))) ≤
      Real.exp (L_Q ^ 2 * t ^ 2) := by
    unfold cubeBoltzmannExpect
    rw [div_mul_div_comm, ← sq]
    exact (div_le_iff₀ (sq_pos_of_pos hZ_p)).mpr hsq
  have hjensen := cubeBoltzmannExpect_jensen_exp_neg_bigs D hlt hW_c hf_c t
  set μ_f : ℝ := cubeBoltzmannExpect D a b W f
  have hpull : cubeBoltzmannExpect D a b W (fun x ↦ Real.exp (t * (f x - μ_f))) =
      Real.exp (-(t * μ_f)) * cubeBoltzmannExpect D a b W (fun x ↦ Real.exp (t * f x)) := by
    unfold cubeBoltzmannExpect
    have hpt : (fun x ↦ Real.exp (t * (f x - μ_f)) * w0 x) =
        fun x ↦ Real.exp (-(t * μ_f)) * (Real.exp (t * f x) * w0 x) := by
      funext x; dsimp only [w0]
      rw [← mul_assoc, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [hpt, cubeIterIntegral_const_mul_bigs D a b (Real.exp (-(t * μ_f))) hg₁_c, mul_div_assoc]
  rw [hpull, mul_comm]
  exact (mul_le_mul_of_nonneg_left hjensen (div_nonneg hg₁_p.le hZ_p.le)).trans hsym

/-- **BIGS3b (`anisotropic_selfBounding_cube_subgamma_mgf` — `WAVE10` Theorem A.3.1):**
    Zero-PDE anisotropic self-bounding sub-Gamma MGF on `[a, b]^D` (`a < b`) for quadratic
    non-negative observables `f ≥ 0` whose square-root `u(z) = Real.sqrt (τ₀ ^ 2 + lam₁ * f z)`
    satisfies `|u x - u y| ≤ (lam₁ / 2) * Real.sqrt (Q (x - y))` (`0 ≤ τ₀`, `0 < lam₁`):
    1. **Upper Sub-Gamma Bernstein Tail (`0 ≤ t`, `t * lam₁ < 1`):**
       `E_K[exp(t * (f - μ_f))] ≤ exp(t ^ 2 * (τ₀ ^ 2 + lam₁ * μ_f) / (1 - t * lam₁))`;
    2. **Pole-Free Lower Sub-Gaussian Tail (`0 ≤ s`):**
       `E_K[exp(-s * (f - μ_f))] ≤ exp(s ^ 2 * (τ₀ ^ 2 + lam₁ * μ_f))`. -/
theorem anisotropic_selfBounding_cube_subgamma_mgf
    (D : ℕ) {a b τ₀ lam₁ : ℝ} (hlt : a < b) (_hτ₀ : 0 ≤ τ₀) (hlam₁ : 0 < lam₁)
    {Q W f : (Fin D → ℝ) → ℝ} (hQ_nn : ∀ v : Fin D → ℝ, 0 ≤ Q v)
    (hW_c : Continuous W) (hf_c : Continuous f)
    (hf_nn : ∀ z : Fin D → ℝ, (∀ i, z i ∈ Set.Icc a b) → 0 ≤ f z)
    (hW_sc : ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      W (fun i ↦ (x i + y i) / 2) ≤ (W x + W y) / 2 - (1 / 8 : ℝ) * Q (x - y))
    (hu_lip : ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |Real.sqrt (τ₀ ^ 2 + lam₁ * f x) - Real.sqrt (τ₀ ^ 2 + lam₁ * f y)| ≤
        (lam₁ / 2) * Real.sqrt (Q (x - y))) :
    (∀ {t : ℝ}, 0 ≤ t → t * lam₁ < 1 →
      cubeBoltzmannExpect D a b W
        (fun x ↦ Real.exp (t * (f x - cubeBoltzmannExpect D a b W f))) ≤
        Real.exp (t ^ 2 * (τ₀ ^ 2 + lam₁ * cubeBoltzmannExpect D a b W f) / (1 - t * lam₁))) ∧
    (∀ {s : ℝ}, 0 ≤ s →
      cubeBoltzmannExpect D a b W
        (fun x ↦ Real.exp ((-s) * (f x - cubeBoltzmannExpect D a b W f))) ≤
        Real.exp (s ^ 2 * (τ₀ ^ 2 + lam₁ * cubeBoltzmannExpect D a b W f))) := by
  let w0 : (Fin D → ℝ) → ℝ := fun x ↦ Real.exp (-W x)
  have hw0_c : Continuous w0 := Real.continuous_exp.comp hW_c.neg
  have hZ_p : 0 < cubeIterIntegral D a b w0 :=
    cubeIterIntegral_pos_bigs hlt D hw0_c (fun _ _ ↦ Real.exp_pos _)
  set μ_f : ℝ := cubeBoltzmannExpect D a b W f
  refine ⟨fun {t} ht0 ht_pole ↦ ?_, fun {s} hs0 ↦ ?_⟩
  · -- Part 1: Upper Sub-Gamma Bernstein Tail (`0 ≤ t`, `t * lam₁ < 1`)
    have h1m : 0 < 1 - t * lam₁ := sub_pos.mpr ht_pole
    set t_til : ℝ := t / (1 - t * lam₁)
    let g₁ : (Fin D → ℝ) → ℝ := fun x ↦ Real.exp (t * f x) * w0 x
    let g₂ : (Fin D → ℝ) → ℝ := fun y ↦ Real.exp (-(t_til * f y)) * w0 y
    set C_u : ℝ := Real.exp (t ^ 2 * τ₀ ^ 2 / (2 * (1 - t * lam₁)))
    let h : (Fin D → ℝ) → ℝ := fun z ↦ C_u * w0 z
    have hg₁_c : Continuous g₁ := (Real.continuous_exp.comp (continuous_const.mul hf_c)).mul hw0_c
    have hg₂_c : Continuous g₂ :=
      (Real.continuous_exp.comp (continuous_const.mul hf_c).neg).mul hw0_c
    have hh_c : Continuous h := continuous_const.mul hw0_c
    have hmid : ∀ x y : Fin D → ℝ,
        (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
        Real.sqrt (g₁ x * g₂ y) ≤ h (fun i ↦ (x i + y i) / 2) := fun x y hx hy ↦ by
      set r : ℝ := Real.sqrt (Q (x - y))
      have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
      have hr_sq : r ^ 2 = Q (x - y) := Real.sq_sqrt (hQ_nn (x - y))
      set ux : ℝ := Real.sqrt (τ₀ ^ 2 + lam₁ * f x)
      set uy : ℝ := Real.sqrt (τ₀ ^ 2 + lam₁ * f y)
      have hux_nn : 0 ≤ ux := Real.sqrt_nonneg _
      have huy_nn : 0 ≤ uy := Real.sqrt_nonneg _
      have hux_sq : ux ^ 2 = τ₀ ^ 2 + lam₁ * f x :=
        Real.sq_sqrt (add_nonneg (sq_nonneg _) (mul_nonneg hlam₁.le (hf_nn x hx)))
      have huy_sq : uy ^ 2 = τ₀ ^ 2 + lam₁ * f y :=
        Real.sq_sqrt (add_nonneg (sq_nonneg _) (mul_nonneg hlam₁.le (hf_nn y hy)))
      have hulip := le_of_abs_le (hu_lip x y hx hy)
      have hux_le : ux ≤ uy + (lam₁ / 2) * r := by linarith
      have hsq_u : ux ^ 2 ≤ (uy + (lam₁ / 2) * r) ^ 2 :=
        pow_le_pow_left₀ hux_nn hux_le 2
      have hdiff_f : f x - f y ≤ uy * r + (lam₁ / 4) * r ^ 2 := by
        have hm : lam₁ * (f x - f y) ≤ lam₁ * (uy * r + (lam₁ / 4) * r ^ 2) := by
          linarith [hsq_u, hux_sq, huy_sq]
        exact le_of_mul_le_mul_left hm hlam₁
      have hsqrt : Real.sqrt (g₁ x * g₂ y) =
          Real.exp ((t * f x - t_til * f y - (W x + W y)) / 2) := by
        have hp : g₁ x * g₂ y = (Real.exp ((t * f x - t_til * f y - (W x + W y)) / 2)) ^ 2 := by
          dsimp only [g₁, g₂, w0]
          rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          congr 1; ring
        rw [hp, Real.sqrt_sq (Real.exp_pos _).le]
      have hsc := hW_sc x y hx hy
      rw [← hr_sq] at hsc
      have htf : t * f x - t_til * f y =
          t * (f x - f y) - (t ^ 2 * lam₁ / (1 - t * lam₁)) * f y := by
        dsimp only [t_til]; field_simp [h1m.ne']; ring
      have hstep1 : (t * f x - t_til * f y) / 2 - (1 / 8 : ℝ) * r ^ 2 ≤
          ((t / 2) * uy * r - ((1 - t * lam₁) / 8) * r ^ 2) -
            (t ^ 2 * lam₁ / (2 * (1 - t * lam₁))) * f y := by
        have htm := mul_le_mul_of_nonneg_left hdiff_f ht0
        have hid1 : (t * (uy * r + (lam₁ / 4) * r ^ 2) -
              (t ^ 2 * lam₁ / (1 - t * lam₁)) * f y) / 2 - (1 / 8 : ℝ) * r ^ 2 =
            ((t / 2) * uy * r - ((1 - t * lam₁) / 8) * r ^ 2) -
              (t ^ 2 * lam₁ / (2 * (1 - t * lam₁))) * f y := by
          field_simp [h1m.ne']; ring
        rw [htf, ← hid1]; linarith
      have hstep2 : (t / 2) * uy * r - ((1 - t * lam₁) / 8) * r ^ 2 ≤
          t ^ 2 * uy ^ 2 / (2 * (1 - t * lam₁)) := by
        have hsq_q : 0 ≤ ((1 - t * lam₁) * r - 2 * t * uy) ^ 2 / (8 * (1 - t * lam₁)) :=
          div_nonneg (sq_nonneg _) (by positivity)
        have hid : ((1 - t * lam₁) * r - 2 * t * uy) ^ 2 / (8 * (1 - t * lam₁)) =
            t ^ 2 * uy ^ 2 / (2 * (1 - t * lam₁)) -
              ((t / 2) * uy * r - ((1 - t * lam₁) / 8) * r ^ 2) := by
          field_simp [h1m.ne']; ring
        linarith
      have hcancel : t ^ 2 * uy ^ 2 / (2 * (1 - t * lam₁)) -
          (t ^ 2 * lam₁ / (2 * (1 - t * lam₁))) * f y = t ^ 2 * τ₀ ^ 2 / (2 * (1 - t * lam₁)) := by
        rw [huy_sq]; field_simp [h1m.ne']; ring
      rw [hsqrt]; dsimp only [h, C_u, w0]; rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have hpl := prekopa_leindler_cube_bigs hlt D hg₁_c hg₂_c hh_c
      (fun _ _ ↦ mul_pos (Real.exp_pos _) (Real.exp_pos _))
      (fun _ _ ↦ mul_pos (Real.exp_pos _) (Real.exp_pos _)) hmid
    rw [cubeIterIntegral_const_mul_bigs D a b C_u hw0_c] at hpl
    have hg₁_p := cubeIterIntegral_pos_bigs hlt D hg₁_c
      (fun _ _ ↦ mul_pos (Real.exp_pos _) (Real.exp_pos _))
    have hg₂_p := cubeIterIntegral_pos_bigs hlt D hg₂_c
      (fun _ _ ↦ mul_pos (Real.exp_pos _) (Real.exp_pos _))
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hpl 2
    rw [Real.sq_sqrt (mul_pos hg₁_p hg₂_p).le, mul_pow] at hsq
    have hCu2 : C_u ^ 2 = Real.exp (t ^ 2 * τ₀ ^ 2 / (1 - t * lam₁)) := by
      dsimp only [C_u]; rw [sq, ← Real.exp_add]; congr 1; field_simp [h1m.ne']; ring
    rw [hCu2] at hsq
    have hprod_le : cubeBoltzmannExpect D a b W (fun x ↦ Real.exp (t * f x)) *
        cubeBoltzmannExpect D a b W (fun y ↦ Real.exp (-(t_til * f y))) ≤
        Real.exp (t ^ 2 * τ₀ ^ 2 / (1 - t * lam₁)) := by
      unfold cubeBoltzmannExpect
      rw [div_mul_div_comm, ← sq]
      exact (div_le_iff₀ (sq_pos_of_pos hZ_p)).mpr hsq
    have hjensen : Real.exp (-(t_til * μ_f)) ≤
        cubeBoltzmannExpect D a b W (fun y ↦ Real.exp (-(t_til * f y))) :=
      cubeBoltzmannExpect_jensen_exp_neg_bigs D hlt hW_c hf_c t_til
    have hexp_nn : 0 ≤ cubeBoltzmannExpect D a b W (fun x ↦ Real.exp (t * f x)) :=
      div_nonneg hg₁_p.le hZ_p.le
    have hm2 : cubeBoltzmannExpect D a b W (fun x ↦ Real.exp (t * f x)) *
        Real.exp (-(t_til * μ_f)) ≤ Real.exp (t ^ 2 * τ₀ ^ 2 / (1 - t * lam₁)) :=
      (mul_le_mul_of_nonneg_left hjensen hexp_nn).trans hprod_le
    have hm3 := mul_le_mul_of_nonneg_left hm2 (Real.exp_pos (t_til * μ_f - t * μ_f)).le
    have hlhs : Real.exp (t_til * μ_f - t * μ_f) *
        (cubeBoltzmannExpect D a b W (fun x ↦ Real.exp (t * f x)) * Real.exp (-(t_til * μ_f))) =
        cubeBoltzmannExpect D a b W (fun x ↦ Real.exp (t * (f x - μ_f))) := by
      unfold cubeBoltzmannExpect
      have hpt : (fun x ↦ Real.exp (t * (f x - μ_f)) * w0 x) =
          fun x ↦ Real.exp (-(t * μ_f)) * (Real.exp (t * f x) * w0 x) := by
        funext x; dsimp only [w0]
        rw [← mul_assoc, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      rw [hpt, cubeIterIntegral_const_mul_bigs D a b (Real.exp (-(t * μ_f))) hg₁_c, mul_div_assoc]
      have hexp_c : Real.exp (t_til * μ_f - t * μ_f) * Real.exp (-(t_til * μ_f)) =
          Real.exp (-(t * μ_f)) := by
        rw [← Real.exp_add]; congr 1; ring
      linear_combination (cubeIterIntegral D a b g₁ / cubeIterIntegral D a b w0) * hexp_c
    have hrhs : Real.exp (t_til * μ_f - t * μ_f) * Real.exp (t ^ 2 * τ₀ ^ 2 / (1 - t * lam₁)) =
        Real.exp (t ^ 2 * (τ₀ ^ 2 + lam₁ * μ_f) / (1 - t * lam₁)) := by
      rw [← Real.exp_add]; congr 1
      dsimp only [t_til]; field_simp [h1m.ne']; ring
    rwa [hlhs, hrhs] at hm3
  · -- Part 2: Pole-Free Lower Sub-Gaussian Tail (`0 ≤ s`)
    set θ_l : ℝ := -(s - s ^ 2 * lam₁)
    let g₁ : (Fin D → ℝ) → ℝ := fun x ↦ Real.exp ((-s) * f x) * w0 x
    let g₂ : (Fin D → ℝ) → ℝ := fun y ↦ Real.exp (-(θ_l * f y)) * w0 y
    set C_l : ℝ := Real.exp (s ^ 2 * τ₀ ^ 2 / 2)
    let h : (Fin D → ℝ) → ℝ := fun z ↦ C_l * w0 z
    have hg₁_c : Continuous g₁ := (Real.continuous_exp.comp (continuous_const.mul hf_c)).mul hw0_c
    have hg₂_c : Continuous g₂ :=
      (Real.continuous_exp.comp (continuous_const.mul hf_c).neg).mul hw0_c
    have hh_c : Continuous h := continuous_const.mul hw0_c
    have hmid : ∀ x y : Fin D → ℝ,
        (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
        Real.sqrt (g₁ x * g₂ y) ≤ h (fun i ↦ (x i + y i) / 2) := fun x y hx hy ↦ by
      set r : ℝ := Real.sqrt (Q (x - y))
      have hr_sq : r ^ 2 = Q (x - y) := Real.sq_sqrt (hQ_nn (x - y))
      set ux : ℝ := Real.sqrt (τ₀ ^ 2 + lam₁ * f x)
      set uy : ℝ := Real.sqrt (τ₀ ^ 2 + lam₁ * f y)
      have huy_nn : 0 ≤ uy := Real.sqrt_nonneg _
      have hux_sq : ux ^ 2 = τ₀ ^ 2 + lam₁ * f x :=
        Real.sq_sqrt (add_nonneg (sq_nonneg _) (mul_nonneg hlam₁.le (hf_nn x hx)))
      have huy_sq : uy ^ 2 = τ₀ ^ 2 + lam₁ * f y :=
        Real.sq_sqrt (add_nonneg (sq_nonneg _) (mul_nonneg hlam₁.le (hf_nn y hy)))
      have hulip : uy - ux ≤ (lam₁ / 2) * r := by
        have hl := hu_lip x y hx hy
        rw [abs_sub_comm] at hl
        exact le_of_abs_le hl
      have hdiff_f : f y - f x ≤ uy * r := by
        have hsq_d : 0 ≤ (uy - ux) ^ 2 := sq_nonneg _
        have hid_u : uy ^ 2 - ux ^ 2 = 2 * uy * (uy - ux) - (uy - ux) ^ 2 := by ring
        have hmul_u : 2 * uy * (uy - ux) ≤ 2 * uy * ((lam₁ / 2) * r) :=
          mul_le_mul_of_nonneg_left hulip (by positivity)
        have hm : lam₁ * (f y - f x) ≤ lam₁ * (uy * r) := by
          linarith [hux_sq, huy_sq, hid_u, hsq_d, hmul_u]
        exact le_of_mul_le_mul_left hm hlam₁
      have hsqrt : Real.sqrt (g₁ x * g₂ y) =
          Real.exp (((-s) * f x - θ_l * f y - (W x + W y)) / 2) := by
        have hp : g₁ x * g₂ y =
            (Real.exp (((-s) * f x - θ_l * f y - (W x + W y)) / 2)) ^ 2 := by
          dsimp only [g₁, g₂, w0]
          rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          congr 1; ring
        rw [hp, Real.sqrt_sq (Real.exp_pos _).le]
      have hsc := hW_sc x y hx hy
      rw [← hr_sq] at hsc
      have hsf : (-s) * f x - θ_l * f y = s * (f y - f x) - s ^ 2 * lam₁ * f y := by
        dsimp only [θ_l]; ring
      have hstep1 : ((-s) * f x - θ_l * f y) / 2 - (1 / 8 : ℝ) * r ^ 2 ≤
          ((s / 2) * uy * r - (1 / 8 : ℝ) * r ^ 2) - (s ^ 2 * lam₁ / 2) * f y := by
        have hsm := mul_le_mul_of_nonneg_left hdiff_f hs0
        rw [hsf]; linarith
      have hstep2 : (s / 2) * uy * r - (1 / 8 : ℝ) * r ^ 2 ≤ s ^ 2 * uy ^ 2 / 2 := by
        have hsq_q : 0 ≤ (r - 2 * s * uy) ^ 2 / 8 := div_nonneg (sq_nonneg _) (by norm_num)
        have hid : (r - 2 * s * uy) ^ 2 / 8 =
            s ^ 2 * uy ^ 2 / 2 - ((s / 2) * uy * r - (1 / 8 : ℝ) * r ^ 2) := by ring
        linarith
      have hcancel : s ^ 2 * uy ^ 2 / 2 - (s ^ 2 * lam₁ / 2) * f y = s ^ 2 * τ₀ ^ 2 / 2 := by
        rw [huy_sq]; ring
      rw [hsqrt]; dsimp only [h, C_l, w0]; rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have hpl := prekopa_leindler_cube_bigs hlt D hg₁_c hg₂_c hh_c
      (fun _ _ ↦ mul_pos (Real.exp_pos _) (Real.exp_pos _))
      (fun _ _ ↦ mul_pos (Real.exp_pos _) (Real.exp_pos _)) hmid
    rw [cubeIterIntegral_const_mul_bigs D a b C_l hw0_c] at hpl
    have hg₁_p := cubeIterIntegral_pos_bigs hlt D hg₁_c
      (fun _ _ ↦ mul_pos (Real.exp_pos _) (Real.exp_pos _))
    have hg₂_p := cubeIterIntegral_pos_bigs hlt D hg₂_c
      (fun _ _ ↦ mul_pos (Real.exp_pos _) (Real.exp_pos _))
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hpl 2
    rw [Real.sq_sqrt (mul_pos hg₁_p hg₂_p).le, mul_pow] at hsq
    have hCl2 : C_l ^ 2 = Real.exp (s ^ 2 * τ₀ ^ 2) := by
      dsimp only [C_l]; rw [sq, ← Real.exp_add]; congr 1; ring
    rw [hCl2] at hsq
    have hprod_le : cubeBoltzmannExpect D a b W (fun x ↦ Real.exp ((-s) * f x)) *
        cubeBoltzmannExpect D a b W (fun y ↦ Real.exp (-(θ_l * f y))) ≤
        Real.exp (s ^ 2 * τ₀ ^ 2) := by
      unfold cubeBoltzmannExpect
      rw [div_mul_div_comm, ← sq]
      exact (div_le_iff₀ (sq_pos_of_pos hZ_p)).mpr hsq
    have hjensen : Real.exp (-(θ_l * μ_f)) ≤
        cubeBoltzmannExpect D a b W (fun y ↦ Real.exp (-(θ_l * f y))) :=
      cubeBoltzmannExpect_jensen_exp_neg_bigs D hlt hW_c hf_c θ_l
    have hexp_nn : 0 ≤ cubeBoltzmannExpect D a b W (fun x ↦ Real.exp ((-s) * f x)) :=
      div_nonneg hg₁_p.le hZ_p.le
    have hm2 : cubeBoltzmannExpect D a b W (fun x ↦ Real.exp ((-s) * f x)) *
        Real.exp (-(θ_l * μ_f)) ≤ Real.exp (s ^ 2 * τ₀ ^ 2) :=
      (mul_le_mul_of_nonneg_left hjensen hexp_nn).trans hprod_le
    have hm3 := mul_le_mul_of_nonneg_left hm2 (Real.exp_pos (θ_l * μ_f + s * μ_f)).le
    have hlhs : Real.exp (θ_l * μ_f + s * μ_f) *
        (cubeBoltzmannExpect D a b W (fun x ↦ Real.exp ((-s) * f x)) *
          Real.exp (-(θ_l * μ_f))) =
        cubeBoltzmannExpect D a b W (fun x ↦ Real.exp ((-s) * (f x - μ_f))) := by
      unfold cubeBoltzmannExpect
      have hpt : (fun x ↦ Real.exp ((-s) * (f x - μ_f)) * w0 x) =
          fun x ↦ Real.exp (s * μ_f) * (Real.exp ((-s) * f x) * w0 x) := by
        funext x; dsimp only [w0]
        rw [← mul_assoc, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      rw [hpt, cubeIterIntegral_const_mul_bigs D a b (Real.exp (s * μ_f)) hg₁_c, mul_div_assoc]
      have hexp_c : Real.exp (θ_l * μ_f + s * μ_f) * Real.exp (-(θ_l * μ_f)) =
          Real.exp (s * μ_f) := by
        rw [← Real.exp_add]; congr 1; ring
      linear_combination (cubeIterIntegral D a b g₁ / cubeIterIntegral D a b w0) * hexp_c
    have hrhs : Real.exp (θ_l * μ_f + s * μ_f) * Real.exp (s ^ 2 * τ₀ ^ 2) =
        Real.exp (s ^ 2 * (τ₀ ^ 2 + lam₁ * μ_f)) := by
      rw [← Real.exp_add]; congr 1
      dsimp only [θ_l]; ring
    rwa [hlhs, hrhs] at hm3

end AnisotropicSelfBoundingCubeSubGamma


/-!
## Section 4 (`BIGS4`): Sub-Threshold Dirichlet Ball Sub-Gamma & Fixed-Octave `UCPC3` Weld
-/

section BallAndPyramidWeld

private lemma pow_le_factorial_mul_exp (k : ℕ) :
    ∀ {y : ℝ}, 0 ≤ y → y ^ k ≤ (k.factorial : ℝ) * Real.exp y := by
  induction k with
  | zero =>
    intro y hy
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul]
    exact Real.one_le_exp hy
  | succ n ih =>
    intro y hy
    let g : ℝ → ℝ := fun x ↦ ((n + 1).factorial : ℝ) * Real.exp x - x ^ (n + 1)
    have hg_cont : Continuous g :=
      (Real.continuous_exp.const_mul _).sub (continuous_id.pow (n + 1))
    have hg_diff : Differentiable ℝ g :=
      (Real.differentiable_exp.const_mul _).sub (differentiable_id.pow (n + 1))
    have hg_mono : MonotoneOn g (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hg_cont.continuousOn
        hg_diff.differentiableOn fun x hx ↦ ?_
      have hx0 : 0 ≤ x := interior_subset hx
      have hd : HasDerivAt g
          (((n + 1).factorial : ℝ) * Real.exp x - ((n + 1 : ℕ) : ℝ) * x ^ n) x := by
        have h1 : HasDerivAt (fun t : ℝ ↦ ((n + 1).factorial : ℝ) * Real.exp t)
            (((n + 1).factorial : ℝ) * Real.exp x) x :=
          (Real.hasDerivAt_exp x).const_mul _
        have h2 : HasDerivAt (fun t : ℝ ↦ t ^ (n + 1)) (((n + 1 : ℕ) : ℝ) * x ^ n) x := by
          simpa using hasDerivAt_pow (n + 1) x
        exact h1.sub h2
      rw [hd.deriv]
      have hfac : ((n + 1).factorial : ℝ) = ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      have hstep := mul_le_mul_of_nonneg_left (ih hx0)
        (by positivity : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ))
      rw [hfac, mul_assoc]
      linarith
    have h0_le := hg_mono (Set.mem_Ici.mpr le_rfl) hy hy
    dsimp only [g] at h0_le
    rw [Real.exp_zero, mul_one, zero_pow (Nat.succ_ne_zero n), sub_zero] at h0_le
    linarith

private lemma continuous_trajLevelConfig_pair_bigs (G : Type*) [TopologicalSpace G]
    {Nc : Fin 4 → ℕ} {r : ℕ} :
    ∀ (k : ℕ) (hk : k ≤ r),
      Continuous (fun p : (Link4D Nc → G) × (TrajLink4D Nc r → G) ↦
        trajLevelConfig p.1 p.2 k hk) := by
  intro k
  induction k with
  | zero =>
    intro _
    exact continuous_fst
  | succ j _ =>
    intro hj
    exact continuous_pi fun e ↦
      (continuous_apply (⟨⟨j, Nat.lt_of_succ_le hj⟩, e⟩ : TrajLink4D Nc r)).comp continuous_snd

private lemma continuous_iterTrajBoltzmann_pair_bigs
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) :
    Continuous (fun p : (Link4D Nc → G) × (TrajLink4D Nc r → G) ↦
      iterTrajBoltzmann G s aSeq β₀ Nc r p.1 p.2) := by
  unfold iterTrajBoltzmann trajTopConfig
  refine ((continuous_wilsonBoltzmann4D G hs β₀).comp
    (continuous_trajLevelConfig_pair_bigs G r le_rfl)).mul ?_
  refine continuous_finsetProd Finset.univ fun j _ ↦ ?_
  exact (CovariantStapledBlockGauge4D.continuous_stapledBlockKer G
    (Nf := scaleBox4D (j.1 + 1) Nc) (Nc := scaleBox4D j.1 Nc) hs (aSeq j.1)).comp
      ((continuous_trajLevelConfig_pair_bigs G (j.1 + 1) j.isLt).prodMk
        (continuous_trajLevelConfig_pair_bigs G j.1 j.isLt.le))

private lemma continuous_uncurry_comp₂_bigs {X Y Z W : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace W]
    {B : Z → W} {g : X × Y → Z} (hB : Continuous B) (hg : Continuous g) :
    Continuous (Function.uncurry fun (x : X) (y : Y) ↦ B (g (x, y))) :=
  hB.comp hg

private lemma continuous_pyrCondExpect_pair_bigs
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (M r R : ℕ) [NeZero M] (z : Site4D (cube4 M))
    {F : (Link4D (scaleBox4D r (cube4 M)) → G) → ℝ} (hF : Continuous F) :
    Continuous (fun p : (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) r → G) ↦
      pyrCondExpect G s aSeq β₀ M r R z F p.1 p.2) := by
  have _hprob : IsProbabilityMeasure (pyrLinkHaar G M r R z) := by
    unfold pyrLinkHaar; infer_instance
  have hpatch : Continuous
      (fun q : ((Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) r → G)) ×
          (Subtype (pyrLinkPred M r R z) → G) ↦
        (q.1.1, patchPyrTraj M r R z q.2 q.1.2)) :=
    (continuous_fst.comp continuous_fst).prodMk
      ((continuous_patchPyrTraj_pair G M r R z).comp
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
  have hB := continuous_uncurry_comp₂_bigs
    (continuous_iterTrajBoltzmann_pair_bigs G hs aSeq β₀ (cube4 M) r) hpatch
  have hF_q := continuous_uncurry_comp₂_bigs
    (hF.comp (continuous_trajLevelConfig_pair_bigs G r le_rfl)) hpatch
  have hpart_s := continuous_parametric_integral_of_continuous
    (μ := pyrLinkHaar G M r R z)
    (f := fun (p : (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) r → G))
        (u_in : Subtype (pyrLinkPred M r R z) → G) ↦
      iterTrajBoltzmann G s aSeq β₀ (cube4 M) r p.1 (patchPyrTraj M r R z u_in p.2))
    hB isCompact_univ
  simp only [Measure.restrict_univ] at hpart_s
  have hnum_s := continuous_parametric_integral_of_continuous
    (μ := pyrLinkHaar G M r R z)
    (f := fun (p : (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) r → G))
        (u_in : Subtype (pyrLinkPred M r R z) → G) ↦
      iterTrajBoltzmann G s aSeq β₀ (cube4 M) r p.1 (patchPyrTraj M r R z u_in p.2) *
        F (trajTopConfig p.1 (patchPyrTraj M r R z u_in p.2)))
    (hB.mul hF_q) isCompact_univ
  simp only [Measure.restrict_univ] at hnum_s
  exact hnum_s.div hpart_s fun p ↦ (pyrCondPartition_pos G hs aSeq β₀ M r R z p.1 p.2).ne'

/-- **BIGS4a (`subThreshold_dirichlet_ball_smallField_subgamma_mgf`):**
    All-20-family sub-threshold Dirichlet ball small-field weld combining:
    1. `SFBL3a` (`0 < killingRatio L / 48` and explicit small-field curved-Haar radius `r_well` on
       `carrierRange L`);
    2. `BIGS1` (`patchBallLinks_gaugeTransform_exterior_and_forest_eq` interior forest gauge fixing
       with Jacobian `1` inside `ballCondExpect G L.carrier.wilsonPlaq β M (2 * r) 0`); and
    3. `BIGS3b` (`anisotropic_selfBounding_cube_subgamma_mgf`, zero outer `C^2` extension) on any
       zero-extension small-field cube pullback (`0 ≤ p_K ≤ 1`) on `[-r_sf, r_sf] ^ D` (`0 < r_sf`),
       bounding the `K_sf`-restricted conditional MGF of `Φ - μ_K` by both the upper sub-Gamma
       Bernstein tail (`0 ≤ t`, `t * lam₁ < 1`) and the pole-free lower sub-Gaussian tail
       (`0 ≤ s`). -/
theorem subThreshold_dirichlet_ball_smallField_subgamma_mgf
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    0 < killingRatio L / 48 ∧
    (∃ r_well : ℝ, 0 < r_well ∧
      r_well ≤ haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      (∀ X : lieTangent (carrierRange L) (isClosed_carrierRange L), frobNorm X.1 ≤ r_well →
        haarExpJacobian X ≤ Real.exp (-(killingRatio L / 48) * frobNorm X.1 ^ 2)) ∧
      ∀ {M r : ℕ} [NeZero M], 2 * (2 * r) + 2 < M →
      ∀ (β : ℝ) (W_ext : Link4D (cube4 M) → G)
        {Φ : (Link4D (cube4 M) → G) → ℝ},
        Continuous Φ →
        (∀ (γ : Site4D (cube4 M) → G) (U : Link4D (cube4 M) → G),
          Φ (gaugeTransform4D γ U) = Φ U) →
        ballCondExpect G L.carrier.wilsonPlaq β M (2 * r) 0 Φ W_ext =
          (∫ u_dyn : {e : Subtype (ballLinkPred M (2 * r) 0) //
                ¬ ballAxis0ForestPred M (2 * r) 0 e.1} → G,
              wilsonBoltzmann4D L.carrier.wilsonPlaq β
                (patchNonForestBallLinks M (2 * r) 0 u_dyn W_ext) *
              Φ (patchNonForestBallLinks M (2 * r) 0 u_dyn W_ext)
              ∂(Measure.pi fun _ ↦ probHaar G)) /
            (∫ u_dyn : {e : Subtype (ballLinkPred M (2 * r) 0) //
                ¬ ballAxis0ForestPred M (2 * r) 0 e.1} → G,
              wilsonBoltzmann4D L.carrier.wilsonPlaq β
                (patchNonForestBallLinks M (2 * r) 0 u_dyn W_ext)
              ∂(Measure.pi fun _ ↦ probHaar G)) ∧
        ∀ (D : ℕ) {r_sf p_K τ₀ lam₁ : ℝ},
          0 < r_sf → 0 ≤ p_K → p_K ≤ 1 → 0 ≤ τ₀ → 0 < lam₁ →
        ∀ {Q W_pot f_pot : (Fin D → ℝ) → ℝ},
          (∀ v : Fin D → ℝ, 0 ≤ Q v) →
          Continuous W_pot → Continuous f_pot →
          (∀ z : Fin D → ℝ, (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) → 0 ≤ f_pot z) →
          (∀ x y : Fin D → ℝ,
            (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) → (∀ i, y i ∈ Set.Icc (-r_sf) r_sf) →
            W_pot (fun i ↦ (x i + y i) / 2) ≤
              (W_pot x + W_pot y) / 2 - (1 / 8 : ℝ) * Q (x - y)) →
          (∀ x y : Fin D → ℝ,
            (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) → (∀ i, y i ∈ Set.Icc (-r_sf) r_sf) →
            |Real.sqrt (τ₀ ^ 2 + lam₁ * f_pot x) - Real.sqrt (τ₀ ^ 2 + lam₁ * f_pot y)| ≤
              (lam₁ / 2) * Real.sqrt (Q (x - y))) →
        ∀ (K_sf : Set (Subtype (ballLinkPred M (2 * r) 0) → G)),
          (∀ θ : ℝ,
            ballCondExpect G L.carrier.wilsonPlaq β M (2 * r) 0
              (fun U ↦ Real.exp (θ * (Φ U - cubeBoltzmannExpect D (-r_sf) r_sf W_pot f_pot)))
              W_ext ≤ 0 ∨
            (∫ u_in : Subtype (ballLinkPred M (2 * r) 0) → G,
                K_sf.indicator (fun u_in ↦
                  wilsonBoltzmann4D L.carrier.wilsonPlaq β
                    (patchBallLinks M (2 * r) 0 u_in W_ext) *
                  Real.exp (θ * (Φ (patchBallLinks M (2 * r) 0 u_in W_ext) -
                    cubeBoltzmannExpect D (-r_sf) r_sf W_pot f_pot))) u_in
                ∂(ballLinkHaar G M (2 * r) 0)) /
              ballCondPartition G L.carrier.wilsonPlaq β M (2 * r) 0 W_ext ≤
            p_K * cubeBoltzmannExpect D (-r_sf) r_sf W_pot
              (fun x ↦ Real.exp (θ * (f_pot x -
                cubeBoltzmannExpect D (-r_sf) r_sf W_pot f_pot)))) →
          (∀ {t : ℝ}, 0 ≤ t → t * lam₁ < 1 →
            (∫ u_in : Subtype (ballLinkPred M (2 * r) 0) → G,
                K_sf.indicator (fun u_in ↦
                  wilsonBoltzmann4D L.carrier.wilsonPlaq β
                    (patchBallLinks M (2 * r) 0 u_in W_ext) *
                  Real.exp (t * (Φ (patchBallLinks M (2 * r) 0 u_in W_ext) -
                    cubeBoltzmannExpect D (-r_sf) r_sf W_pot f_pot))) u_in
                ∂(ballLinkHaar G M (2 * r) 0)) /
              ballCondPartition G L.carrier.wilsonPlaq β M (2 * r) 0 W_ext ≤
            Real.exp (t ^ 2 * (τ₀ ^ 2 + lam₁ * cubeBoltzmannExpect D (-r_sf) r_sf W_pot f_pot) /
              (1 - t * lam₁))) ∧
          (∀ {s : ℝ}, 0 ≤ s →
            (∫ u_in : Subtype (ballLinkPred M (2 * r) 0) → G,
                K_sf.indicator (fun u_in ↦
                  wilsonBoltzmann4D L.carrier.wilsonPlaq β
                    (patchBallLinks M (2 * r) 0 u_in W_ext) *
                  Real.exp ((-s) * (Φ (patchBallLinks M (2 * r) 0 u_in W_ext) -
                    cubeBoltzmannExpect D (-r_sf) r_sf W_pot f_pot))) u_in
                ∂(ballLinkHaar G M (2 * r) 0)) /
              ballCondPartition G L.carrier.wilsonPlaq β M (2 * r) 0 W_ext ≤
            Real.exp (s ^ 2 * (τ₀ ^ 2 +
              lam₁ * cubeBoltzmannExpect D (-r_sf) r_sf W_pot f_pot)))) := by
  have hk_pos : 0 < killingRatio L / 48 := div_pos (killingRatio_pos L) (by norm_num)
  obtain ⟨r_well, hr_pos, hr_le, hwell⟩ := curved_haar_smallBall_quadratic_well L
  refine ⟨hk_pos, r_well, hr_pos, hr_le, fun X hX ↦ (hwell X hX).2.2.2,
    fun {M r} _ hM β W_ext {Φ} hΦ_c hΦ_inv ↦ ?_⟩
  have hs : Continuous L.carrier.wilsonPlaq := continuous_charPlaq G L.carrier.rep
  have hs_conj : ∀ h u : G, L.carrier.wilsonPlaq (h * u * h⁻¹) = L.carrier.wilsonPlaq u :=
    fun h u ↦ charPlaq_conj G L.carrier.rep h u
  have hgf := ((patchBallLinks_gaugeTransform_exterior_and_forest_eq G M (2 * r) 0).2
    hM hs hs_conj β hΦ_c hΦ_inv W_ext).2
  refine ⟨hgf, fun D {r_sf p_K τ₀ lam₁} hrsf _hpK0 hpK1 hτ₀ hlam₁
    {Q W_pot f_pot} hQ_nn hW_c hf_c hf_nn hW_sc hu_lip K_sf hpull ↦ ?_⟩
  have hlt : -r_sf < r_sf := by linarith
  have hsg := anisotropic_selfBounding_cube_subgamma_mgf D hlt hτ₀ hlam₁ hQ_nn hW_c hf_c hf_nn
    hW_sc hu_lip
  have hnot_le0 : ∀ θ : ℝ,
      ¬ (ballCondExpect G L.carrier.wilsonPlaq β M (2 * r) 0
          (fun U ↦ Real.exp (θ * (Φ U - cubeBoltzmannExpect D (-r_sf) r_sf W_pot f_pot)))
          W_ext ≤ 0) := fun θ hle ↦ by
    have hZ_p := ballCondPartition_pos G hs β M (2 * r) 0 W_ext
    have hprob : IsProbabilityMeasure (ballLinkHaar G M (2 * r) 0) := by
      unfold ballLinkHaar; infer_instance
    let g : (Subtype (ballLinkPred M (2 * r) 0) → G) → ℝ := fun u_in ↦
      wilsonBoltzmann4D L.carrier.wilsonPlaq β (patchBallLinks M (2 * r) 0 u_in W_ext) *
        Real.exp (θ * (Φ (patchBallLinks M (2 * r) 0 u_in W_ext) -
          cubeBoltzmannExpect D (-r_sf) r_sf W_pot f_pot))
    have hpatch_c : Continuous (fun u_in : Subtype (ballLinkPred M (2 * r) 0) → G ↦
        patchBallLinks M (2 * r) 0 u_in W_ext) := by
      refine continuous_pi fun e ↦ ?_
      unfold patchBallLinks
      by_cases he : ballLinkPred M (2 * r) 0 e
      · simp only [he, ↓reduceDIte]
        exact continuous_apply (⟨e, he⟩ : Subtype (ballLinkPred M (2 * r) 0))
      · simp only [he, ↓reduceDIte]
        exact continuous_const
    have hg_c : Continuous g :=
      ((continuous_wilsonBoltzmann4D G hs β).comp hpatch_c).mul
        (Real.continuous_exp.comp
          (((hΦ_c.comp hpatch_c).sub continuous_const).const_mul θ))
    obtain ⟨u₀, _, hu₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hg_c.continuousOn
    have hu₀_p : 0 < g u₀ := mul_pos (Real.exp_pos _) (Real.exp_pos _)
    have hmono := integral_mono (integrable_const _)
      (hg_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (fun u ↦ hu₀ (Set.mem_univ u)) (μ := ballLinkHaar G M (2 * r) 0)
    rw [integral_const, probReal_univ, one_smul] at hmono
    have hb_pos : 0 < ballCondExpect G L.carrier.wilsonPlaq β M (2 * r) 0
        (fun U ↦ Real.exp (θ * (Φ U - cubeBoltzmannExpect D (-r_sf) r_sf W_pot f_pot))) W_ext :=
      div_pos (lt_of_lt_of_le hu₀_p hmono) hZ_p
    linarith
  have hw0_c : Continuous (fun x : Fin D → ℝ ↦ Real.exp (-W_pot x)) :=
    Real.continuous_exp.comp hW_c.neg
  have hZw_p : 0 < cubeIterIntegral D (-r_sf) r_sf (fun x ↦ Real.exp (-W_pot x)) :=
    cubeIterIntegral_pos_bigs hlt D hw0_c (fun _ _ ↦ Real.exp_pos _)
  have hce_nn : ∀ θ : ℝ, 0 ≤ cubeBoltzmannExpect D (-r_sf) r_sf W_pot
      (fun x ↦ Real.exp (θ * (f_pot x - cubeBoltzmannExpect D (-r_sf) r_sf W_pot f_pot))) :=
    fun θ ↦ by
      unfold cubeBoltzmannExpect
      refine div_nonneg ?_ hZw_p.le
      have h0 : cubeIterIntegral D (-r_sf) r_sf (fun _ : Fin D → ℝ ↦ (0 : ℝ)) = 0 := by
        simpa using cubeIterIntegral_const_mul_bigs D (-r_sf) r_sf 0 hw0_c
      rw [← h0]
      exact cubeIterIntegral_mono_bigs hlt.le D continuous_const
        ((Real.continuous_exp.comp (((hf_c.sub continuous_const).const_mul θ))).mul hw0_c)
        (fun _ _ ↦ mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  refine ⟨fun {t} ht0 htp ↦ ?_, fun {s} hs0 ↦ ?_⟩
  · have hp_t := (hpull t).resolve_left (hnot_le0 t)
    exact hp_t.trans ((mul_le_of_le_one_left (hce_nn t) hpK1).trans (hsg.1 ht0 htp))
  · have hp_s := (hpull (-s)).resolve_left (hnot_le0 (-s))
    exact hp_s.trans ((mul_le_of_le_one_left (hce_nn (-s)) hpK1).trans (hsg.2 hs0))

/-- **BIGS4b (`fixedOctave_pyr_subgamma_to_hoffB_weld`):**
    Bridges fixed-parameter (`η₀ > 0`, pole-free!) pyramid Laplace MGF bounds on any measurable
    coarse/trajectory collar good event `E_col` plus macroscopic bad-collar `L^k` decay directly
    into `UCPC3` (`faithful_hoffB_of_single_pyr_subexp_moment`):
    since `y ^ k ≤ k! * exp y` for all `0 ≤ y`, a fixed-Laplace bound at parameter
    `η₀ * (twoLoopSpacing ℓ_conf M₁ s) ^ 4` simultaneously controls all `k`-th moments on `E_col`
    with scaling `((twoLoopSpacing ℓ_conf M₁ s)⁻¹ ^ 4) ^ k * k!`, discharging both linear-`k!`
    `hoffB` (`OS (E0')`) and `(k!)^2` `hoffB` on quarter-box physical shells! -/
theorem fixedOctave_pyr_subgamma_to_hoffB_weld
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    (β_sc : ℕ → ℝ) (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop)
    {R₀ : ℕ} (hR₀ : 1 ≤ R₀) {η₀ M_pyr : ℝ} (hη₀ : 0 < η₀) (_hM_pyr : 0 ≤ M_pyr)
    (aSeq : ℕ → ℕ → ℝ)
    (hpyr_laplace_and_tail : ∀ (s k : ℕ), 2 ≤ k → ∀ᶠ m : ℕ in atTop,
      ∀ y : Site4D (scaleBox4D (m - s) (cube4 (uvCoarseSide M₁ K s m))),
        ∃ E_col : Set ((Link4D (cube4 (uvCoarseSide M₁ K s m)) → G_sc) ×
            (TrajLink4D (cube4 (uvCoarseSide M₁ K s m)) (m - s) → G_sc)),
          MeasurableSet E_col ∧
          (∫ p : (Link4D (cube4 (uvCoarseSide M₁ K s m)) → G_sc) ×
                (TrajLink4D (cube4 (uvCoarseSide M₁ K s m)) (m - s) → G_sc),
              E_col.indicator (fun p ↦
                iterTrajBoltzmann G_sc F_sc.wilsonPlaq (aSeq m) (β_sc m)
                    (cube4 (uvCoarseSide M₁ K s m)) (m - s) p.1 p.2 *
                  Real.exp ((η₀ * (twoLoopSpacing ℓ_conf M₁ s) ^ 4) *
                    |pyrCondExpect G_sc F_sc.wilsonPlaq (aSeq m) (β_sc m)
                      (uvCoarseSide M₁ K s m) (m - s) R₀ (coarseProjSite (m - s) y)
                      (fun U ↦ faithfulRescaledCubeField F_sc
                        (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
                        (β_sc m) (scaleBox4D (m - s) (cube4 (uvCoarseSide M₁ K s m))) y U)
                      p.1 p.2|)) p
              ∂((linkHaar4D G_sc (cube4 (uvCoarseSide M₁ K s m))).prod
                (trajHaar4D G_sc (cube4 (uvCoarseSide M₁ K s m)) (m - s)))) /
            wilsonPartition4D G_sc F_sc.wilsonPlaq (β_sc m)
              (scaleBox4D (m - s) (cube4 (uvCoarseSide M₁ K s m))) ≤ M_pyr ∧
          (∫ p : (Link4D (cube4 (uvCoarseSide M₁ K s m)) → G_sc) ×
                (TrajLink4D (cube4 (uvCoarseSide M₁ K s m)) (m - s) → G_sc),
              E_colᶜ.indicator (fun p ↦
                iterTrajBoltzmann G_sc F_sc.wilsonPlaq (aSeq m) (β_sc m)
                    (cube4 (uvCoarseSide M₁ K s m)) (m - s) p.1 p.2 *
                  |pyrCondExpect G_sc F_sc.wilsonPlaq (aSeq m) (β_sc m)
                    (uvCoarseSide M₁ K s m) (m - s) R₀ (coarseProjSite (m - s) y)
                    (fun U ↦ faithfulRescaledCubeField F_sc
                      (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
                      (β_sc m) (scaleBox4D (m - s) (cube4 (uvCoarseSide M₁ K s m))) y U)
                    p.1 p.2| ^ k) p
              ∂((linkHaar4D G_sc (cube4 (uvCoarseSide M₁ K s m))).prod
                (trajHaar4D G_sc (cube4 (uvCoarseSide M₁ K s m)) (m - s)))) /
            wilsonPartition4D G_sc F_sc.wilsonPlaq (β_sc m)
              (scaleBox4D (m - s) (cube4 (uvCoarseSide M₁ K s m))) ≤
            (η₀⁻¹ * ((twoLoopSpacing ℓ_conf M₁ s)⁻¹) ^ 4) ^ k * (k.factorial : ℝ)) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ {δ : ℝ}, 0 < δ → ∀ᶠ m : ℕ in atTop,
        ∀ x ∈ offDiagShell4D k δ,
          x ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
          |siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (twoLoopSpacing ℓ_conf M₁ m)
              (faithfulRescaledCubeField F_sc
                (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) (β_sc m)
                (cube4 (twoLoopTorusSide M₁ K m))) k x| ≤
            C₀ ^ k * (k.factorial : ℝ) * (1 + δ ^ (-(4 * (k : ℤ) + 3))) ∧
          |siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (twoLoopSpacing ℓ_conf M₁ m)
              (faithfulRescaledCubeField F_sc
                (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) (β_sc m)
                (cube4 (twoLoopTorusSide M₁ K m))) k x| ≤
            C₀ ^ k * ((k.factorial : ℝ)) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3))) := by
  have hs_c : Continuous F_sc.wilsonPlaq := continuous_charPlaq G_sc F_sc.rep
  set C_pyr : ℝ := max 1 (M_pyr + 1) * η₀⁻¹
  have hC_pyr_pos : 0 < C_pyr := mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    (inv_pos.mpr hη₀)
  refine faithful_hoffB_of_single_pyr_subexp_moment F_sc hℓ β_sc K hK_top hR₀ hC_pyr_pos aSeq
    fun s k hk ↦ ?_
  filter_upwards [hpyr_laplace_and_tail s k hk] with m hm
  dsimp only
  set M_c := uvCoarseSide M₁ K s m
  set Nc := cube4 M_c
  set r := m - s
  set Z_m := canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m
  have hNe_Mc : NeZero M_c := by unfold M_c uvCoarseSide; infer_instance
  have hNe_Nc : ∀ μ, NeZero (Nc μ) := fun _ ↦ hNe_Mc
  have hNe_tNc : ∀ (t : ℕ) (μ : Fin 4), NeZero (scaleBox4D t Nc μ) := fun t ↦ by
    induction t with
    | zero => intro μ; exact hNe_Nc μ
    | succ t ih => intro μ; exact ⟨Nat.mul_ne_zero two_ne_zero (ih μ).out⟩
  have hNe_rNc : ∀ μ, NeZero (scaleBox4D r Nc μ) := hNe_tNc r
  set φ_f := faithfulRescaledCubeField F_sc Z_m (β_sc m) (scaleBox4D r Nc)
  intro y
  have hprob_c : IsProbabilityMeasure (linkHaar4D G_sc Nc) := by
    unfold linkHaar4D; infer_instance
  have hprob_t : IsProbabilityMeasure (trajHaar4D G_sc Nc r) := by
    unfold trajHaar4D; infer_instance
  obtain ⟨E_col, hE_meas, hgood_mgf, hbad_mom⟩ := hm y
  have ha_pos : 0 < twoLoopSpacing ℓ_conf M₁ s :=
    (twoLoopSpacing_properties hℓ (Nat.pos_of_ne_zero (NeZero.ne M₁))).1 s
  set α_s : ℝ := η₀ * (twoLoopSpacing ℓ_conf M₁ s) ^ 4
  have hα_pos : 0 < α_s := mul_pos hη₀ (pow_pos ha_pos 4)
  have hα_inv : α_s⁻¹ = η₀⁻¹ * ((twoLoopSpacing ℓ_conf M₁ s)⁻¹) ^ 4 := by
    dsimp only [α_s]; rw [_root_.mul_inv_rev, inv_pow, mul_comm]
  have hZ_pos : 0 < wilsonPartition4D G_sc F_sc.wilsonPlaq (β_sc m) (scaleBox4D r Nc) :=
    wilsonPartition4D_pos G_sc hs_c (β_sc m) (scaleBox4D r Nc)
  let B_p : (Link4D Nc → G_sc) × (TrajLink4D Nc r → G_sc) → ℝ := fun p ↦
    iterTrajBoltzmann G_sc F_sc.wilsonPlaq (aSeq m) (β_sc m) Nc r p.1 p.2
  have hB_c : Continuous B_p :=
    continuous_iterTrajBoltzmann_pair_bigs G_sc hs_c (aSeq m) (β_sc m) Nc r
  have hφ_c : Continuous (fun U : Link4D (scaleBox4D r Nc) → G_sc ↦ φ_f y U) := by
    dsimp only [φ_f]
    unfold faithfulRescaledCubeField Aperanton.ClaySpecLatticeVariance4D.aff
    exact continuous_const.mul ((continuous_plaqCubeCellField hs_c y).sub continuous_const)
  let Ξ_p : (Link4D Nc → G_sc) × (TrajLink4D Nc r → G_sc) → ℝ := fun p ↦
    pyrCondExpect G_sc F_sc.wilsonPlaq (aSeq m) (β_sc m) M_c r R₀
      (coarseProjSite r y) (fun U ↦ φ_f y U) p.1 p.2
  have hΞ_c : Continuous Ξ_p :=
    continuous_pyrCondExpect_pair_bigs G_sc hs_c (aSeq m) (β_sc m) M_c r R₀
      (coarseProjSite r y) hφ_c
  let μ_pr := (linkHaar4D G_sc Nc).prod (trajHaar4D G_sc Nc r)
  have hfub : (∫ V : Link4D Nc → G_sc,
        iterStapledBoltzmann4D G_sc F_sc.wilsonPlaq (aSeq m) (β_sc m) Nc r V *
          iterTrajExpect G_sc F_sc.wilsonPlaq (aSeq m) (β_sc m) Nc r V
            (fun ω ↦ |Ξ_p (V, ω)| ^ k) ∂(linkHaar4D G_sc Nc)) =
      ∫ p, B_p p * |Ξ_p p| ^ k ∂μ_pr := by
    have hV_eq : ∀ V : Link4D Nc → G_sc,
        iterStapledBoltzmann4D G_sc F_sc.wilsonPlaq (aSeq m) (β_sc m) Nc r V *
          iterTrajExpect G_sc F_sc.wilsonPlaq (aSeq m) (β_sc m) Nc r V
            (fun ω ↦ |Ξ_p (V, ω)| ^ k) =
        ∫ ω, B_p (V, ω) * |Ξ_p (V, ω)| ^ k ∂(trajHaar4D G_sc Nc r) := fun V ↦ by
      unfold iterTrajExpect
      rw [← iterTrajPartition_eq_iterStapledBoltzmann4D G_sc hs_c (aSeq m) (β_sc m) Nc r V]
      have hP_pos : 0 < iterTrajPartition G_sc F_sc.wilsonPlaq (aSeq m) (β_sc m) Nc r V := by
        rw [iterTrajPartition_eq_iterStapledBoltzmann4D G_sc hs_c (aSeq m) (β_sc m) Nc r V]
        exact iterStapledWeight_pos G_sc hs_c (aSeq m) Nc r
          (continuous_wilsonBoltzmann4D G_sc hs_c (β_sc m)) (fun _ ↦ Real.exp_pos _) V
      exact mul_div_cancel₀ _ hP_pos.ne'
    simp_rw [hV_eq]
    exact (MeasureTheory.integral_prod _
      ((hB_c.mul (hΞ_c.abs.pow k)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))).symm
  let g_k : (Link4D Nc → G_sc) × (TrajLink4D Nc r → G_sc) → ℝ := fun p ↦ B_p p * |Ξ_p p| ^ k
  have hgk_int : Integrable g_k μ_pr :=
    (hB_c.mul (hΞ_c.abs.pow k)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let g_exp : (Link4D Nc → G_sc) × (TrajLink4D Nc r → G_sc) → ℝ := fun p ↦
    B_p p * Real.exp (α_s * |Ξ_p p|)
  have hgexp_int : Integrable g_exp μ_pr :=
    (hB_c.mul (Real.continuous_exp.comp (hΞ_c.abs.const_mul α_s))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsplit : (∫ p, g_k p ∂μ_pr) =
      (∫ p, E_col.indicator g_k p ∂μ_pr) + (∫ p, E_colᶜ.indicator g_k p ∂μ_pr) := by
    have hpt : g_k = fun p ↦ E_col.indicator g_k p + E_colᶜ.indicator g_k p :=
      (Set.indicator_self_add_compl E_col g_k).symm
    conv_lhs => rw [hpt]
    exact integral_add (hgk_int.indicator hE_meas) (hgk_int.indicator hE_meas.compl)
  have hgood_mom : (∫ p, E_col.indicator g_k p ∂μ_pr) /
      wilsonPartition4D G_sc F_sc.wilsonPlaq (β_sc m) (scaleBox4D r Nc) ≤
      M_pyr * ((α_s⁻¹) ^ k * (k.factorial : ℝ)) := by
    set c_k : ℝ := (α_s⁻¹) ^ k * (k.factorial : ℝ)
    have hpt_le : ∀ p, E_col.indicator g_k p ≤ c_k * E_col.indicator g_exp p := fun p ↦ by
      by_cases hp : p ∈ E_col
      · simp only [Set.indicator_of_mem hp, g_k, g_exp]
        have hpow := pow_le_factorial_mul_exp k (mul_nonneg hα_pos.le (abs_nonneg (Ξ_p p)))
        rw [mul_pow] at hpow
        have hdiv := mul_le_mul_of_nonneg_left hpow (pow_nonneg (inv_nonneg.mpr hα_pos.le) k)
        have hcancel : (α_s⁻¹) ^ k * (α_s ^ k * |Ξ_p p| ^ k) = |Ξ_p p| ^ k := by
          rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hα_pos.ne', one_pow, one_mul]
        rw [hcancel] at hdiv
        have hBp : 0 ≤ B_p p :=
          (iterTrajBoltzmann_pos G_sc hs_c (aSeq m) (β_sc m) Nc r p.1 p.2).le
        have hm := mul_le_mul_of_nonneg_left hdiv hBp
        dsimp only [c_k]; linarith
      · simp [Set.indicator_of_notMem hp]
    have hint_le := integral_mono (hgk_int.indicator hE_meas)
      ((hgexp_int.indicator hE_meas).const_mul c_k) hpt_le
    rw [integral_const_mul] at hint_le
    have hdiv_le := div_le_div_of_nonneg_right hint_le hZ_pos.le
    rw [mul_div_assoc, mul_comm c_k] at hdiv_le
    exact hdiv_le.trans (mul_le_mul_of_nonneg_right hgood_mgf (by dsimp [c_k]; positivity))
  rw [hfub, hsplit, add_div]
  rw [hα_inv] at hgood_mom
  set S_k : ℝ := (η₀⁻¹ * ((twoLoopSpacing ℓ_conf M₁ s)⁻¹) ^ 4) ^ k * (k.factorial : ℝ)
  have hS_nn : 0 ≤ S_k := by dsimp only [S_k]; positivity
  have hsum_le :
      (∫ p, E_col.indicator g_k p ∂μ_pr) /
          wilsonPartition4D G_sc F_sc.wilsonPlaq (β_sc m) (scaleBox4D r Nc) +
        (∫ p, E_colᶜ.indicator g_k p ∂μ_pr) /
          wilsonPartition4D G_sc F_sc.wilsonPlaq (β_sc m) (scaleBox4D r Nc) ≤
      (M_pyr + 1) * S_k := by
    linarith [hgood_mom, hbad_mom]
  have hM_le_pow : M_pyr + 1 ≤ (max 1 (M_pyr + 1)) ^ k := by
    have h1 : 1 ≤ max 1 (M_pyr + 1) := le_max_left _ _
    have h2 : M_pyr + 1 ≤ max 1 (M_pyr + 1) := le_max_right _ _
    have hp := pow_le_pow_right₀ h1 (by omega : 1 ≤ k)
    rw [pow_one] at hp
    exact h2.trans hp
  have hC_pow : (max 1 (M_pyr + 1)) ^ k * S_k =
      (C_pyr * ((twoLoopSpacing ℓ_conf M₁ s)⁻¹) ^ 4) ^ k * (k.factorial : ℝ) := by
    dsimp only [C_pyr, S_k]
    rw [← mul_assoc, ← mul_pow, mul_assoc]
  calc (∫ p, E_col.indicator g_k p ∂μ_pr) /
          wilsonPartition4D G_sc F_sc.wilsonPlaq (β_sc m) (scaleBox4D r Nc) +
        (∫ p, E_colᶜ.indicator g_k p ∂μ_pr) /
          wilsonPartition4D G_sc F_sc.wilsonPlaq (β_sc m) (scaleBox4D r Nc)
      ≤ (M_pyr + 1) * S_k := hsum_le
    _ ≤ (max 1 (M_pyr + 1)) ^ k * S_k := mul_le_mul_of_nonneg_right hM_le_pow hS_nn
    _ = (C_pyr * ((twoLoopSpacing ℓ_conf M₁ s)⁻¹) ^ 4) ^ k * (k.factorial : ℝ) := hC_pow

end BallAndPyramidWeld

end

end Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4D
