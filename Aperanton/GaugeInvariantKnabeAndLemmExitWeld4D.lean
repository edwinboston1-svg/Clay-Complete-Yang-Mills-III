/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.KnabeHeatBathBlockAndInnerZoneCrossover4D
import Aperanton.IteratedMandatoryCoverAndTwoLoopShooting4D

/-!
# Gauge-Invariant Knabe Patch Bridge and 4D Lemm Exit Weld (`GIKL1`–`GIKL5`)

Implements the exact gauge-invariant repair of `KHIC4c` and the proved 4D `O(m_patch⁻¹)` Lemm
margin weld of `IMCS4a`/`IMCS4c`/`IMCS3e`/`IMCS2d` (`Campaign §69.73` / `DOSSIER_H` §3.1–§3.4):

1. **`GIKL1` (`IsInteriorPatchSite4D`, `IsInteriorPatchGaugeInvariant`,
   `isInteriorPatchGaugeInvariant_patchUpdate_of_global`, `interiorWitnessSite4D`,
   `isInteriorPatchSite4D_witness`, `interior_link_obs_not_interiorPatchGaugeInvariant`):**
   Interior-site gauge invariance on `dressedCubePatch4D m x₀`, proof that restricting any global
   `IsGaugeInvariantObs f` via `patchUpdate ω` yields `IsInteriorPatchGaugeInvariant m x₀`, and
   explicit contrast control showing that unanchored interior link / pure-gauge observables violate
   `IsInteriorPatchGaugeInvariant m x₀` whenever `2 ≤ m ≤ N ρ` and `φ g₀ ≠ φ 1`.
2. **`GIKL2` (`isGaugeInvariantObs_dressedCutMidBoltzmann4D`, `isGaugeInvariantObs_condExp`,
   `isGaugeInvariantObs_condExp_dressedCutMid`, `isGaugeInvariantObs_heatBathStep_iter`):**
   Haar bi-invariance of `probHaar G` and conjugation/patch gauge invariance of
   `dressedCutMidBoltzmann4D` preserve `IsGaugeInvariantObs` across single-link `Measure.condExp`,
   `gibbsFluctProj`, `u = f - μ_f`, `H_op`, every `unifHeatBathStep^[k] u` iterate, and every
   Cesaro sum `v_seq k`.
3. **`GIKL3` (`knabe_gaugeInv_dressedCutMid_poincare_of_interiorGaugeInv_patch_gap`):**
   Gauge-invariant subspace Knabe–Lemm bridge on `dressedCutMidBoltzmann4D`: restricts the finite
   `m⁴`-patch hypothesis strictly to `IsInteriorPatchGaugeInvariant m x₀ g` (eliminating
   longitudinal pure-gauge Rouse modes of gap `O(m⁻²)`) with the proved 4D variable-overlap margin
   `Γ_m - 4 * r₀ * (4 * (r₀ + 1)^8) / m > 0`.
4. **`GIKL4` (`exists_logExitRadius_and_side_for_lemmKnabe`,
   `mandatoryCover_shooting_and_lemmKnabe_formB`):**
   Replaces unproved 4D `O(m_patch⁻²)` tapering in `IMCS4a`/`IMCS4c` with the proved 4D
   `4 * r_exit * Δ_r / m_patch` margin at `m_patch = M₀ / 2 - 1` (`r_exit = O(log M₀)`, so
   `4 * r_exit * Δ_r / m_patch ≤ Γ_gap / 2` closes directly from the sublinear `CSXD3c` bound),
   and composes `GIKL3` on `boxHalf4D M₀` and `boxFull4D M₀` along `(T_exit k)`.
5. **`GIKL5` (`bareWilson_oneStep_and_tower_to_lemmKnabe_unboundedCold`,
   `bareWilson_oneStep_and_tower_to_lemmKnabe_formB`):**
   Wires `IMCS3e` (`multiscale_mandatoryCover_from_bareWilson_descent`) + `IMCS2d`
   (`depthParam_twoLoop_ivt_shooting_exact_exit`) + `IMCS2c`
   (`upward_twoLoop_ivt_schedule_exact_exit`) into `GIKL4`, reducing `(UNB)` and
   `Layer1UnbContract.formB_faithful` cleanly to (a) the 1-step dressed UV pushforward into
   `IMCS3e` and (b) `IsInteriorPatchGaugeInvariant` patch Poincaré at one fixed terminal coupling
   `H_exit`.

## What this file does not prove

* In `GIKL3`–`GIKL5`, the finite `m_patch⁴`-patch `IsInteriorPatchGaugeInvariant` heat-bath Poincaré
  lower bound `Γ_gap > 4 * r_exit * (4 * (r_exit + 1)^8) / m_patch` at fixed coarse coupling
  `H_exit` and the 1-step curved Schur/polymer integral pushforward instantiating `IMCS3e` are
  explicit hypotheses, not unconditional theorems proved here.
* Trajectory-scoped `IMCS4c` / `GIKL4` evaluates patch Poincaré strictly on the pure-Wilson RG exit
  family `(T_exit k)` (never unscoped over arbitrary `‖Φ‖_∞ ≤ B_Φ`, where `#9 BC*` coexistence
  refutes uniform `O(1)` gaps at `B_Φ ≥ 18 / 5`).
* `(UNB)` is not proved; `hoffB` is not proved; `hseq` and `hmgf` are not proved. The
  four-dimensional continuum Yang–Mills mass gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.GaugeInvariantKnabeAndLemmExitWeld4D

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.UnboundedCold
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.SymanzikPolymerLatticeReblock4D
open Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.BalabanMultiscaleDescent4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.FaithfulCurvedBCHAndIteratedPolymerFlow4D
open Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.CoupledSchurExitAndDressedHeatBath4D
open Aperanton.DressedBlockedTheory4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.FaithfulTwoLoopScheduleAndStaggeredSchur4D
open Aperanton.IteratedSchurClusterAndCutoffComparison4D
open Aperanton.SharpSchurPolymerContraction4D
open Aperanton.CubicColdBoxCriterion4D
open Aperanton.CubicColdBoxEquivalence4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.KnabeHeatBathBlockAndInnerZoneCrossover4D
open Aperanton.IteratedMandatoryCoverAndTwoLoopShooting4D

noncomputable section

private instance instNeZeroBoxHalfGIKL (L : ℕ) [NeZero L] :
    ∀ μ : Fin 4, NeZero (boxHalf4D L μ) := fun μ ↦
  Fin.cases inferInstance
    (fun i ↦ by fin_cases i <;> exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩) μ

private instance instNeZeroBoxFullGIKL (L : ℕ) [NeZero L] :
    ∀ μ : Fin 4, NeZero (boxFull4D L μ) := fun μ ↦ by
  fin_cases μ <;> exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

/-! ## Section 1 (`GIKL1`): Interior Patch Gauge Invariance and Pure-Gauge Contrast Control -/

/-- **`GIKL1` (`IsInteriorPatchSite4D`).** Site `z : Site4D N` lies strictly in the interior of
    `dressedCubePatch4D m x₀` when all 8 forward and backward links incident to `z` belong to
    `dressedCubePatch4D m x₀`. -/
def IsInteriorPatchSite4D {N : Fin 4 → ℕ} [∀ ρ, NeZero (N ρ)]
    (m : ℕ) (x₀ z : Site4D N) : Prop :=
  ∀ μ : Fin 4, ((z, μ) : Link4D N) ∈ dressedCubePatch4D m x₀ ∧
    ((z - Function.update (0 : Site4D N) μ 1, μ) : Link4D N) ∈ dressedCubePatch4D m x₀

/-- **`GIKL1` (`IsInteriorPatchGaugeInvariant`).** Observable
    `g : (dressedCubePatch4D m x₀ → G) → ℝ` is invariant under every lattice gauge transformation
    `γ : Site4D N → G` supported on `IsInteriorPatchSite4D m x₀` (`γ ≡ 1` on `Site4D N \ int(B)`).
-/
def IsInteriorPatchGaugeInvariant {N : Fin 4 → ℕ} [∀ ρ, NeZero (N ρ)] {G : Type*} [Group G]
    (m : ℕ) (x₀ : Site4D N) (g : (dressedCubePatch4D m x₀ → G) → ℝ) : Prop :=
  ∀ (γ : Site4D N → G), (∀ z : Site4D N, ¬ IsInteriorPatchSite4D m x₀ z → γ z = 1) →
    ∀ (ω : Link4D N → G) (τ : dressedCubePatch4D m x₀ → G),
      g (fun b ↦ (gaugeTransform4D γ (patchUpdate ω τ)) b.1) = g τ

private lemma shiftSite4D_sub_single_eq {N : Fin 4 → ℕ} (y : Site4D N) (μ : Fin 4) :
    shiftSite4D y μ - Function.update (0 : Site4D N) μ 1 = y := by
  funext ρ
  by_cases hρ : ρ = μ
  · subst hρ; simp [shiftSite4D]
  · simp [shiftSite4D, hρ]

/-- **`GIKL1` (`isInteriorPatchGaugeInvariant_patchUpdate_of_global`).** Restricting any globally
    gauge-invariant observable `f : (Link4D N → G) → ℝ` (`IsGaugeInvariantObs f`) to
    `dressedCubePatch4D m x₀` with frozen exterior `ω` yields an `IsInteriorPatchGaugeInvariant`
    patch observable. -/
theorem isInteriorPatchGaugeInvariant_patchUpdate_of_global
    {N : Fin 4 → ℕ} [∀ ρ, NeZero (N ρ)] {G : Type*} [Group G]
    (m : ℕ) (x₀ : Site4D N) {f : (Link4D N → G) → ℝ} (hf : IsGaugeInvariantObs f)
    (ω : Link4D N → G) :
    IsInteriorPatchGaugeInvariant m x₀ (fun τ ↦ f (patchUpdate ω τ)) := by
  intro γ hγ ω' τ
  have hcfg : patchUpdate (B := dressedCubePatch4D m x₀) ω
      (fun b : dressedCubePatch4D m x₀ ↦ (gaugeTransform4D γ (patchUpdate ω' τ)) b.1) =
      gaugeTransform4D γ (patchUpdate ω τ) := by
    funext e
    by_cases he : e ∈ dressedCubePatch4D m x₀
    · simp only [patchUpdate, he, ↓reduceDIte]
      unfold gaugeTransform4D
      simp only [patchUpdate, he, ↓reduceDIte]
    · simp only [patchUpdate, he, ↓reduceDIte]
      have hy_not : ¬ IsInteriorPatchSite4D m x₀ e.1 := fun hint ↦ he (hint e.2).1
      have hsh_not : ¬ IsInteriorPatchSite4D m x₀ (shiftSite4D e.1 e.2) := by
        intro hint
        have hback := (hint e.2).2
        rw [shiftSite4D_sub_single_eq e.1 e.2] at hback
        exact he hback
      unfold gaugeTransform4D
      simp only [patchUpdate, he, ↓reduceDIte, hγ e.1 hy_not, hγ _ hsh_not, inv_one,
        one_mul, mul_one]
  dsimp only
  rw [hcfg, hf γ (patchUpdate ω τ)]

/-- **`GIKL1` (`interiorWitnessSite4D`).** Canonical interior site `x₀ + (1, 1, 1, 1)` inside
    `dressedCubePatch4D m x₀` for `2 ≤ m`. -/
def interiorWitnessSite4D {N : Fin 4 → ℕ} (x₀ : Site4D N) : Site4D N :=
  fun ρ ↦ x₀ ρ + 1

/-- **`GIKL1` (`isInteriorPatchSite4D_witness`).** Whenever `2 ≤ m`, `interiorWitnessSite4D x₀`
    satisfies `IsInteriorPatchSite4D m x₀`. -/
theorem isInteriorPatchSite4D_witness {N : Fin 4 → ℕ} [∀ ρ, NeZero (N ρ)]
    {m : ℕ} (hm : 2 ≤ m) (x₀ : Site4D N) :
    IsInteriorPatchSite4D m x₀ (interiorWitnessSite4D x₀) := by
  intro μ
  let p₁ : Fin 4 → Fin m := fun _ ↦ ⟨1, by omega⟩
  let p₀ : Fin 4 → Fin m := Function.update p₁ μ ⟨0, by omega⟩
  constructor
  · refine Finset.mem_image.mpr ⟨(p₁, μ), Finset.mem_univ _, ?_⟩
    refine Prod.ext (funext fun ρ ↦ ?_) rfl
    simp [p₁, interiorWitnessSite4D]
  · refine Finset.mem_image.mpr ⟨(p₀, μ), Finset.mem_univ _, ?_⟩
    refine Prod.ext (funext fun ρ ↦ ?_) rfl
    by_cases hρ : ρ = μ
    · subst hρ; simp [p₀, interiorWitnessSite4D]
    · simp [p₀, p₁, hρ, interiorWitnessSite4D]

/-- **`GIKL1` (`interior_link_obs_not_interiorPatchGaugeInvariant`).** Contrast control (Conviction
    H-2): whenever `2 ≤ m`, `∀ ρ, m ≤ N ρ`, and `φ g₀ ≠ φ 1` (`g₀ : G`), evaluating `φ` on the
    unanchored interior link `(interiorWitnessSite4D x₀, 0)` violates
    `IsInteriorPatchGaugeInvariant m x₀`. -/
theorem interior_link_obs_not_interiorPatchGaugeInvariant
    {N : Fin 4 → ℕ} [∀ ρ, NeZero (N ρ)] {G : Type*} [Group G]
    {m : ℕ} (hm : 2 ≤ m) (hmN : ∀ ρ : Fin 4, m ≤ N ρ) (x₀ : Site4D N)
    {g₀ : G} {φ : G → ℝ} (hφ : φ g₀ ≠ φ 1) :
    ¬ IsInteriorPatchGaugeInvariant m x₀
        (fun τ : dressedCubePatch4D m x₀ → G ↦
          φ (τ ⟨(interiorWitnessSite4D x₀, 0), (isInteriorPatchSite4D_witness hm x₀ 0).1⟩)) := by
  intro hgi
  classical
  set z_int := interiorWitnessSite4D x₀
  have hz_int : IsInteriorPatchSite4D m x₀ z_int := isInteriorPatchSite4D_witness hm x₀
  let γ : Site4D N → G := Function.update (fun _ ↦ (1 : G)) z_int g₀
  have hγ_bdry : ∀ z : Site4D N, ¬ IsInteriorPatchSite4D m x₀ z → γ z = 1 := by
    intro z hz
    have hne : z ≠ z_int := fun heq ↦ hz (heq ▸ hz_int)
    simp [γ, hne]
  have hsh_ne : shiftSite4D z_int 0 ≠ z_int := by
    intro heq
    have h0 := congrFun heq 0
    simp only [shiftSite4D, Function.update_self] at h0
    have h10 : (1 : ZMod (N 0)) = 0 := add_left_cancel (by rw [add_zero]; exact h0)
    have hlt : 1 < N 0 := lt_of_lt_of_le one_lt_two (hm.trans (hmN 0))
    have hv := congrArg ZMod.val h10
    have hv1 : ((1 : ℕ) : ZMod (N 0)).val = 1 := ZMod.val_natCast_of_lt hlt
    simp only [Nat.cast_one] at hv1
    rw [hv1, ZMod.val_zero] at hv
    exact one_ne_zero hv
  have heval := hgi γ hγ_bdry (fun _ ↦ (1 : G)) (fun _ ↦ (1 : G))
  change φ (gaugeTransform4D γ
      (patchUpdate (B := dressedCubePatch4D m x₀) (fun _ ↦ (1 : G)) (fun _ ↦ (1 : G)))
      (z_int, 0)) = φ 1 at heval
  have hlink : (gaugeTransform4D γ
      (patchUpdate (B := dressedCubePatch4D m x₀) (fun _ ↦ (1 : G)) (fun _ ↦ (1 : G))))
      (z_int, 0) = g₀ := by
    unfold gaugeTransform4D
    have hpu : patchUpdate (B := dressedCubePatch4D m x₀)
        (fun _ : Link4D N ↦ (1 : G)) (fun _ ↦ (1 : G)) (z_int, 0) = 1 := by
      simp [patchUpdate, (hz_int 0).1]
    rw [hpu]
    simp [γ, hsh_ne]
  rw [hlink] at heval
  exact hφ heval

/-! ## Section 2 (`GIKL2`): Haar Bi-Invariance and Heat-Bath Gauge-Invariance Preservation -/

/-- **`GIKL2` (`isGaugeInvariantObs_dressedCutMidBoltzmann4D`).** Under conjugation invariance of
    `s` and `IsPatchGaugeInvariant Φ`, `dressedCutMidBoltzmann4D` is globally gauge-invariant. -/
theorem isGaugeInvariantObs_dressedCutMidBoltzmann4D
    {N : Fin 4 → ℕ} [∀ ρ, NeZero (N ρ)] {r₀ : ℕ} {G : Type*} [Group G]
    (L : ℕ) {s : G → ℝ} (hs_conj : ∀ h x : G, s (h * x * h⁻¹) = s x)
    (β c_rect : ℝ) {Φ : (PatchLinkIdx r₀ → G) → ℝ} (hΦ_gi : IsPatchGaugeInvariant Φ)
    (τ u : ℝ) :
    IsGaugeInvariantObs (dressedCutMidBoltzmann4D (N := N) L s β c_rect Φ τ u) := by
  intro γ U
  unfold dressedCutMidBoltzmann4D
  congr 1
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [dressedSiteTerm_gaugeInvariant hs_conj β c_rect hΦ_gi z γ U]

/-- **`GIKL2` (`isGaugeInvariantObs_condExp`).** By left and right invariance of `probHaar G`,
    single-link conditional expectation `Measure.condExp (probHaar G) W e f` preserves
    `IsGaugeInvariantObs` for every individual link `e : Link4D N`. -/
theorem isGaugeInvariantObs_condExp
    {N : Fin 4 → ℕ} [∀ ρ, NeZero (N ρ)]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {W : (Link4D N → G) → ℝ} (hW_gi : IsGaugeInvariantObs W)
    (e : Link4D N) {f : (Link4D N → G) → ℝ} (hf_gi : IsGaugeInvariantObs f) :
    IsGaugeInvariantObs (Measure.condExp (probHaar G) W e f) := by
  intro γ U
  let a := γ e.1
  let b := (γ (shiftSite4D e.1 e.2))⁻¹
  have hupd_eq : ∀ h : G,
      Function.update (gaugeTransform4D γ U) e (a * h * b) =
        gaugeTransform4D γ (Function.update U e h) := by
    intro h; funext e'
    by_cases hee : e' = e
    · subst hee
      rw [Function.update_self]
      unfold gaugeTransform4D
      rw [Function.update_self]
    · rw [Function.update_of_ne hee]
      unfold gaugeTransform4D
      rw [Function.update_of_ne hee]
  let mulEquiv : G ≃ᵐ G := (MeasurableEquiv.mulLeft a).trans (MeasurableEquiv.mulRight b)
  have hmp_mul : MeasurePreserving mulEquiv (probHaar G) (probHaar G) :=
    (MeasureTheory.measurePreserving_mul_right (probHaar G) b).comp
      (MeasureTheory.measurePreserving_mul_left (probHaar G) a)
  have hmul_apply : ∀ h : G, mulEquiv h = a * h * b := fun _ ↦ rfl
  have hz_eq : Measure.zsite (probHaar G) W e (gaugeTransform4D γ U) =
      Measure.zsite (probHaar G) W e U := by
    unfold Measure.zsite
    rw [← hmp_mul.integral_comp' (fun x ↦ W (Function.update (gaugeTransform4D γ U) e x))]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun h ↦ ?_)
    dsimp only
    rw [hmul_apply h, hupd_eq h, hW_gi γ (Function.update U e h)]
  unfold Measure.condExp Measure.cond
  rw [← hmp_mul.integral_comp' (fun x ↦
    W (Function.update (gaugeTransform4D γ U) e x) /
      Measure.zsite (probHaar G) W e (gaugeTransform4D γ U) *
    f (Function.update (gaugeTransform4D γ U) e x))]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun h ↦ ?_)
  dsimp only
  rw [hmul_apply h, hz_eq, hupd_eq h,
    hW_gi γ (Function.update U e h), hf_gi γ (Function.update U e h)]

/-- **`GIKL2` (`isGaugeInvariantObs_condExp_dressedCutMid`).** Single-link `Measure.condExp` under
    `dressedCutMidBoltzmann4D` preserves `IsGaugeInvariantObs`. -/
theorem isGaugeInvariantObs_condExp_dressedCutMid
    {N : Fin 4 → ℕ} [∀ ρ, NeZero (N ρ)] {r₀ : ℕ}
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (L : ℕ) {s : G → ℝ} (hs_conj : ∀ h x : G, s (h * x * h⁻¹) = s x)
    (β c_rect : ℝ) {Φ : (PatchLinkIdx r₀ → G) → ℝ} (hΦ_gi : IsPatchGaugeInvariant Φ)
    (τ u : ℝ) (e : Link4D N) {f : (Link4D N → G) → ℝ} (hf_gi : IsGaugeInvariantObs f) :
    IsGaugeInvariantObs
      (Measure.condExp (probHaar G) (dressedCutMidBoltzmann4D (N := N) L s β c_rect Φ τ u) e f) :=
  isGaugeInvariantObs_condExp
    (isGaugeInvariantObs_dressedCutMidBoltzmann4D L hs_conj β c_rect hΦ_gi τ u) e hf_gi

/-- **`GIKL2` (`isGaugeInvariantObs_heatBathStep_iter`).** Under any gauge-invariant weight `W`
    (such as `dressedCutMidBoltzmann4D`), centering `u = f - μ_f`, the global fluctuation generator
    `H_op`, uniform single-link heat-bath step `unifHeatBathStep`, every iterate `T^[k] u`, and
    every Cesaro resolvent sum `v_seq k` all preserve `IsGaugeInvariantObs`. -/
theorem isGaugeInvariantObs_heatBathStep_iter
    {N : Fin 4 → ℕ} [∀ ρ, NeZero (N ρ)]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {W : (Link4D N → G) → ℝ} (hW_gi : IsGaugeInvariantObs W)
    {f : (Link4D N → G) → ℝ} (hf_gi : IsGaugeInvariantObs f) :
    let u : (Link4D N → G) → ℝ := fun U ↦ f U - Measure.gibbs (probHaar G) W f
    let H_op : ((Link4D N → G) → ℝ) → (Link4D N → G) → ℝ :=
      fun g U ↦ ∑ e : Link4D N, gibbsFluctProj (probHaar G) W e g U
    let T := unifHeatBathStep (probHaar G) W
    IsGaugeInvariantObs u ∧
    (∀ {g : (Link4D N → G) → ℝ}, IsGaugeInvariantObs g → IsGaugeInvariantObs (H_op g)) ∧
    (∀ {g : (Link4D N → G) → ℝ}, IsGaugeInvariantObs g → IsGaugeInvariantObs (T g)) ∧
    (∀ k : ℕ, IsGaugeInvariantObs (T^[k] u) ∧
      IsGaugeInvariantObs
        (fun U ↦ (Fintype.card (Link4D N) : ℝ)⁻¹ * ∑ j ∈ Finset.range k, T^[j] u U)) := by
  intro u H_op T
  have hu_gi : IsGaugeInvariantObs u := fun γ U ↦ by
    dsimp [u]; rw [hf_gi γ U]
  have hH_gi : ∀ {g : (Link4D N → G) → ℝ},
      IsGaugeInvariantObs g → IsGaugeInvariantObs (H_op g) := by
    intro g hg_gi γ U
    dsimp [H_op]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    unfold gibbsFluctProj
    rw [hg_gi γ U, isGaugeInvariantObs_condExp hW_gi e hg_gi γ U]
  have hT_gi : ∀ {g : (Link4D N → G) → ℝ}, IsGaugeInvariantObs g → IsGaugeInvariantObs (T g) := by
    intro g hg_gi γ U
    dsimp [T]
    unfold unifHeatBathStep
    congr 1
    refine Finset.sum_congr rfl fun e _ ↦ isGaugeInvariantObs_condExp hW_gi e hg_gi γ U
  have hiter_gi : ∀ k : ℕ, IsGaugeInvariantObs (T^[k] u) := by
    intro k
    induction k with
    | zero => exact hu_gi
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hT_gi ih
  refine ⟨hu_gi, hH_gi, hT_gi, fun k ↦ ⟨hiter_gi k, fun γ U ↦ ?_⟩⟩
  exact congrArg ((Fintype.card (Link4D N) : ℝ)⁻¹ * ·)
    (Finset.sum_congr rfl fun j _ ↦ hiter_gi j γ U)

/-! ## Section 3 (`GIKL3`): Repaired 4D Gauge-Invariant Knabe Bridge -/

private lemma gikl_condExp_sub {S : Type*} [Finite S] [DecidableEq S]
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
      (Filter.Eventually.of_forall fun _ ↦ by rw [Real.norm_eq_abs]; exact hf.bd _)
  have hig : Integrable (fun x ↦ Measure.cond μ W s ω x * g (Function.update ω s x)) μ :=
    (Measure.cond_integrable (μ := μ) hW s ω).mul_bdd
      (hg.meas.comp (Measure.measurable_update_spin ω s)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ ↦ by rw [Real.norm_eq_abs]; exact hg.bd _)
  have hpt : (fun x ↦ Measure.cond μ W s ω x *
      (f (Function.update ω s x) - g (Function.update ω s x))) =
      fun x ↦ Measure.cond μ W s ω x * f (Function.update ω s x) -
        Measure.cond μ W s ω x * g (Function.update ω s x) := by
    funext x; ring
  rw [hpt, MeasureTheory.integral_sub hif hig]

private lemma gikl_condExp_smul {S : Type*} [DecidableEq S]
    {G : Type*} [MeasurableSpace G] (μ : MeasureTheory.Measure G)
    (W : (S → G) → ℝ) (s : S) (c : ℝ) (f : (S → G) → ℝ) (ω : S → G) :
    Measure.condExp μ W s (fun ω' ↦ c * f ω') ω =
      c * Measure.condExp μ W s f ω := by
  unfold Measure.condExp
  have hpt : (fun x ↦ Measure.cond μ W s ω x * (c * f (Function.update ω s x))) =
      fun x ↦ c * (Measure.cond μ W s ω x * f (Function.update ω s x)) := by
    funext x; ring
  rw [hpt, MeasureTheory.integral_const_mul]

private lemma gikl_obs_fluct {S : Type*} [Finite S] [DecidableEq S]
    {G : Type*} [MeasurableSpace G] (μ : MeasureTheory.Measure G)
    [IsProbabilityMeasure μ] [Nonempty G]
    {W : (S → G) → ℝ} {m M : ℝ} (hW : Measure.Weight W m M)
    (s : S) {f : (S → G) → ℝ} {Kf : ℝ} (hf : Measure.Obs f Kf) :
    Measure.Obs (gibbsFluctProj μ W s f) (Kf + Kf) := by
  let _ : Fintype S := Fintype.ofFinite S
  exact obs_sub hf (Measure.condExp_obs (μ := μ) hW s hf)

private lemma gikl_fluct_self_adj {S : Type*} [Fintype S] [DecidableEq S]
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

private lemma gikl_gibbsVar_le_crude_dirichlet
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
  -- Step 1: `gibbsVar μ W g ≤ (M / m) * gibbsVar μ W₀ g`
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
  -- Step 2: `gibbsVar μ W₀ g ≤ heatBathDirichlet μ W₀ g`
  have hW₀_int : Measure.Interdep μ W₀ (fun _ _ ↦ 0) := by
    intro s t _ ω x
    have hc : Measure.cond μ W₀ s (Function.update ω t x) = Measure.cond μ W₀ s ω := rfl
    rw [hc, Measure.tv_self]
  have hpoinc₀ : gibbsVar μ W₀ g ≤ heatBathDirichlet μ W₀ g := by
    have h := heatBathDirichlet_ge_of_interdep μ hW₀ (fun _ _ ↦ 0) (fun _ _ ↦ le_rfl) hW₀_int
      le_rfl zero_le_one (fun _ ↦ by simp) hg
    linarith
  -- Step 3: `heatBathDirichlet μ W₀ g ≤ (M / m) * heatBathDirichlet μ W g`
  have hdir_le : heatBathDirichlet μ W₀ g ≤ (M / m) * heatBathDirichlet μ W g := by
    unfold heatBathDirichlet
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    let d₀ : (S → G) → ℝ := gibbsFluctProj μ W₀ s g
    let ψ : (S → G) → ℝ := fun ω ↦ Measure.condExp μ W₀ s g ω - Measure.condExp μ W s g ω
    have hd₀ : Measure.Obs d₀ (Kg + Kg) := gikl_obs_fluct μ hW₀ s hg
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

private lemma gikl_measurable_patchUpdate {S G : Type*} [DecidableEq S] [MeasurableSpace G]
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

private lemma gikl_measurable_patchUpdate_joint {S G : Type*} [DecidableEq S] [MeasurableSpace G]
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

private lemma gikl_patchUpdate_idem {S G : Type*} [DecidableEq S] {B : Finset S}
    (ω : S → G) (τ₁ τ₂ : B → G) :
    patchUpdate (patchUpdate ω τ₁) τ₂ = patchUpdate ω τ₂ := by
  funext s
  unfold patchUpdate
  by_cases hs : s ∈ B <;> simp [hs]

private lemma gikl_patchUpdate_update_mem {S G : Type*} [DecidableEq S] {B : Finset S}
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

private lemma gikl_patchUpdate_update_left_mem {S G : Type*} [DecidableEq S] {B : Finset S}
    (ω : S → G) (τ : B → G) {s : S} (hs : s ∈ B) (x : G) :
    patchUpdate (Function.update ω s x) τ = patchUpdate ω τ := by
  funext r
  unfold patchUpdate
  by_cases hr : r ∈ B
  · simp [hr]
  · simp only [hr, ↓reduceDIte]
    have hrs : r ≠ s := fun h ↦ hr (h ▸ hs)
    rw [Function.update_of_ne hrs]

private lemma gikl_weight_patchUpdate {S : Type*} [DecidableEq S]
    {G : Type*} [MeasurableSpace G]
    {W : (S → G) → ℝ} {m M : ℝ} (hW : Measure.Weight W m M)
    (B : Finset S) (ω : S → G) :
    Measure.Weight (fun τ : B → G ↦ W (patchUpdate ω τ)) m M :=
  ⟨hW.meas.comp (gikl_measurable_patchUpdate ω), hW.mpos, fun _ ↦ hW.lo _, fun _ ↦ hW.hi _⟩

private lemma gikl_obs_patchUpdate {S : Type*} [DecidableEq S]
    {G : Type*} [MeasurableSpace G]
    {f : (S → G) → ℝ} {Kf : ℝ} (hf : Measure.Obs f Kf)
    (B : Finset S) (ω : S → G) :
    Measure.Obs (fun τ : B → G ↦ f (patchUpdate ω τ)) Kf :=
  ⟨hf.meas.comp (gikl_measurable_patchUpdate ω), fun _ ↦ hf.bd _⟩

private lemma gikl_obs_condExpSub {S : Type*} [DecidableEq S]
    {G : Type*} [MeasurableSpace G] (μ : MeasureTheory.Measure G)
    [IsProbabilityMeasure μ] [Nonempty G]
    {W : (S → G) → ℝ} {m M : ℝ} (hW : Measure.Weight W m M)
    (B : Finset S) {f : (S → G) → ℝ} {Kf : ℝ} (hf : Measure.Obs f Kf) :
    Measure.Obs (condExpSub μ W B f) Kf := by
  have hjW : Measurable (fun p : (S → G) × (B → G) ↦ W (patchUpdate p.1 p.2)) :=
    hW.meas.comp (gikl_measurable_patchUpdate_joint B)
  have hjf : Measurable (fun p : (S → G) × (B → G) ↦ f (patchUpdate p.1 p.2)) :=
    hf.meas.comp (gikl_measurable_patchUpdate_joint B)
  have hnum_m : Measurable (fun ω : S → G ↦
      ∫ τ : B → G, W (patchUpdate ω τ) * f (patchUpdate ω τ) ∂(Measure.conf μ)) :=
    ((hjW.mul hjf).stronglyMeasurable.integral_prod_right').measurable
  have hden_m : Measurable (fun ω : S → G ↦
      ∫ τ : B → G, W (patchUpdate ω τ) ∂(Measure.conf μ)) :=
    (hjW.stronglyMeasurable.integral_prod_right').measurable
  refine ⟨hnum_m.div hden_m, fun ω ↦ ?_⟩
  change |Measure.gibbs μ (fun τ : B → G ↦ W (patchUpdate ω τ))
      (fun τ : B → G ↦ f (patchUpdate ω τ))| ≤ Kf
  exact Measure.abs_gibbs_le (μ := μ) (gikl_weight_patchUpdate hW B ω)
    (gikl_obs_patchUpdate hf B ω) Kf (fun _ ↦ hf.bd _)

private lemma gikl_condExp_condExpSub_mem {S : Type*} [Finite S] [DecidableEq S]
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
    simp_rw [gikl_patchUpdate_update_left_mem ω _ hs x]
  simp_rw [hupd]
  rw [MeasureTheory.integral_mul_const, Measure.cond_integral (μ := μ) hW s ω, one_mul]

private lemma gikl_gibbs_condExpSub {S : Type*} [Fintype S] [DecidableEq S]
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
  have hces := gikl_obs_condExpSub μ hW B hf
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
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun η ↦ ?_)
  have hces_const : ∀ τ : B → G,
      condExpSub μ W B f (me.symm (τ, η)) = condExpSub μ W B f (baseCfg η) := by
    intro τ
    rw [hsymm_eq (τ, η)]
    unfold condExpSub
    simp_rw [gikl_patchUpdate_idem (baseCfg η) τ]
  simp_rw [hces_const, hsymm_eq]
  rw [MeasureTheory.integral_mul_const]
  unfold condExpSub
  have hZpos : 0 < ∫ τ : B → G, W (patchUpdate (baseCfg η) τ) ∂(Measure.conf μ) :=
    Measure.integral_W_pos (μ := μ) (gikl_weight_patchUpdate hW B (baseCfg η))
  exact mul_div_cancel₀ _ hZpos.ne'

private lemma gikl_patch_operatorSq_of_pointwise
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
  have hces := gikl_obs_condExpSub μ hW B hf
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
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [gikl_patchUpdate_update_mem ω τ b.2 x]
    unfold Measure.condExp Measure.cond
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [hz, gikl_patchUpdate_update_mem ω τ b.2 x]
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
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
      dsimp only
      simp_rw [gikl_patchUpdate_idem ω τ]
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
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
        dsimp only
        rw [hcond_s ω b τ]
      simp_rw [hterm]
      have hB_eq : (∑ b : B,
          condExpSub μ W B (fun ω' ↦ (gibbsFluctProj μ W b.1 f ω') ^ 2) ω) =
          ∑ s ∈ B, condExpSub μ W B (fun ω' ↦ (gibbsFluctProj μ W s f ω') ^ 2) ω :=
        Finset.sum_coe_sort B (fun s ↦
          condExpSub μ W B (fun ω' ↦ (gibbsFluctProj μ W s f ω') ^ 2) ω)
      rw [hB_eq]
      have hWB := gikl_weight_patchUpdate hW B ω
      change (∑ s ∈ B, Measure.gibbs μ (fun τ : B → G ↦ W (patchUpdate ω τ))
          (fun τ ↦ (gibbsFluctProj μ W s f (patchUpdate ω τ)) ^ 2)) =
        Measure.gibbs μ (fun τ : B → G ↦ W (patchUpdate ω τ))
          (fun τ ↦ ∑ s ∈ B, (gibbsFluctProj μ W s f (patchUpdate ω τ)) ^ 2)
      exact (gibbs_finset_sum B hWB fun s _ ↦
        gikl_obs_patchUpdate (obs_sq (gikl_obs_fluct μ hW s hf)) B ω).symm
    rwa [hvar_eq, hdir_eq] at hp
  have hsum_sq_obs := obs_finset_sum B fun s _ ↦ obs_sq (gikl_obs_fluct μ hW s hf)
  have hpart1 : Γ * Measure.gibbs μ W (fun ω ↦ f₀ ω ^ 2) ≤
      ∑ s ∈ B, Measure.gibbs μ W (fun ω ↦ (gibbsFluctProj μ W s f ω) ^ 2) := by
    rw [← gikl_gibbs_condExpSub μ hW B (obs_sq hf₀),
      ← gibbs_smul Γ W (condExpSub μ W B (fun ω' ↦ f₀ ω' ^ 2)),
      ← gibbs_finset_sum B hW (fun s _ ↦ obs_sq (gikl_obs_fluct μ hW s hf)),
      ← gikl_gibbs_condExpSub μ hW B hsum_sq_obs]
    have hdiff_nn : ∀ ω, 0 ≤ condExpSub μ W B
        (fun ω' ↦ ∑ s ∈ B, (gibbsFluctProj μ W s f ω') ^ 2) ω -
        Γ * condExpSub μ W B (fun ω' ↦ f₀ ω' ^ 2) ω := fun ω ↦ sub_nonneg.mpr (hpt_ineq ω)
    have h1 := gibbs_nonneg (μ := μ) hW
      (obs_sub (gikl_obs_condExpSub μ hW B hsum_sq_obs)
        (obs_smul Γ (gikl_obs_condExpSub μ hW B (obs_sq hf₀)))) hdiff_nn
    rw [Measure.gibbs_sub (μ := μ) hW (gikl_obs_condExpSub μ hW B hsum_sq_obs)
      (obs_smul Γ (gikl_obs_condExpSub μ hW B (obs_sq hf₀)))] at h1
    linarith
  let HB : (S → G) → ℝ := fun ω ↦ ∑ s ∈ B, gibbsFluctProj μ W s f ω
  have hHB : Measure.Obs HB (∑ _s ∈ B, (Kf + Kf)) :=
    obs_finset_sum B fun s _ ↦ gikl_obs_fluct μ hW s hf
  have hPs_f₀ : ∀ s ∈ B, ∀ ω, gibbsFluctProj μ W s f₀ ω = gibbsFluctProj μ W s f ω := by
    intro s hs ω
    unfold gibbsFluctProj f₀
    rw [gikl_condExp_sub μ hW s hf hces ω, gikl_condExp_condExpSub_mem μ hW B hs ω]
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
      have sa := gikl_fluct_self_adj μ hW s hf₀ hf₀
      exact sa.2.symm.trans sa.1
    rw [Finset.sum_congr rfl hterm,
      ← gibbs_finset_sum B hW (fun s _ ↦ obs_mul hf₀ (gikl_obs_fluct μ hW s hf))]
    congr 1
    funext ω
    exact (Finset.mul_sum B (fun s ↦ gibbsFluctProj μ W s f ω) (f₀ ω)).symm
  set D_B := ∑ s ∈ B, Measure.gibbs μ W (fun ω ↦ (gibbsFluctProj μ W s f ω) ^ 2)
  have hDB_nn : 0 ≤ D_B := Finset.sum_nonneg fun s _ ↦
    gibbs_nonneg hW (obs_sq (gikl_obs_fluct μ hW s hf)) (fun _ ↦ sq_nonneg _)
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

private lemma gikl_heatBath_poincare_of_subspace_operatorSq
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
    rw [gikl_condExp_sub μ hW s hh (obs_const μh) ω]
    have hc : Measure.condExp μ W s (fun _ ↦ μh) ω = μh := by
      unfold Measure.condExp
      rw [MeasureTheory.integral_mul_const, Measure.cond_integral (μ := μ) hW s ω, one_mul]
    rw [hc]; ring
  have hvar_u : gibbsVar μ W h = Measure.gibbs μ W (fun ω ↦ u ω ^ 2) := rfl
  rw [hvar_u, ← hdir_u]
  have hDu_nn : 0 ≤ heatBathDirichlet μ W u := Finset.sum_nonneg fun s _ ↦
    gibbs_nonneg hW (obs_sq (gikl_obs_fluct μ hW s hu)) (fun _ ↦ sq_nonneg _)
  rcases eq_or_lt_of_le hDu_nn with hDu0 | hDu_pos
  · have hcrude := gikl_gibbsVar_le_crude_dirichlet μ hW hu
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
      fun hg ↦ obs_finset_sum Finset.univ fun s _ ↦ gikl_obs_fluct μ hW s hg
    have hH_upper : ∀ {g : (S → G) → ℝ} {Kg : ℝ} (hg : Measure.Obs g Kg),
        Measure.gibbs μ W (fun ω ↦ (H_op g ω) ^ 2) ≤ NS * heatBathDirichlet μ W g := by
      intro g Kg hg
      have hpt : ∀ ω, (H_op g ω) ^ 2 ≤ NS * ∑ s : S, (gibbsFluctProj μ W s g ω) ^ 2 := fun ω ↦ by
        simpa [H_op, NS] using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset S))
          (f := fun s ↦ gibbsFluctProj μ W s g ω)
      have hobsR := obs_smul NS (obs_finset_sum Finset.univ fun s _ ↦
        obs_sq (gikl_obs_fluct μ hW s hg))
      have hnn := gibbs_nonneg (μ := μ) hW (obs_sub hobsR (obs_sq (hH_obs hg)))
        fun ω ↦ sub_nonneg.mpr (hpt ω)
      rw [Measure.gibbs_sub (μ := μ) hW hobsR (obs_sq (hH_obs hg)),
        gibbs_smul NS W _,
        gibbs_finset_sum Finset.univ hW (fun s _ ↦ obs_sq (gikl_obs_fluct μ hW s hg))] at hnn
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
        have sa := gikl_fluct_self_adj μ hW s hf hg
        exact sa.2.symm.trans sa.1
      have hterm2 : ∀ s : S,
          Measure.gibbs μ W (fun ω ↦ f ω * gibbsFluctProj μ W s g ω) =
            Measure.gibbs μ W (fun ω ↦ gibbsFluctProj μ W s f ω * g ω) := fun s ↦
        (gikl_fluct_self_adj μ hW s hf hg).1.symm
      have h1 : (∑ s : S, Measure.gibbs μ W
          (fun ω ↦ gibbsFluctProj μ W s f ω * gibbsFluctProj μ W s g ω)) =
          Measure.gibbs μ W (fun ω ↦ f ω * H_op g ω) := by
        simp_rw [hterm1, ← gibbs_finset_sum Finset.univ hW
          (fun s _ ↦ obs_mul hf (gikl_obs_fluct μ hW s hg))]
        congr 1; funext ω; exact (Finset.mul_sum Finset.univ _ (f ω)).symm
      have h2 : Measure.gibbs μ W (fun ω ↦ f ω * H_op g ω) =
          Measure.gibbs μ W (fun ω ↦ H_op f ω * g ω) := by
        rw [← h1]
        simp_rw [hterm1, hterm2]
        rw [← gibbs_finset_sum Finset.univ hW
          (fun s _ ↦ obs_mul (gikl_obs_fluct μ hW s hf) hg)]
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
        gibbs_nonneg hW (obs_sq (gikl_obs_fluct μ hW s hg)) (fun _ ↦ sq_nonneg _)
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
      rw [gikl_condExp_sub μ hW s hf (obs_smul c hg) ω, gikl_condExp_smul μ W s c g ω]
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
    have hm_le_M : m ≤ M :=
      (hW.lo (fun _ ↦ Classical.arbitrary G)).trans (hW.hi (fun _ ↦ Classical.arbitrary G))
    have hM_pos : 0 < M := lt_of_lt_of_le hW.mpos hm_le_M
    have hr_l2_le : ∀ k : ℕ,
        Measure.gibbs μ W (fun ω ↦ (T^[k] u ω) ^ 2) ≤
          (M / m) ^ 2 * heatBathDirichlet μ W u * q ^ k := by
      intro k
      have hcr := gikl_gibbsVar_le_crude_dirichlet μ hW (hr_obs k)
      have hvk : gibbsVar μ W (T^[k] u) = Measure.gibbs μ W (fun ω ↦ (T^[k] u ω) ^ 2) := by
        unfold gibbsVar; rw [hr_mean k]; simp_rw [sub_zero]
      rw [hvk] at hcr
      calc Measure.gibbs μ W (fun ω ↦ (T^[k] u ω) ^ 2)
          ≤ (M / m) ^ 2 * (q ^ k * heatBathDirichlet μ W u) :=
            hcr.trans (mul_le_mul_of_nonneg_left (hD_pow k) (sq_nonneg _))
        _ = (M / m) ^ 2 * heatBathDirichlet μ W u * q ^ k := by ring
    let v_seq : ℕ → (S → G) → ℝ := fun k ω ↦
      NS⁻¹ * ∑ j ∈ Finset.range k, T^[j] u ω
    have hv_obs : ∀ k : ℕ, Measure.Obs (v_seq k) (|NS⁻¹| * ∑ _j ∈ Finset.range k, (Kh + |μh|)) :=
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
              (obs_sq (obs_add (obs_smul t (gikl_obs_fluct μ hW s hvk))
                (gikl_obs_fluct μ hW s hu))) (fun _ ↦ sq_nonneg _)
          have hterm : ∀ s : S, Measure.gibbs μ W
              (fun ω ↦ (t * gibbsFluctProj μ W s vk ω + gibbsFluctProj μ W s u ω) ^ 2) =
              t ^ 2 * Measure.gibbs μ W (fun ω ↦ (gibbsFluctProj μ W s vk ω) ^ 2) +
                2 * t * Measure.gibbs μ W
                  (fun ω ↦ gibbsFluctProj μ W s vk ω * gibbsFluctProj μ W s u ω) +
                Measure.gibbs μ W (fun ω ↦ (gibbsFluctProj μ W s u ω) ^ 2) := by
            intro s
            have hpvk := gikl_obs_fluct μ hW s hvk
            have hpu := gikl_obs_fluct μ hW s hu
            have hexp : (fun ω ↦ (t * gibbsFluctProj μ W s vk ω + gibbsFluctProj μ W s u ω) ^ 2) =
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
          gibbs_nonneg hW (obs_sq (gikl_obs_fluct μ hW s hvk)) (fun _ ↦ sq_nonneg _)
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
      le_of_tendsto_of_tendsto hLHS_lim hRHS_lim (Filter.Eventually.of_forall hseq_ineq)
    have hU2_nn : 0 ≤ U2 := gibbs_nonneg (μ := μ) hW (obs_sq hu) (fun _ ↦ sq_nonneg _)
    rcases eq_or_lt_of_le hU2_nn with hU2_0 | hU2_pos
    · rw [← hU2_0, mul_zero]; exact hDu_nn
    · have hrew : U2 * (γ * U2) ≤ U2 * heatBathDirichlet μ W u := by linarith
      exact le_of_mul_le_mul_left hrew hU2_pos

private lemma gikl_variableOverlap_subspace_poincare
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
  refine gikl_heatBath_poincare_of_subspace_operatorSq μ hW P hP_sub_const hP_step hP_sum_smul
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
      (obs_sq (obs_add (gikl_obs_fluct μ hW s hg) (gikl_obs_fluct μ hW t hg)))
      (fun _ ↦ sq_nonneg _)
    have hexp : (fun ω ↦ (gibbsFluctProj μ W s g ω + gibbsFluctProj μ W t g ω) ^ 2) =
        fun ω ↦ ((gibbsFluctProj μ W s g ω * gibbsFluctProj μ W s g ω) +
          (gibbsFluctProj μ W t g ω * gibbsFluctProj μ W t g ω)) +
          2 * (gibbsFluctProj μ W s g ω * gibbsFluctProj μ W t g ω) := by
      funext ω; ring
    have hps := gikl_obs_fluct μ hW s hg
    have hpt := gikl_obs_fluct μ hW t hg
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
      obs_mul (gikl_obs_fluct μ hW s hg) (gikl_obs_fluct μ hW t hg))]
    exact Finset.sum_congr rfl fun s _ ↦ gibbs_finset_sum A hW fun t _ ↦
      obs_mul (gikl_obs_fluct μ hW s hg) (gikl_obs_fluct μ hW t hg)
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
            (obs_sq (gikl_obs_fluct μ hW s (gikl_obs_fluct μ hW t hg)))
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
              gibbs_nonneg hW (obs_mul (gikl_obs_fluct μ hW s hg) (gikl_obs_fluct μ hW s hg))
                (fun ω ↦ mul_self_nonneg _)
            have ht_nn : 0 ≤ Ip t t :=
              gibbs_nonneg hW (obs_mul (gikl_obs_fluct μ hW t hg) (gikl_obs_fluct μ hW t hg))
                (fun ω ↦ mul_self_nonneg _)
            linarith
          have h1 : ((Finset.univ.filter fun i : ι ↦ s ∈ B i ∧ t ∈ B i).card : ℝ) * Ip s t ≤
              (n : ℝ) * Ip s t := mul_le_mul_of_nonneg_right hc_le_n hip
          linarith [mul_nonneg hδn_nn hdiag_nn]
        · push Not at hip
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
        gibbs_nonneg hW (obs_mul (gikl_obs_fluct μ hW s hg) (gikl_obs_fluct μ hW s hg))
          (fun ω ↦ mul_self_nonneg _)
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

private def giklPatchLinksAt {N : Fin 4 → ℕ} [∀ ρ, NeZero (N ρ)] (r₀ : ℕ)
    (x : Site4D N) : Finset (Link4D N) :=
  Finset.univ.image fun p : PatchLinkIdx r₀ ↦ ((offsetSite4D x p.1, p.2) : Link4D N)

private lemma gikl_dressedSiteTerm_update_of_not_mem {N : Fin 4 → ℕ} [∀ ρ, NeZero (N ρ)]
    {r₀ : ℕ} (hr₀ : 2 ≤ r₀) {G : Type*} [Group G]
    (s : G → ℝ) (β c_rect : ℝ) (Φ : (PatchLinkIdx r₀ → G) → ℝ)
    (x : Site4D N) {e : Link4D N} (he : e ∉ giklPatchLinksAt r₀ x)
    (U : Link4D N → G) (g : G) :
    dressedSiteTerm s β c_rect Φ x (Function.update U e g) =
      dressedSiteTerm s β c_rect Φ x U := by
  have hr1 : 1 ≤ r₀ := by omega
  have hne_of_mem : ∀ {e' : Link4D N}, e' ∈ giklPatchLinksAt r₀ x → e' ≠ e :=
    fun hmem heq ↦ he (heq ▸ hmem)
  have hbase : ∀ μ : Fin 4, ((x, μ) : Link4D N) ∈ giklPatchLinksAt r₀ x := fun μ ↦ by
    refine Finset.mem_image.mpr ⟨(fun _ ↦ ⟨0, Nat.succ_pos r₀⟩, μ), Finset.mem_univ _, ?_⟩
    exact Prod.ext (funext fun ρ ↦ by simp [offsetSite4D]) rfl
  have hsh1 : ∀ α μ : Fin 4, ((shiftSite4D x α, μ) : Link4D N) ∈ giklPatchLinksAt r₀ x := by
    intro α μ
    let u : Fin 4 → Fin (r₀ + 1) :=
      Function.update (fun _ ↦ ⟨0, Nat.succ_pos r₀⟩) α ⟨1, by omega⟩
    refine Finset.mem_image.mpr ⟨(u, μ), Finset.mem_univ _, Prod.ext (funext fun ρ ↦ ?_) rfl⟩
    by_cases hρ : ρ = α
    · subst hρ; simp [u, offsetSite4D, shiftSite4D]
    · simp [u, hρ, offsetSite4D, shiftSite4D]
  have hsh2 : ∀ α μ : Fin 4,
      ((shiftSite4D (shiftSite4D x α) α, μ) : Link4D N) ∈ giklPatchLinksAt r₀ x := by
    intro α μ
    let u : Fin 4 → Fin (r₀ + 1) :=
      Function.update (fun _ ↦ ⟨0, Nat.succ_pos r₀⟩) α ⟨2, by omega⟩
    refine Finset.mem_image.mpr ⟨(u, μ), Finset.mem_univ _, Prod.ext (funext fun ρ ↦ ?_) rfl⟩
    by_cases hρ : ρ = α
    · subst hρ
      simp only [u, Function.update_self, offsetSite4D, shiftSite4D]
      push_cast; ring
    · simp [u, hρ, offsetSite4D, shiftSite4D]
  have hsh11 : ∀ {α ν : Fin 4}, α ≠ ν → ∀ μ : Fin 4,
      ((shiftSite4D (shiftSite4D x α) ν, μ) : Link4D N) ∈ giklPatchLinksAt r₀ x := by
    intro α ν hne μ
    let u₀ : Fin 4 → Fin (r₀ + 1) :=
      Function.update (fun _ ↦ ⟨0, Nat.succ_pos r₀⟩) α ⟨1, by omega⟩
    let u : Fin 4 → Fin (r₀ + 1) := Function.update u₀ ν ⟨1, by omega⟩
    refine Finset.mem_image.mpr ⟨(u, μ), Finset.mem_univ _, Prod.ext (funext fun ρ ↦ ?_) rfl⟩
    by_cases hρν : ρ = ν
    · subst hρν; simp [u, u₀, hne.symm, offsetSite4D, shiftSite4D]
    · by_cases hρα : ρ = α
      · subst hρα; simp [u, u₀, hρν, offsetSite4D, shiftSite4D]
      · simp [u, u₀, hρν, hρα, offsetSite4D, shiftSite4D]
  have hpatch : patchAt4D r₀ (Function.update U e g) x = patchAt4D r₀ U x := by
    funext p
    unfold patchAt4D
    exact Function.update_of_ne
      (hne_of_mem (Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩)) g U
  unfold dressedSiteTerm
  rw [hpatch]
  congr 1; congr 1
  · congr 1
    refine Finset.sum_congr rfl fun pq _ ↦ congrArg s ?_
    unfold plaquetteHolonomy4D; dsimp only
    rw [Function.update_of_ne (hne_of_mem (hbase pq.1.1)),
      Function.update_of_ne (hne_of_mem (hsh1 pq.1.1 pq.1.2)),
      Function.update_of_ne (hne_of_mem (hsh1 pq.1.2 pq.1.1)),
      Function.update_of_ne (hne_of_mem (hbase pq.1.2))]
  · congr 1
    refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν hν ↦ congrArg s ?_
    have hne_μν : μ ≠ ν := (Finset.mem_erase.mp hν).1.symm
    unfold rect1x2Holonomy4D; dsimp only
    rw [Function.update_of_ne (hne_of_mem (hbase μ)),
      Function.update_of_ne (hne_of_mem (hsh1 μ μ)),
      Function.update_of_ne (hne_of_mem (hsh2 μ ν)),
      Function.update_of_ne (hne_of_mem (hsh11 hne_μν.symm μ)),
      Function.update_of_ne (hne_of_mem (hsh1 ν μ)),
      Function.update_of_ne (hne_of_mem (hbase ν))]

private lemma gikl_dressedCutMid_weight {N : Fin 4 → ℕ} [∀ ρ, NeZero (N ρ)] {r₀ : ℕ}
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : ℕ) {s : G → ℝ} (hs : Continuous s) {b : ℝ} (hb : ∀ g, |s g| ≤ b)
    (β c_rect : ℝ) {Φ : (PatchLinkIdx r₀ → G) → ℝ} (hΦ : Continuous Φ)
    {B_Φ : ℝ} (hΦb : ∀ p, |Φ p| ≤ B_Φ) (τ u : ℝ) :
    ∃ mW MW, Measure.Weight (dressedCutMidBoltzmann4D (N := N) L s β c_rect Φ τ u) mW MW := by
  have hb0 : 0 ≤ b := (abs_nonneg _).trans (hb 1)
  have hBΦ0 : 0 ≤ B_Φ := (abs_nonneg _).trans (hΦb (fun _ ↦ (1 : G)))
  let K_st : ℝ := 6 * b * |β| + 12 * b * |c_rect| + B_Φ
  let M_exp : ℝ := (Fintype.card (Site4D N) : ℝ) * ((|τ| + |u| + 1) * K_st)
  have hcont_sum : Continuous (fun U : Link4D N → G ↦ ∑ x : Site4D N,
      (if isDressedCutSite4D L r₀ x then τ
       else if isDressedMidSite4D L r₀ x then u
       else 1) * dressedSiteTerm s β c_rect Φ x U) :=
    continuous_finsetSum _ fun x _ ↦
      continuous_const.mul (continuous_dressedSiteTerm hs β c_rect hΦ x)
  have hW_meas : Measurable (dressedCutMidBoltzmann4D (N := N) L s β c_rect Φ τ u) :=
    (Real.continuous_exp.comp hcont_sum).measurable
  have hst_bd : ∀ (x : Site4D N) (U : Link4D N → G),
      |dressedSiteTerm s β c_rect Φ x U| ≤ K_st := by
    intro x U
    unfold dressedSiteTerm
    have hc6 : Fintype.card { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } = 6 := by decide
    have hp : |β * ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
        s (plaquetteHolonomy4D U (x, pq))| ≤ 6 * b * |β| := by
      rw [abs_mul]
      have hs6 : |∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
          s (plaquetteHolonomy4D U (x, pq))| ≤ 6 * b := by
        calc |∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, s (plaquetteHolonomy4D U (x, pq))|
            ≤ ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
                |s (plaquetteHolonomy4D U (x, pq))| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, b := Finset.sum_le_sum fun _ _ ↦ hb _
          _ = 6 * b := by rw [Finset.sum_const, Finset.card_univ, hc6, nsmul_eq_mul]; ring
      nlinarith [abs_nonneg β]
    have hr : |c_rect * ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ,
        s (rect1x2Holonomy4D U x μ ν)| ≤ 12 * b * |c_rect| := by
      rw [abs_mul]
      have hμ_le : ∀ μ : Fin 4,
          |∑ ν ∈ Finset.univ.erase μ, s (rect1x2Holonomy4D U x μ ν)| ≤ 3 * b := fun μ ↦ by
        have hc3 : (Finset.univ.erase μ).card = 3 := by fin_cases μ <;> decide
        calc |∑ ν ∈ Finset.univ.erase μ, s (rect1x2Holonomy4D U x μ ν)|
            ≤ ∑ ν ∈ Finset.univ.erase μ, |s (rect1x2Holonomy4D U x μ ν)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _ν ∈ Finset.univ.erase μ, b := Finset.sum_le_sum fun _ _ ↦ hb _
          _ = 3 * b := by rw [Finset.sum_const, hc3, nsmul_eq_mul]; ring
      have hs12 : |∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ,
          s (rect1x2Holonomy4D U x μ ν)| ≤ 12 * b := by
        calc |∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ, s (rect1x2Holonomy4D U x μ ν)|
            ≤ ∑ μ : Fin 4, |∑ ν ∈ Finset.univ.erase μ, s (rect1x2Holonomy4D U x μ ν)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _μ : Fin 4, (3 * b) := Finset.sum_le_sum fun μ _ ↦ hμ_le μ
          _ = 12 * b := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      nlinarith [abs_nonneg c_rect]
    have hφ := hΦb (patchAt4D r₀ U x)
    calc |β * _ + c_rect * _ + Φ (patchAt4D r₀ U x)|
        ≤ |β * _ + c_rect * _| + |Φ (patchAt4D r₀ U x)| := abs_add_le _ _
      _ ≤ |β * _| + |c_rect * _| + |Φ (patchAt4D r₀ U x)| := add_le_add (abs_add_le _ _) le_rfl
      _ ≤ K_st := by dsimp [K_st]; linarith only [hp, hr, hφ]
  have hsum_bd : ∀ U : Link4D N → G,
      |∑ x : Site4D N,
        (if isDressedCutSite4D L r₀ x then τ
         else if isDressedMidSite4D L r₀ x then u
         else 1) * dressedSiteTerm s β c_rect Φ x U| ≤ M_exp := by
    intro U
    calc |∑ x : Site4D N, _ * dressedSiteTerm s β c_rect Φ x U|
        ≤ ∑ x : Site4D N, |_ * dressedSiteTerm s β c_rect Φ x U| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x : Site4D N, ((|τ| + |u| + 1) * K_st) := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          rw [abs_mul]
          have hcoeff : |if isDressedCutSite4D L r₀ x then τ
              else if isDressedMidSite4D L r₀ x then u else 1| ≤ |τ| + |u| + 1 := by
            split_ifs
            · linarith [abs_nonneg u]
            · linarith [abs_nonneg τ]
            · rw [abs_one]; linarith [abs_nonneg τ, abs_nonneg u]
          exact mul_le_mul hcoeff (hst_bd x U) (abs_nonneg _) (by positivity)
      _ = M_exp := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact ⟨Real.exp (-M_exp), Real.exp M_exp, hW_meas, Real.exp_pos _,
    fun U ↦ Real.exp_le_exp.mpr (abs_le.mp (hsum_bd U)).1,
    fun U ↦ Real.exp_le_exp.mpr (abs_le.mp (hsum_bd U)).2⟩

/-- **`GIKL3` (`knabe_gaugeInv_dressedCutMid_poincare_of_interiorGaugeInv_patch_gap`).**
    Repaired 4D gauge-invariant Knabe–Lemm bridge (curing Conviction H-2): if every `m⁴`-cube patch
    `dressedCubePatch4D m x₀` (`2 ≤ r₀ < m ≤ N ρ`) satisfies the frozen-boundary Poincaré inequality
    with constant `Γ_m` **solely on `IsInteriorPatchGaugeInvariant m x₀ g`**, and
    `0 < Γ_m - 4 * r₀ * (4 * (r₀ + 1)^8) / m`, then that `N`-independent constant lower-bounds the
    global heat-bath Poincaré gap on `IsGaugeInvariantObs f`. -/
theorem knabe_gaugeInv_dressedCutMid_poincare_of_interiorGaugeInv_patch_gap
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ ρ, NeZero (N ρ)]
    {L r₀ m : ℕ} (hr₀ : 2 ≤ r₀) (hrm : r₀ < m) (hmN : ∀ ρ : Fin 4, m ≤ N ρ)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h x : G, s (h * x * h⁻¹) = s x)
    {b : ℝ} (hb : ∀ g, |s g| ≤ b)
    (β c_rect : ℝ) {Φ : (PatchLinkIdx r₀ → G) → ℝ} (hΦ : Continuous Φ)
    (hΦ_gi : IsPatchGaugeInvariant Φ) {B_Φ : ℝ} (hΦb : ∀ p, |Φ p| ≤ B_Φ) (τ u : ℝ)
    {Γ_m : ℝ}
    (hpatch_gi : ∀ (x₀ : Site4D N) (ω : Link4D N → G)
      {g : (dressedCubePatch4D m x₀ → G) → ℝ} {Kg : ℝ},
      Measure.Obs g Kg → IsInteriorPatchGaugeInvariant m x₀ g →
      Γ_m * gibbsVar (probHaar G)
          (fun σ : dressedCubePatch4D m x₀ → G ↦
            dressedCutMidBoltzmann4D (N := N) L s β c_rect Φ τ u (patchUpdate ω σ)) g ≤
        heatBathDirichlet (probHaar G)
          (fun σ : dressedCubePatch4D m x₀ → G ↦
            dressedCutMidBoltzmann4D (N := N) L s β c_rect Φ τ u (patchUpdate ω σ)) g)
    (hγ₀_pos : 0 < Γ_m - 4 * (r₀ : ℝ) * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) / (m : ℝ))
    {f : (Link4D N → G) → ℝ} {Kf : ℝ} (hf : Measure.Obs f Kf) (hf_gi : IsGaugeInvariantObs f) :
    (Γ_m - 4 * (r₀ : ℝ) * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) / (m : ℝ)) *
      gibbsVar (probHaar G) (dressedCutMidBoltzmann4D (N := N) L s β c_rect Φ τ u) f ≤
      heatBathDirichlet (probHaar G) (dressedCutMidBoltzmann4D (N := N) L s β c_rect Φ τ u) f := by
  classical
  let _ : Nonempty (Link4D N) := ⟨(fun _ ↦ 0, 0)⟩
  set W := dressedCutMidBoltzmann4D (N := N) L s β c_rect Φ τ u
  have hW_gi : IsGaugeInvariantObs W :=
    isGaugeInvariantObs_dressedCutMidBoltzmann4D L hs_conj β c_rect hΦ_gi τ u
  obtain ⟨mW, MW, hW⟩ := gikl_dressedCutMid_weight (N := N) L hs hb β c_rect hΦ hΦb τ u
  have hm_pos : 0 < m := by omega
  have hm_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hΓ_nn : 0 ≤ Γ_m := by
    have hpen_nn : 0 ≤ 4 * (r₀ : ℝ) * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) / (m : ℝ) := by positivity
    linarith
  have hcov_one : ∀ e : Link4D N,
      (Finset.univ.filter fun x₀ : Site4D N ↦ e ∈ dressedCubePatch4D m x₀).card = m ^ 4 := by
    intro e
    let back : (Fin 4 → Fin m) → Site4D N := fun v ρ ↦ e.1 ρ - ((v ρ).val : ZMod (N ρ))
    have hback_inj : Function.Injective back := by
      intro v₁ v₂ heq
      funext ρ
      have hρ := congrFun heq ρ
      dsimp [back] at hρ
      have hcast : ((v₁ ρ).val : ZMod (N ρ)) = ((v₂ ρ).val : ZMod (N ρ)) :=
        sub_right_injective hρ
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
  let Z_of : Link4D N → Finset (Site4D N) :=
    fun e ↦ Finset.univ.filter fun z ↦ e ∈ giklPatchLinksAt r₀ z
  let N_int : Link4D N → Finset (Link4D N) :=
    fun e ↦ (Z_of e).biUnion (giklPatchLinksAt r₀)
  have hnonint_of_disj : ∀ e₁ e₂ : Link4D N, e₁ ≠ e₂ → e₂ ∉ N_int e₁ →
      NonInteractingPair W e₁ e₂ := by
    intro e₁ e₂ hne hnot
    refine ⟨hne, fun ω x y ↦ ?_⟩
    let term : Site4D N → (Link4D N → G) → ℝ := fun z U ↦
      (if isDressedCutSite4D L r₀ z then τ
       else if isDressedMidSite4D L r₀ z then u
       else 1) * dressedSiteTerm s β c_rect Φ z U
    let S₁ : Finset (Site4D N) := Z_of e₁
    let S₂ : Finset (Site4D N) := Finset.univ.filter fun z ↦ e₁ ∉ giklPatchLinksAt r₀ z
    have hsplit : ∀ U : Link4D N → G,
        W U = Real.exp (∑ z ∈ S₁, term z U) * Real.exp (∑ z ∈ S₂, term z U) := by
      intro U
      dsimp [W]
      unfold dressedCutMidBoltzmann4D
      rw [← Real.exp_add]
      congr 1
      have hp := (Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
        (p := fun z : Site4D N ↦ e₁ ∈ giklPatchLinksAt r₀ z) (f := fun z ↦ term z U)).symm
      dsimp only [S₁, S₂, Z_of, term] at hp ⊢
      linarith only [hp]
    have hS₂_inv : ∀ (U₀ : Link4D N → G) (g : G),
        Real.exp (∑ z ∈ S₂, term z (Function.update U₀ e₁ g)) =
          Real.exp (∑ z ∈ S₂, term z U₀) := by
      intro U₀ g
      congr 1
      refine Finset.sum_congr rfl fun z hz ↦ ?_
      dsimp only [term]
      rw [gikl_dressedSiteTerm_update_of_not_mem hr₀ s β c_rect Φ z
        (Finset.mem_filter.mp hz).2 U₀ g]
    have hS₁_inv : ∀ (U₀ : Link4D N → G) (g : G),
        Real.exp (∑ z ∈ S₁, term z (Function.update U₀ e₂ g)) =
          Real.exp (∑ z ∈ S₁, term z U₀) := by
      intro U₀ g
      congr 1
      refine Finset.sum_congr rfl fun z hz ↦ ?_
      have hz_not2 : e₂ ∉ giklPatchLinksAt r₀ z := fun hm2 ↦
        hnot (Finset.mem_biUnion.mpr ⟨z, hz, hm2⟩)
      dsimp only [term]
      rw [gikl_dressedSiteTerm_update_of_not_mem hr₀ s β c_rect Φ z hz_not2 U₀ g]
    have hcomm_upd : Function.update (Function.update ω e₁ x) e₂ y =
        Function.update (Function.update ω e₂ y) e₁ x :=
      Function.update_comm hne x y ω
    rw [hsplit (Function.update (Function.update ω e₁ x) e₂ y), hsplit ω,
      hsplit (Function.update ω e₁ x), hsplit (Function.update ω e₂ y),
      hS₁_inv (Function.update ω e₁ x) y, hS₁_inv ω y,
      hcomm_upd, hS₂_inv (Function.update ω e₂ y) x, hS₂_inv ω x]
    ring
  have hdeg_sub : ∀ e₁ e₂ : Link4D N, e₁ ≠ e₂ → ¬ NonInteractingPair W e₁ e₂ →
      e₂ ∈ N_int e₁ := by
    intro e₁ e₂ hne hni
    by_contra hnot
    exact hni (hnonint_of_disj e₁ e₂ hne hnot)
  have hdeg_card : ∀ e : Link4D N, (N_int e).card ≤ 4 * (r₀ + 1) ^ 8 := by
    intro e
    have hZ_le : (Z_of e).card ≤ (r₀ + 1) ^ 4 := by
      let back : (Fin 4 → Fin (r₀ + 1)) → Site4D N :=
        fun v ρ ↦ e.1 ρ - ((v ρ).val : ZMod (N ρ))
      have hsub : Z_of e ⊆ Finset.univ.image back := by
        intro z hz
        obtain ⟨p, _, hp⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hz).2
        have hx := (Prod.ext_iff.mp hp).1
        refine Finset.mem_image.mpr ⟨p.1, Finset.mem_univ _, funext fun ρ ↦ ?_⟩
        have hρ := congrFun hx ρ
        simp only [offsetSite4D, back] at hρ ⊢
        rw [← hρ, add_sub_cancel_right]
      calc (Z_of e).card
          ≤ (Finset.univ.image back).card := Finset.card_le_card hsub
        _ ≤ (Finset.univ : Finset (Fin 4 → Fin (r₀ + 1))).card := Finset.card_image_le
        _ = (r₀ + 1) ^ 4 := by
            rw [Finset.card_univ, Fintype.card_pi, Finset.prod_const,
              Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
    have hP_le : ∀ z : Site4D N, (giklPatchLinksAt r₀ z).card ≤ 4 * (r₀ + 1) ^ 4 := fun z ↦ by
      calc (giklPatchLinksAt r₀ z).card
          ≤ (Finset.univ : Finset (PatchLinkIdx r₀)).card := Finset.card_image_le
        _ = 4 * (r₀ + 1) ^ 4 := by
            rw [Finset.card_univ, Fintype.card_prod, Fintype.card_pi, Finset.prod_const,
              Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
            ring
    calc (N_int e).card
        ≤ ∑ z ∈ Z_of e, (giklPatchLinksAt r₀ z).card := Finset.card_biUnion_le
      _ ≤ ∑ _z ∈ Z_of e, (4 * (r₀ + 1) ^ 4) := Finset.sum_le_sum fun z _ ↦ hP_le z
      _ = (Z_of e).card * (4 * (r₀ + 1) ^ 4) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (r₀ + 1) ^ 4 * (4 * (r₀ + 1) ^ 4) := Nat.mul_le_mul_right _ hZ_le
      _ = 4 * (r₀ + 1) ^ 8 := by ring
  have hcov_int_lo : ∀ e₁ e₂ : Link4D N, e₁ ≠ e₂ → ¬ NonInteractingPair W e₁ e₂ →
      (m - r₀) ^ 4 ≤
        (Finset.univ.filter fun x₀ : Site4D N ↦
          e₁ ∈ dressedCubePatch4D m x₀ ∧ e₂ ∈ dressedCubePatch4D m x₀).card := by
    intro e₁ e₂ hne hni
    have hmem := hdeg_sub e₁ e₂ hne hni
    obtain ⟨z, hz1, hz2⟩ := Finset.mem_biUnion.mp hmem
    obtain ⟨p₁, _, hp₁⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hz1).2
    obtain ⟨p₂, _, hp₂⟩ := Finset.mem_image.mp hz2
    have hx1 : ∀ ρ, e₁.1 ρ = z ρ + ((p₁.1 ρ).val : ZMod (N ρ)) :=
      fun ρ ↦ (congrFun (Prod.ext_iff.mp hp₁).1 ρ).symm
    have hx2 : ∀ ρ, e₂.1 ρ = z ρ + ((p₂.1 ρ).val : ZMod (N ρ)) :=
      fun ρ ↦ (congrFun (Prod.ext_iff.mp hp₂).1 ρ).symm
    let shiftBack : (Fin 4 → Fin (m - r₀)) → Site4D N :=
      fun w ρ ↦ z ρ - ((w ρ).val : ZMod (N ρ))
    have hsb_inj : Function.Injective shiftBack := by
      intro w₁ w₂ heq
      funext ρ
      have hρ := congrFun heq ρ
      dsimp [shiftBack] at hρ
      have hcast : ((w₁ ρ).val : ZMod (N ρ)) = ((w₂ ρ).val : ZMod (N ρ)) :=
        sub_right_injective hρ
      have hv := congrArg ZMod.val hcast
      have hlt1 : (w₁ ρ).val < N ρ := lt_of_lt_of_le (w₁ ρ).isLt ((Nat.sub_le m r₀).trans (hmN ρ))
      have hlt2 : (w₂ ρ).val < N ρ := lt_of_lt_of_le (w₂ ρ).isLt ((Nat.sub_le m r₀).trans (hmN ρ))
      rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv
      exact Fin.ext hv
    have himg_sub : Finset.univ.image shiftBack ⊆
        Finset.univ.filter fun x₀ : Site4D N ↦
          e₁ ∈ dressedCubePatch4D m x₀ ∧ e₂ ∈ dressedCubePatch4D m x₀ := by
      intro x₀ hx₀
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hx₀
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · let u₁ : Fin 4 → Fin m := fun ρ ↦ ⟨(w ρ).val + (p₁.1 ρ).val, by
          have := (w ρ).isLt; have := (p₁.1 ρ).isLt; omega⟩
        refine Finset.mem_image.mpr
          ⟨(u₁, e₁.2), Finset.mem_univ _, Prod.ext (funext fun ρ ↦ ?_) rfl⟩
        dsimp [shiftBack, u₁]
        rw [hx1 ρ, Nat.cast_add]; ring
      · let u₂ : Fin 4 → Fin m := fun ρ ↦ ⟨(w ρ).val + (p₂.1 ρ).val, by
          have := (w ρ).isLt; have := (p₂.1 ρ).isLt; omega⟩
        refine Finset.mem_image.mpr
          ⟨(u₂, e₂.2), Finset.mem_univ _, Prod.ext (funext fun ρ ↦ ?_) rfl⟩
        dsimp [shiftBack, u₂]
        rw [hx2 ρ, Nat.cast_add]; ring
    calc (m - r₀) ^ 4
        = (Finset.univ : Finset (Fin 4 → Fin (m - r₀))).card := by
            rw [Finset.card_univ, Fintype.card_pi, Finset.prod_const,
              Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
      _ = (Finset.univ.image shiftBack).card := (Finset.card_image_of_injective _ hsb_inj).symm
      _ ≤ (Finset.univ.filter fun x₀ : Site4D N ↦
            e₁ ∈ dressedCubePatch4D m x₀ ∧ e₂ ∈ dressedCubePatch4D m x₀).card :=
          Finset.card_le_card himg_sub
  have hdiff_pow4 : ((m ^ 4 - (m - r₀) ^ 4 : ℕ) : ℝ) ≤ 4 * (r₀ : ℝ) * (m : ℝ) ^ 3 := by
    have hle_pow : (m - r₀) ^ 4 ≤ m ^ 4 := Nat.pow_le_pow_left (Nat.sub_le m r₀) 4
    rw [Nat.cast_sub hle_pow, Nat.cast_pow, Nat.cast_pow]
    set a : ℝ := ((m - r₀ : ℕ) : ℝ)
    have ha_nn : 0 ≤ a := Nat.cast_nonneg _
    have hr_nn : (0 : ℝ) ≤ (r₀ : ℝ) := Nat.cast_nonneg r₀
    have hm_sum : (m : ℝ) = a + (r₀ : ℝ) := by
      dsimp [a]; exact_mod_cast (Nat.sub_add_cancel hrm.le).symm
    have ha_le : a ≤ (m : ℝ) := by linarith [hr_nn]
    have hfac : (m : ℝ) ^ 4 - a ^ 4 =
        (r₀ : ℝ) * ((m : ℝ) ^ 3 + (m : ℝ) ^ 2 * a + (m : ℝ) * a ^ 2 + a ^ 3) := by
      rw [hm_sum]; ring
    have ht2 : (m : ℝ) ^ 2 * a ≤ (m : ℝ) ^ 3 := by nlinarith [sq_nonneg (m : ℝ)]
    have ht3 : (m : ℝ) * a ^ 2 ≤ (m : ℝ) ^ 3 := by
      have ha2 : a ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ ha_nn ha_le 2
      nlinarith [hm_r]
    have ht4 : a ^ 3 ≤ (m : ℝ) ^ 3 := pow_le_pow_left₀ ha_nn ha_le 3
    rw [hfac]
    nlinarith [hr_nn]
  set D_int : ℕ := 4 * (r₀ + 1) ^ 8
  have hD_cast : (D_int : ℝ) = 4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8 := by dsimp [D_int]; push_cast; ring
  have hpen_cmp : ((m ^ 4 - (m - r₀) ^ 4 : ℕ) : ℝ) * (D_int : ℝ) / ((m ^ 4 : ℕ) : ℝ) ≤
      4 * (r₀ : ℝ) * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) / (m : ℝ) := by
    rw [Nat.cast_pow, hD_cast]
    have hm4_pos : 0 < (m : ℝ) ^ 4 := pow_pos hm_r 4
    rw [div_le_div_iff₀ hm4_pos hm_r]
    have h1 := mul_le_mul_of_nonneg_right hdiff_pow4
      (by positivity : 0 ≤ 4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8)
    have h2 := mul_le_mul_of_nonneg_right h1 hm_r.le
    linarith [show (4 * (r₀ : ℝ) * (m : ℝ) ^ 3) * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) * (m : ℝ) =
      4 * (r₀ : ℝ) * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) * (m : ℝ) ^ 4 by ring]
  have hγ_raw_pos : 0 < Γ_m -
      ((m ^ 4 - (m - r₀) ^ 4 : ℕ) : ℝ) * (D_int : ℝ) / ((m ^ 4 : ℕ) : ℝ) := by
    linarith
  have hpatch_op : ∀ (x₀ : Site4D N) {g : (Link4D N → G) → ℝ} {Kg : ℝ},
      Measure.Obs g Kg → IsGaugeInvariantObs g →
      Γ_m * (∑ s ∈ dressedCubePatch4D m x₀,
        Measure.gibbs (probHaar G) W (fun ω ↦ (gibbsFluctProj (probHaar G) W s g ω) ^ 2)) ≤
      Measure.gibbs (probHaar G) W
        (fun ω ↦ (∑ s ∈ dressedCubePatch4D m x₀, gibbsFluctProj (probHaar G) W s g ω) ^ 2) :=
    fun x₀ {_ _} hg hg_gi ↦
      gikl_patch_operatorSq_of_pointwise (probHaar G) hW (dressedCubePatch4D m x₀) hΓ_nn hg
        fun ω ↦ hpatch_gi x₀ ω (gikl_obs_patchUpdate hg (dressedCubePatch4D m x₀) ω)
          (isInteriorPatchGaugeInvariant_patchUpdate_of_global m x₀ hg_gi ω)
  have hknabe := gikl_variableOverlap_subspace_poincare (probHaar G) hW
    IsGaugeInvariantObs
    (fun {g} c hg γ U ↦ by dsimp; rw [hg γ U])
    (fun {g} hg ↦ (isGaugeInvariantObs_heatBathStep_iter hW_gi hg).2.2.1 hg)
    (fun k c fn hfn γ U ↦ congrArg (c * ·) (Finset.sum_congr rfl fun j _ ↦ hfn j γ U))
    (dressedCubePatch4D m) N_int (Nat.one_le_pow 4 m hm_pos)
    hcov_one hcov_int_lo hdeg_sub hdeg_card hpatch_op hγ_raw_pos hf hf_gi
  have hvar_nn : 0 ≤ gibbsVar (probHaar G) W f := by
    unfold gibbsVar
    exact gibbs_nonneg (μ := probHaar G) hW (obs_sq (obs_sub hf (obs_const _)))
      (fun _ ↦ sq_nonneg _)
  have hγ_le : Γ_m - 4 * (r₀ : ℝ) * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) / (m : ℝ) ≤
      Γ_m - ((m ^ 4 - (m - r₀) ^ 4 : ℕ) : ℝ) * (D_int : ℝ) / ((m ^ 4 : ℕ) : ℝ) := by
    linarith
  exact (mul_le_mul_of_nonneg_right hγ_le hvar_nn).trans hknabe

/-! ## Section 4 (`GIKL4`): 4D `O(m_patch⁻¹)` Lemm Exit Closure and Trajectory-Scoped Weld -/

/-- **`GIKL4` (`exists_logExitRadius_and_side_for_lemmKnabe`).**
    Repaired 4D joint parameter closure (`DOSSIER_H` §3.3 Repair 2): selects `r_exit = O(ln M₀)`
    (`≥ sharpSiteReblockRadius = 2081`), `M₀ ≥ M_base`, and `m_patch = M₀ / 2 - 1` (`r_exit <
    m_patch`) so that long-polymer tail (`≤ 1 / 2560`), wrapping `L¹` (`≤ 1 / 5120`), the **proved
    4D `4 * r_exit * Δ_r / m_patch < Γ_gap` Lemm/`KHIC` margin**, and both `CSXD3c` sublinear
    Lieb–Robinson bounds hold simultaneously with **zero unproved 4D `O(m_patch⁻²)` hypothesis**. -/
theorem exists_logExitRadius_and_side_for_lemmKnabe
    {κ_0 κ_wrap δ_site C_wrap Γ_gap b β_hi C_rect B_Φ : ℝ}
    (hκ0 : 0 < κ_0) (hκw : 0 < κ_wrap)
    (hδ : 0 ≤ δ_site) (hCw : 0 ≤ C_wrap) (hΓ : 0 < Γ_gap)
    (hb : 0 ≤ b) (hβ : 0 ≤ β_hi) (hcr : 0 ≤ C_rect) (hBΦ : 0 ≤ B_Φ)
    (M_base : ℕ) :
    ∃ (r_exit m_patch M₀ : ℕ),
      M_base ≤ M₀ ∧
      sharpSiteReblockRadius ≤ r_exit ∧
      3 * r_exit + 1 ≤ M₀ ∧
      m_patch = M₀ / 2 - 1 ∧
      r_exit < m_patch ∧
      m_patch + 1 ≤ M₀ ∧
      16 * (M₀ : ℝ) ^ 4 * (2 * δ_site) * Real.exp (-κ_0 * ((r_exit + 1 : ℕ) : ℝ)) ≤
        1 / 2560 ∧
      8 * Real.log 2 ≤ κ_wrap * (M₀ : ℝ) ∧
      16 * C_wrap * (M₀ : ℝ) ^ 4 * Real.exp (-κ_wrap * (M₀ : ℝ) / 2) /
          (1 - Real.exp (-2)) ≤ 1 / 5120 ∧
      4 * (r_exit : ℝ) * (4 * ((r_exit + 1 : ℕ) : ℝ) ^ 8) / (m_patch : ℝ) < Γ_gap ∧
      (∀ ⦃β_eff c_rect : ℝ⦄, |β_eff| ≤ β_hi → |c_rect| ≤ C_rect →
        let Δ_r := 4 * ((r_exit + 1 : ℕ) : ℝ) ^ 8
        let γ_LK := Γ_gap - 4 * (r_exit : ℝ) * Δ_r / (m_patch : ℝ)
        500 * (r_exit : ℝ) * Δ_r *
          Real.log (Real.exp 1 +
            (r_exit : ℝ) * (6 * b * |β_eff| + 12 * b * |c_rect| + B_Φ) * (M₀ : ℝ) ^ 3) ≤
            (M₀ : ℝ) ∧
        1000 * (r_exit : ℝ) * Δ_r *
          Real.log (Real.exp 1 +
            (r_exit : ℝ) * (6 * b * |β_eff| + 12 * b * |c_rect| + B_Φ) * (M₀ : ℝ) ^ 3) /
            (M₀ : ℝ) ≤ γ_LK) := by
  obtain ⟨r_exit, _m_old, M₀, hM_max, hr_ge_sharp, h3r_le, _, hlong, hwrap8, hwrap_l1, _, hlr⟩ :=
    exists_logExitRadius_and_side_for_mandatoryCover hκ0 hκw hδ hCw (le_rfl : (0 : ℝ) ≤ 0)
      (half_pos hΓ) hb hβ hcr hBΦ (max M_base 8)
  have hM_base : M_base ≤ M₀ := (le_max_left M_base 8).trans hM_max
  have hr_2081 : 2081 ≤ r_exit := hr_ge_sharp
  let m_patch : ℕ := M₀ / 2 - 1
  have hr_lt_m : r_exit < m_patch := by dsimp [m_patch]; omega
  have hm_le_M : m_patch + 1 ≤ M₀ := by dsimp [m_patch]; omega
  have hm_ge_quarter : (M₀ : ℝ) / 4 ≤ (m_patch : ℝ) := by
    have hnat : M₀ ≤ 4 * m_patch := by dsimp [m_patch]; omega
    have hcast : (M₀ : ℝ) ≤ 4 * (m_patch : ℝ) := by exact_mod_cast hnat
    linarith
  have hM_pos : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast (by omega : 0 < M₀)
  set Δ_r : ℝ := 4 * ((r_exit + 1 : ℕ) : ℝ) ^ 8
  have hΔ_nn : 0 ≤ Δ_r := by positivity
  -- Evaluate `hlr` at `(0, 0)` to bound `16 * r_exit * Δ_r / M₀ ≤ Γ_gap / 2`:
  have hlr0 := (hlr (β_eff := 0) (c_rect := 0) (by simpa using hβ) (by simpa using hcr)).2
  simp only [zero_mul, zero_div, sub_zero] at hlr0
  have hlog0_ge1 : 1 ≤ Real.log (Real.exp 1 +
      (r_exit : ℝ) * (6 * b * |0| + 12 * b * |0| + B_Φ) * (M₀ : ℝ) ^ 3) := by
    have hterm_nn : 0 ≤ (r_exit : ℝ) * (6 * b * |0| + 12 * b * |0| + B_Φ) * (M₀ : ℝ) ^ 3 := by
      positivity
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (Real.exp 1 +
            (r_exit : ℝ) * (6 * b * |0| + 12 * b * |0| + B_Φ) * (M₀ : ℝ) ^ 3) :=
          Real.log_le_log (Real.exp_pos 1) (by linarith [hterm_nn])
  have hpen_half : 4 * (r_exit : ℝ) * Δ_r / (m_patch : ℝ) ≤ Γ_gap / 2 := by
    have h1 : 4 * (r_exit : ℝ) * Δ_r / (m_patch : ℝ) ≤
        4 * (r_exit : ℝ) * Δ_r / ((M₀ : ℝ) / 4) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hm_ge_quarter
    have h2 : 4 * (r_exit : ℝ) * Δ_r / ((M₀ : ℝ) / 4) = 16 * (r_exit : ℝ) * Δ_r / (M₀ : ℝ) := by
      ring
    have h3 : 16 * (r_exit : ℝ) * Δ_r ≤
        1000 * (r_exit : ℝ) * Δ_r * Real.log (Real.exp 1 +
          (r_exit : ℝ) * (6 * b * |0| + 12 * b * |0| + B_Φ) * (M₀ : ℝ) ^ 3) := by
      have hm := mul_le_mul_of_nonneg_left hlog0_ge1
        (by positivity : 0 ≤ 1000 * (r_exit : ℝ) * Δ_r)
      have hrΔ_nn : 0 ≤ (r_exit : ℝ) * Δ_r := by positivity
      linarith
    exact h1.trans (h2.trans_le ((div_le_div_of_nonneg_right h3 hM_pos.le).trans hlr0))
  have hpen_lt : 4 * (r_exit : ℝ) * Δ_r / (m_patch : ℝ) < Γ_gap := by linarith
  refine ⟨r_exit, m_patch, M₀, hM_base, hr_ge_sharp, h3r_le, rfl, hr_lt_m, hm_le_M,
    hlong, hwrap8, hwrap_l1, hpen_lt, fun {β_eff c_rect} hβe hcre ↦ ?_⟩
  obtain ⟨hl1, hl2⟩ := hlr hβe hcre
  simp only [zero_mul, zero_div, sub_zero] at hl2
  exact ⟨hl1, hl2.trans (by linarith [hpen_half])⟩

/-- **`GIKL4` (`mandatoryCover_shooting_and_lemmKnabe_formB`).**
    Trajectory-scoped Layer-1 weld composing `GIKL3` directly on `boxHalf4D M₀` and `boxFull4D M₀`
    with `IMCS4c`: requires `IsInteriorPatchGaugeInvariant m_patch x₀ g` patch Poincaré **only**
    on `(T_exit k)` with the proved 4D margin `Γ_gap - 4 * r₀ * Δ_r / m_patch > 0`, discharging
    `swapDefect4D ≤ 1 / 80` and `cubicDefect ≤ 1 / 120` along `faithfulTwoLoopBetaSchedule`. -/
theorem mandatoryCover_shooting_and_lemmKnabe_formB
    (G_sc : Type*) [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc] [SimplyConnectedSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {r₀ m_patch M₀ : ℕ} [NeZero M₀] (hr₀ : 2 ≤ r₀) (hrm : r₀ < m_patch) (hmM : m_patch ≤ M₀)
    {β_hi C_rect B_Φ Γ_gap : ℝ}
    (hBΦ : 0 ≤ B_Φ)
    (hLK : 4 * (r₀ : ℝ) * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) / (m_patch : ℝ) < Γ_gap)
    (hlen_M₀ : ∀ ⦃β_eff c_rect : ℝ⦄, |β_eff| ≤ β_hi → |c_rect| ≤ C_rect →
      500 * (r₀ : ℝ) * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) *
        Real.log (Real.exp 1 +
          (r₀ : ℝ) * (6 * (d_sc : ℝ) * |β_eff| + 12 * (d_sc : ℝ) * |c_rect| + B_Φ) *
            (M₀ : ℝ) ^ 3) ≤ (M₀ : ℝ) ∧
      1000 * (r₀ : ℝ) * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) *
        Real.log (Real.exp 1 +
          (r₀ : ℝ) * (6 * (d_sc : ℝ) * |β_eff| + 12 * (d_sc : ℝ) * |c_rect| + B_Φ) *
            (M₀ : ℝ) ^ 3) / (M₀ : ℝ) ≤
        Γ_gap - 4 * (r₀ : ℝ) * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) / (m_patch : ℝ))
    {β_sc₀ : ℝ} (hβ_sc₀ : 2 * faithfulOneLoopSlope F_sc ≤ β_sc₀)
    {δβ_sc : ℕ → ℝ} (hδ_sc_lo : ∀ k : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc k)
    (hδ_sc_zero : Tendsto δβ_sc atTop (𝓝 0))
    (as : ℕ → List ℝ) (has_len : ∀ k : ℕ, (as k).length = k)
    (T_exit : ℕ → CoupledL1SchurTheory G_sc r₀ M₀)
    (hT_side : ∀ k : ℕ, (T_exit k).sideTheory =
      GradedBridgeReduction4D.blockAlong G_sc (continuous_charPlaq G_sc F_sc.rep) (as k)
        (GradedBridgeReduction4D.wilsonTheory G_sc (continuous_charPlaq G_sc F_sc.rep)
          (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc k)))
    (hT_splaq : ∀ k : ℕ, (T_exit k).s_plaq = F_sc.wilsonPlaq)
    (hT_tube : ∀ k : ℕ, MandatoryCoverWrappingExitTube G_sc r₀ β_hi C_rect B_Φ (T_exit k))
    (hpatch_half : ∀ (k : ℕ), ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ∀ (x₀ : Site4D (boxHalf4D M₀)) (ω : Link4D (boxHalf4D M₀) → G_sc)
        {g : (dressedCubePatch4D m_patch x₀ → G_sc) → ℝ} {Kg : ℝ},
        Measure.Obs g Kg → IsInteriorPatchGaugeInvariant m_patch x₀ g →
        Γ_gap * gibbsVar (probHaar G_sc)
            (fun σ : dressedCubePatch4D m_patch x₀ → G_sc ↦
              dressedCutMidBoltzmann4D (N := boxHalf4D M₀) M₀
                (T_exit k).s_plaq (T_exit k).β_eff (T_exit k).c_rect (T_exit k).Φ_loc τ u
                (patchUpdate ω σ)) g ≤
          heatBathDirichlet (probHaar G_sc)
            (fun σ : dressedCubePatch4D m_patch x₀ → G_sc ↦
              dressedCutMidBoltzmann4D (N := boxHalf4D M₀) M₀
                (T_exit k).s_plaq (T_exit k).β_eff (T_exit k).c_rect (T_exit k).Φ_loc τ u
                (patchUpdate ω σ)) g)
    (hpatch_full : ∀ (k : ℕ), ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ∀ (x₀ : Site4D (boxFull4D M₀)) (ω : Link4D (boxFull4D M₀) → G_sc)
        {g : (dressedCubePatch4D m_patch x₀ → G_sc) → ℝ} {Kg : ℝ},
        Measure.Obs g Kg → IsInteriorPatchGaugeInvariant m_patch x₀ g →
        Γ_gap * gibbsVar (probHaar G_sc)
            (fun σ : dressedCubePatch4D m_patch x₀ → G_sc ↦
              dressedCutMidBoltzmann4D (N := boxFull4D M₀) M₀
                (T_exit k).s_plaq (T_exit k).β_eff (T_exit k).c_rect (T_exit k).Φ_loc τ u
                (patchUpdate ω σ)) g ≤
          heatBathDirichlet (probHaar G_sc)
            (fun σ : dressedCubePatch4D m_patch x₀ → G_sc ↦
              dressedCutMidBoltzmann4D (N := boxFull4D M₀) M₀
                (T_exit k).s_plaq (T_exit k).β_eff (T_exit k).c_rect (T_exit k).Φ_loc τ u
                (patchUpdate ω σ)) g) :
    ∀ k : ℕ,
      swapDefect4D G_sc F_sc.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc k)
        (TwoLoopRescaledSchedule4D.dyadicConfBase M₀ k) ≤ 1 / 80 ∧
      cubicDefect G_sc F_sc.rep
        (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc k)
        (8 * TwoLoopRescaledSchedule4D.dyadicConfBase M₀ k) ≤ 1 / 120 := by
  have hr₀_pos : (0 : ℝ) < (r₀ : ℝ) := by exact_mod_cast (by omega : 0 < r₀)
  have hm_pos : (0 : ℝ) < (m_patch : ℝ) := by exact_mod_cast (by omega : 0 < m_patch)
  have hm1_pos : (0 : ℝ) < ((m_patch + 1 : ℕ) : ℝ) := by positivity
  let C_GM : ℝ := 4 * ((m_patch + 1 : ℕ) : ℝ) ^ 2 / ((r₀ : ℝ) * (m_patch : ℝ))
  have hpen_eq : C_GM * (r₀ : ℝ) ^ 2 * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) /
      ((m_patch + 1 : ℕ) : ℝ) ^ 2 =
      4 * (r₀ : ℝ) * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) / (m_patch : ℝ) := by
    dsimp [C_GM]
    field_simp [hr₀_pos.ne', hm_pos.ne', hm1_pos.ne']
  have hγ₀_pos : 0 < Γ_gap - 4 * (r₀ : ℝ) * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) / (m_patch : ℝ) :=
    sub_pos.mpr hLK
  have hm_half : ∀ ρ : Fin 4, m_patch ≤ boxHalf4D M₀ ρ := by
    intro ρ; fin_cases ρ <;> simp [boxHalf4D] <;> omega
  have hm_full : ∀ ρ : Fin 4, m_patch ≤ boxFull4D M₀ ρ := by
    intro ρ; fin_cases ρ <;> simp [boxFull4D] <;> omega
  refine mandatoryCover_shooting_and_taperedKnabe_formB G_sc F_sc hr₀ hBΦ
    (C_GM := C_GM) (by rwa [hpen_eq])
    (fun {β_eff c_rect} hβ hcr ↦ by rw [hpen_eq]; exact hlen_M₀ hβ hcr)
    hβ_sc₀ hδ_sc_lo hδ_sc_zero as has_len T_exit hT_side hT_splaq hT_tube
    (fun k τ hτ u hu {f Kf} hf hf_gi ↦ ?_)
    (fun k τ hτ u hu {f Kf} hf hf_gi ↦ ?_)
  · rw [hpen_eq]
    have hs_conj : ∀ h x : G_sc, (T_exit k).s_plaq (h * x * h⁻¹) = (T_exit k).s_plaq x := by
      rw [hT_splaq k]; exact fun h x ↦ charPlaq_conj G_sc F_sc.rep h x
    have hb_k : ∀ g : G_sc, |(T_exit k).s_plaq g| ≤ (d_sc : ℝ) := by
      rw [hT_splaq k]; exact fun g ↦ abs_charPlaq_le_dim G_sc F_sc.rep g
    exact knabe_gaugeInv_dressedCutMid_poincare_of_interiorGaugeInv_patch_gap hr₀ hrm hm_half
      (T_exit k).hs_cont hs_conj hb_k (T_exit k).β_eff (T_exit k).c_rect
      (T_exit k).hΦ_cont (T_exit k).hΦ_gi (hT_tube k).hΦ_bd τ u
      (hpatch_half k τ hτ u hu) hγ₀_pos hf hf_gi
  · rw [hpen_eq]
    have hs_conj : ∀ h x : G_sc, (T_exit k).s_plaq (h * x * h⁻¹) = (T_exit k).s_plaq x := by
      rw [hT_splaq k]; exact fun h x ↦ charPlaq_conj G_sc F_sc.rep h x
    have hb_k : ∀ g : G_sc, |(T_exit k).s_plaq g| ≤ (d_sc : ℝ) := by
      rw [hT_splaq k]; exact fun g ↦ abs_charPlaq_le_dim G_sc F_sc.rep g
    exact knabe_gaugeInv_dressedCutMid_poincare_of_interiorGaugeInv_patch_gap hr₀ hrm hm_full
      (T_exit k).hs_cont hs_conj hb_k (T_exit k).β_eff (T_exit k).c_rect
      (T_exit k).hΦ_cont (T_exit k).hΦ_gi (hT_tube k).hΦ_bd τ u
      (hpatch_full k τ hτ u hu) hγ₀_pos hf hf_gi

/-! ## Section 5 (`GIKL5`): End-to-End 1-Step UV Descent + Shooting + Fixed-`H_exit` Weld -/

/-- **`GIKL5` (`bareWilson_oneStep_and_tower_to_lemmKnabe_unboundedCold`).**
    Wires `IMCS3e` (`multiscale_mandatoryCover_from_bareWilson_descent`) + `IMCS2d`
    (`depthParam_twoLoop_ivt_shooting_exact_exit`) + `GIKL3` so `(UNB)` reduces cleanly to:
    (a) the 1-step UV pushforward hypotheses of `IMCS3e` producing `MandatoryCoverWrappingExitTube`
    at rung `0`, and (b) `IsInteriorPatchGaugeInvariant m_patch x₀ g` patch Poincaré at **one
    single fixed exit coupling `H_exit`** (accommodating depth-dependent transient `(c_rect, Φ_loc,
    K_long)` trajectories without requiring a depth-independent 1D step map `g_s`). -/
theorem bareWilson_oneStep_and_tower_to_lemmKnabe_unboundedCold
    (G_sc : Type*) [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc] [SimplyConnectedSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {r₀ m_patch M₀ p : ℕ} [NeZero M₀]
    (hr₀ : 2 ≤ r₀) (hrm : r₀ < m_patch) (hmM : m_patch ≤ M₀)
    {C_rem C_rect_gen C_short δ_site_max C_wrap κ_wrap β_floor H_exit Γ_gap : ℝ}
    (hδ_site : 0 ≤ δ_site_max)
    (hwrap_cond : 8 * Real.log 2 ≤ κ_wrap * (M₀ : ℝ))
    (hfl : max 2 (max (2 * faithfulOneLoopSlope F_sc)
      (faithfulOneLoopSlope F_sc *
        (2 * polylogDriftEnvelopeConst F_sc p C_rem / faithfulOneLoopSlope F_sc) ^ 2)) ≤ β_floor)
    (hH : faithfulTwoLoopTargetCenter F_sc β_floor +
      (1 / 2 : ℝ) * faithfulOneLoopSlope F_sc ≤ H_exit)
    (hLK : 4 * (r₀ : ℝ) * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) / (m_patch : ℝ) < Γ_gap)
    (hlen_M₀ :
      let c₁ := faithfulOneLoopSlope F_sc
      let C_rect := (8 / 3 : ℝ) * max C_rect_gen 0 / β_floor
      let B_Φ := ((16 * max C_short 0 * (2 * ((p + 1 : ℕ) : ℝ)) ^ p) / (c₁ * Real.sqrt c₁)) /
        Real.sqrt (β_floor / c₁)
      ∀ ⦃c_rect : ℝ⦄, |c_rect| ≤ C_rect →
        500 * (r₀ : ℝ) * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) *
          Real.log (Real.exp 1 +
            (r₀ : ℝ) * (6 * (d_sc : ℝ) * |H_exit| + 12 * (d_sc : ℝ) * |c_rect| + B_Φ) *
              (M₀ : ℝ) ^ 3) ≤ (M₀ : ℝ) ∧
        1000 * (r₀ : ℝ) * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) *
          Real.log (Real.exp 1 +
            (r₀ : ℝ) * (6 * (d_sc : ℝ) * |H_exit| + 12 * (d_sc : ℝ) * |c_rect| + B_Φ) *
              (M₀ : ℝ) ^ 3) / (M₀ : ℝ) ≤
          Γ_gap - 4 * (r₀ : ℝ) * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) / (m_patch : ℝ))
    (G_eff : ℕ → ℝ → ℝ)
    (hG_cont : ∀ k : ℕ, ContinuousOn (G_eff k)
      (Set.Ici (faithfulTwoLoopBetaSchedule F_sc β_floor (fun _ ↦ 0) k)))
    (β_rung c_rect_rung : ℝ → ℕ → ℕ → ℝ)
    (hG_eval : ∀ (k : ℕ) {x : ℝ}, β_floor ≤ x →
      G_eff k (faithfulTwoLoopBetaSchedule F_sc x (fun _ ↦ 0) k) = β_rung x k 0)
    (hβ_top : ∀ (k : ℕ) {x : ℝ}, β_floor ≤ x →
      β_rung x k k = faithfulTwoLoopBetaSchedule F_sc x (fun _ ↦ 0) k)
    (hβ_step : ∀ (k : ℕ) {x : ℝ}, β_floor ≤ x → ∀ s < k,
      (1 / 2 : ℝ) * faithfulTwoLoopBetaSchedule F_sc x (fun _ ↦ 0) (s + 1) ≤
        β_rung x k (s + 1) →
      |β_rung x k s - (β_rung x k (s + 1) - faithfulOneLoopSlope F_sc * Real.log 2 -
          ((51 / 121 : ℝ) * faithfulOneLoopSlope F_sc ^ 2 * Real.log 2) /
            β_rung x k (s + 1))| ≤
        max C_rem 0 * (1 + |Real.log (β_rung x k (s + 1))|) ^ p / (β_rung x k (s + 1)) ^ 2)
    (hcr_top : ∀ (k : ℕ) {x : ℝ}, β_floor ≤ x → c_rect_rung x k k = 0)
    (hcr_step : ∀ (k : ℕ) {x : ℝ}, β_floor ≤ x → ∀ s < k,
      |c_rect_rung x k s - (1 / 4 : ℝ) * c_rect_rung x k (s + 1)| ≤
        max C_rect_gen 0 / β_rung x k (s + 1))
    (Φ_rung : ℝ → ℕ → ℕ → (PatchLinkIdx r₀ → G_sc) → ℝ)
    (hΦ_top : ∀ (k : ℕ) {x : ℝ}, β_floor ≤ x → Φ_rung x k k = 0)
    (hΦ_step : ∀ (k : ℕ) {x : ℝ}, β_floor ≤ x → ∀ s < k, ∀ p_cfg : PatchLinkIdx r₀ → G_sc,
      |Φ_rung x k s p_cfg - Φ_rung x k (s + 1) p_cfg| ≤
        max C_short 0 * (1 + |Real.log (β_rung x k (s + 1))|) ^ p / (β_rung x k (s + 1)) ^ 2)
    (K_long ΔK : ℝ → ℕ → ∀ s : ℕ, Finset (Site4D (dyadicTorusSeq (boxFull4D M₀) s)) → ℝ)
    (hK_top : ∀ (k : ℕ) {x : ℝ}, β_floor ≤ x → K_long x k k = 0)
    (hK_step : ∀ (k : ℕ) {x : ℝ}, β_floor ≤ x → ∀ s < k,
      ∀ Γ : Finset (Site4D (dyadicTorusSeq (boxFull4D M₀) s)),
        |K_long x k s Γ - reblockPolymerActivity (fun _ ↦ rfl) sharpSiteReblockRadius
          (K_long x k (s + 1)) Γ| ≤ ΔK x k s Γ)
    (hΔK_site : ∀ (k : ℕ) {x : ℝ}, β_floor ≤ x → ∀ s < k,
      sitePolymerNorm (sharpNonTreeCTRate aBlockUV / 2)
        (dyadicTorusSeq (boxFull4D M₀) s) (ΔK x k s) ≤ δ_site_max)
    (a_rung : ℝ → ℕ → ℕ → ℝ)
    (E_rung E_wrap : ℝ → ℕ → ∀ s : ℕ, (Link4D (dyadicTorusSeq (boxFull4D M₀) s) → G_sc) → ℝ)
    (hE_cont : ∀ (k : ℕ) {x : ℝ}, β_floor ≤ x → ∀ s ≤ k, Continuous (E_rung x k s))
    (hE_top : ∀ (k : ℕ) {x : ℝ}, β_floor ≤ x → E_rung x k k = 0)
    (hE_step : ∀ (k : ℕ) {x : ℝ}, β_floor ≤ x → ∀ s < k,
      ∀ V : Link4D (dyadicTorusSeq (boxFull4D M₀) s) → G_sc,
        E_rung x k s V =
          (∫ U, stapledBlockKer G_sc F_sc.wilsonPlaq (a_rung x k s) U V * E_rung x k (s + 1) U
            ∂(linkHaar4D G_sc (dyadicTorusSeq (boxFull4D M₀) (s + 1)))) + E_wrap x k s V)
    (hEw_l1 : ∀ (k : ℕ) {x : ℝ}, β_floor ≤ x → ∀ s < k,
      ∫ V, |E_wrap x k s V| ∂(linkHaar4D G_sc (dyadicTorusSeq (boxFull4D M₀) s)) ≤
        (Fintype.card (Site4D (dyadicTorusSeq (boxFull4D M₀) s)) : ℝ) * max C_wrap 0 *
          Real.exp (-κ_wrap * ((2 : ℝ) ^ s * (M₀ : ℝ))))
    (as : ℝ → ℕ → List ℝ) (has_len : ∀ (x : ℝ) (k : ℕ), (as x k).length = k)
    (T_cand : ℝ → ℕ → CoupledL1SchurTheory G_sc r₀ M₀)
    (hT_pack : ∀ (k : ℕ) {x : ℝ}, β_floor ≤ x →
      let c₁ := faithfulOneLoopSlope F_sc
      let C_rect := (8 / 3 : ℝ) * max C_rect_gen 0 / β_floor
      let B_Φ := ((16 * max C_short 0 * (2 * ((p + 1 : ℕ) : ℝ)) ^ p) / (c₁ * Real.sqrt c₁)) /
        Real.sqrt (β_floor / c₁)
      |c_rect_rung x k 0| ≤ C_rect →
      (∀ p_cfg, |Φ_rung x k 0 p_cfg| ≤ B_Φ) →
      sitePolymerNorm (sharpNonTreeCTRate aBlockUV / 2) (boxFull4D M₀) (K_long x k 0) ≤
        2 * δ_site_max →
      ∫ V, |E_rung x k 0 V| ∂(linkHaar4D G_sc (boxFull4D M₀)) ≤
        (Fintype.card (Site4D (boxFull4D M₀)) : ℝ) * max C_wrap 0 *
          Real.exp (-κ_wrap * (M₀ : ℝ) / 2) / (1 - Real.exp (-2)) →
      (T_cand x k).sideTheory =
        GradedBridgeReduction4D.blockAlong G_sc (continuous_charPlaq G_sc F_sc.rep) (as x k)
          (GradedBridgeReduction4D.wilsonTheory G_sc (continuous_charPlaq G_sc F_sc.rep)
            (faithfulTwoLoopBetaSchedule F_sc x (fun _ ↦ 0) k)) ∧
      (T_cand x k).s_plaq = F_sc.wilsonPlaq ∧
      (T_cand x k).β_eff = β_rung x k 0 ∧
      MandatoryCoverWrappingExitTube G_sc r₀ (|β_rung x k 0|) C_rect B_Φ (T_cand x k))
    (hpatch_H_half :
      let c₁ := faithfulOneLoopSlope F_sc
      let C_rect := (8 / 3 : ℝ) * max C_rect_gen 0 / β_floor
      let B_Φ := ((16 * max C_short 0 * (2 * ((p + 1 : ℕ) : ℝ)) ^ p) / (c₁ * Real.sqrt c₁)) /
        Real.sqrt (β_floor / c₁)
      ∀ ⦃c_rect : ℝ⦄, |c_rect| ≤ C_rect →
      ∀ ⦃Φ_loc : (PatchLinkIdx r₀ → G_sc) → ℝ⦄, Continuous Φ_loc → IsPatchGaugeInvariant Φ_loc →
        (∀ p_cfg, |Φ_loc p_cfg| ≤ B_Φ) →
      ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ∀ (x₀ : Site4D (boxHalf4D M₀)) (ω : Link4D (boxHalf4D M₀) → G_sc)
        {g : (dressedCubePatch4D m_patch x₀ → G_sc) → ℝ} {Kg : ℝ},
        Measure.Obs g Kg → IsInteriorPatchGaugeInvariant m_patch x₀ g →
        Γ_gap * gibbsVar (probHaar G_sc)
            (fun σ : dressedCubePatch4D m_patch x₀ → G_sc ↦
              dressedCutMidBoltzmann4D (N := boxHalf4D M₀) M₀
                F_sc.wilsonPlaq H_exit c_rect Φ_loc τ u (patchUpdate ω σ)) g ≤
          heatBathDirichlet (probHaar G_sc)
            (fun σ : dressedCubePatch4D m_patch x₀ → G_sc ↦
              dressedCutMidBoltzmann4D (N := boxHalf4D M₀) M₀
                F_sc.wilsonPlaq H_exit c_rect Φ_loc τ u (patchUpdate ω σ)) g)
    (hpatch_H_full :
      let c₁ := faithfulOneLoopSlope F_sc
      let C_rect := (8 / 3 : ℝ) * max C_rect_gen 0 / β_floor
      let B_Φ := ((16 * max C_short 0 * (2 * ((p + 1 : ℕ) : ℝ)) ^ p) / (c₁ * Real.sqrt c₁)) /
        Real.sqrt (β_floor / c₁)
      ∀ ⦃c_rect : ℝ⦄, |c_rect| ≤ C_rect →
      ∀ ⦃Φ_loc : (PatchLinkIdx r₀ → G_sc) → ℝ⦄, Continuous Φ_loc → IsPatchGaugeInvariant Φ_loc →
        (∀ p_cfg, |Φ_loc p_cfg| ≤ B_Φ) →
      ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ∀ (x₀ : Site4D (boxFull4D M₀)) (ω : Link4D (boxFull4D M₀) → G_sc)
        {g : (dressedCubePatch4D m_patch x₀ → G_sc) → ℝ} {Kg : ℝ},
        Measure.Obs g Kg → IsInteriorPatchGaugeInvariant m_patch x₀ g →
        Γ_gap * gibbsVar (probHaar G_sc)
            (fun σ : dressedCubePatch4D m_patch x₀ → G_sc ↦
              dressedCutMidBoltzmann4D (N := boxFull4D M₀) M₀
                F_sc.wilsonPlaq H_exit c_rect Φ_loc τ u (patchUpdate ω σ)) g ≤
          heatBathDirichlet (probHaar G_sc)
            (fun σ : dressedCubePatch4D m_patch x₀ → G_sc ↦
              dressedCutMidBoltzmann4D (N := boxFull4D M₀) M₀
                F_sc.wilsonPlaq H_exit c_rect Φ_loc τ u (patchUpdate ω σ)) g) :
    (∀ k : ℕ, ∃ x_k : ℝ, β_floor ≤ x_k ∧
      (T_cand x_k k).β_eff = H_exit ∧
      swapDefect4D G_sc F_sc.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F_sc x_k (fun _ ↦ 0) k)
        (TwoLoopRescaledSchedule4D.dyadicConfBase M₀ k) ≤ 1 / 80 ∧
      cubicDefect G_sc F_sc.rep
        (faithfulTwoLoopBetaSchedule F_sc x_k (fun _ ↦ 0) k)
        (8 * TwoLoopRescaledSchedule4D.dyadicConfBase M₀ k) ≤ 1 / 120) ∧
    UnboundedCold (swapDefect4D G_sc F_sc.wilsonPlaq) := by
  set c₁ := faithfulOneLoopSlope F_sc
  have hc₁ : 0 < c₁ := by unfold c₁ faithfulOneLoopSlope; have := F_sc.hc_R_pos; positivity
  have hc1_raw : 0 < faithfulOneLoopSlope F_sc := hc₁
  have hfl_ge2 : 2 ≤ β_floor := (le_max_left _ _).trans hfl
  have hfl_2c : 2 * c₁ ≤ β_floor := ((le_max_left _ _).trans (le_max_right _ _)).trans hfl
  have hfl_cap : c₁ * (2 * polylogDriftEnvelopeConst F_sc p C_rem / c₁) ^ 2 ≤ β_floor :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hfl
  have hcap_x : ∀ {x : ℝ}, β_floor ≤ x →
      polylogDriftEnvelopeConst F_sc p C_rem / Real.sqrt (x / c₁) ≤ (1 / 2 : ℝ) * c₁ := by
    intro x hx
    have hdiv : (2 * polylogDriftEnvelopeConst F_sc p C_rem / c₁) ^ 2 ≤ x / c₁ :=
      (le_div_iff₀ hc₁).mpr (by linarith [hfl_cap, hx])
    have hM_nn : 0 ≤ 2 * polylogDriftEnvelopeConst F_sc p C_rem / c₁ := by
      unfold polylogDriftEnvelopeConst; dsimp only; positivity
    have hsq := Real.sqrt_le_sqrt hdiv
    rw [Real.sqrt_sq hM_nn] at hsq
    have hsx_pos : 0 < Real.sqrt (x / c₁) := Real.sqrt_pos.mpr
      (lt_of_lt_of_le zero_lt_two ((le_div_iff₀ hc₁).mpr (hfl_2c.trans hx)))
    rw [div_le_iff₀ hsx_pos]
    have hm := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ (1 / 2 : ℝ) * c₁)
    calc polylogDriftEnvelopeConst F_sc p C_rem
        = ((1 / 2 : ℝ) * c₁) * (2 * polylogDriftEnvelopeConst F_sc p C_rem / c₁) := by
            field_simp [hc₁.ne']
      _ ≤ ((1 / 2 : ℝ) * c₁) * Real.sqrt (x / c₁) := hm
      _ = (1 / 2 : ℝ) * c₁ * Real.sqrt (x / c₁) := by ring
  set C_rect : ℝ := (8 / 3 : ℝ) * max C_rect_gen 0 / β_floor
  set B_Φ : ℝ := ((16 * max C_short 0 * (2 * ((p + 1 : ℕ) : ℝ)) ^ p) / (c₁ * Real.sqrt c₁)) /
    Real.sqrt (β_floor / c₁)
  have hBΦ_nn : 0 ≤ B_Φ := by
    dsimp [B_Φ]
    exact div_nonneg (by positivity)
      (Real.sqrt_nonneg _)
  -- Step 1: Run `IMCS3e` at every `(x, k)` to obtain `hG_drift` and rung-`0` bounds:
  have hdesc : ∀ (k : ℕ) {x : ℝ}, β_floor ≤ x →
      |G_eff k (faithfulTwoLoopBetaSchedule F_sc x (fun _ ↦ 0) k) -
          faithfulTwoLoopTargetCenter F_sc x| ≤
        polylogDriftEnvelopeConst F_sc p C_rem / Real.sqrt (x / c₁) ∧
      |c_rect_rung x k 0| ≤ C_rect ∧
      (∀ p_cfg, |Φ_rung x k 0 p_cfg| ≤ B_Φ) ∧
      sitePolymerNorm (sharpNonTreeCTRate aBlockUV / 2) (boxFull4D M₀) (K_long x k 0) ≤
        2 * δ_site_max ∧
      ∫ V, |E_rung x k 0 V| ∂(linkHaar4D G_sc (boxFull4D M₀)) ≤
        (Fintype.card (Site4D (boxFull4D M₀)) : ℝ) * max C_wrap 0 *
          Real.exp (-κ_wrap * (M₀ : ℝ) / 2) / (1 - Real.exp (-2)) := by
    intro k x hx
    have hx_max : max 2 (2 * c₁) ≤ x := (max_le hfl_ge2 hfl_2c).trans hx
    have hm := multiscale_mandatoryCover_from_bareWilson_descent G_sc F_sc
      (N₀ := boxFull4D M₀) (r_exit := r₀) (m := k) (p := p) (M₀ := M₀)
      hx_max (hcap_x hx) hδ_site hwrap_cond
      (β_rung x k) (c_rect_rung x k) (hβ_top k hx) (hβ_step k hx)
      (hcr_top k hx) (hcr_step k hx) (Φ_rung x k) (hΦ_top k hx) (hΦ_step k hx)
      (K_long x k) (ΔK x k) (hK_top k hx) (hK_step k hx) (hΔK_site k hx)
      F_sc.continuous_wilsonPlaq (a_rung x k) (E_rung x k) (E_wrap x k)
      (hE_cont k hx) (hE_top k hx) (hE_step k hx) (hEw_l1 k hx)
    dsimp only at hm
    have hcr_le : (8 / 3 : ℝ) * max C_rect_gen 0 / x ≤ C_rect :=
      div_le_div_of_nonneg_left (by positivity) (by linarith [hfl_ge2]) hx
    have hΦ_le : ((16 * max C_short 0 * (2 * ((p + 1 : ℕ) : ℝ)) ^ p) / (c₁ * Real.sqrt c₁)) /
        Real.sqrt (x / c₁) ≤ B_Φ :=
      div_le_div_of_nonneg_left (by positivity)
        (Real.sqrt_pos.mpr (div_pos (by linarith [hfl_ge2]) hc₁))
        (Real.sqrt_le_sqrt ((div_le_div_iff_of_pos_right hc₁).mpr hx))
    refine ⟨by rw [hG_eval k hx]; exact hm.2.1,
      (hm.2.2.1 0 (Nat.zero_le k)).trans hcr_le,
      fun p_cfg ↦ (hm.2.2.2.1 p_cfg).trans hΦ_le,
      hm.2.2.2.2.1, hm.2.2.2.2.2⟩
  -- Step 2: Shoot `x_k ≥ β_floor` via `IMCS2d` so `β_rung x_k k 0 = H_exit` for every `k`:
  have hshot_all : ∀ k : ℕ, ∃ x_k : ℝ, β_floor ≤ x_k ∧
      (T_cand x_k k).β_eff = H_exit ∧
      swapDefect4D G_sc F_sc.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F_sc x_k (fun _ ↦ 0) k)
        (TwoLoopRescaledSchedule4D.dyadicConfBase M₀ k) ≤ 1 / 80 ∧
      cubicDefect G_sc F_sc.rep
        (faithfulTwoLoopBetaSchedule F_sc x_k (fun _ ↦ 0) k)
        (8 * TwoLoopRescaledSchedule4D.dyadicConfBase M₀ k) ≤ 1 / 120 := by
    intro k
    obtain ⟨x_k, hxk_ge, hGxk_eq, _⟩ :=
      depthParam_twoLoop_ivt_shooting_exact_exit F_sc p C_rem hfl hH k (G_eff k) (hG_cont k)
        (fun {x} hx ↦ (hdesc k hx).1)
    have hd_k := hdesc k hxk_ge
    have hβ0_eq : β_rung x_k k 0 = H_exit := by rw [← hG_eval k hxk_ge]; exact hGxk_eq
    obtain ⟨hside_k, hsplaq_k, hβeff_k, htube_k⟩ :=
      hT_pack k hxk_ge hd_k.2.1 hd_k.2.2.1 hd_k.2.2.2.1 hd_k.2.2.2.2
    rw [hβ0_eq] at hβeff_k htube_k
    -- Apply `GIKL3` + `CSXD3c` + `IMCS3d` at `(T_cand x_k k)` (constant schedule `x_k`):
    have hγ_pos : 0 < Γ_gap - 4 * (r₀ : ℝ) * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) / (m_patch : ℝ) :=
      sub_pos.mpr hLK
    have hm_half : ∀ ρ : Fin 4, m_patch ≤ boxHalf4D M₀ ρ := by
      intro ρ; fin_cases ρ <;> simp [boxHalf4D] <;> omega
    have hm_full : ∀ ρ : Fin 4, m_patch ≤ boxFull4D M₀ ρ := by
      intro ρ; fin_cases ρ <;> simp [boxFull4D] <;> omega
    have hs_conj : ∀ h y : G_sc, (T_cand x_k k).s_plaq (h * y * h⁻¹) = (T_cand x_k k).s_plaq y := by
      rw [hsplaq_k]; exact fun h y ↦ charPlaq_conj G_sc F_sc.rep h y
    have hb_k : ∀ g : G_sc, |(T_cand x_k k).s_plaq g| ≤ (d_sc : ℝ) := by
      rw [hsplaq_k]; exact fun g ↦ abs_charPlaq_le_dim G_sc F_sc.rep g
    obtain ⟨hlen_k, hgap_k⟩ := hlen_M₀ htube_k.hrect_bd
    rw [← hβeff_k] at hlen_k hgap_k
    have hpoinc_h : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
        ∀ {f : (Link4D (boxHalf4D M₀) → G_sc) → ℝ} {Kf : ℝ},
          Measure.Obs f Kf → IsGaugeInvariantObs f →
          (Γ_gap - 4 * (r₀ : ℝ) * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) / (m_patch : ℝ)) *
            gibbsVar (probHaar G_sc)
              (dressedCutMidBoltzmann4D (N := boxHalf4D M₀) M₀
                (T_cand x_k k).s_plaq (T_cand x_k k).β_eff (T_cand x_k k).c_rect
                (T_cand x_k k).Φ_loc τ u) f ≤
            heatBathDirichlet (probHaar G_sc)
              (dressedCutMidBoltzmann4D (N := boxHalf4D M₀) M₀
                (T_cand x_k k).s_plaq (T_cand x_k k).β_eff (T_cand x_k k).c_rect
                (T_cand x_k k).Φ_loc τ u) f := by
      intro τ hτ u hu f Kf hf hf_gi
      refine knabe_gaugeInv_dressedCutMid_poincare_of_interiorGaugeInv_patch_gap hr₀ hrm hm_half
        (T_cand x_k k).hs_cont hs_conj hb_k (T_cand x_k k).β_eff (T_cand x_k k).c_rect
        (T_cand x_k k).hΦ_cont (T_cand x_k k).hΦ_gi htube_k.hΦ_bd τ u
        (fun x₀ ω {g Kg} hg hg_gi ↦ ?_) hγ_pos hf hf_gi
      rw [hsplaq_k, hβeff_k]
      exact hpatch_H_half htube_k.hrect_bd (T_cand x_k k).hΦ_cont (T_cand x_k k).hΦ_gi
        htube_k.hΦ_bd τ hτ u hu x₀ ω hg hg_gi
    have hpoinc_f : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
        ∀ {f : (Link4D (boxFull4D M₀) → G_sc) → ℝ} {Kf : ℝ},
          Measure.Obs f Kf → IsGaugeInvariantObs f →
          (Γ_gap - 4 * (r₀ : ℝ) * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) / (m_patch : ℝ)) *
            gibbsVar (probHaar G_sc)
              (dressedCutMidBoltzmann4D (N := boxFull4D M₀) M₀
                (T_cand x_k k).s_plaq (T_cand x_k k).β_eff (T_cand x_k k).c_rect
                (T_cand x_k k).Φ_loc τ u) f ≤
            heatBathDirichlet (probHaar G_sc)
              (dressedCutMidBoltzmann4D (N := boxFull4D M₀) M₀
                (T_cand x_k k).s_plaq (T_cand x_k k).β_eff (T_cand x_k k).c_rect
                (T_cand x_k k).Φ_loc τ u) f := by
      intro τ hτ u hu f Kf hf hf_gi
      refine knabe_gaugeInv_dressedCutMid_poincare_of_interiorGaugeInv_patch_gap hr₀ hrm hm_full
        (T_cand x_k k).hs_cont hs_conj hb_k (T_cand x_k k).β_eff (T_cand x_k k).c_rect
        (T_cand x_k k).hΦ_cont (T_cand x_k k).hΦ_gi htube_k.hΦ_bd τ u
        (fun x₀ ω {g Kg} hg hg_gi ↦ ?_) hγ_pos hf hf_gi
      rw [hsplaq_k, hβeff_k]
      exact hpatch_H_full htube_k.hrect_bd (T_cand x_k k).hΦ_cont (T_cand x_k k).hΦ_gi
        htube_k.hΦ_bd τ hτ u hu x₀ ω hg hg_gi
    have hdressed := dressedCutMid_lazyHeatBath_cold_of_gap (L := M₀) hr₀
      (T_cand x_k k).hs_cont hs_conj hb_k (T_cand x_k k).β_eff (T_cand x_k k).c_rect
      (T_cand x_k k).hΦ_cont (T_cand x_k k).hΦ_gi htube_k.hΦ_bd hγ_pos.le hlen_k hgap_k
      hpoinc_h hpoinc_f
    have hclose := (inGeneralAmplitudeCoupledTube_to_mandatoryCoverWrappingExitTube G_sc F_sc r₀
      (β_lo := 0) (β_hi := |H_exit|) (C_rect := C_rect) (B_Φ := B_Φ) le_rfl
      (abs_nonneg _ |>.trans htube_k.hrect_bd) hBΦ_nn M₀).2.1 (T_cand x_k k) htube_k
    have hdef_bar : GradedBridgeReduction4D.theoryDefect G_sc (T_cand x_k k).sideTheory M₀ ≤
        1 / 80 := by
      linarith [(abs_le.mp hclose).2, (abs_le.mp hdressed).2]
    have hsched_ge : β_floor + (k : ℝ) * (c₁ * Real.log 2) ≤
        faithfulTwoLoopBetaSchedule F_sc x_k (fun _ ↦ 0) k := by
      unfold faithfulTwoLoopBetaSchedule; dsimp only
      have hd_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hdiv2 : 2 ≤ x_k / c₁ := (le_div_iff₀ hc₁).mpr (hfl_2c.trans hxk_ge)
      have hk_ln : 0 ≤ (k : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg k) hd_pos.le
      have hln_nn : 0 ≤ Real.log (x_k / c₁ + (k : ℝ) * Real.log 2) :=
        Real.log_nonneg (by linarith)
      have hterm2 : 0 ≤ faithfulOneLoopSlope F_sc * (51 / 121 : ℝ) *
          Real.log (x_k / faithfulOneLoopSlope F_sc + (k : ℝ) * Real.log 2) :=
        mul_nonneg (by positivity) hln_nn
      dsimp [c₁]
      linarith
    have hsched_pos : 0 < faithfulTwoLoopBetaSchedule F_sc x_k (fun _ ↦ 0) k := by
      have hd_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hk_nn : 0 ≤ (k : ℝ) * (c₁ * Real.log 2) :=
        mul_nonneg (Nat.cast_nonneg k) (mul_nonneg hc₁.le hd_pos.le)
      linarith [hfl_ge2]
    have : NeZero (2 ^ (as x_k k).length * M₀) :=
      ⟨Nat.mul_ne_zero (pow_ne_zero _ two_ne_zero) (NeZero.ne M₀)⟩
    have hside_eq : 2 ^ (as x_k k).length * M₀ = TwoLoopRescaledSchedule4D.dyadicConfBase M₀ k := by
      rw [has_len x_k k]; rfl
    let hs_cont := continuous_charPlaq G_sc F_sc.rep
    have hw_eq := GradedBridgeReduction4D.theoryDefect_wilsonTheory G_sc hs_cont hsched_pos.le
      (2 ^ (as x_k k).length * M₀)
    have hb_eq := GradedBridgeReduction4D.theoryDefect_blockAlong G_sc hs_cont (as x_k k)
      (GradedBridgeReduction4D.wilsonTheory G_sc hs_cont
        (faithfulTwoLoopBetaSchedule F_sc x_k (fun _ ↦ 0) k)) M₀
    have hsw_bar : swapDefect4D G_sc F_sc.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F_sc x_k (fun _ ↦ 0) k)
        (TwoLoopRescaledSchedule4D.dyadicConfBase M₀ k) ≤ 1 / 80 := by
      change swapDefect4D G_sc (charPlaq G_sc F_sc.rep)
        (faithfulTwoLoopBetaSchedule F_sc x_k (fun _ ↦ 0) k)
        (TwoLoopRescaledSchedule4D.dyadicConfBase M₀ k) ≤ 1 / 80
      rw [← hside_eq, ← hw_eq, ← hb_eq, ← hside_k]
      exact hdef_bar
    have hM₀_pos : 0 < M₀ := Nat.pos_of_ne_zero (NeZero.ne M₀)
    have hcub_bar : cubicDefect G_sc F_sc.rep
        (faithfulTwoLoopBetaSchedule F_sc x_k (fun _ ↦ 0) k)
        (8 * TwoLoopRescaledSchedule4D.dyadicConfBase M₀ k) ≤ 1 / 120 :=
      (cubicDefect_eight_mul_le_bar_of_swapDefect_le_bar G_sc F_sc.rep hsched_pos.le
        (TwoLoopRescaledSchedule4D.dyadicConfBase_pos hM₀_pos k) hsw_bar).1
    exact ⟨x_k, hxk_ge, hβeff_k, hsw_bar, hcub_bar⟩
  refine ⟨hshot_all, fun B_target ↦ ?_⟩
  have hd_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hstep_pos : 0 < c₁ * Real.log 2 := mul_pos hc₁ hd_pos
  obtain ⟨k, hk_gt⟩ := exists_nat_gt ((B_target - β_floor) / (c₁ * Real.log 2))
  obtain ⟨x_k, hxk_ge, _, hsw_k, _⟩ := hshot_all k
  have hβ_ge : B_target ≤ faithfulTwoLoopBetaSchedule F_sc x_k (fun _ ↦ 0) k := by
    have hk_mul : B_target - β_floor < (k : ℝ) * (c₁ * Real.log 2) :=
      (div_lt_iff₀ hstep_pos).mp hk_gt
    unfold faithfulTwoLoopBetaSchedule; dsimp only
    have hdiv2 : 2 ≤ x_k / c₁ := (le_div_iff₀ hc₁).mpr (hfl_2c.trans hxk_ge)
    have hk_ln : 0 ≤ (k : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg k) hd_pos.le
    have hln_nn : 0 ≤ Real.log (x_k / c₁ + (k : ℝ) * Real.log 2) :=
      Real.log_nonneg (by linarith)
    have hterm2 : 0 ≤ faithfulOneLoopSlope F_sc * (51 / 121 : ℝ) *
        Real.log (x_k / faithfulOneLoopSlope F_sc + (k : ℝ) * Real.log 2) :=
      mul_nonneg (by dsimp [c₁] at hc₁; positivity) hln_nn
    dsimp [c₁] at hk_mul
    linarith
  have hM₀_pos : 0 < M₀ := Nat.pos_of_ne_zero (NeZero.ne M₀)
  exact ⟨faithfulTwoLoopBetaSchedule F_sc x_k (fun _ ↦ 0) k, hβ_ge,
    TwoLoopRescaledSchedule4D.dyadicConfBase M₀ k,
    TwoLoopRescaledSchedule4D.dyadicConfBase_pos hM₀_pos k, hsw_k⟩

/-- **`GIKL5` (`bareWilson_oneStep_and_tower_to_lemmKnabe_formB`).**
    Combines `IMCS2c` (`upward_twoLoop_ivt_schedule_exact_exit`, producing `(β_sc₀, δβ_sc)` with
    `δβ_sc → 0` hitting `iterDownCoupling g k (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc k) =
    H_exit` for all `k`) with `GIKL4b`, discharging both `Layer1UnbContract.formB_faithful` and
    `UnboundedCold` from `IsInteriorPatchGaugeInvariant` patch Poincaré at fixed `H_exit`. -/
theorem bareWilson_oneStep_and_tower_to_lemmKnabe_formB
    (G_sc : Type*) [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc] [SimplyConnectedSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {r₀ m_patch M₀ p : ℕ} [NeZero M₀]
    (hr₀ : 2 ≤ r₀) (hrm : r₀ < m_patch) (hmM : m_patch ≤ M₀)
    {C_rem β_min C_rect B_Φ Γ_gap : ℝ}
    (hBΦ : 0 ≤ B_Φ)
    (g_step : ℕ → ℝ → ℝ)
    (hg_cont : ∀ s : ℕ, ContinuousOn (g_step s) (Set.Ici β_min))
    (hg_step : ∀ (s : ℕ) {β : ℝ}, β_min ≤ β →
      |g_step s β - (β - faithfulOneLoopSlope F_sc * Real.log 2 -
          ((51 / 121 : ℝ) * faithfulOneLoopSlope F_sc ^ 2 * Real.log 2) / β)| ≤
        max C_rem 0 * (1 + |Real.log β|) ^ p / β ^ 2)
    (hLK : 4 * (r₀ : ℝ) * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) / (m_patch : ℝ) < Γ_gap) :
    ∃ β_shoot_floor : ℝ,
      max β_min (4 * faithfulOneLoopSlope F_sc) ≤ β_shoot_floor ∧
      ∀ {H_exit : ℝ}, faithfulTwoLoopTargetCenter F_sc β_shoot_floor ≤ H_exit →
      (∀ ⦃c_rect : ℝ⦄, |c_rect| ≤ C_rect →
        500 * (r₀ : ℝ) * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) *
          Real.log (Real.exp 1 +
            (r₀ : ℝ) * (6 * (d_sc : ℝ) * |H_exit| + 12 * (d_sc : ℝ) * |c_rect| + B_Φ) *
              (M₀ : ℝ) ^ 3) ≤ (M₀ : ℝ) ∧
        1000 * (r₀ : ℝ) * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) *
          Real.log (Real.exp 1 +
            (r₀ : ℝ) * (6 * (d_sc : ℝ) * |H_exit| + 12 * (d_sc : ℝ) * |c_rect| + B_Φ) *
              (M₀ : ℝ) ^ 3) / (M₀ : ℝ) ≤
          Γ_gap - 4 * (r₀ : ℝ) * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) / (m_patch : ℝ)) →
      (∀ (β_sc₀ : ℝ) (δβ_sc : ℕ → ℝ),
        2 * faithfulOneLoopSlope F_sc ≤ β_sc₀ →
        (∀ k : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc k) →
        Tendsto δβ_sc atTop (𝓝 0) →
        (∀ k : ℕ,
          iterDownCoupling g_step k (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc k) = H_exit) →
        ∃ (as : ℕ → List ℝ) (T_exit : ℕ → CoupledL1SchurTheory G_sc r₀ M₀),
          (∀ k : ℕ, (as k).length = k) ∧
          (∀ k : ℕ, (T_exit k).sideTheory =
            GradedBridgeReduction4D.blockAlong G_sc (continuous_charPlaq G_sc F_sc.rep) (as k)
              (GradedBridgeReduction4D.wilsonTheory G_sc (continuous_charPlaq G_sc F_sc.rep)
                (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc k))) ∧
          (∀ k : ℕ, (T_exit k).s_plaq = F_sc.wilsonPlaq) ∧
          (∀ k : ℕ, (T_exit k).β_eff = H_exit) ∧
          (∀ k : ℕ, MandatoryCoverWrappingExitTube G_sc r₀ (|H_exit|) C_rect B_Φ (T_exit k))) →
      (∀ ⦃c_rect : ℝ⦄, |c_rect| ≤ C_rect →
        ∀ ⦃Φ_loc : (PatchLinkIdx r₀ → G_sc) → ℝ⦄, Continuous Φ_loc → IsPatchGaugeInvariant Φ_loc →
          (∀ p_cfg, |Φ_loc p_cfg| ≤ B_Φ) →
        ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
        ∀ (x₀ : Site4D (boxHalf4D M₀)) (ω : Link4D (boxHalf4D M₀) → G_sc)
          {g : (dressedCubePatch4D m_patch x₀ → G_sc) → ℝ} {Kg : ℝ},
          Measure.Obs g Kg → IsInteriorPatchGaugeInvariant m_patch x₀ g →
          Γ_gap * gibbsVar (probHaar G_sc)
              (fun σ : dressedCubePatch4D m_patch x₀ → G_sc ↦
                dressedCutMidBoltzmann4D (N := boxHalf4D M₀) M₀
                  F_sc.wilsonPlaq H_exit c_rect Φ_loc τ u (patchUpdate ω σ)) g ≤
            heatBathDirichlet (probHaar G_sc)
              (fun σ : dressedCubePatch4D m_patch x₀ → G_sc ↦
                dressedCutMidBoltzmann4D (N := boxHalf4D M₀) M₀
                  F_sc.wilsonPlaq H_exit c_rect Φ_loc τ u (patchUpdate ω σ)) g) →
      (∀ ⦃c_rect : ℝ⦄, |c_rect| ≤ C_rect →
        ∀ ⦃Φ_loc : (PatchLinkIdx r₀ → G_sc) → ℝ⦄, Continuous Φ_loc → IsPatchGaugeInvariant Φ_loc →
          (∀ p_cfg, |Φ_loc p_cfg| ≤ B_Φ) →
        ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
        ∀ (x₀ : Site4D (boxFull4D M₀)) (ω : Link4D (boxFull4D M₀) → G_sc)
          {g : (dressedCubePatch4D m_patch x₀ → G_sc) → ℝ} {Kg : ℝ},
          Measure.Obs g Kg → IsInteriorPatchGaugeInvariant m_patch x₀ g →
          Γ_gap * gibbsVar (probHaar G_sc)
              (fun σ : dressedCubePatch4D m_patch x₀ → G_sc ↦
                dressedCutMidBoltzmann4D (N := boxFull4D M₀) M₀
                  F_sc.wilsonPlaq H_exit c_rect Φ_loc τ u (patchUpdate ω σ)) g ≤
            heatBathDirichlet (probHaar G_sc)
              (fun σ : dressedCubePatch4D m_patch x₀ → G_sc ↦
                dressedCutMidBoltzmann4D (N := boxFull4D M₀) M₀
                  F_sc.wilsonPlaq H_exit c_rect Φ_loc τ u (patchUpdate ω σ)) g) →
      ∃ (β_sc₀ : ℝ) (δβ_sc : ℕ → ℝ),
        2 * faithfulOneLoopSlope F_sc ≤ β_sc₀ ∧
        (∀ k : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc k) ∧
        Tendsto δβ_sc atTop (𝓝 0) ∧
        (∀ k : ℕ,
          swapDefect4D G_sc F_sc.wilsonPlaq
            (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc k)
            (TwoLoopRescaledSchedule4D.dyadicConfBase M₀ k) ≤ 1 / 80 ∧
          cubicDefect G_sc F_sc.rep
            (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc k)
            (8 * TwoLoopRescaledSchedule4D.dyadicConfBase M₀ k) ≤ 1 / 120) := by
  obtain ⟨β_shoot_floor, hfl_ge, hshoot⟩ :=
    upward_twoLoop_ivt_schedule_exact_exit F_sc p C_rem β_min g_step hg_cont hg_step
  refine ⟨β_shoot_floor, hfl_ge,
    fun {H_exit} hH hlen_H hbuild hpatch_H_h hpatch_H_f ↦ ?_⟩
  obtain ⟨β_sc₀, δβ_sc, hβ_sc₀, hδ_lo, hδ_zero, _, hiter_eq⟩ := hshoot hH
  obtain ⟨as, T_exit, has_len, hT_side, hT_splaq, hT_βeff, hT_tube⟩ :=
    hbuild β_sc₀ δβ_sc hβ_sc₀ hδ_lo hδ_zero hiter_eq
  have hlen_M₀ : ∀ ⦃β_eff c_rect : ℝ⦄, |β_eff| ≤ |H_exit| → |c_rect| ≤ C_rect →
      500 * (r₀ : ℝ) * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) *
        Real.log (Real.exp 1 +
          (r₀ : ℝ) * (6 * (d_sc : ℝ) * |β_eff| + 12 * (d_sc : ℝ) * |c_rect| + B_Φ) *
            (M₀ : ℝ) ^ 3) ≤ (M₀ : ℝ) ∧
      1000 * (r₀ : ℝ) * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) *
        Real.log (Real.exp 1 +
          (r₀ : ℝ) * (6 * (d_sc : ℝ) * |β_eff| + 12 * (d_sc : ℝ) * |c_rect| + B_Φ) *
            (M₀ : ℝ) ^ 3) / (M₀ : ℝ) ≤
        Γ_gap - 4 * (r₀ : ℝ) * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) / (m_patch : ℝ) := by
    intro β_eff c_rect hβe hcre
    obtain ⟨hl1, hl2⟩ := hlen_H hcre
    have harg_pos : 0 < Real.exp 1 +
        (r₀ : ℝ) * (6 * (d_sc : ℝ) * |β_eff| + 12 * (d_sc : ℝ) * |c_rect| + B_Φ) *
          (M₀ : ℝ) ^ 3 := add_pos_of_pos_of_nonneg (Real.exp_pos 1) (by positivity)
    have harg_le : Real.exp 1 +
        (r₀ : ℝ) * (6 * (d_sc : ℝ) * |β_eff| + 12 * (d_sc : ℝ) * |c_rect| + B_Φ) *
          (M₀ : ℝ) ^ 3 ≤
        Real.exp 1 +
        (r₀ : ℝ) * (6 * (d_sc : ℝ) * |H_exit| + 12 * (d_sc : ℝ) * |c_rect| + B_Φ) *
          (M₀ : ℝ) ^ 3 := by
      have hm1 : 6 * (d_sc : ℝ) * |β_eff| ≤ 6 * (d_sc : ℝ) * |H_exit| :=
        mul_le_mul_of_nonneg_left hβe (by positivity)
      have hm2 : (r₀ : ℝ) * (6 * (d_sc : ℝ) * |β_eff| + 12 * (d_sc : ℝ) * |c_rect| + B_Φ) *
          (M₀ : ℝ) ^ 3 ≤
          (r₀ : ℝ) * (6 * (d_sc : ℝ) * |H_exit| + 12 * (d_sc : ℝ) * |c_rect| + B_Φ) *
            (M₀ : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg r₀)) (by positivity)
      linarith
    have hlog_le := Real.log_le_log harg_pos harg_le
    refine ⟨(mul_le_mul_of_nonneg_left hlog_le (by positivity)).trans hl1, ?_⟩
    exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hlog_le (by positivity)) (Nat.cast_nonneg M₀)).trans hl2
  refine ⟨β_sc₀, δβ_sc, hβ_sc₀, hδ_lo, hδ_zero,
    mandatoryCover_shooting_and_lemmKnabe_formB G_sc F_sc hr₀ hrm hmM hBΦ hLK hlen_M₀
      hβ_sc₀ hδ_lo hδ_zero as has_len T_exit hT_side hT_splaq hT_tube
      (fun k τ hτ u hu x₀ ω {g Kg} hg hg_gi ↦ ?_)
      (fun k τ hτ u hu x₀ ω {g Kg} hg hg_gi ↦ ?_)⟩
  · rw [hT_splaq k, hT_βeff k]
    exact hpatch_H_h (hT_tube k).hrect_bd (T_exit k).hΦ_cont (T_exit k).hΦ_gi
      (hT_tube k).hΦ_bd τ hτ u hu x₀ ω hg hg_gi
  · rw [hT_splaq k, hT_βeff k]
    exact hpatch_H_f (hT_tube k).hrect_bd (T_exit k).hΦ_cont (T_exit k).hΦ_gi
      (hT_tube k).hΦ_bd τ hτ u hu x₀ ω hg hg_gi

end

end Aperanton.GaugeInvariantKnabeAndLemmExitWeld4D
