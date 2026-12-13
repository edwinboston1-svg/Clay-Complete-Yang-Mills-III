/-
  Aperanton/OffDiagBumpSector4D.lean -- THE SECTOR OF THE RADIAL BUMPS: THE CONE AND THE SHELL ON
  A CLOSED SUBSPACE, AND THE TARGET'S TWO SPECTRAL STATEMENTS ON IT WITH THEIR TRUE SETS.

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, section 45
  (staked alone, `12a2c435a0`, before any line of this file), rows H1, H2, F1, A1.

  `μ_v = momentumMeasure hL v`.  `bumpSector hS` is the closed complex span of the vacuum and the
  vectors of all radial bumps (every admissible centre and radius).

  What is proved.
   H1  `nullSub hL N` (the vectors `v` with `μ_v(N) = 0`) is a complex subspace, and it is closed
       (`isClosed_nullSub`).  Its steps: `momentumMeasure_smul` (`μ_{cv} = |c|²μ_v`),
       `momentumMeasure_parallelogram` (`μ_{v+w} + μ_{v-w} = 2μ_v + 2μ_w`).
   H2  `bumpSector_cone`: every `v` of the sector has `μ_v` carried by `ClosedForwardCone4D`.
       `bumpSector_shell`: with the gap `Δ`, every `v` of the sector with `⟪Ω, v⟫ = 0` has `μ_v`
       carried by `PositiveMassShell4D Δ`.
   F1  `bumpSector_spec_perp`, `bumpSector_spec_all`: the statements of the target's
       `hFourier_spec_perp` and `hFourier_spec_all`, with `PositiveMassShell4D Δ` and
       `VacuumOrMassShell4D Δ`, for `φ`, `ψ` of the sector.  `offDiag_bumpSectorSpectrum`: all of
       it as one structure, for a family invariant under `O(4)` at the order 2 with the gap.
   A1  `carrier_cube_bumpSector_ball`: on A3's hypotheses, for the limit.  It names no vector.

  NOT proved: that the sector is the whole space, or even that it holds every one-point generator;
  that it holds a vector orthogonal to the vacuum and not `0`; the target's fields, which quantify
  over every vector; anything about a lattice (the three hypotheses of A3 stay hypotheses).
  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.OffDiagSpectralCone4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.style.openClassical false
set_option maxSynthPendingDepth 3

open Filter Topology MeasureTheory
open scoped Classical FourierTransform ComplexConjugate

namespace Aperanton.OffDiagOSDatum

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.ClaySpecCellReflection4D
open Aperanton.ClaySpecLatticeVariance4D Aperanton.ClaySpecCompactness4D
open Aperanton.ClaySpecSmearedField4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagWrap
open Aperanton.OSRealTime Aperanton.LorentzForwardTube4D Aperanton.BochnerUnitary
open Aperanton.StripMoment

noncomputable section

/-! ## H1. The vectors whose measure gives no mass to a set -/

section Laws

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {D : OSData E}
  {U : ℝ → (Fin 3 → ℝ) → (OSHilbertC D →L[ℂ] OSHilbertC D)}

lemma momentumMeasure_zero (hL : OSSpaceTimeLaws D U) :
    momentumMeasure hL (0 : OSHilbertC D) = 0 := by
  refine momentumMeasure_unique hL 0 fun x ↦ ?_
  rw [inner_zero_left, integral_zero_measure]

/-- `μ_{cv} = |c|²·μ_v`. -/
theorem momentumMeasure_smul (hL : OSSpaceTimeLaws D U) (c : ℂ) (v : OSHilbertC D) :
    momentumMeasure hL (c • v) = ENNReal.ofReal (‖c‖ ^ 2) • momentumMeasure hL v := by
  have hf : IsFiniteMeasure (ENNReal.ofReal (‖c‖ ^ 2) • momentumMeasure hL v) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  refine momentumMeasure_unique hL (c • v) fun x ↦ ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    ← momentumMeasure_spec hL v x, map_smul, inner_smul_left, inner_smul_right, Complex.real_smul,
    ← mul_assoc, Complex.conj_mul', Complex.ofReal_pow]

/-- **THE PARALLELOGRAM LAW OF THE MEASURES**: `μ_{v+w} + μ_{v-w} = 2μ_v + 2μ_w`. -/
theorem momentumMeasure_parallelogram (hL : OSSpaceTimeLaws D U) (v w : OSHilbertC D) :
    momentumMeasure hL (v + w) + momentumMeasure hL (v - w) =
      (2 : ENNReal) • momentumMeasure hL v + (2 : ENNReal) • momentumMeasure hL w := by
  have h2v : IsFiniteMeasure ((2 : ENNReal) • momentumMeasure hL v) :=
    Measure.smul_finite _ (by norm_num)
  have h2w : IsFiniteMeasure ((2 : ENNReal) • momentumMeasure hL w) :=
    Measure.smul_finite _ (by norm_num)
  refine measure_ext_of_minkowski fun x ↦ ?_
  show ∫ q : Spacetime4, mPhase x q ∂(momentumMeasure hL (v + w) + momentumMeasure hL (v - w)) =
    ∫ q : Spacetime4, mPhase x q
      ∂((2 : ENNReal) • momentumMeasure hL v + (2 : ENNReal) • momentumMeasure hL w)
  have e : ∀ z : OSHilbertC D, ∫ q : Spacetime4, mPhase x q ∂(momentumMeasure hL z) =
      inner ℂ z (stOp U x z) := fun z ↦ (momentumMeasure_spec hL z x).symm
  have h2 : (2 : ENNReal).toReal = 2 := by norm_num
  rw [integral_add_measure (integrable_mPhase _ x) (integrable_mPhase _ x),
    integral_add_measure (integrable_mPhase _ x) (integrable_mPhase _ x), integral_smul_measure,
    integral_smul_measure, e, e, e, e, h2, Complex.real_smul, Complex.real_smul]
  simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
  push_cast
  ring

lemma momentumMeasure_le_two (hL : OSSpaceTimeLaws D U) (N : Set Spacetime4)
    (v w : OSHilbertC D) :
    momentumMeasure hL (v + w) N ≤
      2 * momentumMeasure hL v N + 2 * momentumMeasure hL w N := by
  have h := congrArg (fun m : Measure Spacetime4 ↦ m N) (momentumMeasure_parallelogram hL v w)
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul] at h
  calc momentumMeasure hL (v + w) N
      ≤ momentumMeasure hL (v + w) N + momentumMeasure hL (v - w) N := le_self_add
    _ = 2 * momentumMeasure hL v N + 2 * momentumMeasure hL w N := h

/-- **H1: THE VECTORS WHOSE MEASURE GIVES NO MASS TO `N`**, a complex subspace. -/
def nullSub (hL : OSSpaceTimeLaws D U) (N : Set Spacetime4) : Submodule ℂ (OSHilbertC D) where
  carrier := {v | momentumMeasure hL v N = 0}
  add_mem' := fun {v w} hv hw ↦ by
    have hv' : momentumMeasure hL v N = 0 := hv
    have hw' : momentumMeasure hL w N = 0 := hw
    have h := momentumMeasure_le_two hL N v w
    rw [hv', hw', mul_zero, add_zero] at h
    exact le_antisymm h zero_le
  zero_mem' := by
    show momentumMeasure hL 0 N = 0
    rw [momentumMeasure_zero]
    rfl
  smul_mem' := fun c v hv ↦ by
    have hv' : momentumMeasure hL v N = 0 := hv
    show momentumMeasure hL (c • v) N = 0
    rw [momentumMeasure_smul, Measure.smul_apply, hv', smul_zero]

lemma mem_nullSub (hL : OSSpaceTimeLaws D U) (N : Set Spacetime4) (v : OSHilbertC D) :
    v ∈ nullSub hL N ↔ momentumMeasure hL v N = 0 := Iff.rfl

/-- **H1: THE SUBSPACE IS CLOSED.** -/
theorem isClosed_nullSub (hL : OSSpaceTimeLaws D U) (N : Set Spacetime4) :
    IsClosed (nullSub hL N : Set (OSHilbertC D)) := by
  refine isClosed_of_closure_subset fun v hv ↦ ?_
  obtain ⟨x, hx, hlim⟩ := mem_closure_iff_seq_limit.mp hv
  have hb : ∀ n : ℕ, momentumMeasure hL v N ≤ ENNReal.ofReal (2 * ‖v - x n‖ ^ 2) := by
    intro n
    have hxn : momentumMeasure hL (x n) N = 0 := hx n
    have h := momentumMeasure_le_two hL N (x n) (v - x n)
    rw [add_sub_cancel, hxn, mul_zero, zero_add] at h
    refine h.trans ?_
    have huniv : momentumMeasure hL (v - x n) Set.univ = ENNReal.ofReal (‖v - x n‖ ^ 2) := by
      rw [← momentumMeasure_real_univ hL (v - x n), ofReal_measureReal]
    calc 2 * momentumMeasure hL (v - x n) N
        ≤ 2 * momentumMeasure hL (v - x n) Set.univ :=
          mul_le_mul le_rfl (measure_mono (Set.subset_univ N)) zero_le zero_le
      _ = ENNReal.ofReal (2 * ‖v - x n‖ ^ 2) := by
          rw [huniv, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  have ht : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (2 * ‖v - x n‖ ^ 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ v - x n) atTop (𝓝 (v - v)) := tendsto_const_nhds.sub hlim
    rw [sub_self] at h1
    have h2 : Tendsto (fun n : ℕ ↦ 2 * ‖v - x n‖ ^ 2) atTop
        (𝓝 (2 * ‖(0 : OSHilbertC D)‖ ^ 2)) :=
      (((continuous_norm.tendsto (0 : OSHilbertC D)).comp h1).pow 2).const_mul 2
    rw [norm_zero, zero_pow two_ne_zero, mul_zero] at h2
    have h3 := (ENNReal.continuous_ofReal.tendsto 0).comp h2
    rw [ENNReal.ofReal_zero] at h3
    exact h3
  exact le_antisymm (ge_of_tendsto' ht hb) zero_le

/-! ## The projection off the vacuum -/

lemma perpC_vac (D : OSData E) : perpC (osVacuumC D) = 0 := by
  unfold perpC
  rw [inner_vac_vac, one_smul, sub_self]

lemma perpC_of_inner_eq_zero {v : OSHilbertC D} (h : inner ℂ (osVacuumC D) v = 0) :
    perpC v = v := by
  unfold perpC
  rw [h, zero_smul, sub_zero]

lemma perpC_stOp (hL : OSSpaceTimeLaws D U) (x : Spacetime4) (v : OSHilbertC D) :
    perpC (stOp U x v) = stOp U x (perpC v) := by
  have h := inner_stOp hL x (osVacuumC D) v
  rw [stOp_vacuum hL x] at h
  unfold perpC
  rw [h, map_sub, map_smul, stOp_vacuum hL x]

/-- The projection off the vacuum, as a linear map. -/
def perpLin (D : OSData E) : OSHilbertC D →ₗ[ℂ] OSHilbertC D where
  toFun := perpC
  map_add' := fun v w ↦ by
    unfold perpC
    rw [inner_add_right, add_smul]
    abel
  map_smul' := fun c v ↦ by
    show c • v - inner ℂ (osVacuumC D) (c • v) • osVacuumC D =
      c • (v - inner ℂ (osVacuumC D) v • osVacuumC D)
    rw [inner_smul_right, smul_sub, smul_smul]

lemma continuous_perpC (D : OSData E) : Continuous (perpC : OSHilbertC D → OSHilbertC D) := by
  have h1 : Continuous fun v : OSHilbertC D ↦ inner ℂ (osVacuumC D) v :=
    continuous_const.inner continuous_id
  have h2 : Continuous fun v : OSHilbertC D ↦ inner ℂ (osVacuumC D) v • osVacuumC D :=
    h1.smul continuous_const
  show Continuous fun v : OSHilbertC D ↦ v - inner ℂ (osVacuumC D) v • osVacuumC D
  exact continuous_id.sub h2

/-- The measure of the vacuum is the unit mass at the origin. -/
lemma vac_momentumMeasure (hL : OSSpaceTimeLaws D U) :
    momentumMeasure hL (osVacuumC D) = Measure.dirac (0 : Spacetime4) := by
  refine momentumMeasure_unique hL _ fun x ↦ ?_
  rw [stOp_vacuum hL x, inner_vac_vac, integral_dirac]
  exact (mPhase_at_zero x).symm

lemma zero_mem_closedCone : (0 : Spacetime4) ∈ ClosedForwardCone4D := by
  refine ⟨le_rfl, ?_⟩
  unfold minkowskiSq4
  simp

/-- A diagonal pairing vanishes when the Minkowski transform of the test function vanishes on a
set that carries the measure of the vector. -/
theorem diag_eq_zero_of_null (hL : OSSpaceTimeLaws D U) (w : OSHilbertC D)
    (f : SchwartzMap Spacetime4 ℂ) {A : Set Spacetime4} (hμ : momentumMeasure hL w Aᶜ = 0)
    (hf : ∀ q ∈ A, minkowskiFourier f q = 0) :
    ∫ x : Spacetime4, f x * inner ℂ w (stOp U x w) = 0 := by
  rw [integral_mul_inner_stOp hL w f]
  refine integral_eq_zero_of_ae ?_
  have hsub : {q : Spacetime4 | ¬ minkowskiFourier f q = (0 : Spacetime4 → ℂ) q} ⊆ Aᶜ := by
    intro q hq hA
    exact hq (hf q hA)
  exact measure_mono_null hsub hμ

lemma integrable_mul_inner_stOp (hL : OSSpaceTimeLaws D U) (f : SchwartzMap Spacetime4 ℂ)
    (a b : OSHilbertC D) :
    Integrable (fun x : Spacetime4 ↦ f x * inner ℂ a (stOp U x b)) := by
  refine Integrable.mono' ((f.integrable (μ := volume)).norm.mul_const (‖a‖ * ‖b‖))
    (f.continuous.mul (continuous_const.inner (continuous_stOp hL b))).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  calc ‖inner ℂ a (stOp U x b)‖ ≤ ‖a‖ * ‖stOp U x b‖ := norm_inner_le_norm _ _
    _ = ‖a‖ * ‖b‖ := by rw [norm_stOp hL x b]

end Laws

/-! ## H2. The sector of the radial bumps -/

section Family

variable {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ} (hS : OffDiagOSHyp S)

/-- The vectors of the radial bumps: every admissible centre and radius. -/
def bumpVecs : Set (OSHilbertC (osDataOfOffDiag hS)) :=
  {v | ∃ (ε : ℝ) (c : Spacetime4), 0 < ε ∧ ε < c 0 ∧ v = Cx.ofReal (bumpVec hS ε c)}

/-- **THE SECTOR OF THE RADIAL BUMPS**: the closed complex span of the vacuum and the vectors of
all radial bumps. -/
def bumpSector : Submodule ℂ (OSHilbertC (osDataOfOffDiag hS)) :=
  (Submodule.span ℂ (insert (osVacuumC (osDataOfOffDiag hS)) (bumpVecs hS))).topologicalClosure

lemma vac_mem_bumpSector : osVacuumC (osDataOfOffDiag hS) ∈ bumpSector hS :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_insert _ _))

lemma bumpVec_mem_bumpSector {ε : ℝ} (hε : 0 < ε) (c : Spacetime4) (hc : ε < c 0) :
    Cx.ofReal (bumpVec hS ε c) ∈ bumpSector hS :=
  Submodule.le_topologicalClosure _
    (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨ε, c, hε, hc, rfl⟩))

lemma ctr_self (c : Spacetime4) : ctr (c 0) (spacePart c) = c := by
  funext μ
  refine Fin.cases ?_ (fun k ↦ ?_) μ
  · rfl
  · rfl

/-- The vector of a bump at any admissible centre is a translate in the space of the vector of the
bump of the time axis. -/
lemma bumpVec_eq_translate {ε : ℝ} (hε : 0 < ε) (c : Spacetime4) (hc : ε < c 0) :
    Cx.ofReal (bumpVec hS ε c) =
      stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) (spaceVec (spacePart c))
        (bumpC hS ε (c 0)) := by
  have z : (0 : Fin 3 → ℝ) + spacePart c = spacePart c := zero_add _
  rw [stOp_spaceVec]
  unfold bumpC
  rw [Cx.map_ofReal, spaceOp_bumpVec hS hε (ctr (c 0) 0) hc (spacePart c), ctr_add_spaceVec, z,
    ctr_self]

/-- **H2, THE CONE**: every vector of the sector has its measure carried by the closed forward
cone. -/
theorem bumpSector_cone (hinv : O4Inv2 S) :
    ∀ v ∈ bumpSector hS,
      momentumMeasure (offDiag_spaceTimeLaws hS) v (ClosedForwardCone4D)ᶜ = 0 := by
  have hle : bumpSector hS ≤ nullSub (offDiag_spaceTimeLaws hS) (ClosedForwardCone4D)ᶜ := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (isClosed_nullSub (offDiag_spaceTimeLaws hS) _)
    intro g hg
    rcases hg with rfl | ⟨ε, c, hε, hc, rfl⟩
    · show momentumMeasure (offDiag_spaceTimeLaws hS) (osVacuumC (osDataOfOffDiag hS))
        (ClosedForwardCone4D)ᶜ = 0
      have hmem : (0 : Spacetime4) ∉ (ClosedForwardCone4D)ᶜ := fun h ↦ h zero_mem_closedCone
      rw [vac_momentumMeasure, Measure.dirac_apply, Set.indicator_of_notMem hmem]
    · show momentumMeasure (offDiag_spaceTimeLaws hS) (Cx.ofReal (bumpVec hS ε c))
        (ClosedForwardCone4D)ᶜ = 0
      rw [bumpVec_eq_translate hS hε c hc, momentumMeasure_stOp]
      exact bump_cone hS hinv hε hc
  exact fun v hv ↦ hle hv

/-- **H2, THE SHELL**: with the gap `Δ`, every vector of the sector orthogonal to the vacuum has
its measure carried by the positive mass shell at `Δ`. -/
theorem bumpSector_shell (hinv : O4Inv2 S) {Δ : ℝ}
    (hgap : Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag hS) Δ) :
    ∀ v ∈ bumpSector hS, inner ℂ (osVacuumC (osDataOfOffDiag hS)) v = 0 →
      momentumMeasure (offDiag_spaceTimeLaws hS) v (PositiveMassShell4D Δ)ᶜ = 0 := by
  have hle : bumpSector hS ≤
      (nullSub (offDiag_spaceTimeLaws hS) (PositiveMassShell4D Δ)ᶜ).comap
        (perpLin (osDataOfOffDiag hS)) := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      ((isClosed_nullSub (offDiag_spaceTimeLaws hS) _).preimage
        (continuous_perpC (osDataOfOffDiag hS)))
    intro g hg
    rcases hg with rfl | ⟨ε, c, hε, hc, rfl⟩
    · show momentumMeasure (offDiag_spaceTimeLaws hS) (perpC (osVacuumC (osDataOfOffDiag hS)))
        (PositiveMassShell4D Δ)ᶜ = 0
      rw [perpC_vac, momentumMeasure_zero]
      rfl
    · show momentumMeasure (offDiag_spaceTimeLaws hS) (perpC (Cx.ofReal (bumpVec hS ε c)))
        (PositiveMassShell4D Δ)ᶜ = 0
      rw [bumpVec_eq_translate hS hε c hc, perpC_stOp (offDiag_spaceTimeLaws hS),
        momentumMeasure_stOp]
      exact bump_perp_shell hS hinv hε hc hgap
  intro v hv hv0
  have h : momentumMeasure (offDiag_spaceTimeLaws hS) (perpC v) (PositiveMassShell4D Δ)ᶜ = 0 :=
    hle hv
  rwa [perpC_of_inner_eq_zero hv0] at h

/-! ## F1. The target's two spectral statements on the sector -/

/-- **F1, PERP: THE STATEMENT OF THE TARGET'S `hFourier_spec_perp`, WITH ITS SET, ON THE SECTOR.** -/
theorem bumpSector_spec_perp (hinv : O4Inv2 S) {Δ : ℝ}
    (hgap : Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag hS) Δ)
    {φ ψ : OSHilbertC (osDataOfOffDiag hS)} (hφ : φ ∈ bumpSector hS) (hψ : ψ ∈ bumpSector hS)
    (f : SchwartzMap Spacetime4 ℂ) (hψ0 : inner ℂ (osVacuumC (osDataOfOffDiag hS)) ψ = 0)
    (hf : ∀ p ∈ PositiveMassShell4D Δ, minkowskiFourier f p = 0) :
    ∫ x : Spacetime4, f x *
      inner ℂ φ (stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) x ψ) = 0 := by
  have hd : ∀ w ∈ bumpSector hS, inner ℂ (osVacuumC (osDataOfOffDiag hS)) w = 0 →
      ∫ x : Spacetime4, f x *
        inner ℂ w (stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) x w) = 0 := fun w hw hw0 ↦
    diag_eq_zero_of_null (offDiag_spaceTimeLaws hS) w f
      (bumpSector_shell hS hinv hgap w hw hw0) hf
  have hφ' : perpC φ ∈ bumpSector hS :=
    Submodule.sub_mem _ hφ (Submodule.smul_mem _ _ (vac_mem_bumpSector hS))
  have hφ0 : inner ℂ (osVacuumC (osDataOfOffDiag hS)) (perpC φ) = 0 := inner_vac_perpC φ
  have hvac : ∀ x : Spacetime4, inner ℂ (osVacuumC (osDataOfOffDiag hS))
      (stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) x ψ) = 0 := by
    intro x
    have h := inner_stOp (offDiag_spaceTimeLaws hS) x (osVacuumC (osDataOfOffDiag hS)) ψ
    rw [stOp_vacuum (offDiag_spaceTimeLaws hS) x, hψ0] at h
    exact h
  have hsplit : φ = perpC φ + inner ℂ (osVacuumC (osDataOfOffDiag hS)) φ •
      osVacuumC (osDataOfOffDiag hS) := by
    unfold perpC
    exact (sub_add_cancel _ _).symm
  have hred : ∀ x : Spacetime4,
      f x * inner ℂ φ (stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) x ψ) =
        f x * inner ℂ (perpC φ) (stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) x ψ) := by
    intro x
    conv_lhs => rw [hsplit]
    rw [inner_add_left, inner_smul_left, hvac x, mul_zero, add_zero]
  rw [integral_congr_ae (Eventually.of_forall hred)]
  refine pairing_eq_zero_of_diag (offDiag_spaceTimeLaws hS) f (perpC φ) ψ
    (hd _ (Submodule.add_mem _ hφ' hψ) ?_) (hd _ (Submodule.sub_mem _ hφ' hψ) ?_)
    (hd _ (Submodule.add_mem _ hφ' (Submodule.smul_mem _ _ hψ)) ?_)
    (hd _ (Submodule.sub_mem _ hφ' (Submodule.smul_mem _ _ hψ)) ?_)
  · rw [inner_add_right, hφ0, hψ0, add_zero]
  · rw [inner_sub_right, hφ0, hψ0, sub_zero]
  · rw [inner_add_right, inner_smul_right, hφ0, hψ0, mul_zero, add_zero]
  · rw [inner_sub_right, inner_smul_right, hφ0, hψ0, mul_zero, sub_zero]

/-- **F1, ALL: THE STATEMENT OF THE TARGET'S `hFourier_spec_all`, WITH ITS SET, ON THE SECTOR.** -/
theorem bumpSector_spec_all (hinv : O4Inv2 S) {Δ : ℝ}
    (hgap : Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag hS) Δ)
    {φ ψ : OSHilbertC (osDataOfOffDiag hS)} (hφ : φ ∈ bumpSector hS) (hψ : ψ ∈ bumpSector hS)
    (f : SchwartzMap Spacetime4 ℂ)
    (hf : ∀ p ∈ VacuumOrMassShell4D Δ, minkowskiFourier f p = 0) :
    ∫ x : Spacetime4, f x *
      inner ℂ φ (stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) x ψ) = 0 := by
  have hψ' : perpC ψ ∈ bumpSector hS :=
    Submodule.sub_mem _ hψ (Submodule.smul_mem _ _ (vac_mem_bumpSector hS))
  have h1 := bumpSector_spec_perp hS hinv hgap hφ hψ' f (inner_vac_perpC ψ)
    (fun p hp ↦ hf p (Or.inr hp))
  have hf0 : ∫ x : Spacetime4, f x = 0 := by
    have h := hf 0 (Or.inl rfl)
    have e : minkowskiFourier f 0 = ∫ x : Spacetime4, f x := by
      unfold minkowskiFourier
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      show f x * Complex.exp (Complex.I * ((minkowskiInner4 0 x : ℝ) : ℂ)) = f x
      rw [minkowskiInner4_left_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    rw [← e]
    exact h
  have hsplit : ψ = perpC ψ + inner ℂ (osVacuumC (osDataOfOffDiag hS)) ψ •
      osVacuumC (osDataOfOffDiag hS) := by
    unfold perpC
    exact (sub_add_cancel _ _).symm
  have hpt : ∀ x : Spacetime4,
      f x * inner ℂ φ (stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) x ψ) =
        f x * inner ℂ φ (stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) x (perpC ψ)) +
          f x * (inner ℂ (osVacuumC (osDataOfOffDiag hS)) ψ *
            inner ℂ φ (osVacuumC (osDataOfOffDiag hS))) := by
    intro x
    conv_lhs => rw [hsplit]
    rw [map_add, map_smul, stOp_vacuum (offDiag_spaceTimeLaws hS) x, inner_add_right,
      inner_smul_right, mul_add]
  rw [integral_congr_ae (Eventually.of_forall hpt),
    integral_add (integrable_mul_inner_stOp (offDiag_spaceTimeLaws hS) f φ (perpC ψ))
      ((f.integrable (μ := volume)).mul_const _), h1, integral_mul_const, hf0, zero_mul,
    add_zero]

/-- **THE SPECTRUM OF THE SECTOR OF THE RADIAL BUMPS**: the cone, the shell, and the two statements
of the target's shape with their true sets, on the sector. -/
structure BumpSectorSpectrum (Δ : ℝ) : Prop where
  cone : ∀ v ∈ bumpSector hS,
    momentumMeasure (offDiag_spaceTimeLaws hS) v (ClosedForwardCone4D)ᶜ = 0
  shell : ∀ v ∈ bumpSector hS, inner ℂ (osVacuumC (osDataOfOffDiag hS)) v = 0 →
    momentumMeasure (offDiag_spaceTimeLaws hS) v (PositiveMassShell4D Δ)ᶜ = 0
  perp : ∀ φ ∈ bumpSector hS, ∀ ψ ∈ bumpSector hS, ∀ f : SchwartzMap Spacetime4 ℂ,
    inner ℂ (osVacuumC (osDataOfOffDiag hS)) ψ = 0 →
      (∀ p ∈ PositiveMassShell4D Δ, minkowskiFourier f p = 0) →
        ∫ x : Spacetime4, f x * inner ℂ φ
          (osST (osDataOfOffDiag hS) (spaceOp hS) (-(x 0)) (spacePart x) ψ) = 0
  all : ∀ φ ∈ bumpSector hS, ∀ ψ ∈ bumpSector hS, ∀ f : SchwartzMap Spacetime4 ℂ,
    (∀ p ∈ VacuumOrMassShell4D Δ, minkowskiFourier f p = 0) →
      ∫ x : Spacetime4, f x * inner ℂ φ
        (osST (osDataOfOffDiag hS) (spaceOp hS) (-(x 0)) (spacePart x) ψ) = 0

/-- **H2 AND F1 FOR THE DATUM OF EVERY FAMILY WITH THE FOUR PROPERTIES, THE INVARIANCE UNDER `O(4)`
AT THE ORDER 2 AND THE GAP `Δ`.** -/
theorem offDiag_bumpSectorSpectrum (hinv : O4Inv2 S) {Δ : ℝ}
    (hgap : Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag hS) Δ) :
    BumpSectorSpectrum hS Δ :=
  ⟨bumpSector_cone hS hinv, bumpSector_shell hS hinv hgap,
    fun φ hφ ψ hψ f hψ0 hf ↦ bumpSector_spec_perp hS hinv hgap hφ hψ f hψ0 hf,
    fun φ hφ ψ hψ f hf ↦ bumpSector_spec_all hS hinv hgap hφ hψ f hf⟩

end Family

/-! ## A1. On A3's hypotheses -/

section Lattice

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **A1: THE SECTOR OF THE RADIAL BUMPS OF A3'S LIMIT.**  On the hypotheses of A3 and nothing
more, on A3's one subsequence: the datum of the limit has `BumpSectorSpectrum` at A3's `Δ`.  The
limit is invariant under `O(4)` by its field `o4`.  No vector of the sector is named: that the
sector holds a vector orthogonal to the vacuum and not `0` is not proved.  None of the three
hypotheses on the lattice is proved. -/
theorem carrier_cube_bumpSector_ball {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (hN_even : ∀ m : ℕ, Even (N_lat m))
    (a_lat : ℕ → ℝ) (ha_pos : ∀ m : ℕ, 0 < a_lat m) (ha_zero : Tendsto a_lat atTop (𝓝 0))
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    (β_lat : ℕ → ℝ)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
    (hf_im : ∀ v : Spacetime4, (f v).im = 0)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0)
    (hV : ∀ m : ℕ, 0 < latVar C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
      (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
      R hR t₀ ht₀ f hf_bdd hf_pos)
    (C₀ : ℝ) (hC₀ : 1 ≤ C₀)
    (hoffB : ∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((N_lat m : ℝ) * a_lat m / 4) →
        |siteCorr C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
          (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
            R hR t₀ ht₀ f hf_bdd hf_pos) k y| ≤
          C₀ ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3))))
    (hrot : ∀ (k : ℕ) (F : OffDiagSchwartzSubmodule k),
      Tendsto (fun m : ℕ ↦
        latticeSchwinger C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
              R hR t₀ ht₀ f hf_bdd hf_pos) k
            (schwartzO4N k
              (Aperanton.ContinuumO4Restoration4D.rot01Orthogonal (3 / 5) (4 / 5) (by norm_num))
              F.1) -
          latticeSchwinger C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
              R hR t₀ ht₀ f hf_bdd hf_pos) k F.1)
        atTop (𝓝 0))
    {Δ : ℝ} (hΔ : 0 < Δ)
    (hgap : ∀ (x : PChain →₀ ℝ) {t : ℝ}, 0 ≤ t → ∀ᶠ m : ℕ in atTop,
      |form (latS C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
              R hR t₀ ht₀ f hf_bdd hf_pos)) x (shiftLin t x) -
          (form (latS C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
              R hR t₀ ht₀ f hf_bdd hf_pos)) x (Finsupp.single vac 1)) ^ 2| ≤
        (form (latS C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
              R hR t₀ ht₀ f hf_bdd hf_pos)) x x -
          (form (latS C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
              R hR t₀ ht₀ f hf_bdd hf_pos)) x (Finsupp.single vac 1)) ^ 2) *
          Real.exp (-Δ * t)) :
    ∃ ν : ℕ → ℕ, StrictMono ν ∧
      ∃ S : ∀ r : ℕ, OffDiagSchwartzSubmodule r →ₗ[ℂ] ℂ,
        (∀ (r : ℕ) (F : OffDiagSchwartzSubmodule r),
          Tendsto (fun j : ℕ ↦ latticeSchwinger C.wilsonPlaq (β_lat (ν j))
            (cube4 (N_lat (ν j))) (a_lat (ν j))
            (selfNorm C.wilsonPlaq (β_lat (ν j)) (cube4 (N_lat (ν j))) (a_lat (ν j))
              (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
              R hR t₀ ht₀ f hf_bdd hf_pos) r F.1) atTop (𝓝 (S r F))) ∧
        EuclideanFields S (C₀ * (2 ^ 16 * Real.pi ^ 4)) 8 ∧
        ∃ hS : OffDiagOSHyp S,
          Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag hS) Δ ∧
          BumpSectorSpectrum hS Δ := by
  obtain ⟨ν, hν, S, hconv, hEuc, hS, hgapD, ψ, hperp, hne⟩ :=
    carrier_cube_euclidean_gap_ball C N_lat hN_even a_lat ha_pos ha_zero hIR β_lat R hR t₀ ht₀ f
      hf_im hf_bdd hf_pos hV C₀ hC₀ hoffB hrot hΔ hgap
  exact ⟨ν, hν, S, hconv, hEuc, hS, hgapD,
    offDiag_bumpSectorSpectrum hS (o4Inv2_of_o4 hEuc.2.2.2.2.1) hgapD⟩

end Lattice

end

end Aperanton.OffDiagOSDatum

#print axioms Aperanton.OffDiagOSDatum.momentumMeasure_smul
#print axioms Aperanton.OffDiagOSDatum.momentumMeasure_parallelogram
#print axioms Aperanton.OffDiagOSDatum.isClosed_nullSub
#print axioms Aperanton.OffDiagOSDatum.bumpSector_cone
#print axioms Aperanton.OffDiagOSDatum.bumpSector_shell
#print axioms Aperanton.OffDiagOSDatum.bumpSector_spec_perp
#print axioms Aperanton.OffDiagOSDatum.bumpSector_spec_all
#print axioms Aperanton.OffDiagOSDatum.offDiag_bumpSectorSpectrum
#print axioms Aperanton.OffDiagOSDatum.carrier_cube_bumpSector_ball
