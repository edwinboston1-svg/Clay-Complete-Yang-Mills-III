/-
  Aperanton/OSBorchersPositivityAndWightmanTarget4D.lean -- ΑΝΑΓΕΝΝΗΣΙΣ (`BorchersAndTargetR`):
    YM Record §5.2 (viii)–(xi) & Clay Spec §52.2 Statement `R` (Step 11) —
    Unconditional Osterwalder–Schrader Borchers Positivity (`BorchersPosDef`),
    Hilbert-Space Unitary Weld (`wightmanGNSHilbert →ₗᵢ[ℂ] OSHilbertC`),
    Separable Relativistic Carrier `wightmanSeparableHilbert` with Global Poincaré
    Group Law, Translational Strong Continuity, Mass-Shell Spectral Support,
    Poincaré-Covariant Forward-Tube Semigroup `wightmanTubeOp`, Positive-Variance
    Excited-State Extraction (Without `TemperedConeKernel4D`), and Unconditional
    Continuum Target `R` (`groundedYangMills4D_of_meshSchedule`, Zero `hCone`!).

  Serves: `DOCS/III-OS-BORCHERS-POSITIVITY-AND-WIGHTMAN-TARGET-4D-PREREGISTRATION.md`
    (committed FIRST at `9f87867e5c`, rows `BP1`–`BP6`).

  Honest Scope Boundary (Law 29 & Law 51):
    Strictly unconditional `W = 0` axiomatic quantum field theory (Osterwalder–Schrader
    1973/1975, Vladimirov 1966, Streater–Wightman 1964; strict Clay Spec §105 compliance,
    zero conditional open-wall wrappers). Binds `OffDiagLimitLaws C₀ S`, `wightmanOfOffDiag`,
    `OSHilbertC`, `osTubeOp`, `MeshContraction`, and `GroundedYangMills4D` directly.
    Does NOT prove `(UNB)`, `hoffB`, `hrot`, or `hUrsell4_lb` on `ymExpect4D` / `swapDefect4D`,
    and does NOT prove the four-dimensional continuum Yang–Mills mass gap.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.OffDiagTubePolyBoundAndLocality4D
import Aperanton.OSPoincareAndTubeRelation4D
import Aperanton.OffDiagGapMeshLimit4D
import Aperanton.ClaySpecVacuumUnique4D
import Aperanton.OffDiagOSWightmanWeld4D
import Aperanton.SchwingerCauchyAndComputedMask4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.maxHeartbeats false
set_option linter.style.longLine false
set_option linter.style.haveILetI false
set_option linter.style.show false
set_option linter.style.lambdaSyntax false
set_option linter.style.openClassical false
set_option linter.flexible false
set_option linter.unnecessarySeqFocus false
set_option linter.unnecessarySimpa false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.hashCommand false
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 800000

open Filter Set Topology MeasureTheory Metric Finset
open scoped ComplexConjugate InnerProductSpace SchwartzMap ENNReal

namespace Aperanton.OSBorchersPositivityAndWightmanTarget4D

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClaySpecEuclideanModel4D Aperanton.ClaySpecCellReflection4D
open Aperanton.ClaySpecLatticeVariance4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.ContinuumO4Restoration4D
open Aperanton.LorentzForwardTube4D Aperanton.OSReconstructionAndJost4D
open Aperanton.OSRealTime Aperanton.OSWightmanBoundaryAndLocality4D
open Aperanton.OSGlobalPoincareGroupLaw4D Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.OffDiagOSDatum Aperanton.OffDiagTimeGap Aperanton.OffDiagBoostCurves
open Aperanton.OffDiagTubePolyBoundAndLocality4D Aperanton.OSPoincareAndTube4D
open Aperanton.OffDiagGapMesh Aperanton.ClaySpecVacuumUnique4D
open Aperanton.OffDiagOSWightmanWeld4D Aperanton.SchwingerCauchyAndComputedMask4D
open Aperanton.MellinGap (WordSystem ConeDecay halfN orthant tubeSet eucl eucl_nonneg
  isOpen_tubeSet tube_box trl trl_cons differentiableOn_integral_findim eq_of_eq_ofReal_pos)
open Aperanton.OffDiagL1 (L1N svN svN_val svN_of_mem svN_bound shellS mem_shellS
  clsCLM clsCLM_injective norm_clsCLM exists_l1_extension ext_smul_cls)
open Aperanton.L1Translates (trS trCls continuous_trCls integrable_smul_trCls
  integral_smul_trCls_comm)
open Aperanton.HolomorphicLimit (eq_of_eq_on_real_line norm_sub_le_of_bounded_ball
  norm_fderiv_le_of_bounded_ball exists_differentiableOn_limit norm_average_sub_le)
open Aperanton.OffDiagBoostCurves (datum_cwTube_differentiableOn datum_cwTube_ofReal_ofReal
  datum_norm_cwTube_le datum_coneDecay)

noncomputable section

/-! ## Section 1. Holomorphic Hilbert-Space State Kernel `tubeStateKernel` on `ForwardTubeSet (m + 1)` (`BP1`–`BP2a`) -/

/-- State-space gap shift on `TP (m + 1)`: subtracts `s₀` in slot `0` and `2 s₀` in slots `i.succ`. -/
def shiftGapState (s₀ : ℝ) {m : ℕ} (p : TP (m + 1)) : TP (m + 1) :=
  (Fin.cases (p.1 0 - ((s₀ : ℝ) : ℂ)) (fun i : Fin m ↦ p.1 i.succ - ((2 * s₀ : ℝ) : ℂ)), p.2)

lemma shiftGapState_mem_tubeSet_of_narrow {s₀ : ℝ} (hs₀ : 0 ≤ s₀) {m : ℕ} {p : TP (m + 1)}
    (hp : p ∈ tubeNarrow (m + 1) (2 * s₀)) :
    shiftGapState s₀ p ∈ tubeSet (m + 1) 3 := by
  intro j
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · have h0 := hp 0
    show eucl (fun k ↦ (p.2 0 k).im) < (p.1 0 - ((s₀ : ℝ) : ℂ)).re
    rw [Complex.sub_re, Complex.ofReal_re]
    linarith
  · have hi := hp i.succ
    show eucl (fun k ↦ (p.2 i.succ k).im) < (p.1 i.succ - ((2 * s₀ : ℝ) : ℂ)).re
    rw [Complex.sub_re, Complex.ofReal_re]
    linarith

lemma differentiable_shiftGapState (s₀ : ℝ) (m : ℕ) :
    Differentiable ℂ (shiftGapState s₀ (m := m)) := by
  refine Differentiable.prodMk (differentiable_pi.mpr fun j ↦ ?_) differentiable_snd
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · have h0 : Differentiable ℂ (fun p : TP (m + 1) ↦ p.1 0) := by
      show Differentiable ℂ ((fun x : Fin (m + 1) → ℂ ↦ x 0) ∘ (Prod.fst : TP (m + 1) → Fin (m + 1) → ℂ))
      exact (differentiable_apply (0 : Fin (m + 1))).comp differentiable_fst
    show Differentiable ℂ ((fun p : TP (m + 1) ↦ p.1 0) - fun _ ↦ ((s₀ : ℝ) : ℂ))
    exact h0.sub (differentiable_const _)
  · have hi : Differentiable ℂ (fun p : TP (m + 1) ↦ p.1 i.succ) := by
      show Differentiable ℂ ((fun x : Fin (m + 1) → ℂ ↦ x i.succ) ∘ (Prod.fst : TP (m + 1) → Fin (m + 1) → ℂ))
      exact (differentiable_apply i.succ).comp differentiable_fst
    show Differentiable ℂ ((fun p : TP (m + 1) ↦ p.1 i.succ) - fun _ ↦ ((2 * s₀ : ℝ) : ℂ))
    exact hi.sub (differentiable_const _)

/-- Cumulative time differences `(u_0^0, u_1^0 - u_0^0, …, u_m^0 - u_{m-1}^0)` of `u : SpacetimeN (m + 1)`. -/
def stateGapD {m : ℕ} (u : SpacetimeN (m + 1)) : Fin (m + 1) → ℝ :=
  Fin.cases (u 0 0) (gapD u)

/-- Shifted cumulative time differences `(u_0^0 - s₀, u_1^0 - u_0^0 - 2 s₀, …)`. -/
def stateGapT (s₀ : ℝ) {m : ℕ} (u : SpacetimeN (m + 1)) : Fin (m + 1) → ℝ :=
  Fin.cases (u 0 0 - s₀) (gapT s₀ u)

/-- Cumulative spatial differences `(u⃗_0, u⃗_1 - u⃗_0, …, u⃗_m - u⃗_{m-1})`. -/
def stateGapY {m : ℕ} (u : SpacetimeN (m + 1)) : Fin (m + 1) → Fin 3 → ℝ :=
  Fin.cases (fun k ↦ u 0 k.succ) (gapY u)

/-- Real point of cumulative differences of `h : SpacetimeN (m + 1)` in `TP (m + 1)`. -/
def stateShiftPt {m : ℕ} (h : SpacetimeN (m + 1)) : TP (m + 1) :=
  realPt (stateGapD h) (stateGapY h)

/-- Euclidean Wick-rotated cumulative difference tuple `((i u_0^0, u⃗_0), wickDiff m u)` in `ForwardTubeSet (m + 1)`. -/
def stateWickDiff (m : ℕ) (u : SpacetimeN (m + 1)) : Fin (m + 1) → Fin 4 → ℂ :=
  Fin.cases (fun μ ↦ if μ = 0 then Complex.I * ((u 0 0 : ℝ) : ℂ) else ((u 0 μ : ℝ) : ℂ))
    (wickDiff m u)

lemma shiftGapState_realPt (s₀ : ℝ) {m : ℕ} (t : Fin (m + 1) → ℝ) (y : Fin (m + 1) → Fin 3 → ℝ) :
    shiftGapState s₀ (realPt t y) =
      realPt (Fin.cases (t 0 - s₀) (fun i : Fin m ↦ t i.succ - 2 * s₀)) y := by
  refine Prod.ext (funext fun j ↦ ?_) rfl
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · show ((t 0 : ℝ) : ℂ) - ((s₀ : ℝ) : ℂ) = ((t 0 - s₀ : ℝ) : ℂ)
    rw [Complex.ofReal_sub]
  · show ((t i.succ : ℝ) : ℂ) - ((2 * s₀ : ℝ) : ℂ) = ((t i.succ - 2 * s₀ : ℝ) : ℂ)
    rw [Complex.ofReal_sub]

lemma tubeCoord_stateWickDiff (m : ℕ) (u : SpacetimeN (m + 1)) :
    tubeCoord (m + 1) (stateWickDiff m u) = realPt (stateGapD u) (stateGapY u) := by
  refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ funext fun k ↦ ?_)
  · refine Fin.cases ?_ (fun i ↦ ?_) j
    · show -Complex.I * stateWickDiff m u 0 0 = ((u 0 0 : ℝ) : ℂ)
      simp [stateWickDiff, ← mul_assoc]
    · exact congrFun (congrArg Prod.fst (tubeCoord_wickDiff m u)) i
  · refine Fin.cases ?_ (fun i ↦ ?_) j
    · show stateWickDiff m u 0 k.succ = ((u 0 k.succ : ℝ) : ℂ)
      unfold stateWickDiff
      simp [Fin.succ_ne_zero]
    · exact congrFun (congrFun (congrArg Prod.snd (tubeCoord_wickDiff m u)) i) k

lemma shiftGapState_tubeCoord_stateWickDiff (s₀ : ℝ) (m : ℕ) (u : SpacetimeN (m + 1)) :
    shiftGapState s₀ (tubeCoord (m + 1) (stateWickDiff m u)) =
      realPt (stateGapT s₀ u) (stateGapY u) := by
  rw [tubeCoord_stateWickDiff, shiftGapState_realPt]
  congr 2

lemma stateGapT_add (s₀ : ℝ) {m : ℕ} (q h : SpacetimeN (m + 1)) (j : Fin (m + 1)) :
    stateGapT s₀ (q + h) j = stateGapT s₀ q j + stateGapD h j := by
  refine Fin.cases ?_ (fun i ↦ gapT_add s₀ q h i) j
  show (q 0 0 + h 0 0) - s₀ = (q 0 0 - s₀) + h 0 0
  ring

lemma stateGapY_add {m : ℕ} (q h : SpacetimeN (m + 1)) (j : Fin (m + 1)) (k : Fin 3) :
    stateGapY (q + h) j k = stateGapY q j k + stateGapY h j k := by
  refine Fin.cases ?_ (fun i ↦ gapY_add q h i k) j
  rfl

lemma stateGapPt_add (s₀ : ℝ) {m : ℕ} (q h : SpacetimeN (m + 1)) :
    realPt (stateGapT s₀ (q + h)) (stateGapY (q + h)) =
      realPt (stateGapT s₀ q) (stateGapY q) + stateShiftPt h := by
  show _ = realPt (stateGapT s₀ q) (stateGapY q) + realPt (stateGapD h) (stateGapY h)
  rw [realPt_add]
  congr 1
  · funext j; exact stateGapT_add s₀ q h j
  · funext j k; exact stateGapY_add q h j k

/-- Euclidean configuration reconstructed from state-word parameters `(t, y)` at scale `s₀`. -/
def statePosCfg (s₀ : ℝ) {m : ℕ} (t : Fin (m + 1) → ℝ) (y : Fin (m + 1) → Fin 3 → ℝ) :
    SpacetimeN (m + 1) :=
  fun k ↦ timeVec (s₀ + t 0) + spaceVec (y 0) + wpos (2 * s₀) m (Fin.tail t) (Fin.tail y) k

lemma statePosCfg_zero (s₀ : ℝ) {m : ℕ} (t : Fin (m + 1) → ℝ) (y : Fin (m + 1) → Fin 3 → ℝ) :
    statePosCfg s₀ t y 0 = timeVec (s₀ + t 0) + spaceVec (y 0) := by
  show timeVec (s₀ + t 0) + spaceVec (y 0) + wpos (2 * s₀) m (Fin.tail t) (Fin.tail y) 0 = _
  rw [wpos_zero, add_zero]

lemma gapD_statePosCfg (s₀ : ℝ) {m : ℕ} (t : Fin (m + 1) → ℝ) (y : Fin (m + 1) → Fin 3 → ℝ)
    (i : Fin m) :
    gapD (statePosCfg s₀ t y) i = 2 * s₀ + t i.succ := by
  have h : gapD (statePosCfg s₀ t y) i = gapD (wposCfg s₀ (Fin.tail t) (Fin.tail y)) i := by
    unfold gapD statePosCfg wposCfg
    simp only [Pi.add_apply]
    ring
  rw [h, gapD_wposCfg]
  rfl

lemma stateGapT_statePosCfg (s₀ : ℝ) {m : ℕ} (t : Fin (m + 1) → ℝ)
    (y : Fin (m + 1) → Fin 3 → ℝ) (j : Fin (m + 1)) :
    stateGapT s₀ (statePosCfg s₀ t y) j = t j := by
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · show (statePosCfg s₀ t y 0) 0 - s₀ = t 0
    rw [statePosCfg_zero, Pi.add_apply, timeVec_time, spaceVec_time]
    ring
  · show gapD (statePosCfg s₀ t y) i - 2 * s₀ = t i.succ
    rw [gapD_statePosCfg]
    ring

lemma stateGapY_statePosCfg (s₀ : ℝ) {m : ℕ} (t : Fin (m + 1) → ℝ)
    (y : Fin (m + 1) → Fin 3 → ℝ) (j : Fin (m + 1)) :
    stateGapY (statePosCfg s₀ t y) j = y j := by
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · funext k
    show (statePosCfg s₀ t y 0) k.succ = y 0 k
    rw [statePosCfg_zero, Pi.add_apply, timeVec_succ, spaceVec_succ, zero_add]
  · funext k
    have h : gapY (statePosCfg s₀ t y) i k = gapY (wposCfg s₀ (Fin.tail t) (Fin.tail y)) i k := by
      unfold gapY statePosCfg wposCfg
      simp only [Pi.add_apply]
      ring
    show gapY (statePosCfg s₀ t y) i k = y i.succ k
    rw [h, gapY_wposCfg]
    rfl

lemma abs_stateGapD_le {m : ℕ} {h : SpacetimeN (m + 1)} {ε : ℝ} (hε : 0 ≤ ε) (hh : ‖h‖ ≤ ε)
    (j : Fin (m + 1)) :
    |stateGapD h j| ≤ 2 * ε := by
  refine Fin.cases ?_ (fun i ↦ abs_gapD_le hh i) j
  have h0 := abs_coord_le_of_norm hh 0 0
  show |h 0 0| ≤ 2 * ε
  linarith

lemma abs_stateGapY_le {m : ℕ} {h : SpacetimeN (m + 1)} {ε : ℝ} (hε : 0 ≤ ε) (hh : ‖h‖ ≤ ε)
    (j : Fin (m + 1)) (k : Fin 3) :
    |stateGapY h j k| ≤ 2 * ε := by
  refine Fin.cases ?_ (fun i ↦ abs_gapY_le hh i k) j
  have h0 := abs_coord_le_of_norm hh 0 k.succ
  show |h 0 k.succ| ≤ 2 * ε
  linarith

lemma norm_stateShiftPt_le {m : ℕ} {h : SpacetimeN (m + 1)} {ε : ℝ} (hε : 0 ≤ ε) (hh : ‖h‖ ≤ ε) :
    ‖stateShiftPt h‖ ≤ 2 * ε := by
  have h2ε : (0 : ℝ) ≤ 2 * ε := by linarith
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · refine (pi_norm_le_iff_of_nonneg h2ε).mpr fun j ↦ ?_
    show ‖((stateGapD h j : ℝ) : ℂ)‖ ≤ 2 * ε
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_stateGapD_le hε hh j
  · refine (pi_norm_le_iff_of_nonneg h2ε).mpr fun j ↦
      (pi_norm_le_iff_of_nonneg h2ε).mpr fun k ↦ ?_
    show ‖((stateGapY h j k : ℝ) : ℂ)‖ ≤ 2 * ε
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_stateGapY_le hε hh j k

lemma continuous_stateShiftPt (m : ℕ) :
    Continuous (stateShiftPt : SpacetimeN (m + 1) → TP (m + 1)) := by
  refine Continuous.prodMk (continuous_pi fun j ↦ ?_)
    (continuous_pi fun j ↦ continuous_pi fun k ↦ ?_)
  · refine Fin.cases ?_ (fun i ↦ ?_) j
    · show Continuous (fun a : SpacetimeN (m + 1) ↦ ((a 0 0 : ℝ) : ℂ))
      exact Complex.continuous_ofReal.comp
        ((continuous_apply (0 : Fin 4)).comp (continuous_apply (0 : Fin (m + 1))))
    · show Continuous (fun a : SpacetimeN (m + 1) ↦ ((a i.succ 0 - a i.castSucc 0 : ℝ) : ℂ))
      exact Complex.continuous_ofReal.comp
        (Continuous.sub
          (f := fun a : SpacetimeN (m + 1) ↦ a i.succ 0)
          (g := fun a : SpacetimeN (m + 1) ↦ a i.castSucc 0)
          ((continuous_apply (0 : Fin 4)).comp (continuous_apply i.succ))
          ((continuous_apply (0 : Fin 4)).comp (continuous_apply i.castSucc)))
  · refine Fin.cases ?_ (fun i ↦ ?_) j
    · show Continuous (fun a : SpacetimeN (m + 1) ↦ ((a 0 k.succ : ℝ) : ℂ))
      exact Complex.continuous_ofReal.comp
        ((continuous_apply k.succ).comp (continuous_apply (0 : Fin (m + 1))))
    · show Continuous (fun a : SpacetimeN (m + 1) ↦
        ((a i.succ k.succ - a i.castSucc k.succ : ℝ) : ℂ))
      exact Complex.continuous_ofReal.comp
        (Continuous.sub
          (f := fun a : SpacetimeN (m + 1) ↦ a i.succ k.succ)
          (g := fun a : SpacetimeN (m + 1) ↦ a i.castSucc k.succ)
          ((continuous_apply k.succ).comp (continuous_apply i.succ))
          ((continuous_apply k.succ).comp (continuous_apply i.castSucc)))

lemma add_stateShiftPt_margin {m : ℕ} {p : TP (m + 1)} {h : SpacetimeN (m + 1)} {g ε : ℝ}
    (hε : 0 ≤ ε) (hh : ‖h‖ ≤ ε) (j : Fin (m + 1))
    (hp : eucl (fun k ↦ (p.2 j k).im) + g ≤ (p.1 j).re) :
    eucl (fun k ↦ ((p + stateShiftPt h).2 j k).im) + (g - 2 * ε) ≤
      ((p + stateShiftPt h).1 j).re := by
  have him : (fun k ↦ ((p + stateShiftPt h).2 j k).im) = fun k ↦ (p.2 j k).im := by
    funext k
    show (p.2 j k + ((stateGapY h j k : ℝ) : ℂ)).im = (p.2 j k).im
    rw [Complex.add_im, Complex.ofReal_im, add_zero]
  have hre : ((p + stateShiftPt h).1 j).re = (p.1 j).re + stateGapD h j := by
    show (p.1 j + ((stateGapD h j : ℝ) : ℂ)).re = (p.1 j).re + stateGapD h j
    rw [Complex.add_re, Complex.ofReal_re]
  rw [him, hre]
  have h1 := (abs_le.mp (abs_stateGapD_le hε hh j)).1
  linarith

lemma norm_add_stateShiftPt_le {m : ℕ} {p : TP (m + 1)} {h : SpacetimeN (m + 1)} {ε : ℝ}
    (hε : 0 ≤ ε) (hh : ‖h‖ ≤ ε) (j : Fin (m + 1)) :
    ‖(p + stateShiftPt h).1 j‖ ≤ ‖p.1 j‖ + 2 * ε := by
  have h1 : ‖(p + stateShiftPt h).1 j‖ ≤ ‖p.1 j‖ + ‖((stateGapD h j : ℝ) : ℂ)‖ :=
    norm_add_le _ _
  rw [Complex.norm_real, Real.norm_eq_abs] at h1
  linarith [abs_stateGapD_le hε hh j]

/-- Polymorphic identity theorem on `tubeNarrow` for Banach-space-valued holomorphic functions. -/
theorem eqOn_tubeNarrow_vec {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {r : ℕ} {ρ : ℝ} {F G : TP r → X}
    (hF : DifferentiableOn ℂ F (tubeNarrow r ρ)) (hG : DifferentiableOn ℂ G (tubeNarrow r ρ))
    (hreal : ∀ (t : Fin r → ℝ) (y : Fin r → Fin 3 → ℝ), (∀ j, ρ < t j) →
      F (realPt t y) = G (realPt t y))
    {p : TP r} (hp : p ∈ tubeNarrow r ρ) : F p = G p := by
  let a : TP r := realPt (fun j ↦ (p.1 j).re) (fun j k ↦ (p.2 j k).re)
  let b : TP r := realPt (fun j ↦ (p.1 j).im) (fun j k ↦ (p.2 j k).im)
  have hab : a + Complex.I • b = p := by
    refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ funext fun k ↦ ?_)
    · show (((p.1 j).re : ℝ) : ℂ) + Complex.I * (((p.1 j).im : ℝ) : ℂ) = p.1 j
      rw [mul_comm]; exact Complex.re_add_im (p.1 j)
    · show (((p.2 j k).re : ℝ) : ℂ) + Complex.I * (((p.2 j k).im : ℝ) : ℂ) = p.2 j k
      rw [mul_comm]; exact Complex.re_add_im (p.2 j k)
  have hsub : ∀ s : ℝ, a - (s : ℂ) • b =
      realPt (fun j ↦ (p.1 j).re - s * (p.1 j).im) (fun j k ↦ (p.2 j k).re - s * (p.2 j k).im) := by
    intro s
    refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ funext fun k ↦ ?_)
    · show (((p.1 j).re : ℝ) : ℂ) - (s : ℂ) * (((p.1 j).im : ℝ) : ℂ) =
        (((p.1 j).re - s * (p.1 j).im : ℝ) : ℂ)
      rw [Complex.ofReal_sub, Complex.ofReal_mul]
    · show (((p.2 j k).re : ℝ) : ℂ) - (s : ℂ) * (((p.2 j k).im : ℝ) : ℂ) =
        (((p.2 j k).re - s * (p.2 j k).im : ℝ) : ℂ)
      rw [Complex.ofReal_sub, Complex.ofReal_mul]
  have haU : a ∈ tubeNarrow r ρ := by
    rw [realPt_mem_tubeNarrow]
    intro j
    linarith [hp j, eucl_nonneg (fun k ↦ (p.2 j k).im)]
  have habU : a + Complex.I • b ∈ tubeNarrow r ρ := hab.symm ▸ hp
  have key := eq_of_eq_on_real_line (isOpen_tubeNarrow r ρ) (convex_tubeNarrow r ρ) hF hG haU
    habU (fun s hs ↦ by
      rw [hsub s] at hs ⊢
      exact hreal _ _ (realPt_mem_tubeNarrow.mp hs))
  rwa [hab] at key

/-- Polymorphic Hahn–Banach extension of any `L¹`-bounded linear functional on `SchwartzMap`. -/
lemma exists_l1_functional_of_schwartz_bound (k : ℕ)
    (f₀ : SchwartzMap (SpacetimeN k) ℂ →ₗ[ℂ] ℂ) {M₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (hbd : ∀ H : SchwartzMap (SpacetimeN k) ℂ, ‖f₀ H‖ ≤ M₀ * ∫ x : SpacetimeN k, ‖H x‖) :
    ∃ Fb : L1N k →L[ℂ] ℂ, ∀ H : SchwartzMap (SpacetimeN k) ℂ, Fb (clsCLM k H) = f₀ H := by
  let ι : SchwartzMap (SpacetimeN k) ℂ →ₗ[ℂ] L1N k := (clsCLM k).toLinearMap
  let e : SchwartzMap (SpacetimeN k) ℂ ≃ₗ[ℂ] LinearMap.range ι :=
    LinearEquiv.ofInjective ι (clsCLM_injective k)
  let s : LinearMap.range ι →ₗ[ℂ] ℂ := f₀.comp e.symm.toLinearMap
  have hs : ∀ H : SchwartzMap (SpacetimeN k) ℂ, s (e H) = f₀ H := fun H ↦ by
    show f₀ (e.symm (e H)) = f₀ H
    rw [LinearEquiv.symm_apply_apply]
  have hbound : ∀ y : LinearMap.range ι, ‖s y‖ ≤ M₀ * ‖y‖ := by
    intro y
    obtain ⟨H, rfl⟩ := e.surjective y
    have hn : ‖e H‖ = ∫ x : SpacetimeN k, ‖H x‖ := by
      show ‖((e H : LinearMap.range ι) : L1N k)‖ = _
      exact norm_clsCLM k H
    rw [hs H, hn]
    exact hbd H
  obtain ⟨g, hg, -⟩ := exists_extension_norm_eq (LinearMap.range ι) (s.mkContinuous M₀ hbound)
  refine ⟨g, fun H ↦ ?_⟩
  have h1 := hg (e H)
  rw [LinearMap.mkContinuous_apply, hs H] at h1
  exact h1

/-- Reflected product Schwartz test function of a generator `Q : PChain` (before slot reversal). -/
def chainReflProd (Q : PChain) : SchwartzMap (SpacetimeN Q.r) ℂ :=
  schwartzProdOfCpt Q.r Q.toChain.R (fun i ↦ reflFn (Q.f i)) Q.toChain.hR
    (fun i ↦ reflFn_bdd (Q.toChain.hBdd i))

lemma chainReflProd_im (Q : PChain) (y : SpacetimeN Q.r) :
    (chainReflProd Q y).im = 0 := by
  unfold chainReflProd
  rw [schwartzProdOfCpt_apply]
  have hreal : ∀ i : Fin Q.r, reflFn (Q.f i) (y i) = (((reflFn (Q.f i) (y i)).re : ℝ) : ℂ) := by
    intro i
    apply Complex.ext
    · rw [Complex.ofReal_re]
    · rw [Complex.ofReal_im, reflFn_apply]
      exact Q.toChain.hReal i _
  have hp : (∏ i : Fin Q.r, reflFn (Q.f i) (y i)) =
      (((∏ i : Fin Q.r, (reflFn (Q.f i) (y i)).re : ℝ)) : ℂ) := by
    conv_lhs => arg 2; ext i; rw [hreal i]
    rw [Complex.ofReal_prod]
  rw [hp, Complex.ofReal_im]

lemma star_chainReflProd_leftRev {s : ℕ} (Q : PChain) (x : SpacetimeN (Q.r + s)) :
    star (chainReflProd Q (leftRevCLM Q.r s x)) =
      ∏ i : Fin Q.r, reflFn (Q.f (Fin.rev i)) (x (Fin.castAdd s i)) := by
  have him := chainReflProd_im Q (leftRevCLM Q.r s x)
  have hst : star (chainReflProd Q (leftRevCLM Q.r s x)) = chainReflProd Q (leftRevCLM Q.r s x) := by
    apply Complex.ext <;> simp [him]
  rw [hst]
  unfold chainReflProd
  rw [schwartzProdOfCpt_apply]
  refine Finset.prod_equiv Fin.revPerm (fun _ ↦ by simp) fun i _ ↦ ?_
  simp [leftRevCLM, Fin.rev_rev]

lemma norm_schwartzStarRevProd_l1 (r s : ℕ) (F : SchwartzMap (SpacetimeN r) ℂ)
    (H : SchwartzMap (SpacetimeN s) ℂ) :
    ∫ x : SpacetimeN (r + s), ‖schwartzStarRevProd r s F H x‖ =
      (∫ y : SpacetimeN r, ‖F (fun i ↦ y (Fin.rev i))‖) * ∫ z : SpacetimeN s, ‖H z‖ := by
  have hcongr : ∀ x : SpacetimeN (r + s),
      ‖schwartzStarRevProd r s F H x‖ =
        ‖F (fun i ↦ x (Fin.castAdd s (Fin.rev i)))‖ * ‖H (fun j ↦ x (Fin.natAdd r j))‖ := by
    intro x
    rw [schwartzStarRevProd_apply, norm_mul, norm_star]
    rfl
  simp_rw [hcongr]
  exact integral_block_mul r s
    (fun y : SpacetimeN r ↦ ‖F (fun i ↦ y (Fin.rev i))‖)
    (fun z : SpacetimeN s ↦ ‖H z‖)

/-- Minimum inter-slab and zero-time gap of `Q : PChain`. -/
def chainGapWidth (Q : PChain) : ℝ :=
  open Classical in
  let s1 : Finset ℝ := insert (1 : ℝ) (Finset.univ.image Q.toChain.tLow)
  let s2 : Finset ℝ := ((Finset.univ.filter fun p : Fin Q.r × Fin Q.r ↦ p.1 < p.2).image
    fun p ↦ Q.toChain.tLow p.2 - Q.toChain.tHigh p.1) ∪ s1
  s2.min' (Finset.Nonempty.mono Finset.subset_union_right (Finset.insert_nonempty _ _))

lemma chainGapWidth_pos (Q : PChain) : 0 < chainGapWidth Q := by
  classical
  unfold chainGapWidth
  dsimp only
  rw [Finset.lt_min'_iff]
  intro t ht
  rcases Finset.mem_union.mp ht with htL | htR
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp htL
    exact sub_pos.mpr (Q.toChain.hOrder p.1 p.2 (Finset.mem_filter.mp hp).2)
  · rcases Finset.mem_insert.mp htR with rfl | htR'
    · exact one_pos
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp htR'
      exact Q.toChain.hPos k

lemma chainGapWidth_gapBounds (Q : PChain) :
    GapBounds Q.toChain.tLow Q.toChain.tHigh (chainGapWidth Q) := by
  classical
  unfold chainGapWidth
  dsimp only
  refine ⟨fun k ↦ ?_, fun i j hij ↦ ?_⟩
  · exact Finset.min'_le _ _ (Finset.mem_union_right _
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ k))))
  · have hmem_f : (i, j) ∈ Finset.univ.filter (fun p : Fin Q.r × Fin Q.r ↦ p.1 < p.2) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hij⟩
    have hle := Finset.min'_le
      (((Finset.univ.filter fun p : Fin Q.r × Fin Q.r ↦ p.1 < p.2).image
        fun p ↦ Q.toChain.tLow p.2 - Q.toChain.tHigh p.1) ∪
        insert (1 : ℝ) (Finset.univ.image Q.toChain.tLow))
      (Q.toChain.tLow j - Q.toChain.tHigh i)
      (Finset.mem_union_left _
        (Finset.mem_image_of_mem (fun p : Fin Q.r × Fin Q.r ↦ Q.toChain.tLow p.2 - Q.toChain.tHigh p.1) hmem_f))
    linarith

/-- Unit-prefixed bump letter tuple `([], [Λ_n], …, [Λ_n])` of length `m + 2` (`m + 1` gaps). -/
def stateLetters (s₀ : ℝ) (hs₀ : 0 < s₀) (m n : ℕ) :
    Fin (m + 1 + 1) → List (LetterM (s₀ / 2)) :=
  Fin.cons [] (fun _ : Fin (m + 1) ↦ [bumpLetterM s₀ (rad s₀ n) (rad_pos hs₀ n) (two_rad_le s₀ n)])

lemma stateLetters_ord_sum (s₀ : ℝ) (hs₀ : 0 < s₀) (m n : ℕ) :
    ∑ j : Fin (m + 1 + 1), (stateLetters s₀ hs₀ m n j).length = m + 1 := by
  rw [Fin.sum_univ_succ]
  simp [stateLetters]

lemma stateLetters_nu_prod (C₀ s₀ : ℝ) (hs₀ : 0 < s₀) (m n : ℕ) :
    ∏ j : Fin (m + 1 + 1), nuL (growA C₀ (s₀ / 2)) (lettersOf (stateLetters s₀ hs₀ m n j)) =
      growA C₀ (s₀ / 2) ^ (m + 1) := by
  rw [Fin.prod_univ_succ]
  have h0 : nuL (growA C₀ (s₀ / 2)) (lettersOf (stateLetters s₀ hs₀ m n 0)) = 1 := by
    simp [stateLetters, lettersOf, nuL_nil]
  have hs : ∀ i : Fin (m + 1),
      nuL (growA C₀ (s₀ / 2)) (lettersOf (stateLetters s₀ hs₀ m n i.succ)) = growA C₀ (s₀ / 2) := by
    intro i
    dsimp [stateLetters]
    show nuL (growA C₀ (s₀ / 2)) [(bumpLetterM s₀ (rad s₀ n) (rad_pos hs₀ n) (two_rad_le s₀ n)).1] = _
    rw [nuL_cons, nuL_nil, l1n_bumpLetterM, mul_one, mul_one]
  rw [h0, one_mul, Finset.prod_congr rfl fun i _ ↦ hs i, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

/-- Hilbert-space bump-word tube vector `V^{s₀}_n(p) ∈ OSHilbertC (osDataOfOffDiag hS)`. -/
def Vn {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ} (hS : OffDiagOSHyp S)
    {s₀ : ℝ} (hs₀ : 0 < s₀) (m n : ℕ) (p : TP (m + 1)) :
    OSHilbertC (osDataOfOffDiag hS) :=
  (wordSys hS (s₀ / 2)).cwTube tauM (m + 1) (stateLetters s₀ hs₀ m n) p.1 p.2

/-- Banach-space-valued tube average of `V : TP (m + 1) → X` against `ω : SpacetimeN (m + 1) → ℂ`. -/
def vecTubeAvg {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {m : ℕ}
    (ω : SpacetimeN (m + 1) → ℂ) (V : TP (m + 1) → X) (p : TP (m + 1)) : X :=
  ∫ h : SpacetimeN (m + 1), ω h • V (p + stateShiftPt h)

section StateKernel

variable {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
variable {C₀ : ℝ} (hC₀ : 1 ≤ C₀) (hlaws : OffDiagLimitLaws C₀ S)
  (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
    S n (offDiagO4N n R F) = S n F)
  (hreal : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
    (∀ x : SpacetimeN n, (F.1 x).im = 0) → (S n F).im = 0)

/-- Two vectors in `OSHilbertC` that have the same inner product with every generator `chainVec hS Q` are equal. -/
lemma eq_of_forall_inner_chainVec (hS : OffDiagOSHyp S)
    {v₁ v₂ : OSHilbertC (osDataOfOffDiag hS)}
    (h : ∀ Q : PChain, inner ℂ (chainVec hS Q) v₁ = inner ℂ (chainVec hS Q) v₂) :
    v₁ = v₂ := by
  let w := v₁ - v₂
  have hwQ : ∀ Q : PChain, inner ℂ (chainVec hS Q) w = 0 := fun Q ↦ by
    dsimp [w]
    rw [inner_sub_right, h Q, sub_self]
  have hspan : ∀ u ∈ Submodule.span ℂ (Set.range (chainVec hS)), inner ℂ u w = 0 := by
    intro u hu
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨Q, rfl⟩; exact hwQ Q
    · exact inner_zero_left w
    · intro a b _ _ ha hb; rw [inner_add_left, ha, hb, add_zero]
    · intro c a _ ha; rw [inner_smul_left, ha, mul_zero]
  have hclosed : IsClosed {u : OSHilbertC (osDataOfOffDiag hS) | inner ℂ u w = 0} :=
    isClosed_eq (continuous_inner.comp (continuous_id.prodMk continuous_const)) continuous_const
  have huniv : {u : OSHilbertC (osDataOfOffDiag hS) | inner ℂ u w = 0} = Set.univ := by
    rw [← hclosed.closure_eq]
    exact Dense.closure_eq ((dense_span_chainVec hS).mono fun u hu ↦ hspan u hu)
  have hww : inner ℂ w w = 0 := by
    have hm : w ∈ ({u : OSHilbertC (osDataOfOffDiag hS) | inner ℂ u w = 0} : Set _) := by
      rw [huniv]; trivial
    exact hm
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hww)

/-- Explicit generator decomposition of `(wordSys hS μ).wg` for unit-prefixed letters `([], [Λ], …, [Λ])`. -/
lemma stateWord_wg_eq (hS : OffDiagOSHyp S) {μ : ℝ} (Λ : LetterM μ) (m : ℕ)
    (t : Fin (m + 1) → ℝ) (y : Fin (m + 1) → Fin 3 → ℝ) (ht : ∀ j, 0 < t j) :
    (wordSys hS μ).wg (m + 1) (trl tauM (m + 1) (Fin.cons [] (fun _ : Fin (m + 1) ↦ [Λ])) y) t =
      ((((wordSys hS μ).wg m (trl tauM m (fun _ : Fin (m + 1) ↦ [Λ]) (Fin.tail y))
        (Fin.tail t)).strans (y 0)).shift (t 0) (ht 0).le) := by
  have hw := wg_tauM hS (y 0) m (trl tauM m (fun _ : Fin (m + 1) ↦ [Λ]) (Fin.tail y))
    (Fin.tail t) (fun i ↦ ht i.succ)
  rw [trl_cons, WordSystem.wg_cons]
  have htau0 : tauM (y 0) ([] : List (LetterM μ)) = [] := rfl
  show preList (lettersOf (tauM (y 0) ([] : List (LetterM μ))))
    (shiftT (t 0) ((wordSys hS μ).wg m
      (fun j ↦ tauM (y 0) (trl tauM m (fun _ ↦ [Λ]) (Fin.tail y) j)) (Fin.tail t))) = _
  rw [htau0, show lettersOf ([] : List (LetterM μ)) = [] from rfl, preList_nil,
    hw, shiftT_of_nonneg (ht 0).le]

lemma stateWord_r (hS : OffDiagOSHyp S) {μ : ℝ} (Λ : LetterM μ) (m : ℕ)
    (t : Fin (m + 1) → ℝ) (y : Fin (m + 1) → Fin 3 → ℝ) (ht : ∀ j, 0 < t j) :
    ((wordSys hS μ).wg (m + 1)
      (trl tauM (m + 1) (Fin.cons [] (fun _ : Fin (m + 1) ↦ [Λ])) y) t).r = m + 1 := by
  rw [stateWord_wg_eq hS Λ m t y ht]
  exact wordOne_r hS Λ m (Fin.tail t) (Fin.tail y) (fun i ↦ ht i.succ)

lemma evalP_stateWord_bump (hS : OffDiagOSHyp S) {s₀ ε : ℝ} (hs₀ : 0 < s₀)
    (hε : 0 < ε) (hεs : 2 * ε ≤ s₀) (m : ℕ) (u : SpacetimeN (m + 1))
    (hu : ∀ j : Fin (m + 1), 0 < stateGapT s₀ u j) (z : SpacetimeN (m + 1)) :
    evalP ((wordSys hS (s₀ / 2)).wg (m + 1)
      (trl tauM (m + 1) (Fin.cons [] (fun _ : Fin (m + 1) ↦ [bumpLetterM s₀ ε hε hεs]))
        (stateGapY u)) (stateGapT s₀ u)) (seqOf z) =
      trS u (prodBump ε hε (m + 1)) z := by
  let Λ := bumpLetterM s₀ ε hε hεs
  rw [stateWord_wg_eq hS Λ m (stateGapT s₀ u) (stateGapY u) hu,
    evalP_shift, evalP_strans,
    evalP_wordOne hS Λ m (Fin.tail (stateGapT s₀ u)) (Fin.tail (stateGapY u)) (fun i ↦ hu i.succ)]
  have htail_t : Fin.tail (stateGapT s₀ u) = gapT s₀ u := funext fun _ ↦ rfl
  have htail_y : Fin.tail (stateGapY u) = gapY u := funext fun _ ↦ rfl
  rw [htail_t, htail_y, trS_prodBump_apply, ← Fin.prod_univ_eq_prod_range _ (m + 1)]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [seqOf_val]
  show nbump ε hε ((z k - timeVec (u 0 0 - s₀) - spaceVec (fun l ↦ u 0 l.succ) -
      wpos (2 * s₀) m (gapT s₀ u) (gapY u) k) - timeVec s₀) =
    nbump ε hε (z k - u k)
  congr 1
  have hc := centre_eq_wpos s₀ u k k.2
  have hk_eta : (⟨(k : ℕ), k.2⟩ : Fin (m + 1)) = k := Fin.eta k k.2
  rw [hk_eta] at hc
  funext μ
  refine Fin.cases ?_ (fun l ↦ ?_) μ
  · have hc0 := congrFun hc 0
    simp only [Pi.sub_apply, Pi.add_apply, timeVec_time, spaceVec_time] at hc0 ⊢
    linarith
  · have hcl := congrFun hc l.succ
    simp only [Pi.sub_apply, Pi.add_apply, timeVec_succ, spaceVec_succ] at hcl ⊢
    linarith

include ho4 in
theorem Vn_differentiableOn {s₀ : ℝ} (hs₀ : 0 < s₀) (m n : ℕ) :
    DifferentiableOn ℂ (Vn (hlaws.osHyp hC₀) hs₀ m n) (tubeSet (m + 1) 3) :=
  datum_cwTube_differentiableOn hC₀ hlaws ho4 (half_pos hs₀) (m + 1) (stateLetters s₀ hs₀ m n)

include ho4 in
theorem Vn_bound {s₀ : ℝ} (hs₀ : 0 < s₀) {g Z : ℝ} (hg : 0 < g) (hZ : 0 ≤ Z) (m : ℕ) :
    ∃ M : ℝ, ∀ (n : ℕ) (p : TP (m + 1)),
      (∀ j, ‖p.1 j‖ ≤ Z ∧ eucl (fun k ↦ (p.2 j k).im) + g ≤ (p.1 j).re) →
      ‖Vn (hlaws.osHyp hC₀) hs₀ m n p‖ ≤ M := by
  obtain ⟨C', -, hC'⟩ := datum_norm_cwTube_le hC₀ hlaws ho4 (half_pos hs₀) hg hZ (m + 1)
  refine ⟨C' (m + 1) * growA C₀ (s₀ / 2) ^ (m + 1), fun n p hp ↦ ?_⟩
  have h1 := hC' (stateLetters s₀ hs₀ m n) p.1 p.2 hp
  rwa [stateLetters_ord_sum s₀ hs₀ m n, stateLetters_nu_prod C₀ s₀ hs₀ m n] at h1

include ho4 hreal in
lemma inner_chainVec_Vn_gap {s₀ : ℝ} (hs₀ : 0 < s₀) (m n : ℕ) (Q : PChain)
    (u : SpacetimeN (m + 1)) (hu : ∀ j : Fin (m + 1), 0 < stateGapT s₀ u j) :
    inner ℂ (chainVec (hlaws.osHyp hC₀) Q)
      (Vn (hlaws.osHyp hC₀) hs₀ m n (realPt (stateGapT s₀ u) (stateGapY u))) =
      svN S (Q.r + (m + 1))
        (schwartzStarRevProd Q.r (m + 1) (chainReflProd Q) (trS u (Pn hs₀ m n))) := by
  let hS := hlaws.osHyp hC₀
  let Λ := bumpLetterM s₀ (rad s₀ n) (rad_pos hs₀ n) (two_rad_le s₀ n)
  have h1 := datum_cwTube_ofReal_ofReal hC₀ hlaws ho4 (half_pos hs₀) (m + 1)
    (stateLetters s₀ hs₀ m n) (t := stateGapT s₀ u) hu (stateGapY u)
  change inner ℂ (chainVec hS Q)
    ((wordSys hS (s₀ / 2)).cwTube tauM (m + 1) (stateLetters s₀ hs₀ m n)
      (fun j ↦ ((stateGapT s₀ u j : ℝ) : ℂ))
      (fun j k ↦ ((stateGapY u j k : ℝ) : ℂ))) = _
  rw [h1, inner_chainVec,
    kern_eq_pairVal (pairVal_symm_of_perm_o4 hlaws.perm ho4) (pairVal_im_eq_zero_of_real hreal)]
  let P := (wordSys hS (s₀ / 2)).wg (m + 1)
    (trl tauM (m + 1) (stateLetters s₀ hs₀ m n) (stateGapY u)) (stateGapT s₀ u)
  have hPr : P.r = m + 1 := stateWord_r hS Λ m (stateGapT s₀ u) (stateGapY u) hu
  have hcast : Q.toChain.r + P.toChain.r = Q.r + (m + 1) := by
    show Q.r + P.r = Q.r + (m + 1)
    rw [hPr]
  refine (svN_eq_of_cast S hcast (timeOrderedOSPairOffDiag Q.toChain P.toChain)
    (schwartzStarRevProd Q.r (m + 1) (chainReflProd Q) (trS u (Pn hs₀ m n))) fun x ↦ ?_).symm
  rw [schwartzStarRevProd_apply, star_chainReflProd_leftRev,
    pair_apply_block Q.toChain P.toChain (fun k ↦ x (Fin.cast hcast k))]
  have hfacL : (∏ i : Fin Q.toChain.r, reflFn (Q.toChain.f (Fin.rev i))
        (x (Fin.cast hcast (Fin.castAdd P.toChain.r i)))) =
      ∏ i : Fin Q.r, reflFn (Q.f (Fin.rev i)) (x (Fin.castAdd (m + 1) i)) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hi : Fin.cast hcast (Fin.castAdd P.toChain.r i) = Fin.castAdd (m + 1) i := by
      ext; rfl
    rw [hi]
  have hfacR : (∏ j : Fin P.toChain.r, P.toChain.f j
        (x (Fin.cast hcast (Fin.natAdd Q.toChain.r j)))) =
      trS u (Pn hs₀ m n) (rightPartCLM Q.r (m + 1) x) := by
    have hev := evalP_stateWord_bump hS hs₀ (rad_pos hs₀ n) (two_rad_le s₀ n) m u hu
      (rightPartCLM Q.r (m + 1) x)
    show _ = trS u (prodBump (rad s₀ n) (rad_pos hs₀ n) (m + 1)) (rightPartCLM Q.r (m + 1) x)
    rw [← hev]
    unfold evalP
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hj : (j : ℕ) < m + 1 := lt_of_lt_of_eq j.2 hPr
    have heq : seqOf (rightPartCLM Q.r (m + 1) x) (j : ℕ) =
        x (Fin.cast hcast (Fin.natAdd Q.toChain.r j)) := by
      have hseq : seqOf (rightPartCLM Q.r (m + 1) x) (j : ℕ) =
          rightPartCLM Q.r (m + 1) x ⟨j, hj⟩ := by
        unfold seqOf; rw [dite_eq_left hj]
      rw [hseq]
      show x (Fin.natAdd Q.r ⟨j, hj⟩) = x (Fin.cast hcast (Fin.natAdd Q.toChain.r j))
      congr 1
    rw [heq]; unfold P stateLetters; rfl
  rw [hfacL, hfacR]

lemma starRevProd_chain_Pn_mem_shell {s₀ : ℝ} (hs₀ : 0 < s₀) (Q : PChain) (m a b : ℕ)
    {q u : SpacetimeN (m + 1)} (hq0 : s₀ ≤ q 0 0)
    (hq_gap : ∀ i : Fin m, 2 * s₀ ≤ gapD q i)
    (hsmall : 8 * (rad s₀ a + rad s₀ b) ≤ s₀)
    (hu : Pn hs₀ m a (u - q) ≠ 0) :
    schwartzStarRevProd Q.r (m + 1) (chainReflProd Q) (trS u (Pn hs₀ m b)) ∈
      shellS (Q.r + (m + 1)) (min (chainGapWidth Q) (s₀ / 2)) := by
  let δ := min (chainGapWidth Q) (s₀ / 2)
  have hδ : 0 < δ := lt_min (chainGapWidth_pos Q) (half_pos hs₀)
  have hδ_s : δ ≤ s₀ / 2 := min_le_right _ _
  have hδ_Q : δ ≤ chainGapWidth Q := min_le_left _ _
  have hgapQ := chainGapWidth_gapBounds Q
  have hra := rad_pos hs₀ a
  have hrb := rad_pos hs₀ b
  have hu_near : ∀ k : Fin (m + 1), ∀ μ : Fin 4, |u k μ - q k μ| < rad s₀ a := fun k μ ↦
    abs_coord_lt_of_Pn hs₀ hu k μ
  have hq_time_pos : ∀ k : Fin (m + 1), s₀ ≤ q k 0 := by
    intro k
    rcases eq_or_lt_of_le (Nat.zero_le (k : ℕ)) with hk0 | hkpos
    · have hk : k = 0 := Fin.ext hk0.symm
      rw [hk]; exact hq0
    · have hsep := time_sep q (by linarith : (0 : ℝ) ≤ 2 * s₀) hq_gap k k.2 0 hkpos
      have h0 : q ⟨0, lt_trans hkpos k.2⟩ 0 = q 0 0 := rfl
      linarith
  have hsep : ∀ x : SpacetimeN (Q.r + (m + 1)),
      schwartzStarRevProd Q.r (m + 1) (chainReflProd Q) (trS u (Pn hs₀ m b)) x ≠ 0 →
      ∀ l₁ l₂ : Fin (Q.r + (m + 1)), l₁ ≠ l₂ → δ ^ 2 ≤ euclidNormSq4 (x l₁ - x l₂) := by
    intro x hx l₁ l₂ hne
    rw [schwartzStarRevProd_apply, star_chainReflProd_leftRev] at hx
    have hxL : ∀ i : Fin Q.r, reflFn (Q.f (Fin.rev i)) (x (Fin.castAdd (m + 1) i)) ≠ 0 := by
      intro i h0
      apply hx
      rw [Finset.prod_eq_zero (Finset.mem_univ i) h0, zero_mul]
    have hxR : trS u (Pn hs₀ m b) (rightPartCLM Q.r (m + 1) x) ≠ 0 :=
      right_ne_zero_of_mul hx
    have hxR_coord : ∀ j : Fin (m + 1), ∀ μ : Fin 4,
        |x (Fin.natAdd Q.r j) μ - q j μ| < rad s₀ a + rad s₀ b := by
      intro j μ
      have h1 : |x (Fin.natAdd Q.r j) μ - u j μ| < rad s₀ b :=
        abs_coord_lt_of_Pn hs₀ (h := rightPartCLM Q.r (m + 1) x - u) hxR j μ
      have h2 := hu_near j μ
      have htri := abs_add_le (x (Fin.natAdd Q.r j) μ - u j μ) (u j μ - q j μ)
      have heq : (x (Fin.natAdd Q.r j) μ - u j μ) + (u j μ - q j μ) =
          x (Fin.natAdd Q.r j) μ - q j μ := by ring
      rw [heq] at htri
      linarith
    have hxL_slab : ∀ i : Fin Q.r,
        -Q.toChain.tHigh (Fin.rev i) ≤ x (Fin.castAdd (m + 1) i) 0 ∧
        x (Fin.castAdd (m + 1) i) 0 ≤ -Q.toChain.tLow (Fin.rev i) := by
      intro i
      have hnz : Q.f (Fin.rev i) (timeReflEquiv4 (x (Fin.castAdd (m + 1) i))) ≠ 0 := hxL i
      have hs := Q.toChain.hSlab (Fin.rev i) _ hnz
      have ht0 : (timeReflEquiv4 (x (Fin.castAdd (m + 1) i))) 0 = -x (Fin.castAdd (m + 1) i) 0 :=
        rfl
      rw [ht0] at hs
      exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have key : ∀ a₁ a₂ : Fin (Q.r + (m + 1)), a₁ < a₂ → δ ≤ |x a₂ 0 - x a₁ 0| := by
      intro a₁ a₂
      refine Fin.addCases (fun i₁ ↦ ?_) (fun j₁ ↦ ?_) a₁
      · refine Fin.addCases (fun i₂ hlt ↦ ?_) (fun j₂ _ ↦ ?_) a₂
        · have hi : i₁ < i₂ := by
            simp only [Fin.lt_def, Fin.val_castAdd] at hlt ⊢
            exact hlt
          have hrev : Fin.rev i₂ < Fin.rev i₁ := Fin.rev_lt_rev.mpr hi
          have h1 := (hxL_slab i₁).2
          have h2 := (hxL_slab i₂).1
          have hg := hgapQ.2 (Fin.rev i₂) (Fin.rev i₁) hrev
          have hpos : δ ≤ x (Fin.castAdd (m + 1) i₂) 0 - x (Fin.castAdd (m + 1) i₁) 0 := by
            linarith
          exact hpos.trans (le_abs_self _)
        · have h1 := (hxL_slab i₁).2
          have hQ0 := Q.toChain.hPos (Fin.rev i₁)
          have h2 := (abs_lt.mp (hxR_coord j₂ 0)).1
          have hq2 := hq_time_pos j₂
          have hpos : δ ≤ x (Fin.natAdd Q.r j₂) 0 - x (Fin.castAdd (m + 1) i₁) 0 := by linarith
          exact hpos.trans (le_abs_self _)
      · refine Fin.addCases (fun i₂ hlt ↦ ?_) (fun j₂ hlt ↦ ?_) a₂
        · exfalso
          have h1 : Q.r + j₁.1 < i₂.1 := by
            simp only [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd] at hlt
            exact hlt
          have h2 := i₂.isLt
          omega
        · have hj : j₁ < j₂ := by
            simp only [Fin.lt_def, Fin.val_natAdd] at hlt ⊢
            omega
          have hqj : 2 * s₀ ≤ q j₂ 0 - q j₁ 0 :=
            time_sep q (by linarith) hq_gap j₂ j₂.2 j₁ hj
          have h1 := (abs_lt.mp (hxR_coord j₁ 0)).2
          have h2 := (abs_lt.mp (hxR_coord j₂ 0)).1
          have hpos : δ ≤ x (Fin.natAdd Q.r j₂) 0 - x (Fin.natAdd Q.r j₁) 0 := by linarith
          exact hpos.trans (le_abs_self _)
    have hd : δ ≤ |x l₁ 0 - x l₂ 0| := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [abs_sub_comm]; exact key l₁ l₂ hlt
      · exact key l₂ l₁ hgt
    have hsq : δ ^ 2 ≤ (x l₁ 0 - x l₂ 0) ^ 2 := by
      have hsq' := pow_le_pow_left₀ hδ.le hd 2
      rwa [sq_abs] at hsq'
    exact hsq.trans (Finset.single_le_sum (f := fun μ : Fin 4 ↦ (x l₁ μ - x l₂ μ) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ 0))
  let R_big : ℝ := Q.toChain.R + s₀ + 2 * (1 + ∑ j : Fin (m + 1), euclidNormSq4 (q j))
  have hsum_nn : 0 ≤ ∑ j : Fin (m + 1), euclidNormSq4 (q j) :=
    Finset.sum_nonneg fun j _ ↦ euclidNormSq4_nonneg (q j)
  have hQR_pos := Q.toChain.hR
  have hR1 : 1 ≤ R_big := by dsimp [R_big]; linarith
  have hbd : ∀ x : SpacetimeN (Q.r + (m + 1)),
      schwartzStarRevProd Q.r (m + 1) (chainReflProd Q) (trS u (Pn hs₀ m b)) x ≠ 0 →
      ∀ l : Fin (Q.r + (m + 1)), euclidNormSq4 (x l) ≤ R_big ^ 2 := by
    intro x hx l
    rw [schwartzStarRevProd_apply, star_chainReflProd_leftRev] at hx
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) l
    · have hxLi : reflFn (Q.f (Fin.rev i)) (x (Fin.castAdd (m + 1) i)) ≠ 0 := fun h0 ↦
        hx (by rw [Finset.prod_eq_zero (Finset.mem_univ i) h0, zero_mul])
      have h1 : euclidNormSq4 (x (Fin.castAdd (m + 1) i)) ≤ Q.toChain.R ^ 2 :=
        reflFn_bdd (Q.toChain.hBdd (Fin.rev i)) _ hxLi
      have hle : Q.toChain.R ≤ R_big := by dsimp [R_big]; linarith
      exact h1.trans (pow_le_pow_left₀ hQR_pos.le hle 2)
    · have hxR : trS u (Pn hs₀ m b) (rightPartCLM Q.r (m + 1) x) ≠ 0 := right_ne_zero_of_mul hx
      have h1 : euclidNormSq4 (x (Fin.natAdd Q.r j) - u j) < rad s₀ b ^ 2 :=
        near_of_trS_prodBump_ne_zero hrb (x := rightPartCLM Q.r (m + 1) x) hxR j
      have h2 : euclidNormSq4 (u j - q j) < rad s₀ a ^ 2 :=
        lt_of_prodBump_ne_zero hra (x := u - q) hu j
      have h3 := euclidNormSq4_le_two (x (Fin.natAdd Q.r j)) (u j)
      have h4 := euclidNormSq4_le_two (u j) (q j)
      have hqj : euclidNormSq4 (q j) ≤ ∑ j' : Fin (m + 1), euclidNormSq4 (q j') :=
        Finset.single_le_sum (f := fun j' ↦ euclidNormSq4 (q j'))
          (fun _ _ ↦ euclidNormSq4_nonneg _) (Finset.mem_univ j)
      dsimp [R_big]
      nlinarith [h1, h2, h3, h4, hqj, hsum_nn, hQR_pos, hs₀, hra, hrb, hsmall]
  have hoff : IsOffDiagTest (Q.r + (m + 1))
      (schwartzStarRevProd Q.r (m + 1) (chainReflProd Q) (trS u (Pn hs₀ m b))) :=
    ⟨δ, R_big, hδ, lt_of_lt_of_le one_pos hR1, fun x hx ↦ ⟨hbd x hx, hsep x hx⟩⟩
  exact mem_shellS.mpr ⟨hoff, hsep⟩

include ho4 hreal in
theorem vecTubeAvg_real_comm {s₀ : ℝ} (hs₀ : 0 < s₀) (m n n' : ℕ)
    {t : Fin (m + 1) → ℝ} (y : Fin (m + 1) → Fin 3 → ℝ)
    (ht : ∀ j, 2 * (rad s₀ n + rad s₀ n') ≤ t j)
    (hsmall : 8 * (rad s₀ n + rad s₀ n') ≤ s₀) :
    vecTubeAvg (Pn hs₀ m n') (Vn (hlaws.osHyp hC₀) hs₀ m n) (realPt t y) =
      vecTubeAvg (Pn hs₀ m n) (Vn (hlaws.osHyp hC₀) hs₀ m n') (realPt t y) := by
  classical
  let hS := hlaws.osHyp hC₀
  have hr := rad_pos hs₀ n
  have hr' := rad_pos hs₀ n'
  let q := statePosCfg s₀ t y
  have hpt : realPt t y = realPt (stateGapT s₀ q) (stateGapY q) := by
    congr 1
    · funext j; exact (stateGapT_statePosCfg s₀ t y j).symm
    · funext j; exact (stateGapY_statePosCfg s₀ t y j).symm
  have hq0 : s₀ ≤ q 0 0 := by
    have h0 := stateGapT_statePosCfg s₀ t y 0
    have ht0 := ht 0
    have : stateGapT s₀ q 0 = q 0 0 - s₀ := rfl
    linarith
  have hq_gap : ∀ i : Fin m, 2 * s₀ ≤ gapD q i := by
    intro i
    rw [gapD_statePosCfg]
    linarith [ht i.succ]
  have hint_avg : ∀ a b : ℕ, (∀ j, 2 * rad s₀ a < t j) →
      Integrable (fun h : SpacetimeN (m + 1) ↦
        Pn hs₀ m a h • Vn hS hs₀ m b (realPt t y + stateShiftPt h)) := by
    intro a b hta
    have hra := rad_pos hs₀ a
    let s_set : Finset ℝ := insert (1 : ℝ) (Finset.univ.image fun j : Fin (m + 1) ↦ t j - 2 * rad s₀ a)
    let g_min : ℝ := s_set.min' (Finset.insert_nonempty _ _)
    have hg_pos : 0 < g_min := by
      dsimp [g_min]
      rw [Finset.lt_min'_iff]
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv'
      · exact one_pos
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hv'
        linarith [hta j]
    let Z_max : ℝ := ‖(realPt t y).1‖ + 2 * rad s₀ a + 1
    have hZ_nn : 0 ≤ Z_max := by dsimp [Z_max]; positivity
    obtain ⟨M, hM⟩ := Vn_bound hC₀ hlaws ho4 hs₀ hg_pos hZ_nn m
    have hVcont := (Vn_differentiableOn hC₀ hlaws ho4 hs₀ m b).continuousOn
    have hadd_cont : Continuous (fun h : SpacetimeN (m + 1) ↦ realPt t y + stateShiftPt h) :=
      continuous_const.add (continuous_stateShiftPt m)
    have hVopen : IsOpen {h : SpacetimeN (m + 1) | realPt t y + stateShiftPt h ∈ tubeSet (m + 1) 3} :=
      (isOpen_tubeSet (m + 1) 3).preimage hadd_cont
    have hsupp_in : ∀ h ∈ tsupport (Pn hs₀ m a),
        realPt t y + stateShiftPt h ∈ tubeSet (m + 1) 3 := by
      intro h hh j
      have hn : ‖h‖ ≤ rad s₀ a := mem_closedBall_zero_iff.mp (tsupport_Pn_subset hs₀ m a hh)
      have hm := add_stateShiftPt_margin hra.le hn j (by
        rw [eucl_im_realPt, zero_add]
        exact le_rfl : eucl (fun k ↦ ((realPt t y).2 j k).im) + t j ≤ ((realPt t y).1 j).re)
      linarith [hta j]
    have hcont : Continuous (fun h : SpacetimeN (m + 1) ↦
        Pn hs₀ m a h • Vn hS hs₀ m b (realPt t y + stateShiftPt h)) :=
      ContinuousOn.continuous_of_tsupport_subset
        ((Pn hs₀ m a).continuous.continuousOn.smul (hVcont.comp hadd_cont.continuousOn fun _ hh ↦ hh))
        hVopen (Set.Subset.trans (tsupport_smul_subset_left _ _) hsupp_in)
    refine Integrable.mono'
      (((Pn hs₀ m a).integrable (μ := (volume : Measure (SpacetimeN (m + 1))))).norm.mul_const M)
      hcont.aestronglyMeasurable (Eventually.of_forall fun h ↦ ?_)
    rw [norm_smul]
    by_cases h0 : Pn hs₀ m a h = 0
    · simp [h0]
    · have hn := norm_le_of_Pn hs₀ h0
      refine mul_le_mul_of_nonneg_left (hM b _ fun j ↦ ⟨?_, ?_⟩) (norm_nonneg _)
      · have hnj := norm_add_stateShiftPt_le (p := realPt t y) hra.le hn j
        have hnj' : ‖(realPt t y).1 j + (stateShiftPt h).1 j‖ ≤ ‖(realPt t y).1 j‖ + 2 * rad s₀ a := hnj
        have hle1 : ‖(realPt t y).1 j‖ ≤ ‖(realPt t y).1‖ := norm_le_pi_norm _ j
        dsimp [Z_max]; linarith
      · have hm := add_stateShiftPt_margin hra.le hn j (by
          rw [eucl_im_realPt, zero_add]
          exact le_rfl : eucl (fun k ↦ ((realPt t y).2 j k).im) + t j ≤ ((realPt t y).1 j).re)
        have hle_g : g_min ≤ t j - 2 * rad s₀ a := by
          dsimp [g_min]
          exact Finset.min'_le _ _
            (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
        linarith
  have hint1 := hint_avg n' n (fun j ↦ by linarith [ht j])
  have hint2 := hint_avg n n' (fun j ↦ by linarith [ht j])
  refine eq_of_forall_inner_chainVec hS fun Q ↦ ?_
  unfold vecTubeAvg
  have hc1 := (innerSL ℂ (chainVec hS Q)).integral_comp_comm hint1
  have hc2 := (innerSL ℂ (chainVec hS Q)).integral_comp_comm hint2
  change (innerSL ℂ (chainVec hS Q)) (∫ h, Pn hs₀ m n' h • Vn hS hs₀ m n (realPt t y + stateShiftPt h)) =
    (innerSL ℂ (chainVec hS Q)) (∫ h, Pn hs₀ m n h • Vn hS hs₀ m n' (realPt t y + stateShiftPt h))
  rw [← hc1, ← hc2]
  have hrew : ∀ a b : ℕ, (∀ j, 2 * rad s₀ a < t j) →
      (∫ h : SpacetimeN (m + 1),
        (innerSL ℂ (chainVec hS Q)) (Pn hs₀ m a h • Vn hS hs₀ m b (realPt t y + stateShiftPt h))) =
      ∫ u : SpacetimeN (m + 1), Pn hs₀ m a (u - q) *
        svN S (Q.r + (m + 1))
          (schwartzStarRevProd Q.r (m + 1) (chainReflProd Q) (trS u (Pn hs₀ m b))) := by
    intro a b hta
    have hra := rad_pos hs₀ a
    have hcongr : ∀ h : SpacetimeN (m + 1),
        (innerSL ℂ (chainVec hS Q)) (Pn hs₀ m a h • Vn hS hs₀ m b (realPt t y + stateShiftPt h)) =
          Pn hs₀ m a (q + h - q) *
            svN S (Q.r + (m + 1))
              (schwartzStarRevProd Q.r (m + 1) (chainReflProd Q) (trS (q + h) (Pn hs₀ m b))) := by
      intro h
      rw [map_smul, smul_eq_mul, add_sub_cancel_left]
      by_cases h0 : Pn hs₀ m a h = 0
      · rw [h0, zero_mul, zero_mul]
      · congr 1
        rw [hpt, ← stateGapPt_add s₀ q h]
        refine inner_chainVec_Vn_gap hC₀ hlaws ho4 hreal hs₀ m b Q (q + h) fun j ↦ ?_
        have hd := (abs_le.mp (abs_stateGapD_le hra.le (norm_le_of_Pn hs₀ h0) j)).1
        rw [stateGapT_add, stateGapT_statePosCfg]
        linarith [hta j]
    refine (integral_congr_ae (Eventually.of_forall hcongr)).trans ?_
    exact integral_add_left_eq_self
      (fun u : SpacetimeN (m + 1) ↦ Pn hs₀ m a (u - q) *
        svN S (Q.r + (m + 1))
          (schwartzStarRevProd Q.r (m + 1) (chainReflProd Q) (trS u (Pn hs₀ m b)))) q
  rw [hrew n' n (fun j ↦ by linarith [ht j]), hrew n n' (fun j ↦ by linarith [ht j])]
  let δ := min (chainGapWidth Q) (s₀ / 2)
  have hδ : 0 < δ := lt_min (chainGapWidth_pos Q) (half_pos hs₀)
  obtain ⟨Sb, hSb⟩ := exists_l1_extension hS (Q.r + (m + 1)) hδ
  let fQ : SchwartzMap (SpacetimeN (m + 1)) ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun H ↦ Sb (clsCLM (Q.r + (m + 1)) (schwartzStarRevProd Q.r (m + 1) (chainReflProd Q) H))
      map_add' := fun H₁ H₂ ↦ by rw [schwartzStarRevProd_add_right, map_add, map_add]
      map_smul' := fun c H ↦ by rw [schwartzStarRevProd_smul_right, map_smul, map_smul]; rfl }
  let MQ : ℝ := ‖Sb‖ * ∫ y : SpacetimeN Q.r, ‖chainReflProd Q (fun i ↦ y (Fin.rev i))‖
  have hMQ : 0 ≤ MQ := mul_nonneg (norm_nonneg Sb) (integral_nonneg fun _ ↦ norm_nonneg _)
  obtain ⟨Fb, hFb⟩ := exists_l1_functional_of_schwartz_bound (m + 1) fQ hMQ fun H ↦ by
    calc ‖fQ H‖
        ≤ ‖Sb‖ * ‖clsCLM (Q.r + (m + 1)) (schwartzStarRevProd Q.r (m + 1) (chainReflProd Q) H)‖ :=
          Sb.le_opNorm _
      _ = ‖Sb‖ * ((∫ y : SpacetimeN Q.r, ‖chainReflProd Q (fun i ↦ y (Fin.rev i))‖) *
            ∫ z : SpacetimeN (m + 1), ‖H z‖) := by
          rw [norm_clsCLM, norm_schwartzStarRevProd_l1]
      _ = MQ * ∫ z : SpacetimeN (m + 1), ‖H z‖ := (mul_assoc _ _ _).symm
  have hA : Integrable (fun u : SpacetimeN (m + 1) ↦ Pn hs₀ m n' (u - q)) :=
    ((Pn hs₀ m n').integrable (μ := (volume : Measure (SpacetimeN (m + 1))))).comp_sub_right q
  have hB : Integrable (fun u : SpacetimeN (m + 1) ↦ Pn hs₀ m n (u - q)) :=
    ((Pn hs₀ m n).integrable (μ := (volume : Measure (SpacetimeN (m + 1))))).comp_sub_right q
  have hcomm := congrArg Fb (integral_smul_trCls_comm (Pn hs₀ m n') (Pn hs₀ m n) q)
  rw [← Fb.integral_comp_comm (integrable_smul_trCls hA (Pn hs₀ m n)),
    ← Fb.integral_comp_comm (integrable_smul_trCls hB (Pn hs₀ m n'))] at hcomm
  have hL : (∫ u : SpacetimeN (m + 1), Pn hs₀ m n' (u - q) *
        svN S (Q.r + (m + 1))
          (schwartzStarRevProd Q.r (m + 1) (chainReflProd Q) (trS u (Pn hs₀ m n)))) =
      ∫ u : SpacetimeN (m + 1), Fb (Pn hs₀ m n' (u - q) • trCls (Pn hs₀ m n) u) := by
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    show Pn hs₀ m n' (u - q) * _ = Fb (Pn hs₀ m n' (u - q) • clsCLM (m + 1) (trS u (Pn hs₀ m n)))
    rw [map_smul, smul_eq_mul, hFb]
    by_cases h0 : Pn hs₀ m n' (u - q) = 0
    · rw [h0, zero_mul, zero_mul]
    · congr 1
      exact (hSb _ (starRevProd_chain_Pn_mem_shell hs₀ Q m n' n hq0 hq_gap (by linarith) h0)).symm
  have hR : (∫ u : SpacetimeN (m + 1), Pn hs₀ m n (u - q) *
        svN S (Q.r + (m + 1))
          (schwartzStarRevProd Q.r (m + 1) (chainReflProd Q) (trS u (Pn hs₀ m n')))) =
      ∫ u : SpacetimeN (m + 1), Fb (Pn hs₀ m n (u - q) • trCls (Pn hs₀ m n') u) := by
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    show Pn hs₀ m n (u - q) * _ = Fb (Pn hs₀ m n (u - q) • clsCLM (m + 1) (trS u (Pn hs₀ m n')))
    rw [map_smul, smul_eq_mul, hFb]
    by_cases h0 : Pn hs₀ m n (u - q) = 0
    · rw [h0, zero_mul, zero_mul]
    · congr 1
      exact (hSb _ (starRevProd_chain_Pn_mem_shell hs₀ Q m n n' hq0 hq_gap hsmall h0)).symm
  rw [hL, hR]
  exact hcomm

include ho4 in
theorem vecTubeAvg_differentiableOn {s₀ : ℝ} (hs₀ : 0 < s₀) (m n n' : ℕ) {ρ : ℝ}
    (hρ : 4 * rad s₀ n' < ρ) :
    DifferentiableOn ℂ (vecTubeAvg (Pn hs₀ m n') (Vn (hlaws.osHyp hC₀) hs₀ m n))
      (tubeNarrow (m + 1) ρ) := by
  have hr' := rad_pos hs₀ n'
  have hVd := Vn_differentiableOn hC₀ hlaws ho4 hs₀ m n
  have hω := (Pn hs₀ m n').integrable (μ := (volume : Measure (SpacetimeN (m + 1))))
  refine differentiableOn_integral_findim (isOpen_tubeNarrow (m + 1) ρ)
    (fun p hp ↦ ?_) (fun h ↦ ?_) (fun p₀ hp₀ ↦ ?_)
  · have hadd : Continuous (fun h : SpacetimeN (m + 1) ↦ p + stateShiftPt h) :=
      continuous_const.add (continuous_stateShiftPt m)
    have hVopen : IsOpen {h : SpacetimeN (m + 1) | p + stateShiftPt h ∈ tubeSet (m + 1) 3} :=
      (isOpen_tubeSet (m + 1) 3).preimage hadd
    have hcont : Continuous (fun h : SpacetimeN (m + 1) ↦
        Pn hs₀ m n' h • Vn (hlaws.osHyp hC₀) hs₀ m n (p + stateShiftPt h)) :=
      ContinuousOn.continuous_of_tsupport_subset
        ((Pn hs₀ m n').continuous.continuousOn.smul (hVd.continuousOn.comp hadd.continuousOn fun _ hh ↦ hh))
        hVopen (Set.Subset.trans (tsupport_smul_subset_left _ _) fun h hh j ↦ by
          have hn := mem_closedBall_zero_iff.mp (tsupport_Pn_subset hs₀ m n' hh)
          have h1 := add_stateShiftPt_margin hr'.le hn j (hp j).le
          linarith)
    exact hcont.aestronglyMeasurable
  · by_cases h0 : Pn hs₀ m n' h = 0
    · have e : (fun p : TP (m + 1) ↦ Pn hs₀ m n' h • Vn (hlaws.osHyp hC₀) hs₀ m n (p + stateShiftPt h)) =
          fun _ ↦ 0 := by funext p; simp [h0]
      rw [e]; exact differentiableOn_const 0
    · have hn := norm_le_of_Pn hs₀ h0
      have hcomp : DifferentiableOn ℂ
          (fun p : TP (m + 1) ↦ Vn (hlaws.osHyp hC₀) hs₀ m n (p + stateShiftPt h))
          (tubeNarrow (m + 1) ρ) :=
        hVd.comp (differentiable_id.add_const (stateShiftPt h)).differentiableOn fun p hp j ↦ by
          have h1 := add_stateShiftPt_margin hr'.le hn j (hp j).le
          linarith
      exact hcomp.const_smul (Pn hs₀ m n' h)
  · obtain ⟨g₀, hg₀, hmarg⟩ := exists_margin hp₀
    let δ : ℝ := min 1 (g₀ / 16)
    have hg₀pos : 0 < g₀ := by linarith
    have hδ0 : 0 < δ := lt_min one_pos (by positivity)
    have hδ1 : δ ≤ 1 := min_le_left _ _
    have hδg : δ ≤ g₀ / 16 := min_le_right _ _
    obtain ⟨M, hM⟩ := Vn_bound hC₀ hlaws ho4 hs₀
      (by linarith : (0 : ℝ) < g₀ / 2 - 2 * rad s₀ n')
      (by positivity : (0 : ℝ) ≤ ‖p₀.1‖ + 1 + 2 * rad s₀ n') m
    refine ⟨ball p₀ δ, ball_mem_nhds p₀ hδ0, fun h ↦ ‖Pn hs₀ m n' h‖ * M, hω.norm.mul_const M,
      fun p hp h ↦ ?_⟩
    rw [norm_smul]
    by_cases h0 : Pn hs₀ m n' h = 0
    · simp [h0]
    · have hn := norm_le_of_Pn hs₀ h0
      have hbox := tube_box hmarg hδ1 (by push_cast; linarith) hδ0.le (mem_ball.mp hp)
      refine mul_le_mul_of_nonneg_left (hM n _ fun j ↦ ⟨?_, ?_⟩) (norm_nonneg _)
      · exact (norm_add_stateShiftPt_le hr'.le hn j).trans (by linarith [(hbox j).1])
      · exact add_stateShiftPt_margin hr'.le hn j (hbox j).2

include ho4 hreal in
theorem vecTubeAvg_eq {s₀ : ℝ} (hs₀ : 0 < s₀) (m n n' : ℕ)
    (hsmall : 8 * (rad s₀ n + rad s₀ n') ≤ s₀) {p : TP (m + 1)}
    (hp : p ∈ tubeNarrow (m + 1) (4 * (rad s₀ n + rad s₀ n'))) :
    vecTubeAvg (Pn hs₀ m n') (Vn (hlaws.osHyp hC₀) hs₀ m n) p =
      vecTubeAvg (Pn hs₀ m n) (Vn (hlaws.osHyp hC₀) hs₀ m n') p := by
  have hr := rad_pos hs₀ n
  have hr' := rad_pos hs₀ n'
  exact eqOn_tubeNarrow_vec
    (vecTubeAvg_differentiableOn hC₀ hlaws ho4 hs₀ m n n' (by linarith))
    (vecTubeAvg_differentiableOn hC₀ hlaws ho4 hs₀ m n' n (by linarith))
    (fun t y ht ↦ vecTubeAvg_real_comm hC₀ hlaws ho4 hreal hs₀ m n n' y
      (fun j ↦ by linarith [ht j]) hsmall) hp

include ho4 in
theorem norm_vecTubeAvg_sub_le {s₀ : ℝ} (hs₀ : 0 < s₀) (m n n' : ℕ) {p : TP (m + 1)} {ϱ M : ℝ}
    (hball : ball p ϱ ⊆ tubeSet (m + 1) 3)
    (hM : ∀ q ∈ ball p ϱ, ‖Vn (hlaws.osHyp hC₀) hs₀ m n q‖ ≤ M)
    (hε : 2 * rad s₀ n' < ϱ) :
    ‖vecTubeAvg (Pn hs₀ m n') (Vn (hlaws.osHyp hC₀) hs₀ m n) p -
        Vn (hlaws.osHyp hC₀) hs₀ m n p‖ ≤ 2 * M / ϱ * (2 * rad s₀ n') := by
  have hr' := rad_pos hs₀ n'
  have hVd := Vn_differentiableOn hC₀ hlaws ho4 hs₀ m n
  have hd : DifferentiableOn ℂ (Vn (hlaws.osHyp hC₀) hs₀ m n) (ball p ϱ) := hVd.mono hball
  have hσ : ∀ h : SpacetimeN (m + 1), Pn hs₀ m n' h ≠ 0 → ‖stateShiftPt h‖ ≤ 2 * rad s₀ n' :=
    fun h hh ↦ norm_stateShiftPt_le hr'.le (norm_le_of_Pn hs₀ hh)
  have hmemb : ∀ h : SpacetimeN (m + 1), ‖h‖ ≤ rad s₀ n' → p + stateShiftPt h ∈ ball p ϱ := by
    intro h hh
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact lt_of_le_of_lt (norm_stateShiftPt_le hr'.le hh) hε
  have hadd : Continuous (fun h : SpacetimeN (m + 1) ↦ p + stateShiftPt h) :=
    continuous_const.add (continuous_stateShiftPt m)
  have hVopen : IsOpen {h : SpacetimeN (m + 1) | p + stateShiftPt h ∈ tubeSet (m + 1) 3} :=
    (isOpen_tubeSet (m + 1) 3).preimage hadd
  have hcont : Continuous (fun h : SpacetimeN (m + 1) ↦
      Pn hs₀ m n' h • Vn (hlaws.osHyp hC₀) hs₀ m n (p + stateShiftPt h)) :=
    ContinuousOn.continuous_of_tsupport_subset
      ((Pn hs₀ m n').continuous.continuousOn.smul (hVd.continuousOn.comp hadd.continuousOn fun _ hh ↦ hh))
      hVopen (Set.Subset.trans (tsupport_smul_subset_left _ _) fun h hh ↦
        hball (hmemb h (mem_closedBall_zero_iff.mp (tsupport_Pn_subset hs₀ m n' hh))))
  have hint : Integrable (fun h : SpacetimeN (m + 1) ↦
      Pn hs₀ m n' h • Vn (hlaws.osHyp hC₀) hs₀ m n (p + stateShiftPt h)) := by
    refine Integrable.mono'
      (((Pn hs₀ m n').integrable (μ := (volume : Measure (SpacetimeN (m + 1))))).norm.mul_const M)
      hcont.aestronglyMeasurable (Eventually.of_forall fun h ↦ ?_)
    rw [norm_smul]
    by_cases h0 : Pn hs₀ m n' h = 0
    · simp [h0]
    · exact mul_le_mul_of_nonneg_left (hM _ (hmemb h (norm_le_of_Pn hs₀ h0))) (norm_nonneg _)
  exact norm_average_sub_le hd hM
    ((Pn hs₀ m n').integrable (μ := (volume : Measure (SpacetimeN (m + 1)))))
    (integral_Pn hs₀ m n') (integral_norm_Pn hs₀ m n') hσ (by linarith) hε hint

include ho4 hreal in
theorem norm_Vn_sub_le {s₀ : ℝ} (hs₀ : 0 < s₀) (m : ℕ) {p₀ : TP (m + 1)} {g₀ : ℝ} (hg₀ : 0 < g₀)
    (hmarg : ∀ j, eucl (fun k ↦ (p₀.2 j k).im) + g₀ ≤ (p₀.1 j).re) :
    ∃ C : ℝ, ∀ n n' : ℕ, 16 * (rad s₀ n + rad s₀ n') ≤ min 1 (g₀ / 16) →
      8 * (rad s₀ n + rad s₀ n') ≤ s₀ → ∀ p ∈ ball p₀ (min 1 (g₀ / 16) / 2),
        ‖Vn (hlaws.osHyp hC₀) hs₀ m n p - Vn (hlaws.osHyp hC₀) hs₀ m n' p‖ ≤
          C * (rad s₀ n + rad s₀ n') := by
  let δ : ℝ := min 1 (g₀ / 16)
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδg : δ ≤ g₀ / 16 := min_le_right _ _
  have hbox : ∀ p ∈ ball p₀ δ, ∀ j,
      ‖p.1 j‖ ≤ ‖p₀.1‖ + 1 ∧ eucl (fun k ↦ (p.2 j k).im) + g₀ / 2 ≤ (p.1 j).re :=
    fun p hp ↦ tube_box hmarg hδ1 (by push_cast; linarith) hδ0.le (mem_ball.mp hp)
  obtain ⟨M, hM⟩ := Vn_bound hC₀ hlaws ho4 hs₀ (half_pos hg₀)
    (by positivity : (0 : ℝ) ≤ ‖p₀.1‖ + 1) m
  refine ⟨8 * M / δ, fun n n' h16 hsmall p hp ↦ ?_⟩
  have hr := rad_pos hs₀ n
  have hr' := rad_pos hs₀ n'
  have hsubball : ball p (δ / 2) ⊆ ball p₀ δ := fun q hq ↦ by
    rw [mem_ball] at hq hp ⊢
    calc dist q p₀ ≤ dist q p + dist p p₀ := dist_triangle _ _ _
      _ < δ / 2 + δ / 2 := add_lt_add hq hp
      _ = δ := add_halves δ
  have htube : ball p (δ / 2) ⊆ tubeSet (m + 1) 3 := fun q hq j ↦ by
    linarith [(hbox q (hsubball hq) j).2]
  have hMb : ∀ k : ℕ, ∀ q ∈ ball p (δ / 2), ‖Vn (hlaws.osHyp hC₀) hs₀ m k q‖ ≤ M :=
    fun k q hq ↦ hM k q (hbox q (hsubball hq))
  have hhalf_le : δ / 2 ≤ δ := by linarith
  have hpN : p ∈ tubeNarrow (m + 1) (4 * (rad s₀ n + rad s₀ n')) := fun j ↦ by
    have h := (hbox p (ball_subset_ball hhalf_le hp) j).2
    change 16 * _ ≤ δ at h16
    linarith
  have heq := vecTubeAvg_eq hC₀ hlaws ho4 hreal hs₀ m n n' hsmall hpN
  have h1 := norm_vecTubeAvg_sub_le hC₀ hlaws ho4 hs₀ m n n' htube (hMb n)
    (by change 16 * _ ≤ δ at h16; linarith)
  have h2 := norm_vecTubeAvg_sub_le hC₀ hlaws ho4 hs₀ m n' n htube (hMb n')
    (by change 16 * _ ≤ δ at h16; linarith)
  rw [← heq] at h2
  have e4 : 2 * M / (δ / 2) = 4 * M / δ := by rw [div_div_eq_mul_div]; ring
  rw [e4] at h1 h2
  have hsplit : Vn (hlaws.osHyp hC₀) hs₀ m n p - Vn (hlaws.osHyp hC₀) hs₀ m n' p =
      (vecTubeAvg (Pn hs₀ m n') (Vn (hlaws.osHyp hC₀) hs₀ m n) p -
          Vn (hlaws.osHyp hC₀) hs₀ m n' p) -
        (vecTubeAvg (Pn hs₀ m n') (Vn (hlaws.osHyp hC₀) hs₀ m n) p -
          Vn (hlaws.osHyp hC₀) hs₀ m n p) := by abel
  rw [hsplit]
  refine (norm_sub_le _ _).trans ?_
  have e8 : 8 * M / δ * (rad s₀ n + rad s₀ n') =
      4 * M / δ * (2 * rad s₀ n) + 4 * M / δ * (2 * rad s₀ n') := by ring
  rw [e8]
  exact add_le_add h2 h1

include ho4 hreal in
theorem exists_Vs0 {s₀ : ℝ} (hs₀ : 0 < s₀) (m : ℕ) :
    ∃ V : TP (m + 1) → OSHilbertC (osDataOfOffDiag (hlaws.osHyp hC₀)),
      DifferentiableOn ℂ V (tubeSet (m + 1) 3) ∧
        ∀ p ∈ tubeSet (m + 1) 3,
          Tendsto (fun n ↦ Vn (hlaws.osHyp hC₀) hs₀ m n p) atTop (𝓝 (V p)) := by
  refine exists_differentiableOn_limit (isOpen_tubeSet (m + 1) 3)
    (fun n ↦ Vn_differentiableOn hC₀ hlaws ho4 hs₀ m n) fun p₀ hp₀ ↦ ?_
  obtain ⟨g₀, hg₀, hmarg⟩ := exists_margin (mem_tubeSet_iff_mem_tubeNarrow_zero.mp hp₀)
  let δ : ℝ := min 1 (g₀ / 16)
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hsub : ball p₀ (δ / 2) ⊆ tubeSet (m + 1) 3 := by
    intro p hp j
    have hpδ : dist p p₀ < δ := lt_trans (mem_ball.mp hp) (half_lt_self hδ0)
    have hbox := tube_box hmarg hδ1 (by push_cast; dsimp [δ]; linarith [min_le_right 1 (g₀ / 16)])
      hδ0.le hpδ j
    linarith [hbox.2]
  obtain ⟨C, hC⟩ := norm_Vn_sub_le hC₀ hlaws ho4 hreal hs₀ m hg₀ hmarg
  obtain ⟨k₀, hk₀⟩ := exists_pow_half_le (lt_min (by positivity : (0 : ℝ) < δ / 32)
    (by positivity : (0 : ℝ) < s₀ / 16))
  have hk₀_δ : (1 / 2 : ℝ) ^ k₀ ≤ δ / 32 := hk₀.trans (min_le_left _ _)
  have hk₀_s : (1 / 2 : ℝ) ^ k₀ ≤ s₀ / 16 := hk₀.trans (min_le_right _ _)
  let u : ℕ → ℝ := fun k ↦ max C 0 * (2 * (1 / 2 : ℝ) ^ k₀) * (1 / 2 : ℝ) ^ k
  have hu : Summable u :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  refine ⟨δ / 2, half_pos hδ0, hsub, k₀, u, hu, fun k p hp ↦ ?_⟩
  have hrad1 : rad s₀ (k₀ + k + 1) ≤ (1 / 2 : ℝ) ^ (k₀ + k) :=
    (rad_le_pow s₀ _).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
  have hrad2 : rad s₀ (k₀ + k) ≤ (1 / 2 : ℝ) ^ (k₀ + k) := rad_le_pow s₀ _
  have hpow_le : (1 / 2 : ℝ) ^ (k₀ + k) ≤ (1 / 2 : ℝ) ^ k₀ :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have h16 : 16 * (rad s₀ (k₀ + k + 1) + rad s₀ (k₀ + k)) ≤ min 1 (g₀ / 16) := by
    change 16 * _ ≤ δ; linarith
  have h8 : 8 * (rad s₀ (k₀ + k + 1) + rad s₀ (k₀ + k)) ≤ s₀ := by linarith
  have hstep := hC (k₀ + k + 1) (k₀ + k) h16 h8 p hp
  have hsum_pos : 0 ≤ rad s₀ (k₀ + k + 1) + rad s₀ (k₀ + k) :=
    add_nonneg (rad_pos hs₀ _).le (rad_pos hs₀ _).le
  have hrad_sum : rad s₀ (k₀ + k + 1) + rad s₀ (k₀ + k) ≤ 2 * (1 / 2 : ℝ) ^ (k₀ + k) := by
    linarith
  calc ‖Vn (hlaws.osHyp hC₀) hs₀ m (k₀ + k + 1) p - Vn (hlaws.osHyp hC₀) hs₀ m (k₀ + k) p‖
      ≤ C * (rad s₀ (k₀ + k + 1) + rad s₀ (k₀ + k)) := hstep
    _ ≤ max C 0 * (rad s₀ (k₀ + k + 1) + rad s₀ (k₀ + k)) :=
        mul_le_mul_of_nonneg_right (le_max_left C 0) hsum_pos
    _ ≤ max C 0 * (2 * (1 / 2 : ℝ) ^ (k₀ + k)) :=
        mul_le_mul_of_nonneg_left hrad_sum (le_max_right C 0)
    _ = u k := by dsimp [u]; rw [pow_add]; ring

/-- Holomorphic `OSHilbertC`-valued limit `Vs0` on `tubeSet (m + 1) 3`. -/
def Vs0 {s₀ : ℝ} (hs₀ : 0 < s₀) (m : ℕ) :
    TP (m + 1) → OSHilbertC (osDataOfOffDiag (hlaws.osHyp hC₀)) :=
  Classical.choose (exists_Vs0 hC₀ hlaws ho4 hreal hs₀ m)

include ho4 hreal in
theorem Vs0_differentiableOn {s₀ : ℝ} (hs₀ : 0 < s₀) (m : ℕ) :
    DifferentiableOn ℂ (Vs0 hC₀ hlaws ho4 hreal hs₀ m) (tubeSet (m + 1) 3) :=
  (Classical.choose_spec (exists_Vs0 hC₀ hlaws ho4 hreal hs₀ m)).1

include ho4 hreal in
theorem Vs0_tendsto {s₀ : ℝ} (hs₀ : 0 < s₀) (m : ℕ) {p : TP (m + 1)}
    (hp : p ∈ tubeSet (m + 1) 3) :
    Tendsto (fun n ↦ Vn (hlaws.osHyp hC₀) hs₀ m n p) atTop
      (𝓝 (Vs0 hC₀ hlaws ho4 hreal hs₀ m p)) :=
  (Classical.choose_spec (exists_Vs0 hC₀ hlaws ho4 hreal hs₀ m)).2 p hp

include ho4 hreal in
theorem Vs0_shiftGapState_eq {s₀ s₀' : ℝ} (hs₀ : 0 < s₀) (hs₀' : 0 < s₀') (m : ℕ)
    {p : TP (m + 1)} (hp : p ∈ tubeNarrow (m + 1) (2 * max s₀ s₀')) :
    Vs0 hC₀ hlaws ho4 hreal hs₀ m (shiftGapState s₀ p) =
      Vs0 hC₀ hlaws ho4 hreal hs₀' m (shiftGapState s₀' p) := by
  have hmaps1 : Set.MapsTo (shiftGapState s₀ (m := m))
      (tubeNarrow (m + 1) (2 * max s₀ s₀')) (tubeSet (m + 1) 3) := fun q hq ↦
    shiftGapState_mem_tubeSet_of_narrow hs₀.le fun j ↦ by
      linarith [hq j, le_max_left s₀ s₀']
  have hmaps2 : Set.MapsTo (shiftGapState s₀' (m := m))
      (tubeNarrow (m + 1) (2 * max s₀ s₀')) (tubeSet (m + 1) 3) := fun q hq ↦
    shiftGapState_mem_tubeSet_of_narrow hs₀'.le fun j ↦ by
      linarith [hq j, le_max_right s₀ s₀']
  have hF : DifferentiableOn ℂ
      (fun q ↦ Vs0 hC₀ hlaws ho4 hreal hs₀ m (shiftGapState s₀ q))
      (tubeNarrow (m + 1) (2 * max s₀ s₀')) :=
    (Vs0_differentiableOn hC₀ hlaws ho4 hreal hs₀ m).comp
      (differentiable_shiftGapState s₀ m).differentiableOn hmaps1
  have hG : DifferentiableOn ℂ
      (fun q ↦ Vs0 hC₀ hlaws ho4 hreal hs₀' m (shiftGapState s₀' q))
      (tubeNarrow (m + 1) (2 * max s₀ s₀')) :=
    (Vs0_differentiableOn hC₀ hlaws ho4 hreal hs₀' m).comp
      (differentiable_shiftGapState s₀' m).differentiableOn hmaps2
  refine eqOn_tubeNarrow_vec hF hG (fun t y ht ↦ ?_) hp
  let u : SpacetimeN (m + 1) := statePosCfg 0 t y
  have hgap1 : shiftGapState s₀ (realPt t y) = realPt (stateGapT s₀ u) (stateGapY u) := by
    rw [shiftGapState_realPt]
    congr 1
    · funext j
      refine Fin.cases ?_ (fun i ↦ ?_) j
      · have h0 := stateGapT_statePosCfg 0 t y 0
        show t 0 - s₀ = u 0 0 - s₀
        have : stateGapT 0 u 0 = u 0 0 - 0 := rfl
        linarith
      · have hi := gapD_statePosCfg 0 t y i
        show t i.succ - 2 * s₀ = gapD u i - 2 * s₀
        linarith
    · funext j; exact (stateGapY_statePosCfg 0 t y j).symm
  have hgap2 : shiftGapState s₀' (realPt t y) = realPt (stateGapT s₀' u) (stateGapY u) := by
    rw [shiftGapState_realPt]
    congr 1
    · funext j
      refine Fin.cases ?_ (fun i ↦ ?_) j
      · have h0 := stateGapT_statePosCfg 0 t y 0
        show t 0 - s₀' = u 0 0 - s₀'
        have : stateGapT 0 u 0 = u 0 0 - 0 := rfl
        linarith
      · have hi := gapD_statePosCfg 0 t y i
        show t i.succ - 2 * s₀' = gapD u i - 2 * s₀'
        linarith
    · funext j; exact (stateGapY_statePosCfg 0 t y j).symm
  have hpos1 : ∀ j : Fin (m + 1), 0 < stateGapT s₀ u j := by
    intro j
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · have h0 := stateGapT_statePosCfg 0 t y 0
      have : stateGapT 0 u 0 = u 0 0 - 0 := rfl
      show 0 < u 0 0 - s₀
      linarith [ht 0, le_max_left s₀ s₀']
    · have hi := gapD_statePosCfg 0 t y i
      show 0 < gapD u i - 2 * s₀
      linarith [ht i.succ, le_max_left s₀ s₀']
  have hpos2 : ∀ j : Fin (m + 1), 0 < stateGapT s₀' u j := by
    intro j
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · have h0 := stateGapT_statePosCfg 0 t y 0
      have : stateGapT 0 u 0 = u 0 0 - 0 := rfl
      show 0 < u 0 0 - s₀'
      linarith [ht 0, le_max_right s₀ s₀']
    · have hi := gapD_statePosCfg 0 t y i
      show 0 < gapD u i - 2 * s₀'
      linarith [ht i.succ, le_max_right s₀ s₀']
  have hmem1 : realPt (stateGapT s₀ u) (stateGapY u) ∈ tubeSet (m + 1) 3 := by
    rw [mem_tubeSet_iff_mem_tubeNarrow_zero, realPt_mem_tubeNarrow]
    exact hpos1
  have hmem2 : realPt (stateGapT s₀' u) (stateGapY u) ∈ tubeSet (m + 1) 3 := by
    rw [mem_tubeSet_iff_mem_tubeNarrow_zero, realPt_mem_tubeNarrow]
    exact hpos2
  rw [hgap1, hgap2]
  refine eq_of_forall_inner_chainVec (hlaws.osHyp hC₀) fun Q ↦ ?_
  have ht1 := ((innerSL ℂ (chainVec (hlaws.osHyp hC₀) Q)).continuous.tendsto _).comp
    (Vs0_tendsto hC₀ hlaws ho4 hreal hs₀ m hmem1)
  have ht2 := ((innerSL ℂ (chainVec (hlaws.osHyp hC₀) Q)).continuous.tendsto _).comp
    (Vs0_tendsto hC₀ hlaws ho4 hreal hs₀' m hmem2)
  obtain ⟨N, hN⟩ := exists_pow_half_le (lt_min (half_pos hs₀) (half_pos hs₀'))
  have hev : (fun n ↦ inner ℂ (chainVec (hlaws.osHyp hC₀) Q)
        (Vn (hlaws.osHyp hC₀) hs₀ m n (realPt (stateGapT s₀ u) (stateGapY u)))) =ᶠ[atTop]
      (fun n ↦ inner ℂ (chainVec (hlaws.osHyp hC₀) Q)
        (Vn (hlaws.osHyp hC₀) hs₀' m n (realPt (stateGapT s₀' u) (stateGapY u)))) := by
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    have hpow : (1 / 2 : ℝ) ^ n ≤ min (s₀ / 2) (s₀' / 2) :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn).trans hN
    rw [inner_chainVec_Vn_gap hC₀ hlaws ho4 hreal hs₀ m n Q u hpos1,
      inner_chainVec_Vn_gap hC₀ hlaws ho4 hreal hs₀' m n Q u hpos2]
    have hr1 : rad s₀ n = (1 / 2 : ℝ) ^ n := rad_eq_pow_of_le (hpow.trans (min_le_left _ _))
    have hr2 : rad s₀' n = (1 / 2 : ℝ) ^ n := rad_eq_pow_of_le (hpow.trans (min_le_right _ _))
    have hpb : Pn hs₀ m n = Pn hs₀' m n :=
      prodBump_congr_rad (rad_pos hs₀ n) (rad_pos hs₀' n) (hr1.trans hr2.symm) (m + 1)
    rw [hpb]
  exact tendsto_nhds_unique ht1 (ht2.congr' hev.symm)

/-- Pasted `OSHilbertC`-valued state kernel on `TP (m + 1)`. -/
def tubeStateKernelTP (m : ℕ) (p : TP (m + 1)) :
    OSHilbertC (osDataOfOffDiag (hlaws.osHyp hC₀)) :=
  @dite _ (p ∈ tubeSet (m + 1) 3) (Classical.propDecidable _)
    (fun hp ↦
      let s₀ := Classical.choose (exists_pos_mem_tubeNarrow hp)
      let hs₀ := (Classical.choose_spec (exists_pos_mem_tubeNarrow hp)).1
      Vs0 hC₀ hlaws ho4 hreal hs₀ m (shiftGapState s₀ p))
    (fun _ ↦ 0)

include ho4 hreal in
theorem tubeStateKernelTP_eq_Vs0 {s₀ : ℝ} (hs₀ : 0 < s₀) (m : ℕ) {p : TP (m + 1)}
    (hp : p ∈ tubeNarrow (m + 1) (2 * s₀)) :
    tubeStateKernelTP hC₀ hlaws ho4 hreal m p =
      Vs0 hC₀ hlaws ho4 hreal hs₀ m (shiftGapState s₀ p) := by
  have hpT : p ∈ tubeSet (m + 1) 3 := tubeNarrow_subset_tubeSet (m + 1) (by linarith) hp
  unfold tubeStateKernelTP
  rw [dite_eq_left hpT]
  set s₀' := Classical.choose (exists_pos_mem_tubeNarrow hpT)
  have hs₀'_spec := Classical.choose_spec (exists_pos_mem_tubeNarrow hpT)
  exact Vs0_shiftGapState_eq hC₀ hlaws ho4 hreal hs₀'_spec.1 hs₀ m
    (mem_tubeNarrow_two_max hs₀'_spec.2 hp)

include ho4 hreal in
theorem tubeStateKernelTP_differentiableOn (m : ℕ) :
    DifferentiableOn ℂ (tubeStateKernelTP hC₀ hlaws ho4 hreal m) (tubeSet (m + 1) 3) := by
  intro p₀ hp₀
  obtain ⟨s₀, hs₀, hp₀N⟩ := exists_pos_mem_tubeNarrow hp₀
  have hmaps : Set.MapsTo (shiftGapState s₀ (m := m))
      (tubeNarrow (m + 1) (2 * s₀)) (tubeSet (m + 1) 3) :=
    fun p hp ↦ shiftGapState_mem_tubeSet_of_narrow hs₀.le hp
  have hd : DifferentiableOn ℂ
      (fun p ↦ Vs0 hC₀ hlaws ho4 hreal hs₀ m (shiftGapState s₀ p))
      (tubeNarrow (m + 1) (2 * s₀)) :=
    (Vs0_differentiableOn hC₀ hlaws ho4 hreal hs₀ m).comp
      (differentiable_shiftGapState s₀ m).differentiableOn hmaps
  have hdat : DifferentiableAt ℂ
      (fun p ↦ Vs0 hC₀ hlaws ho4 hreal hs₀ m (shiftGapState s₀ p)) p₀ :=
    hd.differentiableAt ((isOpen_tubeNarrow (m + 1) (2 * s₀)).mem_nhds hp₀N)
  have heq : tubeStateKernelTP hC₀ hlaws ho4 hreal m =ᶠ[𝓝 p₀]
      fun p ↦ Vs0 hC₀ hlaws ho4 hreal hs₀ m (shiftGapState s₀ p) := by
    filter_upwards [(isOpen_tubeNarrow (m + 1) (2 * s₀)).mem_nhds hp₀N] with p hp
    exact tubeStateKernelTP_eq_Vs0 hC₀ hlaws ho4 hreal hs₀ m hp
  exact (hdat.congr_of_eventuallyEq heq).differentiableWithinAt

/-- **THE HOLOMORPHIC HILBERT-SPACE STATE KERNEL `tubeStateKernel m` ON `ForwardTubeSet (m + 1)`:** -/
def tubeStateKernel (m : ℕ) (z : Fin (m + 1) → Fin 4 → ℂ) :
    OSHilbertC (osDataOfOffDiag (hlaws.osHyp hC₀)) :=
  tubeStateKernelTP hC₀ hlaws ho4 hreal m (tubeCoord (m + 1) z)

include ho4 hreal in
theorem tubeStateKernel_eq_Vs0 {s₀ : ℝ} (hs₀ : 0 < s₀) (m : ℕ) {z : Fin (m + 1) → Fin 4 → ℂ}
    (hz : ∀ j : Fin (m + 1), eucl (fun k : Fin 3 ↦ (z j k.succ).im) + 2 * s₀ < (z j 0).im) :
    tubeStateKernel hC₀ hlaws ho4 hreal m z =
      Vs0 hC₀ hlaws ho4 hreal hs₀ m (shiftGapState s₀ (tubeCoord (m + 1) z)) := by
  refine tubeStateKernelTP_eq_Vs0 hC₀ hlaws ho4 hreal hs₀ m fun j ↦ ?_
  show eucl (fun k : Fin 3 ↦ (z j k.succ).im) + 2 * s₀ < (-Complex.I * z j 0).re
  rw [re_neg_I_mul]
  exact hz j

include ho4 hreal in
theorem tubeStateKernel_differentiableOn (m : ℕ) :
    DifferentiableOn ℂ (tubeStateKernel hC₀ hlaws ho4 hreal m) (ForwardTubeSet (m + 1)) :=
  (tubeStateKernelTP_differentiableOn hC₀ hlaws ho4 hreal m).comp
    (differentiable_tubeCoord (m + 1)).differentiableOn
    fun _ hz ↦ tubeCoord_mem_tubeSet_iff.mpr hz

include ho4 hreal in
theorem tendsto_inner_Vn_stateWickDiff (m : ℕ) (u : SpacetimeN (m + 1))
    (hu0 : 0 < u 0 0) (hu_ord : ∀ i : Fin m, 0 < u i.succ 0 - u i.castSucc 0)
    (Q : PChain) :
    Tendsto (fun n : ℕ ↦
      svN S (Q.r + (m + 1))
        (schwartzStarRevProd Q.r (m + 1) (chainReflProd Q)
          (trS u (prodBump ((1 / 2 : ℝ) ^ n) (pow_half_pos n) (m + 1)))))
      atTop (𝓝 (inner ℂ (chainVec (hlaws.osHyp hC₀) Q)
        (tubeStateKernel hC₀ hlaws ho4 hreal m (stateWickDiff m u)))) := by
  have hp : tubeCoord (m + 1) (stateWickDiff m u) ∈ tubeSet (m + 1) 3 := by
    rw [tubeCoord_stateWickDiff, mem_tubeSet_iff_mem_tubeNarrow_zero, realPt_mem_tubeNarrow]
    intro j; refine Fin.cases hu0 hu_ord j
  obtain ⟨s₀, hs₀, hpN⟩ := exists_pos_mem_tubeNarrow hp
  have hpos : ∀ j : Fin (m + 1), 0 < stateGapT s₀ u j := by
    intro j
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · have hj0 := hpN 0
      rw [tubeCoord_stateWickDiff] at hj0
      have him0 := eucl_im_realPt (stateGapD u) (stateGapY u) 0
      have hre0 : ((realPt (stateGapD u) (stateGapY u)).1 0).re = u 0 0 := Complex.ofReal_re _
      show 0 < u 0 0 - s₀; linarith
    · have hji := hpN i.succ
      rw [tubeCoord_stateWickDiff] at hji
      have himi := eucl_im_realPt (stateGapD u) (stateGapY u) i.succ
      have hrei : ((realPt (stateGapD u) (stateGapY u)).1 i.succ).re = gapD u i :=
        Complex.ofReal_re _
      show 0 < gapD u i - 2 * s₀; linarith
  have hval : tubeStateKernel hC₀ hlaws ho4 hreal m (stateWickDiff m u) =
      Vs0 hC₀ hlaws ho4 hreal hs₀ m (realPt (stateGapT s₀ u) (stateGapY u)) := by
    unfold tubeStateKernel
    rw [tubeStateKernelTP_eq_Vs0 hC₀ hlaws ho4 hreal hs₀ m hpN,
      shiftGapState_tubeCoord_stateWickDiff]
  have hmem : realPt (stateGapT s₀ u) (stateGapY u) ∈ tubeSet (m + 1) 3 := by
    rw [mem_tubeSet_iff_mem_tubeNarrow_zero, realPt_mem_tubeNarrow]
    exact hpos
  have ht := ((innerSL ℂ (chainVec (hlaws.osHyp hC₀) Q)).continuous.tendsto _).comp
    (Vs0_tendsto hC₀ hlaws ho4 hreal hs₀ m hmem)
  obtain ⟨N, hN⟩ := exists_pow_half_le (half_pos hs₀)
  have hev : (fun n : ℕ ↦ inner ℂ (chainVec (hlaws.osHyp hC₀) Q)
        (Vn (hlaws.osHyp hC₀) hs₀ m n (realPt (stateGapT s₀ u) (stateGapY u)))) =ᶠ[atTop]
      (fun n : ℕ ↦ svN S (Q.r + (m + 1))
        (schwartzStarRevProd Q.r (m + 1) (chainReflProd Q)
          (trS u (prodBump ((1 / 2 : ℝ) ^ n) (pow_half_pos n) (m + 1))))) := by
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    have hpow : (1 / 2 : ℝ) ^ n ≤ s₀ / 2 :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn).trans hN
    rw [inner_chainVec_Vn_gap hC₀ hlaws ho4 hreal hs₀ m n Q u hpos]
    have hr : rad s₀ n = (1 / 2 : ℝ) ^ n := rad_eq_pow_of_le hpow
    have hpb : Pn hs₀ m n = prodBump ((1 / 2 : ℝ) ^ n) (pow_half_pos n) (m + 1) :=
      prodBump_congr_rad (rad_pos hs₀ n) (pow_half_pos n) hr (m + 1)
    rw [hpb]
  rw [hval]
  exact ht.congr' hev

/-- Canonical inverse coordinate map from `TP r` back to `Fin r → Fin 4 → ℂ`. -/
def unwickTP (r : ℕ) (p : TP r) : Fin r → Fin 4 → ℂ :=
  fun j μ ↦ if h0 : μ = 0 then Complex.I * p.1 j else p.2 j (μ.pred h0)

lemma differentiable_unwickTP (r : ℕ) : Differentiable ℂ (unwickTP r) := by
  refine differentiable_pi.mpr fun j ↦ differentiable_pi.mpr fun μ ↦ ?_
  by_cases h0 : μ = 0
  · subst h0
    have heq : (fun p : TP r ↦ unwickTP r p j 0) = fun p ↦ Complex.I * p.1 j :=
      funext fun p ↦ dite_eq_left rfl
    rw [heq]
    have h1 : Differentiable ℂ (fun p : TP r ↦ p.1 j) := by
      show Differentiable ℂ ((fun x : Fin r → ℂ ↦ x j) ∘ (Prod.fst : TP r → Fin r → ℂ))
      exact (differentiable_apply j).comp differentiable_fst
    exact (differentiable_const Complex.I).mul h1
  · have heq : (fun p : TP r ↦ unwickTP r p j μ) = fun p ↦ p.2 j (μ.pred h0) :=
      funext fun p ↦ dite_eq_right h0
    rw [heq]
    show Differentiable ℂ
      ((fun y : Fin 3 → ℂ ↦ y (μ.pred h0)) ∘ (fun x : Fin r → Fin 3 → ℂ ↦ x j) ∘
        (Prod.snd : TP r → Fin r → Fin 3 → ℂ))
    exact (differentiable_apply (μ.pred h0)).comp ((differentiable_apply j).comp differentiable_snd)

@[simp]
private lemma innerSL_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (u v : E) : innerSL ℂ u v = inner ℂ u v := rfl

lemma tubeCoord_unwickTP (r : ℕ) (p : TP r) : tubeCoord r (unwickTP r p) = p := by
  refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ funext fun k ↦ ?_)
  · show -Complex.I * (if h0 : (0 : Fin 4) = 0 then Complex.I * p.1 j else p.2 j ((0 : Fin 4).pred h0)) = p.1 j
    rw [dite_eq_left rfl, ← mul_assoc]; simp
  · show (if h0 : k.succ = 0 then Complex.I * p.1 j else p.2 j (k.succ.pred h0)) = p.2 j k
    rw [dite_eq_right (Fin.succ_ne_zero k), Fin.pred_succ]

lemma unwickTP_tubeCoord (r : ℕ) (z : Fin r → Fin 4 → ℂ) : unwickTP r (tubeCoord r z) = z := by
  funext j μ
  refine Fin.cases ?_ (fun k ↦ ?_) μ
  · show (if h0 : (0 : Fin 4) = 0 then Complex.I * (-Complex.I * z j 0) else z j ((0 : Fin 4).pred h0).succ) = z j 0
    rw [dite_eq_left rfl, ← mul_assoc]; simp
  · show (if h0 : k.succ = 0 then Complex.I * (-Complex.I * z j 0) else z j (k.succ.pred h0).succ) = z j k.succ
    rw [dite_eq_right (Fin.succ_ne_zero k), Fin.pred_succ]

lemma unwickTP_mem_forwardTube {r : ℕ} {p : TP r} (hp : p ∈ tubeNarrow r 0) :
    unwickTP r p ∈ ForwardTubeSet r := by
  show ∀ j : Fin r, imVec4 (unwickTP r p j) ∈ ForwardCone4D
  rw [← tubeCoord_mem_tubeSet_iff, tubeCoord_unwickTP, mem_tubeSet_iff_mem_tubeNarrow_zero]
  exact hp

include ho4 hreal in
/-- **VACUUM INNER PRODUCT OF `tubeStateKernel`:** -/
theorem inner_vac_tubeStateKernel (m : ℕ) {ζ : Fin (m + 1) → Fin 4 → ℂ}
    (hζ : ζ ∈ ForwardTubeSet (m + 1)) :
    inner ℂ (osVacuumC (osDataOfOffDiag (hlaws.osHyp hC₀)))
      (tubeStateKernel hC₀ hlaws ho4 hreal m ζ) =
      tubeKernel hC₀ hlaws ho4 hreal m (Fin.tail ζ) := by
  have htail_mem : ∀ z ∈ ForwardTubeSet (m + 1), Fin.tail z ∈ ForwardTubeSet m :=
    fun z hz i ↦ hz i.succ
  have hF : DifferentiableOn ℂ
      (fun p : TP (m + 1) ↦ (innerSL ℂ (osVacuumC (osDataOfOffDiag (hlaws.osHyp hC₀))))
        (tubeStateKernel hC₀ hlaws ho4 hreal m (unwickTP (m + 1) p)))
      (tubeNarrow (m + 1) 0) :=
    (innerSL ℂ (osVacuumC (osDataOfOffDiag (hlaws.osHyp hC₀)))).differentiable.comp_differentiableOn
      ((tubeStateKernel_differentiableOn hC₀ hlaws ho4 hreal m).comp
        (differentiable_unwickTP (m + 1)).differentiableOn fun _ hp ↦ unwickTP_mem_forwardTube hp)
  have htail_diff : Differentiable ℂ
      (fun z : Fin (m + 1) → Fin 4 → ℂ ↦ (Fin.tail z : Fin m → Fin 4 → ℂ)) :=
    differentiable_pi.mpr fun i ↦ differentiable_apply (𝕜 := ℂ) i.succ
  have hG : DifferentiableOn ℂ
      (fun p : TP (m + 1) ↦ tubeKernel hC₀ hlaws ho4 hreal m (Fin.tail (unwickTP (m + 1) p)))
      (tubeNarrow (m + 1) 0) :=
    (tubeKernel_differentiableOn hC₀ hlaws ho4 hreal m).comp
      (htail_diff.comp (differentiable_unwickTP (m + 1))).differentiableOn
      fun _ hp ↦ htail_mem _ (unwickTP_mem_forwardTube hp)
  have hpζ : tubeCoord (m + 1) ζ ∈ tubeNarrow (m + 1) 0 :=
    mem_tubeSet_iff_mem_tubeNarrow_zero.mp (tubeCoord_mem_tubeSet_iff.mpr hζ)
  have key := eqOn_tubeNarrow hF hG (fun t y ht ↦ ?_) hpζ
  · rw [unwickTP_tubeCoord, innerSL_apply] at key
    exact key
  · let u := statePosCfg 0 t y
    have hu0 : 0 < u 0 0 := by
      have h0 := stateGapT_statePosCfg 0 t y 0
      have : stateGapT 0 u 0 = u 0 0 - 0 := rfl
      linarith [ht 0]
    have hu_ord : ∀ i : Fin m, 0 < u i.succ 0 - u i.castSucc 0 := by
      intro i
      have hi := gapD_statePosCfg 0 t y i
      show 0 < gapD u i
      linarith [ht i.succ]
    have hpt : unwickTP (m + 1) (realPt t y) = stateWickDiff m u := by
      rw [← unwickTP_tubeCoord (m + 1) (stateWickDiff m u)]
      congr 1
      rw [tubeCoord_stateWickDiff]
      congr 1
      · funext j
        refine Fin.cases ?_ (fun i ↦ ?_) j
        · have h0 := stateGapT_statePosCfg 0 t y 0
          have : stateGapT 0 u 0 = u 0 0 - 0 := rfl
          show t 0 = u 0 0; linarith
        · have hi := gapD_statePosCfg 0 t y i
          show t i.succ = gapD u i; linarith
      · funext j; exact (stateGapY_statePosCfg 0 t y j).symm
    have htail_eq : Fin.tail (stateWickDiff m u) = wickDiff m u := funext fun _ ↦ rfl
    rw [hpt, htail_eq, innerSL_apply]
    have htL := tendsto_inner_Vn_stateWickDiff hC₀ hlaws ho4 hreal m u hu0 hu_ord vac
    have htR := tendsto_svN_prodBump_tubeKernel hC₀ hlaws ho4 hreal m u hu_ord
    have hev : ∀ n : ℕ,
        svN S (vac.r + (m + 1))
          (schwartzStarRevProd vac.r (m + 1) (chainReflProd vac)
            (trS u (prodBump ((1 / 2 : ℝ) ^ n) (pow_half_pos n) (m + 1)))) =
        svN S (m + 1) (trS u (prodBump ((1 / 2 : ℝ) ^ n) (pow_half_pos n) (m + 1))) := by
      intro n
      have h0 : 0 + (m + 1) = m + 1 := Nat.zero_add _
      let G := trS u (prodBump ((1 / 2 : ℝ) ^ n) (pow_half_pos n) (m + 1))
      change svN S (0 + (m + 1)) (schwartzStarRevProd 0 (m + 1) (chainReflProd vac) G) = svN S (m + 1) G
      by_cases hm : G ∈ OffDiagSchwartzSubmodule (m + 1)
      · rw [svN_of_mem hm]
        refine svN_eq_of_cast S h0.symm ⟨G, hm⟩
          (schwartzStarRevProd 0 (m + 1) (chainReflProd vac) G) fun x ↦ ?_
        rw [schwartzStarRevProd_apply, star_chainReflProd_leftRev, Fin.prod_univ_zero, one_mul]
        show G (rightPartCLM 0 (m + 1) x) = G (fun k ↦ x (Fin.cast h0.symm k))
        congr 1; funext k; show x (Fin.natAdd 0 k) = x ⟨k.1, _⟩; congr 1; ext; simp
      · have hm' : schwartzStarRevProd 0 (m + 1) (chainReflProd vac) G ∉
            OffDiagSchwartzSubmodule (0 + (m + 1)) := by
          intro hmem
          apply hm
          obtain ⟨δ, R, hδ, hR, hsupp⟩ := hmem
          refine ⟨δ, R, hδ, hR, fun y hy ↦ ?_⟩
          let x : SpacetimeN (0 + (m + 1)) := fun l ↦ y ⟨l.1, by omega⟩
          have hx : schwartzStarRevProd 0 (m + 1) (chainReflProd vac) G x ≠ 0 := by
            rw [schwartzStarRevProd_apply, star_chainReflProd_leftRev, Fin.prod_univ_zero, one_mul]
            have heq : rightPartCLM 0 (m + 1) x = y := by
              funext k; show y ⟨0 + k.1, _⟩ = y k; congr 1; ext; simp
            rwa [heq]
          obtain ⟨hb, hs⟩ := hsupp x hx
          exact ⟨fun k ↦ hb ⟨k.1, by omega⟩,
            fun i j hij ↦ hs ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ (fun h ↦ hij (Fin.ext (Fin.mk.inj h)))⟩
        unfold svN
        rw [dite_eq_right hm', dite_eq_right hm]
    simp_rw [hev] at htL
    exact tendsto_nhds_unique htL htR

/-- Seam-joined difference tuple `seamJoin m₁ m₂ ζ₁ ζ₂ : Fin (m₁ + 1 + m₂) → Fin 4 → ℂ`. -/
def seamJoin (m₁ m₂ : ℕ) (ζ₁ : Fin (m₁ + 1) → Fin 4 → ℂ) (ζ₂ : Fin (m₂ + 1) → Fin 4 → ℂ) :
    Fin (m₁ + 1 + m₂) → Fin 4 → ℂ :=
  fun j μ ↦
    if hj1 : j.1 < m₁ then
      -star (ζ₁ ⟨m₁ - j.1, by omega⟩ μ)
    else if hj2 : j.1 = m₁ then
      ζ₂ 0 μ - star (ζ₁ 0 μ)
    else
      ζ₂ ⟨j.1 - m₁, by omega⟩ μ

lemma imVec4_neg_star (v : Fin 4 → ℂ) : imVec4 (fun μ ↦ -star (v μ)) = imVec4 v := by
  funext μ
  simp [imVec4]

lemma seamJoin_mem_forwardTube {m₁ m₂ : ℕ} {ζ₁ : Fin (m₁ + 1) → Fin 4 → ℂ}
    {ζ₂ : Fin (m₂ + 1) → Fin 4 → ℂ}
    (hζ₁ : ζ₁ ∈ ForwardTubeSet (m₁ + 1)) (hζ₂ : ζ₂ ∈ ForwardTubeSet (m₂ + 1)) :
    seamJoin m₁ m₂ ζ₁ ζ₂ ∈ ForwardTubeSet (m₁ + 1 + m₂) := by
  intro j
  unfold seamJoin
  by_cases hj1 : j.1 < m₁
  · simp only [hj1, ↓reduceDIte]
    rw [imVec4_neg_star]
    exact hζ₁ ⟨m₁ - j.1, by omega⟩
  · by_cases hj2 : j.1 = m₁
    · have hd : (fun μ ↦ seamJoin m₁ m₂ ζ₁ ζ₂ j μ) = fun μ ↦ ζ₂ 0 μ - star (ζ₁ 0 μ) := by
        funext μ; unfold seamJoin; rw [dite_eq_right hj1, dite_eq_left hj2]
      change imVec4 (fun μ ↦ seamJoin m₁ m₂ ζ₁ ζ₂ j μ) ∈ ForwardCone4D
      rw [hd]
      have him : imVec4 (fun μ ↦ ζ₂ 0 μ - star (ζ₁ 0 μ)) = imVec4 (ζ₂ 0) + imVec4 (ζ₁ 0) := by
        funext μ; simp [imVec4, sub_neg_eq_add]
      rw [him]
      have h1 := hζ₁ 0
      have h2 := hζ₂ 0
      refine ⟨add_pos h2.1 h1.1, ?_⟩
      have hmsq : minkowskiSq4 (imVec4 (ζ₂ 0) + imVec4 (ζ₁ 0)) =
          minkowskiSq4 (imVec4 (ζ₂ 0)) + minkowskiSq4 (imVec4 (ζ₁ 0)) +
            2 * minkowskiInner4 (imVec4 (ζ₂ 0)) (imVec4 (ζ₁ 0)) := by
        simp only [minkowskiSq4, minkowskiInner4, Pi.add_apply]; ring
      have hinn := minkowskiInner4_nonneg_of_cone ⟨h2.1.le, h2.2.le⟩ ⟨h1.1.le, h1.2.le⟩
      linarith [h1.2, h2.2]
    · have hd : (fun μ ↦ seamJoin m₁ m₂ ζ₁ ζ₂ j μ) = fun μ ↦ ζ₂ ⟨j.1 - m₁, by omega⟩ μ := by
        funext μ; unfold seamJoin; rw [dite_eq_right hj1, dite_eq_right hj2]
      change imVec4 (fun μ ↦ seamJoin m₁ m₂ ζ₁ ζ₂ j μ) ∈ ForwardCone4D
      rw [hd]
      exact hζ₂ ⟨j.1 - m₁, by omega⟩

/-- Euclidean configuration joining reflected/reversed `u₁` (`m₁ + 1` points) and `u₂` (`m₂ + 1` points). -/
def joinReflCfg (m₁ m₂ : ℕ) (u₁ : SpacetimeN (m₁ + 1)) (u₂ : SpacetimeN (m₂ + 1)) :
    SpacetimeN (m₁ + 1 + m₂ + 1) :=
  fun k ↦
    if hk : k.1 < m₁ + 1 then
      timeReflEquiv4 (u₁ ⟨m₁ - k.1, by omega⟩)
    else
      u₂ ⟨k.1 - (m₁ + 1), by omega⟩

lemma wickDiff_joinReflCfg (m₁ m₂ : ℕ) (u₁ : SpacetimeN (m₁ + 1)) (u₂ : SpacetimeN (m₂ + 1)) :
    wickDiff (m₁ + 1 + m₂) (joinReflCfg m₁ m₂ u₁ u₂) =
      seamJoin m₁ m₂ (stateWickDiff m₁ u₁) (stateWickDiff m₂ u₂) := by
  funext j μ
  by_cases hj1 : j.1 < m₁
  · have hR : seamJoin m₁ m₂ (stateWickDiff m₁ u₁) (stateWickDiff m₂ u₂) j μ =
        -star (stateWickDiff m₁ u₁ ⟨m₁ - j.1, by omega⟩ μ) := by
      unfold seamJoin; rw [dite_eq_left hj1]
    rw [hR]
    have hk1 : j.succ.1 < m₁ + 1 := by simp; omega
    have hk0 : j.castSucc.1 < m₁ + 1 := by simp; omega
    let i : Fin m₁ := ⟨m₁ - (j.1 + 1), by omega⟩
    have hidx : (⟨m₁ - j.1, by omega⟩ : Fin (m₁ + 1)) = i.succ := by ext; dsimp [i]; omega
    have hJ1 : joinReflCfg m₁ m₂ u₁ u₂ j.succ = timeReflEquiv4 (u₁ i.castSucc) := by
      unfold joinReflCfg; rw [dite_eq_left hk1]; congr 1
    have hJ0 : joinReflCfg m₁ m₂ u₁ u₂ j.castSucc = timeReflEquiv4 (u₁ i.succ) := by
      unfold joinReflCfg; rw [dite_eq_left hk0]; congr 2
    rw [hidx]
    unfold wickDiff
    rw [hJ1, hJ0]
    have hsw : stateWickDiff m₁ u₁ i.succ μ = wickDiff m₁ u₁ i μ := rfl
    rw [hsw]
    unfold wickDiff
    by_cases hμ : μ = 0
    · subst hμ
      simp [timeReflEquiv4]
      ring
    · simp [hμ, timeReflEquiv4]
  · by_cases hj2 : j.1 = m₁
    · have hR : seamJoin m₁ m₂ (stateWickDiff m₁ u₁) (stateWickDiff m₂ u₂) j μ =
          stateWickDiff m₂ u₂ 0 μ - star (stateWickDiff m₁ u₁ 0 μ) := by
        unfold seamJoin; rw [dite_eq_right hj1, dite_eq_left hj2]
      rw [hR]
      have hk1 : ¬ (j.succ.1 < m₁ + 1) := by simp; omega
      have hk0 : j.castSucc.1 < m₁ + 1 := by simp; omega
      have hJ1 : joinReflCfg m₁ m₂ u₁ u₂ j.succ = u₂ 0 := by
        unfold joinReflCfg; rw [dite_eq_right hk1]; congr 1; ext; simp [hj2]
      have hJ0 : joinReflCfg m₁ m₂ u₁ u₂ j.castSucc = timeReflEquiv4 (u₁ 0) := by
        unfold joinReflCfg; rw [dite_eq_left hk0]; congr 1; ext; simp [hj2]
      unfold wickDiff
      rw [hJ1, hJ0]
      by_cases hμ : μ = 0
      · subst hμ
        simp [stateWickDiff, timeReflEquiv4]
        ring
      · simp [stateWickDiff, hμ, timeReflEquiv4]
    · have hR : seamJoin m₁ m₂ (stateWickDiff m₁ u₁) (stateWickDiff m₂ u₂) j μ =
          stateWickDiff m₂ u₂ ⟨j.1 - m₁, by omega⟩ μ := by
        unfold seamJoin; rw [dite_eq_right hj1, dite_eq_right hj2]
      rw [hR]
      have hk1 : ¬ (j.succ.1 < m₁ + 1) := by simp; omega
      have hk0 : ¬ (j.castSucc.1 < m₁ + 1) := by simp; omega
      let l : Fin m₂ := ⟨j.1 - (m₁ + 1), by omega⟩
      have hidx : (⟨j.1 - m₁, by omega⟩ : Fin (m₂ + 1)) = l.succ := by ext; dsimp [l]; omega
      have hJ1 : joinReflCfg m₁ m₂ u₁ u₂ j.succ = u₂ l.succ := by
        unfold joinReflCfg; rw [dite_eq_right hk1]; congr 1; ext; simp [l]; omega
      have hJ0 : joinReflCfg m₁ m₂ u₁ u₂ j.castSucc = u₂ l.castSucc := by
        unfold joinReflCfg; rw [dite_eq_right hk0]; rfl
      rw [hidx]
      have hsw : stateWickDiff m₂ u₂ l.succ μ = wickDiff m₂ u₂ l μ := rfl
      rw [hsw]
      unfold wickDiff
      rw [hJ1, hJ0]

lemma differentiableAt_star_seamJoin_left (m₁ m₂ : ℕ)
    (ζ₂ : Fin (m₂ + 1) → Fin 4 → ℂ)
    {G : (Fin (m₁ + 1 + m₂) → Fin 4 → ℂ) → ℂ}
    {ζ₁ : Fin (m₁ + 1) → Fin 4 → ℂ}
    (hG : DifferentiableAt ℂ G (seamJoin m₁ m₂ ζ₁ ζ₂)) :
    DifferentiableAt ℂ (fun w₁ : Fin (m₁ + 1) → Fin 4 → ℂ ↦ star (G (seamJoin m₁ m₂ w₁ ζ₂))) ζ₁ := by
  let projCoord (k : Fin (m₁ + 1)) (μ : Fin 4) : (Fin (m₁ + 1) → Fin 4 → ℂ) →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 ↦ ℂ) μ).comp
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (m₁ + 1) ↦ Fin 4 → ℂ) k)
  let L_lin : (Fin (m₁ + 1) → Fin 4 → ℂ) →L[ℂ] (Fin (m₁ + 1 + m₂) → Fin 4 → ℂ) :=
    ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.pi fun μ ↦
      if hj1 : j.1 < m₁ then
        -(projCoord ⟨m₁ - j.1, by omega⟩ μ)
      else if hj2 : j.1 = m₁ then
        -(projCoord 0 μ)
      else 0
  let c₀ : Fin (m₁ + 1 + m₂) → Fin 4 → ℂ :=
    fun j μ ↦
      if j.1 < m₁ then 0
      else if j.1 = m₁ then ζ₂ 0 μ
      else ζ₂ ⟨j.1 - m₁, by omega⟩ μ
  let conjPi : (Fin (m₁ + 1) → Fin 4 → ℂ) ≃L[ℝ] (Fin (m₁ + 1) → Fin 4 → ℂ) :=
    { toFun := fun w k μ ↦ star (w k μ)
      invFun := fun w k μ ↦ star (w k μ)
      map_add' := fun a b ↦ by funext k μ; simp
      map_smul' := fun r a ↦ by funext k μ; simp [Complex.real_smul]
      left_inv := fun a ↦ by funext k μ; simp
      right_inv := fun a ↦ by funext k μ; simp
      continuous_toFun := continuous_pi fun k ↦ continuous_pi fun μ ↦
        continuous_star.comp ((continuous_apply μ).comp (continuous_apply k))
      continuous_invFun := continuous_pi fun k ↦ continuous_pi fun μ ↦
        continuous_star.comp ((continuous_apply μ).comp (continuous_apply k)) }
  have hseam_eq : ∀ w₁ : Fin (m₁ + 1) → Fin 4 → ℂ,
      seamJoin m₁ m₂ w₁ ζ₂ = c₀ + L_lin (conjPi w₁) := by
    intro w₁; funext j μ
    unfold seamJoin
    dsimp [c₀, L_lin, projCoord, conjPi]
    split_ifs <;> simp [sub_eq_add_neg, add_comm]
  have hfR : HasFDerivAt (fun w₁ ↦ star (G (seamJoin m₁ m₂ w₁ ζ₂)))
      ((Complex.conjCLE.toContinuousLinearMap).comp
        (((fderiv ℂ G (seamJoin m₁ m₂ ζ₁ ζ₂)).restrictScalars ℝ).comp
          ((L_lin.restrictScalars ℝ).comp conjPi.toContinuousLinearMap))) ζ₁ := by
    have h1 : HasFDerivAt (fun u : Fin (m₁ + 1) → Fin 4 → ℂ ↦ c₀ + L_lin u)
        (L_lin.restrictScalars ℝ) (conjPi ζ₁) :=
      (L_lin.hasFDerivAt.restrictScalars ℝ).const_add c₀
    have h2 : HasFDerivAt (fun w₁ ↦ c₀ + L_lin (conjPi w₁))
        ((L_lin.restrictScalars ℝ).comp conjPi.toContinuousLinearMap) ζ₁ :=
      h1.comp ζ₁ conjPi.hasFDerivAt
    have h2' : HasFDerivAt (fun w₁ ↦ seamJoin m₁ m₂ w₁ ζ₂)
        ((L_lin.restrictScalars ℝ).comp conjPi.toContinuousLinearMap) ζ₁ := by
      simpa only [← hseam_eq] using h2
    have h3 : HasFDerivAt G ((fderiv ℂ G (seamJoin m₁ m₂ ζ₁ ζ₂)).restrictScalars ℝ)
        (seamJoin m₁ m₂ ζ₁ ζ₂) := hG.hasFDerivAt.restrictScalars ℝ
    exact Complex.conjCLE.hasFDerivAt.comp ζ₁ (h3.comp ζ₁ h2')
  let D_C : (Fin (m₁ + 1) → Fin 4 → ℂ) →L[ℂ] ℂ :=
    { toFun := fun h ↦ star ((fderiv ℂ G (seamJoin m₁ m₂ ζ₁ ζ₂)) (L_lin (conjPi h)))
      map_add' := fun h₁ h₂ ↦ by simp [map_add]
      map_smul' := fun c h ↦ by
        have hc : conjPi (c • h) = star c • conjPi h := by
          funext k μ; simp [conjPi, Complex.star_def, mul_comm]
        rw [hc, L_lin.map_smul, (fderiv ℂ G _).map_smul]
        simp
      cont := continuous_star.comp
        ((fderiv ℂ G _).continuous.comp (L_lin.continuous.comp conjPi.continuous)) }
  have hfC : HasFDerivAt (fun w₁ ↦ star (G (seamJoin m₁ m₂ w₁ ζ₂))) D_C ζ₁ := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    exact hasFDerivAt_iff_isLittleO_nhds_zero.mp hfR
  exact hfC.differentiableAt

lemma nbump_timeRefl (ε : ℝ) (hε : 0 < ε) (v : Spacetime4) :
    nbump ε hε (timeReflEquiv4 v) = nbump ε hε v := by
  have hnorm : euclidNormSq4 (timeReflEquiv4 v) = euclidNormSq4 v := by
    rw [euclidNormSq4_eq, euclidNormSq4_eq]; simp
  unfold nbump radialBump radialRaw
  simp [hnorm]

include ho4 hreal in
/-- **FUNDAMENTAL HILBERT INNER PRODUCT IDENTITY OF `tubeStateKernel` (`BP1`–`BP2a`):** -/
theorem inner_tubeStateKernel_eq_tubeKernel (m₁ m₂ : ℕ)
    {ζ₁ : Fin (m₁ + 1) → Fin 4 → ℂ} {ζ₂ : Fin (m₂ + 1) → Fin 4 → ℂ}
    (hζ₁ : ζ₁ ∈ ForwardTubeSet (m₁ + 1)) (hζ₂ : ζ₂ ∈ ForwardTubeSet (m₂ + 1)) :
    inner ℂ (tubeStateKernel hC₀ hlaws ho4 hreal m₁ ζ₁)
      (tubeStateKernel hC₀ hlaws ho4 hreal m₂ ζ₂) =
      tubeKernel hC₀ hlaws ho4 hreal (m₁ + 1 + m₂) (seamJoin m₁ m₂ ζ₁ ζ₂) := by
  let hS := hlaws.osHyp hC₀
  have hEucl : ∀ (u₁ : SpacetimeN (m₁ + 1)) (u₂ : SpacetimeN (m₂ + 1)),
      0 < u₁ 0 0 → (∀ i : Fin m₁, 0 < u₁ i.succ 0 - u₁ i.castSucc 0) →
      0 < u₂ 0 0 → (∀ i : Fin m₂, 0 < u₂ i.succ 0 - u₂ i.castSucc 0) →
      inner ℂ (tubeStateKernel hC₀ hlaws ho4 hreal m₁ (stateWickDiff m₁ u₁))
        (tubeStateKernel hC₀ hlaws ho4 hreal m₂ (stateWickDiff m₂ u₂)) =
        tubeKernel hC₀ hlaws ho4 hreal (m₁ + 1 + m₂)
          (seamJoin m₁ m₂ (stateWickDiff m₁ u₁) (stateWickDiff m₂ u₂)) := by
    intro u₁ u₂ hu₁0 hu₁_ord hu₂0 hu₂_ord
    have hp1 : tubeCoord (m₁ + 1) (stateWickDiff m₁ u₁) ∈ tubeSet (m₁ + 1) 3 := by
      rw [tubeCoord_stateWickDiff, mem_tubeSet_iff_mem_tubeNarrow_zero, realPt_mem_tubeNarrow]
      exact Fin.cases hu₁0 hu₁_ord
    have hp2 : tubeCoord (m₂ + 1) (stateWickDiff m₂ u₂) ∈ tubeSet (m₂ + 1) 3 := by
      rw [tubeCoord_stateWickDiff, mem_tubeSet_iff_mem_tubeNarrow_zero, realPt_mem_tubeNarrow]
      exact Fin.cases hu₂0 hu₂_ord
    obtain ⟨s₁, hs₁, hp1N⟩ := exists_pos_mem_tubeNarrow hp1
    obtain ⟨s₂, hs₂, hp2N⟩ := exists_pos_mem_tubeNarrow hp2
    let s₀ := min s₁ s₂
    have hs₀ : 0 < s₀ := lt_min hs₁ hs₂
    have hp1N0 : tubeCoord (m₁ + 1) (stateWickDiff m₁ u₁) ∈ tubeNarrow (m₁ + 1) (2 * s₀) :=
      fun j ↦ by linarith [hp1N j, min_le_left s₁ s₂]
    have hp2N0 : tubeCoord (m₂ + 1) (stateWickDiff m₂ u₂) ∈ tubeNarrow (m₂ + 1) (2 * s₀) :=
      fun j ↦ by linarith [hp2N j, min_le_right s₁ s₂]
    have hpos1 : ∀ j : Fin (m₁ + 1), 0 < stateGapT s₀ u₁ j := by
      intro j
      refine Fin.cases ?_ (fun i ↦ ?_) j
      · have hj0 := hp1N0 0; rw [tubeCoord_stateWickDiff] at hj0
        have him := eucl_im_realPt (stateGapD u₁) (stateGapY u₁) 0
        have hre : ((realPt (stateGapD u₁) (stateGapY u₁)).1 0).re = u₁ 0 0 := Complex.ofReal_re _
        show 0 < u₁ 0 0 - s₀; linarith
      · have hji := hp1N0 i.succ; rw [tubeCoord_stateWickDiff] at hji
        have him := eucl_im_realPt (stateGapD u₁) (stateGapY u₁) i.succ
        have hre : ((realPt (stateGapD u₁) (stateGapY u₁)).1 i.succ).re = gapD u₁ i :=
          Complex.ofReal_re _
        show 0 < gapD u₁ i - 2 * s₀; linarith
    have hpos2 : ∀ j : Fin (m₂ + 1), 0 < stateGapT s₀ u₂ j := by
      intro j
      refine Fin.cases ?_ (fun i ↦ ?_) j
      · have hj0 := hp2N0 0; rw [tubeCoord_stateWickDiff] at hj0
        have him := eucl_im_realPt (stateGapD u₂) (stateGapY u₂) 0
        have hre : ((realPt (stateGapD u₂) (stateGapY u₂)).1 0).re = u₂ 0 0 := Complex.ofReal_re _
        show 0 < u₂ 0 0 - s₀; linarith
      · have hji := hp2N0 i.succ; rw [tubeCoord_stateWickDiff] at hji
        have him := eucl_im_realPt (stateGapD u₂) (stateGapY u₂) i.succ
        have hre : ((realPt (stateGapD u₂) (stateGapY u₂)).1 i.succ).re = gapD u₂ i :=
          Complex.ofReal_re _
        show 0 < gapD u₂ i - 2 * s₀; linarith
    have hval1 : tubeStateKernel hC₀ hlaws ho4 hreal m₁ (stateWickDiff m₁ u₁) =
        Vs0 hC₀ hlaws ho4 hreal hs₀ m₁ (realPt (stateGapT s₀ u₁) (stateGapY u₁)) := by
      unfold tubeStateKernel
      rw [tubeStateKernelTP_eq_Vs0 hC₀ hlaws ho4 hreal hs₀ m₁ hp1N0,
        shiftGapState_tubeCoord_stateWickDiff]
    have hval2 : tubeStateKernel hC₀ hlaws ho4 hreal m₂ (stateWickDiff m₂ u₂) =
        Vs0 hC₀ hlaws ho4 hreal hs₀ m₂ (realPt (stateGapT s₀ u₂) (stateGapY u₂)) := by
      unfold tubeStateKernel
      rw [tubeStateKernelTP_eq_Vs0 hC₀ hlaws ho4 hreal hs₀ m₂ hp2N0,
        shiftGapState_tubeCoord_stateWickDiff]
    have hm_pt1 : realPt (stateGapT s₀ u₁) (stateGapY u₁) ∈ tubeSet (m₁ + 1) 3 :=
      mem_tubeSet_iff_mem_tubeNarrow_zero.mpr (realPt_mem_tubeNarrow.mpr hpos1)
    have hm_pt2 : realPt (stateGapT s₀ u₂) (stateGapY u₂) ∈ tubeSet (m₂ + 1) 3 :=
      mem_tubeSet_iff_mem_tubeNarrow_zero.mpr (realPt_mem_tubeNarrow.mpr hpos2)
    have htV1 := Vs0_tendsto hC₀ hlaws ho4 hreal hs₀ m₁ hm_pt1
    have htV2 := Vs0_tendsto hC₀ hlaws ho4 hreal hs₀ m₂ hm_pt2
    have ht_inn := Filter.Tendsto.inner (𝕜 := ℂ) htV1 htV2
    let uJ := joinReflCfg m₁ m₂ u₁ u₂
    have huJ_ord : ∀ j : Fin (m₁ + 1 + m₂), 0 < uJ j.succ 0 - uJ j.castSucc 0 := by
      intro j
      unfold uJ joinReflCfg
      by_cases hj1 : j.1 < m₁
      · have hk1 : j.1 + 1 < m₁ + 1 := by omega
        have hk0 : j.1 < m₁ + 1 := by omega
        simp only [Fin.val_succ, Fin.val_castSucc, hk1, hk0, ↓reduceDIte]
        have hstep := hu₁_ord ⟨m₁ - (j.1 + 1), by omega⟩
        have e1 : (⟨m₁ - (j.1 + 1), by omega⟩ : Fin m₁).succ = ⟨m₁ - j.1, by omega⟩ := by
          ext; simp; omega
        have e0 : (⟨m₁ - (j.1 + 1), by omega⟩ : Fin m₁).castSucc = ⟨m₁ - (j.1 + 1), by omega⟩ := by
          ext; rfl
        rw [e1, e0] at hstep
        show -(u₁ ⟨m₁ - (j.1 + 1), by omega⟩ 0) - -(u₁ ⟨m₁ - j.1, by omega⟩ 0) > 0
        linarith
      · by_cases hj2 : j.1 = m₁
        · have hk1 : ¬ (j.1 + 1 < m₁ + 1) := by omega
          have hk0 : j.1 < m₁ + 1 := by omega
          have hsub1 : (⟨j.1 + 1 - (m₁ + 1), by omega⟩ : Fin (m₂ + 1)) = 0 := by ext; simp [hj2]
          have hsub0 : (⟨m₁ - j.1, by omega⟩ : Fin (m₁ + 1)) = 0 := by ext; simp [hj2]
          simp only [Fin.val_succ, Fin.val_castSucc, hk1, hk0, ↓reduceDIte, hsub1, hsub0]
          show u₂ 0 0 - -(u₁ 0 0) > 0
          linarith
        · have hk1 : ¬ (j.1 + 1 < m₁ + 1) := by omega
          have hk0 : ¬ (j.1 < m₁ + 1) := by omega
          let l : Fin m₂ := ⟨j.1 - (m₁ + 1), by omega⟩
          have hsub1 : (⟨j.1 + 1 - (m₁ + 1), by omega⟩ : Fin (m₂ + 1)) = l.succ := by
            ext; dsimp [l]; omega
          have hsub0 : (⟨j.1 - (m₁ + 1), by omega⟩ : Fin (m₂ + 1)) = l.castSucc := by
            ext; rfl
          simp only [Fin.val_succ, Fin.val_castSucc, hk1, hk0, ↓reduceDIte, hsub1, hsub0]
          exact hu₂_ord l
    have ht_ker := tendsto_svN_prodBump_tubeKernel hC₀ hlaws ho4 hreal (m₁ + 1 + m₂) uJ huJ_ord
    rw [wickDiff_joinReflCfg] at ht_ker
    obtain ⟨N, hN⟩ := exists_pow_half_le (half_pos hs₀)
    have hev : (fun n : ℕ ↦ inner ℂ
          (Vn hS hs₀ m₁ n (realPt (stateGapT s₀ u₁) (stateGapY u₁)))
          (Vn hS hs₀ m₂ n (realPt (stateGapT s₀ u₂) (stateGapY u₂)))) =ᶠ[atTop]
        (fun n : ℕ ↦ svN S (m₁ + 1 + m₂ + 1)
          (trS uJ (prodBump ((1 / 2 : ℝ) ^ n) (pow_half_pos n) (m₁ + 1 + m₂ + 1)))) := by
      filter_upwards [Filter.eventually_ge_atTop N] with n hn
      have hpow : (1 / 2 : ℝ) ^ n ≤ s₀ / 2 :=
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn).trans hN
      have hr : rad s₀ n = (1 / 2 : ℝ) ^ n := rad_eq_pow_of_le hpow
      let Λ := bumpLetterM s₀ (rad s₀ n) (rad_pos hs₀ n) (two_rad_le s₀ n)
      let P₁ := (wordSys hS (s₀ / 2)).wg (m₁ + 1)
        (trl tauM (m₁ + 1) (stateLetters s₀ hs₀ m₁ n) (stateGapY u₁)) (stateGapT s₀ u₁)
      have h1 := datum_cwTube_ofReal_ofReal hC₀ hlaws ho4 (half_pos hs₀) (m₁ + 1)
        (stateLetters s₀ hs₀ m₁ n) (t := stateGapT s₀ u₁) hpos1 (stateGapY u₁)
      change inner ℂ
        ((wordSys hS (s₀ / 2)).cwTube tauM (m₁ + 1) (stateLetters s₀ hs₀ m₁ n)
          (fun j ↦ ((stateGapT s₀ u₁ j : ℝ) : ℂ)) (fun j k ↦ ((stateGapY u₁ j k : ℝ) : ℂ)))
        (Vn hS hs₀ m₂ n (realPt (stateGapT s₀ u₂) (stateGapY u₂))) = _
      rw [h1, inner_chainVec_Vn_gap hC₀ hlaws ho4 hreal hs₀ m₂ n P₁ u₂ hpos2]
      have hP1r : P₁.r = m₁ + 1 := stateWord_r hS Λ m₁ (stateGapT s₀ u₁) (stateGapY u₁) hpos1
      have hcast : P₁.r + (m₂ + 1) = m₁ + 1 + m₂ + 1 := by omega
      have hpt_eq : ∀ x : SpacetimeN (m₁ + 1 + m₂ + 1),
          trS uJ (prodBump ((1 / 2 : ℝ) ^ n) (pow_half_pos n) (m₁ + 1 + m₂ + 1)) x =
            schwartzStarRevProd P₁.r (m₂ + 1) (chainReflProd P₁) (trS u₂ (Pn hs₀ m₂ n))
              (fun k ↦ x (Fin.cast hcast k)) := by
        intro x
        unfold Pn
        rw [schwartzStarRevProd_apply, star_chainReflProd_leftRev, trS_prodBump_apply,
          trS_prodBump_apply]
        let x' : SpacetimeN (P₁.r + (m₂ + 1)) := fun k ↦ x (Fin.cast hcast k)
        have hnb_gen : ∀ (r₁ r₂ : ℝ) (h₁ : 0 < r₁) (h₂ : 0 < r₂), r₁ = r₂ →
            nbump r₁ h₁ = nbump r₂ h₂ := by
          rintro r₁ _ h₁ h₂ rfl; rfl
        have hsplit_prod : (∏ k : Fin (m₁ + 1 + m₂ + 1),
              nbump ((1 / 2 : ℝ) ^ n) (pow_half_pos n) (x k - uJ k)) =
            (∏ i : Fin P₁.r, nbump ((1 / 2 : ℝ) ^ n) (pow_half_pos n)
              (x' (Fin.castAdd (m₂ + 1) i) - uJ (Fin.cast hcast (Fin.castAdd (m₂ + 1) i)))) *
            (∏ j : Fin (m₂ + 1), nbump ((1 / 2 : ℝ) ^ n) (pow_half_pos n)
              (x' (Fin.natAdd P₁.r j) - uJ (Fin.cast hcast (Fin.natAdd P₁.r j)))) := by
          have e := Fin.prod_univ_add (a := P₁.r) (b := m₂ + 1)
            (fun k ↦ nbump ((1 / 2 : ℝ) ^ n) (pow_half_pos n) (x (Fin.cast hcast k) - uJ (Fin.cast hcast k)))
          refine (Finset.prod_equiv (finCongr hcast.symm) (fun _ ↦ by simp) fun k _ ↦ ?_).trans e
          simp [finCongr]
        rw [hsplit_prod]
        congr 1
        · let yL : SpacetimeN (m₁ + 1) := fun k ↦
            timeReflEquiv4 (x' (Fin.castAdd (m₂ + 1) (Fin.cast hP1r.symm (Fin.rev k))))
          have hev1 := evalP_stateWord_bump hS hs₀ (rad_pos hs₀ n) (two_rad_le s₀ n) m₁ u₁ hpos1 yL
          rw [trS_prodBump_apply] at hev1
          have hev1' : evalP P₁ (seqOf yL) =
              ∏ k : Fin (m₁ + 1), nbump (rad s₀ n) (rad_pos hs₀ n) (yL k - u₁ k) := hev1
          have hP1_prod : (∏ i : Fin P₁.r, reflFn (P₁.f (Fin.rev i)) (x' (Fin.castAdd (m₂ + 1) i))) =
              evalP P₁ (seqOf yL) := by
            unfold evalP
            rw [← Equiv.prod_comp Fin.revPerm (fun i ↦ reflFn (P₁.f (Fin.rev i)) (x' (Fin.castAdd (m₂ + 1) i)))]
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            simp only [Fin.revPerm_apply, Fin.rev_rev]
            have hi : (i : ℕ) < m₁ + 1 := lt_of_lt_of_eq i.2 hP1r
            have hseq : seqOf yL (i : ℕ) = yL ⟨i, hi⟩ := by unfold seqOf; rw [dite_eq_left hi]
            rw [hseq, reflFn_apply]
            congr 1
            show timeReflEquiv4 (x' (Fin.castAdd (m₂ + 1) (Fin.rev i))) =
              timeReflEquiv4 (x' (Fin.castAdd (m₂ + 1) (Fin.cast hP1r.symm (Fin.rev ⟨i, hi⟩))))
            congr 3; ext; simp [Fin.rev]; omega
          rw [hP1_prod, hev1']
          let eL : Fin (m₁ + 1) ≃ Fin P₁.r := Fin.revPerm.trans (finCongr hP1r.symm)
          rw [← Equiv.prod_comp eL]
          refine Finset.prod_congr rfl fun k _ ↦ ?_
          dsimp [eL, yL, finCongr]
          simp only [Fin.revPerm_apply]
          have hk_lt : (Fin.cast hcast (Fin.castAdd (m₂ + 1) (Fin.cast hP1r.symm (Fin.rev k)))).1 < m₁ + 1 := by
            simp [Fin.rev]
          have huJ_k : uJ (Fin.cast hcast (Fin.castAdd (m₂ + 1) (Fin.cast hP1r.symm (Fin.rev k)))) =
              timeReflEquiv4 (u₁ k) := by
            unfold uJ joinReflCfg
            rw [dite_eq_left hk_lt]
            congr 1; congr 1; ext; simp [Fin.rev]; omega
          rw [huJ_k]
          have hrefl : x' (Fin.castAdd (m₂ + 1) (Fin.cast hP1r.symm (Fin.rev k))) - timeReflEquiv4 (u₁ k) =
              timeReflEquiv4 (timeReflEquiv4 (x' (Fin.castAdd (m₂ + 1) (Fin.cast hP1r.symm (Fin.rev k)))) - u₁ k) := by
            rw [map_sub, timeRefl_timeRefl]
          rw [hrefl, nbump_timeRefl, hnb_gen _ _ _ _ hr]
        · refine Finset.prod_congr rfl fun j _ ↦ ?_
          have hk_ge : ¬ ((Fin.cast hcast (Fin.natAdd P₁.r j)).1 < m₁ + 1) := by
            simp [hP1r]; omega
          have huJ_j : uJ (Fin.cast hcast (Fin.natAdd P₁.r j)) = u₂ j := by
            unfold uJ joinReflCfg
            rw [dite_eq_right hk_ge]
            congr 1; ext; simp [hP1r]
          rw [huJ_j, hnb_gen _ _ _ _ hr]; rfl
      let FL := schwartzStarRevProd P₁.r (m₂ + 1) (chainReflProd P₁) (trS u₂ (Pn hs₀ m₂ n))
      let FR := trS uJ (prodBump ((1 / 2 : ℝ) ^ n) (pow_half_pos n) (m₁ + 1 + m₂ + 1))
      by_cases hmL : FL ∈ OffDiagSchwartzSubmodule (P₁.r + (m₂ + 1))
      · rw [svN_of_mem hmL]
        exact (svN_eq_of_cast S hcast ⟨FL, hmL⟩ FR hpt_eq).symm
      · have hmR : FR ∉ OffDiagSchwartzSubmodule (m₁ + 1 + m₂ + 1) := by
          intro hmR; apply hmL
          obtain ⟨δ, R, hδ, hR, hsupp⟩ := hmR
          refine ⟨δ, R, hδ, hR, fun y hy ↦ ?_⟩
          let x : SpacetimeN (m₁ + 1 + m₂ + 1) := fun k ↦ y (Fin.cast hcast.symm k)
          have hx_eq : (fun k ↦ x (Fin.cast hcast k)) = y := by funext k; simp [x]
          have hx : FR x ≠ 0 := by
            rw [hpt_eq x]
            change FL (fun k ↦ x (Fin.cast hcast k)) ≠ 0
            rwa [hx_eq]
          obtain ⟨hb, hs⟩ := hsupp x hx
          exact ⟨fun l ↦ hb (Fin.cast hcast l),
            fun i j hij ↦ hs (Fin.cast hcast i) (Fin.cast hcast j)
              (fun h ↦ hij ((Fin.cast_injective hcast) h))⟩
        unfold svN
        rw [dite_eq_right hmL, dite_eq_right hmR]
    rw [hval1, hval2]
    exact tendsto_nhds_unique ht_inn (ht_ker.congr' hev.symm)
  have hStepB : ∀ (u₁ : SpacetimeN (m₁ + 1)),
      0 < u₁ 0 0 → (∀ i : Fin m₁, 0 < u₁ i.succ 0 - u₁ i.castSucc 0) →
      inner ℂ (tubeStateKernel hC₀ hlaws ho4 hreal m₁ (stateWickDiff m₁ u₁))
        (tubeStateKernel hC₀ hlaws ho4 hreal m₂ ζ₂) =
        tubeKernel hC₀ hlaws ho4 hreal (m₁ + 1 + m₂)
          (seamJoin m₁ m₂ (stateWickDiff m₁ u₁) ζ₂) := by
    intro u₁ hu₁0 hu₁_ord
    have hζ₁_eucl : stateWickDiff m₁ u₁ ∈ ForwardTubeSet (m₁ + 1) := by
      show ∀ j, imVec4 (stateWickDiff m₁ u₁ j) ∈ ForwardCone4D
      rw [← tubeCoord_mem_tubeSet_iff, tubeCoord_stateWickDiff,
        mem_tubeSet_iff_mem_tubeNarrow_zero, realPt_mem_tubeNarrow]
      exact Fin.cases hu₁0 hu₁_ord
    have hseam2_diff : Differentiable ℂ
        (fun w₂ : Fin (m₂ + 1) → Fin 4 → ℂ ↦ seamJoin m₁ m₂ (stateWickDiff m₁ u₁) w₂) := by
      refine differentiable_pi.mpr fun j ↦ differentiable_pi.mpr fun μ ↦ ?_
      unfold seamJoin
      by_cases hj1 : j.1 < m₁
      · have heq : (fun w₂ : Fin (m₂ + 1) → Fin 4 → ℂ ↦ seamJoin m₁ m₂ (stateWickDiff m₁ u₁) w₂ j μ) =
            fun _ ↦ -star (stateWickDiff m₁ u₁ ⟨m₁ - j.1, by omega⟩ μ) := by
          funext _; unfold seamJoin; rw [dite_eq_left hj1]
        change Differentiable ℂ (fun w₂ ↦ seamJoin m₁ m₂ (stateWickDiff m₁ u₁) w₂ j μ)
        rw [heq]; exact differentiable_const _
      · by_cases hj2 : j.1 = m₁
        · have heq : (fun w₂ : Fin (m₂ + 1) → Fin 4 → ℂ ↦ seamJoin m₁ m₂ (stateWickDiff m₁ u₁) w₂ j μ) =
              fun w₂ ↦ w₂ 0 μ - star (stateWickDiff m₁ u₁ 0 μ) := by
            funext _; unfold seamJoin; rw [dite_eq_right hj1, dite_eq_left hj2]
          change Differentiable ℂ (fun w₂ ↦ seamJoin m₁ m₂ (stateWickDiff m₁ u₁) w₂ j μ)
          rw [heq]
          have h0 : Differentiable ℂ (fun w₂ : Fin (m₂ + 1) → Fin 4 → ℂ ↦ w₂ 0 μ) := by
            show Differentiable ℂ ((fun v : Fin 4 → ℂ ↦ v μ) ∘
              (fun w₂ : Fin (m₂ + 1) → Fin 4 → ℂ ↦ w₂ (0 : Fin (m₂ + 1))))
            exact (differentiable_apply μ).comp (differentiable_apply (0 : Fin (m₂ + 1)))
          exact h0.sub (differentiable_const _)
        · let idx : Fin (m₂ + 1) := ⟨j.1 - m₁, by omega⟩
          have heq : (fun w₂ : Fin (m₂ + 1) → Fin 4 → ℂ ↦ seamJoin m₁ m₂ (stateWickDiff m₁ u₁) w₂ j μ) =
              fun w₂ ↦ w₂ idx μ := by
            funext _; unfold seamJoin; rw [dite_eq_right hj1, dite_eq_right hj2]
          change Differentiable ℂ (fun w₂ ↦ seamJoin m₁ m₂ (stateWickDiff m₁ u₁) w₂ j μ)
          rw [heq]
          show Differentiable ℂ ((fun v : Fin 4 → ℂ ↦ v μ) ∘
            (fun w₂ : Fin (m₂ + 1) → Fin 4 → ℂ ↦ w₂ idx))
          exact (differentiable_apply μ).comp (differentiable_apply idx)
    have hFL : DifferentiableOn ℂ
        (fun p₂ : TP (m₂ + 1) ↦
          (innerSL ℂ (tubeStateKernel hC₀ hlaws ho4 hreal m₁ (stateWickDiff m₁ u₁)))
            (tubeStateKernel hC₀ hlaws ho4 hreal m₂ (unwickTP (m₂ + 1) p₂)))
        (tubeNarrow (m₂ + 1) 0) :=
      (innerSL ℂ _).differentiable.comp_differentiableOn
        ((tubeStateKernel_differentiableOn hC₀ hlaws ho4 hreal m₂).comp
          (differentiable_unwickTP (m₂ + 1)).differentiableOn fun _ hp ↦ unwickTP_mem_forwardTube hp)
    have hFR : DifferentiableOn ℂ
        (fun p₂ : TP (m₂ + 1) ↦
          tubeKernel hC₀ hlaws ho4 hreal (m₁ + 1 + m₂)
            (seamJoin m₁ m₂ (stateWickDiff m₁ u₁) (unwickTP (m₂ + 1) p₂)))
        (tubeNarrow (m₂ + 1) 0) :=
      (tubeKernel_differentiableOn hC₀ hlaws ho4 hreal (m₁ + 1 + m₂)).comp
        (hseam2_diff.comp (differentiable_unwickTP (m₂ + 1))).differentiableOn
        fun _ hp₂ ↦ seamJoin_mem_forwardTube hζ₁_eucl (unwickTP_mem_forwardTube hp₂)
    have hpζ₂ : tubeCoord (m₂ + 1) ζ₂ ∈ tubeNarrow (m₂ + 1) 0 :=
      mem_tubeSet_iff_mem_tubeNarrow_zero.mp (tubeCoord_mem_tubeSet_iff.mpr hζ₂)
    have key := eqOn_tubeNarrow hFL hFR (fun t₂ y₂ ht₂ ↦ ?_) hpζ₂
    · rw [unwickTP_tubeCoord, innerSL_apply] at key; exact key
    · let u₂ := statePosCfg 0 t₂ y₂
      have hu₂0 : 0 < u₂ 0 0 := by
        have h0 := stateGapT_statePosCfg 0 t₂ y₂ 0
        have : stateGapT 0 u₂ 0 = u₂ 0 0 - 0 := rfl; linarith [ht₂ 0]
      have hu₂_ord : ∀ i : Fin m₂, 0 < u₂ i.succ 0 - u₂ i.castSucc 0 := by
        intro i; have hi := gapD_statePosCfg 0 t₂ y₂ i; show 0 < gapD u₂ i; linarith [ht₂ i.succ]
      have hpt2 : unwickTP (m₂ + 1) (realPt t₂ y₂) = stateWickDiff m₂ u₂ := by
        rw [← unwickTP_tubeCoord (m₂ + 1) (stateWickDiff m₂ u₂)]; congr 1; rw [tubeCoord_stateWickDiff]; congr 1
        · funext j; refine Fin.cases ?_ (fun i ↦ ?_) j
          · have h0 := stateGapT_statePosCfg 0 t₂ y₂ 0
            have : stateGapT 0 u₂ 0 = u₂ 0 0 - 0 := rfl; show t₂ 0 = u₂ 0 0; linarith
          · have hi := gapD_statePosCfg 0 t₂ y₂ i; show t₂ i.succ = gapD u₂ i; linarith
        · funext j; exact (stateGapY_statePosCfg 0 t₂ y₂ j).symm
      rw [hpt2, innerSL_apply]
      exact hEucl u₁ u₂ hu₁0 hu₁_ord hu₂0 hu₂_ord
  have hGL : DifferentiableOn ℂ
      (fun p₁ : TP (m₁ + 1) ↦
        (innerSL ℂ (tubeStateKernel hC₀ hlaws ho4 hreal m₂ ζ₂))
          (tubeStateKernel hC₀ hlaws ho4 hreal m₁ (unwickTP (m₁ + 1) p₁)))
      (tubeNarrow (m₁ + 1) 0) :=
    (innerSL ℂ _).differentiable.comp_differentiableOn
      ((tubeStateKernel_differentiableOn hC₀ hlaws ho4 hreal m₁).comp
        (differentiable_unwickTP (m₁ + 1)).differentiableOn fun _ hp ↦ unwickTP_mem_forwardTube hp)
  have hGR_w : DifferentiableOn ℂ
      (fun w₁ : Fin (m₁ + 1) → Fin 4 → ℂ ↦
        star (tubeKernel hC₀ hlaws ho4 hreal (m₁ + 1 + m₂) (seamJoin m₁ m₂ w₁ ζ₂)))
      (ForwardTubeSet (m₁ + 1)) := by
    intro w₁ hw₁
    have hseam_mem := seamJoin_mem_forwardTube hw₁ hζ₂
    have hT_at : DifferentiableAt ℂ (tubeKernel hC₀ hlaws ho4 hreal (m₁ + 1 + m₂))
        (seamJoin m₁ m₂ w₁ ζ₂) :=
      (tubeKernel_differentiableOn hC₀ hlaws ho4 hreal (m₁ + 1 + m₂)).differentiableAt
        ((isOpen_forwardTubeSet (m₁ + 1 + m₂)).mem_nhds hseam_mem)
    exact (differentiableAt_star_seamJoin_left m₁ m₂ ζ₂ hT_at).differentiableWithinAt
  have hGR : DifferentiableOn ℂ
      (fun p₁ : TP (m₁ + 1) ↦
        star (tubeKernel hC₀ hlaws ho4 hreal (m₁ + 1 + m₂) (seamJoin m₁ m₂ (unwickTP (m₁ + 1) p₁) ζ₂)))
      (tubeNarrow (m₁ + 1) 0) :=
    hGR_w.comp (differentiable_unwickTP (m₁ + 1)).differentiableOn fun _ hp ↦ unwickTP_mem_forwardTube hp
  have hpζ₁ : tubeCoord (m₁ + 1) ζ₁ ∈ tubeNarrow (m₁ + 1) 0 :=
    mem_tubeSet_iff_mem_tubeNarrow_zero.mp (tubeCoord_mem_tubeSet_iff.mpr hζ₁)
  have keyC := eqOn_tubeNarrow hGL hGR (fun t₁ y₁ ht₁ ↦ ?_) hpζ₁
  · rw [unwickTP_tubeCoord, innerSL_apply] at keyC
    have h := congrArg star keyC
    rw [star_star] at h
    have hconj : star (inner ℂ (tubeStateKernel hC₀ hlaws ho4 hreal m₂ ζ₂)
          (tubeStateKernel hC₀ hlaws ho4 hreal m₁ ζ₁)) =
        inner ℂ (tubeStateKernel hC₀ hlaws ho4 hreal m₁ ζ₁)
          (tubeStateKernel hC₀ hlaws ho4 hreal m₂ ζ₂) := by
      rw [Complex.star_def, inner_conj_symm]
    rwa [hconj] at h
  · let u₁ := statePosCfg 0 t₁ y₁
    have hu₁0 : 0 < u₁ 0 0 := by
      have h0 := stateGapT_statePosCfg 0 t₁ y₁ 0
      have : stateGapT 0 u₁ 0 = u₁ 0 0 - 0 := rfl; linarith [ht₁ 0]
    have hu₁_ord : ∀ i : Fin m₁, 0 < u₁ i.succ 0 - u₁ i.castSucc 0 := by
      intro i; have hi := gapD_statePosCfg 0 t₁ y₁ i; show 0 < gapD u₁ i; linarith [ht₁ i.succ]
    have hpt1 : unwickTP (m₁ + 1) (realPt t₁ y₁) = stateWickDiff m₁ u₁ := by
      rw [← unwickTP_tubeCoord (m₁ + 1) (stateWickDiff m₁ u₁)]; congr 1; rw [tubeCoord_stateWickDiff]; congr 1
      · funext j; refine Fin.cases ?_ (fun i ↦ ?_) j
        · have h0 := stateGapT_statePosCfg 0 t₁ y₁ 0
          have : stateGapT 0 u₁ 0 = u₁ 0 0 - 0 := rfl; show t₁ 0 = u₁ 0 0; linarith
        · have hi := gapD_statePosCfg 0 t₁ y₁ i; show t₁ i.succ = gapD u₁ i; linarith
      · funext j; exact (stateGapY_statePosCfg 0 t₁ y₁ j).symm
    rw [hpt1, innerSL_apply, ← inner_conj_symm, ← Complex.star_def, hStepB u₁ hu₁0 hu₁_ord]

/-! ## Section 2. Polynomial Temperedness of `tubeStateKernel`, Boundary State Map `osWightmanState`, and `BorchersPosDef` (`BP1`–`BP2`) -/

private lemma finset_prod_le_prod_nn' {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    refine mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

private lemma finset_one_le_prod' {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (hf : ∀ i ∈ s, 1 ≤ f i) :
    1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact one_le_mul_of_one_le_of_one_le (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

include ho4 hreal in
/-- **BOUNDED-IMAGINARY-PART POLYNOMIAL TEMPEREDNESS OF `tubeStateKernel` IN `OSHilbertC` NORM:** -/
theorem tubeStateKernel_poly_le (m : ℕ) (R : ℝ) (hR : 0 < R) :
    ∃ (C : ℝ) (M p : ℕ), 0 ≤ C ∧
      ∀ ζ : Fin (m + 1) → Fin 4 → ℂ, ζ ∈ ForwardTubeSet (m + 1) →
        (∀ j : Fin (m + 1), ‖imVec4 (ζ j)‖ ≤ R) →
        ‖tubeStateKernel hC₀ hlaws ho4 hreal m ζ‖ ≤
          C * (∏ j : Fin (m + 1), (1 + ‖ζ j‖) ^ M) *
            (∏ j : Fin (m + 1), (coneGap4D (imVec4 (ζ j))) ^ (-(p : ℤ))) := by
  let B : ℝ := 3 * R + 1
  have hB : 1 ≤ B := by dsimp [B]; linarith
  obtain ⟨C_tube, d_c, d_W, d_g, hCt_nn, htube_bd⟩ := norm_cwTube_poly_le hB 2 (m + 1) (m + 1)
  let p_tot : ℕ := 2 * d_c + d_g + 4 * (m + 1)
  let R₁ : ℝ := max 1 R
  have hR₁_1 : 1 ≤ R₁ := le_max_left 1 R
  let C_tot : ℝ := C_tube * (25 : ℝ) ^ d_c * (4 * C₀ * (625 : ℝ)) ^ (m + 1) *
    (2 : ℝ) ^ d_W * ((2 : ℝ) ^ p_tot * R₁ ^ ((m + 1) * p_tot))
  have hCtot_nn : 0 ≤ C_tot := by dsimp [C_tot]; positivity
  refine ⟨C_tot, d_W, p_tot, hCtot_nn, fun ζ hζ hζ_im ↦ ?_⟩
  let g_min : ℝ := min 1 (Finset.univ.inf' Finset.univ_nonempty
    (fun j : Fin (m + 1) ↦ coneGap4D (imVec4 (ζ j))))
  have hg_min_pos : 0 < g_min := by
    dsimp [g_min]; refine lt_min one_pos ?_
    rw [Finset.lt_inf'_iff]; intro j _; exact coneGap4D_pos (hζ j)
  have hg_min_le1 : g_min ≤ 1 := min_le_left _ _
  have hg_min_le_j : ∀ j : Fin (m + 1), g_min ≤ coneGap4D (imVec4 (ζ j)) := fun j ↦
    (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ j))
  let g : ℝ := g_min / 2
  let s₀ : ℝ := g_min / 4
  let μ : ℝ := s₀ / 2
  have hg0 : 0 < g := half_pos hg_min_pos
  have hg1 : g ≤ 1 := by dsimp [g]; linarith
  have hs₀ : 0 < s₀ := by dsimp [s₀]; positivity
  have hμ : 0 < μ := by dsimp [μ]; positivity
  let W_sup : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun j : Fin (m + 1) ↦ ‖ζ j‖)
  let W : ℝ := 2 * (1 + W_sup)
  have hW_sup_nn : 0 ≤ W_sup :=
    (norm_nonneg (ζ 0)).trans (Finset.le_sup' (fun j : Fin (m + 1) ↦ ‖ζ j‖) (Finset.mem_univ 0))
  have hW1 : 1 ≤ W := by dsimp [W]; linarith
  have hz_s₀ : ∀ j : Fin (m + 1), eucl (fun k : Fin 3 ↦ (ζ j k.succ).im) + 2 * s₀ < (ζ j 0).im := by
    intro j
    have hgap : coneGap4D (imVec4 (ζ j)) = (ζ j 0).im - eucl (fun k : Fin 3 ↦ (ζ j k.succ).im) := by
      unfold coneGap4D eucl imVec4; rw [Fin.sum_univ_three]; rfl
    have hgj := hg_min_le_j j
    dsimp [s₀]; linarith
  rw [tubeStateKernel_eq_Vs0 hC₀ hlaws ho4 hreal hs₀ m hz_s₀]
  let p_pt : TP (m + 1) := shiftGapState s₀ (tubeCoord (m + 1) ζ)
  have hp_mem : p_pt ∈ tubeSet (m + 1) 3 :=
    shiftGapState_mem_tubeSet_of_narrow hs₀.le fun j ↦ by
      show eucl (fun k : Fin 3 ↦ (ζ j k.succ).im) + 2 * s₀ < (-Complex.I * ζ j 0).re
      rw [re_neg_I_mul]; exact hz_s₀ j
  have htend := (Vs0_tendsto hC₀ hlaws ho4 hreal hs₀ m hp_mem).norm
  have hbox_p : ∀ j : Fin (m + 1), ‖p_pt.1 j‖ ≤ W ∧ (p_pt.1 j).re ≤ B ∧
      eucl (fun k : Fin 3 ↦ (p_pt.2 j k).im) + g ≤ (p_pt.1 j).re := by
    intro j
    have hj_sup : ‖ζ j‖ ≤ W_sup :=
      Finset.le_sup' (fun l : Fin (m + 1) ↦ ‖ζ l‖) (Finset.mem_univ j)
    have h2 : ‖ζ j 0‖ ≤ W_sup := (norm_le_pi_norm (ζ j) 0).trans hj_sup
    have hs₀_le : 2 * s₀ ≤ 1 / 2 := by dsimp [s₀]; linarith [hg_min_le1]
    have him0 : (ζ j 0).im ≤ ‖imVec4 (ζ j)‖ :=
      (le_abs_self _).trans (norm_le_pi_norm (imVec4 (ζ j)) 0)
    have hgap : coneGap4D (imVec4 (ζ j)) = (ζ j 0).im - eucl (fun k : Fin 3 ↦ (ζ j k.succ).im) := by
      unfold coneGap4D eucl imVec4; rw [Fin.sum_univ_three]; rfl
    have hgj := hg_min_le_j j
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · refine ⟨?_, ?_, ?_⟩
      · show ‖-Complex.I * ζ 0 0 - ((s₀ : ℝ) : ℂ)‖ ≤ W
        have h1 : ‖-Complex.I * ζ 0 0 - ((s₀ : ℝ) : ℂ)‖ ≤ ‖ζ 0 0‖ + s₀ := by
          calc ‖-Complex.I * ζ 0 0 - ((s₀ : ℝ) : ℂ)‖
              ≤ ‖-Complex.I * ζ 0 0‖ + ‖((s₀ : ℝ) : ℂ)‖ := norm_sub_le _ _
            _ = ‖ζ 0 0‖ + s₀ := by
                rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
                  Real.norm_eq_abs, abs_of_pos hs₀]
        have h20 : ‖ζ 0 0‖ ≤ W_sup := (norm_le_pi_norm (ζ 0) 0).trans
          (Finset.le_sup' (fun l : Fin (m + 1) ↦ ‖ζ l‖) (Finset.mem_univ 0))
        dsimp [W]; linarith
      · show (-Complex.I * ζ 0 0 - ((s₀ : ℝ) : ℂ)).re ≤ B
        rw [Complex.sub_re, re_neg_I_mul, Complex.ofReal_re]
        have him00 : (ζ 0 0).im ≤ ‖imVec4 (ζ 0)‖ :=
          (le_abs_self _).trans (norm_le_pi_norm (imVec4 (ζ 0)) 0)
        dsimp [B]; linarith [hζ_im 0, hs₀]
      · show eucl (fun k : Fin 3 ↦ (ζ 0 k.succ).im) + g ≤
          (-Complex.I * ζ 0 0 - ((s₀ : ℝ) : ℂ)).re
        rw [Complex.sub_re, re_neg_I_mul, Complex.ofReal_re]
        have hgap0 : coneGap4D (imVec4 (ζ 0)) = (ζ 0 0).im - eucl (fun k : Fin 3 ↦ (ζ 0 k.succ).im) := by
          unfold coneGap4D eucl imVec4; rw [Fin.sum_univ_three]; rfl
        have hgj0 := hg_min_le_j 0
        dsimp [g, s₀]; linarith
    · refine ⟨?_, ?_, ?_⟩
      · show ‖-Complex.I * ζ i.succ 0 - ((2 * s₀ : ℝ) : ℂ)‖ ≤ W
        have h1 : ‖-Complex.I * ζ i.succ 0 - ((2 * s₀ : ℝ) : ℂ)‖ ≤ ‖ζ i.succ 0‖ + 2 * s₀ := by
          calc ‖-Complex.I * ζ i.succ 0 - ((2 * s₀ : ℝ) : ℂ)‖
              ≤ ‖-Complex.I * ζ i.succ 0‖ + ‖((2 * s₀ : ℝ) : ℂ)‖ := norm_sub_le _ _
            _ = ‖ζ i.succ 0‖ + 2 * s₀ := by
                rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
                  Real.norm_eq_abs, abs_of_pos (by positivity)]
        have h2i : ‖ζ i.succ 0‖ ≤ W_sup := (norm_le_pi_norm (ζ i.succ) 0).trans
          (Finset.le_sup' (fun l : Fin (m + 1) ↦ ‖ζ l‖) (Finset.mem_univ i.succ))
        dsimp [W]; linarith
      · show (-Complex.I * ζ i.succ 0 - ((2 * s₀ : ℝ) : ℂ)).re ≤ B
        rw [Complex.sub_re, re_neg_I_mul, Complex.ofReal_re]
        have him0i : (ζ i.succ 0).im ≤ ‖imVec4 (ζ i.succ)‖ :=
          (le_abs_self _).trans (norm_le_pi_norm (imVec4 (ζ i.succ)) 0)
        dsimp [B]; linarith [hζ_im i.succ, hs₀]
      · show eucl (fun k : Fin 3 ↦ (ζ i.succ k.succ).im) + g ≤
          (-Complex.I * ζ i.succ 0 - ((2 * s₀ : ℝ) : ℂ)).re
        rw [Complex.sub_re, re_neg_I_mul, Complex.ofReal_re]
        have hgapi : coneGap4D (imVec4 (ζ i.succ)) =
            (ζ i.succ 0).im - eucl (fun k : Fin 3 ↦ (ζ i.succ k.succ).im) := by
          unfold coneGap4D eucl imVec4; rw [Fin.sum_univ_three]; rfl
        have hgji := hg_min_le_j i.succ
        dsimp [g, s₀]; linarith
  let B_Vn : ℝ := C_tube * (25 : ℝ) ^ d_c * (4 * C₀ * (625 : ℝ)) ^ (m + 1) *
    W ^ d_W * (g⁻¹) ^ p_tot
  have hVn_le : ∀ n : ℕ, ‖Vn (hlaws.osHyp hC₀) hs₀ m n p_pt‖ ≤ B_Vn := by
    intro n
    have hH := wordSys_tubeHyp hC₀ hlaws hμ
    have hcone := datum_coneDecay (hlaws.osHyp hC₀) ho4
    have ho_len := stateLetters_ord_sum s₀ hs₀ m n
    have hcw := htube_bd (wordSys (hlaws.osHyp hC₀) μ) hH hcone hg0 hg1 hW1
      (stateLetters s₀ hs₀ m n) p_pt.1 p_pt.2 ho_len hbox_p
    rw [stateLetters_nu_prod C₀ s₀ hs₀ m n] at hcw
    have hginv1 : 1 ≤ g⁻¹ := (one_le_inv₀ hg0).mpr hg1
    have h2μ : (2 * μ)⁻¹ = 2 * g⁻¹ := by
      dsimp [μ, s₀, g]; field_simp [hg_min_pos.ne']; ring
    have hgrowC : growC μ ≤ 25 * (g⁻¹) ^ 2 := by
      unfold growC; rw [h2μ]
      have : 1 + 2 * g⁻¹ ≤ 5 * g⁻¹ := by linarith
      calc (1 + 2 * g⁻¹) ^ 2 ≤ (5 * g⁻¹) ^ 2 := pow_le_pow_left₀ (by positivity) this 2
        _ = 25 * (g⁻¹) ^ 2 := by ring
    have hgrowA : growA C₀ μ ≤ (4 * C₀ * 625) * (g⁻¹) ^ 4 := by
      unfold growA; rw [h2μ]
      have : 1 + 2 * g⁻¹ ≤ 5 * g⁻¹ := by linarith
      calc 4 * C₀ * (1 + 2 * g⁻¹) ^ 4
          ≤ 4 * C₀ * (5 * g⁻¹) ^ 4 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) this 4) (by positivity)
        _ = (4 * C₀ * 625) * (g⁻¹) ^ 4 := by ring
    have hc_pow : (growC μ) ^ d_c ≤ (25 : ℝ) ^ d_c * (g⁻¹) ^ (2 * d_c) := by
      calc (growC μ) ^ d_c ≤ (25 * (g⁻¹) ^ 2) ^ d_c :=
            pow_le_pow_left₀ (by unfold growC; positivity) hgrowC d_c
        _ = (25 : ℝ) ^ d_c * (g⁻¹) ^ (2 * d_c) := by rw [mul_pow, ← pow_mul]
    have hA_pow : (growA C₀ μ) ^ (m + 1) ≤
        (4 * C₀ * 625) ^ (m + 1) * (g⁻¹) ^ (4 * (m + 1)) := by
      calc (growA C₀ μ) ^ (m + 1) ≤ ((4 * C₀ * 625) * (g⁻¹) ^ 4) ^ (m + 1) :=
            pow_le_pow_left₀ (by unfold growA; positivity) hgrowA (m + 1)
        _ = (4 * C₀ * 625) ^ (m + 1) * (g⁻¹) ^ (4 * (m + 1)) := by rw [mul_pow, ← pow_mul]
    refine hcw.trans ?_
    calc C_tube * growC μ ^ d_c * W ^ d_W * (g⁻¹) ^ d_g * growA C₀ μ ^ (m + 1)
        ≤ C_tube * ((25 : ℝ) ^ d_c * (g⁻¹) ^ (2 * d_c)) * W ^ d_W * (g⁻¹) ^ d_g *
            ((4 * C₀ * 625) ^ (m + 1) * (g⁻¹) ^ (4 * (m + 1))) := by
          refine mul_le_mul ?_ hA_pow (by unfold growA; positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hc_pow hCt_nn) (by positivity)) (by positivity)
      _ = B_Vn := by
          dsimp [B_Vn, p_tot]
          rw [pow_add (g⁻¹) (2 * d_c + d_g) (4 * (m + 1)), pow_add (g⁻¹) (2 * d_c) d_g]
          ring
  have hVs0_le : ‖Vs0 hC₀ hlaws ho4 hreal hs₀ m p_pt‖ ≤ B_Vn :=
    le_of_tendsto htend (Eventually.of_forall hVn_le)
  -- Bound `W ^ d_W` by `(2 : ℝ) ^ d_W * ∏ j, (1 + ‖ζ j‖) ^ d_W` and `(g⁻¹) ^ p_tot` by inverse cone-gap product
  obtain ⟨j_max, -, hj_max⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j : Fin (m + 1) ↦ ‖ζ j‖)
  have hW_prod : W ^ d_W ≤ (2 : ℝ) ^ d_W * ∏ j : Fin (m + 1), (1 + ‖ζ j‖) ^ d_W := by
    have h1 : (1 + W_sup) ^ d_W ≤ ∏ j : Fin (m + 1), (1 + ‖ζ j‖) ^ d_W := by
      change (1 + Finset.univ.sup' _ _) ^ d_W ≤ _
      rw [hj_max]
      have hsingle : (1 + ‖ζ j_max‖) ^ d_W =
          ∏ j : Fin (m + 1), if j = j_max then (1 + ‖ζ j‖) ^ d_W else 1 := by simp
      rw [hsingle]
      exact finset_prod_le_prod_nn'
        (fun j _ ↦ by by_cases hj : j = j_max <;> simp [hj] <;> positivity)
        (fun j _ ↦ by
          by_cases hj : j = j_max
          · simp [hj]
          · simp [hj]; exact one_le_pow₀ (by linarith [norm_nonneg (ζ j)]))
    calc W ^ d_W = (2 : ℝ) ^ d_W * (1 + W_sup) ^ d_W := by dsimp [W]; rw [mul_pow]
      _ ≤ (2 : ℝ) ^ d_W * ∏ j : Fin (m + 1), (1 + ‖ζ j‖) ^ d_W :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
  have hgap_le_R : ∀ j : Fin (m + 1), coneGap4D (imVec4 (ζ j)) ≤ R₁ := by
    intro j
    have hgap0 : coneGap4D (imVec4 (ζ j)) ≤ (ζ j 0).im := by
      unfold coneGap4D imVec4; linarith [Real.sqrt_nonneg ((ζ j 1).im ^ 2 + (ζ j 2).im ^ 2 + (ζ j 3).im ^ 2)]
    have him0 : (ζ j 0).im ≤ ‖imVec4 (ζ j)‖ :=
      (le_abs_self _).trans (norm_le_pi_norm (imVec4 (ζ j)) 0)
    exact (hgap0.trans (him0.trans (hζ_im j))).trans (le_max_right 1 R)
  have hg_prod : (g⁻¹) ^ p_tot ≤
      ((2 : ℝ) ^ p_tot * R₁ ^ ((m + 1) * p_tot)) *
        ∏ j : Fin (m + 1), (coneGap4D (imVec4 (ζ j))) ^ (-(p_tot : ℤ)) := by
    have hginv_eq : g⁻¹ = 2 * g_min⁻¹ := by dsimp [g]; field_simp [hg_min_pos.ne']
    rw [hginv_eq, mul_pow]
    suffices hgm : (g_min⁻¹) ^ p_tot ≤
        R₁ ^ ((m + 1) * p_tot) * ∏ j : Fin (m + 1), (coneGap4D (imVec4 (ζ j))) ^ (-(p_tot : ℤ)) by
      calc (2 : ℝ) ^ p_tot * (g_min⁻¹) ^ p_tot
          ≤ (2 : ℝ) ^ p_tot * (R₁ ^ ((m + 1) * p_tot) *
              ∏ j : Fin (m + 1), (coneGap4D (imVec4 (ζ j))) ^ (-(p_tot : ℤ))) :=
            mul_le_mul_of_nonneg_left hgm (by positivity)
        _ = _ := by ring
    have hprod_ge : ∀ j : Fin (m + 1),
        R₁ ^ (-(p_tot : ℤ)) ≤ (coneGap4D (imVec4 (ζ j))) ^ (-(p_tot : ℤ)) := by
      intro j
      have hpos_j := coneGap4D_pos (hζ j)
      rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast]
      exact inv_anti₀ (pow_pos hpos_j p_tot) (pow_le_pow_left₀ hpos_j.le (hgap_le_R j) p_tot)
    by_cases hgm1 : g_min = 1
    · rw [hgm1, inv_one, one_pow]
      have h1 : (1 : ℝ) = R₁ ^ ((m + 1) * p_tot) * ∏ _j : Fin (m + 1), R₁ ^ (-(p_tot : ℤ)) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, zpow_neg, zpow_natCast,
          inv_pow, ← pow_mul, mul_comm p_tot (m + 1), mul_inv_cancel₀ (pow_pos (by positivity) _).ne']
      rw [h1]
      exact mul_le_mul_of_nonneg_left
        (finset_prod_le_prod_nn' (fun _ _ ↦ by positivity) fun j _ ↦ hprod_ge j)
        (by positivity)
    · obtain ⟨j₀, -, hj₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (fun j : Fin (m + 1) ↦ coneGap4D (imVec4 (ζ j)))
      have hgm_eq : g_min = coneGap4D (imVec4 (ζ j₀)) := by
        dsimp [g_min]
        rcases min_cases 1 (Finset.univ.inf' Finset.univ_nonempty (fun j ↦ coneGap4D (imVec4 (ζ j)))) with hL | hR
        · exact absurd hL.1 hgm1
        · exact hR.1.trans hj₀
      rw [hgm_eq]
      have hR1_pos : 0 < R₁ := lt_of_lt_of_le one_pos hR₁_1
      have hsplit_j0 : ((coneGap4D (imVec4 (ζ j₀)))⁻¹) ^ p_tot ≤
          ∏ j : Fin (m + 1), (coneGap4D (imVec4 (ζ j))) ^ (-(p_tot : ℤ)) * R₁ ^ p_tot := by
        have hfac : ∀ j : Fin (m + 1), j ≠ j₀ →
            1 ≤ (coneGap4D (imVec4 (ζ j))) ^ (-(p_tot : ℤ)) * R₁ ^ p_tot := by
          intro j _
          have hge := hprod_ge j
          calc (1 : ℝ) = R₁ ^ (-(p_tot : ℤ)) * R₁ ^ p_tot := by
                rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_pos hR1_pos p_tot).ne']
            _ ≤ (coneGap4D (imVec4 (ζ j))) ^ (-(p_tot : ℤ)) * R₁ ^ p_tot :=
                mul_le_mul_of_nonneg_right hge (by positivity)
        have hcg_pos : 0 < coneGap4D (imVec4 (ζ j₀)) := coneGap4D_pos (hζ j₀)
        have hbase : ((coneGap4D (imVec4 (ζ j₀)))⁻¹) ^ p_tot ≤
            (coneGap4D (imVec4 (ζ j₀))) ^ (-(p_tot : ℤ)) * R₁ ^ p_tot := by
          rw [zpow_neg, zpow_natCast, ← inv_pow]
          exact le_mul_of_one_le_right (pow_nonneg (inv_nonneg.mpr hcg_pos.le) p_tot)
            (one_le_pow₀ hR₁_1)
        have hsingle : ((coneGap4D (imVec4 (ζ j₀)))⁻¹) ^ p_tot =
            ∏ j : Fin (m + 1), if j = j₀ then ((coneGap4D (imVec4 (ζ j₀)))⁻¹) ^ p_tot else 1 := by
          simp
        rw [hsingle]
        exact finset_prod_le_prod_nn'
          (fun j _ ↦ by
            by_cases hj : j = j₀
            · simp only [hj, ↓reduceIte]; exact pow_nonneg (inv_nonneg.mpr hcg_pos.le) p_tot
            · simp [hj])
          (fun j _ ↦ by
            by_cases hj : j = j₀
            · subst hj; simp only [↓reduceIte]; exact hbase
            · simp only [hj, ↓reduceIte]; exact hfac j hj)
      refine hsplit_j0.trans (le_of_eq ?_)
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, ← pow_mul, mul_comm p_tot (m + 1), mul_comm]
  refine hVs0_le.trans ?_
  calc B_Vn
      = (C_tube * (25 : ℝ) ^ d_c * (4 * C₀ * (625 : ℝ)) ^ (m + 1)) * W ^ d_W * (g⁻¹) ^ p_tot := by
          dsimp [B_Vn]
    _ ≤ (C_tube * (25 : ℝ) ^ d_c * (4 * C₀ * (625 : ℝ)) ^ (m + 1)) *
          ((2 : ℝ) ^ d_W * ∏ j : Fin (m + 1), (1 + ‖ζ j‖) ^ d_W) *
          (((2 : ℝ) ^ p_tot * R₁ ^ ((m + 1) * p_tot)) *
            ∏ j : Fin (m + 1), (coneGap4D (imVec4 (ζ j))) ^ (-(p_tot : ℤ))) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hW_prod (by positivity)) hg_prod
          (by positivity) (by positivity)
    _ = C_tot * (∏ j : Fin (m + 1), (1 + ‖ζ j‖) ^ d_W) *
          (∏ j : Fin (m + 1), (coneGap4D (imVec4 (ζ j))) ^ (-(p_tot : ℤ))) := by
        dsimp [C_tot]; ring

/-- Minkowski state-tube difference tuple `(x_0 + i ε η, (x_1 - x_0) + i ε η, …, (x_m - x_{m-1}) + i ε η)`. -/
def stateTubeDiff (m : ℕ) (η : Spacetime4) (ε : ℝ) (x : SpacetimeN (m + 1)) :
    Fin (m + 1) → Fin 4 → ℂ :=
  Fin.cases (fun μ ↦ ((x 0 μ : ℝ) : ℂ) + Complex.I * ((ε * η μ : ℝ) : ℂ))
    (minkowskiTubeDiff m η ε x)

lemma imVec4_stateTubeDiff (m : ℕ) (η : Spacetime4) (ε : ℝ) (x : SpacetimeN (m + 1))
    (j : Fin (m + 1)) :
    imVec4 (stateTubeDiff m η ε x j) = ε • η := by
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · funext μ; simp [imVec4, stateTubeDiff]
  · funext μ; simp [imVec4, stateTubeDiff, minkowskiTubeDiff]

lemma stateTubeDiff_mem_forwardTube {m : ℕ} {η : Spacetime4} (hη : η ∈ ForwardCone4D)
    {ε : ℝ} (hε : 0 < ε) (x : SpacetimeN (m + 1)) :
    stateTubeDiff m η ε x ∈ ForwardTubeSet (m + 1) := by
  intro j
  rw [imVec4_stateTubeDiff]
  refine ⟨mul_pos hε hη.1, ?_⟩
  have hsq : minkowskiSq4 (ε • η) = ε ^ 2 * minkowskiSq4 η := by
    unfold minkowskiSq4; dsimp; ring
  rw [hsq]; exact mul_pos (sq_pos_of_pos hε) hη.2

/-- Ramp shift vector `k ↦ (k + 1) • v` on `SpacetimeN (m + 1)` shifting all `m + 1` slots of
    `stateTubeDiff` uniformly by `+ s • v`. -/
def stateRampShiftVec (m : ℕ) (v : Spacetime4) : SpacetimeN (m + 1) :=
  fun k ↦ ((k.1 + 1 : ℝ)) • v

/-- Directional derivative along `stateRampShiftVec m v` on `SchwartzMap (SpacetimeN (m + 1)) ℂ`. -/
def stateRampDerivCLM (m : ℕ) (v : Spacetime4) :
    SchwartzMap (SpacetimeN (m + 1)) ℂ →L[ℂ] SchwartzMap (SpacetimeN (m + 1)) ℂ :=
  (SchwartzMap.evalCLM ℂ (SpacetimeN (m + 1)) ℂ (stateRampShiftVec m v)).comp
    (SchwartzMap.fderivCLM ℂ (SpacetimeN (m + 1)) ℂ)

@[simp]
lemma stateRampDerivCLM_apply (m : ℕ) (v : Spacetime4)
    (F : SchwartzMap (SpacetimeN (m + 1)) ℂ) (x : SpacetimeN (m + 1)) :
    stateRampDerivCLM m v F x = fderiv ℝ F x (stateRampShiftVec m v) := rfl

/-- `OSHilbertC`-valued regularized state integral `Ψ_ε(m + 1, F)`. -/
def stateTubePairing (m : ℕ) (η : Spacetime4) (ε : ℝ)
    (F : SchwartzMap (SpacetimeN (m + 1)) ℂ) :
    OSHilbertC (osDataOfOffDiag (hlaws.osHyp hC₀)) :=
  ∫ x : SpacetimeN (m + 1), F x • tubeStateKernel hC₀ hlaws ho4 hreal m (stateTubeDiff m η ε x)

private lemma pow_zpow_neg_cancel' {s : ℝ} (hs : s ≠ 0) (k : ℕ) :
    s ^ k * s ^ (-(k : ℤ)) = 1 := by
  rw [← zpow_natCast s k, ← zpow_add₀ hs, add_neg_cancel, zpow_zero]

private lemma coneGap4D_smul_nonneg {c : ℝ} (hc : 0 ≤ c) (y : Spacetime4) :
    coneGap4D (c • y) = c * coneGap4D y := by
  unfold coneGap4D
  have hsq : (c * y 1) ^ 2 + (c * y 2) ^ 2 + (c * y 3) ^ 2 =
      c ^ 2 * ((y 1) ^ 2 + (y 2) ^ 2 + (y 3) ^ 2) := by ring
  change c * y 0 - Real.sqrt ((c * y 1) ^ 2 + (c * y 2) ^ 2 + (c * y 3) ^ 2) = _
  rw [hsq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]; ring

private lemma integrable_one_add_norm_spN' (n : ℕ) :
    Integrable (fun x : SpacetimeN n ↦ (1 + ‖x‖) ^ (-((4 * n + 1 : ℕ) : ℝ)))
      (volume : Measure (SpacetimeN n)) := by
  refine integrable_one_add_norm ?_
  have hfr : Module.finrank ℝ (SpacetimeN n) = 4 * n := by
    simp [SpacetimeN, Spacetime4, Module.finrank_pi_fintype]; ring
  rw [hfr]; push_cast; linarith

private lemma schwartz_one_add_pow_mul_le' {n : ℕ} (k : ℕ)
    (F : SchwartzMap (SpacetimeN n) ℂ) (x : SpacetimeN n) :
    (1 + ‖x‖) ^ k * ‖F x‖ ≤
      (2 : ℝ) ^ k * (Finset.Iic ((k, 0) : ℕ × ℕ)).sup
        (schwartzSeminormFamily ℂ (SpacetimeN n) ℂ) F := by
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (k, 0))
    (k := k) (n := 0) le_rfl le_rfl F x
  rwa [norm_iteratedFDeriv_zero] at h

private lemma continuous_sup_schwartz_seminorm' {n : ℕ} (s : Finset (ℕ × ℕ)) :
    Continuous (⇑(s.sup (schwartzSeminormFamily ℂ (SpacetimeN n) ℂ))) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sup_empty, Seminorm.coe_bot]; exact continuous_const
  | @insert a s _ ih =>
    have heq : ⇑((insert a s).sup (schwartzSeminormFamily ℂ (SpacetimeN n) ℂ)) =
        fun F ↦ max (schwartzSeminormFamily ℂ (SpacetimeN n) ℂ a F)
          (s.sup (schwartzSeminormFamily ℂ (SpacetimeN n) ℂ) F) := by
      funext F; simp [Finset.sup_insert]
    rw [heq]
    exact ((schwartz_withSeminorms ℂ (SpacetimeN n) ℂ).continuous_seminorm a).max ih

private lemma one_add_norm_stateTubeDiff_le {m : ℕ} {η : Spacetime4} {ε R : ℝ}
    (hR : 0 ≤ R) (hε : 0 ≤ ε) (hεR : ε * ‖η‖ ≤ R)
    (x : SpacetimeN (m + 1)) (j : Fin (m + 1)) :
    1 + ‖stateTubeDiff m η ε x j‖ ≤ (2 + R) * (1 + ‖x‖) := by
  have hle : ‖stateTubeDiff m η ε x j‖ ≤ 2 * ‖x‖ + R := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro μ
    have hημ : |ε * η μ| ≤ R := by
      rw [abs_mul, abs_of_nonneg hε]
      exact (mul_le_mul_of_nonneg_left (norm_le_pi_norm η μ) hε).trans hεR
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · dsimp [stateTubeDiff]
      have hx0 : |x 0 μ| ≤ ‖x‖ := (norm_le_pi_norm (x 0) μ).trans (norm_le_pi_norm x 0)
      calc ‖((x 0 μ : ℝ) : ℂ) + Complex.I * ((ε * η μ : ℝ) : ℂ)‖
          ≤ ‖((x 0 μ : ℝ) : ℂ)‖ + ‖Complex.I * ((ε * η μ : ℝ) : ℂ)‖ := norm_add_le _ _
        _ = |x 0 μ| + |ε * η μ| := by
            rw [Complex.norm_real, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ 2 * ‖x‖ + R := by linarith [norm_nonneg x]
    · dsimp [stateTubeDiff, minkowskiTubeDiff]
      have hx1 : |x i.succ μ| ≤ ‖x‖ := (norm_le_pi_norm (x i.succ) μ).trans (norm_le_pi_norm x i.succ)
      have hx2 : |x i.castSucc μ| ≤ ‖x‖ := (norm_le_pi_norm (x i.castSucc) μ).trans (norm_le_pi_norm x i.castSucc)
      calc ‖((x i.succ μ - x i.castSucc μ : ℝ) : ℂ) + Complex.I * ((ε * η μ : ℝ) : ℂ)‖
          ≤ ‖((x i.succ μ - x i.castSucc μ : ℝ) : ℂ)‖ + ‖Complex.I * ((ε * η μ : ℝ) : ℂ)‖ := norm_add_le _ _
        _ = |x i.succ μ - x i.castSucc μ| + |ε * η μ| := by
            rw [Complex.norm_real, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ 2 * ‖x‖ + R := by linarith [abs_sub (x i.succ μ) (x i.castSucc μ)]
  nlinarith [norm_nonneg x]

include ho4 hreal in
private lemma integrable_and_norm_stateTubePairing_le (m : ℕ)
    {R C : ℝ} {M p : ℕ} (hR : 0 < R) (hC : 0 ≤ C)
    (hB : ∀ ζ ∈ ForwardTubeSet (m + 1), (∀ j : Fin (m + 1), ‖imVec4 (ζ j)‖ ≤ R) →
      ‖tubeStateKernel hC₀ hlaws ho4 hreal m ζ‖ ≤
        C * (∏ j : Fin (m + 1), (1 + ‖ζ j‖) ^ M) *
          (∏ j : Fin (m + 1), (coneGap4D (imVec4 (ζ j))) ^ (-(p : ℤ))))
    {η : Spacetime4} (hη : η ∈ ForwardCone4D)
    {ε : ℝ} (hε0 : 0 < ε) (hεR : ε * ‖η‖ ≤ R)
    (F : SchwartzMap (SpacetimeN (m + 1)) ℂ) :
    let deg : ℕ := 4 * (m + 1) + 1
    let N_sem : ℕ := deg + (m + 1) * M
    let I_deg : ℝ := ∫ x : SpacetimeN (m + 1), (1 + ‖x‖) ^ (-(deg : ℝ))
    Integrable (fun x : SpacetimeN (m + 1) ↦
      F x • tubeStateKernel hC₀ hlaws ho4 hreal m (stateTubeDiff m η ε x)) volume ∧
    ‖stateTubePairing hC₀ hlaws ho4 hreal m η ε F‖ ≤
      (C * (2 + R) ^ ((m + 1) * M) * (coneGap4D η) ^ (-((m + 1) * p : ℤ)) * (2 : ℝ) ^ N_sem * I_deg) *
        ε ^ (-((m + 1) * p : ℤ)) *
        (Finset.Iic ((N_sem, 0) : ℕ × ℕ)).sup
          (schwartzSeminormFamily ℂ (SpacetimeN (m + 1)) ℂ) F := by
  intro deg N_sem I_deg
  have hgap_pos : 0 < coneGap4D η := coneGap4D_pos hη
  let P_gap : ℝ := (coneGap4D η) ^ (-((m + 1) * p : ℤ)) * ε ^ (-((m + 1) * p : ℤ))
  have hP_nn : 0 ≤ P_gap := by dsimp [P_gap]; positivity
  let S_sem := (Finset.Iic ((N_sem, 0) : ℕ × ℕ)).sup
    (schwartzSeminormFamily ℂ (SpacetimeN (m + 1)) ℂ) F
  let coef : ℝ := C * (2 + R) ^ ((m + 1) * M) * P_gap * (2 : ℝ) ^ N_sem * S_sem
  have hmap : Continuous (stateTubeDiff m η ε) := by
    refine continuous_pi fun j ↦ continuous_pi fun μ ↦ ?_
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · unfold stateTubeDiff; simp only [Fin.cases_zero]; fun_prop
    · unfold stateTubeDiff minkowskiTubeDiff; simp only [Fin.cases_succ]; fun_prop
  have hcont : Continuous (fun x : SpacetimeN (m + 1) ↦
      F x • tubeStateKernel hC₀ hlaws ho4 hreal m (stateTubeDiff m η ε x)) :=
    F.continuous.smul ((tubeStateKernel_differentiableOn hC₀ hlaws ho4 hreal m).continuousOn.comp_continuous
      hmap fun x ↦ stateTubeDiff_mem_forwardTube hη hε0 x)
  have hpt : ∀ x : SpacetimeN (m + 1),
      ‖F x • tubeStateKernel hC₀ hlaws ho4 hreal m (stateTubeDiff m η ε x)‖ ≤
        coef * (1 + ‖x‖) ^ (-(deg : ℝ)) := by
    intro x
    rw [norm_smul]
    have hmem := stateTubeDiff_mem_forwardTube hη hε0 x
    have him_le : ∀ j : Fin (m + 1), ‖imVec4 (stateTubeDiff m η ε x j)‖ ≤ R := fun j ↦ by
      rw [imVec4_stateTubeDiff, norm_smul, Real.norm_eq_abs, abs_of_pos hε0]; exact hεR
    have h0 := hB _ hmem him_le
    have hpg : (∏ j : Fin (m + 1), (coneGap4D (imVec4 (stateTubeDiff m η ε x j))) ^ (-(p : ℤ))) = P_gap := by
      simp_rw [imVec4_stateTubeDiff, coneGap4D_smul_nonneg hε0.le]
      rw [mul_comm ε (coneGap4D η), mul_zpow, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        mul_pow, ← zpow_natCast ((coneGap4D η) ^ _), ← zpow_natCast (ε ^ _), ← zpow_mul, ← zpow_mul]
      dsimp [P_gap]; congr 1 <;> congr 1 <;> ring
    rw [hpg] at h0
    have hpn : (∏ j : Fin (m + 1), (1 + ‖stateTubeDiff m η ε x j‖) ^ M) ≤
        (2 + R) ^ ((m + 1) * M) * (1 + ‖x‖) ^ ((m + 1) * M) := by
      calc (∏ j : Fin (m + 1), (1 + ‖stateTubeDiff m η ε x j‖) ^ M)
          ≤ ∏ _j : Fin (m + 1), ((2 + R) * (1 + ‖x‖)) ^ M :=
            finset_prod_le_prod_nn' (fun _ _ ↦ by positivity) fun j _ ↦
              pow_le_pow_left₀ (by positivity) (one_add_norm_stateTubeDiff_le hR.le hε0.le hεR x j) M
        _ = (2 + R) ^ ((m + 1) * M) * (1 + ‖x‖) ^ ((m + 1) * M) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm M (m + 1), mul_pow]
    have hV_le : ‖tubeStateKernel hC₀ hlaws ho4 hreal m (stateTubeDiff m η ε x)‖ ≤
        C * (2 + R) ^ ((m + 1) * M) * P_gap * (1 + ‖x‖) ^ ((m + 1) * M) := by
      calc ‖tubeStateKernel hC₀ hlaws ho4 hreal m (stateTubeDiff m η ε x)‖
          ≤ C * ((2 + R) ^ ((m + 1) * M) * (1 + ‖x‖) ^ ((m + 1) * M)) * P_gap :=
            h0.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpn hC) hP_nn)
        _ = _ := by ring
    have hSF := schwartz_one_add_pow_mul_le' N_sem F x
    have h1x : 0 < 1 + ‖x‖ := by positivity
    have hF_le : ‖F x‖ * (1 + ‖x‖) ^ ((m + 1) * M) ≤
        ((2 : ℝ) ^ N_sem * S_sem) * (1 + ‖x‖) ^ (-(deg : ℝ)) := by
      rw [Real.rpow_neg h1x.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (pow_pos h1x deg)]
      have heq : ‖F x‖ * (1 + ‖x‖) ^ ((m + 1) * M) * (1 + ‖x‖) ^ deg =
          (1 + ‖x‖) ^ N_sem * ‖F x‖ := by dsimp [N_sem]; rw [pow_add]; ring
      rw [heq]; exact hSF
    calc ‖F x‖ * ‖tubeStateKernel hC₀ hlaws ho4 hreal m (stateTubeDiff m η ε x)‖
        ≤ ‖F x‖ * (C * (2 + R) ^ ((m + 1) * M) * P_gap * (1 + ‖x‖) ^ ((m + 1) * M)) :=
          mul_le_mul_of_nonneg_left hV_le (norm_nonneg _)
      _ = (C * (2 + R) ^ ((m + 1) * M) * P_gap) * (‖F x‖ * (1 + ‖x‖) ^ ((m + 1) * M)) := by ring
      _ ≤ (C * (2 + R) ^ ((m + 1) * M) * P_gap) * (((2 : ℝ) ^ N_sem * S_sem) * (1 + ‖x‖) ^ (-(deg : ℝ))) :=
          mul_le_mul_of_nonneg_left hF_le (by positivity)
      _ = coef * (1 + ‖x‖) ^ (-(deg : ℝ)) := by dsimp [coef]; ring
  have hdom : Integrable (fun x : SpacetimeN (m + 1) ↦ coef * (1 + ‖x‖) ^ (-(deg : ℝ))) volume :=
    (integrable_one_add_norm_spN' (m + 1)).const_mul coef
  have hint : Integrable (fun x : SpacetimeN (m + 1) ↦
      F x • tubeStateKernel hC₀ hlaws ho4 hreal m (stateTubeDiff m η ε x)) volume :=
    hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall hpt)
  refine ⟨hint, ?_⟩
  calc ‖stateTubePairing hC₀ hlaws ho4 hreal m η ε F‖
      ≤ ∫ x : SpacetimeN (m + 1), coef * (1 + ‖x‖) ^ (-(deg : ℝ)) :=
        norm_integral_le_of_norm_le hdom (Eventually.of_forall hpt)
    _ = coef * I_deg := integral_const_mul coef _
    _ = _ := by dsimp [coef, P_gap, S_sem]; ring

private lemma ode_taylor_at_one_vec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (f : ℕ → ℝ → E)
    (hf_deriv : ∀ (r : ℕ) {t : ℝ}, 0 < t → t < 3 / 2 →
      HasDerivAt (f r) ((-Complex.I) • f (r + 1) t) t)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (K : ℕ) :
    f 0 ε =
      (∑ r ∈ Finset.range (K + 1),
        ((Complex.I ^ r / (Nat.factorial r : ℂ)) * ((1 - ε : ℝ) : ℂ) ^ r) • f r 1) +
      (Complex.I ^ (K + 1) / (Nat.factorial K : ℂ)) •
        ∫ s in ε..1, ((s - ε : ℝ) : ℂ) ^ K • f (K + 1) s := by
  have hf_cont : ∀ r : ℕ, ContinuousOn (f r) (Set.Icc ε 1) := fun r t ht ↦
    (hf_deriv r (lt_of_lt_of_le hε0 ht.1) (by linarith [ht.2])).continuousAt.continuousWithinAt
  induction K with
  | zero =>
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, one_mul, one_smul, pow_one, zero_add]
    have hd : ∀ s ∈ Set.uIcc ε 1, HasDerivAt (f 0) ((-Complex.I) • f 1 s) s := by
      intro s hs; rw [Set.uIcc_of_le hε1] at hs
      exact hf_deriv 0 (lt_of_lt_of_le hε0 hs.1) (by linarith [hs.2])
    have hint : IntervalIntegrable (fun s ↦ (-Complex.I) • f 1 s) volume ε 1 :=
      (continuousOn_const.smul (hf_cont 1)).intervalIntegrable_of_Icc hε1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
    rw [intervalIntegral.integral_smul] at hftc
    calc f 0 ε = f 0 1 - (f 0 1 - f 0 ε) := by abel
      _ = f 0 1 - ((-Complex.I) • ∫ s in ε..1, f 1 s) := by rw [hftc]
      _ = f 0 1 + Complex.I • ∫ s in ε..1, f 1 s := by rw [neg_smul, sub_neg_eq_add]
  | succ K ih =>
    let Φ : ℝ → E := fun s ↦
      (((s - ε : ℝ) : ℂ) ^ (K + 1) / ((K + 1 : ℕ) : ℂ)) • f (K + 1) s
    let Φ' : ℝ → E := fun s ↦
      ((s - ε : ℝ) : ℂ) ^ K • f (K + 1) s +
        ((((s - ε : ℝ) : ℂ) ^ (K + 1) / ((K + 1 : ℕ) : ℂ)) * (-Complex.I)) • f (K + 2) s
    have hK1_ne : ((K + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero K)
    have hdΦ : ∀ s ∈ Set.uIcc ε 1, HasDerivAt Φ (Φ' s) s := by
      intro s hs; rw [Set.uIcc_of_le hε1] at hs
      have h1 : HasDerivAt (fun t : ℝ ↦ ((t - ε : ℝ) : ℂ)) 1 s := by
        simpa [Function.comp_def] using (Complex.ofRealCLM.hasDerivAt (x := s - ε)).scomp s
          ((hasDerivAt_id' s).sub_const ε)
      have h2 : HasDerivAt (fun t : ℝ ↦ ((t - ε : ℝ) : ℂ) ^ (K + 1) / ((K + 1 : ℕ) : ℂ))
          (((s - ε : ℝ) : ℂ) ^ K) s := by
        have hp := (h1.pow (K + 1)).div_const ((K + 1 : ℕ) : ℂ)
        have hsimp : (((K + 1 : ℕ) : ℂ) * ((s - ε : ℝ) : ℂ) ^ K * 1) / ((K + 1 : ℕ) : ℂ) =
            ((s - ε : ℝ) : ℂ) ^ K := by field_simp [hK1_ne]
        rwa [Nat.add_sub_cancel, hsimp] at hp
      have hprod := h2.smul (hf_deriv (K + 1) (lt_of_lt_of_le hε0 hs.1) (by linarith [hs.2]))
      have hderiv_eq :
          (((s - ε : ℝ) : ℂ) ^ (K + 1) / ((K + 1 : ℕ) : ℂ)) • (-Complex.I • f (K + 2) s) +
            ((s - ε : ℝ) : ℂ) ^ K • f (K + 1) s = Φ' s := by
        dsimp only [Φ']
        rw [smul_smul, add_comm]
      exact hderiv_eq ▸ hprod
    have hint1 : IntervalIntegrable (fun s : ℝ ↦ ((s - ε : ℝ) : ℂ) ^ K • f (K + 1) s) volume ε 1 :=
      ((Continuous.continuousOn (by fun_prop)).smul (hf_cont (K + 1))).intervalIntegrable_of_Icc hε1
    have hint2 : IntervalIntegrable (fun s : ℝ ↦
        ((((s - ε : ℝ) : ℂ) ^ (K + 1) / ((K + 1 : ℕ) : ℂ)) * (-Complex.I)) • f (K + 2) s) volume ε 1 :=
      ((Continuous.continuousOn (by fun_prop)).smul (hf_cont (K + 2))).intervalIntegrable_of_Icc hε1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hdΦ (hint1.add hint2)
    dsimp only [Φ'] at hftc
    rw [intervalIntegral.integral_add hint1 hint2] at hftc
    have hΦε : Φ ε = 0 := by simp [Φ, zero_pow (Nat.succ_ne_zero K)]
    rw [hΦε, sub_zero] at hftc
    have hpull2 : (∫ s in ε..1, ((((s - ε : ℝ) : ℂ) ^ (K + 1) / ((K + 1 : ℕ) : ℂ)) * (-Complex.I)) • f (K + 2) s) =
        (-Complex.I / ((K + 1 : ℕ) : ℂ)) • ∫ s in ε..1, ((s - ε : ℝ) : ℂ) ^ (K + 1) • f (K + 2) s := by
      rw [← intervalIntegral.integral_smul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [smul_smul]; congr 1; ring
    rw [hpull2] at hftc
    have hfac_succ : (Nat.factorial (K + 1) : ℂ) = ((K + 1 : ℕ) : ℂ) * (Nat.factorial K : ℂ) := by
      rw [Nat.factorial_succ]; push_cast; rfl
    have hfac_ne : (Nat.factorial K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos K).ne'
    dsimp only [Φ] at hftc
    have hsub_int : (∫ s in ε..1, ((s - ε : ℝ) : ℂ) ^ K • f (K + 1) s) =
        (((1 - ε : ℝ) : ℂ) ^ (K + 1) / ((K + 1 : ℕ) : ℂ)) • f (K + 1) 1 -
        (-Complex.I / ((K + 1 : ℕ) : ℂ)) • ∫ s in ε..1, ((s - ε : ℝ) : ℂ) ^ (K + 1) • f (K + 2) s :=
      eq_sub_of_add_eq hftc
    have hc1 : (Complex.I ^ (K + 1) / (Nat.factorial K : ℂ)) *
        (((1 - ε : ℝ) : ℂ) ^ (K + 1) / ((K + 1 : ℕ) : ℂ)) =
        (Complex.I ^ (K + 1) / (Nat.factorial (K + 1) : ℂ)) * ((1 - ε : ℝ) : ℂ) ^ (K + 1) := by
      rw [hfac_succ]; field_simp [hK1_ne, hfac_ne]
    have hc2 : (Complex.I ^ (K + 1) / (Nat.factorial K : ℂ)) * (-Complex.I / ((K + 1 : ℕ) : ℂ)) =
        -(Complex.I ^ (K + 2) / (Nat.factorial (K + 1) : ℂ)) := by
      rw [hfac_succ, pow_succ Complex.I (K + 1)]; field_simp [hK1_ne, hfac_ne]
    rw [ih, hsub_int, smul_sub, smul_smul, smul_smul, hc1, hc2, neg_smul, sub_neg_eq_add,
      ← add_assoc]
    congr 1
    exact (Finset.sum_range_succ _ (K + 1)).symm

include ho4 hreal in
/-- Banach-space ramp ODE: `d/dt stateTubePairing m η t F = -I • stateTubePairing m η ε (stateRampDerivCLM m η F)`. -/
private lemma hasDerivAt_stateTubePairing_boundedIm (m : ℕ)
    {R C : ℝ} {M p : ℕ} (hR : 0 < R) (hC : 0 ≤ C)
    (hB : ∀ ζ ∈ ForwardTubeSet (m + 1), (∀ j : Fin (m + 1), ‖imVec4 (ζ j)‖ ≤ R) →
      ‖tubeStateKernel hC₀ hlaws ho4 hreal m ζ‖ ≤
        C * (∏ j : Fin (m + 1), (1 + ‖ζ j‖) ^ M) *
          (∏ j : Fin (m + 1), (coneGap4D (imVec4 (ζ j))) ^ (-(p : ℤ))))
    {η : Spacetime4} (hη : η ∈ ForwardCone4D)
    {ε : ℝ} (hε0 : 0 < ε) (hεR : ε * ‖η‖ + 1 ≤ R)
    (F : SchwartzMap (SpacetimeN (m + 1)) ℂ) :
    HasDerivAt (fun t : ℝ ↦ stateTubePairing hC₀ hlaws ho4 hreal m η t F)
      ((-Complex.I) • stateTubePairing hC₀ hlaws ho4 hreal m η ε (stateRampDerivCLM m η F)) ε := by
  let V := tubeStateKernel hC₀ hlaws ho4 hreal m
  have hVh := tubeStateKernel_differentiableOn hC₀ hlaws ho4 hreal m
  have hgap_pos : 0 < coneGap4D η := coneGap4D_pos hη
  -- Complexify the `t - ε` perturbation into `z ∈ ℂ` around `0`:
  -- `slice x z j μ := stateTubeDiff m η ε x j μ + z * η μ`
  let slice (x : SpacetimeN (m + 1)) (z : ℂ) : Fin (m + 1) → Fin 4 → ℂ :=
    fun j μ ↦ stateTubeDiff m η ε x j μ + z * (η μ : ℂ)
  let ρ : ℝ := min (1 / (2 * (1 + ‖η‖))) (ε * coneGap4D η / (4 * (1 + 4 * ‖η‖)))
  have hρ_pos : 0 < ρ := by dsimp [ρ]; positivity
  have hslice_mem_and_im : ∀ (x : SpacetimeN (m + 1)) {z : ℂ}, ‖z‖ ≤ 2 * ρ →
      slice x z ∈ ForwardTubeSet (m + 1) ∧
      (∀ j : Fin (m + 1), ‖imVec4 (slice x z j)‖ ≤ R) ∧
      (∀ j : Fin (m + 1), ε * coneGap4D η / 2 ≤ coneGap4D (imVec4 (slice x z j))) := by
    intro x z hz
    have hz_η : ‖z‖ * ‖η‖ ≤ 1 := by
      have hle1 : ρ ≤ 1 / (2 * (1 + ‖η‖)) := min_le_left _ _
      have hpos : 0 < 2 * (1 + ‖η‖) := by positivity
      have h1 : 2 * ρ * (1 + ‖η‖) ≤ 1 := by
        calc 2 * ρ * (1 + ‖η‖) ≤ 2 * (1 / (2 * (1 + ‖η‖))) * (1 + ‖η‖) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle1 zero_le_two) (by positivity)
          _ = 1 := by field_simp [hpos.ne']
      nlinarith [norm_nonneg z, norm_nonneg η]
    have hz_gap : 4 * ‖z‖ * ‖η‖ ≤ ε * coneGap4D η / 2 := by
      have hle2 : ρ ≤ ε * coneGap4D η / (4 * (1 + 4 * ‖η‖)) := min_le_right _ _
      have hpos : 0 < 4 * (1 + 4 * ‖η‖) := by positivity
      have h2 : 2 * ρ * (4 * ‖η‖) ≤ ε * coneGap4D η / 2 := by
        have hnum : 2 * (ε * coneGap4D η / (4 * (1 + 4 * ‖η‖))) * (4 * ‖η‖) ≤ ε * coneGap4D η / 2 := by
          have hrew : 2 * (ε * coneGap4D η / (4 * (1 + 4 * ‖η‖))) * (4 * ‖η‖) =
              (2 * (ε * coneGap4D η) * (4 * ‖η‖)) / (4 * (1 + 4 * ‖η‖)) := by ring
          rw [hrew, div_le_div_iff₀ hpos two_pos]
          nlinarith [norm_nonneg η, mul_pos hε0 hgap_pos]
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle2 zero_le_two) (by positivity)).trans hnum
      nlinarith [norm_nonneg z, norm_nonneg η]
    have him_eq : ∀ j : Fin (m + 1), imVec4 (slice x z j) = (ε + z.im) • η := by
      intro j; funext μ
      have h0 := congrFun (imVec4_stateTubeDiff m η ε x j) μ
      dsimp [slice, imVec4] at h0 ⊢
      simp [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, h0]
      ring
    have hεz_pos : ε / 2 ≤ ε + z.im := by
      have him_abs : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
      have hle2 : ρ ≤ ε * coneGap4D η / (4 * (1 + 4 * ‖η‖)) := min_le_right _ _
      -- Note `coneGap4D η ≤ η 0 ≤ ‖η‖`, so if `η ≠ 0`, `|z.im| * 4 * ‖η‖ ≤ ε * coneGap4D η / 2 ≤ ε * ‖η‖ / 2`!
      have hη_pos : 0 < ‖η‖ := norm_pos_iff.mpr fun h0 ↦ by
        have := hη.1; rw [h0] at this; exact lt_irrefl 0 this
      have hcg_le : coneGap4D η ≤ ‖η‖ := by
        have h1 : coneGap4D η ≤ η 0 := by
          unfold coneGap4D; linarith [Real.sqrt_nonneg (η 1 ^ 2 + η 2 ^ 2 + η 3 ^ 2)]
        exact h1.trans ((le_abs_self _).trans (norm_le_pi_norm η 0))
      have hzim_η : 4 * |z.im| * ‖η‖ ≤ ε * ‖η‖ / 2 := by
        calc 4 * |z.im| * ‖η‖ ≤ 4 * ‖z‖ * ‖η‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left him_abs (by norm_num)) hη_pos.le
          _ ≤ ε * coneGap4D η / 2 := hz_gap
          _ ≤ ε * ‖η‖ / 2 := by nlinarith
      have hzim_le : |z.im| ≤ ε / 8 := by
        nlinarith
      linarith [(abs_le.mp hzim_le).1]
    have hεz_gt : 0 < ε + z.im := by linarith
    refine ⟨?_, ?_, ?_⟩
    · intro j; rw [him_eq j]
      refine ⟨mul_pos hεz_gt hη.1, ?_⟩
      have hsq : minkowskiSq4 ((ε + z.im) • η) = (ε + z.im) ^ 2 * minkowskiSq4 η := by
        unfold minkowskiSq4; dsimp; ring
      rw [hsq]; exact mul_pos (sq_pos_of_pos hεz_gt) hη.2
    · intro j; rw [him_eq j, norm_smul, Real.norm_eq_abs, abs_of_pos hεz_gt]
      have him_abs : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
      have hz_im_η : z.im * ‖η‖ ≤ 1 := by
        nlinarith [(abs_le.mp him_abs).2, norm_nonneg η, hz_η]
      linarith
    · intro j; rw [him_eq j, coneGap4D_smul_nonneg hεz_gt.le]
      nlinarith
  have hd_slice : ∀ (x : SpacetimeN (m + 1)) (z : ℂ), ‖z‖ < 2 * ρ →
      DifferentiableAt ℂ (fun w : ℂ ↦ V (slice x w)) z := by
    intro x z hz
    have hdiff_sl : Differentiable ℂ (slice x) :=
      differentiable_pi.mpr fun j ↦ differentiable_pi.mpr fun μ ↦
        (differentiable_const _).add (differentiable_id.mul_const _)
    exact (hVh.differentiableAt
      ((isOpen_forwardTubeSet (m + 1)).mem_nhds (hslice_mem_and_im x hz.le).1)).comp z
      (hdiff_sl z)
  -- Cauchy bound on `‖deriv (fun w ↦ V (slice x w)) z‖` for `‖z‖ ≤ ρ` via `norm_fderiv_le_of_bounded_ball`
  let deg : ℕ := 4 * (m + 1) + 1
  let N_sem : ℕ := deg + (m + 1) * M
  let P_gap2 : ℝ := ((ε * coneGap4D η / 2)) ^ (-((m + 1) * p : ℤ))
  have hPg2_nn : 0 ≤ P_gap2 := by dsimp [P_gap2]; positivity
  let C_sl : ℝ := C * (3 + R) ^ ((m + 1) * M) * P_gap2
  have hCsl_nn : 0 ≤ C_sl := by dsimp [C_sl]; positivity
  have hnorm_V_slice : ∀ (x : SpacetimeN (m + 1)) {w : ℂ}, ‖w‖ ≤ 2 * ρ →
      ‖V (slice x w)‖ ≤ C_sl * (1 + ‖x‖) ^ ((m + 1) * M) := by
    intro x w hw
    obtain ⟨hmem, himR, hgap_lo⟩ := hslice_mem_and_im x hw
    have h0 := hB _ hmem himR
    have hpg : (∏ j : Fin (m + 1), (coneGap4D (imVec4 (slice x w j))) ^ (-(p : ℤ))) ≤ P_gap2 := by
      have hfac : ∀ j : Fin (m + 1),
          (coneGap4D (imVec4 (slice x w j))) ^ (-(p : ℤ)) ≤ (ε * coneGap4D η / 2) ^ (-(p : ℤ)) := by
        intro j
        rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast]
        exact inv_anti₀ (pow_pos (by positivity) p) (pow_le_pow_left₀ (by positivity) (hgap_lo j) p)
      calc (∏ j : Fin (m + 1), (coneGap4D (imVec4 (slice x w j))) ^ (-(p : ℤ)))
          ≤ ∏ _j : Fin (m + 1), (ε * coneGap4D η / 2) ^ (-(p : ℤ)) :=
            finset_prod_le_prod_nn'
              (fun j _ ↦ by have := coneGap4D_pos (hmem j); positivity)
              (fun j _ ↦ hfac j)
        _ = P_gap2 := by
            dsimp [P_gap2]
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← zpow_natCast, ← zpow_mul]
            congr 1; push_cast; ring
    have hw_η : ‖w‖ * ‖η‖ ≤ 1 := by
      have hle1 : ρ ≤ 1 / (2 * (1 + ‖η‖)) := min_le_left _ _
      have hpos : 0 < 2 * (1 + ‖η‖) := by positivity
      have h1 : 2 * ρ * (1 + ‖η‖) ≤ 1 := by
        calc 2 * ρ * (1 + ‖η‖) ≤ 2 * (1 / (2 * (1 + ‖η‖))) * (1 + ‖η‖) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle1 zero_le_two) (by positivity)
          _ = 1 := by field_simp [hpos.ne']
      nlinarith [norm_nonneg w, norm_nonneg η]
    have hpn : (∏ j : Fin (m + 1), (1 + ‖slice x w j‖) ^ M) ≤
        (3 + R) ^ ((m + 1) * M) * (1 + ‖x‖) ^ ((m + 1) * M) := by
      have hj_le : ∀ j : Fin (m + 1), 1 + ‖slice x w j‖ ≤ (3 + R) * (1 + ‖x‖) := by
        intro j
        have h1 : ‖slice x w j‖ ≤ ‖stateTubeDiff m η ε x j‖ + ‖w‖ * ‖η‖ := by
          rw [pi_norm_le_iff_of_nonneg (add_nonneg (norm_nonneg _) (by positivity))]
          intro μ
          dsimp [slice]
          calc ‖stateTubeDiff m η ε x j μ + w * (η μ : ℂ)‖
              ≤ ‖stateTubeDiff m η ε x j μ‖ + ‖w * (η μ : ℂ)‖ := norm_add_le _ _
            _ = ‖stateTubeDiff m η ε x j μ‖ + ‖w‖ * |η μ| := by
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            _ ≤ ‖stateTubeDiff m η ε x j‖ + ‖w‖ * ‖η‖ :=
                add_le_add (norm_le_pi_norm _ μ)
                  (mul_le_mul_of_nonneg_left (norm_le_pi_norm η μ) (norm_nonneg w))
        have h2 := one_add_norm_stateTubeDiff_le hR.le hε0.le (by linarith) x j
        nlinarith [norm_nonneg x]
      calc (∏ j : Fin (m + 1), (1 + ‖slice x w j‖) ^ M)
          ≤ ∏ _j : Fin (m + 1), ((3 + R) * (1 + ‖x‖)) ^ M :=
            finset_prod_le_prod_nn' (fun _ _ ↦ by positivity) fun j _ ↦
              pow_le_pow_left₀ (by positivity) (hj_le j) M
        _ = (3 + R) ^ ((m + 1) * M) * (1 + ‖x‖) ^ ((m + 1) * M) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul,
              mul_comm M (m + 1), mul_pow]
    calc ‖V (slice x w)‖
        ≤ C * ((3 + R) ^ ((m + 1) * M) * (1 + ‖x‖) ^ ((m + 1) * M)) * P_gap2 :=
          h0.trans (mul_le_mul hpn hpg (Finset.prod_nonneg fun j _ ↦ by
            have := coneGap4D_pos (hmem j); positivity) (by positivity) |> fun h ↦ by
              calc C * (∏ j, (1 + ‖slice x w j‖) ^ M) * (∏ j, (coneGap4D (imVec4 (slice x w j))) ^ (-(p : ℤ)))
                  = C * ((∏ j, (1 + ‖slice x w j‖) ^ M) * (∏ j, (coneGap4D (imVec4 (slice x w j))) ^ (-(p : ℤ)))) :=
                    mul_assoc _ _ _
                _ ≤ C * (((3 + R) ^ ((m + 1) * M) * (1 + ‖x‖) ^ ((m + 1) * M)) * P_gap2) :=
                    mul_le_mul_of_nonneg_left h hC
                _ = _ := (mul_assoc _ _ _).symm)
      _ = C_sl * (1 + ‖x‖) ^ ((m + 1) * M) := by dsimp [C_sl]; ring
  have hderiv_le : ∀ (x : SpacetimeN (m + 1)) {z : ℂ}, ‖z‖ ≤ ρ →
      ‖deriv (fun w : ℂ ↦ V (slice x w)) z‖ ≤ (2 * C_sl / ρ) * (1 + ‖x‖) ^ ((m + 1) * M) := by
    intro x z hz
    have hball_sub : ∀ w ∈ ball z ρ, ‖w‖ ≤ 2 * ρ := fun w hw ↦ by
      rw [mem_ball, dist_eq_norm] at hw
      have htri : ‖w‖ ≤ ‖z‖ + ‖w - z‖ := by simpa [add_sub_cancel] using norm_add_le z (w - z)
      linarith
    have hd_ball : DifferentiableOn ℂ (fun w : ℂ ↦ V (slice x w)) (ball z ρ) := fun w hw ↦ by
      rw [mem_ball, dist_eq_norm] at hw
      have htri : ‖w‖ < 2 * ρ := by
        have := norm_add_le z (w - z); rw [add_sub_cancel] at this; linarith
      exact (hd_slice x w htri).differentiableWithinAt
    have hfderiv := norm_fderiv_le_of_bounded_ball hρ_pos hd_ball
      (fun w hw ↦ hnorm_V_slice x (hball_sub w hw))
    have hnorm_eq : ‖deriv (fun w : ℂ ↦ V (slice x w)) z‖ ≤
        ‖fderiv ℂ (fun w : ℂ ↦ V (slice x w)) z‖ := by
      have hztri : ‖z‖ < 2 * ρ := by linarith
      rw [((hd_slice x z hztri).hasFDerivAt.hasDerivAt).deriv]
      simpa using ContinuousLinearMap.le_opNorm (fderiv ℂ (fun w : ℂ ↦ V (slice x w)) z) (1 : ℂ)
    refine hnorm_eq.trans (hfderiv.trans (le_of_eq ?_))
    ring
  -- Reduce to checking `<φ, ...>` for every `φ ∈ OSHilbertC` via Riesz / `innerSL`!
  -- Wait: `hasDerivAt_integral_of_dominated_loc_of_deriv_le` works directly for Banach spaces!
  let S_F : ℝ := (2 : ℝ) ^ N_sem * (Finset.Iic ((N_sem, 0) : ℕ × ℕ)).sup
    (schwartzSeminormFamily ℂ (SpacetimeN (m + 1)) ℂ) F
  let bound_x : SpacetimeN (m + 1) → ℝ := fun x ↦
    ((2 * C_sl / ρ) * S_F) * (1 + ‖x‖) ^ (-(deg : ℝ))
  have hbx_int : Integrable bound_x volume := (integrable_one_add_norm_spN' (m + 1)).const_mul _
  -- Measurability of `x ↦ F x • deriv (fun w ↦ V (slice x w)) 0` via difference quotients!
  have hmeas_d0 : AEStronglyMeasurable
      (fun x : SpacetimeN (m + 1) ↦ F x • deriv (fun w : ℂ ↦ V (slice x w)) 0) volume := by
    let seq : ℕ → ℝ := fun k ↦ ρ / ((k : ℝ) + 2)
    have hseq_pos : ∀ k, 0 < seq k := fun k ↦ div_pos hρ_pos (by positivity)
    have hseq_lt : ∀ k, seq k < ρ := fun k ↦ by
      dsimp [seq]; rw [div_lt_iff₀ (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have hseq_tend : Tendsto (fun k ↦ ((seq k : ℝ) : ℂ)) atTop (𝓝[≠] (0 : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun k ↦ Complex.ofReal_ne_zero.mpr (hseq_pos k).ne'⟩
      simpa [Function.comp_def, seq] using (Complex.continuous_ofReal.tendsto 0).comp
        (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))))
    have hcont_k : ∀ k : ℕ, Continuous (fun x : SpacetimeN (m + 1) ↦
        F x • (((seq k : ℝ) : ℂ)⁻¹ • (V (slice x (seq k)) - V (slice x 0)))) := by
      intro k
      have hmap1 : Continuous (fun x : SpacetimeN (m + 1) ↦ slice x (seq k)) := by
        refine continuous_pi fun j ↦ continuous_pi fun μ ↦ ?_
        refine Fin.cases ?_ (fun i ↦ ?_) j
        · dsimp [slice, stateTubeDiff]; fun_prop
        · dsimp [slice, stateTubeDiff, minkowskiTubeDiff]; fun_prop
      have hmap0 : Continuous (fun x : SpacetimeN (m + 1) ↦ slice x 0) := by
        refine continuous_pi fun j ↦ continuous_pi fun μ ↦ ?_
        refine Fin.cases ?_ (fun i ↦ ?_) j
        · dsimp [slice, stateTubeDiff]; fun_prop
        · dsimp [slice, stateTubeDiff, minkowskiTubeDiff]; fun_prop
      have hw_le : ‖((seq k : ℝ) : ℂ)‖ ≤ 2 * ρ := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hseq_pos k)]
        linarith [hseq_lt k]
      have hc1 := hVh.continuousOn.comp_continuous hmap1 fun x ↦ (hslice_mem_and_im x hw_le).1
      have hc0 := hVh.continuousOn.comp_continuous hmap0 fun x ↦
        (hslice_mem_and_im x (by simp [hρ_pos.le])).1
      exact F.continuous.smul ((continuous_const (y := (((seq k : ℝ) : ℂ))⁻¹)).smul (hc1.sub hc0))
    refine aestronglyMeasurable_of_tendsto_ae atTop (fun k ↦ (hcont_k k).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    have hd0 := (hd_slice x 0 (by simp [hρ_pos])).hasDerivAt
    have hsl := (hasDerivAt_iff_tendsto_slope.mp hd0).comp hseq_tend
    refine (hsl.const_smul (F x)).congr fun k ↦ ?_
    dsimp [slope, Function.comp_apply, vsub_eq_sub]
    rw [sub_zero]
  -- 1. Imaginary slice `s ↦ ∫ F x • V (slice x (I * s))` at `s = 0` (`t = ε + s`)
  have h1_im : HasDerivAt (fun s : ℝ ↦ ∫ x : SpacetimeN (m + 1), F x • V (slice x (Complex.I * (s : ℂ))))
      (Complex.I • ∫ x : SpacetimeN (m + 1), F x • deriv (fun w : ℂ ↦ V (slice x w)) 0) 0 := by
    let F_im : ℝ → SpacetimeN (m + 1) → OSHilbertC (osDataOfOffDiag (hlaws.osHyp hC₀)) :=
      fun s x ↦ F x • V (slice x (Complex.I * (s : ℂ)))
    let F_im' : ℝ → SpacetimeN (m + 1) → OSHilbertC (osDataOfOffDiag (hlaws.osHyp hC₀)) :=
      fun s x ↦ F x • (Complex.I • deriv (fun w : ℂ ↦ V (slice x w)) (Complex.I * (s : ℂ)))
    have hball : ball (0 : ℝ) ρ ∈ 𝓝 (0 : ℝ) := ball_mem_nhds 0 hρ_pos
    have hraw : HasDerivAt (fun s : ℝ ↦ ∫ x : SpacetimeN (m + 1), F_im s x)
        (∫ x : SpacetimeN (m + 1), F_im' 0 x) 0 := by
      refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F := F_im) (F' := F_im') (bound := bound_x) hball ?_ ?_ ?_ ?_ hbx_int ?_).2
      · filter_upwards [hball] with s hs
        rw [mem_ball, Real.dist_eq, sub_zero] at hs
        have hw : ‖Complex.I * (s : ℂ)‖ ≤ 2 * ρ := by
          rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]; linarith
        have hmap : Continuous (fun x : SpacetimeN (m + 1) ↦ slice x (Complex.I * (s : ℂ))) := by
          refine continuous_pi fun j ↦ continuous_pi fun μ ↦ ?_
          refine Fin.cases ?_ (fun i ↦ ?_) j
          · dsimp [slice, stateTubeDiff]; fun_prop
          · dsimp [slice, stateTubeDiff, minkowskiTubeDiff]; fun_prop
        exact (F.continuous.smul (hVh.continuousOn.comp_continuous hmap fun x ↦
          (hslice_mem_and_im x hw).1)).aestronglyMeasurable
      · have heq0 : F_im 0 = fun x ↦ F x • V (stateTubeDiff m η ε x) := by
          funext x; dsimp [F_im]; congr 2; funext j μ; dsimp [slice]; simp
        rw [heq0]
        exact (integrable_and_norm_stateTubePairing_le hC₀ hlaws ho4 hreal m hR hC hB hη hε0 (by linarith) F).1
      · have heq0 : F_im' 0 = fun x ↦ Complex.I • (F x • deriv (fun w : ℂ ↦ V (slice x w)) 0) := by
          funext x; dsimp [F_im']; simp only [Complex.ofReal_zero, mul_zero, smul_comm Complex.I]
        rw [heq0]
        exact hmeas_d0.const_smul Complex.I
      · refine Eventually.of_forall fun x s hs ↦ ?_
        rw [mem_ball, Real.dist_eq, sub_zero] at hs
        have hw : ‖Complex.I * (s : ℂ)‖ ≤ ρ := by
          rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]; exact hs.le
        dsimp [F_im', bound_x]
        rw [norm_smul, norm_smul, Complex.norm_I, one_mul]
        have hd := hderiv_le x hw
        have hSF := schwartz_one_add_pow_mul_le' N_sem F x
        have h1x : 0 < 1 + ‖x‖ := by positivity
        have hF_le : ‖F x‖ * (1 + ‖x‖) ^ ((m + 1) * M) ≤ S_F * (1 + ‖x‖) ^ (-(deg : ℝ)) := by
          rw [Real.rpow_neg h1x.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (pow_pos h1x deg)]
          have heq : ‖F x‖ * (1 + ‖x‖) ^ ((m + 1) * M) * (1 + ‖x‖) ^ deg =
              (1 + ‖x‖) ^ N_sem * ‖F x‖ := by dsimp [N_sem]; rw [pow_add]; ring
          rw [heq]; exact hSF
        calc ‖F x‖ * ‖deriv (fun w : ℂ ↦ V (slice x w)) (Complex.I * (s : ℂ))‖
            ≤ ‖F x‖ * ((2 * C_sl / ρ) * (1 + ‖x‖) ^ ((m + 1) * M)) :=
              mul_le_mul_of_nonneg_left hd (norm_nonneg _)
          _ = (2 * C_sl / ρ) * (‖F x‖ * (1 + ‖x‖) ^ ((m + 1) * M)) := by ring
          _ ≤ (2 * C_sl / ρ) * (S_F * (1 + ‖x‖) ^ (-(deg : ℝ))) :=
              mul_le_mul_of_nonneg_left hF_le (by positivity)
          _ = ((2 * C_sl / ρ) * S_F) * (1 + ‖x‖) ^ (-(deg : ℝ)) := by ring
      · refine Eventually.of_forall fun x s hs ↦ ?_
        rw [mem_ball, Real.dist_eq, sub_zero] at hs
        have hw : ‖Complex.I * (s : ℂ)‖ < 2 * ρ := by
          rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]; linarith
        have hd1 := (hd_slice x (Complex.I * (s : ℂ)) hw).hasDerivAt
        have hlin : HasDerivAt (fun u : ℝ ↦ Complex.I * (u : ℂ)) Complex.I s := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul Complex.I
        have hcomp := hd1.scomp s hlin
        exact hcomp.const_smul (F x)
    have hpull : (∫ x : SpacetimeN (m + 1), F_im' 0 x) =
        Complex.I • ∫ x : SpacetimeN (m + 1), F x • deriv (fun w : ℂ ↦ V (slice x w)) 0 := by
      have heq0 : F_im' 0 = fun x ↦ Complex.I • (F x • deriv (fun w : ℂ ↦ V (slice x w)) 0) := by
        funext x; dsimp [F_im']; simp only [Complex.ofReal_zero, mul_zero, smul_comm Complex.I]
      rw [heq0, integral_smul]
    rwa [hpull] at hraw
  -- 2A. Real slice `s ↦ ∫ F x • V (slice x s)` at `s = 0`
  have h2A : HasDerivAt (fun s : ℝ ↦ ∫ x : SpacetimeN (m + 1), F x • V (slice x (s : ℂ)))
      (∫ x : SpacetimeN (m + 1), F x • deriv (fun w : ℂ ↦ V (slice x w)) 0) 0 := by
    let F_re : ℝ → SpacetimeN (m + 1) → OSHilbertC (osDataOfOffDiag (hlaws.osHyp hC₀)) :=
      fun s x ↦ F x • V (slice x (s : ℂ))
    let F_re' : ℝ → SpacetimeN (m + 1) → OSHilbertC (osDataOfOffDiag (hlaws.osHyp hC₀)) :=
      fun s x ↦ F x • deriv (fun w : ℂ ↦ V (slice x w)) (s : ℂ)
    have hball : ball (0 : ℝ) ρ ∈ 𝓝 (0 : ℝ) := ball_mem_nhds 0 hρ_pos
    have hraw : HasDerivAt (fun s : ℝ ↦ ∫ x : SpacetimeN (m + 1), F_re s x)
        (∫ x : SpacetimeN (m + 1), F_re' 0 x) 0 := by
      refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F := F_re) (F' := F_re') (bound := bound_x) hball ?_ ?_ ?_ ?_ hbx_int ?_).2
      · filter_upwards [hball] with s hs
        rw [mem_ball, Real.dist_eq, sub_zero] at hs
        have hw : ‖(s : ℂ)‖ ≤ 2 * ρ := by rw [Complex.norm_real, Real.norm_eq_abs]; linarith
        have hmap : Continuous (fun x : SpacetimeN (m + 1) ↦ slice x (s : ℂ)) := by
          refine continuous_pi fun j ↦ continuous_pi fun μ ↦ ?_
          refine Fin.cases ?_ (fun i ↦ ?_) j
          · dsimp [slice, stateTubeDiff]; fun_prop
          · dsimp [slice, stateTubeDiff, minkowskiTubeDiff]; fun_prop
        exact (F.continuous.smul (hVh.continuousOn.comp_continuous hmap fun x ↦
          (hslice_mem_and_im x hw).1)).aestronglyMeasurable
      · have heq0 : F_re 0 = fun x ↦ F x • V (stateTubeDiff m η ε x) := by
          funext x; dsimp [F_re]; congr 2; funext j μ; dsimp [slice]; simp
        rw [heq0]
        exact (integrable_and_norm_stateTubePairing_le hC₀ hlaws ho4 hreal m hR hC hB hη hε0 (by linarith) F).1
      · simpa [F_re'] using hmeas_d0
      · refine Eventually.of_forall fun x s hs ↦ ?_
        rw [mem_ball, Real.dist_eq, sub_zero] at hs
        have hw : ‖(s : ℂ)‖ ≤ ρ := by rw [Complex.norm_real, Real.norm_eq_abs]; exact hs.le
        dsimp [F_re', bound_x]; rw [norm_smul]
        have hd := hderiv_le x hw
        have hSF := schwartz_one_add_pow_mul_le' N_sem F x
        have h1x : 0 < 1 + ‖x‖ := by positivity
        have hF_le : ‖F x‖ * (1 + ‖x‖) ^ ((m + 1) * M) ≤ S_F * (1 + ‖x‖) ^ (-(deg : ℝ)) := by
          rw [Real.rpow_neg h1x.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (pow_pos h1x deg)]
          have heq : ‖F x‖ * (1 + ‖x‖) ^ ((m + 1) * M) * (1 + ‖x‖) ^ deg =
              (1 + ‖x‖) ^ N_sem * ‖F x‖ := by dsimp [N_sem]; rw [pow_add]; ring
          rw [heq]; exact hSF
        calc ‖F x‖ * ‖deriv (fun w : ℂ ↦ V (slice x w)) (s : ℂ)‖
            ≤ ‖F x‖ * ((2 * C_sl / ρ) * (1 + ‖x‖) ^ ((m + 1) * M)) :=
              mul_le_mul_of_nonneg_left hd (norm_nonneg _)
          _ = (2 * C_sl / ρ) * (‖F x‖ * (1 + ‖x‖) ^ ((m + 1) * M)) := by ring
          _ ≤ (2 * C_sl / ρ) * (S_F * (1 + ‖x‖) ^ (-(deg : ℝ))) :=
              mul_le_mul_of_nonneg_left hF_le (by positivity)
          _ = ((2 * C_sl / ρ) * S_F) * (1 + ‖x‖) ^ (-(deg : ℝ)) := by ring
      · refine Eventually.of_forall fun x s hs ↦ ?_
        rw [mem_ball, Real.dist_eq, sub_zero] at hs
        have hw : ‖(s : ℂ)‖ < 2 * ρ := by rw [Complex.norm_real, Real.norm_eq_abs]; linarith
        have hd1 := (hd_slice x (s : ℂ) hw).hasDerivAt
        have hcomp := hd1.scomp s (Complex.ofRealCLM.hasDerivAt (x := s))
        simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_smul] at hcomp
        exact hcomp.const_smul (F x)
    simpa [F_re'] using hraw
  -- 2B. Change of variables `y = x + s • stateRampShiftVec m η`
  let v_shift := stateRampShiftVec m η
  have hchg : (fun s : ℝ ↦ ∫ x : SpacetimeN (m + 1), F x • V (slice x (s : ℂ))) =
      fun s : ℝ ↦ ∫ y : SpacetimeN (m + 1), F (y - s • v_shift) • V (stateTubeDiff m η ε y) := by
    funext s
    have hc := integral_add_right_eq_self (μ := (volume : Measure (SpacetimeN (m + 1))))
      (fun y : SpacetimeN (m + 1) ↦ F (y - s • v_shift) • V (stateTubeDiff m η ε y)) (s • v_shift)
    rw [← hc]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [add_sub_cancel_right]
    congr 2; funext j μ
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · dsimp [slice, stateTubeDiff, v_shift, stateRampShiftVec]; push_cast; ring
    · dsimp [slice, stateTubeDiff, minkowskiTubeDiff, v_shift, stateRampShiftVec]
      push_cast; ring
  let DF := stateRampDerivCLM m η F
  let S_DF : ℝ := (2 : ℝ) ^ N_sem * (Finset.Iic ((N_sem, 0) : ℕ × ℕ)).sup
    (schwartzSeminormFamily ℂ (SpacetimeN (m + 1)) ℂ) DF
  let P_gap0 : ℝ := (coneGap4D η) ^ (-((m + 1) * p : ℤ)) * ε ^ (-((m + 1) * p : ℤ))
  have hPg0_nn : 0 ≤ P_gap0 := by dsimp [P_gap0]; positivity
  let C_T : ℝ := C * (2 + R) ^ ((m + 1) * M) * P_gap0
  let R_v : ℝ := 1 + ‖v_shift‖
  let bound_y : SpacetimeN (m + 1) → ℝ := fun y ↦
    (C_T * R_v ^ N_sem * S_DF) * (1 + ‖y‖) ^ (-(deg : ℝ))
  have hby_int : Integrable bound_y volume := (integrable_one_add_norm_spN' (m + 1)).const_mul _
  have h2B : HasDerivAt
      (fun s : ℝ ↦ ∫ y : SpacetimeN (m + 1), F (y - s • v_shift) • V (stateTubeDiff m η ε y))
      (-(stateTubePairing hC₀ hlaws ho4 hreal m η ε DF)) 0 := by
    let F_y : ℝ → SpacetimeN (m + 1) → OSHilbertC (osDataOfOffDiag (hlaws.osHyp hC₀)) :=
      fun s y ↦ F (y - s • v_shift) • V (stateTubeDiff m η ε y)
    let F_y' : ℝ → SpacetimeN (m + 1) → OSHilbertC (osDataOfOffDiag (hlaws.osHyp hC₀)) :=
      fun s y ↦ -(DF (y - s • v_shift)) • V (stateTubeDiff m η ε y)
    have hball1 : ball (0 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := ball_mem_nhds 0 one_pos
    have hmap : Continuous (stateTubeDiff m η ε) := by
      refine continuous_pi fun j ↦ continuous_pi fun μ ↦ ?_
      refine Fin.cases ?_ (fun i ↦ ?_) j
      · unfold stateTubeDiff; simp only [Fin.cases_zero]; fun_prop
      · unfold stateTubeDiff minkowskiTubeDiff; simp only [Fin.cases_succ]; fun_prop
    have hV_y_cont : Continuous (fun y : SpacetimeN (m + 1) ↦ V (stateTubeDiff m η ε y)) :=
      hVh.continuousOn.comp_continuous hmap fun y ↦ stateTubeDiff_mem_forwardTube hη hε0 y
    have hraw : HasDerivAt (fun s : ℝ ↦ ∫ y : SpacetimeN (m + 1), F_y s y)
        (∫ y : SpacetimeN (m + 1), F_y' 0 y) 0 := by
      refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F := F_y) (F' := F_y') (bound := bound_y) hball1 ?_ ?_ ?_ ?_ hby_int ?_).2
      · refine Eventually.of_forall fun s ↦
          ((F.continuous.comp (continuous_id.sub continuous_const)).smul hV_y_cont).aestronglyMeasurable
      · have h0 : F_y 0 = fun y ↦ F y • V (stateTubeDiff m η ε y) := by funext y; simp [F_y]
        rw [h0]
        exact (integrable_and_norm_stateTubePairing_le hC₀ hlaws ho4 hreal m hR hC hB hη hε0 (by linarith) F).1
      · exact (((DF.continuous.comp (continuous_id.sub continuous_const)).neg).smul hV_y_cont).aestronglyMeasurable
      · refine Eventually.of_forall fun y s hs ↦ ?_
        rw [mem_ball, Real.dist_eq, sub_zero] at hs
        have hmem := stateTubeDiff_mem_forwardTube hη hε0 y
        have him_le : ∀ j : Fin (m + 1), ‖imVec4 (stateTubeDiff m η ε y j)‖ ≤ R := fun j ↦ by
          rw [imVec4_stateTubeDiff, norm_smul, Real.norm_eq_abs, abs_of_pos hε0]; linarith
        have h0 := hB _ hmem him_le
        have hpg : (∏ j : Fin (m + 1), (coneGap4D (imVec4 (stateTubeDiff m η ε y j))) ^ (-(p : ℤ))) = P_gap0 := by
          simp_rw [imVec4_stateTubeDiff, coneGap4D_smul_nonneg hε0.le]
          rw [mul_comm ε (coneGap4D η), mul_zpow, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            mul_pow, ← zpow_natCast ((coneGap4D η) ^ _), ← zpow_natCast (ε ^ _), ← zpow_mul, ← zpow_mul]
          dsimp [P_gap0]; congr 1 <;> congr 1 <;> ring
        rw [hpg] at h0
        have hpn : (∏ j : Fin (m + 1), (1 + ‖stateTubeDiff m η ε y j‖) ^ M) ≤
            (2 + R) ^ ((m + 1) * M) * (1 + ‖y‖) ^ ((m + 1) * M) := by
          calc (∏ j : Fin (m + 1), (1 + ‖stateTubeDiff m η ε y j‖) ^ M)
              ≤ ∏ _j : Fin (m + 1), ((2 + R) * (1 + ‖y‖)) ^ M :=
                finset_prod_le_prod_nn' (fun _ _ ↦ by positivity) fun j _ ↦
                  pow_le_pow_left₀ (by positivity)
                    (one_add_norm_stateTubeDiff_le hR.le hε0.le (by linarith) y j) M
            _ = _ := by
                rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul,
                  mul_comm M (m + 1), mul_pow]
        have hV_le : ‖V (stateTubeDiff m η ε y)‖ ≤ C_T * (1 + ‖y‖) ^ ((m + 1) * M) := by
          calc ‖V (stateTubeDiff m η ε y)‖
              ≤ C * ((2 + R) ^ ((m + 1) * M) * (1 + ‖y‖) ^ ((m + 1) * M)) * P_gap0 :=
                h0.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpn hC) hPg0_nn)
            _ = C_T * (1 + ‖y‖) ^ ((m + 1) * M) := by dsimp [C_T]; ring
        have hnorm_sh : 1 + ‖y‖ ≤ R_v * (1 + ‖y - s • v_shift‖) := by
          have htri : ‖y‖ ≤ ‖y - s • v_shift‖ + ‖s • v_shift‖ := by
            simpa [sub_add_cancel] using norm_add_le (y - s • v_shift) (s • v_shift)
          have hs_le : ‖s • v_shift‖ ≤ ‖v_shift‖ := by
            rw [norm_smul, Real.norm_eq_abs]; exact mul_le_of_le_one_left (norm_nonneg _) hs.le
          dsimp [R_v]; nlinarith [norm_nonneg (y - s • v_shift), norm_nonneg v_shift]
        have hDF_bd : (1 + ‖y‖) ^ N_sem * ‖DF (y - s • v_shift)‖ ≤ R_v ^ N_sem * S_DF := by
          have h1 := schwartz_one_add_pow_mul_le' N_sem DF (y - s • v_shift)
          have hpow : (1 + ‖y‖) ^ N_sem ≤ R_v ^ N_sem * (1 + ‖y - s • v_shift‖) ^ N_sem := by
            rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hnorm_sh N_sem
          calc (1 + ‖y‖) ^ N_sem * ‖DF (y - s • v_shift)‖
              ≤ (R_v ^ N_sem * (1 + ‖y - s • v_shift‖) ^ N_sem) * ‖DF (y - s • v_shift)‖ :=
                mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
            _ = R_v ^ N_sem * ((1 + ‖y - s • v_shift‖) ^ N_sem * ‖DF (y - s • v_shift)‖) := by ring
            _ ≤ R_v ^ N_sem * S_DF := mul_le_mul_of_nonneg_left h1 (by positivity)
        have h1y : 0 < 1 + ‖y‖ := by positivity
        have hDF_le : ‖DF (y - s • v_shift)‖ * (1 + ‖y‖) ^ ((m + 1) * M) ≤
            (R_v ^ N_sem * S_DF) * (1 + ‖y‖) ^ (-(deg : ℝ)) := by
          rw [Real.rpow_neg h1y.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (pow_pos h1y deg)]
          have heq : ‖DF (y - s • v_shift)‖ * (1 + ‖y‖) ^ ((m + 1) * M) * (1 + ‖y‖) ^ deg =
              (1 + ‖y‖) ^ N_sem * ‖DF (y - s • v_shift)‖ := by dsimp [N_sem]; rw [pow_add]; ring
          rw [heq]; exact hDF_bd
        dsimp [F_y', bound_y]; rw [norm_smul, norm_neg]
        calc ‖DF (y - s • v_shift)‖ * ‖V (stateTubeDiff m η ε y)‖
            ≤ ‖DF (y - s • v_shift)‖ * (C_T * (1 + ‖y‖) ^ ((m + 1) * M)) :=
              mul_le_mul_of_nonneg_left hV_le (norm_nonneg _)
          _ = C_T * (‖DF (y - s • v_shift)‖ * (1 + ‖y‖) ^ ((m + 1) * M)) := by ring
          _ ≤ C_T * ((R_v ^ N_sem * S_DF) * (1 + ‖y‖) ^ (-(deg : ℝ))) :=
              mul_le_mul_of_nonneg_left hDF_le (by dsimp [C_T]; positivity)
          _ = _ := by ring
      · refine Eventually.of_forall fun y s _ ↦ ?_
        have hd_sub : HasDerivAt (fun t : ℝ ↦ y - t • v_shift) (-v_shift) s := by
          simpa using ((hasDerivAt_id s).smul_const v_shift).const_sub y
        have hcomp := (F.differentiableAt (x := y - s • v_shift)).hasFDerivAt.comp_hasDerivAt s hd_sub
        have hval : (fderiv ℝ (⇑F) (y - s • v_shift)) (-v_shift) = -(DF (y - s • v_shift)) := by
          simp [DF, stateRampDerivCLM_apply, v_shift]
        rw [hval] at hcomp
        exact hcomp.smul_const (V (stateTubeDiff m η ε y))
    have hpull : (∫ y : SpacetimeN (m + 1), F_y' 0 y) = -(stateTubePairing hC₀ hlaws ho4 hreal m η ε DF) := by
      unfold stateTubePairing
      have heq0 : F_y' 0 = fun y ↦ -(DF y • V (stateTubeDiff m η ε y)) := by
        funext y; dsimp [F_y']; simp [neg_smul]
      rw [heq0, integral_neg]
    rwa [hpull] at hraw
  rw [hchg] at h2A
  have hAB := h2A.unique h2B
  rw [hAB, smul_neg, ← neg_smul] at h1_im
  -- Translate `s = t - ε` (`t ↦ stateTubePairing ... t F = ∫ F x • V (slice x (I * (t - ε)))`)
  have heq_t : (fun t : ℝ ↦ stateTubePairing hC₀ hlaws ho4 hreal m η t F) =
      fun t : ℝ ↦ ∫ x : SpacetimeN (m + 1), F x • V (slice x (Complex.I * ((t - ε : ℝ) : ℂ))) := by
    funext t; unfold stateTubePairing
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only; congr 2; funext j μ
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · dsimp [slice, stateTubeDiff]; push_cast; ring
    · dsimp [slice, stateTubeDiff, minkowskiTubeDiff]; push_cast; ring
  rw [heq_t]
  have h1_im' : HasDerivAt
      (fun s : ℝ ↦ ∫ x : SpacetimeN (m + 1), F x • V (slice x (Complex.I * (s : ℂ))))
      ((-Complex.I) • stateTubePairing hC₀ hlaws ho4 hreal m η ε DF) (ε - ε) := by
    simpa [sub_self] using h1_im
  have hsub_ε : HasDerivAt (fun t : ℝ ↦ t - ε) 1 ε := (hasDerivAt_id' ε).sub_const ε
  have hcomp := HasDerivAt.scomp
    (g₁ := fun s : ℝ ↦ ∫ x : SpacetimeN (m + 1), F x • V (slice x (Complex.I * (s : ℂ))))
    (h := fun t : ℝ ↦ t - ε) ε h1_im' hsub_ε
  dsimp only [Function.comp_def] at hcomp
  rwa [one_smul] at hcomp

/-- **CONTINUOUS LINEAR BOUNDARY WIGHTMAN STATE MAP `osWightmanStateSucc` ON `SpacetimeN (m + 1)`:** -/
def osWightmanStateSucc (m : ℕ) :
    SchwartzMap (SpacetimeN (m + 1)) ℂ →L[ℂ] OSHilbertC (osDataOfOffDiag (hlaws.osHyp hC₀)) := by
  let η := timeAxisEta
  have hη := timeAxisEta_mem_forwardCone4D
  let R_η : ℝ := 4 * (1 + ‖η‖)
  have hR_pos : 0 < R_η := by dsimp [R_η]; positivity
  let hP := tubeStateKernel_poly_le hC₀ hlaws ho4 hreal m R_η hR_pos
  let C : ℝ := Classical.choose hP
  let M : ℕ := Classical.choose (Classical.choose_spec hP)
  let p : ℕ := Classical.choose (Classical.choose_spec (Classical.choose_spec hP))
  have hSpec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hP))
  have hC : 0 ≤ C := hSpec.1
  have hB := hSpec.2
  let K : ℕ := (m + 1) * p
  let deg : ℕ := 4 * (m + 1) + 1
  let N_sem : ℕ := deg + (m + 1) * M
  let I_deg : ℝ := ∫ x : SpacetimeN (m + 1), (1 + ‖x‖) ^ (-(deg : ℝ))
  let C_η : ℝ := C * (2 + R_η) ^ ((m + 1) * M) * (coneGap4D η) ^ (-((m + 1) * p : ℤ)) *
      (2 : ℝ) ^ N_sem * I_deg
  have hgap_pos : 0 < coneGap4D η := coneGap4D_pos hη
  have hI_nn : 0 ≤ I_deg := integral_nonneg fun _ ↦ Real.rpow_nonneg (by positivity) _
  have hCη_nn : 0 ≤ C_η := by dsimp [C_η]; positivity
  have hs_le_R : ∀ {s : ℝ}, s < 3 / 2 → s * ‖η‖ + 1 ≤ R_η := fun {s} hs ↦ by
    dsimp [R_η]; nlinarith [norm_nonneg η]
  have hint_rem : ∀ G : SchwartzMap (SpacetimeN (m + 1)) ℂ,
      IntegrableOn (fun s : ℝ ↦ ((s : ℝ) : ℂ) ^ K •
        stateTubePairing hC₀ hlaws ho4 hreal m η s G) (Set.Ioc (0 : ℝ) 1) volume := by
    intro G
    let S_G : ℝ := (Finset.Iic ((N_sem, 0) : ℕ × ℕ)).sup
        (schwartzSeminormFamily ℂ (SpacetimeN (m + 1)) ℂ) G
    have hcont_on : ContinuousOn (fun s : ℝ ↦ ((s : ℝ) : ℂ) ^ K •
        stateTubePairing hC₀ hlaws ho4 hreal m η s G) (Set.Ioc (0 : ℝ) 1) := by
      intro s hs
      have hc1 : ContinuousAt (fun t : ℝ ↦ ((t : ℝ) : ℂ) ^ K) s := by fun_prop
      have hc2 : ContinuousAt (fun t : ℝ ↦ stateTubePairing hC₀ hlaws ho4 hreal m η t G) s :=
        (hasDerivAt_stateTubePairing_boundedIm hC₀ hlaws ho4 hreal m hR_pos hC hB hη hs.1
          (hs_le_R (by linarith [hs.2])) G).continuousAt
      exact (hc1.smul hc2).continuousWithinAt
    have hdom : IntegrableOn (fun _ : ℝ ↦ C_η * S_G) (Set.Ioc (0 : ℝ) 1) volume :=
      integrableOn_const (by simp)
    refine hdom.mono' (hcont_on.aestronglyMeasurable measurableSet_Ioc) ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun s hs ↦ ?_)
    rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs.1]
    have hpb := (integrable_and_norm_stateTubePairing_le hC₀ hlaws ho4 hreal m hR_pos hC hB hη hs.1
      (by linarith [hs_le_R (show s < 3 / 2 by linarith [hs.2])]) G).2
    have hcancel : s ^ K * s ^ (-((m + 1) * p : ℤ)) = 1 :=
      pow_zpow_neg_cancel' hs.1.ne' ((m + 1) * p)
    calc s ^ K * ‖stateTubePairing hC₀ hlaws ho4 hreal m η s G‖
        ≤ s ^ K * (C_η * s ^ (-((m + 1) * p : ℤ)) * S_G) :=
          mul_le_mul_of_nonneg_left hpb (pow_nonneg hs.1.le K)
      _ = C_η * (s ^ K * s ^ (-((m + 1) * p : ℤ))) * S_G := by ring
      _ = C_η * S_G := by rw [hcancel, mul_one]
  let linFun : SchwartzMap (SpacetimeN (m + 1)) ℂ → OSHilbertC (osDataOfOffDiag (hlaws.osHyp hC₀)) :=
    fun F ↦
      (∑ r ∈ Finset.range (K + 1),
        (Complex.I ^ r / (Nat.factorial r : ℂ)) •
          stateTubePairing hC₀ hlaws ho4 hreal m η 1 (((stateRampDerivCLM m η) ^ r) F)) +
      (Complex.I ^ (K + 1) / (Nat.factorial K : ℂ)) •
        ∫ s in Set.Ioc (0 : ℝ) 1, ((s : ℝ) : ℂ) ^ K •
          stateTubePairing hC₀ hlaws ho4 hreal m η s (((stateRampDerivCLM m η) ^ (K + 1)) F)
  have hpair_add : ∀ {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
      (F G : SchwartzMap (SpacetimeN (m + 1)) ℂ),
      stateTubePairing hC₀ hlaws ho4 hreal m η s (F + G) =
        stateTubePairing hC₀ hlaws ho4 hreal m η s F +
        stateTubePairing hC₀ hlaws ho4 hreal m η s G := by
    intro s hs0 hs1 F G
    have hsR : s * ‖η‖ ≤ R_η := by linarith [hs_le_R (show s < 3 / 2 by linarith)]
    unfold stateTubePairing
    rw [← integral_add
      (integrable_and_norm_stateTubePairing_le hC₀ hlaws ho4 hreal m hR_pos hC hB hη hs0 hsR F).1
      (integrable_and_norm_stateTubePairing_le hC₀ hlaws ho4 hreal m hR_pos hC hB hη hs0 hsR G).1]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    change (F x + G x) • _ = _
    rw [add_smul]
  have hpair_smul : ∀ (s : ℝ) (c : ℂ) (F : SchwartzMap (SpacetimeN (m + 1)) ℂ),
      stateTubePairing hC₀ hlaws ho4 hreal m η s (c • F) =
        c • stateTubePairing hC₀ hlaws ho4 hreal m η s F := by
    intro s c F; unfold stateTubePairing; rw [← integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_); simp [smul_smul]
  let L : SchwartzMap (SpacetimeN (m + 1)) ℂ →ₗ[ℂ] OSHilbertC (osDataOfOffDiag (hlaws.osHyp hC₀)) :=
    { toFun := linFun
      map_add' := fun F G ↦ by
        dsimp [linFun]
        have hsum : (∑ r ∈ Finset.range (K + 1),
              (Complex.I ^ r / (Nat.factorial r : ℂ)) •
                stateTubePairing hC₀ hlaws ho4 hreal m η 1 (((stateRampDerivCLM m η) ^ r) (F + G))) =
            (∑ r ∈ Finset.range (K + 1),
              (Complex.I ^ r / (Nat.factorial r : ℂ)) •
                stateTubePairing hC₀ hlaws ho4 hreal m η 1 (((stateRampDerivCLM m η) ^ r) F)) +
            (∑ r ∈ Finset.range (K + 1),
              (Complex.I ^ r / (Nat.factorial r : ℂ)) •
                stateTubePairing hC₀ hlaws ho4 hreal m η 1 (((stateRampDerivCLM m η) ^ r) G)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [map_add, hpair_add one_pos le_rfl, smul_add]
        have hint : (∫ s in Set.Ioc (0 : ℝ) 1, ((s : ℝ) : ℂ) ^ K •
              stateTubePairing hC₀ hlaws ho4 hreal m η s (((stateRampDerivCLM m η) ^ (K + 1)) (F + G))) =
            (∫ s in Set.Ioc (0 : ℝ) 1, ((s : ℝ) : ℂ) ^ K •
              stateTubePairing hC₀ hlaws ho4 hreal m η s (((stateRampDerivCLM m η) ^ (K + 1)) F)) +
            (∫ s in Set.Ioc (0 : ℝ) 1, ((s : ℝ) : ℂ) ^ K •
              stateTubePairing hC₀ hlaws ho4 hreal m η s (((stateRampDerivCLM m η) ^ (K + 1)) G)) := by
          rw [← integral_add (hint_rem _) (hint_rem _)]
          refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
          rw [map_add, hpair_add hs.1 hs.2, smul_add]
        rw [hsum, hint, smul_add]; abel
      map_smul' := fun c F ↦ by
        dsimp [linFun]
        have hsum : (∑ r ∈ Finset.range (K + 1),
              (Complex.I ^ r / (Nat.factorial r : ℂ)) •
                stateTubePairing hC₀ hlaws ho4 hreal m η 1 (((stateRampDerivCLM m η) ^ r) (c • F))) =
            c • (∑ r ∈ Finset.range (K + 1),
              (Complex.I ^ r / (Nat.factorial r : ℂ)) •
                stateTubePairing hC₀ hlaws ho4 hreal m η 1 (((stateRampDerivCLM m η) ^ r) F)) := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [map_smul, hpair_smul, smul_comm]
        have hint : (∫ s in Set.Ioc (0 : ℝ) 1, ((s : ℝ) : ℂ) ^ K •
              stateTubePairing hC₀ hlaws ho4 hreal m η s (((stateRampDerivCLM m η) ^ (K + 1)) (c • F))) =
            c • (∫ s in Set.Ioc (0 : ℝ) 1, ((s : ℝ) : ℂ) ^ K •
              stateTubePairing hC₀ hlaws ho4 hreal m η s (((stateRampDerivCLM m η) ^ (K + 1)) F)) := by
          rw [← integral_smul]
          refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
          rw [map_smul, hpair_smul, smul_comm]
        rw [hsum, hint, smul_comm _ c, smul_add] }
  let q_sup := (Finset.Iic ((N_sem, 0) : ℕ × ℕ)).sup
    (schwartzSeminormFamily ℂ (SpacetimeN (m + 1)) ℂ)
  let domFun : SchwartzMap (SpacetimeN (m + 1)) ℂ → ℝ := fun F ↦
    C_η * ∑ r ∈ Finset.range (K + 2), q_sup (((stateRampDerivCLM m η) ^ r) F)
  have hdom_cont : Continuous domFun :=
    continuous_const.mul (continuous_finsetSum _ fun r _ ↦
      (continuous_sup_schwartz_seminorm' _).comp (((stateRampDerivCLM m η) ^ r).continuous))
  have hnorm_le : ∀ F : SchwartzMap (SpacetimeN (m + 1)) ℂ, ‖L F‖ ≤ domFun F := by
    intro F; dsimp [L, linFun, domFun]
    have h1 : ‖∑ r ∈ Finset.range (K + 1),
          (Complex.I ^ r / (Nat.factorial r : ℂ)) •
            stateTubePairing hC₀ hlaws ho4 hreal m η 1 (((stateRampDerivCLM m η) ^ r) F)‖ ≤
        ∑ r ∈ Finset.range (K + 1), C_η * q_sup (((stateRampDerivCLM m η) ^ r) F) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
      rw [norm_smul, norm_div, norm_pow, Complex.norm_I, one_pow, Complex.norm_natCast]
      have hfac1 : (1 : ℝ) / (Nat.factorial r : ℝ) ≤ 1 :=
        (div_le_one (Nat.cast_pos.mpr (Nat.factorial_pos r))).mpr
          (Nat.one_le_cast.mpr (Nat.factorial_pos r))
      have hpb := (integrable_and_norm_stateTubePairing_le hC₀ hlaws ho4 hreal m hR_pos hC hB hη
        one_pos (by linarith [hs_le_R (show (1 : ℝ) < 3 / 2 by norm_num)])
        (((stateRampDerivCLM m η) ^ r) F)).2
      rw [one_zpow, mul_one] at hpb
      exact (mul_le_mul hfac1 hpb (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
    have h2 : ‖(Complex.I ^ (K + 1) / (Nat.factorial K : ℂ)) •
          ∫ s in Set.Ioc (0 : ℝ) 1, ((s : ℝ) : ℂ) ^ K •
            stateTubePairing hC₀ hlaws ho4 hreal m η s (((stateRampDerivCLM m η) ^ (K + 1)) F)‖ ≤
        C_η * q_sup (((stateRampDerivCLM m η) ^ (K + 1)) F) := by
      rw [norm_smul, norm_div, norm_pow, Complex.norm_I, one_pow, Complex.norm_natCast]
      have hfac1 : (1 : ℝ) / (Nat.factorial K : ℝ) ≤ 1 :=
        (div_le_one (Nat.cast_pos.mpr (Nat.factorial_pos K))).mpr
          (Nat.one_le_cast.mpr (Nat.factorial_pos K))
      have hint_le : ‖∫ s in Set.Ioc (0 : ℝ) 1, ((s : ℝ) : ℂ) ^ K •
            stateTubePairing hC₀ hlaws ho4 hreal m η s (((stateRampDerivCLM m η) ^ (K + 1)) F)‖ ≤
          C_η * q_sup (((stateRampDerivCLM m η) ^ (K + 1)) F) := by
        refine (norm_integral_le_integral_norm _).trans ?_
        have hdom_c : IntegrableOn (fun _ : ℝ ↦ C_η * q_sup (((stateRampDerivCLM m η) ^ (K + 1)) F))
            (Set.Ioc (0 : ℝ) 1) volume := integrableOn_const (by simp)
        calc ∫ s in Set.Ioc (0 : ℝ) 1, ‖((s : ℝ) : ℂ) ^ K •
              stateTubePairing hC₀ hlaws ho4 hreal m η s (((stateRampDerivCLM m η) ^ (K + 1)) F)‖
            ≤ ∫ _s in Set.Ioc (0 : ℝ) 1, C_η * q_sup (((stateRampDerivCLM m η) ^ (K + 1)) F) := by
              refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) hdom_c
                ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun s hs ↦ ?_))
              dsimp only
              rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs.1]
              have hpb := (integrable_and_norm_stateTubePairing_le hC₀ hlaws ho4 hreal m hR_pos hC hB hη
                hs.1 (by linarith [hs_le_R (show s < 3 / 2 by linarith [hs.2])])
                (((stateRampDerivCLM m η) ^ (K + 1)) F)).2
              have hcancel : s ^ K * s ^ (-((m + 1) * p : ℤ)) = 1 :=
                pow_zpow_neg_cancel' hs.1.ne' ((m + 1) * p)
              calc s ^ K * ‖stateTubePairing hC₀ hlaws ho4 hreal m η s (((stateRampDerivCLM m η) ^ (K + 1)) F)‖
                  ≤ s ^ K * (C_η * s ^ (-((m + 1) * p : ℤ)) * q_sup (((stateRampDerivCLM m η) ^ (K + 1)) F)) :=
                    mul_le_mul_of_nonneg_left hpb (pow_nonneg hs.1.le K)
                _ = C_η * q_sup (((stateRampDerivCLM m η) ^ (K + 1)) F) := by
                    linear_combination C_η * q_sup (((stateRampDerivCLM m η) ^ (K + 1)) F) * hcancel
          _ = C_η * q_sup (((stateRampDerivCLM m η) ^ (K + 1)) F) := by
              rw [setIntegral_const, Real.volume_real_Ioc_of_le zero_le_one, sub_zero, one_smul]
      exact (mul_le_mul hfac1 hint_le (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
    refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
    conv_rhs => rw [Finset.sum_range_succ, mul_add, Finset.mul_sum]
  have hcont : Continuous L := by
    refine continuous_of_continuousAt_zero L ?_
    unfold ContinuousAt; rw [map_zero]
    have hlim : Tendsto domFun (𝓝 0) (𝓝 0) := by
      have h := hdom_cont.tendsto 0; simpa [domFun] using h
    exact squeeze_zero_norm hnorm_le hlim
  exact { toLinearMap := L, cont := hcont }

include ho4 hreal in
/-- **NORM CONVERGENCE OF `stateTubePairing` TO `osWightmanStateSucc` AS `ε → 0⁺`:** -/
theorem tendsto_stateTubePairing_osWightmanStateSucc (m : ℕ)
    (F : SchwartzMap (SpacetimeN (m + 1)) ℂ) :
    Tendsto (fun ε : ℝ ↦ stateTubePairing hC₀ hlaws ho4 hreal m timeAxisEta ε F)
      (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 (osWightmanStateSucc hC₀ hlaws ho4 hreal m F)) := by
  let η := timeAxisEta
  have hη := timeAxisEta_mem_forwardCone4D
  let R_η : ℝ := 4 * (1 + ‖η‖)
  have hR_pos : 0 < R_η := by dsimp [R_η]; positivity
  let hP := tubeStateKernel_poly_le hC₀ hlaws ho4 hreal m R_η hR_pos
  let C : ℝ := Classical.choose hP
  let M : ℕ := Classical.choose (Classical.choose_spec hP)
  let p : ℕ := Classical.choose (Classical.choose_spec (Classical.choose_spec hP))
  have hSpec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hP))
  have hC : 0 ≤ C := hSpec.1
  have hB := hSpec.2
  let K : ℕ := (m + 1) * p
  let G : SchwartzMap (SpacetimeN (m + 1)) ℂ := ((stateRampDerivCLM m η) ^ (K + 1)) F
  have hs_le_R : ∀ {s : ℝ}, s < 3 / 2 → s * ‖η‖ + 1 ≤ R_η := fun {s} hs ↦ by
    dsimp [R_η]; nlinarith [norm_nonneg η]
  have hf_ode : ∀ (r : ℕ) {t : ℝ}, 0 < t → t < 3 / 2 →
      HasDerivAt (fun u : ℝ ↦ stateTubePairing hC₀ hlaws ho4 hreal m η u (((stateRampDerivCLM m η) ^ r) F))
        ((-Complex.I) • stateTubePairing hC₀ hlaws ho4 hreal m η t (((stateRampDerivCLM m η) ^ (r + 1)) F)) t := by
    intro r t ht0 ht32
    rw [pow_succ']
    exact hasDerivAt_stateTubePairing_boundedIm hC₀ hlaws ho4 hreal m hR_pos hC hB hη ht0 (hs_le_R ht32) _
  have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      stateTubePairing hC₀ hlaws ho4 hreal m η ε F =
        (∑ r ∈ Finset.range (K + 1),
          ((Complex.I ^ r / (Nat.factorial r : ℂ)) * ((1 - ε : ℝ) : ℂ) ^ r) •
            stateTubePairing hC₀ hlaws ho4 hreal m η 1 (((stateRampDerivCLM m η) ^ r) F)) +
        (Complex.I ^ (K + 1) / (Nat.factorial K : ℂ)) •
          ∫ s in Set.Ioc (0 : ℝ) 1,
            Set.indicator (Set.Ioc ε 1)
              (fun s ↦ ((s - ε : ℝ) : ℂ) ^ K • stateTubePairing hC₀ hlaws ho4 hreal m η s G) s := by
    have hmem : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      mem_of_superset (inter_mem (nhdsWithin_le_nhds (Iio_mem_nhds one_pos)) self_mem_nhdsWithin)
        fun x hx ↦ ⟨hx.2, hx.1⟩
    refine eventually_of_mem hmem fun ε hε ↦ ?_
    have htay := ode_taylor_at_one_vec
      (fun r t ↦ stateTubePairing hC₀ hlaws ho4 hreal m η t (((stateRampDerivCLM m η) ^ r) F))
      hf_ode hε.1 hε.2.le K
    simp only [pow_zero, one_apply_eq_self] at htay; rw [htay]; congr 2
    rw [intervalIntegral.integral_of_le hε.2.le]
    have hsub : Set.Ioc ε 1 ⊆ Set.Ioc (0 : ℝ) 1 := fun s hs ↦ ⟨lt_trans hε.1 hs.1, hs.2⟩
    rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr hsub]
  refine Tendsto.congr' (hev.mono fun _ h ↦ h.symm) ?_
  have hsum_tend : Tendsto (fun ε : ℝ ↦
      ∑ r ∈ Finset.range (K + 1),
        ((Complex.I ^ r / (Nat.factorial r : ℂ)) * ((1 - ε : ℝ) : ℂ) ^ r) •
          stateTubePairing hC₀ hlaws ho4 hreal m η 1 (((stateRampDerivCLM m η) ^ r) F))
      (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 (∑ r ∈ Finset.range (K + 1),
        (Complex.I ^ r / (Nat.factorial r : ℂ)) •
          stateTubePairing hC₀ hlaws ho4 hreal m η 1 (((stateRampDerivCLM m η) ^ r) F))) := by
    have hc : Continuous (fun ε : ℝ ↦
        ∑ r ∈ Finset.range (K + 1),
          ((Complex.I ^ r / (Nat.factorial r : ℂ)) * ((1 - ε : ℝ) : ℂ) ^ r) •
            stateTubePairing hC₀ hlaws ho4 hreal m η 1 (((stateRampDerivCLM m η) ^ r) F)) :=
      continuous_finsetSum _ fun r _ ↦ by fun_prop
    simpa only [sub_zero, Complex.ofReal_one, one_pow, mul_one] using
      hc.continuousAt (x := (0 : ℝ)).tendsto.mono_left nhdsWithin_le_nhds
  let deg : ℕ := 4 * (m + 1) + 1
  let N_sem : ℕ := deg + (m + 1) * M
  let I_deg : ℝ := ∫ x : SpacetimeN (m + 1), (1 + ‖x‖) ^ (-(deg : ℝ))
  let C_η : ℝ := C * (2 + R_η) ^ ((m + 1) * M) * (coneGap4D η) ^ (-((m + 1) * p : ℤ)) *
      (2 : ℝ) ^ N_sem * I_deg
  let S_G : ℝ := (Finset.Iic ((N_sem, 0) : ℕ × ℕ)).sup
      (schwartzSeminormFamily ℂ (SpacetimeN (m + 1)) ℂ) G
  have hdom : Integrable (fun _ : ℝ ↦ C_η * S_G) (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    integrableOn_const (by simp)
  have hint_tend : Tendsto (fun ε : ℝ ↦
      ∫ s in Set.Ioc (0 : ℝ) 1,
        Set.indicator (Set.Ioc ε 1)
          (fun s ↦ ((s - ε : ℝ) : ℂ) ^ K • stateTubePairing hC₀ hlaws ho4 hreal m η s G) s)
      (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 (∫ s in Set.Ioc (0 : ℝ) 1,
        ((s : ℝ) : ℂ) ^ K • stateTubePairing hC₀ hlaws ho4 hreal m η s G)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C_η * S_G) ?_ ?_ hdom ?_
    · refine Eventually.of_forall fun ε ↦ ?_
      have hcont_s : ContinuousOn
          (fun s : ℝ ↦ ((s - ε : ℝ) : ℂ) ^ K • stateTubePairing hC₀ hlaws ho4 hreal m η s G)
          (Set.Ioc (0 : ℝ) 1) := by
        intro s hs
        have hc1 : ContinuousAt (fun t : ℝ ↦ ((t - ε : ℝ) : ℂ) ^ K) s := by fun_prop
        have hc2 : ContinuousAt (fun t : ℝ ↦ stateTubePairing hC₀ hlaws ho4 hreal m η t G) s :=
          (hasDerivAt_stateTubePairing_boundedIm hC₀ hlaws ho4 hreal m hR_pos hC hB hη hs.1
            (hs_le_R (by linarith [hs.2])) G).continuousAt
        exact (hc1.smul hc2).continuousWithinAt
      exact (hcont_s.aestronglyMeasurable measurableSet_Ioc).indicator measurableSet_Ioc
    · have hmem : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
        mem_of_superset (inter_mem (nhdsWithin_le_nhds (Iio_mem_nhds one_pos)) self_mem_nhdsWithin)
          fun x hx ↦ ⟨hx.2, hx.1⟩
      filter_upwards [hmem] with ε hε
      refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun s hs ↦ ?_)
      by_cases hsε : s ∈ Set.Ioc ε 1
      · rw [Set.indicator_of_mem hsε, norm_smul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (sub_pos.mpr hsε.1)]
        have hsub_le : (s - ε) ^ K ≤ s ^ K :=
          pow_le_pow_left₀ (sub_nonneg.mpr hsε.1.le) (by linarith [hε.1]) K
        have hpb := (integrable_and_norm_stateTubePairing_le hC₀ hlaws ho4 hreal m hR_pos hC hB hη
          hs.1 (by linarith [hs_le_R (show s < 3 / 2 by linarith [hs.2])]) G).2
        have hcancel : s ^ K * s ^ (-((m + 1) * p : ℤ)) = 1 :=
          pow_zpow_neg_cancel' hs.1.ne' ((m + 1) * p)
        calc (s - ε) ^ K * ‖stateTubePairing hC₀ hlaws ho4 hreal m η s G‖
            ≤ s ^ K * ‖stateTubePairing hC₀ hlaws ho4 hreal m η s G‖ :=
              mul_le_mul_of_nonneg_right hsub_le (norm_nonneg _)
          _ ≤ s ^ K * (C_η * s ^ (-((m + 1) * p : ℤ)) * S_G) :=
              mul_le_mul_of_nonneg_left hpb (pow_nonneg hs.1.le K)
          _ = C_η * S_G := by linear_combination C_η * S_G * hcancel
      · rw [Set.indicator_of_notMem hsε, norm_zero]
        have := coneGap4D_pos hη
        have : 0 ≤ I_deg := integral_nonneg fun _ ↦ Real.rpow_nonneg (by positivity) _
        have : 0 ≤ S_G := apply_nonneg _ _
        dsimp [C_η]; positivity
    · refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun s hs ↦ ?_)
      have hev_s : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
          Set.indicator (Set.Ioc ε 1)
            (fun u ↦ ((u - ε : ℝ) : ℂ) ^ K • stateTubePairing hC₀ hlaws ho4 hreal m η u G) s =
            ((s - ε : ℝ) : ℂ) ^ K • stateTubePairing hC₀ hlaws ho4 hreal m η s G := by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hs.1)] with ε hε
        have hmem_s : s ∈ Set.Ioc ε 1 := ⟨hε, hs.2⟩
        exact Set.indicator_of_mem hmem_s _
      refine Tendsto.congr' (hev_s.mono fun _ h ↦ h.symm) ?_
      have hc : Continuous (fun ε : ℝ ↦
          ((s - ε : ℝ) : ℂ) ^ K • stateTubePairing hC₀ hlaws ho4 hreal m η s G) := by fun_prop
      simpa only [sub_zero] using hc.continuousAt (x := (0 : ℝ)).tendsto.mono_left nhdsWithin_le_nhds
  exact hsum_tend.add (hint_tend.const_smul _)

include ho4 hreal in
/-- **GRADED CONTINUOUS LINEAR BOUNDARY STATE MAP `osWightmanState` (`BP2`):** -/
def osWightmanState :
    ∀ r : ℕ, SchwartzMap (SpacetimeN r) ℂ →L[ℂ] OSHilbertC (osDataOfOffDiag (hlaws.osHyp hC₀))
  | 0 => (lebesgueTD 0).smulRight
      (osVacuumC (osDataOfOffDiag (hlaws.osHyp hC₀)))
  | m + 1 => osWightmanStateSucc hC₀ hlaws ho4 hreal m

include ho4 hreal in
theorem osWightmanState_zero (F : SchwartzMap (SpacetimeN 0) ℂ) :
    osWightmanState hC₀ hlaws ho4 hreal 0 F = F 0 • osVacuumC (osDataOfOffDiag (hlaws.osHyp hC₀)) := by
  change (lebesgueTD 0 F) • osVacuumC (osDataOfOffDiag (hlaws.osHyp hC₀)) = _
  rw [lebesgue_zero_apply]

/-- Orthogonal time-reflection matrix `diag(-1, 1, 1, 1) ∈ O(4)`. -/
def timeReflO4 : Matrix.orthogonalGroup (Fin 4) ℝ :=
  ⟨Matrix.diagonal ![-1, 1, 1, 1], by
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij; fin_cases i <;> simp
    · simp [hij]⟩

include ho4 hreal in
/-- Reality/reflection conjugate symmetry of `tubeKernel`:
    `star (tubeKernel m ζ) = tubeKernel m (fun j μ ↦ -star (ζ (Fin.rev j) μ))` on `ForwardTubeSet m`. -/
theorem star_tubeKernel_eq (m : ℕ) {ζ : Fin m → Fin 4 → ℂ} (hζ : ζ ∈ ForwardTubeSet m) :
    star (tubeKernel hC₀ hlaws ho4 hreal m ζ) =
      tubeKernel hC₀ hlaws ho4 hreal m (fun j μ ↦ -star (ζ (Fin.rev j) μ)) := by
  -- Use `differentiableAt_star` on the conjugate-linear reflection map `ζ ↦ -star (ζ ∘ Fin.rev)`
  let reflZ : (Fin m → Fin 4 → ℂ) → (Fin m → Fin 4 → ℂ) :=
    fun w j μ ↦ -star (w (Fin.rev j) μ)
  have hreflZ_mem : ∀ w ∈ ForwardTubeSet m, reflZ w ∈ ForwardTubeSet m := fun w hw j ↦ by
    show imVec4 (fun μ ↦ -star (w (Fin.rev j) μ)) ∈ ForwardCone4D
    rw [imVec4_neg_star]; exact hw (Fin.rev j)
  have hGR_w : DifferentiableOn ℂ
      (fun w : Fin m → Fin 4 → ℂ ↦ star (tubeKernel hC₀ hlaws ho4 hreal m (reflZ w)))
      (ForwardTubeSet m) := by
    intro w hw
    have hT_at : DifferentiableAt ℂ (tubeKernel hC₀ hlaws ho4 hreal m) (reflZ w) :=
      (tubeKernel_differentiableOn hC₀ hlaws ho4 hreal m).differentiableAt
        ((isOpen_forwardTubeSet m).mem_nhds (hreflZ_mem w hw))
    let projC (k : Fin m) (μ : Fin 4) : (Fin m → Fin 4 → ℂ) →L[ℂ] ℂ :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 ↦ ℂ) μ).comp
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m ↦ Fin 4 → ℂ) k)
    let L_lin : (Fin m → Fin 4 → ℂ) →L[ℂ] (Fin m → Fin 4 → ℂ) :=
      ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.pi fun μ ↦ -(projC (Fin.rev j) μ)
    let conjM : (Fin m → Fin 4 → ℂ) ≃L[ℝ] (Fin m → Fin 4 → ℂ) :=
      { toFun := fun u k μ ↦ star (u k μ)
        invFun := fun u k μ ↦ star (u k μ)
        map_add' := fun a b ↦ by funext k μ; simp
        map_smul' := fun r a ↦ by funext k μ; simp [Complex.real_smul]
        left_inv := fun a ↦ by funext k μ; simp
        right_inv := fun a ↦ by funext k μ; simp
        continuous_toFun := continuous_pi fun k ↦ continuous_pi fun μ ↦
          continuous_star.comp ((continuous_apply μ).comp (continuous_apply k))
        continuous_invFun := continuous_pi fun k ↦ continuous_pi fun μ ↦
          continuous_star.comp ((continuous_apply μ).comp (continuous_apply k)) }
    have heq_r : ∀ u, reflZ u = L_lin (conjM u) := fun _ ↦ rfl
    have hfR : HasFDerivAt (fun u ↦ star (tubeKernel hC₀ hlaws ho4 hreal m (reflZ u)))
        ((Complex.conjCLE.toContinuousLinearMap).comp
          (((fderiv ℂ (tubeKernel hC₀ hlaws ho4 hreal m) (reflZ w)).restrictScalars ℝ).comp
            ((L_lin.restrictScalars ℝ).comp conjM.toContinuousLinearMap))) w :=
      Complex.conjCLE.hasFDerivAt.comp w ((hT_at.hasFDerivAt.restrictScalars ℝ).comp w
        ((L_lin.hasFDerivAt.restrictScalars ℝ).comp w conjM.hasFDerivAt))
    let D_C : (Fin m → Fin 4 → ℂ) →L[ℂ] ℂ :=
      { toFun := fun h ↦ star ((fderiv ℂ (tubeKernel hC₀ hlaws ho4 hreal m) (reflZ w)) (L_lin (conjM h)))
        map_add' := fun h₁ h₂ ↦ by simp [map_add]
        map_smul' := fun c h ↦ by
          have hc : conjM (c • h) = star c • conjM h := by funext k μ; simp [conjM, Complex.star_def]
          rw [hc, L_lin.map_smul, (fderiv ℂ _ _).map_smul]; simp [Complex.star_def, mul_comm]
        cont := continuous_star.comp ((fderiv ℂ _ _).continuous.comp (L_lin.continuous.comp conjM.continuous)) }
    have hfC : HasFDerivAt (fun u ↦ star (tubeKernel hC₀ hlaws ho4 hreal m (reflZ u))) D_C w := by
      rw [hasFDerivAt_iff_isLittleO_nhds_zero]
      exact hasFDerivAt_iff_isLittleO_nhds_zero.mp hfR
    exact hfC.differentiableAt.differentiableWithinAt
  have hFL : DifferentiableOn ℂ
      (fun p : TP m ↦ tubeKernel hC₀ hlaws ho4 hreal m (unwickTP m p)) (tubeNarrow m 0) :=
    (tubeKernel_differentiableOn hC₀ hlaws ho4 hreal m).comp
      (differentiable_unwickTP m).differentiableOn fun _ hp ↦ unwickTP_mem_forwardTube hp
  have hFR : DifferentiableOn ℂ
      (fun p : TP m ↦ star (tubeKernel hC₀ hlaws ho4 hreal m (reflZ (unwickTP m p)))) (tubeNarrow m 0) :=
    hGR_w.comp (differentiable_unwickTP m).differentiableOn fun _ hp ↦ unwickTP_mem_forwardTube hp
  have hpζ : tubeCoord m ζ ∈ tubeNarrow m 0 :=
    mem_tubeSet_iff_mem_tubeNarrow_zero.mp (tubeCoord_mem_tubeSet_iff.mpr hζ)
  have key := eqOn_tubeNarrow hFL hFR (fun t y ht ↦ ?_) hpζ
  · rw [unwickTP_tubeCoord] at key
    have h := congrArg star key
    rwa [star_star] at h
  · let u := wposCfg 0 t y
    have hu_ord : ∀ j : Fin m, 0 < u j.succ 0 - u j.castSucc 0 := by
      intro j; have h := gapD_wposCfg 0 t y j; show 0 < gapD u j; linarith [ht j]
    have hpt : unwickTP m (realPt t y) = wickDiff m u := by
      rw [← unwickTP_tubeCoord m (wickDiff m u)]
      congr 1
      rw [tubeCoord_wickDiff]
      congr 1
      · funext j; have h := gapD_wposCfg 0 t y j; show t j = gapD u j; linarith
      · funext j; exact (gapY_wposCfg 0 t y j).symm
    let u' : SpacetimeN (m + 1) := fun k ↦ timeReflEquiv4 (u (Fin.rev k))
    have hu'_ord : ∀ j : Fin m, 0 < u' j.succ 0 - u' j.castSucc 0 := by
      intro j
      dsimp [u']
      have hrev := hu_ord (Fin.rev j)
      have e1 : (Fin.rev j).succ = Fin.rev j.castSucc := by ext; simp [Fin.rev]; omega
      have e0 : (Fin.rev j).castSucc = Fin.rev j.succ := by ext; simp [Fin.rev]
      rw [e1, e0] at hrev
      show -(u (Fin.rev j.succ) 0) - -(u (Fin.rev j.castSucc) 0) > 0
      linarith
    have hrefl_wd : reflZ (wickDiff m u) = wickDiff m u' := by
      funext j μ
      dsimp [reflZ, wickDiff, u']
      have e1 : (Fin.rev j).succ = Fin.rev j.castSucc := by ext; simp [Fin.rev]; omega
      have e0 : (Fin.rev j).castSucc = Fin.rev j.succ := by ext; simp [Fin.rev]
      rw [e1, e0]
      by_cases hμ : μ = 0
      · subst hμ; simp [timeReflEquiv4]; ring
      · simp [hμ, timeReflEquiv4]
    rw [hpt, hrefl_wd]
    have ht1 := tendsto_svN_prodBump_tubeKernel hC₀ hlaws ho4 hreal m u hu_ord
    have ht2 := (tendsto_svN_prodBump_tubeKernel hC₀ hlaws ho4 hreal m u' hu'_ord).star
    -- For large `n`, `trS u (prodBump 2^{-n})` is off-diagonal, real, and matches `trS u'` under `O(4)` + `perm`!
    obtain ⟨δ, hδ, hu_sep⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ i j : Fin (m + 1), i ≠ j → δ ^ 2 ≤ euclidNormSq4 (u i - u j) := by
      let d_min := ((insert (1 : ℝ) (Finset.univ.image t)).min' (Finset.insert_nonempty _ _))
      have hd_pos : 0 < d_min := by
        rw [Finset.lt_min'_iff]; intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv'
        · exact one_pos
        · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hv'; exact ht j
      refine ⟨d_min, hd_pos, sep_of_gapD u hd_pos.le fun j ↦ ?_⟩
      have h := gapD_wposCfg 0 t y j
      have hle : d_min ≤ t j :=
        Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
      linarith
    obtain ⟨N, hN⟩ := exists_pow_half_le (by positivity : (0 : ℝ) < δ / 4)
    have hev : (fun n : ℕ ↦ svN S (m + 1) (trS u (prodBump ((1 / 2 : ℝ) ^ n) (pow_half_pos n) (m + 1)))) =ᶠ[atTop]
        (fun n : ℕ ↦ star (svN S (m + 1) (trS u' (prodBump ((1 / 2 : ℝ) ^ n) (pow_half_pos n) (m + 1))))) := by
      filter_upwards [Filter.eventually_ge_atTop N] with n hn
      have h4 : 4 * (1 / 2 : ℝ) ^ n ≤ δ := by
        have := (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn).trans hN; linarith
      let G := trS u (prodBump ((1 / 2 : ℝ) ^ n) (pow_half_pos n) (m + 1))
      let G' := trS u' (prodBump ((1 / 2 : ℝ) ^ n) (pow_half_pos n) (m + 1))
      have hmG : G ∈ OffDiagSchwartzSubmodule (m + 1) :=
        (mem_shellS.mp (mem_shellS_of_near hδ (pow_half_pos n) h4 hu_sep
          (fun x hx k ↦ near_of_trS_prodBump_ne_zero (pow_half_pos n) hx k))).1
      have hG'_eq : G' = (offDiagPermN (m + 1) Fin.revPerm (offDiagO4N (m + 1) timeReflO4 ⟨G, hmG⟩)).1 := by
        ext x
        dsimp [G', G, offDiagPermN, offDiagO4N, schwartzPermN, schwartzO4N, permEquivN, o4EquivN, o4Equiv4, trS]
        rw [prodBump_apply, prodBump_apply]
        refine Finset.prod_equiv Fin.revPerm (fun _ ↦ by simp) fun k _ ↦ ?_
        have href : (x - u') k =
            timeReflEquiv4 (timeReflEquiv4 (x k) - u (Fin.rev k)) := by
          dsimp [u']
          rw [map_sub, timeRefl_timeRefl]
        rw [href, nbump_timeRefl]
        congr 1
        funext μ
        fin_cases μ <;>
          simp [ContinuousLinearEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
            Fin.rev_rev, timeReflO4, Matrix.mulVec_diagonal, timeReflEquiv4]
      have hmG' : G' ∈ OffDiagSchwartzSubmodule (m + 1) := by
        rw [hG'_eq]; exact (offDiagPermN (m + 1) Fin.revPerm (offDiagO4N (m + 1) timeReflO4 ⟨G, hmG⟩)).2
      rw [svN_of_mem hmG, svN_of_mem hmG']
      have heq_sub : (⟨G', hmG'⟩ : OffDiagSchwartzSubmodule (m + 1)) =
          offDiagPermN (m + 1) Fin.revPerm (offDiagO4N (m + 1) timeReflO4 ⟨G, hmG⟩) :=
        Subtype.ext hG'_eq
      rw [heq_sub, hlaws.perm, ho4]
      have him0 : (S (m + 1) ⟨G, hmG⟩).im = 0 := hreal (m + 1) ⟨G, hmG⟩ fun x ↦ by
        dsimp [G]; rw [trS_prodBump_apply]
        have hr_prod : (∏ k : Fin (m + 1), nbump ((1 / 2 : ℝ) ^ n) (pow_half_pos n) (x k - u k)) =
            (((∏ k : Fin (m + 1), nbR ((1 / 2 : ℝ) ^ n) (pow_half_pos n) (x k - u k) : ℝ)) : ℂ) := by
          conv_lhs => arg 2; ext k; rw [nbump_eq]
          rw [Complex.ofReal_prod]
        rw [hr_prod, Complex.ofReal_im]
      apply Complex.ext <;> simp [him0]
    exact tendsto_nhds_unique ht1 (ht2.congr' hev.symm)

/-- Schwartz reindexing equivalence `Fin (a + b) ≃ Fin n` when `h : a + b = n`. -/
def schwartzCastN {a b : ℕ} (h : a = b) :
    SchwartzMap (SpacetimeN a) ℂ ≃L[ℂ] SchwartzMap (SpacetimeN b) ℂ := by
  subst h; exact ContinuousLinearEquiv.refl ℂ _

lemma schwartzCastN_apply {a b : ℕ} (h : a = b) (F : SchwartzMap (SpacetimeN a) ℂ)
    (y : SpacetimeN b) :
    schwartzCastN h F y = F (fun k ↦ y (Fin.cast h k)) := by
  subst h; rfl

include ho4 hreal in
lemma wightmanOfOffDiag_cast {a b : ℕ} (h : a = b) (F : SchwartzMap (SpacetimeN a) ℂ) :
    wightmanOfOffDiag hC₀ hlaws ho4 hreal b (schwartzCastN h F) =
      wightmanOfOffDiag hC₀ hlaws ho4 hreal a F := by
  subst h; rfl

include ho4 hreal in
/-- **FUNDAMENTAL BORCHERS–WIGHTMAN INNER PRODUCT IDENTITY (`BP2`, `osWightmanState_inner`):**
    For EVERY `r, s : ℕ` and EVERY `F : 𝓢((ℝ^4)^r, ℂ)`, `G : 𝓢((ℝ^4)^s, ℂ)`,
    `⟪osWightmanState r F, osWightmanState s G⟫_ℂ = wightmanOfOffDiag (r + s) (schwartzStarRevProd r s F G)`. -/
theorem osWightmanState_inner (r s : ℕ)
    (F : SchwartzMap (SpacetimeN r) ℂ) (G : SchwartzMap (SpacetimeN s) ℂ) :
    inner ℂ (osWightmanState hC₀ hlaws ho4 hreal r F)
      (osWightmanState hC₀ hlaws ho4 hreal s G) =
      wightmanOfOffDiag hC₀ hlaws ho4 hreal (r + s) (schwartzStarRevProd r s F G) := by
  let hS := hlaws.osHyp hC₀
  let D := osDataOfOffDiag hS
  let η := timeAxisEta
  have hη := timeAxisEta_mem_forwardCone4D
  let R_η : ℝ := 4 * (1 + ‖η‖)
  have hR_pos : 0 < R_η := by dsimp [R_η]; positivity
  rcases r with _ | m₁
  · rcases s with _ | m₂
    · -- `(0, 0)`
      rw [osWightmanState_zero, osWightmanState_zero, inner_smul_left, inner_smul_right,
        inner_vac_vac, mul_one, wightmanOfOffDiag_zero, schwartzStarRevProd_apply, Complex.star_def]
      congr 2
    · -- `(0, m₂ + 1)`
      rw [osWightmanState_zero, inner_smul_left]
      change starRingEnd ℂ (F 0) * inner ℂ (osVacuumC D) (osWightmanStateSucc hC₀ hlaws ho4 hreal m₂ G) = _
      have htL := ((innerSL ℂ (osVacuumC D)).continuous.tendsto _).comp
        (tendsto_stateTubePairing_osWightmanStateSucc hC₀ hlaws ho4 hreal m₂ G)
      have htR := wightmanOfOffDiag_boundary hC₀ hlaws ho4 hreal m₂ hη G
      obtain ⟨C₂, M₂, p₂, hC₂, hB₂⟩ := tubeStateKernel_poly_le hC₀ hlaws ho4 hreal m₂ R_η hR_pos
      have hev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
          (innerSL ℂ (osVacuumC D)) (stateTubePairing hC₀ hlaws ho4 hreal m₂ η ε G) =
            ∫ y : SpacetimeN (m₂ + 1), G y * tubeKernel hC₀ hlaws ho4 hreal m₂ (minkowskiTubeDiff m₂ η ε y) := by
        filter_upwards [inter_mem (nhdsWithin_le_nhds (Iio_mem_nhds one_pos)) self_mem_nhdsWithin] with ε hε
        have hε1 : ε < 1 := hε.1
        have hεR : ε * ‖η‖ ≤ R_η := by dsimp [R_η]; nlinarith [norm_nonneg η]
        have hint := (integrable_and_norm_stateTubePairing_le hC₀ hlaws ho4 hreal m₂ hR_pos hC₂ hB₂ hη hε.2 hεR G).1
        unfold stateTubePairing
        rw [← (innerSL ℂ (osVacuumC D)).integral_comp_comm hint]
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        dsimp only; rw [map_smul, innerSL_apply, smul_eq_mul]
        rw [inner_vac_tubeStateKernel hC₀ hlaws ho4 hreal m₂ (stateTubeDiff_mem_forwardTube hη hε.2 y)]
        rfl
      have hvac_G : inner ℂ (osVacuumC D) (osWightmanStateSucc hC₀ hlaws ho4 hreal m₂ G) =
          wightmanOfOffDiag hC₀ hlaws ho4 hreal (m₂ + 1) G :=
        tendsto_nhds_unique (htL.congr' hev) htR
      rw [hvac_G]
      have h0add : 0 + (m₂ + 1) = m₂ + 1 := Nat.zero_add _
      rw [← wightmanOfOffDiag_cast hC₀ hlaws ho4 hreal h0add (schwartzStarRevProd 0 (m₂ + 1) F G)]
      have hG_eq : schwartzCastN h0add (schwartzStarRevProd 0 (m₂ + 1) F G) = star (F 0) • G := by
        ext y
        rw [schwartzCastN_apply, schwartzStarRevProd_apply]
        change _ = star (F 0) * G y
        congr 2
        · exact congrArg F (Subsingleton.elim (leftRevCLM 0 (m₂ + 1) _) 0)
        · funext j; show y ⟨0 + j.1, _⟩ = y j; congr 1; ext; simp
      rw [hG_eq, map_smul, smul_eq_mul, Complex.star_def]
  · rcases s with _ | m₂
    · -- `(m₁ + 1, 0)`
      rw [osWightmanState_zero, inner_smul_right]
      change G 0 * inner ℂ (osWightmanStateSucc hC₀ hlaws ho4 hreal m₁ F) (osVacuumC D) = _
      have htL := ((innerSL ℂ (osVacuumC D)).continuous.tendsto _).comp
        (tendsto_stateTubePairing_osWightmanStateSucc hC₀ hlaws ho4 hreal m₁ F)
      obtain ⟨C₁, M₁, p₁, hC₁, hB₁⟩ := tubeStateKernel_poly_le hC₀ hlaws ho4 hreal m₁ R_η hR_pos
      have hev_vac : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
          star ((innerSL ℂ (osVacuumC D)) (stateTubePairing hC₀ hlaws ho4 hreal m₁ η ε F)) =
            ∫ y : SpacetimeN (m₁ + 1),
              (schwartzStarRev (m₁ + 1) F) y *
                tubeKernel hC₀ hlaws ho4 hreal m₁ (minkowskiTubeDiff m₁ η ε y) := by
        filter_upwards [inter_mem (nhdsWithin_le_nhds (Iio_mem_nhds one_pos)) self_mem_nhdsWithin] with ε hε
        have hε1 : ε < 1 := hε.1
        have hεR : ε * ‖η‖ ≤ R_η := by dsimp [R_η]; nlinarith [norm_nonneg η]
        have hint := (integrable_and_norm_stateTubePairing_le hC₀ hlaws ho4 hreal m₁ hR_pos hC₁ hB₁ hη hε.2 hεR F).1
        unfold stateTubePairing
        rw [← (innerSL ℂ (osVacuumC D)).integral_comp_comm hint, Complex.star_def, ← integral_conj]
        have hcongr : ∀ x : SpacetimeN (m₁ + 1),
            starRingEnd ℂ ((innerSL ℂ (osVacuumC D))
              (F x • tubeStateKernel hC₀ hlaws ho4 hreal m₁ (stateTubeDiff m₁ η ε x))) =
            star (F x) * tubeKernel hC₀ hlaws ho4 hreal m₁
              (minkowskiTubeDiff m₁ η ε (fun k ↦ x (Fin.rev k))) := by
          intro x
          rw [map_smul, innerSL_apply, smul_eq_mul, map_mul, ← Complex.star_def,
            inner_vac_tubeStateKernel hC₀ hlaws ho4 hreal m₁ (stateTubeDiff_mem_forwardTube hη hε.2 x)]
          have htail : Fin.tail (stateTubeDiff m₁ η ε x) = minkowskiTubeDiff m₁ η ε x := rfl
          rw [htail, star_tubeKernel_eq hC₀ hlaws ho4 hreal m₁
            (fun j ↦ imVec4_minkowskiTubeDiff hη hε.2 x j)]
          congr 2; funext j μ
          dsimp [minkowskiTubeDiff]
          have e1 : (Fin.rev j).succ = Fin.rev j.castSucc := by ext; simp [Fin.rev]; omega
          have e0 : (Fin.rev j).castSucc = Fin.rev j.succ := by ext; simp [Fin.rev]
          rw [e1, e0]; simp [Complex.star_def]; ring
        dsimp only [η] at hcongr ⊢
        simp_rw [hcongr, schwartzStarRev_apply]
        have hmp : MeasurePreserving
            (MeasurableEquiv.piCongrLeft (fun _ : Fin (m₁ + 1) ↦ Spacetime4) Fin.revPerm).symm
            volume volume :=
          MeasurePreserving.symm _
            (volume_measurePreserving_piCongrLeft (fun _ : Fin (m₁ + 1) ↦ Spacetime4) Fin.revPerm)
        rw [← hmp.integral_comp' (fun x : SpacetimeN (m₁ + 1) ↦
          star (F (fun k ↦ x (Fin.rev k))) * tubeKernel hC₀ hlaws ho4 hreal m₁ (minkowskiTubeDiff m₁ timeAxisEta ε x))]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        have hrev_app : ∀ z : SpacetimeN (m₁ + 1),
            (MeasurableEquiv.piCongrLeft (fun _ : Fin (m₁ + 1) ↦ Spacetime4) Fin.revPerm).symm z =
              fun k ↦ z (Fin.rev k) := fun _ ↦ rfl
        dsimp only; rw [hrev_app]
        have hxx : (fun k ↦ x (Fin.rev (Fin.rev k))) = x := by funext k; simp [Fin.rev_rev]
        rw [hxx]
      have htR := wightmanOfOffDiag_boundary hC₀ hlaws ho4 hreal m₁ hη (schwartzStarRev (m₁ + 1) F)
      have hvac_F : inner ℂ (osWightmanStateSucc hC₀ hlaws ho4 hreal m₁ F) (osVacuumC D) =
          wightmanOfOffDiag hC₀ hlaws ho4 hreal (m₁ + 1) (schwartzStarRev (m₁ + 1) F) := by
        rw [← inner_conj_symm, ← Complex.star_def]
        exact tendsto_nhds_unique (htL.star.congr' hev_vac) htR
      rw [hvac_F]
      have hadd0 : (m₁ + 1) + 0 = m₁ + 1 := Nat.add_zero _
      rw [← wightmanOfOffDiag_cast hC₀ hlaws ho4 hreal hadd0 (schwartzStarRevProd (m₁ + 1) 0 F G)]
      have hF_eq : schwartzCastN hadd0 (schwartzStarRevProd (m₁ + 1) 0 F G) =
          G 0 • schwartzStarRev (m₁ + 1) F := by
        ext x
        rw [schwartzCastN_apply, schwartzStarRevProd_apply]
        change _ = G 0 * schwartzStarRev (m₁ + 1) F x
        rw [schwartzStarRev_apply, mul_comm]
        congr 1
        exact congrArg G (Subsingleton.elim (rightPartCLM (m₁ + 1) 0 _) 0)
      rw [hF_eq, map_smul, smul_eq_mul]
    · -- `(m₁ + 1, m₂ + 1)` — Seam/Bulk `(2ε, ε)` Bridge via `twoParamPairing_tendsto_and_bound`!
      change inner ℂ (osWightmanStateSucc hC₀ hlaws ho4 hreal m₁ F)
        (osWightmanStateSucc hC₀ hlaws ho4 hreal m₂ G) = _
      have htF := tendsto_stateTubePairing_osWightmanStateSucc hC₀ hlaws ho4 hreal m₁ F
      have htG := tendsto_stateTubePairing_osWightmanStateSucc hC₀ hlaws ho4 hreal m₂ G
      have htLHS := Filter.Tendsto.inner (𝕜 := ℂ) htF htG
      have hcast_n : (m₁ + 1) + (m₂ + 1) = (m₁ + 1 + m₂) + 1 := by omega
      let H_prod : SchwartzMap (SpacetimeN ((m₁ + 1 + m₂) + 1)) ℂ :=
        schwartzCastN hcast_n (schwartzStarRevProd (m₁ + 1) (m₂ + 1) F G)
      let i₀ : Fin (m₁ + 1 + m₂) := ⟨m₁, by omega⟩
      let T_tot := tubeKernel hC₀ hlaws ho4 hreal (m₁ + 1 + m₂)
      have hTh := tubeKernel_differentiableOn hC₀ hlaws ho4 hreal (m₁ + 1 + m₂)
      have hTp := tubeKernel_hasBoundedImTubePolyBound hC₀ hlaws ho4 hreal (m₁ + 1 + m₂)
      have h2param := (twoParamPairing_tendsto_and_bound i₀ T_tot hTh hTp η hη).1 H_prod
      have hray : Tendsto (fun ε : ℝ ↦ (ε, 2 * ε)) (nhdsWithin (0 : ℝ) (Set.Ioi 0))
          ((nhdsWithin (0 : ℝ) (Set.Ioi 0)) ×ˢ (nhdsWithin (0 : ℝ) (Set.Ioi 0))) := by
        refine Tendsto.prodMk tendsto_id ?_
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have hc2 : Continuous (fun ε : ℝ ↦ 2 * ε) := continuous_const.mul continuous_id
          have ht20 : Tendsto (fun ε : ℝ ↦ 2 * ε) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
            simpa only [mul_zero] using hc2.tendsto (0 : ℝ)
          exact ht20.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
        · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
          exact mul_pos two_pos hε
      have htRHS := h2param.comp hray
      obtain ⟨C₁, M₁, p₁, hC₁, hB₁⟩ := tubeStateKernel_poly_le hC₀ hlaws ho4 hreal m₁ R_η hR_pos
      obtain ⟨C₂, M₂, p₂, hC₂, hB₂⟩ := tubeStateKernel_poly_le hC₀ hlaws ho4 hreal m₂ R_η hR_pos
      have hev : ∀ᶠ ε : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
          inner ℂ (stateTubePairing hC₀ hlaws ho4 hreal m₁ η ε F)
            (stateTubePairing hC₀ hlaws ho4 hreal m₂ η ε G) =
          twoParamPairing (m₁ + 1 + m₂) i₀ T_tot η ε (2 * ε) H_prod := by
        filter_upwards [inter_mem (nhdsWithin_le_nhds (Iio_mem_nhds one_pos)) self_mem_nhdsWithin] with ε hε
        have hε0 : 0 < ε := hε.2
        have hε1 : ε < 1 := hε.1
        have hεR : ε * ‖η‖ ≤ R_η := by dsimp [R_η]; nlinarith [hε1, norm_nonneg η]
        have hintF := (integrable_and_norm_stateTubePairing_le hC₀ hlaws ho4 hreal m₁ hR_pos hC₁ hB₁ hη hε0 hεR F).1
        have hintG := (integrable_and_norm_stateTubePairing_le hC₀ hlaws ho4 hreal m₂ hR_pos hC₂ hB₂ hη hε0 hεR G).1
        -- Pull out both Bochner integrals and combine via Fubini (`integral_prod` + `blockEquiv` + `Fin.revPerm`)!
        have hpullG : inner ℂ (stateTubePairing hC₀ hlaws ho4 hreal m₁ η ε F)
            (stateTubePairing hC₀ hlaws ho4 hreal m₂ η ε G) =
            ∫ y : SpacetimeN (m₂ + 1), G y *
              inner ℂ (stateTubePairing hC₀ hlaws ho4 hreal m₁ η ε F)
                (tubeStateKernel hC₀ hlaws ho4 hreal m₂ (stateTubeDiff m₂ η ε y)) := by
          change (innerSL ℂ (stateTubePairing hC₀ hlaws ho4 hreal m₁ η ε F))
            (∫ y, G y • tubeStateKernel hC₀ hlaws ho4 hreal m₂ (stateTubeDiff m₂ η ε y)) = _
          rw [← (innerSL ℂ _).integral_comp_comm hintG]
          refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
          dsimp only; rw [map_smul, innerSL_apply, smul_eq_mul]
        have hpullF : ∀ y : SpacetimeN (m₂ + 1),
            inner ℂ (stateTubePairing hC₀ hlaws ho4 hreal m₁ η ε F)
              (tubeStateKernel hC₀ hlaws ho4 hreal m₂ (stateTubeDiff m₂ η ε y)) =
            ∫ x' : SpacetimeN (m₁ + 1), star (F (fun k ↦ x' (Fin.rev k))) *
              T_tot (seamJoin m₁ m₂
                (stateTubeDiff m₁ η ε (fun k ↦ x' (Fin.rev k)))
                (stateTubeDiff m₂ η ε y)) := by
          intro y
          let vy := tubeStateKernel hC₀ hlaws ho4 hreal m₂ (stateTubeDiff m₂ η ε y)
          rw [← inner_conj_symm]
          change starRingEnd ℂ ((innerSL ℂ vy)
            (∫ x, F x • tubeStateKernel hC₀ hlaws ho4 hreal m₁ (stateTubeDiff m₁ η ε x))) = _
          rw [← (innerSL ℂ vy).integral_comp_comm hintF, ← integral_conj]
          have hmp : MeasurePreserving
              (MeasurableEquiv.piCongrLeft (fun _ : Fin (m₁ + 1) ↦ Spacetime4) Fin.revPerm).symm
              volume volume :=
            MeasurePreserving.symm _
              (volume_measurePreserving_piCongrLeft (fun _ : Fin (m₁ + 1) ↦ Spacetime4) Fin.revPerm)
          rw [← hmp.integral_comp' (fun x : SpacetimeN (m₁ + 1) ↦
            starRingEnd ℂ ((innerSL ℂ vy)
              (F x • tubeStateKernel hC₀ hlaws ho4 hreal m₁ (stateTubeDiff m₁ η ε x))))]
          refine integral_congr_ae (Eventually.of_forall fun x' ↦ ?_)
          have hrev_app : (MeasurableEquiv.piCongrLeft (fun _ : Fin (m₁ + 1) ↦ Spacetime4) Fin.revPerm).symm x' =
              fun k ↦ x' (Fin.rev k) := rfl
          dsimp only; rw [hrev_app, map_smul, innerSL_apply, smul_eq_mul, map_mul,
            inner_conj_symm, ← Complex.star_def,
            inner_tubeStateKernel_eq_tubeKernel hC₀ hlaws ho4 hreal m₁ m₂
              (stateTubeDiff_mem_forwardTube hη hε0 _) (stateTubeDiff_mem_forwardTube hη hε0 y)]
        rw [hpullG]
        simp_rw [hpullF]
        -- Identify `twoParamPairing` on `H_prod` with the iterated integral via `measurePreserving_blockEquiv` + Fubini
        have hseam_eq_gen : ∀ z : SpacetimeN ((m₁ + 1) + (m₂ + 1)),
            seamJoin m₁ m₂
              (stateTubeDiff m₁ η ε (fun k ↦ z (Fin.castAdd (m₂ + 1) (Fin.rev k))))
              (stateTubeDiff m₂ η ε (fun l ↦ z (Fin.natAdd (m₁ + 1) l))) =
            genTubeDiff (m₁ + 1 + m₂) (twoParamIm (m₁ + 1 + m₂) i₀ η ε (2 * ε))
              (fun k ↦ z (Fin.cast hcast_n.symm k)) := by
          intro z; funext j μ
          unfold seamJoin genTubeDiff twoParamIm
          by_cases hj1 : j.1 < m₁
          · have hji0 : j ≠ i₀ := fun h ↦ by have := congrArg Fin.val h; dsimp [i₀] at this; omega
            simp only [hj1, hji0, ↓reduceDIte, ↓reduceIte]
            let idx : Fin m₁ := ⟨m₁ - (j.1 + 1), by omega⟩
            have hidx_eq : (⟨m₁ - j.1, by omega⟩ : Fin (m₁ + 1)) = idx.succ := by
              ext; dsimp [idx]; omega
            rw [hidx_eq]
            dsimp [stateTubeDiff, minkowskiTubeDiff]
            have hrev1 : Fin.castAdd (m₂ + 1) (Fin.rev idx.succ) = Fin.cast hcast_n.symm j.castSucc := by
              ext; simp [Fin.rev, idx]; omega
            have hrev0 : Fin.castAdd (m₂ + 1) (Fin.rev idx.castSucc) = Fin.cast hcast_n.symm j.succ := by
              ext; simp [Fin.rev, idx]; omega
            rw [hrev1, hrev0]; simp; ring
          · by_cases hj2 : j.1 = m₁
            · have hji0 : j = i₀ := Fin.ext hj2
              rw [dite_eq_right hj1, dite_eq_left hj2, ite_eq_left hji0]
              dsimp [stateTubeDiff]
              have hrev0 : Fin.castAdd (m₂ + 1) (Fin.rev (0 : Fin (m₁ + 1))) =
                  Fin.cast hcast_n.symm j.castSucc := by
                ext; simp [Fin.rev, hj2]
              have hnat0 : Fin.natAdd (m₁ + 1) (0 : Fin (m₂ + 1)) =
                  Fin.cast hcast_n.symm j.succ := by
                ext; simp [hj2]
              rw [hrev0, hnat0]; simp; ring
            · have hji0 : j ≠ i₀ := fun h ↦ hj2 (congrArg Fin.val h)
              simp only [hj1, hj2, hji0, ↓reduceDIte, ↓reduceIte]
              let l : Fin m₂ := ⟨j.1 - (m₁ + 1), by omega⟩
              have hidx_eq : (⟨j.1 - m₁, by omega⟩ : Fin (m₂ + 1)) = l.succ := by
                ext; dsimp [l]; omega
              rw [hidx_eq]
              dsimp [stateTubeDiff, minkowskiTubeDiff]
              have hnat1 : Fin.natAdd (m₁ + 1) l.succ = Fin.cast hcast_n.symm j.succ := by
                ext; simp [l]; omega
              have hnat0 : Fin.natAdd (m₁ + 1) l.castSucc = Fin.cast hcast_n.symm j.castSucc := by
                ext; simp [l]; omega
              rw [hnat1, hnat0]; simp
        -- Check `twoParamPairing` equals integral over `z : SpacetimeN ((m₁ + 1) + (m₂ + 1))`
        have hcast_mp : MeasurePreserving
            (MeasurableEquiv.piCongrLeft (fun _ : Fin ((m₁ + 1 + m₂) + 1) ↦ Spacetime4)
              (finCongr hcast_n)) volume volume :=
          volume_measurePreserving_piCongrLeft _ (finCongr hcast_n)
        have h2p_eq : twoParamPairing (m₁ + 1 + m₂) i₀ T_tot η ε (2 * ε) H_prod =
            ∫ z : SpacetimeN ((m₁ + 1) + (m₂ + 1)),
              star (F (fun k ↦ z (Fin.castAdd (m₂ + 1) (Fin.rev k)))) *
                G (fun l ↦ z (Fin.natAdd (m₁ + 1) l)) *
                T_tot (seamJoin m₁ m₂
                  (stateTubeDiff m₁ η ε (fun k ↦ z (Fin.castAdd (m₂ + 1) (Fin.rev k))))
                  (stateTubeDiff m₂ η ε (fun l ↦ z (Fin.natAdd (m₁ + 1) l)))) := by
          unfold twoParamPairing genTubePairing
          rw [← hcast_mp.integral_comp' (fun w : SpacetimeN ((m₁ + 1 + m₂) + 1) ↦
            H_prod w * T_tot (genTubeDiff (m₁ + 1 + m₂) (twoParamIm (m₁ + 1 + m₂) i₀ η ε (2 * ε)) w))]
          refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
          have hpi_app : (MeasurableEquiv.piCongrLeft (fun _ : Fin ((m₁ + 1 + m₂) + 1) ↦ Spacetime4)
              (finCongr hcast_n)) z = fun k ↦ z (Fin.cast hcast_n.symm k) := by
            funext k; simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, finCongr]
          dsimp only; rw [hpi_app, ← hseam_eq_gen z]
          have hH_val : H_prod (fun k ↦ z (Fin.cast hcast_n.symm k)) =
              schwartzStarRevProd (m₁ + 1) (m₂ + 1) F G z := by
            dsimp only [H_prod]; rw [schwartzCastN_apply]; congr 1
          rw [hH_val, schwartzStarRevProd_apply]; rfl
        -- Integrability of the joint integrand on `SpacetimeN ((m₁ + 1) + (m₂ + 1))`
        obtain ⟨Ch, Mh, ph, hCh, hBh⟩ := hTp (4 * R_η) (by positivity)
        have hH_int : Integrable (fun w : SpacetimeN ((m₁ + 1 + m₂) + 1) ↦
            H_prod w * T_tot (genTubeDiff (m₁ + 1 + m₂) (twoParamIm (m₁ + 1 + m₂) i₀ η ε (2 * ε)) w)) volume := by
          -- Directly from polynomial bound on `T_tot` + rapid decay of `H_prod`!
          let deg_tot : ℕ := 4 * ((m₁ + 1 + m₂) + 1) + 1
          let N_tot : ℕ := deg_tot + (m₁ + 1 + m₂) * Mh
          let S_H : ℝ := (2 : ℝ) ^ N_tot * (Finset.Iic ((N_tot, 0) : ℕ × ℕ)).sup
            (schwartzSeminormFamily ℂ (SpacetimeN ((m₁ + 1 + m₂) + 1)) ℂ) H_prod
          let P_g : ℝ := ∏ j : Fin (m₁ + 1 + m₂),
            (coneGap4D (twoParamIm (m₁ + 1 + m₂) i₀ η ε (2 * ε) j)) ^ (-(ph : ℤ))
          have hY_cone : ∀ j : Fin (m₁ + 1 + m₂),
              twoParamIm (m₁ + 1 + m₂) i₀ η ε (2 * ε) j ∈ ForwardCone4D := by
            intro j; dsimp [twoParamIm]
            have hc_pos : 0 < (if j = i₀ then 2 * ε else ε) := by split_ifs <;> positivity
            refine ⟨mul_pos hc_pos hη.1, ?_⟩
            have hsq : minkowskiSq4 ((if j = i₀ then 2 * ε else ε) • η) =
                (if j = i₀ then 2 * ε else ε) ^ 2 * minkowskiSq4 η := by unfold minkowskiSq4; dsimp; ring
            rw [hsq]; exact mul_pos (sq_pos_of_pos hc_pos) hη.2
          have hY_norm : ∀ j : Fin (m₁ + 1 + m₂),
              ‖twoParamIm (m₁ + 1 + m₂) i₀ η ε (2 * ε) j‖ ≤ 4 * R_η := by
            intro j; dsimp [twoParamIm]; rw [norm_smul, Real.norm_eq_abs]
            split_ifs
            · rw [abs_of_pos (by positivity)]; linarith [norm_nonneg η]
            · rw [abs_of_pos hε0]; linarith [norm_nonneg η]
          have hPg_nn : 0 ≤ P_g := Finset.prod_nonneg fun j _ ↦ by
            have := coneGap4D_pos (hY_cone j); positivity
          let coef_H : ℝ := Ch * (2 + 4 * R_η) ^ ((m₁ + 1 + m₂) * Mh) * P_g * S_H
          have hmap_w : Continuous (genTubeDiff (m₁ + 1 + m₂) (twoParamIm (m₁ + 1 + m₂) i₀ η ε (2 * ε))) := by
            refine continuous_pi fun j ↦ continuous_pi fun μ ↦ ?_; unfold genTubeDiff; fun_prop
          have hcont_w : Continuous (fun w : SpacetimeN ((m₁ + 1 + m₂) + 1) ↦
              H_prod w * T_tot (genTubeDiff (m₁ + 1 + m₂) (twoParamIm (m₁ + 1 + m₂) i₀ η ε (2 * ε)) w)) :=
            H_prod.continuous.mul (hTh.continuousOn.comp_continuous hmap_w fun w ↦ by
              rw [Set.mem_ofPred_eq]
              intro j
              have him : imVec4 (genTubeDiff (m₁ + 1 + m₂) (twoParamIm (m₁ + 1 + m₂) i₀ η ε (2 * ε)) w j) =
                  twoParamIm (m₁ + 1 + m₂) i₀ η ε (2 * ε) j := by
                ext μ; simp [imVec4, genTubeDiff]
              rw [him]; exact hY_cone j)
          refine ((integrable_one_add_norm_spN' ((m₁ + 1 + m₂) + 1)).const_mul coef_H).mono'
            hcont_w.aestronglyMeasurable (Eventually.of_forall fun w ↦ ?_)
          rw [norm_mul]
          have him_w : ∀ j, imVec4 (genTubeDiff (m₁ + 1 + m₂) (twoParamIm (m₁ + 1 + m₂) i₀ η ε (2 * ε)) w j) =
              twoParamIm (m₁ + 1 + m₂) i₀ η ε (2 * ε) j := fun j ↦ by ext μ; simp [imVec4, genTubeDiff]
          have h0 := hBh _ (fun j ↦ by rw [him_w]; exact hY_cone j)
            (fun j ↦ by rw [him_w]; exact hY_norm j)
          simp_rw [him_w] at h0
          have hpn : (∏ j : Fin (m₁ + 1 + m₂),
                (1 + ‖genTubeDiff (m₁ + 1 + m₂) (twoParamIm (m₁ + 1 + m₂) i₀ η ε (2 * ε)) w j‖) ^ Mh) ≤
              (2 + 4 * R_η) ^ ((m₁ + 1 + m₂) * Mh) * (1 + ‖w‖) ^ ((m₁ + 1 + m₂) * Mh) := by
            have hj_le : ∀ j, 1 + ‖genTubeDiff (m₁ + 1 + m₂) (twoParamIm (m₁ + 1 + m₂) i₀ η ε (2 * ε)) w j‖ ≤
                (2 + 4 * R_η) * (1 + ‖w‖) := by
              intro j
              have hle : ‖genTubeDiff (m₁ + 1 + m₂) (twoParamIm (m₁ + 1 + m₂) i₀ η ε (2 * ε)) w j‖ ≤
                  2 * ‖w‖ + 4 * R_η := by
                rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro μ; dsimp [genTubeDiff]
                have hw1 : |w j.succ μ| ≤ ‖w‖ := (norm_le_pi_norm _ μ).trans (norm_le_pi_norm w _)
                have hw2 : |w j.castSucc μ| ≤ ‖w‖ := (norm_le_pi_norm _ μ).trans (norm_le_pi_norm w _)
                have hYμ : |twoParamIm (m₁ + 1 + m₂) i₀ η ε (2 * ε) j μ| ≤ 4 * R_η :=
                  (norm_le_pi_norm _ μ).trans (hY_norm j)
                calc ‖((w j.succ μ - w j.castSucc μ : ℝ) : ℂ) + Complex.I * (_ : ℂ)‖
                    ≤ |w j.succ μ - w j.castSucc μ| + |twoParamIm (m₁ + 1 + m₂) i₀ η ε (2 * ε) j μ| := by
                      refine (norm_add_le _ _).trans_eq ?_
                      rw [Complex.norm_real, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
                        Real.norm_eq_abs, Real.norm_eq_abs]
                  _ ≤ 2 * ‖w‖ + 4 * R_η := by linarith [abs_sub (w j.succ μ) (w j.castSucc μ)]
              nlinarith [norm_nonneg w]
            calc (∏ j : Fin (m₁ + 1 + m₂), (1 + ‖genTubeDiff _ _ w j‖) ^ Mh)
                ≤ ∏ _j : Fin (m₁ + 1 + m₂), ((2 + 4 * R_η) * (1 + ‖w‖)) ^ Mh :=
                  finset_prod_le_prod_nn' (fun _ _ ↦ by positivity) fun j _ ↦
                    pow_le_pow_left₀ (by positivity) (hj_le j) Mh
              _ = _ := by
                  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul,
                    mul_comm Mh (m₁ + 1 + m₂), mul_pow]
          have hT_le : ‖T_tot (genTubeDiff (m₁ + 1 + m₂) (twoParamIm (m₁ + 1 + m₂) i₀ η ε (2 * ε)) w)‖ ≤
              (Ch * (2 + 4 * R_η) ^ ((m₁ + 1 + m₂) * Mh) * P_g) * (1 + ‖w‖) ^ ((m₁ + 1 + m₂) * Mh) := by
            calc ‖T_tot _‖ ≤ Ch * ((2 + 4 * R_η) ^ ((m₁ + 1 + m₂) * Mh) * (1 + ‖w‖) ^ ((m₁ + 1 + m₂) * Mh)) * P_g :=
                  h0.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpn hCh) hPg_nn)
              _ = _ := by ring
          have hSH := schwartz_one_add_pow_mul_le' N_tot H_prod w
          have h1w : 0 < 1 + ‖w‖ := by positivity
          have hH_le : ‖H_prod w‖ * (1 + ‖w‖) ^ ((m₁ + 1 + m₂) * Mh) ≤ S_H * (1 + ‖w‖) ^ (-(deg_tot : ℝ)) := by
            rw [Real.rpow_neg h1w.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (pow_pos h1w deg_tot)]
            have heq : ‖H_prod w‖ * (1 + ‖w‖) ^ ((m₁ + 1 + m₂) * Mh) * (1 + ‖w‖) ^ deg_tot =
                (1 + ‖w‖) ^ N_tot * ‖H_prod w‖ := by dsimp [N_tot]; rw [pow_add]; ring
            rw [heq]; exact hSH
          calc ‖H_prod w‖ * ‖T_tot _‖
              ≤ ‖H_prod w‖ * ((Ch * (2 + 4 * R_η) ^ ((m₁ + 1 + m₂) * Mh) * P_g) * (1 + ‖w‖) ^ ((m₁ + 1 + m₂) * Mh)) :=
                mul_le_mul_of_nonneg_left hT_le (norm_nonneg _)
            _ = (Ch * (2 + 4 * R_η) ^ ((m₁ + 1 + m₂) * Mh) * P_g) * (‖H_prod w‖ * (1 + ‖w‖) ^ ((m₁ + 1 + m₂) * Mh)) := by ring
            _ ≤ (Ch * (2 + 4 * R_η) ^ ((m₁ + 1 + m₂) * Mh) * P_g) * (S_H * (1 + ‖w‖) ^ (-(deg_tot : ℝ))) :=
                mul_le_mul_of_nonneg_left hH_le (by positivity)
            _ = coef_H * (1 + ‖w‖) ^ (-(deg_tot : ℝ)) := by dsimp [coef_H]; ring
        -- Apply Fubini (`integral_prod_symm`) via `measurePreserving_blockEquiv`!
        let f_prod : SpacetimeN (m₁ + 1) × SpacetimeN (m₂ + 1) → ℂ := fun p ↦
          star (F (fun k ↦ p.1 (Fin.rev k))) * G p.2 *
            T_tot (seamJoin m₁ m₂
              (stateTubeDiff m₁ η ε (fun k ↦ p.1 (Fin.rev k)))
              (stateTubeDiff m₂ η ε p.2))
        have hf_prod_eq_comp : (fun z : SpacetimeN ((m₁ + 1) + (m₂ + 1)) ↦
              f_prod (blockEquiv Spacetime4 (m₁ + 1) (m₂ + 1) z)) =
            fun z ↦ (H_prod ((MeasurableEquiv.piCongrLeft
              (fun _ : Fin ((m₁ + 1 + m₂) + 1) ↦ Spacetime4) (finCongr hcast_n)) z) *
              T_tot (genTubeDiff (m₁ + 1 + m₂) (twoParamIm (m₁ + 1 + m₂) i₀ η ε (2 * ε))
                ((MeasurableEquiv.piCongrLeft
                  (fun _ : Fin ((m₁ + 1 + m₂) + 1) ↦ Spacetime4) (finCongr hcast_n)) z))) := by
          funext z
          have hpi_app : (MeasurableEquiv.piCongrLeft (fun _ : Fin ((m₁ + 1 + m₂) + 1) ↦ Spacetime4)
              (finCongr hcast_n)) z = fun k ↦ z (Fin.cast hcast_n.symm k) := by
            funext k; simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, finCongr]
          have hH_val : H_prod (fun k ↦ z (Fin.cast hcast_n.symm k)) =
              schwartzStarRevProd (m₁ + 1) (m₂ + 1) F G z := by
            dsimp only [H_prod]; rw [schwartzCastN_apply]; congr 1
          rw [hpi_app, hH_val, ← hseam_eq_gen z, schwartzStarRevProd_apply]
          rfl
        have hf_prod_int : Integrable f_prod volume := by
          rw [← (measurePreserving_blockEquiv Spacetime4 (m₁ + 1) (m₂ + 1)).integrable_comp_emb
            (blockEquiv Spacetime4 (m₁ + 1) (m₂ + 1)).measurableEmbedding]
          change Integrable (fun z ↦ f_prod (blockEquiv Spacetime4 (m₁ + 1) (m₂ + 1) z)) volume
          rw [hf_prod_eq_comp]
          exact hcast_mp.integrable_comp_emb
            (MeasurableEquiv.piCongrLeft _ (finCongr hcast_n)).measurableEmbedding |>.mpr hH_int
        rw [h2p_eq]
        have hblk := ((measurePreserving_blockEquiv Spacetime4 (m₁ + 1) (m₂ + 1)).integral_comp' f_prod).trans
          (integral_prod_symm f_prod hf_prod_int)
        change _ = ∫ z, f_prod (blockEquiv Spacetime4 (m₁ + 1) (m₂ + 1) z)
        rw [hblk]
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        dsimp [f_prod]
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun x' ↦ ?_)
        ring
      have hlim_eq := tendsto_nhds_unique (htLHS.congr' hev) htRHS
      -- Finally `boundedImBoundaryWightman ... H_prod = wightmanOfOffDiag ... ((m₁+1)+(m₂+1)) (...)`!
      have hW_def : boundedImBoundaryWightman T_tot hTh hTp η hη H_prod =
          wightmanOfOffDiag hC₀ hlaws ho4 hreal ((m₁ + 1 + m₂) + 1) H_prod := rfl
      rw [hW_def, wightmanOfOffDiag_cast hC₀ hlaws ho4 hreal hcast_n] at hlim_eq
      exact hlim_eq

include ho4 hreal in
/-- **BP1 (`wightmanOfOffDiag_borchersPosDef` — UNCONDITIONAL BORCHERS–WIGHTMAN POSITIVITY):**
    For EVERY family `S` satisfying `1 ≤ C₀`, `OffDiagLimitLaws C₀ S`, `O(4)` invariance `ho4`,
    and reality `hreal`, `wightmanOfOffDiag hC₀ hlaws ho4 hreal` satisfies `BorchersPosDef`
    unconditionally. -/
theorem wightmanOfOffDiag_borchersPosDef :
    BorchersPosDef (wightmanOfOffDiag hC₀ hlaws ho4 hreal) := by
  classical
  let W := wightmanOfOffDiag hC₀ hlaws ho4 hreal
  let Ψ := osWightmanState hC₀ hlaws ho4 hreal
  refine ⟨?_, ?_⟩
  · intro r s F G
    rw [← osWightmanState_inner hC₀ hlaws ho4 hreal s r G F,
      ← osWightmanState_inner hC₀ hlaws ho4 hreal r s F G,
      Complex.star_def, inner_conj_symm]
  · intro φ
    let evalΨ : BorchersAlg →ₗ[ℂ] OSHilbertC (osDataOfOffDiag (hlaws.osHyp hC₀)) :=
      DFinsupp.lsum ℂ fun r ↦ (Ψ r).toLinearMap
    have heval_single : ∀ (r : ℕ) (F : SchwartzMap (SpacetimeN r) ℂ),
        evalΨ (DFinsupp.single r F) = Ψ r F := fun r F ↦ by simp [evalΨ]
    have hφ_sum : φ = ∑ r ∈ φ.support, DFinsupp.single r (φ r) := by
      simpa only [DFinsupp.sum] using (DFinsupp.sum_single (f := φ)).symm
    have hform_eq : borchersForm W φ φ = inner ℂ (evalΨ φ) (evalΨ φ) := by
      -- Expand `borchersForm` directly from its `DFinsupp.sum` definition!
      unfold borchersForm
      simp only [DFinsupp.sum]
      conv_rhs => rw [hφ_sum, map_sum, sum_inner]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [heval_single, heval_single, osWightmanState_inner hC₀ hlaws ho4 hreal r s (φ r) (φ s)]
    have hre : (inner ℂ (evalΨ φ) (evalΨ φ)).re = ‖evalΨ φ‖ ^ 2 :=
      inner_self_eq_norm_sq (𝕜 := ℂ) (evalΨ φ)
    rw [hform_eq, hre]
    exact sq_nonneg _

/-! ## Section 3. Spacetime Translation Intertwining, GNS–OS Linear Isometry `J`, Separability, Spectral Support, and `wightmanTubeOp` (`BP2b`–`BP3`) -/

/-- Slot-0 shift `(z_0 + a, z_1, …, z_m)` on `Fin (m + 1) → Fin 4 → ℂ`. -/
def shiftSlot0 (m : ℕ) (a : Spacetime4) (z : Fin (m + 1) → Fin 4 → ℂ) :
    Fin (m + 1) → Fin 4 → ℂ :=
  Fin.cases (fun μ ↦ z 0 μ + ((a μ : ℝ) : ℂ)) (Fin.tail z)

/-- Slot-0 imaginary time shift `(z_0 + i τ e_0, z_1, …, z_m)`. -/
def shiftImagTime0 (m : ℕ) (τ : ℝ) (z : Fin (m + 1) → Fin 4 → ℂ) :
    Fin (m + 1) → Fin 4 → ℂ :=
  Fin.cases (fun μ ↦ if μ = 0 then z 0 0 + Complex.I * ((τ : ℝ) : ℂ) else z 0 μ) (Fin.tail z)

lemma shiftImagTime0_mem_forwardTube {m : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    {z : Fin (m + 1) → Fin 4 → ℂ} (hz : z ∈ ForwardTubeSet (m + 1)) :
    shiftImagTime0 m τ z ∈ ForwardTubeSet (m + 1) := by
  intro j
  refine Fin.cases ?_ (fun i ↦ hz i.succ) j
  have hz0 := hz 0
  have him : imVec4 (shiftImagTime0 m τ z 0) = imVec4 (z 0) + timeVec τ := by
    funext μ; by_cases hμ : μ = 0 <;> simp [imVec4, shiftImagTime0, timeVec, hμ]
  rw [him]
  refine ⟨by simp [timeVec]; linarith [hz0.1], ?_⟩
  have hmsq : minkowskiSq4 (imVec4 (z 0) + timeVec τ) =
      minkowskiSq4 (imVec4 (z 0)) + τ ^ 2 + 2 * τ * (imVec4 (z 0) 0) := by
    simp [minkowskiSq4, timeVec]; ring
  nlinarith [hz0.1, hz0.2]

include ho4 hreal in
/-- Euclidean semigroup action on `tubeStateKernel`: for `0 < τ`,
    `osSemigroupC D τ (tubeStateKernel m z) = tubeStateKernel m (shiftImagTime0 m τ z)`. -/
theorem osSemigroupC_tubeStateKernel (m : ℕ) {τ : ℝ} (hτ : 0 < τ)
    {z : Fin (m + 1) → Fin 4 → ℂ} (hz : z ∈ ForwardTubeSet (m + 1)) :
    osSemigroupC (osDataOfOffDiag (hlaws.osHyp hC₀)) τ
      (tubeStateKernel hC₀ hlaws ho4 hreal m z) =
      tubeStateKernel hC₀ hlaws ho4 hreal m (shiftImagTime0 m τ z) := by
  let hS := hlaws.osHyp hC₀
  let D := osDataOfOffDiag hS
  have hshift_diff : Differentiable ℂ (shiftImagTime0 m τ) := by
    refine differentiable_pi.mpr fun j ↦ differentiable_pi.mpr fun μ ↦ ?_
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · by_cases hμ : μ = 0
      · subst hμ
        have heq : (fun w : Fin (m + 1) → Fin 4 → ℂ ↦ shiftImagTime0 m τ w 0 0) =
            fun w ↦ w 0 0 + Complex.I * ((τ : ℝ) : ℂ) := funext fun _ ↦ rfl
        rw [heq]
        have h0 : Differentiable ℂ (fun w : Fin (m + 1) → Fin 4 → ℂ ↦ w 0 0) := by
          show Differentiable ℂ ((fun v : Fin 4 → ℂ ↦ v 0) ∘ (fun w : Fin (m + 1) → Fin 4 → ℂ ↦ w 0))
          exact (differentiable_apply (0 : Fin 4)).comp (differentiable_apply (0 : Fin (m + 1)))
        exact h0.add (differentiable_const _)
      · have heq : (fun w : Fin (m + 1) → Fin 4 → ℂ ↦ shiftImagTime0 m τ w 0 μ) =
            fun w ↦ w 0 μ := funext fun w ↦ by simp [shiftImagTime0, hμ]
        rw [heq]
        show Differentiable ℂ ((fun v : Fin 4 → ℂ ↦ v μ) ∘ (fun w : Fin (m + 1) → Fin 4 → ℂ ↦ w 0))
        exact (differentiable_apply μ).comp (differentiable_apply (0 : Fin (m + 1)))
    · show Differentiable ℂ ((fun v : Fin 4 → ℂ ↦ v μ) ∘ (fun w : Fin (m + 1) → Fin 4 → ℂ ↦ w i.succ))
      exact (differentiable_apply μ).comp (differentiable_apply i.succ)
  have hFL : DifferentiableOn ℂ
      (fun p : TP (m + 1) ↦ osSemigroupC D τ (tubeStateKernel hC₀ hlaws ho4 hreal m (unwickTP (m + 1) p)))
      (tubeNarrow (m + 1) 0) :=
    (osSemigroupC D τ).differentiable.comp_differentiableOn
      ((tubeStateKernel_differentiableOn hC₀ hlaws ho4 hreal m).comp
        (differentiable_unwickTP (m + 1)).differentiableOn fun _ hp ↦ unwickTP_mem_forwardTube hp)
  have hFR : DifferentiableOn ℂ
      (fun p : TP (m + 1) ↦ tubeStateKernel hC₀ hlaws ho4 hreal m (shiftImagTime0 m τ (unwickTP (m + 1) p)))
      (tubeNarrow (m + 1) 0) :=
    (tubeStateKernel_differentiableOn hC₀ hlaws ho4 hreal m).comp
      (hshift_diff.comp (differentiable_unwickTP (m + 1))).differentiableOn
      fun _ hp ↦ shiftImagTime0_mem_forwardTube hτ.le (unwickTP_mem_forwardTube hp)
  have hpz : tubeCoord (m + 1) z ∈ tubeNarrow (m + 1) 0 :=
    mem_tubeSet_iff_mem_tubeNarrow_zero.mp (tubeCoord_mem_tubeSet_iff.mpr hz)
  have key := eqOn_tubeNarrow_vec hFL hFR (fun t y ht ↦ ?_) hpz
  · simpa only [unwickTP_tubeCoord] using key
  · let u := statePosCfg 0 t y
    have hu0 : 0 < u 0 0 := by
      have h0 := stateGapT_statePosCfg 0 t y 0
      have : stateGapT 0 u 0 = u 0 0 - 0 := rfl; linarith [ht 0]
    have hu_ord : ∀ i : Fin m, 0 < u i.succ 0 - u i.castSucc 0 := by
      intro i; have hi := gapD_statePosCfg 0 t y i; show 0 < gapD u i; linarith [ht i.succ]
    have hpt : unwickTP (m + 1) (realPt t y) = stateWickDiff m u := by
      rw [← unwickTP_tubeCoord (m + 1) (stateWickDiff m u)]
      congr 1
      rw [tubeCoord_stateWickDiff]
      congr 1
      · funext j; refine Fin.cases ?_ (fun i ↦ ?_) j
        · have h0 := stateGapT_statePosCfg 0 t y 0
          have : stateGapT 0 u 0 = u 0 0 - 0 := rfl; show t 0 = u 0 0; linarith
        · have hi := gapD_statePosCfg 0 t y i; show t i.succ = gapD u i; linarith
      · funext j; exact (stateGapY_statePosCfg 0 t y j).symm
    let u_sh : SpacetimeN (m + 1) := fun k ↦ u k + timeVec τ
    have hsh_eq : shiftImagTime0 m τ (stateWickDiff m u) = stateWickDiff m u_sh := by
      funext j μ
      refine Fin.cases ?_ (fun i ↦ ?_) j
      · by_cases hμ : μ = 0
        · subst hμ; simp [shiftImagTime0, stateWickDiff, u_sh, timeVec]; ring
        · simp [shiftImagTime0, stateWickDiff, u_sh, timeVec, hμ]
      · dsimp [shiftImagTime0, stateWickDiff, wickDiff, u_sh, Fin.tail]
        by_cases hμ : μ = 0 <;> simp [hμ, timeVec]
    rw [hpt, hsh_eq]
    have hp_u : tubeCoord (m + 1) (stateWickDiff m u) ∈ tubeSet (m + 1) 3 := by
      rw [tubeCoord_stateWickDiff, mem_tubeSet_iff_mem_tubeNarrow_zero, realPt_mem_tubeNarrow]
      exact Fin.cases hu0 hu_ord
    obtain ⟨s₀, hs₀, hpN⟩ := exists_pos_mem_tubeNarrow hp_u
    have hpN_sh : tubeCoord (m + 1) (stateWickDiff m u_sh) ∈ tubeNarrow (m + 1) (2 * s₀) := by
      intro j; refine Fin.cases ?_ (fun i ↦ ?_) j
      · have hj0 := hpN 0; rw [tubeCoord_stateWickDiff] at hj0 ⊢
        have him := eucl_im_realPt (stateGapD u) (stateGapY u) 0
        have him' := eucl_im_realPt (stateGapD u_sh) (stateGapY u_sh) 0
        have hre : ((realPt (stateGapD u) (stateGapY u)).1 0).re = u 0 0 := Complex.ofReal_re _
        have hre' : ((realPt (stateGapD u_sh) (stateGapY u_sh)).1 0).re = u 0 0 + τ := by
          dsimp [stateGapD, u_sh, timeVec]; exact Complex.ofReal_re _
        linarith
      · have hji := hpN i.succ; rw [tubeCoord_stateWickDiff] at hji ⊢
        have heq_d : stateGapD u_sh i.succ = stateGapD u i.succ := by
          dsimp [stateGapD, gapD, u_sh, timeVec]; ring
        have heq_y : stateGapY u_sh i.succ = stateGapY u i.succ := by
          funext k; dsimp [stateGapY, gapY, u_sh, timeVec]; ring
        simpa [realPt, heq_d, heq_y] using hji
    have hpos : ∀ j : Fin (m + 1), 0 < stateGapT s₀ u j := by
      intro j; refine Fin.cases ?_ (fun i ↦ ?_) j
      · have hj0 := hpN 0; rw [tubeCoord_stateWickDiff] at hj0
        have him := eucl_im_realPt (stateGapD u) (stateGapY u) 0
        have hre : ((realPt (stateGapD u) (stateGapY u)).1 0).re = u 0 0 := Complex.ofReal_re _
        show 0 < u 0 0 - s₀; linarith
      · have hji := hpN i.succ; rw [tubeCoord_stateWickDiff] at hji
        have him := eucl_im_realPt (stateGapD u) (stateGapY u) i.succ
        have hre : ((realPt (stateGapD u) (stateGapY u)).1 i.succ).re = gapD u i := Complex.ofReal_re _
        show 0 < gapD u i - 2 * s₀; linarith
    have hpos_sh : ∀ j : Fin (m + 1), 0 < stateGapT s₀ u_sh j := by
      intro j; refine Fin.cases ?_ (fun i ↦ ?_) j
      · have h0 := hpos 0; change 0 < u 0 0 - s₀ at h0; show 0 < (u 0 0 + τ) - s₀; linarith
      · have hi := hpos i.succ; change 0 < gapD u i - 2 * s₀ at hi
        show 0 < gapD u_sh i - 2 * s₀
        have hd : gapD u_sh i = gapD u i := by dsimp [gapD, u_sh, timeVec]; ring
        rw [hd]; exact hi
    have hval1 : tubeStateKernel hC₀ hlaws ho4 hreal m (stateWickDiff m u) =
        Vs0 hC₀ hlaws ho4 hreal hs₀ m (realPt (stateGapT s₀ u) (stateGapY u)) := by
      unfold tubeStateKernel
      rw [tubeStateKernelTP_eq_Vs0 hC₀ hlaws ho4 hreal hs₀ m hpN, shiftGapState_tubeCoord_stateWickDiff]
    have hval2 : tubeStateKernel hC₀ hlaws ho4 hreal m (stateWickDiff m u_sh) =
        Vs0 hC₀ hlaws ho4 hreal hs₀ m (realPt (stateGapT s₀ u_sh) (stateGapY u_sh)) := by
      unfold tubeStateKernel
      rw [tubeStateKernelTP_eq_Vs0 hC₀ hlaws ho4 hreal hs₀ m hpN_sh, shiftGapState_tubeCoord_stateWickDiff]
    rw [hval1, hval2]
    have hm_u : realPt (stateGapT s₀ u) (stateGapY u) ∈ tubeSet (m + 1) 3 :=
      mem_tubeSet_iff_mem_tubeNarrow_zero.mpr (realPt_mem_tubeNarrow.mpr hpos)
    have hm_u_sh : realPt (stateGapT s₀ u_sh) (stateGapY u_sh) ∈ tubeSet (m + 1) 3 :=
      mem_tubeSet_iff_mem_tubeNarrow_zero.mpr (realPt_mem_tubeNarrow.mpr hpos_sh)
    have ht1 := ((osSemigroupC D τ).continuous.tendsto _).comp
      (Vs0_tendsto hC₀ hlaws ho4 hreal hs₀ m hm_u)
    have ht2 := Vs0_tendsto hC₀ hlaws ho4 hreal hs₀ m hm_u_sh
    have hev : ∀ n : ℕ,
        osSemigroupC D τ (Vn hS hs₀ m n (realPt (stateGapT s₀ u) (stateGapY u))) =
          Vn hS hs₀ m n (realPt (stateGapT s₀ u_sh) (stateGapY u_sh)) := by
      intro n
      let Λ := bumpLetterM s₀ (rad s₀ n) (rad_pos hs₀ n) (two_rad_le s₀ n)
      have hr1 := datum_cwTube_ofReal_ofReal hC₀ hlaws ho4 (half_pos hs₀) (m + 1)
        (stateLetters s₀ hs₀ m n) (t := stateGapT s₀ u) hpos (stateGapY u)
      have hr2 := datum_cwTube_ofReal_ofReal hC₀ hlaws ho4 (half_pos hs₀) (m + 1)
        (stateLetters s₀ hs₀ m n) (t := stateGapT s₀ u_sh) hpos_sh (stateGapY u_sh)
      change osSemigroupC D τ ((wordSys hS (s₀ / 2)).cwTube tauM (m + 1) (stateLetters s₀ hs₀ m n) _ _) =
        (wordSys hS (s₀ / 2)).cwTube tauM (m + 1) (stateLetters s₀ hs₀ m n) _ _
      dsimp only [realPt]
      rw [hr1, hr2, ← wordSys_vec_shift hS hτ, shiftT_of_nonneg hτ.le]
      congr 1
      have hsl_eq : stateLetters s₀ hs₀ m n = Fin.cons [] (fun _ ↦ [Λ]) := rfl
      rw [hsl_eq, stateWord_wg_eq hS Λ m (stateGapT s₀ u) (stateGapY u) hpos,
        stateWord_wg_eq hS Λ m (stateGapT s₀ u_sh) (stateGapY u_sh) hpos_sh,
        ← PChain.shift_add hτ.le (hpos 0).le]
      have htail_t : Fin.tail (stateGapT s₀ u_sh) = Fin.tail (stateGapT s₀ u) := by
        funext i; dsimp [stateGapT, gapT, gapD, u_sh, timeVec, Fin.tail]; ring
      have htail_y : Fin.tail (stateGapY u_sh) = Fin.tail (stateGapY u) := by
        funext i k; dsimp [stateGapY, gapY, u_sh, timeVec, Fin.tail]; ring
      have hy0 : stateGapY u_sh 0 = stateGapY u 0 := by
        funext k; dsimp [stateGapY, u_sh, timeVec]; ring
      have ht0_eq : τ + stateGapT s₀ u 0 = stateGapT s₀ u_sh 0 := by
        dsimp [stateGapT, u_sh, timeVec]; ring
      rw [htail_t, htail_y, hy0]
      unfold PChain.shift
      dsimp only
      refine PChain.eq_of_f (funext fun k ↦ ?_)
      rw [ht0_eq]
    exact tendsto_nhds_unique ht1 (ht2.congr fun n ↦ (hev n).symm)

include ho4 hreal in
/-- Spatial translation action on `tubeStateKernel`:
    `Cx.map (spaceOp hS s) (tubeStateKernel m z) = tubeStateKernel m (shiftSlot0 m (spaceVec s) z)`. -/
theorem spaceOp_tubeStateKernel (m : ℕ) (s : Fin 3 → ℝ)
    {z : Fin (m + 1) → Fin 4 → ℂ} (hz : z ∈ ForwardTubeSet (m + 1)) :
    Cx.map (spaceOp (hlaws.osHyp hC₀) s) (tubeStateKernel hC₀ hlaws ho4 hreal m z) =
      tubeStateKernel hC₀ hlaws ho4 hreal m (shiftSlot0 m (spaceVec s) z) := by
  let hS := hlaws.osHyp hC₀
  have hsh_mem : ∀ w ∈ ForwardTubeSet (m + 1), shiftSlot0 m (spaceVec s) w ∈ ForwardTubeSet (m + 1) := by
    intro w hw j; refine Fin.cases ?_ (fun i ↦ hw i.succ) j
    have him : imVec4 (shiftSlot0 m (spaceVec s) w 0) = imVec4 (w 0) := by
      funext μ; simp [imVec4, shiftSlot0]
    rw [him]; exact hw 0
  have hsh_diff : Differentiable ℂ (shiftSlot0 m (spaceVec s)) := by
    refine differentiable_pi.mpr fun j ↦ differentiable_pi.mpr fun μ ↦ ?_
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · have h0 : Differentiable ℂ (fun w : Fin (m + 1) → Fin 4 → ℂ ↦ w 0 μ) := by
        show Differentiable ℂ ((fun v : Fin 4 → ℂ ↦ v μ) ∘ (fun w : Fin (m + 1) → Fin 4 → ℂ ↦ w 0))
        exact (differentiable_apply μ).comp (differentiable_apply (0 : Fin (m + 1)))
      exact h0.add (differentiable_const _)
    · show Differentiable ℂ ((fun v : Fin 4 → ℂ ↦ v μ) ∘ (fun w : Fin (m + 1) → Fin 4 → ℂ ↦ w i.succ))
      exact (differentiable_apply μ).comp (differentiable_apply i.succ)
  have hFL : DifferentiableOn ℂ
      (fun p : TP (m + 1) ↦ Cx.map (spaceOp hS s) (tubeStateKernel hC₀ hlaws ho4 hreal m (unwickTP (m + 1) p)))
      (tubeNarrow (m + 1) 0) :=
    (Cx.map (spaceOp hS s)).differentiable.comp_differentiableOn
      ((tubeStateKernel_differentiableOn hC₀ hlaws ho4 hreal m).comp
        (differentiable_unwickTP (m + 1)).differentiableOn fun _ hp ↦ unwickTP_mem_forwardTube hp)
  have hFR : DifferentiableOn ℂ
      (fun p : TP (m + 1) ↦ tubeStateKernel hC₀ hlaws ho4 hreal m (shiftSlot0 m (spaceVec s) (unwickTP (m + 1) p)))
      (tubeNarrow (m + 1) 0) :=
    (tubeStateKernel_differentiableOn hC₀ hlaws ho4 hreal m).comp
      (hsh_diff.comp (differentiable_unwickTP (m + 1))).differentiableOn
      fun _ hp ↦ hsh_mem _ (unwickTP_mem_forwardTube hp)
  have hpz : tubeCoord (m + 1) z ∈ tubeNarrow (m + 1) 0 :=
    mem_tubeSet_iff_mem_tubeNarrow_zero.mp (tubeCoord_mem_tubeSet_iff.mpr hz)
  have key := eqOn_tubeNarrow_vec hFL hFR (fun t y ht ↦ ?_) hpz
  · simpa only [unwickTP_tubeCoord] using key
  · let u := statePosCfg 0 t y
    have hu0 : 0 < u 0 0 := by
      have h0 := stateGapT_statePosCfg 0 t y 0
      have : stateGapT 0 u 0 = u 0 0 - 0 := rfl; linarith [ht 0]
    have hu_ord : ∀ i : Fin m, 0 < u i.succ 0 - u i.castSucc 0 := by
      intro i; have hi := gapD_statePosCfg 0 t y i; show 0 < gapD u i; linarith [ht i.succ]
    have hpt : unwickTP (m + 1) (realPt t y) = stateWickDiff m u := by
      rw [← unwickTP_tubeCoord (m + 1) (stateWickDiff m u)]
      congr 1
      rw [tubeCoord_stateWickDiff]
      congr 1
      · funext j; refine Fin.cases ?_ (fun i ↦ ?_) j
        · have h0 := stateGapT_statePosCfg 0 t y 0
          have : stateGapT 0 u 0 = u 0 0 - 0 := rfl; show t 0 = u 0 0; linarith
        · have hi := gapD_statePosCfg 0 t y i; show t i.succ = gapD u i; linarith
      · funext j; exact (stateGapY_statePosCfg 0 t y j).symm
    let u_sp : SpacetimeN (m + 1) := fun k ↦ u k + spaceVec s
    have hsp_eq : shiftSlot0 m (spaceVec s) (stateWickDiff m u) = stateWickDiff m u_sp := by
      funext j μ; refine Fin.cases ?_ (fun i ↦ ?_) j
      · by_cases hμ : μ = 0
        · subst hμ; simp [shiftSlot0, stateWickDiff, u_sp, spaceVec]
        · simp [shiftSlot0, stateWickDiff, u_sp, spaceVec, hμ]
      · dsimp [shiftSlot0, stateWickDiff, wickDiff, u_sp, Fin.tail]
        by_cases hμ : μ = 0 <;> simp [hμ]
    rw [hpt, hsp_eq]
    have hp_u : tubeCoord (m + 1) (stateWickDiff m u) ∈ tubeSet (m + 1) 3 := by
      rw [tubeCoord_stateWickDiff, mem_tubeSet_iff_mem_tubeNarrow_zero, realPt_mem_tubeNarrow]
      exact Fin.cases hu0 hu_ord
    obtain ⟨s₀, hs₀, hpN⟩ := exists_pos_mem_tubeNarrow hp_u
    have hpN_sp : tubeCoord (m + 1) (stateWickDiff m u_sp) ∈ tubeNarrow (m + 1) (2 * s₀) := by
      intro j
      have hj := hpN j; rw [tubeCoord_stateWickDiff] at hj ⊢
      have him := eucl_im_realPt (stateGapD u) (stateGapY u) j
      have him' := eucl_im_realPt (stateGapD u_sp) (stateGapY u_sp) j
      have hd_eq : stateGapD u_sp j = stateGapD u j := by
        refine Fin.cases ?_ (fun i ↦ ?_) j
        · dsimp [stateGapD, u_sp, spaceVec]; ring
        · dsimp [stateGapD, gapD, u_sp, spaceVec]; ring
      have hre : ((realPt (stateGapD u) (stateGapY u)).1 j).re = stateGapD u j := Complex.ofReal_re _
      have hre' : ((realPt (stateGapD u_sp) (stateGapY u_sp)).1 j).re = stateGapD u_sp j := Complex.ofReal_re _
      linarith
    have hpos : ∀ j : Fin (m + 1), 0 < stateGapT s₀ u j := by
      intro j; refine Fin.cases ?_ (fun i ↦ ?_) j
      · have hj0 := hpN 0; rw [tubeCoord_stateWickDiff] at hj0
        have him := eucl_im_realPt (stateGapD u) (stateGapY u) 0
        have hre : ((realPt (stateGapD u) (stateGapY u)).1 0).re = u 0 0 := Complex.ofReal_re _
        show 0 < u 0 0 - s₀; linarith
      · have hji := hpN i.succ; rw [tubeCoord_stateWickDiff] at hji
        have him := eucl_im_realPt (stateGapD u) (stateGapY u) i.succ
        have hre : ((realPt (stateGapD u) (stateGapY u)).1 i.succ).re = gapD u i := Complex.ofReal_re _
        show 0 < gapD u i - 2 * s₀; linarith
    have hpos_sp : ∀ j : Fin (m + 1), 0 < stateGapT s₀ u_sp j := by
      intro j
      have heq_t : stateGapT s₀ u_sp j = stateGapT s₀ u j := by
        refine Fin.cases ?_ (fun i ↦ ?_) j
        · dsimp [stateGapT, u_sp, spaceVec]; ring
        · dsimp [stateGapT, gapT, gapD, u_sp, spaceVec]; ring
      rw [heq_t]; exact hpos j
    have hval1 : tubeStateKernel hC₀ hlaws ho4 hreal m (stateWickDiff m u) =
        Vs0 hC₀ hlaws ho4 hreal hs₀ m (realPt (stateGapT s₀ u) (stateGapY u)) := by
      unfold tubeStateKernel
      rw [tubeStateKernelTP_eq_Vs0 hC₀ hlaws ho4 hreal hs₀ m hpN, shiftGapState_tubeCoord_stateWickDiff]
    have hval2 : tubeStateKernel hC₀ hlaws ho4 hreal m (stateWickDiff m u_sp) =
        Vs0 hC₀ hlaws ho4 hreal hs₀ m (realPt (stateGapT s₀ u_sp) (stateGapY u_sp)) := by
      unfold tubeStateKernel
      rw [tubeStateKernelTP_eq_Vs0 hC₀ hlaws ho4 hreal hs₀ m hpN_sp, shiftGapState_tubeCoord_stateWickDiff]
    rw [hval1, hval2]
    have hm_u : realPt (stateGapT s₀ u) (stateGapY u) ∈ tubeSet (m + 1) 3 :=
      mem_tubeSet_iff_mem_tubeNarrow_zero.mpr (realPt_mem_tubeNarrow.mpr hpos)
    have hm_u_sp : realPt (stateGapT s₀ u_sp) (stateGapY u_sp) ∈ tubeSet (m + 1) 3 :=
      mem_tubeSet_iff_mem_tubeNarrow_zero.mpr (realPt_mem_tubeNarrow.mpr hpos_sp)
    have ht1 := ((Cx.map (spaceOp hS s)).continuous.tendsto _).comp
      (Vs0_tendsto hC₀ hlaws ho4 hreal hs₀ m hm_u)
    have ht2 := Vs0_tendsto hC₀ hlaws ho4 hreal hs₀ m hm_u_sp
    have hev : ∀ n : ℕ,
        Cx.map (spaceOp hS s) (Vn hS hs₀ m n (realPt (stateGapT s₀ u) (stateGapY u))) =
          Vn hS hs₀ m n (realPt (stateGapT s₀ u_sp) (stateGapY u_sp)) := by
      intro n
      let Λ := bumpLetterM s₀ (rad s₀ n) (rad_pos hs₀ n) (two_rad_le s₀ n)
      have hr1 := datum_cwTube_ofReal_ofReal hC₀ hlaws ho4 (half_pos hs₀) (m + 1)
        (stateLetters s₀ hs₀ m n) (t := stateGapT s₀ u) hpos (stateGapY u)
      have hr2 := datum_cwTube_ofReal_ofReal hC₀ hlaws ho4 (half_pos hs₀) (m + 1)
        (stateLetters s₀ hs₀ m n) (t := stateGapT s₀ u_sp) hpos_sp (stateGapY u_sp)
      change Cx.map (spaceOp hS s) ((wordSys hS (s₀ / 2)).cwTube tauM (m + 1) (stateLetters s₀ hs₀ m n) _ _) =
        (wordSys hS (s₀ / 2)).cwTube tauM (m + 1) (stateLetters s₀ hs₀ m n) _ _
      dsimp only [realPt]
      rw [hr1, hr2, map_spaceOp_chainVec]
      congr 1
      have hsl_eq : stateLetters s₀ hs₀ m n = Fin.cons [] (fun _ ↦ [Λ]) := rfl
      rw [hsl_eq, stateWord_wg_eq hS Λ m (stateGapT s₀ u) (stateGapY u) hpos,
        stateWord_wg_eq hS Λ m (stateGapT s₀ u_sp) (stateGapY u_sp) hpos_sp]
      have htail_t : Fin.tail (stateGapT s₀ u_sp) = Fin.tail (stateGapT s₀ u) := by
        funext i; dsimp [stateGapT, gapT, gapD, u_sp, spaceVec, Fin.tail]; ring
      have htail_y : Fin.tail (stateGapY u_sp) = Fin.tail (stateGapY u) := by
        funext i l; dsimp [stateGapY, gapY, u_sp, spaceVec, Fin.tail]; ring
      rw [htail_t, htail_y]
      unfold PChain.strans PChain.shift
      dsimp only
      refine PChain.eq_of_f (funext fun k ↦ ?_)
      ext v
      dsimp [transFn, shiftFn, stateGapT, stateGapY, u_sp, spaceVec]
      congr 1; funext μ; refine Fin.cases ?_ (fun l ↦ ?_) μ
      · simp [timeVec, spaceVec]
      · simp [timeVec, spaceVec]; ring
    exact tendsto_nhds_unique ht1 (ht2.congr fun n ↦ (hev n).symm)

include ho4 hreal in
/-- Full Minkowski spacetime translation action `stOp` on `tubeStateKernel`:
    `stOp U a (tubeStateKernel m z) = tubeStateKernel m (shiftSlot0 m a z)`. -/
theorem stOp_tubeStateKernel (m : ℕ) (a : Spacetime4)
    {z : Fin (m + 1) → Fin 4 → ℂ} (hz : z ∈ ForwardTubeSet (m + 1)) :
    stOp (osST (osDataOfOffDiag (hlaws.osHyp hC₀)) (spaceOp (hlaws.osHyp hC₀))) a
      (tubeStateKernel hC₀ hlaws ho4 hreal m z) =
      tubeStateKernel hC₀ hlaws ho4 hreal m (shiftSlot0 m a z) := by
  let hS := hlaws.osHyp hC₀
  let D := osDataOfOffDiag hS
  let U := osST D (spaceOp hS)
  have hL := offDiag_spaceTimeLaws hS
  -- Decompose `a = timeVec (a 0) + spaceVec (fun k ↦ a k.succ)`
  let s_a : Fin 3 → ℝ := fun k ↦ a k.succ
  have ha_split : a = timeVec (a 0) + spaceVec s_a := by
    funext μ; refine Fin.cases ?_ (fun k ↦ ?_) μ <;> simp [timeVec, spaceVec, s_a]
  have hsh_comp : ∀ w, shiftSlot0 m a w = shiftSlot0 m (timeVec (a 0)) (shiftSlot0 m (spaceVec s_a) w) := by
    intro w; funext j μ; refine Fin.cases ?_ (fun i ↦ rfl) j
    dsimp [shiftSlot0]; rw [congrFun ha_split μ, Pi.add_apply]; push_cast; ring
  rw [ha_split, stOp_add hL, ContinuousLinearMap.comp_apply,
    show stOp U (spaceVec s_a) = Cx.map (spaceOp hS s_a) by
      refine ContinuousLinearMap.ext fun v ↦ ?_
      show osST D (spaceOp hS) (-(spaceVec s_a 0)) (fun k ↦ spaceVec s_a k.succ) v = _
      have hs_eta : (fun k ↦ spaceVec s_a k.succ) = s_a := funext fun _ ↦ rfl
      rw [spaceVec_time, neg_zero, hs_eta]
      unfold osST
      rw [(osRealTimeLaws_of_hcont D (offDiag_hcont hS)).zero]
      rfl,
    spaceOp_tubeStateKernel hC₀ hlaws ho4 hreal m s_a hz,
    ← ha_split, hsh_comp]
  -- Now prove `stOp U (timeVec t₀) (tubeStateKernel m z') = tubeStateKernel m (shiftSlot0 m (timeVec t₀) z')`
  set z' := shiftSlot0 m (spaceVec s_a) z
  have hz' : z' ∈ ForwardTubeSet (m + 1) := by
    intro j; refine Fin.cases ?_ (fun i ↦ hz i.succ) j
    have him : imVec4 (z' 0) = imVec4 (z 0) := by funext μ; simp [z', imVec4, shiftSlot0]
    rw [him]; exact hz 0
  set t₀ : ℝ := a 0
  -- Check equality by pairing against every `φ ∈ OSHilbertC D` via 1D analytic continuation on `{u : ℂ | 0 < u.re}` (`w = i * u`)!
  suffices hall : ∀ φ : OSHilbertC D,
      inner ℂ φ (stOp U (timeVec t₀) (tubeStateKernel hC₀ hlaws ho4 hreal m z')) =
        inner ℂ φ (tubeStateKernel hC₀ hlaws ho4 hreal m (shiftSlot0 m (timeVec t₀) z')) by
    have hdiff0 : ∀ φ : OSHilbertC D,
        inner ℂ φ (stOp U (timeVec t₀) (tubeStateKernel hC₀ hlaws ho4 hreal m z') -
          tubeStateKernel hC₀ hlaws ho4 hreal m (shiftSlot0 m (timeVec t₀) z')) = 0 := fun φ ↦ by
      rw [inner_sub_right, hall φ, sub_self]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp (hdiff0 _))
  intro φ
  let vz := tubeStateKernel hC₀ hlaws ho4 hreal m z'
  -- On `{u : ℂ | 0 < u.re}`, set `ζ_u : Fin 4 → ℂ := fun μ ↦ if μ = 0 then Complex.I * u else 0`
  -- Then `reVec4 ζ_u = timeVec (-u.im)` and `imVec4 ζ_u = timeVec u.re ∈ ForwardCone4D`!
  let F₁ : ℂ → ℂ := fun u ↦
    inner ℂ φ (osTubeOp hS (timeVec (-u.im)) (timeVec u.re) vz)
  let z_upd : ℂ → (Fin (m + 1) → Fin 4 → ℂ) := fun u ↦
    Fin.cases (fun μ ↦ if μ = 0 then z' 0 0 + Complex.I * u else z' 0 μ) (Fin.tail z')
  let F₂ : ℂ → ℂ := fun u ↦ inner ℂ φ (tubeStateKernel hC₀ hlaws ho4 hreal m (z_upd u))
  have hF₁_diff : DifferentiableOn ℂ F₁ {u : ℂ | 0 < u.re} := by
    intro u (hu : 0 < u.re)
    let ζ₀ : Fin 4 → ℂ := fun μ ↦ if μ = 0 then Complex.I * u else 0
    have hζ₀ : imVec4 ζ₀ ∈ ForwardCone4D := by
      have him : imVec4 ζ₀ = timeVec u.re := by
        funext μ; by_cases hμ : μ = 0 <;> simp [imVec4, ζ₀, timeVec, hμ]
      rw [him]; refine ⟨by simp [timeVec, hu], ?_⟩; unfold minkowskiSq4 timeVec; simp; positivity
    have hd0 := osTubeOp_holomorphic hS ho4 φ vz ζ₀ hζ₀ 0
    have hζ₀0 : ζ₀ 0 = Complex.I * u := by simp [ζ₀]
    rw [hζ₀0] at hd0
    have hlin : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.I * w) u :=
      (differentiableAt_id).const_mul Complex.I
    have hcomp := hd0.comp u hlin
    have heq_fn : (fun w : ℂ ↦ inner ℂ φ
          (osTubeOp hS (reVec4 (Function.update ζ₀ 0 (Complex.I * w)))
            (imVec4 (Function.update ζ₀ 0 (Complex.I * w))) vz)) = F₁ := by
      funext w; dsimp [F₁]
      have hre : reVec4 (Function.update ζ₀ 0 (Complex.I * w)) = timeVec (-w.im) := by
        funext μ; by_cases hμ : μ = 0 <;> simp [reVec4, ζ₀, timeVec, hμ]
      have him : imVec4 (Function.update ζ₀ 0 (Complex.I * w)) = timeVec w.re := by
        funext μ; by_cases hμ : μ = 0 <;> simp [imVec4, ζ₀, timeVec, hμ]
      rw [hre, him]
    have hcomp' : DifferentiableAt ℂ F₁ u := heq_fn ▸ hcomp
    exact hcomp'.differentiableWithinAt
  -- Open neighborhood `{u : ℂ | -δ₀ < u.re}` where `z_upd u ∈ ForwardTubeSet (m + 1)`!
  let δ₀ : ℝ := coneGap4D (imVec4 (z' 0)) / 2
  have hδ₀ : 0 < δ₀ := half_pos (coneGap4D_pos (hz' 0))
  have hz_upd_mem : ∀ u : ℂ, -δ₀ < u.re → z_upd u ∈ ForwardTubeSet (m + 1) := by
    intro u hu j; refine Fin.cases ?_ (fun i ↦ hz' i.succ) j
    have him : imVec4 (z_upd u 0) = imVec4 (z' 0) + timeVec u.re := by
      funext μ; by_cases hμ : μ = 0 <;> simp [imVec4, z_upd, timeVec, hμ]
    rw [him]
    have hgap0 : coneGap4D (imVec4 (z' 0)) =
        imVec4 (z' 0) 0 - Real.sqrt (imVec4 (z' 0) 1 ^ 2 + imVec4 (z' 0) 2 ^ 2 + imVec4 (z' 0) 3 ^ 2) := rfl
    have hnn : 0 ≤ Real.sqrt (imVec4 (z' 0) 1 ^ 2 + imVec4 (z' 0) 2 ^ 2 + imVec4 (z' 0) 3 ^ 2) :=
      Real.sqrt_nonneg _
    have hsq : Real.sqrt (imVec4 (z' 0) 1 ^ 2 + imVec4 (z' 0) 2 ^ 2 + imVec4 (z' 0) 3 ^ 2) ^ 2 =
        imVec4 (z' 0) 1 ^ 2 + imVec4 (z' 0) 2 ^ 2 + imVec4 (z' 0) 3 ^ 2 := Real.sq_sqrt (by positivity)
    have h0_gt : Real.sqrt (imVec4 (z' 0) 1 ^ 2 + imVec4 (z' 0) 2 ^ 2 + imVec4 (z' 0) 3 ^ 2) + δ₀ <
        imVec4 (z' 0) 0 + u.re := by dsimp [δ₀] at hu ⊢; linarith
    refine ⟨by simp [timeVec]; linarith, ?_⟩
    unfold minkowskiSq4 timeVec; simp
    nlinarith [sq_nonneg (imVec4 (z' 0) 0 + u.re - Real.sqrt (imVec4 (z' 0) 1 ^ 2 + imVec4 (z' 0) 2 ^ 2 + imVec4 (z' 0) 3 ^ 2))]
  have hz_upd_diff : Differentiable ℂ z_upd := by
    refine differentiable_pi.mpr fun j ↦ differentiable_pi.mpr fun μ ↦ ?_
    refine Fin.cases ?_ (fun i ↦ differentiable_const _) j
    by_cases hμ : μ = 0
    · subst hμ
      have heq : (fun u : ℂ ↦ z_upd u 0 0) = fun u ↦ z' 0 0 + Complex.I * u := funext fun _ ↦ rfl
      rw [heq]; exact (differentiable_const _).add (differentiable_id.const_mul _)
    · have heq : (fun u : ℂ ↦ z_upd u 0 μ) = fun _ ↦ z' 0 μ := funext fun _ ↦ by simp [z_upd, hμ]
      rw [heq]; exact differentiable_const _
  have hF₂_diff_wide : DifferentiableOn ℂ F₂ {u : ℂ | -δ₀ < u.re} :=
    (innerSL ℂ φ).differentiable.comp_differentiableOn
      ((tubeStateKernel_differentiableOn hC₀ hlaws ho4 hreal m).comp
        hz_upd_diff.differentiableOn fun u hu ↦ hz_upd_mem u hu)
  have hF₂_diff : DifferentiableOn ℂ F₂ {u : ℂ | 0 < u.re} :=
    hF₂_diff_wide.mono fun u (hu : 0 < u.re) ↦ by show -δ₀ < u.re; linarith
  have hF_eq : ∀ u : ℂ, 0 < u.re → F₁ u = F₂ u := fun u hu ↦ by
    refine eq_of_eq_ofReal_pos hF₁_diff hF₂_diff (fun τ hτ ↦ ?_) hu
    dsimp [F₁, F₂]
    simp only [Complex.ofReal_im, neg_zero, timeVec_zero, Complex.ofReal_re]
    rw [osTubeOp_timeAxis_eq_osSemigroup hS ho4 hτ.le]
    change inner ℂ φ (osSemigroupC D τ vz) = _
    rw [osSemigroupC_tubeStateKernel hC₀ hlaws ho4 hreal m hτ hz']
    rfl
  -- Send `ε → 0⁺` at `u = ε - I * t₀` (`-u.im = t₀`, `u.re = ε > 0`)!
  let u_pt : ℝ → ℂ := fun ε ↦ ((ε : ℝ) : ℂ) - Complex.I * ((t₀ : ℝ) : ℂ)
  have ht1 : Tendsto (fun ε : ℝ ↦ F₁ (u_pt ε)) (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 (inner ℂ φ (stOp U (timeVec t₀) vz))) := by
    have hwc := osTubeOp_weak_continuous hS ho4 φ vz
    have h0_cone : (0 : Spacetime4) ∈ ClosedForwardCone4D := ⟨le_rfl, by simp [minkowskiSq4]⟩
    have hc_arg : Continuous (fun ε : ℝ ↦
        (timeVec t₀, (⟨timeVec (max ε 0), by
          refine ⟨by simp [timeVec], ?_⟩
          unfold minkowskiSq4 timeVec; simp⟩ :
          {y : Spacetime4 // y ∈ ClosedForwardCone4D}))) := by
      refine Continuous.prodMk continuous_const (Continuous.subtype_mk ?_ _)
      exact continuous_timeVec.comp (continuous_id.max continuous_const)
    have hlim0 := (hwc.comp hc_arg).continuousAt (x := (0 : ℝ)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simp only [Function.comp_apply, max_self, timeVec_zero, osTubeOp_real] at hlim0
    refine hlim0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    dsimp only [Function.comp_apply, F₁]
    have him : -(u_pt ε).im = t₀ := by simp [u_pt]
    have hre : (u_pt ε).re = max ε 0 := by simp [u_pt, max_eq_left hε.le]
    rw [him, hre]
  have ht2 : Tendsto (fun ε : ℝ ↦ F₂ (u_pt ε)) (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 (inner ℂ φ (tubeStateKernel hC₀ hlaws ho4 hreal m (shiftSlot0 m (timeVec t₀) z')))) := by
    have hu0_mem : -δ₀ < (u_pt 0).re := by simp [u_pt]; linarith
    have hopen_wide : IsOpen {u : ℂ | -δ₀ < u.re} := isOpen_lt continuous_const Complex.continuous_re
    have hcF₂ : ContinuousAt F₂ (u_pt 0) :=
      (hF₂_diff_wide.continuousOn.continuousAt (hopen_wide.mem_nhds hu0_mem))
    have hcu : Continuous u_pt := by dsimp [u_pt]; fun_prop
    have hlim := (hcF₂.comp hcu.continuousAt).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    have hz0_eq : z_upd (u_pt 0) = shiftSlot0 m (timeVec t₀) z' := by
      funext j μ; refine Fin.cases ?_ (fun i ↦ rfl) j
      by_cases hμ : μ = 0
      · subst hμ; simp [z_upd, u_pt, shiftSlot0, timeVec, ← mul_assoc]
      · simp [z_upd, shiftSlot0, timeVec, hμ]
    have hF₂0 : F₂ (u_pt 0) =
        inner ℂ φ (tubeStateKernel hC₀ hlaws ho4 hreal m (shiftSlot0 m (timeVec t₀) z')) := by
      dsimp only [F₂]; rw [hz0_eq]
    simpa only [Function.comp_def, hF₂0] using hlim
  have hev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), F₁ (u_pt ε) = F₂ (u_pt ε) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact hF_eq (u_pt ε) (by simp [u_pt, hε])
  exact tendsto_nhds_unique (ht1.congr' hev) ht2

include ho4 hreal in
/-- **SPACETIME TRANSLATION COVARIANCE OF `osWightmanState` (`BP2`, `osWightmanState_shift`):** -/
theorem osWightmanState_shift (r : ℕ) (a : Spacetime4) (F : SchwartzMap (SpacetimeN r) ℂ) :
    osWightmanState hC₀ hlaws ho4 hreal r (schwartzShiftN r a F) =
      stOp (osST (osDataOfOffDiag (hlaws.osHyp hC₀)) (spaceOp (hlaws.osHyp hC₀))) a
        (osWightmanState hC₀ hlaws ho4 hreal r F) := by
  let hS := hlaws.osHyp hC₀
  let U := osST (osDataOfOffDiag hS) (spaceOp hS)
  have hL := offDiag_spaceTimeLaws hS
  rcases r with _ | m
  · rw [osWightmanState_zero, osWightmanState_zero, map_smul, stOp_vacuum hL]
    congr 1
    exact congrArg F (Subsingleton.elim _ 0)
  · change osWightmanStateSucc hC₀ hlaws ho4 hreal m (schwartzShiftN (m + 1) a F) =
      stOp U a (osWightmanStateSucc hC₀ hlaws ho4 hreal m F)
    have htL := tendsto_stateTubePairing_osWightmanStateSucc hC₀ hlaws ho4 hreal m
      (schwartzShiftN (m + 1) a F)
    have htR := ((stOp U a).continuous.tendsto _).comp
      (tendsto_stateTubePairing_osWightmanStateSucc hC₀ hlaws ho4 hreal m F)
    let η := timeAxisEta
    have hη := timeAxisEta_mem_forwardCone4D
    let R_η : ℝ := 4 * (1 + ‖η‖)
    have hR_pos : 0 < R_η := by dsimp [R_η]; positivity
    obtain ⟨C, M, p, hC, hB⟩ := tubeStateKernel_poly_le hC₀ hlaws ho4 hreal m R_η hR_pos
    have hev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
        stateTubePairing hC₀ hlaws ho4 hreal m η ε (schwartzShiftN (m + 1) a F) =
          stOp U a (stateTubePairing hC₀ hlaws ho4 hreal m η ε F) := by
      filter_upwards [inter_mem (nhdsWithin_le_nhds (Iio_mem_nhds one_pos)) self_mem_nhdsWithin] with ε hε
      have hε1 : ε < 1 := hε.1
      have hεR : ε * ‖η‖ ≤ R_η := by dsimp [R_η]; nlinarith [norm_nonneg η]
      have hint := (integrable_and_norm_stateTubePairing_le hC₀ hlaws ho4 hreal m hR_pos hC hB hη hε.2 hεR F).1
      unfold stateTubePairing
      rw [← (stOp U a).integral_comp_comm hint]
      let aN : SpacetimeN (m + 1) := fun _ ↦ a
      have hc := integral_add_right_eq_self (μ := (volume : Measure (SpacetimeN (m + 1))))
        (fun y : SpacetimeN (m + 1) ↦
          (schwartzShiftN (m + 1) a F) y •
            tubeStateKernel hC₀ hlaws ho4 hreal m (stateTubeDiff m η ε y)) aN
      rw [← hc]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      have hF : (schwartzShiftN (m + 1) a F) (x + aN) = F x := by
        change F ((x + aN) - aN) = F x; rw [add_sub_cancel_right]
      have hdiff : stateTubeDiff m η ε (x + aN) = shiftSlot0 m a (stateTubeDiff m η ε x) := by
        funext j μ; refine Fin.cases ?_ (fun i ↦ ?_) j
        · dsimp [stateTubeDiff, shiftSlot0, aN]; push_cast; ring
        · dsimp [stateTubeDiff, shiftSlot0, minkowskiTubeDiff, aN, Fin.tail]; push_cast; ring
      rw [hF, hdiff, map_smul, stOp_tubeStateKernel hC₀ hlaws ho4 hreal m a
        (stateTubeDiff_mem_forwardTube hη hε.2 x)]
    exact tendsto_nhds_unique htL (htR.congr' (hev.mono fun _ h ↦ h.symm))

include ho4 hreal in
private def osBorchersEval :
    BorchersAlg →ₗ[ℂ] OSHilbertC (osDataOfOffDiag (hlaws.osHyp hC₀)) :=
  DFinsupp.lsum ℂ fun r ↦ (osWightmanState hC₀ hlaws ho4 hreal r).toLinearMap

include ho4 hreal in
private lemma osBorchersEval_single (r : ℕ) (F : SchwartzMap (SpacetimeN r) ℂ) :
    osBorchersEval hC₀ hlaws ho4 hreal (DFinsupp.single r F) =
      osWightmanState hC₀ hlaws ho4 hreal r F := by
  unfold osBorchersEval
  simp

include ho4 hreal in
private lemma denseRange_wightmanGNSEmbed' :
    DenseRange (wightmanGNSEmbed (wightmanOfOffDiag hC₀ hlaws ho4 hreal)
      (wightmanOfOffDiag_borchersPosDef hC₀ hlaws ho4 hreal)) := by
  let W := wightmanOfOffDiag hC₀ hlaws ho4 hreal
  let hpos := wightmanOfOffDiag_borchersPosDef hC₀ hlaws ho4 hreal
  refine (UniformSpace.Completion.denseRange_coe (α := BorchersQuot W hpos)).mono ?_
  rintro _ ⟨q, rfl⟩
  exact Quotient.inductionOn' q fun φ ↦ ⟨φ, rfl⟩

include ho4 hreal in
private lemma norm_osBorchersEval_eq (φ : BorchersAlg) :
    ‖osBorchersEval hC₀ hlaws ho4 hreal φ‖ =
      ‖wightmanGNSEmbed (wightmanOfOffDiag hC₀ hlaws ho4 hreal)
        (wightmanOfOffDiag_borchersPosDef hC₀ hlaws ho4 hreal) φ‖ := by
  classical
  let W := wightmanOfOffDiag hC₀ hlaws ho4 hreal
  let hpos := wightmanOfOffDiag_borchersPosDef hC₀ hlaws ho4 hreal
  let evalΨ := osBorchersEval hC₀ hlaws ho4 hreal
  have hφ : φ = ∑ r ∈ φ.support, DFinsupp.single r (φ r) := by
    simpa only [DFinsupp.sum] using (DFinsupp.sum_single (f := φ)).symm
  have hform_eq : inner ℂ (evalΨ φ) (evalΨ φ) = borchersForm W φ φ := by
    unfold borchersForm; simp only [DFinsupp.sum]
    conv_lhs => rw [hφ, map_sum, sum_inner]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [osBorchersEval_single, osBorchersEval_single,
      osWightmanState_inner hC₀ hlaws ho4 hreal r s (φ r) (φ s)]
  have hsq : ‖evalΨ φ‖ ^ 2 = ‖wightmanGNSEmbed W hpos φ‖ ^ 2 := by
    have h1 : (inner ℂ (evalΨ φ) (evalΨ φ)).re = ‖evalΨ φ‖ ^ 2 :=
      inner_self_eq_norm_sq (𝕜 := ℂ) (evalΨ φ)
    rw [hform_eq] at h1
    exact h1.symm.trans (wightmanGNSEmbed_norm_sq W hpos φ).symm
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

include ho4 hreal in
/-- **CANONICAL GNS-TO-OS LINEAR ISOMETRY `wightmanGNS_isometry_to_OSHilbertC` (`BP2`):** -/
def wightmanGNS_isometry_to_OSHilbertC :
    wightmanGNSHilbert (wightmanOfOffDiag hC₀ hlaws ho4 hreal)
      (wightmanOfOffDiag_borchersPosDef hC₀ hlaws ho4 hreal) →ₗᵢ[ℂ]
      OSHilbertC (osDataOfOffDiag (hlaws.osHyp hC₀)) :=
  (osBorchersEval hC₀ hlaws ho4 hreal).extendOfIsometry
    (e := wightmanGNSEmbed (wightmanOfOffDiag hC₀ hlaws ho4 hreal)
      (wightmanOfOffDiag_borchersPosDef hC₀ hlaws ho4 hreal))
    (denseRange_wightmanGNSEmbed' hC₀ hlaws ho4 hreal)
    (norm_osBorchersEval_eq hC₀ hlaws ho4 hreal)

include ho4 hreal in
theorem wightmanGNS_isometry_state (r : ℕ) (F : SchwartzMap (SpacetimeN r) ℂ) :
    wightmanGNS_isometry_to_OSHilbertC hC₀ hlaws ho4 hreal
      (wightmanGNSState (wightmanOfOffDiag hC₀ hlaws ho4 hreal)
        (wightmanOfOffDiag_borchersPosDef hC₀ hlaws ho4 hreal) r F) =
      osWightmanState hC₀ hlaws ho4 hreal r F := by
  change (osBorchersEval hC₀ hlaws ho4 hreal).extendOfIsometry
    (denseRange_wightmanGNSEmbed' hC₀ hlaws ho4 hreal)
    (norm_osBorchersEval_eq hC₀ hlaws ho4 hreal)
    (wightmanGNSEmbed _ _ (DFinsupp.single r F)) = _
  rw [LinearMap.extendOfIsometry_eq]
  exact osBorchersEval_single hC₀ hlaws ho4 hreal r F

include ho4 hreal in
theorem wightmanGNS_isometry_vacuum :
    wightmanGNS_isometry_to_OSHilbertC hC₀ hlaws ho4 hreal
      (wightmanGNSVacuum (wightmanOfOffDiag hC₀ hlaws ho4 hreal)
        (wightmanOfOffDiag_borchersPosDef hC₀ hlaws ho4 hreal)) =
      osVacuumC (osDataOfOffDiag (hlaws.osHyp hC₀)) := by
  have h := wightmanGNS_isometry_state hC₀ hlaws ho4 hreal 0 vacTest0
  rw [osWightmanState_zero, vacTest0_apply, one_smul] at h
  exact h

include ho4 hreal in
/-- `J` intertwines `wightmanGNSPoincare ⟨a, 1⟩` with `stOp U a` on the entire GNS Hilbert space! -/
theorem wightmanGNS_isometry_intertwines_trans (a : Spacetime4)
    (ψ : wightmanGNSHilbert (wightmanOfOffDiag hC₀ hlaws ho4 hreal)
      (wightmanOfOffDiag_borchersPosDef hC₀ hlaws ho4 hreal)) :
    let W := wightmanOfOffDiag hC₀ hlaws ho4 hreal
    let hpos := wightmanOfOffDiag_borchersPosDef hC₀ hlaws ho4 hreal
    let J := wightmanGNS_isometry_to_OSHilbertC hC₀ hlaws ho4 hreal
    let U_P := wightmanGNSPoincare W hpos
      (wightmanOfOffDiag_shift hC₀ hlaws ho4 hreal)
      (wightmanOfOffDiag_lorentz hC₀ hlaws ho4 hreal)
    J (U_P ⟨a, 1⟩ ψ) =
      stOp (osST (osDataOfOffDiag (hlaws.osHyp hC₀)) (spaceOp (hlaws.osHyp hC₀))) a (J ψ) := by
  classical
  intro W hpos J U_P
  let stA := stOp (osST (osDataOfOffDiag (hlaws.osHyp hC₀)) (spaceOp (hlaws.osHyp hC₀))) a
  have hUW := wightmanGNSPoincare_laws W hpos
    (wightmanOfOffDiag_shift hC₀ hlaws ho4 hreal)
    (wightmanOfOffDiag_lorentz hC₀ hlaws ho4 hreal)
  induction ψ using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (J.continuous.comp (U_P ⟨a, 1⟩).continuous) (stA.continuous.comp J.continuous)
  | ih q =>
    refine Quotient.inductionOn' q fun φ ↦ ?_
    change J (U_P ⟨a, 1⟩ (wightmanGNSEmbed W hpos φ)) = stA (J (wightmanGNSEmbed W hpos φ))
    have hφ : φ = ∑ r ∈ φ.support, DFinsupp.single r (φ r) := by
      simpa only [DFinsupp.sum] using (DFinsupp.sum_single (f := φ)).symm
    have hE_sum : ∀ ψ_alg : BorchersAlg,
        wightmanGNSEmbed W hpos ψ_alg = ∑ r ∈ ψ_alg.support, wightmanGNSState W hpos r (ψ_alg r) := by
      intro ψ_alg
      have hs : ψ_alg = ∑ r ∈ ψ_alg.support, DFinsupp.single r (ψ_alg r) := by
        simpa only [DFinsupp.sum] using (DFinsupp.sum_single (f := ψ_alg)).symm
      conv_lhs => rw [hs]
      rw [map_sum]; rfl
    rw [hE_sum φ, map_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [hUW.2.2.2.2 r a 1 (φ r)]
    have hL1 : schwartzLorentzN r (1 : ProperOrthochronousLorentz4)⁻¹ (φ r) = φ r := by
      rw [inv_one]; ext x; change (φ r) (fun k ↦ Matrix.mulVec (1 : Matrix (Fin 4) (Fin 4) ℝ) (x k)) = _
      simp
    rw [hL1, wightmanGNS_isometry_state, wightmanGNS_isometry_state,
      osWightmanState_shift hC₀ hlaws ho4 hreal r a (φ r)]

/-- Elementary metric-space separability inheritance along any `Isometry` into a `SeparableSpace`. -/
lemma separableSpace_of_isometry {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [TopologicalSpace.SeparableSpace Y] {f : X → Y} (hf : Isometry f) :
    TopologicalSpace.SeparableSpace X := by
  classical
  by_cases hne : Nonempty X
  · obtain ⟨x₀⟩ := hne
    obtain ⟨s, hs_cnt, hs_dense⟩ := TopologicalSpace.exists_countable_dense Y
    haveI : Countable s := hs_cnt.to_subtype
    let pick : s × ℕ → X := fun p ↦
      if h : ∃ x : X, dist (f x) p.1.1 < 1 / ((p.2 : ℝ) + 1) then Classical.choose h else x₀
    refine ⟨⟨Set.range pick, Set.countable_range pick, Metric.dense_iff.mpr fun x ε hε ↦ ?_⟩⟩
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hε)
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨y, hy_s, hy_dist⟩ := Metric.mem_closure_iff.mp (hs_dense (f x)) (1 / ((k : ℝ) + 1)) hpos
    have hex : ∃ x' : X, dist (f x') y < 1 / ((k : ℝ) + 1) := ⟨x, hy_dist⟩
    let p : s × ℕ := (⟨y, hy_s⟩, k)
    have hp_spec : dist (f (pick p)) y < 1 / ((k : ℝ) + 1) := by
      dsimp [pick]; rw [dite_eq_left hex]; exact Classical.choose_spec hex
    refine ⟨pick p, ?_, Set.mem_range_self p⟩
    rw [mem_ball, ← hf.dist_eq]
    calc dist (f (pick p)) (f x)
        ≤ dist (f (pick p)) y + dist y (f x) := dist_triangle _ _ _
      _ < 1 / ((k : ℝ) + 1) + 1 / ((k : ℝ) + 1) :=
          add_lt_add hp_spec (by rw [dist_comm]; exact hy_dist)
      _ < ε / 2 + ε / 2 := add_lt_add hk hk
      _ = ε := add_halves ε
  · haveI : IsEmpty X := not_nonempty_iff.mp hne
    exact ⟨⟨∅, Set.countable_empty, fun x ↦ (IsEmpty.false x).elim⟩⟩

include ho4 hreal in
instance separableSpace_wightmanGNSHilbert :
    TopologicalSpace.SeparableSpace
      (wightmanGNSHilbert (wightmanOfOffDiag hC₀ hlaws ho4 hreal)
        (wightmanOfOffDiag_borchersPosDef hC₀ hlaws ho4 hreal)) := by
  haveI : TopologicalSpace.SeparableSpace (OSHilbertC (osDataOfOffDiag (hlaws.osHyp hC₀))) :=
    separableSpace_osHilbertC (hlaws.osHyp hC₀)
  exact separableSpace_of_isometry (wightmanGNS_isometry_to_OSHilbertC hC₀ hlaws ho4 hreal).isometry

include ho4 hreal in
/-- **SEPARABLE COMPLEX HILBERT CARRIER `wightmanSeparableHilbert` (`BP2`):** -/
@[reducible] def wightmanSeparableHilbert : SeparableComplexHilbert where
  carrier := wightmanGNSHilbert (wightmanOfOffDiag hC₀ hlaws ho4 hreal)
    (wightmanOfOffDiag_borchersPosDef hC₀ hlaws ho4 hreal)

include ho4 hreal in
/-- **TRANSLATIONAL STRONG CONTINUITY `hU_trans_cont` ON `wightmanSeparableHilbert` (`BP3`):** -/
theorem wightmanPoincare_trans_cont
    (ψ : wightmanSeparableHilbert hC₀ hlaws ho4 hreal) :
    Continuous (fun a : Spacetime4 ↦
      wightmanGNSPoincare (wightmanOfOffDiag hC₀ hlaws ho4 hreal)
        (wightmanOfOffDiag_borchersPosDef hC₀ hlaws ho4 hreal)
        (wightmanOfOffDiag_shift hC₀ hlaws ho4 hreal)
        (wightmanOfOffDiag_lorentz hC₀ hlaws ho4 hreal) ⟨a, 1⟩ ψ) := by
  let J := wightmanGNS_isometry_to_OSHilbertC hC₀ hlaws ho4 hreal
  have hL := offDiag_spaceTimeLaws (hlaws.osHyp hC₀)
  rw [continuous_iff_continuousAt]
  intro a₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hc_os : ContinuousAt
      (fun a : Spacetime4 ↦ stOp (osST (osDataOfOffDiag (hlaws.osHyp hC₀)) (spaceOp (hlaws.osHyp hC₀))) a (J ψ)) a₀ :=
    (continuous_stOp hL (J ψ)).continuousAt
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hc_os ε hε
  refine ⟨δ, hδ, fun a ha ↦ ?_⟩
  rw [← J.isometry.dist_eq,
    wightmanGNS_isometry_intertwines_trans hC₀ hlaws ho4 hreal a ψ,
    wightmanGNS_isometry_intertwines_trans hC₀ hlaws ho4 hreal a₀ ψ]
  exact hball ha

include ho4 hreal in
/-- **VACUUM INNER PRODUCT `hState_vacuum_inner` FOR ALL `r : ℕ` (`BP2`):** -/
theorem wightmanState_vacuum_inner_eq (r : ℕ) (F : SchwartzMap (SpacetimeN r) ℂ) :
    inner ℂ
      (wightmanGNSVacuum (wightmanOfOffDiag hC₀ hlaws ho4 hreal)
        (wightmanOfOffDiag_borchersPosDef hC₀ hlaws ho4 hreal))
      (wightmanGNSState (wightmanOfOffDiag hC₀ hlaws ho4 hreal)
        (wightmanOfOffDiag_borchersPosDef hC₀ hlaws ho4 hreal) r F) =
      wightmanOfOffDiag hC₀ hlaws ho4 hreal r F := by
  let J := wightmanGNS_isometry_to_OSHilbertC hC₀ hlaws ho4 hreal
  rw [← J.inner_map_map, wightmanGNS_isometry_vacuum, wightmanGNS_isometry_state]
  rcases r with _ | m
  · rw [osWightmanState_zero, inner_smul_right, inner_vac_vac, mul_one, wightmanOfOffDiag_zero]
  · change inner ℂ (osVacuumC (osDataOfOffDiag (hlaws.osHyp hC₀)))
      (osWightmanStateSucc hC₀ hlaws ho4 hreal m F) = _
    let η := timeAxisEta
    have hη := timeAxisEta_mem_forwardCone4D
    let R_η : ℝ := 4 * (1 + ‖η‖)
    have hR_pos : 0 < R_η := by dsimp [R_η]; positivity
    obtain ⟨C, M, p, hC, hB⟩ := tubeStateKernel_poly_le hC₀ hlaws ho4 hreal m R_η hR_pos
    have htL := ((innerSL ℂ (osVacuumC (osDataOfOffDiag (hlaws.osHyp hC₀)))).continuous.tendsto _).comp
      (tendsto_stateTubePairing_osWightmanStateSucc hC₀ hlaws ho4 hreal m F)
    have htR := wightmanOfOffDiag_boundary hC₀ hlaws ho4 hreal m hη F
    have hev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
        (innerSL ℂ (osVacuumC (osDataOfOffDiag (hlaws.osHyp hC₀))))
          (stateTubePairing hC₀ hlaws ho4 hreal m η ε F) =
          ∫ y : SpacetimeN (m + 1), F y * tubeKernel hC₀ hlaws ho4 hreal m (minkowskiTubeDiff m η ε y) := by
      filter_upwards [inter_mem (nhdsWithin_le_nhds (Iio_mem_nhds one_pos)) self_mem_nhdsWithin] with ε hε
      have hε1 : ε < 1 := hε.1
      have hεR : ε * ‖η‖ ≤ R_η := by dsimp [R_η]; nlinarith [norm_nonneg η]
      have hint := (integrable_and_norm_stateTubePairing_le hC₀ hlaws ho4 hreal m hR_pos hC hB hη hε.2 hεR F).1
      unfold stateTubePairing
      rw [← (innerSL ℂ _).integral_comp_comm hint]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only; rw [map_smul, innerSL_apply, smul_eq_mul,
        inner_vac_tubeStateKernel hC₀ hlaws ho4 hreal m (stateTubeDiff_mem_forwardTube hη hε.2 y)]
      rfl
    exact tendsto_nhds_unique (htL.congr' hev) htR

include ho4 hreal in
/-- **FOURIER SPECTRAL SUPPORT `hFourier_spec_all` ON `wightmanSeparableHilbert` (`BP3`):** -/
theorem wightman_fourier_spec_all {Δ : ℝ}
    (hgap : Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag (hlaws.osHyp hC₀)) Δ)
    (φ ψ : wightmanSeparableHilbert hC₀ hlaws ho4 hreal)
    (f : SchwartzMap Spacetime4 ℂ)
    (hf : ∀ p ∈ VacuumOrMassShell4D Δ, minkowskiFourier f p = 0) :
    (∫ x : Spacetime4, f x *
      inner ℂ φ (wightmanGNSPoincare (wightmanOfOffDiag hC₀ hlaws ho4 hreal)
        (wightmanOfOffDiag_borchersPosDef hC₀ hlaws ho4 hreal)
        (wightmanOfOffDiag_shift hC₀ hlaws ho4 hreal)
        (wightmanOfOffDiag_lorentz hC₀ hlaws ho4 hreal) ⟨x, 1⟩ ψ)) = 0 := by
  let J := wightmanGNS_isometry_to_OSHilbertC hC₀ hlaws ho4 hreal
  have hcongr : ∀ x : Spacetime4,
      f x * inner ℂ φ (wightmanGNSPoincare (wightmanOfOffDiag hC₀ hlaws ho4 hreal)
        (wightmanOfOffDiag_borchersPosDef hC₀ hlaws ho4 hreal)
        (wightmanOfOffDiag_shift hC₀ hlaws ho4 hreal)
        (wightmanOfOffDiag_lorentz hC₀ hlaws ho4 hreal) ⟨x, 1⟩ ψ) =
      f x * inner ℂ (J φ)
        (stOp (osST (osDataOfOffDiag (hlaws.osHyp hC₀)) (spaceOp (hlaws.osHyp hC₀))) x (J ψ)) := by
    intro x
    rw [← J.inner_map_map, wightmanGNS_isometry_intertwines_trans hC₀ hlaws ho4 hreal x ψ]
  simp_rw [hcongr]
  exact spec_all_all (hlaws.osHyp hC₀) ho4 hgap (J φ) (J ψ) f hf

include ho4 hreal in
/-- **FOURIER SPECTRAL SUPPORT `hFourier_spec_perp` ON `wightmanSeparableHilbert` (`BP3`):** -/
theorem wightman_fourier_spec_perp {Δ : ℝ}
    (hgap : Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag (hlaws.osHyp hC₀)) Δ)
    (φ ψ : wightmanSeparableHilbert hC₀ hlaws ho4 hreal)
    (f : SchwartzMap Spacetime4 ℂ)
    (hψ0 : inner ℂ (wightmanGNSVacuum (wightmanOfOffDiag hC₀ hlaws ho4 hreal)
      (wightmanOfOffDiag_borchersPosDef hC₀ hlaws ho4 hreal)) ψ = 0)
    (hf : ∀ p ∈ PositiveMassShell4D Δ, minkowskiFourier f p = 0) :
    (∫ x : Spacetime4, f x *
      inner ℂ φ (wightmanGNSPoincare (wightmanOfOffDiag hC₀ hlaws ho4 hreal)
        (wightmanOfOffDiag_borchersPosDef hC₀ hlaws ho4 hreal)
        (wightmanOfOffDiag_shift hC₀ hlaws ho4 hreal)
        (wightmanOfOffDiag_lorentz hC₀ hlaws ho4 hreal) ⟨x, 1⟩ ψ)) = 0 := by
  let J := wightmanGNS_isometry_to_OSHilbertC hC₀ hlaws ho4 hreal
  have hJψ0 : inner ℂ (osVacuumC (osDataOfOffDiag (hlaws.osHyp hC₀))) (J ψ) = 0 := by
    rw [← wightmanGNS_isometry_vacuum hC₀ hlaws ho4 hreal, J.inner_map_map, hψ0]
  have hcongr : ∀ x : Spacetime4,
      f x * inner ℂ φ (wightmanGNSPoincare (wightmanOfOffDiag hC₀ hlaws ho4 hreal)
        (wightmanOfOffDiag_borchersPosDef hC₀ hlaws ho4 hreal)
        (wightmanOfOffDiag_shift hC₀ hlaws ho4 hreal)
        (wightmanOfOffDiag_lorentz hC₀ hlaws ho4 hreal) ⟨x, 1⟩ ψ) =
      f x * inner ℂ (J φ)
        (stOp (osST (osDataOfOffDiag (hlaws.osHyp hC₀)) (spaceOp (hlaws.osHyp hC₀))) x (J ψ)) := by
    intro x
    rw [← J.inner_map_map, wightmanGNS_isometry_intertwines_trans hC₀ hlaws ho4 hreal x ψ]
  simp_rw [hcongr]
  exact spec_perp_all (hlaws.osHyp hC₀) ho4 hgap (J φ) (J ψ) f hJψ0 hf

/-- **POINCARÉ-COVARIANT FORWARD-TUBE SEMIGROUP `wightmanTubeOp` (`BP3`):**
    Defined on `wightmanSeparableHilbert` by the 1D Poisson Bochner integral of real spacetime
    translations `U_poincare ⟨x + s • y, 1⟩`, intertwining identically with `osTubeOp` under `J`. -/
def wightmanTubeOp (x y : Spacetime4) :
    wightmanSeparableHilbert hC₀ hlaws ho4 hreal →L[ℂ]
      wightmanSeparableHilbert hC₀ hlaws ho4 hreal := by
  let U_P := wightmanGNSPoincare (wightmanOfOffDiag hC₀ hlaws ho4 hreal)
    (wightmanOfOffDiag_borchersPosDef hC₀ hlaws ho4 hreal)
    (wightmanOfOffDiag_shift hC₀ hlaws ho4 hreal)
    (wightmanOfOffDiag_lorentz hC₀ hlaws ho4 hreal)
  have hUW := wightmanGNSPoincare_laws (wightmanOfOffDiag hC₀ hlaws ho4 hreal)
    (wightmanOfOffDiag_borchersPosDef hC₀ hlaws ho4 hreal)
    (wightmanOfOffDiag_shift hC₀ hlaws ho4 hreal)
    (wightmanOfOffDiag_lorentz hC₀ hlaws ho4 hreal)
  have hnorm_U : ∀ (a : Spacetime4) (v : wightmanSeparableHilbert hC₀ hlaws ho4 hreal),
      ‖U_P ⟨a, 1⟩ v‖ = ‖v‖ := fun a v ↦ by
    have hsq : ‖U_P ⟨a, 1⟩ v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (U_P ⟨a, 1⟩ v),
        ← inner_self_eq_norm_sq (𝕜 := ℂ) v, hUW.2.2.2.1 ⟨a, 1⟩ v v]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hc_poiss : Continuous (fun s : ℝ ↦ (1 / (1 + s ^ 2) : ℝ)) :=
    continuous_const.div (continuous_const.add (continuous_pow 2)) fun s ↦ by positivity
  have hint : ∀ v : wightmanSeparableHilbert hC₀ hlaws ho4 hreal,
      Integrable (fun s : ℝ ↦ (1 / (1 + s ^ 2) : ℝ) • U_P ⟨x + s • y, 1⟩ v) volume := fun v ↦ by
    have hc : Continuous (fun s : ℝ ↦ (1 / (1 + s ^ 2) : ℝ) • U_P ⟨x + s • y, 1⟩ v) := by
      have hc2 : Continuous (fun s : ℝ ↦ U_P ⟨x + s • y, 1⟩ v) :=
        (wightmanPoincare_trans_cont hC₀ hlaws ho4 hreal v).comp
          (continuous_const.add (continuous_id.smul continuous_const))
      exact hc_poiss.smul hc2
    refine (integrable_inv_one_add_sq.mul_const ‖v‖).mono' hc.aestronglyMeasurable
      (Eventually.of_forall fun s ↦ ?_)
    rw [norm_smul, hnorm_U, Real.norm_eq_abs, one_div, abs_of_pos (by positivity)]
  refine LinearMap.mkContinuous
    { toFun := fun v ↦ (1 / Real.pi : ℝ) •
        ∫ s : ℝ, (1 / (1 + s ^ 2) : ℝ) • U_P ⟨x + s • y, 1⟩ v
      map_add' := fun u v ↦ by
        have e : (fun s : ℝ ↦ (1 / (1 + s ^ 2) : ℝ) • U_P ⟨x + s • y, 1⟩ (u + v)) =
            fun s ↦ (1 / (1 + s ^ 2) : ℝ) • U_P ⟨x + s • y, 1⟩ u +
              (1 / (1 + s ^ 2) : ℝ) • U_P ⟨x + s • y, 1⟩ v := by
          funext s; rw [map_add, smul_add]
        rw [e, integral_add (hint u) (hint v), smul_add]
      map_smul' := fun c v ↦ by
        have e : (fun s : ℝ ↦ (1 / (1 + s ^ 2) : ℝ) • U_P ⟨x + s • y, 1⟩ (c • v)) =
            fun s ↦ c • ((1 / (1 + s ^ 2) : ℝ) • U_P ⟨x + s • y, 1⟩ v) := by
          funext s; rw [map_smul, smul_comm]
        rw [e, integral_smul, smul_comm]; rfl }
    1
    (fun v ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr Real.pi_pos)]
      have h1 := norm_integral_le_integral_norm (μ := (volume : Measure ℝ))
        (fun s : ℝ ↦ (1 / (1 + s ^ 2) : ℝ) • U_P ⟨x + s • y, 1⟩ v)
      have h2 : (∫ s : ℝ, ‖(1 / (1 + s ^ 2) : ℝ) • U_P ⟨x + s • y, 1⟩ v‖) = Real.pi * ‖v‖ := by
        have e : (fun s : ℝ ↦ ‖(1 / (1 + s ^ 2) : ℝ) • U_P ⟨x + s • y, 1⟩ v‖) =
            fun s ↦ (1 + s ^ 2)⁻¹ * ‖v‖ := by
          funext s; rw [norm_smul, hnorm_U, Real.norm_eq_abs, one_div, abs_of_pos (by positivity)]
        rw [e, integral_mul_const, integral_univ_inv_one_add_sq]
      have h3 : (1 / Real.pi) * (Real.pi * ‖v‖) = ‖v‖ := by
        rw [← mul_assoc, one_div_mul_cancel Real.pi_pos.ne', one_mul]
      rw [← h3, ← h2]
      exact mul_le_mul_of_nonneg_left h1 (one_div_pos.mpr Real.pi_pos).le)

include ho4 hreal in
/-- `J` intertwines `wightmanTubeOp x y` with `osTubeOp hS x y` for ALL `x, y : Spacetime4`! -/
theorem wightmanGNS_isometry_intertwines_tubeOp (x y : Spacetime4)
    (ψ : wightmanSeparableHilbert hC₀ hlaws ho4 hreal) :
    wightmanGNS_isometry_to_OSHilbertC hC₀ hlaws ho4 hreal
      (wightmanTubeOp hC₀ hlaws ho4 hreal x y ψ) =
      osTubeOp (hlaws.osHyp hC₀) x y
        (wightmanGNS_isometry_to_OSHilbertC hC₀ hlaws ho4 hreal ψ) := by
  let J := wightmanGNS_isometry_to_OSHilbertC hC₀ hlaws ho4 hreal
  let U_P := wightmanGNSPoincare (wightmanOfOffDiag hC₀ hlaws ho4 hreal)
    (wightmanOfOffDiag_borchersPosDef hC₀ hlaws ho4 hreal)
    (wightmanOfOffDiag_shift hC₀ hlaws ho4 hreal)
    (wightmanOfOffDiag_lorentz hC₀ hlaws ho4 hreal)
  have hUW := wightmanGNSPoincare_laws (wightmanOfOffDiag hC₀ hlaws ho4 hreal)
    (wightmanOfOffDiag_borchersPosDef hC₀ hlaws ho4 hreal)
    (wightmanOfOffDiag_shift hC₀ hlaws ho4 hreal)
    (wightmanOfOffDiag_lorentz hC₀ hlaws ho4 hreal)
  have hnorm_U : ∀ a : Spacetime4, ‖U_P ⟨a, 1⟩ ψ‖ = ‖ψ‖ := fun a ↦ by
    have hsq : ‖U_P ⟨a, 1⟩ ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (U_P ⟨a, 1⟩ ψ),
        ← inner_self_eq_norm_sq (𝕜 := ℂ) ψ, hUW.2.2.2.1 ⟨a, 1⟩ ψ ψ]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hc_poiss : Continuous (fun s : ℝ ↦ (1 / (1 + s ^ 2) : ℝ)) :=
    continuous_const.div (continuous_const.add (continuous_pow 2)) fun s ↦ by positivity
  have hint : Integrable (fun s : ℝ ↦ (1 / (1 + s ^ 2) : ℝ) • U_P ⟨x + s • y, 1⟩ ψ) volume := by
    have hc : Continuous (fun s : ℝ ↦ (1 / (1 + s ^ 2) : ℝ) • U_P ⟨x + s • y, 1⟩ ψ) :=
      hc_poiss.smul
        ((wightmanPoincare_trans_cont hC₀ hlaws ho4 hreal ψ).comp
          (continuous_const.add (continuous_id.smul continuous_const)))
    refine (integrable_inv_one_add_sq.mul_const ‖ψ‖).mono' hc.aestronglyMeasurable
      (Eventually.of_forall fun s ↦ ?_)
    rw [norm_smul, hnorm_U, Real.norm_eq_abs, one_div, abs_of_pos (by positivity)]
  change J.toContinuousLinearMap ((1 / Real.pi : ℝ) • ∫ s : ℝ, (1 / (1 + s ^ 2) : ℝ) • U_P ⟨x + s • y, 1⟩ ψ) = _
  have hsmulJ : ∀ (r : ℝ)
      (w : wightmanGNSHilbert (wightmanOfOffDiag hC₀ hlaws ho4 hreal)
        (wightmanOfOffDiag_borchersPosDef hC₀ hlaws ho4 hreal)),
      J.toContinuousLinearMap (r • w) = r • J.toContinuousLinearMap w := fun r w ↦ by
    rw [← Complex.coe_smul (r : ℝ) w, J.toContinuousLinearMap.map_smul, Complex.coe_smul]
  rw [hsmulJ, ← J.toContinuousLinearMap.integral_comp_comm hint,
    osTubeOp_apply]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
  dsimp only
  rw [hsmulJ]
  congr 1
  exact wightmanGNS_isometry_intertwines_trans hC₀ hlaws ho4 hreal (x + s • y) ψ

include ho4 hreal in
/-- **TARGET `hTube_real` (`wightmanTubeOp_real`, `BP3`):** -/
theorem wightmanTubeOp_real (x : Spacetime4) :
    wightmanTubeOp hC₀ hlaws ho4 hreal x 0 =
      wightmanGNSPoincare (wightmanOfOffDiag hC₀ hlaws ho4 hreal)
        (wightmanOfOffDiag_borchersPosDef hC₀ hlaws ho4 hreal)
        (wightmanOfOffDiag_shift hC₀ hlaws ho4 hreal)
        (wightmanOfOffDiag_lorentz hC₀ hlaws ho4 hreal) ⟨x, 1⟩ := by
  let J := wightmanGNS_isometry_to_OSHilbertC hC₀ hlaws ho4 hreal
  ext ψ : 1
  apply J.injective
  rw [wightmanGNS_isometry_intertwines_tubeOp hC₀ hlaws ho4 hreal x 0 ψ,
    osTubeOp_real, wightmanGNS_isometry_intertwines_trans hC₀ hlaws ho4 hreal x ψ]

include ho4 hreal in
/-- **TARGET `hTube_semigroup` (`wightmanTubeOp_semigroup`, `BP3`):** -/
theorem wightmanTubeOp_semigroup (x₁ y₁ x₂ y₂ : Spacetime4)
    (hy₁ : y₁ ∈ ClosedForwardCone4D) (hy₂ : y₂ ∈ ClosedForwardCone4D) :
    wightmanTubeOp hC₀ hlaws ho4 hreal (x₁ + x₂) (y₁ + y₂) =
      (wightmanTubeOp hC₀ hlaws ho4 hreal x₁ y₁).comp
        (wightmanTubeOp hC₀ hlaws ho4 hreal x₂ y₂) := by
  let J := wightmanGNS_isometry_to_OSHilbertC hC₀ hlaws ho4 hreal
  ext ψ : 1
  apply J.injective
  rw [ContinuousLinearMap.comp_apply,
    wightmanGNS_isometry_intertwines_tubeOp,
    wightmanGNS_isometry_intertwines_tubeOp,
    wightmanGNS_isometry_intertwines_tubeOp,
    osTubeOp_semigroup (hlaws.osHyp hC₀) ho4 x₁ y₁ x₂ y₂ hy₁ hy₂,
    ContinuousLinearMap.comp_apply]

include ho4 hreal in
/-- **TARGET `hTube_lorentz` (`wightmanTubeOp_lorentz`, `BP3`):** -/
theorem wightmanTubeOp_lorentz (Λ : ProperOrthochronousLorentz4) (x y : Spacetime4)
    (_hy : y ∈ ClosedForwardCone4D) :
    let U_P := wightmanGNSPoincare (wightmanOfOffDiag hC₀ hlaws ho4 hreal)
      (wightmanOfOffDiag_borchersPosDef hC₀ hlaws ho4 hreal)
      (wightmanOfOffDiag_shift hC₀ hlaws ho4 hreal)
      (wightmanOfOffDiag_lorentz hC₀ hlaws ho4 hreal)
    (U_P ⟨0, Λ⟩).comp ((wightmanTubeOp hC₀ hlaws ho4 hreal x y).comp (U_P ⟨0, Λ⁻¹⟩)) =
      wightmanTubeOp hC₀ hlaws ho4 hreal (Matrix.mulVec Λ.mat x) (Matrix.mulVec Λ.mat y) := by
  intro U_P
  have hUW := wightmanGNSPoincare_laws (wightmanOfOffDiag hC₀ hlaws ho4 hreal)
    (wightmanOfOffDiag_borchersPosDef hC₀ hlaws ho4 hreal)
    (wightmanOfOffDiag_shift hC₀ hlaws ho4 hreal)
    (wightmanOfOffDiag_lorentz hC₀ hlaws ho4 hreal)
  have hnorm_U : ∀ (a : Spacetime4) (v : wightmanSeparableHilbert hC₀ hlaws ho4 hreal),
      ‖U_P ⟨a, 1⟩ v‖ = ‖v‖ := fun a v ↦ by
    have hsq : ‖U_P ⟨a, 1⟩ v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (U_P ⟨a, 1⟩ v),
        ← inner_self_eq_norm_sq (𝕜 := ℂ) v, hUW.2.2.2.1 ⟨a, 1⟩ v v]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  ext ψ : 1
  let v := U_P ⟨0, Λ⁻¹⟩ ψ
  have hc_poiss : Continuous (fun s : ℝ ↦ (1 / (1 + s ^ 2) : ℝ)) :=
    continuous_const.div (continuous_const.add (continuous_pow 2)) fun s ↦ by positivity
  have hint : Integrable (fun s : ℝ ↦ (1 / (1 + s ^ 2) : ℝ) • U_P ⟨x + s • y, 1⟩ v) volume := by
    have hc : Continuous (fun s : ℝ ↦ (1 / (1 + s ^ 2) : ℝ) • U_P ⟨x + s • y, 1⟩ v) :=
      hc_poiss.smul
        ((wightmanPoincare_trans_cont hC₀ hlaws ho4 hreal v).comp
          (continuous_const.add (continuous_id.smul continuous_const)))
    refine (integrable_inv_one_add_sq.mul_const ‖v‖).mono' hc.aestronglyMeasurable
      (Eventually.of_forall fun s ↦ ?_)
    rw [norm_smul, hnorm_U, Real.norm_eq_abs, one_div, abs_of_pos (by positivity)]
  have hsmul_real : ∀ (L_op : wightmanSeparableHilbert hC₀ hlaws ho4 hreal →L[ℂ]
      wightmanSeparableHilbert hC₀ hlaws ho4 hreal) (r : ℝ)
      (w : wightmanSeparableHilbert hC₀ hlaws ho4 hreal),
      L_op (r • w) = r • L_op w := fun L_op r w ↦ by
    rw [← Complex.coe_smul (r : ℝ) w, L_op.map_smul, Complex.coe_smul]
  change U_P ⟨0, Λ⟩ ((1 / Real.pi : ℝ) • ∫ s : ℝ, (1 / (1 + s ^ 2) : ℝ) • U_P ⟨x + s • y, 1⟩ v) =
    (1 / Real.pi : ℝ) • ∫ s : ℝ, (1 / (1 + s ^ 2) : ℝ) •
      U_P ⟨Matrix.mulVec Λ.mat x + s • Matrix.mulVec Λ.mat y, 1⟩ ψ
  rw [hsmul_real (U_P ⟨0, Λ⟩), ← (U_P ⟨0, Λ⟩).integral_comp_comm hint]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
  dsimp only [v]
  rw [hsmul_real (U_P ⟨0, Λ⟩)]
  congr 1
  have hmul1 := hUW.2.1 ⟨0, Λ⟩ ⟨x + s • y, 1⟩
  have hmul2 := hUW.2.1 (⟨0, Λ⟩ * ⟨x + s • y, 1⟩) ⟨0, Λ⁻¹⟩
  have hgrp : (⟨0, Λ⟩ : PoincareProper4D) * ⟨x + s • y, 1⟩ * ⟨0, Λ⁻¹⟩ =
      ⟨Matrix.mulVec Λ.mat x + s • Matrix.mulVec Λ.mat y, 1⟩ := by
    apply PoincareProper4D.ext
    · change (0 + Matrix.mulVec Λ.mat (x + s • y)) + Matrix.mulVec (Λ * 1).mat 0 = _
      rw [zero_add, Matrix.mulVec_zero, add_zero, Matrix.mulVec_add, Matrix.mulVec_smul]
    · change Λ * 1 * Λ⁻¹ = 1
      rw [mul_one, mul_inv_cancel]
  have hcomp_eq : U_P ⟨0, Λ⟩ (U_P ⟨x + s • y, 1⟩ (U_P ⟨0, Λ⁻¹⟩ ψ)) =
      U_P ((⟨0, Λ⟩ : PoincareProper4D) * ⟨x + s • y, 1⟩ * ⟨0, Λ⁻¹⟩) ψ := by
    dsimp only [U_P]; rw [hmul2, hmul1]; rfl
  rw [hcomp_eq, hgrp]

include ho4 hreal in
/-- **TARGET `hTube_massGap` (`wightmanTubeOp_massGap`, `BP3`):** -/
theorem wightmanTubeOp_massGap {Δ : ℝ}
    (hgap : Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag (hlaws.osHyp hC₀)) Δ)
    (ψ : wightmanSeparableHilbert hC₀ hlaws ho4 hreal)
    (hψ0 : inner ℂ (wightmanGNSVacuum (wightmanOfOffDiag hC₀ hlaws ho4 hreal)
      (wightmanOfOffDiag_borchersPosDef hC₀ hlaws ho4 hreal)) ψ = 0)
    (x y : Spacetime4) (hy : y ∈ ClosedForwardCone4D) :
    ‖wightmanTubeOp hC₀ hlaws ho4 hreal x y ψ‖ ≤ Real.exp (-Δ * properTime4D y) * ‖ψ‖ := by
  let J := wightmanGNS_isometry_to_OSHilbertC hC₀ hlaws ho4 hreal
  have hJψ0 : inner ℂ (osVacuumC (osDataOfOffDiag (hlaws.osHyp hC₀))) (J ψ) = 0 := by
    rw [← wightmanGNS_isometry_vacuum hC₀ hlaws ho4 hreal, J.inner_map_map, hψ0]
  rw [← J.norm_map (wightmanTubeOp hC₀ hlaws ho4 hreal x y ψ),
    ← J.norm_map ψ,
    wightmanGNS_isometry_intertwines_tubeOp hC₀ hlaws ho4 hreal x y ψ]
  exact osTubeOp_massGap (hlaws.osHyp hC₀) ho4 hgap (J ψ) hJψ0 x hy

/-! ## Section 4. Excited-State Bridge Without `TemperedConeKernel4D` (`BP4`) and Unconditional Target `R` (`BP5`) -/

include ho4 hreal in
/-- **EXCITED-STATE EXTRACTION FROM `hPos_variance` (`BP4`, `onePoint_laplace_schwartz_excited`):**
    Whenever `S` has positive connected Euclidean variance `hPos_variance` for any (even complex-valued)
    positive-time test function `f` and even when 1-point expectations are negative (e.g. `tiltS`),
    `wightmanSeparableHilbert` strictly contains a nonzero vector orthogonal to `wightmanGNSVacuum`! -/
theorem onePoint_laplace_schwartz_excited
    (hPos_var : ∃ (R t₀ : ℝ) (hR : 0 < R) (ht₀ : 0 < t₀)
      (f : SchwartzMap Spacetime4 ℂ)
      (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
      (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0),
      0 < (S 2 (reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos)).re -
        ‖S 1 ⟨schwartzProdOfCpt 1 R (fun _ ↦ f) hR (fun _ ↦ hf_bdd),
          ⟨1, R, schwartzProdOfCpt_isOffDiagWithSep 1 (fun _ ↦ f) one_pos hR (fun _ ↦ hf_bdd)
            (fun i j hij ↦ (hij (Subsingleton.elim i j)).elim)⟩⟩‖ ^ 2) :
    let W := wightmanOfOffDiag hC₀ hlaws ho4 hreal
    let hpos := wightmanOfOffDiag_borchersPosDef hC₀ hlaws ho4 hreal
    ∃ ψ : wightmanSeparableHilbert hC₀ hlaws ho4 hreal,
      inner ℂ (wightmanGNSVacuum W hpos) ψ = 0 ∧ ψ ≠ 0 := by
  intro W hpos
  by_contra h_no_exc
  simp only [not_exists, not_and, not_ne_iff] at h_no_exc
  -- Every vector in `wightmanSeparableHilbert` is proportional to `Ω_W`:
  let Ω_W := wightmanGNSVacuum W hpos
  let hS := hlaws.osHyp hC₀
  let D := osDataOfOffDiag hS
  let Ω_OS := osVacuumC D
  let J := wightmanGNS_isometry_to_OSHilbertC hC₀ hlaws ho4 hreal
  have h1_proportional : ∀ g : SchwartzMap (SpacetimeN 1) ℂ,
      osWightmanStateSucc hC₀ hlaws ho4 hreal 0 g = (W 1 g) • Ω_OS := by
    intro g
    let ψ_g := wightmanGNSState W hpos 1 g - (inner ℂ Ω_W (wightmanGNSState W hpos 1 g)) • Ω_W
    have hψ_orth : inner ℂ Ω_W ψ_g = 0 := by
      dsimp [ψ_g]
      have hΩ_norm : inner ℂ Ω_W Ω_W = 1 := by
        rw [← J.inner_map_map, wightmanGNS_isometry_vacuum, inner_vac_vac]
      rw [inner_sub_right, inner_smul_right, hΩ_norm, mul_one, sub_self]
    have hψ_zero : ψ_g = 0 := h_no_exc ψ_g hψ_orth
    have hg_eq : wightmanGNSState W hpos 1 g = (W 1 g) • Ω_W := by
      have h1 := sub_eq_zero.mp hψ_zero
      rwa [wightmanState_vacuum_inner_eq hC₀ hlaws ho4 hreal 1 g] at h1
    have hJg := congrArg J hg_eq
    rw [wightmanGNS_isometry_state, map_smul, wightmanGNS_isometry_vacuum] at hJg
    exact hJg
  -- Let `c₀ := tubeKernel ... 0 0`. First evaluate `W 1 g = c₀ * ∫ x, g x`!
  let c₀ : ℂ := tubeKernel hC₀ hlaws ho4 hreal 0 0
  have hT0_const : ∀ z : Fin 0 → Fin 4 → ℂ, tubeKernel hC₀ hlaws ho4 hreal 0 z = c₀ :=
    fun z ↦ congrArg _ (Subsingleton.elim z 0)
  have hW1_eq : ∀ g : SchwartzMap (SpacetimeN 1) ℂ, W 1 g = (∫ x : SpacetimeN 1, g x) * c₀ := by
    intro g
    have hbdry := wightmanOfOffDiag_boundary hC₀ hlaws ho4 hreal 0 timeAxisEta_mem_forwardCone4D g
    have hconst_ε : ∀ ε : ℝ,
        (∫ x : SpacetimeN 1, g x * tubeKernel hC₀ hlaws ho4 hreal 0 (minkowskiTubeDiff 0 timeAxisEta ε x)) =
          (∫ x : SpacetimeN 1, g x) * c₀ := fun ε ↦ by
      simp_rw [hT0_const, integral_mul_const]
    simp_rw [hconst_ε] at hbdry
    exact tendsto_nhds_unique hbdry tendsto_const_nhds
  -- Apply `osSemigroupC D τ` (`τ > 0`) to `osWightmanStateSucc 0 g = (W 1 g) • Ω_OS`!
  -- For fixed `τ > 0`, as `ε → 0⁺`, `osSemigroupC D τ (stateTubePairing 0 η ε g) → ∫ x, g x • tubeStateKernel 0 ((x 0) + i τ e_0)`!
  have hsem_vac : ∀ {τ : ℝ}, 0 < τ → osSemigroupC D τ Ω_OS = Ω_OS := fun {τ} hτ ↦ by
    unfold osSemigroupC
    rw [← osTubeOp_timeAxis_eq_osSemigroup hS ho4 hτ.le, osTubeOp_vacuum]
  have hV0_eucl : ∀ (τ : ℝ) (hτ : 0 < τ) (y : Fin 3 → ℝ),
      tubeStateKernel hC₀ hlaws ho4 hreal 0
        (stateWickDiff 0 (fun _ ↦ timeVec τ + spaceVec y)) = c₀ • Ω_OS := by
    intro τ hτ y
    let a_sp : SpacetimeN 1 := fun _ ↦ spaceVec y
    -- Approximate identity `g_n := trS a_sp (prodBump 2^{-n} 1)`!
    let V0 := tubeStateKernel hC₀ hlaws ho4 hreal 0
    have hV0_cont_at : Continuous (fun x : SpacetimeN 1 ↦
        V0 (shiftImagTime0 0 τ (fun _ μ ↦ ((x 0 μ : ℝ) : ℂ)))) := by
      have hmap : Continuous (fun x : SpacetimeN 1 ↦ shiftImagTime0 0 τ (fun _ μ ↦ ((x 0 μ : ℝ) : ℂ))) := by
        refine continuous_pi fun j ↦ continuous_pi fun μ ↦ ?_
        refine Fin.cases ?_ (fun i ↦ i.elim0) j
        by_cases hμ : μ = 0 <;> simp [shiftImagTime0, hμ] <;> fun_prop
      refine (tubeStateKernel_differentiableOn hC₀ hlaws ho4 hreal 0).continuousOn.comp_continuous
        hmap fun x j ↦ Fin.cases ?_ (fun i ↦ i.elim0) j
      have him : imVec4 (shiftImagTime0 0 τ (fun _ μ ↦ ((x 0 μ : ℝ) : ℂ)) 0) = timeVec τ := by
        funext μ; by_cases hμ : μ = 0 <;> simp [imVec4, shiftImagTime0, timeVec, hμ]
      rw [him]; refine ⟨by simp [timeVec, hτ], ?_⟩; unfold minkowskiSq4 timeVec; simp; positivity
    -- First show for any `g : SchwartzMap (SpacetimeN 1) ℂ`,
    -- `∫ x, g x • V0 (shiftImagTime0 0 τ (x 0)) = ((∫ x, g x) * c₀) • Ω_OS`!
    have hg_int_eq : ∀ g : SchwartzMap (SpacetimeN 1) ℂ,
        (∫ x : SpacetimeN 1, g x • V0 (shiftImagTime0 0 τ (fun _ μ ↦ ((x 0 μ : ℝ) : ℂ)))) =
          ((∫ x : SpacetimeN 1, g x) * c₀) • Ω_OS := by
      intro g
      have hLHS_lim : Tendsto
          (fun ε : ℝ ↦ osSemigroupC D τ (stateTubePairing hC₀ hlaws ho4 hreal 0 timeAxisEta ε g))
          (nhdsWithin 0 (Set.Ioi 0))
          (𝓝 (((∫ x : SpacetimeN 1, g x) * c₀) • Ω_OS)) := by
        have ht := ((osSemigroupC D τ).continuous.tendsto _).comp
          (tendsto_stateTubePairing_osWightmanStateSucc hC₀ hlaws ho4 hreal 0 g)
        rw [h1_proportional g, map_smul, hsem_vac hτ, hW1_eq g] at ht
        exact ht
      -- On `(0, 1)`, `osSemigroupC D τ (stateTubePairing 0 η ε g) = ∫ x, g x • V0 (stateTubeDiff 0 η (τ + ε) x)`!
      let η := timeAxisEta
      have hη := timeAxisEta_mem_forwardCone4D
      let R_tot : ℝ := 4 * (1 + τ + ‖η‖)
      have hR_pos : 0 < R_tot := by dsimp [R_tot]; positivity
      obtain ⟨C, M, p, hC, hB⟩ := tubeStateKernel_poly_le hC₀ hlaws ho4 hreal 0 R_tot hR_pos
      have hev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
          osSemigroupC D τ (stateTubePairing hC₀ hlaws ho4 hreal 0 η ε g) =
            stateTubePairing hC₀ hlaws ho4 hreal 0 η (τ + ε) g := by
        filter_upwards [inter_mem (nhdsWithin_le_nhds (Iio_mem_nhds one_pos)) self_mem_nhdsWithin] with ε hε
        have hε1 : ε < 1 := hε.1
        have hεR : ε * ‖η‖ ≤ R_tot := by dsimp [R_tot]; nlinarith [norm_nonneg η, hτ]
        have hint := (integrable_and_norm_stateTubePairing_le hC₀ hlaws ho4 hreal 0 hR_pos hC hB hη hε.2 hεR g).1
        unfold stateTubePairing
        rw [← (osSemigroupC D τ).integral_comp_comm hint]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [map_smul, osSemigroupC_tubeStateKernel hC₀ hlaws ho4 hreal 0 hτ
          (stateTubeDiff_mem_forwardTube hη hε.2 x)]
        congr 2; funext j μ; refine Fin.cases ?_ (fun i ↦ i.elim0) j
        fin_cases μ <;> simp [shiftImagTime0, stateTubeDiff, η, timeAxisEta] <;> ring
      -- And as `ε → 0⁺`, `stateTubePairing 0 η (τ + ε) g → stateTubePairing 0 η τ g` by continuity at `t = τ > 0`!
      have hcont_at_τ : ContinuousAt (fun t : ℝ ↦ stateTubePairing hC₀ hlaws ho4 hreal 0 η t g) τ :=
        (hasDerivAt_stateTubePairing_boundedIm hC₀ hlaws ho4 hreal 0 hR_pos hC hB hη hτ
          (by
            have hη1 : ‖η‖ ≤ 1 := by
              rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro μ; fin_cases μ <;> simp [η, timeAxisEta]
            dsimp [R_tot, η] at hη1 ⊢; nlinarith [hτ, hη1, norm_nonneg timeAxisEta]) g).continuousAt
      have hRHS_lim : Tendsto (fun ε : ℝ ↦ stateTubePairing hC₀ hlaws ho4 hreal 0 η (τ + ε) g)
          (nhdsWithin 0 (Set.Ioi 0))
          (𝓝 (stateTubePairing hC₀ hlaws ho4 hreal 0 η τ g)) := by
        have hc_fn : Continuous (fun ε : ℝ ↦ τ + ε) := continuous_const.add continuous_id
        have hc_add : Tendsto (fun ε : ℝ ↦ τ + ε) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 τ) := by
          simpa using (hc_fn.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
        exact hcont_at_τ.tendsto.comp hc_add
      have heq_τ := tendsto_nhds_unique (hLHS_lim.congr' hev) hRHS_lim
      have hpair_τ : stateTubePairing hC₀ hlaws ho4 hreal 0 η τ g =
          ∫ x : SpacetimeN 1, g x • V0 (shiftImagTime0 0 τ (fun _ μ ↦ ((x 0 μ : ℝ) : ℂ))) := by
        unfold stateTubePairing
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only; congr 2; funext j μ; refine Fin.cases ?_ (fun i ↦ i.elim0) j
        fin_cases μ <;> simp [stateTubeDiff, shiftImagTime0, η, timeAxisEta]
      rw [← hpair_τ, heq_τ]
    -- Now send `n → ∞` on `g_n := trS a_sp (prodBump 2^{-n} 1)`!
    have hlim_pt : Tendsto (fun n : ℕ ↦
        ∫ x : SpacetimeN 1,
          trS a_sp (prodBump ((1 / 2 : ℝ) ^ n) (pow_half_pos n) 1) x •
            V0 (shiftImagTime0 0 τ (fun _ μ ↦ ((x 0 μ : ℝ) : ℂ))))
        atTop (𝓝 (V0 (shiftImagTime0 0 τ (fun _ μ ↦ ((a_sp 0 μ : ℝ) : ℂ))))) := by
      rw [Metric.tendsto_atTop]
      intro δ hδ
      obtain ⟨r_b, hr_b, hball⟩ := Metric.continuousAt_iff.mp
        (hV0_cont_at.continuousAt (x := a_sp)) (δ / 2) (half_pos hδ)
      obtain ⟨N, hN⟩ := exists_pow_half_le (half_pos hr_b)
      refine ⟨N, fun n hn ↦ ?_⟩
      let gn := trS a_sp (prodBump ((1 / 2 : ℝ) ^ n) (pow_half_pos n) 1)
      have hgn_int1 : ∫ x : SpacetimeN 1, gn x = 1 := by
        dsimp [gn, trS]
        exact (integral_sub_right_eq_self
          (fun x ↦ prodBump ((1 / 2 : ℝ) ^ n) (pow_half_pos n) 1 x) a_sp).trans
          (integral_prodBump _ _ 1)
      have hgn_norm1 : ∫ x : SpacetimeN 1, ‖gn x‖ = 1 := by
        dsimp [gn, trS]
        exact (integral_sub_right_eq_self
          (fun x ↦ ‖prodBump ((1 / 2 : ℝ) ^ n) (pow_half_pos n) 1 x‖) a_sp).trans
          (integral_norm_prodBump _ _ 1)
      let F_v := fun x : SpacetimeN 1 ↦ V0 (shiftImagTime0 0 τ (fun _ μ ↦ ((x 0 μ : ℝ) : ℂ)))
      have hgn_supp : HasCompactSupport gn := by
        refine HasCompactSupport.intro (isCompact_closedBall a_sp ((1 / 2 : ℝ) ^ n)) fun x hx ↦ ?_
        rw [mem_closedBall, dist_eq_norm] at hx
        replace hx : (1 / 2 : ℝ) ^ n < ‖x - a_sp‖ := not_le.mp hx
        exact prodBump_eq_zero_of_lt_norm (pow_half_pos n) hx
      have hint_gnF : Integrable (fun x : SpacetimeN 1 ↦ gn x • F_v x) volume :=
        (gn.continuous.smul hV0_cont_at).integrable_of_hasCompactSupport
          (hgn_supp.smul_right)
      have hint_gnC : Integrable (fun x : SpacetimeN 1 ↦ gn x • F_v a_sp) volume :=
        (gn.integrable (μ := volume)).smul_const (F_v a_sp)
      have hc_int : ∫ x : SpacetimeN 1, gn x • F_v a_sp = F_v a_sp := by
        rw [integral_smul_const, hgn_int1, one_smul]
      rw [dist_eq_norm]
      change ‖(∫ x : SpacetimeN 1, gn x • F_v x) - F_v a_sp‖ < δ
      rw [← hc_int, ← integral_sub hint_gnF hint_gnC]
      have hpow_lt : (1 / 2 : ℝ) ^ n < r_b := by
        have := (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn).trans hN; linarith
      have hpt_bd : ∀ x : SpacetimeN 1, ‖gn x • F_v x - gn x • F_v a_sp‖ ≤ ‖gn x‖ * (δ / 2) := by
        intro x
        rw [← smul_sub, norm_smul]
        by_cases hx : ‖x - a_sp‖ ≤ (1 / 2 : ℝ) ^ n
        · have hd : dist x a_sp < r_b := by rw [dist_eq_norm]; linarith
          have hlt : ‖F_v x - F_v a_sp‖ < δ / 2 := by simpa [dist_eq_norm] using hball hd
          exact mul_le_mul_of_nonneg_left hlt.le (norm_nonneg _)
        · replace hx : (1 / 2 : ℝ) ^ n < ‖x - a_sp‖ := not_le.mp hx
          have hg0 : gn x = 0 := prodBump_eq_zero_of_lt_norm (pow_half_pos n) hx
          rw [hg0, norm_zero, zero_mul, zero_mul]
      have hdom_gn : Integrable (fun x : SpacetimeN 1 ↦ ‖gn x‖ * (δ / 2)) volume :=
        (gn.integrable (μ := volume)).norm.mul_const (δ / 2)
      have hle_int := norm_integral_le_of_norm_le hdom_gn (Eventually.of_forall hpt_bd)
      rw [integral_mul_const, hgn_norm1, one_mul] at hle_int
      linarith
    have hconst_pt : ∀ n : ℕ,
        (∫ x : SpacetimeN 1,
          trS a_sp (prodBump ((1 / 2 : ℝ) ^ n) (pow_half_pos n) 1) x •
            V0 (shiftImagTime0 0 τ (fun _ μ ↦ ((x 0 μ : ℝ) : ℂ)))) = c₀ • Ω_OS := by
      intro n
      rw [hg_int_eq]
      have h1 : ∫ x : SpacetimeN 1, trS a_sp (prodBump ((1 / 2 : ℝ) ^ n) (pow_half_pos n) 1) x = 1 := by
        dsimp [trS]
        exact (integral_sub_right_eq_self
          (fun x ↦ prodBump ((1 / 2 : ℝ) ^ n) (pow_half_pos n) 1 x) a_sp).trans
          (integral_prodBump _ _ 1)
      rw [h1, one_mul]
    have hV0_asp : V0 (shiftImagTime0 0 τ (fun _ μ ↦ ((a_sp 0 μ : ℝ) : ℂ))) = c₀ • Ω_OS :=
      tendsto_nhds_unique hlim_pt (tendsto_const_nhds.congr fun n ↦ (hconst_pt n).symm)
    have hcfg_eq : shiftImagTime0 0 τ (fun _ μ ↦ ((a_sp 0 μ : ℝ) : ℂ)) =
        stateWickDiff 0 (fun _ ↦ timeVec τ + spaceVec y) := by
      funext j μ
      refine Fin.cases ?_ (fun i ↦ i.elim0) j
      fin_cases μ <;> simp [shiftImagTime0, stateWickDiff, a_sp, timeVec, spaceVec]
    rwa [← hcfg_eq]
  --Analytically continue `V0 ζ = c₀ • Ω_OS` across all `ζ ∈ ForwardTubeSet 1`:
  have hV0_const : ∀ {ζ : Fin 1 → Fin 4 → ℂ}, ζ ∈ ForwardTubeSet 1 →
      tubeStateKernel hC₀ hlaws ho4 hreal 0 ζ = c₀ • Ω_OS := by
    intro ζ hζ
    have hFL : DifferentiableOn ℂ
        (fun p : TP 1 ↦ tubeStateKernel hC₀ hlaws ho4 hreal 0 (unwickTP 1 p))
        (tubeNarrow 1 0) :=
      (tubeStateKernel_differentiableOn hC₀ hlaws ho4 hreal 0).comp
        (differentiable_unwickTP 1).differentiableOn fun _ hp ↦ unwickTP_mem_forwardTube hp
    have hpζ : tubeCoord 1 ζ ∈ tubeNarrow 1 0 :=
      mem_tubeSet_iff_mem_tubeNarrow_zero.mp (tubeCoord_mem_tubeSet_iff.mpr hζ)
    have key := eqOn_tubeNarrow_vec hFL (differentiableOn_const (c₀ • Ω_OS)) (fun t y ht ↦ ?_) hpζ
    · rwa [unwickTP_tubeCoord] at key
    · have hpt : unwickTP 1 (realPt t y) =
          stateWickDiff 0 (fun _ ↦ timeVec (t 0) + spaceVec (y 0)) := by
        funext j μ
        refine Fin.cases ?_ (fun i ↦ i.elim0) j
        refine Fin.cases ?_ (fun k ↦ ?_) μ
        · show (if h0 : (0 : Fin 4) = 0 then Complex.I * ((t 0 : ℝ) : ℂ)
              else ((y 0 ((0 : Fin 4).pred h0) : ℝ) : ℂ)) = _
          rw [dite_eq_left rfl]
          simp [stateWickDiff, timeVec, spaceVec]
        · show (if h0 : k.succ = 0 then Complex.I * ((t 0 : ℝ) : ℂ)
              else ((y 0 (k.succ.pred h0) : ℝ) : ℂ)) = _
          rw [dite_eq_right (Fin.succ_ne_zero k), Fin.pred_succ]
          simp [stateWickDiff, Fin.succ_ne_zero, timeVec, spaceVec]
      rw [hpt]
      exact hV0_eucl (t 0) (ht 0) (y 0)
  -- Deduce `tubeKernel ... 1 w = ‖c₀‖^2` on `ForwardTubeSet 1` via `inner_tubeStateKernel_eq_tubeKernel`:
  have hT1_const : ∀ {w : Fin 1 → Fin 4 → ℂ}, w ∈ ForwardTubeSet 1 →
      tubeKernel hC₀ hlaws ho4 hreal 1 w = ((‖c₀‖ ^ 2 : ℝ) : ℂ) := by
    intro w hw
    let ε₀ : ℝ := coneGap4D (imVec4 (w 0)) / 4
    have hgap_w : 0 < coneGap4D (imVec4 (w 0)) := coneGap4D_pos (hw 0)
    have hε₀ : 0 < ε₀ := by dsimp [ε₀]; positivity
    let ζ₁ : Fin 1 → Fin 4 → ℂ := fun _ μ ↦ if μ = 0 then Complex.I * ((ε₀ : ℝ) : ℂ) else 0
    let ζ₂ : Fin 1 → Fin 4 → ℂ := fun _ μ ↦ if μ = 0 then w 0 0 - Complex.I * ((ε₀ : ℝ) : ℂ) else w 0 μ
    have hζ₁ : ζ₁ ∈ ForwardTubeSet 1 := fun _ ↦ by
      have him : imVec4 (ζ₁ 0) = timeVec ε₀ := by
        funext μ; fin_cases μ <;> simp [imVec4, ζ₁, timeVec]
      show imVec4 (ζ₁ 0) ∈ ForwardCone4D
      rw [him]
      refine ⟨by simp [timeVec, hε₀], ?_⟩
      unfold minkowskiSq4 timeVec; simp; positivity
    have hζ₂ : ζ₂ ∈ ForwardTubeSet 1 := fun _ ↦ by
      show imVec4 (ζ₂ 0) ∈ ForwardCone4D
      rw [← eucl_im_lt_iff_mem_forwardCone]
      have heucl_eq : (fun k : Fin 3 ↦ (ζ₂ 0 k.succ).im) = fun k : Fin 3 ↦ (w 0 k.succ).im := by
        funext k; simp [ζ₂, Fin.succ_ne_zero]
      have him0 : (ζ₂ 0 0).im = (w 0 0).im - ε₀ := by simp [ζ₂]
      have hcg_eq : coneGap4D (imVec4 (w 0)) = (w 0 0).im - eucl (fun k : Fin 3 ↦ (w 0 k.succ).im) := by
        unfold coneGap4D eucl imVec4; rw [Fin.sum_univ_three]; rfl
      rw [heucl_eq, him0]
      dsimp [ε₀]; linarith
    have hseam : seamJoin 0 0 ζ₁ ζ₂ = w := by
      funext j μ
      have hj0 : j = 0 := Fin.ext (by omega)
      subst hj0
      have hs : seamJoin 0 0 ζ₁ ζ₂ 0 μ = ζ₂ 0 μ - star (ζ₁ 0 μ) := by
        unfold seamJoin; simp
      rw [hs]
      by_cases hμ : μ = 0
      · subst hμ; simp [ζ₁, ζ₂]
      · simp [ζ₁, ζ₂, hμ]
    have hinn := inner_tubeStateKernel_eq_tubeKernel hC₀ hlaws ho4 hreal 0 0 hζ₁ hζ₂
    rw [hseam, hV0_const hζ₁, hV0_const hζ₂, inner_smul_left, inner_smul_right,
      inner_vac_vac, mul_one, Complex.conj_mul'] at hinn
    simpa [Complex.ofReal_pow] using hinn.symm
  -- Contradict `hPos_var`:
  obtain ⟨R, t₀, hR, ht₀, f, hf_bdd, hf_pos, hvar⟩ := hPos_var
  let F₁ : OffDiagSchwartzSubmodule 1 :=
    ⟨schwartzProdOfCpt 1 R (fun _ ↦ f) hR (fun _ ↦ hf_bdd),
      ⟨1, R, schwartzProdOfCpt_isOffDiagWithSep 1 (fun _ ↦ f) one_pos hR (fun _ ↦ hf_bdd)
        (fun i j hij ↦ (hij (Subsingleton.elim i j)).elim)⟩⟩
  let F₂ : OffDiagSchwartzSubmodule 2 := reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos
  have hS1 : S 1 F₁ = (∫ v : Spacetime4, f v) * c₀ := by
    rw [(tubeKernel_bridge_and_integrable hC₀ hlaws ho4 hreal 0 F₁ (fun _ _ j ↦ j.elim0)).2]
    have hcongr : ∀ x : SpacetimeN 1,
        F₁.1 x * tubeKernel hC₀ hlaws ho4 hreal 0 (wickDiff 0 x) = F₁.1 x * c₀ :=
      fun x ↦ by rw [hT0_const]
    simp_rw [hcongr, integral_mul_const]
    congr 1
    exact integral_prodOne R hR f (fun _ ↦ hf_bdd)
  have hord₂ : ∀ x : SpacetimeN 2, F₂.1 x ≠ 0 → ∀ j : Fin 1, 0 < x j.succ 0 - x j.castSucc 0 := by
    intro x hx j
    have hj0 : j = 0 := Subsingleton.elim j 0
    subst hj0
    dsimp [F₂] at hx
    rw [reflPair_apply] at hx
    have hx0 : f (timeReflEquiv4 (x 0)) ≠ 0 := fun h0 ↦ hx (by rw [h0, map_zero, zero_mul])
    have hx1 : f (x 1) ≠ 0 := right_ne_zero_of_mul hx
    have h0_le : t₀ ≤ -(x 0 0) := by simpa [timeReflEquiv4] using hf_pos (timeReflEquiv4 (x 0)) hx0
    have h1_le : t₀ ≤ x 1 0 := hf_pos (x 1) hx1
    show 0 < x 1 0 - x 0 0
    linarith
  have hS2 : S 2 F₂ = (((‖∫ v : Spacetime4, f v‖ ^ 2 * ‖c₀‖ ^ 2 : ℝ)) : ℂ) := by
    rw [(tubeKernel_bridge_and_integrable hC₀ hlaws ho4 hreal 1 F₂ hord₂).2]
    have hcongr : ∀ x : SpacetimeN 2,
        F₂.1 x * tubeKernel hC₀ hlaws ho4 hreal 1 (wickDiff 1 x) =
          if F₂.1 x = 0 then 0 else F₂.1 x * ((‖c₀‖ ^ 2 : ℝ) : ℂ) := by
      intro x
      by_cases hx : F₂.1 x = 0
      · simp [hx]
      · simp only [hx, ↓reduceIte]
        have hw_mem : wickDiff 1 x ∈ ForwardTubeSet 1 := by
          rw [ForwardTubeSet, Set.mem_ofPred_eq, ← tubeCoord_mem_tubeSet_iff, tubeCoord_wickDiff,
            mem_tubeSet_iff_mem_tubeNarrow_zero, realPt_mem_tubeNarrow]
          exact hord₂ x hx
        rw [hT1_const hw_mem]
    have hcongr2 : ∀ x : SpacetimeN 2,
        (if F₂.1 x = 0 then (0 : ℂ) else F₂.1 x * ((‖c₀‖ ^ 2 : ℝ) : ℂ)) =
          F₂.1 x * ((‖c₀‖ ^ 2 : ℝ) : ℂ) := fun x ↦ by split_ifs with hx <;> simp [hx]
    simp_rw [hcongr, hcongr2, integral_mul_const]
    dsimp [F₂]
    rw [integral_reflPair R hR t₀ ht₀ f hf_bdd hf_pos, Complex.conj_mul']
    push_cast; rfl
  change 0 < (S 2 F₂).re - ‖S 1 F₁‖ ^ 2 at hvar
  rw [hS2, hS1, Complex.ofReal_re, norm_mul, mul_pow, sub_self] at hvar
  exact lt_irrefl 0 hvar

end StateKernel

/-! ## Section 5. Unconditional Continuum Assembly, Statement `R`, `(W4)` Vacuum Uniqueness, and Sharpness Controls (`BP5`–`BP6`) -/

/-- **UNCONDITIONAL CONTINUUM CORE ASSEMBLY (`BP5a`, `groundedCore_of_offDiagLimit`):**
    Constructs a full `GroundedYangMills4DCore G L` directly from ANY lattice-origin off-diagonal
    Schwinger limit `S` satisfying `1 ≤ C₀`, `OffDiagLimitLaws C₀ S`, `O(4)` invariance `ho4`,
    reality `hreal`, `EuclideanFields S C_OS q_OS`, and `OSHasMassGap (osDataOfOffDiag ...) Δ`,
    with **ZERO** external continuum, cone, Borchers, or fiber hypotheses! -/
def groundedCore_of_offDiagLimit
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    (N_lat : ℕ → ℕ) (hN_pos : ∀ m : ℕ, 0 < N_lat m)
    (a_lat : ℕ → ℝ) (ha_pos : ∀ m : ℕ, 0 < a_lat m)
    (ha_tendsto_zero : Tendsto a_lat atTop (𝓝 0))
    (hIR_tendsto_atTop : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    (β_lat : ℕ → ℝ) (hβ_pos : ∀ m : ℕ, 0 < β_lat m)
    (hβ_tendsto_atTop : Tendsto β_lat atTop atTop)
    (φ_lat : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (hφ_gauge_inv : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m)))
      (g : Site4D (cube4 (N_lat m)) → G) (U : Link4D (cube4 (N_lat m)) → G),
      φ_lat m x (fun e ↦ g e.1 * U e * (g (e.1 + Pi.single e.2 1))⁻¹) = φ_lat m x U)
    (hφ_shift_cov : ∀ (m : ℕ) (x v : Site4D (cube4 (N_lat m))) (U : Link4D (cube4 (N_lat m)) → G),
      φ_lat m (x + v) (shiftConfig v U) = φ_lat m x U)
    (r_loc : ℕ → ℕ)
    (hr_loc_tendsto_zero : Tendsto (fun m : ℕ ↦ (r_loc m : ℝ) * a_lat m) atTop (𝓝 0))
    (hφ_local : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m))) (U V : Link4D (cube4 (N_lat m)) → G),
      (∀ e : Link4D (cube4 (N_lat m)), SiteNear4D (cube4 (N_lat m)) (r_loc m) x e.1 → U e = V e) →
      φ_lat m x U = φ_lat m x V)
    (hφ_cont : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m))), Continuous (φ_lat m x))
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hLattice_origin : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        haveI : NeZero (N_lat m) := ⟨(hN_pos m).ne'⟩
        latticeSchwinger L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m) n F.1)
        atTop (𝓝 (S n F)))
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀) (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n Q F) = S n F)
    (hreal : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F.1 x).im = 0) → (S n F).im = 0)
    {C_OS : ℝ} {q_OS : ℕ} (hEuclid : EuclideanFields S C_OS q_OS)
    {Δ : ℝ} (hgap : Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag (hlaws.osHyp hC₀)) Δ) :
    GroundedYangMills4DCore G L :=
  let W := wightmanOfOffDiag hC₀ hlaws ho4 hreal
  let hpos := wightmanOfOffDiag_borchersPosDef hC₀ hlaws ho4 hreal
  let hUW := wightmanGNSPoincare_laws W hpos
    (wightmanOfOffDiag_shift hC₀ hlaws ho4 hreal)
    (wightmanOfOffDiag_lorentz hC₀ hlaws ho4 hreal)
  { N_lat := N_lat
    hN_pos := hN_pos
    a_lat := a_lat
    ha_pos := ha_pos
    ha_tendsto_zero := ha_tendsto_zero
    hIR_tendsto_atTop := hIR_tendsto_atTop
    β_lat := β_lat
    hβ_pos := hβ_pos
    hβ_tendsto_atTop := hβ_tendsto_atTop
    φ_lat := φ_lat
    hφ_gauge_inv := hφ_gauge_inv
    hφ_shift_cov := hφ_shift_cov
    r_loc := r_loc
    hr_loc_tendsto_zero := hr_loc_tendsto_zero
    hφ_local := hφ_local
    hφ_cont := hφ_cont
    schwinger := S
    hLattice_origin := hLattice_origin
    hSchwinger_zero := hEuclid.1
    C_OS := C_OS
    q_OS := q_OS
    hC_OS_pos := hEuclid.2.1
    hSchwinger_tempered := hEuclid.2.2.1
    hSchwinger_shift := hEuclid.2.2.2.1
    hSchwinger_o4 := hEuclid.2.2.2.2.1
    hSchwinger_perm := hEuclid.2.2.2.2.2.1
    hSchwinger_rp2 := hEuclid.2.2.2.2.2.2.1
    H := wightmanSeparableHilbert hC₀ hlaws ho4 hreal
    Ω := wightmanGNSVacuum W hpos
    hΩ_norm := wightmanGNSVacuum_norm W hpos (wightmanOfOffDiag_zero hC₀ hlaws ho4 hreal)
    U_poincare := wightmanGNSPoincare W hpos
      (wightmanOfOffDiag_shift hC₀ hlaws ho4 hreal)
      (wightmanOfOffDiag_lorentz hC₀ hlaws ho4 hreal)
    hU_one := hUW.1
    hU_mul := hUW.2.1
    hU_vacuum := hUW.2.2.1
    hU_unitary := hUW.2.2.2.1
    hU_trans_cont := wightmanPoincare_trans_cont hC₀ hlaws ho4 hreal
    wightman := W
    hWightman_zero := wightmanOfOffDiag_zero hC₀ hlaws ho4 hreal
    hWightman_shift := wightmanOfOffDiag_shift hC₀ hlaws ho4 hreal
    hWightman_lorentz := wightmanOfOffDiag_lorentz hC₀ hlaws ho4 hreal
    hWightman_locality := wightmanOfOffDiag_locality hC₀ hlaws ho4 hreal
    wightmanState := wightmanGNSState W hpos
    hState_zero := wightmanGNSState_zero W hpos
    hState_dense := wightmanGNSState_dense W hpos
    hState_poincare := hUW.2.2.2.2
    hState_vacuum_inner := wightmanState_vacuum_inner_eq hC₀ hlaws ho4 hreal
    hState_inner := wightmanGNSState_inner W hpos
    tubeFn := tubeKernel hC₀ hlaws ho4 hreal
    hTube_holo := fun m j₀ μ₀ ζ₀ hζ₀ ↦ by
      let g_fn : (Fin m → Fin 4 → ℂ) → ℂ := tubeKernel hC₀ hlaws ho4 hreal m
      have hT : DifferentiableAt ℂ g_fn
          (Function.update ζ₀ j₀ (Function.update (ζ₀ j₀) μ₀ (ζ₀ j₀ μ₀))) := by
        rw [show Function.update ζ₀ j₀ (Function.update (ζ₀ j₀) μ₀ (ζ₀ j₀ μ₀)) = ζ₀ by simp]
        exact (tubeKernel_differentiableOn hC₀ hlaws ho4 hreal m).differentiableAt
          ((isOpen_forwardTubeSet m).mem_nhds hζ₀)
      have hmap : Differentiable ℂ
          (fun z : ℂ ↦ Function.update ζ₀ j₀ (Function.update (ζ₀ j₀) μ₀ z)) := by
        refine differentiable_pi.mpr fun j ↦ differentiable_pi.mpr fun μ ↦ ?_
        by_cases hj : j = j₀
        · subst hj
          by_cases hμ : μ = μ₀
          · subst hμ
            have heq : (fun z : ℂ ↦ Function.update ζ₀ j (Function.update (ζ₀ j) μ z) j μ) = id :=
              funext fun z ↦ by simp
            rw [heq]; exact differentiable_id
          · have heq : (fun z : ℂ ↦ Function.update ζ₀ j (Function.update (ζ₀ j) μ₀ z) j μ) =
                fun _ ↦ ζ₀ j μ := funext fun z ↦ by simp [hμ]
            rw [heq]; exact differentiable_const _
        · have heq : (fun z : ℂ ↦ Function.update ζ₀ j₀ (Function.update (ζ₀ j₀) μ₀ z) j μ) =
              fun _ ↦ ζ₀ j μ := funext fun z ↦ by simp [hj]
          rw [heq]; exact differentiable_const _
      change DifferentiableAt ℂ
        (g_fn ∘ fun z : ℂ ↦ Function.update ζ₀ j₀ (Function.update (ζ₀ j₀) μ₀ z))
        (ζ₀ j₀ μ₀)
      exact DifferentiableAt.comp (ζ₀ j₀ μ₀) hT (hmap (ζ₀ j₀ μ₀))
    hTube_schwinger_bridge := fun m F hord ↦
      (tubeKernel_bridge_and_integrable hC₀ hlaws ho4 hreal m F hord).2
    hTube_wightman_boundary := fun m η hη F ↦
      wightmanOfOffDiag_boundary hC₀ hlaws ho4 hreal m hη F
    Δ := Δ
    hΔ_pos := hgap.1
    hFourier_spec_all := wightman_fourier_spec_all hC₀ hlaws ho4 hreal hgap
    hFourier_spec_perp := wightman_fourier_spec_perp hC₀ hlaws ho4 hreal hgap
    U_tube := wightmanTubeOp hC₀ hlaws ho4 hreal
    hTube_real := wightmanTubeOp_real hC₀ hlaws ho4 hreal
    hTube_semigroup := wightmanTubeOp_semigroup hC₀ hlaws ho4 hreal
    hTube_lorentz := fun Λ x y hy ↦ wightmanTubeOp_lorentz hC₀ hlaws ho4 hreal Λ x y hy
    hTube_massGap := fun ψ x y hψ0 hy ↦
      wightmanTubeOp_massGap hC₀ hlaws ho4 hreal hgap ψ hψ0 x y hy }

/-- **CLAY SPEC §52.2 STATEMENT `R` (`BP5b`, `groundedYangMills4D_of_meshSchedule`):**
    Unconditional continuum reconstruction from lattice schedule inputs ALONE (`hN_even`, `ha_pos`,
    `ha_zero`, `hIR`, `hβ_pos`, `hβ_atTop`, `hV`, `hoffB`, `hrot`, `hgapV : MeshContraction ... Δ δ`,
    and `hUrsell4_lb`), with **ZERO** `hCone` or external relativistic hypotheses (strict Clay Spec
    §105 compliance; permanently closes all 7 continuum obligations of `YM Record §5.2`)! -/
theorem groundedYangMills4D_of_meshSchedule
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (hN_even : ∀ m : ℕ, Even (N_lat m))
    (a_lat : ℕ → ℝ) (ha_pos : ∀ m : ℕ, 0 < a_lat m) (ha_zero : Tendsto a_lat atTop (𝓝 0))
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    (β_lat : ℕ → ℝ) (hβ_pos : ∀ m : ℕ, 0 < β_lat m) (hβ_atTop : Tendsto β_lat atTop atTop)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
    (hf_im : ∀ v : Spacetime4, (f v).im = 0)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0)
    (hV : ∀ m : ℕ, 0 < latVar L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
      (plaqCubeCellField L.carrier.wilsonPlaq) R hR t₀ ht₀ f hf_bdd hf_pos)
    (C₀ : ℝ) (hC₀ : 1 ≤ C₀)
    (hoffB : ∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((N_lat m : ℝ) * a_lat m / 4) →
        |siteCorr L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
          (selfNorm L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (plaqCubeCellField L.carrier.wilsonPlaq) R hR t₀ ht₀ f hf_bdd hf_pos) k y| ≤
          C₀ ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3))))
    (hrot : ∀ (k : ℕ) (F : OffDiagSchwartzSubmodule k),
      Tendsto (fun m : ℕ ↦
        latticeSchwinger L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (selfNorm L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (plaqCubeCellField L.carrier.wilsonPlaq) R hR t₀ ht₀ f hf_bdd hf_pos) k
            (schwartzO4N k (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F.1) -
          latticeSchwinger L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (selfNorm L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (plaqCubeCellField L.carrier.wilsonPlaq) R hR t₀ ht₀ f hf_bdd hf_pos) k F.1)
        atTop (𝓝 0))
    {Δ δ : ℝ} (hΔ : 0 < Δ) (hδ : 0 < δ)
    (hgapV : MeshContraction
      (cubeFam L.carrier N_lat a_lat β_lat R hR t₀ ht₀ f hf_bdd hf_pos) Δ δ)
    (T₀ : SeparatedTestQuadruple4D) {δ4 : ℝ} (hδ4 : 0 < δ4)
    (hUrsell4_lb : ∀ᶠ m : ℕ in atTop,
      δ4 ≤ ‖ursellCumulant4
        (cubeFam L.carrier N_lat a_lat β_lat R hR t₀ ht₀ f hf_bdd hf_pos m) T₀‖) :
    Nonempty (GroundedYangMills4D G L) := by
  obtain ⟨ν, hν, S, hconv, hlaws, ho4, hEuc, hreal, hS, hgap_S, _⟩ :=
    carrier_cube_laws_gap_ball_mesh L.carrier N_lat hN_even a_lat ha_pos ha_zero hIR β_lat
      R hR t₀ ht₀ f hf_im hf_bdd hf_pos hV C₀ hC₀ hoffB hrot hΔ hδ hgapV
  have hgap_canon : Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag (hlaws.osHyp hC₀)) Δ := by
    convert hgap_S
  let φ_norm : ∀ k : ℕ, Site4D (cube4 (N_lat (ν k))) → (Link4D (cube4 (N_lat (ν k))) → G) → ℝ :=
    fun k ↦ selfNorm L.carrier.wilsonPlaq (β_lat (ν k)) (cube4 (N_lat (ν k))) (a_lat (ν k))
      (plaqCubeCellField L.carrier.wilsonPlaq) R hR t₀ ht₀ f hf_bdd hf_pos
  have hN_pos_sub : ∀ k : ℕ, 0 < N_lat (ν k) :=
    fun k ↦ Nat.pos_of_ne_zero (NeZero.ne (N_lat (ν k)))
  have hr_loc_sub : Tendsto (fun k : ℕ ↦ ((1 : ℕ) : ℝ) * a_lat (ν k)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ha_zero.comp hν.tendsto_atTop
  let core := groundedCore_of_offDiagLimit
    (fun k ↦ N_lat (ν k)) hN_pos_sub
    (fun k ↦ a_lat (ν k)) (fun k ↦ ha_pos (ν k)) (ha_zero.comp hν.tendsto_atTop)
    (hIR.comp hν.tendsto_atTop)
    (fun k ↦ β_lat (ν k)) (fun k ↦ hβ_pos (ν k)) (hβ_atTop.comp hν.tendsto_atTop)
    φ_norm
    (fun k ↦ (carrier_cube_selfNorm_laws L.carrier (β_lat (ν k)) (cube4 (N_lat (ν k)))
      (a_lat (ν k)) R hR t₀ ht₀ f hf_bdd hf_pos).1)
    (fun k ↦ (carrier_cube_selfNorm_laws L.carrier (β_lat (ν k)) (cube4 (N_lat (ν k)))
      (a_lat (ν k)) R hR t₀ ht₀ f hf_bdd hf_pos).2.1)
    (fun _ ↦ 1) hr_loc_sub
    (fun k ↦ (carrier_cube_selfNorm_laws L.carrier (β_lat (ν k)) (cube4 (N_lat (ν k)))
      (a_lat (ν k)) R hR t₀ ht₀ f hf_bdd hf_pos).2.2.1)
    (fun k ↦ (carrier_cube_selfNorm_laws L.carrier (β_lat (ν k)) (cube4 (N_lat (ν k)))
      (a_lat (ν k)) R hR t₀ ht₀ f hf_bdd hf_pos).2.2.2)
    S hconv hC₀ hlaws ho4 hreal hEuc hgap_canon
  have hExc : ∃ ψ : core.H, ⟪core.Ω, ψ⟫_ℂ = 0 ∧ ψ ≠ 0 :=
    onePoint_laplace_schwartz_excited hC₀ hlaws ho4 hreal hEuc.2.2.2.2.2.2.2
  have hUrs_ev : ∀ᶠ k : ℕ in atTop,
      δ4 ≤ ‖ursellCumulant4
        (cubeFam L.carrier N_lat a_lat β_lat R hR t₀ ht₀ f hf_bdd hf_pos (ν k)) T₀‖ :=
    hν.tendsto_atTop.eventually hUrsell4_lb
  have hUrs : ursellCumulant4 S T₀ ≠ 0 :=
    (ursellCumulant4_limit_nonzero_of_cauchy
      (fun k ↦ cubeFam L.carrier N_lat a_lat β_lat R hR t₀ ht₀ f hf_bdd hf_pos (ν k))
      S T₀ hconv hδ4 hUrs_ev).2.2
  exact ⟨{ core with
    hPos_variance := hEuc.2.2.2.2.2.2.2
    hExcited_nonempty := hExc
    hUrsell4_ne_zero := ⟨T₀, hUrs⟩ }⟩

/-- **VACUUM UNIQUENESS UP TO PHASE (`BP5c`, `(W4)` — `core_vacuum_unique_up_to_phase`):**
    In every `GroundedYangMills4DCore` assembled by `groundedCore_of_offDiagLimit`, any unit vector
    invariant under all spacetime translations `U_poincare ⟨a, 1⟩` equals `c • Ω` with `‖c‖ = 1`. -/
theorem core_vacuum_unique_up_to_phase
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    (Q : GroundedYangMills4DCore G L) (ψ : Q.H)
    (hψ : ∀ a : Spacetime4, Q.U_poincare ⟨a, 1⟩ ψ = ψ) (hnorm : ‖ψ‖ = 1) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ψ = c • Q.Ω :=
  vacuum_unique_up_to_phase_of_core Q ψ hψ hnorm

/-! ### Section 5b. Known Answers and Two-Sided Sharpness Controls (`BP6`) -/

/-- **KNOWN ANSWER `BP6a` (`modelS_borchersPosDef`):**
    The fair sign `modelS` satisfies `BorchersPosDef` unconditionally via `wightmanOfOffDiag_borchersPosDef`. -/
theorem modelS_borchersPosDef :
    BorchersPosDef (wightmanOfOffDiag le_rfl coin_limitLaws modelS_o4 modelS_real) :=
  wightmanOfOffDiag_borchersPosDef le_rfl coin_limitLaws modelS_o4 modelS_real

/-- **KNOWN ANSWER `BP6b` (`modelS_osWightmanState_norm_sq`):**
    On `modelS`, for every `m : ℕ` and `F : 𝓢(SpacetimeN (m + 1), ℂ)`,
    `‖osWightmanState ... (m + 1) F‖^2 = ‖∫ x, F x‖^2`. -/
theorem modelS_osWightmanState_norm_sq (m : ℕ) (F : SchwartzMap (SpacetimeN (m + 1)) ℂ) :
    ‖osWightmanState le_rfl coin_limitLaws modelS_o4 modelS_real (m + 1) F‖ ^ 2 =
      ‖∫ x : SpacetimeN (m + 1), F x‖ ^ 2 := by
  have h1 : ‖osWightmanState le_rfl coin_limitLaws modelS_o4 modelS_real (m + 1) F‖ ^ 2 =
      (inner ℂ (osWightmanState le_rfl coin_limitLaws modelS_o4 modelS_real (m + 1) F)
        (osWightmanState le_rfl coin_limitLaws modelS_o4 modelS_real (m + 1) F)).re := by
    have h := congrArg Complex.re (inner_self_eq_norm_sq_to_K (𝕜 := ℂ)
      (osWightmanState le_rfl coin_limitLaws modelS_o4 modelS_real (m + 1) F))
    simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re] at h
    exact h.symm
  have hcast : (m + 1) + (m + 1) = (m + 1 + m) + 1 := by omega
  rw [h1, osWightmanState_inner,
    ← wightmanOfOffDiag_cast le_rfl coin_limitLaws modelS_o4 modelS_real hcast
      (schwartzStarRevProd (m + 1) (m + 1) F F),
    modelS_wightmanOfOffDiag_succ (m + 1 + m)]
  have heven : evenWeight ((m + 1 + m) + 1) = 1 := by
    unfold evenWeight
    have hev : Even ((m + 1 + m) + 1) := ⟨m + 1, by omega⟩
    simp [hev]
  rw [heven, one_mul]
  have hmp : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : Fin ((m + 1 + m) + 1) ↦ Spacetime4)
        (finCongr hcast)) volume volume :=
    volume_measurePreserving_piCongrLeft _ (finCongr hcast)
  rw [← hmp.integral_comp' (fun w : SpacetimeN ((m + 1 + m) + 1) ↦
    schwartzCastN hcast (schwartzStarRevProd (m + 1) (m + 1) F F) w)]
  have h1_int : (∫ z : SpacetimeN ((m + 1) + (m + 1)),
      schwartzCastN hcast (schwartzStarRevProd (m + 1) (m + 1) F F)
        ((MeasurableEquiv.piCongrLeft (fun _ : Fin ((m + 1 + m) + 1) ↦ Spacetime4)
          (finCongr hcast)) z)) =
      ∫ z : SpacetimeN ((m + 1) + (m + 1)),
        star (F (leftRevCLM (m + 1) (m + 1) z)) * F (rightPartCLM (m + 1) (m + 1) z) := by
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    have hpi : (MeasurableEquiv.piCongrLeft (fun _ : Fin ((m + 1 + m) + 1) ↦ Spacetime4)
        (finCongr hcast)) z = fun k ↦ z (Fin.cast hcast.symm k) := by
      funext k; simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, finCongr]
    dsimp only; rw [hpi, schwartzCastN_apply]
    have hzz : (fun k ↦ z (Fin.cast hcast.symm (Fin.cast hcast k))) = z := by
      funext k; simp
    rw [hzz, schwartzStarRevProd_apply]
  rw [h1_int]
  have hblk : (∫ z : SpacetimeN ((m + 1) + (m + 1)),
      star (F (leftRevCLM (m + 1) (m + 1) z)) * F (rightPartCLM (m + 1) (m + 1) z)) =
      (∫ x : SpacetimeN (m + 1), star (F (fun k ↦ x (Fin.rev k)))) *
        (∫ y : SpacetimeN (m + 1), F y) := by
    let uL : SpacetimeN (m + 1) → ℂ := fun x ↦ star (F (fun k ↦ x (Fin.rev k)))
    let vR : SpacetimeN (m + 1) → ℂ := fun y ↦ F y
    have heq_fn : (fun z : SpacetimeN ((m + 1) + (m + 1)) ↦
        star (F (leftRevCLM (m + 1) (m + 1) z)) * F (rightPartCLM (m + 1) (m + 1) z)) =
        fun z ↦ uL (fun i ↦ z (Fin.castAdd (m + 1) i)) *
          vR (fun j ↦ z (Fin.natAdd (m + 1) j)) := by
      funext z; rfl
    rw [heq_fn]
    have hcomp := (measurePreserving_blockEquiv Spacetime4 (m + 1) (m + 1)).integral_comp'
      (fun p : SpacetimeN (m + 1) × SpacetimeN (m + 1) ↦ uL p.1 * vR p.2)
    exact hcomp.trans (integral_prod_mul uL vR)
  rw [hblk]
  have hrev_mp : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : Fin (m + 1) ↦ Spacetime4) Fin.revPerm).symm
      volume volume :=
    MeasurePreserving.symm _
      (volume_measurePreserving_piCongrLeft (fun _ : Fin (m + 1) ↦ Spacetime4) Fin.revPerm)
  have hleft_int : (∫ x : SpacetimeN (m + 1), star (F (fun k ↦ x (Fin.rev k)))) =
      star (∫ x : SpacetimeN (m + 1), F x) := by
    rw [← hrev_mp.integral_comp' (fun x : SpacetimeN (m + 1) ↦ star (F (fun k ↦ x (Fin.rev k)))),
      Complex.star_def, ← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    have happ : (MeasurableEquiv.piCongrLeft (fun _ : Fin (m + 1) ↦ Spacetime4) Fin.revPerm).symm x =
        fun k ↦ x (Fin.rev k) := rfl
    dsimp only; rw [happ, ← Complex.star_def]
    congr 2; funext k; simp [Fin.rev_rev]
  rw [hleft_int, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- **TWO-SIDED SHARPNESS CONTROL `BP6c` (`negDefWightman_refutes_borchersPosDef`):**
    Negating the non-vacuum Wightman distributions (`-W_{n+1}`) preserves translation, Lorentz,
    and permutation invariance yet strictly refutes `BorchersPosDef`. -/
theorem negDefWightman_refutes_borchersPosDef :
    ¬ BorchersPosDef negDefWightman :=
  negDefWightman_refutes_borchersPos.2.2.2.2

/-- **TWO-SIDED SHARPNESS CONTROL `BP6d` (`modelS_refutes_wightmanTubeOp_massGap`):**
    On the gapless fair sign `modelS`, `wightmanSeparableHilbert` admits a nonzero excited state
    `ψ ⊥ Ω_W` on which `wightmanTubeOp 0 ![1, 0, 0, 0]` acts as the identity, strictly violating
    exponential mass-gap decay `‖wightmanTubeOp 0 ![1, 0, 0, 0] ψ‖ ≤ e^{-Δ'} ‖ψ‖` for EVERY `Δ' > 0`
    (alongside `subGapFiber_refutes_tube_massGap` for `0 < m₀ < Δ'`). -/
theorem modelS_refutes_wightmanTubeOp_massGap {Δ' : ℝ} (hΔ' : 0 < Δ') :
    let W := wightmanOfOffDiag le_rfl coin_limitLaws modelS_o4 modelS_real
    let hpos := modelS_borchersPosDef
    ∃ ψ : wightmanSeparableHilbert le_rfl coin_limitLaws modelS_o4 modelS_real,
      inner ℂ (wightmanGNSVacuum W hpos) ψ = 0 ∧
      ψ ≠ 0 ∧
      Real.exp (-Δ' * properTime4D ![1, 0, 0, 0]) * ‖ψ‖ <
        ‖wightmanTubeOp le_rfl coin_limitLaws modelS_o4 modelS_real 0 ![1, 0, 0, 0] ψ‖ := by
  intro W hpos
  let b0 : SchwartzMap Spacetime4 ℂ := cubeBump4D 1 one_pos 0
  have hb0_bdd : ∀ (k : Fin 1) (v : Spacetime4), b0 v ≠ 0 → euclidNormSq4 v ≤ (2 : ℝ) ^ 2 := by
    intro _ v hv
    have hc := cubeBump4DRaw_coord_lt_of_ne_zero one_pos hv
    rw [euclidNormSq4_eq]
    have h0 : (v 0) ^ 2 ≤ 1 := by
      have := (hc 0).le; simp only [Pi.zero_apply, sub_zero] at this
      nlinarith [sq_abs (v 0), abs_nonneg (v 0)]
    have h1 : (v 1) ^ 2 ≤ 1 := by
      have := (hc 1).le; simp only [Pi.zero_apply, sub_zero] at this
      nlinarith [sq_abs (v 1), abs_nonneg (v 1)]
    have h2 : (v 2) ^ 2 ≤ 1 := by
      have := (hc 2).le; simp only [Pi.zero_apply, sub_zero] at this
      nlinarith [sq_abs (v 2), abs_nonneg (v 2)]
    have h3 : (v 3) ^ 2 ≤ 1 := by
      have := (hc 3).le; simp only [Pi.zero_apply, sub_zero] at this
      nlinarith [sq_abs (v 3), abs_nonneg (v 3)]
    linarith
  let F1 : SchwartzMap (SpacetimeN 1) ℂ := schwartzProdOfCpt 1 2 (fun _ ↦ b0) (by norm_num) hb0_bdd
  let ψ : wightmanSeparableHilbert le_rfl coin_limitLaws modelS_o4 modelS_real :=
    wightmanGNSState W hpos 1 F1
  let J := wightmanGNS_isometry_to_OSHilbertC le_rfl coin_limitLaws modelS_o4 modelS_real
  have hperp : inner ℂ (wightmanGNSVacuum W hpos) ψ = 0 := by
    rw [wightmanState_vacuum_inner_eq, modelS_wightmanOfOffDiag_succ 0]
    have hodd : evenWeight 1 = 0 := by unfold evenWeight; simp
    rw [hodd, zero_mul]
  have hInt_pos : 0 < (∫ v : Spacetime4, (b0 v).re) :=
    integral_pos_of_integrable_nonneg_nonzero
      (Complex.continuous_re.comp b0.continuous)
      (Complex.reCLM.integrable_comp b0.integrable)
      (fun v ↦ cubeBump4D_re_nonneg 1 one_pos 0 v)
      (cubeBump4D_re_center_pos 1 one_pos 0).ne'
  have hF1_int : ∫ x : SpacetimeN 1, F1 x = ∫ v : Spacetime4, b0 v :=
    integral_prodOne 2 (by norm_num) b0 hb0_bdd
  have hF1_re : (∫ x : SpacetimeN 1, F1 x).re = ∫ v : Spacetime4, (b0 v).re := by
    rw [hF1_int]
    simpa using (Complex.reCLM.integral_comp_comm b0.integrable).symm
  have hnorm_int_pos : 0 < ‖∫ x : SpacetimeN 1, F1 x‖ :=
    lt_of_lt_of_le (by rwa [hF1_re]) (Complex.re_le_norm _)
  have hψ_norm_sq : ‖ψ‖ ^ 2 = ‖∫ x : SpacetimeN 1, F1 x‖ ^ 2 := by
    rw [← J.norm_map ψ, wightmanGNS_isometry_state]
    exact modelS_osWightmanState_norm_sq 0 F1
  have hψ_pos : 0 < ‖ψ‖ := by
    have hsq_pos : 0 < ‖ψ‖ ^ 2 := by rw [hψ_norm_sq]; exact sq_pos_of_pos hnorm_int_pos
    nlinarith [norm_nonneg ψ]
  -- Every spacetime shift fixes `ψ` because `‖osWightmanState 1 (schwartzShiftN 1 a F1 - F1)‖^2 = 0`!
  have hshift_fix : ∀ a : Spacetime4,
      wightmanGNSPoincare W hpos
        (wightmanOfOffDiag_shift le_rfl coin_limitLaws modelS_o4 modelS_real)
        (wightmanOfOffDiag_lorentz le_rfl coin_limitLaws modelS_o4 modelS_real) ⟨a, 1⟩ ψ = ψ := by
    intro a
    apply J.injective
    have hUW := wightmanGNSPoincare_laws W hpos
      (wightmanOfOffDiag_shift le_rfl coin_limitLaws modelS_o4 modelS_real)
      (wightmanOfOffDiag_lorentz le_rfl coin_limitLaws modelS_o4 modelS_real)
    have hL1 : schwartzLorentzN 1 (1 : ProperOrthochronousLorentz4)⁻¹ F1 = F1 := by
      rw [inv_one]; ext x; change F1 (fun k ↦ Matrix.mulVec (1 : Matrix (Fin 4) (Fin 4) ℝ) (x k)) = _
      simp
    dsimp [ψ]
    rw [hUW.2.2.2.2 1 a 1 F1, hL1, wightmanGNS_isometry_state, wightmanGNS_isometry_state]
    apply sub_eq_zero.mp
    rw [← map_sub, ← norm_eq_zero]
    have hsq0 : ‖osWightmanState le_rfl coin_limitLaws modelS_o4 modelS_real 1
        (schwartzShiftN 1 a F1 - F1)‖ ^ 2 = 0 := by
      rw [modelS_osWightmanState_norm_sq 0]
      have hint_sub : (∫ x : SpacetimeN 1, (schwartzShiftN 1 a F1 - F1) x) = 0 := by
        change (∫ x : SpacetimeN 1, ((schwartzShiftN 1 a F1) x - F1 x)) = 0
        rw [integral_sub ((schwartzShiftN 1 a F1).integrable) F1.integrable]
        have hsh_int : (∫ x : SpacetimeN 1, (schwartzShiftN 1 a F1) x) = ∫ x : SpacetimeN 1, F1 x :=
          integral_sub_right_eq_self (fun x : SpacetimeN 1 ↦ F1 x) (fun _ ↦ a)
        rw [hsh_int, sub_self]
      rw [hint_sub, norm_zero, sq]; ring
    exact sq_eq_zero_iff.mp hsq0
  have htube_fix : wightmanTubeOp le_rfl coin_limitLaws modelS_o4 modelS_real 0 ![1, 0, 0, 0] ψ = ψ := by
    let U_P := wightmanGNSPoincare W hpos
      (wightmanOfOffDiag_shift le_rfl coin_limitLaws modelS_o4 modelS_real)
      (wightmanOfOffDiag_lorentz le_rfl coin_limitLaws modelS_o4 modelS_real)
    change (1 / Real.pi : ℝ) • ∫ s : ℝ, (1 / (1 + s ^ 2) : ℝ) • U_P ⟨0 + s • ![1, 0, 0, 0], 1⟩ ψ = ψ
    dsimp only [U_P]
    simp_rw [hshift_fix]
    rw [integral_smul_const, smul_smul]
    have hint_pi : ∫ s : ℝ, (1 / (1 + s ^ 2) : ℝ) = Real.pi := by
      simpa only [one_div] using integral_univ_inv_one_add_sq
    rw [hint_pi, one_div_mul_cancel Real.pi_pos.ne', one_smul]
  refine ⟨ψ, hperp, norm_pos_iff.mp hψ_pos, ?_⟩
  rw [htube_fix]
  have hpt1 : properTime4D ![1, 0, 0, 0] = 1 := by
    unfold properTime4D minkowskiSq4; norm_num
  rw [hpt1, mul_one]
  exact mul_lt_of_lt_one_left hψ_pos (Real.exp_lt_one_iff.mpr (by linarith))

end

end Aperanton.OSBorchersPositivityAndWightmanTarget4D
