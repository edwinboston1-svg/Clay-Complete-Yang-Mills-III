/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVMidpointO4KernelAndSymanzikRestoration4D
import Aperanton.LatticeGreenRiemannDiscretizationAndAxialSaddleDischarge4D
import Aperanton.LatticeCurvaturePropagatorLimitAndQuarticSaddlePinch4D
import Aperanton.FaithfulTwoLoopScheduleAndStaggeredSchur4D

/-!
# Small-Field All-Arity Wick Midpoint O(4) Expansion, Propagator Rate, and Schedule-Automatic hmid

WHAT IT BINDS. The four-dimensional periodic Wilson measure, the spanning-cut-set small-field good
event and its conditional k-site midpoint correlator, the all-arity O(4)-invariant Wick
distance-product kernel basis on Euclidean configuration space, the 6 x 6 continuum and lattice
transverse curvature covariance matrices, the 24-face hypercube central-difference Brillouin
symbol, and the Caswell-Jones two-loop running coupling schedules.

WHAT THE MODULE PROVES.

* SFMO0 (`wickEdgeProdKernelN`, `wickEdgeProdKernelN_o4Invariant_and_contDiffAt`,
  `sixBySix_fourCycle_trace_perturb_le`): constructs for every arity k and every loopless edge list
  the multi-pair Wick inverse-fourth-power distance-product kernel `wickEdgeProdKernelN`, proving
  exact O(4) invariance and C^2 regularity on every open off-diagonal half-shell, and proves the
  sharp 6 x 6 four-cycle trace perturbation inequality (with the all-ones 6^4 = 1296 witness).
* SFMO1 (`smallField_midpoint_propagator_and_beta_rate_tendsto_zero`,
  `centralDiff24Face_vs_oneSided_symbol_parity_foil`): proves nonnegativity and convergence to zero
  of the combined discrete-to-continuum lattice gluon propagator O((a_s / delta)^2) midpoint rate
  and small-field O(1 / (|beta_s| + 1)) perturbation rate along any refining octave selector and
  divergent coupling schedule, and contrasts the zero even-real defect of the 24-face hypercube
  central-difference symbol against the strictly negative one-sided real phase defect.
* SFMO2 (`SmallFieldWickMidpointExpansionHyp`,
  `spanningCutSetFiniteModeO4Midpoint_of_smallFieldWick`,
  `hmid_faithfulTwoLoop_twoLoop_and_lastCold_of_smallFieldWick`): discharges the spanning-cut-set
  finite-mode O(4) midpoint hypothesis from all-arity loopless `wickEdgeProdKernelN` small-field
  Wick expansion, and wires the faithful two-loop schedule, the Lie-group two-loop schedule, and
  the dyadic last-cold schedule (under unbounded coldness) automatically into the UV-window
  midpoint O(4) rotation-restoration clause with zero external schedule-divergence premise.

THE DOMAIN OF THE THEOREMS. SFMO0 holds on arbitrary-arity Euclidean configuration spaces and 6 x 6
real covariance matrices. SFMO1 and SFMO2 hold on compact connected simple Lie groups and faithful
matrix gauge carriers with positive confinement scale and nonzero base side.

ITS PLACE IN THE LIBRARY (2026-12-09). The text was accepted by the kernel beside the library on
2026-12-08 (16:45 EST) and entered the library on 2026-12-09 by hand, its first import line
changed to the library's name of the module it reads. The midpoint clause of the rotation
restoration (the fifth named statement of the finish line) is here FROM ONE named hypothesis,
`SmallFieldWickMidpointExpansionHyp`: on the spanning-cut-set good event the conditional
midpoint correlator of every arity is a finite combination of the loopless Wick kernels, with
coefficients that grow at most like a power of the logarithm of the spacing, within the sum of
the discretisation rate and the small-field rate. No module of the library proves that
hypothesis; the count read from root 961 stays seven.
-/

set_option autoImplicit false

namespace Aperanton.UVSmallFieldMidpointO4Discharge4D

open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D Aperanton.UnboundedCold
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D
open Aperanton.OffDiagOSDatum Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVCurvedCollarAndLatticeAF4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.SpanningCutSetLayer2ARotAFUrsellReduction4D
open Aperanton.FaithfulTwoLoopScheduleAndStaggeredSchur4D
open Aperanton.CoarseBallPropagatorSumAndBetaBallWeld4D
open Aperanton.UVMidpointO4KernelAndSymanzikRestoration4D

noncomputable section

/-! ## Section 0 (SFMO0). All-arity O(4) Wick edge-product kernels and 6x6 4-cycle perturbation -/

/-- All-arity loopless multigraph Wick distance-product kernel on `SpacetimeN k`: each directed
    propagator edge `e = (i, j)` contributes `1 / |x_i - x_j| ^ 4 = ((euclidNormSq4 (x i - x j)) ^
    2)⁻¹` (so a double edge yields `1 / |x_i - x_j| ^ 8` at `k = 2` and a 4-cycle yields
    `1 / (|x_{01}| |x_{12}| |x_{23}| |x_{30}|) ^ 4` at `k = 4`). -/
def wickEdgeProdKernelN (k : ℕ) (E : List (Fin k × Fin k)) (x : SpacetimeN k) : ℝ :=
  List.recOn E 1 fun e _ ih ↦ (1 / (euclidNormSq4 (x e.1 - x e.2)) ^ 2) * ih

/-- **`SFMO0` (`wickEdgeProdKernelN_o4Invariant_and_contDiffAt`).**
    For every arity `k : ℕ`, every loopless multigraph edge list `E : List (Fin k × Fin k)`
    (`∀ e ∈ E, e.1 ≠ e.2`), and every `0 < η`:
    1. `wickEdgeProdKernelN k E` is `O(4)`-invariant on all of `SpacetimeN k`;
    2. `wickEdgeProdKernelN k E` is `ContDiffAt ℝ 2` at every point of `offDiagOpenShell4D k η`. -/
theorem wickEdgeProdKernelN_o4Invariant_and_contDiffAt
    (k : ℕ) (E : List (Fin k × Fin k)) (hloop : ∀ e ∈ E, e.1 ≠ e.2) {η : ℝ} (hη : 0 < η) :
    (∀ (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (x : SpacetimeN k),
      wickEdgeProdKernelN k E (o4EquivN k Q x) = wickEdgeProdKernelN k E x) ∧
    (∀ y ∈ offDiagOpenShell4D k η,
      ContDiffAt ℝ (2 : ℕ) (wickEdgeProdKernelN k E) y) := by
  revert hloop
  refine List.recOn E ?_ ?_
  · exact fun _ ↦ ⟨fun _ _ ↦ rfl, fun _ _ ↦ contDiffAt_const⟩
  · intro e es ih hloop
    have he_ne : e.1 ≠ e.2 := hloop e List.mem_cons_self
    have hes_loop : ∀ e' ∈ es, e'.1 ≠ e'.2 :=
      fun e' he' ↦ hloop e' (List.mem_cons_of_mem e he')
    obtain ⟨ih_inv, ih_cd⟩ := ih hes_loop
    refine ⟨fun Q x ↦ ?_, fun y hy ↦ ?_⟩
    · change (1 / (euclidNormSq4 (o4EquivN k Q x e.1 - o4EquivN k Q x e.2)) ^ 2) *
          wickEdgeProdKernelN k es (o4EquivN k Q x) =
        (1 / (euclidNormSq4 (x e.1 - x e.2)) ^ 2) * wickEdgeProdKernelN k es x
      have hsub : o4EquivN k Q x e.1 - o4EquivN k Q x e.2 = o4Equiv4 Q (x e.1 - x e.2) := by
        funext μ
        change (Q.1.mulVec (x e.1)) μ - (Q.1.mulVec (x e.2)) μ = (Q.1.mulVec (x e.1 - x e.2)) μ
        rw [Matrix.mulVec_sub, Pi.sub_apply]
      rw [hsub, euclidNormSq4_o4Equiv4, ih_inv Q x]
    · change ContDiffAt ℝ (2 : ℕ)
        (fun x : SpacetimeN k ↦
          (1 / (euclidNormSq4 (x e.1 - x e.2)) ^ 2) * wickEdgeProdKernelN k es x) y
      have hns_cd :
          ContDiff ℝ (2 : ℕ) (fun x : SpacetimeN k ↦ (euclidNormSq4 (x e.1 - x e.2)) ^ 2) := by
        refine ContDiff.pow ?_ 2
        change ContDiff ℝ (2 : ℕ) (fun x : SpacetimeN k ↦ ∑ μ : Fin 4, (x e.1 μ - x e.2 μ) ^ 2)
        refine ContDiff.sum fun μ _ ↦ ?_
        have hci : ContDiff ℝ (2 : ℕ) (fun x : SpacetimeN k ↦ x e.1 μ) :=
          contDiff_pi.mp (contDiff_pi.mp contDiff_id e.1) μ
        have hcj : ContDiff ℝ (2 : ℕ) (fun x : SpacetimeN k ↦ x e.2 μ) :=
          contDiff_pi.mp (contDiff_pi.mp contDiff_id e.2) μ
        exact (hci.sub hcj).pow 2
      have hyij : η ^ 2 < euclidNormSq4 (y e.1 - y e.2) := hy e.1 e.2 he_ne
      have hne : (euclidNormSq4 (y e.1 - y e.2)) ^ 2 ≠ 0 :=
        (pow_pos (lt_trans (sq_pos_of_pos hη) hyij) 2).ne'
      exact (contDiffAt_const.div hns_cd.contDiffAt hne).mul (ih_cd y hy)

/-- **`SFMO0` (`sixBySix_fourCycle_trace_perturb_le`).**
    Sharp entrywise `6 × 6` four-cycle trace perturbation bound extending `CBPB2a` (`k = 2`) to
    four-point planar-square cycles (`k = 4`), together with the all-ones `6^4 = 1296` witness:
    whenever `|B r α β| ≤ B_cov` and `|(A r - B r) α β| ≤ η_cov` (`0 ≤ B_cov`, `0 ≤ η_cov`),
    `|(A 0 * A 1 * A 2 * A 3).trace - (B 0 * B 1 * B 2 * B 3).trace| ≤
      5184 * (B_cov + η_cov) ^ 3 * η_cov`. -/
theorem sixBySix_fourCycle_trace_perturb_le
    {A B : Fin 4 → Matrix (Fin 6) (Fin 6) ℝ} {B_cov η_cov : ℝ}
    (hB : 0 ≤ B_cov) (hη : 0 ≤ η_cov)
    (hBc : ∀ (r : Fin 4) (α β : Fin 6), |B r α β| ≤ B_cov)
    (hd : ∀ (r : Fin 4) (α β : Fin 6), |(A r - B r) α β| ≤ η_cov) :
    let J6 : Matrix (Fin 6) (Fin 6) ℝ := fun _ _ ↦ 1
    (J6 * J6 * J6 * J6).trace = 1296 ∧
    |(A 0 * A 1 * A 2 * A 3).trace - (B 0 * B 1 * B 2 * B 3).trace| ≤
      5184 * (B_cov + η_cov) ^ 3 * η_cov := by
  dsimp only
  have htr4 : ∀ M : Fin 4 → Matrix (Fin 6) (Fin 6) ℝ,
      (M 0 * M 1 * M 2 * M 3).trace =
        ∑ i₀ : Fin 6, ∑ i₃ : Fin 6, ∑ i₂ : Fin 6, ∑ i₁ : Fin 6,
          M 0 i₀ i₁ * M 1 i₁ i₂ * M 2 i₂ i₃ * M 3 i₃ i₀ := by
    intro M
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    simp_rw [Finset.sum_mul]
  set J6 : Matrix (Fin 6) (Fin 6) ℝ := fun _ _ ↦ 1
  have hJ : (J6 * J6 * J6 * J6).trace = 1296 := by
    rw [htr4 fun _ ↦ J6]
    dsimp only [J6]
    norm_num
  refine ⟨hJ, ?_⟩
  set M_hi : ℝ := B_cov + η_cov
  have hM_nn : 0 ≤ M_hi := by dsimp only [M_hi]; positivity
  have hAc : ∀ (r : Fin 4) (α β : Fin 6), |A r α β| ≤ M_hi := by
    intro r α β
    have h1 := abs_add_le (B r α β) ((A r - B r) α β)
    have hrw : B r α β + (A r - B r) α β = A r α β := by simp
    rw [hrw] at h1
    dsimp only [M_hi]
    linarith [hBc r α β, hd r α β]
  have hBc' : ∀ (r : Fin 4) (α β : Fin 6), |B r α β| ≤ M_hi :=
    fun r α β ↦ (hBc r α β).trans (by dsimp only [M_hi]; linarith)
  rw [htr4 A, htr4 B, ← Finset.sum_sub_distrib]
  have hpt : ∀ i₀ i₁ i₂ i₃ : Fin 6,
      |A 0 i₀ i₁ * A 1 i₁ i₂ * A 2 i₂ i₃ * A 3 i₃ i₀ -
        B 0 i₀ i₁ * B 1 i₁ i₂ * B 2 i₂ i₃ * B 3 i₃ i₀| ≤ 4 * M_hi ^ 3 * η_cov := by
    intro i₀ i₁ i₂ i₃
    set a0 := A 0 i₀ i₁; set a1 := A 1 i₁ i₂; set a2 := A 2 i₂ i₃; set a3 := A 3 i₃ i₀
    set b0 := B 0 i₀ i₁; set b1 := B 1 i₁ i₂; set b2 := B 2 i₂ i₃; set b3 := B 3 i₃ i₀
    have hid : a0 * a1 * a2 * a3 - b0 * b1 * b2 * b3 =
        (a0 - b0) * (a1 * a2 * a3) + b0 * ((a1 - b1) * (a2 * a3)) +
        (b0 * b1) * ((a2 - b2) * a3) + (b0 * b1 * b2) * (a3 - b3) := by ring
    rw [hid]
    have p_a123 : |a1 * a2 * a3| ≤ M_hi ^ 3 := by
      rw [abs_mul, abs_mul]
      have m12 := mul_le_mul (hAc 1 i₁ i₂) (hAc 2 i₂ i₃) (abs_nonneg _) hM_nn
      have m := mul_le_mul m12 (hAc 3 i₃ i₀) (by positivity) (by positivity)
      nlinarith
    have p_a23 : |a2 * a3| ≤ M_hi ^ 2 := by
      rw [abs_mul]
      have m := mul_le_mul (hAc 2 i₂ i₃) (hAc 3 i₃ i₀) (abs_nonneg _) hM_nn
      nlinarith
    have p_b01 : |b0 * b1| ≤ M_hi ^ 2 := by
      rw [abs_mul]
      have m := mul_le_mul (hBc' 0 i₀ i₁) (hBc' 1 i₁ i₂) (abs_nonneg _) hM_nn
      nlinarith
    have p_b012 : |b0 * b1 * b2| ≤ M_hi ^ 3 := by
      rw [abs_mul]
      have m := mul_le_mul p_b01 (hBc' 2 i₂ i₃) (abs_nonneg _) (by positivity)
      nlinarith
    have d0 : |a0 - b0| ≤ η_cov := hd 0 i₀ i₁
    have d1 : |a1 - b1| ≤ η_cov := hd 1 i₁ i₂
    have d2 : |a2 - b2| ≤ η_cov := hd 2 i₂ i₃
    have d3 : |a3 - b3| ≤ η_cov := hd 3 i₃ i₀
    have t1 : |(a0 - b0) * (a1 * a2 * a3)| ≤ M_hi ^ 3 * η_cov := by
      rw [abs_mul]; have m := mul_le_mul d0 p_a123 (abs_nonneg _) hη; nlinarith
    have t2 : |b0 * ((a1 - b1) * (a2 * a3))| ≤ M_hi ^ 3 * η_cov := by
      rw [abs_mul, abs_mul]
      have m1 := mul_le_mul d1 p_a23 (abs_nonneg _) hη
      have m2 := mul_le_mul (hBc' 0 i₀ i₁) m1 (by positivity) hM_nn
      nlinarith
    have t3 : |(b0 * b1) * ((a2 - b2) * a3)| ≤ M_hi ^ 3 * η_cov := by
      rw [abs_mul (b0 * b1) ((a2 - b2) * a3), abs_mul (a2 - b2) a3]
      have m1 := mul_le_mul d2 (hAc 3 i₃ i₀) (abs_nonneg _) hη
      have m2 := mul_le_mul p_b01 m1 (by positivity) (by positivity)
      nlinarith
    have t4 : |(b0 * b1 * b2) * (a3 - b3)| ≤ M_hi ^ 3 * η_cov := by
      rw [abs_mul]; have m := mul_le_mul p_b012 d3 (abs_nonneg _) (by positivity); nlinarith
    have ha1 := abs_add_le
      ((a0 - b0) * (a1 * a2 * a3) + b0 * ((a1 - b1) * (a2 * a3)) +
        (b0 * b1) * ((a2 - b2) * a3))
      ((b0 * b1 * b2) * (a3 - b3))
    have ha2 := abs_add_le
      ((a0 - b0) * (a1 * a2 * a3) + b0 * ((a1 - b1) * (a2 * a3)))
      ((b0 * b1) * ((a2 - b2) * a3))
    have ha3 := abs_add_le ((a0 - b0) * (a1 * a2 * a3)) (b0 * ((a1 - b1) * (a2 * a3)))
    linarith
  calc |∑ i₀ : Fin 6, (∑ i₃, ∑ i₂, ∑ i₁, A 0 i₀ i₁ * A 1 i₁ i₂ * A 2 i₂ i₃ * A 3 i₃ i₀ -
          ∑ i₃, ∑ i₂, ∑ i₁, B 0 i₀ i₁ * B 1 i₁ i₂ * B 2 i₂ i₃ * B 3 i₃ i₀)|
      ≤ ∑ i₀ : Fin 6, ∑ i₃ : Fin 6, ∑ i₂ : Fin 6, ∑ i₁ : Fin 6,
          |A 0 i₀ i₁ * A 1 i₁ i₂ * A 2 i₂ i₃ * A 3 i₃ i₀ -
            B 0 i₀ i₁ * B 1 i₁ i₂ * B 2 i₂ i₃ * B 3 i₃ i₀| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i₀ _ ↦ ?_)
        rw [← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i₃ _ ↦ ?_)
        rw [← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i₂ _ ↦ ?_)
        rw [← Finset.sum_sub_distrib]
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i₀ : Fin 6, ∑ _i₃ : Fin 6, ∑ _i₂ : Fin 6, ∑ _i₁ : Fin 6, (4 * M_hi ^ 3 * η_cov) :=
        Finset.sum_le_sum fun i₀ _ ↦ Finset.sum_le_sum fun i₃ _ ↦
          Finset.sum_le_sum fun i₂ _ ↦ Finset.sum_le_sum fun i₁ _ ↦ hpt i₀ i₁ i₂ i₃
    _ = 5184 * M_hi ^ 3 * η_cov := by norm_num; ring

/-! ## Section 1 (SFMO1). Midpoint propagator O((a_s/delta)^2) + O(1/beta_s) rate & symbol foil -/

/-- **`SFMO1` (`smallField_midpoint_propagator_and_beta_rate_tendsto_zero`).**
    For any refining coarse-octave selector `Tendsto s_mid atTop atTop` and any divergent coupling
    schedule `Tendsto β_sc atTop atTop` (`0 < ℓ_conf`, `0 ≤ C_disc`, `0 ≤ C_pert`), the combined
    discrete-to-continuum lattice gluon propagator midpoint discretization error and small-field
    perturbation rate `m ↦ C_disc * (twoLoopSpacing ℓ_conf M₁ (s_mid m) / δ) ^ 2 +
    C_pert / (|β_sc (s_mid m)| + 1)` is nonnegative at every rung and converges to `0`. -/
theorem smallField_midpoint_propagator_and_beta_rate_tendsto_zero
    {ℓ_conf δ C_disc C_pert : ℝ} (hℓ : 0 < ℓ_conf) (_hδ : 0 < δ)
    (hCd : 0 ≤ C_disc) (hCp : 0 ≤ C_pert) (M₁ : ℕ) [NeZero M₁]
    {s_mid : ℕ → ℕ} (hs_top : Tendsto s_mid atTop atTop)
    {β_sc : ℕ → ℝ} (hβ_top : Tendsto β_sc atTop atTop) :
    (∀ m : ℕ, 0 ≤ C_disc * (twoLoopSpacing ℓ_conf M₁ (s_mid m) / δ) ^ 2 +
      C_pert / (|β_sc (s_mid m)| + 1)) ∧
    Tendsto (fun m : ℕ ↦ C_disc * (twoLoopSpacing ℓ_conf M₁ (s_mid m) / δ) ^ 2 +
      C_pert / (|β_sc (s_mid m)| + 1)) atTop (𝓝 0) := by
  have hM₁ : 0 < M₁ := Nat.pos_of_ne_zero (NeZero.ne M₁)
  refine ⟨fun m ↦ add_nonneg (mul_nonneg hCd (sq_nonneg _))
    (div_nonneg hCp (by linarith [abs_nonneg (β_sc (s_mid m))])), ?_⟩
  have ha_zero : Tendsto (fun m : ℕ ↦ twoLoopSpacing ℓ_conf M₁ (s_mid m)) atTop (𝓝 0) :=
    (twoLoopSpacing_properties hℓ hM₁).2.2.2.comp hs_top
  have hdisc0 : Tendsto (fun m : ℕ ↦ C_disc * (twoLoopSpacing ℓ_conf M₁ (s_mid m) / δ) ^ 2)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ ↦ twoLoopSpacing ℓ_conf M₁ (s_mid m) / δ) atTop (𝓝 (0 / δ)) :=
      ha_zero.div_const δ
    rw [zero_div] at h1
    have h2 := (h1.pow 2).const_mul C_disc
    rwa [zero_pow two_ne_zero, mul_zero] at h2
  have hden_top : Tendsto (fun m : ℕ ↦ |β_sc (s_mid m)| + 1) atTop atTop := by
    have habs_top : Tendsto (fun m : ℕ ↦ |β_sc (s_mid m)|) atTop atTop :=
      tendsto_atTop_mono (fun m ↦ le_abs_self _) (hβ_top.comp hs_top)
    exact tendsto_atTop_add_const_right atTop 1 habs_top
  have hpert0 : Tendsto (fun m : ℕ ↦ C_pert / (|β_sc (s_mid m)| + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden_top
  simpa only [add_zero] using hdisc0.add hpert0

/-- **`SFMO1` (`centralDiff24Face_vs_oneSided_symbol_parity_foil`).**
    Contrasts the 24-face hypercube central-difference symbol (`CBPB1`: exact `0` even-real defect
    and `≤ (a^2 / 6) * |u|^3` imaginary cubic remainder for all `0 < a` and `u : ℝ`) against the
    1-sided forward-difference real phase defect `(cos(a * u) - 1) / a`, proving it is strictly
    negative (`< 0`) at the PoC-W2.2 benchmark `a = 1 / 5, u = 1`. -/
theorem centralDiff24Face_vs_oneSided_symbol_parity_foil :
    (∀ {a : ℝ}, 0 < a → ∀ u : ℝ,
      ((1 + Real.cos (a * u)) / 2) * ((Real.cos (a * u) - 1) / a) -
          (-Real.sin (a * u) / 2) * (Real.sin (a * u) / a) = 0 ∧
        |Real.sin (a * u) / a - u| ≤ (a ^ 2 / 6) * |u| ^ 3) ∧
    (Real.cos ((1 / 5 : ℝ) * 1) - 1) / (1 / 5 : ℝ) < 0 := by
  refine ⟨fun {a} ha u ↦ ⟨(centralDiffSinSym_parity_and_cubic_le ha u).1,
    (centralDiffSinSym_parity_and_cubic_le ha u).2.2⟩, ?_⟩
  rw [mul_one]
  -- For θ = 1/5 ∈ (0, 2), 1 - cos θ = 2 sin²(θ/2) > 0 since θ/2 = 1/10 ∈ (0, π)
  have hpi_gt : (1 / 10 : ℝ) < Real.pi := lt_trans (by norm_num) Real.pi_gt_three
  have hsin_pos : 0 < Real.sin (1 / 10 : ℝ) := Real.sin_pos_of_pos_of_lt_pi (by norm_num) hpi_gt
  have hcos_lt : Real.cos (1 / 5 : ℝ) < 1 := by
    have h2 : (1 / 5 : ℝ) = 2 * (1 / 10 : ℝ) := by norm_num
    rw [h2, Real.cos_two_mul']
    nlinarith [Real.sin_sq_add_cos_sq (1 / 10 : ℝ), sq_pos_of_pos hsin_pos]
  exact div_neg_of_neg_of_pos (by linarith) (by norm_num)

/-! ## Section 2 (SFMO2). Small-field Wick midpoint discharge and schedule-automatic hmid -/

/-- All-arity small-field conditional `plaqCubeCellField` Wick + perturbation midpoint hypothesis
    on `spanningCutSetGoodEvent4D`: at each `2 ≤ k`, `0 < δ`, `0 < R_s`, `condSiteCorrSitesMid4D`
    approximates a finite linear combination of loopless `wickEdgeProdKernelN k (E_mode l)` basis
    kernels (`|α m l| ≤ C_α * (1 + |log a_m|)^{p_k}`) within the discrete-to-continuum propagator
    + small-field rate `C_disc * (a_{s_mid m} / δ)^2 + C_pert / (|β_sc (s_mid m)| + 1)`. -/
def SmallFieldWickMidpointExpansionHyp
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) : Prop :=
  ∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ {δ R_s : ℝ}, 0 < δ → 0 < R_s →
    ∃ (ε₀ C_α C_disc C_pert : ℝ) (L p_k : ℕ)
      (E_mode : Fin L → List (Fin k × Fin k))
      (α : ℕ → Fin L → ℝ) (s_mid : ℕ → ℕ),
      0 < ε₀ ∧ 0 ≤ C_α ∧ 0 ≤ C_disc ∧ 0 ≤ C_pert ∧
      Tendsto s_mid atTop atTop ∧
      (∀ l : Fin L, ∀ e ∈ E_mode l, e.1 ≠ e.2) ∧
      ∀ᶠ m : ℕ in atTop,
        let a_m := twoLoopSpacing ℓ_conf M₁ m
        let N_m := twoLoopTorusSide M₁ K m
        let Z_m := canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m
        let φ_m := faithfulRescaledCubeField F_sc Z_m (β_sc m) (cube4 N_m)
        let E_m := spanningCutSetGoodEvent4D F_sc ε₀ N_m (dyadicConfBase M₁ m)
        (∀ l : Fin L, |α m l| ≤ C_α * (1 + |Real.log a_m|) ^ p_k) ∧
        (∀ n : Fin k → Fin 4 → ℤ,
          gridMidpointN a_m k n ∈ offDiagShell4D k δ →
          (∀ i : Fin k, euclidNormSq4 (gridMidpointN a_m k n i) ≤ R_s ^ 2) →
          |condSiteCorrSitesMid4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 N_m) E_m φ_m k
              (fun i ↦ idxSite (cube4 N_m) (n i)) -
            ∑ l : Fin L, α m l * wickEdgeProdKernelN k (E_mode l) (gridMidpointN a_m k n)| ≤
            C_disc * (twoLoopSpacing ℓ_conf M₁ (s_mid m) / δ) ^ 2 +
              C_pert / (|β_sc (s_mid m)| + 1))

/-- **`SFMO2` (`spanningCutSetFiniteModeO4Midpoint_of_smallFieldWick`).**
    Discharges `SpanningCutSetFiniteModeO4MidpointHyp` from `0 < ℓ_conf`, `Tendsto β_sc atTop
    atTop`, and `SmallFieldWickMidpointExpansionHyp` via `SFMO0` and `SFMO1`. -/
theorem spanningCutSetFiniteModeO4Midpoint_of_smallFieldWick
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁]
    (K : ℕ → ℕ) {β_sc : ℕ → ℝ} (hβ_top : Tendsto β_sc atTop atTop)
    (hwick : SmallFieldWickMidpointExpansionHyp F_sc ℓ_conf M₁ K β_sc) :
    SpanningCutSetFiniteModeO4MidpointHyp F_sc ℓ_conf M₁ K β_sc := by
  intro k hk δ R_s hδ hRs
  obtain ⟨ε₀, C_α, C_disc, C_pert, L, p_k, E_mode, α, s_mid,
    hε₀, hCα, hCd, hCp, hs_top, hloop, hev⟩ := hwick hk hδ hRs
  obtain ⟨hε_nn, hε_zero⟩ :=
    smallField_midpoint_propagator_and_beta_rate_tendsto_zero hℓ hδ hCd hCp M₁ hs_top hβ_top
  refine ⟨ε₀, L, (fun l ↦ wickEdgeProdKernelN k (E_mode l)), α,
    (fun m ↦ C_disc * (twoLoopSpacing ℓ_conf M₁ (s_mid m) / δ) ^ 2 +
      C_pert / (|β_sc (s_mid m)| + 1)),
    C_α, p_k, hε₀, hε_nn, hε_zero, hCα,
    (fun l ↦ (wickEdgeProdKernelN_o4Invariant_and_contDiffAt k (E_mode l) (hloop l)
      (half_pos hδ)).1),
    (fun l ↦ (wickEdgeProdKernelN_o4Invariant_and_contDiffAt k (E_mode l) (hloop l)
      (half_pos hδ)).2),
    hev⟩

/-- **`SFMO2` (`hmid_faithfulTwoLoop_twoLoop_and_lastCold_of_smallFieldWick`).**
    Wires `SmallFieldWickMidpointExpansionHyp` directly to the UV-window `hmid` clause along:
    1. `faithfulTwoLoopBetaSchedule F_sc β_cross δβ` (`2 * faithfulOneLoopSlope F_sc ≤ β_cross`,
       `∀ m, -faithfulOneLoopSlope F_sc ≤ δβ m`);
    2. `twoLoopBetaSchedule G_sc L_sc β_cross δβ` (`2 * oneLoopBetaSlope4D G_sc L_sc ≤ β_cross`,
       `∀ m, -oneLoopBetaSlope4D G_sc L_sc ≤ δβ m`);
    3. `dyadicLastColdSchedule G_sc L_sc M₁` under `UnboundedCold (swapDefect4D G_sc
       L_sc.carrier.wilsonPlaq)` — discharging `Tendsto β_sc atTop atTop` automatically in all
       three cases with zero external schedule-divergence premise. -/
theorem hmid_faithfulTwoLoop_twoLoop_and_lastCold_of_smallFieldWick
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) :
    (∀ {β_cross : ℝ}, 2 * faithfulOneLoopSlope F_sc ≤ β_cross →
      ∀ {δβ : ℕ → ℝ}, (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ m) →
      SmallFieldWickMidpointExpansionHyp F_sc ℓ_conf M₁ K
        (faithfulTwoLoopBetaSchedule F_sc β_cross δβ) →
      ∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ {δ R_s : ℝ} (F_s : OffDiagSchwartzSubmodule k),
        IsOffDiagWithSep k δ R_s F_s.1 →
        ∃ (K_iso : ℕ → SpacetimeN k → ℝ) (ε_mid : ℕ → ℝ) (C_reg : ℝ) (p_k : ℕ),
          (∀ m : ℕ, 0 ≤ ε_mid m) ∧ Tendsto ε_mid atTop (𝓝 0) ∧ 0 ≤ C_reg ∧
          (∀ (m : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (x : SpacetimeN k),
            K_iso m (o4EquivN k Q x) = K_iso m x) ∧
          (∀ (m : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ),
            ContDiff ℝ (2 : ℕ)
              (fun x : SpacetimeN k ↦
                schwartzO4N k Q⁻¹ F_s.1 x * ((K_iso m x : ℝ) : ℂ))) ∧
          ∀ᶠ m : ℕ in atTop,
            (∀ (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (x : SpacetimeN k),
              ‖fderiv ℝ (fderiv ℝ
                (fun z : SpacetimeN k ↦
                  schwartzO4N k Q⁻¹ F_s.1 z * ((K_iso m z : ℝ) : ℂ))) x‖ ≤
                C_reg * (1 + |Real.log (twoLoopSpacing ℓ_conf M₁ m)|) ^ p_k) ∧
            (∀ n : Fin k → Fin 4 → ℤ,
              gridMidpointN (twoLoopSpacing ℓ_conf M₁ m) k n ∈ offDiagShell4D k δ →
              (∀ i : Fin k,
                euclidNormSq4 (gridMidpointN (twoLoopSpacing ℓ_conf M₁ m) k n i) ≤ R_s ^ 2) →
              |siteCorrSites F_sc.wilsonPlaq
                  (faithfulTwoLoopBetaSchedule F_sc β_cross δβ m)
                  (cube4 (twoLoopTorusSide M₁ K m))
                  (faithfulRescaledCubeField F_sc
                    (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
                    (faithfulTwoLoopBetaSchedule F_sc β_cross δβ m)
                    (cube4 (twoLoopTorusSide M₁ K m))) k
                  (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m)) (n i)) -
                K_iso m (gridMidpointN (twoLoopSpacing ℓ_conf M₁ m) k n)| ≤
                ε_mid m)) ∧
    (∀ {β_cross : ℝ}, 2 * oneLoopBetaSlope4D G_sc L_sc ≤ β_cross →
      ∀ {δβ : ℕ → ℝ}, (∀ m : ℕ, -oneLoopBetaSlope4D G_sc L_sc ≤ δβ m) →
      SmallFieldWickMidpointExpansionHyp F_sc ℓ_conf M₁ K
        (twoLoopBetaSchedule G_sc L_sc β_cross δβ) →
      ∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ {δ R_s : ℝ} (F_s : OffDiagSchwartzSubmodule k),
        IsOffDiagWithSep k δ R_s F_s.1 →
        ∃ (K_iso : ℕ → SpacetimeN k → ℝ) (ε_mid : ℕ → ℝ) (C_reg : ℝ) (p_k : ℕ),
          (∀ m : ℕ, 0 ≤ ε_mid m) ∧ Tendsto ε_mid atTop (𝓝 0) ∧ 0 ≤ C_reg ∧
          (∀ (m : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (x : SpacetimeN k),
            K_iso m (o4EquivN k Q x) = K_iso m x) ∧
          (∀ (m : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ),
            ContDiff ℝ (2 : ℕ)
              (fun x : SpacetimeN k ↦
                schwartzO4N k Q⁻¹ F_s.1 x * ((K_iso m x : ℝ) : ℂ))) ∧
          ∀ᶠ m : ℕ in atTop,
            (∀ (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (x : SpacetimeN k),
              ‖fderiv ℝ (fderiv ℝ
                (fun z : SpacetimeN k ↦
                  schwartzO4N k Q⁻¹ F_s.1 z * ((K_iso m z : ℝ) : ℂ))) x‖ ≤
                C_reg * (1 + |Real.log (twoLoopSpacing ℓ_conf M₁ m)|) ^ p_k) ∧
            (∀ n : Fin k → Fin 4 → ℤ,
              gridMidpointN (twoLoopSpacing ℓ_conf M₁ m) k n ∈ offDiagShell4D k δ →
              (∀ i : Fin k,
                euclidNormSq4 (gridMidpointN (twoLoopSpacing ℓ_conf M₁ m) k n i) ≤ R_s ^ 2) →
              |siteCorrSites F_sc.wilsonPlaq
                  (twoLoopBetaSchedule G_sc L_sc β_cross δβ m)
                  (cube4 (twoLoopTorusSide M₁ K m))
                  (faithfulRescaledCubeField F_sc
                    (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
                    (twoLoopBetaSchedule G_sc L_sc β_cross δβ m)
                    (cube4 (twoLoopTorusSide M₁ K m))) k
                  (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m)) (n i)) -
                K_iso m (gridMidpointN (twoLoopSpacing ℓ_conf M₁ m) k n)| ≤
                ε_mid m)) ∧
    (UnboundedCold (swapDefect4D G_sc L_sc.carrier.wilsonPlaq) →
      SmallFieldWickMidpointExpansionHyp F_sc ℓ_conf M₁ K
        (dyadicLastColdSchedule G_sc L_sc M₁) →
      ∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ {δ R_s : ℝ} (F_s : OffDiagSchwartzSubmodule k),
        IsOffDiagWithSep k δ R_s F_s.1 →
        ∃ (K_iso : ℕ → SpacetimeN k → ℝ) (ε_mid : ℕ → ℝ) (C_reg : ℝ) (p_k : ℕ),
          (∀ m : ℕ, 0 ≤ ε_mid m) ∧ Tendsto ε_mid atTop (𝓝 0) ∧ 0 ≤ C_reg ∧
          (∀ (m : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (x : SpacetimeN k),
            K_iso m (o4EquivN k Q x) = K_iso m x) ∧
          (∀ (m : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ),
            ContDiff ℝ (2 : ℕ)
              (fun x : SpacetimeN k ↦
                schwartzO4N k Q⁻¹ F_s.1 x * ((K_iso m x : ℝ) : ℂ))) ∧
          ∀ᶠ m : ℕ in atTop,
            (∀ (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (x : SpacetimeN k),
              ‖fderiv ℝ (fderiv ℝ
                (fun z : SpacetimeN k ↦
                  schwartzO4N k Q⁻¹ F_s.1 z * ((K_iso m z : ℝ) : ℂ))) x‖ ≤
                C_reg * (1 + |Real.log (twoLoopSpacing ℓ_conf M₁ m)|) ^ p_k) ∧
            (∀ n : Fin k → Fin 4 → ℤ,
              gridMidpointN (twoLoopSpacing ℓ_conf M₁ m) k n ∈ offDiagShell4D k δ →
              (∀ i : Fin k,
                euclidNormSq4 (gridMidpointN (twoLoopSpacing ℓ_conf M₁ m) k n i) ≤ R_s ^ 2) →
              |siteCorrSites F_sc.wilsonPlaq
                  (dyadicLastColdSchedule G_sc L_sc M₁ m)
                  (cube4 (twoLoopTorusSide M₁ K m))
                  (faithfulRescaledCubeField F_sc
                    (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
                    (dyadicLastColdSchedule G_sc L_sc M₁ m)
                    (cube4 (twoLoopTorusSide M₁ K m))) k
                  (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m)) (n i)) -
                K_iso m (gridMidpointN (twoLoopSpacing ℓ_conf M₁ m) k n)| ≤
                ε_mid m)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro β_cross hβc δβ hδ_lo hwick
    have hβ_top : Tendsto (faithfulTwoLoopBetaSchedule F_sc β_cross δβ) atTop atTop := by
      set c₁ := faithfulOneLoopSlope F_sc
      have hcR := F_sc.hc_R_pos
      have hc₁ : 0 < c₁ := by unfold c₁ faithfulOneLoopSlope; positivity
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlin_top : Tendsto (fun m : ℕ ↦ (β_cross - c₁) + (m : ℝ) * (c₁ * Real.log 2))
          atTop atTop :=
        tendsto_atTop_add_const_left atTop (β_cross - c₁)
          (Tendsto.atTop_mul_const (mul_pos hc₁ hlog2) tendsto_natCast_atTop_atTop)
      refine tendsto_atTop_mono (fun m ↦ ?_) hlin_top
      unfold faithfulTwoLoopBetaSchedule; dsimp only
      have hu_ge2 : 2 ≤ β_cross / c₁ + (m : ℝ) * Real.log 2 := by
        have hd : 2 ≤ β_cross / c₁ := (le_div_iff₀ hc₁).mpr hβc
        have hm0 : 0 ≤ (m : ℝ) * Real.log 2 := by positivity
        linarith
      have hlog_nn : 0 ≤ Real.log (β_cross / c₁ + (m : ℝ) * Real.log 2) :=
        Real.log_nonneg (by linarith)
      have h2l_nn : 0 ≤ c₁ * (51 / 121 : ℝ) * Real.log (β_cross / c₁ + (m : ℝ) * Real.log 2) :=
        mul_nonneg (by positivity) hlog_nn
      linarith [hδ_lo m]
    exact hmid_uvWindow_of_spanningCutSet_finiteModeO4 F_sc hℓ M₁ K hβ_top
      (spanningCutSetFiniteModeO4Midpoint_of_smallFieldWick F_sc hℓ M₁ K hβ_top hwick)
  · intro β_cross hβc δβ hδ_lo hwick
    have hβ_top : Tendsto (twoLoopBetaSchedule G_sc L_sc β_cross δβ) atTop atTop :=
      (twoLoopBetaSchedule_pos_and_tendsto_atTop G_sc L_sc hβc hδ_lo).2.2
    exact hmid_uvWindow_of_spanningCutSet_finiteModeO4 F_sc hℓ M₁ K hβ_top
      (spanningCutSetFiniteModeO4Midpoint_of_smallFieldWick F_sc hℓ M₁ K hβ_top hwick)
  · intro hU hwick
    have hM₁ : 0 < M₁ := Nat.pos_of_ne_zero (NeZero.ne M₁)
    have hβ_top : Tendsto (dyadicLastColdSchedule G_sc L_sc M₁) atTop atTop :=
      (unboundedCold_iff_tendsto_dyadicLastColdSchedule G_sc L_sc hM₁).mp hU
    exact hmid_uvWindow_of_spanningCutSet_finiteModeO4 F_sc hℓ M₁ K hβ_top
      (spanningCutSetFiniteModeO4Midpoint_of_smallFieldWick F_sc hℓ M₁ K hβ_top hwick)

end

end Aperanton.UVSmallFieldMidpointO4Discharge4D
