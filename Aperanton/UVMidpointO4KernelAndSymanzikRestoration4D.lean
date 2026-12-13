/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D
import Aperanton.SpanningCutSetLayer2ARotAFUrsellReduction4D
import Aperanton.UVSourceCarryingRGAndWeylO4Weld4D
import Aperanton.UVSignedPerm384AndLayer2ASynthesis4D

/-!
# Midpoint O(4) Kernel Compact-Shell Jet Bounds, Spanning-Cut-Set Excision, and hmid Restoration

WHAT IT BINDS. The four-dimensional Wilson lattice expectation and multi-point midpoint correlation
functions of the centered rescaled 24-face hypercube cell field on the dyadic two-loop four-torus,
the spanning-cut-set small-field good event, the one-loop Weyl anomalous-dimension contraction
product, hyperoctahedral quartic anisotropy, and the O(4) midpoint restoration clause of the
UV-window two-loop Layer-2A target bundles of Root 883.

WHAT THE MODULE PROVES.

* UMOR0 (`condExpectMid4D`, `condSiteCorrSitesMid4D`,
  `ymExpect4D_goodEvent_excision_siteCorrSites_all_arity`,
  `spanningCutSet_rescaled_siteCorrSites_excision_tendsto_zero`): for every compact topological
  group, continuous plaquette function, real coupling, four-torus, continuous site field bounded by
  B, arity k, and measurable good event whose complement weight is at most 1/2, the unconditional
  k-point site correlator differs from `condSiteCorrSitesMid4D` by at most 4 * B^k times the
  complement weight; specialized to the canonically rescaled faithful cube field on the
  spanning-cut-set good event at the dyadic base radius along any divergent coupling schedule, this
  excision remainder is bounded at every arity k by a nonnegative deterministic sequence converging
  to 0.
* UMOR1 (`compactOffDiagShell_c2_jet_bound`, `multiPairInvNormPow8KernelN`,
  `multiPairInvNormPow8KernelN_o4Invariant_and_contDiffAt`): by Heine-Borel compactness of the
  closed off-diagonal ball-shell inside the half-threshold open off-diagonal shell, every kernel
  that is twice continuously differentiable on the open half-shell automatically admits a finite
  uniform bound on its value, first Frechet derivative, and second Frechet derivative across the
  compact shell; constructs the all-arity O(4)-invariant smooth multi-pair inverse-eighth-power
  curvature kernel `multiPairInvNormPow8KernelN`.
* UMOR2 (`SpanningCutSetFiniteModeO4MidpointHyp`,
  `testFreeOffDiagMidpoint_of_spanningCutSet_finiteModeO4`,
  `hmid_uvWindow_of_spanningCutSet_finiteModeO4`): discharges the test-free off-diagonal midpoint
  hypothesis and the exact O(4) midpoint restoration clause of both UV-window two-loop Layer-2A
  target bundles from a divergent coupling schedule and `SpanningCutSetFiniteModeO4MidpointHyp`
  (requiring zero Schwartz test functions, zero manual Frechet-derivative bounds, and zero
  large-field configurations).
* UMOR3 (`weyl_and_symanzik_combined_rate_tendsto_zero`): proves nonnegativity and convergence to 0
  of the combined quadratic Brillouin midpoint discretization error and 7/11 one-loop Weyl
  anomalous-dimension contraction product.
* UMOR4 (`zero_beta_siteCorrSites_midpoint_eventually_zero`,
  `zero_beta_hmid_uvWindow_unconditional`, `hypercubicQuartic4_anisotropy_and_su2_midpoint_anchor`):
  at zero coupling with divergent torus-growth exponent, proves eventual vanishing of all separated
  midpoint k-point site correlations (2 <= k) via (1, k - 1) unit-cube link disjointness and
  discharges the full O(4) midpoint restoration clause unconditionally at zero coupling, paired
  with the Pythagorean (3/5, 4/5) hypercubic quartic anisotropy control (337 / 625 != 1) and
  concrete SU(2) midpoint anchors.

THE DOMAIN OF THE THEOREMS. UMOR0 general excision holds on every compact second-countable
Hausdorff topological group with Borel Haar measure, continuous plaquette function, and four-torus.
UMOR1 holds on Euclidean configuration spaces at arbitrary arity k with positive separation and
radius. UMOR0 spanning-cut-set decay, UMOR2, UMOR3, and UMOR4 hold on faithful matrix gauge
carriers over compact groups with positive confinement scale and nonzero initial lattice base side.
GRADE AT ENTRY (2026-12-08, the desk; root 934).

WHAT IT BINDS. Wilson's expectation ymExpect4D and the k-point site correlators siteCorrSites
of the centred rescaled 24-face cell field on the dyadic two-loop torus, the spanning-cut-set
event spanningCutSetGoodEvent4D at the dyadic base radius, and the clause hmid (the rotation
clause at the grid midpoints) of the two short-distance bundles of root 883.

WHAT IT PROVES.
(1) UMOR0 (condExpectMid4D, condSiteCorrSitesMid4D,
    ymExpect4D_goodEvent_excision_siteCorrSites_all_arity,
    spanningCutSet_rescaled_siteCorrSites_excision_tendsto_zero): for a measurable event whose
    complement weighs at most 1/2 and a continuous site field bounded by B, the k-point site
    correlator differs from the one conditioned on the event by at most 4 B^k times the
    complement's weight, at every arity k; for the rescaled cell field and the
    spanning-cut-set event, along every schedule that tends to infinity, that remainder is at
    most a nonnegative sequence that tends to 0, at every arity.
(2) UMOR1 (compactOffDiagShell_c2_jet_bound, multiPairInvNormPow8KernelN,
    multiPairInvNormPow8KernelN_o4Invariant_and_contDiffAt): a kernel that is twice
    continuously differentiable on the open half shell has a finite uniform bound of its
    value and of its first and second derivatives on the closed shell inside (compactness);
    the kernel sum over the pairs i != j of c_AF / |x_i - x_j|^8 is O(4)-invariant and twice
    continuously differentiable off the diagonals.
(3) UMOR2 (SpanningCutSetFiniteModeO4MidpointHyp,
    testFreeOffDiagMidpoint_of_spanningCutSet_finiteModeO4,
    hmid_uvWindow_of_spanningCutSet_finiteModeO4): from a schedule that tends to infinity and
    SpanningCutSetFiniteModeO4MidpointHyp, the test-free midpoint statement
    TestFreeOffDiagMidpointHyp and the clause hmid of both bundles, at every arity k >= 2.
(4) UMOR3 (weyl_and_symanzik_combined_rate_tendsto_zero): the sum of the quadratic
    discretization error at the midpoints and of the product of the one-loop contraction
    factors with the exponent 7/11 is nonnegative and tends to 0.
(5) UMOR4 (zero_beta_siteCorrSites_midpoint_eventually_zero,
    zero_beta_hmid_uvWindow_unconditional,
    hypercubicQuartic4_anisotropy_and_su2_midpoint_anchor): at the coupling 0 with a torus
    exponent that tends to infinity every separated midpoint k-point correlator (k >= 2)
    vanishes eventually, and the clause hmid holds at the schedule 0 with no hypothesis; the
    quartic invariant of the cube at (3/5, 4/5, 0, 0) is 337/625 and differs from its value 1
    at (1, 0, 0, 0); the constants of SU(2).

HOW IT MEETS THE OTHER ROOTS. The clause hmid of root 883's bundles is reduced to ONE
statement about the ensemble conditioned on the small-field event; the excision at every
arity and the derivative bounds on the shell, which the clause asks with Schwartz test
functions, are proved here.

ITS STRENGTH. The clause hmid is derived from SpanningCutSetFiniteModeO4MidpointHyp, a
hypothesis: for every arity k >= 2, separation delta and radius R_s there are eps0 > 0,
finitely many kernels K_base l that do not depend on m, are O(4)-invariant and twice
continuously differentiable on the open half shell, coefficients alpha m l bounded by
C_alpha (1 + |log a_m|)^(p_k), and eps_sym m tending to 0, such that eventually in m the
k-point correlator CONDITIONED on the spanning-cut-set event, at every grid midpoint of the
shell inside the radius, is within eps_sym m of the sum of alpha m l K_base l. The
restoration of the rotations by the conditioned correlators is asked; the unconditional
statement at the coupling 0 is a degenerate instance.

THE DOMAIN OF ITS THEOREMS. The general excision of UMOR0: every compact second countable
Hausdorff group with its Haar measure, every continuous plaquette function, every 4D torus.
UMOR1: Euclidean configuration spaces at every arity, positive separation and radius. The
decay of UMOR0 and UMOR2 to UMOR4: faithful matrix carriers over compact groups, a positive
confinement scale, a nonzero base side; UMOR2 along schedules that tend to infinity.

THE CONTROL WORKS: the false claim (the quartic invariant of the cube takes the same value
at (3/5, 4/5, 0, 0) and at (1, 0, 0, 0); the module proves them different) is rejected with a
type mismatch at the claim, LEAN_RC=1.

Every one of the fourteen names of the module's header is a declaration of the module.
-/

set_option autoImplicit false

namespace Aperanton.UVMidpointO4KernelAndSymanzikRestoration4D

open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.OffDiagOSDatum Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SUNCompactSimpleLieGroup4D Aperanton.PerturbativeUVDriftCone4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVCurvedCollarAndLatticeAF4D
open Aperanton.LatticePlanarSquareCumulant4D
open Aperanton.AnisotropyDim6Suppression4D
open Aperanton.UVSourceCarryingRGAndWeylO4Weld4D
open Aperanton.UVSignedPerm384AndLayer2ASynthesis4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.SpanningCutSetLayer2ARotAFUrsellReduction4D
open Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D

noncomputable section

/-! ## Section 0 (UMOR0). All-arity Wilson good-event excision on siteCorrSites -/

/-- Conditional Wilson mean on a measurable good event `E ⊆ Link4D N → G`. -/
def condExpectMid4D (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (E : Set (Link4D N → G)) (f : (Link4D N → G) → ℝ) : ℝ :=
  ymExpect4D G s β N (Set.indicator E f) /
    ymExpect4D G s β N (Set.indicator E (fun _ ↦ (1 : ℝ)))

/-- Conditional `k`-point site correlation function under `condExpectMid4D`. -/
def condSiteCorrSitesMid4D (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (E : Set (Link4D N → G)) (φ : Site4D N → (Link4D N → G) → ℝ)
    (k : ℕ) (σ : Fin k → Site4D N) : ℝ :=
  condExpectMid4D G s β N E (fun U ↦ ∏ i : Fin k, φ (σ i) U)

private lemma ymExpect4D_indicator_excision_umor
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    {E : Set (Link4D N → G)} (hE : MeasurableSet E)
    (hp_half : ymExpect4D G s β N (Set.indicator Eᶜ (fun _ ↦ (1 : ℝ))) ≤ 1 / 2)
    {f : (Link4D N → G) → ℝ} (hf_cont : Continuous f) {M : ℝ} (hM : 0 ≤ M)
    (hf_bd : ∀ U, |f U| ≤ M) :
    |ymExpect4D G s β N f| ≤ M ∧
    |ymExpect4D G s β N f - condExpectMid4D G s β N E f| ≤
      4 * M * ymExpect4D G s β N (Set.indicator Eᶜ (fun _ ↦ (1 : ℝ))) := by
  set p_bad := ymExpect4D G s β N (Set.indicator Eᶜ (fun _ ↦ (1 : ℝ)))
  set P_E := ymExpect4D G s β N (Set.indicator E (fun _ ↦ (1 : ℝ)))
  set μ := linkHaar4D G N
  set Z := wilsonPartition4D G s β N
  have hZ_pos : 0 < Z := wilsonPartition4D_pos G hs β N
  have hB_cont : Continuous (wilsonBoltzmann4D s β (N := N)) :=
    continuous_wilsonBoltzmann4D G hs β
  have hB_nn : ∀ U : Link4D N → G, 0 ≤ wilsonBoltzmann4D s β U :=
    fun _ ↦ (Real.exp_pos _).le
  have h1_int : Integrable (fun U : Link4D N → G ↦ wilsonBoltzmann4D s β U * (1 : ℝ)) μ :=
    (hB_cont.mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hf_int : Integrable (fun U : Link4D N → G ↦ wilsonBoltzmann4D s β U * f U) μ :=
    (hB_cont.mul hf_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hind_mul : ∀ (A : Set (Link4D N → G)) (g : (Link4D N → G) → ℝ),
      (fun U ↦ wilsonBoltzmann4D s β U * Set.indicator A g U) =
        Set.indicator A (fun U ↦ wilsonBoltzmann4D s β U * g U) := fun A g ↦ by
    funext U
    by_cases hU : U ∈ A <;> simp [hU]
  have hsplit_any : ∀ (g : (Link4D N → G) → ℝ), Continuous g →
      ymExpect4D G s β N g =
        ymExpect4D G s β N (Set.indicator E g) + ymExpect4D G s β N (Set.indicator Eᶜ g) := by
    intro g hg
    have hg_int : Integrable (fun U : Link4D N → G ↦ wilsonBoltzmann4D s β U * g U) μ :=
      (hB_cont.mul hg).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    unfold ymExpect4D
    rw [← add_div, hind_mul E g, hind_mul Eᶜ g,
      ← integral_add (hg_int.indicator hE) (hg_int.indicator hE.compl)]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun U ↦ ?_)
    by_cases hU : U ∈ E <;> simp [hU]
  have hsum1 : P_E + p_bad = 1 := by
    have h1 := hsplit_any (fun _ ↦ (1 : ℝ)) continuous_const
    have hconst1 : ymExpect4D G s β N (fun _ ↦ (1 : ℝ)) = 1 := by
      unfold ymExpect4D; simp only [mul_one]; exact div_self hZ_pos.ne'
    linarith
  have hp_nn : 0 ≤ p_bad := by
    dsimp only [p_bad]; unfold ymExpect4D
    refine div_nonneg (integral_nonneg fun U ↦ ?_) hZ_pos.le
    rw [congrFun (hind_mul Eᶜ (fun _ ↦ (1 : ℝ))) U]
    exact Set.indicator_nonneg (fun V _ ↦ by rw [mul_one]; exact hB_nn V) U
  have hPE_pos : 0 < P_E := by linarith
  have hbd_ind : ∀ (A : Set (Link4D N → G)), MeasurableSet A →
      |ymExpect4D G s β N (Set.indicator A f)| ≤
        M * ymExpect4D G s β N (Set.indicator A (fun _ ↦ (1 : ℝ))) := by
    intro A hA
    unfold ymExpect4D
    rw [abs_div, abs_of_pos hZ_pos, ← mul_div_assoc, hind_mul A f,
      hind_mul A (fun _ ↦ (1 : ℝ))]
    refine div_le_div_of_nonneg_right ?_ hZ_pos.le
    rw [← integral_const_mul]
    calc |∫ U, Set.indicator A (fun U ↦ wilsonBoltzmann4D s β U * f U) U ∂μ|
        ≤ ∫ U, |Set.indicator A (fun U ↦ wilsonBoltzmann4D s β U * f U) U| ∂μ :=
          abs_integral_le_integral_abs
      _ ≤ ∫ U, M * Set.indicator A (fun U ↦ wilsonBoltzmann4D s β U * (1 : ℝ)) U ∂μ := by
          refine integral_mono (hf_int.indicator hA).abs ((h1_int.indicator hA).const_mul M)
            fun U ↦ ?_
          by_cases hU : U ∈ A
          · simp only [Set.indicator_of_mem hU, abs_mul, abs_of_nonneg (hB_nn U), mul_one]
            calc wilsonBoltzmann4D s β U * |f U| ≤ wilsonBoltzmann4D s β U * M :=
                  mul_le_mul_of_nonneg_left (hf_bd U) (hB_nn U)
              _ = M * wilsonBoltzmann4D s β U := mul_comm _ _
          · simp [hU]
  have hbd_full : |ymExpect4D G s β N f| ≤ M := by
    unfold ymExpect4D
    rw [abs_div, abs_of_pos hZ_pos, div_le_iff₀ hZ_pos]
    calc |∫ U, wilsonBoltzmann4D s β U * f U ∂μ|
        ≤ ∫ U, |wilsonBoltzmann4D s β U * f U| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ U, M * (wilsonBoltzmann4D s β U * (1 : ℝ)) ∂μ :=
          integral_mono hf_int.abs (h1_int.const_mul M) fun U ↦ by
            rw [abs_mul, abs_of_nonneg (hB_nn U), mul_one]
            calc wilsonBoltzmann4D s β U * |f U| ≤ wilsonBoltzmann4D s β U * M :=
                  mul_le_mul_of_nonneg_left (hf_bd U) (hB_nn U)
              _ = M * wilsonBoltzmann4D s β U := mul_comm _ _
      _ = M * Z := by rw [integral_const_mul]; simp only [mul_one]; rfl
  refine ⟨hbd_full, ?_⟩
  have hsplit_f := hsplit_any f hf_cont
  have hrew : ymExpect4D G s β N f - condExpectMid4D G s β N E f =
      (ymExpect4D G s β N (Set.indicator Eᶜ f) - p_bad * ymExpect4D G s β N f) / P_E := by
    change ymExpect4D G s β N f - ymExpect4D G s β N (Set.indicator E f) / P_E = _
    have hm1 : ymExpect4D G s β N f * P_E + ymExpect4D G s β N f * p_bad =
        ymExpect4D G s β N f := by
      calc ymExpect4D G s β N f * P_E + ymExpect4D G s β N f * p_bad
          = ymExpect4D G s β N f * (P_E + p_bad) := by ring
        _ = ymExpect4D G s β N f := by rw [hsum1, mul_one]
    field_simp [hPE_pos.ne']
    linarith [hm1, hsplit_f]
  rw [hrew, abs_div, abs_of_pos hPE_pos, div_le_iff₀ hPE_pos]
  have htri := abs_sub (ymExpect4D G s β N (Set.indicator Eᶜ f))
    (p_bad * ymExpect4D G s β N f)
  have h1 := hbd_ind Eᶜ hE.compl
  have h2 : |p_bad * ymExpect4D G s β N f| ≤ M * p_bad := by
    rw [abs_mul, abs_of_nonneg hp_nn]
    nlinarith [mul_le_mul_of_nonneg_left hbd_full hp_nn]
  have hPE_ge : 1 / 2 ≤ P_E := by linarith
  nlinarith [mul_nonneg hM hp_nn]

/-- **`UMOR0` (`ymExpect4D_goodEvent_excision_siteCorrSites_all_arity`).**
    For every compact group `G`, continuous `s`, `β`, 4-torus `N`, continuous site field `φ`
    satisfying `|φ x U| ≤ B` (`0 ≤ B`), arity `k : ℕ`, and measurable good event `E` with
    complement weight `p_bad ≤ 1 / 2`:
    `|siteCorrSites s β N φ k σ - condSiteCorrSitesMid4D G s β N E φ k σ| ≤ 4 * B ^ k * p_bad`. -/
theorem ymExpect4D_goodEvent_excision_siteCorrSites_all_arity
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    {φ : Site4D N → (Link4D N → G) → ℝ} (hφ_cont : ∀ x : Site4D N, Continuous (φ x))
    {B : ℝ} (hB : 0 ≤ B) (hφ_bd : ∀ (x : Site4D N) (U : Link4D N → G), |φ x U| ≤ B)
    {E : Set (Link4D N → G)} (hE : MeasurableSet E)
    (hp_half : ymExpect4D G s β N (Set.indicator Eᶜ (fun _ ↦ (1 : ℝ))) ≤ 1 / 2)
    (k : ℕ) (σ : Fin k → Site4D N) :
    |siteCorrSites s β N φ k σ - condSiteCorrSitesMid4D G s β N E φ k σ| ≤
      4 * B ^ k * ymExpect4D G s β N (Set.indicator Eᶜ (fun _ ↦ (1 : ℝ))) := by
  have hprod_cont : Continuous (fun U : Link4D N → G ↦ ∏ i : Fin k, φ (σ i) U) :=
    continuous_finsetProd _ fun i _ ↦ hφ_cont (σ i)
  have hprod_bd : ∀ U : Link4D N → G, |∏ i : Fin k, φ (σ i) U| ≤ B ^ k := by
    intro U
    rw [Finset.abs_prod]
    calc (∏ i : Fin k, |φ (σ i) U|)
        ≤ ∏ _i : Fin k, B :=
          Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ hφ_bd (σ i) U
      _ = B ^ k := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact (ymExpect4D_indicator_excision_umor hs β N hE hp_half hprod_cont (pow_nonneg hB k)
    hprod_bd).2

private lemma faithful_wilsonPlaq_abs_and_one_pos_umor
    {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d) :
    (∀ u : G, |F.wilsonPlaq u| ≤ F.wilsonPlaq 1) ∧ 0 < F.wilsonPlaq 1 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) F.two_le_dim)
  have hone : F.wilsonPlaq 1 = (d : ℝ) := by
    have hud : (d : ℝ) - F.wilsonPlaq 1 = unitaryDefect (repToUnitaryHom F.rep 1) := rfl
    rw [map_one] at hud
    have h0 := unitaryDefect_eq_half_frobNorm_sub_sq (1 : Matrix.unitaryGroup (Fin d) ℂ)
    change unitaryDefect (1 : Matrix.unitaryGroup (Fin d) ℂ) =
      (1 / 2 : ℝ) * frobNorm ((1 : Matrix (Fin d) (Fin d) ℂ) - 1) ^ 2 at h0
    rw [sub_self, frobNorm_zero] at h0
    linarith
  refine ⟨fun u ↦ ?_, by linarith⟩
  rw [hone]
  exact abs_charPlaq_le_dim G F.rep u

private lemma kappaBanachUV_pos_umor : 0 < kappaBanachUV := by
  unfold kappaBanachUV kappaInf
  have hs3 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hlog : 0 < Real.log (2 + Real.sqrt 3) := Real.log_pos (by linarith)
  linarith

/-- **`UMOR0` (`spanningCutSet_rescaled_siteCorrSites_excision_tendsto_zero`).**
    Along any divergent coupling schedule `Tendsto β_sc atTop atTop` (`0 < ℓ_conf`, `0 < ε₀`),
    for **every** arity `k : ℕ`, conditioning `siteCorrSites` of `faithfulRescaledCubeField` onto
    `spanningCutSetGoodEvent4D F_sc ε₀ (twoLoopTorusSide M₁ K m) (dyadicConfBase M₁ m)` incurs an
    excision error bounded by a deterministic sequence `ε_exc_k m → 0`. -/
theorem spanningCutSet_rescaled_siteCorrSites_excision_tendsto_zero
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf ε₀ : ℝ} (hℓ : 0 < ℓ_conf) (hε₀ : 0 < ε₀)
    {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ)
    {β_sc : ℕ → ℝ} (hβ_top : Tendsto β_sc atTop atTop) (k : ℕ) :
    ∃ ε_exc : ℕ → ℝ,
      (∀ m : ℕ, 0 ≤ ε_exc m) ∧
      Tendsto ε_exc atTop (𝓝 0) ∧
      ∀ᶠ m : ℕ in atTop,
        let N_m := twoLoopTorusSide M₁ K m
        let R_m := dyadicConfBase M₁ m
        let Z_m := canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m
        let φ_m := faithfulRescaledCubeField F_sc Z_m (β_sc m) (cube4 N_m)
        let E_m := spanningCutSetGoodEvent4D F_sc ε₀ N_m R_m
        ∀ σ : Fin k → Site4D (cube4 N_m),
          |siteCorrSites F_sc.wilsonPlaq (β_sc m) (cube4 N_m) φ_m k σ -
            condSiteCorrSitesMid4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 N_m) E_m φ_m k σ| ≤
            ε_exc m := by
  have hM₁ : 0 < M₁ := Nat.pos_of_ne_zero (NeZero.ne M₁)
  have hM₁R : (0 : ℝ) < (M₁ : ℝ) := Nat.cast_pos.mpr hM₁
  have hcR : 0 < F_sc.c_R := F_sc.hc_R_pos
  have hκ : 0 < kappaBanachUV := kappaBanachUV_pos_umor
  set C_lf : ℝ := 48 * 81 * (4 / Real.log (100 / 81)) ^ 4
  have hClf_pos : 0 < C_lf := by
    dsimp only [C_lf]
    have hlog_pos : 0 < Real.log (100 / 81) := Real.log_pos (by norm_num)
    positivity
  let p_tail : ℕ → ℝ := fun m ↦
    C_lf * Real.exp (-(kappaBanachUV * (dyadicConfBase M₁ m : ℝ)))
  let ε_exc : ℕ → ℝ := fun m ↦
    4 * (2 * canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) ^ k * p_tail m
  have hZ_pos : ∀ m : ℕ, 0 < canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m := by
    intro m
    have ha := (twoLoopSpacing_properties hℓ hM₁).1 m
    unfold canonicalCubeScale
    positivity
  have hε_nn : ∀ m : ℕ, 0 ≤ ε_exc m := fun m ↦ by
    dsimp only [ε_exc, p_tail]
    have hZ := hZ_pos m
    have h2Z : 0 ≤ (2 * canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) ^ k :=
      pow_nonneg (by linarith) k
    positivity
  have hp_zero : Tendsto p_tail atTop (𝓝 0) := by
    have h2_top : Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ m) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt one_lt_two
    have harg_top : Tendsto (fun m : ℕ ↦ kappaBanachUV * (dyadicConfBase M₁ m : ℝ))
        atTop atTop := by
      have h1 : Tendsto (fun m : ℕ ↦ (kappaBanachUV * (M₁ : ℝ)) * (2 : ℝ) ^ m) atTop atTop :=
        Tendsto.const_mul_atTop (mul_pos hκ hM₁R) h2_top
      refine h1.congr fun m ↦ ?_
      unfold dyadicConfBase; push_cast; ring
    have hexp0 : Tendsto (fun m : ℕ ↦ Real.exp (-(kappaBanachUV * (dyadicConfBase M₁ m : ℝ))))
        atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp harg_top)
    simpa only [p_tail, mul_zero] using hexp0.const_mul C_lf
  have hε_zero : Tendsto ε_exc atTop (𝓝 0) := by
    let C₀ : ℝ := 2 * (F_sc.c_R⁻¹ * ((M₁ : ℝ) / ℓ_conf) ^ 4)
    have hC₀_pos : 0 < C₀ := by dsimp only [C₀]; positivity
    let deg : ℕ := 4 * k + 1
    have hfac_pos : (0 : ℝ) < (Nat.factorial deg : ℝ) := by
      exact_mod_cast Nat.factorial_pos deg
    let A_c : ℝ := 4 * C₀ ^ k * C_lf * (Nat.factorial deg : ℝ) /
      (kappaBanachUV * (M₁ : ℝ)) ^ deg
    have hmaj_zero : Tendsto (fun m : ℕ ↦ A_c * (1 / 2 : ℝ) ^ m) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul A_c
    refine squeeze_zero hε_nn (fun m ↦ ?_) hmaj_zero
    have ha_eq : twoLoopSpacing ℓ_conf M₁ m = ℓ_conf / ((M₁ : ℝ) * (2 : ℝ) ^ m) := by
      have h1 := (twoLoopSpacing_properties hℓ hM₁).2.1 m
      unfold dyadicConfBase at h1
      have hden : (M₁ : ℝ) * (2 : ℝ) ^ m ≠ 0 := by positivity
      push_cast at h1
      field_simp [hden] at h1 ⊢
      linarith
    have h2Z_eq : 2 * canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m =
        C₀ * ((2 : ℝ) ^ m) ^ 4 := by
      unfold canonicalCubeScale
      rw [ha_eq, inv_div, div_pow, mul_pow]
      dsimp only [C₀]
      field_simp [hℓ.ne']
    have hR_eq : (dyadicConfBase M₁ m : ℝ) = (M₁ : ℝ) * (2 : ℝ) ^ m := by
      unfold dyadicConfBase; push_cast; ring
    have harg_pos : 0 < kappaBanachUV * ((M₁ : ℝ) * (2 : ℝ) ^ m) := by positivity
    have hexp_ge := Real.pow_div_factorial_le_exp
      (kappaBanachUV * ((M₁ : ℝ) * (2 : ℝ) ^ m)) harg_pos.le deg
    have hexp_inv : Real.exp (-(kappaBanachUV * ((M₁ : ℝ) * (2 : ℝ) ^ m))) ≤
        (Nat.factorial deg : ℝ) / (kappaBanachUV * ((M₁ : ℝ) * (2 : ℝ) ^ m)) ^ deg := by
      rw [Real.exp_neg, le_div_iff₀ (pow_pos harg_pos deg), inv_mul_le_iff₀ (Real.exp_pos _)]
      have h := (div_le_iff₀ hfac_pos).mp hexp_ge
      linarith
    dsimp only [ε_exc, p_tail]
    rw [h2Z_eq, hR_eq, mul_pow, ← pow_mul]
    have h4C_nn : 0 ≤ 4 * (C₀ ^ k * ((2 : ℝ) ^ m) ^ (4 * k)) :=
      mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg hC₀_pos.le k) (by positivity))
    calc 4 * (C₀ ^ k * ((2 : ℝ) ^ m) ^ (4 * k)) *
            (C_lf * Real.exp (-(kappaBanachUV * ((M₁ : ℝ) * (2 : ℝ) ^ m))))
        ≤ 4 * (C₀ ^ k * ((2 : ℝ) ^ m) ^ (4 * k)) *
            (C_lf * ((Nat.factorial deg : ℝ) /
              (kappaBanachUV * ((M₁ : ℝ) * (2 : ℝ) ^ m)) ^ deg)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hexp_inv hClf_pos.le) h4C_nn
      _ = A_c * (1 / 2 : ℝ) ^ m := by
          dsimp only [A_c, deg]
          have hne4k : ((2 : ℝ) ^ m) ^ (4 * k) ≠ 0 := by positivity
          have hne2 : (2 : ℝ) ^ m ≠ 0 := by positivity
          have hneκ : (kappaBanachUV * (M₁ : ℝ)) ^ (4 * k + 1) ≠ 0 :=
            pow_ne_zero _ (by positivity)
          rw [show kappaBanachUV * ((M₁ : ℝ) * (2 : ℝ) ^ m) =
            (kappaBanachUV * (M₁ : ℝ)) * (2 : ℝ) ^ m by ring,
            mul_pow (kappaBanachUV * (M₁ : ℝ)) ((2 : ℝ) ^ m) (4 * k + 1),
            pow_succ ((2 : ℝ) ^ m) (4 * k), one_div, inv_pow]
          field_simp [hne4k, hne2, hneκ]
  have hs_cont : Continuous F_sc.wilsonPlaq := continuous_charPlaq G_sc F_sc.rep
  obtain ⟨habs_s, hs1_pos⟩ := faithful_wilsonPlaq_abs_and_one_pos_umor F_sc
  refine ⟨ε_exc, hε_nn, hε_zero, ?_⟩
  filter_upwards [spanningCutSet_hlf_discharge_of_tendsto_atTop F_sc hε₀ hβ_top,
    hp_zero.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with m hhlf hp_le
  set N_m := twoLoopTorusSide M₁ K m
  set R_m := dyadicConfBase M₁ m
  set Z_m := canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m
  set φ_m := faithfulRescaledCubeField F_sc Z_m (β_sc m) (cube4 N_m)
  set E_m := spanningCutSetGoodEvent4D F_sc ε₀ N_m R_m
  have hR1 : 1 ≤ R_m := Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2)) hM₁
  have hbad_le : ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 N_m)
      (E_mᶜ.indicator fun _ ↦ (1 : ℝ)) ≤ p_tail m :=
    hhlf N_m (2 ^ K m * dyadicConfBase M₁ m) R_m rfl hR1
  have hbad_half : ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 N_m)
      (E_mᶜ.indicator fun _ ↦ (1 : ℝ)) ≤ 1 / 2 :=
    hbad_le.trans hp_le
  have hE_meas : MeasurableSet E_m :=
    (spanningCutSetGoodEvent4D_open_gaugeInv_and_separatingShell F_sc ε₀).2.1
  have hφ_cont : ∀ z : Site4D (cube4 N_m), Continuous (φ_m z) :=
    fun z ↦ continuous_const.mul ((continuous_plaqCubeCellField hs_cont z).sub continuous_const)
  have hmean_bd : |fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 N_m)
      (plaqCubeCellField F_sc.wilsonPlaq)| ≤ 1 := by
    unfold fieldMean
    exact (ymExpect4D_indicator_excision_umor hs_cont (β_sc m) (cube4 N_m) hE_meas hbad_half
      (continuous_plaqCubeCellField hs_cont 0) zero_le_one
      (fun U ↦ abs_plaqCubeCellField_le F_sc.wilsonPlaq habs_s hs1_pos 0 U)).1
  have hZ_nn : 0 ≤ Z_m := (hZ_pos m).le
  have hφ_bd : ∀ (z : Site4D (cube4 N_m)) (U : Link4D (cube4 N_m) → G_sc),
      |φ_m z U| ≤ 2 * Z_m := by
    intro z U
    dsimp only [φ_m]
    unfold faithfulRescaledCubeField aff
    rw [abs_mul, abs_of_nonneg hZ_nn]
    have hcz : |plaqCubeCellField F_sc.wilsonPlaq z U -
        fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 N_m) (plaqCubeCellField F_sc.wilsonPlaq)| ≤
        2 := by
      calc |plaqCubeCellField F_sc.wilsonPlaq z U -
              fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 N_m)
                (plaqCubeCellField F_sc.wilsonPlaq)|
          ≤ |plaqCubeCellField F_sc.wilsonPlaq z U| +
              |fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 N_m)
                (plaqCubeCellField F_sc.wilsonPlaq)| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add
            (abs_plaqCubeCellField_le F_sc.wilsonPlaq habs_s hs1_pos z U) hmean_bd
        _ = 2 := by norm_num
    nlinarith
  dsimp only
  intro σ
  have hexc := ymExpect4D_goodEvent_excision_siteCorrSites_all_arity hs_cont (β_sc m) (cube4 N_m)
    hφ_cont (by positivity : 0 ≤ 2 * Z_m) hφ_bd hE_meas hbad_half k σ
  calc |siteCorrSites F_sc.wilsonPlaq (β_sc m) (cube4 N_m) φ_m k σ -
          condSiteCorrSitesMid4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 N_m) E_m φ_m k σ|
      ≤ 4 * (2 * Z_m) ^ k * ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 N_m)
          (E_mᶜ.indicator fun _ ↦ (1 : ℝ)) := hexc
    _ ≤ 4 * (2 * Z_m) ^ k * p_tail m :=
        mul_le_mul_of_nonneg_left hbad_le
          (mul_nonneg (by norm_num) (pow_nonneg (by positivity) k))
    _ = ε_exc m := rfl

/-! ## Section 1 (UMOR1). Compact off-diagonal shell C^2 jet bounds and multi-pair kernel -/

/-- **`UMOR1` (`compactOffDiagShell_c2_jet_bound`).**
    For every `k : ℕ`, `0 < δ`, `0 < R_s`, and every kernel `K : SpacetimeN k → ℝ` satisfying
    `ContDiffAt ℝ 2 K y` at all `y ∈ offDiagOpenShell4D k (δ / 2)`, compactness of
    `offDiagShell4D k δ ∩ {y | ∀ i, euclidNormSq4 (y i) ≤ R_s ^ 2}` automatically yields a finite
    nonnegative constant `B_K` bounding `|K y|`, `‖fderiv ℝ K y‖`, and
    `‖fderiv ℝ (fderiv ℝ K) y‖` across the compact shell. -/
theorem compactOffDiagShell_c2_jet_bound
    (k : ℕ) {δ R_s : ℝ} (hδ : 0 < δ) (hRs : 0 < R_s)
    (K : SpacetimeN k → ℝ)
    (hK_cd2 : ∀ y ∈ offDiagOpenShell4D k (δ / 2), ContDiffAt ℝ (2 : ℕ) K y) :
    ∃ B_K : ℝ, 0 ≤ B_K ∧
      ∀ y ∈ offDiagShell4D k δ, (∀ i : Fin k, euclidNormSq4 (y i) ≤ R_s ^ 2) →
        |K y| ≤ B_K ∧ ‖fderiv ℝ K y‖ ≤ B_K ∧
          ‖fderiv ℝ (fderiv ℝ K) y‖ ≤ B_K := by
  let S_supp : Set (SpacetimeN k) :=
    offDiagShell4D k δ ∩ {x : SpacetimeN k | ∀ i : Fin k, euclidNormSq4 (x i) ≤ R_s ^ 2}
  have hS_closed : IsClosed S_supp := by
    refine (isClosed_offDiagShell4D k δ).inter ?_
    have heq : {x : SpacetimeN k | ∀ i : Fin k, euclidNormSq4 (x i) ≤ R_s ^ 2} =
        ⋂ i : Fin k, {x : SpacetimeN k | euclidNormSq4 (x i) ≤ R_s ^ 2} := by
      ext x; simp
    rw [heq]
    exact isClosed_iInter fun i ↦
      isClosed_le (continuous_euclidNormSq4.comp (continuous_apply i)) continuous_const
  have hS_ball : S_supp ⊆ Metric.closedBall (0 : SpacetimeN k) (R_s + 1) := by
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right]
    have hle_R : ‖y‖ ≤ R_s := by
      rw [pi_norm_le_iff_of_nonneg hRs.le]
      intro i
      rw [pi_norm_le_iff_of_nonneg hRs.le]
      intro μ
      rw [Real.norm_eq_abs]
      have hμ : (y i μ) ^ 2 ≤ R_s ^ 2 :=
        (Finset.single_le_sum (fun ν _ ↦ sq_nonneg (y i ν)) (Finset.mem_univ μ)).trans (hy.2 i)
      exact abs_le.mpr (abs_le_of_sq_le_sq' hμ hRs.le)
    linarith
  have hS_compact : IsCompact S_supp :=
    (isCompact_closedBall (0 : SpacetimeN k) (R_s + 1)).of_isClosed_subset hS_closed hS_ball
  let φ : SpacetimeN k → ℝ := fun y ↦
    max |K y| (max ‖fderiv ℝ K y‖ ‖fderiv ℝ (fderiv ℝ K) y‖)
  have hφ_cont : ContinuousOn φ S_supp := by
    intro y hy
    have hyU : y ∈ offDiagOpenShell4D k (δ / 2) :=
      offDiagShell4D_subset_offDiagOpenShell4D_half k hδ hy.1
    have hcd2 := hK_cd2 y hyU
    have hcd1 : ContDiffAt ℝ (1 : ℕ) (fderiv ℝ K) y :=
      hcd2.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ (2 : ℕ))
    have hcd0 : ContDiffAt ℝ (0 : ℕ) (fderiv ℝ (fderiv ℝ K)) y :=
      hcd1.fderiv_right (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ (1 : ℕ))
    have hc0 : ContinuousAt (fun z ↦ |K z|) y :=
      continuous_abs.continuousAt.comp hcd2.continuousAt
    have hc1 : ContinuousAt (fun z ↦ ‖fderiv ℝ K z‖) y :=
      continuous_norm.continuousAt.comp hcd1.continuousAt
    have hc2 : ContinuousAt (fun z ↦ ‖fderiv ℝ (fderiv ℝ K) z‖) y :=
      continuous_norm.continuousAt.comp hcd0.continuousAt
    have hmax : ContinuousAt φ y := hc0.max (hc1.max hc2)
    exact hmax.continuousWithinAt
  obtain ⟨M₀, hM₀⟩ := hS_compact.exists_bound_of_continuousOn hφ_cont
  refine ⟨max M₀ 0, le_max_right M₀ 0, fun y hy1 hy2 ↦ ?_⟩
  have hyS : y ∈ S_supp := ⟨hy1, hy2⟩
  have hb := hM₀ y hyS
  have hnn : 0 ≤ φ y := le_trans (abs_nonneg (K y)) (le_max_left _ _)
  rw [Real.norm_of_nonneg hnn] at hb
  have hm : φ y ≤ max M₀ 0 := hb.trans (le_max_left M₀ 0)
  exact ⟨(le_max_left _ _).trans hm,
    (le_max_left _ _).trans ((le_max_right _ _).trans hm),
    (le_max_right _ _).trans ((le_max_right _ _).trans hm)⟩

/-- All-arity `O(4)`-invariant multi-pair inverse-eighth-power curvature kernel
    `∑_{i ≠ j} c_AF / |x_i - x_j| ^ 8` on `SpacetimeN k`. -/
def multiPairInvNormPow8KernelN (k : ℕ) (c_AF : ℝ) (x : SpacetimeN k) : ℝ :=
  ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, c_AF / (euclidNormSq4 (x i - x j)) ^ 4

/-- **`UMOR1` (`multiPairInvNormPow8KernelN_o4Invariant_and_contDiffAt`).**
    Generalizes `RAUR2e` to arbitrary arity `k : ℕ`: `multiPairInvNormPow8KernelN k c_AF` is
    `O(4)`-invariant on all of `SpacetimeN k` and `ContDiffAt ℝ 2` at every point of
    `offDiagOpenShell4D k η` (`0 < η`). -/
theorem multiPairInvNormPow8KernelN_o4Invariant_and_contDiffAt
    (k : ℕ) (c_AF : ℝ) {η : ℝ} (hη : 0 < η) :
    (∀ (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (x : SpacetimeN k),
      multiPairInvNormPow8KernelN k c_AF (o4EquivN k Q x) =
        multiPairInvNormPow8KernelN k c_AF x) ∧
    (∀ y ∈ offDiagOpenShell4D k η,
      ContDiffAt ℝ (2 : ℕ) (multiPairInvNormPow8KernelN k c_AF) y) := by
  refine ⟨fun Q x ↦ ?_, fun y hy ↦ ?_⟩
  · unfold multiPairInvNormPow8KernelN
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hsub : o4EquivN k Q x i - o4EquivN k Q x j = o4Equiv4 Q (x i - x j) := by
      funext μ
      change (Q.1.mulVec (x i)) μ - (Q.1.mulVec (x j)) μ = (Q.1.mulVec (x i - x j)) μ
      rw [Matrix.mulVec_sub, Pi.sub_apply]
    rw [hsub, euclidNormSq4_o4Equiv4]
  · unfold multiPairInvNormPow8KernelN
    refine ContDiffAt.sum fun i _ ↦ ContDiffAt.sum fun j hj ↦ ?_
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    have hij : i ≠ j := hji.symm
    have hns_cd :
        ContDiff ℝ (2 : ℕ) (fun x : SpacetimeN k ↦ (euclidNormSq4 (x i - x j)) ^ 4) := by
      refine ContDiff.pow ?_ 4
      change ContDiff ℝ (2 : ℕ) (fun x : SpacetimeN k ↦ ∑ μ : Fin 4, (x i μ - x j μ) ^ 2)
      refine ContDiff.sum fun μ _ ↦ ?_
      have hci : ContDiff ℝ (2 : ℕ) (fun x : SpacetimeN k ↦ x i μ) :=
        contDiff_pi.mp (contDiff_pi.mp contDiff_id i) μ
      have hcj : ContDiff ℝ (2 : ℕ) (fun x : SpacetimeN k ↦ x j μ) :=
        contDiff_pi.mp (contDiff_pi.mp contDiff_id j) μ
      exact (hci.sub hcj).pow 2
    have hyij : η ^ 2 < euclidNormSq4 (y i - y j) := hy i j hij
    have hne : (euclidNormSq4 (y i - y j)) ^ 4 ≠ 0 :=
      (pow_pos (lt_trans (sq_pos_of_pos hη) hyij) 4).ne'
    exact contDiffAt_const.div hns_cd.contDiffAt hne

/-! ## Section 2 (UMOR2). Spanning-cut-set finite-mode O(4) midpoint weld to UV-window hmid -/

/-- Spanning-cut-set-conditioned finite-mode `O(4)` midpoint Symanzik hypothesis:
    for each `2 ≤ k`, `0 < δ`, `0 < R_s`, asks only that `condSiteCorrSitesMid4D` on
    `spanningCutSetGoodEvent4D F_sc ε₀ N_m (dyadicConfBase M₁ m)` approximates a finite linear
    combination `∑ l : Fin L, α m l * K_base l` of `m`-independent `O(4)`-invariant `C²` half-shell
    kernels (`|α m l| ≤ C_α * (1 + |log a_m|)^{p_k}`) within `ε_sym m → 0` at `gridMidpointN`. -/
def SpanningCutSetFiniteModeO4MidpointHyp
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) : Prop :=
  ∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ {δ R_s : ℝ}, 0 < δ → 0 < R_s →
    ∃ (ε₀ : ℝ) (L : ℕ) (K_base : Fin L → SpacetimeN k → ℝ)
      (α : ℕ → Fin L → ℝ) (ε_sym : ℕ → ℝ) (C_α : ℝ) (p_k : ℕ),
      0 < ε₀ ∧
      (∀ m : ℕ, 0 ≤ ε_sym m) ∧
      Tendsto ε_sym atTop (𝓝 0) ∧
      0 ≤ C_α ∧
      (∀ (l : Fin L) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (x : SpacetimeN k),
        K_base l (o4EquivN k Q x) = K_base l x) ∧
      (∀ (l : Fin L) (y : SpacetimeN k),
        y ∈ offDiagOpenShell4D k (δ / 2) → ContDiffAt ℝ (2 : ℕ) (K_base l) y) ∧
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
            ∑ l : Fin L, α m l * K_base l (gridMidpointN a_m k n)| ≤ ε_sym m)

/-- **`UMOR2` (`testFreeOffDiagMidpoint_of_spanningCutSet_finiteModeO4`).**
    Along any divergent schedule `Tendsto β_sc atTop atTop` (`0 < ℓ_conf`),
    `SpanningCutSetFiniteModeO4MidpointHyp` implies `TestFreeOffDiagMidpointHyp` by combining
    `UMOR0` (all-arity spanning-cut-set large-field excision) and `UMOR1` (automatic compact-shell
    `(0, 1, 2)`-jet bounds). -/
theorem testFreeOffDiagMidpoint_of_spanningCutSet_finiteModeO4
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁]
    (K : ℕ → ℕ) {β_sc : ℕ → ℝ} (hβ_top : Tendsto β_sc atTop atTop)
    (hmode : SpanningCutSetFiniteModeO4MidpointHyp F_sc ℓ_conf M₁ K β_sc) :
    TestFreeOffDiagMidpointHyp F_sc ℓ_conf M₁ K β_sc := by
  intro k hk δ R_s hδ hRs
  obtain ⟨ε₀, L, K_base, α, ε_sym, C_α, p_k,
    hε₀, hε_sym_nn, hε_sym_zero, hCα_nn, hK_inv, hK_cd2, hev_mode⟩ := hmode hk hδ hRs
  obtain ⟨ε_exc, hε_exc_nn, hε_exc_zero, hev_exc⟩ :=
    spanningCutSet_rescaled_siteCorrSites_excision_tendsto_zero (M₁ := M₁) F_sc hℓ hε₀ K hβ_top k
  have hjet : ∀ l : Fin L, ∃ B_l : ℝ, 0 ≤ B_l ∧
      ∀ y ∈ offDiagShell4D k δ, (∀ i : Fin k, euclidNormSq4 (y i) ≤ R_s ^ 2) →
        |K_base l y| ≤ B_l ∧ ‖fderiv ℝ (K_base l) y‖ ≤ B_l ∧
          ‖fderiv ℝ (fderiv ℝ (K_base l)) y‖ ≤ B_l :=
    fun l ↦ compactOffDiagShell_c2_jet_bound k hδ hRs (K_base l) (hK_cd2 l)
  choose B_mode hB_nn hB_bd using hjet
  let K_iso : ℕ → SpacetimeN k → ℝ := fun m x ↦ ∑ l : Fin L, α m l * K_base l x
  let ε_mid : ℕ → ℝ := fun m ↦ ε_exc m + ε_sym m
  let C_K : ℝ := C_α * ∑ l : Fin L, B_mode l
  have hCK_nn : 0 ≤ C_K :=
    mul_nonneg hCα_nn (Finset.sum_nonneg fun l _ ↦ hB_nn l)
  have hε_mid_zero : Tendsto ε_mid atTop (𝓝 0) := by
    simpa only [ε_mid, add_zero] using hε_exc_zero.add hε_sym_zero
  have hU_open : IsOpen (offDiagOpenShell4D k (δ / 2)) := isOpen_offDiagOpenShell4D k (δ / 2)
  refine ⟨K_iso, ε_mid, C_K, p_k, fun m ↦ add_nonneg (hε_exc_nn m) (hε_sym_nn m),
    hε_mid_zero, hCK_nn,
    fun m Q x ↦ Finset.sum_congr rfl fun l _ ↦ by rw [hK_inv l Q x],
    fun m y hyU ↦ ContDiffAt.sum fun l _ ↦ contDiffAt_const.mul (hK_cd2 l y hyU),
    ?_⟩
  filter_upwards [hev_mode, hev_exc] with m ⟨hα_bd, hsym_m⟩ hexc_m
  set a_m := twoLoopSpacing ℓ_conf M₁ m
  set W_m := (1 + |Real.log a_m|) ^ p_k
  have hWm_nn : 0 ≤ W_m := pow_nonneg (by linarith [abs_nonneg (Real.log a_m)]) p_k
  refine ⟨fun y hy1 hy2 ↦ ?_, fun n hn1 hn2 ↦ ?_⟩
  · have hyU : y ∈ offDiagOpenShell4D k (δ / 2) :=
      offDiagShell4D_subset_offDiagOpenShell4D_half k hδ hy1
    have hd1_eq : fderiv ℝ (K_iso m) y =
        ∑ l : Fin L, α m l • fderiv ℝ (K_base l) y := by
      have hterm : ∀ l ∈ (Finset.univ : Finset (Fin L)),
          HasFDerivAt (fun w : SpacetimeN k ↦ α m l • K_base l w)
            (α m l • fderiv ℝ (K_base l) y) y := by
        intro l _
        exact (((hK_cd2 l y hyU).differentiableAt two_ne_zero).hasFDerivAt).const_smul (α m l)
      have hsum := HasFDerivAt.sum hterm
      have heq_fn :
          (∑ l ∈ (Finset.univ : Finset (Fin L)), fun w : SpacetimeN k ↦ α m l • K_base l w) =
            K_iso m := by
        funext w; simp [K_iso, smul_eq_mul]
      rw [heq_fn] at hsum
      exact hsum.fderiv
    have hd2_eq : fderiv ℝ (fderiv ℝ (K_iso m)) y =
        ∑ l : Fin L, α m l • fderiv ℝ (fderiv ℝ (K_base l)) y := by
      have hev_d1 : fderiv ℝ (K_iso m) =ᶠ[𝓝 y]
          fun z ↦ ∑ l : Fin L, α m l • fderiv ℝ (K_base l) z := by
        filter_upwards [hU_open.mem_nhds hyU] with z hzU
        have htermz : ∀ l ∈ (Finset.univ : Finset (Fin L)),
            HasFDerivAt (fun w : SpacetimeN k ↦ α m l • K_base l w)
              (α m l • fderiv ℝ (K_base l) z) z := by
          intro l _
          exact (((hK_cd2 l z hzU).differentiableAt two_ne_zero).hasFDerivAt).const_smul (α m l)
        have hsumz := HasFDerivAt.sum htermz
        have heqz :
            (∑ l ∈ (Finset.univ : Finset (Fin L)), fun w : SpacetimeN k ↦ α m l • K_base l w) =
              K_iso m := by
          funext w; simp [K_iso, smul_eq_mul]
        rw [heqz] at hsumz
        exact hsumz.fderiv
      have hterm2 : ∀ l ∈ (Finset.univ : Finset (Fin L)),
          HasFDerivAt (fun z : SpacetimeN k ↦ α m l • fderiv ℝ (K_base l) z)
            (α m l • fderiv ℝ (fderiv ℝ (K_base l)) y) y := by
        intro l _
        have hcd1 : ContDiffAt ℝ (1 : ℕ) (fderiv ℝ (K_base l)) y :=
          (hK_cd2 l y hyU).fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ (2 : ℕ))
        exact (hcd1.differentiableAt one_ne_zero).hasFDerivAt.const_smul (α m l)
      have hsum2 := HasFDerivAt.sum hterm2
      have heq_fn2 :
          (∑ l ∈ (Finset.univ : Finset (Fin L)),
            fun z : SpacetimeN k ↦ α m l • fderiv ℝ (K_base l) z) =
            fun z : SpacetimeN k ↦ ∑ l : Fin L, α m l • fderiv ℝ (K_base l) z := by
        funext z; simp
      rw [heq_fn2] at hsum2
      exact (hsum2.congr_of_eventuallyEq hev_d1).fderiv
    have hsum_bd : (∑ l : Fin L, |α m l| * B_mode l) ≤ C_K * W_m := by
      calc (∑ l : Fin L, |α m l| * B_mode l)
          ≤ ∑ l : Fin L, (C_α * W_m) * B_mode l :=
            Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_right (hα_bd l) (hB_nn l)
        _ = C_K * W_m := by
            dsimp only [C_K]
            rw [Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun l _ ↦ by ring
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [K_iso]
      calc |∑ l : Fin L, α m l * K_base l y|
          ≤ ∑ l : Fin L, |α m l * K_base l y| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ l : Fin L, |α m l| * B_mode l := Finset.sum_le_sum fun l _ ↦ by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hB_bd l y hy1 hy2).1 (abs_nonneg _)
        _ ≤ C_K * W_m := hsum_bd
    · rw [hd1_eq]
      calc ‖∑ l : Fin L, α m l • fderiv ℝ (K_base l) y‖
          ≤ ∑ l : Fin L, ‖α m l • fderiv ℝ (K_base l) y‖ := norm_sum_le _ _
        _ ≤ ∑ l : Fin L, |α m l| * B_mode l := Finset.sum_le_sum fun l _ ↦ by
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (hB_bd l y hy1 hy2).2.1 (abs_nonneg _)
        _ ≤ C_K * W_m := hsum_bd
    · rw [hd2_eq]
      calc ‖∑ l : Fin L, α m l • fderiv ℝ (fderiv ℝ (K_base l)) y‖
          ≤ ∑ l : Fin L, ‖α m l • fderiv ℝ (fderiv ℝ (K_base l)) y‖ := norm_sum_le _ _
        _ ≤ ∑ l : Fin L, |α m l| * B_mode l := Finset.sum_le_sum fun l _ ↦ by
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (hB_bd l y hy1 hy2).2.2 (abs_nonneg _)
        _ ≤ C_K * W_m := hsum_bd
  · have h1 := hexc_m (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m)) (n i))
    have h2 := hsym_m n hn1 hn2
    have htri := abs_add_le
      (siteCorrSites F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          (faithfulRescaledCubeField F_sc
            (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) (β_sc m)
            (cube4 (twoLoopTorusSide M₁ K m))) k
          (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m)) (n i)) -
        condSiteCorrSitesMid4D G_sc F_sc.wilsonPlaq (β_sc m)
          (cube4 (twoLoopTorusSide M₁ K m))
          (spanningCutSetGoodEvent4D F_sc ε₀ (twoLoopTorusSide M₁ K m) (dyadicConfBase M₁ m))
          (faithfulRescaledCubeField F_sc
            (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) (β_sc m)
            (cube4 (twoLoopTorusSide M₁ K m))) k
          (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m)) (n i)))
      (condSiteCorrSitesMid4D G_sc F_sc.wilsonPlaq (β_sc m)
          (cube4 (twoLoopTorusSide M₁ K m))
          (spanningCutSetGoodEvent4D F_sc ε₀ (twoLoopTorusSide M₁ K m) (dyadicConfBase M₁ m))
          (faithfulRescaledCubeField F_sc
            (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) (β_sc m)
            (cube4 (twoLoopTorusSide M₁ K m))) k
          (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m)) (n i)) -
        K_iso m (gridMidpointN a_m k n))
    rw [sub_add_sub_cancel] at htri
    dsimp only [ε_mid]
    linarith

/-- **`UMOR2` (`hmid_uvWindow_of_spanningCutSet_finiteModeO4`).**
    Discharges the exact `hmid` clause of `CoverUVWindowGoodEventTwoLoopLayer2AHyp` and
    `CoverUVWindowSpanningCutSetTwoLoopLayer2AHyp` from `Tendsto β_sc atTop atTop` and
    `SpanningCutSetFiniteModeO4MidpointHyp`. -/
theorem hmid_uvWindow_of_spanningCutSet_finiteModeO4
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁]
    (K : ℕ → ℕ) {β_sc : ℕ → ℝ} (hβ_top : Tendsto β_sc atTop atTop)
    (hmode : SpanningCutSetFiniteModeO4MidpointHyp F_sc ℓ_conf M₁ K β_sc) :
    ∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ {δ R_s : ℝ} (F_s : OffDiagSchwartzSubmodule k),
      IsOffDiagWithSep k δ R_s F_s.1 →
      ∃ (K_iso : ℕ → SpacetimeN k → ℝ) (ε_mid : ℕ → ℝ) (C_reg : ℝ) (p_k : ℕ),
        (∀ m : ℕ, 0 ≤ ε_mid m) ∧
        Tendsto ε_mid atTop (𝓝 0) ∧
        0 ≤ C_reg ∧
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
            |siteCorrSites F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                (faithfulRescaledCubeField F_sc
                  (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) (β_sc m)
                  (cube4 (twoLoopTorusSide M₁ K m))) k
                (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m)) (n i)) -
              K_iso m (gridMidpointN (twoLoopSpacing ℓ_conf M₁ m) k n)| ≤
              ε_mid m) :=
  hmid_tendsto_of_testFree_shellC2_kernel F_sc
    (testFreeOffDiagMidpoint_of_spanningCutSet_finiteModeO4 F_sc hℓ M₁ K hβ_top hmode)

/-! ## Section 3 (UMOR3). Combined O(a_m^2) Brillouin Symanzik and 7/11 Weyl contraction rate -/

/-- **`UMOR3` (`weyl_and_symanzik_combined_rate_tendsto_zero`).**
    For any `0 < ℓ_conf`, `0 < δ`, `0 ≤ C_sym`, and `0 ≤ C_weyl`, the combined quadratic
    Brillouin midpoint discretization rate and one-loop `7 / 11` Weyl anomalous-dimension product
    `m ↦ C_sym * (twoLoopSpacing ℓ_conf M₁ m / δ) ^ 2 + C_weyl * ∏_{s < m} (1 - (7/11)/(s+1))`
    is nonnegative at every rung and converges to `0`. -/
theorem weyl_and_symanzik_combined_rate_tendsto_zero
    {ℓ_conf δ C_sym C_weyl : ℝ} (hℓ : 0 < ℓ_conf) (_hδ : 0 < δ)
    (hCs : 0 ≤ C_sym) (hCw : 0 ≤ C_weyl) (M₁ : ℕ) [NeZero M₁] :
    (∀ m : ℕ, 0 ≤ C_sym * (twoLoopSpacing ℓ_conf M₁ m / δ) ^ 2 +
      C_weyl * (∏ s ∈ Finset.range m, weylStepFactor (7 / 11 : ℝ) 1 s)) ∧
    Tendsto (fun m : ℕ ↦ C_sym * (twoLoopSpacing ℓ_conf M₁ m / δ) ^ 2 +
      C_weyl * (∏ s ∈ Finset.range m, weylStepFactor (7 / 11 : ℝ) 1 s)) atTop (𝓝 0) := by
  have hM₁ : 0 < M₁ := Nat.pos_of_ne_zero (NeZero.ne M₁)
  have ha_zero : Tendsto (twoLoopSpacing ℓ_conf M₁) atTop (𝓝 0) :=
    (twoLoopSpacing_properties hℓ hM₁).2.2.2
  obtain ⟨hweyl_bd, hweyl_zero⟩ := weyl_seven_elevenths_contraction_tendsto_zero
  refine ⟨fun m ↦ add_nonneg (mul_nonneg hCs (sq_nonneg _))
    (mul_nonneg hCw (hweyl_bd m).1), ?_⟩
  have hsym0 : Tendsto (fun m : ℕ ↦ C_sym * (twoLoopSpacing ℓ_conf M₁ m / δ) ^ 2)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ ↦ twoLoopSpacing ℓ_conf M₁ m / δ) atTop (𝓝 (0 / δ)) :=
      ha_zero.div_const δ
    rw [zero_div] at h1
    have h2 := (h1.pow 2).const_mul C_sym
    rwa [zero_pow two_ne_zero, mul_zero] at h2
  have hweyl0 : Tendsto
      (fun m : ℕ ↦ C_weyl * (∏ s ∈ Finset.range m, weylStepFactor (7 / 11 : ℝ) 1 s))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using hweyl_zero.const_mul C_weyl
  simpa only [add_zero] using hsym0.add hweyl0

/-! ## Section 4 (UMOR4). Unconditional β = 0 discharge of UV-window hmid and B_4 controls -/

private def inUnitCubeVertsMid4D {N : Fin 4 → ℕ} (x y : Site4D N) : Prop :=
  ∀ μ : Fin 4, y μ = x μ ∨ y μ = x μ + 1

private lemma plaqCubeCellField_congr_unitCubeVerts_umor
    {G : Type*} [Group G] (s : G → ℝ) {N : Fin 4 → ℕ}
    (x : Site4D N) (U V : Link4D N → G)
    (hUV : ∀ e : Link4D N, inUnitCubeVertsMid4D x e.1 → U e = V e) :
    plaqCubeCellField s x U = plaqCubeCellField s x V := by
  have hcs : ∀ ε : Fin 4 → Bool, inUnitCubeVertsMid4D x (cubeShiftSite x ε) := by
    intro ε μ; rw [cubeShiftSite_apply]; cases ε μ <;> simp
  have hsh : ∀ (ε : Fin 4 → Bool) (c : Fin 4), ε c = false →
      inUnitCubeVertsMid4D x (shiftSite4D (cubeShiftSite x ε) c) := by
    intro ε c hc μ
    unfold shiftSite4D
    by_cases hμ : μ = c
    · subst hμ; rw [Function.update_self, cubeShiftSite_apply, hc]; simp
    · rw [Function.update_of_ne hμ]; exact hcs ε μ
  unfold plaqCubeCellField
  congr 1
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rcases f with ⟨⟨ε, pq⟩, ha, hb⟩
  simp only [plaquetteHolonomy4D]
  rw [hUV _ (hcs ε), hUV _ (hsh ε pq.1.1 ha), hUV _ (hsh ε pq.1.2 hb), hUV _ (hcs ε)]

private lemma ymExpect4D_zero_disjoint_link_mul_umor
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (P : Link4D N → Prop) {A B : (Link4D N → G) → ℝ}
    (_hA : Continuous A) (_hB : Continuous B)
    (hA_supp : ∀ U V : Link4D N → G, (∀ e, P e → U e = V e) → A U = A V)
    (hB_supp : ∀ U V : Link4D N → G, (∀ e, ¬ P e → U e = V e) → B U = B V) :
    ymExpect4D G s 0 N (fun U ↦ A U * B U) =
      ymExpect4D G s 0 N A * ymExpect4D G s 0 N B := by
  classical
  let InT := {e : Link4D N // P e} → G
  let OutT := {e : Link4D N // ¬ P e} → G
  let μ_in : Measure InT := Measure.pi fun _ ↦ probHaar G
  let μ_out : Measure OutT := Measure.pi fun _ ↦ probHaar G
  have hprob_in : IsProbabilityMeasure μ_in := by dsimp only [μ_in]; infer_instance
  have hprob_out : IsProbabilityMeasure μ_out := by dsimp only [μ_out]; infer_instance
  let me : (Link4D N → G) ≃ᵐ InT × OutT :=
    MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Link4D N ↦ G) P
  have hmp : MeasurePreserving me.symm (μ_in.prod μ_out) (linkHaar4D G N) := by
    unfold linkHaar4D μ_in μ_out
    exact (MeasureTheory.measurePreserving_piEquivPiSubtypeProd
      (fun _ : Link4D N ↦ probHaar G) P).symm
  let A_in : InT → ℝ := fun u_in ↦ A (me.symm (u_in, fun _ ↦ 1))
  let B_out : OutT → ℝ := fun w_out ↦ B (me.symm (fun _ ↦ 1, w_out))
  have hA_eq : ∀ p : InT × OutT, A (me.symm p) = A_in p.1 := by
    rintro ⟨u_in, w_out⟩; dsimp only [A_in]
    refine hA_supp _ _ fun e he ↦ ?_
    simp [me, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, he]
  have hB_eq : ∀ p : InT × OutT, B (me.symm p) = B_out p.2 := by
    rintro ⟨u_in, w_out⟩; dsimp only [B_out]
    refine hB_supp _ _ fun e he ↦ ?_
    simp [me, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, he]
  have huniv_in : μ_in.real Set.univ = 1 := @probReal_univ InT _ μ_in hprob_in
  have huniv_out : μ_out.real Set.univ = 1 := @probReal_univ OutT _ μ_out hprob_out
  unfold ymExpect4D
  rw [wilsonPartition4D_beta_zero, div_one, div_one, div_one]
  simp only [wilsonBoltzmann4D_beta_zero, one_mul]
  rw [← hmp.map_eq, me.symm.measurableEmbedding.integral_map,
    me.symm.measurableEmbedding.integral_map, me.symm.measurableEmbedding.integral_map]
  have hprod_fn : (fun p : InT × OutT ↦ A (me.symm p) * B (me.symm p)) =
      fun p ↦ A_in p.1 * B_out p.2 := by funext p; rw [hA_eq p, hB_eq p]
  have hA_fn : (fun p : InT × OutT ↦ A (me.symm p)) = fun p ↦ A_in p.1 * (1 : ℝ) := by
    funext p; rw [hA_eq p, mul_one]
  have hB_fn : (fun p : InT × OutT ↦ B (me.symm p)) = fun p ↦ (1 : ℝ) * B_out p.2 := by
    funext p; rw [hB_eq p, one_mul]
  rw [hprod_fn, hA_fn, hB_fn,
    MeasureTheory.integral_prod_mul A_in B_out,
    MeasureTheory.integral_prod_mul A_in (fun _ : OutT ↦ (1 : ℝ)),
    MeasureTheory.integral_prod_mul (fun _ : InT ↦ (1 : ℝ)) B_out,
    MeasureTheory.integral_const, MeasureTheory.integral_const,
    huniv_out, huniv_in]
  simp only [smul_eq_mul, mul_one, one_mul]

private lemma zmod_ne_zero_one_neg_one_umor
    {M : ℕ} {d : ℤ} (hlo : 2 ≤ |d|) (hhi : |d| ≤ (M : ℤ) - 2) :
    ((d : ℤ) : ZMod M) ≠ 0 ∧
    ((d - 1 : ℤ) : ZMod M) ≠ 0 ∧
    ((d + 1 : ℤ) : ZMod M) ≠ 0 := by
  have hnodvd : ∀ w : ℤ, 1 ≤ |w| → |w| < (M : ℤ) → ((w : ℤ) : ZMod M) ≠ 0 := by
    intro w hw1 hwM hzero
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hzero
    have hdvd_abs : (M : ℤ) ∣ |w| := by
      rcases le_or_gt 0 w with hw | hw
      · rwa [abs_of_nonneg hw]
      · rw [abs_of_neg hw]; exact dvd_neg.mpr hzero
    have hpos : 0 < |w| := by omega
    have hle := Int.le_of_dvd hpos hdvd_abs
    omega
  have h1 : 1 ≤ |d| ∧ |d| < (M : ℤ) := by omega
  have h2 : 1 ≤ |d - 1| ∧ |d - 1| < (M : ℤ) := by
    rcases le_or_gt 0 d with hd | hd
    · rw [abs_of_nonneg hd] at hlo hhi; rw [abs_of_nonneg (by omega)]; omega
    · rw [abs_of_neg hd] at hlo hhi; rw [abs_of_neg (by omega)]; omega
  have h3 : 1 ≤ |d + 1| ∧ |d + 1| < (M : ℤ) := by
    rcases le_or_gt 0 d with hd | hd
    · rw [abs_of_nonneg hd] at hlo hhi; rw [abs_of_nonneg (by omega)]; omega
    · rw [abs_of_neg hd] at hlo hhi; rw [abs_of_neg (by omega)]; omega
  exact ⟨hnodvd d h1.1 h1.2, hnodvd (d - 1) h2.1 h2.2, hnodvd (d + 1) h3.1 h3.2⟩

/-- **`UMOR4` (`zero_beta_siteCorrSites_midpoint_eventually_zero`).**
    At zero coupling (`0 < ℓ_conf`, `Tendsto K atTop atTop`), for every `2 ≤ k`, `0 < δ`, `0 < R_s`,
    eventually at every integer midpoint configuration `gridMidpointN a_m k n` in
    `offDiagShell4D k δ ∩ {y | ∀ i, euclidNormSq4 (y i) ≤ R_s ^ 2}`,
    `siteCorrSites F_sc.wilsonPlaq 0 (cube4 N_m) φ_m k (fun i ↦ idxSite (cube4 N_m) (n i)) = 0`. -/
theorem zero_beta_siteCorrSites_midpoint_eventually_zero
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁]
    {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop)
    {k : ℕ} (hk : 2 ≤ k) {δ R_s : ℝ} (hδ : 0 < δ) (hRs : 0 < R_s) :
    ∀ᶠ m : ℕ in atTop,
      let a_m := twoLoopSpacing ℓ_conf M₁ m
      let N_m := twoLoopTorusSide M₁ K m
      let Z_m := canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m
      let φ_m := faithfulRescaledCubeField F_sc Z_m 0 (cube4 N_m)
      ∀ n : Fin k → Fin 4 → ℤ,
        gridMidpointN a_m k n ∈ offDiagShell4D k δ →
        (∀ i : Fin k, euclidNormSq4 (gridMidpointN a_m k n i) ≤ R_s ^ 2) →
        siteCorrSites F_sc.wilsonPlaq 0 (cube4 N_m) φ_m k
          (fun i ↦ idxSite (cube4 N_m) (n i)) = 0 := by
  have hM₁ : 0 < M₁ := Nat.pos_of_ne_zero (NeZero.ne M₁)
  have ha_props := twoLoopSpacing_properties hℓ hM₁
  have ha_zero : Tendsto (twoLoopSpacing ℓ_conf M₁) atTop (𝓝 0) := ha_props.2.2.2
  have hbox_top : Tendsto
      (fun m : ℕ ↦ (twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m) atTop atTop := by
    have h2_top : Tendsto (fun m : ℕ ↦ (2 * ℓ_conf) * (2 : ℝ) ^ (K m)) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity)
        ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp hK_top)
    refine h2_top.congr fun m ↦ ?_
    have h1 := ha_props.2.1 m
    unfold twoLoopTorusSide; push_cast
    exact (calc (2 : ℝ) * (2 ^ K m * (dyadicConfBase M₁ m : ℝ)) * twoLoopSpacing ℓ_conf M₁ m
        = (2 : ℝ) * 2 ^ K m * ((dyadicConfBase M₁ m : ℝ) * twoLoopSpacing ℓ_conf M₁ m) := by ring
      _ = (2 : ℝ) * 2 ^ K m * ℓ_conf := by rw [h1]
      _ = (2 * ℓ_conf) * (2 : ℝ) ^ K m := by ring).symm
  have hs_cont : Continuous F_sc.wilsonPlaq := continuous_charPlaq G_sc F_sc.rep
  filter_upwards [ha_zero.eventually (Iic_mem_nhds (div_pos hδ (by norm_num : (0 : ℝ) < 4))),
    ha_zero.eventually (Iic_mem_nhds one_pos),
    hbox_top.eventually_gt_atTop (2 * R_s + 4)] with m ha_leδ ha_le1 hbox_gt
  set a_m := twoLoopSpacing ℓ_conf M₁ m
  set N_m := twoLoopTorusSide M₁ K m
  set Z_m := canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m
  set φ_m := faithfulRescaledCubeField F_sc Z_m 0 (cube4 N_m)
  have ha_pos : 0 < a_m := ha_props.1 m
  have ha4 : 4 * a_m ≤ δ := by linarith
  have hR_box : 2 * R_s + 2 * a_m < (N_m : ℝ) * a_m := by linarith
  dsimp only
  intro n hn_off hn_ball
  obtain ⟨k', rfl⟩ : ∃ k' : ℕ, k = k' + 2 := ⟨k - 2, (Nat.sub_add_cancel hk).symm⟩
  set i₀ : Fin (k' + 2) := 0
  set σ_n : Fin (k' + 2) → Site4D (cube4 N_m) := fun i ↦ idxSite (cube4 N_m) (n i)
  let P : Link4D (cube4 N_m) → Prop := fun e ↦ inUnitCubeVertsMid4D (σ_n i₀) e.1
  have hdisj : ∀ j : Fin (k' + 2), j ≠ i₀ → ∀ e : Link4D (cube4 N_m),
      inUnitCubeVertsMid4D (σ_n j) e.1 → ¬ P e := by
    intro j hj e hej he0
    have hsep : δ ^ 2 ≤
        euclidNormSq4 (gridMidpointN a_m (k' + 2) n j - gridMidpointN a_m (k' + 2) n i₀) :=
      hn_off j i₀ hj
    have hex_μ : ∃ μ : Fin 4, (δ / 2) ^ 2 ≤
        (gridMidpointN a_m (k' + 2) n j μ - gridMidpointN a_m (k' + 2) n i₀ μ) ^ 2 := by
      by_contra hno
      have hlt : ∀ μ : Fin 4,
          (gridMidpointN a_m (k' + 2) n j μ - gridMidpointN a_m (k' + 2) n i₀ μ) ^ 2 <
            (δ / 2) ^ 2 := fun μ ↦ lt_of_not_ge fun hge ↦ hno ⟨μ, hge⟩
      rw [euclidNormSq4_eq] at hsep
      simp only [Pi.sub_apply] at hsep
      linarith [hlt 0, hlt 1, hlt 2, hlt 3]
    obtain ⟨μ, hμ_sq⟩ := hex_μ
    set d : ℤ := n j μ - n i₀ μ
    have hmid_diff : gridMidpointN a_m (k' + 2) n j μ - gridMidpointN a_m (k' + 2) n i₀ μ =
        (d : ℝ) * a_m := by
      unfold gridMidpointN; dsimp only [d]; push_cast; ring
    have hd_lo_real : δ / 2 ≤ |(d : ℝ)| * a_m := by
      have h1 : |δ / 2| ≤
          |gridMidpointN a_m (k' + 2) n j μ - gridMidpointN a_m (k' + 2) n i₀ μ| :=
        sq_le_sq.mp hμ_sq
      rw [abs_of_pos (half_pos hδ), hmid_diff, abs_mul, abs_of_pos ha_pos] at h1
      exact h1
    have hj_abs : |gridMidpointN a_m (k' + 2) n j μ| ≤ R_s := by
      have h1 : (gridMidpointN a_m (k' + 2) n j μ) ^ 2 ≤ R_s ^ 2 :=
        (Finset.single_le_sum (fun ν _ ↦ sq_nonneg _) (Finset.mem_univ μ)).trans (hn_ball j)
      have h2 := sq_le_sq.mp h1
      rwa [abs_of_pos hRs] at h2
    have h0_abs : |gridMidpointN a_m (k' + 2) n i₀ μ| ≤ R_s := by
      have h1 : (gridMidpointN a_m (k' + 2) n i₀ μ) ^ 2 ≤ R_s ^ 2 :=
        (Finset.single_le_sum (fun ν _ ↦ sq_nonneg _) (Finset.mem_univ μ)).trans (hn_ball i₀)
      have h2 := sq_le_sq.mp h1
      rwa [abs_of_pos hRs] at h2
    have hd_hi_real : |(d : ℝ)| * a_m ≤ 2 * R_s := by
      have h1 : |gridMidpointN a_m (k' + 2) n j μ - gridMidpointN a_m (k' + 2) n i₀ μ| ≤
          2 * R_s := by
        calc |gridMidpointN a_m (k' + 2) n j μ - gridMidpointN a_m (k' + 2) n i₀ μ|
            ≤ |gridMidpointN a_m (k' + 2) n j μ| + |gridMidpointN a_m (k' + 2) n i₀ μ| :=
              abs_sub _ _
          _ ≤ R_s + R_s := add_le_add hj_abs h0_abs
          _ = 2 * R_s := by ring
      rwa [hmid_diff, abs_mul, abs_of_pos ha_pos] at h1
    have hd_ge2 : 2 ≤ |d| := by
      have h2a : 2 * a_m ≤ |(d : ℝ)| * a_m := by linarith
      have h2 : (2 : ℝ) ≤ |(d : ℝ)| := le_of_mul_le_mul_right h2a ha_pos
      rw [← Int.cast_abs] at h2
      exact_mod_cast h2
    have hd_leN : |d| ≤ (N_m : ℤ) - 2 := by
      have hNa : |(d : ℝ)| * a_m < ((N_m : ℝ) - 2) * a_m := by linarith
      have hN : |(d : ℝ)| < (N_m : ℝ) - 2 := lt_of_mul_lt_mul_right hNa ha_pos.le
      have hlt_int : |d| < (N_m : ℤ) - 1 := by
        by_contra hge
        have hc : ((N_m : ℤ) - 1 : ℝ) ≤ ((|d| : ℤ) : ℝ) := by exact_mod_cast not_lt.mp hge
        rw [Int.cast_abs] at hc
        push_cast at hc
        linarith
      omega
    obtain ⟨hne0, hne1, hnen1⟩ :=
      zmod_ne_zero_one_neg_one_umor (M := cube4 N_m μ) hd_ge2 (by simpa [cube4] using hd_leN)
    have hu_y := he0 μ
    have hv_y := hej μ
    dsimp only [σ_n, idxSite] at hu_y hv_y
    rcases hu_y with h1 | h1 <;> rcases hv_y with h2 | h2
    · apply hne0
      have heq : (n j μ : ZMod (cube4 N_m μ)) = (n i₀ μ : ZMod (cube4 N_m μ)) := h2.symm.trans h1
      dsimp only [d]; push_cast; rw [heq, sub_self]
    · apply hnen1
      have heq : (n j μ : ZMod (cube4 N_m μ)) + 1 = (n i₀ μ : ZMod (cube4 N_m μ)) :=
        h2.symm.trans h1
      dsimp only [d]; push_cast
      calc (n j μ : ZMod (cube4 N_m μ)) - (n i₀ μ : ZMod (cube4 N_m μ)) + 1 =
            ((n j μ : ZMod (cube4 N_m μ)) + 1) - (n i₀ μ : ZMod (cube4 N_m μ)) := by ring
        _ = 0 := by rw [heq, sub_self]
    · apply hne1
      have heq : (n j μ : ZMod (cube4 N_m μ)) = (n i₀ μ : ZMod (cube4 N_m μ)) + 1 :=
        h2.symm.trans h1
      dsimp only [d]; push_cast; rw [heq]; ring
    · apply hne0
      have heq : (n j μ : ZMod (cube4 N_m μ)) + 1 = (n i₀ μ : ZMod (cube4 N_m μ)) + 1 :=
        h2.symm.trans h1
      have heq' : (n j μ : ZMod (cube4 N_m μ)) = (n i₀ μ : ZMod (cube4 N_m μ)) :=
        add_right_cancel heq
      dsimp only [d]; push_cast; rw [heq', sub_self]
  have hφ_cont : ∀ z : Site4D (cube4 N_m), Continuous (φ_m z) :=
    fun z ↦ continuous_const.mul ((continuous_plaqCubeCellField hs_cont z).sub continuous_const)
  have hφ0_mean : ymExpect4D G_sc F_sc.wilsonPlaq 0 (cube4 N_m) (φ_m (σ_n i₀)) = 0 := by
    have hcent0 : ymExpect4D G_sc F_sc.wilsonPlaq 0 (cube4 N_m)
        (centred F_sc.wilsonPlaq 0 (cube4 N_m) (plaqCubeCellField F_sc.wilsonPlaq) (σ_n i₀)) =
        0 :=
      ymExpect4D_centred_eq_zero hs_cont 0 (cube4 N_m)
        (fun z ↦ continuous_plaqCubeCellField hs_cont z)
        (fun z v U ↦ plaqCubeCellField_shift F_sc.wilsonPlaq z v U) (σ_n i₀)
    have hφ_eq : φ_m (σ_n i₀) = fun U ↦ Z_m *
        centred F_sc.wilsonPlaq 0 (cube4 N_m) (plaqCubeCellField F_sc.wilsonPlaq) (σ_n i₀) U :=
      rfl
    rw [hφ_eq, Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G_sc F_sc.wilsonPlaq 0
      (cube4 N_m), hcent0, mul_zero]
  unfold siteCorrSites
  have hsplit_prod : (fun U : Link4D (cube4 N_m) → G_sc ↦ ∏ i : Fin (k' + 2), φ_m (σ_n i) U) =
      fun U ↦ φ_m (σ_n i₀) U * (∏ j ∈ Finset.univ.erase i₀, φ_m (σ_n j) U) := by
    funext U
    exact (Finset.mul_prod_erase Finset.univ (fun i ↦ φ_m (σ_n i) U) (Finset.mem_univ i₀)).symm
  rw [hsplit_prod, ymExpect4D_zero_disjoint_link_mul_umor F_sc.wilsonPlaq P
    (A := φ_m (σ_n i₀)) (B := fun U ↦ ∏ j ∈ Finset.univ.erase i₀, φ_m (σ_n j) U)
    (hφ_cont (σ_n i₀))
    (continuous_finsetProd _ fun j _ ↦ hφ_cont (σ_n j))
    (fun U V h ↦ by
      dsimp only [φ_m]; unfold faithfulRescaledCubeField aff
      rw [plaqCubeCellField_congr_unitCubeVerts_umor F_sc.wilsonPlaq (σ_n i₀) U V h])
    (fun U V h ↦ Finset.prod_congr rfl fun j hj ↦ by
      have hj0 : j ≠ i₀ := Finset.ne_of_mem_erase hj
      dsimp only [φ_m]; unfold faithfulRescaledCubeField aff
      rw [plaqCubeCellField_congr_unitCubeVerts_umor F_sc.wilsonPlaq (σ_n j) U V
        fun e he ↦ h e (hdisj j hj0 e he)]),
    hφ0_mean, zero_mul]

/-- **`UMOR4` (`zero_beta_hmid_uvWindow_unconditional`).**
    Unconditional `ymExpect4D` discharge of the exact `hmid` clause of
    `CoverUVWindowGoodEventTwoLoopLayer2AHyp` and `CoverUVWindowSpanningCutSetTwoLoopLayer2AHyp` at
    zero coupling `β_sc = fun _ ↦ 0` (`0 < ℓ_conf`, `Tendsto K atTop atTop`), witnessing
    `K_iso = 0, ε_mid = 0, C_reg = 0, p_k = 0`. -/
theorem zero_beta_hmid_uvWindow_unconditional
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁]
    {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop) :
    ∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ {δ R_s : ℝ} (F_s : OffDiagSchwartzSubmodule k),
      IsOffDiagWithSep k δ R_s F_s.1 →
      ∃ (K_iso : ℕ → SpacetimeN k → ℝ) (ε_mid : ℕ → ℝ) (C_reg : ℝ) (p_k : ℕ),
        (∀ m : ℕ, 0 ≤ ε_mid m) ∧
        Tendsto ε_mid atTop (𝓝 0) ∧
        0 ≤ C_reg ∧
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
            |siteCorrSites F_sc.wilsonPlaq 0 (cube4 (twoLoopTorusSide M₁ K m))
                (faithfulRescaledCubeField F_sc
                  (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) 0
                  (cube4 (twoLoopTorusSide M₁ K m))) k
                (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m)) (n i)) -
              K_iso m (gridMidpointN (twoLoopSpacing ℓ_conf M₁ m) k n)| ≤
              ε_mid m) := by
  refine hmid_tendsto_of_testFree_shellC2_kernel F_sc ?_
  intro k hk δ R_s hδ hRs
  refine ⟨fun _ _ ↦ 0, fun _ ↦ 0, 0, 0, fun _ ↦ le_rfl, tendsto_const_nhds, le_rfl,
    fun _ _ _ ↦ rfl, fun _ _ _ ↦ contDiffAt_const, ?_⟩
  filter_upwards [zero_beta_siteCorrSites_midpoint_eventually_zero F_sc hℓ M₁ hK_top hk hδ hRs]
    with m hm
  have hd1 : fderiv ℝ (fun _ : SpacetimeN k ↦ (0 : ℝ)) =
      fun _ ↦ (0 : SpacetimeN k →L[ℝ] ℝ) := by
    funext w; exact fderiv_const_apply (0 : ℝ)
  refine ⟨fun y _ _ ↦ ?_, fun n hn1 hn2 ↦ ?_⟩
  · rw [hd1, fderiv_const_apply]
    simp
  · rw [hm n hn1 hn2, sub_zero, abs_zero]

/-- **`UMOR4` (`hypercubicQuartic4_anisotropy_and_su2_midpoint_anchor`).**
    Concrete `SUNGroup 2` midpoint `E = Set.univ` conditional agreement and Pythagorean `(3/5, 4/5)`
    dimension-6 `hypercubicQuartic4` anisotropy control (`1` vs `337 / 625 ≠ 1`) matching PoC-2. -/
theorem hypercubicQuartic4_anisotropy_and_su2_midpoint_anchor
    (β Z : ℝ) (N : ℕ) [NeZero N] (k : ℕ) (σ : Fin k → Site4D (cube4 N)) :
    let F₂ := sunFaithfulGaugeCarrier 2 le_rfl
    let φ₂ := faithfulRescaledCubeField F₂ Z β (cube4 N)
    hypercubicQuartic4 ![1, 0, 0, 0] = (1 : ℝ) ∧
    hypercubicQuartic4 ![3 / 5, 4 / 5, 0, 0] = (337 / 625 : ℝ) ∧
    hypercubicQuartic4 ![3 / 5, 4 / 5, 0, 0] ≠ hypercubicQuartic4 ![1, 0, 0, 0] ∧
    siteCorrSites F₂.wilsonPlaq β (cube4 N) φ₂ k σ =
      condSiteCorrSitesMid4D (SUNGroup 2) F₂.wilsonPlaq β (cube4 N) Set.univ φ₂ k σ := by
  intro F₂ φ₂
  have hq1 : hypercubicQuartic4 ![1, 0, 0, 0] = (1 : ℝ) := by
    unfold hypercubicQuartic4
    simp [Fin.sum_univ_four]
  have hq2 : hypercubicQuartic4 ![3 / 5, 4 / 5, 0, 0] = (337 / 625 : ℝ) := by
    unfold hypercubicQuartic4
    simp [Fin.sum_univ_four]
    norm_num
  refine ⟨hq1, hq2, by rw [hq1, hq2]; norm_num, ?_⟩
  have hs_cont : Continuous F₂.wilsonPlaq := continuous_charPlaq (SUNGroup 2) F₂.rep
  obtain ⟨habs_s, hs1_pos⟩ := faithful_wilsonPlaq_abs_and_one_pos_umor F₂
  have hbad0 : ymExpect4D (SUNGroup 2) F₂.wilsonPlaq β (cube4 N)
      (Set.indicator (Set.univ : Set (Link4D (cube4 N) → SUNGroup 2))ᶜ
        (fun _ ↦ (1 : ℝ))) = 0 := by
    rw [Set.compl_univ, Set.indicator_empty]
    exact Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const (SUNGroup 2) hs_cont β (cube4 N) 0
  have hhalf : ymExpect4D (SUNGroup 2) F₂.wilsonPlaq β (cube4 N)
      (Set.indicator (Set.univ : Set (Link4D (cube4 N) → SUNGroup 2))ᶜ
        (fun _ ↦ (1 : ℝ))) ≤ 1 / 2 := by linarith [hbad0]
  have hφ_cont : ∀ z : Site4D (cube4 N), Continuous (φ₂ z) :=
    fun z ↦ continuous_const.mul ((continuous_plaqCubeCellField hs_cont z).sub continuous_const)
  have hmean_bd : |fieldMean F₂.wilsonPlaq β (cube4 N) (plaqCubeCellField F₂.wilsonPlaq)| ≤ 1 := by
    unfold fieldMean
    exact (ymExpect4D_indicator_excision_umor hs_cont β (cube4 N) MeasurableSet.univ hhalf
      (continuous_plaqCubeCellField hs_cont 0) zero_le_one
      (fun U ↦ abs_plaqCubeCellField_le F₂.wilsonPlaq habs_s hs1_pos 0 U)).1
  have hφ_bd : ∀ (z : Site4D (cube4 N)) (U : Link4D (cube4 N) → SUNGroup 2),
      |φ₂ z U| ≤ 2 * |Z| := by
    intro z U
    dsimp only [φ₂]; unfold faithfulRescaledCubeField aff
    rw [abs_mul]
    have hcz : |plaqCubeCellField F₂.wilsonPlaq z U -
        fieldMean F₂.wilsonPlaq β (cube4 N) (plaqCubeCellField F₂.wilsonPlaq)| ≤ 2 := by
      calc |plaqCubeCellField F₂.wilsonPlaq z U -
              fieldMean F₂.wilsonPlaq β (cube4 N) (plaqCubeCellField F₂.wilsonPlaq)|
          ≤ |plaqCubeCellField F₂.wilsonPlaq z U| +
              |fieldMean F₂.wilsonPlaq β (cube4 N) (plaqCubeCellField F₂.wilsonPlaq)| :=
            abs_sub _ _
        _ ≤ 1 + 1 := add_le_add
            (abs_plaqCubeCellField_le F₂.wilsonPlaq habs_s hs1_pos z U) hmean_bd
        _ = 2 := by norm_num
    nlinarith [abs_nonneg Z]
  have hexc := ymExpect4D_goodEvent_excision_siteCorrSites_all_arity hs_cont β (cube4 N)
    hφ_cont (by positivity : 0 ≤ 2 * |Z|) hφ_bd MeasurableSet.univ hhalf k σ
  have hexc' : |siteCorrSites F₂.wilsonPlaq β (cube4 N) φ₂ k σ -
      condSiteCorrSitesMid4D (SUNGroup 2) F₂.wilsonPlaq β (cube4 N) Set.univ φ₂ k σ| ≤ 0 := by
    calc _ ≤ 4 * (2 * |Z|) ^ k * ymExpect4D (SUNGroup 2) F₂.wilsonPlaq β (cube4 N)
              (Set.indicator (Set.univ : Set (Link4D (cube4 N) → SUNGroup 2))ᶜ
                (fun _ ↦ (1 : ℝ))) := hexc
      _ = 0 := by rw [hbad0, mul_zero]
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hexc')

end

end Aperanton.UVMidpointO4KernelAndSymanzikRestoration4D
