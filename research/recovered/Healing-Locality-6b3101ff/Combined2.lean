import Aperanton.LocalRepairsAndExteriorMarginals4D
import Aperanton.AnyFieldInABallIsForgottenByAChainOfStepsThatRepairFirst4D
import Aperanton.LadderOfBlockAveragesItsLawsItsPotentialsAndItsSymmetriesWithAnyCosts4D
import Aperanton.StapledKernelUnderTheTransportedCoMovingMove4D
import Aperanton.EndpointHoleRemovalAndPuncturedEquipartitionPeierls4D
import Aperanton.HealingAtEveryOutsideFromACleaningOnABallWhoseRadiusTheFieldChooses4D

/-!
# The corner average at the isolated repair step

The offset along the axis can be true. Thus the second straight link can already
be based in the last block. Both frames and the straight links read the two
endpoint blocks for all 384 terms. We give the matrix word, identify its value
on group fields, and verify the laws and the radius for the normalized factor.

The last theorem takes the actual positive-support mark histories to the
deterministic healing theorem. It still needs the off-hole energy and the
sum of squared noise bounds.
-/

set_option autoImplicit false

namespace Aperanton.CornerAverageReadsAndSupportedHealing4D
open MeasureTheory
open Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantSoftBlockStep4D (dblSite4D)
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
  (siteInfDist siteInfDist_self siteInfDist_shiftSite4D_le_one)
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
  (fineBlock4D fineBlock4D_blockSite4D)
open Aperanton.CoarseDefectOfTheRegionalChartPotentialFromTheFormOfTheWireNearTheUnit4D
  (fineBlock4D_dblSite4D)
open Aperanton.TopStepOfThePlaquetteCellFieldInMomentsOfItsAnnulusMeanForEveryGroup4D
  (siteInfDist_le_two_mul_fineBlock4D_add_one)
open Aperanton.ConcentricAnnulusMarkovShellDecompositionAndCrossLipschitz4D
  (fineBlock4D_shiftSite4D_eq_or_shift)
open Aperanton.StapledKernelUnderTheTransportedCoMovingMove4D (fwdTransPath_congr_intra)
open Aperanton.EndpointHoleRemovalAndPuncturedEquipartitionPeierls4D
  (continuous_stapledPathHolonomy)
open Aperanton.WilsonsActionOnMatrixFieldsHasLocalDerivativesInUnitsOfItsCouplingAtEveryOrder4D
  (fieldWordVal)
open Aperanton.TheWeightOfABlockStepIsTheExponentialOfMinusASmoothFreeEnergyOfMatrixFields4D
  (UnitaryHom pathWord fieldWordVal_pathWord)
open Aperanton.LadderOfBlockStepsWithReflectionSymmetricAveragesJoinedToTheStapledLadder4D
  (gaugeMove_act)
open Aperanton.LadderOfBlockAveragesItsLawsItsPotentialsAndItsSymmetriesWithAnyCosts4D
  (AverageLaws avgFactor)
open Aperanton.AStepWithAnyLinkKernelIsAStepOfSharpnessZeroWhoseFineWeightHoldsTheKernel4D
  (kerOf actFactor)
open Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D
open Aperanton.ConesThatMeetNoRepairAndTheDecayOfSquaresAroundASmallRegion4D (cellEnergyAt)
open Aperanton.AnyFieldInABallIsForgottenByAChainOfStepsThatRepairFirst4D
open Aperanton.KernelThatRepairsSmallClustersFirstHasTheLawsOfABlockStep4D
open Aperanton.RepairsAtIsolatedPlacesLeaveARegionCleanOrUntouched4D (cubesOf)
open Aperanton.LocalRepairsAndExteriorMarginals4D

noncomputable section
variable {G : Type*} [Group G] {M : Type} [NormedRing M] [NormedAlgebra ℝ M] [StarRing M]
  {ρ : G →* M} {C N : Fin 4 → ℕ}

def cornerBlocks (e : Link4D C) : Finset (Site4D C) :=
  {e.1, shiftSite4D e.1 e.2}

def cornerMatrix (a : ℝ) (U : Link4D N → M) (e : Link4D C) : M :=
  ∑ t : (Fin 4 → Bool) × Equiv.Perm (Fin 4),
    (a / 384) • fieldWordVal U (pathWord (fun l ↦ l) e t)

theorem cornerMatrix_group (hinv : ∀ g, ρ g⁻¹ = star (ρ g)) (a : ℝ)
    (U : Link4D N → G) (e : Link4D C) :
    cornerMatrix a (fun l ↦ ρ (U l)) e =
      ∑ t : (Fin 4 → Bool) × Equiv.Perm (Fin 4),
        (a / 384) • ρ (stapledPathHolonomy U e t.1 t.2) := by
  unfold cornerMatrix
  refine Finset.sum_congr rfl fun t _ ↦ congrArg ((a / 384 : ℝ) • ·) ?_
  exact fieldWordVal_pathWord (f := fun l ↦ ρ (U l)) (j := fun l ↦ l)
    (U := U) hinv (fun _ ↦ rfl) e t

theorem cornerMatrix_eq_mean (hinv : ∀ g, ρ g⁻¹ = star (ρ g)) (a : ℝ)
    (U : Link4D N → G) (e : Link4D C) :
    cornerMatrix a (fun l ↦ ρ (U l)) e = a • (cornerAverage G C N).mean ρ U e := by
  rw [cornerMatrix_group hinv, FramedAverage.mean, Finset.smul_sum]
  change _ = ∑ t : (Fin 4 → Bool) × Equiv.Perm (Fin 4),
    a • ((1 / 384 : ℝ) • ρ (stapledPathHolonomy U e t.1 t.2))
  exact Finset.sum_congr rfl fun t _ ↦ by rw [smul_smul, ← mul_div_assoc, mul_one]

section Step
variable [∀ i, NeZero (C i)] [∀ i, NeZero (N i)]

theorem all_offsets_congr (hN : ∀ i, N i = 2 * C i) (e : Link4D C)
    {U V : Link4D N → G} (hu : ∀ l : Link4D N, fineBlock4D hN l.1 ∈ cornerBlocks e → U l = V l)
    (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    stapledPathHolonomy U e η σ = stapledPathHolonomy V e η σ := by
  have frame (x : Site4D C) (hx : x ∈ cornerBlocks e) :
      fwdTransPath U (dblSite4D x) η σ = fwdTransPath V (dblSite4D x) η σ := by
    refine fwdTransPath_congr_intra x (fun ζ ν _ ↦ hu _ ?_) η σ
    change fineBlock4D hN (blockSite4D (Nf := N) x ζ) ∈ cornerBlocks e
    rw [fineBlock4D_blockSite4D]
    exact hx
  let y := blockSite4D (Nf := N) e.1 η
  have hy : fineBlock4D hN y = e.1 := fineBlock4D_blockSite4D hN _ _
  have hz := fineBlock4D_shiftSite4D_eq_or_shift hN y e.2
  rw [hy] at hz
  have h1 : U (y, e.2) = V (y, e.2) := hu _ (by simp [cornerBlocks, hy])
  have h2 : U (shiftSite4D y e.2, e.2) = V (shiftSite4D y e.2, e.2) :=
    hu _ (by simpa only [cornerBlocks, Finset.mem_insert, Finset.mem_singleton] using hz)
  unfold stapledPathHolonomy longTwoStep
  rw [frame e.1 (by simp [cornerBlocks]), frame (shiftSite4D e.1 e.2) (by simp [cornerBlocks]),
    h1, h2]

theorem corner_radius (hN : ∀ i, N i = 2 * C i) {e : Link4D C} {l : Link4D N}
    (hl : fineBlock4D hN l.1 ∈ cornerBlocks e) :
    siteInfDist (dblSite4D (Nf := N) e.1) l.1 ≤ 3 := by
  have b := siteInfDist_le_two_mul_fineBlock4D_add_one hN (dblSite4D (Nf := N) e.1) l.1
  rw [fineBlock4D_dblSite4D] at b
  simp only [cornerBlocks, Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with h | h
  · rw [h, siteInfDist_self] at b
    omega
  · rw [h] at b
    have := siteInfDist_shiftSite4D_le_one e.1 e.2
    omega

variable [TopologicalSpace G] [IsTopologicalGroup G]

theorem corner_laws (hN : ∀ i, N i = 2 * C i) (hρ : UnitaryHom ρ) (a : ℝ) :
    AverageLaws hN ρ (cornerMatrix a) cornerBlocks where
  cont e := by
    simp only [cornerMatrix_group hρ.inv]
    exact continuous_finsetSum _ fun t _ ↦ continuous_const.smul
      (hρ.cont.comp (continuous_stapledPathHolonomy G e t.1 t.2))
  gauge γ := by
    intro U
    funext e
    rw [cornerMatrix_group hρ.inv]
    change _ = ρ (coarseGaugeOf γ e.1) * cornerMatrix a (fun l ↦ ρ (U l)) e *
      ρ (coarseGaugeOf γ (shiftSite4D e.1 e.2))⁻¹
    rw [cornerMatrix_group hρ.inv, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [gaugeMove_act, stapledPathHolonomy_gaugeTransform hN, map_mul, map_mul,
      mul_smul_comm, smul_mul_assoc]
  congr e U V h := by
    rw [cornerMatrix_group hρ.inv, cornerMatrix_group hρ.inv]
    exact Finset.sum_congr rfl fun t _ ↦ by rw [all_offsets_congr hN e h]

variable [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] [NormedStarGroup M]

/-- Normalization does not enlarge the read set. -/
theorem corner_factor (hN : ∀ i, N i = 2 * C i) (hρ : UnitaryHom ρ)
    (φ : M →L[ℝ] ℝ) (a : ℝ) :
    let k := avgFactor (Nc := C) (Nf := N) φ ρ (cornerMatrix a)
    BaseReads 3 k ∧ (∀ e X, Integrable (k e X) (probHaar G)) ∧
      ∀ e X, ∫ y, k e X y ∂probHaar G = 1 := by
  dsimp only
  have h := corner_laws hN hρ a
  have hA := h.linkAction (φ := φ) hρ.cont
  rw [h.avgFactor_eq hρ.cont]
  refine ⟨fun e U V v he ↦ (hA.linkKernel G).congr e U V
    (fun l hl ↦ he l (corner_radius hN (e := e) (l := l) hl)) v, ?_, ?_⟩
  · intro e X
    exact ((hA.continuous_exp G e X).div_const _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · intro e X
    unfold actFactor
    rw [integral_div]
    exact div_self (hA.actNorm_pos G e X).ne'

theorem repaired_corner_kernel (hN : ∀ i, N i = 2 * C i) (hρ : UnitaryHom ρ)
    {φ : M →L[ℝ] ℝ} (hφ : ∀ x y, φ (x * y) = φ (y * x)) (hs : ∀ x, φ (star x) = φ x)
    (a r r' : ℝ) :
    FieldKernel G (dblSite4D (Nc := C) (Nf := N))
      (repairedKernel (chances r r') (offOne ρ) (cubesOf 24 74)
        (kerOf (avgFactor φ ρ (cornerMatrix a)))) := by
  refine fieldKernel_repairedKernel
    (fieldKernel_of_stepKernel ((corner_laws hN hρ a).stepKernel hφ hs hρ))
    (continuous_chances r r') (fun b x ↦ (chances_bounds r r' b x).1)
    (fun b x ↦ (chances_bounds r r' b x).2) (conjLength_offOne hρ) ?_ _
  exact (hρ.cont.sub continuous_const).norm

end Step

section History
variable [TopologicalSpace G] [NormedStarGroup M] [StarModule ℝ M]
  {B : ℕ → Fin 4 → ℕ} [∀ j i, NeZero (B j i)]

/-- All algebraic parameters of the healing theorem can be chosen once, before
choosing the hole and the number of levels. -/
theorem corner_numbers (M : Type) [NormedRing M] :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ → ∃ (r' ε : ℝ) (k : ℕ),
      0 < r' ∧ 0 < ε ∧ k ≠ 0 ∧ HealingNumbers ‖(1 : M)‖ 24 3 k r r' (42501 * r') ε :=
  exists_healingNumbers (norm_nonneg (1 : M)) (by norm_num : (1 : ℝ) ≤ 42501) 24 3

/-- No independence across levels is required for this deterministic implication.
Marks of zero weight cannot serve as a draw. -/
theorem healed_of_supported (hB : ∀ j i, B (j + 1) i = 2 * B j i)
    (hρ : UnitaryHom ρ) {c : (j : ℕ) → Site4D (B j)}
    (hc : ∀ j, fineBlock4D (hB j) (c (j + 1)) = c j)
    {W X : (j : ℕ) → Link4D (B j) → G} {n : (j : ℕ) → Link4D (B j) → ℝ}
    {A n₀ k m : ℕ} {r r' ε : ℝ} (hA : 74 ≤ A) (hk : k ≠ 0) (hm : n₀ + 6 + k ≤ m)
    (hr' : 0 < r') (hnum : HealingNumbers ‖(1 : M)‖ 24 3 k r r' (42501 * r') ε)
    (hsize : ∀ j, j ≠ 0 → j ≤ m → ∀ i, 51 < B j i)
    (hsupp : ∀ j, j ≠ 0 → j ≤ m → ∃ t : Finset (Mark (B j)),
      markWeight (chances r r') (offOne ρ) t (W j) ≠ 0 ∧
      X j = repairList (cubesOf 24 74 t) (W j))
    (hno : NoiseWhereClean (fun j ↦ cornerAverage G (B j) (B (j+1))) ρ W X n c A 37 3 m r
      (NoiseNeeded ρ X c A 37 n₀ m 36 (6 + k) (42501 * r')))
    (hn : ∑ j ∈ Finset.range m, ∑ e : Link4D (B j), n j e ^ 2 ≤ ε)
    (hE : ∑ z ∈ offBall c A 37 (2 ^ n₀) m, cellEnergyAt ρ (W m) z ≤ ε)
    {P : Site4D (B 0)} (hP : siteInfDist P (c 0) + 37 ≤ A) (μ ν : Fin 4) :
    cell ρ (W 0) P μ ν ≤ r / 2 := by
  refine healed (s := 24) (q := 74) (w₀ := 3) (β := 37) (n₁ := 6)
    (Av := fun j ↦ cornerAverage G (B j) (B (j+1))) hB hρ hc
    (fun j ↦ cornerAverage_near (hB j) hρ) (by decide) (by decide) (by decide)
    (by omega) (by decide) hk hm hnum ?_ hno hn hE hP μ ν
  intro j hj hjm
  obtain ⟨t, ht, hx⟩ := hsupp j hj hjm
  rw [hx]
  have h := repairRule_of_draw (s := 24) (q := 74) hρ (hsize j hj hjm) (by decide)
    hr'.le hnum.low_le (chances_thresholds hnum.pos hr') ht
  rw [show (1 + 17 * ((2 * (24 + 1) : ℕ) : ℝ) ^ 2) = 42501 by norm_num] at h
  exact h

end History
end
end Aperanton.CornerAverageReadsAndSupportedHealing4D

/-!
# Passing from point pins to tests for the repaired corner step

Resampling the unobserved coordinates under product Haar identifies an integral
against a cylinder test with the integral against the pinned marginal. Applying
this first at fixed exterior values and then integrating those values proves
the product law for separated tests. The separation is used at every level.
-/

set_option autoImplicit false
namespace Aperanton.BufferedRepairTower4D

open MeasureTheory
open Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantSoftBlockStep4D (dblSite4D)
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
  (siteInfDist siteInfDist_triangle)
open Aperanton.CleaningOnABallTheFieldChooses4D
  (measurePreserving_piecewise measurable_piecewise_prod)
open Aperanton.AStepWithAnyLinkKernelIsAStepOfSharpnessZeroWhoseFineWeightHoldsTheKernel4D
  (kerOf)
open Aperanton.LadderOfBlockAveragesItsLawsItsPotentialsAndItsSymmetriesWithAnyCosts4D
  (avgFactor)
open Aperanton.TheWeightOfABlockStepIsTheExponentialOfMinusASmoothFreeEnergyOfMatrixFields4D
  (UnitaryHom)
open Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D (offOne cornerAt cell)
open Aperanton.AnyFieldInABallIsForgottenByAChainOfStepsThatRepairFirst4D
  (plaquette_le_of_cells)
open Aperanton.KernelThatRepairsSmallClustersFirstHasTheLawsOfABlockStep4D
open Aperanton.RepairsAtIsolatedPlacesLeaveARegionCleanOrUntouched4D (cubesOf holonomy_congr dist_of_corner)
open Aperanton.IndependentMarksAndConditionalComparison
open Aperanton.LocalRepairsAndExteriorMarginals4D
open Aperanton.CornerAverageReadsAndSupportedHealing4D

noncomputable section

section Product
variable {I G : Type*} [Fintype I] [DecidableEq I]

/-- Dependence on a set of coordinates. -/
def OnLinks (S : Finset I) (f : (I → G) → ℝ) : Prop :=
  ∀ v w, (∀ e ∈ S, v e = w e) → f v = f w

variable [TopologicalSpace G] [CompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]

theorem paste_continuous (S : Finset I) :
    Continuous fun p : (I → G) × (I → G) ↦ S.piecewise p.1 p.2 := by
  refine continuous_pi fun e ↦ ?_
  by_cases h : e ∈ S
  · simp only [Finset.piecewise_eq_of_mem _ _ _ h]
    exact (continuous_apply e).comp continuous_fst
  · simp only [Finset.piecewise_eq_of_notMem _ _ _ h]
    exact (continuous_apply e).comp continuous_snd

variable (μ : Measure G) [IsProbabilityMeasure μ]


def pin (S : Finset I) (K : (I → G) → ℝ) (v : I → G) :=
  ∫ w, K (S.piecewise v w) ∂(Measure.pi fun _ : I ↦ μ)

theorem pin_congr (S : Finset I) (K : (I → G) → ℝ) : OnLinks S (pin μ S K) := by
  intro v w h
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ congrArg K ?_)
  ext e
  by_cases he : e ∈ S
  · simp only [Finset.piecewise_eq_of_mem _ _ _ he, h e he]
  · simp only [Finset.piecewise_eq_of_notMem _ _ _ he]

/-- Integrate the unobserved coordinates against the same reference law. -/
theorem pin_test {S : Finset I} {f K : (I → G) → ℝ}
    (hf : Integrable f (Measure.pi fun _ : I ↦ μ)) (hs : OnLinks S f) (hk : Continuous K) :
    (∫ v, f v * K v ∂(Measure.pi fun _ : I ↦ μ)) = ∫ v, f v * pin μ S K v ∂(Measure.pi fun _ : I ↦ μ) := by
  obtain ⟨b, hb⟩ := isCompact_univ.exists_bound_of_continuousOn hk.continuousOn
  have hi : Integrable (fun v ↦ f v * K v) (Measure.pi fun _ : I ↦ μ) := hf.mul_bdd hk.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ hb x (Set.mem_univ x))
  have h := integral_map (μ := ((Measure.pi fun _ : I ↦ μ)).prod (Measure.pi fun _ : I ↦ μ))
    (measurable_piecewise_prod S).aemeasurable (f := fun x ↦ f x * K x)
    (by rw [(measurePreserving_piecewise μ S).map_eq]; exact hi.aestronglyMeasurable)
  rw [(measurePreserving_piecewise μ S).map_eq] at h
  have hc := (measurePreserving_piecewise μ S).integrable_comp_of_integrable hi
  refine h.trans ((integral_prod _ hc).trans ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
  unfold pin
  dsimp only
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
  exact congrArg (· * K (S.piecewise v w))
    (hs (S.piecewise v w) v fun e he ↦ Finset.piecewise_eq_of_mem _ _ _ he)

/-- At each fixed pin, a separated central test retains its original mean. -/
theorem pin_test_split {S T : Finset I} {f K : (I → G) → ℝ}
    (hf : Integrable f (Measure.pi fun _ : I ↦ μ)) (hs : OnLinks S f) (hk : Continuous K) (hd : Disjoint S T)
    (split : ∀ v, pin μ (S ∪ T) K v = pin μ S K v * pin μ T K v) (v : I → G) :
    pin μ T (fun y ↦ f y * K y) v = (∫ y, f y * K y ∂(Measure.pi fun _ : I ↦ μ)) * pin μ T K v := by
  let k := fun y ↦ K (T.piecewise v y)
  have hkc : Continuous k := hk.comp ((paste_continuous T).comp
    (continuous_const.prodMk continuous_id))
  have hp (u : I → G) : pin μ S k u = pin μ S K u * pin μ T K v := by
    have he : pin μ S k u = pin μ (S ∪ T) K (S.piecewise u v) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
      apply congrArg K
      ext e
      by_cases h : e ∈ S
      · have h' := Finset.disjoint_left.mp hd h
        simp [Finset.piecewise, h, h']
      · simp [Finset.piecewise, h]
    rw [he, split, pin_congr μ S K (S.piecewise u v) u
      (fun e h ↦ Finset.piecewise_eq_of_mem _ _ _ h),
      pin_congr μ T K (S.piecewise u v) v
        (fun e h ↦ Finset.piecewise_eq_of_notMem _ _ _ (Finset.disjoint_right.mp hd h))]
  have h0 : pin μ T (fun y ↦ f y * K y) v = ∫ w, f w * k w ∂(Measure.pi fun _ : I ↦ μ) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
    exact congrArg (· * k w) (hs (T.piecewise v w) w fun e he ↦
      Finset.piecewise_eq_of_notMem _ _ _ (Finset.disjoint_left.mp hd he))
  rw [h0, pin_test μ hf hs hkc, pin_test μ hf hs hk, ← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
  dsimp only
  rw [hp, mul_assoc]

theorem test_split {S T : Finset I} {f g K : (I → G) → ℝ}
    (hf : Continuous f) (hs : OnLinks S f) (hg : Continuous g) (ht : OnLinks T g)
    (hk : Continuous K) (hd : Disjoint S T)
    (split : ∀ v, pin μ (S ∪ T) K v = pin μ S K v * pin μ T K v) :
    (∫ v, f v * g v * K v ∂(Measure.pi fun _ : I ↦ μ)) = (∫ v, f v * K v ∂(Measure.pi fun _ : I ↦ μ)) * ∫ v, g v * K v ∂(Measure.pi fun _ : I ↦ μ) := by
  have fi : Integrable f (Measure.pi fun _ : I ↦ μ) := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have gi : Integrable g (Measure.pi fun _ : I ↦ μ) := hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc
    _ = ∫ v, g v * (f v * K v) ∂(Measure.pi fun _ : I ↦ μ) :=
      integral_congr_ae (Filter.Eventually.of_forall fun v ↦ by ring)
    _ = _ := by
      rw [pin_test μ (K := fun v ↦ f v * K v) gi ht (hf.mul hk),
        pin_test μ gi ht hk, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
      dsimp only
      rw [pin_test_split μ fi hs hk hd split v, mul_left_comm]

end Product

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {C N : Fin 4 → ℕ} [∀ i, NeZero (C i)] [∀ i, NeZero (N i)]

abbrev Field (C : Fin 4 → ℕ) (G : Type*) := Link4D C → G

def inside (P : Site4D C) (a : ℕ) : Finset (Link4D C) :=
  Finset.univ.filter fun e ↦ siteInfDist P e.1 ≤ a

def outside (P : Site4D C) (d : ℕ) : Finset (Link4D C) :=
  Finset.univ.filter fun e ↦ d < siteInfDist P e.1

/-- The three pointwise marginal facts used in moving one level. -/
structure LocalStep (K : Field N G → Field C G → ℝ) : Prop where
  law : FieldKernel G (dblSite4D (Nf := N) (Nc := C)) K
  central : ∀ (P : Site4D C) (a : ℕ) (v : Field C G), OnLinks (inside (dblSite4D (Nf := N) P) (2*a+128))
    (fun U ↦ pin (probHaar G) (inside P a) (K U) v)
  exterior : ∀ (P : Site4D C) (d : ℕ), 128 ≤ d → ∀ v : Field C G, OnLinks (outside (dblSite4D (Nf := N) P) (2*d-128))
    (fun U ↦ pin (probHaar G) (outside P d) (K U) v)
  split : ∀ (P : Site4D C) (a d : ℕ), a + 256 ≤ d → ∀ U v,
    pin (probHaar G) (inside P a ∪ outside P d) (K U) v =
      pin (probHaar G) (inside P a) (K U) v * pin (probHaar G) (outside P d) (K U) v

theorem corner_step {M : Type} [NormedRing M] [NormedAlgebra ℝ M] [StarRing M]
    [NormedStarGroup M] {ρ : G →* M} (hN : ∀ i, N i = 2*C i) (hsize : ∀ i, 51 < N i)
    (hρ : UnitaryHom ρ) {φ : M →L[ℝ] ℝ}
    (hφ : ∀ x y, φ (x * y) = φ (y * x)) (hs : ∀ x, φ (star x) = φ x)
    (a r r' : ℝ) :
    LocalStep (N := N) (C := C)
      (repairedKernel (chances r r') (offOne ρ) (cubesOf 24 74)
        (kerOf (avgFactor φ ρ (cornerMatrix a)))) := by
  obtain ⟨hk,hi,hn⟩ := corner_factor hN hρ φ a
  let k := avgFactor (Nc := C) (Nf := N) φ ρ (cornerMatrix a)
  let K := repairedKernel (chances r r') (offOne ρ) (cubesOf 24 74) (kerOf k)
  have hp (S : Finset (Link4D C)) (U : Field N G) (v : Field C G) :
      pin (probHaar G) S (K U) v = marginal 24 74 k (chances r r') (offOne ρ) S U v :=
    integrate_pinned (probHaar G) (chances r r') (offOne ρ) hi hn S U v
  have hout (P : Site4D C) (d : ℕ) (e) (he : e ∈ outside P d) :
      d < siteInfDist P e.1 := (Finset.mem_filter.mp he).2
  have hin (P : Site4D C) (a : ℕ) (e) (he : e ∈ inside P a) :
      siteInfDist P e.1 ≤ a := (Finset.mem_filter.mp he).2
  change LocalStep K
  refine ⟨repaired_corner_kernel hN hρ hφ hs a r r', ?_, ?_, ?_⟩
  · intro P b v U V huv
    dsimp only
    rw [hp, hp]
    refine marginal_local (s := 24) (q := 74) hsize (by decide) hk _ _ _ _ ?_
    rintro l ⟨e,he,hl⟩
    refine huv l (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
    have h := siteInfDist_triangle (dblSite4D (Nf := N) P) (dblSite4D (Nf := N) e.1) l.1
    rw [doubled_distance hN] at h
    have := hin P b e he
    omega
  · intro P d hd v U V huv
    dsimp only
    rw [hp, hp]
    refine marginal_local (s := 24) (q := 74) hsize (by decide) hk _ _ _ _ ?_
    intro l hl
    refine huv l (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
    have := outside_read hN (hout P d) hl
    omega
  · intro P b d hd U v
    rw [hp, hp, hp]
    refine marginal_split (s := 24) (q := 74) hsize (by decide) hk _ _ _ _ ?_
      (disjoint_reads hN (hin P b) (hout P d) (by omega)) U v
    exact Finset.disjoint_left.mpr fun {e} he he' ↦
      (not_lt_of_ge ((hin P b e he).trans (by omega : b ≤ d))) (hout P d e he')

def advance (K : Field N G → Field C G → ℝ) (f : Field C G → ℝ) (U : Field N G) :=
  ∫ v, f v * K U v ∂linkHaar4D G C

variable {K : Field N G → Field C G → ℝ}

theorem advance_cont (h : LocalStep K) {f : Field C G → ℝ}
    (hf : Integrable f (linkHaar4D G C)) : Continuous (advance K f) := by
  obtain ⟨b, hb⟩ := isCompact_univ.exists_bound_of_continuousOn h.law.cont.continuousOn
  refine continuous_of_dominated (μ := linkHaar4D G C) (F := fun U v ↦ f v * K U v)
    (bound := fun v ↦ ‖f v‖ * b)
    (fun U ↦ hf.aestronglyMeasurable.mul (h.law.continuous_right U).aestronglyMeasurable)
    (fun U ↦ Filter.Eventually.of_forall fun v ↦ ?_) (hf.norm.mul_const b)
    (Filter.Eventually.of_forall fun v ↦ continuous_const.mul (h.law.continuous_left v))
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hb (U,v) (Set.mem_univ _)) (norm_nonneg _)

theorem advance_reads (h : LocalStep K) {S : Finset (Link4D C)} {D : Finset (Link4D N)}
    {f : Field C G → ℝ} (hf : Integrable f (linkHaar4D G C)) (hr : OnLinks S f)
    (hp : ∀ v, OnLinks D (fun U ↦ pin (probHaar G) S (K U) v)) :
    OnLinks D (advance K f) := by
  intro U V hUV
  unfold advance linkHaar4D
  rw [pin_test (probHaar G) hf hr (h.law.continuous_right U),
    pin_test (probHaar G) hf hr (h.law.continuous_right V)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun v ↦
    congrArg (f v * ·) (hp v U V hUV))

theorem separate_sets (P : Site4D C) {a d : ℕ} (hd : a + 256 ≤ d) :
    Disjoint (inside P a) (outside P d) := by
  refine Finset.disjoint_left.mpr fun {e} he he' ↦ ?_
  have h₁ : siteInfDist P e.1 ≤ a := (Finset.mem_filter.mp he).2
  have h₂ : d < siteInfDist P e.1 := (Finset.mem_filter.mp he').2
  omega

/-- With the extra unit at d = 258, the whole cone even fits after
removing a collar of width d from the free ball, at every positive depth. -/
theorem inner_cone {d : ℕ} (hd : 258 ≤ d) (n : ℕ) :
    reach 128 1 (n+1) + d ≤ free 128 d (n+1) := by
  have h := reach_eq 128 1 (n+1)
  have ht : 2 ≤ (2 : ℕ) ^ (n+1) := by
    rw [pow_succ]
    have : 0 < (2 : ℕ) ^ n := by positivity
    omega
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le ht
  rw [free_eq (by omega : 128 ≤ d), hk, Nat.add_mul]
  rw [hk, Nat.add_mul] at h
  have := Nat.mul_le_mul_left k (by omega : 1 + 128 ≤ d - 128)
  omega

theorem advance_split (h : LocalStep K) {P : Site4D C} {a d : ℕ} (hd : a + 256 ≤ d)
    {f g : Field C G → ℝ} (hf : Continuous f) (hs : OnLinks (inside P a) f)
    (hg : Continuous g) (ht : OnLinks (outside P d) g) :
    advance K (fun v ↦ f v * g v) = fun U ↦ advance K f U * advance K g U :=
  funext fun U ↦ test_split (probHaar G) hf hs hg ht (h.law.continuous_right U)
    (separate_sets P hd) (h.split P a d hd U)

theorem pin_cont (h : LocalStep K) (T : Finset (Link4D C)) (v : Field C G) :
    Continuous (fun U ↦ pin (probHaar G) T (K U) v) :=
  continuous_integral_compact (linkHaar4D G C) (fun U w ↦ K U (T.piecewise v w))
    (h.law.cont.comp (continuous_fst.prodMk
      ((paste_continuous T).comp (continuous_const.prodMk continuous_snd))))


/-! The first step carries point observations. All subsequent steps integrate
the actual intervening field. The total depth is n + 1. -/
section Ladder

variable {B : ℕ → Fin 4 → ℕ} [∀ j i, NeZero (B j i)]
  (D : (j : ℕ) → Field (B (j+1)) G → Field (B j) G → ℝ)
  (P : Site4D (B 0)) (d : ℕ) (v : Field (B 0) G)

def observed (f : Field (B 0) G → ℝ) (n : ℕ) : Field (B (n+1)) G → ℝ :=
  pull (X := fun j ↦ Field (B (j+1)) G) (fun j ↦ advance (D (j+1)))
    (fun U ↦ pin (probHaar G) (outside P d) (fun x ↦ f x * D 0 U x) v) n

def likelihood (n : ℕ) : Field (B (n+1)) G → ℝ :=
  pull (X := fun j ↦ Field (B (j+1)) G) (fun j ↦ advance (D (j+1)))
    (fun U ↦ pin (probHaar G) (outside P d) (D 0 U) v) n

def forward (f : Field (B 0) G → ℝ) (n : ℕ) : Field (B n) G → ℝ :=
  pull (X := fun j ↦ Field (B j) G) (fun j ↦ advance (D j)) f n

/-- The buffer is needed at each level. There is no hypothesis on the
product of the two pullbacks or on the support of the pullbacks. -/
theorem separated_history {a : ℕ} (hd : a + 256 ≤ d)
    {f : Field (B 0) G → ℝ} (hf : Integrable f (linkHaar4D G (B 0))) (hr : OnLinks (inside P a) f)
    (n : ℕ) (hl : ∀ j ≤ n, LocalStep (D j)) :
    let F := forward D f (n+1)
    let L := likelihood D P d v n
    Continuous F ∧ OnLinks (inside (cornerAt B P (n+1)) (reach 128 a (n+1))) F ∧
    Continuous L ∧ OnLinks (outside (cornerAt B P (n+1)) (free 128 d (n+1))) L ∧
    (∀ U, 0 < L U) ∧ observed D P d v f n = fun U ↦ F U * L U := by
  induction n with
  | zero =>
    have h := hl 0 (Nat.le_refl _)
    refine ⟨advance_cont h hf, advance_reads h hf hr (h.central P a),
      pin_cont h (outside P d) v, h.exterior P d (by omega) v, ?_, ?_⟩
    · intro U
      exact integral_pos_of_pos (G := G) (N := B 0)
        (F := fun w ↦ D 0 U ((outside P d).piecewise v w))
        ((h.law.continuous_right U).comp ((paste_continuous (outside P d)).comp
          (continuous_const.prodMk continuous_id))) (fun _ ↦ h.law.pos _ _)
    · exact funext fun U ↦ pin_test_split (probHaar G) hf hr (h.law.continuous_right U)
        (separate_sets P hd) (h.split P a d hd U) v
  | succ n ih =>
    obtain ⟨hF,hS,hL,hT,hp,he⟩ := ih fun j hj ↦ hl j (Nat.le_succ_of_le hj)
    have h := hl (n+1) (Nat.le_refl _)
    have hg : reach 128 a (n+1) + 256 ≤ free 128 d (n+1) :=
      separated (R := 128) hd (n+1)
    have fi := integrable_continuous_linkHaar4D G hF
    have li := integrable_continuous_linkHaar4D G hL
    refine ⟨advance_cont h fi, advance_reads h fi hS (h.central _ _),
      advance_cont h li, advance_reads h li hT (h.exterior _ _ (by omega)), ?_, ?_⟩
    · intro U
      exact integral_pos_of_pos (G := G) (N := B (n+1))
        (hL.mul (h.law.continuous_right U)) (fun x ↦ mul_pos (hp x) (h.law.pos U x))
    · change advance (D (n+1)) (observed D P d v f n) = _
      rw [he]
      exact advance_split h hg hF hS hL hT

/-- A uniform bound on the unobserved forward mean at each fine exterior
bounds the ratio for every fixed coarse exterior. Dummy coordinates on both
sides of the last cut are integrated against probability Haar. -/
theorem buffered_comparison {a : ℕ} (hd : a + 256 ≤ d)
    {f : Field (B 0) G → ℝ} (hf : Integrable f (linkHaar4D G (B 0))) (hr : OnLinks (inside P a) f)
    (n : ℕ) (hl : ∀ j ≤ n, LocalStep (D j))
    (W : Field (B (n+1)) G → ℝ) (hw : Continuous W) (hwpos : ∀ U, 0 < W U) (b : ℝ) :
    let μ := linkHaar4D G (B (n+1))
    let T := outside (cornerAt B P (n+1)) (free 128 d (n+1))
    let J := observed D P d v f n
    let L := likelihood D P d v n
    let F := forward D f (n+1)
    (∀ y, (∫ z, W (T.piecewise y z) * F (T.piecewise y z) ∂μ) ≤
      b * ∫ z, W (T.piecewise y z) ∂μ) →
    (∫ U, W U * J U ∂μ) / (∫ U, W U * L U ∂μ) ≤ b := by
  intro μ T J L F bound
  obtain ⟨hF,_,hL,hT,hpos,he⟩ := separated_history D P d v hd hf hr n hl
  have hJ : Continuous J := by
    unfold J
    rw [he]
    exact hF.mul hL
  have den : 0 < ∫ U, W U * L U ∂μ :=
    integral_pos_of_pos (hw.mul hL) fun x ↦ mul_pos (hwpos x) (hpos x)
  refine (div_le_iff₀ den).mpr ?_
  have identity (A : Field (B (n+1)) G → ℝ) (ha : Continuous A) :
      (∫ U, A U ∂μ) = ∫ y, (∫ z, A (T.piecewise y z) ∂μ) ∂μ := by
    have h := integral_map (μ := μ.prod μ) (measurable_piecewise_prod T).aemeasurable
      (f := A) ha.aestronglyMeasurable
    have hm : Measure.map (fun p : Field (B (n+1)) G × Field (B (n+1)) G ↦ T.piecewise p.1 p.2) (μ.prod μ) = μ :=
      (measurePreserving_piecewise (probHaar G) T).map_eq
    rw [hm] at h
    exact h.trans (integral_prod _ ((ha.comp (paste_continuous T)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)))
  have int (A : Field (B (n+1)) G → ℝ) (ha : Continuous A) :
      Integrable (fun y ↦ ∫ z, A (T.piecewise y z) ∂μ) μ :=
    (continuous_integral_compact μ (fun y z ↦ A (T.piecewise y z))
      (ha.comp (paste_continuous T))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  rw [identity (fun U ↦ W U * J U) (hw.mul hJ),
    identity (fun U ↦ W U * L U) (hw.mul hL), ← integral_const_mul]
  refine integral_mono (int _ (hw.mul hJ)) ((int _ (hw.mul hL)).const_mul b) fun y ↦ ?_
  have heq (z) : L (T.piecewise y z) = L y :=
    hT _ _ fun e he' ↦ Finset.piecewise_eq_of_mem _ _ _ he'
  have eqJ (z) : J (T.piecewise y z) = F (T.piecewise y z) * L y :=
    (congrFun he _).trans (congrArg (F (T.piecewise y z) * ·) (heq z))
  change (∫ z, W (T.piecewise y z) * J (T.piecewise y z) ∂μ) ≤
    b * ∫ z, W (T.piecewise y z) * L (T.piecewise y z) ∂μ
  simp_rw [eqJ, heq, ← mul_assoc, integral_mul_const]
  exact (mul_le_mul_of_nonneg_right (bound y) (hpos y).le).trans_eq (by ring)

/-- The literal supremum in the buffered lemma. The conditional means have
a compact range, and all fine exterior pins have strictly positive mass. -/
theorem buffered_le_sup {a : ℕ} (hd : a + 256 ≤ d)
    {f : Field (B 0) G → ℝ} (hf : Integrable f (linkHaar4D G (B 0))) (hr : OnLinks (inside P a) f)
    (n : ℕ) (hl : ∀ j ≤ n, LocalStep (D j))
    (W : Field (B (n+1)) G → ℝ) (hw : Continuous W) (hwpos : ∀ U, 0 < W U) :
    let μ := linkHaar4D G (B (n+1))
    let T := outside (cornerAt B P (n+1)) (free 128 d (n+1))
    let J := observed D P d v f n
    let L := likelihood D P d v n
    let F := forward D f (n+1)
    (∫ U, W U * J U ∂μ) / (∫ U, W U * L U ∂μ) ≤
      sSup (Set.range fun y ↦ pin (probHaar G) T (fun U ↦ W U * F U) y /
        pin (probHaar G) T W y) := by
  intro μ T J L F
  have hf' : Continuous F := (separated_history D P d v hd hf hr n hl).1
  have hc (A : Field (B (n+1)) G → ℝ) (ha : Continuous A) :
      Continuous (pin (probHaar G) T A) :=
    continuous_integral_compact μ (fun y z ↦ A (T.piecewise y z))
      (ha.comp (paste_continuous T))
  have pos (y) : 0 < pin (probHaar G) T W y :=
    integral_pos_of_pos (G := G) (N := B (n+1)) (F := fun z ↦ W (T.piecewise y z))
      (hw.comp ((paste_continuous T).comp (continuous_const.prodMk continuous_id)))
      (fun _ ↦ hwpos _)
  have compact := isCompact_range
    ((hc _ (hw.mul hf')).div (hc W hw) fun y ↦ (pos y).ne')
  refine buffered_comparison D P d v hd hf hr n hl W hw hwpos _ ?_
  intro y
  exact (div_le_iff₀ (pos y)).mp (le_csSup compact.bddAbove ⟨y, rfl⟩)

end Ladder

section Plaquette

variable {M : Type} [NormedRing M] [NormedAlgebra ℝ M] [StarRing M] [NormedStarGroup M]
    {ρ : G →* M} {B : ℕ → Fin 4 → ℕ} [∀ j i, NeZero (B j i)]

def rough (ρ : G →* M) (p : Plaquette4D C) (r : ℝ) (V : Field C G) : ℝ :=
  {U : Field C G | r ≤ offOne ρ (plaquetteHolonomy4D U p)}.indicator (fun _ ↦ (1 : ℝ)) V

/-- The deterministic conclusion of healed_of_supported excludes the exact
indicator used for the conditional comparison, including its equality case. -/
theorem rough_vanishes {p : Plaquette4D C} {r : ℝ} {V : Field C G} (hr : 0 < r)
    (h : ∀ i j, cell ρ V p.1 i j ≤ r / 2) : rough ρ p r V = 0 := by
  have ht := (plaquette_le_of_cells p h).trans_lt (half_lt_self hr)
  exact Set.indicator_of_notMem (show V ∉ {U : Field C G |
    r ≤ offOne ρ (plaquetteHolonomy4D U p)} from not_le.mpr ht) _

theorem rough_test (hρ : UnitaryHom ρ) (p : Plaquette4D C) (r : ℝ) :
    Integrable (rough ρ p r) (linkHaar4D G C) ∧ OnLinks (inside p.1 1) (rough ρ p r) := by
  constructor
  · have hc : Continuous fun U : Field C G ↦ offOne ρ (plaquetteHolonomy4D U p) :=
      ((hρ.cont.comp (continuous_plaquetteHolonomy4D G p)).sub continuous_const).norm
    have hm : MeasurableSet {U : Field C G | r ≤ offOne ρ (plaquetteHolonomy4D U p)} :=
      measurableSet_le measurable_const hc.measurable
    exact (integrable_const (μ := linkHaar4D G C) (1 : ℝ)).indicator hm
  · intro U V h
    have he : plaquetteHolonomy4D U p = plaquetteHolonomy4D V p :=
      holonomy_congr fun e he ↦ h e (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, dist_of_corner (p := p) he⟩)
    simp only [rough, Set.indicator, Set.mem_setOf_eq, he]

def cornerKernel (B : ℕ → Fin 4 → ℕ) [∀ j i, NeZero (B j i)] (ρ : G →* M)
    (φ : M →L[ℝ] ℝ) (a : ℕ → ℝ) (r r' : ℝ) (j : ℕ) :
    Field (B (j+1)) G → Field (B j) G → ℝ :=
  repairedKernel (chances r r') (offOne ρ) (cubesOf 24 74)
    (kerOf (avgFactor φ ρ (cornerMatrix (a j))))

/-- Lemma 2 for the rough central plaquette at depth n+1. All denominators,
support propagation, the pin identity and the factorization are discharged.
The fine conditional estimate against W remains an input. -/
theorem rough_corner_comparison (hB : ∀ j i, B (j+1) i = 2 * B j i)
    (hρ : UnitaryHom ρ) {φ : M →L[ℝ] ℝ} (hφ : ∀ x y, φ (x*y) = φ (y*x))
    (hs : ∀ x, φ (star x) = φ x) (a : ℕ → ℝ) (r r' : ℝ)
    (p : Plaquette4D (B 0)) {d : ℕ} (hd : 258 ≤ d) (v : Field (B 0) G)
    (n : ℕ) (hsize : ∀ j ≤ n, ∀ i, 51 < B (j+1) i)
    (W : Field (B (n+1)) G → ℝ) (hw : Continuous W) (hwpos : ∀ U, 0 < W U) :
    let D := cornerKernel B ρ φ a r r'
    let μ := linkHaar4D G (B (n+1))
    let T := outside (cornerAt B p.1 (n+1)) (free 128 d (n+1))
    let J := observed D p.1 d v (rough ρ p r) n
    let L := likelihood D p.1 d v n
    let F := forward D (rough ρ p r) (n+1)
    (∫ U, W U * J U ∂μ) / (∫ U, W U * L U ∂μ) ≤
      sSup (Set.range fun y ↦ pin (probHaar G) T (fun U ↦ W U * F U) y /
        pin (probHaar G) T W y) := by
  obtain ⟨hi,hr⟩ := rough_test hρ p r
  exact buffered_le_sup (cornerKernel B ρ φ a r r') p.1 d v (a := 1) (by omega) hi hr n
    (fun j hj ↦ corner_step (hB j) (hsize j hj) hρ hφ hs (a j) r r') W hw hwpos

end Plaquette
end
end Aperanton.BufferedRepairTower4D
