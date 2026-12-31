import Aperanton.LocalRepairsAndExteriorMarginals4D
import Aperanton.AnyFieldInABallIsForgottenByAChainOfStepsThatRepairFirst4D
import Aperanton.LadderOfBlockAveragesItsLawsItsPotentialsAndItsSymmetriesWithAnyCosts4D
import Aperanton.StapledKernelUnderTheTransportedCoMovingMove4D
import Aperanton.EndpointHoleRemovalAndPuncturedEquipartitionPeierls4D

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
