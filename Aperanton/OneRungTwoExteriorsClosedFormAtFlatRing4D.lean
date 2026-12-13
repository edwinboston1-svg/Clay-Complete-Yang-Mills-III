/-
  Aperanton.OneRungTwoExteriorsClosedFormAtFlatRing4D
  The one-rung conditional mean of a centre pickup over a nested region moves by at most
  `2 ε₁ + 4 B (η + θ^(K + 1))` between two fine configurations whose 2-rings are flat, at a
  coarse field with small plaquettes on the 1-collar: root 922's closed form on the lattice.
-/
import Aperanton.GroupCutoffOneOnGoodCollarAndStrideGroupsJointRoughWeight4D

/-!
# The closed form of the nested contraction at two exteriors with flat rings

WHAT IT BINDS. The density `stapledBlockKer * wilsonBoltzmann4D` of one block step at a fixed
coarse field, through the one-rung conditional mean `stepSetCondExpect` over the non-tree fine
links of the nested regions `nestedBallAnnulusBlockRegion4D z₀ n idx m` (root 921): the ball
group with its buffer, then the stride ring groups `idx 0 < idx 1 < …`. The pickup is a
continuous bounded function of the matrix carrier's fine field that reads the centre block and
is invariant under the block gauge. The tower is root 914's `stepSetClassTower` over the
family `S' m = (the slice m) ∩ (the slice M' + 2)`, with the reference mean over the slice
`M' + 2` itself at a second fine configuration.

WHAT THE MODULE PROVES.

* (`TEC0`) `ReadsTreeGaugeOn`, the functions of the fine configuration that read only the
  tree-gauge values at the non-tree links based in a region, with its rules (`mono`, `mul`,
  the products `roughRangeProd`); `twoSided_weaken`: a two-sided ratio with the constant `δ`
  holds with every larger constant; `roughRangeProd_measurable_and_range`;
  `roughGroupWeight_nonneg`.
* (`TEC1`) `readsTreeGaugeOn_centrePickup`: a pickup of the centre block that is invariant
  under the block gauge reads the tree-gauge values of every region that holds the centre
  block. `readsTreeGaugeOn_cleanBallGroupCutoff4D`: the ball group's cutoff reads those of
  every region that holds the ball and its 2-block buffer. `ball_subset_nestedRegion_one`,
  `ballBuffer_subset_nestedRegion_one`, `regCollar3_ball_subset_nestedRegion`,
  `regCollar3_strideGroup_subset_nestedRegion`: the ball, its buffer and the 3-collars of the
  groups lie in the nested regions.
* (`TEC2`) `nestedBallAnnulus_oneRung_twoExteriors_closedForm`, THE CLOSED FORM AT TWO
  EXTERIORS: for `K ≤ M'`, the region `Θ` of index `M' + 2`, a coarse field whose plaquettes
  at the blocks of the 1-collar of `Θ` have a deficit at most `T`, and two fine
  configurations `U₁`, `U₂` that are `ε'`-flat on the 2-collar outside `Θ`:

      |E_Θ[Φ](U₁) - E_Θ[Φ](U₂)| ≤ 2 ε₁ + 4 BΨ (4 e^(δ_max) (e^(δ_max) - 1) + θ^(K + 1)),

  `θ = (1 + 2 e^(δ_max)) p`, under `θ ≤ 1/2`, `δ_seq k ≤ δ_max` for `k < K`; `ε₁` is the
  constant of root 921's clean ball, `δ_seq k` the ratio constant of the ring group `idx k`,
  and `p = roughGroupWeight` the number of root 928 for the region `Θ`.

THE DOMAIN OF THE THEOREM. Every compact connected simple Lie group with its matrix carrier,
every doubled 4D torus, every centre block, every `n`, every strictly increasing sequence of
ring indices with `idx 0 ≥ 1`; `0 < a_ker ≤ 10⁻¹⁷ / d²`, `β ≥ 0`, the three radii below the
constants of root 921 and above the thresholds of root 852's cover theorem at `(δ_f, δ_w)`,
`256 δ_f ≤ δ_w`; the conditions of root 926 on `(θ₁, τ₁, ε, ε', T, M)`; the pickup continuous,
bounded by `BΨ`, Lipschitz with the constant `L_G` in the chart coordinates of the innermost
shell.
-/

set_option autoImplicit false

namespace Aperanton.OneRungTwoExteriorsClosedFormAtFlatRing4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.LieExpHaarJacobian4D
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D
open Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.LayerChainConditionalMeanGlobalSlope4D
open Aperanton.ConcentricAnnulusMarkovShellDecompositionAndCrossLipschitz4D
open Aperanton.ConcentricAnnulusCleanCollarCrossLipschitzAndCondFluctWeld4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.PyramidFinestSliceIntegratedWeight4D
open Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D
open Aperanton.ExteriorMeanJensenOntoAnyLadderLinkSet4D
open Aperanton.RegionalFourPointInnerSideStep4D
open Aperanton.ClassTowerCentredReductionAndRoughGroupRules4D
open Aperanton.AnnularFreeEnergyMixedDiffAndOneRungFourPointRatio4D
open Aperanton.OneRungNestedSetsClassTower4D
open Aperanton.OuterShellCondMeanExponentialMomentAndCoarseFieldResponse4D
open Aperanton.NestedBallAnnulusOneRungContractionAndCoarseLocalMean4D
open Aperanton.FatCentreCoalescingAndRecursiveRoughTailContraction4D
open Aperanton.StapledLinkKernelPathDeficitTwoSided4D
open Aperanton.RegionalBlockStepDensityRatioAndConditionalWeight4D
open Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D
open Aperanton.CanonicalReferencePatchCostAndFlatCollarPeierlsBound4D
open Aperanton.JointBadCellsConditionalWeightAtFlatRing4D
open Aperanton.CoarsePlaquetteFromGoodCellsAndFixedDatumWeld4D
open Aperanton.GroupCutoffOneOnGoodCollarAndStrideGroupsJointRoughWeight4D

noncomputable section

/-! ## Section 0 (`TEC0`). Functions that read the tree-gauge values of a region -/

/-- **`TEC0` (`ReadsTreeGaugeOn`).** A function of the fine configuration that reads only the
    tree-gauge values at the non-tree links based in the blocks of a region. -/
def ReadsTreeGaugeOn {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (f : (Link4D Nf → G) → ℝ) : Prop :=
  ∀ U₁ U₂ : Link4D Nf → G,
    (∀ w : NonTreeLink4D Nc Nf, fineBlock4D hNf w.1.1 ∈ Λ →
      treeGaugeFixedNonTree hNf U₁ w = treeGaugeFixedNonTree hNf U₂ w) → f U₁ = f U₂

/-- A function that reads a region reads every region that holds its non-tree links. -/
theorem ReadsTreeGaugeOn.mono {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    {hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ} {Λ Λ' : Finset (Site4D Nc)}
    {f : (Link4D Nf → G) → ℝ} (hf : ReadsTreeGaugeOn hNf Λ f)
    (hsub : ∀ w : NonTreeLink4D Nc Nf, fineBlock4D hNf w.1.1 ∈ Λ →
      fineBlock4D hNf w.1.1 ∈ Λ') : ReadsTreeGaugeOn hNf Λ' f :=
  fun U₁ U₂ h ↦ hf U₁ U₂ fun w hw ↦ h w (hsub w hw)

/-- The product of two functions that read a region reads it. -/
theorem ReadsTreeGaugeOn.mul {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    {hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ} {Λ : Finset (Site4D Nc)}
    {f g : (Link4D Nf → G) → ℝ} (hf : ReadsTreeGaugeOn hNf Λ f)
    (hg : ReadsTreeGaugeOn hNf Λ g) : ReadsTreeGaugeOn hNf Λ (fun U ↦ f U * g U) :=
  fun U₁ U₂ h ↦ by
    have e1 : f U₁ = f U₂ := hf U₁ U₂ h
    have e2 : g U₁ = g U₂ := hg U₁ U₂ h
    change f U₁ * g U₁ = f U₂ * g U₂
    rw [e1, e2]

/-- The product of the rough functions of a range of cutoffs that read a region reads it. -/
theorem readsTreeGaugeOn_roughRangeProd {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {Λ : Finset (Site4D Nc)}
    (χ : ℕ → (Link4D Nf → G) → ℝ) (a b : ℕ)
    (hχ : ∀ i, a ≤ i → i < b → ReadsTreeGaugeOn hNf Λ (χ i)) :
    ReadsTreeGaugeOn hNf Λ (roughRangeProd χ a b) :=
  fun U₁ U₂ h ↦ by
    unfold roughRangeProd
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    obtain ⟨hai, hib⟩ := Finset.mem_Ico.mp hi
    have e1 : χ i U₁ = χ i U₂ := hχ i hai hib U₁ U₂ h
    rw [e1]

/-- **`TEC0` (`twoSided_weaken`).** A two-sided ratio with the constant `δ` holds with every
    larger constant. -/
theorem twoSided_weaken {δ δ' μ x y : ℝ} (hδ : δ ≤ δ') (hμ : 0 ≤ μ) (hy : 0 ≤ y)
    (h : Real.exp (-δ) * μ * y ≤ x ∧ x ≤ Real.exp δ * μ * y) :
    Real.exp (-δ') * μ * y ≤ x ∧ x ≤ Real.exp δ' * μ * y := by
  have h1 : Real.exp (-δ') ≤ Real.exp (-δ) := Real.exp_le_exp.mpr (by linarith)
  have h2 : Real.exp δ ≤ Real.exp δ' := Real.exp_le_exp.mpr hδ
  have hμy : 0 ≤ μ * y := mul_nonneg hμ hy
  have m1 := mul_le_mul_of_nonneg_right h1 hμy
  have m2 := mul_le_mul_of_nonneg_right h2 hμy
  constructor
  · linarith [h.1, show Real.exp (-δ') * μ * y = Real.exp (-δ') * (μ * y) by ring,
      show Real.exp (-δ) * μ * y = Real.exp (-δ) * (μ * y) by ring]
  · linarith [h.2, show Real.exp δ' * μ * y = Real.exp δ' * (μ * y) by ring,
      show Real.exp δ * μ * y = Real.exp δ * (μ * y) by ring]

/-- **`TEC0` (`roughRangeProd_measurable_and_range`).** The product of the rough functions of
    a range of measurable cutoffs with values in `[0, 1]` is measurable with values in
    `[0, 1]`. -/
theorem roughRangeProd_measurable_and_range {Ω : Type*} [MeasurableSpace Ω]
    (χ : ℕ → Ω → ℝ) (a b : ℕ)
    (hm : ∀ i, a ≤ i → i < b → Measurable (χ i))
    (hr : ∀ i, a ≤ i → i < b → ∀ ω, 0 ≤ χ i ω ∧ χ i ω ≤ 1) :
    Measurable (roughRangeProd χ a b) ∧
      ∀ ω, 0 ≤ roughRangeProd χ a b ω ∧ roughRangeProd χ a b ω ≤ 1 := by
  refine ⟨?_, fun ω ↦ ?_⟩
  · have hfun : roughRangeProd χ a b = fun ω ↦ ∏ i ∈ Finset.Ico a b, (1 - χ i ω) := rfl
    rw [hfun]
    exact Finset.measurable_prod _ fun i hi ↦
      measurable_const.sub (hm i (Finset.mem_Ico.mp hi).1 (Finset.mem_Ico.mp hi).2)
  · unfold roughRangeProd
    refine ⟨Finset.prod_nonneg fun i hi ↦ ?_, Finset.prod_le_one₀ (fun i hi ↦ ?_)
      (fun i hi ↦ ?_)⟩
    · linarith [(hr i (Finset.mem_Ico.mp hi).1 (Finset.mem_Ico.mp hi).2 ω).2]
    · linarith [(hr i (Finset.mem_Ico.mp hi).1 (Finset.mem_Ico.mp hi).2 ω).2]
    · linarith [(hr i (Finset.mem_Ico.mp hi).1 (Finset.mem_Ico.mp hi).2 ω).1]

/-- **`TEC0` (`roughGroupWeight_nonneg`).** The number `p` is nonnegative. -/
theorem roughGroupWeight_nonneg {d : ℕ} (hd : 1 ≤ d) {g a β θ τ ε ε' T : ℝ}
    (hg : 0 ≤ g) (ha : 0 ≤ a) (hβ : 0 ≤ β) (hθ : 0 ≤ θ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    (hε' : 0 ≤ ε') (hT : 0 ≤ T) (δ_f δ_w : ℝ) {M : ℕ} (hM : 1 ≤ M) (nA nP nL : ℕ) :
    0 ≤ roughGroupWeight d g a β θ τ ε ε' T δ_f δ_w M nA nP nL := by
  unfold roughGroupWeight
  have h1 := one_le_flatCollarPeierlsBound_zero hd ha hβ hθ hτ hε hε' hT
    (min (β * δ_f) (a * (δ_w / 2 - 128 * δ_f))) hM nA nP nL
  exact mul_nonneg (mul_nonneg hg (by linarith)) (Real.exp_pos _).le

/-! ## Section 1 (`TEC1`). The pickup, the ball cutoff and the regions -/

/-- **`TEC1` (`readsTreeGaugeOn_centrePickup`).** A pickup of the centre block that is invariant
    under the block gauge reads the tree-gauge values of every region that holds the centre
    block. -/
theorem readsTreeGaugeOn_centrePickup
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (Λ : Finset (Site4D Nc))
    (hz₀ : z₀ ∈ Λ) (Ψ_in : (Link4D Nf → carrierRange L) → ℝ)
    (hΨ_loc : ∀ {U₁ U₂ : Link4D Nf → carrierRange L},
      (∀ e : Link4D Nf, fineBlock4D hNf e.1 = z₀ → U₁ e = U₂ e) → Ψ_in U₁ = Ψ_in U₂)
    (hΨ_inv : ∀ γ : Site4D Nf → G, coarseGaugeOf (Nc := Nc) γ = 1 →
      ∀ U : Link4D Nf → G,
        Ψ_in (fun e ↦ carrierOnto L (gaugeTransform4D γ U e)) =
          Ψ_in (fun e ↦ carrierOnto L (U e))) :
    ReadsTreeGaugeOn hNf Λ (fun U ↦ Ψ_in (fun e ↦ carrierOnto L (U e))) := by
  intro U₁ U₂ hagree
  have hrec : ∀ U : Link4D Nf → G, Ψ_in (fun e ↦ carrierOnto L (U e)) =
      Ψ_in (fun e ↦ carrierOnto L (extendTreeOne (treeGaugeFixedNonTree hNf U) e)) :=
    fun U ↦ by
      rw [← hΨ_inv _ (coarseGaugeOf_intraBlockTreeGauge hNf U) U,
        (treeGaugeFixedNonTree_props G hNf).2.2.2 U]
  change Ψ_in (fun e ↦ carrierOnto L (U₁ e)) = Ψ_in (fun e ↦ carrierOnto L (U₂ e))
  rw [hrec U₁, hrec U₂]
  refine hΨ_loc fun e he ↦ ?_
  show carrierOnto L (extendTreeOne (treeGaugeFixedNonTree hNf U₁) e) =
    carrierOnto L (extendTreeOne (treeGaugeFixedNonTree hNf U₂) e)
  by_cases hnt : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
  · have h1 : extendTreeOne (treeGaugeFixedNonTree hNf U₁) e =
        treeGaugeFixedNonTree hNf U₁ ⟨e, hnt⟩ :=
      extendTreeOne_nonTree (treeGaugeFixedNonTree hNf U₁) ⟨e, hnt⟩
    have h2 : extendTreeOne (treeGaugeFixedNonTree hNf U₂) e =
        treeGaugeFixedNonTree hNf U₂ ⟨e, hnt⟩ :=
      extendTreeOne_nonTree (treeGaugeFixedNonTree hNf U₂) ⟨e, hnt⟩
    have h3 : treeGaugeFixedNonTree hNf U₁ ⟨e, hnt⟩ = treeGaugeFixedNonTree hNf U₂ ⟨e, hnt⟩ :=
      hagree ⟨e, hnt⟩ (by rw [he]; exact hz₀)
    rw [h1, h2, h3]
  · rw [extendTreeOne_tree _ hnt, extendTreeOne_tree _ hnt]

/-- **`TEC1` (`readsTreeGaugeOn_cleanBallGroupCutoff4D`).** The ball group's cutoff reads the
    tree-gauge values of every region that holds the ball and its 2-block buffer. -/
theorem readsTreeGaugeOn_cleanBallGroupCutoff4D
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (n : ℕ) (Vc : Link4D Nc → G)
    (r_sf r_plaq r_align : ℝ) (Λ : Finset (Site4D Nc))
    (hB : concentricBlockAnnulus4D z₀ 0 (n + 1) ⊆ Λ)
    (hbuf : regTwoBlockBuffer4D Nc (concentricBlockAnnulus4D z₀ 0 (n + 1)) ⊆ Λ) :
    ReadsTreeGaugeOn hNf Λ (cleanBallGroupCutoff4D L hNf z₀ n Vc r_sf r_plaq r_align) := by
  intro U₁ U₂ hagree
  let B₀ := concentricBlockAnnulus4D z₀ 0 (n + 1)
  let W_bg : NonTreeIn4D Nc Nf hNf B₀ → G := fun u ↦ canonicalCoarseBg hNf Vc u.1
  have hmem : U₁ ∈ regNonTreeChartEvent4D L hNf B₀ W_bg r_sf ↔
      U₂ ∈ regNonTreeChartEvent4D L hNf B₀ W_bg r_sf := by
    unfold regNonTreeChartEvent4D
    refine forall_congr' fun w ↦ ?_
    rw [hagree w.1 (hB w.2)]
  have hi : (regNonTreeChartEvent4D L hNf B₀ W_bg r_sf).indicator (fun _ ↦ (1 : ℝ)) U₁ =
      (regNonTreeChartEvent4D L hNf B₀ W_bg r_sf).indicator (fun _ ↦ (1 : ℝ)) U₂ := by
    by_cases h1 : U₁ ∈ regNonTreeChartEvent4D L hNf B₀ W_bg r_sf
    · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (hmem.mp h1)]
    · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem (fun h2 ↦ h1 (hmem.mpr h2))]
  have hlift : regBufferCleanLift4D L hNf B₀ W_bg Vc r_plaq r_align U₁ =
      regBufferCleanLift4D L hNf B₀ W_bg Vc r_plaq r_align U₂ := by
    unfold regBufferCleanLift4D
    congr 1
    funext u
    exact hagree u.1 (hbuf u.2)
  have hval : ∀ U : Link4D Nf → G,
      cleanBallGroupCutoff4D L hNf z₀ n Vc r_sf r_plaq r_align U =
        (regNonTreeChartEvent4D L hNf B₀ W_bg r_sf).indicator (fun _ ↦ (1 : ℝ)) U *
          regBufferCleanLift4D L hNf B₀ W_bg Vc r_plaq r_align U := fun _ ↦ rfl
  rw [hval U₁, hval U₂, hi, hlift]

/-- The ball lies in the first nested region. -/
theorem ball_subset_nestedRegion_one {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (z₀ : Site4D Nc) (n : ℕ) (idx : ℕ → ℕ) :
    concentricBlockAnnulus4D z₀ 0 (n + 1) ⊆ nestedBallAnnulusBlockRegion4D z₀ n idx 1 :=
  fun z hz ↦ by
    have hd := (Finset.mem_filter.mp hz).2.2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, by omega⟩

/-- The 2-block buffer of the ball lies in the first nested region. -/
theorem ballBuffer_subset_nestedRegion_one {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (z₀ : Site4D Nc) (n : ℕ) (idx : ℕ → ℕ) :
    regTwoBlockBuffer4D Nc (concentricBlockAnnulus4D z₀ 0 (n + 1)) ⊆
      nestedBallAnnulusBlockRegion4D z₀ n idx 1 :=
  fun z hz ↦ by
    obtain ⟨hcol2, _⟩ := Finset.mem_sdiff.mp hz
    obtain ⟨_, w, hw, hzw⟩ := Finset.mem_filter.mp hcol2
    have hd := (Finset.mem_filter.mp hw).2.2
    have hwz : siteInfDist w z ≤ 2 := by rwa [siteInfDist_symm]
    have htri := siteInfDist_triangle z₀ w z
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, by omega⟩

/-- The 3-collar of the ball lies in every nested region of index `M' + 2` with
    `idx M' ≥ 1`. -/
theorem regCollar3_ball_subset_nestedRegion {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (z₀ : Site4D Nc) (n : ℕ) {idx : ℕ → ℕ} (M' : ℕ) (hM' : 1 ≤ idx M') :
    regCollarBlocks Nc 3 (concentricBlockAnnulus4D z₀ 0 (n + 1)) ⊆
      nestedBallAnnulusBlockRegion4D z₀ n idx (M' + 2) :=
  fun w hw ↦ by
    obtain ⟨_, z, hz, hwz⟩ := Finset.mem_filter.mp hw
    have hd := (Finset.mem_filter.mp hz).2.2
    have hzw : siteInfDist z w ≤ 3 := by rwa [siteInfDist_symm]
    have htri := siteInfDist_triangle z₀ z w
    have hm := Nat.mul_le_mul_right (n + 9) hM'
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, by omega⟩

/-- The 3-collar of the stride group `q` lies in every nested region of index `M' + 2` with
    `q + 1 ≤ idx M'`. -/
theorem regCollar3_strideGroup_subset_nestedRegion {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (z₀ : Site4D Nc) (n : ℕ) {idx : ℕ → ℕ} (q M' : ℕ) (hq : q + 1 ≤ idx M') :
    regCollarBlocks Nc 3 (strideShellGroup4D z₀ n q) ⊆
      nestedBallAnnulusBlockRegion4D z₀ n idx (M' + 2) :=
  fun w hw ↦ by
    have h := strideShellGroup4D_collar3_lt_next_hole z₀ n q hw
    have hm := Nat.mul_le_mul_right (n + 9) hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, by omega⟩

/-! ## Section 2 (`TEC2`). The closed form at two exteriors with flat rings -/

/-- **`TEC2` (`nestedBallAnnulus_oneRung_twoExteriors_closedForm`).** THE CLOSED FORM AT TWO
    EXTERIORS: at a coarse field with small plaquettes on the 1-collar of the region of index
    `M' + 2` and two fine configurations whose 2-rings outside the region are flat, the
    one-rung conditional means of a centre pickup over the region differ by at most
    `2 ε₁ + 4 BΨ (4 e^(δ_max) (e^(δ_max) - 1) + θ^(K + 1))`, `θ = (1 + 2 e^(δ_max)) p`. -/
theorem nestedBallAnnulus_oneRung_twoExteriors_closedForm
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      r_0 ≤ 1 / 100 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (n : ℕ) {idx : ℕ → ℕ}
        (_h0 : 1 ≤ idx 0) (_hinc : ∀ j : ℕ, idx j < idx (j + 1))
        (K M' : ℕ) (_hKM : K ≤ M')
        {a_ker β r_sf r_plaq r_align BΨ L_G δ_f δ_w δ_max g ε θ₁ τ₁ ε' T : ℝ} {Mg : ℕ}
        (Vc : Link4D Nc → G)
        (Ψ_in : (Link4D Nf → carrierRange L) → ℝ)
        (U₁ U₂ : Link4D Nf → G),
        0 < a_ker →
        a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2) →
        0 ≤ β → 0 < r_sf → 0 ≤ r_plaq → 0 ≤ r_align →
        Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_0 →
        2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf + r_plaq + r_align ≤
          sharpNonTreeCoercivityConst a_ker / (10 ^ 12 * (L.repDim : ℝ)) →
        2 * r_align + 15 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤
          cleanCollarPathRadius L →
        Continuous Ψ_in →
        0 ≤ L_G →
        (∀ U_H : Link4D Nf → carrierRange L, |Ψ_in U_H| ≤ BΨ) →
        (∀ {V₁ V₂ : Link4D Nf → carrierRange L},
          (∀ e : Link4D Nf, fineBlock4D hNf e.1 = z₀ → V₁ e = V₂ e) →
          Ψ_in V₁ = Ψ_in V₂) →
        (∀ γ : Site4D Nf → G, coarseGaugeOf (Nc := Nc) γ = 1 →
          ∀ U : Link4D Nf → G,
            Ψ_in (fun e ↦ carrierOnto L (gaugeTransform4D γ U e)) =
              Ψ_in (fun e ↦ carrierOnto L (U e))) →
        0 < δ_f → 0 < δ_w →
        Real.sqrt (6112 * δ_f + 8 * δ_w) <
          frobLogRadius (carrierRange L) (isClosed_carrierRange L) →
        2 * Real.sqrt (6112 * δ_f + 8 * δ_w) ≤ r_sf →
        7 * Real.sqrt (6112 * δ_f + 8 * δ_w) ≤ 2 * r_plaq →
        5 * Real.sqrt (6112 * δ_f + 8 * δ_w) ≤ r_align →
        256 * δ_f ≤ δ_w →
        0 < Mg → 4 * (L.repDim : ℝ) ^ 2 < ε * (Mg : ℝ) ^ 2 →
        0 < θ₁ → θ₁ * τ₁ = 1 → 0 ≤ ε' → 0 ≤ T →
        ((regCollarBlocks Nc 3 (concentricBlockAnnulus4D z₀ 0 (n + 1))).card : ℝ) ≤ g →
        (∀ i, i < K →
          ((regCollarBlocks Nc 3 (strideShellGroup4D z₀ n (idx i))).card : ℝ) ≤ g) →
        let Θ := nestedBallAnnulusBlockRegion4D z₀ n idx (M' + 2)
        let B₀ := concentricBlockAnnulus4D z₀ 0 (n + 1)
        let W_bg₀ : NonTreeIn4D Nc Nf hNf B₀ → G := fun u ↦ canonicalCoarseBg hNf Vc u.1
        let D₀ := annulusShellDim4D L hNf z₀ 0 (n + 1)
        let κ := kappaStapledChart L a_ker β
        let ℓ_c := annulusCleanCrossConst L (a_ker * β) β
        let lam₀ := (72 * Real.sqrt (L.repDim : ℝ) * β +
          480 * Real.sqrt (L.repDim : ℝ) * (a_ker * β)) * Real.sqrt (D₀ 0 : ℝ)
        let ε₁ := L_G * chainSlopeConst κ ℓ_c lam₀ n / κ
        let δ_seq : ℕ → ℝ := fun k ↦
          let r_k := idx k * (n + 9)
          let D_k := annulusShellDim4D L hNf z₀ r_k (n + 1)
          let lam_k := (72 * Real.sqrt (L.repDim : ℝ) * β +
            480 * Real.sqrt (L.repDim : ℝ) * (a_ker * β)) * Real.sqrt (D_k 0 : ℝ)
          2 * (chainSlopeConst κ ℓ_c lam_k n * (Real.sqrt (D_k (n + 1) : ℝ) * (2 * r_sf)))
        let Φ : (Link4D Nf → G) → ℝ := fun U' ↦ Ψ_in (fun e ↦ carrierOnto L (U' e))
        let p := roughGroupWeight L.repDim g (a_ker * β) β θ₁ τ₁ ε ε' T δ_f δ_w Mg
          (regActiveCoarseLinks Nc Θ).card (regCollarPlaquettes hNf Θ).card
          (Fintype.card (Subtype (regNonTreeLinkSet hNf Θ)))
        (∀ y y' : Fin (D₀ (n + 1)) → ℝ, (∀ j, y j ∈ Set.Icc (-r_sf) r_sf) →
          (∀ j, y' j ∈ Set.Icc (-r_sf) r_sf) →
          |Ψ_in (blockFibreGroupField L Nc Nf
                (nonTreeBgToGroupField L (patchNonTree hNf B₀ W_bg₀ (fun _ ↦ 1)))
                (embedSingleShellVec L hNf z₀ 0 (n + 1) (n + 1) y)) -
              Ψ_in (blockFibreGroupField L Nc Nf
                (nonTreeBgToGroupField L (patchNonTree hNf B₀ W_bg₀ (fun _ ↦ 1)))
                (embedSingleShellVec L hNf z₀ 0 (n + 1) (n + 1) y'))| ≤
            L_G * Real.sqrt (∑ j : Fin (D₀ (n + 1)), (y j - y' j) ^ 2)) →
        0 ≤ δ_max →
        (∀ k, k < K → δ_seq k ≤ δ_max) →
        (1 + 2 * Real.exp δ_max) * p ≤ 1 / 2 →
        (∀ pl ∈ regCollarPlaquettes hNf Θ,
          (L.repDim : ℝ) - charPlaq G L.carrier.rep
            (plaquetteHolonomy4D Vc (fineBlock4D hNf pl.1, pl.2)) ≤ T) →
        (∀ w : NonTreeLink4D Nc Nf, fineBlock4D hNf w.1.1 ∈ regCollarBlocks Nc 2 Θ →
          fineBlock4D hNf w.1.1 ∉ Θ →
          pairDeficit L.carrier.rep (canonicalCoarseBg hNf Vc w)
            (treeGaugeFixedNonTree hNf U₁ w) ≤ ε') →
        (∀ w : NonTreeLink4D Nc Nf, fineBlock4D hNf w.1.1 ∈ regCollarBlocks Nc 2 Θ →
          fineBlock4D hNf w.1.1 ∉ Θ →
          pairDeficit L.carrier.rep (canonicalCoarseBg hNf Vc w)
            (treeGaugeFixedNonTree hNf U₂ w) ≤ ε') →
        |stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
              (nestedBallAnnulusLinkSlice4D hNf z₀ n idx (M' + 2)) Φ Vc U₁ -
            stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
              (nestedBallAnnulusLinkSlice4D hNf z₀ n idx (M' + 2)) Φ Vc U₂| ≤
          2 * ε₁ + 4 * BΨ * (4 * Real.exp δ_max * (Real.exp δ_max - 1) +
            ((1 + 2 * Real.exp δ_max) * p) ^ (K + 1)) := by
  obtain ⟨r_1, hr1_pos, hr1_lt, hr1_100, hball_thm⟩ :=
    concentricBlockBall_buffered_stepSetCondExpect_centred_allVc L
  obtain ⟨r_2, hr2_pos, _, _, hann_thm⟩ := strideAnnulusGroup_stepSetCondExpect_two_sided L
  refine ⟨min r_1 r_2, lt_min hr1_pos hr2_pos, (min_le_left _ _).trans_lt hr1_lt,
    (min_le_left _ _).trans hr1_100, ?_⟩
  intro Nc Nf _ _ hNf z₀ n idx h0 hinc K M' hKM
    a_ker β r_sf r_plaq r_align BΨ L_G δ_f δ_w δ_max g ε θ₁ τ₁ ε' T Mg Vc Ψ_in U₁ U₂
    ha_pos ha_max hβ hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap
    hΨ_c hLG hΨ_bd hΨ_loc hΨ_inv
    hδf hδw hdel hrsf_b hrplaq_b hralign_b hgap hMg hMε hθ₁ hθτ₁ hε' hT hg₀ hg
    Θ B₀ W_bg₀ D₀ κ ℓ_c lam₀ ε₁ δ_seq Φ p hΨ_lip hδ_max hδ_le hθ_half hV hflat₁ hflat₂
  have hrm1 : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_1 :=
    hrm_le.trans (min_le_left _ _)
  have hrm2 : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_2 :=
    hrm_le.trans (min_le_right _ _)
  have hr_lt_chart : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L) :=
    lt_of_le_of_lt hrm1 hr1_lt
  have hs_c : Continuous L.carrier.wilsonPlaq := L.carrier.continuous_wilsonPlaq
  have hB0 : 0 ≤ BΨ := (abs_nonneg _).trans (hΨ_bd (fun _ ↦ 1))
  have hak : 0 ≤ a_ker * β := mul_nonneg ha_pos.le hβ
  let S_seq := nestedBallAnnulusLinkSlice4D hNf z₀ n idx
  have hmono_seq := nestedBallAnnulusLinkSlice4D_mono hNf z₀ n h0 hinc
  -- The regions grow with the index, on the blocks of non-tree links.
  have hreg : ∀ {m m' : ℕ}, m ≤ m' → ∀ w : NonTreeLink4D Nc Nf,
      fineBlock4D hNf w.1.1 ∈ nestedBallAnnulusBlockRegion4D z₀ n idx m →
      fineBlock4D hNf w.1.1 ∈ nestedBallAnnulusBlockRegion4D z₀ n idx m' :=
    fun {m m'} hmm' w hw ↦ (nested_of_step S_seq hmono_seq hmm' w.1 ⟨w.2, hw⟩).2
  -- The family of the tower: the slices cut by the slice `M' + 2`.
  let S' : ℕ → Link4D Nf → Prop := fun m e ↦ S_seq m e ∧ S_seq (M' + 2) e
  let hdecS' : ∀ m, DecidablePred (S' m) := fun _ _ ↦ instDecidableAnd
  have hS'_mono : ∀ (m : ℕ) (e : Link4D Nf), S' m e → S' (m + 1) e :=
    fun m e h ↦ ⟨hmono_seq m e h.1, h.2⟩
  have hS'_top : ∀ (m : ℕ) (e : Link4D Nf), S' m e → S_seq (M' + 2) e := fun _ _ h ↦ h.2
  have hS'_of : ∀ {m : ℕ}, m ≤ M' + 2 → ∀ e : Link4D Nf, S_seq m e → S' m e :=
    fun {m} hm e h ↦ ⟨h, nested_of_step S_seq hmono_seq hm e h⟩
  let T := stepSetClassTower G hs_c (a_ker * β) β Vc S' hS'_mono (S_seq (M' + 2)) hS'_top U₂
  have hTE : ∀ (f : (Link4D Nf → G) → ℝ) (U : Link4D Nf → G), T.E (M' + 2) f U =
      stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
        (S_seq (M' + 2)) f Vc U := fun f U ↦
    stepSetCondExpect_congr_set G L.carrier.wilsonPlaq (a_ker * β) β (S' (M' + 2))
      (S_seq (M' + 2)) (fun e ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, h⟩⟩) f Vc U
  -- The pickup and the cutoffs.
  have hΦ_c : Continuous Φ :=
    hΨ_c.comp (continuous_pi fun e ↦ (continuous_carrierOnto L).comp (continuous_apply e))
  have hΦ_adm : T.Adm Φ := ⟨hΦ_c.measurable, BΨ, fun U' ↦ hΨ_bd _⟩
  let χ₀ := cleanBallGroupCutoff4D L hNf z₀ n Vc r_sf r_plaq r_align
  let χ : ℕ → (Link4D Nf → G) → ℝ := fun k ↦
    strideAnnulusGroupCutoff4D L hNf z₀ n (idx k) Vc r_sf r_plaq r_align
  obtain ⟨hχ₀_m, hχ₀_r⟩ := cleanBallGroupCutoff4D_measurable_and_range L hNf z₀ n Vc
    hrsf_pos hr_lt_chart r_plaq r_align
  have hχ_mr := fun k : ℕ ↦ strideAnnulusGroupCutoff4D_measurable_and_range L hNf z₀ n
    (idx k) Vc hrsf_pos hr_lt_chart r_plaq r_align
  have hχ₀_adm : T.Adm χ₀ :=
    ⟨hχ₀_m, 1, fun U' ↦ by rw [abs_of_nonneg (hχ₀_r U').1]; exact (hχ₀_r U').2⟩
  have hχ_adm : ∀ k : ℕ, T.Adm (χ k) := fun k ↦
    ⟨(hχ_mr k).1, 1, fun U' ↦ by
      rw [abs_of_nonneg ((hχ_mr k).2 U').1]
      exact ((hχ_mr k).2 U').2⟩
  -- What the functions read.
  have hz₀_mem : z₀ ∈ nestedBallAnnulusBlockRegion4D z₀ n idx 1 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ z₀, by rw [siteInfDist_self]; omega⟩
  have hΦ_reads : ReadsTreeGaugeOn hNf (nestedBallAnnulusBlockRegion4D z₀ n idx 1) Φ :=
    readsTreeGaugeOn_centrePickup L hNf z₀ _ hz₀_mem Ψ_in hΨ_loc hΨ_inv
  have hχ₀_reads : ReadsTreeGaugeOn hNf (nestedBallAnnulusBlockRegion4D z₀ n idx 1) χ₀ :=
    readsTreeGaugeOn_cleanBallGroupCutoff4D L hNf z₀ n Vc r_sf r_plaq r_align _
      (ball_subset_nestedRegion_one z₀ n idx) (ballBuffer_subset_nestedRegion_one z₀ n idx)
  have hχ_reads : ∀ k : ℕ,
      ReadsTreeGaugeOn hNf (nestedBallAnnulusBlockRegion4D z₀ n idx (k + 2)) (χ k) :=
    fun k V₁ V₂ h ↦ by
      have h0_inst := hann_thm hNf z₀ n h0 hinc k Vc (fun _ ↦ (0 : ℝ)) (S_seq (k + 2))
        ha_pos ha_max hβ hrsf_pos hrplaq hralign hrm2 hr_cap hcollar_cap
        measurable_const (BF := 0) (fun _ ↦ le_of_eq abs_zero) (fun _ ↦ le_rfl)
        (fun _ ↦ rfl) (fun _ h ↦ h)
      exact h0_inst.2.2.1 h
  -- The clean ball: the centred reduction of root 921 over the first member of the family.
  have hB₀_buf_sub : ∀ e : Link4D Nf,
      regNonTreeLinkSet hNf (B₀ ∪ regTwoBlockBuffer4D Nc B₀) e → S' 1 e := fun e he ↦ by
    have h1 : S_seq 1 e := ⟨he.1, by
      rcases Finset.mem_union.mp he.2 with hB | hbuf
      · exact ball_subset_nestedRegion_one z₀ n idx hB
      · exact ballBuffer_subset_nestedRegion_one z₀ n idx hbuf⟩
    exact hS'_of (by omega) e h1
  obtain ⟨hc₀_bd, hclean_1⟩ := hball_thm hNf z₀ n Vc Ψ_in (S' 1)
    ha_pos ha_max hβ hrsf_pos hrplaq hralign hrm1 hr_cap hcollar_cap
    hΨ_c hLG hΨ_bd hΨ_loc hΨ_inv hB₀_buf_sub hΨ_lip
  let c₀ := cleanBallRefCenter4D L hNf z₀ n a_ker β r_sf r_plaq r_align Ψ_in Vc
  -- The two nonnegative parts of the residual.
  have hdiff_bd : ∀ U' : Link4D Nf → G, |Φ U' - c₀| ≤ 2 * BΨ := fun U' ↦
    (abs_sub _ _).trans (by linarith [hΨ_bd (fun e ↦ carrierOnto L (U' e)), hc₀_bd])
  let Ψ_pos : (Link4D Nf → G) → ℝ := fun U' ↦ max (Φ U' - c₀) 0 * (1 - χ₀ U')
  let Ψ_neg : (Link4D Nf → G) → ℝ := fun U' ↦ max (-(Φ U' - c₀)) 0 * (1 - χ₀ U')
  have hpos_m : Measurable Ψ_pos :=
    ((hΦ_c.sub continuous_const).measurable.max measurable_const).mul
      (measurable_const.sub hχ₀_m)
  have hneg_m : Measurable Ψ_neg :=
    ((hΦ_c.sub continuous_const).neg.measurable.max measurable_const).mul
      (measurable_const.sub hχ₀_m)
  have hpos_bd : ∀ U' : Link4D Nf → G,
      0 ≤ Ψ_pos U' ∧ Ψ_pos U' ≤ 2 * BΨ * (1 - χ₀ U') := fun U' ↦ by
    have h1 : 0 ≤ 1 - χ₀ U' := by linarith [(hχ₀_r U').2]
    have h2 : 0 ≤ max (Φ U' - c₀) 0 := le_max_right _ _
    have h3 : max (Φ U' - c₀) 0 ≤ 2 * BΨ :=
      max_le ((le_abs_self _).trans (hdiff_bd U')) (by linarith)
    exact ⟨mul_nonneg h2 h1, mul_le_mul_of_nonneg_right h3 h1⟩
  have hneg_bd : ∀ U' : Link4D Nf → G,
      0 ≤ Ψ_neg U' ∧ Ψ_neg U' ≤ 2 * BΨ * (1 - χ₀ U') := fun U' ↦ by
    have h1 : 0 ≤ 1 - χ₀ U' := by linarith [(hχ₀_r U').2]
    have h2 : 0 ≤ max (-(Φ U' - c₀)) 0 := le_max_right _ _
    have h3 : max (-(Φ U' - c₀)) 0 ≤ 2 * BΨ :=
      max_le ((neg_le_abs _).trans (hdiff_bd U')) (by linarith)
    exact ⟨mul_nonneg h2 h1, mul_le_mul_of_nonneg_right h3 h1⟩
  have hpos_le : ∀ U' : Link4D Nf → G, Ψ_pos U' ≤ 2 * BΨ := fun U' ↦
    (hpos_bd U').2.trans (by nlinarith [mul_nonneg hB0 (hχ₀_r U').1])
  have hneg_le : ∀ U' : Link4D Nf → G, Ψ_neg U' ≤ 2 * BΨ := fun U' ↦
    (hneg_bd U').2.trans (by nlinarith [mul_nonneg hB0 (hχ₀_r U').1])
  have hpos_a : T.Adm Ψ_pos :=
    ⟨hpos_m, 2 * BΨ, fun U' ↦ by rw [abs_of_nonneg (hpos_bd U').1]; exact hpos_le U'⟩
  have hneg_a : T.Adm Ψ_neg :=
    ⟨hneg_m, 2 * BΨ, fun U' ↦ by rw [abs_of_nonneg (hneg_bd U').1]; exact hneg_le U'⟩
  have hΨ_decomp : ∀ U' : Link4D Nf → G,
      (Φ U' - c₀) * (1 - χ₀ U') = Ψ_pos U' - Ψ_neg U' := fun U' ↦ by
    change (Φ U' - c₀) * (1 - χ₀ U') =
      max (Φ U' - c₀) 0 * (1 - χ₀ U') - max (-(Φ U' - c₀)) 0 * (1 - χ₀ U')
    rcases le_total 0 (Φ U' - c₀) with hnn | hnp
    · rw [max_eq_left hnn, max_eq_right (by linarith)]
      ring
    · rw [max_eq_right hnp, max_eq_left (by linarith)]
      ring
  have hpos_reads : ReadsTreeGaugeOn hNf (nestedBallAnnulusBlockRegion4D z₀ n idx 1) Ψ_pos :=
    fun V₁ V₂ h ↦ by
      have e1 : Φ V₁ = Φ V₂ := hΦ_reads V₁ V₂ h
      have e2 : χ₀ V₁ = χ₀ V₂ := hχ₀_reads V₁ V₂ h
      change max (Φ V₁ - c₀) 0 * (1 - χ₀ V₁) = max (Φ V₂ - c₀) 0 * (1 - χ₀ V₂)
      rw [e1, e2]
  have hneg_reads : ReadsTreeGaugeOn hNf (nestedBallAnnulusBlockRegion4D z₀ n idx 1) Ψ_neg :=
    fun V₁ V₂ h ↦ by
      have e1 : Φ V₁ = Φ V₂ := hΦ_reads V₁ V₂ h
      have e2 : χ₀ V₁ = χ₀ V₂ := hχ₀_reads V₁ V₂ h
      change max (-(Φ V₁ - c₀)) 0 * (1 - χ₀ V₁) = max (-(Φ V₂ - c₀)) 0 * (1 - χ₀ V₂)
      rw [e1, e2]
  -- The two-sided ratio of the ring group `j` over the member `2 + j` of the family.
  have hratio : ∀ (j : ℕ), j < K → ∀ (F : (Link4D Nf → G) → ℝ) (BF : ℝ), Measurable F →
      (∀ U' : Link4D Nf → G, |F U'| ≤ BF) → (∀ U' : Link4D Nf → G, 0 ≤ F U') →
      ReadsTreeGaugeOn hNf (nestedBallAnnulusBlockRegion4D z₀ n idx (j + 1)) F →
      ∃ μ ≥ 0, ∀ ω₀ : Link4D Nf → G,
        Real.exp (-δ_max) * μ * T.E (2 + j) (χ j) ω₀ ≤
            T.E (2 + j) (fun ω ↦ F ω * χ j ω) ω₀ ∧
          T.E (2 + j) (fun ω ↦ F ω * χ j ω) ω₀ ≤
            Real.exp δ_max * μ * T.E (2 + j) (χ j) ω₀ := by
    intro j hjK F BF hF_m hF_b hF_nn hF_reads
    have hsub : ∀ e : Link4D Nf,
        nestedBallAnnulusLinkSlice4D hNf z₀ n idx (j + 2) e → S' (2 + j) e := fun e he ↦ by
      have he' : S_seq (2 + j) e := by
        rw [Nat.add_comm]
        exact he
      exact hS'_of (by omega) e he'
    obtain ⟨_, _, _, _, μ, hμ_nn, hμ_bd⟩ := hann_thm hNf z₀ n h0 hinc j Vc F (S' (2 + j))
      ha_pos ha_max hβ hrsf_pos hrplaq hralign hrm2 hr_cap hcollar_cap
      hF_m hF_b hF_nn (fun h ↦ hF_reads _ _ h) hsub
    refine ⟨μ, hμ_nn, fun ω₀ ↦ ?_⟩
    have hE_nn : 0 ≤ T.E (2 + j) (χ j) ω₀ :=
      T.E_nonneg (2 + j) (hχ_adm j) (fun x ↦ ((hχ_mr j).2 x).1) ω₀
    exact twoSided_weaken (hδ_le j hjK) hμ_nn hE_nn (hμ_bd ω₀)
  have hrange_props : ∀ a j : ℕ,
      Measurable (roughRangeProd χ a j) ∧
        ∀ ω, 0 ≤ roughRangeProd χ a j ω ∧ roughRangeProd χ a j ω ≤ 1 := fun a j ↦
    roughRangeProd_measurable_and_range χ a j (fun i _ _ ↦ (hχ_mr i).1)
      (fun i _ _ ↦ (hχ_mr i).2)
  have hrange_reads : ∀ a j : ℕ,
      ReadsTreeGaugeOn hNf (nestedBallAnnulusBlockRegion4D z₀ n idx (j + 1))
        (roughRangeProd χ a j) := fun a j ↦
    readsTreeGaugeOn_roughRangeProd hNf χ a j fun i _ hij ↦
      (hχ_reads i).mono (fun w hw ↦ hreg (by omega) w hw)
  have hrat_prod : ∀ a j, a ≤ j → j < K →
      ∃ μ ≥ 0, ∀ ω₀,
        Real.exp (-δ_max) * μ * T.E (2 + j) (χ j) ω₀ ≤
            T.E (2 + j) (fun ω ↦ roughRangeProd χ a j ω * χ j ω) ω₀ ∧
          T.E (2 + j) (fun ω ↦ roughRangeProd χ a j ω * χ j ω) ω₀ ≤
            Real.exp δ_max * μ * T.E (2 + j) (χ j) ω₀ := fun a j _ hjK ↦
    hratio j hjK (roughRangeProd χ a j) 1 (hrange_props a j).1
      (fun U' ↦ by
        rw [abs_of_nonneg ((hrange_props a j).2 U').1]
        exact ((hrange_props a j).2 U').2)
      (fun U' ↦ ((hrange_props a j).2 U').1) (hrange_reads a j)
  have hrat_pos : ∀ k < K,
      ∃ μ ≥ 0, ∀ ω₀,
        Real.exp (-δ_max) * μ * T.E (2 + k) (χ k) ω₀ ≤
            T.E (2 + k) (fun ω ↦ (Ψ_pos ω * roughRangeProd χ 0 k ω) * χ k ω) ω₀ ∧
          T.E (2 + k) (fun ω ↦ (Ψ_pos ω * roughRangeProd χ 0 k ω) * χ k ω) ω₀ ≤
            Real.exp δ_max * μ * T.E (2 + k) (χ k) ω₀ := fun k hkK ↦
    hratio k hkK (fun ω ↦ Ψ_pos ω * roughRangeProd χ 0 k ω) (2 * BΨ)
      (hpos_m.mul (hrange_props 0 k).1)
      (fun U' ↦ by
        rw [abs_of_nonneg (mul_nonneg (hpos_bd U').1 ((hrange_props 0 k).2 U').1)]
        exact (mul_le_of_le_one_right (hpos_bd U').1 ((hrange_props 0 k).2 U').2).trans
          (hpos_le U'))
      (fun U' ↦ mul_nonneg (hpos_bd U').1 ((hrange_props 0 k).2 U').1)
      ((hpos_reads.mono (fun w hw ↦ hreg (by omega) w hw)).mul (hrange_reads 0 k))
  have hrat_neg : ∀ k < K,
      ∃ μ ≥ 0, ∀ ω₀,
        Real.exp (-δ_max) * μ * T.E (2 + k) (χ k) ω₀ ≤
            T.E (2 + k) (fun ω ↦ (Ψ_neg ω * roughRangeProd χ 0 k ω) * χ k ω) ω₀ ∧
          T.E (2 + k) (fun ω ↦ (Ψ_neg ω * roughRangeProd χ 0 k ω) * χ k ω) ω₀ ≤
            Real.exp δ_max * μ * T.E (2 + k) (χ k) ω₀ := fun k hkK ↦
    hratio k hkK (fun ω ↦ Ψ_neg ω * roughRangeProd χ 0 k ω) (2 * BΨ)
      (hneg_m.mul (hrange_props 0 k).1)
      (fun U' ↦ by
        rw [abs_of_nonneg (mul_nonneg (hneg_bd U').1 ((hrange_props 0 k).2 U').1)]
        exact (mul_le_of_le_one_right (hneg_bd U').1 ((hrange_props 0 k).2 U').2).trans
          (hneg_le U'))
      (fun U' ↦ mul_nonneg (hneg_bd U').1 ((hrange_props 0 k).2 U').1)
      ((hneg_reads.mono (fun w hw ↦ hreg (by omega) w hw)).mul (hrange_reads 0 k))
  -- The joint rough weights at the two exteriors (root 928).
  have hsm : StrictMono idx := strictMono_nat_of_lt_succ hinc
  have hidx_pos : ∀ i : ℕ, 1 ≤ idx i := fun i ↦ h0.trans (hsm.monotone (Nat.zero_le i))
  have hsub₀ : regCollarBlocks Nc 3 (concentricBlockAnnulus4D z₀ 0 (n + 1)) ⊆ Θ :=
    regCollar3_ball_subset_nestedRegion z₀ n M' (hidx_pos M')
  have hsubK : ∀ i, i < K → regCollarBlocks Nc 3 (strideShellGroup4D z₀ n (idx i)) ⊆ Θ :=
    fun i hi ↦ regCollar3_strideGroup_subset_nestedRegion z₀ n (idx i) M' (by
      have h1 := hinc i
      have h2 := hsm.monotone (show i + 1 ≤ M' by omega)
      omega)
  have hjrw_range : ∀ U : Link4D Nf → G,
      (∀ w : NonTreeLink4D Nc Nf, fineBlock4D hNf w.1.1 ∈ regCollarBlocks Nc 2 Θ →
        fineBlock4D hNf w.1.1 ∉ Θ →
        pairDeficit L.carrier.rep (canonicalCoarseBg hNf Vc w)
          (treeGaugeFixedNonTree hNf U w) ≤ ε') →
      ∀ a b, a ≤ b → b ≤ K →
        stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
          (S_seq (M' + 2)) (roughRangeProd χ a b) Vc U ≤ p ^ (b - a) :=
    fun U hflat a b hab hbK ↦
      strideGroups_roughRangeProd_stepSetCondExpect_le_pow L hNf hak hβ Θ z₀ n hsm.injective
        a b hab (fun i _ hib ↦ hsubK i (by omega)) (fun i _ hib ↦ hg i (by omega))
        hδf hδw hdel hrsf_b hrplaq_b hralign_b hrsf_pos hr_lt_chart hgap hMg hMε hθ₁ hθτ₁
        hε' hT Vc U hV hflat
  have hjrw_joint : ∀ U : Link4D Nf → G,
      (∀ w : NonTreeLink4D Nc Nf, fineBlock4D hNf w.1.1 ∈ regCollarBlocks Nc 2 Θ →
        fineBlock4D hNf w.1.1 ∉ Θ →
        pairDeficit L.carrier.rep (canonicalCoarseBg hNf Vc w)
          (treeGaugeFixedNonTree hNf U w) ≤ ε') →
      ∀ k, k ≤ K →
        stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
          (S_seq (M' + 2)) (fun ω ↦ (1 - χ₀ ω) * roughRangeProd χ 0 k ω) Vc U ≤
            p ^ (k + 1) :=
    fun U hflat k hkK ↦
      ballAndStrideGroups_jointRough_stepSetCondExpect_le_pow L hNf hak hβ Θ z₀ n
        hsm.injective k
        (fun i _ ↦ by
          have := hidx_pos i
          omega)
        hsub₀ (fun i hi ↦ hsubK i (by omega)) hg₀ (fun i hi ↦ hg i (by omega))
        hδf hδw hdel hrsf_b hrplaq_b hralign_b hrsf_pos hr_lt_chart hgap hMg hMε hθ₁ hθτ₁
        hε' hT Vc U hV hflat
  have hprod_bd : ∀ a b, a ≤ b → b ≤ K →
      T.globalE (roughRangeProd χ a b) ≤ p ^ (b - a) ∧
        T.E (M' + 2) (roughRangeProd χ a b) U₁ ≤ p ^ (b - a) := fun a b hab hbK ↦ by
    refine ⟨hjrw_range U₂ hflat₂ a b hab hbK, ?_⟩
    rw [hTE (roughRangeProd χ a b) U₁]
    exact hjrw_range U₁ hflat₁ a b hab hbK
  have hjoint0_bd : ∀ k ≤ K,
      T.globalE (fun ω ↦ (1 - χ₀ ω) * roughRangeProd χ 0 k ω) ≤ p ^ (k + 1) ∧
        T.E (M' + 2) (fun ω ↦ (1 - χ₀ ω) * roughRangeProd χ 0 k ω) U₁ ≤ p ^ (k + 1) :=
    fun k hkK ↦ by
      refine ⟨hjrw_joint U₂ hflat₂ k hkK, ?_⟩
      rw [hTE (fun ω ↦ (1 - χ₀ ω) * roughRangeProd χ 0 k ω) U₁]
      exact hjrw_joint U₁ hflat₁ k hkK
  -- The number `p` is nonnegative.
  have hp_nn : 0 ≤ p := by
    have hε_nn : 0 ≤ ε := by
      by_contra hneg
      have hε0 : ε ≤ 0 := (not_le.mp hneg).le
      have h1 : ε * (Mg : ℝ) ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hε0 (sq_nonneg _)
      have h2 : (0 : ℝ) ≤ 4 * (L.repDim : ℝ) ^ 2 := by positivity
      linarith
    exact roughGroupWeight_nonneg (le_trans (by norm_num) L.hrepDim)
      (le_trans (Nat.cast_nonneg _) hg₀) hak hβ hθ₁.le (tau_pos_of_mul_eq_one hθ₁ hθτ₁).le
      hε_nn hε' hT δ_f δ_w hMg _ _ _
  -- The closed form of root 922 on the tower.
  have hcf := closedForm_signed_centred_contraction_on_class T 2 K (M' + 2) (by omega)
    (by omega) hB0 hδ_max hp_nn hθ_half hΦ_adm hχ₀_adm hpos_a hneg_a (fun k _ ↦ hχ_adm k)
    (fun ω ↦ hΨ_bd _) hc₀_bd hχ₀_r (fun k _ ↦ (hχ_mr k).2)
    hclean_1 hΨ_decomp hpos_bd hneg_bd hrat_prod hrat_pos hrat_neg U₁ hprod_bd hjoint0_bd
  have hfin : |T.E (M' + 2) Φ U₁ - T.globalE Φ| ≤
      2 * ε₁ + 4 * BΨ * (4 * Real.exp δ_max * (Real.exp δ_max - 1) +
        ((1 + 2 * Real.exp δ_max) * p) ^ (K + 1)) := hcf
  rw [hTE Φ U₁] at hfin
  exact hfin

end

end Aperanton.OneRungTwoExteriorsClosedFormAtFlatRing4D
