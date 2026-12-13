/-
  Aperanton.ConcentricBallLipschitzPickupTwoExteriorsMeanResponse4D
  The additive form of the shell rule for a Lipschitz pickup of the centre block, at two clean
  exteriors of a ball of blocks, with a constant that does not grow with the coupling: the mean
  response of root 865 along the straight path of root 881, welded on the lattice ball with the
  constants of root 897.
-/
import Aperanton.ConcentricAnnulusCleanCollarCrossLipschitzAndCondFluctWeld4D

/-!
# A Lipschitz pickup of the centre block at two clean exteriors: the additive shell rule

Root 897's shell rule on a ball of `n + 2` shells of blocks is stated for a bounded pickup
(`2 BG (exp(2 Ω_n) - 1)`) and for a nonnegative pickup (the factor `exp(2 Ω_n)`), with
`Ω_n = chainSlopeConst κ ℓ lam n * (sqrt(D(n+1)) * 2 r_sf)`. At the tied sharpness the three
numbers `κ`, `ℓ`, `lam` are each proportional to `β`, so `Ω_n` is proportional to `β`.

WHAT THE MODULE PROVES.

* `LPM0` (`boxProbExpect_lipschitz_pickup_behind_chain`,
  `boxProbExpect_flatLayered_lipschitz_pickup_two_exteriors_of_full_flat`). ON A CHAIN OF
  LAYERS. If the flat density of all the layers with the inner potential `J` is midpoint
  convex with the modulus `κ` at the two exterior potentials `B₀`, `B₁`, the layers have the
  cross constant `ℓ`, and `B₁ - B₀` is `lam`-Lipschitz, then for every `L_G`-Lipschitz
  continuous `G` of the innermost layer

      |E₁[G] - E₀[G]| ≤ L_G * chainSlopeConst κ ℓ lam N / κ = L_G ℓ lam sqrt(q^N) / κ².

  (Root 881: the innermost layer's potential along the straight path has the cross constant
  `chainSlopeConst κ ℓ lam N`. Root 865: the mean of a Lipschitz function under a family of
  densities of modulus `κ` with that cross constant moves by `L_G` times it over `κ`.)
* `LPM1` (`concentricBlockBall_boxProbExpect_lipschitzPickup_twoExteriors_le`). ON THE LATTICE.
  Under the hypotheses of root 897's shell rule (the ball of `n + 2` shells, two exteriors with
  small collar plaquettes and aligned active coarse links), for every continuous `G_in` of the
  centre block's chart coordinates that is `L_G`-Lipschitz on the box:

      |boxMean(G_in; W₁) - boxMean(G_in; W₀)| ≤ L_G * chainSlopeConst κ ℓ_c lam n / κ,

  the box means of root 852's regional chart density.
* `LPM2` (`chainSlopeConst_div_kappa_le_betaFree`). THE CONSTANT DOES NOT GROW WITH `β`: for
  `a_ker > 0`, `β > 0`, with `κ`, `ℓ_c`, `lam` the numbers of root 897 at a first-shell
  dimension `D₀`:

      chainSlopeConst κ ℓ_c lam n / κ ≤
        (C_ℓ C_lam / C_κ²) sqrt(D₀) sqrt(annulusCleanContractionRatio L a_ker ^ n),

  `C_ℓ = 54 sqrt d + 18 cleanStapledKerCrossConst L a_ker`, `C_lam = 72 sqrt d + 480 sqrt d a_ker`,
  `C_κ = sharpNonTreeCoercivityConst a_ker / 8`.

THE DOMAIN OF THE THEOREMS. `LPM0`: continuous densities on boxes `[a, b]^D`, `a < b`, every
number of layers and sequence of dimensions, `κ > 0`, `ℓ, lam, L_G ≥ 0`. `LPM1`: every compact
connected simple Lie group on its matrix carrier, every doubled 4D torus `Nf = 2 Nc`, every
centre block and number `n` of shells, `a_ker ∈ (0, 1 / (10^17 d^2)]`, `β ≥ 0`, the smallness
conditions of root 897, two exteriors with the collar conditions, every continuous `G_in` that
is `L_G`-Lipschitz on the box of the centre block. `LPM2`: `a_ker > 0`, `β > 0`, every `D₀`.
The statement compares the box means (the means on the chart event); the part of the regional
law off the chart event is not in it.
-/

set_option autoImplicit false

namespace Aperanton.ConcentricBallLipschitzPickupTwoExteriorsMeanResponse4D

open Filter Set Topology MeasureTheory Finset Matrix
open scoped BigOperators Matrix.Norms.Frobenius
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.LieExpHaarJacobian4D
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.AllSUNConvexCubeEvenBrascampLiebMGF4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4D
open Aperanton.CurvedWilsonMidpointConvexityAndPyrTailDischarge4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
open Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.MarginalFreeEnergySandwichAndMixedDifferenceBound4D
open Aperanton.LayerSchurModulusAndExteriorFadingRate4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.VaryingLayerSchurModulusAndFlatBoxExteriorFading4D
open Aperanton.LayerChainConditionalMeanVarianceDecay4D
open Aperanton.LayerChainConditionalMeanGlobalSlope4D
open Aperanton.LayerChainLinearPathCouplingAndBoundedPickup4D
open Aperanton.FlatBoxJointConvexityLayerChainAndTwoExteriorPickup4D
open Aperanton.LayerChainNonnegativePickupRatioTwoExteriors4D
open Aperanton.ConcentricAnnulusMarkovShellDecompositionAndCrossLipschitz4D
open Aperanton.StapledKernelCrossLipschitzAndTopLevelCondFluctFading4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.ConcentricAnnulusCleanCollarCrossLipschitzAndCondFluctWeld4D

noncomputable section

/-! ## Section 0 (`LPM0`). A Lipschitz pickup behind a chain of layers -/

/-- **`LPM0` (`boxProbExpect_lipschitz_pickup_behind_chain`).** THE MEAN OF A LIPSCHITZ
    FUNCTION OF THE INNERMOST LAYER BETWEEN THE TWO ENDS OF THE STRAIGHT PATH: at most
    `L_G * chainSlopeConst κ ℓ lam N / κ`. -/
theorem boxProbExpect_lipschitz_pickup_behind_chain {D : ℕ → ℕ} {a b κ ℓ lam Bh L_G : ℝ}
    (hlt : a < b) (hκ : 0 < κ) (hℓ : 0 ≤ ℓ) (hlam : 0 ≤ lam) (hLG : 0 ≤ L_G)
    {A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ}
    {B₀ h : (Fin (D 0) → ℝ) → ℝ} (hB₀ : Continuous B₀) (hh : Continuous h)
    (hhb : ∀ x : Fin (D 0) → ℝ, (∀ i, x i ∈ Set.Icc a b) → |h x| ≤ Bh)
    (hh_lip : ∀ x y : Fin (D 0) → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |h x - h y| ≤ lam * Real.sqrt (∑ i : Fin (D 0), (x i - y i) ^ 2))
    (N : ℕ)
    (hAc : ∀ k < N + 1, Continuous fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
      A k p.1 p.2)
    (hX : ∀ k < N + 1, ∀ y y' : Fin (D (k + 1)) → ℝ, (∀ j, y j ∈ Set.Icc a b) →
      (∀ j, y' j ∈ Set.Icc a b) →
      ∀ x x' : Fin (D k) → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      |(A k y' x - A k y x) - (A k y' x' - A k y x')| ≤
        ℓ * Real.sqrt (∑ j : Fin (D (k + 1)), (y' j - y j) ^ 2) *
          Real.sqrt (∑ i : Fin (D k), (x i - x' i) ^ 2))
    (hCC : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ y : Fin (D (N + 1)) → ℝ, (∀ j, y j ∈ Set.Icc a b) →
      ChainConvex D a b κ A (linPath B₀ h) s N (fun x ↦ A N y x))
    {J G : (Fin (D (N + 1)) → ℝ) → ℝ} (hJ : Continuous J) (hG : Continuous G)
    (hJconv : ∀ s ∈ Set.Icc (0 : ℝ) 1, MidConvexOn (D (N + 1)) a b
      (fun y ↦ J y + layeredExteriorV D a b A (linPath B₀ h) (N + 1) s y) κ)
    (hG_lip : ∀ x y : Fin (D (N + 1)) → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |G x - G y| ≤ L_G * Real.sqrt (∑ i : Fin (D (N + 1)), (x i - y i) ^ 2)) :
    |boxProbExpect (D (N + 1)) a b
          (fun y ↦ J y + layeredExteriorV D a b A (linPath B₀ h) (N + 1) 1 y) G -
        boxProbExpect (D (N + 1)) a b
          (fun y ↦ J y + layeredExteriorV D a b A (linPath B₀ h) (N + 1) 0 y) G| ≤
      L_G * chainSlopeConst κ ℓ lam N / κ := by
  have hP := pathCrossLipOn_layeredExteriorV_linPath hlt hκ hℓ hlam hB₀ hh hhb hh_lip N hAc
    hX hCC
  have hLE : ∀ s : ℝ, Continuous (layeredExteriorV D a b A (linPath B₀ h) (N + 1) s) :=
    fun s ↦ continuous_layeredExteriorV (B := linPath B₀ h) (t := s) hlt
      (continuous_linPath hB₀ hh s) (N + 1) hAc
  have hWc : ∀ s ∈ Set.Icc (0 : ℝ) 1, Continuous
      (fun y ↦ J y + layeredExteriorV D a b A (linPath B₀ h) (N + 1) s y) :=
    fun s _ ↦ hJ.add (hLE s)
  have hcross : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ s' ∈ Set.Icc (0 : ℝ) 1,
      ∀ x y : Fin (D (N + 1)) → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |((J x + layeredExteriorV D a b A (linPath B₀ h) (N + 1) s' x) -
            (J x + layeredExteriorV D a b A (linPath B₀ h) (N + 1) s x)) -
          ((J y + layeredExteriorV D a b A (linPath B₀ h) (N + 1) s' y) -
            (J y + layeredExteriorV D a b A (linPath B₀ h) (N + 1) s y))| ≤
        chainSlopeConst κ ℓ lam N * |s' - s| *
          Real.sqrt (∑ i : Fin (D (N + 1)), (x i - y i) ^ 2) := by
    intro s hs s' hs' x y hx hy
    have h1 := hP s hs s' hs' x y hx hy
    have e : ((J x + layeredExteriorV D a b A (linPath B₀ h) (N + 1) s' x) -
            (J x + layeredExteriorV D a b A (linPath B₀ h) (N + 1) s x)) -
          ((J y + layeredExteriorV D a b A (linPath B₀ h) (N + 1) s' y) -
            (J y + layeredExteriorV D a b A (linPath B₀ h) (N + 1) s y)) =
        (layeredExteriorV D a b A (linPath B₀ h) (N + 1) s' x -
            layeredExteriorV D a b A (linPath B₀ h) (N + 1) s x) -
          (layeredExteriorV D a b A (linPath B₀ h) (N + 1) s' y -
            layeredExteriorV D a b A (linPath B₀ h) (N + 1) s y) := by ring
    rw [e]
    exact h1
  exact boxProbExpect_mean_response_le_of_family
    (W := fun s y ↦ J y + layeredExteriorV D a b A (linPath B₀ h) (N + 1) s y)
    hlt hκ hLG (chainSlopeConst_nonneg hκ hℓ hlam N) hWc hG
    (fun s hs x y hx hy ↦ hJconv s hs x y hx hy) hG_lip hcross

/-- **`LPM0` (`boxProbExpect_flatLayered_lipschitz_pickup_two_exteriors_of_full_flat`).** THE
    SAME FOR TWO EXTERIOR POTENTIALS ON ONE FLAT BOX, FROM THE JOINT MODULUS OF THE FLAT
    DENSITY WITH THE INNER POTENTIAL `J` AND THE CROSS CONSTANT. -/
theorem boxProbExpect_flatLayered_lipschitz_pickup_two_exteriors_of_full_flat {D : ℕ → ℕ}
    {a b κ ℓ lam L_G : ℝ} (hlt : a < b) (hκ : 0 < κ) (hℓ : 0 ≤ ℓ) (hlam : 0 ≤ lam)
    (hLG : 0 ≤ L_G)
    {A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ} (N : ℕ)
    (hAc : ∀ k < N + 1, Continuous fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
      A k p.1 p.2)
    (hX : ∀ k < N + 1, ∀ y y' : Fin (D (k + 1)) → ℝ, (∀ j, y j ∈ Set.Icc a b) →
      (∀ j, y' j ∈ Set.Icc a b) →
      ∀ x x' : Fin (D k) → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      |(A k y' x - A k y x) - (A k y' x' - A k y x')| ≤
        ℓ * Real.sqrt (∑ j : Fin (D (k + 1)), (y' j - y j) ^ 2) *
          Real.sqrt (∑ i : Fin (D k), (x i - x' i) ^ 2))
    {B₀ B₁ : (Fin (D 0) → ℝ) → ℝ} (hB₀c : Continuous B₀) (hB₁c : Continuous B₁)
    (hdiff : ∀ x y : Fin (D 0) → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |(B₁ x - B₀ x) - (B₁ y - B₀ y)| ≤
        lam * Real.sqrt (∑ i : Fin (D 0), (x i - y i) ^ 2))
    {J G : (Fin (D (N + 1)) → ℝ) → ℝ}
    (hfull0 : FlatChainConvex D a b κ A (fun _ ↦ B₀) 0 (N + 1) J)
    (hfull1 : FlatChainConvex D a b κ A (fun _ ↦ B₁) 0 (N + 1) J)
    (hJ : Continuous J) (hG : Continuous G)
    (hG_lip : ∀ x y : Fin (D (N + 1)) → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |G x - G y| ≤ L_G * Real.sqrt (∑ i : Fin (D (N + 1)), (x i - y i) ^ 2)) :
    |boxProbExpect (flatDim D (N + 1)) a b
          (fun z ↦ J (flatHead D (N + 1) z) +
            flatLayeredDensity D A (fun _ ↦ B₁) (N + 1) 0 z)
          (fun z ↦ G (flatHead D (N + 1) z)) -
        boxProbExpect (flatDim D (N + 1)) a b
          (fun z ↦ J (flatHead D (N + 1) z) +
            flatLayeredDensity D A (fun _ ↦ B₀) (N + 1) 0 z)
          (fun z ↦ G (flatHead D (N + 1) z))| ≤
      L_G * chainSlopeConst κ ℓ lam N / κ := by
  obtain ⟨h, hhdef⟩ : ∃ h : (Fin (D 0) → ℝ) → ℝ, h = fun x ↦ B₁ x - B₀ x := ⟨_, rfl⟩
  have hh : Continuous h := by
    rw [hhdef]
    exact hB₁c.sub hB₀c
  have hh_lip : ∀ x y : Fin (D 0) → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |h x - h y| ≤ lam * Real.sqrt (∑ i : Fin (D 0), (x i - y i) ^ 2) := by
    intro x y hx hy
    rw [hhdef]
    exact hdiff x y hx hy
  obtain ⟨Bh, hBh⟩ := (isCompact_univ_pi fun _ : Fin (D 0) ↦
    (isCompact_Icc : IsCompact (Set.Icc a b))).exists_bound_of_continuousOn hh.continuousOn
  have hhb : ∀ x : Fin (D 0) → ℝ, (∀ i, x i ∈ Set.Icc a b) → |h x| ≤ Bh := by
    intro x hx
    have h1 := hBh x (Set.mem_univ_pi.mpr hx)
    rwa [Real.norm_eq_abs] at h1
  have hB1 : linPath B₀ h 1 = (fun _ : ℝ ↦ B₁) 0 := by
    funext x
    rw [hhdef]
    change B₀ x + 1 * (B₁ x - B₀ x) = B₁ x
    ring
  have hB0 : linPath B₀ h 0 = (fun _ : ℝ ↦ B₀) 0 := by
    funext x
    change B₀ x + 0 * h x = B₀ x
    ring
  have e1 : ∀ n : ℕ, flatLayeredDensity D A (linPath B₀ h) n 1 =
      flatLayeredDensity D A (fun _ ↦ B₁) n 0 :=
    flatLayeredDensity_congr D A (B := linPath B₀ h) (B' := fun _ ↦ B₁) (t := 1) (t' := 0)
      hB1
  have e0 : ∀ n : ℕ, flatLayeredDensity D A (linPath B₀ h) n 0 =
      flatLayeredDensity D A (fun _ ↦ B₀) n 0 :=
    flatLayeredDensity_congr D A (B := linPath B₀ h) (B' := fun _ ↦ B₀) (t := 0) (t' := 0)
      hB0
  have hF0 : FlatChainConvex D a b κ A (linPath B₀ h) 0 (N + 1) J := by
    have h1 := hfull0
    unfold FlatChainConvex at h1 ⊢
    rw [e0 (N + 1)]
    exact h1
  have hF1 : FlatChainConvex D a b κ A (linPath B₀ h) 1 (N + 1) J := by
    have h1 := hfull1
    unfold FlatChainConvex at h1 ⊢
    rw [e1 (N + 1)]
    exact h1
  have hFs : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      FlatChainConvex D a b κ A (linPath B₀ h) s (N + 1) J :=
    fun s hs ↦ flatChainConvex_linPath_of_ends hF0 hF1 hs
  have hJconv : ∀ s ∈ Set.Icc (0 : ℝ) 1, MidConvexOn (D (N + 1)) a b
      (fun y ↦ J y + layeredExteriorV D a b A (linPath B₀ h) (N + 1) s y) κ :=
    fun s hs ↦ midConvexOn_of_flatChainConvex (B := linPath B₀ h) (t := s) hlt hκ.le
      (continuous_linPath hB₀c hh s) (N + 1) J hAc (hFs s hs)
  have hCC : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ y : Fin (D (N + 1)) → ℝ,
      (∀ j, y j ∈ Set.Icc a b) →
      ChainConvex D a b κ A (linPath B₀ h) s N (fun x ↦ A N y x) := by
    intro s hs y hy
    have hAy : Continuous fun x : Fin (D N) → ℝ ↦ A N y x :=
      (hAc N (Nat.lt_succ_self N)).comp ((continuous_const (y := y)).prodMk continuous_id)
    exact chainConvex_of_flatChainConvex (B := linPath B₀ h) (t := s) hlt hκ.le
      (continuous_linPath hB₀c hh s) N (fun x ↦ A N y x)
      (fun k hk ↦ hAc k (Nat.lt_succ_of_lt hk)) hAy
      (flatChainConvex_slice (hFs s hs) y hy)
  have hres : |boxProbExpect (flatDim D (N + 1)) a b
          (fun z ↦ J (flatHead D (N + 1) z) +
            flatLayeredDensity D A (linPath B₀ h) (N + 1) 1 z)
          (fun z ↦ G (flatHead D (N + 1) z)) -
        boxProbExpect (flatDim D (N + 1)) a b
          (fun z ↦ J (flatHead D (N + 1) z) +
            flatLayeredDensity D A (linPath B₀ h) (N + 1) 0 z)
          (fun z ↦ G (flatHead D (N + 1) z))| ≤
      L_G * chainSlopeConst κ ℓ lam N / κ := by
    rw [boxProbExpect_flatLayered_head_eq (B := linPath B₀ h) (t := 1) hlt
        (continuous_linPath hB₀c hh 1) (N + 1) hAc hJ hG,
      boxProbExpect_flatLayered_head_eq (B := linPath B₀ h) (t := 0) hlt
        (continuous_linPath hB₀c hh 0) (N + 1) hAc hJ hG]
    exact boxProbExpect_lipschitz_pickup_behind_chain hlt hκ hℓ hlam hLG hB₀c hh hhb hh_lip
      N hAc hX hCC hJ hG hJconv hG_lip
  rw [e1 (N + 1), e0 (N + 1)] at hres
  exact hres

/-! ## Section 1. The continuity of the components of the annulus (root 897's lemmas, restated) -/

private lemma continuous_finAppend_lpm {D₁ D₂ : ℕ} {X : Type*} [TopologicalSpace X]
    {f : X → Fin D₁ → ℝ} {g : X → Fin D₂ → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x : X ↦ Fin.append (f x) (g x)) := by
  refine continuous_pi fun j ↦ ?_
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective j
  cases s with
  | inl i =>
      have h : (fun x : X ↦ Fin.append (f x) (g x) (finSumFinEquiv (Sum.inl i))) =
          fun x ↦ f x i := funext fun x ↦ by simp
      rw [h]; exact (continuous_apply i).comp hf
  | inr i =>
      have h : (fun x : X ↦ Fin.append (f x) (g x) (finSumFinEquiv (Sum.inr i))) =
          fun x ↦ g x i := funext fun x ↦ by simp
      rw [h]; exact (continuous_apply i).comp hg

private lemma continuous_condStepHol_lpm
    {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {Nf : Fin 4 → ℕ} (y : Site4D Nf) (ν : Fin 4) (b : Bool) :
    Continuous fun U : Link4D Nf → H ↦ condStepHol U y ν b := by
  cases b
  · exact continuous_const
  · exact continuous_apply (y, ν)

private lemma continuous_fwdTransPath_lpm
    {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {Nf : Fin 4 → ℕ} (z : Site4D Nf) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    Continuous fun U : Link4D Nf → H ↦ fwdTransPath U z η σ := by
  unfold fwdTransPath
  exact (((continuous_condStepHol_lpm _ _ _).mul (continuous_condStepHol_lpm _ _ _)).mul
    (continuous_condStepHol_lpm _ _ _)).mul (continuous_condStepHol_lpm _ _ _)

private lemma continuous_stapledPathHolonomy_lpm
    {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {Nf Nc : Fin 4 → ℕ} (ℓ : Link4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    Continuous fun U : Link4D Nf → H ↦ stapledPathHolonomy U ℓ η σ := by
  unfold stapledPathHolonomy longTwoStep
  have hl : Continuous fun U : Link4D Nf → H ↦
      U (blockSite4D ℓ.1 η, ℓ.2) * U (shiftSite4D (blockSite4D ℓ.1 η) ℓ.2, ℓ.2) :=
    (continuous_apply (blockSite4D ℓ.1 η, ℓ.2)).mul
      (continuous_apply (shiftSite4D (blockSite4D ℓ.1 η) ℓ.2, ℓ.2))
  exact ((continuous_fwdTransPath_lpm _ η σ).mul hl).mul
    (continuous_fwdTransPath_lpm _ η σ).inv

private lemma annulusComponents_continuous_lpm
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in M : ℕ)
    (a β : ℝ)
    (W_bg_Λ : NonTreeIn4D Nc Nf hNf (concentricBlockAnnulus4D z₀ r_in M) → G)
    (W_out : NonTreeOut4D Nc Nf hNf (concentricBlockAnnulus4D z₀ r_in M) → G)
    (V : Link4D Nc → G)
    (hW_c : Continuous (regStapledChartNegLogDensity L hNf
      (concentricBlockAnnulus4D z₀ r_in M) a β W_bg_Λ W_out V)) :
    let D := annulusShellDim4D L hNf z₀ r_in M
    Continuous (annulusOuterPot L hNf z₀ r_in M a β W_bg_Λ W_out V) ∧
    Continuous (annulusInnerPot L hNf z₀ r_in M a β W_bg_Λ W_out V) ∧
    (∀ k < M, Continuous (fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
      annulusLayerCoupling L hNf z₀ r_in M a β W_bg_Λ V k p.1 p.2)) := by
  intro D
  let H := carrierRange L
  let hCl := isClosed_carrierRange L
  have hs_c : Continuous (matrixPlaq L) := continuous_matrixPlaq L
  have hgrp_vec_c : ∀ (V_bg : Link4D Nf → H),
      Continuous (blockFibreGroupField L Nc Nf V_bg) := fun V_bg ↦ by
    refine continuous_pi fun e ↦ ?_
    unfold blockFibreGroupField blockFibreEuclField extendTreeZero nonTreeVecToEucl
    by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · simp_rw [dite_eq_left he]
      exact continuous_const.mul ((continuous_expEucl H hCl).comp
        ((EuclideanSpace.equiv (Fin (blockFibreLieDim L)) ℝ).symm.continuous.comp
          (continuous_pi fun _ ↦ continuous_apply _)))
    · simp_rw [dite_eq_right he]; exact continuous_const
  have hker_link_c : ∀ (ℓ : Link4D Nc) (v₀ : H),
      Continuous (fun U : Link4D Nf → H ↦
        Real.log (stapledLinkKer H (matrixPlaq L) a U ℓ v₀)) := fun ℓ v₀ ↦ by
    have hact_c : Continuous (fun U : Link4D Nf → H ↦
        stapledLinkAct (matrixPlaq L) a U ℓ v₀) := by
      simp_rw [stapledLinkAct_def]
      exact continuous_const.mul (continuous_finsetSum _ fun η _ ↦
        continuous_finsetSum _ fun σ _ ↦
          hs_c.comp ((continuous_stapledPathHolonomy_lpm ℓ η σ).inv.mul continuous_const))
    have hnorm_c : Continuous (fun U : Link4D Nf → H ↦
        stapledLinkNorm H (matrixPlaq L) a U ℓ) :=
      continuous_stapledLinkNorm H Nf Nc hs_c a ℓ
    have hker_c : Continuous (fun U : Link4D Nf → H ↦
        stapledLinkKer H (matrixPlaq L) a U ℓ v₀) := by
      unfold stapledLinkKer
      exact (Real.continuous_exp.comp hact_c).div hnorm_c fun U ↦
        (stapledLinkNorm_pos H hs_c a U ℓ).ne'
    exact hker_c.log fun U ↦ (stapledLinkKer_pos H hs_c a U ℓ v₀).ne'
  -- 1. `Continuous annulusOuterPot`
  have hBout_c : Continuous (annulusOuterPot L hNf z₀ r_in M a β W_bg_Λ W_out V) := by
    unfold annulusOuterPot embedSingleShellVec
    set V_bg := nonTreeBgToGroupField L
      (patchNonTree hNf (concentricBlockAnnulus4D z₀ r_in M) W_bg_Λ W_out)
    have hU_c : Continuous (fun x₀ : Fin (D 0) → ℝ ↦
        blockFibreGroupField L Nc Nf V_bg
          (embedRegChartVec L hNf (annulusBlockShell4D z₀ r_in M 0) x₀)) :=
      (hgrp_vec_c V_bg).comp (embedRegChartVec_laws L hNf _).1
    refine (continuous_const.mul (continuous_finsetSum _ fun p _ ↦
      hs_c.comp ((continuous_plaquetteHolonomy4D H p).comp hU_c))).sub
      (continuous_finsetSum _ fun ℓ _ ↦ (hker_link_c ℓ _).comp hU_c)
  -- 2. For all `k`, `(y, x) ↦ A k y x - A k 0 x` is continuous (cancels `shellJacSum`!)
  let A_fn := annulusLayerCoupling L hNf z₀ r_in M a β W_bg_Λ V
  have hAdiff_c : ∀ k : ℕ,
      Continuous (fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
        A_fn k p.1 p.2 - A_fn k 0 p.2) := fun k ↦ by
    set V_bg₁ := nonTreeBgToGroupField L
      (patchNonTree hNf (concentricBlockAnnulus4D z₀ r_in M) W_bg_Λ (fun _ ↦ 1))
    have hcancel : (fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
          A_fn k p.1 p.2 - A_fn k 0 p.2) =
        fun p ↦
          ((-β * ∑ q ∈ Finset.univ.filter (fun q : Plaquette4D Nf ↦
                plaquetteMaxShellDist hNf z₀ q = r_in + (M - k)),
              matrixPlaq L (plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V_bg₁
                (embedTwoShellVec L hNf z₀ r_in M k p.1 p.2)) q)) -
            (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Link4D Nc ↦
                coarseLinkMaxShellDist z₀ ℓ = r_in + (M - k)),
              Real.log (stapledLinkKer H (matrixPlaq L) a
                (blockFibreGroupField L Nc Nf V_bg₁
                  (embedTwoShellVec L hNf z₀ r_in M k p.1 p.2)) ℓ
                (carrierOnto L (V ℓ))))) -
          ((-β * ∑ q ∈ Finset.univ.filter (fun q : Plaquette4D Nf ↦
                plaquetteMaxShellDist hNf z₀ q = r_in + (M - k)),
              matrixPlaq L (plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V_bg₁
                (embedTwoShellVec L hNf z₀ r_in M k 0 p.2)) q)) -
            (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Link4D Nc ↦
                coarseLinkMaxShellDist z₀ ℓ = r_in + (M - k)),
              Real.log (stapledLinkKer H (matrixPlaq L) a
                (blockFibreGroupField L Nc Nf V_bg₁
                  (embedTwoShellVec L hNf z₀ r_in M k 0 p.2)) ℓ
                (carrierOnto L (V ℓ))))) := by
      funext p
      dsimp only [A_fn, V_bg₁]
      unfold annulusLayerCoupling
      ring
    rw [hcancel]
    have hemb2_c : Continuous (fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
        embedTwoShellVec L hNf z₀ r_in M k p.1 p.2) := by
      unfold embedTwoShellVec embedSingleShellVec
      exact ((embedRegChartVec_laws L hNf _).1.comp continuous_fst).add
        ((embedRegChartVec_laws L hNf _).1.comp continuous_snd)
    have hU1_c := (hgrp_vec_c V_bg₁).comp hemb2_c
    have h0_c : Continuous fun _ : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
        (0 : Fin (D (k + 1)) → ℝ) := continuous_const
    have hU0_c := (hgrp_vec_c V_bg₁).comp (hemb2_c.comp (h0_c.prodMk continuous_snd))
    exact ((continuous_const.mul (continuous_finsetSum _ fun q _ ↦
        hs_c.comp ((continuous_plaquetteHolonomy4D H q).comp hU1_c))).sub
      (continuous_finsetSum _ fun ℓ _ ↦ (hker_link_c ℓ _).comp hU1_c)).sub
      ((continuous_const.mul (continuous_finsetSum _ fun q _ ↦
        hs_c.comp ((continuous_plaquetteHolonomy4D H q).comp hU0_c))).sub
      (continuous_finsetSum _ fun ℓ _ ↦ (hker_link_c ℓ _).comp hU0_c))
  have hAy0_c : ∀ (k : ℕ) (x₀ : Fin (D k) → ℝ),
      Continuous (fun y : Fin (D (k + 1)) → ℝ ↦ A_fn k y x₀) := fun k x₀ ↦ by
    have h : (fun y : Fin (D (k + 1)) → ℝ ↦ A_fn k y x₀) =
        fun y ↦ (A_fn k y x₀ - A_fn k 0 x₀) + A_fn k 0 x₀ := by funext y; ring
    rw [h]
    exact ((hAdiff_c k).comp (continuous_id.prodMk continuous_const)).add continuous_const
  -- 3. Continuity of `annulusInnerPot` and `flatLayeredDensity`
  let e := annulusChartEquivFlatDim L hNf z₀ r_in M
  have hFtot_c : Continuous (fun z : Fin (flatDim D M) → ℝ ↦
      regStapledChartNegLogDensity L hNf (concentricBlockAnnulus4D z₀ r_in M) a β W_bg_Λ W_out V
        (fun i ↦ z (e i))) :=
    hW_c.comp (continuous_pi fun i ↦ continuous_apply (e i))
  have hJin_c : Continuous (annulusInnerPot L hNf z₀ r_in M a β W_bg_Λ W_out V) := by
    cases M with
    | zero =>
        have h : annulusInnerPot L hNf z₀ r_in 0 a β W_bg_Λ W_out V =
            fun y : Fin (D 0) → ℝ ↦
              regStapledChartNegLogDensity L hNf (concentricBlockAnnulus4D z₀ r_in 0)
                  a β W_bg_Λ W_out V (fun i ↦ y (e i)) -
                annulusExtConst L hNf z₀ r_in 0 a β W_bg_Λ W_out V -
                annulusOuterPot L hNf z₀ r_in 0 a β W_bg_Λ W_out V y := by
          funext y
          have hlay := regStapledChartNegLogDensity_annulus_eq_flatLayered
            L hNf z₀ r_in 0 a β W_bg_Λ W_out V y
          dsimp only [flatHead, flatLayeredDensity] at hlay
          linarith
        rw [h]
        exact (hFtot_c.sub continuous_const).sub hBout_c
    | succ m =>
        have h : annulusInnerPot L hNf z₀ r_in (m + 1) a β W_bg_Λ W_out V =
            fun y : Fin (D (m + 1)) → ℝ ↦
              regStapledChartNegLogDensity L hNf (concentricBlockAnnulus4D z₀ r_in (m + 1))
                  a β W_bg_Λ W_out V
                  (fun i ↦ Fin.append y (0 : Fin (flatDim D m) → ℝ) (e i)) -
                annulusExtConst L hNf z₀ r_in (m + 1) a β W_bg_Λ W_out V -
                A_fn m y (flatHead D m 0) -
                flatLayeredDensity D A_fn
                  (fun _ ↦ annulusOuterPot L hNf z₀ r_in (m + 1) a β W_bg_Λ W_out V) m 0 0 := by
          funext y
          have hlay := regStapledChartNegLogDensity_annulus_eq_flatLayered
            L hNf z₀ r_in (m + 1) a β W_bg_Λ W_out V
            (Fin.append y (0 : Fin (flatDim D m) → ℝ))
          dsimp only at hlay
          rw [flatHead_succ_append, flatLayeredDensity_succ_append] at hlay
          dsimp only [A_fn]
          linarith
        rw [h]
        have happ_c : Continuous (fun y : Fin (D (m + 1)) → ℝ ↦
            Fin.append y (0 : Fin (flatDim D m) → ℝ)) :=
          continuous_finAppend_lpm continuous_id continuous_const
        exact (((hFtot_c.comp happ_c).sub continuous_const).sub
          (hAy0_c m (flatHead D m 0))).sub continuous_const
  have hFlat_M_c : Continuous (flatLayeredDensity D A_fn
      (fun _ ↦ annulusOuterPot L hNf z₀ r_in M a β W_bg_Λ W_out V) M 0) := by
    have h : flatLayeredDensity D A_fn
          (fun _ ↦ annulusOuterPot L hNf z₀ r_in M a β W_bg_Λ W_out V) M 0 =
        fun z : Fin (flatDim D M) → ℝ ↦
          regStapledChartNegLogDensity L hNf (concentricBlockAnnulus4D z₀ r_in M)
              a β W_bg_Λ W_out V (fun i ↦ z (e i)) -
            annulusExtConst L hNf z₀ r_in M a β W_bg_Λ W_out V -
            annulusInnerPot L hNf z₀ r_in M a β W_bg_Λ W_out V (flatHead D M z) := by
      funext z
      have hlay := regStapledChartNegLogDensity_annulus_eq_flatLayered
        L hNf z₀ r_in M a β W_bg_Λ W_out V z
      dsimp only [A_fn] at hlay ⊢
      linarith
    rw [h]
    exact (hFtot_c.sub continuous_const).sub (hJin_c.comp (continuous_flatHead D M))
  -- 4. Top-down induction on `j` extracting `Continuous (fun p ↦ A_fn k p.1 p.2)` for all `k < j`
  have hind : ∀ j : ℕ,
      Continuous (flatLayeredDensity D A_fn
        (fun _ ↦ annulusOuterPot L hNf z₀ r_in M a β W_bg_Λ W_out V) j 0) →
      ∀ k < j, Continuous (fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
        A_fn k p.1 p.2) := by
    intro j
    induction j with
    | zero => intro _ k hk; exact absurd hk (Nat.not_lt_zero k)
    | succ j ih =>
        intro hFj1
        have hslice_w : Continuous (fun w : Fin (flatDim D j) → ℝ ↦
            A_fn j 0 (flatHead D j w) +
              flatLayeredDensity D A_fn
                (fun _ ↦ annulusOuterPot L hNf z₀ r_in M a β W_bg_Λ W_out V) j 0 w) := by
          have heq : (fun w : Fin (flatDim D j) → ℝ ↦
                A_fn j 0 (flatHead D j w) +
                  flatLayeredDensity D A_fn
                    (fun _ ↦ annulusOuterPot L hNf z₀ r_in M a β W_bg_Λ W_out V) j 0 w) =
              fun w ↦ flatLayeredDensity D A_fn
                (fun _ ↦ annulusOuterPot L hNf z₀ r_in M a β W_bg_Λ W_out V) (j + 1) 0
                (Fin.append (0 : Fin (D (j + 1)) → ℝ) w) := by
            funext w; exact (flatLayeredDensity_succ_append D A_fn _ j 0 0 w).symm
          rw [heq]
          exact hFj1.comp (continuous_finAppend_lpm continuous_const continuous_id)
        have hAj0_c : Continuous (fun x : Fin (D j) → ℝ ↦ A_fn j 0 x) := by
          cases j with
          | zero =>
              have heq : (fun x : Fin (D 0) → ℝ ↦ A_fn 0 0 x) =
                  fun x ↦ (A_fn 0 0 (flatHead D 0 x) +
                    flatLayeredDensity D A_fn
                      (fun _ ↦ annulusOuterPot L hNf z₀ r_in M a β W_bg_Λ W_out V) 0 0 x) -
                    annulusOuterPot L hNf z₀ r_in M a β W_bg_Λ W_out V x := by
                funext x; dsimp only [flatHead, flatLayeredDensity]; ring
              rw [heq]; exact hslice_w.sub hBout_c
          | succ j' =>
              let emb : (Fin (D (j' + 1)) → ℝ) → (Fin (flatDim D (j' + 1)) → ℝ) :=
                fun x ↦ Fin.append x (0 : Fin (flatDim D j') → ℝ)
              have hemb_c : Continuous emb :=
                continuous_finAppend_lpm continuous_id continuous_const
              have heq : (fun x : Fin (D (j' + 1)) → ℝ ↦ A_fn (j' + 1) 0 x) =
                  fun x ↦ (A_fn (j' + 1) 0 (flatHead D (j' + 1) (emb x)) +
                    flatLayeredDensity D A_fn
                      (fun _ ↦ annulusOuterPot L hNf z₀ r_in M a β W_bg_Λ W_out V)
                      (j' + 1) 0 (emb x)) -
                    A_fn j' x (flatHead D j' 0) -
                    flatLayeredDensity D A_fn
                      (fun _ ↦ annulusOuterPot L hNf z₀ r_in M a β W_bg_Λ W_out V) j' 0 0 := by
                funext x
                dsimp only [emb]
                rw [flatHead_succ_append, flatLayeredDensity_succ_append]
                ring
              rw [heq]
              exact ((hslice_w.comp hemb_c).sub (hAy0_c j' (flatHead D j' 0))).sub
                continuous_const
        have hAj_c : Continuous (fun p : (Fin (D (j + 1)) → ℝ) × (Fin (D j) → ℝ) ↦
            A_fn j p.1 p.2) := by
          have heq : (fun p : (Fin (D (j + 1)) → ℝ) × (Fin (D j) → ℝ) ↦ A_fn j p.1 p.2) =
              fun p ↦ (A_fn j p.1 p.2 - A_fn j 0 p.2) + A_fn j 0 p.2 := by
            funext p; ring
          rw [heq]
          exact (hAdiff_c j).add (hAj0_c.comp continuous_snd)
        have hFj_c : Continuous (flatLayeredDensity D A_fn
            (fun _ ↦ annulusOuterPot L hNf z₀ r_in M a β W_bg_Λ W_out V) j 0) := by
          have heq : flatLayeredDensity D A_fn
                (fun _ ↦ annulusOuterPot L hNf z₀ r_in M a β W_bg_Λ W_out V) j 0 =
              fun w ↦ (A_fn j 0 (flatHead D j w) +
                flatLayeredDensity D A_fn
                  (fun _ ↦ annulusOuterPot L hNf z₀ r_in M a β W_bg_Λ W_out V) j 0 w) -
                A_fn j 0 (flatHead D j w) := by funext w; ring
          rw [heq]
          exact hslice_w.sub (hAj0_c.comp (continuous_flatHead D j))
        intro k hk
        rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hk) with rfl | hlt
        · exact hAj_c
        · exact ih hFj_c k hlt
  exact ⟨hBout_c, hJin_c, hind M hFlat_M_c⟩

/-! ## Section 2 (`LPM1`). The Lipschitz pickup of the centre block on the lattice ball -/

/-- **`LPM1` (`concentricBlockBall_boxProbExpect_lipschitzPickup_twoExteriors_le`).** THE
    ADDITIVE SHELL RULE FOR A LIPSCHITZ PICKUP OF THE CENTRE BLOCK AT TWO CLEAN EXTERIORS OF A
    BALL OF `n + 2` SHELLS OF BLOCKS: the two box means of root 852's regional chart density
    differ by at most `L_G * chainSlopeConst κ ℓ_c lam n / κ`. -/
theorem concentricBlockBall_boxProbExpect_lipschitzPickup_twoExteriors_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      r_0 ≤ 1 / 100 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (n : ℕ)
        {a_ker β r_sf r_plaq r_align : ℝ}
        (W_bg_Λ : NonTreeIn4D Nc Nf hNf (concentricBlockAnnulus4D z₀ 0 (n + 1)) → G)
        (W_out₁ W_out₀ : NonTreeOut4D Nc Nf hNf (concentricBlockAnnulus4D z₀ 0 (n + 1)) → G)
        (V : Link4D Nc → G),
        0 < a_ker →
        a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2) →
        0 ≤ β → 0 < r_sf → 0 ≤ r_plaq → 0 ≤ r_align →
        Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_0 →
        2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf + r_plaq + r_align ≤
          sharpNonTreeCoercivityConst a_ker / (10 ^ 12 * (L.repDim : ℝ)) →
        2 * r_align + 15 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤
          cleanCollarPathRadius L →
        (∀ W_out ∈ ({W_out₁, W_out₀} : Set _),
          ∀ p : Plaquette4D Nf,
            fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 1 (concentricBlockAnnulus4D z₀ 0 (n + 1)) →
            frobNorm ((plaquetteHolonomy4D
              (nonTreeBgToGroupField L (patchNonTree hNf
                (concentricBlockAnnulus4D z₀ 0 (n + 1)) W_bg_Λ W_out)) p).1.1 - 1) ≤
              2 * r_plaq) →
        (∀ W_out ∈ ({W_out₁, W_out₀} : Set _),
          ∀ ℓ ∈ regActiveCoarseLinks Nc (concentricBlockAnnulus4D z₀ 0 (n + 1)),
            ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
              frobNorm ((((stapledPathHolonomy
                (nonTreeBgToGroupField L (patchNonTree hNf
                  (concentricBlockAnnulus4D z₀ 0 (n + 1)) W_bg_Λ W_out)) ℓ η σ)⁻¹ *
                carrierOnto L (V ℓ)).1.1) - 1) ≤ 2 * r_align) →
        let Λ_ann := concentricBlockAnnulus4D z₀ 0 (n + 1)
        let D := annulusShellDim4D L hNf z₀ 0 (n + 1)
        let e := annulusChartEquivFlatDim L hNf z₀ 0 (n + 1)
        let κ := kappaStapledChart L a_ker β
        let ℓ_c := annulusCleanCrossConst L (a_ker * β) β
        let lam := (72 * Real.sqrt (L.repDim : ℝ) * β +
          480 * Real.sqrt (L.repDim : ℝ) * (a_ker * β)) * Real.sqrt (D 0 : ℝ)
        ∀ {G_in : (Fin (D (n + 1)) → ℝ) → ℝ} {L_G : ℝ},
          0 ≤ L_G →
          Continuous G_in →
          (∀ y y' : Fin (D (n + 1)) → ℝ, (∀ j, y j ∈ Set.Icc (-r_sf) r_sf) →
            (∀ j, y' j ∈ Set.Icc (-r_sf) r_sf) →
            |G_in y - G_in y'| ≤
              L_G * Real.sqrt (∑ j : Fin (D (n + 1)), (y j - y' j) ^ 2)) →
          |boxProbExpect (regBlockFibreDim L hNf Λ_ann) (-r_sf) r_sf
              (regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W_out₁ V)
              (fun x_Λ ↦ G_in (flatHead D (n + 1) (fun j ↦ x_Λ (e.symm j)))) -
            boxProbExpect (regBlockFibreDim L hNf Λ_ann) (-r_sf) r_sf
              (regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W_out₀ V)
              (fun x_Λ ↦ G_in (flatHead D (n + 1) (fun j ↦ x_Λ (e.symm j))))| ≤
            L_G * chainSlopeConst κ ℓ_c lam n / κ := by
  obtain ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, hconv_thm⟩ :=
    regStapledChartNegLogDensity_collar_midpoint_strong_convex L
  refine ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, ?_⟩
  intro Nc Nf _ _ hNf z₀ n a_ker β r_sf r_plaq r_align W_bg_Λ W_out₁ W_out₀ V
    ha_pos ha_max hβ hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap hplaq_col halign_act
    Λ_ann D e κ ℓ_c lam
  have ha_nn : 0 ≤ a_ker * β := mul_nonneg ha_pos.le hβ
  have hlt : -r_sf < r_sf := by linarith
  obtain ⟨hκ_pos, hW1_c, hW1_sc⟩ := hconv_thm hNf Λ_ann W_bg_Λ W_out₁ V
    ha_pos ha_max hβ hrsf_pos.le hrplaq hralign hrm_le
    (hplaq_col W_out₁ (Set.mem_insert _ _))
    (halign_act W_out₁ (Set.mem_insert _ _)) hr_cap
  obtain ⟨_, hW0_c, hW0_sc⟩ := hconv_thm hNf Λ_ann W_bg_Λ W_out₀ V
    ha_pos ha_max hβ hrsf_pos.le hrplaq hralign hrm_le
    (hplaq_col W_out₀ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    (halign_act W_out₀ (Set.mem_insert_of_mem _ (Set.mem_singleton _))) hr_cap
  obtain ⟨hB1_c, _, hA_c⟩ := annulusComponents_continuous_lpm L hNf z₀ 0 (n + 1)
    (a_ker * β) β W_bg_Λ W_out₁ V hW1_c
  obtain ⟨hB0_c, hJ0_c, _⟩ := annulusComponents_continuous_lpm L hNf z₀ 0 (n + 1)
    (a_ker * β) β W_bg_Λ W_out₀ V hW0_c
  set J := annulusInnerPot L hNf z₀ 0 (n + 1) (a_ker * β) β W_bg_Λ W_out₀ V
  set A := annulusLayerCoupling L hNf z₀ 0 (n + 1) (a_ker * β) β W_bg_Λ V
  set B₁ := annulusOuterPot L hNf z₀ 0 (n + 1) (a_ker * β) β W_bg_Λ W_out₁ V
  set B₀ := annulusOuterPot L hNf z₀ 0 (n + 1) (a_ker * β) β W_bg_Λ W_out₀ V
  have hJ1_eq : annulusInnerPot L hNf z₀ 0 (n + 1) (a_ker * β) β W_bg_Λ W_out₁ V = J :=
    funext fun y ↦ annulusInnerPot_indep_of_W_out_at_zero L hNf z₀ (n + 1)
      (a_ker * β) β W_bg_Λ W_out₁ W_out₀ V y
  -- Joint `FlatChainConvex` for `W_out₁` and `W_out₀` via flat-layered decomposition
  have hflat_of : ∀ (W_out : NonTreeOut4D Nc Nf hNf Λ_ann → G)
      (hsc : ∀ x_Λ y_Λ : Fin (regBlockFibreDim L hNf Λ_ann) → ℝ,
        (∀ i, x_Λ i ∈ Set.Icc (-r_sf) r_sf) → (∀ i, y_Λ i ∈ Set.Icc (-r_sf) r_sf) →
        regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W_out V
            (fun i ↦ (x_Λ i + y_Λ i) / 2) ≤
          (regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W_out V x_Λ +
            regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W_out V y_Λ) / 2 -
            (κ / 8) * ∑ i : Fin (regBlockFibreDim L hNf Λ_ann), (x_Λ i - y_Λ i) ^ 2),
      FlatChainConvex D (-r_sf) r_sf κ A
        (fun _ ↦ annulusOuterPot L hNf z₀ 0 (n + 1) (a_ker * β) β W_bg_Λ W_out V)
        0 (n + 1) J := fun W_out hsc z₁ z₂ hz₁ hz₂ ↦ by
    have h1 := hsc (fun i ↦ z₁ (e i)) (fun i ↦ z₂ (e i))
      (fun i ↦ hz₁ (e i)) (fun i ↦ hz₂ (e i))
    have hmid_e : (fun i ↦ (z₁ (e i) + z₂ (e i)) / 2) =
        fun i ↦ ((fun j ↦ (z₁ j + z₂ j) / 2) (e i)) := rfl
    rw [hmid_e,
      regStapledChartNegLogDensity_annulus_eq_flatLayered L hNf z₀ 0 (n + 1) (a_ker * β) β
        W_bg_Λ W_out V (fun j ↦ (z₁ j + z₂ j) / 2),
      regStapledChartNegLogDensity_annulus_eq_flatLayered L hNf z₀ 0 (n + 1) (a_ker * β) β
        W_bg_Λ W_out V z₁,
      regStapledChartNegLogDensity_annulus_eq_flatLayered L hNf z₀ 0 (n + 1) (a_ker * β) β
        W_bg_Λ W_out V z₂] at h1
    have hJ_w : annulusInnerPot L hNf z₀ 0 (n + 1) (a_ker * β) β W_bg_Λ W_out V = J :=
      funext fun y ↦ annulusInnerPot_indep_of_W_out_at_zero L hNf z₀ (n + 1)
        (a_ker * β) β W_bg_Λ W_out W_out₀ V y
    have hnorm_e : (∑ i : Fin (regBlockFibreDim L hNf Λ_ann), (z₁ (e i) - z₂ (e i)) ^ 2) =
        ∑ j : Fin (flatDim D (n + 1)), (z₁ j - z₂ j) ^ 2 :=
      Equiv.sum_comp e (fun j ↦ (z₁ j - z₂ j) ^ 2)
    rw [hJ_w, hnorm_e] at h1
    dsimp only [A] at h1 ⊢
    linarith
  have hflat1 := hflat_of W_out₁ hW1_sc
  have hflat0 := hflat_of W_out₀ hW0_sc
  -- Active-link alignment for `annulusLayerCoupling_cleanCollar_crossLip_le`
  have hX : ∀ k < n + 1, ∀ y y' : Fin (D (k + 1)) → ℝ,
      (∀ j, y j ∈ Set.Icc (-r_sf) r_sf) → (∀ j, y' j ∈ Set.Icc (-r_sf) r_sf) →
      ∀ x x' : Fin (D k) → ℝ,
      (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) → (∀ i, x' i ∈ Set.Icc (-r_sf) r_sf) →
      |(A k y' x - A k y x) - (A k y' x' - A k y x')| ≤
        ℓ_c * Real.sqrt (∑ j, (y' j - y j) ^ 2) * Real.sqrt (∑ i, (x i - x' i) ^ 2) := by
    intro k hk y y' hy hy' x x' hx hx'
    refine annulusLayerCoupling_cleanCollar_crossLip_le L hNf z₀ 0 (n + 1)
      ha_nn hβ hralign W_bg_Λ V hk (fun ℓ hmx η hη σ ↦ ?_) hcollar_cap y y' hy hy' x x' hx hx'
    have h1_in : ℓ.1 ∈ Λ_ann := by
      unfold coarseLinkMaxShellDist at hmx
      simp only [Λ_ann, concentricBlockAnnulus4D, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have h2_in : shiftSite4D ℓ.1 ℓ.2 ∈ Λ_ann := by
      unfold coarseLinkMaxShellDist at hmx
      simp only [Λ_ann, concentricBlockAnnulus4D, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hact_mem : ℓ ∈ regActiveCoarseLinks Nc Λ_ann := by
      simp [regActiveCoarseLinks, h1_in]
    have hhol_eq : stapledPathHolonomy
          (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ (fun _ ↦ 1))) ℓ η σ =
        stapledPathHolonomy
          (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W_out₀)) ℓ η σ :=
      stapledPathHolonomy_congr_pair hNf ℓ (fun e_f he ↦ by
        have hm_e : fineBlock4D hNf e_f.1 ∈ Λ_ann := by
          rcases he with h1 | h2
          · rwa [h1]
          · rwa [h2]
        unfold nonTreeBgToGroupField extendTreeOne patchNonTree
        by_cases hnt : e_f ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
        · rw [dite_eq_left hnt, dite_eq_left hnt]; dsimp only
          rw [dite_eq_left hm_e, dite_eq_left hm_e]
        · rw [dite_eq_right hnt, dite_eq_right hnt]) hη σ
    rw [hhol_eq]
    exact halign_act W_out₀ (Set.mem_insert_of_mem _ (Set.mem_singleton _)) ℓ hact_mem η hη σ
  -- Outer-potential difference Lipschitz bound
  have hB_diff : ∀ x y : Fin (D 0) → ℝ,
      (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) → (∀ i, y i ∈ Set.Icc (-r_sf) r_sf) →
      |(B₁ x - B₀ x) - (B₁ y - B₀ y)| ≤
        lam * Real.sqrt (∑ i, (x i - y i) ^ 2) := fun x y hx hy ↦ by
    have hr16 : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ 1 / 16 :=
      hrm_le.trans (hr_0_100.trans (by norm_num))
    have hb := annulusOuterPot_twoExteriors_lip_le L hNf z₀ 0 (n + 1) (a := a_ker * β)
      hβ hr16 W_bg_Λ W_out₁ W_out₀ V x y hx hy
    rwa [abs_of_nonneg ha_nn] at hb
  have hℓ_nn : 0 ≤ ℓ_c := by
    dsimp only [ℓ_c]; unfold annulusCleanCrossConst
    have hc := (cleanStapledKerCrossConst_pos L).le
    positivity
  have hlam_nn : 0 ≤ lam := by dsimp only [lam]; positivity
  intro G_in L_G hLG hG_c hG_lip
  have hφ_c : Continuous (fun x_Λ : Fin (regBlockFibreDim L hNf Λ_ann) → ℝ ↦
      G_in (flatHead D (n + 1) (fun j ↦ x_Λ (e.symm j)))) :=
    hG_c.comp ((continuous_flatHead D (n + 1)).comp
      (continuous_pi fun j ↦ continuous_apply (e.symm j)))
  have hrw1 := boxProbExpect_annulus_eq_flatLayered L hNf z₀ 0 (n + 1) hrsf_pos
    (a_ker * β) β W_bg_Λ W_out₁ V hW1_c hφ_c
  have hrw0 := boxProbExpect_annulus_eq_flatLayered L hNf z₀ 0 (n + 1) hrsf_pos
    (a_ker * β) β W_bg_Λ W_out₀ V hW0_c hφ_c
  dsimp only at hrw1 hrw0
  have hcomp_e : (fun z : Fin (flatDim D (n + 1)) → ℝ ↦
      G_in (flatHead D (n + 1) (fun j ↦ z (e (e.symm j))))) =
      fun z ↦ G_in (flatHead D (n + 1) z) := by
    funext z; congr 2; funext j; rw [e.apply_symm_apply]
  rw [hJ1_eq, hcomp_e] at hrw1
  rw [hcomp_e] at hrw0
  rw [hrw1, hrw0]
  exact boxProbExpect_flatLayered_lipschitz_pickup_two_exteriors_of_full_flat
    hlt hκ_pos hℓ_nn hlam_nn hLG n hA_c hX hB0_c hB1_c hB_diff hflat0 hflat1 hJ0_c hG_c hG_lip

/-! ## Section 3 (`LPM2`). The constant does not grow with the coupling -/

/-- **`LPM2` (`chainSlopeConst_div_kappa_le_betaFree`).** AT THE TIED SHARPNESS `a = a_ker β`
    THE CONSTANT `chainSlopeConst κ ℓ_c lam n / κ` OF `LPM1` IS BOUNDED BY A NUMBER THAT DOES
    NOT DEPEND ON `β`, TIMES `sqrt(q_clean^n)`. -/
theorem chainSlopeConst_div_kappa_le_betaFree
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker β D₀ : ℝ} (ha_ker : 0 < a_ker) (hβ : 0 < β) (n : ℕ) :
    chainSlopeConst (kappaStapledChart L a_ker β) (annulusCleanCrossConst L (a_ker * β) β)
        ((72 * Real.sqrt (L.repDim : ℝ) * β +
          480 * Real.sqrt (L.repDim : ℝ) * (a_ker * β)) * Real.sqrt D₀) n /
        kappaStapledChart L a_ker β ≤
      (54 * Real.sqrt (L.repDim : ℝ) + 18 * cleanStapledKerCrossConst L * a_ker) *
          (72 * Real.sqrt (L.repDim : ℝ) + 480 * Real.sqrt (L.repDim : ℝ) * a_ker) /
          ((1 / 8 : ℝ) * sharpNonTreeCoercivityConst a_ker) ^ 2 * Real.sqrt D₀ *
        Real.sqrt (annulusCleanContractionRatio L a_ker ^ n) := by
  obtain ⟨hq0, _, hq_le⟩ := annulusCleanContractionRatio_beta_independent L ha_ker
  have hc_a_pos : 0 < sharpNonTreeCoercivityConst a_ker :=
    lt_min (by norm_num) (div_pos ha_ker (by norm_num))
  obtain ⟨Cℓ, hCℓ⟩ : ∃ Cℓ : ℝ, Cℓ =
      54 * Real.sqrt (L.repDim : ℝ) + 18 * cleanStapledKerCrossConst L * a_ker := ⟨_, rfl⟩
  obtain ⟨Cl, hCl⟩ : ∃ Cl : ℝ, Cl =
      72 * Real.sqrt (L.repDim : ℝ) + 480 * Real.sqrt (L.repDim : ℝ) * a_ker := ⟨_, rfl⟩
  obtain ⟨Cκ, hCκ⟩ : ∃ Cκ : ℝ, Cκ = (1 / 8 : ℝ) * sharpNonTreeCoercivityConst a_ker :=
    ⟨_, rfl⟩
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = kappaStapledChart L a_ker β := ⟨_, rfl⟩
  have hCℓ0 : 0 ≤ Cℓ := by
    rw [hCℓ]
    have hc := (cleanStapledKerCrossConst_pos L).le
    positivity
  have hCl0 : 0 ≤ Cl := by
    rw [hCl]
    positivity
  have hCκ_pos : 0 < Cκ := by
    rw [hCκ]
    positivity
  have hℓ_eq : annulusCleanCrossConst L (a_ker * β) β = Cℓ * β := by
    unfold annulusCleanCrossConst
    rw [hCℓ]
    ring
  have hlam_eq : (72 * Real.sqrt (L.repDim : ℝ) * β +
      480 * Real.sqrt (L.repDim : ℝ) * (a_ker * β)) * Real.sqrt D₀ =
      Cl * β * Real.sqrt D₀ := by
    rw [hCl]
    ring
  have hkr_pos : 0 < killingRatio L / 48 := div_pos (killingRatio_pos L) (by norm_num)
  have hκ_ge : Cκ * β ≤ κ := by
    rw [hκdef, hCκ]
    unfold kappaStapledChart
    linarith
  have hCκβ_pos : 0 < Cκ * β := mul_pos hCκ_pos hβ
  have hκ_pos : 0 < κ := lt_of_lt_of_le hCκβ_pos hκ_ge
  have hsD : 0 ≤ Real.sqrt D₀ := Real.sqrt_nonneg _
  rw [← hκdef, hℓ_eq, hlam_eq, ← hCℓ, ← hCl, ← hCκ]
  unfold chainSlopeConst
  -- the ratio of the chain is below the clean ratio
  have hq_n : ((Cℓ * β) ^ 2 / ((Cℓ * β) ^ 2 + κ ^ 2)) ^ n ≤
      annulusCleanContractionRatio L a_ker ^ n := by
    have h1 := hq_le (β := β) hβ.le
    rw [hℓ_eq, ← hκdef] at h1
    exact pow_le_pow_left₀ (div_nonneg (sq_nonneg _)
      (add_nonneg (sq_nonneg _) (sq_nonneg _))) h1 n
  have hsq := Real.sqrt_le_sqrt hq_n
  -- the prefactor
  have hpre : Cℓ * β * (Cl * β * Real.sqrt D₀) / κ / κ ≤ Cℓ * Cl / Cκ ^ 2 * Real.sqrt D₀ := by
    have hnum0 : 0 ≤ Cℓ * β * (Cl * β * Real.sqrt D₀) := by positivity
    have h1 : Cℓ * β * (Cl * β * Real.sqrt D₀) / κ / κ ≤
        Cℓ * β * (Cl * β * Real.sqrt D₀) / (Cκ * β) / (Cκ * β) := by
      have ha : Cℓ * β * (Cl * β * Real.sqrt D₀) / κ ≤
          Cℓ * β * (Cl * β * Real.sqrt D₀) / (Cκ * β) :=
        div_le_div_of_nonneg_left hnum0 hCκβ_pos hκ_ge
      have hb : Cℓ * β * (Cl * β * Real.sqrt D₀) / κ / κ ≤
          Cℓ * β * (Cl * β * Real.sqrt D₀) / κ / (Cκ * β) :=
        div_le_div_of_nonneg_left (div_nonneg hnum0 hκ_pos.le) hCκβ_pos hκ_ge
      exact hb.trans (div_le_div_of_nonneg_right ha hCκβ_pos.le)
    have h2 : Cℓ * β * (Cl * β * Real.sqrt D₀) / (Cκ * β) / (Cκ * β) =
        Cℓ * Cl / Cκ ^ 2 * Real.sqrt D₀ := by
      field_simp
    linarith
  have hpre0 : 0 ≤ Cℓ * Cl / Cκ ^ 2 * Real.sqrt D₀ := by positivity
  calc Cℓ * β * (Cl * β * Real.sqrt D₀) / κ *
          Real.sqrt (((Cℓ * β) ^ 2 / ((Cℓ * β) ^ 2 + κ ^ 2)) ^ n) / κ
      = Cℓ * β * (Cl * β * Real.sqrt D₀) / κ / κ *
          Real.sqrt (((Cℓ * β) ^ 2 / ((Cℓ * β) ^ 2 + κ ^ 2)) ^ n) := by ring
    _ ≤ Cℓ * Cl / Cκ ^ 2 * Real.sqrt D₀ *
          Real.sqrt (annulusCleanContractionRatio L a_ker ^ n) :=
        mul_le_mul hpre hsq (Real.sqrt_nonneg _) hpre0

end

end Aperanton.ConcentricBallLipschitzPickupTwoExteriorsMeanResponse4D
