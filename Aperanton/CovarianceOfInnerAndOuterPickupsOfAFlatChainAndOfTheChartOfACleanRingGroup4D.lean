/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.CovarianceOfACorePickupAndAPickupOfAnOuterBlockOfLayersDecays4D
import Aperanton.CovarianceAndBracketUnderTheChartLawOfACleanRingGroupAtSharpnessOne4D

/-!
# The covariance of a pickup of the inner layers and a pickup of the outer layers: on a flat
# chain by the positions of the coordinates, and on the chart of a clean ring group

Namespace
`Aperanton.CovarianceOfInnerAndOuterPickupsOfAFlatChainAndOfTheChartOfACleanRingGroup4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed.

## What it binds

The decay of the covariance of a pickup of the fat core and a pickup of an outer block of
layers on a flat chain, `abs_boxCov_fatCore_outerBlock_le` (root 1193), with its relabellings
`coalesceFatEquiv` and `outerBlockEquiv`, which keep the position of every coordinate; the
covariance `boxCov` of a box law (root 1990); the chart of a clean punctured ring group as a
flat chain of its shells at a sharpness of the order one, `puncturedChart_flatChainConvex_sharp`
(root 2133), with `SharpChartConvexity` and `kappaSharpChart` (root 2132); the passage of a box
mean of the regional chart to the flat box of the shells, `boxProbExpect_punctured_eq_flatLayered`.

## What it proves

1. `sum_sq_append_cast_left`, `sum_sq_append_cast_right`, `append_cast_apply_of_lt`,
   `append_cast_apply_of_ge`, `append_apply_mem_Icc`, `continuous_append_apply_left`,
   `continuous_append_apply_right`: a vector of a box completed at its end, or at its start, by
   a constant vector: its coordinates, its membership in the box, its continuity, and the sum
   of the squares of the differences of two such vectors.
2. `coreBlockDim_add_flatDim`, `coalesceFatDim_head_eq`, `coalesceFatDim_of_ne`,
   `flatDim_coalesceFatDim_of_le`: the dimensions of the chain with the fat core.
3. `exists_head_rep`, `exists_outer_rep`: a continuous function of a flat box that reads the
   first coordinates alone (the last coordinates alone) and is Lipschitz on the box is a
   continuous function of the head (of the outermost layer) of a relabelled flat vector, with
   the same Lipschitz constant.
4. `abs_boxCov_inner_outer_positions_le`: THE DECAY OF THE COVARIANCE BY POSITIONS. On a flat
   chain of the layers `0, …, j + (n + 1) + 1 + rc`, midpoint convex with the modulus `κ` and
   with the couplings of neighbouring layers cross-Lipschitz with the constant `ℓ`: for two
   continuous functions `f`, `g` of the whole flat box, `f` reading the coordinates of the
   `rc + 1` innermost layers alone (the positions `i` with
   `i + flatDim D (j + (n + 1)) < flatDim D (j + (n + 1) + 1 + rc)`), `g` reading the coordinates
   of the `j + 1` outermost layers alone (the positions `i` with
   `flatDim D (j + (n + 1) + 1 + rc) ≤ i + flatDim D j`), `L_f`- and `L_g`-Lipschitz on the box
   in the Euclidean distance of all the coordinates:
   `|boxCov f g| ≤ (L_f ℓ chainSlopeConst κ ℓ 1 n / κ) L_g / κ`.
   The `n + 1` layers strictly between the two blocks are counted by `chainSlopeConst κ ℓ 1 n`.
5. `puncturedChartLaw_boxCov_inner_outer_le_sharp`: THE SAME ON THE CHART OF A CLEAN PUNCTURED
   RING GROUP. For a group with `SharpChartConvexity` (SU(2): `su2_sharpChartConvexity`, root
   2132), on the ring group of the shells `0, …, j + (n + 1) + 1 + (rc + 1)` at one clean
   exterior, with `0 < a_ker ≤ 1`, `a_ker β ≥ 4` and
   `2 sqrt m r_sf + r_plaq + r_align ≤ a_ker / 10 ^ 18`: for `f` and `g` as in 4 on the flat box
   of the shells, read on the regional chart through `puncturedChartEquivFlatDim`, the
   covariance under the chart law is at most
   `(L_f ℓ_c chainSlopeConst κ ℓ_c 1 n / κ) L_g / κ`, `κ = kappaSharpChart L a_ker β`,
   `ℓ_c = annulusCleanCrossConst L (a_ker β) β`.

## The constant at the values its hypotheses force

`chainSlopeConst κ ℓ 1 n = (ℓ / κ) sqrt ((ℓ² / (ℓ² + κ²)) ^ n)`: the bound is
`L_f L_g (ℓ / κ)² θ ^ n / κ`, `θ = ℓ / sqrt (ℓ² + κ²) < 1`. Both `κ` and `ℓ_c` are of the first
degree in `β`, so `ℓ_c / κ` and `θ` hold no `β`, and the bound falls like `1 / β` at fixed
Lipschitz constants and like `θ ^ n` in the number of the shells between the two pickups.

## The fields it works towards

The hypothesis `hchart` of `abs_natFreeSecondDiffFam_sub_le_of_chart_laws_inv_sqrt` (root 2066)
for the family `regPotentialFam` (root 2116) at the exact frames of a stencil (root 2127): by
root 2048 it asks the covariances of sums of local terms (the terms of the dilation defect of
root 2141 over the whole ring group, against the changes of the potential, whose weights fall
with the shells). A pair of local terms on shells that are `n + 3` apart is a pair `f`, `g` of
statement 5; the pairs on near shells take the bound with no decay.

## Domain of the theorems

1 to 4: every sequence of dimensions, every box `a < b`. 5: compact connected simple Lie groups
with `SharpChartConvexity`; punctured ring groups with a clean collar; `0 < a_ker ≤ 1`,
`a_ker β ≥ 4`.
-/

set_option autoImplicit false

namespace Aperanton.CovarianceOfInnerAndOuterPickupsOfAFlatChainAndOfTheChartOfACleanRingGroup4D

open Filter Set Topology MeasureTheory Finset Matrix
open scoped BigOperators Matrix
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.SimpleLieMatrixReduction4D Aperanton.LieExpHaarJacobian4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.LayerSchurModulusAndExteriorFadingRate4D
open Aperanton.NestedBoxTowerAndOneStepVarianceContraction4D
open Aperanton.MarginalFreeEnergySandwichAndMixedDifferenceBound4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.VaryingLayerSchurModulusAndFlatBoxExteriorFading4D
open Aperanton.LayerChainConditionalMeanGlobalSlope4D
open Aperanton.FlatBoxJointConvexityLayerChainAndTwoExteriorPickup4D
open Aperanton.LayerChainNonnegativePickupRatioTwoExteriors4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4D
open Aperanton.CurvedWilsonMidpointConvexityAndPyrTailDischarge4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
open Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.StapledKernelCrossLipschitzAndTopLevelCondFluctFading4D
open Aperanton.ConcentricAnnulusMarkovShellDecompositionAndCrossLipschitz4D hiding flatLayerProj
open Aperanton.ConcentricAnnulusCleanCollarCrossLipschitzAndCondFluctWeld4D
open Aperanton.AnnularFreeEnergyMixedDiffAndOneRungFourPointRatio4D
open Aperanton.BallConditionalMeanOntoLadderPyramidByBoxTransport4D
open Aperanton.ExponentialCoupledLayerFadingAndInhomSchurIncrement4D
open Aperanton.PuncturedAnnulusShellRuleAndLatticeFineSliceRungStep4D
open Aperanton.BoxCovarianceOfACentrePickupAndAnOuterPickupDecaysThroughTheLayers4D
open Aperanton.BoxMeanExpansionWithARemainderFreeOfTheDimension4D
open Aperanton.ConvexityOfAFlatChainUnderATermOfTheOutermostLayer4D
open Aperanton.BoxIterIntegralProductMeasureBridge4D
open Aperanton.VolumeFreeRemainderOfALocalTiltByCauchyEstimates4D
open Aperanton.DecayOfTheSecondResponseOfAMeanToADistantTerm4D
open Aperanton.ResponseToATermOfTheOutermostShellOnTheChartOfACleanRingGroup4D
open Aperanton.MidpointConvexityOfTheRegionalChartPotentialAtSharpnessOneFromTheLawOfThePeak4D
open Aperanton.FlatChainOfTheChartOfACleanRingGroupAtSharpnessOneAndItsResponseToAnOuterTerm4D
open Aperanton.CovarianceAndBracketUnderTheChartLawOfACleanRingGroup4D
open Aperanton.FatCentreCoalescingAndRecursiveRoughTailContraction4D
open Aperanton.CovarianceOfACorePickupAndAPickupOfAnOuterBlockOfLayersDecays4D

noncomputable section

/-! ## Section 1. A vector completed at its end or at its start by a constant vector -/

/-- A coordinate before the cut of a vector completed at its end. -/
theorem append_cast_apply_of_lt {m r N : ℕ} (h : N = m + r) (y : Fin m → ℝ) (c : Fin r → ℝ)
    (i : Fin N) (hi : i.val < m) : Fin.append y c (Fin.cast h i) = y ⟨i.val, hi⟩ := by
  have e : Fin.cast h i = Fin.castAdd r ⟨i.val, hi⟩ := Fin.ext rfl
  rw [e, Fin.append_left]

/-- A coordinate after the cut of a vector completed at its start. -/
theorem append_cast_apply_of_ge {r q N : ℕ} (h : N = r + q) (c : Fin r → ℝ) (x : Fin q → ℝ)
    (i : Fin N) (hi : r ≤ i.val) (hlt : i.val - r < q) :
    Fin.append c x (Fin.cast h i) = x ⟨i.val - r, hlt⟩ := by
  have e : Fin.cast h i = Fin.natAdd r ⟨i.val - r, hlt⟩ :=
    Fin.ext (by change i.val = r + (i.val - r); omega)
  rw [e, Fin.append_right]

/-- Every coordinate of two appended vectors of a box lies in the box. -/
theorem append_apply_mem_Icc {m r : ℕ} {a b : ℝ} {y : Fin m → ℝ} {c : Fin r → ℝ}
    (hy : ∀ k, y k ∈ Set.Icc a b) (hc : ∀ k, c k ∈ Set.Icc a b) (i : Fin (m + r)) :
    Fin.append y c i ∈ Set.Icc a b := by
  refine Fin.addCases (motive := fun i ↦ Fin.append y c i ∈ Set.Icc a b)
    (fun k ↦ ?_) (fun k ↦ ?_) i
  · rw [Fin.append_left]
    exact hy k
  · rw [Fin.append_right]
    exact hc k

/-- A coordinate of a vector completed at its end is continuous in the vector. -/
theorem continuous_append_apply_left {m r : ℕ} (c : Fin r → ℝ) (k : Fin (m + r)) :
    Continuous fun y : Fin m → ℝ ↦ Fin.append y c k := by
  refine Fin.addCases (motive := fun k ↦ Continuous fun y : Fin m → ℝ ↦ Fin.append y c k)
    (fun i ↦ ?_) (fun i ↦ ?_) k
  · simp only [Fin.append_left]
    exact continuous_apply i
  · simp only [Fin.append_right]
    exact continuous_const

/-- A coordinate of a vector completed at its start is continuous in the vector. -/
theorem continuous_append_apply_right {r q : ℕ} (c : Fin r → ℝ) (k : Fin (r + q)) :
    Continuous fun x : Fin q → ℝ ↦ Fin.append c x k := by
  refine Fin.addCases (motive := fun k ↦ Continuous fun x : Fin q → ℝ ↦ Fin.append c x k)
    (fun i ↦ ?_) (fun i ↦ ?_) k
  · simp only [Fin.append_left]
    exact continuous_const
  · simp only [Fin.append_right]
    exact continuous_apply i

/-- The sum of the squares of the differences of two vectors completed at their end by one
    vector is the sum over their own coordinates. -/
theorem sum_sq_append_cast_left {m r N : ℕ} (h : N = m + r) (y y' : Fin m → ℝ)
    (c : Fin r → ℝ) :
    ∑ i : Fin N, (Fin.append y c (Fin.cast h i) - Fin.append y' c (Fin.cast h i)) ^ 2 =
      ∑ k : Fin m, (y k - y' k) ^ 2 := by
  subst h
  simp [Fin.sum_univ_add]

/-- The sum of the squares of the differences of two vectors completed at their start by one
    vector is the sum over their own coordinates. -/
theorem sum_sq_append_cast_right {r q N : ℕ} (h : N = r + q) (x x' : Fin q → ℝ)
    (c : Fin r → ℝ) :
    ∑ i : Fin N, (Fin.append c x (Fin.cast h i) - Fin.append c x' (Fin.cast h i)) ^ 2 =
      ∑ k : Fin q, (x k - x' k) ^ 2 := by
  subst h
  simp [Fin.sum_univ_add]

/-! ## Section 2. The dimensions of the chain with the fat core -/

/-- The fat core of the layers `N + 1, …, N + 1 + r` and the flat box of the layers `0, …, N`
    fill the flat box of the layers `0, …, N + 1 + r`. -/
theorem coreBlockDim_add_flatDim (D : ℕ → ℕ) (N : ℕ) :
    ∀ r : ℕ, coreBlockDim D (N + 1) r + flatDim D N = flatDim D (N + 1 + r)
  | 0 => rfl
  | r + 1 => by
      change (D (N + 1 + r + 1) + coreBlockDim D (N + 1) r) + flatDim D N =
        D (N + 1 + r + 1) + flatDim D (N + 1 + r)
      rw [Nat.add_assoc, coreBlockDim_add_flatDim D N r]

/-- The head of the chain with the fat core is the fat core. -/
theorem coalesceFatDim_head_eq (D : ℕ → ℕ) (N rc : ℕ) :
    coalesceFatDim D N rc (N + 1) = coreBlockDim D (N + 1) rc := by
  unfold coalesceFatDim
  exact ite_eq_left_of_eq_true _ _ (eq_self _)

/-- A layer of the chain with the fat core other than its head is the layer of the chain. -/
theorem coalesceFatDim_of_ne (D : ℕ → ℕ) (N rc : ℕ) {k : ℕ} (hk : k ≠ N + 1) :
    coalesceFatDim D N rc k = D k := by
  unfold coalesceFatDim
  exact ite_eq_right_of_eq_false _ _ (eq_false hk)

/-- Below the fat core the flat boxes of the two chains have one dimension. -/
theorem flatDim_coalesceFatDim_of_le (D : ℕ → ℕ) (N rc : ℕ) :
    ∀ {j : ℕ}, j ≤ N → flatDim (coalesceFatDim D N rc) j = flatDim D j
  | 0, _ => coalesceFatDim_of_ne D N rc (by omega)
  | j + 1, hj => by
      change coalesceFatDim D N rc (j + 1) + flatDim (coalesceFatDim D N rc) j =
        D (j + 1) + flatDim D j
      rw [coalesceFatDim_of_ne D N rc (by omega),
        flatDim_coalesceFatDim_of_le D N rc (by omega)]

/-! ## Section 3. A function of the first or of the last coordinates as a function of a
layer -/

/-- **A function that reads the first coordinates is a function of the head.** For a
    relabelling `e` of the flat box of a chain `D'` of the layers `0, …, Kp + 1` that keeps the
    position of every coordinate, a continuous function `f` of the relabelled box that reads the
    first `D' (Kp + 1)` coordinates alone and is `L`-Lipschitz on the box is a continuous
    `L`-Lipschitz function of the head of the flat vector. -/
theorem exists_head_rep {D' : ℕ → ℕ} (Kp : ℕ) {NN : ℕ} {a b L : ℝ} (hab : a ≤ b)
    (e : Fin (flatDim D' (Kp + 1)) → Fin NN) (he : ∀ i, (e i).val = i.val)
    (hN : flatDim D' (Kp + 1) = NN)
    {f : (Fin NN → ℝ) → ℝ} (hf : Continuous f)
    (hf_loc : ∀ z z' : Fin NN → ℝ,
      (∀ i : Fin NN, i.val < D' (Kp + 1) → z i = z' i) → f z = f z')
    (hf_lip : ∀ z z' : Fin NN → ℝ, (∀ i, z i ∈ Set.Icc a b) → (∀ i, z' i ∈ Set.Icc a b) →
      |f z - f z'| ≤ L * Real.sqrt (∑ i, (z i - z' i) ^ 2)) :
    ∃ G : (Fin (D' (Kp + 1)) → ℝ) → ℝ, Continuous G ∧
      (∀ y y' : Fin (D' (Kp + 1)) → ℝ, (∀ i, y i ∈ Set.Icc a b) →
        (∀ i, y' i ∈ Set.Icc a b) →
        |G y - G y'| ≤ L * Real.sqrt (∑ i, (y i - y' i) ^ 2)) ∧
      ∀ z : Fin NN → ℝ, f z = G (flatHead D' (Kp + 1) (fun i ↦ z (e i))) := by
  have h1 : flatDim D' (Kp + 1) = D' (Kp + 1) + flatDim D' Kp := rfl
  have hsplit : NN = D' (Kp + 1) + (NN - D' (Kp + 1)) := by omega
  have ha_mem : ∀ _ : Fin (NN - D' (Kp + 1)), a ∈ Set.Icc a b := fun _ ↦ ⟨le_rfl, hab⟩
  refine ⟨fun y ↦ f (fun i ↦
    Fin.append y (fun _ : Fin (NN - D' (Kp + 1)) ↦ a) (Fin.cast hsplit i)), ?_, ?_, ?_⟩
  · exact hf.comp (continuous_pi fun i ↦
      continuous_append_apply_left (fun _ : Fin (NN - D' (Kp + 1)) ↦ a) (Fin.cast hsplit i))
  · intro y y' hy hy'
    have h := hf_lip
      (fun i ↦ Fin.append y (fun _ : Fin (NN - D' (Kp + 1)) ↦ a) (Fin.cast hsplit i))
      (fun i ↦ Fin.append y' (fun _ : Fin (NN - D' (Kp + 1)) ↦ a) (Fin.cast hsplit i))
      (fun i ↦ append_apply_mem_Icc hy ha_mem (Fin.cast hsplit i))
      (fun i ↦ append_apply_mem_Icc hy' ha_mem (Fin.cast hsplit i))
    rw [sum_sq_append_cast_left hsplit y y' (fun _ : Fin (NN - D' (Kp + 1)) ↦ a)] at h
    exact h
  · intro z
    refine hf_loc z _ fun i hi ↦ ?_
    change z i = Fin.append (flatHead D' (Kp + 1) (fun i' ↦ z (e i')))
      (fun _ : Fin (NN - D' (Kp + 1)) ↦ a) (Fin.cast hsplit i)
    rw [append_cast_apply_of_lt hsplit _ _ i hi]
    exact (flatHead_reindex_apply_of_val D' Kp z e he ⟨i.val, hi⟩ i rfl).symm

/-- **A function that reads the last coordinates is a function of the outermost layer.** For
    a relabelling `e` of the flat box of a chain `D'` of the layers `0, …, K` that keeps the
    position of every coordinate, a continuous function `g` of the relabelled box that reads the
    last `D' 0` coordinates alone and is `L`-Lipschitz on the box is a continuous `L`-Lipschitz
    function of the outermost layer of the flat vector. -/
theorem exists_outer_rep {D' : ℕ → ℕ} (K : ℕ) {NN : ℕ} {a b L : ℝ} (hab : a ≤ b)
    (e : Fin (flatDim D' K) → Fin NN) (he : ∀ i, (e i).val = i.val)
    (hN : flatDim D' K = NN)
    {g : (Fin NN → ℝ) → ℝ} (hg : Continuous g)
    (hg_loc : ∀ z z' : Fin NN → ℝ,
      (∀ i : Fin NN, NN ≤ i.val + D' 0 → z i = z' i) → g z = g z')
    (hg_lip : ∀ z z' : Fin NN → ℝ, (∀ i, z i ∈ Set.Icc a b) → (∀ i, z' i ∈ Set.Icc a b) →
      |g z - g z'| ≤ L * Real.sqrt (∑ i, (z i - z' i) ^ 2)) :
    ∃ H : (Fin (D' 0) → ℝ) → ℝ, Continuous H ∧
      (∀ x x' : Fin (D' 0) → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
        |H x - H x'| ≤ L * Real.sqrt (∑ i, (x i - x' i) ^ 2)) ∧
      ∀ z : Fin NN → ℝ, g z = H (flatOuter D' K (fun i ↦ z (e i))) := by
  have hq : D' 0 ≤ flatDim D' K := flatDim_zero_le D' K
  have hsplit : NN = (NN - D' 0) + D' 0 := by omega
  have ha_mem : ∀ _ : Fin (NN - D' 0), a ∈ Set.Icc a b := fun _ ↦ ⟨le_rfl, hab⟩
  refine ⟨fun x ↦ g (fun i ↦
    Fin.append (fun _ : Fin (NN - D' 0) ↦ a) x (Fin.cast hsplit i)), ?_, ?_, ?_⟩
  · exact hg.comp (continuous_pi fun i ↦
      continuous_append_apply_right (fun _ : Fin (NN - D' 0) ↦ a) (Fin.cast hsplit i))
  · intro x x' hx hx'
    have h := hg_lip
      (fun i ↦ Fin.append (fun _ : Fin (NN - D' 0) ↦ a) x (Fin.cast hsplit i))
      (fun i ↦ Fin.append (fun _ : Fin (NN - D' 0) ↦ a) x' (Fin.cast hsplit i))
      (fun i ↦ append_apply_mem_Icc ha_mem hx (Fin.cast hsplit i))
      (fun i ↦ append_apply_mem_Icc ha_mem hx' (Fin.cast hsplit i))
    rw [sum_sq_append_cast_right hsplit x x' (fun _ : Fin (NN - D' 0) ↦ a)] at h
    exact h
  · intro z
    refine hg_loc z _ fun i hi ↦ ?_
    have hilt := i.isLt
    have hge : NN - D' 0 ≤ i.val := by omega
    have hlt : i.val - (NN - D' 0) < D' 0 := by omega
    change z i = Fin.append (fun _ : Fin (NN - D' 0) ↦ a)
      (flatOuter D' K (fun i' ↦ z (e i'))) (Fin.cast hsplit i)
    rw [append_cast_apply_of_ge hsplit _ _ i hge hlt]
    refine (flatOuter_reindex_apply_of_val D' K z e he ⟨i.val - (NN - D' 0), hlt⟩ i ?_).symm
    change i.val = flatDim D' K - D' 0 + (i.val - (NN - D' 0))
    omega

/-! ## Section 4. The decay of the covariance by the positions of the coordinates -/

/-- The bound of a difference of a term and a product, carried along three equalities. -/
theorem abs_sub_mul_le_of_eq (X Y Z X' Y' Z' C : ℝ) (h1 : X = X') (h2 : Y = Y') (h3 : Z = Z')
    (hC : |X - Y * Z| ≤ C) : |X' - Y' * Z'| ≤ C := by
  rw [← h1, ← h2, ← h3]
  exact hC

/-- **THE DECAY OF THE COVARIANCE BY POSITIONS.** On a flat chain of the layers
    `0, …, j + (n + 1) + 1 + rc`, midpoint convex with the modulus `κ`, whose couplings of
    neighbouring layers are cross-Lipschitz with the constant `ℓ`: a continuous function `f` of
    the flat box that reads the coordinates of the `rc + 1` innermost layers alone and a
    continuous function `g` that reads the coordinates of the `j + 1` outermost layers alone,
    `L_f`- and `L_g`-Lipschitz on the box, have a covariance of at most
    `(L_f ℓ chainSlopeConst κ ℓ 1 n / κ) L_g / κ` under the law of the chain. -/
theorem abs_boxCov_inner_outer_positions_le {D : ℕ → ℕ} {a b κ ℓ L_f L_g : ℝ}
    (hlt : a < b) (hκ : 0 < κ) (hℓ : 0 ≤ ℓ) (hLf : 0 ≤ L_f) (hLg : 0 ≤ L_g)
    {A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ}
    {B : ℝ → (Fin (D 0) → ℝ) → ℝ} {t : ℝ} (j n rc : ℕ)
    (hBc : Continuous (B t))
    (hAc : ∀ k < j + (n + 1) + 1 + rc,
      Continuous fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦ A k p.1 p.2)
    (hX : ∀ k < j + (n + 1) + 1, ∀ y y' : Fin (D (k + 1)) → ℝ, (∀ i, y i ∈ Set.Icc a b) →
      (∀ i, y' i ∈ Set.Icc a b) →
      ∀ x x' : Fin (D k) → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      |(A k y' x - A k y x) - (A k y' x' - A k y x')| ≤
        ℓ * Real.sqrt (∑ i : Fin (D (k + 1)), (y' i - y i) ^ 2) *
          Real.sqrt (∑ i : Fin (D k), (x i - x' i) ^ 2))
    {J : (Fin (D (j + (n + 1) + 1 + rc)) → ℝ) → ℝ} (hJ : Continuous J)
    (hfull : FlatChainConvex D a b κ A B t (j + (n + 1) + 1 + rc) J)
    {f g : (Fin (flatDim D (j + (n + 1) + 1 + rc)) → ℝ) → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hf_loc : ∀ z z' : Fin (flatDim D (j + (n + 1) + 1 + rc)) → ℝ,
      (∀ i : Fin (flatDim D (j + (n + 1) + 1 + rc)),
        i.val + flatDim D (j + (n + 1)) < flatDim D (j + (n + 1) + 1 + rc) → z i = z' i) →
      f z = f z')
    (hg_loc : ∀ z z' : Fin (flatDim D (j + (n + 1) + 1 + rc)) → ℝ,
      (∀ i : Fin (flatDim D (j + (n + 1) + 1 + rc)),
        flatDim D (j + (n + 1) + 1 + rc) ≤ i.val + flatDim D j → z i = z' i) →
      g z = g z')
    (hf_lip : ∀ z z' : Fin (flatDim D (j + (n + 1) + 1 + rc)) → ℝ,
      (∀ i, z i ∈ Set.Icc a b) → (∀ i, z' i ∈ Set.Icc a b) →
      |f z - f z'| ≤ L_f * Real.sqrt (∑ i, (z i - z' i) ^ 2))
    (hg_lip : ∀ z z' : Fin (flatDim D (j + (n + 1) + 1 + rc)) → ℝ,
      (∀ i, z i ∈ Set.Icc a b) → (∀ i, z' i ∈ Set.Icc a b) →
      |g z - g z'| ≤ L_g * Real.sqrt (∑ i, (z i - z' i) ^ 2)) :
    |boxCov (flatDim D (j + (n + 1) + 1 + rc)) a b
        (fun z ↦ J (flatHead D (j + (n + 1) + 1 + rc) z) +
          flatLayeredDensity D A B (j + (n + 1) + 1 + rc) t z) f g| ≤
      (L_f * ℓ * chainSlopeConst κ ℓ 1 n / κ) * L_g / κ := by
  have hd1 : flatDim (outerBlockDim (coalesceFatDim D (j + (n + 1)) rc) j) (n + 1 + 1) =
      flatDim (coalesceFatDim D (j + (n + 1)) rc) (j + (n + 1) + 1) :=
    flatDim_outerBlock (coalesceFatDim D (j + (n + 1)) rc) j (n + 2)
  have hd2 : flatDim (coalesceFatDim D (j + (n + 1)) rc) (j + (n + 1) + 1) =
      coalesceFatDim D (j + (n + 1)) rc (j + (n + 1) + 1) +
        flatDim (coalesceFatDim D (j + (n + 1)) rc) (j + (n + 1)) := rfl
  have hd3 : coalesceFatDim D (j + (n + 1)) rc (j + (n + 1) + 1) =
      coreBlockDim D (j + (n + 1) + 1) rc := coalesceFatDim_head_eq D (j + (n + 1)) rc
  have hd4 : flatDim (coalesceFatDim D (j + (n + 1)) rc) (j + (n + 1)) =
      flatDim D (j + (n + 1)) := flatDim_coalesceFatDim_of_le D (j + (n + 1)) rc le_rfl
  have hd5 : coreBlockDim D (j + (n + 1) + 1) rc + flatDim D (j + (n + 1)) =
      flatDim D (j + (n + 1) + 1 + rc) := coreBlockDim_add_flatDim D (j + (n + 1)) rc
  have hd6 : flatDim (coalesceFatDim D (j + (n + 1)) rc) j = flatDim D j :=
    flatDim_coalesceFatDim_of_le D (j + (n + 1)) rc (by omega)
  have hN : flatDim (outerBlockDim (coalesceFatDim D (j + (n + 1)) rc) j) (n + 1 + 1) =
      flatDim D (j + (n + 1) + 1 + rc) := by
    rw [hd1, hd2, hd3, hd4, hd5]
  have he : ∀ i : Fin (flatDim (outerBlockDim (coalesceFatDim D (j + (n + 1)) rc) j)
      (n + 1 + 1)),
      (coalesceFatEquiv D (j + (n + 1)) rc
        (outerBlockEquiv (coalesceFatDim D (j + (n + 1)) rc) j (n + 2) i)).val = i.val :=
    fun _ ↦ rfl
  have hf_loc' : ∀ z z' : Fin (flatDim D (j + (n + 1) + 1 + rc)) → ℝ,
      (∀ i : Fin (flatDim D (j + (n + 1) + 1 + rc)),
        i.val < outerBlockDim (coalesceFatDim D (j + (n + 1)) rc) j (n + 1 + 1) →
        z i = z' i) → f z = f z' := by
    intro z z' h
    refine hf_loc z z' fun i hi ↦ h i ?_
    change i.val < coalesceFatDim D (j + (n + 1)) rc (j + (n + 1) + 1)
    omega
  have hg_loc' : ∀ z z' : Fin (flatDim D (j + (n + 1) + 1 + rc)) → ℝ,
      (∀ i : Fin (flatDim D (j + (n + 1) + 1 + rc)),
        flatDim D (j + (n + 1) + 1 + rc) ≤
          i.val + outerBlockDim (coalesceFatDim D (j + (n + 1)) rc) j 0 → z i = z' i) →
      g z = g z' := by
    intro z z' h
    refine hg_loc z z' fun i hi ↦ h i ?_
    change flatDim D (j + (n + 1) + 1 + rc) ≤
      i.val + flatDim (coalesceFatDim D (j + (n + 1)) rc) j
    omega
  obtain ⟨Gc, hGc, hGlip, hGrep⟩ := exists_head_rep (n + 1) hlt.le
    (fun i ↦ coalesceFatEquiv D (j + (n + 1)) rc
      (outerBlockEquiv (coalesceFatDim D (j + (n + 1)) rc) j (n + 2) i)) he hN hf hf_loc'
    hf_lip
  obtain ⟨Hc, hHc, hHlip, hHrep⟩ := exists_outer_rep (n + 1 + 1) hlt.le
    (fun i ↦ coalesceFatEquiv D (j + (n + 1)) rc
      (outerBlockEquiv (coalesceFatDim D (j + (n + 1)) rc) j (n + 2) i)) he hN hg hg_loc'
    hg_lip
  have key := abs_boxCov_fatCore_outerBlock_le hlt hκ hℓ hLf hLg (A := A) (B := B) (t := t)
    j n rc hBc hAc hX hJ hfull (G_core := Gc) hGc hGlip (H := Hc) hHc hHlip
  have e1 : (fun z : Fin (flatDim D (j + (n + 1) + 1 + rc)) → ℝ ↦
      Gc (flatHead (outerBlockDim (coalesceFatDim D (j + (n + 1)) rc) j) (n + 2)
          (fun i ↦ z (coalesceFatEquiv D (j + (n + 1)) rc
            (outerBlockEquiv (coalesceFatDim D (j + (n + 1)) rc) j (n + 2) i)))) *
        Hc (flatOuter (outerBlockDim (coalesceFatDim D (j + (n + 1)) rc) j) (n + 2)
          (fun i ↦ z (coalesceFatEquiv D (j + (n + 1)) rc
            (outerBlockEquiv (coalesceFatDim D (j + (n + 1)) rc) j (n + 2) i))))) =
      fun z ↦ f z * g z := by
    funext z
    rw [hGrep z, hHrep z]
  have e2 : (fun z : Fin (flatDim D (j + (n + 1) + 1 + rc)) → ℝ ↦
      Gc (flatHead (outerBlockDim (coalesceFatDim D (j + (n + 1)) rc) j) (n + 2)
          (fun i ↦ z (coalesceFatEquiv D (j + (n + 1)) rc
            (outerBlockEquiv (coalesceFatDim D (j + (n + 1)) rc) j (n + 2) i))))) = f :=
    funext fun z ↦ (hGrep z).symm
  have e3 : (fun z : Fin (flatDim D (j + (n + 1) + 1 + rc)) → ℝ ↦
      Hc (flatOuter (outerBlockDim (coalesceFatDim D (j + (n + 1)) rc) j) (n + 2)
          (fun i ↦ z (coalesceFatEquiv D (j + (n + 1)) rc
            (outerBlockEquiv (coalesceFatDim D (j + (n + 1)) rc) j (n + 2) i))))) = g :=
    funext fun z ↦ (hHrep z).symm
  unfold boxCov
  exact abs_sub_mul_le_of_eq _ _ _ _ _ _ _
    (congrArg (boxProbExpect (flatDim D (j + (n + 1) + 1 + rc)) a b
      (fun z ↦ J (flatHead D (j + (n + 1) + 1 + rc) z) +
        flatLayeredDensity D A B (j + (n + 1) + 1 + rc) t z)) e1)
    (congrArg (boxProbExpect (flatDim D (j + (n + 1) + 1 + rc)) a b
      (fun z ↦ J (flatHead D (j + (n + 1) + 1 + rc) z) +
        flatLayeredDensity D A B (j + (n + 1) + 1 + rc) t z)) e2)
    (congrArg (boxProbExpect (flatDim D (j + (n + 1) + 1 + rc)) a b
      (fun z ↦ J (flatHead D (j + (n + 1) + 1 + rc) z) +
        flatLayeredDensity D A B (j + (n + 1) + 1 + rc) t z)) e3)
    key

/-! ## Section 5. The same on the chart of a clean punctured ring group -/

/-- **THE DECAY OF THE COVARIANCE ON THE CHART OF A CLEAN PUNCTURED RING GROUP, AT A SHARPNESS
    OF THE ORDER ONE.** For a group with `SharpChartConvexity`, on the ring group of the shells
    `0, …, j + (n + 1) + 1 + (rc + 1)` at one clean exterior: a continuous function `f` of the
    flat box of the shells that reads the coordinates of the `rc + 2` innermost shells alone and
    a continuous function `g` that reads those of the `j + 1` outermost shells alone, `L_f`- and
    `L_g`-Lipschitz on the box, read on the regional chart, have a covariance of at most
    `(L_f ℓ_c chainSlopeConst κ ℓ_c 1 n / κ) L_g / κ` under the chart law. -/
theorem puncturedChartLaw_boxCov_inner_outer_le_sharp
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (hS : SharpChartConvexity L) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      r_0 ≤ 1 / 100 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (r_in j n rc : ℕ) (H : Finset (Site4D Nc))
        {a_ker β r_sf r_plaq r_align L_f L_g : ℝ}
        (W_bg : NonTreeIn4D Nc Nf hNf
          (puncturedAnnulus4D z₀ r_in (j + (n + 1) + 1 + (rc + 1)) H) → G)
        (W_out : NonTreeOut4D Nc Nf hNf
          (puncturedAnnulus4D z₀ r_in (j + (n + 1) + 1 + (rc + 1)) H) → G)
        (V : Link4D Nc → G),
        0 < a_ker →
        a_ker ≤ 1 → 4 ≤ a_ker * β →
        0 < r_sf → 0 ≤ r_plaq → 0 ≤ r_align →
        Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_0 →
        2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf + r_plaq + r_align ≤
          a_ker / 10 ^ 18 →
        2 * r_align + 15 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤
          cleanCollarPathRadius L →
        (∀ p : Plaquette4D Nf,
            fineBlock4D hNf p.1 ∈
              regCollarBlocks Nc 1
                (puncturedAnnulus4D z₀ r_in (j + (n + 1) + 1 + (rc + 1)) H) →
            frobNorm ((plaquetteHolonomy4D
              (nonTreeBgToGroupField L (patchNonTree hNf
                (puncturedAnnulus4D z₀ r_in (j + (n + 1) + 1 + (rc + 1)) H) W_bg W_out))
                p).1.1 - 1) ≤
              2 * r_plaq) →
        (∀ ℓ ∈ regActiveCoarseLinks Nc
            (puncturedAnnulus4D z₀ r_in (j + (n + 1) + 1 + (rc + 1)) H),
            ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
              frobNorm ((((stapledPathHolonomy
                (nonTreeBgToGroupField L (patchNonTree hNf
                  (puncturedAnnulus4D z₀ r_in (j + (n + 1) + 1 + (rc + 1)) H) W_bg W_out))
                  ℓ η σ)⁻¹ *
                carrierOnto L (V ℓ)).1.1) - 1) ≤ 2 * r_align) →
        let D := puncturedShellDim4D L hNf z₀ r_in (j + (n + 1) + 1 + (rc + 1)) H
        let κ := kappaSharpChart L a_ker β
        let ℓ_c := annulusCleanCrossConst L (a_ker * β) β
        ∀ {f g : (Fin (flatDim D (j + (n + 1) + 1 + (rc + 1))) → ℝ) → ℝ},
          Continuous f → Continuous g → 0 ≤ L_f → 0 ≤ L_g →
          (∀ z z' : Fin (flatDim D (j + (n + 1) + 1 + (rc + 1))) → ℝ,
            (∀ i : Fin (flatDim D (j + (n + 1) + 1 + (rc + 1))),
              i.val + flatDim D (j + (n + 1)) < flatDim D (j + (n + 1) + 1 + (rc + 1)) →
              z i = z' i) →
            f z = f z') →
          (∀ z z' : Fin (flatDim D (j + (n + 1) + 1 + (rc + 1))) → ℝ,
            (∀ i : Fin (flatDim D (j + (n + 1) + 1 + (rc + 1))),
              flatDim D (j + (n + 1) + 1 + (rc + 1)) ≤ i.val + flatDim D j → z i = z' i) →
            g z = g z') →
          (∀ z z' : Fin (flatDim D (j + (n + 1) + 1 + (rc + 1))) → ℝ,
            (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) → (∀ i, z' i ∈ Set.Icc (-r_sf) r_sf) →
            |f z - f z'| ≤ L_f * Real.sqrt (∑ i, (z i - z' i) ^ 2)) →
          (∀ z z' : Fin (flatDim D (j + (n + 1) + 1 + (rc + 1))) → ℝ,
            (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) → (∀ i, z' i ∈ Set.Icc (-r_sf) r_sf) →
            |g z - g z'| ≤ L_g * Real.sqrt (∑ i, (z i - z' i) ^ 2)) →
          let e := puncturedChartEquivFlatDim L hNf z₀ r_in (j + (n + 1) + 1 + (rc + 1)) H
          let N_ch := regBlockFibreDim L hNf
            (puncturedAnnulus4D z₀ r_in (j + (n + 1) + 1 + (rc + 1)) H)
          let chart := regStapledChartNegLogDensity L hNf
            (puncturedAnnulus4D z₀ r_in (j + (n + 1) + 1 + (rc + 1)) H)
            (a_ker * β) β W_bg W_out V
          |boxCov N_ch (-r_sf) r_sf chart (fun x ↦ f (fun i ↦ x (e.symm i)))
              (fun x ↦ g (fun i ↦ x (e.symm i)))| ≤
            (L_f * ℓ_c * chainSlopeConst κ ℓ_c 1 n / κ) * L_g / κ := by
  obtain ⟨r₁, hr₁_pos, hr₁_lt, hr₁_100, hflat⟩ := puncturedChart_flatChainConvex_sharp L hS
  obtain ⟨r₂, hr₂_pos, -, -, hconv_thm⟩ := hS
  refine ⟨min r₁ r₂, lt_min hr₁_pos hr₂_pos, (min_le_left _ _).trans_lt hr₁_lt,
    (min_le_left _ _).trans hr₁_100, ?_⟩
  intro Nc Nf _ _ hNf z₀ r_in j n rc H a_ker β r_sf r_plaq r_align L_f L_g W_bg W_out V
    ha_pos ha_one ha4 hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap hplaq_col halign_act
    D κ ℓ_c f g hf hg hLf hLg hf_loc hg_loc hf_lip hg_lip e N_ch chart
  have hrm₁ := hrm_le.trans (min_le_left r₁ r₂)
  have hrm₂ := hrm_le.trans (min_le_right r₁ r₂)
  obtain ⟨hκ_pos, hℓ_nn, hB_c, hJ_c, hA_c, hfull, hX⟩ :=
    hflat hNf z₀ r_in (j + (n + 1) + 1 + rc) H W_bg W_out V ha_pos ha_one ha4 hrsf_pos hrplaq
      hralign hrm₁ hr_cap hcollar_cap hplaq_col halign_act
  obtain ⟨-, hW_c, -⟩ := hconv_thm hNf
    (puncturedAnnulus4D z₀ r_in (j + (n + 1) + 1 + (rc + 1)) H) W_bg W_out V
    ha_pos ha_one ha4 hrsf_pos.le hrplaq hralign hrm₂ hplaq_col halign_act hr_cap
  have hlt : -r_sf < r_sf := by linarith
  have key : ∀ q : (Fin (flatDim D (j + (n + 1) + 1 + (rc + 1))) → ℝ) → ℝ, Continuous q →
      boxProbExpect N_ch (-r_sf) r_sf chart (fun x ↦ q (fun i ↦ x (e.symm i))) =
        boxProbExpect (flatDim D (j + (n + 1) + 1 + (rc + 1))) (-r_sf) r_sf
          (fun z ↦ puncturedInnerPot L hNf z₀ r_in (j + (n + 1) + 1 + (rc + 1)) H
              (a_ker * β) β W_bg W_out V (flatHead D (j + (n + 1) + 1 + (rc + 1)) z) +
            flatLayeredDensity D
              (puncturedLayerCoupling L hNf z₀ r_in (j + (n + 1) + 1 + (rc + 1)) H
                (a_ker * β) β W_bg W_out V)
              (fun _ ↦ puncturedOuterPot L hNf z₀ r_in (j + (n + 1) + 1 + (rc + 1)) H
                (a_ker * β) β W_bg W_out V) (j + (n + 1) + 1 + (rc + 1)) 0 z) q := by
    intro q hq
    have hφ_c : Continuous fun x : Fin N_ch → ℝ ↦ q (fun i ↦ x (e.symm i)) :=
      hq.comp (continuous_pi fun i ↦ continuous_apply (e.symm i))
    have hrw := boxProbExpect_punctured_eq_flatLayered L hNf z₀ r_in
      (j + (n + 1) + 1 + (rc + 1)) H hrsf_pos (a_ker * β) β W_bg W_out V hW_c hφ_c
    have hcomp : (fun z : Fin (flatDim D (j + (n + 1) + 1 + (rc + 1))) → ℝ ↦
        q (fun i ↦ z (e (e.symm i)))) = q := by
      funext z
      congr 1
      funext i
      exact congrArg z (e.apply_symm_apply i)
    exact hrw.trans (congrArg (fun q' ↦
      boxProbExpect (flatDim D (j + (n + 1) + 1 + (rc + 1))) (-r_sf) r_sf
        (fun z ↦ puncturedInnerPot L hNf z₀ r_in (j + (n + 1) + 1 + (rc + 1)) H
            (a_ker * β) β W_bg W_out V (flatHead D (j + (n + 1) + 1 + (rc + 1)) z) +
          flatLayeredDensity D
            (puncturedLayerCoupling L hNf z₀ r_in (j + (n + 1) + 1 + (rc + 1)) H
              (a_ker * β) β W_bg W_out V)
            (fun _ ↦ puncturedOuterPot L hNf z₀ r_in (j + (n + 1) + 1 + (rc + 1)) H
              (a_ker * β) β W_bg W_out V) (j + (n + 1) + 1 + (rc + 1)) 0 z) q') hcomp)
  have hA := abs_boxCov_inner_outer_positions_le hlt hκ_pos hℓ_nn hLf hLg
    (A := puncturedLayerCoupling L hNf z₀ r_in (j + (n + 1) + 1 + (rc + 1)) H
      (a_ker * β) β W_bg W_out V)
    (B := fun _ ↦ puncturedOuterPot L hNf z₀ r_in (j + (n + 1) + 1 + (rc + 1)) H
      (a_ker * β) β W_bg W_out V) (t := 0) j n (rc + 1) hB_c hA_c
    (fun k hk ↦ hX k (by omega)) hJ_c hfull hf hg hf_loc hg_loc hf_lip hg_lip
  have E1 := key (fun z ↦ f z * g z) (hf.mul hg)
  have E2 := key f hf
  have E3 := key g hg
  unfold boxCov at hA
  unfold boxCov
  exact abs_sub_mul_le_of_eq _ _ _ _ _ _ _ E1.symm E2.symm E3.symm hA

end

end Aperanton.CovarianceOfInnerAndOuterPickupsOfAFlatChainAndOfTheChartOfACleanRingGroup4D
