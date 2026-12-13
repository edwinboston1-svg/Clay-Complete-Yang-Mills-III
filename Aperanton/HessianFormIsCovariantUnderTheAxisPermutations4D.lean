/-
  Aperanton.HessianFormIsCovariantUnderTheAxisPermutations4D
  Parts (d1), (d2) of the rung tool, the symmetry on the Hessian form: with a plaquette
  function unchanged by the inverse and any weight of the fine field, the Hessian form of the
  integrated slice, its kernel, its cross kernels and its stiffness tensors on the tori `Nf`,
  `Nc` at permuted indices are those of the permuted tori with the weight read through the
  permutation.
-/
import Aperanton.StapledKernelIsCovariantUnderTheAxisPermutations4D
import Aperanton.FourByFourSymbolOfTheHessianFormOnPlaneWaveLinkFieldsAndItsTransversality4D

set_option linter.style.header false

/-!
# The Hessian form is covariant under the axis permutations

Root 1070 carries the stapled kernel through an axis permutation. The kernel force sum is a
sum of link actions, so it is covariant by the same statement; with the axis permutations of
Wilson's expectation the fibre mean at the unit coarse field is covariant, and the Hessian
form is built from four such means.

* `HFP0` (`permLinkConfig_apply_inv`, `permLinkConfig_const`, `permLinkConfig_real_mul`,
  `linkDelta_permLinkConfig`). The permuted field at any link, of a constant field, of a
  product of real link fields and of the field of one link.
* `HFP1` (`forceSum_permLinkConfig`, `softFibreMean_permLinkConfig`,
  `softFibreMean_unitKernel_permLinkConfig`). THE FORCE SUM AND THE FIBRE MEAN ARE COVARIANT.
* `HFP2` (`hessFormW_permLinkConfig`, `hessKernelW_permLinkConfig`,
  `crossKernel_hessKernelW_permLinkConfig`,
  `stiffTensor_crossKernel_hessKernelW_permLinkConfig`). THE HESSIAN FORM, ITS KERNEL, ITS
  CROSS KERNELS AND ITS STIFFNESS TENSORS ARE COVARIANT UNDER THE AXIS PERMUTATIONS: at the
  indices `σ μ'`, `σ ν`, `σ α`, `σ γ` on the tori `Nf`, `Nc` they are those of the permuted
  tori at `μ'`, `ν`, `α`, `γ`, with the weight read through the permutation.
-/

set_option autoImplicit false

namespace Aperanton.HessianFormIsCovariantUnderTheAxisPermutations4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.FineFibreGaussianShift4D
open Aperanton.Peristrophe
open Aperanton.EndpointHoleRemovalAndPuncturedEquipartitionPeierls4D
open Aperanton.FibreMeanSecondResponseToACoarseLinkIsAThirdCumulant4D
open Aperanton.SecondDifferenceCeilingAtAMinimumBoundsTheRise4D
open Aperanton.MixedSecondDifferenceOfTheIntegratedSliceIsAFibreCovariance4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.KillingBasisForceIdentity4D
open Aperanton.WardIdentityOfTheIntegratedSliceLayerTurnsAndFibreCovariance4D
open Aperanton.GaugeNullFormOnLinkFieldsHasNoMassTerm4D
open Aperanton.HessianOfTheIntegratedSliceAlongAOneParameterSubgroupIsGaugeNull4D
open Aperanton.HessianKernelOfTheIntegratedSliceOnProfilesOfOneDirection4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.HessianOfTheIntegratedSliceUnderAnyGaugeInvariantFineWeight4D

open Aperanton.ProfileFormOfTheIntegratedSliceAtEveryRungOfTheLadder4D
open Aperanton.SymbolOfTheHessianFormOnPlaneWavesAndFourthMomentRemainder4D
open Aperanton.FourByFourSymbolOfTheHessianFormOnPlaneWaveLinkFieldsAndItsTransversality4D
open Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.StapledKernelIsCovariantUnderTheAxisPermutations4D

noncomputable section

/-! ## Section 0 (`HFP0`). Permuted fields -/

/-- **`HFP0` (`permLinkConfig_apply_inv`).** The permuted field at any link. -/
theorem permLinkConfig_apply_inv (G : Type*) [MeasurableSpace G] {N : Fin 4 → ℕ}
    (σ : Equiv.Perm (Fin 4)) (U : Link4D (N ∘ σ) → G) (y : Site4D N) (μ : Fin 4) :
    permLinkConfig G σ U (y, μ) = U (permSitePull σ y, σ⁻¹ μ) := by
  have h := permLinkConfig_apply G σ U y (σ⁻¹ μ)
  have hμ : σ (σ⁻¹ μ) = μ := by simp
  rw [hμ] at h
  exact h

/-- **`HFP0` (`permLinkConfig_const`).** A constant field is unchanged. -/
theorem permLinkConfig_const (G : Type*) [MeasurableSpace G] {N : Fin 4 → ℕ}
    (σ : Equiv.Perm (Fin 4)) (c : G) :
    permLinkConfig G (N := N) σ (fun _ ↦ c) = fun _ ↦ c := by
  funext ℓ
  obtain ⟨y, μ⟩ := ℓ
  exact permLinkConfig_apply_inv G σ (fun _ ↦ c) y μ

/-- **`HFP0` (`permLinkConfig_real_mul`).** The permuted product of two real link fields. -/
theorem permLinkConfig_real_mul {N : Fin 4 → ℕ} (σ : Equiv.Perm (Fin 4))
    (X Y : Link4D (N ∘ σ) → ℝ) :
    permLinkConfig ℝ σ (fun ℓ ↦ X ℓ * Y ℓ) =
      fun ℓ ↦ permLinkConfig ℝ σ X ℓ * permLinkConfig ℝ σ Y ℓ := by
  funext ℓ
  obtain ⟨y, μ⟩ := ℓ
  rw [permLinkConfig_apply_inv, permLinkConfig_apply_inv, permLinkConfig_apply_inv]

/-- **`HFP0` (`linkDelta_permLinkConfig`).** The permuted field of one link is the field of
    the permuted link. -/
theorem linkDelta_permLinkConfig {N : Fin 4 → ℕ} (σ : Equiv.Perm (Fin 4)) (y : Site4D N)
    (μ : Fin 4) :
    permLinkConfig ℝ σ (linkDelta ((permSitePull σ y, μ) : Link4D (N ∘ σ))) =
      linkDelta ((y, σ μ) : Link4D N) := by
  funext ℓ
  obtain ⟨y', μ'⟩ := ℓ
  rw [permLinkConfig_apply_inv]
  unfold linkDelta
  simp [Equiv.symm_apply_eq]

/-! ## Section 1 (`HFP1`). The kernel forces and the fibre mean -/

/-- **`HFP1` (`forceSum_permLinkConfig`).** THE FORCE SUM IS COVARIANT: at the permuted
    weights and the permuted fine field it is the force sum of the permuted tori. -/
theorem forceSum_permLinkConfig (G : Type*) [Group G] [MeasurableSpace G]
    {Nc Nf : Fin 4 → ℕ} (σ : Equiv.Perm (Fin 4)) [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero ((Nc ∘ σ) μ)] (r : G → ℝ) (a : ℝ) (X : Link4D (Nc ∘ σ) → ℝ)
    (U : Link4D (Nf ∘ σ) → G) :
    forceSum (Nf := Nf) (Nc := Nc) r a (permLinkConfig ℝ σ X) (permLinkConfig G σ U) =
      forceSum (Nf := Nf ∘ σ) (Nc := Nc ∘ σ) r a X U := by
  unfold forceSum
  have h := Equiv.sum_comp ((permSitePull (N := Nc) σ).symm.prodCongr σ)
    (fun ℓ : Link4D Nc ↦
      permLinkConfig ℝ σ X ℓ * stapledLinkAct r a (permLinkConfig G σ U) ℓ 1)
  rw [← h]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  obtain ⟨x, μ⟩ := ℓ
  have he : ((permSitePull (N := Nc) σ).symm.prodCongr σ) (x, μ) =
      ((permSitePull (N := Nc) σ).symm x, σ μ) := rfl
  rw [he, stapledLinkAct_permLinkConfig, permLinkConfig_apply, Equiv.apply_symm_apply]

/-- **`HFP1` (`softFibreMean_permLinkConfig`).** The fibre mean on a torus is the fibre mean
    on the permuted torus of the weight and the observable read through the permutation. -/
theorem softFibreMean_permLinkConfig (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {N : Fin 4 → ℕ} (σ : Equiv.Perm (Fin 4))
    [∀ μ, NeZero (N μ)] [∀ μ, NeZero ((N ∘ σ) μ)] {s : G → ℝ}
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) (κ F : (Link4D N → G) → ℝ) :
    softFibreMean G s β κ F =
      softFibreMean G s β (N := N ∘ σ) (fun U ↦ κ (permLinkConfig G σ U))
        (fun U ↦ F (permLinkConfig G σ U)) := by
  have h1 : ymExpect4D G s β (N ∘ σ)
        (fun U ↦ κ (permLinkConfig G σ U) * F (permLinkConfig G σ U)) =
      ymExpect4D G s β N (fun U ↦ κ U * F U) :=
    ymExpect4D_perm_axes G hs_inv β N σ (fun U ↦ κ U * F U)
  have h2 : ymExpect4D G s β (N ∘ σ) (fun U ↦ κ (permLinkConfig G σ U)) =
      ymExpect4D G s β N κ :=
    ymExpect4D_perm_axes G hs_inv β N σ κ
  change ymExpect4D G s β N (fun U ↦ κ U * F U) / ymExpect4D G s β N κ =
    ymExpect4D G s β (N ∘ σ)
        (fun U ↦ κ (permLinkConfig G σ U) * F (permLinkConfig G σ U)) /
      ymExpect4D G s β (N ∘ σ) (fun U ↦ κ (permLinkConfig G σ U))
  rw [h1, h2]

/-- **`HFP1` (`softFibreMean_unitKernel_permLinkConfig`).** The fibre mean at the unit coarse
    field with a weight `ω` is the fibre mean of the permuted tori with the weight and the
    observable read through the permutation. -/
theorem softFibreMean_unitKernel_permLinkConfig (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} (σ : Equiv.Perm (Fin 4))
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero ((Nc ∘ σ) μ)] [∀ μ, NeZero (Nf μ)]
    [∀ μ, NeZero ((Nf ∘ σ) μ)] {s : G → ℝ} (hs_inv : ∀ u : G, s u⁻¹ = s u) (a β : ℝ)
    (ω F : (Link4D Nf → G) → ℝ) :
    softFibreMean G s β
        (fun U ↦ ω U * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1)) F =
      softFibreMean G s β (N := Nf ∘ σ)
        (fun U ↦ ω (permLinkConfig G σ U) *
          stapledBlockKer G (Nf := Nf ∘ σ) (Nc := Nc ∘ σ) s a U (fun _ ↦ 1))
        (fun U ↦ F (permLinkConfig G σ U)) := by
  have hK : ∀ U : Link4D (Nf ∘ σ) → G,
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a (permLinkConfig G σ U) (fun _ ↦ 1) =
        stapledBlockKer G (Nf := Nf ∘ σ) (Nc := Nc ∘ σ) s a U (fun _ ↦ 1) := by
    intro U
    have h := stapledBlockKer_permLinkConfig G σ s a U (fun _ : Link4D (Nc ∘ σ) ↦ (1 : G))
    rw [permLinkConfig_const] at h
    exact h
  rw [softFibreMean_permLinkConfig G σ hs_inv β
    (fun U ↦ ω U * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1)) F]
  simp only [hK]

/-! ## Section 2 (`HFP2`). The Hessian form, its kernel and its stiffness tensors -/

/-- **`HFP2` (`hessFormW_permLinkConfig`).** THE HESSIAN FORM IS COVARIANT UNDER THE AXIS
    PERMUTATIONS: on the permuted link fields of the tori `Nf`, `Nc` with the weight `ω` it
    is the form of the permuted tori with the weight read through the permutation. -/
theorem hessFormW_permLinkConfig (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} (σ : Equiv.Perm (Fin 4))
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero ((Nc ∘ σ) μ)] [∀ μ, NeZero (Nf μ)]
    [∀ μ, NeZero ((Nf ∘ σ) μ)] {s : G → ℝ} (hs_inv : ∀ u : G, s u⁻¹ = s u) (a β : ℝ)
    (ω : (Link4D Nf → G) → ℝ) (R : OneParamRegular G s) (X Y : Link4D (Nc ∘ σ) → ℝ) :
    hessFormW G a β Nf ω R (permLinkConfig ℝ σ X) (permLinkConfig ℝ σ Y) =
      hessFormW G a β (Nf ∘ σ) (fun U ↦ ω (permLinkConfig G σ U)) R X Y := by
  have e1 := softFibreMean_unitKernel_permLinkConfig (Nc := Nc) G σ hs_inv a β ω
    (fun U ↦ forceSum R.s₁ a (permLinkConfig ℝ σ X) U *
      forceSum R.s₁ a (permLinkConfig ℝ σ Y) U)
  have e2 := softFibreMean_unitKernel_permLinkConfig (Nc := Nc) G σ hs_inv a β ω
    (forceSum (Nf := Nf) R.s₁ a (permLinkConfig ℝ σ X))
  have e3 := softFibreMean_unitKernel_permLinkConfig (Nc := Nc) G σ hs_inv a β ω
    (forceSum (Nf := Nf) R.s₁ a (permLinkConfig ℝ σ Y))
  have e4 := softFibreMean_unitKernel_permLinkConfig (Nc := Nc) G σ hs_inv a β ω
    (forceSum (Nf := Nf) R.s₂ a
      (fun ℓ ↦ permLinkConfig ℝ σ X ℓ * permLinkConfig ℝ σ Y ℓ))
  have hXY : (fun ℓ : Link4D Nc ↦ permLinkConfig ℝ σ X ℓ * permLinkConfig ℝ σ Y ℓ) =
      permLinkConfig ℝ σ (fun ℓ ↦ X ℓ * Y ℓ) := (permLinkConfig_real_mul σ X Y).symm
  unfold hessFormW
  rw [e1, e2, e3, e4, hXY]
  simp only [forceSum_permLinkConfig]

/-- **`HFP2` (`hessKernelW_permLinkConfig`).** THE KERNEL OF THE HESSIAN FORM IS COVARIANT:
    its entry at the links `(y, σ μ)`, `(y', σ ν)` is the entry of the permuted tori at the
    pulled links. -/
theorem hessKernelW_permLinkConfig (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} (σ : Equiv.Perm (Fin 4))
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero ((Nc ∘ σ) μ)] [∀ μ, NeZero (Nf μ)]
    [∀ μ, NeZero ((Nf ∘ σ) μ)] {s : G → ℝ} (hs_inv : ∀ u : G, s u⁻¹ = s u) (a β : ℝ)
    (ω : (Link4D Nf → G) → ℝ) (R : OneParamRegular G s) (y y' : Site4D Nc) (μ ν : Fin 4) :
    hessKernelW G a β Nf ω R ((y, σ μ) : Link4D Nc) (y', σ ν) =
      hessKernelW G a β (Nf ∘ σ) (fun U ↦ ω (permLinkConfig G σ U)) R
        ((permSitePull σ y, μ) : Link4D (Nc ∘ σ)) (permSitePull σ y', ν) := by
  unfold hessKernelW
  rw [← linkDelta_permLinkConfig σ y μ, ← linkDelta_permLinkConfig σ y' ν]
  exact hessFormW_permLinkConfig G σ hs_inv a β ω R _ _

/-- **`HFP2` (`crossKernel_hessKernelW_permLinkConfig`).** The cross kernel of the row `σ μ'`
    and the direction `σ ν` is the cross kernel of the permuted tori of the row `μ'` and the
    direction `ν` at the pulled site. -/
theorem crossKernel_hessKernelW_permLinkConfig (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} (σ : Equiv.Perm (Fin 4))
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero ((Nc ∘ σ) μ)] [∀ μ, NeZero (Nf μ)]
    [∀ μ, NeZero ((Nf ∘ σ) μ)] {s : G → ℝ} (hs_inv : ∀ u : G, s u⁻¹ = s u) (a β : ℝ)
    (ω : (Link4D Nf → G) → ℝ) (R : OneParamRegular G s) (μ' ν : Fin 4) (z : Site4D Nc) :
    crossKernel (hessKernelW G a β Nf ω R) (σ μ') (σ ν) z =
      crossKernel (hessKernelW G a β (Nf ∘ σ) (fun U ↦ ω (permLinkConfig G σ U)) R) μ' ν
        (permSitePull σ z) := by
  have h0 : permSitePull σ (0 : Site4D Nc) = (0 : Site4D (Nc ∘ σ)) := by
    funext b
    rfl
  unfold crossKernel
  rw [hessKernelW_permLinkConfig G σ hs_inv a β ω R 0 z μ' ν, h0]

/-- **`HFP2` (`stiffTensor_crossKernel_hessKernelW_permLinkConfig`).** THE STIFFNESS TENSORS
    ARE COVARIANT: the tensor of the cross kernel of the row `σ μ'` and the direction `σ ν`
    at the indices `σ α`, `σ γ` is the tensor of the permuted tori at `μ'`, `ν`, `α`, `γ`. -/
theorem stiffTensor_crossKernel_hessKernelW_permLinkConfig (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ}
    (σ : Equiv.Perm (Fin 4)) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero ((Nc ∘ σ) μ)]
    [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero ((Nf ∘ σ) μ)] {s : G → ℝ}
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (a β : ℝ) (ω : (Link4D Nf → G) → ℝ)
    (R : OneParamRegular G s) (μ' ν α γ : Fin 4) :
    stiffTensor (N := Nc) (crossKernel (hessKernelW G a β Nf ω R) (σ μ') (σ ν)) (σ α)
        (σ γ) =
      stiffTensor (N := Nc ∘ σ)
        (crossKernel (hessKernelW G a β (Nf ∘ σ) (fun U ↦ ω (permLinkConfig G σ U)) R)
          μ' ν) α γ := by
  unfold stiffTensor
  congr 1
  have h := Equiv.sum_comp (permSitePull (N := Nc) σ)
    (fun w : Site4D (Nc ∘ σ) ↦
      crossKernel (hessKernelW G a β (Nf ∘ σ) (fun U ↦ ω (permLinkConfig G σ U)) R) μ' ν w *
        centredCoord (w α) * centredCoord (w γ))
  rw [← h]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [crossKernel_hessKernelW_permLinkConfig G σ hs_inv a β ω R μ' ν z]
  simp only [permSitePull_apply]

end

end Aperanton.HessianFormIsCovariantUnderTheAxisPermutations4D
