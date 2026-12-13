/-
  Aperanton.StapledKernelIsCovariantUnderTheAxisPermutations4D
  Parts (d1), (d2) of the rung tool, the symmetry that makes the stiffness one number: the
  stapled block kernel is covariant under the permutations of the four axes (its 192 paths
  of a coarse link are carried onto one another), and so is the integrated slice with any
  weight of the fine field read through the permutation.
-/
import Aperanton.ProfileFormOfTheIntegratedSliceAtEveryRungOfTheLadder4D
import Aperanton.MonopoleFreeOpenCylinder4D

set_option linter.style.header false

/-!
# The stapled kernel is covariant under the axis permutations

The action of a coarse link in the stapled kernel is a sum over 192 fine paths: a face offset
`η` of the block (8 of them) and an order `τ` of the four transverse steps (24 of them). An
axis permutation `σ` carries the path `(η, τ)` of the link `(y, σ μ)` in the permuted field
onto the path `(η ∘ σ, σ⁻¹ τ)` of the pulled link, and both maps are bijections. With root
`ymExpect4D_perm_axes` for Wilson's weight the integrated slice is covariant.

* `SKP0` (`permSitePull_dblSite4D`, `permSitePull_blockSite4D`, `permSitePull_condStepSite`,
  `precompPerm`). The doubled sites, the sites of a block and the conditional steps under the
  pullback of an axis permutation.
* `SKP1` (`condStepHol_permLinkConfig`, `fwdTransPath_permLinkConfig`,
  `longTwoStep_permLinkConfig`, `stapledPathHolonomy_permLinkConfig`). THE PATHS: the path
  `(η, τ)` of the coarse link `(y, σ μ)` in the permuted field is the path `(η ∘ σ, σ⁻¹ τ)`
  of the pulled link.
* `SKP2` (`stapledLinkAct_permLinkConfig`, `stapledLinkKer_permLinkConfig`,
  `stapledBlockKer_permLinkConfig`). THE STAPLED BLOCK KERNEL IS COVARIANT UNDER THE AXIS
  PERMUTATIONS, for every plaquette function and sharpness.
* `SKP3` (`ymExpect4D_weight_mul_stapledBlockKer_permLinkConfig`,
  `ymExpect4D_stapledBlockKer_permLinkConfig`). THE INTEGRATED SLICE IS COVARIANT: for a
  plaquette function with `s u⁻¹ = s u` and any weight of the fine field.
-/

set_option autoImplicit false

namespace Aperanton.StapledKernelIsCovariantUnderTheAxisPermutations4D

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

open Aperanton.MonopoleFreeOpenCylinder4D

noncomputable section

/-! ## Section 0 (`SKP0`). Sites, offsets and steps under an axis permutation -/

/-- **`SKP0` (`permSitePull_dblSite4D`).** The pullback of the doubled site is the doubled
    site of the pullback. -/
theorem permSitePull_dblSite4D {Nc Nf : Fin 4 → ℕ} (σ : Equiv.Perm (Fin 4)) (y : Site4D Nc) :
    permSitePull σ (dblSite4D (Nf := Nf) y) =
      dblSite4D (Nf := Nf ∘ σ) (permSitePull σ y) := by
  funext a
  rfl

/-- **`SKP0` (`permSitePull_blockSite4D`).** The pullback of a site of a block is the site of
    the pulled block at the pulled offset. -/
theorem permSitePull_blockSite4D {Nc Nf : Fin 4 → ℕ} (σ : Equiv.Perm (Fin 4))
    (y : Site4D Nc) (η : Fin 4 → Bool) :
    permSitePull σ (blockSite4D (Nf := Nf) y η) =
      blockSite4D (Nf := Nf ∘ σ) (permSitePull σ y) (η ∘ σ) := by
  funext a
  rfl

/-- **`SKP0` (`permSitePull_condStepSite`).** The pullback of a conditional step. -/
theorem permSitePull_condStepSite {N : Fin 4 → ℕ} (σ : Equiv.Perm (Fin 4)) (z : Site4D N)
    (a : Fin 4) (b : Bool) :
    permSitePull σ (condStepSite z (σ a) b) = condStepSite (permSitePull σ z) a b := by
  cases b
  · rfl
  · exact permSitePull_shift σ z a

/-- **`SKP0` (`precompPerm`).** The offsets of a block read through an axis permutation. -/
def precompPerm (σ : Equiv.Perm (Fin 4)) : (Fin 4 → Bool) ≃ (Fin 4 → Bool) where
  toFun η := η ∘ σ
  invFun η := η ∘ σ.symm
  left_inv η := by funext i; simp
  right_inv η := by funext i; simp

/-! ## Section 1 (`SKP1`). The paths of the kernel under an axis permutation -/

/-- **`SKP1` (`condStepHol_permLinkConfig`).** The conditional step of the permuted field. -/
theorem condStepHol_permLinkConfig (G : Type*) [Group G] [MeasurableSpace G]
    {N : Fin 4 → ℕ} (σ : Equiv.Perm (Fin 4)) (U : Link4D (N ∘ σ) → G) (z : Site4D N)
    (a : Fin 4) (b : Bool) :
    condStepHol (permLinkConfig G σ U) z (σ a) b = condStepHol U (permSitePull σ z) a b := by
  cases b
  · rfl
  · exact permLinkConfig_apply G σ U z a

/-- **`SKP1` (`fwdTransPath_permLinkConfig`).** The transverse path of the permuted field with
    the step order `τ` is the transverse path of the field at the pulled site and offset with
    the step order `σ⁻¹ τ`. -/
theorem fwdTransPath_permLinkConfig (G : Type*) [Group G] [MeasurableSpace G]
    {N : Fin 4 → ℕ} (σ : Equiv.Perm (Fin 4)) (U : Link4D (N ∘ σ) → G) (z : Site4D N)
    (η : Fin 4 → Bool) (τ : Equiv.Perm (Fin 4)) :
    fwdTransPath (permLinkConfig G σ U) z η τ =
      fwdTransPath U (permSitePull σ z) (η ∘ σ) (σ⁻¹ * τ) := by
  have hτ : ∀ i : Fin 4, τ i = σ ((σ⁻¹ * τ) i) := fun i ↦ by simp
  unfold fwdTransPath
  simp only [Function.comp_apply]
  rw [hτ 0, hτ 1, hτ 2, hτ 3]
  simp only [condStepHol_permLinkConfig, permSitePull_condStepSite]

/-- **`SKP1` (`longTwoStep_permLinkConfig`).** The two long steps of the permuted field. -/
theorem longTwoStep_permLinkConfig (G : Type*) [Group G] [MeasurableSpace G]
    {N : Fin 4 → ℕ} (σ : Equiv.Perm (Fin 4)) (U : Link4D (N ∘ σ) → G) (z : Site4D N)
    (a : Fin 4) :
    longTwoStep (permLinkConfig G σ U) z (σ a) = longTwoStep U (permSitePull σ z) a := by
  unfold longTwoStep
  rw [permLinkConfig_apply, permLinkConfig_apply, permSitePull_shift]

/-- **`SKP1` (`stapledPathHolonomy_permLinkConfig`).** THE PATH `(η, τ)` OF THE COARSE LINK
    `(y, σ μ)` IN THE PERMUTED FIELD IS THE PATH `(η ∘ σ, σ⁻¹ τ)` OF THE PULLED LINK. -/
theorem stapledPathHolonomy_permLinkConfig (G : Type*) [Group G] [MeasurableSpace G]
    {Nc Nf : Fin 4 → ℕ} (σ : Equiv.Perm (Fin 4)) (U : Link4D (Nf ∘ σ) → G) (y : Site4D Nc)
    (μ : Fin 4) (η : Fin 4 → Bool) (τ : Equiv.Perm (Fin 4)) :
    stapledPathHolonomy (permLinkConfig G σ U) ((y, σ μ) : Link4D Nc) η τ =
      stapledPathHolonomy U ((permSitePull σ y, μ) : Link4D (Nc ∘ σ)) (η ∘ σ) (σ⁻¹ * τ) := by
  unfold stapledPathHolonomy
  dsimp only
  rw [fwdTransPath_permLinkConfig, fwdTransPath_permLinkConfig, longTwoStep_permLinkConfig,
    permSitePull_dblSite4D, permSitePull_dblSite4D, permSitePull_blockSite4D,
    permSitePull_shift]

/-! ## Section 2 (`SKP2`). The link action, the link kernel and the block kernel -/

/-- **`SKP2` (`stapledLinkAct_permLinkConfig`).** THE ACTION OF A COARSE LINK IS COVARIANT
    UNDER THE AXIS PERMUTATIONS: the 192 paths are carried onto one another by
    `(η, τ) ↦ (η ∘ σ, σ⁻¹ τ)`. -/
theorem stapledLinkAct_permLinkConfig (G : Type*) [Group G] [MeasurableSpace G]
    {Nc Nf : Fin 4 → ℕ} (s : G → ℝ) (a : ℝ) (σ : Equiv.Perm (Fin 4))
    (U : Link4D (Nf ∘ σ) → G) (y : Site4D Nc) (μ : Fin 4) (v : G) :
    stapledLinkAct s a (permLinkConfig G σ U) ((y, σ μ) : Link4D Nc) v =
      stapledLinkAct s a U ((permSitePull σ y, μ) : Link4D (Nc ∘ σ)) v := by
  rw [stapledLinkAct_def, stapledLinkAct_def]
  congr 1
  refine Finset.sum_equiv (precompPerm σ) (fun η ↦ ?_) (fun η _ ↦ ?_)
  · change η ∈ faceOffsets4D (σ μ) ↔ η ∘ σ ∈ faceOffsets4D μ
    unfold faceOffsets4D
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
  · change ∑ τ : Equiv.Perm (Fin 4),
        s ((stapledPathHolonomy (permLinkConfig G σ U) ((y, σ μ) : Link4D Nc) η τ)⁻¹ * v) =
      ∑ τ : Equiv.Perm (Fin 4),
        s ((stapledPathHolonomy U ((permSitePull σ y, μ) : Link4D (Nc ∘ σ)) (η ∘ σ) τ)⁻¹ * v)
    have h := Equiv.sum_comp (Equiv.mulLeft σ⁻¹) (fun τ : Equiv.Perm (Fin 4) ↦
      s ((stapledPathHolonomy U ((permSitePull σ y, μ) : Link4D (Nc ∘ σ)) (η ∘ σ) τ)⁻¹ * v))
    rw [← h]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    simp only [stapledPathHolonomy_permLinkConfig, Equiv.coe_mulLeft]

/-- **`SKP2` (`stapledLinkKer_permLinkConfig`).** The normalised kernel of a coarse link is
    covariant under the axis permutations. -/
theorem stapledLinkKer_permLinkConfig (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} (s : G → ℝ) (a : ℝ)
    (σ : Equiv.Perm (Fin 4)) (U : Link4D (Nf ∘ σ) → G) (y : Site4D Nc) (μ : Fin 4) (v : G) :
    stapledLinkKer G s a (permLinkConfig G σ U) ((y, σ μ) : Link4D Nc) v =
      stapledLinkKer G s a U ((permSitePull σ y, μ) : Link4D (Nc ∘ σ)) v := by
  unfold stapledLinkKer stapledLinkNorm
  simp only [stapledLinkAct_permLinkConfig]

/-- **`SKP2` (`stapledBlockKer_permLinkConfig`).** THE STAPLED BLOCK KERNEL IS COVARIANT UNDER
    THE AXIS PERMUTATIONS: at the permuted fine and coarse fields on the tori `Nf`, `Nc` it is
    the kernel of the fields on the permuted tori. -/
theorem stapledBlockKer_permLinkConfig (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} (σ : Equiv.Perm (Fin 4))
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero ((Nc ∘ σ) μ)] (s : G → ℝ) (a : ℝ)
    (U : Link4D (Nf ∘ σ) → G) (V : Link4D (Nc ∘ σ) → G) :
    stapledBlockKer G (Nf := Nf) (Nc := Nc) s a (permLinkConfig G σ U)
        (permLinkConfig G σ V) =
      stapledBlockKer G (Nf := Nf ∘ σ) (Nc := Nc ∘ σ) s a U V := by
  unfold stapledBlockKer
  have h := Equiv.prod_comp ((permSitePull (N := Nc) σ).symm.prodCongr σ)
    (fun ℓ : Link4D Nc ↦
      stapledLinkKer G s a (permLinkConfig G σ U) ℓ (permLinkConfig G σ V ℓ))
  rw [← h]
  refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
  obtain ⟨x, μ⟩ := ℓ
  have he : ((permSitePull (N := Nc) σ).symm.prodCongr σ) (x, μ) =
      ((permSitePull (N := Nc) σ).symm x, σ μ) := rfl
  rw [he, stapledLinkKer_permLinkConfig, permLinkConfig_apply, Equiv.apply_symm_apply]

/-! ## Section 3 (`SKP3`). The integrated slice under an axis permutation -/

/-- **`SKP3` (`ymExpect4D_weight_mul_stapledBlockKer_permLinkConfig`).** THE INTEGRATED SLICE
    IS COVARIANT UNDER THE AXIS PERMUTATIONS: for a plaquette function with `s u⁻¹ = s u` and
    any weight `ω` of the fine field, the weighted mean of the kernel at the permuted coarse
    field on the tori `Nf`, `Nc` is the mean on the permuted tori with the weight read
    through the permutation. -/
theorem ymExpect4D_weight_mul_stapledBlockKer_permLinkConfig (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ}
    (σ : Equiv.Perm (Fin 4)) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero ((Nc ∘ σ) μ)]
    [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero ((Nf ∘ σ) μ)] {s : G → ℝ}
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (a β : ℝ) (ω : (Link4D Nf → G) → ℝ)
    (V : Link4D (Nc ∘ σ) → G) :
    ymExpect4D G s β Nf
        (fun U ↦ ω U *
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (permLinkConfig G σ V)) =
      ymExpect4D G s β (Nf ∘ σ)
        (fun U ↦ ω (permLinkConfig G σ U) *
          stapledBlockKer G (Nf := Nf ∘ σ) (Nc := Nc ∘ σ) s a U V) := by
  have h : ymExpect4D G s β (Nf ∘ σ)
        (fun U ↦ ω (permLinkConfig G σ U) *
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a (permLinkConfig G σ U)
            (permLinkConfig G σ V)) =
      ymExpect4D G s β Nf
        (fun U ↦ ω U *
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (permLinkConfig G σ V)) :=
    ymExpect4D_perm_axes G hs_inv β Nf σ
      (fun U ↦ ω U * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (permLinkConfig G σ V))
  rw [← h]
  simp only [stapledBlockKer_permLinkConfig]

/-- **`SKP3` (`ymExpect4D_stapledBlockKer_permLinkConfig`).** Wilson's integrated slice at the
    permuted coarse field is the integrated slice of the permuted tori. -/
theorem ymExpect4D_stapledBlockKer_permLinkConfig (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ}
    (σ : Equiv.Perm (Fin 4)) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero ((Nc ∘ σ) μ)]
    [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero ((Nf ∘ σ) μ)] {s : G → ℝ}
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (a β : ℝ) (V : Link4D (Nc ∘ σ) → G) :
    ymExpect4D G s β Nf
        (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (permLinkConfig G σ V)) =
      ymExpect4D G s β (Nf ∘ σ)
        (fun U ↦ stapledBlockKer G (Nf := Nf ∘ σ) (Nc := Nc ∘ σ) s a U V) := by
  have h := ymExpect4D_weight_mul_stapledBlockKer_permLinkConfig G σ hs_inv a β
    (fun _ : Link4D Nf → G ↦ (1 : ℝ)) V
  simp only [one_mul] at h
  exact h

end

end Aperanton.StapledKernelIsCovariantUnderTheAxisPermutations4D
