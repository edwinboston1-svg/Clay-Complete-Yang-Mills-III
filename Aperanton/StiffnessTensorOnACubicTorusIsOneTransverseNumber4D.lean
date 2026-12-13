/-
  Aperanton.StiffnessTensorOnACubicTorusIsOneTransverseNumber4D
  Part (d2) of the rung tool, the number it is a statement about: on a cubic torus, with a
  weight of the fine field that is unchanged by the axis permutations, the stiffness tensors
  of the Hessian form are unchanged by a permutation of all four indices, so the transverse
  stiffness of a direction at a transverse axis is ONE number for all such pairs; at the
  first rung with no hypothesis on the weight.
-/
import Aperanton.HessianFormIsCovariantUnderTheAxisPermutations4D

set_option linter.style.header false

/-!
# The stiffness tensor on a cubic torus is one transverse number

Root 1071 carries the stiffness tensors of the tori `Nf`, `Nc` to those of the permuted tori.
A cubic torus is its own permuted torus, so the tensors are unchanged by a permutation of all
four indices, and any two pairs of a direction and a transverse axis are carried onto one
another by a permutation.

* `STC0` (`exists_perm_map_pair`). Two pairs of distinct axes are carried onto one another by
  an axis permutation.
* `STC1` (`stiffTensor_crossKernel_hessKernelW_cube_perm`, `stiffTensor_transverse_cube_eq`,
  `stiffTensor_longitudinal_cube_eq`). ON A CUBIC TORUS, FROM a weight unchanged by the axis
  permutations: the tensors are unchanged by a permutation of all four indices; THERE IS ONE
  TRANSVERSE STIFFNESS; and one longitudinal entry.
* `STC2` (`stiffTensor_transverse_cube_eq_unitWeight`). AT THE FIRST RUNG, with no
  hypothesis on the weight.
-/

set_option autoImplicit false

namespace Aperanton.StiffnessTensorOnACubicTorusIsOneTransverseNumber4D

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
open Aperanton.HessianFormIsCovariantUnderTheAxisPermutations4D

noncomputable section

/-! ## Section 0 (`STC0`). Two pairs of distinct axes are carried onto one another -/

/-- **`STC0` (`exists_perm_map_pair`).** For two pairs of distinct axes there is an axis
    permutation that carries the first pair onto the second. -/
theorem exists_perm_map_pair {μ ν μ' ν' : Fin 4} (h : μ ≠ ν) (h' : μ' ≠ ν') :
    ∃ σ : Equiv.Perm (Fin 4), σ μ = μ' ∧ σ ν = ν' := by
  have h1 : Equiv.swap μ μ' ν ≠ μ' := by
    intro hc
    have hμ : Equiv.swap μ μ' μ = μ' := Equiv.swap_apply_left μ μ'
    exact h ((Equiv.swap μ μ').injective (hμ.trans hc.symm))
  refine ⟨Equiv.swap (Equiv.swap μ μ' ν) ν' * Equiv.swap μ μ', ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    exact Equiv.swap_apply_of_ne_of_ne (Ne.symm h1) h'
  · rw [Equiv.Perm.mul_apply]
    exact Equiv.swap_apply_left _ _

/-! ## Section 1 (`STC1`). The stiffness tensors on a cubic torus -/

/-- **`STC1` (`stiffTensor_crossKernel_hessKernelW_cube_perm`).** ON A CUBIC TORUS THE
    STIFFNESS TENSORS ARE UNCHANGED BY AN AXIS PERMUTATION OF ALL FOUR INDICES: FROM a weight
    of the fine field that is unchanged by the permutation `σ`. -/
theorem stiffTensor_crossKernel_hessKernelW_cube_perm (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {M M' : ℕ} [NeZero M]
    [NeZero M'] (σ : Equiv.Perm (Fin 4)) {s : G → ℝ} (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (a β : ℝ) (ω : (Link4D (cube4 M') → G) → ℝ)
    (hω : ∀ U : Link4D (cube4 M') → G, ω (permLinkConfig G (N := cube4 M') σ U) = ω U)
    (R : OneParamRegular G s) (μ' ν α γ : Fin 4) :
    stiffTensor (N := cube4 M)
        (crossKernel (hessKernelW G a β (cube4 M') ω R) (σ μ') (σ ν)) (σ α) (σ γ) =
      stiffTensor (N := cube4 M) (crossKernel (hessKernelW G a β (cube4 M') ω R) μ' ν) α γ := by
  have hcI : ∀ μ, NeZero ((cube4 M ∘ σ) μ) := fun μ ↦
    inferInstanceAs (NeZero (cube4 M (σ μ)))
  have hfI : ∀ μ, NeZero ((cube4 M' ∘ σ) μ) := fun μ ↦
    inferInstanceAs (NeZero (cube4 M' (σ μ)))
  have h := stiffTensor_crossKernel_hessKernelW_permLinkConfig (Nc := cube4 M)
    (Nf := cube4 M') G σ hs_inv a β ω R μ' ν α γ
  have hω' : (fun U : Link4D (cube4 M' ∘ σ) → G ↦ ω (permLinkConfig G σ U)) = ω :=
    funext hω
  rw [hω'] at h
  exact h

/-- **`STC1` (`stiffTensor_transverse_cube_eq`).** ON A CUBIC TORUS THERE IS ONE TRANSVERSE
    STIFFNESS: FROM a weight of the fine field that is unchanged by every axis permutation,
    the tensor of the direction `μ'` at the transverse axis `ν'` is the tensor of the
    direction `μ` at the transverse axis `ν`, for all `μ ≠ ν` and `μ' ≠ ν'`. -/
theorem stiffTensor_transverse_cube_eq (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {M M' : ℕ} [NeZero M] [NeZero M'] {s : G → ℝ}
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (a β : ℝ) (ω : (Link4D (cube4 M') → G) → ℝ)
    (hω : ∀ (σ : Equiv.Perm (Fin 4)) (U : Link4D (cube4 M') → G),
      ω (permLinkConfig G (N := cube4 M') σ U) = ω U)
    (R : OneParamRegular G s) {μ ν μ' ν' : Fin 4} (h : μ ≠ ν) (h' : μ' ≠ ν') :
    stiffTensor (N := cube4 M)
        (crossKernel (hessKernelW G a β (cube4 M') ω R) μ' μ') ν' ν' =
      stiffTensor (N := cube4 M) (crossKernel (hessKernelW G a β (cube4 M') ω R) μ μ) ν ν := by
  obtain ⟨σ, hμ, hν⟩ := exists_perm_map_pair h h'
  have hp := stiffTensor_crossKernel_hessKernelW_cube_perm (M := M) G σ hs_inv a β ω (hω σ)
    R μ μ ν ν
  rw [hμ, hν] at hp
  exact hp

/-- **`STC1` (`stiffTensor_longitudinal_cube_eq`).** On a cubic torus the longitudinal entry
    of the tensor of a direction is the same for all directions. -/
theorem stiffTensor_longitudinal_cube_eq (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {M M' : ℕ} [NeZero M] [NeZero M'] {s : G → ℝ}
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (a β : ℝ) (ω : (Link4D (cube4 M') → G) → ℝ)
    (hω : ∀ (σ : Equiv.Perm (Fin 4)) (U : Link4D (cube4 M') → G),
      ω (permLinkConfig G (N := cube4 M') σ U) = ω U)
    (R : OneParamRegular G s) (μ μ' : Fin 4) :
    stiffTensor (N := cube4 M)
        (crossKernel (hessKernelW G a β (cube4 M') ω R) μ' μ') μ' μ' =
      stiffTensor (N := cube4 M) (crossKernel (hessKernelW G a β (cube4 M') ω R) μ μ) μ μ := by
  have hp := stiffTensor_crossKernel_hessKernelW_cube_perm (M := M) G (Equiv.swap μ μ')
    hs_inv a β ω (hω (Equiv.swap μ μ')) R μ μ μ μ
  rw [Equiv.swap_apply_left] at hp
  exact hp

/-! ## Section 2 (`STC2`). The first rung -/

/-- **`STC2` (`stiffTensor_transverse_cube_eq_unitWeight`).** AT THE FIRST RUNG ON A CUBIC
    TORUS THERE IS ONE TRANSVERSE STIFFNESS: with the unit weight (Wilson's weight is in the
    fibre mean) the tensor of the direction `μ'` at the transverse axis `ν'` is the tensor of
    the direction `μ` at the transverse axis `ν`, for all `μ ≠ ν` and `μ' ≠ ν'`. -/
theorem stiffTensor_transverse_cube_eq_unitWeight (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {M M' : ℕ} [NeZero M] [NeZero M'] {s : G → ℝ}
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (a β : ℝ) (R : OneParamRegular G s) {μ ν μ' ν' : Fin 4}
    (h : μ ≠ ν) (h' : μ' ≠ ν') :
    stiffTensor (N := cube4 M)
        (crossKernel (hessKernelW G a β (cube4 M') (fun _ ↦ 1) R) μ' μ') ν' ν' =
      stiffTensor (N := cube4 M)
        (crossKernel (hessKernelW G a β (cube4 M') (fun _ ↦ 1) R) μ μ) ν ν :=
  stiffTensor_transverse_cube_eq G hs_inv a β (fun _ ↦ 1) (fun _ _ ↦ rfl) R h h'

end

end Aperanton.StiffnessTensorOnACubicTorusIsOneTransverseNumber4D
